"""Permanent Red-Team Breaker 02 Hardening Suite: Cryptographic, Consent-Replay,
Receipt-Auditor, Canonicalization, Ledger-WAL Replay, VRF/e-Process, and Source-Tree Anchor.

Locks in every fix discovered by Hostile Red-Team Breaker 02:
  1. RootCredential HKDF domain-separated subkeys & length-prefixed framing (zero `:` delimiter collisions).
  2. Single-use, cycle/chain-tip/graduation-bound consolidation consent tokens (zero replay / time-lock bypass
     / unauthorized graduation escalation / quarantine fuel-drain DoS).
  3. Fail-closed `audit_silicon_receipt` & `audit_signed_receipt_envelope`:
     - rejects empty `tests`, `SKIPPED`/`PASS `/`KILLED`/`FAIL`, zero passed hardware tests,
     - rejects missing/unverified HMAC and self-referential `frozen_manifest` by default,
     - closes `False == 0` bool smuggling on `c4`/`c6`, missing primary fields on `c1`/`c2`/`c3`/`c4`/`c6`/`c7`,
     - enforces `c5` physical energy conservation (`0 <= net <= gross`, `delta_mj > 0`, no stringified numbers),
     - enforces `c7` flush-ON primary arm <= 0.001 bits and `< flush_off_control_arm`,
     - rejects non-hex `kernel_source_sha256`, whitespace `python_version`, and whitespace `epistemic_tag`.
  4. Strict `str`-only dict keys in `canonical_json_bytes`, `dtype=object` rejection & UTF-8 length-prefixed
     framing in `sha256_array`, and shape/layer-framed `kv_cache_sha256` / `ForkKVCache`.
  5. Authenticated `TwoWorldLedger` WAL snapshots + per-event HMAC + full event-to-state replay parity in
     `verify_chain()` & `TwoWorldLedger.load()`, plus idempotent `CStarTwoPhaseSemilattice.join()` on graduated skills.
  6. Cross-tier & cross-instance VRF domain separation `(tier, gate_id)` + authenticated `EvidenceGate.load()`,
     `run_sequential_eprocess_bernoulli` tie-breaking & parameter validation, and `v2_branch_alpha` overflow safety.
  7. Full-package `compute_kernel_source_sha256()` covering all `.py` modules in `jubilee_ai`.
"""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
import os as _os
if _os.environ.get("JUBILEE_TEST_INSTALLED") != "1" and str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from jubilee_ai.audit_ledger import (
    AtomicWALStore,
    CStarTwoPhaseSemilattice,
    LedgerEvent,
    RevocabilityTier,
    RootCredential,
    TwoWorldLedger,
    canonical_json_bytes,
    sha256_array,
    sha256_bytes,
)
from jubilee_ai.data_plane import CompressedSkillArtifact
from jubilee_ai.evidence import (
    EvidenceGate,
    RootSybilMeter,
    run_sequential_eprocess_bernoulli,
    run_sequential_eprocess_outcomes,
    v2_branch_alpha,
)
from jubilee_ai.hf_wrapper import LifelongSleepEngine
from jubilee_ai.router import SkillLane
from jubilee_ai.silicon import (
    ForkKVCache,
    audit_signed_receipt_envelope,
    audit_silicon_receipt,
    compute_kernel_source_sha256,
    kv_cache_sha256,
)


class TestBreaker02CryptoReceiptHardening(unittest.TestCase):
    # ------------------------------------------------------------------
    # Attack 1: RootCredential framing, consent replay, time-lock, quarantine DoS
    # ------------------------------------------------------------------
    def test_01_root_credential_length_prefixed_no_delimiter_collisions(self) -> None:
        root = RootCredential.from_seed(b"b02_reg_seed", root_id="jubilee-root-v1")
        # Scope / payload delimiter collision MUST be impossible
        t1 = root.issue_consent_token("a:b", "c")
        t2 = root.issue_consent_token("a", "b:c")
        self.assertNotEqual(t1, t2)
        self.assertFalse(root.verify_consent_token("a", "b:c", t1))

        # root_id / scope delimiter collision MUST be impossible
        r1 = RootCredential(root_id="org:consolidate_to_class_w", secret_key=root.secret_key)
        r2 = RootCredential(root_id="org", secret_key=root.secret_key)
        self.assertNotEqual(
            r1.issue_consent_token("preview", "h"),
            r2.issue_consent_token("consolidate_to_class_w:preview", "h"),
        )

        # VRF root_id / candidate boundary collision MUST be impossible
        self.assertNotEqual(
            r1.derive_vrf_seed("cafe", 1, 2),
            r2.derive_vrf_seed("consolidate_to_class_w:cafe", 1, 2),
        )

        # public_key_fingerprint boundary collision MUST be impossible
        rc_a = RootCredential(root_id="foo:bar", secret_key=b"baz" + b"0123456789abcdef0123456789abc")
        rc_b = RootCredential(root_id="foo", secret_key=b"bar:baz" + b"0123456789abcdef012345678")
        self.assertNotEqual(rc_a.public_key_fingerprint(), rc_b.public_key_fingerprint())

        # Cross-protocol separation MUST hold
        h = sha256_bytes(b"payload")
        self.assertFalse(root.verify_consent_token("consolidate_to_class_w", h, root.sign_receipt_payload(h)))
        self.assertFalse(root.verify_receipt_signature(h, root.issue_consent_token("consolidate_to_class_w", h)))

    def test_02_consolidation_consent_blocks_replay_timelock_bypass_and_graduation_escalation(self) -> None:
        root = RootCredential.from_seed(b"b02_replay_seed")
        ledger = TwoWorldLedger(root_credential=root)
        ledger.enroll_skill("skill_pub", sha256_bytes(b"pub"), tier=RevocabilityTier.PUBLIC_IRREVOCABLE)
        ledger.enroll_skill(
            "skill_tl", sha256_bytes(b"tl"), tier=RevocabilityTier.TIME_LOCKED, unlock_cycle=50
        )

        cw_pub = sha256_bytes(b"cw_pub")
        p_pub_nograd = ledger.consolidation_consent_payload(["skill_pub"], cw_pub, graduate_from_revocable=False)
        tok_nograd = root.issue_consent_token("consolidate_to_class_w", p_pub_nograd)

        # Escalating graduate_from_revocable=False -> True with the same token MUST fail!
        with self.assertRaises(PermissionError):
            ledger.record_consolidation(
                ["skill_pub"], consent_token=tok_nograd, class_w_digest=cw_pub, graduate_from_revocable=True
            )

        # Legitimate Cycle 0 -> 1 consolidation succeeds once
        ev = ledger.record_consolidation(
            ["skill_pub"], consent_token=tok_nograd, class_w_digest=cw_pub, graduate_from_revocable=False
        )
        self.assertEqual(ev.metadata["sleep_cycle"], 1)
        self.assertEqual(ledger.sleep_cycle, 1)

        # Replaying the Cycle 0 token in Cycle 1 MUST fail (cannot pump sleep_cycle to bypass time-lock!)
        with self.assertRaises((PermissionError, ValueError)):
            ledger.record_consolidation(
                ["skill_pub"], consent_token=tok_nograd, class_w_digest=cw_pub, graduate_from_revocable=False
            )
        self.assertEqual(ledger.sleep_cycle, 1)
        self.assertTrue(ledger.verify_chain())

    def test_03_lifelong_sleep_quarantined_token_cannot_replay_drain_rescue_fuel(self) -> None:
        root = RootCredential.from_seed(b"b02_sleep_quarantine")
        rng = np.random.default_rng(7)
        d = 8
        trunk = rng.normal(size=(4, 4))
        g_final = np.ones(d, dtype=np.float64)
        cw_E = rng.normal(size=(16, d))
        cw_H = rng.normal(size=(16, d))
        X0 = rng.normal(size=(16, d))
        y0 = np.ones(16)

        def anchor_eval(theta: np.ndarray) -> tuple[float, float]:
            return (0.50, 0.25) if abs(float(theta[0])) > 1.5 else (0.90, 0.05)

        eng = LifelongSleepEngine(
            d_zgram=d,
            trunk_weights=trunk,
            g_final=g_final,
            init_cw_E=cw_E,
            init_cw_H=cw_H,
            init_zgram_datasets=[(X0, y0)],
            anchor_eval_fn=anchor_eval,
            root_credential=root,
            max_retention_drift=0.05,
            rescue_fuel=3,
            m_E=16, m_H=16, r_E=2, r_H=2,
        )
        z = np.zeros((1,), dtype=np.int8)
        zf = np.zeros((1,), dtype=np.float16)
        art = CompressedSkillArtifact(
            skill_id="drift_sk", pinned_epoch_id=0, tier=RevocabilityTier.PUBLIC_IRREVOCABLE,
            unlock_cycle=0, lane=SkillLane.CONTENT, role_key="role_q",
            k_proto_E=1, k_sub_E=1, k_proto_H=1, k_sub_H=1,
            u_E_perp_q8=z, u_E_perp_scales=zf, coeffs_E_q8=z, coeffs_E_scales=zf,
            u_H_perp_q8=z, u_H_perp_scales=zf, coeffs_H_q8=z, coeffs_H_scales=zf,
            thresholds_fp64=(0.0,), verbalizer_indices=(0,),
            head_coeffs_q16=np.zeros((1,), dtype=np.int16), head_scales_fp16=zf, head_bias_fp16=zf,
            selected_tag="test", val_accuracy=0.9, val_ce_nats=0.1, w_cert_exact_nats=0.1,
        )
        X_bad = np.zeros((16, d)); X_bad[:, 0] = 20.0
        y_bad = np.full(16, 200.0)
        eng.enroll_revocable_skill(art, X_bad, y_bad)

        tok = eng.issue_sleep_consent_token(["drift_sk"])
        rec1 = eng.sleep_consolidate_cycle(["drift_sk"], consent_token=tok, current_trunk_weights=trunk)
        self.assertTrue(rec1.quarantined)
        self.assertEqual(eng.fuel_account.rescue_fuel, 2)
        self.assertFalse(eng.quarantined_lockdown)

        # Replaying the quarantined token MUST raise PermissionError and burn ZERO additional rescue_fuel!
        with self.assertRaises(PermissionError):
            eng.sleep_consolidate_cycle(["drift_sk"], consent_token=tok, current_trunk_weights=trunk)
        self.assertEqual(eng.fuel_account.rescue_fuel, 2)
        self.assertFalse(eng.quarantined_lockdown)

    # ------------------------------------------------------------------
    # Attack 2: Receipt auditor fail-closed hardening
    # ------------------------------------------------------------------
    def test_04_receipt_auditor_blocks_all_b02_smuggling_and_forgery_vectors(self) -> None:
        m = {"exp": "b02"}
        m_sha = sha256_bytes(canonical_json_bytes(m))
        k_sha = compute_kernel_source_sha256()

        def mk(tests: dict, **extra) -> dict:
            p = {
                "manifest_sha256": m_sha,
                "epistemic_tag": "OFFLINE_SELF_VERIFICATION_CPU",
                "environment_anchors": {"python_version": "3.14.6", "kernel_source_sha256": k_sha},
                "tests": tests,
            }
            p.update(extra)
            return p

        valid_c1 = {"status": "PASS", "pinned_bitwise_mismatches": 0, "control_bitwise_mismatches": 10, "control_failed": True}
        self.assertEqual(audit_silicon_receipt(mk({"c1": valid_c1}), m_sha)["verdict"], "ACCEPT")

        rejected_payloads = [
            mk({}),  # empty tests
            mk({"c1": {"status": "SKIPPED", "control_failed": False}}),
            mk({"c1": {"status": "PASS ", "pinned_bitwise_mismatches": 0, "control_bitwise_mismatches": 10, "control_failed": True}}),
            mk({"c1": {"status": "KILLED", "pinned_bitwise_mismatches": 999, "control_failed": False}}),
            mk({"c1": {"status": "PASS", "control_bitwise_mismatches": 10, "control_failed": True}}),  # omits pinned_bitwise_mismatches
            mk({"c2": {"status": "PASS", "control_total_mismatches": 10, "control_failed": True}}),  # omits tp_mismatches
            mk({"c2": {"status": "PASS", "control_total_mismatches": 10, "control_failed": True, "tp_mismatches": [999]}}),
            mk({"c3": {"status": "PASS", "control_failed": True, "control_kv_byte_mismatches": 10, "hot_kv_sha256": "a" * 64, "cold_kv_sha256": "a" * 64}}),  # omits cold_byte_mismatches
            mk({"c4": {"status": "PASS", "control_failed": True, "two_slot_obstructions": 1}}),  # omits three_slot
            mk({"c4": {"status": "PASS", "control_failed": True, "two_slot_obstructions": 1, "three_slot": {"poisoned_reads": False, "mixed_epoch_reads": False, "restage_obstructions": False}}}),  # False == 0 smuggling
            mk({"c6": {"status": "PASS", "control_failed": True, "control_torn_states": 1, "torn_states": False, "lost_committed_txns": False, "uncommitted_leaks": False}}),  # False == 0 smuggling
            mk({"c6": {"status": "PASS", "control_failed": True, "control_torn_states": 1, "torn_states": 0, "lost_committed_txns": 0, "uncommitted_leaks": 0, "chain_valid_all": 0}}),  # non-bool False bypass
            mk({"c6": {"status": "PASS", "control_failed": True, "control_torn_states": 1, "torn_states": 0, "lost_committed_txns": 0, "uncommitted_leaks": 0, "tombstones_intact_all": False}}),
            mk({"c7": {"status": "PASS", "control_failed": True, "flush_off_control_arm": {"mi_miller_madow_bits": 0.002}, "flush_on_primary_arm": {"mi_miller_madow_bits": 10.0}}}),
            mk({"c7": {"status": "PASS", "control_failed": True, "flush_off_control_arm": 123}}),  # must not crash!
            mk({"c1": valid_c1, "c5": {"status": "MEASURED", "nvml_driver_version": "560.35.03", "energy_before_mj": 1000, "energy_after_mj": 2000, "gross_energy_j": 1.0, "net_energy_j": 99.0}}),  # net > gross
            mk({"c1": valid_c1, "c5": {"status": "MEASURED", "idle_power_w": "-50.0"}}),  # stringified negative
            mk({"c1": valid_c1, "c5": {"status": "MEASURED", "nvml_driver_version": "560.35.03", "nvml_energy_start_mj": [0], "nvml_energy_end_mj": [0], "total_energy_delta_mj": 0, "j_per_query": 0.0}}),  # zero-energy spoof
            mk({"c1": valid_c1, "c5": {"status": "MEASURED", "nvml_driver_version": "560.35.03", "nvml_energy_start_mj": [0], "nvml_energy_end_mj": [0], "total_energy_delta_mj": 0, "gross_energy_j": 999.0, "j_per_query": 500.0}}),
            mk({"c1": valid_c1}, epistemic_tag="LIVE_SINGLE_GPU_SILICON ", environment_anchors={"python_version": "   ", "kernel_source_sha256": "!" * 64}),
        ]
        for idx, bad in enumerate(rejected_payloads):
            res = audit_silicon_receipt(bad, m_sha)
            self.assertEqual(res["verdict"], "REJECT_ABSTAIN", f"Failed to reject forged payload #{idx}: {res}")

        # Envelope bypasses: missing HMAC (default require_signature=True), raw dict, self-referential frozen_manifest
        p_ok = mk({"c1": valid_c1})
        p_sha = sha256_bytes(canonical_json_bytes(p_ok))
        env_no_hmac = {"canonical_payload_sha256": p_sha, "frozen_manifest": m, "payload": p_ok}
        self.assertEqual(audit_signed_receipt_envelope(env_no_hmac, expected_manifest_sha=m_sha)["verdict"], "REJECT_ABSTAIN")
        self.assertEqual(audit_signed_receipt_envelope(env_no_hmac, expected_manifest_sha=None)["verdict"], "REJECT_ABSTAIN")
        self.assertEqual(audit_signed_receipt_envelope(p_ok, expected_manifest_sha=m_sha)["verdict"], "REJECT_ABSTAIN")

    # ------------------------------------------------------------------
    # Attack 3: canonical_json_bytes, sha256_array, and ForkKVCache framing
    # ------------------------------------------------------------------
    def test_05_canonical_json_rejects_non_str_keys_and_kv_hashes_frame_shapes(self) -> None:
        for bad_dict in ({1: "a"}, {True: "a"}, {None: "a"}, {1: "honest", "1": "evil"}):
            with self.assertRaises(TypeError):
                canonical_json_bytes(bad_dict)

        with self.assertRaises(ValueError):
            sha256_array(np.array(["a"], dtype=object))

        # Non-ASCII structured dtype MUST succeed cleanly (UTF-8 framed)
        s_arr = np.zeros(1, dtype=np.dtype([("caf\u00e9", "f4")]))
        self.assertEqual(len(sha256_array(s_arr)), 64)

        # kv_cache_sha256 & ForkKVCache MUST distinguish shapes and 1-layer vs 2-layer
        raw = np.arange(8, dtype=np.float32)
        k1 = raw.reshape(1, 1, 2, 4); v1 = raw.reshape(1, 1, 2, 4)
        k2 = raw.reshape(1, 1, 4, 2); v2 = raw.reshape(1, 1, 4, 2)
        self.assertNotEqual(kv_cache_sha256([(k1, v1)]), kv_cache_sha256([(k2, v2)]))
        k_half = raw[:4].reshape(1, 1, 1, 4); v_half = raw[4:].reshape(1, 1, 1, 4)
        self.assertNotEqual(kv_cache_sha256([(k1, v1)]), kv_cache_sha256([(k_half, v_half), (k_half, v_half)]))

    # ------------------------------------------------------------------
    # Attack 4: TwoWorldLedger authenticated WAL, replay parity, C* idempotency
    # ------------------------------------------------------------------
    def test_06_ledger_blocks_split_brain_resurrection_gdpr_downgrade_and_wrong_root(self) -> None:
        root = RootCredential.from_seed(b"b02_wal_honest", root_id="prod-v1")
        wrong_root = RootCredential.from_seed(b"b02_wal_attacker", root_id="attacker")
        with tempfile.TemporaryDirectory(prefix="jubilee_b02_wal_") as td:
            wal_dir = Path(td) / "wal"
            ledger = TwoWorldLedger(root_credential=root, wal_dir=wal_dir)
            ledger.enroll_skill("good", sha256_bytes(b"g"), tier=RevocabilityTier.PUBLIC_IRREVOCABLE)
            ledger.enroll_skill("victim", sha256_bytes(b"v"), role_key="role_v")
            ledger.enroll_skill("gdpr_rec", sha256_bytes(b"p"), tier=RevocabilityTier.SINGLE_RECORD_GDPR_EXACT_A2)
            ledger.excise_skill("victim")
            self.assertTrue(ledger.verify_chain())

            # Loading with wrong RootCredential or None MUST fail closed!
            with self.assertRaises(ValueError):
                TwoWorldLedger.load(wal_dir, root_credential=wrong_root)
            with self.assertRaises(ValueError):
                TwoWorldLedger.load(wal_dir, root_credential=None)

            # Tampering state.bin to resurrect excised skill MUST fail closed on load!
            raw = (wal_dir / "state.bin").read_bytes()
            epoch, pbytes = AtomicWALStore.decode_image(raw)  # type: ignore[misc]
            data = json.loads(pbytes.decode("ascii"))
            data["cstar"]["tombstoned_skills"] = []
            data["cstar"]["tombstoned_roles"] = []
            data["cstar"]["active_skills"].append("victim")
            data["cstar"]["skill_roles"]["victim"] = "role_v"
            data["cstar"]["role_owners"]["role_v"] = "victim"
            data["live_payload_digests"]["victim"] = sha256_bytes(b"evil")
            (wal_dir / "state.bin").write_bytes(
                AtomicWALStore.encode_image(epoch + 1, canonical_json_bytes(data))
            )
            with self.assertRaises(ValueError):
                TwoWorldLedger.load(wal_dir, root_credential=root)

            # Even in-memory split-brain mutation (desyncing cstar or skill_tiers from events) MUST fail verify_chain()!
            ledger.skill_tiers["gdpr_rec"] = RevocabilityTier.PUBLIC_IRREVOCABLE.value
            self.assertFalse(ledger.verify_chain())

        # CStarTwoPhaseSemilattice.join(self) idempotency on custom-role graduated skill
        cs = CStarTwoPhaseSemilattice()
        cs.enroll("grad_sk", role_key="custom_role_X")
        cs.graduate_to_class_w("grad_sk")
        joined = cs.join(cs)
        self.assertFalse(joined.is_live("grad_sk"))
        self.assertEqual(cs.serve_digest(), joined.serve_digest())
        self.assertEqual(cs.audit_digest(), joined.audit_digest())

    # ------------------------------------------------------------------
    # Attack 5: VRF cross-tier/restart separation, WAL persistence, e-process bounds
    # ------------------------------------------------------------------
    def test_07_vrf_cross_tier_and_restart_isolation_and_eprocess_validation(self) -> None:
        root = RootCredential.from_seed(b"b02_vrf_root")
        g_rev = EvidenceGate(root_credential=root, tier="fdr_elond", q=0.05)
        g_irr = EvidenceGate(root_credential=root, tier="fwer_v2", q=0.05)
        g_irr_same_id = EvidenceGate(root_credential=root, tier="fwer_v2", q=0.05, gate_id=g_rev.gate_id)
        v1 = g_rev.evaluate_bernoulli_candidate(b"cand", p_true=0.50)
        v2 = g_irr.evaluate_bernoulli_candidate(b"cand", p_true=0.50)
        v3 = g_irr_same_id.evaluate_bernoulli_candidate(b"cand", p_true=0.50)
        self.assertEqual(len({v1.vrf_digest, v2.vrf_digest, v3.vrf_digest}), 3)

        # Authenticated WAL persistence for EvidenceGate prevents alpha reset on restart
        with tempfile.TemporaryDirectory(prefix="jubilee_b02_evwal_") as td:
            g_p = EvidenceGate(root_credential=root, tier="fwer_v2", q=0.05, wal_dir=td)
            g_p.evaluate_bernoulli_candidate(b"c1", p_true=0.50)
            g_p.evaluate_bernoulli_candidate(b"c2", p_true=0.50)
            g_loaded = EvidenceGate.load(td, root_credential=root)
            self.assertEqual(g_loaded.meter.global_proposals, 2)
            self.assertEqual(g_loaded.gate_id, g_p.gate_id)
            v_next = g_loaded.evaluate_bernoulli_candidate(b"c3", p_true=0.50)
            self.assertEqual(v_next.root_slot, 2)

        # Bounded proposer_counts memory cap
        meter = RootSybilMeter(root, max_tracked_proposers=10)
        for i in range(50):
            meter.next_slot(proposer_id=f"sybil_{i}")
        self.assertEqual(meter.global_proposals, 50)
        self.assertLessEqual(len(meter.proposer_counts), 11)

        # Exact parity on idx_acc == idx_fut tie between outcomes() and bernoulli()
        # (Use a_tie = 0.75 so 1 + lam = 1.5 > 1 / a_tie = 1.333... under strict conservative Ville rounding!)
        a_tie = 0.75
        r_out = run_sequential_eprocess_outcomes(lambda s: 1, alpha=a_tie, max_draws=10, lam=0.5, futility_wealth=1.5)
        r_ber = run_sequential_eprocess_bernoulli(1.0, alpha=a_tie, max_draws=10, rng=np.random.default_rng(0), lam=0.5, futility_wealth=1.5)
        self.assertEqual(r_out, r_ber)
        self.assertTrue(r_ber[0])

        # Parameter validation & extreme slot overflow safety
        self.assertEqual(v2_branch_alpha(0.05, 10**160, 0), 0.0)
        with self.assertRaises(ValueError):
            EvidenceGate(root_credential=root, tier="fwer_v2", q=10.0)
        with self.assertRaises(ValueError):
            run_sequential_eprocess_outcomes(lambda s: 0, alpha=2.0, max_draws=10)
        with self.assertRaises(ValueError):
            run_sequential_eprocess_outcomes(lambda s: 0, alpha=float("inf"), max_draws=10)
        with self.assertRaises(ValueError):
            run_sequential_eprocess_bernoulli(0.5, alpha=0.05, max_draws=10, rng=np.random.default_rng(0), lam=1.0)

    # ------------------------------------------------------------------
    # Attack 6: Full-package compute_kernel_source_sha256() tamper detection
    # ------------------------------------------------------------------
    def test_08_kernel_source_sha256_detects_tampering_in_every_module(self) -> None:
        orig_sha = compute_kernel_source_sha256()
        pkg_dir = SRC_DIR / "jubilee_ai"
        with tempfile.TemporaryDirectory(prefix="jubilee_b02_ksha_") as td:
            for target_name in ("router.py", "data_plane.py", "audit_ledger.py", "hf_wrapper.py", "evidence.py", "silicon.py"):
                copy_root = Path(td) / f"copy_{target_name.replace('.', '_')}"
                copy_pkg = copy_root / "jubilee_ai"
                shutil.copytree(pkg_dir, copy_pkg)
                tfile = copy_pkg / target_name
                tfile.write_text(tfile.read_text(encoding="utf-8") + "\n# tamper_probe\n", encoding="utf-8")
                code = (
                    f"import sys; sys.path.insert(0, {str(copy_root)!r}); "
                    "from jubilee_ai.silicon import compute_kernel_source_sha256; "
                    "print(compute_kernel_source_sha256())"
                )
                tampered_sha = subprocess.check_output([sys.executable, "-B", "-c", code], text=True).strip()
                self.assertNotEqual(
                    orig_sha,
                    tampered_sha,
                    f"Tampering {target_name} failed to invalidate compute_kernel_source_sha256()!",
                )


if __name__ == "__main__":
    unittest.main()
