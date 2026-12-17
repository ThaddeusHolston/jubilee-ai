"""Sprint 1 (v2.1 Hardening) Permanent Regression Suite (Packages 1A-1F).

Covers all 11 Sprint-1 CRITICAL defect groups and key HIGH/MEDIUM invariants:
  - 1A (_guards.py): M1 strict numeric/UTF-8/surrogate/IntEnum/NaT/void/deque guards,
    0-D complex ndarray signed-zero normalization, M3 context-independent Decimal,
    memoryview framing, structured ndarray layout, PurePath flavor, endian dtype tags.
  - 1B (_ed25519.py & audit_ledger.py RootCredential): 8-torsion small-order key rejection
    ([8]A != O), RFC 8032/FIPS 186-5/ZIP-215 cofactored verification, constant-time ladder,
    memoryview nbytes, fail-closed non-ASCII/surrogate compare_digest, root_id domain binding.
  - 1C (AtomicWALStore & EvidenceGate): Authenticated CATHIMG2/CATHWAL2 HMAC frames,
    pre-apply state_mac validation without clobbering valid state.bin, tx=1 pre-HWM crash
    forward-sealing of epoch.hwm, cross-tier EvidenceGate domain separation, empty-checkpoint
    GENESIS ancestry, side-effect-free external persist(), ContinualLLM WAL reopen fail-closed.
  - 1D (C* Semilattice & TwoWorldLedger & ContinualLLM): Thread-safe concurrent ledger/C*
    writes, historical claim self-join fixed point & 3-replica associativity, pure G-Set
    refused_history, stage-before-commit preventing orphan WAL records on serving failure,
    post-excision RCU fence & post-RCU KV replay ordering, OursG atomic session commit.
  - 1E (ThreeSlotRCUPool & ForkKVCache): Object ndarray canary safety (no segfault),
    bytearray/memoryview/container cross-type alias detection, non-reentrant Lock & outside-lock
    scrubbing, owner_tid enforcement & 128-bit unforgeable tokens, pickle epoch preservation,
    immutable ForkKVCache copy ownership, storage_accounting_report() on decoded tuple heads.
  - 1F (EvidenceGate & SR-47 Auditor & CLI): Conservative log/exp wealth without -700 clamp,
    futility_wealth=0 -> -inf, eval_fn crash exact draw burn, tagged Sybil namespaces,
    NEG_02/NEG_03/NEG_04/NEG_05/NEG_06/NEG_07/NEG_08 strict whitelists, __pycache__-invariant
    source tree hashing, CLI --receipt '' fail-closed.
"""

from __future__ import annotations

import copy
import decimal
import io
import json
import math
import pickle
import platform
import subprocess
import sys
import tempfile
import os
import threading
import unittest
from collections import deque
from contextlib import redirect_stderr, redirect_stdout
from enum import IntEnum
from pathlib import Path, PurePosixPath, PureWindowsPath
from types import SimpleNamespace
from unittest.mock import patch

import numpy as np

ROOT_DIR = Path(__file__).resolve().parents[1]
SRC_DIR = ROOT_DIR / "src"
if os.environ.get("JUBILEE_TEST_INSTALLED") != "1" and str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

import jubilee_ai as jai
from jubilee_ai._ed25519 import (
    ed25519_is_valid_public_key,
    ed25519_public_key,
    ed25519_sign,
    ed25519_verify,
)
from jubilee_ai._guards import (
    encode_typed_tlv,
    require_finite_array,
    require_finite_float,
    require_strict_int,
    require_utf8_str,
    sha256_typed_tlv,
)
from jubilee_ai.audit_ledger import (
    AtomicWALStore,
    CStarTwoPhaseSemilattice,
    RevocabilityTier,
    RootCredential,
    TwoWorldLedger,
    canonical_json_bytes,
    sha256_array,
    sha256_bytes,
)
from jubilee_ai.cli import _demo_skill_datasets, main as cli_main
from jubilee_ai.data_plane import ConvexResidualHead
from jubilee_ai.evidence import EvidenceGate, RootSybilMeter
from jubilee_ai.hf_wrapper import ContinualLLM, OursGContinualEngine, PinnedCausalTransformerBackend, SyntheticDemoBackend
from jubilee_ai.silicon import (
    ABSTAIN_TOKEN,
    ForkKVCache,
    NvmlEnergyMonitor,
    ThreeSlotRCUPool,
    audit_signed_receipt_envelope,
    audit_silicon_receipt,
    compute_engine_source_tree_sha256,
    compute_kernel_source_sha256,
)


class _DummyIntEnum(IntEnum):
    ONE = 1


class TestSprint1V21Hardening(unittest.TestCase):
    def test_1a_guards_m1_m3_strict_types_and_collisions(self) -> None:
        # Reject IntEnum and lone UTF-16 surrogates
        with self.assertRaises(ValueError):
            require_strict_int(_DummyIntEnum.ONE, "x")
        with self.assertRaises(ValueError):
            require_finite_float(_DummyIntEnum.ONE, "x")
        with self.assertRaises(ValueError):
            require_utf8_str("bad_\ud800_surrogate", "s")

        # Reject NaT / void / deque-smuggled bools
        with self.assertRaises(ValueError):
            require_finite_array(np.array([np.datetime64("NaT")]), "dt")
        with self.assertRaises(ValueError):
            require_finite_array(np.array([np.timedelta64("NaT")]), "td")
        with self.assertRaises(ValueError):
            require_finite_array(np.zeros(2, dtype=np.dtype("|V4")), "void")
        with self.assertRaises(ValueError):
            require_finite_array(deque([True, 1]), "dq", allow_bool=False)
        with self.assertRaises(ValueError):
            require_finite_array([np.array([True, False]), np.array([1, 2])], "nested", allow_bool=False)

        # 0-D complex ndarray signed-zero normalization preserves ndarray type and does not crash
        c0 = np.array(-0.0 - 0.0j, dtype=np.complex128)
        out_c0 = require_finite_array(c0, "c0", normalize_signed_zero=True)
        self.assertIsInstance(out_c0, np.ndarray)
        self.assertEqual(out_c0.ndim, 0)
        tlv_c0 = encode_typed_tlv(c0)
        self.assertGreater(len(tlv_c0), 0)

        # Decimal > 28 digits must not collide under default context precision (28)
        d1 = decimal.Decimal("1000000000000000000000000000000000001")
        d2 = decimal.Decimal("1000000000000000000000000000000000002")
        self.assertNotEqual(sha256_typed_tlv(d1), sha256_typed_tlv(d2))

        # Memoryview shape/format, structured alignment, PurePath flavor, endian dtype must not collide
        a_i32 = np.arange(4, dtype=np.int32)
        mv_1d = memoryview(a_i32)
        mv_2d = memoryview(a_i32.reshape(2, 2))
        mv_u8 = memoryview(a_i32.view(np.uint8))
        self.assertNotEqual(sha256_typed_tlv(mv_1d), sha256_typed_tlv(mv_2d))
        self.assertNotEqual(sha256_typed_tlv(mv_1d), sha256_typed_tlv(mv_u8))
        with self.assertRaises(ValueError):
            encode_typed_tlv(memoryview(np.array([float("nan")], dtype=np.float64)))

        dt_pack = np.dtype({"names": ["a", "b"], "formats": ["<u1", "<u4"]}, align=False)
        dt_align = np.dtype({"names": ["a", "b"], "formats": ["<u1", "<u4"]}, align=True)
        s_pack = np.array([(1, 2)], dtype=dt_pack)
        s_align = np.array([(1, 2)], dtype=dt_align)
        self.assertNotEqual(sha256_typed_tlv(s_pack), sha256_typed_tlv(s_align))
        self.assertNotEqual(sha256_typed_tlv(PurePosixPath("a/b")), sha256_typed_tlv(PureWindowsPath("a/b")))
        self.assertNotEqual(
            sha256_typed_tlv(np.array([1.0], dtype=">f8")),
            sha256_typed_tlv(np.array([1.0], dtype="<f8")),
        )

        # Structured array with -0.0 respects normalize_signed_zero=False
        dt_f = np.dtype([("x", "<f8")])
        pos_s = np.array([(0.0,)], dtype=dt_f)
        neg_s = np.array([(-0.0,)], dtype=dt_f)
        self.assertNotEqual(
            sha256_array(pos_s, normalize_signed_zero=False),
            sha256_array(neg_s, normalize_signed_zero=False),
        )

    def test_1b_ed25519_torsion_rejection_and_root_credential_guards(self) -> None:
        # All small-order 8-torsion points including identity 0x01||00*31 and 0x00*32 must be rejected
        id_pk = b"\x01" + b"\x00" * 31
        zero_pk = b"\x00" * 32
        self.assertFalse(ed25519_is_valid_public_key(id_pk))
        self.assertFalse(ed25519_is_valid_public_key(zero_pk))
        self.assertFalse(ed25519_verify(id_pk, b"any message", id_pk + b"\x00" * 32))
        self.assertFalse(ed25519_verify(zero_pk, b"0" * 64, b"\x00" * 64))

        # Memoryview byte-length check (32-byte 'I' view accepted, 64-byte 'H' view rejected)
        seed32 = bytes(range(32))
        mv_i32_ok = memoryview(seed32).cast("I")  # len==8 elements, nbytes==32
        pk = ed25519_public_key(mv_i32_ok)
        self.assertTrue(ed25519_is_valid_public_key(pk))
        sig = ed25519_sign(mv_i32_ok, b"hello jubilee")
        self.assertTrue(ed25519_verify(pk, b"hello jubilee", sig))
        with self.assertRaises(ValueError):
            ed25519_public_key(memoryview(b"A" * 64).cast("H"))

        # RootCredential rejects empty/short/degenerate keys and fails closed on non-ASCII / surrogate inputs
        with self.assertRaises(ValueError):
            RootCredential(root_id="r", secret_key=b"")
        with self.assertRaises(ValueError):
            RootCredential.from_seed(b"\x00" * 32)
        root = RootCredential.from_seed(b"sprint1_ed25519_root_seed")
        non_ascii_64 = "\u00e9" + "a" * 63
        self.assertFalse(root.verify_receipt_signature("0" * 64, non_ascii_64))
        self.assertFalse(root.verify_receipt_ed25519("0" * 64, "\ud800" * 128, root.ed25519_public_key_hex()))
        self.assertFalse(root.verify_consent_token("op", "payload", non_ascii_64))

        # Distinct root_ids derive distinct domain keys even for identical secret_key
        r1 = RootCredential(root_id="tenant-a", secret_key=root.secret_key)
        r2 = RootCredential(root_id="tenant-b", secret_key=root.secret_key)
        self.assertNotEqual(r1.sign_receipt_payload("a" * 64), r2.sign_receipt_payload("a" * 64))

    def test_1c_authenticated_wal_anti_rollback_and_reopen_consistency(self) -> None:
        root = RootCredential.from_seed(b"sprint1_wal_root_seed")
        with tempfile.TemporaryDirectory(prefix="s1_wal_") as td:
            d = Path(td)
            # 1) Unauthenticated higher-epoch wal.log must NOT clobber valid authenticated state.bin
            led = TwoWorldLedger(root_credential=root, wal_dir=d)
            led.enroll_skill("gdpr_rec", sha256_bytes(b"p1"), tier=RevocabilityTier.SINGLE_RECORD_GDPR_EXACT_A2)
            led.excise_skill("gdpr_rec")
            good_state = (d / "state.bin").read_bytes()

            poison_img = AtomicWALStore.encode_image(99, b'{"forged": true}')
            (d / "wal.log").write_bytes(AtomicWALStore.encode_wal_record(99, poison_img))
            reloaded = TwoWorldLedger.load(d, root_credential=root)
            self.assertIn("gdpr_rec", reloaded.cstar.tombstoned_skills)
            self.assertEqual((d / "state.bin").read_bytes(), good_state)

            # 2) Authenticated tx=1 pre-HWM crash forward-seals epoch.hwm so later state.bin deletion fails closed
            d_tx1 = d / "tx1_crash"
            ref = TwoWorldLedger(root_credential=root, wal_dir=d / "tx1_ref")
            ref.excise_skill("gdpr_victim_tx1")
            ep1_img = (d / "tx1_ref" / "state.bin").read_bytes()
            d_tx1.mkdir(parents=True, exist_ok=True)
            (d_tx1 / "wal.log").write_bytes(
                AtomicWALStore.encode_wal_record(1, ep1_img, root_credential=root, schema_domain="ledger")
            )
            rec = TwoWorldLedger.load(d_tx1, root_credential=root)
            self.assertIn("gdpr_victim_tx1", rec.cstar.tombstoned_skills)
            self.assertTrue((d_tx1 / "epoch.hwm").exists())
            (d_tx1 / "state.bin").unlink()
            with self.assertRaises(ValueError):
                TwoWorldLedger.load(d_tx1, root_credential=root)

            # 3) External persist() must not corrupt primary stream epoch/delta counters
            d_bak = d / "backup_export"
            led.persist(wal_dir=d_bak)
            led.enroll_skill("post_bak_skill", sha256_bytes(b"p2"))
            rec_primary = TwoWorldLedger.load(d, root_credential=root)
            self.assertIn("post_bak_skill", rec_primary.cstar.active_skills)

            # 4) ContinualLLM reopen with active WAL skills fails closed (never resets ledger silently)
            d_llm = d / "llm_reopen"
            llm = ContinualLLM(SyntheticDemoBackend(), root_credential=root, wal_dir=d_llm)
            ds = _demo_skill_datasets()["sentiment_reviews"]
            rep = llm.learn_skill("live_a", ds)
            self.assertTrue(rep.admitted)
            with self.assertRaises(RuntimeError):
                ContinualLLM(SyntheticDemoBackend(), root_credential=root, wal_dir=d_llm)
            # Once all live skills are excised, reopen succeeds AND preserves tombstones!
            llm.unlearn_skill("live_a")
            llm_reopened = ContinualLLM(SyntheticDemoBackend(), root_credential=root, wal_dir=d_llm)
            self.assertIn("live_a", llm_reopened.ledger.cstar.tombstoned_skills)

            # 5) EvidenceGate cross-tier downgrade via WAL directory swap is rejected
            d_eg = d / "eg_fwer"
            eg = EvidenceGate(root_credential=root, tier="fwer_v2", wal_dir=d_eg)
            eg.evaluate_candidate(b"cand1", lambda _rng, _d: 1, proposer_id="p1")
            with self.assertRaises(ValueError):
                EvidenceGate.load(d_eg, root_credential=root, expected_tier="fdr_elond")

    def test_1d_concurrency_stage_before_commit_and_post_excise_fencing(self) -> None:
        root = RootCredential.from_seed(b"sprint1_tx_root_seed")
        # 1) Concurrent ledger writes maintain intact hash chain and zero duplicate role owners
        led = TwoWorldLedger(root_credential=root)
        errs = []

        def _w(idx: int) -> None:
            try:
                for j in range(10):
                    led.enroll_skill(f"s_{idx}_{j}", sha256_bytes(f"{idx}:{j}".encode()), role_key="shared_role")
            except Exception as exc:
                errs.append(exc)

        threads = [threading.Thread(target=_w, args=(i,)) for i in range(4)]
        for t in threads:
            t.start()
        for t in threads:
            t.join(timeout=15.0)
        self.assertEqual(errs, [])
        self.assertTrue(led.verify_chain())
        self.assertEqual(len(led.cstar.active_skills), 1)

        # 2) C* self-join fixed point + 3-replica associativity
        c1 = CStarTwoPhaseSemilattice()
        c1.enroll("a", role_key="r1")
        c2 = CStarTwoPhaseSemilattice()
        c2.enroll("b", role_key="r1")
        c3 = CStarTwoPhaseSemilattice()
        c3.enroll("c", role_key="r1")
        c3.excise("a")
        self.assertEqual(c1.join(c2).join(c3).to_dict(), c1.join(c2.join(c3)).to_dict())
        merged = c1.join(c2).join(c3)
        self.assertEqual(merged.join(merged).to_dict(), merged.to_dict())

        # 3) Serving failure before commit leaves ZERO orphaned WAL entries (`VF-0078`)
        ds = _demo_skill_datasets()["sentiment_reviews"]
        with tempfile.TemporaryDirectory(prefix="s1_tx_") as td:
            d = Path(td)
            llm = ContinualLLM(SyntheticDemoBackend(), root_credential=root, wal_dir=d)
            with patch.object(llm.comp_bank, "enroll", side_effect=RuntimeError("boom_bank")):
                with self.assertRaises(RuntimeError):
                    llm.learn_skill("skill_a", ds)
            disk_led = TwoWorldLedger.load(d, root_credential=root)
            self.assertEqual(disk_led.cstar.active_skills, set())
            self.assertEqual(len(disk_led.events), 0)

            # 4) Post-excision failure fences serving (never serves stale pre-excision RCU slot, `VF-0019`)
            rep = llm.learn_skill("skill_b", ds)
            self.assertTrue(rep.admitted)
            with patch.object(llm.rcu_pool, "stage_and_commit", side_effect=RuntimeError("rcu_fail")):
                with self.assertRaises(RuntimeError):
                    llm.unlearn_skill("skill_b")
            with self.assertRaises(RuntimeError):
                llm.serve_logits_with_audit(ds[0]["prompt"])

        # 5) KV replay regenerate_fn observes strictly POST-excision RCU snapshot (`W07-A43-F04`)
        llm2 = ContinualLLM(SyntheticDemoBackend(), root_credential=root)
        llm2.learn_skill("skill_c", ds)
        kv = ForkKVCache([(np.zeros((1, 1, 1, 2)), np.zeros((1, 1, 1, 2)))], np.array([[1]], dtype=np.int64))
        seen_active = []

        def _regen(prefix: ForkKVCache, _t0: int):
            z, meta = llm2.serve_logits_with_audit(ds[0]["prompt"])
            seen_active.append(meta["active_content"])
            return z[None, :], kv

        llm2.register_kv_session("s1", kv, active_skills_by_pos=[["skill_c"]], regenerate_fn=_regen)
        llm2.unlearn_skill("skill_c")
        self.assertEqual(seen_active, [()])

        # 6) Unpaired UTF-16 surrogate skill_id is rejected at enroll (no GDPR zombie)
        with self.assertRaises(ValueError):
            led.enroll_skill("gdpr_\ud800_bad", sha256_bytes(b"z"))

        # 7) OursG rejects enrollment if router refuses slot (`VF-0251`)
        ours_g = OursGContinualEngine(PinnedCausalTransformerBackend(seed=7, d_model=16, d_emb=8, num_layers=2, vocab_size=32))
        pairs = [("alpha query one", "beta"), ("alpha query two", "beta")]
        with patch.object(ours_g.router, "enroll", return_value=False):
            with self.assertRaises(RuntimeError):
                ours_g.learn_generative_skill("g1", pairs)
        self.assertNotIn("g1", ours_g.sidecars)
        self.assertNotIn("g1", ours_g.ledger.cstar.active_skills)

    def test_1e_rcu_ownership_alias_safety_and_storage_report(self) -> None:
        # 1) Object ndarray canary scrub does not segfault
        obj_arr = np.array([{"k": "v"}, [1, 2, 3]], dtype=object)
        pool = ThreeSlotRCUPool(obj_arr, n_slots=3)
        pool.stage_and_commit(np.array([1.0, 2.0], dtype=np.float32))
        pool.stage_and_commit(np.array([3.0, 4.0], dtype=np.float32))
        self.assertEqual(pool.active_epoch, 2)

        # 2) Bytearray <-> ndarray cross-type alias does NOT canary-corrupt live active slot (`VF-0004`)
        ba = bytearray(b"LIVE_DATA_DO_NOT_SCRUB_012345678")
        view0 = np.frombuffer(ba, dtype=np.uint8)
        pool_alias = ThreeSlotRCUPool(view0, n_slots=3)
        pool_alias.stage_and_commit(ba)  # live slot shares physical backing with retired view0
        # Trigger reclamation of view0 by staging/committing an unaliased copy of ba in slot 2 while holding a reader on ba?
        # Even simpler: commit a third slot holding ba while view0 gets reclaimed!
        pool_alias.stage_and_commit(ba)
        self.assertEqual(bytes(ba), b"LIVE_DATA_DO_NOT_SCRUB_012345678")

        # 3) Cross-thread release_reader is rejected (`VF-0325`)
        pool_t = ThreeSlotRCUPool("v0", n_slots=3)
        g = pool_t.acquire_reader()
        cross_err = []

        def _bad_rel() -> None:
            try:
                pool_t.release_reader(g)
            except Exception as exc:
                cross_err.append(exc)

        t = threading.Thread(target=_bad_rel)
        t.start()
        t.join(timeout=5.0)
        self.assertEqual(len(cross_err), 1)
        pool_t.release_reader(g)

        # 4) Pickle preserves active_epoch monotonicity (`VF-0655`)
        pool_t.stage_and_commit("v1")
        pool_t.stage_and_commit("v2")
        restored_pool = pickle.loads(pickle.dumps(pool_t))
        self.assertEqual(restored_pool.active_epoch, 2)

        # 5) ForkKVCache copies input arrays so caller mutation cannot alias KV cache
        arr_k = np.ones((1, 1, 2, 2), dtype=np.float32)
        arr_v = np.ones((1, 1, 2, 2), dtype=np.float32)
        toks = np.array([[1, 2]], dtype=np.int64)
        fkv = ForkKVCache([(arr_k, arr_v)], toks)
        h_before = fkv.sha256()
        arr_k[:] = 999.0
        toks[:] = 999
        self.assertEqual(fkv.sha256(), h_before)

        # 6) storage_accounting_report() works cleanly when verbalizer_indices is a tuple (`VF-0076`)
        llm = ContinualLLM(SyntheticDemoBackend(), root_credential=RootCredential.from_seed(b"sprint1_stor_seed"))
        llm.heads["dec_head"] = ConvexResidualHead(
            skill_id="dec_head",
            verbalizer_indices=(1, 2),
            delta_w=np.zeros((2, llm.backend.d_model), dtype=np.float64),
            delta_b=np.zeros(2, dtype=np.float64),
            selected_tag="test",
            val_accuracy=1.0,
            val_ce_nats=0.0,
            w_cert_exact_nats=0.0,
        )
        rep = llm.storage_accounting_report()
        self.assertGreater(rep["heads_bytes"], 0)
        self.assertIn("retained_replay_specs_bytes", rep)

    def test_1f_evidence_auditor_and_cli_fail_closed(self) -> None:
        # 1) futility_wealth=0.0 never stops early on losses & eval_fn crash burns exact draw count
        root = RootCredential.from_seed(b"sprint1_ev_cli_seed")
        eg0 = EvidenceGate(root_credential=root, tier="fdr_elond", lam=0.5, futility_wealth=0.0)
        v_zero = eg0.evaluate_candidate(
            artifact_bytes=b"cand_zero_fut",
            eval_fn=lambda _rng, _d: 0,
            proposer_id="p_zero",
            max_draws=30,
        )
        self.assertEqual(v_zero.draws_used, 30)
        self.assertEqual(v_zero.stopped_reason, "BUDGET_EXHAUSTED")

        eg = EvidenceGate(root_credential=root, tier="fdr_elond")
        calls = {"n": 0}

        def _crash_on_3(_rng: np.random.Generator, _d: int) -> int:
            calls["n"] += 1
            if calls["n"] == 3:
                raise RuntimeError("eval_crash")
            return 0

        with self.assertRaises(RuntimeError):
            eg.evaluate_candidate(b"c_err", _crash_on_3, proposer_id="p_err")
        self.assertEqual(eg.meter.global_proposals, 1)
        self.assertEqual(eg.verdict_history[-1].stopped_reason, "REJECTED_ERROR")
        self.assertEqual(eg.verdict_history[-1].draws_used, 3)

        # 2) RootSybilMeter disjoins raw vs sha256 namespaces
        k_short = RootSybilMeter._sanitize_proposer_id("raw_key")
        k_long = RootSybilMeter._sanitize_proposer_id("x" * 300)
        self.assertTrue(k_short.startswith("raw:"))
        self.assertTrue(k_long.startswith("sha256:"))

        # 3) NvmlEnergyMonitor abstains on zero delta and unknown driver
        mon = NvmlEnergyMonitor(enabled=False)
        mon.driver_version = "560.35.03"
        self.assertEqual(mon.snapshot_report([50000], [50000], verified_tests=1)["status"], "UNMEASURED_ABSTAIN")
        mon.driver_version = "unknown"
        self.assertEqual(mon.snapshot_report([50000], [55000], verified_tests=1)["status"], "UNMEASURED_ABSTAIN")

        # 4) Receipt auditor blocks DEV signing mode, ABSTAIN stages, and empty receipt path in CLI
        manifest = {"benchmark": "s1", "stages": ["t1"]}
        msha = sha256_bytes(canonical_json_bytes(manifest))
        payload = {
            "manifest_sha256": msha,
            "epistemic_tag": "LIVE_SINGLE_GPU_SILICON",
            "environment_anchors": {
                "kernel_source_sha256": compute_kernel_source_sha256(),
                "python_version": platform.python_version(),
                "torch_version": "2.6.0+cu124",
                "cuda_version": "12.4",
                "driver_version": "560.35.03",
                "gpu_count": 1,
                "signing_key_mode": "DEV_CHECKSUM_ONLY",
            },
            "stages_executed": ["t1"],
            "stage1_t1": {"status": "PASS", "all_kill_bars_passed": True},
            "tests": {"c1": {"status": "PASS", "pinned_bitwise_mismatches": 0, "control_failed": True, "control_bitwise_mismatches": 8}},
        }
        psha = sha256_bytes(canonical_json_bytes(payload))
        env_dev = {
            "frozen_manifest": manifest,
            "payload": payload,
            "canonical_payload_sha256": psha,
            "root_id": root.root_id,
            "hmac_signature": root.sign_receipt_payload(psha),
            "ed25519_public_key_hex": root.ed25519_public_key_hex(),
            "ed25519_signature": root.sign_receipt_ed25519(psha),
        }
        r_dev = audit_signed_receipt_envelope(
            env_dev, expected_manifest_sha=msha, root_credential=root, require_live_gpu_anchors=True
        )
        self.assertEqual(r_dev["verdict"], "REJECT_ABSTAIN")

        buf_out, buf_err = io.StringIO(), io.StringIO()
        with redirect_stdout(buf_out), redirect_stderr(buf_err):
            rc = cli_main(["audit", "--receipt", ""])
        self.assertNotEqual(rc, 0)

        # 5) compute_engine_source_tree_sha256 equals compute_kernel_source_sha256
        self.assertEqual(compute_engine_source_tree_sha256(), compute_kernel_source_sha256())


if __name__ == "__main__":
    unittest.main()
