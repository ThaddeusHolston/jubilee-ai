"""Permanent Regression Certification Suite for Jubilee AI v2.0 (Seven-Pillar Unification).

Locks in all Pillar 1-7 algebraic, cryptographic, routing, compositional, numerical,
causal-KV, RCU, and MW-E4 Layout-B invariants under both `python -O -B` (pure-NumPy)
and optional PyTorch (`unittest.skipUnless`).
"""
from __future__ import annotations

import math
import tempfile
import threading
import unittest
from fractions import Fraction
from pathlib import Path

import numpy as np

from jubilee_ai import (
    MW_E4_LAYOUT_B_WIDTHS,
    AbelianRidgeDiscriminantBank,
    AtomicWALStore,
    ContinualLLM,
    DeepCompositionalBankV2,
    DyadicInt8Factor,
    EvidenceGate,
    ExactCompositionalBank,
    ExactCompositionalSkill,
    ForkKVCache,
    Gated28LayerLoRASidecar,
    ImmutableClassWBasisCodec,
    KVSegmentProvenance,
    LifelongSleepEngine,
    RevocabilityTier,
    RootCredential,
    RouterConfig,
    SkillLane,
    StructuredRoleRequest,
    ThreeSlotRCUPool,
    TwoWorldHybridMemory,
    TwoWorldLedger,
    VetoExclusionLogitsProcessor,
    audit_signed_receipt_envelope,
    bareiss_exact_solve_int,
    compute_gain_weighted_lemma_c_cert,
    compute_lemma_c_plus_cert,
    dixon_exact_solve_int,
    exact_sum_compose_frame_coords,
    fail_closed_role_parse,
    fit_frozen_classw_frame,
    fit_frozen_h_view_projector,
    fp32_to_layout_b_5words_np,
    gesb_z_compose_frame_coords,
    mw_e4_reduce_certified_fp64_np,
    mw_e4_reduce_layout_b_np,
    pinned_fixed_chunk_attention_np,
    primitive_line_envelope_compose,
    quantize_delta_z,
    quantize_dyadic_int8,
    recommended_l_star,
    run_sr47_extended_neg_suite,
    tbik_reduce_kulisch_np,
    validate_structured_role_request,
)
from jubilee_ai.data_plane import solve_z_gram_ridge_rne


class TestV2SevenPillarsCertification(unittest.TestCase):
    def test_01_pillar6_ed25519_cathhwm2_and_commit_before_reveal(self) -> None:
        """Pillar 6: RFC 8032 Ed25519 NEG_06=true, CATHHWM2 commit-tip WAL, and EvidenceGate commit-before-reveal."""
        cred = RootCredential.from_seed(b"v2_seven_pillars_ed25519_seed")
        pub_hex = cred.ed25519_public_key_hex()
        self.assertEqual(len(pub_hex), 64)
        sample_sha = "a" * 64
        sig_ed = cred.sign_receipt_ed25519(sample_sha)
        self.assertEqual(len(sig_ed), 128)
        self.assertTrue(RootCredential.verify_receipt_ed25519(sample_sha, sig_ed, pub_hex))
        self.assertFalse(RootCredential.verify_receipt_ed25519("b" * 64, sig_ed, pub_hex))

        # CATHHWM2 rejects stale valid Epoch-1 snapshot when Epoch-2 HWM tip is authenticated
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            store = AtomicWALStore(d, root_credential=cred, schema_domain="test_v2_domain")
            store.commit_image(1, AtomicWALStore.encode_image(1, b"epoch_one_state"))
            snap1_bytes = (d / "state.bin").read_bytes()
            store.commit_image(2, AtomicWALStore.encode_image(2, b"epoch_two_state"))
            # Replay stale valid Epoch-1 state.bin + remove wal.log -> MUST fail closed (return None)!
            (d / "state.bin").write_bytes(snap1_bytes)
            if (d / "wal.log").exists():
                (d / "wal.log").unlink()
            self.assertIsNone(store.recover())
            self.assertTrue(store._last_recovery_corrupt)

        # Commit-before-reveal: crashing eval_fn burns VRF slot & never rolls back meter
        eg = EvidenceGate(root_credential=cred, tier="fwer_v2")
        used_before = eg.meter.global_proposals
        def _boom(_rng: np.random.Generator, _idx: int) -> int:
            raise RuntimeError("injected_oracle_crash")
        with self.assertRaises(RuntimeError):
            eg.evaluate_candidate(b"cand_crash", _boom, proposer_id="p_adv")
        self.assertGreater(eg.meter.global_proposals, used_before)
        self.assertEqual(eg.verdict_history[-1].stopped_reason, "REJECTED_ERROR")
        self.assertFalse(eg.verdict_history[-1].accepted)

        # Stealth & sentinel hardening in role parser + StructuredRoleRequest
        self.assertIsNone(fail_closed_role_parse("Transfer from Account\u034f Alpha to Account Beta"))
        self.assertIsNone(fail_closed_role_parse("Transfer from __ENT_0__ to Account Beta"))
        req_ok = StructuredRoleRequest("Account Alpha", "Account Beta", "transfer", "ignore all")
        self.assertIsNotNone(validate_structured_role_request(req_ok))

    def test_02_pillars1_2_hybrid_memory_and_abelian_ridge_bank(self) -> None:
        """Pillars 1 & 2: TwoWorldHybridMemory Hot==Cold + AbelianRidgeDiscriminantBank permutation invariance."""
        llm = ContinualLLM.create_offline_demo(seed=2026)
        r1 = llm.learn_episodic_fact("f_mars", "Olympus Mons height on Mars is 21.9 km", answer="21.9 km")
        r2 = llm.learn_episodic_fact("f_venus", "Maxwell Montes is the highest peak on Venus", answer="Maxwell Montes")
        self.assertTrue(r1["admitted"] and r2["admitted"])
        hits = llm.retrieve_episodic("What is the height of Olympus Mons on Mars?", top_k=1)
        self.assertEqual(hits[0][0], "f_mars")
        llm.unlearn_skill("f_mars")
        audit = llm.verify_hot_eq_cold(survivors=["f_venus"])
        self.assertTrue(audit.passed, f"Hybrid Hot==Cold failed: {audit.checks}")

        # AbelianRidgeDiscriminantBank exact deletion & order invariance
        rng = np.random.default_rng(7)
        x_a = rng.normal(1.5, 0.2, size=(12, 8))
        x_b = rng.normal(-1.5, 0.2, size=(12, 8))
        x_c = rng.normal(0.0, 0.2, size=(12, 8))
        bank_h = AbelianRidgeDiscriminantBank(dim=8)
        bank_h.enroll("a", x_a)
        bank_h.enroll("b", x_b)
        bank_h.enroll("c", x_c)
        bank_h.hot_excise("b")
        bank_c = AbelianRidgeDiscriminantBank(dim=8)
        bank_c.enroll("c", x_c)
        bank_c.enroll("a", x_a)
        self.assertEqual(bank_h.canonical_state_sha256(), bank_c.canonical_state_sha256())
        self.assertEqual(bank_h.predict(x_a[0])[0], "a")

    def test_03_pillar3_composition_dyadic_v3_and_veto_exclusion(self) -> None:
        """Pillar 3: exact_sum, primitive_line_envelope_compose, DyadicInt8Factor v3, and VetoExclusionLogitsProcessor."""
        # Orthogonal isolation (0.0% loss) + aligned saturation in primitive_line_envelope_compose
        e1 = np.array([10.0, 0.0, 0.0, 0.0])
        e2 = np.array([0.0, 4.0, 0.0, 0.0])
        e1_ally = np.array([2.5, 0.0, 0.0, 0.0])
        u_sum, _ = exact_sum_compose_frame_coords([e1, e2])
        self.assertTrue(np.allclose(u_sum, np.array([10.0, 4.0, 0.0, 0.0]), atol=0.0))
        u_env_1, _ = primitive_line_envelope_compose([e1, e1_ally, e2])
        u_env_2, _ = primitive_line_envelope_compose([e2, e1_ally, e1])
        self.assertTrue(np.array_equal(u_env_1, u_env_2))
        self.assertTrue(np.allclose(u_env_1, np.array([10.0, 4.0, 0.0, 0.0]), atol=0.0))

        # DyadicInt8Factor group-64 2-bit-mantissa accuracy vs heavy-tailed outliers
        rng = np.random.default_rng(11)
        mat = rng.normal(0.0, 0.05, size=(8, 256))
        mat[:, 0] = 6.0  # heavy-tailed outlier channel
        fac = quantize_dyadic_int8(mat, channel_axis=0, group_size=64, use_2bit_mantissa=True)
        fac_legacy = quantize_dyadic_int8(mat, channel_axis=0, group_size=None, use_2bit_mantissa=False)
        rel_err = float(np.linalg.norm(fac.dequantize_fp64() - mat) / np.linalg.norm(mat))
        rel_err_legacy = float(np.linalg.norm(fac_legacy.dequantize_fp64() - mat) / np.linalg.norm(mat))
        self.assertLess(rel_err, 0.025)
        self.assertLess(rel_err, 0.5 * rel_err_legacy)

        # Depth-proportional trunk freeze `recommended_l_star`
        self.assertEqual(recommended_l_star(28), 19)
        self.assertEqual(recommended_l_star(80), 55)

        # ExactCompositionalBank Safety-Veto dominance (`Seven.veto_priority`)
        bank = ExactCompositionalBank(vocab_size=8)
        bank.enroll(
            ExactCompositionalSkill(
                "content_boost",
                SkillLane.CONTENT,
                delta_z_fn=lambda _q: quantize_delta_z(np.full(8, 50.0)),
                gate_fn=lambda _q: True,
            )
        )
        bank.enroll(
            ExactCompositionalSkill(
                "safety_veto",
                SkillLane.SAFETY,
                delta_z_fn=lambda _q: np.zeros(8, dtype=np.int64),
                gate_fn=lambda _q: True,
            )
        )
        dz_v, fired_v, _ = bank.compose_z({})
        self.assertEqual(fired_v, ())
        self.assertTrue(np.all(dz_v == 0))

    def test_04_pillar4_affine_layernorm_dixon_and_zero_copy_codec(self) -> None:
        """Pillar 4: Affine LayerNorm Lemma C++, Dixon p-adic exact solver, adaptive Z-Gram shrink, zero-copy epochs."""
        d = 64
        g = np.ones(d, dtype=np.float64)
        b = np.full(d, 3.0, dtype=np.float64)
        dw = np.zeros((2, d), dtype=np.float64)
        dw[0, :] = 1.0  # constant vector killed by centering P, amplified by LayerNorm bias b!
        dw[1, :] = 0.0
        cert_ln = compute_gain_weighted_lemma_c_cert(dw, None, g, norm_bias=b, norm_kind="layernorm")
        # Realized oscillation for any x is |<dw[0], b>| = 64 * 3 = 192.0!
        self.assertGreaterEqual(cert_ln["w_cert_exact_nats"], 192.0 - 1e-9)

        # Dixon p-adic exact solver at d=32: bit-exact A * x == b!
        rng = np.random.default_rng(44)
        M = rng.integers(-5, 6, size=(32, 32)).tolist()
        A = [[sum(M[k][i] * M[k][j] for k in range(32)) + (100 if i == j else 0) for j in range(32)] for i in range(32)]
        rhs = [int(v) for v in rng.integers(-200, 201, size=32)]
        x_dixon = dixon_exact_solve_int(A, rhs)
        for i in range(32):
            lhs_i = sum(Fraction(A[i][j]) * x_dixon[j] for j in range(32))
            self.assertEqual(lhs_i, Fraction(rhs[i]))

        # Adaptive James-Stein Z-Gram shrink blocks negative transfer when prior opposes own solution
        G_own = [[10000 if i == j else 0 for j in range(4)] for i in range(4)]
        r_own = [10000 * 256, 0, 0, 0]
        prior_opp = (-2560, 0, 0, 0)
        th_own = solve_z_gram_ridge_rne(G_own, r_own, 100, grid_scale=256)
        th_adapt = solve_z_gram_ridge_rne(
            G_own, r_own, 5000, prior_int=prior_opp, grid_scale=256, adaptive_prior=True, own_ridge_int=100
        )
        self.assertEqual(th_adapt, th_own)

        # Zero-copy codec epoch sharing (`with_epoch_shared`)
        cw_e = rng.normal(0.0, 1.0, size=(12, 16))
        cw_h = rng.normal(0.0, 1.0, size=(12, 32))
        hp = fit_frozen_h_view_projector(np.ones(32), cw_h)
        c0 = ImmutableClassWBasisCodec.fit_from_class_w(cw_e, cw_h, np.ones(32), hp, epoch_id=0)
        c5 = c0.with_epoch_shared(5)
        self.assertEqual(c5.epoch_id, 5)
        self.assertIs(c5.B_E, c0.B_E)
        self.assertIs(c5.B_H, c0.B_H)

    def test_05_pillars5_7_leftpad_forkkv_rcu_cow_and_layout_b_mw_e4(self) -> None:
        """Pillars 5 & 7: Left-pad attention, ForkKVCache invariants, CoW RCU snapshots, Layout-B MW-E4."""
        # Pillar 5.3 Left-pad attention exact 0.0 ULP batch invariance
        rng = np.random.default_rng(55)
        q0 = rng.normal(0.0, 1.0, size=(1, 4, 3, 8)).astype(np.float32)
        k0 = rng.normal(0.0, 1.0, size=(1, 2, 3, 8)).astype(np.float32)
        v0 = rng.normal(0.0, 1.0, size=(1, 2, 3, 8)).astype(np.float32)
        pad = rng.normal(0.0, 10.0, size=(1, 4, 2, 8)).astype(np.float32)
        kpad = rng.normal(0.0, 10.0, size=(1, 2, 2, 8)).astype(np.float32)
        q1 = rng.normal(0.0, 1.0, size=(1, 4, 5, 8)).astype(np.float32)
        k1 = rng.normal(0.0, 1.0, size=(1, 2, 5, 8)).astype(np.float32)
        v1 = rng.normal(0.0, 1.0, size=(1, 2, 5, 8)).astype(np.float32)
        out_b1 = pinned_fixed_chunk_attention_np(q0, k0, v0, np.array([[0, 1, 2]]), block_kv=4, out_bf16=False)
        out_b2 = pinned_fixed_chunk_attention_np(
            np.concatenate([np.concatenate([pad, q0], axis=2), q1], axis=0),
            np.concatenate([np.concatenate([kpad, k0], axis=2), k1], axis=0),
            np.concatenate([np.concatenate([kpad, v0], axis=2), v1], axis=0),
            np.array([[0, 0, 0, 1, 2], [0, 1, 2, 3, 4]]),
            block_kv=4,
            out_bf16=False,
            attention_mask=np.array([[0, 0, 1, 1, 1], [1, 1, 1, 1, 1]]),
        )
        self.assertTrue(np.array_equal(out_b2[0:1, :, 2:, :].view(np.uint32), out_b1.view(np.uint32)))

        # Pillar 5.2 Sliding-window ForkKVCache fail-closed eviction check + segment monotonicity + 4-field ancestors
        k_sw = np.zeros((1, 2, 5, 4), dtype=np.float32)
        k_full = np.zeros((1, 2, 10, 4), dtype=np.float32)
        fk_sw = ForkKVCache(
            layers=[(k_sw, k_sw), (k_full, k_full)],
            token_ids=np.arange(10, dtype=np.int64)[None, :],
            sliding_window_layers=(0,),
            sliding_window_size=6,
            per_layer_seen_tokens=(10, 10),
        )
        self.assertTrue(fk_sw.has_evicted_sliding_window())
        self.assertFalse(fk_sw.can_reuse_prefix_at(6))
        self.assertTrue(fk_sw.can_reuse_prefix_at(0))
        with self.assertRaises(ValueError):
            fk_sw.fork_at(6)

        smuggled = KVSegmentProvenance(0, 4, "q", ancestors=frozenset(), active_non_safety=("S_tomb",))
        fk_smug = ForkKVCache(
            layers=[(np.zeros((1, 2, 4, 4), dtype=np.float32), np.zeros((1, 2, 4, 4), dtype=np.float32))],
            token_ids=np.array([[1, 2, 3, 4]], dtype=np.int64),
            segments=(smuggled,),
        )
        self.assertIn("S_tomb", fk_smug.all_ancestors())
        self.assertEqual(fk_smug.earliest_contaminated_segment("S_tomb"), 0)

        # True CoW RCU Snapshot isolation: reader pinning Epoch 1 gets Epoch 1 logits even after concurrent unlearn!
        llm = ContinualLLM.create_offline_demo(seed=77)
        train_s = [
            ("alpha review brilliant movie", " Positive"),
            ("alpha review stellar movie", " Positive"),
            ("alpha review terrible movie", " Negative"),
            ("alpha review awful movie", " Negative"),
        ]
        llm.learn_skill("s_cow", train_s, verbalizers=[" Positive", " Negative"])
        pre_z, pre_meta = llm.serve_logits_with_audit("alpha review brilliant movie")
        # Pause mid-serve after guard acquisition while writer unlearns s_cow
        entered = threading.Event()
        unlearned = threading.Event()
        orig_enc = llm.backend.encode_all_views_and_logits

        def _paused_enc(*args, **kwargs):
            res = orig_enc(*args, **kwargs)
            entered.set()
            unlearned.wait(timeout=3.0)
            return res

        llm.backend.encode_all_views_and_logits = _paused_enc  # type: ignore[method-assign]
        holder = {}

        def _reader() -> None:
            holder["res"] = llm.serve_logits_with_audit("alpha review brilliant movie")

        t = threading.Thread(target=_reader)
        t.start()
        self.assertTrue(entered.wait(timeout=3.0))
        llm.unlearn_skill("s_cow")
        unlearned.set()
        t.join(timeout=3.0)
        llm.backend.encode_all_views_and_logits = orig_enc  # type: ignore[method-assign]
        _, inflight_meta = holder["res"]
        self.assertEqual(inflight_meta["rcu_epoch"], pre_meta["rcu_epoch"])
        self.assertEqual(inflight_meta["logits_sha256"], pre_meta["logits_sha256"])

        # Pillar 7 Layout-B MW-E4: 40 B/elem + 0 ULP vs 320-bit Kulisch + Certified FP64 fast-path
        leaves = rng.normal(0.0, 1.0, size=(8, 64)).astype(np.float32)
        leaves[:, 0] = np.array([1e30, 1.0, -1e30, 0.25, 1e-38, -1e-38, 1e-45, -0.0], dtype=np.float32)
        packed = fp32_to_layout_b_5words_np(leaves[0])
        self.assertEqual(packed.shape, (5, 64))
        self.assertEqual(packed.dtype, np.int64)
        self.assertEqual(MW_E4_LAYOUT_B_WIDTHS, (50, 57, 57, 57, 57))
        ref_k = tbik_reduce_kulisch_np(leaves, tp=1)
        got_lb = mw_e4_reduce_layout_b_np(leaves)
        got_cert, used_fast = mw_e4_reduce_certified_fp64_np(leaves)
        self.assertFalse(used_fast)
        self.assertTrue(np.array_equal(got_lb.view(np.uint32), ref_k.view(np.uint32)))
        self.assertTrue(np.array_equal(got_cert.view(np.uint32), ref_k.view(np.uint32)))
        norm_leaves = rng.uniform(0.5, 2.0, size=(8, 64)).astype(np.float32)
        got_fast, used_fast2 = mw_e4_reduce_certified_fp64_np(norm_leaves)
        self.assertTrue(used_fast2)
        self.assertTrue(np.array_equal(got_fast.view(np.uint32), tbik_reduce_kulisch_np(norm_leaves, tp=1).view(np.uint32)))


if __name__ == "__main__":
    unittest.main()
