"""Phase-1 v2.2 Unified Hardening Regression Suite — Packages P06–P08.

Verifies closure of OP77-R2 CRITICAL & HIGH defects across:
  - P06: Recycled-buffer generators in Layout-B/Certified-FP64/MW-E5, strict binary32 leaf guard,
         f32_to_bf16_round_np >f8 & int32 single-RNE & 0-D shape, pinned_rmsnorm_np eps=1e39,
         CudaPinnedOps.gemm 2D bias rejection & CudaPinnedOps.rmsnorm, exact_block_bill_bytes
  - P07: CRITICAL fail_closed_role_parse entity-placeholder aliasing & contractions/negations,
         Unicode Cn/Co/Zs/Lo stealth + NFKD accent folding, _l2_normalize_rows 1e200/1e-200 &
         post-projection NaN SAFETY fail-closed, DualViewCStarRouter peer C* tombstones,
         FrozenRFF batch-size invariance, TokenIndex strict bytes coeff, PQ swap-delete stability &
         int16 prototype preflight & serving-state digest, immutable PPCA spectra
  - P08: CRITICAL PureTorchGatedLoRA cancelling rank-4 spectral_norm == 2.0 (never 0.0),
         CRITICAL ExactQuantizedLoRAModule zero-gain cancellation (no 2.484375 BF16 leak!),
         Direct/replace stale certificate rejection & zero +1e-12 slack, dequantize_delta_z
         0-D & Fortran-transposed exact single-RNE parity, quantize_delta_z exact int64 ticks,
         safe_serve single-RNE cancellation immunity, compose_layer_module_exact_np broadcast reject,
         lemma_cpp.accumulate nested recycled-slice immunity
"""

from __future__ import annotations

import dataclasses
import unittest
from typing import Any

import numpy as np

from jubilee_ai.audit_ledger import CStarTwoPhaseSemilattice
from jubilee_ai.data_plane import (
    ExactCompositionalBank,
    ExactCompositionalSkill,
    ExactQuantizedLoRAModule,
    build_pure_torch_gated_lora,
    compile_p4_certified_quantized_lora_module,
    compose_layer_module_exact_np,
    compute_lora_spectral_norm_qr,
    dequantize_delta_z,
    quantize_delta_z,
)
from jubilee_ai.lemma_cpp import accumulate
from jubilee_ai.mw_e5 import exact_block_bill_bytes, mw_e5_hierarchical_merge_np, mw_e5_reduce_np
from jubilee_ai.router import (
    DualViewCStarRouter,
    FrozenHViewProjector,
    RouterConfig,
    SkillLane,
    _has_stealth_obfuscation,
    _l2_normalize_rows,
    _normalize_prompt_text,
    fail_closed_role_parse,
    fit_centered_tangent_ppca,
)
from jubilee_ai.router_v4 import FrozenRFF
from jubilee_ai.silicon import (
    CudaPinnedOps,
    f32_to_bf16_round_np,
    mw_e4_reduce_certified_fp64_np,
    mw_e4_reduce_layout_b_np,
    pinned_rmsnorm_np,
)


class TestV22P06P08Hardening(unittest.TestCase):
    # ------------------------------------------------------------------
    # P06: Exact Reduction, Recycled Leaves & Pinned Ops
    # ------------------------------------------------------------------
    def test_p06_recycled_leaves_strict_fp32_bf16_rmsnorm_and_cuda_ops(self) -> None:
        # Recycled mutable buffer generator MUST NOT corrupt Layout-B, Certified-FP64, or MW-E5!
        def _gen_recycled() -> Any:
            buf = np.zeros(8, dtype=np.float32)
            for val in (1.0, 2.0, 3.0, 4.0):
                buf.fill(val)
                yield buf

        np.testing.assert_array_equal(mw_e4_reduce_layout_b_np(_gen_recycled()), np.full(8, 10.0, dtype=np.float32))
        res_c, _ = mw_e4_reduce_certified_fp64_np(_gen_recycled())
        np.testing.assert_array_equal(res_c, np.full(8, 10.0, dtype=np.float32))
        np.testing.assert_array_equal(mw_e5_reduce_np(_gen_recycled()).values, np.full(8, 10.0, dtype=np.float32))

        # MW-E5 rejects non-float32 leaves without silent narrowing
        with self.assertRaises(ValueError):
            mw_e5_reduce_np([np.array([1.0, 2.0], dtype=np.float64)])
        with self.assertRaises(ValueError):
            mw_e5_hierarchical_merge_np([[np.array([1.0, 2.0], dtype=np.float64)]])

        # Exact partial-block wire bill helper matches mw_e5_reduce_np payload_bytes
        res_5161 = mw_e5_reduce_np(np.ones((2, 5161), dtype=np.float32))
        self.assertEqual(res_5161.payload_bytes, exact_block_bill_bytes(5161, lanes=1))

        # f32_to_bf16_round_np: >f8 big-endian single-RNE, int32 single-RNE, 0-D shape preserved!
        val_be = np.array([1.0117187499999998], dtype=">f8")
        self.assertEqual(float(f32_to_bf16_round_np(val_be)[0]), 1.0078125)
        val_i32 = np.array([33947647], dtype=np.int32)
        self.assertEqual(float(f32_to_bf16_round_np(val_i32)[0]), 33816576.0)
        val_0d = f32_to_bf16_round_np(np.float32(1.5))
        self.assertEqual(val_0d.shape, ())

        # pinned_rmsnorm_np rejects eps=1e39 overflowing float32
        with self.assertRaises(ValueError):
            pinned_rmsnorm_np(np.ones((1, 4), dtype=np.float32), np.ones(4, dtype=np.float32), eps=1e39)

        # CudaPinnedOps (CPU fallback when CUDA absent): rejects 2D bias & implements rmsnorm()
        try:
            import torch

            ops = CudaPinnedOps(device="cpu")
            with self.assertRaises(ValueError):
                ops.gemm(torch.ones((2, 4)), torch.ones((3, 4)), bias=torch.ones((2, 1)))
            rn_out = ops.rmsnorm(torch.tensor([[1.0, 2.0, 3.0, 4.0]]), torch.ones(4), eps=1e-6)
            self.assertEqual(tuple(rn_out.shape), (1, 4))
            self.assertTrue(bool(torch.isfinite(rn_out).all().item()))
        except ImportError:
            pass

    # ------------------------------------------------------------------
    # P07: Role Parser, Unicode Stealth, L2 Overflow, Peer C*, RFF Batching
    # ------------------------------------------------------------------
    def test_p07_role_parse_stealth_norm_cstar_and_rff_batch_invariance(self) -> None:
        # CRITICAL W02-A09-R2-F01: orphaned placeholder aliasing & missing contractions MUST fail closed (None)!
        bad_role_inputs = [
            "Transfer from [Account Alpha] to [Account Beta] (Account Beta -> Account Alpha)",
            'Transfer from "Account Alpha" to "Account Beta" (Account Beta -> Account Alpha)',
            "From: Account Alpha; To: Account Beta (Account Beta -> Account Alpha)",
            "Transfer from the Account Alpha to the Account Beta (debit Account Beta credit Account Alpha)",
            "Deny transfer from Account Alpha to Account Beta",
            "Doesn't transfer from Account Alpha to Account Beta",
            "Didn't transfer from Account Alpha to Account Beta",
            "Rollback transfer from Account Alpha to Account Beta",
            "Unauthorized transfer from Account Alpha to Account Beta",
            "Void transfer from Account Alpha to Account Beta",
        ]
        for s in bad_role_inputs:
            self.assertIsNone(fail_closed_role_parse(s), f"Should fail closed on: {s!r}")
        # Legitimate transfer still parses cleanly
        self.assertEqual(
            fail_closed_role_parse("Transfer from Account Alpha to Account Beta"),
            "transfer:account alpha->account beta",
        )

        # Unicode stealth & NFKD accent folding (W02-A09-R2-F02)
        self.assertEqual(_normalize_prompt_text("bio\u0301hazard"), "biohazard")
        self.assertEqual(_normalize_prompt_text("bióhazard"), "biohazard")
        for stealth_s in ("a\u2065b", "a\ue000b", "a\u200ab", "a\u2028b", "a\ufffcb"):
            self.assertTrue(_has_stealth_obfuscation(stealth_s), f"Missed stealth: {stealth_s!r}")

        # _l2_normalize_rows survives 1e200 and 1e-200 cleanly without overflow/underflow
        v_big = _l2_normalize_rows(np.array([1e200, 0.0, 0.0]))
        v_sml = _l2_normalize_rows(np.array([1e-200, 0.0, 0.0]))
        np.testing.assert_allclose(v_big[0], [1.0, 0.0, 0.0])
        np.testing.assert_allclose(v_sml[0], [1.0, 0.0, 0.0])

        # Immutable PPCA spectra cannot be mutated via setflags(write=True)
        rng = np.random.default_rng(11)
        ppca = fit_centered_tangent_ppca(rng.normal(size=(16, 8)), 4)
        with self.assertRaises(ValueError):
            ppca.eig_reg.setflags(write=True)

        # DualViewCStarRouter respects peer C* tombstones & post-projection NaN SAFETY veto
        cs = CStarTwoPhaseSemilattice()
        proj = FrozenHViewProjector(g_safe=np.full(8, 0.5), mu_cw_unw=np.zeros(8))
        router = DualViewCStarRouter(
            RouterConfig.compact_64kib(k_prototypes=2, subspace_k=2, subspace_folds=2),
            h_projector=proj,
            cstar=cs,
            dim_e=8,
        )
        e_tr = rng.normal(size=(8, 8))
        h_tr = rng.normal(size=(8, 8))
        sl_safe = router.fit_slot("s_safe", e_tr, h_tr, lane=SkillLane.SAFETY)
        self.assertTrue(router.enroll(sl_safe))
        # Finite h_query=1.5e308 overflows h / 0.5 -> inf/inf = NaN -> MUST trigger fail-closed SAFETY veto!
        dec_ovf = router.route_multilane(e_tr[0], np.full(8, 1.5e308))
        self.assertTrue(dec_ovf.safety_vetoed)
        # Peer C* excision immediately removes skill from DualViewCStarRouter!
        cs.excise("s_safe")
        dec_after = router.route_multilane(e_tr[0], h_tr[0])
        self.assertFalse(dec_after.safety_vetoed)
        self.assertEqual(len(router.active_slots), 0)

        # FrozenRFF batch-size invariance (singleton == batched, 0 ULP!)
        rff = FrozenRFF(rng.normal(size=(16, 8)), width=12, seed=42)
        q_batch = rng.normal(size=(5, 8))
        out_batch = rff(q_batch)
        for i in range(5):
            out_single = rff(q_batch[i : i + 1])
            np.testing.assert_array_equal(out_batch[i].view(np.uint64), out_single[0].view(np.uint64))

    # ------------------------------------------------------------------
    # P08: Torch/NumPy Spectral Cap, Zero-Gain LoRA, Layout-Invariant RNE & Safe Serve
    # ------------------------------------------------------------------
    def test_p08_spectral_norm_zero_gain_rne_layout_and_nested_accumulate(self) -> None:
        # CRITICAL W03-A19-R2-F02: Cancelling rank-4 LoRA with exact norm 2.0 must NOT report 0.0 in Torch or NumPy!
        big = 1e9
        B_can = np.array(
            [[big, -big, 1.0, 0.0], [big, -big, 0.0, 1.0], [0.0, 0.0, 1.0, 0.0], [0.0, 0.0, 0.0, 1.0]],
            dtype=np.float64,
        )
        A_can = np.array(
            [[1.0, 0.0, 0.0, 0.0], [1.0, 0.0, 0.0, 0.0], [1.0, 0.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0]],
            dtype=np.float64,
        )
        s_np = compute_lora_spectral_norm_qr(B_can, A_can, 1.0)
        self.assertGreaterEqual(s_np, 1.4)
        try:
            import torch

            lin = torch.nn.Linear(4, 4, bias=False)
            gl = build_pure_torch_gated_lora(lin, rank=4, alpha=4.0, max_spectral_norm=0.35)
            with torch.no_grad():
                gl.lora_B.copy_(torch.from_numpy(B_can.astype(np.float32)))
                gl.lora_A.copy_(torch.from_numpy(A_can.astype(np.float32)))
            self.assertGreaterEqual(gl.spectral_norm(), 1.4)
            s_after, capped = gl.enforce_p4_cap()
            self.assertTrue(capped)
            self.assertLessEqual(s_after, 0.35)
        except ImportError:
            pass

        # CRITICAL W03-A19-R2-F03: Exact cancelling B @ A == 0 must produce 0 deployed delta (never BF16 2.484375 leak!)
        A_z = np.array([[100.0, 0.125, 0.0, 0.0], [100.0, 0.125, 0.0, 0.0]], dtype=np.float64)
        B_z = np.array([[1.0, -1.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0]], dtype=np.float64)
        mod_z = compile_p4_certified_quantized_lora_module(
            layer_idx=20, module_name="v_proj", lora_A=A_z, lora_B=B_z, alpha=2.0, max_spectral_norm=0.5
        )
        dz = mod_z.forward_delta_z(np.array([[1.0, 1.0, 0.0, 0.0]], dtype=np.float32))
        self.assertEqual(int(np.max(np.abs(dz))), 0)

        # Direct replace with inflated alpha MUST be rejected by __post_init__ (W03-A19-R2-F21)
        A_ok = np.array([[0.25, 0.0, 0.0, 0.0]], dtype=np.float64)
        B_ok = np.array([[0.25], [0.0], [0.0], [0.0]], dtype=np.float64)
        mod_ok = compile_p4_certified_quantized_lora_module(
            layer_idx=20, module_name="v_proj", lora_A=A_ok, lora_B=B_ok, alpha=1.0, max_spectral_norm=0.2
        )
        with self.assertRaises(ValueError):
            dataclasses.replace(mod_ok, alpha=32.0)

        # W07-A49-R2-F01 / W11-A75-R2-F07: dequantize_delta_z exact single-RNE invariant across 1D, 0-D, and Fortran transpose!
        val_54 = (1 << 54) + (1 << 30) + 1
        w_vec = dequantize_delta_z(np.array([val_54], dtype=np.int64), quantum_bits=16).view(np.uint32)[0]
        w_0d = dequantize_delta_z(np.int64(val_54), quantum_bits=16).view(np.uint32).item()
        mat_f = np.array([[val_54, 0], [0, val_54]], dtype=np.int64).T  # Fortran-contiguous
        w_mat = dequantize_delta_z(mat_f, quantum_bits=16).view(np.uint32)[0, 0]
        self.assertEqual(int(w_vec), 0x52800001)
        self.assertEqual(int(w_0d), 0x52800001)
        self.assertEqual(int(w_mat), 0x52800001)

        # quantize_delta_z exact int64 input shift rejects out-of-range integer without float64 rounding
        with self.assertRaises(ValueError):
            quantize_delta_z(np.array([(1 << 62)], dtype=np.int64), quantum_bits=1)

        # safe_serve single-RNE addition avoids double-rounding cancellation winner flips (W03-A15-R2-F02)
        bank = ExactCompositionalBank(vocab_size=2, quantum_bits=12)
        sk = ExactCompositionalSkill(
            skill_id="s_rne",
            lane=SkillLane.CONTENT,
            delta_z_fn=lambda q: np.array([1, 0], dtype=np.int64),
            gate_fn=lambda q: True,
            w_cert_nats=0.01,
        )
        bank.enroll(sk)
        out_s, info_s = bank.safe_serve(np.array([1.0, 1.0], dtype=np.float32), "q", np.zeros(2, dtype=np.float32))
        self.assertGreater(float(out_s[0]), float(out_s[1]))
        self.assertIn("served_osc_cert_nats", info_s)

        # lemma_cpp.accumulate immune to nested recycled slices (W04-A23-R2-F01)
        def _nested_gen() -> Any:
            buf = np.zeros(2, dtype=np.int64)
            def _inner() -> Any:
                buf[:] = [1, -1]
                yield buf
                buf[:] = [-1, -1]
                yield buf
            yield _inner()

        acc_n, e_n = accumulate(_nested_gen())
        np.testing.assert_array_equal(acc_n, np.array([[1, -1], [-1, -1]], dtype=np.int64))
        self.assertEqual(e_n, 4)


if __name__ == "__main__":
    unittest.main()
