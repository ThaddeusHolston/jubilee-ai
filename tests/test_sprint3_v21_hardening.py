"""Jubilee AI v2.1 Sprint 3 Hardening Regression Suite (`3A–3F`).

Locks all 7 Sprint-3 CRITICAL findings and key HIGH numerical/algebraic soundness fixes
from the OP77 audit directly against their adversarial repro witnesses:
  - 3A: `VF-0071` Dixon certified primes + modular inverse check + exact residual divisibility
  - 3B: CRITICAL `VF-0012` Torch `gesb_z_compose_torch` measured block occupancy; `VF-0212`
        streaming hereditary box check; `VF-0194..0197` unsigned delta, outward osc, shape, single-RNE;
        `VF-0281` `lemma_cpp.accumulate` recycled row buffer
  - 3C: CRITICAL `VF-0011` QR cancellation over-cap rank-4 adapter (`exact dyadic Gram`);
        CRITICAL `VF-0025` NeuroGenesis `partition_boxes`/`sparse_swiglu` dot cancellation & output ULP;
        `VF-0205`/`VF-0241` parent LoRA cap; `VF-0216` BF16 served cap; `VF-0218` FP16 overflow;
        `VF-0295`/`VF-0296`/`VF-0299`/`VF-0301` NeuroGenesis layout, exponent scaling, Plan tamper, alpha=0 grad
  - 3D: CRITICAL `VF-0009` FP32-admitted Lemma C+ hard 0.48-nat cap + `norm_bias`;
        CRITICAL `VF-0010` Wall-3 BASE loss overflow & integer hit floor;
        `VF-0180` Gram winner refinement; `VF-0182..0192` `-inf` sentinel, 1D `lse_rest`, unique verbalizers,
        bytes-backed immutability, batch/stride invariance
  - 3E: CRITICAL `VF-0023` `lemma_cpp.support_split` hidden 11.24-nat outside CE at 2^60;
        CRITICAL `VF-0020` unbound scoring weights flipping decoded SAFETY veto;
        `VF-0073` `ExactQuantized28LayerLoRASidecar.deserialize_compact_bytes`;
        `VF-0084` strict `decode()` header schema; `VF-0279`/`VF-0280`/`VF-0285`/`VF-0289`;
        `VF-0198..0201` `ImmutableClassWBasisCodec` & `CompressedSkillArtifact`
  - 3F: `VF-0318` TBIK recycled leaf buffer; `VF-0319` pinned ops validation & single-round f64->bf16;
        `VF-0293`/`VF-0294` MW-E5 constant-bandwidth mode & hierarchical exact merge
"""
from __future__ import annotations

import importlib.util
import json
import math
import os
import sys
import unittest
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path

import numpy as np

if os.environ.get("JUBILEE_TEST_INSTALLED") != "1":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import jubilee_ai as jai
from jubilee_ai import data_plane as dp
from jubilee_ai import lemma_cpp as lcpp
from jubilee_ai import mw_e5
from jubilee_ai import neurogenesis as ng
from jubilee_ai import silicon as sil
from jubilee_ai.router import DualViewCStarRouter, DualViewSkillSlot, FrozenHViewProjector, RouterConfig, SkillLane

HAS_TORCH = importlib.util.find_spec("torch") is not None


class TestSprint3V21Hardening(unittest.TestCase):
    def test_01_3a_dixon_certified_primes_and_singular_matrix_rejection(self) -> None:
        """3A (`VF-0071`): All `_DIXON_PRIMES` are strictly prime and singular Gram matrices raise ValueError."""
        def _is_prime(n: int) -> bool:
            if n < 2:
                return False
            for d in range(2, math.isqrt(n) + 1):
                if n % d == 0:
                    return False
            return True

        for p in dp._DIXON_PRIMES:
            self.assertTrue(_is_prime(p), f"Composite modulus {p} in _DIXON_PRIMES!")

        # Rank-deficient 6x6 integer matrix (even with zero RHS) MUST raise ValueError
        A_sing = [
            [1, 2, 3, 4, 5, 6],
            [2, 4, 6, 8, 10, 12],
            [0, 1, 0, 1, 0, 1],
            [1, 0, 1, 0, 1, 0],
            [3, 1, 4, 1, 5, 9],
            [4, 3, 7, 5, 10, 15],
        ]
        with self.assertRaises(ValueError):
            dp.dixon_exact_solve_int(A_sing, [0] * 6)
        with self.assertRaises(ValueError):
            dp.dixon_exact_solve_int(A_sing, [1, 2, 0, 0, 0, 0])

        # Nonsingular 6x6 matrix still solves bit-identically to Bareiss
        A_ok = [[(10 if i == j else (i + j) % 3) for j in range(6)] for i in range(6)]
        b_ok = [1, -2, 3, -4, 5, -6]
        self.assertEqual(dp.dixon_exact_solve_int(A_ok, b_ok), dp._bareiss_core_exact_solve_int(A_ok, b_ok))

    def test_02_3b_gesb_torch_occupancy_unsigned_single_rne_and_recycled_rows(self) -> None:
        """3B: CRITICAL `VF-0012` Torch occupancy hint, `VF-0212` streaming box, `VF-0194..0197`, `VF-0281`."""
        # VF-0197: Single-round binary32 without float64 double-rounding on >2^53 integers
        # Construct val = ((1 << 24) + 1) * 2^31 - 1 (just below midpoint -> rounds DOWN in single RNE,
        # whereas rounding to float64 first rounds UP to midpoint then UP again!)
        v_test = (((1 << 24) + 1) << 31) - 1
        out_f32 = dp.dequantize_delta_z(np.array([v_test], dtype=np.int64), quantum_bits=0)
        expected = np.float32(math.ldexp(float(1 << 24), 31))
        self.assertEqual(out_f32.view(np.uint32)[0], expected.view(np.uint32))

        # VF-0194: Unsigned uint64 delta > safe_int64_lim rejected BEFORE int64 cast
        bank = dp.ExactCompositionalBank(vocab_size=2)
        bank.enroll(
            dp.ExactCompositionalSkill(
                skill_id="u64_bad",
                lane=SkillLane.CONTENT,
                delta_z_fn=lambda _q: np.array([np.uint64((1 << 64) - 1), np.uint64(0)], dtype=np.uint64),
                gate_fn=lambda _q: True,
            )
        )
        with self.assertRaises(ValueError):
            bank.compose_z("q")

        # VF-0196: Unchecked 2D base_logits / refusal_logits shapes rejected BEFORE broadcast
        bank2 = dp.ExactCompositionalBank(vocab_size=3)
        with self.assertRaises(ValueError):
            bank2.safe_serve(np.zeros((2, 3)), "q", np.zeros(3))
        with self.assertRaises(ValueError):
            bank2.safe_serve(np.zeros(3), "q", np.zeros((3, 1)))

        # VF-0281: lemma_cpp.accumulate snapshots each row before advancing recycled buffer iterator
        buf = np.zeros(2, dtype=np.int64)

        def _recycled_rows():
            for val in (10, 20, 30):
                buf[:] = val
                yield buf

        z_acc, e_acc = lcpp.accumulate(_recycled_rows())
        np.testing.assert_array_equal(z_acc, np.array([60, 60], dtype=np.int64))
        self.assertEqual(e_acc, 2 * (100 + 400 + 900))

        # CRITICAL VF-0012 & VF-0212: Torch understated max_block_len rejected + streaming hereditary box check
        if HAS_TORCH:
            import torch

            b_ids = torch.zeros(8, dtype=torch.int64)
            u_row = torch.ones((1, 8), dtype=torch.float64)
            with self.assertRaises(ValueError):
                dp.gesb_z_compose_torch([u_row], b_ids, num_blocks=1, max_block_len=1)
            with self.assertRaises(ValueError):
                dp.gesb_z_compose_torch([u_row], b_ids, num_blocks=1, max_block_len=True)  # type: ignore[arg-type]

            # 7-row hereditary block-box failure: 6 rows (+a) + 1 row (-a) in block size 2 where
            # full sum (5a)^2 * 2 = 50 a^2 <= 2^62, E = 14 a^2 <= 2^62, yet deleting (-a) gives 72 a^2 > 2^62!
            a_val = float(1 << 28) / float(1 << 12)  # quantized z = 2^28; 50 * 2^56 < 2^62 < 72 * 2^56!
            fr = dp.FrozenClassWFrame(
                d_model=2,
                Q_W=np.eye(2),
                Q_top=np.eye(2),
                block_ids=np.array([0, 0], dtype=np.int64),
                num_blocks=1,
                r_principal=2,
                tail_block_size=2,
            )
            dbank = dp.DeepCompositionalBankV2([fr], quantum_bits=12, composition_rule="gesb_z")
            for idx_r in range(7):
                sign = -1.0 if idx_r == 6 else 1.0
                sc = dp.Gated28LayerLoRASidecar(f"r{idx_r}", 2, 2, num_layers=1, rank=1, alpha=1.0, max_spectral_norm=1e9)
                sc.layers[0].lora_A[:] = np.array([[1.0, 0.0]])
                sc.layers[0].lora_B[:] = np.array([[sign * a_val], [sign * a_val]])
                dbank.enroll_sidecar(sc, lane=SkillLane.DOMAIN, gate_fn=lambda _q: True)
            with self.assertRaises(ValueError):
                dbank.compose_layer_delta_torch(0, torch.tensor([1.0, 0.0], dtype=torch.float64), {})

    def test_03_3c_qr_cancellation_neurogenesis_boxes_and_parent_caps(self) -> None:
        """3C: CRITICAL `VF-0011`, CRITICAL `VF-0025`, `VF-0205`, `VF-0216`, `VF-0218`, `VF-0241`, `VF-0295..0301`."""
        # CRITICAL VF-0011: Over-cap rank-4 cancelling adapter (`a[:,0]=[1,1,2^30,-2^30], b=|a.T|`)
        a = np.zeros((4, 8), dtype=np.float64)
        a[:, 0] = [1.0, 1.0, float(1 << 30), -float(1 << 30)]
        b = np.abs(a.T)
        sigma_raw = dp.compute_lora_spectral_norm_qr(b, a, 1.0)
        self.assertGreaterEqual(sigma_raw, 1.99)
        bc, ac, rep, shrunk = dp.enforce_hard_p4_spectral_cap(b, a, 1.0, 0.35)
        self.assertTrue(shrunk)
        self.assertLessEqual(rep, 0.35 + 1e-12)
        exact_after = float(sum(F(float(x)) * F(float(y)) for x, y in zip(bc[0], ac[:, 0])))
        self.assertLessEqual(abs(exact_after), 0.35 + 1e-12)

        # VF-0216: BF16 serving cap respected on rank-1 mod(0.58, 0.338)
        m_q = dp.compile_p4_certified_quantized_lora_module(
            20, "v", np.array([[0.58]]), np.array([[0.58]]), alpha=1.0, max_spectral_norm=0.338
        )
        z_out = int(m_q.forward_delta_z(np.ones(1))[0])
        self.assertLessEqual(z_out / 65536.0, 0.338 + 1e-12)

        # VF-0218: FP16 overflow in compose_layer_module_exact_np rejected fail-closed
        sc_ov = dp.ExactQuantized28LayerLoRASidecar(
            skill_id="ov",
            num_layers=21,
            l_star=19,
            quantum_bits=16,
            selected_tag="t",
            val_seq_nll_nats=0.0,
            base_val_seq_nll_nats=0.0,
            class_w_kl_drift_nats=0.0,
            modules={(20, "v"): m_q},
        )
        with self.assertRaises(ValueError):
            dp.compose_layer_module_exact_np(
                np.array([65504.0], dtype=np.float16),
                np.array([1000.0], dtype=np.float32),
                layer_idx=20,
                module_name="v",
                l_star=19,
                sidecars={"ov": sc_ov},
                selected_skill_ids=["ov"],
            )

        # VF-0205 & VF-0241: Layer cannot override parent spectral cap upward; NaN rejected
        sc_parent = dp.Gated28LayerLoRASidecar("p", 4, 4, num_layers=2, rank=1, alpha=1.0, max_spectral_norm=0.25)
        sc_parent.layers[0].lora_A[:] = np.array([[1.0, 0.0, 0.0, 0.0]])
        sc_parent.layers[0].lora_B[:] = np.array([[10.0], [0.0], [0.0], [0.0]])
        sc_parent.layers[0].max_spectral_norm = 50.0  # attempt upward override!
        cap_info = sc_parent.enforce_all_caps()
        self.assertLessEqual(cap_info["max_p4_after_cap"], 0.25 + 1e-12)

        llm = jai.ContinualLLM.create_offline_demo(seed=7, d_model=16, num_layers=4)
        sc_custom = dp.Gated28LayerLoRASidecar("c", 16, 16, num_layers=4, rank=2, alpha=2.0, max_spectral_norm=0.20)
        for ly in sc_custom.layers:
            ly.lora_B[:] = 5.0
            ly.max_spectral_norm = 10.0  # parent cap 0.20 MUST dominate!
        with self.assertRaises(ValueError):
            llm.learn_skill("bad_cap", [("a b", " Yes"), ("c d", " No")] * 4, lora_sidecar=sc_custom, max_p4_spectral_norm=float("nan"))
        rep_c = llm.learn_skill("good_cap", [("a b", " Yes"), ("c d", " No")] * 4, lora_sidecar=sc_custom, max_p4_spectral_norm=1.0)
        self.assertTrue(rep_c.admitted)
        self.assertLessEqual(llm.lora_sidecars["good_cap"].max_p4_spectral_norm(), 0.20 + 1e-12)

        # CRITICAL VF-0025: NeuroGenesis binary64 dot cancellation & output ULP spacing
        x0 = np.ones(4)
        g0 = np.array([[2.0**54, -1.0, -(2.0**54), 1.0]])
        u0 = np.eye(4)[[0]]
        v0 = u0.T
        p0 = ng.partition_boxes(g0, u0, v0, [(u0[0], u0[0]), (x0, x0)], F(0))
        # Channel 0 has nonzero FP64 cancellation risk so MUST stay shared under tolerance=0!
        self.assertEqual(p0.shared, (0,))
        y_sp0 = ng.sparse_swiglu(x0, g0, u0, v0, p0, 1)
        self.assertEqual(float(y_sp0[0]), 0.0)

        g1 = np.full((2, 1), 64.0)
        u1 = np.ones((2, 1))
        v1 = np.array([[2.0**47, 3.0 / 128.0]])
        p1 = ng.partition_boxes(g1, u1, v1, [([2.0], [3.0]), ([63.0 / 64.0], [65.0 / 64.0])], F(8, 5))
        # Output ULP at 2^53 is >= 2.0 > 8/5, so channel 1 MUST NOT be omitted!
        self.assertIn(1, p1.shared)

        # VF-0299: Partition tampering via dataclasses.replace MUST fail closed
        w1 = np.ones((1, 1))
        p_ok = ng.partition_boxes(w1, w1, w1, [([1.0], [1.0]), ([0.0], [0.0])])
        with self.assertRaises(ValueError):
            ng.sparse_swiglu([1.0], w1, w1, w1, replace(p_ok, boxes=(p_ok.boxes[0], p_ok.boxes[0])), 1)
        with self.assertRaises(ValueError):
            ng.sparse_swiglu([1.0], w1, w1, w1, replace(p_ok, experts=((), ())), 0)

        # VF-0295: Batch vs singleton invariance in sparse_swiglu
        rng = np.random.default_rng(123)
        gm, um, vm = [rng.standard_normal((4, 4)) for _ in range(3)]
        bx = [(-5.0 * np.ones(4), 5.0 * np.ones(4))] * 2
        pl = ng.partition_boxes(gm, um, vm, bx)
        batch = rng.standard_normal((7, 4))
        c_bat = ng.sparse_swiglu(batch, gm, um, vm, pl, 1)
        c_single = ng.sparse_swiglu(batch[0], gm, um, vm, pl, 1)
        np.testing.assert_array_equal(c_bat[0], c_single)

        # VF-0296: Exponent-scaled ScalarUnit update avoids spurious intermediate overflow
        su_ext = ng.ScalarUnit.freeze(
            "ext", 0, 1e-200, 1e-6, np.ones(2), np.array([1e180, 0.0]), np.array([1e180, 0.0]), np.array([1e-160, 0.0])
        )
        out_ext = su_ext.apply(np.array([1.0, 0.0]), gate_open=True)
        self.assertTrue(np.all(np.isfinite(out_ext)))
        self.assertGreater(float(out_ext[0]), 1.0)

        # VF-0301: Torch Branch at alpha == 0 gives exact finite input & scalar gradients
        if HAS_TORCH:
            import torch

            su_z = ng.ScalarUnit.freeze(
                "z0", 0, 0.0, 1e-6, np.ones(2), np.array([1.0, 0.0]), np.array([1.0, 0.0]), np.array([1.0, 0.0])
            )
            mod = ng.build_torch_unit(su_z).train()
            hx = torch.tensor([1.0, 2.0], dtype=torch.float64, requires_grad=True)
            hy = mod(hx, gate_open=True)
            hy.sum().backward()
            self.assertTrue(bool(torch.isfinite(hx.grad).all().item()))
            self.assertTrue(bool(torch.isfinite(mod.alpha.grad).all().item()))
            np.testing.assert_allclose(hx.grad.numpy(), np.ones(2))

    def test_04_3d_lemma_c_plus_fp32_cap_wall3_overflow_and_head_immutability(self) -> None:
        """3D: CRITICAL `VF-0009`, CRITICAL `VF-0010`, `VF-0180`, `VF-0182..0192`."""
        # CRITICAL VF-0009: FP32-admitted state MUST NOT violate fitted 0.48-nat hard cap!
        g = np.ones(3)
        P = FrozenHViewProjector(g, np.zeros(3))
        a_vec = np.eye(3)[0]
        slot = DualViewSkillSlot(
            "test", SkillLane.CONTENT, "", a_vec[None, :], a_vec, a_vec[None, :], a_vec,
            a_vec[None, :], a_vec[None, :], 0.5, 0.5, 0.0, 0.5, 1.0, 0.0, 1.0, 0.0, 1.0,
        )
        Y = np.array([[1.0, 0.0002, 0.0], [1.0, -0.0002, 0.0]])
        H = dp.rmsnorm_fp64(Y, g, 1e-6)
        Z = np.zeros((2, 3))
        L_lbl = np.array([0, 1])
        for s_case in (slot, replace(slot, floor_sub_H=0.5, floor_H=1.0)):
            for proj in (P, None):
                head_c, cert_c = dp.fit_lemma_c_plus_residual_head(
                    "test", H, Z, L_lbl, H, Z, L_lbl, [0, 1], g_final=g, slot=s_case, h_projector=proj,
                    hard_cap=True, max_w_cert_nats=0.48, beta_grid=[1.0], shrink_grid=[1e-9], gtol=1e-9,
                )
                osc = float(np.ptp(head_c.delta_logits_full(H[0], 3)))
                self.assertLessEqual(cert_c.w_cert_plus_nats, 0.48 + 1e-12)
                self.assertLessEqual(osc, cert_c.w_cert_plus_nats + 1e-9)

        # W03-A17 defect 6: norm_bias + slot MUST NOT underbound actual width
        b_nb = np.array([0.0, -1.0, 0.0])
        h_nb = dp.rmsnorm_fp64(np.array([1.0, 1.0, 0.0]), g, 1.0 / 3.0) + b_nb
        W_nb = np.eye(3)[1:2]
        actual_w = float(np.ptp(np.append(W_nb @ h_nb + 1.0, 0.0)))
        for proj in (None, P):
            cert_nb = dp.compute_lemma_c_plus_cert(W_nb, np.array([1.0]), g, slot=slot, h_projector=proj, norm_bias=b_nb)
            self.assertGreaterEqual(cert_nb.w_cert_plus_nats + 1e-12, actual_w)

        # CRITICAL VF-0010: Wall-3 BASE loss overflow MUST NOT admit strictly worse 0/3 head!
        X_ov = np.array([[2e307], [1.0], [1.0]])
        Z_ov = np.array([[9.1e307, -9.1e307], [0.0, 0.0], [0.0, 0.0]])
        Y_ov = np.array([1, 0, 0])
        h_ov = dp.fit_convex_full_class_residual_head("s", [[1.0]], [[0.0, 0.0]], [1], X_ov, Z_ov, Y_ov, [0, 1])
        self.assertEqual(h_ov.selected_tag, "BASE(0)")
        self.assertAlmostEqual(h_ov.val_accuracy, 2.0 / 3.0, places=9)
        self.assertEqual(int(np.sum(h_ov.apply_logits(Z_ov, X_ov).argmax(1) == Y_ov)), 2)

        # Extreme unrepresentable BASE CE aborts with BASE(0) and real accuracy (never -inf!)
        h_ext = dp.fit_convex_full_class_residual_head(
            "s2", [[1.0]], [[1e308, -1e308]], [1], [[1.0]], [[1e308, -1e308]], [1], [0, 1]
        )
        self.assertEqual(h_ext.selected_tag, "BASE(0)")
        self.assertEqual(h_ext.val_accuracy, 0.0)

        # VF-0182, VF-0183, VF-0185, VF-0186, VF-0188, VF-0190:
        lse_all = dp.compute_outside_vocab_lse(np.array([[1.0, 2.0]]), np.array([0, 1]))
        self.assertTrue(np.isneginf(lse_all[0]))
        with self.assertRaises(ValueError):
            dp.compute_outside_vocab_lse(np.zeros((2, 3)), np.array([0]), lse_rest=np.zeros((2, 1)))
        with self.assertRaises(ValueError):
            dp.ConvexResidualHead("bad_dup", (0, 0), np.zeros((2, 2)), np.zeros(2), "t", 0.0, 0.0)
        with self.assertRaises(ValueError):
            dp.ConvexResidualHead("bad_neg", (-1,), np.zeros((1, 2)), np.zeros(1), "t", 0.0, 0.0)
        # Bytes-backed immutability: setflags(write=True) MUST raise ValueError!
        raw_head = dp.fit_convex_full_class_residual_head(
            "imm", [[1.0]], [[0.0, 0.0]], [1], [[1.0]], [[0.0, 0.0]], [1], [0, 1], quantize_fp16=False
        )
        self.assertFalse(raw_head.delta_w.flags.writeable)
        with self.assertRaises(ValueError):
            raw_head.delta_w.setflags(write=True)
        with self.assertRaises(ValueError):
            raw_head.delta_b.setflags(write=True)

    def test_05_3e_lemma_cpp_precision_safety_profile_and_codec_hardening(self) -> None:
        """3E: CRITICAL `VF-0023`, CRITICAL `VF-0020`, `VF-0073`, `VF-0084`, `VF-0279`, `VF-0285`, `VF-0289`."""
        # CRITICAL VF-0023: 2^60 logit support_split MUST NOT report 0 drift while leaking 11.24 nats!
        H_big = float(1 << 60)
        g_step = float(1 << 52)
        z_big = np.full(64, H_big - g_step, dtype=np.float64)
        z_big[0] = z_big[-1] = H_big
        d_big = np.full(14, g_step, dtype=np.float64)
        d_big[0] = 0.0
        y_big, dr_big = lcpp.support_split(z_big, range(14), d_big, lock=True)
        # Reverted safely to unchanged row so true outside CE drift == 0.0!
        np.testing.assert_array_equal(y_big, z_big)
        self.assertEqual(dr_big, 0.0)
        with self.assertRaises(ValueError):
            lcpp.support_split(z_big, range(14), d_big, lock=True, strict_lock=True)

        # VF-0279: Constant delta under lock=True is exact identity
        y_const, dr_const = lcpp.support_split([-50.0, -50.0, -50.0], [0, 1], [H_big, H_big], lock=True)
        np.testing.assert_array_equal(y_const, np.array([-50.0, -50.0, -50.0]))
        self.assertEqual(dr_const, 0.0)

        # VF-0285: Coupled Fisher bias update never increases Fisher quadratic objective!
        p_mat = np.array([[0.999, 0.001]] * 20 + [[0.2, 0.8]] * 2, dtype=np.float64)
        err0 = np.array([[10.0, -10.0]] * 20 + [[0.0, 0.0]] * 2, dtype=np.float64)
        b0 = np.zeros(2, dtype=np.float64)
        def _fobj(e_m):
            a_m = np.sum(p_mat * e_m, axis=1)
            return 0.5 * float(np.mean(np.sum(p_mat * (e_m - a_m[:, None]) ** 2, axis=1)))
        _, err1, _ = lcpp._coupled_fisher_bias_update(b0, err0, p_mat)
        self.assertLessEqual(_fobj(err1), _fobj(err0) + 1e-12)

        # CRITICAL VF-0020 & VF-0084 & VF-0289: 32KiB packet scoring profile, strict header, rank collapse
        rng = np.random.default_rng(77)
        H_c = rng.normal(size=(32, 3584))
        E_c = rng.normal(size=(32, 1024))
        g_c = rng.uniform(0.8, 1.2, 3584)
        cw_H = rng.normal(size=(32, 3584))
        cw_E = rng.normal(size=(32, 1024))
        proj = jai.fit_frozen_h_view_projector(g_c, cw_H)
        met = jai.fit_classw_covariance_metric(cw_H)
        codec = dp.ImmutableClassWBasisCodec.fit_from_class_w(cw_E, cw_H, g_c, proj)
        cfg_a = RouterConfig.compact_64kib()
        cfg_b = replace(cfg_a, medoid_weight=0.10, centroid_weight=0.90)
        r_a = DualViewCStarRouter(cfg_a, h_projector=proj, dim_e=1024)
        slot_s = r_a.fit_slot("safe_s", E_c, H_c, lane=SkillLane.SAFETY)
        head_s = dp.ConvexResidualHead(
            "safe_s", (0, 1), np.zeros((2, 3584)), np.zeros(2), "BASE(0)", 1.0, 0.0
        )
        pkt = lcpp.encode(
            slot_s, head_s, codec, met, H_c, np.zeros((32, 2)), np.zeros(32),
            tier=jai.RevocabilityTier.TIME_LOCKED, router_cfg=cfg_a,
        )
        # Matching router config decodes cleanly; mismatched scoring weights REJECTED (`VF-0020`)!
        lcpp.decode(pkt, codec, expected_router_cfg=cfg_a)
        with self.assertRaises(ValueError):
            lcpp.decode(pkt, codec, expected_router_cfg=cfg_b)
        with self.assertRaises(ValueError):
            lcpp.decode(pkt, codec, expected_norm_kind="layernorm")

        # VF-0289: Rank-collapsed out-of-Class-W subspace encodes to a decodable packet!
        q_perp_e, _ = np.linalg.qr(rng.normal(size=(1024, 16)))
        q_perp_e = q_perp_e - codec.B_E.T @ (codec.B_E @ q_perp_e)
        q_perp_e, _ = np.linalg.qr(q_perp_e)
        slot_oop = replace(slot_s, sub_E_fp16=q_perp_e.T.copy())
        pkt_oop = lcpp.encode(
            slot_oop, head_s, codec, met, H_c, np.zeros((32, 2)), np.zeros(32),
            tier=jai.RevocabilityTier.TIME_LOCKED, router_cfg=cfg_a,
        )
        dec_slot_oop, _, _, _ = lcpp.decode(pkt_oop, codec, expected_router_cfg=cfg_a)
        self.assertGreaterEqual(dec_slot_oop.sub_E_fp16.shape[0], 1)

        # VF-0084: Negative std_sE in crafted header rejected cleanly as ValueError!
        hdr_dict = json.loads(pkt[32 : lcpp.HEADER].rstrip(b"\x00").decode("utf-8"))
        hdr_dict["thresholds"][6] = -1.0  # negative std_sE!
        bad_hdr = json.dumps(hdr_dict, sort_keys=True, separators=(",", ":")).encode("utf-8")
        bad_body = bad_hdr.ljust(lcpp.HEADER - 32, b"\x00") + pkt[lcpp.HEADER :]
        import hashlib
        bad_pkt = hashlib.sha256(bad_body).digest() + bad_body
        with self.assertRaises(ValueError):
            lcpp.decode(bad_pkt, codec)

        # VF-0073: deserialize_compact_bytes enforces policy_max_p4 & rejects dup JSON keys
        m_q = dp.compile_p4_certified_quantized_lora_module(
            20, "v", np.array([[0.3]]), np.array([[0.3]]), alpha=1.0, max_spectral_norm=0.5
        )
        sc_ser = dp.ExactQuantized28LayerLoRASidecar(
            "s", 21, 19, 16, "t", 0.0, 0.0, 0.0, {(20, "v"): m_q}
        )
        blob = sc_ser.serialize_compact_bytes()
        dp.ExactQuantized28LayerLoRASidecar.deserialize_compact_bytes(blob, policy_max_p4=0.5)
        with self.assertRaises(ValueError):
            dp.ExactQuantized28LayerLoRASidecar.deserialize_compact_bytes(blob, policy_max_p4=0.01)

    def test_06_3f_tbik_recycled_pinned_ops_validation_and_mwe5_modes(self) -> None:
        """3F: `VF-0318` TBIK recycled buffer, `VF-0319` pinned ops + single-round f64->bf16, `VF-0293`/`VF-0294`."""
        # VF-0318: TBIK recycled buffer iterator
        buf = np.zeros(4, dtype=np.float32)

        def _tbik_gen():
            for i in range(1, 9):
                buf[:] = float(i)
                yield buf

        tbik_out = sil.tbik_reduce_kulisch_np(_tbik_gen(), tp=4)
        np.testing.assert_array_equal(tbik_out, np.full(4, 36.0, dtype=np.float32))

        # VF-0319: Direct single-round f64 -> bf16 avoids double-rounding at 1.0 + 2^-8 - 2^-25
        # Value just below BF16 midpoint `1.0 + 2^-8`: rounds UP to midpoint in FP32, then UP to `1 + 2^-7`
        # under double-rounding, whereas true single-round f64 -> bf16 rounds DOWN to `1.0`!
        v_dbl = np.array([1.0 + 2.0**-8 - 2.0**-26], dtype=np.float64)
        bf_single = sil.f32_to_bf16_round_np(v_dbl)
        self.assertEqual(float(bf_single[0]), 1.0)

        # VF-0319: Parameter/shape/dtype validation on pinned GEMM & RMSNorm
        with self.assertRaises(ValueError):
            sil.pinned_gemm_splitk1_np(np.ones((2, 4), dtype=np.float32), np.ones((3, 4), dtype=np.float32), block_k=-1)
        with self.assertRaises(ValueError):
            sil.pinned_gemm_splitk1_np(np.ones((2, 4), dtype=np.float32), np.ones((3, 4), dtype=np.float32), block_k=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            sil.pinned_gemm_splitk1_np(np.ones((2, 4), dtype=np.float32), np.ones((3, 4), dtype=np.float32), bias=np.ones((1, 3), dtype=np.float32))
        with self.assertRaises(ValueError):
            sil.pinned_rmsnorm_np(np.ones((2, 4), dtype=np.float32), np.ones(4, dtype=np.float32), eps=1e-50)
        with self.assertRaises(ValueError):
            sil.pinned_rmsnorm_np(np.ones((2, 4), dtype=np.float32), np.ones((1, 4), dtype=np.float32), eps=1e-6)
        with self.assertRaises(ValueError):
            sil.pinned_rmsnorm_np(np.ones((2, 0), dtype=np.float32), np.ones(0, dtype=np.float32), eps=1e-6)

        # VF-0293 & VF-0294: MW-E5 constant-bandwidth mode & exact hierarchical merge
        rng = np.random.default_rng(31)
        g_a = rng.standard_normal((4, 300)).astype(np.float32)
        g_b = rng.standard_normal((4, 300)).astype(np.float32)
        res_std = mw_e5.mw_e5_reduce_np(np.concatenate([g_a, g_b], axis=0))
        res_cb = mw_e5.mw_e5_reduce_np(np.concatenate([g_a, g_b], axis=0), constant_bandwidth=True)
        res_hier = mw_e5.mw_e5_hierarchical_merge_np([g_a, g_b])
        self.assertEqual(res_cb.bytes_per_element, 40.0)
        self.assertEqual(res_cb.replay_blocks, ())
        np.testing.assert_array_equal(res_cb.values.view(np.uint32), res_std.values.view(np.uint32))
        np.testing.assert_array_equal(res_hier.values.view(np.uint32), res_std.values.view(np.uint32))


if __name__ == "__main__":
    unittest.main()
