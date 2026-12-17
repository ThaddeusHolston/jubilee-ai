"""Jubilee v2.0 — Lemma C++, GESB-Z v3 & < 32 KiB Fisher Packet Codec (Problem #4) Test Suite.

Verifies `CompositionAndLemmaCPPVerified.lean` (33 Mathlib theorems) runtime contracts
in `jubilee_ai.lemma_cpp` and `ContinualLLM`:
  - `support_split` & `apply_lemma_cpp_batch` exact `0.000000`-nat unconditional outside-CE drift
    at Qwen2.5-7B `V = 152,064` vocabulary scale across all 15 O-LoRA class cardinalities (`2..14`)
  - `GESB-Z v3` (`step`, `accumulate`, `readout`, `compose`) integer-grid maximality, all `5!`
    permutations & `32` deletion masks `Hot == Cold`, safety veto override, and nonlinear SwiGLU witness
  - `ce_check` & `risky_correct` quadratic cross-entropy certificates and stationary-Hessian counterexamples
  - `encode` / `decode` `32,671`-byte (`< 32 KiB`) Qwen7B/BGE 14-class `dbpedia` packet `Hot == Cold`
  - `ContinualLLM` `use_lemma_cpp_lock=True` serving & `export_32kib_skill_packet` / `import_32kib_skill_packet`.
"""
from __future__ import annotations

import itertools
import os
import sys
import unittest
from dataclasses import replace
from pathlib import Path

import numpy as np

if os.environ.get("JUBILEE_TEST_INSTALLED") != "1":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import jubilee_ai as j
from jubilee_ai import lemma_cpp as v

OLORA_15_TASK_CLASS_COUNTS: dict[str, int] = {
    "agnews": 4,
    "amazon": 5,
    "boolq": 2,
    "cb": 3,
    "dbpedia": 14,
    "imdb": 2,
    "mnli": 3,
    "multirc": 2,
    "qqp": 2,
    "rte": 2,
    "sst2": 2,
    "wic": 2,
    "wiqa": 3,
    "yahoo": 10,
    "yelp": 5,
}


class TestV2LemmaCPPGesbV3And32KiB(unittest.TestCase):
    def test_01_lemma_cpp_zero_outside_ce_at_152064_vocab_and_batch_kernel(self) -> None:
        for size in (4, 152064):
            z = np.zeros(size)
            z[0] = 25.0
            for lock in (True, False):
                u, ce = v.support_split(z, [0, 1], [0.0, 50.0], lock=lock)
                self.assertAlmostEqual(float(u[1] - u[0]), 25.0)
                np.testing.assert_array_equal(v.soft(z[2:]), v.soft(u[2:]))
                if lock:
                    self.assertAlmostEqual(ce, 0.0, places=12)
                    np.testing.assert_allclose(v.soft(z)[2:], v.soft(u)[2:], rtol=1e-13)
                else:
                    self.assertGreater(ce, 24.0)

        # Zero-mean delta without partition lock STILL leaks > 24 nats outside-CE!
        z4 = np.array([25.0, 0.0, 0.0, 0.0])
        u4, change4 = v.support_split(z4, [0, 1], [-50.0, 50.0], lock=False)
        self.assertGreater(change4, 24.0)
        self.assertEqual(int(u4.argmax()), 1)

        # All 15 O-LoRA class cardinalities (2..14) + vectorized apply_lemma_cpp_batch
        rng = np.random.default_rng(42)
        for task_name, k in sorted(OLORA_15_TASK_CLASS_COUNTS.items()):
            self.assertTrue(2 <= k <= 14, task_name)
            z_vec = rng.normal(size=152064)
            u_vec, change = v.support_split(z_vec, range(k), rng.normal(size=k) * 50.0, lock=True)
            self.assertLess(abs(change), 1e-12)
            np.testing.assert_array_equal(z_vec[k:], u_vec[k:])

        Z_batch = rng.normal(size=(8, 152064))
        D_batch = rng.normal(size=(8, 14)) * 40.0
        U_batch, drifts = v.apply_lemma_cpp_batch(Z_batch, range(14), D_batch, lock=True)
        self.assertLess(float(np.max(np.abs(drifts))), 1e-12)
        np.testing.assert_array_equal(Z_batch[:, 14:], U_batch[:, 14:])

        for idx, d in [([0, 0], [1, 1]), ([0, 1], [0, 1]), ([0], [np.inf]), ([-1], [0])]:
            with self.assertRaises(ValueError):
                v.support_split([0.0, 1.0], idx, d)

    def test_02_gesb_z_v3_maximality_permutations_deletions_and_safety(self) -> None:
        for q in (1, 3, 16, 63):
            for b, n in itertools.product(range(30), range(30)):
                self.assertEqual(v.step(q, b, n), max(m for m in range(q + 1) if m * m * n <= b * q * q))
        self.assertEqual(v.step(16, 2, 4), 11)

        rng = np.random.default_rng(3)
        rows = list(rng.integers(-512, 513, (5, 5, 3), dtype=np.int64))
        Z, E = v.accumulate(rows)
        for order in itertools.permutations(rows):
            z_o, e_o = v.accumulate(order)
            self.assertEqual(z_o.tobytes(), Z.tobytes())
            self.assertEqual(e_o, E)
        for mask in itertools.product((False, True), repeat=5):
            keep = [u for i, u in enumerate(rows) if mask[i]]
            drop = [u for i, u in enumerate(rows) if not mask[i]]
            zero = np.zeros_like(Z)
            a, b = v.accumulate(drop or [zero])
            hot = v.readout((Z - a, E - b), cap=4096**2 // 9)
            cold = v.compose(list(reversed(keep)) or [zero], cap=4096**2 // 9)
            self.assertEqual(hot[0].tobytes(), cold[0].tobytes())
            self.assertEqual(hot[1], cold[1])
            self.assertLessEqual(float(np.linalg.norm(hot[0], ord=2)), 1.0 / 3.0)
            self.assertLessEqual(float(np.sum(hot[0] ** 2)), (E - b) / (4096.0**2) + 1e-14)

        a_vec = np.array([4096, 0], dtype=np.int64)
        for count in (2, 1):
            self.assertFalse(bool(v.compose([a_vec], safety_count=count)[0].any()))
        np.testing.assert_array_equal(v.compose([a_vec], safety_count=0)[0], [1.0, 0.0])
        for bad_rows in ([a_vec] * 128, [np.array([-(2**63)], dtype=np.int64)], [np.array([np.nan])]):
            with self.assertRaises(ValueError):
                v.compose(bad_rows)

        # Orthogonal nonlinear SwiGLU interaction obstruction witness
        def f_nl(x_in: np.ndarray) -> float:
            a_c, b_c = x_in / np.sqrt(np.mean(x_in * x_in) + 1e-6)
            return float(a_c * b_c / (1.0 + np.exp(-a_c)))

        x0, y0 = np.eye(2)
        inter = f_nl(x0 + y0) - f_nl(x0) - f_nl(y0) + f_nl(0.0 * x0)
        self.assertEqual(float(x0 @ y0), 0.0)
        self.assertGreater(inter, 0.7)

    def test_03_ce_bounds_qwen7b_32671_byte_packet_and_continualllm_integration(self) -> None:
        rng = np.random.default_rng(17)
        for scale in [1e-5, 0.03, 3.0, 25.0]:
            z = rng.normal(size=(96, 15))
            u = z + scale * rng.normal(size=z.shape)
            y = rng.integers(15, size=96)
            cert = v.ce_check(z, u, y)
            self.assertLessEqual(cert["ce"], cert["range_upper"] + 1e-14)
            self.assertLessEqual(cert["range_upper"], cert["l2_upper"] + 1e-14)
            losses = (z.argmax(1) == y) & (u.argmax(1) != y)
            self.assertTrue(bool((~losses | v.risky_correct(z, u, y)).all()))

        # Qwen2.5-7B (d=3584) + BGE-M3 (d_e=1024) 14-class dbpedia packet == 32,671 bytes (< 32 KiB!)
        rng42 = np.random.default_rng(42)
        H = rng42.normal(size=(48, 3584))
        E = rng42.normal(size=(48, 1024))
        g = rng42.uniform(0.7, 1.3, 3584)
        cw_H = rng42.normal(size=(32, 3584))
        cw_E = rng42.normal(size=(32, 1024))
        projector = j.fit_frozen_h_view_projector(g, cw_H)
        metric = j.fit_classw_covariance_metric(cw_H)
        epoch = j.ImmutableClassWBasisCodec.fit_from_class_w(cw_E, cw_H, g, projector)
        router = j.DualViewCStarRouter(j.RouterConfig.compact_64kib(), h_projector=projector, dim_e=1024)
        slot = router.fit_slot("dbpedia", E, H)
        head = j.ConvexResidualHead(
            "dbpedia",
            tuple(range(14)),
            rng42.normal(size=(14, 3584)) * 0.01,
            rng42.normal(size=14),
            "reference",
            0.0,
            0.0,
        )
        z_cal, rest_cal = rng42.normal(size=(48, 14)), rng42.normal(size=48)
        packet = v.encode(slot, head, epoch, metric, H, z_cal, rest_cal, tier=j.RevocabilityTier.TIME_LOCKED)
        self.assertEqual(len(packet), 32671)
        self.assertLess(len(packet), 32768)

        view, restored, tier, unlock = v.decode(packet, epoch)
        self.assertEqual((tier, unlock), (j.RevocabilityTier.TIME_LOCKED, 0))
        router.enroll(view)
        cold = j.DualViewCStarRouter(j.RouterConfig.compact_64kib(), h_projector=projector, dim_e=1024)
        cold.enroll(v.decode(packet, epoch)[0])
        self.assertEqual(router.canonical_table_sha256(), cold.canonical_table_sha256())

        raw_out = head.apply_logits(z_cal, H)
        dec_out = restored.apply_logits(z_cal, H)
        c_cert = v.ce_check(
            np.column_stack((raw_out, rest_cal)),
            np.column_stack((dec_out, rest_cal)),
            np.arange(48) % 14,
        )
        self.assertLessEqual(c_cert["ce"], c_cert["range_upper"] + 1e-12)
        with self.assertRaises(ValueError):
            v.decode(packet, replace(epoch, epoch_id=1))
        with self.assertRaises(ValueError):
            v.decode(packet[:-1] + bytes([packet[-1] ^ 1]), epoch)

        # ContinualLLM use_lemma_cpp_lock=True end-to-end Hot == Cold
        llm = j.ContinualLLM.create_offline_demo(seed=42)
        llm.use_lemma_cpp_lock = True
        tr_a = [("positive battery great battery life", " Positive")] * 8 + [
            ("negative broken awful screen broken", " Negative")
        ] * 8
        tr_b = [("entailment premise implies hypothesis", " Entailment")] * 8 + [
            ("contradiction premise refutes hypothesis", " Contradiction")
        ] * 8
        self.assertTrue(llm.learn_skill("s_a", tr_a, verbalizers=[" Positive", " Negative"]).admitted)
        self.assertTrue(llm.learn_skill("s_b", tr_b, verbalizers=[" Entailment", " Contradiction"]).admitted)
        served_z, meta = llm.serve_logits_with_audit("positive battery great battery life")
        self.assertTrue(meta.get("lemma_cpp_locked"))
        self.assertLess(abs(float(meta["outside_ce_drift_nats"])), 1e-12)
        self.assertEqual(served_z.dtype, np.float32)
        llm.unlearn_skill("s_a")
        self.assertTrue(llm.verify_hot_eq_cold(["s_b"]).passed)

    def test_04_orthogonal_int4_residual_subspace_lbfgs_and_slot_calibration(self) -> None:
        """Regression lock against the Stage-4B oblique-projection int4 collapse, uncalibrated
        pre-quantization routing floors, and post-hoc classw-only head truncation."""
        rng = np.random.default_rng(20261212)
        d_e, d_h = 1024, 3584
        g = rng.uniform(0.7, 1.3, d_h)
        cw_E = rng.standard_normal((128, d_e))
        cw_E /= np.linalg.norm(cw_E, axis=1, keepdims=True)
        cw_H = rng.standard_normal((128, d_h))
        h_proj = j.fit_frozen_h_view_projector(g, cw_H)
        cw_metric = j.fit_classw_covariance_metric(cw_H, eps=0.02)
        codec = j.ImmutableClassWBasisCodec.fit_from_class_w(cw_E, cw_H, g, h_proj, epoch_id=0)
        cfg = j.RouterConfig.compact_64kib()

        # 1. Verify _residual lives strictly inside span(B_H)^perp even under high-cond joint metric!
        dir_h = rng.standard_normal((6, d_h))
        dir_h /= np.linalg.norm(dir_h, axis=1, keepdims=True)
        h_dom = cw_H[rng.integers(0, 128, 120)] * 0.4 + (rng.standard_normal((120, 6)) @ dir_h) * 12.0
        A = cw_metric.H_tilde / g
        h_g = h_dom / g

        def joint(X: np.ndarray) -> np.ndarray:
            return (X @ A.T) @ A + X * (cw_metric.alpha_iso / g**2) + (X @ h_g.T) @ h_g / len(h_g)

        dirs = v._residual(dir_h, codec.B_H, 7, joint)
        leak_in_B = float(np.max(np.linalg.norm((dirs @ codec.B_H.T) @ codec.B_H, axis=1)))
        self.assertLess(leak_in_B, 1e-10)

        # 2. Verify multi-task (K=14, 5, 2) calibrated 32KiB encoding preserves routing + accuracy
        #    AND stays <= 32,671 B with bit-exact BASE(0) & Hot == Cold excision!
        r_raw = j.DualViewCStarRouter(cfg, h_projector=h_proj, dim_e=d_e)
        r_32k = j.DualViewCStarRouter(cfg, h_projector=h_proj, dim_e=d_e)
        h_raw: dict[str, j.ConvexResidualHead] = {}
        h_32k: dict[str, j.ConvexResidualHead] = {}
        pkts: dict[str, bytes] = {}
        eval_rows = []
        # Create disjoint task subspaces partially outside 256D Class-W
        Q_e, _ = np.linalg.qr(rng.standard_normal((d_e, 18)))
        Q_h, _ = np.linalg.qr(rng.standard_normal((d_h, 24)))
        for idx, (tid, k_cls) in enumerate((("dbpedia", 14), ("amazon", 5), ("sst2", 2))):
            de = Q_e[:, idx * 6 : (idx + 1) * 6].T
            dh = Q_h[:, idx * 8 : (idx + 1) * 8].T
            me = de[0]
            mh = dh[0]
            W_sig = rng.standard_normal((k_cls, 6))

            def _gen(n_s: int):
                ce = rng.standard_normal((n_s, 6))
                e_m = me[None, :] * 2.5 + (ce @ de) * 0.35 + cw_E[rng.integers(0, 128, n_s)] * 0.25
                e_m /= np.linalg.norm(e_m, axis=1, keepdims=True)
                ch = rng.standard_normal((n_s, 6))
                h_m = mh[None, :] * 35.0 + (ch @ dh[1:7]) * 12.0 + cw_H[rng.integers(0, 128, n_s)] * 0.4
                y_m = np.argmax(ch @ W_sig.T, axis=1).astype(np.int64)
                return e_m, h_m, np.zeros((n_s, k_cls)), np.full(n_s, -4.0), y_m

            e_tr, h_tr, z_tr, rest_tr, y_tr = _gen(160)
            e_va, h_va, z_va, rest_va, y_va = _gen(48)
            e_te, h_te, z_te, _rest_te, y_te = _gen(100)

            slot = r_raw.fit_slot(tid, e_tr, h_tr)
            head = j.fit_convex_full_class_residual_head(
                tid,
                h_tr,
                z_tr,
                y_tr,
                h_va,
                z_va,
                y_va,
                tuple(range(k_cls)),
                classw_metric=cw_metric,
                g_final=g,
                lse_rest_train=rest_tr,
                lse_rest_val=rest_va,
            )
            r_raw.enroll(slot)
            h_raw[tid] = head
            pkt = v.encode(
                slot,
                head,
                codec,
                cw_metric,
                h_tr,
                z_tr,
                rest_tr,
                tier=j.RevocabilityTier.TIME_LOCKED,
                e_train_cal=e_tr,
                h_view_cal=h_proj.project(h_tr),
                router_cfg=cfg,
                y_train=y_tr,
                H_val=h_va,
                z_val=z_va,
                rest_val=rest_va,
                y_val=y_va,
            )
            self.assertLessEqual(len(pkt), 32671)
            if k_cls == 14:
                self.assertEqual(len(pkt), 32671)
            pkts[tid] = pkt
            sl_d, hd_d, _, _ = v.decode(pkt, codec)
            r_32k.enroll(sl_d)
            h_32k[tid] = hd_d
            eval_rows.append((tid, k_cls, e_te, h_te, z_te, y_te))

        raw_accs, pkt_accs, rtr_hits = [], [], []
        for tid, k_cls, e_te, h_te, z_te, y_te in eval_rows:
            rr = r_raw.route_batch(e_te, h_te)
            rp = r_32k.route_batch(e_te, h_te)
            rtr_hits.append(float(np.mean([x == tid for x in rp])))
            zr, zp = z_te.copy(), z_te.copy()
            for qi in range(len(y_te)):
                if rr[qi] == tid:
                    zr[qi : qi + 1] = h_raw[tid].apply_logits(zr[qi : qi + 1], h_te[qi : qi + 1])
                if rp[qi] == tid:
                    zp[qi : qi + 1] = h_32k[tid].apply_logits(zp[qi : qi + 1], h_te[qi : qi + 1])
            raw_accs.append(float(np.mean(np.argmax(zr, axis=1) == y_te)))
            pkt_accs.append(float(np.mean(np.argmax(zp, axis=1) == y_te)))

        self.assertGreaterEqual(float(np.mean(rtr_hits)), 0.95)
        drop_pp = 100.0 * (float(np.mean(raw_accs)) - float(np.mean(pkt_accs)))
        self.assertLessEqual(drop_pp, 1.5, f"Expected tiny 32KiB accuracy drop, got {drop_pp:.2f} pp")

        # 3. Verify BASE(0) head stays bit-exact zero & Hot == Cold excision holds after calibration!
        zero_head = j.ConvexResidualHead(
            "sst2", (0, 1), np.zeros((2, d_h)), np.zeros(2), "BASE(0)", 0.5, 1.0
        )
        pkt_b0 = v.encode(
            r_raw.active_slots["sst2"],
            zero_head,
            codec,
            cw_metric,
            h_tr,
            z_tr,
            rest_tr,
            tier=j.RevocabilityTier.TIME_LOCKED,
            e_train_cal=e_tr,
            h_view_cal=h_proj.project(h_tr),
            router_cfg=cfg,
        )
        _, hd_b0, _, _ = v.decode(pkt_b0, codec)
        self.assertEqual(hd_b0.selected_tag, "BASE(0)")
        self.assertFalse(bool(np.any(hd_b0.delta_w) or np.any(hd_b0.delta_b)))

        r_32k.hot_excise("amazon")
        r_cold = j.DualViewCStarRouter(cfg, h_projector=h_proj, dim_e=d_e)
        for surv in ("sst2", "dbpedia"):
            r_cold.enroll(v.decode(pkts[surv], codec)[0])
        self.assertEqual(r_32k.canonical_table_sha256(), r_cold.canonical_table_sha256())

    def test_05_omp_head_first_int4_survives_11x_qwen_outliers_without_starvation(self) -> None:
        """Regression lock against high-variance routing starving subtle K=2/K=10 heads under 11x RMSNorm outliers."""
        rng = np.random.default_rng(42)
        d_e, d_h = 1024, 3584
        g = rng.uniform(0.6, 1.4, d_h)
        g[:8] = rng.uniform(6.0, 11.0, 8)
        cw_E = rng.standard_normal((128, d_e))
        cw_E /= np.linalg.norm(cw_E, axis=1, keepdims=True)
        cw_H = rng.standard_normal((128, d_h)) * g[None, :]
        h_proj = j.fit_frozen_h_view_projector(g, cw_H)
        cw_metric = j.fit_classw_covariance_metric(cw_H, eps=0.02)
        codec = j.ImmutableClassWBasisCodec.fit_from_class_w(cw_E, cw_H, g, h_proj, epoch_id=0)
        cfg = j.RouterConfig.compact_64kib()
        r_raw = j.DualViewCStarRouter(cfg, h_projector=h_proj, dim_e=d_e)
        Q_h, _ = np.linalg.qr(rng.standard_normal((d_h, 30)))

        for name, K in (("multirc_K2", 2), ("yahoo_K10", 10)):
            R_dirs = Q_h[:, :10].T
            C_dirs = Q_h[:, 10 : 10 + K].T

            def _mk(n_s: int):
                e = rng.standard_normal((n_s, d_e))
                e /= np.linalg.norm(e, axis=1, keepdims=True)
                h_mean = (rng.standard_normal((n_s, 10)) @ R_dirs) * 20.0 + R_dirs[0][None, :] * 45.0
                c_lat = rng.standard_normal((n_s, K))
                h_m = (h_mean + (c_lat @ C_dirs) * 1.8) * g[None, :]
                y_m = np.argmax(c_lat, axis=1).astype(np.int64)
                return e, h_m, np.zeros((n_s, K)), np.full(n_s, -4.0), y_m

            e_tr, h_tr, z_tr, rest_tr, y_tr = _mk(200)
            e_va, h_va, z_va, rest_va, y_va = _mk(48)
            e_te, h_te, z_te, _, y_te = _mk(200)
            slot = r_raw.fit_slot(name, e_tr, h_tr)
            head = j.fit_convex_full_class_residual_head(
                name,
                h_tr,
                z_tr,
                y_tr,
                h_va,
                z_va,
                y_va,
                tuple(range(K)),
                classw_metric=cw_metric,
                g_final=g,
                lse_rest_train=rest_tr,
                lse_rest_val=rest_va,
            )
            pkt = v.encode(
                slot,
                head,
                codec,
                cw_metric,
                h_tr,
                z_tr,
                rest_tr,
                tier=j.RevocabilityTier.TIME_LOCKED,
                e_train_cal=e_tr,
                h_view_cal=h_proj.project(h_tr),
                router_cfg=cfg,
                H_val=h_va,
                z_val=z_va,
                rest_val=rest_va,
            )
            self.assertLessEqual(len(pkt), 32671)
            _, hd_d, _, _ = v.decode(pkt, codec)
            raw_z = head.apply_logits(z_te, h_te)
            dec_z = hd_d.apply_logits(z_te, h_te)
            mean_err = float(np.mean(np.abs(dec_z - raw_z)))
            self.assertLess(mean_err, 0.25, f"{name}: expected tight OMP logit fidelity, got {mean_err:.4f}")
            drop_pp = 100.0 * (float(np.mean(raw_z.argmax(1) == y_te)) - float(np.mean(dec_z.argmax(1) == y_te)))
            self.assertLessEqual(drop_pp, 1.0, f"{name}: head accuracy dropped {drop_pp:.2f} pp")


if __name__ == "__main__":
    unittest.main()
