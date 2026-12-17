"""Jubilee v2.0 — NeuroGenesis & Dense-to-Sparse Certified Growth (Problem #2) Test Suite.

Verifies `NeuroGenesisGrowthVerified.lean` (15 pure-Init theorems) & `NeuroGenesisReal.lean`
(6 Mathlib real-analysis theorems) runtime contracts in `jubilee_ai.neurogenesis`:
  - `compensated_rms` exact zero-padding RMSNorm scaling law & naive-expansion obstruction
  - `ScalarUnit` & `LiveBank` exact bypass, immutability, and all `3!` deletion orders `Hot == Cold`
  - `partition_boxes` & `sparse_swiglu` rational channel partitioning & certified box coverage
  - `attention_lip`, `swiglu_lip`, and `radii` rational Lipschitz drift tubes
  - 28-layer synthetic Transformer alien-feature escape: 1 scalar at Layer 0 reaches `100.0%`
    (vs `50.0%` frozen-trunk / Layer-19 ceiling) with `0.0` protected drift & `0` routing drift
  - `ContinualLLM.fit_and_enroll_growth_unit` + `unlearn_skill` + `verify_hot_eq_cold`.
"""
from __future__ import annotations

import importlib.util
import itertools
import math
import os
import sys
import threading
import unittest
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
from types import SimpleNamespace

import numpy as np

if os.environ.get("JUBILEE_TEST_INSTALLED") != "1":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import jubilee_ai as jai
from jubilee_ai.data_plane import rmsnorm_fp64
from jubilee_ai.neurogenesis import (
    LiveBank,
    ScalarUnit,
    attention_lip,
    build_torch_unit,
    compensated_rms,
    forward_growth_logits,
    partition_boxes,
    radii,
    sparse_swiglu,
    swiglu_lip,
)

HAS_TORCH = importlib.util.find_spec("torch") is not None
HAS_HF = importlib.util.find_spec("transformers") is not None


def _make_unit(key: str = "new", d: int = 4) -> ScalarUnit:
    e = np.eye(d)
    return ScalarUnit.freeze(key, 0, 0.25, 1.0 / 16.0, np.ones(d), e[1], e[0], e[2])


class TestV2NeuroGenesis(unittest.TestCase):
    def test_01_rmsnorm_zero_padding_compensation_and_obstruction(self) -> None:
        rng = np.random.default_rng(123)
        x = rng.normal(size=(8, 7))
        g = rng.normal(size=7)
        for d in (8, 23):
            padded = np.pad(x, ((0, 0), (0, d - 7)))
            for eps in (1e-6, 1.0, 100.0):
                base = rmsnorm_fp64(x, g, eps)
                wrong = rmsnorm_fp64(padded, np.pad(g, (0, d - 7)), eps)
                self.assertGreater(float(np.max(np.abs(wrong[:, :7] - base))), 1e-8)
                new = rmsnorm_fp64(padded, *compensated_rms(g, eps, d))
                np.testing.assert_allclose(new[:, :7], base, atol=1e-14, rtol=1e-14)

    def test_02_bypass_rejections_and_all_deletion_orders_hot_eq_cold(self) -> None:
        a = _make_unit()
        x = np.array([1.0, 1.0, -0.0, 0.0])
        self.assertIs(a.apply(x, gate_open=False), x)
        self.assertIs(replace(a, alpha=0.0).apply(x, gate_open=True), x)
        self.assertFalse(np.array_equal(a.apply(x, gate_open=True), x))
        self.assertFalse(a.factors().flags.writeable)
        with self.assertRaises(ValueError):
            a.apply(x, gate_open=1)  # type: ignore[arg-type]
        for patch in (
            dict(layer=True),
            dict(alpha=np.nan),
            dict(eps=0.0),
            dict(rows=b"x"),
            dict(alpha=float("inf")),
        ):
            with self.assertRaises(ValueError):
                replace(a, **patch)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            LiveBank((a, a))

        us = [replace(_make_unit(k), alpha=(j + 1) / 8.0) for j, k in enumerate("dcba")]
        bank = LiveBank(tuple(us))
        self.assertEqual(bank.manifest(), LiveBank(tuple(reversed(us))).manifest())
        for order in itertools.permutations("abc"):
            hot, removed = bank, set()
            for k in order:
                hot = hot.without(k).without(k)
                removed.add(k)
                cold = LiveBank(tuple(t for t in us if t.key not in removed))
                self.assertEqual(hot.manifest(), cold.manifest())
                for u_h, u_c in zip(hot.units, cold.units):
                    self.assertEqual(
                        u_h.apply(x, gate_open=True).tobytes(),
                        u_c.apply(x, gate_open=True).tobytes(),
                    )
            self.assertEqual(hot.without("d").manifest(), LiveBank().manifest())

    def test_03_dense_to_sparse_swiglu_and_lipschitz_certificates(self) -> None:
        g = u = np.array([[1.0, 0.0], [0.0, 1.0], [1.0, 1.0]])
        v = np.array([[2.0, 3.0, 1.0], [1.0, 4.0, -1.0]])
        boxes = [([-1.0, 0.0], [1.0, 0.0]), ([0.0, -1.0], [0.0, 1.0])]
        plan = partition_boxes(g, u, v, boxes)
        self.assertEqual((plan.shared, plan.experts, plan.bound), ((2,), ((0,), (1,)), F(0)))
        for route in range(2):
            x = np.eye(2)[route] * np.linspace(-1.0, 1.0, 21)[:, None]
            z = x @ g.T
            dense = (z / (1.0 + np.exp(-z)) * z) @ v.T
            np.testing.assert_allclose(sparse_swiglu(x, g, u, v, plan, route), dense, atol=1e-14)
        for x_bad, down_bad in ((np.ones(2), v), (np.zeros(2), v + 1.0)):
            with self.assertRaises(ValueError):
                sparse_swiglu(x_bad, g, u, down_bad, plan, 0)

        g2 = u2 = v2 = np.eye(2)
        boxes2 = [([0.0, 0.0], [1.0, 0.125]), ([0.0, 0.0], [0.125, 1.0])]
        exact = partition_boxes(g2, u2, v2, boxes2)
        self.assertEqual(exact.shared, (0, 1))
        approx_plan = partition_boxes(g2, u2, v2, boxes2, F(1, 32))
        self.assertEqual(approx_plan.bound, F(1, 32))
        self.assertEqual(approx_plan.shared, ())
        xq = np.array([1.0, 0.125])
        err = float(np.linalg.norm(sparse_swiglu(xq, g2, u2, v2, approx_plan, 0) - xq * xq / (1.0 + np.exp(-xq))))
        self.assertGreater(err, 0.0)
        self.assertLessEqual(err, float(approx_plan.bound))

        a_lip = attention_lip(*([F(1)] * 7))
        s_lip = swiglu_lip(*([F(1)] * 5))
        self.assertEqual((a_lip, s_lip), (F(3), F(9, 4)))
        self.assertEqual(radii([(F(1), a_lip, F(0), F(0))] * 56)[-1], F(0))
        self.assertEqual(
            radii([(F(1), a_lip, F(1, 4), F(1)), (F(1), s_lip, F(0), F(1))])[-1],
            F(13, 16),
        )

    def test_04_28_layer_alien_feature_escape_pure_numpy_and_continualllm_hot_eq_cold(self) -> None:
        """Pure-NumPy 28-layer Transformer proof: 1 scalar at Layer 0 achieves 100.0% held-out
        accuracy where every deterministic Layer-19+ upper-only learner is capped at 50.0%!
        """
        eps = 1.0 / 16.0
        eye16 = np.eye(16)
        mask = np.r_[np.zeros(3), np.ones(12), 0.0]
        angles = np.arange(2)[:, None, None] * (10000.0 ** (-np.arange(4) / 4.0))
        c_rot, s_rot = np.cos(angles), np.sin(angles)

        def make_data(marker: float) -> np.ndarray:
            x = np.zeros((1024, 2, 16))
            for i in range(len(x)):
                x[i, :, :3] = (2 * (i % 2) - 1, marker, 2 * ((i // 2) % 2) - 1)
                for t_i in range(2):
                    word = (i // 4) * 17 + 937 * t_i
                    x[i, t_i, 3:15] = [2 * ((word >> j) & 1) - 1 for j in range(12)]
            return x

        def np_norm(x: np.ndarray) -> np.ndarray:
            return x / np.sqrt(np.mean(x * x, axis=-1, keepdims=True) + eps)

        def np_tail(x: np.ndarray) -> np.ndarray:
            v = (np_norm(x) * mask / 64.0).reshape(-1, 2, 2, 8)
            ev, od = v[..., ::2], v[..., 1::2]
            q = np.stack((ev * c_rot - od * s_rot, ev * s_rot + od * c_rot), axis=-1).reshape(v.shape)
            gap = (q[:, 1] * (q[:, 1] - q[:, 0])).sum(axis=-1, keepdims=True) / math.sqrt(8.0)
            p = 1.0 / (1.0 + np.exp(-gap))
            att = np.stack((v[:, 0], (1.0 - p) * v[:, 0] + p * v[:, 1]), axis=1)
            x = x + att.reshape(x.shape) * mask / 64.0
            a = np_norm(x) * mask / 64.0
            return x + (a / (1.0 + np.exp(-a))) * a * mask / 64.0

        def np_pass(x: np.ndarray, unit: ScalarUnit | None = None, gate: bool = False):
            states = []
            for i in range(28):
                if i == 1:
                    val = np_norm(x)[..., :1]
                    x = x - np.concatenate((val[:, :1], val.mean(axis=1, keepdims=True)), axis=1) * eye16[0]
                elif i >= 2:
                    x = np_tail(x)
                if unit is not None and i == unit.layer:
                    x = unit.apply(x, gate_open=gate)
                states.append(x)
            h = np_norm(x)[:, -1]
            return states, h[:, 15] + h[:, 2] / 8.0

        protected, alien = make_data(-1.0), make_data(1.0)
        # Finite-difference exact 1-scalar step at alpha=0 on 256 alien training pairs
        u0 = ScalarUnit.freeze("alien", 0, 0.0, eps, np.ones(16), eye16[1], eye16[0], eye16[15])
        _, z0 = np_pass(alien[:256], u0, True)
        _, z_eps = np_pass(alien[:256], replace(u0, alpha=1e-7), True)
        dz_dalpha = (z_eps - z0) / 1e-7
        y_tr = alien[:256, -1, 0]
        grad0 = float(np.mean((z0 - y_tr) * dz_dalpha))
        self.assertLess(grad0, -0.70)
        trained_unit = replace(u0, alpha=-grad0)

        # Verify byte-identical Layer-19 states across all 384 held-out opposite-label pairs
        base_states_alien, base_scores_alien = np_pass(alien)
        self.assertEqual(base_states_alien[19][::2].tobytes(), base_states_alien[19][1::2].tobytes())
        _, late_scores = np_pass(alien, replace(trained_unit, layer=19), True)
        _, grown_scores = np_pass(alien, trained_unit, True)
        y_te = alien[256:, -1, 0]

        acc_base = float(np.mean(np.where(base_scores_alien[256:] >= 0.0, 1.0, -1.0) == y_te))
        acc_late = float(np.mean(np.where(late_scores[256:] >= 0.0, 1.0, -1.0) == y_te))
        acc_grown = float(np.mean(np.where(grown_scores[256:] >= 0.0, 1.0, -1.0) == y_te))
        self.assertEqual(acc_base, 0.5)
        self.assertEqual(acc_late, 0.5)
        self.assertEqual(acc_grown, 1.0)

        # Protected domain: 0.0 logit drift & byte-identical across all 28 layers
        p_base_states, p_base_scores = np_pass(protected)
        p_grown_states, p_grown_scores = np_pass(protected, trained_unit, False)
        self.assertEqual(p_base_scores.tobytes(), p_grown_scores.tobytes())
        for s_b, s_g in zip(p_base_states, p_grown_states):
            self.assertEqual(s_b.tobytes(), s_g.tobytes())

        # ContinualLLM fit_and_enroll_growth_unit + unlearn_skill + reversed-order Hot == Cold
        llm = jai.ContinualLLM.create_offline_demo(seed=42, d_model=16, num_layers=4)
        rng = np.random.default_rng(99)
        h_own = rng.standard_normal((24, 16))
        t_own = np.outer(h_own[:, 0] * h_own[:, 1], eye16[15] * 0.5)
        u_a, m_a = llm.fit_and_enroll_growth_unit("ng_a", 0, h_own, t_own)
        u_b, m_b = llm.fit_and_enroll_growth_unit("ng_b", 1, h_own * 0.8, t_own * 0.6)
        self.assertTrue(m_a["admitted"] and m_b["admitted"])
        self.assertLess(m_a["mse_after"], m_a["mse_before"])
        self.assertTrue(llm.verify_hot_eq_cold(["ng_a", "ng_b"]).passed)

        rec = llm.unlearn_skill("ng_a")
        self.assertTrue(rec.was_active and rec.tombstoned)
        # Sticky C* prevents re-enrolling ng_a
        self.assertFalse(llm.enroll_growth_unit(u_a))
        self.assertTrue(llm.verify_hot_eq_cold(["ng_b"]).passed)

    @unittest.skipUnless(HAS_TORCH, "optional torch")
    def test_05_torch_autograd_and_signed_zero(self) -> None:
        import torch

        a = _make_unit()
        layer = build_torch_unit(replace(a, alpha=0.0))
        self.assertEqual(sum(p.numel() for p in layer.parameters()), 1)
        x = torch.tensor([1.0, 1.0, -0.0, 0.0], dtype=torch.float64)
        self.assertIs(layer(x, gate_open=False), x)
        y = layer(x, gate_open=True)
        self.assertTrue(torch.equal(x, y))
        (y[2] - 1.0).square().backward()
        self.assertLess(float(layer.alpha.grad.item()), 0.0)
        self.assertIs(layer.eval()(x, gate_open=True), x)
        trained = build_torch_unit(a).eval()
        np.testing.assert_allclose(
            trained(x, gate_open=True).detach().numpy(),
            a.apply(x.numpy(), gate_open=True),
            atol=1e-14,
        )

    @unittest.skipUnless(HAS_HF and HAS_TORCH, "optional torch and transformers")
    def test_06_tiny_qwen_offline_hook_isolation(self) -> None:
        import torch
        from transformers import BatchEncoding, Qwen2Config, Qwen2ForCausalLM
        from jubilee_ai.hf_wrapper import HuggingFaceBackend

        backend = HuggingFaceBackend.__new__(HuggingFaceBackend)
        backend._torch, backend.device = torch, torch.device("cpu")
        backend._hook_ctx_tls, backend._hook_lock = threading.local(), threading.RLock()
        backend._hook_handles, backend._attached_hook_mode = [], None
        backend._st_encoder, backend.num_layers = None, 2
        backend.tokenizer = lambda *a, **k: BatchEncoding(
            dict(input_ids=torch.tensor([[1, 4, 6]]), attention_mask=torch.ones(1, 3, dtype=torch.long))
        )
        with torch.random.fork_rng(devices=[]):
            torch.manual_seed(71)
            config = Qwen2Config(
                vocab_size=16,
                hidden_size=16,
                intermediate_size=24,
                num_hidden_layers=2,
                num_attention_heads=2,
                num_key_value_heads=1,
                max_position_embeddings=32,
            )
            backend.model = Qwen2ForCausalLM(config).eval()
        before = backend.encode_all_views_and_logits(["x"])
        original_hooks = backend._resolve_decoder_layers()[0]._forward_hooks.copy()
        decision = SimpleNamespace(safety_vetoed=False, active_non_safety=())

        def route(e, h, **kw):
            self.assertEqual(e.tobytes(), before[0][0].tobytes())
            self.assertEqual(h.tobytes(), before[1][0].tobytes())
            self.assertEqual(kw["h_mid_query"].tobytes(), before[2][0].tobytes())
            return decision

        def run_eval(bank, authorize=lambda *_: "new"):
            return forward_growth_logits(
                backend, SimpleNamespace(route_multilane=route), "x", bank, authorize=authorize
            )

        bank = LiveBank((_make_unit(d=16),))
        self.assertIsNone(run_eval(LiveBank()))
        self.assertIsNone(run_eval(bank, lambda *_: None))
        decision.safety_vetoed = True
        self.assertIsNone(run_eval(bank, lambda *_: self.fail("veto ignored")))
        decision.safety_vetoed = False
        decision.active_non_safety = ("legacy",)
        self.assertIsNone(run_eval(bank, lambda *_: self.fail("legacy route overridden")))
        decision.active_non_safety = ()
        _, logits = run_eval(bank)  # type: ignore[misc]
        self.assertNotEqual(before[-1][0].tobytes(), logits.tobytes())
        self.assertIsNone(backend.get_active_hook_ctx())
        self.assertEqual(backend._resolve_decoder_layers()[0]._forward_hooks, original_hooks)


if __name__ == "__main__":
    unittest.main()
