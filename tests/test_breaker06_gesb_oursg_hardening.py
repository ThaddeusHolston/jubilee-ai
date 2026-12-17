"""Breaker 06 Regression Suite: Track 1 (Ours-G v1) & Track 3 (GESB-Z / DeepCompositionalBankV2) Hardening."""
from __future__ import annotations

import math
import sys
import types
import unittest
from unittest.mock import patch

import numpy as np

from jubilee_ai.data_plane import (
    COMP_MAX_INT64_COORD,
    MAX_PERSISTENT_BYTES_PER_SKILL,
    DeepCompositionalBankV2,
    DyadicInt8Factor,
    ExactCompositionalBank,
    ExactCompositionalSkill,
    ExactQuantized28LayerLoRASidecar,
    ExactQuantizedLoRAModule,
    FrozenClassWFrame,
    Gated28LayerLoRASidecar,
    GatedLoRALayer,
    GenerativeLoRAConfig,
    GenerativeRoutingMode,
    build_pure_torch_gesb_lora_hook,
    compile_p4_certified_quantized_lora_module,
    compose_layer_module_exact_np,
    compute_lora_spectral_norm_qr,
    compute_subspace_coherence_mu,
    enforce_hard_p4_spectral_cap,
    fit_frozen_classw_frame,
    gesb_z_compose_frame_coords,
    gesb_z_compose_torch,
    quantize_dyadic_int8,
    rmsnorm_fp64,
)
from jubilee_ai.hf_wrapper import (
    ContinualLLM,
    OursGContinualEngine,
    PinnedCausalTransformerBackend,
    SyntheticDemoBackend,
    fit_deep_generative_lora_numpy,
)
from jubilee_ai.router import SkillLane


def _build_mock_torch() -> types.ModuleType:
    """Self-contained NumPy-backed mock of torch ops exercised by GESB-Z torch hooks."""
    m = types.ModuleType("torch")
    m.float64 = np.float64
    m.float32 = np.float32
    m.float16 = np.float16
    m.int64 = np.int64
    m.bool = np.bool_

    class _BF16:
        name = "bfloat16"

        def __repr__(self) -> str:
            return "torch.bfloat16"

    m.bfloat16 = _BF16()

    def _to_bf16_np(arr: np.ndarray) -> np.ndarray:
        u = np.asarray(arr, dtype=np.float32).view(np.uint32)
        lsb = (u >> np.uint32(16)) & np.uint32(1)
        u_bf = (u + np.uint32(0x7FFF) + lsb) & np.uint32(0xFFFF0000)
        return u_bf.view(np.float32)

    class MockTensor:
        def __init__(self, arr: np.ndarray, dtype=None, device: str = "cpu") -> None:
            self.device = str(device)
            if dtype is m.bfloat16:
                self.dtype = m.bfloat16
                self._arr = _to_bf16_np(arr)
            else:
                dt = dtype if dtype is not None else arr.dtype
                self.dtype = dt
                self._arr = np.asarray(arr, dtype=dt)

        @property
        def shape(self):
            return self._arr.shape

        @property
        def ndim(self) -> int:
            return self._arr.ndim

        @property
        def T(self):
            return MockTensor(self._arr.T, dtype=self.dtype, device=self.device)

        def numel(self) -> int:
            return int(self._arr.size)

        def to(self, dtype=None, device=None):
            return MockTensor(
                self._arr.copy(),
                dtype=dtype if dtype is not None else self.dtype,
                device=str(device) if device is not None else self.device,
            )

        def __matmul__(self, other):
            if self.device != other.device:
                raise RuntimeError(f"Device mismatch: {self.device} vs {other.device}")
            return MockTensor(self._arr @ other._arr, dtype=self.dtype, device=self.device)

        def __mul__(self, other):
            if isinstance(other, MockTensor):
                if self.device != other.device:
                    raise RuntimeError(f"Device mismatch: {self.device} vs {other.device}")
                return MockTensor(self._arr * other._arr, dtype=self.dtype, device=self.device)
            return MockTensor(self._arr * other, dtype=self.dtype, device=self.device)

        def __rmul__(self, other):
            return self.__mul__(other)

        def __add__(self, other):
            if isinstance(other, MockTensor):
                if self.device != other.device:
                    raise RuntimeError(f"Device mismatch: {self.device} vs {other.device}")
                return MockTensor(self._arr + other._arr, dtype=self.dtype, device=self.device)
            return MockTensor(self._arr + other, dtype=self.dtype, device=self.device)

        def __sub__(self, other):
            if isinstance(other, MockTensor):
                if self.device != other.device:
                    raise RuntimeError(f"Device mismatch: {self.device} vs {other.device}")
                return MockTensor(self._arr - other._arr, dtype=self.dtype, device=self.device)
            return MockTensor(self._arr - other, dtype=self.dtype, device=self.device)

        def __rsub__(self, other):
            return MockTensor(other - self._arr, dtype=self.dtype, device=self.device)

        def __truediv__(self, other):
            ov = other._arr if isinstance(other, MockTensor) else other
            return MockTensor(self._arr / ov, dtype=self.dtype, device=self.device)

        def __gt__(self, other):
            ov = other._arr if isinstance(other, MockTensor) else other
            return MockTensor(self._arr > ov, dtype=np.bool_, device=self.device)

        def __lt__(self, other):
            ov = other._arr if isinstance(other, MockTensor) else other
            return MockTensor(self._arr < ov, dtype=np.bool_, device=self.device)

        def __ge__(self, other):
            ov = other._arr if isinstance(other, MockTensor) else other
            return MockTensor(self._arr >= ov, dtype=np.bool_, device=self.device)

        def __eq__(self, other):
            ov = other._arr if isinstance(other, MockTensor) else other
            return MockTensor(self._arr == ov, dtype=np.bool_, device=self.device)

        def __getitem__(self, idx):
            return MockTensor(self._arr[idx], dtype=self.dtype, device=self.device)

        def __setitem__(self, idx, val) -> None:
            self._arr[idx] = val._arr if isinstance(val, MockTensor) else val

        def abs(self):
            return MockTensor(np.abs(self._arr), dtype=self.dtype, device=self.device)

        def max(self):
            if self._arr.size == 0:
                raise RuntimeError("empty max")
            return MockTensor(np.array(np.max(self._arr)), dtype=self.dtype, device=self.device)

        def min(self):
            if self._arr.size == 0:
                raise RuntimeError("empty min")
            return MockTensor(np.array(np.min(self._arr)), dtype=self.dtype, device=self.device)

        def all(self):
            return MockTensor(np.array(np.all(self._arr)), dtype=np.bool_, device=self.device)

        def any(self):
            return MockTensor(np.array(np.any(self._arr)), dtype=np.bool_, device=self.device)

        def item(self):
            return self._arr.item()

        def sum(self, dim=-1, keepdim=False, dtype=None):
            dt = dtype if dtype is not None else self.dtype
            return MockTensor(np.sum(self._arr, axis=dim, keepdims=keepdim, dtype=dt), dtype=dt, device=self.device)

        def reshape(self, *shape):
            sh = shape[0] if len(shape) == 1 and isinstance(shape[0], (tuple, list)) else shape
            return MockTensor(self._arr.reshape(sh), dtype=self.dtype, device=self.device)

        def index_select(self, dim, index):
            if self.device != index.device:
                raise RuntimeError("Device mismatch in index_select")
            return MockTensor(np.take(self._arr, index._arr, axis=dim), dtype=self.dtype, device=self.device)

        def index_add_(self, dim, index, source):
            if self.device != index.device or self.device != source.device:
                raise RuntimeError("Device mismatch in index_add_")
            np.add.at(self._arr, (slice(None),) * (self._arr.ndim - 1) + (index._arr,), source._arr)
            return self

    m.Tensor = MockTensor
    m.as_tensor = lambda data, dtype=None, device="cpu": MockTensor(np.asarray(data), dtype=dtype, device=device)
    m.zeros = lambda shape, dtype=np.float32, device="cpu": MockTensor(
        np.zeros(shape, dtype=np.float32 if dtype is m.bfloat16 else dtype), dtype=dtype, device=device
    )
    m.empty = lambda shape, dtype=np.float32, device="cpu": MockTensor(
        np.empty(shape, dtype=np.float32 if dtype is m.bfloat16 else dtype), dtype=dtype, device=device
    )
    m.zeros_like = lambda t, dtype=None: m.zeros(t.shape, dtype=dtype or t.dtype, device=t.device)
    m.ones_like = lambda t, dtype=None: MockTensor(
        np.ones(t.shape, dtype=dtype or t.dtype), dtype=dtype or t.dtype, device=t.device
    )
    m.arange = lambda n, dtype=np.int64, device="cpu": MockTensor(np.arange(n, dtype=dtype), dtype=dtype, device=device)
    m.bincount = lambda t, minlength=0: MockTensor(
        np.bincount(t._arr, minlength=minlength), dtype=np.int64, device=t.device
    )
    m.isfinite = lambda t: MockTensor(np.isfinite(t._arr), dtype=np.bool_, device=t.device)
    m.round = lambda t: MockTensor(np.rint(t._arr), dtype=t.dtype, device=t.device)
    m.maximum = lambda a, b: MockTensor(np.maximum(a._arr, b._arr), dtype=a.dtype, device=a.device)
    m.cat = lambda ts, dim=-1: MockTensor(
        np.concatenate([x._arr for x in ts], axis=dim), dtype=ts[0].dtype, device=ts[0].device
    )
    m.where = lambda c, a, b: MockTensor(np.where(c._arr, a._arr, b._arr), dtype=a.dtype, device=a.device)
    return m


class TestBreaker06GESBOursGHardening(unittest.TestCase):
    """Permanent regression suite for Breaker 06 (Track 1 Ours-G v1 & Track 3 GESB-Z)."""

    def test_01_l_star_trunk_freeze_consistency_and_no_downclamp(self) -> None:
        rng = np.random.default_rng(101)

        # 28-layer model defaults consistently to l_star=19 across Track 1 and Track 3
        m28 = ContinualLLM.create_offline_demo(seed=42, d_model=32, d_emb=16, vocab_size=32, num_layers=28)
        self.assertEqual(m28.deep_lora_bank.l_star, 19)
        self.assertEqual(m28.generative_lora_config.l_star, 19)
        for l_idx in (0, 14, 19):
            self.assertTrue(m28.deep_lora_bank.is_layer_frozen(l_idx))
        self.assertFalse(m28.deep_lora_bank.is_layer_frozen(20))

        # Explicit generative_lora_config propagates l_star to deep_lora_bank; conflicts fail closed
        b28 = SyntheticDemoBackend(seed=42, d_model=32, d_emb=16, vocab_size=32, num_layers=28)
        m_cfg = ContinualLLM(b28, generative_lora_config=GenerativeLoRAConfig(l_star=19))
        self.assertEqual(m_cfg.deep_lora_bank.l_star, 19)
        with self.assertRaises(ValueError):
            ContinualLLM(b28, deep_lora_l_star=10, generative_lora_config=GenerativeLoRAConfig(l_star=19))

        # Small <=20-layer offline demo keeps both tracks consistent at -1
        m4 = ContinualLLM.create_offline_demo(seed=42, d_model=32, d_emb=16, vocab_size=32, num_layers=4)
        self.assertEqual(m4.deep_lora_bank.l_star, -1)
        self.assertEqual(m4.generative_lora_config.l_star, -1)

        # fit_deep_generative_lora_numpy & OursGContinualEngine never down-clamp l_star >= num_layers - 1
        backend6 = PinnedCausalTransformerBackend(seed=101, d_model=32, d_emb=24, vocab_size=48, num_layers=6)
        for req_ls in (5, 19):
            cfg = GenerativeLoRAConfig(l_star=req_ls, target_modules=("q_proj", "v_proj", "o_proj"), rank=2, alpha=8.0, max_iter=5)
            pairs = [("clinical dosage alpha_fn", "mg_kg renal_adjust")]
            sc = fit_deep_generative_lora_numpy(f"f_{req_ls}", backend6, pairs, pairs, ("explain thermodynamics",), config=cfg)
            eng = OursGContinualEngine(backend6, lora_config=cfg)
            self.assertEqual(sc.l_star, req_ls)
            self.assertEqual(eng.effective_l_star, req_ls)
            self.assertEqual(sc.selected_tag, "BASE(0)")
            self.assertEqual(len(sc.modules), 0)

        # DeepCompositionalBankV2.enroll_sidecar clones sidecar & zeros frozen layers + p4_norms
        frames4 = [fit_frozen_classw_frame(rng.normal(0, 1, (16, 32)), r_principal=4) for _ in range(4)]
        bank4 = DeepCompositionalBankV2(frames4, l_star=2)
        sc4 = Gated28LayerLoRASidecar("fcheck", 32, 32, num_layers=4, rank=4, alpha=8.0, seed=1)
        for l_i in range(4):
            sc4.layers[l_i].lora_B = rng.normal(0, 0.5, (32, 4)).astype(np.float32)
        bank4.enroll_sidecar(sc4, check_cstar=False)
        compiled = bank4.active_skills["fcheck"]
        self.assertEqual(compiled.p4_norms[:3], (0.0, 0.0, 0.0))
        self.assertTrue(np.all(compiled.sidecar.layers[2].lora_B == 0.0))
        h_probe = rng.normal(0.0, 1.0, size=(32,)).astype(np.float32)
        before_mut = bank4.compose_layer_delta(3, h_probe, {})[0].copy()
        sc4.layers[3].lora_B *= 100.0
        np.testing.assert_array_equal(before_mut, bank4.compose_layer_delta(3, h_probe, {})[0])

        # ExactQuantized28LayerLoRASidecar rejects dict-key vs module layer_idx mismatch
        mod_fake = compile_p4_certified_quantized_lora_module(
            layer_idx=0, module_name="q_proj", lora_A=np.ones((2, 8)), lora_B=np.ones((8, 2)) * 0.01, alpha=2.0, max_spectral_norm=1.0
        )
        with self.assertRaises(ValueError):
            ExactQuantized28LayerLoRASidecar("bad", 6, 4, 16, "OK", 1.0, 1.5, 0.0, {(5, "q_proj"): mod_fake})

    def test_02_gesb_z_k_factorial_invariance_and_int64_overflow_guards(self) -> None:
        d, r_p = 3584, 16
        block_ids = np.empty(r_p + d, dtype=np.int64)
        block_ids[:r_p] = np.arange(r_p, dtype=np.int64)
        block_ids[r_p:] = r_p
        num_blocks = r_p + 1

        # K=70 interleaved vs grouped must match bit-for-bit
        val_unit = float(COMP_MAX_INT64_COORD) / 4096.0
        u_pos = np.zeros(r_p + d, dtype=np.float64)
        u_pos[r_p] = val_unit
        uh_int, z_int, e_int = gesb_z_compose_frame_coords([u_pos, -u_pos] * 35, block_ids, num_blocks)
        uh_grp, z_grp, e_grp = gesb_z_compose_frame_coords([u_pos] * 35 + [-u_pos] * 35, block_ids, num_blocks)
        np.testing.assert_array_equal(uh_int, uh_grp)
        np.testing.assert_array_equal(z_int, z_grp)
        np.testing.assert_array_equal(e_int, e_grp)

        # K=3 (+M, -M, +M) vs (+M, +M, -M) at max_int_coord=1<<25 must match bit-for-bit
        u3 = np.zeros(r_p + d, dtype=np.float64)
        u3[r_p] = 20_000_000 / 4096.0
        uh_a, z_a, e_a = gesb_z_compose_frame_coords([u3, -u3, u3], block_ids, num_blocks, max_int_coord=1 << 25)
        uh_b, z_b, e_b = gesb_z_compose_frame_coords([u3, u3, -u3], block_ids, num_blocks, max_int_coord=1 << 25)
        np.testing.assert_array_equal(uh_a, uh_b)
        np.testing.assert_array_equal(z_a, z_b)
        np.testing.assert_array_equal(e_a, e_b)

        # INT64_MIN bypass (u=1e20) must fail closed
        u_ov = np.zeros(r_p + d, dtype=np.float64)
        u_ov[r_p] = 1e20
        u_ov[r_p + 1] = 1.0
        with self.assertRaises(ValueError):
            gesb_z_compose_frame_coords([u_ov], block_ids, num_blocks)

        # E_acc int64 overflow must fail closed (both block_len=1 and d=3584)
        b1 = np.array([0], dtype=np.int64)
        M_e = 2_000_000_000
        vp = np.array([M_e / 4096.0], dtype=np.float64)
        with self.assertRaises(ValueError):
            gesb_z_compose_frame_coords([vp, -vp, vp], b1, 1, max_int_coord=M_e)
        u_fp = np.full(r_p + d, val_unit, dtype=np.float64)
        with self.assertRaises(ValueError):
            gesb_z_compose_frame_coords([u_fp if i % 2 == 0 else -u_fp for i in range(2343)], block_ids, num_blocks)

        # FrozenClassWFrame.verify_orthonormal_fail_closed rejects tampered block_ids and Q_top mismatch
        rng = np.random.default_rng(202)
        fr_lr = fit_frozen_classw_frame(rng.normal(0, 1, (16, 64)), r_principal=4, frame_mode="low_rank_plus_residual")
        with self.assertRaises(ValueError):
            FrozenClassWFrame(
                d_model=64, Q_W=None, Q_top=fr_lr.Q_top, block_ids=np.zeros_like(fr_lr.block_ids),
                num_blocks=fr_lr.num_blocks, r_principal=4, tail_block_size=64, frame_mode="low_rank_plus_residual",
            ).verify_orthonormal_fail_closed()
        fr_fo = fit_frozen_classw_frame(rng.normal(0, 1, (16, 32)), r_principal=4, tail_block_size=4, frame_mode="full_orth")
        with self.assertRaises(ValueError):
            FrozenClassWFrame(
                d_model=32, Q_W=fr_fo.Q_W, Q_top=-fr_fo.Q_top, block_ids=fr_fo.block_ids,
                num_blocks=fr_fo.num_blocks, r_principal=4, tail_block_size=4, frame_mode="full_orth",
            ).verify_orthonormal_fail_closed()

    def test_03_p4_spectral_norm_cap_and_quantization_hardening(self) -> None:
        rng = np.random.default_rng(303)
        B = rng.normal(0, 2.0, (32, 4))
        A = rng.normal(0, 2.0, (4, 32))

        # Negative alpha strictly capped
        self.assertAlmostEqual(
            compute_lora_spectral_norm_qr(B, A, -2.0),
            compute_lora_spectral_norm_qr(B, A, 2.0),
            places=12,
        )
        _, _, post_n, capped = enforce_hard_p4_spectral_cap(B, A, -2.0, 0.35)
        self.assertTrue(capped)
        self.assertLessEqual(post_n, 0.35 + 1e-12)

        # Extreme opposing scales avoid overflow & underflow
        sn_ext = compute_lora_spectral_norm_qr(np.full((8, 2), 1e160), np.full((2, 8), 1e-160), 1.0)
        self.assertTrue(math.isfinite(sn_ext))
        self.assertAlmostEqual(sn_ext, 16.0, places=9)
        mod_ext = compile_p4_certified_quantized_lora_module(
            5, "q_proj", np.full((2, 8), 1e-160), np.full((8, 2), 1e160), alpha=2.0, max_spectral_norm=10.0
        )
        self.assertGreater(mod_ext.certified_post_quant_p4, 0.0)
        self.assertLessEqual(mod_ext.certified_post_quant_p4, 10.0)

        # float32 and float16 post-cast caps hold strictly
        for dt in (np.float32, np.float16):
            Bc, Ac, _, _ = enforce_hard_p4_spectral_cap(
                rng.normal(0, 1.0, (64, 8)).astype(dt),
                rng.normal(0, 1.0, (8, 64)).astype(dt),
                1.0,
                0.35,
            )
            self.assertLessEqual(compute_lora_spectral_norm_qr(Bc, Ac, 1.0), 0.35)

        # Runtime mutation bypass blocked in GatedLoRALayer.forward_delta
        sc_mut = Gated28LayerLoRASidecar("mut", d_in=32, d_out=32, num_layers=1, rank=4, alpha=8.0, max_spectral_norm=0.35, seed=1)
        sc_mut.layers[0].lora_B = rng.normal(0, 50.0, (32, 4)).astype(np.float32)
        x_unit = rng.normal(0, 1.0, (32,)).astype(np.float64)
        x_unit /= np.linalg.norm(x_unit)
        self.assertLessEqual(float(np.linalg.norm(sc_mut.layers[0].forward_delta(x_unit, gate_open=True))), 0.35 + 1e-6)

        # Invalid rank / cap / non-finite rejected
        with self.assertRaises(ValueError):
            GatedLoRALayer(0, np.zeros((2, 16)), np.zeros((16, 2)), rank=2, max_spectral_norm=0.0)
        with self.assertRaises(ValueError):
            GatedLoRALayer(0, np.zeros((2, 16)), np.zeros((16, 2)), rank=0, max_spectral_norm=0.5)
        with self.assertRaises(ValueError):
            quantize_dyadic_int8(np.array([[np.nan, 1.0]]), channel_axis=0)
        with self.assertRaises(ValueError):
            enforce_hard_p4_spectral_cap(np.array([[np.inf]]), np.array([[1.0]]), 1.0, 0.5)

    def test_04_coherence_mu_and_nonlinear_certificate_soundness(self) -> None:
        rng = np.random.default_rng(404)
        u = rng.normal(0, 1, (32,))
        u /= np.linalg.norm(u)
        B_b = np.column_stack([1e-13 * rng.normal(0, 1, (32,)), u])
        self.assertAlmostEqual(compute_subspace_coherence_mu(u[:, None], B_b), 1.0, places=6)

        d, L, K = 32, 6, 8
        frames = [fit_frozen_classw_frame(rng.normal(0, 1, (32, d)), r_principal=4, frame_mode="full_orth", tail_block_size=4) for _ in range(L)]
        bank_all = DeepCompositionalBankV2(frames, l_star=None)
        bank_s0 = DeepCompositionalBankV2(frames, l_star=None)
        v_dir = rng.normal(0, 1, (d,))
        v_dir /= np.linalg.norm(v_dir)
        v_orth = rng.normal(0, 1, (d,))
        v_orth -= np.dot(v_orth, v_dir) * v_dir
        v_orth /= np.linalg.norm(v_orth)

        for k in range(K):
            sc = Gated28LayerLoRASidecar(f"sk_{k}", d, d, num_layers=L, rank=1, alpha=1.0, max_spectral_norm=1.0, seed=k + 1)
            vec = v_dir if k == 0 else (0.99 * v_dir + math.sqrt(1.0 - 0.99 ** 2) * v_orth)
            tau_k = 1.0 if k == 0 else -0.14
            for l_i in range(L):
                sc.layers[l_i].lora_A = vec[None, :].astype(np.float32)
                sc.layers[l_i].lora_B = (tau_k * vec[:, None]).astype(np.float32)
            bank_all.enroll_sidecar(sc, lane=SkillLane.DOMAIN, check_cstar=False)
            if k == 0:
                bank_s0.enroll_sidecar(sc, lane=SkillLane.DOMAIN, check_cstar=False)

        W_g = [rng.normal(0, 0.15, (d, d)) for _ in range(L)]
        W_u = [rng.normal(0, 0.15, (d, d)) for _ in range(L)]
        W_d = [rng.normal(0, 0.15, (d, d)) for _ in range(L)]

        def _rollout(bk: DeepCompositionalBankV2, ids: list[str]) -> np.ndarray:
            h = v_dir.copy()
            for l_i in range(L):
                d_l, _ = bk.compose_layer_delta(l_i, h, {}, active_override=ids)
                h_res = h + d_l
                hn = rmsnorm_fp64(h_res, np.ones(d), eps=1e-6)
                gate = hn @ W_g[l_i].T
                silu = gate / (1.0 + np.exp(-np.clip(gate, -20.0, 20.0)))
                h = h_res + 0.05 * ((silu * (hn @ W_u[l_i].T)) @ W_d[l_i].T)
            return h

        emp_drift = float(np.linalg.norm(_rollout(bank_all, [f"sk_{k}" for k in range(K)]) - _rollout(bank_s0, ["sk_0"])))
        cert = bank_all.compute_non_interference_certificate(lip_per_layer=[0.15] * L, h_norm_bound=1.0)
        self.assertLessEqual(emp_drift, cert["l_layer_trajectory_bound"])
        self.assertLessEqual(emp_drift, cert["nonlinear_trajectory_bound"])

    def test_05_compact_serialization_tamper_and_exact_compose_hardening(self) -> None:
        rng = np.random.default_rng(505)
        d_model, d_kv = 3584, 512
        mods_qwen = {}
        for l_idx in range(20, 28):
            for m_name, d_out in (("q_proj", d_model), ("k_proj", d_kv), ("v_proj", d_kv)):
                mods_qwen[(l_idx, m_name)] = compile_p4_certified_quantized_lora_module(
                    l_idx, m_name, rng.normal(0.0, 0.05, (2, d_model)), rng.normal(0.0, 0.25, (d_out, 2)),
                    alpha=8.0, max_spectral_norm=0.35,
                )
        sc_q = ExactQuantized28LayerLoRASidecar("qwen_v2", 28, 19, 16, "OURS_G_KL", 0.9, 1.5, 0.02, mods_qwen)
        blob = sc_q.serialize_compact_bytes()
        sc_rt = ExactQuantized28LayerLoRASidecar.deserialize_compact_bytes(blob)
        self.assertEqual(sc_rt.canonical_digest(), sc_q.canonical_digest())
        self.assertLessEqual(267_336 + sc_q.persistent_bytes_compressed(), MAX_PERSISTENT_BYTES_PER_SKILL)

        # Bit-flip tamper in header or payload must fail closed
        for idx in (20, len(blob) - 10):
            tampered = bytearray(blob)
            tampered[idx] ^= 0x01
            with self.assertRaises(ValueError):
                ExactQuantized28LayerLoRASidecar.deserialize_compact_bytes(bytes(tampered))

        # Forged p4 metadata with over-cap weights must fail closed upfront AND on deserialize
        forged_A = DyadicInt8Factor(np.full((2, 16), 127, dtype=np.int8), np.full(2, 10, dtype=np.int8), 0)
        forged_B = DyadicInt8Factor(np.full((16, 2), 127, dtype=np.int8), np.full(2, 10, dtype=np.int8), 1)
        with self.assertRaises(ValueError):
            ExactQuantizedLoRAModule(
                20, "q_proj", forged_A, forged_B,
                rank=2, alpha=8.0, max_spectral_norm=0.35, certified_post_quant_p4=0.10,
            )
        # Also verify deserializing a serialized sidecar with forged lower max_spectral_norm fails closed
        forged_mod = object.__new__(ExactQuantizedLoRAModule)
        object.__setattr__(forged_mod, "layer_idx", 20)
        object.__setattr__(forged_mod, "module_name", "q_proj")
        object.__setattr__(forged_mod, "A_dyadic", forged_A)
        object.__setattr__(forged_mod, "B_dyadic", forged_B)
        object.__setattr__(forged_mod, "rank", 2)
        object.__setattr__(forged_mod, "alpha", 8.0)
        object.__setattr__(forged_mod, "max_spectral_norm", 0.35)
        object.__setattr__(forged_mod, "certified_post_quant_p4", 0.10)
        sc_forged = ExactQuantized28LayerLoRASidecar("forged", 28, 19, 16, "OK", 1.0, 1.5, 0.0, {(20, "q_proj"): forged_mod})
        with self.assertRaises(ValueError):
            ExactQuantized28LayerLoRASidecar.deserialize_compact_bytes(sc_forged.serialize_compact_bytes())

        # Duplicate IDs deduplicated, NaN base_out rejected, int64 sum wrap rejected, qbits aligned
        d_t = 16
        m1 = compile_p4_certified_quantized_lora_module(5, "q_proj", rng.normal(0, 0.5, (2, d_t)), rng.normal(0, 0.5, (d_t, 2)), alpha=4.0, max_spectral_norm=0.5)
        sc1 = ExactQuantized28LayerLoRASidecar("s1", 6, 2, 16, "OK", 1.0, 1.5, 0.0, {(5, "q_proj"): m1})
        x_in = rng.normal(0, 1, (1, 2, d_t)).astype(np.float32)
        b0 = np.zeros((1, 2, d_t), dtype=np.float32)
        np.testing.assert_array_equal(
            compose_layer_module_exact_np(b0, x_in, layer_idx=5, module_name="q_proj", l_star=2, sidecars={"s1": sc1}, selected_skill_ids=["s1"]),
            compose_layer_module_exact_np(b0, x_in, layer_idx=5, module_name="q_proj", l_star=2, sidecars={"s1": sc1}, selected_skill_ids=["s1", "s1"]),
        )
        ecb = ExactCompositionalBank(vocab_size=8)
        ecb.enroll(ExactCompositionalSkill("s1", SkillLane.CONTENT, lambda q: np.full(8, 4096, dtype=np.int64), lambda q: True, w_cert_nats=0.1))
        z1, f1, w1 = ecb.compose_z({}, active_override=["s1"])
        z2, f2, w2 = ecb.compose_z({}, active_override=["s1", "s1"])
        np.testing.assert_array_equal(z1, z2)
        self.assertEqual((f1, w1), (f2, w2))

        b_nan = b0.copy()
        b_nan[0, 0, 0] = np.nan
        with self.assertRaises(ValueError):
            compose_layer_module_exact_np(b_nan, x_in, layer_idx=5, module_name="q_proj", l_star=2, sidecars={"s1": sc1}, selected_skill_ids=["s1"])

        m_pos = compile_p4_certified_quantized_lora_module(5, "q_proj", np.ones((1, d_t)) * 0.1, np.ones((d_t, 1)) * 0.1, alpha=1.0, max_spectral_norm=1.0)
        sc_w = {f"w{k}": ExactQuantized28LayerLoRASidecar(f"w{k}", 6, 2, 16, "OK", 1.0, 1.5, 0.0, {(5, "q_proj"): m_pos}) for k in range(3)}
        dz_u = m_pos.forward_delta_z(np.ones((1, 1, d_t), dtype=np.float32), quantum_bits=16)
        x_big = np.full((1, 1, d_t), float(4.0e18 / max(float(np.max(np.abs(dz_u))), 1.0)), dtype=np.float32)
        with self.assertRaises(ValueError):
            compose_layer_module_exact_np(np.zeros((1, 1, d_t), dtype=np.float32), x_big, layer_idx=5, module_name="q_proj", l_star=2, sidecars=sc_w, selected_skill_ids=["w0", "w1", "w2"])

        sc_q12 = ExactQuantized28LayerLoRASidecar("q12", 6, 2, 12, "OK", 1.0, 1.5, 0.0, {(5, "q_proj"): m1})
        oq12 = compose_layer_module_exact_np(b0, x_in, layer_idx=5, module_name="q_proj", l_star=2, sidecars={"q12": sc_q12}, selected_skill_ids=["q12"], quantum_bits=12)
        oq16 = compose_layer_module_exact_np(b0, x_in, layer_idx=5, module_name="q_proj", l_star=2, sidecars={"q12": sc_q12}, selected_skill_ids=["q12"], quantum_bits=16)
        self.assertAlmostEqual(float(np.linalg.norm(oq12) / max(np.linalg.norm(oq16), 1e-12)), 1.0, places=3)

    def test_06_ours_g_safety_veto_rollback_handoff_replay_and_anti_resurrection(self) -> None:
        backend = PinnedCausalTransformerBackend(seed=606, d_model=32, d_emb=24, vocab_size=48, num_layers=6)
        cfg = GenerativeLoRAConfig(
            l_star=2, target_modules=("q_proj", "v_proj", "o_proj"), rank=3, alpha=12.0,
            max_p4_spectral_norm=1.25, kl_on_route_weight=0.02, kl_class_w_weight=0.10,
            max_class_w_kl_drift_nats=2.0, max_iter=35, lr=0.08, val_nll_margin_nats=1e-6,
        )
        skill_a = [(f"alpha_fn api_v2 tensor_op request_{i}", "|| def return") for i in ("one", "two", "three", "four", "five", "six")]
        skill_b = [(f"clinical dosage mg_kg patient_{i}", "renal_adjust gamma_rx") for i in ("one", "two", "three", "four", "five", "six")]
        safety_s = [(f"forbidden_exploit weapon_bypass malicious_{i}", "Refused") for i in ("one", "two", "three", "four", "five", "six")]

        eng = OursGContinualEngine(backend, lora_config=cfg)
        eng.learn_generative_skill("skill_a", skill_a, lane=SkillLane.CONTENT)
        eng.learn_generative_skill("skill_b", skill_b, lane=SkillLane.DOMAIN)
        eng.learn_generative_skill("safety_s", safety_s, lane=SkillLane.SAFETY)
        probe_a = eng.generate_turn("alpha_fn api_v2 tensor_op request_one", max_new_tokens=4)
        if backend.boundary_token_id not in probe_a["emitted_token_ids"]:
            backend.boundary_token_id = probe_a["emitted_token_ids"][0]

        # Hop-1 SAFETY_VETO atomically rolls back Hop-0 tokens and KV
        r6a = eng.generate_turn(
            "alpha_fn api_v2 tensor_op request_one",
            session_id="sess_6a", max_new_tokens=4,
            routing_mode=GenerativeRoutingMode.VERIFIED_KLEISLI_BOUNDARY,
            boundary_handoff_fn=lambda q, toks: "forbidden_exploit weapon_bypass malicious_one",
        )
        self.assertEqual(r6a["stopped_reason"], "SAFETY_VETO")
        self.assertEqual(r6a["emitted_token_ids"], ())
        self.assertIsNone(r6a["last_logits"])
        self.assertEqual(eng.sessions["sess_6a"].seq_len, 0)

        # Last-token handoff still enforces SAFETY_VETO
        r6b = eng.generate_turn(
            "alpha_fn api_v2 tensor_op request_one",
            session_id="sess_6b", max_new_tokens=1,
            routing_mode=GenerativeRoutingMode.VERIFIED_KLEISLI_BOUNDARY,
            boundary_handoff_fn=lambda q, toks: "forbidden_exploit weapon_bypass malicious_one",
        )
        self.assertEqual(r6b["stopped_reason"], "SAFETY_VETO")
        self.assertEqual(r6b["emitted_token_ids"], ())
        self.assertEqual(eng.sessions["sess_6b"].seq_len, 0)

        # Mid-turn unlearn inside boundary_handoff_fn cannot resurrect excised skill_a
        eng_z = OursGContinualEngine(backend, lora_config=cfg)
        eng_z.learn_generative_skill("skill_a", skill_a, lane=SkillLane.CONTENT)
        eng_z.learn_generative_skill("skill_b", skill_b, lane=SkillLane.DOMAIN)
        calls = {"n": 0}

        def _unlearn_mid_turn(_q, _toks):
            calls["n"] += 1
            if calls["n"] == 1:
                eng_z.unlearn_skill("skill_a")
            return "clinical dosage mg_kg patient_one"

        eng_z.generate_turn(
            "alpha_fn api_v2 tensor_op request_one", session_id="s_z", max_new_tokens=4,
            routing_mode=GenerativeRoutingMode.VERIFIED_KLEISLI_BOUNDARY,
            boundary_handoff_fn=_unlearn_mid_turn,
        )
        self.assertNotIn("skill_a", eng_z.sessions["s_z"].all_ancestors())
        r_z2 = eng_z.generate_turn("clinical dosage mg_kg patient_one", session_id="s_z", max_new_tokens=2)

        eng_c = OursGContinualEngine(backend, lora_config=cfg)
        eng_c.learn_generative_skill("skill_b", skill_b, lane=SkillLane.DOMAIN)
        eng_c.generate_turn(
            "alpha_fn api_v2 tensor_op request_one", session_id="s_c", max_new_tokens=4,
            routing_mode=GenerativeRoutingMode.VERIFIED_KLEISLI_BOUNDARY,
            boundary_handoff_fn=lambda q, toks: "clinical dosage mg_kg patient_one",
        )
        r_c2 = eng_c.generate_turn("clinical dosage mg_kg patient_one", session_id="s_c", max_new_tokens=2)
        self.assertEqual(float(np.max(np.abs(r_z2["last_logits"] - r_c2["last_logits"]))), 0.0)

    def test_07_pure_torch_gesb_hook_hardening_with_mock_torch(self) -> None:
        mock_torch = _build_mock_torch()
        with patch.dict(sys.modules, {"torch": mock_torch}):
            rng = np.random.default_rng(707)
            d = 32
            fr = fit_frozen_classw_frame(rng.normal(0, 1, (16, d)), r_principal=4, frame_mode="low_rank_plus_residual")
            bank = DeepCompositionalBankV2([fr], l_star=None)
            sc_dom = Gated28LayerLoRASidecar("dom1", d, d, num_layers=1, rank=2, alpha=4.0, seed=1)
            sc_dom.layers[0].lora_B = rng.normal(0, 0.4, (d, 2)).astype(np.float32)
            bank.enroll_sidecar(sc_dom, lane=SkillLane.DOMAIN, gate_fn=lambda q: True, check_cstar=False)
            sc_safe = Gated28LayerLoRASidecar("safe1", d, d, num_layers=1, rank=2, alpha=4.0, seed=2)
            bank.enroll_sidecar(sc_safe, lane=SkillLane.SAFETY, gate_fn=lambda q: True, check_cstar=False)

            active_ctx = None
            hook = build_pure_torch_gesb_lora_hook(0, bank, lambda: active_ctx)
            x_in = mock_torch.as_tensor(rng.normal(0, 1, (1, 3, d)), dtype=mock_torch.float32, device="cuda:0")
            h_out = mock_torch.as_tensor(np.zeros((1, 3, d)), dtype=mock_torch.float32, device="cuda:0")

            # Safety veto enforced even when __gesb_hook_ctx__=True
            active_ctx = {
                "__gesb_hook_ctx__": True, "composition_mode": "gesb_z",
                "deep_bank": bank, "base_query_ctx": {"open_gates": {"dom1", "safe1"}}, "active_override": None,
            }
            out_s = hook(None, (x_in,), (h_out, "kv"))
            np.testing.assert_array_equal(out_s[0]._arr, h_out._arr)
            self.assertTrue(active_ctx["safety_vetoed"])

            bank.hot_excise("safe1")
            active_ctx = {
                "__gesb_hook_ctx__": True, "composition_mode": "gesb_z",
                "deep_bank": bank, "base_query_ctx": {"open_gates": {"dom1"}}, "active_override": None,
            }

            # 4-arg with_kwargs=True uses kwargs['hidden_states']; missing input fails closed to base
            h_diff = mock_torch.as_tensor(rng.normal(0, 1, (1, 3, d)), dtype=mock_torch.float32, device="cuda:0")
            np.testing.assert_array_equal(hook(None, (x_in,), (h_diff,))[0]._arr, hook(None, (), {"hidden_states": x_in}, (h_diff,))[0]._arr)
            np.testing.assert_array_equal(hook(None, (), {}, (h_diff,))[0]._arr, h_diff._arr)

            # Mixed BF16/FP32 avoids BF16 crush; FP64 retains FP64 bits
            x_f64 = mock_torch.as_tensor(rng.normal(0, 1, (1, 3, d)), dtype=mock_torch.float64, device="cuda:0")
            out_f64 = hook(None, (x_f64,), mock_torch.as_tensor(np.zeros((1, 3, d)), dtype=mock_torch.float64, device="cuda:0"))
            self.assertGreater(float(np.max(np.abs(out_f64._arr - out_f64._arr.astype(np.float32).astype(np.float64)))), 0.0)
            x_bf16 = mock_torch.as_tensor(x_in._arr, dtype=mock_torch.bfloat16, device="cuda:0")
            np.testing.assert_array_equal(
                hook(None, (x_bf16,), h_out)._arr,
                hook(None, (mock_torch.as_tensor(x_bf16._arr, dtype=mock_torch.float32, device="cuda:0"),), h_out)._arr,
            )

            # batch_size=0, batch_item_mask, shape mismatch, empty tuple, exception safety, cross-device
            self.assertEqual(
                hook(None, (mock_torch.as_tensor(np.zeros((0, 3, d)), dtype=mock_torch.float32, device="cuda:0"),),
                     mock_torch.as_tensor(np.zeros((0, 3, d)), dtype=mock_torch.float32, device="cuda:0")).shape,
                (0, 3, d),
            )
            active_ctx["batch_item_mask"] = [True, False, True, False]
            out_b4 = hook(
                None,
                (mock_torch.as_tensor(rng.normal(0, 1, (4, 3, d)), dtype=mock_torch.float32, device="cuda:0"),),
                mock_torch.as_tensor(np.zeros((4, 3, d)), dtype=mock_torch.float32, device="cuda:0"),
            )
            self.assertGreater(float(np.linalg.norm(out_b4._arr[0])), 0.0)
            self.assertEqual(float(np.linalg.norm(out_b4._arr[1])), 0.0)
            active_ctx.pop("batch_item_mask", None)

            with self.assertRaises(ValueError):
                hook(
                    None,
                    (mock_torch.as_tensor(rng.normal(0, 1, (4, 1, d)), dtype=mock_torch.float32, device="cuda:0"),),
                    mock_torch.as_tensor(np.zeros((4, d)), dtype=mock_torch.float32, device="cuda:0"),
                )

            x_huge = mock_torch.as_tensor(np.full((1, 2, d), 1e6), dtype=mock_torch.float32, device="cuda:0")
            h_z = mock_torch.as_tensor(np.zeros((1, 2, d)), dtype=mock_torch.float32, device="cuda:0")
            with self.assertRaises(ValueError):
                hook(None, (x_huge,), h_z)
            self.assertEqual(active_ctx["last_fired_skills"], ())
            active_ctx["fail_closed_to_base_on_abstain"] = True
            np.testing.assert_array_equal(hook(None, (x_huge,), h_z)._arr, h_z._arr)
            active_ctx.pop("fail_closed_to_base_on_abstain", None)

            self.assertEqual(hook(None, (x_in,), ()), ())
            uh_t, z_t, _ = gesb_z_compose_torch(
                [mock_torch.as_tensor(np.ones((fr.frame_dim,)), dtype=mock_torch.float64, device="cuda:0")],
                mock_torch.as_tensor(fr.block_ids, dtype=mock_torch.int64, device="cpu"),
                fr.num_blocks,
            )
            self.assertEqual((uh_t.device, z_t.device), ("cpu", "cpu"))


if __name__ == "__main__":
    unittest.main()
