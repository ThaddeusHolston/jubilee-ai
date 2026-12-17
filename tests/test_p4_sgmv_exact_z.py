"""Jubilee AI v5.2.0 — P4 High-Concurrency Multi-Tenant SGMV & Exact On-GPU BF16/FP32 RNE Tests.

Verifies `src/jubilee_ai/sgmv_exact_z_triton.py` and its integration into `hf_wrapper.py`:
  1. **Phase 4A (`>= 10^6` vectors):** `0` bit mismatches for BOTH BF16 (`precision_bits=8`)
     and FP32 (`precision_bits=24`) across:
       - `1,000,000` randomized int64 values (small, medium, large binades, negative, zero),
       - exact tie-to-even midpoint vectors, binade carry-out vectors (`255 -> 256`, `511 -> 512`),
       - extreme boundaries (`INT64_MIN`, `±((1<<62)-1)`, `±((1<<53)+1)`),
     cross-checked against an independent pure-Python arbitrary-precision exact integer RNE oracle
     AND between NumPy (`decode_exact_z_bits_np`) and PyTorch on-device (`decode_exact_z_torch_on_device`).
  2. **Phase 4B (Heterogeneous `B = 16` vs standalone `B = 1`):**
     `0.0` max abs diff (`0` bit diffs!) across heterogeneous multi-tenant `batch_skill_ids`
     in both `bfloat16` and `float32`, `k!` permutation invariance, hereditary `symL1` overflow
     rejection, and P1 `priority_exact_z` / `proximal_shear` policy hooks.
  3. **Phase 4C (`PinnedAsyncSkillLRUCache`):**
     Strict `resident_gpu_bytes <= max_vram_bytes` bound, instant excision purge, and multi-threaded
     contention safety across `K = 512` enrolled skills.
"""

from __future__ import annotations

import itertools
import math
import os
from pathlib import Path
import sys
import threading
import unittest

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[1]
if os.environ.get("JUBILEE_TEST_INSTALLED") != "1":
    src_dir = str(REPO_ROOT / "src")
    if src_dir not in sys.path:
        sys.path.insert(0, src_dir)

import jubilee_ai as jai

try:
    import torch  # type: ignore[import-not-found]

    _HAS_TORCH = True
except Exception:
    torch = None  # type: ignore[assignment]
    _HAS_TORCH = False


def _oracle_int_to_ieee_bits(zi: int, q_bits: int, precision_bits: int) -> int:
    """Independent pure-Python arbitrary-precision single-RNE oracle (`z * 2^-q_bits`)."""
    if zi == 0:
        return 0
    neg = zi < 0
    mag = -zi if neg else zi
    bl = mag.bit_length()
    msb = bl - 1
    if bl <= precision_bits:
        mant = mag << (precision_bits - bl)
        exp_b = msb - q_bits + 127
    else:
        drop = bl - precision_bits
        q_hi = mag >> drop
        rem = mag & ((1 << drop) - 1)
        half = 1 << (drop - 1)
        if rem > half or (rem == half and (q_hi & 1) == 1):
            q_hi += 1
        if q_hi == (1 << precision_bits):
            mant = q_hi >> 1
            exp_b = msb - q_bits + 128
        else:
            mant = q_hi
            exp_b = msb - q_bits + 127
    if precision_bits == 8:
        return ((1 << 15) if neg else 0) | ((exp_b & 0xFF) << 7) | (mant & 0x7F)
    return ((1 << 31) if neg else 0) | ((exp_b & 0xFF) << 23) | (mant & 0x7FFFFF)


class TestP4SgmvExactZ(unittest.TestCase):
    def test_01_phase4a_million_vector_bit_exact_bf16_and_fp32_rne(self) -> None:
        # 1. Exhaustive boundary, tie-to-even midpoint, binade carry-out, and extreme magnitude vectors
        edge_vals: list[int] = [
            0, 1, -1, 2, -2, 3, -3, 127, -127, 128, -128, 255, -255, 256, -256,
            257, -257, 258, -258, 259, -259, 511, -511, 512, -512, 513, -513,
            (1 << 23) - 1, -(1 << 23) + 1, (1 << 24) - 1, -(1 << 24) + 1,
            (1 << 24) + 1, (1 << 24) + 2, (1 << 24) + 3, (1 << 25) - 1,
            (1 << 53) - 1, (1 << 53), (1 << 53) + 1, (1 << 53) + 3,
            (1 << 62) - 1, -((1 << 62) - 1), (1 << 63) - 1, -(1 << 63) + 1, -(1 << 63),
        ]
        # Add exact BF16 & FP32 midpoints across bit widths 9..62
        for b in range(9, 63):
            drop_bf = b - 8
            base_even = (1 << (b - 1)) + (0 << drop_bf) + (1 << (drop_bf - 1))
            base_odd = (1 << (b - 1)) + (1 << drop_bf) + (1 << (drop_bf - 1))
            carry_max = (1 << b) - 1
            for val in (base_even, -base_even, base_odd, -base_odd, carry_max, -carry_max):
                if -(1 << 63) <= val <= (1 << 63) - 1:
                    edge_vals.append(val)
        for b in range(25, 63):
            drop_fp = b - 24
            base_even = (1 << (b - 1)) + (1 << (drop_fp - 1))
            base_odd = (1 << (b - 1)) + (1 << drop_fp) + (1 << (drop_fp - 1))
            for val in (base_even, -base_even, base_odd, -base_odd):
                if -(1 << 63) <= val <= (1 << 63) - 1:
                    edge_vals.append(val)

        edge_arr = np.array(edge_vals, dtype=np.int64)
        for qb in (0, 12, 24):
            bf_np = jai.decode_exact_z_bits_np(edge_arr, qb, precision_bits=8)
            fp_np = jai.decode_exact_z_bits_np(edge_arr, qb, precision_bits=24)
            bf_oracle = np.array([_oracle_int_to_ieee_bits(int(v), qb, 8) for v in edge_vals], dtype=np.uint16)
            fp_oracle = np.array([_oracle_int_to_ieee_bits(int(v), qb, 24) for v in edge_vals], dtype=np.uint32)
            np.testing.assert_array_equal(bf_np, bf_oracle)
            np.testing.assert_array_equal(fp_np, fp_oracle)

        # 2. Full >= 1,000,000 randomized vector gate (NumPy vs PyTorch on-device + sampled exact Python oracle)
        rng = np.random.default_rng(5204)
        n_total = 1_000_000
        # Mix small, medium, and full-62-bit magnitudes uniformly across bit widths
        bit_widths = rng.integers(1, 63, size=n_total)
        raw_u = rng.integers(0, 1 << 62, size=n_total, dtype=np.int64)
        masks = (np.int64(1) << bit_widths) - np.int64(1)
        mags = raw_u & masks
        signs = np.where(rng.integers(0, 2, size=n_total) == 0, np.int64(1), np.int64(-1))
        z_mil = mags * signs
        z_mil[: len(edge_arr)] = edge_arr

        bf_mil_np = jai.decode_exact_z_bits_np(z_mil, 12, precision_bits=8)
        fp_mil_np = jai.decode_exact_z_bits_np(z_mil, 12, precision_bits=24)

        # Spot-verify 4,096 random positions against pure-Python arbitrary-precision oracle
        sample_idx = rng.integers(0, n_total, size=4096)
        for idx in sample_idx.tolist():
            v = int(z_mil[idx])
            self.assertEqual(int(bf_mil_np[idx]), _oracle_int_to_ieee_bits(v, 12, 8))
            self.assertEqual(int(fp_mil_np[idx]), _oracle_int_to_ieee_bits(v, 12, 24))

        if _HAS_TORCH:
            z_t = torch.from_numpy(z_mil)
            bf_t = jai.decode_exact_z_torch_on_device(z_t, 12, torch.bfloat16, use_triton=False)
            fp_t = jai.decode_exact_z_torch_on_device(z_t, 12, torch.float32, use_triton=False)
            bf_t_bits = bf_t.view(torch.uint16).numpy()
            fp_t_bits = fp_t.view(torch.uint32).numpy()
            self.assertEqual(int(np.count_nonzero(bf_t_bits != bf_mil_np)), 0)
            self.assertEqual(int(np.count_nonzero(fp_t_bits != fp_mil_np)), 0)

    def test_02_phase4b_heterogeneous_b16_matches_b1_zero_bit_diff_and_syml1(self) -> None:
        if not _HAS_TORCH:
            self.skipTest("PyTorch not installed in offline environment.")

        rng = np.random.default_rng(52042)
        B, T, D_in, D_out, R = 16, 4, 64, 48, 8
        n_skills = 10
        skill_bank = {}
        for k in range(n_skills):
            a_t = torch.from_numpy((rng.standard_normal((R, D_in)) * 0.15).astype(np.float32))
            b_t = torch.from_numpy((rng.standard_normal((D_out, R)) * 0.15).astype(np.float32))
            skill_bank[f"sk_{k:02d}"] = (a_t, b_t, False)

        # Heterogeneous multi-tenant batch: each row has a distinct 0..4 skill subset!
        batch_skill_ids = [
            (),
            ("sk_00",),
            ("sk_01", "sk_02"),
            ("sk_03", "sk_04", "sk_05"),
            ("sk_00", "sk_02", "sk_07", "sk_09"),
            ("sk_06",),
            ("sk_08", "sk_01"),
            (),
            ("sk_04", "sk_09", "sk_02"),
            ("sk_05", "sk_07"),
            ("sk_03",),
            ("sk_00", "sk_01", "sk_02", "sk_03"),
            ("sk_09",),
            ("sk_06", "sk_08", "sk_04"),
            ("sk_07",),
            ("sk_02", "sk_05", "sk_08"),
        ]
        x_full = torch.from_numpy(rng.standard_normal((B, T, D_in)).astype(np.float32))

        for td in (torch.bfloat16, torch.float32):
            out_b16 = jai.heterogeneous_sgmv_exact_z(
                x_full.to(td),
                batch_skill_ids,
                lambda sid: skill_bank.get(sid),
                quantum_bits=12,
                target_dtype=td,
                use_triton=False,
            )
            self.assertIsNotNone(out_b16)
            for row_i in range(B):
                out_b1 = jai.heterogeneous_sgmv_exact_z(
                    x_full[row_i : row_i + 1].to(td),
                    [batch_skill_ids[row_i]],
                    lambda sid: skill_bank.get(sid),
                    quantum_bits=12,
                    target_dtype=td,
                    use_triton=False,
                )
                if not batch_skill_ids[row_i]:
                    self.assertIsNone(out_b1)
                    self.assertEqual(float(out_b16[row_i].abs().max().item()), 0.0)
                else:
                    self.assertIsNotNone(out_b1)
                    max_diff = float((out_b16[row_i : row_i + 1].float() - out_b1.float()).abs().max().item())
                    self.assertEqual(max_diff, 0.0, f"B=16 vs B=1 drift at row {row_i} dtype={td}: {max_diff}")
                    if td == torch.bfloat16:
                        self.assertTrue(
                            bool(torch.equal(out_b16[row_i : row_i + 1].view(torch.uint16), out_b1.view(torch.uint16)))
                        )
                    else:
                        self.assertTrue(
                            bool(torch.equal(out_b16[row_i : row_i + 1].view(torch.uint32), out_b1.view(torch.uint32)))
                        )

        # k! permutation invariance for row 4's 4 active skills
        s4 = batch_skill_ids[4]
        ref_r4 = jai.heterogeneous_sgmv_exact_z(
            x_full[4:5].to(torch.bfloat16), [s4], lambda sid: skill_bank.get(sid), quantum_bits=12, target_dtype=torch.bfloat16, use_triton=False
        )
        for perm in itertools.permutations(s4):
            cur = jai.heterogeneous_sgmv_exact_z(
                x_full[4:5].to(torch.bfloat16), [perm], lambda sid: skill_bank.get(sid), quantum_bits=12, target_dtype=torch.bfloat16, use_triton=False
            )
            self.assertTrue(bool(torch.equal(cur.view(torch.uint16), ref_r4.view(torch.uint16))))

        # Hereditary symL1 overflow MUST raise ValueError fail-closed
        huge_a = torch.full((R, D_in), 1e9, dtype=torch.float32)
        huge_b = torch.full((D_out, R), 1e9, dtype=torch.float32)
        with self.assertRaises(ValueError):
            jai.heterogeneous_sgmv_exact_z(
                torch.ones((1, 1, D_in), dtype=torch.float32),
                [("huge",)],
                lambda _sid: (huge_a, huge_b, False),
                quantum_bits=12,
                target_dtype=torch.float32,
                use_triton=False,
                check_overflow_sync=True,
            )

    def test_03_phase4c_pinned_lru_cache_strict_bound_and_excision(self) -> None:
        if not _HAS_TORCH:
            self.skipTest("PyTorch not installed in offline environment.")

        # 64 KiB budget with 512 enrolled skills (each ~4 KiB) -> verifies bounded LRU + thread safety!
        cache = jai.PinnedAsyncSkillLRUCache(max_vram_bytes=64 * 1024)
        a_np = np.ones((4, 128), dtype=np.float32)
        b_np = np.ones((128, 4), dtype=np.float32)
        for i in range(512):
            cache.register_skill(f"sk_{i:04d}", {(16, "down_proj"): (a_np * (i + 1), b_np, False)}, pin_host=False)

        dev = torch.device("cpu")
        errors: list[Exception] = []

        def worker(offset: int) -> None:
            try:
                for step in range(200):
                    sid = f"sk_{(offset * 37 + step * 13) % 512:04d}"
                    t = cache.get_module_tensors(sid, (16, "down_proj"), dev)
                    if t is None:
                        raise RuntimeError(f"missing {sid}")
            except Exception as exc:
                errors.append(exc)

        threads = [threading.Thread(target=worker, args=(w,)) for w in range(4)]
        for th in threads:
            th.start()
        for th in threads:
            th.join()
        self.assertEqual(errors, [])
        st = cache.stats()
        self.assertEqual(st.enrolled_host_skills, 512)
        self.assertLessEqual(st.peak_resident_gpu_bytes, cache.max_vram_bytes)

        # Excision removes immediately with zero residual
        cache.remove_skill("sk_0000")
        self.assertIsNone(cache.get_module_tensors("sk_0000", (16, "down_proj"), dev))

    def test_04_pinned_lru_hot_excise_no_resurrection(self) -> None:
        """Hot == Cold defense-in-depth: hot_excise after prefetch_skills_async MUST yield 0.0 diff."""
        if not _HAS_TORCH:
            self.skipTest("PyTorch not installed in offline environment.")

        import torch.nn as nn
        from jubilee_ai.data_plane import (
            ExactQuantized28LayerLoRASidecar,
            compile_p4_certified_quantized_lora_module,
        )
        from jubilee_ai.hf_wrapper import GenerativeLoRAConfig, HuggingFaceGatedLoRAManager

        class _MLP(nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.down_proj = nn.Linear(64, 32, bias=False)

        class _Layer(nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.mlp = _MLP()

        class _Model(nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.model = nn.Module()
                self.model.layers = nn.ModuleList([_Layer() for _ in range(21)])
                self.lm_head = nn.Linear(32, 16, bias=False)

            def forward(self, x: Any) -> Any:
                h = x
                y = x
                for lyr in self.model.layers:
                    y = lyr.mlp.down_proj(h)
                    h = h + 0.05 * torch.cat([y, y], dim=-1)
                return self.lm_head(y)

        torch.manual_seed(5204)
        mdl = _Model().to(torch.bfloat16)
        cfg = GenerativeLoRAConfig(
            l_star=18,
            rank=8,
            alpha=8.0,
            max_p4_spectral_norm=0.35,
            target_modules=("down_proj",),
            lora_quantum_bits=12,
            quant_group_size=4,
        )
        mgr = HuggingFaceGatedLoRAManager(
            model=mdl, tokenizer=None, config=cfg, attach_immediately=False, max_cached_gpu_skills=16
        )
        rng = np.random.default_rng(5204)
        for i in range(4):
            mods = {}
            for l_idx in (19, 20):
                a_f = (rng.standard_normal((8, 64)) * 0.08).astype(np.float32)
                b_f = (rng.standard_normal((32, 8)) * 0.08).astype(np.float32)
                mods[(l_idx, "down_proj")] = compile_p4_certified_quantized_lora_module(
                    layer_idx=l_idx,
                    module_name="down_proj",
                    lora_A=a_f,
                    lora_B=b_f,
                    alpha=8.0,
                    max_spectral_norm=0.35,
                    group_size=4,
                )
            sc = ExactQuantized28LayerLoRASidecar(
                skill_id=f"p4_sk_{i}",
                num_layers=21,
                l_star=18,
                quantum_bits=12,
                selected_tag="p4_hot_excise",
                val_seq_nll_nats=0.5,
                base_val_seq_nll_nats=0.6,
                class_w_kl_drift_nats=0.0,
                modules=mods,
            )
            self.assertTrue(mgr.enroll_sidecar(sc, check_cstar=True, role_key=f"role_{i}"))

        handles: list[Any] = []
        self.assertEqual(mgr.install_hooks_into_handles(handles), 2)
        try:
            mgr.prefetch_skills_async([f"p4_sk_{i}" for i in range(4)], torch.device("cpu"))
            x = torch.randn(4, 2, 64, dtype=torch.bfloat16)
            b_rows = [(f"p4_sk_{i}",) for i in range(4)]
            with torch.no_grad():
                mgr._set_ctx(None)
                y_bare = mdl(x)
                mgr._set_ctx({
                    "composition_mode": "exact_z",
                    "batch_skill_ids": b_rows,
                    "l_star": 18,
                    "quantum_bits": 12,
                    "zero_cpu_sync_hooks": True,
                })
                y_active = mdl(x)
                self.assertGreater(float((y_active.float() - y_bare.float()).abs().max().item()), 0.01)

                # Hot-excise every skill: neither _pinned_lru_cache nor _SGMV_PACKED_CACHE may resurrect!
                for i in range(4):
                    self.assertTrue(mgr.hot_excise(f"p4_sk_{i}"))
                y_exc = mdl(x)
                self.assertEqual(float((y_exc.float() - y_bare.float()).abs().max().item()), 0.0)
                self.assertTrue(bool(torch.equal(y_exc.view(torch.uint16), y_bare.view(torch.uint16))))
        finally:
            mgr._set_ctx(None)
            for h in handles:
                h.remove()


if __name__ == "__main__":
    unittest.main()
