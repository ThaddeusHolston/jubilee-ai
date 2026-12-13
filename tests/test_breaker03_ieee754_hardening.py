"""Permanent Regression Suite for Breaker 03 — MW-E4, Kulisch, BF16 RNE, & Pinned Silicon Hardening.

Locks in every fix discovered by the independent `fractions.Fraction` & IEEE-754 bit-level audit:
  1. `f32_to_bf16_round_np`: preserves ALL 131,070 previously corrupted binary32 `sNaN`/`qNaN`
     bit patterns as quiet BF16 NaNs (never truncating to `±Inf` or wrapping to `±0.0`),
     protecting `pinned_gemm_splitk1_np`, `pinned_rmsnorm_np`, and `pinned_fixed_chunk_attention_np`.
  2. IEEE-754-2019 §6.3 signed-zero compliance across `mw_e4_reduce_5lazy_np`,
     `kulisch_sum_sequence_np`, `tbik_reduce_kulisch_np`, `_tree_sum_last_np`, and Torch paths.
  3. Direct `fp32_to_5lazy_limbs_np` / `_torch` fail-closed `exp == 255` (`Inf`/`NaN`) guards,
     complex/bool rejection, lossy `int64` rejection, and `mw_e4_reduce_5lazy_torch` FP32-cast-before-isfinite.
  4. Shape-mismatch fail-closed guards in `kulisch_add_np`, `kulisch_sum_sequence_np`, and
     `tbik_reduce_kulisch_np` (eliminating silent `(4,) + (1,)` broadcasting).
  5. Out-of-range direct limb carry-overflow (`OverflowError`), `uint64 > INT64_MAX` (`OverflowError`),
     0D shape (`ValueError`), and `L[4] = INT64_MIN` / `K[9] = INT64_MIN` safe `-Inf` handling.
  6. Extreme-scale numerical stability in `pinned_rmsnorm_np` (`1e18..1e20`, `1e-23`) and
     `pinned_fixed_chunk_attention_np` (`dots = ±Inf` without `Inf - Inf = NaN`), plus `K = 0` GEMM.
  7. Independent `fractions.Fraction` exact RNE verification across all limb boundaries, `FLT_MAX`
     overflow threshold, subnormal carry-out, and negative borrow chains.
"""

from __future__ import annotations

import math
import struct
import sys
import unittest
from fractions import Fraction
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
import os as _os
if _os.environ.get("JUBILEE_TEST_INSTALLED") != "1" and str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from jubilee_ai.silicon import (
    _tree_sum_last_np,
    f32_to_bf16_round_np,
    fp32_to_5lazy_limbs_np,
    fp32_to_kulisch_np,
    kulisch_add_np,
    kulisch_sum_sequence_np,
    kulisch_to_fp32_np,
    limbs5_to_fp32_rne_np,
    mw_e4_reduce_5lazy_np,
    pinned_fixed_chunk_attention_np,
    pinned_gemm_splitk1_np,
    pinned_rmsnorm_np,
    tbik_reduce_kulisch_np,
)


def _u32_to_fraction(u: int) -> Fraction:
    sign = (u >> 31) & 1
    exp = (u >> 23) & 0xFF
    frac = u & 0x7FFFFF
    if exp == 255:
        raise ValueError(f"Non-finite: 0x{u:08X}")
    if exp == 0:
        val = Fraction(frac, 1 << 149)
    else:
        mant = (1 << 23) | frac
        shift = exp - 150
        val = Fraction(mant << shift, 1) if shift >= 0 else Fraction(mant, 1 << (-shift))
    return -val if sign else val


def _fraction_to_f32_rne_u32(total: Fraction, *, neg_zero_if_zero: bool = False) -> int:
    if total == 0:
        return 0x80000000 if neg_zero_if_zero else 0x00000000
    neg = total < 0
    sign_bit = 0x80000000 if neg else 0
    a = -total if neg else total
    p, q = a.numerator, a.denominator
    if (p << 126) < q:
        n, rem = divmod(p << 149, q)
        twice = rem << 1
        if twice > q or (twice == q and (n & 1) == 1):
            n += 1
        if n == 0:
            return sign_bit
        if n == (1 << 23):
            return sign_bit | 0x00800000
        return sign_bit | n
    e = p.bit_length() - q.bit_length()
    while (p < (q << e)) if e >= 0 else ((p << (-e)) < q):
        e -= 1
    while (p >= (q << (e + 1))) if (e + 1) >= 0 else ((p << (-(e + 1))) >= q):
        e += 1
    s = 23 - e
    num, den = (p << s, q) if s >= 0 else (p, q << (-s))
    n, rem = divmod(num, den)
    twice = rem << 1
    if twice > den or (twice == den and (n & 1) == 1):
        n += 1
    if n == (1 << 24):
        n >>= 1
        e += 1
    if e > 127:
        return sign_bit | 0x7F800000
    return sign_bit | ((e + 127) << 23) | (n & 0x7FFFFF)


def _pow2_u32(e: int, sign: int = 0) -> int:
    if e < -126:
        return (sign << 31) | (1 << (e + 149))
    return (sign << 31) | ((e + 127) << 23)


class TestBreaker03IEEE754Hardening(unittest.TestCase):
    def test_01_f32_to_bf16_preserves_all_131070_previously_corrupted_nans(self) -> None:
        # Exhaustively verify every bit pattern in all 4 formerly corrupted NaN ranges remains NaN!
        for lo, hi in (
            (0x7F800001, 0x7F807FFF),  # formerly +sNaN -> +Inf
            (0xFF800001, 0xFF807FFF),  # formerly -sNaN -> -Inf
            (0x7FFF8000, 0x7FFFFFFF),  # formerly +qNaN -> -0.0
            (0xFFFF8000, 0xFFFFFFFF),  # formerly -qNaN -> +0.0
        ):
            vec = np.arange(lo, hi + 1, dtype=np.uint32).view(np.float32)
            out = f32_to_bf16_round_np(vec)
            self.assertTrue(bool(np.all(np.isnan(out))), f"NaN corrupted in range [0x{lo:08X}, 0x{hi:08X}]")
            # Every output NaN must also be quiet (bit 22 set) and lower 16 bits zeroed
            ou = out.view(np.uint32)
            self.assertTrue(bool(np.all((ou & np.uint32(0x0040FFFF)) == np.uint32(0x00400000))))

        # Verify finite RNE ties, ±Inf, and ±0.0 remain exact
        checks = [
            (0x00000000, 0x00000000),
            (0x80000000, 0x80000000),
            (0x7F800000, 0x7F800000),
            (0xFF800000, 0xFF800000),
            (0x3F808000, 0x3F800000),  # exact tie, LSB=0 -> round to even
            (0x3F818000, 0x3F820000),  # exact tie, LSB=1 -> round up
            (0x7F7F8000, 0x7F800000),  # finite overflow to +Inf
        ]
        for inp, exp in checks:
            got = int(f32_to_bf16_round_np(np.array([inp], dtype=np.uint32).view(np.float32)).view(np.uint32)[0])
            self.assertEqual(got, exp, f"BF16 mismatch for 0x{inp:08X}: got 0x{got:08X}, exp 0x{exp:08X}")

        # Downstream pinned kernels MUST preserve adversarial NaNs!
        w1 = np.ones((1, 2), dtype=np.float32)
        for bad_u in (0x7FFFFFFF, 0xFFFFFFFF, 0x7F800001):
            x_nan = np.array([[bad_u, 0x3F800000]], dtype=np.uint32).view(np.float32)
            self.assertTrue(math.isnan(float(pinned_gemm_splitk1_np(x_nan, w1, out_bf16=False)[0, 0])))
            self.assertTrue(math.isnan(float(pinned_rmsnorm_np(x_nan, np.ones(2, np.float32), out_bf16=True)[0, 0])))
            v_nan = np.full((1, 1, 1, 4), bad_u, dtype=np.uint32).view(np.float32)
            attn_out = pinned_fixed_chunk_attention_np(
                np.ones((1, 1, 1, 4), np.float32),
                np.ones((1, 1, 1, 4), np.float32),
                v_nan,
                np.array([[0]], dtype=np.int64),
                out_bf16=True,
            )
            self.assertTrue(math.isnan(float(attn_out[0, 0, 0, 0])))

    def test_02_ieee754_signed_zero_compliance_all_reducers(self) -> None:
        PZ, NZ = 0x00000000, 0x80000000
        P1, N1 = 0x3F800000, 0xBF800000
        cases = [
            ([NZ], NZ),
            ([PZ], PZ),
            ([NZ, NZ], NZ),
            ([NZ, PZ], PZ),
            ([PZ, NZ], PZ),
            ([P1, N1], PZ),
            ([NZ, P1, N1], PZ),
            ([NZ] * 8, NZ),
            ([NZ] * 7 + [PZ], PZ),
            ([NZ] * 127, NZ),
        ]
        for u_list, exp_u in cases:
            lvs = [np.array([u], dtype=np.uint32).view(np.float32) for u in u_list]
            self.assertEqual(int(mw_e4_reduce_5lazy_np(lvs).view(np.uint32)[0]), exp_u)
            self.assertEqual(int(kulisch_sum_sequence_np(lvs).view(np.uint32)[0]), exp_u)
            if len(u_list) == 8:
                for tp in (1, 2, 4, 8):
                    self.assertEqual(int(tbik_reduce_kulisch_np(lvs, tp).view(np.uint32)[0]), exp_u)

        # _tree_sum_last_np must preserve -0.0 even when d is not a power of 2!
        self.assertEqual(int(_tree_sum_last_np(np.array([-0.0, -0.0], np.float32)).view(np.uint32)), NZ)
        self.assertEqual(int(_tree_sum_last_np(np.array([-0.0, -0.0, -0.0], np.float32)).view(np.uint32)), NZ)
        self.assertEqual(int(_tree_sum_last_np(np.array([-0.0, +0.0, -0.0], np.float32)).view(np.uint32)), PZ)

    def test_03_direct_encoders_reject_nonfinite_complex_bool_and_lossy_int(self) -> None:
        for u in (0x7F800000, 0xFF800000, 0x7FC00000, 0x7F800001, 0x7FFFFFFF):
            arr = np.array([u], dtype=np.uint32).view(np.float32)
            with self.assertRaises(ValueError):
                fp32_to_5lazy_limbs_np(arr)
            with self.assertRaises(ValueError):
                fp32_to_kulisch_np(arr)

        # Complex and bool rejected
        with self.assertRaises(TypeError):
            mw_e4_reduce_5lazy_np([np.array([1.0 + 2.0j], dtype=np.complex64)])
        with self.assertRaises(TypeError):
            kulisch_sum_sequence_np([np.array([1.0 + 2.0j], dtype=np.complex64)])
        with self.assertRaises(TypeError):
            fp32_to_5lazy_limbs_np(np.array([True], dtype=np.bool_))

        # Lossy int64 rejected; lossless exact int64 accepted
        with self.assertRaises(ValueError):
            mw_e4_reduce_5lazy_np([np.array([(1 << 50) + 1], dtype=np.int64)])
        with self.assertRaises(ValueError):
            kulisch_sum_sequence_np([np.array([(1 << 50) + 1], dtype=np.int64)])
        exact_int = mw_e4_reduce_5lazy_np([np.array([0, 1, 1 << 24], dtype=np.int64)])
        np.testing.assert_array_equal(exact_int, np.array([0.0, 1.0, float(1 << 24)], dtype=np.float32))

    def test_04_kulisch_and_tbik_reject_mismatched_broadcastable_shapes(self) -> None:
        a4 = np.ones((4,), dtype=np.float32)
        a1 = np.ones((1,), dtype=np.float32)
        a14 = np.ones((1, 4), dtype=np.float32)
        with self.assertRaises(ValueError):
            kulisch_sum_sequence_np([a4, a1])
        with self.assertRaises(ValueError):
            kulisch_sum_sequence_np([a4, a14])
        with self.assertRaises(ValueError):
            tbik_reduce_kulisch_np([a4] * 7 + [a1], tp=4)
        with self.assertRaises(ValueError):
            kulisch_add_np(fp32_to_kulisch_np(a4), fp32_to_kulisch_np(a1))

    def test_05_out_of_range_limbs_fail_closed_and_int64_min_safe(self) -> None:
        INT64_MIN = np.int64(-(1 << 63))
        INT64_MAX = np.int64((1 << 63) - 1)

        # Carry overflow MUST raise OverflowError (never flip +Inf <-> -Inf!)
        with self.assertRaises(OverflowError):
            limbs5_to_fp32_rne_np(np.array([[0], [0], [0], [1 << 62], [INT64_MAX]], dtype=np.int64))
        with self.assertRaises(OverflowError):
            limbs5_to_fp32_rne_np(np.array([[-1], [-1], [-1], [-1], [INT64_MIN]], dtype=np.int64))
        with self.assertRaises(OverflowError):
            kulisch_to_fp32_np(np.array([[0] * 8 + [1 << 32, INT64_MAX]], dtype=np.int64))

        # Unsigned uint64 > INT64_MAX MUST raise OverflowError
        with self.assertRaises(OverflowError):
            limbs5_to_fp32_rne_np(np.array([[0], [0], [0], [0], [1 << 63]], dtype=np.uint64))

        # 0D scalar raises ValueError (not IndexError)
        with self.assertRaises(ValueError):
            limbs5_to_fp32_rne_np(np.int64(5))

        # Exact INT64_MIN in top limb (no carry overflow) returns -Inf cleanly without UB
        out_m = limbs5_to_fp32_rne_np(np.array([[0], [0], [0], [0], [INT64_MIN]], dtype=np.int64))
        self.assertEqual(int(out_m.view(np.uint32)[0]), 0xFF800000)
        out_k = kulisch_to_fp32_np(np.array([[0] * 9 + [INT64_MIN]], dtype=np.int64))
        self.assertEqual(int(out_k.view(np.uint32)[0]), 0xFF800000)

    def test_06_pinned_ops_extreme_scales_and_zero_dim(self) -> None:
        # RMSNorm extreme scales: must NOT collapse across entire binary32 range (2^-149 .. FLT_MAX)!
        for scale, D, eps in [
            (1e18, 512, 1e-6),
            (1e19, 8, 1e-6),
            (1e20, 4, 1e-6),
            (float(np.finfo(np.float32).max), 16, 1e-6),
            (1e-23, 64, 0.0),
            (float(np.uint32(1).view(np.float32)), 16, 0.0),
        ]:
            x = np.full((1, D), scale, dtype=np.float32)
            w = np.ones((D,), dtype=np.float32)
            y = pinned_rmsnorm_np(x, w, eps=eps, out_bf16=False)
            self.assertAlmostEqual(float(y[0, 0]), 1.0, places=5, msg=f"RMSNorm failed at scale={scale}, D={D}")

        # Attention extreme scales: dots=±Inf MUST NOT yield Inf - Inf = NaN!
        for D, qv, kv in [(512, 1e18, 1e18), (512, 1e18, -1e18), (16, 1e20, 1e20), (16, 1e20, -1e20)]:
            q = np.full((1, 1, 1, D), qv, dtype=np.float32)
            k = np.full((1, 1, 4, D), kv, dtype=np.float32)
            v = np.full((1, 1, 4, D), 1.5, dtype=np.float32)
            y = pinned_fixed_chunk_attention_np(q, k, v, np.array([[0]], dtype=np.int64), out_bf16=False)
            self.assertEqual(int(y.view(np.uint32)[0, 0, 0, 0]), 0x3FC00000)

        # 2-block attention with block 0 finite and block 1 +Inf
        q2 = np.full((1, 1, 1, 16), 1e20, dtype=np.float32)
        k2 = np.zeros((1, 1, 70, 16), dtype=np.float32)
        k2[:, :, 64:70, :] = 1e20
        v2 = np.full((1, 1, 70, 16), 2.0, dtype=np.float32)
        y2 = pinned_fixed_chunk_attention_np(q2, k2, v2, np.array([[65]], dtype=np.int64), out_bf16=False)
        self.assertEqual(float(y2[0, 0, 0, 0]), 2.0)

        # Non-divisible GQA fails closed cleanly
        with self.assertRaises(ValueError):
            pinned_fixed_chunk_attention_np(
                np.ones((1, 5, 1, 4), np.float32),
                np.ones((1, 2, 4, 4), np.float32),
                np.ones((1, 2, 4, 4), np.float32),
                np.array([[0]], dtype=np.int64),
            )

        # GEMM with K=0 returns exact zero matrix of shape (*orig, N)
        y0 = pinned_gemm_splitk1_np(np.empty((2, 0), np.float32), np.empty((3, 0), np.float32))
        self.assertEqual(y0.shape, (2, 3))
        np.testing.assert_array_equal(y0, np.zeros((2, 3), dtype=np.float32))

    def test_07_independent_fraction_rne_boundary_oracle(self) -> None:
        # Exhaustive limb-boundary halfway ties + M[0]-only sticky + FLT_MAX threshold + subnormal carry-out
        cases: list[list[int]] = []
        for sign in (0, 1):
            opp = 1 - sign
            for exp in range(1, 255):
                e = exp - 127
                g_exp = e - 24
                if g_exp < -149:
                    continue
                g_u = _pow2_u32(g_exp, sign)
                s_up = _pow2_u32(-149, sign)
                s_dn = _pow2_u32(-149, opp)
                for frac in (0x000000, 0x000001, 0x7FFFFF):
                    base = (sign << 31) | (exp << 23) | frac
                    cases.append([base, g_u, 0])
                    cases.append([base, g_u, s_up])
                    cases.append([base, g_u, s_dn])
            # Subnormal <-> normal boundary
            cases.append([(sign << 31) | 0x007FFFFF, (sign << 31) | 0x00000001, 0])
            cases.append([(sign << 31) | 0x00800000, (opp << 31) | 0x00000001, 0])

        mat = np.array(cases, dtype=np.uint32)
        lvs = [mat[:, j].view(np.float32) for j in range(3)]
        got_mw = mw_e4_reduce_5lazy_np(lvs).view(np.uint32)
        got_ku = kulisch_sum_sequence_np(lvs).view(np.uint32)
        for idx, row in enumerate(cases):
            exact = sum((_u32_to_fraction(u) for u in row), Fraction(0))
            oracle = _fraction_to_f32_rne_u32(exact, neg_zero_if_zero=all(u == 0x80000000 for u in row))
            self.assertEqual(int(got_mw[idx]), oracle, f"MW-E4 Fraction mismatch at case {idx}")
            self.assertEqual(int(got_ku[idx]), oracle, f"Kulisch Fraction mismatch at case {idx}")


if __name__ == "__main__":
    unittest.main()
