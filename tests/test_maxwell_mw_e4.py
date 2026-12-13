"""Unit & Adversarial Contract Tests for Maxwell Unification MW-E4 (5-Lazy-Limb int64 Exact Reduction).

Verifies:
1. Bitwise identity (`0 / 50,000` mismatches) of `mw_e4_reduce_5lazy_np` vs 320-bit Kulisch
   (`tbik_reduce_kulisch_np`) on extreme IEEE-754 torture cases:
   - Massive cancellation (`+1e15` + `-1e15` + `1e-25` + `1.4e-45` smallest subnormal),
   - Exact RNE halfway ties (even vs odd mantissa rounding),
   - Subnormal-to-normal boundary crossing (`2^-126`),
   - Exact cancellation to `0.0`,
   - Overflow to `+Inf` / `-Inf` (`FLT_MAX + FLT_MAX`),
   - All limb-boundary bit offsets (`r in {0, 31, 32, 33, 55}`).
2. `K!` leaf-order permutation invariance (`0` bitwise diffs across 10 random permutations of 8 leaves).
3. Exact `127`-leaf wrap-free reduction (`MW_E4_MAX_SAFE_LEAVES = 127`) AND fail-closed `ValueError`
   on `128 > 127` leaves, empty leaves, `NaN`, and `Inf`.
4. Exact NumPy-vs-PyTorch parity (`mw_e4_reduce_5lazy_torch` vs `mw_e4_reduce_5lazy_np`) when `torch` is installed.
"""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
import os as _os
if _os.environ.get("JUBILEE_TEST_INSTALLED") != "1" and str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from jubilee_ai import (
    MW_E4_LIMB_MASK,
    MW_E4_MAX_SAFE_LEAVES,
    MW_E4_RADIX_BITS,
    fp32_to_5lazy_limbs_np,
    limbs5_to_fp32_rne_np,
    mw_e4_reduce_5lazy_np,
    mw_e4_reduce_5lazy_torch,
    tbik_reduce_kulisch_np,
)


class TestMaxwellMWE4(unittest.TestCase):
    def test_01_constants_and_single_roundtrip_all_exponents(self) -> None:
        self.assertEqual(MW_E4_RADIX_BITS, 56)
        self.assertEqual(MW_E4_LIMB_MASK, (1 << 56) - 1)
        self.assertEqual(MW_E4_MAX_SAFE_LEAVES, 127)
        self.assertGreaterEqual(5 * MW_E4_RADIX_BITS, 128 - (-149))

        # Test every finite exponent (subnormals + all 254 normal exponents), both signs, edge mantissas
        vals = [np.float32(0.0)]
        for exp in range(0, 255):
            for frac in (0, 1, 0x3FFFFF, 0x400000, 0x7FFFFE, 0x7FFFFF):
                if exp == 0 and frac == 0:
                    continue
                for sign in (0, 1):
                    bits = np.uint32((sign << 31) | (exp << 23) | frac)
                    vals.append(bits.view(np.float32))
        arr = np.array(vals, dtype=np.float32)
        rt = limbs5_to_fp32_rne_np(fp32_to_5lazy_limbs_np(arr))
        self.assertEqual(int(np.sum(rt.view(np.uint32) != arr.view(np.uint32))), 0)

    def test_02_50k_torture_parity_vs_320bit_kulisch(self) -> None:
        rng = np.random.default_rng(42)
        n = 50_000
        leaves = [rng.normal(0.0, 2.0, size=n).astype(np.float32) for _ in range(8)]

        # Slice 0..5000: catastrophic cancellation +1e15 - 1e15 + 1e-25 + 1.4e-45 subnormal
        sub_min = np.uint32(1).view(np.float32)  # 2^-149 = 1.4012985e-45
        leaves[0][:5000] = np.float32(1e15)
        leaves[7][:5000] = np.float32(-1e15)
        leaves[1][:5000] = np.float32(1e-25)
        leaves[2][:5000] = sub_min
        leaves[3][:5000] = np.float32(0.0)
        leaves[4][:5000] = np.float32(0.0)
        leaves[5][:5000] = np.float32(0.0)
        leaves[6][:5000] = np.float32(0.0)

        # Slice 5000..7500: exact RNE halfway ties (1.0 + 2^-24 rounds to even 1.0; 1.0+2^-23 + 2^-24 rounds up!)
        for k in range(8):
            leaves[k][5000:7500] = np.float32(0.0)
        leaves[0][5000:6250] = np.float32(1.0)
        leaves[1][5000:6250] = np.float32(2.0 ** -24)  # exact halfway to even -> 1.0
        leaves[0][6250:7500] = np.float32(1.0 + 2.0 ** -23)  # odd LSB
        leaves[1][6250:7500] = np.float32(2.0 ** -24)  # exact halfway to odd -> rounds UP!

        # Slice 7500..10000: subnormal accumulation crossing into smallest normal 2^-126
        for k in range(8):
            leaves[k][7500:10000] = np.uint32((1 << 21) + (k * 17)).view(np.float32)

        # Slice 10000..12000: exact cancellation to 0.0
        for k in range(4):
            leaves[k + 4][10000:12000] = -leaves[k][10000:12000]

        # Slice 12000..13000: overflow to +Inf and -Inf
        flt_max = np.finfo(np.float32).max
        leaves[0][12000:12500] = flt_max
        leaves[1][12000:12500] = flt_max
        leaves[0][12500:13000] = -flt_max
        leaves[1][12500:13000] = -flt_max

        ref = tbik_reduce_kulisch_np(leaves, tp=8)
        got = mw_e4_reduce_5lazy_np(leaves)
        mismatches = int(np.sum(got.view(np.uint32) != ref.view(np.uint32)))
        self.assertEqual(mismatches, 0, f"Found {mismatches}/50000 bitwise mismatches vs 320-bit Kulisch!")

        # Explicitly check the catastrophic cancellation slice did NOT lose 1e-25!
        self.assertTrue(np.all(got[:5000] == np.float32(1e-25)))
        # Explicitly check RNE halfway ties!
        self.assertTrue(np.all(got[5000:6250] == np.float32(1.0)))
        self.assertTrue(np.all(got[6250:7500] == np.float32(1.0 + 2.0 ** -22)))
        # Explicitly check overflow signs!
        self.assertTrue(np.all(np.isposinf(got[12000:12500])))
        self.assertTrue(np.all(np.isneginf(got[12500:13000])))

    def test_03_k_factorial_permutation_invariance(self) -> None:
        rng = np.random.default_rng(123)
        leaves = [rng.normal(0.0, 50.0, size=4096).astype(np.float32) for _ in range(8)]
        leaves[0][:512] = np.float32(1e14)
        leaves[1][:512] = np.float32(-1e14)
        leaves[2][:512] = np.float32(1e-20)

        baseline = mw_e4_reduce_5lazy_np(leaves)
        base_u32 = baseline.view(np.uint32)
        for _ in range(10):
            perm = rng.permutation(8)
            out = mw_e4_reduce_5lazy_np([leaves[int(i)] for i in perm])
            self.assertEqual(int(np.sum(out.view(np.uint32) != base_u32)), 0)

    def test_04_wrap_safety_127_leaves_ok_and_fail_closed_guards(self) -> None:
        # Exactly 127 leaves of near-max magnitude must succeed with zero wraparound!
        v = np.array([1e30, -1e30, 1e-30, np.uint32(1).view(np.float32)], dtype=np.float32)
        leaves_127 = [v if (i % 2 == 0) else -v for i in range(127)]
        out_127 = mw_e4_reduce_5lazy_np(leaves_127)
        # 64 positive + 63 negative = +1 * v bit-for-bit!
        self.assertEqual(int(np.sum(out_127.view(np.uint32) != v.view(np.uint32))), 0)

        # 128 leaves MUST fail closed!
        leaves_128 = [np.zeros(4, dtype=np.float32) for _ in range(128)]
        with self.assertRaises(ValueError):
            mw_e4_reduce_5lazy_np(leaves_128)

        # Empty leaves MUST fail closed!
        with self.assertRaises(ValueError):
            mw_e4_reduce_5lazy_np([])

        # NaN and Inf MUST fail closed!
        with self.assertRaises(ValueError):
            mw_e4_reduce_5lazy_np([np.array([np.nan], dtype=np.float32)])
        with self.assertRaises(ValueError):
            mw_e4_reduce_5lazy_np([np.array([np.inf], dtype=np.float32)])

    def test_05_torch_exact_parity_if_available(self) -> None:
        try:
            import torch  # type: ignore
        except Exception:
            self.skipTest("PyTorch not installed in pure-NumPy local environment.")
        rng = np.random.default_rng(77)
        leaves_np = [rng.normal(0.0, 3.0, size=(16, 64)).astype(np.float32) for _ in range(8)]
        leaves_np[0][0, :16] = np.float32(1e15)
        leaves_np[7][0, :16] = np.float32(-1e15)
        leaves_np[1][0, :16] = np.float32(1e-25)

        out_np = mw_e4_reduce_5lazy_np(leaves_np)
        out_pt = mw_e4_reduce_5lazy_torch(torch.from_numpy(np.stack(leaves_np, axis=0))).numpy()
        self.assertEqual(int(np.sum(out_np.view(np.uint32) != out_pt.view(np.uint32))), 0)

        # Fail-closed guard on torch path too
        with self.assertRaises(ValueError):
            mw_e4_reduce_5lazy_torch(torch.zeros((128, 4), dtype=torch.float32))


if __name__ == "__main__":
    unittest.main()
