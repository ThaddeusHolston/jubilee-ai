"""Jubilee v2.0 — Maxwell MW-E5 Adaptive Sub-294-Bit Reducer (Problem #5) Test Suite.

Verifies `MaxwellFundamentalCLTheorem.lean` (55 pure-Init theorems) & `JubileeV2Capstone.lean`
(20 pure-Init theorems) runtime contracts in `jubilee_ai.mw_e5`:
  - Exhaustive 65,536 bfloat16 encodings & all 255 binary32 exponent/sign/mantissa corners
  - Exact rounding midpoints, all `3!` permutations, and all 253 binary32 binade boundaries
  - `K = 65,536` maximum leaf cancellation (`FLT_MAX + (-FLT_MAX) + 1e-45`) & `-I64` endpoint
  - Block-selective Stage-3 replay (`8.254 B/elem` unflagged wire payload vs `MW-E4` `40 B/elem`)
  - Vectorized `mw_e5_reduce_np`, `kulisch_sum_sequence_np`, and optional PyTorch `mw_e5_reduce_torch`
    bit-for-bit equality across `K = 1, 2, 8, 127, 128, 512, 65536`.
"""
from __future__ import annotations

import importlib.util
import itertools
import os
import random
import sys
import unittest
from pathlib import Path

import numpy as np

if os.environ.get("JUBILEE_TEST_INSTALLED") != "1":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from jubilee_ai.mw_e5 import (
    BLOCK,
    HALF,
    I64,
    _push,
    _wide,
    exact_window_cert,
    lattice,
    mw_e5_reduce_np,
    mw_e5_reduce_torch,
    reduce_words,
    rne,
)
from jubilee_ai.silicon import kulisch_sum_sequence_np

HAS_TORCH = importlib.util.find_spec("torch") is not None


def _units(word: int, f: int) -> int:
    e, m = divmod(word, 2**f)
    if e == 0:
        return m
    return (2**f + m) * (2 ** (e - 1))


def _oracle_col(column: list[int] | tuple[int, ...], f: int) -> int:
    sign = 2 ** (f + 8)
    vals = [(1 if v < sign else -1) * _units(v % sign, f) for v in column]
    z = sum(vals)
    if not z:
        return sign if all(v == sign for v in column) else 0
    a = abs(z)
    lo, hi = 0, 255 * (2**f)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if _units(mid, f) <= a:
            lo = mid
        else:
            hi = mid
    dl, dr = a - _units(lo, f), _units(hi, f) - a
    result = hi if (dl > dr or (dl == dr and (lo % 2))) else lo
    return (sign if z < 0 else 0) + result


class TestV2MaxwellMWE5(unittest.TestCase):
    def _check_reference_both_lanes(self, rows: list[list[int]], f: int) -> tuple[int, ...]:
        expected = tuple(_oracle_col(col, f) for col in zip(*rows))
        for n in (1, 2):
            self.assertEqual(reduce_words(rows, f=f, lanes=n).words, expected)
        return expected

    def test_01_bfloat16_every_encoding_and_binary32_corners(self) -> None:
        row = list(range(65536))
        canonical = [0x7FC0 if (v & 0x7FFF) > 0x7F80 else v for v in row]
        for lanes in (1, 2):
            result = reduce_words([row], f=7, lanes=lanes, canonical_specials=True)
            self.assertEqual(result.words, tuple(canonical))

        row32 = [
            s | (e << 23) | m
            for s in (0, 1 << 31)
            for e in range(255)
            for m in (0, 1, 2, 1 << 22, (1 << 23) - 2, (1 << 23) - 1)
        ]
        self._check_reference_both_lanes([row32], 23)
        rows32 = [row32, [v ^ (1 << 31) for v in row32], [1] * len(row32)]
        exp32 = self._check_reference_both_lanes(rows32, 23)
        f32_arr = np.asarray(rows32, dtype=np.uint32).view(np.float32)
        self.assertEqual(tuple(mw_e5_reduce_np(f32_arr, lanes=1).values.view(np.uint32).tolist()), exp32)

    def test_02_midpoints_permutations_subnormals_and_binade_boundaries(self) -> None:
        for f in (7, 23):
            one, half, sign = 127 << f, (127 - f - 1) << f, 1 << (f + 8)
            for parity in (0, 1):
                for tiny in (1, sign | 1, 0):
                    col = [one + parity, half, tiny]
                    expected = _oracle_col(col, f)
                    for perm in itertools.permutations(col):
                        for n in (1, 2):
                            res = reduce_words([[a] for a in perm], f=f, lanes=n)
                            self.assertEqual(res.words, (expected,))
                            self.assertEqual(res.failed_lanes, int(tiny != 0))
        mid = (1 << 94) + (1 << 70)
        self.assertFalse(exact_window_cert(mid, 3 * ((1 << 48) - 1), 23))
        self.assertEqual(rne(mid - 1, 23) + 1, rne(mid + 1, 23))

        for f in (7, 23):
            sign, maxval = 1 << (f + 8), (255 << f) - 1
            half_to_overflow = (253 - f) << f
            rows = [
                [sign, sign, 0, 1, (1 << f) - 1, maxval, maxval, maxval | sign, maxval],
                [sign, 0, sign, sign | 1, 1, maxval, half_to_overflow, maxval | sign, half_to_overflow],
                [sign, sign, 0, 0, 0, 0, 0, 0, sign | 1],
            ]
            self._check_reference_both_lanes(rows, f)

        for e in range(2, 255):
            at = (e << 23) | 0x7FFFFF
            midpoint = _units(at, 23) + (1 << (e - 2))
            for s in (-1, 1):
                sign_b = (1 << 31) if s < 0 else 0
                self.assertEqual(rne(s * (midpoint - 1), 23), sign_b | at)
                self.assertEqual(rne(s * midpoint, 23), sign_b | (at + 1))
                self.assertEqual(rne(s * (midpoint + 1), 23), sign_b | (at + 1))

    def test_03_selective_block_replay_65536_ranks_and_vectorized_numpy_kulisch_parity(self) -> None:
        m, neg, one = 0x7F7FFFFF, 0x80000000, 0x3F800000
        rows = [[one] * (3 * BLOCK) for _ in range(3)]
        rows[1][0] = 1
        rows[0][BLOCK], rows[1][BLOCK], rows[2][BLOCK] = m, m | neg, 1
        r_ref = reduce_words(rows, lanes=1)
        r_np = mw_e5_reduce_np(np.asarray(rows, dtype=np.uint32).view(np.float32), lanes=1)
        self.assertEqual(r_ref.replay_blocks, (1,))
        self.assertEqual(r_np.replay_blocks, (1,))
        self.assertEqual(r_np.payload_bytes, r_ref.payload_bytes)
        self.assertEqual(tuple(r_np.values.view(np.uint32).tolist()), r_ref.words)

        # Unflagged block achieves exact 8.25390625 B/elem (4.846x compression vs MW-E4 40 B/elem)
        clean_f32 = np.ones((8, 256), dtype=np.float32)
        r_clean = mw_e5_reduce_np(clean_f32, lanes=1)
        self.assertEqual(r_clean.replay_blocks, ())
        self.assertAlmostEqual(r_clean.bytes_per_element, (1 + 8 * 256 + 64) / 256.0)

        # 65,536-rank signed int64 endpoint & extreme cancellation
        limb = [0]
        for _ in range(65536):
            _push(limb, -HALF)
        self.assertEqual(_wide(limb), -I64)
        mx, s = (255 << 23) - 1, 1 << 31
        rows_65k = [[mx, mx | s, s, mx, 1], [mx, mx | s, s, mx | s, s | 1]] * 32767
        rows_65k += [[mx, mx | s, s, 1, 1], [mx, mx | s, s, 0, 1]]
        exp_65k = self._check_reference_both_lanes(rows_65k, 23)
        np_65k = mw_e5_reduce_np(np.asarray(rows_65k, dtype=np.uint32).view(np.float32), lanes=1)
        self.assertEqual(tuple(np_65k.values.view(np.uint32).tolist()), exp_65k)

        # Random raw finite IEEE-754 bit-patterns + Kulisch 320-bit superaccumulator parity
        rng = random.Random(51)
        for k in (1, 2, 8, 127, 128, 300):
            r_bits = [
                [rng.randrange(0x7F800000) | (rng.randrange(2) << 31) for _ in range(263)]
                for _ in range(k)
            ]
            arrs = [np.asarray(r, dtype=np.uint32).view(np.float32) for r in r_bits]
            kul = tuple(kulisch_sum_sequence_np(arrs).view(np.uint32).tolist())
            res_np = mw_e5_reduce_np(np.stack(arrs, axis=0), lanes=1)
            self.assertEqual(tuple(res_np.values.view(np.uint32).tolist()), kul)

        # Fail-closed guard policy
        inf_w, nan_w = 0x7F800000, 0x7FC00000
        for bad in ([], [[]], [[1], [1, 2]], [[-1]], [[True]], [[2**32]], [[nan_w]], [[inf_w]], [[0]] * 65537):
            with self.assertRaises(ValueError):
                reduce_words(bad)  # type: ignore[arg-type]
        with self.assertRaises(OverflowError):
            _push([0], HALF)
        with self.assertRaises(ValueError):
            lattice(inf_w, 23)

    @unittest.skipUnless(HAS_TORCH, "optional torch")
    def test_04_torch_on_device_mw_e5_bit_exact_parity_up_to_65536_ranks(self) -> None:
        import torch

        rng = np.random.default_rng(202605)
        for k in (1, 8, 127, 128, 512):
            raw = rng.integers(0, 0x7F800000, size=(k, 300), dtype=np.uint32)
            signs = rng.integers(0, 2, size=(k, 300), dtype=np.uint32) << np.uint32(31)
            f32 = (raw | signs).view(np.float32)
            r_np = mw_e5_reduce_np(f32, lanes=1)
            r_pt = mw_e5_reduce_torch(torch.from_numpy(f32), lanes=1)
            self.assertTrue(
                np.array_equal(r_np.values.view(np.uint32), r_pt.values.numpy().view(np.uint32))
            )
            self.assertEqual(r_np.replay_blocks, r_pt.replay_blocks)
            self.assertEqual(r_np.payload_bytes, r_pt.payload_bytes)

        # K = 65,536 extreme cancellation in PyTorch
        u_65k = np.zeros((65536, 16), dtype=np.uint32)
        u_65k[0, :8] = np.uint32(0x7F7FFFFF)
        u_65k[1, :8] = np.uint32(0xFF7FFFFF)
        u_65k[2, :8] = np.uint32(0x00000001)
        u_65k[:, 8:] = np.uint32(0x80000000)
        f_65k = u_65k.view(np.float32)
        self.assertTrue(
            np.array_equal(
                mw_e5_reduce_np(f_65k).values.view(np.uint32),
                mw_e5_reduce_torch(torch.from_numpy(f_65k)).values.numpy().view(np.uint32),
            )
        )


if __name__ == "__main__":
    unittest.main()
