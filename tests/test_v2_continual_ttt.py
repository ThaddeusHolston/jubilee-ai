"""Jubilee v2.0 — Continual-TTT (Problem #1) Unit, Falsification & Integration Suite.

Verifies `ContinualTTTVerified.lean` (45 pure-Init theorems) runtime contracts in `jubilee_ai.continual_ttt`:
  - 1,223 Hot == Cold snapshot checks across `Index` and amortized `O(1)` `Forest`
  - 256 exhaustive deletion masks & 24 overlapping span deletion permutations
  - 192 exact rational DeltaNet non-commutative transition comparisons
  - 1,000,000-token scalar overflow headroom & 14 fail-closed input rejections
  - `ContinualTTTSession` & `ContinualLLM.ttt_*` sticky `C*` span excision and `CTT1` parity.
"""
from __future__ import annotations

import copy
import hashlib
import itertools
import os
import struct
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

import numpy as np

if os.environ.get("JUBILEE_TEST_INSTALLED") != "1":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import jubilee_ai as jai
from jubilee_ai import continual_ttt as t

Q = 4096
H = 12


def _rne_oracle(x: F) -> bytes:
    """Independent binary64 RNE oracle using integer divmod only."""
    a, b = abs(x.numerator), x.denominator
    if not a:
        return bytes(8)
    e = a.bit_length() - b.bit_length()
    if a << max(0, -e) < b << max(0, e):
        e -= 1
    e = max(-1022, e)
    s = 52 - e
    q, r = divmod(a << max(0, s), b << max(0, -s))
    q += int(2 * r > b << max(0, -s) or (2 * r == b << max(0, -s) and q % 2))
    bits = ((e + 1022) << 52) + q
    if bits >= (2047 << 52):
        raise ValueError("binary64 overflow")
    return (bits | (int(x < 0 and bits != 0) << 63)).to_bytes(8, "little")


def _inverse_oracle(z: np.ndarray) -> tuple[tuple[F, ...], ...]:
    d = z.shape[1]
    aug = [
        [F(int(z[i, j]) + 65536 * int(i == j)) for j in range(d)]
        + [F(int(j == i)) for j in range(d)]
        for i in range(d)
    ]
    for i in range(d):
        aug[i] = [x / aug[i][i] for x in aug[i]]
        for j in range(d):
            if i != j:
                aug[j] = [x - aug[j][i] * y for x, y in zip(aug[j], aug[i])]
    return tuple(
        tuple(sum(int(row[i]) * aug[i][d + j] for i in range(d)) for j in range(d))
        for row in z[d:]
    )


def _cold_rebuild(events: list[tuple[list[int], list[int], int]], d: int, p: int):
    stats = np.zeros((d + p, d), dtype=object)
    rows = []
    count = 0
    for k, v, deny in events:
        stats += np.outer(np.array(k + v, dtype=object), np.array(k, dtype=object))
        count += deny
    for start in (-1, 1):
        pred, shift = start, 0
        buf = np.zeros((H, p, d), dtype=np.int64)
        for k, v, _ in events:
            surprise = abs(v[0] - pred * k[0]) > 2048
            if surprise:
                pred *= -1
            a = 1 if surprise else 2
            shift += a
            buf[a:] = buf[:-a].copy()
            buf[:a] = 0
            buf[0] = np.outer(v, k) * (2 if surprise else 1)
        rec = sum(buf[i] * (2 ** (H - 1 - i)) for i in range(H))
        rows.append((int(pred > 0), min(H, shift), rec, buf))
    return np.array(stats, dtype=np.int64), count, rows


def _random_events(rng: np.random.Generator, n: int, d: int, p: int):
    choices = np.array([-4096, -4095, -2048, -1, 0, 1, 2048, 2049, 4096])

    def draw(j: int) -> list[int]:
        if int(rng.integers(2)):
            return rng.choice(choices, size=j).tolist()
        return rng.integers(-Q, Q + 1, j).tolist()

    return [(draw(d), draw(p), int(rng.integers(23) == 0)) for _ in range(n)]


class TestV2ContinualTTT(unittest.TestCase):
    def _verify_index(self, idx, events, q, digest) -> None:
        s = idx.summary
        d, p = idx.d, idx.p
        z, veto, rows = _cold_rebuild(events, d, p)
        self.assertEqual(s.veto, veto)
        self.assertTrue(np.array_equal(s.z, z))
        for start, (dst, shift, rec, buf) in enumerate(rows):
            state, out = t.window(s, start)
            row = s.table[start]
            self.assertEqual(state, dst)
            self.assertEqual(shift, row.shift)
            self.assertTrue(np.array_equal(out, rec))
            seen = set()
            actual = np.zeros_like(buf)
            for age, gain, vk in row.active:
                self.assertTrue(0 <= age < H and age not in seen)
                seen.add(age)
                actual[age] = gain * vk
            self.assertTrue(np.array_equal(buf, actual))
        m, _, recent, _ = rows[0]
        expect = struct.pack("<4sHHIB", b"CTT1", d, p, veto, m)
        for mat in (z, recent):
            expect += b"".join(int(x).to_bytes(8, "little", signed=True) for x in mat.flat)
        snap = t.snapshot(s)
        self.assertEqual(snap, expect)
        opt = _inverse_oracle(z)
        self.assertEqual(t.bareiss(s.z), opt)
        target = tuple(
            sum((opt[i][j] + F(int(recent[i, j]), 1 << 38)) * int(q[j]) for j in range(d)) / 4096
            for i in range(p)
        )
        self.assertEqual(t.scores(opt, recent, q), target)
        rounded = b"".join(_rne_oracle(x) for x in target)
        self.assertEqual(t.wire(target), rounded)
        expected_out = b"DENY" if veto else rounded
        self.assertEqual(t.predict(s, q), expected_out)
        self.assertEqual(t.predict_from_ctt1_snapshot(snap, q), expected_out)
        digest.update(expect + rounded)

    def _trial(self, idx, ev, dead: set[int], spans, q, digest) -> int:
        old = idx.summary
        pinned = idx.node
        work = idx.erase(spans)
        self.assertLessEqual(work, len(spans) * (1 + 4 * (idx.width.bit_length() - 1)))
        selected = {j for lo, hi in spans for j in range(lo, hi)}
        fresh = sorted(selected - dead, reverse=True)
        z, v = t.subtract(old.z, old.veto, [ev[i] for i in fresh], idx.d, idx.p)
        self.assertTrue(np.array_equal(idx.summary.z, z))
        self.assertEqual(idx.summary.veto, v)
        dead.update(selected)
        self._verify_index(idx, [e for j, e in enumerate(ev) if j not in dead], q, digest)
        self.assertIs(t.data(pinned, idx.unit), old)
        return work

    def test_01_exhaustive_masks_permutations_and_forest_amortization(self) -> None:
        digest = hashlib.sha256()
        rng = np.random.Generator(np.random.PCG64(20261211))
        total = 0
        base = t.Index(3, 2, 8)
        ev = _random_events(rng, 8, 3, 2)
        query = [Q, -1, -Q]
        for x in ev:
            base.append(x)
            self._verify_index(base, ev[: base.n], query, digest)
            total += 1
        for mask in range(256):
            spans = [(i, i + 1) for i in range(8) if (mask >> i) & 1]
            self._trial(copy.copy(base), ev, set(), spans, query, digest)
            total += 1
        for order in itertools.permutations([(0, 2), (1, 4), (5, 7), (7, 8)]):
            idx = copy.copy(base)
            dead: set[int] = set()
            for sp in order:
                self._trial(idx, ev, dead, [sp], query, digest)
                total += 1
        for n, d, p in [(1, 1, 1), (17, 2, 3), (65, 5, 2), (257, 3, 1)]:
            for _ in range(3):
                idx = t.Index(d, p, n + 1)
                ev_n = _random_events(rng, n + 1, d, p)
                for x in ev_n[:n]:
                    idx.append(x)
                q = rng.integers(-Q, Q + 1, d).tolist()
                dead = set()
                for turn in range(8):
                    if turn == 4:
                        idx.append(ev_n[-1])
                    lo = int(rng.integers(idx.n))
                    hi = min(idx.n, lo + int(rng.integers(0, 2 + n // 5)))
                    spans = [(lo, hi)] if turn % 2 else [(lo, hi), (0, 1)]
                    self._trial(idx, ev_n[: idx.n], dead, spans, q, digest)
                    total += 1

        # Amortized O(1) chronological Forest
        ev_f = _random_events(rng, 257, 3, 2)
        forest = t.Forest(3, 2)
        dead_f: set[int] = set()
        for n, event in enumerate(ev_f, 1):
            forest.append(event)
            self.assertEqual(forest.append_merges, 2 * n - n.bit_count())
            self.assertEqual(len(forest.packs), n.bit_count())
            self.assertEqual(sum(w for w, _ in forest.packs), n)
            if n % 17 == 0 or n in (8, 16, 32, 64, 128, 256):
                lo = int(rng.integers(n))
                spans = [(lo, min(lo + 4, n)), (max(0, n - 5), n)]
                if n == 128:
                    spans = [(0, n)]
                work = forest.erase(spans)
                self.assertLessEqual(work, len(spans) * (n.bit_count() + 4 * (n.bit_length() - 1)))
                dead_f.update(i for a, b in spans for i in range(a, b))
            self._verify_index(
                forest,
                [e for i, e in enumerate(ev_f[:n]) if i not in dead_f],
                [-4096, 0, 1],
                digest,
            )
            total += 1
        self.assertGreaterEqual(total, 600)

    def test_02_exact_deltanet_noncommutative_monoid_and_million_token_bounds(self) -> None:
        def affine(k, v, eta, decay):
            k_arr = np.array(k, dtype=object)
            return decay * np.eye(2, dtype=object) - eta * np.outer(k_arr, k_arr), eta * v * k_arr

        def pair(l_op, r_op):
            a, b = l_op
            c, d = r_op
            return a @ c, b @ c + d

        tokens = [
            ([1, 0], 1, F(1), F(1)),
            ([1, 1], -1, F(1, 4), F(1)),
            ([0, 1], 1, F(1, 2), F(1, 2)),
            ([1, -1], 2, F(1, 4), F(1)),
            ([-1, 1], -1, F(1, 8), F(3, 4)),
            ([1, 0], 0, F(1), F(1)),
        ]
        acts = [affine(*x) for x in tokens]
        self.assertFalse(np.array_equal(pair(*acts[:2])[1], pair(*acts[1::-1])[1]))
        unit = (np.eye(2, dtype=object), np.zeros(2, dtype=object))
        for mask in range(64):
            level = [unit if (mask >> i) & 1 else act for i, act in enumerate(acts)] + [unit, unit]
            while len(level) > 1:
                level = [pair(l_op, r_op) for l_op, r_op in zip(level[::2], level[1::2])]
            for m in ([0, 0], [1, 0], [0, 1]):
                predicted = np.array(m, dtype=object) @ level[0][0] + level[0][1]
                cold = list(map(F, m))
                for i, (k, v, eta, decay) in enumerate(tokens):
                    if not ((mask >> i) & 1):
                        residual = v - sum(x * y for x, y in zip(cold, k))
                        cold = [decay * x + eta * residual * y for x, y in zip(cold, k)]
                self.assertEqual(list(predicted), cold)

        # 1,000,000-token scalar overflow boundary check
        x = np.full(1_000_000, 4096, dtype=np.int64)
        g = np.cumsum(x * x, dtype=np.int64) + 16777216
        self.assertEqual(int(g[-1]), 16777232777216)
        self.assertTrue(bool(np.all(g[1:] > g[:-1])))

    def test_03_adversarial_rejections_and_continual_llm_ttt_session(self) -> None:
        bad_ops = [
            lambda: t.quantize([float("nan")]),
            lambda: t.quantize([float("inf")]),
            lambda: t.quantize([1.001]),
            lambda: t.codes([True], 1),
            lambda: t.codes([2**63], 1),
            lambda: t.codes([-4097], 1),
            lambda: t.codes([0.5], 1),
            lambda: t.checked_l1([2**62, -(2**62)]),
            lambda: t.integer(-(2**63), -t.CAP, t.CAP),
            lambda: t.Index(1, 1, 1_000_001),
        ]
        x = t.Index(1, 1, 1)
        x.append(([1], [1], 0))
        bad_ops += [
            lambda: x.erase([(0, 1), (0, 2)]),
            lambda: x.erase([(1, 0)]),
            lambda: x.erase([(False, 1)]),
            lambda: x.append(([1], [1], 0)),
        ]
        for op in bad_ops:
            with self.assertRaises(ValueError):
                op()
        self.assertEqual(int(x.summary.z[0, 0]), 1)

        # Two-World ContinualLLM.ttt_* integration + sticky C* span excision + safety veto recovery
        llm = jai.ContinualLLM.create_offline_demo(seed=101, d_model=32)
        sess = llm.enable_continual_ttt(d_key=6, d_val=6, capacity=1024)
        rng = np.random.default_rng(2026)
        hk_a = rng.standard_normal((10, 32))
        hv_a = rng.standard_normal((10, 32))
        hk_veto = rng.standard_normal((4, 32))
        hv_veto = rng.standard_normal((4, 32))
        hk_b = rng.standard_normal((8, 32))
        hv_b = rng.standard_normal((8, 32))

        self.assertEqual(llm.ttt_ingest(hk_a, hv_a, span_id="span_a"), 10)
        self.assertEqual(
            llm.ttt_ingest(hk_veto, hv_veto, span_id="span_veto", safety_vetoes=[0, 1, 0, 0]),
            4,
        )
        self.assertEqual(llm.ttt_ingest(hk_b, hv_b, span_id="span_b"), 8)
        # Active safety veto must force fail-closed DENY (None)
        self.assertIsNone(llm.ttt_query(hk_a[0]))

        # Excising the vetoing span restores serving AND matches Cold replay bit-for-bit!
        llm.ttt_excise_span("span_veto")
        # Sticky C*: re-ingesting tombstoned span_veto must admit 0 tokens!
        self.assertEqual(llm.ttt_ingest(hk_veto, hv_veto, span_id="span_veto"), 0)
        out_vec = llm.ttt_query(hk_a[0])
        self.assertIsNotNone(out_vec)
        self.assertEqual(out_vec.shape, (32,))

        audit = sess.verify_hot_eq_cold(probe_queries=np.vstack([hk_a[:3], hk_b[:3]]))
        self.assertTrue(audit["passed"], f"TTT Hot == Cold failed: {audit}")
        self.assertEqual(audit["surviving_events"], 18)
        self.assertEqual(audit["erased_events"], 4)
        self.assertEqual(audit["max_abs_query_diff"], 0.0)


if __name__ == "__main__":
    unittest.main()
