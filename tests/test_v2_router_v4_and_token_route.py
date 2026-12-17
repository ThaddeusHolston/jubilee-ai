"""Jubilee v2.0 — Optimal Own-Route Bayes & ExactBnB v4 (Problem #3) Test Suite.

Verifies `OptimalOwnRouteBayesVerified.lean` (21 public / 29 total theorems) runtime contracts
in `jubilee_ai.router_v4` and `jubilee_ai.token_route`:
  - `DelSHA == 0` across all `4!` enrollment orders & reversed deletions + sticky `C*` anti-hijack
  - Exhaustive rank-cut ties & always-BASE false-alarm calibration
  - Adversarial `-127/+127` integer scores across `d in (1, 19, 384, 1024)` vs `brute_integer`
  - `K = 10,000`-skill `ExactBnBCodebookIndex` `100.0%` brute-force parity & `<= 495 B/slot`
  - `fisher_sketch`, `FrozenRFF`, sibling bleed obstruction witness, and dyadic `TokenIndex`.
"""
from __future__ import annotations

import itertools
import os
import sys
import unittest
from fractions import Fraction
from pathlib import Path

import numpy as np

if os.environ.get("JUBILEE_TEST_INSTALLED") != "1":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from jubilee_ai.router_v4 import (
    MAX,
    DualViewCStarRouterV4,
    Epoch0,
    ExactBnBCodebookIndex,
    FrozenRFF,
    Slot,
    codes,
    fisher_sketch,
    rank_cut,
)
from jubilee_ai.token_route import TokenEpoch, TokenIndex, TokenModel


class TestV2RouterV4AndTokenRoute(unittest.TestCase):
    def setUp(self) -> None:
        self.rng = np.random.default_rng(331)
        self.w = Epoch0.freeze(self.rng.normal(size=(31, 32)), Fraction(1, 8), "fixture")
        self.data = self.rng.normal(size=(4, 3, 32))
        self.slots = [self.w.fit_slot(str(i), x) for i, x in enumerate(self.data)]

    def test_01_delsha_all_orders_and_anti_hijack(self) -> None:
        hashes = set()
        for order in itertools.permutations(range(4)):
            r = DualViewCStarRouterV4(self.w)
            for i in order:
                self.assertTrue(r.enroll(self.slots[i]))
            hashes.add(r.canonical_table_sha256())
            for deleted in [(0, 2), (2, 0)]:
                h, c = DualViewCStarRouterV4(self.w), DualViewCStarRouterV4(self.w)
                for i in order:
                    self.assertTrue(h.enroll(self.slots[i]))
                    if i not in deleted:
                        self.assertTrue(c.enroll(c.fit_slot(str(i), self.data[i, ::-1])))
                h.snapshot()
                for i in deleted:
                    self.assertTrue(h.hot_excise(str(i)))
                    self.assertFalse(h.enroll(self.slots[i]))
                    self.assertFalse(
                        h.enroll(h.fit_slot("decoy" + str(i), self.data[i], role_key=self.slots[i].role_key))
                    )
                self.assertEqual(h.canonical_table_sha256(), c.canonical_table_sha256())
                self.assertEqual(h.snapshot().ids, ("1", "3"))
                self.assertFalse(hasattr(h.snapshot(), "cstar"))
                self.assertTrue(np.array_equal(h.snapshot().v, c.snapshot().v))
        self.assertEqual(len(hashes), 1)

    def test_02_exhaustive_rank_cut_ties(self) -> None:
        for n in range(1, 6):
            for sample in itertools.product(range(3), repeat=n):
                for t_val in range(n + 1):
                    hits = 0
                    for j, score in enumerate(sample):
                        cal = sample[:j] + sample[j + 1 :]
                        yes = sum(a >= score for a in sample) <= t_val
                        hits += int(yes)
                        if n > 1:
                            self.assertEqual(yes, score > rank_cut(cal, t_val))
                    self.assertLessEqual(hits, t_val)
                    if len(set(sample)) == n:
                        self.assertEqual(hits, t_val)

    def test_03_adversarial_scores_and_10k_exact_bnb_parity(self) -> None:
        for d in (1, 19, 384, 1024):
            ep = Epoch0.freeze(np.ones((1, d)), Fraction(1), "adv")
            a = self.rng.integers(-127, 128, size=(111, d), dtype=np.int8)
            a[0], a[1], a[2] = 127, 127, -127
            bank = [
                Slot(f"{i:04}", str(i), ep.identity, row.tobytes(), -MAX if i < 3 else int(i))
                for i, row in enumerate(a)
            ]
            for p in (0, 1, d // 2, d):
                idx = ExactBnBCodebookIndex(bank[::-1], ep, p)
                self.assertEqual(idx.lookup(a[0])[0], "0000")
                self.assertEqual(idx.lookup(a[2], raw=True)[1], d * 127**2)
                for q in a[:9]:
                    for arg in (dict(raw=True), dict(), dict(payloads=[a[0]])):
                        self.assertEqual(idx.lookup(q, **arg)[:2], idx.brute_integer(q, **arg))
                        self.assertEqual(idx.lookup(q, **arg)[:2], idx.lookup(q, scan=True, **arg)[:2])

        # K = 10,000-skill ExactBnBCodebookIndex 100.0% brute-force agreement & <= 495 B/slot
        rng10k = np.random.default_rng(202603)
        ep10k = Epoch0.freeze(rng10k.normal(size=(64, 384)), Fraction(1, 32), "scale_10k_384d")
        q_mat = codes(rng10k.normal(size=(10_000, 384)))
        slots_10k = [
            Slot(f"sk_{i:05d}", f"role:sk_{i:05d}", ep10k.identity, q_mat[i].tobytes(), 5000)
            for i in range(10_000)
        ]
        self.assertLessEqual(max(s.persistent_bytes() for s in slots_10k), 495)
        idx_10k = ExactBnBCodebookIndex(slots_10k, ep10k, prefix=96)
        probes = codes(rng10k.normal(size=(64, 384)))
        for qi in probes:
            bnb_id, bnb_sc, _ = idx_10k.lookup(qi)
            br_id, br_sc = idx_10k.brute_integer(qi)
            self.assertEqual((bnb_id, bnb_sc), (br_id, br_sc))

    def test_04_bad_inputs_fisher_rff_obstructions_and_dyadic_token_route(self) -> None:
        r = DualViewCStarRouterV4(self.w)
        self.assertIsNone(r.route(self.data[0, 0]))
        self.assertTrue(r.enroll(self.slots[0]))
        for x in (np.full(32, np.nan), np.eye(32), np.zeros(32), np.ones(31), np.full(32, np.inf)):
            self.assertIsNone(r.route(x))
        self.assertIsNone(r.route(self.data[0, 0], payloads=[]))
        with self.assertRaises(ValueError):
            codes(np.ones((1, 1025)))
        with self.assertRaises(ValueError):
            r.enroll(Slot("x", "y", bytes(32), bytes(32), 0))
        with self.assertRaises(ValueError):
            r.enroll(Slot("x", "y", self.w.identity, bytes([128]) * 32, 0))
        with self.assertRaises(ValueError):
            r.snapshot().lookup(np.ones(32))

        h = np.array([[1.0, 2.0], [1.0, 3.0]])
        u = np.eye(2)
        f = fisher_sketch(h, u, np.full_like(u, 0.5), np.eye(4))
        np.testing.assert_array_equal(f, [0.0, 0.0, -0.5, 0.5])
        rff = FrozenRFF(self.data[0], width=16)
        z = rff(self.data[1])
        self.assertEqual(z.shape, (3, 16))
        self.assertTrue(bool(np.isfinite(z).all()))
        self.assertEqual(rff.digest(), FrozenRFF(self.data[0], width=16).digest())

        # Sibling bleed obstruction witness (TV = 0 -> orphan routes to surviving sibling)
        w_sib = Epoch0.freeze(-np.ones((7, 32)), Fraction(1, 8), "sibling")
        r_sib = DualViewCStarRouterV4(w_sib)
        q_sib = np.ones(32)
        for sid in "ba":
            self.assertTrue(r_sib.enroll(w_sib.fit_slot(sid, q_sib[None])))
        self.assertEqual(r_sib.route(q_sib), "a")
        r_sib.hot_excise("a")
        self.assertEqual(r_sib.route(q_sib), "b")

        # Dyadic generative TokenIndex
        m = TokenModel(2, 4, "toy")

        def trace(gs):
            return m.trace([(i % 2, g, 1, 4) for i, g in enumerate(gs)])

        w_tok = TokenEpoch(m, [trace([3] * 4)] * 31, Fraction(1, 8), require_e=True)
        ss = [w_tok.fit_slot(str(i), [trace([i] * 16)] * 3) for i in range(3)]
        idx_tok = TokenIndex(w_tok, ss)
        self.assertEqual(idx_tok.lookup(trace([1] * 4)), "1")
        self.assertIsNone(idx_tok.lookup(trace([3] * 4)))
        self.assertEqual(idx_tok.digest, TokenIndex(w_tok, ss[::-1]).digest)
        for s in ss:
            coeff = np.frombuffer(s.coeff, np.int8).reshape(2, 4)
            for row in coeff:
                self.assertEqual(sum(Fraction(2) ** int(v) for v in row), 1)
            self.assertLess(len(s.wire()), 16384)
        for q_seq in itertools.product(range(4), repeat=4):
            for raw in (False, True):
                self.assertEqual(
                    idx_tok.lookup(trace(q_seq), raw=raw),
                    idx_tok.lookup(trace(q_seq), raw=raw, scan=True),
                )


if __name__ == "__main__":
    unittest.main()
