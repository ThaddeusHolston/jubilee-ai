"""Jubilee AI v3.0 — Five Exact Minimax Completeness Laws (Upper == Lower) Unit Tests.

Covers:
  - Law 1 (pareto_minimax): Stable partition refinement, (q+2)^n/(q+1)^n/2^n separation, covering codes K(d,r)
  - Law 2 (wald_active_router): Exact passive NP LP primal-dual equality & Wald SPRT active routing breaking Wall F1
  - Law 3 (causal_replay): Least-required-set Need/Plan optimality & distinct integral max-flow/min-vertex-cut duality
  - Law 4 (stacked_rank_growth): Exact finite-field q^r stacked-rank deletion parity & t*(b) memory-vs-replay frontier
  - Law 5 (binary32_wire_294): Sharp 294-bit uniform & 293-bit equal-split exact IEEE-754 binary32 wire codecs
"""

from __future__ import annotations

import os
import struct
import sys
import unittest
from fractions import Fraction
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[1]
if os.environ.get("JUBILEE_TEST_INSTALLED") != "1":
    src_dir = str(REPO_ROOT / "src")
    if src_dir not in sys.path:
        sys.path.insert(0, src_dir)

import jubilee_ai as jai


def _f32_to_u32(val: float) -> int:
    return struct.unpack("<I", struct.pack("<f", float(val)))[0]


def _u32_to_f32(word: int) -> float:
    return struct.unpack("<f", struct.pack("<I", int(word) & 0xFFFFFFFF))[0]


class TestV30MinimaxLaws(unittest.TestCase):
    def test_01_law1_pareto_partition_and_covering_codes(self) -> None:
        # 3-key binary independent problem -> (q+2)^n = 64, (q+1)^n = 27, peak audit = 2^3 = 8
        ref, policy, serve = jai.build_key_pareto_problem(3, 2, sticky=True)
        sol = jai.synthesize_pareto_machine(ref, policy, serve)
        self.assertEqual(sol.counts, (64, 27, 8))
        # Verify exact covering code cardinalities K(3,0)=8, K(3,1)=2, K(3,2)=2, K(3,3)=1, K(7,1)=16
        self.assertEqual(len(jai.covering_code_solve(3, 0)[0]), 8)
        self.assertEqual(len(jai.covering_code_solve(3, 1)[0]), 2)
        self.assertEqual(len(jai.covering_code_solve(3, 2)[0]), 2)
        self.assertEqual(len(jai.covering_code_solve(3, 3)[0]), 1)
        self.assertEqual(len(jai.covering_code_solve(7, 1)[0]), 16)

    def test_02_law2_passive_np_dual_and_wald_active_router(self) -> None:
        # Exact passive NP primal-dual equality on p=(3/4, 1/4), q=(1/4, 3/4), r=9/10 -> opt=7/10
        solver = jai.ExactPassiveNPDual()
        sol = solver.solve_passive_np(
            [Fraction(3, 4), Fraction(1, 4)],
            [Fraction(1, 4), Fraction(3, 4)],
            Fraction(9, 10),
        )
        self.assertEqual(sol.beta_star, Fraction(7, 10))
        self.assertTrue(sol.gap_zero)
        self.assertEqual(sol.f, (Fraction(1), Fraction(3, 5)))

        # Passive Wall F1 witness: single-shot binary TV=3/4 forces passive beta(49/50)=43/50=86%
        passive_wall = solver.solve_passive_np(
            [Fraction(7, 8), Fraction(1, 8)],
            [Fraction(1, 8), Fraction(7, 8)],
            Fraction(49, 50),
        )
        self.assertEqual(passive_wall.beta_star, Fraction(43, 50))
        self.assertTrue(passive_wall.gap_zero)

        # Active Wald SPRT breaking passive Wall F1 (p=7/8, m=2 -> 2-step exact boundary stopping)
        router = jai.WaldActiveRouter.symmetric(Fraction(7, 8), 2)
        live_seq = iter([0, 0])
        orphan_seq = iter([1, 1])
        route_live = router.route(lambda _probe: next(live_seq))
        route_orphan = router.route(lambda _probe: next(orphan_seq))
        self.assertEqual(route_live.decision, "live")
        self.assertEqual(route_live.samples, 2)
        self.assertEqual(route_orphan.decision, "orphan")
        self.assertEqual(route_orphan.samples, 2)

    def test_03_law3_causal_replay_least_plan_and_mincut(self) -> None:
        # Diamond DAG: a -> {b, c} -> d -> e; certified_hits={b}, demands={e} => Need={a, c, d, e}
        parents = {"a": (), "b": ("a",), "c": ("a",), "d": ("b", "c"), "e": ("d",)}
        weights = {"a": 3, "b": 5, "c": 7, "d": 2, "e": 4}
        planner = jai.ExactCausalReplayPlanner(parents, weights)
        plan = planner.plan(demands=["e"], certified_hits=["b"])
        self.assertEqual(set(plan.schedule), {"a", "c", "d", "e"})
        self.assertEqual(plan.weighted_cost, 3 + 7 + 2 + 4)

        # Distinct boundary min-vertex-cut with certified matching flow == cut
        costs = {"a": 10, "b": 2, "c": 3, "d": 4, "e": 10}
        cert = planner.boundary(dirty=["a"], demands=["e"], costs=costs)
        self.assertTrue(planner.verify_boundary(["a"], ["e"], costs, cert))
        self.assertEqual(cert.value, cert.cut_cost)
        self.assertEqual(cert.cut_cost, 4)  # cutting vertex d intercepts all paths cleanly
        self.assertNotEqual(cert.cut_cost, plan.weighted_cost)

    def test_04_law4_stacked_rank_growth_and_tradeoff_frontier(self) -> None:
        # d=3 survivor-sum mask family over F_2: all 7 nonempty subsets of coordinates
        maps = {
            mask: [[1 if (mask >> j) & 1 else 0 for j in range(3)]]
            for mask in range(1, 8)
        }
        frontier = jai.ExactMemoryReplayFrontier(maps, d=3, p=2)
        pts = frontier.frontier()
        self.assertEqual([pt.lower for pt in pts], [1, 1, 1, 0])
        self.assertEqual([pt.upper for pt in pts], [1, 1, 1, 0])

        # Exact Hot == Cold deletion parity on StackedRankFeatureCache (drop coordinate 0 -> survivor mask 0b110)
        x = [1, 0, 1]
        hot = jai.StackedRankFeatureCache(maps, x, p=2)
        reduced_maps = {m: mat for m, mat in maps.items() if (m & 1) == 0}
        hot_after = hot.restrict(0b110)
        cold_after = jai.StackedRankFeatureCache(reduced_maps, x, p=2)
        for m in reduced_maps:
            self.assertEqual(hot_after.decode(m), cold_after.decode(m))

    def test_05_law5_binary32_294_and_293_wire_codecs(self) -> None:
        codec = jai.Binary32Uniform294Codec()
        # Extreme cancellation: +FLT_MAX + 1.0 + (-FLT_MAX) + 1.4e-45 == 1.0 exactly
        flt_max = _f32_to_u32(np.finfo(np.float32).max)
        neg_flt_max = flt_max ^ 0x80000000
        one = _f32_to_u32(1.0)
        tiny = 1  # 2^-149 subnormal

        seq_a = [flt_max, one, neg_flt_max, tiny]
        seq_b = [tiny, neg_flt_max, flt_max, one]
        st_a = codec.reduce(seq_a)
        st_b = codec.reduce(seq_b)
        self.assertEqual(st_a, st_b)
        res_a = codec.finalize(st_a)
        self.assertEqual(_u32_to_f32(res_a), 1.0)

        # Signed zero: all -0.0 preserves -0.0; cancellation +1 + (-1) produces +0.0
        neg_zero = 0x80000000
        self.assertEqual(codec.finalize(codec.reduce([neg_zero, neg_zero])), neg_zero)
        self.assertEqual(codec.finalize(codec.reduce([one, one ^ 0x80000000])), 0)

        # Packed 294-bit wire roundtrip fits strictly in 2^294 (37 bytes)
        self.assertEqual(len(st_a), 37)
        self.assertLess(int.from_bytes(st_a, "little"), 1 << 294)
        self.assertEqual(codec.pack(codec.unpack(st_a)), st_a)

        # 293-bit two-sender equal-split codec (exact N = 32,768 leaves per sender, value < 2^293)
        eq = jai.Binary32EqualSplit293Codec()
        n_half = 32768
        left_msg = eq.send([flt_max, one] + [0] * (n_half - 2))
        right_msg = eq.send([neg_flt_max, tiny] + [0] * (n_half - 2))
        self.assertLess(int.from_bytes(left_msg, "little"), 1 << 293)
        self.assertLess(int.from_bytes(right_msg, "little"), 1 << 293)
        self.assertEqual(eq.receive(left_msg, right_msg), res_a)


if __name__ == "__main__":
    unittest.main()
