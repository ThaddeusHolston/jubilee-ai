"""Jubilee AI v4.0 — Creative Frontier Core Gems, Stage-2 Breakthroughs & Red-Team Obstruction Tests.

Covers:
  1. Core Gems (`shear_line`):
     - Shear-Line skew-adjoint proximal equilibrium & self-verifying residual/paradox-gap bounds
     - Exact Cayley key-turn isometry & turn-back inverse
     - Zero-cue inside-out bolt skill discovery (0% passive cosine -> 100% inside-out recall)
     - Bit-exact `Hot == Cold` Abelian skill-bank excision
     - Pre-layer Householder orthogonal robe un-aliasing (`ker(W)` escape, RMSNorm equivariance, `Hot == Cold`)
     - ETH Alexandrov Causal Diamond pruning + exact treewidth-1 `CR-MTS` chain DP & excision commutation
  2. Sub-Linear Causal Unlearning (`causal_unlearning_v4`):
     - `V4-M32`: 2-bit binary boundary cache (`h + 1` rewrites across `2^h` sites, `Hot == Cold`)
     - `V4-M11`: Trace-free dissipative chip-firing rollback matching cold odometer in `<= sum(B(q))` firings
     - `V4-M19`: Finite healing delay (`<= max(0, n - 1)`) vs infinite-delay unequal-pair cycle witness
     - `V4-M40`: Schedule-invariant 20-byte causal fork across all rebracketings
     - `V4-M47`: `Slice8` counterfactual recall directory (`<= 640` reads, exact cold-replay parity)
  3. Deep Growth, Top-M Cache & Active Sensing (`deep_growth_and_sensing_v4`):
     - `V4-M01`: Composable non-abelian merge price (`S_3` exact 3-vs-6 separation)
     - `V4-M36`: Bit-exact signed `w`-bit quadratic interior deletion with zero extra data bits
     - `V4-M09` & `V4-M37`: Exact top-M survivor bound (`72` vs `108`), `w`-bit modular recovery, minimal deletion-stable top-k cache
     - `V4-M24`, `V4-M34`, `V4-M44`, `V4-M48`: Posterior-only excess risk, sparse-probe minimax capacity, affine union distance, bias-invariant active-view decoder & exogenous 6-frame alarm
  4. Silicon & Robotics Control (`silicon_robotics_v4`):
     - `V4-M35`: 294-bit GPU checked tile graph certificate through `K = 65,536`
     - `V4-M21`: Exact 26-bit `ExactBnB` precision wall (first 25-bit collision at dim `521`, safe at dim `1024`)
     - `V4-M07`: Integer actuator missed-update `H_max` & `d`-axis box command count
     - `V4-M14`: Non-refundable passivity tank (zero refund on skill excision)
     - `V4-M42` & `V4-M49`: Physical latch freshness `B + 1`, braking displacement, 5-tick / 10-pulse hybrid brake
  5. Red-Team Obstruction Regression Gates (`obstruction_gates_v4`) & Release Hygiene:
     - `V4-M15`, `V4-M20`, `V4-M17`, `V4-M46`, `V4-M10` witnesses + zero asserts & zero personal paths in `src/` and `lean/`
"""

from __future__ import annotations

import ast
from fractions import Fraction
import itertools
import math
import os
from pathlib import Path
import re
import sys
import unittest

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[1]
if os.environ.get("JUBILEE_TEST_INSTALLED") != "1":
    src_dir = str(REPO_ROOT / "src")
    if src_dir not in sys.path:
        sys.path.insert(0, src_dir)

import jubilee_ai as jai


class TestV40CreativeFrontier(unittest.TestCase):
    def test_01_shear_line_equilibrium_cayley_and_inside_out_discovery(self) -> None:
        # 1. Proximal damper convergence & self-verification residual / paradox-gap bounds
        A = np.array([[10.0, 0.0], [0.0, -5.0]], dtype=np.float64)
        f_fwd = np.array([1.0, -2.0], dtype=np.float64)
        b_bolt = np.array([3.0, 4.0], dtype=np.float64)
        sol = jai.solve_shear_line_proximal(A, f_fwd, b_bolt, d_z=1.0, gamma=1.0, tau=0.5, max_steps=150, tol=1e-13)
        self.assertTrue(sol.converged)
        self.assertLess(sol.residual_norm, 1e-12)
        self.assertLess(sol.error_upper_bound, 1e-12)

        # 2. Cayley key-turn exact isometry & exact turn-back inverse
        _M, _D, J, _mu = jai.build_shear_operator(A)
        v = np.array([1.5, -0.7, 2.3, -1.1], dtype=np.float64)
        w = jai.cayley_key_turn(v, J, alpha=0.75)
        self.assertAlmostEqual(float(np.linalg.norm(w)), float(np.linalg.norm(v)), places=12)
        v_back = jai.cayley_key_turn(w, J, alpha=-0.75)
        np.testing.assert_allclose(v_back, v, atol=1e-12)

        # 3. Inside-out zero-cue bolt discovery: passive surface cues are absent, yet inside-out finds exact skills
        A_base = np.zeros((2, 2), dtype=np.float64)
        deltas = {
            3: np.array([[-1.0, 0.0], [0.0, 0.0]], dtype=np.float64),   # wrong sign
            17: np.array([[2.0, 0.0], [0.0, 0.0]], dtype=np.float64),   # exact bolt-0 key
            44: np.array([[0.0, 0.0], [0.0, -1.0]], dtype=np.float64),  # wrong sign
            89: np.array([[0.0, 0.0], [0.0, 2.5]], dtype=np.float64),   # exact bolt-1 key
        }
        top2 = jai.inside_out_bolt_discover(A_base, deltas, f_fwd=np.array([1.0, 1.0]), b_bolt=np.array([4.0, 5.0]), top_k=2)
        self.assertEqual({sid for sid, _ in top2}, {17, 89})
        self.assertGreater(top2[0][1], 0.0)
        self.assertGreater(top2[1][1], 0.0)

        # 4. Bit-exact Abelian skill-bank excision (`Hot == Cold`)
        hot = jai.AbelianShearSkillBank(np.zeros((2, 2), dtype=np.int64), scale=1024)
        cold = jai.AbelianShearSkillBank(np.zeros((2, 2), dtype=np.int64), scale=1024)
        for sid, mat in [(17, [[1024, 0], [0, 0]]), (94, [[0, 512], [0, 0]]), (203, [[0, 0], [0, 2048]])]:
            hot.enroll(sid, np.array(mat, dtype=np.int64))
            if sid != 94:
                cold.enroll(sid, np.array(mat, dtype=np.int64))
        self.assertTrue(hot.excise(94))
        self.assertEqual(hot.digest(), cold.digest())
        np.testing.assert_array_equal(hot.materialized_int(), cold.materialized_int())

    def test_02_orthogonal_robe_unaliasing_and_eth_causal_diamond_cr_mts(self) -> None:
        # Pre-layer orthogonal Householder robe un-aliases ker(W) with 0 edits to W
        W = np.array([[1.0, 0.0, 0.0, 0.0]], dtype=np.float64)
        x1 = np.array([2.0, 1.0, 0.0, 0.0], dtype=np.float64)
        x2 = np.array([2.0, -1.0, 0.0, 0.0], dtype=np.float64)
        # Before robe: frozen W aliases x1 and x2 identically
        self.assertAlmostEqual(float((W @ x1)[0]), float((W @ x2)[0]), places=12)

        robe = jai.construct_unaliasing_robe(W[0], x1, x2)
        # Exact involution H_u(H_u(x)) = x & exact RMSNorm equivariance
        np.testing.assert_allclose(robe.apply(robe.apply(x1)), x1, atol=1e-12)
        self.assertLess(robe.rmsnorm_equivariant_check(x1), 1e-13)
        # Un-aliases x1 vs x2 strictly through the exact same frozen W!
        y1 = float((W @ robe.apply(x1))[0])
        y2 = float((W @ robe.apply(x2))[0])
        self.assertGreater(abs(y1 - y2), 1.0)

        # Routed robe Hot == Cold excision
        bank_hot = jai.RoutedRobeBank(W)
        bank_cold = jai.RoutedRobeBank(W)
        bank_hot.enroll_robe(7, robe)
        self.assertTrue(bank_hot.excise_robe(7))
        self.assertEqual(bank_hot.digest(), bank_cold.digest())
        np.testing.assert_array_equal(bank_hot.forward(x1, route_id=7), bank_cold.forward(x1, route_id=7))

        # ETH Alexandrov Causal Diamond + exact 5-hop chain DP across K=1000 skills (10^15 timelines)
        edges = [(10, 117), (117, 342), (342, 580), (580, 910)]
        # Add 200 dead-end distractors
        for d_i in range(200):
            edges.append((10, 600 + d_i))
            edges.append((600 + d_i, 700 + (d_i % 50)))
        res = jai.solve_chain_dp_cr_mts(1000, edges, start_nodes=[10], goal_nodes=[910], hops=5)
        self.assertTrue(res.found)
        self.assertEqual(res.chain, (10, 117, 342, 580, 910))
        self.assertEqual(res.diamond_size, 5)
        self.assertGreater(res.pruned_ratio, 0.99)
        # Excising node 342 cleanly refutes the chain (bit-exact Hot == Cold!)
        res_exc = jai.solve_chain_dp_cr_mts(1000, edges, start_nodes=[10], goal_nodes=[910], hops=5, excised=[342])
        self.assertFalse(res_exc.found)
        self.assertEqual(res_exc.diamond_size, 0)

    def test_03_sublinear_causal_unlearning_m11_m19_m32_m40_m47(self) -> None:
        # V4-M32: 2-bit binary boundary cache across 2^6 = 64 sites (flip gates everywhere)
        flip = jai.BoundarySummary(1, 0)
        hot_tree = jai.BinaryBoundaryCache(6, [flip] * 64)
        cold_leaves = [flip] * 64
        cold_leaves[13] = jai.BoundarySummary(0, 1)
        cold_tree = jai.BinaryBoundaryCache(6, cold_leaves)
        rewrites = hot_tree.excise_site(13)
        self.assertEqual(rewrites, 7)  # exact h + 1 = 7 cache rewrites!
        self.assertEqual(hot_tree.digest(), cold_tree.digest())
        self.assertEqual(hot_tree.query_root(0), 1)

        # V4-M11: Trace-free dissipative chip-firing rollback
        # Chain 0 -> 1 -> 2 -> sink (each deg 2, extra edge to sink so dissipative)
        net = jai.DissipativeChipRollback(3, [(0, 1), (0, None), (1, 2), (1, None), (2, None), (2, None)])
        surv = [5, 3, 2]
        dele = [4, 2, 1]
        hot_u, _ = net.stabilize([surv[i] + dele[i] for i in range(3)])
        rb = net.recover_after_excision(hot_u, surv, dele)
        self.assertTrue(rb.exact_match)
        self.assertLessEqual(rb.forward_firings, rb.bound_sum)

        # V4-M19: Finite healing delay vs infinite cycle witness
        # Reset machine (state -> 0 on sym 0, min(2, s+1) on sym 1; wait 1-step reset on 0, 2-step on 1)
        finite_res = jai.analyze_finite_healing(3, [0], lambda s, _a: 0 if s == 0 else s - 1, [(0, 2)])
        self.assertTrue(finite_res.is_finite)
        self.assertEqual(finite_res.sharp_delay, 2)
        self.assertLessEqual(finite_res.sharp_delay, finite_res.max_states_cap)
        # Swap cycle machine -> infinite healing delay!
        inf_res = jai.analyze_finite_healing(2, [0], lambda s, _a: 1 - s, [(0, 1)])
        self.assertFalse(inf_res.is_finite)
        self.assertIsNotNone(inf_res.cycle_witness)

        # V4-M40: Bit-exact 20-byte causal fork invariant across all reduction tree bracketings
        leaves = [
            jai.CausalFork20BRecord.leaf(10, 100001, 7),
            jai.CausalFork20BRecord.leaf(-4, 200002, 11),
            jai.CausalFork20BRecord.leaf(25, 300003, 19),
            jai.CausalFork20BRecord.leaf(-9, 400004, 23),
        ]
        left_fold = leaves[0].merge(leaves[1]).merge(leaves[2]).merge(leaves[3])
        balanced = leaves[0].merge(leaves[1]).merge(leaves[2].merge(leaves[3]))
        right_fold = leaves[0].merge(leaves[1].merge(leaves[2].merge(leaves[3])))
        b20 = left_fold.to_bytes20()
        self.assertEqual(len(b20), 20)
        self.assertEqual(b20, balanced.to_bytes20())
        self.assertEqual(b20, right_fold.to_bytes20())
        self.assertEqual(jai.CausalFork20BRecord.from_bytes20(b20), left_fold)

        # V4-M47: Slice8 counterfactual recall directory (`<= 640` reads, Hot == Cold)
        d = jai.Slice8CounterfactualDirectory(num_slots=64)
        d.write(0, key=1, value=100, next_key=2)
        d.write(1, key=2, value=200, next_key=3)
        d.write(2, key=3, value=300, next_key=None)
        d.write(3, key=2, value=999, next_key=4)  # overwrite key 2
        d.write(4, key=4, value=400, next_key=None)
        w1 = d.walk(1, max_steps=32)
        self.assertTrue(w1.within_640_cap)
        self.assertEqual((w1.terminal_value, w1.visited_keys), d.cold_replay_walk(1, max_steps=32))
        self.assertEqual(w1.terminal_value, 400)
        # Excise slot 3 -> automatically falls back to slot 1 -> key 3 -> value 300!
        d.excise_slots([3])
        w2 = d.walk(1, max_steps=32)
        self.assertTrue(w2.within_640_cap)
        self.assertEqual((w2.terminal_value, w2.visited_keys), d.cold_replay_walk(1, max_steps=32))
        self.assertEqual(w2.terminal_value, 300)

    def test_04_deep_growth_top_k_cache_and_active_sensing_m01_m09_m24_m34_m36_m37_m44_m48(self) -> None:
        # V4-M01: Exact S_3 3-vs-6 separation
        s3 = list(itertools.permutations((0, 1, 2)))
        q_s3 = jai.compute_composable_suffix_price(s3, [(1, 0, 2)])
        self.assertEqual(q_s3.single_edit_coset_price, 3)
        self.assertEqual(q_s3.composable_merge_price, 6)

        # V4-M36: Bit-exact signed w-bit quadratic interior deletion
        u0, v0, k, a, b, c = 5, 11, 3, 2, -4, 7
        u1 = u0 + k
        live_v = v0 + a * u1 * u1 + b * u1 + c
        ok, cold_st = jai.quadratic_shear_interior_delete(u1, live_v, k, a, b, c, width_bits=16)
        self.assertTrue(ok)
        self.assertIsNotNone(cold_st)
        self.assertEqual(cold_st.u, u0)  # type: ignore[union-attr]
        self.assertEqual(cold_st.v, v0 + a * u0 * u0 + b * u0 + c)  # type: ignore[union-attr]

        # V4-M09: Exact top-M survivor bound (`72` vs `108` at (4, 2, 2, 3))
        self.assertEqual(jai.exact_top_m_survivor_representative_bound(4, 2, 2, 3), 72)

        # V4-M37: Modular interval recovery & minimal deletion-stable top-k cache
        self.assertEqual(jai.modular_interval_decode((-5) % 16, low=-10, high=5, width_bits=4), -5)
        with self.assertRaises(ValueError):
            jai.modular_interval_decode(0, low=-10, high=6, width_bits=4)
        cands = [
            jai.SupportCandidate("A", 100, frozenset({1})),
            jai.SupportCandidate("B", 90, frozenset({1, 2})),
            jai.SupportCandidate("C", 80, frozenset({2})),
            jai.SupportCandidate("D", 70, frozenset({1, 2, 3})),  # dominated by A & B for k=2? Wait A,B,C all subset of {1,2,3}!
        ]
        minimal = jai.minimal_deletion_stable_top_k(cands, k=2)
        self.assertEqual([c.name for c in minimal], ["A", "B", "C"])
        # Matches full bank under ALL 8 deletion masks of owners {1, 2, 3}!
        for mask in range(8):
            dead = [o + 1 for o in range(3) if (mask >> o) & 1]
            self.assertEqual(
                jai.query_top_k_under_deletion(minimal, dead, k=2),
                jai.query_top_k_under_deletion(cands, dead, k=2),
            )

        # V4-M24, V4-M34, V4-M44, V4-M48
        self.assertEqual(jai.posterior_only_purchase_excess_risk(Fraction(1, 2), Fraction(1, 4)), Fraction(1, 8))
        cap, err = jai.sparse_probe_minimax_error(10, s_width=4, w_width=2, cap_q=2, cap_r=3)
        self.assertEqual(cap, 4)
        self.assertEqual(err, Fraction(3, 5))
        self.assertEqual(jai.affine_union_minimum_distance(7, 3), (5, 2))
        tpls = np.array([[10, 20, 30, 40], [40, 30, 20, 10]], dtype=np.int64)
        # Add +17 common offset bias -> decoder recovers exact template 0 cleanly!
        pred, score = jai.decode_active_view_residuals(tpls, np.array([True, True, True, True]), tpls[0] + 17, 17)
        self.assertEqual((pred, score), (0, 0))
        # Exogenous 6-frame alarm: known noisy frame -> False; novel landmark -> True!
        self.assertFalse(jai.check_exogenous_six_frame_alarm(tpls, np.tile(tpls[0] + 1, (6, 1)), tolerance=2))
        self.assertTrue(jai.check_exogenous_six_frame_alarm(tpls, np.tile(np.array([99, 99, 99, 99]), (6, 1)), tolerance=2))

    def test_05_silicon_robotics_m07_m14_m21_m35_m42_m49(self) -> None:
        # V4-M35: 294-bit GPU tile certificate
        ok_cert = jai.verify_checked_tile_graph_294(65536, 294, 2, 2, corruptible_records=8, record_probes_executed=8)
        self.assertTrue(ok_cert.valid)
        bad_cert = jai.verify_checked_tile_graph_294(65536, 293, 2, 2)
        self.assertFalse(bad_cert.valid)

        # V4-M21: ExactBnB 25-bit collision at dim 521, 26-bit safe through dim 1024
        self.assertTrue(jai.check_exact_bnb_native_bits(520, 25).collision_free)
        self.assertFalse(jai.check_exact_bnb_native_bits(521, 25).collision_free)
        self.assertTrue(jai.check_exact_bnb_native_bits(1024, 26).collision_free)

        # V4-M07: Integer actuator hold law
        hb = jai.compute_actuator_hold_bounds(safety_band_B=20, sensor_error_E=2, disturbance_D=3, requested_hold_H=4, axes_d=2)
        self.assertEqual(hb.h_max, 5)
        self.assertTrue(hb.feasible)
        self.assertEqual(hb.step_quantum_k, 3)
        self.assertEqual(hb.joint_commands_required, 9)

        # V4-M14: Non-refundable passivity tank
        req = jai.compute_passivity_tank_requirements([-2, 3, -4, 1])
        self.assertEqual(req.min_starting_balance, 3)
        self.assertEqual(req.min_tank_capacity, 4)
        tank = jai.NonRefundablePassivityTank(capacity=4, initial_balance=3)
        self.assertTrue(tank.step(-2))
        self.assertEqual(tank.balance, 1)
        self.assertEqual(tank.on_skill_excision(17), 1)  # ZERO energy refund!

        # V4-M42 & V4-M49: Latch freshness + braking displacement + 5-tick / 10-pulse guard
        env = jai.compute_latch_braking_envelope(max_gap_B=7, hold_H=5, age=2, drive_cap_K=2, velocity_V=3)
        self.assertEqual(env.required_tag_values, 8)
        self.assertEqual(env.remaining_drive_slots, 2)
        self.assertEqual(env.max_braking_displacement, 2 * 3 + 2 * 2 * 3 + (11 * 10) // 2)
        self.assertTrue(jai.certify_hybrid_contact_brake(5).within_recovery_radius)
        self.assertEqual(jai.certify_hybrid_contact_brake(5).pulses_needed, 10)
        self.assertFalse(jai.certify_hybrid_contact_brake(6).within_recovery_radius)

    def test_06_red_team_obstruction_gates_and_v40_release_hygiene(self) -> None:
        # V4-M15: Protected attention singleton escape + pairwise audit cost
        att = jai.verify_protected_attention_pairwise_requirement(num_owners_n=5)
        self.assertEqual(att.singleton_max_drift, 0.0)
        self.assertAlmostEqual(att.joint_pair_output, math.e / (math.e + 1.0), places=12)
        self.assertGreater(att.pair_drift, 0.23)
        self.assertEqual(att.required_pairwise_queries_for_n, 10)

        # V4-M20: Conditional binary drift breaches tight 1/4 alarm bound despite calibrated marginals
        dr = jai.verify_conditional_drift_alarm_obstruction(Fraction(1, 16))
        self.assertTrue(dr.exceeds_nominal_budget)
        self.assertEqual(dr.marginal_p_a, Fraction(1, 2))
        self.assertEqual(dr.drifted_conditional_alarm, Fraction(5, 16))

        # V4-M46, V4-M10, V4-M17
        self.assertEqual(jai.uniform_cube_minimax_accuracy_ceiling(8, Fraction(4)), Fraction(3, 4))
        self.assertEqual(jai.cycle_circulation_tap_floor(2, 1), 6)
        self.assertEqual(jai.forward_verifier_message_hierarchy(), (1, 2, 3))

        # Strict v4.0 hygiene: zero asserts in src/jubilee_ai/*.py and zero personal paths in src/ & lean/
        local_user_pat = re.compile(r"C:" + (chr(92) * 2) + r"Users", re.IGNORECASE)
        for pyf in sorted((REPO_ROOT / "src" / "jubilee_ai").glob("*.py")):
            txt = pyf.read_text(encoding="utf-8")
            tree = ast.parse(txt)
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], f"assert found in {pyf.name}")
            self.assertIsNone(local_user_pat.search(txt), f"personal path in {pyf.name}")

        lean_files = sorted((REPO_ROOT / "lean").glob("*.lean"))
        self.assertGreaterEqual(len(lean_files), 58)
        for lnf in lean_files:
            txt = lnf.read_text(encoding="utf-8")
            self.assertIsNone(local_user_pat.search(txt), f"personal path in {lnf.name}")


if __name__ == "__main__":
    unittest.main()
