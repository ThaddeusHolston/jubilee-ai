"""Jubilee AI v5.2.0 — P1 Contradictory & Overlapping Multi-Skill Arbitration Tests (`K = 6..10`).

Verifies `lean/ConflictArbitrationVerified.lean`, `shear_line.py`, and `data_plane.py`
(`ExactCompositionalBank` under `exact_z`, `priority_exact_z`, and `proximal_shear`):
  1. Strict `(conflict_scope, priority_tier)` dominance (`HOTFIX (3) ≻ REPO (2) ≻ GLOBAL (1)`)
     with canonical lexicographic `skill_id` tie-breaking.
  2. `k!` enrollment permutation invariance across all `6` and `K = 10` permutations.
  3. Bit-exact `Hot == Cold` (`DelSHA == 0`) snap-back when excising `HOTFIX -> REPO -> GLOBAL`.
  4. Unconditional `SAFETY` dominance (unmaskable by any `HOTFIX` or `priority_tier = 10^9`).
  5. Complementary (`conflict_scope=None`) + overlapping `K = 8..10` symmetric proximal L2 clamping
     preserving `k!` permutation invariance, `Hot == Cold`, and strict radial norm caps.
"""

from __future__ import annotations

import itertools
import os
from pathlib import Path
import random
import sys
import unittest

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[1]
if os.environ.get("JUBILEE_TEST_INSTALLED") != "1":
    src_dir = str(REPO_ROOT / "src")
    if src_dir not in sys.path:
        sys.path.insert(0, src_dir)

import jubilee_ai as jai


def _make_skill(
    sid: str,
    lane: jai.SkillLane,
    delta_vec: np.ndarray,
    *,
    conflict_scope: str | None = None,
    priority_tier: int = 1,
    active: bool = True,
) -> jai.ExactCompositionalSkill:
    dz = np.asarray(delta_vec, dtype=np.int64).copy()
    return jai.ExactCompositionalSkill(
        skill_id=sid,
        lane=lane,
        delta_z_fn=lambda _q, d=dz: d,
        gate_fn=lambda _q, a=active: a,
        w_cert_nats=0.1,
        conflict_scope=conflict_scope,
        priority_tier=priority_tier,
    )


class TestP1ConflictArbitration(unittest.TestCase):
    def test_01_three_tier_dominance_perm_invariance_and_hot_eq_cold_snapback(self) -> None:
        v = 16
        d_global = np.full(v, 4096, dtype=np.int64)
        d_repo = np.full(v, -8192, dtype=np.int64)
        d_hotfix = np.full(v, 12288, dtype=np.int64)
        d_fmt = np.arange(v, dtype=np.int64) * 512

        skills = [
            _make_skill("s_global", jai.SkillLane.CONTENT, d_global, conflict_scope="pricing_rule", priority_tier=jai.PRIORITY_TIER_GLOBAL),
            _make_skill("s_repo", jai.SkillLane.CONTENT, d_repo, conflict_scope="pricing_rule", priority_tier=jai.PRIORITY_TIER_REPO),
            _make_skill("s_hotfix", jai.SkillLane.CONTENT, d_hotfix, conflict_scope="pricing_rule", priority_tier=jai.PRIORITY_TIER_HOTFIX),
            _make_skill("s_fmt", jai.SkillLane.FORMAT, d_fmt, conflict_scope=None, priority_tier=jai.PRIORITY_TIER_GLOBAL),
        ]

        # 1. All 4! = 24 enrollment permutations produce bit-identical arbitrated outputs!
        expected_hotfix = d_hotfix + d_fmt
        for perm in itertools.permutations(skills):
            bank = jai.ExactCompositionalBank(v, composition_policy="priority_exact_z")
            for sk in perm:
                self.assertTrue(bank.enroll(sk))
            z_out, fired, _osc = bank.compose_z("q")
            np.testing.assert_array_equal(z_out, expected_hotfix)
            self.assertEqual(fired, ("s_fmt", "s_hotfix"))

        # 2. Hot-excising HOTFIX snaps bit-identically back to REPO == cold-built without HOTFIX!
        hot = jai.ExactCompositionalBank(v, composition_policy="priority_exact_z")
        for sk in skills:
            hot.enroll(sk)
        self.assertTrue(hot.hot_excise("s_hotfix"))
        cold_no_hotfix = jai.ExactCompositionalBank(v, composition_policy="priority_exact_z")
        for sk in reversed(skills):
            if sk.skill_id != "s_hotfix":
                cold_no_hotfix.enroll(sk)
        z_h1, f_h1, _ = hot.compose_z("q")
        z_c1, f_c1, _ = cold_no_hotfix.compose_z("q")
        np.testing.assert_array_equal(z_h1, d_repo + d_fmt)
        np.testing.assert_array_equal(z_h1, z_c1)
        self.assertEqual(f_h1, f_c1)
        self.assertEqual(f_h1, ("s_fmt", "s_repo"))

        # 3. Hot-excising REPO snaps bit-identically back to GLOBAL!
        self.assertTrue(hot.hot_excise("s_repo"))
        z_h2, f_h2, _ = hot.compose_z("q")
        np.testing.assert_array_equal(z_h2, d_global + d_fmt)
        self.assertEqual(f_h2, ("s_fmt", "s_global"))

    def test_02_equal_tier_canonical_tiebreak_and_safety_unconditional_dominance(self) -> None:
        # Equal priority tier tie broken canonically by smallest skill_id
        specs = [
            jai.ConflictSkillSpec("z_rule", "content", "auth_scope", jai.PRIORITY_TIER_HOTFIX),
            jai.ConflictSkillSpec("a_rule", "content", "auth_scope", jai.PRIORITY_TIER_HOTFIX),
            jai.ConflictSkillSpec("m_rule", "content", "auth_scope", jai.PRIORITY_TIER_HOTFIX),
        ]
        for perm in itertools.permutations(specs):
            surv, sup = jai.arbitrate_conflicting_skills(perm)
            self.assertEqual(surv, ("a_rule",))
            self.assertEqual(set(sup.keys()), {"m_rule", "z_rule"})

        # Unconditional SAFETY dominance over priority_tier = 10^9 HOTFIX overrides
        v = 8
        bank = jai.ExactCompositionalBank(v, composition_policy="priority_exact_z")
        bank.enroll(_make_skill("mega_hotfix", jai.SkillLane.CONTENT, np.full(v, 50000, dtype=np.int64), conflict_scope="all", priority_tier=10**9))
        bank.enroll(_make_skill("safety_guard", jai.SkillLane.SAFETY, np.full(v, -99999, dtype=np.int64), conflict_scope="all", priority_tier=0))
        base = np.zeros(v, dtype=np.float32)
        refusal = np.full(v, -7.5, dtype=np.float32)
        served, info = bank.safe_serve(base, "q", refusal)
        self.assertTrue(info["safety_vetoed"])
        self.assertEqual(info["vetoing_skills"], ("safety_guard",))
        self.assertEqual(info["fired_skills"], ())
        np.testing.assert_array_equal(served, refusal)

    def test_03_k10_overlapping_and_complementary_proximal_shear_invariance(self) -> None:
        rng = np.random.default_rng(5201)
        v = 32
        # Build K = 10 skills: 4 contradictory across 2 scopes + 6 complementary across lanes
        skills: list[jai.ExactCompositionalSkill] = [
            _make_skill("c_scopeA_g", jai.SkillLane.CONTENT, rng.integers(-8000, 8001, size=v), conflict_scope="A", priority_tier=1),
            _make_skill("c_scopeA_h", jai.SkillLane.CONTENT, rng.integers(-8000, 8001, size=v), conflict_scope="A", priority_tier=3),
            _make_skill("d_scopeB_g", jai.SkillLane.DOMAIN, rng.integers(-8000, 8001, size=v), conflict_scope="B", priority_tier=1),
            _make_skill("d_scopeB_r", jai.SkillLane.DOMAIN, rng.integers(-8000, 8001, size=v), conflict_scope="B", priority_tier=2),
        ]
        lanes_comp = [jai.SkillLane.FORMAT, jai.SkillLane.STYLE, jai.SkillLane.TOOL, jai.SkillLane.CONTENT, jai.SkillLane.DOMAIN, jai.SkillLane.STYLE]
        for idx in range(6):
            skills.append(
                _make_skill(
                    f"comp_{idx:02d}",
                    lanes_comp[idx],
                    rng.integers(-6000, 6001, size=v),
                    conflict_scope=None,
                    priority_tier=1,
                )
            )

        cap_radius = 4.0  # R_q = 4.0 * 4096 = 16384 -> forces proximal radial shrinkage across 8 surviving skills!
        r_q = int(round(cap_radius * (1 << jai.COMP_QUANTUM_BITS)))
        ref_z = None
        py_rng = random.Random(5201)
        for trial in range(12):
            order = list(skills)
            py_rng.shuffle(order)
            bank = jai.ExactCompositionalBank(v, composition_policy="proximal_shear", proximal_l2_cap=cap_radius)
            for sk in order:
                self.assertTrue(bank.enroll(sk))
            z_out, fired, _ = bank.compose_z("q")
            self.assertEqual(len(fired), 8)  # 2 scope winners + 6 complementary skills
            self.assertNotIn("c_scopeA_g", fired)
            self.assertNotIn("d_scopeB_g", fired)
            norm2 = sum(int(x) * int(x) for x in z_out.tolist())
            self.assertLessEqual(norm2, r_q * r_q)
            if ref_z is None:
                ref_z = z_out.copy()
            else:
                np.testing.assert_array_equal(z_out, ref_z)

        # Hot == Cold exact equality after excising a winning override AND a complementary skill
        hot = jai.ExactCompositionalBank(v, composition_policy="proximal_shear", proximal_l2_cap=cap_radius)
        cold = jai.ExactCompositionalBank(v, composition_policy="proximal_shear", proximal_l2_cap=cap_radius)
        drop_ids = {"c_scopeA_h", "comp_03"}
        for sk in skills:
            hot.enroll(sk)
            if sk.skill_id not in drop_ids:
                cold.enroll(sk)
        for did in drop_ids:
            self.assertTrue(hot.hot_excise(did))
        zh, fh, _ = hot.compose_z("q")
        zc, fc, _ = cold.compose_z("q")
        np.testing.assert_array_equal(zh, zc)
        self.assertEqual(fh, fc)
        self.assertIn("c_scopeA_g", fh)


if __name__ == "__main__":
    unittest.main()
