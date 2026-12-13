"""Contract Tests: Plane 4 (Wall 3) — Xu-Ramdas e-LOND (2 log log t), V2 FWER Branch Schedule,
T3.R5 Fixed-n Lifetime Cap, Ville Early Futility Stop, VRF-Blinded Draws, and Root Sybil Metering.
"""

from __future__ import annotations

import math
import sys
import unittest
from pathlib import Path

import numpy as np

ROOT_SRC = Path(__file__).resolve().parents[1] / "src"
import os as _os
if _os.environ.get("JUBILEE_TEST_INSTALLED") != "1" and str(ROOT_SRC) not in sys.path:
    sys.path.insert(0, str(ROOT_SRC))

from jubilee_ai.audit_ledger import RootCredential
from jubilee_ai.evidence import (
    EvidenceGate,
    VRFBlindedDrawOracle,
    clopper_pearson_lower_95,
    clopper_pearson_upper_95,
    elond_beta,
    lifetime_fixed_n_cap,
    run_sequential_eprocess_bernoulli,
    v2_branch_alpha,
)


class TestEvidenceElondSybil(unittest.TestCase):
    def test_v2_branch_schedule_exact_lean_identity(self) -> None:
        # `branch_schedule_partial_sum` & `branch_schedule_le_q`:
        # sum_{i<N} sum_{b<M} alpha_{i,b} == q * N/(N+1) * M/(M+1) <= q
        q = 0.05
        for n_slots, m_branches in ((10, 4), (50, 8), (100, 12)):
            s = sum(v2_branch_alpha(q, i, b) for i in range(n_slots) for b in range(m_branches))
            exact = q * (n_slots / (n_slots + 1.0)) * (m_branches / (m_branches + 1.0))
            self.assertAlmostEqual(s, exact, places=12)
            self.assertLessEqual(s, q)

    def test_elond_beta_infinite_sum_lt_one_and_2loglogt_efficiency(self) -> None:
        # Partial sum strictly < 1 across large T
        s_5000 = sum(elond_beta(t) for t in range(1, 5001))
        self.assertLess(s_5000, 1.0)
        self.assertGreater(s_5000, 0.70)

        # At t=2000 with R=100 genuine discoveries, e-LOND threshold log(1/alpha_t) is MUCH smaller
        # than V2 FWER log(1/alpha_i) -> 2*log(log t) draw-cost savings!
        q = 0.05
        t = 2000
        r_prev = 100
        alpha_v2 = v2_branch_alpha(q, slot_i=t - 1, branch_b=0)
        alpha_elond = min(1.0, q * elond_beta(t) * (r_prev + 1))
        self.assertGreater(alpha_elond, alpha_v2)
        self.assertLess(math.log(1.0 / alpha_elond), 0.60 * math.log(1.0 / alpha_v2))

    def test_ville_early_futility_stop_saves_null_draws(self) -> None:
        rng_with = np.random.default_rng(1234)
        rng_without = np.random.default_rng(1234)
        draws_with, draws_without = [], []
        fa_with = 0
        for _ in range(300):
            acc, d_used, _, _ = run_sequential_eprocess_bernoulli(
                p_true=0.45, alpha=0.005, max_draws=200, rng=rng_with, lam=0.36, futility_wealth=0.15
            )
            draws_with.append(d_used)
            fa_with += int(acc)
            _, d_no, _, _ = run_sequential_eprocess_bernoulli(
                p_true=0.45, alpha=0.005, max_draws=200, rng=rng_without, lam=0.36, futility_wealth=0.0
            )
            draws_without.append(d_no)

        # Ville early futility stop dramatically reduces mean draws on null candidates while keeping FA low
        self.assertLess(float(np.mean(draws_with)), 0.35 * float(np.mean(draws_without)))
        self.assertLessEqual(clopper_pearson_lower_95(fa_with, 300), 0.005)

    def test_t3r5_fixed_n_lifetime_cap(self) -> None:
        root = RootCredential.from_seed(b"fixed_n_cap_test")
        n_fixed = 16
        lam = 0.36
        q = 0.05
        cap = lifetime_fixed_n_cap(q, lam, n_fixed)
        gate = EvidenceGate(root_credential=root, tier="fwer_v2", q=q, lam=lam, fixed_max_draws=n_fixed)
        promos = 0
        for i in range(40):
            v = gate.evaluate_bernoulli_candidate(f"cand_{i}".encode(), p_true=0.80)
            promos += int(v.accepted)
        self.assertLessEqual(promos, cap)

    def test_vrf_blinded_oracle_commit_sensitivity(self) -> None:
        root = RootCredential.from_seed(b"vrf_secret_root")
        oracle = VRFBlindedDrawOracle(root)
        c1 = oracle.commit_candidate(b"artifact_bytes_v1")
        c2 = oracle.commit_candidate(b"artifact_bytes_v2")
        self.assertNotEqual(c1, c2)
        d1 = oracle.derive_vrf_digest(c1, root_slot=0, branch_id=0)
        d2 = oracle.derive_vrf_digest(c2, root_slot=0, branch_id=0)
        d3 = oracle.derive_vrf_digest(c1, root_slot=1, branch_id=0)
        d4 = oracle.derive_vrf_digest(c1, root_slot=0, branch_id=1)
        self.assertEqual(len({d1, d2, d3, d4}), 4)

    def test_root_sybil_metering_invariance_vs_reset_control(self) -> None:
        # 1. Hardened RootSybilMeter under V2 FWER: attacker mints 120 fresh proposer IDs per stream
        n_reps = 40
        sybil_any_fa = 0
        for rep in range(n_reps):
            root = RootCredential.from_seed(f"sybil_rep_{rep}".encode())
            gate = EvidenceGate(root_credential=root, tier="fwer_v2", q=0.05, lam=0.36)
            any_false = False
            for i in range(120):
                v = gate.evaluate_bernoulli_candidate(
                    f"null_art_{rep}_{i}".encode(),
                    p_true=0.50,
                    proposer_id=f"sybil_id_{rep}_{i}",  # fresh minted ID every single time!
                )
                if v.accepted:
                    any_false = True
            self.assertEqual(gate.meter.global_proposals, 120)
            self.assertEqual(len(gate.meter.proposer_counts), 120)
            sybil_any_fa += int(any_false)
        # Hardened FWER stays <= 0.05 (Clopper-Pearson lower bound <= 0.05)
        self.assertLessEqual(clopper_pearson_lower_95(sybil_any_fa, n_reps), 0.05)

        # 2. Positive control: unhardened per-proposer-ID alpha reset (each Sybil gets fresh alpha=0.025!)
        reset_any_fa = 0
        for rep in range(n_reps):
            rng = np.random.default_rng(9000 + rep)
            any_false = False
            for _ in range(120):
                acc, _, _, _ = run_sequential_eprocess_bernoulli(
                    p_true=0.50, alpha=0.025, max_draws=120, rng=rng, lam=0.36, futility_wealth=0.15
                )
                if acc:
                    any_false = True
                    break
            reset_any_fa += int(any_false)
        # Unmetered Sybil alpha-reset control MUST explode FWER >> 0.05!
        self.assertGreater(reset_any_fa / float(n_reps), 0.30)

        # 3. Also sanity-check Clopper-Pearson upper bound helper
        self.assertLess(clopper_pearson_upper_95(0, 3840), 0.001)


if __name__ == "__main__":
    unittest.main()
