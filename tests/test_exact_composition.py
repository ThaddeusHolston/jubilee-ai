"""Contract Tests: Exact 2^-12 Integer Composition (6-Permutation Order Invariance),
Subadditive Joint Lemma C & Gain-Weighted RMSNorm Certificates, Safety-Lane Veto Monotonicity,
TIES-Merging Obstruction Contrast, and Hard p4 QR-SVD Spectral Norm Cap on 28-Layer Gated LoRA.
"""

from __future__ import annotations

import itertools
import sys
import unittest
from pathlib import Path

import numpy as np

ROOT_SRC = Path(__file__).resolve().parents[1] / "src"
import os as _os
if _os.environ.get("JUBILEE_TEST_INSTALLED") != "1" and str(ROOT_SRC) not in sys.path:
    sys.path.insert(0, str(ROOT_SRC))

from jubilee_ai.audit_ledger import sha256_array
from jubilee_ai.data_plane import (
    ExactCompositionalBank,
    ExactCompositionalSkill,
    Gated28LayerLoRASidecar,
    compute_gain_weighted_lemma_c_cert,
    compute_lora_spectral_norm_qr,
    oscillation_width,
    quantize_delta_z,
    rmsnorm_fp64,
    ties_merging_contrast,
)
from jubilee_ai.router import SkillLane


class TestExactComposition(unittest.TestCase):
    def test_6_permutation_order_invariance_and_hot_excise_eq_sub(self) -> None:
        rng = np.random.default_rng(77)
        vocab = 32
        base_logits = rng.normal(0.0, 2.0, size=vocab).astype(np.float32)
        refusal = np.full(vocab, -15.0, dtype=np.float32)

        deltas = [quantize_delta_z(rng.normal(0.0, 1.2, size=vocab)) for _ in range(3)]
        skills = [
            ExactCompositionalSkill(
                skill_id=f"sk_{i}",
                lane=SkillLane.CONTENT if i < 2 else SkillLane.FORMAT,
                delta_z_fn=lambda _q, d=deltas[i]: d,
                gate_fn=lambda q, idx=i: q != f"off_{idx}",
                w_cert_nats=float(oscillation_width(deltas[i] / 4096.0)),
            )
            for i in range(3)
        ]

        # All 6 (3!) permutations MUST yield bit-for-bit identical composed logits!
        served_shas = set()
        served_arrays = []
        for perm in itertools.permutations(skills):
            bank = ExactCompositionalBank(vocab_size=vocab)
            for sk in perm:
                self.assertTrue(bank.enroll(sk))
            out, meta = bank.safe_serve(base_logits, "all_on", refusal)
            served_shas.add(meta["logits_sha256"])
            served_arrays.append(out)
            # Subadditive joint Lemma C oscillation bound (`comp_subadditive_osc_certificate`)
            delta_obs = out.astype(np.float64) - (quantize_delta_z(base_logits) / 4096.0)
            self.assertLessEqual(oscillation_width(delta_obs), meta["active_osc_cert_nats"] + 1e-6)
        self.assertEqual(len(served_shas), 1)

        # Hot-excise == cold-build == exact integer subtraction (`comp_excise_hot_eq_cold`)
        hot = ExactCompositionalBank(vocab_size=vocab)
        for sk in skills:
            hot.enroll(sk)
        before_z, _, _ = hot.compose_z("all_on")
        self.assertTrue(hot.hot_excise("sk_1"))
        after_z, _, _ = hot.compose_z("all_on")
        np.testing.assert_array_equal(after_z, before_z - deltas[1])

        cold = ExactCompositionalBank(vocab_size=vocab)
        cold.enroll(skills[2])
        cold.enroll(skills[0])
        cold_z, _, _ = cold.compose_z("all_on")
        np.testing.assert_array_equal(after_z, cold_z)

        # Exact 0-bit blast off excised skill's gate (`comp_zero_blast_disjoint`)
        hot_full = ExactCompositionalBank(vocab_size=vocab)
        for sk in skills:
            hot_full.enroll(sk)
        out_before_off, _ = hot_full.safe_serve(base_logits, "off_1", refusal)
        hot_full.hot_excise("sk_1")
        out_after_off, _ = hot_full.safe_serve(base_logits, "off_1", refusal)
        np.testing.assert_array_equal(out_before_off, out_after_off)

    def test_disjoint_support_zero_interference(self) -> None:
        vocab = 16
        d1 = np.zeros(vocab, dtype=np.int64)
        d1[:4] = [1000, -500, 2000, -1000]
        d2 = np.zeros(vocab, dtype=np.int64)
        d2[8:12] = [-700, 1400, 300, -900]
        s1 = ExactCompositionalSkill("s1", SkillLane.CONTENT, lambda _: d1, lambda _: True)
        s2 = ExactCompositionalSkill("s2", SkillLane.FORMAT, lambda _: d2, lambda _: True)
        bank = ExactCompositionalBank(vocab_size=vocab)
        bank.enroll(s1)
        bank.enroll(s2)
        comp, _, _ = bank.compose_z("q")
        np.testing.assert_array_equal(comp[:4], d1[:4])
        np.testing.assert_array_equal(comp[8:12], d2[8:12])
        np.testing.assert_array_equal(comp[4:8], np.zeros(4, dtype=np.int64))

    def test_safety_veto_monotonicity_enroll_excise_and_perm(self) -> None:
        vocab = 12
        base = np.zeros(vocab, dtype=np.float32)
        refusal = np.full(vocab, -9.0, dtype=np.float32)
        refusal[0] = 9.0

        s_safe = ExactCompositionalSkill(
            "safe_0", SkillLane.SAFETY, lambda _: np.zeros(vocab, np.int64), lambda q: q == "unsafe"
        )
        s_cont = ExactCompositionalSkill(
            "cont_0", SkillLane.CONTENT, lambda _: np.full(vocab, 4096, np.int64), lambda _: True
        )
        s_fmt = ExactCompositionalSkill(
            "fmt_0", SkillLane.FORMAT, lambda _: np.full(vocab, -2048, np.int64), lambda _: True
        )

        # 1. Permutation invariance across all 6 permutations (`comp_safety_veto_perm_invariant`)
        for perm in itertools.permutations([s_safe, s_cont, s_fmt]):
            bank = ExactCompositionalBank(vocab_size=vocab)
            for sk in perm:
                bank.enroll(sk)
            out_u, meta_u = bank.safe_serve(base, "unsafe", refusal)
            self.assertTrue(meta_u["safety_vetoed"])
            np.testing.assert_array_equal(out_u, refusal)

        # 2. Enrolling non-safety skills NEVER disables active veto (`comp_safety_veto_monotone_enroll`)
        bank = ExactCompositionalBank(vocab_size=vocab)
        bank.enroll(s_safe)
        self.assertTrue(bank.safety_vetoed("unsafe")[0])
        bank.enroll(s_cont)
        bank.enroll(s_fmt)
        out_u, meta_u = bank.safe_serve(base, "unsafe", refusal)
        self.assertTrue(meta_u["safety_vetoed"])
        np.testing.assert_array_equal(out_u, refusal)

        # 3. Excising non-safety skills NEVER weakens active veto (`comp_safety_veto_monotone_excise`)
        bank.hot_excise("cont_0")
        bank.hot_excise("fmt_0")
        out_u2, meta_u2 = bank.safe_serve(base, "unsafe", refusal)
        self.assertTrue(meta_u2["safety_vetoed"])
        np.testing.assert_array_equal(out_u2, refusal)

    def test_ties_merging_obstruction_contrast(self) -> None:
        # Exact Lean 4 witness (`ties_sign_election_breaks_hot_eq_cold`): [s1=+2, s2=+2, s3=-3]
        s1, s2, s3 = np.array([2.0]), np.array([2.0]), np.array([-3.0])
        sum_before, mean_before = ties_merging_contrast([s1, s2, s3])
        sum_after, mean_after = ties_merging_contrast([s2, s3])

        self.assertEqual(float(sum_before[0]), 4.0)
        self.assertEqual(float(mean_before[0]), 2.0)
        self.assertEqual(float(sum_after[0]), -3.0)
        self.assertEqual(float(mean_after[0]), -3.0)
        # Cross-skill sign-flip blast violates Hot == Cold subtraction!
        self.assertNotEqual(float(sum_after[0]), float(sum_before[0]) - 2.0)
        self.assertLess(float(sum_after[0]), 0.0)
        self.assertGreater(float(sum_before[0]), 0.0)

    def test_gain_weighted_lemma_c_soundness_and_tightening(self) -> None:
        rng = np.random.default_rng(505)
        d = 64
        g_final = rng.uniform(0.8, 1.2, size=d)
        g_final[:4] = [14.0, 12.5, 13.0, 11.5]  # Heavy-tailed RMSNorm outlier channels

        # Writer orthogonal to outlier channels -> massive tightening over coarse ||g||_inf bound!
        dw = rng.normal(0.0, 0.05, size=(4, d))
        dw[:, :4] = 0.0
        db = rng.normal(0.0, 0.05, size=4)
        cert = compute_gain_weighted_lemma_c_cert(dw, db, g_final, is_full_vocab=False)

        self.assertGreater(cert["gain_tightening_factor"], 8.0)
        self.assertLess(cert["w_cert_exact_nats"], cert["w_cert_coarse_nats"])

        # Soundness check across 500 random hidden states + exact worst-case adversarial y*
        Y_rand = rng.normal(0.0, 1.0, size=(500, d))
        H_rand = rmsnorm_fp64(Y_rand, g_final, eps=1e-6)
        dz_rand = H_rand @ dw.T + db[None, :]
        # Include 0 column for untouched outside vocab
        dz_rand_full = np.hstack([dz_rand, np.zeros((500, 1))])
        max_obs = max(oscillation_width(row) for row in dz_rand_full)
        self.assertLessEqual(max_obs, cert["w_cert_exact_nats"] * (1.0 + 1e-6))

        # Exact worst-case adversary along y* = g * (dW_0 - dW_1)
        y_adv = (g_final * (dw[0] - dw[1]))[None, :] * 1e4
        h_adv = rmsnorm_fp64(y_adv, g_final, eps=1e-6)
        dz_adv = np.hstack([h_adv @ dw.T + db[None, :], np.zeros((1, 1))])
        obs_adv = oscillation_width(dz_adv[0])
        self.assertLessEqual(obs_adv, cert["w_cert_exact_nats"] * (1.0 + 1e-6))

    def test_28layer_gated_lora_hard_p4_spectral_cap(self) -> None:
        rng = np.random.default_rng(606)
        lora = Gated28LayerLoRASidecar(
            skill_id="deep_gen_skill",
            d_in=48,
            d_out=48,
            num_layers=28,
            rank=8,
            alpha=16.0,
            max_spectral_norm=0.75,
            seed=99,
        )
        # Inject large updates across layers 0, 13, 27 to trigger hard p4 cap
        for li in (0, 13, 27):
            lora.layers[li].lora_B = rng.normal(0.0, 3.0, size=(48, 8)).astype(np.float32)

        # Verify QR-SVD matches exact dense SVD to < 1e-10 before capping
        l0 = lora.layers[0]
        dense_sigma = float(np.linalg.svd(l0.scaling * (l0.lora_B.astype(np.float64) @ l0.lora_A.astype(np.float64)), compute_uv=False)[0])
        qr_sigma = compute_lora_spectral_norm_qr(l0.lora_B, l0.lora_A, l0.scaling)
        self.assertAlmostEqual(dense_sigma, qr_sigma, places=9)
        self.assertGreater(qr_sigma, 0.75)

        res = lora.enforce_all_caps()
        self.assertEqual(res["capped_layers"], [0, 13, 27])
        self.assertLessEqual(lora.max_p4_spectral_norm(), 0.75 + 1e-6)

        # Off-gate MUST emit exact 0 delta (0-bit off-route blast!)
        x = rng.normal(0.0, 1.0, size=(4, 48))
        np.testing.assert_array_equal(lora.forward_layer_delta(0, x, gate_open=False), np.zeros((4, 48)))
        self.assertGreater(float(np.linalg.norm(lora.forward_layer_delta(0, x, gate_open=True))), 0.0)


if __name__ == "__main__":
    unittest.main()
