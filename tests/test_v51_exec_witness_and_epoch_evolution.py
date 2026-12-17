"""Jubilee AI v5.1 — Standalone Lean SHA-256 ExecWitness Parity & V6 Consented Epoch Evolution Tests.

Pure NumPy + standard library (zero `assert` statements, `-O -B` safe, zero personal paths).
"""

from __future__ import annotations

import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[1]
if os.environ.get("JUBILEE_TEST_INSTALLED") != "1":
    src_dir = str(REPO_ROOT / "src")
    if src_dir not in sys.path:
        sys.path.insert(0, src_dir)

import jubilee_ai as jai


class TestV51ExecWitnessAndEpochEvolution(unittest.TestCase):
    def test_01_consented_epoch_xor_separation_and_h1_noninterference(self) -> None:
        X_xor = np.array([[1.0, 1.0], [-1.0, -1.0], [1.0, -1.0], [-1.0, 1.0]], dtype=np.float64)
        y_xor = np.array([0, 0, 1, 1], dtype=np.int64)

        e0 = jai.build_consented_linear_epoch(0, 2)
        e1_tainted = jai.build_consented_nonlinear_epoch(1, 2, proj_dim=2, n_rff=16, seed=11, is_exogenous=False)
        e1_clean = jai.build_consented_nonlinear_epoch(1, 2, proj_dim=2, n_rff=16, seed=11, is_exogenous=True)
        e2_clean = jai.build_consented_robe_cascade_epoch(2, e1_clean, [np.array([1.0, 2.0]), np.array([-2.0, 1.0])])

        eng = jai.ConsentedEpochEvolutionEngine(e0, 2, ridge_lambda=1e-3)
        eng.enroll_revocable_tenant("tenant_pos", X_xor[:2], y_xor[:2])
        eng.enroll_revocable_tenant("tenant_neg", X_xor[2:], y_xor[2:])

        # Epoch 0 linear ceiling on XOR: cannot solve all 4 points (<= 0.75)
        acc_e0 = float(np.mean(eng.predict(X_xor) == y_xor))
        self.assertLessEqual(acc_e0, 0.75)

        # H1 Noninterference Gate MUST reject any revocable-tainted epoch!
        with self.assertRaises(PermissionError):
            eng.promote_consented_epoch(e1_tainted)
        self.assertEqual(eng.active_epoch_id, 0)

        # Promote Consented Epoch 1 -> solves 4/4 XOR = 100%, while Epoch 0 snapshot is unchanged!
        scores_e0_before = eng.predict_scores(X_xor, epoch_id=0).copy()
        eng.promote_consented_epoch(e1_clean)
        self.assertEqual(eng.active_epoch_id, 1)
        acc_e1 = float(np.mean(eng.predict(X_xor) == y_xor))
        self.assertEqual(acc_e1, 1.0)
        np.testing.assert_array_equal(eng.predict_scores(X_xor, epoch_id=0), scores_e0_before)

        # Promote Consented Epoch 2 (Multi-Site Robe Cascade + Nonlinear) -> 100%
        eng.promote_consented_epoch(e2_clean)
        self.assertEqual(eng.active_epoch_id, 2)
        self.assertEqual(float(np.mean(eng.predict(X_xor) == y_xor)), 1.0)

        # Instant bit-exact rollback Epoch 2 -> Epoch 0
        eng.rollback_to_epoch(0)
        self.assertEqual(eng.active_epoch_id, 0)
        np.testing.assert_array_equal(eng.predict_scores(X_xor, epoch_id=0), scores_e0_before)

    def test_02_exact_delsha_zero_across_all_deletion_subsets_and_epochs(self) -> None:
        rng = np.random.default_rng(5102)
        d, c = 6, 3
        centers = np.eye(d, dtype=np.float64)[:c] * 2.5
        tenants: dict[str, tuple[np.ndarray, np.ndarray]] = {}
        for i in range(4):
            xs, ys = [], []
            for cls in range(c):
                xs.append(centers[cls][None, :] + 0.25 * rng.standard_normal((8, d)))
                ys.append(np.full(8, cls, dtype=np.int64))
            tenants[f"t_{i}"] = (np.vstack(xs), np.concatenate(ys))

        e0 = jai.build_consented_linear_epoch(0, d)
        e1 = jai.build_consented_nonlinear_epoch(1, d, proj_dim=4, n_rff=24, seed=5102)
        e2 = jai.build_consented_robe_cascade_epoch(2, e1, [rng.standard_normal(d), rng.standard_normal(d)])

        tids = sorted(tenants.keys())
        for mask in range(1, 1 << len(tids)):
            hot = jai.ConsentedEpochEvolutionEngine(e0, c)
            cold = jai.ConsentedEpochEvolutionEngine(e0, c)
            hot.promote_consented_epoch(e1)
            cold.promote_consented_epoch(e1)
            hot.promote_consented_epoch(e2)
            cold.promote_consented_epoch(e2)
            for idx, tid in enumerate(tids):
                X_t, y_t = tenants[tid]
                hot.enroll_revocable_tenant(tid, X_t, y_t)
                if not ((mask >> idx) & 1):
                    cold.enroll_revocable_tenant(tid, X_t, y_t)
            for idx, tid in enumerate(tids):
                if (mask >> idx) & 1:
                    hot.excise_revocable_tenant(tid)
            self.assertEqual(hot.state_digest(), cold.state_digest(), f"DelSHA mismatch on mask={mask}")

    def test_03_exec_witness_trace_export_and_optional_lean_sha256_parity(self) -> None:
        X = np.array([[1.0, 1.0], [-1.0, -1.0], [1.0, -1.0], [-1.0, 1.0]], dtype=np.float64)
        y = np.array([0, 0, 1, 1], dtype=np.int64)
        e0 = jai.build_consented_linear_epoch(0, 2)
        e1 = jai.build_consented_nonlinear_epoch(1, 2, proj_dim=2, n_rff=12, seed=9)
        eng = jai.ConsentedEpochEvolutionEngine(e0, 2)
        eng.enroll_revocable_tenant("a", X[:2], y[:2])
        eng.promote_consented_epoch(e1)
        eng.enroll_revocable_tenant("b", X[2:], y[2:])
        eng.excise_revocable_tenant("a")
        eng.rollback_to_epoch(0)

        txt, aseq, ach = eng.export_lean_witness_trace(include_spec_digests=True)
        self.assertEqual(aseq, 5)
        self.assertIn(f"ANCHOR|5|{ach.hex()}", txt)
        ok, verdict = jai.AnchoredV4ExecWitnessLog.verify_anchored_frames(
            eng.witness_log.frames,
            expected_anchor_seq=aseq,
            expected_anchor_chain=ach,
        )
        self.assertTrue(ok)
        self.assertEqual(verdict, "ACCEPT")

        # If `lean` CLI and `lean/JubileeExecWitnessVerifier.lean` exist locally, test live SHA-256 parity!
        lean_exe = shutil.which("lean")
        verifier = REPO_ROOT / "lean" / "JubileeExecWitnessVerifier.lean"
        if lean_exe and verifier.exists():
            with tempfile.TemporaryDirectory(prefix="jubilee_lean_witness_") as td:
                good_p = Path(td) / "good.txt"
                good_p.write_text(txt, encoding="utf-8")
                r_good = subprocess.run(
                    [lean_exe, "--run", str(verifier), str(good_p)],
                    capture_output=True,
                    text=True,
                    timeout=90,
                )
                self.assertEqual(r_good.returncode, 0, r_good.stderr + r_good.stdout)
                self.assertIn("LEAN_EXEC_WITNESS_ACCEPT", r_good.stdout)

                # T3 truncation tamper MUST be rejected by Lean 4.36.0!
                bad_lines = [ln for ln in txt.splitlines() if not ln.startswith("FRAME|5|") and not ln.startswith("SPEC|")]
                bad_p = Path(td) / "t3_bad.txt"
                bad_p.write_text("\n".join(bad_lines) + "\n", encoding="utf-8")
                r_bad = subprocess.run(
                    [lean_exe, "--run", str(verifier), str(bad_p)],
                    capture_output=True,
                    text=True,
                    timeout=90,
                )
                self.assertNotEqual(r_bad.returncode, 0)
                self.assertIn("LEAN_EXEC_WITNESS_REJECT", r_bad.stdout)


if __name__ == "__main__":
    unittest.main()
