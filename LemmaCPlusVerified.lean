/-
LemmaCPlusVerified.lean · Lean 4.36.0 · Mathlib (standalone Mathlib-only module)
Kernel-verified formalization of Track 5 (`Closing K-A2`):
  **Lemma C+ — The Subspace-Localized & Support-Scoped Softmax Oscillation Certificate**

Bridges and strictly sharpens `RelativityCapstoneVerified.lemmaC_gain_weighted_rmsnorm_certificate`
for Jubilee (`jubilee_ai`) across all `V` vocabulary tokens (e.g., `V = 152,064` on
`Qwen/Qwen2.5-7B-Instruct` with `d = 3,584`):

  Part I   · Angle 1 — Cone-Constrained Input Geometry (`InAdmittedCone`, `coneDualNorm`):
               orthogonal subspace decomposition `S ⊕ S⊥` (plus explicit instantiation from any
               row-orthonormal basis `U ∈ ℝ^{k × d}`), exact `0` width outside the `16D` OOF
               subspace gate, exact reflection-identity proof of `cone_bilinear_le_coneDualNorm`,
               boundary attainment (`ratio = 1.000x`), centered Class-W anchor absorption,
               gain-weighted RMSNorm cone theorem `lemmaCPlus_gain_weighted_cone_rmsnorm_certificate`,
               universal dominance `lemmaCPlus_le_gainWeightedCert`, and an explicit rational
               Pythagorean `(40, 9, 41)` witness `lemmaCPlus_strict_tightening_witness` reducing
               Coarse Lemma C (`20` nats) and Gain-Weighted Lemma C (`2` nats, vacuous under `K-A2`)
               to `18/41 ≈ 0.4390 < 0.50` nats!
  Part II  · Angle 2 — Sparse Support `S_tok ⊂ V`, Zero-Sum Gauge & Relativistic Softmax Bounds:
               `O(|S_tok|²)` support collapse over `V`, zero-sum gauge identity
               `osc_sparse_zero_sum_eq_sub_osc` eliminating outside-token common-mode inflation,
               `m`-dimensional output-subspace factorization, self-contained Mathlib proofs of
               `tv_softmax_le_tanh_half`, `kl_softmax_le_langevinKL`, and
               `bhattacharyya_softmax_ge_sech_half`, and the unified full-vocabulary theorem
               `lemmaCPlus_subspace_localized_softmax_theorem`.
  Part III · Machine-Proved Obstruction Witnesses (Why Naive Fixes Fail):
               1. `obstruction_naive_cone_triangle_looser_than_euclid`
               2. `obstruction_uncentered_sparse_support_common_mode_blowup`
               3. `obstruction_argmax_flip_requires_osc_ge_base_gap`
  Part IV  · 1:1 `#print axioms` audit for every public theorem.

Policy: standalone Mathlib-only, zero `sorry`, zero custom `axiom`, zero `native_decide`,
zero `implemented_by`, zero warnings under `-DwarningAsError=true`.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

set_option autoImplicit false

open scoped BigOperators

namespace Jubilee.LemmaCPlus

/-! ## Part I · Angle 1: Cone-Constrained Input Geometry & Exact Cone Dual Norm -/

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, x_i²` on `ℝ^d`. -/
def l2NormSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i ^ 2

/-- Euclidean norm `‖x‖₂ = √(∑ i, x_i²)` on `ℝ^d`. -/
noncomputable def l2Norm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (l2NormSq x)

/-- Standard Euclidean inner product `⟨x, y⟩ = ∑ i, x_i y_i` on `ℝ^d`. -/
def innerProd {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

lemma l2NormSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ l2NormSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma l2Norm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

lemma sq_l2Norm {d : ℕ} (x : Fin d → ℝ) : l2Norm x ^ 2 = l2NormSq x :=
  Real.sq_sqrt (l2NormSq_nonneg x)

lemma abs_innerProd_le_l2Norm_mul {d : ℕ} (x y : Fin d → ℝ) :
    |innerProd x y| ≤ l2Norm x * l2Norm y := by
  have hcs : innerProd x y ^ 2 ≤ l2NormSq x * l2NormSq y :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hrhs : l2NormSq x * l2NormSq y = (l2Norm x * l2Norm y) ^ 2 := by
    rw [mul_pow, sq_l2Norm, sq_l2Norm]
  rw [hrhs] at hcs
  have hnn : 0 ≤ l2Norm x * l2Norm y := mul_nonneg (l2Norm_nonneg x) (l2Norm_nonneg y)
  have habs := abs_le_of_sq_le_sq' hcs hnn
  exact abs_le.mpr habs

/-- An orthogonal decomposition `S ⊕ S⊥` of `ℝ^d` into parallel projector `P_par` and
perpendicular complement `P_perp` (`id = P_par + P_perp`, `⟨P_par x, P_perp y⟩ = 0`). -/
structure OrthoSubspaceSplit (d : ℕ) where
  P_par  : (Fin d → ℝ) → (Fin d → ℝ)
  P_perp : (Fin d → ℝ) → (Fin d → ℝ)
  decomp : ∀ (x : Fin d → ℝ) (i : Fin d), x i = P_par x i + P_perp x i
  orth   : ∀ (x y : Fin d → ℝ), innerProd (P_par x) (P_perp y) = 0

/-- Concrete orthogonal subspace split built from any `k`-row orthonormal matrix
`U : Fin k → Fin d → ℝ` (modeling `DualViewSkillSlot.sub_H_fp16` where `k = 16`, `d = 3584`). -/
def splitOfOrthonormalRows {k d : ℕ} (U : Fin k → Fin d → ℝ)
    (horth : ∀ r s : Fin k, (∑ i : Fin d, U r i * U s i) = if r = s then 1 else 0) :
    OrthoSubspaceSplit d where
  P_par x i := ∑ r : Fin k, (∑ j : Fin d, U r j * x j) * U r i
  P_perp x i := x i - ∑ r : Fin k, (∑ j : Fin d, U r j * x j) * U r i
  decomp x i := by ring
  orth x y := by
    unfold innerProd
    have h1 : ∑ i : Fin d, (∑ r : Fin k, (∑ j : Fin d, U r j * x j) * U r i) *
        (y i - ∑ s : Fin k, (∑ j : Fin d, U s j * y j) * U s i)
      = (∑ i : Fin d, (∑ r : Fin k, (∑ j : Fin d, U r j * x j) * U r i) * y i) -
        (∑ i : Fin d, (∑ r : Fin k, (∑ j : Fin d, U r j * x j) * U r i) *
          (∑ s : Fin k, (∑ j : Fin d, U s j * y j) * U s i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1]
    have hL : ∑ i : Fin d, (∑ r : Fin k, (∑ j : Fin d, U r j * x j) * U r i) * y i
        = ∑ r : Fin k, (∑ j : Fin d, U r j * x j) * (∑ i : Fin d, U r i * y i) := by
      have hstepL : ∀ i : Fin d,
          (∑ r : Fin k, (∑ j : Fin d, U r j * x j) * U r i) * y i =
          ∑ r : Fin k, (∑ j : Fin d, U r j * x j) * (U r i * y i) := fun i => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hstepL]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    have hR : ∑ i : Fin d, (∑ r : Fin k, (∑ j : Fin d, U r j * x j) * U r i) *
          (∑ s : Fin k, (∑ j : Fin d, U s j * y j) * U s i)
        = ∑ r : Fin k, (∑ j : Fin d, U r j * x j) * (∑ i : Fin d, U r i * y i) := by
      have hstep : ∀ i : Fin d,
          (∑ r : Fin k, (∑ j : Fin d, U r j * x j) * U r i) *
          (∑ s : Fin k, (∑ j : Fin d, U s j * y j) * U s i)
        = ∑ r : Fin k, ∑ s : Fin k,
            ((∑ j : Fin d, U r j * x j) * (∑ j : Fin d, U s j * y j)) * (U r i * U s i) := by
        intro i
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∑ s : Fin k, ∑ i : Fin d,
            ((∑ j : Fin d, U r j * x j) * (∑ j : Fin d, U s j * y j)) * (U r i * U s i)
          = ∑ s : Fin k, ((∑ j : Fin d, U r j * x j) * (∑ j : Fin d, U s j * y j)) *
              (if r = s then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum, horth r s]
      rw [hinner]
      simp
    rw [hL, hR, sub_self]

/-- Pythagorean norm split `‖x‖₂² = ‖P_par x‖₂² + ‖P_perp x‖₂²` `[PROVED in Lean 4]`. -/
theorem pythagoras_subspace_split {d : ℕ} (S : OrthoSubspaceSplit d) (x : Fin d → ℝ) :
    l2NormSq x = l2NormSq (S.P_par x) + l2NormSq (S.P_perp x) := by
  have hexp : l2NormSq x =
      l2NormSq (S.P_par x) + l2NormSq (S.P_perp x) + 2 * innerProd (S.P_par x) (S.P_perp x) := by
    unfold l2NormSq innerProd
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd := S.decomp x i
    rw [hd]
    ring
  rw [hexp, S.orth x x]
  ring

/-- Orthogonal inner-product split `⟨a, x⟩ = ⟨P_par a, P_par x⟩ + ⟨P_perp a, P_perp x⟩`
`[PROVED in Lean 4]`. -/
theorem innerProd_subspace_split {d : ℕ} (S : OrthoSubspaceSplit d) (a x : Fin d → ℝ) :
    innerProd a x = innerProd (S.P_par a) (S.P_par x) + innerProd (S.P_perp a) (S.P_perp x) := by
  have hexp : innerProd a x =
      innerProd (S.P_par a) (S.P_par x) + innerProd (S.P_perp a) (S.P_perp x) +
      innerProd (S.P_par a) (S.P_perp x) + innerProd (S.P_par x) (S.P_perp a) := by
    unfold innerProd
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha := S.decomp a i
    have hx := S.decomp x i
    rw [ha, hx]
    ring
  rw [hexp, S.orth a x, S.orth x a]
  ring

/-- Admitted cone predicate `{x ∈ ℝ^d : ‖P_par x‖₂ ≥ γ ‖x‖₂}` (`γ = cos θ ∈ [0, 1]`), matching
Jubilee's `16D` OOF View-H Subspace Gate (`‖sub_H @ h_u‖₂ ≥ floor_sub_H`). -/
def InAdmittedCone {d : ℕ} (S : OrthoSubspaceSplit d) (γ : ℝ) (x : Fin d → ℝ) : Prop :=
  γ * l2Norm x ≤ l2Norm (S.P_par x)

/-- Exact Cone Dual Norm `Ψ_{γ,σ}(A, B) = sup_{p² + q² ≤ 1, p ≥ γ √(p²+q²)} (A p + B q)`
for `(γ, σ)` with `γ² + σ² = 1`, `γ ≥ 0`, `σ ≥ 0`:
- Interior regime (`γ B ≤ σ A`, writer lies inside the cone): `√(A² + B²)`.
- Clamped cone-boundary regime (`σ A < γ B`, writer points outside the cone): `γ A + σ B`. -/
noncomputable def coneDualNorm (γ σ A B : ℝ) : ℝ :=
  if γ * B ≤ σ * A then Real.sqrt (A ^ 2 + B ^ 2)
  else γ * A + σ * B

lemma coneDualNorm_nonneg {γ σ A B : ℝ} (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ coneDualNorm γ σ A B := by
  unfold coneDualNorm
  split_ifs
  · exact Real.sqrt_nonneg _
  · positivity

/-- **Core Cone Variational Inequality (`cone_bilinear_le_coneDualNorm`)** `[PROVED in Lean 4]`:
For all `p, q ≥ 0` with `p² + q² ≤ R²` (`R ≥ 0`) and cone membership `γ √(p² + q²) ≤ p`
(where `γ² + σ² = 1`, `γ, σ ≥ 0`), `A p + B q ≤ R · coneDualNorm γ σ A B`. -/
theorem cone_bilinear_le_coneDualNorm
    {γ σ A B p q R : ℝ}
    (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) (hunit : γ ^ 2 + σ ^ 2 = 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 ≤ p) (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hrad : p ^ 2 + q ^ 2 ≤ R ^ 2)
    (hcone : γ * Real.sqrt (p ^ 2 + q ^ 2) ≤ p) :
    A * p + B * q ≤ R * coneDualNorm γ σ A B := by
  unfold coneDualNorm
  split_ifs with hint
  · -- Interior regime: standard 2D Cauchy-Schwarz `(Ap + Bq)² ≤ (A² + B²)(p² + q²) ≤ (A² + B²) R²`
    have hcs : (A * p + B * q) ^ 2 ≤ (A ^ 2 + B ^ 2) * (p ^ 2 + q ^ 2) := by
      nlinarith [sq_nonneg (A * q - B * p)]
    have hle : (A * p + B * q) ^ 2 ≤ (R * Real.sqrt (A ^ 2 + B ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (A * p + B * q) ^ 2
          ≤ (A ^ 2 + B ^ 2) * (p ^ 2 + q ^ 2) := hcs
        _ ≤ (A ^ 2 + B ^ 2) * R ^ 2 := mul_le_mul_of_nonneg_left hrad (by positivity)
        _ = R ^ 2 * (A ^ 2 + B ^ 2) := by ring
    have hnn : 0 ≤ R * Real.sqrt (A ^ 2 + B ^ 2) := mul_nonneg hR (Real.sqrt_nonneg _)
    exact (abs_le_of_sq_le_sq' hle hnn).2
  · -- Boundary-clamped regime (`σ A < γ B`): exact orthogonal reflection `(u, v)`
    have hclamped : σ * A < γ * B := lt_of_not_ge hint
    -- Cone condition `γ √(p² + q²) ≤ p` implies `(γ q)² ≤ (σ p)²`, hence `γ q ≤ σ p`!
    have hcone_sq : (γ * Real.sqrt (p ^ 2 + q ^ 2)) ^ 2 ≤ p ^ 2 :=
      sq_le_sq' (by nlinarith [Real.sqrt_nonneg (p ^ 2 + q ^ 2)]) hcone
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hcone_sq
    have hv_sq : (γ * q) ^ 2 ≤ (σ * p) ^ 2 := by
      nlinarith [hcone_sq, hunit]
    have hv_nonneg : 0 ≤ σ * p - γ * q := by
      have h1 : γ * q ≤ σ * p := (abs_le_of_sq_le_sq' hv_sq (mul_nonneg hσ hp)).2
      linarith
    set u : ℝ := γ * p + σ * q
    set v : ℝ := σ * p - γ * q
    have hu_nonneg : 0 ≤ u := by positivity
    -- Exact orthogonal reflection ring identity!
    have hrot_id : A * p + B * q =
        (γ * A + σ * B) * u + (σ * A - γ * B) * v := by
      calc A * p + B * q
          = (γ ^ 2 + σ ^ 2) * (A * p + B * q) := by rw [hunit, one_mul]
        _ = (γ * A + σ * B) * (γ * p + σ * q) + (σ * A - γ * B) * (σ * p - γ * q) := by ring
    -- Orthogonal norm preservation: `u² + v² = (γ² + σ²)(p² + q²) = p² + q² ≤ R²`
    have hu_le_R : u ≤ R := by
      have huv_sq : u ^ 2 + v ^ 2 = p ^ 2 + q ^ 2 := by
        calc u ^ 2 + v ^ 2
            = (γ ^ 2 + σ ^ 2) * (p ^ 2 + q ^ 2) := by simp only [u, v]; ring
          _ = p ^ 2 + q ^ 2 := by rw [hunit, one_mul]
      have hu2 : u ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg v, huv_sq, hrad]
      exact (abs_le_of_sq_le_sq' hu2 hR).2
    have hterm2_nonpos : (σ * A - γ * B) * v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hv_nonneg
    have hcoef_nn : 0 ≤ γ * A + σ * B := by positivity
    calc A * p + B * q
        = (γ * A + σ * B) * u + (σ * A - γ * B) * v := hrot_id
      _ ≤ (γ * A + σ * B) * u := by linarith
      _ ≤ (γ * A + σ * B) * R := mul_le_mul_of_nonneg_left hu_le_R hcoef_nn
      _ = R * (γ * A + σ * B) := by ring

/-- **Universal Dominance (`coneDualNorm_le_euclid`)** `[PROVED in Lean 4]`:
`coneDualNorm γ σ A B` NEVER exceeds the Euclidean norm `√(A² + B²)`. -/
theorem coneDualNorm_le_euclid {γ σ A B : ℝ}
    (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) (hunit : γ ^ 2 + σ ^ 2 = 1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    coneDualNorm γ σ A B ≤ Real.sqrt (A ^ 2 + B ^ 2) := by
  have _ : 0 ≤ γ ∧ 0 ≤ σ ∧ 0 ≤ A ∧ 0 ≤ B := ⟨hγ, hσ, hA, hB⟩
  unfold coneDualNorm
  split_ifs
  · exact le_rfl
  · apply Real.le_sqrt_of_sq_le
    have hid : A ^ 2 + B ^ 2 - (γ * A + σ * B) ^ 2 = (σ * A - γ * B) ^ 2 := by
      calc A ^ 2 + B ^ 2 - (γ * A + σ * B) ^ 2
          = (γ ^ 2 + σ ^ 2) * (A ^ 2 + B ^ 2) - (γ * A + σ * B) ^ 2 := by rw [hunit, one_mul]
        _ = (σ * A - γ * B) ^ 2 := by ring
    nlinarith [sq_nonneg (σ * A - γ * B), hid]

/-- **Strict Cone Tightening (`coneDualNorm_strict_lt_euclid`)** `[PROVED in Lean 4]`:
Whenever the writer direction has off-cone component `σ A < γ B`, `coneDualNorm γ σ A B` is
**strictly smaller** than `√(A² + B²)`. -/
theorem coneDualNorm_strict_lt_euclid {γ σ A B : ℝ}
    (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) (hunit : γ ^ 2 + σ ^ 2 = 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hout : σ * A < γ * B) :
    coneDualNorm γ σ A B < Real.sqrt (A ^ 2 + B ^ 2) := by
  unfold coneDualNorm
  split_ifs with hle
  · exfalso; linarith
  · have hnn : 0 ≤ γ * A + σ * B := by positivity
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_lt_sqrt (sq_nonneg _)
    have hid : A ^ 2 + B ^ 2 - (γ * A + σ * B) ^ 2 = (σ * A - γ * B) ^ 2 := by
      calc A ^ 2 + B ^ 2 - (γ * A + σ * B) ^ 2
          = (γ ^ 2 + σ ^ 2) * (A ^ 2 + B ^ 2) - (γ * A + σ * B) ^ 2 := by rw [hunit, one_mul]
        _ = (σ * A - γ * B) ^ 2 := by ring
    have hpos : 0 < (σ * A - γ * B) ^ 2 := sq_pos_of_ne_zero (by linarith)
    linarith

/-- **Exact Cone-Boundary Attainment (`coneDualNorm_attained_on_cone`)** `[PROVED in Lean 4]`:
In the clamped regime `σ A < γ B`, `(p*, q*) = (γ R, σ R)` lies on the sphere `p² + q² = R²`,
passes the cone gate `γ √(p² + q²) ≤ p`, and attains `R · coneDualNorm γ σ A B` with zero slack. -/
theorem coneDualNorm_attained_on_cone {γ σ A B R : ℝ}
    (hunit : γ ^ 2 + σ ^ 2 = 1) (hR : 0 ≤ R) (hout : σ * A < γ * B) :
    (γ * R) ^ 2 + (σ * R) ^ 2 = R ^ 2 ∧
    γ * Real.sqrt ((γ * R) ^ 2 + (σ * R) ^ 2) ≤ γ * R ∧
    A * (γ * R) + B * (σ * R) = R * coneDualNorm γ σ A B := by
  have hsq : (γ * R) ^ 2 + (σ * R) ^ 2 = R ^ 2 := by
    calc (γ * R) ^ 2 + (σ * R) ^ 2 = (γ ^ 2 + σ ^ 2) * R ^ 2 := by ring
      _ = R ^ 2 := by rw [hunit, one_mul]
  refine ⟨hsq, ?_, ?_⟩
  · rw [hsq, Real.sqrt_sq hR]
  · unfold coneDualNorm
    split_ifs with hle
    · exfalso; linarith
    · ring

/-- **Cone-Constrained Inner Product Bound (`innerProd_le_coneDualNorm_of_inAdmittedCone`)**
`[PROVED in Lean 4]`: For any `a, x ∈ ℝ^d` with `‖x‖₂ ≤ R` and `InAdmittedCone S γ x`,
`|⟨a, x⟩| ≤ R · coneDualNorm γ σ ‖P_par a‖₂ ‖P_perp a‖₂`. -/
theorem innerProd_le_coneDualNorm_of_inAdmittedCone
    {d : ℕ} (S : OrthoSubspaceSplit d) (a x : Fin d → ℝ) (γ σ R : ℝ)
    (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) (hunit : γ ^ 2 + σ ^ 2 = 1) (hR : 0 ≤ R)
    (hxR : l2Norm x ≤ R) (hcone : InAdmittedCone S γ x) :
    |innerProd a x| ≤ R * coneDualNorm γ σ (l2Norm (S.P_par a)) (l2Norm (S.P_perp a)) := by
  have hsplit := innerProd_subspace_split S a x
  have htri : |innerProd a x| ≤
      |innerProd (S.P_par a) (S.P_par x)| + |innerProd (S.P_perp a) (S.P_perp x)| := by
    rw [hsplit]
    exact abs_add_le _ _
  have hcs1 := abs_innerProd_le_l2Norm_mul (S.P_par a) (S.P_par x)
  have hcs2 := abs_innerProd_le_l2Norm_mul (S.P_perp a) (S.P_perp x)
  set p := l2Norm (S.P_par x)
  set q := l2Norm (S.P_perp x)
  have hpq_sq : p ^ 2 + q ^ 2 = l2NormSq x := by
    simp only [p, q, sq_l2Norm]
    exact (pythagoras_subspace_split S x).symm
  have hrad : p ^ 2 + q ^ 2 ≤ R ^ 2 := by
    rw [hpq_sq, ← sq_l2Norm]
    exact sq_le_sq' (by linarith [l2Norm_nonneg x]) hxR
  have hsqrt_eq : Real.sqrt (p ^ 2 + q ^ 2) = l2Norm x := by
    rw [hpq_sq]
    rfl
  have hcone_pq : γ * Real.sqrt (p ^ 2 + q ^ 2) ≤ p := by
    rw [hsqrt_eq]
    exact hcone
  have hmain := cone_bilinear_le_coneDualNorm hγ hσ hunit
    (l2Norm_nonneg (S.P_par a)) (l2Norm_nonneg (S.P_perp a))
    (l2Norm_nonneg (S.P_par x)) (l2Norm_nonneg (S.P_perp x))
    hR hrad hcone_pq
  linarith

/-- Last-layer affine logit shift `Δz_u(h) = ⟨ΔW_u, h⟩ + Δc_u` over `ℝ`. -/
def logitShiftReal {d : ℕ} {V : Type*} (ΔW : V → Fin d → ℝ) (Δc : V → ℝ) (h : Fin d → ℝ)
    (u : V) : ℝ :=
  innerProd (ΔW u) h + Δc u

/-- Own-route gated logit shift (`0` when `gate = false`, exact affine edit when `gate = true`). -/
def gatedLogitShift {d : ℕ} {V : Type*} (gate : Bool)
    (ΔW : V → Fin d → ℝ) (Δc : V → ℝ) (h : Fin d → ℝ) (u : V) : ℝ :=
  if gate then logitShiftReal ΔW Δc h u else 0

/-- **Outside-Cone Zero Width (`lemmaCPlus_outside_cone_zero_osc`)** `[PROVED in Lean 4]`:
Whenever the own-route subspace gate rejects (`gate = false`), pairwise logit oscillation is
identically `0` across the entire vocabulary `V`. -/
theorem lemmaCPlus_outside_cone_zero_osc {d : ℕ} {V : Type*}
    (ΔW : V → Fin d → ℝ) (Δc : V → ℝ) (h : Fin d → ℝ) (u v : V) :
    gatedLogitShift false ΔW Δc h u - gatedLogitShift false ΔW Δc h v = 0 := by
  simp [gatedLogitShift]

/-- Exact RMSNorm post-gain hidden state `h_i(y) = g_i · y_i / √D` (where `D = mean(y²) + ε > 0`
satisfies `∑ j, y_j² ≤ d · D`). -/
noncomputable def rmsnormState {d : ℕ} (g y : Fin d → ℝ) (D : ℝ) (i : Fin d) : ℝ :=
  g i * (y i / Real.sqrt D)

/-- Pre-gain normalized coordinate `ỹ_i(y) = y_i / √D`, satisfying `‖ỹ‖₂ ≤ √d`. -/
noncomputable def rmsnormUnitPre {d : ℕ} (y : Fin d → ℝ) (D : ℝ) (i : Fin d) : ℝ :=
  y i / Real.sqrt D

lemma rmsnormUnitPre_norm_le_sqrt_d {d : ℕ} (y : Fin d → ℝ) (D : ℝ)
    (hD : 0 < D) (hsD : ∑ j : Fin d, y j ^ 2 ≤ (d : ℝ) * D) :
    l2Norm (rmsnormUnitPre y D) ≤ Real.sqrt (d : ℝ) := by
  unfold l2Norm l2NormSq rmsnormUnitPre
  apply Real.sqrt_le_sqrt
  have hrew : ∑ i : Fin d, (y i / Real.sqrt D) ^ 2 = (∑ i : Fin d, y i ^ 2) / D := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (le_of_lt hD)]
  rw [hrew, div_le_iff₀ hD]
  exact hsD

/-- Hadamard product `(g ⊙ w)_i = g_i · w_i`. -/
def hadamard {d : ℕ} (g w : Fin d → ℝ) (i : Fin d) : ℝ :=
  g i * w i

/-- Centered Class-W anchor decomposition (`FrozenHViewProjector` identity) `[PROVED in Lean 4]`:
Writing `ỹ = μ_cw + ξ`, the static anchor `⟨g ⊙ (ΔW_u - ΔW_v), μ_cw⟩` folds identically into the
scalar constant `Δc_eff`, leaving only the centered dynamic vector `ξ` inside the cone! -/
theorem centered_anchor_logit_diff {d : ℕ} {V : Type*}
    (ΔW : V → Fin d → ℝ) (Δc : V → ℝ) (g μ_cw ξ : Fin d → ℝ) (u v : V) :
    let h : Fin d → ℝ := fun i => g i * (μ_cw i + ξ i)
    let gw_diff : Fin d → ℝ := fun i => g i * (ΔW u i - ΔW v i)
    logitShiftReal ΔW Δc h u - logitShiftReal ΔW Δc h v =
      innerProd gw_diff ξ + ((Δc u - Δc v) + innerProd gw_diff μ_cw) := by
  intro h gw_diff
  simp only [logitShiftReal, innerProd, h, gw_diff]
  have h1 : (∑ i : Fin d, ΔW u i * (g i * (μ_cw i + ξ i))) -
      (∑ i : Fin d, ΔW v i * (g i * (μ_cw i + ξ i)))
    = (∑ i : Fin d, g i * (ΔW u i - ΔW v i) * ξ i) +
      (∑ i : Fin d, g i * (ΔW u i - ΔW v i) * μ_cw i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

/-- Pairwise `Lemma C+` cone-localized RMSNorm bound for token pair `(u, v)`. -/
noncomputable def lemmaCPlusPairBound {d : ℕ} {V : Type*}
    (S : OrthoSubspaceSplit d) (γ σ : ℝ)
    (ΔW : V → Fin d → ℝ) (Δc : V → ℝ) (g : Fin d → ℝ) (u v : V) : ℝ :=
  let gw : Fin d → ℝ := fun i => g i * (ΔW u i - ΔW v i)
  Real.sqrt (d : ℝ) * coneDualNorm γ σ (l2Norm (S.P_par gw)) (l2Norm (S.P_perp gw)) +
    (Δc u - Δc v)

/-- Baseline Gain-Weighted Lemma C pair bound (`RelativityCapstoneVerified.lemmaC_gain_weighted_rmsnorm_certificate`
lifted to `ℝ` with bias). -/
noncomputable def gainWeightedPairBound {d : ℕ} {V : Type*}
    (ΔW : V → Fin d → ℝ) (Δc : V → ℝ) (g : Fin d → ℝ) (u v : V) : ℝ :=
  let gw : Fin d → ℝ := fun i => g i * (ΔW u i - ΔW v i)
  Real.sqrt (d : ℝ) * l2Norm gw + (Δc u - Δc v)

/-- **Master Angle-1 Theorem (`lemmaCPlus_gain_weighted_cone_rmsnorm_certificate`)**
`[PROVED in Lean 4]`: On the exact RMSNorm image `h(y) = g ⊙ (y / √D)` (`0 < D`, `∑ y_j² ≤ d D`),
for every pre-norm state `y` whose normalized vector `ỹ = y / √D` passes the subspace cone gate
`InAdmittedCone S γ ỹ`, the pairwise logit shift satisfies
`Δz_u(h(y)) - Δz_v(h(y)) ≤ lemmaCPlusPairBound S γ σ ΔW Δc g u v`! -/
theorem lemmaCPlus_gain_weighted_cone_rmsnorm_certificate
    {d : ℕ} {V : Type*} (S : OrthoSubspaceSplit d)
    (ΔW : V → Fin d → ℝ) (Δc : V → ℝ) (g y : Fin d → ℝ)
    (D γ σ : ℝ) (hD : 0 < D) (hsD : ∑ j : Fin d, y j ^ 2 ≤ (d : ℝ) * D)
    (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) (hunit : γ ^ 2 + σ ^ 2 = 1)
    (hcone : InAdmittedCone S γ (rmsnormUnitPre y D)) (u v : V) :
    logitShiftReal ΔW Δc (rmsnormState g y D) u -
      logitShiftReal ΔW Δc (rmsnormState g y D) v ≤
      lemmaCPlusPairBound S γ σ ΔW Δc g u v := by
  set gw : Fin d → ℝ := fun i => g i * (ΔW u i - ΔW v i)
  have hrew : logitShiftReal ΔW Δc (rmsnormState g y D) u -
      logitShiftReal ΔW Δc (rmsnormState g y D) v
      = innerProd gw (rmsnormUnitPre y D) + (Δc u - Δc v) := by
    simp only [logitShiftReal, innerProd, rmsnormState, rmsnormUnitPre, gw]
    have hsum : (∑ i : Fin d, ΔW u i * (g i * (y i / Real.sqrt D))) -
        (∑ i : Fin d, ΔW v i * (g i * (y i / Real.sqrt D)))
        = ∑ i : Fin d, g i * (ΔW u i - ΔW v i) * (y i / Real.sqrt D) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  rw [hrew]
  have hR : l2Norm (rmsnormUnitPre y D) ≤ Real.sqrt (d : ℝ) :=
    rmsnormUnitPre_norm_le_sqrt_d y D hD hsD
  have hbd := innerProd_le_coneDualNorm_of_inAdmittedCone S gw (rmsnormUnitPre y D)
    γ σ (Real.sqrt (d : ℝ)) hγ hσ hunit (Real.sqrt_nonneg _) hR hcone
  have hle : innerProd gw (rmsnormUnitPre y D) ≤ |innerProd gw (rmsnormUnitPre y D)| :=
    le_abs_self _
  unfold lemmaCPlusPairBound
  linarith

/-- **`Lemma C+` Never Exceeds Gain-Weighted Lemma C (`lemmaCPlus_le_gainWeightedCert`)**
`[PROVED in Lean 4]`. -/
theorem lemmaCPlus_le_gainWeightedCert
    {d : ℕ} {V : Type*} (S : OrthoSubspaceSplit d)
    (ΔW : V → Fin d → ℝ) (Δc : V → ℝ) (g : Fin d → ℝ)
    (γ σ : ℝ) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) (hunit : γ ^ 2 + σ ^ 2 = 1) (u v : V) :
    lemmaCPlusPairBound S γ σ ΔW Δc g u v ≤ gainWeightedPairBound ΔW Δc g u v := by
  unfold lemmaCPlusPairBound gainWeightedPairBound
  dsimp only
  set gw : Fin d → ℝ := fun i => g i * (ΔW u i - ΔW v i)
  have hpyth : l2Norm gw = Real.sqrt (l2Norm (S.P_par gw) ^ 2 + l2Norm (S.P_perp gw) ^ 2) := by
    unfold l2Norm
    rw [Real.sq_sqrt (l2NormSq_nonneg _), Real.sq_sqrt (l2NormSq_nonneg _),
      ← pythagoras_subspace_split S gw]
  rw [hpyth]
  have hdom := coneDualNorm_le_euclid hγ hσ hunit
    (l2Norm_nonneg (S.P_par gw)) (l2Norm_nonneg (S.P_perp gw))
  have hmul := mul_le_mul_of_nonneg_left hdom (Real.sqrt_nonneg (d : ℝ))
  linarith

/-- Concrete 1D coordinate subspace `S = span{e₁} ⊂ ℝ⁴` used in the explicit tightening witness. -/
def witnessSplit4 : OrthoSubspaceSplit 4 where
  P_par x i  := if i = 1 then x i else 0
  P_perp x i := if i = 1 then 0 else x i
  decomp x i := by split_ifs <;> ring
  orth x y   := by
    unfold innerProd
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only
    split_ifs <;> ring

/-- **Explicit Rational Witness Proving Strict Tightening Over `lemmaC_gain_weighted_rmsnorm_certificate`
and Non-Vacuity (`< 0.50` nats vs `2.00` nats vs `20.00` nats)** `[PROVED in Lean 4]`:
At `d = 4` (`√d = 2`), heavy-tailed RMSNorm gain `g = ![10, 1, 1, 1]`, rank-1 writer difference
`ΔW₀ - ΔW₁ = ![0, 0, 1, 0]` orthogonal to `S = span{e₁}`, and Pythagorean cone `(γ, σ) = (40/41, 9/41)`
(`40² + 9² = 1681 = 41²`):
  - Coarse Lemma C bound        = `20` nats
  - Gain-Weighted Lemma C bound = `2` nats (`> 1.02` nats -> VACUOUS under `K-A2`!)
  - **`Lemma C+` bound          = `18/41 ≈ 0.4390` nats (`< 0.50` nats target AND `< 1.02` nats!)** -/
theorem lemmaCPlus_strict_tightening_witness :
    let g  : Fin 4 → ℝ := ![10, 1, 1, 1]
    let ΔW : Fin 2 → Fin 4 → ℝ := fun u => if u = 0 then ![0, 0, 1, 0] else ![0, 0, 0, 0]
    let Δc : Fin 2 → ℝ := ![0, 0]
    let γ  : ℝ := 40 / 41
    let σ  : ℝ := 9 / 41
    (γ ^ 2 + σ ^ 2 = 1) ∧
    (lemmaCPlusPairBound witnessSplit4 γ σ ΔW Δc g 0 1 = 18 / 41) ∧
    (gainWeightedPairBound ΔW Δc g 0 1 = 2) ∧
    (lemmaCPlusPairBound witnessSplit4 γ σ ΔW Δc g 0 1 < 1 / 2) ∧
    (102 / 100 < gainWeightedPairBound ΔW Δc g 0 1) ∧
    (lemmaCPlusPairBound witnessSplit4 γ σ ΔW Δc g 0 1 < gainWeightedPairBound ΔW Δc g 0 1) := by
  dsimp only
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  set gw : Fin 4 → ℝ := fun i =>
    (![10, 1, 1, 1] : Fin 4 → ℝ) i *
      ((if (0 : Fin 2) = 0 then (![0, 0, 1, 0] : Fin 4 → ℝ) else ![0, 0, 0, 0]) i -
       (if (1 : Fin 2) = 0 then (![0, 0, 1, 0] : Fin 4 → ℝ) else ![0, 0, 0, 0]) i)
  have hpar0 : l2Norm (witnessSplit4.P_par gw) = 0 := by
    unfold l2Norm l2NormSq witnessSplit4
    dsimp only [gw]
    rw [Fin.sum_univ_four]
    norm_num
  have hperp1 : l2Norm (witnessSplit4.P_perp gw) = 1 := by
    unfold l2Norm l2NormSq witnessSplit4
    dsimp only [gw]
    rw [Fin.sum_univ_four]
    norm_num
  have hgw1 : l2Norm gw = 1 := by
    unfold l2Norm l2NormSq
    dsimp only [gw]
    rw [Fin.sum_univ_four]
    norm_num
  have hcp : lemmaCPlusPairBound witnessSplit4 (40 / 41) (9 / 41)
      (fun u : Fin 2 => if u = 0 then (![0, 0, 1, 0] : Fin 4 → ℝ) else ![0, 0, 0, 0])
      (![0, 0] : Fin 2 → ℝ) (![10, 1, 1, 1] : Fin 4 → ℝ) 0 1 = 18 / 41 := by
    unfold lemmaCPlusPairBound
    dsimp only
    change Real.sqrt (4 : ℝ) *
      coneDualNorm (40 / 41) (9 / 41) (l2Norm (witnessSplit4.P_par gw))
        (l2Norm (witnessSplit4.P_perp gw)) + ((![0, 0] : Fin 2 → ℝ) 0 - (![0, 0] : Fin 2 → ℝ) 1) =
      18 / 41
    rw [hsqrt4, hpar0, hperp1]
    unfold coneDualNorm
    norm_num
  have hgw : gainWeightedPairBound
      (fun u : Fin 2 => if u = 0 then (![0, 0, 1, 0] : Fin 4 → ℝ) else ![0, 0, 0, 0])
      (![0, 0] : Fin 2 → ℝ) (![10, 1, 1, 1] : Fin 4 → ℝ) 0 1 = 2 := by
    unfold gainWeightedPairBound
    dsimp only
    change Real.sqrt (4 : ℝ) * l2Norm gw +
      ((![0, 0] : Fin 2 → ℝ) 0 - (![0, 0] : Fin 2 → ℝ) 1) = 2
    rw [hsqrt4, hgw1]
    norm_num
  refine ⟨by norm_num, hcp, hgw, ?_, ?_, ?_⟩ <;> linarith

/-! ## Part II · Angle 2: Sparse Support `S_tok ⊂ V`, Zero-Sum Gauge & Exact Softmax Bounds -/

section SoftmaxAndSparseSupport

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Full-vocabulary oscillation `osc_V(u) = max_i u_i - min_j u_j`. -/
noncomputable def osc (u : V → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty u) -
  (Finset.univ.inf' Finset.univ_nonempty u)

/-- Softmax probability distribution on finite vocabulary `V`. -/
noncomputable def softmax (z : V → ℝ) (i : V) : ℝ :=
  Real.exp (z i) / ∑ j : V, Real.exp (z j)

/-- Total Variation distance `TV(q, p) = (1/2) ∑_i |q_i - p_i|`. -/
noncomputable def tvDist (q p : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, |q i - p i|

/-- Kullback–Leibler divergence `D_KL(q ‖ p) = ∑_i q_i log(q_i / p_i)`. -/
noncomputable def klDiv (q p : V → ℝ) : ℝ :=
  ∑ i : V, q i * Real.log (q i / p i)

/-- Bhattacharyya fidelity `BC(q, p) = ∑_i √(q_i p_i)`. -/
noncomputable def bhattacharyya (q p : V → ℝ) : ℝ :=
  ∑ i : V, Real.sqrt (q i * p i)

/-- Exact Langevin–Hilbert KL ceiling `K*(ε) = ε coth(ε) - 1 + log(sinh(ε) / ε)` for `ε > 0`. -/
noncomputable def langevinKL (ε : ℝ) : ℝ :=
  if ε ≤ 0 then 0
  else ε * (Real.cosh ε / Real.sinh ε) - 1 + Real.log (Real.sinh ε / ε)

lemma osc_le_iff_pairwise {u : V → ℝ} {W : ℝ} :
    osc u ≤ W ↔ ∀ i j : V, u i - u j ≤ W := by
  constructor
  · intro h i j
    have hi : u i ≤ Finset.univ.sup' Finset.univ_nonempty u :=
      Finset.le_sup' u (Finset.mem_univ i)
    have hj : Finset.univ.inf' Finset.univ_nonempty u ≤ u j :=
      Finset.inf'_le u (Finset.mem_univ j)
    unfold osc at h
    linarith
  · intro h
    unfold osc
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
    rw [hi, hj]
    exact h i j

/-- **Sparse-Support Full-Vocabulary Collapse (`osc_sparse_support_collapse`)** `[PROVED in Lean 4]`:
When `Δz` is zero outside `S_tok ⊂ V` (e.g., `|S_tok| ≤ 256` out of `|V| = 152,064`), checking ONLY
`O(|S_tok|²)` pairs inside `S_tok` plus `|Δz_u| ≤ W` on `S_tok` certifies `osc_V(Δz) ≤ W` across
the ENTIRE `152,064`-token vocabulary `V`! -/
theorem osc_sparse_support_collapse
    (S_tok : Finset V) (Δz : V → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hzero : ∀ v : V, v ∉ S_tok → Δz v = 0)
    (hpair : ∀ u ∈ S_tok, ∀ v ∈ S_tok, Δz u - Δz v ≤ W)
    (hmag  : ∀ u ∈ S_tok, |Δz u| ≤ W) :
    osc Δz ≤ W := by
  rw [osc_le_iff_pairwise]
  intro i j
  by_cases hi : i ∈ S_tok <;> by_cases hj : j ∈ S_tok
  · exact hpair i hi j hj
  · rw [hzero j hj, sub_zero]
    exact le_trans (le_abs_self _) (hmag i hi)
  · rw [hzero i hi, zero_sub]
    exact le_trans (neg_le_abs _) (hmag j hj)
  · rw [hzero i hi, hzero j hj, sub_self]
    exact hW

omit [Fintype V] [Nonempty V] in
/-- On any nonempty support `S_tok`, zero-sum centering `∑_{u ∈ S_tok} Δz_u = 0` places `0`
inside `[min_{S_tok} Δz, max_{S_tok} Δz]`. -/
lemma zero_between_inf_sup_of_sum_zero
    {S_tok : Finset V} (hne : S_tok.Nonempty) {Δz : V → ℝ}
    (hsum : ∑ u ∈ S_tok, Δz u = 0) :
    S_tok.inf' hne Δz ≤ 0 ∧ 0 ≤ S_tok.sup' hne Δz := by
  have hcard_pos : (0 : ℝ) < (S_tok.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  constructor
  · have h1 : ∑ u ∈ S_tok, S_tok.inf' hne Δz ≤ ∑ u ∈ S_tok, Δz u :=
      Finset.sum_le_sum fun u hu => Finset.inf'_le Δz hu
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    rw [hsum] at h1
    nlinarith
  · have h2 : ∑ u ∈ S_tok, Δz u ≤ ∑ u ∈ S_tok, S_tok.sup' hne Δz :=
      Finset.sum_le_sum fun u hu => Finset.le_sup' Δz hu
    simp only [Finset.sum_const, nsmul_eq_mul] at h2
    rw [hsum] at h2
    nlinarith

/-- **Zero-Sum Sparse-Support Exact Oscillation Identity (`osc_sparse_zero_sum_eq_sub_osc`)**
`[PROVED in Lean 4]`: Whenever `Δz` is zero outside nonempty `S_tok` AND zero-sum gauge-centered
(`∑_{u ∈ S_tok} Δz_u = 0`), the full `152,064`-token oscillation `osc_V(Δz)` equals the internal
`S_tok` oscillation `sup'_{S_tok} Δz - inf'_{S_tok} Δz` **with exact equality**! -/
theorem osc_sparse_zero_sum_eq_sub_osc
    (S_tok : Finset V) (hne : S_tok.Nonempty) (Δz : V → ℝ)
    (hzero : ∀ v : V, v ∉ S_tok → Δz v = 0)
    (hsum  : ∑ u ∈ S_tok, Δz u = 0) :
    osc Δz = S_tok.sup' hne Δz - S_tok.inf' hne Δz := by
  obtain ⟨hlo0, hhi0⟩ := zero_between_inf_sup_of_sum_zero hne hsum
  apply le_antisymm
  · rw [osc_le_iff_pairwise]
    intro i j
    have hi_le : Δz i ≤ S_tok.sup' hne Δz := by
      by_cases hi : i ∈ S_tok
      · exact Finset.le_sup' Δz hi
      · rw [hzero i hi]; exact hhi0
    have hj_ge : S_tok.inf' hne Δz ≤ Δz j := by
      by_cases hj : j ∈ S_tok
      · exact Finset.inf'_le Δz hj
      · rw [hzero j hj]; exact hlo0
    linarith
  · obtain ⟨u_hi, hu_hi_mem, hu_hi_eq⟩ := Finset.exists_mem_eq_sup' hne Δz
    obtain ⟨u_lo, hu_lo_mem, hu_lo_eq⟩ := Finset.exists_mem_eq_inf' hne Δz
    rw [hu_hi_eq, hu_lo_eq]
    unfold osc
    have h1 : Δz u_hi ≤ Finset.univ.sup' Finset.univ_nonempty Δz :=
      Finset.le_sup' Δz (Finset.mem_univ u_hi)
    have h2 : Finset.univ.inf' Finset.univ_nonempty Δz ≤ Δz u_lo :=
      Finset.inf'_le Δz (Finset.mem_univ u_lo)
    linarith

omit [Fintype V] [Nonempty V] in
/-- **`m`-Dimensional Output-Subspace Factorization (`output_subspace_logit_diff`)**
`[PROVED in Lean 4]`: When `ΔW v i = ∑ r : Fin m, C_out v r * M r i` (`m ≤ 64`, `C_out` zero
outside `S_tok`), pairwise row differences factor cleanly through `m`-dimensional combinations. -/
theorem output_subspace_logit_diff {m d : ℕ}
    (C_out : V → Fin m → ℝ) (M : Fin m → Fin d → ℝ) (h : Fin d → ℝ) (u v : V) :
    innerProd (fun i => ∑ r : Fin m, C_out u r * M r i) h -
      innerProd (fun i => ∑ r : Fin m, C_out v r * M r i) h
    = ∑ r : Fin m, (C_out u r - C_out v r) * innerProd (M r) h := by
  unfold innerProd
  simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Self-Contained Exact Relativistic Softmax Drift Lemmas (TV, Langevin-KL, Bhattacharyya) -/

private lemma softmax_denom_pos (z : V → ℝ) : 0 < ∑ j : V, Real.exp (z j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma softmax_pos (z : V → ℝ) (i : V) : 0 < softmax z i :=
  div_pos (Real.exp_pos _) (softmax_denom_pos z)

private lemma softmax_sum_one (z : V → ℝ) : ∑ i : V, softmax z i = 1 := by
  simp only [softmax, ← Finset.sum_div]
  exact div_self (ne_of_gt (softmax_denom_pos z))

omit [Nonempty V] in
private lemma softmax_shift (z : V → ℝ) (c : ℝ) :
    softmax (fun i => z i + c) = softmax z := by
  funext i
  simp only [softmax, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos c))

private lemma softmax_tilt (z u : V → ℝ) (i : V) :
    softmax (z + u) i =
      (softmax z i * Real.exp (u i)) / (∑ j : V, softmax z j * Real.exp (u j)) := by
  have hSne : ∑ j : V, Real.exp (z j) ≠ 0 := ne_of_gt (softmax_denom_pos z)
  simp only [softmax, Pi.add_apply, Real.exp_add]
  have hnum : (Real.exp (z i) / ∑ j : V, Real.exp (z j)) * Real.exp (u i) =
      (Real.exp (z i) * Real.exp (u i)) / ∑ j : V, Real.exp (z j) := by ring
  have hden : (∑ j : V, Real.exp (z j) / (∑ k : V, Real.exp (z k)) * Real.exp (u j)) =
      (∑ j : V, Real.exp (z j) * Real.exp (u j)) / ∑ k : V, Real.exp (z k) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ hSne]

private lemma osc_neg (u : V → ℝ) : osc (-u) = osc u := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (-u) =
      -(Finset.univ.inf' Finset.univ_nonempty u) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      have hi := Finset.inf'_le u (Finset.mem_univ i)
      simp only [Pi.neg_apply]; linarith
    · rw [neg_le]
      refine Finset.le_inf' _ _ fun i _ => ?_
      have hi := Finset.le_sup' (-u) (Finset.mem_univ i)
      simp only [Pi.neg_apply] at hi; linarith
  have hinf : Finset.univ.inf' Finset.univ_nonempty (-u) =
      -(Finset.univ.sup' Finset.univ_nonempty u) := by
    apply le_antisymm
    · rw [le_neg]
      refine Finset.sup'_le _ _ fun i _ => ?_
      have hi := Finset.inf'_le (-u) (Finset.mem_univ i)
      simp only [Pi.neg_apply] at hi; linarith
    · refine Finset.le_inf' _ _ fun i _ => ?_
      have hi := Finset.le_sup' u (Finset.mem_univ i)
      simp only [Pi.neg_apply]; linarith
  unfold osc
  rw [hsup, hinf]
  ring

private lemma centered_bounds_of_osc (u : V → ℝ) (ε : ℝ) (hOsc : osc u ≤ 2 * ε) :
    ∃ c : ℝ, ∀ i : V, -ε ≤ u i - c ∧ u i - c ≤ ε := by
  let M := Finset.univ.sup' Finset.univ_nonempty u
  let m := Finset.univ.inf' Finset.univ_nonempty u
  refine ⟨(M + m) / 2, fun i => ?_⟩
  have hhi : u i ≤ M := Finset.le_sup' u (Finset.mem_univ i)
  have hlo : m ≤ u i := Finset.inf'_le u (Finset.mem_univ i)
  have hMm : M - m ≤ 2 * ε := hOsc
  constructor <;> linarith

private lemma tanh_half_eq_exp_ratio (ε : ℝ) :
    Real.tanh (ε / 2) = (Real.exp ε - 1) / (Real.exp ε + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h2 : Real.exp (ε / 2) * Real.exp (ε / 2) = Real.exp ε := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp (-(ε / 2)) * Real.exp (ε / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hden1 : (Real.exp (ε / 2) + Real.exp (-(ε / 2))) / 2 ≠ 0 := by positivity
  have hden2 : Real.exp ε + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2]
  nlinarith [h2, hinv, Real.exp_pos (ε / 2)]

private lemma exp_tilt_secant_le {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht1 : -ε ≤ t) (ht2 : t ≤ ε) :
    t * Real.exp t ≤ ε * (Real.cosh ε / Real.sinh ε) * Real.exp t - ε / Real.sinh ε := by
  let c : ℝ := ε * (Real.cosh ε / Real.sinh ε)
  let φ : ℝ → ℝ := fun x => (c - x) * Real.exp x - ε / Real.sinh ε
  have hderiv : ∀ x : ℝ, HasDerivAt φ ((c - 1 - x) * Real.exp x) x := by
    intro x
    have h1 : HasDerivAt (fun y => c - y) (-1 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_sub c
    have h2 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have h3 : HasDerivAt (fun y => (c - y) * Real.exp y)
        ((-1) * Real.exp x + (c - x) * Real.exp x) x := h1.mul h2
    have h4 := h3.sub (hasDerivAt_const x (ε / Real.sinh ε))
    convert h4 using 1
    ring
  have hphi_neg : φ (-ε) = 0 := by
    simp only [φ, c, Real.cosh_eq, Real.sinh_eq]
    have hex : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
    have hne : Real.exp ε - Real.exp (-ε) ≠ 0 := by
      have : Real.exp (-ε) < Real.exp ε := Real.exp_lt_exp.mpr (by linarith)
      linarith
    field_simp [hne]
    nlinarith [hex]
  have hphi_pos : φ ε = 0 := by
    simp only [φ, c, Real.cosh_eq, Real.sinh_eq]
    have hex : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
    have hne : Real.exp ε - Real.exp (-ε) ≠ 0 := by
      have : Real.exp (-ε) < Real.exp ε := Real.exp_lt_exp.mpr (by linarith)
      linarith
    field_simp [hne]
    nlinarith [hex]
  have hphi_nonneg : 0 ≤ φ t := by
    by_cases hle : t ≤ c - 1
    · have hmono : MonotoneOn φ (Set.Icc (-ε) t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (-ε) t)
        · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hderiv x).deriv]
          exact mul_nonneg (by linarith [hx.2]) (le_of_lt (Real.exp_pos x))
      have := hmono ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
      linarith [hphi_neg]
    · have hgt : c - 1 < t := lt_of_not_ge hle
      have hanti : AntitoneOn φ (Set.Icc t ε) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t ε)
        · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hderiv x).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.1, hgt]) (le_of_lt (Real.exp_pos x))
      have := hanti ⟨le_rfl, ht2⟩ ⟨ht2, le_rfl⟩ ht2
      linarith [hphi_pos]
  simp only [φ, c] at hphi_nonneg
  linarith

/-- **Exact Birkhoff–Hilbert Softmax TV Bound (`tv_softmax_le_tanh_half`)** `[PROVED in Lean 4]`. -/
theorem tv_softmax_le_tanh_half
    (z Δz : V → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (hOsc : osc Δz ≤ 2 * ε) :
    tvDist (softmax (z + Δz)) (softmax z) ≤ Real.tanh (ε / 2) := by
  classical
  rcases centered_bounds_of_osc Δz ε hOsc with ⟨c, hc⟩
  let u : V → ℝ := fun i => Δz i - c
  have hshift : softmax (z + Δz) = softmax (z + u) := by
    have heq : z + Δz = fun i => (z + u) i + c := by funext i; simp only [Pi.add_apply, u]; ring
    rw [heq, softmax_shift]
  rw [hshift]
  let p := softmax z
  let q := softmax (z + u)
  let A : Finset V := Finset.univ.filter (fun i => p i ≤ q i)
  let B : Finset V := Finset.univ.filter (fun i => ¬ (p i ≤ q i))
  have hpart : ∀ f : V → ℝ, ∑ i : V, f i = (∑ i ∈ A, f i) + (∑ i ∈ B, f i) := fun f =>
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => p i ≤ q i) f).symm
  have hdiff_zero : (∑ i ∈ A, (q i - p i)) + (∑ i ∈ B, (q i - p i)) = 0 := by
    rw [← hpart (fun i => q i - p i), Finset.sum_sub_distrib, softmax_sum_one, softmax_sum_one,
      sub_self]
  have htv_eq : tvDist q p = (∑ i ∈ A, q i) - (∑ i ∈ A, p i) := by
    unfold tvDist
    rw [hpart (fun i => |q i - p i|)]
    have hA : ∑ i ∈ A, |q i - p i| = ∑ i ∈ A, (q i - p i) :=
      Finset.sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
    have hB : ∑ i ∈ B, |q i - p i| = -(∑ i ∈ B, (q i - p i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hi).2))
    rw [hA, hB]
    have hsub : ∑ i ∈ A, (q i - p i) = (∑ i ∈ A, q i) - (∑ i ∈ A, p i) := Finset.sum_sub_distrib _ _
    linarith
  rw [htv_eq]
  let w : ℝ := ∑ i ∈ A, p i
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun i _ => le_of_lt (softmax_pos z i)
  have hwB : ∑ i ∈ B, p i = 1 - w := by
    have h1 := hpart p; rw [softmax_sum_one] at h1; linarith
  have hw1 : w ≤ 1 := by
    have hB0 : 0 ≤ ∑ i ∈ B, p i := Finset.sum_nonneg fun i _ => le_of_lt (softmax_pos z i)
    linarith
  let numA : ℝ := ∑ i ∈ A, p i * Real.exp (u i)
  let numB : ℝ := ∑ i ∈ B, p i * Real.exp (u i)
  have hZ_eq : ∑ j : V, p j * Real.exp (u j) = numA + numB := hpart (fun j => p j * Real.exp (u j))
  have hZ_pos : 0 < numA + numB := by
    rw [← hZ_eq]
    exact Finset.sum_pos (fun j _ => mul_pos (softmax_pos z j) (Real.exp_pos _)) Finset.univ_nonempty
  have hQA : ∑ i ∈ A, q i = numA / (numA + numB) := by
    have hq_sum : ∑ i ∈ A, q i = ∑ i ∈ A, (p i * Real.exp (u i)) / (numA + numB) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hZ_eq]; exact softmax_tilt z u i
    rw [hq_sum, ← Finset.sum_div]
  rw [hQA]
  let a : ℝ := Real.exp ε
  have ha1 : 1 ≤ a := Real.one_le_exp hε
  have ha_pos : 0 < a := Real.exp_pos ε
  have hnumA_le : numA ≤ w * a := by
    calc numA = ∑ i ∈ A, p i * Real.exp (u i) := rfl
      _ ≤ ∑ i ∈ A, p i * a := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hc i).2) (le_of_lt (softmax_pos z i))
      _ = w * a := by rw [← Finset.sum_mul]
  have hnumB_ge : (1 - w) * a⁻¹ ≤ numB := by
    have hinv : a⁻¹ = Real.exp (-ε) := (Real.exp_neg ε).symm
    calc (1 - w) * a⁻¹ = (∑ i ∈ B, p i) * Real.exp (-ε) := by rw [hwB, hinv]
      _ = ∑ i ∈ B, p i * Real.exp (-ε) := by rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ B, p i * Real.exp (u i) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hc i).1) (le_of_lt (softmax_pos z i))
      _ = numB := rfl
  have hden_pos : 0 < w * a + (1 - w) * a⁻¹ := by
    have h1 : 0 < a⁻¹ := inv_pos.mpr ha_pos
    have hle : a⁻¹ ≤ a := le_trans (inv_le_one_of_one_le₀ ha1) ha1
    nlinarith
  have hfrac_le : numA / (numA + numB) ≤ (w * a) / (w * a + (1 - w) * a⁻¹) := by
    rw [div_le_div_iff₀ hZ_pos hden_pos]
    have hmul : numA * ((1 - w) * a⁻¹) ≤ (w * a) * numB :=
      mul_le_mul hnumA_le hnumB_ge (mul_nonneg (by linarith) (le_of_lt (inv_pos.mpr ha_pos)))
        (mul_nonneg hw0 (le_of_lt ha_pos))
    nlinarith
  rw [tanh_half_eq_exp_ratio ε]
  have halg : (w * a) / (w * a + (1 - w) * a⁻¹) - w ≤ (a - 1) / (a + 1) := by
    have hden2 : 0 < a + 1 := by linarith
    have hden3 : 0 < w * a ^ 2 + (1 - w) := by
      have : 0 < a * (w * a + (1 - w) * a⁻¹) := mul_pos ha_pos hden_pos
      have hrew : a * (w * a + (1 - w) * a⁻¹) = w * a ^ 2 + (1 - w) := by
        field_simp [ne_of_gt ha_pos]
      linarith
    have hrew_lhs : (w * a) / (w * a + (1 - w) * a⁻¹) - w =
        (w * (1 - w) * (a ^ 2 - 1)) / (w * a ^ 2 + (1 - w)) := by
      field_simp [ne_of_gt ha_pos, ne_of_gt hden_pos, ne_of_gt hden3]
      ring
    rw [hrew_lhs, div_le_div_iff₀ hden3 hden2]
    have hsq : 0 ≤ (w * (a + 1) - 1) ^ 2 * (a - 1) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  linarith

private lemma kl_softmax_fwd_le_langevinKL
    (z Δz : V → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (hOsc : osc Δz ≤ 2 * ε) :
    klDiv (softmax (z + Δz)) (softmax z) ≤ langevinKL ε := by
  rcases centered_bounds_of_osc Δz ε hOsc with ⟨c, hc⟩
  let u : V → ℝ := fun i => Δz i - c
  have hshift : softmax (z + Δz) = softmax (z + u) := by
    have heq : z + Δz = fun i => (z + u) i + c := by funext i; simp only [Pi.add_apply, u]; ring
    rw [heq, softmax_shift]
  rw [hshift]
  by_cases h0 : ε = 0
  · subst h0
    have hu0 : u = 0 := by funext i; have hi := hc i; simp only [u, Pi.zero_apply]; linarith
    rw [hu0, add_zero]
    simp only [klDiv, langevinKL, le_refl, ↓reduceIte]
    have hterm : ∀ i : V, softmax z i * Real.log (softmax z i / softmax z i) = 0 := fun i => by
      rw [div_self (ne_of_gt (softmax_pos z i)), Real.log_one, mul_zero]
    simp only [hterm, Finset.sum_const_zero, le_refl]
  · have hpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm h0)
    have hspos : 0 < Real.sinh ε := Real.sinh_pos_iff.mpr hpos
    let p := softmax z
    let q := softmax (z + u)
    let Z : ℝ := ∑ j : V, p j * Real.exp (u j)
    have hZpos : 0 < Z :=
      Finset.sum_pos (fun j _ => mul_pos (softmax_pos z j) (Real.exp_pos _)) Finset.univ_nonempty
    have hkl_eq : klDiv q p = (∑ i : V, q i * u i) - Real.log Z := by
      unfold klDiv
      have hterm : ∀ i : V, q i * Real.log (q i / p i) = q i * u i - q i * Real.log Z := fun i => by
        have hqi : q i = p i * Real.exp (u i) / Z := softmax_tilt z u i
        have hratio : q i / p i = Real.exp (u i) / Z := by
          have hpi_ne : p i ≠ 0 := ne_of_gt (softmax_pos z i)
          have hZ_ne : Z ≠ 0 := ne_of_gt hZpos
          rw [hqi]
          field_simp [hpi_ne, hZ_ne]
        rw [hratio, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZpos), Real.log_exp]; ring
      calc ∑ i : V, q i * Real.log (q i / p i)
          = ∑ i : V, (q i * u i - q i * Real.log Z) := Finset.sum_congr rfl fun i _ => hterm i
        _ = (∑ i : V, q i * u i) - (∑ i : V, q i * Real.log Z) := Finset.sum_sub_distrib _ _
        _ = (∑ i : V, q i * u i) - (∑ i : V, q i) * Real.log Z := by rw [← Finset.sum_mul]
        _ = (∑ i : V, q i * u i) - Real.log Z := by rw [softmax_sum_one, one_mul]
    rw [hkl_eq]
    have hnum_le : ∑ i : V, p i * (u i * Real.exp (u i)) ≤
        ε * (Real.cosh ε / Real.sinh ε) * Z - ε / Real.sinh ε := by
      calc ∑ i : V, p i * (u i * Real.exp (u i))
          ≤ ∑ i : V, p i * (ε * (Real.cosh ε / Real.sinh ε) * Real.exp (u i) - ε / Real.sinh ε) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (exp_tilt_secant_le hpos (hc i).1 (hc i).2) (le_of_lt (softmax_pos z i))
        _ = (∑ i : V, ε * (Real.cosh ε / Real.sinh ε) * (p i * Real.exp (u i))) -
              (∑ i : V, p i * (ε / Real.sinh ε)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ = ε * (Real.cosh ε / Real.sinh ε) * Z - (∑ i : V, p i) * (ε / Real.sinh ε) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = ε * (Real.cosh ε / Real.sinh ε) * Z - ε / Real.sinh ε := by
            rw [softmax_sum_one, one_mul]
    have hq_sum_eq : ∑ i : V, q i * u i = (∑ i : V, p i * (u i * Real.exp (u i))) / Z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show q i = p i * Real.exp (u i) / Z from softmax_tilt z u i]; ring
    have hq_le : ∑ i : V, q i * u i ≤ ε * (Real.cosh ε / Real.sinh ε) - ε / (Z * Real.sinh ε) := by
      rw [hq_sum_eq]
      have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt hZpos)
      have hrew : (ε * (Real.cosh ε / Real.sinh ε) * Z - ε / Real.sinh ε) / Z =
          ε * (Real.cosh ε / Real.sinh ε) - ε / (Z * Real.sinh ε) := by
        field_simp [ne_of_gt hZpos, ne_of_gt hspos]
      linarith
    have hx_pos : 0 < ε / (Z * Real.sinh ε) := div_pos hpos (mul_pos hZpos hspos)
    have hlog_ineq : Real.log (ε / (Z * Real.sinh ε)) ≤ ε / (Z * Real.sinh ε) - 1 :=
      Real.log_le_sub_one_of_pos hx_pos
    have hlog_split : Real.log (ε / (Z * Real.sinh ε)) =
        -Real.log Z - Real.log (Real.sinh ε / ε) := by
      rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (mul_pos hZpos hspos)),
        Real.log_mul (ne_of_gt hZpos) (ne_of_gt hspos),
        Real.log_div (ne_of_gt hspos) (ne_of_gt hpos)]
      ring
    simp only [langevinKL, not_le.mpr hpos, ↓reduceIte]
    linarith

/-- **Exact Dimension-Free Langevin–Hilbert Softmax KL Bound (`kl_softmax_le_langevinKL`)**
`[PROVED in Lean 4]`. -/
theorem kl_softmax_le_langevinKL
    (z Δz : V → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (hOsc : osc Δz ≤ 2 * ε) :
    klDiv (softmax (z + Δz)) (softmax z) ≤ langevinKL ε ∧
    klDiv (softmax z) (softmax (z + Δz)) ≤ langevinKL ε := by
  refine ⟨kl_softmax_fwd_le_langevinKL z Δz ε hε hOsc, ?_⟩
  have hOsc_neg : osc (-Δz) ≤ 2 * ε := by rw [osc_neg]; exact hOsc
  have hback := kl_softmax_fwd_le_langevinKL (z + Δz) (-Δz) ε hε hOsc_neg
  simpa [add_neg_cancel_right] using hback

/-- **Exact Kantorovich / Lorentz Bhattacharyya Fidelity Floor (`bhattacharyya_softmax_ge_sech_half`)**
`[PROVED in Lean 4]`. -/
theorem bhattacharyya_softmax_ge_sech_half
    (z Δz : V → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (hOsc : osc Δz ≤ 2 * ε) :
    (Real.cosh (ε / 2))⁻¹ ≤ bhattacharyya (softmax (z + Δz)) (softmax z) := by
  have _ := hε
  rcases centered_bounds_of_osc Δz ε hOsc with ⟨c, hc⟩
  let u : V → ℝ := fun i => Δz i - c
  have hshift : softmax (z + Δz) = softmax (z + u) := by
    have heq : z + Δz = fun i => (z + u) i + c := by funext i; simp only [Pi.add_apply, u]; ring
    rw [heq, softmax_shift]
  rw [hshift]
  let p := softmax z
  let Y : V → ℝ := fun i => Real.exp (u i / 2)
  let Z : ℝ := ∑ j : V, p j * Real.exp (u j)
  let S_sum : ℝ := ∑ j : V, p j * Y j
  have hY_pos : ∀ i : V, 0 < Y i := fun _ => Real.exp_pos _
  have hY_sq : ∀ i : V, Y i ^ 2 = Real.exp (u i) := fun i => by
    simp only [Y, sq, ← Real.exp_add]; congr 1; ring
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun j _ => mul_pos (softmax_pos z j) (Real.exp_pos _)) Finset.univ_nonempty
  have hBC_eq : bhattacharyya (softmax (z + u)) p = S_sum / Real.sqrt Z := by
    unfold bhattacharyya
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [softmax_tilt z u i]
    have hrew : (p i * Real.exp (u i)) / Z * p i = (p i * Y i) ^ 2 / Z := by
      rw [mul_pow, hY_sq i]; ring
    rw [hrew, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (le_of_lt (softmax_pos z i)) (le_of_lt (hY_pos i)))]
  rw [hBC_eq]
  let a : ℝ := Real.exp (ε / 2)
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_inv : a⁻¹ = Real.exp (-(ε / 2)) := (Real.exp_neg (ε / 2)).symm
  have hpt : ∀ i : V, Y i ^ 2 + 1 ≤ 2 * Real.cosh (ε / 2) * Y i := fun i => by
    have hhi : Y i ≤ a := Real.exp_le_exp.mpr (by linarith [(hc i).2])
    have hlo : a⁻¹ ≤ Y i := by rw [ha_inv]; exact Real.exp_le_exp.mpr (by linarith [(hc i).1])
    have hprod : 0 ≤ (a - Y i) * (Y i - a⁻¹) := mul_nonneg (by linarith) (by linarith)
    have hcosh : 2 * Real.cosh (ε / 2) = a + a⁻¹ := by rw [Real.cosh_eq, ha_inv]; ring
    have ha_mul : a * a⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt ha_pos)
    rw [hcosh]; nlinarith
  have hsum_le : Z + 1 ≤ 2 * Real.cosh (ε / 2) * S_sum := by
    have h1 : ∑ i : V, p i * (Y i ^ 2 + 1) ≤ ∑ i : V, p i * (2 * Real.cosh (ε / 2) * Y i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (le_of_lt (softmax_pos z i))
    have hL : ∑ i : V, p i * (Y i ^ 2 + 1) = Z + 1 := by
      calc ∑ i : V, p i * (Y i ^ 2 + 1)
          = ∑ i : V, (p i * Real.exp (u i) + p i) :=
            Finset.sum_congr rfl fun i _ => by rw [hY_sq i]; ring
        _ = Z + ∑ i : V, p i := Finset.sum_add_distrib
        _ = Z + 1 := by rw [softmax_sum_one]
    have hR : ∑ i : V, p i * (2 * Real.cosh (ε / 2) * Y i) = 2 * Real.cosh (ε / 2) * S_sum := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hamgm : 2 * Real.sqrt Z ≤ Z + 1 := by
    have hsq := sq_nonneg (Real.sqrt Z - 1)
    rw [sub_sq, Real.sq_sqrt (le_of_lt hZ_pos)] at hsq
    linarith
  have hcosh_pos : 0 < Real.cosh (ε / 2) := Real.cosh_pos _
  have hsqrtZ_pos : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZ_pos
  rw [inv_eq_one_div, div_le_div_iff₀ hcosh_pos hsqrtZ_pos]
  linarith

/-- **Unified Track-5 Capstone (`lemmaCPlus_subspace_localized_softmax_theorem`)**
`[PROVED in Lean 4]`:
Combines Angle 1 (Cone-Constrained RMSNorm Input Geometry + exact `0` off-cone gating) and
Angle 2 (Sparse-Support Zero-Sum Gauge + Relativistic Softmax TV/KL/Bhattacharyya bounds) over the
ENTIRE vocabulary `V` (e.g., `|V| = 152,064`, `|S_tok| ≤ 256`, `d = 3,584`):
For EVERY pre-norm state `y ∈ ℝ^d` (both inside AND outside the `16D` OOF subspace cone!):
  1. `osc_V(Δz_gated(y)) ≤ W` (`= 0` whenever `gate = false`!)
  2. `TV(softmax(z + Δz_gated(y)), softmax(z)) ≤ tanh(W / 4)`
  3. `KL(softmax(z + Δz_gated(y)) ‖ softmax(z)) ≤ langevinKL(W / 2)` (and reverse KL!)
  4. `BC(softmax(z + Δz_gated(y)), softmax(z)) ≥ (cosh(W / 4))⁻¹`. -/
theorem lemmaCPlus_subspace_localized_softmax_theorem
    {d : ℕ} (S : OrthoSubspaceSplit d) (S_tok : Finset V) (hne : S_tok.Nonempty)
    (ΔW : V → Fin d → ℝ) (Δc : V → ℝ) (g y : Fin d → ℝ) (z : V → ℝ)
    (D γ σ W : ℝ) (gate : Bool)
    (hD : 0 < D) (hsD : ∑ j : Fin d, y j ^ 2 ≤ (d : ℝ) * D)
    (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) (hunit : γ ^ 2 + σ ^ 2 = 1) (hW : 0 ≤ W)
    (hgate_sound : gate = true → InAdmittedCone S γ (rmsnormUnitPre y D))
    (hzeroW : ∀ v : V, v ∉ S_tok → ∀ i : Fin d, ΔW v i = 0)
    (hzeroC : ∀ v : V, v ∉ S_tok → Δc v = 0)
    (hsumW  : ∀ i : Fin d, ∑ u ∈ S_tok, ΔW u i = 0)
    (hsumC  : ∑ u ∈ S_tok, Δc u = 0)
    (hcert  : ∀ u ∈ S_tok, ∀ v ∈ S_tok, lemmaCPlusPairBound S γ σ ΔW Δc g u v ≤ W) :
    let Δz : V → ℝ := gatedLogitShift gate ΔW Δc (rmsnormState g y D)
    osc Δz ≤ W ∧
    tvDist (softmax (z + Δz)) (softmax z) ≤ Real.tanh (W / 4) ∧
    klDiv (softmax (z + Δz)) (softmax z) ≤ langevinKL (W / 2) ∧
    klDiv (softmax z) (softmax (z + Δz)) ≤ langevinKL (W / 2) ∧
    (Real.cosh (W / 4))⁻¹ ≤ bhattacharyya (softmax (z + Δz)) (softmax z) := by
  intro Δz
  have hosc_le : osc Δz ≤ W := by
    cases hgb : gate
    · -- Off-cone (`gate = false`): Δz ≡ 0, osc = 0 ≤ W!
      rw [osc_le_iff_pairwise]
      intro i j
      simp only [Δz, hgb, lemmaCPlus_outside_cone_zero_osc]
      exact hW
    · -- On-cone (`gate = true`): zero-sum sparse support collapse + Angle 1 cone bound!
      have hcone := hgate_sound hgb
      have hΔz_zero : ∀ v : V, v ∉ S_tok → Δz v = 0 := by
        intro v hv
        simp only [Δz, hgb, gatedLogitShift, ↓reduceIte, logitShiftReal, innerProd,
          hzeroW v hv, hzeroC v hv, zero_mul, Finset.sum_const_zero, add_zero]
      have hΔz_sum : ∑ u ∈ S_tok, Δz u = 0 := by
        simp only [Δz, hgb, gatedLogitShift, ↓reduceIte, logitShiftReal, innerProd]
        rw [Finset.sum_add_distrib, hsumC, add_zero, Finset.sum_comm]
        have hinner : ∀ i : Fin d,
            ∑ u ∈ S_tok, ΔW u i * rmsnormState g y D i = 0 := fun i => by
          rw [← Finset.sum_mul, hsumW i, zero_mul]
        simp [hinner]
      rw [osc_sparse_zero_sum_eq_sub_osc S_tok hne Δz hΔz_zero hΔz_sum]
      obtain ⟨u_hi, hu_hi_mem, hu_hi_eq⟩ := Finset.exists_mem_eq_sup' hne Δz
      obtain ⟨u_lo, hu_lo_mem, hu_lo_eq⟩ := Finset.exists_mem_eq_inf' hne Δz
      rw [hu_hi_eq, hu_lo_eq]
      have hpair_cone := lemmaCPlus_gain_weighted_cone_rmsnorm_certificate S ΔW Δc g y D γ σ
        hD hsD hγ hσ hunit hcone u_hi u_lo
      have hcap := hcert u_hi hu_hi_mem u_lo hu_lo_mem
      simp only [Δz, hgb, gatedLogitShift, ↓reduceIte]
      linarith
  have hε : 0 ≤ W / 2 := by linarith
  have h2ε : osc Δz ≤ 2 * (W / 2) := by linarith
  have hhalf : (W / 2) / 2 = W / 4 := by ring
  have htv := tv_softmax_le_tanh_half z Δz (W / 2) hε h2ε
  have hkl := kl_softmax_le_langevinKL z Δz (W / 2) hε h2ε
  have hbc := bhattacharyya_softmax_ge_sech_half z Δz (W / 2) hε h2ε
  rw [hhalf] at htv hbc
  exact ⟨hosc_le, htv, hkl.1, hkl.2, hbc⟩

end SoftmaxAndSparseSupport

/-! ## Part III · Machine-Proved Obstruction Counterexamples (Why Naive Fixes Fail) -/

/-- **Obstruction 1 (`obstruction_naive_cone_triangle_looser_than_euclid`)** `[OBSTRUCTION]`:
Separately bounding `‖x_∥‖₂ ≤ R` and `‖x_⊥‖₂ ≤ R sin θ` gives `R (A + σ B)`, which for
`A = 3, B = 4` (`‖a‖₂ = 5`) and `γ = 3/5, σ = 4/5` evaluates to `31/5 = 6.2 > 5.0` —
**strictly looser** than unconstrained Cauchy–Schwarz, whereas `coneDualNorm` equals `5`! -/
theorem obstruction_naive_cone_triangle_looser_than_euclid :
    let A : ℝ := 3
    let B : ℝ := 4
    let γ : ℝ := 3 / 5
    let σ : ℝ := 4 / 5
    Real.sqrt (A ^ 2 + B ^ 2) = 5 ∧
    coneDualNorm γ σ A B = 5 ∧
    A + σ * B = 31 / 5 ∧
    Real.sqrt (A ^ 2 + B ^ 2) < A + σ * B := by
  dsimp only
  have h5 : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    have h25 : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]
  unfold coneDualNorm
  refine ⟨h5, ?_, by norm_num, ?_⟩
  · rw [h5]; norm_num
  · rw [h5]; norm_num

/-- **Obstruction 2 (`obstruction_uncentered_sparse_support_common_mode_blowup`)** `[OBSTRUCTION]`:
Without zero-sum gauge centering on `S_tok = {0, 1} ⊂ Fin 3`, `Δz = ![10, 49/5, 0]` has internal
`S_tok` oscillation `10 - 49/5 = 1/5 = 0.20` nats (`< 0.50` nats!), YET its true full-vocabulary
oscillation against untouched token `2` (`Δz₂ = 0`) blows up `50×` to `10` nats! Subtracting the
`S_tok` mean `99/10` (`Δz_centered = ![1/10, -1/10, 0]`) preserves `Δz₀ - Δz₁ = 1/5` identically
while collapsing `osc_V` from `10` nats down to `1/5 = 0.20` nats. -/
theorem obstruction_uncentered_sparse_support_common_mode_blowup :
    let Δz_raw : Fin 3 → ℝ := ![10, 49 / 5, 0]
    let Δz_centered : Fin 3 → ℝ := ![1 / 10, -1 / 10, 0]
    (Δz_raw 0 - Δz_raw 1 = 1 / 5) ∧
    (osc Δz_raw = 10) ∧
    (Δz_centered 0 - Δz_centered 1 = Δz_raw 0 - Δz_raw 1) ∧
    (osc Δz_centered = 1 / 5) := by
  dsimp only
  have hraw : osc (![10, 49 / 5, 0] : Fin 3 → ℝ) = 10 := by
    apply le_antisymm
    · rw [osc_le_iff_pairwise]
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · unfold osc
      have h1 : (10 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (![10, 49 / 5, 0] : Fin 3 → ℝ) :=
        Finset.le_sup' (![10, 49 / 5, 0] : Fin 3 → ℝ) (Finset.mem_univ 0)
      have h2 : Finset.univ.inf' Finset.univ_nonempty (![10, 49 / 5, 0] : Fin 3 → ℝ) ≤ 0 :=
        Finset.inf'_le (![10, 49 / 5, 0] : Fin 3 → ℝ) (Finset.mem_univ 2)
      linarith
  have hcent : osc (![1 / 10, -1 / 10, 0] : Fin 3 → ℝ) = 1 / 5 := by
    apply le_antisymm
    · rw [osc_le_iff_pairwise]
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · unfold osc
      have h1 : (1 / 10 : ℝ) ≤
          Finset.univ.sup' Finset.univ_nonempty (![1 / 10, -1 / 10, 0] : Fin 3 → ℝ) :=
        Finset.le_sup' (![1 / 10, -1 / 10, 0] : Fin 3 → ℝ) (Finset.mem_univ 0)
      have h2 : Finset.univ.inf' Finset.univ_nonempty (![1 / 10, -1 / 10, 0] : Fin 3 → ℝ) ≤
          -1 / 10 :=
        Finset.inf'_le (![1 / 10, -1 / 10, 0] : Fin 3 → ℝ) (Finset.mem_univ 1)
      linarith
  exact ⟨by norm_num, hraw, by norm_num, hcent⟩

/-- **Obstruction 3 (`obstruction_argmax_flip_requires_osc_ge_base_gap`)** `[OBSTRUCTION]`:
No additive logit perturbation `Δz` with `osc_V(Δz) ≤ W` can ever flip `argmax` from `u_old` to
`u_new` on a query whose frozen base model prefers `u_old` by margin `z(u_old) - z(u_new) > W`. -/
theorem obstruction_argmax_flip_requires_osc_ge_base_gap
    {V : Type*} [Fintype V] [Nonempty V]
    (z Δz : V → ℝ) (u_old u_new : V) (W : ℝ)
    (hosc : osc Δz ≤ W) (hgap : W < z u_old - z u_new) :
    (z + Δz) u_new < (z + Δz) u_old := by
  have hpair : Δz u_new - Δz u_old ≤ W := (osc_le_iff_pairwise.mp hosc) u_new u_old
  simp only [Pi.add_apply]
  linarith

end Jubilee.LemmaCPlus

/-! ## Part IV · 1:1 `#print axioms` Audit for Every Public Theorem -/
#print axioms Jubilee.LemmaCPlus.pythagoras_subspace_split
#print axioms Jubilee.LemmaCPlus.innerProd_subspace_split
#print axioms Jubilee.LemmaCPlus.cone_bilinear_le_coneDualNorm
#print axioms Jubilee.LemmaCPlus.coneDualNorm_le_euclid
#print axioms Jubilee.LemmaCPlus.coneDualNorm_strict_lt_euclid
#print axioms Jubilee.LemmaCPlus.coneDualNorm_attained_on_cone
#print axioms Jubilee.LemmaCPlus.innerProd_le_coneDualNorm_of_inAdmittedCone
#print axioms Jubilee.LemmaCPlus.lemmaCPlus_outside_cone_zero_osc
#print axioms Jubilee.LemmaCPlus.centered_anchor_logit_diff
#print axioms Jubilee.LemmaCPlus.lemmaCPlus_gain_weighted_cone_rmsnorm_certificate
#print axioms Jubilee.LemmaCPlus.lemmaCPlus_le_gainWeightedCert
#print axioms Jubilee.LemmaCPlus.lemmaCPlus_strict_tightening_witness
#print axioms Jubilee.LemmaCPlus.osc_sparse_support_collapse
#print axioms Jubilee.LemmaCPlus.osc_sparse_zero_sum_eq_sub_osc
#print axioms Jubilee.LemmaCPlus.output_subspace_logit_diff
#print axioms Jubilee.LemmaCPlus.tv_softmax_le_tanh_half
#print axioms Jubilee.LemmaCPlus.kl_softmax_le_langevinKL
#print axioms Jubilee.LemmaCPlus.bhattacharyya_softmax_ge_sech_half
#print axioms Jubilee.LemmaCPlus.lemmaCPlus_subspace_localized_softmax_theorem
#print axioms Jubilee.LemmaCPlus.obstruction_naive_cone_triangle_looser_than_euclid
#print axioms Jubilee.LemmaCPlus.obstruction_uncentered_sparse_support_common_mode_blowup
#print axioms Jubilee.LemmaCPlus.obstruction_argmax_flip_requires_osc_ge_base_gap
