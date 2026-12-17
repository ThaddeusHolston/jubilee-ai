import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# V6-M19 — Wall 4: Compact Ellipsoid Full-Covariance Frame & Conformal Gate

Jubilee AI v6.0 · Operation Final Horizon · Stage-2 miner V6-M19 / 36 (Claude, Wall 4).

Inherits BOTH Wall-4 Stage-1 scouts and does NOT re-prove them unchanged:
* `V6C04.adversarial_radius_exact` / `W4.sharp_radius` proved the outer radius
  `ρ*² = δ²R² + τ·max(1, δ²)` for a DIAGONAL precision `w_i = D_i⁻²` (axis-aligned frame).
* `V5-M17` (`calibrate_conformal_threshold`, engine v5.2) ships `k = ⌈(1-α)(m+1)⌉`
  without a machine-checked finite-sample statement.

This module proves the sharper generalisation, converses, countermodels and the bridge:

Part A (full-covariance frame). Tangent precision `P` is an ARBITRARY real matrix
(`quad P c = cᵀ P c`; no symmetry/diagonality assumed). With the spectral constant
`T` (`= λ_max(Σ) = 1/λ_min(P)` for SPD `P`) expressed as `SpectralBound P T : ∀ c, ‖c‖² ≤ T·cᵀPc`:
* `radius_upper` / `radius_attained` / `radius_exact` — `Upper == Lower`:
  `sup {‖c‖² + ‖q‖² : dcF ≤ τ} = T·R² + τ·max(1, T)`, attained ON the boundary `dcF = τ`;
* `radius_law_iff_spectral` — CONVERSE: the radius law holds at every threshold IFF the
  spectral bound holds (the spectral constant is necessary, not just sufficient);
* `spectral_least` — `T` is the LEAST admissible constant once an eigen-attainer exists;
* `quad_frame`, `nsq_frame`, `dcF_frame`, `spectral_frame` — exact invariance under any
  orthogonal change of tangent frame `c ↦ Oᵀc`, `P ↦ OᵀPO` (full-cov = rotated diagonal);
* `quad_diagonal` — Stage-1's diagonal model is the special case `P = diag w`;
* COUNTERMODEL `diagonal_law_fails`: for the non-diagonal `Pfull` the axis-wise Stage-1
  constants (`max 1/P_ii = 9/5`, `max Σ_ii = 5`) both UNDERSTATE the true `T = 9`; an
  accepted point has `‖y‖² = 18 > 10 > 18/5`.

Part B (exact finite-sample conformal gate).
* `coveredCount_exact` — for ANY `N` distinct exchangeable scores and `k ≤ N`, the test
  slot is covered (`#{j : z_j < z_i} < k`) for EXACTLY `k` of the `N` slots, hence coverage
  `= k/N` exactly (no inequality slack);
* `conformal_k_bracket` — `k = ⌈(1-α)N⌉₊` gives `1-α ≤ k/N < 1-α + 1/N` and `k ≤ N`;
* `accept_iff_le` — the rank gate equals `s ≤ τ̂ = cal_(k)` (the `k`-th order statistic);
* `coveredCount_perm`, `acceptL_perm`, `hot_eq_cold_cal` — `k!` order invariance and
  `Hot == Cold` calibration-point excision;
* COUNTERMODELS: `ties_break_exactness` (tied scores: coverage `3/3`, not `1/3`) and
  `naive_quantile_undercovers` (`⌈(1-α)n⌉` without `+1`: `9/11 < 0.9`).

Bridge: `conformal_radius_exact` — the conformal gate on the full-covariance score has
outer radius EXACTLY `T·R² + τ̂·max(1, T)`; instance `witness_conformal_bridge` (`= 36`).

Standard axioms only; no proof holes, no custom axioms, no kernel-bypassing evaluation.
All statements concern the models defined here; the runtime refinement is checked
numerically by `verify.py` (`[EMPIRICAL CPU]`), live GPU claims are `[UNMEASURED - ABSTAIN]`.
-/

set_option autoImplicit false

noncomputable section

namespace V6M19

open Matrix Finset

/-! ## Part A — full-covariance compact score -/

section PartA

variable {r m : ℕ}

/-- Squared Euclidean norm. -/
def nsq {k : ℕ} (v : Fin k → ℝ) : ℝ := v ⬝ᵥ v

/-- Full-covariance in-subspace Mahalanobis energy `cᵀ P c` (`P` = tangent precision). -/
def quad (P : Matrix (Fin r) (Fin r) ℝ) (c : Fin r → ℝ) : ℝ := c ⬝ᵥ (P *ᵥ c)

/-- Full-covariance compact tube-plus-ellipsoid score. -/
def dcF (P : Matrix (Fin r) (Fin r) ℝ) (R : ℝ) (c : Fin r → ℝ) (q : Fin m → ℝ) : ℝ :=
  nsq q + max 0 (quad P c - R ^ 2)

/-- Outer radius `T·R² + τ·max(1, T)`. -/
def outer (T R τ : ℝ) : ℝ := T * R ^ 2 + τ * max 1 T

/-- Spectral constant: `‖c‖² ≤ T·cᵀPc` for all `c` (i.e. `T ≥ λ_max(Σ) = 1/λ_min(P)`). -/
def SpectralBound (P : Matrix (Fin r) (Fin r) ℝ) (T : ℝ) : Prop :=
  ∀ c : Fin r → ℝ, nsq c ≤ T * quad P c

theorem nsq_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ nsq v := by
  unfold nsq
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

theorem nsq_zero {k : ℕ} : nsq (0 : Fin k → ℝ) = 0 := by simp [nsq]

theorem nsq_smul {k : ℕ} (t : ℝ) (v : Fin k → ℝ) : nsq (t • v) = t ^ 2 * nsq v := by
  simp only [nsq, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem nsq_single {k : ℕ} (j : Fin k) (a : ℝ) : nsq (Pi.single j a) = a ^ 2 := by
  unfold nsq
  rw [dotProduct_single, Pi.single_eq_same, sq]

theorem quad_smul (P : Matrix (Fin r) (Fin r) ℝ) (t : ℝ) (c : Fin r → ℝ) :
    quad P (t • c) = t ^ 2 * quad P c := by
  simp only [quad, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem quad_zero (P : Matrix (Fin r) (Fin r) ℝ) : quad P 0 = 0 := by simp [quad]

/-- Stage-1's diagonal model is the special case `P = diag w`. -/
theorem quad_diagonal (w c : Fin r → ℝ) : quad (diagonal w) c = ∑ i, w i * c i ^ 2 := by
  simp only [quad, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Inside the full-covariance ellipsoid the score is the plain quotient residual. -/
theorem dcF_inside (P : Matrix (Fin r) (Fin r) ℝ) (R : ℝ) (c : Fin r → ℝ) (q : Fin m → ℝ)
    (h : quad P c ≤ R ^ 2) : dcF P R c q = nsq q := by
  unfold dcF
  rw [max_eq_left (by linarith)]
  ring

/-- Exact bounded-paraphrase invariance for arbitrary full-covariance frames. -/
theorem paraphrase_invariant_full (P : Matrix (Fin r) (Fin r) ℝ) (R : ℝ) (c c' : Fin r → ℝ)
    (q : Fin m → ℝ) (h : quad P c ≤ R ^ 2) (h' : quad P c' ≤ R ^ 2) :
    dcF P R c q = dcF P R c' q := by
  rw [dcF_inside P R c q h, dcF_inside P R c' q h']

/-- UPPER half of the full-covariance radius law. -/
theorem radius_upper (P : Matrix (Fin r) (Fin r) ℝ) (R T τ : ℝ) (hT : 0 ≤ T)
    (hS : SpectralBound P T) (c : Fin r → ℝ) (q : Fin m → ℝ) (h : dcF P R c q ≤ τ) :
    nsq c + nsq q ≤ outer T R τ := by
  have hc := hS c
  have hq := nsq_nonneg q
  unfold dcF at h
  unfold outer
  have hs0 : 0 ≤ max 0 (quad P c - R ^ 2) := le_max_left _ _
  have hs1 : quad P c - R ^ 2 ≤ max 0 (quad P c - R ^ 2) := le_max_right _ _
  rcases le_total 1 T with h1 | h1
  · rw [max_eq_right h1]
    nlinarith [mul_nonneg hT (sub_nonneg.mpr hs1),
      mul_nonneg (sub_nonneg.mpr h1)
        (show 0 ≤ τ - max 0 (quad P c - R ^ 2) by linarith)]
  · rw [max_eq_left h1]
    nlinarith [mul_nonneg hT (sub_nonneg.mpr hs1), mul_nonneg (sub_nonneg.mpr h1) hs0]

/-- LOWER half: an eigen-attainer `v` (`vᵀPv = a > 0`, `‖v‖² = T·a`) realises the radius
EXACTLY on the decision boundary `dcF = τ` (needs codimension `m ≥ 1` via `j0`). -/
theorem radius_attained (P : Matrix (Fin r) (Fin r) ℝ) (R T τ a : ℝ) (v : Fin r → ℝ)
    (j0 : Fin m) (ha : 0 < a) (hv : quad P v = a) (hvT : nsq v = T * a) (hτ : 0 ≤ τ) :
    ∃ (c : Fin r → ℝ) (q : Fin m → ℝ), dcF P R c q = τ ∧ nsq c + nsq q = outer T R τ := by
  rcases le_total 1 T with h1 | h1
  · have hnn : 0 ≤ (R ^ 2 + τ) / a := div_nonneg (add_nonneg (sq_nonneg R) hτ) ha.le
    have hs : Real.sqrt ((R ^ 2 + τ) / a) ^ 2 = (R ^ 2 + τ) / a := Real.sq_sqrt hnn
    refine ⟨Real.sqrt ((R ^ 2 + τ) / a) • v, 0, ?_, ?_⟩
    · have hq : quad P (Real.sqrt ((R ^ 2 + τ) / a) • v) = R ^ 2 + τ := by
        rw [quad_smul, hv, hs, div_mul_cancel₀ _ ha.ne']
      unfold dcF
      rw [hq, nsq_zero]
      have e : R ^ 2 + τ - R ^ 2 = τ := by ring
      rw [e, max_eq_right hτ, zero_add]
    · have key : (R ^ 2 + τ) / a * (T * a) = T * (R ^ 2 + τ) := by
        calc (R ^ 2 + τ) / a * (T * a) = T * ((R ^ 2 + τ) / a * a) := by ring
          _ = T * (R ^ 2 + τ) := by rw [div_mul_cancel₀ _ ha.ne']
      rw [nsq_smul, hvT, hs, key, nsq_zero, outer, max_eq_right h1]
      ring
  · have hnn : 0 ≤ R ^ 2 / a := div_nonneg (sq_nonneg R) ha.le
    have hs : Real.sqrt (R ^ 2 / a) ^ 2 = R ^ 2 / a := Real.sq_sqrt hnn
    refine ⟨Real.sqrt (R ^ 2 / a) • v, Pi.single j0 (Real.sqrt τ), ?_, ?_⟩
    · have hq : quad P (Real.sqrt (R ^ 2 / a) • v) = R ^ 2 := by
        rw [quad_smul, hv, hs, div_mul_cancel₀ _ ha.ne']
      unfold dcF
      rw [hq, nsq_single, Real.sq_sqrt hτ, sub_self, max_self, add_zero]
    · have key : R ^ 2 / a * (T * a) = T * R ^ 2 := by
        calc R ^ 2 / a * (T * a) = T * (R ^ 2 / a * a) := by ring
          _ = T * R ^ 2 := by rw [div_mul_cancel₀ _ ha.ne']
      rw [nsq_smul, hvT, hs, key, nsq_single, Real.sq_sqrt hτ, outer, max_eq_left h1]
      ring

/-- **`Upper == Lower` full-covariance radius theorem.** -/
theorem radius_exact (P : Matrix (Fin r) (Fin r) ℝ) (R T τ a : ℝ) (v : Fin r → ℝ)
    (j0 : Fin m) (hT : 0 ≤ T) (hS : SpectralBound P T) (ha : 0 < a) (hv : quad P v = a)
    (hvT : nsq v = T * a) (hτ : 0 ≤ τ) :
    IsGreatest {ρ : ℝ | ∃ (c : Fin r → ℝ) (q : Fin m → ℝ), dcF P R c q ≤ τ ∧ ρ = nsq c + nsq q}
      (outer T R τ) := by
  constructor
  · obtain ⟨c, q, h1, h2⟩ := radius_attained P R T τ a v j0 ha hv hvT hτ
    exact ⟨c, q, le_of_eq h1, h2.symm⟩
  · rintro ρ ⟨c, q, h, rfl⟩
    exact radius_upper P R T τ hT hS c q h

/-- If a nonzero direction had `cᵀPc ≤ 0`, the radius law at `τ = 0` would be violated by
scaling it: such directions must be `0`. -/
theorem quad_nonpos_zero (P : Matrix (Fin r) (Fin r) ℝ) (R T : ℝ) (hT : 0 ≤ T)
    (hB : ∀ c' : Fin r → ℝ, quad P c' ≤ R ^ 2 → nsq c' ≤ T * R ^ 2)
    (c : Fin r → ℝ) (hQ : quad P c ≤ 0) : c = 0 := by
  by_contra hc
  have hpos : 0 < nsq c := by
    rcases (nsq_nonneg c).lt_or_eq with h | h
    · exact h
    · exact absurd (by unfold nsq at h; exact dotProduct_self_eq_zero.mp h.symm) hc
  have hnn : 0 ≤ (T * R ^ 2 + 1) / nsq c :=
    div_nonneg (add_nonneg (mul_nonneg hT (sq_nonneg R)) zero_le_one) hpos.le
  have ht : Real.sqrt ((T * R ^ 2 + 1) / nsq c) ^ 2 = (T * R ^ 2 + 1) / nsq c :=
    Real.sq_sqrt hnn
  have h1 := hB (Real.sqrt ((T * R ^ 2 + 1) / nsq c) • c) (by
    rw [quad_smul]
    nlinarith [mul_nonneg (sq_nonneg (Real.sqrt ((T * R ^ 2 + 1) / nsq c))) (neg_nonneg.mpr hQ),
      sq_nonneg R])
  rw [nsq_smul, ht, div_mul_cancel₀ _ hpos.ne'] at h1
  linarith

/-- Necessity: the radius law at `τ = 0` alone forces the spectral bound. -/
theorem spectral_of_radius (P : Matrix (Fin r) (Fin r) ℝ) (R T : ℝ) (hR : 0 < R) (hT : 0 ≤ T)
    (hB : ∀ c : Fin r → ℝ, quad P c ≤ R ^ 2 → nsq c ≤ T * R ^ 2) : SpectralBound P T := by
  intro c
  rcases le_or_gt (quad P c) 0 with hQ | hQ
  · have h0 := quad_nonpos_zero P R T hT hB c hQ
    subst h0
    rw [nsq_zero, quad_zero, mul_zero]
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = R ^ 2 / quad P c :=
      ⟨Real.sqrt (R ^ 2 / quad P c), Real.sq_sqrt (div_nonneg (sq_nonneg R) hQ.le)⟩
    have hspos : 0 < s ^ 2 := by rw [hs]; exact div_pos (pow_pos hR 2) hQ
    have hR2 : R ^ 2 = s ^ 2 * quad P c := by rw [hs, div_mul_cancel₀ _ hQ.ne']
    have h1 := hB (s • c) (by rw [quad_smul, ← hR2])
    rw [nsq_smul] at h1
    have h2 : s ^ 2 * nsq c ≤ s ^ 2 * (T * quad P c) := by
      calc s ^ 2 * nsq c ≤ T * R ^ 2 := h1
        _ = s ^ 2 * (T * quad P c) := by rw [hR2]; ring
    exact le_of_mul_le_mul_left h2 hspos

/-- **Sharp converse.** The full-covariance radius law holds at every threshold IFF the
spectral bound holds. -/
theorem radius_law_iff_spectral (P : Matrix (Fin r) (Fin r) ℝ) (R T : ℝ) (hR : 0 < R)
    (hT : 0 ≤ T) :
    (∀ (τ : ℝ) (c : Fin r → ℝ) (q : Fin m → ℝ), dcF P R c q ≤ τ → nsq c + nsq q ≤ outer T R τ)
      ↔ SpectralBound P T := by
  constructor
  · intro h
    apply spectral_of_radius P R T hR hT
    intro c hc
    have h0 := h 0 c (0 : Fin m → ℝ)
      (by unfold dcF; rw [nsq_zero, max_eq_left (sub_nonpos.mpr hc), add_zero])
    simpa [outer, nsq_zero] using h0
  · intro hS τ c q h
    exact radius_upper P R T τ hT hS c q h

/-- The spectral constant is the LEAST admissible one once an eigen-attainer exists. -/
theorem spectral_least (P : Matrix (Fin r) (Fin r) ℝ) (T a : ℝ) (v : Fin r → ℝ) (ha : 0 < a)
    (hv : quad P v = a) (hvT : nsq v = T * a) (hS : SpectralBound P T) :
    IsLeast {T' : ℝ | SpectralBound P T'} T := by
  refine ⟨hS, fun T' hT' => ?_⟩
  have h : nsq v ≤ T' * quad P v := hT' v
  rw [hvT, hv] at h
  exact le_of_mul_le_mul_right h ha

/-- Orthogonal frame change preserves inner products. -/
theorem dot_frame (O : Matrix (Fin r) (Fin r) ℝ) (hO : O * Oᵀ = 1) (u w : Fin r → ℝ) :
    (Oᵀ *ᵥ u) ⬝ᵥ (Oᵀ *ᵥ w) = u ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hO, one_mulVec]

theorem nsq_frame (O : Matrix (Fin r) (Fin r) ℝ) (hO : O * Oᵀ = 1) (c : Fin r → ℝ) :
    nsq (Oᵀ *ᵥ c) = nsq c :=
  dot_frame O hO c c

/-- Full-covariance energy is frame-invariant: `c ↦ Oᵀc`, `P ↦ OᵀPO`. -/
theorem quad_frame (P O : Matrix (Fin r) (Fin r) ℝ) (hO : O * Oᵀ = 1) (c : Fin r → ℝ) :
    quad (Oᵀ * P * O) (Oᵀ *ᵥ c) = quad P c := by
  unfold quad
  have h1 : (Oᵀ * P * O) *ᵥ (Oᵀ *ᵥ c) = Oᵀ *ᵥ (P *ᵥ c) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, hO, Matrix.mul_one, ← mulVec_mulVec]
  rw [h1, dot_frame O hO]

/-- The compact score itself is exactly frame-invariant. -/
theorem dcF_frame (P O : Matrix (Fin r) (Fin r) ℝ) (hO : O * Oᵀ = 1) (R : ℝ)
    (c : Fin r → ℝ) (q : Fin m → ℝ) : dcF (Oᵀ * P * O) R (Oᵀ *ᵥ c) q = dcF P R c q := by
  unfold dcF
  rw [quad_frame P O hO]

/-- The spectral constant is frame-invariant. -/
theorem spectral_frame (P O : Matrix (Fin r) (Fin r) ℝ) (hO : O * Oᵀ = 1) (hO' : Oᵀ * O = 1)
    (T : ℝ) (hS : SpectralBound P T) : SpectralBound (Oᵀ * P * O) T := by
  intro c
  have hc : Oᵀ *ᵥ (O *ᵥ c) = c := by rw [mulVec_mulVec, hO', one_mulVec]
  have h := hS (O *ᵥ c)
  rw [← nsq_frame O hO (O *ᵥ c), ← quad_frame P O hO (O *ᵥ c), hc] at h
  exact h

/-! ### Concrete non-degenerate full-covariance witnesses -/

/-- Non-diagonal tangent precision: eigenvalues `1` (axis `(1,1)`) and `1/9` (axis `(1,-1)`). -/
def Pfull : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 9, 4 / 9; 4 / 9, 5 / 9]

/-- Its covariance `Σ = P⁻¹`. -/
def Sfull : Matrix (Fin 2) (Fin 2) ℝ := !![5, -4; -4, 5]

theorem Pfull_Sfull : Pfull * Sfull = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pfull, Sfull, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem Pfull_quad (c : Fin 2 → ℝ) :
    quad Pfull c = (5 * c 0 ^ 2 + 8 * c 0 * c 1 + 5 * c 1 ^ 2) / 9 := by
  simp [quad, Pfull, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem nsq_two (c : Fin 2 → ℝ) : nsq c = c 0 ^ 2 + c 1 ^ 2 := by
  simp [nsq, dotProduct, Fin.sum_univ_two]
  ring

theorem Pfull_spectral : SpectralBound Pfull 9 := by
  intro c
  rw [Pfull_quad, nsq_two]
  nlinarith [sq_nonneg (c 0 + c 1)]

/-- Eigen-attainer `(3, -3)`: `vᵀPv = 2`, `‖v‖² = 18 = 9·2`. -/
theorem Pfull_attainer : quad Pfull ![3, -3] = 2 ∧ nsq (![3, -3] : Fin 2 → ℝ) = 9 * 2 := by
  constructor
  · rw [Pfull_quad]; norm_num
  · rw [nsq_two]; norm_num

/-- `T = 9` is exactly the least spectral constant of `Pfull`. -/
theorem witness_Pfull_least : IsLeast {T' : ℝ | SpectralBound Pfull T'} 9 :=
  spectral_least Pfull 9 2 ![3, -3] (by norm_num) Pfull_attainer.1 Pfull_attainer.2
    Pfull_spectral

/-- **Witness (non-diagonal exact radius).** `R = 1`, `τ = 1`: `ρ*² = 9 + 9 = 18`. -/
theorem witness_full_radius :
    IsGreatest {ρ : ℝ | ∃ (c : Fin 2 → ℝ) (q : Fin 1 → ℝ), dcF Pfull 1 c q ≤ 1 ∧
      ρ = nsq c + nsq q} 18 := by
  have e : outer 9 1 1 = 18 := by
    rw [outer, max_eq_right (show (1 : ℝ) ≤ 9 by norm_num)]; norm_num
  rw [← e]
  exact radius_exact Pfull 1 9 1 2 ![3, -3] (0 : Fin 1) (by norm_num) Pfull_spectral
    (by norm_num) Pfull_attainer.1 Pfull_attainer.2 (by norm_num)

/-- **COUNTERMODEL (Stage-1 diagonal law fails off-axis).** Reading the scale off the
diagonal — `max 1/P_ii = 9/5` or `max Σ_ii = 5` — understates `T = 9`: neither is a spectral
constant, and the accepted point `c = (3,-3)` (`dcF = 1 ≤ τ = 1`) has `‖y‖² = 18`, beyond
both diagonal radii `outer 5 1 1 = 10` and `outer (9/5) 1 1 = 18/5`. -/
theorem diagonal_law_fails :
    Sfull 0 0 = 5 ∧ Sfull 1 1 = 5 ∧ Pfull 0 0 = 5 / 9 ∧ Pfull 1 1 = 5 / 9 ∧
      ¬ SpectralBound Pfull 5 ∧ ¬ SpectralBound Pfull (9 / 5) ∧
      dcF Pfull 1 ![3, -3] (0 : Fin 1 → ℝ) = 1 ∧
      outer (9 / 5) 1 1 < outer 5 1 1 ∧
      outer 5 1 1 < nsq (![3, -3] : Fin 2 → ℝ) + nsq (0 : Fin 1 → ℝ) := by
  refine ⟨by simp [Sfull], by simp [Sfull], by simp [Pfull], by simp [Pfull], ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := h ![3, -3]
    rw [Pfull_quad, nsq_two] at this
    norm_num at this
  · intro h
    have := h ![3, -3]
    rw [Pfull_quad, nsq_two] at this
    norm_num at this
  · unfold dcF
    rw [Pfull_quad, nsq_zero]
    norm_num
  · unfold outer
    rw [max_eq_right (show (1 : ℝ) ≤ 9 / 5 by norm_num), max_eq_right (show (1 : ℝ) ≤ 5 by norm_num)]
    norm_num
  · rw [nsq_two, nsq_zero]
    unfold outer
    rw [max_eq_right (show (1 : ℝ) ≤ 5 by norm_num)]
    norm_num

/-- Sub-unit covariance (`T = 1/2 < 1`, the normal-direction branch). -/
def Psub : Matrix (Fin 2) (Fin 2) ℝ := !![10, 8; 8, 10]

theorem Psub_quad (c : Fin 2 → ℝ) :
    quad Psub c = 10 * c 0 ^ 2 + 16 * c 0 * c 1 + 10 * c 1 ^ 2 := by
  simp [quad, Psub, dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem Psub_spectral : SpectralBound Psub (1 / 2) := by
  intro c
  rw [Psub_quad, nsq_two]
  nlinarith [sq_nonneg (c 0 + c 1)]

/-- **Witness (`T < 1` branch).** `R = 1`, `τ = 4`: `ρ*² = 1/2 + 4 = 9/2`. -/
theorem witness_subunit_radius :
    IsGreatest {ρ : ℝ | ∃ (c : Fin 2 → ℝ) (q : Fin 1 → ℝ), dcF Psub 1 c q ≤ 4 ∧
      ρ = nsq c + nsq q} (9 / 2) := by
  have e : outer (1 / 2) 1 4 = 9 / 2 := by
    rw [outer, max_eq_left (show (1 / 2 : ℝ) ≤ 1 by norm_num)]; norm_num
  rw [← e]
  exact radius_exact Psub 1 (1 / 2) 4 4 ![1, -1] (0 : Fin 1) (by norm_num) Psub_spectral
    (by norm_num) (by rw [Psub_quad]; norm_num) (by rw [nsq_two]; norm_num) (by norm_num)

/-- A rational rotation (3-4-5) used to realise non-trivial frame changes. -/
def O345 : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]

theorem O345_orth : O345 * O345ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [O345, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Witness (frame invariance, non-trivial rotation).** The Stage-1 diagonal skill
`diag(1, 1/9)` seen in the rotated frame is a FULL matrix, yet the score is unchanged. -/
theorem witness_frame :
    (Matrix.diagonal ![(1 : ℝ), 1 / 9]).IsDiag ∧
      ¬ (O345ᵀ * Matrix.diagonal ![(1 : ℝ), 1 / 9] * O345).IsDiag ∧
      dcF (O345ᵀ * Matrix.diagonal ![(1 : ℝ), 1 / 9] * O345) 1 (O345ᵀ *ᵥ ![0, 6])
          (0 : Fin 1 → ℝ) = 3 := by
  refine ⟨Matrix.isDiag_diagonal _, ?_, ?_⟩
  · intro h
    have h01 := h (show (0 : Fin 2) ≠ 1 by decide)
    simp [O345, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · rw [dcF_frame _ O345 O345_orth, dcF, quad_diagonal, nsq_zero]
    simp [Fin.sum_univ_two]
    norm_num

end PartA

/-! ## Part B — exact finite-sample conformal gate -/

section PartB

/-- Number of scores strictly below slot `i`. -/
def rankBelow {N : ℕ} (z : Fin N → ℝ) (i : Fin N) : ℕ :=
  (univ.filter (fun j => z j < z i)).card

/-- Number of slots the rank gate covers (`#{j : z_j < z_i} < k`). -/
def coveredCount {N : ℕ} (z : Fin N → ℝ) (k : ℕ) : ℕ :=
  (univ.filter (fun i => rankBelow z i < k)).card

theorem rankBelow_strictMono {N : ℕ} (z : Fin N → ℝ) (hz : StrictMono z) (i : Fin N) :
    rankBelow z i = i.val := by
  unfold rankBelow
  have h : univ.filter (fun j => z j < z i) = Iio i := by
    ext j
    simp [hz.lt_iff_lt]
  rw [h, Fin.card_Iio]

theorem coveredCount_strictMono {N : ℕ} (z : Fin N → ℝ) (hz : StrictMono z) (k : ℕ)
    (hk : k ≤ N) : coveredCount z k = k := by
  unfold coveredCount
  rw [Finset.filter_congr (fun i _ => by rw [rankBelow_strictMono z hz i])]
  rcases hk.lt_or_eq with hk' | hk'
  · have h : univ.filter (fun i : Fin N => i.val < k) = Iio ⟨k, hk'⟩ := by
      ext j
      simp [Fin.lt_def]
    rw [h, Fin.card_Iio]
  · subst hk'
    simp

theorem rankBelow_perm {N : ℕ} (z : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    rankBelow (z ∘ σ) i = rankBelow z (σ i) := by
  unfold rankBelow
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ (fun j => if z j < z (σ i) then 1 else 0)

/-- **`k!` order invariance.** Relabelling the exchangeable slots never changes coverage. -/
theorem coveredCount_perm {N : ℕ} (z : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : ℕ) :
    coveredCount (z ∘ σ) k = coveredCount z k := by
  unfold coveredCount
  rw [Finset.card_filter, Finset.card_filter]
  simp_rw [rankBelow_perm z σ]
  exact Equiv.sum_comp σ (fun i => if rankBelow z i < k then 1 else 0)

/-- **Exact finite-sample conformal count.** For ANY `N` distinct scores and `k ≤ N`, the
rank gate covers EXACTLY `k` of the `N` exchangeable slots: coverage is `k/N` on the nose. -/
theorem coveredCount_exact {N : ℕ} (z : Fin N → ℝ) (hz : Function.Injective z) (k : ℕ)
    (hk : k ≤ N) : coveredCount z k = k := by
  have hm : Monotone (z ∘ Tuple.sort z) := Tuple.monotone_sort z
  have hs : StrictMono (z ∘ Tuple.sort z) :=
    hm.strictMono_of_injective (hz.comp (Tuple.sort z).injective)
  rw [← coveredCount_perm z (Tuple.sort z) k]
  exact coveredCount_strictMono _ hs k hk

/-- The conformal rank `k = ⌈(1-α)N⌉₊` brackets the target: `1-α ≤ k/N < 1-α + 1/N`. -/
theorem conformal_k_bracket (N : ℕ) (hN : 0 < N) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ⌈(1 - α) * N⌉₊ ≤ N ∧ 1 - α ≤ (⌈(1 - α) * N⌉₊ : ℝ) / N ∧
      (⌈(1 - α) * N⌉₊ : ℝ) / N < 1 - α + 1 / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 ≤ (1 - α) * N := mul_nonneg (by linarith) hNr.le
  have h1 : (1 - α) * N ≤ (⌈(1 - α) * N⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈(1 - α) * N⌉₊ : ℝ) < (1 - α) * N + 1 := Nat.ceil_lt_add_one hpos
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.ceil_le.mpr
    nlinarith [mul_nonneg hα0 hNr.le]
  · rw [le_div_iff₀ hNr]; linarith
  · rw [div_lt_iff₀ hNr, add_mul, div_mul_cancel₀ _ hNr.ne']; linarith

/-- **Exact conformal coverage.** Under exchangeability the test slot is uniform on the
`N = n+1` slots, so its coverage probability is `coveredCount/N = k/N ∈ [1-α, 1-α+1/N)`. -/
theorem conformal_coverage_exact {N : ℕ} (hN : 0 < N) (z : Fin N → ℝ)
    (hz : Function.Injective z) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (coveredCount z ⌈(1 - α) * N⌉₊ : ℝ) / N = (⌈(1 - α) * N⌉₊ : ℝ) / N ∧
      1 - α ≤ (coveredCount z ⌈(1 - α) * N⌉₊ : ℝ) / N ∧
      (coveredCount z ⌈(1 - α) * N⌉₊ : ℝ) / N < 1 - α + 1 / N := by
  obtain ⟨hkN, hlo, hhi⟩ := conformal_k_bracket N hN α hα0 hα1
  rw [coveredCount_exact z hz _ hkN]
  exact ⟨rfl, hlo, hhi⟩

/-- Index of the `k`-th order statistic (`1 ≤ k ≤ n`). -/
def kIdx (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) : Fin n := ⟨k - 1, by omega⟩

/-- The deployed gate: accept `s` iff fewer than `k` calibration scores lie strictly below. -/
def accept {n : ℕ} (cal : Fin n → ℝ) (k : ℕ) (s : ℝ) : Prop :=
  (univ.filter (fun j => cal j < s)).card < k

/-- The rank gate IS the order-statistic threshold `s ≤ τ̂ = cal_(k)`. -/
theorem accept_iff_le {n : ℕ} (cal : Fin n → ℝ) (hcal : StrictMono cal) (k : ℕ)
    (h1 : 1 ≤ k) (h2 : k ≤ n) (s : ℝ) : accept cal k s ↔ s ≤ cal (kIdx n k h1 h2) := by
  unfold accept
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hsub : Iic (kIdx n k h1 h2) ⊆ univ.filter (fun j => cal j < s) := by
      intro j hj
      rw [mem_Iic] at hj
      rw [mem_filter]
      exact ⟨mem_univ _, lt_of_le_of_lt (hcal.monotone hj) hlt⟩
    have hc := card_le_card hsub
    rw [Fin.card_Iic] at hc
    have hv : (kIdx n k h1 h2).val = k - 1 := rfl
    omega
  · intro h
    have hsub : univ.filter (fun j => cal j < s) ⊆ Iio (kIdx n k h1 h2) := by
      intro j hj
      rw [mem_filter] at hj
      rw [mem_Iio]
      exact hcal.lt_iff_lt.mp (lt_of_lt_of_le hj.2 h)
    have hc := card_le_card hsub
    rw [Fin.card_Iio] at hc
    have hv : (kIdx n k h1 h2).val = k - 1 := rfl
    omega

/-- List-level gate (production seam): count of calibration scores strictly below `s`. -/
def acceptL (l : List ℝ) (k : ℕ) (s : ℝ) : Prop :=
  l.countP (fun x => decide (x < s)) < k

/-- `k!` order invariance of the deployed gate. -/
theorem acceptL_perm {l l' : List ℝ} (hp : l.Perm l') (k : ℕ) (s : ℝ) :
    acceptL l k s ↔ acceptL l' k s := by
  unfold acceptL
  rw [List.Perm.countP_eq _ hp]

/-- **`Hot == Cold` (`DelSHA == 0`).** Hot-excising a calibration point gives the same gate
as a cold rebuild of the survivors in ANY order. -/
theorem hot_eq_cold_cal (l cold : List ℝ) (x : ℝ) (hp : (l.erase x).Perm cold) (k : ℕ)
    (s : ℝ) : acceptL (l.erase x) k s ↔ acceptL cold k s :=
  acceptL_perm hp k s

/-- **COUNTERMODEL (ties).** Exactness needs distinct scores: three tied scores with `k = 1`
are covered in all `3` slots (coverage `1`, not `1/3`). -/
theorem ties_break_exactness : coveredCount (fun _ : Fin 3 => (0 : ℝ)) 1 = 3 := by
  simp [coveredCount, rankBelow]

/-- A strictly increasing score vector on `11` slots. -/
theorem strictMono_cast (N : ℕ) : StrictMono (fun i : Fin N => ((i : ℕ) : ℝ)) := by
  intro a b h
  exact Nat.cast_lt.mpr (Fin.lt_def.mp h)

/-- **COUNTERMODEL (naive quantile).** With `n = 10` calibration scores and `α = 1/10`, the
naive rank `⌈(1-α)n⌉ = 9` covers exactly `9/11 < 0.9`; the conformal rank
`⌈(1-α)(n+1)⌉ = 10` covers `10/11 ≥ 0.9`. -/
theorem naive_quantile_undercovers :
    ⌈(1 - 1 / 10 : ℝ) * 10⌉₊ = 9 ∧ ⌈(1 - 1 / 10 : ℝ) * 11⌉₊ = 10 ∧
      coveredCount (fun i : Fin 11 => ((i : ℕ) : ℝ)) 9 = 9 ∧
      coveredCount (fun i : Fin 11 => ((i : ℕ) : ℝ)) 10 = 10 ∧
      (9 : ℝ) / 11 < 1 - 1 / 10 ∧ 1 - 1 / 10 ≤ (10 : ℝ) / 11 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [show (1 - 1 / 10 : ℝ) * 10 = ((9 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  · rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  · exact coveredCount_strictMono _ (strictMono_cast 11) 9 (by norm_num)
  · exact coveredCount_strictMono _ (strictMono_cast 11) 10 (by norm_num)

end PartB

/-! ## Part C — bridge: conformal gate on the full-covariance score -/

section PartC

variable {r m n : ℕ}

/-- Every point the conformal gate accepts lies within `T·R² + τ̂·max(1, T)`. -/
theorem conformal_radius_upper (P : Matrix (Fin r) (Fin r) ℝ) (R T : ℝ) (hT : 0 ≤ T)
    (hS : SpectralBound P T) (cal : Fin n → ℝ) (hcal : StrictMono cal) (k : ℕ)
    (h1 : 1 ≤ k) (h2 : k ≤ n) (c : Fin r → ℝ) (q : Fin m → ℝ)
    (hacc : accept cal k (dcF P R c q)) :
    nsq c + nsq q ≤ outer T R (cal (kIdx n k h1 h2)) :=
  radius_upper P R T _ hT hS c q ((accept_iff_le cal hcal k h1 h2 _).mp hacc)

/-- **Bridge `Upper == Lower`.** The conformal outer radius is EXACT and attained by an
accepted point sitting on the calibrated threshold. -/
theorem conformal_radius_exact (P : Matrix (Fin r) (Fin r) ℝ) (R T a : ℝ) (v : Fin r → ℝ)
    (j0 : Fin m) (hT : 0 ≤ T) (hS : SpectralBound P T) (ha : 0 < a) (hv : quad P v = a)
    (hvT : nsq v = T * a) (cal : Fin n → ℝ) (hcal : StrictMono cal) (k : ℕ) (h1 : 1 ≤ k)
    (h2 : k ≤ n) (hτ : 0 ≤ cal (kIdx n k h1 h2)) :
    IsGreatest {ρ : ℝ | ∃ (c : Fin r → ℝ) (q : Fin m → ℝ), accept cal k (dcF P R c q) ∧
      ρ = nsq c + nsq q} (outer T R (cal (kIdx n k h1 h2))) := by
  constructor
  · obtain ⟨c, q, he, hn⟩ := radius_attained P R T _ a v j0 ha hv hvT hτ
    exact ⟨c, q, (accept_iff_le cal hcal k h1 h2 _).mpr (le_of_eq he), hn.symm⟩
  · rintro ρ ⟨c, q, hacc, rfl⟩
    exact conformal_radius_upper P R T hT hS cal hcal k h1 h2 c q hacc

/-- Calibration scores `j/6`, `j < 20`. -/
def cal20 : Fin 20 → ℝ := fun j => ((j : ℕ) : ℝ) / 6

theorem cal20_strictMono : StrictMono cal20 := by
  intro a b h
  unfold cal20
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Fin.lt_def.mp h)) (by norm_num)

/-- **Witness (end-to-end bridge).** `n = 20`, `α = 1/10`: `k = ⌈0.9·21⌉ = 19`,
`τ̂ = cal_(19) = 3`, and on `Pfull` (`T = 9`, `R = 1`) the conformal outer radius is
EXACTLY `9 + 3·9 = 36`. -/
theorem witness_conformal_bridge :
    ⌈(1 - 1 / 10 : ℝ) * 21⌉₊ = 19 ∧
      cal20 (kIdx 20 19 (by norm_num) (by norm_num)) = 3 ∧
      IsGreatest {ρ : ℝ | ∃ (c : Fin 2 → ℝ) (q : Fin 1 → ℝ), accept cal20 19 (dcF Pfull 1 c q) ∧
        ρ = nsq c + nsq q} 36 := by
  have hτ : cal20 (kIdx 20 19 (by norm_num) (by norm_num)) = 3 := by
    simp [cal20, kIdx]
    norm_num
  refine ⟨?_, hτ, ?_⟩
  · rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  · have e : outer 9 1 (cal20 (kIdx 20 19 (by norm_num) (by norm_num))) = 36 := by
      rw [hτ, outer, max_eq_right (show (1 : ℝ) ≤ 9 by norm_num)]; norm_num
    rw [← e]
    exact conformal_radius_exact Pfull 1 9 2 ![3, -3] (0 : Fin 1) (by norm_num) Pfull_spectral
      (by norm_num) Pfull_attainer.1 Pfull_attainer.2 cal20 cal20_strictMono 19
      (by norm_num) (by norm_num) (by rw [hτ]; norm_num)

end PartC

end V6M19

end

#print axioms V6M19.radius_upper
#print axioms V6M19.radius_attained
#print axioms V6M19.radius_exact
#print axioms V6M19.radius_law_iff_spectral
#print axioms V6M19.spectral_least
#print axioms V6M19.quad_frame
#print axioms V6M19.dcF_frame
#print axioms V6M19.spectral_frame
#print axioms V6M19.quad_diagonal
#print axioms V6M19.paraphrase_invariant_full
#print axioms V6M19.witness_Pfull_least
#print axioms V6M19.witness_full_radius
#print axioms V6M19.diagonal_law_fails
#print axioms V6M19.witness_subunit_radius
#print axioms V6M19.witness_frame
#print axioms V6M19.coveredCount_exact
#print axioms V6M19.coveredCount_perm
#print axioms V6M19.conformal_k_bracket
#print axioms V6M19.conformal_coverage_exact
#print axioms V6M19.accept_iff_le
#print axioms V6M19.acceptL_perm
#print axioms V6M19.hot_eq_cold_cal
#print axioms V6M19.ties_break_exactness
#print axioms V6M19.naive_quantile_undercovers
#print axioms V6M19.conformal_radius_upper
#print axioms V6M19.conformal_radius_exact
#print axioms V6M19.witness_conformal_bridge
