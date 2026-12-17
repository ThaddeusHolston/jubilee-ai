import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# V6-M01 — Weighted-RMSNorm Full Intertwiner Classification, Unequal-Norm Escape,
# Exact Routed-Robe Rank Law

Jubilee AI v6.0 (*Operation Final Horizon*), Stage-2 miner V6-M01 (Claude, Wall 1).
Lean 4.36.0 + Mathlib, `-DwarningAsError=true`. Self-contained: it imports no Jubilee module.

Notation. `wrms γ ε x = γ ⊙ x / rms_ε(x)`, `rms_ε(x) = √(‖x‖²/d + ε)`, `Γ = diag γ`.
A pair of linear maps `(R, A)` *intertwines* the weighted norm when `wrms (R x) = A (wrms x)`
for every `x`. `conj γ A = Γ⁻¹ A Γ`.

What is new relative to both Stage-1 scouts (V6-C01 proved sufficiency for Householder robes,
V6-A01 for any isometry; neither proved a converse):

* **Part A — full classification of intertwiners.**
  `intertwiner_forces_isometry` / `wrms_intertwiner_iff_pos`: for `ε > 0` and injective `A`,
  `(R, A)` intertwines **iff** `R` is a Euclidean isometry and `A = Γ R Γ⁻¹`.
  `exists_intertwiner_iff_conj_isometric` + `intertwiner_unique`: an injective `A` is matched by an
  intertwining `R` iff `Γ⁻¹ A Γ` is Euclidean-isometric, and then `R = Γ⁻¹ A Γ` is unique.
  `wrms_intertwiner_iff_zero`: at `ε = 0` exactly one scale freedom appears:
  `(R, A)` intertwines iff `∃ c > 0`, `Γ⁻¹AΓ` is isometric and `R = c • Γ⁻¹AΓ`.
  Sharpness: `injectivity_hypothesis_necessary` (`R = A = 0`), `eps_pos_necessary_for_isometry`
  (`R = 2·I`, `A = I`), `conj_swap_witness` (a non-orthogonal `A` that intertwines, and the naive
  unconjugated `A = R` that does not).
* **Part B — kernel escape for pairs of UNEQUAL rms.** The frozen weighted reader sees a pre-norm
  isometry only through the *normalised* contrast `δ̂ = x₁/rms(x₁) − x₂/rms(x₂)`
  (`isometric_robe_gap`). The axis `v + δ̂` (`v = γ ⊙ w`) separates every aliased pair with
  `δ̂ ≠ 0`, with an explicit gap (`unequal_norm_escape`); `escape_gap_sq_le` and
  `escape_sup_attained` show `‖v‖‖δ̂‖` is the exact supremum over all pre-norm isometries.
  `escape_possible_iff`: some robe separates iff `δ̂ ≠ 0`; for `ε > 0` that is iff `x₁ ≠ x₂`
  (`nrm_injective_of_pos`, `every_distinct_aliased_pair_escapes_pos`); at `ε = 0` collinear pairs
  can never be separated (`zero_eps_collinear_unescapable`). The raw-difference axis
  `v + (x₁ − x₂)` (the Stage-1 axis) can be *completely invisible* to the reader when the
  norms differ (`orth_axis_invisible`, `raw_contrast_axis_fails_normalized_axis_separates`).
* **Part C — exact routed-robe rank law.** A reader with `r` rows behind a weighted RMSNorm, fed
  through `K` routed pre-norm linear maps, can be injective on a subspace `S` only if
  `dim S ≤ K · r` (`routed_rank_lower_bound`; `K = 1` is the weighted static ceiling
  `static_weighted_robe_rank_ceiling`). The bound is exact: for rank-one readers, `K` routed swap
  robes make the weighted reader injective on `ℝᵈ` iff `d ≤ K` (`rank1_routes_exact`).
-/

set_option autoImplicit false

namespace V6M01

open scoped BigOperators
open Module

/-! ## Part 0 — vectors, the weighted norm, helper algebra -/

/-- Real vectors of width `d`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

noncomputable section

/-- Euclidean inner product. -/
def dot (u v : Vec d) : ℝ := ∑ i, u i * v i

/-- Squared Euclidean norm. -/
def normSq (u : Vec d) : ℝ := dot u u

/-- Diagonal gain action `Γ x = γ ⊙ x`. -/
def gam (γ x : Vec d) : Vec d := fun j => γ j * x j

/-- Inverse diagonal gain action `Γ⁻¹ y`. -/
def gamInv (γ y : Vec d) : Vec d := fun j => y j / γ j

/-- `rms_ε(x) = √(‖x‖²/d + ε)`. -/
def rms (ε : ℝ) (x : Vec d) : ℝ := Real.sqrt (normSq x / (d : ℝ) + ε)

/-- Weighted RMSNorm `γ ⊙ x / rms_ε(x)`. -/
def wrms (γ : Vec d) (ε : ℝ) (x : Vec d) : Vec d := fun j => γ j * x j / rms ε x

/-- A linear map is a Euclidean isometry. -/
def Isometric (B : Vec d →ₗ[ℝ] Vec d) : Prop := ∀ x, normSq (B x) = normSq x

/-- `(R, A)` intertwines the weighted norm: `wrms ∘ R = A ∘ wrms`. -/
def Intertwines (γ : Vec d) (ε : ℝ) (R A : Vec d →ₗ[ℝ] Vec d) : Prop :=
  ∀ x, wrms γ ε (R x) = A (wrms γ ε x)

lemma normSq_nonneg (u : Vec d) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma normSq_eq_zero_iff (u : Vec d) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold normSq dot at h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).1 h i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl
    simp [normSq, dot]

lemma normSq_zero : normSq (0 : Vec d) = 0 := (normSq_eq_zero_iff 0).2 rfl

lemma normSq_smul (c : ℝ) (x : Vec d) : normSq (c • x) = c ^ 2 * normSq x := by
  unfold normSq dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma normSq_ones : normSq (fun _ : Fin d => (1 : ℝ)) = d := by
  simp [normSq, dot]

lemma rms_arg_nonneg (ε : ℝ) (hε : 0 ≤ ε) (x : Vec d) : 0 ≤ normSq x / (d : ℝ) + ε :=
  add_nonneg (div_nonneg (normSq_nonneg x) (Nat.cast_nonneg d)) hε

lemma rms_nonneg (ε : ℝ) (x : Vec d) : 0 ≤ rms ε x := Real.sqrt_nonneg _

lemma rms_sq (ε : ℝ) (hε : 0 ≤ ε) (x : Vec d) : rms ε x ^ 2 = normSq x / (d : ℝ) + ε :=
  Real.sq_sqrt (rms_arg_nonneg ε hε x)

lemma rms_pos (ε : ℝ) (hε : 0 < ε) (x : Vec d) : 0 < rms ε x := by
  apply Real.sqrt_pos.mpr
  have := div_nonneg (normSq_nonneg x) (Nat.cast_nonneg (α := ℝ) d)
  linarith

lemma rms_sq_mul (hd : 0 < d) (ε : ℝ) (hε : 0 ≤ ε) (x : Vec d) :
    rms ε x ^ 2 * (d : ℝ) = normSq x + ε * d := by
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [rms_sq ε hε, add_mul, div_mul_cancel₀ _ hD]

lemma rms_zero_smul (c : ℝ) (x : Vec d) : rms 0 (c • x) = |c| * rms 0 x := by
  unfold rms
  rw [normSq_smul, add_zero, add_zero, mul_div_assoc, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

lemma rms_zero_pos (hd : 0 < d) {x : Vec d} (hx : x ≠ 0) : 0 < rms 0 x := by
  apply Real.sqrt_pos.mpr
  have hn : 0 < normSq x :=
    lt_of_le_of_ne (normSq_nonneg x) (fun h => hx ((normSq_eq_zero_iff x).1 h.symm))
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  rw [add_zero]
  exact div_pos hn hD

lemma wrms_eq_smul (γ : Vec d) (ε : ℝ) (x : Vec d) :
    wrms γ ε x = (rms ε x)⁻¹ • gam γ x := by
  funext j
  simp only [wrms, gam, Pi.smul_apply, smul_eq_mul]
  ring

lemma gam_add (γ x y : Vec d) : gam γ (x + y) = gam γ x + gam γ y := by
  funext j
  simp only [gam, Pi.add_apply]
  ring

lemma gam_smul (γ : Vec d) (c : ℝ) (x : Vec d) : gam γ (c • x) = c • gam γ x := by
  funext j
  simp only [gam, Pi.smul_apply, smul_eq_mul]
  ring

lemma gamInv_add (γ x y : Vec d) : gamInv γ (x + y) = gamInv γ x + gamInv γ y := by
  funext j
  simp only [gamInv, Pi.add_apply]
  ring

lemma gamInv_smul (γ : Vec d) (c : ℝ) (x : Vec d) : gamInv γ (c • x) = c • gamInv γ x := by
  funext j
  simp only [gamInv, Pi.smul_apply, smul_eq_mul]
  ring

lemma gam_gamInv {γ : Vec d} (hγ : ∀ j, γ j ≠ 0) (y : Vec d) : gam γ (gamInv γ y) = y := by
  funext j
  simp only [gam, gamInv]
  have := hγ j
  field_simp

lemma gamInv_gam {γ : Vec d} (hγ : ∀ j, γ j ≠ 0) (x : Vec d) : gamInv γ (gam γ x) = x := by
  funext j
  simp only [gam, gamInv]
  have := hγ j
  field_simp

lemma gam_injective {γ : Vec d} (hγ : ∀ j, γ j ≠ 0) : Function.Injective (gam γ) := by
  intro x y h
  rw [← gamInv_gam hγ x, ← gamInv_gam hγ y, h]

lemma gam_zero (γ : Vec d) : gam γ 0 = 0 := by
  funext j
  simp [gam]

/-- `Γ` as a linear map. -/
def gamL (γ : Vec d) : Vec d →ₗ[ℝ] Vec d where
  toFun := gam γ
  map_add' := gam_add γ
  map_smul' c x := gam_smul γ c x

/-- `Γ⁻¹` as a linear map. -/
def gamInvL (γ : Vec d) : Vec d →ₗ[ℝ] Vec d where
  toFun := gamInv γ
  map_add' := gamInv_add γ
  map_smul' c x := gamInv_smul γ c x

/-- The conjugate `Γ⁻¹ A Γ`. -/
def conj (γ : Vec d) (A : Vec d →ₗ[ℝ] Vec d) : Vec d →ₗ[ℝ] Vec d :=
  (gamInvL γ).comp (A.comp (gamL γ))

lemma conj_apply (γ : Vec d) (A : Vec d →ₗ[ℝ] Vec d) (x : Vec d) :
    conj γ A x = gamInv γ (A (gam γ x)) := rfl

lemma gam_conj {γ : Vec d} (hγ : ∀ j, γ j ≠ 0) (A : Vec d →ₗ[ℝ] Vec d) (x : Vec d) :
    A (gam γ x) = gam γ (conj γ A x) := by
  rw [conj_apply, gam_gamInv hγ]

lemma conj_injective {γ : Vec d} (hγ : ∀ j, γ j ≠ 0) {A : Vec d →ₗ[ℝ] Vec d}
    (hA : Function.Injective A) : Function.Injective (conj γ A) := by
  intro x y h
  have h1 : A (gam γ x) = A (gam γ y) := by rw [gam_conj hγ A x, gam_conj hγ A y, h]
  exact gam_injective hγ (hA h1)

/-! ## Part A — the full intertwiner classification -/

/-- **A1 (sufficiency, every `ε`).** An isometry `R` before the norm is intertwined by
`A = Γ R Γ⁻¹` after it. (The converse half of the classification; the new content is A2–A5.) -/
theorem intertwines_of_isometric_conj (γ : Vec d) (ε : ℝ) (R A : Vec d →ₗ[ℝ] Vec d)
    (hR : Isometric R) (hA : ∀ x, A (gam γ x) = gam γ (R x)) : Intertwines γ ε R A := by
  intro x
  have hr : rms ε (R x) = rms ε x := by unfold rms; rw [hR x]
  rw [wrms_eq_smul, wrms_eq_smul, map_smul, hA x, hr]

/-- Coordinate form of the intertwining law at the scaled input `t • x`, cleared of
denominators. -/
lemma intertwine_component (γ : Vec d) (ε : ℝ) (R A : Vec d →ₗ[ℝ] Vec d) (hε : 0 < ε)
    (hI : Intertwines γ ε R A) (x : Vec d) (t : ℝ) (j : Fin d) :
    rms ε (t • x) * (t * gam γ (R x) j) = rms ε (t • R x) * (t * A (gam γ x) j) := by
  have h := hI (t • x)
  simp only [wrms_eq_smul, map_smul, gam_smul] at h
  have hj := congrFun h j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  have h1 := (rms_pos ε hε (t • R x)).ne'
  have h2 := (rms_pos ε hε (t • x)).ne'
  field_simp at hj
  linarith [hj]

/-- Squared, denominator-free form of `intertwine_component`. -/
lemma squared_component (hd : 0 < d) (γ : Vec d) (ε : ℝ) (R A : Vec d →ₗ[ℝ] Vec d)
    (hε : 0 < ε) (hI : Intertwines γ ε R A) (x : Vec d) (t : ℝ) (j : Fin d) :
    (t ^ 2 * normSq x + ε * d) * (t * gam γ (R x) j) ^ 2 =
      (t ^ 2 * normSq (R x) + ε * d) * (t * A (gam γ x) j) ^ 2 := by
  have key := intertwine_component γ ε R A hε hI x t j
  have hs1 := rms_sq_mul hd ε hε.le (t • x)
  have hs2 := rms_sq_mul hd ε hε.le (t • R x)
  rw [normSq_smul] at hs1 hs2
  rw [← hs1, ← hs2]
  linear_combination (d : ℝ) * (rms ε (t • x) * (t * gam γ (R x) j) +
    rms ε (t • R x) * (t * A (gam γ x) j)) * key

/-- **A2 (necessity, `ε > 0`).** If `(R, A)` intertwines the weighted norm with `ε > 0` and `A`
injective, then `R` is a Euclidean isometry and `A Γ = Γ R`. The positive `ε` breaks scale
invariance: comparing the law at `x` and `2x` pins `‖R x‖ = ‖x‖`. -/
theorem intertwiner_forces_isometry (hd : 0 < d) (γ : Vec d) (ε : ℝ) (R A : Vec d →ₗ[ℝ] Vec d)
    (hγ : ∀ j, γ j ≠ 0) (hε : 0 < ε) (hA : Function.Injective A)
    (hI : Intertwines γ ε R A) :
    Isometric R ∧ ∀ x, A (gam γ x) = gam γ (R x) := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hεD : 0 < ε * d := mul_pos hε hD
  have hPQ : ∀ x j, (gam γ (R x) j) ^ 2 = (A (gam γ x) j) ^ 2 ∧
      (gam γ (R x) j) ^ 2 * normSq x = (A (gam γ x) j) ^ 2 * normSq (R x) := by
    intro x j
    have h1 := squared_component hd γ ε R A hε hI x 1 j
    have h2 := squared_component hd γ ε R A hε hI x 2 j
    have f2 : (gam γ (R x) j) ^ 2 * normSq x = (A (gam γ x) j) ^ 2 * normSq (R x) := by
      linear_combination (h2 - 4 * h1) / 12
    have h3 : (ε * d) * ((gam γ (R x) j) ^ 2 - (A (gam γ x) j) ^ 2) = 0 := by
      linear_combination h1 - f2
    have h4 := (mul_eq_zero.mp h3).resolve_left hεD.ne'
    exact ⟨by linarith, f2⟩
  have hiso : Isometric R := by
    intro x
    by_cases hRx : R x = 0
    · have hq : ∀ j, A (gam γ x) j = 0 := by
        intro j
        have h := (hPQ x j).1
        rw [hRx, gam_zero] at h
        have h' : (A (gam γ x) j) ^ 2 = 0 := by rw [← h]; simp
        exact pow_eq_zero_iff (two_ne_zero) |>.1 h'
      have hg : gam γ x = 0 := hA (by rw [map_zero]; funext j; exact hq j)
      have hx : x = 0 := gam_injective hγ (by rw [hg, gam_zero])
      rw [hx, map_zero]
    · obtain ⟨j, hj⟩ : ∃ j, R x j ≠ 0 := by
        by_contra hcon
        exact hRx (funext fun j => Classical.byContradiction fun h => hcon ⟨j, h⟩)
      have hp : (gam γ (R x) j) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (hγ j) hj)
      have h2 := (hPQ x j).2
      rw [← (hPQ x j).1] at h2
      exact (mul_left_cancel₀ hp h2).symm
  refine ⟨hiso, fun x => ?_⟩
  have h := hI x
  have hr : rms ε (R x) = rms ε x := by unfold rms; rw [hiso x]
  rw [wrms_eq_smul, wrms_eq_smul, map_smul, hr] at h
  exact (smul_right_injective (Vec d) (inv_ne_zero (rms_pos ε hε x).ne') h).symm

/-- **A3 (`Upper == Lower` classification, `ε > 0`).** For injective `A`:
`(R, A)` intertwines **iff** `R` is an isometry and `A Γ = Γ R`. -/
theorem wrms_intertwiner_iff_pos (hd : 0 < d) (γ : Vec d) (ε : ℝ) (R A : Vec d →ₗ[ℝ] Vec d)
    (hγ : ∀ j, γ j ≠ 0) (hε : 0 < ε) (hA : Function.Injective A) :
    Intertwines γ ε R A ↔ Isometric R ∧ ∀ x, A (gam γ x) = gam γ (R x) :=
  ⟨intertwiner_forces_isometry hd γ ε R A hγ hε hA,
    fun h => intertwines_of_isometric_conj γ ε R A h.1 h.2⟩

/-- **A4 (uniqueness).** For `ε > 0` the only pre-norm map intertwined by an injective `A` is
`Γ⁻¹ A Γ`. -/
theorem intertwiner_unique (hd : 0 < d) (γ : Vec d) (ε : ℝ) (R A : Vec d →ₗ[ℝ] Vec d)
    (hγ : ∀ j, γ j ≠ 0) (hε : 0 < ε) (hA : Function.Injective A)
    (hI : Intertwines γ ε R A) : R = conj γ A := by
  obtain ⟨_, hAR⟩ := intertwiner_forces_isometry hd γ ε R A hγ hε hA hI
  refine LinearMap.ext fun x => ?_
  rw [conj_apply, hAR, gamInv_gam hγ]

/-- **A5 (existence criterion).** For `ε > 0` an injective post-norm map `A` intertwines some
pre-norm linear map **iff** `Γ⁻¹ A Γ` is a Euclidean isometry. -/
theorem exists_intertwiner_iff_conj_isometric (hd : 0 < d) (γ : Vec d) (ε : ℝ)
    (A : Vec d →ₗ[ℝ] Vec d) (hγ : ∀ j, γ j ≠ 0) (hε : 0 < ε) (hA : Function.Injective A) :
    (∃ R : Vec d →ₗ[ℝ] Vec d, Intertwines γ ε R A) ↔ Isometric (conj γ A) := by
  constructor
  · rintro ⟨R, hR⟩
    have hRc := intertwiner_unique hd γ ε R A hγ hε hA hR
    rw [← hRc]
    exact (intertwiner_forces_isometry hd γ ε R A hγ hε hA hR).1
  · intro h
    exact ⟨conj γ A, intertwines_of_isometric_conj γ ε _ A h (gam_conj hγ A)⟩

/-- At `ε = 0`, an intertwining pair is pointwise parallel: `R x ∥ Γ⁻¹AΓ x`. -/
lemma zero_eps_pointwise_parallel (hd : 0 < d) (γ : Vec d) (R A : Vec d →ₗ[ℝ] Vec d)
    (hγ : ∀ j, γ j ≠ 0) (hI : Intertwines γ 0 R A) (x : Vec d) :
    ∃ l : ℝ, R x = l • conj γ A x := by
  have h := hI x
  rw [wrms_eq_smul, wrms_eq_smul, map_smul] at h
  by_cases hr : rms 0 (R x) = 0
  · refine ⟨0, ?_⟩
    have hD : (0 : ℝ) < d := by exact_mod_cast hd
    unfold rms at hr
    rw [Real.sqrt_eq_zero (rms_arg_nonneg 0 le_rfl (R x)), add_zero] at hr
    have hn : normSq (R x) = 0 := by
      rcases div_eq_zero_iff.mp hr with h0 | h0
      · exact h0
      · exact absurd h0 hD.ne'
    rw [(normSq_eq_zero_iff _).1 hn, zero_smul]
  · refine ⟨rms 0 (R x) * (rms 0 x)⁻¹, gam_injective hγ ?_⟩
    have h' := congrArg (fun v => rms 0 (R x) • v) h
    simp only [smul_smul, mul_inv_cancel₀ hr, one_smul] at h'
    rw [h', gam_smul, ← gam_conj hγ]

/-- Scale and isometry facts forced at `ε = 0` once `R = c • B`. -/
lemma zero_eps_scale_facts (hd : 0 < d) (γ : Vec d) (A : Vec d →ₗ[ℝ] Vec d)
    (hγ : ∀ j, γ j ≠ 0) (hA : Function.Injective A) (c : ℝ)
    (hI : Intertwines γ 0 (c • conj γ A) A) {x : Vec d} (hx : x ≠ 0) :
    0 < c ∧ normSq (conj γ A x) = normSq x := by
  have hBinj : Function.Injective (conj γ A) := conj_injective hγ hA
  have hBx : conj γ A x ≠ 0 := fun h0 => hx (hBinj (by rw [h0, map_zero]))
  obtain ⟨j, hj⟩ : ∃ j, conj γ A x j ≠ 0 := by
    by_contra hcon
    exact hBx (funext fun j => Classical.byContradiction fun h => hcon ⟨j, h⟩)
  have hg : gam γ (conj γ A x) j ≠ 0 := mul_ne_zero (hγ j) hj
  have h := hI x
  rw [LinearMap.smul_apply, wrms_eq_smul, wrms_eq_smul, map_smul, rms_zero_smul, gam_smul,
    gam_conj hγ A x] at h
  have hc := congrFun h j
  simp only [Pi.smul_apply, smul_eq_mul] at hc
  have hrx := rms_zero_pos hd hx
  have key : (|c| * rms 0 (conj γ A x))⁻¹ * c = (rms 0 x)⁻¹ := by
    have : ((|c| * rms 0 (conj γ A x))⁻¹ * c) * gam γ (conj γ A x) j = (rms 0 x)⁻¹ * gam γ (conj γ A x) j := by
      rw [← hc]; ring
    exact mul_right_cancel₀ hg this
  have hpos : 0 < (|c| * rms 0 (conj γ A x))⁻¹ * c := by rw [key]; exact inv_pos.mpr hrx
  have hcpos : 0 < c := by
    by_contra hcn
    replace hcn := not_lt.mp hcn
    have hnn : 0 ≤ (|c| * rms 0 (conj γ A x))⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (abs_nonneg c) (rms_nonneg 0 (conj γ A x)))
    have : (|c| * rms 0 (conj γ A x))⁻¹ * c ≤ 0 := mul_nonpos_iff.mpr (Or.inl ⟨hnn, hcn⟩)
    linarith
  refine ⟨hcpos, ?_⟩
  rw [abs_of_pos hcpos, mul_inv] at key
  have hinv : (rms 0 (conj γ A x))⁻¹ = (rms 0 x)⁻¹ := by
    rw [← key]
    calc (rms 0 (conj γ A x))⁻¹ = (c⁻¹ * c) * (rms 0 (conj γ A x))⁻¹ := by
          rw [inv_mul_cancel₀ hcpos.ne', one_mul]
      _ = c⁻¹ * (rms 0 (conj γ A x))⁻¹ * c := by ring
  have hr : rms 0 (conj γ A x) = rms 0 x := inv_injective hinv
  unfold rms at hr
  rw [Real.sqrt_inj (rms_arg_nonneg 0 le_rfl _) (rms_arg_nonneg 0 le_rfl _)] at hr
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h3 : normSq (conj γ A x) / d = normSq x / d := by linarith
  field_simp at h3
  exact h3

/-- **A6 (full classification at `ε = 0`: exactly one scale freedom).** For injective `A`,
`(R, A)` intertwines the scale-invariant weighted norm **iff** there is `c > 0` with
`Γ⁻¹ A Γ` isometric and `R = c • Γ⁻¹ A Γ`. -/
theorem wrms_intertwiner_iff_zero (hd : 0 < d) (γ : Vec d) (R A : Vec d →ₗ[ℝ] Vec d)
    (hγ : ∀ j, γ j ≠ 0) (hA : Function.Injective A) :
    Intertwines γ 0 R A ↔ ∃ c : ℝ, 0 < c ∧ Isometric (conj γ A) ∧ R = c • conj γ A := by
  constructor
  · intro hI
    have hBinj : Function.Injective (conj γ A) := conj_injective hγ hA
    let Be : Vec d ≃ₗ[ℝ] Vec d := LinearEquiv.ofInjectiveEndo (conj γ A) hBinj
    have hBe : ∀ y, Be y = conj γ A y := fun y => rfl
    let f : Vec d →ₗ[ℝ] Vec d := (Be.symm : Vec d →ₗ[ℝ] Vec d).comp R
    have hf : ∀ v, ¬ LinearIndependent ℝ ![v, f v] := by
      intro v hli
      obtain ⟨l, hl⟩ := zero_eps_pointwise_parallel hd γ R A hγ hI v
      have hfv : f v = l • v := by
        change Be.symm (R v) = l • v
        rw [hl, ← hBe, map_smul, LinearEquiv.symm_apply_apply]
      have := LinearIndependent.pair_iff.mp hli l (-1) (by rw [hfv]; simp)
      norm_num at this
    obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hf
    have hRc : R = c • conj γ A := by
      refine LinearMap.ext fun v => ?_
      have hv' : Be.symm (R v) = c • v := LinearMap.congr_fun hc v
      have := congrArg Be hv'
      rw [LinearEquiv.apply_symm_apply, map_smul, hBe] at this
      rw [this, LinearMap.smul_apply]
    have hI' : Intertwines γ 0 (c • conj γ A) A := by rw [← hRc]; exact hI
    obtain ⟨hcpos, _⟩ := zero_eps_scale_facts hd γ A hγ hA c hI'
      (x := fun _ => (1 : ℝ)) (by
        intro h0
        have h1 := congrFun h0 ⟨0, hd⟩
        simp at h1)
    refine ⟨c, hcpos, ?_, hRc⟩
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero]
    · exact (zero_eps_scale_facts hd γ A hγ hA c hI' hx).2
  · rintro ⟨c, hc, hB, hR⟩
    intro x
    rw [hR, LinearMap.smul_apply, wrms_eq_smul, wrms_eq_smul, map_smul, rms_zero_smul,
      abs_of_pos hc, gam_smul, gam_conj hγ A x]
    have hr : rms 0 (conj γ A x) = rms 0 x := by unfold rms; rw [hB x]
    rw [hr, smul_smul, mul_inv]
    congr 1
    calc c⁻¹ * (rms 0 x)⁻¹ * c = (c⁻¹ * c) * (rms 0 x)⁻¹ := by ring
      _ = (rms 0 x)⁻¹ := by rw [inv_mul_cancel₀ hc.ne', one_mul]

/-- **A7 (countermodel: injectivity of `A` is necessary).** `R = 0`, `A = 0` intertwine the
weighted norm for every `γ, ε`, yet `R` is not an isometry. -/
theorem injectivity_hypothesis_necessary (hd : 0 < d) (γ : Vec d) (ε : ℝ) :
    Intertwines γ ε 0 0 ∧ ¬ Isometric (0 : Vec d →ₗ[ℝ] Vec d) := by
  refine ⟨fun x => ?_, fun h => ?_⟩
  · funext j
    simp [wrms]
  · have h1 := h (fun _ => 1)
    rw [LinearMap.zero_apply, normSq_zero, normSq_ones] at h1
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    exact this h1.symm

lemma conj_id {γ : Vec d} (hγ : ∀ j, γ j ≠ 0) : conj γ LinearMap.id = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  rw [conj_apply, LinearMap.id_apply, gamInv_gam hγ, LinearMap.id_apply]

lemma isometric_id : Isometric (LinearMap.id : Vec d →ₗ[ℝ] Vec d) := fun _ => rfl

/-- **A8 (countermodel: `ε > 0` is necessary for the isometry conclusion).** At `ε = 0`
the non-isometric pair `R = 2·I`, `A = I` intertwines; at every `ε > 0` it does not. -/
theorem eps_pos_necessary_for_isometry (hd : 0 < d) (γ : Vec d) (hγ : ∀ j, γ j ≠ 0) :
    Intertwines γ 0 ((2 : ℝ) • LinearMap.id) LinearMap.id ∧
      ¬ Isometric ((2 : ℝ) • (LinearMap.id : Vec d →ₗ[ℝ] Vec d)) ∧
      ∀ ε : ℝ, 0 < ε → ¬ Intertwines γ ε ((2 : ℝ) • LinearMap.id) LinearMap.id := by
  have hnot : ¬ Isometric ((2 : ℝ) • (LinearMap.id : Vec d →ₗ[ℝ] Vec d)) := by
    intro h
    have h1 := h (fun _ => 1)
    rw [LinearMap.smul_apply, LinearMap.id_apply, normSq_smul, normSq_ones] at h1
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    apply this
    linarith
  refine ⟨?_, hnot, fun ε hε hI => hnot ?_⟩
  · refine (wrms_intertwiner_iff_zero hd γ _ _ hγ (fun _ _ h => h)).2 ⟨2, by norm_num, ?_, ?_⟩
    · rw [conj_id hγ]; exact isometric_id
    · rw [conj_id hγ]
  · exact (intertwiner_forces_isometry hd γ ε _ _ hγ hε (fun _ _ h => h) hI).1

/-! ### A non-degenerate witness: `γ = (3, 1)` with the coordinate swap -/

/-- The coordinate swap on `ℝ²` as a linear map. -/
def swapL : Vec 2 →ₗ[ℝ] Vec 2 where
  toFun x := ![x 1, x 0]
  map_add' x y := by
    funext i
    fin_cases i <;> simp
  map_smul' c x := by
    funext i
    fin_cases i <;> simp

/-- The conjugate output action `Γ R Γ⁻¹` for `γ = (3, 1)`, `R = swap`. -/
def swapConj : Vec 2 →ₗ[ℝ] Vec 2 := (gamL ![3, 1]).comp (swapL.comp (gamInvL ![3, 1]))

lemma swapL_isometric : Isometric swapL := by
  intro x
  show normSq ![x 1, x 0] = normSq x
  simp only [normSq, dot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **A9 (realisability witness).** With `γ = (3,1)` and `R = swap`: (i) the conjugate
`A = Γ R Γ⁻¹` intertwines for every `ε`; (ii) this `A` is *not* orthogonal (`‖A e₀‖² = 1/9`);
(iii) the naive unconjugated output map `A = R` intertwines for no `ε > 0`. -/
theorem conj_swap_witness :
    (∀ ε : ℝ, Intertwines ![3, 1] ε swapL swapConj) ∧
      normSq (swapConj ![1, 0]) = 1 / 9 ∧ normSq (![1, 0] : Vec 2) = 1 ∧
      ∀ ε : ℝ, 0 < ε → ¬ Intertwines ![3, 1] ε swapL swapL := by
  have hγ : ∀ j, (![3, 1] : Vec 2) j ≠ 0 := by
    intro j
    fin_cases j <;> norm_num
  refine ⟨fun ε => intertwines_of_isometric_conj _ ε _ _ swapL_isometric ?_, ?_, ?_, ?_⟩
  · intro x
    change gam ![3, 1] (swapL (gamInv ![3, 1] (gam ![3, 1] x))) = gam ![3, 1] (swapL x)
    rw [gamInv_gam hγ]
  · show normSq (gam ![3, 1] (swapL (gamInv ![3, 1] ![1, 0]))) = 1 / 9
    norm_num [swapL, gam, gamInv, normSq, dot, Fin.sum_univ_two]
  · simp [normSq, dot, Fin.sum_univ_two]
  · intro ε hε hI
    have hinj : Function.Injective swapL := by
      intro x y h
      funext i
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [swapL] at h0 h1
      fin_cases i
      · exact h1
      · exact h0
    have h := (intertwiner_forces_isometry (by norm_num) _ ε _ _ hγ hε hinj hI).2 ![1, 0]
    have h1 := congrFun h 1
    simp [swapL, gam] at h1


/-! ## Part B — kernel escape for aliased pairs of unequal rms -/

/-- Householder robe `H_u x = x − (2⟨u,x⟩/‖u‖²) u`. -/
def householder (u x : Vec d) : Vec d := fun j => x j - (2 * dot u x / normSq u) * u j

/-- Normalised pre-gain vector `x / rms_ε(x)`. -/
def nrm (ε : ℝ) (x : Vec d) : Vec d := fun j => x j / rms ε x

/-- Normalised contrast `δ̂ = x₁/rms(x₁) − x₂/rms(x₂)`. -/
def contrast (ε : ℝ) (x₁ x₂ : Vec d) : Vec d := nrm ε x₁ - nrm ε x₂

/-- Frozen reader row `w` placed after the weighted norm. -/
def reader (w γ : Vec d) (ε : ℝ) (x : Vec d) : ℝ := dot w (wrms γ ε x)

/-- The escape axis for unequal norms: weighted row plus *normalised* contrast. -/
def escAxis (w γ : Vec d) (ε : ℝ) (x₁ x₂ : Vec d) : Vec d := gam γ w + contrast ε x₁ x₂

lemma dot_add_right (u x y : Vec d) : dot u (x + y) = dot u x + dot u y := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

lemma dot_sub_right (u x y : Vec d) : dot u (x - y) = dot u x - dot u y := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

lemma dot_smul_right (u x : Vec d) (c : ℝ) : dot u (c • x) = c * dot u x := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma dot_comm (u v : Vec d) : dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma dot_add_left (u v x : Vec d) : dot (u + v) x = dot u x + dot v x := by
  rw [dot_comm, dot_add_right, dot_comm x u, dot_comm x v]

lemma dot_sub_left (u v x : Vec d) : dot (u - v) x = dot u x - dot v x := by
  rw [dot_comm, dot_sub_right, dot_comm x u, dot_comm x v]

lemma dot_smul_left (u x : Vec d) (c : ℝ) : dot (c • u) x = c * dot u x := by
  rw [dot_comm, dot_smul_right, dot_comm]

lemma dot_zero_right (u : Vec d) : dot u 0 = 0 := by
  simp [dot]

lemma dot_sq_le (a b : Vec d) : dot a b ^ 2 ≤ normSq a * normSq b := by
  unfold normSq dot
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp only [sq] at h ⊢
  exact h

lemma householder_eq (u x : Vec d) : householder u x = x - (2 * dot u x / normSq u) • u := by
  funext j
  simp only [householder, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- `H_u` as a linear map. -/
def hhL (u : Vec d) : Vec d →ₗ[ℝ] Vec d where
  toFun := householder u
  map_add' x y := by
    funext j
    simp only [householder, dot_add_right, Pi.add_apply]
    ring
  map_smul' c x := by
    funext j
    simp only [householder, dot_smul_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma hhL_apply (u x : Vec d) : hhL u x = householder u x := rfl

lemma dot_householder (v u y : Vec d) :
    dot v (householder u y) = dot v y - (2 * dot u y / normSq u) * dot v u := by
  rw [householder_eq, dot_sub_right, dot_smul_right]

/-- `H_u` is a Euclidean isometry (re-derived helper; any nonzero axis). -/
lemma householder_isometric (u : Vec d) (hu : normSq u ≠ 0) : Isometric (hhL u) := by
  intro x
  rw [hhL_apply, householder_eq]
  unfold normSq
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_smul_left, dot_smul_right,
    dot_smul_right, dot_smul_left, dot_comm x u]
  have hcN : (2 * dot u x / normSq u) * normSq u = 2 * dot u x := div_mul_cancel₀ _ hu
  unfold normSq at hcN
  linear_combination (2 * dot u x / dot u u) * hcN

lemma nrm_eq_smul (ε : ℝ) (x : Vec d) : nrm ε x = (rms ε x)⁻¹ • x := by
  funext j
  simp only [nrm, Pi.smul_apply, smul_eq_mul]
  ring

lemma nrm_isometric (ε : ℝ) (U : Vec d →ₗ[ℝ] Vec d) (hU : Isometric U) (x : Vec d) :
    nrm ε (U x) = U (nrm ε x) := by
  have hr : rms ε (U x) = rms ε x := by unfold rms; rw [hU x]
  rw [nrm_eq_smul, nrm_eq_smul, map_smul, hr]

lemma reader_eq_dot_nrm (w γ : Vec d) (ε : ℝ) (x : Vec d) :
    reader w γ ε x = dot (gam γ w) (nrm ε x) := by
  unfold reader dot wrms nrm gam
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **B1 (exact gap law for every pre-norm isometry, any `ε`).** The frozen weighted reader sees a
pre-norm isometry `U` only through the normalised contrast:
`reader(U x₁) − reader(U x₂) = ⟨γ ⊙ w, U δ̂⟩`. No equal-norm assumption. -/
theorem isometric_robe_gap (w γ : Vec d) (ε : ℝ) (x₁ x₂ : Vec d) (U : Vec d →ₗ[ℝ] Vec d)
    (hU : Isometric U) :
    reader w γ ε (U x₁) - reader w γ ε (U x₂) = dot (gam γ w) (U (contrast ε x₁ x₂)) := by
  rw [reader_eq_dot_nrm, reader_eq_dot_nrm, nrm_isometric ε U hU, nrm_isometric ε U hU,
    contrast, map_sub, dot_sub_right]

/-- **B2 (aliasing criterion).** `x₁, x₂` are aliased by the weighted reader iff the weighted row
is orthogonal to the normalised contrast. -/
theorem aliased_iff (w γ : Vec d) (ε : ℝ) (x₁ x₂ : Vec d) :
    reader w γ ε x₁ = reader w γ ε x₂ ↔ dot (gam γ w) (contrast ε x₁ x₂) = 0 := by
  rw [reader_eq_dot_nrm, reader_eq_dot_nrm, contrast, dot_sub_right, sub_eq_zero]

/-- **B3 (sharp upper bound).** No pre-norm isometry separates by more than `‖γ ⊙ w‖ ‖δ̂‖`. -/
theorem escape_gap_sq_le (w γ : Vec d) (ε : ℝ) (x₁ x₂ : Vec d) (U : Vec d →ₗ[ℝ] Vec d)
    (hU : Isometric U) :
    (reader w γ ε (U x₁) - reader w γ ε (U x₂)) ^ 2 ≤
      normSq (gam γ w) * normSq (contrast ε x₁ x₂) := by
  rw [isometric_robe_gap w γ ε x₁ x₂ U hU, ← hU (contrast ε x₁ x₂)]
  exact dot_sq_le _ _

/-- **B4 (closed-form escape for UNEQUAL norms).** If the pair is aliased, the weighted row is
nonzero and the normalised contrast is nonzero, the robe with axis `γ ⊙ w + δ̂` separates it,
with gap exactly `−2‖v‖²‖δ̂‖²/(‖v‖² + ‖δ̂‖²)`, `v = γ ⊙ w`. -/
theorem unequal_norm_escape (w γ : Vec d) (ε : ℝ) (x₁ x₂ : Vec d) (hv : gam γ w ≠ 0)
    (hδ : contrast ε x₁ x₂ ≠ 0) (halias : reader w γ ε x₁ = reader w γ ε x₂) :
    normSq (escAxis w γ ε x₁ x₂) = normSq (gam γ w) + normSq (contrast ε x₁ x₂) ∧
      normSq (escAxis w γ ε x₁ x₂) ≠ 0 ∧
      reader w γ ε (householder (escAxis w γ ε x₁ x₂) x₁) -
          reader w γ ε (householder (escAxis w γ ε x₁ x₂) x₂) =
        -(2 * normSq (gam γ w) * normSq (contrast ε x₁ x₂) /
          (normSq (gam γ w) + normSq (contrast ε x₁ x₂))) ∧
      reader w γ ε (householder (escAxis w γ ε x₁ x₂) x₁) ≠
          reader w γ ε (householder (escAxis w γ ε x₁ x₂) x₂) := by
  have horth := (aliased_iff w γ ε x₁ x₂).1 halias
  have hvpos : 0 < normSq (gam γ w) :=
    lt_of_le_of_ne (normSq_nonneg _) (fun h => hv ((normSq_eq_zero_iff _).1 h.symm))
  have hδpos : 0 < normSq (contrast ε x₁ x₂) :=
    lt_of_le_of_ne (normSq_nonneg _) (fun h => hδ ((normSq_eq_zero_iff _).1 h.symm))
  have hu : normSq (escAxis w γ ε x₁ x₂) = normSq (gam γ w) + normSq (contrast ε x₁ x₂) := by
    unfold normSq escAxis
    rw [dot_add_left, dot_add_right, dot_add_right, dot_comm (contrast ε x₁ x₂) (gam γ w),
      horth]
    ring
  have hu0 : normSq (escAxis w γ ε x₁ x₂) ≠ 0 := by rw [hu]; linarith
  have hgap : reader w γ ε (householder (escAxis w γ ε x₁ x₂) x₁) -
      reader w γ ε (householder (escAxis w γ ε x₁ x₂) x₂) =
        -(2 * normSq (gam γ w) * normSq (contrast ε x₁ x₂) /
          (normSq (gam γ w) + normSq (contrast ε x₁ x₂))) := by
    rw [← hhL_apply, ← hhL_apply,
      isometric_robe_gap w γ ε x₁ x₂ _ (householder_isometric _ hu0), hhL_apply,
      dot_householder, hu]
    have h1 : dot (escAxis w γ ε x₁ x₂) (contrast ε x₁ x₂) = normSq (contrast ε x₁ x₂) := by
      unfold escAxis normSq
      rw [dot_add_left, horth, zero_add]
    have h2 : dot (gam γ w) (escAxis w γ ε x₁ x₂) = normSq (gam γ w) := by
      unfold escAxis normSq
      rw [dot_add_right, horth, add_zero]
    rw [h1, h2, horth]
    ring
  refine ⟨hu, hu0, hgap, fun h => ?_⟩
  have h0 := sub_eq_zero.mpr h
  rw [hgap] at h0
  have : 0 < 2 * normSq (gam γ w) * normSq (contrast ε x₁ x₂) /
      (normSq (gam γ w) + normSq (contrast ε x₁ x₂)) :=
    div_pos (mul_pos (mul_pos two_pos hvpos) hδpos) (add_pos hvpos hδpos)
  linarith

/-- **B5 (the supremum is attained).** With `α = ‖γ ⊙ w‖`, `β = ‖δ̂‖`, the axis
`α δ̂ − β (γ ⊙ w)` separates an aliased pair by exactly `α β`, matching `escape_gap_sq_le`. -/
theorem escape_sup_attained (w γ : Vec d) (ε : ℝ) (x₁ x₂ : Vec d) (hv : gam γ w ≠ 0)
    (hδ : contrast ε x₁ x₂ ≠ 0) (halias : reader w γ ε x₁ = reader w γ ε x₂) :
    let α := Real.sqrt (normSq (gam γ w))
    let β := Real.sqrt (normSq (contrast ε x₁ x₂))
    let u := α • contrast ε x₁ x₂ - β • gam γ w
    normSq u ≠ 0 ∧
      reader w γ ε (householder u x₁) - reader w γ ε (householder u x₂) = α * β ∧
      (α * β) ^ 2 = normSq (gam γ w) * normSq (contrast ε x₁ x₂) := by
  intro α β u
  have horth := (aliased_iff w γ ε x₁ x₂).1 halias
  have hvpos : 0 < normSq (gam γ w) :=
    lt_of_le_of_ne (normSq_nonneg _) (fun h => hv ((normSq_eq_zero_iff _).1 h.symm))
  have hδpos : 0 < normSq (contrast ε x₁ x₂) :=
    lt_of_le_of_ne (normSq_nonneg _) (fun h => hδ ((normSq_eq_zero_iff _).1 h.symm))
  have hα : α ^ 2 = normSq (gam γ w) := Real.sq_sqrt (normSq_nonneg _)
  have hβ : β ^ 2 = normSq (contrast ε x₁ x₂) := Real.sq_sqrt (normSq_nonneg _)
  have hαpos : 0 < α := Real.sqrt_pos.mpr hvpos
  have hβpos : 0 < β := Real.sqrt_pos.mpr hδpos
  have hcv : dot (contrast ε x₁ x₂) (gam γ w) = 0 := by rw [dot_comm]; exact horth
  have e1 : dot (contrast ε x₁ x₂) (contrast ε x₁ x₂) = β ^ 2 := hβ.symm
  have e2 : dot (gam γ w) (gam γ w) = α ^ 2 := hα.symm
  have hNu : normSq u = 2 * α ^ 2 * β ^ 2 := by
    show dot (α • contrast ε x₁ x₂ - β • gam γ w) (α • contrast ε x₁ x₂ - β • gam γ w) = _
    simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, hcv, horth, e1, e2]
    ring
  have hu0 : normSq u ≠ 0 := by rw [hNu]; positivity
  have hud : dot u (contrast ε x₁ x₂) = α * β ^ 2 := by
    show dot (α • contrast ε x₁ x₂ - β • gam γ w) (contrast ε x₁ x₂) = _
    simp only [dot_sub_left, dot_smul_left, horth, e1]
    ring
  have hvu : dot (gam γ w) u = -(β * α ^ 2) := by
    show dot (gam γ w) (α • contrast ε x₁ x₂ - β • gam γ w) = _
    simp only [dot_sub_right, dot_smul_right, horth, e2]
    ring
  refine ⟨hu0, ?_, by rw [mul_pow, hα, hβ]⟩
  rw [← hhL_apply, ← hhL_apply, isometric_robe_gap w γ ε x₁ x₂ _ (householder_isometric _ hu0),
    hhL_apply, dot_householder, hud, hNu, hvu, horth]
  field_simp
  ring

/-- **B6 (exact escapability criterion).** For an aliased pair and a nonzero weighted row, some
Householder robe separates the pair **iff** the normalised contrast is nonzero. -/
theorem escape_possible_iff (w γ : Vec d) (ε : ℝ) (x₁ x₂ : Vec d) (hv : gam γ w ≠ 0)
    (halias : reader w γ ε x₁ = reader w γ ε x₂) :
    (∃ u : Vec d, normSq u ≠ 0 ∧
        reader w γ ε (householder u x₁) ≠ reader w γ ε (householder u x₂)) ↔
      contrast ε x₁ x₂ ≠ 0 := by
  constructor
  · rintro ⟨u, hu, hne⟩ hδ
    apply hne
    have h := isometric_robe_gap w γ ε x₁ x₂ (hhL u) (householder_isometric u hu)
    rw [hδ, map_zero, dot_zero_right, hhL_apply, hhL_apply] at h
    exact sub_eq_zero.mp h
  · intro hδ
    obtain ⟨_, hu0, _, hne⟩ := unequal_norm_escape w γ ε x₁ x₂ hv hδ halias
    exact ⟨_, hu0, hne⟩

lemma smul_nrm (ε : ℝ) (x : Vec d) (hr : rms ε x ≠ 0) : rms ε x • nrm ε x = x := by
  rw [nrm_eq_smul, smul_smul, mul_inv_cancel₀ hr, one_smul]

lemma normSq_eq_rms_sq_mul (ε : ℝ) (x : Vec d) (hr : rms ε x ≠ 0) :
    normSq x = rms ε x ^ 2 * normSq (nrm ε x) := by
  rw [nrm_eq_smul, normSq_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr, one_pow, one_mul]

/-- **B7 (`ε > 0` ⇒ the normalisation is injective).** -/
theorem nrm_injective_of_pos (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) {x₁ x₂ : Vec d}
    (h : nrm ε x₁ = nrm ε x₂) : x₁ = x₂ := by
  have hr1 := rms_pos ε hε x₁
  have hr2 := rms_pos ε hε x₂
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have e1 := rms_sq_mul hd ε hε.le x₁
  have e2 := rms_sq_mul hd ε hε.le x₂
  rw [normSq_eq_rms_sq_mul ε x₁ hr1.ne', h] at e1
  rw [normSq_eq_rms_sq_mul ε x₂ hr2.ne'] at e2
  have hk : rms ε x₁ ^ 2 * ((d : ℝ) - normSq (nrm ε x₂)) = ε * d := by linear_combination e1
  have hk0 : (d : ℝ) - normSq (nrm ε x₂) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    have := mul_pos hε hD
    linarith
  have hsq : rms ε x₁ ^ 2 = rms ε x₂ ^ 2 := by
    have h3 : (rms ε x₁ ^ 2 - rms ε x₂ ^ 2) * ((d : ℝ) - normSq (nrm ε x₂)) = 0 := by
      linear_combination e1 - e2
    have := (mul_eq_zero.mp h3).resolve_right hk0
    linarith
  have hr : rms ε x₁ = rms ε x₂ := by nlinarith
  rw [← smul_nrm ε x₁ hr1.ne', ← smul_nrm ε x₂ hr2.ne', hr, h]

/-- **B8 (`ε > 0`: every distinct aliased pair escapes).** -/
theorem every_distinct_aliased_pair_escapes_pos (hd : 0 < d) (w γ : Vec d) (ε : ℝ)
    (hε : 0 < ε) (x₁ x₂ : Vec d) (hv : gam γ w ≠ 0) (hne : x₁ ≠ x₂)
    (halias : reader w γ ε x₁ = reader w γ ε x₂) :
    ∃ u : Vec d, normSq u ≠ 0 ∧
      reader w γ ε (householder u x₁) ≠ reader w γ ε (householder u x₂) := by
  refine (escape_possible_iff w γ ε x₁ x₂ hv halias).2 fun hδ => hne ?_
  exact nrm_injective_of_pos hd ε hε (sub_eq_zero.mp hδ)

lemma wrms_zero_smul_pos (γ : Vec d) {c : ℝ} (hc : 0 < c) (y : Vec d) :
    wrms γ 0 (c • y) = wrms γ 0 y := by
  rw [wrms_eq_smul, wrms_eq_smul, rms_zero_smul, abs_of_pos hc, gam_smul, smul_smul, mul_inv]
  congr 1
  calc c⁻¹ * (rms 0 y)⁻¹ * c = (c⁻¹ * c) * (rms 0 y)⁻¹ := by ring
    _ = (rms 0 y)⁻¹ := by rw [inv_mul_cancel₀ hc.ne', one_mul]

lemma nrm_zero_smul_pos {c : ℝ} (hc : 0 < c) (y : Vec d) : nrm 0 (c • y) = nrm 0 y := by
  rw [nrm_eq_smul, nrm_eq_smul, rms_zero_smul, abs_of_pos hc, smul_smul, mul_inv]
  congr 1
  calc c⁻¹ * (rms 0 y)⁻¹ * c = (c⁻¹ * c) * (rms 0 y)⁻¹ := by ring
    _ = (rms 0 y)⁻¹ := by rw [inv_mul_cancel₀ hc.ne', one_mul]

/-- **B9 (countermodel: `ε = 0` collinear pairs are unescapable).** For `x ≠ 0`, the distinct
inputs `x` and `2x` are aliased by every weighted reader, and stay aliased after every pre-norm
isometry. So `ε > 0` is necessary in B8. -/
theorem zero_eps_collinear_unescapable (x : Vec d) (hx : x ≠ 0) :
    (2 : ℝ) • x ≠ x ∧ contrast 0 ((2 : ℝ) • x) x = 0 ∧
      ∀ (w γ : Vec d) (U : Vec d →ₗ[ℝ] Vec d), Isometric U →
        reader w γ 0 (U ((2 : ℝ) • x)) = reader w γ 0 (U x) := by
  have hc : contrast 0 ((2 : ℝ) • x) x = 0 := by
    rw [contrast, nrm_zero_smul_pos two_pos, sub_self]
  refine ⟨fun h => hx ?_, hc, fun w γ U hU => ?_⟩
  · funext j
    have hj := congrFun h j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    simp only [Pi.zero_apply]
    linarith
  · have h := isometric_robe_gap w γ 0 ((2 : ℝ) • x) x U hU
    rw [hc, map_zero, dot_zero_right] at h
    exact sub_eq_zero.mp h

/-- **B10 (obstruction: a robe whose axis is orthogonal to the weighted row is invisible).** -/
theorem orth_axis_invisible (w γ : Vec d) (ε : ℝ) (u : Vec d) (hu : normSq u ≠ 0)
    (horth : dot (gam γ w) u = 0) (x : Vec d) :
    reader w γ ε (householder u x) = reader w γ ε x := by
  rw [← hhL_apply, reader_eq_dot_nrm, nrm_isometric ε _ (householder_isometric u hu),
    hhL_apply, dot_householder, horth, mul_zero, sub_zero, ← reader_eq_dot_nrm]

lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

lemma sqrt_sixteen : Real.sqrt 16 = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- **B11 (realisability witness + countermodel to the Stage-1 axis).** `d = 2`, `ε = 3`,
`γ = (1,3)`, `w = (2/5,2/5)`, `x₁ = (1,1)` (`rms = 2`), `x₂ = (5,1)` (`rms = 4`).
(i) the pair is aliased; (ii) the norms differ; (iii) the raw-difference axis
`γ ⊙ w + (x₁ − x₂) = (−18/5, 6/5)` is orthogonal to `γ ⊙ w`, so its robe is invisible to the
reader on *every* input; (iv) the normalised axis `γ ⊙ w + δ̂ = (−7/20, 29/20)` separates the pair
with gap exactly `−80/89`. -/
theorem raw_contrast_axis_fails_normalized_axis_separates :
    let γ : Vec 2 := ![1, 3]
    let w : Vec 2 := ![2 / 5, 2 / 5]
    let x₁ : Vec 2 := ![1, 1]
    let x₂ : Vec 2 := ![5, 1]
    reader w γ 3 x₁ = reader w γ 3 x₂ ∧ rms 3 x₁ = 2 ∧ rms 3 x₂ = 4 ∧
      gam γ w + (x₁ - x₂) = ![-18 / 5, 6 / 5] ∧
      (∀ x : Vec 2, reader w γ 3 (householder ![-18 / 5, 6 / 5] x) = reader w γ 3 x) ∧
      escAxis w γ 3 x₁ x₂ = ![-7 / 20, 29 / 20] ∧
      reader w γ 3 (householder (escAxis w γ 3 x₁ x₂) x₁) -
          reader w γ 3 (householder (escAxis w γ 3 x₁ x₂) x₂) = -80 / 89 := by
  intro γ w x₁ x₂
  have hr1 : rms 3 x₁ = 2 := by
    unfold rms
    rw [show normSq x₁ / ((2 : ℕ) : ℝ) + 3 = 4 by
      norm_num [x₁, normSq, dot, Fin.sum_univ_two]]
    exact sqrt_four
  have hr2 : rms 3 x₂ = 4 := by
    unfold rms
    rw [show normSq x₂ / ((2 : ℕ) : ℝ) + 3 = 16 by
      norm_num [x₂, normSq, dot, Fin.sum_univ_two]]
    exact sqrt_sixteen
  have hc : contrast 3 x₁ x₂ = ![-3 / 4, 1 / 4] := by
    funext j
    fin_cases j <;> norm_num [contrast, nrm, hr1, hr2, x₁, x₂]
  have hv : gam γ w = ![2 / 5, 6 / 5] := by
    funext j
    fin_cases j <;> norm_num [gam, γ, w]
  have halias : reader w γ 3 x₁ = reader w γ 3 x₂ := by
    rw [aliased_iff, hv, hc]
    norm_num [dot, Fin.sum_univ_two]
  have hax : escAxis w γ 3 x₁ x₂ = ![-7 / 20, 29 / 20] := by
    rw [escAxis, hv, hc]
    funext j
    fin_cases j <;> norm_num
  refine ⟨halias, hr1, hr2, ?_, fun x => ?_, hax, ?_⟩
  · rw [hv]
    funext j
    fin_cases j <;> norm_num [x₁, x₂]
  · apply orth_axis_invisible
    · norm_num [normSq, dot, Fin.sum_univ_two]
    · rw [hv]
      norm_num [dot, Fin.sum_univ_two]
  · have hvne : gam γ w ≠ 0 := by
      rw [hv]
      intro h
      have := congrFun h 0
      norm_num at this
    have hδne : contrast 3 x₁ x₂ ≠ 0 := by
      rw [hc]
      intro h
      have := congrFun h 0
      norm_num at this
    obtain ⟨_, _, hgap, _⟩ := unequal_norm_escape w γ 3 x₁ x₂ hvne hδne halias
    rw [hgap, hv, hc]
    norm_num [normSq, dot, Fin.sum_univ_two]

/-! ## Part C — the exact routed-robe rank law behind a weighted RMSNorm -/

/-- Routed weighted reader: route `k` applies the pre-norm linear map `U k`, then the weighted
norm, then the `r`-row frozen reader `W`; outputs are indexed by `(route, row)`. -/
def routedReader {K r : ℕ} (W : Fin r → Vec d) (γ : Vec d) (ε : ℝ)
    (U : Fin K → (Vec d →ₗ[ℝ] Vec d)) (x : Vec d) : Fin K × Fin r → ℝ :=
  fun p => dot (W p.2) (wrms γ ε (U p.1 x))

/-- The stacked linear map `x ↦ (W Γ U_k x)_k` (all routes, gain applied, no normalisation). -/
def stackL {K r : ℕ} (W : Fin r → Vec d) (γ : Vec d) (U : Fin K → (Vec d →ₗ[ℝ] Vec d)) :
    Vec d →ₗ[ℝ] (Fin K × Fin r → ℝ) where
  toFun x := fun p => dot (W p.2) (gam γ (U p.1 x))
  map_add' x y := by
    funext p
    simp only [map_add, gam_add, dot_add_right, Pi.add_apply]
  map_smul' c x := by
    funext p
    simp only [map_smul, gam_smul, dot_smul_right, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]

lemma routedReader_eq {K r : ℕ} (W : Fin r → Vec d) (γ : Vec d) (ε : ℝ)
    (U : Fin K → (Vec d →ₗ[ℝ] Vec d)) (x : Vec d) (p : Fin K × Fin r) :
    routedReader W γ ε U x p = (rms ε (U p.1 x))⁻¹ * stackL W γ U x p := by
  show dot (W p.2) (wrms γ ε (U p.1 x)) = (rms ε (U p.1 x))⁻¹ * dot (W p.2) (gam γ (U p.1 x))
  rw [wrms_eq_smul, dot_smul_right]

lemma routedReader_zero {K r : ℕ} (W : Fin r → Vec d) (γ : Vec d) (ε : ℝ)
    (U : Fin K → (Vec d →ₗ[ℝ] Vec d)) : routedReader W γ ε U 0 = 0 := by
  funext p
  rw [routedReader_eq, map_zero]
  simp

/-- **C1 (routed-robe rank lower bound, headline).** If the `K`-route weighted reader with an
`r`-row frozen reader is injective on a subspace `S`, then `dim S ≤ K · r`. This holds for every
`γ` (zero gains allowed), every `ε`, and arbitrary linear routed pre-norm maps (orthogonal or
not). Equivalently `K ≥ ⌈dim S / r⌉` routes are necessary. -/
theorem routed_rank_lower_bound {K r : ℕ} (W : Fin r → Vec d) (γ : Vec d) (ε : ℝ)
    (U : Fin K → (Vec d →ₗ[ℝ] Vec d)) (S : Submodule ℝ (Vec d))
    (hinj : ∀ x ∈ S, ∀ y ∈ S, routedReader W γ ε U x = routedReader W γ ε U y → x = y) :
    finrank ℝ S ≤ K * r := by
  have hG : Function.Injective ((stackL W γ U).comp S.subtype) := by
    intro a b hab
    have h0 : stackL W γ U ((a : Vec d) - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hr : routedReader W γ ε U ((a : Vec d) - b) = routedReader W γ ε U 0 := by
      rw [routedReader_zero]
      funext p
      rw [routedReader_eq, h0]
      simp
    have := hinj _ (S.sub_mem a.2 b.2) 0 S.zero_mem hr
    exact Subtype.ext (sub_eq_zero.mp this)
  have h := LinearMap.finrank_le_finrank_of_injective hG
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  exact h

/-- **C2 (weighted static ceiling, `K = 1`).** One static pre-norm linear map (robe or not) in
front of a weighted RMSNorm and an `r`-row reader is injective on `S` only if `dim S ≤ r`. -/
theorem static_weighted_robe_rank_ceiling {r : ℕ} (W : Fin r → Vec d) (γ : Vec d) (ε : ℝ)
    (U0 : Vec d →ₗ[ℝ] Vec d) (S : Submodule ℝ (Vec d))
    (hinj : ∀ x ∈ S, ∀ y ∈ S, (fun i => dot (W i) (wrms γ ε (U0 x))) =
      (fun i => dot (W i) (wrms γ ε (U0 y))) → x = y) :
    finrank ℝ S ≤ r := by
  have h := routed_rank_lower_bound (K := 1) W γ ε (fun _ => U0) S
    (fun x hx y hy hxy => hinj x hx y hy (funext fun i => congrFun hxy (0, i)))
  simpa using h

/-- **C3 (weighted generalisation of the v4 bottleneck).** If `r < d`, every static pre-norm
linear map followed by a weighted RMSNorm and an `r`-row reader collides two distinct inputs. -/
theorem static_robe_collision {r : ℕ} (hrd : r < d) (W : Fin r → Vec d) (γ : Vec d) (ε : ℝ)
    (U0 : Vec d →ₗ[ℝ] Vec d) :
    ∃ x y : Vec d, x ≠ y ∧
      (fun i => dot (W i) (wrms γ ε (U0 x))) = (fun i => dot (W i) (wrms γ ε (U0 y))) := by
  by_contra hcon
  have h := static_weighted_robe_rank_ceiling W γ ε U0 ⊤
    (fun x _ y _ hxy => Classical.byContradiction fun hne => hcon ⟨x, y, hne, hxy⟩)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-- Standard basis row `e_{i0}`. -/
def basisRow (i0 : Fin d) : Vec d := fun j => if j = i0 then 1 else 0

lemma dot_basisRow (i0 : Fin d) (y : Vec d) : dot (basisRow i0) y = y i0 := by
  simp [dot, basisRow]

/-- Swap route: the permutation robe exchanging coordinates `i0` and `k`. -/
def swapRoute (i0 k : Fin d) : Vec d →ₗ[ℝ] Vec d := LinearMap.funLeft ℝ ℝ (Equiv.swap i0 k)

lemma swapRoute_isometric (i0 k : Fin d) : Isometric (swapRoute i0 k) := by
  intro x
  unfold normSq dot
  simp only [swapRoute, LinearMap.funLeft_apply]
  exact Equiv.sum_comp (Equiv.swap i0 k) (fun i => x i * x i)

lemma routed_swap_value {K : ℕ} (i0 : Fin d) (τ : Fin K → Fin d) (γ : Vec d) (ε : ℝ)
    (x : Vec d) (k : Fin K) :
    routedReader (fun _ : Fin 1 => basisRow i0) γ ε (fun k => swapRoute i0 (τ k)) x (k, 0) =
      γ i0 * x (τ k) / rms ε x := by
  have hr : rms ε (swapRoute i0 (τ k) x) = rms ε x := by
    unfold rms
    rw [swapRoute_isometric i0 (τ k) x]
  show dot (basisRow i0) (wrms γ ε (swapRoute i0 (τ k) x)) = _
  rw [dot_basisRow]
  simp only [wrms]
  rw [hr]
  simp only [swapRoute, LinearMap.funLeft_apply, Equiv.swap_apply_left]

/-- **C4 (attainment).** Rank-one reader `e_{i0}`, `γ_{i0} ≠ 0`, `ε > 0`: swap routes covering
every coordinate make the routed weighted reader injective on all of `ℝᵈ`. -/
theorem routed_rank_attained {K : ℕ} (i0 : Fin d) (τ : Fin K → Fin d)
    (hτ : Function.Surjective τ) (γ : Vec d) (hγ0 : γ i0 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    Function.Injective
      (routedReader (fun _ : Fin 1 => basisRow i0) γ ε (fun k => swapRoute i0 (τ k))) := by
  intro x y h
  have hn : nrm ε x = nrm ε y := by
    funext j
    obtain ⟨k, rfl⟩ := hτ j
    have hk := congrFun h (k, 0)
    rw [routed_swap_value, routed_swap_value, mul_div_assoc, mul_div_assoc] at hk
    exact mul_left_cancel₀ hγ0 hk
  exact nrm_injective_of_pos i0.pos ε hε hn

/-- **C5 (`Upper == Lower`: the exact route count for rank-one weighted readers).** With the
rank-one reader `e_{i0}` behind a weighted RMSNorm (`γ_{i0} ≠ 0`, `ε > 0`), some family of `K`
routed pre-norm linear maps makes the reader injective on `ℝᵈ` **iff** `d ≤ K`. -/
theorem rank1_routes_exact (i0 : Fin d) (γ : Vec d) (hγ0 : γ i0 ≠ 0) (ε : ℝ) (hε : 0 < ε)
    (K : ℕ) :
    (∃ U : Fin K → (Vec d →ₗ[ℝ] Vec d),
        Function.Injective (routedReader (fun _ : Fin 1 => basisRow i0) γ ε U)) ↔ d ≤ K := by
  constructor
  · rintro ⟨U, hU⟩
    have h := routed_rank_lower_bound (fun _ : Fin 1 => basisRow i0) γ ε U ⊤
      (fun x _ y _ hxy => hU hxy)
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, mul_one] at h
    exact h
  · intro hdK
    have hd : 0 < d := i0.pos
    let τ : Fin K → Fin d := fun k => ⟨k.val % d, Nat.mod_lt _ hd⟩
    have hτ : Function.Surjective τ := by
      intro j
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hdK⟩, Fin.ext ?_⟩
      exact Nat.mod_eq_of_lt j.isLt
    exact ⟨_, routed_rank_attained i0 τ hτ γ hγ0 ε hε⟩

/-- **C6 (countermodel: at `ε = 0` no routing is ever injective).** Scale invariance of the
`ε = 0` weighted norm makes `x` and `2x` collide under every routed reader, for every `d > 0`. -/
theorem zero_eps_routed_never_injective (hd : 0 < d) {K r : ℕ} (W : Fin r → Vec d) (γ : Vec d)
    (U : Fin K → (Vec d →ₗ[ℝ] Vec d)) :
    ¬ Function.Injective (routedReader W γ 0 U) := by
  intro hinj
  have h2 : routedReader W γ 0 U ((2 : ℝ) • fun _ => 1) = routedReader W γ 0 U (fun _ => 1) := by
    funext p
    show dot (W p.2) (wrms γ 0 (U p.1 ((2 : ℝ) • fun _ => 1))) =
      dot (W p.2) (wrms γ 0 (U p.1 (fun _ => 1)))
    rw [map_smul, wrms_zero_smul_pos γ two_pos]
  have := congrFun (hinj h2) ⟨0, hd⟩
  simp only [Pi.smul_apply, smul_eq_mul] at this
  norm_num at this

end

end V6M01

#print axioms V6M01.intertwines_of_isometric_conj
#print axioms V6M01.intertwiner_forces_isometry
#print axioms V6M01.wrms_intertwiner_iff_pos
#print axioms V6M01.intertwiner_unique
#print axioms V6M01.exists_intertwiner_iff_conj_isometric
#print axioms V6M01.wrms_intertwiner_iff_zero
#print axioms V6M01.injectivity_hypothesis_necessary
#print axioms V6M01.eps_pos_necessary_for_isometry
#print axioms V6M01.conj_swap_witness
#print axioms V6M01.isometric_robe_gap
#print axioms V6M01.aliased_iff
#print axioms V6M01.escape_gap_sq_le
#print axioms V6M01.unequal_norm_escape
#print axioms V6M01.escape_sup_attained
#print axioms V6M01.escape_possible_iff
#print axioms V6M01.nrm_injective_of_pos
#print axioms V6M01.every_distinct_aliased_pair_escapes_pos
#print axioms V6M01.zero_eps_collinear_unescapable
#print axioms V6M01.orth_axis_invisible
#print axioms V6M01.raw_contrast_axis_fails_normalized_axis_separates
#print axioms V6M01.routed_rank_lower_bound
#print axioms V6M01.static_weighted_robe_rank_ceiling
#print axioms V6M01.static_robe_collision
#print axioms V6M01.routed_rank_attained
#print axioms V6M01.rank1_routes_exact
#print axioms V6M01.zero_eps_routed_never_injective
