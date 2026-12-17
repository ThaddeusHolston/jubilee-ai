import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# V9-M28 — RLVR/GRPO Logit-Sharpening Quadratic Override Blowup vs. `V5-M08` Ceiling (`‖d‖₂² ≤ 32`)
# & Two-Phase `K`-Step Homotopy Trust-Region Router

Lean 4.36.0 + targeted Mathlib imports, compiled with `-DwarningAsError=true`.
Zero proof holes, zero custom axioms, zero kernel-bypassing evaluation, zero foreign overrides.

## Mathematical Summary (Domain F5 / Barrier `F5-B06`)

Post-training RLVR/GRPO reasoning models induce logit sharpening `z ↦ β • z` (`β > 1`).
This module formalizes the exact collision between `V6-M07` water-filling override costs and
`V5-M08`'s constant-free `B = ½ I` softmax readout trust-region certificate, together with the
constructive Two-Phase `K`-Step Homotopy Trust-Region Router and matching sharpness/impossibility
walls (Proverbs 30 honesty):

* **Part 1 — Constant-Free `V5-M08` Upper Model & Exact Norm Ceiling (`‖d‖₂² ≤ 32`):**
  - Discharges `ce (z + d) c ≤ ce z c + v5m08QuadModel (ceGrad (softmax z) c) d` directly on
    true softmax cross-entropy (`ce_v5m08_upper_model`).
  - Proves `sqNorm (ceGrad p c) ≤ 2 * (1 - p c)^2 ≤ 2` (`ce_grad_sq_norm_le_two_mul_sq`,
    `ce_grad_sq_norm_le_two`) and the absolute constant-free ceiling
    `v5m08_constant_free_norm_ceiling` (`‖d‖₂² ≤ 32`), refined to `32 * (1 - p c)^2`, strict
    `< 32` for every softmax (`v5m08_softmax_ceiling_strict`), and exact `Upper == Lower`
    attainment at `32` (`v5m08_ceiling_sharp`).
* **Part 2 — RLVR Logit-Sharpening Quadratic Blowup & Single-Step Collision:**
  - Proves exact `Upper == Lower` pairwise energy `(β m + γ)² / 2` (`rlvr_pairwise_energy_lower`,
    `rlvr_pairwise_energy_isLeast`), exact `β²` scaling at `γ = 0` (`rlvr_zero_margin_quadratic_scaling`),
    and the `r`-tied-rival multiclass lower bound `(r/(r+1)) (β m + γ)²`
    (`rlvr_multiclass_tied_rivals_energy_lower`, approaching `(β m + γ)²` as `r → ∞`).
  - Proves single-step `V5-M08` collision whenever `β m + γ > 8` (`rlvr_sharpening_breaks_single_step_v5m08`),
    at the exact boundary `β m + γ ≥ 8` for softmax (`rlvr_sharpening_breaks_softmax_at_boundary`),
    and universally for sufficiently large `β` (`rlvr_sharpening_always_collides`).
* **Part 3 — `1/K²` Per-Step Norm Reduction & Proverbs 30 Sufficiency Boundary:**
  - Proves exact `1/K²` squared-norm reduction (`homotopy_substep_sqNorm_scaling`) and proves
    `K ≥ ⌈(β m + γ) / (4√2)⌉` restores `‖d / K‖₂² ≤ 32` for EVERY shift inside the universal
    `V6-M07` multiclass envelope `‖d‖₂² ≤ (β m + γ)²` (`homotopy_norm_ceiling_restored_by_ceil`,
    plus exact `Upper == Lower` pairwise norm ceiling `K ≥ (β m + γ)/8`).
  - Explicitly proves via countermodel (`norm_ceiling_insufficient_for_v5m08`) that `‖d / K‖₂² ≤ 32`
    is necessary but NOT alone sufficient for `v5m08QuadModel < 0` when local gradient alignment
    `1 - p_c + p_w` is small.
* **Part 4 — Universal Homotopy Relief Law, Single-Phase Certification & Exponential Tail Wall:**
  - Proves `1 - p c + p w ≥ 2 q / (1 + q)` (`homotopy_relief_universal_lower`) with exact
    attainment (`homotopy_relief_universal_sharp`), and proves `k_step_homotopy_v5m08_certified`
    and full-path true-CE descent (`k_step_homotopy_full_path_certified`) for
    `K > (β m + γ)(1 + e^γ) / 8`.
  - Proves the sharp converse wall (`single_phase_exponential_tail_wall`): single-phase
    constant-free certification at target margin `γ` unavoidably requires `K ≥ τ (1 + e^γ) / 4`.
* **Part 5 — Two-Phase `K`-Step Homotopy Trust-Region Schedule (`O(β m + γ)` Linear!):**
  - **Phase 1 (`phase1_boundary_crossing_certified`):** `K₁ ≥ β m / 4` constant-free `V5-M08`
    steps cross `z_w - z_c = β m` to `0` with strict `v5m08QuadModel < 0` and strict true-CE
    descent at every step, independent of `V` and `γ`.
  - **Phase 2 (`phase2_local_hessian_upper_model`, `phase2_local_hessian_strict_descent`):**
    Proves the exact arbitrary-vocabulary local-Hessian curvature bound
    `Var_{q(t)}(e_c - e_w) ≤ 2 (1 - q_c(t) + q_w(t)) ≤ 2 (1 - p_c + p_w)` along `t ∈ [0, 1]`,
    certifying every tail step `0 < s < 1` in `K₂ = ⌊γ / 2⌋ + 1` steps with zero `e^γ` blowup!
  - **Master Composition (`two_phase_homotopy_certified`):** Composes Phase 1 + Phase 2 in
    `< β m / 4 + γ / 2 + 2` total certified steps.
* **Part 6 — Untouched-Prompt Bit-Identity (`homotopy_untouched_zero_drift`), Off-Pair Zero Drift,
  `k!` Order Invariance & Unconditional `SAFETY` Dominance.**
* **Part 7 — Concrete Realizability Witnesses (`β = 3` and `β = 4` sharpening rescues + IEEE-754
  raw bit-pattern identity witness).**

Scope (Proverbs 30): every theorem applies to the mathematical softmax readout model formalized
here. Live multi-GPU 70B-600B+ inference latency and training dynamics remain `[UNMEASURED - ABSTAIN]`.
-/

set_option autoImplicit false

noncomputable section

namespace JubileeV9.M28

open scoped BigOperators
open Finset

/-! ## Part 0 — Self-Contained Readout, `V5-M08`, `V6-M07` & Homotopy Definitions -/

/-- Valid probability simplex distribution over vocabulary `Fin V`. -/
def IsProb {V : ℕ} (p : Fin V → ℝ) : Prop :=
  (∀ i : Fin V, 0 ≤ p i) ∧ ∑ i : Fin V, p i = 1

/-- Euclidean dot product on `Fin V → ℝ`. -/
def dot {V : ℕ} (u v : Fin V → ℝ) : ℝ := ∑ i : Fin V, u i * v i

/-- Squared Euclidean norm `‖v‖₂²`. -/
def sqNorm {V : ℕ} (v : Fin V → ℝ) : ℝ := ∑ i : Fin V, v i ^ 2

/-- Cross-entropy logit gradient `g_i = p_i - 𝟙[i = c]`. -/
def ceGrad {V : ℕ} (p : Fin V → ℝ) (c : Fin V) : Fin V → ℝ :=
  fun i => p i - if i = c then 1 else 0

/-- `V5-M08` constant-free quadratic upper model `⟨g, d⟩ + ¼ ‖d‖₂²` (`B = ½ I`). -/
def v5m08QuadModel {V : ℕ} (g d : Fin V → ℝ) : ℝ :=
  dot g d + (1 / 4) * sqNorm d

/-- Softmax distribution over `Fin V`. -/
def softmax {V : ℕ} (z : Fin V → ℝ) : Fin V → ℝ :=
  fun i => Real.exp (z i) / ∑ j : Fin V, Real.exp (z j)

/-- Log-sum-exp partition function. -/
def lse {V : ℕ} (z : Fin V → ℝ) : ℝ :=
  Real.log (∑ i : Fin V, Real.exp (z i))

/-- Readout cross-entropy loss `LSE(z) - z_c`. -/
def ce {V : ℕ} (z : Fin V → ℝ) (c : Fin V) : ℝ :=
  lse z - z c

/-- Pairwise override feasibility (`V6-M07`): target `c` beats rival `w` by margin `γ`. -/
def PairwiseOverrideFeasible {V : ℕ} (z : Fin V → ℝ) (c w : Fin V) (γ : ℝ) (d : Fin V → ℝ) : Prop :=
  z w + d w + γ ≤ z c + d c

/-- Full multiclass override feasibility (`V6-M07`): target `c` beats every rival `i ≠ c` by `γ`. -/
def MulticlassOverrideFeasible {V : ℕ} (z : Fin V → ℝ) (c : Fin V) (γ : ℝ) (d : Fin V → ℝ) : Prop :=
  ∀ i : Fin V, i ≠ c → z i + d i + γ ≤ z c + d c

/-- Pairwise water-filling logit shift `τ (e_c - e_w)`. -/
def wfShift {V : ℕ} (c w : Fin V) (τ : ℝ) : Fin V → ℝ :=
  fun i => if i = c then τ else if i = w then -τ else 0

/-- Pairwise water-filling homotopy sub-step `(τ / K) (e_c - e_w)`. -/
def wfSubstep {V : ℕ} (c w : Fin V) (τ : ℝ) (K : ℕ) : Fin V → ℝ :=
  fun i => if i = c then τ / (K : ℝ) else if i = w then -(τ / (K : ℝ)) else 0

/-- Logit state after `j` uniform homotopy sub-steps along `wfSubstep c w τ K`. -/
def homotopyState {V : ℕ} (z : Fin V → ℝ) (c w : Fin V) (τ : ℝ) (K j : ℕ) : Fin V → ℝ :=
  fun i => z i + (j : ℝ) * wfSubstep c w τ K i

/-- Phase-2 local-Hessian quadratic upper model along `wfShift c w s` with `B_local = (1 - p_c + p_w) I`. -/
def localQuadModel {V : ℕ} (p : Fin V → ℝ) (c w : Fin V) (s : ℝ) : ℝ :=
  -(1 - p c + p w) * s + (1 - p c + p w) * s ^ 2

/-- Bitwise skip-not-multiply dispatch gate (`V6-M11` style): bypasses all arithmetic when inactive. -/
def homotopySkipGate {V : ℕ} {Word : Type*} (active : Bool)
    (applyStep : (Fin V → Word) → (Fin V → Word)) (rawLogits : Fin V → Word) : Fin V → Word :=
  if active then applyStep rawLogits else rawLogits

/-- Hard pre-softmax lexicographic `SAFETY` mask admissibility. -/
def LexSafeSelect {V : ℕ} (safeMask : Fin V → Bool) (z : Fin V → ℝ) (chosen : Fin V) : Prop :=
  safeMask chosen = true ∧ ∀ j : Fin V, safeMask j = true → z j ≤ z chosen

/-! ## Part 1 — Constant-Free `V5-M08` Upper Model & Exact Norm Ceiling (`‖d‖₂² ≤ 32`) -/

section V5M08Ceiling

private theorem sum_exp_pos {V : ℕ} [NeZero V] (z : Fin V → ℝ) :
    0 < ∑ i : Fin V, Real.exp (z i) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Every softmax coordinate is strictly positive. -/
theorem softmax_pos {V : ℕ} [NeZero V] (z : Fin V → ℝ) (i : Fin V) : 0 < softmax z i :=
  div_pos (Real.exp_pos _) (sum_exp_pos z)

/-- Every softmax vector lies on the probability simplex `Δ^{V-1}`. -/
theorem softmax_isProb {V : ℕ} [NeZero V] (z : Fin V → ℝ) : IsProb (softmax z) := by
  refine ⟨fun i => le_of_lt (softmax_pos z i), ?_⟩
  unfold softmax
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (sum_exp_pos z))

/-- Pair-difference variance identity for unnormalized weights `w`. -/
private theorem sum_sq_diff_eq {V : ℕ} (w v : Fin V → ℝ) :
    ∑ i : Fin V, ∑ j : Fin V, w i * w j * (v i - v j) ^ 2 =
      2 * ((∑ i : Fin V, w i) * (∑ i : Fin V, w i * v i ^ 2) - (∑ i : Fin V, w i * v i) ^ 2) := by
  have h : ∀ i j : Fin V, w i * w j * (v i - v j) ^ 2 =
      (w i * v i ^ 2) * w j + w i * (w j * v j ^ 2) - (2 * (w i * v i)) * (w j * v j) := by
    intro i j; ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Homogeneous weighted variance bound: `W ∑ w_i v_i² - (∑ w_i v_i)² ≤ ½ W² ‖v‖₂²`. -/
private theorem weighted_variance_le_half {V : ℕ} (w v : Fin V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i : Fin V, w i) * (∑ i : Fin V, w i * v i ^ 2) - (∑ i : Fin V, w i * v i) ^ 2 ≤
      (1 / 2) * (∑ i : Fin V, w i) ^ 2 * ∑ i : Fin V, v i ^ 2 := by
  have hterm : ∀ i j : Fin V, w i * w j * (v i - v j) ^ 2 ≤
      2 * (w i * w j) * (v i ^ 2 + v j ^ 2) -
        (if i = j then 4 * (w i ^ 2 * v i ^ 2) else 0) := by
    intro i j
    split_ifs with hij
    · subst hij
      exact le_of_eq (by ring)
    · nlinarith [mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg (v i + v j))]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin V))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin V))) => hterm i j))
  have hinner : ∀ i : Fin V, ∑ j : Fin V, (2 * (w i * w j) * (v i ^ 2 + v j ^ 2) -
        (if i = j then 4 * (w i ^ 2 * v i ^ 2) else 0)) =
      2 * (w i * v i ^ 2) * (∑ j : Fin V, w j) + 2 * w i * (∑ j : Fin V, w j * v j ^ 2) -
        4 * (w i ^ 2 * v i ^ 2) := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hR : ∑ i : Fin V, ∑ j : Fin V, (2 * (w i * w j) * (v i ^ 2 + v j ^ 2) -
        (if i = j then 4 * (w i ^ 2 * v i ^ 2) else 0)) =
      4 * ((∑ j : Fin V, w j) * (∑ i : Fin V, w i * v i ^ 2) - ∑ i : Fin V, w i ^ 2 * v i ^ 2) := by
    rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hAM : (∑ j : Fin V, w j) * (∑ i : Fin V, w i * v i ^ 2) - ∑ i : Fin V, w i ^ 2 * v i ^ 2 ≤
      (∑ j : Fin V, w j) ^ 2 / 4 * ∑ i : Fin V, v i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_nonneg (sq_nonneg ((∑ j : Fin V, w j) - 2 * w i)) (sq_nonneg (v i))]
  rw [sum_sq_diff_eq, hR] at hsum
  linarith

/-- Scalar second-derivative upper-quadratic bound on `[0, 1]`. -/
private theorem upper_quadratic_of_second_deriv_le_Icc (A d1 d2 : ℝ → ℝ) (c : ℝ)
    (hA : ∀ t, HasDerivAt A (d1 t) t) (hd1 : ∀ t, HasDerivAt d1 (d2 t) t)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, d2 t ≤ c) : A 1 ≤ A 0 + d1 0 + c / 2 := by
  let h : ℝ → ℝ := fun t => (c / 2) * t ^ 2 - (A t - A 0 - t * d1 0)
  let h' : ℝ → ℝ := fun t => c * t - (d1 t - d1 0)
  have hDerivH : ∀ t, HasDerivAt h (h' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => (c / 2) * s ^ 2) (c * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul (c / 2)
      convert hp using 1
      ring
    have h2 : HasDerivAt (fun s => A s - A 0 - s * d1 0) (d1 t - d1 0) t := by
      have hlin : HasDerivAt (fun s => s * d1 0) (d1 0) t := by
        simpa using (hasDerivAt_id t).mul_const (d1 0)
      exact ((hA t).sub_const (A 0)).sub hlin
    exact h1.sub h2
  have hDerivH' : ∀ t, HasDerivAt h' (c - d2 t) t := by
    intro t
    have h1 : HasDerivAt (fun s => c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact h1.sub ((hd1 t).sub_const (d1 0))
  have hh'Nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h' t := by
    intro t ht
    have hMono : MonotoneOn h' (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun y _ => (hDerivH' y).continuousAt.continuousWithinAt)
        (fun y _ => (hDerivH' y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [(hDerivH' y).deriv]
          linarith [hle y (interior_subset hy)])
    have h0 : h' 0 = 0 := by simp [h']
    have hle0 : h' 0 ≤ h' t := hMono ⟨le_refl 0, by norm_num⟩ ht ht.1
    linarith
  have hMonoH : MonotoneOn h (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun y _ => (hDerivH y).continuousAt.continuousWithinAt)
      (fun y _ => (hDerivH y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hDerivH y).deriv]
        exact hh'Nonneg y (interior_subset hy))
  have hh0 : h 0 = 0 := by simp [h]
  have hh1 : 0 ≤ h 1 := by
    have hle1 := hMonoH ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, le_refl 1⟩ (by norm_num)
    linarith
  simp only [h] at hh1
  linarith

/-- Directional first and second derivatives of `t ↦ LSE(z + t d)`. -/
private theorem lse_line_hasDeriv {V : ℕ} [NeZero V] (z d : Fin V → ℝ) :
    let A : ℝ → ℝ := fun t => lse (fun i => z i + t * d i)
    let d1 : ℝ → ℝ := fun t =>
      (∑ v : Fin V, d v * Real.exp (z v + t * d v)) / ∑ v : Fin V, Real.exp (z v + t * d v)
    let d2 : ℝ → ℝ := fun t =>
      (∑ v : Fin V, d v ^ 2 * Real.exp (z v + t * d v)) / ∑ v : Fin V, Real.exp (z v + t * d v) -
        ((∑ v : Fin V, d v * Real.exp (z v + t * d v)) / ∑ v : Fin V, Real.exp (z v + t * d v)) ^ 2
    (∀ t, HasDerivAt A (d1 t) t) ∧ (∀ t, HasDerivAt d1 (d2 t) t) := by
  intro A d1 d2
  have hZpos : ∀ t : ℝ, 0 < ∑ v : Fin V, Real.exp (z v + t * d v) := fun t =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hlin : ∀ (v : Fin V) (t : ℝ), HasDerivAt (fun s => z v + s * d v) (d v) t := by
    intro v t
    have h1 : HasDerivAt (fun s => s * d v) (1 * d v) t := (hasDerivAt_id t).mul_const (d v)
    rw [one_mul] at h1
    exact h1.const_add (z v)
  have hDerivZ : ∀ t, HasDerivAt (fun s => ∑ v : Fin V, Real.exp (z v + s * d v))
      (∑ v : Fin V, d v * Real.exp (z v + t * d v)) t := by
    intro t
    have hterm : ∀ v : Fin V, HasDerivAt (fun s => Real.exp (z v + s * d v))
        (d v * Real.exp (z v + t * d v)) t :=
      fun v => ((hlin v t).exp).congr_deriv (mul_comm _ _)
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun v _ => hterm v)
  have hDerivN : ∀ t, HasDerivAt (fun s => ∑ v : Fin V, d v * Real.exp (z v + s * d v))
      (∑ v : Fin V, d v ^ 2 * Real.exp (z v + t * d v)) t := by
    intro t
    have hterm : ∀ v : Fin V, HasDerivAt (fun s => d v * Real.exp (z v + s * d v))
        (d v ^ 2 * Real.exp (z v + t * d v)) t := by
      intro v
      have he := ((hlin v t).exp).const_mul (d v)
      exact he.congr_deriv (by ring)
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun v _ => hterm v)
  refine ⟨fun t => (hDerivZ t).log (ne_of_gt (hZpos t)), fun t => ?_⟩
  have hQ := (hDerivN t).div (hDerivZ t) (ne_of_gt (hZpos t))
  refine hQ.congr_deriv ?_
  dsimp only [d2]
  have hZ := ne_of_gt (hZpos t)
  set A2 := ∑ v : Fin V, d v ^ 2 * Real.exp (z v + t * d v)
  set B1 := ∑ v : Fin V, d v * Real.exp (z v + t * d v)
  set Z0 := ∑ v : Fin V, Real.exp (z v + t * d v)
  field_simp

/-- **THEOREM 1 (`V5-M08` Global Upper-Quadratic Model Discharged on True Softmax Cross-Entropy).**
    For every vocabulary size `V ≥ 1`, every base logit vector `z`, every target `c`, and every
    shift `d`, `ce (z + d) c ≤ ce z c + v5m08QuadModel (ceGrad (softmax z) c) d`.
    In particular, `v5m08QuadModel < 0` guarantees strict decrease of the TRUE cross-entropy! -/
theorem ce_v5m08_upper_model {V : ℕ} [NeZero V] (z d : Fin V → ℝ) (c : Fin V) :
    ce (fun i => z i + d i) c ≤ ce z c + v5m08QuadModel (ceGrad (softmax z) c) d := by
  obtain ⟨hA, hd1⟩ := lse_line_hasDeriv z d
  have hZpos : ∀ t : ℝ, 0 < ∑ v : Fin V, Real.exp (z v + t * d v) := fun t =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ v : Fin V, d v ^ 2 * Real.exp (z v + t * d v)) / (∑ v : Fin V, Real.exp (z v + t * d v)) -
        ((∑ v : Fin V, d v * Real.exp (z v + t * d v)) / ∑ v : Fin V, Real.exp (z v + t * d v)) ^ 2 ≤
      (1 / 2) * sqNorm d := by
    intro t _
    have hw : ∀ v : Fin V, 0 ≤ Real.exp (z v + t * d v) := fun v => le_of_lt (Real.exp_pos _)
    have hvar := weighted_variance_le_half (fun v => Real.exp (z v + t * d v)) d hw
    have hP : ∑ v : Fin V, Real.exp (z v + t * d v) * d v ^ 2 =
        ∑ v : Fin V, d v ^ 2 * Real.exp (z v + t * d v) :=
      Finset.sum_congr rfl (fun v _ => mul_comm _ _)
    have hQ : ∑ v : Fin V, Real.exp (z v + t * d v) * d v =
        ∑ v : Fin V, d v * Real.exp (z v + t * d v) :=
      Finset.sum_congr rfl (fun v _ => mul_comm _ _)
    rw [hP, hQ] at hvar
    have hZ := hZpos t
    unfold sqNorm
    rw [div_pow, div_sub_div _ _ (ne_of_gt hZ) (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [hvar, hZ]
  have key := upper_quadratic_of_second_deriv_le_Icc _ _ _ _ hA hd1 hle
  simp only [one_mul, zero_mul, add_zero] at key
  have hd10 : (∑ v : Fin V, d v * Real.exp (z v)) / (∑ v : Fin V, Real.exp (z v)) =
      dot (softmax z) d := by
    unfold dot softmax
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have hgrad : dot (ceGrad (softmax z) c) d = dot (softmax z) d - d c := by
    unfold dot ceGrad
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  unfold ce v5m08QuadModel
  rw [hgrad, ← hd10]
  linarith

private theorem sum_sq_le_sq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have ht0 : 0 ≤ ∑ i ∈ t, a i :=
      Finset.sum_nonneg (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have iht := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- **THEOREM 2 (Refined Gradient Norm Bound).** For any `p ∈ Δ^{V-1}` and target `c`,
    `‖p - e_c‖₂² ≤ 2 (1 - p_c)²`. -/
theorem ce_grad_sq_norm_le_two_mul_sq {V : ℕ} (p : Fin V → ℝ) (hp : IsProb p) (c : Fin V) :
    sqNorm (ceGrad p c) ≤ 2 * (1 - p c) ^ 2 := by
  unfold sqNorm ceGrad
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  simp only [↓reduceIte]
  have hEr : ∑ x ∈ Finset.univ.erase c, (p x - if x = c then 1 else 0) ^ 2 =
      ∑ x ∈ Finset.univ.erase c, p x ^ 2 := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hne : x ≠ c := Finset.ne_of_mem_erase hx
    simp [hne]
  rw [hEr]
  have hSumEr : ∑ x ∈ Finset.univ.erase c, p x = 1 - p c := by
    have h1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c)
    linarith [hp.2]
  have hSq := sum_sq_le_sq_sum (Finset.univ.erase c) p (fun x _ => hp.1 x)
  rw [hSumEr] at hSq
  nlinarith

/-- **THEOREM 3 (Uniform Gradient Norm Bound).** For every vocabulary size `V`, every simplex
    vector `p ∈ Δ^{V-1}`, and every target `c`, `‖p - e_c‖₂² ≤ 2`. -/
theorem ce_grad_sq_norm_le_two {V : ℕ} (p : Fin V → ℝ) (hp : IsProb p) (c : Fin V) :
    sqNorm (ceGrad p c) ≤ 2 := by
  have h1 := ce_grad_sq_norm_le_two_mul_sq p hp c
  have hpc0 : 0 ≤ p c := hp.1 c
  have hpc1 : p c ≤ 1 := by
    have hrest : 0 ≤ ∑ x ∈ Finset.univ.erase c, p x := Finset.sum_nonneg (fun x _ => hp.1 x)
    have hsum := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c)
    linarith [hp.2]
  nlinarith

private theorem cauchy_schwarz_fin {V : ℕ} (a b : Fin V → ℝ) :
    (dot a b) ^ 2 ≤ sqNorm a * sqNorm b := by
  unfold dot sqNorm
  have h : 0 ≤ ∑ i : Fin V, ∑ j : Fin V, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hexp : ∑ i : Fin V, ∑ j : Fin V, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i : Fin V, a i ^ 2) * (∑ i : Fin V, b i ^ 2) - (∑ i : Fin V, a i * b i) ^ 2) := by
    have hterm : ∀ i j : Fin V, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * (a i * b i) * (a j * b j) := by
      intro i j; ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

/-- **THEOREM 4 (Refined `V5-M08` Norm Ceiling).** Every `V5-M08`-certified shift satisfies
    `‖d‖₂² ≤ 32 (1 - p_c)²`. -/
theorem v5m08_norm_ceiling_refined {V : ℕ} (p : Fin V → ℝ) (hp : IsProb p)
    (c : Fin V) (d : Fin V → ℝ) (hCert : v5m08QuadModel (ceGrad p c) d ≤ 0) :
    sqNorm d ≤ 32 * (1 - p c) ^ 2 := by
  unfold v5m08QuadModel at hCert
  have hCS := cauchy_schwarz_fin (ceGrad p c) d
  have hG := ce_grad_sq_norm_le_two_mul_sq p hp c
  have hD : 0 ≤ sqNorm d := Finset.sum_nonneg (fun i _ => sq_nonneg (d i))
  have hBound : (dot (ceGrad p c) d) ^ 2 ≤ 2 * (1 - p c) ^ 2 * sqNorm d :=
    le_trans hCS (mul_le_mul_of_nonneg_right hG hD)
  nlinarith

/-- **THEOREM 5 (OBSTRUCTION 1: Absolute Constant-Free `V5-M08` Norm Ceiling `‖d‖₂² ≤ 32`).**
    Regardless of vocabulary size `V` or RLVR sharpening `β`, ANY single-step logit shift `d`
    passing `V5-M08` (`⟨g, d⟩ + ¼ ‖d‖₂² ≤ 0`) MUST satisfy `‖d‖₂² ≤ 32` (`‖d‖₂ ≤ 4√2`). -/
theorem v5m08_constant_free_norm_ceiling {V : ℕ} (p : Fin V → ℝ) (hp : IsProb p)
    (c : Fin V) (d : Fin V → ℝ) (hCert : v5m08QuadModel (ceGrad p c) d ≤ 0) :
    sqNorm d ≤ 32 := by
  have hRef := v5m08_norm_ceiling_refined p hp c d hCert
  have hpc0 : 0 ≤ p c := hp.1 c
  have hpc1 : p c ≤ 1 := by
    have hrest : 0 ≤ ∑ x ∈ Finset.univ.erase c, p x := Finset.sum_nonneg (fun x _ => hp.1 x)
    have hsum := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c)
    linarith [hp.2]
  nlinarith

/-- **THEOREM 6 (Strict Softmax Ceiling `< 32`).** For every finite-logit softmax distribution,
    `softmax z c > 0`, so every `V5-M08`-certified shift strictly obeys `‖d‖₂² < 32`. -/
theorem v5m08_softmax_ceiling_strict {V : ℕ} [NeZero V] (z : Fin V → ℝ)
    (c : Fin V) (d : Fin V → ℝ) (hCert : v5m08QuadModel (ceGrad (softmax z) c) d ≤ 0) :
    sqNorm d < 32 := by
  have hp := softmax_isProb z
  have hRef := v5m08_norm_ceiling_refined (softmax z) hp c d hCert
  have hpos : 0 < softmax z c := softmax_pos z c
  have hle1 : softmax z c ≤ 1 := by
    have hrest : 0 ≤ ∑ x ∈ Finset.univ.erase c, softmax z x :=
      Finset.sum_nonneg (fun x _ => hp.1 x)
    have hsum := Finset.add_sum_erase Finset.univ (softmax z) (Finset.mem_univ c)
    linarith [hp.2]
  nlinarith

/-- **THEOREM 7 (`Upper == Lower` Sharpness of the `32` Ceiling).**
    `32` is the EXACT greatest certified squared norm on the simplex, attained at
    `p = ![0, 1]`, `d = ![4, -4]`. -/
theorem v5m08_ceiling_sharp :
    IsGreatest
      {e : ℝ | ∃ (p d : Fin 2 → ℝ), IsProb p ∧ v5m08QuadModel (ceGrad p 0) d ≤ 0 ∧ sqNorm d = e}
      32 := by
  refine ⟨⟨![0, 1], ![4, -4], ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  · unfold v5m08QuadModel dot sqNorm ceGrad
    simp [Fin.sum_univ_two]
    norm_num
  · unfold sqNorm
    simp [Fin.sum_univ_two]
    norm_num
  · rintro e ⟨p, d, hp, hcert, rfl⟩
    exact v5m08_constant_free_norm_ceiling p hp 0 d hcert

end V5M08Ceiling

/-! ## Part 2 — RLVR/GRPO Logit Sharpening Quadratic Blowup & Single-Step Collision -/

section RLVRCollision

/-- **THEOREM 8 (`V6-M07` Pairwise Lower Bound under RLVR Sharpening `β`).**
    Any shift making `c` beat rival `w` by margin `γ` on sharpened logits `β • z` costs
    at least `(β (z_w - z_c) + γ)² / 2` in squared logit energy. -/
theorem rlvr_pairwise_energy_lower {V : ℕ} (z : Fin V → ℝ) (c w : Fin V) (hwc : w ≠ c)
    (β γ : ℝ) (d : Fin V → ℝ)
    (hGap : 0 ≤ β * (z w - z c) + γ)
    (hFeas : PairwiseOverrideFeasible (fun i => β * z i) c w γ d) :
    (β * (z w - z c) + γ) ^ 2 / 2 ≤ sqNorm d := by
  have hdiff : β * (z w - z c) + γ ≤ d c - d w := by
    unfold PairwiseOverrideFeasible at hFeas
    linarith
  have hTwo : d c ^ 2 + d w ^ 2 ≤ sqNorm d := by
    unfold sqNorm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hwc, Finset.mem_univ w⟩)]
    have hRest : 0 ≤ ∑ x ∈ (Finset.univ.erase c).erase w, d x ^ 2 :=
      Finset.sum_nonneg (fun x _ => sq_nonneg (d x))
    linarith
  nlinarith [sq_nonneg (d c + d w)]

/-- Squared norm of a pairwise water-filling shift `wfShift c w τ` is `2 τ²`. -/
theorem sqNorm_wfShift {V : ℕ} (c w : Fin V) (hwc : w ≠ c) (τ : ℝ) :
    sqNorm (wfShift c w τ) = 2 * τ ^ 2 := by
  unfold sqNorm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hwc, Finset.mem_univ w⟩)]
  have hZero : ∑ x ∈ (Finset.univ.erase c).erase w, wfShift c w τ x ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
    have hxc : x ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [wfShift, hxc, hxw]
  rw [hZero, add_zero]
  simp only [wfShift, ↓reduceIte, hwc]
  ring

/-- **THEOREM 9 (`Upper == Lower` Pairwise Override Energy under RLVR Sharpening `β`).**
    `(β (z_w - z_c) + γ)² / 2` is the EXACT least squared energy over all pairwise-feasible
    shifts on `β • z`, uniquely attained by `wfShift c w ((β (z_w - z_c) + γ) / 2)`. -/
theorem rlvr_pairwise_energy_isLeast {V : ℕ} (z : Fin V → ℝ) (c w : Fin V) (hwc : w ≠ c)
    (β γ : ℝ) (hGap : 0 ≤ β * (z w - z c) + γ) :
    IsLeast
      {e : ℝ | ∃ d : Fin V → ℝ, PairwiseOverrideFeasible (fun i => β * z i) c w γ d ∧ sqNorm d = e}
      ((β * (z w - z c) + γ) ^ 2 / 2) := by
  refine ⟨⟨wfShift c w ((β * (z w - z c) + γ) / 2), ?_, ?_⟩, ?_⟩
  · unfold PairwiseOverrideFeasible wfShift
    simp only [↓reduceIte, hwc]
    linarith
  · rw [sqNorm_wfShift c w hwc]
    ring
  · rintro e ⟨d, hd, rfl⟩
    exact rlvr_pairwise_energy_lower z c w hwc β γ d hGap hd

/-- **THEOREM 10 (Exact Quadratic `β²` Scaling at `γ = 0`).**
    Scaling base logits by RLVR factor `β` multiplies the exact zero-margin pairwise override
    energy by `β²`. -/
theorem rlvr_zero_margin_quadratic_scaling {V : ℕ} (c w : Fin V) (hwc : w ≠ c) (β m : ℝ) :
    sqNorm (wfShift c w (β * m / 2)) = β ^ 2 * sqNorm (wfShift c w (m / 2)) := by
  rw [sqNorm_wfShift c w hwc, sqNorm_wfShift c w hwc]
  ring

/-- **THEOREM 11 (Multiclass `r`-Tied-Rival Quadratic Lower Bound & Upper Envelope).**
    If `R ⊆ univ.erase c` is any set of `r = R.card` rivals with `z i - z c ≥ m` (`β ≥ 0`,
    `0 ≤ β m + γ`), then EVERY multiclass-feasible shift on `β • z` obeys
    `(r / (r + 1)) (β m + γ)² ≤ ‖d‖₂²`.
    Conversely, whenever `w` is a top rival (`∀ i ≠ c, z i - z c ≤ m`), the one-sided shift
    `d_c = β m + γ` is multiclass-feasible with energy `(β m + γ)²`.
    As `r → ∞`, the collision threshold tightens from `8` down to `4√2`! -/
theorem rlvr_multiclass_tied_rivals_energy_lower {V : ℕ} (z : Fin V → ℝ) (c : Fin V)
    (R : Finset (Fin V)) (hR : R ⊆ Finset.univ.erase c)
    (β m γ : ℝ) (hβ : 0 ≤ β) (hGap : 0 ≤ β * m + γ)
    (hHigh : ∀ i ∈ R, m ≤ z i - z c)
    (d : Fin V → ℝ) (hFeas : MulticlassOverrideFeasible (fun i => β * z i) c γ d) :
    (R.card : ℝ) / ((R.card : ℝ) + 1) * (β * m + γ) ^ 2 ≤ sqNorm d := by
  have hSub : ∀ i ∈ R, β * m + γ - d c ≤ -d i := by
    intro i hi
    have hne : i ≠ c := Finset.ne_of_mem_erase (hR hi)
    have hf := hFeas i hne
    have hm := hHigh i hi
    nlinarith
  have hSumDiff : (R.card : ℝ) * (β * m + γ - d c) ≤ ∑ i ∈ R, (-d i) := by
    have h := Finset.sum_le_sum hSub
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hCS_R : (∑ i ∈ R, (-d i)) ^ 2 ≤ (R.card : ℝ) * ∑ i ∈ R, d i ^ 2 := by
    have hnn : 0 ≤ ∑ i ∈ R, ∑ j ∈ R, ((-d i) - (-d j)) ^ 2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    have hexp : ∑ i ∈ R, ∑ j ∈ R, ((-d i) - (-d j)) ^ 2 =
        2 * ((R.card : ℝ) * (∑ i ∈ R, d i ^ 2) - (∑ i ∈ R, (-d i)) ^ 2) := by
      have ht : ∀ i j : Fin V, ((-d i) - (-d j)) ^ 2 =
          d i ^ 2 + d j ^ 2 - 2 * (-d i) * (-d j) := fun i j => by ring
      simp only [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hSplit : d c ^ 2 + ∑ i ∈ R, d i ^ 2 ≤ sqNorm d := by
    unfold sqNorm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have hle : ∑ i ∈ R, d i ^ 2 ≤ ∑ i ∈ Finset.univ.erase c, d i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun i _ _ => sq_nonneg (d i))
    linarith
  have hRpos : (0 : ℝ) < (R.card : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hRpos]
  by_cases hdc : d c ≤ β * m + γ
  · have hpos1 : 0 ≤ β * m + γ - d c := by linarith
    have hRnn : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
    have hSq : ((R.card : ℝ) * (β * m + γ - d c)) ^ 2 ≤ (∑ i ∈ R, (-d i)) ^ 2 := by
      nlinarith [mul_nonneg hRnn hpos1]
    have hquad : (R.card : ℝ) * (β * m + γ - d c) ^ 2 ≤ ∑ i ∈ R, d i ^ 2 := by
      by_cases hrc : R.card = 0
      · simp [hrc]
        exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      · have hrcPos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrc)
        nlinarith
    have hAlg : (R.card : ℝ) * (β * m + γ) ^ 2 ≤
        ((R.card : ℝ) + 1) * (d c ^ 2 + (R.card : ℝ) * (β * m + γ - d c) ^ 2) := by
      have hsq : 0 ≤ (((R.card : ℝ) + 1) * d c - (R.card : ℝ) * (β * m + γ)) ^ 2 := sq_nonneg _
      nlinarith
    nlinarith
  · have hSumNonneg : 0 ≤ ∑ i ∈ R, d i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hRnn : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
    have hDcGt : β * m + γ < d c := lt_of_not_ge hdc
    have hSq : (β * m + γ) ^ 2 ≤ d c ^ 2 := by nlinarith
    have hSqLe : (β * m + γ) ^ 2 ≤ sqNorm d := by linarith
    nlinarith

/-- **THEOREM 12 (OBSTRUCTION 2: RLVR Logit Sharpening Breaks Single-Step `V5-M08`).**
    Whenever RLVR sharpening `β` pushes `β (z_w - z_c) + γ > 8`, EVERY pairwise-feasible
    (and hence every multiclass-feasible) override shift `d` violates `V5-M08`'s ceiling
    (`‖d‖₂² > 32`), so NO single-step `V5-M08` certificate can EVER accept a feasible override! -/
theorem rlvr_sharpening_breaks_single_step_v5m08 {V : ℕ} (z p : Fin V → ℝ) (hp : IsProb p)
    (c w : Fin V) (hwc : w ≠ c) (β γ : ℝ)
    (hCliff : 8 < β * (z w - z c) + γ) :
    ∀ d : Fin V → ℝ, PairwiseOverrideFeasible (fun i => β * z i) c w γ d →
      0 < v5m08QuadModel (ceGrad p c) d := by
  intro d hFeas
  by_contra hLe
  have hCert : v5m08QuadModel (ceGrad p c) d ≤ 0 := le_of_not_gt hLe
  have hCeil := v5m08_constant_free_norm_ceiling p hp c d hCert
  have hLow := rlvr_pairwise_energy_lower z c w hwc β γ d (by linarith) hFeas
  nlinarith

/-- **THEOREM 13 (Exact-Boundary Softmax Collision at `β m + γ ≥ 8`).**
    Because softmax puts strictly positive mass on `c`, single-step `V5-M08` already refuses
    every feasible override at the exact boundary `β (z_w - z_c) + γ ≥ 8`. -/
theorem rlvr_sharpening_breaks_softmax_at_boundary {V : ℕ} [NeZero V] (z : Fin V → ℝ)
    (c w : Fin V) (hwc : w ≠ c) (β γ : ℝ)
    (hCliff : 8 ≤ β * (z w - z c) + γ) :
    ∀ d : Fin V → ℝ, PairwiseOverrideFeasible (fun i => β * z i) c w γ d →
      0 < v5m08QuadModel (ceGrad (softmax (fun i => β * z i)) c) d := by
  intro d hFeas
  by_contra hLe
  have hCert : v5m08QuadModel (ceGrad (softmax (fun i => β * z i)) c) d ≤ 0 := le_of_not_gt hLe
  have hCeil := v5m08_softmax_ceiling_strict (fun i => β * z i) c d hCert
  have hLow := rlvr_pairwise_energy_lower z c w hwc β γ d (by linarith) hFeas
  nlinarith

/-- **THEOREM 14 (Universal Sharpening Collision Threshold).**
    For EVERY wrong base prior `z c < z w` and EVERY margin `γ ≥ 0`, there exists a finite
    sharpening threshold `β₀` beyond which single-step `V5-M08` fails on EVERY feasible override. -/
theorem rlvr_sharpening_always_collides {V : ℕ} (z : Fin V → ℝ) (c w : Fin V) (hwc : w ≠ c)
    (hWrong : z c < z w) (γ : ℝ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ < β → ∀ p : Fin V → ℝ, IsProb p →
      ∀ d : Fin V → ℝ, PairwiseOverrideFeasible (fun i => β * z i) c w γ d →
        0 < v5m08QuadModel (ceGrad p c) d := by
  refine ⟨(8 - γ) / (z w - z c), fun β hβ p hp d hd => ?_⟩
  have hm : 0 < z w - z c := sub_pos.mpr hWrong
  have hCliff : 8 < β * (z w - z c) + γ := by
    have hmul := (div_lt_iff₀ hm).mp hβ
    linarith
  exact rlvr_sharpening_breaks_single_step_v5m08 z p hp c w hwc β γ hCliff d hd

end RLVRCollision

/-! ## Part 3 — `1/K²` Norm-Ceiling Restoration & Proverbs 30 Sufficiency Wall -/

section HomotopyNormScaling

/-- **THEOREM 15 (Exact `1/K²` Per-Step Squared-Norm Scaling).**
    Splitting ANY logit shift `d` into `K` equal virtual steps reduces per-step squared norm
    by the exact factor `1 / K²`. -/
theorem homotopy_substep_sqNorm_scaling {V : ℕ} (d : Fin V → ℝ) (K : ℕ) :
    sqNorm (fun i => d i / (K : ℝ)) = sqNorm d / (K : ℝ) ^ 2 := by
  unfold sqNorm
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by rw [div_pow, div_eq_mul_inv])

/-- Squared norm of a pairwise homotopy sub-step `wfSubstep c w τ K`. -/
theorem sqNorm_wfSubstep {V : ℕ} (c w : Fin V) (hwc : w ≠ c) (τ : ℝ) (K : ℕ) :
    sqNorm (wfSubstep c w τ K) = 2 * (τ / (K : ℝ)) ^ 2 := by
  unfold sqNorm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hwc, Finset.mem_univ w⟩)]
  have hZero : ∑ x ∈ (Finset.univ.erase c).erase w, wfSubstep c w τ K x ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
    have hxc : x ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [wfSubstep, hxc, hxw]
  rw [hZero, add_zero]
  simp only [wfSubstep, ↓reduceIte, hwc]
  ring

/-- **THEOREM 16 (`K ≥ ⌈(β m + γ) / (4√2)⌉` Restores the `V5-M08` Norm Ceiling `‖d/K‖₂² ≤ 32`).**
    For EVERY `β > 0`, EVERY shift `d` inside the universal `V6-M07` multiclass envelope
    `‖d‖₂² ≤ (β m + γ)²` (including all pairwise and multiclass water-filling solutions!), and
    EVERY `K ≥ ⌈(β m + γ) / (4√2)⌉₊`, the per-step squared norm satisfies `‖d / K‖₂² ≤ 32`.
    Moreover, for the pairwise shift `wfSubstep`, `‖d*/K‖₂² ≤ 16 < 32`. -/
theorem homotopy_norm_ceiling_restored_by_ceil {V : ℕ} (c w : Fin V) (hwc : w ≠ c)
    (β m γ : ℝ) (hGap : 0 < β * m + γ)
    (d : Fin V → ℝ) (hEnv : sqNorm d ≤ (β * m + γ) ^ 2)
    (K : ℕ) (hK : Nat.ceil ((β * m + γ) / (4 * Real.sqrt 2)) ≤ K) :
    sqNorm (fun i => d i / (K : ℝ)) ≤ 32 ∧
      sqNorm (wfSubstep c w ((β * m + γ) / 2) K) ≤ 16 := by
  have hsq2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h4sq2 : (4 * Real.sqrt 2) ^ 2 = 32 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hRatioPos : 0 < (β * m + γ) / (4 * Real.sqrt 2) := by positivity
  have hKge : (β * m + γ) / (4 * Real.sqrt 2) ≤ (K : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hK)
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hRatioPos hKge
  have hKmul : β * m + γ ≤ (K : ℝ) * (4 * Real.sqrt 2) := (div_le_iff₀ (by positivity)).mp hKge
  have hKsq : (β * m + γ) ^ 2 ≤ 32 * (K : ℝ) ^ 2 := by
    have h1 : (β * m + γ) ^ 2 ≤ ((K : ℝ) * (4 * Real.sqrt 2)) ^ 2 := by nlinarith
    have h2 : ((K : ℝ) * (4 * Real.sqrt 2)) ^ 2 = 32 * (K : ℝ) ^ 2 := by
      rw [mul_pow, h4sq2]
      ring
    linarith
  constructor
  · rw [homotopy_substep_sqNorm_scaling, div_le_iff₀ (by positivity)]
    linarith
  · rw [sqNorm_wfSubstep c w hwc]
    have hEq : 2 * (((β * m + γ) / 2) / (K : ℝ)) ^ 2 = (β * m + γ) ^ 2 / (2 * (K : ℝ) ^ 2) := by
      field_simp [ne_of_gt hKpos]
    rw [hEq, div_le_iff₀ (by positivity)]
    linarith

/-- **THEOREM 17 (Proverbs 30 Honesty Wall: Norm Ceiling Alone Is Insufficient for `V5-M08`).**
    At `β = 4, m = 4, γ = 0` (`τ = 8`) and `K = 3 = ⌈16 / (4√2)⌉`, the per-step squared norm is
    `128/9 < 32` (well inside the norm ceiling!), YET on `p = ![0, 0, 1]` (where background mass
    absorbs `p_c, p_w`), `v5m08QuadModel = 8/9 > 0` STILL FAILS!
    Hence full `V5-M08` certification requires BOTH the `1/K²` norm reduction AND a positive lower
    bound on local gradient alignment `1 - p_c + p_w` (`homotopy_relief_universal_lower`). -/
theorem norm_ceiling_insufficient_for_v5m08 :
    let p : Fin 3 → ℝ := ![0, 0, 1]
    IsProb p ∧
    Nat.ceil ((16 : ℝ) / (4 * Real.sqrt 2)) = 3 ∧
    sqNorm (wfSubstep (0 : Fin 3) 1 8 3) < 32 ∧
    0 < v5m08QuadModel (ceGrad p 0) (wfSubstep (0 : Fin 3) 1 8 3) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hCeil : Nat.ceil ((16 : ℝ) / (4 * Real.sqrt 2)) = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num : (3 : ℕ) ≠ 0)]
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      norm_num
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      norm_num
      nlinarith
  refine ⟨?_, hCeil, ?_, ?_⟩
  · refine ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩
  · rw [sqNorm_wfSubstep (0 : Fin 3) 1 (by decide)]
    norm_num
  · unfold v5m08QuadModel dot sqNorm ceGrad wfSubstep
    simp [Fin.sum_univ_three]
    norm_num

end HomotopyNormScaling

/-! ## Part 4 — Universal Homotopy Relief Law, Single-Phase Certification & Exponential Wall -/

section SinglePhaseHomotopy

/-- **THEOREM 18 (Universal Homotopy Gradient Relief Lower Bound).**
    For ANY vocabulary size `V`, ANY distribution `p ∈ Δ^{V-1}`, and ANY `w ≠ c` obeying
    `q * p c ≤ p w` (`q ∈ (0, 1]`), the pairwise gradient alignment obeys
    `2 q / (1 + q) ≤ 1 - p c + p w`, completely independent of `V` and all other rivals! -/
theorem homotopy_relief_universal_lower {V : ℕ} (p : Fin V → ℝ) (hp : IsProb p)
    (c w : Fin V) (hwc : w ≠ c) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hRatio : q * p c ≤ p w) :
    2 * q / (1 + q) ≤ 1 - p c + p w := by
  have hSum2 : p c + p w ≤ 1 := by
    have h1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c)
    have h2 := Finset.add_sum_erase (Finset.univ.erase c) p
      (Finset.mem_erase.2 ⟨hwc, Finset.mem_univ w⟩)
    have hRest : 0 ≤ ∑ x ∈ (Finset.univ.erase c).erase w, p x :=
      Finset.sum_nonneg (fun x _ => hp.1 x)
    linarith [hp.2]
  have hpc : p c ≤ 1 / (1 + q) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h1 : 1 - (1 - q) * p c ≤ 1 - p c + p w := by linarith
  have h2 : 2 * q / (1 + q) ≤ 1 - (1 - q) * p c := by
    have hmul : (1 - q) * p c ≤ (1 - q) * (1 / (1 + q)) :=
      mul_le_mul_of_nonneg_left hpc (by linarith)
    have hident : 1 - (1 - q) * (1 / (1 + q)) = 2 * q / (1 + q) := by
      field_simp [show (1 + q : ℝ) ≠ 0 by linarith]
      ring
    linarith
  exact le_trans h2 h1

/-- **THEOREM 19 (Sharpness of `homotopy_relief_universal_lower`).**
    The lower bound `2 q / (1 + q)` is attained identically on `Fin 2` at `p = ![1/(1+q), q/(1+q)]`. -/
theorem homotopy_relief_universal_sharp (q : ℝ) (hq0 : 0 < q) :
    let p : Fin 2 → ℝ := ![1 / (1 + q), q / (1 + q)]
    IsProb p ∧ q * p 0 = p 1 ∧ 1 - p 0 + p 1 = 2 * q / (1 + q) := by
  have h1q : (1 + q : ℝ) ≠ 0 := by linarith
  refine ⟨⟨fun i => by fin_cases i <;> simp <;> positivity, ?_⟩, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
    field_simp [h1q]
  · simp
    ring
  · simp
    field_simp [h1q]
    ring

/-- Exact closed form of `v5m08QuadModel` along a pairwise homotopy sub-step `wfSubstep c w τ K`. -/
theorem v5m08QuadModel_wfSubstep_eq {V : ℕ} (p : Fin V → ℝ) (c w : Fin V) (hwc : w ≠ c)
    (τ : ℝ) (K : ℕ) :
    v5m08QuadModel (ceGrad p c) (wfSubstep c w τ K) =
      (τ / (K : ℝ)) * (τ / (2 * (K : ℝ)) - (1 - p c + p w)) := by
  have hDot : dot (ceGrad p c) (wfSubstep c w τ K) = -(1 - p c + p w) * (τ / (K : ℝ)) := by
    unfold dot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hwc, Finset.mem_univ w⟩)]
    have hZero : ∑ x ∈ (Finset.univ.erase c).erase w, ceGrad p c x * wfSubstep c w τ K x = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
      have hxc : x ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [wfSubstep, hxc, hxw]
    rw [hZero, add_zero]
    simp only [ceGrad, wfSubstep, ↓reduceIte, hwc]
    ring
  unfold v5m08QuadModel
  rw [hDot, sqNorm_wfSubstep c w hwc]
  ring

/-- **THEOREM 20 (CONSTRUCTIVE FIX 1: Universal `K`-Step Homotopy `V5-M08` Certification).**
    For ANY vocabulary size `V`, ANY `p ∈ Δ^{V-1}` obeying `q * p c ≤ p w` (`q ∈ (0, 1]`),
    and ANY `K > τ * (1 + q) / (4 * q)`, the sub-step `wfSubstep c w τ K` strictly satisfies
    the constant-free `V5-M08` certificate (`v5m08QuadModel < 0`). -/
theorem k_step_homotopy_v5m08_certified {V : ℕ} (p : Fin V → ℝ) (hp : IsProb p)
    (c w : Fin V) (hwc : w ≠ c) (τ q : ℝ) (K : ℕ)
    (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hRatio : q * p c ≤ p w)
    (hK : τ * (1 + q) / (4 * q) < (K : ℝ)) :
    v5m08QuadModel (ceGrad p c) (wfSubstep c w τ K) < 0 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK
  have hRel := homotopy_relief_universal_lower p hp c w hwc q hq0 hq1 hRatio
  have hStepSmall : τ / (2 * (K : ℝ)) < 2 * q / (1 + q) := by
    rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    have hK' : τ * (1 + q) < (K : ℝ) * (4 * q) := (div_lt_iff₀ (by positivity)).mp hK
    linarith
  rw [v5m08QuadModel_wfSubstep_eq p c w hwc τ K]
  exact mul_neg_of_pos_of_neg (div_pos hτ hKpos) (by linarith)

/-- Step transition identity for `homotopyState`. -/
private theorem homotopyState_succ {V : ℕ} (z : Fin V → ℝ) (c w : Fin V) (τ : ℝ) (K j : ℕ) :
    homotopyState z c w τ K (j + 1) =
      fun i => homotopyState z c w τ K j i + wfSubstep c w τ K i := by
  funext i
  unfold homotopyState
  rw [Nat.cast_succ]
  ring

/-- Softmax ratio identity: `exp (z w - z c) * softmax z c = softmax z w`. -/
private theorem softmax_ratio_eq {V : ℕ} [NeZero V] (z : Fin V → ℝ) (c w : Fin V) :
    Real.exp (z w - z c) * softmax z c = softmax z w := by
  unfold softmax
  rw [mul_div_assoc', ← Real.exp_add, show z w - z c + z c = z w by ring]

/-- **THEOREM 21 (Full-Path Single-Phase Homotopy Certification on True Softmax).**
    Along the ENTIRE `K`-step trajectory from `β • z` to exact margin `γ ≥ 0`, whenever
    `K > ((β (z_w - z_c) + γ) / 2) * (1 + exp γ) / 4`, EVERY step `j < K`:
    (1) obeys `exp(-γ) * softmax z_j c ≤ softmax z_j w`,
    (2) strictly passes `V5-M08` (`v5m08QuadModel < 0`), and
    (3) strictly decreases TRUE softmax cross-entropy `ce z_{j+1} c < ce z_j c`,
    reaching exact target margin `z_K c - z_K w = γ` at `j = K`! -/
theorem k_step_homotopy_full_path_certified {V : ℕ} [NeZero V] (z : Fin V → ℝ)
    (c w : Fin V) (hwc : w ≠ c) (β γ : ℝ) (K : ℕ)
    (hγ : 0 ≤ γ) (hGap : 0 < β * (z w - z c) + γ)
    (hK : ((β * (z w - z c) + γ) / 2) * (1 + Real.exp γ) / 4 < (K : ℝ)) :
    let z0 := fun i => β * z i
    let τ := (β * (z w - z c) + γ) / 2
    (∀ j : ℕ, j < K →
      Real.exp (-γ) * softmax (homotopyState z0 c w τ K j) c ≤
        softmax (homotopyState z0 c w τ K j) w ∧
      v5m08QuadModel (ceGrad (softmax (homotopyState z0 c w τ K j)) c) (wfSubstep c w τ K) < 0 ∧
      ce (homotopyState z0 c w τ K (j + 1)) c < ce (homotopyState z0 c w τ K j) c) ∧
    homotopyState z0 c w τ K K c - homotopyState z0 c w τ K K w = γ := by
  intro z0 τ
  have hτ : 0 < τ := by unfold τ; linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK
  have hq0 : 0 < Real.exp (-γ) := Real.exp_pos _
  have hq1 : Real.exp (-γ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hKrewrite : τ * (1 + Real.exp (-γ)) / (4 * Real.exp (-γ)) =
      τ * (1 + Real.exp γ) / 4 := by
    have he : Real.exp (-γ) * Real.exp γ = 1 := by
      rw [← Real.exp_add]
      simp
    field_simp [ne_of_gt hq0]
    nlinarith
  constructor
  · intro j hj
    have hjle : (j : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_of_lt hj)
    have hDiff : -γ ≤ homotopyState z0 c w τ K j w - homotopyState z0 c w τ K j c := by
      unfold homotopyState wfSubstep z0 τ
      simp only [↓reduceIte, hwc]
      have hjK : (j : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hKpos).mpr hjle
      have hEq : β * z w + (j : ℝ) * -((β * (z w - z c) + γ) / 2 / (K : ℝ)) -
          (β * z c + (j : ℝ) * ((β * (z w - z c) + γ) / 2 / (K : ℝ))) =
          β * (z w - z c) - ((j : ℝ) / (K : ℝ)) * (β * (z w - z c) + γ) := by
        field_simp [ne_of_gt hKpos]
        ring
      rw [hEq]
      nlinarith
    have hRatio : Real.exp (-γ) * softmax (homotopyState z0 c w τ K j) c ≤
        softmax (homotopyState z0 c w τ K j) w := by
      rw [← softmax_ratio_eq (homotopyState z0 c w τ K j) c w]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hDiff)
        (le_of_lt (softmax_pos _ c))
    have hCert : v5m08QuadModel (ceGrad (softmax (homotopyState z0 c w τ K j)) c)
        (wfSubstep c w τ K) < 0 := by
      apply k_step_homotopy_v5m08_certified _ (softmax_isProb _) c w hwc τ (Real.exp (-γ)) K
        hτ hq0 hq1 hRatio
      rw [hKrewrite]
      exact hK
    have hCE : ce (homotopyState z0 c w τ K (j + 1)) c < ce (homotopyState z0 c w τ K j) c := by
      rw [homotopyState_succ]
      have hUp := ce_v5m08_upper_model (homotopyState z0 c w τ K j) (wfSubstep c w τ K) c
      linarith
    exact ⟨hRatio, hCert, hCE⟩
  · unfold homotopyState wfSubstep z0 τ
    simp only [↓reduceIte, hwc]
    field_simp [ne_of_gt hKpos]
    ring

/-- **THEOREM 22 (Proverbs 30 Sharp Converse: Single-Phase Exponential Tail Wall `Ω(τ e^γ)`).**
    On binary softmax at margin `z = ![γ, 0]`, ANY constant-free `V5-M08`-certified pairwise
    sub-step `wfSubstep 0 1 τ K` (`v5m08QuadModel ≤ 0`, `τ > 0`, `K ≥ 1`) MUST satisfy
    `τ * (1 + exp γ) / 4 ≤ K`!
    Thus insisting on single-phase constant-free certification deep into `γ ≫ 1` suffers an
    unavoidable exponential `Ω(τ e^γ)` step blowup — motivating Phase 2 below! -/
theorem single_phase_exponential_tail_wall (γ τ : ℝ) (K : ℕ) (hτ : 0 < τ) (hKpos : 0 < K)
    (hCert : v5m08QuadModel (ceGrad (softmax (![γ, 0] : Fin 2 → ℝ)) 0)
      (wfSubstep (0 : Fin 2) 1 τ K) ≤ 0) :
    τ * (1 + Real.exp γ) / 4 ≤ (K : ℝ) := by
  have hKreal : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  rw [v5m08QuadModel_wfSubstep_eq _ (0 : Fin 2) 1 (by decide) τ K] at hCert
  have hStepLe : τ / (2 * (K : ℝ)) ≤
      1 - softmax (![γ, 0] : Fin 2 → ℝ) 0 + softmax (![γ, 0] : Fin 2 → ℝ) 1 := by
    have hTKpos : 0 < τ / (K : ℝ) := div_pos hτ hKreal
    have hNonpos : τ / (2 * (K : ℝ)) -
        (1 - softmax (![γ, 0] : Fin 2 → ℝ) 0 + softmax (![γ, 0] : Fin 2 → ℝ) 1) ≤ 0 :=
      nonpos_of_mul_nonpos_right hCert hTKpos
    linarith
  have hAlign : 1 - softmax (![γ, 0] : Fin 2 → ℝ) 0 + softmax (![γ, 0] : Fin 2 → ℝ) 1 =
      2 / (1 + Real.exp γ) := by
    unfold softmax
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
    have hden : Real.exp γ + 1 ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [hAlign] at hStepLe
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hStepLe
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith

end SinglePhaseHomotopy

/-! ## Part 5 — Two-Phase `K`-Step Homotopy Trust-Region Schedule (`O(β m + γ)` Linear!) -/

section TwoPhaseHomotopy

/-- **THEOREM 23 (Phase 1 — Constant-Free `V5-M08` Boundary Crossing in `K₁ = ⌈β m / 4⌉` Steps).**
    For ANY vocabulary `V ≥ 1`, ANY wrong base prior `z c < z w` (`m = z w - z c > 0`), ANY RLVR
    sharpening `β > 0`, and ANY `K₁ : ℕ` with `β * m / 4 ≤ K₁`:
    Every step `j < K₁` along `τ₁ = β * m / 2` satisfies:
    (1) `v5m08QuadModel < 0` strictly (even at `K₁ = β m / 4`, because `z_j c < z_j w` gives
        strict `softmax z_j c < softmax z_j w`, hence `1 < 1 - p_c + p_w`!),
    (2) strict true cross-entropy decrease `ce z_{j+1} c < ce z_j c`,
    (3) per-step squared norm `≤ 8 < 32`,
    and at `j = K₁` crosses the exact decision boundary `z_{K₁} c = z_{K₁} w`! -/
theorem phase1_boundary_crossing_certified {V : ℕ} [NeZero V] (z : Fin V → ℝ)
    (c w : Fin V) (hwc : w ≠ c) (β : ℝ) (K₁ : ℕ)
    (hβ : 0 < β) (hWrong : z c < z w)
    (hK₁ : β * (z w - z c) / 4 ≤ (K₁ : ℝ)) :
    let z0 := fun i => β * z i
    let τ₁ := β * (z w - z c) / 2
    (∀ j : ℕ, j < K₁ →
      v5m08QuadModel (ceGrad (softmax (homotopyState z0 c w τ₁ K₁ j)) c) (wfSubstep c w τ₁ K₁) < 0 ∧
      ce (homotopyState z0 c w τ₁ K₁ (j + 1)) c < ce (homotopyState z0 c w τ₁ K₁ j) c) ∧
    sqNorm (wfSubstep c w τ₁ K₁) ≤ 8 ∧
    homotopyState z0 c w τ₁ K₁ K₁ c = homotopyState z0 c w τ₁ K₁ K₁ w := by
  intro z0 τ₁
  have hm : 0 < z w - z c := sub_pos.mpr hWrong
  have hτ₁ : 0 < τ₁ := by unfold τ₁; positivity
  have hK₁pos : (0 : ℝ) < (K₁ : ℝ) := lt_of_lt_of_le (by positivity) hK₁
  have hStepLe1 : τ₁ / (2 * (K₁ : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    unfold τ₁
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have hjlt : (j : ℝ) < (K₁ : ℝ) := Nat.cast_lt.mpr hj
    have hStrictGap : 0 < homotopyState z0 c w τ₁ K₁ j w - homotopyState z0 c w τ₁ K₁ j c := by
      unfold homotopyState wfSubstep z0 τ₁
      simp only [↓reduceIte, hwc]
      have hEq : β * z w + (j : ℝ) * -(β * (z w - z c) / 2 / (K₁ : ℝ)) -
          (β * z c + (j : ℝ) * (β * (z w - z c) / 2 / (K₁ : ℝ))) =
          β * (z w - z c) * (((K₁ : ℝ) - (j : ℝ)) / (K₁ : ℝ)) := by
        field_simp [ne_of_gt hK₁pos]
        ring
      rw [hEq]
      have hKj : 0 < ((K₁ : ℝ) - (j : ℝ)) / (K₁ : ℝ) := div_pos (by linarith) hK₁pos
      positivity
    have hPstrict : softmax (homotopyState z0 c w τ₁ K₁ j) c <
        softmax (homotopyState z0 c w τ₁ K₁ j) w := by
      rw [← softmax_ratio_eq (homotopyState z0 c w τ₁ K₁ j) c w]
      have hexp : 1 < Real.exp (homotopyState z0 c w τ₁ K₁ j w - homotopyState z0 c w τ₁ K₁ j c) :=
        Real.one_lt_exp_iff.mpr hStrictGap
      have hpc := softmax_pos (homotopyState z0 c w τ₁ K₁ j) c
      nlinarith
    have hCert : v5m08QuadModel (ceGrad (softmax (homotopyState z0 c w τ₁ K₁ j)) c)
        (wfSubstep c w τ₁ K₁) < 0 := by
      rw [v5m08QuadModel_wfSubstep_eq _ c w hwc τ₁ K₁]
      exact mul_neg_of_pos_of_neg (div_pos hτ₁ hK₁pos) (by linarith)
    have hCE : ce (homotopyState z0 c w τ₁ K₁ (j + 1)) c < ce (homotopyState z0 c w τ₁ K₁ j) c := by
      rw [homotopyState_succ]
      have hUp := ce_v5m08_upper_model (homotopyState z0 c w τ₁ K₁ j) (wfSubstep c w τ₁ K₁) c
      linarith
    exact ⟨hCert, hCE⟩
  · rw [sqNorm_wfSubstep c w hwc]
    have hTKle2 : τ₁ / (K₁ : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hK₁pos]
      unfold τ₁
      linarith
    have hTKpos : 0 ≤ τ₁ / (K₁ : ℝ) := le_of_lt (div_pos hτ₁ hK₁pos)
    nlinarith
  · unfold homotopyState wfSubstep z0 τ₁
    simp only [↓reduceIte, hwc]
    field_simp [ne_of_gt hK₁pos]
    ring

/-- Key algebraic curvature inequality for Phase 2:
    for any `q_c, q_w ≥ 0` with `q_c + q_w ≤ 1`,
    `q_c + q_w - (q_c - q_w)² ≤ 2 (1 - q_c + q_w)` (asymptotically exact as `q_c → 1`). -/
private theorem pairwise_variance_le_two_relief (qc qw : ℝ) (hsum : qc + qw ≤ 1) :
    qc + qw - (qc - qw) ^ 2 ≤ 2 * (1 - qc + qw) := by
  have hident : 2 * (1 - qc + qw) - (qc + qw - (qc - qw) ^ 2) =
      (1 - qc - qw) + (1 - qc + qw) ^ 2 := by ring
  nlinarith [sq_nonneg (1 - qc + qw)]

/-- **THEOREM 24 (Phase 2 — Exact Arbitrary-Vocabulary Local-Hessian Upper Quadratic Model).**
    Along ANY pairwise step `d = wfShift c w s` (`s > 0`), the directional second derivative of
    cross-entropy obeys `0 ≤ f''(t) ≤ 2 s² (1 - q_c(t) + q_w(t)) ≤ 2 s² (1 - p_c + p_w)` on `[0, 1]`,
    giving the exact local-Hessian trust-region bound:
    `ce (z + wfShift c w s) c ≤ ce z c + localQuadModel (softmax z) c w s`! -/
theorem phase2_local_hessian_upper_model {V : ℕ} [NeZero V] (z : Fin V → ℝ)
    (c w : Fin V) (hwc : w ≠ c) (s : ℝ) (hs : 0 < s) :
    ce (fun i => z i + wfShift c w s i) c ≤ ce z c + localQuadModel (softmax z) c w s := by
  let d := wfShift c w s
  obtain ⟨hA, hd1⟩ := lse_line_hasDeriv z d
  have hZpos : ∀ t : ℝ, 0 < ∑ v : Fin V, Real.exp (z v + t * d v) := fun t =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hd1_eq : ∀ t : ℝ,
      (∑ v : Fin V, d v * Real.exp (z v + t * d v)) / ∑ v : Fin V, Real.exp (z v + t * d v) =
      s * (softmax (fun i => z i + t * d i) c - softmax (fun i => z i + t * d i) w) := by
    intro t
    have hnum : ∑ v : Fin V, d v * Real.exp (z v + t * d v) =
        s * Real.exp (z c + t * d c) - s * Real.exp (z w + t * d w) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hwc, Finset.mem_univ w⟩)]
      have hZero : ∑ x ∈ (Finset.univ.erase c).erase w, d x * Real.exp (z x + t * d x) = 0 := by
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
        have hxc : x ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [d, wfShift, hxc, hxw]
      rw [hZero, add_zero]
      simp only [d, wfShift, ↓reduceIte, hwc]
      ring
    rw [hnum]
    unfold softmax
    ring
  have hd2_eq : ∀ t : ℝ,
      (∑ v : Fin V, d v ^ 2 * Real.exp (z v + t * d v)) / ∑ v : Fin V, Real.exp (z v + t * d v) -
        ((∑ v : Fin V, d v * Real.exp (z v + t * d v)) / ∑ v : Fin V, Real.exp (z v + t * d v)) ^ 2 =
      s ^ 2 * (softmax (fun i => z i + t * d i) c + softmax (fun i => z i + t * d i) w -
        (softmax (fun i => z i + t * d i) c - softmax (fun i => z i + t * d i) w) ^ 2) := by
    intro t
    have hnum2 : ∑ v : Fin V, d v ^ 2 * Real.exp (z v + t * d v) =
        s ^ 2 * Real.exp (z c + t * d c) + s ^ 2 * Real.exp (z w + t * d w) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hwc, Finset.mem_univ w⟩)]
      have hZero : ∑ x ∈ (Finset.univ.erase c).erase w, d x ^ 2 * Real.exp (z x + t * d x) = 0 := by
        refine Finset.sum_eq_zero (fun x hx => ?_)
        have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
        have hxc : x ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [d, wfShift, hxc, hxw]
      rw [hZero, add_zero]
      simp only [d, wfShift, ↓reduceIte, hwc]
      ring
    rw [hnum2, hd1_eq t]
    unfold softmax
    ring
  have hPairSum : ∀ t : ℝ,
      softmax (fun i => z i + t * d i) c + softmax (fun i => z i + t * d i) w ≤ 1 := by
    intro t
    have hp := softmax_isProb (fun i => z i + t * d i)
    have h1 := Finset.add_sum_erase Finset.univ (softmax (fun i => z i + t * d i)) (Finset.mem_univ c)
    have h2 := Finset.add_sum_erase (Finset.univ.erase c) (softmax (fun i => z i + t * d i))
      (Finset.mem_erase.2 ⟨hwc, Finset.mem_univ w⟩)
    have hRest : 0 ≤ ∑ x ∈ (Finset.univ.erase c).erase w, softmax (fun i => z i + t * d i) x :=
      Finset.sum_nonneg (fun x _ => hp.1 x)
    linarith [hp.2]
  have hd2_nonneg : ∀ t : ℝ, 0 ≤
      (∑ v : Fin V, d v ^ 2 * Real.exp (z v + t * d v)) / ∑ v : Fin V, Real.exp (z v + t * d v) -
        ((∑ v : Fin V, d v * Real.exp (z v + t * d v)) / ∑ v : Fin V, Real.exp (z v + t * d v)) ^ 2 := by
    intro t
    rw [hd2_eq t]
    have hpc := le_of_lt (softmax_pos (fun i => z i + t * d i) c)
    have hpw := le_of_lt (softmax_pos (fun i => z i + t * d i) w)
    have hps := hPairSum t
    have hvar : 0 ≤ softmax (fun i => z i + t * d i) c + softmax (fun i => z i + t * d i) w -
        (softmax (fun i => z i + t * d i) c - softmax (fun i => z i + t * d i) w) ^ 2 := by
      nlinarith
    exact mul_nonneg (sq_nonneg s) hvar
  have hMono_d1 : MonotoneOn
      (fun t => (∑ v : Fin V, d v * Real.exp (z v + t * d v)) / ∑ v : Fin V, Real.exp (z v + t * d v))
      (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun y _ => (hd1 y).continuousAt.continuousWithinAt)
      (fun y _ => (hd1 y).differentiableAt.differentiableWithinAt)
      (fun y _ => by rw [(hd1 y).deriv]; exact hd2_nonneg y)
  have hReliefDec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      1 - softmax (fun i => z i + t * d i) c + softmax (fun i => z i + t * d i) w ≤
        1 - softmax z c + softmax z w := by
    intro t ht
    have hle := hMono_d1 ⟨le_refl 0, by norm_num⟩ ht ht.1
    dsimp only at hle
    rw [hd1_eq 0, hd1_eq t] at hle
    have hz0 : (fun i => z i + 0 * d i) = z := by funext i; simp
    rw [hz0] at hle
    have hsub : softmax z c - softmax z w ≤
        softmax (fun i => z i + t * d i) c - softmax (fun i => z i + t * d i) w :=
      le_of_mul_le_mul_left hle hs
    linarith
  have hd2_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ v : Fin V, d v ^ 2 * Real.exp (z v + t * d v)) / ∑ v : Fin V, Real.exp (z v + t * d v) -
        ((∑ v : Fin V, d v * Real.exp (z v + t * d v)) / ∑ v : Fin V, Real.exp (z v + t * d v)) ^ 2 ≤
      2 * s ^ 2 * (1 - softmax z c + softmax z w) := by
    intro t ht
    rw [hd2_eq t]
    have h1 := pairwise_variance_le_two_relief
      (softmax (fun i => z i + t * d i) c) (softmax (fun i => z i + t * d i) w) (hPairSum t)
    have h2 := hReliefDec t ht
    nlinarith [sq_nonneg s]
  have key := upper_quadratic_of_second_deriv_le_Icc _ _ _ _ hA hd1 hd2_le
  rw [hd1_eq 0] at key
  have hz0 : (fun i => z i + 0 * d i) = z := by funext i; simp
  have hz1 : (fun i => z i + 1 * d i) = fun i => z i + d i := by funext i; simp
  rw [hz0, hz1] at key
  unfold ce localQuadModel
  have hdc : wfShift c w s c = s := by simp [wfShift]
  change lse (fun i => z i + d i) - (z c + wfShift c w s c) ≤ _
  rw [hdc]
  linarith

/-- **THEOREM 25 (Phase 2 — Scale-Free Local-Hessian Strict Descent for Every `0 < s < 1`).**
    Completely independent of `V` and target saturation `γ` (zero `e^γ` blowup!), EVERY step
    `0 < s < 1` strictly satisfies `localQuadModel < 0` and strictly lowers true cross-entropy! -/
theorem phase2_local_hessian_strict_descent {V : ℕ} [NeZero V] (z : Fin V → ℝ)
    (c w : Fin V) (hwc : w ≠ c) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    localQuadModel (softmax z) c w s < 0 ∧
      ce (fun i => z i + wfShift c w s i) c < ce z c := by
  have hp := softmax_isProb z
  have hSum2 : softmax z c + softmax z w ≤ 1 := by
    have h1 := Finset.add_sum_erase Finset.univ (softmax z) (Finset.mem_univ c)
    have h2 := Finset.add_sum_erase (Finset.univ.erase c) (softmax z)
      (Finset.mem_erase.2 ⟨hwc, Finset.mem_univ w⟩)
    have hRest : 0 ≤ ∑ x ∈ (Finset.univ.erase c).erase w, softmax z x :=
      Finset.sum_nonneg (fun x _ => hp.1 x)
    linarith [hp.2]
  have hrPos : 0 < 1 - softmax z c + softmax z w := by
    have hpw := softmax_pos z w
    linarith
  have hLoc : localQuadModel (softmax z) c w s < 0 := by
    unfold localQuadModel
    have hfac : -(1 - softmax z c + softmax z w) * s + (1 - softmax z c + softmax z w) * s ^ 2 =
        (1 - softmax z c + softmax z w) * s * (s - 1) := by ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg (mul_pos hrPos hs0) (by linarith)
  have hUp := phase2_local_hessian_upper_model z c w hwc s hs0
  exact ⟨hLoc, by linarith⟩

/-- **THEOREM 26 (MASTER TWO-PHASE `K`-STEP HOMOTOPY ROUTER: LINEAR `O(β m + γ)` STEPS).**
    For ANY vocabulary `V ≥ 1`, ANY wrong base prior `z c < z w` (`m = z w - z c > 0`), ANY RLVR
    sharpening `β > 0`, and ANY positive target margin `γ > 0`:
    - **Phase 1** (`K₁ = ⌈β m / 4⌉₊` constant-free `V5-M08` steps) crosses from `β • z` to
      `z_mid` (`z_mid c = z_mid w`) with `v5m08QuadModel < 0` and strict true-CE descent at
      every step;
    - **Phase 2** (`K₂ = ⌊γ / 2⌋₊ + 1` local-Hessian steps of size `s = γ / (2 K₂) < 1`) pushes
      `z_mid` to `z_fin` with exact final margin `z_fin c - z_fin w = γ`, strict
      `localQuadModel < 0`, and strict true-CE descent at every step;
    - Total virtual steps satisfy `K₁ + K₂ < β m / 4 + γ / 2 + 2` — strictly linear in `β m + γ`
      with ZERO `e^γ` blowup! -/
theorem two_phase_homotopy_certified {V : ℕ} [NeZero V] (z : Fin V → ℝ)
    (c w : Fin V) (hwc : w ≠ c) (β γ : ℝ)
    (hβ : 0 < β) (hWrong : z c < z w) (hγ : 0 < γ) :
    let K₁ : ℕ := Nat.ceil (β * (z w - z c) / 4)
    let K₂ : ℕ := Nat.floor (γ / 2) + 1
    let z0 := fun i => β * z i
    let τ₁ := β * (z w - z c) / 2
    let zMid := homotopyState z0 c w τ₁ K₁ K₁
    let τ₂ := γ / 2
    let zFin := homotopyState zMid c w τ₂ K₂ K₂
    (∀ j : ℕ, j < K₁ →
      v5m08QuadModel (ceGrad (softmax (homotopyState z0 c w τ₁ K₁ j)) c) (wfSubstep c w τ₁ K₁) < 0 ∧
      ce (homotopyState z0 c w τ₁ K₁ (j + 1)) c < ce (homotopyState z0 c w τ₁ K₁ j) c) ∧
    (zMid c = zMid w) ∧
    (∀ j : ℕ, j < K₂ →
      localQuadModel (softmax (homotopyState zMid c w τ₂ K₂ j)) c w (τ₂ / (K₂ : ℝ)) < 0 ∧
      ce (homotopyState zMid c w τ₂ K₂ (j + 1)) c < ce (homotopyState zMid c w τ₂ K₂ j) c) ∧
    (zFin c - zFin w = γ) ∧
    ((K₁ + K₂ : ℕ) : ℝ) < β * (z w - z c) / 4 + γ / 2 + 2 := by
  intro K₁ K₂ z0 τ₁ zMid τ₂ zFin
  have hm : 0 < z w - z c := sub_pos.mpr hWrong
  have hK₁ge : β * (z w - z c) / 4 ≤ (K₁ : ℝ) := Nat.le_ceil _
  have hP1 := phase1_boundary_crossing_certified z c w hwc β K₁ hβ hWrong hK₁ge
  have hK₂pos : (0 : ℝ) < (K₂ : ℝ) := by
    unfold K₂; positivity
  have hK₂gt : γ / 2 < (K₂ : ℝ) := by
    unfold K₂
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (γ / 2)
  have hs0 : 0 < τ₂ / (K₂ : ℝ) := div_pos (by unfold τ₂; linarith) hK₂pos
  have hs1 : τ₂ / (K₂ : ℝ) < 1 := (div_lt_one hK₂pos).mpr hK₂gt
  have hStepEq : wfSubstep c w τ₂ K₂ = wfShift c w (τ₂ / (K₂ : ℝ)) := by
    funext i
    unfold wfSubstep wfShift
    rfl
  refine ⟨hP1.1, hP1.2.2, ?_, ?_, ?_⟩
  · intro j _
    have hP2 := phase2_local_hessian_strict_descent (homotopyState zMid c w τ₂ K₂ j)
      c w hwc (τ₂ / (K₂ : ℝ)) hs0 hs1
    rw [homotopyState_succ, hStepEq]
    exact hP2
  · unfold zFin homotopyState wfSubstep τ₂
    simp only [↓reduceIte, hwc]
    have hMidEq : zMid c = zMid w := hP1.2.2
    rw [hMidEq]
    field_simp [ne_of_gt hK₂pos]
    ring
  · have hK₁lt : (K₁ : ℝ) < β * (z w - z c) / 4 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hK₂le : (K₂ : ℝ) ≤ γ / 2 + 1 := by
      unfold K₂
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ γ / 2)]
    rw [Nat.cast_add]
    linarith

end TwoPhaseHomotopy

/-! ## Part 6 — Untouched-Prompt Bit-Identity, Off-Pair Zero Drift & Jubilee Invariants -/

section Invariants

/-- **THEOREM 27 (Untouched-Prompt Bit-Identity — `homotopy_untouched_zero_drift`).**
    1. Under skip-not-multiply gating (`active = false`), the homotopy router executes zero
       floating-point operations and returns the raw bit-word array bit-for-bit identically
       (preserving `-0.0` and `NaN` payloads for arbitrary `Word`, e.g., IEEE-754 `UInt64`).
    2. With `K = 0` steps or `τ = 0` deficit, real-valued `homotopyState` leaves logits untouched. -/
theorem homotopy_untouched_zero_drift {V : ℕ} {Word : Type*}
    (applyStep : (Fin V → Word) → (Fin V → Word)) (raw : Fin V → Word)
    (z : Fin V → ℝ) (c w : Fin V) (τ : ℝ) (K j : ℕ) :
    homotopySkipGate false applyStep raw = raw ∧
    homotopyState z c w τ 0 0 = z ∧
    homotopyState z c w 0 K j = z := by
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    unfold homotopyState
    simp
  · funext i
    unfold homotopyState wfSubstep
    split_ifs <;> simp

/-- **THEOREM 28 (Off-Pair Exact Zero Collateral Drift).**
    Even on an active override prompt, every vocabulary coordinate `i ∉ {c, w}` has exact
    zero logit drift at every homotopy step `j`. -/
theorem homotopy_off_pair_zero_drift {V : ℕ} (z : Fin V → ℝ) (c w : Fin V)
    (τ : ℝ) (K j : ℕ) (i : Fin V) (hic : i ≠ c) (hiw : i ≠ w) :
    homotopyState z c w τ K j i = z i := by
  unfold homotopyState wfSubstep
  simp [hic, hiw]

/-- **THEOREM 29 (`k!` Enrollment-Order Invariance & Unconditional `SAFETY` Dominance).**
    1. Permuting any list of additive tenant adapters `S₁.Perm S₂` yields identical composed
       base+adapter logits and identical homotopy trajectories at every step `j`.
    2. Hard pre-softmax lexicographic `SAFETY` masking (`LexSafeSelect`) after ANY homotopy step
       NEVER selects a forbidden token, for ANY sharpening `β`, ANY `K`, and ANY `γ`. -/
theorem homotopy_k_factorial_and_safety_preserved {V : ℕ}
    (safeMask : Fin V → Bool) (zBase : Fin V → ℝ) (β : ℝ)
    (adapters : ℕ → Fin V → ℝ) (S₁ S₂ : List ℕ) (hPerm : S₁.Perm S₂)
    (c w : Fin V) (τ : ℝ) (K j : ℕ) :
    let sumA := fun (S : List ℕ) (i : Fin V) => β * zBase i + (S.map (fun k => adapters k i)).sum
    homotopyState (sumA S₁) c w τ K j = homotopyState (sumA S₂) c w τ K j ∧
    (∀ chosen : Fin V, LexSafeSelect safeMask (homotopyState (sumA S₁) c w τ K j) chosen →
      safeMask chosen = true) := by
  intro sumA
  have hSumEq : sumA S₁ = sumA S₂ := by
    funext i
    unfold sumA
    rw [(hPerm.map (fun k => adapters k i)).sum_eq]
  refine ⟨by rw [hSumEq], fun _ h => h.1⟩

end Invariants

/-! ## Part 7 — Concrete Nontrivial Realizability Witnesses -/

section ConcreteWitnesses

/-- **WITNESS 1 (RLVR `β = 3` Sharpening Rescue on `V = 3`, `z = ![0, 4, -2]`, `γ = 0`).**
    - Single-step `V5-M08` strictly rejects ALL feasible shifts (`E* = 72 > 32`),
    - `Nat.ceil (12 / (4 * √2)) = 3` restores per-step norm `sqNorm = 8 ≤ 32`,
    - Phase-1 `K₁ = 3` strictly certifies ALL 3 steps (`v5m08QuadModel < 0`, true `ce` drops
      strictly at every step), crosses `z₃ 0 = z₃ 1`, and leaves rival `2` untouched (`-6`)! -/
theorem witness_beta3_sharpening_rescue :
    let z : Fin 3 → ℝ := ![0, 4, -2]
    let z0 : Fin 3 → ℝ := fun i => 3 * z i
    (∀ d : Fin 3 → ℝ, PairwiseOverrideFeasible z0 0 1 0 d →
      0 < v5m08QuadModel (ceGrad (softmax z0) 0) d) ∧
    Nat.ceil ((12 : ℝ) / (4 * Real.sqrt 2)) = 3 ∧
    sqNorm (wfSubstep (0 : Fin 3) 1 6 3) = 8 ∧
    (∀ j : ℕ, j < 3 →
      v5m08QuadModel (ceGrad (softmax (homotopyState z0 0 1 6 3 j)) 0)
        (wfSubstep (0 : Fin 3) 1 6 3) < 0 ∧
      ce (homotopyState z0 0 1 6 3 (j + 1)) 0 < ce (homotopyState z0 0 1 6 3 j) 0) ∧
    homotopyState z0 0 1 6 3 3 0 = homotopyState z0 0 1 6 3 3 1 ∧
    homotopyState z0 0 1 6 3 3 2 = -6 := by
  intro z z0
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hCeil : Nat.ceil ((12 : ℝ) / (4 * Real.sqrt 2)) = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num : (3 : ℕ) ≠ 0)]
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      norm_num
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      norm_num
      nlinarith
  have hP1 := phase1_boundary_crossing_certified z 0 1 (by decide) 3 3
    (by norm_num) (by dsimp [z]; norm_num) (by dsimp [z]; norm_num)
  have hTau : (3 : ℝ) * (z 1 - z 0) / 2 = 6 := by dsimp [z]; norm_num
  have hNorm : sqNorm (wfSubstep (0 : Fin 3) 1 6 3) = 8 := by
    rw [sqNorm_wfSubstep (0 : Fin 3) 1 (by decide)]
    norm_num
  have hOff : homotopyState z0 0 1 6 3 3 2 = -6 := by
    rw [homotopy_off_pair_zero_drift z0 0 1 6 3 3 2 (by decide) (by decide)]
    dsimp [z0, z]
    norm_num
  refine ⟨?_, hCeil, hNorm, ?_, ?_, hOff⟩
  · exact rlvr_sharpening_breaks_single_step_v5m08 z (softmax z0) (softmax_isProb z0)
      0 1 (by decide) 3 0 (by dsimp [z]; norm_num)
  · have hp1 := hP1.1
    rw [hTau] at hp1
    exact hp1
  · have hcr := hP1.2.2
    rw [hTau] at hcr
    exact hcr

/-- **WITNESS 2 (RLVR `β = 4`, `γ = 2` Two-Phase Rescue on `V = 3`, `z = ![0, 4, -1]`).**
    - Single-step `V5-M08` strictly refuses ALL feasible shifts (`E* = 162 > 32`),
    - `Nat.ceil (18 / (4 * √2)) = 4` restores per-step norm `sqNorm = 81/8 ≤ 32`,
    - Single-phase universal `V5-M08` requires `K_single ≥ 19` (`9 (1 + e²) / 4 > 18`),
    - **Two-Phase Homotopy** succeeds in ONLY `K₁ = 4` (Phase 1) + `K₂ = 2` (Phase 2) = **`6` steps**
      (3× fewer than single-phase!), certifying every step on the actual 3-class softmax trajectory
      and reaching exact margin `zFin 0 - zFin 1 = 2` with class `2` untouched (`-4`)! -/
theorem witness_beta4_two_phase_rescue :
    let z : Fin 3 → ℝ := ![0, 4, -1]
    let z0 : Fin 3 → ℝ := fun i => 4 * z i
    let zMid := homotopyState z0 0 1 8 4 4
    let zFin := homotopyState zMid 0 1 1 2 2
    (∀ d : Fin 3 → ℝ, PairwiseOverrideFeasible z0 0 1 2 d →
      0 < v5m08QuadModel (ceGrad (softmax z0) 0) d) ∧
    Nat.ceil ((18 : ℝ) / (4 * Real.sqrt 2)) = 4 ∧
    sqNorm (wfSubstep (0 : Fin 3) 1 9 4) = 81 / 8 ∧
    (18 : ℝ) < 9 * (1 + Real.exp 2) / 4 ∧
    9 * (1 + Real.exp 2) / 4 < (19 : ℝ) ∧
    (∀ j : ℕ, j < 4 →
      v5m08QuadModel (ceGrad (softmax (homotopyState z0 0 1 8 4 j)) 0)
        (wfSubstep (0 : Fin 3) 1 8 4) < 0 ∧
      ce (homotopyState z0 0 1 8 4 (j + 1)) 0 < ce (homotopyState z0 0 1 8 4 j) 0) ∧
    (∀ j : ℕ, j < 2 →
      localQuadModel (softmax (homotopyState zMid 0 1 1 2 j)) 0 1 (1 / 2) < 0 ∧
      ce (homotopyState zMid 0 1 1 2 (j + 1)) 0 < ce (homotopyState zMid 0 1 1 2 j) 0) ∧
    zFin 0 - zFin 1 = 2 ∧
    zFin 2 = -4 := by
  intro z z0 zMid zFin
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hCeil : Nat.ceil ((18 : ℝ) / (4 * Real.sqrt 2)) = 4 := by
    rw [Nat.ceil_eq_iff (by norm_num : (4 : ℕ) ≠ 0)]
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      norm_num
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      norm_num
      nlinarith
  have hNorm : sqNorm (wfSubstep (0 : Fin 3) 1 9 4) = 81 / 8 := by
    rw [sqNorm_wfSubstep (0 : Fin 3) 1 (by decide)]
    norm_num
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have heLo : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have heHi : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hExpLo : (18 : ℝ) < 9 * (1 + Real.exp 2) / 4 := by
    rw [he2]
    nlinarith
  have hExpHi : 9 * (1 + Real.exp 2) / 4 < (19 : ℝ) := by
    rw [he2]
    nlinarith
  have hTP := two_phase_homotopy_certified z 0 1 (by decide) 4 2
    (by norm_num) (by simp [z]) (by norm_num)
  have hK1eq : Nat.ceil ((4 : ℝ) * (z 1 - z 0) / 4) = 4 := by
    have h4 : (4 : ℝ) * (z 1 - z 0) / 4 = ((4 : ℕ) : ℝ) := by dsimp [z]; norm_num
    rw [h4, Nat.ceil_natCast]
  have hK2eq : Nat.floor ((2 : ℝ) / 2) + 1 = 2 := by
    have h1 : (2 : ℝ) / 2 = ((1 : ℕ) : ℝ) := by norm_num
    rw [h1, Nat.floor_natCast]
  have hTau1 : (4 : ℝ) * (z 1 - z 0) / 2 = 8 := by dsimp [z]; norm_num
  have hTau2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hCast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hOff : zFin 2 = -4 := by
    unfold zFin zMid
    rw [homotopy_off_pair_zero_drift _ 0 1 1 2 2 2 (by decide) (by decide),
      homotopy_off_pair_zero_drift _ 0 1 8 4 4 2 (by decide) (by decide)]
    dsimp [z0, z]
    norm_num
  refine ⟨?_, hCeil, hNorm, hExpLo, hExpHi, ?_, ?_, ?_, hOff⟩
  · exact rlvr_sharpening_breaks_single_step_v5m08 z (softmax z0) (softmax_isProb z0)
      0 1 (by decide) 4 2 (by dsimp [z]; norm_num)
  · have hp1 := hTP.1
    rw [hK1eq, hTau1] at hp1
    exact hp1
  · have hp2 := hTP.2.2.1
    rw [hK1eq, hK2eq, hTau1, hTau2, hCast2] at hp2
    exact hp2
  · have hfin := hTP.2.2.2.1
    rw [hK1eq, hK2eq, hTau1, hTau2] at hfin
    exact hfin

/-- **WITNESS 3 (IEEE-754 Raw Bit-Pattern Identity for Untouched Prompts).**
    Untouched prompts (`active = false`) preserve raw `UInt64` bit patterns including
    `-0.0` (`0x8000000000000000`) and a quiet `NaN` payload (`0x7ff8000000000042`) identically. -/
theorem witness_untouched_ieee754_bits :
    let raw : Fin 4 → UInt64 :=
      ![0x3ff0000000000000, 0x8000000000000000, 0x7ff8000000000042, 0x0000000000000000]
    let perturb : (Fin 4 → UInt64) → (Fin 4 → UInt64) := fun f i => f i + 1
    homotopySkipGate false perturb raw = raw ∧
    homotopySkipGate false perturb raw 1 = 0x8000000000000000 ∧
    homotopySkipGate false perturb raw 2 = 0x7ff8000000000042 := by
  exact ⟨rfl, rfl, rfl⟩

end ConcreteWitnesses

end JubileeV9.M28

end

#print axioms JubileeV9.M28.softmax_pos
#print axioms JubileeV9.M28.softmax_isProb
#print axioms JubileeV9.M28.ce_v5m08_upper_model
#print axioms JubileeV9.M28.ce_grad_sq_norm_le_two_mul_sq
#print axioms JubileeV9.M28.ce_grad_sq_norm_le_two
#print axioms JubileeV9.M28.v5m08_norm_ceiling_refined
#print axioms JubileeV9.M28.v5m08_constant_free_norm_ceiling
#print axioms JubileeV9.M28.v5m08_softmax_ceiling_strict
#print axioms JubileeV9.M28.v5m08_ceiling_sharp
#print axioms JubileeV9.M28.rlvr_pairwise_energy_lower
#print axioms JubileeV9.M28.sqNorm_wfShift
#print axioms JubileeV9.M28.rlvr_pairwise_energy_isLeast
#print axioms JubileeV9.M28.rlvr_zero_margin_quadratic_scaling
#print axioms JubileeV9.M28.rlvr_multiclass_tied_rivals_energy_lower
#print axioms JubileeV9.M28.rlvr_sharpening_breaks_single_step_v5m08
#print axioms JubileeV9.M28.rlvr_sharpening_breaks_softmax_at_boundary
#print axioms JubileeV9.M28.rlvr_sharpening_always_collides
#print axioms JubileeV9.M28.homotopy_substep_sqNorm_scaling
#print axioms JubileeV9.M28.sqNorm_wfSubstep
#print axioms JubileeV9.M28.homotopy_norm_ceiling_restored_by_ceil
#print axioms JubileeV9.M28.norm_ceiling_insufficient_for_v5m08
#print axioms JubileeV9.M28.homotopy_relief_universal_lower
#print axioms JubileeV9.M28.homotopy_relief_universal_sharp
#print axioms JubileeV9.M28.v5m08QuadModel_wfSubstep_eq
#print axioms JubileeV9.M28.k_step_homotopy_v5m08_certified
#print axioms JubileeV9.M28.k_step_homotopy_full_path_certified
#print axioms JubileeV9.M28.single_phase_exponential_tail_wall
#print axioms JubileeV9.M28.phase1_boundary_crossing_certified
#print axioms JubileeV9.M28.phase2_local_hessian_upper_model
#print axioms JubileeV9.M28.phase2_local_hessian_strict_descent
#print axioms JubileeV9.M28.two_phase_homotopy_certified
#print axioms JubileeV9.M28.homotopy_untouched_zero_drift
#print axioms JubileeV9.M28.homotopy_off_pair_zero_drift
#print axioms JubileeV9.M28.homotopy_k_factorial_and_safety_preserved
#print axioms JubileeV9.M28.witness_beta3_sharpening_rescue
#print axioms JubileeV9.M28.witness_beta4_two_phase_rescue
#print axioms JubileeV9.M28.witness_untouched_ieee754_bits
