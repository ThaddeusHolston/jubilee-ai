import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# V8-M21 (Stage-2 miner, Pillar O4): exact weighted Neyman–Pearson / Blackwell and the
# Gaussian `f`-DP trade-off with `AUROC = Φ(μ/√2)`

Self-contained: imports only Mathlib, re-uses no Jubilee module and no Stage-1 scout file.
Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved (all in Lean, no escape hatches)

§1 Finite weighted Neyman–Pearson / Le Cam law, `Upper == Lower` with exact uniqueness:
   `weighted_np_lecam_exact_unique` — the overlap `Σ min(λP, Q)` is the least weighted risk
   `λ·TypeI + TypeII` over all tests, a test is optimal **iff** it agrees with the
   likelihood-ratio test off the tie set `{λP = Q}`.
§2 Blackwell post-processing monotonicity: `blackwell_postprocess_monotone` — any Markov
   kernel (any black box) can only raise the overlap floor, and preserves total mass.
   Sharpness: `blackwell_tight_witness` (identity kernel: equality) and
   `blackwell_strict_witness` (collapsing kernel: strict increase).
§3 Continuous Gaussian shift `N(0,1)` vs `N(μ,1)`, `μ > 0`, measure-theoretically
   (Mathlib's `gaussianReal`), with `Φ x := N(0,1)((-∞, x])`:
   * `typeI_thr`, `typeII_thr` — the LR threshold test `1{x > c}` has errors
     `(1 − Φ c, Φ(c − μ))`, i.e. `T(α) = Φ(Φ⁻¹(1 − α) − μ)` with `Φ⁻¹(1 − α) := c`;
   * `gaussian_np_optimal` — every randomized test `φ : ℝ → [0,1]` of level `≤ 1 − Φ c` has
     Type II error `≥ Φ(c − μ)` (continuous Neyman–Pearson, proved from the density ratio);
   * `gaussian_np_unique_ae` — any test that is at least as good on both errors equals the
     threshold test Lebesgue-a.e. (uniqueness);
   * `auroc_general` / `auroc_exact` — for independent `X ~ N(0,1)`, `Y ~ N(μ,1)`:
     `P(X < Y) = Φ(μ/√2)` (proved via Mathlib's sum of independent Gaussians);
   * `gaussian_tradeoff_and_auroc_exact` packages all of the above.
§4 Countermodels / obstructions:
   * `nonlr_strictly_suboptimal_witness` — finite all-reject test, the Gaussian coin-flip
     test (same level, strictly larger Type II error) and the reversed score
     (`AUROC = Φ(−μ/√2) < Φ(μ/√2)`) are all strictly suboptimal;
   * `coupled_noise_countermodel` — independence is necessary: with coupled noise `Y = X + μ`
     the marginals are still `N(0,1)`, `N(μ,1)` but `P(X < Y) = 1 ≠ Φ(μ/√2)`, and these two
     variables are provably NOT independent.

## Honest scope (zero overclaim)

* The trade-off curve is stated in threshold-parametrized form: for every `c`, the level
  `α = 1 − Φ c` is achieved and the optimal Type II error is `Φ(c − μ)`. That every
  `α ∈ (0,1)` is of this form (surjectivity / continuity of `Φ`) is NOT proved here; `Φ` is
  proved strictly increasing (`Phi_strictMono`), so `Φ⁻¹` is well defined on its range.
* `AUROC` is taken as `P(score(Y) > score(X))` for independent draws (no ties occur a.s.); the
  identity with the area under the ROC curve (Mann–Whitney) is standard and NOT formalized.
* Uniqueness is for the Neyman–Pearson problem at every level (optimal tests are a.e. the LR
  threshold test). The stronger claim "every score with `AUROC = Φ(μ/√2)` is a.e. a monotone
  transform of the LR" is NOT proved here.
* Blackwell's converse (`μ`-GDP ⇒ post-processing of the Gaussian pair) and the `KL` identity
  are NOT proved here.
-/

set_option autoImplicit false

noncomputable section

namespace V8M21

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ## §1 Exact weighted two-point Neyman–Pearson / Le Cam law -/

section TwoPoint

variable {Ω : Type*} [Fintype Ω]

/-- Weighted risk of a test `t` (`true` = "declare `Q`"): `lam · TypeI + TypeII`. -/
def risk (lam : ℝ) (P Q : Ω → ℝ) (t : Ω → Bool) : ℝ :=
  ∑ a, if t a then lam * P a else Q a

/-- The overlap `Σ min(lam·P, Q)` (for `lam = 1`: `1 − TV`). -/
def overlap (lam : ℝ) (P Q : Ω → ℝ) : ℝ :=
  ∑ a, min (lam * P a) (Q a)

/-- The likelihood-ratio test at threshold `lam`. -/
def lrTest (lam : ℝ) (P Q : Ω → ℝ) (a : Ω) : Bool :=
  decide (lam * P a ≤ Q a)

omit [Fintype Ω] in
theorem risk_term_ge (lam : ℝ) (P Q : Ω → ℝ) (t : Ω → Bool) (a : Ω) :
    min (lam * P a) (Q a) ≤ (if t a then lam * P a else Q a) := by
  cases t a <;> simp

/-- **Lower bound (converse).** No test of any kind beats the overlap. -/
theorem lecam_lower (lam : ℝ) (P Q : Ω → ℝ) (t : Ω → Bool) :
    overlap lam P Q ≤ risk lam P Q t :=
  Finset.sum_le_sum fun a _ => risk_term_ge lam P Q t a

/-- **Upper bound (achievability).** The LR test attains the overlap exactly. -/
theorem lr_attains (lam : ℝ) (P Q : Ω → ℝ) :
    risk lam P Q (lrTest lam P Q) = overlap lam P Q := by
  unfold risk overlap lrTest
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : lam * P a ≤ Q a
  · simp [h]
  · simp [h, min_eq_right (le_of_lt (not_le.mp h))]

/-- **Uniqueness.** Every optimal test coincides with the LR test off the tie set. -/
theorem lr_unique (lam : ℝ) (P Q : Ω → ℝ) (t : Ω → Bool)
    (hopt : risk lam P Q t = overlap lam P Q) (a : Ω) (hne : lam * P a ≠ Q a) :
    t a = lrTest lam P Q a := by
  unfold risk overlap at hopt
  have hall := (Finset.sum_eq_sum_iff_of_le
    (fun b _ => risk_term_ge lam P Q t b)).mp hopt.symm a (Finset.mem_univ a)
  unfold lrTest
  cases ht : t a
  · rw [ht] at hall
    simp only [Bool.false_eq_true, ↓reduceIte] at hall
    have hle : Q a ≤ lam * P a := min_eq_right_iff.mp hall
    have hlt : Q a < lam * P a := lt_of_le_of_ne hle (Ne.symm hne)
    simp [not_le.mpr hlt]
  · rw [ht] at hall
    simp only [↓reduceIte] at hall
    have hle : lam * P a ≤ Q a := min_eq_left_iff.mp hall
    simp [hle]

/-- **Converse of uniqueness.** Ties are free: any test agreeing with the LR test off the tie
set is optimal. -/
theorem optimal_of_agree (lam : ℝ) (P Q : Ω → ℝ) (t : Ω → Bool)
    (h : ∀ a, lam * P a ≠ Q a → t a = lrTest lam P Q a) :
    risk lam P Q t = overlap lam P Q := by
  rw [← lr_attains lam P Q]
  unfold risk
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hne : lam * P a = Q a
  · cases t a <;> cases lrTest lam P Q a <;> simp [hne]
  · rw [h a hne]

/-- `Upper == Lower` packaged: the overlap is the exact minimum over all tests. -/
theorem overlap_isLeast (lam : ℝ) (P Q : Ω → ℝ) :
    IsLeast (Set.range (risk lam P Q)) (overlap lam P Q) :=
  ⟨⟨lrTest lam P Q, lr_attains lam P Q⟩, by
    rintro _ ⟨t, rfl⟩
    exact lecam_lower lam P Q t⟩

/-- **KEY THEOREM 1 (finite weighted NP / Le Cam, exact with uniqueness).** -/
theorem weighted_np_lecam_exact_unique (lam : ℝ) (P Q : Ω → ℝ) :
    IsLeast (Set.range (risk lam P Q)) (overlap lam P Q) ∧
      risk lam P Q (lrTest lam P Q) = overlap lam P Q ∧
      ∀ t : Ω → Bool, risk lam P Q t = overlap lam P Q ↔
        ∀ a, lam * P a ≠ Q a → t a = lrTest lam P Q a :=
  ⟨overlap_isLeast lam P Q, lr_attains lam P Q, fun t =>
    ⟨fun h a hne => lr_unique lam P Q t h a hne, optimal_of_agree lam P Q t⟩⟩

end TwoPoint

/-! ## §2 Blackwell monotonicity: no black box lowers the floor -/

section Blackwell

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Push a finite law through a Markov kernel `K`. -/
def push (P : α → ℝ) (K : α → β → ℝ) (b : β) : ℝ := ∑ a, P a * K a b

/-- Any post-processing (reversible or irreversible, deterministic or randomized) can only
raise the overlap, hence the optimal risk. -/
theorem overlap_postprocess (lam : ℝ) (P Q : α → ℝ) (K : α → β → ℝ)
    (hK : ∀ a b, 0 ≤ K a b) (hrow : ∀ a, ∑ b, K a b = 1) :
    overlap lam P Q ≤ overlap lam (push P K) (push Q K) := by
  unfold overlap push
  calc ∑ a, min (lam * P a) (Q a)
      = ∑ a, ∑ b, min (lam * P a) (Q a) * K a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, hrow a, mul_one]
    _ = ∑ b, ∑ a, min (lam * P a) (Q a) * K a b := Finset.sum_comm
    _ ≤ ∑ b, min (lam * ∑ a, P a * K a b) (∑ a, Q a * K a b) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.mul_sum]
        refine le_min (Finset.sum_le_sum fun a _ => ?_) (Finset.sum_le_sum fun a _ => ?_)
        · calc min (lam * P a) (Q a) * K a b ≤ lam * P a * K a b :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (hK a b)
            _ = lam * (P a * K a b) := by ring
        · exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hK a b)

/-- Any downstream learner's risk is bounded below by the *source* overlap. -/
theorem blackbox_risk_floor (lam : ℝ) (P Q : α → ℝ) (K : α → β → ℝ)
    (hK : ∀ a b, 0 ≤ K a b) (hrow : ∀ a, ∑ b, K a b = 1) (t : β → Bool) :
    overlap lam P Q ≤ risk lam (push P K) (push Q K) t :=
  (overlap_postprocess lam P Q K hK hrow).trans (lecam_lower lam _ _ t)

/-- A Markov kernel preserves total mass. -/
theorem push_sum (P : α → ℝ) (K : α → β → ℝ) (hrow : ∀ a, ∑ b, K a b = 1) :
    ∑ b, push P K b = ∑ a, P a := by
  unfold push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, hrow a, mul_one]

omit [Fintype β] in
/-- A Markov kernel preserves nonnegativity. -/
theorem push_nonneg (P : α → ℝ) (K : α → β → ℝ) (hP : ∀ a, 0 ≤ P a)
    (hK : ∀ a b, 0 ≤ K a b) (b : β) : 0 ≤ push P K b :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hP a) (hK a b)

/-- **KEY THEOREM 2 (Blackwell post-processing monotonicity).** -/
theorem blackwell_postprocess_monotone (lam : ℝ) (P Q : α → ℝ) (K : α → β → ℝ)
    (hK : ∀ a b, 0 ≤ K a b) (hrow : ∀ a, ∑ b, K a b = 1) :
    overlap lam P Q ≤ overlap lam (push P K) (push Q K) ∧
      (∀ t : β → Bool, overlap lam P Q ≤ risk lam (push P K) (push Q K) t) ∧
      ∑ b, push P K b = ∑ a, P a ∧ ∑ b, push Q K b = ∑ a, Q a :=
  ⟨overlap_postprocess lam P Q K hK hrow, blackbox_risk_floor lam P Q K hK hrow,
    push_sum P K hrow, push_sum Q K hrow⟩

end Blackwell

/-! ### Concrete finite witnesses -/

/-- Randomized response at `e^ε = 3`. -/
def rrP : Fin 2 → ℝ := ![3/4, 1/4]
/-- Randomized response at `e^ε = 3` (neighbour). -/
def rrQ : Fin 2 → ℝ := ![1/4, 3/4]

/-- **Witness 1 (finite NP floor attained).** Overlap `1/2`, attained by the LR test. -/
theorem witness_rr_overlap :
    overlap 1 rrP rrQ = 1 / 2 ∧ risk 1 rrP rrQ (lrTest 1 rrP rrQ) = 1 / 2 := by
  have h : overlap 1 rrP rrQ = 1 / 2 := by
    norm_num [overlap, rrP, rrQ, Fin.sum_univ_two, min_def]
  exact ⟨h, (lr_attains 1 rrP rrQ).trans h⟩

/-- Identity kernel. -/
def idK : Fin 2 → Fin 2 → ℝ := fun a b => if a = b then 1 else 0

/-- Fully collapsing kernel (forget the data). -/
def collapse : Fin 2 → Fin 1 → ℝ := fun _ _ => 1

/-- **Witness 2 (Blackwell is tight).** The identity kernel loses nothing. -/
theorem blackwell_tight_witness :
    push rrP idK = rrP ∧ push rrQ idK = rrQ ∧
      overlap 1 (push rrP idK) (push rrQ idK) = overlap 1 rrP rrQ := by
  have h1 : push rrP idK = rrP := by
    funext b; fin_cases b <;> simp [push, idK, rrP]
  have h2 : push rrQ idK = rrQ := by
    funext b; fin_cases b <;> simp [push, idK, rrQ]
  exact ⟨h1, h2, by rw [h1, h2]⟩

/-- **Witness 3 (Blackwell can be strict).** Forgetting the data raises the floor to `1`. -/
theorem blackwell_strict_witness :
    overlap 1 (push rrP collapse) (push rrQ collapse) = 1 ∧
      overlap 1 rrP rrQ < overlap 1 (push rrP collapse) (push rrQ collapse) := by
  have h : overlap 1 (push rrP collapse) (push rrQ collapse) = 1 := by
    norm_num [overlap, push, collapse, rrP, rrQ, Fin.sum_univ_two]
  refine ⟨h, ?_⟩
  rw [h, witness_rr_overlap.1]
  norm_num

/-! ## §3 The continuous Gaussian shift `N(0,1)` vs `N(μ,1)` -/

section Gaussian

/-- Standard normal CDF, defined measure-theoretically. -/
def Phi (x : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic x)

/-- Every real Gaussian is an affine image of the standard one. -/
theorem gaussianReal_eq_map_std (m : ℝ) (v : ℝ≥0) :
    gaussianReal m v = (gaussianReal 0 1).map (fun x => Real.sqrt v * x + m) := by
  have hmap : (gaussianReal 0 1).map (fun x => Real.sqrt v * x + m)
      = ((gaussianReal 0 1).map (fun x => Real.sqrt v * x)).map (fun x => x + m) := by
    rw [Measure.map_map (measurable_add_const m) (measurable_const_mul _)]
    rfl
  rw [hmap, gaussianReal_map_const_mul, gaussianReal_map_add_const]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]

/-- Left tail of a unit-variance Gaussian. -/
theorem gaussian_Iic (m c : ℝ) : (gaussianReal m 1).real (Set.Iic c) = Phi (c - m) := by
  rw [gaussianReal_eq_map_std m 1, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  have : (fun x : ℝ => Real.sqrt ((1 : ℝ≥0) : ℝ) * x + m) ⁻¹' Set.Iic c = Set.Iic (c - m) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, NNReal.coe_one, Real.sqrt_one, one_mul]
    constructor <;> intro h <;> linarith
  rw [this]
  rfl

/-- Right tail of any nondegenerate Gaussian, standardized. -/
theorem gaussian_Ioi (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal m v).real (Set.Ioi c)
      = (gaussianReal 0 1).real (Set.Ioi ((c - m) / Real.sqrt v)) := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  rw [gaussianReal_eq_map_std m v, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have : (fun x : ℝ => Real.sqrt v * x + m) ⁻¹' Set.Ioi c
      = Set.Ioi ((c - m) / Real.sqrt v) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi]
    rw [div_lt_iff₀ hs]
    constructor <;> intro h <;> nlinarith
  rw [this]
  rfl

/-- `P(Z > t) = 1 − Φ t`. -/
theorem std_Ioi (t : ℝ) : (gaussianReal 0 1).real (Set.Ioi t) = 1 - Phi t := by
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rfl

/-- Symmetry of the standard normal: `P(Z > −t) = Φ t`. -/
theorem std_Ioi_neg (t : ℝ) : (gaussianReal 0 1).real (Set.Ioi (-t)) = Phi t := by
  have hneg : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  calc (gaussianReal 0 1).real (Set.Ioi (-t))
      = ((gaussianReal 0 1).map (fun x => -x)).real (Set.Ioi (-t)) := by rw [hneg]
    _ = (gaussianReal 0 1).real (Set.Iio t) := by
        rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Ioi]
        have : (fun x : ℝ => -x) ⁻¹' Set.Ioi (-t) = Set.Iio t := by
          ext x
          simp
        rw [this]
        rfl
    _ = Phi t := by
        unfold Phi
        rw [measureReal_def, measureReal_def,
          measure_congr (Iio_ae_eq_Iic' (measure_singleton t))]

/-- `Φ(−t) = 1 − Φ t`. -/
theorem Phi_neg (t : ℝ) : Phi (-t) = 1 - Phi t := by
  have h := std_Ioi_neg (-t)
  rw [neg_neg, std_Ioi] at h
  linarith

/-- `Φ 0 = 1/2`. -/
theorem Phi_zero : Phi 0 = 1 / 2 := by
  have h := Phi_neg 0
  rw [neg_zero] at h
  linarith

/-- `Φ` is strictly increasing (the Gaussian density is everywhere positive). -/
theorem Phi_strictMono : StrictMono Phi := by
  intro a b hab
  have hpos : 0 < (gaussianReal 0 1).real (Set.Ioc a b) := by
    rw [measureReal_def]
    apply ENNReal.toReal_pos
    · intro h0
      have hvol := gaussianReal_absolutelyContinuous' (0 : ℝ) (v := 1) one_ne_zero h0
      rw [Real.volume_Ioc] at hvol
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol
    · exact measure_ne_top _ _
  have hu : (gaussianReal 0 1).real (Set.Iic b)
      = (gaussianReal 0 1).real (Set.Iic a) + (gaussianReal 0 1).real (Set.Ioc a b) := by
    rw [← Set.Iic_union_Ioc_eq_Iic hab.le]
    exact measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
  unfold Phi
  linarith

theorem Phi_le_one (x : ℝ) : Phi x ≤ 1 := by
  unfold Phi
  calc (gaussianReal 0 1).real (Set.Iic x) ≤ (gaussianReal 0 1).real Set.univ :=
        measureReal_mono (Set.subset_univ _)
    _ = 1 := probReal_univ

theorem Phi_lt_one (x : ℝ) : Phi x < 1 :=
  (Phi_strictMono (lt_add_one x)).trans_le (Phi_le_one _)

theorem Phi_pos (x : ℝ) : 0 < Phi x :=
  (measureReal_nonneg : 0 ≤ Phi (x - 1)).trans_lt (Phi_strictMono (sub_one_lt x))

/-! ### Tests, errors and the likelihood ratio -/

/-- A randomized test: measurable, valued in `[0,1]` (probability of declaring `N(μ,1)`). -/
def IsTest (φ : ℝ → ℝ) : Prop := Measurable φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1

/-- Type I error under `N(0,1)`. -/
def typeI (φ : ℝ → ℝ) : ℝ := ∫ x, φ x * gaussianPDFReal 0 1 x

/-- Type II error under `N(m,1)`. -/
def typeII (m : ℝ) (φ : ℝ → ℝ) : ℝ := ∫ x, (1 - φ x) * gaussianPDFReal m 1 x

/-- The likelihood-ratio threshold test (for `m > 0` the LR is increasing in `x`). -/
def thr (c : ℝ) : ℝ → ℝ := fun x => if c < x then 1 else 0

/-- The Lagrange weight matching the LR at the threshold `c`. -/
def lrWeight (m c : ℝ) : ℝ := Real.exp (m * c - m ^ 2 / 2)

theorem typeI_eq_integral (φ : ℝ → ℝ) : typeI φ = ∫ x, φ x ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  unfold typeI
  congr 1
  funext x
  rw [smul_eq_mul, mul_comm]

theorem typeII_eq_integral (m : ℝ) (φ : ℝ → ℝ) :
    typeII m φ = ∫ x, (1 - φ x) ∂(gaussianReal m 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  unfold typeII
  congr 1
  funext x
  rw [smul_eq_mul, mul_comm]

theorem thr_isTest (c : ℝ) : IsTest (thr c) := by
  refine ⟨Measurable.ite measurableSet_Ioi measurable_const measurable_const, fun x => ?_⟩
  unfold thr
  split_ifs <;> norm_num

/-- **Achievability, Type I.** -/
theorem typeI_thr (c : ℝ) : typeI (thr c) = 1 - Phi c := by
  rw [typeI_eq_integral]
  have : thr c = (Set.Ioi c).indicator 1 := by
    funext x
    by_cases h : c < x <;> simp [thr, h]
  rw [this, integral_indicator_one measurableSet_Ioi, std_Ioi]

/-- **Achievability, Type II.** -/
theorem typeII_thr (m c : ℝ) : typeII m (thr c) = Phi (c - m) := by
  rw [typeII_eq_integral]
  have : (fun x => 1 - thr c x) = (Set.Iic c).indicator 1 := by
    funext x
    by_cases h : c < x
    · simp [thr, h, not_le.mpr h]
    · simp [thr, h, le_of_not_gt h]
  rw [this, integral_indicator_one measurableSet_Iic, gaussian_Iic]

/-- The Gaussian likelihood ratio: `p_m(x) = p_0(x) · exp(m x − m²/2)`. -/
theorem pdf_ratio (m x : ℝ) :
    gaussianPDFReal m 1 x = gaussianPDFReal 0 1 x * Real.exp (m * x - m ^ 2 / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [show -(x - m) ^ 2 / 2 = -x ^ 2 / 2 + (m * x - m ^ 2 / 2) by ring, Real.exp_add]
  ring

/-- Pointwise Neyman–Pearson inequality: `(φ − 1{x>c})(λ p₀ − p_m) ≥ 0`. -/
theorem np_pointwise (m c : ℝ) (hm : 0 < m) (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (x : ℝ) :
    0 ≤ (φ x - thr c x) * (lrWeight m c * gaussianPDFReal 0 1 x - gaussianPDFReal m 1 x) := by
  rw [pdf_ratio m x]
  have hp : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  unfold thr lrWeight
  by_cases h : c < x
  · simp only [h, ↓reduceIte]
    have he : Real.exp (m * c - m ^ 2 / 2) < Real.exp (m * x - m ^ 2 / 2) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have h1 : φ x - 1 ≤ 0 := by linarith [(hφ x).2]
    have h2 : Real.exp (m * c - m ^ 2 / 2) * gaussianPDFReal 0 1 x
        - gaussianPDFReal 0 1 x * Real.exp (m * x - m ^ 2 / 2) ≤ 0 := by nlinarith
    nlinarith [mul_nonneg (neg_nonneg.mpr h1) (neg_nonneg.mpr h2)]
  · simp only [h, ↓reduceIte]
    have hxc : x ≤ c := le_of_not_gt h
    have he : Real.exp (m * x - m ^ 2 / 2) ≤ Real.exp (m * c - m ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : 0 ≤ φ x - 0 := by linarith [(hφ x).1]
    have h2 : 0 ≤ Real.exp (m * c - m ^ 2 / 2) * gaussianPDFReal 0 1 x
        - gaussianPDFReal 0 1 x * Real.exp (m * x - m ^ 2 / 2) := by nlinarith
    exact mul_nonneg h1 h2

theorem integrable_bdd_mul_pdf (m : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) : Integrable (fun x => f x * gaussianPDFReal m 1 x) := by
  refine (integrable_gaussianPDFReal m 1).mono' ?_ ?_
  · exact (hf.mul (measurable_gaussianPDFReal m 1)).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg m 1 x)]
    exact mul_le_of_le_one_left (gaussianPDFReal_nonneg m 1 x) (hb x)

/-- The Neyman–Pearson gap integrand. -/
def gapFn (m c : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (φ x - thr c x) * (lrWeight m c * gaussianPDFReal 0 1 x - gaussianPDFReal m 1 x)

theorem gapFn_eq (m c : ℝ) (φ : ℝ → ℝ) :
    gapFn m c φ = fun x =>
      (lrWeight m c * (φ x * gaussianPDFReal 0 1 x) + (1 - φ x) * gaussianPDFReal m 1 x)
        - (lrWeight m c * (thr c x * gaussianPDFReal 0 1 x)
          + (1 - thr c x) * gaussianPDFReal m 1 x) := by
  funext x
  unfold gapFn
  ring

theorem gap_integrable (m c : ℝ) (φ : ℝ → ℝ) (hφ : IsTest φ) :
    Integrable (gapFn m c φ) ∧
      Integrable (fun x => φ x * gaussianPDFReal 0 1 x) ∧
      Integrable (fun x => (1 - φ x) * gaussianPDFReal m 1 x) ∧
      Integrable (fun x => thr c x * gaussianPDFReal 0 1 x) ∧
      Integrable (fun x => (1 - thr c x) * gaussianPDFReal m 1 x) := by
  obtain ⟨hmeas, hb⟩ := hφ
  obtain ⟨tmeas, tb⟩ := thr_isTest c
  have i1 := integrable_bdd_mul_pdf 0 φ hmeas fun x =>
    abs_le.mpr ⟨by linarith [(hb x).1], (hb x).2⟩
  have i2 := integrable_bdd_mul_pdf m (fun x => 1 - φ x) (measurable_const.sub hmeas) fun x =>
    abs_le.mpr ⟨by linarith [(hb x).2], by linarith [(hb x).1]⟩
  have i3 := integrable_bdd_mul_pdf 0 (thr c) tmeas fun x =>
    abs_le.mpr ⟨by linarith [(tb x).1], (tb x).2⟩
  have i4 := integrable_bdd_mul_pdf m (fun x => 1 - thr c x) (measurable_const.sub tmeas)
    fun x => abs_le.mpr ⟨by linarith [(tb x).2], by linarith [(tb x).1]⟩
  refine ⟨?_, i1, i2, i3, i4⟩
  rw [gapFn_eq]
  exact ((i1.const_mul _).add i2).sub ((i3.const_mul _).add i4)

/-- The weighted-risk gap of any test over the LR test is the integral of `gapFn`. -/
theorem gauss_weighted_gap (m c : ℝ) (φ : ℝ → ℝ) (hφ : IsTest φ) :
    lrWeight m c * typeI φ + typeII m φ - (lrWeight m c * typeI (thr c) + typeII m (thr c))
      = ∫ x, gapFn m c φ x := by
  obtain ⟨-, i1, i2, i3, i4⟩ := gap_integrable m c φ hφ
  have j1 : Integrable (fun x => lrWeight m c * (φ x * gaussianPDFReal 0 1 x)
      + (1 - φ x) * gaussianPDFReal m 1 x) := (i1.const_mul _).add i2
  have j2 : Integrable (fun x => lrWeight m c * (thr c x * gaussianPDFReal 0 1 x)
      + (1 - thr c x) * gaussianPDFReal m 1 x) := (i3.const_mul _).add i4
  have hI : ∫ x, gapFn m c φ x = ∫ x, ((lrWeight m c * (φ x * gaussianPDFReal 0 1 x)
      + (1 - φ x) * gaussianPDFReal m 1 x) - (lrWeight m c * (thr c x * gaussianPDFReal 0 1 x)
      + (1 - thr c x) * gaussianPDFReal m 1 x)) := by
    congr 1
    funext x
    unfold gapFn
    ring
  rw [hI, integral_sub j1 j2, integral_add (i1.const_mul _) i2, integral_add (i3.const_mul _) i4,
    integral_const_mul, integral_const_mul]
  rfl

/-- **Continuous Neyman–Pearson optimality.** -/
theorem gaussian_np_optimal (m c : ℝ) (hm : 0 < m) (φ : ℝ → ℝ) (hφ : IsTest φ)
    (hα : typeI φ ≤ typeI (thr c)) : typeII m (thr c) ≤ typeII m φ := by
  have hgap := gauss_weighted_gap m c φ hφ
  have hnn : 0 ≤ ∫ x, gapFn m c φ x :=
    integral_nonneg fun x => np_pointwise m c hm φ hφ.2 x
  have hL : 0 < lrWeight m c := Real.exp_pos _
  nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hα)]

/-- **Continuous uniqueness (a.e.).** A test at least as good as the LR threshold test on both
errors is Lebesgue-a.e. equal to it. -/
theorem gaussian_np_unique_ae (m c : ℝ) (hm : 0 < m) (φ : ℝ → ℝ) (hφ : IsTest φ)
    (hα : typeI φ ≤ typeI (thr c)) (hβ : typeII m φ ≤ typeII m (thr c)) :
    φ =ᵐ[volume] thr c := by
  have hgap := gauss_weighted_gap m c φ hφ
  have hnn : 0 ≤ gapFn m c φ := fun x => np_pointwise m c hm φ hφ.2 x
  have hint := (gap_integrable m c φ hφ).1
  have hL : 0 < lrWeight m c := Real.exp_pos _
  have hzero : ∫ x, gapFn m c φ x = 0 := by
    have hI0 : 0 ≤ ∫ x, gapFn m c φ x := integral_nonneg hnn
    nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hα)]
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp hzero
  have hc : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({c} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp Real.volume_singleton
  filter_upwards [hae, hc] with x hx hxc
  have hxc' : x ≠ c := fun h => hxc (by simp [h])
  have hp : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hne : lrWeight m c * gaussianPDFReal 0 1 x - gaussianPDFReal m 1 x ≠ 0 := by
    rw [pdf_ratio m x]
    unfold lrWeight
    intro h0
    have hexp : Real.exp (m * c - m ^ 2 / 2) = Real.exp (m * x - m ^ 2 / 2) := by
      have : gaussianPDFReal 0 1 x *
          (Real.exp (m * c - m ^ 2 / 2) - Real.exp (m * x - m ^ 2 / 2)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hp.ne'
      · linarith
    have := Real.exp_injective hexp
    apply hxc'
    have hmx : m * x = m * c := by linarith
    exact mul_left_cancel₀ hm.ne' hmx
  have hx' : gapFn m c φ x = 0 := hx
  unfold gapFn at hx'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx').resolve_right hne)

/-! ### AUROC -/

/-- Right tail at `0` of `N(m, v)`: `Φ(m / √v)`. -/
theorem gaussian_Ioi_zero (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (gaussianReal m v).real (Set.Ioi 0) = Phi (m / Real.sqrt v) := by
  rw [gaussian_Ioi m v hv 0]
  have : (0 - m) / Real.sqrt v = -(m / Real.sqrt v) := by ring
  rw [this, std_Ioi_neg]

/-- **AUROC, general means.** For independent `X ~ N(a,1)`, `Y ~ N(b,1)`:
`P(X < Y) = Φ((b − a)/√2)`. -/
theorem auroc_general {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a b : ℝ)
    (X Y : Ω → ℝ) (hind : IndepFun X Y P) (hX : HasLaw X (gaussianReal a 1) P)
    (hY : HasLaw Y (gaussianReal b 1) P) :
    P.real {ω | X ω < Y ω} = Phi ((b - a) / Real.sqrt 2) := by
  have hnX : HasLaw (-X) (gaussianReal (-a) 1) P := gaussianReal_neg hX
  have hind' : IndepFun Y (-X) P := hind.symm.comp measurable_id measurable_neg
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind' hY hnX
  have hset : {ω | X ω < Y ω} = (Y + -X) ⁻¹' Set.Ioi 0 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, Pi.add_apply, Pi.neg_apply]
    constructor <;> intro h <;> linarith
  have hD : AEMeasurable (Y + -X) P := hY.aemeasurable.add hnX.aemeasurable
  have h2 : (((1 : ℝ≥0) + 1 : ℝ≥0) : ℝ) = 2 := by norm_num
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hD measurableSet_Ioi, hmap,
    ← measureReal_def, gaussian_Ioi_zero _ _ (by norm_num), h2, sub_eq_add_neg]

/-- **AUROC of the likelihood-ratio score.** -/
theorem auroc_exact {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (m : ℝ) (X Y : Ω → ℝ)
    (hind : IndepFun X Y P) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal m 1) P) :
    P.real {ω | X ω < Y ω} = Phi (m / Real.sqrt 2) := by
  rw [auroc_general P 0 m X Y hind hX hY, sub_zero]

/-- **KEY THEOREM 3 (Gaussian trade-off and AUROC, exact).** For `μ > 0` and every threshold
`c`: the LR test has errors `(1 − Φ c, Φ(c − μ))`, every test of no larger level has Type II
error `≥ Φ(c − μ)` (so `T(α) = Φ(Φ⁻¹(1−α) − μ)`), every test matching it on both errors is
a.e. the LR test, and for independent draws `AUROC = P(X < Y) = Φ(μ/√2) > 1/2`. -/
theorem gaussian_tradeoff_and_auroc_exact {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m c : ℝ) (hm : 0 < m) (X Y : Ω → ℝ) (hind : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal m 1) P) :
    typeI (thr c) = 1 - Phi c ∧ typeII m (thr c) = Phi (c - m) ∧
      (∀ φ, IsTest φ → typeI φ ≤ typeI (thr c) → Phi (c - m) ≤ typeII m φ) ∧
      (∀ φ, IsTest φ → typeI φ ≤ typeI (thr c) → typeII m φ ≤ typeII m (thr c) →
        φ =ᵐ[volume] thr c) ∧
      P.real {ω | X ω < Y ω} = Phi (m / Real.sqrt 2) ∧ 1 / 2 < Phi (m / Real.sqrt 2) := by
  refine ⟨typeI_thr c, typeII_thr m c, fun φ hφ hα => ?_,
    fun φ hφ hα hβ => gaussian_np_unique_ae m c hm φ hφ hα hβ,
    auroc_exact P m X Y hind hX hY, ?_⟩
  · rw [← typeII_thr m c]
    exact gaussian_np_optimal m c hm φ hφ hα
  · rw [← Phi_zero]
    exact Phi_strictMono (div_pos hm (Real.sqrt_pos.mpr two_pos))

end Gaussian

/-! ## §4 Countermodels and obstructions -/

/-- Type I error of the data-blind coin-flip test. -/
theorem typeI_const (k : ℝ) : typeI (fun _ => k) = k := by
  unfold typeI
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]

/-- Type II error of the data-blind coin-flip test. -/
theorem typeII_const (m k : ℝ) : typeII m (fun _ => k) = 1 - k := by
  unfold typeII
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one m one_ne_zero, mul_one]

/-- **KEY THEOREM 4 (non-LR tests and scores are strictly suboptimal).**
(i) finite: the all-reject test has risk `1 > 1/2 =` overlap;
(ii) Gaussian: the coin-flip test at the same level `1 − Φ c` has Type II error `Φ c`,
strictly larger than the LR value `Φ(c − μ)`;
(iii) Gaussian: the reversed score has `AUROC = Φ(−μ/√2) < Φ(μ/√2)`. -/
theorem nonlr_strictly_suboptimal_witness :
    (risk 1 rrP rrQ (fun _ => true) = 1 ∧
      overlap 1 rrP rrQ < risk 1 rrP rrQ (fun _ => true)) ∧
    (∀ m c : ℝ, 0 < m →
      typeI (fun _ => 1 - Phi c) = typeI (thr c) ∧
        typeII m (thr c) < typeII m (fun _ => 1 - Phi c)) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (m : ℝ) (X Y : Ω → ℝ), 0 < m →
      IndepFun X Y P → HasLaw X (gaussianReal 0 1) P → HasLaw Y (gaussianReal m 1) P →
        P.real {ω | Y ω < X ω} = Phi (-(m / Real.sqrt 2)) ∧
          P.real {ω | Y ω < X ω} < P.real {ω | X ω < Y ω}) := by
  refine ⟨?_, fun m c hm => ?_, fun P m X Y hm hind hX hY => ?_⟩
  · have h : risk 1 rrP rrQ (fun _ => true) = 1 := by
      norm_num [risk, rrP, rrQ, Fin.sum_univ_two]
    refine ⟨h, ?_⟩
    rw [h, witness_rr_overlap.1]
    norm_num
  · refine ⟨by rw [typeI_const, typeI_thr], ?_⟩
    rw [typeII_const, typeII_thr]
    have := Phi_strictMono (show c - m < c by linarith)
    linarith
  · have hrev := auroc_general P m 0 Y X hind.symm hY hX
    have hfwd := auroc_exact P m X Y hind hX hY
    have heq : (0 - m) / Real.sqrt 2 = -(m / Real.sqrt 2) := by ring
    rw [heq] at hrev
    refine ⟨hrev, ?_⟩
    rw [hrev, hfwd]
    exact Phi_strictMono (by
      have : 0 < m / Real.sqrt 2 := div_pos hm (Real.sqrt_pos.mpr two_pos)
      linarith)

/-- **KEY THEOREM 5 (coupled-noise countermodel: independence is necessary).** On
`(ℝ, N(0,1))` take `X = id` and the coupled `Y = X + μ`: the marginals are exactly `N(0,1)`
and `N(μ,1)`, yet `P(X < Y) = 1 ≠ Φ(μ/√2)`; consequently `X, Y` are NOT independent. -/
theorem coupled_noise_countermodel (m : ℝ) (hm : 0 < m) :
    HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) ∧
      HasLaw (fun x : ℝ => x + m) (gaussianReal m 1) (gaussianReal 0 1) ∧
      (gaussianReal 0 1).real {x : ℝ | id x < x + m} = 1 ∧
      Phi (m / Real.sqrt 2) < 1 ∧
      (gaussianReal 0 1).real {x : ℝ | id x < x + m} ≠ Phi (m / Real.sqrt 2) ∧
      ¬ IndepFun id (fun x : ℝ => x + m) (gaussianReal 0 1) := by
  have hX : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hY : HasLaw (fun x : ℝ => x + m) (gaussianReal m 1) (gaussianReal 0 1) := by
    have h := gaussianReal_add_const hX m
    rw [zero_add] at h
    exact h
  have hset : {x : ℝ | id x < x + m} = Set.univ :=
    Set.eq_univ_of_forall fun x => by
      show x < x + m
      linarith
  have hone : (gaussianReal 0 1).real {x : ℝ | id x < x + m} = 1 := by
    rw [hset, probReal_univ]
  have hlt := Phi_lt_one (m / Real.sqrt 2)
  refine ⟨hX, hY, hone, hlt, by rw [hone]; exact hlt.ne', fun hind => ?_⟩
  have := auroc_exact (gaussianReal 0 1) m id (fun x : ℝ => x + m) hind hX hY
  rw [hone] at this
  linarith

/-- **Witness 4 (closed form at `μ = 0`).** No signal: `Φ 0 = 1/2`, so `AUROC = 1/2` and
`T(α) = 1 − α` exactly; and the LR value is strictly above chance for every `μ > 0`. -/
theorem gaussian_closed_form_witness :
    Phi 0 = 1 / 2 ∧ (∀ c : ℝ, typeII 0 (thr c) = 1 - typeI (thr c)) ∧
      ∀ m : ℝ, 0 < m → 1 / 2 < Phi (m / Real.sqrt 2) := by
  refine ⟨Phi_zero, fun c => ?_, fun m hm => ?_⟩
  · rw [typeII_thr, typeI_thr, sub_zero]
    ring
  · rw [← Phi_zero]
    exact Phi_strictMono (div_pos hm (Real.sqrt_pos.mpr two_pos))

end V8M21

#print axioms V8M21.weighted_np_lecam_exact_unique
#print axioms V8M21.blackwell_postprocess_monotone
#print axioms V8M21.gaussian_tradeoff_and_auroc_exact
#print axioms V8M21.nonlr_strictly_suboptimal_witness
#print axioms V8M21.coupled_noise_countermodel
#print axioms V8M21.gaussian_np_unique_ae
#print axioms V8M21.auroc_general
#print axioms V8M21.witness_rr_overlap
#print axioms V8M21.blackwell_tight_witness
#print axioms V8M21.blackwell_strict_witness
#print axioms V8M21.gaussian_closed_form_witness
