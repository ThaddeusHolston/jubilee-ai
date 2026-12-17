import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# V5-M07 — Live K-C2 receipt forensics & a statistically well-posed multi-skill protocol

Lean 4.36.0 + Mathlib. Zero `sorry`, zero custom `axiom`, zero `native_decide`,
zero `implemented_by`; compiled with `-DwarningAsError=true`.

Extends V5-C02 Part D (`kc2_joint_bar_arithmetic`, `kc2_joint_bar_unreachable`,
`kc2_zero_of_twenty_upper_bound`), which only proved `K = 50` / `q = 0.9` brackets and the
`0/20` Clopper–Pearson bracket. Nothing below restates those; everything is new:

* **Part A — product decomposition, formalized.** C02 *assumed* `joint = a^K` in prose. Here the
  independent product law on `Fin K → Bool` is built and `joint = ∏ marginals` is proved
  (`indep_joint_eq_prod`, `indep_marginal`, `joint_eq_prod_marginals`).
* **Part B — dependence-free bounds and their sharpness.** For ANY law on the `K` slots,
  `1 - ∑ⱼ (1 - pⱼ) ≤ joint ≤ minⱼ pⱼ` (`Law.bonferroni`, `Law.joint_le_marg`); both ends are
  attained (`comonoLaw`, `disjLaw`), so per-position accuracy does NOT identify the joint rate
  without an independence assumption (`joint_not_identified`, `frechet_sharp_witness`).
* **Part C — exact monotone bounds `p ↔ p^K`** and new threshold brackets at `K ∈ {10,25,50}`.
* **Part D — finite-sample endpoints.** Wilson acceptance sets: an exact closed form for `x = 0`
  and a certificate lemma that a Wilson set lies inside `(a, b)`; Clopper–Pearson brackets for
  `x > 0` (the receipt's `3/20`, `1/20` cells) and `0/200`.
* **Part E — forensics.** The receipt's own `K = 2` cell predicts its `K ≥ 10` zeros through the
  product law, and ANY test based on the joint count is either almost always wrong under
  no-interference or almost powerless under a 10 pp interference (`joint_count_test_dichotomy`,
  `receipt_joint_test_powerless`).
* **Part F — the re-posed per-position protocol.** A pre-registered attribution rule
  (`attributesInterference`), its soundness, a positive witness exactly on the 10 pp bar at
  `n = 200`, and negative controls (5 pp at `n = 200`; 10 pp mid-range at `n = 200`;
  10 pp at `n = 20`) that the rule must refuse. `m07_realizability_witness` instantiates all
  hypotheses jointly on non-degenerate numbers.

Statistical modelling steps (that the receipt's cells are i.i.d. Bernoulli, that a confidence
statement holds) are hypotheses, not theorems. No Qwen/Llama quantity is measured here.
-/

set_option autoImplicit false

namespace JubileeV5.M07

open scoped BigOperators
open Finset

/-! ## Part A — Independent product law on `K` slots -/

section ProductLaw

/-- One row of a `K`-slot multi-skill evaluation: which slots were answered correctly. -/
abbrev Outcome (K : ℕ) := Fin K → Bool

/-- `0/1` indicator of a Boolean. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- Bernoulli factor of one slot with success probability `p`. -/
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Independent product weight of an outcome. -/
def prodWeight {K : ℕ} (p : Fin K → ℝ) (ω : Outcome K) : ℝ := ∏ i, bern (p i) (ω i)

/-- The receipt's all-or-nothing `joint` indicator: every slot correct. -/
def jointInd {K : ℕ} (ω : Outcome K) : ℝ := ∏ i, ind (ω i)

@[simp] theorem ind_true : ind true = 1 := by simp [ind]

@[simp] theorem ind_false : ind false = 0 := by simp [ind]

theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by
  unfold ind; split <;> norm_num

theorem ind_le_one (b : Bool) : ind b ≤ 1 := by
  unfold ind; split <;> norm_num

/-- The independent product weights sum to one, for any real slot parameters. -/
theorem prodWeight_total {K : ℕ} (p : Fin K → ℝ) :
    ∑ ω : Outcome K, prodWeight p ω = 1 := by
  have h : ∏ i, ∑ b : Bool, bern (p i) b = ∑ ω : Outcome K, prodWeight p ω := by
    rw [Fintype.prod_sum]
    rfl
  rw [← h]
  simp [bern]

theorem prodWeight_nonneg {K : ℕ} (p : Fin K → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Outcome K) : 0 ≤ prodWeight p ω := by
  unfold prodWeight
  refine Finset.prod_nonneg (fun i _ => ?_)
  rcases hp i with ⟨h0, h1⟩
  rcases Bool.eq_false_or_eq_true (ω i) with h | h
  · simp [bern, h, h0]
  · simp [bern, h]; linarith

/-- **THEOREM A1 (joint = product under independence).** -/
theorem indep_joint_eq_prod {K : ℕ} (p : Fin K → ℝ) :
    ∑ ω : Outcome K, prodWeight p ω * jointInd ω = ∏ i, p i := by
  have h : ∏ i, ∑ b : Bool, bern (p i) b * ind b
      = ∑ ω : Outcome K, prodWeight p ω * jointInd ω := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    simp only [prodWeight, jointInd, Finset.prod_mul_distrib]
  rw [← h]
  simp [bern, ind]

/-- **THEOREM A2 (marginal of slot `j` under independence is `p j`).** -/
theorem indep_marginal {K : ℕ} (p : Fin K → ℝ) (j : Fin K) :
    ∑ ω : Outcome K, prodWeight p ω * ind (ω j) = p j := by
  have h : ∏ i, ∑ b : Bool, bern (p i) b * (if i = j then ind b else 1)
      = ∑ ω : Outcome K, prodWeight p ω * ind (ω j) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    rfl
  rw [← h, Fintype.prod_eq_single j]
  · simp [bern, ind]
  · intro i hi
    simp [bern, hi]

/-- **THEOREM A3 (joint-metric product decomposition).** Under independence the receipt's
all-`K` joint rate is exactly the product of the per-position (marginal) accuracies. -/
theorem joint_eq_prod_marginals {K : ℕ} (p : Fin K → ℝ) :
    ∑ ω : Outcome K, prodWeight p ω * jointInd ω
      = ∏ j, ∑ ω : Outcome K, prodWeight p ω * ind (ω j) := by
  rw [indep_joint_eq_prod]
  exact Finset.prod_congr rfl (fun j _ => (indep_marginal p j).symm)

end ProductLaw

/-! ## Part B — Arbitrary dependence: Fréchet–Bonferroni bounds and their sharpness -/

section Dependence

/-- A probability law on `K`-slot outcomes, with arbitrary dependence between slots. -/
structure Law (K : ℕ) where
  μ : Outcome K → ℝ
  nonneg : ∀ ω, 0 ≤ μ ω
  total : ∑ ω, μ ω = 1

namespace Law

variable {K : ℕ}

/-- Per-position accuracy of slot `j`. -/
def marg (L : Law K) (j : Fin K) : ℝ := ∑ ω, L.μ ω * ind (ω j)

/-- The all-`K` joint accuracy. -/
def joint (L : Law K) : ℝ := ∑ ω, L.μ ω * jointInd ω

end Law

theorem jointInd_eq {K : ℕ} (ω : Outcome K) :
    jointInd ω = if (∀ i, ω i = true) then 1 else 0 := by
  split_ifs with h
  · unfold jointInd
    exact Finset.prod_eq_one (fun i _ => by simp [ind, h i])
  · obtain ⟨i, hi⟩ := not_forall.mp h
    unfold jointInd
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ind, hi])

theorem jointInd_le_ind {K : ℕ} (ω : Outcome K) (j : Fin K) : jointInd ω ≤ ind (ω j) := by
  rw [jointInd_eq]
  split_ifs with h
  · simp [ind, h j]
  · exact ind_nonneg _

/-- Pointwise Bonferroni inequality for the joint indicator. -/
theorem bonferroni_pointwise {K : ℕ} (ω : Outcome K) :
    1 - ∑ i, (1 - ind (ω i)) ≤ jointInd ω := by
  rw [jointInd_eq]
  split_ifs with h
  · simp [ind, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ 1 - ind (ω k) :=
      fun k _ => by have := ind_le_one (ω k); linarith
    have hsingle : 1 - ind (ω i) ≤ ∑ k, (1 - ind (ω k)) :=
      Finset.single_le_sum hterm (Finset.mem_univ i)
    have hz : ind (ω i) = 0 := by simp [ind, hi]
    linarith

/-- **THEOREM B1 (upper Fréchet bound).** Under ANY dependence, joint ≤ every marginal. -/
theorem Law.joint_le_marg {K : ℕ} (L : Law K) (j : Fin K) : L.joint ≤ L.marg j :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (jointInd_le_ind ω j) (L.nonneg ω))

/-- **THEOREM B2 (lower Fréchet–Bonferroni bound).** Under ANY dependence,
`1 - ∑ⱼ (1 - margⱼ) ≤ joint`. -/
theorem Law.bonferroni {K : ℕ} (L : Law K) : 1 - ∑ j, (1 - L.marg j) ≤ L.joint := by
  have h1 : ∀ j, ∑ ω, L.μ ω * (1 - ind (ω j)) = 1 - L.marg j := by
    intro j
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, L.total]
    rfl
  have h2 : ∑ ω, L.μ ω * (1 - ∑ j, (1 - ind (ω j))) = 1 - ∑ j, (1 - L.marg j) := by
    calc ∑ ω, L.μ ω * (1 - ∑ j, (1 - ind (ω j)))
        = ∑ ω, L.μ ω - ∑ ω, ∑ j, L.μ ω * (1 - ind (ω j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          rw [mul_sub, mul_one, Finset.mul_sum]
      _ = 1 - ∑ j, ∑ ω, L.μ ω * (1 - ind (ω j)) := by rw [L.total, Finset.sum_comm]
      _ = 1 - ∑ j, (1 - L.marg j) := by
          rw [Finset.sum_congr rfl (fun j _ => h1 j)]
  rw [← h2]
  exact Finset.sum_le_sum (fun ω _ =>
    mul_le_mul_of_nonneg_left (bonferroni_pointwise ω) (L.nonneg ω))

/-- **THEOREM B3 (identical marginals: exact sandwich).** If every slot has accuracy `p`, then
`1 - K(1-p) ≤ joint ≤ p` whatever the dependence. -/
theorem Law.frechet_identical {K : ℕ} (L : Law K) (p : ℝ) (hm : ∀ j, L.marg j = p)
    (hK : 0 < K) : 1 - K * (1 - p) ≤ L.joint ∧ L.joint ≤ p := by
  constructor
  · have h := L.bonferroni
    simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  · have h := L.joint_le_marg ⟨0, hK⟩
    rwa [hm] at h

/-- **THEOREM B4 (dependence-free cap on per-position accuracy).** If the true joint rate is at
most `J`, then per-position accuracy is at most `1 - (1 - J)/K`, with NO independence
assumption. (At `J = 0`, `K = 50` this is `0.98`: a zero joint rate is compatible with
98 % per-position accuracy.) -/
theorem Law.dependence_free_cap {K : ℕ} (L : Law K) (p J : ℝ) (hm : ∀ j, L.marg j = p)
    (hK : 0 < K) (hJ : L.joint ≤ J) : p ≤ 1 - (1 - J) / K := by
  have h := (L.frechet_identical p hm hK).1
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have key : (1 - J) / K ≤ 1 - p := by
    rw [div_le_iff₀ hKr]
    linarith
  linarith

/-- The all-correct outcome. -/
def allT (K : ℕ) : Outcome K := fun _ => true

/-- The all-wrong outcome. -/
def allF (K : ℕ) : Outcome K := fun _ => false

/-- The outcome in which only slot `i` fails. -/
def eFail {K : ℕ} (i : Fin K) : Outcome K := fun k => decide (k ≠ i)

theorem allT_apply (K : ℕ) (j : Fin K) : allT K j = true := rfl

theorem sum_pointmass {K : ℕ} (a : Outcome K) (w : ℝ) (f : Outcome K → ℝ) :
    ∑ ω, (if ω = a then w else 0) * f ω = w * f a := by
  simp [ite_mul]

theorem jointInd_allT (K : ℕ) : jointInd (allT K) = 1 := by
  simp [jointInd, allT, ind]

theorem jointInd_allF {K : ℕ} (hK : 0 < K) : jointInd (allF K) = 0 := by
  unfold jointInd
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hK⟩) (by simp [ind, allF])

theorem jointInd_eFail {K : ℕ} (i : Fin K) : jointInd (eFail i) = 0 := by
  unfold jointInd
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ind, eFail])

theorem sum_ind_eFail {K : ℕ} (j : Fin K) : ∑ i : Fin K, ind (eFail i j) = (K : ℝ) - 1 := by
  have h : ∀ i : Fin K, ind (eFail i j) = 1 - (if j = i then 1 else 0) := by
    intro i
    by_cases hji : j = i
    · simp [ind, eFail, hji]
    · simp [ind, eFail, hji]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp

/-- Comonotone mixture: all slots right together (prob `p`) or wrong together. -/
def comonoMu (K : ℕ) (p : ℝ) (ω : Outcome K) : ℝ :=
  (if ω = allT K then p else 0) + (if ω = allF K then 1 - p else 0)

theorem comonoMu_expect (K : ℕ) (p : ℝ) (f : Outcome K → ℝ) :
    ∑ ω, comonoMu K p ω * f ω = p * f (allT K) + (1 - p) * f (allF K) := by
  simp only [comonoMu, add_mul, Finset.sum_add_distrib, sum_pointmass]

/-- The comonotone law (upper Fréchet bound attained). -/
def comonoLaw (K : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Law K where
  μ := comonoMu K p
  nonneg ω := by
    unfold comonoMu
    split_ifs <;> linarith
  total := by
    have h := comonoMu_expect K p (fun _ => 1)
    simp only [mul_one] at h
    rw [h]; ring

theorem comonoLaw_marg (K : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (j : Fin K) :
    (comonoLaw K p h0 h1).marg j = p := by
  show ∑ ω, comonoMu K p ω * ind (ω j) = p
  rw [comonoMu_expect]
  simp [allT, allF, ind]

theorem comonoLaw_joint {K : ℕ} (hK : 0 < K) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (comonoLaw K p h0 h1).joint = p := by
  show ∑ ω, comonoMu K p ω * jointInd ω = p
  rw [comonoMu_expect, jointInd_allT, jointInd_allF hK]
  ring

/-- Disjoint-failure mixture: each slot fails alone with probability `q`, all succeed
otherwise (lower Fréchet–Bonferroni bound attained). -/
def disjMu (K : ℕ) (q : ℝ) (ω : Outcome K) : ℝ :=
  (if ω = allT K then 1 - K * q else 0) + ∑ i : Fin K, (if ω = eFail i then q else 0)

theorem disjMu_expect (K : ℕ) (q : ℝ) (f : Outcome K → ℝ) :
    ∑ ω, disjMu K q ω * f ω = (1 - K * q) * f (allT K) + ∑ i : Fin K, q * f (eFail i) := by
  simp only [disjMu, add_mul, Finset.sum_add_distrib, Finset.sum_mul, sum_pointmass]
  rw [Finset.sum_comm]
  simp only [sum_pointmass]

/-- The disjoint-failure law, valid whenever `q ≥ 0` and `K q ≤ 1`. -/
def disjLaw (K : ℕ) (q : ℝ) (hq : 0 ≤ q) (hKq : K * q ≤ 1) : Law K where
  μ := disjMu K q
  nonneg ω := by
    unfold disjMu
    refine add_nonneg ?_ (Finset.sum_nonneg (fun i _ => ?_))
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  total := by
    have h := disjMu_expect K q (fun _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    rw [h]; ring

theorem disjLaw_marg (K : ℕ) (q : ℝ) (hq : 0 ≤ q) (hKq : K * q ≤ 1) (j : Fin K) :
    (disjLaw K q hq hKq).marg j = 1 - q := by
  show ∑ ω, disjMu K q ω * ind (ω j) = 1 - q
  rw [disjMu_expect, ← Finset.mul_sum, sum_ind_eFail, allT_apply, ind_true]
  ring

theorem disjLaw_joint (K : ℕ) (q : ℝ) (hq : 0 ≤ q) (hKq : K * q ≤ 1) :
    (disjLaw K q hq hKq).joint = 1 - K * q := by
  show ∑ ω, disjMu K q ω * jointInd ω = 1 - K * q
  rw [disjMu_expect, jointInd_allT]
  simp [jointInd_eFail]

/-- The independent law with constant per-position accuracy `p`. -/
def indepLaw (K : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Law K where
  μ := prodWeight (fun _ => p)
  nonneg := prodWeight_nonneg _ (fun _ => ⟨h0, h1⟩)
  total := prodWeight_total _

theorem indepLaw_marg (K : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (j : Fin K) :
    (indepLaw K p h0 h1).marg j = p :=
  indep_marginal (fun _ => p) j

theorem indepLaw_joint (K : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (indepLaw K p h0 h1).joint = p ^ K := by
  show ∑ ω, prodWeight (fun _ => p) ω * jointInd ω = p ^ K
  rw [indep_joint_eq_prod]
  simp

/-- **THEOREM B5 (per-position accuracy does not identify the joint rate).** With identical
per-position accuracy `p` on every slot, three laws realise the joint rates
`1 - K(1-p)` (disjoint failures), `p^K` (independence) and `p` (comonotone). Hence both
Fréchet bounds are sharp and the product formula is a modelling assumption, not a consequence. -/
theorem joint_not_identified (K : ℕ) (hK : 0 < K) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hdis : K * (1 - p) ≤ 1) :
    ∃ L₁ L₂ L₃ : Law K,
      (∀ j, L₁.marg j = p) ∧ (∀ j, L₂.marg j = p) ∧ (∀ j, L₃.marg j = p) ∧
      L₁.joint = 1 - K * (1 - p) ∧ L₂.joint = p ^ K ∧ L₃.joint = p := by
  have hq : 0 ≤ 1 - p := by linarith
  refine ⟨disjLaw K (1 - p) hq hdis, indepLaw K p h0 h1, comonoLaw K p h0 h1,
    fun j => ?_, fun j => indepLaw_marg K p h0 h1 j, fun j => comonoLaw_marg K p h0 h1 j,
    disjLaw_joint K (1 - p) hq hdis, indepLaw_joint K p h0 h1, comonoLaw_joint hK p h0 h1⟩
  rw [disjLaw_marg]
  ring

/-- **WITNESS B6 (`K ∈ {10, 25, 50}`, per-position accuracy `1 - 1/K`).** In each case the
joint rate can be exactly `0`, equals `(1-1/K)^K ∈ (0.34, 0.37)` under independence, and can be
as high as `1 - 1/K`. So the receipt's `joint = 0` at `K = 50` is compatible with 98 %
per-position accuracy. -/
theorem frechet_sharp_witness :
    (∃ L₁ L₂ L₃ : Law 10, (∀ j, L₁.marg j = 9 / 10) ∧ (∀ j, L₂.marg j = 9 / 10) ∧
      (∀ j, L₃.marg j = 9 / 10) ∧ L₁.joint = 0 ∧ L₂.joint = (9 / 10) ^ 10 ∧
      L₃.joint = 9 / 10) ∧
    (∃ L₁ L₂ L₃ : Law 25, (∀ j, L₁.marg j = 24 / 25) ∧ (∀ j, L₂.marg j = 24 / 25) ∧
      (∀ j, L₃.marg j = 24 / 25) ∧ L₁.joint = 0 ∧ L₂.joint = (24 / 25) ^ 25 ∧
      L₃.joint = 24 / 25) ∧
    (∃ L₁ L₂ L₃ : Law 50, (∀ j, L₁.marg j = 49 / 50) ∧ (∀ j, L₂.marg j = 49 / 50) ∧
      (∀ j, L₃.marg j = 49 / 50) ∧ L₁.joint = 0 ∧ L₂.joint = (49 / 50) ^ 50 ∧
      L₃.joint = 49 / 50) ∧
    (34 / 100 : ℝ) < (9 / 10) ^ 10 ∧ (36 / 100 : ℝ) < (24 / 25) ^ 25 ∧
    (36 / 100 : ℝ) < (49 / 50) ^ 50 ∧ ((49 : ℝ) / 50) ^ 50 < 37 / 100 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨L₁, L₂, L₃, h1, h2, h3, j1, j2, j3⟩ :=
      joint_not_identified 10 (by norm_num) (9 / 10) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨L₁, L₂, L₃, h1, h2, h3, by rw [j1]; norm_num, j2, j3⟩
  · obtain ⟨L₁, L₂, L₃, h1, h2, h3, j1, j2, j3⟩ :=
      joint_not_identified 25 (by norm_num) (24 / 25) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨L₁, L₂, L₃, h1, h2, h3, by rw [j1]; norm_num, j2, j3⟩
  · obtain ⟨L₁, L₂, L₃, h1, h2, h3, j1, j2, j3⟩ :=
      joint_not_identified 50 (by norm_num) (49 / 50) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨L₁, L₂, L₃, h1, h2, h3, by rw [j1]; norm_num, j2, j3⟩

end Dependence

/-! ## Part C — Exact monotone bounds relating `p` and `p^K` -/

section Monotone

/-- **THEOREM C1.** Independent joint accuracy is monotone in per-position accuracy. -/
theorem indep_joint_mono_p (K : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) : p ^ K ≤ q ^ K :=
  pow_le_pow_left₀ hp hpq K

/-- **THEOREM C2.** Independent joint accuracy is antitone in the number of slots. -/
theorem indep_joint_anti_K {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {K L : ℕ} (hKL : K ≤ L) :
    p ^ L ≤ p ^ K :=
  pow_le_pow_of_le_one h0 h1 hKL

/-- **THEOREM C3.** The independent joint rate sits inside the dependence-free Fréchet
interval: `1 - K(1-p) ≤ p^K ≤ p` (Bernoulli's inequality on the left). -/
theorem indep_joint_in_frechet (K : ℕ) (hK : K ≠ 0) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    1 - K * (1 - p) ≤ p ^ K ∧ p ^ K ≤ p := by
  constructor
  · have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ p - 1 by linarith) K
    have he : (1 : ℝ) + (p - 1) = p := by ring
    rw [he] at hb
    linarith
  · exact pow_le_of_le_one h0 h1 hK

/-- **THEOREM C4 (exact bar inversion).** For `K ≠ 0`, the independent joint bar `t^K` is met
iff per-position accuracy is at least `t`. -/
theorem joint_bar_iff (K : ℕ) (hK : K ≠ 0) {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    t ^ K ≤ p ^ K ↔ t ≤ p :=
  pow_le_pow_iff_left₀ ht hp hK

theorem bar_unreachable_of_le (K : ℕ) {p lo q : ℝ} (hp : 0 ≤ p) (hle : p ≤ lo)
    (hlo : lo ^ K < q) : p ^ K < q :=
  lt_of_le_of_lt (pow_le_pow_left₀ hp hle K) hlo

theorem bar_reached_of_ge (K : ℕ) {p hi q : ℝ} (hhi : 0 ≤ hi) (hge : hi ≤ p)
    (hq : q < hi ^ K) : q < p ^ K :=
  lt_of_lt_of_le hq (pow_le_pow_left₀ hhi hge K)

/-- **THEOREM C5 (threshold brackets, `K ∈ {10,25,50}`).** Four-decimal brackets of
`q^{1/K}` for `q = 0.8` (the 16/20 well-posed-row bar), `q = 0.9` at `K = 10, 25` and
`q = 0.95` at all three `K` (V5-C02 covered only `q = 0.9`, `K = 50`). -/
theorem joint_bar_brackets :
    ((9779 : ℝ) / 10000) ^ 10 < 8 / 10 ∧ (8 / 10 : ℝ) < (9780 / 10000) ^ 10 ∧
    ((9911 : ℝ) / 10000) ^ 25 < 8 / 10 ∧ (8 / 10 : ℝ) < (9912 / 10000) ^ 25 ∧
    ((9955 : ℝ) / 10000) ^ 50 < 8 / 10 ∧ (8 / 10 : ℝ) < (9956 / 10000) ^ 50 ∧
    ((9895 : ℝ) / 10000) ^ 10 < 9 / 10 ∧ (9 / 10 : ℝ) < (9896 / 10000) ^ 10 ∧
    ((9957 : ℝ) / 10000) ^ 25 < 9 / 10 ∧ (9 / 10 : ℝ) < (9958 / 10000) ^ 25 ∧
    ((9948 : ℝ) / 10000) ^ 10 < 95 / 100 ∧ (95 / 100 : ℝ) < (9949 / 10000) ^ 10 ∧
    ((9979 : ℝ) / 10000) ^ 25 < 95 / 100 ∧ (95 / 100 : ℝ) < (9980 / 10000) ^ 25 ∧
    ((9989 : ℝ) / 10000) ^ 50 < 95 / 100 ∧ (95 / 100 : ℝ) < (9990 / 10000) ^ 50 := by
  norm_num

/-- **THEOREM C6 (well-posed-row bar).** If rows are independent and each slot is solo-correct
independently with probability `s`, a row is well-posed (all `K` slots solo-correct) with
probability `s^K`; the expected count over 20 rows reaches 16 only if `s > 0.9955` at `K = 50`
(`> 0.9911` at `K = 25`, `> 0.9779` at `K = 10`). -/
theorem wellposed_rows_need_near_perfect_solo {s : ℝ} (hs : 0 ≤ s) :
    (s ≤ 9779 / 10000 → 20 * s ^ 10 < 16) ∧ (s ≤ 9911 / 10000 → 20 * s ^ 25 < 16) ∧
    (s ≤ 9955 / 10000 → 20 * s ^ 50 < 16) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := bar_unreachable_of_le 10 hs h (by norm_num : ((9779 : ℝ) / 10000) ^ 10 < 8 / 10)
    linarith
  · have := bar_unreachable_of_le 25 hs h (by norm_num : ((9911 : ℝ) / 10000) ^ 25 < 8 / 10)
    linarith
  · have := bar_unreachable_of_le 50 hs h (by norm_num : ((9955 : ℝ) / 10000) ^ 50 < 8 / 10)
    linarith

/-- **THEOREM C7 (what the receipt's `0/20` cells say about per-position accuracy).** Let
`U = 0.1685` (above the exact 97.5 % Clopper–Pearson bound for `0/20`, V5-C02 D2). If the
true joint rate is at most `U` then, under independence, per-position accuracy is below
`0.8369`, `0.9313`, `0.9651` at `K = 10, 25, 50`; with NO independence assumption it is at
most `1 - 0.8315/K`. -/
theorem receipt_zero_cells_per_position_caps {p : ℝ} :
    (p ^ 10 ≤ 1685 / 10000 → p < 8369 / 10000) ∧
    (p ^ 25 ≤ 1685 / 10000 → p < 9313 / 10000) ∧
    (p ^ 50 ≤ 1685 / 10000 → p < 9651 / 10000) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_contra hc
    have hc := not_lt.mp hc
    have := bar_reached_of_ge 10 (by norm_num) hc
      (by norm_num : (1685 / 10000 : ℝ) < (8369 / 10000) ^ 10)
    linarith
  · by_contra hc
    have hc := not_lt.mp hc
    have := bar_reached_of_ge 25 (by norm_num) hc
      (by norm_num : (1685 / 10000 : ℝ) < (9313 / 10000) ^ 25)
    linarith
  · by_contra hc
    have hc := not_lt.mp hc
    have := bar_reached_of_ge 50 (by norm_num) hc
      (by norm_num : (1685 / 10000 : ℝ) < (9651 / 10000) ^ 50)
    linarith

theorem receipt_zero_cells_dependence_free_caps {p : ℝ} :
    (∀ L : Law 10, (∀ j, L.marg j = p) → L.joint ≤ 1685 / 10000 → p ≤ 1 - 8315 / 100000) ∧
    (∀ L : Law 25, (∀ j, L.marg j = p) → L.joint ≤ 1685 / 10000 → p ≤ 1 - 8315 / 250000) ∧
    (∀ L : Law 50, (∀ j, L.marg j = p) → L.joint ≤ 1685 / 10000 → p ≤ 1 - 8315 / 500000) := by
  refine ⟨fun L hm hJ => ?_, fun L hm hJ => ?_, fun L hm hJ => ?_⟩
  · have := L.dependence_free_cap p _ hm (by norm_num) hJ
    norm_num at this ⊢; linarith
  · have := L.dependence_free_cap p _ hm (by norm_num) hJ
    norm_num at this ⊢; linarith
  · have := L.dependence_free_cap p _ hm (by norm_num) hJ
    norm_num at this ⊢; linarith

end Monotone

/-! ## Part D — Finite-sample endpoints: Wilson score sets and Clopper–Pearson brackets -/

section Endpoints

/-- Wilson score statistic: `p` is inside the Wilson set for `x` successes in `n` trials at
critical value `z` (with `z2 = z²`) iff `wilsonF n x z2 p ≤ 0`. -/
def wilsonF (n x z2 p : ℝ) : ℝ := (x - n * p) ^ 2 - z2 * n * p * (1 - p)

def wilsonAccept (n x z2 p : ℝ) : Prop := wilsonF n x z2 p ≤ 0

/-- `z = 1.96`, `z² = 3.8416 = 2401/625`. -/
noncomputable def z2_95 : ℝ := 2401 / 625

/-- **THEOREM D1 (exact Wilson set for zero successes).** For `n, z² > 0` and `p ≥ 0`,
`p` is Wilson-accepted for `0/n` iff `p ≤ z²/(n+z²)`. -/
theorem wilson_zero_exact {n z2 p : ℝ} (hn : 0 < n) (hz : 0 < z2) (hp : 0 ≤ p) :
    wilsonAccept n 0 z2 p ↔ p ≤ z2 / (n + z2) := by
  have hf : wilsonF n 0 z2 p = n * p * ((n + z2) * p - z2) := by unfold wilsonF; ring
  unfold wilsonAccept
  rw [hf, le_div_iff₀ (by linarith)]
  constructor
  · intro h
    rcases hp.lt_or_eq with hp' | hp'
    · have hnp : 0 < n * p := mul_pos hn hp'
      have hneg : (n + z2) * p - z2 ≤ 0 := by
        by_contra hc
        have hc := not_le.mp hc
        have := mul_pos hnp hc
        linarith
      linarith
    · rw [← hp']
      linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- Wilson upper endpoints of `0/20` and `0/200` at 95 %, exactly. -/
theorem wilson_zero_receipt_cells :
    z2_95 / (20 + z2_95) = 2401 / 14901 ∧ z2_95 / (200 + z2_95) = 2401 / 127401 ∧
    (1611 / 10000 : ℝ) < 2401 / 14901 ∧ (2401 / 14901 : ℝ) < 1612 / 10000 ∧
    (188 / 10000 : ℝ) < 2401 / 127401 ∧ (2401 / 127401 : ℝ) < 189 / 10000 := by
  unfold z2_95
  norm_num

/-- Left-exclusion certificate: left of the vertex the Wilson quadratic decreases, so
positivity at `a` propagates to every `p ≤ a`. -/
theorem wilson_excl_left {n x z2 a p : ℝ} (hA : 0 ≤ n ^ 2 + z2 * n)
    (hv : 2 * (n ^ 2 + z2 * n) * a ≤ 2 * x * n + z2 * n) (hfa : 0 < wilsonF n x z2 a)
    (hp : p ≤ a) : 0 < wilsonF n x z2 p := by
  have hexp : wilsonF n x z2 p - wilsonF n x z2 a
      = (p - a) * ((n ^ 2 + z2 * n) * (p + a) - (2 * x * n + z2 * n)) := by
    unfold wilsonF; ring
  have h1 : p - a ≤ 0 := by linarith
  have hm : (n ^ 2 + z2 * n) * (p + a) ≤ (n ^ 2 + z2 * n) * (a + a) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  have h2 : (n ^ 2 + z2 * n) * (p + a) - (2 * x * n + z2 * n) ≤ 0 := by nlinarith
  have h3 : 0 ≤ (p - a) * ((n ^ 2 + z2 * n) * (p + a) - (2 * x * n + z2 * n)) := by
    nlinarith
  linarith

/-- Right-exclusion certificate (mirror of `wilson_excl_left`). -/
theorem wilson_excl_right {n x z2 b p : ℝ} (hA : 0 ≤ n ^ 2 + z2 * n)
    (hv : 2 * x * n + z2 * n ≤ 2 * (n ^ 2 + z2 * n) * b) (hfb : 0 < wilsonF n x z2 b)
    (hp : b ≤ p) : 0 < wilsonF n x z2 p := by
  have hexp : wilsonF n x z2 p - wilsonF n x z2 b
      = (p - b) * ((n ^ 2 + z2 * n) * (p + b) - (2 * x * n + z2 * n)) := by
    unfold wilsonF; ring
  have h1 : 0 ≤ p - b := by linarith
  have hm : (n ^ 2 + z2 * n) * (b + b) ≤ (n ^ 2 + z2 * n) * (p + b) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  have h2 : 0 ≤ (n ^ 2 + z2 * n) * (p + b) - (2 * x * n + z2 * n) := by nlinarith
  have h3 : 0 ≤ (p - b) * ((n ^ 2 + z2 * n) * (p + b) - (2 * x * n + z2 * n)) :=
    mul_nonneg h1 h2
  linarith

/-- **THEOREM D2 (Wilson set containment from four finite certificates).** -/
theorem wilson_within {n x z2 a b : ℝ} (hA : 0 ≤ n ^ 2 + z2 * n)
    (hva : 2 * (n ^ 2 + z2 * n) * a ≤ 2 * x * n + z2 * n)
    (hvb : 2 * x * n + z2 * n ≤ 2 * (n ^ 2 + z2 * n) * b)
    (hfa : 0 < wilsonF n x z2 a) (hfb : 0 < wilsonF n x z2 b) :
    ∀ p, wilsonAccept n x z2 p → a < p ∧ p < b := by
  intro p hp
  unfold wilsonAccept at hp
  constructor
  · by_contra h
    have h := not_lt.mp h
    have := wilson_excl_left hA hva hfa h
    linarith
  · by_contra h
    have h := not_lt.mp h
    have := wilson_excl_right hA hvb hfb h
    linarith

/-- Binomial CDF `P(X ≤ x)` for `X ~ Bin(n, p)`. -/
def binomCDF (n x : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (x + 1), (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)

/-- **THEOREM D3 (Clopper–Pearson brackets for the receipt's nonzero `K = 2` cells and for the
protocol's `n = 200`).** At one-sided level `0.025`:
* `3/20` (Qwen base, `K = 2`): upper endpoint in `(0.3789, 0.3790)`, lower in `(0.0320, 0.0321)`;
* `1/20` (Llama base, `K = 2`): upper endpoint in `(0.2487, 0.2488)`;
* `0/200`: upper endpoint in `(0.0182, 0.0183)`.
Each bracket states that the outer point is rejected and the inner point is not. -/
theorem clopper_pearson_brackets :
    binomCDF 20 3 (3790 / 10000) < 1 / 40 ∧ 1 / 40 < binomCDF 20 3 (3789 / 10000) ∧
    1 - binomCDF 20 2 (320 / 10000) < 1 / 40 ∧ 1 / 40 < 1 - binomCDF 20 2 (321 / 10000) ∧
    binomCDF 20 1 (2488 / 10000) < 1 / 40 ∧ 1 / 40 < binomCDF 20 1 (2487 / 10000) ∧
    (1 - (183 : ℝ) / 10000) ^ 200 < 1 / 40 ∧ (1 / 40 : ℝ) < (1 - 182 / 10000) ^ 200 := by
  have c1 : Nat.choose 20 1 = 20 := by decide
  have c2 : Nat.choose 20 2 = 190 := by decide
  have c3 : Nat.choose 20 3 = 1140 := by decide
  simp only [binomCDF, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    c1, c2, c3]
  norm_num

end Endpoints

/-! ## Part E — Forensics of the live receipt -/

section Forensics

/-- **THEOREM E1 (implied per-position accuracy at `K = 2`).** Under independence, the
`K = 2` CP brackets give Qwen base per-position accuracy in `(0.1788, 0.6157)` and Llama base
below `0.4989`. -/
theorem receipt_K2_implied_per_position {p : ℝ} (hp : 0 ≤ p) :
    (p ^ 2 ≤ 3790 / 10000 → p < 6157 / 10000) ∧
    (320 / 10000 ≤ p ^ 2 → 1788 / 10000 < p) ∧
    (p ^ 2 ≤ 2488 / 10000 → p < 4989 / 10000) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_contra hc; have hc := not_lt.mp hc; nlinarith
  · by_contra hc; have hc := not_lt.mp hc; nlinarith
  · by_contra hc; have hc := not_lt.mp hc; nlinarith

/-- **THEOREM E2 (the zeros are predicted by the product law).** If per-position accuracy is at
most `0.6157` (the Qwen `K = 2` upper bracket), then for every `K ≥ 10` an independent
`0/20` outcome has probability above `0.85`, with zero interference anywhere. -/
theorem receipt_zeros_predicted_by_product {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 6157 / 10000)
    {K : ℕ} (hK : 10 ≤ K) : (85 : ℝ) / 100 < (1 - p ^ K) ^ 20 := by
  have h1 : p ≤ 1 := by linarith
  have hK10 : p ^ K ≤ p ^ 10 := indep_joint_anti_K h0 h1 hK
  have h10 : p ^ 10 ≤ (6157 / 10000) ^ 10 := pow_le_pow_left₀ h0 hp 10
  have hc : (0 : ℝ) ≤ 1 - (6157 / 10000) ^ 10 := by norm_num
  have hmono : (1 - (6157 / 10000 : ℝ) ^ 10) ^ 20 ≤ (1 - p ^ K) ^ 20 :=
    pow_le_pow_left₀ hc (by linarith) 20
  have hnum : (85 : ℝ) / 100 < (1 - (6157 / 10000) ^ 10) ^ 20 := by norm_num
  linarith

/-- Binomial probability mass. -/
def binomPMF (n k : ℕ) (q : ℝ) : ℝ := (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)

theorem binomPMF_nonneg (n k : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ binomPMF n k q := by
  unfold binomPMF
  have : 0 ≤ 1 - q := by linarith
  positivity

theorem binomPMF_total (n : ℕ) (q : ℝ) : ∑ k ∈ Finset.range (n + 1), binomPMF n k q = 1 := by
  have h := add_pow q (1 - q) n
  have he : q + (1 - q) = 1 := by ring
  rw [he, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold binomPMF
  ring

/-- Probability that a decision rule `d` on the observed joint count fires. -/
def testFires (n : ℕ) (d : ℕ → Bool) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), if d k then binomPMF n k q else 0

/-- **THEOREM E3 (joint-count test dichotomy).** Any rule that fires on a zero joint count
fires with probability at least `(1-q)^n`; any rule that does not fire on zero fires with
probability at most `1 - (1-q)^n`. -/
theorem joint_count_test_dichotomy (n : ℕ) (d : ℕ → Bool) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (d 0 = true → (1 - q) ^ n ≤ testFires n d q) ∧
    (d 0 = false → testFires n d q ≤ 1 - (1 - q) ^ n) := by
  have hpmf0 : binomPMF n 0 q = (1 - q) ^ n := by simp [binomPMF]
  have hsplit : testFires n d q
      = ∑ k ∈ Finset.range n, (if d (k + 1) then binomPMF n (k + 1) q else 0)
        + (if d 0 then binomPMF n 0 q else 0) := by
    unfold testFires
    rw [Finset.sum_range_succ']
  have htot := binomPMF_total n q
  rw [Finset.sum_range_succ'] at htot
  have hrest : ∑ k ∈ Finset.range n, (if d (k + 1) then binomPMF n (k + 1) q else 0)
      ≤ ∑ k ∈ Finset.range n, binomPMF n (k + 1) q := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    split_ifs
    · exact le_rfl
    · exact binomPMF_nonneg _ _ h0 h1
  have hrest0 : 0 ≤ ∑ k ∈ Finset.range n, (if d (k + 1) then binomPMF n (k + 1) q else 0) := by
    refine Finset.sum_nonneg (fun k _ => ?_)
    split_ifs
    · exact binomPMF_nonneg _ _ h0 h1
    · exact le_rfl
  constructor
  · intro hd
    rw [hsplit, show (if d 0 then binomPMF n 0 q else 0) = binomPMF n 0 q by simp [hd], hpmf0]
    linarith
  · intro hd
    rw [hsplit, show (if d 0 then binomPMF n 0 q else 0) = 0 by simp [hd], add_zero]
    rw [hpmf0] at htot
    linarith

/-- **THEOREM E4 (the receipt's joint statistic cannot attribute interference).** At `K = 10`
with `n = 20`, compare no interference (composed = solo per-position accuracy `0.6`) with a
true 10 pp interference (composed `0.5`). Every rule on the joint count either fires with
probability `> 0.88` under NO interference, or fires with probability `< 0.02` under the
10 pp interference. -/
theorem receipt_joint_test_powerless (d : ℕ → Bool) :
    (d 0 = true → (88 : ℝ) / 100 < testFires 20 d ((6 / 10) ^ 10)) ∧
    (d 0 = false → testFires 20 d ((5 / 10) ^ 10) < (2 : ℝ) / 100) := by
  have hq1 : (0 : ℝ) ≤ (6 / 10) ^ 10 := by positivity
  have hq1' : ((6 : ℝ) / 10) ^ 10 ≤ 1 := by norm_num
  have hq2 : (0 : ℝ) ≤ (5 / 10) ^ 10 := by positivity
  have hq2' : ((5 : ℝ) / 10) ^ 10 ≤ 1 := by norm_num
  constructor
  · intro hd
    have h := (joint_count_test_dichotomy 20 d hq1 hq1').1 hd
    have hn : (88 : ℝ) / 100 < (1 - (6 / 10) ^ 10) ^ 20 := by norm_num
    linarith
  · intro hd
    have h := (joint_count_test_dichotomy 20 d hq2 hq2').2 hd
    have hn : 1 - (1 - ((5 : ℝ) / 10) ^ 10) ^ 20 < 2 / 100 := by norm_num
    linarith

end Forensics

/-! ## Part F — The re-posed per-position attribution protocol -/

section Protocol

/-- **Pre-registered attribution rule.** With `n` i.i.d. designated-slot trials per arm,
`xs` solo and `xc` composed successes, interference is attributed iff every Wilson-accepted
composed rate lies below `cut`, every Wilson-accepted solo rate lies above `cut`, and the
observed drop is at least 10 pp. -/
def attributesInterference (n xs xc z2 cut : ℝ) : Prop :=
  (∀ p, wilsonAccept n xc z2 p → p < cut) ∧ (∀ p, wilsonAccept n xs z2 p → cut < p) ∧
    n ≤ 10 * (xs - xc)

/-- **THEOREM F1 (soundness).** If the rule fires, every rate consistent with the composed arm
is strictly below every rate consistent with the solo arm. -/
theorem attribution_sound {n xs xc z2 cut : ℝ} (h : attributesInterference n xs xc z2 cut) :
    ∀ pc ps, wilsonAccept n xc z2 pc → wilsonAccept n xs z2 ps → pc < ps :=
  fun pc ps hc hs => lt_trans (h.1 pc hc) (h.2.1 ps hs)

/-- **THEOREM F2 (refusal on overlap).** A rate accepted by both arms blocks attribution at
every cut point. -/
theorem not_attributed_of_common {n xs xc z2 c : ℝ} (hc : wilsonAccept n xc z2 c)
    (hs : wilsonAccept n xs z2 c) : ∀ cut, ¬ attributesInterference n xs xc z2 cut :=
  fun _ h => lt_irrefl c (attribution_sound h c c hc hs)

/-- **WITNESS F3 (positive breakthrough, exactly on the bar).** `n = 200`, solo `180/200`,
composed `160/200`: a drop of exactly 10 pp, Wilson sets inside `(0.73, 0.85)` and
`(0.85, 0.94)`; the rule fires at `cut = 0.85`. -/
theorem kill_bar_positive_witness : attributesInterference 200 180 160 z2_95 (85 / 100) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, by norm_num⟩
  · have h := wilson_within (n := 200) (x := 160) (z2 := z2_95) (a := 73 / 100) (b := 85 / 100)
      (by unfold z2_95; norm_num) (by unfold z2_95; norm_num) (by unfold z2_95; norm_num)
      (by unfold wilsonF z2_95; norm_num) (by unfold wilsonF z2_95; norm_num) p hp
    exact h.2
  · have h := wilson_within (n := 200) (x := 180) (z2 := z2_95) (a := 85 / 100) (b := 94 / 100)
      (by unfold z2_95; norm_num) (by unfold z2_95; norm_num) (by unfold z2_95; norm_num)
      (by unfold wilsonF z2_95; norm_num) (by unfold wilsonF z2_95; norm_num) p hp
    exact h.1

/-- **WITNESS F4 (negative controls / sharpness).** The rule refuses
(i) a 5 pp drop at `n = 200` (`180` vs `170`; common rate `0.87`);
(ii) a 10 pp drop in the mid range at `n = 200` (`120` vs `100`; common rate `0.55`);
(iii) a 10 pp drop at `n = 20` (`18` vs `16`; common rate `0.80`). -/
theorem kill_bar_negative_controls :
    (∀ cut, ¬ attributesInterference 200 180 170 z2_95 cut) ∧
    (∀ cut, ¬ attributesInterference 200 120 100 z2_95 cut) ∧
    (∀ cut, ¬ attributesInterference 20 18 16 z2_95 cut) := by
  refine ⟨not_attributed_of_common (c := 87 / 100) ?_ ?_,
    not_attributed_of_common (c := 55 / 100) ?_ ?_,
    not_attributed_of_common (c := 8 / 10) ?_ ?_⟩ <;>
  · unfold wilsonAccept wilsonF z2_95; norm_num

/-- **WITNESS F5 (non-vacuity of the whole module on one non-degenerate instance).**
Simultaneously: (a) zero-interference metric collapse — an independent `K = 10` law with 90 %
per-position accuracy has joint rate `0.9^10 < 0.35`; (b) the dependence-free extreme — a
`K = 50` law with 98 % per-position accuracy has joint rate exactly `0`; (c) the re-posed rule
fires on a genuine 10 pp drop at `n = 200`; (d) it refuses a 5 pp drop at `n = 200`;
(e) any joint-count rule at `K = 10`, `n = 20` is near-useless. -/
theorem m07_realizability_witness :
    (∃ L : Law 10, (∀ j, L.marg j = 9 / 10) ∧ L.joint = (9 / 10) ^ 10 ∧
        L.joint < 35 / 100) ∧
    (∃ L : Law 50, (∀ j, L.marg j = 49 / 50) ∧ L.joint = 0) ∧
    attributesInterference 200 180 160 z2_95 (85 / 100) ∧
    (∀ cut, ¬ attributesInterference 200 180 170 z2_95 cut) ∧
    (∀ d : ℕ → Bool, (d 0 = true → (88 : ℝ) / 100 < testFires 20 d ((6 / 10) ^ 10)) ∧
        (d 0 = false → testFires 20 d ((5 / 10) ^ 10) < (2 : ℝ) / 100)) := by
  refine ⟨⟨indepLaw 10 (9 / 10) (by norm_num) (by norm_num),
      fun j => indepLaw_marg _ _ _ _ j, indepLaw_joint _ _ _ _, ?_⟩, ?_,
    kill_bar_positive_witness, kill_bar_negative_controls.1, receipt_joint_test_powerless⟩
  · rw [indepLaw_joint]; norm_num
  · obtain ⟨L₁, -, -, h1, -, -, j1, -, -⟩ :=
      joint_not_identified 50 (by norm_num) (49 / 50) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨L₁, h1, by rw [j1]; norm_num⟩

end Protocol

end JubileeV5.M07

#print axioms JubileeV5.M07.prodWeight_total
#print axioms JubileeV5.M07.indep_joint_eq_prod
#print axioms JubileeV5.M07.indep_marginal
#print axioms JubileeV5.M07.joint_eq_prod_marginals
#print axioms JubileeV5.M07.Law.joint_le_marg
#print axioms JubileeV5.M07.Law.bonferroni
#print axioms JubileeV5.M07.Law.frechet_identical
#print axioms JubileeV5.M07.Law.dependence_free_cap
#print axioms JubileeV5.M07.joint_not_identified
#print axioms JubileeV5.M07.frechet_sharp_witness
#print axioms JubileeV5.M07.indep_joint_in_frechet
#print axioms JubileeV5.M07.joint_bar_iff
#print axioms JubileeV5.M07.joint_bar_brackets
#print axioms JubileeV5.M07.wellposed_rows_need_near_perfect_solo
#print axioms JubileeV5.M07.receipt_zero_cells_per_position_caps
#print axioms JubileeV5.M07.receipt_zero_cells_dependence_free_caps
#print axioms JubileeV5.M07.wilson_zero_exact
#print axioms JubileeV5.M07.wilson_zero_receipt_cells
#print axioms JubileeV5.M07.wilson_within
#print axioms JubileeV5.M07.clopper_pearson_brackets
#print axioms JubileeV5.M07.receipt_K2_implied_per_position
#print axioms JubileeV5.M07.receipt_zeros_predicted_by_product
#print axioms JubileeV5.M07.joint_count_test_dichotomy
#print axioms JubileeV5.M07.receipt_joint_test_powerless
#print axioms JubileeV5.M07.attribution_sound
#print axioms JubileeV5.M07.kill_bar_positive_witness
#print axioms JubileeV5.M07.kill_bar_negative_controls
#print axioms JubileeV5.M07.m07_realizability_witness
