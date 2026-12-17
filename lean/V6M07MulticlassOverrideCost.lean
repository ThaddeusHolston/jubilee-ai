import Mathlib

/-!
# V6-M07 — Wall 2 Stage-2: Exact Multiclass Water-Filling Override Cost

Lean 4.36.0 + Mathlib, compiled with `-DwarningAsError=true`.
Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `implemented_by`.

Stage-1 (`V6-C02`, `flip_cost_isLeast`) proved the PAIRWISE override energy: making class `c` beat ONE
rival `w` by margin `γ` costs exactly `(z_w − z_c + γ)²/2`. Its dossier (§7.5) left the true multiclass
cost (beat EVERY rival) open and only noted a sandwich. This module closes it, `Upper == Lower`.

Setting. Logits `z : ι → ℝ`, target `c`, margin `γ`, rival deficits `a_i = z_i − z_c + γ` (`i ≠ c`).
A shift `d` is feasible iff `z_i + d_i + γ ≤ z_c + d_c` for every `i ≠ c`. Energy `‖d‖² = ∑ d_i²`.

* Water level `τ`: the unique solution of `τ = ∑_{i≠c} (a_i − τ)₊` (`IsLevel`, `level_exists`,
  `level_unique`). Closed forms: `τ·(|A|+1) = ∑_{i∈A} a_i` on the active set `A = {i : a_i > τ}`
  (`level_closed_form`) and `τ = max_{S ⊆ rivals} (∑_S a_i)/(|S|+1)` (`level_isGreatest_mean`).
* **Main theorem** `multiclass_override_cost_isLeast`:
  `IsLeast {‖d‖² : d feasible} (τ² + ∑_{i≠c} (a_i − τ)₊²)`, attained by the water-filling shift
  `d_c = τ`, `d_i = −(a_i − τ)₊`, which is the UNIQUE minimiser (`projection_unique`), via an exact
  Pythagorean gap `‖d‖² ≥ ‖d*‖² + ‖d − d*‖²` (`projection_pythagoras`).
  Equivalent value `∑_{i≠c} a_i (a_i − τ)₊` (`wfObj_level_weighted`).
* **Reduction + sharp converse** `one_active_rival_iff`: the multiclass cost equals the Stage-1 pairwise
  value `(m+γ)²/2` (`m = z_w − z_c`) **iff** every other rival has deficit `≤ (m+γ)/2`.
* Sandwich `(m+γ)²/2 ≤ cost ≤ (m+γ)²` over the top rival (`sandwich_bounds`), both sides strict on a
  witness, so neither Stage-1 bound is the answer (`witness_three_rivals`).
* `k!` order invariance: relabelling rivals leaves the cost set unchanged (`costSet_perm_invariant`).
-/

set_option autoImplicit false

namespace JubileeV6.M07

open Finset

section Core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared logit energy `‖d‖²`. -/
def energy (d : ι → ℝ) : ℝ := ∑ i, d i ^ 2

/-- Rival deficit `a_i = z_i − z_c + γ`. -/
def deficit (z : ι → ℝ) (c : ι) (γ : ℝ) (i : ι) : ℝ := z i - z c + γ

/-- `d` makes `c` beat every rival by margin `γ`. -/
def Feasible (z : ι → ℝ) (c : ι) (γ : ℝ) (d : ι → ℝ) : Prop :=
  ∀ i, i ≠ c → z i + d i + γ ≤ z c + d c

/-- The set of achievable override energies. -/
def costSet (z : ι → ℝ) (c : ι) (γ : ℝ) : Set ℝ :=
  {e | ∃ d, Feasible z c γ d ∧ energy d = e}

/-- Water excess above level `t`: `∑_{i≠c} (a_i − t)₊`. -/
def waterExcess (z : ι → ℝ) (c : ι) (γ t : ℝ) : ℝ :=
  ∑ i ∈ univ.erase c, max (deficit z c γ i - t) 0

/-- `τ` is a water level: `τ = ∑_{i≠c} (a_i − τ)₊`. -/
def IsLevel (z : ι → ℝ) (c : ι) (γ τ : ℝ) : Prop := τ = waterExcess z c γ τ

/-- One-dimensional water-filling objective `t² + ∑_{i≠c} (a_i − t)₊²`. -/
def wfObj (z : ι → ℝ) (c : ι) (γ t : ℝ) : ℝ :=
  t ^ 2 + ∑ i ∈ univ.erase c, max (deficit z c γ i - t) 0 ^ 2

/-- Water-filling shift at level `τ`: raise `c` by `τ`, lower each rival by `(a_i − τ)₊`. -/
def wfShift (z : ι → ℝ) (c : ι) (γ τ : ℝ) : ι → ℝ :=
  fun i => if i = c then τ else -max (deficit z c γ i - τ) 0

/-- Active rivals at level `τ`. -/
noncomputable def activeSet (z : ι → ℝ) (c : ι) (γ τ : ℝ) : Finset ι :=
  (univ.erase c).filter (fun i => τ < deficit z c γ i)

omit [DecidableEq ι] in
theorem energy_nonneg (d : ι → ℝ) : 0 ≤ energy d :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (d i))

omit [Fintype ι] in
theorem wfShift_self (z : ι → ℝ) (c : ι) (γ τ : ℝ) : wfShift z c γ τ c = τ := by
  simp [wfShift]

omit [Fintype ι] in
theorem wfShift_ne (z : ι → ℝ) (c : ι) (γ τ : ℝ) {i : ι} (h : i ≠ c) :
    wfShift z c γ τ i = -max (deficit z c γ i - τ) 0 := by
  simp [wfShift, h]

theorem sum_erase_univ (f : ι → ℝ) (c : ι) :
    ∑ i ∈ univ.erase c, f i = ∑ i, f i - f c :=
  Finset.sum_erase_eq_sub (Finset.mem_univ c)

theorem energy_split_two (c w : ι) (hwc : w ≠ c) (d : ι → ℝ) :
    energy d = d c ^ 2 + (d w ^ 2 + ∑ j ∈ (univ.erase c).erase w, d j ^ 2) := by
  unfold energy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hwc, Finset.mem_univ w⟩)]

/-! ## Part I — attainment, exact Pythagorean gap, `IsLeast` -/

omit [Fintype ι] in
/-- **M07-1a.** The water-filling shift is feasible at every level candidate. -/
theorem wfShift_feasible (z : ι → ℝ) (c : ι) (γ τ : ℝ) : Feasible z c γ (wfShift z c γ τ) := by
  intro i hi
  rw [wfShift_ne z c γ τ hi, wfShift_self]
  have h := le_max_left (deficit z c γ i - τ) 0
  unfold deficit at h ⊢
  linarith

/-- **M07-1b.** Its energy is the water-filling objective. -/
theorem wfShift_energy (z : ι → ℝ) (c : ι) (γ τ : ℝ) :
    energy (wfShift z c γ τ) = wfObj z c γ τ := by
  unfold energy wfObj
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), wfShift_self]
  congr 1
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [wfShift_ne z c γ τ (Finset.ne_of_mem_erase hi)]
  ring

/-- **M07-2a.** Variational inequality: `⟨d*, d − d*⟩ ≥ 0` for every feasible `d`. -/
theorem inner_gap_nonneg (z : ι → ℝ) (c : ι) (γ τ : ℝ) (d : ι → ℝ)
    (hτ : IsLevel z c γ τ) (hd : Feasible z c γ d) :
    0 ≤ ∑ i, wfShift z c γ τ i * (d i - wfShift z c γ τ i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), wfShift_self]
  have h1 : τ * (d c - τ) =
      ∑ i ∈ univ.erase c, max (deficit z c γ i - τ) 0 * (d c - τ) := by
    rw [← Finset.sum_mul]
    exact congrArg (· * (d c - τ)) hτ
  have hrest : ∑ i ∈ univ.erase c, wfShift z c γ τ i * (d i - wfShift z c γ τ i) =
      ∑ i ∈ univ.erase c,
        -max (deficit z c γ i - τ) 0 * (d i + max (deficit z c γ i - τ) 0) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [wfShift_ne z c γ τ (Finset.ne_of_mem_erase hi)]
    ring
  rw [h1, hrest, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg (fun i hi => ?_)
  have hfi := hd i (Finset.ne_of_mem_erase hi)
  rcases le_total (deficit z c γ i - τ) 0 with h | h
  · rw [max_eq_right h]
    simp
  · rw [max_eq_left h]
    have key : 0 ≤ (deficit z c γ i - τ) * (z c + d c - (z i + d i + γ)) :=
      mul_nonneg h (by linarith)
    have e : (deficit z c γ i - τ) * (d c - τ) +
        -(deficit z c γ i - τ) * (d i + (deficit z c γ i - τ)) =
        (deficit z c γ i - τ) * (z c + d c - (z i + d i + γ)) := by
      unfold deficit; ring
    linarith

/-- **M07-2 (exact Pythagorean gap).** `‖d*‖² + ‖d − d*‖² ≤ ‖d‖²` for every feasible `d`. -/
theorem projection_pythagoras (z : ι → ℝ) (c : ι) (γ τ : ℝ) (d : ι → ℝ)
    (hτ : IsLevel z c γ τ) (hd : Feasible z c γ d) :
    energy (wfShift z c γ τ) + ∑ i, (d i - wfShift z c γ τ i) ^ 2 ≤ energy d := by
  have hg := inner_gap_nonneg z c γ τ d hτ hd
  have e : energy d = energy (wfShift z c γ τ) + ∑ i, (d i - wfShift z c γ τ i) ^ 2 +
      2 * ∑ i, wfShift z c γ τ i * (d i - wfShift z c γ τ i) := by
    unfold energy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  linarith

/-- **M07-3 (LOWER side).** Every feasible shift costs at least the water-filling value. -/
theorem multiclass_cost_lower (z : ι → ℝ) (c : ι) (γ τ : ℝ) (d : ι → ℝ)
    (hτ : IsLevel z c γ τ) (hd : Feasible z c γ d) : wfObj z c γ τ ≤ energy d := by
  have h := projection_pythagoras z c γ τ d hτ hd
  have h0 : 0 ≤ ∑ i, (d i - wfShift z c γ τ i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [wfShift_energy] at h
  linarith

/-- **M07-4 (MAIN, `Upper == Lower`).** The exact multiclass override energy is the water-filling
value `τ² + ∑_{i≠c} (a_i − τ)₊²`. -/
theorem multiclass_override_cost_isLeast (z : ι → ℝ) (c : ι) (γ τ : ℝ) (hτ : IsLevel z c γ τ) :
    IsLeast (costSet z c γ) (wfObj z c γ τ) := by
  refine ⟨⟨wfShift z c γ τ, wfShift_feasible z c γ τ, wfShift_energy z c γ τ⟩, ?_⟩
  rintro e ⟨d, hd, rfl⟩
  exact multiclass_cost_lower z c γ τ d hτ hd

/-- **M07-5 (uniqueness of the minimiser).** Any feasible shift achieving the minimum IS `d*`. -/
theorem projection_unique (z : ι → ℝ) (c : ι) (γ τ : ℝ) (d : ι → ℝ)
    (hτ : IsLevel z c γ τ) (hd : Feasible z c γ d) (he : energy d = wfObj z c γ τ) :
    d = wfShift z c γ τ := by
  have h := projection_pythagoras z c γ τ d hτ hd
  rw [wfShift_energy, he] at h
  have hz : ∑ i, (d i - wfShift z c γ τ i) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (d i - wfShift z c γ τ i))).1 hz
  funext i
  have hi := hall i (Finset.mem_univ i)
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hi)

/-! ## Part II — the water level: existence, uniqueness, closed forms -/

theorem waterExcess_antitone (z : ι → ℝ) (c : ι) (γ : ℝ) {s t : ℝ} (h : s ≤ t) :
    waterExcess z c γ t ≤ waterExcess z c γ s :=
  Finset.sum_le_sum (fun _ _ => max_le_max (by linarith) le_rfl)

theorem waterExcess_nonneg (z : ι → ℝ) (c : ι) (γ t : ℝ) : 0 ≤ waterExcess z c γ t :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

theorem waterExcess_continuous (z : ι → ℝ) (c : ι) (γ : ℝ) :
    Continuous (fun t => waterExcess z c γ t) := by
  unfold waterExcess
  exact continuous_finsetSum _ (fun _ _ => (continuous_const.sub continuous_id).max continuous_const)

/-- **M07-6a (existence).** A nonnegative water level always exists (intermediate value theorem). -/
theorem level_exists (z : ι → ℝ) (c : ι) (γ : ℝ) : ∃ τ, IsLevel z c γ τ ∧ 0 ≤ τ := by
  have hM0 : 0 ≤ waterExcess z c γ 0 := waterExcess_nonneg z c γ 0
  have hcont : Continuous (fun t => t - waterExcess z c γ t) :=
    continuous_id.sub (waterExcess_continuous z c γ)
  have hlo : (0 : ℝ) - waterExcess z c γ 0 ≤ 0 := by linarith
  have hhi : 0 ≤ waterExcess z c γ 0 - waterExcess z c γ (waterExcess z c γ 0) := by
    have := waterExcess_antitone z c γ hM0
    linarith
  obtain ⟨τ, hτI, hτ⟩ := intermediate_value_Icc (f := fun t => t - waterExcess z c γ t)
    hM0 hcont.continuousOn ⟨hlo, hhi⟩
  have hτ' : τ - waterExcess z c γ τ = 0 := hτ
  refine ⟨τ, ?_, hτI.1⟩
  unfold IsLevel
  linarith

/-- **M07-6b (uniqueness).** The water level is unique. -/
theorem level_unique (z : ι → ℝ) (c : ι) (γ : ℝ) {τ₁ τ₂ : ℝ}
    (h1 : IsLevel z c γ τ₁) (h2 : IsLevel z c γ τ₂) : τ₁ = τ₂ := by
  unfold IsLevel at h1 h2
  rcases le_total τ₁ τ₂ with h | h
  · have := waterExcess_antitone z c γ h
    linarith
  · have := waterExcess_antitone z c γ h
    linarith

/-- **M07-6 (unconditional exact cost).** -/
theorem multiclass_override_cost_exists (z : ι → ℝ) (c : ι) (γ : ℝ) :
    ∃ τ, 0 ≤ τ ∧ IsLevel z c γ τ ∧ IsLeast (costSet z c γ) (wfObj z c γ τ) := by
  obtain ⟨τ, hτ, h0⟩ := level_exists z c γ
  exact ⟨τ, h0, hτ, multiclass_override_cost_isLeast z c γ τ hτ⟩

/-- **M07-7a (active-set closed form).** `τ·(|A|+1) = ∑_{i∈A} a_i`. -/
theorem level_closed_form (z : ι → ℝ) (c : ι) (γ τ : ℝ) (hτ : IsLevel z c γ τ) :
    τ * ((activeSet z c γ τ).card + 1) = ∑ i ∈ activeSet z c γ τ, deficit z c γ i := by
  have hsum : waterExcess z c γ τ = ∑ i ∈ activeSet z c γ τ, (deficit z c γ i - τ) := by
    unfold waterExcess activeSet
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  unfold IsLevel at hτ
  linear_combination hτ + hsum

/-- **M07-7b (weighted value form).** At the level, `cost = ∑_{i≠c} a_i (a_i − τ)₊`. -/
theorem wfObj_level_weighted (z : ι → ℝ) (c : ι) (γ τ : ℝ) (hτ : IsLevel z c γ τ) :
    wfObj z c γ τ = ∑ i ∈ univ.erase c, deficit z c γ i * max (deficit z c γ i - τ) 0 := by
  have h2 : τ ^ 2 = ∑ i ∈ univ.erase c, τ * max (deficit z c γ i - τ) 0 := by
    rw [← Finset.mul_sum, sq]
    exact congrArg (τ * ·) hτ
  unfold wfObj
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases le_total (deficit z c γ i - τ) 0 with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

/-- **M07-7c.** Every rival subset's `+1`-mean lies below the level. -/
theorem subset_mean_le_level (z : ι → ℝ) (c : ι) (γ τ : ℝ) (hτ : IsLevel z c γ τ)
    (S : Finset ι) (hS : S ⊆ univ.erase c) :
    ∑ i ∈ S, deficit z c γ i ≤ τ * (S.card + 1) := by
  have h1 : ∑ i ∈ S, (deficit z c γ i - τ) ≤ ∑ i ∈ S, max (deficit z c γ i - τ) 0 :=
    Finset.sum_le_sum (fun _ _ => le_max_left _ _)
  have h2 : ∑ i ∈ S, max (deficit z c γ i - τ) 0 ≤ waterExcess z c γ τ :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => le_max_right _ _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  unfold IsLevel at hτ
  have e : τ * ((S.card : ℝ) + 1) = (S.card : ℝ) * τ + τ := by ring
  linarith

/-- **M07-7 (exact water-filling formula).** `τ = max_{S ⊆ rivals} (∑_S a_i)/(|S|+1)`. -/
theorem level_isGreatest_mean (z : ι → ℝ) (c : ι) (γ τ : ℝ) (hτ : IsLevel z c γ τ) :
    IsGreatest {m | ∃ S : Finset ι, S ⊆ univ.erase c ∧
      m = (∑ i ∈ S, deficit z c γ i) / (S.card + 1)} τ := by
  refine ⟨⟨activeSet z c γ τ, Finset.filter_subset _ _, ?_⟩, ?_⟩
  · have hpos : (0 : ℝ) < (activeSet z c γ τ).card + 1 := by positivity
    rw [eq_div_iff (ne_of_gt hpos)]
    exact level_closed_form z c γ τ hτ
  · rintro m ⟨S, hS, rfl⟩
    have hpos : (0 : ℝ) < S.card + 1 := by positivity
    rw [div_le_iff₀ hpos]
    exact subset_mean_le_level z c γ τ hτ S hS

omit [DecidableEq ι] in
/-- **M07-8 (`k!` order invariance).** Relabelling rivals (any permutation fixing `c`) leaves the
cost set unchanged. -/
theorem costSet_perm_invariant (z : ι → ℝ) (c : ι) (γ : ℝ) (σ : Equiv.Perm ι) (hσ : σ c = c) :
    costSet (z ∘ σ) c γ = costSet z c γ := by
  ext e
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d ∘ σ.symm, fun i hi => ?_, ?_⟩
    · have hj : σ.symm i ≠ c := fun h => hi (by rw [← hσ, ← h, Equiv.apply_symm_apply])
      have key := hd (σ.symm i) hj
      have hsc : σ.symm c = c := by rw [Equiv.symm_apply_eq, hσ]
      simp only [Function.comp_apply, Equiv.apply_symm_apply, hσ] at key
      simp only [Function.comp_apply, hsc]
      exact key
    · unfold energy
      exact Equiv.sum_comp σ.symm (fun j => d j ^ 2)
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d ∘ σ, fun j hj => ?_, ?_⟩
    · have hne : σ j ≠ c := fun h => hj (σ.injective (h.trans hσ.symm))
      have key := hd (σ j) hne
      simp only [Function.comp_apply, hσ]
      exact key
    · unfold energy
      exact Equiv.sum_comp σ (fun j => d j ^ 2)

/-! ## Part III — reduction to one active rival, and its sharp converse -/

/-- **M07-9a.** Pairwise lower bound (re-derived inside the multiclass model): any feasible shift costs
at least `a_w²/2` for every rival `w` with `a_w ≥ 0`. -/
theorem pairwise_lower (z : ι → ℝ) (c w : ι) (γ : ℝ) (hwc : w ≠ c) (ha : 0 ≤ deficit z c γ w)
    (d : ι → ℝ) (hd : Feasible z c γ d) : deficit z c γ w ^ 2 / 2 ≤ energy d := by
  have hsplit := energy_split_two c w hwc d
  have hR : 0 ≤ ∑ j ∈ (univ.erase c).erase w, d j ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : deficit z c γ w ≤ d c - d w := by
    have := hd w hwc
    unfold deficit
    linarith
  have hsq : deficit z c γ w ^ 2 ≤ (d c - d w) ^ 2 := by
    nlinarith [mul_nonneg ha (sub_nonneg.2 hs), mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hs)]
  have key : (d c - d w) ^ 2 + (d c + d w) ^ 2 = 2 * (d c ^ 2 + d w ^ 2) := by ring
  linarith [sq_nonneg (d c + d w)]

/-- **M07-9b.** Equality in the pairwise bound forces `d = ((m+γ)/2)(e_c − e_w)`. -/
theorem pairwise_equality_forces (z : ι → ℝ) (c w : ι) (γ : ℝ) (hwc : w ≠ c)
    (ha : 0 ≤ deficit z c γ w) (d : ι → ℝ) (hd : Feasible z c γ d)
    (hE : energy d = deficit z c γ w ^ 2 / 2) :
    d c = deficit z c γ w / 2 ∧ ∀ j, j ≠ c → j ≠ w → d j = 0 := by
  have hsplit := energy_split_two c w hwc d
  have hR : 0 ≤ ∑ j ∈ (univ.erase c).erase w, d j ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : deficit z c γ w ≤ d c - d w := by
    have := hd w hwc
    unfold deficit
    linarith
  have hsq : deficit z c γ w ^ 2 ≤ (d c - d w) ^ 2 := by
    nlinarith [mul_nonneg ha (sub_nonneg.2 hs), mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hs)]
  have key : (d c - d w) ^ 2 + (d c + d w) ^ 2 = 2 * (d c ^ 2 + d w ^ 2) := by ring
  have hpl := sq_nonneg (d c + d w)
  have hR0 : ∑ j ∈ (univ.erase c).erase w, d j ^ 2 = 0 := by linarith
  have hp0 : (d c + d w) ^ 2 = 0 := by linarith
  have hw : d w = -d c := by
    have := (pow_eq_zero_iff two_ne_zero).1 hp0
    linarith
  have hw2 : d w ^ 2 = d c ^ 2 := by rw [hw]; ring
  have hx : deficit z c γ w ≤ 2 * d c := by linarith
  have hx2 : 4 * d c ^ 2 = deficit z c γ w ^ 2 := by linarith
  have hprod : (2 * d c - deficit z c γ w) * (2 * d c + deficit z c γ w) = 0 := by
    linear_combination hx2
  refine ⟨?_, fun j hjc hjw => ?_⟩
  · rcases mul_eq_zero.1 hprod with h | h
    · linarith
    · linarith
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (d i))).1 hR0
    have hj := hall j (Finset.mem_erase.2 ⟨hjw, Finset.mem_erase.2 ⟨hjc, Finset.mem_univ j⟩⟩)
    exact (pow_eq_zero_iff two_ne_zero).1 hj

/-- **M07-10a.** If every other rival has deficit `≤ a_w/2`, the level is `a_w/2`. -/
theorem one_active_rival_level (z : ι → ℝ) (c w : ι) (γ : ℝ) (hwc : w ≠ c)
    (ha : 0 ≤ deficit z c γ w)
    (hdom : ∀ j, j ≠ c → j ≠ w → deficit z c γ j ≤ deficit z c γ w / 2) :
    IsLevel z c γ (deficit z c γ w / 2) := by
  have hrest : ∑ j ∈ (univ.erase c).erase w, max (deficit z c γ j - deficit z c γ w / 2) 0 = 0 :=
    Finset.sum_eq_zero (fun j hj => max_eq_right (by
      have h1 := hdom j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj)
      linarith))
  unfold IsLevel waterExcess
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hwc, Finset.mem_univ w⟩), hrest,
    max_eq_left (by linarith)]
  ring

/-- **M07-10b.** ... and the water-filling value is `a_w²/2`. -/
theorem one_active_rival_value (z : ι → ℝ) (c w : ι) (γ : ℝ) (hwc : w ≠ c)
    (ha : 0 ≤ deficit z c γ w)
    (hdom : ∀ j, j ≠ c → j ≠ w → deficit z c γ j ≤ deficit z c γ w / 2) :
    wfObj z c γ (deficit z c γ w / 2) = deficit z c γ w ^ 2 / 2 := by
  have hrest : ∑ j ∈ (univ.erase c).erase w,
      max (deficit z c γ j - deficit z c γ w / 2) 0 ^ 2 = 0 :=
    Finset.sum_eq_zero (fun j hj => by
      have h1 := hdom j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj)
      rw [max_eq_right (by linarith)]
      ring)
  unfold wfObj
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hwc, Finset.mem_univ w⟩), hrest,
    max_eq_left (by linarith)]
  ring

/-- **M07-10 (reduction to Stage-1).** With one active rival the multiclass cost is exactly
`(z_w − z_c + γ)²/2`. -/
theorem one_active_rival_isLeast (z : ι → ℝ) (c w : ι) (γ : ℝ) (hwc : w ≠ c)
    (ha : 0 ≤ deficit z c γ w)
    (hdom : ∀ j, j ≠ c → j ≠ w → deficit z c γ j ≤ deficit z c γ w / 2) :
    IsLeast (costSet z c γ) ((z w - z c + γ) ^ 2 / 2) := by
  have h := multiclass_override_cost_isLeast z c γ _ (one_active_rival_level z c w γ hwc ha hdom)
  rw [one_active_rival_value z c w γ hwc ha hdom] at h
  exact h

/-- **M07-11 (sharp converse / necessity).** If the multiclass cost equals the pairwise value
`a_w²/2`, then every other rival has deficit `≤ a_w/2`. -/
theorem one_active_rival_necessary (z : ι → ℝ) (c w : ι) (γ : ℝ) (hwc : w ≠ c)
    (ha : 0 ≤ deficit z c γ w)
    (hmin : IsLeast (costSet z c γ) (deficit z c γ w ^ 2 / 2)) :
    ∀ j, j ≠ c → j ≠ w → deficit z c γ j ≤ deficit z c γ w / 2 := by
  intro j hjc hjw
  obtain ⟨τ, hτ, -⟩ := level_exists z c γ
  have hV := (multiclass_override_cost_isLeast z c γ τ hτ).unique hmin
  have hE : energy (wfShift z c γ τ) = deficit z c γ w ^ 2 / 2 := by
    rw [wfShift_energy, hV]
  obtain ⟨hc, hrest⟩ :=
    pairwise_equality_forces z c w γ hwc ha (wfShift z c γ τ) (wfShift_feasible z c γ τ) hE
  rw [wfShift_self] at hc
  have h0 := hrest j hjc hjw
  rw [wfShift_ne z c γ τ hjc] at h0
  have hm := le_max_left (deficit z c γ j - τ) 0
  linarith

/-- **M07-12 (iff).** Multiclass cost = Stage-1 pairwise cost `⟺` one active rival. -/
theorem one_active_rival_iff (z : ι → ℝ) (c w : ι) (γ : ℝ) (hwc : w ≠ c)
    (ha : 0 ≤ deficit z c γ w) :
    IsLeast (costSet z c γ) (deficit z c γ w ^ 2 / 2) ↔
      ∀ j, j ≠ c → j ≠ w → deficit z c γ j ≤ deficit z c γ w / 2 :=
  ⟨one_active_rival_necessary z c w γ hwc ha,
    fun hdom => one_active_rival_isLeast z c w γ hwc ha hdom⟩

/-- **M07-13.** Recovers Stage-1 `flip_cost_isLeast` when `w` is the only rival. -/
theorem recovers_pairwise (z : ι → ℝ) (c w : ι) (γ : ℝ) (hwc : w ≠ c)
    (ha : 0 ≤ z w - z c + γ) (honly : ∀ j, j = c ∨ j = w) :
    IsLeast (costSet z c γ) ((z w - z c + γ) ^ 2 / 2) :=
  one_active_rival_isLeast z c w γ hwc ha (fun j hjc hjw => by
    rcases honly j with h | h
    · exact absurd h hjc
    · exact absurd h hjw)

/-- **M07-14 (sandwich).** For a top rival `w`: `a_w²/2 ≤ cost ≤ a_w²`. -/
theorem sandwich_bounds (z : ι → ℝ) (c w : ι) (γ τ : ℝ) (hwc : w ≠ c) (hτ : IsLevel z c γ τ)
    (ha : 0 ≤ deficit z c γ w) (htop : ∀ j, j ≠ c → deficit z c γ j ≤ deficit z c γ w) :
    deficit z c γ w ^ 2 / 2 ≤ wfObj z c γ τ ∧ wfObj z c γ τ ≤ deficit z c γ w ^ 2 := by
  constructor
  · rw [← wfShift_energy]
    exact pairwise_lower z c w γ hwc ha _ (wfShift_feasible z c γ τ)
  · have h := multiclass_cost_lower z c γ τ _ hτ (wfShift_feasible z c γ (deficit z c γ w))
    rw [wfShift_energy] at h
    have hz : ∑ i ∈ univ.erase c, max (deficit z c γ i - deficit z c γ w) 0 ^ 2 = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        rw [max_eq_right (by linarith [htop i (Finset.ne_of_mem_erase hi)])]
        ring)
    have hv : wfObj z c γ (deficit z c γ w) = deficit z c γ w ^ 2 := by
      unfold wfObj; rw [hz]; ring
    linarith

end Core

/-! ## Part IV — concrete realizability witnesses and countermodels -/

/-- Logits `(0, 3, 2, 1)`, target `c = 0`, margin `γ = 1`: deficits `(4, 3, 2)`. -/
def zW : Fin 4 → ℝ := ![0, 3, 2, 1]

/-- Logits `(0, 3, 1)`: deficits `(4, 2)`, the exact boundary `2 = 4/2` of the iff. -/
def zB : Fin 3 → ℝ := ![0, 3, 1]

/-- Logits `(0, 3, 2)`: deficits `(4, 3)`, `3 > 4/2`, so the pairwise formula fails. -/
def zC : Fin 3 → ℝ := ![0, 3, 2]

/-- **W-A (non-degenerate realizability).** Three rivals with unequal deficits `(4, 3, 2)`: the level is
`7/3`, exactly two rivals are active, the exact cost is `26/3`, and the Stage-1 sandwich
`8 < 26/3 < 16` is strict on both sides. -/
theorem witness_three_rivals :
    IsLevel zW 0 1 (7 / 3) ∧ wfObj zW 0 1 (7 / 3) = 26 / 3 ∧
      IsLeast (costSet zW 0 1) (26 / 3) ∧ (8 : ℝ) < 26 / 3 ∧ (26 / 3 : ℝ) < 16 := by
  have hL : IsLevel zW 0 1 (7 / 3) := by
    unfold IsLevel waterExcess deficit
    rw [sum_erase_univ, Fin.sum_univ_four]
    norm_num [zW, max_def]
  have hV : wfObj zW 0 1 (7 / 3) = 26 / 3 := by
    unfold wfObj deficit
    rw [sum_erase_univ, Fin.sum_univ_four]
    norm_num [zW, max_def]
  refine ⟨hL, hV, ?_, by norm_num, by norm_num⟩
  have h := multiclass_override_cost_isLeast zW 0 1 (7 / 3) hL
  rw [hV] at h
  exact h

/-- **W-A′ (explicit unique minimiser).** `d* = (7/3, −5/3, −2/3, 0)`: the inactive rival is untouched. -/
theorem witness_minimizer :
    wfShift zW 0 1 (7 / 3) = ![7 / 3, -5 / 3, -2 / 3, 0] ∧
      ∀ d, Feasible zW 0 1 d → energy d = 26 / 3 → d = ![7 / 3, -5 / 3, -2 / 3, 0] := by
  have hs : wfShift zW 0 1 (7 / 3) = ![7 / 3, -5 / 3, -2 / 3, 0] := by
    funext i
    fin_cases i <;> norm_num [wfShift, deficit, zW, max_def]
  refine ⟨hs, fun d hd he => ?_⟩
  rw [← hs]
  exact projection_unique zW 0 1 (7 / 3) d witness_three_rivals.1 hd
    (by rw [he, witness_three_rivals.2.1])

/-- **W-B (boundary realizability).** Deficits `(4, 2)` sit exactly on the iff boundary: the cost is the
Stage-1 value `(3 − 0 + 1)²/2 = 8`. -/
theorem witness_boundary_one_active : IsLeast (costSet zB 0 1) 8 := by
  have h := one_active_rival_isLeast zB 0 1 1 (by decide) (by norm_num [deficit, zB])
    (fun j hj0 hj1 => by
      fin_cases j
      · exact absurd rfl hj0
      · exact absurd rfl hj1
      · norm_num [deficit, zB])
  norm_num [zB] at h
  exact h

/-- **W-C (countermodel).** With deficits `(4, 3)` the Stage-1 pairwise value `8` is NOT the multiclass
cost; the exact cost is `26/3`. So "top-rival pairwise cost" is unsound as a multiclass certificate. -/
theorem countermodel_pairwise_formula_fails :
    ¬ IsLeast (costSet zC 0 1) 8 ∧ IsLeast (costSet zC 0 1) (26 / 3) := by
  constructor
  · intro h
    have h8 : IsLeast (costSet zC 0 1) (deficit zC 0 1 1 ^ 2 / 2) := by
      norm_num [deficit, zC]; exact h
    have := one_active_rival_necessary zC 0 1 1 (by decide) (by norm_num [deficit, zC]) h8 2
      (by decide) (by decide)
    norm_num [deficit, zC] at this
  · have hL : IsLevel zC 0 1 (7 / 3) := by
      unfold IsLevel waterExcess deficit
      rw [sum_erase_univ, Fin.sum_univ_three]
      norm_num [zC, max_def]
    have hV : wfObj zC 0 1 (7 / 3) = 26 / 3 := by
      unfold wfObj deficit
      rw [sum_erase_univ, Fin.sum_univ_three]
      norm_num [zC, max_def]
    have h := multiclass_override_cost_isLeast zC 0 1 (7 / 3) hL
    rw [hV] at h
    exact h

end JubileeV6.M07

#print axioms JubileeV6.M07.multiclass_override_cost_isLeast
#print axioms JubileeV6.M07.multiclass_override_cost_exists
#print axioms JubileeV6.M07.projection_pythagoras
#print axioms JubileeV6.M07.projection_unique
#print axioms JubileeV6.M07.level_unique
#print axioms JubileeV6.M07.level_closed_form
#print axioms JubileeV6.M07.wfObj_level_weighted
#print axioms JubileeV6.M07.level_isGreatest_mean
#print axioms JubileeV6.M07.costSet_perm_invariant
#print axioms JubileeV6.M07.one_active_rival_iff
#print axioms JubileeV6.M07.recovers_pairwise
#print axioms JubileeV6.M07.sandwich_bounds
#print axioms JubileeV6.M07.witness_three_rivals
#print axioms JubileeV6.M07.witness_minimizer
#print axioms JubileeV6.M07.witness_boundary_one_active
#print axioms JubileeV6.M07.countermodel_pairwise_formula_fails