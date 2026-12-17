import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- [PROVED-LEAN] Finite probability spaces. A point may include a shared decoder tape.
   A nonempty route selects a set of the K specialist indices for the entire answer. -/
set_option autoImplicit false
noncomputable section
namespace Retention
open Filter
open scoped Topology

variable {X : Type} [Fintype X] {K : ℕ}
structure Law (X : Type) [Fintype X] where
  p : X → ℝ
  pos : ∀ x, 0 ≤ p x
  norm : ∑ x, p x = 1

abbrev Route (X : Type) (K : ℕ) := X → Finset (Fin K)
def gate (g : Route X K) (x : X) : Prop := (g x).Nonempty
instance (g : Route X K) (x : X) : Decidable (gate g x) :=
  inferInstanceAs (Decidable (g x).Nonempty)

def acc (d : Law X) (f : X → ℝ) := ∑ x, d.p x * f x
def beta (d : Law X) (g : Route X K) := ∑ x, if gate g x then d.p x else 0
def offMass (d : Law X) (g : Route X K) (f : X → ℝ) :=
  ∑ x, if gate g x then 0 else d.p x * f x
def conditionalOff (d : Law X) (g : Route X K) (f : X → ℝ) :=
  offMass d g f / (1 - beta d g)

variable (d : Law X) (g : Route X K) (base after : X → ℝ)

theorem off_fraction : offMass d g (fun _ => 1) = 1 - beta d g := by
  apply eq_sub_of_add_eq
  unfold offMass beta
  rw [← Finset.sum_add_distrib]
  conv => rhs; rw [← d.norm]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : gate g x <;> simp [h]

theorem unrouted_exact (off : ∀ x, ¬ gate g x → after x = base x) :
    offMass d g after = offMass d g base ∧
    (beta d g < 1 → conditionalOff d g after = conditionalOff d g base) := by
  have e : offMass d g after = offMass d g base := by
    apply Finset.sum_congr rfl
    intro x _
    split
    · rfl
    · next h => rw [off x h]
  exact ⟨e, fun _ => by unfold conditionalOff; rw [e]⟩

theorem beta_range : 0 ≤ beta d g ∧ beta d g ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun x _ => by split <;> simp [d.pos x]
  · rw [← d.norm]
    exact Finset.sum_le_sum fun x _ => by split <;> simp [d.pos x]

theorem reasoning_retention_exact_bound (max_drift_when_triggered : ℝ)
    (unit : max_drift_when_triggered ≤ 1)
    (off : ∀ x, ¬ gate g x → after x = base x)
    (hit : ∀ x, gate g x → base x - after x ≤ max_drift_when_triggered) :
    acc d base - acc d after ≤ beta d g * max_drift_when_triggered ∧
    beta d g * max_drift_when_triggered ≤ beta d g := by
  constructor
  · unfold acc beta
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_sub]
    split
    · next h => exact mul_le_mul_of_nonneg_left (hit x h) (d.pos x)
    · next h => simp [off x h]
  · exact mul_le_of_le_one_right (beta_range d g).1 unit

theorem accuracy_drop_le_beta (upper : ∀ x, base x ≤ 1) (lower : ∀ x, 0 ≤ after x)
    (off : ∀ x, ¬ gate g x → after x = base x) :
    acc d base - acc d after ≤ beta d g := by
  have e := reasoning_retention_exact_bound d g base after 1 le_rfl off
    (fun x _ => (sub_le_self _ (lower x)).trans (upper x))
  exact e.1.trans e.2

theorem sharp_flip :
    acc d (fun _ => 1) - acc d (fun x => if gate g x then 0 else 1) = beta d g := by
  unfold acc beta
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : gate g x <;> simp [h]

theorem nested_abstention (tighter : Route X K)
    (nest : ∀ x, gate tighter x → gate g x) : beta d tighter ≤ beta d g := by
  apply Finset.sum_le_sum
  intro x _
  by_cases h : gate tighter x
  · simp [h, nest x h]
  · simp only [h, ↓reduceIte]
    split <;> simp [d.pos x]

def threshold (g : Route X K) (score : X → ℝ) (t : ℝ) : Route X K :=
  fun x => if t ≤ score x then g x else ∅

theorem threshold_monotone (score : X → ℝ) {s t : ℝ} (h : s ≤ t) :
    beta d (threshold g score t) ≤ beta d (threshold g score s) := by
  apply nested_abstention
  intro x
  by_cases hx : t ≤ score x
  · simp [gate, threshold, hx, h.trans hx]
  · simp [gate, threshold, hx]

theorem threshold_zero (score : X → ℝ) (t : ℝ) (h : ∀ x, score x < t) :
    beta d (threshold g score t) = 0 := by
  unfold beta
  exact Finset.sum_eq_zero fun x _ => by simp [gate, threshold, not_le.mpr (h x)]

-- [PROVED-LEAN] F1 for identical finite observation laws and any common randomized rule.
theorem same_law_wall (live : Law X) (prob : X → ℝ) (same : ∀ x, live.p x = d.p x)
    {r : ℝ} (hr : r ≤ acc live prob) : r ≤ acc d prob := by
  simpa only [acc, same] using hr

-- [PROVED-LEAN] Symmetric no-overshoot Wald terminal likelihood identity.
def risk (q : ℝ) (m : ℕ) := q ^ m / (1 + q ^ m)

theorem wald_identify {q b : ℝ} (hq : 0 ≤ q) (m : ℕ)
    (terminal : b = q ^ m * (1 - b)) : b = risk q m := by
  unfold risk
  apply (eq_div_iff (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hq m)))).2
  linarith

theorem wald_monotone {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) : Antitone (risk q) := by
  intro m n h
  unfold risk
  apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hq n))
    (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hq m))).2
  have a := pow_le_pow_of_le_one hq hu.le h
  linarith

theorem wald_limit {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    Tendsto (risk q) atTop (𝓝 0) := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one hq hu
  have b := a.div (tendsto_const_nhds (x := (1:ℝ)) |>.add a) (by simp)
  change Tendsto ((fun n : ℕ => q ^ n) / fun n => 1 + q ^ n) atTop (𝓝 0)
  simpa using b

-- [PROVED-LEAN] More opportunities to stop at a fixed upper boundary can increase error.
theorem probe_obstruction : (1:ℝ)/4 * (1/4) < 1/4 * (1/4) + 3/4 * (1/4)^3 := by
  norm_num

-- [PROVED-LEAN] O is the frozen outside mass, S old inside mass, T raw inside mass.
theorem real_lock {O S T z : ℝ} (hs : 0 < S) (ht : 0 < T) :
    Real.log (O + T * Real.exp (Real.log S - Real.log T)) - z =
    Real.log (O + S) - z := by
  rw [Real.exp_sub, Real.exp_log hs, Real.exp_log ht, mul_div_cancel₀ _ ht.ne']

theorem precision_slack {u v z e : ℝ} (hu : 0 < u) (hv : 0 < v)
    (lo : u * Real.exp (-e) ≤ v) (hi : v ≤ u * Real.exp e) :
    |(Real.log v - z) - (Real.log u - z)| ≤ e := by
  have a := Real.log_le_log (mul_pos hu (Real.exp_pos (-e))) lo
  have b := Real.log_le_log hv hi
  rw [Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_exp] at a b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- [PROVED-LEAN] Compare an outside winner against each ideal locked rival.
theorem strict_margin {winner rival stored e : ℝ}
    (safe : rival + e < winner) (rounding : |stored - rival| ≤ e) :
    stored < winner := by
  linarith [(abs_le.mp rounding).2]

theorem locked_routing_bound (safe : X → Prop) [DecidablePred safe]
    (off : ∀ x, ¬ gate g x → after x = base x)
    (cert : ∀ x, gate g x → safe x → after x = base x)
    (upper : ∀ x, base x ≤ 1) (lower : ∀ x, 0 ≤ after x) :
    acc d base - acc d after ≤ beta d (fun x => if safe x then ∅ else g x) ∧
    beta d (fun x => if safe x then ∅ else g x) ≤ beta d g := by
  constructor
  · apply accuracy_drop_le_beta _ _ _ _ upper lower
    intro x hx
    by_cases h : gate g x
    · by_cases a : safe x
      · exact cert x h a
      · exact False.elim (hx (by simpa [gate, a] using h))
    · exact off x h
  · apply nested_abstention
    intro x
    by_cases h : safe x <;> simp [gate, h]

end Retention

#print axioms Retention.off_fraction
#print axioms Retention.unrouted_exact
#print axioms Retention.beta_range
#print axioms Retention.reasoning_retention_exact_bound
#print axioms Retention.accuracy_drop_le_beta
#print axioms Retention.sharp_flip
#print axioms Retention.nested_abstention
#print axioms Retention.threshold_monotone
#print axioms Retention.threshold_zero
#print axioms Retention.same_law_wall
#print axioms Retention.wald_identify
#print axioms Retention.wald_monotone
#print axioms Retention.wald_limit
#print axioms Retention.probe_obstruction
#print axioms Retention.real_lock
#print axioms Retention.precision_slack
#print axioms Retention.strict_margin
#print axioms Retention.locked_routing_bound
