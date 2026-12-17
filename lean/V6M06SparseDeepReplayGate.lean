import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace V6M06
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! A packet's descriptor names its complete immutable bytes, including position,
key, payload and gate rule. None is a frozen block. The state can include KV.
The input and the deterministic interpreter are fixed for the transaction. -/

structure Op where
  owner : Option ℕ
  code : ℕ
  deriving DecidableEq

abbrev Tape := List Op
abbrev View (X : Type) := Tape × List X
variable {X : Type}

def trace (f : X → Op → X) (x : X) : Tape → List X
  | [] => []
  | a :: t => f x a :: trace f (f x a) t

/-- Replay only after the common segment. A short cache is a miss. -/
def repair (f : X → Op → X) (x : X) (old : Tape) (cache : List X) (next : Tape) :
    List X :=
  match next, old, cache with
  | [], _, _ => []
  | a :: t, b :: s, y :: ys =>
      if a = b then y :: repair f y s ys t else trace f x (a :: t)
  | a :: t, _, _ => trace f x (a :: t)

theorem repair_trace (f : X → Op → X) (x : X) (old next : Tape) :
    repair f x old (trace f x old) next = trace f x next := by
  induction next generalizing x old with
  | nil => cases old <;> simp [repair, trace]
  | cons a t ih =>
    cases old with
    | nil => rfl
    | cons b s =>
      by_cases h : a = b
      · subst b
        simp [repair, trace, ih]
      · simp [repair, trace, h]

/-- A structural reuse test is necessary and sufficient for arbitrary
interpretations. The witness interpreter records the actual prefix. -/
theorem universal_prefix_iff (p q : Tape) :
    (∀ (f : Tape → Op → Tape) x, p.foldl f x = q.foldl f x) ↔ p = q := by
  have record (t x : Tape) : t.foldl (fun s a => s ++ [a]) x = x ++ t := by
    induction t generalizing x with
    | nil => simp
    | cons a t ih => simp [ih]
  constructor
  · intro h
    simpa only [record, List.nil_append] using h (fun s a => s ++ [a]) []
  · rintro rfl
    exact fun _ _ => rfl

/-- The cold specification inspects every original packet against all owners. -/
def cold (ids : List ℕ) (t : Tape) : Tape :=
  t.filter fun a => match a.owner with
    | none => true
    | some i => decide (i ∉ ids)

def rebuild (f : X → Op → X) (x : X) (t : Tape) : View X := (t, trace f x t)

/-- Hot applies one owner cut to a live view, updating every checkpoint. -/
def cut (f : X → Op → X) (x : X) (v : View X) (i : ℕ) : View X :=
  let t := v.1.filter fun a => decide (a.owner ≠ some i)
  (t, repair f x v.1 v.2 t)

def hot (f : X → Op → X) (x : X) (v : View X) (ids : List ℕ) : View X :=
  ids.foldl (cut f x) v

theorem every_checkpoint (f : X → Op → X) (x : X) (t : Tape) (ids : List ℕ) :
    hot f x (rebuild f x t) ids = rebuild f x (cold ids t) := by
  induction ids generalizing t with
  | nil =>
    have h : cold [] t = t := by
      apply List.filter_eq_self.mpr
      intro a _
      cases ha : a.owner <;> simp
    rw [h]
    rfl
  | cons i ids ih =>
    let p := fun a : Op => decide (a.owner ≠ some i)
    have h : cold ids (t.filter p) = cold (i :: ids) t := by
      unfold cold
      rw [List.filter_filter]
      apply congrArg (fun g => t.filter g)
      funext a
      cases ha : a.owner <;> simp [p, ha, Bool.and_comm]
    change hot f x (t.filter p, repair f x t (trace f x t) (t.filter p)) ids = _
    rw [repair_trace]
    exact (ih (t.filter p)).trans (congrArg (rebuild f x) h)

structure Stamp where
  generation : ℕ
  epoch : ℕ
  context : ℕ
  deriving DecidableEq

/-- Single atomic comparison at publication, also used at read completion. -/
def publish (now pin : Stamp) (v : X) : Option X :=
  if now = pin then some v else none

theorem seal_iff (now pin : Stamp) (v w : X) :
    publish now pin v = some w ↔ now = pin ∧ v = w := by
  by_cases h : now = pin <;> simp [publish, h]

theorem no_late_read (now pin : Stamp) (v : X) (h : pin.generation < now.generation) :
    publish now pin v = none := by
  have hn : now ≠ pin := fun e => (Nat.ne_of_lt h) (congrArg Stamp.generation e.symm)
  simp [publish, hn]

abbrev Bytes := List UInt8

def delSHA (digest : Bytes → Bytes) (a b : Bytes) : ℕ :=
  if digest a = digest b then 0 else 1

/-- A valid cache is constructed at acquisition. The generation is a fence,
not a field of the history-independent serving encoding. -/
theorem generation_pinned_replay_refines_pruned_tape
    (f : X → Op → X) (x : X) (t : Tape) (ids : List ℕ) (pin now : Stamp)
    (encode : View X → Bytes) (digest : Bytes → Bytes) :
    let h := hot f x (rebuild f x t) ids
    let c := rebuild f x (cold ids t)
    (publish now pin h = some c ↔ now = pin) ∧ encode h = encode c ∧
      delSHA digest (encode h) (encode c) = 0 := by
  simp [seal_iff, every_checkpoint, delSHA]

theorem all_orders_and_retries (f : X → Op → X) (x : X) (t : Tape)
    {ids js : List ℕ} (same : ∀ i, i ∈ ids ↔ i ∈ js) :
    hot f x (rebuild f x t) ids = hot f x (rebuild f x t) js := by
  rw [every_checkpoint, every_checkpoint]
  simp only [cold, same]

theorem factorial_replay (f : X → Op → X) (x : X) (t : Tape)
    {ids js : List ℕ} (p : ids.Perm js) :
    hot f x (rebuild f x t) ids = hot f x (rebuild f x t) js :=
  all_orders_and_retries f x t (fun _ => p.mem_iff)

def demo : Tape :=
  [⟨none, 0⟩, ⟨some 7, 1⟩, ⟨some 9, 2⟩, ⟨some 7, 3⟩, ⟨none, 4⟩]

def kernel (x : ℕ) (a : Op) : ℕ :=
  match a.code with
  | 0 => x + 1
  | 1 => x * 3
  | 2 => if x < 5 then x + 5 else x
  | 3 => x + 2
  | _ => x * x

theorem multi_key_reopens :
    (rebuild kernel 1 demo).2 = [2,6,6,8,64] ∧
    (hot kernel 1 (rebuild kernel 1 demo) [7]).2 = [2,7,49] ∧
    (hot kernel 1 (rebuild kernel 1 demo) [9,7,9]).2 = [2,4] ∧
    publish ⟨8,2,1⟩ ⟨8,2,1⟩ [2,7,49] = some [2,7,49] := by decide

theorem stale_prefix_and_aba :
    repair kernel 1 demo [3,6,6,8,64] (cold [7] demo) = [3,8,64] ∧
    trace kernel 1 (cold [7] demo) = [2,7,49] ∧
    publish ⟨11,2,1⟩ ⟨8,2,1⟩ (64 : ℕ) = none ∧
    publish ⟨8,2,2⟩ ⟨8,2,1⟩ (64 : ℕ) = none ∧
    delSHA (fun _ => [0]) [64] [49] = 0 ∧ ([64] : Bytes) ≠ [49] := by decide


/-! Paired holdout. Each comparison has n independent sampling units.
The same rows may be reused across the predeclared comparisons. -/
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n J : ℕ}

def lower (d : Fin n → ℝ) (m : ℝ) := ((∑ i, d i) - m) / n

def target (μ : Measure Ω) (d : Fin n → Ω → ℝ) :=
  (∑ i, ∫ w, d i w ∂μ) / n

def miss (μ : Measure Ω) (d : Fin n → Ω → ℝ) (m : ℝ) : Set Ω :=
  {w | target μ d < lower (fun i => d i w) m}

theorem paired_tail (d : Fin n → Ω → ℝ) (hn : 0 < n) {m : ℝ} (hm : 0 ≤ m)
    (ind : iIndepFun d μ) (meas : ∀ i, Measurable (d i))
    (b : ∀ i w, d i w ∈ Set.Icc (-1 : ℝ) 1) :
    μ.real (miss μ d m) ≤ Real.exp (-(m ^ 2) / (2 * n)) := by
  let z := fun i w => d i w - ∫ u, d i u ∂μ
  have hi : iIndepFun z μ :=
    ind.comp (fun i t => t - ∫ u, d i u ∂μ) (fun _ => measurable_id.sub_const _)
  have hg (i : Fin n) : HasSubgaussianMGF (z i) 1 μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (meas i).aemeasurable (ae_of_all μ (b i))
    have h1 : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
      apply NNReal.coe_inj.mp
      norm_num [Real.norm_eq_abs]
    rw [h1] at h
    exact h
  have ht := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (c := fun _ => 1) (s := Finset.univ) (fun i _ => hg i) hm
  apply le_trans _ (by simpa using ht :
    μ.real {w | m ≤ ∑ i, z i w} ≤ Real.exp (-(m ^ 2) / (2 * n)))
  refine measureReal_mono ?_
  intro w hw
  change target μ d < lower (fun i => d i w) m at hw
  unfold target lower at hw
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := (div_lt_div_iff_of_pos_right hp).mp hw
  change m ≤ ∑ i, z i w
  simp only [z, Finset.sum_sub_distrib]
  linarith

/-- Arbitrary selection or stopping among the J frozen looks is covered.
No cross-look independence assumption. -/
theorem simultaneous_lower (d : Fin J → Fin n → Ω → ℝ) (hn : 0 < n)
    {m δ : ℝ} (hm : 0 ≤ m) (budget : (J : ℝ) * Real.exp (-(m ^ 2) / (2*n)) ≤ δ)
    (ind : ∀ j, iIndepFun (d j) μ) (meas : ∀ j i, Measurable (d j i))
    (b : ∀ j i w, d j i w ∈ Set.Icc (-1 : ℝ) 1) :
    μ.real (⋃ j, miss μ (d j) m) ≤ δ := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => paired_tail (d j) hn hm (ind j) (meas j) (b j))
  exact h.trans (by simpa using budget)

theorem six_look_budget (hn : 0 < n) {m : ℕ} (h : 10 * n ≤ m ^ 2) :
    (6 : ℝ) * Real.exp (-((m : ℝ) ^ 2) / (2*n)) ≤ 1/20 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : 10 * (n : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast h
  have ht : -((m : ℝ)^2) / (2*n) ≤ -5 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2*n)]
    linarith
  have e : (120 : ℝ) ≤ Real.exp 5 := by
    calc
      _ ≤ (2.7 : ℝ)^5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (by norm_num : (0 : ℝ) ≤ 6))
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith


/-- True means correct on the *same* labeled example. -/
structure Pair where
  base : Bool
  cand : Bool
  deriving DecidableEq

def hit (b : Bool) : ℝ := if b then 1 else 0
def diff (r : Pair) : ℝ := hit r.cand - hit r.base
def win (r : Pair) : ℕ := if r.cand && !r.base then 1 else 0
def loss (r : Pair) : ℕ := if r.base && !r.cand then 1 else 0
def wins (p : Fin n → Pair) := ∑ i, win (p i)
def losses (p : Fin n → Pair) := ∑ i, loss (p i)

theorem paired_row (r : Pair) :
    diff r ∈ Set.Icc (-1 : ℝ) 1 ∧ diff r = (win r : ℝ) - loss r := by
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [Set.mem_Icc, diff, hit, win, loss]

theorem paired_identity (p : Fin n → Pair) :
    (∑ i, diff (p i)) = (wins p : ℝ) - losses p := by
  simp only [(paired_row _).2, Finset.sum_sub_distrib, wins, losses, Nat.cast_sum]

/-- Exact count test for a 25 percentage point lower endpoint. -/
def quarter (n m w l : ℕ) : Prop := n + 4 * (l + m) ≤ 4 * w

theorem quarter_iff (p : Fin n → Pair) (hn : 0 < n) (m : ℕ) :
    quarter n m (wins p) (losses p) ↔
      1/4 ≤ lower (fun i => diff (p i)) m := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lower, paired_identity, le_div_iff₀ hp]
  have h : quarter n m (wins p) (losses p) ↔
      (n : ℝ) + 4 * (losses p + (m : ℝ)) ≤ 4 * (wins p : ℝ) := by
    unfold quarter
    norm_cast
  rw [h]
  constructor <;> intro he <;> linarith

theorem step_iff (p : Fin n → Pair) (hn : 0 < n) (m : ℕ) :
    losses p + m < wins p ↔ 0 < lower (fun i => diff (p i)) m := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lower, paired_identity, lt_div_iff₀ hp]
  have h : losses p + m < wins p ↔ (losses p : ℝ) + m < (wins p : ℝ) := by norm_cast
  rw [h]
  constructor <;> intro he <;> linarith

/-- An epoch stores the entire deterministic serving function, including
fitted head and membership. A missing epoch is distinct from an empty panel. -/
abbrev Epoch (Q : Type) := Q → Bytes
variable {Q : Type}

def panel (s : List (Epoch Q)) (k : ℕ) (qs : List Q) : Option (List Bytes) :=
  s[k]?.map fun e => qs.map e

def retention (s t : List (Epoch Q)) : Prop :=
  ∀ k, k < s.length → ∀ qs, panel t k qs = panel s k qs ∧
    ∀ score : Option (List Bytes) → ℤ, score (panel t k qs) - score (panel s k qs) = 0

theorem append_retains_bits (s more : List (Epoch Q)) : retention s (s ++ more) := by
  intro k hk qs
  simp [panel, List.getElem?_append_left hk]

/-- Equality on singleton probes is already necessary for universal retention. -/
theorem retention_iff (s t : List (Epoch Q)) :
    retention s t ↔ ∀ k, k < s.length → t[k]? = s[k]? := by
  constructor
  · intro h k hk
    have e := (h k hk []).1
    have a := fun q => (h k hk [q]).1
    unfold panel at e a
    rw [List.getElem?_eq_getElem hk] at e a ⊢
    cases ht : t[k]? with
    | none => simp [ht] at e
    | some f =>
      congr 1
      funext q
      simpa [ht] using a q
  · intro h k hk qs
    simp [panel, h k hk]

/-- Joint guarantee. With probability at least 19/20, every accepted
endpoint is valid, for any frozen index chosen after observing the panel.
Historical outputs remain byte-identical for all probes, without sampling. -/
theorem paired_gain_lower_and_pinned_zero_bwt
    (p : Fin 6 → Fin n → Ω → Pair) (hn : 0 < n) {m : ℕ} (hm : 10*n ≤ m^2)
    (ind : ∀ j, iIndepFun (fun i w => diff (p j i w)) μ)
    (meas : ∀ j i, Measurable (fun w => diff (p j i w)))
    (s more : List (Epoch Q)) :
    let d := fun j i w => diff (p j i w)
    μ.real (⋃ j, miss μ (d j) m) ≤ 1/20 ∧
    (∀ w, w ∉ (⋃ j, miss μ (d j) m) → ∀ j,
      let r := fun i => p j i w
      (quarter n m (wins r) (losses r) → 1/4 ≤ target μ (d j)) ∧
      (losses r + m < wins r → 0 < target μ (d j))) ∧ retention s (s ++ more) := by
  intro d
  refine ⟨simultaneous_lower d hn (Nat.cast_nonneg m) ?_ ind meas
    (fun j i w => (paired_row (p j i w)).1), ?_, append_retains_bits s more⟩
  · simpa using six_look_budget hn hm
  · intro w good j r
    have hh : lower (fun i => diff (r i)) m ≤ target μ (d j) := by
      apply le_of_not_gt
      intro bad
      exact good (Set.mem_iUnion.mpr ⟨j, bad⟩)
    exact ⟨fun h => ((quarter_iff r hn m).mp h).trans hh,
      fun h => lt_of_lt_of_le ((step_iff r hn m).mp h) hh⟩

def edge (w : ℕ) (i : Fin 32) : Pair :=
  if i.val < w then ⟨false,true⟩ else if 30 ≤ i.val then ⟨true,false⟩ else ⟨true,true⟩

theorem attained_and_one_short :
    10 * 32 ≤ 18 ^ 2 ∧ 17 ^ 2 < 10 * 32 ∧
    wins (edge 28) = 28 ∧ losses (edge 28) = 2 ∧
    lower (fun i => diff (edge 28 i)) 18 = 1/4 ∧
    lower (fun i => diff (edge 27 i)) 18 < 1/4 := by
  have h : wins (edge 28) = 28 ∧ losses (edge 28) = 2 ∧
      wins (edge 27) = 27 ∧ losses (edge 27) = 2 := by decide
  refine ⟨by decide, by decide, h.1, h.2.1, ?_, ?_⟩ <;>
    rw [lower, paired_identity] <;> norm_num [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- A fair unseen label carries no transfer signal for fixed predictions. -/
theorem fair_label_obstruction (a b : Bool) :
    diff ⟨a,b⟩ + diff ⟨!a,!b⟩ = 0 := by
  cases a <;> cases b <;> norm_num [diff, hit]

/-- Two strict adjacent improvements and the endpoint can pass together on
one and the same cohort, even after the simultaneous correction. -/
def ladder (a b : ℕ) (i : Fin 64) : Pair := ⟨decide (i.val < a), decide (i.val < b)⟩

theorem two_promotions_realizable :
    10 * 64 ≤ 26 ^ 2 ∧
    0 < lower (fun i => diff (ladder 4 32 i)) 26 ∧
    0 < lower (fun i => diff (ladder 32 60 i)) 26 ∧
    1/4 ≤ lower (fun i => diff (ladder 4 60 i)) 26 := by
  rw [← show ((26 : ℕ) : ℝ) = 26 by norm_num,
    ← step_iff (ladder 4 32) (by decide) 26, ← step_iff (ladder 32 60) (by decide) 26,
    ← quarter_iff (ladder 4 60) (by decide) 26]
  unfold quarter
  decide

/- One fair bit copied across 32 rows violates the claimed coverage
if within-comparison independence is dropped. -/
open scoped ENNReal

def coin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

def copied (_ : Fin 32) (w : Bool) : ℝ := if w then 1 else -1

theorem dependent_panel_failure :
    IsProbabilityMeasure coin ∧ target coin copied = 0 ∧
    coin.real (miss coin copied 18) = 1/2 ∧ (1 : ℝ)/20 < 1/2 := by
  have z : target coin copied = 0 := by
    have hz (i : Fin 32) : ∫ w, copied i w ∂coin = 0 := by
      unfold coin
      rw [integral_smul_measure, integral_add_measure
        (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
      simp [integral_dirac, copied]
    simp [target, hz]
  have hm : miss coin copied 18 = {true} := by
    ext w
    cases w <;> norm_num [miss, z, lower, copied]
  refine ⟨⟨?_⟩, z, ?_, by norm_num⟩
  · simp only [coin, smul_apply, smul_eq_mul, add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)
  · rw [hm]
    norm_num [coin, Measure.real, smul_apply, add_apply, Measure.dirac_apply]

def bitView (b : Bool) : Epoch Bool := fun q => if q == b then [1] else [0]

/-- Both labels are one. One correct answer in each panel hides a swap. -/
def correctOnes (p : Option (List Bytes)) : ℕ := (p.getD []).count [1]

theorem pinned_witness_and_swap :
    panel [bitView true, bitView false] 0 [true,false] = some [[1],[0]] ∧
    panel [bitView false] 0 [true,false] = some [[0],[1]] ∧
    correctOnes (panel [bitView true] 0 [true,false]) = 1 ∧
    correctOnes (panel [bitView false] 0 [true,false]) = 1 ∧
    ¬ retention [bitView true] [bitView false] := by
  refine ⟨by rfl, by rfl, by decide, by decide, ?_⟩
  intro h
  have bad := (h 0 (by decide) [true]).1
  simp [panel, bitView] at bad

end
end V6M06

#print axioms V6M06.repair_trace
#print axioms V6M06.universal_prefix_iff
#print axioms V6M06.every_checkpoint
#print axioms V6M06.seal_iff
#print axioms V6M06.no_late_read
#print axioms V6M06.generation_pinned_replay_refines_pruned_tape
#print axioms V6M06.all_orders_and_retries
#print axioms V6M06.factorial_replay
#print axioms V6M06.multi_key_reopens
#print axioms V6M06.stale_prefix_and_aba
#print axioms V6M06.paired_tail
#print axioms V6M06.simultaneous_lower
#print axioms V6M06.six_look_budget
#print axioms V6M06.paired_row
#print axioms V6M06.paired_identity
#print axioms V6M06.quarter_iff
#print axioms V6M06.step_iff
#print axioms V6M06.append_retains_bits
#print axioms V6M06.retention_iff
#print axioms V6M06.paired_gain_lower_and_pinned_zero_bwt
#print axioms V6M06.attained_and_one_short
#print axioms V6M06.fair_label_obstruction
#print axioms V6M06.two_promotions_realizable
#print axioms V6M06.dependent_panel_failure
#print axioms V6M06.pinned_witness_and_swap
