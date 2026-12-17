import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Controlled Chernoff design and the stopped converse
All logarithms are natural. A probe is one paid draw on a finite positive
alphabet. A common controller may use its full history and randomize actions.
The menu is fixed as the error target decreases. No prior side channel.
-/
open Finset Filter Topology
noncomputable section
namespace V8M14
set_option autoImplicit false
set_option maxHeartbeats 800000

section
variable {I A Y : Type} [Fintype I] [Fintype A] [Fintype Y]

def simplex (X : Type) [Fintype X] : Set (X → ℝ) :=
  Set.Ici 0 ∩ {q | ∑ x, q x = 1}

theorem simplex_compact (X : Type) [Fintype X] : IsCompact (simplex X) := by
  refine IsCompact.of_isClosed_subset (s := Set.Icc (0 : X → ℝ) 1) isCompact_Icc
    (isClosed_Ici.inter (isClosed_eq (continuous_finsetSum _ fun x _ =>
      continuous_apply x) continuous_const)) ?_
  intro q h
  refine ⟨h.1, fun x => ?_⟩
  exact (single_le_sum (f := q) (fun a _ => h.1 a) (mem_univ x)).trans h.2.le

theorem uniform_mem [Nonempty A] :
    (fun _ : A => (Fintype.card A : ℝ)⁻¹) ∈ simplex A := by
  have hc : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => inv_nonneg.mpr hc.le, ?_⟩
  simp [hc.ne']

theorem support_nonempty {q : A → ℝ} (hq : q ∈ simplex A) : ∃ a, 0 < q a := by
  by_contra! hn
  have h := sum_nonpos (s := univ) (fun a _ => hn a)
  rw [hq.2] at h
  exact one_pos.not_ge h

/-- Full support prevents a zero denominator from silently changing the real KL. -/
structure Menu (I A Y : Type) [Fintype Y] where
  p : I → A → Y → ℝ
  pos : ∀ i a y, 0 < p i a y
  mass : ∀ i a, ∑ y, p i a y = 1

namespace Menu
variable (M : Menu I A Y)

def d (i j : I) (a : A) := ∑ y, M.p i a y * Real.log (M.p i a y / M.p j a y)

omit [Fintype I] [Fintype A] in
theorem kl_nonneg (i j : I) (a : A) : 0 ≤ M.d i j a := by
  have step (y : Y) : M.p i a y - M.p j a y ≤
      M.p i a y * Real.log (M.p i a y / M.p j a y) := by
    have hp := M.pos i a y
    have h := Real.log_le_sub_one_of_pos (div_pos (M.pos j a y) hp)
    rw [← inv_div, Real.log_inv] at h
    have u := mul_le_mul_of_nonneg_left h hp.le
    rw [mul_sub, inv_div, mul_div_cancel₀ _ hp.ne'] at u
    linarith
  have u := sum_le_sum (s := univ) (fun y _ => step y)
  rwa [sum_sub_distrib, M.mass, M.mass, sub_self] at u

def Identifiable : Prop := ∀ i j, j ≠ i → ∃ a, 0 < M.d i j a

variable [DecidableEq I] [Nontrivial I]

theorem rivals (i : I) : (univ.erase i).Nonempty := by
  obtain ⟨j,h⟩ := exists_ne i
  exact ⟨j, mem_erase.mpr ⟨h,mem_univ j⟩⟩

def info (i j : I) (q : A → ℝ) := ∑ a, q a * M.d i j a

def floorAt (i : I) (q : A → ℝ) :=
  (univ.erase i).inf' (rivals i) (fun j => M.info i j q)

theorem floor_le (i j : I) (q : A → ℝ) (h : j ≠ i) :
    M.floorAt i q ≤ M.info i j q :=
  inf'_le _ (mem_erase.mpr ⟨h, mem_univ j⟩)

theorem le_floor {i : I} {q : A → ℝ} {x : ℝ}
    (h : ∀ j, j ≠ i → x ≤ M.info i j q) : x ≤ M.floorAt i q :=
  le_inf' _ _ fun j hj => h j (mem_erase.mp hj).1

theorem floor_continuous (i : I) : Continuous (M.floorAt i) := by
  apply Continuous.finset_inf'_apply (f := fun j q => M.info i j q)
  exact fun _ _ => continuous_finsetSum _ fun a _ =>
    (continuous_apply a).mul continuous_const

variable [Nonempty A]

theorem has_optimizer (i : I) :
    ∃ q ∈ simplex A, IsMaxOn (M.floorAt i) (simplex A) q :=
  (simplex_compact A).exists_isMaxOn ⟨_, uniform_mem⟩ (M.floor_continuous i).continuousOn

def design (i : I) : A → ℝ := (M.has_optimizer i).choose
def rate (i : I) := M.floorAt i (M.design i)
def effective := univ.inf' univ_nonempty M.rate
def dstar := univ.sup' univ_nonempty fun i =>
  (univ.erase i).sup' (rivals i) fun j => univ.sup' univ_nonempty (M.d i j)

theorem design_mem (i : I) : M.design i ∈ simplex A := (M.has_optimizer i).choose_spec.1

theorem floor_le_rate (i : I) {q : A → ℝ} (hq : q ∈ simplex A) :
    M.floorAt i q ≤ M.rate i := (M.has_optimizer i).choose_spec.2 hq

theorem rate_le_info (i j : I) (h : j ≠ i) :
    M.rate i ≤ M.info i j (M.design i) := M.floor_le i j _ h

theorem rate_pos (idn : M.Identifiable) (i : I) : 0 < M.rate i := by
  let q := fun _ : A => (Fintype.card A : ℝ)⁻¹
  apply lt_of_lt_of_le _ (M.floor_le_rate i (q := q) uniform_mem)
  obtain ⟨j,hj,he⟩ := exists_mem_eq_inf' (rivals i) (fun j => M.info i j q)
  rw [floorAt, he]
  obtain ⟨a,ha⟩ := idn i j (mem_erase.mp hj).1
  have hp (b : A) : 0 < q b := by unfold q; positivity
  exact sum_pos' (fun b _ => mul_nonneg (hp b).le (M.kl_nonneg i j b))
    ⟨a,mem_univ _,mul_pos (hp a) ha⟩

theorem hardest : ∃ i, M.effective = M.rate i := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty M.rate
  exact ⟨i,hi⟩

theorem effective_pos (idn : M.Identifiable) : 0 < M.effective := by
  obtain ⟨i,h⟩ := M.hardest
  rw [h]
  exact M.rate_pos idn i

theorem d_le_star (i j : I) (h : j ≠ i) (a : A) : M.d i j a ≤ M.dstar := by
  unfold dstar
  apply le_trans _ (le_sup' _ (mem_univ i))
  apply le_trans _ (le_sup' _ (mem_erase.mpr ⟨h, mem_univ j⟩))
  exact le_sup' _ (mem_univ a)

theorem star_le {x : ℝ} (h : ∀ i j, j ≠ i → ∀ a, M.d i j a ≤ x) :
    M.dstar ≤ x :=
  sup'_le _ _ fun i _ => sup'_le _ _ fun j hj =>
    sup'_le _ _ fun a _ => h i j (mem_erase.mp hj).1 a

theorem info_le_star (i j : I) (h : j ≠ i) {q : A → ℝ} (hq : q ∈ simplex A) :
    M.info i j q ≤ M.dstar := by
  calc
    _ ≤ ∑ a, q a * M.dstar := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (M.d_le_star i j h a) (hq.1 a)
    _ = _ := by rw [← sum_mul, hq.2, one_mul]

theorem rate_le_star (i : I) : M.rate i ≤ M.dstar := by
  obtain ⟨j,h⟩ := exists_ne i
  exact (M.rate_le_info i j h).trans (M.info_le_star i j h (M.design_mem i))

def Saturates (i : I) (a : A) : Prop := ∀ j, j ≠ i → M.d i j a = M.dstar

/-- Equality forces every positive-weight action to be common to all maximizing sets. -/
theorem saturation_face (i : I) {q : A → ℝ} (hq : q ∈ simplex A) :
    M.floorAt i q = M.dstar ↔ ∀ a, 0 < q a → M.Saturates i a := by
  constructor
  · intro he a ha j h
    have eq : M.info i j q = ∑ b, q b * M.dstar := by
      rw [← sum_mul, hq.2, one_mul]
      exact le_antisymm (M.info_le_star i j h hq) (he ▸ M.floor_le i j q h)
    have aux := (sum_eq_sum_iff_of_le (s := univ) (fun b _ =>
      mul_le_mul_of_nonneg_left (M.d_le_star i j h b) (show 0 ≤ q b from hq.1 b))).mp eq
    exact mul_left_cancel₀ ha.ne' (aux a (mem_univ _))
  · intro hs
    refine le_antisymm ((M.floor_le_rate i hq).trans (M.rate_le_star i)) (M.le_floor ?_)
    intro j hj
    calc
      M.dstar = ∑ a, q a * M.dstar := by rw [← sum_mul, hq.2, one_mul]
      _ ≤ M.info i j q := by
        apply sum_le_sum
        intro a _
        rcases (show 0 ≤ q a from hq.1 a).eq_or_lt with hz|hp
        · simp [← hz]
        · rw [hs a hp j hj]

def point (a : A) : A → ℝ := by
  classical
  exact fun b => if b = a then 1 else 0

omit [Nonempty A] in
theorem point_mem (a : A) : point a ∈ simplex A := by
  classical
  exact ⟨fun b => by change 0 ≤ point a b; unfold point; split <;> norm_num, by simp [point]⟩

omit [Fintype I] [DecidableEq I] [Nontrivial I] [Nonempty A] in
theorem point_info (i j : I) (a : A) : M.info i j (point a) = M.d i j a := by
  classical
  simp [info, point]

theorem rate_eq_star_iff (i : I) : M.rate i = M.dstar ↔ ∃ a, M.Saturates i a := by
  constructor
  · intro he
    obtain ⟨a,ha⟩ := support_nonempty (M.design_mem i)
    exact ⟨a, (M.saturation_face i (M.design_mem i)).mp he a ha⟩
  · rintro ⟨a,ha⟩
    refine le_antisymm (M.rate_le_star i) (le_trans (M.le_floor ?_)
      (M.floor_le_rate i (point_mem a)))
    intro j hj
    rw [point_info, ha j hj]

theorem controlled_maxmin_eq_dstar_iff :
    M.effective = M.dstar ↔ ∀ i, ∃ a, ∀ j, j ≠ i → M.d i j a = M.dstar := by
  constructor
  · intro he i
    exact (M.rate_eq_star_iff i).mp (le_antisymm (M.rate_le_star i)
      (he ▸ (show M.effective ≤ M.rate i from inf'_le _ (mem_univ i))))
  · intro hs
    obtain ⟨i,hi⟩ := M.hardest
    exact hi.trans ((M.rate_eq_star_iff i).mpr (hs i))

theorem unique_at_ceiling (i : I) :
    (∃! q, q ∈ simplex A ∧ M.floorAt i q = M.dstar) ↔ ∃! a, M.Saturates i a := by
  have vertex (a : A) (ha : M.Saturates i a) : M.floorAt i (point a) = M.dstar := by
    apply (M.saturation_face i (point_mem a)).mpr
    intro b hb
    by_cases e : b = a
    · exact e.symm ▸ ha
    · simp [point, e] at hb
  constructor
  · rintro ⟨q,⟨hq,hf⟩,hu⟩
    obtain ⟨a,ha⟩ := support_nonempty hq
    have hs := (M.saturation_face i hq).mp hf a ha
    refine ⟨a,hs,fun b hb => ?_⟩
    have eq := (hu _ ⟨point_mem b,vertex b hb⟩).trans (hu _ ⟨point_mem a,vertex a hs⟩).symm
    by_contra hn
    have := congrFun eq b
    simp [point, hn] at this
  · rintro ⟨a,ha,hu⟩
    refine ⟨point a, ⟨point_mem a,vertex a ha⟩, ?_⟩
    rintro q ⟨hq,hf⟩
    have hz (b : A) (hne : b ≠ a) : q b = 0 :=
      le_antisymm (le_of_not_gt fun hp => hne (hu b ((M.saturation_face i hq).mp hf b hp)))
        (hq.1 b)
    funext b
    by_cases h : b = a
    · subst b
      have t : ∑ b, q b = 1 := hq.2
      rw [sum_eq_single a (fun b _ hn => hz b hn) (by simp)] at t
      simp [point, t]
    · simp [point, h, hz b h]

end Menu

end

/-! ### The adaptive experiment
The state may encode time and all previous actions and answers. A decision
is absorbing. An active state first samples the action, then the answer.
The action kernel and the transition map are shared across truths.
-/
variable {I A Y : Type} [Fintype A] [Fintype Y]

structure Policy (I A Y S : Type) [Fintype A] where
  halt : S → Option I
  mix : S → A → ℝ
  valid : ∀ s, mix s ∈ simplex A
  next : S → A → Y → S

namespace Policy
variable {S : Type} (P : Policy I A Y S) (M : Menu I A Y)

def avg (i : I) (s : S) (f : S → ℝ) :=
  ∑ a, P.mix s a * ∑ y, M.p i a y * f (P.next s a y)

theorem avg_mono (i : I) (s : S) {f g : S → ℝ} (h : ∀ x, f x ≤ g x) :
    P.avg M i s f ≤ P.avg M i s g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h _) (M.pos i a y).le) ((P.valid s).1 a)

theorem avg_const (i : I) (s : S) (c : ℝ) : P.avg M i s (fun _ => c) = c := by
  simp only [avg, ← sum_mul, M.mass, one_mul, show ∑ a, P.mix s a = 1 from (P.valid s).2]

theorem avg_add (i : I) (s : S) (f g : S → ℝ) :
    P.avg M i s (fun x => f x + g x) = P.avg M i s f + P.avg M i s g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_scale (i : I) (s : S) (c : ℝ) (f : S → ℝ) :
    P.avg M i s (fun x => c * f x) = c * P.avg M i s f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem avg_sum {X : Type} (i : I) (s : S) (t : Finset X) (f : S → X → ℝ) :
    P.avg M i s (fun x => ∑ b ∈ t, f x b) = ∑ b ∈ t, P.avg M i s (fun x => f x b) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm (s := t)]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Tangency of log at one, including the normalizing constant for the next state. -/
private theorem log_step {p q w z : ℝ} (hp : 0 < p) (hq : 0 < q) (hw : 0 < w) (hz : 0 < z) :
    p * Real.log w ≤ p * Real.log (p/q) + p * Real.log z + (q*w/z - p) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < q*w/(p*z) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq.ne' hw.ne',
    Real.log_mul hp.ne' hz.ne'] at h
  have u := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, mul_sub, show p * (q*w/(p*z)) = q*w/z by field_simp] at u
  rw [Real.log_div hp.ne' hq.ne']
  linarith

theorem avg_tilt (i j : I) (s : S) (f : S → ℝ) (hf : ∀ x, 1 ≤ f x) :
    P.avg M i s (fun x => Real.log (f x)) ≤
      M.info i j (P.mix s) + Real.log (P.avg M j s f) := by
  let z := P.avg M j s f
  have hz : 0 < z := zero_lt_one.trans_le ((P.avg_const M j s 1).symm.le.trans
    (P.avg_mono M j s hf))
  let g := fun a => ∑ y, M.p j a y * f (P.next s a y)
  have step (a : A) :
      (∑ y, M.p i a y * Real.log (f (P.next s a y))) ≤
      M.d i j a + Real.log z + (g a / z - 1) := by
    have u := sum_le_sum (s := univ) (fun y _ => log_step (M.pos i a y) (M.pos j a y)
      (zero_lt_one.trans_le (hf (P.next s a y))) hz)
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul, M.mass, one_mul,
      ← sum_div] at u
    exact u
  have u := sum_le_sum (s := univ) (fun a _ =>
    mul_le_mul_of_nonneg_left (step a) (show 0 ≤ P.mix s a from (P.valid s).1 a))
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
    ← mul_div_assoc] at u
  rw [← sum_mul, (P.valid s).2, one_mul, ← sum_div,
    show (∑ a, P.mix s a * g a) = z from rfl, div_self hz.ne', sub_self, add_zero] at u
  exact u

variable [DecidableEq I]

def hit (i k : I) : ℕ → S → ℝ
  | 0, s => if P.halt s = some k then 1 else 0
  | n+1, s => if P.halt s = none then P.avg M i s (hit i k n)
    else if P.halt s = some k then 1 else 0

def count (i : I) (a : A) : ℕ → S → ℝ
  | 0, _ => 0
  | n+1, s => if P.halt s = none then P.mix s a + P.avg M i s (count i a n) else 0

def result (i k : I) (s : S) := ⨆ n, P.hit M i k n s
def spent (i : I) (s : S) (a : A) := ⨆ n, P.count M i a n s
def mean (i : I) (s : S) := ∑ a, P.spent M i s a
def Integrable (s : S) := ∀ i a, BddAbove (Set.range fun n => P.count M i a n s)
def Good (s : S) (α : ℝ) := ∀ i, 1-α ≤ P.result M i i s

theorem hit_nonneg (i k : I) (n : ℕ) (s : S) : 0 ≤ P.hit M i k n s := by
  induction n generalizing s with
  | zero => rw [hit]; split <;> norm_num
  | succ n ih =>
    rw [hit]
    split
    · exact (P.avg_const M i s 0).symm.le.trans (P.avg_mono M i s ih)
    · split <;> norm_num

theorem hit_mono (i k : I) (s : S) : Monotone (fun n => P.hit M i k n s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero =>
    by_cases h : P.halt s = none
    · simpa only [hit, h, reduceCtorEq, ite_false, ite_true] using P.hit_nonneg M i k 1 s
    · simp [hit,h]
  | succ n ih =>
    by_cases h : P.halt s = none
    · simp only [hit, h, ite_true]
      exact P.avg_mono M i s ih
    · simp [hit,h]

omit [DecidableEq I] in
theorem count_mono (i : I) (a : A) (s : S) :
    Monotone (fun n => P.count M i a n s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero =>
    simp only [count, avg_const, add_zero]
    split
    · exact (P.valid s).1 a
    · exact le_rfl
  | succ n ih =>
    by_cases h : P.halt s = none
    · simp only [count, h, ite_true, add_le_add_iff_left]
      exact P.avg_mono M i s ih
    · simp [count,h]

omit [DecidableEq I] in
theorem count_limit {s : S} (hb : P.Integrable M s) (i : I) (a : A) :
    Tendsto (fun n => P.count M i a n s) atTop (𝓝 (P.spent M i s a)) :=
  tendsto_atTop_ciSup (P.count_mono M i a s) (hb i a)

omit [DecidableEq I] in
theorem spent_nonneg {s : S} (hb : P.Integrable M s) (i : I) (a : A) :
    0 ≤ P.spent M i s a :=
  (P.count_mono M i a s).ge_of_tendsto (P.count_limit M hb i a) 0

/-- Truncated duration counts one call per active step, including repeats. -/
def duration (i : I) : ℕ → S → ℝ
  | 0, _ => 0
  | n+1, x => if P.halt x = none then 1 + P.avg M i x (duration i n) else 0

omit [DecidableEq I] in
theorem duration_eq_sum (i : I) (n : ℕ) (s : S) :
    P.duration M i n s = ∑ a, P.count M i a n s := by
  induction n generalizing s with
  | zero => simp [duration,count]
  | succ n ih =>
    by_cases h : P.halt s = none
    · have rec_eq : P.duration M i n = fun x => ∑ a, P.count M i a n x := funext ih
      simp only [duration,count,h,ite_true,sum_add_distrib,rec_eq]
      rw [(P.valid s).2, P.avg_sum M i s univ (fun x a => P.count M i a n x)]
    · simp [duration,count,h]

omit [DecidableEq I] in
theorem mean_limit {s : S} (hb : P.Integrable M s) (i : I) :
    Tendsto (fun n => P.duration M i n s) atTop (𝓝 (P.mean M i s)) := by
  simp only [duration_eq_sum]
  exact tendsto_finsetSum _ fun a _ => P.count_limit M hb i a

variable [Fintype I]

theorem hit_mass (i : I) (n : ℕ) (s : S) : ∑ k, P.hit M i k n s ≤ 1 := by
  induction n generalizing s with
  | zero => cases h : P.halt s <;> simp [hit,h]
  | succ n ih =>
    cases h : P.halt s with
    | some k => simp [hit,h]
    | none =>
      simp only [hit, h, ite_true]
      rw [← P.avg_sum M i s univ (fun x k => P.hit M i k n x)]
      exact (P.avg_mono M i s ih).trans (P.avg_const M i s 1).le

theorem hit_limit (i k : I) (s : S) :
    Tendsto (fun n => P.hit M i k n s) atTop (𝓝 (P.result M i k s)) := by
  apply tendsto_atTop_ciSup (P.hit_mono M i k s)
  refine ⟨1, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (single_le_sum (f := fun j => P.hit M i j n s)
    (fun j _ => P.hit_nonneg M i j n s) (mem_univ k)).trans (P.hit_mass M i n s)

theorem result_nonneg (i k : I) (s : S) : 0 ≤ P.result M i k s :=
  ge_of_tendsto (P.hit_limit M i k s) (Eventually.of_forall fun n => P.hit_nonneg M i k n s)

theorem error_mass {s : S} {α : ℝ} (hg : P.Good M s α) (j : I) :
    ∑ i ∈ univ.erase j, P.result M j i s ≤ α := by
  have h : ∑ i, P.result M j i s ≤ 1 :=
    le_of_tendsto (tendsto_finsetSum _ fun i _ => P.hit_limit M j i s)
      (Eventually.of_forall fun n => P.hit_mass M j n s)
  rw [← sum_erase_add _ (fun i => P.result M j i s) (mem_univ j)] at h
  linarith [hg j]

omit [Fintype I] in
theorem cut_tilt (i j k : I) {t : ℝ} (ht : 1 ≤ t) (n : ℕ) (s : S) :
    Real.log t * P.hit M i k n s ≤ M.info i j (fun a => P.count M i a n s) +
      Real.log (1 + (t-1)*P.hit M j k n s) := by
  have base (x : S) :
      Real.log t * (if P.halt x = some k then 1 else 0) ≤
      M.info i j (fun _ => 0) +
      Real.log (1 + (t-1)*(if P.halt x = some k then 1 else 0)) := by
    split <;> simp [Menu.info, show 1 + (t - 1) = t by ring]
  induction n generalizing s with
  | zero => exact base s
  | succ n ih =>
    by_cases e : P.halt s = none
    · simp only [hit, count, e, ite_true]
      have h := P.avg_mono M i s ih
      rw [avg_scale, avg_add] at h
      have u := P.avg_tilt M i j s (fun x => 1 + (t-1)*P.hit M j k n x)
        (fun x => le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht)
          (P.hit_nonneg M j k n x)))
      rw [avg_add, avg_const, avg_scale] at u
      have chain :
          M.info i j (fun a => P.mix s a + P.avg M i s (P.count M i a n)) =
          M.info i j (P.mix s) +
            P.avg M i s (fun x => M.info i j (fun a => P.count M i a n x)) := by
        simp only [Menu.info, add_mul, sum_add_distrib]
        rw [P.avg_sum M i s univ (fun x a => P.count M i a n x * M.d i j a)]
        congr 1
        exact sum_congr rfl fun a _ => by
          simp only [mul_comm _ (M.d i j a), avg_scale]
      rw [chain]
      linarith
    · simp only [hit, count, e, ite_false]
      exact base s

theorem stopped_tilt {s : S} (hb : P.Integrable M s) (i j k : I) {t : ℝ} (ht : 1 ≤ t) :
    Real.log t * P.result M i k s ≤ M.info i j (P.spent M i s) +
      Real.log (1 + (t-1)*P.result M j k s) := by
  have pos : 0 < 1 + (t-1)*P.result M j k s :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr ht)
      (P.result_nonneg M j k s))
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (P.hit_limit M i k s))
    ((tendsto_finsetSum _ fun a _ => (P.count_limit M hb i a).mul tendsto_const_nhds).add
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul (P.hit_limit M j k s))).log pos.ne'))
  exact Eventually.of_forall fun n => P.cut_tilt M i j k ht n s

end Policy

/-! ### Optimal binary tilt, with the tangent retained for averaging -/

def binaryCost (α r : ℝ) :=
  (1-α)*Real.log ((1-α)/r) - α*Real.log ((1-r)/α)

def oddsTilt (α r : ℝ) := ((1-α)/r)*((1-r)/α)
def slope (α r : ℝ) := (oddsTilt α r - 1) / ((1-r)/α)

theorem tangent_converse {α r p w K : ℝ} (ha : 0 < α) (hu : α < 1/2)
    (hr : 0 < r) (hr' : r ≤ α) (hp : 1-α ≤ p) (hw : 0 ≤ w)
    (h : ∀ t : ℝ, 1 ≤ t → Real.log t * p ≤ K + Real.log (1+(t-1)*w)) :
    0 ≤ slope α r ∧ binaryCost α r ≤ K + slope α r * (w-r) := by
  have h1 : 0 < 1-α := by linarith
  have h2 : 0 < 1-r := by linarith
  have hz := div_pos h2 ha
  have ht : 1 ≤ oddsTilt α r := by
    rw [oddsTilt, div_mul_div_comm, le_div_iff₀ (by positivity : 0 < r*α)]
    nlinarith
  have ht' := sub_nonneg.mpr ht
  refine ⟨div_nonneg ht' hz.le, ?_⟩
  have hw' := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht' hw)
  have u := Real.log_le_sub_one_of_pos (div_pos hw' hz)
  rw [Real.log_div hw'.ne' hz.ne'] at u
  have eq : (1+(oddsTilt α r-1)*w) / ((1-r)/α) - 1 = slope α r * (w-r) := by
    unfold slope oddsTilt
    field_simp
    ring
  rw [eq] at u
  have l := (mul_le_mul_of_nonneg_left hp (Real.log_nonneg ht)).trans (h _ ht)
  have e : Real.log (oddsTilt α r) = Real.log ((1-α)/r) + Real.log ((1-r)/α) :=
    Real.log_mul (div_pos h1 hr).ne' hz.ne'
  rw [e] at l
  unfold binaryCost
  linarith

def pairCost (α : ℝ) := (1-2*α)*Real.log ((1-α)/α)

theorem pairCost_pos {α : ℝ} (ha : 0 < α) (hu : α < 1/2) : 0 < pairCost α :=
  mul_pos (by linarith) (Real.log_pos ((one_lt_div ha).mpr (by linarith)))

namespace Policy
variable {S : Type} [DecidableEq I] [Fintype I] (P : Policy I A Y S) (M : Menu I A Y)
variable {s : S} {α : ℝ}

theorem event_bound (hb : P.Integrable M s) (hg : P.Good M s α)
    (ha : 0 < α) (hu : α < 1/2) {r : ℝ} (hr : 0 < r) (hr' : r ≤ α) (i j : I) :
    0 ≤ slope α r ∧ binaryCost α r ≤
      M.info i j (P.spent M i s) + slope α r * (P.result M j i s - r) :=
  tangent_converse ha hu hr hr' (hg i) (P.result_nonneg M j i s)
    fun _ ht => P.stopped_tilt M hb i j i ht

theorem pair_converse (hb : P.Integrable M s) (hg : P.Good M s α)
    (ha : 0 < α) (hu : α < 1/2) (i j : I) (h : j ≠ i) :
    pairCost α ≤ M.info i j (P.spent M i s) := by
  have hr := (single_le_sum (f := fun k => P.result M j k s)
    (fun k _ => P.result_nonneg M j k s) (mem_erase.mpr ⟨h.symm,mem_univ i⟩)).trans
    (P.error_mass M hg j)
  obtain ⟨hs,u⟩ := P.event_bound M hb hg ha hu ha le_rfl i j
  have e : pairCost α = binaryCost α α := by unfold pairCost binaryCost; ring
  rw [e]
  exact u.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hr)))

/-- Even one unseparated ordered pair rules out an accurate finite-mean experiment. -/
theorem identification_necessary (hb : P.Integrable M s) (hg : P.Good M s α)
    (ha : 0 < α) (hu : α < 1/2) : M.Identifiable := by
  intro i j h
  by_contra! hn
  have he := (pairCost_pos ha hu).trans_le (P.pair_converse M hb hg ha hu i j h)
  exact he.not_ge (sum_nonpos fun a _ =>
    mul_nonpos_of_nonneg_of_nonpos (P.spent_nonneg M hb i a) (hn a))

variable [Nontrivial I] [Nonempty A]

def worst (s : S) := univ.sup' univ_nonempty (fun i => P.mean M i s)

theorem pointwise_converse (hb : P.Integrable M s) (hg : P.Good M s α)
    (ha : 0 < α) (hu : α < 1/2) (i : I) :
    pairCost α ≤ P.mean M i s * M.rate i := by
  let T := P.mean M i s
  have hn := P.spent_nonneg M hb i
  have ht : 0 < T := by
    obtain ⟨j,hj⟩ := exists_ne i
    have h := (pairCost_pos ha hu).trans_le (P.pair_converse M hb hg ha hu i j hj)
    by_contra! h0
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun a _ => hn a)).mp
      (le_antisymm h0 (sum_nonneg fun a _ => hn a))
    simp [Menu.info, fun a => hz a (mem_univ a)] at h
  let q := fun a => P.spent M i s a / T
  have hq : q ∈ simplex A := by
    refine ⟨fun a => div_nonneg (hn a) ht.le, ?_⟩
    change (∑ a, P.spent M i s a / T) = 1
    rw [← sum_div, show ∑ a, P.spent M i s a = T from rfl, div_self ht.ne']
  rw [mul_comm, ← div_le_iff₀ ht]
  apply le_trans _ (M.floor_le_rate i hq)
  apply M.le_floor
  intro j hj
  have e : M.info i j q = M.info i j (P.spent M i s) / T := by
    simp only [Menu.info, q, div_mul_eq_mul_div, sum_div]
  rw [e]
  exact div_le_div_of_nonneg_right (P.pair_converse M hb hg ha hu i j hj) ht.le

theorem worst_converse (hb : P.Integrable M s) (hg : P.Good M s α)
    (ha : 0 < α) (hu : α < 1/2) (idn : M.Identifiable) :
    pairCost α / M.effective ≤ P.worst M s := by
  obtain ⟨i,hi⟩ := M.hardest
  apply le_trans _ (show P.mean M i s ≤ P.worst M s from le_sup' (fun k => P.mean M k s) (mem_univ i))
  rw [div_le_iff₀ (M.effective_pos idn),hi]
  exact P.pointwise_converse M hb hg ha hu i

/-- The same tilt works for the rare output and for the uniform mean. -/
theorem stopped_uniform_rare_kl_converse (hb : P.Integrable M s) (hg : P.Good M s α)
    (ha : 0 < α) (hu : α < 1/2) :
    let r := α / ((Fintype.card I : ℝ)-1)
    (∀ j, ∃ i ≠ j, P.result M j i s ≤ r ∧
      binaryCost α r ≤ M.info i j (P.spent M i s)) ∧
    binaryCost α r ≤ ((∑ i, P.mean M i s) / Fintype.card I) * M.dstar := by
  let m := (Fintype.card I : ℝ)
  let r := α / (m-1)
  have hm : 2 ≤ m := by
    unfold m
    exact_mod_cast (show 2 ≤ Fintype.card I from Fintype.one_lt_card)
  have hk : 0 < m-1 := by linarith
  have hr := div_pos ha hk
  have hle : r ≤ α := div_le_self ha.le (by linarith)
  have card (j : I) : ((univ.erase j).card : ℝ) = m-1 := by
    simp [m, card_erase_of_mem, Nat.cast_sub (show 1 ≤ Fintype.card I from Fintype.card_pos)]
  have total (j : I) : (∑ _i ∈ univ.erase j, r) = α := by
    rw [sum_const,nsmul_eq_mul,card]
    exact mul_div_cancel₀ _ hk.ne'
  change (∀ j, ∃ i ≠ j, P.result M j i s ≤ r ∧
    binaryCost α r ≤ M.info i j (P.spent M i s)) ∧
    binaryCost α r ≤ ((∑ i, P.mean M i s) / m) * M.dstar
  constructor
  · intro j
    obtain ⟨i,hi,h⟩ := exists_le_of_sum_le (Menu.rivals j)
      ((P.error_mass M hg j).trans (total j).ge)
    obtain ⟨hs,u⟩ := P.event_bound M hb hg ha hu hr hle i j
    exact ⟨i,(mem_erase.mp hi).1,h,u.trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h)))⟩
  let cost := fun i => P.mean M i s * M.dstar
  have col (j : I) : (m-1)*binaryCost α r ≤ (∑ i, cost i) - cost j := by
    have term (i : I) (hi : i ∈ univ.erase j) :
        binaryCost α r ≤ cost i + slope α r * (P.result M j i s - r) := by
      apply (P.event_bound M hb hg ha hu hr hle i j).2.trans
      apply add_le_add_left
      unfold cost mean
      rw [sum_mul]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (M.d_le_star i j (mem_erase.mp hi).1.symm a) (P.spent_nonneg M hb i a)
    have u := sum_le_sum term
    rw [sum_const, nsmul_eq_mul, card, sum_add_distrib, ← mul_sum, sum_sub_distrib, total] at u
    have hs := (P.event_bound M hb hg ha hu hr hle j j).1
    have h := mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (P.error_mass M hg j))
    rw [← sum_erase_add _ cost (mem_univ j),add_sub_cancel_right]
    exact u.trans (add_le_of_nonpos_right h)
  have u := sum_le_sum (s := univ) (fun j _ => col j)
  rw [sum_const, nsmul_eq_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at u
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < m by linarith), sum_mul]
  apply le_of_mul_le_mul_left _ hk
  change (m-1)*(binaryCost α r*m) ≤ (m-1)*∑ i, cost i
  change m*((m-1)*binaryCost α r) ≤ m*(∑ i, cost i) - ∑ i, cost i at u
  linarith

end Policy

/-- The relative finite-error correction tends to one at fixed population size. -/
theorem pair_ratio_limit {m : ℝ} (hm : 0 < m) :
    Tendsto (fun α => pairCost α / Real.log (m/α)) (𝓝[>] 0) (𝓝 1) := by
  have hid : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have big : Tendsto (fun α : ℝ => Real.log (m/α)) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [self_mem_nhdsWithin, (tendsto_atBot.1 Real.tendsto_log_nhdsGT_zero
      (Real.log m-b))] with α hα h
    have ha : 0 < α := hα
    rw [Real.log_div hm.ne' ha.ne']
    linarith
  have num : Tendsto (fun α : ℝ => Real.log m - Real.log (1-α)) (𝓝[>] 0)
      (𝓝 (Real.log m - Real.log (1-0))) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.sub hid).log (by norm_num))
  have prod := (tendsto_const_nhds (x := (1:ℝ)) |>.sub
    ((tendsto_const_nhds (x := (2:ℝ))).mul hid)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub (num.div_atTop big))
  simp only [mul_zero,sub_zero,one_mul] at prod
  refine prod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hid.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    big.eventually (eventually_gt_atTop 0)] with α hα hu hl
  have ha : 0 < α := hα
  have hx : 0 < 1-α := sub_pos.mpr hu
  have hn := hl.ne'
  rw [Real.log_div hm.ne' ha.ne'] at hn
  simp only [pairCost, Real.log_div hm.ne' ha.ne', Real.log_div hx.ne' ha.ne']
  field_simp
  ring

variable [DecidableEq I] [Fintype I] [Nontrivial I] [Nonempty A]

/-- Worst means attainable by finite-mean accurate policies with arbitrary state. -/
def budgets (M : Menu I A Y) (α : ℝ) : Set ℝ :=
  {b | ∃ (S : Type) (P : Policy I A Y S) (s : S),
    P.Integrable M s ∧ P.Good M s α ∧ b = P.worst M s}

theorem minimax_finite (M : Menu I A Y) (idn : M.Identifiable)
    {α : ℝ} (ha : 0 < α) (hu : α < 1/2) (feas : (budgets M α).Nonempty) :
    pairCost α / M.effective ≤ sInf (budgets M α) := by
  apply le_csInf feas
  rintro _ ⟨_,P,s,hb,hg,rfl⟩
  exact P.worst_converse M hb hg ha hu idn

/-- Every constant below the reciprocal effective rate is eventually a lower bound.
Feasibility avoids assigning a finite infimum to the empty set. -/
theorem minimax_asymptotic (M : Menu I A Y) (idn : M.Identifiable) {c : ℝ}
    (hc : c < 1 / M.effective) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, (budgets M α).Nonempty →
      c < sInf (budgets M α) / Real.log ((Fintype.card I : ℝ)/α) := by
  have hm : (2:ℝ) ≤ Fintype.card I := by
    exact_mod_cast (show 2 ≤ Fintype.card I from Fintype.one_lt_card)
  have h := (pair_ratio_limit (m := (Fintype.card I : ℝ)) (by linarith)).div_const M.effective
  have hid : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    h.eventually (lt_mem_nhds hc)] with α hα hu hlo
  intro feas
  have ha : 0 < α := hα
  have hu' : α < 1/2 := hu
  have hpos := Real.log_pos ((one_lt_div ha).mpr (show α < Fintype.card I by linarith))
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right (minimax_finite M idn ha hu' feas) hpos.le)
  rw [div_right_comm]
  exact hlo

/-! ### Realized BSC menus
The faithful symbol has probability 4/5. Neither the divergence matrix
nor the value of the game is supplied as an assumption.
-/
namespace Examples
def gap := (3/5 : ℝ) * Real.log 4

theorem gap_pos : 0 < gap := mul_pos (by norm_num) (Real.log_pos (by norm_num))

def bits {X B : Type} (code : X → B → Bool) : Menu X B Bool where
  p i a y := if y = code i a then 4/5 else 1/5
  pos _ _ _ := by split <;> norm_num
  mass i a := by cases e : code i a <;> norm_num

theorem bits_kl {X B : Type} (code : X → B → Bool) (i j : X) (a : B) :
    (bits code).d i j a = if code i a = code j a then 0 else gap := by
  have inv : Real.log ((1:ℝ)/4) = -Real.log 4 := by rw [one_div, Real.log_inv]
  cases hi : code i a <;> cases hj : code j a <;>
    norm_num [Menu.d,bits,hi,hj,gap] <;> rw [inv] <;> ring

theorem bits_ceiling {X B : Type} [Fintype X] [Fintype B] [DecidableEq X]
    [Nontrivial X] [Nonempty B] (code : X → B → Bool)
    (sep : ∀ i j, j ≠ i → ∃ a, code i a ≠ code j a) :
    (bits code).Identifiable ∧ (bits code).dstar = gap := by
  have h (i j : X) (hne : j ≠ i) : ∃ a, (bits code).d i j a = gap := by
    obtain ⟨a,ha⟩ := sep i j hne
    exact ⟨a, by rw [bits_kl,ite_eq_right ha]⟩
  constructor
  · intro i j hne
    obtain ⟨a,ha⟩ := h i j hne
    exact ⟨a, ha.symm ▸ gap_pos⟩
  · apply le_antisymm
    · apply Menu.star_le
      intro i j _ a
      rw [bits_kl]
      split
      · exact gap_pos.le
      · exact le_rfl
    · obtain ⟨j,i,hne⟩ := exists_pair_ne X
      obtain ⟨a,ha⟩ := h i j hne
      exact ha.ge.trans ((bits code).d_le_star i j hne a)

def singletonMenu (X : Type) [DecidableEq X] : Menu X X Bool :=
  bits (fun i a => decide (i = a))

theorem singleton_exact (X : Type) [Fintype X] [DecidableEq X] [Nontrivial X] :
    (singletonMenu X).Identifiable ∧ (singletonMenu X).dstar = gap ∧
    (singletonMenu X).effective = gap := by
  obtain ⟨idn,hd⟩ := bits_ceiling (fun i a : X => decide (i = a))
    (fun i j h => ⟨i,by simp [h]⟩)
  refine ⟨idn,hd,Eq.trans ((singletonMenu X).controlled_maxmin_eq_dstar_iff.mpr ?_) hd⟩
  intro i
  refine ⟨i,fun j h => ?_⟩
  unfold singletonMenu
  rw [hd,bits_kl]
  simp [h]

theorem pair_and_trio_realized_witnesses :
    0 < gap ∧
    ((singletonMenu (Fin 2)).Identifiable ∧ (singletonMenu (Fin 2)).dstar = gap ∧
      (singletonMenu (Fin 2)).effective = gap) ∧
    ((singletonMenu (Fin 3)).Identifiable ∧ (singletonMenu (Fin 3)).dstar = gap ∧
      (singletonMenu (Fin 3)).effective = gap) :=
  ⟨gap_pos, singleton_exact _, singleton_exact _⟩

def splitCode (i : Fin 3) (a : Bool) := decide (i = if a then 2 else 1)
def splitMenu := bits splitCode

theorem split_identified : splitMenu.Identifiable ∧ splitMenu.dstar = gap := by
  apply bits_ceiling
  decide

theorem split_payoffs (q : Bool → ℝ) :
    splitMenu.info 0 1 q = q false * gap ∧ splitMenu.info 0 2 q = q true * gap := by
  norm_num [Menu.info,splitMenu,bits_kl,splitCode]

theorem split_outer (i : Fin 3) (hi : i ≠ 0) : splitMenu.rate i = gap := by
  rw [← split_identified.2, Menu.rate_eq_star_iff]
  refine ⟨decide (i = 2), fun j hj => ?_⟩
  rw [split_identified.2,splitMenu,bits_kl]
  have sep : ∀ u v : Fin 3, u ≠ 0 → v ≠ u →
      splitCode u (decide (u = 2)) ≠ splitCode v (decide (u = 2)) := by decide
  exact ite_eq_right (sep i j hi hj)

theorem split_half : splitMenu.rate 0 = gap/2 := by
  apply le_antisymm
  · let q := splitMenu.design 0
    have h : q true + q false = 1 := by
      have u : ∑ b, q b = 1 := (splitMenu.design_mem 0).2
      simpa using u
    obtain ⟨l,r⟩ := split_payoffs q
    have hl := (splitMenu.rate_le_info 0 1 (by decide)).trans l.le
    have hr := (splitMenu.rate_le_info 0 2 (by decide)).trans r.le
    linarith [congrArg (fun x => x * gap) h]
  · let q := fun _ : Bool => (1/2 : ℝ)
    have hq : q ∈ simplex Bool := by
      refine ⟨fun _ => show (0:ℝ) ≤ 1/2 by norm_num, ?_⟩
      change ∑ b, q b = 1
      norm_num [q]
    apply le_trans _ (splitMenu.floor_le_rate 0 hq)
    apply Menu.le_floor
    intro j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · change gap/2 ≤ splitMenu.info 0 1 q
      rw [(split_payoffs q).1]
      unfold q
      exact le_of_eq (by ring)
    · change gap/2 ≤ splitMenu.info 0 2 q
      rw [(split_payoffs q).2]
      unfold q
      exact le_of_eq (by ring)

theorem split_unique {q : Bool → ℝ} (hq : q ∈ simplex Bool) :
    splitMenu.floorAt 0 q = splitMenu.rate 0 ↔ ∀ a, q a = 1/2 := by
  have h : q true + q false = 1 := by
    have u : ∑ b, q b = 1 := hq.2
    simpa using u
  have lower (b : Bool) (hb : splitMenu.floorAt 0 q ≤ q b * gap)
      (e : splitMenu.floorAt 0 q = splitMenu.rate 0) : 1/2 ≤ q b := by
    rw [e,split_half] at hb
    apply le_of_mul_le_mul_right _ gap_pos
    linarith
  have l := (splitMenu.floor_le 0 1 q (by decide)).trans (split_payoffs q).1.le
  have r := (splitMenu.floor_le 0 2 q (by decide)).trans (split_payoffs q).2.le
  constructor
  · intro e a
    cases a <;> linarith [lower false l e, lower true r e]
  · intro half
    apply le_antisymm (splitMenu.floor_le_rate 0 hq)
    rw [split_half]
    apply Menu.le_floor
    intro j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · change gap/2 ≤ splitMenu.info 0 1 q
      rw [(split_payoffs q).1,half]
      exact le_of_eq (by ring)
    · change gap/2 ≤ splitMenu.info 0 2 q
      rw [(split_payoffs q).2,half]
      exact le_of_eq (by ring)

theorem three_way_split_obstruction :
    splitMenu.Identifiable ∧ splitMenu.dstar = gap ∧
    splitMenu.effective = gap/2 ∧ splitMenu.effective < splitMenu.dstar ∧
    1 / splitMenu.effective = 2 / splitMenu.dstar ∧
    ∀ q ∈ simplex Bool, splitMenu.floorAt 0 q < splitMenu.dstar := by
  have he : splitMenu.effective = gap/2 := by
    apply le_antisymm ((inf'_le splitMenu.rate (mem_univ 0)).trans split_half.le)
    apply le_inf'
    intro i _
    by_cases h : i = 0
    · rw [h,split_half]
    rw [split_outer i h]
    linarith [gap_pos]
  have lt : gap/2 < splitMenu.dstar := by rw [split_identified.2]; linarith [gap_pos]
  refine ⟨split_identified.1,split_identified.2,he,he.trans_lt lt,?_,?_⟩
  · rw [he,split_identified.2]
    ring
  · intro q hq
    exact (splitMenu.floor_le_rate 0 hq).trans_lt (split_half.trans_lt lt)


theorem split_obstruction {S : Type} (P : Policy (Fin 3) Bool Bool S) (s : S)
    {α : ℝ} (ha : 0 < α) (hu : α < 1/2)
    (hb : P.Integrable splitMenu s) (hg : P.Good splitMenu s α) :
    pairCost α / gap < 2 * pairCost α / gap ∧
    2 * pairCost α / gap ≤ P.worst splitMenu s := by
  have h := P.worst_converse splitMenu hb hg ha hu three_way_split_obstruction.1
  rw [three_way_split_obstruction.2.2.1] at h
  constructor
  · rw [div_lt_div_iff_of_pos_right gap_pos]
    linarith [pairCost_pos ha hu]
  · rwa [show 2 * pairCost α / gap = pairCost α / (gap/2) by ring]

/-- Query x and then y if necessary. The two active states are none and some none. -/
def twoChecks {X : Type} [Fintype X] (x y z : X) :
    Policy X X Bool (Option (Option X)) where
  halt s := s.join
  mix s := Menu.point (if s.isSome then y else x)
  valid _ := Menu.point_mem _
  next s _ b := if s.isSome then some (some (if b then y else z))
    else if b then some (some x) else some none

theorem twoChecks_finite {X : Type} [Fintype X] [DecidableEq X] (x y z : X) :
    (twoChecks x y z).Integrable (singletonMenu X) none := by
  let P := twoChecks x y z
  let M := singletonMenu X
  have hp (s) (a) : P.mix s a ≤ 1 := by
    exact (single_le_sum (f := P.mix s) (fun b _ => (P.valid s).1 b) (mem_univ a)).trans
      (P.valid s).2.le
  intro i a
  have leaf (n : ℕ) (k : X) : P.count M i a n (some (some k)) = 0 := by
    cases n <;> simp [Policy.count,P,twoChecks]
  have mid (n : ℕ) : P.count M i a n (some none) ≤ 1 := by
    cases n with
    | zero => simp [Policy.count]
    | succ n =>
      rw [Policy.count,ite_eq_left (show P.halt (some none) = none from rfl)]
      have h : P.avg M i (some none) (P.count M i a n) = 0 := by
        unfold Policy.avg
        have eq (b : X) (v : Bool) : P.count M i a n (P.next (some none) b v) = 0 :=
          leaf n (if v then y else z)
        simp [eq]
      rw [h,add_zero]
      exact hp _ _
  refine ⟨2, ?_⟩
  rintro _ ⟨n,rfl⟩
  change P.count M i a n none ≤ 2
  cases n with
  | zero => norm_num [Policy.count]
  | succ n =>
    rw [Policy.count,ite_eq_left (show P.halt none = none from rfl)]
    have h : P.avg M i none (P.count M i a n) ≤ 1 := by
      rw [← P.avg_const M i none 1]
      unfold Policy.avg
      apply sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_left _ ((P.valid none).1 b)
      apply sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (M.pos i b v).le
      cases v
      · exact mid n
      · exact (leaf n x).le.trans zero_le_one
    linarith [hp none a]

theorem pair_and_trio_stopped :
    (budgets (singletonMenu (Fin 2)) (1/5)).Nonempty ∧
    (budgets (singletonMenu (Fin 3)) (9/25)).Nonempty := by
  constructor
  · let P := twoChecks (0 : Fin 2) 1 1
    let M := singletonMenu (Fin 2)
    refine ⟨_, _, P, none, twoChecks_finite _ _ _, ?_, rfl⟩
    intro i
    apply le_trans _ ((P.hit_mono M i i none).ge_of_tendsto (P.hit_limit M i i none) 2)
    fin_cases i <;> norm_num [P,M,Policy.hit,Policy.avg,twoChecks,Menu.point,singletonMenu,bits,
      Fin.sum_univ_two]
  · let P := twoChecks (0 : Fin 3) 1 2
    let M := singletonMenu (Fin 3)
    refine ⟨_, _, P, none, twoChecks_finite _ _ _, ?_, rfl⟩
    intro i
    apply le_trans _ ((P.hit_mono M i i none).ge_of_tendsto (P.hit_limit M i i none) 2)
    fin_cases i <;> norm_num [P,M,Policy.hit,Policy.avg,twoChecks,Menu.point,singletonMenu,bits,
      Fin.sum_univ_succ]

end Examples

end V8M14
