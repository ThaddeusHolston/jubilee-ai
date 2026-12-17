import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace JubileeV6.M08
open Real

/- x is rival minus target. At x = 0 the target has NOT won.
   b is the directional budget in nats, 8 on the centered binary ray.
   K is KL(e_target || softmax) after removal of the common logit. -/
def K (x : ℝ) := log (1 + exp x)
def cap (b x : ℝ) := b / (1 + exp (-x))
def cost (t x : ℝ) := (x - t) * (1 + exp (-x))

private theorem cost_strict {t x y : ℝ} (ht : 0 ≤ t) (hx : t ≤ x) (h : x < y) :
    cost t x < cost t y := by
  have he : exp (-x) - exp (-y) ≤ (y-x) * exp (-x) := by
    have g := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos (-x)).le
    rw [← exp_add, show x-y + -x = -y by ring] at g
    linarith
  have ha : (x-t) * exp (-x) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    linarith [add_one_le_exp x]
  have hb := mul_lt_mul_of_pos_left ha (sub_pos.mpr h)
  have hc := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hx)
  unfold cost
  linarith [mul_pos (sub_pos.mpr h) (exp_pos (-y))]

open Classical in
def next (b t : ℝ) : ℝ :=
  if h : ∃ y, t < y ∧ cost t y = b then h.choose else t

def front (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => next b (front b n)

private theorem root_spec {b t : ℝ} (hb : 0 < b) :
    t < next b t ∧ cost t (next b t) = b := by
  have h : ∃ y, t < y ∧ cost t y = b := by
    have hc : Continuous (cost t) := (continuous_id.sub continuous_const).mul
      (continuous_const.add (Real.continuous_exp.comp continuous_id.neg))
    have ha : cost t t ≤ b := by simpa [cost] using hb.le
    have hz : b ≤ cost t (t+b) := by
      unfold cost
      linarith [mul_pos hb (exp_pos (-(t+b)))]
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc (show t ≤ t+b by linarith)
      hc.continuousOn (Set.mem_Icc.mpr ⟨ha,hz⟩)
    refine ⟨y,lt_of_le_of_ne hy.1 ?_,he⟩
    rintro rfl
    simp [cost] at he
    linarith
  unfold next
  rw [dite_eq_left h]
  exact h.choose_spec

theorem front_inc {b : ℝ} (hb : 0 < b) (n : ℕ) :
    front b n < front b (n+1) := (root_spec hb).1

theorem front_nonneg {b : ℝ} (hb : 0 < b) (n : ℕ) : 0 ≤ front b n :=
  (strictMono_nat_of_lt_succ (front_inc hb)).monotone (Nat.zero_le n)

theorem front_step {b : ℝ} (hb : 0 < b) (n : ℕ) :
    front b (n+1) - front b n = cap b (front b (n+1)) := by
  rw [cap, eq_div_iff (by positivity)]
  exact (root_spec hb).2

theorem frontier_iff {b : ℝ} (hb : 0 < b) (n : ℕ) (x : ℝ) :
    x < front b (n+1) ↔ x - front b n < cap b x := by
  have hn := front_nonneg hb n
  have hi := front_inc hb n
  have he : cost (front b n) (front b (n+1)) = b := (root_spec hb).2
  rw [cap, lt_div_iff₀ (by positivity)]
  change x < front b (n+1) ↔ cost (front b n) x < b
  constructor
  · intro h
    rcases le_total (front b n) x with hx | hx
    · exact (cost_strict hn hx h).trans_eq he
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hx) (by positivity)) hb
  · intro h
    by_contra! hx
    rcases hx.eq_or_lt with e | e
    · rw [← e, he] at h
      exact lt_irrefl _ h
    · exact (not_lt_of_ge (he.ge.trans (cost_strict hn hi.le e).le)) h

/- A list records margin increments. Valid includes the *actual* KL check. -/
def Valid (b : ℝ) : ℝ → List ℝ → Prop
  | x, [] => x < 0
  | x, h :: hs => 0 < h ∧ h < cap b x ∧ K (x-h) < K x ∧ Valid b (x-h) hs

/- Retain a fraction (n+1)/(n+2) of the current feasibility slack.
   Repeated midpoints would halve it on every long saturated prefix. -/
def move (b x : ℝ) (n : ℕ) :=
  (cap b x * ((n:ℝ)+1) + max 0 (x - front b n)) / ((n:ℝ)+2)

theorem move_inside {b x : ℝ} {n : ℕ} (hm : max 0 (x-front b n) < cap b x) :
    0 < move b x n ∧ move b x n < cap b x ∧ x - move b x n < front b n := by
  have hl : max 0 (x-front b n) < move b x n := by
    rw [move, lt_div_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_right hm (by positivity : (0:ℝ) < (n:ℝ)+1)]
  refine ⟨(le_max_left _ _).trans_lt hl, ?_, ?_⟩
  · rw [move, div_lt_iff₀ (by positivity)]
    linarith
  · linarith [le_max_right (0:ℝ) (x-front b n)]

def plan (b : ℝ) : ℕ → ℝ → List ℝ
  | 0, _ => []
  | n+1, x => move b x n :: plan b n (x - move b x n)

theorem schedule {b : ℝ} (hb : 0 < b) (n : ℕ) (x : ℝ) (h : x < front b n) :
    (plan b n x).length = n ∧ Valid b x (plan b n x) := by
  induction n generalizing x with
  | zero => exact ⟨rfl,h⟩
  | succ n ih =>
    have hc : 0 < cap b x := by unfold cap; positivity
    have hm := max_lt hc ((frontier_iff hb n x).mp h)
    obtain ⟨h1,h2,h3⟩ := move_inside hm
    obtain ⟨hl,hv⟩ := ih _ h3
    rw [plan, List.length_cons, hl, Valid]
    exact ⟨rfl,h1,h2,Real.log_lt_log (by positivity)
      (add_lt_add_right (Real.exp_lt_exp.mpr (by linarith : x - move b x n < x)) 1),hv⟩

theorem necessity {b x : ℝ} (hb : 0 < b) {hs : List ℝ} (h : Valid b x hs) :
    x < front b hs.length := by
  induction hs generalizing x with
  | nil => exact h
  | cons a l ih =>
    rw [Valid] at h
    rw [List.length_cons, frontier_iff hb]
    linarith [ih h.2.2.2, h.2.1]

theorem exact_reach {b : ℝ} (hb : 0 < b) (x : ℝ) (n : ℕ) :
    (∃ hs, hs.length = n ∧ Valid b x hs) ↔ x < front b n := by
  constructor
  · rintro ⟨hs,rfl,h⟩
    exact necessity hb h
  · exact fun h => ⟨_,schedule hb n x h⟩

theorem least_iff {b : ℝ} (hb : 0 < b) (x : ℝ) (n : ℕ) :
    IsLeast {k | ∃ hs, hs.length = k ∧ Valid b x hs} (n+1) ↔
      front b n ≤ x ∧ x < front b (n+1) := by
  constructor
  · intro h
    exact ⟨le_of_not_gt (fun hx => Nat.not_succ_le_self n
      (h.2 ((exact_reach hb x n).2 hx))), (exact_reach hb x _).1 h.1⟩
  · rintro ⟨h1,h2⟩
    refine ⟨(exact_reach hb x _).2 h2, ?_⟩
    intro k hk
    have h := (exact_reach hb x k).1 hk
    exact Nat.succ_le_of_lt ((strictMono_nat_of_lt_succ (front_inc hb)).lt_iff_lt.mp
      (h1.trans_lt h))

/- Binary engine seam. u and v are actual target and rival increments.
   Gram = half the squared norm. 2*relief = 2*(u-v)*p_rival. -/
def GramOK (x u v : ℝ) := (u^2 + v^2)/2 < 2*(u-v)/(1+exp (-x))

theorem ray_iff (x u v α : ℝ) (hdir : v < u) (ha : 0 < α) :
    GramOK x (α*u) (α*v) ↔
      α*(u-v) < cap (4*(u-v)^2/(u^2+v^2)) x := by
  have he : 0 < u^2+v^2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hdir),sq_nonneg (u+v)]
  unfold GramOK cap
  rw [div_lt_div_iff₀ (by norm_num) (by positivity), lt_div_iff₀ (by positivity),
    lt_div_iff₀ he]
  have hp := mul_pos ha (sub_pos.mpr hdir)
  constructor
  · intro h
    apply (mul_lt_mul_iff_right₀ ha).mp
    linarith [mul_lt_mul_of_pos_right h (sub_pos.mpr hdir)]
  · intro h
    apply (mul_lt_mul_iff_left₀ (sub_pos.mpr hdir)).mp
    linarith [mul_lt_mul_of_pos_left h ha]

theorem centered_iff (x h : ℝ) :
    GramOK x (h/2) (-h/2) ↔ 0 < h ∧ h < cap 8 x := by
  unfold GramOK cap
  rw [lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  constructor
  · intro ht
    have hp : 0 < h := by
      linarith [sq_nonneg h, mul_nonneg (sq_nonneg h) (exp_pos (-x)).le]
    exact ⟨hp,(mul_lt_mul_iff_right₀ hp).mp (by linarith)⟩
  · rintro ⟨hp,hm⟩
    linarith [mul_lt_mul_of_pos_left hm hp]

theorem arbitrary_binary {x u v : ℝ} (h : GramOK x u v) :
    0 < u-v ∧ u-v < cap 8 x := by
  apply (centered_iff _ _).mp
  unfold GramOK at *
  rw [show (u-v)/2 - -(u-v)/2 = u-v by ring]
  linarith [sq_nonneg (u+v)]

theorem front_bounds {b : ℝ} (hb : 0 < b) (n : ℕ) :
    b/2 ≤ front b (n+1) - front b n ∧ front b (n+1) - front b n < b := by
  rw [front_step hb, cap, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  have he : exp (-front b (n+1)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (front_nonneg hb _))
  constructor
  · linarith [mul_le_mul_of_nonneg_left he hb.le]
  · linarith [mul_pos hb (exp_pos (-front b (n+1)))]

theorem finite_budget {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ∃ n : ℕ, x < front b n := by
  have h (k : ℕ) : (k:ℝ)*(b/2) ≤ front b k := by
    induction k with
    | zero => simp [front]
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith [(front_bounds hb k).1]
  obtain ⟨n,hn⟩ := exists_nat_gt (x / (b/2))
  exact ⟨n, ((div_lt_iff₀ (by positivity)).mp hn).trans_le (h n)⟩

def optimum (b x : ℝ) (hb : 0 < b) := Nat.find (finite_budget hb x)

theorem optimal_plan (b x : ℝ) (hb : 0 < b) :
    let n := optimum b x hb
    (plan b n x).length = n ∧ Valid b x (plan b n x) ∧
      ∀ hs, Valid b x hs → n ≤ hs.length := by
  obtain ⟨hl,hv⟩ := schedule hb _ x (Nat.find_spec (finite_budget hb x))
  exact ⟨hl,hv,fun _ h => Nat.find_min' _ (necessity hb h)⟩

private theorem exp_seven : 801 < exp 7 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 7
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith

private theorem exp_eight : exp 8 < 7000 := by
  have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 8
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith

theorem wide (n : ℕ) : 7 < front 8 (n+1) - front 8 n := by
  have h : 7 + front 8 n < front 8 (n+1) := by
    rw [frontier_iff (by norm_num), cap, lt_div_iff₀ (by positivity)]
    have he : exp (-(7 + front 8 n)) < 1/801 := by
      rw [exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (exp_seven.trans_le
        (exp_le_exp.mpr (le_add_of_nonneg_right (front_nonneg (by norm_num) _))))
    linarith
  linarith

/- A telescoping potential bounds the total shortfall uniformly in the budget. -/
theorem shortfall (n : ℕ) :
    8*(n:ℝ) - front 8 n ≤ (1 - exp (-front 8 n))/100 := by
  induction n with
  | zero => norm_num [front]
  | succ n ih =>
    have hg := wide n
    have hr : 801 * exp (-front 8 (n+1)) ≤ exp (-front 8 n) := by
      have h := mul_le_mul_of_nonneg_right (exp_seven.le.trans (exp_le_exp.mpr hg.le))
        (exp_pos (-front 8 (n+1))).le
      rwa [← exp_add, show front 8 (n+1) - front 8 n + -front 8 (n+1) =
        -front 8 n by ring] at h
    have hs : cost (front 8 n) (front 8 (n+1)) = 8 :=
      (root_spec (by norm_num : (0:ℝ) < 8)).2
    have hm := mul_le_mul_of_nonneg_right
      (front_bounds (by norm_num : (0:ℝ) < 8) n).2.le (exp_pos (-front 8 (n+1))).le
    unfold cost at hs
    rw [Nat.cast_succ]
    linarith

theorem below_multiple (n : ℕ) : front 8 (n+1) < 8*((n:ℝ)+1) - 1/1000 := by
  induction n with
  | zero =>
    have he : 1/7000 < exp (-front 8 1) := by
      rw [exp_neg, ← one_div]
      apply one_div_lt_one_div_of_lt (exp_pos _)
      have h := (front_bounds (by norm_num : (0:ℝ) < 8) 0).2
      rw [show front 8 0 = 0 by rfl] at h
      exact lt_trans (exp_lt_exp.mpr (by linarith)) exp_eight
    have hs : cost 0 (front 8 1) = 8 := (root_spec (by norm_num : (0:ℝ) < 8)).2
    have hg := wide 0
    rw [show front 8 0 = 0 by rfl] at hg
    unfold cost at hs
    norm_num at hg hs ⊢
    linarith [mul_lt_mul_of_pos_left he (by linarith : 0 < front 8 1)]
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [(front_bounds (by norm_num : (0:ℝ) < 8) (n+1)).2]

theorem ceiling_bracket (x : ℝ) (hx : 8 < x) :
    let n := optimum 8 x (by norm_num)
    ⌈x/8⌉₊ ≤ n ∧ x < 8*(n:ℝ) - 1/1000 ∧ n ≤ ⌈x/8⌉₊ + 1 := by
  let n := optimum 8 x (by norm_num)
  have hl : x < front 8 n := Nat.find_spec (finite_budget (by norm_num : (0:ℝ) < 8) x)
  have hu : x < 8*(n:ℝ) - 1/1000 := by
    cases hn : n with
    | zero => rw [hn] at hl; change x < 0 at hl; linarith
    | succ k =>
      rw [hn] at hl
      rw [Nat.cast_succ]
      exact hl.trans (below_multiple k)
  refine ⟨Nat.ceil_le.mpr ?_,hu,Nat.find_min' _ ?_⟩
  · change x/8 ≤ (n:ℝ)
    linarith
  · have h := shortfall (⌈x/8⌉₊+1)
    rw [Nat.cast_succ] at h
    linarith [Nat.le_ceil (x/8), exp_pos (-front 8 (⌈x/8⌉₊+1))]

theorem two_or_three :
    IsLeast {k | ∃ hs, hs.length = k ∧ Valid 8 15 hs} 2 ∧
    IsLeast {k | ∃ hs, hs.length = k ∧ Valid 8 (15999/1000) hs} 3 ∧
    IsLeast {k | ∃ hs, hs.length = k ∧ Valid 8 16 hs} 3 := by
  have h1 := below_multiple 0
  have h2 := below_multiple 1
  have h3 := shortfall 2
  have h4 := wide 2
  have h5 := exp_pos (-front 8 2)
  norm_num at h1 h2 h3 h4
  refine ⟨(least_iff (by norm_num) _ 1).2 ?_,(least_iff (by norm_num) _ 2).2 ?_,
    (least_iff (by norm_num) _ 2).2 ?_⟩ <;> norm_num <;> constructor <;> linarith

/- Arbitrary vocabulary, no ray restriction. Unnormalized form of the
   engine's strict test, after multiplying by twice the partition sum. -/
def Energy {d : ℕ} (u : Fin d → ℝ) := ∑ i, (u i)^2
def Check {d : ℕ} (z u : Fin d → ℝ) (c : Fin d) :=
  0 < ∑ i, exp (z i) * (4*(u c - u i) - Energy u)

/- Beyond six nats no third class can subsidize a larger pair move.
   The pair uses its exact softmax ratio, with no confidence surrogate. -/
theorem pair_limit {d : ℕ} (z u : Fin d → ℝ) (c w : Fin d) (hne : c ≠ w)
    (ok : Check z u c) : u c - u w < max 6 (cap 8 (z w - z c)) := by
  by_contra! h
  obtain ⟨h6,h8⟩ := max_le_iff.mp h
  have hpair : (u c)^2 + (u w)^2 ≤ Energy u := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ {c,w}) (fun j _ _ => sq_nonneg (u j))
    rwa [Finset.sum_pair hne] at hsub
  have hw : exp (z w) * (4*(u c-u w) - Energy u) ≤ exp (z c) * Energy u := by
    have hq : (u c-u w)^2 ≤ 2*Energy u := by nlinarith [sq_nonneg (u c+u w)]
    rw [cap, div_le_iff₀ (by positivity)] at h8
    have ht : 4*(u c-u w) ≤ Energy u * (1+exp (-(z w-z c))) := by
      linarith [mul_le_mul_of_nonneg_right h8 (by linarith : 0 ≤ u c - u w),
        mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 1+exp (-(z w-z c)))]
    have he : exp (z w)*exp (-(z w-z c)) = exp (z c) := by
      rw [← exp_add, show z w + -(z w-z c) = z c by ring]
    linarith [mul_le_mul_of_nonneg_left ht (exp_pos (z w)).le,
      congrArg (fun a => a * Energy u) he]
  have hi (i : Fin d) : exp (z i) * (4*(u c-u i) - Energy u) ≤
      (if i = w then exp (z c)*Energy u else 0) -
      (if i = c then exp (z c)*Energy u else 0) := by
    by_cases hic : i = c
    · simp [hic,hne]
    by_cases hiw : i = w
    · simpa [hiw,Ne.symm hne] using hw
    simp only [ite_eq_right hiw, ite_eq_right hic, sub_zero]
    have h3 : (u i)^2 + ((u c)^2 + (u w)^2) ≤ Energy u := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (insert i {c,w})) (fun j _ _ => sq_nonneg (u j))
      rwa [Finset.sum_insert (by simp [hic,hiw]), Finset.sum_pair hne] at hsub
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    nlinarith [sq_nonneg (u c - 4),sq_nonneg (u w + 2),sq_nonneg (u i + 2)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hs
  simp only [Finset.mem_univ, ite_true, sub_self] at hs
  exact (not_lt_of_ge hs) ok

/-- Any sequence on actual logits. It may change directions, or even
    move the target backwards. Beating just w is necessary for argmax. -/
inductive Trace {d : ℕ} (c w : Fin d) : ℕ → (Fin d → ℝ) → Prop where
  | done {z : Fin d → ℝ} (won : z w < z c) : Trace c w 0 z
  | step {n : ℕ} {z u : Fin d → ℝ} (ok : Check z u c)
      (tail : Trace c w n (fun i => z i + u i)) : Trace c w (n+1) z

theorem multiclass_lower {d n : ℕ} {c w : Fin d} (hne : c ≠ w)
    {z : Fin d → ℝ} (run : Trace c w n z) : z w - z c < front 8 n := by
  induction run with
  | done won => exact sub_neg.mpr won
  | @step k z u ok _ ih =>
    have hp := pair_limit z u c w hne ok
    have hg := wide k
    dsimp only at ih
    rcases lt_max_iff.mp hp with h | h
    · linarith
    · rw [frontier_iff (by norm_num)]
      linarith

theorem actual_binary (z u : Fin 2 → ℝ) :
    Check z u 0 ↔ GramOK (z 1-z 0) (u 0) (u 1) := by
  unfold Check Energy GramOK
  rw [lt_div_iff₀ (by positivity), show -(z 1-z 0) = z 0-z 1 by ring,
    exp_sub]
  simp only [Fin.sum_univ_two]
  rw [iff_comm, ← mul_lt_mul_iff_right₀ (exp_pos (z 1)),
    show exp (z 1) * ((u 0 ^ 2 + u 1 ^ 2) / 2 * (1 + exp (z 0) / exp (z 1))) =
      (u 0 ^ 2 + u 1 ^ 2) / 2 * (exp (z 1) + exp (z 0)) by field_simp]
  constructor <;> intro h <;> linarith

theorem lift_plan {z : Fin 2 → ℝ} {hs : List ℝ} (hv : Valid 8 (z 1-z 0) hs) :
    Trace 0 1 hs.length z := by
  induction hs generalizing z with
  | nil => exact Trace.done (sub_neg.mp hv)
  | cons h hs ih =>
    rw [Valid] at hv
    let u : Fin 2 → ℝ := fun i => if i = 0 then h/2 else -h/2
    refine Trace.step (u := u) ((actual_binary z u).2 ?_) (ih ?_)
    · simpa [u] using (centered_iff (z 1-z 0) h).2 ⟨hv.1,hv.2.1⟩
    · rw [show z 1 + u 1 - (z 0 + u 0) = z 1 - z 0 - h by simp [u]; ring]
      exact hv.2.2.2

theorem binary_exact (z : Fin 2 → ℝ) (n : ℕ) :
    Trace 0 1 n z ↔ z 1-z 0 < front 8 n := by
  refine ⟨multiclass_lower (by decide),fun h => ?_⟩
  obtain ⟨hs,rfl,hv⟩ := (exact_reach (by norm_num) _ n).2 h
  exact lift_plan hv

/- Full-vocabulary execution. D is scaled so every target-vs-rival
   slope is at least one. 4/Energy D is a sufficient budget parameter. -/
def Top {d : ℕ} (z : Fin d → ℝ) (c : Fin d) (x : ℝ) :=
  (∃ w, w ≠ c ∧ z w - z c = x) ∧ ∀ i, i ≠ c → z i - z c ≤ x

def KL {d : ℕ} (z : Fin d → ℝ) (c : Fin d) := log (∑ i, exp (z i - z c))

theorem ray_step {d : ℕ} {z D : Fin d → ℝ} {c : Fin d} {x h : ℝ}
    (ht : Top z c x) (hd : ∀ i, i ≠ c → 1 ≤ D c - D i)
    (he : 0 < Energy D) (hp : 0 < h) (hm : h < cap (4/Energy D) x) :
    Check z (fun i => h*D i) c ∧ KL (fun i => z i + h*D i) c < KL z c := by
  obtain ⟨w,hw,hx⟩ := ht.1
  have hs (i : Fin d) (hi : i ≠ c) : h ≤ h*D c - h*D i := by
    linarith [mul_le_mul_of_nonneg_left (hd i hi) hp.le]
  constructor
  · have hE : Energy (fun i => h*D i) = h^2 * Energy D := by
      simp only [Energy, mul_pow, Finset.mul_sum]
    have hq : h^2 * Energy D * (1+exp (-x)) < 4*h := by
      rw [cap, lt_div_iff₀ (by positivity), lt_div_iff₀ he] at hm
      linarith [mul_lt_mul_of_pos_left hm hp]
    have hz : exp (z w)*exp (-x) = exp (z c) := by
      rw [← exp_add, show z w + -x = z c by linarith]
    have hwc : exp (z c)*(h^2*Energy D) < exp (z w)*(4*h - h^2*Energy D) := by
      linarith [mul_lt_mul_of_pos_left hq (exp_pos (z w)),
        congrArg (fun a => a * (h^2*Energy D)) hz]
    have hpos : 0 < 4*h - h^2*Energy D := by
      linarith [mul_pos (mul_pos (sq_pos_of_pos hp) he) (exp_pos (-x))]
    unfold Check
    rw [hE]
    have hb (i : Fin d) :
        (if i = w then exp (z w)*(4*h-h^2*Energy D) else 0) -
        (if i = c then exp (z c)*(h^2*Energy D) else 0) ≤
        exp (z i)*(4*(h*D c-h*D i)-h^2*Energy D) := by
      by_cases hi : i = c
      · simp [hi,Ne.symm hw]
      rw [ite_eq_right hi, sub_zero]
      by_cases hiw : i = w
      · subst i
        rw [ite_eq_left rfl]
        exact mul_le_mul_of_nonneg_left (by linarith [hs w hw]) (exp_pos _).le
      rw [ite_eq_right hiw]
      exact mul_nonneg (exp_pos _).le (by linarith [hs i hi])
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ite_true] at hsum
    exact (sub_pos.mpr hwc).trans_le hsum
  · apply Real.log_lt_log
    · exact Finset.sum_pos (fun _ _ => exp_pos _) ⟨c, Finset.mem_univ c⟩
    apply Finset.sum_lt_sum
    · intro i _
      apply exp_le_exp.mpr
      by_cases hi : i = c
      · simp [hi]
      linarith [hs i hi]
    exact ⟨w,Finset.mem_univ w,exp_lt_exp.mpr (by linarith [hs w hw])⟩

/-- A budget, with early stop only at a unique target argmax. -/
inductive RayRun {d : ℕ} (D : Fin d → ℝ) (c : Fin d) : ℕ → (Fin d → ℝ) → Prop where
  | won {n : ℕ} {z : Fin d → ℝ} (h : ∀ i, i ≠ c → z i < z c) : RayRun D c n z
  | go {n : ℕ} {z : Fin d → ℝ} {x h : ℝ} (ht : Top z c x)
      (hn : 0 ≤ x) (hm : h = move (4/Energy D) x n) (hp : 0 < h)
      (ok : Check z (fun i => h*D i) c) (hk : KL (fun i => z i + h*D i) c < KL z c)
      (tail : RayRun D c n (fun i => z i + h*D i)) : RayRun D c (n+1) z

theorem all_rivals {d : ℕ} {D : Fin d → ℝ} {c : Fin d}
    (hd : ∀ i, i ≠ c → 1 ≤ D c - D i) (he : 0 < Energy D)
    (n : ℕ) (z : Fin d → ℝ) (h : ∀ i, i ≠ c → z i - z c < front (4/Energy D) n) :
    RayRun D c n z := by
  induction n generalizing z with
  | zero => exact RayRun.won (fun i hi => sub_neg.mp (h i hi))
  | succ n ih =>
    by_cases won : ∀ i, i ≠ c → z i < z c
    · exact RayRun.won won
    push Not at won
    obtain ⟨j,hj,hjz⟩ := won
    obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image (Finset.univ.erase c) z
      ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩⟩
    let x := z w - z c
    let b := 4/Energy D
    have hb : 0 < b := by unfold b; positivity
    have ht : Top z c x := ⟨⟨w,(Finset.mem_erase.mp hw).1,rfl⟩,fun i hi =>
      sub_le_sub_right (hmax i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)) (z c)⟩
    have hcap : 0 < cap b x := by unfold cap; positivity
    have hm := max_lt hcap ((frontier_iff hb n x).mp (h w (Finset.mem_erase.mp hw).1))
    obtain ⟨hp,hl,hsmall⟩ := move_inside hm
    have hr := ray_step ht hd he hp hl
    refine RayRun.go ht (by linarith [ht.2 j hj]) rfl hp hr.1 hr.2 (ih _ ?_)
    intro i hi
    change z i + move b x n * D i - (z c + move b x n * D c) < front b n
    linarith [ht.2 i hi,mul_le_mul_of_nonneg_left (hd i hi) hp.le]

/- Same top gap 15.9, but one extra rival forces a third step. -/
def prior (i : Fin 3) : ℝ := if i = 0 then 0 else if i = 1 then 15.9 else 12.8
def triRay (i : Fin 3) : ℝ := if i = 0 then 2/3 else -1/3

theorem confident_three :
    19/20 < exp (prior 1) / ∑ i, exp (prior i) := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (show 2.718 ≤ exp 1 by linarith [exp_one_gt_d9]) 3
  rw [← exp_nat_mul] at h
  norm_num at h
  have h1 : 20 < exp (15.9 - 12.8) := by
    exact lt_of_lt_of_le (by linarith : 20 < exp 3) (exp_le_exp.mpr (by norm_num))
  rw [exp_sub,lt_div_iff₀ (exp_pos _)] at h1
  have h2 := exp_seven.trans (exp_lt_exp.mpr (show (7:ℝ) < 12.8 by norm_num))
  norm_num [Fin.sum_univ_three,prior]
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem three_limit (z u : Fin 3 → ℝ) (ok : Check z u 0) :
    2*u 0 - u 1 - u 2 < 14 := by
  by_contra! h
  have a : 4*(u 0-u 1) ≤ Energy u := by
    rw [Energy, Fin.sum_univ_three]
    linarith [sq_nonneg (u 0-4),sq_nonneg (u 1+3),sq_nonneg (u 2+1)]
  have b : 4*(u 0-u 2) ≤ Energy u := by
    rw [Energy, Fin.sum_univ_three]
    linarith [sq_nonneg (u 0-4),sq_nonneg (u 1+1),sq_nonneg (u 2+3)]
  have hz : 4*(u 0-u 0) ≤ Energy u := by
    rw [sub_self,mul_zero]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (u i))
  rw [Check,Fin.sum_univ_three] at ok
  exact (not_lt_of_ge (add_nonpos (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hz))
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr a)))
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr b)))) ok

theorem two_impossible (u v : Fin 3 → ℝ) (ha : Check prior u 0)
    (hb : Check (fun i => prior i + u i) v 0) :
    ¬ ∀ i, i ≠ (0:Fin 3) → prior i + u i + v i < prior 0 + u 0 + v 0 := by
  intro h
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  norm_num [prior] at h1 h2
  linarith [three_limit _ _ ha,three_limit _ _ hb]

theorem same_gap :
    IsLeast {k | ∃ hs, hs.length = k ∧ Valid 8 15.9 hs} 2 ∧ RayRun triRay 0 3 prior := by
  constructor
  · have h := shortfall 2
    have g := below_multiple 0
    norm_num at h g
    apply (least_iff (by norm_num) 15.9 1).2
    constructor <;> linarith [exp_pos (-front 8 2)]
  have hw (n : ℕ) : 5.4 + front 6 n < front 6 (n+1) := by
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) exp_one_gt_two.le 4
    rw [← exp_nat_mul] at h4
    norm_num at h4
    have he : exp (-(5.4+front 6 n)) < 1/10 := by
      rw [exp_neg, ← one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      exact lt_of_lt_of_le (by linarith : 10 < exp 4)
        (exp_le_exp.mpr (by linarith [front_nonneg (by norm_num : (0:ℝ) < 6) n]))
    rw [frontier_iff (by norm_num),cap,lt_div_iff₀ (by positivity)]
    linarith
  have h3 : 15.9 < front 6 3 := by
    linarith [hw 0,hw 1,hw 2,front_nonneg (by norm_num : (0:ℝ) < 6) 0]
  have he : Energy triRay = 2/3 := by norm_num [Energy,triRay,Fin.sum_univ_three]
  refine all_rivals ?_ (by rw [he]; norm_num) _ _ ?_
  · intro i hi
    norm_num [triRay,hi]
  · intro i hi
    rw [he, show (4:ℝ)/(2/3) = 6 by norm_num]
    by_cases hj : i = 1 <;> norm_num [prior,hi,hj] <;> linarith

theorem sharp_boundary (n : ℕ) :
    (¬ ∃ hs, hs.length = n ∧ Valid 8 (front 8 n) hs) ∧
    (∀ ε : ℝ, 0 < ε → ∃ hs, hs.length = n ∧ Valid 8 (front 8 n - ε) hs) := by
  rw [exact_reach (by norm_num)]
  exact ⟨lt_irrefl _,fun ε h => (exact_reach (by norm_num) _ _).2 (by linarith)⟩

theorem stale_anchor :
    GramOK 16 (3.5) (-3.5) ∧ ¬ GramOK 1 (3.5) (-3.5) ∧ K (1-7) < K 1 := by
  have he : exp (-16) < 1/801 := by
    rw [exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num)
      (exp_seven.trans (exp_lt_exp.mpr (by norm_num)))
  have hl : 1/3 < exp (-1) := by
    rw [exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (exp_pos _) exp_one_lt_three
  unfold GramOK K
  rw [lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  exact ⟨by linarith,by linarith,Real.log_lt_log (by positivity)
    (add_lt_add_right (exp_lt_exp.mpr (by norm_num : (1:ℝ)-7 < 1)) 1)⟩

/-- One-sided target-only shifts have b=4. They take four steps on
    the same 15-nat binary instance as the two-step centered ray. -/
theorem target_only :
    (∀ x α : ℝ, 0 < α → (GramOK x α 0 ↔ α < cap 4 x)) ∧
    IsLeast {k | ∃ hs, hs.length = k ∧ Valid 4 15 hs} 4 := by
  constructor
  · intro x α ha
    simpa using ray_iff x 1 0 α (by norm_num) ha
  have hw (n : ℕ) : 3.8 + front 4 n < front 4 (n+1) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 3
    rw [← exp_nat_mul] at h
    norm_num at h
    have he : exp (-(3.8+front 4 n)) < 1/19 := by
      rw [exp_neg, ← one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      exact lt_of_lt_of_le (by linarith : 19 < exp 3)
        (exp_le_exp.mpr (by linarith [front_nonneg (by norm_num : (0:ℝ) < 4) n]))
    rw [frontier_iff (by norm_num),cap,lt_div_iff₀ (by positivity)]
    linarith
  have hu (n : ℕ) := (front_bounds (by norm_num : (0:ℝ) < 4) n).2
  apply (least_iff (by norm_num) 15 3).2
  constructor <;> linarith [hu 0, hu 1, hu 2, hw 0, hw 1, hw 2, hw 3,
    show front 4 0 = 0 by rfl]

theorem blocked_ray {x u v α : ℝ} (hx : 0 ≤ x) (hd : u ≤ v) (ha : 0 ≤ α) :
    ¬ x - α*(u-v) < 0 := by
  linarith [mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hd)]

end JubileeV6.M08
end

#print axioms JubileeV6.M08.cost_strict
#print axioms JubileeV6.M08.root_spec
#print axioms JubileeV6.M08.front_inc
#print axioms JubileeV6.M08.front_nonneg
#print axioms JubileeV6.M08.front_step
#print axioms JubileeV6.M08.frontier_iff
#print axioms JubileeV6.M08.move_inside
#print axioms JubileeV6.M08.schedule
#print axioms JubileeV6.M08.necessity
#print axioms JubileeV6.M08.exact_reach
#print axioms JubileeV6.M08.least_iff
#print axioms JubileeV6.M08.ray_iff
#print axioms JubileeV6.M08.centered_iff
#print axioms JubileeV6.M08.arbitrary_binary
#print axioms JubileeV6.M08.front_bounds
#print axioms JubileeV6.M08.finite_budget
#print axioms JubileeV6.M08.optimal_plan
#print axioms JubileeV6.M08.exp_seven
#print axioms JubileeV6.M08.exp_eight
#print axioms JubileeV6.M08.wide
#print axioms JubileeV6.M08.shortfall
#print axioms JubileeV6.M08.below_multiple
#print axioms JubileeV6.M08.ceiling_bracket
#print axioms JubileeV6.M08.two_or_three
#print axioms JubileeV6.M08.pair_limit
#print axioms JubileeV6.M08.multiclass_lower
#print axioms JubileeV6.M08.actual_binary
#print axioms JubileeV6.M08.lift_plan
#print axioms JubileeV6.M08.binary_exact
#print axioms JubileeV6.M08.ray_step
#print axioms JubileeV6.M08.all_rivals
#print axioms JubileeV6.M08.confident_three
#print axioms JubileeV6.M08.three_limit
#print axioms JubileeV6.M08.two_impossible
#print axioms JubileeV6.M08.same_gap
#print axioms JubileeV6.M08.sharp_boundary
#print axioms JubileeV6.M08.stale_anchor
#print axioms JubileeV6.M08.target_only
#print axioms JubileeV6.M08.blocked_ray
