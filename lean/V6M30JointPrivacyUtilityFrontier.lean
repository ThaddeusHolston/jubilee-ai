import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! M30. The sample space consists of complete public before/after transcripts.
Use their equal-prior mixture m and signed posterior contrast x. The laws are
m(1+x) and m(1-x). Zero mixture atoms may be dropped. All sums are finite. -/
set_option autoImplicit false
noncomputable section
namespace M30
open Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

structure Law (m x : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ m i
  mass : ∑ i, m i = 1
  mean : ∑ i, m i * x i = 0
  box : ∀ i, |x i| ≤ 1

def pos (m x : I → ℝ) (i : I) := m i * (1 + x i)
def neg (m x : I → ℝ) (i : I) := m i * (1 - x i)
def pot (m x : I → ℝ) (y : ℝ) := ∑ i, m i * |x i - y|
def area (m x : I → ℝ) := (1 + ∑ i, m i * pot m x (x i)) / 2
def rank (x : I → ℝ) (i j : I) : ℝ :=
  if x i > x j then 1 else if x j > x i then 0 else 1/2
def Fair (k : I → I → ℝ) := (∀ i j, 0 ≤ k i j) ∧ ∀ i j, k i j + k j i = 1
def auc (m x : I → ℝ) (k : I → I → ℝ) :=
  ∑ i, ∑ j, pos m x i * neg m x j * k i j

variable {m x : I → ℝ} {c d : ℝ}

theorem masses (h : Law m x) : ∑ i, pos m x i = 1 ∧ ∑ i, neg m x i = 1 := by
  simp [pos, neg, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, h.mass, h.mean]

omit [Fintype I] in
theorem rank_fair (x : I → ℝ) : Fair (rank x) := by
  constructor
  · intro i j
    unfold rank
    split_ifs <;> norm_num
  · intro i j
    unfold rank
    split_ifs <;> norm_num
    linarith

theorem attack_optimum (h : Law m x) (k : I → I → ℝ) (hk : Fair k) :
    auc m x k ≤ area m x ∧ auc m x (rank x) = area m x := by
  have swap (f : I → I → ℝ) : 2 * auc m x f =
      ∑ i, ∑ j, (pos m x i * neg m x j * f i j + pos m x j * neg m x i * f j i) := by
    simp only [two_mul, auc, sum_add_distrib]
    congr 1
    exact sum_comm
  have form : 2 * area m x =
      ∑ i, ∑ j, (m i * m j * (1 - x i * x j) + m i * (m j * |x j - x i|)) := by
    unfold area pot
    have mass : (∑ i, ∑ j, m i * m j * (1 - x i * x j)) = 1 := by
      simp_rw [show ∀ i j, m i * m j * (1 - x i * x j) =
        m i * m j - m i * x i * (m j * x j) from fun i j => by ring]
      simp [sum_sub_distrib, ← mul_sum, h.mass, h.mean]
    simp only [sum_add_distrib, mass, ← mul_sum]
    ring
  have eq : auc m x (rank x) = area m x := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [swap, form]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold pos neg rank
    rcases lt_trichotomy (x i) (x j) with e | e | e
    · rw [abs_of_pos (sub_pos.mpr e)]
      simp only [gt_iff_lt, e, not_lt.mpr e.le, ↓reduceIte]
      ring
    · rw [e]
      simp
      ring
    · rw [abs_of_neg (sub_neg.mpr e)]
      simp only [gt_iff_lt, e, not_lt.mpr e.le, ↓reduceIte]
      ring
  refine ⟨?_, eq⟩
  rw [← eq]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [swap, swap]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have b (u v : I) (e : x u ≤ x v) : pos m x u * neg m x v ≤ pos m x v * neg m x u := by
    unfold pos neg
    linarith only [mul_nonneg (mul_nonneg (h.nn u) (h.nn v)) (sub_nonneg.mpr e)]
  have t := hk.2 i j
  unfold rank
  rcases lt_trichotomy (x i) (x j) with e | e | e
  · simp only [gt_iff_lt, e, not_lt.mpr e.le, ↓reduceIte]
    linear_combination mul_le_mul_of_nonneg_right (b i j e.le) (hk.1 i j) +
      pos m x j * neg m x i * t
  · have u := (b i j e.le).antisymm (b j i e.ge)
    rw [u, e, ← mul_add, t]
    norm_num
    linarith
  · simp only [gt_iff_lt, e, not_lt.mpr e.le, ↓reduceIte]
    linear_combination mul_le_mul_of_nonneg_right (b j i e.le) (hk.1 j i) +
      pos m x i * neg m x j * t

/-- c = (exp ε - 1)/(exp ε + 1). The two hinge masses are scaled
by 1-c. This also gives their limiting interpretation at c=1. -/
def Private (m x : I → ℝ) (c d : ℝ) : Prop :=
  pot m x c ≤ c + d*(1-c) ∧ pot m x (-c) ≤ c + d*(1-c)

theorem hockey_coordinates (h : Law m x) (c : ℝ) :
    pot m x c - c = ∑ i, max 0 ((1-c)*pos m x i - (1+c)*neg m x i) ∧
    pot m x (-c) - c = ∑ i, max 0 ((1-c)*neg m x i - (1+c)*pos m x i) := by
  have u : ∑ i, m i * (x i - c) = -c := by
    simp [mul_sub, sum_sub_distrib, ← sum_mul, h.mass, h.mean]
  have v : ∑ i, m i * (x i - -c) = c := by
    simp [← sum_mul, h.mass, h.mean, mul_add, sum_add_distrib]
  constructor
  · unfold pot
    rw [sub_eq_add_neg, ← u, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold pos neg
    rcases le_total 0 (x i - c) with e | e
    · rw [abs_of_nonneg e, max_eq_right (by linarith only [mul_nonneg (h.nn i) e])]
      ring
    · rw [abs_of_nonpos e, max_eq_left (by linarith only [mul_nonpos_of_nonneg_of_nonpos (h.nn i) e])]
      ring
  · unfold pot
    conv_lhs => rhs; rw [← v]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold pos neg
    rcases le_total 0 (x i - -c) with e | e
    · rw [abs_of_nonneg e, max_eq_left (by linarith only [mul_nonneg (h.nn i) e])]
      ring
    · rw [abs_of_nonpos e, max_eq_right (by linarith only [mul_nonpos_of_nonneg_of_nonpos (h.nn i) e])]
      ring

/- The min kernel on the nonnegative half-line is positive semidefinite.
Peel off the smallest height and its rank-one constant kernel. -/
omit [Fintype I] in
theorem min_psd (s : Finset I) (w y : I → ℝ) (hy : ∀ i ∈ s, 0 ≤ y i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * min (y i) (y j) := by
  classical
  induction s using Finset.strongInduction generalizing y with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨a, ha, hlo⟩ := s.exists_min_image y hs
    let z := fun i => y i - y a
    have hz : ∀ i ∈ s, 0 ≤ z i := fun i hi => sub_nonneg.mpr (hlo i hi)
    have small := ih (s.erase a) (erase_ssubset ha) z
      (fun i hi => hz i (mem_of_mem_erase hi))
    have sub : (∑ i ∈ s, ∑ j ∈ s, w i * w j * min (z i) (z j)) =
        ∑ i ∈ s.erase a, ∑ j ∈ s.erase a, w i * w j * min (z i) (z j) := by
      have za : z a = 0 := sub_self _
      rw [← sum_erase_add _ _ ha]
      have e : ∑ j ∈ s, w a * w j * min (z a) (z j) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [za, min_eq_left (hz j hj), mul_zero]
      rw [e, add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_erase_add _ _ ha, za, min_eq_right (hz i (mem_of_mem_erase hi)), mul_zero, add_zero]
    rw [← sub] at small
    have k : ∑ i ∈ s, ∑ j ∈ s, w i * w j * y a = (∑ i ∈ s, w i)^2 * y a := by
      simp only [← sum_mul, ← mul_sum, sq]
    have u (i j : I) : w i * w j * min (z i) (z j) =
        w i * w j * min (y i) (y j) - w i * w j * y a := by
      unfold z
      rw [min_sub_sub_right, mul_sub]
    simp only [u, sum_sub_distrib, k] at small
    exact (mul_nonneg (sq_nonneg _) (hy a ha)).trans (sub_nonneg.mp small)

theorem energy (w y : I → ℝ) (hw : ∑ i, w i = 0) (hy : ∀ i, |y i| ≤ 1) :
    (∑ i, w i * pot w y (y i)) ≤ 0 := by
  have b := min_psd univ w (fun i => y i + 1)
    (fun i _ => by linarith [(abs_le.mp (hy i)).1])
  have e (i j : I) : w i * (w j * |y j - y i|) =
      w i * (y i+1) * w j + w i * (w j * (y j+1)) -
        2 * (w i * w j * min (y i + 1) (y j + 1)) := by
    rcases le_total (y i) (y j) with u | u
    · rw [min_eq_left (by linarith), abs_of_nonneg (sub_nonneg.mpr u)]
      ring
    · rw [min_eq_right (by linarith), abs_of_nonpos (sub_nonpos.mpr u)]
      ring
  unfold pot
  simp only [mul_sum, e, sum_sub_distrib, sum_add_distrib]
  simp only [← mul_sum, hw, mul_zero, ← sum_mul, zero_mul, sum_const_zero, zero_add]
  linarith

theorem tangent (h : Law m x) {n y : J → ℝ} (g : Law n y) :
    area m x + area n y ≤ 1 + ∑ j, n j * pot m x (y j) := by
  let w : I ⊕ J → ℝ := Sum.elim m (fun j => -n j)
  let t : I ⊕ J → ℝ := Sum.elim x y
  have z : ∑ i, w i = 0 := by simp [w, Fintype.sum_sum_type, h.mass, g.mass]
  have u := energy w t z (by rintro (i|j); exact h.box i; exact g.box j)
  have cross : (∑ i, m i * pot n y (x i)) = ∑ j, n j * pot m x (y j) := by
    simp only [pot, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [abs_sub_comm]
    ring
  simp only [w, t, pot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    neg_mul, sum_neg_distrib, mul_add, mul_neg, sum_add_distrib] at u
  unfold area pot at *
  linarith only [u, cross]

def mix (d : ℝ) : Fin 4 → ℝ := ![d/2, (1-d)/2, (1-d)/2, d/2]
def signal (c : ℝ) : Fin 4 → ℝ := ![-1, -c, c, 1]
def cap (c d : ℝ) := 1 - (1-d)^2*(1-c)/2
def floorRisk (c d : ℝ) := (1-d)*(1-c^2)/4

theorem extremal (hc : 0 ≤ c) (hu : c ≤ 1) (hd : 0 ≤ d) (hv : d ≤ 1) :
    Law (mix d) (signal c) ∧ Private (mix d) (signal c) c d ∧
    area (mix d) (signal c) = cap c d := by
  have law : Law (mix d) (signal c) := by
    constructor
    · intro i
      fin_cases i <;> norm_num [mix] <;> linarith
    · norm_num [mix, Fin.sum_univ_succ]
      ring
    · norm_num [mix, signal, Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> norm_num [signal, abs_of_nonneg hc, hu]
  refine ⟨law, ?_, ?_⟩
  · unfold Private
    constructor <;> simp [pot, mix, signal, Fin.sum_univ_succ] <;>
      repeat' first | rw [abs_of_nonneg (by linarith)] | rw [abs_of_nonpos (by linarith)]
    all_goals exact le_of_eq (by ring)
  · simp [area, pot, mix, signal, Fin.sum_univ_succ, cap]
    repeat' first | rw [abs_of_nonneg (by linarith)] | rw [abs_of_nonpos (by linarith)]
    ring

theorem ceiling (h : Law m x) (p : Private m x c d)
    (hc : 0 ≤ c) (hu : c ≤ 1) (hd : 0 ≤ d) (hv : d ≤ 1) : area m x ≤ cap c d := by
  obtain ⟨l, _, e⟩ := extremal hc hu hd hv
  have b := tangent h l
  have a : pot m x 1 = 1 := by
    unfold pot
    simp_rw [show ∀ i, |x i - 1| = 1 - x i from fun i =>
      by rw [abs_of_nonpos (sub_nonpos.mpr (abs_le.mp (h.box i)).2)]; ring]
    simp [mul_sub, sum_sub_distrib, h.mass, h.mean]
  have f : pot m x (-1) = 1 := by
    unfold pot
    simp_rw [show ∀ i, |x i - -1| = x i + 1 from fun i =>
      by rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (h.box i)).1)]; ring]
    simp [mul_add, sum_add_distrib, h.mass, h.mean]
  rw [e] at b
  simp [mix, signal, Fin.sum_univ_succ, a, f] at b
  unfold cap at *
  linarith only [b, mul_le_mul_of_nonneg_left p.1 (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_left p.2 (sub_nonneg.mpr hv)]


/-- One joint head, flattened over any finite class/feature/bias index.
The two correct heads u,v can differ in any number of coordinates. -/
def dist2 (u v : L → ℝ) := ∑ l, (u l - v l)^2
def risk (p : I → ℝ) (z : I → L → ℝ) (u : L → ℝ) :=
  ∑ i, p i * dist2 (z i) u
def worst (m x : I → ℝ) (z : I → L → ℝ) (u v : L → ℝ) :=
  max (risk (pos m x) z u) (risk (neg m x) z v)
def post (x : I → ℝ) (u v : L → ℝ) (i : I) (l : L) :=
  ((1+x i)*u l + (1-x i)*v l)/2

theorem regret (m x : I → ℝ) (z : I → L → ℝ) (u v : L → ℝ) :
    (risk (pos m x) z u + risk (neg m x) z v)/2 =
    (∑ i, m i * (1 - x i^2))/4 * dist2 u v +
      ∑ i, m i * dist2 (z i) (post x u v i) := by
  simp only [risk, ← sum_add_distrib, sum_div, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [dist2, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun l _ => ?_
  unfold pos neg post
  ring

theorem moment_certificate (h : Law m x) (p : Private m x c d)
    (hc : 0 ≤ c) :
    floorRisk c d ≤ (∑ i, m i * (1 - x i^2))/4 ∧
    ((∑ i, m i * (1 - x i^2))/4 ≤ floorRisk c d → area m x = cap c d) := by
  have u (i : I) : 2 * x i^2 ≤
      (1+c) * (|x i - c| + |x i - -c|) - 2*c := by
    have b := abs_le.mp (h.box i)
    have t := mul_le_mul_of_nonneg_left (show 2*c ≤ |x i - c| + |x i - -c| by
      linarith [neg_le_abs (x i - c), le_abs_self (x i - -c)]) (show 0 ≤ 1+c by linarith)
    rcases le_total c (x i) with e | e
    · rw [abs_of_nonneg (by linarith : 0 ≤ x i - c), abs_of_nonneg (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr b.2)]
    rcases le_total (x i) (-c) with f | f
    · rw [abs_of_nonpos (by linarith : x i - c ≤ 0), abs_of_nonpos (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr b.1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr f)]
  let F := fun i => (1+c)*m i - (1+c)/2*(m i*|x i-c| + m i*|x i - -c|)
  have point (i : I) (_ : i ∈ univ) : F i ≤ m i * (1 - x i^2) := by
    unfold F
    linarith only [mul_le_mul_of_nonneg_left (u i) (h.nn i)]
  have e : ∑ i, F i = (1+c) - (1+c)/2 * (pot m x c + pot m x (-c)) := by
    simp only [F, pot, sum_sub_distrib, sum_add_distrib, ← mul_sum, h.mass, mul_one]
  have b := sum_le_sum point
  have cp : 0 < 1+c := by linarith
  have t := mul_le_mul_of_nonneg_left (add_le_add p.1 p.2) cp.le
  unfold floorRisk
  refine ⟨by linarith only [b,e,t], fun sharp => ?_⟩
  have eq : ∑ i, F i = ∑ i, m i * (1 - x i^2) := by linarith only [b,e,t,sharp]
  have both : 2*(c+d*(1-c)) ≤ pot m x c + pot m x (-c) := by
    apply le_of_mul_le_mul_left _ cp
    linarith only [e,eq,sharp]
  have hi : pot m x c = c+d*(1-c) := by linarith [p.1,p.2]
  have lo : pot m x (-c) = c+d*(1-c) := by linarith [p.1,p.2]
  have edge (y : ℝ) (hy : y = 1 ∨ y = -1) : pot m x y = 1 := by
    rcases hy with rfl | rfl
    · unfold pot
      simp_rw [show ∀ i, |x i - 1| = 1 - x i from fun i =>
        by rw [abs_of_nonpos (sub_nonpos.mpr (abs_le.mp (h.box i)).2)]; ring]
      simp [mul_sub, sum_sub_distrib, h.mass, h.mean]
    · unfold pot
      simp_rw [show ∀ i, |x i - -1| = x i + 1 from fun i =>
        by rw [abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (h.box i)).1)]; ring]
      simp [mul_add, sum_add_distrib, h.mass, h.mean]
  have rep (i : I) : m i * pot m x (x i) =
      d*m i + (1-d)/2*(m i*|x i-c| + m i*|x i - -c|) := by
    by_cases m0 : m i = 0
    · simp [m0]
    have s := (sum_eq_sum_iff_of_le point).mp eq i (mem_univ i)
    unfold F at s
    have f : 1+c - (1+c)/2*(|x i-c| + |x i - -c|) = 1 - x i^2 := by
      apply mul_left_cancel₀ m0
      linarith only [s]
    rcases le_total c (x i) with a | a
    · rw [abs_of_nonneg (by linarith : 0 ≤ x i-c), abs_of_nonneg (by linarith)] at f ⊢
      have w : (x i - c)*(x i - 1) = 0 := by linarith only [f]
      rcases mul_eq_zero.mp w with w | w
      · rw [sub_eq_zero.mp w, hi]; ring
      · rw [edge _ (Or.inl (sub_eq_zero.mp w)), sub_eq_zero.mp w]; ring
    rcases le_total (x i) (-c) with v | v
    · rw [abs_of_nonpos (by linarith : x i-c ≤ 0), abs_of_nonpos (by linarith)] at f ⊢
      have w : (x i - -c)*(x i - -1) = 0 := by linarith only [f]
      rcases mul_eq_zero.mp w with w | w
      · rw [sub_eq_zero.mp w, lo]; ring
      · rw [edge _ (Or.inr (sub_eq_zero.mp w)), sub_eq_zero.mp w]; ring
    rw [abs_of_nonpos (by linarith : x i-c ≤ 0), abs_of_nonneg (by linarith)] at f ⊢
    have w : (x i - c)*(x i - -c) = 0 := by linarith only [f]
    rcases mul_eq_zero.mp w with w | w
    · rw [sub_eq_zero.mp w, hi]; ring
    · rw [sub_eq_zero.mp w, lo]; ring
  unfold area cap
  simp only [rep, sum_add_distrib, ← mul_sum, h.mass]
  unfold pot at hi lo
  rw [hi, lo]
  ring

theorem minimax_lower (h : Law m x) (p : Private m x c d) (hc : 0 ≤ c)
    (z : I → L → ℝ) (u v : L → ℝ) :
    floorRisk c d * dist2 u v ≤ worst m x z u v := by
  have nn (a b : L → ℝ) : 0 ≤ dist2 a b := sum_nonneg fun _ _ => sq_nonneg _
  have t := mul_le_mul_of_nonneg_right (moment_certificate h p hc).1 (nn u v)
  have r : 0 ≤ ∑ i, m i * dist2 (z i) (post x u v i) :=
    sum_nonneg fun i _ => mul_nonneg (h.nn i) (nn _ _)
  unfold worst
  linarith only [t, r, regret m x z u v, le_max_left (risk (pos m x) z u) (risk (neg m x) z v),
    le_max_right (risk (pos m x) z u) (risk (neg m x) z v)]

/-- A strict improvement over the envelope in actual optimal AUROC
forces a strict utility penalty for every nonconstant target pair. -/
theorem strict_tradeoff (h : Law m x) (p : Private m x c d) (hc : 0 ≤ c)
    (z : I → L → ℝ) (u v : L → ℝ) (sep : 0 < dist2 u v)
    (strict : area m x < cap c d) :
    floorRisk c d * dist2 u v < worst m x z u v := by
  have b : floorRisk c d < (∑ i, m i * (1 - x i^2))/4 := by
    by_contra! r
    exact strict.ne ((moment_certificate h p hc).2 r)
  have t := mul_lt_mul_of_pos_right b sep
  have r : 0 ≤ ∑ i, m i * dist2 (z i) (post x u v i) :=
    sum_nonneg fun i _ => mul_nonneg (h.nn i) (sum_nonneg fun _ _ => sq_nonneg _)
  unfold worst
  linarith only [t, r, regret m x z u v, le_max_left (risk (pos m x) z u) (risk (neg m x) z v),
    le_max_right (risk (pos m x) z u) (risk (neg m x) z v)]

theorem equalizer (c d : ℝ) (u v : L → ℝ) :
    risk (pos (mix d) (signal c)) (post (signal c) u v) u = floorRisk c d * dist2 u v ∧
    risk (neg (mix d) (signal c)) (post (signal c) u v) v = floorRisk c d * dist2 u v := by
  constructor <;> unfold risk dist2 <;> simp only [mul_sum] <;> rw [sum_comm] <;>
    refine sum_congr rfl fun l _ => ?_ <;>
    norm_num [pos, neg, mix, signal, post, floorRisk, Fin.sum_univ_succ] <;> ring

/-- The two endpoints are attained on the SAME experiment. A is a
universal cap over the DP class, R is an existential utility budget. -/
theorem joint_iff (hc : 0 ≤ c) (hu : c ≤ 1) (hd : 0 ≤ d) (hv : d ≤ 1)
    (u v : L → ℝ) (A R : ℝ) :
    ((∀ (T : Type) [Fintype T] (n y : T → ℝ), Law n y → Private n y c d →
        ∀ k, Fair k → auc n y k ≤ A) ∧
     (∃ (T : Type) (_ : Fintype T) (n y : T → ℝ) (z : T → L → ℝ),
       Law n y ∧ Private n y c d ∧ worst n y z u v ≤ R)) ↔
    cap c d ≤ A ∧ floorRisk c d * dist2 u v ≤ R := by
  obtain ⟨l, p, e⟩ := extremal hc hu hd hv
  constructor
  · rintro ⟨f, T, inst, n, y, z, hn, hp, hr⟩
    have t := f _ _ _ l p _ (rank_fair (signal c))
    rw [(attack_optimum l _ (rank_fair (signal c))).2, e] at t
    exact ⟨t, (minimax_lower hn hp hc z u v).trans hr⟩
  · rintro ⟨a, r⟩
    refine ⟨fun _ _ _ _ h q k hk => (attack_optimum h k hk).1.trans
      ((ceiling h q hc hu hd hv).trans a),
      Fin 4, inferInstance, mix d, signal c, post (signal c) u v, l, p, ?_⟩
    rw [worst, (equalizer c d u v).1, (equalizer c d u v).2, max_self]
    exact r

/-- The smaller the worst squared error, the smaller the possible
worst-case margin on a misclassified item. Includes ties as failures. -/
theorem margin_flip (z u : L → ℝ) (a b : L) (hne : a ≠ b)
    (correct : u b ≤ u a) (flip : z a ≤ z b) :
    (u a - u b)^2 ≤ 2 * dist2 z u := by
  classical
  have s : ∑ l ∈ ({a,b} : Finset L), (z l - u l)^2 ≤ dist2 z u :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [sum_pair hne] at s
  have g := pow_le_pow_left₀ (sub_nonneg.mpr correct)
    (show u a - u b ≤ (u a - z a) + (z b - u b) by linarith) 2
  linarith [sq_nonneg ((u a - z a) - (z b - u b))]

theorem margin_sharp :
    let u : Fin 3 → ℝ := ![3,1,-2]
    let z : Fin 3 → ℝ := ![2,2,-2]
    z 0 = z 1 ∧ 0 < dist2 z u ∧ (u 0 - u 1)^2 = 2 * dist2 z u := by
  norm_num [dist2, Fin.sum_univ_succ]

/-- A cap on the actual optimal attack can be stricter than the DP
envelope. Six real moments suffice to preserve both conditional risks
and both DP constraints while never increasing the optimal attack. -/
def Candidate (c d A R : ℝ) (u v : L → ℝ) (m x : I → ℝ) (z : I → L → ℝ) :=
  Law m x ∧ Private m x c d ∧ area m x ≤ A ∧ worst m x z u v ≤ R

theorem compress {A R : ℝ} {z : I → L → ℝ} {u v : L → ℝ}
    (h : Candidate c d A R u v m x z) :
    ∃ (T : Type) (_ : Fintype T) (n y : T → ℝ) (f : T → L → ℝ),
      Fintype.card T ≤ 7 ∧ Candidate c d A R u v n y f := by
  classical
  obtain ⟨l, p, a, r⟩ := h
  let V : I → Fin 6 → ℝ := fun i => ![x i, |x i - c|, |x i - -c|,
    (1+x i)*dist2 (z i) u, (1-x i)*dist2 (z i) v, pot m x (x i)]
  have b : ∑ i, m i • V i ∈ convexHull ℝ (Set.range V) :=
    mem_convexHull_of_exists_fintype m V l.nn l.mass (fun i => ⟨i,rfl⟩) rfl
  obtain ⟨T, inst, w, n, sub, lin, nn, mass, e⟩ := eq_pos_convex_span_of_mem_convexHull b
  choose f hf using (show ∀ j, ∃ i, V i = w j from fun j => sub ⟨j,rfl⟩)
  have card := lin.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [Module.finrank_pi, Fintype.card_fin] at card
  have mom (k : Fin 6) : ∑ j, n j * V (f j) k = ∑ i, m i * V i k := by
    have q := congrFun e k
    change (∑ j, n j • w j) k = (∑ i, m i • V i) k at q
    rw [Finset.sum_apply, Finset.sum_apply] at q
    simp_rw [hf]
    exact q
  let y := x ∘ f
  have q : Law n y :=
    ⟨fun j => (nn j).le, mass, (mom 0).trans l.mean, fun j => l.box (f j)⟩
  refine ⟨T, inst, n, y, z ∘ f, card, q, ⟨(mom 1).trans_le p.1, (mom 2).trans_le p.2⟩, ?_, ?_⟩
  · have t := tangent l q
    have k : ∑ j, n j * pot m x (y j) = ∑ i, m i * pot m x (x i) := mom 5
    rw [k] at t
    unfold area at *
    linarith only [a,t]
  · have t := mom 3
    have k := mom 4
    simp only [V, Matrix.cons_val, ← mul_assoc] at t k
    unfold worst risk pos neg at *
    simp only [y, Function.comp_apply, t, k]
    exact r

theorem actual_frontier_iff (c d A R : ℝ) (u v : L → ℝ) :
    (∃ (T : Type) (_ : Fintype T) (n y : T → ℝ) (f : T → L → ℝ),
      Candidate c d A R u v n y f) ↔
    (∃ (T : Type) (_ : Fintype T) (n y : T → ℝ) (f : T → L → ℝ),
      Fintype.card T ≤ 7 ∧ Candidate c d A R u v n y f) := by
  constructor
  · rintro ⟨T, inst, n, y, f, h⟩
    exact compress h
  · rintro ⟨T, inst, n, y, f, _, h⟩
    exact ⟨T, inst, n, y, f, h⟩


/-- A common conditional suffix may depend on the complete prefix.
This preserves the optimal ranking AND the two risks of a prefix readout. -/
theorem suffix (h : Law m x) (K : I → J → ℝ) (hn : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i, ∑ j, K i j = 1) (z : I → L → ℝ) (u v : L → ℝ) :
    let w := fun t : I × J => m t.1 * K t.1 t.2
    let y := fun t : I × J => x t.1
    Law w y ∧ area w y = area m x ∧
      worst w y (fun t => z t.1) u v = worst m x z u v := by
  intro w y
  have s (f : I → ℝ) : ∑ t, w t * f t.1 = ∑ i, m i * f i := by
    rw [Fintype.sum_prod_type]
    simp only [w, ← sum_mul, ← mul_sum, hs, mul_one]
  have t (a : ℝ) : pot w y a = pot m x a := s (fun i => |x i - a|)
  refine ⟨⟨fun i => mul_nonneg (h.nn _) (hn _ _), ?_, (s x).trans h.mean,
    fun i => h.box i.1⟩, ?_, ?_⟩
  · simpa only [mul_one, h.mass] using s (fun _ => 1)
  · simp only [area, t]
    rw [s (fun i => pot m x (x i))]
  · unfold worst risk pos neg
    simp only [mul_assoc, y]
    rw [s (fun i => (1 + x i) * dist2 (z i) u), s (fun i => (1 - x i) * dist2 (z i) v)]

/-- Same AUROC, different optimal worst risks. For d=1/5,c=0 this is
an erasure law. For d=0,c=9/25 it is binary randomized response. -/
theorem same_area_distinct_risk :
    cap 0 (1/5) = 17/25 ∧ cap (9/25) 0 = 17/25 ∧
    floorRisk 0 (1/5) = 1/5 ∧ floorRisk (9/25) 0 = 136/625 ∧ (1:ℝ)/5 < 136/625 := by
  norm_num [cap, floorRisk]

theorem joint_witness :
    let n := mix (1/10)
    let y := signal (1/3)
    let u : Fin 3 → ℝ := ![1,0,0]
    let v : Fin 3 → ℝ := ![0,1,0]
    Law n y ∧ Private n y (1/3) (1/10) ∧ auc n y (rank y) = 73/100 ∧
      worst n y (post y u v) u v = 2/5 ∧
      worst n y (post y (fun _ : Fin 1 => 1) (fun _ => 0))
        (fun _ => 1) (fun _ => 0) = 1/5 := by
  obtain ⟨l,p,e⟩ := extremal (c:=1/3) (d:=1/10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  dsimp only
  refine ⟨l,p,?_,?_,?_⟩
  · rw [(attack_optimum l _ (rank_fair (signal (1/3)))).2, e]
    norm_num [cap]
  all_goals
    rw [worst, (equalizer _ _ _ _).1, (equalizer _ _ _ _).2, max_self]
    norm_num [floorRisk, dist2, Fin.sum_univ_succ]

/-- With the class fixed, an attack cap A allows attainment of the
minimax risk exactly when it admits the extremal AUROC. -/
theorem exact_cost_iff (hc : 0 ≤ c) (hu : c ≤ 1) (hd : 0 ≤ d) (hv : d ≤ 1)
    (u v : L → ℝ) (sep : 0 < dist2 u v) (A : ℝ) :
    (∃ (T : Type) (_ : Fintype T) (n y : T → ℝ) (f : T → L → ℝ),
      Candidate c d A (floorRisk c d * dist2 u v) u v n y f) ↔ cap c d ≤ A := by
  constructor
  · rintro ⟨T, inst, n, y, f, l, p, a, r⟩
    by_contra! b
    exact (strict_tradeoff l p hc f u v sep (a.trans_lt b)).not_ge r
  · intro b
    obtain ⟨l,p,e⟩ := extremal hc hu hd hv
    refine ⟨Fin 4, inferInstance, mix d, signal c, post (signal c) u v, l,p,e.trans_le b,?_⟩
    rw [worst, (equalizer _ _ _ _).1, (equalizer _ _ _ _).2, max_self]

/-- Uniform two-atom mixture with actual AUROC 0.60, strictly below
0.73. One can meet the 0.62 bar, but the optimal risk goes up. -/
theorem strict_witness :
    let n := mix 0
    let y := signal (1/5)
    let u := fun _ : Fin 1 => (1:ℝ)
    let v := fun _ : Fin 1 => (0:ℝ)
    Candidate (1/3) (1/10) (31/50) (6/25) u v n y (post y u v) ∧
      area n y = 3/5 ∧ worst n y (post y u v) u v = 6/25 ∧
      floorRisk (1/3) (1/10) * dist2 u v < 6/25 := by
  obtain ⟨l,_,e⟩ := extremal (c:=1/5) (d:=0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  dsimp only
  refine ⟨⟨l,?_,?_,?_⟩,?_,?_,?_⟩
  · norm_num [Private, pot, mix, signal, Fin.sum_univ_succ]
  · rw [e]; norm_num [cap]
  · rw [worst, (equalizer _ _ _ _).1, (equalizer _ _ _ _).2, max_self]
    norm_num [floorRisk, dist2, Fin.sum_univ_succ]
  · rw [e]; norm_num [cap]
  · rw [worst, (equalizer _ _ _ _).1, (equalizer _ _ _ _).2, max_self]
    norm_num [floorRisk, dist2, Fin.sum_univ_succ]
  · norm_num [floorRisk, dist2, Fin.sum_univ_succ]

/-- Coupling score draws instead of sampling independently changes
the win probability even with identical uniform marginals. -/
theorem dependent_pair_countermodel :
    let n := fun _ : Fin 3 => (1:ℝ)/3
    let y := fun _ : Fin 3 => (0:ℝ)
    let s : Fin 3 → ℝ := ![0,1,2]
    let f : Fin 3 → Fin 3 := ![2,0,1]
    Function.Bijective f ∧ auc n y (rank s) = 1/2 ∧
      (∑ i, n i * rank s i (f i)) = 2/3 := by
  dsimp only
  constructor
  · apply (Finite.injective_iff_bijective).mp
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  · norm_num [auc, pos, neg, rank, Fin.sum_univ_succ]


/-! Hard multiclass outputs. There are K equally weighted alternatives.
For target i the negative law pools the K-1 other worlds uniformly.
N below is unnormalized; both sides of a ranking bound carry K-1. -/
section Hard
variable [DecidableEq L]

def flag (i j : L) : ℝ := if i = j then 1 else 0
def rest (C : L → L → ℝ) (i y : L) := (∑ j, C j y) - C i y
def Channel (C : L → L → ℝ) := (∀ i j, 0 ≤ C i j) ∧ ∀ i, ∑ j, C i j = 1
def wins (P Q : L → ℝ) (k : L → L → ℝ) := ∑ u, ∑ v, P u * Q v * k u v
def Protected (C : L → L → ℝ) (A : ℝ) :=
  ∀ i k, Fair k → wins (C i) (rest C i) k ≤ ((Fintype.card L:ℝ)-1)*A
def hardCost (C : L → L → ℝ) (i : L) := ∑ j, C i j * dist2 (flag i) (flag j)
def rrK (g : ℝ) (i j : L) := (1-g)/(Fintype.card L:ℝ) + g*flag i j

theorem hard_cost (C : L → L → ℝ) (h : Channel C) (i : L) :
    hardCost C i = 2*(1-C i i) := by
  have e (j : L) : dist2 (flag i) (flag j) = 2 - 2*flag i j := by
    by_cases a : i = j
    · subst j
      simp [dist2, flag]
    have t (l : L) : (flag i l - flag j l)^2 = flag i l + flag j l := by
      unfold flag
      split_ifs <;> first | ring1 | grind
    simp only [dist2, t, sum_add_distrib]
    norm_num [flag, a]
  unfold hardCost
  simp_rw [e]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.2]
  simp [flag, mul_ite]
  ring

omit [DecidableEq L] in
theorem rest_mass (C : L → L → ℝ) (h : Channel C) (i : L) :
    ∑ j, rest C i j = (Fintype.card L:ℝ) - 1 := by
  unfold rest
  rw [sum_sub_distrib, sum_comm]
  simp [h.2]

omit [DecidableEq L] in
theorem gain (P Q : L → ℝ) (k : L → L → ℝ) (hk : Fair k) :
    2 * wins P Q k = (∑ u, P u)*(∑ v, Q v) +
      ∑ u, ∑ v, (P u*Q v - P v*Q u)*k u v := by
  have t : (∑ u, ∑ v, P v*Q u*k u v) = (∑ u, P u)*(∑ v, Q v) - wins P Q k := by
    rw [sum_comm]
    unfold wins
    rw [sum_mul]
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    linear_combination P i * Q j * hk.2 i j
  simp only [sub_mul, sum_sub_distrib, t]
  unfold wins
  ring

/-- A necessary attack reads only the class prediction. The lower
bound thus applies even if additional snapshot information is available. -/
theorem hard_lower (C : L → L → ℝ) (h : Channel C) {A R : ℝ}
    (p : Protected C A) (r : ∀ i, hardCost C i ≤ R)
    (card : 1 < (Fintype.card L : ℝ)) :
    4*((Fintype.card L:ℝ)-1)*(1-A) ≤ (Fintype.card L:ℝ)*R := by
  let n : ℝ := Fintype.card L
  have b (i : L) : n*C i i - ∑ j, C j i ≤ (n-1)*(2*A-1) := by
    let k := fun u v => (1 + flag i u - flag i v)/2
    have fair : Fair k := by
      constructor
      · intro u v
        unfold k flag
        split_ifs <;> norm_num
      · intro u v
        unfold k
        ring
    have e : 2 * wins (C i) (rest C i) k = (n-1) + (n-1)*C i i - rest C i i := by
      unfold wins
      simp only [mul_sum]
      have f (u v : L) : 2*(C i u * rest C i v * k u v) =
          C i u * rest C i v + C i u * flag i u * rest C i v -
          C i u * (rest C i v * flag i v) := by unfold k; ring
      simp only [f, sum_sub_distrib, sum_add_distrib, ← mul_sum, rest_mass C h,
        ← sum_mul, h.2]
      simp [flag, mul_ite, n]
      ring
    have t := p i k fair
    unfold n rest at *
    linarith only [e,t]
  have s := sum_le_sum (s:=univ) (fun i _ => b i)
  rw [sum_sub_distrib, ← mul_sum, sum_comm] at s
  have t := sum_le_sum (s:=univ) (fun i _ => r i)
  simp only [hard_cost C h, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at t
  simp only [h.2, sum_const, card_univ, nsmul_eq_mul, mul_one, n] at s
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card L:ℝ) by linarith)
  linarith only [s, mul_le_mul_of_nonneg_left t (show 0 ≤ (Fintype.card L:ℝ) by linarith)]

theorem hard_attain {A : ℝ} (ha : 1/2 ≤ A) (hb : A ≤ 1)
    (card : 1 < (Fintype.card L : ℝ)) :
    Channel (rrK (L:=L) (2*A-1)) ∧ Protected (rrK (L:=L) (2*A-1)) A ∧
    ∀ i : L, (Fintype.card L:ℝ)*hardCost (rrK (2*A-1)) i =
      4*((Fintype.card L:ℝ)-1)*(1-A) := by
  let g := 2*A-1
  have g0 : 0 ≤ g := by unfold g; linarith
  have gp : 0 < (Fintype.card L:ℝ) := by linarith
  have h : Channel (rrK (L:=L) g) := by
    constructor
    · intro i j
      unfold rrK
      exact add_nonneg (div_nonneg (by unfold g; linarith) gp.le)
        (mul_nonneg g0 (by unfold flag; split <;> norm_num))
    · intro i
      simp [rrK, sum_add_distrib, flag]
      field_simp
      ring
  refine ⟨h, ?_, ?_⟩
  · intro i k hk
    have col (v : L) : ∑ j : L, rrK g j v = 1 := by
      simp [rrK, sum_add_distrib, flag]
      field_simp
      ring
    have e := gain (rrK g i) (rest (rrK g) i) k hk
    rw [h.2, rest_mass _ h, one_mul] at e
    have t : (∑ u, ∑ v, (rrK g i u * rest (rrK g) i v - rrK g i v * rest (rrK g) i u) *
        k u v) ≤ ∑ u, ∑ v, g * flag i u * (1-flag i v) := by
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      rw [rest, rest, col, col]
      have ub : k u v ≤ 1 := by linarith [hk.2 u v, hk.1 v u]
      unfold rrK flag
      split_ifs <;> linarith only [mul_le_mul_of_nonneg_left ub g0, mul_nonneg g0 (hk.1 u v)]
    simp only [← mul_sum, sum_sub_distrib, ← sum_mul] at t
    simp [flag] at t
    change wins (rrK g i) (rest (rrK g) i) k ≤ _
    unfold g at *
    linarith only [e,t]
  · intro i
    rw [hard_cost _ h]
    simp [rrK, g, flag]
    field_simp
    ring

theorem hard_examples :
    (∀ i : Fin 2, hardCost (rrK (6/25)) i = 19/25) ∧
    (∀ i : Fin 3, hardCost (rrK (6/25)) i = 76/75) ∧
    (Protected (rrK (L:=Fin 3) (6/25)) (31/50) ∧
      ¬ Protected (rrK (L:=Fin 3) (6/25)) (61/100)) := by
  have p := hard_attain (L:=Fin 2) (A:=31/50) (by norm_num) (by norm_num) (by norm_num)
  have q := hard_attain (L:=Fin 3) (A:=31/50) (by norm_num) (by norm_num) (by norm_num)
  norm_num at p q
  have b (i : Fin 3) : hardCost (rrK (6/25)) i = 76/75 := by linarith [q.2.2 i]
  refine ⟨fun i => ?_, b, ⟨q.2.1,fun no => ?_⟩⟩
  · fin_cases i <;> norm_num <;> linarith [p.2.2.1,p.2.2.2]
  · have w := hard_lower _ q.1 no (fun i => (b i).le) (by norm_num)
    norm_num at w

end Hard

open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- X is harm in [0,1]. Use one observation per independent paired
trial. No independence between different endpoints is assumed. -/
theorem lower_tail [Nonempty I] (X : I → Ω → ℝ) (ind : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ)
    (rng : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0:ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | (Fintype.card I : ℝ)*r ≤ ∑ i, ((∫ w, X i w ∂μ) - X i ω)} ≤
      Real.exp (-2 * Fintype.card I * r^2) := by
  let Y := fun i ω => (∫ w, X i w ∂μ) - X i ω
  have hi : iIndepFun Y μ :=
    ind.comp (fun i a => (∫ w, X i w ∂μ) - a) (fun _ => measurable_const.sub measurable_id)
  have b (i : I) : HasSubgaussianMGF (Y i) ((1/2 : ℝ≥0)^2) μ := by
    have negR : ∀ᵐ ω ∂μ, -X i ω ∈ Set.Icc (-1:ℝ) 0 := by
      filter_upwards [rng i] with ω h using ⟨neg_le_neg h.2, neg_nonpos.mpr h.1⟩
    have g := hasSubgaussianMGF_of_mem_Icc (meas i).neg negR
    simpa [Y, integral_neg, sub_eq_add_neg, add_comm] using g
  have t := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (c:=fun _ => (1/2 : ℝ≥0)^2) (s:=univ) (fun i _ => b i)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) hr)
  refine t.trans (le_of_eq ?_)
  congr 1
  simp
  have u : (0:ℝ) < Fintype.card I := by positivity
  field_simp

/-- Binding the schedule to the independent unit IDs, two distinct
snapshot draws and the frozen endpoint policy. An option allows omission. -/
structure Slot where
  unit : ℕ
  memberDraw : ℕ
  absentDraw : ℕ
  policy : ℕ
  deriving DecidableEq

def Complete (plan : J → I → Slot) (seen : J → I → Option Slot) : Prop :=
  (∀ j i, seen j i = some (plan j i)) ∧
  (∀ j, Function.Injective (fun i => (plan j i).unit)) ∧
  (∀ j, Function.Injective (fun i => (plan j i).memberDraw)) ∧
  (∀ j, Function.Injective (fun i => (plan j i).absentDraw)) ∧
  (∀ j i k, (plan j i).memberDraw ≠ (plan j k).absentDraw)

def Accept (plan : J → I → Slot) (seen : J → I → Option Slot)
    (data : J → I → ℝ) (bar : J → ℝ) (r : ℝ) : Prop :=
  Complete plan seen ∧ ∀ j, (∑ i, data j i) + Fintype.card I * r ≤ Fintype.card I * bar j

omit [Fintype J] in
theorem reject_bad_binding {plan : J → I → Slot} {seen : J → I → Option Slot}
    {data : J → I → ℝ} {bar : J → ℝ} {r : ℝ} (j : J) (i k : I)
    (bad : seen j i = none ∨ (∃ s, seen j i = some s ∧ s.policy ≠ (plan j i).policy) ∨
      (i ≠ k ∧ (plan j i).unit = (plan j k).unit) ∨
      (i ≠ k ∧ (plan j i).memberDraw = (plan j k).memberDraw) ∨
      (i ≠ k ∧ (plan j i).absentDraw = (plan j k).absentDraw) ∨
      (plan j i).memberDraw = (plan j k).absentDraw) :
    ¬Accept plan seen data bar r := by
  rintro ⟨⟨e,u,m,a,b⟩,_⟩
  rcases bad with h | ⟨s,t,v⟩ | ⟨n,t⟩ | ⟨n,t⟩ | ⟨n,t⟩ | h
  · rw [e] at h
    contradiction
  · rw [e] at t
    exact v (congrArg Slot.policy (Option.some.inj t.symm))
  · exact n (u j t)
  · exact n (m j t)
  · exact n (a j t)
  · exact b j i k h

def retainedHarm (candidate baseline : ℝ) := (20 * (1-candidate) + 19 * baseline)/39

theorem retention_iff (a b r : ℝ) :
    retainedHarm a b + r ≤ 20/39 ↔ 19/20*b + 39/20*r ≤ a := by
  unfold retainedHarm
  constructor <;> intro h <;> linarith

theorem retention_boundary :
    retainedHarm (969/1000) 1 + 1/100 > 20/39 ∧
    (19:ℝ)/20 + 1/100 ≤ 969/1000 ∧
    retainedHarm (1939/2000) 1 + 1/100 = 20/39 ∧
    retainedHarm 1 1 < 20/39 ∧ 20/39 < retainedHarm (9/10) 1 := by
  norm_num [retainedHarm]

omit [Fintype J] in
/-- A deterministic converse. Acceptance is EXACTLY robust feasibility
over all simultaneous one-sided error bars, even at equality. -/
theorem robust_iff (plan : J → I → Slot) (seen : J → I → Option Slot)
    (data : J → I → ℝ) (bar : J → ℝ) (r : ℝ) :
    Accept plan seen data bar r ↔ Complete plan seen ∧
      ∀ truth : J → ℝ, (∀ j, truth j ≤ (∑ i, data j i) + Fintype.card I * r) →
        ∀ j, truth j ≤ Fintype.card I * bar j := by
  constructor
  · rintro ⟨e,b⟩
    exact ⟨e, fun _ t j => (t j).trans (b j)⟩
  · rintro ⟨e,b⟩
    exact ⟨e,b _ (fun _ => le_rfl)⟩

/-- The false-pass probability, unconditional over preregistered paired
trials. No conditioning on having accepted, and no random stopping. -/
theorem paired_trial_receipt_implies_simultaneous_gate [Nonempty I]
    (plan : J → I → Slot) (seen : Ω → J → I → Option Slot)
    (X : J → I → Ω → ℝ) (bar : J → ℝ)
    (ind : ∀ j, iIndepFun (X j) μ)
    (meas : ∀ j i, AEMeasurable (X j i) μ)
    (rng : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (0:ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | Accept plan (seen ω) (fun j i => X j i ω) bar r ∧
      ∃ j, Fintype.card I * bar j < ∑ i, ∫ w, X j i w ∂μ} ≤
      Fintype.card J * Real.exp (-2 * Fintype.card I * r^2) := by
  let E := fun j => {ω | (Fintype.card I : ℝ)*r ≤
    ∑ i, ((∫ w, X j i w ∂μ) - X j i ω)}
  refine (measureReal_mono (μ:=μ) (s₂:=⋃ j, E j) ?_ (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le E).trans ?_)
  · rintro ω ⟨⟨_, b⟩, j, hj⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    simp only [E, Set.mem_ofPred_eq, sum_sub_distrib]
    linarith only [b j,hj]
  · simpa [E] using sum_le_sum (s:=univ) (fun j _ => lower_tail (X j) (ind j) (meas j) (rng j) hr)

/-- Integer certificate in verify.py. Avoids a floating logarithm at
the gate. k is chosen so that 20*m*32^k ≤ 33^k. -/
theorem radius_certificate (m n k : ℕ) (r : ℝ)
    (a : (20:ℝ)*m ≤ (33/32:ℝ)^k) (b : (k:ℝ)/32 ≤ 2*n*r^2) :
    (m:ℝ) * Real.exp (-2 * n * r^2) ≤ 1/20 := by
  have t : (20:ℝ)*m ≤ Real.exp (2*n*r^2) := by
    calc
      _ ≤ (33/32:ℝ)^k := a
      _ ≤ (Real.exp (1/32))^k := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1/32)]) _
      _ = Real.exp ((k:ℝ)*(1/32)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  rw [show (-2:ℝ)*n*r^2 = -(2*n*r^2) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<20)]
  linarith

/-- Half ties and full-denominator paired hits in the executable gate.
The second test is the same normalized [0,1] harm used for concentration. -/
theorem count_gate (n w t a b r : ℝ) (hn : 0 < n) :
    ((2*w+t)/(2*n) + r ≤ 31/50 ∧ (20*a-19*b)/(20*n) - 39/20*r ≥ 0) ↔
    (w+t/2 + n*r ≤ n*(31/50) ∧ (20*(n-a)+19*b)/39 + n*r ≤ n*(20/39)) := by
  constructor
  · rintro ⟨p,q⟩
    constructor
    · field_simp at p
      linarith
    · field_simp at q
      linarith
  · rintro ⟨p,q⟩
    constructor
    · field_simp
      linarith
    · field_simp
      linarith

/-- A finite rational certificate for the CPU fixture's largest attack
count and paired hit totals. The values here do not attest their origin. -/
theorem count_witness :
    let r : ℝ := 11141452/1000000000
    (4:ℝ)*Real.exp (-2*18000*r^2) ≤ 1/20 ∧
    (2*5779+8899)/(2*18000:ℝ) + r ≤ 31/50 ∧
    (20*15021-19*15138)/(20*18000:ℝ) - 39/20*r ≥ 0 := by
  intro r
  refine ⟨radius_certificate 4 18000 143 r ?_ ?_, ?_, ?_⟩ <;> norm_num [r]

def schedule (j i : Fin 2) : Slot := ⟨i.val, i.val, 2+i.val, 11+j.val⟩

theorem paired_witness :
    let plan := schedule
    let seen := fun j i => some (schedule j i)
    let harm := fun j i : Fin 2 => if j = 0 then (if i = 0 then (1:ℝ) else 0)
      else retainedHarm 1 1
    let bar := fun j : Fin 2 => if j = 0 then (31:ℝ)/50 else 20/39
    Accept plan seen harm bar (1/100) ∧ ¬Accept plan seen harm bar (3/100) ∧
      ¬Accept plan (fun _ _ => none) harm bar (1/100) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro _ i k h
      exact Fin.ext h
    · intro _ i k h
      exact Fin.ext h
    · intro _ i k h
      exact Fin.ext (Nat.add_left_cancel h)
    · intro _ i k
      simp only [schedule]
      omega
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ, retainedHarm]
  · intro h
    have u := h.2 1
    norm_num [Fin.sum_univ_succ, retainedHarm] at u
  · exact reject_bad_binding 0 1 0 (Or.inl rfl)

end M30
end

#print axioms M30.masses
#print axioms M30.rank_fair
#print axioms M30.attack_optimum
#print axioms M30.hockey_coordinates
#print axioms M30.min_psd
#print axioms M30.energy
#print axioms M30.tangent
#print axioms M30.extremal
#print axioms M30.ceiling
#print axioms M30.regret
#print axioms M30.moment_certificate
#print axioms M30.minimax_lower
#print axioms M30.strict_tradeoff
#print axioms M30.equalizer
#print axioms M30.joint_iff
#print axioms M30.margin_flip
#print axioms M30.margin_sharp
#print axioms M30.compress
#print axioms M30.actual_frontier_iff
#print axioms M30.suffix
#print axioms M30.same_area_distinct_risk
#print axioms M30.joint_witness
#print axioms M30.exact_cost_iff
#print axioms M30.strict_witness
#print axioms M30.dependent_pair_countermodel
#print axioms M30.hard_cost
#print axioms M30.rest_mass
#print axioms M30.gain
#print axioms M30.hard_lower
#print axioms M30.hard_attain
#print axioms M30.hard_examples
#print axioms M30.lower_tail
#print axioms M30.reject_bad_binding
#print axioms M30.retention_iff
#print axioms M30.retention_boundary
#print axioms M30.robust_iff
#print axioms M30.paired_trial_receipt_implies_simultaneous_gate
#print axioms M30.radius_certificate
#print axioms M30.count_gate
#print axioms M30.count_witness
#print axioms M30.paired_witness
