import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace SevenReal
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Curvature in one whitened eigendirection, after removing constants.
def quad (v m x : ℝ) := (x^2 - (x-m)^2/v)/2

theorem curvature (v m x y t : ℝ) (hv : 0 < v) :
    quad v m (t*x + (1-t)*y) - (t*quad v m x + (1-t)*quad v m y) =
    t*(1-t)*(1-v)*(x-y)^2/(2*v) := by
  unfold quad
  field_simp
  ring

theorem strict_gain (v m x y t : ℝ) (hv : 0 < v) (hu : v < 1)
    (ht : 0 < t) (hl : t < 1) (diff : x ≠ y) :
    t*quad v m x + (1-t)*quad v m y < quad v m (t*x + (1-t)*y) := by
  apply sub_pos.mp
  rw [curvature v m x y t hv]
  have a := sub_pos.mpr hu
  have b := sub_pos.mpr hl
  have c := sq_pos_of_ne_zero (sub_ne_zero.mpr diff)
  positivity

theorem tv_orphan (leak keep tv α : ℝ) (event : |keep-leak| ≤ tv)
    (h : 1 - α ≤ keep) : 1 - α - tv ≤ leak := by
  linarith [(abs_le.mp event).2]

-- A direction is preserved exactly when its interaction with the rest vanishes.
theorem orthogonal (u v : E) (h : ⟪u,v⟫ = 0) : ⟪u,u+v⟫ = ‖u‖^2 := by
  rw [inner_add_right, h, add_zero, real_inner_self_eq_norm_sq]

theorem agree (u v : E) (h : 0 ≤ ⟪u,v⟫) : ‖u‖^2 ≤ ‖u+v‖^2 := by
  rw [norm_add_sq_real]
  nlinarith [sq_nonneg ‖v‖]

omit [InnerProductSpace ℝ E] in
theorem center_cancel (u v c : E) : (u-c) - (v-c) = u-v := sub_sub_sub_cancel_right u v c

-- Projected row difference u, normalized hidden y, full affine offset c.
theorem affine (u y : E) (c R : ℝ) (h : ‖y‖ ≤ R) :
    |⟪u,y⟫ + c| ≤ R * ‖u‖ + |c| := by
  apply le_trans (abs_add_le _ _)
  refine add_le_add ?_ le_rfl
  rw [mul_comm R]
  exact (abs_real_inner_le_norm u y).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem eval_pair (u y : E) (c R x z a b common ea eb : ℝ)
    (h : ‖y‖ ≤ R) (ideal : a-b = ⟪u,y⟫ + c)
    (ha : |x - (a + common)| ≤ ea) (hb : |z - (b + common)| ≤ eb) :
    |x-z| ≤ R * ‖u‖ + |c| + ea + eb := by
  have hh := affine u y c R h
  rw [← ideal] at hh
  rw [abs_le] at ha hb hh ⊢
  constructor <;> linarith

-- Worst relative validation regret on a fixed segment with linear coefficient at most b.
theorem safe_step (a b t : ℝ) (ht : 0 ≤ t) (h : a*t + 2*b ≤ 0) :
    a*t^2 + 2*b*t ≤ 0 := by
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h ht]

theorem step_necessary (a b t : ℝ) (ht : 0 < t) (h : a*t^2 + 2*b*t ≤ 0) :
    a*t + 2*b ≤ 0 := by
  by_contra! hp
  nlinarith [mul_pos hp ht]

theorem relative_quarantine (new old eps floor err : ℝ)
    (test : new - (1+eps)*old - floor ≤ -err) :
    new + err ≤ (1+eps)*old + floor := by linarith

theorem conservative_bet (w p u d l : ℝ)
    (hw : 0 ≤ w) (hp : 0 ≤ p) (hq : p ≤ 1/2) (hl : 0 ≤ l)
    (hu : u ≤ w*(1+l)) (hd : d ≤ w*(1-l)) :
    p*u + (1-p)*d ≤ w := by
  have h1 := mul_le_mul_of_nonneg_left hu hp
  have h2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1-p by linarith)
  have h3 := mul_nonneg (show 0 ≤ 1-2*p by linarith) (mul_nonneg hw hl)
  linarith

theorem ridge_winner_changes :
    (2:ℝ) > 1 ∧ (2:ℝ)/5 < 1/2 := by norm_num

theorem shrink_optimal (a b t : ℝ) (ha : 0 < a) :
    a*(-b/a)^2 + 2*b*(-b/a) ≤ a*t^2 + 2*b*t := by
  apply (mul_le_mul_iff_right₀ ha).mp
  have h : a * (a*t^2 + 2*b*t) - a * (a*(-b/a)^2 + 2*b*(-b/a)) = (a*t+b)^2 := by
    field_simp
    ring
  exact sub_nonneg.mp (h.symm ▸ sq_nonneg _ : 0 ≤ a * (a*t^2 + 2*b*t) - a * (a*(-b/a)^2 + 2*b*(-b/a)))

#print axioms curvature
#print axioms strict_gain
#print axioms tv_orphan
#print axioms orthogonal
#print axioms agree
#print axioms center_cancel
#print axioms affine
#print axioms eval_pair
#print axioms safe_step
#print axioms step_necessary
#print axioms relative_quarantine
#print axioms conservative_bet
#print axioms ridge_winner_changes
#print axioms shrink_optimal
end SevenReal
