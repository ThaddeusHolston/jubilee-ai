import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! [PROVED] Analytic companion to the pure Init kernel. -/
set_option autoImplicit false
namespace NeuroGenesis.RealLaws

/-- [DESIGN SPEC] One old coordinate. S is the unnormalized sum of squares. -/
noncomputable def coord (d S eps g x : ℝ) : ℝ := g * x / Real.sqrt (S / d + eps)

theorem compensation (d D S eps g x : ℝ) (hd : 0 < d) (hD : 0 < D) :
    coord D S (d / D * eps) (Real.sqrt (d / D) * g) x = coord d S eps g x := by
  have h : 0 < d / D := div_pos hd hD
  have hs : Real.sqrt (d / D) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have eq : S / D + d / D * eps = d / D * (S / d + eps) := by
    field_simp
  unfold coord
  rw [eq, Real.sqrt_mul h.le, mul_assoc, mul_div_mul_left _ _ hs]

theorem naive_real_drift : coord 1 1 1 1 1 ≠ coord 2 1 1 1 1 := by
  unfold coord
  norm_num
  intro heq
  have h := congrArg (fun u : ℝ => u ^ 2) heq
  norm_num [div_pow, Real.sq_sqrt] at h

noncomputable def output (base feature a : ℝ) : ℝ := base + a * feature
noncomputable def loss (base feature y a : ℝ) : ℝ := (output base feature a - y) ^ 2

theorem escape_deriv (b v y : ℝ) :
    HasDerivAt (loss b v y) (2 * (b - y) * v) 0 := by
  have h := ((((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add b).sub_const y).pow 2
  change HasDerivAt ((fun a : ℝ => b + a * v - y) ^ 2) _ _
  simpa using h

theorem escape_iff (b v y : ℝ) :
    deriv (loss b v y) 0 ≠ 0 ↔ b ≠ y ∧ v ≠ 0 := by
  rw [(escape_deriv b v y).deriv]
  simp [sub_eq_zero, not_or]

theorem zero_drift_nonzero_derivative :
    output 0 1 0 = 0 ∧ deriv (loss 0 1 1) 0 = -2 ∧ deriv (loss 0 1 1) 0 ≠ 0 := by
  rw [(escape_deriv 0 1 1).deriv]
  norm_num [output]

/-- [PROVED] One step of the radius induction, including the forcing term. -/
theorem propagate (e r L b next : ℕ → ℝ) (init : e 0 ≤ r 0)
    (nonneg : ∀ i, 0 ≤ L i) (step : ∀ i, e i ≤ r i → e (i+1) ≤ L i * e i + b i)
    (budget : ∀ i, L i * r i + b i ≤ next i)
    (link : ∀ i, next i ≤ r (i+1)) : ∀ n, e n ≤ r n := by
  intro n
  induction n with
  | zero => exact init
  | succ i ih =>
    exact (step i ih).trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih (nonneg i)) _).trans
      ((budget i).trans (link i)))

end NeuroGenesis.RealLaws

