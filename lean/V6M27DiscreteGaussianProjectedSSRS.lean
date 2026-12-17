import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# V6-M27 — Discrete-Gaussian Integer Veil & Projected Qwen-Width SSRS Utility

Wall 5, Stage-2 miner `V6-M27` (Claude 14/18). Standalone: imports only Mathlib.

Stage-1 scouts `V6-A05` / `V6-C05` proved the *scalar* ridge perturbation bound
(`ridge_perturb_upper/attained`, `sensitivity/tight_ridge`) and finite-law `(ε,δ)` calculus.
This module adds, without re-proving any Stage-1 lemma:

* **§1–§3 Discrete-Gaussian veil on ℤ.** `N_ℤ(μ, σ²)` with mass `∝ exp(-(z-μ)²/(2σ²))`.
  - `theta_int_shift`: the normaliser is invariant under integer shifts (exact).
  - `dg_moment`: closed form of the order-α Rényi moment for every real α.
  - `dg_moment_int` / `dg_renyi_int`: for every integer order the Rényi divergence is
    **exactly** `α·Δ²/(2σ²)` (equality, not a bound).
  - `theta_le_zero`: `Σ_z exp(-(z-c)²/s) ≤ Σ_z exp(-z²/s)` for every real `c`, via Mathlib's
    Poisson-summation / Jacobi transform `Complex.tsum_exp_neg_quadratic`.
  - `dg_zcdp`: the veil is `Δ²/(2σ²)`-zCDP for **all** real `α > 1`;
    `dg_zcdp_sharp`: no smaller `ρ` works (converse); `dg_zcdp_sigma`: calibrated form.
  - `int64_headroom` / `int64_headroom_sharp`: exact signed-64-bit overflow guard and its
    one-off countermodel.
* **§4 Operator ridge perturbation (inner-product generalisation of the Stage-1 scalar law).**
  `ridge_perturb_op`: if `a‖x‖ ≤ ‖Ax‖` and `‖Ex‖ ≤ e‖x‖` with `e < a`, any solutions of
  `A w = m`, `(A+E) w̃ = m + f` satisfy `‖w̃ - w‖ ≤ (‖f‖ + e‖w‖)/(a - e)`.
  `ridge_rank1_attained`: equality is attained by a rank-1 gram perturbation aligned with an
  eigenvector; `ridge_gap_necessary`: at `e = a` no finite bound exists (countermodel).
* **§5 Argmax-margin utility in consented projections `p ≪ d`.**
  `margin_retained` (2η < margin ⇒ argmax kept), `margin_sharp` (margin ≤ 2η ⇒ adversarial
  flip/tie), `projected_argmax_retained` and the end-to-end `ssrs_projected_utility`;
  `proj_noise_budget` / `proj_noise_budget_attained` / `projection_strict_gain`.
* **§6 Concrete non-degenerate witnesses**, **§7 `#print axioms`.**
-/

set_option autoImplicit false

namespace V6M27

open Real
open scoped InnerProductSpace

/-! ## §1 The discrete-Gaussian kernel, normaliser and law on ℤ -/

/-- Unnormalised discrete-Gaussian kernel with real centre `c` and scale `s = 2σ²`. -/
noncomputable def kern (s c : ℝ) (z : ℤ) : ℝ := Real.exp (-((z : ℝ) - c) ^ 2 / s)

/-- Jacobi-type normaliser `θ_s(c) = Σ_{z∈ℤ} exp(-(z-c)²/s)`. -/
noncomputable def theta (s c : ℝ) : ℝ := ∑' z : ℤ, kern s c z

/-- The discrete Gaussian `N_ℤ(μ, s/2)` as a mass function on ℤ. -/
noncomputable def dg (s : ℝ) (μ : ℤ) (z : ℤ) : ℝ := kern s μ z / theta s μ

theorem kern_pos (s c : ℝ) (z : ℤ) : 0 < kern s c z := Real.exp_pos _

/-- Gaussian tails over ℤ are summable (geometric domination, since `|z| ≤ z²` on ℤ). -/
theorem summable_gauss {t : ℝ} (ht : 0 < t) :
    Summable (fun z : ℤ => Real.exp (-t * (z : ℝ) ^ 2)) := by
  have hr : Real.exp (-t) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hg : Summable (fun n : ℕ => Real.exp (-t) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hr
  have key : ∀ n : ℕ, Real.exp (-t * (n : ℝ) ^ 2) ≤ Real.exp (-t) ^ n := by
    intro n
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    nlinarith
  apply Summable.of_nat_of_neg
  · refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hg
    simpa using key n
  · refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hg
    have : ((-(n : ℤ) : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by push_cast; ring
    rw [this]
    exact key n

theorem summable_kern_zero {s : ℝ} (hs : 0 < s) : Summable (kern s 0) := by
  have h := summable_gauss (t := 1 / s) (by positivity)
  refine h.congr (fun z => ?_)
  unfold kern
  congr 1
  ring

theorem theta_nonneg (s c : ℝ) : 0 ≤ theta s c :=
  tsum_nonneg (fun z => (kern_pos s c z).le)

theorem theta_zero_pos {s : ℝ} (hs : 0 < s) : 0 < theta s 0 :=
  (summable_kern_zero hs).tsum_pos (fun z => (kern_pos s 0 z).le) 0 (kern_pos s 0 0)

/-- **Exact integer-shift invariance** of the normaliser (no summability needed). -/
theorem theta_int_shift (s : ℝ) (k : ℤ) : theta s (k : ℝ) = theta s 0 := by
  unfold theta
  have h : (fun z : ℤ => kern s (k : ℝ) z) = fun z : ℤ => kern s 0 ((Equiv.subRight k) z) := by
    funext z
    simp only [kern, Equiv.subRight_apply]
    push_cast
    ring_nf
  rw [h]
  exact (Equiv.subRight k).tsum_eq (kern s 0)

/-- The discrete Gaussian is a probability law on ℤ (total mass one). -/
theorem dg_sum_one {s : ℝ} (hs : 0 < s) (μ : ℤ) : ∑' z : ℤ, dg s μ z = 1 := by
  unfold dg
  rw [tsum_div_const]
  have : ∑' z : ℤ, kern s (μ : ℝ) z = theta s (μ : ℝ) := rfl
  rw [this, theta_int_shift]
  exact div_self (theta_zero_pos hs).ne'

theorem dg_pos {s : ℝ} (hs : 0 < s) (μ z : ℤ) : 0 < dg s μ z := by
  unfold dg
  rw [theta_int_shift]
  exact div_pos (kern_pos _ _ _) (theta_zero_pos hs)

/-! ## §2 Rényi moments of the veil: exact closed form -/

/-- Order-α Rényi moment `Σ_z P(z)^α Q(z)^{1-α}`. -/
noncomputable def renyiMoment (α : ℝ) (P Q : ℤ → ℝ) : ℝ := ∑' z : ℤ, P z ^ α * Q z ^ (1 - α)

/-- Order-α Rényi divergence `log(moment)/(α-1)`. -/
noncomputable def renyiDiv (α : ℝ) (P Q : ℤ → ℝ) : ℝ := Real.log (renyiMoment α P Q) / (α - 1)

/-- Zero-concentrated DP between two laws: `D_α ≤ α ρ` for every real `α > 1`. -/
def zCDP (ρ : ℝ) (P Q : ℤ → ℝ) : Prop := ∀ α : ℝ, 1 < α → renyiDiv α P Q ≤ α * ρ

theorem rpow_div_pair {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) (α : ℝ) :
    (a / θ) ^ α * (b / θ) ^ (1 - α) =
      Real.exp (α * Real.log a + (1 - α) * Real.log b) / θ := by
  rw [Real.rpow_def_of_pos (div_pos ha hθ), Real.rpow_def_of_pos (div_pos hb hθ),
    ← Real.exp_add]
  have e : Real.log (a / θ) * α + Real.log (b / θ) * (1 - α) =
      (α * Real.log a + (1 - α) * Real.log b) - Real.log θ := by
    rw [Real.log_div ha.ne' hθ.ne', Real.log_div hb.ne' hθ.ne']
    ring
  rw [e, Real.exp_sub, Real.exp_log hθ]

/-- Completing the square for the Rényi integrand. -/
theorem renyi_exponent (s α μ ν x : ℝ) :
    α * (-(x - μ) ^ 2 / s) + (1 - α) * (-(x - ν) ^ 2 / s) =
      -(x - (α * μ + (1 - α) * ν)) ^ 2 / s + α * (α - 1) * (μ - ν) ^ 2 / s := by
  ring

/-- **Closed form of the Rényi moment** of two discrete Gaussians with integer centres,
valid for every real order `α`. -/
theorem dg_moment {s : ℝ} (hs : 0 < s) (α : ℝ) (μ ν : ℤ) :
    renyiMoment α (dg s μ) (dg s ν) =
      Real.exp (α * (α - 1) * ((μ : ℝ) - ν) ^ 2 / s) *
        theta s (α * μ + (1 - α) * ν) / theta s 0 := by
  have hΘ := theta_zero_pos hs
  unfold renyiMoment dg
  rw [theta_int_shift, theta_int_shift]
  have hpt : ∀ z : ℤ, (kern s μ z / theta s 0) ^ α * (kern s ν z / theta s 0) ^ (1 - α) =
      (Real.exp (α * (α - 1) * ((μ : ℝ) - ν) ^ 2 / s) / theta s 0) *
        kern s (α * μ + (1 - α) * ν) z := by
    intro z
    rw [rpow_div_pair (kern_pos _ _ _) (kern_pos _ _ _) hΘ]
    unfold kern
    rw [Real.log_exp, Real.log_exp, renyi_exponent, Real.exp_add]
    ring
  rw [tsum_congr hpt, tsum_mul_left]
  unfold theta
  ring

/-- **Integer orders: the Rényi moment is exactly `exp(α(α-1)Δ²/s)`.** -/
theorem dg_moment_int {s : ℝ} (hs : 0 < s) (n μ ν : ℤ) :
    renyiMoment (n : ℝ) (dg s μ) (dg s ν) = Real.exp ((n : ℝ) * (n - 1) * ((μ : ℝ) - ν) ^ 2 / s) := by
  rw [dg_moment hs]
  have hc : (n : ℝ) * μ + (1 - n) * ν = ((n * μ + (1 - n) * ν : ℤ) : ℝ) := by push_cast; ring
  rw [hc, theta_int_shift]
  field_simp [(theta_zero_pos hs).ne']

/-- **Integer orders `n ≥ 2`: the Rényi divergence equals `n·Δ²/s` exactly** (sharpness). -/
theorem dg_renyi_int {s : ℝ} (hs : 0 < s) (n μ ν : ℤ) (hn : 2 ≤ n) :
    renyiDiv (n : ℝ) (dg s μ) (dg s ν) = (n : ℝ) * ((μ : ℝ) - ν) ^ 2 / s := by
  unfold renyiDiv
  rw [dg_moment_int hs, Real.log_exp]
  have : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp

/-! ## §3 Real orders via Poisson summation, zCDP, converse, int64 headroom -/

/-- Norm of the Poisson-dual term. -/
theorem dual_term_re (a b : ℝ) (n : ℤ) :
    (-(π : ℂ) / (a : ℂ) * ((n : ℂ) + Complex.I * (b : ℂ)) ^ 2).re =
      -π / a * (n : ℝ) ^ 2 + π / a * b ^ 2 := by
  have h : (-(π : ℂ) / (a : ℂ) * ((n : ℂ) + Complex.I * (b : ℂ)) ^ 2) =
      ((-π / a * (n : ℝ) ^ 2 + π / a * b ^ 2 : ℝ) : ℂ) +
        ((-2 * π / a * (n : ℝ) * b : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (-(π : ℂ) / (a : ℂ) * (b : ℂ) ^ 2) * Complex.I_sq
  rw [h, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

/-- Shifted Gaussian sums never exceed the centred one (Poisson / Jacobi transform). -/
theorem shifted_sum_le {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∑' n : ℤ, Real.exp (-π * a * (n : ℝ) ^ 2 + 2 * π * b * n) ≤
      Real.exp (π * b ^ 2 / a) * ∑' n : ℤ, Real.exp (-π * a * (n : ℝ) ^ 2) := by
  set L := ∑' n : ℤ, Real.exp (-π * a * (n : ℝ) ^ 2 + 2 * π * b * n) with hL
  have hcast : (L : ℂ) = ∑' n : ℤ, Complex.exp (-π * (a : ℂ) * (n : ℂ) ^ 2 + 2 * π * (b : ℂ) * n) := by
    rw [hL, Complex.ofReal_tsum]
    congr 1
    funext n
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  have hare : 0 < (a : ℂ).re := by rwa [Complex.ofReal_re]
  have hP := Complex.tsum_exp_neg_quadratic hare (b : ℂ)
  have hsq : ((a : ℂ) ^ (1 / 2 : ℂ)) = ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow ha.le]
    push_cast
    ring_nf
  have hpos : 0 < a ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ha _
  have hnorm : ∀ n : ℤ, ‖Complex.exp (-π / (a : ℂ) * ((n : ℂ) + Complex.I * (b : ℂ)) ^ 2)‖ =
      Real.exp (π * b ^ 2 / a) * Real.exp (-(π / a) * (n : ℝ) ^ 2) := by
    intro n
    rw [Complex.norm_exp, dual_term_re, ← Real.exp_add]
    congr 1
    ring
  have hsum : Summable (fun n : ℤ =>
      ‖Complex.exp (-π / (a : ℂ) * ((n : ℂ) + Complex.I * (b : ℂ)) ^ 2)‖) := by
    simp_rw [hnorm]
    exact (summable_gauss (t := π / a) (by positivity)).mul_left _
  have hJ := Real.tsum_exp_neg_mul_int_sq ha
  calc L ≤ |L| := le_abs_self L
    _ = ‖(L : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖1 / (a : ℂ) ^ (1 / 2 : ℂ) *
          ∑' n : ℤ, Complex.exp (-π / (a : ℂ) * ((n : ℂ) + Complex.I * (b : ℂ)) ^ 2)‖ := by
        rw [hcast, hP]
    _ ≤ (1 / a ^ (1 / 2 : ℝ)) *
          ∑' n : ℤ, ‖Complex.exp (-π / (a : ℂ) * ((n : ℂ) + Complex.I * (b : ℂ)) ^ 2)‖ := by
        rw [norm_mul, hsq]
        have h1 : ‖(1 : ℂ) / ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ = 1 / a ^ (1 / 2 : ℝ) := by
          rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
        rw [h1]
        exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum) (by positivity)
    _ = Real.exp (π * b ^ 2 / a) * ∑' n : ℤ, Real.exp (-π * a * (n : ℝ) ^ 2) := by
        rw [tsum_congr hnorm, tsum_mul_left, hJ]
        have : ∀ n : ℤ, Real.exp (-(π / a) * (n : ℝ) ^ 2) = Real.exp (-π / a * (n : ℝ) ^ 2) := by
          intro n; congr 1; ring
        rw [tsum_congr this]
        ring

/-- **Theta maximality**: `θ_s(c) ≤ θ_s(0)` for every real centre `c`. -/
theorem theta_le_zero {s : ℝ} (hs : 0 < s) (c : ℝ) : theta s c ≤ theta s 0 := by
  set a : ℝ := 1 / (π * s) with ha_def
  have ha : 0 < a := by positivity
  have hk : ∀ z : ℤ, kern s c z =
      Real.exp (-c ^ 2 / s) * Real.exp (-π * a * (z : ℝ) ^ 2 + 2 * π * (a * c) * z) := by
    intro z
    unfold kern
    rw [← Real.exp_add]
    congr 1
    rw [ha_def]
    field_simp
    ring
  have hk0 : ∀ z : ℤ, kern s 0 z = Real.exp (-π * a * (z : ℝ) ^ 2) := by
    intro z
    unfold kern
    congr 1
    rw [ha_def]
    field_simp
    ring
  have hc : theta s c = Real.exp (-c ^ 2 / s) *
      ∑' z : ℤ, Real.exp (-π * a * (z : ℝ) ^ 2 + 2 * π * (a * c) * z) := by
    unfold theta
    rw [tsum_congr hk, tsum_mul_left]
  have h0 : theta s 0 = ∑' z : ℤ, Real.exp (-π * a * (z : ℝ) ^ 2) := by
    unfold theta
    rw [tsum_congr hk0]
  have hb : π * (a * c) ^ 2 / a = c ^ 2 / s := by
    rw [ha_def]
    field_simp
  have key := shifted_sum_le ha (a * c)
  rw [hb] at key
  rw [hc, h0]
  calc Real.exp (-c ^ 2 / s) * ∑' z : ℤ, Real.exp (-π * a * (z : ℝ) ^ 2 + 2 * π * (a * c) * z)
      ≤ Real.exp (-c ^ 2 / s) * (Real.exp (c ^ 2 / s) *
          ∑' z : ℤ, Real.exp (-π * a * (z : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = ∑' z : ℤ, Real.exp (-π * a * (z : ℝ) ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add]
        have : -c ^ 2 / s + c ^ 2 / s = 0 := by ring
        rw [this, Real.exp_zero, one_mul]

/-- **Discrete-Gaussian zCDP for every real order**: shift `Δ = μ - ν` ⇒ `ρ = Δ²/s`. -/
theorem dg_zcdp {s : ℝ} (hs : 0 < s) (μ ν : ℤ) :
    zCDP (((μ : ℝ) - ν) ^ 2 / s) (dg s μ) (dg s ν) := by
  intro α hα
  have hα1 : 0 < α - 1 := by linarith
  have hΘ := theta_zero_pos hs
  set X := α * (α - 1) * ((μ : ℝ) - ν) ^ 2 / s with hX
  have hM : renyiMoment α (dg s μ) (dg s ν) = Real.exp X *
      theta s (α * μ + (1 - α) * ν) / theta s 0 := dg_moment hs α μ ν
  have hMle : renyiMoment α (dg s μ) (dg s ν) ≤ Real.exp X := by
    rw [hM, mul_div_assoc]
    have hr : theta s (α * μ + (1 - α) * ν) / theta s 0 ≤ 1 :=
      (div_le_one hΘ).mpr (theta_le_zero hs _)
    calc Real.exp X * (theta s (α * μ + (1 - α) * ν) / theta s 0) ≤ Real.exp X * 1 :=
          mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
      _ = Real.exp X := mul_one _
  have hM0 : 0 ≤ renyiMoment α (dg s μ) (dg s ν) := by
    rw [hM]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (theta_nonneg _ _)) hΘ.le
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hlog : Real.log (renyiMoment α (dg s μ) (dg s ν)) ≤ X := by
    rcases hM0.eq_or_lt with h | h
    · rw [← h, Real.log_zero]; exact hX0
    · calc Real.log (renyiMoment α (dg s μ) (dg s ν)) ≤ Real.log (Real.exp X) :=
            Real.log_le_log h hMle
        _ = X := Real.log_exp X
  unfold renyiDiv
  rw [div_le_iff₀ hα1]
  calc Real.log (renyiMoment α (dg s μ) (dg s ν)) ≤ X := hlog
    _ = α * (((μ : ℝ) - ν) ^ 2 / s) * (α - 1) := by rw [hX]; ring

/-- **Converse (sharpness)**: no ρ below `Δ²/s` certifies zCDP for the veil. -/
theorem dg_zcdp_sharp {s : ℝ} (hs : 0 < s) (μ ν : ℤ) {ρ : ℝ}
    (h : zCDP ρ (dg s μ) (dg s ν)) : ((μ : ℝ) - ν) ^ 2 / s ≤ ρ := by
  have h2 := h ((2 : ℤ) : ℝ) (by norm_num)
  rw [dg_renyi_int hs 2 μ ν le_rfl] at h2
  push_cast at h2
  have e : 2 * ((μ : ℝ) - ν) ^ 2 / s = 2 * (((μ : ℝ) - ν) ^ 2 / s) := by ring
  linarith

theorem zCDP_mono {ρ ρ' : ℝ} {P Q : ℤ → ℝ} (h : zCDP ρ P Q) (hρ : ρ ≤ ρ') : zCDP ρ' P Q := by
  intro α hα
  have := h α hα
  nlinarith

/-- **Calibrated veil**: integer sensitivity `|μ - ν| ≤ Δ`, `s = 2σ²` ⇒ `Δ²/(2σ²)`-zCDP. -/
theorem dg_zcdp_sigma {σ Δ : ℝ} (hσ : 0 < σ) (μ ν : ℤ) (hΔ : |(μ : ℝ) - ν| ≤ Δ) :
    zCDP (Δ ^ 2 / (2 * σ ^ 2)) (dg (2 * σ ^ 2) μ) (dg (2 * σ ^ 2) ν) := by
  have hs : 0 < 2 * σ ^ 2 := by positivity
  refine zCDP_mono (dg_zcdp hs μ ν) ?_
  apply div_le_div_of_nonneg_right _ hs.le
  have h0 : 0 ≤ Δ := le_trans (abs_nonneg _) hΔ
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2

/-- Coordinatewise composition: product of per-coordinate moments obeys the summed budget. -/
theorem vector_moment_compose {ι : Type*} (S : Finset ι) (M Δ : ι → ℝ) {α s : ℝ}
    (hM0 : ∀ i ∈ S, 0 ≤ M i)
    (hM : ∀ i ∈ S, M i ≤ Real.exp (α * (α - 1) * (Δ i) ^ 2 / s)) :
    ∏ i ∈ S, M i ≤ Real.exp (α * (α - 1) * (∑ i ∈ S, (Δ i) ^ 2) / s) := by
  have h : Real.exp (α * (α - 1) * (∑ i ∈ S, (Δ i) ^ 2) / s) =
      ∏ i ∈ S, Real.exp (α * (α - 1) * (Δ i) ^ 2 / s) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
  rw [h]
  exact Finset.prod_le_prod₀ hM0 hM

/-- Largest signed 64-bit integer. -/
def i64max : ℤ := 2 ^ 63 - 1

/-- **int64 headroom**: bounded statistic plus bounded (tail-truncated) noise cannot overflow. -/
theorem int64_headroom {x z S T : ℤ} (hx : |x| ≤ S) (hz : |z| ≤ T) (hST : S + T ≤ i64max) :
    |x + z| ≤ i64max :=
  le_trans (abs_add_le x z) (by linarith)

/-- **Sharpness of the headroom**: one unit past the budget overflows. -/
theorem int64_headroom_sharp :
    |i64max| ≤ i64max ∧ |(1 : ℤ)| ≤ 1 ∧ ¬ (|i64max + 1| ≤ i64max) := by
  unfold i64max
  norm_num

/-! ## §4 Operator ridge perturbation (inner-product generalisation) -/

section Ridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coercivity `a‖x‖² ≤ ⟪Ax,x⟫` gives the lower bound `a‖x‖ ≤ ‖Ax‖`. -/
theorem lower_of_coercive (A : H →ₗ[ℝ] H) {a : ℝ}
    (hA : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (x : H) : a * ‖x‖ ≤ ‖A x‖ := by
  rcases (norm_nonneg x).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact norm_nonneg _
  · have h1 : ⟪A x, x⟫_ℝ ≤ ‖A x‖ * ‖x‖ := real_inner_le_norm _ _
    have h2 := hA x
    have : a * ‖x‖ * ‖x‖ ≤ ‖A x‖ * ‖x‖ := by nlinarith
    exact le_of_mul_le_mul_right this h

/-- The ridge operator `G + λ·I` with PSD gram `G` is `λ`-coercive. -/
theorem ridge_coercive (G : H →ₗ[ℝ] H) (hG : ∀ x, 0 ≤ ⟪G x, x⟫_ℝ) (lam : ℝ) (x : H) :
    lam * ‖x‖ ^ 2 ≤ ⟪(G + lam • LinearMap.id : H →ₗ[ℝ] H) x, x⟫_ℝ := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith [hG x]

/-- **Operator ridge perturbation bound** (any dimension; generalises the Stage-1 scalar law). -/
theorem ridge_perturb_op (A E : H →ₗ[ℝ] H) {a e : ℝ}
    (hlow : ∀ x, a * ‖x‖ ≤ ‖A x‖) (hE : ∀ x, ‖E x‖ ≤ e * ‖x‖) (hea : e < a)
    {w wt m f : H} (hw : A w = m) (hwt : (A + E) wt = m + f) :
    ‖wt - w‖ ≤ (‖f‖ + e * ‖w‖) / (a - e) := by
  have hgap : 0 < a - e := by linarith
  set d := wt - w
  have key : A d + E d = f - E w := by
    have : (A + E) d = f - E w := by
      simp only [d, map_sub, hwt, LinearMap.add_apply, hw]
      abel
    simpa [LinearMap.add_apply] using this
  have hAd : ‖A d‖ ≤ ‖A d + E d‖ + ‖E d‖ := by
    have := norm_sub_le (A d + E d) (E d)
    simpa using this
  have hrhs : ‖f - E w‖ ≤ ‖f‖ + e * ‖w‖ := by
    have := norm_sub_le f (E w)
    linarith [hE w]
  rw [le_div_iff₀ hgap]
  have h1 := hlow d
  have h2 := hE d
  rw [key] at hAd
  nlinarith

/-- Rank-1 operator `x ↦ (c·⟪u,x⟫)·u`. -/
def rank1 (u : H) (c : ℝ) : H →ₗ[ℝ] H where
  toFun x := (c * ⟪u, x⟫_ℝ) • u
  map_add' x y := by simp only [inner_add_right, mul_add, add_smul]
  map_smul' r x := by
    simp only [real_inner_smul_right, RingHom.id_apply, smul_smul]
    congr 1
    ring

theorem rank1_apply (u : H) (c : ℝ) (x : H) : rank1 u c x = (c * ⟪u, x⟫_ℝ) • u := rfl

theorem rank1_norm_le {u : H} (hu : ‖u‖ = 1) (c : ℝ) (x : H) : ‖rank1 u c x‖ ≤ |c| * ‖x‖ := by
  rw [rank1_apply, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul]
  have := abs_real_inner_le_norm u x
  rw [hu, one_mul] at this
  exact mul_le_mul_of_nonneg_left this (abs_nonneg c)

/-- **Rank-1 alignment attains the operator bound with equality.** -/
theorem ridge_rank1_attained (A : H →ₗ[ℝ] H) {a e F w0 : ℝ} {u : H} (hu : ‖u‖ = 1)
    (hAu : A u = a • u) (he0 : 0 ≤ e) (hea : e < a) (hF : 0 ≤ F) (hw0 : 0 ≤ w0) :
    (∀ x, ‖rank1 u (-e) x‖ ≤ e * ‖x‖) ∧
    (A + rank1 u (-e)) ((w0 + (F + e * w0) / (a - e)) • u) = A (w0 • u) + F • u ∧
    ‖(w0 + (F + e * w0) / (a - e)) • u - w0 • u‖ = (‖F • u‖ + e * ‖w0 • u‖) / (a - e) := by
  have hgap : 0 < a - e := by linarith
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have := rank1_norm_le hu (-e) x
    rwa [abs_neg, abs_of_nonneg he0] at this
  · set t := (F + e * w0) / (a - e) with ht
    have htt : t * (a - e) = F + e * w0 := by rw [ht]; field_simp
    rw [LinearMap.add_apply, rank1_apply, map_smul, map_smul, hAu, real_inner_smul_right, huu,
      smul_smul, smul_smul, mul_one, ← add_smul, ← add_smul]
    congr 1
    linear_combination htt
  · rw [← sub_smul, norm_smul, norm_smul, norm_smul, hu, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hF, abs_of_nonneg hw0]
    have hpos : 0 ≤ (F + e * w0) / (a - e) := div_nonneg (by positivity) hgap.le
    rw [add_sub_cancel_left, abs_of_nonneg hpos]
    ring

end Ridge

/-- **Necessity of the spectral gap `e < a`** (countermodel on ℝ): with `e = a` the perturbed
system `(A+E)w̃ = m + f` admits solutions arbitrarily far from `w`. -/
theorem ridge_gap_necessary {a : ℝ} (ha : 0 < a) :
    (∀ x : ℝ, a * ‖x‖ ≤ ‖(a • LinearMap.id : ℝ →ₗ[ℝ] ℝ) x‖) ∧
    (∀ x : ℝ, ‖((-a) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) x‖ ≤ a * ‖x‖) ∧
    ∀ R : ℝ, ∃ wt : ℝ,
      ((a • LinearMap.id : ℝ →ₗ[ℝ] ℝ) + ((-a) • LinearMap.id : ℝ →ₗ[ℝ] ℝ)) wt = 0 + 0 ∧
      R < ‖wt - 0‖ := by
  refine ⟨fun x => ?_, fun x => ?_, fun R => ⟨|R| + 1, ?_, ?_⟩⟩
  · simp [abs_of_pos ha]
  · simp [abs_of_pos ha]
  · simp
  · rw [sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self R]

/-! ## §5 Argmax-margin utility retention in consented projections -/

/-- **Margin retention**: margin `m > 2η` survives any `ℓ∞`-perturbation of size `η`. -/
theorem margin_retained {C : ℕ} (sc δ : Fin C → ℝ) (k : Fin C) {m η : ℝ}
    (htop : ∀ j, j ≠ k → sc j + m ≤ sc k) (hδ : ∀ j, |δ j| ≤ η) (hm : 2 * η < m) :
    ∀ j, j ≠ k → sc j + δ j < sc k + δ k := by
  intro j hj
  have h1 := htop j hj
  have h2 := abs_le.mp (hδ j)
  have h3 := abs_le.mp (hδ k)
  linarith [h2.2, h3.1]

/-- **Sharp converse**: if the realised margin is `≤ 2η`, an `η`-bounded perturbation
destroys strict argmax (tie or flip). -/
theorem margin_sharp {C : ℕ} (sc : Fin C → ℝ) (k j : Fin C) (hjk : j ≠ k) {η : ℝ}
    (hη : 0 ≤ η) (hm : sc k - sc j ≤ 2 * η) :
    ∃ δ : Fin C → ℝ, (∀ i, |δ i| ≤ η) ∧ sc k + δ k ≤ sc j + δ j := by
  refine ⟨fun i => if i = k then -η else η, fun i => ?_, ?_⟩
  · show |(if i = k then -η else η)| ≤ η
    split_ifs <;> simp [abs_of_nonneg hη]
  · simp only [hjk, eq_self, ↓reduceIte]
    linarith

section Projected

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Logit perturbation is controlled by `‖x‖ · ‖Δw‖` (Cauchy–Schwarz in the projected space). -/
theorem logit_perturb_le (x w wt : H) : |⟪x, wt⟫_ℝ - ⟪x, w⟫_ℝ| ≤ ‖x‖ * ‖wt - w‖ := by
  rw [← inner_sub_right]
  exact abs_real_inner_le_norm x _

/-- **Projected argmax retention**: with column errors `‖W̃ⱼ - Wⱼ‖ ≤ B` in the `p`-dim
consented space and `2‖x‖B < margin`, the noisy head predicts the same class. -/
theorem projected_argmax_retained {C : ℕ} (x : H) (W Wt : Fin C → H) (b : Fin C → ℝ)
    (k : Fin C) {m B : ℝ} (hB : ∀ j, ‖Wt j - W j‖ ≤ B)
    (htop : ∀ j, j ≠ k → (⟪x, W j⟫_ℝ + b j) + m ≤ ⟪x, W k⟫_ℝ + b k)
    (hm : 2 * (‖x‖ * B) < m) :
    ∀ j, j ≠ k → ⟪x, Wt j⟫_ℝ + b j < ⟪x, Wt k⟫_ℝ + b k := by
  have hδ : ∀ j, |⟪x, Wt j⟫_ℝ - ⟪x, W j⟫_ℝ| ≤ ‖x‖ * B := fun j =>
    le_trans (logit_perturb_le x (W j) (Wt j))
      (mul_le_mul_of_nonneg_left (hB j) (norm_nonneg x))
  have := margin_retained (fun j => ⟪x, W j⟫_ℝ + b j)
    (fun j => ⟪x, Wt j⟫_ℝ - ⟪x, W j⟫_ℝ) k htop hδ hm
  intro j hj
  have h := this j hj
  linarith

/-- **End-to-end SSRS utility**: noisy gram `A+E` and noisy moments `mⱼ+fⱼ` in the projected
space keep the clean argmax whenever `2‖x‖(φ + eω)/(a-e) < margin`. -/
theorem ssrs_projected_utility {C : ℕ} (A E : H →ₗ[ℝ] H) {a e φ ω m : ℝ}
    (hlow : ∀ y, a * ‖y‖ ≤ ‖A y‖) (hE : ∀ y, ‖E y‖ ≤ e * ‖y‖) (hea : e < a) (he0 : 0 ≤ e)
    (W Wt M F : Fin C → H) (hW : ∀ j, A (W j) = M j) (hWt : ∀ j, (A + E) (Wt j) = M j + F j)
    (hF : ∀ j, ‖F j‖ ≤ φ) (hWn : ∀ j, ‖W j‖ ≤ ω)
    (x : H) (b : Fin C → ℝ) (k : Fin C)
    (htop : ∀ j, j ≠ k → (⟪x, W j⟫_ℝ + b j) + m ≤ ⟪x, W k⟫_ℝ + b k)
    (hm : 2 * (‖x‖ * ((φ + e * ω) / (a - e))) < m) :
    ∀ j, j ≠ k → ⟪x, Wt j⟫_ℝ + b j < ⟪x, Wt k⟫_ℝ + b k := by
  have hgap : 0 < a - e := by linarith
  refine projected_argmax_retained x W Wt b k (fun j => ?_) htop hm
  calc ‖Wt j - W j‖ ≤ (‖F j‖ + e * ‖W j‖) / (a - e) :=
        ridge_perturb_op A E hlow hE hea (hW j) (hWt j)
    _ ≤ (φ + e * ω) / (a - e) := by
        apply div_le_div_of_nonneg_right _ hgap.le
        nlinarith [hF j, hWn j]

end Projected

/-- **Projection noise budget**: `p` coordinates of entrywise noise `≤ τ` cost `≤ p τ²`. -/
theorem proj_noise_budget {p : ℕ} (N : Fin p → ℝ) {τ : ℝ} (hN : ∀ i, |N i| ≤ τ) :
    ∑ i, (N i) ^ 2 ≤ p * τ ^ 2 := by
  have h : ∀ i ∈ Finset.univ, (N i) ^ 2 ≤ τ ^ 2 := fun i _ => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hN i) 2
  calc ∑ i, (N i) ^ 2 ≤ ∑ _i : Fin p, τ ^ 2 := Finset.sum_le_sum h
    _ = p * τ ^ 2 := by simp

/-- **Budget attained** by the aligned constant noise vector (sharp). -/
theorem proj_noise_budget_attained (p : ℕ) (τ : ℝ) :
    ∑ _i : Fin p, τ ^ 2 = p * τ ^ 2 := by simp

/-- **Projection gain**: for `p < d` the worst-case squared noise strictly drops. -/
theorem projection_strict_gain {p d : ℕ} (hpd : p < d) {τ : ℝ} (hτ : τ ≠ 0) :
    (p : ℝ) * τ ^ 2 < d * τ ^ 2 := by
  have h1 : (p : ℝ) < d := by exact_mod_cast hpd
  have h2 : 0 < τ ^ 2 := by positivity
  nlinarith

/-! ## §6 Concrete non-degenerate realizability witnesses -/

/-- σ = 1 (s = 2), unit integer shift, order 2: Rényi divergence exactly 1 = 2·(1/2). -/
theorem witness_dg_order2 :
    renyiDiv ((2 : ℤ) : ℝ) (dg 2 1) (dg 2 0) = 1 ∧ renyiMoment ((2 : ℤ) : ℝ) (dg 2 1) (dg 2 0) = Real.exp 1 := by
  refine ⟨?_, ?_⟩
  · rw [dg_renyi_int (by norm_num) 2 1 0 le_rfl]; norm_num
  · rw [dg_moment_int (by norm_num)]; norm_num

/-- σ = 3 (s = 18), shift 5 (e.g. a clipped integer moment), order 7: exactly `7·25/18`. -/
theorem witness_dg_order7 :
    renyiDiv ((7 : ℤ) : ℝ) (dg 18 5) (dg 18 0) = 175 / 18 := by
  rw [dg_renyi_int (by norm_num) 7 5 0 (by norm_num)]; norm_num

/-- Integer shift invariance of the normaliser at a non-trivial scale. -/
theorem witness_theta_shift : theta 2 ((-3 : ℤ) : ℝ) = theta 2 0 := theta_int_shift 2 (-3)

/-- Half-integer centre: theta maximality is a genuine (non-shift) inequality instance. -/
theorem witness_theta_half : theta 2 (1 / 2) ≤ theta 2 0 := theta_le_zero (by norm_num) _

/-- Calibrated veil for σ = 4 and clip Δ = 2: ρ = 4/32 = 1/8. -/
theorem witness_zcdp_sigma4 :
    zCDP ((2 : ℝ) ^ 2 / (2 * 4 ^ 2)) (dg (2 * 4 ^ 2) 2) (dg (2 * 4 ^ 2) 0) :=
  dg_zcdp_sigma (by norm_num) 2 0 (by norm_num)

/-- Rank-1 attainment in the 2-dimensional Euclidean plane: `a = 4`, `e = 1`, `F = 2`, `w0 = 1`,
so `‖w̃ - w‖ = (2 + 1·1)/(4 - 1) = 1` with equality. -/
theorem witness_ridge_plane :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • LinearMap.id
    (A + rank1 u (-1)) (((1 : ℝ) + ((2 : ℝ) + 1 * 1) / (4 - 1)) • u) = A ((1 : ℝ) • u) + (2 : ℝ) • u ∧
    ‖((1 : ℝ) + ((2 : ℝ) + 1 * 1) / (4 - 1)) • u - (1 : ℝ) • u‖ =
      (‖(2 : ℝ) • u‖ + 1 * ‖(1 : ℝ) • u‖) / (4 - 1) := by
  intro u A
  have hu : ‖u‖ = 1 := by simp [u]
  have hAu : A u = (4 : ℝ) • u := by simp [A]
  obtain ⟨-, h2, h3⟩ := ridge_rank1_attained A hu hAu (e := 1) (F := 2) (w0 := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h2, h3⟩

/-- Margin witness over three classes: scores (5,2,1), margin 3. η = 1 keeps class 0;
η = 3/2 lets an adversary force a tie. -/
theorem witness_margin :
    (∀ δ : Fin 3 → ℝ, (∀ j, |δ j| ≤ 1) →
      ∀ j, j ≠ 0 → (![5, 2, 1] : Fin 3 → ℝ) j + δ j < (![5, 2, 1] : Fin 3 → ℝ) 0 + δ 0) ∧
    (∃ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ 3 / 2) ∧
      (![5, 2, 1] : Fin 3 → ℝ) 0 + δ 0 ≤ (![5, 2, 1] : Fin 3 → ℝ) 1 + δ 1) := by
  refine ⟨fun δ hδ => margin_retained _ δ 0 (m := 3) ?_ hδ (by norm_num), ?_⟩
  · intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simp
      norm_num
    · simp
      norm_num
  · exact margin_sharp _ 0 1 (by decide) (by norm_num) (by simp; norm_num)

/-- Qwen-width gain: projecting `d = 3584` to `p = 64` shrinks the worst-case squared noise
budget by the exact factor `56`. -/
theorem witness_qwen_projection :
    ((64 : ℕ) : ℝ) * 1 ^ 2 < ((3584 : ℕ) : ℝ) * 1 ^ 2 ∧ ((3584 : ℝ) / 64 = 56) :=
  ⟨projection_strict_gain (by norm_num) one_ne_zero, by norm_num⟩

/-- int64 witness: a statistic at `2^62` plus noise `≤ 2^20` has headroom. -/
theorem witness_int64 : |(2 ^ 62 : ℤ) + 2 ^ 20| ≤ i64max :=
  int64_headroom (S := 2 ^ 62) (T := 2 ^ 20) (by norm_num) (by norm_num) (by unfold i64max; norm_num)

end V6M27

/-! ## §7 Axiom audit -/

#print axioms V6M27.theta_int_shift
#print axioms V6M27.dg_sum_one
#print axioms V6M27.dg_moment
#print axioms V6M27.dg_moment_int
#print axioms V6M27.dg_renyi_int
#print axioms V6M27.theta_le_zero
#print axioms V6M27.dg_zcdp
#print axioms V6M27.dg_zcdp_sharp
#print axioms V6M27.dg_zcdp_sigma
#print axioms V6M27.vector_moment_compose
#print axioms V6M27.int64_headroom
#print axioms V6M27.int64_headroom_sharp
#print axioms V6M27.ridge_perturb_op
#print axioms V6M27.ridge_rank1_attained
#print axioms V6M27.ridge_gap_necessary
#print axioms V6M27.margin_retained
#print axioms V6M27.margin_sharp
#print axioms V6M27.projected_argmax_retained
#print axioms V6M27.ssrs_projected_utility
#print axioms V6M27.proj_noise_budget
#print axioms V6M27.projection_strict_gain
#print axioms V6M27.witness_dg_order2
#print axioms V6M27.witness_dg_order7
#print axioms V6M27.witness_theta_half
#print axioms V6M27.witness_zcdp_sigma4
#print axioms V6M27.witness_ridge_plane
#print axioms V6M27.witness_margin
#print axioms V6M27.witness_qwen_projection
#print axioms V6M27.witness_int64
