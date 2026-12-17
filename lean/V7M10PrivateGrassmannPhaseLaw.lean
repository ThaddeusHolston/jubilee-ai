import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-!
# Private Grassmannian release and the count threshold (W2)
The scalar Gaussian argument is adapted from Jubilee V6-M27 (Apache-2.0).
The independent product below lives on one copy of each unordered pair.
We protect a projected contribution versus zero with a fixed public schedule.
The spectral certificate is conditional on a specified perturbation radius.
-/
set_option autoImplicit false
noncomputable section
namespace V7M10
namespace Scalar
open Real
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

/-- Convergence for all real tilts prevents a divergent series from being
interpreted as a zero moment. -/
theorem summable_shift {s : ℝ} (hs : 0 < s) (c : ℝ) : Summable (kern s c) := by
  refine Summable.of_nonneg_of_le (fun z => (kern_pos _ _ z).le) (fun z => ?_)
    ((summable_kern_zero (s := 2*s) (by positivity)).mul_left (Real.exp (c^2/s)))
  unfold kern
  rw [← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith [sq_nonneg ((z : ℝ) - 2*c)]

theorem mixed_summable {s : ℝ} (hs : 0 < s) (a : ℝ) (u v : ℤ) :
    Summable (fun z => dg s u z ^ a * dg s v z ^ (1-a)) := by
  refine ((summable_shift hs (a*u+(1-a)*v)).mul_left
    (Real.exp (a*(a-1)*((u : ℝ)-v)^2/s) / theta s 0)).congr fun z => ?_
  unfold dg
  rw [theta_int_shift, theta_int_shift, rpow_div_pair (kern_pos _ _ _)
    (kern_pos _ _ _) (theta_zero_pos hs)]
  unfold kern
  rw [Real.log_exp, Real.log_exp, renyi_exponent, Real.exp_add]
  ring

theorem moment_upper {s : ℝ} (hs : 0 < s) (a : ℝ) (u v : ℤ) :
    renyiMoment a (dg s u) (dg s v) ≤ Real.exp (a*(a-1)*((u : ℝ)-v)^2/s) := by
  rw [dg_moment hs, div_le_iff₀ (theta_zero_pos hs)]
  exact mul_le_mul_of_nonneg_left (theta_le_zero hs _) (Real.exp_pos _).le

end Scalar
open Scalar Finset Matrix

/-! ## Joint law on a finite family of integer coordinates -/

set_option maxHeartbeats 800000 in
/-- Tonelli product with explicit convergence, including empty index sets. -/
theorem lattice_product (ι : Type) [Fintype ι] (f : ι → ℤ → ℝ) (b : ι → ℝ)
    (hn : ∀ i z, 0 ≤ f i z) (hf : ∀ i, HasSum (f i) (b i)) :
    HasSum (fun z : ι → ℤ => ∏ i, f i (z i)) (∏ i, b i) := by
  revert f b
  refine Fintype.induction_empty_option (P := fun γ => ∀ (f : γ → ℤ → ℝ) (b : γ → ℝ),
    (∀ i z, 0 ≤ f i z) → (∀ i, HasSum (f i) (b i)) →
    HasSum (fun z : γ → ℤ => ∏ i, f i (z i)) (∏ i, b i)) ?_ ?_ ?_ ι
  · intro α β _ e ih f b hn hf
    let := Fintype.ofEquiv β e.symm
    have h := ih (fun i => f (e i)) (fun i => b (e i)) (fun _ => hn _) (fun _ => hf _)
    rw [e.prod_comp b] at h
    apply (e.arrowCongr (Equiv.refl ℤ)).hasSum_iff.mp
    refine Eq.mp (congrArg (fun g : (α → ℤ) → ℝ => HasSum g (∏ i, b i)) ?_) h
    funext z
    simp only [Function.comp_apply]
    rw [← e.prod_comp (fun i => f i ((e.arrowCongr (Equiv.refl ℤ) z) i))]
    simp
  · intro f b _ _
    simp
  · intro α _ ih f b hn hf
    have ht := ih (fun i => f (some i)) (fun i => b (some i))
      (fun _ => hn _) (fun _ => hf _)
    have hm := (hf none).mul ht ((hf none).summable.mul_of_nonneg ht.summable
      (hn none) (fun _ => Finset.prod_nonneg fun _ _ => hn _ _))
    rw [Fintype.prod_option]
    have ht' := (Equiv.piOptionEquivProd (α := α) (β := fun _ => ℤ)).hasSum_iff.mpr hm
    simpa only [Fintype.prod_option, Equiv.piOptionEquivProd_apply] using! ht'

variable {ι : Type} [Fintype ι]

def joint (s : ℝ) (x z : ι → ℤ) : ℝ := ∏ i, dg s (x i) (z i)
def distSq (x y : ι → ℤ) : ℝ := ∑ i, ((x i : ℝ) - y i)^2

/-- Moment definition of zCDP for everywhere positive mass functions.
The convergence and normalization obligations are explicit. -/
def ZCDP {Ω : Type} (ρ : ℝ) (P Q : Ω → ℝ) : Prop :=
  HasSum P 1 ∧ HasSum Q 1 ∧ (∀ z, 0 < P z ∧ 0 < Q z) ∧
    ∀ a : ℝ, 1 < a → ∃ m : ℝ, HasSum (fun z => P z ^ a * Q z ^ (1-a)) m ∧
      m ≤ Real.exp (a*(a-1)*ρ)

theorem joint_pos {s : ℝ} (hs : 0 < s) (x z : ι → ℤ) : 0 < joint s x z :=
  Finset.prod_pos fun _ _ => dg_pos hs _ _

theorem joint_mass {s : ℝ} (hs : 0 < s) (x : ι → ℤ) : HasSum (joint s x) 1 := by
  have h (i : ι) : HasSum (dg s (x i)) 1 := by
    have hsum : Summable (dg s (x i)) := (summable_shift hs _).div_const _
    exact hsum.hasSum_iff.mpr (dg_sum_one hs _)
  simpa only [prod_const_one] using!
    lattice_product ι (fun i => dg s (x i)) (fun _ => 1)
      (fun i z => (dg_pos hs _ _).le) h

theorem joint_moment {s : ℝ} (hs : 0 < s) (a : ℝ) (x y : ι → ℤ) :
    HasSum (fun z => joint s x z ^ a * joint s y z ^ (1-a))
      (∏ i, renyiMoment a (dg s (x i)) (dg s (y i))) := by
  have h := lattice_product ι (fun i z => dg s (x i) z ^ a * dg s (y i) z ^ (1-a))
    (fun i => renyiMoment a (dg s (x i)) (dg s (y i)))
    (fun i z => mul_nonneg (Real.rpow_nonneg (dg_pos hs _ _).le _)
      (Real.rpow_nonneg (dg_pos hs _ _).le _)) (fun i => (mixed_summable hs _ _ _).hasSum)
  have he (z : ι → ℤ) (w : ι → ℤ) (b : ℝ) :
      (∏ i, dg s (w i) (z i) ^ b) = joint s w z ^ b :=
    Real.finsetProd_rpow _ _ (fun i _ => (dg_pos hs _ _).le) _
  simpa only [Finset.prod_mul_distrib, he] using h

theorem exp_product (a s : ℝ) (x y : ι → ℤ) :
    (∏ i, Real.exp (a*(a-1)*((x i : ℝ)-y i)^2/s)) =
      Real.exp (a*(a-1)*(distSq x y/s)) := by
  rw [← Real.exp_sum, distSq, ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]

/-- The all-order bound and the order-two lower bound coincide. -/
theorem joint_zcdp_iff {s ρ : ℝ} (hs : 0 < s) (x y : ι → ℤ) :
    ZCDP ρ (joint s x) (joint s y) ↔ distSq x y / s ≤ ρ := by
  constructor
  · intro h
    obtain ⟨m, hm, hle⟩ := h.2.2.2 ((2 : ℤ) : ℝ) (by norm_num)
    rw [hm.unique (joint_moment hs _ x y)] at hle
    simp_rw [dg_moment_int hs, exp_product, Real.exp_le_exp] at hle
    push_cast at hle
    linarith
  · intro h
    refine ⟨joint_mass hs _, joint_mass hs _, fun z => ⟨joint_pos hs _ _, joint_pos hs _ _⟩,
      fun a ha => ⟨_, joint_moment hs a x y, ?_⟩⟩
    have hnonneg (i : ι) : 0 ≤ renyiMoment a (dg s (x i)) (dg s (y i)) :=
      tsum_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (dg_pos hs _ _).le _)
        (Real.rpow_nonneg (dg_pos hs _ _).le _)
    refine le_trans (Finset.prod_le_prod₀ (fun i _ => hnonneg i)
      (fun i _ => moment_upper hs a (x i) (y i))) ?_
    rw [exp_product, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (by linarith) (by linarith))



/-! ## Packed projectors. Mirror is a lossless representation change. -/
abbrev Upper (d : ℕ) := {ij : Fin d × Fin d // ij.1 ≤ ij.2}
abbrev Pack (d : ℕ) := Upper d → ℤ
abbrev Frame (d r : ℕ) := Matrix (Fin d) (Fin r) ℝ
variable {d r : ℕ}

def mirror (q : Pack d) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => q ⟨(min i j, max i j), min_le_max⟩

theorem mirror_symmetric (q : Pack d) : (mirror q)ᵀ = mirror q := by
  ext i j
  simp only [mirror, Matrix.transpose_apply, Matrix.of_apply, min_comm j i, max_comm j i]

theorem unpack_exact (q : Pack d) (k : Upper d) : mirror q k.val.1 k.val.2 = q k := by
  rcases k with ⟨⟨i,j⟩,h⟩
  change i ≤ j at h
  simp [mirror, min_eq_left h, max_eq_right h]

theorem mirror_injective : Function.Injective (mirror (d := d)) := by
  intro x y h
  funext k
  rw [← unpack_exact x k, h, unpack_exact]

def proj (U : Frame d r) := U * Uᵀ
def inward (x : ℝ) : ℤ := if x < 0 then -⌊-x⌋ else ⌊x⌋
def block (scale : ℕ) (U : Frame d r) : Pack d :=
  fun k => inward (scale * proj U k.val.1 k.val.2)

theorem gauge_invariance (s : ℕ) (U : Frame d r) (R : Frame r r) (h : R * Rᵀ = 1) :
    block s (U * R) = block s U := by
  have he : proj (U * R) = proj U := by
    unfold proj
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, h, Matrix.one_mul]
  unfold block
  rw [he]

theorem inward_sq (x : ℝ) : (inward x : ℝ)^2 ≤ x^2 := by
  unfold inward
  split
  · rename_i hx
    have ha : (0 : ℝ) ≤ ⌊-x⌋ := by exact_mod_cast Int.floor_nonneg.mpr (by linarith : 0 ≤ -x)
    rw [Int.cast_neg, neg_sq, ← neg_sq x]
    exact pow_le_pow_left₀ ha (Int.floor_le _) 2
  · rename_i hx
    have ha : (0 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr (le_of_not_gt hx)
    exact pow_le_pow_left₀ ha (Int.floor_le _) 2

theorem projector_energy (U : Frame d r) (h : Uᵀ * U = 1) :
    (∑ i, ∑ j, (proj U i j)^2) = (r : ℝ) := by
  have e : (proj U)ᵀ = proj U := by simp [proj]
  calc
    _ = Matrix.trace (proj U * (proj U)ᵀ) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]
    _ = Matrix.trace (Uᵀ * U) := by
      rw [e, proj, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, h, Matrix.one_mul,
        Matrix.trace_mul_comm, h]
    _ = _ := by rw [h, Matrix.trace_one, Fintype.card_fin]

theorem packed_sensitivity (scale : ℕ) (U : Frame d r) (hu : Uᵀ * U = 1) :
    (∑ k, (block scale U k : ℝ)^2) ≤ (scale : ℝ)^2 * r := by
  calc
    _ ≤ ∑ ij : Fin d × Fin d, ((scale : ℝ) * proj U ij.1 ij.2)^2 := by
      apply Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
        (Finset.subset_univ _)
      · exact fun _ _ => inward_sq _
      · exact fun _ _ _ => sq_nonneg _
    _ = _ := by
      rw [Fintype.sum_prod_type, ← projector_energy U hu]
      simp only [mul_pow, Finset.mul_sum]

/-- A coordinate r-plane attains the packed bound for every integer scale. -/
def axes (e : Fin r ↪ Fin d) : Frame d r :=
  Matrix.of fun i j => if i = e j then 1 else 0

theorem axes_orthonormal (e : Fin r ↪ Fin d) : (axes e)ᵀ * axes e = 1 := by
  ext i j
  simp [axes, Matrix.mul_apply, Matrix.one_apply, Function.swap, e.injective.eq_iff, eq_comm]

theorem packed_sensitivity_attained (scale : ℕ) (e : Fin r ↪ Fin d) :
    (∑ k, (block scale (axes e) k : ℝ)^2) = (scale : ℝ)^2 * r := by
  apply le_antisymm (packed_sensitivity scale _ (axes_orthonormal e))
  let diagIx : Fin r → Upper d := fun j => ⟨(e j, e j), le_rfl⟩
  have hi : Function.Injective diagIx := fun i j h =>
    e.injective (congrArg (fun k : Upper d => k.val.1) h)
  have hd (j : Fin r) : proj (axes e) (e j) (e j) = 1 := by
    simp [proj, axes, Matrix.mul_apply, e.injective.eq_iff]
  calc
    _ = ∑ _j : Fin r, (scale : ℝ)^2 := by simp [mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_injOn diagIx hi.injOn (Finset.subset_univ _)
      · intro j _
        simp [block, diagIx, hd, inward, not_lt.mpr (Nat.cast_nonneg (α := ℝ) scale)]
      · exact fun _ _ _ => sq_nonneg _

def rho (scale r : ℕ) (σ : ℝ) := (scale : ℝ)^2 * r / (2*σ^2)

theorem dist_add (x q : ι → ℤ) : distSq (x+q) x = ∑ i, (q i : ℝ)^2 := by
  simp [distSq]

theorem dist_swap (x y : ι → ℤ) : distSq x y = distSq y x := by
  unfold distSq
  exact Finset.sum_congr rfl fun _ _ => (sub_sq_comm _ _)

/-- Both directions of zero-slot adjacency. Outputs are encoded in the
upper triangle, with one independent draw per entry including the diagonal. -/
theorem sym_dg_release_zcdp (scale : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (x : Pack d) (U : Frame d r) (hu : Uᵀ * U = 1) :
    ZCDP (rho scale r σ) (joint (2*σ^2) (x + block scale U)) (joint (2*σ^2) x) ∧
    ZCDP (rho scale r σ) (joint (2*σ^2) x) (joint (2*σ^2) (x + block scale U)) := by
  have hs : 0 < 2*σ^2 := by positivity
  rw [joint_zcdp_iff hs, joint_zcdp_iff hs, dist_swap x, dist_add, and_self]
  exact div_le_div_of_nonneg_right (packed_sensitivity scale U hu) hs.le

theorem sym_dg_sharp (scale : ℕ) {σ b : ℝ} (hσ : 0 < σ)
    (x : Pack d) (e : Fin r ↪ Fin d) :
    ZCDP b (joint (2*σ^2) (x + block scale (axes e))) (joint (2*σ^2) x) ↔
      rho scale r σ ≤ b := by
  rw [joint_zcdp_iff (by positivity), dist_add, packed_sensitivity_attained]
  rfl


/-! ## Public unit markers and the V6-M03 hard stop
Each ID occurs at most once in a validated roster. The ledger may contain
zero data slots. The meter counts fresh publications, never deletions. -/
def graduate (floor n : ℕ) (x : Pack d) : Option (Pack d) :=
  if floor ≤ n then some x else none

theorem graduation_hot_eq_cold (q : ℕ) (b : ℕ → Pack d) {live keep del : List ℕ}
    (hp : live.Perm (keep ++ del)) :
    graduate q (live.length - del.length) ((live.map b).sum - (del.map b).sum) =
      graduate q keep.length (keep.map b).sum := by
  rw [hp.length_eq, List.length_append, Nat.add_sub_cancel, (hp.map b).sum_eq,
    List.map_append, List.sum_append, add_sub_cancel_right]

theorem graduation_order_invariant (q : ℕ) (b : ℕ → Pack d) {xs ys : List ℕ}
    (hp : xs.Perm ys) :
    graduate q xs.length (xs.map b).sum = graduate q ys.length (ys.map b).sum := by
  rw [hp.length_eq, (hp.map b).sum_eq]

theorem robust_quorum_iff (q n k : ℕ) (hq : 0 < q) (x : Pack d) :
    (∀ j ≤ k, graduate q (n-j) x = some x) ↔ q+k ≤ n := by
  simp only [graduate, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
  constructor
  · intro h
    specialize h k le_rfl
    omega
  · intro h j hj
    omega

/-- Fixed price and public threshold. A failed reservation is absorbing. -/
structure Meter where
  spent : ℝ
  halted : Bool

def step (cap cost : ℝ) (o : Meter) : Meter × Bool :=
  if o.halted then (o,false)
  else if o.spent + cost ≤ cap then (⟨o.spent + cost,false⟩,true)
  else (⟨o.spent,true⟩,false)

def run (cap cost : ℝ) (o : Meter) : ℕ → Meter × ℕ
  | 0 => (o,0)
  | n+1 =>
    let t := step cap cost o
    let u := run cap cost t.1 n
    (u.1, u.2 + if t.2 then 1 else 0)

theorem stopped_prefix (cap cost used : ℝ) (n : ℕ) :
    run cap cost ⟨used,true⟩ n = (⟨used,true⟩,0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run, step, ih]

theorem odometer_conservation (cap cost : ℝ) (n : ℕ) (o : Meter) (h : o.spent ≤ cap) :
    (run cap cost o n).1.spent = o.spent + (run cap cost o n).2 * cost ∧
    (run cap cost o n).1.spent ≤ cap := by
  induction n generalizing o with
  | zero => simp [run, h]
  | succ n ih =>
    let t := step cap cost o
    have hstep : t.1.spent = o.spent + (if t.2 then 1 else 0 : ℕ) * cost ∧ t.1.spent ≤ cap := by
      unfold t step
      split
      · simp [h]
      · split
        · rename_i hfit
          simp [hfit]
        · simp [h]
    have hr := ih t.1 hstep.2
    refine ⟨?_, hr.2⟩
    change (run cap cost t.1 n).1.spent =
      o.spent + (((run cap cost t.1 n).2 + if t.2 then 1 else 0 : ℕ) : ℝ) * cost
    rw [hr.1, hstep.1, Nat.cast_add]
    ring

/-- Joint cap for a fixed public sequence of graduated releases. Neighboring
rosters match, but a slot's data can be absent. Repeated epochs still cost.
All coordinates across all publications use independent noise. -/
theorem graduated_prefix_zcdp (scale q attempts k : ℕ) {σ cap : ℝ}
    (hs : 0 < σ) (hc : 0 ≤ cap)
    (hk : (run cap (rho scale r σ) ⟨0,false⟩ attempts).2 = k)
    (n : Fin k → ℕ) (eligible : ∀ i, q ≤ n i)
    (U : Fin k → Frame d r) (hu : ∀ i, (U i)ᵀ * U i = 1)
    (x y : Fin k × Upper d → ℤ)
    (hadj : ∀ i, graduate q (n i) (fun j => x (i,j)) =
      some ((fun j => y (i,j)) + block scale (U i)) ∨
      (fun j => x (i,j)) = (fun j => y (i,j))) :
    ZCDP cap (joint (2*σ^2) x) (joint (2*σ^2) y) ∧
    ZCDP cap (joint (2*σ^2) y) (joint (2*σ^2) x) := by
  have h := odometer_conservation cap (rho scale r σ) attempts ⟨0,false⟩ hc
  have paid := h.2
  rw [h.1, hk, zero_add] at paid
  have hp : 0 < 2*σ^2 := by positivity
  rw [joint_zcdp_iff hp, joint_zcdp_iff hp, dist_swap y, and_self]
  refine le_trans (b := k * rho scale r σ) ?_ paid
  unfold distSq rho
  rw [Fintype.sum_prod_type, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  have hsum : (k : ℝ) * (scale ^ 2 * (r : ℝ)) =
      ∑ _i : Fin k, (scale : ℝ)^2 * r := by simp
  rw [hsum]
  refine Finset.sum_le_sum fun i _ => ?_
  change distSq (fun j => x (i,j)) (fun j => y (i,j)) ≤ _
  rcases hadj i with hxy | hxy
  · simp only [graduate, ite_eq_left (eligible i), Option.some.injEq] at hxy
    rw [hxy, dist_add]
    exact packed_sensitivity scale _ (hu i)
  · rw [hxy]
    simp [distSq]
    positivity


/-! ## Sharp conditional spectral certificate
In a principal plane let h be the clean compressed gap, t the new gap
and u the squared sine. The two traceless coordinates are the diagonal
difference and twice the off-diagonal. Their distance is at most twice
the operator radius. This is a deterministic real perturbation model. -/

def planeSq (h t u : ℝ) := (t*(1-2*u)-h)^2 + 4*t^2*u*(1-u)

def DkSafe (gap e : ℝ) : Prop :=
  ∀ h t u : ℝ, gap ≤ h → 0 ≤ t → 0 ≤ u → u ≤ 1 → planeSq h t u ≤ 4*e^2 →
    2*u < 1 ∧ h^2*u*(1-u) ≤ e^2

/-- The upper branch is attained by minimizing over the new gap. -/
theorem angle_attainment (h u : ℝ) :
    planeSq h (h*(1-2*u)) u = 4*h^2*u*(1-u) := by
  unfold planeSq
  ring

theorem dk_half_gap_iff {gap e : ℝ} (hg : 0 ≤ gap) (he : 0 ≤ e) :
    DkSafe gap e ↔ 2*e < gap := by
  constructor
  · intro hs
    by_contra! hh
    have hfail := hs gap 0 1 le_rfl le_rfl zero_le_one le_rfl (by
      simp only [planeSq]
      nlinarith)
    linarith [hfail.1]
  · intro hs h t u hh ht _ _ hp
    unfold planeSq at hp
    have hlarge : 4*e^2 < h^2 := by nlinarith
    constructor
    · by_contra! hu
      have hn := mul_nonneg (mul_nonneg ht (hg.trans hh))
        (show 0 ≤ 2*u-1 by linarith)
      linarith only [hp, hlarge, hn, sq_nonneg t]
    · linarith only [hp, sq_nonneg (t-h*(1-2*u))]

def radius (σ : ℝ) (d : ℕ) := 2*σ*Real.sqrt d

/-- Exact worst-case threshold at the specified radius, without a tail claim. -/
theorem tenant_count_dk_phase_law (N scale d : ℕ) {g σ : ℝ} (hg : 0 ≤ g) (hs : 0 < σ) :
    DkSafe (N * (scale : ℝ) * g) (radius σ d) ↔
      N * (scale : ℝ) * g > 4*σ*Real.sqrt d := by
  unfold radius
  rw [dk_half_gap_iff (by positivity) (by positivity)]
  ring_nf

theorem minimum_count_iff (N scale d : ℕ) {g σ : ℝ}
    (hc : 0 < scale) (hg : 0 < g) (hs : 0 < σ) :
    DkSafe (N * (scale : ℝ) * g) (radius σ d) ↔
      ⌊4*σ*Real.sqrt d / (scale*g)⌋₊ + 1 ≤ N := by
  rw [tenant_count_dk_phase_law _ _ _ hg.le hs, Nat.succ_le_iff,
    Nat.floor_lt (by positivity), div_lt_iff₀ (by positivity), mul_assoc (N : ℝ)]

def calibrated (scale r : ℕ) (μ : ℝ) := (scale : ℝ) * Real.sqrt r / μ

theorem calibration_rho (scale r : ℕ) {μ : ℝ}
    (hc : 0 < scale) (hr : 0 < r) (hm : 0 < μ) :
    rho scale r (calibrated scale r μ) = μ^2 / 2 := by
  unfold rho calibrated
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- The closed budget includes a possible tie. The strict budget is
equivalent to the Davis–Kahan certificate. -/
theorem consented_projection_budget_law (N scale r p : ℕ) {g μ : ℝ}
    (hc : 0 < scale) (hr : 0 < r) (hg : 0 ≤ g) (hm : 0 < μ) :
    (4 * calibrated scale r μ * Real.sqrt p ≤ N * (scale : ℝ) * g ↔
      (r : ℝ) * p ≤ (N * μ * g / 4)^2) ∧
    (DkSafe (N * (scale : ℝ) * g) (radius (calibrated scale r μ) p) ↔
      (r : ℝ) * p < (N * μ * g / 4)^2) := by
  have hs : 0 < calibrated scale r μ := by unfold calibrated; positivity
  have h0 : 0 ≤ (N : ℝ)*μ*g/4 := by positivity
  have h1 : 0 < 4 * (scale : ℝ) / μ := by positivity
  have h2 : 4 * calibrated scale r μ * Real.sqrt p =
      (4 * (scale : ℝ) / μ) * Real.sqrt ((r : ℝ)*p) := by
    rw [Real.sqrt_mul (by positivity)]
    unfold calibrated
    ring
  have h3 : N * (scale : ℝ) * g = (4 * (scale : ℝ) / μ) * (N*μ*g/4) := by
    field_simp
  rw [tenant_count_dk_phase_law N scale p hg hs, h2, h3, mul_le_mul_iff_right₀ h1,
    gt_iff_lt, mul_lt_mul_iff_right₀ h1, Real.sqrt_le_iff, Real.sqrt_lt (by positivity) h0,
    and_iff_right h0]
  exact ⟨Iff.rfl, Iff.rfl⟩


/-- Transfer from a symmetric compression. The two column norm bounds
follow by testing the operator on the two unit basis vectors. -/
theorem compressed_dk {gap e h t u a b c : ℝ} (hs : DkSafe gap e)
    (hh : gap ≤ h) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : u ≤ 1)
    (ha : a^2+b^2 ≤ e^2) (hc : c^2+b^2 ≤ e^2)
    (hd : h+a-c = t*(1-2*u)) (hb : b^2 = t^2*u*(1-u)) :
    2*u < 1 ∧ h^2*u*(1-u) ≤ e^2 := by
  apply hs h t u hh ht hu hv
  unfold planeSq
  rw [← hd]
  linarith only [ha,hc,hb,sq_nonneg (a+c)]

/-- Sharp rotation of one pair, with nonzero off-diagonal noise. -/
theorem tilted_recovery_witness :
    DkSafe 25 12 ∧ planeSq 25 7 (9/25) = 4*12^2 ∧
    (25:ℝ)^2*(9/25)*(1-9/25) = 12^2 ∧
    (-(288/25) : ℝ)^2 + (84/25)^2 = 12^2 ∧
    (25:ℝ) - 288/25 - 288/25 = 7*(1-2*(9/25)) := by
  rw [dk_half_gap_iff (by norm_num) (by norm_num)]
  norm_num [planeSq]

/-! ## Realizable integer releases in width four -/
def firstAxis : Fin 1 ↪ Fin 4 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
def signal (n : ℕ) : Pack 4 := n • block 1 (axes firstAxis)
def shock (m : ℤ) : Pack 4 := fun k =>
  if k.val.1 = k.val.2 then
    if k.val.1 = 0 then -m else if k.val.1 = 1 then m else 0
  else 0

theorem diagonal_release (n : ℕ) (m : ℤ) :
    mirror (signal n + shock m) =
      Matrix.diagonal (fun i : Fin 4 => if i = 0 then (n : ℤ)-m else if i = 1 then m else 0) := by
  have ea (k : Fin 1) : firstAxis k = 0 := rfl
  have pa (i j : Fin 4) : proj (axes firstAxis) i j =
      (if i = 0 then 1 else 0) * (if j = 0 then 1 else 0) := by
    simp [proj, axes, Matrix.mul_apply, Function.swap, ea]
  have h (i j : Fin 4) (hij : i ≤ j) :
      mirror (signal n + shock m) i j =
        (Matrix.diagonal (fun l : Fin 4 => if l = 0 then (n : ℤ)-m else if l = 1 then m else 0)) i j := by
    rw [show mirror (signal n + shock m) i j =
        (signal n + shock m) ⟨(i,j),hij⟩ from unpack_exact _ ⟨(i,j),hij⟩]
    by_cases he : i = j
    · subst j
      by_cases hi : i = 0 <;>
        simp [signal, block, pa, inward, shock, hi, sub_eq_add_neg]
    · by_cases hi : i = 0
      · have hj : j ≠ 0 := by intro hj; exact he (hi.trans hj.symm)
        simp [signal, block, pa, inward, shock, he, hj]
      · simp [signal, block, pa, inward, shock, he, hi]
  ext i j
  rcases le_total i j with hij | hji
  · exact h i j hij
  · rw [← mirror_symmetric, Matrix.transpose_apply, h j i hji]
    exact congrArg (fun A : Matrix (Fin 4) (Fin 4) ℤ => A i j) (Matrix.diagonal_transpose
      (fun l : Fin 4 => if l = 0 then (n : ℤ)-m else if l = 1 then m else 0))

theorem shock_support (n : ℕ) (m : ℤ) :
    0 < joint 2 (signal n) (signal n + shock m) := joint_pos (by norm_num) _ _

theorem radius_four : radius 1 4 = 4 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [radius, h]

/-- Seven rank-one tenants, unit scale and σ=1. A positive-mass draw
in the radius-four ball reverses the two leading axes. -/
theorem under_threshold_noise_collapse_witness :
    ¬ DkSafe 7 (radius 1 4) ∧
    0 < joint 2 (signal 7) (signal 7 + shock 4) ∧
    mirror (signal 7 + shock 4) 0 0 < mirror (signal 7 + shock 4) 1 1 := by
  refine ⟨?_, shock_support _ _, ?_⟩
  · rw [radius_four, dk_half_gap_iff (by norm_num) (by norm_num)]
    norm_num
  · norm_num [diagonal_release]

theorem boundary_tie_countermodel :
    (1:ℝ)*4 = (8*1*1/4)^2 ∧ ¬ DkSafe 8 (radius 1 4) ∧
    mirror (signal 8 + shock 4) 0 0 = mirror (signal 8 + shock 4) 1 1 := by
  rw [radius_four, dk_half_gap_iff (by norm_num) (by norm_num)]
  norm_num [diagonal_release]

theorem above_threshold_recovery_witness :
    DkSafe 9 (radius 1 4) ∧ 0 < joint 2 (signal 9) (signal 9 + shock 4) ∧
    mirror (signal 9 + shock 4) 1 1 < mirror (signal 9 + shock 4) 0 0 := by
  refine ⟨?_, shock_support _ _, ?_⟩
  · rw [radius_four, dk_half_gap_iff (by norm_num) (by norm_num)]
    norm_num
  · norm_num [diagonal_release]

theorem unbounded_noise_countermodel :
    DkSafe 9 (radius 1 4) ∧ 0 < joint 2 (signal 9) (signal 9 + shock 5) ∧
    mirror (signal 9 + shock 5) 0 0 < mirror (signal 9 + shock 5) 1 1 := by
  exact ⟨above_threshold_recovery_witness.1, shock_support _ _, by norm_num [diagonal_release]⟩

theorem hard_stop_witness :
    let t := run (5/4) (rho 1 1 1) ⟨0,false⟩ 4
    t.2 = 2 ∧ t.1.spent = 1 ∧ t.1.halted = true := by
  norm_num [run, step, rho]

/-! ## Transport to the symmetric matrix and an operator-level consequence -/

/-- The centred sampler added to a clean ledger realizes the shifted law. -/
theorem joint_translate {s : ℝ} (x z : ι → ℤ) :
    joint s x (x+z) = joint s 0 z := by
  unfold joint
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [dg, theta_int_shift, kern]

/-- Relabelling the countable output by a bijection preserves the moment bound. -/
theorem transport_zcdp {A B : Type} {P Q : A → ℝ} {b : ℝ} (e : A ≃ B)
    (h : ZCDP b P Q) : ZCDP b (P ∘ e.symm) (Q ∘ e.symm) := by
  refine ⟨e.symm.hasSum_iff.mpr h.1, e.symm.hasSum_iff.mpr h.2.1,
    fun z => h.2.2.1 (e.symm z), ?_⟩
  intro a ha
  obtain ⟨m, hm, hle⟩ := h.2.2.2 a ha
  exact ⟨m, e.symm.hasSum_iff.mpr hm, hle⟩

/-- Range-valued outputs exclude impossible nonsymmetric matrices. -/
def symLaw (σ : ℝ) (x : Pack d) : Set.range (mirror (d := d)) → ℝ :=
  joint (2*σ^2) x ∘ (Equiv.ofInjective mirror mirror_injective).symm

theorem symmetric_output_zcdp (scale : ℕ) {σ : ℝ} (hs : 0 < σ)
    (x : Pack d) (U : Frame d r) (hu : Uᵀ * U = 1) :
    ZCDP (rho scale r σ) (symLaw σ (x + block scale U)) (symLaw σ x) ∧
    ZCDP (rho scale r σ) (symLaw σ x) (symLaw σ (x + block scale U)) := by
  have h := sym_dg_release_zcdp scale hs x U hu
  let e := Equiv.ofInjective (mirror (d := d)) mirror_injective
  exact ⟨transport_zcdp e h.1, transport_zcdp e h.2⟩

section Operator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Residual argument adapted from the W2 C02 scout. -/
theorem complement_residual (S E Q : H →ₗ[ℝ] H) (v : H) {lam lo : ℝ}
    (hsa : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    (hid : ∀ x, Q (Q x) = Q x) (hcomm : ∀ x, Q (S x) = S (Q x))
    (hlo : ∀ w, Q w = w → ⟪S w, w⟫_ℝ ≤ lo * ‖w‖^2)
    (heig : S v + E v = lam • v) :
    (lam-lo) * ‖Q v‖ ≤ ‖E v‖ := by
  have he : lam * ‖Q v‖^2 = ⟪S (Q v), Q v⟫_ℝ + ⟪E v, Q v⟫_ℝ := by
    have hv : Q (S v + E v) = lam • Q v := by rw [heig, map_smul]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← hv, map_add,
      hcomm, inner_add_left, hsa (E v), hid]
  have hs := hlo (Q v) (hid v)
  have hc := real_inner_le_norm (E v) (Q v)
  rcases (norm_nonneg (Q v)).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact norm_nonneg _
  · apply le_of_mul_le_mul_right _ h
    nlinarith only [he, hs, hc]

/-- A unit clean test direction and the maximizing noisy eigenpair suffice.
The error budget is needed only on those two vectors. -/
theorem unit_top_vector_dk (N scale d : ℕ) {σ g lo lam : ℝ}
    (hg : 0 ≤ g) (hs : 0 < σ) (safe : DkSafe (N * (scale : ℝ) * g) (radius σ d))
    (S E Q : H →ₗ[ℝ] H) (v w : H) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hsa : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    (hid : ∀ x, Q (Q x) = Q x) (hcomm : ∀ x, Q (S x) = S (Q x))
    (hlo : ∀ u, Q u = u → ⟪S u, u⟫_ℝ ≤ lo * ‖u‖^2)
    (hclean : lo + N * (scale : ℝ) * g ≤ ⟪S w, w⟫_ℝ)
    (heig : S v + E v = lam • v) (hmax : ⟪S w + E w, w⟫_ℝ ≤ lam)
    (hew : ‖E w‖ ≤ radius σ d) (hev : ‖E v‖ ≤ radius σ d * ‖v‖) :
    (N * (scale : ℝ) * g - radius σ d) * ‖Q v‖ ≤ radius σ d ∧ ‖Q v‖ < 1 := by
  rw [hv, mul_one] at hev
  rw [inner_add_left] at hmax
  have hw' := real_inner_le_norm (-(E w)) w
  rw [inner_neg_left, norm_neg, hw, mul_one] at hw'
  have hgap : N * (scale : ℝ) * g - radius σ d ≤ lam-lo := by linarith
  have hres := complement_residual S E Q v hsa hid hcomm hlo heig
  have hbound := (mul_le_mul_of_nonneg_right hgap (norm_nonneg (Q v))).trans (hres.trans hev)
  refine ⟨hbound, ?_⟩
  have hphase := (tenant_count_dk_phase_law N scale d hg hs).mp safe
  have hstrict : radius σ d < N * (scale : ℝ) * g - radius σ d := by
    unfold radius
    linarith
  have hpos : 0 < N * (scale : ℝ) * g - radius σ d :=
    lt_of_le_of_lt (norm_nonneg _ |>.trans hev) hstrict
  apply lt_of_mul_lt_mul_left _ hpos.le
  rw [mul_one]
  exact hbound.trans_lt hstrict

end Operator
end V7M10

#print axioms V7M10.Scalar.kern_pos
#print axioms V7M10.Scalar.summable_gauss
#print axioms V7M10.Scalar.summable_kern_zero
#print axioms V7M10.Scalar.theta_nonneg
#print axioms V7M10.Scalar.theta_zero_pos
#print axioms V7M10.Scalar.theta_int_shift
#print axioms V7M10.Scalar.dg_sum_one
#print axioms V7M10.Scalar.dg_pos
#print axioms V7M10.Scalar.rpow_div_pair
#print axioms V7M10.Scalar.renyi_exponent
#print axioms V7M10.Scalar.dg_moment
#print axioms V7M10.Scalar.dg_moment_int
#print axioms V7M10.Scalar.dual_term_re
#print axioms V7M10.Scalar.shifted_sum_le
#print axioms V7M10.Scalar.theta_le_zero
#print axioms V7M10.Scalar.summable_shift
#print axioms V7M10.Scalar.mixed_summable
#print axioms V7M10.Scalar.moment_upper
#print axioms V7M10.lattice_product
#print axioms V7M10.joint_pos
#print axioms V7M10.joint_mass
#print axioms V7M10.joint_moment
#print axioms V7M10.exp_product
#print axioms V7M10.joint_zcdp_iff
#print axioms V7M10.mirror_symmetric
#print axioms V7M10.unpack_exact
#print axioms V7M10.mirror_injective
#print axioms V7M10.gauge_invariance
#print axioms V7M10.inward_sq
#print axioms V7M10.projector_energy
#print axioms V7M10.packed_sensitivity
#print axioms V7M10.axes_orthonormal
#print axioms V7M10.packed_sensitivity_attained
#print axioms V7M10.dist_add
#print axioms V7M10.dist_swap
#print axioms V7M10.sym_dg_release_zcdp
#print axioms V7M10.sym_dg_sharp
#print axioms V7M10.graduation_hot_eq_cold
#print axioms V7M10.graduation_order_invariant
#print axioms V7M10.robust_quorum_iff
#print axioms V7M10.stopped_prefix
#print axioms V7M10.odometer_conservation
#print axioms V7M10.graduated_prefix_zcdp
#print axioms V7M10.angle_attainment
#print axioms V7M10.dk_half_gap_iff
#print axioms V7M10.tenant_count_dk_phase_law
#print axioms V7M10.minimum_count_iff
#print axioms V7M10.calibration_rho
#print axioms V7M10.consented_projection_budget_law
#print axioms V7M10.compressed_dk
#print axioms V7M10.tilted_recovery_witness
#print axioms V7M10.diagonal_release
#print axioms V7M10.shock_support
#print axioms V7M10.radius_four
#print axioms V7M10.under_threshold_noise_collapse_witness
#print axioms V7M10.boundary_tie_countermodel
#print axioms V7M10.above_threshold_recovery_witness
#print axioms V7M10.unbounded_noise_countermodel
#print axioms V7M10.hard_stop_witness
#print axioms V7M10.joint_translate
#print axioms V7M10.transport_zcdp
#print axioms V7M10.symmetric_output_zcdp
#print axioms V7M10.complement_residual
#print axioms V7M10.unit_top_vector_dk

