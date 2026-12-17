import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# V8-M19 (Claude, Stage-2, Pillar O4) — Fano–Grassmann sign-matrix packing,
# μ-GDP group-KL contraction and the matching private subspace minimax floor

Self-contained: imports only Mathlib, re-uses no Jubilee or scout module. Standard axioms only.

## What is proved here (Lean 4, Mathlib)

§1 **μ-GDP group-KL contraction (continuous source, Blackwell data processing).**
   `gaussian_kl_shift`: `∫ log(dN(0,1)/dN(m,1)) dN(0,1) = m²/2` exactly (with
   `llr_eq_log_pdf_ratio` identifying the integrand as the true log density ratio).
   `gaussian_kl_postprocess`: for EVERY measurable randomized post-processing `k` of the real
   Gaussian observation into a finite alphabet `B` (any Markov kernel, reversible or not), the
   output KL satisfies `Σ_b P_b log(P_b/Q_b) ≤ m²/2`.
   `gdp_group_kl_contraction`: with group shift `|s| ≤ t·μ`, the output KL is `≤ (1/2)·μ²·t²`.
§2 **Fano with a common reference** (cells, binary KL, tangent-line argument) and its private,
   Gaussian-Blackwell form `fano_private_floor_core`.
§3 **Grassmannian sign-matrix packing.** Gilbert–Varshamov by a maximal-code covering argument
   on `{±1}^d`, `d = r(p−r)` (`maximal_code_covers`, `gv_count`); `grassmann_sign_packing`:
   for `d = 16n` there are `≥ 1024ⁿ = 2^(10n) = exp(Θ(d))` sign matrices with pairwise Hamming
   distance `≥ d/16`, hence tangent-Frobenius separation `≥ η·√d/2` (`sign_frobenius_sq`).
§4 **The matching floor.** `fano_private_subspace_floor`: for a packing of size `≥ 1024ⁿ` and
   group budget `t·μ ≤ √d/2`, some hypothesis has expected loss `≥ δ/2`; and
   `fano_minimax_rate`: with `t* = min(N, √d/(2μ))` and separation `δ ≥ σ·t*/(N g)`, some
   hypothesis has loss `≥ (σ/2)·min(1, √d/(2Nμg))` — the order `min(1, √(r(p−r))/(Nμg))`.
§5 **Private Assouad floor** (`private_assouad`, `private_assouad_floor`) and its RMS form,
   which is `√r` weaker: `assouad_sqrt_r_gap_witness`, `rms_gap_exact`, `rank_one_no_gap`.
§6 **Rate sandwich** `rp_vs_complement_rate_sandwich` and the converse
   `uncomplemented_gap_unbounded`.

## Honest scope (zero overclaim; see REPORT.md)

* CITED, not proved here: (i) Dong–Roth–Su's Blackwell representation — every μ-GDP mechanism,
  on datasets differing in `t` records, is a post-processing of `(N(0,1), N(tμ,1))` (group
  property). This is the interface hypothesis of §2/§4 (`s i`, `h i`). (ii) The first-order
  Grassmann tangent geometry: the projector onto `span[I_r; ηS]` moves by `Θ(η‖S−S'‖_F)` in
  `sin Θ`, and a `t`-record edit of `N` rank-`r` tenants at gap `g` realises separation
  `δ ≍ σ·t/(N g)`. In §4 this is the hypothesis `hδ`; `verify.py` checks it numerically.
  (iii) The estimator-to-decoder reduction is proved pointwise (`decode_error_loss`); its
  expectation form is the hypothesis `hL`.
* The packing theorem is stated for `d = 16n`; general `d` uses the first `16⌊d/16⌋` tangent
  coordinates (regime `r(p−r) ≥ 16`).
* Group size `t` is real-valued in the abstract statements; integrality is a modelling detail.
* Constants are explicit but not optimised; upper and lower bounds match up to constants.
-/

set_option autoImplicit false

noncomputable section

namespace V8M19

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ## §1 μ-GDP group-KL contraction via Blackwell data processing -/

section GaussianKL

/-- Likelihood ratio `dN(m,1)/dN(0,1)` at `x`. -/
def ratio (m x : ℝ) : ℝ := Real.exp (m * x - m ^ 2 / 2)

/-- Log-likelihood ratio `log dN(0,1)/dN(m,1)` at `x`. -/
def llr (m x : ℝ) : ℝ := m ^ 2 / 2 - m * x

theorem ratio_pos (m x : ℝ) : 0 < ratio m x := Real.exp_pos _

theorem pdf_ratio (m x : ℝ) :
    gaussianPDFReal m 1 x = ratio m x * gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, ratio]
  rw [mul_left_comm (Real.exp _), ← Real.exp_add]
  congr 2
  ring

/-- `llr` is exactly the log of the density ratio of the two Gaussians. -/
theorem llr_eq_log_pdf_ratio (m x : ℝ) :
    llr m x = Real.log (gaussianPDFReal 0 1 x / gaussianPDFReal m 1 x) := by
  have h0 := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [pdf_ratio m x, div_mul_cancel_right₀ h0.ne', Real.log_inv, ratio, Real.log_exp]
  unfold llr
  ring

theorem integrable_id_std : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable le_rfl

theorem integrable_llr (m : ℝ) : Integrable (fun x => llr m x) (gaussianReal 0 1) := by
  unfold llr
  exact (integrable_const _).sub (integrable_id_std.const_mul m)

theorem integrable_ratio (m : ℝ) : Integrable (fun x => ratio m x) (gaussianReal 0 1) := by
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) m).const_mul
    (Real.exp (-(m ^ 2 / 2)))
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [ratio]
  rw [← Real.exp_add]
  congr 1
  ring

/-- **Gaussian KL identity.** `KL(N(0,1) ‖ N(m,1)) = m²/2` exactly. -/
theorem gaussian_kl_shift (m : ℝ) : ∫ x, llr m x ∂gaussianReal 0 1 = m ^ 2 / 2 := by
  unfold llr
  rw [integral_sub (integrable_const _) (integrable_id_std.const_mul m), integral_const,
    integral_const_mul, integral_id_gaussianReal]
  simp

/-- Change of measure from `N(m,1)` to `N(0,1)`. -/
theorem shift_change_of_measure (m : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂gaussianReal m 1 = ∫ x, ratio m x * f x ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  congr 1
  funext x
  rw [pdf_ratio]
  simp only [smul_eq_mul]
  ring

/-- A `[0,1]`-valued measurable function is integrable under any finite measure. -/
theorem integrable_unit (ν : Measure ℝ) [IsFiniteMeasure ν] (k : ℝ → ℝ) (hkm : Measurable k)
    (hk : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1) : Integrable k ν :=
  (integrable_const (1 : ℝ)).mono' hkm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hk x).1]
    exact (hk x).2)

theorem unit_bound (ν : Measure ℝ) (k : ℝ → ℝ) (hk : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂ν, ‖k x‖ ≤ 1 :=
  ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hk x).1]
    exact (hk x).2

/-- Tangent-line lemma: a lower bound `X ≥ (1 − log c)·p − q/c` for every `c > 0`
forces `p·log(p/q) ≤ X` (Lean's total `log`/division conventions included). -/
theorem tangent_kl_bound {p q X : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ c : ℝ, 0 < c → (1 - Real.log c) * p - q / c ≤ X) :
    p * Real.log (p / q) ≤ X := by
  rcases hp.eq_or_lt with hp0 | hppos
  · rw [← hp0, zero_mul]
    by_contra hX
    push Not at hX
    have hc : 0 < 2 * (q + 1) / (-X) := div_pos (by linarith) (by linarith)
    have h1 := h _ hc
    rw [← hp0, mul_zero, zero_sub, div_div_eq_mul_div] at h1
    have h2 : q * (-X) / (2 * (q + 1)) < -X := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · rcases hq.eq_or_lt with hq0 | hqpos
    · rw [← hq0, div_zero, Real.log_zero, mul_zero]
      have h1 := h 1 one_pos
      rw [Real.log_one, ← hq0] at h1
      norm_num at h1
      linarith
    · have h1 := h (q / p) (div_pos hqpos hppos)
      have hl : Real.log (p / q) = -Real.log (q / p) := by
        rw [← Real.log_inv, inv_div]
      have hqp : q / (q / p) = p := by field_simp
      rw [hqp] at h1
      rw [hl]
      linarith

/-- Integrability of `llr · k` for a bounded measurable `k`. -/
theorem integrable_llr_mul (m : ℝ) (k : ℝ → ℝ) (hkm : Measurable k)
    (hk : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => llr m x * k x) (gaussianReal 0 1) :=
  (integrable_llr m).mul_bdd hkm.aestronglyMeasurable (unit_bound _ k hk)

/-- **One-cell data processing.** For a single `[0,1]`-valued measurable test `k`,
`P log(P/Q) ≤ ∫ llr·k dN(0,1)` with `P = E_{N(0,1)} k`, `Q = E_{N(m,1)} k`. -/
theorem cell_dp (m : ℝ) (k : ℝ → ℝ) (hkm : Measurable k) (hk : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1)
    (P Q : ℝ) (hPd : P = ∫ x, k x ∂gaussianReal 0 1) (hQd : Q = ∫ x, k x ∂gaussianReal m 1) :
    P * Real.log (P / Q) ≤ ∫ x, llr m x * k x ∂gaussianReal 0 1 := by
  have hk0 : ∀ x, 0 ≤ k x := fun x => (hk x).1
  have hP : 0 ≤ P := hPd ▸ integral_nonneg hk0
  have hQ : 0 ≤ Q := hQd ▸ integral_nonneg hk0
  have hkint : Integrable k (gaussianReal 0 1) := integrable_unit _ k hkm hk
  have hrk : Integrable (fun x => ratio m x * k x) (gaussianReal 0 1) :=
    (integrable_ratio m).mul_bdd hkm.aestronglyMeasurable (unit_bound _ k hk)
  have hQ' : Q = ∫ x, ratio m x * k x ∂gaussianReal 0 1 := hQd.trans (shift_change_of_measure m k)
  apply tangent_kl_bound hP hQ
  intro c hc
  have hpt : ∀ x, (1 - Real.log c) * k x - ratio m x * k x / c ≤ llr m x * k x := by
    intro x
    have he := Real.add_one_le_exp (m * x - m ^ 2 / 2 - Real.log c)
    rw [Real.exp_sub (m * x - m ^ 2 / 2) (Real.log c), Real.exp_log hc] at he
    have hlin : (1 - Real.log c) - ratio m x / c ≤ llr m x := by
      unfold ratio llr
      linarith
    have := mul_le_mul_of_nonneg_right hlin (hk0 x)
    calc (1 - Real.log c) * k x - ratio m x * k x / c
        = ((1 - Real.log c) - ratio m x / c) * k x := by ring
      _ ≤ llr m x * k x := this
  calc (1 - Real.log c) * P - Q / c
      = ∫ x, ((1 - Real.log c) * k x - ratio m x * k x / c) ∂gaussianReal 0 1 := by
        rw [integral_sub (hkint.const_mul _) (hrk.div_const c), integral_const_mul,
          integral_div, ← hQ', ← hPd]
    _ ≤ ∫ x, llr m x * k x ∂gaussianReal 0 1 :=
        integral_mono ((hkint.const_mul _).sub (hrk.div_const c))
          (integrable_llr_mul m k hkm hk) hpt

/-- **Blackwell data processing for KL from the exact Gaussian pair.** Any measurable
randomized post-processing `k` (rows `k · x` form a probability vector on the finite output
alphabet `B`) of a `N(0,1)` vs `N(m,1)` observation has output KL at most `m²/2`. -/
theorem gaussian_kl_postprocess {B : Type*} [Fintype B] (m : ℝ) (k : B → ℝ → ℝ)
    (hkm : ∀ b, Measurable (k b)) (hk : ∀ b x, k b x ∈ Set.Icc (0 : ℝ) 1)
    (hrow : ∀ x, ∑ b, k b x = 1) :
    ∑ b, (∫ x, k b x ∂gaussianReal 0 1) *
      Real.log ((∫ x, k b x ∂gaussianReal 0 1) / ∫ x, k b x ∂gaussianReal m 1) ≤ m ^ 2 / 2 := by
  calc _ ≤ ∑ b, ∫ x, llr m x * k b x ∂gaussianReal 0 1 :=
        Finset.sum_le_sum fun b _ => cell_dp m (k b) (hkm b) (hk b) _ _ rfl rfl
    _ = ∫ x, ∑ b, llr m x * k b x ∂gaussianReal 0 1 :=
        (integral_finsetSum _ fun b _ => integrable_llr_mul m (k b) (hkm b) (hk b)).symm
    _ = ∫ x, llr m x ∂gaussianReal 0 1 := by
        congr 1
        funext x
        rw [← Finset.mul_sum, hrow x, mul_one]
    _ = m ^ 2 / 2 := gaussian_kl_shift m

/-- **μ-GDP group-KL contraction.** If the group-level Blackwell representation of a μ-GDP
mechanism on two datasets at record distance `t` is a Gaussian shift `s` with `|s| ≤ t·μ`,
then EVERY finite-output post-processing has `KL ≤ (1/2)·μ²·t²`. -/
theorem gdp_group_kl_contraction {B : Type*} [Fintype B] (μ t s : ℝ) (hs : |s| ≤ t * μ)
    (k : B → ℝ → ℝ) (hkm : ∀ b, Measurable (k b)) (hk : ∀ b x, k b x ∈ Set.Icc (0 : ℝ) 1)
    (hrow : ∀ x, ∑ b, k b x = 1) :
    ∑ b, (∫ x, k b x ∂gaussianReal 0 1) *
      Real.log ((∫ x, k b x ∂gaussianReal 0 1) / ∫ x, k b x ∂gaussianReal s 1)
        ≤ (1 / 2) * μ ^ 2 * t ^ 2 := by
  have h1 := gaussian_kl_postprocess s k hkm hk hrow
  have h2 : s ^ 2 ≤ (t * μ) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg s) hs 2
    rwa [sq_abs] at this
  nlinarith [h1, h2]

/-- Binary KL `kl(a ‖ b)` in nats. -/
def bkl (a b : ℝ) : ℝ := a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

theorem integral_one_sub (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ℝ → ℝ)
    (hm : Measurable h) (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, (1 - h x) ∂ν = 1 - ∫ x, h x ∂ν := by
  rw [integral_sub (integrable_const _) (integrable_unit ν h hm hh), integral_const]
  simp

/-- **Binary (event) contraction**, the form Fano consumes. -/
theorem binary_kl_contraction (s : ℝ) (h : ℝ → ℝ) (hm : Measurable h)
    (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    bkl (∫ x, h x ∂gaussianReal 0 1) (∫ x, h x ∂gaussianReal s 1) ≤ s ^ 2 / 2 := by
  let k : Bool → ℝ → ℝ := fun b x => if b then h x else 1 - h x
  have hkm : ∀ b, Measurable (k b) := by
    intro b
    cases b
    · exact measurable_const.sub hm
    · exact hm
  have hk : ∀ b x, k b x ∈ Set.Icc (0 : ℝ) 1 := by
    intro b x
    cases b
    · show 1 - h x ∈ Set.Icc (0 : ℝ) 1
      exact ⟨sub_nonneg.mpr (hh x).2, by linarith [(hh x).1]⟩
    · exact hh x
  have hrow : ∀ x, ∑ b, k b x = 1 := by
    intro x
    rw [Fintype.sum_bool]
    simp only [k]
    simp
  have key := gaussian_kl_postprocess s k hkm hk hrow
  rw [Fintype.sum_bool] at key
  simp only [k, ↓reduceIte, Bool.false_eq_true] at key
  rw [integral_one_sub _ h hm hh, integral_one_sub _ h hm hh] at key
  unfold bkl
  linarith

/-- Null sets transfer from `N(s,1)` to `N(0,1)` for `[0,1]`-valued tests. -/
theorem gauss_null_transfer (s : ℝ) (h : ℝ → ℝ) (hm : Measurable h)
    (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (h0 : ∫ x, h x ∂gaussianReal s 1 = 0) :
    ∫ x, h x ∂gaussianReal 0 1 = 0 := by
  rw [shift_change_of_measure] at h0
  have hrk : Integrable (fun x => ratio s x * h x) (gaussianReal 0 1) :=
    (integrable_ratio s).mul_bdd hm.aestronglyMeasurable (unit_bound _ h hh)
  have hnn : 0 ≤ fun x => ratio s x * h x := fun x => mul_nonneg (ratio_pos s x).le (hh x).1
  have hz := (integral_eq_zero_iff_of_nonneg hnn hrk).mp h0
  have hae : (fun x => h x) =ᵐ[gaussianReal 0 1] 0 := by
    filter_upwards [hz] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    exact (mul_eq_zero.mp hx).resolve_left (ratio_pos s x).ne'
  rw [integral_congr_ae hae]
  simp

theorem integral_unit_mem (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ℝ → ℝ)
    (hm : Measurable h) (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, h x ∂ν ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun x => (hh x).1, ?_⟩
  have := integral_mono (integrable_unit ν h hm hh) (integrable_const (1 : ℝ))
    (fun x => (hh x).2)
  simpa using this

end GaussianKL

/-! ## §2 Fano with a common reference, and its private Gaussian-Blackwell form -/

section Fano

/-- Disjoint success cells under one reference law: some cell is small. -/
theorem small_cell {ι : Type*} [Fintype ι] [Nonempty ι] (b : ι → ℝ) (h : ∑ i, b i ≤ 1) :
    ∃ i, (Fintype.card ι : ℝ) * b i ≤ 1 := by
  by_contra! hn
  have t := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    Finset.univ_nonempty (fun i _ => hn i)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at t
  exact t.not_ge (mul_le_mul_of_nonneg_left h (by positivity))

theorem fano_tangent (x y k : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : y = 0 → x = 0) (hk : 0 < k) :
    x * Real.log k + x - k * y ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with he | h
  · rw [← he]
    simp [mul_nonneg hk.le hy]
  have yp : 0 < y := lt_of_le_of_ne hy (fun e => h.ne' (hs e.symm))
  have t := Real.log_le_sub_one_of_pos (show 0 < k * y / x by positivity)
  rw [Real.log_div (by positivity) h.ne', Real.log_mul hk.ne' yp.ne'] at t
  have w := mul_le_mul_of_nonneg_left t h.le
  rw [mul_sub x (k * y / x), mul_div_cancel₀ _ h.ne'] at w
  rw [Real.log_div h.ne' yp.ne']
  linarith

/-- **Fano with a reference.** Binary-KL budget `K` on every decoding cell forces some
hypothesis to have success probability `a_i ≤ (K + log 2)/log M`. -/
theorem fano_reference {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ) (K : ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (ac : ∀ i, (b i = 0 → a i = 0) ∧ (b i = 1 → a i = 1))
    (hc : ∑ i, b i ≤ 1) (hk : ∀ i, bkl (a i) (b i) ≤ K) :
    ∃ i, a i * Real.log (Fintype.card ι) ≤ K + Real.log 2 := by
  obtain ⟨i, hi⟩ := small_cell b hc
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := by unfold m; positivity
  have h₁ := fano_tangent (a i) (b i) (m / 2) (ha i).1 (hb i).1 (ac i).1 (by positivity)
  have h₂ := fano_tangent (1 - a i) (1 - b i) (1 / 2) (sub_nonneg.mpr (ha i).2)
    (sub_nonneg.mpr (hb i).2) (fun h => sub_eq_zero.mpr ((ac i).2
      (sub_eq_zero.mp h).symm).symm) (by norm_num)
  rw [Real.log_div hm.ne' (by norm_num)] at h₁
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h₂
  have ht := hk i
  unfold bkl at ht
  change m * b i ≤ 1 at hi
  refine ⟨i, ?_⟩
  change a i * Real.log m ≤ _
  linarith only [hi, (hb i).1, h₁, h₂, ht]

/-- Expected-loss form of Fano. -/
theorem fano_risk {ι : Type*} [Fintype ι] [Nonempty ι] (a b L : ι → ℝ) (K δ : ℝ)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (ac : ∀ i, (b i = 0 → a i = 0) ∧ (b i = 1 → a i = 1))
    (hc : ∑ i, b i ≤ 1) (hk : ∀ i, bkl (a i) (b i) ≤ K)
    (hd : 0 ≤ δ) (hl : ∀ i, δ * (1 - a i) ≤ L i) (hm : 1 < (Fintype.card ι : ℝ)) :
    ∃ i, δ * (1 - (K + Real.log 2) / Real.log (Fintype.card ι)) ≤ L i := by
  obtain ⟨i, hi⟩ := fano_reference a b K ha hb ac hc hk
  exact ⟨i, le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left ((le_div_iff₀ (Real.log_pos hm)).mpr hi) _) hd) (hl i)⟩

/-- **Private Fano core (Gaussian-Blackwell interface).** Hypothesis `i` is represented at
`N(0,1)`, the common reference at `N(s i, 1)` with `|s i| ≤ t·μ` (group privacy); `h i` is the
Blackwell-pulled-back indicator of "decoder outputs `i`". Then some hypothesis has
`L i ≥ δ·(1 − ((1/2)μ²t² + log 2)/log M)`. -/
theorem fano_private_floor_core {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ t : ℝ) (s : ι → ℝ) (hs : ∀ i, |s i| ≤ t * μ)
    (h : ι → ℝ → ℝ) (hm : ∀ i, Measurable (h i)) (hh : ∀ i x, h i x ∈ Set.Icc (0 : ℝ) 1)
    (hdisj : ∑ i, ∫ x, h i x ∂gaussianReal (s i) 1 ≤ 1)
    (L : ι → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hL : ∀ i, δ * (1 - ∫ x, h i x ∂gaussianReal 0 1) ≤ L i)
    (hM : 1 < (Fintype.card ι : ℝ)) :
    ∃ i, δ * (1 - ((1 / 2) * μ ^ 2 * t ^ 2 + Real.log 2) / Real.log (Fintype.card ι)) ≤ L i := by
  refine fano_risk (fun i => ∫ x, h i x ∂gaussianReal 0 1)
    (fun i => ∫ x, h i x ∂gaussianReal (s i) 1) L _ δ
    (fun i => integral_unit_mem _ (h i) (hm i) (hh i))
    (fun i => integral_unit_mem _ (h i) (hm i) (hh i)) (fun i => ⟨?_, ?_⟩) hdisj
    (fun i => ?_) hδ hL hM
  · exact gauss_null_transfer (s i) (h i) (hm i) (hh i)
  · intro h1
    have hc : ∀ x, 1 - h i x ∈ Set.Icc (0 : ℝ) 1 :=
      fun x => ⟨sub_nonneg.mpr (hh i x).2, by linarith [(hh i x).1]⟩
    have h0 : ∫ x, (1 - h i x) ∂gaussianReal (s i) 1 = 0 := by
      rw [integral_one_sub _ (h i) (hm i) (hh i)]
      linarith
    have := gauss_null_transfer (s i) (fun x => 1 - h i x) (measurable_const.sub (hm i)) hc h0
    rw [integral_one_sub _ (h i) (hm i) (hh i)] at this
    linarith
  · have h1 := binary_kl_contraction (s i) (h i) (hm i) (hh i)
    have h2 : s i ^ 2 ≤ (t * μ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (s i)) (hs i) 2
      rwa [sq_abs] at this
    nlinarith [h1, h2]

end Fano

/-! ## §3 Grassmannian sign-matrix packing (Gilbert–Varshamov on `{±1}^{r(p−r)}`) -/

section Packing

/-- Hamming distance on `{0,1}^d` (`true ↦ +1`, `false ↦ −1` encodes a sign matrix). -/
def hamN {d : ℕ} (x y : Fin d → Bool) : ℕ := ∑ j, if x j = y j then 0 else 1

theorem hamN_self {d : ℕ} (x : Fin d → Bool) : hamN x x = 0 := by
  simp [hamN]

theorem hamN_comm {d : ℕ} (x y : Fin d → Bool) : hamN x y = hamN y x := by
  unfold hamN
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : x j = y j
  · simp [h]
  · simp [h, Ne.symm h]

/-- `s`-separated codes. -/
def Separated {d : ℕ} (s : ℕ) (C : Finset (Fin d → Bool)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → s ≤ hamN a b

/-- Generating-function identity: `Σ_y w^{ham(y,c)} = (1 + w)^d`. -/
theorem weight_sum {d : ℕ} (w : ℝ) (c : Fin d → Bool) :
    ∑ y : Fin d → Bool, w ^ hamN y c = (1 + w) ^ d := by
  have h1 : ∀ y : Fin d → Bool, w ^ hamN y c = ∏ j, (if y j = c j then 1 else w) := by
    intro y
    unfold hamN
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [show (∑ x : Fin d → Bool, ∏ j, (if x j = c j then (1 : ℝ) else w))
      = ∏ j, ∑ b : Bool, (if b = c j then (1 : ℝ) else w) from
    (Fintype.prod_sum (fun j (b : Bool) => if b = c j then (1 : ℝ) else w)).symm]
  rw [← Fin.prod_const d (1 + w)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  cases c j <;> simp [add_comm]

/-- A maximal `s`-separated code covers the cube by Hamming balls of radius `< s`. -/
theorem maximal_code_covers {d : ℕ} (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : Finset (Fin d → Bool), Separated s C ∧ ∀ y, ∃ c ∈ C, hamN y c < s := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin d → Bool))).filter (Separated s)
  have hne : S.Nonempty := ⟨∅, by simp [S, Separated]⟩
  obtain ⟨C, hCS, hmax⟩ := Finset.exists_max_image S Finset.card hne
  have hC : Separated s C := (Finset.mem_filter.mp hCS).2
  refine ⟨C, hC, fun y => ?_⟩
  by_contra hno
  push Not at hno
  have hy : y ∉ C := fun hyC => by
    have := hno y hyC
    rw [hamN_self] at this
    omega
  have hsep : Separated s (insert y C) := by
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hno b hb
    · rw [hamN_comm]
      exact hno a ha
    · exact hC a ha b hb hab
  have hmem : insert y C ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep⟩
  have := hmax _ hmem
  rw [Finset.card_insert_of_notMem hy] at this
  omega

/-- **Gilbert–Varshamov count.** A covering code satisfies `2^d·w^s ≤ |C|·(1+w)^d`
for every `0 < w ≤ 1`. -/
theorem gv_count {d : ℕ} (s : ℕ) (C : Finset (Fin d → Bool))
    (hcov : ∀ y, ∃ c ∈ C, hamN y c < s) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    (2 : ℝ) ^ d * w ^ s ≤ C.card * (1 + w) ^ d := by
  have key : ∀ y, w ^ s ≤ ∑ c ∈ C, w ^ hamN y c := by
    intro y
    obtain ⟨c, hc, hlt⟩ := hcov y
    calc w ^ s ≤ w ^ hamN y c := pow_le_pow_of_le_one hw0.le hw1 hlt.le
      _ ≤ ∑ c ∈ C, w ^ hamN y c :=
        Finset.single_le_sum (f := fun c => w ^ hamN y c)
          (fun c _ => pow_nonneg hw0.le _) hc
  calc (2 : ℝ) ^ d * w ^ s = ∑ _y : Fin d → Bool, w ^ s := by
        rw [Finset.sum_const, Finset.card_univ]
        simp
    _ ≤ ∑ y : Fin d → Bool, ∑ c ∈ C, w ^ hamN y c := Finset.sum_le_sum fun y _ => key y
    _ = ∑ c ∈ C, ∑ y : Fin d → Bool, w ^ hamN y c := Finset.sum_comm
    _ = ∑ _c ∈ C, (1 + w) ^ d := Finset.sum_congr rfl fun c _ => weight_sum w c
    _ = C.card * (1 + w) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Sign of a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Sign matrices: squared Frobenius distance is exactly `4 ×` Hamming distance. -/
theorem sign_frobenius_sq {d : ℕ} (x y : Fin d → Bool) :
    ∑ j, (sgn (x j) - sgn (y j)) ^ 2 = 4 * (hamN x y : ℝ) := by
  unfold hamN
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases x j <;> cases y j <;> norm_num [sgn]

/-- **Grassmannian sign-matrix packing.** For `d = r(p−r) = 16n` there is a family of
`≥ 1024ⁿ = 2^(10n)` sign matrices, pairwise Hamming distance `≥ n = d/16`, hence pairwise
tangent-Frobenius separation `‖ηS − ηS'‖²_F ≥ η²·d/4` at any tangent scale `η`. -/
theorem grassmann_sign_packing (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : Finset (Fin (16 * n) → Bool), Separated n C ∧ (1024 : ℝ) ^ n ≤ C.card ∧
      ∀ η : ℝ, ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
        η ^ 2 * ((16 * n : ℕ) : ℝ) / 4 ≤ ∑ j, (η * sgn (a j) - η * sgn (b j)) ^ 2 := by
  obtain ⟨C, hsep, hcov⟩ := maximal_code_covers (d := 16 * n) n hn
  refine ⟨C, hsep, ?_, ?_⟩
  · have h := gv_count n C hcov (1 / 8) (by norm_num) (by norm_num)
    have hX : (0 : ℝ) < (1 + 1 / 8) ^ (16 * n) := by positivity
    have hbase : (1024 : ℝ) * (1 + 1 / 8) ^ 16 ≤ 2 ^ 16 * (1 / 8) := by norm_num
    have hpow : ((1024 : ℝ) * (1 + 1 / 8) ^ 16) ^ n ≤ (2 ^ 16 * (1 / 8)) ^ n :=
      pow_le_pow_left₀ (by norm_num) hbase n
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hpow
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_right hlt hX
    linarith
  · intro η a ha b hb hab
    have hs := hsep a ha b hb hab
    have hsq : ∑ j, (η * sgn (a j) - η * sgn (b j)) ^ 2
        = η ^ 2 * ∑ j, (sgn (a j) - sgn (b j)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsq, sign_frobenius_sq]
    have hs' : (n : ℝ) ≤ hamN a b := by exact_mod_cast hs
    push_cast
    nlinarith [sq_nonneg η]

/-- **Estimator-to-decoder reduction (pointwise).** With a `2δ`-separated packing in any
pseudometric, the nearest-point decoder `ψ` errs only when the loss is `≥ δ`. -/
theorem decode_error_loss {X ι : Type*} [Finite ι] [Nonempty ι] (dist : X → X → ℝ)
    (hsymm : ∀ a b, dist a b = dist b a) (htri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (u : ι → X) (δ : ℝ) (hsep : ∀ i j, i ≠ j → 2 * δ ≤ dist (u i) (u j)) (x : X) :
    ∃ ψ : ι, (∀ j, dist x (u ψ) ≤ dist x (u j)) ∧ ∀ i, ψ ≠ i → δ ≤ dist x (u i) := by
  obtain ⟨ψ, hψ⟩ := Finite.exists_min (fun j => dist x (u j))
  refine ⟨ψ, hψ, fun i hi => ?_⟩
  have h1 := hsep i ψ (Ne.symm hi)
  have h2 := htri (u i) x (u ψ)
  have h3 := hψ i
  rw [hsymm (u i) x] at h2
  linarith

end Packing

/-! ## §4 The matching private subspace floor -/

section Floor

/-- **Fano–Grassmann private subspace floor.** Packing of size `≥ 1024ⁿ` (`d = 16n`), every
hypothesis linked to the common reference by a Gaussian-Blackwell shift `|s i| ≤ t·μ` with
group budget `(tμ)² ≤ 4n = d/4` (i.e. `tμ ≤ √d/2`), and loss `≥ δ` off the decoding cell:
then some hypothesis has expected loss `≥ δ/2`. -/
theorem fano_private_subspace_floor (n : ℕ) (hn : 1 ≤ n) {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : (1024 : ℝ) ^ n ≤ Fintype.card ι)
    (μ t : ℝ) (hbudget : (t * μ) ^ 2 ≤ 4 * n) (s : ι → ℝ) (hs : ∀ i, |s i| ≤ t * μ)
    (h : ι → ℝ → ℝ) (hm : ∀ i, Measurable (h i)) (hh : ∀ i x, h i x ∈ Set.Icc (0 : ℝ) 1)
    (hdisj : ∑ i, ∫ x, h i x ∂gaussianReal (s i) 1 ≤ 1)
    (L : ι → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hL : ∀ i, δ * (1 - ∫ x, h i x ∂gaussianReal 0 1) ≤ L i) :
    ∃ i, δ / 2 ≤ L i := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM1 : (1024 : ℝ) ≤ (1024 : ℝ) ^ n := by
    calc (1024 : ℝ) = 1024 ^ 1 := by norm_num
      _ ≤ 1024 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hM : 1 < (Fintype.card ι : ℝ) := by linarith
  obtain ⟨i, hi⟩ := fano_private_floor_core μ t s hs h hm hh hdisj L δ hδ hL hM
  refine ⟨i, le_trans ?_ hi⟩
  have hl2 := Real.log_two_gt_d9
  have hlogM : (n : ℝ) * (10 * Real.log 2) ≤ Real.log (Fintype.card ι) := by
    have h1 : Real.log ((1024 : ℝ) ^ n) ≤ Real.log (Fintype.card ι) :=
      Real.log_le_log (by positivity) hcard
    rw [Real.log_pow, show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogpos : 0 < Real.log (Fintype.card ι) := Real.log_pos hM
  have hK : (1 / 2) * μ ^ 2 * t ^ 2 ≤ 2 * n := by nlinarith [hbudget]
  have hfrac : ((1 / 2) * μ ^ 2 * t ^ 2 + Real.log 2) / Real.log (Fintype.card ι) ≤ 1 / 2 := by
    rw [div_le_iff₀ hlogpos]
    nlinarith [hlogM, hK, hl2, hn']
  nlinarith [hfrac, hδ]

theorem min_scale_le (g x : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    min 1 (x / g) ≤ min 1 x / g := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]
    exact min_le_right _ _
  · rw [min_eq_left h]
    calc min 1 (x / g) ≤ 1 := min_le_left _ _
      _ ≤ 1 / g := by rw [le_div_iff₀ hg0]; linarith

/-- The group budget `t* = min(N, √d/(2μ))` (records that must change). -/
def tStar (N μ d : ℝ) : ℝ := min N (Real.sqrt d / (2 * μ))

/-- **Matching minimax rate.** With group budget `t*` and Grassmann separation
`δ ≥ σ·t*/(N g)` (first-order tangent model, cited), some hypothesis has loss
`≥ (σ/2)·min(1, √d/(2Nμg))`, `d = r(p−r) = 16n`: the order `min(1, √(r(p−r))/(Nμg))` of
V7-M10's upper bound. -/
theorem fano_minimax_rate (n : ℕ) (hn : 1 ≤ n) {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : (1024 : ℝ) ^ n ≤ Fintype.card ι)
    (N μ g σ : ℝ) (hN : 0 < N) (hμ : 0 < μ) (hg0 : 0 < g) (hg1 : g ≤ 1) (hσ : 0 ≤ σ)
    (s : ι → ℝ) (hs : ∀ i, |s i| ≤ tStar N μ (16 * n) * μ)
    (h : ι → ℝ → ℝ) (hm : ∀ i, Measurable (h i)) (hh : ∀ i x, h i x ∈ Set.Icc (0 : ℝ) 1)
    (hdisj : ∑ i, ∫ x, h i x ∂gaussianReal (s i) 1 ≤ 1)
    (L : ι → ℝ) (δ : ℝ) (hδ : σ * tStar N μ (16 * n) / (N * g) ≤ δ)
    (hL : ∀ i, δ * (1 - ∫ x, h i x ∂gaussianReal 0 1) ≤ L i) :
    ∃ i, (σ / 2) * min 1 (Real.sqrt (16 * n) / (2 * N * μ * g)) ≤ L i := by
  set D : ℝ := Real.sqrt (16 * n) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hDsq : D ^ 2 = 16 * n := Real.sq_sqrt (by positivity)
  set x : ℝ := D / (2 * N * μ) with hx
  have hx0 : 0 ≤ x := by positivity
  have htx : tStar N μ (16 * n) = N * min 1 x := by
    unfold tStar
    rw [mul_min_of_nonneg _ _ hN.le, mul_one]
    congr 1
    rw [hx]
    field_simp
    exact hD.symm
  have ht0 : 0 ≤ tStar N μ (16 * n) := by rw [htx]; positivity
  have htμ : tStar N μ (16 * n) * μ ≤ D / 2 := by
    calc tStar N μ (16 * n) * μ ≤ D / (2 * μ) * μ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hμ.le
      _ = D / 2 := by field_simp
  have hbudget : (tStar N μ (16 * n) * μ) ^ 2 ≤ 4 * n := by
    have h0 : 0 ≤ tStar N μ (16 * n) * μ := mul_nonneg ht0 hμ.le
    have := pow_le_pow_left₀ h0 htμ 2
    nlinarith [hDsq]
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ
  obtain ⟨i, hi⟩ := fano_private_subspace_floor n hn hcard μ (tStar N μ (16 * n)) hbudget
    s hs h hm hh hdisj L δ hδ0 hL
  refine ⟨i, le_trans ?_ hi⟩
  have hxg : D / (2 * N * μ * g) = x / g := by rw [hx]; field_simp
  rw [hxg]
  have hms := min_scale_le g x hg0 hg1
  have hδ' : σ * min 1 x / g ≤ δ := by
    rw [htx] at hδ
    calc σ * min 1 x / g = σ * (N * min 1 x) / (N * g) := by field_simp
      _ ≤ δ := hδ
  calc σ / 2 * min 1 (x / g) ≤ σ / 2 * (min 1 x / g) :=
        mul_le_mul_of_nonneg_left hms (by positivity)
    _ = (σ * min 1 x / g) / 2 := by ring
    _ ≤ δ / 2 := by linarith

end Floor

/-! ## §5 Private Assouad floor and the `√r` gap -/

section Assouad

/-- Weighted two-point risk (`true` = "declare `Q`"). -/
def risk {α : Type*} [Fintype α] (lam : ℝ) (P Q : α → ℝ) (t : α → Bool) : ℝ :=
  ∑ a, if t a then lam * P a else Q a

/-- The overlap `Σ min(lam·P, Q)`. -/
def overlap {α : Type*} [Fintype α] (lam : ℝ) (P Q : α → ℝ) : ℝ :=
  ∑ a, min (lam * P a) (Q a)

/-- Likelihood-ratio test. -/
def lrTest {α : Type*} (lam : ℝ) (P Q : α → ℝ) (a : α) : Bool :=
  decide (lam * P a ≤ Q a)

theorem lr_attains {α : Type*} [Fintype α] (lam : ℝ) (P Q : α → ℝ) :
    risk lam P Q (lrTest lam P Q) = overlap lam P Q := by
  unfold risk overlap lrTest
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : lam * P a ≤ Q a
  · simp [h]
  · simp [h, min_eq_right (le_of_lt (not_le.mp h))]

/-- Mass of an event. -/
def mass {α : Type*} [Fintype α] (P : α → ℝ) (E : α → Bool) : ℝ :=
  ∑ a, if E a then P a else 0

theorem mass_compl {α : Type*} [Fintype α] (P : α → ℝ) (E : α → Bool) :
    mass P E + mass P (fun a => !E a) = ∑ a, P a := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases h : E a <;> simp [h]

theorem risk_one_eq {α : Type*} [Fintype α] (P Q : α → ℝ) (t : α → Bool) :
    risk 1 P Q t = mass P t + mass Q (fun a => !t a) := by
  unfold risk mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases h : t a <;> simp [h]

/-- Private two-point floor for an `(e, δ)`-DP pair (both directions). -/
theorem dp_floor {α : Type*} [Fintype α] (P Q : α → ℝ) (hP : ∑ a, P a = 1)
    (hQ : ∑ a, Q a = 1) {e δ : ℝ}
    (hPQ : ∀ E, mass Q E ≤ e * mass P E + δ) (hQP : ∀ E, mass P E ≤ e * mass Q E + δ)
    (t : α → Bool) : 2 * (1 - δ) ≤ (1 + e) * risk 1 P Q t := by
  rw [risk_one_eq]
  have h1 := hPQ t
  have h2 := hQP (fun a => !t a)
  have c1 := mass_compl Q t
  have c2 := mass_compl P t
  rw [hQ] at c1
  rw [hP] at c2
  nlinarith

theorem dp_overlap_floor {α : Type*} [Fintype α] (P Q : α → ℝ) (hP : ∑ a, P a = 1)
    (hQ : ∑ a, Q a = 1) {e δ : ℝ} (he : 0 ≤ e) (hPQ : ∀ E, mass Q E ≤ e * mass P E + δ)
    (hQP : ∀ E, mass P E ≤ e * mass Q E + δ) :
    2 * (1 - δ) / (1 + e) ≤ overlap 1 P Q := by
  rw [div_le_iff₀ (by linarith), ← lr_attains]
  nlinarith [dp_floor P Q hP hQ hPQ hQP (lrTest 1 P Q)]

/-- Flip coordinate `j`. -/
def flipBit {d : ℕ} (j : Fin d) (θ : Fin d → Bool) : Fin d → Bool :=
  Function.update θ j (!θ j)

theorem flipBit_at {d : ℕ} (j : Fin d) (θ : Fin d → Bool) : flipBit j θ j = !θ j := by
  simp [flipBit]

theorem flipBit_flipBit {d : ℕ} (j : Fin d) : Function.Involutive (flipBit j) := by
  intro θ
  funext i
  by_cases h : i = j
  · subst h
    simp [flipBit]
  · simp [flipBit, h]

/-- Coordinate error. -/
def coordErr {d : ℕ} {Ω : Type*} [Fintype Ω] (est : Ω → Fin d → Bool)
    (P : (Fin d → Bool) → Ω → ℝ) (j : Fin d) (θ : Fin d → Bool) : ℝ :=
  ∑ ω, if est ω j = θ j then 0 else P θ ω

/-- Real Hamming distance. -/
def ham {d : ℕ} (x y : Fin d → Bool) : ℝ := ∑ j, if x j = y j then 0 else 1

/-- Expected Hamming loss. -/
def hamRisk {d : ℕ} {Ω : Type*} [Fintype Ω] (est : Ω → Fin d → Bool)
    (P : (Fin d → Bool) → Ω → ℝ) (θ : Fin d → Bool) : ℝ :=
  ∑ ω, P θ ω * ham (est ω) θ

theorem hamRisk_eq {d : ℕ} {Ω : Type*} [Fintype Ω] (est : Ω → Fin d → Bool)
    (P : (Fin d → Bool) → Ω → ℝ) (θ : Fin d → Bool) :
    hamRisk est P θ = ∑ j, coordErr est P j θ := by
  unfold hamRisk ham coordErr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp

theorem assouad_coord {d : ℕ} {Ω : Type*} [Fintype Ω] (est : Ω → Fin d → Bool)
    (P : (Fin d → Bool) → Ω → ℝ) (j : Fin d) :
    ∑ θ, overlap 1 (P θ) (P (flipBit j θ)) ≤ 2 * ∑ θ, coordErr est P j θ := by
  have hswap : ∑ θ, coordErr est P j (flipBit j θ) = ∑ θ, coordErr est P j θ :=
    Equiv.sum_comp (Function.Involutive.toPerm (flipBit j) (flipBit_flipBit j))
      (coordErr est P j)
  calc ∑ θ, overlap 1 (P θ) (P (flipBit j θ))
      ≤ ∑ θ, (coordErr est P j θ + coordErr est P j (flipBit j θ)) := by
        refine Finset.sum_le_sum fun θ _ => ?_
        unfold overlap coordErr
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [flipBit_at]
        cases est ω j <;> cases θ j <;> simp
    _ = 2 * ∑ θ, coordErr est P j θ := by
        rw [Finset.sum_add_distrib, hswap, two_mul]

/-- **Assouad (exact pairing form).** -/
theorem assouad {d : ℕ} {Ω : Type*} [Fintype Ω] (est : Ω → Fin d → Bool)
    (P : (Fin d → Bool) → Ω → ℝ) :
    ∑ j, ∑ θ, overlap 1 (P θ) (P (flipBit j θ)) ≤ 2 * ∑ θ, hamRisk est P θ := by
  have h : ∑ θ, hamRisk est P θ = ∑ j, ∑ θ, coordErr est P j θ := by
    simp_rw [hamRisk_eq]
    exact Finset.sum_comm
  rw [h, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => assouad_coord est P j

theorem assouad_exists {d : ℕ} {Ω : Type*} [Fintype Ω] (est : Ω → Fin d → Bool)
    (P : (Fin d → Bool) → Ω → ℝ) (m : ℝ)
    (hm : ∀ j θ, m ≤ overlap 1 (P θ) (P (flipBit j θ))) :
    ∃ θ, (d : ℝ) * m / 2 ≤ hamRisk est P θ := by
  have hsum : ∑ _θ : Fin d → Bool, (d : ℝ) * m / 2 ≤ ∑ θ, hamRisk est P θ := by
    have h1 : ∑ _j : Fin d, ∑ _θ : Fin d → Bool, m ≤
        ∑ j, ∑ θ, overlap 1 (P θ) (P (flipBit j θ)) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun θ _ => hm j θ
    have h2 := assouad est P
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 ⊢
    nlinarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨θ, hθ⟩

/-- **Private Assouad.** If every hypercube edge is an `(e, δ)`-DP pair, then for EVERY
estimator some vertex has expected Hamming loss `≥ d(1 − δ)/(1 + e)`. -/
theorem private_assouad {d : ℕ} {Ω : Type*} [Fintype Ω] (est : Ω → Fin d → Bool)
    (P : (Fin d → Bool) → Ω → ℝ) {e δ : ℝ} (he : 0 ≤ e) (hprob : ∀ θ, ∑ ω, P θ ω = 1)
    (hdp : ∀ (j : Fin d) (θ : Fin d → Bool) (E : Ω → Bool),
      mass (P (flipBit j θ)) E ≤ e * mass (P θ) E + δ) :
    ∃ θ, (d : ℝ) * (1 - δ) / (1 + e) ≤ hamRisk est P θ := by
  have hm : ∀ j θ, 2 * (1 - δ) / (1 + e) ≤ overlap 1 (P θ) (P (flipBit j θ)) := by
    intro j θ
    refine dp_overlap_floor _ _ (hprob θ) (hprob _) he (hdp j θ) ?_
    intro E
    have h := hdp j (flipBit j θ) E
    rwa [flipBit_flipBit j θ] at h
  obtain ⟨θ, hθ⟩ := assouad_exists est P _ hm
  refine ⟨θ, le_of_eq_of_le ?_ hθ⟩
  ring

/-- **Private Assouad floor on `Gr(r,p)` (RMS form).** On the `d = r(p−r)` sign coordinates,
each flipped coordinate costs `4α²` squared Frobenius (`sign_frobenius_sq`, amplitude `α`).
Hence some vertex has `E‖·‖²_F/r ≥ 4α²(p − r)(1 − δ)/(1 + e)` — only `(p−r)`, not `r(p−r)`. -/
theorem private_assouad_floor (r p : ℕ) (hr : 0 < r) {Ω : Type*} [Fintype Ω]
    (est : Ω → Fin (r * (p - r)) → Bool) (P : (Fin (r * (p - r)) → Bool) → Ω → ℝ)
    {e δ : ℝ} (he : 0 ≤ e) (hprob : ∀ θ, ∑ ω, P θ ω = 1)
    (hdp : ∀ (j : Fin (r * (p - r))) (θ : Fin (r * (p - r)) → Bool) (E : Ω → Bool),
      mass (P (flipBit j θ)) E ≤ e * mass (P θ) E + δ) (α : ℝ) :
    ∃ θ, ((r * (p - r) : ℕ) : ℝ) * (1 - δ) / (1 + e) ≤ hamRisk est P θ ∧
      4 * α ^ 2 * ((p - r : ℕ) : ℝ) * (1 - δ) / (1 + e) ≤ 4 * α ^ 2 * hamRisk est P θ / r := by
  obtain ⟨θ, hθ⟩ := private_assouad est P he hprob hdp
  refine ⟨θ, hθ, ?_⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have he' : (0 : ℝ) < 1 + e := by linarith
  rw [le_div_iff₀ hr']
  have hcast : ((r * (p - r) : ℕ) : ℝ) = (r : ℝ) * ((p - r : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hθ
  have := mul_le_mul_of_nonneg_left hθ (by positivity : (0 : ℝ) ≤ 4 * α ^ 2)
  calc 4 * α ^ 2 * ((p - r : ℕ) : ℝ) * (1 - δ) / (1 + e) * r
      = 4 * α ^ 2 * ((r : ℝ) * ((p - r : ℕ) : ℝ) * (1 - δ) / (1 + e)) := by
        field_simp
    _ ≤ 4 * α ^ 2 * hamRisk est P θ := this

/-- Squared RMS rate exponents, in units of `(Nμg)⁻²`: Fano captures `r(p−r)`. -/
def fanoRmsSq (r p : ℕ) : ℕ := r * (p - r)

/-- Assouad's RMS exponent in V7-M10's record model: only `p − r`. -/
def assouadRmsSq (r p : ℕ) : ℕ := p - r

/-- The gap is exactly the rank factor `√r`. -/
theorem rms_gap_exact (r p : ℕ) :
    Real.sqrt (fanoRmsSq r p) = Real.sqrt r * Real.sqrt (assouadRmsSq r p) := by
  unfold fanoRmsSq assouadRmsSq
  push_cast
  exact Real.sqrt_mul (Nat.cast_nonneg _) _

/-- A strict gap occurs exactly from rank `2` on (for `r < p`). -/
theorem gap_iff_rank_ge_two (r p : ℕ) (h : r < p) :
    assouadRmsSq r p < fanoRmsSq r p ↔ 2 ≤ r := by
  unfold fanoRmsSq assouadRmsSq
  have hp : 0 < p - r := Nat.sub_pos_of_lt h
  constructor
  · intro hlt
    by_contra hr
    push Not at hr
    interval_cases r <;> simp at hlt
  · intro hr
    calc p - r = 1 * (p - r) := (one_mul _).symm
      _ < r * (p - r) := Nat.mul_lt_mul_of_pos_right (by omega) hp

/-- **Obstruction (rank 1): no gap.** For `r = 1` Assouad already matches Fano, so the
`√r` loss is exactly the rank factor and needs `r ≥ 2`. -/
theorem rank_one_no_gap (p : ℕ) : fanoRmsSq 1 p = assouadRmsSq 1 p := by
  simp [fanoRmsSq, assouadRmsSq]

/-- **Witness (`√r` gap).** For `(r, p) = (4, 12)`: Fano `r(p−r) = 32`, Assouad `p − r = 8`,
so Fano's RMS floor is exactly `2 = √4` times Assouad's. -/
theorem assouad_sqrt_r_gap_witness :
    fanoRmsSq 4 12 = 32 ∧ assouadRmsSq 4 12 = 8 ∧ assouadRmsSq 4 12 < fanoRmsSq 4 12 ∧
      Real.sqrt (fanoRmsSq 4 12) = 2 * Real.sqrt (assouadRmsSq 4 12) := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  rw [rms_gap_exact]
  congr 1
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

end Assouad

/-! ## §6 Rate sandwich: `rp` versus `r(p−r)` -/

/-- **Rate sandwich.** (i) For `2r ≤ p`, V7-M10's exponent `rp` and the Grassmann dimension
`r(p−r)` agree within `2`; (ii) with the complement `Gr(r,p) ≅ Gr(p−r,p)`, the exponent
`min(r, p−r)·p` agrees with `r(p−r)` within `2` for EVERY `r ≤ p`. -/
theorem rp_vs_complement_rate_sandwich (r p : ℕ) (h : r ≤ p) :
    (2 * r ≤ p → r * (p - r) ≤ r * p ∧ r * p ≤ 2 * (r * (p - r))) ∧
      r * (p - r) ≤ min r (p - r) * p ∧ min r (p - r) * p ≤ 2 * (r * (p - r)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  refine ⟨fun h2 => ⟨Nat.mul_le_mul_left r (Nat.le_add_left k r), ?_⟩, ?_, ?_⟩
  · have hrk : r ≤ k := by omega
    nlinarith [Nat.mul_le_mul_left r hrk]
  · rcases le_total r k with hrk | hkr
    · rw [min_eq_left hrk]
      exact Nat.mul_le_mul_left r (Nat.le_add_left k r)
    · rw [min_eq_right hkr, mul_comm r k]
      exact Nat.mul_le_mul_left k (Nat.le_add_right r k)
  · rcases le_total r k with hrk | hkr
    · rw [min_eq_left hrk]
      nlinarith [Nat.mul_le_mul_left r hrk]
    · rw [min_eq_right hkr]
      nlinarith [Nat.mul_le_mul_left k hkr]

/-- **Converse.** Without `2r ≤ p` (or the complement) no constant `K` gives
`rp ≤ K·r(p−r)`. -/
theorem uncomplemented_gap_unbounded (K : ℕ) :
    ∃ r p : ℕ, r ≤ p ∧ K * (r * (p - r)) < r * p := by
  refine ⟨K + 1, K + 2, by omega, ?_⟩
  have : K + 2 - (K + 1) = 1 := by omega
  rw [this]
  nlinarith

/-! ## §7 Concrete witnesses and countermodels -/

/-- **Witness (Gaussian group-KL budget, exact).** At `μ = 1/4`, group `t = 2`, shift
`s = tμ = 1/2`: `KL(N(0,1)‖N(1/2,1)) = 1/8 = (1/2)·μ²·t²`. -/
theorem witness_gaussian_kl_budget :
    ∫ x, llr (1 / 2) x ∂gaussianReal 0 1 = 1 / 8 ∧
      (1 / 2 : ℝ) * (1 / 4) ^ 2 * 2 ^ 2 = 1 / 8 := by
  refine ⟨?_, by norm_num⟩
  rw [gaussian_kl_shift]
  norm_num

/-- **Witness (packing at `(r, p) = (4, 20)`, `d = r(p−r) = 64`).** At least `2^40` sign
matrices, pairwise Hamming distance `≥ 4`, pairwise tangent-Frobenius `‖ηS−ηS'‖²_F ≥ 16η²`. -/
theorem witness_packing_d64 :
    4 * (20 - 4) = 16 * 4 ∧
      ∃ C : Finset (Fin (16 * 4) → Bool), Separated 4 C ∧ (2 : ℝ) ^ 40 ≤ C.card ∧
        ∀ η : ℝ, ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
          16 * η ^ 2 ≤ ∑ j, (η * sgn (a j) - η * sgn (b j)) ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  obtain ⟨C, hs, hc, hf⟩ := grassmann_sign_packing 4 (by norm_num)
  refine ⟨C, hs, by norm_num at hc ⊢; linarith, fun η a ha b hb hab => ?_⟩
  have := hf η a ha b hb hab
  norm_num at this
  linarith

/-- **Witness (rate cell).** `d = 64`, `N = 1000`, `μ = 1/2`: `t* = 8` records and the
floor factor `min(1, √d/(2Nμ)) = 1/125`. -/
theorem witness_rate_cell :
    tStar 1000 (1 / 2) (16 * 4) = 8 ∧
      min (1 : ℝ) (Real.sqrt (16 * 4) / (2 * 1000 * (1 / 2) * 1)) = 1 / 125 := by
  have h8 : Real.sqrt (16 * 4) = 8 := by
    rw [show (16 * 4 : ℝ) = 8 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨?_, ?_⟩
  · unfold tStar
    rw [h8]
    norm_num
  · rw [h8]
    norm_num

/-- **Non-vacuity witness.** The premises of `fano_private_subspace_floor` are jointly
satisfiable: `M = 1024` hypotheses (`n = 1`, `d = 16`), group budget `tμ = 2` with every shift at
the budget edge `s i = 2`, and the blind decoder `h i ≡ 1/1024` (disjoint cells, total mass 1). -/
theorem witness_floor_premises_realizable (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ _i : Fin 1024, δ / 2 ≤ δ * (1 - ∫ _x, (1 / 1024 : ℝ) ∂gaussianReal 0 1) := by
  refine fano_private_subspace_floor 1 le_rfl (ι := Fin 1024) (by simp) 1 2 (by norm_num)
    (fun _ => 2) (fun _ => by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num)
    (fun _ _ => 1 / 1024) (fun _ => measurable_const)
    (fun _ _ => ⟨by norm_num, by norm_num⟩) ?_
    (fun _ => δ * (1 - ∫ _x, (1 / 1024 : ℝ) ∂gaussianReal 0 1)) δ hδ (fun _ => le_rfl)
  simp

def rrP : Fin 2 → ℝ := ![3 / 4, 1 / 4]
def rrQ : Fin 2 → ℝ := ![1 / 4, 3 / 4]

theorem mass_le_of_pointwise {α : Type*} [Fintype α] (P Q : α → ℝ) {e : ℝ}
    (h : ∀ a, Q a ≤ e * P a) (E : α → Bool) : mass Q E ≤ e * mass P E + 0 := by
  unfold mass
  rw [add_zero, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs
  · exact h a
  · simp

/-- **Witness (Assouad edge floor attained).** Randomized response at `e^ε = 3` is
`(3, 0)`-DP both ways and its optimal two-point risk equals the floor `2/(1+3) = 1/2`. -/
theorem witness_rr_floor_attained :
    (∀ E, mass rrQ E ≤ 3 * mass rrP E + 0) ∧ (∀ E, mass rrP E ≤ 3 * mass rrQ E + 0) ∧
      overlap 1 rrP rrQ = 1 / 2 ∧ 2 * (1 - (0 : ℝ)) / (1 + 3) = 1 / 2 := by
  refine ⟨mass_le_of_pointwise _ _ ?_, mass_le_of_pointwise _ _ ?_, ?_, by norm_num⟩
  · intro a
    fin_cases a <;> norm_num [rrP, rrQ]
  · intro a
    fin_cases a <;> norm_num [rrP, rrQ]
  · norm_num [overlap, rrP, rrQ, Fin.sum_univ_two, min_def]

def sepP : Fin 2 → ℝ := ![1, 0]
def sepQ : Fin 2 → ℝ := ![0, 1]

/-- **Countermodel (the DP hypothesis is necessary for the Assouad edge floor).** -/
theorem dp_hypothesis_necessary :
    overlap 1 sepP sepQ = 0 ∧
      ∀ e δ : ℝ, 0 ≤ e → δ < 1 → overlap 1 sepP sepQ < 2 * (1 - δ) / (1 + e) := by
  have h0 : overlap 1 sepP sepQ = 0 := by
    norm_num [overlap, sepP, sepQ, Fin.sum_univ_two]
  refine ⟨h0, fun e δ he hδ => ?_⟩
  rw [h0]
  apply div_pos <;> linarith

/-- **Countermodel (disjoint decoding cells are necessary in Fano).** If the reference law
puts full mass on every cell (`b_i = 1`, so `Σ b_i = 8 > 1`), the binary-KL budget is `0`
yet every hypothesis is decoded perfectly: Fano's conclusion fails at `K = 0`. -/
theorem disjoint_cells_necessary :
    (∀ _i : Fin 8, bkl 1 1 = 0) ∧ (1 : ℝ) < ∑ _i : Fin 8, (1 : ℝ) ∧
      ¬ ∃ _i : Fin 8, (1 : ℝ) * Real.log (Fintype.card (Fin 8)) ≤ 0 + Real.log 2 := by
  have h : Real.log 2 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨fun _ => by norm_num [bkl], by norm_num, ?_⟩
  rintro ⟨_, hi⟩
  simp only [Fintype.card_fin, Nat.cast_ofNat, one_mul, zero_add] at hi
  linarith

end V8M19

#print axioms V8M19.gaussian_kl_shift
#print axioms V8M19.gaussian_kl_postprocess
#print axioms V8M19.gdp_group_kl_contraction
#print axioms V8M19.binary_kl_contraction
#print axioms V8M19.fano_private_floor_core
#print axioms V8M19.grassmann_sign_packing
#print axioms V8M19.fano_private_subspace_floor
#print axioms V8M19.fano_minimax_rate
#print axioms V8M19.private_assouad_floor
#print axioms V8M19.rp_vs_complement_rate_sandwich
#print axioms V8M19.assouad_sqrt_r_gap_witness
#print axioms V8M19.uncomplemented_gap_unbounded
#print axioms V8M19.disjoint_cells_necessary
#print axioms V8M19.dp_hypothesis_necessary
#print axioms V8M19.witness_packing_d64
#print axioms V8M19.witness_gaussian_kl_budget
#print axioms V8M19.witness_rate_cell
#print axioms V8M19.witness_rr_floor_attained
#print axioms V8M19.decode_error_loss
#print axioms V8M19.witness_floor_premises_realizable
