import Mathlib

/-!
# V5-M08 — Constant-Free Softmax Readout Trust-Region Router

Lean 4.36.0 + Mathlib. Zero `sorry`, zero custom `axiom`, zero `native_decide`,
zero `implemented_by`; compiled with `-DwarningAsError=true`.

Stage-1 inheritance: V5-C02 (`JubileeV5.C02.trust_region_strict_descent`, Theorem A2) proves strict
descent for ANY loss `ℓ` under the abstract upper-quadratic-model hypothesis
`hmodel : ℓ (θ₀ + d) ≤ ℓ θ₀ + quadModel g B d` and left `hmodel` unproved ("the analytic step is
NOT formalized"). This file discharges `hmodel` for the softmax cross-entropy READOUT (the live
K-C2 setting: LM-head adapters are additive in logit space) with the constant-free matrix
`B = ½ I`, for every adapter set `S` and every family of logit shifts `Δ`.

The C02 scout file is not an importable module, so Part 0 re-declares its six DEFINITIONS with
identical bodies (`dot`, `mv`, `bil`, `vsum`, `quadModel`, `relief`). No C02 theorem is restated.

* Part I   — `diag(p) − p pᵀ ⪯ ½ I`, PSD lower bound, attainment at `p = (½, ½)`, and `½` is the
             LEAST valid constant (`half_isLeast_hessConst`).
* Part II  — scalar second-derivative-to-quadratic-model lemma; `LSE(z+d) ≤ LSE z + ⟨p,d⟩ + ¼‖d‖²`;
             `hmodel` discharged (`readout_hmodel_discharged`); exact constant-free Gram
             certificate `Cⱼₖ = ½⟨Δⱼ, Δₖ⟩` (`readout_certificate_strict_descent`, `…_nonincrease`).
* Part III — label-free self-consistency: if the certificate holds for the router's own pseudo-label
             `ŷ` and the anchor gives `ŷ` probability `> ½`, the composed prediction is still `ŷ`.
* Part IV  — witnesses: a non-degenerate 3-class / 2-adapter instance satisfying every hypothesis
             (`realizability_witness`); a 4-adapter CE countermodel where every adapter has positive
             first-order relief, each singleton is certified, the 4-set is refused and the TRUE loss
             goes UP (`composition_flip_witness`); and the function-level refutation of `B = (2/5) I`
             (`uqm_two_fifths_refuted`).
-/

set_option autoImplicit false

noncomputable section

namespace JubileeV5.M08

open scoped BigOperators
open Finset

/-! ## Part 0 — V5-C02 interface (definitions only) -/

/-- Euclidean dot product on `Fin n → ℝ` (same body as `JubileeV5.C02.dot`). -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

/-- Matrix-vector product `B v` (same body as `JubileeV5.C02.mv`). -/
def mv {n : ℕ} (B : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, B i j * v j

/-- Bilinear curvature form `uᵀ B v` (same body as `JubileeV5.C02.bil`). -/
def bil {n : ℕ} (B : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) : ℝ := dot u (mv B v)

/-- Composed adapter direction `∑_{k ∈ S} Δₖ` (same body as `JubileeV5.C02.vsum`). -/
def vsum {n : ℕ} (S : Finset ℕ) (Δ : ℕ → Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ k ∈ S, Δ k i

/-- Second-order model `⟨g, d⟩ + ½ dᵀ B d` (same body as `JubileeV5.C02.quadModel`). -/
def quadModel {n : ℕ} (g : Fin n → ℝ) (B : Fin n → Fin n → ℝ) (d : Fin n → ℝ) : ℝ :=
  dot g d + bil B d d / 2

/-- First-order relief `rₖ = −⟨g, Δₖ⟩` (same body as `JubileeV5.C02.relief`). -/
def relief {n : ℕ} (g : Fin n → ℝ) (Δ : ℕ → Fin n → ℝ) (k : ℕ) : ℝ := -dot g (Δ k)

/-! ## Part I — `diag(p) − p pᵀ ⪯ ½ I` -/

/-- Softmax Jacobian = cross-entropy logit Hessian `diag(p) − p pᵀ`. -/
def softmaxHess {n : ℕ} (p : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => (if i = j then p i else 0) - p i * p j

/-- Scaled identity `c • I`. -/
def scaledId {n : ℕ} (c : ℝ) : Fin n → Fin n → ℝ := fun i j => if i = j then c else 0

theorem bil_scaledId {n : ℕ} (c : ℝ) (u v : Fin n → ℝ) : bil (scaledId c) u v = c * dot u v := by
  unfold bil mv dot scaledId
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The Hessian quadratic form is the `p`-variance of `v`. -/
theorem bil_softmaxHess {n : ℕ} (p v : Fin n → ℝ) :
    bil (softmaxHess p) v v = ∑ i, p i * v i ^ 2 - (∑ i, p i * v i) ^ 2 := by
  have hrow : ∀ i, mv (softmaxHess p) v i = p i * v i - p i * ∑ j, p j * v j := by
    intro i
    unfold mv softmaxHess
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  unfold bil dot
  simp only [hrow]
  calc ∑ i, v i * (p i * v i - p i * ∑ j, p j * v j)
      = ∑ i, (p i * v i ^ 2 - (∑ j, p j * v j) * (p i * v i)) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i, p i * v i ^ 2 - (∑ j, p j * v j) * ∑ i, p i * v i := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ i, p i * v i ^ 2 - (∑ i, p i * v i) ^ 2 := by ring

/-- Pair-difference identity for an unnormalized weight vector `w`. -/
theorem sum_sq_diff_eq {n : ℕ} (w v : Fin n → ℝ) :
    ∑ i, ∑ j, w i * w j * (v i - v j) ^ 2 =
      2 * ((∑ i, w i) * (∑ i, w i * v i ^ 2) - (∑ i, w i * v i) ^ 2) := by
  have h : ∀ i j, w i * w j * (v i - v j) ^ 2 =
      (w i * v i ^ 2) * w j + w i * (w j * v j ^ 2) - (2 * (w i * v i)) * (w j * v j) := by
    intro i j; ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- **Weighted variance bound (homogeneous form).** For nonnegative weights `w` with total `W`:
`W ∑ wᵢvᵢ² − (∑ wᵢvᵢ)² ≤ ½ W² ‖v‖²`. Proof: `2·Var = ∑ᵢ∑ⱼ wᵢwⱼ(vᵢ−vⱼ)² ≤ 4∑ᵢ wᵢ(W−wᵢ)vᵢ² ≤ W²‖v‖²`. -/
theorem weighted_variance_le_half {n : ℕ} (w v : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i) * (∑ i, w i * v i ^ 2) - (∑ i, w i * v i) ^ 2 ≤
      (1 / 2) * (∑ i, w i) ^ 2 * ∑ i, v i ^ 2 := by
  have hterm : ∀ i j, w i * w j * (v i - v j) ^ 2 ≤
      2 * (w i * w j) * (v i ^ 2 + v j ^ 2) -
        (if i = j then 4 * (w i ^ 2 * v i ^ 2) else 0) := by
    intro i j
    split_ifs with hij
    · subst hij
      have hz : w i * w i * (v i - v i) ^ 2 =
          2 * (w i * w i) * (v i ^ 2 + v i ^ 2) - 4 * (w i ^ 2 * v i ^ 2) := by ring
      exact le_of_eq hz
    · nlinarith [mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg (v i + v j))]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hterm i j))
  have hinner : ∀ i, ∑ j, (2 * (w i * w j) * (v i ^ 2 + v j ^ 2) -
        (if i = j then 4 * (w i ^ 2 * v i ^ 2) else 0)) =
      2 * (w i * v i ^ 2) * (∑ j, w j) + 2 * w i * (∑ j, w j * v j ^ 2) -
        4 * (w i ^ 2 * v i ^ 2) := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hR : ∑ i, ∑ j, (2 * (w i * w j) * (v i ^ 2 + v j ^ 2) -
        (if i = j then 4 * (w i ^ 2 * v i ^ 2) else 0)) =
      4 * ((∑ j, w j) * (∑ i, w i * v i ^ 2) - ∑ i, w i ^ 2 * v i ^ 2) := by
    rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hAM : (∑ j, w j) * (∑ i, w i * v i ^ 2) - ∑ i, w i ^ 2 * v i ^ 2 ≤
      (∑ j, w j) ^ 2 / 4 * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_nonneg (sq_nonneg ((∑ j, w j) - 2 * w i)) (sq_nonneg (v i))]
  rw [sum_sq_diff_eq, hR] at hsum
  linarith

/-- **`diag(p) − p pᵀ ⪰ 0`** for every probability vector. -/
theorem softmaxHess_nonneg {n : ℕ} (p v : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : 0 ≤ bil (softmaxHess p) v v := by
  rw [bil_softmaxHess]
  have h := sum_sq_diff_eq p v
  rw [hs] at h
  have hnn : 0 ≤ ∑ i, ∑ j, p i * p j * (v i - v j) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)))
  linarith

/-- **THEOREM M08-1 (`diag(p) − p pᵀ ⪯ ½ I`).** For every probability vector `p` and every `v`:
`vᵀ (diag(p) − p pᵀ) v ≤ ½ ‖v‖²`. -/
theorem softmaxHess_le_half {n : ℕ} (p v : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : bil (softmaxHess p) v v ≤ (1 / 2) * dot v v := by
  rw [bil_softmaxHess]
  have h := weighted_variance_le_half p v hp
  rw [hs] at h
  have hdd : dot v v = ∑ i, v i ^ 2 := by
    unfold dot
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hdd]
  linarith

/-- Loewner sandwich `0 ⪯ diag(p) − p pᵀ ⪯ ½ I` as quadratic forms. -/
theorem softmaxHess_loewner {n : ℕ} (p v : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    0 ≤ bil (softmaxHess p) v v ∧ bil (softmaxHess p) v v ≤ bil (scaledId (1 / 2)) v v := by
  refine ⟨softmaxHess_nonneg p v hp hs, ?_⟩
  rw [bil_scaledId]
  exact softmaxHess_le_half p v hp hs

/-- The sharpness point `p = (½, ½)`. -/
def pHalf : Fin 2 → ℝ := fun _ => 1 / 2

/-- The sharpness direction `v = (1, −1)`. -/
def vAlt : Fin 2 → ℝ := ![1, -1]

/-- **Sharpness witness.** At `p = (½, ½)`, `v = (1, −1)`: `vᵀ(diag p − p pᵀ)v = 1 = ½ ‖v‖²`. -/
theorem softmaxHess_half_attained :
    bil (softmaxHess pHalf) vAlt vAlt = 1 ∧ dot vAlt vAlt = 2 ∧
      bil (softmaxHess pHalf) vAlt vAlt = (1 / 2) * dot vAlt vAlt := by
  have h1 : bil (softmaxHess pHalf) vAlt vAlt = 1 := by
    rw [bil_softmaxHess]
    simp [pHalf, vAlt, Fin.sum_univ_two]
    norm_num
  have h2 : dot vAlt vAlt = 2 := by
    simp [dot, vAlt, Fin.sum_univ_two]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- `c` is a valid uniform Loewner constant for every softmax Hessian in every dimension. -/
def HessConst (c : ℝ) : Prop :=
  ∀ (n : ℕ) (p v : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    bil (softmaxHess p) v v ≤ c * dot v v

/-- **THEOREM M08-2 (`½` is the least constant).** -/
theorem half_isLeast_hessConst : IsLeast {c : ℝ | HessConst c} (1 / 2) := by
  refine ⟨fun n p v hp hs => softmaxHess_le_half p v hp hs, ?_⟩
  intro c hc
  have hp : ∀ i, 0 ≤ pHalf i := fun _ => by norm_num [pHalf]
  have hs : ∑ i, pHalf i = 1 := by norm_num [pHalf, Fin.sum_univ_two]
  have h := hc 2 pHalf vAlt hp hs
  obtain ⟨h1, h2, _⟩ := softmaxHess_half_attained
  rw [h1, h2] at h
  linarith

/-! ## Part II — Discharging `hmodel` for the softmax cross-entropy readout -/

/-- Softmax. -/
def softmax {n : ℕ} (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.exp (z i) / ∑ j, Real.exp (z j)

/-- Log-sum-exp. -/
def lse {n : ℕ} (z : Fin n → ℝ) : ℝ := Real.log (∑ i, Real.exp (z i))

/-- Readout cross-entropy of logits `z` at label `y`. -/
def ce {n : ℕ} (z : Fin n → ℝ) (y : Fin n) : ℝ := lse z - z y

/-- Logit gradient of the cross-entropy, `softmax z − e_y`. -/
def ceGrad {n : ℕ} (z : Fin n → ℝ) (y : Fin n) : Fin n → ℝ :=
  fun i => softmax z i - if i = y then 1 else 0

theorem sum_exp_pos {n : ℕ} [NeZero n] (z : Fin n → ℝ) : 0 < ∑ i, Real.exp (z i) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem softmax_pos {n : ℕ} [NeZero n] (z : Fin n → ℝ) (i : Fin n) : 0 < softmax z i :=
  div_pos (Real.exp_pos _) (sum_exp_pos z)

theorem softmax_sum_one {n : ℕ} [NeZero n] (z : Fin n → ℝ) : ∑ i, softmax z i = 1 := by
  unfold softmax
  rw [← Finset.sum_div, div_self (ne_of_gt (sum_exp_pos z))]

/-- **Scalar second-derivative lemma.** If `A' = d₁`, `d₁' = d₂` and `d₂ ≤ c` everywhere, then
`A 1 ≤ A 0 + d₁ 0 + c/2`. -/
theorem upper_quadratic_of_second_deriv_le (A d1 d2 : ℝ → ℝ) (c : ℝ)
    (hA : ∀ t, HasDerivAt A (d1 t) t) (hd1 : ∀ t, HasDerivAt d1 (d2 t) t)
    (hle : ∀ t, d2 t ≤ c) : A 1 ≤ A 0 + d1 0 + c / 2 := by
  let h : ℝ → ℝ := fun t => (c / 2) * t ^ 2 - (A t - A 0 - t * d1 0)
  let h' : ℝ → ℝ := fun t => c * t - (d1 t - d1 0)
  have hDerivH : ∀ t, HasDerivAt h (h' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => (c / 2) * s ^ 2) (c * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul (c / 2)
      convert hp using 1
      ring
    have h2 : HasDerivAt (fun s => A s - A 0 - s * d1 0) (d1 t - d1 0) t := by
      have hlin : HasDerivAt (fun s => s * d1 0) (d1 0) t := by
        simpa using (hasDerivAt_id t).mul_const (d1 0)
      exact ((hA t).sub_const (A 0)).sub hlin
    exact h1.sub h2
  have hDerivH' : ∀ t, HasDerivAt h' (c - d2 t) t := by
    intro t
    have h1 : HasDerivAt (fun s => c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact h1.sub ((hd1 t).sub_const (d1 0))
  have hh'Nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ h' t := by
    intro t ht
    have hMono : MonotoneOn h' (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hDerivH' y).continuousAt.continuousWithinAt)
        (fun y _ => (hDerivH' y).differentiableAt.differentiableWithinAt)
        (fun y _ => by rw [(hDerivH' y).deriv]; linarith [hle y])
    have h0 : h' 0 = 0 := by simp [h']
    simpa [h0] using hMono (Set.mem_Ici.mpr (le_refl 0)) ht ht
  have hMonoH : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hDerivH y).continuousAt.continuousWithinAt)
      (fun y _ => (hDerivH y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hDerivH y).deriv]
        exact hh'Nonneg y (Set.mem_Ici.mpr (le_of_lt (by simpa [interior_Ici] using hy))))
  have hh0 : h 0 = 0 := by simp [h]
  have hh1 : 0 ≤ h 1 := by
    have h1 := hMonoH (Set.mem_Ici.mpr (le_refl 0))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  simp only [h] at hh1
  linarith

/-- **THEOREM M08-3 (LSE upper quadratic model, constant-free).** For all logits `z` and all
shifts `d`: `LSE(z + d) ≤ LSE(z) + ⟨softmax z, d⟩ + ¼ ‖d‖²`. The directional second derivative of
`t ↦ LSE(z + t d)` is `dᵀ(diag q_t − q_t q_tᵀ)d` (`q_t = softmax(z + t d)`), bounded by M08-1. -/
theorem lse_upper_quadratic {n : ℕ} [NeZero n] (z d : Fin n → ℝ) :
    lse (fun i => z i + d i) ≤ lse z + dot (softmax z) d + (1 / 4) * dot d d := by
  have hZpos : ∀ t : ℝ, 0 < ∑ v, Real.exp (z v + t * d v) := fun t =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hlin : ∀ (v : Fin n) (t : ℝ), HasDerivAt (fun s => z v + s * d v) (d v) t := by
    intro v t
    have h1 : HasDerivAt (fun s => s * d v) (1 * d v) t := (hasDerivAt_id t).mul_const (d v)
    rw [one_mul] at h1
    exact h1.const_add (z v)
  have hDerivZ : ∀ t, HasDerivAt (fun s => ∑ v, Real.exp (z v + s * d v))
      (∑ v, d v * Real.exp (z v + t * d v)) t := by
    intro t
    have hterm : ∀ v : Fin n, HasDerivAt (fun s => Real.exp (z v + s * d v))
        (d v * Real.exp (z v + t * d v)) t :=
      fun v => ((hlin v t).exp).congr_deriv (mul_comm _ _)
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun v _ => hterm v)
  have hDerivN : ∀ t, HasDerivAt (fun s => ∑ v, d v * Real.exp (z v + s * d v))
      (∑ v, d v ^ 2 * Real.exp (z v + t * d v)) t := by
    intro t
    have hterm : ∀ v : Fin n, HasDerivAt (fun s => d v * Real.exp (z v + s * d v))
        (d v ^ 2 * Real.exp (z v + t * d v)) t := by
      intro v
      have he := ((hlin v t).exp).const_mul (d v)
      exact he.congr_deriv (by ring)
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun v _ => hterm v)
  have hA : ∀ t, HasDerivAt (fun s => Real.log (∑ v, Real.exp (z v + s * d v)))
      ((∑ v, d v * Real.exp (z v + t * d v)) / ∑ v, Real.exp (z v + t * d v)) t :=
    fun t => (hDerivZ t).log (ne_of_gt (hZpos t))
  have hd1 : ∀ t, HasDerivAt
      (fun s => (∑ v, d v * Real.exp (z v + s * d v)) / ∑ v, Real.exp (z v + s * d v))
      ((∑ v, d v ^ 2 * Real.exp (z v + t * d v)) / (∑ v, Real.exp (z v + t * d v)) -
        ((∑ v, d v * Real.exp (z v + t * d v)) / ∑ v, Real.exp (z v + t * d v)) ^ 2) t := by
    intro t
    have hQ := (hDerivN t).div (hDerivZ t) (ne_of_gt (hZpos t))
    refine hQ.congr_deriv ?_
    have hZ := ne_of_gt (hZpos t)
    set A2 := ∑ v, d v ^ 2 * Real.exp (z v + t * d v)
    set B1 := ∑ v, d v * Real.exp (z v + t * d v)
    set Z0 := ∑ v, Real.exp (z v + t * d v)
    field_simp
  have hle : ∀ t, (∑ v, d v ^ 2 * Real.exp (z v + t * d v)) / (∑ v, Real.exp (z v + t * d v)) -
        ((∑ v, d v * Real.exp (z v + t * d v)) / ∑ v, Real.exp (z v + t * d v)) ^ 2 ≤
      (1 / 2) * ∑ v, d v ^ 2 := by
    intro t
    have hw : ∀ v, 0 ≤ Real.exp (z v + t * d v) := fun v => le_of_lt (Real.exp_pos _)
    have hvar := weighted_variance_le_half (fun v => Real.exp (z v + t * d v)) d hw
    have hP : ∑ v, Real.exp (z v + t * d v) * d v ^ 2 = ∑ v, d v ^ 2 * Real.exp (z v + t * d v) :=
      Finset.sum_congr rfl (fun v _ => mul_comm _ _)
    have hQ : ∑ v, Real.exp (z v + t * d v) * d v = ∑ v, d v * Real.exp (z v + t * d v) :=
      Finset.sum_congr rfl (fun v _ => mul_comm _ _)
    rw [hP, hQ] at hvar
    have hZ := hZpos t
    rw [div_pow, div_sub_div _ _ (ne_of_gt hZ) (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [hvar, hZ]
  have key := upper_quadratic_of_second_deriv_le _ _ _ _ hA hd1 hle
  simp only [one_mul, zero_mul, add_zero] at key
  have hd10 : (∑ v, d v * Real.exp (z v)) / (∑ v, Real.exp (z v)) = dot (softmax z) d := by
    unfold dot softmax
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  have hdd : ∑ v, d v ^ 2 = dot d d := by
    unfold dot
    exact Finset.sum_congr rfl (fun v _ => by ring)
  simp only [lse]
  rw [← hd10, ← hdd]
  linarith

theorem dot_ceGrad {n : ℕ} (z d : Fin n → ℝ) (y : Fin n) :
    dot (ceGrad z y) d = dot (softmax z) d - d y := by
  unfold dot ceGrad
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **THEOREM M08-4 (cross-entropy upper quadratic model with `B = ½ I`).** -/
theorem ce_hmodel {n : ℕ} [NeZero n] (z d : Fin n → ℝ) (y : Fin n) :
    ce (fun i => z i + d i) y ≤ ce z y + quadModel (ceGrad z y) (scaledId (1 / 2)) d := by
  have h := lse_upper_quadratic z d
  unfold ce quadModel
  rw [bil_scaledId, dot_ceGrad]
  linarith

/-- **THEOREM M08-5 (`hmodel` of V5-C02 A2 DISCHARGED for readout compositions).** For every
base logit vector `z₀`, every label `y`, every adapter set `S` and every family of logit shifts
`Δ`, the C02 hypothesis
`hmodel : ℓ (fun i => θ0 i + vsum S Δ i) ≤ ℓ θ0 + quadModel g B (vsum S Δ)`
holds with `ℓ := (ce · y)`, `θ0 := z₀`, `g := ceGrad z₀ y`, `B := scaledId (1/2)`. -/
theorem readout_hmodel_discharged {n : ℕ} [NeZero n] (z0 : Fin n → ℝ) (y : Fin n)
    (S : Finset ℕ) (Δ : ℕ → Fin n → ℝ) :
    ce (fun i => z0 i + vsum S Δ i) y ≤
      ce z0 y + quadModel (ceGrad z0 y) (scaledId (1 / 2)) (vsum S Δ) :=
  ce_hmodel z0 (vsum S Δ) y

/-- Constant-free pairwise Gram `Cⱼₖ = ½ ⟨Δⱼ, Δₖ⟩` in logit space. -/
def gram {n : ℕ} (Δ : ℕ → Fin n → ℝ) (j k : ℕ) : ℝ := (1 / 2) * dot (Δ j) (Δ k)

/-- C02's `hcross` holds with EQUALITY for `B = ½ I` and `M := gram`: no unknown constant. -/
theorem readout_cross_curvature_exact {n : ℕ} (Δ : ℕ → Fin n → ℝ) (j k : ℕ) :
    bil (scaledId (1 / 2)) (Δ j) (Δ k) = gram Δ j k := by
  rw [bil_scaledId]
  rfl

theorem dot_vsum_vsum {n : ℕ} (S : Finset ℕ) (Δ : ℕ → Fin n → ℝ) :
    dot (vsum S Δ) (vsum S Δ) = ∑ j ∈ S, ∑ k ∈ S, dot (Δ j) (Δ k) := by
  unfold dot vsum
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]

/-- The `B = ½ I` model in Gram/relief coordinates:
`quadModel g (½I) (∑Δ) = ½ ∑ⱼ∑ₖ Cⱼₖ − ∑ₖ rₖ`. -/
theorem quadModel_half_gram {n : ℕ} (g : Fin n → ℝ) (S : Finset ℕ) (Δ : ℕ → Fin n → ℝ) :
    quadModel g (scaledId (1 / 2)) (vsum S Δ) =
      (1 / 2) * ∑ j ∈ S, ∑ k ∈ S, gram Δ j k - ∑ k ∈ S, relief g Δ k := by
  have hlin : dot g (vsum S Δ) = ∑ k ∈ S, dot g (Δ k) := by
    unfold dot vsum
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  unfold quadModel
  rw [bil_scaledId, dot_vsum_vsum, hlin]
  unfold gram relief
  rw [Finset.sum_neg_distrib]
  simp only [← Finset.mul_sum]
  ring

/-- **THEOREM M08-6 (constant-free readout trust-region certificate, strict).**
If `∑ⱼ∑ₖ ½⟨Δⱼ, Δₖ⟩ < 2 ∑ₖ rₖ` then the composed readout strictly lowers the TRUE softmax
cross-entropy. Every quantity is computable from the logit shifts alone. -/
theorem readout_certificate_strict_descent {n : ℕ} [NeZero n] (z0 : Fin n → ℝ) (y : Fin n)
    (S : Finset ℕ) (Δ : ℕ → Fin n → ℝ)
    (hcert : ∑ j ∈ S, ∑ k ∈ S, gram Δ j k < 2 * ∑ k ∈ S, relief (ceGrad z0 y) Δ k) :
    ce (fun i => z0 i + vsum S Δ i) y < ce z0 y := by
  have h := readout_hmodel_discharged z0 y S Δ
  rw [quadModel_half_gram] at h
  linarith

/-- **THEOREM M08-7 (non-strict certificate).** `≤` in the certificate gives non-increase. -/
theorem readout_certificate_nonincrease {n : ℕ} [NeZero n] (z0 : Fin n → ℝ) (y : Fin n)
    (S : Finset ℕ) (Δ : ℕ → Fin n → ℝ)
    (hcert : ∑ j ∈ S, ∑ k ∈ S, gram Δ j k ≤ 2 * ∑ k ∈ S, relief (ceGrad z0 y) Δ k) :
    ce (fun i => z0 i + vsum S Δ i) y ≤ ce z0 y := by
  have h := readout_hmodel_discharged z0 y S Δ
  rw [quadModel_half_gram] at h
  linarith

/-! ## Part III — Label-free self-consistency -/

theorem ce_eq_neg_log_softmax {n : ℕ} [NeZero n] (z : Fin n → ℝ) (y : Fin n) :
    ce z y = -Real.log (softmax z y) := by
  unfold ce lse softmax
  rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (sum_exp_pos z)), Real.log_exp]
  ring

/-- **THEOREM M08-8 (argmax preservation).** If the loss at label `y` does not increase and the
starting point gives `y` probability `> ½`, then `y` is the strict argmax of the new logits. -/
theorem ce_le_preserves_argmax {n : ℕ} [NeZero n] (z z' : Fin n → ℝ) (y : Fin n)
    (hle : ce z' y ≤ ce z y) (hconf : 1 / 2 < softmax z y) :
    ∀ i, i ≠ y → z' i < z' y := by
  intro i hi
  rw [ce_eq_neg_log_softmax, ce_eq_neg_log_softmax] at hle
  have hpos := softmax_pos z y
  have hpos' := softmax_pos z' y
  have hs : softmax z y ≤ softmax z' y := by
    have hlog : Real.log (softmax z y) ≤ Real.log (softmax z' y) := by linarith
    exact (Real.log_le_log_iff hpos hpos').mp hlog
  have hpair : softmax z' i + softmax z' y ≤ 1 := by
    rw [← softmax_sum_one z']
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, y})
      (fun j _ _ => le_of_lt (softmax_pos z' j))
    rwa [Finset.sum_pair hi] at hsub
  have hlt : softmax z' i < softmax z' y := by linarith
  unfold softmax at hlt
  rw [div_lt_div_iff_of_pos_right (sum_exp_pos z')] at hlt
  exact Real.exp_lt_exp.mp hlt

/-- **THEOREM M08-9 (certified router keeps its own prediction).** The router uses no label: it
takes the anchor's own argmax `ŷ` as pseudo-label. If the anchor is confident (`p_ŷ > ½`) and the
extra adapters pass the (non-strict) certificate for `ŷ`, the composed readout does not raise the
`ŷ`-loss and still predicts `ŷ`. -/
theorem certified_router_keeps_prediction {n : ℕ} [NeZero n] (za : Fin n → ℝ) (yhat : Fin n)
    (S : Finset ℕ) (Δ : ℕ → Fin n → ℝ) (hconf : 1 / 2 < softmax za yhat)
    (hcert : ∑ j ∈ S, ∑ k ∈ S, gram Δ j k ≤ 2 * ∑ k ∈ S, relief (ceGrad za yhat) Δ k) :
    ce (fun i => za i + vsum S Δ i) yhat ≤ ce za yhat ∧
      ∀ i, i ≠ yhat → za i + vsum S Δ i < za yhat + vsum S Δ yhat := by
  have hle := readout_certificate_nonincrease za yhat S Δ hcert
  exact ⟨hle, ce_le_preserves_argmax za (fun i => za i + vsum S Δ i) yhat hle hconf⟩

/-! ## Part IV — Witnesses -/

/-- Zero base logits on 3 classes. -/
def z3 : Fin 3 → ℝ := fun _ => 0

theorem softmax_z3 : softmax z3 = fun _ => 1 / 3 := by
  funext i
  simp [softmax, z3]

/-- Two non-orthogonal readout adapters on 3 classes. -/
def ΔW : ℕ → Fin 3 → ℝ := fun k => if k = 0 then ![1 / 2, 0, 0] else ![1 / 4, 0, -1 / 2]

/-- **REALIZABILITY WITNESS (non-degenerate).** `n = 3` classes, `z₀ = 0`, label `0`, `K = 2`
adapters with a NONZERO cross term: every hypothesis of M08-6 holds jointly and the true
cross-entropy strictly drops. -/
theorem realizability_witness :
    relief (ceGrad z3 0) ΔW 0 = 1 / 3 ∧ relief (ceGrad z3 0) ΔW 1 = 1 / 3 ∧
      gram ΔW 0 1 = 1 / 16 ∧
      ∑ j ∈ ({0, 1} : Finset ℕ), ∑ k ∈ ({0, 1} : Finset ℕ), gram ΔW j k = 13 / 32 ∧
      2 * ∑ k ∈ ({0, 1} : Finset ℕ), relief (ceGrad z3 0) ΔW k = 4 / 3 ∧
      ∑ j ∈ ({0, 1} : Finset ℕ), ∑ k ∈ ({0, 1} : Finset ℕ), gram ΔW j k <
        2 * ∑ k ∈ ({0, 1} : Finset ℕ), relief (ceGrad z3 0) ΔW k ∧
      ce (fun i => z3 i + vsum {0, 1} ΔW i) 0 < ce z3 0 := by
  have hr0 : relief (ceGrad z3 0) ΔW 0 = 1 / 3 := by
    simp [relief, dot, ceGrad, softmax_z3, ΔW, Fin.sum_univ_three]
    norm_num
  have hr1 : relief (ceGrad z3 0) ΔW 1 = 1 / 3 := by
    simp [relief, dot, ceGrad, softmax_z3, ΔW, Fin.sum_univ_three]
    norm_num
  have hg00 : gram ΔW 0 0 = 1 / 8 := by
    simp [gram, dot, ΔW, Fin.sum_univ_three]
    norm_num
  have hg01 : gram ΔW 0 1 = 1 / 16 := by
    simp [gram, dot, ΔW, Fin.sum_univ_three]
    norm_num
  have hg10 : gram ΔW 1 0 = 1 / 16 := by
    simp [gram, dot, ΔW, Fin.sum_univ_three]
    norm_num
  have hg11 : gram ΔW 1 1 = 5 / 32 := by
    simp [gram, dot, ΔW, Fin.sum_univ_three]
    norm_num
  have h01 : (0 : ℕ) ≠ 1 := by norm_num
  have hG : ∑ j ∈ ({0, 1} : Finset ℕ), ∑ k ∈ ({0, 1} : Finset ℕ), gram ΔW j k = 13 / 32 := by
    rw [Finset.sum_pair h01, Finset.sum_pair h01, Finset.sum_pair h01, hg00, hg01, hg10, hg11]
    norm_num
  have hRr : 2 * ∑ k ∈ ({0, 1} : Finset ℕ), relief (ceGrad z3 0) ΔW k = 4 / 3 := by
    rw [Finset.sum_pair h01, hr0, hr1]
    norm_num
  have hcert : ∑ j ∈ ({0, 1} : Finset ℕ), ∑ k ∈ ({0, 1} : Finset ℕ), gram ΔW j k <
      2 * ∑ k ∈ ({0, 1} : Finset ℕ), relief (ceGrad z3 0) ΔW k := by
    rw [hG, hRr]
    norm_num
  exact ⟨hr0, hr1, hg01, hG, hRr, hcert,
    readout_certificate_strict_descent z3 0 {0, 1} ΔW hcert⟩

/-- Four identical aligned adapters `Δ = (¼, ½, −½)` on 3 classes. -/
def ΔF : ℕ → Fin 3 → ℝ := fun _ => ![1 / 4, 1 / 2, -1 / 2]

theorem vsum_ΔF_four : (fun i => z3 i + vsum (Finset.range 4) ΔF i) = ![1, 2, -2] := by
  funext i
  fin_cases i <;> simp [z3, vsum, ΔF] <;> norm_num

/-- **COMPOSITION-FLIP COUNTERMODEL on the true softmax cross-entropy.** Every adapter has
strictly positive first-order relief `1/6`; each singleton is certified (`9/32 < 1/3`) and hence
strictly helps (M08-6); the 4-set is REFUSED (`9/2 > 4/3`) and indeed the true loss goes UP:
`CE(1, 2, −2; 0) = log(e + e² + e⁻²) − 1 > log 3 = CE(0; 0)`. -/
theorem composition_flip_witness :
    (∀ k, relief (ceGrad z3 0) ΔF k = 1 / 6) ∧
      (∀ k, gram ΔF k k = 9 / 32 ∧ gram ΔF k k < 2 * relief (ceGrad z3 0) ΔF k) ∧
      (∀ k, ce (fun i => z3 i + vsum {k} ΔF i) 0 < ce z3 0) ∧
      ∑ j ∈ Finset.range 4, ∑ k ∈ Finset.range 4, gram ΔF j k = 9 / 2 ∧
      2 * ∑ k ∈ Finset.range 4, relief (ceGrad z3 0) ΔF k = 4 / 3 ∧
      ce z3 0 < ce (fun i => z3 i + vsum (Finset.range 4) ΔF i) 0 := by
  have hr : ∀ k, relief (ceGrad z3 0) ΔF k = 1 / 6 := by
    intro k
    simp [relief, dot, ceGrad, softmax_z3, ΔF, Fin.sum_univ_three]
    norm_num
  have hg : ∀ j k, gram ΔF j k = 9 / 32 := by
    intro j k
    simp [gram, dot, ΔF, Fin.sum_univ_three]
    norm_num
  have hsing : ∀ k, gram ΔF k k = 9 / 32 ∧ gram ΔF k k < 2 * relief (ceGrad z3 0) ΔF k := by
    intro k
    refine ⟨hg k k, ?_⟩
    rw [hg, hr]
    norm_num
  have hdesc : ∀ k, ce (fun i => z3 i + vsum {k} ΔF i) 0 < ce z3 0 := by
    intro k
    apply readout_certificate_strict_descent
    simp only [Finset.sum_singleton]
    exact (hsing k).2
  have hG : ∑ j ∈ Finset.range 4, ∑ k ∈ Finset.range 4, gram ΔF j k = 9 / 2 := by
    simp only [hg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hR : 2 * ∑ k ∈ Finset.range 4, relief (ceGrad z3 0) ΔF k = 4 / 3 := by
    simp only [hr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hflip : ce z3 0 < ce (fun i => z3 i + vsum (Finset.range 4) ΔF i) 0 := by
    rw [vsum_ΔF_four]
    have he := Real.exp_one_gt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have hpos2 : 0 < Real.exp (-2) := Real.exp_pos _
    have hE : 3 * Real.exp 1 < Real.exp 1 + Real.exp 2 + Real.exp (-2) := by
      rw [he2]
      nlinarith
    have hlog : Real.log (3 * Real.exp 1) < Real.log (Real.exp 1 + Real.exp 2 + Real.exp (-2)) :=
      Real.log_lt_log (by positivity) hE
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at hlog
    have hL : ce z3 0 = Real.log 3 := by
      simp [ce, lse, z3]
    have hR' : ce ![1, 2, -2] 0 = Real.log (Real.exp 1 + Real.exp 2 + Real.exp (-2)) - 1 := by
      simp [ce, lse, Fin.sum_univ_three]
    rw [hL, hR']
    linarith
  exact ⟨hr, hsing, hdesc, hG, hR, hflip⟩

/-- **FUNCTION-LEVEL SHARPNESS of the model constant.** The upper-quadratic model with
`B = (2/5) I` FAILS for the softmax cross-entropy at `p = (½, ½)` (`z = 0`, `d = (1, −1)`):
`log cosh 1 ≈ 0.4338 > 2/5`. So `½` cannot be lowered to `2/5` even at the level of `hmodel`. -/
theorem uqm_two_fifths_refuted :
    ∃ (z d : Fin 2 → ℝ) (y : Fin 2),
      ce z y + quadModel (ceGrad z y) (scaledId (2 / 5)) d < ce (fun i => z i + d i) y := by
  refine ⟨fun _ => 0, ![1, -1], 0, ?_⟩
  have he := Real.exp_one_gt_d9
  have he' := Real.exp_one_lt_d9
  have hinv : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hinvpos : 0 < Real.exp (-1) := Real.exp_pos _
  have hsum3 : 3 < Real.exp 1 + Real.exp (-1) := by nlinarith
  have h25 : Real.exp (2 / 5) < 3 / 2 := by
    by_contra hcon0
    have hcon : 3 / 2 ≤ Real.exp (2 / 5) := not_lt.mp hcon0
    have hpow : (3 / 2 : ℝ) ^ 5 ≤ Real.exp (2 / 5) ^ 5 := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    have h2 : Real.exp ((5 : ℕ) * (2 / 5 : ℝ)) = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2] at hpow
    nlinarith
  have hlog : Real.log (2 * Real.exp (2 / 5)) < Real.log (Real.exp 1 + Real.exp (-1)) :=
    Real.log_lt_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
  have hsm : softmax (fun _ : Fin 2 => (0 : ℝ)) = fun _ => 1 / 2 := by
    funext i
    simp [softmax]
  have hL : ce (fun _ : Fin 2 => (0 : ℝ)) 0 = Real.log 2 := by
    simp [ce, lse]
  have hQ : quadModel (ceGrad (fun _ : Fin 2 => (0 : ℝ)) 0) (scaledId (2 / 5)) ![1, -1] =
      -3 / 5 := by
    unfold quadModel
    rw [bil_scaledId]
    simp [dot, ceGrad, hsm, Fin.sum_univ_two]
    norm_num
  have hR : ce (fun i => (fun _ : Fin 2 => (0 : ℝ)) i + (![1, -1] : Fin 2 → ℝ) i) 0 =
      Real.log (Real.exp 1 + Real.exp (-1)) - 1 := by
    simp [ce, lse, Fin.sum_univ_two]
  rw [hL, hQ, hR]
  linarith

end JubileeV5.M08

end

#print axioms JubileeV5.M08.half_isLeast_hessConst
#print axioms JubileeV5.M08.readout_hmodel_discharged
#print axioms JubileeV5.M08.readout_certificate_strict_descent
#print axioms JubileeV5.M08.certified_router_keeps_prediction
#print axioms JubileeV5.M08.realizability_witness
#print axioms JubileeV5.M08.composition_flip_witness
#print axioms JubileeV5.M08.uqm_two_fifths_refuted
