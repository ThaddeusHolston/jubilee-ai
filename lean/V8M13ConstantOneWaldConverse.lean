import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# V8-M13 (O3): optimal Donsker-Varadhan tilt, constant-1 noisy m-way converse

Self-contained Mathlib module. No engine imports, no scout imports.

## Model (finite stopped transcripts)

* `Ω` is a finite space of stopped transcripts (probe actions, answers, decision).
* `law i` is the law of the stopped transcript under hypothesis `i : Fin m`,
  a strictly positive probability mass function (`PosPMF`).
* `dec : Ω → Fin m` is the routing decision read off the transcript.
* `Etau i` is the expected number of paid probes under hypothesis `i`.
* `accurate`: `P_i(dec = i) ≥ 1 - α` for every hypothesis.
* `wald`: `KL(law i ‖ law j) ≤ D* · Etau i` for every ordered pair `i ≠ j`.

The `wald` field is the stopped-log-likelihood certificate. For an adaptive
policy whose every probe has KL at most `D*` between any two hypotheses it is the
KL chain rule plus Wald's identity on the stopped transcript. That step is a
standard measure-theoretic fact and is an explicit **interface hypothesis** of this
module; it is not formalised here.

## What is proved

1. `donsker_varadhan_optimal_tilt`: finite DV, `E_P f - log E_Q e^f ≤ KL(P‖Q)`
   for every tilt, with equality at the optimal tilt `f* = log(P/Q)`;
   `dv_tilt_unique`: every optimal tilt equals `f*` up to an additive constant.
2. `binary_tilt_bound`: DV on a two-level tilt of the decision event.
3. `tilted_family`: one inequality for every tilt `(a, b)` with `b ≤ a`, summed
   over all ordered pairs. No convexity of KL is used.
4. `noisy_mway_sharp_bkl`: `D* · avg_i E_i[τ] ≥ d(1-α ‖ α/(m-1))` (optimal tilt).
5. `noisy_mway_constant_one_converse`:
   `avg_i E_i[τ] ≥ ((1-α) log((m-1)/α) - h₂(α)) / D*`, and
   `worst_case_converse` for `max_i E_i[τ]`.
6. `converse_one_minus_two_alpha_cor` (requested `(1 - 2α)` form) and
   `wald_binary_corollary`: `avg_i E_i[τ] ≥ (1-2α) log((1-α)/α) / D*`.
7. `zero_divergence_obstruction` (no certificate with `D* = 0`, all `α < 1/2`),
   `alpha_half_boundary_countermodel` (a `D* = 0` certificate exists at `α = 1/2`),
   `wald_anchor_witness` (m = 2, the Wald corollary holds with equality),
   `ternary_witness` (m = 3, α = 1/4), `relabel_avg` (label-order invariance).

All logarithms are natural; `binEntropy` is Mathlib's `Real.binEntropy`.
-/

open Real Finset

noncomputable section
namespace V8M13
set_option autoImplicit false

variable {Ω : Type*} [Fintype Ω]

/-! ## Part A. Finite Donsker-Varadhan with the optimal tilt -/

/-- Strictly positive probability mass function on a finite type. -/
structure PosPMF (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ ω, 0 < w ω
  sum_one : ∑ ω, w ω = 1

/-- Relative entropy `KL(P ‖ Q)` in nats. -/
def kl (P Q : PosPMF Ω) : ℝ := ∑ ω, P.w ω * log (P.w ω / Q.w ω)

/-- Moment generating functional `E_Q[e^f]`. -/
def mgf (Q : PosPMF Ω) (f : Ω → ℝ) : ℝ := ∑ ω, Q.w ω * exp (f ω)

/-- The Donsker-Varadhan optimal tilt `f* = log(P/Q)`. -/
def optTilt (P Q : PosPMF Ω) (ω : Ω) : ℝ := log (P.w ω / Q.w ω)

theorem PosPMF.nonempty (P : PosPMF Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := P.sum_one
  simp at h1

theorem mgf_pos (Q : PosPMF Ω) (f : Ω → ℝ) : 0 < mgf Q f := by
  have := Q.nonempty
  exact Finset.sum_pos (fun ω _ => mul_pos (Q.pos ω) (exp_pos _)) Finset.univ_nonempty

/-- Pointwise Gibbs step behind DV: with `r = Q e^f / (Z P)`,
`log r = f - log(P/Q) - log Z` and `P r = Q e^f / Z`. -/
theorem dv_pointwise (P Q : PosPMF Ω) (f : Ω → ℝ) (ω : Ω) :
    log (Q.w ω * exp (f ω) / (mgf Q f * P.w ω))
        = f ω - optTilt P Q ω - log (mgf Q f) ∧
      P.w ω * (Q.w ω * exp (f ω) / (mgf Q f * P.w ω)) = Q.w ω * exp (f ω) / mgf Q f := by
  have hp := P.pos ω
  have hq := Q.pos ω
  have hZ := mgf_pos Q f
  constructor
  · rw [log_div (by positivity) (by positivity), log_mul hq.ne' (exp_pos _).ne', log_exp,
      log_mul hZ.ne' hp.ne']
    unfold optTilt
    rw [log_div hp.ne' hq.ne']
    ring
  · field_simp

/-- **Donsker-Varadhan inequality** (finite form). -/
theorem dv_le (P Q : PosPMF Ω) (f : Ω → ℝ) :
    ∑ ω, P.w ω * f ω ≤ kl P Q + log (mgf Q f) := by
  have hZ := mgf_pos Q f
  have key : ∀ ω, P.w ω * f ω - P.w ω * optTilt P Q ω - P.w ω * log (mgf Q f)
      ≤ Q.w ω * exp (f ω) / mgf Q f - P.w ω := by
    intro ω
    obtain ⟨e1, e2⟩ := dv_pointwise P Q f ω
    have hr : 0 < Q.w ω * exp (f ω) / (mgf Q f * P.w ω) := by
      have := P.pos ω
      have := Q.pos ω
      positivity
    have hlog := log_le_sub_one_of_pos hr
    rw [e1] at hlog
    have h2 := mul_le_mul_of_nonneg_left hlog (P.pos ω).le
    nlinarith [h2, e2]
  have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω)
  simp only [Finset.sum_sub_distrib] at hsum
  rw [← Finset.sum_mul, ← Finset.sum_div, P.sum_one] at hsum
  have hm : ∑ ω, Q.w ω * exp (f ω) = mgf Q f := rfl
  rw [hm, div_self hZ.ne'] at hsum
  unfold kl
  unfold optTilt at hsum
  linarith

/-- The optimal tilt has unit exponential moment under `Q`. -/
theorem mgf_optTilt (P Q : PosPMF Ω) : mgf Q (optTilt P Q) = 1 := by
  unfold mgf optTilt
  rw [← P.sum_one]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [exp_log (div_pos (P.pos ω) (Q.pos ω))]
  field_simp [(Q.pos ω).ne']

/-- **Donsker-Varadhan with the optimal tilt.** Every tilt certifies at most
`KL(P‖Q)`, and the tilt `log(P/Q)` certifies exactly `KL(P‖Q)`. -/
theorem donsker_varadhan_optimal_tilt (P Q : PosPMF Ω) :
    (∀ f : Ω → ℝ, ∑ ω, P.w ω * f ω - log (mgf Q f) ≤ kl P Q) ∧
      ∑ ω, P.w ω * optTilt P Q ω - log (mgf Q (optTilt P Q)) = kl P Q := by
  refine ⟨fun f => by linarith [dv_le P Q f], ?_⟩
  rw [mgf_optTilt, log_one, sub_zero]
  rfl

/-- **Uniqueness of the optimal tilt.** A tilt attains the DV bound iff it is
`log(P/Q)` plus a constant (the constant is `log E_Q e^f`). -/
theorem dv_tilt_unique (P Q : PosPMF Ω) (f : Ω → ℝ)
    (hEq : ∑ ω, P.w ω * f ω - log (mgf Q f) = kl P Q) :
    ∀ ω, f ω = optTilt P Q ω + log (mgf Q f) := by
  have hZ := mgf_pos Q f
  have hr : ∀ ω, 0 < Q.w ω * exp (f ω) / (mgf Q f * P.w ω) := by
    intro ω
    have := P.pos ω
    have := Q.pos ω
    positivity
  have hg : ∀ ω ∈ (univ : Finset Ω),
      0 ≤ P.w ω * (Q.w ω * exp (f ω) / (mgf Q f * P.w ω) - 1
        - log (Q.w ω * exp (f ω) / (mgf Q f * P.w ω))) := by
    intro ω _
    exact mul_nonneg (P.pos ω).le (by linarith [log_le_sub_one_of_pos (hr ω)])
  have hsum : ∑ ω, P.w ω * (Q.w ω * exp (f ω) / (mgf Q f * P.w ω) - 1
      - log (Q.w ω * exp (f ω) / (mgf Q f * P.w ω))) = 0 := by
    have e : ∀ ω, P.w ω * (Q.w ω * exp (f ω) / (mgf Q f * P.w ω) - 1
        - log (Q.w ω * exp (f ω) / (mgf Q f * P.w ω)))
        = Q.w ω * exp (f ω) / mgf Q f - P.w ω
          - (P.w ω * f ω - P.w ω * optTilt P Q ω - P.w ω * log (mgf Q f)) := by
      intro ω
      obtain ⟨e1, e2⟩ := dv_pointwise P Q f ω
      rw [e1, mul_sub, mul_sub, e2]
      ring
    rw [Finset.sum_congr rfl (fun ω _ => e ω)]
    simp only [Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.sum_div, P.sum_one]
    have hm : ∑ ω, Q.w ω * exp (f ω) = mgf Q f := rfl
    rw [hm, div_self hZ.ne']
    unfold kl at hEq
    unfold optTilt
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg hg] at hsum
  intro ω
  have h0 := hsum ω (mem_univ ω)
  have hr1 : Q.w ω * exp (f ω) / (mgf Q f * P.w ω) = 1 := by
    by_contra hne
    have hlt := log_lt_sub_one_of_pos (hr ω) hne
    have : 0 < P.w ω * (Q.w ω * exp (f ω) / (mgf Q f * P.w ω) - 1
        - log (Q.w ω * exp (f ω) / (mgf Q f * P.w ω))) :=
      mul_pos (P.pos ω) (by linarith)
    linarith
  have h1 := (dv_pointwise P Q f ω).1
  rw [hr1, log_one] at h1
  linarith

/-! ## Part B. Binary tilt on the decision event -/

variable {m : ℕ}

/-- `P(dec = i)`. -/
def prob (P : PosPMF Ω) (dec : Ω → Fin m) (i : Fin m) : ℝ :=
  ∑ ω, if dec ω = i then P.w ω else 0

theorem prob_nonneg (P : PosPMF Ω) (dec : Ω → Fin m) (i : Fin m) : 0 ≤ prob P dec i := by
  unfold prob
  refine Finset.sum_nonneg (fun ω _ => ?_)
  split_ifs
  · exact (P.pos ω).le
  · exact le_rfl

theorem prob_sum_one (P : PosPMF Ω) (dec : Ω → Fin m) : ∑ i, prob P dec i = 1 := by
  unfold prob
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact P.sum_one

theorem sum_mul_ite (P : PosPMF Ω) (dec : Ω → Fin m) (i : Fin m) (a b : ℝ) :
    ∑ ω, P.w ω * (if dec ω = i then a else b) = a * prob P dec i + b * (1 - prob P dec i) := by
  have h : ∀ ω, P.w ω * (if dec ω = i then a else b)
      = b * P.w ω + (a - b) * (if dec ω = i then P.w ω else 0) := by
    intro ω
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun ω _ => h ω), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, P.sum_one]
  unfold prob
  ring

theorem mgf_ite (Q : PosPMF Ω) (dec : Ω → Fin m) (i : Fin m) (a b : ℝ) :
    mgf Q (fun ω => if dec ω = i then a else b)
      = exp a * prob Q dec i + exp b * (1 - prob Q dec i) := by
  unfold mgf
  have h : ∀ ω, Q.w ω * exp (if dec ω = i then a else b)
      = Q.w ω * (if dec ω = i then exp a else exp b) := by
    intro ω
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl (fun ω _ => h ω)]
  exact sum_mul_ite Q dec i _ _

/-- **Binary DV tilt on the decision event**, in linearised form
(`log x ≤ x - 1` on the partition function). -/
theorem binary_tilt_bound (P Q : PosPMF Ω) (dec : Ω → Fin m) (i : Fin m) (a b : ℝ) :
    a * prob P dec i + b * (1 - prob P dec i)
        - (exp a * prob Q dec i + exp b * (1 - prob Q dec i) - 1) ≤ kl P Q := by
  have h := dv_le P Q (fun ω => if dec ω = i then a else b)
  rw [sum_mul_ite, mgf_ite] at h
  have hpos := mgf_pos Q (fun ω => if dec ω = i then a else b)
  rw [mgf_ite] at hpos
  have hl := log_le_sub_one_of_pos hpos
  linarith

/-! ## Part C. Routing certificates and the constant-1 converse -/

/-- An `α`-accurate `m`-way routing certificate with per-probe divergence `D`. -/
structure RoutingCert (m : ℕ) (Ω : Type*) [Fintype Ω] (α D : ℝ) where
  law : Fin m → PosPMF Ω
  dec : Ω → Fin m
  Etau : Fin m → ℝ
  accurate : ∀ i, 1 - α ≤ prob (law i) dec i
  wald : ∀ i j, i ≠ j → kl (law i) (law j) ≤ D * Etau i

variable {α D : ℝ}

/-- Expected number of probes under the uniform prior on hypotheses. -/
def avgTau (C : RoutingCert m Ω α D) : ℝ := (∑ i, C.Etau i) / (m : ℝ)

/-- **Tilted converse family.** For every two-level tilt `b ≤ a`, summed over all
ordered pairs of distinct hypotheses. -/
theorem tilted_family (C : RoutingCert m Ω α D) {a b : ℝ} (hab : b ≤ a) :
    (m : ℝ) * ((m : ℝ) - 1) * (a * (1 - α) + b * α - exp b + 1)
        - (exp a - exp b) * ((m : ℝ) * α)
      ≤ ((m : ℝ) - 1) * (D * ∑ i, C.Etau i) := by
  have hk : 0 ≤ exp a - exp b := by linarith [exp_le_exp.mpr hab]
  set c : ℝ := a * (1 - α) + b * α - exp b + 1 with hc
  set k : ℝ := exp a - exp b with hkdef
  let g : Fin m → Fin m → ℝ := fun i j => prob (C.law j) C.dec i
  let F : Fin m → Fin m → ℝ := fun i j => (D * C.Etau i - c) + k * g i j
  have hpair : ∀ i j, i ≠ j → 0 ≤ F i j := by
    intro i j hij
    have h1 := binary_tilt_bound (C.law i) (C.law j) C.dec i a b
    have h2 := C.wald i j hij
    have h3 := C.accurate i
    have hmono : 0 ≤ (a - b) * (prob (C.law i) C.dec i - (1 - α)) :=
      mul_nonneg (by linarith) (by linarith)
    simp only [F, g]
    nlinarith
  have hrow : ∀ i, 0 ≤ ∑ j, F i j - F i i := by
    intro i
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    exact Finset.sum_nonneg (fun j hj => hpair i j (Finset.ne_of_mem_erase hj).symm)
  have htot : 0 ≤ ∑ i, (∑ j, F i j - F i i) := Finset.sum_nonneg (fun i _ => hrow i)
  have hrowsum : ∀ i, ∑ j, F i j = (m : ℝ) * (D * C.Etau i - c) + k * ∑ j, g i j := by
    intro i
    simp only [F, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hgsum : ∑ i, ∑ j, g i j = (m : ℝ) := by
    simp only [g]
    rw [Finset.sum_comm]
    simp [prob_sum_one]
  have hdiag : ∑ i, ((1 : ℝ) - α) ≤ ∑ i, g i i :=
    Finset.sum_le_sum (fun i _ => C.accurate i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdiag
  have hexp : ∑ i, (∑ j, F i j - F i i)
      = ((m : ℝ) - 1) * (D * ∑ i, C.Etau i) - (m : ℝ) * ((m : ℝ) - 1) * c
        + k * ((m : ℝ) - ∑ i, g i i) := by
    rw [Finset.sum_sub_distrib]
    simp only [hrowsum]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hgsum]
    simp only [F, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexp] at htot
  have hkm : k * ((m : ℝ) - ∑ i, g i i) ≤ k * ((m : ℝ) * α) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hk
  linarith

/-- Bernoulli relative entropy `d(p ‖ q)` in nats. -/
def bkl (p q : ℝ) : ℝ := p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))

/-- **Sharp binary-KL converse (optimal DV tilt).**
`D* · avg_i E_i[τ] ≥ d(1 - α ‖ α/(m-1))`. -/
theorem noisy_mway_sharp_bkl (C : RoutingCert m Ω α D) (hm : 2 ≤ m) (ha : 0 < α)
    (ha2 : α < 1 / 2) :
    bkl (1 - α) (α / ((m : ℝ) - 1)) ≤ D * avgTau C := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hM : (0 : ℝ) < (m : ℝ) := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = α / ((m : ℝ) - 1) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 < r := by rw [hr]; exact div_pos ha hm1
  have hrα : r ≤ α := by rw [hr]; exact div_le_self ha.le (by linarith)
  have hαr : α = ((m : ℝ) - 1) * r := by rw [hr]; field_simp
  obtain ⟨ea, hea⟩ : ∃ x : ℝ, x = (1 - α) / r := ⟨_, rfl⟩
  obtain ⟨eb, heb⟩ : ∃ x : ℝ, x = α / (1 - r) := ⟨_, rfl⟩
  have hea0 : 0 < ea := by rw [hea]; exact div_pos (by linarith) hr0
  have heb0 : 0 < eb := by rw [heb]; exact div_pos ha (by linarith)
  have e1 : ea * r = 1 - α := by rw [hea]; field_simp
  have e2 : eb * (1 - r) = α := by
    rw [heb]
    have : (1 - r) ≠ 0 := by linarith
    field_simp
  have hab : eb ≤ ea := by
    have h1 : eb * r * (1 - r) ≤ ea * r * (1 - r) := by nlinarith
    have h2 : 0 < r * (1 - r) := mul_pos hr0 (by linarith)
    nlinarith
  have hfam := tilted_family C (a := log ea) (b := log eb) (log_le_log heb0 hab)
  rw [exp_log hea0, exp_log heb0] at hfam
  have hk2 : (ea - eb) * ((m : ℝ) * α) = (m : ℝ) * ((m : ℝ) - 1) * (1 - eb) := by
    linear_combination ((m : ℝ) * ((m : ℝ) - 1)) * e1 + ((m : ℝ) * ((m : ℝ) - 1)) * e2
      + ((ea - eb) * (m : ℝ)) * hαr
  have hb : bkl (1 - α) r = (1 - α) * log ea + α * log eb := by
    unfold bkl
    rw [show 1 - (1 - α) = α by ring, ← hea, ← heb]
  have hmain : (m : ℝ) * ((m : ℝ) - 1) * bkl (1 - α) r
      ≤ ((m : ℝ) - 1) * (D * ∑ i, C.Etau i) := by
    rw [hb]
    nlinarith [hfam, hk2]
  unfold avgTau
  rw [mul_div_assoc', le_div_iff₀ hM]
  have h3 : ((m : ℝ) - 1) * (bkl (1 - α) r * (m : ℝ)) ≤ ((m : ℝ) - 1) * (D * ∑ i, C.Etau i) := by
    nlinarith [hmain]
  exact le_of_mul_le_mul_left h3 hm1

/-- Sharp Fano step: `d(p ‖ q) ≥ p log(1/q) - h₂(p)`. -/
theorem bkl_fano {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    p * log q⁻¹ - binEntropy p ≤ bkl p q := by
  have h1 : log (p / q) = log p - log q := log_div hp0.ne' hq0.ne'
  have h2 : log ((1 - p) / (1 - q)) = log (1 - p) - log (1 - q) :=
    log_div (by linarith) (by linarith)
  have h3 : log (1 - q) < 0 := log_neg (by linarith) (by linarith)
  have h4 : 0 < 1 - p := by linarith
  have h5 := mul_neg_of_pos_of_neg h4 h3
  unfold bkl binEntropy
  rw [h1, h2]
  simp only [log_inv]
  nlinarith

/-- Strict positivity of binary KL off the diagonal. -/
theorem bkl_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hpq : p ≠ q) : 0 < bkl p q := by
  have hne : q / p ≠ 1 := by
    intro h
    exact hpq ((div_eq_one_iff_eq hp0.ne').mp h).symm
  have h1 : log (q / p) < q / p - 1 := log_lt_sub_one_of_pos (div_pos hq0 hp0) hne
  have h2 : log ((1 - q) / (1 - p)) ≤ (1 - q) / (1 - p) - 1 :=
    log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have e1 : log (p / q) = -log (q / p) := by rw [← log_inv, inv_div]
  have e2 : log ((1 - p) / (1 - q)) = -log ((1 - q) / (1 - p)) := by rw [← log_inv, inv_div]
  have k1 : p * log (q / p) < p * (q / p - 1) := mul_lt_mul_of_pos_left h1 hp0
  have k2 : (1 - p) * log ((1 - q) / (1 - p)) ≤ (1 - p) * ((1 - q) / (1 - p) - 1) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have s1 : p * (q / p - 1) = q - p := by field_simp
  have s2 : (1 - p) * ((1 - q) / (1 - p) - 1) = p - q := by
    have : (1 - p) ≠ 0 := by linarith
    field_simp
    ring
  unfold bkl
  rw [e1, e2]
  linarith

/-- **V8-M13 main converse (constant 1).** Any `α`-accurate certificate with
per-probe divergence `D* > 0` pays, on uniform-prior average,
`((1-α) log((m-1)/α) - h₂(α)) / D*` probes. -/
theorem noisy_mway_constant_one_converse (C : RoutingCert m Ω α D) (hm : 2 ≤ m)
    (ha : 0 < α) (ha2 : α < 1 / 2) (hD : 0 < D) :
    ((1 - α) * log (((m : ℝ) - 1) / α) - binEntropy α) / D ≤ avgTau C := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hr0 : 0 < α / ((m : ℝ) - 1) := div_pos ha hm1
  have hrα : α / ((m : ℝ) - 1) ≤ α := div_le_self ha.le (by linarith)
  have hsharp := noisy_mway_sharp_bkl C hm ha ha2
  have hf := bkl_fano (p := 1 - α) (q := α / ((m : ℝ) - 1)) (by linarith) (by linarith) hr0
    (by linarith)
  rw [inv_div, binEntropy_one_sub] at hf
  rw [div_le_iff₀ hD]
  linarith

/-- Worst-case form: some hypothesis pays at least the constant-1 bound. -/
theorem worst_case_converse (C : RoutingCert m Ω α D) (hm : 2 ≤ m)
    (ha : 0 < α) (ha2 : α < 1 / 2) (hD : 0 < D) :
    ∃ i, ((1 - α) * log (((m : ℝ) - 1) / α) - binEntropy α) / D ≤ C.Etau i := by
  have h := noisy_mway_constant_one_converse C hm ha ha2 hD
  have hM : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  unfold avgTau at h
  rw [le_div_iff₀ hM] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (Fin m)))
    (f := fun _ => ((1 - α) * log (((m : ℝ) - 1) / α) - binEntropy α) / D)
    (g := C.Etau) Finset.univ_nonempty (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith)
  exact ⟨i, hi⟩

/-- **Requested `(1 - 2α)` corollary** (strictly weaker than the main converse). -/
theorem converse_one_minus_two_alpha_cor (C : RoutingCert m Ω α D) (hm : 2 ≤ m)
    (ha : 0 < α) (ha2 : α < 1 / 2) (hD : 0 < D) :
    ((1 - 2 * α) * log (((m : ℝ) - 1) / α) - binEntropy α) / D ≤ avgTau C := by
  have h := noisy_mway_constant_one_converse C hm ha ha2 hD
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 1 ≤ ((m : ℝ) - 1) / α := by
    rw [le_div_iff₀ ha]
    linarith
  have hl := log_nonneg h1
  refine le_trans (div_le_div_of_nonneg_right ?_ hD.le) h
  nlinarith

/-- **Wald binary corollary.** `avg_i E_i[τ] ≥ (1-2α) log((1-α)/α) / D*` for every
`m ≥ 2`; attained with equality by `wald_anchor_witness`. -/
theorem wald_binary_corollary (C : RoutingCert m Ω α D) (hm : 2 ≤ m)
    (ha : 0 < α) (ha2 : α < 1 / 2) (hD : 0 < D) :
    (1 - 2 * α) * log ((1 - α) / α) / D ≤ avgTau C := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hM : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have h1α : (0 : ℝ) < 1 - α := by linarith
  have hea0 : 0 < (1 - α) / α := div_pos h1α ha
  have heb0 : 0 < α / (1 - α) := div_pos ha h1α
  have hab : α / (1 - α) ≤ (1 - α) / α := by
    rw [div_le_div_iff₀ h1α ha]
    nlinarith
  have hfam := tilted_family C (a := log ((1 - α) / α)) (b := log (α / (1 - α)))
    (log_le_log heb0 hab)
  rw [exp_log hea0, exp_log heb0] at hfam
  have hlog : log (α / (1 - α)) = -log ((1 - α) / α) := by rw [← log_inv, inv_div]
  rw [hlog] at hfam
  have hk : 0 ≤ ((1 - α) / α - α / (1 - α)) * α := mul_nonneg (by linarith) ha.le
  have hid : ((1 - α) / α - α / (1 - α)) * α = 1 - α - α * (α / (1 - α)) := by
    field_simp
  have hmore : ((1 - α) / α - α / (1 - α)) * ((m : ℝ) * α)
      ≤ (m : ℝ) * ((m : ℝ) - 1) * (((1 - α) / α - α / (1 - α)) * α) := by
    have : (m : ℝ) * 1 ≤ (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    nlinarith
  have heb : α / (1 - α) * (1 - α) = α := by field_simp
  have key : (m : ℝ) * ((m : ℝ) - 1) * (log ((1 - α) / α) * (1 - α)
        + -log ((1 - α) / α) * α - α / (1 - α) + 1)
        - ((1 - α) / α - α / (1 - α)) * ((m : ℝ) * α)
      = (m : ℝ) * ((m : ℝ) - 1) * ((1 - 2 * α) * log ((1 - α) / α))
        + ((m : ℝ) * ((m : ℝ) - 1) * (((1 - α) / α - α / (1 - α)) * α)
          - ((1 - α) / α - α / (1 - α)) * ((m : ℝ) * α)) := by
    linear_combination (-((m : ℝ) * ((m : ℝ) - 1))) * hid
      + (-((m : ℝ) * ((m : ℝ) - 1))) * heb
  have hmain : (m : ℝ) * ((m : ℝ) - 1) * ((1 - 2 * α) * log ((1 - α) / α))
      ≤ ((m : ℝ) - 1) * (D * ∑ i, C.Etau i) := by
    linarith [hfam, hmore, key]
  unfold avgTau
  rw [div_le_iff₀ hD, mul_comm (_ / _) D, mul_div_assoc', le_div_iff₀ hM]
  have h3 : ((m : ℝ) - 1) * ((1 - 2 * α) * log ((1 - α) / α) * (m : ℝ))
      ≤ ((m : ℝ) - 1) * (D * ∑ i, C.Etau i) := by nlinarith [hmain]
  exact le_of_mul_le_mul_left h3 hm1

/-- **Zero-divergence obstruction.** For every `m ≥ 2` and every `α ∈ (0, 1/2)`
there is no `α`-accurate certificate with `D* = 0`: the hypothesis `D* > 0` of
the converse is necessary, not decorative. -/
theorem zero_divergence_obstruction (C : RoutingCert m Ω α 0) (hm : 2 ≤ m)
    (ha : 0 < α) (ha2 : α < 1 / 2) : False := by
  have h := noisy_mway_sharp_bkl C hm ha ha2
  rw [zero_mul] at h
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hr0 : 0 < α / ((m : ℝ) - 1) := div_pos ha hm1
  have hrα : α / ((m : ℝ) - 1) ≤ α := div_le_self ha.le (by linarith)
  have hp := bkl_pos (p := 1 - α) (q := α / ((m : ℝ) - 1)) (by linarith) (by linarith) hr0
    (by linarith) (by intro h; linarith)
  linarith

/-! ## Part D. Label-order invariance -/

/-- Relabel hypotheses by a permutation `σ`. -/
def relabel (C : RoutingCert m Ω α D) (σ : Equiv.Perm (Fin m)) : RoutingCert m Ω α D where
  law := fun i => C.law (σ i)
  dec := fun ω => σ.symm (C.dec ω)
  Etau := fun i => C.Etau (σ i)
  accurate := by
    intro i
    have h := C.accurate (σ i)
    unfold prob at h ⊢
    simpa [Equiv.symm_apply_eq] using h
  wald := fun i j hij => C.wald (σ i) (σ j) (σ.injective.ne hij)

/-- The uniform-prior expected stopping time is invariant under all `m!` labelings. -/
theorem relabel_avg (C : RoutingCert m Ω α D) (σ : Equiv.Perm (Fin m)) :
    avgTau (relabel C σ) = avgTau C := by
  unfold avgTau relabel
  congr 1
  exact Equiv.sum_comp σ C.Etau

/-! ## Part E. Realizability witnesses and the boundary countermodel -/

/-- Symmetric one-shot law: the true label w.p. `1 - α`, each rival `α/(m-1)`. -/
def symLaw (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (ha : 0 < α) (ha1 : α < 1) (k : Fin m) :
    PosPMF (Fin m) where
  w := fun ω => if ω = k then 1 - α else α / ((m : ℝ) - 1)
  pos := by
    intro ω
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    split_ifs
    · linarith
    · exact div_pos ha (by linarith)
  sum_one := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have h : ∀ ω : Fin m, (if ω = k then 1 - α else α / ((m : ℝ) - 1))
        = α / ((m : ℝ) - 1) + (if ω = k then 1 - α - α / ((m : ℝ) - 1) else 0) := by
      intro ω
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun ω _ => h ω), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    field_simp
    ring

/-- Per-probe divergence of the symmetric one-shot channel. -/
def symD (m : ℕ) (α : ℝ) : ℝ :=
  (1 - α - α / ((m : ℝ) - 1)) * log ((1 - α) / (α / ((m : ℝ) - 1)))

theorem sym_prob (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (ha : 0 < α) (ha1 : α < 1) (i : Fin m) :
    prob (symLaw m hm α ha ha1 i) (fun ω => ω) i = 1 - α := by
  unfold prob symLaw
  simp

theorem sym_kl (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (ha : 0 < α) (ha1 : α < 1) (i j : Fin m)
    (hij : i ≠ j) : kl (symLaw m hm α ha ha1 i) (symLaw m hm α ha ha1 j) = symD m α := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 0 < α / ((m : ℝ) - 1) := div_pos ha (by linarith)
  have hpt : ∀ ω : Fin m,
      (symLaw m hm α ha ha1 i).w ω * log ((symLaw m hm α ha ha1 i).w ω
        / (symLaw m hm α ha ha1 j).w ω)
      = (if ω = i then (1 - α) * log ((1 - α) / (α / ((m : ℝ) - 1))) else 0)
        + (if ω = j then α / ((m : ℝ) - 1) * log ((α / ((m : ℝ) - 1)) / (1 - α)) else 0) := by
    intro ω
    simp only [symLaw]
    by_cases h1 : ω = i
    · subst h1
      simp [hij]
    · by_cases h2 : ω = j
      · subst h2
        simp [h1]
      · simp [h1, h2, div_self hq.ne']
  unfold kl
  rw [Finset.sum_congr rfl (fun ω _ => hpt ω), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold symD
  rw [show log ((α / ((m : ℝ) - 1)) / (1 - α)) = -log ((1 - α) / (α / ((m : ℝ) - 1))) by
    rw [← log_inv, inv_div]]
  ring

/-- The symmetric one-shot router (`τ ≡ 1`) as a routing certificate. -/
def symCert (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (ha : 0 < α) (ha2 : α < 1 / 2) :
    RoutingCert m (Fin m) α (symD m α) where
  law := symLaw m hm α ha (by linarith)
  dec := fun ω => ω
  Etau := fun _ => 1
  accurate := by
    intro i
    rw [sym_prob]
  wald := by
    intro i j hij
    rw [sym_kl m hm α ha (by linarith) i j hij, mul_one]

theorem symCert_avg (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (ha : 0 < α) (ha2 : α < 1 / 2) :
    avgTau (symCert m hm α ha ha2) = 1 := by
  have hM : (m : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  unfold avgTau symCert
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self hM

theorem symD_two (α : ℝ) : symD 2 α = (1 - 2 * α) * log ((1 - α) / α) := by
  unfold symD
  rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, div_one]
  ring

/-- **Exact Wald anchor witness (m = 2).** For every `α ∈ (0, 1/2)` the one-shot
binary symmetric router is an `α`-accurate certificate with `E[τ] = 1`, error
exactly `α`, `D* = (1-2α) log((1-α)/α) > 0`, and the Wald corollary bound is met
with equality: the `(1 - 2α)` Wald form cannot be improved. -/
theorem wald_anchor_witness {α : ℝ} (ha : 0 < α) (ha2 : α < 1 / 2) :
    ∃ C : RoutingCert 2 (Fin 2) α (symD 2 α),
      avgTau C = 1 ∧ (∀ i, prob (C.law i) C.dec i = 1 - α) ∧
      symD 2 α = (1 - 2 * α) * log ((1 - α) / α) ∧ 0 < symD 2 α ∧
      (1 - 2 * α) * log ((1 - α) / α) / symD 2 α = avgTau C := by
  have hpos : 0 < (1 - 2 * α) * log ((1 - α) / α) := by
    apply mul_pos (by linarith)
    apply log_pos
    rw [one_lt_div ha]
    linarith
  refine ⟨symCert 2 le_rfl α ha ha2, symCert_avg 2 le_rfl α ha ha2, ?_, symD_two α, ?_, ?_⟩
  · intro i
    exact sym_prob 2 le_rfl α ha (by linarith) i
  · rw [symD_two]
    exact hpos
  · rw [symCert_avg, symD_two, div_self hpos.ne']

/-- Concrete instance of the anchor: `α = 1/4`, `D* = (1/2) log 3`. -/
theorem wald_anchor_quarter : symD 2 (1 / 4) = 1 / 2 * log 3 := by
  rw [symD_two]
  norm_num

/-- **Ternary witness (m = 3, α = 1/4).** A nontrivial `1/4`-accurate certificate
with `E[τ] = 1` and `D* = (5/8) log 6`. -/
theorem ternary_witness :
    ∃ C : RoutingCert 3 (Fin 3) (1 / 4) (symD 3 (1 / 4)),
      avgTau C = 1 ∧ (∀ i, prob (C.law i) C.dec i = 3 / 4) ∧
      symD 3 (1 / 4) = 5 / 8 * log 6 ∧ 0 < symD 3 (1 / 4) := by
  have hD : symD 3 (1 / 4) = 5 / 8 * log 6 := by
    unfold symD
    norm_num
  refine ⟨symCert 3 (by norm_num) (1 / 4) (by norm_num) (by norm_num),
    symCert_avg 3 (by norm_num) (1 / 4) (by norm_num) (by norm_num), ?_, hD, ?_⟩
  · intro i
    rw [show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num]
    exact sym_prob 3 (by norm_num) (1 / 4) (by norm_num) (by norm_num) i
  · rw [hD]
    have : 0 < log (6 : ℝ) := log_pos (by norm_num)
    positivity

/-- Uniform law on `Fin 2`. -/
def unifLaw : PosPMF (Fin 2) where
  w := fun _ => 1 / 2
  pos := fun _ => by norm_num
  sum_one := by simp

/-- The no-probe coin flip as a certificate at `α = 1/2`, `D* = 0`. -/
def halfCert : RoutingCert 2 (Fin 2) (1 / 2) 0 where
  law := fun _ => unifLaw
  dec := fun ω => ω
  Etau := fun _ => 0
  accurate := by
    intro i
    norm_num [prob, unifLaw, Finset.sum_ite_eq']
  wald := by
    intro i j _
    norm_num [kl, unifLaw]

/-- **Boundary countermodel at `α = 1/2`.** A coin flip with no probes is a
`1/2`-accurate certificate with `D* = 0` and `E[τ] = 0`: the obstruction's
hypothesis `α < 1/2` is sharp. -/
theorem alpha_half_boundary_countermodel :
    ∃ C : RoutingCert 2 (Fin 2) (1 / 2) 0, avgTau C = 0 :=
  ⟨halfCert, by simp [avgTau, halfCert]⟩

end V8M13
