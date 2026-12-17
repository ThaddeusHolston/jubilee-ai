import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-!
# V8-M27 (Pillar O5): predictable SR/CUSUM optional stopping, ARL ≥ B,
# Doob horizon bound and the horizon-priced renewal law

Shiryaev–Roberts `R_{t+1} = e_{t+1} (1 + R_t)` and Page-CUSUM `W_{t+1} = e_{t+1} max(1, W_t)`,
both started at `0`, driven by null e-values on a filtered probability space.

Scope (stated, not hidden):
* `NullEStream`: `e t` is `ℱ t`-measurable, nonnegative, bounded at each time (the bound may
  grow with `t`), and `E[e_{t+1} | ℱ_t] = 1` a.e. (exact simple-null e-values).
* "Optional stopping" is done with the *predictable* frozen process: the gate `S_t < B` is
  `ℱ_t`-measurable, so `S_t - (τ ∧ t)` is a martingale (`stopped_sr_martingale`). This is the
  bounded-stopping-time form; the unbounded ARL is stated as `E[τ] = sup_N E[τ ∧ N] ≥ B`, i.e.
  every uniform upper bound `C` of the truncated ARLs satisfies `B ≤ C` (`renewal_arl_ge_B`).
* The horizon-priced law is proved exactly for: the false-birth budget (`B = N/α` gives level α
  by horizon `N`), the exact certificate price (`N/B ≤ α ↔ B ≥ N/α`), the exact ceiling formula
  for the first crossing of `log(N/α)` on the mean-drift path (Upper − Lower < 1), and pathwise
  prefix-independence of CUSUM. Lorden/Moustakides expected-delay asymptotics are NOT proved here.
* Renewal detectors are ARL-valid, not lifetime-α-valid (`countermodel_lifetime_level`); this is
  the honest boundary with V7-M28.
-/

open MeasureTheory

namespace Jubilee.V8.M27

noncomputable section

/-! ## Part A. Pathwise recursions -/

/-- Shiryaev–Roberts step `r ↦ x (1 + r)`. -/
def srStep (r x : ℝ) : ℝ := x * (1 + r)

/-- Page-CUSUM step `w ↦ x max(1, w)`. -/
def cuStep (w x : ℝ) : ℝ := x * max 1 w

/-- Unstopped run of a renewal recursion started at `0`; `e 0` is never used. -/
def runPath (f : ℝ → ℝ → ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => f (runPath f e t) (e (t + 1))

/-- Predictably stopped run: once the statistic reaches `B` it is frozen. -/
def stopPath (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    if stopPath f B e t < B then f (stopPath f B e t) (e (t + 1)) else stopPath f B e t

/-- Clock of the stopped run: `stopClock N = τ ∧ N`. -/
def stopClock (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => stopClock f B e t + if stopPath f B e t < B then 1 else 0

/-- No alarm through time `t`. -/
def Alive (X : ℕ → ℝ) (B : ℝ) (t : ℕ) : Prop := ∀ s ≤ t, X s < B

@[simp] theorem runPath_zero (f : ℝ → ℝ → ℝ) (e : ℕ → ℝ) : runPath f e 0 = 0 := rfl
theorem runPath_succ (f : ℝ → ℝ → ℝ) (e : ℕ → ℝ) (t : ℕ) :
    runPath f e (t + 1) = f (runPath f e t) (e (t + 1)) := rfl
@[simp] theorem stopPath_zero (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) : stopPath f B e 0 = 0 := rfl
theorem stopPath_succ (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) (t : ℕ) :
    stopPath f B e (t + 1) =
      if stopPath f B e t < B then f (stopPath f B e t) (e (t + 1)) else stopPath f B e t := rfl
@[simp] theorem stopClock_zero (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) : stopClock f B e 0 = 0 := rfl
theorem stopClock_succ (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) (t : ℕ) :
    stopClock f B e (t + 1) = stopClock f B e t + if stopPath f B e t < B then 1 else 0 := rfl

/-- Before the first alarm the stopped and unstopped runs agree. -/
theorem stop_eq_run_of_prior (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) :
    ∀ t, (∀ s < t, runPath f e s < B) → stopPath f B e t = runPath f e t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := stop_eq_run_of_prior f B e t (fun s hs => h s (Nat.lt_succ_of_lt hs))
    have ht : runPath f e t < B := h t (Nat.lt_succ_self t)
    rw [stopPath_succ, runPath_succ, ih, ite_eq_left ht]

/-- Once at or above `B`, the stopped run is frozen for one step. -/
theorem stop_succ_of_ge (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) (t : ℕ)
    (h : B ≤ stopPath f B e t) : stopPath f B e (t + 1) = stopPath f B e t := by
  rw [stopPath_succ, ite_eq_right (not_lt.mpr h)]

/-- Once at or above `B`, the stopped run is frozen forever. -/
theorem stop_frozen (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) {t n : ℕ} (htn : t ≤ n)
    (h : B ≤ stopPath f B e t) : stopPath f B e n = stopPath f B e t := by
  induction n, htn using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    rw [stop_succ_of_ge f B e k (by rw [ih]; exact h), ih]

/-- The predictable gate is exactly "no alarm so far". -/
theorem stop_lt_iff_alive (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) (t : ℕ) :
    stopPath f B e t < B ↔ Alive (runPath f e) B t := by
  classical
  constructor
  · intro h s hs
    by_contra hcon
    push Not at hcon
    have hex : ∃ s, B ≤ runPath f e s := ⟨s, hcon⟩
    have hs0 : B ≤ runPath f e (Nat.find hex) := Nat.find_spec hex
    have hmin : ∀ s' < Nat.find hex, runPath f e s' < B :=
      fun s' hs' => not_le.mp (Nat.find_min hex hs')
    have hle : Nat.find hex ≤ t := le_trans (Nat.find_min' hex hcon) hs
    have heq := stop_eq_run_of_prior f B e (Nat.find hex) hmin
    have hfz := stop_frozen f B e hle (by rw [heq]; exact hs0)
    rw [hfz, heq] at h
    exact absurd h (not_lt.mpr hs0)
  · intro h
    rw [stop_eq_run_of_prior f B e t (fun s hs => h s (le_of_lt hs))]
    exact h t le_rfl

/-- Alarm by `N` (for the stopped run) iff the raw statistic reached `B` at some `t ≤ N`. -/
theorem alarm_iff (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) (N : ℕ) :
    B ≤ stopPath f B e N ↔ ∃ t ≤ N, B ≤ runPath f e t := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact absurd ((stop_lt_iff_alive f B e N).mpr hc) (not_lt.mpr h)
  · rintro ⟨t, ht, hBt⟩
    by_contra hc
    push Not at hc
    exact absurd ((stop_lt_iff_alive f B e N).mp hc t ht) (not_lt.mpr hBt)

/-- `0 ≤ τ ∧ t ≤ t`. -/
theorem clock_bounds (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) :
    ∀ t, 0 ≤ stopClock f B e t ∧ stopClock f B e t ≤ t
  | 0 => by simp
  | t + 1 => by
    obtain ⟨h0, h1⟩ := clock_bounds f B e t
    rw [stopClock_succ]
    push_cast
    split_ifs <;> constructor <;> linarith

/-- Without an alarm by `N`, the clock reads exactly `N`. -/
theorem clock_eq_of_lt (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) (N : ℕ)
    (h : stopPath f B e N < B) : stopClock f B e N = N := by
  have hall : ∀ s ≤ N, stopPath f B e s < B := by
    intro s hs
    by_contra hc
    push Not at hc
    rw [stop_frozen f B e hs hc] at h
    exact absurd h (not_lt.mpr hc)
  have key : ∀ n ≤ N, stopClock f B e n = n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [stopClock_succ, ite_eq_left (hall k (by omega)), ih (by omega)]
      push_cast
      ring
  exact key N le_rfl

open scoped Classical in
/-- The clock counts the alive times: `stopClock N = #{t < N : no alarm through t} = τ ∧ N`. -/
theorem clock_eq_sum (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → ℝ) (N : ℕ) :
    stopClock f B e N =
      ∑ t ∈ Finset.range N, (if Alive (runPath f e) B t then (1 : ℝ) else 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [stopClock_succ, Finset.sum_range_succ, ih]
    congr 1
    exact if_congr (stop_lt_iff_alive f B e n) rfl rfl

/-- SR statistic is nonnegative for nonnegative e-values. -/
theorem sr_run_nonneg (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t) : ∀ t, 0 ≤ runPath srStep e t
  | 0 => le_rfl
  | t + 1 => by
    rw [runPath_succ, srStep]
    have := sr_run_nonneg e he t
    exact mul_nonneg (he _) (by linarith)

/-- Stopped SR statistic is nonnegative for nonnegative e-values. -/
theorem sr_stop_nonneg (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t) (B : ℝ) :
    ∀ t, 0 ≤ stopPath srStep B e t
  | 0 => le_rfl
  | t + 1 => by
    have := sr_stop_nonneg e he B t
    rw [stopPath_succ]
    split_ifs
    · rw [srStep]; exact mul_nonneg (he _) (by linarith)
    · exact this

/-- `CUSUM ≤ SR` pathwise for nonnegative e-values. -/
theorem cusum_le_sr (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t) :
    ∀ t, runPath cuStep e t ≤ runPath srStep e t
  | 0 => le_rfl
  | t + 1 => by
    have ih := cusum_le_sr e he t
    have h0 := sr_run_nonneg e he t
    rw [runPath_succ, runPath_succ, cuStep, srStep]
    exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (he (t + 1))

/-- **`τ_CUSUM ≥ τ_SR` (pathwise).** SR alive ⇒ CUSUM alive at every time, hence
`τ_SR ∧ N ≤ τ_CUSUM ∧ N` for every horizon `N`. -/
theorem cusum_ge_sr_stopping_time (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t) (B : ℝ) :
    (∀ t, Alive (runPath srStep e) B t → Alive (runPath cuStep e) B t) ∧
    ∀ N, stopClock srStep B e N ≤ stopClock cuStep B e N := by
  classical
  have himp : ∀ t, Alive (runPath srStep e) B t → Alive (runPath cuStep e) B t :=
    fun t h s hs => lt_of_le_of_lt (cusum_le_sr e he s) (h s hs)
  refine ⟨himp, fun N => ?_⟩
  rw [clock_eq_sum, clock_eq_sum]
  apply Finset.sum_le_sum
  intro t _
  by_cases h : Alive (runPath srStep e) B t
  · rw [ite_eq_left h, ite_eq_left (himp t h)]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

/-- Pointwise ARL inequality: `B N ≤ N S_N + B (τ ∧ N)`. -/
theorem arl_pointwise (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t) {B : ℝ} (hB : 0 < B) (N : ℕ) :
    B * N ≤ N * stopPath srStep B e N + B * stopClock srStep B e N := by
  have hS := sr_stop_nonneg e he B N
  have hT := (clock_bounds srStep B e N).1
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  by_cases h : stopPath srStep B e N < B
  · rw [clock_eq_of_lt srStep B e N h]
    have := mul_nonneg hNn hS
    linarith
  · push Not at h
    have h1 := mul_le_mul_of_nonneg_left h hNn
    have h2 := mul_nonneg hB.le hT
    linarith

/-- Hot == Cold: replaying a stored prefix checkpoint then the surviving suffix equals cold
recompute, for any streaming step. -/
theorem hot_eq_cold_replay {σ α : Type*} (step : σ → α → σ) (s0 : σ) (pre suf : List α) :
    suf.foldl step (pre.foldl step s0) = (pre ++ suf).foldl step s0 := by
  rw [List.foldl_append]

/-- The recursion is the streaming fold over episodes `1, …, t`. -/
theorem runPath_eq_foldl (f : ℝ → ℝ → ℝ) (e : ℕ → ℝ) (t : ℕ) :
    runPath f e t = (List.range t).foldl (fun r i => f r (e (i + 1))) 0 := by
  induction t with
  | zero => rfl
  | succ n ih => rw [runPath_succ, ih, List.range_succ, List.foldl_append]; rfl

/-! ### Log-domain CUSUM and the V7-M28 contrast -/

/-- Log-domain CUSUM `ℓ_{t+1} = max(0, ℓ_t) + x_{t+1}` (`x = log e`). -/
def cuLog (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => max 0 (cuLog x t) + x (t + 1)

/-- Restart dominance: for ANY pre-change history `x 1 … x ν`, the log-CUSUM after `n ≥ 1`
post-change steps is at least the fresh-start sum. -/
theorem cusum_restart_dominance (x : ℕ → ℝ) (ν : ℕ) :
    ∀ n, 1 ≤ n → ∑ j ∈ Finset.range n, x (ν + j + 1) ≤ cuLog x (ν + n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    show ∑ j ∈ Finset.range 1, x (ν + j + 1) ≤ max 0 (cuLog x ν) + x (ν + 1)
    simp only [Finset.sum_range_one, add_zero]
    linarith [le_max_left 0 (cuLog x ν)]
  | succ k _ ih =>
    show ∑ j ∈ Finset.range (k + 1), x (ν + j + 1) ≤ max 0 (cuLog x (ν + k)) + x (ν + k + 1)
    rw [Finset.sum_range_succ]
    linarith [le_max_right 0 (cuLog x (ν + k))]

/-- CUSUM delay is independent of the onset and the pre-change history: with post-change
log-increments `≥ κ > 0`, the alarm `ℓ ≥ log B` is raised within `⌈log B / κ⌉₊` (at least one)
post-change steps, whatever happened before `ν`. -/
theorem cusum_delay_independent_of_prefix (x : ℕ → ℝ) (ν : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (hpost : ∀ j, κ ≤ x (ν + j + 1)) (L : ℝ) (n : ℕ) (hn1 : 1 ≤ n)
    (hn : ⌈L / κ⌉₊ ≤ n) : L ≤ cuLog x (ν + n) := by
  have hsum : (n : ℝ) * κ ≤ ∑ j ∈ Finset.range n, x (ν + j + 1) := by
    have := Finset.sum_le_sum (s := Finset.range n) (fun j _ => hpost j)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
  have hL : L ≤ n * κ := by
    rw [Nat.ceil_le, div_le_iff₀ hκ] at hn
    exact hn
  linarith [cusum_restart_dominance x ν n hn1]

/-- V7-M28 contrast (linear stall of the un-reset ledger): after `T₀` null steps of drift `-δ`
and post-change drift `+κ`, the cumulative log-wealth reaches `L` after `n` post-change steps
iff `L + T₀ δ ≤ n κ`: the delay grows linearly in `T₀`. -/
theorem unreset_linear_stall (x : ℕ → ℝ) (T₀ : ℕ) {δ κ : ℝ}
    (hpre : ∀ j < T₀, x (j + 1) = -δ) (hpost : ∀ j, x (T₀ + j + 1) = κ) (L : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (T₀ + n), x (j + 1) = -(T₀ * δ) + n * κ) ∧
    (L ≤ ∑ j ∈ Finset.range (T₀ + n), x (j + 1) ↔ L + T₀ * δ ≤ n * κ) := by
  have h1 : ∑ j ∈ Finset.range T₀, x (j + 1) = -(T₀ * δ) := by
    rw [Finset.sum_congr rfl (fun j hj => hpre j (Finset.mem_range.mp hj))]
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ∑ j ∈ Finset.range n, x (T₀ + j + 1) = n * κ := by
    rw [Finset.sum_congr rfl (fun j _ => hpost j)]
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hs : ∑ j ∈ Finset.range (T₀ + n), x (j + 1) = -(T₀ * δ) + n * κ := by
    rw [Finset.sum_range_add, h1, h2]
  refine ⟨hs, ?_⟩
  rw [hs]
  constructor <;> intro h <;> linarith

/-! ## Part B. Filtered probability space -/

section Measure

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- Exact null e-values on a filtered probability space (scope assumptions, all explicit). -/
structure NullEStream (μ : Measure Ω) (ℱ : Filtration ℕ m0) (e : ℕ → Ω → ℝ) : Prop where
  meas : ∀ t, Measurable[ℱ t] (e t)
  nonneg : ∀ t ω, 0 ≤ e t ω
  bdd : ∀ t, ∃ C, ∀ ω, e t ω ≤ C
  fair : ∀ t, μ[e (t + 1) | ℱ t] =ᵐ[μ] fun _ => (1 : ℝ)

/-- A step that preserves measurability with respect to every σ-algebra. -/
def MeasStep (Ω : Type*) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ (m : MeasurableSpace Ω) (a b : Ω → ℝ),
    Measurable[m] a → Measurable[m] b → Measurable[m] fun ω => f (a ω) (b ω)

theorem measStep_sr : MeasStep Ω srStep := fun _ _ _ ha hb => hb.mul (measurable_const.add ha)

theorem measStep_cu : MeasStep Ω cuStep := fun _ _ _ ha hb => hb.mul (measurable_const.max ha)

/-- The random statistic `ω ↦ X_t(ω)`. -/
def runProc (f : ℝ → ℝ → ℝ) (e : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  runPath f (fun s => e s ω) t

/-- The predictably stopped statistic `ω ↦ X_{τ ∧ t}(ω)`. -/
def stopProc (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  stopPath f B (fun s => e s ω) t

/-- The truncated alarm time `ω ↦ (τ ∧ t)(ω)`. -/
def clockProc (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  stopClock f B (fun s => e s ω) t

theorem runProc_succ (f : ℝ → ℝ → ℝ) (e : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    runProc f e (t + 1) ω = f (runProc f e t ω) (e (t + 1) ω) := rfl

theorem stopProc_succ (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    stopProc f B e (t + 1) ω =
      if stopProc f B e t ω < B then f (stopProc f B e t ω) (e (t + 1) ω)
      else stopProc f B e t ω := rfl

theorem clockProc_succ (f : ℝ → ℝ → ℝ) (B : ℝ) (e : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    clockProc f B e (t + 1) ω =
      clockProc f B e t ω + if stopProc f B e t ω < B then 1 else 0 := rfl

/-- All three processes are adapted. -/
theorem meas_procs (f : ℝ → ℝ → ℝ) (hf : MeasStep Ω f) (B : ℝ) (e : ℕ → Ω → ℝ)
    (he : ∀ t, Measurable[ℱ t] (e t)) (t : ℕ) :
    Measurable[ℱ t] (runProc f e t) ∧ Measurable[ℱ t] (stopProc f B e t) ∧
      Measurable[ℱ t] (clockProc f B e t) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · show Measurable[ℱ 0] fun _ => (0 : ℝ); exact measurable_const
    · show Measurable[ℱ 0] fun _ => (0 : ℝ); exact measurable_const
    · show Measurable[ℱ 0] fun _ => (0 : ℝ); exact measurable_const
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have mono : ℱ k ≤ ℱ (k + 1) := ℱ.mono (Nat.le_succ k)
    have h1' : Measurable[ℱ (k + 1)] (runProc f e k) := h1.mono mono le_rfl
    have h2' : Measurable[ℱ (k + 1)] (stopProc f B e k) := h2.mono mono le_rfl
    have h3' : Measurable[ℱ (k + 1)] (clockProc f B e k) := h3.mono mono le_rfl
    have hs : MeasurableSet[ℱ k] {ω | stopProc f B e k ω < B} :=
      measurableSet_lt h2 measurable_const
    have hset : MeasurableSet[ℱ (k + 1)] {ω | stopProc f B e k ω < B} := mono _ hs
    refine ⟨?_, ?_, ?_⟩
    · show Measurable[ℱ (k + 1)] fun ω => f (runProc f e k ω) (e (k + 1) ω)
      exact hf _ _ _ h1' (he (k + 1))
    · show Measurable[ℱ (k + 1)] fun ω =>
        if stopProc f B e k ω < B then f (stopProc f B e k ω) (e (k + 1) ω)
        else stopProc f B e k ω
      exact Measurable.ite hset (hf _ _ _ h2' (he (k + 1))) h2'
    · show Measurable[ℱ (k + 1)] fun ω =>
        clockProc f B e k ω + if stopProc f B e k ω < B then (1 : ℝ) else 0
      exact h3'.add (Measurable.ite hset measurable_const measurable_const)

/-- Bounded + adapted ⇒ integrable. -/
theorem integrable_of_bdd [IsFiniteMeasure μ] {t : ℕ} {X : Ω → ℝ} (hX : Measurable[ℱ t] X)
    {K : ℝ} (hK : ∀ ω, |X ω| ≤ K) : Integrable X μ :=
  (integrable_const K).mono' (hX.mono (ℱ.le t) le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hK ω)

theorem sr_run_bdd {e : ℕ → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ e t ω) (hbd : ∀ t, ∃ C, ∀ ω, e t ω ≤ C) :
    ∀ t, ∃ K, ∀ ω, 0 ≤ runProc srStep e t ω ∧ runProc srStep e t ω ≤ K
  | 0 => ⟨0, fun _ => ⟨le_rfl, le_rfl⟩⟩
  | t + 1 => by
    obtain ⟨K, hK⟩ := sr_run_bdd hnn hbd t
    obtain ⟨C, hC⟩ := hbd (t + 1)
    refine ⟨|C| * (1 + K), fun ω => ?_⟩
    obtain ⟨h0, h1⟩ := hK ω
    rw [runProc_succ, srStep]
    exact ⟨mul_nonneg (hnn _ ω) (by linarith),
      mul_le_mul ((hC ω).trans (le_abs_self C)) (by linarith) (by linarith) (abs_nonneg C)⟩

theorem sr_stop_bdd {e : ℕ → Ω → ℝ} (hnn : ∀ t ω, 0 ≤ e t ω) (hbd : ∀ t, ∃ C, ∀ ω, e t ω ≤ C)
    (B : ℝ) : ∀ t, ∃ K, ∀ ω, 0 ≤ stopProc srStep B e t ω ∧ stopProc srStep B e t ω ≤ K
  | 0 => ⟨0, fun _ => ⟨le_rfl, le_rfl⟩⟩
  | t + 1 => by
    obtain ⟨K, hK⟩ := sr_stop_bdd hnn hbd B t
    obtain ⟨C, hC⟩ := hbd (t + 1)
    refine ⟨max K (|C| * (1 + K)), fun ω => ?_⟩
    obtain ⟨h0, h1⟩ := hK ω
    rw [stopProc_succ]
    split_ifs
    · rw [srStep]
      exact ⟨mul_nonneg (hnn _ ω) (by linarith),
        le_trans (mul_le_mul ((hC ω).trans (le_abs_self C)) (by linarith) (by linarith)
          (abs_nonneg C)) (le_max_right _ _)⟩
    · exact ⟨h0, le_trans h1 (le_max_left _ _)⟩

theorem NullEStream.integrable [IsFiniteMeasure μ] {e : ℕ → Ω → ℝ} (he : NullEStream μ ℱ e)
    (t : ℕ) : Integrable (e t) μ := by
  obtain ⟨C, hC⟩ := he.bdd t
  exact integrable_of_bdd (he.meas t) (K := |C|) fun ω => by
    rw [abs_of_nonneg (he.nonneg t ω)]; exact (hC ω).trans (le_abs_self C)

/-- **Compensated e-increment lemma.** If `X_{t+1} = X_t + (e_{t+1} - 1) g_t` with `g_t`
bounded and `ℱ_t`-measurable (predictable), then `X` is a martingale. -/
theorem martingale_of_eIncrement [IsFiniteMeasure μ] {e : ℕ → Ω → ℝ} (he : NullEStream μ ℱ e)
    {X g : ℕ → Ω → ℝ} (hX : ∀ t, Measurable[ℱ t] (X t)) (hXb : ∀ t, ∃ K, ∀ ω, |X t ω| ≤ K)
    (hg : ∀ t, Measurable[ℱ t] (g t)) (hgb : ∀ t, ∃ K, ∀ ω, |g t ω| ≤ K)
    (hstep : ∀ t ω, X (t + 1) ω = X t ω + (e (t + 1) ω - 1) * g t ω) :
    Martingale X ℱ μ := by
  have hXint : ∀ t, Integrable (X t) μ := fun t => by
    obtain ⟨K, hK⟩ := hXb t
    exact integrable_of_bdd (hX t) hK
  refine martingale_of_condExp_sub_eq_zero_nat (fun t => (hX t).stronglyMeasurable) hXint
    (fun t => ?_)
  obtain ⟨Kg, hKg⟩ := hgb t
  have hgint : Integrable (g t) μ := integrable_of_bdd (hg t) hKg
  have heint : Integrable (e (t + 1)) μ := he.integrable (t + 1)
  have hgsm : StronglyMeasurable[ℱ t] (g t) := (hg t).stronglyMeasurable
  have hprod : Integrable (e (t + 1) * g t) μ :=
    heint.mul_bdd ((hg t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hKg ω)
  have hdiff : X (t + 1) - X t = e (t + 1) * g t - g t := by
    funext ω
    simp only [Pi.sub_apply, Pi.mul_apply, hstep]
    ring
  rw [hdiff]
  have h1 := condExp_sub hprod hgint (ℱ t)
  have h2 := condExp_mul_of_stronglyMeasurable_right hgsm hprod heint
  have h3 : μ[g t | ℱ t] = g t := condExp_of_stronglyMeasurable (ℱ.le t) hgsm hgint
  filter_upwards [h1, h2, he.fair t] with ω hω1 hω2 hω3
  rw [hω1, Pi.sub_apply, hω2, h3, Pi.mul_apply, hω3]
  simp

/-- **`R_t − t` is an exact zero-mean null martingale.** -/
theorem sr_minus_t_martingale [IsFiniteMeasure μ] {e : ℕ → Ω → ℝ} (he : NullEStream μ ℱ e) :
    Martingale (fun t ω => runProc srStep e t ω - t) ℱ μ := by
  refine martingale_of_eIncrement he (g := fun t ω => 1 + runProc srStep e t ω)
    (fun t => (meas_procs srStep measStep_sr 0 e he.meas t).1.sub measurable_const)
    (fun t => ?_)
    (fun t => measurable_const.add (meas_procs srStep measStep_sr 0 e he.meas t).1)
    (fun t => ?_) (fun t ω => ?_)
  · obtain ⟨K, hK⟩ := sr_run_bdd he.nonneg he.bdd t
    refine ⟨K + t, fun ω => ?_⟩
    obtain ⟨h0, h1⟩ := hK ω
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨K, hK⟩ := sr_run_bdd he.nonneg he.bdd t
    refine ⟨1 + K, fun ω => ?_⟩
    obtain ⟨h0, h1⟩ := hK ω
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · show runProc srStep e (t + 1) ω - ((t + 1 : ℕ) : ℝ) =
      (runProc srStep e t ω - (t : ℝ)) + (e (t + 1) ω - 1) * (1 + runProc srStep e t ω)
    rw [runProc_succ, srStep]
    push_cast
    ring

/-- **Predictable optional stopping:** `S_t − (τ ∧ t)` is a martingale. -/
theorem stopped_sr_martingale [IsFiniteMeasure μ] {e : ℕ → Ω → ℝ} (he : NullEStream μ ℱ e)
    (B : ℝ) :
    Martingale (fun t ω => stopProc srStep B e t ω - clockProc srStep B e t ω) ℱ μ := by
  refine martingale_of_eIncrement he
    (g := fun t ω => if stopProc srStep B e t ω < B then 1 + stopProc srStep B e t ω else 0)
    (fun t => (meas_procs srStep measStep_sr B e he.meas t).2.1.sub
      (meas_procs srStep measStep_sr B e he.meas t).2.2)
    (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun t ω => ?_)
  · obtain ⟨K, hK⟩ := sr_stop_bdd he.nonneg he.bdd B t
    refine ⟨K + t, fun ω => ?_⟩
    obtain ⟨h0, h1⟩ := hK ω
    obtain ⟨c0, c1⟩ := clock_bounds srStep B (fun s => e s ω) t
    have c0' : 0 ≤ clockProc srStep B e t ω := c0
    have c1' : clockProc srStep B e t ω ≤ t := c1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hS := (meas_procs srStep measStep_sr B e he.meas t).2.1
    exact Measurable.ite (measurableSet_lt hS measurable_const)
      (measurable_const.add hS) measurable_const
  · obtain ⟨K, hK⟩ := sr_stop_bdd he.nonneg he.bdd B t
    refine ⟨1 + K, fun ω => ?_⟩
    obtain ⟨h0, h1⟩ := hK ω
    show |(if stopProc srStep B e t ω < B then 1 + stopProc srStep B e t ω else 0)| ≤ 1 + K
    split_ifs
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_zero]; linarith
  · show stopProc srStep B e (t + 1) ω - clockProc srStep B e (t + 1) ω =
      (stopProc srStep B e t ω - clockProc srStep B e t ω) + (e (t + 1) ω - 1) *
        (if stopProc srStep B e t ω < B then 1 + stopProc srStep B e t ω else 0)
    rw [stopProc_succ, clockProc_succ]
    split_ifs
    · rw [srStep]; ring
    · ring

theorem sr_stop_integrable [IsFiniteMeasure μ] {e : ℕ → Ω → ℝ} (he : NullEStream μ ℱ e)
    (B : ℝ) (N : ℕ) : Integrable (stopProc srStep B e N) μ := by
  obtain ⟨K, hK⟩ := sr_stop_bdd he.nonneg he.bdd B N
  exact integrable_of_bdd (meas_procs srStep measStep_sr B e he.meas N).2.1 (K := K)
    fun ω => by rw [abs_of_nonneg (hK ω).1]; exact (hK ω).2

theorem clock_integrable [IsFiniteMeasure μ] (f : ℝ → ℝ → ℝ) (hf : MeasStep Ω f) (B : ℝ)
    {e : ℕ → Ω → ℝ} (hem : ∀ t, Measurable[ℱ t] (e t)) (N : ℕ) :
    Integrable (clockProc f B e N) μ :=
  integrable_of_bdd (meas_procs f hf B e hem N).2.2 (K := N) fun ω => by
    obtain ⟨c0, c1⟩ := clock_bounds f B (fun s => e s ω) N
    show |stopClock f B (fun s => e s ω) N| ≤ N
    rw [abs_of_nonneg c0]; exact c1

/-- **Optional stopping identity:** `E[S_{τ∧N}] = E[τ ∧ N]`. -/
theorem stopped_sr_optional_stopping [IsProbabilityMeasure μ] {e : ℕ → Ω → ℝ}
    (he : NullEStream μ ℱ e) (B : ℝ) (N : ℕ) :
    ∫ ω, stopProc srStep B e N ω ∂μ = ∫ ω, clockProc srStep B e N ω ∂μ := by
  have h := (stopped_sr_martingale he B).setIntegral_eq (Nat.zero_le N) MeasurableSet.univ
  simp only [setIntegral_univ] at h
  have h0 : ∫ ω, (stopProc srStep B e 0 ω - clockProc srStep B e 0 ω) ∂μ = 0 := by
    simp [stopProc, clockProc]
  rw [h0, integral_sub (sr_stop_integrable he B N)
    (clock_integrable srStep measStep_sr B he.meas N)] at h
  linarith

/-- **Doob finite-horizon false-birth bound:** `P₀(max_{t≤N} R_t ≥ B) ≤ N / B`. -/
theorem doob_horizon_false_birth_le_N_div_B [IsProbabilityMeasure μ] {e : ℕ → Ω → ℝ}
    (he : NullEStream μ ℱ e) {B : ℝ} (hB : 0 < B) (N : ℕ) :
    μ.real {ω | ∃ t ≤ N, B ≤ runProc srStep e t ω} ≤ N / B := by
  have hset : {ω | ∃ t ≤ N, B ≤ runProc srStep e t ω} = {ω | B ≤ stopProc srStep B e N ω} := by
    ext ω
    exact (alarm_iff srStep B (fun s => e s ω) N).symm
  rw [hset, le_div_iff₀ hB]
  have hmk : B * μ.real {ω | B ≤ stopProc srStep B e N ω} ≤ ∫ ω, stopProc srStep B e N ω ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all _ fun ω => sr_stop_nonneg (fun s => e s ω) (fun s => he.nonneg s ω) B N)
      (sr_stop_integrable he B N) B
  rw [stopped_sr_optional_stopping he B N] at hmk
  have hclk : ∫ ω, clockProc srStep B e N ω ∂μ ≤ N := by
    calc ∫ ω, clockProc srStep B e N ω ∂μ ≤ ∫ _ω, (N : ℝ) ∂μ :=
          integral_mono (clock_integrable srStep measStep_sr B he.meas N) (integrable_const _)
            fun ω => (clock_bounds srStep B (fun s => e s ω) N).2
      _ = N := by simp
  linarith

/-- **ARL ≥ B (Shiryaev–Roberts).** `E₀[τ_SR] = sup_N E₀[τ_SR ∧ N] ≥ B`: every uniform upper
bound `C` on the truncated ARLs satisfies `B ≤ C`. No assumption that `τ < ∞` a.s. -/
theorem renewal_arl_ge_B [IsProbabilityMeasure μ] {e : ℕ → Ω → ℝ} (he : NullEStream μ ℱ e)
    {B : ℝ} (hB : 0 < B) (C : ℝ) (hC : ∀ N : ℕ, ∫ ω, clockProc srStep B e N ω ∂μ ≤ C) :
    B ≤ C := by
  have hS := fun N => sr_stop_integrable he B N
  have hT := fun N => clock_integrable (μ := μ) srStep measStep_sr B he.meas N
  have key : ∀ N : ℕ, B * N ≤ C * (N + B) := by
    intro N
    have hmono : ∫ _ω, B * (N : ℝ) ∂μ ≤
        ∫ ω, ((N : ℝ) * stopProc srStep B e N ω + B * clockProc srStep B e N ω) ∂μ :=
      integral_mono (integrable_const _) (((hS N).const_mul (N : ℝ)).add ((hT N).const_mul B))
        fun ω => arl_pointwise (fun s => e s ω) (fun s => he.nonneg s ω) hB N
    rw [integral_const, integral_add ((hS N).const_mul _) ((hT N).const_mul _),
      integral_const_mul, integral_const_mul, stopped_sr_optional_stopping he B N] at hmono
    simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
    have hNB : (0 : ℝ) ≤ N + B := by have := Nat.cast_nonneg (α := ℝ) N; linarith
    have := mul_le_mul_of_nonneg_left (hC N) hNB
    linarith
  have hC0 : 0 ≤ C := le_trans
    (integral_nonneg fun ω => (clock_bounds srStep B (fun s => e s ω) 0).1) (hC 0)
  by_contra hlt
  push Not at hlt
  have hBC : 0 < B - C := sub_pos.mpr hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (B * C / (B - C))
  have h2 : B * C < N * (B - C) := by rwa [div_lt_iff₀ hBC] at hN
  have h1 := key N
  nlinarith

/-- **CUSUM inherits the ARL bound** through `τ_CUSUM ≥ τ_SR`. -/
theorem cusum_arl_ge_B [IsProbabilityMeasure μ] {e : ℕ → Ω → ℝ} (he : NullEStream μ ℱ e)
    {B : ℝ} (hB : 0 < B) (C : ℝ) (hC : ∀ N : ℕ, ∫ ω, clockProc cuStep B e N ω ∂μ ≤ C) :
    B ≤ C :=
  renewal_arl_ge_B he hB C fun N => le_trans
    (integral_mono (clock_integrable srStep measStep_sr B he.meas N)
      (clock_integrable cuStep measStep_cu B he.meas N)
      fun ω => (cusum_ge_sr_stopping_time (fun s => e s ω) (fun s => he.nonneg s ω) B).2 N)
    (hC N)

/-- **Horizon-Priced Renewal Law (Upper == Lower).** Lifetime level `α` over a finite horizon
`N` is bought with `B = N/α`:
1. false births by `N` have probability `≤ α` (Doob, Upper);
2. `B = N/α` is the exact (least) threshold whose Doob certificate meets `α` (Lower);
3. on the mean-drift path (`κ` nats per post-change episode) the first crossing of
   `log(N/α)` happens at exactly `⌈log(N/α)/κ⌉₊` episodes, squeezed between `log(N/α)/κ` and
   `log(N/α)/κ + 1` (additive `O(1)`);
4. the price is additive in the horizon: `log(N/α) = log N + log(1/α)`
   (versus V7-M28's linear `Ω(T₀)` stall, `unreset_linear_stall`). -/
theorem horizon_priced_renewal_upper_eq_lower [IsProbabilityMeasure μ] {e : ℕ → Ω → ℝ}
    (he : NullEStream μ ℱ e) (N : ℕ) (hN : 1 ≤ N) {α κ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hκ : 0 < κ) :
    μ.real {ω | ∃ t ≤ N, (N : ℝ) / α ≤ runProc srStep e t ω} ≤ α ∧
    (∀ B : ℝ, 0 < B → ((N : ℝ) / B ≤ α ↔ (N : ℝ) / α ≤ B)) ∧
    (∀ n : ℕ, Real.log ((N : ℝ) / α) ≤ n * κ ↔ ⌈Real.log ((N : ℝ) / α) / κ⌉₊ ≤ n) ∧
    Real.log ((N : ℝ) / α) / κ ≤ ⌈Real.log ((N : ℝ) / α) / κ⌉₊ ∧
    (⌈Real.log ((N : ℝ) / α) / κ⌉₊ : ℝ) < Real.log ((N : ℝ) / α) / κ + 1 ∧
    Real.log ((N : ℝ) / α) = Real.log N + Real.log (1 / α) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hBpos : 0 < (N : ℝ) / α := div_pos (by linarith) hα0
  have hge1 : 1 ≤ (N : ℝ) / α := (one_le_div hα0).mpr (by linarith)
  have hL0 : 0 ≤ Real.log ((N : ℝ) / α) / κ := div_nonneg (Real.log_nonneg hge1) hκ.le
  refine ⟨?_, ?_, ?_, Nat.le_ceil _, Nat.ceil_lt_add_one hL0, ?_⟩
  · have h := doob_horizon_false_birth_le_N_div_B he hBpos N
    have heq : (N : ℝ) / ((N : ℝ) / α) = α := by field_simp
    rw [heq] at h
    exact h
  · intro B hB
    rw [div_le_iff₀ hB, div_le_iff₀ hα0, mul_comm]
  · intro n
    rw [Nat.ceil_le, div_le_iff₀ hκ]
  · rw [div_eq_mul_one_div, Real.log_mul hNr (one_div_pos.mpr hα0).ne']

/-! ## Part C. Witnesses and countermodels -/

/-- Witness 1 (anti-vacuity): unit e-values are an exact null e-stream on EVERY filtered
probability space. -/
theorem witness_unit_null [IsFiniteMeasure μ] :
    NullEStream μ ℱ (fun _ _ => (1 : ℝ)) where
  meas _ := measurable_const
  nonneg _ _ := zero_le_one
  bdd _ := ⟨1, fun _ => le_rfl⟩
  fair t := by
    show μ[fun _ => (1 : ℝ) | ℱ t] =ᵐ[μ] fun _ => (1 : ℝ)
    rw [condExp_const (ℱ.le t)]

theorem unit_run (t : ℕ) : runPath srStep (fun _ => 1) t = t := by
  induction t with
  | zero => simp
  | succ n ih => rw [runPath_succ, ih, srStep]; push_cast; ring

theorem unit_stop (m : ℕ) : ∀ t,
    stopPath srStep m (fun _ => 1) t = ((min t m : ℕ) : ℝ) ∧
    stopClock srStep m (fun _ => 1) t = ((min t m : ℕ) : ℝ)
  | 0 => by simp
  | t + 1 => by
    obtain ⟨h1, h2⟩ := unit_stop m t
    rw [stopPath_succ, stopClock_succ, h1, h2]
    by_cases ht : t < m
    · have hlt : ((min t m : ℕ) : ℝ) < m := by
        rw [Nat.min_eq_left ht.le]; exact_mod_cast ht
      rw [ite_eq_left hlt, ite_eq_left hlt, Nat.min_eq_left ht.le, Nat.min_eq_left (Nat.succ_le_of_lt ht)]
      constructor
      · rw [srStep, one_mul]; push_cast; ring
      · push_cast; ring
    · push Not at ht
      have hge : ¬ ((min t m : ℕ) : ℝ) < m := by rw [Nat.min_eq_right ht]; exact lt_irrefl _
      rw [ite_eq_right hge, ite_eq_right hge, Nat.min_eq_right ht, Nat.min_eq_right (Nat.le_succ_of_le ht)]
      simp

/-- Witness 2 (sharpness of ARL ≥ B, Upper == Lower): for unit e-values and integer `B = m`,
the ARL is EXACTLY `m`: `B` is a lower bound for every uniform truncated-ARL bound, and `m`
itself is such a bound, attained at `N = m`. -/
theorem witness_arl_exact [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m) :
    NullEStream μ ℱ (fun _ _ => (1 : ℝ)) ∧
    (∀ C : ℝ, (∀ N : ℕ, ∫ ω, clockProc srStep m (fun _ _ => (1 : ℝ)) N ω ∂μ ≤ C) →
      (m : ℝ) ≤ C) ∧
    (∀ N : ℕ, ∫ ω, clockProc (Ω := Ω) srStep m (fun _ _ => (1 : ℝ)) N ω ∂μ ≤ m) ∧
    ∫ ω, clockProc (Ω := Ω) srStep m (fun _ _ => (1 : ℝ)) m ω ∂μ = m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hclk : ∀ N (ω : Ω), clockProc srStep m (fun _ _ => (1 : ℝ)) N ω = ((min N m : ℕ) : ℝ) :=
    fun N _ => (unit_stop m N).2
  refine ⟨witness_unit_null, fun C hC => renewal_arl_ge_B (ℱ := ℱ) witness_unit_null hmpos C hC,
    fun N => ?_, ?_⟩
  · simp only [hclk, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact_mod_cast Nat.min_le_right N m
  · simp only [hclk, integral_const, probReal_univ, smul_eq_mul, one_mul, min_self]

/-- Witness 3 (sharpness of Doob's `N/B`): unit e-values with `B = N` give false-birth
probability exactly `1 = N / B`. -/
theorem witness_doob_tight [IsProbabilityMeasure μ] (N : ℕ) (hN : 1 ≤ N) :
    μ.real {ω : Ω | ∃ t ≤ N, (N : ℝ) ≤ runProc srStep (fun _ _ => (1 : ℝ)) t ω} =
      (N : ℝ) / N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have huniv : {ω : Ω | ∃ t ≤ N, (N : ℝ) ≤ runProc srStep (fun _ _ => (1 : ℝ)) t ω} =
      Set.univ := Set.eq_univ_of_forall fun ω => ⟨N, le_rfl, by
        show (N : ℝ) ≤ runPath srStep (fun _ => 1) N
        rw [unit_run]⟩
  rw [huniv, probReal_univ, div_self hNr]

/-- Countermodel 1 (fairness is necessary): `e ≡ 4` is measurable, nonnegative and bounded,
but not fair; Doob fails (`P(alarm by 1 at B = 2) = 1 > 1/2 = N/B`), the ARL bound fails
(`E[τ ∧ N] ≤ 1 < 2 = B` for every `N`), and hence `e ≡ 4` is not a null e-stream. -/
theorem countermodel_fairness_needed [IsProbabilityMeasure μ] :
    μ.real {ω : Ω | ∃ t ≤ 1, (2 : ℝ) ≤ runProc srStep (fun _ _ => (4 : ℝ)) t ω} = 1 ∧
    (1 : ℝ) / 2 < 1 ∧
    (∀ N : ℕ, ∫ ω, clockProc (Ω := Ω) srStep 2 (fun _ _ => (4 : ℝ)) N ω ∂μ ≤ 1) ∧
    ¬ NullEStream μ ℱ (fun _ _ => (4 : ℝ)) := by
  have huniv : {ω : Ω | ∃ t ≤ 1, (2 : ℝ) ≤ runProc srStep (fun _ _ => (4 : ℝ)) t ω} =
      Set.univ := Set.eq_univ_of_forall fun _ => ⟨1, le_rfl, by
        show (2 : ℝ) ≤ 4 * (1 + 0)
        norm_num⟩
  have hfrozen : ∀ n : ℕ, stopPath srStep 2 (fun _ => (4 : ℝ)) (n + 1) = 4 ∧
      stopClock srStep 2 (fun _ => (4 : ℝ)) (n + 1) = 1 := by
    intro n
    induction n with
    | zero =>
      rw [stopPath_succ, stopClock_succ]
      norm_num [srStep]
    | succ k ih =>
      rw [stopPath_succ, stopClock_succ, ih.1, ih.2]
      norm_num
  have hclk : ∀ N (ω : Ω), clockProc srStep 2 (fun _ _ => (4 : ℝ)) N ω ≤ 1 := by
    intro N _
    cases N with
    | zero => show stopClock srStep 2 (fun _ => (4 : ℝ)) 0 ≤ 1; simp
    | succ n => show stopClock srStep 2 (fun _ => (4 : ℝ)) (n + 1) ≤ 1; rw [(hfrozen n).2]
  have hP : μ.real {ω : Ω | ∃ t ≤ 1, (2 : ℝ) ≤ runProc srStep (fun _ _ => (4 : ℝ)) t ω} = 1 := by
    rw [huniv, probReal_univ]
  refine ⟨hP, by norm_num, fun N => ?_, fun hnull => ?_⟩
  · calc ∫ ω, clockProc (Ω := Ω) srStep 2 (fun _ _ => (4 : ℝ)) N ω ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
          integral_mono (clock_integrable (ℱ := ℱ) srStep measStep_sr 2
            (fun _ => measurable_const) N) (integrable_const _) (hclk N)
      _ = 1 := by simp
  · have h := doob_horizon_false_birth_le_N_div_B hnull (B := 2) (by norm_num) 1
    rw [hP] at h
    norm_num at h

/-- Countermodel 2 (nonnegativity is necessary for `CUSUM ≤ SR`): with `e₁ = 2, e₂ = -1`,
`SR₂ = -3 < -2 = CUSUM₂`. -/
theorem countermodel_nonneg_needed :
    runPath srStep (fun t => if t = 1 then 2 else if t = 2 then -1 else 0) 2 <
      runPath cuStep (fun t => if t = 1 then 2 else if t = 2 then -1 else 0) 2 := by
  show (-1 : ℝ) * (1 + 2 * (1 + 0)) < (-1) * max 1 (2 * max 1 0)
  norm_num

/-- Countermodel 3 (honest V7-M28 boundary): renewal detectors are ARL-valid but NOT
lifetime-α-valid. With unit null e-values, for every threshold `B` the SR detector alarms
with probability one, so no `α < 1` lifetime budget holds. -/
theorem countermodel_lifetime_level [IsProbabilityMeasure μ] (B α : ℝ) (hα : α < 1) :
    NullEStream μ ℱ (fun _ _ => (1 : ℝ)) ∧
    α < μ.real {ω : Ω | ∃ t, B ≤ runProc srStep (fun _ _ => (1 : ℝ)) t ω} := by
  refine ⟨witness_unit_null, ?_⟩
  have huniv : {ω : Ω | ∃ t, B ≤ runProc srStep (fun _ _ => (1 : ℝ)) t ω} = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨⌈B⌉₊, by
      show B ≤ runPath srStep (fun _ => 1) ⌈B⌉₊
      rw [unit_run]
      exact Nat.le_ceil B⟩
  rw [huniv, probReal_univ]
  exact hα

end Measure


/-! ### Witness 4: a genuinely random fair e-value on a fair coin -/

/-- Fair coin on `Bool`. -/
def coin : Measure Bool :=
  (PMF.ofFintype (fun _ => (1 : ENNReal) / 2) (by
    rw [Fintype.sum_bool]
    exact ENNReal.add_halves 1)).toMeasure

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

/-- `ℱ₀ = ⊥` (nothing observed yet), `ℱ_t` = the coin for `t ≥ 1`. -/
def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq t := if t = 0 then ⊥ else inferInstance
  mono' := by
    intro i j hij
    show (if i = 0 then ⊥ else (inferInstance : MeasurableSpace Bool)) ≤
      (if j = 0 then ⊥ else (inferInstance : MeasurableSpace Bool))
    split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' := by
    intro t
    show (if t = 0 then ⊥ else (inferInstance : MeasurableSpace Bool)) ≤ _
    split_ifs <;> first | exact bot_le | exact le_rfl

/-- `e₁ ∈ {3/2, 1/2}` with probability `1/2` each, `e_t = 1` otherwise. -/
def coinE (t : ℕ) (ω : Bool) : ℝ := if t = 1 then (if ω then 3 / 2 else 1 / 2) else 1

theorem coin_integral_e1 : ∫ ω, coinE 1 ω ∂coin = 1 := by
  unfold coin
  rw [PMF.integral_eq_sum]
  simp [coinE, PMF.ofFintype_apply]
  norm_num

theorem coin_real_true : coin.real {true} = 1 / 2 := by
  unfold coin
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.ofFintype_apply]

/-- Witness 4 (random realizability): the fair-coin e-value is an exact null e-stream with a
non-degenerate first e-value, and the SR false-birth probability by `N = 1` at `B = 3/2` is
exactly `1/2`, within Doob's `N/B = 2/3`. -/
theorem witness_coin :
    NullEStream coin coinFiltration coinE ∧ coinE 1 true ≠ coinE 1 false ∧
    coin.real {ω | ∃ t ≤ 1, (3 / 2 : ℝ) ≤ runProc srStep coinE t ω} = 1 / 2 ∧
    (1 / 2 : ℝ) ≤ ((1 : ℕ) : ℝ) / (3 / 2 : ℝ) := by
  have h0 : coinE 0 = fun _ => (1 : ℝ) := by funext ω; simp [coinE]
  have hnull : NullEStream coin coinFiltration coinE :=
    { meas := fun t => by
        cases t with
        | zero =>
          rw [h0]
          exact measurable_const
        | succ n =>
          show Measurable[(inferInstance : MeasurableSpace Bool)] (coinE (n + 1))
          exact measurable_of_countable _
      nonneg := fun t ω => by unfold coinE; split_ifs <;> norm_num
      bdd := fun _ => ⟨3 / 2, fun ω => by unfold coinE; split_ifs <;> norm_num⟩
      fair := fun t => by
        cases t with
        | zero =>
          show coin[coinE 1 | ⊥] =ᵐ[coin] fun _ => (1 : ℝ)
          rw [condExp_bot']
          refine ae_of_all _ fun _ => ?_
          show (coin.real Set.univ)⁻¹ • ∫ ω, coinE 1 ω ∂coin = 1
          rw [probReal_univ, coin_integral_e1]
          norm_num
        | succ n =>
          have h : coinE (n + 1 + 1) = fun _ => (1 : ℝ) := by funext ω; simp [coinE]
          rw [h, condExp_const (coinFiltration.le _)] }
  have hset : {ω | ∃ t ≤ 1, (3 / 2 : ℝ) ≤ runProc srStep coinE t ω} = {true} := by
    ext ω
    constructor
    · rintro ⟨t, ht, h⟩
      interval_cases t
      · change (3 / 2 : ℝ) ≤ 0 at h
        norm_num at h
      · change (3 / 2 : ℝ) ≤ coinE 1 ω * (1 + 0) at h
        cases ω
        · norm_num [coinE] at h
        · exact Set.mem_singleton _
    · intro hω
      rw [Set.mem_singleton_iff] at hω
      subst hω
      exact ⟨1, le_rfl, by
        change (3 / 2 : ℝ) ≤ coinE 1 true * (1 + 0)
        norm_num [coinE]⟩
  refine ⟨hnull, by norm_num [coinE], ?_, by norm_num⟩
  rw [hset, coin_real_true]

end

end Jubilee.V8.M27
