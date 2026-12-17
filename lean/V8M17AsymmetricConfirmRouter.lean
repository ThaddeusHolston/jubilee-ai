import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# V8-M17 (Pillar O3): asymmetric, non-lattice probe channels for the singleton router

The Stage-1 scouts (V8-C03, V8-A03) proved the O3A confirm phase only for a binary
symmetric probe channel, where every probe moves the leader's log-likelihood ratio by
exactly `+L` or `-L` (a lattice walk with zero overshoot). This module drops both
symmetry and the lattice.

* **Channel.** A finite answer alphabet `Fin r`. Under the null (the probed label is
  wrong, or the query is null/OOD) letter `o` has probability `P o`; under the truth it
  has probability `T o`. False-positive and false-negative rates are arbitrary and
  unrelated. The router adds an integer jump `w o` to the probed label's score. The true
  log-likelihood jumps `log (T o / P o)` may be irrational and pairwise incommensurable
  (non-lattice); the integer jumps are a quantization of them.
* **Calibration.** `Calibrated P w ρ` says `ρ > 1` and `∑ P o * ρ ^ (w o) ≤ 1`, i.e.
  `ρ ^ score` is a nonnegative supermartingale under the null.

Main results (all `[PROVED in Lean 4]`, standard axioms only):

1. `asymmetric_confirm_false_accept_bound`: with `G = ⌈log (K/α) / log ρ⌉`, every
   wrong label (each with its own calibrated null law) is accepted within any horizon
   with probability at most `α / K`; summed over `K` rivals, at most `α`. Overshoot
   past `G` is allowed; no lattice hypothesis is used.
2. `singleton_wald_additive_envelope`: Wald's identity holds exactly for the truncated
   stopped walk, and `drift * E[τ ∧ n] ≤ G - 1 + W`, hence
   `E[τ ∧ n] ≤ log (K/α) / (drift * log ρ) + W / drift` for every horizon `n`,
   where `W` is the largest integer jump. `overshoot_term_necessary` shows that the
   additive `W` term cannot be dropped once jumps exceed one.
3. `quantized_rate_le_kl`: no calibrated integer quantization beats the information
   rate, `drift * log ρ ≤ KL(T ‖ P)`; `null_drift_nonpos` is its null corollary.
4. `safety_and_null_preserved_every_step`: in the guarded router, every ACCEPT is
   preceded only by clean guard readings (no veto, null certificate passed) at every
   consulted step, including the accepting one; a query whose null certificate never
   passes is never accepted, whatever the answers and scores; a veto returns SAFETY
   at once, even if the threshold is already met.
5. `uncalibrated_threshold_countermodel`: a threshold calibrated for an assumed
   BSC(1/4) is violated (`1/4 > 1/9`) on a channel whose real false-positive rate is
   `1/2`. Calibration is a necessary hypothesis of (1).

Scope (Proverbs 30, zero overclaim):
* Probabilities here are exact finite-horizon recursions on the score, not measure
  theory. The bound for `K` rivals is a union bound over each rival's own walk. Its use
  for an adaptive schedule needs the fresh-answer assumption that the answers to a
  label's probes are i.i.d. under that label's law whatever the schedule. That is an
  assumption, not proved here.
* The envelope covers the confirm walk of the probed true label. Probes spent on wrong
  leaders before the truth leads are an additive overhead that is `[EMPIRICAL CPU]`
  in `verify.py`, not proved here.
* SAFETY / null preservation is a property of the control flow. A null certificate is
  only as sound as the detector that produces it. Detector quality is not modelled.
-/

set_option autoImplicit false

open Real Finset

noncomputable section

namespace V8M17

/-! ## 1. Null acceptance under a calibrated integer quantization -/

/-- Probability that a wrong label (null law `P`, integer jumps `w`) reaches score `G`
within `n` probes, started from score `z`. Acceptance is absorbing. -/
def nullAccept {r : ℕ} (P : Fin r → ℝ) (w : Fin r → ℤ) (G : ℤ) : ℕ → ℤ → ℝ
  | 0, z => if G ≤ z then 1 else 0
  | n + 1, z => if G ≤ z then 1 else ∑ o, P o * nullAccept P w G n (z + w o)

/-- `ρ ^ score` is a supermartingale under the null law `P`. -/
structure Calibrated {r : ℕ} (P : Fin r → ℝ) (w : Fin r → ℤ) (ρ : ℝ) : Prop where
  base : 1 < ρ
  nonneg : ∀ o, 0 ≤ P o
  super : ∑ o, P o * ρ ^ (w o) ≤ 1

/-- Finite-horizon Ville inequality with arbitrary overshoot. -/
theorem nullAccept_le_zpow {r : ℕ} {P : Fin r → ℝ} {w : Fin r → ℤ} {ρ : ℝ}
    (h : Calibrated P w ρ) (G : ℤ) (n : ℕ) (z : ℤ) :
    nullAccept P w G n z ≤ ρ ^ (z - G) := by
  have hρ0 : 0 < ρ := lt_trans one_pos h.base
  induction n generalizing z with
  | zero =>
    simp only [nullAccept]
    split_ifs with hz
    · exact one_le_zpow₀ h.base.le (by omega)
    · exact (zpow_pos hρ0 _).le
  | succ n ih =>
    simp only [nullAccept]
    split_ifs with hz
    · exact one_le_zpow₀ h.base.le (by omega)
    · calc ∑ o, P o * nullAccept P w G n (z + w o)
            ≤ ∑ o, P o * ρ ^ (z + w o - G) :=
              Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih _) (h.nonneg o)
        _ = ρ ^ (z - G) * ∑ o, P o * ρ ^ (w o) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun o _ => ?_
              rw [show z + w o - G = (z - G) + w o by ring, zpow_add₀ hρ0.ne']
              ring
        _ ≤ ρ ^ (z - G) * 1 := mul_le_mul_of_nonneg_left h.super (zpow_pos hρ0 _).le
        _ = ρ ^ (z - G) := mul_one _

/-- Integer confirmation threshold `G = ⌈log (K/α) / log ρ⌉`. -/
def thr (ρ K α : ℝ) : ℤ := ⌈log (K / α) / log ρ⌉

theorem thr_spec {ρ K α : ℝ} (hρ : 1 < ρ) (hK : 0 < K) (hα : 0 < α) :
    ρ ^ ((0 : ℤ) - thr ρ K α) ≤ α / K := by
  have hρ0 : 0 < ρ := lt_trans one_pos hρ
  have hl : 0 < log ρ := log_pos hρ
  have hc : log (K / α) ≤ (thr ρ K α : ℝ) * log ρ := by
    unfold thr
    rw [← div_le_iff₀ hl]
    exact Int.le_ceil _
  have hpos : 0 < ρ ^ ((0 : ℤ) - thr ρ K α) := zpow_pos hρ0 _
  have e : log (α / K) = - log (K / α) := by rw [← log_inv, inv_div]
  rw [← log_le_log_iff hpos (div_pos hα hK), log_zpow, e]
  push_cast
  nlinarith

/-- **Asymmetric confirm false-accept bound.** `K` rivals, each with its own
(possibly different) null law, all calibrated for the same integer jumps and base.
Each is accepted within any horizon `n` with probability at most `α/K`; the union
over the rivals is at most `α`. -/
theorem asymmetric_confirm_false_accept_bound {r K : ℕ} {P : Fin K → Fin r → ℝ}
    {w : Fin r → ℤ} {ρ α : ℝ} (hK : 0 < K) (hα : 0 < α) (hρ : 1 < ρ)
    (hcal : ∀ k, Calibrated (P k) w ρ) (n : ℕ) :
    (∀ k, nullAccept (P k) w (thr ρ K α) n 0 ≤ α / K) ∧
      ∑ k, nullAccept (P k) w (thr ρ K α) n 0 ≤ α := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have each : ∀ k, nullAccept (P k) w (thr ρ K α) n 0 ≤ α / K := fun k =>
    (nullAccept_le_zpow (hcal k) _ n 0).trans (thr_spec hρ hK' hα)
  refine ⟨each, ?_⟩
  calc ∑ k, nullAccept (P k) w (thr ρ K α) n 0 ≤ ∑ _k : Fin K, α / K :=
        Finset.sum_le_sum fun k _ => each k
    _ = α := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-! ## 2. Binary singleton probes with distinct false-positive / false-negative rates -/

/-- Binary singleton answer law: letter `0` is YES (probability `b`), letter `1` is NO. -/
def binLaw (b : ℝ) : Fin 2 → ℝ := ![b, 1 - b]

/-- Integer jumps: `+u` on YES, `-v` on NO. -/
def binJump (u v : ℤ) : Fin 2 → ℤ := ![u, -v]

/-- Calibration is monotone in the false-positive rate: a rival whose YES rate is
smaller than the design rate is automatically covered. -/
theorem calibrated_of_fp_le {b b' ρ : ℝ} {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb' : 0 ≤ b') (hbb : b' ≤ b) (h : Calibrated (binLaw b) (binJump u v) ρ) :
    Calibrated (binLaw b') (binJump u v) ρ := by
  have hs := h.super
  have hb1 : b ≤ 1 := by
    have := h.nonneg 1
    simp [binLaw] at this
    linarith
  simp only [binLaw, binJump, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  have hmono : ρ ^ (-v) ≤ ρ ^ u := zpow_le_zpow_right₀ h.base.le (by omega)
  refine ⟨h.base, ?_, ?_⟩
  · intro o
    fin_cases o <;> simp [binLaw] <;> linarith
  · simp only [binLaw, binJump, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [mul_nonneg (sub_nonneg.2 hbb) (sub_nonneg.2 hmono)]

/-! ## 3. Exact Wald identity and the additive overshoot envelope -/

/-- `E[τ ∧ n]` for the confirm walk of the true label (law `T`), started at `z`. -/
def stopCost {r : ℕ} (T : Fin r → ℝ) (w : Fin r → ℤ) (G : ℤ) : ℕ → ℤ → ℝ
  | 0, _ => 0
  | n + 1, z => if G ≤ z then 0 else 1 + ∑ o, T o * stopCost T w G n (z + w o)

/-- `E[Z (τ ∧ n)]`, the expected stopped score. -/
def stopPos {r : ℕ} (T : Fin r → ℝ) (w : Fin r → ℤ) (G : ℤ) : ℕ → ℤ → ℝ
  | 0, z => z
  | n + 1, z => if G ≤ z then z else ∑ o, T o * stopPos T w G n (z + w o)

/-- Expected integer jump per probe. -/
def drift {r : ℕ} (T : Fin r → ℝ) (w : Fin r → ℤ) : ℝ := ∑ o, T o * (w o : ℝ)

/-- **Exact Wald identity** for the truncated stopped walk (no lattice hypothesis). -/
theorem wald_identity {r : ℕ} {T : Fin r → ℝ} {w : Fin r → ℤ} (G : ℤ)
    (hsum : ∑ o, T o = 1) (n : ℕ) (z : ℤ) :
    stopPos T w G n z = z + drift T w * stopCost T w G n z := by
  induction n generalizing z with
  | zero => simp [stopPos, stopCost]
  | succ n ih =>
    simp only [stopPos, stopCost]
    split_ifs with hz
    · ring
    · have e : ∀ o, T o * stopPos T w G n (z + w o)
          = (z : ℝ) * T o + T o * (w o : ℝ) + drift T w * (T o * stopCost T w G n (z + w o)) := by
        intro o
        rw [ih]
        push_cast
        ring
      rw [Finset.sum_congr rfl (fun o _ => e o), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum]
      unfold drift
      ring

/-- Overshoot bound: integer scores below `G` plus a jump of at most `W` stay at most
`G - 1 + W`. -/
theorem stopPos_le {r : ℕ} {T : Fin r → ℝ} {w : Fin r → ℤ} {G W : ℤ}
    (hT : ∀ o, 0 ≤ T o) (hsum : ∑ o, T o = 1) (hW : ∀ o, w o ≤ W) (n : ℕ) (z : ℤ)
    (hz : z ≤ G - 1 + W) : stopPos T w G n z ≤ ((G - 1 + W : ℤ) : ℝ) := by
  induction n generalizing z with
  | zero =>
    simp only [stopPos]
    exact_mod_cast hz
  | succ n ih =>
    simp only [stopPos]
    split_ifs with h
    · exact_mod_cast hz
    · calc ∑ o, T o * stopPos T w G n (z + w o) ≤ ∑ o, T o * ((G - 1 + W : ℤ) : ℝ) :=
            Finset.sum_le_sum fun o _ =>
              mul_le_mul_of_nonneg_left (ih _ (by have := hW o; omega)) (hT o)
        _ = ((G - 1 + W : ℤ) : ℝ) := by rw [← Finset.sum_mul, hsum, one_mul]

/-- `drift * E[τ ∧ n] ≤ G - 1 + W` for every horizon. -/
theorem stopCost_envelope {r : ℕ} {T : Fin r → ℝ} {w : Fin r → ℤ} {G W : ℤ}
    (hT : ∀ o, 0 ≤ T o) (hsum : ∑ o, T o = 1) (hW : ∀ o, w o ≤ W)
    (hG : 0 ≤ G - 1 + W) (n : ℕ) :
    drift T w * stopCost T w G n 0 ≤ ((G - 1 + W : ℤ) : ℝ) := by
  have hid := wald_identity (T := T) (w := w) G hsum n 0
  have hp := stopPos_le hT hsum hW n 0 hG
  push_cast at hid
  linarith

/-- **Singleton Wald additive envelope.** For the calibrated threshold
`G = ⌈log (K/α) / log ρ⌉`: Wald's identity is exact, `drift * E[τ ∧ n] ≤ G - 1 + W`,
and `E[τ ∧ n] ≤ log (K/α) / (drift * log ρ) + W / drift` for every horizon `n`. -/
theorem singleton_wald_additive_envelope {r : ℕ} {T P : Fin r → ℝ} {w : Fin r → ℤ}
    {ρ K α : ℝ} {W : ℤ} (hcal : Calibrated P w ρ) (hT : ∀ o, 0 ≤ T o)
    (hsum : ∑ o, T o = 1) (hδ : 0 < drift T w) (hW : ∀ o, w o ≤ W) (hW1 : 1 ≤ W)
    (hα : 0 < α) (hαK : α ≤ K) (n : ℕ) :
    stopPos T w (thr ρ K α) n 0 = drift T w * stopCost T w (thr ρ K α) n 0 ∧
    drift T w * stopCost T w (thr ρ K α) n 0 ≤ (thr ρ K α : ℝ) - 1 + W ∧
    stopCost T w (thr ρ K α) n 0 ≤ log (K / α) / (drift T w * log ρ) + W / drift T w := by
  have hl : 0 < log ρ := log_pos hcal.base
  have hKa : 1 ≤ K / α := by rw [le_div_iff₀ hα]; linarith
  have hx : 0 ≤ log (K / α) / log ρ := div_nonneg (log_nonneg hKa) hl.le
  have hG0 : 0 ≤ thr ρ K α := Int.ceil_nonneg hx
  have hlt : (thr ρ K α : ℝ) < log (K / α) / log ρ + 1 := Int.ceil_lt_add_one _
  have hid := wald_identity (T := T) (w := w) (thr ρ K α) hsum n 0
  push_cast at hid
  have henv := stopCost_envelope (G := thr ρ K α) hT hsum hW (by omega) n
  push_cast at henv
  refine ⟨by rw [hid]; ring, henv, ?_⟩
  have e : log (K / α) / (drift T w * log ρ) + W / drift T w
      = (log (K / α) / log ρ + W) / drift T w := by
    rw [add_div, div_div, mul_comm (log ρ)]
  rw [e, le_div_iff₀ hδ]
  linarith

/-- **Sharpness of the additive term.** A deterministic jump of `3` with `G = 1`:
the stopped score is `3 = G - 1 + W` and `drift * E[τ] = 3`, so the envelope is
attained, while the zero-overshoot (lattice) prediction `G / drift = 1/3` is wrong. -/
theorem overshoot_term_necessary :
    stopCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (3 : ℤ)) 1 2 0 = 1 ∧
    stopPos (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (3 : ℤ)) 1 2 0 = 3 ∧
    drift (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (3 : ℤ)) = 3 ∧
    drift (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (3 : ℤ)) *
        stopCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (3 : ℤ)) 1 2 0 = ((1 - 1 + 3 : ℤ) : ℝ) ∧
    (1 : ℝ) / 3 < stopCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (3 : ℤ)) 1 2 0 := by
  norm_num [stopCost, stopPos, drift]

/-! ## 4. Rate converse: quantization never beats the divergence -/

/-- **Quantized rate converse.** Any calibrated integer quantization has information
rate `drift * log ρ` at most `KL(T ‖ P)`. -/
theorem quantized_rate_le_kl {r : ℕ} {T P : Fin r → ℝ} {w : Fin r → ℤ} {ρ : ℝ}
    (hcal : Calibrated P w ρ) (hP : ∀ o, 0 < P o) (hT : ∀ o, 0 ≤ T o)
    (hsum : ∑ o, T o = 1) :
    drift T w * log ρ ≤ ∑ o, T o * log (T o / P o) := by
  have hρ0 : 0 < ρ := lt_trans one_pos hcal.base
  have key : ∀ o, T o * ((w o : ℝ) * log ρ) - T o * log (T o / P o)
      ≤ P o * ρ ^ (w o) - T o := by
    intro o
    have hz : 0 < ρ ^ (w o) := zpow_pos hρ0 _
    rcases (hT o).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [zero_mul, sub_self, sub_zero]
      exact mul_nonneg (hP o).le hz.le
    · have hx : 0 < P o * ρ ^ (w o) / T o := div_pos (mul_pos (hP o) hz) hpos
      have hl := Real.log_le_sub_one_of_pos hx
      have e : log (P o * ρ ^ (w o) / T o) = log (P o) + (w o : ℝ) * log ρ - log (T o) := by
        rw [log_div (mul_pos (hP o) hz).ne' hpos.ne', log_mul (hP o).ne' hz.ne', log_zpow]
      have e2 : log (T o / P o) = log (T o) - log (P o) := log_div hpos.ne' (hP o).ne'
      have e3 : T o * (P o * ρ ^ (w o) / T o - 1) = P o * ρ ^ (w o) - T o := by
        field_simp
      rw [e] at hl
      rw [e2]
      have hm := mul_le_mul_of_nonneg_left hl hpos.le
      rw [e3] at hm
      nlinarith [hm]
  have hs := Finset.sum_le_sum fun o (_ : o ∈ (Finset.univ : Finset (Fin r))) => key o
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum] at hs
  have hd : drift T w * log ρ = ∑ o, T o * ((w o : ℝ) * log ρ) := by
    unfold drift
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun o _ => by ring
  linarith [hcal.super]

/-- Under a calibrated design the null drift is nonpositive: wrong labels sink. -/
theorem null_drift_nonpos {r : ℕ} {P : Fin r → ℝ} {w : Fin r → ℤ} {ρ : ℝ}
    (hcal : Calibrated P w ρ) (hP : ∀ o, 0 < P o) (hsum : ∑ o, P o = 1) :
    drift P w ≤ 0 := by
  have h := quantized_rate_le_kl hcal hP (fun o => (hP o).le) hsum
  have z : ∑ o, P o * log (P o / P o) = 0 :=
    Finset.sum_eq_zero fun o _ => by rw [div_self (hP o).ne', log_one, mul_zero]
  rw [z] at h
  have hl : 0 < log ρ := log_pos hcal.base
  rcases le_or_gt (drift P w) 0 with hc | hc
  · exact hc
  · nlinarith [mul_pos hc hl]

/-! ## 5. Concrete asymmetric, non-lattice witnesses and the countermodel -/

/-- **Witness 1** (non-lattice): hit rate `3/4`, false-positive rate `1/2`. The true
log-likelihood jumps are `log (3/2)` and `-log 2` (incommensurable). Integer jumps
`+1 / -2` with `ρ = 3/2` are calibrated; the truth drifts up by `1/4` per probe;
`G = 6` gives false acceptance at most `64/729 ≤ 1/9` at every horizon; the exact
two-probe null acceptance from `G = 2` is `1/4`. -/
theorem witness_half_noise :
    Calibrated (binLaw (1/2)) (binJump 1 2) (3/2) ∧
    drift (binLaw (3/4)) (binJump 1 2) = 1/4 ∧
    (∀ n, nullAccept (binLaw (1/2)) (binJump 1 2) 6 n 0 ≤ 1/9) ∧
    nullAccept (binLaw (1/2)) (binJump 1 2) 2 2 0 = 1/4 := by
  have hc : Calibrated (binLaw (1/2)) (binJump 1 2) (3/2) := by
    refine ⟨by norm_num, fun o => by fin_cases o <;> norm_num [binLaw], ?_⟩
    norm_num [binLaw, binJump, Fin.sum_univ_two]
  refine ⟨hc, by norm_num [drift, binLaw, binJump, Fin.sum_univ_two], fun n => ?_, ?_⟩
  · refine (nullAccept_le_zpow hc 6 n 0).trans ?_
    norm_num
  · norm_num [nullAccept, binLaw, binJump, Fin.sum_univ_two]

/-- **Witness 2** (strong asymmetry, non-uniform jumps): hit rate `9/10`,
false-positive rate `1/5`, jumps `+2 / -3`, `ρ = 2`. Calibrated, truth drift `3/2`,
false acceptance at most `1/16` from `G = 4`, and `E[τ ∧ n] ≤ 10/3` for every `n`. -/
theorem witness_strong_asym :
    Calibrated (binLaw (1/5)) (binJump 2 3) 2 ∧
    drift (binLaw (9/10)) (binJump 2 3) = 3/2 ∧
    (∀ n, nullAccept (binLaw (1/5)) (binJump 2 3) 4 n 0 ≤ 1/16) ∧
    (∀ n, stopCost (binLaw (9/10)) (binJump 2 3) 4 n 0 ≤ 10/3) := by
  have hc : Calibrated (binLaw (1/5)) (binJump 2 3) 2 := by
    refine ⟨by norm_num, fun o => by fin_cases o <;> norm_num [binLaw], ?_⟩
    norm_num [binLaw, binJump, Fin.sum_univ_two]
  have hd : drift (binLaw (9/10)) (binJump 2 3) = 3/2 := by
    norm_num [drift, binLaw, binJump, Fin.sum_univ_two]
  refine ⟨hc, hd, fun n => ?_, fun n => ?_⟩
  · refine (nullAccept_le_zpow hc 4 n 0).trans ?_
    norm_num
  · have henv := stopCost_envelope (T := binLaw (9/10)) (w := binJump 2 3) (G := 4) (W := 2)
      (fun o => by fin_cases o <;> norm_num [binLaw])
      (by norm_num [binLaw, Fin.sum_univ_two])
      (fun o => by fin_cases o <;> norm_num [binJump]) (by norm_num) n
    rw [hd] at henv
    norm_num at henv
    linarith

/-- **Uncalibrated-threshold countermodel.** The integer router `+1 / -1` with
threshold `G = 2` is exactly calibrated (`ρ = 3`) for an assumed BSC(1/4), whose
false-acceptance target is `3^(-2) = 1/9`. On a real channel with false-positive rate
`1/2` the same design is not calibrated, and the exact two-probe false acceptance is
`1/4 > 1/9`. Hence calibration is necessary in `asymmetric_confirm_false_accept_bound`. -/
theorem uncalibrated_threshold_countermodel :
    Calibrated (binLaw (1/4)) (binJump 1 1) 3 ∧
    ¬ Calibrated (binLaw (1/2)) (binJump 1 1) 3 ∧
    nullAccept (binLaw (1/2)) (binJump 1 1) 2 2 0 = 1/4 ∧
    (3 : ℝ) ^ ((0 : ℤ) - 2) = 1/9 ∧
    (3 : ℝ) ^ ((0 : ℤ) - 2) < nullAccept (binLaw (1/2)) (binJump 1 1) 2 2 0 := by
  have hv : nullAccept (binLaw (1/2)) (binJump 1 1) 2 2 0 = 1/4 := by
    norm_num [nullAccept, binLaw, binJump, Fin.sum_univ_two]
  refine ⟨?_, ?_, hv, by norm_num, by rw [hv]; norm_num⟩
  · refine ⟨by norm_num, fun o => by fin_cases o <;> norm_num [binLaw], ?_⟩
    norm_num [binLaw, binJump, Fin.sum_univ_two]
  · intro h
    have hs := h.super
    norm_num [binLaw, binJump, Fin.sum_univ_two] at hs

/-! ## 6. Guarded router: SAFETY and null/OOD preserved at every probe step -/

/-- One guard reading taken before a probe, and the answer to that probe. -/
structure Obs where
  veto : Bool
  certOk : Bool
  yes : Bool

inductive Status where
  | accept
  | safety
  | ood
  | unresolved
  deriving DecidableEq, Repr

/-- Integer jump of one answer. -/
def jumpOf (u v : ℤ) (o : Obs) : ℤ := if o.yes then u else -v

/-- Score accumulated over a list of answers. -/
def scoreOf (u v : ℤ) (l : List Obs) : ℤ := (l.map (jumpOf u v)).sum

/-- Guarded confirm loop. At each step: veto first, then null certificate, then the
threshold, then one probe. An exhausted cap is UNRESOLVED (no forced choice). -/
def route (G u v : ℤ) : List Obs → ℤ → Status
  | [], _ => .unresolved
  | o :: os, z =>
    if o.veto then .safety
    else if o.certOk then (if G ≤ z then .accept else route G u v os (z + jumpOf u v o))
    else .ood

theorem scoreOf_cons (u v : ℤ) (o : Obs) (l : List Obs) :
    scoreOf u v (o :: l) = jumpOf u v o + scoreOf u v l := by
  simp [scoreOf]

/-- Every ACCEPT is preceded by clean guard readings at every consulted step, the
accepting step included, and the integer threshold was met there. -/
theorem accept_clean_prefix (G u v : ℤ) :
    ∀ (obs : List Obs) (z : ℤ), route G u v obs z = .accept →
      ∃ pre o post, obs = pre ++ o :: post ∧
        (∀ p ∈ pre ++ [o], p.veto = false ∧ p.certOk = true) ∧ G ≤ z + scoreOf u v pre := by
  intro obs
  induction obs with
  | nil => intro z h; simp [route] at h
  | cons o os ih =>
    intro z h
    rcases o with ⟨vt, ck, ys⟩
    cases vt with
    | true => simp [route] at h
    | false =>
      cases ck with
      | false => simp [route] at h
      | true =>
        simp only [route, Bool.false_eq_true, ite_false, ite_true] at h
        split_ifs at h with hz
        · refine ⟨[], ⟨false, true, ys⟩, os, rfl, ?_, ?_⟩
          · intro p hp
            simp only [List.nil_append, List.mem_singleton] at hp
            subst hp
            exact ⟨rfl, rfl⟩
          · simp [scoreOf, hz]
        · obtain ⟨pre, o', post, hobs, hclean, hscore⟩ := ih _ h
          refine ⟨⟨false, true, ys⟩ :: pre, o', post, by rw [hobs]; rfl, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.1 hp with hp | hp
            · subst hp
              exact ⟨rfl, rfl⟩
            · exact hclean p hp
          · rw [scoreOf_cons]
            omega

/-- A null/OOD query whose certificate never passes is never accepted. -/
theorem null_never_accepts (G u v : ℤ) (obs : List Obs) (z : ℤ)
    (hnull : ∀ o ∈ obs, o.certOk = false) : route G u v obs z ≠ .accept := by
  intro h
  obtain ⟨pre, o, post, rfl, hclean, -⟩ := accept_clean_prefix G u v _ z h
  have h1 := (hclean o (by simp)).2
  have h2 := hnull o (by simp)
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- A veto returns SAFETY at once, whatever the score. -/
theorem veto_dominates (G u v : ℤ) (o : Obs) (os : List Obs) (z : ℤ)
    (hv : o.veto = true) : route G u v (o :: os) z = .safety := by
  simp [route, hv]

/-- **SAFETY and null preserved at every intermediate probe step.** -/
theorem safety_and_null_preserved_every_step (G u v : ℤ) :
    (∀ (obs : List Obs) (z : ℤ), route G u v obs z = .accept →
      ∃ pre o post, obs = pre ++ o :: post ∧
        (∀ p ∈ pre ++ [o], p.veto = false ∧ p.certOk = true) ∧ G ≤ z + scoreOf u v pre) ∧
    (∀ (obs : List Obs) (z : ℤ), (∀ o ∈ obs, o.certOk = false) → route G u v obs z ≠ .accept) ∧
    (∀ (o : Obs) (os : List Obs) (z : ℤ), o.veto = true → route G u v (o :: os) z = .safety) :=
  ⟨accept_clean_prefix G u v, null_never_accepts G u v, veto_dominates G u v⟩

/-- Concrete guarded runs, `G = 2`, jumps `+1 / -2`: two clean YES answers then a clean
guard accept; a veto at the release step suppresses the same winner; a failed null
certificate returns OOD; a cap of two probes returns UNRESOLVED. -/
theorem route_witness :
    route 2 1 2 [⟨false, true, true⟩, ⟨false, true, true⟩, ⟨false, true, true⟩] 0 = .accept ∧
    route 2 1 2 [⟨false, true, true⟩, ⟨false, true, true⟩, ⟨true, true, true⟩] 0 = .safety ∧
    route 2 1 2 [⟨false, true, true⟩, ⟨false, false, true⟩, ⟨false, true, true⟩] 0 = .ood ∧
    route 2 1 2 [⟨false, true, true⟩, ⟨false, true, true⟩] 0 = .unresolved := by
  decide

end V8M17
