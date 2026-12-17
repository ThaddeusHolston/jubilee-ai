import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Renewal detection with an extended-mean minimax criterion

Finite i.i.d. experiment, arbitrary history-dependent deterministic stopping rules.
At onset i+1, a hit on the first changed observation costs one. Time zero is
live for both renewal detectors. A killed history incurs no further delay.
The finite-tree stopped likelihood dual and overshoot argument adapt V8-A05.
The pathwise comparison adapts V8-C05 to chronological real factors.
The budget is null average run length. It gives no lifetime size guarantee.
-/

set_option autoImplicit false
noncomputable section
namespace JubileeV8.M28
open Filter Finset Real
open scoped ENNReal

section Detection
variable {X S : Type} [Fintype X]
structure Law (X : Type) [Fintype X] where
  p : X → ℝ
  nn : ∀ x, 0 ≤ p x
  unit : ∑ x, p x = 1

structure Policy (X S : Type) where
  live : S → Bool
  next : S → X → S

def avg (P : Law X) (f : X → ℝ) := ∑ x, P.p x * f x
variable (P Q : Law X) (T : Policy X S)

private theorem avgMono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg P f ≤ avg P g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nn i)

@[simp] private theorem avgK (k : ℝ) : avg P (fun _ => k) = k := by
  simp [avg, ← sum_mul, P.unit]

private theorem avgAdd (f g : X → ℝ) :
    avg P (fun x => f x + g x) = avg P f + avg P g := by
  simp [avg, mul_add, sum_add_distrib]

private theorem avgMul (k : ℝ) (f : X → ℝ) :
    avg P (fun x => k * f x) = k * avg P f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- One unit of delay is incurred exactly when a new draw is needed. -/
def tick (s : S) : ℝ := if T.live s then 1 else 0
def flow (f : S → ℝ) (s : S) : ℝ :=
  if T.live s then avg P (fun x => f (T.next s x)) else 0

/-- Integrate a continuation over the null prefix, killing earlier stops. -/
def mix : ℕ → (S → ℝ) → S → ℝ
  | 0, f => f
  | n+1, f => flow P T (mix n f)

/-- Expected time to absorption censored after n additional draws. -/
def wait : ℕ → S → ℝ
  | 0, _ => 0
  | n+1, s => tick T s + flow P T (wait n) s

def surv (n : ℕ) := mix P T n (tick T)
/-- Real upper-cut characterization, including unbounded censored means. -/
def Arl (s : S) (B : ℝ) := ∀ C : ℝ, (∀ n, wait P T n s ≤ C) → B ≤ C
/-- Survival-weighted caps avoid dividing by a vanishing denominator. -/
def Pollak (s : S) (D : ℝ) :=
  ∀ i m, mix P T i (wait Q T m) s ≤ D * surv P T i s

private theorem flowMono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) (s : S) :
    flow P T f s ≤ flow P T g s := by
  unfold flow
  split
  · exact avgMono P fun _ => h _
  · exact le_rfl

private theorem mixMono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) (n : ℕ) (s : S) :
    mix P T n f s ≤ mix P T n g s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih => exact flowMono P T ih s

private theorem mixAdd (f g : S → ℝ) (n : ℕ) (s : S) :
    mix P T n (fun z => f z + g z) s = mix P T n f s + mix P T n g s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [mix, flow, ih, avgAdd]; split <;> simp

private theorem mixMul (k : ℝ) (f : S → ℝ) (n : ℕ) (s : S) :
    mix P T n (fun z => k * f z) s = k * mix P T n f s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [mix, flow, ih, avgMul]; split <;> simp

private theorem mixStep (f : S → ℝ) (n : ℕ) (s : S) :
    mix P T n (flow P T f) s = mix P T (n+1) f s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [mix, flow, ih]

private theorem mixNN {f : S → ℝ} (h : ∀ s, 0 ≤ f s) (n : ℕ) (s : S) :
    0 ≤ mix P T n f s := by
  have z : ∀ t, mix P T n (fun _ => 0) t = 0 := by
    induction n with
    | zero => intro t; rfl
    | succ n ih => intro t; simp [mix, flow, ih]
  exact (z s).symm.le.trans (mixMono P T h n s)

private theorem bounds (n : ℕ) (s : S) :
    0 ≤ wait P T n s ∧ wait P T n s ≤ n ∧ (n : ℝ) * surv P T n s ≤ wait P T n s := by
  induction n generalizing s with
  | zero => simp [wait]
  | succ n ih =>
    simp only [wait, tick, flow, surv, mix, Nat.cast_succ]
    cases e : T.live s
    · simp; positivity
    simp only [↓reduceIte]
    have lo := avgMono P (f := fun _ => 0) (fun x => (ih (T.next s x)).1)
    have hi := avgMono P (g := fun _ => (n:ℝ)) (fun x => (ih (T.next s x)).2.1)
    have tail := avgMono P (fun x => (ih (T.next s x)).2.2)
    have cap : ∀ t, surv P T n t ≤ 1 := by
      intro t
      cases n with
      | zero => simp [surv, mix, tick]; split <;> norm_num
      | succ k =>
        exact le_of_mul_le_mul_left (by simpa using (ih t).2.2.trans (ih t).2.1)
          (by positivity : (0:ℝ) < ((k+1:ℕ):ℝ))
    have one := avgMono P (fun x => cap (T.next s x))
    simp only [avgK, avgMul, surv] at lo hi tail one
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Uniform over live histories implies the survival-conditional criterion. -/
theorem lordenPollak {D : ℝ} (s : S)
    (h : ∀ m t, T.live t = true → wait Q T m t ≤ D) : Pollak P Q T s D := by
  intro i m
  rw [surv, ← mixMul]
  apply mixMono
  intro t
  cases e : T.live t
  · cases m <;> simp [tick, wait, flow, e]
  · simpa [tick, e] using h m t e

def sr (r e : ℝ) := (1+r)*e
def page (w e : ℝ) := max 1 w * e
def detector (f : ℝ → ℝ → ℝ) (e : X → ℝ) (B : ℝ) : Policy X ℝ where
  live r := decide (r < B)
  next r x := f r (e x)

theorem srCompensation (e : X → ℝ) (r t : ℝ) :
    avg P (fun x => sr r (e x) + (-(t+1))) = (r-t) + (1+r)*(avg P e - 1) := by
  simp only [sr, avgAdd, avgMul, avgK]
  ring

/-- Potential proof for SR, Page and individual restarted branches (cost zero). -/
theorem stoppedPotential (e : X → ℝ) (f : ℝ → ℝ → ℝ) (B c : ℝ)
    (pos : ∀ r, 0 ≤ r → ∀ x, 0 ≤ f r (e x))
    (drift : ∀ r, 0 ≤ r → avg P (fun x => f r (e x)) ≤ r+c)
    (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    B ≤ r + c * wait P (detector f e B) n r + B * surv P (detector f e B) n r := by
  induction n generalizing r with
  | zero =>
    simp only [wait, surv, mix, tick, detector, decide_eq_true_eq]
    split <;> linarith
  | succ n ih =>
    by_cases h : r < B
    · have z := avgMono P (fun x => ih (f r (e x)) (pos r hr x))
      simp only [avgAdd, avgMul, avgK] at z
      rw [wait, surv, mix]
      simp only [flow, tick, detector, decide_eq_true_eq, h, ↓reduceIte]
      unfold surv detector at z
      linarith [drift r hr]
    · rw [wait, surv, mix]
      simp only [flow, tick, detector, decide_eq_true_eq, ite_eq_right h]
      linarith

theorem renewalARL (e : X → ℝ) (f : ℝ → ℝ → ℝ) {B : ℝ} (hb : 0 < B)
    (pos : ∀ r, 0 ≤ r → ∀ x, 0 ≤ f r (e x))
    (drift : ∀ r, 0 ≤ r → avg P (fun x => f r (e x)) ≤ r+1) :
    Arl P (detector f e B) 0 B := by
  intro C h
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt (B*C/(B-C))
  have contra := (div_lt_iff₀ (sub_pos.mpr bad)).mp hn
  have a := stoppedPotential P e f B 1 pos drift n 0 le_rfl
  have b := (bounds P (detector f e B) n 0).2.2.trans (h n)
  nlinarith [mul_le_mul_of_nonneg_left b hb.le,
    mul_le_mul_of_nonneg_left (show B-C ≤ B*surv P (detector f e B) n 0 by linarith [h n])
      (Nat.cast_nonneg (α := ℝ) n)]

theorem bothARL (e : X → ℝ) (he : ∀ x, 0 ≤ e x) (fair : avg P e ≤ 1)
    {B : ℝ} (hb : 0 < B) :
    Arl P (detector sr e B) 0 B ∧ Arl P (detector page e B) 0 B ∧
    ∀ n, B ≤ 1 + B * surv P (detector (· * ·) e B) n 1 := by
  refine ⟨renewalARL P e sr hb ?_ ?_, renewalARL P e page hb ?_ ?_, ?_⟩
  · intro r hr x; exact mul_nonneg (by linarith : 0 ≤ 1+r) (he x)
  · intro r hr; rw [show (fun x => sr r (e x)) = (fun x => (1+r)*e x) from rfl, avgMul]
    nlinarith
  · intro r _ x; exact mul_nonneg (le_trans zero_le_one (le_max_left 1 r)) (he x)
  · intro r hr; unfold page; rw [avgMul]
    have z : 0 ≤ max 1 r := le_trans zero_le_one (le_max_left _ _)
    nlinarith [max_le (by linarith : 1 ≤ r+1) (by linarith : r ≤ r+1)]
  · intro n
    have h := stoppedPotential P e (· * ·) B 0
      (fun _ hr x => mul_nonneg hr (he x))
      (fun r hr => by rw [avgMul]; nlinarith) n 1 zero_le_one
    simpa using h

/-- A uniform starting-state bound, including overshoot. No burn-in parameter. -/
theorem renewalDelay (e : X → ℝ) (f : ℝ → ℝ → ℝ)
    (restart : ∀ r, 0 ≤ r → ∀ x, max 1 r * e x ≤ f r (e x))
    (he : ∀ x, 0 < e x) {B U : ℝ} (hb : 1 < B) (hu : 0 ≤ U)
    (bounded : ∀ x, log (e x) ≤ U) (n : ℕ) (r : ℝ) (hr : r < B) (hr0 : 0 ≤ r) :
    let I := avg Q (fun x => log (e x))
    I * wait Q (detector f e B) n r + log (max 1 r) ≤ log B + U := by
  let I := avg Q (fun x => log (e x))
  let A := detector f e B
  induction n generalizing r with
  | zero =>
    have z : 0 < max 1 r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have l := log_le_log z (max_le hb.le hr.le)
    simp only [wait, mul_zero, zero_add]; linarith
  | succ n ih =>
    have z : 0 < max 1 r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have l := log_le_log z (max_le hb.le hr.le)
    have point (x : X) : I * wait Q A n (f r (e x)) +
        (log (max 1 r) + log (e x)) ≤ log B + U := by
      by_cases h : f r (e x) < B
      · have p := mul_pos z (he x)
        have t := log_le_log p ((restart r hr0 x).trans (le_max_right 1 _))
        rw [log_mul z.ne' (he x).ne'] at t
        have g := ih (f r (e x)) h (p.le.trans (restart r hr0 x))
        unfold I A
        linarith
      · have dead : wait Q A n (f r (e x)) = 0 := by
          cases n <;> simp [wait, tick, flow, A, detector, h]
        rw [dead]
        linarith [bounded x]
    have v := avgMono Q point
    simp only [avgAdd, avgMul, avgK] at v
    dsimp only [I,A,detector] at v
    rw [wait]
    simp only [tick, flow, detector, decide_eq_true_eq, hr, ↓reduceIte]
    linarith

private theorem conjugate (a : ℝ) {z : ℝ} (hz : 0 < z) :
    z * (a - log z) ≤ exp a := by
  have h := add_one_le_exp (a-log z)
  rw [exp_sub, exp_log hz] at h
  linarith [(le_div_iff₀ hz).mp h]

private theorem transfer (e : X → ℝ) (lr : ∀ x, P.p x * e x = Q.p x) (g : X → ℝ) :
    avg P (fun x => e x * g x) = avg Q g := by
  simp only [avg, ← mul_assoc, lr]

/-- A stopped likelihood dual. One potential handles both censoring and stopping. -/
theorem blockDual (e : X → ℝ) (lr : ∀ x, P.p x * e x = Q.p x) (he : ∀ x, 0 < e x)
    {a c : ℝ} (hc : 0 ≤ c) (n : ℕ) (budget : n*c ≤ a) (s : S) {z : ℝ} (hz : 0 < z) :
    z * (n*c) ≤ z * ((avg Q (fun x => log (e x)) + c) * wait Q T n s + log z) +
      exp a + (-exp a) * surv P T n s + 1 := by
  induction n generalizing s z with
  | zero =>
    have h := conjugate 0 hz
    rw [exp_zero] at h
    simp only [wait, surv, mix, tick, Nat.cast_zero]
    split <;> linarith [exp_pos a]
  | succ n ih =>
    cases hs : T.live s
    · rw [wait, surv, mix]
      simp only [flow, tick, hs, Bool.false_eq_true, ↓reduceIte]
      linarith [conjugate a hz, mul_le_mul_of_nonneg_left budget hz.le]
    · have nb : (n:ℝ)*c ≤ a := by push_cast at budget; linarith
      let I := avg Q (fun x => log (e x))
      have point (x : X) : e x * (z * (n*c)) ≤
          e x * (z * ((I+c) * wait Q T n (T.next s x) + (log z + log (e x)))) +
          exp a + (-exp a) * surv P T n (T.next s x) + 1 := by
        have h := ih nb (T.next s x) (mul_pos hz (he x))
        rw [log_mul hz.ne' (he x).ne'] at h
        unfold I
        linarith only [h]
      have t := avgMono P point
      rw [transfer P Q e lr, avgK, avgAdd, avgAdd, avgAdd, transfer P Q e lr] at t
      simp only [avgAdd, avgMul, avgK] at t
      unfold I surv at t
      rw [wait, surv, mix]
      simp only [flow, tick, hs, ↓reduceIte, Nat.cast_succ]
      linarith only [t]

private theorem horizonShift (n : ℕ) (s : S) :
    tick T s + flow P T (wait P T n) s = surv P T n s + wait P T n s := by
  induction n generalizing s with
  | zero => simp [surv, mix, wait, flow]
  | succ n ih =>
    have h := congrArg (fun g => flow P T g s) (funext ih)
    change flow P T (wait P T (n+1)) s = _ at h
    rw [h]
    rw [show surv P T (n+1) s = flow P T (surv P T n) s from rfl, wait]
    simp only [flow, avgAdd]
    split <;> ring

/-- Finite ARL converse for every deterministic stopping machine, with arbitrary
history carried in S. The likelihood is only needed inside the dual. -/
theorem pollakLower (e : X → ℝ) (lr : ∀ x, P.p x * e x = Q.p x) (he : ∀ x, 0 < e x)
    {a c B D : ℝ} (b0 : 0 ≤ B) (hc : 0 ≤ c) (m : ℕ) (ha : (m:ℝ)*c = a) (s : S)
    (arl : Arl P T s B) (cap : Pollak P Q T s D) :
    (a - 1 - (avg Q (fun x => log (e x)) + c)*D) * B ≤ exp a * m := by
  let J := avg Q (fun x => log (e x)) + c
  let K := a - 1 - J*D
  change K*B ≤ _
  by_cases h : 0 < K
  · have j0 : 0 ≤ J := by
      have kl := avgMono Q (fun x =>
        log_le_sub_one_of_pos (inv_pos.mpr (he x)))
      have v : avg Q (fun x => (e x)⁻¹) = 1 := by
        rw [← transfer P Q e lr]
        simp [mul_inv_cancel₀ (he _).ne']
      have neg : avg Q (fun x => -log (e x)) = -avg Q (fun x => log (e x)) := by
        simp [avg]
      simp only [log_inv, sub_eq_add_neg, avgAdd, avgK, v, neg] at kl
      unfold J
      linarith
    have localBound (t : S) :
        (a-1)*tick T t + exp a * flow P T (wait P T m) t ≤
          J * wait Q T m t + exp a * wait P T m t := by
      cases u : T.live t
      · cases m <;> simp [wait, flow, tick, u]
      · have d := blockDual P Q T e lr he hc m ha.le t (z := 1) zero_lt_one
        rw [ha, log_one] at d
        have b := congrArg (fun y => exp a * y) (horizonShift P T m t)
        simp only [tick, u, ↓reduceIte] at b ⊢
        unfold J
        linarith
    have step (i : ℕ) : K*surv P T i s + exp a * mix P T (i+1) (wait P T m) s ≤
        exp a * mix P T i (wait P T m) s := by
      have w := mixMono P T localBound i s
      simp only [mixAdd, mixMul, mixStep] at w
      have p := mul_le_mul_of_nonneg_left (cap i m) j0
      unfold K
      unfold surv at p ⊢
      linarith only [w,p]
    have prefixBound (n : ℕ) : K * wait P T n s +
        exp a * mix P T n (wait P T m) s ≤ exp a * wait P T m s := by
      induction n with
      | zero => simp [wait, mix]
      | succ n ih =>
        rw [wait, horizonShift]
        linarith only [ih, step n]
    rw [mul_comm K]
    apply (le_div_iff₀ h).mp
    apply arl
    intro n
    apply (le_div_iff₀ h).mpr
    have z := mul_nonneg (exp_pos a).le (mixNN P T (fun t => (bounds P T m t).1) n s)
    linarith only [prefixBound n, z, mul_le_mul_of_nonneg_left (bounds P T m s).2.1 (exp_pos a).le]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) b0).trans (by positivity)
end Detection

variable {X S : Type} [Fintype X]

def coin (p : ℝ) (h : 0 ≤ p) (u : p ≤ 1) : Law Bool where
  p x := if x then p else 1-p
  nn x := by cases x <;> simp <;> linarith
  unit := by rw [Fintype.sum_bool]; simp

def bet (b : ℝ) (x : Bool) := if x then b else 1/b

theorem invalidDrift :
    ¬ Arl (coin (1/2) (by norm_num) (by norm_num))
      (detector sr (fun _ => 2) 2) 0 2 := by
  intro a
  have cap (n : ℕ) : wait (coin (1/2) (by norm_num) (by norm_num))
      (detector sr (fun _ => 2) 2) n 0 ≤ 1 := by
    cases n with
    | zero => norm_num [wait]
    | succ n =>
      cases n <;> norm_num [wait,flow,tick,detector,sr,avg,Fintype.sum_bool,coin]
  exact (by norm_num : ¬ (2:ℝ) ≤ 1) (a 1 cap)

/-- The logarithmic scaling uses B=m*exp(a). -/
theorem finiteMinimax (P Q : Law X) (e : X → ℝ)
    (lr : ∀ x, P.p x * e x = Q.p x) (he : ∀ x, 0 < e x)
    {a c B D : ℝ} (hc : 0 ≤ c) (m : ℕ) (ha : (m:ℝ)*c = a)
    (hb : 0 < B) (scale : exp a * m = B)
    {S : Type} (T : Policy X S) (s : S) (arl : Arl P T s B) (cap : Pollak P Q T s D) :
    a-2 ≤ (avg Q (fun x => log (e x)) + c)*D := by
  have g := pollakLower P Q T e lr he hb.le hc m ha s arl cap
  rw [scale] at g
  have h := le_of_mul_le_mul_right (g.trans (one_mul B).symm.le) hb
  linarith



private theorem logBlock {L ε : ℝ} (hl : 1 ≤ L) (hp : 0 < ε) :
    log ((⌈L^2⌉₊ : ℕ) : ℝ) ≤ ε/2*L - 2*log (ε/4) := by
  have u := Nat.le_ceil (L^2)
  have v := Nat.ceil_lt_add_one (sq_nonneg L)
  have p : 0 < L := by linarith
  have t := log_le_log (lt_of_lt_of_le (pow_pos p 2) u)
    (show ((⌈L^2⌉₊ : ℕ) : ℝ) ≤ 2 * L^2 by nlinarith)
  rw [log_mul (by norm_num) (pow_ne_zero _ p.ne'), log_pow] at t
  have r := log_le_sub_one_of_pos (show 0 < ε/4*L by positivity)
  rw [log_mul (by positivity) p.ne'] at r
  push_cast at t
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- Explicit epsilon form of the minimax first-order constant one.
The threshold condition depends on information and accuracy, never the start. -/
theorem constantOne (P Q : Law X) (e : X → ℝ)
    (lr : ∀ x, P.p x * e x = Q.p x) (he : ∀ x, 0 < e x)
    {B D I ε : ℝ} (idrift : avg Q (fun x => log (e x)) = I)
    (hi : 0 < I) (hp : 0 < ε) (hu : ε ≤ 1) (hb : 0 < B) (hl : 1 ≤ log B)
    (large : 2 - 2 * log (ε/4) + 1/I ≤ ε/2 * log B)
    (T : Policy X S) (s : S) (arl : Arl P T s B) (cap : Pollak P Q T s D) :
    (1-ε)*log B / I ≤ D := by
  let L := log B
  let m := ⌈L^2⌉₊
  let a := L - log (m:ℝ)
  let c := a / m
  have lp : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have m2 : L^2 ≤ (m:ℝ) := Nat.le_ceil _
  have m1 : 1 ≤ (m:ℝ) := by nlinarith [show 1 ≤ L from hl]
  have mp : 0 < (m:ℝ) := by linarith
  have lbound : log (m:ℝ) ≤ ε/2*L - 2*log (ε/4) := logBlock hl hp
  have small : (1-ε)*L + 1/I ≤ a - 2 := by
    unfold a
    change 2 - 2 * log (ε/4) + 1/I ≤ ε/2 * L at large
    linarith
  have ap : 0 ≤ a := by
    linarith [mul_nonneg (sub_nonneg.mpr hu) lp.le, one_div_pos.mpr hi]
  have cp : 0 ≤ c := div_nonneg ap mp.le
  have scal : exp a * m = B := by
    unfold a L
    rw [exp_sub, exp_log hb, exp_log mp, div_mul_cancel₀ _ mp.ne']
  have z := finiteMinimax P Q e lr he cp m (by unfold c; field_simp) hb scal T s arl cap
  rw [idrift] at z
  have cl : c*L ≤ 1 := by
    rw [show c = a / (m:ℝ) from rfl, div_mul_eq_mul_div, div_le_iff₀ mp]
    have al : a ≤ L := sub_le_self _ (log_nonneg m1)
    nlinarith
  apply (div_le_iff₀ hi).mpr
  by_contra! bad
  have u : D*I ≤ L := by
    change D*I < (1-ε)*L at bad
    nlinarith
  have cd : c*D ≤ 1/I := (le_div_iff₀ hi).mpr (by
    linarith [mul_le_mul_of_nonneg_left u cp])
  change D*I < (1-ε)*L at bad
  linarith only [small,bad,cd,z]

theorem noDriftNoPage (n : ℕ) :
    wait (coin (1/2) (by norm_num) (by norm_num)) (detector page (fun _ => 1) 4) n 1 = n := by
  induction n with
  | zero => simp [wait]
  | succ n ih =>
    rw [wait]
    have id : page 1 1 = 1 := by norm_num [page]
    let P := coin (1/2) (by norm_num) (by norm_num)
    let T : Policy Bool ℝ := detector page (fun _ => 1) 4
    have live : T.live 1 = true := by norm_num [T,detector]
    have next (x : Bool) : T.next 1 x = 1 := id
    change tick T 1 + flow P T (wait P T n) 1 = _
    simp only [tick,flow,live,↓reduceIte,next,avgK,Nat.cast_succ]
    rw [ih,add_comm]

/-! ## Extended expectations and conditional risks

A node at depth i is a prefix atom of the i.i.d. experiment. We retain only
positive-mass transitions before absorption. A stop at exactly i can be
included at that depth because its residual cost is zero. Taking suprema over
censoring depths gives the nonnegative extended mean even at infinite ARL.
-/

section Risks
variable (P Q : Law X) (T : Policy X S)

def mean (s : S) : ℝ≥0∞ := ⨆ n, ENNReal.ofReal (wait P T n s)

def reaches : ℕ → S → S → Prop
  | 0, s, t => t = s
  | i+1, s, t => T.live s = true ∧ ∃ x, 0 < P.p x ∧ reaches i (T.next s x) t

def lorden (s : S) : ℝ≥0∞ :=
  ⨆ i, ⨆ t, ⨆ (_ : reaches P T i s t), mean Q T t

def pollak (s : S) : ℝ≥0∞ :=
  ⨆ i, ⨆ (_ : 0 < surv P T i s), ⨆ m,
    ENNReal.ofReal (mix P T i (wait Q T m) s / surv P T i s)

theorem censored_le_mean (n : ℕ) (s : S) :
    ENNReal.ofReal (wait P T n s) ≤ mean P T s :=
  le_iSup (fun k => ENNReal.ofReal (wait P T k s)) n

theorem mean_le_iff (s : S) {D : ℝ} (hd : 0 ≤ D) :
    mean P T s ≤ ENNReal.ofReal D ↔ ∀ n, wait P T n s ≤ D := by
  simp only [mean, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hd]

theorem arl_iff (s : S) {B : ℝ} :
    Arl P T s B ↔ ENNReal.ofReal B ≤ mean P T s := by
  constructor
  · intro a
    by_cases top : mean P T s = ⊤
    · rw [top]; exact le_top
    apply (ENNReal.ofReal_le_iff_le_toReal top).mpr
    exact a _ fun n => (ENNReal.ofReal_le_iff_le_toReal top).mp (censored_le_mean P T n s)
  · intro h C cap
    have hc := (bounds P T 0 s).1.trans (cap 0)
    exact (ENNReal.ofReal_le_ofReal_iff hc).mp
      (h.trans ((mean_le_iff P T s hc).mpr cap))

private theorem mix_bound (i : ℕ) (s : S) (f : S → ℝ) (D : ℝ)
    (cap : ∀ t, reaches P T i s t → f t ≤ D * tick T t) :
    mix P T i f s ≤ D * surv P T i s := by
  induction i generalizing s with
  | zero => exact cap s rfl
  | succ i ih =>
    rw [mix, surv, mix]
    unfold flow
    split
    next h =>
      rw [← avgMul]
      apply sum_le_sum
      intro x _
      rcases (P.nn x).eq_or_lt with e|p
      · simp [← e]
      · exact mul_le_mul_of_nonneg_left
          (ih (T.next s x) fun t ht => cap t ⟨h,x,p,ht⟩) p.le
    · simp

private theorem tick_bound (s : S) (m : ℕ) (D : ℝ) (h : wait Q T m s ≤ D) :
    wait Q T m s ≤ D * tick T s := by
  cases e : T.live s
  · cases m <;> simp [wait,tick,flow,e]
  · simpa [tick,e] using h

theorem pollak_le_iff (s : S) {D : ℝ} (hd : 0 ≤ D) :
    pollak P Q T s ≤ ENNReal.ofReal D ↔ Pollak P Q T s D := by
  simp only [pollak, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hd]
  constructor
  · intro h i m
    rcases (mixNN P T (f := tick T) (by intro t; unfold tick; split <;> norm_num) i s).eq_or_lt with e|p
    · have a := mix_bound P T i s (wait Q T m) m
        (fun t _ => tick_bound Q T t m _ (bounds Q T m t).2.1)
      change 0 = surv P T i s at e
      rw [← e, mul_zero] at a ⊢
      exact a
    · exact (div_le_iff₀ p).mp (h i p m)
  · exact fun h i p m => (div_le_iff₀ p).mpr (h i m)

theorem lorden_le_iff (s : S) {D : ℝ} (hd : 0 ≤ D) :
    lorden P Q T s ≤ ENNReal.ofReal D ↔
      ∀ i t, reaches P T i s t → ∀ m, wait Q T m t ≤ D := by
  simp only [lorden, iSup_le_iff, mean_le_iff Q T _ hd]

theorem pollak_le_lorden (s : S) : pollak P Q T s ≤ lorden P Q T s := by
  by_cases ht : lorden P Q T s = ⊤
  · rw [ht]; exact le_top
  have cap := (lorden_le_iff P Q T s ENNReal.toReal_nonneg).mp
    (ENNReal.ofReal_toReal ht).symm.le
  refine le_trans ((pollak_le_iff P Q T s ENNReal.toReal_nonneg).mpr ?_)
    (ENNReal.ofReal_toReal ht).le
  exact fun i m => mix_bound P T i s _ _ fun t h => tick_bound Q T t m _ (cap i t h m)

theorem start_le_pollak (s : S) (h : T.live s = true) : mean Q T s ≤ pollak P Q T s := by
  by_cases ht : pollak P Q T s = ⊤
  · rw [ht]; exact le_top
  have cap := (pollak_le_iff P Q T s ENNReal.toReal_nonneg).mp
    (ENNReal.ofReal_toReal ht).symm.le
  refine le_trans ((mean_le_iff Q T s ENNReal.toReal_nonneg).mpr ?_)
    (ENNReal.ofReal_toReal ht).le
  intro n
  simpa [mix,surv,tick,h] using cap 0 n

/-- The information is in nats. The equality P e = Q is pointwise. -/
def info (e : X → ℝ) := avg Q (fun x => log (e x))

/-- Uniform lower bound including competitors of infinite ARL or infinite risk. -/
theorem pollak_lorden_lower_bound (e : X → ℝ)
    (lr : ∀ x, P.p x * e x = Q.p x) (he : ∀ x, 0 < e x)
    (hi : 0 < info Q e) {B ε : ℝ} (hp : 0 < ε) (hu : ε ≤ 1)
    (hb : 0 < B) (hl : 1 ≤ log B)
    (large : 2 - 2 * log (ε/4) + 1/info Q e ≤ ε/2 * log B)
    (s : S) (arl : ENNReal.ofReal B ≤ mean P T s) :
    ENNReal.ofReal ((1-ε)*log B / info Q e) ≤ pollak P Q T s ∧
      pollak P Q T s ≤ lorden P Q T s := by
  refine ⟨?_,pollak_le_lorden P Q T s⟩
  by_cases ht : pollak P Q T s = ⊤
  · rw [ht]; exact le_top
  exact (ENNReal.ofReal_le_iff_le_toReal ht).mpr
    (constantOne P Q e lr he rfl hi hp hu hb hl large T s ((arl_iff P T s).mpr arl)
      ((pollak_le_iff P Q T s ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal ht).symm.le))
end Risks


/-! ## Pathwise restart comparison, including zero factors

All input lists run oldest first. Index i = pre.length is arbitrary and
ν = i+1. A pathwise delay comparison means inclusion of hit events at
every deadline, without equality of individual post-change delays.
-/

def Renewal (f : ℝ → ℝ → ℝ) := f = page ∨ f = sr
def Valid (xs : List ℝ) := ∀ x ∈ xs, 0 ≤ x

section Paths
variable {f : ℝ → ℝ → ℝ}

private theorem update_lower (k : Renewal f) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    max 1 a * x ≤ f a x := by
  rcases k with rfl|rfl
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) hx

private theorem update_nn (k : Renewal f) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ f a x := (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hx).trans (update_lower k ha hx)

private theorem update_mono (k : Renewal f) {a b x : ℝ} (h : a ≤ b) (hx : 0 ≤ x) :
    f a x ≤ f b x := by
  rcases k with rfl|rfl
  · exact mul_le_mul_of_nonneg_right (max_le_max le_rfl h) hx
  · exact mul_le_mul_of_nonneg_right (add_le_add_right h _) hx

theorem fold_nonneg (k : Renewal f) {xs : List ℝ} (v : Valid xs) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ xs.foldl f a := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (fun y hy => v y (List.mem_cons_of_mem _ hy)) (update_nn k ha (v x (by simp)))

theorem fold_monotone (k : Renewal f) {xs : List ℝ} (v : Valid xs) {a b : ℝ} (h : a ≤ b) :
    xs.foldl f a ≤ xs.foldl f b := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    exact ih (fun y hy => v y (List.mem_cons_of_mem _ hy)) (update_mono k h (v x (by simp)))

theorem restart_dominance (k : Renewal f) {pre post : List ℝ} (p : Valid pre) (q : Valid post) :
    post.foldl f 0 ≤ (pre ++ post).foldl f 0 := by
  rw [List.foldl_append]
  exact fold_monotone k q (fold_nonneg k p le_rfl)

theorem sr_restart_dominance {pre post : List ℝ} (p : Valid pre) (q : Valid post) :
    post.foldl sr 0 ≤ (pre ++ post).foldl sr 0 :=
  restart_dominance (Or.inr rfl) p q

theorem cusum_and_sr_restart_dominance {pre post : List ℝ} (p : Valid pre) (q : Valid post) :
    post.foldl page 0 ≤ (pre ++ post).foldl page 0 ∧
    post.foldl sr 0 ≤ (pre ++ post).foldl sr 0 :=
  ⟨restart_dominance (Or.inl rfl) p q, sr_restart_dominance p q⟩

theorem product_le_restart (k : Renewal f) {xs : List ℝ} (v : Valid xs) :
    xs.prod ≤ max 1 (xs.foldl f 0) := by
  induction xs using List.reverseRecOn with
  | nil => exact le_max_left _ _
  | append_singleton xs x ih =>
    have h : Valid xs := fun y hy => v y (by simp [hy])
    have hx := v x (by simp)
    rw [List.prod_append, List.prod_singleton,List.foldl_append, List.foldl_cons,List.foldl_nil]
    exact ((mul_le_mul_of_nonneg_right (ih h) hx).trans
      (update_lower k (fold_nonneg k h le_rfl) hx)).trans (le_max_right _ _)

/-- A hit during the next n observations, excluding the initial state. -/
def hitBy (f : ℝ → ℝ → ℝ) (B : ℝ) (pre post : List ℝ) (n : ℕ) :=
  ∃ j, 0 < j ∧ j ≤ n ∧ j ≤ post.length ∧ B ≤ (pre ++ post.take j).foldl f 0

theorem hitBy_restart (k : Renewal f) {pre post : List ℝ} (p : Valid pre) (q : Valid post)
    {B : ℝ} {n : ℕ} (hit : hitBy f B [] post n) : hitBy f B pre post n := by
  obtain ⟨j,a,b,c,d⟩ := hit
  rw [List.nil_append] at d
  exact ⟨j,a,b,c,d.trans (restart_dominance k p (fun y hy => q y (List.mem_of_mem_take hy)))⟩

theorem cusum_delay_independent_of_prefix {pre post : List ℝ} (p : Valid pre) (q : Valid post)
    {B : ℝ} (hb : 1 < B) (n : ℕ) :
    (hitBy page B [] post n → hitBy page B pre post n) ∧
    ((∃ j, 0 < j ∧ j ≤ n ∧ j ≤ post.length ∧ B ≤ (post.take j).prod) →
      hitBy page B pre post n) := by
  refine ⟨hitBy_restart (Or.inl rfl) p q, ?_⟩
  rintro ⟨j,a,b,c,d⟩
  have v : Valid (post.take j) := fun y hy => q y (List.mem_of_mem_take hy)
  have h := d.trans (product_le_restart (f := page) (Or.inl rfl) v)
  exact ⟨j,a,b,c,((le_max_iff.mp h).resolve_left hb.not_ge).trans
    (restart_dominance (Or.inl rfl) p v)⟩

theorem single_zero_kill_countermodel {pre : List ℝ} (p : Valid pre) (z : 0 ∈ pre) :
    (∀ post : List ℝ, (pre ++ post).prod = 0) ∧
    8 ≤ (pre ++ [8]).foldl page 0 ∧ 8 ≤ (pre ++ [8]).foldl sr 0 := by
  have h := cusum_and_sr_restart_dominance p (post := [8]) (by
    intro x hx; simp at hx; rw [hx]; norm_num)
  refine ⟨fun post => by rw [List.prod_append, List.prod_eq_zero z, zero_mul], ?_⟩
  norm_num [page, sr] at h ⊢
  exact h

end Paths


/-- For a losing prefix and consecutive wins, Page forgets all prior losses.
The single-start product needs exactly one extra win per losing observation. -/
theorem unreset_linear_stall (t b n : ℕ) (hb : 0 < b) :
    (((2:ℝ)^b ≤ (List.replicate t (1/2:ℝ) ++ List.replicate n 2).prod) ↔ t+b ≤ n) ∧
    (((2:ℝ)^b ≤ (List.replicate t (1/2:ℝ) ++ List.replicate n 2).foldl page 0) ↔ b ≤ n) := by
  have loss (j : ℕ) : (List.replicate j (1/2:ℝ)).foldl page 0 ≤ 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons,List.foldl_nil,
        page, max_eq_left ih]
      norm_num
  have win (j : ℕ) :
      (List.replicate t (1/2:ℝ) ++ List.replicate (j+1) 2).foldl page 0 = 2^(j+1) := by
    induction j with
    | zero =>
      rw [List.foldl_append]
      change page ((List.replicate t (1/2:ℝ)).foldl page 0) 2 = 2^1
      rw [page, max_eq_left (loss t),one_mul,pow_one]
    | succ j ih =>
      rw [List.replicate_succ' (n := j+1), ← List.append_assoc,List.foldl_append,
        List.foldl_cons,List.foldl_nil,ih,page,max_eq_right (one_le_pow₀ (by norm_num)),pow_succ _ (j+1)]
  constructor
  · rw [List.prod_append,List.prod_replicate,List.prod_replicate,div_pow,one_pow,
      one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add, add_comm b t,
      pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)]
  · cases n with
    | zero =>
      rw [List.replicate_zero, List.append_nil]
      exact iff_of_false (not_le.mpr ((loss t).trans_lt (one_lt_pow₀ (by norm_num) hb.ne')))
        hb.not_ge
    | succ j => rw [win j, pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)]

theorem unreset_linear_stall_5000_witness :
    ∀ n : ℕ,
      ((2:ℝ)^10 ≤ (List.replicate 5000 (1/2:ℝ) ++ List.replicate n 2).prod ↔ 5010 ≤ n) ∧
      ((2:ℝ)^10 ≤ (List.replicate 5000 (1/2:ℝ) ++ List.replicate n 2).foldl page 0 ↔ 10 ≤ n) :=
  fun n => unreset_linear_stall 5000 10 n (by decide)


/-! ## Fresh-start equality and minimax risks -/

structure Signal (P Q : Law X) where
  e : X → ℝ
  U : ℝ
  positive : ∀ x, 0 < e x
  ratio : ∀ x, P.p x * e x = Q.p x
  nonneg : 0 ≤ U
  jump : ∀ x, log (e x) ≤ U
  growth : 0 < info Q e

section Optimality
variable {P Q : Law X} (A : Signal P Q) {f : ℝ → ℝ → ℝ}

theorem renewal_eligible (k : Renewal f) {B : ℝ} (hb : 0 < B) :
    ENNReal.ofReal B ≤ mean P (detector f A.e B) 0 := by
  have fair : avg P A.e = 1 := by simp only [avg, A.ratio, Q.unit]
  have h := bothARL P A.e (fun x => (A.positive x).le) fair.le hb
  apply (arl_iff P _ _).mp
  rcases k with rfl|rfl
  · exact h.2.1
  · exact h.1

/-- Every reachable state has nonnegative wealth. -/
theorem reachable_nonneg (k : Renewal f) {B r t : ℝ} {i : ℕ} (hr : 0 ≤ r)
    (h : reaches P (detector f A.e B) i r t) : 0 ≤ t := by
  induction i generalizing r with
  | zero => exact (show t = r from h).symm ▸ hr
  | succ i ih =>
    obtain ⟨_,x,_,hx⟩ := h
    exact ih (update_nn k hr (A.positive x).le) hx

theorem delay_antitone (k : Renewal f) (B : ℝ) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    wait Q (detector f A.e B) n b ≤ wait Q (detector f A.e B) n a := by
  induction n generalizing a b with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases h : b < B
    · rw [wait,wait]
      simp only [tick,flow,detector,decide_eq_true_eq,h,hab.trans_lt h,↓reduceIte]
      exact add_le_add le_rfl (avgMono Q fun x => ih (update_mono k hab (A.positive x).le))
    · apply le_trans _ (bounds Q _ (n+1) a).1
      simp [wait,tick,flow,detector,h]

theorem worst_at_fresh_start (k : Renewal f) {B : ℝ} (hb : 0 < B) :
    let T := detector f A.e B
    lorden P Q T 0 = mean Q T 0 ∧ pollak P Q T 0 = mean Q T 0 := by
  let T := detector f A.e B
  have lp := pollak_le_lorden P Q T 0
  have sp := start_le_pollak P Q T 0 (by simp [T,detector,hb])
  have ls : lorden P Q T 0 ≤ mean Q T 0 := by
    refine iSup_le fun i => iSup_le fun t => iSup_le fun h => iSup_le fun n => ?_
    exact (ENNReal.ofReal_le_ofReal (delay_antitone A k B n
      (reachable_nonneg A k le_rfl h))).trans (censored_le_mean Q T n 0)
  exact ⟨le_antisymm ls (sp.trans lp), le_antisymm (lp.trans ls) sp⟩

theorem uniform_delay_upper (k : Renewal f) {B : ℝ} (hb : 1 < B) {r : ℝ} (hr : 0 ≤ r) :
    mean Q (detector f A.e B) r ≤ ENNReal.ofReal ((log B + A.U) / info Q A.e) := by
  refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
  apply (delay_antitone A k B n hr).trans
  apply (le_div_iff₀ A.growth).mpr
  have z := renewalDelay Q A.e f (fun _ h x => update_lower k h (A.positive x).le)
    A.positive hb A.nonneg A.jump n 0 (zero_lt_one.trans hb) le_rfl
  rw [mul_comm]
  simpa [info] using z


/-- The infimum ranges over arbitrary state types, including complete prefix
histories. There is no finite-state or threshold-policy restriction. -/
inductive Criterion where
  | pollak
  | lorden

def risk (P Q : Law X) (j : Criterion) (T : Policy X S) (s : S) : ℝ≥0∞ :=
  match j with
  | .pollak => pollak P Q T s
  | .lorden => lorden P Q T s

def minimax (P Q : Law X) (j : Criterion) (B : ℝ) : ℝ≥0∞ :=
  ⨅ (Y : Type) (T : Policy X Y) (s : Y) (_ : ENNReal.ofReal B ≤ mean P T s), risk P Q j T s

theorem minimax_le (j : Criterion) {B : ℝ} (T : Policy X S) (s : S)
    (arl : ENNReal.ofReal B ≤ mean P T s) : minimax P Q j B ≤ risk P Q j T s := by
  unfold minimax
  exact iInf_le_of_le S (iInf_le_of_le T (iInf_le_of_le s (iInf_le_of_le arl le_rfl)))

theorem minimax_order (P Q : Law X) (B : ℝ) :
    minimax P Q .pollak B ≤ minimax P Q .lorden B := by
  refine le_iInf fun Y => le_iInf fun T => le_iInf fun s => le_iInf fun h => ?_
  exact (minimax_le (Q := Q) .pollak T s h).trans (pollak_le_lorden P Q T s)

/-- A single threshold suffices for all onset times, both criteria and both
renewal rules. No assumption that the minimax infimum is attained is needed. -/
theorem extended_mean_lorden_pollak_squeeze (k : Renewal f) {B ε : ℝ}
    (hp : 0 < ε) (hu : ε ≤ 1) (hb : 1 < B) (hl : 1 ≤ log B)
    (large : 2 - 2 * log (ε/4) + 1/info Q A.e ≤ ε/2 * log B)
    (jump : A.U ≤ ε * log B) :
    let T := detector f A.e B
    let I := info Q A.e
    ENNReal.ofReal B ≤ mean P T 0 ∧
    ENNReal.ofReal ((1-ε)*log B / I) ≤ minimax P Q .pollak B ∧
    minimax P Q .pollak B ≤ minimax P Q .lorden B ∧
    minimax P Q .lorden B ≤ lorden P Q T 0 ∧
    lorden P Q T 0 = pollak P Q T 0 ∧ pollak P Q T 0 = mean Q T 0 ∧
    mean Q T 0 ≤ ENNReal.ofReal ((log B + A.U)/I) ∧
    ENNReal.ofReal ((log B + A.U)/I) ≤ ENNReal.ofReal ((1+ε)*log B/I) := by
  have b := zero_lt_one.trans hb
  have arl := renewal_eligible A k b
  obtain ⟨l,p⟩ := worst_at_fresh_start A k b
  refine ⟨arl,?_,minimax_order P Q B,minimax_le .lorden _ _ arl,l.trans p.symm,p,
    uniform_delay_upper A k hb le_rfl, ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by linarith) A.growth.le)⟩
  refine le_iInf fun Y => le_iInf fun T => le_iInf fun s => le_iInf fun h => ?_
  exact (pollak_lorden_lower_bound P Q T A.e A.ratio A.positive A.growth hp hu b hl large s h).1


/-- Ratios are used only after the upper bound has ruled out infinity. -/
def normalized (I : ℝ) (J : ℝ → ℝ≥0∞) (B : ℝ) := (J B).toReal * I / log B

theorem risk_sandwich_limit (k : Renewal f) (J : ℝ → ℝ≥0∞)
    (between : ∀ B, 1 < B → minimax P Q .pollak B ≤ J B ∧
      J B ≤ mean Q (detector f A.e B) 0) :
    Tendsto (normalized (info Q A.e) J) atTop (nhds 1) := by
  let I := info Q A.e
  have hi : 0 < I := A.growth
  have window {ε : ℝ} (hp : 0 < ε) (hu : ε ≤ 1) :
      ∀ᶠ B : ℝ in atTop, 1-ε ≤ normalized I J B ∧ normalized I J B ≤ 1+ε := by
    filter_upwards [eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1),
      tendsto_log_atTop.eventually (eventually_ge_atTop ((2-2*log (ε/4)+1/I)/(ε/2))),
      tendsto_log_atTop.eventually (eventually_ge_atTop (A.U/ε))] with B hb hl h1 h2
    have lp : 0 < log B := log_pos hb
    have g := (div_le_iff₀' (half_pos hp)).mp h1
    have u := (div_le_iff₀' hp).mp h2
    obtain ⟨_,lo,_,_,_,_,up,tail⟩ := extended_mean_lorden_pollak_squeeze A k hp hu hb hl g u
    have boundsJ := between B hb
    have topJ : J B ≤ ENNReal.ofReal ((1+ε)*log B/I) :=
      boundsJ.2.trans (up.trans tail)
    have fin : J B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top topJ
    have low := (ENNReal.ofReal_le_iff_le_toReal fin).mp (lo.trans boundsJ.1)
    have high := ENNReal.toReal_le_of_le_ofReal (by positivity) topJ
    exact ⟨(le_div_iff₀ lp).mpr ((div_le_iff₀ hi).mp low),
      (div_le_iff₀ lp).mpr ((le_div_iff₀ hi).mp high)⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have h := window (ε := min 1 ((1-a)/2)) (by positivity) (min_le_left _ _)
    filter_upwards [h] with B b
    exact lt_of_lt_of_le (by linarith [min_le_right (1:ℝ) ((1-a)/2)]) b.1
  · intro a ha
    have h := window (ε := min 1 ((a-1)/2)) (by positivity) (min_le_left _ _)
    filter_upwards [h] with B b
    exact lt_of_le_of_lt b.2 (by linarith [min_le_right (1:ℝ) ((a-1)/2)])

theorem first_order_constant_one (k : Renewal f) (j : Criterion) :
    Tendsto (normalized (info Q A.e) (minimax P Q j)) atTop (nhds 1) ∧
    Tendsto (normalized (info Q A.e) (fun B => risk P Q j (detector f A.e B) 0))
      atTop (nhds 1) := by
  have comp (B : ℝ) (hb : 1 < B) :
      minimax P Q .pollak B ≤ minimax P Q j B ∧
      minimax P Q j B ≤ risk P Q j (detector f A.e B) 0 ∧
      risk P Q j (detector f A.e B) 0 = mean Q (detector f A.e B) 0 := by
    have b := zero_lt_one.trans hb
    refine ⟨?_,minimax_le j _ _ (renewal_eligible A k b),?_⟩
    · cases j
      · exact le_rfl
      · exact minimax_order P Q B
    · cases j
      · exact (worst_at_fresh_start A k b).2
      · exact (worst_at_fresh_start A k b).1
  constructor
  · apply risk_sandwich_limit A k
    intro B hb
    obtain ⟨a,b,c⟩ := comp B hb
    exact ⟨a,b.trans c.le⟩
  · apply risk_sandwich_limit A k
    intro B hb
    obtain ⟨a,b,c⟩ := comp B hb
    exact ⟨a.trans b,c.le⟩

theorem unique_minimax_coefficient (j : Criterion) {c : ℝ}
    (h : Tendsto (normalized (info Q A.e) (minimax P Q j)) atTop (nhds c)) : c = 1 :=
  tendsto_nhds_unique h (first_order_constant_one A (f := page) (Or.inl rfl) j).1

end Optimality


/-! ## Nondegenerate binary experiments and the zero-information boundary -/

def twoModel : Signal (coin (1/3) (by norm_num) (by norm_num))
    (coin (2/3) (by norm_num) (by norm_num)) where
  e := bet 2
  U := log 2
  positive x := by cases x <;> norm_num [bet]
  ratio x := by cases x <;> norm_num [coin,bet]
  nonneg := log_nonneg (by norm_num)
  jump x := by cases x <;> apply log_le_log <;> norm_num [bet]
  growth := by
    simp only [info,avg,coin,Fintype.sum_bool,bet,Bool.false_eq_true,↓reduceIte,one_div,log_inv]
    linarith [log_pos (by norm_num : (1:ℝ) < 2)]

def fourModel : Signal (coin (1/5) (by norm_num) (by norm_num))
    (coin (4/5) (by norm_num) (by norm_num)) where
  e := bet 4
  U := log 4
  positive x := by cases x <;> norm_num [bet]
  ratio x := by cases x <;> norm_num [coin,bet]
  nonneg := log_nonneg (by norm_num)
  jump x := by cases x <;> apply log_le_log <;> norm_num [bet]
  growth := by
    simp only [info,avg,coin,Fintype.sum_bool,bet,Bool.false_eq_true,↓reduceIte,one_div,log_inv]
    linarith [log_pos (by norm_num : (1:ℝ) < 4)]

theorem dyadic_witness {f : ℝ → ℝ → ℝ} (k : Renewal f) :
    let P := coin (1/3) (by norm_num) (by norm_num)
    let Q := coin (2/3) (by norm_num) (by norm_num)
    let T := detector f (bet 2) 64
    info Q (bet 2) = log 2/3 ∧ ENNReal.ofReal 64 ≤ mean P T 0 ∧
      lorden P Q T 0 ≤ ENNReal.ofReal 21 := by
  have id : info (coin (2/3) (by norm_num) (by norm_num)) (bet 2) = log 2/3 := by
    simp only [info,avg,coin,Fintype.sum_bool,bet,Bool.false_eq_true,↓reduceIte,one_div,log_inv]
    ring
  refine ⟨id,renewal_eligible twoModel k (by norm_num),?_⟩
  apply le_trans (worst_at_fresh_start twoModel k (B := 64) (by norm_num)).1.le
  refine (uniform_delay_upper twoModel k (by norm_num : (1:ℝ) < 64) le_rfl).trans
    (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_iff₀ twoModel.growth).mpr
  change log 64 + log 2 ≤ 21 * info (coin (2/3) (by norm_num) (by norm_num)) (bet 2)
  rw [id, show (64:ℝ) = 2^6 by norm_num, log_pow]
  norm_num
  linarith

theorem quaternary_witness {f : ℝ → ℝ → ℝ} (k : Renewal f) :
    let P := coin (1/5) (by norm_num) (by norm_num)
    let Q := coin (4/5) (by norm_num) (by norm_num)
    let T := detector f (bet 4) 64
    info Q (bet 4) = 3*log 4/5 ∧ ENNReal.ofReal 64 ≤ mean P T 0 ∧
      lorden P Q T 0 ≤ ENNReal.ofReal (20/3) := by
  have id : info (coin (4/5) (by norm_num) (by norm_num)) (bet 4) = 3*log 4/5 := by
    simp only [info,avg,coin,Fintype.sum_bool,bet,Bool.false_eq_true,↓reduceIte,one_div,log_inv]
    ring
  refine ⟨id,renewal_eligible fourModel k (by norm_num),?_⟩
  apply le_trans (worst_at_fresh_start fourModel k (B := 64) (by norm_num)).1.le
  refine (uniform_delay_upper fourModel k (by norm_num : (1:ℝ) < 64) le_rfl).trans
    (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_iff₀ fourModel.growth).mpr
  change log 64 + log 4 ≤ 20/3 * info (coin (4/5) (by norm_num) (by norm_num)) (bet 4)
  rw [id, show (64:ℝ) = 4^3 by norm_num, log_pow]
  norm_num
  linarith

theorem zero_information_countermodel :
    let P := coin (1/2) (by norm_num) (by norm_num)
    let T : Policy Bool ℝ := detector page (fun _ => 1) 4
    info P (fun _ => 1) = 0 ∧ mean P T 0 = ⊤ ∧ pollak P P T 0 = ⊤ := by
  let P := coin (1/2) (by norm_num) (by norm_num)
  let T : Policy Bool ℝ := detector page (fun _ => 1) 4
  have top : mean P T 0 = ⊤ := by
    by_contra h
    obtain ⟨n,hn⟩ := exists_nat_gt (mean P T 0).toReal
    have e : wait P T n 0 = n := by
      cases n with
      | zero => simp [wait]
      | succ m =>
        have a : wait P T m 1 = m := noDriftNoPage m
        have live : T.live 0 = true := by norm_num [T,detector]
        have next (x : Bool) : T.next 0 x = 1 := by norm_num [T,detector,page]
        rw [wait]
        simp only [tick,flow,live,↓reduceIte,next,avgK,a,Nat.cast_succ,add_comm]
    exact hn.not_ge (e ▸ (ENNReal.ofReal_le_iff_le_toReal h).mp (censored_le_mean P T n 0))
  exact ⟨by simp [info,avg],top,top_unique (top ▸ start_le_pollak P P T 0
    (by norm_num [T,detector]))⟩


/-! ## Transport to infinite observation streams

A cylinder realization can live on any measurable space. The measurable
partition and one-step mass identities below are the only required facts
about its product law. The list indexing cylinders grows by cons. A delay
is the sum of its measurable survival indicators, with value infinity on
a run that never stops. Atom means and survival-conditional means are
identified by equalities of nonnegative integrals, including infinite values.
-/

section Streams
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P Q : Law X} {i : ℕ}

structure Cylinders (μ : Measure Ω) (P Q : Law X) (i : ℕ) where
  cell : List X → Set Ω
  root : cell [] = Set.univ
  total : μ Set.univ = 1
  meas : ∀ h, MeasurableSet (cell h)
  split : ∀ h, (⋃ x, cell (x :: h)) = cell h
  disj : ∀ h x y, x ≠ y → Disjoint (cell (x :: h)) (cell (y :: h))
  step : ∀ h x, μ (cell (x :: h)) = μ (cell h) *
    ENNReal.ofReal ((if h.length < i then P else Q).p x)

variable (C : Cylinders μ P Q i) (T : Policy X S)

def alive : ℕ → List X → S → Set Ω
  | 0, h, s => if T.live s then C.cell h else ∅
  | n+1, h, s => if T.live s then ⋃ x, alive n (x :: h) (T.next s x) else ∅

private theorem alive_sub (n : ℕ) (h : List X) (s : S) : alive C T n h s ⊆ C.cell h := by
  induction n generalizing h s with
  | zero => rw [alive]; split <;> simp
  | succ n ih =>
    rw [alive]
    split
    · rw [← C.split h]
      exact Set.iUnion_mono fun x => ih _ _
    · exact Set.empty_subset _

private theorem alive_meas (n : ℕ) (h : List X) (s : S) :
    MeasurableSet (alive C T n h s) := by
  induction n generalizing h s with
  | zero => rw [alive]; split
            · exact C.meas h
            · exact MeasurableSet.empty
  | succ n ih =>
    rw [alive]
    split
    · exact MeasurableSet.iUnion fun x => ih _ _
    · exact MeasurableSet.empty

private theorem survival_step (n : ℕ) (h : List X) (s : S) (R : Law X)
    (law : (if h.length < i then P else Q) = R)
    (g : S → ℝ) (nn : ∀ t, 0 ≤ g t)
    (step : ∀ x, μ (alive C T n (x :: h) (T.next s x)) =
      μ (C.cell (x :: h)) * ENNReal.ofReal (g (T.next s x))) :
    μ (alive C T (n+1) h s) = μ (C.cell h) * ENNReal.ofReal (flow R T g s) := by
  rw [alive,flow]
  split
  · have dis : Pairwise (fun x y => Disjoint (alive C T n (x :: h) (T.next s x))
        (alive C T n (y :: h) (T.next s y))) := by
      intro x y ne
      exact (C.disj h x y ne).mono (alive_sub C T _ _ _) (alive_sub C T _ _ _)
    rw [measure_iUnion dis (fun x => alive_meas C T _ _ _),tsum_fintype,avg,
      ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (R.nn x) (nn _)), Finset.mul_sum]
    exact sum_congr rfl fun x _ => by rw [step,C.step,law,ENNReal.ofReal_mul (R.nn x),mul_assoc]
  · simp

private theorem surv_nn (R : Law X) (n : ℕ) (s : S) : 0 ≤ surv R T n s :=
  mixNN R T (by intro t; unfold tick; split <;> norm_num) n s

theorem tail_on_atom (m : ℕ) (h : List X) (after : i ≤ h.length) (s : S) :
    μ (alive C T m h s) = μ (C.cell h) * ENNReal.ofReal (surv Q T m s) := by
  induction m generalizing h s with
  | zero => simp only [alive,surv,mix,tick]; split <;> simp
  | succ n ih =>
    exact survival_step C T n h s Q (ite_eq_right after.not_gt) _ (surv_nn T Q n)
      (fun x => ih _ (by simp; omega) _)

theorem mixed_tail (j m : ℕ) (h : List X) (cut : h.length + j = i) (s : S) :
    μ (alive C T (j+m) h s) =
      μ (C.cell h) * ENNReal.ofReal (mix P T j (surv Q T m) s) := by
  induction j generalizing h s with
  | zero => rw [zero_add]; exact tail_on_atom C T m h (by omega) s
  | succ n ih =>
    rw [Nat.succ_add]
    exact survival_step C T (n+m) h s P (ite_eq_left (by omega)) _
      (mixNN P T (surv_nn T Q m) n) (fun x => ih _ (by simp; omega) _)

theorem survival_mass (s : S) :
    μ (alive C T i [] s) = ENNReal.ofReal (surv P T i s) := by
  simpa [C.root,C.total,surv,mix] using mixed_tail C T i 0 [] (by simp) s


/-- Count remaining observations after j steps on each surviving path. -/
def remaining (h : List X) (s : S) (j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' m, (alive C T (j+m) h s).indicator 1 ω

private theorem residual_integral (h : List X) (s : S) (j : ℕ) :
    (∫⁻ ω, remaining C T h s j ω ∂μ) =
      ⨆ n, ∑ m ∈ range n, μ (alive C T (j+m) h s) := by
  unfold remaining
  rw [lintegral_tsum, ENNReal.tsum_eq_iSup_nat]
  · simp_rw [lintegral_indicator_one (alive_meas C T _ _ _)]
  · intro m
    exact (measurable_one.indicator (alive_meas C T _ _ _)).aemeasurable

private theorem sum_surv (j : ℕ) (s : S) (n : ℕ) :
    ∑ m ∈ range n, ENNReal.ofReal (mix P T j (surv Q T m) s) =
      ENNReal.ofReal (mix P T j (wait Q T n) s) := by
  induction n with
  | zero =>
    have zero (k : ℕ) (t : S) : mix P T k (wait Q T 0) t = 0 := by
      induction k generalizing t with
      | zero => rfl
      | succ k ih => simp [mix,flow,ih]
    simp [zero]
  | succ n ih =>
    have add : wait Q T (n+1) = fun t => surv Q T n t + wait Q T n t :=
      funext (horizonShift Q T n)
    rw [sum_range_succ,ih,add,mixAdd,ENNReal.ofReal_add
      (mixNN P T (surv_nn T Q n) j s) (mixNN P T (fun t => (bounds Q T n t).1) j s), add_comm]

/-- Integral over the atom equals its mass times its conditional delay. -/
theorem atom_mean (h : List X) (after : i ≤ h.length) (s : S) :
    (∫⁻ ω, remaining C T h s 0 ω ∂μ) = μ (C.cell h) * mean Q T s := by
  rw [residual_integral,mean,ENNReal.mul_iSup]
  apply iSup_congr
  intro n
  simp_rw [zero_add,tail_on_atom C T _ h after, ← Finset.mul_sum]
  exact congrArg (μ (C.cell h) * ·) (sum_surv (P := P) (Q := Q) T 0 s n)

/-- Pollak's conditional mean at a fixed onset on an infinite stream. -/
theorem survival_conditional_mean (s : S) (pos : 0 < surv P T i s) :
    (∫⁻ ω, remaining C T [] s i ω ∂μ) / μ (alive C T i [] s) =
      ⨆ n, ENNReal.ofReal (mix P T i (wait Q T n) s / surv P T i s) := by
  rw [residual_integral,survival_mass,ENNReal.iSup_div]
  apply iSup_congr
  intro n
  simp_rw [mixed_tail C T i _ [] (by simp),C.root,C.total,one_mul,
    sum_surv T,ENNReal.ofReal_div_of_pos pos]

def visit : ℕ → List X → S → List X → S → Prop
  | 0, h, s, u, t => u = h ∧ t = s
  | j+1, h, s, u, t => T.live s = true ∧ ∃ x, visit j (x :: h) (T.next s x) u t

omit [Fintype X] in
private theorem visit_length (j : ℕ) (h u : List X) (s t : S) (v : visit T j h s u t) :
    u.length = h.length + j := by
  induction j generalizing h s with
  | zero => rw [v.1,Nat.add_zero]
  | succ j ih =>
    obtain ⟨_,x,hx⟩ := v
    have z := ih _ _ hx
    simp only [List.length_cons] at z
    omega

/-- Positive prefix atoms are exactly the histories used in the essential supremum. -/
theorem reaches_iff_atom (j : ℕ) (h : List X) (s t : S) (cut : h.length + j = i) :
    0 < μ (C.cell h) ∧ reaches P T j s t ↔
      ∃ u, visit T j h s u t ∧ 0 < μ (C.cell u) := by
  induction j generalizing h s with
  | zero => simp [visit,reaches,and_comm]
  | succ j ih =>
    have edge (x : X) : 0 < μ (C.cell (x :: h)) ↔ 0 < μ (C.cell h) ∧ 0 < P.p x := by
      rw [C.step,ite_eq_left (show h.length < i by omega),ENNReal.mul_pos_iff,
        ENNReal.ofReal_pos]
    constructor
    · rintro ⟨p,l,x,w,v⟩
      obtain ⟨u,hu,pu⟩ := (ih (x::h) (T.next s x) (by simp; omega)).mp ⟨(edge x).mpr ⟨p,w⟩,v⟩
      exact ⟨u,⟨l,x,hu⟩,pu⟩
    · rintro ⟨u,⟨l,x,hx⟩,pu⟩
      obtain ⟨a,v⟩ := (ih (x::h) (T.next s x) (by simp; omega)).mpr ⟨u,hx,pu⟩
      obtain ⟨p,w⟩ := (edge x).mp a
      exact ⟨p,l,x,w,v⟩

/-- At every onset, the atomwise essential supremum is the state formula.
No conditional mean is formed on a null cylinder. -/
theorem lorden_at_onset (s : S) :
    (⨆ t, ⨆ (_ : reaches P T i s t), mean Q T t) =
      ⨆ u, ⨆ t, ⨆ (_ : visit T i [] s u t), ⨆ (_ : 0 < μ (C.cell u)),
        (∫⁻ ω, remaining C T u t 0 ω ∂μ) / μ (C.cell u) := by
  have eq (u : List X) (t : S) (v : visit T i [] s u t) (p : 0 < μ (C.cell u)) :
      (∫⁻ ω, remaining C T u t 0 ω ∂μ) / μ (C.cell u) = mean Q T t := by
    have len : u.length = i := by simpa using visit_length T i [] u s t v
    have fin := ne_top_of_le_ne_top (by rw [C.total]; simp : μ Set.univ ≠ ⊤)
      (measure_mono (Set.subset_univ (C.cell u)))
    rw [atom_mean C T u len.ge]
    exact (ENNReal.mul_right_inj p.ne' fin).mp (ENNReal.mul_div_cancel p.ne' fin)
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun r => ?_
    obtain ⟨u,v,p⟩ := (reaches_iff_atom C T i [] s t (by simp)).mp
      ⟨by rw [C.root,C.total]; exact zero_lt_one,r⟩
    exact le_iSup_of_le u (le_iSup_of_le t (le_iSup_of_le v (le_iSup_of_le p (eq u t v p).ge)))
  · refine iSup_le fun u => iSup_le fun t => iSup_le fun v => iSup_le fun p => ?_
    have r := ((reaches_iff_atom C T i [] s t (by simp)).mpr ⟨u,v,p⟩).2
    exact le_iSup_of_le t (le_iSup_of_le r (eq u t v p).le)


theorem null_run_integral (N : Cylinders μ P P 0) (s : S) :
    (∫⁻ ω, remaining N T [] s 0 ω ∂μ) = mean P T s := by
  rw [atom_mean N T [] le_rfl,N.root,N.total,one_mul]

end Streams


/-! ## Chronological replay. The permutation acts only on episode cuts. -/

def replay (f : ℝ → ℝ → ℝ) (cuts : List ℕ) (rows : List (ℕ × ℝ)) (r : ℝ) :=
  rows.foldl (fun a x => if x.1 ∈ cuts then a else f a x.2) r

theorem replay_eq_cold (f : ℝ → ℝ → ℝ) (cuts : List ℕ) (rows : List (ℕ × ℝ)) (r : ℝ) :
    replay f cuts rows r =
      ((rows.filter (fun x => decide (x.1 ∉ cuts))).map Prod.snd).foldl f r := by
  induction rows generalizing r with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1 ∈ cuts
    · simpa [replay,h] using ih r
    · simpa [replay,h] using ih (f r x.2)

theorem cut_order_invariant (f : ℝ → ℝ → ℝ) {a b : List ℕ} (perm : a.Perm b)
    (rows : List (ℕ × ℝ)) (r : ℝ) : replay f a rows r = replay f b rows r := by
  rw [replay_eq_cold,replay_eq_cold]
  have e : (fun x : ℕ × ℝ => decide (x.1 ∉ a)) = (fun x => decide (x.1 ∉ b)) := by
    funext x
    simp only [perm.mem_iff]
  rw [e]

theorem time_order_countermodel :
    ([2,1/2] : List ℝ).foldl page 0 ≠ ([1/2,2] : List ℝ).foldl page 0 ∧
    ([2,1/2] : List ℝ).foldl sr 0 ≠ ([1/2,2] : List ℝ).foldl sr 0 := by
  norm_num [page,sr]



/-- Identify the information with D(Q ∥ P). The likelihood identity forces
zero Q mass at every P-null symbol, so the value of the log there is irrelevant. -/
theorem info_eq_kl (P Q : Law X) (e : X → ℝ) (lr : ∀ x, P.p x * e x = Q.p x) :
    info Q e = ∑ x, Q.p x * log (Q.p x / P.p x) := by
  unfold info avg
  apply sum_congr rfl
  intro x _
  by_cases hx : P.p x = 0
  · have hq : Q.p x = 0 := by rw [← lr x,hx,zero_mul]
    rw [hq,zero_mul,zero_mul]
  · have h : Q.p x / P.p x = e x := (div_eq_iff hx).mpr
      ((lr x).symm.trans (mul_comm _ _))
    rw [h]

/-- The minimax and attained limits with the KL sum written explicitly. -/
theorem first_order_kl {P Q : Law X} (A : Signal P Q) {f : ℝ → ℝ → ℝ}
    (k : Renewal f) (j : Criterion) :
    let D := ∑ x, Q.p x * log (Q.p x / P.p x)
    Tendsto (normalized D (minimax P Q j)) atTop (nhds 1) ∧
    Tendsto (normalized D (fun B => risk P Q j (detector f A.e B) 0)) atTop (nhds 1) := by
  have h := first_order_constant_one A k j
  rw [info_eq_kl P Q A.e A.ratio] at h
  exact h

#print axioms avgMono
#print axioms avgK
#print axioms avgAdd
#print axioms avgMul
#print axioms flowMono
#print axioms mixMono
#print axioms mixAdd
#print axioms mixMul
#print axioms mixStep
#print axioms mixNN
#print axioms bounds
#print axioms lordenPollak
#print axioms srCompensation
#print axioms stoppedPotential
#print axioms renewalARL
#print axioms bothARL
#print axioms renewalDelay
#print axioms conjugate
#print axioms transfer
#print axioms blockDual
#print axioms horizonShift
#print axioms pollakLower
#print axioms invalidDrift
#print axioms finiteMinimax
#print axioms logBlock
#print axioms constantOne
#print axioms noDriftNoPage
#print axioms censored_le_mean
#print axioms mean_le_iff
#print axioms arl_iff
#print axioms mix_bound
#print axioms tick_bound
#print axioms pollak_le_iff
#print axioms lorden_le_iff
#print axioms pollak_le_lorden
#print axioms start_le_pollak
#print axioms pollak_lorden_lower_bound
#print axioms update_lower
#print axioms update_nn
#print axioms update_mono
#print axioms fold_nonneg
#print axioms fold_monotone
#print axioms restart_dominance
#print axioms sr_restart_dominance
#print axioms cusum_and_sr_restart_dominance
#print axioms product_le_restart
#print axioms hitBy_restart
#print axioms cusum_delay_independent_of_prefix
#print axioms single_zero_kill_countermodel
#print axioms unreset_linear_stall
#print axioms unreset_linear_stall_5000_witness
#print axioms renewal_eligible
#print axioms reachable_nonneg
#print axioms delay_antitone
#print axioms worst_at_fresh_start
#print axioms uniform_delay_upper
#print axioms minimax_le
#print axioms minimax_order
#print axioms extended_mean_lorden_pollak_squeeze
#print axioms risk_sandwich_limit
#print axioms first_order_constant_one
#print axioms unique_minimax_coefficient
#print axioms dyadic_witness
#print axioms quaternary_witness
#print axioms zero_information_countermodel
#print axioms alive_sub
#print axioms alive_meas
#print axioms survival_step
#print axioms surv_nn
#print axioms tail_on_atom
#print axioms mixed_tail
#print axioms survival_mass
#print axioms residual_integral
#print axioms sum_surv
#print axioms atom_mean
#print axioms survival_conditional_mean
#print axioms visit_length
#print axioms reaches_iff_atom
#print axioms lorden_at_onset
#print axioms null_run_integral
#print axioms replay_eq_cold
#print axioms cut_order_invariant
#print axioms time_order_countermodel
#print axioms info_eq_kl
#print axioms first_order_kl

end JubileeV8.M28

