import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# W5. One lifetime budget and uncertain onset

Time i denotes i completed null exposures. The first changed draw is i+1.
Histories are newest first. All probabilities and expectations are computed
on finite trees. Lifetime and mean caps quantify over every censoring depth,
including paths which never alarm. Logarithms are natural.
-/

set_option autoImplicit false
noncomputable section
namespace JubileeV7.M28

open Finset Real

variable {X : Type} [Fintype X]

/-- The alternative mass of x is p x * r x ^ 2. -/
structure Model (X : Type) [Fintype X] where
  p : X → ℝ
  r : X → ℝ
  hp : ∀ x, 0 ≤ p x
  hr : ∀ x, 0 < r x
  unitP : ∑ x, p x = 1
  unitQ : ∑ x, p x * r x ^ 2 = 1

abbrev Hist (X : Type) := List X
abbrev Test (X : Type) := Hist X → Bool

/-- A stopping rule is represented by its surviving prefixes. -/
structure Rule (X : Type) where
  live : Test X
  init : live [] = true
  past : ∀ x h, live (x :: h) = true → live h = true

def allHist : Test X := fun _ => true

namespace Model
variable (M : Model X)

def drift := ∑ x, M.p x * M.r x ^ 2 * log (M.r x ^ 2)
def rho := ∑ x, M.p x * M.r x

theorem rho_nonneg : 0 ≤ M.rho :=
  sum_nonneg fun x _ => mul_nonneg (M.hp x) (M.hr x).le

def step (f : Hist X → ℝ) (h : Hist X) := ∑ x, M.p x * f (x :: h)

def E : ℕ → (Hist X → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => E n (M.step f)

variable {M} {n : ℕ} {f g : Hist X → ℝ}

theorem mono (M : Model X) (le : ∀ h : Hist X, h.length = n → f h ≤ g h) :
    M.E n f ≤ M.E n g := by
  induction n generalizing f g with
  | zero => exact le [] rfl
  | succ n ih =>
    apply ih
    intro h hh
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le (x :: h) (by simp [hh])) (M.hp x)

theorem eqOn (M : Model X) (he : ∀ h : Hist X, h.length = n → f h = g h) :
    M.E n f = M.E n g :=
  le_antisymm (M.mono fun h e => (he h e).le) (M.mono fun h e => (he h e).ge)

variable (M) (n : ℕ)

theorem constE (c : ℝ) : M.E n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [E]
    exact (M.eqOn (g := fun _ => c) fun _ _ => by rw [step, ← sum_mul, M.unitP, one_mul]).trans ih

theorem addE (f g : Hist X → ℝ) :
    M.E n (fun h => f h + g h) = M.E n f + M.E n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [E, E, E, ← ih]
    exact M.eqOn fun _ _ => by simp only [step, mul_add, sum_add_distrib]

theorem mulE (c : ℝ) (f : Hist X → ℝ) :
    M.E n (fun h => c * f h) = c * M.E n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [E, E, ← ih]
    apply M.eqOn
    intro h _
    simp only [step, mul_sum, mul_left_comm c]

theorem sumE {I : Type} (s : Finset I) (F : I → Hist X → ℝ) :
    M.E n (fun h => ∑ i ∈ s, F i h) = ∑ i ∈ s, M.E n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [constE]
  | @insert a s ha ih => simp only [sum_insert ha, addE, ih]

variable (T : Rule X) (i : ℕ) (b : Test X)

/-- b selects prehistories at the onset. Before then track only survival.
After then freeze the square root likelihood at the first stop. -/
def root : Hist X → ℝ
  | [] => if i = 0 ∧ b [] = false then 0 else 1
  | x :: h =>
    if h.length < i then
      if T.live (x :: h) ∧ (h.length + 1 = i → b (x :: h)) then 1 else 0
    else if T.live h then root h * M.r x else root h

def mass (h : Hist X) := M.root T i b h ^ 2
def pending (h : Hist X) := if T.live h then M.mass T i b h else 0
def info (h : Hist X) := M.mass T i b h * log (M.mass T i b h)
def surv := M.E i (fun h => if T.live h ∧ b h then 1 else 0)
def delay (N : ℕ) := ∑ t ∈ range N, if i ≤ t then M.E t (M.pending T i b) else 0

theorem root_nonneg (h : Hist X) : 0 ≤ M.root T i b h := by
  induction h with
  | nil => simp only [root]; split <;> norm_num
  | cons x h ih =>
    rw [root]
    split
    · split <;> norm_num
    · split
      · exact mul_nonneg ih (M.hr x).le
      · exact ih

theorem root_before (h : Hist X) (ht : h.length ≤ i) :
    M.root T i b h = if T.live h ∧ (h.length = i → b h) then 1 else 0 := by
  cases h with
  | nil => cases e : b [] <;> simp [root, T.init, e, eq_comm]
  | cons x h => rw [root, ite_eq_left (show h.length < i from ht)]; rfl

theorem step_mass (h : Hist X) (hi : i ≤ h.length) :
    M.step (M.mass T i b) h = M.mass T i b h := by
  cases e : T.live h
  · simp [step, mass, root, not_lt.mpr hi, e, ← sum_mul, M.unitP]
  · simp only [step, mass, root, ite_eq_right (not_lt.mpr hi), e, ite_true, mul_pow]
    conv_rhs => rw [← one_mul (M.root T i b h ^ 2), ← M.unitQ, sum_mul]
    exact sum_congr rfl fun x _ => by ring

theorem step_info (h : Hist X) (hi : i ≤ h.length) :
    M.step (M.info T i b) h =
      M.info T i b h + M.drift * M.pending T i b h := by
  cases e : T.live h
  · simp [step, info, pending, mass, root, not_lt.mpr hi, e, ← sum_mul, M.unitP]
  · by_cases hz : M.root T i b h = 0
    · simp [step, info, pending, mass, root, not_lt.mpr hi, e, hz]
    simp only [step, info, pending, mass, root, ite_eq_right (not_lt.mpr hi), e, ite_true, mul_pow]
    conv_rhs => lhs; rw [← one_mul (M.root T i b h ^ 2 * _), ← M.unitQ]
    rw [drift, sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [log_mul (pow_ne_zero _ hz) (pow_ne_zero _ (M.hr x).ne')]
    ring

theorem stopped_wald (N : ℕ) (ht : i ≤ N) :
    M.E N (M.mass T i b) = M.surv T i b ∧
    M.E N (M.info T i b) = M.drift * M.delay T i b N := by
  induction N, ht using Nat.le_induction with
  | base =>
    constructor
    · apply M.eqOn
      intro h hh
      simp [mass, M.root_before T i b h hh.le, hh, apply_ite (fun x : ℝ => x ^ 2)]
    · have z : M.delay T i b i = 0 :=
        sum_eq_zero fun t ht => ite_eq_right (not_le.mpr (mem_range.mp ht))
      rw [z, mul_zero, ← M.constE i 0]
      apply M.eqOn
      intro h hh
      simp only [info, mass, M.root_before T i b h hh.le]
      split <;> simp
  | succ n hn ih =>
    constructor
    · rw [E, ← ih.1]
      exact M.eqOn fun h hh => M.step_mass T i b h (hh.symm ▸ hn)
    · rw [E, delay, sum_range_succ, ite_eq_left hn, mul_add, ← delay, ← ih.2, ← mulE, ← addE]
      exact M.eqOn fun h hh => M.step_info T i b h (hh.symm ▸ hn)

/-- One nonrenewable probability cap on all null first stops. -/
def Level (a : ℝ) := ∀ n, 1 - a ≤ M.surv T n allHist
def Pollak (H : ℕ) (d : ℝ) :=
  ∀ i < H, ∀ N, M.delay T i allHist N ≤ d * M.surv T i allHist
def Lorden (H : ℕ) (d : ℝ) :=
  ∀ i < H, ∀ b N, M.delay T i b N ≤ d * M.surv T i b

theorem pollak_of_lorden {H : ℕ} {d : ℝ} (h : M.Lorden T H d) : M.Pollak T H d :=
  fun j hj => h j hj allHist

theorem surv_bounds : 0 ≤ M.surv T i b ∧ M.surv T i b ≤ 1 := by
  constructor
  · rw [← M.constE i 0]
    apply M.mono
    intro h _
    split <;> norm_num
  · rw [← M.constE i 1]
    apply M.mono
    intro h _
    split <;> norm_num

theorem surv_zero : M.surv T 0 allHist = 1 := by simp [surv, E, T.init, allHist]

theorem pending_decreases {t : ℕ} (hi : i ≤ t) :
    M.E (t+1) (M.pending T i b) ≤ M.E t (M.pending T i b) := by
  rw [E]
  apply M.mono
  intro h hh
  cases e : T.live h with
  | false =>
    have dead (x : X) : T.live (x :: h) = false :=
      Bool.eq_false_iff.mpr fun v => by have := T.past x h v; simp [e] at this
    simp [step, pending, dead, e]
  | true =>
    rw [pending, ite_eq_left e, ← M.step_mass T i b h (hh.symm ▸ hi)]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (M.hp x)
    rw [pending]
    split
    · exact le_rfl
    · exact sq_nonneg _

theorem censor_tail (N : ℕ) (hi : i ≤ N) :
    ((N:ℝ) - i) * M.E N (M.pending T i b) ≤ M.delay T i b N := by
  induction N, hi using Nat.le_induction with
  | base =>
    have z : M.delay T i b i = 0 :=
      sum_eq_zero fun t ht => ite_eq_right (not_le.mpr (mem_range.mp ht))
    simp [z]
  | succ n hn ih =>
    have e := mul_le_mul_of_nonneg_left (M.pending_decreases T i b hn)
      (sub_nonneg.mpr (Nat.cast_le.mpr hn : (i:ℝ) ≤ n))
    rw [delay, sum_range_succ, ite_eq_left hn, ← delay, Nat.cast_succ]
    linarith [M.pending_decreases T i b hn]

def overlap (j : ℕ) (h : Hist X) := M.root T i allHist h * M.root T j allHist h

theorem step_overlap (j : ℕ) (h : Hist X) (hj : j ≤ h.length) (hi : i ≤ j) :
    M.step (M.overlap T i j) h = M.overlap T i j h := by
  have ei := not_lt.mpr (hi.trans hj)
  have ej := not_lt.mpr hj
  cases e : T.live h
  · simp [step, overlap, root, ei, ej, e, ← sum_mul, M.unitP]
  · simp only [step, overlap, root, ite_eq_right ei, ite_eq_right ej, e, ite_true]
    conv_rhs => rw [← one_mul (_ * _), ← M.unitQ, sum_mul]
    exact sum_congr rfl fun _ _ => by ring

theorem overlap_decay (j : ℕ) (h : Hist X) (hi : i ≤ h.length) (hj : h.length < j) :
    M.step (M.overlap T i j) h ≤ M.rho * M.overlap T i j h := by
  rw [step, rho, sum_mul]
  apply sum_le_sum
  intro x _
  simp only [overlap, M.root_before T j allHist h hj.le,
    M.root_before T j allHist (x :: h) hj, allHist, implies_true, and_true]
  rw [root, ite_eq_right (not_lt.mpr hi)]
  cases e : T.live (x :: h)
  · simp only [Bool.false_eq_true, ite_false, mul_zero]
    have := M.root_nonneg T i allHist h
    have := M.hp x
    have := M.hr x
    split <;> positivity
  · simp [T.past x h e]
    exact le_of_eq (by ring)

/-- The common continuation after the later start costs exactly one.
The interval between starts contracts by the single-letter affinity. -/
theorem hellinger_pair (j N : ℕ) (hi : i ≤ j) (hj : j ≤ N) :
    M.E N (M.overlap T i j) ≤ M.rho ^ (j-i) := by
  induction N, hj using Nat.le_induction with
  | succ n hn ih =>
    rw [E]
    exact le_trans (M.mono (g := M.overlap T i j) fun h hh =>
      (M.step_overlap T i j h (hh.symm ▸ hn) hi).le) ih
  | base =>
    suffices mid : ∀ t, i ≤ t → t ≤ j → M.E t (M.overlap T i j) ≤ M.rho ^ (t-i) from
      mid j hi le_rfl
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      rw [Nat.sub_self, pow_zero, ← M.constE i 1]
      apply M.mono
      intro h hh
      rw [overlap, M.root_before T i allHist h hh.le, M.root_before T j allHist h (hh.le.trans hi)]
      split <;> split <;> norm_num
    | succ t ht ih =>
      intro hj
      rw [Nat.succ_sub ht, pow_succ', E]
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih (by omega)) M.rho_nonneg)
      rw [← mulE]
      exact M.mono fun h hh => M.overlap_decay T i j h (by omega) (by omega)

theorem overlap_sum (H N : ℕ) (hn : H ≤ N) (hr : M.rho < 1) :
    (∑ i ∈ range H, ∑ j ∈ range H, M.E N (M.overlap T i j)) ≤
    (∑ i ∈ range H, M.surv T i allHist) + 2 * H * (M.rho / (1 - M.rho)) := by
  have cross (k : ℕ) (hk : k ≤ N) :
      ∑ i ∈ range k, M.E N (M.overlap T i k) ≤ M.rho / (1 - M.rho) := by
    apply le_trans (sum_le_sum fun i hi => M.hellinger_pair T i k N (mem_range.mp hi).le hk)
    clear hk
    induction k with
    | zero => simpa using div_nonneg M.rho_nonneg (sub_nonneg.mpr hr.le)
    | succ k ih =>
      rw [sum_range_succ, show k+1-k = 1 by omega, pow_one]
      have s : ∑ i ∈ range k, M.rho ^ (k+1-i) =
          M.rho * ∑ i ∈ range k, M.rho ^ (k-i) := by
        rw [mul_sum]
        exact sum_congr rfl fun i hi => by rw [Nat.succ_sub (mem_range.mp hi).le, pow_succ']
      rw [s]
      apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ih M.rho_nonneg) _)
      have hpos : 0 < 1 - M.rho := sub_pos.mpr hr
      exact le_of_eq (by field_simp; ring)
  induction H with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ N := by omega
    have symm : ∀ j, M.overlap T k j = M.overlap T j k :=
      fun j => funext fun h => mul_comm _ _
    have diag : M.E N (M.overlap T k k) = M.surv T k allHist := by
      rw [show M.overlap T k k = M.mass T k allHist by funext h; simp [overlap, mass, sq]]
      exact (M.stopped_wald T k allHist N hk).1
    have row : ∑ j ∈ range k, M.E N (M.overlap T k j) ≤ M.rho / (1 - M.rho) := by
      exact le_trans (le_of_eq (sum_congr rfl fun j _ => congrArg (M.E N) (symm j))) (cross k hk)
    rw [sum_range_succ]
    simp only [sum_range_succ, sum_add_distrib, diag, Nat.cast_succ]
    linarith [ih hk, cross k hk]

/-! A pointwise dual form of the stopped-law entropy calculation.
Give each start a fraction y/Z of the reference mass. Two log tangents
charge the confusion term to the square of the sum of square roots.
This avoids exchanging limits with unbounded stopped logarithms. -/

theorem entropy_atom {y Z K t : ℝ} (hy : 0 ≤ y) (hz : y ≤ Z) (hk : 0 < K) (ht : 0 < t) :
    (log t + 3 - 2 * log K) * y^2 ≤
      y^2 * log (y^2) + 2 / K * (y * Z) + (t / Z) * y := by
  rcases hy.eq_or_lt with he|hp
  · simp [← he]
  have hZ : 0 < Z := hp.trans_le hz
  have a := Real.log_le_sub_one_of_pos (show 0 < t / Z^2 by positivity)
  have b' := Real.log_le_sub_one_of_pos (show 0 < Z / (K*y) by positivity)
  rw [log_div ht.ne' (by positivity), log_pow] at a
  rw [log_div hZ.ne' (by positivity), log_mul hk.ne' hp.ne'] at b'
  rw [log_pow]
  have u := mul_le_mul_of_nonneg_left (show log t + 3 - 2 * log K ≤
      (2:ℕ) * log y + 2 * (Z / (K*y)) + t / Z^2 by linarith) (sq_nonneg y)
  rw [mul_comm _ (y^2)]
  apply u.trans
  have w : y^2 * (2 * (Z / (K*y))) = 2 / K * (y*Z) := by field_simp
  have v : y^2 * (t/Z^2) ≤ t/Z*y := by
    field_simp
    exact hz
  linarith

theorem entropy_sum {H : ℕ} (y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j) {K t : ℝ}
    (hk : 0 < K) (ht : 0 < t) :
    (log t + 3 - 2 * log K) * (∑ j ∈ range H, y j ^ 2) ≤
    (∑ j ∈ range H, y j ^ 2 * log (y j ^ 2)) +
    2 / K * (∑ j ∈ range H, ∑ k ∈ range H, y j * y k) + t := by
  let Z := ∑ j ∈ range H, y j
  have h := sum_le_sum (s := range H) fun j hj =>
    entropy_atom (hy j) (show y j ≤ Z from single_le_sum (fun j _ => hy j) hj) hk ht
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  have hZ : t / Z * Z ≤ t := by
    by_cases e : Z = 0
    · simpa [e] using ht.le
    · exact le_of_eq (div_mul_cancel₀ t e)
  simp only [← mul_sum]
  exact h.trans (by unfold Z at *; gcongr)

def S (H : ℕ) := ∑ j ∈ range H, M.surv T j allHist

def openMass (H N : ℕ) := ∑ j ∈ range H, M.E N (M.pending T j allHist)

/-- Finite-censor inequality. u is a small reference mass on unfinished histories. -/
theorem stopped_entropy {H N : ℕ} (hn : H ≤ N) {K t u : ℝ}
    (hk : 0 < K) (ht : 0 < t) (hu : 0 < u) :
    (log t + 3 - 2 * log K) * M.S T H ≤
    (∑ j ∈ range H, M.drift * M.delay T j allHist N) +
    2 / K * (∑ j ∈ range H, ∑ k ∈ range H, M.E N (M.overlap T j k)) +
    (log t - log u) * M.openMass T H N + (t + (u - t) * M.surv T N allHist) := by
  have point (h : Hist X) :
      (log t + 3 - 2 * log K) * (∑ j ∈ range H, M.mass T j allHist h) ≤
      (∑ j ∈ range H, M.info T j allHist h) +
      2 / K * (∑ j ∈ range H, ∑ k ∈ range H, M.overlap T j k h) +
      (log t - log u) * (∑ j ∈ range H, M.pending T j allHist h) +
      (t + (u - t) * (if T.live h ∧ allHist h then 1 else 0)) := by
    cases e : T.live h
    · simpa [pending, e, mass, info, overlap] using
        entropy_sum (H := H) (fun j => M.root T j allHist h)
          (fun j => M.root_nonneg T j allHist h) hk ht
    · have a := entropy_sum (H := H) (fun j => M.root T j allHist h)
          (fun j => M.root_nonneg T j allHist h) hk hu
      simp only [pending, e, allHist, and_self, ite_true, mul_one, mass, info, overlap] at *
      linarith
  have r := M.mono (n := N) (fun h _ => point h)
  simp only [M.addE, M.mulE, M.constE] at r
  have ms := M.sumE N (range H) (fun j => M.mass T j allHist)
  have is' := M.sumE N (range H) (fun j => M.info T j allHist)
  have ps := M.sumE N (range H) (fun j => M.pending T j allHist)
  have os := M.sumE N (range H) (fun j h => ∑ k ∈ range H, M.overlap T j k h)
  rw [ms, is', ps, os] at r
  have mw : (∑ j ∈ range H, M.E N (M.mass T j allHist)) = M.S T H :=
    sum_congr rfl fun j hj => (M.stopped_wald T j allHist N ((mem_range.mp hj).le.trans hn)).1
  have iw : (∑ j ∈ range H, M.E N (M.info T j allHist)) =
      ∑ j ∈ range H, M.drift * M.delay T j allHist N :=
    sum_congr rfl fun j hj => (M.stopped_wald T j allHist N ((mem_range.mp hj).le.trans hn)).2
  rw [mw, iw] at r
  simp_rw [M.sumE N (range H) (M.overlap T _)] at r
  exact r

theorem tail_total {H m : ℕ} {d : ℝ} (cap : M.Pollak T H d) :
    (m:ℝ) * M.openMass T H (H+m) ≤ d * M.S T H := by
  unfold openMass S
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro j hj
  have le := mem_range.mp hj
  have hp : 0 ≤ M.E (H+m) (M.pending T j allHist) := by
    rw [← M.constE (H+m) 0]
    apply M.mono
    intro h _
    rw [pending]
    split
    · exact sq_nonneg _
    · exact le_rfl
  have eq : (m:ℝ) ≤ ((H+m:ℕ):ℝ) - j := by
    rw [Nat.cast_add]
    linarith [(Nat.cast_le.mpr le.le : (j:ℝ) ≤ H)]
  exact (mul_le_mul_of_nonneg_right eq hp).trans
    ((M.censor_tail T j allHist (H+m) (by omega)).trans (cap j le _))

/-- Remove censoring without assuming a common finite bound on stop times. -/
theorem entropy_floor {H : ℕ} {a d K t : ℝ} (level : M.Level T a) (cap : M.Pollak T H d)
    (hD : 0 < M.drift) (hs : 0 < M.S T H)
    (hk : 0 < K) (ht : 0 < t) (spend : t * a ≤ M.S T H)
    (conf : ∀ N, H ≤ N →
      (∑ i ∈ range H, ∑ j ∈ range H, M.E N (M.overlap T i j)) ≤ K * M.S T H) :
    log t - 2 * log K ≤ M.drift * d := by
  by_contra! bad
  let gap := (log t - 2 * log K - M.drift * d) * M.S T H
  have hgap : 0 < gap := mul_pos (sub_pos.mpr bad) hs
  let u := min t (gap / 3)
  have hu : 0 < u := lt_min ht (by positivity)
  have ut : u ≤ t := min_le_left _ _
  have ug : u ≤ gap / 3 := min_le_right _ _
  let L := log t - log u
  have hl : 0 ≤ L := sub_nonneg.mpr (Real.log_le_log hu ut)
  obtain ⟨m, hm⟩ := exists_nat_gt (L * (d * M.S T H) / (gap / 3))
  have hm' := (div_lt_iff₀ (show 0 < gap / 3 by positivity)).mp hm
  have tail := mul_le_mul_of_nonneg_left (M.tail_total (m := m) T cap) hl
  have small : L * M.openMass T H (H+m) < gap / 3 := by
    by_contra! big
    have w := mul_le_mul_of_nonneg_left big (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    linarith only [w, hm', tail]
  have hn : H ≤ H + m := Nat.le_add_right _ _
  have charge := conf (H+m) hn
  have bound := mul_le_mul_of_nonneg_left charge (show 0 ≤ 2/K by positivity)
  rw [show 2 / K * (K * M.S T H) = 2 * M.S T H by field_simp] at bound
  have delayCap : (∑ j ∈ range H, M.drift * M.delay T j allHist (H+m)) ≤
      M.drift * d * M.S T H := by
    unfold S
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (cap j (mem_range.mp hj) _) hD.le
  have fee : t + (u-t) * M.surv T (H+m) allHist ≤ M.S T H + u := by
    linarith only [spend, mul_le_mul_of_nonneg_left (level (H+m)) ht.le,
      mul_le_mul_of_nonneg_left (M.surv_bounds T (H+m) allHist).2 hu.le]
  have e := M.stopped_entropy T hn hk ht hu
  unfold L at small
  unfold gap at small hgap ug
  linarith only [e, fee, delayCap, bound, small, hgap, ug]

def penalty (a r : ℝ) := 1 + 2 * r / ((1-a) * (1-r))
def lower (H : ℕ) (a r : ℝ) :=
  max (log (1/a)) (log (H * (1-a) / a) - 2 * log (penalty a r))

theorem hellinger_lower {H : ℕ} {a d : ℝ} (hp : 0 < H) (ha : 0 < a) (ha' : a < 1)
    (hD : 0 < M.drift) (hr : M.rho < 1) (level : M.Level T a) (cap : M.Pollak T H d) :
    lower H a M.rho ≤ M.drift * d := by
  have hs : (H:ℝ) * (1-a) ≤ M.S T H := by
    simpa only [S, sum_const, card_range, nsmul_eq_mul] using sum_le_sum (s := range H) (fun i _ => level i)
  have h1 := sub_pos.mpr ha'
  have h2 := sub_pos.mpr hr
  have h3 := M.rho_nonneg
  have hp' : 0 < (H:ℝ) := by positivity
  have K := show 0 < penalty a M.rho by unfold penalty; positivity
  have hh := (mul_pos hp' h1).trans_le hs
  apply max_le
  · have base : M.Pollak T 1 d := fun j hj => cap j (hj.trans_le hp)
    -- Onset zero has exactly unit mass and no off-diagonal term.
    have z : M.S T 1 = 1 := by simp [S, M.surv_zero T]
    have first := M.entropy_floor T level base hD (by rw [z]; norm_num)
      (K := 1) (t := 1/a) (by norm_num) (by positivity) (by rw [z, div_mul_cancel₀ _ ha.ne'])
    have diag : M.overlap T 0 0 = M.mass T 0 allHist := by funext h; simp [overlap, mass, sq]
    have single := first (fun N _ => by
      simp [diag, (M.stopped_wald T 0 allHist N (Nat.zero_le _)).1, z, M.surv_zero T])
    simpa using single
  · refine M.entropy_floor T level cap hD hh K (t := H * (1-a) / a) (by positivity) ?_ ?_
    · rwa [div_mul_cancel₀ _ ha.ne']
    · intro N hn
      apply (M.overlap_sum T H N hn hr).trans
      change M.S T H + _ ≤ _
      unfold penalty
      rw [add_mul, one_mul]
      apply add_le_add le_rfl
      calc
        _ = 2 * M.rho / ((1-a)*(1-M.rho)) * (H * (1-a)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-! Independent late-block proof. It needs no positive information rate. -/

def flag (h : Hist X) : ℝ := if T.live h ∧ allHist h then 1 else 0
def anchor (h : Hist X) := flag T (h.drop (h.length - i))

omit [Fintype X] in
theorem anchor_step (x : X) (h : Hist X) (hi : i ≤ h.length) :
    anchor T i (x :: h) = anchor T i h := by
  simp [anchor, Nat.succ_sub hi]

theorem anchor_mean (N : ℕ) (hi : i ≤ N) :
    M.E N (anchor T i) = M.surv T i allHist := by
  induction N, hi using Nat.le_induction with
  | base =>
    exact M.eqOn fun h hh => by simp [anchor, flag, hh]
  | succ t ht ih =>
    rw [E, ← ih]
    apply M.eqOn
    intro h hh
    simp only [step, anchor_step T i _ h (hh.symm ▸ ht), ← sum_mul, M.unitP, one_mul]

def peak := 1 + ∑ x, M.r x ^ 2

theorem peak_one : 1 ≤ M.peak :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem block_density (h : Hist X) (hi : i ≤ h.length) :
    M.mass T i allHist h ≤ M.peak ^ (h.length-i) * anchor T i h ∧
    flag T h ≤ anchor T i h := by
  induction h with
  | nil =>
    simp [mass, M.root_before T i allHist [] (Nat.zero_le _), anchor, flag, allHist, T.init]
  | cons x h ih =>
    by_cases ht : h.length < i
    · have he : (x :: h).length = i := by simp at hi ⊢; omega
      simp [mass, M.root_before T i allHist _ he.le, anchor, flag, he, allHist,
        apply_ite (fun x : ℝ => x ^ 2)]
    have hn := le_of_not_gt ht
    obtain ⟨u,v⟩ := ih hn
    rw [anchor_step T i x h hn]
    constructor
    · rw [List.length_cons, Nat.succ_sub hn, pow_succ', mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left u (zero_le_one.trans M.peak_one))
      unfold mass
      rw [root, ite_eq_right ht]
      split
      · rw [mul_pow, mul_comm]
        have z : M.r x ^ 2 ≤ ∑ j, M.r j ^ 2 :=
          single_le_sum (f := fun j => M.r j ^ 2) (fun j _ => sq_nonneg _) (mem_univ x)
        exact mul_le_mul_of_nonneg_right (z.trans (le_add_of_nonneg_left zero_le_one)) (sq_nonneg _)
      · exact le_mul_of_one_le_left (sq_nonneg _) M.peak_one
    · apply le_trans _ v
      cases e : T.live (x::h)
      · simp [flag, e, allHist]
        split <;> norm_num
      · simp [flag, e, T.past x h e, allHist]

/-- A changed block's first-hit mass is dominated by the null survival drop. -/
theorem block_transfer (m : ℕ) :
    M.surv T i allHist ≤ M.E (i+m) (M.pending T i allHist) +
      M.peak ^ m * (M.surv T i allHist - M.surv T (i+m) allHist) := by
  have hi := Nat.le_add_right i m
  have ineq : M.E (i+m) (M.mass T i allHist) + M.peak ^ m * M.E (i+m) (flag T) ≤
      M.E (i+m) (M.pending T i allHist) + M.peak ^ m * M.E (i+m) (anchor T i) := by
    rw [← mulE, ← mulE, ← addE, ← addE]
    apply M.mono
    intro h hh
    obtain ⟨u,v⟩ := M.block_density T i h (by omega)
    rw [show h.length - i = m by omega] at u
    cases e : T.live h
    · simpa [pending, flag, e] using u
    · rw [pending, ite_eq_left e]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left v
        (pow_nonneg (zero_le_one.trans M.peak_one) _))
  rw [(M.stopped_wald T i allHist _ hi).1, M.anchor_mean T i _ hi] at ineq
  change M.surv T i allHist + M.peak ^ m * M.surv T (i+m) allHist ≤ _ at ineq
  linarith

/-- If every such block had bounded conditional delay, disjoint first stops
would consume a fixed amount per block. -/
theorem disjoint_packing (a d : ℝ) (level : M.Level T a) (m J : ℕ)
    (hd : d ≤ (m:ℝ))
    (cap : ∀ j < J, let k := i + j*m
                    M.delay T k allHist (k+m) ≤ d * M.surv T k allHist) :
    J * (((m:ℝ)-d)*(1-a)) ≤ (m:ℝ) * M.peak ^ m *
      (M.surv T i allHist - M.surv T (i+J*m) allHist) := by
  induction J with
  | zero => simp
  | succ j ih =>
    let k := i + j*m
    have prev := ih fun l hl => cap l (by omega)
    have upper : M.delay T k allHist (k+m) ≤ d * M.surv T k allHist :=
      cap j (by omega)
    have cost := M.censor_tail T k allHist (k+m) (Nat.le_add_right _ _)
    rw [Nat.cast_add, add_sub_cancel_left] at cost
    have step' := mul_le_mul_of_nonneg_left (M.block_transfer T k m)
      (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    have bot := mul_le_mul_of_nonneg_left (level k) (sub_nonneg.mpr hd)
    rw [Nat.cast_succ, Nat.succ_mul, ← Nat.add_assoc]
    change (↑j + 1) * _ ≤ _ * (M.surv T i allHist - M.surv T (k+m) allHist)
    unfold k at *
    linarith only [prev, upper, cost, step', bot]

/-- For every real delay cap and every cutoff there is a later onset and
a finite censoring depth already violating BOTH conditional mean caps. -/
theorem late_change_unbounded_delay_obstruction {a : ℝ} (ha : a < 1)
    (level : M.Level T a) (cut : ℕ) (d : ℝ) :
    ∃ k ≥ cut, ∃ N, d * M.surv T k allHist < M.delay T k allHist N ∧
      ¬ M.Pollak T (k+1) d ∧ ¬ M.Lorden T (k+1) d := by
  obtain ⟨m,hm⟩ := exists_nat_gt d
  have g := mul_pos (sub_pos.mpr hm) (sub_pos.mpr ha)
  obtain ⟨J,hJ⟩ := exists_nat_gt ((m:ℝ)*M.peak^m / (((m:ℝ)-d)*(1-a)))
  have bad := (div_lt_iff₀ g).mp hJ
  by_cases fast : ∀ j < J, let k := cut + j*m
                           M.delay T k allHist (k+m) ≤ d * M.surv T k allHist
  · have spent := M.disjoint_packing T cut a d level m J hm.le fast
    have r := sub_le_self (M.surv T cut allHist) (M.surv_bounds T (cut+J*m) allHist).1
    have h := mul_le_mul_of_nonneg_left (r.trans (M.surv_bounds T cut allHist).2)
      (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (zero_le_one.trans M.peak_one) m))
    exact False.elim (bad.not_ge (spent.trans (by simpa using h)))
  · push Not at fast
    obtain ⟨j, _, slow⟩ := fast
    let k := cut + j*m
    have slow := lt_of_not_ge slow
    have fail : ¬ M.Pollak T (k+1) d := fun hp => slow.not_ge (hp k (by omega) (k+m))
    exact ⟨k, Nat.le_add_right _ _, k+m, slow, fail, fun h => fail (M.pollak_of_lorden T h)⟩

/-! A finite-start CUSUM bank. Only the H funded restarts are allowed.
All already opened likelihoods continue past the final possible onset. -/

def wealth (i : ℕ) : Hist X → ℝ
  | [] => 1
  | x :: h => if h.length < i then 1 else wealth i h * M.r x ^ 2

theorem wealth_early (h : Hist X) (hi : h.length ≤ i) : M.wealth i h = 1 := by
  cases h with
  | nil => rfl
  | cons x h => rw [wealth, ite_eq_left (show h.length < i from hi)]

open scoped Classical in
def running (H : ℕ) (t : ℝ) : Test X
  | [] => true
  | x :: h => running H t h && decide (∀ j < H, M.wealth j (x :: h) < t)

def bank (H : ℕ) (t : ℝ) : Rule X where
  live := M.running H t
  init := rfl
  past x h e := by rw [running, Bool.and_eq_true] at e; exact e.1

variable {H : ℕ} {t : ℝ}

theorem bank_step (H : ℕ) (t : ℝ) (x : X) (h : Hist X) :
    (M.bank H t).live (x::h) = true ↔
    (M.bank H t).live h = true ∧ ∀ j < H, M.wealth j (x::h) < t := by
  simp [bank, running]

theorem bank_below (ht : 1 < t) (hi : i < H) (h : Hist X)
    (live : (M.bank H t).live h) : M.wealth i h < t := by
  cases h with
  | nil => exact ht
  | cons x h => exact ((M.bank_step H t x h).mp live).2 i hi

theorem live_mass (H : ℕ) (t : ℝ) (h : Hist X) (live : (M.bank H t).live h) :
    M.mass (M.bank H t) i allHist h = M.wealth i h := by
  induction h with
  | nil => simp [mass, root, allHist, wealth]
  | cons x h ih =>
    have prev := (M.bank H t).past x h live
    by_cases e : h.length < i
    · simp [mass, root, live, e, allHist, wealth]
    · rw [wealth, ite_eq_right e, ← ih prev]
      simp [mass, root, e, prev, mul_pow]

theorem selected_le (H : ℕ) (t : ℝ) (h : Hist X) (live : (M.bank H t).live h) :
    M.mass (M.bank H t) i b h ≤ M.wealth i h := by
  induction h with
  | nil => simp only [mass, root, wealth]; split <;> norm_num
  | cons x h ih =>
    have prev := (M.bank H t).past x h live
    by_cases e : h.length < i
    · simp only [mass, root, ite_eq_left e, wealth]
      split <;> norm_num
    · rw [wealth, ite_eq_right e]
      apply le_trans _ (mul_le_mul_of_nonneg_right (ih prev) (sq_nonneg _))
      simp [mass, root, e, prev, mul_pow]

theorem frozen_cover (ht : 1 < t) (h : Hist X) (dead : (M.bank H t).live h = false) :
    ∃ j < H, t ≤ M.mass (M.bank H t) j allHist h := by
  induction h with
  | nil => simp [bank, running] at dead
  | cons x h ih =>
    cases e : (M.bank H t).live h with
    | true =>
      have no : ¬ ∀ j < H, M.wealth j (x::h) < t := fun yes =>
        Bool.eq_false_iff.mp dead ((M.bank_step H t x h).mpr ⟨e,yes⟩)
      push Not at no
      obtain ⟨j,hj,high⟩ := no
      have g : ¬ h.length < j := fun q => by rw [wealth, ite_eq_left q] at high; exact ht.not_ge high
      refine ⟨j,hj,high.trans ?_⟩
      rw [wealth, ite_eq_right g, ← M.live_mass j H t h e]
      simp [mass, root, g, e, mul_pow]
    | false =>
      obtain ⟨j,hj,high⟩ := ih e
      have p : j < h.length := by
        by_contra! g
        simp [mass, M.root_before (M.bank H t) j allHist h g, e] at high
        linarith
      exact ⟨j, hj, by simpa [mass, root, not_lt.mpr p.le, e] using high⟩

theorem bank_level {a : ℝ} (ht : 1 < t) (fee : (H:ℝ) ≤ t * a) :
    M.Level (M.bank H t) a := by
  let R := M.bank H t
  intro N
  have cover (h : Hist X) :
      t ≤ t * (if R.live h ∧ allHist h then 1 else 0) +
        ∑ j ∈ range H, M.mass R j allHist h := by
    have pos (j : ℕ) (_ : j ∈ range H) : 0 ≤ M.mass R j allHist h := sq_nonneg _
    cases e : R.live h
    · obtain ⟨j,hj,hc⟩ := M.frozen_cover ht h e
      simpa using hc.trans (single_le_sum pos (mem_range.mpr hj))
    · simpa [allHist] using sum_nonneg pos
  have sub (j : ℕ) : M.E N (M.mass R j allHist) ≤ 1 := by
    rcases le_total j N with g|g
    · rw [(M.stopped_wald R j allHist N g).1]
      exact (M.surv_bounds R j allHist).2
    · rw [← M.constE N 1]
      apply M.mono
      intro h hh
      simp only [mass, M.root_before R j allHist h (hh.le.trans g)]
      split <;> norm_num
  have total : (∑ j ∈ range H, M.E N (M.mass R j allHist)) ≤ H := by
    simpa using sum_le_sum (s := range H) fun j _ => sub j
  have e := M.mono (n := N) (fun h _ => cover h)
  rw [M.constE, M.addE, M.mulE, M.sumE N (range H) (fun j => M.mass R j allHist)] at e
  change t ≤ t * M.surv R N allHist + _ at e
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans ht)
  change t * (1-a) ≤ t * M.surv R N allHist
  linarith

/-- A sharper overshoot certificate can be supplied on a log lattice. -/
def Ceiling (H : ℕ) (t U : ℝ) :=
  ∀ j < H, ∀ (h : Hist X) (x : X), M.wealth j h < t → M.wealth j (x::h) ≤ U

theorem bounded_jump {B : ℝ} (ht : 1 < t) (hB : 0 ≤ B)
    (jump : ∀ x, M.r x ^ 2 ≤ exp B) :
    M.Ceiling H t (t * exp B) := by
  intro j _ h x low
  rw [wealth]
  split
  · exact one_le_mul_of_one_le_of_one_le ht.le (Real.one_le_exp hB)
  · exact (mul_le_mul_of_nonneg_right low.le (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (jump x) (zero_le_one.trans ht.le))

theorem stopped_ceiling {U : ℝ} (hu : 1 ≤ U) (cert : M.Ceiling H t U) (hi : i < H)
    (ht : 1 < t) (h : Hist X) : M.mass (M.bank H t) i b h ≤ U := by
  induction h with
  | nil =>
    apply le_trans _ hu
    simp only [mass, root]
    split <;> norm_num
  | cons x h ih =>
    by_cases early : h.length < i
    · apply le_trans _ hu
      simp only [mass, root, ite_eq_left early]
      split <;> norm_num
    cases e : (M.bank H t).live h
    · simpa [mass, root, early, e] using ih
    · apply le_trans _ (cert i hi h x (M.bank_below i ht hi h e))
      rw [wealth, ite_eq_right early]
      apply le_trans _ (mul_le_mul_of_nonneg_right (M.selected_le i b H t h e) (sq_nonneg _))
      simp [mass, root, early, e, mul_pow]

theorem bank_lorden {U : ℝ} (hu : 1 ≤ U) (cert : M.Ceiling H t U) (ht : 1 < t)
    (hD : 0 < M.drift) : M.Lorden (M.bank H t) H (log U / M.drift) := by
  let R := M.bank H t
  intro j hj b N
  rcases le_total j N with g|g
  · have point (h : Hist X) : M.info R j b h ≤ log U * M.mass R j b h := by
      rw [info, mul_comm]
      by_cases z : M.mass R j b h = 0
      · simp [z]
      have pos : 0 < M.mass R j b h := lt_of_le_of_ne (sq_nonneg _) (Ne.symm z)
      exact mul_le_mul_of_nonneg_right
        (Real.log_le_log pos (M.stopped_ceiling j b hu cert hj ht h)) pos.le
    have h := M.mono (n := N) fun h _ => point h
    rw [M.mulE, (M.stopped_wald R j b N g).1, (M.stopped_wald R j b N g).2] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hD, mul_comm]
    exact h
  · have z : M.delay R j b N = 0 :=
      sum_eq_zero fun l hl => ite_eq_right (not_le.mpr ((mem_range.mp hl).trans_le g))
    change M.delay R j b N ≤ _
    rw [z]
    exact mul_nonneg (div_nonneg (Real.log_nonneg hu) hD.le) (M.surv_bounds R j b).1

/-- Real caps on all truncated means. The set is inhabited below for finite H. -/
def PCaps (H : ℕ) (a : ℝ) : Set ℝ := {d | ∃ R, M.Level R a ∧ M.Pollak R H d}
def LCaps (H : ℕ) (a : ℝ) : Set ℝ := {d | ∃ R, M.Level R a ∧ M.Lorden R H d}

theorem minimax_from_bank {a U : ℝ} (hp : 0 < H) (ha : 0 < a) (ha' : a < 1)
    (hD : 0 < M.drift) (hr : M.rho < 1) (funded : U ∈ M.LCaps H a) :
    lower H a M.rho / M.drift ≤ sInf (M.PCaps H a) ∧
    sInf (M.PCaps H a) ≤ sInf (M.LCaps H a) ∧ sInf (M.LCaps H a) ≤ U := by
  have subset : M.LCaps H a ⊆ M.PCaps H a := by
    rintro d ⟨R,l,r⟩
    exact ⟨R, l, M.pollak_of_lorden R r⟩
  have low : lower H a M.rho / M.drift ∈ lowerBounds (M.PCaps H a) := by
    rintro d ⟨R,l,r⟩
    rw [div_le_iff₀ hD, mul_comm]
    exact M.hellinger_lower R hp ha ha' hD hr l r
  exact ⟨le_csInf ⟨U,subset funded⟩ low, le_csInf ⟨U,funded⟩ fun _ h =>
    csInf_le ⟨_,low⟩ (subset h), csInf_le ⟨_,fun _ h => low (subset h)⟩ funded⟩

/-- Exact finite-start sandwich with the explicit two-sided geometric penalty.
B bounds a positive log increment. There is no restriction on stopping depth. -/
theorem pollak_hellinger_finite_horizon_sandwich {a B : ℝ}
    (hp : 0 < H) (ha : 0 < a) (ha' : a < 1)
    (hD : 0 < M.drift) (hr : M.rho < 1) (hB : 0 ≤ B)
    (jump : ∀ x, M.r x ^ 2 ≤ exp B) :
    lower H a M.rho / M.drift ≤ sInf (M.PCaps H a) ∧
    sInf (M.PCaps H a) ≤ sInf (M.LCaps H a) ∧
    sInf (M.LCaps H a) ≤ (log (H/a) + B) / M.drift := by
  have ge : (1:ℝ) ≤ H := by exact_mod_cast hp
  have ht : 1 < H / a := (one_lt_div ha).mpr (ha'.trans_le ge)
  have hu := one_le_mul_of_one_le_of_one_le ht.le (Real.one_le_exp hB)
  have bound := M.bank_lorden hu (M.bounded_jump (H := H) ht hB jump) ht hD
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at bound
  exact M.minimax_from_bank hp ha ha' hD hr
    ⟨M.bank H (H/a), M.bank_level ht (by rw [div_mul_cancel₀ _ ha.ne']), bound⟩

end Model
open Model

/-! Concrete matched law. One letter is worth one signed base-four unit. -/

def coin : Model Bool where
  p x := if x then 1/5 else 4/5
  r x := if x then 2 else 1/2
  hp x := by cases x <;> norm_num
  hr x := by cases x <;> norm_num
  unitP := by norm_num [Fintype.sum_bool]
  unitQ := by norm_num [Fintype.sum_bool]

theorem coin_parameters :
    coin.rho = 4/5 ∧ coin.drift = (3/5) * log 4 ∧ 0 < coin.drift := by
  have hd : coin.drift = (3/5)* log 4 := by
    norm_num [drift, coin, Fintype.sum_bool]
    rw [show (1:ℝ) / 4 = 4⁻¹ by norm_num, Real.log_inv]
    ring
  exact ⟨by norm_num [rho, coin, Fintype.sum_bool], hd, hd.symm ▸
    mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩

def unitBit (x : Bool) : ℤ := if x then 1 else -1

def score (i : ℕ) : Hist Bool → ℤ
  | [] => 0
  | x::h => if h.length < i then 0 else score i h + unitBit x

theorem integer_lr (i : ℕ) (h : Hist Bool) :
    coin.wealth i h = (4:ℝ) ^ score i h := by
  induction h with
  | nil => simp [wealth, score]
  | cons x h ih =>
    rw [wealth, score]
    split
    · simp
    · rw [ih, zpow_add₀ (by norm_num : (4:ℝ) ≠ 0)]
      cases x <;> norm_num [coin, unitBit]

theorem integer_bank_step (H : ℕ) (k : ℤ) (x : Bool) (h : Hist Bool) :
    (coin.bank H (4^k)).live (x::h) = true ↔
    (coin.bank H (4^k)).live h = true ∧ ∀ j < H, score j (x::h) < k := by
  simp only [bank_step, integer_lr, zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 4)]

theorem lattice_ceiling (H : ℕ) (k : ℤ) (hk : 0 < k) :
    coin.Ceiling H (4^k) (4^k) := by
  intro j _ h x low
  rw [integer_lr, zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 4)] at low
  rw [integer_lr, zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 4), score]
  split
  · exact hk.le
  · cases x <;> simp [unitBit] <;> omega

theorem lattice_recovery (H : ℕ) (k : ℤ) (hk : 0 < k) (a : ℝ)
    (paid : (H:ℝ) ≤ 4^k * a) :
    coin.Level (coin.bank H (4^k)) a ∧
    coin.Lorden (coin.bank H (4^k)) H (log (4^k) / coin.drift) := by
  have high : 1 < (4:ℝ)^k := by
    simpa using (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 4)).mpr hk
  exact ⟨coin.bank_level high paid,
    coin.bank_lorden high.le (lattice_ceiling H k hk) high coin_parameters.2.2⟩

/-- For a single funded start the first-start floor is attained exactly. -/
theorem single_start_upper_eq_lower (k : ℤ) (hk : 0 < k) :
    sInf (coin.PCaps 1 (1 / (4^k))) = log (4^k) / coin.drift ∧
    sInf (coin.LCaps 1 (1 / (4^k))) = log (4^k) / coin.drift := by
  have high : 1 < (4:ℝ)^k := by
    simpa using (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 4)).mpr hk
  have paid : ((1:ℕ):ℝ) ≤ 4^k * (1 / (4^k)) := by
    rw [mul_one_div_cancel (by positivity : (4:ℝ)^k ≠ 0), Nat.cast_one]
  have one := lattice_recovery 1 k hk _ paid
  have ha : 1 / (4:ℝ)^k < 1 := (div_lt_one (by positivity)).mpr high
  have hr : coin.rho < 1 := by rw [coin_parameters.1]; norm_num
  have e := coin.minimax_from_bank (H := 1) (by decide) (by positivity) ha
    coin_parameters.2.2 hr ⟨_,one⟩
  have low : log (4^k) / coin.drift ≤ sInf (coin.PCaps 1 (1 / (4^k))) := by
    apply le_trans _ e.1
    apply div_le_div_of_nonneg_right _ coin_parameters.2.2.le
    unfold lower
    simpa only [one_div, inv_inv] using (le_max_left (log (1 / (1 / (4:ℝ)^k)))
      (log (((1:ℕ):ℝ) * (1 - 1 / (4:ℝ)^k) / (1 / (4:ℝ)^k)) -
      2 * log (penalty (1 / (4:ℝ)^k) coin.rho)))
  exact ⟨le_antisymm (e.2.1.trans e.2.2) low, le_antisymm e.2.2 (low.trans e.2.1)⟩

theorem one_start_witness :
    sInf (coin.PCaps 1 (1/16)) = 10/3 ∧ sInf (coin.LCaps 1 (1/16)) = 10/3 := by
  have e := single_start_upper_eq_lower 2 (by decide)
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have eq : log ((4:ℝ)^(2:ℤ)) / coin.drift = 10/3 := by
    rw [Real.log_zpow, coin_parameters.2.1]
    norm_num
    field_simp
    ring
  rw [eq] at e
  norm_num at e ⊢
  exact e

/-- Four funded starts use threshold 64. A loss before onset is bypassed. -/
theorem resettable_horizon_recovery_witness :
    coin.Level (coin.bank 4 64) (1/16) ∧ coin.Lorden (coin.bank 4 64) 4 5 ∧
    (coin.bank 4 64).live [true,true,true,false] = false ∧
    (coin.bank 1 64).live [true,true,true,false] = true := by
  have e := lattice_recovery 4 3 (by decide) (1/16) (by norm_num)
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have eq : log ((4:ℝ)^(3:ℤ)) / coin.drift = 5 := by
    rw [Real.log_zpow, coin_parameters.2.1]
    norm_num
    field_simp
  rw [eq] at e
  norm_num at e
  refine ⟨e.1, e.2, ?_, ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro live
    have high := ((coin.bank_step _ _ _ _).mp live).2 1 (by decide)
    norm_num [wealth, coin] at high
  · norm_num [bank_step, wealth, coin, bank, running]

/-! A first passage of a single process is covered directly. The block
proof actually applies to every rule with this lifetime guarantee. -/

open scoped Classical in
def aliveBelow (e : Hist X → ℝ) (t : ℝ) : Test X
  | [] => true
  | x :: h => aliveBelow e t h && decide (e (x::h) < t)

def passage (e : Hist X → ℝ) (t : ℝ) : Rule X where
  live := aliveBelow e t
  init := rfl
  past x h yes := by rw [aliveBelow, Bool.and_eq_true] at yes; exact yes.1

theorem passage_level (M : Model X) (e : Hist X → ℝ) (t : ℝ) (ht : 1 < t)
    (init : e [] = 1) (pos : ∀ h, 0 ≤ e h) (fair : ∀ h, M.step e h ≤ e h) :
    M.Level (passage e t) (1/t) := by
  let W := fun h => if aliveBelow e t h then e h else t
  have dec (h : Hist X) : M.step W h ≤ W h := by
    cases v : aliveBelow e t h
    · simp [W, step, aliveBelow, v, ← sum_mul, M.unitP]
    · change _ ≤ if aliveBelow e t h then e h else t
      rw [ite_eq_left v]
      apply le_trans _ (fair h)
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (M.hp x)
      simp only [W, aliveBelow, v, Bool.true_and, decide_eq_true_eq]
      split
      · exact le_rfl
      · exact le_of_not_gt (by assumption)
  intro n
  have ub : M.E n W ≤ 1 := by
    induction n with
    | zero => simp [E, W, aliveBelow, init]
    | succ k ih =>
      rw [E]
      exact le_trans (M.mono fun h _ => dec h) ih
  have lb (h : Hist X) : t ≤ W h + t * (if (passage e t).live h ∧ allHist h then 1 else 0) := by
    cases v : aliveBelow e t h <;> simp [W, passage, v, allHist, pos h]
  have r := M.mono (n := n) fun h _ => lb h
  rw [M.constE, M.addE, M.mulE] at r
  change t ≤ M.E n W + t * M.surv (passage e t) n allHist at r
  rw [sub_le_comm, le_div_iff₀ (zero_lt_one.trans ht)]
  linarith

theorem single_process_obstruction (M : Model X) (e : Hist X → ℝ) (t : ℝ) (ht : 1 < t)
    (init : e [] = 1) (pos : ∀ h, 0 ≤ e h) (fair : ∀ h, M.step e h ≤ e h)
    (cut : ℕ) (d : ℝ) :
    ∃ k ≥ cut, ∃ N, d * M.surv (passage e t) k allHist <
      M.delay (passage e t) k allHist N := by
  obtain ⟨k,hk,N,slow,_⟩ := M.late_change_unbounded_delay_obstruction (passage e t)
    ((div_lt_one (zero_lt_one.trans ht)).mpr ht) (passage_level M e t ht init pos fair) cut d
  exact ⟨k,hk,N,slow⟩

/-- Free reflection at level one unit stops on the first win. -/
def noWin : Test Bool
  | [] => true
  | x::h => noWin h && !x

def reflected : Rule Bool where
  live := noWin
  init := rfl
  past x h e := by rw [noWin, Bool.and_eq_true] at e; exact e.1

theorem reset_survival (n : ℕ) : coin.surv reflected n allHist = (4/5)^n := by
  induction n with
  | zero => simp [surv_zero]
  | succ n ih =>
    rw [pow_succ', ← ih, surv, surv, E, ← mulE]
    apply coin.eqOn
    intro h _
    norm_num [step, Fintype.sum_bool, reflected, noWin, allHist, coin]

theorem reset_fast (H : ℕ) : coin.Lorden reflected H (5/4) := by
  intro i _ b N
  rcases le_total i N with g|g
  · have bound : coin.delay reflected i b N + 5/4 * coin.E N (coin.pending reflected i b)
        = 5/4 * coin.surv reflected i b := by
      induction N, g using Nat.le_induction with
      | base =>
        have z : coin.delay reflected i b i = 0 :=
          sum_eq_zero fun j hj => ite_eq_right (not_le.mpr (mem_range.mp hj))
        rw [z, zero_add]
        congr 1
        apply coin.eqOn
        intro h hh
        simp only [pending, mass, coin.root_before reflected i b h hh.le, hh]
        cases reflected.live h <;> cases b h <;> simp
      | succ n hn ih =>
        have recu : coin.E (n+1) (coin.pending reflected i b) =
            1/5 * coin.E n (coin.pending reflected i b) := by
          rw [E, ← mulE]
          apply coin.eqOn
          intro h hh
          have e : ¬ h.length < i := by omega
          cases v : noWin h <;>
            norm_num [step, Fintype.sum_bool, pending, mass, root, e, reflected, noWin, v, coin]
          ring
        rw [delay, sum_range_succ, ite_eq_left hn, ← delay, recu]
        linarith
    have nn : 0 ≤ coin.E N (coin.pending reflected i b) := by
      rw [← coin.constE N 0]
      apply coin.mono
      intro h _
      rw [pending]
      split
      · exact sq_nonneg _
      · exact le_rfl
    linarith
  · have z : coin.delay reflected i b N = 0 :=
      sum_eq_zero fun j hj => ite_eq_right (not_le.mpr ((mem_range.mp hj).trans_le g))
    rw [z]
    exact mul_nonneg (by norm_num) (coin.surv_bounds reflected i b).1

theorem free_reset_countermodel :
    coin.Level (coin.bank 1 4) (1/4) ∧
    1 - coin.surv reflected 2 allHist = 9/25 ∧ ¬ coin.Level reflected (1/4) ∧
    (∀ H, coin.Lorden reflected H (5/4)) ∧
    ¬ ∃ a < 1, coin.Level reflected a := by
  have level := (lattice_recovery 1 1 (by decide) (1/4) (by norm_num)).1
  norm_num at level
  refine ⟨level, by rw [reset_survival]; norm_num, ?_, reset_fast, ?_⟩
  · intro good
    have e := good 2
    rw [reset_survival] at e
    norm_num at e
  · rintro ⟨a,ha,good⟩
    obtain ⟨k,_,_,_,_,bad⟩ :=
      coin.late_change_unbounded_delay_obstruction reflected ha good 0 (5/4)
    exact bad (reset_fast (k+1))

/-! Immutable zero-based exposure ordinals. A removed sign is charged as
a loss. This preserves paid coordinates under outcome-selected deletion. -/

abbrev Row := ℕ × Bool

def tickets : Hist Bool → List Row
  | [] => []
  | x::h => (h.length, x) :: tickets h

def gross (i : ℕ) (r : Row) : ℤ := if i ≤ r.1 then unitBit r.2 else 0
def takeBack (i : ℕ) (cut : ℕ → Bool) (r : Row) : ℤ :=
  if i ≤ r.1 ∧ cut r.1 then unitBit r.2 + 1 else 0
def replayUnit (i : ℕ) (cut : ℕ → Bool) (r : Row) : ℤ :=
  if i ≤ r.1 then (if cut r.1 then -1 else unitBit r.2) else 0

def hot (i : ℕ) (cut : ℕ → Bool) (rs : List Row) :=
  (rs.map (gross i)).sum - (rs.map (takeBack i cut)).sum
def cold (i : ℕ) (cut : ℕ → Bool) (rs : List Row) := (rs.map (replayUnit i cut)).sum

theorem ticket_score (i : ℕ) (h : Hist Bool) :
    ((tickets h).map (gross i)).sum = score i h ∧ (h.length ≤ i → score i h = 0) := by
  induction h with
  | nil => simp [tickets, score]
  | cons x h ih =>
    by_cases e : h.length < i
    · simp [tickets, gross, score, e, not_le.mpr e, ih.1, ih.2 e.le]
    · simp [tickets, gross, score, e, le_of_not_gt e, ih.1, add_comm]

theorem hot_eq_cold (i : ℕ) (cut : ℕ → Bool) (rs : List Row) :
    hot i cut rs = cold i cut rs := by
  induction rs with
  | nil => simp [hot, cold]
  | cons r rs ih =>
    unfold hot cold at *
    cases e : cut r.1 <;> by_cases v : i ≤ r.1 <;>
      simp [gross, takeBack, replayUnit, e, v] at * <;> omega

theorem replay_invariant {rs ss : List Row} (perm : rs.Perm ss) (cut : ℕ → Bool)
    (emit : (ℕ → ℤ) → List UInt8) :
    emit (fun i => hot i cut rs) = emit (fun i => cold i cut ss) := by
  congr 1
  funext i
  rw [hot_eq_cold]
  exact (perm.map (replayUnit i cut)).sum_eq

theorem cut_dominance (i : ℕ) (cut : ℕ → Bool) (h : Hist Bool) :
    cold i cut (tickets h) ≤ score i h := by
  rw [← hot_eq_cold, hot, (ticket_score i h).1]
  apply sub_le_self
  apply List.sum_nonneg
  intro y hy
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hy
  unfold takeBack
  split
  · cases e : r.2 <;> norm_num [unitBit]
  · exact le_rfl

theorem cut_witness :
    hot 0 (fun j => decide (j = 0)) (tickets [true,true,true,false]) = 2 ∧
    cold 1 (fun j => decide (j = 1)) (tickets [true,true,true,false]) = 1 ∧
    score 1 [true,true,true,false] = 3 := by decide

/-- The uncertainty term is genuinely active. The single-start optimum
at this budget is 10/3, while even twice that is too small here. -/
theorem horizon_price_witness :
    20/3 < sInf (coin.PCaps 4096 (1/16)) ∧
    sInf (coin.PCaps 4096 (1/16)) ≤ sInf (coin.LCaps 4096 (1/16)) ∧
    sInf (coin.LCaps 4096 (1/16)) ≤ 40/3 := by
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have hr : coin.rho < 1 := by rw [coin_parameters.1]; norm_num
  have paid := lattice_recovery 4096 8 (by decide) (1/16) (by norm_num)
  have eq : log ((4:ℝ)^(8:ℤ)) / coin.drift = 40/3 := by
    rw [Real.log_zpow, coin_parameters.2.1]
    norm_num
    field_simp
    ring
  rw [eq] at paid
  have result := coin.minimax_from_bank (H := 4096) (a := 1/16) (U := 40/3)
    (by decide) (by norm_num) (by norm_num) coin_parameters.2.2 hr ⟨_,paid⟩
  refine ⟨lt_of_lt_of_le ?_ result.1, result.2⟩
  rw [lt_div_iff₀ coin_parameters.2.2, lower, coin_parameters.2.1, coin_parameters.1]
  apply lt_of_lt_of_le _ (le_max_right _ _)
  have left : (20:ℝ)/3 * (3/5 * log 4) = log (4^4) := by rw [log_pow]; norm_num; ring
  have right : 2 * log (penalty (1/16) (4/5)) = log ((143/15)^2) := by
    rw [log_pow, show penalty (1/16) (4/5) = 143/15 by norm_num [penalty]]
    norm_num
  rw [left, right, ← log_div (by norm_num) (by norm_num)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end JubileeV7.M28

#print axioms JubileeV7.M28.Model.rho_nonneg
#print axioms JubileeV7.M28.Model.mono
#print axioms JubileeV7.M28.Model.eqOn
#print axioms JubileeV7.M28.Model.constE
#print axioms JubileeV7.M28.Model.addE
#print axioms JubileeV7.M28.Model.mulE
#print axioms JubileeV7.M28.Model.sumE
#print axioms JubileeV7.M28.Model.root_nonneg
#print axioms JubileeV7.M28.Model.root_before
#print axioms JubileeV7.M28.Model.step_mass
#print axioms JubileeV7.M28.Model.step_info
#print axioms JubileeV7.M28.Model.stopped_wald
#print axioms JubileeV7.M28.Model.pollak_of_lorden
#print axioms JubileeV7.M28.Model.surv_bounds
#print axioms JubileeV7.M28.Model.surv_zero
#print axioms JubileeV7.M28.Model.pending_decreases
#print axioms JubileeV7.M28.Model.censor_tail
#print axioms JubileeV7.M28.Model.step_overlap
#print axioms JubileeV7.M28.Model.overlap_decay
#print axioms JubileeV7.M28.Model.hellinger_pair
#print axioms JubileeV7.M28.Model.overlap_sum
#print axioms JubileeV7.M28.Model.entropy_atom
#print axioms JubileeV7.M28.Model.entropy_sum
#print axioms JubileeV7.M28.Model.stopped_entropy
#print axioms JubileeV7.M28.Model.tail_total
#print axioms JubileeV7.M28.Model.entropy_floor
#print axioms JubileeV7.M28.Model.hellinger_lower
#print axioms JubileeV7.M28.Model.anchor_step
#print axioms JubileeV7.M28.Model.anchor_mean
#print axioms JubileeV7.M28.Model.peak_one
#print axioms JubileeV7.M28.Model.block_density
#print axioms JubileeV7.M28.Model.block_transfer
#print axioms JubileeV7.M28.Model.disjoint_packing
#print axioms JubileeV7.M28.Model.late_change_unbounded_delay_obstruction
#print axioms JubileeV7.M28.Model.wealth_early
#print axioms JubileeV7.M28.Model.bank_step
#print axioms JubileeV7.M28.Model.bank_below
#print axioms JubileeV7.M28.Model.live_mass
#print axioms JubileeV7.M28.Model.selected_le
#print axioms JubileeV7.M28.Model.frozen_cover
#print axioms JubileeV7.M28.Model.bank_level
#print axioms JubileeV7.M28.Model.bounded_jump
#print axioms JubileeV7.M28.Model.stopped_ceiling
#print axioms JubileeV7.M28.Model.bank_lorden
#print axioms JubileeV7.M28.Model.minimax_from_bank
#print axioms JubileeV7.M28.Model.pollak_hellinger_finite_horizon_sandwich
#print axioms JubileeV7.M28.coin_parameters
#print axioms JubileeV7.M28.integer_lr
#print axioms JubileeV7.M28.integer_bank_step
#print axioms JubileeV7.M28.lattice_ceiling
#print axioms JubileeV7.M28.lattice_recovery
#print axioms JubileeV7.M28.single_start_upper_eq_lower
#print axioms JubileeV7.M28.one_start_witness
#print axioms JubileeV7.M28.resettable_horizon_recovery_witness
#print axioms JubileeV7.M28.passage_level
#print axioms JubileeV7.M28.single_process_obstruction
#print axioms JubileeV7.M28.reset_survival
#print axioms JubileeV7.M28.reset_fast
#print axioms JubileeV7.M28.free_reset_countermodel
#print axioms JubileeV7.M28.ticket_score
#print axioms JubileeV7.M28.hot_eq_cold
#print axioms JubileeV7.M28.replay_invariant
#print axioms JubileeV7.M28.cut_dominance
#print axioms JubileeV7.M28.cut_witness
#print axioms JubileeV7.M28.horizon_price_witness
