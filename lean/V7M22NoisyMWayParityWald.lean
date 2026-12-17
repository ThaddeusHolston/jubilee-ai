import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

open Finset Filter Topology
noncomputable section
namespace V7M22
set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
Finite observation kernels, with arbitrary history encoded in the state.
All stopping quantities are built from finite cuts of ONE policy. Finite
expected cost means a common real upper bound on its truncated means.
-/
variable {A S : Type} {m : ℕ}

structure Law (A : Type) [Fintype A] where
  p : A → ℝ
  pos : ∀ a, 0 < p a
  mass : ∑ a, p a = 1

variable [Fintype A]

def Law.avg (P : Law A) (f : A → ℝ) := ∑ a, P.p a * f a
def Law.kl (P Q : Law A) := P.avg fun a => Real.log (P.p a / Q.p a)

theorem Law.mono (P : Law A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    P.avg f ≤ P.avg g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.pos a).le

theorem Law.const (P : Law A) (x : ℝ) : P.avg (fun _ => x) = x := by
  rw [Law.avg, ← sum_mul, P.mass, one_mul]

theorem Law.scale (P : Law A) (x : ℝ) (f : A → ℝ) :
    P.avg (fun a => x * f a) = x * P.avg f := by
  unfold Law.avg
  rw [mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem Law.add (P : Law A) (f g : A → ℝ) :
    P.avg (fun a => f a + g a) = P.avg f + P.avg g := by
  simp only [Law.avg, mul_add, sum_add_distrib]

theorem Law.swapSum {ι : Type} (P : Law A) (s : Finset ι) (f : A → ι → ℝ) :
    P.avg (fun a => ∑ j ∈ s, f a j) = ∑ j ∈ s, P.avg (fun a => f a j) := by
  simp only [Law.avg, mul_sum]
  rw [sum_comm]

/-- Finite variational change of measure, proved directly from the log tangent. -/
theorem Law.tilt (P Q : Law A) (f : A → ℝ) (hf : ∀ a, 1 ≤ f a) :
    P.avg (fun a => Real.log (f a)) ≤ P.kl Q + Real.log (Q.avg f) := by
  let z := Q.avg f
  have hz : 0 < z := lt_of_lt_of_le zero_lt_one ((Q.const 1).symm.le.trans (Q.mono hf))
  have term (a : A) : P.p a * Real.log (f a) ≤
      P.p a * Real.log (P.p a / Q.p a) + P.p a * Real.log z +
      (Q.p a * f a / z - P.p a) := by
    have hp := P.pos a
    have hq := Q.pos a
    have h := lt_of_lt_of_le zero_lt_one (hf a)
    have b := Real.log_le_sub_one_of_pos
      (show 0 < Q.p a * f a / (P.p a * z) by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq.ne' h.ne',
      Real.log_mul hp.ne' hz.ne'] at b
    have u := mul_le_mul_of_nonneg_left b hp.le
    rw [mul_sub, mul_sub, show P.p a * (Q.p a * f a / (P.p a * z)) = Q.p a * f a / z by
      field_simp] at u
    rw [Real.log_div hp.ne' hq.ne']
    linarith
  have h := sum_le_sum (s := univ) (fun a _ => term a)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul, show (∑ a, Q.p a * f a / z) =
      (∑ a, Q.p a * f a) / z by simp only [div_eq_mul_inv, sum_mul],
    P.mass, show (∑ a, Q.p a * f a) = z from rfl, div_self hz.ne', sub_self, add_zero,
    one_mul] at h
  exact h

structure Policy (m : ℕ) (S A : Type) [Fintype A] where
  halt : S → Option (Fin m)
  law : S → Fin m → Law A
  next : S → A → S

namespace Policy
variable (P : Policy m S A) (i : Fin m)

def hit (j : Fin m) : ℕ → S → ℝ
  | 0, s => if P.halt s = some j then 1 else 0
  | n+1, s => if P.halt s = none then
      (P.law s i).avg fun a => hit j n (P.next s a)
    else if P.halt s = some j then 1 else 0

def cost : ℕ → S → ℝ
  | 0, _ => 0
  | n+1, s => if P.halt s = none then
      1 + (P.law s i).avg fun a => cost n (P.next s a)
    else 0

def pending (n : ℕ) (s : S) := 1 - ∑ j, P.hit i j n s
def result (j : Fin m) (s : S) := ⨆ n, P.hit i j n s
def error (s : S) := ∑ j ∈ univ.erase i, P.result i j s
def Good (s : S) (α : ℝ) := ∀ k, 1 - α ≤ P.result k k s
def Budget (s : S) (B : ℝ) := ∀ k n, P.cost k n s ≤ B
def KLBound (D : ℝ) := ∀ s k b, (P.law s k).kl (P.law s b) ≤ D

theorem hit_nonneg (j : Fin m) (n : ℕ) (s : S) : 0 ≤ P.hit i j n s := by
  induction n generalizing s with
  | zero => rw [hit]; split <;> norm_num
  | succ n ih =>
    rw [hit]
    split
    · exact ((P.law s i).const 0).symm.le.trans ((P.law s i).mono fun a => ih _)
    · split <;> norm_num

theorem hit_mono (j : Fin m) (s : S) : Monotone (fun n => P.hit i j n s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero =>
    by_cases e : P.halt s = none
    · simpa only [hit, e, reduceCtorEq, ite_false, ite_true] using P.hit_nonneg i j 1 s
    · simp [hit, e]
  | succ n ih =>
    by_cases e : P.halt s = none
    · simp only [hit, e, ite_true]
      exact (P.law s i).mono fun a => ih _
    · simp [hit, e]

theorem pending_step (n : ℕ) {s : S} (h : P.halt s = none) :
    P.pending i (n+1) s = (P.law s i).avg (fun a => P.pending i n (P.next s a)) := by
  have sub (Q : Law A) (f : A → ℝ) :
      Q.avg (fun a => 1 - f a) = 1 - Q.avg f := by
    simp only [Law.avg, mul_sub, mul_one, sum_sub_distrib, Q.mass]
  simp only [pending, hit, h, ite_true, sub, Law.swapSum]

theorem pending_nonneg (n : ℕ) (s : S) : 0 ≤ P.pending i n s := by
  induction n generalizing s with
  | zero => cases e : P.halt s <;> simp [pending, hit, e]
  | succ n ih =>
    cases e : P.halt s with
    | none =>
      rw [P.pending_step i n e]
      exact ((P.law s i).const 0).symm.le.trans ((P.law s i).mono fun a => ih _)
    | some k => simp [pending, hit, e]

theorem hit_limit (j : Fin m) (s : S) :
    Tendsto (fun n => P.hit i j n s) atTop (𝓝 (P.result i j s)) := by
  apply tendsto_atTop_ciSup (P.hit_mono i j s)
  refine ⟨1, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (single_le_sum (f := fun k => P.hit i k n s)
    (fun k _ => P.hit_nonneg i k n s) (mem_univ j)).trans
    (sub_nonneg.mp (P.pending_nonneg i n s))

theorem pending_limit (s : S) :
    Tendsto (fun n => P.pending i n s) atTop (𝓝 (1 - ∑ j, P.result i j s)) :=
  tendsto_const_nhds.sub (tendsto_finsetSum _ fun j _ => P.hit_limit i j s)

theorem error_add_result (s : S) :
    P.error i s + P.result i i s = ∑ j, P.result i j s :=
  sum_erase_add _ (fun j => P.result i j s) (mem_univ i)

/-- A stopped event under truth i is tilted relative to its mass under b.
This includes policies which stop at time zero and unrestricted adaptive histories. -/
theorem cut_tilt {D t : ℝ} (hd : P.KLBound D) (ht : 1 ≤ t)
    (b j : Fin m) (n : ℕ) (s : S) :
    Real.log t * P.hit i j n s ≤ D * P.cost i n s +
      Real.log (1 + (t-1) * P.hit b j n s) := by
  have base (u : S) :
      Real.log t * (if P.halt u = some j then 1 else 0) ≤ D * 0 +
        Real.log (1 + (t-1) * (if P.halt u = some j then 1 else 0)) := by
    split <;> simp [show 1 + (t - 1) = t by ring]
  induction n generalizing s with
  | zero => exact base s
  | succ n ih =>
    by_cases e : P.halt s = none
    · simp only [hit, cost, e, ite_true]
      have h := (P.law s i).mono (fun a => ih (P.next s a))
      rw [Law.scale, Law.add, Law.scale] at h
      have u := (P.law s i).tilt (P.law s b)
        (fun a => 1 + (t-1) * P.hit b j n (P.next s a))
        (fun a => le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.mpr ht) (P.hit_nonneg b j n _)))
      rw [Law.add, Law.const, Law.scale] at u
      linarith [hd s i b]
    · simp only [hit, cost, e, ite_false]
      exact base s

theorem stopped_tilt {D t B : ℝ} (hd : P.KLBound D) (hD : 0 ≤ D) (ht : 1 ≤ t)
    (b j : Fin m) {s : S} (hb : P.Budget s B) :
    Real.log t * P.result i j s ≤ D * B + Real.log (1 + (t-1) * P.result b j s) := by
  apply le_of_tendsto (tendsto_const_nhds.mul (P.hit_limit i j s))
  refine Eventually.of_forall fun n => (P.cut_tilt i hd ht b j n s).trans ?_
  apply add_le_add (mul_le_mul_of_nonneg_left (hb i n) hD)
  apply Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr ht) (P.hit_nonneg b j n s)))
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    ((P.hit_mono b j s).ge_of_tendsto (P.hit_limit b j s) n) (sub_nonneg.mpr ht)) _

end Policy

def rivals (m : ℕ) : ℝ := ↑(m - 1)

theorem rivals_eq (m : ℕ) (hm : 2 ≤ m) : rivals m = (m : ℝ) - 1 := by
  unfold rivals
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]

theorem rivals_card (i : Fin m) :
    ((univ.erase i).card : ℝ) = rivals m := by
  simp [card_erase_of_mem, rivals]

theorem odds_logs {α : ℝ} (hm : 2 ≤ m) (ha : 0 < α) (ha' : α ≤ 1/4) :
    4 ≤ rivals m / α ∧
    2 * Real.log 2 ≤ Real.log (rivals m / α) ∧
    Real.log (m / α) ≤ Real.log 2 + Real.log (rivals m / α) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [rivals_eq m hm]
  have h : 4 ≤ ((m : ℝ) - 1) / α := by rw [le_div_iff₀ ha]; linarith
  refine ⟨h, ?_, ?_⟩
  · have l := Real.log_le_log (by norm_num : (0 : ℝ) < 2^2)
      (show (2:ℝ)^2 ≤ (m-1 : ℝ) / α by linarith)
    rw [Real.log_pow] at l
    norm_num at l
    exact l
  · rw [← Real.log_mul (by norm_num) (by linarith)]
    apply Real.log_le_log (by positivity)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) ha.le

/-- Under a fixed reference truth one of the other outputs is rare.
No symmetry assumption on the decoder or its error allocation. -/
theorem rare_rival (P : Policy m S A) (s : S) {α : ℝ} (hm : 2 ≤ m)
    (hg : P.Good s α) (b : Fin m) :
    ∃ j ∈ univ.erase b, P.result b j s ≤ α / rivals m := by
  have r : 0 < rivals m := by unfold rivals; exact_mod_cast (by omega : 0 < m-1)
  have h : 0 ≤ 1 - ∑ j, P.result b j s := ge_of_tendsto (P.pending_limit b s)
    (Eventually.of_forall fun n => P.pending_nonneg b n s)
  rw [← P.error_add_result b s] at h
  have hn : (univ.erase b).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem (mem_univ b), card_univ, Fintype.card_fin]; omega)
  refine exists_le_of_sum_le (g := fun _ => α / rivals m) hn ?_
  rw [sum_const, nsmul_eq_mul, rivals_card, mul_div_cancel₀ _ r.ne']
  change P.error b s ≤ α
  linarith [hg b]

/-- Minimax converse in nats. Good counts nontermination against the policy.
The KL premise is local, and is derived below for arbitrary adaptive BSC menus. -/
theorem change_of_measure_noisy_lower_bound (P : Policy m S A) {s : S}
    {α D B : ℝ} (hm : 2 ≤ m) (ha : 0 < α) (ha' : α ≤ 1/4)
    (hD : 0 < D) (hd : P.KLBound D) (hg : P.Good s α) (hb : P.Budget s B) :
    Real.log (m / α) / (6 * D) ≤ B := by
  let b : Fin m := ⟨0, by omega⟩
  obtain ⟨j, _, hj⟩ := rare_rival P s hm hg b
  obtain ⟨ht, h2, hmα⟩ := odds_logs hm ha ha'
  have ht' : 1 ≤ rivals m / α := by linarith
  have ht0 := Real.log_nonneg ht'
  have h := P.stopped_tilt j hd hD.le ht' b j hb
  have r : 0 < rivals m := by unfold rivals; exact_mod_cast (by omega : 0 < m-1)
  have q : 0 ≤ P.result b j s := ge_of_tendsto (P.hit_limit b j s)
    (Eventually.of_forall fun n => P.hit_nonneg b j n s)
  have z : 1 + (rivals m / α - 1) * P.result b j s ≤ 2 := by
    have u := mul_le_mul_of_nonneg_left hj (by linarith : 0 ≤ rivals m / α)
    rw [show rivals m / α * (α / rivals m) = 1 by field_simp] at u
    linarith
  have l := Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr ht') q)) z
  have f := mul_le_mul_of_nonneg_left
    (show 3/4 ≤ P.result j j s by linarith [hg j]) ht0
  rw [div_le_iff₀ (by positivity : 0 < 6 * D)]
  linarith

/-! ### A freshly randomized binary symmetric experiment -/

structure BSC where
  e : ℝ
  pos : 0 < e
  noisy : e < 1 / 2

namespace BSC
variable (C : BSC)

def q := 1 - C.e
def D := (C.q - C.e) * Real.log (C.q / C.e)
def affinity := 2 * Real.sqrt (C.q * C.e)
def rho := (1 + C.affinity) / 2

theorem q_gt : C.e < C.q := by unfold q; linarith [C.noisy]
theorem q_pos : 0 < C.q := C.pos.trans C.q_gt
theorem D_pos : 0 < C.D := mul_pos (sub_pos.mpr C.q_gt)
  (Real.log_pos ((one_lt_div C.pos).mpr C.q_gt))

theorem rho_pos : 0 < C.rho := by unfold rho affinity; positivity

theorem clipped_rate : min C.D 1 ≤ 16 * (1 - C.rho) := by
  have hp := C.pos
  have hq := C.q_pos
  have he : C.q + C.e = 1 := by unfold q; ring
  have a : C.affinity ^ 2 = 4 * (C.q * C.e) := by
    unfold affinity
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have g : (C.q - C.e)^2 ≤ 4 * (1 - C.rho) := by
    unfold rho
    nlinarith [sq_nonneg (1 - C.affinity), congrArg (fun x : ℝ => x^2) he]
  by_cases h : C.e < 1/4
  · exact (min_le_right C.D 1).trans (by nlinarith [C.q_gt])
  apply (min_le_left C.D 1).trans
  have k : Real.log (C.q / C.e) ≤ 4 * (C.q - C.e) := by
    apply (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr C.q_gt.le) (sub_nonneg.mpr (le_of_not_gt h))]
  exact (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr C.q_gt.le)).trans (by nlinarith)

theorem rho_lt : C.rho < 1 := by
  have h := lt_min C.D_pos zero_lt_one
  linarith [C.clipped_rate]

def bit (x y : Bool) := if x = y then C.q else C.e

theorem bit_pos (x y : Bool) : 0 < C.bit x y := by
  unfold bit
  split
  · exact C.q_pos
  · exact C.pos

theorem bit_mass (x : Bool) : (∑ y, C.bit x y) = 1 := by
  cases x <;> simp [bit, q]

theorem bit_kl (x z : Bool) :
    (∑ y, C.bit x y * Real.log (C.bit x y / C.bit z y)) =
      if x = z then 0 else C.D := by
  have e : Real.log (C.e / C.q) = -Real.log (C.q / C.e) := by
    rw [← Real.log_inv, inv_div]
  cases x <;> cases z <;>
    simp [bit, D, e] <;> ring

theorem bit_affinity (x z : Bool) :
    (∑ y, Real.sqrt (C.bit x y * C.bit z y)) =
      if x = z then 1 else C.affinity := by
  have h : C.q + C.e = 1 := by unfold q; ring
  cases x <;> cases z <;>
    simp [bit, affinity, Real.sqrt_mul_self C.q_pos.le,
      Real.sqrt_mul_self C.pos.le, mul_comm C.e C.q] <;> linarith

/-- A public coin is drawn before the reply. It may select any binary question. -/
def joint (μ : Law A) (f : A → Bool) : Law (A × Bool) where
  p a := μ.p a.1 * C.bit (f a.1) a.2
  pos a := mul_pos (μ.pos _) (C.bit_pos _ _)
  mass := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, bit_mass, mul_one, μ.mass]

theorem joint_kl (μ : Law A) (f g : A → Bool) :
    (C.joint μ f).kl (C.joint μ g) ≤ C.D := by
  unfold Law.kl Law.avg
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a, μ.p a * C.D := by
      refine sum_le_sum fun a _ => ?_
      simp only [joint, mul_div_mul_left _ _ (μ.pos a).ne', mul_assoc, ← mul_sum, bit_kl]
      exact mul_le_mul_of_nonneg_left (by split; exact C.D_pos.le; exact le_rfl) (μ.pos a).le
    _ = C.D := μ.const _

def adaptive (stop : S → Option (Fin m)) (coins : S → Law A)
    (menu : S → Fin m → A → Bool) (step : S → A × Bool → S) : Policy m S (A × Bool) :=
  ⟨stop, fun s i => C.joint (coins s) (menu s i), step⟩

theorem adaptive_kl (stop : S → Option (Fin m)) (coins : S → Law A)
    (menu : S → Fin m → A → Bool) (step : S → A × Bool → S) :
    (C.adaptive stop coins menu step).KLBound C.D :=
  fun _ _ _ => C.joint_kl _ _ _

end BSC

def uniform (A : Type) [Fintype A] [Nonempty A] : Law A where
  p _ := (Fintype.card A : ℝ)⁻¹
  pos _ := by have := Fintype.card_pos (α := A); positivity
  mass := by
    have h : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    simp [h.ne']

variable {d : ℕ}
abbrev Mask (d : ℕ) := Fin d → ZMod 2
def dot (u a : Mask d) : ZMod 2 := ∑ k, a k * u k
def parity (u a : Mask d) := decide (dot u a = 1)

theorem dot_toggle (u a : Mask d) (k : Fin d) :
    dot u (a + Pi.single k 1) = dot u a + u k := by
  simp [dot, Pi.single_apply, add_mul, sum_add_distrib, ite_mul]

/-- Flipping a differing coordinate exchanges agreement and disagreement. -/
theorem parity_bisects (u v : Mask d) (h : u ≠ v) (x y : ℝ) :
    (uniform (Mask d)).avg (fun a => if parity u a = parity v a then x else y) =
      (x + y) / 2 := by
  obtain ⟨k,hk⟩ : ∃ k, u k ≠ v k := by
    by_contra! he
    exact h (funext he)
  let e := Equiv.addRight (Pi.single k (1 : ZMod 2) : Mask d)
  let f := fun a => if parity u a = parity v a then x else y
  let μ := uniform (Mask d)
  have flip : ∀ a b c r : ZMod 2, c ≠ r →
      (decide (a + c = 1) = decide (b + r = 1) ↔
       ¬ (decide (a = 1) = decide (b = 1))) := by decide
  have ff (a : Mask d) : f a + f (e a) = x + y := by
    have w' : parity u (e a) = parity v (e a) ↔ ¬parity u a = parity v a := by
      rw [show e a = a + (Pi.single k (1 : ZMod 2) : Mask d) from rfl]
      unfold parity
      simp only [dot_toggle]
      exact flip _ _ _ _ hk
    unfold f
    by_cases w : parity u a = parity v a
    · rw [ite_eq_left w, ite_eq_right (fun hw => (w'.mp hw) w)]
    · rw [ite_eq_right w, ite_eq_left (w'.mpr w), add_comm]
  have h' : μ.avg (fun a => f (e a)) = μ.avg f :=
    Equiv.sum_comp e (fun a => μ.p a * f a)
  have c : μ.avg (fun a => f a + f (e a)) = x + y := by
    simp only [ff, Law.const]
  rw [Law.add, h'] at c
  change μ.avg f = _
  linarith

def experiment (C : BSC) (code : Fin m → Mask d) (i : Fin m) :=
  C.joint (uniform (Mask d)) (parity (code i))

def overlap (P Q : Law A) := ∑ a, Real.sqrt (P.p a * Q.p a)

theorem joint_overlap (C : BSC) (μ : Law A) (f g : A → Bool) :
    overlap (C.joint μ f) (C.joint μ g) =
      μ.avg (fun a => if f a = g a then 1 else C.affinity) := by
  unfold overlap Law.avg
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← C.bit_affinity, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [BSC.joint, mul_mul_mul_comm (μ.p a) _ (μ.p a),
    Real.sqrt_mul (mul_self_nonneg (μ.p a)), Real.sqrt_mul_self (μ.pos a).le]

theorem parity_overlap (C : BSC) (code : Fin m → Mask d) (hc : Function.Injective code)
    (i j : Fin m) (h : j ≠ i) :
    overlap (experiment C code i) (experiment C code j) = C.rho := by
  unfold experiment
  rw [joint_overlap, parity_bisects _ _ (hc.ne (Ne.symm h))]
  rfl

/-! ### Multiway sequential likelihood test -/

structure Weights (m : ℕ) where
  w : Fin m → ℝ
  pos : ∀ i, 0 < w i

def start (m : ℕ) : Weights m := ⟨fun _ => 1, fun _ => zero_lt_one⟩

def ratio (s : Weights m) (i j : Fin m) := s.w j / s.w i

theorem ratio_pos (s : Weights m) (i j : Fin m) : 0 < ratio s i j :=
  div_pos (s.pos _) (s.pos _)

def Leads (H : ℝ) (s : Weights m) (i : Fin m) :=
  ∀ j, j ≠ i → H ≤ ratio s j i

def decideLead (H : ℝ) (s : Weights m) : Option (Fin m) := by
  classical
  exact if h : ∃ i, Leads H s i then some h.choose else none

theorem released {H : ℝ} {s : Weights m} {i : Fin m}
    (h : decideLead H s = some i) : Leads H s i := by
  unfold decideLead at h
  split at h
  · rename_i e
    cases h
    exact e.choose_spec
  · contradiction

theorem unique_lead {H : ℝ} (hH : 1 < H) {s : Weights m} {i j : Fin m}
    (hi : Leads H s i) (hj : Leads H s j) : i = j := by
  by_contra h
  have u := (one_lt_div (s.pos i)).mp (hH.trans_le (hj i h))
  exact (lt_asymm u) ((one_lt_div (s.pos j)).mp (hH.trans_le (hi j (Ne.symm h))))

variable (L : Fin m → Law A)

def update (s : Weights m) (a : A) : Weights m :=
  ⟨fun i => s.w i * (L i).p a, fun i => mul_pos (s.pos i) ((L i).pos a)⟩

def wald (H : ℝ) : Policy m (Weights m) A :=
  ⟨decideLead H, fun _ => L, update L⟩

theorem ratio_step (s : Weights m) (i j : Fin m) (a : A) :
    ratio (update L s a) i j = ratio s i j * ((L j).p a / (L i).p a) := by
  simp only [ratio, update, div_mul_div_comm]

theorem stopped_odds (s : Weights m) (i j : Fin m) :
    (L i).avg (fun a => ratio (update L s a) i j) = ratio s i j := by
  simp only [ratio_step, Law.scale]
  have h : (L i).avg (fun a => (L j).p a / (L i).p a) = 1 := by
    unfold Law.avg
    rw [← (L j).mass]
    exact sum_congr rfl fun a _ => mul_div_cancel₀ _ ((L i).pos a).ne'
  rw [h, mul_one]

/-- The threshold charge of a wrong stopped decision is covered by
the current likelihood ratio. The cut includes a stop exactly at n. -/
theorem hit_charge {H : ℝ} (i j : Fin m) (h : j ≠ i) (n : ℕ) (s : Weights m) :
    H * (wald L H).hit i j n s ≤ ratio s i j := by
  have leaf (v : Weights m) :
      H * (if decideLead H v = some j then 1 else 0) ≤ ratio v i j := by
    split
    · rename_i e
      rw [mul_one]
      exact released e i (Ne.symm h)
    · rw [mul_zero]
      exact (ratio_pos _ _ _).le
  induction n generalizing s with
  | zero => exact leaf s
  | succ n ih =>
    rw [Policy.hit]
    split
    · rw [← Law.scale]
      exact ((L i).mono (fun a => ih (update L s a))).trans_eq (stopped_odds L s i j)
    · exact leaf s

theorem parity_wald_error_le_alpha {α : ℝ} (hm : 2 ≤ m) (ha : 0 < α) (i : Fin m) :
    (wald L (rivals m / α)).error i (start m) ≤ α := by
  let H := rivals m / α
  have hr : 0 < rivals m := by unfold rivals; exact_mod_cast (by omega : 0 < m-1)
  have hh : 0 < H := div_pos hr ha
  apply le_of_mul_le_mul_left _ hh
  unfold Policy.error
  rw [mul_sum]
  calc
    _ ≤ ∑ _j ∈ univ.erase i, (1 : ℝ) := by
      refine sum_le_sum fun j hj => ?_
      apply le_of_tendsto (tendsto_const_nhds.mul ((wald L H).hit_limit i j (start m)))
      refine Eventually.of_forall fun n => ?_
      exact (hit_charge (H := H) L i j (mem_erase.mp hj).1 n (start m)).trans_eq
        (by simp [ratio, start])
    _ = H * α := by rw [sum_const, nsmul_eq_mul, rivals_card, mul_one]; exact (div_mul_cancel₀ _ ha.ne').symm

/-! ### A half-moment supermartingale before stopping -/

def potential (H : ℝ) (s : Weights m) (i : Fin m) :=
  ∑ j ∈ univ.erase i, Real.sqrt (H * ratio s i j)

theorem potential_nonneg (H : ℝ) (s : Weights m) (i : Fin m) :
    0 ≤ potential H s i := sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem open_potential {H : ℝ} {s : Weights m} (h : decideLead H s = none) (i : Fin m) :
    1 ≤ potential H s i := by
  have he : ¬ Leads H s i := by
    intro hi
    have ex : ∃ j, Leads H s j := ⟨i, hi⟩
    simp [decideLead, ex] at h
  unfold Leads at he
  push Not at he
  obtain ⟨j,hj,hlt⟩ := he
  have z := (div_lt_iff₀ (s.pos j)).mp hlt
  have l : 1 ≤ H * ratio s i j := by
    rw [ratio, ← mul_div_assoc, le_div_iff₀ (s.pos i), one_mul]
    exact z.le
  exact Real.one_le_sqrt.mpr l |>.trans
    (single_le_sum (f := fun k => Real.sqrt (H * ratio s i k))
      (fun _ _ => Real.sqrt_nonneg _) (mem_erase.mpr ⟨hj,mem_univ j⟩))

theorem half_moment (P Q : Law A) :
    P.avg (fun a => Real.sqrt (Q.p a / P.p a)) = overlap P Q := by
  refine sum_congr rfl fun a _ => ?_
  have hp := P.pos a
  have hq := Q.pos a
  dsimp only
  rw [Real.sqrt_div hq.le, Real.sqrt_mul hp.le]
  have hp' := Real.sqrt_pos_of_pos hp
  field_simp
  rw [Real.sq_sqrt hp.le]

theorem contraction {H ρ : ℝ} (hH : 0 ≤ H)
    (ho : ∀ i j, j ≠ i → overlap (L i) (L j) = ρ) (s : Weights m) (i : Fin m) :
    (L i).avg (fun a => potential H (update L s a) i) = ρ * potential H s i := by
  unfold potential
  rw [Law.swapSum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hn := mul_nonneg hH (ratio_pos s i j).le
  simp only [ratio_step, ← mul_assoc H, Real.sqrt_mul hn, Law.scale,
    half_moment, ho i j (mem_erase.mp hj).1, mul_comm ρ]

theorem initial_potential (H : ℝ) (i : Fin m) :
    potential H (start m) i = rivals m * Real.sqrt H := by
  simp only [potential, ratio, start, div_one, mul_one, sum_const, nsmul_eq_mul, rivals_card]

theorem pending_tail {H ρ : ℝ} (hH : 0 ≤ H) (hρ : 0 ≤ ρ)
    (ho : ∀ i j, j ≠ i → overlap (L i) (L j) = ρ)
    (i : Fin m) (n : ℕ) (s : Weights m) :
    (wald L H).pending i n s ≤ ρ^n * potential H s i := by
  induction n generalizing s with
  | zero =>
    cases e : decideLead H s with
    | none => simpa [Policy.pending, Policy.hit, wald, e] using open_potential e i
    | some j => simpa [Policy.pending, Policy.hit, wald, e] using potential_nonneg H s i
  | succ n ih =>
    cases e : decideLead H s with
    | none =>
      rw [Policy.pending_step _ _ _ (show (wald L H).halt s = none from e)]
      apply ((L i).mono (fun a => ih (update L s a))).trans
      rw [Law.scale, contraction L hH ho, pow_succ, mul_assoc]
    | some j =>
      simpa [Policy.pending, Policy.hit, wald, e] using
        mul_nonneg (pow_nonneg hρ (n+1)) (potential_nonneg H s i)

theorem sure_stop {H ρ : ℝ} (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (ho : ∀ i j, j ≠ i → overlap (L i) (L j) = ρ)
    (s : Weights m) (i : Fin m) :
    (wald L H).error i s + (wald L H).result i i s = 1 := by
  have u : Tendsto (fun n : ℕ => ρ^n * potential H s i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ').mul_const (potential H s i)
  have t : Tendsto (fun n => (wald L H).pending i n s) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun n => Policy.pending_nonneg _ _ _ _) (fun n => pending_tail L hH hρ ho i n s)
  rw [Policy.error_add_result]
  exact (sub_eq_zero.mp (tendsto_nhds_unique ((wald L H).pending_limit i s) t)).symm

/-- Charge k initial probes in full, then a geometric remainder.
k is free, so the exact half-moment bound can be optimized externally. -/
theorem cost_envelope {H ρ : ℝ} (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (ho : ∀ i j, j ≠ i → overlap (L i) (L j) = ρ)
    (i : Fin m) (n k : ℕ) (s : Weights m) :
    (wald L H).cost i n s ≤ k + (ρ^k / (1-ρ)) * potential H s i := by
  have hd := sub_pos.mpr hρ'
  have hn (v : Weights m) (r : ℕ) : 0 ≤ (r : ℝ) + ρ^r / (1-ρ) * potential H v i :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (potential_nonneg _ _ _))
  induction n generalizing k s with
  | zero => exact hn _ _
  | succ n ih =>
    rw [Policy.cost]
    split
    · rename_i e
      have step (r : ℕ) :
          1 + (L i).avg (fun a => (wald L H).cost i n (update L s a)) ≤
            1 + (r + (ρ^r / (1-ρ)) * (ρ * potential H s i)) := by
        have x := (L i).mono (fun a => ih r (update L s a))
        rw [Law.add, Law.const, Law.scale, contraction L hH ho] at x
        exact add_le_add_right x _
      cases k with
      | zero =>
        apply (step 0).trans
        have g := open_potential (show decideLead H s = none from e) i
        rw [Nat.cast_zero, pow_zero]
        field_simp
        linarith [mul_le_mul_of_nonneg_left g hd.le]
      | succ r =>
        apply (step r).trans
        rw [Nat.cast_succ, pow_succ]
        exact le_of_eq (by ring)
    · exact hn _ _

theorem Policy.cost_mono (P : Policy m S A) (i : Fin m) (s : S) :
    Monotone (fun n => P.cost i n s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero =>
    rw [Policy.cost, Policy.cost]
    split
    · simp only [Policy.cost, Law.const, add_zero, zero_le_one]
    · exact le_rfl
  | succ n ih =>
    by_cases e : P.halt s = none
    · simp only [Policy.cost, e, ite_true]
      exact add_le_add_right ((P.law s i).mono fun a => ih _) _
    · simp [Policy.cost, e]

theorem Policy.mean_limit (P : Policy m S A) {B : ℝ} {s : S}
    (hb : P.Budget s B) (i : Fin m) :
    Tendsto (fun n => P.cost i n s) atTop (𝓝 (⨆ n, P.cost i n s)) ∧
    (⨆ n, P.cost i n s) ≤ B := by
  have h : BddAbove (Set.range (fun n => P.cost i n s)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact hb i n
  exact ⟨tendsto_atTop_ciSup (P.cost_mono i s) h, ciSup_le (hb i)⟩

/-- An explicit integer split of the tail sum. -/
theorem split_budget {x v ρ : ℝ} (hx : 4 ≤ x) (hv : v ≤ x^2)
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ k : ℕ, (k : ℝ) + (ρ^k / (1-ρ)) * v ≤ 4 * Real.log x / (1-ρ) := by
  have hd := sub_pos.mpr hρ'
  have hx' : 0 < x := by linarith
  have h1 : 1 ≤ Real.log x := by
    have t := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at t
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
      (show (2:ℝ)^2 ≤ x by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  let k := ⌈2 * Real.log x / (1-ρ)⌉₊
  have lo : 2 * Real.log x ≤ (k : ℝ) * (1-ρ) := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hi : (k : ℝ) * (1-ρ) < 2 * Real.log x + 1 * (1-ρ) := by
    have b : (k : ℝ) < 2 * Real.log x / (1-ρ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) hd.le)
    have c := mul_lt_mul_of_pos_right b hd
    rwa [add_mul, div_mul_cancel₀ _ hd.ne'] at c
  have small : ρ^k * x^2 ≤ 1 := by
    apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_one]
    norm_num
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hρ) (Nat.cast_nonneg (α := ℝ) k)]
  have g := (mul_le_mul_of_nonneg_left hv (pow_nonneg hρ.le k)).trans small
  refine ⟨k, ?_⟩
  rw [le_div_iff₀ hd, add_mul, mul_right_comm (ρ ^ k / (1 - ρ)), div_mul_cancel₀ _ hd.ne']
  linarith

def router (C : BSC) (code : Fin m → Mask d) (α : ℝ) :=
  wald (experiment C code) (rivals m / α)

theorem parity_good (C : BSC) (code : Fin m → Mask d) (hc : Function.Injective code)
    {α : ℝ} (hm : 2 ≤ m) (ha : 0 < α) :
    (router C code α).Good (start m) α := by
  intro i
  have hr : 0 < rivals m := by unfold rivals; exact_mod_cast (by omega : 0 < m-1)
  have z := sure_stop (experiment C code) (div_pos hr ha).le C.rho_pos.le C.rho_lt
    (parity_overlap C code hc) (start m) i
  unfold router
  linarith [parity_wald_error_le_alpha (experiment C code) hm ha i]

theorem clipped_budget (C : BSC) (code : Fin m → Mask d) (hc : Function.Injective code)
    {α : ℝ} (hm : 2 ≤ m) (ha : 0 < α) (ha' : α ≤ 1/4) :
    (router C code α).Budget (start m) (64 * Real.log (m / α) / min C.D 1) := by
  intro i n
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hr : 0 < rivals m := by unfold rivals; exact_mod_cast (by omega : 0 < m-1)
  have hx : 4 ≤ (m:ℝ) / α := by rw [le_div_iff₀ ha]; linarith
  have hy : rivals m ≤ (m:ℝ) / α := by
    rw [rivals_eq m hm]
    apply le_trans (by linarith : (m:ℝ)-1 ≤ m)
    rw [le_div_iff₀ ha]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hv : potential (rivals m / α) (start m) i ≤ ((m:ℝ) / α)^2 := by
    rw [initial_potential, sq]
    apply mul_le_mul hy _ (Real.sqrt_nonneg _) (by positivity)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h := div_le_div_of_nonneg_right
      (show rivals m ≤ m by rw [rivals_eq m hm]; linarith) ha.le
    exact h.trans (by nlinarith)
  obtain ⟨k,hk⟩ := split_budget hx hv C.rho_pos C.rho_lt
  apply ((cost_envelope (experiment C code) (div_pos hr ha).le C.rho_pos.le C.rho_lt
    (parity_overlap C code hc) i n k (start m)).trans hk).trans
  rw [div_le_div_iff₀ (sub_pos.mpr C.rho_lt) (lt_min C.D_pos zero_lt_one)]
  have hu := Real.log_nonneg (show 1 ≤ (m:ℝ) / α by linarith)
  linarith [mul_le_mul_of_nonneg_left C.clipped_rate hu]

/-- All horizons, and hence the unbounded mean. D is in nats per
separating binary answer. Clipping is unnecessary when D ≤ 1. -/
theorem noisy_mway_expected_probes_upper (C : BSC) (code : Fin m → Mask d)
    (hc : Function.Injective code) {α : ℝ} (hm : 2 ≤ m) (ha : 0 < α)
    (ha' : α ≤ 1/4) (hd : C.D ≤ 1) (i : Fin m) :
    (⨆ n, (router C code α).cost i n (start m)) ≤ 64 * Real.log (m / α) / C.D := by
  have h := clipped_budget C code hc hm ha ha'
  rw [min_eq_left hd] at h
  exact (Policy.mean_limit _ h i).2

/-! ### Minimax over adaptive binary questions -/

/-- A common start state, any state space, finite public randomizer and
history-dependent binary menu. All replies are charged, including repeats. -/
def feasible (C : BSC) (m : ℕ) (α : ℝ) : Set ℝ :=
  {B | ∃ (X U : Type) (_inst : Fintype U) (s : X) (stop : X → Option (Fin m))
    (coins : X → Law U) (menu : X → Fin m → U → Bool) (step : X → U × Bool → X),
    (C.adaptive stop coins menu step).Good s α ∧
    (C.adaptive stop coins menu step).Budget s B}

def minimax (C : BSC) (m : ℕ) (α : ℝ) := sInf (feasible C m α)

theorem code_exists (hm : m ≤ 2^d) :
    ∃ code : Fin m → Mask d, Function.Injective code := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Mask d) by
      simpa only [Mask, Fintype.card_fun, ZMod.card, Fintype.card_fin] using hm)
  exact ⟨f, f.injective⟩

theorem parity_feasible (C : BSC) {α : ℝ} (hm : 2 ≤ m) (ha : 0 < α)
    (ha' : α ≤ 1/4) : 64 * Real.log (m / α) / min C.D 1 ∈ feasible C m α := by
  obtain ⟨code,hc⟩ := code_exists (m := m) (d := m) Nat.lt_two_pow_self.le
  exact ⟨Weights m, Mask m, inferInstance, start m, decideLead (rivals m / α),
    fun _ => uniform (Mask m), fun _ i => parity (code i), update (experiment C code),
    parity_good C code hc hm ha, clipped_budget C code hc hm ha ha'⟩

theorem minimax_sandwich (C : BSC) {α : ℝ} (hm : 2 ≤ m) (ha : 0 < α)
    (ha' : α ≤ 1/4) : Real.log (m / α) / (6 * C.D) ≤ minimax C m α ∧
      minimax C m α ≤ 64 * Real.log (m / α) / min C.D 1 := by
  have h := parity_feasible C hm ha ha'
  have lower : ∀ B ∈ feasible C m α, Real.log (m / α) / (6 * C.D) ≤ B := by
    rintro B ⟨X,U,inst,s,stop,coins,menu,step,hg,hb⟩
    exact change_of_measure_noisy_lower_bound _ hm ha ha' C.D_pos
      (C.adaptive_kl stop coins menu step) hg hb
  exact ⟨le_csInf ⟨_,h⟩ lower, csInf_le ⟨_,lower⟩ h⟩

theorem matching_rate (C : BSC) {α : ℝ} (hm : 2 ≤ m) (ha : 0 < α)
    (ha' : α ≤ 1/4) (hd : C.D ≤ 1) :
    Real.log (m / α) / (6 * C.D) ≤ minimax C m α ∧
      minimax C m α ≤ 64 * Real.log (m / α) / C.D := by
  simpa only [min_eq_left hd] using minimax_sandwich C hm ha ha'

/-! ### Integer implementation of stopped evidence -/

/-- A prefix in newest-first order. Test after each update, including the last. -/
def replay : List A → Weights m
  | [] => start m
  | a :: xs => update L (replay xs) a

def score (u : Mask d) : List (Mask d × Bool) → ℕ
  | [] => 0
  | (a,y) :: xs => score u xs + if parity u a = y then 1 else 0

def baseOdds (C : BSC) := C.q / C.e

theorem score_likelihood (C : BSC) (code : Fin m → Mask d)
    (xs : List (Mask d × Bool)) (i : Fin m) :
    (replay (experiment C code) xs).w i =
    ((Fintype.card (Mask d) : ℝ)⁻¹ * C.e)^xs.length *
      baseOdds C ^ score (code i) xs := by
  induction xs with
  | nil => simp [replay, start, score]
  | cons a xs ih =>
    obtain ⟨a,y⟩ := a
    rw [replay]
    simp only [update, ih, List.length_cons, score, pow_add, pow_succ]
    change _ * ((Fintype.card (Mask d) : ℝ)⁻¹ * C.bit (parity (code i) a) y) = _
    have b : C.bit (parity (code i) a) y =
        C.e * baseOdds C ^ (if parity (code i) a = y then 1 else 0 : ℕ) := by
      unfold BSC.bit baseOdds
      split
      · rw [pow_one, mul_div_cancel₀ _ C.pos.ne']
      · rw [pow_zero, mul_one]
    rw [b]
    ring

theorem exact_odds (C : BSC) (code : Fin m → Mask d)
    (xs : List (Mask d × Bool)) (i j : Fin m) :
    ratio (replay (experiment C code) xs) i j =
      baseOdds C ^ score (code j) xs / baseOdds C ^ score (code i) xs := by
  have h : 0 < (Fintype.card (Mask d) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp := C.pos
  rw [ratio, score_likelihood, score_likelihood, mul_div_mul_left _ _ (by positivity)]

theorem stopped_llr (C : BSC) (code : Fin m → Mask d)
    (xs : List (Mask d × Bool)) (i j : Fin m) :
    Real.log (ratio (replay (experiment C code) xs) i j) =
      ((score (code j) xs : ℝ) - score (code i) xs) * Real.log (baseOdds C) := by
  have h : 0 < baseOdds C := div_pos C.q_pos C.pos
  rw [exact_odds, Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, sub_mul]

theorem gap_iff {r H : ℝ} {g a b : ℕ} (hr : 1 < r) (hg : 0 < g)
    (lo : r^(g-1) < H) (hi : H ≤ r^g) :
    H ≤ r^a / r^b ↔ b + g ≤ a := by
  have h : 0 < r := by linarith
  rw [le_div_iff₀ (by positivity)]
  constructor
  · intro he
    by_contra hn
    have u := pow_le_pow_right₀ hr.le (show a ≤ g-1+b by omega)
    rw [pow_add] at u
    exact (not_lt_of_ge (he.trans u)) (mul_lt_mul_of_pos_right lo (by positivity))
  · intro he
    apply (mul_le_mul_of_nonneg_right hi (pow_nonneg h.le b)).trans
    rw [← pow_add, add_comm]
    exact pow_le_pow_right₀ hr.le he

theorem score_stop_iff (C : BSC) (code : Fin m → Mask d)
    (xs : List (Mask d × Bool)) (i : Fin m) {H : ℝ} {g : ℕ} (hg : 0 < g)
    (lo : baseOdds C ^ (g-1) < H) (hi : H ≤ baseOdds C ^ g) :
    Leads H (replay (experiment C code) xs) i ↔
      ∀ j, j ≠ i → score (code j) xs + g ≤ score (code i) xs := by
  have hr : 1 < baseOdds C := (one_lt_div C.pos).mpr C.q_gt
  simp only [Leads, exact_odds, gap_iff hr hg lo hi]

/-- Stable ID enumeration precedes parity coding. Rebuild the mask questions
after a deletion. This statement does not permute observation times. -/
def live (k : ℕ) (rows kills : List ℕ) :=
  (List.range k).filter fun i => rows.contains i && !(kills.contains i)

theorem order_invariance (k : ℕ) {p p' z z' : List ℕ} (h : p.Perm p') (e : z.Perm z') :
    live k p z = live k p' z' := by
  unfold live
  apply congrArg (fun f => (List.range k).filter f)
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [h.mem_iff, e.mem_iff]

theorem hot_eq_cold (k : ℕ) (p z : List ℕ) :
    (live k p []).filter (fun i => !(z.contains i)) =
      live k (p.filter (fun i => !(z.contains i))) [] := by
  unfold live
  rw [List.filter_filter]
  apply congrArg (fun f => (List.range k).filter f)
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [and_comm]

/-! ### Countermodels and realizations -/

theorem twins_obstruction (P : Policy m S A) (s : S) (i j : Fin m)
    (h : j ≠ i) (aliasing : ∀ v, P.law v i = P.law v j) {α : ℝ} (ha : α < 1/2) :
    ¬ P.Good s α := by
  have eq (n : ℕ) (v : S) : P.hit i j n v = P.hit j j n v := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih => simp only [Policy.hit, aliasing, ih]
  have he : P.result i j s = P.result j j s := by
    unfold Policy.result
    simp only [eq]
  have t := ge_of_tendsto (P.pending_limit i s)
    (Eventually.of_forall fun n => P.pending_nonneg i n s)
  rw [← P.error_add_result i s] at t
  have b : P.result i j s ≤ P.error i s :=
    single_le_sum (f := fun k => P.result i k s)
      (fun k _ => ge_of_tendsto (P.hit_limit i k s)
        (Eventually.of_forall fun n => P.hit_nonneg i k n s))
      (mem_erase.mpr ⟨h,mem_univ j⟩)
  intro hg
  linarith [hg i, hg j]

def quarter : BSC := ⟨1/4, by norm_num, by norm_num⟩
def third : BSC := ⟨1/3, by norm_num, by norm_num⟩

/-- Repeating mask 01 aliases binary labels 00 and 10 for every history. -/
def binary (m d : ℕ) (i : Fin m) (k : Fin d) : ZMod 2 := ↑((i.val / 2^k.val) % 2)

theorem frozen_mask_countermodel (stop : S → Option (Fin 3))
    (step : S → Unit × Bool → S) (s : S) :
    ¬ (quarter.adaptive stop (fun _ => uniform Unit)
      (fun _ i _ => parity (binary 3 2 i) (Pi.single 0 1)) step).Good s (1/20) := by
  apply twins_obstruction _ s 0 2 (by decide) _ (by norm_num)
  intro v
  have e : parity (binary 3 2 0) (Pi.single 0 1) =
      parity (binary 3 2 2) (Pi.single 0 1) := by decide
  simp only [BSC.adaptive, e]

theorem three_way_witness :
    Function.Injective (binary 3 2) ∧ baseOdds quarter ^ (4-1 : ℕ) < rivals 3 / (1/20) ∧
    rivals 3 / (1/20) ≤ baseOdds quarter ^ 4 ∧
    (router quarter (binary 3 2) (1/20)).Good (start 3) (1/20) ∧
    (router quarter (binary 3 2) (1/20)).Budget (start 3)
      (64 * Real.log ((3:ℝ) / (1/20)) / quarter.D) := by
  have hc : Function.Injective (binary 3 2) := by unfold Function.Injective; decide
  have hd : quarter.D ≤ 1 := by
    norm_num [BSC.D, quarter, BSC.q]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  refine ⟨hc, ?_, ?_, parity_good quarter _ hc (by decide) (by norm_num), ?_⟩
  · norm_num [baseOdds, quarter, BSC.q, rivals]
  · norm_num [baseOdds, quarter, BSC.q, rivals]
  · simpa only [min_eq_left hd, Nat.cast_ofNat] using
      clipped_budget quarter _ hc (α := 1/20) (by decide) (by norm_num) (by norm_num)

theorem five_way_witness :
    Function.Injective (binary 5 3) ∧ baseOdds third ^ (5-1 : ℕ) < rivals 5 / (1/8) ∧
    rivals 5 / (1/8) = baseOdds third ^ 5 ∧
    (router third (binary 5 3) (1/8)).Good (start 5) (1/8) ∧
    (router third (binary 5 3) (1/8)).Budget (start 5)
      (64 * Real.log ((5:ℝ) / (1/8)) / third.D) := by
  have hc : Function.Injective (binary 5 3) := by unfold Function.Injective; decide
  have hd : third.D ≤ 1 := by
    norm_num [BSC.D, third, BSC.q]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨hc, ?_, ?_, parity_good third _ hc (by decide) (by norm_num), ?_⟩
  · norm_num [baseOdds, third, BSC.q, rivals]
  · norm_num [baseOdds, third, BSC.q, rivals]
  · simpa only [min_eq_left hd, Nat.cast_ofNat] using
      clipped_budget third _ hc (α := 1/8) (by decide) (by norm_num) (by norm_num)

/-- In this common-start model a successful policy must buy the first bit. -/
theorem first_bit_floor (P : Policy m S A) {s : S} {α B : ℝ} (hm : 2 ≤ m)
    (ha : α < 1) (hg : P.Good s α) (hb : P.Budget s B) : 1 ≤ B := by
  have e : P.halt s = none := by
    cases he : P.halt s with
    | none => rfl
    | some j =>
      obtain ⟨i,_,hne⟩ := exists_mem_ne (s := univ)
        (by rw [card_univ, Fintype.card_fin]; omega) j
      have z (n : ℕ) : P.hit i i n s = 0 := by
        cases n <;> simp [Policy.hit, he, Ne.symm hne]
      have u := P.hit_limit i i s
      simp only [z] at u
      have v := tendsto_nhds_unique u (tendsto_const_nhds (x := (0:ℝ)))
      linarith [hg i]
  have h := hb ⟨0, by omega⟩ 1
  simpa [Policy.cost, e, Law.const] using h

theorem large_divergence (x : ℝ) (hx : 0 ≤ x) : ∃ C : BSC, x < C.D := by
  let r := Real.exp (2*x + 4)
  have hr : 3 < r := by
    unfold r
    linarith [Real.add_one_le_exp (2*x + 4)]
  have hp : 0 < 1 / (1+r) := by positivity
  have hq : 1 / (1+r) < 1/4 := by rw [div_lt_iff₀ (by linarith)]; linarith
  let C : BSC := ⟨1 / (1+r), hp, by linarith⟩
  have eq : C.q / C.e = r := by
    change (1 - 1 / (1+r)) / (1 / (1+r)) = r
    have : 0 < 1 + r := by linarith
    field_simp; ring
  have hd : 1/2 < C.q - C.e := by
    change 1/2 < 1 - 1/(1+r) - 1/(1+r)
    linarith
  refine ⟨C, ?_⟩
  rw [BSC.D, eq, show Real.log r = 2*x + 4 from Real.log_exp _]
  nlinarith

/-- At fixed m = 2 and α = 1/4 no channel-independent constant works
with a bare D denominator across the full open BSC family. -/
theorem unclipped_obstruction (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : BSC, K * Real.log 8 / C.D < minimax C 2 (1/4) := by
  obtain ⟨C,h⟩ := large_divergence (K * Real.log 8)
    (mul_nonneg hK (Real.log_nonneg (by norm_num)))
  refine ⟨C, lt_of_lt_of_le ((div_lt_one C.D_pos).mpr h) ?_⟩
  apply le_csInf
  · exact ⟨_, parity_feasible C (m := 2) (α := 1/4) (by decide) (by norm_num) le_rfl⟩
  · rintro B ⟨X,U,inst,s,stop,coins,menu,step,hg,hb⟩
    exact first_bit_floor _ (by decide) (by norm_num) hg hb

/-- The integer gap decides exactly the outcome of the abstract selector. -/
theorem release_iff (C : BSC) (code : Fin m → Mask d)
    (xs : List (Mask d × Bool)) (i : Fin m) {H : ℝ} {g : ℕ} (hg : 0 < g)
    (lo : baseOdds C ^ (g-1) < H) (hi : H ≤ baseOdds C ^ g) :
    (wald (experiment C code) H).halt (replay (experiment C code) xs) = some i ↔
      ∀ j, j ≠ i → score (code j) xs + g ≤ score (code i) xs := by
  rw [← score_stop_iff C code xs i hg lo hi]
  constructor
  · exact released
  · intro h
    have hr : 1 < baseOdds C := (one_lt_div C.pos).mpr C.q_gt
    have hh : 1 < H := (one_le_pow₀ hr.le).trans_lt lo
    have ex : ∃ j, Leads H (replay (experiment C code) xs) j := ⟨i,h⟩
    change decideLead H (replay (experiment C code) xs) = some i
    unfold decideLead
    split
    · rename_i hw
      exact congrArg some (unique_lead hh hw.choose_spec h)
    · contradiction

theorem Policy.cost_increment (P : Policy m S A) (i : Fin m) (n : ℕ) (s : S) :
    P.cost i (n+1) s = P.cost i n s + P.pending i n s := by
  induction n generalizing s with
  | zero =>
    cases e : P.halt s <;> simp [Policy.cost, Policy.pending, Policy.hit, e, Law.const]
  | succ n ih =>
    cases e : P.halt s with
    | some j => simp [Policy.cost, Policy.pending, Policy.hit, e]
    | none =>
      rw [P.pending_step i n e, Policy.cost, Policy.cost, ite_eq_left e, ite_eq_left e]
      simp only [ih, Law.add, add_assoc]

theorem Policy.cost_tail_sum (P : Policy m S A) (i : Fin m) (n : ℕ) (s : S) :
    P.cost i n s = ∑ k ∈ range n, P.pending i k s := by
  induction n with
  | zero => simp [Policy.cost]
  | succ n ih => rw [Policy.cost_increment, ih, sum_range_succ]

end V7M22

#print axioms V7M22.Law.mono
#print axioms V7M22.Law.const
#print axioms V7M22.Law.scale
#print axioms V7M22.Law.add
#print axioms V7M22.Law.swapSum
#print axioms V7M22.Law.tilt
#print axioms V7M22.Policy.hit_nonneg
#print axioms V7M22.Policy.hit_mono
#print axioms V7M22.Policy.pending_step
#print axioms V7M22.Policy.pending_nonneg
#print axioms V7M22.Policy.hit_limit
#print axioms V7M22.Policy.pending_limit
#print axioms V7M22.Policy.error_add_result
#print axioms V7M22.Policy.cut_tilt
#print axioms V7M22.Policy.stopped_tilt
#print axioms V7M22.rivals_eq
#print axioms V7M22.rivals_card
#print axioms V7M22.odds_logs
#print axioms V7M22.rare_rival
#print axioms V7M22.change_of_measure_noisy_lower_bound
#print axioms V7M22.BSC.q_gt
#print axioms V7M22.BSC.q_pos
#print axioms V7M22.BSC.D_pos
#print axioms V7M22.BSC.rho_pos
#print axioms V7M22.BSC.clipped_rate
#print axioms V7M22.BSC.rho_lt
#print axioms V7M22.BSC.bit_pos
#print axioms V7M22.BSC.bit_mass
#print axioms V7M22.BSC.bit_kl
#print axioms V7M22.BSC.bit_affinity
#print axioms V7M22.BSC.joint_kl
#print axioms V7M22.BSC.adaptive_kl
#print axioms V7M22.dot_toggle
#print axioms V7M22.parity_bisects
#print axioms V7M22.joint_overlap
#print axioms V7M22.parity_overlap
#print axioms V7M22.ratio_pos
#print axioms V7M22.released
#print axioms V7M22.unique_lead
#print axioms V7M22.ratio_step
#print axioms V7M22.stopped_odds
#print axioms V7M22.hit_charge
#print axioms V7M22.parity_wald_error_le_alpha
#print axioms V7M22.potential_nonneg
#print axioms V7M22.open_potential
#print axioms V7M22.half_moment
#print axioms V7M22.contraction
#print axioms V7M22.initial_potential
#print axioms V7M22.pending_tail
#print axioms V7M22.sure_stop
#print axioms V7M22.cost_envelope
#print axioms V7M22.Policy.cost_mono
#print axioms V7M22.Policy.mean_limit
#print axioms V7M22.split_budget
#print axioms V7M22.parity_good
#print axioms V7M22.clipped_budget
#print axioms V7M22.noisy_mway_expected_probes_upper
#print axioms V7M22.code_exists
#print axioms V7M22.parity_feasible
#print axioms V7M22.minimax_sandwich
#print axioms V7M22.matching_rate
#print axioms V7M22.score_likelihood
#print axioms V7M22.exact_odds
#print axioms V7M22.stopped_llr
#print axioms V7M22.gap_iff
#print axioms V7M22.score_stop_iff
#print axioms V7M22.order_invariance
#print axioms V7M22.hot_eq_cold
#print axioms V7M22.twins_obstruction
#print axioms V7M22.frozen_mask_countermodel
#print axioms V7M22.three_way_witness
#print axioms V7M22.five_way_witness
#print axioms V7M22.first_bit_floor
#print axioms V7M22.large_divergence
#print axioms V7M22.unclipped_obstruction
#print axioms V7M22.release_iff
#print axioms V7M22.Policy.cost_increment
#print axioms V7M22.Policy.cost_tail_sum
