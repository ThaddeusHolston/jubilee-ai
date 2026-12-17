import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
namespace V6M26
open Finset
open scoped RealInnerProductSpace

/- Integer features are already quantized. The extra coordinate is S for a
   fitted bias or zero for a padded uncentered model. Repeated rows have
   distinct indices. The tenant-local selector supplies at most K indices. -/
section Integers
variable {I J C : Type} [Fintype I] [Fintype J] [Fintype C] [DecidableEq C]

def energy (q : I → ℤ) : ℕ := ∑ i, (q i).natAbs ^ 2
def den (R n : ℕ) : ℕ := max R ((n - 1).sqrt + 1)

def trunc (R m : ℕ) (x : ℤ) : ℤ :=
  let t : ℤ := ↑(x.natAbs * R / m)
  if x < 0 then -t else t

def aug (R b : ℕ) (q : I → ℤ) : Option I → ℤ
  | none => b
  | some i => trunc R (den R (energy q)) (q i)

theorem den_minimal (R n m : ℕ) :
    den R n ≤ m ↔ R ≤ m ∧ 0 < m ∧ n ≤ m^2 := by
  unfold den
  rw [max_le_iff, Nat.succ_le_iff, Nat.sqrt_lt, ← pow_two]
  by_cases h : m = 0
  · simp [h]
  · have : 0 < m^2 := by positivity
    omega

theorem signed_aug_cap (q : I → ℤ) (R b : ℕ) :
    ∑ i, (aug R b q i)^2 ≤ (R : ℤ)^2 + (b : ℤ)^2 := by
  let m := den R (energy q)
  obtain ⟨_,hm,hn⟩ := (den_minimal R (energy q) m).mp le_rfl
  have bound : ∑ i, ((q i).natAbs * R / m)^2 ≤ R^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
    rw [mul_sum]
    calc
      _ ≤ ∑ i, (q i).natAbs ^ 2 * R^2 := by
        apply sum_le_sum
        intro i _
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left (Nat.mul_div_le _ _) _
      _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ hn
  have eq (i : I) : (aug R b q (some i))^2 = (↑((q i).natAbs * R / m) : ℤ)^2 := by
    simp only [aug, trunc, m]
    split <;> ring
  rw [Fintype.sum_option, add_comm]
  simp only [eq]
  exact add_le_add_left (by exact_mod_cast bound) _

def gram (z : J → I → ℤ) (i k : I) := ∑ j, z j i * z j k
def moment (z : J → I → ℤ) (y : J → C) (i : I) (c : C) :=
  ∑ j, if y j = c then z j i else 0
def counts (y : J → C) (c : C) : ℤ := ∑ j, if y j = c then 1 else 0
abbrev Block (I C : Type) := (I → I → ℤ) × (I → C → ℤ) × (C → ℤ) × ℤ
def block (z : J → I → ℤ) (y : J → C) : Block I C :=
  (gram z, moment z y, counts y, Fintype.card J)

theorem count_and_bias (q : J → I → ℤ) (y : J → C) (R b : ℕ) :
    let z := fun j => aug R b (q j)
    (∑ c, counts y c) = Fintype.card J ∧
    (∀ c, moment z y none c = b * counts y c) ∧
    (∀ i, gram z i none = b * ∑ c, moment z y i c) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold counts
    rw [sum_comm]
    simp
  · intro c
    unfold counts moment
    rw [mul_sum]
    simp only [aug, mul_ite, mul_one, mul_zero]
  · intro i
    unfold gram moment
    rw [sum_comm (γ := C)]
    simp [aug, mul_sum, mul_comm]

theorem trace_moment_caps (z : J → I → ℤ) (y : J → C) {P : ℤ} {K : ℕ}
    (hp : 0 ≤ P) (hk : Fintype.card J ≤ K) (hz : ∀ j, ∑ i, z j i ^ 2 ≤ P) :
    (∑ i, gram z i i) ≤ K * P ∧
    (∑ i, ∑ c, moment z y i c ^ 2) ≤ (K : ℤ)^2 * P := by
  have hn : (Fintype.card J : ℤ) ≤ K := by exact_mod_cast hk
  have h : ∑ i, ∑ j, z j i ^ 2 ≤ (K : ℤ) * P := by
    rw [sum_comm]
    exact (sum_le_sum (fun j _ => hz j)).trans (by
      simpa using mul_le_mul_of_nonneg_right hn hp)
  refine ⟨by simpa only [gram, pow_two] using h, ?_⟩
  calc
    _ ≤ ∑ i, ∑ c, (K : ℤ) * ∑ j, (if y j = c then z j i else 0)^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun c _ => ?_
      have w := sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1:ℤ))
        (fun j => if y j = c then z j i else 0)
      simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at w
      exact w.trans (mul_le_mul_of_nonneg_right hn (sum_nonneg fun _ _ => sq_nonneg _))
    _ = K * ∑ i, ∑ j, z j i ^ 2 := by
      simp only [← mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp [ite_pow]
    _ ≤ _ := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)

theorem clipped_block_caps (q : J → I → ℤ) (y : J → C) (R b K : ℕ)
    (hk : Fintype.card J ≤ K) :
    let z := fun j => aug R b (q j)
    let P := (R : ℤ)^2 + (b : ℤ)^2
    (∑ i, gram z i i) ≤ K * P ∧
    (∑ i, ∑ c, moment z y i c ^ 2) ≤ (K : ℤ)^2 * P :=
  trace_moment_caps _ y (by positivity) hk (fun j => signed_aug_cap (q j) R b)

/-- Attain both caps with two identical negative rows. Dropping the row
    limit or the bias term violates the same advertised bounds. -/
def demo (n : ℕ) := fun _ : Fin n => aug 3 4 (fun _ : Unit => (-9 : ℤ))

theorem caps_attained_and_broken :
    let y := fun _ : Fin 2 => true
    (∑ i, gram (demo 2) i i) = 50 ∧
    (∑ i, ∑ c, moment (demo 2) y i c ^ 2) = 100 ∧
    moment (demo 2) y (some ()) true = -6 ∧
    gram (demo 2) none (some ()) = -24 ∧
    50 < (∑ i, gram (demo 3) i i) ∧ 2*3^2 < (∑ i, gram (demo 2) i i) := by
  have hs : Nat.sqrt 80 = 8 := by
    have h := Nat.sqrt_lt.mpr (show 80 < 9 * 9 by decide)
    have g := Nat.le_sqrt.mpr (show 8 * 8 ≤ 80 by decide)
    omega
  norm_num [Fintype.sum_option, gram, moment, demo, aug, trunc, den, energy,
    Fin.sum_univ_succ, Fintype.sum_bool, hs]

end Integers

/- A dependent epoch product permits different widths. The immutable table
   is a mathematical input, never part of the serialized serving state.
   Hot transitions read only currently live blocks. -/
section Epochs
variable {T E : Type} [DecidableEq T] {D : E → Type} {C : Type}
abbrev Stack (D : E → Type) (C : Type) :=
  (e : E) → Block (D e) C × Block (Option (D e)) C
abbrev View (T : Type) (D : E → Type) (C : Type) := Finset T × Stack D C

variable (pub : Stack D C) (tab : T → Stack D C)

def cold (s : Finset T) : View T D C := (s, pub + ∑ t ∈ s, tab t)

def dropOne (v : View T D C) (t : T) : View T D C :=
  if t ∈ v.1 then (v.1.erase t, v.2 - tab t) else v

def insertOne (v : View T D C) (t : T) : View T D C :=
  if t ∈ v.1 then v else (insert t v.1, v.2 + tab t)

theorem enroll_orders (s : Finset T) (xs : List T) :
    xs.foldl (insertOne tab) (cold pub tab s) = cold pub tab (s ∪ xs.toFinset) := by
  induction xs generalizing s with
  | nil => simp
  | cons t xs ih =>
    have step : insertOne tab (cold pub tab s) t = cold pub tab (insert t s) := by
      by_cases ht : t ∈ s
      · simp [insertOne, cold, ht, insert_eq_of_mem ht]
      · simp only [insertOne, cold, ht, ↓reduceIte, sum_insert ht, Prod.mk.injEq,
          true_and]
        abel
    rw [List.foldl_cons, step, ih]
    congr 1
    ext i
    simp

theorem subtraction_iff (s : Finset T) (t : T) (ht : t ∈ s) (delta : Stack D C) :
    (cold pub tab s).2 - delta = (cold pub tab (s.erase t)).2 ↔ delta = tab t := by
  simp only [cold]
  rw [← add_sum_erase s tab ht]
  constructor
  · intro h
    rw [sub_eq_iff_eq_add] at h
    exact add_left_cancel (a := pub + ∑ x ∈ s.erase t, tab x) (by rw [← h]; abel)
  · intro h
    rw [h]
    abel

theorem erase_all_epochs (s : Finset T) (xs : List T) :
    xs.foldl (dropOne tab) (cold pub tab s) = cold pub tab (s \ xs.toFinset) := by
  induction xs generalizing s with
  | nil => simp
  | cons t xs ih =>
    have step : dropOne tab (cold pub tab s) t = cold pub tab (s.erase t) := by
      by_cases ht : t ∈ s
      · have h := (subtraction_iff pub tab s t ht (tab t)).mpr rfl
        unfold dropOne
        rw [ite_eq_left (show t ∈ (cold pub tab s).1 from ht), h]
        rfl
      · simp [dropOne, cold, ht]
    rw [List.foldl_cons, step, ih]
    congr 1
    ext i
    simp
    tauto

theorem order_bytes {B : Type} (encode : View T D C → B) (s : Finset T)
    {xs ys : List T} (p : xs.Perm ys) :
    encode (xs.foldl (dropOne tab) (cold pub tab s)) =
      encode (cold pub tab (s \ ys.toFinset)) := by
  have h : xs.toFinset = ys.toFinset := by ext i; simpa using p.mem_iff (a := i)
  rw [erase_all_epochs, h]

/-- Restricting the stack commutes with revocation. This also reads in
    reverse for a new epoch built on exactly the surviving IDs. -/
def restrictView {F : Type} (f : F → E) (v : View T D C) : View T (D ∘ f) C :=
  (v.1, fun e => v.2 (f e))

theorem rollback_commutes {F : Type} (f : F → E) (s : Finset T) (xs : List T) :
    restrictView f (xs.foldl (dropOne tab) (cold pub tab s)) =
      xs.foldl (dropOne (D := D ∘ f) (fun t e => tab t (f e)))
        (cold (D := D ∘ f) (fun e => pub (f e)) (fun t e => tab t (f e)) s) := by
  rw [erase_all_epochs, erase_all_epochs]
  simp only [restrictView, cold, Prod.mk.injEq, true_and]
  funext e
  simp only [Pi.add_apply]
  rw [Finset.sum_apply, Finset.sum_apply]

end Epochs

/- Directional derivative g u x is taken at u towards x. Opt is the
   normal-cone condition for the closed ball. No interior assumption. -/
section Ridge
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def Opt (B : ℝ) (g : E → E → ℝ) (u : E) :=
  ‖u‖ ≤ B ∧ ∀ x, ‖x‖ ≤ B → 0 ≤ g u x

def FloorAt (a : ℝ) (g : E → E → ℝ) :=
  ∀ u v, a * ‖v-u‖^2 ≤ -(g u v + g v u)

def Along (f : E → ℝ) (g : E → E → ℝ) :=
  ∀ w x, ∃ c : ℝ, ∀ t : ℝ, f (w + t • (x-w)) = f w + t*g w x + t^2*c

def Minimum (B : ℝ) (f : E → ℝ) (u : E) :=
  ‖u‖ ≤ B ∧ ∀ x, ‖x‖ ≤ B → f u ≤ f x

theorem opt_iff_minimum {B : ℝ} {f : E → ℝ} {g : E → E → ℝ} {u : E}
    (line : Along f g) {a : ℝ} (ha : 0 ≤ a) (floorA : FloorAt a g) :
    Opt B g u ↔ Minimum B f u := by
  constructor
  · rintro ⟨hu,h⟩
    refine ⟨hu, fun x hx => ?_⟩
    obtain ⟨c,hc⟩ := line u x
    obtain ⟨d,hd⟩ := line x u
    have p := hc 1
    have q := hd 1
    have l := hc (1/2)
    have r := hd (1/2)
    have mid : u + (1/2:ℝ) • (x-u) = x + (1/2:ℝ) • (u-x) := by
      rw [smul_sub, smul_sub, ← sub_eq_zero]
      have ux : (1/2:ℝ) • u + (1/2:ℝ) • u = u := by rw [← add_smul]; norm_num
      have xx : (1/2:ℝ) • x + (1/2:ℝ) • x = x := by rw [← add_smul]; norm_num
      calc
        _ = (u - ((1/2:ℝ) • u + (1/2:ℝ) • u)) -
          (x - ((1/2:ℝ) • x + (1/2:ℝ) • x)) := by abel
        _ = 0 := by rw [ux,xx]; abel
    rw [mid] at l
    simp only [one_smul, add_sub_cancel] at p q
    linarith only [l,r,p,q,h x hx,floorA u x,mul_nonneg ha (sq_nonneg ‖x-u‖)]
  · rintro ⟨hu,h⟩
    refine ⟨hu, fun x hx => ?_⟩
    obtain ⟨c,hc⟩ := line u x
    by_contra! bad
    let t := min 1 (-g u x / (|c|+1))
    have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr bad) (by positivity))
    have small : t * (|c|+1) ≤ -g u x :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have seg : ‖u + t • (x-u)‖ ≤ B := by
      have eq : u + t • (x-u) = (1-t) • u + t • x := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [eq]
      refine (norm_add_le _ _).trans ?_
      have ho : 0 ≤ 1-t := sub_nonneg.mpr (min_le_left _ _)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ho, Real.norm_of_nonneg ht.le]
      nlinarith only [mul_le_mul_of_nonneg_left hu ho, mul_le_mul_of_nonneg_left hx ht.le]
    have m := h _ seg
    rw [hc] at m
    have neg : g u x + t*c < 0 := by
      linarith [mul_le_mul_of_nonneg_left (le_abs_self c) ht.le]
    nlinarith only [m, mul_neg_of_pos_of_neg ht neg]

def base (A : E →ₗ[ℝ] E) (b u x : E) := ⟪A u - b, x-u⟫
def quad (A : E →ₗ[ℝ] E) (b u : E) := ⟪A u, u⟫/2 - ⟪b,u⟫

theorem quadratic_along (A : E →ₗ[ℝ] E) (b : E)
    (symm : ∀ x y, ⟪A x,y⟫ = ⟪A y,x⟫) : Along (quad A b) (base A b) := by
  intro u x
  refine ⟨⟪A (x-u), x-u⟫/2, fun t => ?_⟩
  unfold quad base
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    inner_sub_left, symm (x-u) u]
  ring

theorem public_floor_iff (A : E →ₗ[ℝ] E) (b : E) (a : ℝ) :
    FloorAt a (base A b) ↔ ∀ d, a*‖d‖^2 ≤ ⟪A d,d⟫ := by
  have id (u v : E) : -(base A b u v + base A b v u) = ⟪A (v-u),v-u⟫ := by
    unfold base
    rw [map_sub, ← neg_sub v u, inner_neg_right]
    simp only [inner_sub_left]
    ring
  unfold FloorAt
  simp only [id]
  exact ⟨fun h d => by simpa using h 0 d, fun h u v => h (v-u)⟩

def plus (g : E → E → ℝ) (Z : E →ₗ[ℝ] F) (y : F) (w x : E) :=
  g w x + ⟪Z w - y, Z x - Z w⟫

theorem add_rows_along {f : E → ℝ} {g : E → E → ℝ} (h : Along f g)
    (Z : E →ₗ[ℝ] F) (y : F) :
    Along (fun w => f w + ‖Z w - y‖^2/2) (plus g Z y) := by
  intro w x
  obtain ⟨c,hc⟩ := h w x
  refine ⟨c + ‖Z x - Z w‖^2/2, fun t => ?_⟩
  have eq : Z (w + t • (x-w)) - y = Z w - y + t • (Z x - Z w) := by
    rw [map_add, map_smul, map_sub]; abel
  dsimp only
  rw [hc, eq, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  unfold plus
  ring

theorem floor_persists {a : ℝ} {g : E → E → ℝ} (h : FloorAt a g)
    (Z : E →ₗ[ℝ] F) (y : F) : FloorAt a (plus g Z y) := by
  intro u v
  have id : ⟪Z v-y,Z v-Z u⟫ - ⟪Z u-y,Z v-Z u⟫ = ‖Z v-Z u‖^2 := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right, real_inner_self_eq_norm_sq]
  unfold plus
  rw [← neg_sub (Z v) (Z u), inner_neg_right]
  linarith only [id, h u v, sq_nonneg ‖Z v-Z u‖]

theorem normal_cone_test {a B : ℝ} {g : E → E → ℝ} {Z : E →ₗ[ℝ] F}
    {y : F} {u v : E} (h : FloorAt a g) (hu : Opt B g u) (hv : Opt B (plus g Z y) v) :
    a*‖v-u‖^2 + ‖Z (v-u)‖^2 ≤ ⟪Z (v-u),y-Z u⟫ := by
  have p := hv.2 u hu.1
  unfold plus at p
  rw [← neg_sub (Z v) (Z u), inner_neg_right] at p
  rw [map_sub, ← real_inner_self_eq_norm_sq (Z v-Z u), real_inner_comm (y-Z u)]
  have eq : ⟪Z v-y,Z v-Z u⟫ + ⟪y-Z u,Z v-Z u⟫ = ⟪Z v-Z u,Z v-Z u⟫ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  linarith only [eq, p, hu.2 v hv.1, h u v]

def peak (a L : ℝ) := min L (Real.sqrt a)
def gain (a r : ℝ) := r / (a+r^2)
def limit (a B L H : ℝ) := min (2*B) (gain a (peak a L) * H)

/-- The unique maximizing directional leverage, including the turnover. -/
theorem peak_gain {a L r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hl : r ≤ L) :
    gain a r ≤ gain a (peak a L) ∧ (gain a r = gain a (peak a L) ↔ r = peak a L) := by
  have hp : 0 < a + (peak a L)^2 := by positivity
  have hd : 0 < a + r^2 := by positivity
  have hsq := Real.sq_sqrt ha.le
  have s := Real.sqrt_pos.mpr ha
  have id : r * (a + peak a L ^ 2) - peak a L * (a + r ^ 2) =
      (r - peak a L) * (a - r * peak a L) := by ring
  by_cases e : r = peak a L
  · rw [e]; simp
  have strict : (r - peak a L) * (a - r * peak a L) < 0 := by
    rcases lt_or_gt_of_ne e with l | l
    · have p : 0 < peak a L := hr.trans_lt l
      have b := min_le_right L (Real.sqrt a)
      have q : peak a L ^ 2 ≤ a := by
        exact (pow_le_pow_left₀ p.le b 2).trans_eq hsq
      exact mul_neg_of_neg_of_pos (sub_neg.mpr l)
        (sub_pos.mpr (by nlinarith only [q, mul_lt_mul_of_pos_right l p]))
    · have k : peak a L = Real.sqrt a := min_eq_right (by
        by_contra! bad
        rw [peak, min_eq_left bad.le] at l
        exact l.not_ge hl)
      rw [k] at l ⊢
      exact mul_neg_of_pos_of_neg (sub_pos.mpr l)
        (sub_neg.mpr (by nlinarith only [hsq, mul_lt_mul_of_pos_right l s]))
  have d : gain a r < gain a (peak a L) :=
    (div_lt_div_iff₀ hd hp).mpr (by linarith only [strict,id])
  exact ⟨d.le, iff_of_false d.ne e⟩

theorem normal_cone_displacement {a B L H : ℝ} {g : E → E → ℝ}
    {Z : E →ₗ[ℝ] F} {y : F} {u v : E} (ha : 0 < a) (hl : 0 ≤ L)
    (h : FloorAt a g) (hu : Opt B g u) (hv : Opt B (plus g Z y) v)
    (op : ∀ d, ‖Z d‖ ≤ L*‖d‖) (res : ‖y - Z u‖ ≤ H) :
    ‖v-u‖ ≤ limit a B L H := by
  have hH := (norm_nonneg _).trans res
  apply le_min
  · exact (norm_sub_le v u).trans (by linarith [hu.1,hv.1])
  have p := (normal_cone_test h hu hv).trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left res (norm_nonneg _)))
  rcases (norm_nonneg (v-u)).eq_or_lt with e | ht
  · rw [← e]
    unfold gain peak
    exact mul_nonneg (div_nonneg (le_min hl (Real.sqrt_nonneg _)) (by positivity)) hH
  let r := ‖Z (v-u)‖ / ‖v-u‖
  have r0 : 0 ≤ r := div_nonneg (norm_nonneg _) ht.le
  have rl : r ≤ L := (div_le_iff₀ ht).mpr (op _)
  have eq : ‖Z (v-u)‖ = r*‖v-u‖ := (div_mul_cancel₀ _ ht.ne').symm
  apply le_trans _ (mul_le_mul_of_nonneg_right (peak_gain ha r0 rl).1 hH)
  rw [gain, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ ht
  rw [eq] at p
  linarith only [p]

/-- Padded root solve. Slack pays for a nonzero multiplier at a rounded
    point just inside the ball. All right hand sides can be rational. -/
theorem root_allowance {a B mu η e : ℝ} {A : E →ₗ[ℝ] E} {b v u : E}
    (ha : 0 < a) (h : FloorAt a (base A b)) (hu : Opt B (base A b) u)
    (hv : ‖v‖ ≤ B) (hl : 0 ≤ mu) (err : ‖A v - b + mu • v‖ ≤ η)
    (he : 0 ≤ e) (he1 : η ≤ a*e)
    (he2 : η*e + mu*(B^2 - ‖v‖^2)/2 ≤ a*e^2) : ‖v-u‖ ≤ e := by
  have p := real_inner_le_norm (A v - b + mu • v) (v-u)
  have w := p.trans (mul_le_mul_of_nonneg_right err (norm_nonneg _))
  rw [inner_add_left, real_inner_smul_left, inner_sub_right v v u,
    real_inner_self_eq_norm_sq] at w
  have k := h u v
  have r := hu.2 v hv
  unfold base at k r
  rw [← neg_sub v u, inner_neg_right] at k
  have j : 2*⟪v,u⟫ ≤ ‖v‖^2 + B^2 := by
    nlinarith [real_inner_le_norm v u, sq_nonneg (‖v‖-‖u‖),
      pow_le_pow_left₀ (norm_nonneg u) hu.1 2]
  have bnd : a*‖v-u‖^2 ≤ η*‖v-u‖ + mu*(B^2 - ‖v‖^2)/2 := by
    linarith only [k,r,w,mul_le_mul_of_nonneg_left j hl]
  by_contra! bad
  have d := sub_pos.mpr bad
  have p' := mul_pos d (mul_pos ha (he.trans_lt bad))
  linarith only [p',bnd,he2,mul_le_mul_of_nonneg_right he1 d.le]

omit [InnerProductSpace ℝ E] in
theorem two_center_errors {B L H a e₁ e₂ : ℝ} {u v p q : E}
    (s : ‖v-u‖ ≤ limit a B L H) (hp : ‖p-u‖ ≤ e₁) (hq : ‖q-v‖ ≤ e₂) :
    ‖q-p‖ ≤ limit a B L H + e₁ + e₂ := by
  rw [norm_sub_rev p] at hp
  linarith only [norm_sub_le_norm_sub_add_norm_sub q v p,
    norm_sub_le_norm_sub_add_norm_sub v u p, hp,hq,s]

end Ridge

section Sharp
def scale (r : ℝ) : ℝ →ₗ[ℝ] ℝ := r • LinearMap.id
theorem scale_apply (r x : ℝ) : scale r x = r*x := rfl

/-- Scalar ridge subfamily of the full problem. -/
def feasible (a B L H : ℝ) : Set ℝ :=
  {d | ∃ b r y u v : ℝ, 0 ≤ r ∧ r ≤ L ∧ ‖y - scale r u‖ ≤ H ∧
    Opt B (base (scale a) b) u ∧ Opt B (plus (base (scale a) b) (scale r) y) v ∧
    d = ‖v-u‖}

theorem scalar_floor (a b : ℝ) : FloorAt a (base (scale a) b) := by
  rw [public_floor_iff]
  intro d
  rw [Real.inner_apply, scale_apply, Real.norm_eq_abs, sq_abs, pow_two, mul_assoc]

theorem sharp_class {a B L H : ℝ} (ha : 0 < a) (hb : 0 ≤ B)
    (hl : 0 ≤ L) (hh : 0 ≤ H) : IsGreatest (feasible a B L H) (limit a B L H) := by
  constructor
  · let r := peak a L
    let d := limit a B L H
    have r0 : 0 ≤ r := le_min hl (Real.sqrt_nonneg _)
    have p : 0 < a+r^2 := by positivity
    have d0 : 0 ≤ d := le_min (by positivity)
      (mul_nonneg (div_nonneg r0 p.le) hh)
    have db : d ≤ 2*B := min_le_left _ _
    have du : d ≤ gain a r * H := min_le_right _ _
    refine ⟨-a*B,r,H-r*B,-B,d-B,r0,min_le_left _ _,?_,?_,?_,?_⟩
    · rw [scale_apply, mul_neg, sub_neg_eq_add, sub_add_cancel, Real.norm_of_nonneg hh]
    · refine ⟨by simp [Real.norm_of_nonneg hb], fun x _ => ?_⟩
      simp [base, scale_apply]
    · refine ⟨by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith, fun x hx => ?_⟩
      have hx' := (abs_le.mp (show |x| ≤ B from hx)).2
      rw [plus, base, Real.inner_apply, Real.inner_apply, scale_apply, scale_apply, scale_apply]
      have id : (a*(d-B) - -a*B) * (x-(d-B)) +
          (r*(d-B) - (H-r*B)) * (r*x-r*(d-B)) =
          ((a+r^2)*d-r*H)*(x-(d-B)) := by ring
      rw [id]
      rcases le_total (2*B) (gain a r * H) with h | h
      · have e : d = 2*B := min_eq_left h
        rw [gain, div_mul_eq_mul_div] at du
        exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (by rw [mul_comm]; exact (le_div_iff₀ p).mp du)) (by linarith)
      · have e : d = gain a r * H := min_eq_right h
        rw [e, gain, div_mul_eq_mul_div, mul_div_cancel₀ _ p.ne', sub_self, zero_mul]
    · rw [sub_neg_eq_add, sub_add_cancel, Real.norm_of_nonneg d0]
  · rintro _ ⟨b,r,y,u,v,hr,h,hy,hu,hv,rfl⟩
    apply normal_cone_displacement ha hl (scalar_floor a b) hu hv _ hy
    intro x
    rw [scale_apply, norm_mul, Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- Low and high leverage, exact turnover and an active upper radius.
    In the high case extrapolating the low formula underprices the change. -/
theorem boundary_values :
    limit 4 1 1 2 = 2/5 ∧ limit 4 1 2 3 = 3/4 ∧
    limit 4 1 4 3 = 3/4 ∧ gain 4 4 * 3 < limit 4 1 4 3 ∧
    limit 4 1 2 10 = 2 := by
  have h : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [limit, gain, peak, h]

/-- A bias with no public rows and no penalty can move from zero to one.
    Quoting slope curvature 4 would only allow 1/5 at residual one. -/
theorem missing_intercept :
    Opt 1 (base (scale 0) 0) 0 ∧ Opt 1 (plus (base (scale 0) 0) (scale 1) 1) 1 ∧
    ¬ FloorAt 4 (base (scale 0) 0) ∧ limit 4 1 1 1 < ‖(1:ℝ)-0‖ := by
  have h : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · simp [Opt, base, scale_apply]
  · simp [Opt, plus, base, scale_apply]
  · intro p
    have := (public_floor_iff _ _ _).mp p 1
    norm_num [scale_apply] at this
  · norm_num [limit, gain, peak, h]
end Sharp

section Matrix
variable {I J C : Type} [Fintype I] [Fintype J] [Fintype C]

/-- Coordinates are feature-major and class-minor. s is the reciprocal
    grid scale. Class columns are not counted in the leverage bound. -/
abbrev Mat (I C : Type) := EuclideanSpace ℝ (I × C)

def design (s : ℝ) (z : J → I → ℤ) : Mat I C →ₗ[ℝ] Mat J C where
  toFun w := WithLp.toLp 2 (fun jc => ∑ i, (s * z jc.1 i) * w (i,jc.2))
  map_add' x y := by
    ext jc
    simp only [PiLp.add_apply, mul_add, sum_add_distrib]
  map_smul' a x := by
    ext jc
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl (fun i _ => by ring)

theorem design_op (s : ℝ) (z : J → I → ℤ) {L : ℝ} (hl : 0 ≤ L)
    (trace : s^2 * (↑(∑ i, gram z i i) : ℝ) ≤ L^2) (w : Mat I C) :
    ‖design s z w‖ ≤ L * ‖w‖ := by
  have tr : (∑ j, ∑ i, (s * (z j i : ℝ))^2) ≤ L^2 := by
    rw [sum_comm]
    simp only [mul_pow, ← mul_sum]
    simpa only [gram, Int.cast_sum, Int.cast_mul, pow_two] using trace
  have sqb : ‖design s z w‖^2 ≤ L^2 * ‖w‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm (γ := I)]
    calc
      _ ≤ ∑ j, ∑ c, (∑ i, (s * z j i)^2) * ∑ i, w (i,c)^2 := by
        exact sum_le_sum fun j _ => sum_le_sum fun c _ =>
          sum_mul_sq_le_sq_mul_sq univ (fun i => s * z j i) (fun i => w (i,c))
      _ ≤ _ := by
        simp only [← mul_sum, ← sum_mul]
        exact mul_le_mul_of_nonneg_right tr (sum_nonneg fun _ _ =>
          sum_nonneg fun _ _ => sq_nonneg _)
  rw [← mul_pow] at sqb
  exact le_of_sq_le_sq sqb (by positivity)

variable [DecidableEq C]

def labels (y : J → C) : Mat J C :=
  WithLp.toLp 2 (fun p => if y p.1 = p.2 then (1:ℝ) else 0)

theorem label_energy (y : J → C) : ‖labels y‖^2 = Fintype.card J := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp [labels, ite_pow]

omit [Fintype C] in
/-- Exact sufficient-statistic seam. Each component of the tenant
    gradient is computed using only the stored integer G and M. -/
theorem gradient_from_block (z : J → I → ℤ) (y : J → C) (s : ℝ)
    (w : Mat I C) (i : I) (c : C) :
    (∑ j, (s*z j i) * (design s z w (j,c) - labels y (j,c))) =
      (∑ k, s^2 * (gram z i k : ℝ) * w (k,c)) - s * moment z y i c := by
  simp only [design, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
    labels, mul_sub, sum_sub_distrib]
  congr 1
  · simp only [gram, Int.cast_sum, Int.cast_mul, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [moment, Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    split <;> simp

theorem protected_clipped_head (q : J → I → ℤ) (y : J → C) (R b K : ℕ)
    (hk : Fintype.card J ≤ K) {s a B L Y : ℝ}
    (ha : 0 < a) (hl : 0 ≤ L) (hy : 0 ≤ Y) (hyK : (K:ℝ) ≤ Y^2)
    (hL : s^2 * (K * ((R:ℝ)^2 + (b:ℝ)^2)) ≤ L^2)
    {u v : Mat (Option I) C} {g : Mat (Option I) C → Mat (Option I) C → ℝ}
    (floorA : FloorAt a g) (hu : Opt B g u)
    (hv : Opt B (plus g (design s (fun j => aug R b (q j))) (labels y)) v) :
    ‖v-u‖ ≤ limit a B L (Y + L*B) := by
  let z := fun j => aug R b (q j)
  have tr : (↑(∑ i, gram z i i) : ℝ) ≤ K*((R:ℝ)^2 + (b:ℝ)^2) := by
    exact_mod_cast (clipped_block_caps q y R b K hk).1
  have op := design_op (C := C) s z hl ((mul_le_mul_of_nonneg_left tr (sq_nonneg s)).trans hL)
  apply normal_cone_displacement ha hl floorA hu hv op
  have lab : ‖labels y‖ ≤ Y := by
    apply le_of_sq_le_sq _ hy
    rw [label_energy]
    exact le_trans (by exact_mod_cast hk) hyK
  exact (norm_sub_le _ _).trans (add_le_add lab
    ((op u).trans (mul_le_mul_of_nonneg_left hu.1 hl)))
end Matrix

section Anchor
variable {I C : Type} [Fintype I] [Fintype C]

def diagonal (l n : ℝ) : Mat (Option I) C →ₗ[ℝ] Mat (Option I) C where
  toFun w := WithLp.toLp 2 (fun ic => (if ic.1.isSome then l else n) * w ic)
  map_add' x y := by
    ext ic
    simp only [PiLp.add_apply, mul_add]
  map_smul' a x := by
    ext ic
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

/-- Zero-feature public examples cover the otherwise unpenalized bias. -/
theorem public_anchors (l n : ℝ) (b : Mat (Option I) C) :
    FloorAt (min l n) (base (diagonal l n) b) := by
  rw [public_floor_iff]
  intro d
  rw [EuclideanSpace.real_norm_sq_eq, mul_sum, PiLp.inner_apply]
  refine sum_le_sum fun i _ => ?_
  rw [Real.inner_apply]
  change min l n * d i ^ 2 ≤ (if i.1.isSome then l else n) * d i * d i
  rw [mul_assoc, ← pow_two]
  exact mul_le_mul_of_nonneg_right (by split; exact min_le_left _ _; exact min_le_right _ _)
    (sq_nonneg _)
end Anchor

section EndToEnd
variable {I J C Rho : Type} [Fintype I] [Fintype J] [Fintype C] [DecidableEq C]
  [Fintype Rho]

omit [Fintype J] [DecidableEq C] [Fintype Rho] in
theorem anchor_symmetry (l n : ℝ) (x y : Mat (Option I) C) :
    ⟪diagonal l n x, y⟫ = ⟪diagonal l n y, x⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [Real.inner_apply, diagonal, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  ring

/-- One public model, any common retained design P, and one whole
    tenant. This version takes primal minima rather than a VI hypothesis. -/
theorem anchored_minimizers (l n : ℝ) (anchor : Mat (Option I) C)
    (P : Mat (Option I) C →ₗ[ℝ] Mat Rho C) (T : Mat Rho C)
    (q : J → I → ℤ) (y : J → C) (R b K : ℕ)
    (hk : Fintype.card J ≤ K) {s B L Y : ℝ}
    (ha : 0 < min l n) (hl : 0 ≤ L) (hy : 0 ≤ Y) (hyK : (K:ℝ) ≤ Y^2)
    (hL : s^2 * (K * ((R:ℝ)^2 + (b:ℝ)^2)) ≤ L^2)
    {u v : Mat (Option I) C}
    (hu : Minimum B (fun w => quad (diagonal l n) anchor w + ‖P w - T‖^2/2) u)
    (hv : Minimum B (fun w => quad (diagonal l n) anchor w + ‖P w - T‖^2/2 +
      ‖design s (fun j => aug R b (q j)) w - labels y‖^2/2) v) :
    ‖v-u‖ ≤ limit (min l n) B L (Y + L*B) := by
  have h := floor_persists (public_anchors l n anchor) P T
  have line := add_rows_along (quadratic_along (diagonal l n) anchor (anchor_symmetry l n)) P T
  let Z : Mat (Option I) C →ₗ[ℝ] Mat J C := design s (fun j => aug R b (q j))
  have old := (opt_iff_minimum line ha.le h).mpr hu
  have new := (opt_iff_minimum (add_rows_along line Z (labels y)) ha.le
    (floor_persists h Z (labels y))).mpr hv
  exact protected_clipped_head q y R b K hk ha hl hy hyK hL h old new

end EndToEnd

/-- The stationarity residual alone need not pay for a rounded interior
    candidate. A positive multiplier there need not be a ball normal. -/
theorem slack_necessary :
    Opt 1 (base (scale 1) 1) 1 ∧
    ‖scale 1 (1/2) - 1 + (1:ℝ) • (1/2:ℝ)‖ = 0 ∧
    ‖(1/2:ℝ) - 1‖ = 1/2 ∧
    Opt 1 (base (scale 4) 0) 0 ∧
    ‖scale 4 (1/4) - 0‖ = 1 ∧ ‖(1/4:ℝ) - 0‖ = 1/4 := by
  norm_num [Opt, base, scale_apply, Real.norm_eq_abs]

section Examples
def sample : Bool → Stack (fun _ : Bool => Unit) Bool := fun t e =>
  let q := fun _ : Unit => fun _ : Unit => if t then (2:ℤ) else -3
  (block q (fun _ => t), block (fun j => aug (if e then 2 else 1) 1 (q j)) (fun _ => t))

theorem epoch_fixture :
    let s : Finset Bool := {true,false}
    let w := [false,false].foldl (dropOne sample) (cold 0 sample s)
    w = cold 0 sample {true} ∧
    (w.2 false).2.1 (some ()) (some ()) = 1 ∧
    (w.2 true).2.1 (some ()) (some ()) = 4 ∧
    (w.2 true).1.2.1 () true = 2 := by
  dsimp only
  rw [erase_all_epochs]
  have eq : ({true,false} : Finset Bool) \ [false,false].toFinset = {true} := by decide
  rw [eq]
  have hs : Nat.sqrt 3 = 1 := by
    have h := Nat.sqrt_lt.mpr (show 3 < 2 * 2 by decide)
    have g := Nat.le_sqrt.mpr (show 1 * 1 ≤ 3 by decide)
    omega
  norm_num [cold, sample, block, gram, moment, aug, trunc, energy, den, hs]

theorem active_only_fails :
    let s : Finset Bool := {true,false}
    let stale : Stack (fun _ : Bool => Unit) Bool :=
      fun e => if e then sample true e else 0
    (cold 0 sample s).2 - stale ≠ (cold 0 sample {false}).2 := by
  dsimp only
  have eq : ({true,false} : Finset Bool).erase true = {false} := by decide
  intro bad
  have h := (subtraction_iff 0 sample {true,false} true (by simp)
    (fun e => if e then sample true e else 0)).mp (by rw [eq]; exact bad)
  have u := congrArg (fun z : Stack (fun _ : Bool => Unit) Bool => (z false).2.2.2.2) h
  norm_num [sample, block] at u
end Examples

end V6M26
end

#print axioms V6M26.den_minimal
#print axioms V6M26.signed_aug_cap
#print axioms V6M26.count_and_bias
#print axioms V6M26.trace_moment_caps
#print axioms V6M26.clipped_block_caps
#print axioms V6M26.caps_attained_and_broken
#print axioms V6M26.enroll_orders
#print axioms V6M26.subtraction_iff
#print axioms V6M26.erase_all_epochs
#print axioms V6M26.order_bytes
#print axioms V6M26.rollback_commutes
#print axioms V6M26.opt_iff_minimum
#print axioms V6M26.quadratic_along
#print axioms V6M26.public_floor_iff
#print axioms V6M26.add_rows_along
#print axioms V6M26.floor_persists
#print axioms V6M26.normal_cone_test
#print axioms V6M26.peak_gain
#print axioms V6M26.normal_cone_displacement
#print axioms V6M26.root_allowance
#print axioms V6M26.two_center_errors
#print axioms V6M26.scale_apply
#print axioms V6M26.scalar_floor
#print axioms V6M26.sharp_class
#print axioms V6M26.boundary_values
#print axioms V6M26.missing_intercept
#print axioms V6M26.design_op
#print axioms V6M26.label_energy
#print axioms V6M26.gradient_from_block
#print axioms V6M26.protected_clipped_head
#print axioms V6M26.public_anchors
#print axioms V6M26.anchor_symmetry
#print axioms V6M26.anchored_minimizers
#print axioms V6M26.slack_necessary
#print axioms V6M26.epoch_fixture
#print axioms V6M26.active_only_fails
