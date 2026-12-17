import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
V6-M02. Finite RNE cells, a reduction tree, and the post-RMSNorm update.
Cells are checkable input certificates. No hardware rounding oracle is assumed.
The block infinity norm and the upstream perturbations are over the reals.
-/
set_option autoImplicit false
noncomputable section
namespace V6M02

structure Cell where
  e : ℤ
  n : ℤ

namespace Cell
def base (c : Cell) : ℝ := (2 : ℝ) ^ c.e
def q (c : Cell) (p : ℕ) : ℝ := c.base / 2 ^ (p - 1)
def lo (c : Cell) (p : ℕ) : ℝ := c.n * c.q p
def rem (c : Cell) (p : ℕ) (x : ℝ) : ℝ := x - c.lo p

/-- The exponent belongs to the unrounded magnitude. At the top binade
the exact midpoint to infinity is excluded. At the bottom use gradual underflow. -/
def Good (c : Cell) (p : ℕ) (x : ℝ) : Prop :=
  (p = 8 ∨ p = 24) ∧ -126 ≤ c.e ∧ c.e ≤ 127 ∧
  (c.e = -126 ∨ c.base ≤ |x|) ∧ |x| < 2 * c.base ∧
  (c.e = 127 → |x| + c.q p / 2 < 2 * c.base) ∧
  0 ≤ c.rem p x ∧ c.rem p x < c.q p

/-- Signed lower lattice index. This parity rule works on either side of zero. -/
def pick (c : Cell) (p : ℕ) (x : ℝ) : ℝ :=
  if 2 * c.rem p x < c.q p ∨ (2 * c.rem p x = c.q p ∧ c.n % 2 = 0)
  then c.lo p else c.lo p + c.q p

/-- Exact operations are free. Every other operation is charged half a spacing. -/
def fee (c : Cell) (p : ℕ) (x : ℝ) : ℝ :=
  if c.rem p x = 0 then 0 else c.q p / 2

variable {c : Cell} {p : ℕ} {x : ℝ}

theorem nearest (h : c.Good p x) :
    |c.pick p x - x| = min (c.rem p x) (c.q p - c.rem p x) := by
  obtain ⟨_, _, _, _, _, _, hl, hu⟩ := h
  unfold pick
  split
  · next hp =>
      rw [min_eq_left (by rcases hp with hp | hp <;> linarith)]
      unfold rem at *
      rw [abs_of_nonpos (by linarith)]
      ring
  · next hp =>
      rw [min_eq_right (by push Not at hp; linarith)]
      unfold rem at *
      rw [abs_of_nonneg (by linarith)]
      ring

theorem half_iff (h : c.Good p x) :
    |c.pick p x - x| ≤ c.fee p x ∧ c.fee p x ≤ c.q p / 2 ∧
    (|c.pick p x - x| = c.q p / 2 ↔ 2 * c.rem p x = c.q p) := by
  rw [nearest h]
  obtain ⟨_, _, _, _, _, _, hl, hu⟩ := h
  unfold fee
  rcases le_total (c.rem p x) (c.q p - c.rem p x) with hv | hv
  · rw [min_eq_left hv]
    split <;> refine ⟨by linarith, by linarith, ?_⟩ <;> constructor <;> intro <;> linarith
  · rw [min_eq_right hv]
    split <;> refine ⟨by linarith, by linarith, ?_⟩ <;> constructor <;> intro <;> linarith

theorem tie_parity (h : 2 * c.rem p x = c.q p) :
    c.pick p x = if c.n % 2 = 0 then c.lo p else c.lo p + c.q p := by
  simp [pick, h]

/-- Sharp relative error for a normal exact operand, including a carry. -/
theorem normal_relative (h : c.Good p x) (hn : c.base ≤ |x|) :
    ((2 : ℝ)^p + 1) * |c.pick p x - x| ≤ |x| := by
  have hb : c.base = (2:ℝ)^p * (c.q p / 2) := by
    rcases h.1 with rfl | rfl <;> norm_num [q] <;> ring
  have hd := (half_iff h).1.trans (half_iff h).2.1
  have hnear : |c.pick p x - x| ≤ |x| - c.base := by
    rw [nearest h]
    have hq : 0 < c.q p := by unfold q base; positivity
    have hidx : c.base = (↑((2:ℤ)^(p-1)) : ℝ) * c.q p := by
      rw [hb]
      rcases h.1 with rfl | rfl <;> norm_num <;> ring
    have hl := h.2.2.2.2.2.2.1
    have hu := h.2.2.2.2.2.2.2
    unfold rem lo at *
    rw [hidx] at hn ⊢
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at hn ⊢
      have hle : (2:ℤ)^(p-1) ≤ c.n := by
        by_contra! he
        have hi : (↑c.n : ℝ) + 1 ≤ ↑((2:ℤ)^(p-1)) := by exact_mod_cast (show c.n + 1 ≤ (2:ℤ)^(p-1) by omega)
        linarith [mul_le_mul_of_nonneg_right hi hq.le]
      apply (min_le_left _ _).trans
      have hi : (↑((2:ℤ)^(p-1)) : ℝ) ≤ ↑c.n := by exact_mod_cast hle
      linarith [mul_le_mul_of_nonneg_right hi hq.le]
    · rw [abs_of_nonpos hx] at hn ⊢
      by_cases hz : x = (↑c.n : ℝ) * c.q p
      · apply (min_le_left _ _).trans
        linarith
      have hle : c.n + 1 ≤ -((2:ℤ)^(p-1)) := by
        by_contra! he
        have hi : -(↑((2:ℤ)^(p-1)) : ℝ) ≤ ↑c.n := by exact_mod_cast (show -((2:ℤ)^(p-1)) ≤ c.n by omega)
        linarith [mul_le_mul_of_nonneg_right hi hq.le, lt_of_le_of_ne (show ↑c.n * c.q p ≤ x by linarith) (Ne.symm hz)]
      apply (min_le_right _ _).trans
      have hi : (↑c.n : ℝ) + 1 ≤ -↑((2:ℤ)^(p-1)) := by exact_mod_cast hle
      linarith [mul_le_mul_of_nonneg_right hi hq.le]
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ (2:ℝ)^p by positivity)]
end Cell

/-- RN p exact result charge. All three numbers are checked against one cell. -/
def RN (p : ℕ) (x z b : ℝ) : Prop :=
  ∃ c : Cell, c.Good p x ∧ c.pick p x = z ∧ c.fee p x = b

theorem rn_bound {p : ℕ} {x z b : ℝ} (h : RN p x z b) : |z - x| ≤ b := by
  obtain ⟨c, h, rfl, rfl⟩ := h
  exact (Cell.half_iff h).1

variable {ι : Type}

inductive Tree (ι : Type) where
  | tip (i : ι)
  | fork (l r : Tree ι)

namespace Tree
def total (f : ι → ℝ) : Tree ι → ℝ
  | .tip i => f i
  | .fork l r => total f l + total f r

/-- The trace fixes each product and each parent addition. The last two
indices carry the sum of fees and the signed sum of local residuals. -/
inductive Trace (f : ι → ℝ) : Tree ι → ℝ → ℝ → ℝ → Prop
  | leaf {i : ι} {z b : ℝ} (h : RN 24 (f i) z b) : Trace f (.tip i) z b (z - f i)
  | node {l r : Tree ι} {x y a b dx dy z e : ℝ}
      (hl : Trace f l x a dx) (hr : Trace f r y b dy) (h : RN 24 (x + y) z e) :
      Trace f (.fork l r) z (a+b+e) (dx+dy+(z-(x+y)))

theorem dot_envelope {f : ι → ℝ} {t : Tree ι} {z b d : ℝ} (h : Trace f t z b d) :
    z - total f t = d ∧ |d| ≤ b := by
  induction h with
  | leaf h => exact ⟨rfl, rn_bound h⟩
  | node hl hr h il ir =>
    constructor
    · rw [total, ← il.1, ← ir.1]
      ring
    · exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add il.2 ir.2)) (rn_bound h))
end Tree

/-- A tree covers a block once, with zero padding represented by zero products. -/
def Covers [Fintype ι] (t : Tree ι) : Prop :=
  ∀ f : ι → ℝ, Tree.total f t = ∑ i, f i

structure Factors (ι : Type) where
  a : ι → ℝ
  b : ι → ℝ
  c : ℝ

variable [Fintype ι] [DecidableEq ι]

def conjugate (u g : ι → ℝ) : Factors ι :=
  ⟨fun i => u i / g i, fun i => g i * u i, 2 / ∑ i, u i * u i⟩

def proj (w : Factors ι) (y : ι → ℝ) := ∑ i, w.a i * y i
def act (w : Factors ι) (y : ι → ℝ) (j : ι) := y j - (w.c * proj w y) * w.b j
def row (w : Factors ι) (j i : ι) : ℝ := (if i = j then 1 else 0) - w.c * w.b j * w.a i
def mass (w : Factors ι) (j : ι) := ∑ i, |row w j i|

theorem row_identity (w : Factors ι) (y : ι → ℝ) (j : ι) :
    act w y j = ∑ i, row w j i * y i := by
  unfold row act proj
  simp_rw [sub_mul, mul_assoc (w.c * w.b j)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp
  ring

/-- One coordinate's arithmetic receipt. A block may share the first three fields. -/
structure Log where
  dot : ℝ
  db : ℝ
  drift : ℝ
  s : ℝ
  sb : ℝ
  prod : ℝ
  pb : ℝ
  sub : ℝ
  rb : ℝ
  out : ℝ
  ob : ℝ

def Run (p : ℕ) (t : Tree ι) (v : Factors ι) (y : ι → ℝ) (j : ι) (l : Log) : Prop :=
  t.Trace (fun i => v.a i * y i) l.dot l.db l.drift ∧
  RN 24 (v.c * l.dot) l.s l.sb ∧ RN 24 (l.s * v.b j) l.prod l.pb ∧
  RN 24 (y j - l.prod) l.sub l.rb ∧ RN p l.sub l.out l.ob

/-- Signed discrepancy due to compiling the three coefficient buffers. -/
def shift (w v : Factors ι) (y : ι → ℝ) (j : ι) := act v y j - act w y j

def budget (w v : Factors ι) (y : ι → ℝ) (j : ι) (l : Log) :=
  |shift w v y j| + (|v.b j| * (|v.c| * l.db + l.sb) + l.pb) + l.rb + l.ob

def debt (w v : Factors ι) (y : ι → ℝ) (j : ι) (l : Log) :=
  shift w v y j - (v.b j * (v.c * l.drift + (l.s - v.c * l.dot)) +
    (l.prod - l.s * v.b j)) + (l.sub - (y j - l.prod)) + (l.out - l.sub)

variable {w v : Factors ι} {y : ι → ℝ} {p : ℕ} {t : Tree ι} {j : ι} {l : Log}

omit [DecidableEq ι] in
theorem signed_exact (ht : Covers t) (h : Run p t v y j l) :
    l.out - act w y j = debt w v y j l := by
  have hd := (Tree.dot_envelope h.1).1
  rw [ht] at hd
  unfold debt shift act proj
  rw [← hd]
  ring

omit [DecidableEq ι] in
theorem robe_envelope (ht : Covers t) (h : Run p t v y j l) :
    |l.out - act w y j| ≤ budget w v y j l := by
  rw [signed_exact ht h]
  obtain ⟨hd,hs,hp,hr,ho⟩ := h
  unfold debt budget
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ (rn_bound ho)
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ (rn_bound hr)
  apply (abs_sub _ _).trans
  refine add_le_add le_rfl ?_
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ (rn_bound hp)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ (rn_bound hs)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Tree.dot_envelope hd).2 (abs_nonneg _)

variable [Nonempty ι]
def peak (f : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty f
def supNorm (x : ι → ℝ) := peak (fun i => |x i|)
def gain (w : Factors ι) := peak (mass w)

omit [DecidableEq ι] in
private theorem peak_le {f : ι → ℝ} {a : ℝ} : peak f ≤ a ↔ ∀ i, f i ≤ a := by
  simp [peak, Finset.sup'_le_iff]

omit [DecidableEq ι] in
private theorem under_peak (f : ι → ℝ) (i : ι) : f i ≤ peak f :=
  peak_le.mp le_rfl i

omit [DecidableEq ι] in
private theorem at_peak (f : ι → ℝ) : ∃ i, f i = peak f := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨i, hi.symm⟩

private theorem row_bound (w : Factors ι) (x : ι → ℝ) (j : ι) {r : ℝ}
    (hx : supNorm x ≤ r) : |act w x j| ≤ mass w j * r := by
  rw [row_identity]
  unfold mass
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (peak_le.mp hx i) (abs_nonneg _)

def corner (w : Factors ι) (j : ι) (s : ℝ) (i : ι) :=
  if 0 ≤ row w j i then s else -s

theorem row_attained (w : Factors ι) (j : ι) (s : ℝ) :
    supNorm (corner w j s) = |s| ∧ act w (corner w j s) j = mass w j * s := by
  constructor
  · obtain ⟨i, hi⟩ := at_peak (fun k => |corner w j s k|)
    unfold supNorm
    rw [← hi]
    unfold corner
    split <;> simp
  · rw [row_identity]
    unfold mass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold corner
    split
    · next h => rw [abs_of_nonneg h]
    · next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

/-- Exact induced infinity norm. A sign vector realizes the largest row. -/
theorem block_norm (w : Factors ι) :
    (∀ x, supNorm (act w x) ≤ gain w * supNorm x) ∧
    ∃ x, supNorm x = 1 ∧ supNorm (act w x) = gain w := by
  have upper : ∀ x, supNorm (act w x) ≤ gain w * supNorm x := by
    intro x
    apply peak_le.mpr
    intro i
    have h0 : 0 ≤ supNorm x := (abs_nonneg (x i)).trans (under_peak _ i)
    exact (row_bound w x i le_rfl).trans
      (mul_le_mul_of_nonneg_right (under_peak (mass w) i) h0)
  refine ⟨upper, ?_⟩
  obtain ⟨i,hi⟩ := at_peak (mass w)
  obtain ⟨h1,h2⟩ := row_attained w i 1
  rw [abs_one] at h1
  rw [mul_one, hi] at h2
  refine ⟨corner w i 1, h1, le_antisymm (by simpa [h1] using upper (corner w i 1)) ?_⟩
  unfold gain
  rw [← h2]
  exact (le_abs_self (act w (corner w i 1) i)).trans (under_peak (fun k => |act w (corner w i 1) k|) i)

def distance (z x : ι → ℝ) := supNorm (fun i => z i - x i)
def worst (w : Factors ι) (y z : ι → ℝ) (r : ℝ) :=
  peak (fun i => |z i - act w y i| + mass w i * r)

omit [Nonempty ι] in
private theorem act_add (w : Factors ι) (y x : ι → ℝ) (j : ι) :
    act w (fun i => y i + x i) j = act w y j + act w x j := by
  simp only [row_identity, mul_add, Finset.sum_add_distrib]

/-- Exact worst error versus all real upstream rows in the closed cube.
The choice of sign depends on the actual signed residual at the maximizing row. -/
theorem worst_attained (w : Factors ι) (y z : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∀ x, supNorm x ≤ r →
      distance z (act w (fun i => y i + x i)) ≤ worst w y z r) ∧
    ∃ x, supNorm x = r ∧ distance z (act w (fun i => y i + x i)) = worst w y z r := by
  have upper : ∀ x, supNorm x ≤ r →
      distance z (act w (fun i => y i + x i)) ≤ worst w y z r := by
    intro x hx
    apply peak_le.mpr
    intro i
    change |z i - act w (fun k => y k + x k) i| ≤ _
    rw [act_add, ← sub_sub]
    exact ((abs_sub _ _).trans (add_le_add le_rfl (row_bound w x i hx))).trans
      (under_peak (fun k => |z k - act w y k| + mass w k * r) i)
  refine ⟨upper, ?_⟩
  obtain ⟨i,hi⟩ := at_peak (fun k => |z k - act w y k| + mass w k * r)
  let s := if 0 ≤ z i - act w y i then -r else r
  obtain ⟨h1,h2⟩ := row_attained w i s
  have hs : |s| = r := by unfold s; split <;> simp [abs_of_nonneg hr]
  rw [hs] at h1
  refine ⟨corner w i s, h1, le_antisymm (upper _ h1.le) ?_⟩
  apply le_trans _ (under_peak (fun k => |z k - act w (fun m => y m + corner w i s m) k|) i)
  unfold worst
  rw [← hi, act_add, h2, ← sub_sub]
  unfold s
  split
  · next h => rw [abs_of_nonneg h, mul_neg, sub_neg_eq_add]; exact le_abs_self _
  · next h =>
      rw [abs_of_neg (lt_of_not_ge h)]
      linarith [neg_le_abs (z i - act w y i - mass w i * r)]

theorem radius_iff (w : Factors ι) (y z : ι → ℝ) {r a : ℝ} (hr : 0 ≤ r) :
    (∀ x, supNorm x ≤ r → distance z (act w (fun i => y i + x i)) ≤ a) ↔
      worst w y z r ≤ a := by
  obtain ⟨hu,x,hx,he⟩ := worst_attained w y z hr
  exact ⟨fun h => he ▸ h x hx.le, fun h x hx' => (hu x hx').trans h⟩

theorem block_envelope (ht : Covers t) {logs : ι → Log}
    (h : ∀ i, Run p t v y i (logs i)) {r : ℝ} (hr : 0 ≤ r) :
    worst w y (fun i => (logs i).out) r ≤
      peak (fun i => budget w v y i (logs i)) + gain w * r := by
  apply peak_le.mpr
  intro i
  exact add_le_add ((robe_envelope ht (h i)).trans
    (under_peak (fun k => budget w v y k (logs k)) i))
    (mul_le_mul_of_nonneg_right (under_peak (mass w) i) hr)

/-! A real weighted reflector with three aligned halfway operations.
The small negative fourth coordinate is essential to the second tie. -/
abbrev I := Fin 4
def u4 : I → ℝ := fun _ => 1
def g4 : I → ℝ := ![1, 1, 1, 2]
def y4 : I → ℝ := ![1, 1/256, 3/33554432, -1/16777216]
def w4 : Factors I := ⟨![1, 1, 1, 1/2], g4, 1/2⟩
def tree4 : Tree I := .fork (.fork (.tip 0) (.tip 1)) (.fork (.tip 2) (.tip 3))
def f4 (i : I) := w4.a i * y4 i

theorem block_realized :
    w4 = conjugate u4 g4 ∧ (∀ i, g4 i ≠ 0) ∧ (∑ i, u4 i * u4 i) = 4 ∧
    (∑ i, (y4 i / g4 i)^2) < 4 ∧ Covers tree4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold conjugate w4
    congr 1
    · funext i
      fin_cases i <;> norm_num [u4, g4]
    · funext i
      norm_num [u4]
    · norm_num [u4, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [g4]
  · norm_num [u4, Fin.sum_univ_succ]
  · norm_num [y4, g4, Fin.sum_univ_succ]
  · intro f
    simp [tree4, Tree.total, Fin.sum_univ_succ, add_assoc]

set_option maxHeartbeats 1000000 in
private theorem exact_leaves :
    RN 24 (f4 0) 1 0 ∧ RN 24 (f4 1) (1/256) 0 ∧
    RN 24 (f4 2) (3/33554432) 0 ∧ RN 24 (f4 3) (-1/33554432) 0 := by
  have h0 : RN 24 (f4 0) 1 0 := by
    refine ⟨⟨0,8388608⟩, ?_⟩
    norm_num [f4, w4, y4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  have h1 : RN 24 (f4 1) (1/256) 0 := by
    refine ⟨⟨-8,8388608⟩, ?_⟩
    norm_num [f4, w4, y4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  have h2 : RN 24 (f4 2) (3/33554432) 0 := by
    refine ⟨⟨-24,12582912⟩, ?_⟩
    norm_num [f4, w4, y4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  have h3 : RN 24 (f4 3) (-1/33554432) 0 := by
    refine ⟨⟨-25,-8388608⟩, ?_⟩
    norm_num [f4, w4, y4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  exact ⟨h0, h1, h2, h3⟩

set_option maxHeartbeats 1000000 in
theorem bf16_input (i : I) : RN 8 (y4 i) (y4 i) 0 := by
  fin_cases i
  · refine ⟨⟨0,128⟩, ?_⟩
    norm_num [y4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  · refine ⟨⟨-8,128⟩, ?_⟩
    norm_num [y4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  · refine ⟨⟨-24,192⟩, ?_⟩
    norm_num [y4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  · refine ⟨⟨-24,-128⟩, ?_⟩
    norm_num [y4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]

set_option maxHeartbeats 1600000 in
theorem boundary_dot :
    Tree.Trace f4 tree4 (257/256) (1/16777216) (-1/16777216) := by
  obtain ⟨h0,h1,h2,h3⟩ := exact_leaves
  have hL : RN 24 (1+1/256) (257/256) 0 := by
    refine ⟨⟨0,8421376⟩, ?_⟩
    norm_num [Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  have hR : RN 24 (3/33554432 + -1/33554432) (1/16777216) 0 := by
    refine ⟨⟨-24,8388608⟩, ?_⟩
    norm_num [Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  have hT : RN 24 (257/256 + 1/16777216) (257/256) (1/16777216) := by
    refine ⟨⟨0,8421376⟩, ?_⟩
    norm_num [Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  have h := Tree.Trace.node
    (.node (.leaf (f := f4) (i := 0) h0) (.leaf (i := 1) h1) hL)
    (.node (.leaf (i := 2) h2) (.leaf (i := 3) h3) hR) hT
  norm_num [tree4, f4, w4, y4] at h ⊢
  exact h

def pre4 : I → ℝ := ![255/512, -255/512, -4210687/8388608, -257/256]
def post4 : I → ℝ := ![255/512, -255/512, -1/2, -1]
def book (p : ℕ) (i : I) : Log :=
  ⟨257/256, 1/16777216, -1/16777216, 257/512, 0, (257/512) * g4 i, 0,
   pre4 i, (![0, 0, 1/33554432, 1/16777216] : I → ℝ) i,
   if p = 8 then post4 i else pre4 i,
   if p = 8 then (![0, 0, 1/512, 1/256] : I → ℝ) i else 0⟩

set_option maxHeartbeats 1600000 in
private theorem finish4 {p : ℕ} (hp : p = 8 ∨ p = 24) (i : I) :
    RN p (pre4 i) (book p i).out (book p i).ob := by
  rcases hp with rfl | rfl <;> fin_cases i
  · refine ⟨⟨-2,255⟩, ?_⟩
    norm_num [book, pre4, post4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  · refine ⟨⟨-2,-255⟩, ?_⟩
    norm_num [book, pre4, post4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  · refine ⟨⟨-1,-129⟩, ?_⟩
    norm_num [book, pre4, post4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  · refine ⟨⟨0,-129⟩, ?_⟩
    norm_num [book, pre4, post4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  · refine ⟨⟨-2,16711680⟩, ?_⟩
    norm_num [book, pre4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  · refine ⟨⟨-2,-16711680⟩, ?_⟩
    norm_num [book, pre4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  · refine ⟨⟨-1,-8421374⟩, ?_⟩
    norm_num [book, pre4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  · refine ⟨⟨0,-8421376⟩, ?_⟩
    norm_num [book, pre4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]

set_option maxHeartbeats 1600000 in
theorem boundary_run {p : ℕ} (hp : p = 8 ∨ p = 24) (i : I) :
    Run p tree4 w4 y4 i (book p i) := by
  refine ⟨boundary_dot, ?_, ?_, ?_, finish4 hp i⟩
  · refine ⟨⟨-1,8421376⟩, ?_⟩
    norm_num [book, w4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  · fin_cases i
    · refine ⟨⟨-1,8421376⟩, ?_⟩
      norm_num [book, w4, g4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
    · refine ⟨⟨-1,8421376⟩, ?_⟩
      norm_num [book, w4, g4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
    · refine ⟨⟨-1,8421376⟩, ?_⟩
      norm_num [book, w4, g4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
    · refine ⟨⟨0,8421376⟩, ?_⟩
      norm_num [book, w4, g4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
  · fin_cases i
    · refine ⟨⟨-2,16711680⟩, ?_⟩
      norm_num [book, y4, g4, pre4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
    · refine ⟨⟨-2,-16711680⟩, ?_⟩
      norm_num [book, y4, g4, pre4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
    · refine ⟨⟨-1,-8421375⟩, ?_⟩
      norm_num [book, y4, g4, pre4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
    · refine ⟨⟨0,-8421377⟩, ?_⟩
      norm_num [book, y4, g4, pre4, Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]

def edge (p : ℕ) : ℝ := 1/8388608 + if p = 8 then 1/256 else 0
def result (p : ℕ) (i : I) := (book p i).out

theorem boundary_gain : gain w4 = 7/2 ∧ mass w4 3 = 7/2 := by
  have h : mass w4 3 = 7/2 := by
    norm_num [mass, row, w4, g4, Fin.sum_univ_succ]
  refine ⟨le_antisymm (peak_le.mpr ?_) (by rw [← h]; exact under_peak (mass w4) 3), h⟩
  intro i
  fin_cases i <;> norm_num [mass, row, w4, g4, Fin.sum_univ_succ]

set_option maxHeartbeats 1600000 in
theorem boundary_tight {p : ℕ} (hp : p = 8 ∨ p = 24) :
    peak (fun i => budget w4 w4 y4 i (book p i)) = edge p ∧
    |result p 3 - act w4 y4 3| = edge p := by
  have h : budget w4 w4 y4 3 (book p 3) = edge p := by
    rcases hp with rfl | rfl <;> norm_num [budget, shift, book, edge, w4, g4]
  constructor
  · refine le_antisymm (peak_le.mpr ?_) ?_
    · intro i
      rcases hp with rfl | rfl <;> fin_cases i <;> norm_num [budget, shift, book, edge, w4, g4]
    · rw [← h]
      exact under_peak (fun i => budget w4 w4 y4 i (book p i)) 3
  · rcases hp with rfl | rfl <;>
      norm_num [result, book, pre4, post4, edge, act, proj, w4, g4, y4, Fin.sum_univ_succ]

/-- No smaller uniform charge is possible, even after allowing upstream error. -/
theorem boundary_worst {p : ℕ} (hp : p = 8 ∨ p = 24) {r : ℝ} (hr : 0 ≤ r) :
    worst w4 y4 (result p) r = edge p + (7/2) * r := by
  obtain ⟨hg,hm⟩ := boundary_gain
  obtain ⟨hb,he⟩ := boundary_tight hp
  apply le_antisymm
  · rw [← hg, ← hb]
    exact block_envelope block_realized.2.2.2.2 (boundary_run hp) hr
  · rw [← he, ← hm]
    exact under_peak (fun i => |result p i - act w4 y4 i| + mass w4 i * r) 3

theorem tolerance_countermodel :
    1/1000000 < worst w4 y4 (result 8) 0 ∧
    worst w4 y4 (result 24) 0 = 1/8388608 := by
  rw [boundary_worst (Or.inl rfl) le_rfl, boundary_worst (Or.inr rfl) le_rfl]
  norm_num [edge]

set_option maxHeartbeats 800000 in
/-- The sharper normal constant is necessary for both precisions.
Below the normal floor, even a relative bound strictly below one fails. -/
theorem relative_edges :
    RN 8 (1+1/256) 1 (1/256) ∧ RN 24 (1+1/16777216) 1 (1/16777216) ∧
    ((2:ℝ)^8+1)*|1-(1+1/256)| = 1+1/256 ∧
    ((2:ℝ)^24+1)*|1-(1+1/16777216)| = 1+1/16777216 ∧
    RN 8 ((2:ℝ)^(-134:ℤ)) 0 ((2:ℝ)^(-134:ℤ)) ∧
    RN 24 ((2:ℝ)^(-150:ℤ)) 0 ((2:ℝ)^(-150:ℤ)) := by
  refine ⟨⟨⟨0,128⟩, ?_⟩, ⟨⟨0,8388608⟩, ?_⟩, by norm_num, by norm_num,
    ⟨⟨-126,0⟩, ?_⟩, ⟨⟨-126,0⟩, ?_⟩⟩ <;>
    norm_num [Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]

def cross4 : Tree I := .fork (.fork (.tip 0) (.tip 2)) (.fork (.tip 1) (.tip 3))

set_option maxHeartbeats 1600000 in
/-- Same leaves, same real functional, different dot and BF16 store. -/
theorem order_control :
    Covers cross4 ∧
    Tree.Trace f4 cross4 (8421377/8388608) (1/8388608) (1/16777216) ∧
    Run 8 cross4 w4 y4 3
      ⟨8421377/8388608, 1/8388608, 1/16777216, 8421377/16777216, 0,
        8421377/8388608, 0, -4210689/4194304, 1/16777216, -129/128, 1/256⟩ ∧
    result 8 3 ≠ -129/128 := by
  have hc : Covers cross4 := by
    intro f
    simp [cross4, Tree.total, Fin.sum_univ_succ]
    ring
  have ht : Tree.Trace f4 cross4 (8421377/8388608) (1/8388608) (1/16777216) := by
    obtain ⟨h0,h1,h2,h3⟩ := exact_leaves
    have hL : RN 24 (1+3/33554432) (8388609/8388608) (1/16777216) := by
      refine ⟨⟨0,8388608⟩, ?_⟩
      norm_num [Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
    have hR : RN 24 (1/256 + -1/33554432) (131071/33554432) 0 := by
      refine ⟨⟨-9,16777088⟩, ?_⟩
      norm_num [Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
    have hT : RN 24 (8388609/8388608 + 131071/33554432) (8421377/8388608) (1/16777216) := by
      refine ⟨⟨0,8421376⟩, ?_⟩
      norm_num [Cell.Good, Cell.fee, Cell.pick, Cell.rem, Cell.lo, Cell.q, Cell.base]
    have h := Tree.Trace.node
      (.node (.leaf (f := f4) (i := 0) h0) (.leaf (i := 2) h2) hL)
      (.node (.leaf (i := 1) h1) (.leaf (i := 3) h3) hR) hT
    norm_num [cross4, f4, w4, y4] at h ⊢
    exact h
  refine ⟨hc, ht, ⟨ht, ⟨⟨-1,8421377⟩, ?_⟩, ⟨⟨0,8421377⟩, ?_⟩,
    ⟨⟨0,-8421378⟩, ?_⟩, ⟨⟨0,-129⟩, ?_⟩⟩, ?_⟩ <;>
    norm_num [result, book, post4, w4, g4, y4, Cell.Good, Cell.fee, Cell.pick,
      Cell.rem, Cell.lo, Cell.q, Cell.base]

end V6M02
end

#print axioms V6M02.Cell.nearest
#print axioms V6M02.Cell.half_iff
#print axioms V6M02.Cell.tie_parity
#print axioms V6M02.Cell.normal_relative
#print axioms V6M02.rn_bound
#print axioms V6M02.Tree.dot_envelope
#print axioms V6M02.row_identity
#print axioms V6M02.signed_exact
#print axioms V6M02.robe_envelope
#print axioms V6M02.row_attained
#print axioms V6M02.block_norm
#print axioms V6M02.worst_attained
#print axioms V6M02.radius_iff
#print axioms V6M02.block_envelope
#print axioms V6M02.block_realized
#print axioms V6M02.bf16_input
#print axioms V6M02.boundary_dot
#print axioms V6M02.boundary_run
#print axioms V6M02.boundary_gain
#print axioms V6M02.boundary_tight
#print axioms V6M02.boundary_worst
#print axioms V6M02.tolerance_countermodel
#print axioms V6M02.relative_edges
#print axioms V6M02.order_control
