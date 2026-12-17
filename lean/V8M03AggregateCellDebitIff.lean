/-!
# V8-M03 — O1: Class-I aggregate-only O(1) local excision (complete characterization)

Jubilee AI v8.0, Operation Omega Optimality, Stage-2 miner V8-M03 (pillar O1).
Backend: pure `Init` — this file has no imports at all.

## Setting
A *Class-I aggregate-only* store keeps one cell holding the product
`A = (p ⋆ r) ⋆ s` of a prefix `p`, a receipt cell `r` and a suffix `s`.
A *suffix-blind single-cell local excision decoder* for `r` is a single function
`D : M → M` that reads only that cell and satisfies `D ((p ⋆ r) ⋆ s) = p ⋆ s`
for every prefix `p` and every suffix `s`. The decoder never sees `p`, `s`, or the
position of `r` (`ExcisionDecoder`).

## Main result
In every monoid, such a decoder exists iff `r` is central and left-cancellable
(`agg_excisable_iff_central_left_cancellable`). No inverses are needed: `5` in
`(Nat, +)` is excisable but not a unit (`int_xor_nat_witnesses`).

## Explicit scope boundaries
* Necessity of left-cancellation uses only a left identity, over a bare magma
  (`excisable_left_cancel_of_left_id`). Necessity of centrality uses
  associativity and a two-sided identity (`excisable_central`). For non-associative
  magmas the characterization is NOT claimed.
* The decoder built for sufficiency is noncomputable in general
  (`Classical.choose`). A computable decoder is given for each concrete witness, and
  for a central receipt with a left inverse `u` the decoder is `a ↦ u ⋆ a`
  (`left_inverse_central_decoder`).
* "Cell cost" is `0` if the decoder leaves the stored cell unchanged and `1` otherwise
  (`cellCost`). It is `0` on every aggregate iff `r` is the identity, and exactly `1`
  on every aggregate when `r ⋆ x ≠ x` for all `x` (`class1_cell_cost_exact`,
  `cellCost_zero_everywhere_iff_identity`). The rule "non-unit ⇒ cost exactly 1" is
  FALSE in general: `optnat_fixpoint_countermodel` gives a non-unit receipt whose
  excision leaves one aggregate unchanged.
-/

namespace V8M03

universe u

/-! ## 1. Magma-level vocabulary -/

/-- `D` excises receipt `r` from every aggregate `(p ⋆ r) ⋆ s`, blind to `p`, `s`. -/
def ExcisionDecoder {M : Type u} (op : M → M → M) (r : M) (D : M → M) : Prop :=
  ∀ p s, D (op (op p r) s) = op p s

/-- Some suffix-blind single-cell decoder for `r` exists. -/
def AggExcisable {M : Type u} (op : M → M → M) (r : M) : Prop :=
  ∃ D : M → M, ExcisionDecoder op r D

/-- `r` commutes with every element. -/
def IsCentral {M : Type u} (op : M → M → M) (r : M) : Prop :=
  ∀ x, op r x = op x r

/-- `r` is left-cancellable. -/
def LeftCancel {M : Type u} (op : M → M → M) (r : M) : Prop :=
  ∀ x y, op r x = op r y → x = y

/-- Magma level: with only a left identity, an excision decoder forces
left-cancellation. -/
theorem excisable_left_cancel_of_left_id {M : Type u} (op : M → M → M) (e r : M)
    (he : ∀ a, op e a = a) (h : AggExcisable op r) : LeftCancel op r := by
  obtain ⟨D, hD⟩ := h
  intro x y hxy
  have hx := hD e x
  have hy := hD e y
  simp only [he] at hx hy
  calc x = D (op r x) := hx.symm
    _ = D (op r y) := by rw [hxy]
    _ = y := hy

/-! ## 2. Monoids -/

/-- A monoid given as explicit data (pure `Init` has no `Monoid` class). -/
structure AggMonoid (M : Type u) where
  op : M → M → M
  e : M
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  e_op : ∀ a, op e a = a
  op_e : ∀ a, op a e = a

/-- Two-sided invertibility. -/
def IsUnit {M : Type u} (m : AggMonoid M) (r : M) : Prop :=
  ∃ v, m.op r v = m.e ∧ m.op v r = m.e

/-- Aggregate of a list of cells (right fold). -/
def aggOf {M : Type u} (m : AggMonoid M) : List M → M
  | [] => m.e
  | x :: xs => m.op x (aggOf m xs)

/-- Changed-cell count of one excision on stored aggregate `a`. -/
def cellCost {M : Type u} [DecidableEq M] (D : M → M) (a : M) : Nat :=
  if D a = a then 0 else 1

section General

variable {M : Type u} (m : AggMonoid M)

theorem excisable_left_cancellable {r : M} (h : AggExcisable m.op r) :
    LeftCancel m.op r :=
  excisable_left_cancel_of_left_id m.op m.e r m.e_op h

/-- Any decoder inverts left multiplication by `r` (prefix = identity). -/
theorem decoder_on_receipt_products {r : M} {D : M → M}
    (hD : ExcisionDecoder m.op r D) (x : M) : D (m.op r x) = x := by
  have h := hD m.e x
  simp only [m.e_op] at h
  exact h

/-- Necessity of centrality: `r ⋆ x ⋆ r` has two splits, `e | r | x⋆r` and
`r⋆x | r | e`, so a decoder forces `x ⋆ r = r ⋆ x`. -/
theorem excisable_central {r : M} (h : AggExcisable m.op r) : IsCentral m.op r := by
  obtain ⟨D, hD⟩ := h
  intro x
  have h1 := hD m.e (m.op x r)
  have h2 := hD (m.op r x) m.e
  have hk : m.op (m.op m.e r) (m.op x r) = m.op (m.op (m.op r x) r) m.e := by
    simp only [m.e_op, m.op_e, m.assoc]
  rw [hk, h2] at h1
  simp only [m.e_op, m.op_e] at h1
  exact h1

/-- Canonical decoder: return the unique `y` with `r ⋆ y = a` when one exists. -/
noncomputable def canonicalDecoder (r : M) (a : M) : M :=
  @dite M (∃ y, m.op r y = a) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => a)

theorem canonicalDecoder_receipt {r : M} (hc : LeftCancel m.op r) (x : M) :
    canonicalDecoder m r (m.op r x) = x := by
  have hex : ∃ y, m.op r y = m.op r x := ⟨x, rfl⟩
  unfold canonicalDecoder
  rw [dite_eq_left hex]
  exact hc _ _ (Classical.choose_spec hex)

/-- For central `r`, every aggregate is `r ⋆ (p ⋆ s)`. -/
theorem central_aggregate_eq_receipt_mul {r : M} (hz : IsCentral m.op r) (p s : M) :
    m.op (m.op p r) s = m.op r (m.op p s) := by
  rw [← hz p, m.assoc]

theorem central_cancel_decoder {r : M} (hz : IsCentral m.op r)
    (hc : LeftCancel m.op r) : ExcisionDecoder m.op r (canonicalDecoder m r) := by
  intro p s
  rw [central_aggregate_eq_receipt_mul m hz]
  exact canonicalDecoder_receipt m hc _

/-- **Main theorem.** Suffix-blind single-cell excision of `r` exists iff `r` is
central and left-cancellable. -/
theorem agg_excisable_iff_central_left_cancellable (r : M) :
    AggExcisable m.op r ↔ IsCentral m.op r ∧ LeftCancel m.op r :=
  ⟨fun h => ⟨excisable_central m h, excisable_left_cancellable m h⟩,
   fun ⟨hz, hc⟩ => ⟨canonicalDecoder m r, central_cancel_decoder m hz hc⟩⟩

/-- Uniqueness: all decoders agree on every aggregate. -/
theorem decoder_unique_on_aggregates {r : M} {D₁ D₂ : M → M}
    (h₁ : ExcisionDecoder m.op r D₁) (h₂ : ExcisionDecoder m.op r D₂) (p s : M) :
    D₁ (m.op (m.op p r) s) = D₂ (m.op (m.op p r) s) := by
  rw [h₁, h₂]

theorem unit_left_cancel {r : M} (hu : IsUnit m r) : LeftCancel m.op r := by
  obtain ⟨v, _, hvr⟩ := hu
  intro x y hxy
  have h := congrArg (m.op v) hxy
  rw [← m.assoc, ← m.assoc, hvr, m.e_op, m.e_op] at h
  exact h

/-- Central receipt with a left inverse `v`: the O(1) decoder is one multiplication. -/
theorem left_inverse_central_decoder {r v : M} (hz : IsCentral m.op r)
    (hvr : m.op v r = m.e) : ExcisionDecoder m.op r (m.op v) := by
  intro p s
  show m.op v (m.op (m.op p r) s) = m.op p s
  rw [central_aggregate_eq_receipt_mul m hz, ← m.assoc v, hvr, m.e_op]

/-- For units, excisability reduces exactly to centrality. -/
theorem excisable_unit_iff_central {r : M} (hu : IsUnit m r) :
    AggExcisable m.op r ↔ IsCentral m.op r :=
  ⟨excisable_central m,
   fun hz => (agg_excisable_iff_central_left_cancellable m r).2 ⟨hz, unit_left_cancel m hu⟩⟩

theorem cellCost_le_one [DecidableEq M] (D : M → M) (a : M) : cellCost D a ≤ 1 := by
  unfold cellCost
  split <;> omega

/-- Exact cell cost of a Class-I excision: `0` iff `r` fixes the remaining aggregate,
else `1`; `0` everywhere for the identity; `1` everywhere when `r` has no fixpoint. -/
theorem class1_cell_cost_exact [DecidableEq M] {r : M} {D : M → M}
    (hD : ExcisionDecoder m.op r D) :
    (∀ x, cellCost D (m.op r x) = if m.op r x = x then 0 else 1) ∧
    (r = m.e → ∀ x, cellCost D (m.op r x) = 0) ∧
    ((∀ x, m.op r x ≠ x) → ∀ x, cellCost D (m.op r x) = 1) := by
  have key : ∀ x, cellCost D (m.op r x) = if m.op r x = x then 0 else 1 := by
    intro x
    unfold cellCost
    rw [decoder_on_receipt_products m hD x]
    by_cases h : m.op r x = x
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
  refine ⟨key, ?_, ?_⟩
  · intro hr x
    rw [key, ite_eq_left (by rw [hr, m.e_op])]
  · intro hfree x
    rw [key, ite_eq_right (hfree x)]

/-- Zero cost on every aggregate happens exactly for the identity receipt. -/
theorem cellCost_zero_everywhere_iff_identity [DecidableEq M] {r : M} {D : M → M}
    (hD : ExcisionDecoder m.op r D) :
    (∀ x, cellCost D (m.op r x) = 0) ↔ r = m.e := by
  constructor
  · intro h
    have h0 := h m.e
    rw [(class1_cell_cost_exact m hD).1 m.e] at h0
    by_cases hre : m.op r m.e = m.e
    · rw [m.op_e] at hre
      exact hre
    · rw [ite_eq_right hre] at h0
      exact absurd h0 (by decide)
  · exact (class1_cell_cost_exact m hD).2.1

theorem aggOf_append (l₁ l₂ : List M) :
    aggOf m (l₁ ++ l₂) = m.op (aggOf m l₁) (aggOf m l₂) := by
  induction l₁ with
  | nil => simp only [List.nil_append, aggOf, m.e_op]
  | cons x xs ih => simp only [List.cons_append, aggOf, ih, m.assoc]

/-- Hot == Cold: the O(1) excision of `r` from a stored list aggregate equals the
from-scratch aggregate of the list with that cell removed. -/
theorem hot_eq_cold {r : M} {D : M → M} (hD : ExcisionDecoder m.op r D)
    (l₁ l₂ : List M) : D (aggOf m (l₁ ++ r :: l₂)) = aggOf m (l₁ ++ l₂) := by
  simp only [aggOf_append, aggOf]
  rw [← m.assoc]
  exact hD _ _

/-- A central receipt's position does not matter (order invariance in `r`). -/
theorem central_receipt_position_blind {r : M} (hz : IsCentral m.op r)
    (l₁ l₂ : List M) : aggOf m (l₁ ++ r :: l₂) = m.op r (aggOf m (l₁ ++ l₂)) := by
  simp only [aggOf_append, aggOf]
  rw [← m.assoc, central_aggregate_eq_receipt_mul m hz]

end General

/-! ## 3. Concrete realizability witnesses: Int add, Bool xor, Nat add -/

def intAdd : AggMonoid Int where
  op := fun a b => a + b
  e := 0
  assoc := fun a b c => Int.add_assoc a b c
  e_op := fun a => Int.zero_add a
  op_e := fun a => Int.add_zero a

def natAdd : AggMonoid Nat where
  op := fun a b => a + b
  e := 0
  assoc := fun a b c => Nat.add_assoc a b c
  e_op := fun a => Nat.zero_add a
  op_e := fun a => Nat.add_zero a

def bxor : Bool → Bool → Bool
  | true, b => !b
  | false, b => b

def boolXor : AggMonoid Bool where
  op := bxor
  e := false
  assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  e_op := by intro a; cases a <;> rfl
  op_e := by intro a; cases a <;> rfl

theorem int_decoder : ExcisionDecoder intAdd.op 5 (fun a => a - 5) := by
  intro p s
  show p + 5 + s - 5 = p + s
  omega

/-- Truncated subtraction is exact on aggregates because every aggregate is `≥ 5`. -/
theorem nat_decoder : ExcisionDecoder natAdd.op 5 (fun a => a - 5) := by
  intro p s
  show p + 5 + s - 5 = p + s
  omega

theorem bool_decoder : ExcisionDecoder boolXor.op true (fun a => bxor a true) := by
  intro p s
  cases p <;> cases s <;> rfl

theorem nat_add_five_not_unit : ¬ IsUnit natAdd 5 := by
  rintro ⟨v, h, _⟩
  change 5 + v = 0 at h
  omega

/-- Witnesses: `5 ∈ (Int,+)`, `true ∈ (Bool,xor)`, `5 ∈ (Nat,+)` are excisable;
the Nat witness is not a unit (no inverses needed); concrete decodes. -/
theorem int_xor_nat_witnesses :
    AggExcisable intAdd.op 5 ∧ AggExcisable boolXor.op true ∧
    AggExcisable natAdd.op 5 ∧ ¬ IsUnit natAdd 5 ∧
    (fun a : Int => a - 5) (intAdd.op (intAdd.op (-3) 5) 11) = 8 ∧
    bxor (boolXor.op (boolXor.op true true) false) true = true ∧
    (fun a : Nat => a - 5) (natAdd.op (natAdd.op 3 5) 4) = 7 :=
  ⟨⟨_, int_decoder⟩, ⟨_, bool_decoder⟩, ⟨_, nat_decoder⟩, nat_add_five_not_unit,
   by decide, by decide, by decide⟩

/-- All three witnesses have no fixpoint, so every excision changes exactly 1 cell. -/
theorem witnesses_cell_cost_one :
    (∀ x, cellCost (fun a : Int => a - 5) (intAdd.op 5 x) = 1) ∧
    (∀ x, cellCost (fun a : Bool => bxor a true) (boolXor.op true x) = 1) ∧
    (∀ x, cellCost (fun a : Nat => a - 5) (natAdd.op 5 x) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (class1_cell_cost_exact intAdd int_decoder).2.2 ?_
    intro x h
    change 5 + x = x at h
    omega
  · refine (class1_cell_cost_exact boolXor bool_decoder).2.2 ?_
    intro x h
    cases x <;> exact absurd h (by decide)
  · refine (class1_cell_cost_exact natAdd nat_decoder).2.2 ?_
    intro x h
    change 5 + x = x at h
    omega

/-! ## 4. Obstruction countermodels (necessity is sharp) -/

def natMax : AggMonoid Nat where
  op := fun a b => if a ≤ b then b else a
  e := 0
  assoc := by
    intro a b c
    show (if (if a ≤ b then b else a) ≤ c then c else (if a ≤ b then b else a)) =
      (if a ≤ (if b ≤ c then c else b) then (if b ≤ c then c else b) else a)
    by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;>
      simp only [h1, h2, ite_true, ite_false] <;>
      (repeat' split) <;> omega
  e_op := by
    intro a
    show (if 0 ≤ a then a else 0) = a
    rw [ite_eq_left (Nat.zero_le a)]
  op_e := by
    intro a
    show (if a ≤ 0 then 0 else a) = a
    split <;> omega

/-- Commutative but non-cancellable: `max 3 0 = max 3 1`, so no decoder exists. -/
theorem max_non_cancellable_countermodel :
    IsCentral natMax.op 3 ∧ ¬ LeftCancel natMax.op 3 ∧ ¬ AggExcisable natMax.op 3 := by
  have hnc : ¬ LeftCancel natMax.op 3 := by
    intro h
    have h01 : (0 : Nat) = 1 := h 0 1 (by decide)
    exact absurd h01 (by decide)
  refine ⟨?_, hnc, fun h => hnc (excisable_left_cancellable natMax h)⟩
  intro x
  show (if 3 ≤ x then x else 3) = (if x ≤ 3 then 3 else x)
  by_cases h : x ≤ 3
  · by_cases h' : 3 ≤ x
    · rw [ite_eq_left h', ite_eq_left h]; omega
    · rw [ite_eq_right h', ite_eq_left h]
  · rw [ite_eq_left (by omega), ite_eq_right h]

/-- Integer 2×2 matrices `[[a,b],[c,d]]`. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def Mat2.mul (x y : Mat2) : Mat2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

def mat2Mul : AggMonoid Mat2 where
  op := Mat2.mul
  e := Mat2.one
  assoc := by
    intro x y z
    cases x; cases y; cases z
    simp only [Mat2.mul, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.add_assoc] <;> omega
  e_op := by
    intro x
    cases x
    simp only [Mat2.mul, Mat2.one, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  op_e := by
    intro x
    cases x
    simp only [Mat2.mul, Mat2.one, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Receipt `R = [[1,1],[0,1]]` and probe `P = [[1,0],[1,1]]`. -/
def matR : Mat2 := ⟨1, 1, 0, 1⟩
def matP : Mat2 := ⟨1, 0, 1, 1⟩

theorem mat2_R_left_cancel : LeftCancel mat2Mul.op matR := by
  intro x y h
  change Mat2.mul matR x = Mat2.mul matR y at h
  cases x; cases y
  simp only [Mat2.mul, matR, Mat2.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mat2_R_is_unit : IsUnit mat2Mul matR :=
  ⟨⟨1, -1, 0, 1⟩, by decide, by decide⟩

/-- Cancellable (indeed invertible) but non-central: the aggregate `R⋆P⋆R` splits as
`e | R | P⋆R` and `R⋆P | R | e` with different remainders, so no decoder exists. -/
theorem mat2x2_non_central_countermodel :
    LeftCancel mat2Mul.op matR ∧ IsUnit mat2Mul matR ∧ ¬ IsCentral mat2Mul.op matR ∧
    mat2Mul.op (mat2Mul.op mat2Mul.e matR) (mat2Mul.op matP matR) =
      mat2Mul.op (mat2Mul.op (mat2Mul.op matR matP) matR) mat2Mul.e ∧
    mat2Mul.op mat2Mul.e (mat2Mul.op matP matR) ≠
      mat2Mul.op (mat2Mul.op matR matP) mat2Mul.e ∧
    ¬ AggExcisable mat2Mul.op matR := by
  have hnz : ¬ IsCentral mat2Mul.op matR := fun h => absurd (h matP) (by decide)
  exact ⟨mat2_R_left_cancel, mat2_R_is_unit, hnz, by decide, by decide,
    fun h => hnz (excisable_central mat2Mul h)⟩

/-! ## 5. Honesty boundary for cell cost: a non-unit receipt with a fixpoint -/

def optAdd : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | some _, none => none
  | none, _ => none

/-- `Nat ∪ {∞}` under addition (`none = ∞`). -/
def optNatAdd : AggMonoid (Option Nat) where
  op := optAdd
  e := some 0
  assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp only [optAdd, Nat.add_assoc]
  e_op := by intro a; cases a <;> simp only [optAdd, Nat.zero_add]
  op_e := by intro a; cases a <;> simp only [optAdd, Nat.add_zero]

/-- `some 5` is central, left-cancellable, NOT a unit, hence excisable — yet the
excision of `some 5` from the aggregate `∞` changes 0 cells. So "non-unit ⇒ cost
exactly 1" fails; the sharp rule is the fixpoint test of `class1_cell_cost_exact`. -/
theorem optnat_fixpoint_countermodel :
    IsCentral optNatAdd.op (some 5) ∧ LeftCancel optNatAdd.op (some 5) ∧
    ¬ IsUnit optNatAdd (some 5) ∧ AggExcisable optNatAdd.op (some 5) ∧
    ∀ D, ExcisionDecoder optNatAdd.op (some 5) D →
      cellCost D (optNatAdd.op (some 5) none) = 0 := by
  have hz : IsCentral optNatAdd.op (some 5) := by
    intro x
    cases x <;> simp only [optNatAdd, optAdd, Nat.add_comm]
  have hc : LeftCancel optNatAdd.op (some 5) := by
    intro x y h
    cases x <;> cases y <;>
      simp only [optNatAdd, optAdd, Option.some.injEq, reduceCtorEq] at h ⊢
    all_goals omega
  refine ⟨hz, hc, ?_, (agg_excisable_iff_central_left_cancellable optNatAdd _).2 ⟨hz, hc⟩, ?_⟩
  · rintro ⟨v, h, _⟩
    cases v with
    | none => simp only [optNatAdd, optAdd, reduceCtorEq] at h
    | some v =>
      simp only [optNatAdd, optAdd, Option.some.injEq] at h
      omega
  · intro D hD
    rw [(class1_cell_cost_exact optNatAdd hD).1 none]
    rfl

end V8M03
