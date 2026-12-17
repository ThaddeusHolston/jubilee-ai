import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
V4-M15. Use the type of *visible* positions as the index. Each comparison
keeps this nonempty type fixed. Values can be any shared real scalar column.
-/
set_option autoImplicit false
noncomputable section
namespace ProtectedAttention

section Visible
variable {I : Type} [Fintype I]

def mass (s : I → ℝ) : ℝ := ∑ i, Real.exp (s i)

def softmax (s : I → ℝ) (i : I) : ℝ := Real.exp (s i) / mass s

def readout (s v : I → ℝ) : ℝ := ∑ i, softmax s i * v i

def Safe (s t : I → ℝ) : Prop := ∀ v, readout s v = readout t v

theorem safe_iff_weights (s t : I → ℝ) : Safe s t ↔ softmax s = softmax t := by
  classical
  constructor
  · intro h
    funext j
    simpa [readout] using h (fun i => if i = j then 1 else 0)
  · intro h v
    simp only [readout, h]

variable [Nonempty I]

theorem mass_pos (s : I → ℝ) : 0 < mass s :=
  Finset.sum_pos (fun i _ => Real.exp_pos (s i)) Finset.univ_nonempty

theorem softmax_iff_shift (s t : I → ℝ) :
    softmax s = softmax t ↔ ∃ c : ℝ, ∀ i, t i = s i + c := by
  have hs := (mass_pos s).ne'
  have ht := (mass_pos t).ne'
  constructor
  · intro h
    obtain ⟨j⟩ := ‹Nonempty I›
    have ratio (i : I) : Real.exp (t i - s i) = mass t / mass s := by
      rw [Real.exp_sub, div_eq_div_iff (Real.exp_pos _).ne' hs]
      have e := (div_eq_div_iff hs ht).mp (congrFun h i)
      exact e.symm.trans (mul_comm _ _)
    refine ⟨t j - s j, fun i => ?_⟩
    have eq := Real.exp_injective ((ratio i).trans (ratio j).symm)
    linarith
  · rintro ⟨c, shift⟩
    have hm : mass t = mass s * Real.exp c := by
      simp only [mass, shift, Real.exp_add, Finset.sum_mul]
    funext i
    unfold softmax
    rw [hm, shift, Real.exp_add, mul_div_mul_right _ _ (Real.exp_pos c).ne']

theorem safe_iff_offsets (s t : I → ℝ) :
    Safe s t ↔ ∀ i j, t i - s i = t j - s j := by
  rw [safe_iff_weights, softmax_iff_shift]
  constructor
  · rintro ⟨c, h⟩ i j
    rw [h i, h j]
    ring
  · intro h
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨t j - s j, fun i => by linarith [h i j]⟩

/-- A failed certificate has a one-hot separating value column. -/
theorem spike_separates (s t : I → ℝ) [DecidableEq I]
    (i j : I) (bad : t i - s i ≠ t j - s j) :
    ∃ k, readout s (fun p => if p = k then 1 else 0) ≠
      readout t (fun p => if p = k then 1 else 0) := by
  by_contra! same
  have eq : softmax s = softmax t := by
    funext k
    simpa [readout] using same k
  exact bad ((safe_iff_offsets s t).mp ((safe_iff_weights s t).mpr eq) i j)

theorem one_visible [Subsingleton I] (s t : I → ℝ) : Safe s t := by
  exact (safe_iff_offsets s t).mpr (fun i j => by rw [Subsingleton.elim i j])

end Visible

/-! The two visible keys are false (first) and true (second). -/
def row (z : ℝ) (i : Bool) : ℝ := if i then 0 else z

theorem row_safe_iff (z : ℝ) : Safe (row 0) (row z) ↔ z = 0 := by
  constructor
  · intro h
    simpa [row] using (safe_iff_offsets _ _).mp h false true
  · rintro rfl v
    rfl

theorem row_read (z x y : ℝ) :
    readout (row z) (fun i => if i then y else x) =
      (Real.exp z * x + y) / (Real.exp z + 1) := by
  simp [readout, softmax, mass, row, add_comm (1 : ℝ)]
  ring

/-- The first prefix has only one visible key. -/
theorem first_prefix (z : ℝ) :
    readout (fun _ : Unit => z) (fun _ => 1) = 1 := by
  simp [readout, softmax, mass, (Real.exp_pos z).ne']

def firstLayer (z : ℝ) := readout (row z) (row 1)
def nextLayer (z : ℝ) :=
  readout (row 0) (fun i => if i then firstLayer z else 1)

/-- For two keys, a single distinct-valued column already separates the shift. -/
theorem two_values_iff (z x y : ℝ) :
    readout (row z) (fun i => if i then y else x) =
      readout (row 0) (fun i => if i then y else x) ↔ z = 0 ∨ x = y := by
  rw [row_read, row_read, Real.exp_zero, div_eq_div_iff
    (by linarith [Real.exp_pos z]) (by norm_num)]
  constructor
  · intro h
    have zero : (Real.exp z - 1) * (x - y) = 0 := by linarith only [h]
    rcases mul_eq_zero.mp zero with he | hv
    · left
      exact Real.exp_injective ((sub_eq_zero.mp he).trans Real.exp_zero.symm)
    · exact Or.inr (sub_eq_zero.mp hv)
  · rintro (rfl | rfl)
    · rw [Real.exp_zero]
    · ring

theorem first_formula (z : ℝ) : firstLayer z = Real.exp z / (Real.exp z + 1) := by
  change readout (row z) (fun i => if i then 0 else 1) = _
  rw [row_read, mul_one, add_zero]

theorem next_formula (z : ℝ) : nextLayer z = (1 + firstLayer z) / 2 := by
  unfold nextLayer
  rw [row_read, Real.exp_zero]
  ring

def bit (a : Bool) : ℝ := if a then 1 else 0

/-- Two immutable normalized tokens, with values (1,0). Query A and key B
are appended after normalization. The old dot product is zero. -/
def mixed (a b : Bool) (i : Bool) : ℝ := bit a * (if i then 0 else bit b)

theorem two_owners :
    mixed false false = row 0 ∧ mixed true false = row 0 ∧
    mixed false true = row 0 ∧ mixed true true = row 1 ∧
    ¬ Safe (row 0) (mixed true true) ∧
    firstLayer 0 = 1 / 2 ∧ firstLayer 0 < firstLayer 1 ∧
    nextLayer 0 = 3 / 4 ∧ nextLayer 0 < nextLayer 1 := by
  have pair : mixed true true = row 1 := by funext i; simp [mixed, bit, row]
  have base : firstLayer 0 = 1 / 2 := by rw [first_formula, Real.exp_zero]; ring
  have drift : firstLayer 0 < firstLayer 1 := by
    rw [base, first_formula, lt_div_iff₀ (by linarith [Real.exp_pos 1])]
    have gt := Real.exp_lt_exp.mpr (show (0:ℝ) < 1 by norm_num)
    rw [Real.exp_zero] at gt
    linarith
  refine ⟨?_, ?_, ?_, pair, ?_, base, drift, ?_, ?_⟩
  · funext i; simp [mixed, bit, row]
  · funext i; simp [mixed, bit, row]
  · funext i; simp [mixed, bit, row]
  · rw [pair, row_safe_iff]; norm_num
  · rw [next_formula, base]; ring
  · rw [next_formula, next_formula]; linarith

/-- Exact normalized token inputs are e₁ and e₂. Each has mean square 1/2.
Read the first coordinate for V and the added K, the second for the added Q. -/
def token (i d : Bool) : ℝ := if i = d then 1 else 0

theorem frozen_projection (a b : Bool) :
    (∀ i, (token i false ^ 2 + token i true ^ 2) / 2 + 1 / 2 = 1) ∧
    (fun i => token i false) = row 1 ∧
    (fun i => (bit a * token true true) * (bit b * token i false)) = mixed a b ∧
    (∀ i, (bit a * token false true) * (bit b * token i false) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> norm_num [token]
  · funext i; cases i <;> simp [token, row]
  · funext i; cases i <;> simp [token, mixed]
  · intro i; simp [token]

/-- Singletons suffice when there is no larger nonempty survivor set. -/
theorem singleton_boundary {O I : Type} [Fintype I] (f : Finset O → I → ℝ)
    (good : ∀ a, Safe (f ∅) (f {a})) (S : Finset O) (small : S.card ≤ 1) :
    Safe (f ∅) (f S) := by
  rcases S.eq_empty_or_nonempty with eq | ⟨a,ha⟩
  · rw [eq]; exact fun _ => rfl
  · have e : S = {a} := by
      ext x
      rw [Finset.mem_singleton]
      exact ⟨fun hx => Finset.card_le_one.mp small x hx a ha, fun hx => hx.symm ▸ ha⟩
    rw [e]
    exact good a

/-- With a survivor-dependent query gate, even pair tests can miss a triple. -/
def gated (a b c : Bool) := row ((bit a * bit c) * bit b)

theorem gated_triple :
    (∀ a b c, (a = false ∨ b = false ∨ c = false) → gated a b c = row 0) ∧
    ¬ Safe (row 0) (gated true true true) := by
  constructor
  · intro a b c off
    rcases off with rfl | rfl | rfl <;> simp [gated, bit]
  · simp [gated, bit, row_safe_iff]

/-- Four distinct owners in one extra scalar direction. Membership order A B C D. -/
def cross (a b c d : Bool) := row ((bit a - bit d) * (bit b - bit c))

theorem two_deletions :
    cross true true true true = row 0 ∧
    cross false true true true = row 0 ∧ cross true false true true = row 0 ∧
    cross true true false true = row 0 ∧ cross true true true false = row 0 ∧
    cross true false false false = row 0 ∧ cross false true false false = row 0 ∧
    cross false false true false = row 0 ∧ cross false false false true = row 0 ∧
    cross false false false false = row 0 ∧
    ¬ Safe (row 0) (cross true true false false) := by
  simp [cross, bit, row_safe_iff]

/-- If empty, singletons, full and all single deletions pass, a failing
survivor must contain at least two owners and omit at least two. -/
theorem four_minimal {O I : Type} [Fintype I] [DecidableEq O]
    (f : Finset O → I → ℝ) (U S : Finset O) (sub : S ⊆ U)
    (tests : ∀ T ⊆ U, T.card ≤ 1 ∨ (U \ T).card ≤ 1 → Safe (f ∅) (f T))
    (bad : ¬ Safe (f ∅) (f S)) : 4 ≤ U.card := by
  have h : ¬ (S.card ≤ 1 ∨ (U \ S).card ≤ 1) := fun h => bad (tests S sub h)
  have e := Finset.card_sdiff_add_card_eq_card sub
  omega

/-! All survivor sets. A single head, one fixed input and visible row.
Bias, base projections and each owner's additive increments are immutable. -/
section Growth
variable {O I D : Type} [Fintype D]

structure Head (O I D : Type) where
  bias : I → ℝ
  q₀ : D → ℝ
  k₀ : I → D → ℝ
  q : O → D → ℝ
  k : O → I → D → ℝ

def score (h : Head O I D) (S : Finset O) (i : I) : ℝ :=
  h.bias i + ∑ d, (h.q₀ d + ∑ a ∈ S, h.q a d) * (h.k₀ i d + ∑ a ∈ S, h.k a i d)

variable [DecidableEq O] (h : Head O I D)

def inc (a : O) (S : Finset O) (i : I) := score h (insert a S) i - score h S i

def interaction (a b : O) (i : I) : ℝ :=
  ∑ d, (h.q a d * h.k b i d + h.q b d * h.k a i d)

/-- Both orientations of the cross term count together. -/
theorem inc_insert (a b : O) (S : Finset O) (ha : a ∉ S) (hb : b ∉ S)
    (ab : a ≠ b) (i : I) :
    inc h a (insert b S) i = inc h a S i + interaction h a b i := by
  have hf : a ∉ insert b S := by simp [ab, ha]
  simp only [inc, score, interaction, Finset.sum_insert hf, Finset.sum_insert ha,
    Finset.sum_insert hb, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

variable [Fintype I] [Nonempty I]

def Checks (g : Finset O → I → ℝ) : Prop :=
  (∀ a, Safe (g ∅) (g {a})) ∧ (∀ a b, a ≠ b → Safe (g ∅) (g {a,b}))

theorem checks_iff_interactions :
    Checks (score h) ↔
    (∀ a, Safe (score h ∅) (score h {a})) ∧
    (∀ a b, a ≠ b → ∀ i j, interaction h a b i = interaction h a b j) := by
  have calcPair (a b : O) (ab : a ≠ b) (i : I) :
      score h {a,b} i - score h {b} i =
      score h {a} i - score h ∅ i + interaction h a b i :=
    inc_insert h a b ∅ (Finset.notMem_empty _) (Finset.notMem_empty _) ab i
  constructor
  · rintro ⟨sing, pair⟩
    refine ⟨sing, ?_⟩
    intro a b ab i j
    linarith only [calcPair a b ab i, calcPair a b ab j,
      (safe_iff_offsets _ _).mp (sing a) i j, (safe_iff_offsets _ _).mp (sing b) i j,
      (safe_iff_offsets _ _).mp (pair a b ab) i j]
  · rintro ⟨sing, mix⟩
    refine ⟨sing, ?_⟩
    intro a b ab
    apply (safe_iff_offsets _ _).mpr
    intro i j
    linarith only [calcPair a b ab i, calcPair a b ab j,
      (safe_iff_offsets _ _).mp (sing a) i j, (safe_iff_offsets _ _).mp (sing b) i j,
      mix a b ab i j]

theorem all_survivors_iff :
    (∀ S, Safe (score h ∅) (score h S)) ↔ Checks (score h) := by
  constructor
  · intro all
    exact ⟨fun a => all {a}, fun a b _ => all {a,b}⟩
  · intro good
    obtain ⟨sing, mix⟩ := (checks_iff_interactions h).mp good
    have step (a : O) (i j : I) (S : Finset O) (ha : a ∉ S) :
        inc h a S i = inc h a S j := by
      induction S using Finset.induction_on with
      | empty => exact (safe_iff_offsets _ _).mp (sing a) i j
      | @insert b S hb ih =>
        simp only [Finset.mem_insert, not_or] at ha
        rw [inc_insert h a b S ha.2 hb ha.1, inc_insert h a b S ha.2 hb ha.1,
          ih ha.2, mix a b ha.1 i j]
    intro S
    apply (safe_iff_offsets _ _).mpr
    intro i j
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have e := step a i j S ha
      unfold inc at e
      linarith only [e, ih]

/-- A hot set of survivors after any sequence of possibly overlapping batch
deletions agrees with filtering by their union. -/
theorem hot_eq_cold (S : Finset O) (ds : List (Finset O)) :
    ds.foldl (fun live drop => live \ drop) S = S \ ds.foldr (· ∪ ·) ∅ := by
  induction ds generalizing S with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, List.foldr_cons, ih]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]

theorem deletion_safe (good : Checks (score h)) (S : Finset O) (ds : List (Finset O)) :
    Safe (score h ∅) (score h (ds.foldl (fun live drop => live \ drop) S)) :=
  (all_survivors_iff h).mpr good _

end Growth

/-! Lower bound. Restrict to two visible tokens and n additive coordinates.
Each upper-triangular entry is an independently assignable real coefficient.
The observation at S is the whole row (poly c S, 0). -/
section Price
variable {O : Type} [LinearOrder O]

abbrev Term (O : Type) [LinearOrder O] := {p : O × O // p.1 ≤ p.2}

/-- Diagonals name singletons, strict increases name unordered pairs. -/
theorem priced_upper {I D : Type} [Fintype I] [Nonempty I] [Fintype D] (h : Head O I D) :
    (∀ S, Safe (score h ∅) (score h S)) ↔
    ∀ p : Term O, Safe (score h ∅) (score h {p.val.1,p.val.2}) := by
  constructor
  · exact fun all p => all _
  · intro good
    apply (all_survivors_iff h).mpr
    constructor
    · intro a
      simpa using good ⟨(a,a), le_refl _⟩
    · intro a b _
      rcases le_total a b with h₁|h₂
      · exact good ⟨(a,b), h₁⟩
      · rw [Finset.pair_comm]
        exact good ⟨(b,a), h₂⟩

/-- Two copies of the upper triangle form a square plus a second diagonal. -/
def twiceTerms (O : Type) [LinearOrder O] : Term O × Bool ≃ (O × O) ⊕ O where
  toFun
    | (⟨(a,b),_⟩,false) => Sum.inl (a,b)
    | (⟨(a,b),_⟩,true) => if a = b then Sum.inr a else Sum.inl (b,a)
  invFun
    | Sum.inl (a,b) =>
      if h : a ≤ b then (⟨(a,b),h⟩,false) else (⟨(b,a),le_of_not_ge h⟩,true)
    | Sum.inr a => (⟨(a,a),le_refl _⟩,true)
  left_inv := by
    rintro ⟨⟨⟨a,b⟩,hab⟩,z⟩
    change a ≤ b at hab
    cases z
    · simp [hab]
    · rcases hab.eq_or_lt with eq | lt
      · subst b; simp
      · simp [lt.ne, not_le.mpr lt]
  right_inv := by
    rintro (⟨a,b⟩ | a)
    · by_cases h : a ≤ b
      · simp [h]
      · simp [h, (lt_of_not_ge h).ne]
    · simp

theorem test_count (O : Type) [LinearOrder O] [Fintype O] :
    Fintype.card (Term O) * 2 = Fintype.card O * (Fintype.card O + 1) := by
  simpa only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, mul_add, mul_one]
    using Fintype.card_congr (twiceTerms O)

def entry (c : Term O → ℝ) (a b : O) :=
  if h : a ≤ b then c ⟨(a,b),h⟩ else 0

def poly (c : Term O → ℝ) (S : Finset O) := ∑ a ∈ S, ∑ b ∈ S, entry c a b

def triangular (c : Term O → ℝ) : Head O Bool O where
  bias := fun _ => 0
  q₀ := fun _ => 0
  k₀ := fun _ _ => 0
  q := fun a d => if a = d then 1 else 0
  k := fun b i d => if i then 0 else entry c d b

theorem triangular_realizes [Fintype O] (c : Term O → ℝ) (S : Finset O) :
    score (triangular c) S = row (poly c S) := by
  funext i
  cases i with
  | true => simp [score, triangular, row]
  | false =>
    simp [score, triangular, row, poly, ite_mul]

theorem poly_injective : Function.Injective (poly (O := O)) := by
  intro c e h
  have diag (a : O) : entry c a a = entry e a a := by
    simpa [poly] using congrFun h {a}
  funext t
  rcases t with ⟨⟨a,b⟩,hab⟩
  change a ≤ b at hab
  rcases hab.eq_or_lt with eq | lt
  · subst b
    simpa [entry] using diag a
  · have test := congrFun h {a,b}
    simp only [poly, Finset.sum_insert (show a ∉ ({b} : Finset O) by simp [lt.ne]),
      Finset.sum_singleton, diag] at test
    have low (x : Term O → ℝ) : entry x b a = 0 := by simp [entry, not_le.mpr lt]
    have high : entry c a b = entry e a b := by linarith only [test, low c, low e]
    simpa [entry, lt.le] using high

variable {P : Type}

def observe (tests : P → Finset O) : (Term O → ℝ) →ₗ[ℝ] (P → ℝ) where
  toFun c p := poly c (tests p)
  map_add' c e := by
    funext p
    simp only [poly, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold entry
    split <;> simp
  map_smul' r c := by
    funext p
    simp only [poly, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    unfold entry
    split <;> simp

/-- If fewer sets are inspected there exists a real additive head giving
exactly the zero logits on all of them but a changed protected output elsewhere.
In an adaptive audit, take the sets on the all-zero transcript. -/
theorem too_few_tests [Fintype O] [Fintype P] (tests : P → Finset O)
    (few : Fintype.card P < Fintype.card (Term O)) :
    ∃ h : Head O Bool O, score h ∅ = row 0 ∧
      (∀ p, score h (tests p) = row 0) ∧ ∃ S, ¬ Safe (score h ∅) (score h S) := by
  have fail : ¬ Function.Injective (observe tests) := by
    intro hin
    have dim := LinearMap.finrank_le_finrank_of_injective hin
    rw [Module.finrank_pi, Module.finrank_pi] at dim
    exact (not_le.mpr few) dim
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨c,e,heq,hne⟩ := fail
  have zero : observe tests (c - e) = 0 := by rw [map_sub, heq, sub_self]
  have nonzero : ∃ S, poly (c - e) S ≠ 0 := by
    by_contra! hall
    apply hne
    apply sub_eq_zero.mp
    apply poly_injective
    funext S
    rw [hall]
    simp [poly, entry]
  obtain ⟨S, hS⟩ := nonzero
  have base : score (triangular (c-e)) ∅ = row 0 := by simp [triangular_realizes, poly]
  refine ⟨triangular (c-e), base, ?_, S, ?_⟩
  · intro p
    rw [triangular_realizes]
    exact congrArg row (show poly (c-e) (tests p) = 0 from congrFun zero p)
  · rw [base, triangular_realizes, row_safe_iff]
    exact hS

/-- The seed's stricter promise gives the auditor all singleton logits for free.
Below n(n-1)/2 *additional* sets an undetected head still exists. -/
theorem too_few_after_singletons [Fintype O] [Fintype P] (tests : P → Finset O)
    (few : Fintype.card P * 2 < Fintype.card O * (Fintype.card O - 1)) :
    ∃ h : Head O Bool O, score h ∅ = row 0 ∧
      (∀ a, score h {a} = row 0) ∧ (∀ p, score h (tests p) = row 0) ∧
      ∃ a b, a ≠ b ∧ ¬ Safe (score h ∅) (score h {a,b}) := by
  let probes : P ⊕ O → Finset O := Sum.elim tests (fun a => {a})
  have bound : Fintype.card (P ⊕ O) < Fintype.card (Term O) := by
    rw [Fintype.card_sum]
    have count := test_count O
    rw [Nat.mul_add, Nat.mul_one] at count
    rw [Nat.mul_sub, Nat.mul_one] at few
    omega
  obtain ⟨h, base, ok, S, bad⟩ := too_few_tests probes bound
  have single (a : O) : score h {a} = row 0 := ok (Sum.inr a)
  refine ⟨h, base, single, fun p => ok (Sum.inl p), ?_⟩
  by_contra! pairs
  apply bad
  apply (all_survivors_iff h).mpr _ S
  refine ⟨?_, pairs⟩
  intro a
  rw [single, base]
  exact fun _ => rfl

end Price
end ProtectedAttention

#print axioms ProtectedAttention.safe_iff_weights
#print axioms ProtectedAttention.mass_pos
#print axioms ProtectedAttention.softmax_iff_shift
#print axioms ProtectedAttention.safe_iff_offsets
#print axioms ProtectedAttention.spike_separates
#print axioms ProtectedAttention.one_visible
#print axioms ProtectedAttention.row_safe_iff
#print axioms ProtectedAttention.row_read
#print axioms ProtectedAttention.first_prefix
#print axioms ProtectedAttention.two_values_iff
#print axioms ProtectedAttention.first_formula
#print axioms ProtectedAttention.next_formula
#print axioms ProtectedAttention.two_owners
#print axioms ProtectedAttention.frozen_projection
#print axioms ProtectedAttention.singleton_boundary
#print axioms ProtectedAttention.gated_triple
#print axioms ProtectedAttention.two_deletions
#print axioms ProtectedAttention.four_minimal
#print axioms ProtectedAttention.inc_insert
#print axioms ProtectedAttention.checks_iff_interactions
#print axioms ProtectedAttention.all_survivors_iff
#print axioms ProtectedAttention.hot_eq_cold
#print axioms ProtectedAttention.deletion_safe
#print axioms ProtectedAttention.priced_upper
#print axioms ProtectedAttention.test_count
#print axioms ProtectedAttention.triangular_realizes
#print axioms ProtectedAttention.poly_injective
#print axioms ProtectedAttention.too_few_tests
#print axioms ProtectedAttention.too_few_after_singletons
