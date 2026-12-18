-- SPDX-License-Identifier: Apache-2.0
import Init

namespace JubileeRbaD03

-- Numeric ranks are injective ranks of immutable UTF-8 IDs in a fixed universe.
def canonical (xs : List Nat) : List Nat :=
  xs.mergeSort (fun a b => decide (a ≤ b))

theorem canonical_order (xs : List Nat) :
    (canonical xs).Pairwise (fun a b => decide (a ≤ b) = true) := by
  apply List.pairwise_mergeSort
  · intro a b c
    simp
    omega
  · intro a b
    simp
    omega

theorem hot_cold {xs cold : List Nat} (live : Nat → Bool)
    (p : (xs.filter live).Perm cold) :
    canonical (xs.filter live) = canonical cold := by
  apply List.Perm.eq_of_pairwise _ (canonical_order _) (canonical_order _)
  · exact (List.mergeSort_perm _ _).trans (p.trans (List.mergeSort_perm _ _).symm)
  · intro a b _ _ hab hba
    simp at hab hba
    omega

theorem sticky (claim dead peerDead : Bool) (h : dead = true) :
    (claim && !(dead || peerDead)) = false := by simp [h]

theorem sum_perm {xs ys : List Int} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ij => exact ih.trans ij

theorem ticks_hot_cold {xs cold : List Nat} (live : Nat → Bool) (tick : Nat → Int)
    (p : (xs.filter live).Perm cold) :
    ((xs.filter live).map tick).sum = (cold.map tick).sum :=
  sum_perm (p.map tick)

def cap : Int := 72057594037927935
def good (x : Int) := -cap ≤ x ∧ x ≤ cap

theorem bounds (xs : List Int) (h : ∀ x ∈ xs, good x) :
    -((xs.length : Int) * cap) ≤ xs.sum ∧ xs.sum ≤ (xs.length : Int) * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.length_cons, List.sum_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    unfold good at hx
    omega

def accumulate : List Int → BitVec 64
  | [] => 0
  | x :: xs => BitVec.ofInt 64 x + accumulate xs

theorem repr_exact (xs : List Int) : accumulate xs = BitVec.ofInt 64 xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [accumulate, ih, List.sum_cons, BitVec.ofInt_add]

-- Applies also to a prefix or reduction subtree after arbitrary permutation.
theorem hereditary64 {xs ys zs : List Int} (perm : xs.Perm ys) (sub : zs.Sublist ys)
    (len : xs.length ≤ 64) (h : ∀ x ∈ xs, good x)
    (b : Int) (hb : -2305843009213693952 ≤ b ∧ b ≤ 2305843009213693952) :
    (BitVec.ofInt 64 b + accumulate zs).toInt = b + zs.sum := by
  have hl := sub.length_le
  have he := perm.length_eq
  have hz := bounds zs (fun a ha => h a (perm.mem_iff.mpr (sub.subset ha)))
  unfold cap at hz
  rw [repr_exact, ← BitVec.ofInt_add]
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · change -9223372036854775808 ≤ b + zs.sum
    omega
  · change b + zs.sum < 9223372036854775808
    omega

-- Terminal node 0. E is the viable subgraph, with one edge for each emitted
-- token, including EOS. Dead nodes have already been removed.
inductive Path (E : Nat → Nat → Prop) : Nat → Nat → Prop where
  | done : Path E 0 0
  | more {q r n} : E q r → Path E r n → Path E q (n+1)

structure Cert (E : Nat → Nat → Prop) (d : Nat → Nat) : Prop where
  sink : d 0 = 0
  lower : ∀ q r, E q r → d q ≤ d r + 1
  witness : ∀ q, q ≠ 0 → ∃ r, E q r ∧ d q = d r + 1

variable {E : Nat → Nat → Prop} {d : Nat → Nat}

theorem minimal (c : Cert E d) {q n} (p : Path E q n) : d q ≤ n := by
  induction p with
  | done => exact Nat.le_of_eq c.sink
  | more h _ ih => exact Nat.le_trans (c.lower _ _ h) (Nat.succ_le_succ ih)

theorem complete (c : Cert E d) (n q : Nat) (h : d q ≤ n) : Path E q (d q) := by
  by_cases t : q = 0
  · rw [t, c.sink]
    exact .done
  induction n generalizing q with
  | zero =>
    obtain ⟨r, _, eq⟩ := c.witness q t
    omega
  | succ n ih =>
    obtain ⟨r, edge, eq⟩ := c.witness q t
    rw [eq]
    apply Path.more edge
    by_cases hr : r = 0
    · rw [hr, c.sink]
      exact .done
    exact ih r (by omega) hr

theorem viable_iff (c : Cert E d) (r budget : Nat) :
    d r + 1 ≤ budget ↔ ∃ n, Path E r n ∧ n + 1 ≤ budget := by
  constructor
  · intro h
    exact ⟨d r, complete c (d r) r (Nat.le_refl _), h⟩
  · rintro ⟨n, p, hn⟩
    exact Nat.le_trans (Nat.succ_le_succ (minimal c p)) hn

theorem nonblocking (c : Cert E d) {q b : Nat} (n : q ≠ 0) (h : d q ≤ b) :
    ∃ r, E q r ∧ d r + 1 ≤ b := by
  obtain ⟨r, e, eq⟩ := c.witness q n
  exact ⟨r, e, by omega⟩

-- The score key embeds numerical order and reverse ID. Upper bounds on
-- the two disjoint parts suffice for a global upper bound.
theorem split_max {α : Type} (special allowed : α → Prop) (key : α → Nat) (w : α)
    (valid : allowed w)
    (a : ∀ i, allowed i → special i → key i ≤ key w)
    (b : ∀ i, allowed i → ¬special i → key i ≤ key w) :
    allowed w ∧ ∀ i, allowed i → key i ≤ key w := by
  refine ⟨valid, ?_⟩
  intro i hi
  by_cases h : special i
  · exact a i hi h
  · exact b i hi h

#print axioms hot_cold
#print axioms sticky
#print axioms ticks_hot_cold
#print axioms hereditary64
#print axioms viable_iff
#print axioms nonblocking
#print axioms split_max

end JubileeRbaD03
