-- SPDX-License-Identifier: Apache-2.0
import Init
set_option autoImplicit false

/-!
# JubileeArgusD04 — Exact-Integer Retrieval (`D04 ARGUS`), D07 BLAS Containment &
#                   Certified Interval-Bounded `gate36` Soundness

Pure-`Init` Lean 4 formalization (`import Init`, zero Mathlib, `0` sorry, `0` custom axioms).
Verifies:
  1. Overflow-free reduction-tree invariance for `Q30` and `Q15` exact-integer dot products
     (`silicon`, `mul16`, `q15`).
  2. Deterministic total-order tie-breaking, sticky `C*` ID & role anti-resurrection, and
     `Hot == Cold` permutation invariance (`tieInvariant`, `sticky`, `roleSticky`,
     `stickyPerm`, `hotCold`, `allPermutations`).
  3. Exact interval pruning soundness, RNE rounding, BM25 `Q24` overflow freedom,
     `gate36` MAD arithmetic, and exact rational RRF invariance (`prune`, `nearestEven`,
     `bm25Fits`, `margin36`, `madFits`, `rrfFits`, `rrfInvariant`, `identicalMetric`).
  4. D07 Exact-Integer BLAS Containment bounds (`q15_dgemv_exact_bound`,
     `q15_dgemv_int16_exact_bound`, `q7_sgemv_exact_bound`,
     `q7_sgemv_int8_chunk1024_exact_bound`).
  5. Certified Interval-Bounded `gate36` soundness (`interval_fast_reject_sound`,
     `interval_abs_diff_bounds`, `interval_gate_admit_sound`, `interval_gate_reject_sound`).
-/

namespace JubileeArgusD04

abbrev Pair := Int × Int

def dot : List Pair → Int
  | [] => 0
  | (x, y) :: t => x * y + dot t

def energy : List Pair → Int
  | [] => 0
  | (x, y) :: t => x * x + y * y + energy t

theorem sq (x : Int) : 0 ≤ x * x := by
  simpa [Int.pow_succ] using Int.sq_nonneg x

theorem twoProduct (x y : Int) :
    -(x * x + y * y) ≤ 2 * (x * y) ∧ 2 * (x * y) ≤ x * x + y * y := by
  have hp := sq (x + y)
  have hm := sq (x - y)
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm y x] at hp hm
  omega

theorem dotBound (xs : List Pair) : -(energy xs) ≤ 2 * dot xs ∧ 2 * dot xs ≤ energy xs := by
  induction xs with
  | nil => simp [dot, energy]
  | cons p xs ih =>
    obtain ⟨x, y⟩ := p
    have h := twoProduct x y
    simp only [dot, energy]
    omega

theorem appendLaws (xs ys : List Pair) :
    dot (xs ++ ys) = dot xs + dot ys ∧ energy (xs ++ ys) = energy xs + energy ys := by
  induction xs with
  | nil => simp [dot, energy]
  | cons p xs ih => simp [dot, energy, ih.1, ih.2, Int.add_assoc]

theorem permLaws {xs ys : List Pair} (h : xs.Perm ys) :
    dot xs = dot ys ∧ energy xs = energy ys := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons x _ ih => simp [dot, energy, ih.1, ih.2]
  | swap x y l => simp only [dot, energy]; omega
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1, ih.2.trans jh.2⟩

inductive Tree where
  | empty
  | leaf (x y : Int)
  | node (l r : Tree)

def flat : Tree → List Pair
  | .empty => []
  | .leaf x y => [(x, y)]
  | .node l r => flat l ++ flat r

def run : Tree → BitVec 64
  | .empty => BitVec.ofInt 64 0
  | .leaf x y => BitVec.ofInt 64 x * BitVec.ofInt 64 y
  | .node l r => run l + run r

def Fits (z : Int) : Prop := -9223372036854775808 ≤ z ∧ z < 9223372036854775808

def Safe : Tree → Prop
  | .empty => True
  | .leaf x y => Fits (x * y)
  | .node l r => Safe l ∧ Safe r ∧ Fits (dot (flat l) + dot (flat r))

theorem runEq (t : Tree) : run t = BitVec.ofInt 64 (dot (flat t)) := by
  induction t with
  | empty => rfl
  | leaf x y => simp only [run, flat, dot, Int.add_zero, BitVec.ofInt_mul]
  | node l r hl hr => simp only [run, flat, (appendLaws _ _).1, hl, hr, BitVec.ofInt_add]

def cap : Int := 2 * 1073741888 * 1073741888

theorem fitsDot (xs : List Pair) (h : energy xs ≤ cap) : Fits (dot xs) := by
  have b := dotBound xs
  unfold cap at h
  unfold Fits
  omega

theorem everyNode (t : Tree) (h : energy (flat t) ≤ cap) : Safe t := by
  induction t with
  | empty => trivial
  | leaf x y =>
    simpa [Safe, flat, dot] using fitsDot _ h
  | node l r hl hr =>
    have f := fitsDot _ h
    simp only [flat, (appendLaws _ _).1, (appendLaws _ _).2] at h f
    have u := dotBound (flat l)
    have v := dotBound (flat r)
    exact ⟨hl (by omega), hr (by omega), f⟩

theorem silicon (xs : List Pair) (t : Tree) (p : (flat t).Perm xs)
    (h : energy xs ≤ cap) : Safe t ∧ (run t).toInt = dot xs := by
  have a := permLaws p
  refine ⟨everyNode t (a.2 ▸ h : energy (flat t) ≤ cap), ?_⟩
  rw [runEq, a.1]
  have f := fitsDot _ h
  exact BitVec.toInt_ofInt_eq_self (by decide) f.1 f.2

def widen (b : BitVec 16) : BitVec 64 := BitVec.ofInt 64 b.toInt

theorem mul16 (a b : BitVec 16) : (widen a * widen b).toInt = a.toInt * b.toInt ∧
    (a.toInt * b.toInt).natAbs ≤ 1073741824 := by
  have small (x : BitVec 16) : x.toInt.natAbs ≤ 32768 := by
    have l := BitVec.le_toInt x
    have u := BitVec.toInt_lt (x := x)
    change -32768 ≤ x.toInt at l
    change x.toInt < 32768 at u
    omega
  have hb : (a.toInt * b.toInt).natAbs ≤ 1073741824 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (small a) (small b)
  refine ⟨?_, hb⟩
  unfold widen
  rw [← BitVec.ofInt_mul]
  have fb : Fits (a.toInt * b.toInt) := by unfold Fits; omega
  exact BitVec.toInt_ofInt_eq_self (by decide) fb.1 fb.2

theorem q15Energy (xs : List Pair)
    (h : ∀ p ∈ xs, p.1.natAbs ≤ 32768 ∧ p.2.natAbs ≤ 32768) :
    energy xs ≤ 2147483648 * (xs.length : Int) := by
  induction xs with
  | nil => simp [energy]
  | cons p xs ih =>
    obtain ⟨x, y⟩ := p
    have hs (a : Int) (ha : a.natAbs ≤ 32768) : a * a ≤ 1073741824 := by
      rw [← Int.natAbs_mul_self]
      have u : a.natAbs * a.natAbs ≤ 1073741824 := Nat.mul_le_mul ha ha
      omega
    have hu := hs x (h (x, y) (by simp)).1
    have hv := hs y (h (x, y) (by simp)).2
    have ht := ih (fun p hp => h p (by simp [hp]))
    simp only [energy, List.length_cons]
    omega

theorem q15 (xs : List Pair) (t : Tree) (p : (flat t).Perm xs)
    (h : ∀ z ∈ xs, z.1.natAbs ≤ 32768 ∧ z.2.natAbs ≤ 32768) (d : xs.length ≤ 4096) :
    Safe t ∧ (run t).toInt = dot xs ∧ (dot xs).natAbs ≤ 4398046511104 := by
  have e := q15Energy xs h
  have b := dotBound xs
  have s := silicon xs t p (by unfold cap; omega)
  exact ⟨s.1, s.2, by omega⟩

-- Nat is the canonical lexicographic ordinal of a unique UTF-8 ID.
abbrev Key := Int × Nat

def before (a b : Key) : Bool := decide (a.1 > b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

def rank (xs : List Key) : List Key := xs.mergeSort before

theorem sorted (xs : List Key) :
    (rank xs).Pairwise (fun a b => before a b = true) := by
  apply List.pairwise_mergeSort
  · intro a b c ab bc
    simp only [before, decide_eq_true_eq] at *
    omega
  · intro a b
    simp only [before, Bool.or_eq_true, decide_eq_true_eq]
    omega

theorem tieInvariant {xs ys : List Key} (p : xs.Perm ys) : rank xs = rank ys := by
  refine List.Perm.eq_of_pairwise ?_ (sorted xs) (sorted ys) ?_
  · intro a b _ _ ab ba
    simp only [before, decide_eq_true_eq] at ab ba
    apply Prod.ext <;> omega
  · exact (List.mergeSort_perm xs before).trans (p.trans (List.mergeSort_perm ys before).symm)

def hot : List Nat → List Nat → List Nat
  | [], rows => rows
  | k :: ks, rows => hot ks (rows.filter (fun i => i != k))

theorem hotFilter (dead rows : List Nat) :
    hot dead rows = rows.filter (fun i => !(dead.contains i)) := by
  induction dead generalizing rows with
  | nil =>
    rw [hot]
    symm
    apply List.filter_eq_self.mpr
    simp
  | cons k ks ih =>
    rw [hot, ih, List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases h : i = k <;> simp [h, Bool.and_comm]

theorem sticky (i : Nat) (dead rows : List Nat) (h : i ∈ dead) :
    i ∉ hot dead (i :: rows) := by
  simp [hotFilter, h]

def serve (rows : List Nat) : List Nat := (rank (rows.map (fun i => ((0 : Int), i)))).map Prod.snd

def live (role : Nat → Nat) (ids roles : List Nat) (i : Nat) : Bool :=
  !(ids.contains i) && !(roles.contains (role i))

theorem roleSticky (role : Nat → Nat) (ids roles : List Nat) (i j : Nat)
    (same : role i = role j) :
    live role (i :: ids) (role i :: roles) j = false := by
  simp [live, same]

theorem projectErase (role : Nat → Nat) (ids roles rows : List Nat) (i : Nat) :
    (rows.filter (live role ids roles)).filter
      (fun j => !(decide (j = i)) && !(decide (role j = role i))) =
    rows.filter (live role (i :: ids) (role i :: roles)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro j _
  simp [live, Bool.and_assoc, Bool.and_left_comm]

theorem stickyPerm {β : Type} (role : Nat → Nat) (ids roles rows cold : List Nat)
    (i : Nat) (obs : List Nat → β)
    (p : (rows.filter (live role (i :: ids) (role i :: roles))).Perm cold) :
    obs (serve ((rows.filter (live role ids roles)).filter
      (fun j => !(decide (j = i)) && !(decide (role j = role i))))) =
    obs (serve cold) := by
  rw [projectErase]
  unfold serve
  rw [tieInvariant (p.map (fun j => ((0 : Int), j)))]

theorem hotCold {β : Type} (obs : List Nat → β) (dead rows cold : List Nat)
    (p : (rows.filter (fun i => !(dead.contains i))).Perm cold) :
    obs (serve (hot dead rows)) = obs (serve cold) := by
  rw [hotFilter]
  unfold serve
  rw [tieInvariant (p.map (fun i => ((0 : Int), i)))]

theorem allPermutations (score : List Nat → Nat → Int) (dead rows cold : List Nat)
    (p : (rows.filter (fun i => !(dead.contains i))).Perm cold) (k : Nat) :
    (rank ((hot dead rows).map (fun i => (score (serve (hot dead rows)) i, i)))).take k =
    (rank (cold.map (fun i => (score (serve cold) i, i)))).take k := by
  have he := hotCold (fun s => s) dead rows cold p
  change serve (hot dead rows) = serve cold at he
  rw [he, hotFilter, tieInvariant (p.map (fun i => (score (serve cold) i, i)))]

-- A pruned row is strictly dominated by all k lower-bound witnesses,
-- including at the boundary where an omitted equal SID score would be wrong.
theorem prune (s upper lower : Int) (u : s ≤ upper) (h : upper < lower)
    (k : Nat) (witness : List Key) (size : witness.length = k)
    (bounds : ∀ p ∈ witness, lower ≤ p.1) (sid : Nat) :
    (witness.filter (fun p => before p (s, sid))).length = k := by
  have he : (witness.filter (fun p => before p (s, sid))) = witness := by
    apply List.filter_eq_self.mpr
    intro p hp
    have hb := bounds p hp
    simp only [before, decide_eq_true_eq]
    omega
  rw [he, size]

def roundQR (q r d : Int) : Int :=
  if r > d - r ∨ (r = d - r ∧ q % 2 = 1) then q + 1 else q

theorem nearestEven (q r d : Int) :
    let n := roundQR q r d
    ((n = q ∧ 2 * r ≤ d) ∨ (n = q + 1 ∧ d ≤ 2 * r)) ∧ (2 * r = d → n % 2 = 0) := by
  simp only [roundQR]
  split <;> omega

theorem bm25Fits (n dl total f : Nat) (hn : n ≤ 10000000) (hl : dl ≤ 1000000)
    (ht : total ≤ 10000000000000) (hf : f ≤ 3) :
    let b := 20 * f * total
    let d := (8 * f + 3) * total + 9 * n * dl
    b ≤ 600000000000000 ∧ d ≤ 360000000000000 ∧
    ∀ r : Nat, r < d → 2 * r + b < 9223372036854775808 := by
  have u := Nat.mul_le_mul (show 20 * f ≤ 60 by omega) ht
  have v := Nat.mul_le_mul (show 8 * f + 3 ≤ 27 by omega) ht
  have w := Nat.mul_le_mul (show 9 * n ≤ 90000000 by omega) hl
  dsimp
  refine ⟨u, by omega, ?_⟩
  intro r hr
  omega

theorem margin36 (t m d : Int) :
    (2000000 * (2 * t - m) ≥ 3 * max (1482600 * d) (4 * 68719476736)) ↔
    (10000 * (2 * t - m) ≥ 22239 * d ∧ 1000000 * (2 * t - m) ≥ 6 * 68719476736) := by
  omega

theorem madFits (top med2 mad4 : Int) (ht : top.natAbs ≤ 68719493120)
    (hm : med2.natAbs ≤ 137438986240) (hd : 0 ≤ mad4 ∧ mad4 ≤ 549755944960) :
    Fits (2000000 * (2 * top - med2)) ∧ Fits (3 * max (1482600 * mad4) 274877906944) := by
  unfold Fits
  omega

def fractionBefore (a b : Nat → Nat) (i j : Nat) : Bool :=
  decide (a j * b i < a i * b j ∨ (a j * b i = a i * b j ∧ i ≤ j))

theorem scaleOrder (u v s i j : Nat) (hs : 0 < s) :
    (u * s < v * s ∨ (u * s = v * s ∧ i ≤ j)) ↔ (u < v ∨ (u = v ∧ i ≤ j)) := by
  have x := Nat.mul_le_mul_right_iff (n := u) (m := v) hs
  have y := Nat.mul_le_mul_right_iff (n := v) (m := u) hs
  omega

theorem fractionTrans (a b : Nat → Nat) (pos : ∀ i, 0 < b i) (i j k : Nat)
    (ij : fractionBefore a b i j = true) (jk : fractionBefore a b j k = true) :
    fractionBefore a b i k = true := by
  simp only [fractionBefore, decide_eq_true_eq] at ij jk ⊢
  have x := (scaleOrder _ _ _ _ _ (pos k)).mpr ij
  have y := (scaleOrder _ _ _ _ _ (pos i)).mpr jk
  apply (scaleOrder _ _ _ _ _ (pos j)).mp
  simp only [Nat.mul_comm, Nat.mul_left_comm] at x y ⊢
  omega

theorem fractionSorted (a b : Nat → Nat) (pos : ∀ i, 0 < b i) (xs : List Nat) :
    (xs.mergeSort (fractionBefore a b)).Pairwise (fun i j => fractionBefore a b i j = true) := by
  apply List.pairwise_mergeSort (fractionTrans a b pos)
  intro i j
  simp only [fractionBefore, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem rrfInvariant (a b : Nat → Nat) (pos : ∀ i, 0 < b i)
    {xs ys : List Nat} (p : xs.Perm ys) (k : Nat) :
    (xs.mergeSort (fractionBefore a b)).take k = (ys.mergeSort (fractionBefore a b)).take k := by
  apply congrArg (List.take k)
  refine List.Perm.eq_of_pairwise ?_ (fractionSorted a b pos xs) (fractionSorted a b pos ys) ?_
  · intro i j _ _ ij ji
    simp only [fractionBefore, decide_eq_true_eq] at ij ji
    omega
  · exact (List.mergeSort_perm xs _).trans (p.trans (List.mergeSort_perm ys _).symm)

theorem rrfFits (a b : Nat) (ha : a ≤ 262140) (hb : b ≤ 131070 * 131070) :
    a * b < 9223372036854775808 := by
  have h := Nat.mul_le_mul ha hb
  omega

-- Discrete relevance at each position, not a floating NDCG computation.
-- Any deterministic aggregation using identical ordered masks and IDCG inputs agrees.
abbrev Judgments := List (Nat × Nat)

theorem identicalMetric {β : Type} (metric : Judgments → β)
    (x y : Judgments) (h : decide (x = y) = true) : metric x = metric y :=
  congrArg metric (of_decide_eq_true h)

-- ============================================================================
-- D07 Exact-Integer BLAS Containment Theorems (IEEE-754 binary64 & binary32)
-- ============================================================================

/-- Symmetric `Q15` (`[-32767, 32767]`) dot products of length `d ≤ 8_389_120` stay
    strictly below `2^53`, guaranteeing `0`-ULP exactness under IEEE-754 `binary64`
    DGEMV across all reduction trees and FMA schedules. -/
theorem q15_dgemv_exact_bound (d : Nat) (hd : d ≤ 8389120) :
    d * (32767 * 32767) < 2 ^ 53 := by
  have h : d * (32767 * 32767) ≤ 8389120 * (32767 * 32767) :=
    Nat.mul_le_mul_right (32767 * 32767) hd
  omega

/-- Full two's-complement `int16` (`[-32768, 32767]`) dot products of length
    `d ≤ 8_388_608` stay within `[-2^53, 2^53]`, guaranteeing `0`-ULP exactness
    under IEEE-754 `binary64` DGEMV (covering `MAX_D = 4096` with `>2000×` margin). -/
theorem q15_dgemv_int16_exact_bound (d : Nat) (hd : d ≤ 8388608) :
    d * (32768 * 32768) ≤ 2 ^ 53 := by
  have h : d * (32768 * 32768) ≤ 8388608 * (32768 * 32768) :=
    Nat.mul_le_mul_right (32768 * 32768) hd
  omega

/-- Symmetric `Q7` (`[-127, 127]`) dot products of length `d ≤ 1040` stay strictly
    below `2^24`, guaranteeing `0`-ULP exactness under CPU IEEE-754 `binary32` SGEMV. -/
theorem q7_sgemv_exact_bound (d : Nat) (hd : d ≤ 1040) :
    d * (127 * 127) < 2 ^ 24 := by
  have h : d * (127 * 127) ≤ 1040 * (127 * 127) :=
    Nat.mul_le_mul_right (127 * 127) hd
  omega

/-- Full two's-complement `int8` (`[-128, 127]`) chunks of width `d ≤ 1024` stay within
    `[-2^24, 2^24]`, guaranteeing `0`-ULP exactness per `1024`-dim CPU `binary32` slice. -/
theorem q7_sgemv_int8_chunk1024_exact_bound (d : Nat) (hd : d ≤ 1024) :
    d * (128 * 128) ≤ 2 ^ 24 := by
  have h : d * (128 * 128) ≤ 1024 * (128 * 128) :=
    Nat.mul_le_mul_right (128 * 128) hd
  omega

-- ============================================================================
-- Certified Interval-Bounded `gate36` Soundness Theorems
-- ============================================================================

/-- If the upper bound `u_max` on all `Q36` scores is below `0.35 * Q`, then `top`
    cannot admit on either the `high` (`0.56 * Q`) or `medium` (`0.35 * Q`) branch. -/
theorem interval_fast_reject_sound (top u_max : Int)
    (hle : top ≤ u_max) (hcut : 100 * u_max < 35 * 68719476736) :
    100 * top < 35 * 68719476736 ∧ ¬ (100 * top ≥ 56 * 68719476736) := by
  omega

/-- Exact interval enclosure of `|2 * s - m|` given `L ≤ s ≤ U` and `m_lo ≤ m ≤ m_hi`. -/
theorem interval_abs_diff_bounds
    (L s U m_lo m m_hi : Int)
    (hs : L ≤ s ∧ s ≤ U) (hm : m_lo ≤ m ∧ m ≤ m_hi) :
    let lo_diff := 2 * L - m_hi
    let hi_diff := 2 * U - m_lo
    let d_lo := max 0 (max lo_diff (-hi_diff))
    let d_hi := max (Int.natAbs lo_diff : Int) (Int.natAbs hi_diff : Int)
    0 ≤ d_lo ∧ d_lo ≤ (Int.natAbs (2 * s - m) : Int) ∧
      (Int.natAbs (2 * s - m) : Int) ≤ d_hi := by
  omega

/-- Certified interval admit: if `m_lo ≤ m ≤ m_hi`, `d_lo ≤ d ≤ d_hi`, and the
    pessimistic upper-interval MAD-z test passes (`m_hi`, `d_hi`), then exact
    `gate36` MAD-z admission holds unconditionally. -/
theorem interval_gate_admit_sound
    (top m_lo m m_hi d_lo d d_hi : Int)
    (hm : m_lo ≤ m ∧ m ≤ m_hi) (hd : d_lo ≤ d ∧ d ≤ d_hi)
    (hAdmit : 2000000 * (2 * top - m_hi) ≥ 3 * max (1482600 * d_hi) (4 * 68719476736)) :
    2000000 * (2 * top - m) ≥ 3 * max (1482600 * d) (4 * 68719476736) := by
  omega

/-- Certified interval reject: if `m_lo ≤ m ≤ m_hi`, `d_lo ≤ d ≤ d_hi`, and the
    optimistic lower-interval MAD-z test fails (`m_lo`, `d_lo`), then exact
    `gate36` MAD-z admission is impossible. -/
theorem interval_gate_reject_sound
    (top m_lo m m_hi d_lo d d_hi : Int)
    (hm : m_lo ≤ m ∧ m ≤ m_hi) (hd : d_lo ≤ d ∧ d ≤ d_hi)
    (hReject : 2000000 * (2 * top - m_lo) < 3 * max (1482600 * d_lo) (4 * 68719476736)) :
    ¬ (2000000 * (2 * top - m) ≥ 3 * max (1482600 * d) (4 * 68719476736)) := by
  omega

end JubileeArgusD04

#print axioms JubileeArgusD04.silicon
#print axioms JubileeArgusD04.mul16
#print axioms JubileeArgusD04.q15
#print axioms JubileeArgusD04.tieInvariant
#print axioms JubileeArgusD04.sticky
#print axioms JubileeArgusD04.roleSticky
#print axioms JubileeArgusD04.stickyPerm
#print axioms JubileeArgusD04.hotCold
#print axioms JubileeArgusD04.allPermutations
#print axioms JubileeArgusD04.prune
#print axioms JubileeArgusD04.nearestEven
#print axioms JubileeArgusD04.bm25Fits
#print axioms JubileeArgusD04.margin36
#print axioms JubileeArgusD04.madFits
#print axioms JubileeArgusD04.rrfFits
#print axioms JubileeArgusD04.rrfInvariant
#print axioms JubileeArgusD04.identicalMetric
#print axioms JubileeArgusD04.q15_dgemv_exact_bound
#print axioms JubileeArgusD04.q15_dgemv_int16_exact_bound
#print axioms JubileeArgusD04.q7_sgemv_exact_bound
#print axioms JubileeArgusD04.q7_sgemv_int8_chunk1024_exact_bound
#print axioms JubileeArgusD04.interval_fast_reject_sound
#print axioms JubileeArgusD04.interval_abs_diff_bounds
#print axioms JubileeArgusD04.interval_gate_admit_sound
#print axioms JubileeArgusD04.interval_gate_reject_sound
