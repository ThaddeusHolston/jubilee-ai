import Init

/-!
# V8-M29 — Pillar O5: pure-`Init` kernel-proved `OPT(200, 2) = 15`

Backend `pure_init` (Lean 4.36.0, no Mathlib), `autoImplicit false`, `-DwarningAsError=true`.
No proof holes, no custom axioms, no compiler-trusted kernel bypass, no
implementation overrides, no `unsafe`, no `partial`.

## Model (stated explicitly; nothing beyond it is claimed)

* Skills `0, …, n-1`; EXACTLY two faults `x < y` (`d = 2`); `C(n, 2)` hypotheses.
* A rollout pools a set `S` of skills and answers the OR trigger `S x || S y` (non-destructive:
  pools never change the baseline). A deterministic adaptive strategy is a finite binary tree
  (`ORTree`, pools = ARBITRARY subsets); its cost is its depth (worst-case rollouts).
* `OptLE n k` : some strategy of depth `≤ k` localizes every pair `x < y < n`.

## Results

* **Upper (interval OR-Bellman certificate).** `polT_correct_and_depth`: for ANY choice rule,
  a `feasT` certificate for the interval state `T(s, r)` yields an interval-pool strategy of
  depth `≤ k` recovering every consistent pair. `feas_200_kernel_cert`: the 84-entry choice
  table certifies `T(200, 0)` with 15 rollouts (kernel `decide`).
* **Lower (any binary questions).** `count_le_pow`: a depth-`k` tree with ARBITRARY Boolean
  questions decodes at most `2^k` distinct hypotheses; `C(200, 2) = 19900 > 2^14`.
* **Exact.** `opt_200_2_eq_15_exact`: `OptLE 200 15 ∧ ¬ OptLE 200 14` (Upper == Lower == 15 =
  `⌈log₂ 19900⌉`), and `opt_200_2_least`: `OptLE 200 k ↔ 15 ≤ k` for every `k`.
* **IT + 1 separation.** `opt_6_2_exceeds_it_bound`: `OPT(6, 2) = 5` although
  `⌈log₂ 15⌉ = 4`, and arbitrary (non-OR) binary questions DO reach 4 — so the gap is caused
  by the OR trigger, not by counting.
* **Obstruction.** `two_param_nd_insufficient_countermodel`: two states with the same
  `(n, d) = (6, 2)` have exact optima 5 and 3, so NO function `V(n, d)` is an exact Bellman
  value; the state must carry the positive-pool structure (`T(s, r)` / `P` blocks).
* **Countermodels.** `and_trigger_countermodel` (AND semantics breaks the certified strategy),
  `countermodel_budget_14`.

## Scope boundary (zero overclaim)

`OPT(n, 2)` for `n ∉ {6, 10, 200}` is NOT claimed. The interval family `T/P` is an upper-bound
model only (it is not claimed optimal for other `n`). "At most two faults", `d ≥ 3`, noisy
rollouts, destructive pools and randomized strategies are outside this module. The Hwang GBS
worst case 16 on `(200, 2)` is an EMPIRICAL CPU fact (`verify.py`), not a Lean theorem; the
v7 peel budget 18 is the arithmetic value `2⌈log₂ 200⌉ + 2`.
Part C (`GTree`, `polP`, `polT`, `feasT`, the 84-entry table) is synthesized from the Stage-1
scout V8-C05 and re-checked standalone here.
-/

set_option autoImplicit false

namespace Jubilee.V8.M29

/-! ## Part A. Arbitrary binary-question strategies and the counting lower bound -/

/-- A deterministic adaptive strategy with ARBITRARY Boolean questions on hypotheses. -/
inductive QTree (α : Type) where
  | leaf (a : α)
  | ask (q : α → Bool) (yes no : QTree α)

namespace QTree

/-- The answer the strategy outputs when the hidden hypothesis is `h`. -/
def decode {α : Type} (h : α) : QTree α → α
  | leaf a => a
  | ask q t f => if q h = true then decode h t else decode h f

/-- Worst-case number of questions. -/
def depth {α : Type} : QTree α → Nat
  | leaf _ => 0
  | ask _ t f => max (depth t) (depth f) + 1

end QTree

/-- Pairwise-distinct list (self-contained, no library `Nodup` API needed). -/
def Distinct {α : Type} : List α → Prop
  | [] => True
  | a :: l => a ∉ l ∧ Distinct l

theorem distinct_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, Distinct l → Distinct (l.filter p)
  | [], _ => True.intro
  | a :: l, ⟨ha, hl⟩ => by
      cases hp : p a
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
        exact distinct_filter p l hl
      · simp only [List.filter_cons, hp, ↓reduceIte]
        exact ⟨fun hm => ha (List.mem_filter.1 hm).1, distinct_filter p l hl⟩

theorem len_filter_split {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun a => !p a)).length = l.length
  | [] => rfl
  | a :: l => by
      have ih := len_filter_split p l
      cases hp : p a
      · simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
      · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega

theorem filter_congr' {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = q a) → l.filter p = l.filter q
  | [], _ => rfl
  | a :: l, h => by
      have ih := filter_congr' p q l (fun b hb => h b (by simp [hb]))
      have ha := h a (by simp)
      simp only [List.filter_cons, ha, ih]

theorem distinct_le_one {α : Type} (a : α) :
    ∀ l : List α, Distinct l → (∀ h ∈ l, h = a) → l.length ≤ 1
  | [], _, _ => Nat.zero_le _
  | [_], _, _ => Nat.le_refl _
  | b :: c :: l, ⟨hb, _⟩, hall => by
      exfalso
      apply hb
      have e1 := hall b (by simp)
      have e2 := hall c (by simp)
      rw [e1, ← e2]
      simp

/-- **Counting lower bound (any binary questions).** A strategy of depth `k` that decodes every
hypothesis of a duplicate-free list correctly can only do so for at most `2^k` hypotheses. -/
theorem count_le_pow {α : Type} : ∀ (t : QTree α) (l : List α), Distinct l →
    (∀ h ∈ l, QTree.decode h t = h) → l.length ≤ 2 ^ QTree.depth t
  | .leaf a, l, hd, hc => by
      have h1 := distinct_le_one a l hd (fun h hm => by
        have e := hc h hm
        simp only [QTree.decode] at e
        exact e.symm)
      simp only [QTree.depth, Nat.pow_zero]
      exact h1
  | .ask q t f, l, hd, hc => by
      have h1 := count_le_pow t (l.filter q) (distinct_filter q l hd) (fun h hm => by
        have hm' := List.mem_filter.1 hm
        have e := hc h hm'.1
        simp only [QTree.decode, hm'.2, ↓reduceIte] at e
        exact e)
      have h2 := count_le_pow f (l.filter (fun a => !q a)) (distinct_filter _ l hd) (fun h hm => by
        have hm' := List.mem_filter.1 hm
        have hq : q h = false := by
          have z := hm'.2
          revert z
          cases q h <;> simp
        have e := hc h hm'.1
        simp only [QTree.decode, hq, Bool.false_eq_true, ↓reduceIte] at e
        exact e)
      have hs := len_filter_split q l
      have p1 : 2 ^ QTree.depth t ≤ 2 ^ max (QTree.depth t) (QTree.depth f) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have p2 : 2 ^ QTree.depth f ≤ 2 ^ max (QTree.depth t) (QTree.depth f) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      simp only [QTree.depth, Nat.pow_succ]
      omega

/-! ## Part B. The hypothesis space: all pairs `x < y < n` -/

/-- Triangular numbers: `tri n = C(n, 2)`. -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => n + tri n

/-- `row y k = [(k-1, y), …, (0, y)]`. -/
def row (y : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => (k, y) :: row y k

/-- Every pair `x < y < n`, each exactly once. -/
def pairsUpTo : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => row n n ++ pairsUpTo n

theorem mem_row {y : Nat} : ∀ {k : Nat} {p : Nat × Nat}, p ∈ row y k → p.1 < k ∧ p.2 = y
  | 0, _, h => by simp [row] at h
  | k + 1, p, h => by
      simp only [row, List.mem_cons] at h
      rcases h with h | h
      · subst h; exact ⟨Nat.lt_succ_self _, rfl⟩
      · have r := mem_row h
        exact ⟨Nat.lt_succ_of_lt r.1, r.2⟩

theorem mem_pairs : ∀ {n : Nat} {p : Nat × Nat}, p ∈ pairsUpTo n → p.1 < p.2 ∧ p.2 < n
  | 0, _, h => by simp [pairsUpTo] at h
  | n + 1, p, h => by
      simp only [pairsUpTo, List.mem_append] at h
      rcases h with h | h
      · have r := mem_row h
        omega
      · have r := mem_pairs h
        omega

theorem distinct_row (y : Nat) : ∀ k, Distinct (row y k)
  | 0 => True.intro
  | k + 1 => ⟨fun h => Nat.lt_irrefl k (mem_row h).1, distinct_row y k⟩

theorem distinct_append {α : Type} : ∀ (l1 l2 : List α), Distinct l1 → Distinct l2 →
    (∀ a ∈ l1, a ∉ l2) → Distinct (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: l1, l2, ⟨ha, h1⟩, h2, hdis => by
      show a ∉ l1 ++ l2 ∧ Distinct (l1 ++ l2)
      refine ⟨?_, distinct_append l1 l2 h1 h2 (fun b hb => hdis b (by simp [hb]))⟩
      intro hm
      rcases List.mem_append.1 hm with h | h
      · exact ha h
      · exact hdis a (by simp) h

theorem distinct_pairs : ∀ n, Distinct (pairsUpTo n)
  | 0 => True.intro
  | n + 1 => distinct_append (row n n) (pairsUpTo n) (distinct_row n n) (distinct_pairs n)
      (fun _ h1 h2 => by
        have r1 := mem_row h1
        have r2 := mem_pairs h2
        omega)

theorem len_row (y : Nat) : ∀ k, (row y k).length = k
  | 0 => rfl
  | k + 1 => by simp only [row, List.length_cons, len_row y k]

theorem len_pairs : ∀ n, (pairsUpTo n).length = tri n
  | 0 => rfl
  | n + 1 => by simp only [pairsUpTo, List.length_append, len_row, len_pairs n, tri]

set_option maxRecDepth 4096 in
theorem tri_200 : tri 200 = 19900 := by decide

theorem tri_6 : tri 6 = 15 := by decide

/-- **Information-theoretic floor for ANY binary questions.** -/
theorem lower_any_questions (n : Nat) (t : QTree (Nat × Nat))
    (hc : ∀ x y, x < y → y < n → QTree.decode (x, y) t = (x, y)) :
    tri n ≤ 2 ^ QTree.depth t := by
  have h := count_le_pow t (pairsUpTo n) (distinct_pairs n) (fun p hp => by
    obtain ⟨x, y⟩ := p
    have r := mem_pairs hp
    exact hc x y r.1 r.2)
  rw [len_pairs] at h
  exact h

/-- `⌈log₂ C(200, 2)⌉ = 15`: `2^14 < 19900 ≤ 2^15`. -/
theorem it_bound_200 : 2 ^ 14 < tri 200 ∧ tri 200 ≤ 2 ^ 15 := by
  rw [tri_200]; decide

/-- **Lower == 15 for every strategy with arbitrary binary questions.** -/
theorem pair_lower_200 (t : QTree (Nat × Nat))
    (hc : ∀ x y, x < y → y < 200 → QTree.decode (x, y) t = (x, y)) : 15 ≤ QTree.depth t := by
  have h := lower_any_questions 200 t hc
  rw [tri_200] at h
  by_cases hd : 15 ≤ QTree.depth t
  · exact hd
  · have hp : 2 ^ QTree.depth t ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
    have e : (2 : Nat) ^ 14 = 16384 := by decide
    omega

/-! ## Part C. OR-pool strategies (arbitrary subsets) -/

/-- The OR trigger of a pool `S` on a fault pair. -/
def orQ (S : Nat → Bool) (p : Nat × Nat) : Bool := S p.1 || S p.2

/-- Deterministic adaptive OR-pool strategy; pools are ARBITRARY subsets of skills. -/
inductive ORTree where
  | done (x y : Nat)
  | ask (S : Nat → Bool) (yes no : ORTree)

namespace ORTree

def run (x y : Nat) : ORTree → Nat × Nat
  | done u v => (u, v)
  | ask S t f => if orQ S (x, y) = true then run x y t else run x y f

def depth : ORTree → Nat
  | done _ _ => 0
  | ask _ t f => max (depth t) (depth f) + 1

/-- Every OR-pool strategy is a binary-question strategy. -/
def toQ : ORTree → QTree (Nat × Nat)
  | done u v => .leaf (u, v)
  | ask S t f => .ask (orQ S) (toQ t) (toQ f)

theorem run_toQ (x y : Nat) : ∀ t : ORTree, run x y t = QTree.decode (x, y) (toQ t)
  | done _ _ => rfl
  | ask S t f => by simp only [run, toQ, QTree.decode, run_toQ x y t, run_toQ x y f]

theorem depth_toQ : ∀ t : ORTree, QTree.depth (toQ t) = depth t
  | done _ _ => rfl
  | ask _ t f => by simp only [toQ, QTree.depth, depth, depth_toQ t, depth_toQ f]

end ORTree

/-- Solvability of a hypothesis predicate `C` by OR-pool strategies within `k` rollouts. -/
def Solves (C : Nat → Nat → Prop) (k : Nat) : Prop :=
  ∃ t : ORTree, ORTree.depth t ≤ k ∧ ∀ x y, C x y → ORTree.run x y t = (x, y)

/-- `OptLE n k`: two faults among `n` skills, no prior information, `≤ k` OR rollouts. -/
def OptLE (n k : Nat) : Prop := Solves (fun x y => x < y ∧ y < n) k

theorem optLE_mono {n k k' : Nat} (h : OptLE n k) (hk : k ≤ k') : OptLE n k' := by
  obtain ⟨t, hd, hc⟩ := h
  exact ⟨t, Nat.le_trans hd hk, hc⟩

theorem or_lower (n : Nat) (t : ORTree)
    (hc : ∀ x y, x < y → y < n → ORTree.run x y t = (x, y)) : tri n ≤ 2 ^ ORTree.depth t := by
  have h := lower_any_questions n (ORTree.toQ t) (fun x y h1 h2 => by
    rw [← ORTree.run_toQ]; exact hc x y h1 h2)
  rw [ORTree.depth_toQ] at h
  exact h

/-! ## Part D. Interval OR-Bellman upper bound (synthesized from Stage-1 scout V8-C05)

States on interval blocks: `T(lo, m, hi)` (`lo ≤ x < m`, `x < y < hi`: at least one fault in
`S = [lo, m)`, the other in `[lo, hi)`) and `P` (one fault per block). Tests on `S` take a
prefix of `S`, tests on `R = [m, hi)` a SUFFIX of `R`, so every pool is one interval. -/

inductive GTree where
  | done (x y : Nat)
  | ask (a b : Nat) (yes no : GTree)

namespace GTree

/-- OR rollout on the interval pool `[a, b)`. -/
def orHit (x y a b : Nat) : Bool :=
  (decide (a ≤ x) && decide (x < b)) || (decide (a ≤ y) && decide (y < b))

def run (x y : Nat) : GTree → Nat × Nat
  | done u v => (u, v)
  | ask a b t f => if orHit x y a b = true then run x y t else run x y f

def depth : GTree → Nat
  | done _ _ => 0
  | ask _ _ t f => max (depth t) (depth f) + 1

theorem orHit_true {x y a b : Nat} (h : orHit x y a b = true) :
    (a ≤ x ∧ x < b) ∨ (a ≤ y ∧ y < b) := by
  simp only [orHit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

theorem orHit_false {x y a b : Nat} (h : ¬ orHit x y a b = true) :
    ¬ (a ≤ x ∧ x < b) ∧ ¬ (a ≤ y ∧ y < b) := by
  simp only [orHit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩

theorem depth_le_of {a b : Nat} {t f : GTree} {k : Nat} (ht : depth t ≤ k) (hf : depth f ≤ k) :
    depth (ask a b t f) ≤ k + 1 := by
  simp only [depth]; exact Nat.succ_le_succ (Nat.max_le.2 ⟨ht, hf⟩)

/-- Interval pools are OR pools. -/
def intervalSet (a b : Nat) : Nat → Bool := fun i => decide (a ≤ i) && decide (i < b)

def toOR : GTree → ORTree
  | done u v => .done u v
  | ask a b t f => .ask (intervalSet a b) (toOR t) (toOR f)

theorem run_toOR (x y : Nat) : ∀ g : GTree, run x y g = ORTree.run x y (toOR g)
  | done _ _ => rfl
  | ask a b t f => by
      have e : orQ (intervalSet a b) (x, y) = orHit x y a b := rfl
      simp only [run, toOR, ORTree.run, e, run_toOR x y t, run_toOR x y f]

theorem depth_toOR : ∀ g : GTree, ORTree.depth (toOR g) = depth g
  | done _ _ => rfl
  | ask _ _ t f => by simp only [toOR, ORTree.depth, depth, depth_toOR t, depth_toOR f]

/-- Bipartite family `P`: halve the first block until it is a point, then the second. -/
def polP : Nat → Nat → Nat → Nat → Nat → GTree
  | 0, lo1, _, lo2, _ => done lo1 lo2
  | k + 1, lo1, hi1, lo2, hi2 =>
      if 2 ≤ hi1 - lo1 then
        ask lo1 (lo1 + (hi1 - lo1) / 2) (polP k lo1 (lo1 + (hi1 - lo1) / 2) lo2 hi2)
          (polP k (lo1 + (hi1 - lo1) / 2) hi1 lo2 hi2)
      else if 2 ≤ hi2 - lo2 then
        ask lo2 (lo2 + (hi2 - lo2) / 2) (polP k lo1 hi1 lo2 (lo2 + (hi2 - lo2) / 2))
          (polP k lo1 hi1 (lo2 + (hi2 - lo2) / 2) hi2)
      else done lo1 lo2

theorem polP_depth : ∀ (k lo1 hi1 lo2 hi2 : Nat), depth (polP k lo1 hi1 lo2 hi2) ≤ k
  | 0, _, _, _, _ => Nat.le_refl _
  | k + 1, lo1, hi1, lo2, hi2 => by
      simp only [polP]
      split
      · exact depth_le_of (polP_depth k _ _ _ _) (polP_depth k _ _ _ _)
      · split
        · exact depth_le_of (polP_depth k _ _ _ _) (polP_depth k _ _ _ _)
        · exact Nat.zero_le _

/-- **Bipartite correctness.** With `|block1| ≤ 2^k1`, `|block2| ≤ 2^k2`, `k1 + k2 ≤ k`,
`polP` recovers every pair `x ∈ block1`, `y ∈ block2`. -/
theorem polP_correct (k : Nat) : ∀ (k1 k2 lo1 hi1 lo2 hi2 x y : Nat), k1 + k2 ≤ k →
    hi1 - lo1 ≤ 2 ^ k1 → hi2 - lo2 ≤ 2 ^ k2 → lo1 ≤ x → x < hi1 → hi1 ≤ lo2 → lo2 ≤ y →
    y < hi2 → run x y (polP k lo1 hi1 lo2 hi2) = (x, y) := by
  induction k with
  | zero =>
      intro k1 k2 lo1 hi1 lo2 hi2 x y hk w1 w2 a1 a2 a3 a4 a5
      have e1 : k1 = 0 := by omega
      have e2 : k2 = 0 := by omega
      subst e1; subst e2
      simp only [Nat.pow_zero] at w1 w2
      have ex : x = lo1 := by omega
      have ey : y = lo2 := by omega
      subst ex; subst ey; rfl
  | succ k ih =>
      intro k1 k2 lo1 hi1 lo2 hi2 x y hk w1 w2 a1 a2 a3 a4 a5
      simp only [polP]
      split
      · rename_i hw
        cases k1 with
        | zero => simp only [Nat.pow_zero] at w1; omega
        | succ j =>
            rw [Nat.pow_succ] at w1
            simp only [run]
            split
            · rename_i h
              have h' := orHit_true h
              exact ih j k2 lo1 (lo1 + (hi1 - lo1) / 2) lo2 hi2 x y (by omega) (by omega) w2
                a1 (by omega) (by omega) a4 a5
            · rename_i h
              have h' := orHit_false h
              exact ih j k2 (lo1 + (hi1 - lo1) / 2) hi1 lo2 hi2 x y (by omega) (by omega) w2
                (by omega) a2 a3 a4 a5
      · split
        · rename_i hw1 hw
          cases k2 with
          | zero => simp only [Nat.pow_zero] at w2; omega
          | succ j =>
              rw [Nat.pow_succ] at w2
              simp only [run]
              split
              · rename_i h
                have h' := orHit_true h
                exact ih k1 j lo1 hi1 lo2 (lo2 + (hi2 - lo2) / 2) x y (by omega) w1 (by omega)
                  a1 a2 (by omega) a4 (by omega)
              · rename_i h
                have h' := orHit_false h
                exact ih k1 j lo1 hi1 (lo2 + (hi2 - lo2) / 2) hi2 x y (by omega) w1 (by omega)
                  a1 a2 (by omega) (by omega) a5
        · rename_i hw1 hw2
          have ex : x = lo1 := by omega
          have ey : y = lo2 := by omega
          subst ex; subst ey; rfl

/-- Terminal `T` states (at most one consistent pair). -/
def leafOK (s r : Nat) : Bool :=
  (s == 2 && r == 0) || (s == 1 && r == 1) || (decide (s ≤ 1) && r == 0) || s == 0

theorem leafOK_spec {s r : Nat} (h : leafOK s r = true) :
    (s = 2 ∧ r = 0) ∨ (s = 1 ∧ r = 1) ∨ (s ≤ 1 ∧ r = 0) ∨ s = 0 := by
  simp only [leafOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Feasible budget split for a bipartite block pair. -/
def pOK (k m r : Nat) : Bool :=
  (List.range (k + 1)).any (fun k1 => decide (m ≤ 2 ^ k1) && decide (r ≤ 2 ^ (k - k1)))

theorem pOK_spec {k m r : Nat} (h : pOK k m r = true) :
    ∃ k1, k1 ≤ k ∧ m ≤ 2 ^ k1 ∧ r ≤ 2 ^ (k - k1) := by
  simp only [pOK, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k1, hk, hm, hr⟩ := h
  exact ⟨k1, by omega, hm, hr⟩

/-- Exact OR-Bellman feasibility of `T(s, r)` with `k` rollouts under a choice rule
`ch k s r = some (true, a)` (prefix of size `a` of `S`) or `some (false, b)` (suffix of size
`b` of `R`). Bipartite children are closed form (`pOK`). -/
def feasT (ch : Nat → Nat → Nat → Option (Bool × Nat)) : Nat → Nat → Nat → Bool
  | 0, s, r => leafOK s r
  | k + 1, s, r =>
      leafOK s r ||
        match ch (k + 1) s r with
        | some (true, a) =>
            decide (0 < a) && decide (a < s) && feasT ch k (s - a) r && feasT ch k a (s - a + r)
        | some (false, b) => decide (0 < b) && decide (b ≤ r) && pOK k s b && feasT ch k s (r - b)
        | none => false

/-- The strategy induced by a choice rule. -/
def polT (ch : Nat → Nat → Nat → Option (Bool × Nat)) : Nat → Nat → Nat → Nat → GTree
  | 0, lo, _, _ => done lo (lo + 1)
  | k + 1, lo, m, hi =>
      if leafOK (m - lo) (hi - m) = true then done lo (lo + 1)
      else
        match ch (k + 1) (m - lo) (hi - m) with
        | some (true, a) => ask lo (lo + a) (polT ch k lo (lo + a) hi) (polT ch k (lo + a) m hi)
        | some (false, b) => ask (hi - b) hi (polP k lo m (hi - b) hi) (polT ch k lo m (hi - b))
        | none => done lo (lo + 1)

theorem polT_depth (ch : Nat → Nat → Nat → Option (Bool × Nat)) :
    ∀ (k lo m hi : Nat), depth (polT ch k lo m hi) ≤ k
  | 0, _, _, _ => Nat.le_refl _
  | k + 1, lo, m, hi => by
      simp only [polT]
      split
      · exact Nat.zero_le _
      · split
        · exact depth_le_of (polT_depth ch k _ _ _) (polT_depth ch k _ _ _)
        · exact depth_le_of (polP_depth k _ _ _ _) (polT_depth ch k _ _ _)
        · exact Nat.zero_le _

/-- **Soundness of the OR-Bellman certificate** for ANY choice rule. -/
theorem polT_correct (ch : Nat → Nat → Nat → Option (Bool × Nat)) (k : Nat) :
    ∀ (lo m hi x y : Nat), m ≤ hi → feasT ch k (m - lo) (hi - m) = true → lo ≤ x → x < m →
      x < y → y < hi → run x y (polT ch k lo m hi) = (x, y) := by
  induction k with
  | zero =>
      intro lo m hi x y hmh hf a1 a2 a3 a4
      simp only [feasT] at hf
      have hs := leafOK_spec hf
      have ex : x = lo := by omega
      have ey : y = lo + 1 := by omega
      subst ex; subst ey; rfl
  | succ k ih =>
      intro lo m hi x y hmh hf a1 a2 a3 a4
      by_cases hl : leafOK (m - lo) (hi - m) = true
      · have hs := leafOK_spec hl
        have ex : x = lo := by omega
        have ey : y = lo + 1 := by omega
        subst ex; subst ey
        simp only [polT, hl, ite_true, run]
      · have hl' : leafOK (m - lo) (hi - m) = false := by
          cases h : leafOK (m - lo) (hi - m) <;> simp_all
        simp only [feasT, hl', Bool.false_or] at hf
        simp only [polT, hl', Bool.false_eq_true, ite_false]
        cases hc : ch (k + 1) (m - lo) (hi - m) with
        | none => simp only [hc] at hf; exact absurd hf (by simp)
        | some p =>
          obtain ⟨flag, v⟩ := p
          cases flag with
          | true =>
            simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hf
            obtain ⟨⟨⟨h0, h1⟩, hn⟩, hp⟩ := hf
            simp only [run]
            split
            · rename_i h
              have h' := orHit_true h
              have e1 : lo + v - lo = v := by omega
              have e2 : hi - (lo + v) = m - lo - v + (hi - m) := by omega
              exact ih lo (lo + v) hi x y (by omega) (by rw [e1, e2]; exact hp) a1 (by omega)
                a3 a4
            · rename_i h
              have h' := orHit_false h
              have e1 : m - (lo + v) = m - lo - v := by omega
              exact ih (lo + v) m hi x y hmh (by rw [e1]; exact hn) (by omega) a2 a3 a4
          | false =>
            simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hf
            obtain ⟨⟨⟨h0, h1⟩, hpk⟩, hn⟩ := hf
            obtain ⟨k1, hk1, hm, hr⟩ := pOK_spec hpk
            simp only [run]
            split
            · rename_i h
              have h' := orHit_true h
              exact polP_correct k k1 (k - k1) lo m (hi - v) hi x y (by omega) hm
                (by have e : hi - (hi - v) = v := by omega
                    rw [e]; exact hr) a1 a2 (by omega) (by omega) a4
            · rename_i h
              have h' := orHit_false h
              have e1 : hi - v - m = hi - m - v := by omega
              exact ih lo m (hi - v) x y (by omega) (by rw [e1]; exact hn) a1 a2 a3 (by omega)

/-- **`polT_correct_and_depth`.** For ANY choice rule `ch`, a `feasT` certificate of the
no-information state `T(n, 0)` with budget `k` yields an interval-pool strategy that uses at
most `k` rollouts and localizes every fault pair `x < y < n`. -/
theorem polT_correct_and_depth (ch : Nat → Nat → Nat → Option (Bool × Nat)) (k n : Nat)
    (hf : feasT ch k n 0 = true) :
    depth (polT ch k 0 n n) ≤ k ∧
      ∀ x y, x < y → y < n → run x y (polT ch k 0 n n) = (x, y) :=
  ⟨polT_depth ch k 0 n n, fun x y hxy hy =>
    polT_correct ch k 0 n n x y (Nat.le_refl _) (by simpa using hf) (Nat.zero_le x)
      (by omega) hxy hy⟩

/-- A `feasT` certificate for `T(n, 0)` gives `OptLE n k`. -/
theorem optLE_of_feas (ch : Nat → Nat → Nat → Option (Bool × Nat)) (k n : Nat)
    (hf : feasT ch k n 0 = true) : OptLE n k := by
  obtain ⟨hd, hc⟩ := polT_correct_and_depth ch k n hf
  refine ⟨toOR (polT ch k 0 n n), by rw [depth_toOR]; exact hd, ?_⟩
  intro x y hxy
  rw [← run_toOR]
  exact hc x y hxy.1 hxy.2

/-! ### The certified choice table (84 Bellman states; exact DP over the `T`/`P` families,
re-checked here by the kernel) -/

def choiceTable : List (Nat × Nat × Nat × Bool × Nat) :=
  [(1, 1, 2, false, 1), (2, 1, 2, false, 2), (2, 1, 3, false, 2), (2, 3, 0, true, 1),
   (3, 1, 3, false, 3), (3, 1, 4, false, 4), (3, 2, 1, false, 1), (3, 2, 2, false, 2),
   (3, 3, 0, true, 1), (3, 3, 1, false, 1), (3, 4, 0, true, 1), (4, 1, 2, false, 2),
   (4, 2, 5, false, 4), (4, 2, 6, false, 4), (4, 3, 3, false, 2), (4, 4, 0, true, 1),
   (4, 4, 2, false, 2), (4, 5, 0, true, 1), (5, 1, 3, false, 3), (5, 1, 7, false, 7),
   (5, 3, 0, true, 1), (5, 3, 7, false, 4), (5, 4, 2, false, 2), (5, 4, 3, false, 3),
   (5, 6, 2, true, 2), (5, 7, 0, true, 2), (6, 1, 2, false, 2), (6, 1, 4, false, 4),
   (6, 4, 0, true, 1), (6, 4, 10, false, 8), (6, 4, 11, false, 8), (6, 6, 6, false, 4),
   (6, 7, 4, false, 4), (6, 8, 0, true, 1), (6, 10, 0, true, 3), (7, 1, 3, false, 3),
   (7, 1, 5, false, 5), (7, 2, 14, false, 14), (7, 3, 0, true, 1), (7, 5, 0, true, 1),
   (7, 6, 14, false, 8), (7, 8, 4, false, 4), (7, 8, 5, false, 5), (7, 11, 4, true, 4),
   (7, 14, 0, true, 4), (8, 1, 6, false, 6), (8, 4, 0, true, 1), (8, 6, 0, true, 1),
   (8, 8, 20, false, 16), (8, 8, 21, false, 16), (8, 11, 12, false, 8), (8, 14, 7, false, 7),
   (8, 16, 0, true, 2), (8, 20, 0, true, 6), (9, 4, 28, false, 28), (9, 7, 0, true, 1),
   (9, 11, 28, false, 16), (9, 16, 7, false, 7), (9, 16, 9, false, 9), (9, 22, 7, true, 8),
   (9, 28, 0, true, 8), (10, 7, 39, false, 39), (10, 16, 39, false, 32),
   (10, 16, 41, false, 32), (10, 22, 23, false, 16), (10, 28, 13, false, 13),
   (10, 32, 0, true, 4), (10, 39, 0, true, 11), (11, 1, 46, false, 46),
   (11, 22, 55, false, 32), (11, 32, 13, false, 13), (11, 44, 13, true, 16),
   (11, 46, 0, true, 7), (11, 55, 0, true, 16), (12, 32, 77, false, 64),
   (12, 44, 45, false, 32), (12, 47, 0, true, 1), (12, 77, 0, true, 22),
   (13, 44, 109, false, 64), (13, 47, 25, false, 25), (13, 109, 0, true, 32),
   (14, 47, 153, false, 128), (14, 153, 0, true, 44), (15, 200, 0, true, 47)]

def lookup (k s r : Nat) : List (Nat × Nat × Nat × Bool × Nat) → Option (Bool × Nat)
  | [] => none
  | (k', s', r', f, v) :: rest =>
      if k == k' && s == s' && r == r' then some (f, v) else lookup k s r rest

def ch200 (k s r : Nat) : Option (Bool × Nat) := lookup k s r choiceTable

/-- One extra Bellman entry for the six-skill witness: `T(6, 0)` with 5 rollouts tests a prefix
of size 4 (children `T(2, 0)` and `T(4, 2)` are already in the 84-entry table). -/
def chAll (k s r : Nat) : Option (Bool × Nat) :=
  lookup k s r (choiceTable ++ [(5, 6, 0, true, 4)])

/-- **`feas_200_kernel_cert`.** The kernel checks the 84-entry certificate: `T(200, 0)` is
solvable with 15 rollouts (plain kernel `decide`). -/
theorem feas_200_kernel_cert : choiceTable.length = 84 ∧ feasT ch200 15 200 0 = true := by
  decide

/-- Upper bound, interval form: the certified strategy localizes all 19 900 pairs in 15. -/
theorem opt_200_2_upper :
    depth (polT ch200 15 0 200 200) ≤ 15 ∧
      ∀ x y : Nat, x < y → y < 200 → run x y (polT ch200 15 0 200 200) = (x, y) :=
  polT_correct_and_depth ch200 15 200 feas_200_kernel_cert.2

/-- Witness (kernel-exhaustive): all 45 pairs among 10 skills in `6 = ⌈log₂ 45⌉` rollouts. -/
theorem witness_opt_10_2 :
    feasT ch200 6 10 0 = true ∧
      (∀ x : Fin 10, ∀ y : Fin 10, x.val < y.val →
        run x.val y.val (polT ch200 6 0 10 10) = (x.val, y.val)) := by
  decide

/-- Countermodel (budget): the table certifies nothing at 14, and the 14-rollout induced
strategy misreads `(0, 2)`. (That NO 14-rollout strategy exists is `opt_200_2_eq_15_exact`.) -/
theorem countermodel_budget_14 :
    feasT ch200 14 200 0 = false ∧ run 0 2 (polT ch200 14 0 200 200) ≠ (0, 2) := by
  decide

/-- AND-trigger semantics: a pool fires only when it contains BOTH faults. -/
def runAnd (x y : Nat) : GTree → Nat × Nat
  | done u v => (u, v)
  | ask a b t f =>
      if (decide (a ≤ x) && decide (x < b)) && (decide (a ≤ y) && decide (y < b)) = true then
        runAnd x y t else runAnd x y f

/-- **`and_trigger_countermodel`.** OR monotonicity is necessary: the certified strategy
recovers `(0, 150)` under the OR trigger but misreads it under an AND trigger. -/
theorem and_trigger_countermodel :
    run 0 150 (polT ch200 15 0 200 200) = (0, 150) ∧
      runAnd 0 150 (polT ch200 15 0 200 200) ≠ (0, 150) := by
  decide

end GTree

/-! ## Part E. Exact optimum `OPT(200, 2) = 15` -/

/-- **`opt_200_2_eq_15_exact` (Upper == Lower == 15).** Some OR-pool strategy localizes every
pair among 200 skills in 15 rollouts, and no OR-pool strategy (indeed no strategy with ANY
binary questions) does it in 14. `15 = ⌈log₂ C(200, 2)⌉`, strictly below the Hwang GBS worst
case 16 (EMPIRICAL, `verify.py`) and the v7 peel budget `18 = 2⌈log₂ 200⌉ + 2`. -/
theorem opt_200_2_eq_15_exact :
    OptLE 200 15 ∧ ¬ OptLE 200 14 ∧ tri 200 = 19900 ∧ 2 ^ 14 < tri 200 ∧ tri 200 ≤ 2 ^ 15 := by
  refine ⟨GTree.optLE_of_feas GTree.ch200 15 200 GTree.feas_200_kernel_cert.2, ?_, tri_200,
    it_bound_200.1, it_bound_200.2⟩
  intro ⟨t, hd, hc⟩
  have h := pair_lower_200 (ORTree.toQ t) (fun x y h1 h2 => by
    rw [← ORTree.run_toQ]; exact hc x y ⟨h1, h2⟩)
  rw [ORTree.depth_toQ] at h
  omega

/-- **Uniqueness of the optimum.** `OptLE 200 k ↔ 15 ≤ k` for every budget `k`. -/
theorem opt_200_2_least (k : Nat) : OptLE 200 k ↔ 15 ≤ k := by
  constructor
  · intro h
    by_cases hk : 15 ≤ k
    · exact hk
    · exact absurd (optLE_mono h (by omega : k ≤ 14)) opt_200_2_eq_15_exact.2.1
  · intro hk
    exact optLE_mono opt_200_2_eq_15_exact.1 hk

/-! ## Part F. Six skills: the IT bound is strict for OR pools -/

def vec6 (b0 b1 b2 b3 b4 b5 : Bool) : Nat → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | _ => false

theorem vec6_agree (S : Nat → Bool) :
    ∀ i, i < 6 → vec6 (S 0) (S 1) (S 2) (S 3) (S 4) (S 5) i = S i
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | _ + 6, h => absurd h (by omega)

/-- Whatever pool is tested first among six skills, the negative answer leaves either at most
6 or at least 10 of the 15 pairs (`C(z, 2)` for `z` untested skills), never 7 or 8. -/
theorem neg_count_gap6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    ((pairsUpTo 6).filter (fun a => !orQ (vec6 b0 b1 b2 b3 b4 b5) a)).length ≤ 6 ∨
      10 ≤ ((pairsUpTo 6).filter (fun a => !orQ (vec6 b0 b1 b2 b3 b4 b5) a)).length := by
  intro b0 b1 b2 b3 b4 b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-- **OR obstruction at six skills:** every OR-pool strategy for 2 faults among 6 skills needs
at least 5 rollouts, although `C(6, 2) = 15 ≤ 2^4`. -/
theorem or6_lower (t : ORTree) (hc : ∀ x y, x < y → y < 6 → ORTree.run x y t = (x, y)) :
    5 ≤ ORTree.depth t := by
  cases t with
  | done u v =>
      have h := or_lower 6 (.done u v) hc
      simp only [ORTree.depth, Nat.pow_zero, tri_6] at h
      omega
  | ask S yes no =>
      by_cases hd : 5 ≤ ORTree.depth (.ask S yes no)
      · exact hd
      · exfalso
        simp only [ORTree.depth] at hd
        have hy : ORTree.depth yes ≤ 3 := by omega
        have hn : ORTree.depth no ≤ 3 := by omega
        have hP := count_le_pow (ORTree.toQ yes) ((pairsUpTo 6).filter (orQ S))
          (distinct_filter _ _ (distinct_pairs 6)) (fun h hm => by
            have hm' := List.mem_filter.1 hm
            obtain ⟨x, y⟩ := h
            have r := mem_pairs hm'.1
            have e := hc x y r.1 r.2
            simp only [ORTree.run, hm'.2, ↓reduceIte] at e
            rw [← ORTree.run_toQ]; exact e)
        have hN := count_le_pow (ORTree.toQ no) ((pairsUpTo 6).filter (fun a => !orQ S a))
          (distinct_filter _ _ (distinct_pairs 6)) (fun h hm => by
            have hm' := List.mem_filter.1 hm
            obtain ⟨x, y⟩ := h
            have r := mem_pairs hm'.1
            have hq : orQ S (x, y) = false := by
              have z := hm'.2
              revert z
              cases orQ S (x, y) <;> simp
            have e := hc x y r.1 r.2
            simp only [ORTree.run, hq, Bool.false_eq_true, ↓reduceIte] at e
            rw [← ORTree.run_toQ]; exact e)
        rw [ORTree.depth_toQ] at hP hN
        have py : 2 ^ ORTree.depth yes ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hy
        have pn : 2 ^ ORTree.depth no ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hn
        have hs := len_filter_split (orQ S) (pairsUpTo 6)
        rw [len_pairs, tri_6] at hs
        have hcong : (pairsUpTo 6).filter (fun a => !orQ S a) =
            (pairsUpTo 6).filter
              (fun a => !orQ (vec6 (S 0) (S 1) (S 2) (S 3) (S 4) (S 5)) a) :=
          filter_congr' _ _ _ (fun a ha => by
            obtain ⟨x, y⟩ := a
            have r := mem_pairs ha
            simp only [orQ, vec6_agree S x (by omega), vec6_agree S y r.2])
        have gap := neg_count_gap6 (S 0) (S 1) (S 2) (S 3) (S 4) (S 5)
        rw [← hcong] at gap
        have e8 : (2 : Nat) ^ 3 = 8 := by decide
        omega

/-- Colex rank of a pair and its inverse on six skills (used only by the non-OR witness). -/
def codeP (p : Nat × Nat) : Nat := tri p.2 + p.1

def unrank6 (c : Nat) : Nat × Nat := ((pairsUpTo 6).find? (fun p => codeP p == c)).getD (0, 0)

/-- Arbitrary binary questions: ask the bits of the colex rank. -/
def bitTree : Nat → Nat → QTree (Nat × Nat)
  | 0, c => .leaf (unrank6 c)
  | k + 1, c => .ask (fun p => codeP p / 2 ^ k % 2 == 1) (bitTree k (c + 2 ^ k)) (bitTree k c)

theorem bitTree_depth : ∀ k c, QTree.depth (bitTree k c) ≤ k
  | 0, _ => Nat.le_refl _
  | k + 1, c => by
      have h1 := bitTree_depth k (c + 2 ^ k)
      have h2 := bitTree_depth k c
      simp only [bitTree, QTree.depth]
      exact Nat.succ_le_succ (Nat.max_le.2 ⟨h1, h2⟩)

theorem bitTree_6_decodes :
    ∀ x : Fin 6, ∀ y : Fin 6, x.val < y.val →
      QTree.decode (x.val, y.val) (bitTree 4 0) = (x.val, y.val) := by
  decide

/-- Witness: `T(6, 0)` is certified with 5 rollouts (interval policy). -/
theorem feas_6_witness : GTree.feasT GTree.chAll 5 6 0 = true := by decide

/-- **`opt_6_2_exceeds_it_bound`.** `OPT(6, 2) = 5 > 4 = ⌈log₂ C(6, 2)⌉` for OR pools, while
ARBITRARY binary questions do meet the information bound 4: the `+1` is forced by the OR
trigger, not by counting. -/
theorem opt_6_2_exceeds_it_bound :
    OptLE 6 5 ∧ ¬ OptLE 6 4 ∧ tri 6 = 15 ∧ 2 ^ 3 < tri 6 ∧ tri 6 ≤ 2 ^ 4 ∧
      (∃ t : QTree (Nat × Nat), QTree.depth t ≤ 4 ∧
        ∀ x y, x < y → y < 6 → QTree.decode (x, y) t = (x, y)) := by
  refine ⟨GTree.optLE_of_feas GTree.chAll 5 6 feas_6_witness, ?_, tri_6, by rw [tri_6]; decide,
    by rw [tri_6]; decide, ⟨bitTree 4 0, bitTree_depth 4 0, fun x y h1 h2 =>
      bitTree_6_decodes ⟨x, by omega⟩ ⟨y, h2⟩ h1⟩⟩
  intro ⟨t, hd, hc⟩
  have h := or6_lower t (fun x y h1 h2 => hc x y ⟨h1, h2⟩)
  omega

/-! ## Part G. `(n, d)` is not a sufficient Bellman state -/

/-- No information: two faults among skills `0..5`. -/
def noInfo6 (x y : Nat) : Prop := x < y ∧ y < 6

/-- Same `(n, d) = (6, 2)`, but skill 0 is known faulty (e.g. after a positive singleton pool). -/
def pinned6 (x y : Nat) : Prop := x = 0 ∧ 0 < y ∧ y < 6

theorem pinned6_upper : Solves pinned6 3 := by
  refine ⟨GTree.toOR (GTree.polP 3 0 1 1 6), ?_, ?_⟩
  · rw [GTree.depth_toOR]; exact GTree.polP_depth 3 0 1 1 6
  · intro x y ⟨hx, hy0, hy⟩
    rw [← GTree.run_toOR]
    exact GTree.polP_correct 3 0 3 0 1 1 6 x y (Nat.le_refl _) (by decide) (by decide)
      (Nat.zero_le x) (by omega) (Nat.le_refl _) hy0 hy

theorem pinned6_lower : ¬ Solves pinned6 2 := by
  intro ⟨t, hd, hc⟩
  have hl : Distinct [((0 : Nat), (1 : Nat)), (0, 2), (0, 3), (0, 4), (0, 5)] := by
    simp [Distinct]
  have h := count_le_pow (ORTree.toQ t) _ hl (fun p hp => by
    rw [← ORTree.run_toQ]
    obtain ⟨x, y⟩ := p
    apply hc
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    simp only [pinned6]
    omega)
  rw [ORTree.depth_toQ] at h
  have hp : 2 ^ ORTree.depth t ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hd
  simp only [List.length_cons, List.length_nil] at h
  have e : (2 : Nat) ^ 2 = 4 := by decide
  omega

/-- **`two_param_nd_insufficient_countermodel`.** The states `noInfo6` and `pinned6` both have
`n = 6` skills and `d = 2` faults, yet their exact OR optima are 5 and 3. Hence NO function
`V : n → d → budget` can be the exact Bellman value of both: the Bellman state must record the
positive-pool structure (here `T(s, r)` / `P` blocks), not only `(n, d)`. -/
theorem two_param_nd_insufficient_countermodel :
    Solves pinned6 3 ∧ ¬ Solves pinned6 2 ∧ Solves noInfo6 5 ∧ ¬ Solves noInfo6 4 ∧
      ¬ ∃ V : Nat → Nat → Nat,
        (∀ k, Solves noInfo6 k ↔ V 6 2 ≤ k) ∧ (∀ k, Solves pinned6 k ↔ V 6 2 ≤ k) := by
  have u6 : Solves noInfo6 5 := opt_6_2_exceeds_it_bound.1
  have l6 : ¬ Solves noInfo6 4 := opt_6_2_exceeds_it_bound.2.1
  refine ⟨pinned6_upper, pinned6_lower, u6, l6, ?_⟩
  intro ⟨V, h1, h2⟩
  have a : V 6 2 ≤ 3 := (h2 3).1 pinned6_upper
  have b : ¬ V 6 2 ≤ 4 := fun h => l6 ((h1 4).2 h)
  omega

end Jubilee.V8.M29

/-! Axiom audit (expected: at most `propext`, `Classical.choice`, `Quot.sound`). -/
#print axioms Jubilee.V8.M29.count_le_pow
#print axioms Jubilee.V8.M29.pair_lower_200
#print axioms Jubilee.V8.M29.GTree.polT_correct_and_depth
#print axioms Jubilee.V8.M29.GTree.feas_200_kernel_cert
#print axioms Jubilee.V8.M29.GTree.opt_200_2_upper
#print axioms Jubilee.V8.M29.opt_200_2_eq_15_exact
#print axioms Jubilee.V8.M29.opt_200_2_least
#print axioms Jubilee.V8.M29.or6_lower
#print axioms Jubilee.V8.M29.opt_6_2_exceeds_it_bound
#print axioms Jubilee.V8.M29.two_param_nd_insufficient_countermodel
#print axioms Jubilee.V8.M29.GTree.and_trigger_countermodel
#print axioms Jubilee.V8.M29.GTree.countermodel_budget_14
#print axioms Jubilee.V8.M29.GTree.witness_opt_10_2
