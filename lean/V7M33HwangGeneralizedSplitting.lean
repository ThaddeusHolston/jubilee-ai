import Init

/-!
# V7-M33 / Wall W6 — Hwang Generalized Binary Splitting, Strictness Witness `OPT(6,2) = 5`
# and the `B`-Parallel Round Frontier

Pure `Init`, Lean 4.36.0, `-DwarningAsError=true`. No proof escape hatches and no custom
axioms: every theorem depends only on `propext`, `Classical.choice`, `Quot.sound` (or none).

## Model
* `Tree` is ANY deterministic adaptive strategy. A node `ask a b` is one virtual rollout; the
  answer is supplied by an arbitrary oracle `IDs → Nat → Nat → Bool`, so every lower bound
  below holds for arbitrary deterministic binary questions (or arbitrary pools, §3).
* Hypotheses are fault sets: strictly increasing ID lists in `[0, H)` (`OK 0 H xs`).
* The constructive upper bound uses only the monotone-OR interval oracle
  `hit xs a b = ∃ x ∈ xs, a ≤ x < b`, i.e. one rollout keeping the pool `[a, b)` active.

## Results
1. `counting_lower`: `ceil(log2 (H choose d)) ≤ depth` for ANY oracle.
   `pair_codes_counting_lower`: the pair case `d = 2`, with `2·C(H,2) + H = H²`.
2. `hwang_splitting_upper_bound`: an explicit interval strategy `gbs` identifies every
   `d`-subset of `[0, H)` in `≤ ceil(log2 (H choose d)) + d - 1` rollouts
   (Hwang's generalized-binary-splitting bound), proved for ALL `H, d`.
   The construction is a first-fault search with an exact Kraft-split alphabetic tree
   (`wseek`): leaf weights `2^ceil(log2 C(n-1-j, d-1))`, hockey-stick identity
   (`hockey`) and a power-of-two divisibility argument (`wcut_split`).
   `hwang_sandwich`: lower and upper bounds together; `single_upper_eq_lower`: exact
   `Upper == Lower` for one fault.
3. `opt_6_2_exceeds_lb_witness`: for 2 faults among 6 skills the counting bound is
   `ceil(log2 15) = 4`, yet EVERY pool-based adaptive strategy (arbitrary pools, not only
   intervals) needs 5 rollouts, and 5 is attained: the counting bound is not tight and the
   Hwang `+ d - 1` slack is necessary. Key step `pairs6_no_balanced_pool`: no pool splits
   the 15 pairs into two halves of size `≤ 8`.
4. `peel_clean_stop`: unknown-`d` peeling (repeated bisection with exclusion) with
   `#faults ≤ fuel` (in particular `#faults < fuel`) stops cleanly, reports exactly the
   fault set, and spends `≤ (k+1)` rollouts per fault. `peel_fuel_obstruction`: with
   `fuel = #faults - 1` it does NOT stop cleanly (the hypothesis is tight).
5. `parallel_b_rounds_lower_bound`: with `B` parallel threshold probes per round, `r`
   rounds identify at most `(B+1)^r` hypotheses, and `ladder` attains `(B+1)^r` exactly.
   `round_answers_iff_rank` shows the rank model loses no information.
6. Obstructions: `hwang_budget_necessary` (budget hypothesis), `and_trigger_breaks`
   (monotone OR), `peel_fuel_obstruction` (fuel), `parallel_overflow_obstruction`.
7. `kfact_order_invariance`: the whole strategy transcript is invariant under any
   permutation of the fault list (`k!`).
-/

set_option autoImplicit false

namespace Jubilee.V7.M33

/-! ## 1. Adaptive strategies and the counting lower bound -/

abbrev IDs := List Nat

/-- A deterministic adaptive strategy: `ask a b yes no` is one virtual rollout. -/
inductive Tree where
  | done (answer : IDs)
  | ask (a b : Nat) (yes no : Tree)

def run (q : Nat → Nat → Bool) : Tree → IDs
  | .done x => x
  | .ask a b l r => if q a b then run q l else run q r

def height : Tree → Nat
  | .done _ => 0
  | .ask _ _ l r => max (height l) (height r) + 1

def leaves : Tree → List IDs
  | .done x => [x]
  | .ask _ _ l r => leaves l ++ leaves r

theorem run_mem_leaves (q : Nat → Nat → Bool) (t : Tree) : run q t ∈ leaves t := by
  induction t with
  | done => simp [run, leaves]
  | ask _ _ _ _ l r => simp only [run, leaves, List.mem_append]; split <;> simp [l, r]

theorem capacity (t : Tree) : (leaves t).length ≤ 2 ^ height t := by
  induction t with
  | done => simp [height, leaves]
  | ask a b l r hl hr =>
    rw [leaves, List.length_append, height, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add
      (Nat.le_trans hl (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)))
      (Nat.le_trans hr (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)))

/-- Identifying `N` distinct hypotheses forces `N ≤ 2^depth`, for ANY oracle family. -/
theorem identify_le (hs : List IDs) (nd : hs.Nodup) (o : IDs → Nat → Nat → Bool) (t : Tree)
    (ok : ∀ h ∈ hs, run (o h) t = h) : hs.length ≤ 2 ^ height t := by
  apply Nat.le_trans _ (capacity t)
  apply nd.length_le_of_subset
  intro h hh
  exact ok h hh ▸ run_mem_leaves (o h) t

/-- `bits n = ceil(log2 n)`. -/
def bits (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem bits_iff (n k : Nat) : bits n ≤ k ↔ n ≤ 2 ^ k := by
  have pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  unfold bits
  split
  · omega
  · have h := Nat.log2_lt (n := n - 1) (k := k) (by omega)
    omega

theorem le_pow_bits (n : Nat) : n ≤ 2 ^ bits n := (bits_iff n (bits n)).mp (Nat.le_refl _)

theorem bits_mono {a b : Nat} (h : a ≤ b) : bits a ≤ bits b :=
  (bits_iff a (bits b)).mpr (Nat.le_trans h (le_pow_bits b))

theorem pow_bits_le (m : Nat) (hm : 1 ≤ m) : 2 ^ bits m ≤ 2 * m := by
  cases hb : bits m with
  | zero => rw [Nat.pow_zero]; omega
  | succ k =>
    have h1 : ¬ bits m ≤ k := by omega
    rw [bits_iff] at h1
    rw [Nat.pow_succ]
    omega

theorem binary_lower (xs : List IDs) (nd : xs.Nodup) (o : IDs → Nat → Nat → Bool)
    (t : Tree) (correct : ∀ d ∈ xs, run (o d) t = d) : bits xs.length ≤ height t :=
  (bits_iff _ _).mpr (identify_le xs nd o t correct)

/-- Pascal binomial coefficient. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, d + 1 => choose n d + choose n (d + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_succ_succ (n d : Nat) : choose (n + 1) (d + 1) = choose n d + choose n (d + 1) :=
  rfl

theorem choose_eq_zero : ∀ (n d : Nat), n < d → choose n d = 0
  | 0, 0, h => absurd h (by decide)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (by omega)
  | n + 1, d + 1, h => by
    rw [choose_succ_succ, choose_eq_zero n d (by omega), choose_eq_zero n (d + 1) (by omega)]

theorem choose_pos : ∀ (n d : Nat), d ≤ n → 0 < choose n d
  | n, 0, _ => by rw [choose_zero_right]; decide
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, d + 1, h => by
    rw [choose_succ_succ]
    have := choose_pos n d (by omega)
    omega

theorem choose_le_succ (n d : Nat) : choose n d ≤ choose (n + 1) d := by
  cases d with
  | zero => rw [choose_zero_right, choose_zero_right]; exact Nat.le_refl _
  | succ d => rw [choose_succ_succ]; omega

theorem choose_mono {m m' : Nat} (d : Nat) (h : m ≤ m') : choose m d ≤ choose m' d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.le_trans (ih (Nat.le_add_right _ _)) (choose_le_succ (m + k) d)

theorem choose_one (H : Nat) : choose H 1 = H := by
  induction H with
  | zero => rfl
  | succ n ih => rw [choose_succ_succ, choose_zero_right, ih, Nat.add_comm]

/-- Strictly increasing `d`-subsets of `[lo, lo + n)`, enumerated by Pascal's rule. -/
def worlds (lo : Nat) : Nat → Nat → List IDs
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, d + 1 => (worlds (lo + 1) n d).map (lo :: ·) ++ worlds (lo + 1) n (d + 1)

/-- A fault set: strictly increasing, inside `[lo, H)`. -/
def OK (lo H : Nat) (xs : IDs) : Prop :=
  xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, lo ≤ x ∧ x < H

theorem cons_ok {lo H x : Nat} {xs : IDs} :
    OK lo H (x :: xs) ↔ lo ≤ x ∧ x < H ∧ OK (x + 1) H xs := by
  simp only [OK, List.pairwise_cons, List.forall_mem_cons]
  constructor
  · rintro ⟨⟨h, t⟩, ⟨a, b⟩, r⟩
    exact ⟨a, b, t, fun y hy => ⟨h y hy, (r y hy).2⟩⟩
  · rintro ⟨a, b, t, r⟩
    refine ⟨⟨fun y hy => (r y hy).1, t⟩, ⟨a, b⟩, fun y hy => ?_⟩
    have := r y hy
    omega

theorem ok_cons_lt : ∀ (xs : IDs) (x lo H : Nat), OK lo H (x :: xs) → x + xs.length < H
  | [], x, lo, H, h => by have := (cons_ok.mp h).2.1; simpa using this
  | y :: ys, x, lo, H, h => by
    obtain ⟨_, _, h'⟩ := cons_ok.mp h
    have ih := ok_cons_lt ys y (x + 1) H h'
    have hy := (cons_ok.mp h').1
    simp only [List.length_cons]
    omega

theorem world_spec (lo n d : Nat) :
    (worlds lo n d).length = choose n d ∧ (worlds lo n d).Nodup ∧
    ∀ xs ∈ worlds lo n d, OK lo (lo + n) xs ∧ xs.length = d := by
  induction n generalizing d lo with
  | zero => cases d <;> simp [worlds, choose, OK]
  | succ n ih =>
    cases d with
    | zero => simp [worlds, choose, OK]
    | succ d =>
      obtain ⟨lc, nc, hc⟩ := ih (lo + 1) d
      obtain ⟨ls, ns, hs⟩ := ih (lo + 1) (d + 1)
      rw [worlds, choose, List.length_append, List.length_map, lc, ls]
      refine ⟨rfl, List.nodup_append.mpr ⟨?_, ns, ?_⟩, ?_⟩
      · simpa [List.Nodup, List.pairwise_map] using nc
      · intro a ha b hb eq
        obtain ⟨xs, _, rfl⟩ := List.mem_map.mp ha
        subst b
        have := (hs _ hb).1.2 lo (by simp)
        omega
      · intro xs hx
        rw [show lo + n.succ = lo + 1 + n by omega]
        rcases List.mem_append.mp hx with h | h
        · obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp h
          obtain ⟨ho, he⟩ := hc _ hy
          exact ⟨cons_ok.mpr ⟨Nat.le_refl _, by omega, ho⟩, by simp [he]⟩
        · obtain ⟨⟨hp, hr⟩, he⟩ := hs _ h
          exact ⟨⟨hp, fun x hm => by have := hr x hm; omega⟩, he⟩

/-- **Counting lower bound.** Any deterministic adaptive strategy (any oracle) that
identifies every `d`-subset of `[0, H)` uses `≥ ceil(log2 (H choose d))` rollouts. -/
theorem counting_lower (H d : Nat) (o : IDs → Nat → Nat → Bool) (t : Tree)
    (h : ∀ xs, OK 0 H xs → xs.length = d → run (o xs) t = xs) :
    bits (choose H d) ≤ height t := by
  obtain ⟨hc, nd, s⟩ := world_spec 0 H d
  rw [← hc]
  exact binary_lower _ nd o t fun xs hx => h xs (by simpa using (s xs hx).1) (s xs hx).2

theorem pairs_count (n : Nat) : 2 * choose n 2 + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 * (choose n 1 + choose n 2) + n.succ = n.succ * n.succ
    rw [choose_one, Nat.mul_add, Nat.mul_succ n.succ n, Nat.succ_mul n n]
    omega

/-- **Pair-code counting lower bound** (`d = 2`): `ceil(log2 (H(H-1)/2)) ≤ depth`; at the
Stage-8 instance `H = 200` this is `15`. -/
theorem pair_codes_counting_lower (H : Nat) (o : IDs → Nat → Nat → Bool) (t : Tree)
    (h : ∀ xs, OK 0 H xs → xs.length = 2 → run (o xs) t = xs) :
    bits (choose H 2) ≤ height t ∧ 2 * choose H 2 + H = H * H :=
  ⟨counting_lower H 2 o t h, pairs_count H⟩

theorem pair_codes_200 (o : IDs → Nat → Nat → Bool) (t : Tree)
    (h : ∀ xs, OK 0 200 xs → xs.length = 2 → run (o xs) t = xs) : 15 ≤ height t := by
  have lb := counting_lower 200 2 o t h
  have hp := pairs_count 200
  rw [show choose 200 2 = 19900 by omega] at lb
  exact Nat.le_trans (show 15 ≤ bits 19900 by decide) lb

/-! ## 2. Hwang generalized binary splitting: the constructive upper bound -/

/-- Monotone-OR interval oracle: rolling out with pool `[a, b)` reproduces the failure. -/
def hit (xs : IDs) : Nat → Nat → Bool := fun a b => xs.any fun x => a ≤ x && x < b

theorem first_hit {x H lo : Nat} {xs : IDs} (h : OK lo H (x :: xs)) (b : Nat) :
    hit (x :: xs) lo b = true ↔ x < b := by
  obtain ⟨hl, _, _, hr⟩ := cons_ok.mp h
  simp only [hit, List.any_cons, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro (⟨_, hb⟩ | ⟨y, m, _, hy⟩)
    · exact hb
    · have := hr y m
      omega
  · exact fun hb => .inl ⟨hl, hb⟩

/-- The oracle agrees with the true fault set on every pool starting at or after `lo`. -/
def Sim (q : Nat → Nat → Bool) (lo : Nat) (xs : IDs) : Prop :=
  ∀ a b, lo ≤ a → q a b = hit xs a b

theorem tail_sim {q : Nat → Nat → Bool} {lo x : Nat} {xs : IDs}
    (s : Sim q lo (x :: xs)) (hl : lo ≤ x) : Sim q (x + 1) xs := by
  intro a b ha
  rw [s a b (by omega)]
  simp [hit, show ¬a ≤ x by omega]

/-- Finite sums `g i + g (i+1) + ... + g (i+t-1)`. -/
def sumF (g : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, t + 1 => g i + sumF g (i + 1) t

theorem sumF_add (g : Nat → Nat) : ∀ (a b i : Nat),
    sumF g i (a + b) = sumF g i a + sumF g (i + a) b
  | 0, b, i => by simp [sumF]
  | a + 1, b, i => by
    have h := sumF_add g a b (i + 1)
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [sumF]
    rw [h, show i + 1 + a = i + (a + 1) by omega]
    omega

theorem sumF_le (g h : Nat → Nat) : ∀ (t i : Nat), (∀ j, i ≤ j → j < i + t → g j ≤ h j) →
    sumF g i t ≤ sumF h i t
  | 0, _, _ => by simp [sumF]
  | t + 1, i, hh => by
    simp only [sumF]
    have h1 := hh i (Nat.le_refl _) (by omega)
    have h2 := sumF_le g h t (i + 1) (fun j hj1 hj2 => hh j (by omega) (by omega))
    omega

theorem sumF_mul (g : Nat → Nat) (k : Nat) : ∀ (t i : Nat),
    sumF (fun j => k * g j) i t = k * sumF g i t
  | 0, _ => by simp [sumF]
  | t + 1, i => by simp only [sumF]; rw [sumF_mul g k t (i + 1), Nat.mul_add]

theorem sumF_ge (g : Nat → Nat) (hg : ∀ j, 1 ≤ g j) : ∀ (t i : Nat), t ≤ sumF g i t
  | 0, _ => Nat.zero_le _
  | t + 1, i => by
    simp only [sumF]
    have := sumF_ge g hg t (i + 1)
    have := hg i
    omega

theorem sumF_dvd (g : Nat → Nat) (a : Nat) : ∀ (t i : Nat),
    (∀ j, i ≤ j → j < i + t → a ∣ g j) → a ∣ sumF g i t
  | 0, _, _ => by simp [sumF]
  | t + 1, i, h => by
    simp only [sumF]
    exact Nat.dvd_add (h i (Nat.le_refl _) (by omega))
      (sumF_dvd g a t (i + 1) (fun j h1 h2 => h j (by omega) (by omega)))

/-- **Hockey-stick identity** in the form used by the first-fault search. -/
theorem hockey (K d : Nat) : ∀ (t i : Nat), i + t ≤ K + 1 →
    sumF (fun j => choose (K - j) d) i t + choose (K + 1 - i - t) (d + 1) =
      choose (K + 1 - i) (d + 1)
  | 0, i, _ => by simp [sumF]
  | t + 1, i, h => by
    have ih := hockey K d t (i + 1) (by omega)
    rw [show K + 1 - (i + 1) = K - i by omega] at ih
    simp only [sumF]
    rw [show K + 1 - i - (t + 1) = K - i - t by omega,
      show K + 1 - i = K - i + 1 by omega, choose_succ_succ]
    omega

theorem dvd_step {a s T : Nat} (h1 : a ∣ s) (h2 : a ∣ T) (h : s < T) : s + a ≤ T := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨v, rfl⟩ := h2
  have huv : u < v := Nat.lt_of_mul_lt_mul_left h
  have : a * (u + 1) ≤ a * v := Nat.mul_le_mul_left a huv
  rw [Nat.mul_add, Nat.mul_one] at this
  exact this

theorem exp_le_of_pow_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  apply Nat.le_of_not_lt
  intro hb
  have h2 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hb
  have h3 : 0 < 2 ^ b := Nat.two_pow_pos b
  rw [Nat.pow_succ] at h2
  omega

/-- Greedy prefix: the longest prefix (offset) whose weight stays `≤ cap`. -/
def grow (g : Nat → Nat) (cap i : Nat) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | t + 1, a, s => if s + g (i + a) ≤ cap then grow g cap i t (a + 1) (s + g (i + a)) else a

theorem grow_spec (g : Nat → Nat) (cap i : Nat) : ∀ (t a s : Nat), s = sumF g i a → s ≤ cap →
    a ≤ grow g cap i t a s ∧ grow g cap i t a s ≤ a + t ∧
      sumF g i (grow g cap i t a s) ≤ cap ∧
      (grow g cap i t a s < a + t → cap < sumF g i (grow g cap i t a s) + g (i + grow g cap i t a s))
  | 0, a, s, hs, hc => by
    simp only [grow]
    exact ⟨Nat.le_refl _, by omega, by rw [← hs]; exact hc, fun h => by omega⟩
  | t + 1, a, s, hs, hc => by
    simp only [grow]
    split
    · rename_i h
      have e : s + g (i + a) = sumF g i (a + 1) := by
        rw [sumF_add]; simp [sumF, hs]
      obtain ⟨h1, h2, h3, h4⟩ := grow_spec g cap i t (a + 1) (s + g (i + a)) e h
      exact ⟨by omega, by omega, h3, fun hl => h4 (by omega)⟩
    · rename_i h
      exact ⟨Nat.le_refl _, by omega, by rw [← hs]; exact hc, fun _ => by rw [← hs]; omega⟩

/-- Nonincreasing exponent profile. -/
def Anti (c : Nat → Nat) : Prop := ∀ a b, a ≤ b → c b ≤ c a

/-- Split offset of the Kraft-exact alphabetic search at budget `B + 1`. -/
def wcut (c : Nat → Nat) (B i len : Nat) : Nat := grow (fun j => 2 ^ c j) (2 ^ B) i len 0 0

theorem wcut_spec (c : Nat → Nat) (B i len : Nat) :
    wcut c B i len ≤ len ∧ sumF (fun j => 2 ^ c j) i (wcut c B i len) ≤ 2 ^ B := by
  obtain ⟨_, h1, h3, _⟩ := grow_spec (fun j => 2 ^ c j) (2 ^ B) i len 0 0 rfl (Nat.zero_le _)
  exact ⟨by unfold wcut; omega, h3⟩

/-- **Exact Kraft split.** With a nonincreasing profile of powers of two of total weight
`≤ 2^(B+1)`, the greedy prefix has weight EXACTLY `2^B` (divisibility), so both halves fit
in budget `B`. -/
theorem wcut_split (c : Nat → Nat) (hc : Anti c) (B i len : Nat) (h2 : 2 ≤ len)
    (hs : sumF (fun j => 2 ^ c j) i len ≤ 2 ^ (B + 1)) (hr : ¬ len ≤ wcut c B i len) :
    0 < wcut c B i len ∧ sumF (fun j => 2 ^ c j) i (wcut c B i len) ≤ 2 ^ B ∧
      sumF (fun j => 2 ^ c j) (i + wcut c B i len) (len - wcut c B i len) ≤ 2 ^ B := by
  obtain ⟨_, h1, h3, h4⟩ := grow_spec (fun j => 2 ^ c j) (2 ^ B) i len 0 0 rfl (Nat.zero_le _)
  unfold wcut at hr ⊢
  generalize grow (fun j => 2 ^ c j) (2 ^ B) i len 0 0 = r at *
  -- the first weight fits in half the budget
  have hci : c i ≤ B := by
    have e1 : sumF (fun j => 2 ^ c j) i len =
        2 ^ c i + sumF (fun j => 2 ^ c j) (i + 1) (len - 1) := by
      obtain ⟨l, rfl⟩ : ∃ l, len = l + 1 := ⟨len - 1, by omega⟩
      simp [sumF]
    have e2 := sumF_ge (fun j => 2 ^ c j) (fun _ => Nat.one_le_two_pow) (len - 1) (i + 1)
    apply Nat.le_of_not_lt
    intro hlt
    have h5 : 2 ^ (B + 1) ≤ 2 ^ c i := Nat.pow_le_pow_right (by decide) hlt
    omega
  have hcm : c (i + r) ≤ B := Nat.le_trans (hc _ _ (Nat.le_add_right i r)) hci
  have d1 : 2 ^ c (i + r) ∣ sumF (fun j => 2 ^ c j) i r :=
    sumF_dvd _ _ r i (fun j hj1 hj2 => Nat.pow_dvd_pow 2 (hc _ _ (by omega)))
  have d2 : 2 ^ c (i + r) ∣ 2 ^ B := Nat.pow_dvd_pow 2 hcm
  have hex : sumF (fun j => 2 ^ c j) i r = 2 ^ B := by
    apply Nat.le_antisymm h3
    apply Nat.le_of_not_lt
    intro hlt
    have := dvd_step d1 d2 hlt
    have := h4 (by omega)
    omega
  have hadd := sumF_add (fun j => 2 ^ c j) r (len - r) i
  rw [show r + (len - r) = len by omega] at hadd
  have hpow : 2 ^ (B + 1) = 2 ^ B * 2 := Nat.pow_succ 2 B
  have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
  refine ⟨?_, h3, by omega⟩
  apply Nat.pos_of_ne_zero
  intro h0
  rw [h0] at hex
  simp [sumF] at hex
  omega

/-- Kraft-exact alphabetic search for the first fault: offsets `[i, i + len)` relative to
`lo`; the rollout `ask lo (lo + m)` asks whether the first fault lies before `lo + m`. -/
def wseek (lo : Nat) (c : Nat → Nat) (f : Nat → Tree) : Nat → Nat → Nat → Tree
  | 0, i, _ => f i
  | B + 1, i, len =>
    if len ≤ 1 then f i
    else if len ≤ wcut c B i len then wseek lo c f B i len
    else .ask lo (lo + (i + wcut c B i len)) (wseek lo c f B i (wcut c B i len))
      (wseek lo c f B (i + wcut c B i len) (len - wcut c B i len))

theorem wseek_zero_len (lo : Nat) (c : Nat → Nat) (f : Nat → Tree) (B i : Nat) :
    wseek lo c f B i 0 = f i := by
  cases B <;> simp [wseek]

theorem wseek_run (lo : Nat) (c : Nat → Nat) (f : Nat → Tree) (hc : Anti c)
    (q : Nat → Nat → Bool) (x : Nat) (law : ∀ m, q lo (lo + m) = true ↔ x < m) :
    ∀ (B i len : Nat), sumF (fun j => 2 ^ c j) i len ≤ 2 ^ B → i ≤ x → x < i + len →
      run q (wseek lo c f B i len) = run q (f x)
  | 0, i, len, hs, h1, h2 => by
    have := sumF_ge (fun j => 2 ^ c j) (fun _ => Nat.one_le_two_pow) len i
    rw [Nat.pow_zero] at hs
    simp only [wseek]
    rw [show x = i by omega]
  | B + 1, i, len, hs, h1, h2 => by
    simp only [wseek]
    split
    · rw [show x = i by omega]
    · rename_i hlen
      split
      · rename_i hr
        have hw := wcut_spec c B i len
        have he : wcut c B i len = len := by omega
        rw [he] at hw
        exact wseek_run lo c f hc q x law B i len hw.2 h1 h2
      · rename_i hr
        obtain ⟨_, hl, hrt⟩ := wcut_split c hc B i len (by omega) hs hr
        simp only [run]
        by_cases hx : x < i + wcut c B i len
        · have hq : q lo (lo + (i + wcut c B i len)) = true := (law _).mpr hx
          simp only [hq, ↓reduceIte]
          exact wseek_run lo c f hc q x law B i _ hl h1 hx
        · have hq : q lo (lo + (i + wcut c B i len)) = false := by
            cases h : q lo (lo + (i + wcut c B i len))
            · rfl
            · exact absurd ((law _).mp h) hx
          simp only [hq, Bool.false_eq_true, ↓reduceIte]
          exact wseek_run lo c f hc q x law B _ _ hrt (by omega) (by omega)

theorem head_le (c : Nat → Nat) (i len : Nat) (h : 0 < len) :
    2 ^ c i ≤ sumF (fun j => 2 ^ c j) i len := by
  obtain ⟨l, rfl⟩ : ∃ l, len = l + 1 := ⟨len - 1, by omega⟩
  simp only [sumF]
  omega

theorem wseek_height (lo : Nat) (c : Nat → Nat) (f : Nat → Tree) (hc : Anti c) (D : Nat)
    (hf : ∀ j, height (f j) ≤ c j + D) :
    ∀ (B i len : Nat), 0 < len → sumF (fun j => 2 ^ c j) i len ≤ 2 ^ B →
      height (wseek lo c f B i len) ≤ B + D
  | 0, i, len, hp, hs => by
    have := exp_le_of_pow_le (Nat.le_trans (head_le c i len hp) hs)
    have := hf i
    simp only [wseek]
    omega
  | B + 1, i, len, hp, hs => by
    have hci := exp_le_of_pow_le (Nat.le_trans (head_le c i len hp) hs)
    simp only [wseek]
    split
    · have := hf i; omega
    · rename_i hlen
      split
      · rename_i hr
        have hw := wcut_spec c B i len
        have he : wcut c B i len = len := by omega
        rw [he] at hw
        have := wseek_height lo c f hc D hf B i len hp hw.2
        omega
      · rename_i hr
        obtain ⟨hpos, hl, hrt⟩ := wcut_split c hc B i len (by omega) hs hr
        have a1 := wseek_height lo c f hc D hf B i _ hpos hl
        have a2 := wseek_height lo c f hc D hf B _ _ (by omega) hrt
        simp only [height]
        omega

/-- Budget of the sub-problem after locating the first fault at offset `j`. -/
def gcost (H lo d j : Nat) : Nat := bits (choose (H - lo - 1 - j) d)

theorem gcost_anti (H lo d : Nat) : Anti (gcost H lo d) := by
  intro a b hab
  exact bits_mono (choose_mono d (by omega))

/-- **Generalized binary splitting** (`gbs H d L lo acc`): locate the first remaining fault
in `[lo, H)` by the Kraft-exact search, then recurse on the `d - 1` faults after it. -/
def gbs (H : Nat) : Nat → Nat → Nat → IDs → Tree
  | 0, _, _, acc => .done acc
  | d + 1, L, lo, acc =>
    wseek lo (gcost H lo d)
      (fun j => gbs H d (gcost H lo d j) (lo + j + 1) (acc ++ [lo + j]))
      (if d = 0 then L else L + 1) 0 (H - lo - d)

theorem gbs_budget (H lo d L : Nat) (hpos : 0 < H - lo - d)
    (hL : choose (H - lo) (d + 1) ≤ 2 ^ L) :
    sumF (fun j => 2 ^ gcost H lo d j) 0 (H - lo - d) ≤ 2 ^ (if d = 0 then L else L + 1) := by
  have hock := hockey (H - lo - 1) d (H - lo - d) 0 (by omega)
  rw [show H - lo - 1 + 1 - 0 - (H - lo - d) = d by omega,
    show H - lo - 1 + 1 - 0 = H - lo by omega, choose_eq_zero d (d + 1) (by omega),
    Nat.add_zero] at hock
  split
  · rename_i hd
    subst hd
    have hle : sumF (fun j => 2 ^ gcost H lo 0 j) 0 (H - lo - 0) ≤
        sumF (fun j => choose (H - lo - 1 - j) 0) 0 (H - lo - 0) := by
      apply sumF_le
      intro j _ _
      simp [gcost, choose_zero_right, bits]
    omega
  · rename_i hd
    have hle : sumF (fun j => 2 ^ gcost H lo d j) 0 (H - lo - d) ≤
        sumF (fun j => 2 * choose (H - lo - 1 - j) d) 0 (H - lo - d) := by
      apply sumF_le
      intro j _ hj
      exact pow_bits_le _ (choose_pos _ _ (by omega))
    rw [sumF_mul (fun j => choose (H - lo - 1 - j) d) 2] at hle
    rw [Nat.pow_succ]
    omega

theorem gbs_height (H : Nat) : ∀ (d L lo : Nat) (acc : IDs), choose (H - lo) d ≤ 2 ^ L →
    height (gbs H d L lo acc) ≤ L + d - 1
  | 0, L, lo, acc, _ => by simp [gbs, height]
  | d + 1, L, lo, acc, hL => by
    simp only [gbs]
    have hf : ∀ j, height (gbs H d (gcost H lo d j) (lo + j + 1) (acc ++ [lo + j])) ≤
        gcost H lo d j + (d - 1) := by
      intro j
      have := gbs_height H d (gcost H lo d j) (lo + j + 1) (acc ++ [lo + j]) (by
        rw [show H - (lo + j + 1) = H - lo - 1 - j by omega]; exact le_pow_bits _)
      omega
    by_cases hp : 0 < H - lo - d
    · have := wseek_height lo (gcost H lo d) _ (gcost_anti H lo d) (d - 1) hf _ 0 (H - lo - d) hp
        (gbs_budget H lo d L hp hL)
      have hB : (d = 0 ∧ (if d = 0 then L else L + 1) = L) ∨
          (0 < d ∧ (if d = 0 then L else L + 1) = L + 1) := by
        by_cases hd : d = 0
        · exact Or.inl ⟨hd, by simp [hd]⟩
        · exact Or.inr ⟨by omega, by simp [hd]⟩
      generalize (if d = 0 then L else L + 1) = B at this hB ⊢
      omega
    · rw [show H - lo - d = 0 by omega, wseek_zero_len]
      have h0 : gcost H lo d 0 = 0 := by
        have hc1 : choose (H - lo - 1 - 0) d ≤ 1 := by
          rcases Nat.eq_zero_or_pos d with h | h
          · subst h; rw [choose_zero_right]; exact Nat.le_refl _
          · rw [choose_eq_zero _ _ (by omega)]; decide
        have := bits_mono hc1
        have h1 : bits 1 = 0 := by decide
        unfold gcost
        omega
      have := hf 0
      omega

theorem gbs_run (H : Nat) : ∀ (d L lo : Nat) (acc xs : IDs) (q : Nat → Nat → Bool),
    choose (H - lo) d ≤ 2 ^ L → OK lo H xs → xs.length = d → Sim q lo xs →
      run q (gbs H d L lo acc) = acc ++ xs
  | 0, _, _, acc, xs, _, _, _, hl, _ => by
    have : xs = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    simp [gbs, run]
  | _ + 1, _, _, _, [], _, _, _, hl, _ => by simp at hl
  | d + 1, L, lo, acc, x :: xs, q, hL, hv, hl, hs => by
    obtain ⟨hlo, _, hv'⟩ := cons_ok.mp hv
    have hlen : xs.length = d := by simpa using hl
    have hfit := ok_cons_lt xs x lo H hv
    have hpos : 0 < H - lo - d := by omega
    have law : ∀ m, q lo (lo + m) = true ↔ x - lo < m := by
      intro m
      rw [hs lo (lo + m) (Nat.le_refl _), first_hit hv]
      omega
    simp only [gbs]
    rw [wseek_run lo (gcost H lo d) _ (gcost_anti H lo d) q (x - lo) law _ 0 (H - lo - d)
      (gbs_budget H lo d L hpos hL) (Nat.zero_le _) (by omega)]
    show run q (gbs H d (gcost H lo d (x - lo)) (lo + (x - lo) + 1)
      (acc ++ [lo + (x - lo)])) = acc ++ x :: xs
    rw [show lo + (x - lo) = x by omega]
    rw [gbs_run H d (gcost H lo d (x - lo)) (x + 1) (acc ++ [x]) xs q
      (by rw [show H - (x + 1) = H - lo - 1 - (x - lo) by omega]; exact le_pow_bits _)
      hv' hlen (tail_sim hs hlo)]
    simp

/-- Budgeted form: whenever `C(H, d) ≤ 2^L`, `gbs H d L` is correct with depth `≤ L + d - 1`. -/
theorem hwang_core (H d L : Nat) (hL : choose H d ≤ 2 ^ L) :
    height (gbs H d L 0 []) ≤ L + d - 1 ∧
      ∀ xs, OK 0 H xs → xs.length = d → run (hit xs) (gbs H d L 0 []) = xs := by
  refine ⟨gbs_height H d L 0 [] (by simpa using hL), fun xs hv hl => ?_⟩
  simpa using gbs_run H d L 0 [] xs (hit xs) (by simpa using hL) hv hl (fun _ _ _ => rfl)

/-- **Hwang's generalized binary splitting upper bound.** For all `H, d` there is an
interval-pool adaptive strategy identifying every `d`-subset of `[0, H)` in
`≤ ceil(log2 (H choose d)) + d - 1` virtual rollouts. -/
theorem hwang_splitting_upper_bound (H d : Nat) :
    ∃ t, height t ≤ bits (choose H d) + d - 1 ∧
      ∀ xs, OK 0 H xs → xs.length = d → run (hit xs) t = xs :=
  ⟨_, hwang_core H d _ (le_pow_bits _)⟩

/-- **Sandwich.** `ceil(log2 C(H,d)) ≤ OPT(H,d) ≤ ceil(log2 C(H,d)) + d - 1`, the lower bound
against ANY oracle, the upper bound with monotone-OR interval pools. -/
theorem hwang_sandwich (H d : Nat) :
    (∃ t, height t ≤ bits (choose H d) + d - 1 ∧
      ∀ xs, OK 0 H xs → xs.length = d → run (hit xs) t = xs) ∧
    ∀ (o : IDs → Nat → Nat → Bool) (t : Tree),
      (∀ xs, OK 0 H xs → xs.length = d → run (o xs) t = xs) → bits (choose H d) ≤ height t :=
  ⟨hwang_splitting_upper_bound H d, fun o t h => counting_lower H d o t h⟩

/-- **`Upper == Lower` for one fault.** The optimum is exactly `ceil(log2 H)`. -/
theorem single_upper_eq_lower (H : Nat) :
    (∃ t, height t ≤ bits H ∧ ∀ xs, OK 0 H xs → xs.length = 1 → run (hit xs) t = xs) ∧
    ∀ (o : IDs → Nat → Nat → Bool) (t : Tree),
      (∀ xs, OK 0 H xs → xs.length = 1 → run (o xs) t = xs) → bits H ≤ height t := by
  obtain ⟨⟨t, ht, hc⟩, low⟩ := hwang_sandwich H 1
  rw [choose_one] at ht low
  exact ⟨⟨t, by simpa using ht, hc⟩, low⟩

/-- **`k!` order invariance.** Rollout answers, hence the whole transcript, depend only on
the fault SET: any permutation of the fault list yields the identical run. -/
theorem kfact_order_invariance {xs ys : IDs} (p : xs.Perm ys) (t : Tree) :
    hit xs = hit ys ∧ run (hit xs) t = run (hit ys) t := by
  have h : hit xs = hit ys := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    simp only [hit, List.any_eq_true]
    exact ⟨fun ⟨x, hx, hb⟩ => ⟨x, p.mem_iff.mp hx, hb⟩,
      fun ⟨x, hx, hb⟩ => ⟨x, p.mem_iff.mpr hx, hb⟩⟩
  exact ⟨h, by rw [h]⟩

/-- Realizability witness: the Hwang tree for 2 faults among 8 skills
(`ceil(log2 28) + 1 = 6`) on two concrete fault sets. -/
theorem hwang_witness_8_2 :
    bits (choose 8 2) = 5 ∧ height (gbs 8 2 5 0 []) ≤ 6 ∧
      run (hit [1, 5]) (gbs 8 2 5 0 []) = [1, 5] ∧ run (hit [6, 7]) (gbs 8 2 5 0 []) = [6, 7] := by
  decide

/-! ## 3. Strictness witness `OPT(6,2) = 5 > LB = 4` (arbitrary pools) -/

/-- Arbitrary pool oracle: node label `(a, b)` keeps the pool `pool a b` active. -/
def poolHit (pool : Nat → Nat → IDs) (xs : IDs) : Nat → Nat → Bool :=
  fun a b => (pool a b).any (fun j => xs.contains j)

/-- Interval pools `[a, b)`. -/
def ivPool : Nat → Nat → IDs := fun a b => List.range' a (b - a)

theorem hit_eq_ivPool (xs : IDs) : hit xs = poolHit ivPool xs := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp only [hit, poolHit, ivPool, List.any_eq_true, List.mem_range'_1, Bool.and_eq_true,
    decide_eq_true_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨x, hx, ha, hb⟩
    exact ⟨x, ⟨ha, by omega⟩, hx⟩
  · rintro ⟨x, ⟨ha, hb⟩, hx⟩
    exact ⟨x, hx, ha, by omega⟩

/-- The 15 fault pairs among 6 skills. -/
def pairs6 : List IDs :=
  [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2], [1, 3], [1, 4], [1, 5], [2, 3], [2, 4],
    [2, 5], [3, 4], [3, 5], [4, 5]]

theorem pairs6_eq_worlds : worlds 0 6 2 = pairs6 := by decide

theorem any_pair (P : IDs) (i j : Nat) :
    P.any (fun k => [i, j].contains k) = (P.contains i || P.contains j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.mem_cons,
    List.mem_nil_iff, or_false]
  constructor
  · rintro ⟨k, hk, rfl | rfl⟩
    · exact Or.inl hk
    · exact Or.inr hk
  · rintro (h | h)
    · exact ⟨i, h, Or.inl rfl⟩
    · exact ⟨j, h, Or.inr rfl⟩

/-- **No balanced pool.** For EVERY pool, one side of the 15 pairs has `≥ 9` members:
`C(6 - s, 2) ∈ {15, 10, 6, 3, 1, 0}` never lands in `[7, 8]`. -/
theorem pairs6_no_balanced_pool (P : IDs) :
    9 ≤ (pairs6.filter (fun xs => P.any (fun j => xs.contains j))).length ∨
      9 ≤ (pairs6.filter (fun xs => !P.any (fun j => xs.contains j))).length := by
  cases h0 : P.contains 0 <;> cases h1 : P.contains 1 <;> cases h2 : P.contains 2 <;>
    cases h3 : P.contains 3 <;> cases h4 : P.contains 4 <;> cases h5 : P.contains 5 <;>
    simp only [pairs6, List.filter_cons, List.filter_nil, any_pair, h0, h1, h2, h3, h4, h5,
      Bool.or_true, Bool.or_false, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil] <;> omega

/-- One rollout splits the identified set; each side must fit in its subtree. -/
theorem split_lower (o : IDs → Nat → Nat → Bool) (a b : Nat) (l r : Tree) (hs : List IDs)
    (nd : hs.Nodup) (ok : ∀ h ∈ hs, run (o h) (.ask a b l r) = h) :
    (hs.filter (fun h => o h a b)).length ≤ 2 ^ height l ∧
      (hs.filter (fun h => !o h a b)).length ≤ 2 ^ height r := by
  constructor
  · apply identify_le _ (List.filter_sublist.nodup nd) o l
    intro h hh
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hh
    have := ok h hm
    simp only [run, ht, ↓reduceIte] at this
    exact this
  · apply identify_le _ (List.filter_sublist.nodup nd) o r
    intro h hh
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hh
    have := ok h hm
    have hf : o h a b = false := by simpa using ht
    simp only [run, hf, Bool.false_eq_true, ↓reduceIte] at this
    exact this

/-- **`[OBSTRUCTION]` Pool lower bound `OPT(6,2) ≥ 5`.** No adaptive strategy with
ARBITRARY pools identifies every fault pair among 6 skills in 4 rollouts. -/
theorem opt_6_2_lower (pool : Nat → Nat → IDs) (t : Tree)
    (ok : ∀ xs ∈ pairs6, run (poolHit pool xs) t = xs) : 5 ≤ height t := by
  have nd : pairs6.Nodup := by decide
  cases t with
  | done y =>
    have := identify_le pairs6 nd (poolHit pool) (.done y) ok
    simp [height, pairs6] at this
  | ask a b l r =>
    apply Nat.le_of_not_lt
    intro hlt
    have hl : height l ≤ 3 := by simp only [height] at hlt; omega
    have hr : height r ≤ 3 := by simp only [height] at hlt; omega
    have h8l : 2 ^ height l ≤ 8 := Nat.le_trans (Nat.pow_le_pow_right (by decide) hl) (by decide)
    have h8r : 2 ^ height r ≤ 8 := Nat.le_trans (Nat.pow_le_pow_right (by decide) hr) (by decide)
    obtain ⟨s1, s2⟩ := split_lower (poolHit pool) a b l r pairs6 nd ok
    rcases pairs6_no_balanced_pool (pool a b) with h | h
    · have : (pairs6.filter (fun h => poolHit pool h a b)).length =
          (pairs6.filter (fun xs => (pool a b).any (fun j => xs.contains j))).length := rfl
      omega
    · have : (pairs6.filter (fun h => !poolHit pool h a b)).length =
          (pairs6.filter (fun xs => !(pool a b).any (fun j => xs.contains j))).length := rfl
      omega

/-- Realizability witness: the Hwang tree for `(6, 2)` with budget `L = 4` runs every pair. -/
theorem gbs_6_2_witness :
    height (gbs 6 2 4 0 []) = 5 ∧ ∀ xs ∈ pairs6, run (hit xs) (gbs 6 2 4 0 []) = xs := by
  decide

/-- **Strictness witness `OPT(6,2) = 5 > LB = 4`.** The counting bound is `4`; five rollouts
are attained (interval pools); four are impossible even with arbitrary pools. -/
theorem opt_6_2_exceeds_lb_witness :
    bits (choose 6 2) = 4 ∧
    (∃ t, height t = 5 ∧ ∀ xs ∈ pairs6, run (poolHit ivPool xs) t = xs) ∧
    (∀ (pool : Nat → Nat → IDs) (t : Tree),
      (∀ xs ∈ pairs6, run (poolHit pool xs) t = xs) → 5 ≤ height t) ∧
    bits (choose 6 2) < 5 := by
  refine ⟨by decide, ⟨gbs 6 2 4 0 [], gbs_6_2_witness.1, fun xs hx => ?_⟩, opt_6_2_lower,
    by decide⟩
  rw [← hit_eq_ivPool]
  exact gbs_6_2_witness.2 xs hx

/-- **`[OBSTRUCTION]` Necessity of the budget `C(H,d) ≤ 2^L`.** With `L = 3 < bits 15` the
splitting tree misidentifies a fault pair. -/
theorem hwang_budget_necessary :
    ¬ choose 6 2 ≤ 2 ^ 3 ∧ run (hit [4, 5]) (gbs 6 2 3 0 []) ≠ [4, 5] := by
  decide

/-! ## 4. Unknown-`d` peeling: termination and clean stop -/

/-- A pool-probe strategy: `node pool yes no`. -/
inductive Probe (α : Type) where
  | leaf : α → Probe α
  | node : List Nat → Probe α → Probe α → Probe α

namespace Probe

variable {α : Type}

def eval : Probe α → (List Nat → Bool) → α
  | leaf a, _ => a
  | node q l r, O => if O q then eval l O else eval r O

def depth : Probe α → Nat
  | leaf _ => 0
  | node _ l r => max (depth l) (depth r) + 1

/-- Rollouts actually spent on the path the oracle selects. -/
def cost : Probe α → (List Nat → Bool) → Nat
  | leaf _, _ => 0
  | node q l r, O => (if O q then cost l O else cost r O) + 1

theorem cost_le_depth : ∀ (t : Probe α) (O : List Nat → Bool), t.cost O ≤ t.depth
  | leaf _, _ => by simp [cost, depth]
  | node q l r, O => by
    have hl := cost_le_depth l O
    have hr := cost_le_depth r O
    have m1 := Nat.le_max_left l.depth r.depth
    have m2 := Nat.le_max_right l.depth r.depth
    simp only [cost, depth]
    split <;> omega

end Probe

/-- Binary splitting: test the left half, recurse into the half that reproduces. -/
def bisect : Nat → List Nat → Probe Nat
  | 0, xs => .leaf (xs.headD 0)
  | k + 1, xs =>
    if xs.length ≤ 1 then .leaf (xs.headD 0)
    else .node (xs.take (xs.length / 2)) (bisect k (xs.take (xs.length / 2)))
      (bisect k (xs.drop (xs.length / 2)))

theorem bisect_depth : ∀ (k : Nat) (xs : List Nat), (bisect k xs).depth ≤ k
  | 0, xs => by simp [bisect, Probe.depth]
  | k + 1, xs => by
    simp only [bisect]
    split
    · simp [Probe.depth]
    · have h1 := bisect_depth k (xs.take (xs.length / 2))
      have h2 := bisect_depth k (xs.drop (xs.length / 2))
      have := Nat.max_le.mpr ⟨h1, h2⟩
      simp only [Probe.depth]
      omega

theorem short_any {bad : Nat → Bool} {xs : List Nat} (hl : xs.length ≤ 1)
    (ha : xs.any bad = true) : xs.headD 0 ∈ xs ∧ bad (xs.headD 0) = true := by
  match xs, hl, ha with
  | [], _, ha => simp at ha
  | [x], _, ha => simp_all
  | _ :: _ :: _, hl, _ => simp at hl

/-- Under a monotone-OR oracle, bisection returns a true fault of a pool of length `≤ 2^k`. -/
theorem bisect_finds (bad : Nat → Bool) :
    ∀ (k : Nat) (xs : List Nat), xs.length ≤ 2 ^ k → xs.any bad = true →
      (bisect k xs).eval (fun S => S.any bad) ∈ xs ∧
        bad ((bisect k xs).eval (fun S => S.any bad)) = true
  | 0, xs, hl, ha => by
    simp only [bisect, Probe.eval]
    exact short_any (by simpa using hl) ha
  | k + 1, xs, hl, ha => by
    simp only [bisect]
    split
    · rename_i h1
      simp only [Probe.eval]
      exact short_any h1 ha
    · rename_i hgt
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      rw [hpow] at hl
      have split_any : xs.any bad =
          ((xs.take (xs.length / 2)).any bad || (xs.drop (xs.length / 2)).any bad) := by
        rw [← List.any_append, List.take_append_drop]
      simp only [Probe.eval]
      split
      · rename_i ht
        have hlen : (xs.take (xs.length / 2)).length ≤ 2 ^ k := by
          simp only [List.length_take]
          omega
        obtain ⟨m, b⟩ := bisect_finds bad k _ hlen ht
        exact ⟨List.mem_of_mem_take m, b⟩
      · rename_i ht
        have hd : (xs.drop (xs.length / 2)).any bad = true := by
          rw [split_any, Bool.or_eq_true] at ha
          exact ha.resolve_left ht
        have hlen : (xs.drop (xs.length / 2)).length ≤ 2 ^ k := by
          simp only [List.length_drop]
          omega
        obtain ⟨m, b⟩ := bisect_finds bad k _ hlen hd
        exact ⟨List.mem_of_mem_drop m, b⟩

/-- Repeated bisection with exclusion, `d` UNKNOWN, `fuel` rounds. Precondition: the pool
reproduces the failure. Returns (reported faults, virtual rollouts, clean stop). -/
def peel (O : List Nat → Bool) (k : Nat) : Nat → List Nat → List Nat × Nat × Bool
  | 0, _ => ([], 0, false)
  | f + 1, xs =>
    let t := bisect k xs
    let r := t.eval O
    let ys := xs.filter (fun x => x != r)
    if O ys then
      let p := peel O k f ys
      (r :: p.1, t.cost O + 1 + p.2.1, p.2.2)
    else ([r], t.cost O + 1, true)

theorem peel_sound (bad : Nat → Bool) (k : Nat) :
    ∀ (f : Nat) (xs : List Nat), xs.length ≤ 2 ^ k → xs.any bad = true →
      ∀ r ∈ (peel (fun S => S.any bad) k f xs).1, r ∈ xs ∧ bad r = true
  | 0, _, _, _ => by simp [peel]
  | f + 1, xs, hl, ha => by
    obtain ⟨m, b⟩ := bisect_finds bad k xs hl ha
    simp only [peel]
    split
    · rename_i hy
      intro r hr
      rcases List.mem_cons.mp hr with hr | hr
      · rw [hr]; exact ⟨m, b⟩
      · have hyl := Nat.le_trans
          (List.length_filter_le (fun x => x != (bisect k xs).eval (fun S => S.any bad)) xs) hl
        obtain ⟨m2, b2⟩ := peel_sound bad k f _ hyl hy r hr
        exact ⟨(List.mem_filter.mp m2).1, b2⟩
    · intro r hr
      rw [List.mem_singleton.mp hr]
      exact ⟨m, b⟩

theorem peel_complete (bad : Nat → Bool) (k : Nat) :
    ∀ (f : Nat) (xs : List Nat), xs.length ≤ 2 ^ k →
      (peel (fun S => S.any bad) k f xs).2.2 = true →
      ∀ x ∈ xs, bad x = true → x ∈ (peel (fun S => S.any bad) k f xs).1
  | 0, _, _, h => by simp [peel] at h
  | f + 1, xs, hl, hd => by
    simp only [peel] at hd ⊢
    have hyl := Nat.le_trans
      (List.length_filter_le (fun x => x != (bisect k xs).eval (fun S => S.any bad)) xs) hl
    cases hy : (xs.filter (fun x => x != (bisect k xs).eval (fun S => S.any bad))).any bad
    · simp only [hy, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      intro x hx bx
      by_cases e : x = (bisect k xs).eval (fun S => S.any bad)
      · rw [e]; exact List.mem_singleton_self _
      · have mx : x ∈ xs.filter (fun y => y != (bisect k xs).eval (fun S => S.any bad)) :=
          List.mem_filter.mpr ⟨hx, by simpa using e⟩
        have h2 := List.any_eq_true.mpr ⟨x, mx, bx⟩
        rw [hy] at h2
        exact absurd h2 (by decide)
    · simp only [hy, ↓reduceIte] at hd ⊢
      intro x hx bx
      by_cases e : x = (bisect k xs).eval (fun S => S.any bad)
      · rw [e]; exact List.mem_cons_self ..
      · have mx : x ∈ xs.filter (fun y => y != (bisect k xs).eval (fun S => S.any bad)) :=
          List.mem_filter.mpr ⟨hx, by simpa using e⟩
        exact List.mem_cons_of_mem _ (peel_complete bad k f _ hyl hd x mx bx)

/-- At most `k + 1` virtual rollouts per reported fault. -/
theorem peel_cost (O : List Nat → Bool) (k : Nat) :
    ∀ (f : Nat) (xs : List Nat), (peel O k f xs).2.1 ≤ (k + 1) * (peel O k f xs).1.length
  | 0, _ => by simp [peel]
  | f + 1, xs => by
    have hc := Nat.le_trans (Probe.cost_le_depth (bisect k xs) O) (bisect_depth k xs)
    simp only [peel]
    split
    · have ih := peel_cost O k f (xs.filter (fun x => x != (bisect k xs).eval O))
      simp only [List.length_cons, Nat.mul_succ]
      generalize (k + 1) * (peel O k f (xs.filter (fun x => x != (bisect k xs).eval O))).1.length
        = z at ih ⊢
      omega
    · simp only [List.length_singleton, Nat.mul_one]
      omega

theorem filter_filter_len_le (p q : Nat → Bool) :
    ∀ xs : List Nat, ((xs.filter p).filter q).length ≤ (xs.filter q).length
  | [] => by simp
  | y :: ys => by
    have ih := filter_filter_len_le p q ys
    cases hp : p y <;> cases hq : q y <;>
      simp only [List.filter_cons, hp, hq, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;>
      omega

/-- Excluding one reported fault strictly lowers the fault count. -/
theorem count_drop (bad : Nat → Bool) (r : Nat) (hr : bad r = true) :
    ∀ xs : List Nat, r ∈ xs →
      ((xs.filter (fun x => x != r)).filter bad).length + 1 ≤ (xs.filter bad).length
  | [], h => by simp at h
  | y :: ys, h => by
    by_cases hy : y = r
    · subst hy
      have hle := filter_filter_len_le (fun x => x != y) bad ys
      simp only [List.filter_cons, bne_self_eq_false, hr, ↓reduceIte, Bool.false_eq_true,
        List.length_cons]
      omega
    · have hm : r ∈ ys := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hy
        · exact h
      have ih := count_drop bad r hr ys hm
      have hne : (y != r) = true := by simpa using hy
      cases hb : bad y <;>
        simp only [List.filter_cons, hne, hb, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;>
        omega

theorem any_count {bad : Nat → Bool} {xs : List Nat} (h : xs.any bad = true) :
    0 < (xs.filter bad).length := by
  obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp h
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, hb⟩)

theorem peel_stops (bad : Nat → Bool) (k : Nat) :
    ∀ (f : Nat) (xs : List Nat), xs.length ≤ 2 ^ k → xs.any bad = true →
      (xs.filter bad).length ≤ f → (peel (fun S => S.any bad) k f xs).2.2 = true
  | 0, xs, _, ha, hc => by have := any_count ha; omega
  | f + 1, xs, hl, ha, hc => by
    obtain ⟨m, b⟩ := bisect_finds bad k xs hl ha
    have hdrop := count_drop bad _ b xs m
    have hyl := Nat.le_trans
      (List.length_filter_le (fun x => x != (bisect k xs).eval (fun S => S.any bad)) xs) hl
    simp only [peel]
    cases hy : (xs.filter (fun x => x != (bisect k xs).eval (fun S => S.any bad))).any bad
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      exact peel_stops bad k f _ hyl hy (by omega)

/-- **Unknown-`d` peel termination.** If the pool reproduces the failure and the number of
faults is `< fuel` (indeed `≤ fuel` suffices), peeling stops CLEANLY, reports EXACTLY the
fault set, and spends at most `k + 1` rollouts per fault. -/
theorem peel_clean_stop (bad : Nat → Bool) (k f : Nat) (xs : List Nat)
    (hl : xs.length ≤ 2 ^ k) (ha : xs.any bad = true) (hc : (xs.filter bad).length < f) :
    (peel (fun S => S.any bad) k f xs).2.2 = true ∧
      (∀ x, x ∈ (peel (fun S => S.any bad) k f xs).1 ↔ x ∈ xs ∧ bad x = true) ∧
      (peel (fun S => S.any bad) k f xs).2.1 ≤ (k + 1) * (peel (fun S => S.any bad) k f xs).1.length := by
  have hs := peel_stops bad k f xs hl ha (Nat.le_of_lt hc)
  refine ⟨hs, fun x => ⟨fun hx => peel_sound bad k f xs hl ha x hx,
    fun ⟨hx, hb⟩ => peel_complete bad k f xs hl hs x hx hb⟩, peel_cost _ k f xs⟩

/-- Stage-8 oracle: two injected Day-1 poison beliefs, skills 17 and 143. -/
def badPair (S : List Nat) : Bool := S.any (fun x => x == 17 || x == 143)

set_option maxRecDepth 200000 in
/-- Realizability witness at the Stage-8 instance: fuel 3 > 2 faults, clean stop, both
faults, 17 rollouts `≤ 2·ceil(log2 200) + 2 = 18`. -/
theorem killbar_200 :
    peel badPair 8 3 (List.range 200) = ([17, 143], 17, true) ∧ 17 ≤ 2 * 8 + 2 := by
  decide

set_option maxRecDepth 200000 in
/-- **`[OBSTRUCTION]` The fuel hypothesis is tight.** With `fuel = #faults - 1 = 1` the peel
does NOT stop cleanly and misses skill 143. -/
theorem peel_fuel_obstruction :
    (peel badPair 8 1 (List.range 200)).2.2 = false ∧
      143 ∉ (peel badPair 8 1 (List.range 200)).1 := by
  decide

/-- AND-interaction failure: it reproduces only when skills 0 AND 1 are both kept. -/
def andOrc (S : List Nat) : Bool := S.any (· == 0) && S.any (· == 1)

/-- **`[OBSTRUCTION]` Necessity of monotone OR.** Peeling stops "cleanly" after reporting
only skill 1, although skill 0 is necessary for the failure. -/
theorem and_trigger_breaks :
    andOrc [0, 1, 2, 3] = true ∧ peel andOrc 2 3 [0, 1, 2, 3] = ([1], 3, true) ∧
      andOrc [1, 2, 3] = false := by
  decide

/-! ## 5. The `B`-parallel round frontier `(B + 1)^r` -/

/-- A round of `B` parallel threshold probes `x < c` returns the answer vector; it is
encoded by the rank `#{c ∈ cuts | c ≤ x}` (see `round_answers_iff_rank`). -/
def rank (cuts : List Nat) (x : Nat) : Nat := (cuts.filter (fun c => decide (c ≤ x))).length

/-- An `r`-round strategy: each round issues `cuts` in parallel and branches on the rank. -/
inductive PTree where
  | leaf (a : Nat)
  | round (cuts : List Nat) (next : Nat → PTree)

def peval (x : Nat) : PTree → Nat
  | .leaf a => a
  | .round cuts next => peval x (next (rank cuts x))

/-- `Fits B r t`: at most `r` rounds, at most `B` probes per round. -/
inductive Fits (B : Nat) : Nat → PTree → Prop
  | leaf (r a : Nat) : Fits B r (.leaf a)
  | round (r : Nat) (cuts : List Nat) (next : Nat → PTree) :
      cuts.length ≤ B → (∀ k, Fits B r (next k)) → Fits B (r + 1) (.round cuts next)

/-- All outputs reachable with ranks in `[0, B]`. -/
def pouts (B : Nat) : PTree → List Nat
  | .leaf a => [a]
  | .round _ next => (List.range (B + 1)).flatMap (fun k => pouts B (next k))

theorem rank_le (cuts : List Nat) (x : Nat) : rank cuts x ≤ cuts.length :=
  List.length_filter_le _ _

theorem peval_mem (B : Nat) : ∀ (r : Nat) (t : PTree), Fits B r t → ∀ x, peval x t ∈ pouts B t := by
  intro r t h
  induction h with
  | leaf => intro x; simp [peval, pouts]
  | round r cuts next hc _ ih =>
    intro x
    simp only [peval, pouts, List.mem_flatMap, List.mem_range]
    exact ⟨rank cuts x, by have := rank_le cuts x; omega, ih _ x⟩

theorem flatMap_range_len (K : Nat) (g : Nat → List Nat) (hg : ∀ k, (g k).length ≤ K) :
    ∀ m, ((List.range m).flatMap g).length ≤ m * K
  | 0 => by simp
  | m + 1 => by
    have ih := flatMap_range_len K g hg m
    rw [List.range_succ, List.flatMap_append, List.length_append, Nat.succ_mul]
    have := hg m
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

theorem pouts_len (B : Nat) : ∀ (r : Nat) (t : PTree), Fits B r t → (pouts B t).length ≤ (B + 1) ^ r := by
  intro r t h
  induction h with
  | leaf r a =>
    simp only [pouts, List.length_singleton]
    exact Nat.pow_pos (Nat.succ_pos B)
  | round r cuts next _ _ ih =>
    simp only [pouts]
    rw [Nat.pow_succ, Nat.mul_comm]
    exact flatMap_range_len _ _ ih (B + 1)

theorem rank_mono (cuts : List Nat) {x y : Nat} (h : x ≤ y) : rank cuts x ≤ rank cuts y := by
  induction cuts with
  | nil => simp [rank]
  | cons c cs ih =>
    simp only [rank, List.filter_cons] at ih ⊢
    by_cases h1 : c ≤ x
    · have h2 : c ≤ y := by omega
      simp [h1, h2]; omega
    · by_cases h2 : c ≤ y
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega

theorem rank_lt (cuts : List Nat) {x y c : Nat} (hc : c ∈ cuts) (h1 : x < c) (h2 : c ≤ y) :
    rank cuts x < rank cuts y := by
  induction cuts with
  | nil => simp at hc
  | cons c' cs ih =>
    have hm := rank_mono cs (show x ≤ y by omega)
    simp only [rank, List.filter_cons] at ih hm ⊢
    rcases List.mem_cons.mp hc with e | e
    · have n1 : ¬ c' ≤ x := by omega
      have n2 : c' ≤ y := by omega
      simp [n1, n2]; omega
    · have ih' := ih e
      by_cases a1 : c' ≤ x
      · have a2 : c' ≤ y := by omega
        simp [a1, a2]; omega
      · by_cases a2 : c' ≤ y
        · simp [a1, a2]; omega
        · simp [a1, a2]; omega

theorem rank_answers (cuts : List Nat) (x : Nat) :
    rank cuts x = ((cuts.map (fun c => decide (x < c))).filter (fun b => !b)).length := by
  induction cuts with
  | nil => simp [rank]
  | cons c cs ih =>
    simp only [rank, List.filter_cons, List.map_cons] at ih ⊢
    by_cases h : c ≤ x
    · have : ¬ x < c := by omega
      simp [h, this]; omega
    · have : x < c := by omega
      simp [h, this]; omega

/-- **The rank model is faithful.** Two hypotheses get the same parallel answer vector iff
they get the same rank: a strategy branching on the full vector is no stronger. -/
theorem round_answers_iff_rank (cuts : List Nat) (x y : Nat) :
    cuts.map (fun c => decide (x < c)) = cuts.map (fun c => decide (y < c)) ↔
      rank cuts x = rank cuts y := by
  constructor
  · intro h
    rw [rank_answers, rank_answers, h]
  · intro h
    apply List.map_congr_left
    intro c hc
    rcases Nat.le_total x y with hxy | hxy
    · by_cases h1 : x < c
      · by_cases h2 : y < c
        · simp [h1, h2]
        · have := rank_lt cuts (y := y) hc h1 (by omega); omega
      · have h2 : ¬ y < c := by omega
        simp [h1, h2]
    · by_cases h1 : y < c
      · by_cases h2 : x < c
        · simp [h1, h2]
        · have := rank_lt cuts (y := x) hc h1 (by omega); omega
      · have h2 : ¬ x < c := by omega
        simp [h1, h2]

/-- Balanced `(B+1)`-ary ladder over `[lo, lo + (B+1)^r)`. -/
def ladder (B : Nat) : Nat → Nat → PTree
  | 0, lo => .leaf lo
  | r + 1, lo =>
    .round ((List.range B).map (fun i => lo + (i + 1) * (B + 1) ^ r))
      (fun k => ladder B r (lo + k * (B + 1) ^ r))

theorem ladder_fits (B : Nat) : ∀ (r lo : Nat), Fits B r (ladder B r lo)
  | 0, lo => .leaf 0 lo
  | r + 1, lo => .round r _ _ (by simp) (fun k => ladder_fits B r _)

theorem rank_ladder (lo s x : Nat) (hs : 0 < s) (hx : lo ≤ x) :
    ∀ B, rank ((List.range B).map (fun i => lo + (i + 1) * s)) x = min B ((x - lo) / s)
  | 0 => by simp [rank]
  | B + 1 => by
    have ih := rank_ladder lo s x hs hx B
    simp only [rank] at ih ⊢
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih]
    have key : lo + (B + 1) * s ≤ x ↔ B + 1 ≤ (x - lo) / s := by
      rw [Nat.le_div_iff_mul_le hs]; omega
    by_cases h : lo + (B + 1) * s ≤ x
    · have := key.mp h
      simp [h]; omega
    · have : ¬ B + 1 ≤ (x - lo) / s := fun h' => h (key.mpr h')
      simp [h]; omega

theorem ladder_eval (B : Nat) : ∀ (r lo x : Nat), lo ≤ x → x < lo + (B + 1) ^ r →
    peval x (ladder B r lo) = x
  | 0, lo, x, h1, h2 => by simp only [Nat.pow_zero] at h2; simp only [ladder, peval]; omega
  | r + 1, lo, x, h1, h2 => by
    have hs : 0 < (B + 1) ^ r := Nat.pow_pos (Nat.succ_pos B)
    simp only [ladder, peval]
    rw [rank_ladder lo _ x hs h1 B]
    have hq : (x - lo) / (B + 1) ^ r < B + 1 := by
      rw [Nat.div_lt_iff_lt_mul hs]
      rw [Nat.pow_succ] at h2
      rw [Nat.mul_comm]; omega
    rw [show min B ((x - lo) / (B + 1) ^ r) = (x - lo) / (B + 1) ^ r by omega]
    apply ladder_eval B r
    · have := Nat.div_mul_le_self (x - lo) ((B + 1) ^ r)
      omega
    · have e := Nat.div_add_mod (x - lo) ((B + 1) ^ r)
      have m := Nat.mod_lt (x - lo) hs
      rw [Nat.mul_comm] at e
      omega

/-- **`B`-parallel round frontier.** Any `r`-round strategy with `≤ B` parallel threshold
probes per round identifies at most `(B+1)^r` hypotheses, and the ladder identifies exactly
`(B+1)^r` consecutive hypotheses in `r` rounds. -/
theorem parallel_b_rounds_lower_bound (B : Nat) :
    (∀ (r : Nat) (t : PTree) (xs : List Nat), Fits B r t → xs.Nodup →
      (∀ x ∈ xs, peval x t = x) → xs.length ≤ (B + 1) ^ r) ∧
    (∀ r lo : Nat, Fits B r (ladder B r lo) ∧
      ∀ x, lo ≤ x → x < lo + (B + 1) ^ r → peval x (ladder B r lo) = x) := by
  refine ⟨fun r t xs hf nd hx => ?_, fun r lo => ⟨ladder_fits B r lo, ladder_eval B r lo⟩⟩
  apply Nat.le_trans _ (pouts_len B r t hf)
  apply nd.length_le_of_subset
  intro x hm
  exact hx x hm ▸ peval_mem B r t hf x

/-- **`[OBSTRUCTION]`** `(B+1)^r + 1` hypotheses are impossible; e.g. 10 skills cannot be
localized in 2 rounds of 2 parallel probes. -/
theorem parallel_overflow_obstruction (t : PTree) (hf : Fits 2 2 t) :
    ¬ ∀ x ∈ List.range 10, peval x t = x := by
  intro h
  have := (parallel_b_rounds_lower_bound 2).1 2 t (List.range 10) hf List.nodup_range h
  simp at this

/-- Realizability witness: 9 skills in 2 rounds of 2 parallel probes (vs 4 sequential). -/
theorem ladder_witness_9 : ∀ x ∈ List.range 9, peval x (ladder 2 2 0) = x := by decide

end Jubilee.V7.M33
