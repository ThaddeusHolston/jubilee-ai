import Init

/-!
# V8-M06. Exact checkpoint repair and the change of representation

The slot e is one-based. A public checkpoint and the original hot trajectory are
common to the whole cube. A probe returns one independent bit. A deterministic
finite decision tree may adapt, repeat, or read irrelevant addresses. It must
return the state after literal deletion on every tape. Only raw calls are priced.

The second experiment preprocesses ordered endomorphisms. It charges internal
map compositions on one eager update, separately from construction, leaf changes,
table size and final evaluation. No serial latency or machine-time lower bound.
-/

set_option autoImplicit false

namespace V8M06

structure Cut where
  T : Nat
  e : Nat
  positive : 0 < e
  bounded : e ≤ T

def slots (c : Cut) := List.range' (c.e + 1) (c.T - c.e)

theorem slots_spec (c : Cut) :
    (slots c).length = c.T - c.e ∧ (slots c).Nodup ∧
    ∀ j, j ∈ slots c ↔ c.e < j ∧ j ≤ c.T := by
  refine ⟨List.length_range', List.nodup_range' 1, ?_⟩
  intro j
  have := c.bounded
  rw [slots, List.mem_range'_1]
  omega

abbrev Tape := Nat → Bool

def flipAt (x : Tape) (j : Nat) : Tape :=
  fun i => if i = j then !(x i) else x i

/-! The phase is a public alternating slot tag, independent of the tape.
The live region need only be closed and injective along the cold computation.
All hypotheses are local transition laws, with no probe lower bound assumed. -/

structure Cube (S A : Type) where
  step : S → A → S
  start : S
  pad : A
  receipt : A
  label : Bool → Bool → A
  hidden : Bool → S
  live : Bool → S → Prop
  idle : step start pad = start
  hit : step start receipt = hidden false
  ready : live false start
  blind : ∀ p v, step (hidden p) (label p v) = hidden (!p)
  closed : ∀ p v s, live p s → live (!p) (step s (label p v))
  separate : ∀ p v s, live p s → step s (label p (!v)) ≠ step s (label p v)
  inject : ∀ p v s t, live p s → live p t →
    step s (label p v) = step t (label p v) → s = t

variable {S A : Type}

def word (d : Cube S A) (x : Tape) : Bool → List Nat → List A
  | _, [] => []
  | p, i :: is => d.label p (x i) :: word d x (!p) is

def before (d : Cube S A) (c : Cut) := List.replicate (c.e - 1) d.pad

def trace (d : Cube S A) (c : Cut) (x : Tape) :=
  before d c ++ d.receipt :: word d x false (slots c)

def cold (d : Cube S A) (c : Cut) (x : Tape) :=
  ((trace d c x).eraseIdx (c.e - 1)).foldl d.step d.start

theorem word_length (d : Cube S A) (x : Tape) (p : Bool) (is : List Nat) :
    (word d x p is).length = is.length := by
  induction is generalizing p with
  | nil => rfl
  | cons i is ih => simp only [word, List.length_cons, ih]

theorem trace_length (d : Cube S A) (c : Cut) (x : Tape) :
    (trace d c x).length = c.T := by
  have := c.positive
  have := c.bounded
  simp only [trace, before, List.length_append, List.length_replicate,
    List.length_cons, word_length, (slots_spec c).1]
  omega

theorem checkpoint (d : Cube S A) (c : Cut) :
    (before d c).foldl d.step d.start = d.start := by
  unfold before
  induction c.e - 1 with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, d.idle, ih]

theorem hot_prefix_blind (d : Cube S A) (x y : Tape) (p : Bool) (is : List Nat)
    (k : Nat) :
    ((word d x p is).take k).foldl d.step (d.hidden p) =
    ((word d y p is).take k).foldl d.step (d.hidden p) := by
  induction is generalizing p k with
  | nil => rfl
  | cons i is ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [word, List.take_succ_cons, List.foldl_cons, d.blind]
      exact ih (!p) k

theorem original_hot_equal (d : Cube S A) (c : Cut) (x y : Tape) :
    (trace d c x).foldl d.step d.start = (trace d c y).foldl d.step d.start := by
  simp only [trace, List.foldl_append, checkpoint, List.foldl_cons, d.hit]
  have h := hot_prefix_blind d x y false (slots c) (slots c).length
  simpa only [List.take_of_length_le (Nat.le_of_eq (word_length d x false (slots c))),
    List.take_of_length_le (Nat.le_of_eq (word_length d y false (slots c)))] using h

theorem cold_from_checkpoint (d : Cube S A) (c : Cut) (x : Tape) :
    cold d c x = (word d x false (slots c)).foldl d.step d.start := by
  have len : (before d c).length = c.e - 1 := List.length_replicate
  rw [cold, trace, List.eraseIdx_append_of_length_le (Nat.le_of_eq len),
      len, Nat.sub_self, List.eraseIdx_cons_zero, List.foldl_append, checkpoint]

theorem word_congr (d : Cube S A) (x y : Tape) (p : Bool) (is : List Nat)
    (h : ∀ i ∈ is, x i = y i) : word d x p is = word d y p is := by
  induction is generalizing p with
  | nil => rfl
  | cons i is ih =>
    rw [word, word, h i (by simp), ih (!p) (fun j hj => h j (by simp [hj]))]

theorem live_fold_injective (d : Cube S A) (x : Tape) (p : Bool) (is : List Nat)
    (s t : S) (hs : d.live p s) (ht : d.live p t)
    (eq : (word d x p is).foldl d.step s = (word d x p is).foldl d.step t) : s = t := by
  induction is generalizing p s t with
  | nil => exact eq
  | cons i is ih =>
    apply d.inject p (x i) s t hs ht
    exact ih (!p) _ _ (d.closed p (x i) s hs) (d.closed p (x i) t ht) eq

theorem flip_changes_fold (d : Cube S A) (x : Tape) (p : Bool) (is : List Nat)
    (j : Nat) (distinct : is.Nodup) (mem : j ∈ is) (s : S) (hs : d.live p s) :
    (word d (flipAt x j) p is).foldl d.step s ≠ (word d x p is).foldl d.step s := by
  induction is generalizing p s with
  | nil => contradiction
  | cons i is ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    simp only [word, List.foldl_cons]
    by_cases h : i = j
    · subst j
      have agree (k : Nat) (hk : k ∈ is) : flipAt x i k = x k := by
        have ne : k ≠ i := fun eq => fresh (eq ▸ hk)
        simp [flipAt, ne]
      rw [word_congr d _ x (!p) is agree, show flipAt x i i = !(x i) by simp [flipAt]]
      intro eq
      exact d.separate p (x i) s hs (live_fold_injective d x (!p) is _ _
        (d.closed p _ s hs) (d.closed p _ s hs) eq)
    · rw [show flipAt x j i = x i by simp [flipAt, h]]
      exact ih (!p) tail ((List.mem_cons.mp mem).resolve_left (Ne.symm h)) _
        (d.closed p (x i) s hs)

theorem every_slot_pivotal (d : Cube S A) (c : Cut) (x : Tape) (j : Nat)
    (hj : j ∈ slots c) : cold d c (flipAt x j) ≠ cold d c x := by
  rw [cold_from_checkpoint, cold_from_checkpoint]
  exact flip_changes_fold d x false _ j (slots_spec c).2.1 hj d.start d.ready

/-! A strategy is selected before the tape. Its output type is the actual state.
The run records all paid calls in order, including duplicates. -/

inductive Plan (S : Type) where
  | stop (s : S)
  | read (i : Nat) (next : Bool → Plan S)

def run (x : Tape) : Plan S → List Nat × S
  | .stop s => ([], s)
  | .read i next =>
    let result := run x (next (x i))
    (i :: result.1, result.2)

def Exact (d : Cube S A) (c : Cut) (q : Plan S) : Prop :=
  ∀ x, (run x q).2 = cold d c x

def Fits (d : Cube S A) (c : Cut) (budget : Nat) : Prop :=
  ∃ q, Exact d c q ∧ ∀ x, (run x q).1.length ≤ budget

theorem transcript_congr (q : Plan S) (x y : Tape)
    (h : ∀ i ∈ (run x q).1, x i = y i) : run x q = run y q := by
  induction q with
  | stop => rfl
  | read i next ih =>
    simp only [run, List.mem_cons] at h
    have e := ih (x i) (fun j hj => h j (Or.inr hj))
    simp only [run, ← h i (Or.inl rfl), e]

theorem every_exact_path_covers (d : Cube S A) (c : Cut) (q : Plan S)
    (ok : Exact d c q) (x : Tape) : slots c ⊆ (run x q).1 := by
  intro j hj
  by_cases seen : j ∈ (run x q).1
  · exact seen
  · have agree (i : Nat) (hi : i ∈ (run x q).1) : x i = flipAt x j i := by
      have ne : i ≠ j := fun eq => seen (eq ▸ hi)
      simp [flipAt, ne]
    have eq := congrArg Prod.snd (transcript_congr q x _ agree)
    rw [ok x, ok (flipAt x j)] at eq
    exact (every_slot_pivotal d c x j hj eq.symm).elim

theorem raw_path_floor (d : Cube S A) (c : Cut) (q : Plan S)
    (ok : Exact d c q) (x : Tape) : c.T - c.e ≤ (run x q).1.length := by
  rw [← (slots_spec c).1]
  exact List.Nodup.length_le_of_subset (slots_spec c).2.1
    (every_exact_path_covers d c q ok x)

theorem tight_cover_perm (xs ys : List Nat) (nd : xs.Nodup)
    (cover : xs ⊆ ys) (tight : ys.length ≤ xs.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero tight)
    rw [e]
  | cons i xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have hi : i ∈ ys := cover (by simp)
    have sub : xs ⊆ ys.erase i := by
      intro k hk
      have ne : k ≠ i := fun eq => fresh (eq ▸ hk)
      exact (List.mem_erase_of_ne ne).mpr (cover (by simp [hk]))
    have len : (ys.erase i).length ≤ xs.length := by
      rw [List.length_erase_of_mem hi]
      simp only [List.length_cons] at tight
      omega
    exact (List.Perm.cons i (ih _ tail sub len)).trans (List.perm_cons_erase hi).symm

/-- At the optimum the multiset of paid addresses is unique. Their order need not be. -/
theorem optimal_path_iff_perm (d : Cube S A) (c : Cut) (q : Plan S)
    (ok : Exact d c q) (x : Tape) :
    (run x q).1.length ≤ c.T - c.e ↔ (slots c).Perm (run x q).1 := by
  rw [← (slots_spec c).1]
  exact ⟨tight_cover_perm _ _ (slots_spec c).2.1 (every_exact_path_covers d c q ok x),
    fun h => Nat.le_of_eq h.length_eq.symm⟩

def replay (d : Cube S A) : Bool → List Nat → S → Plan S
  | _, [], s => .stop s
  | p, i :: is, s => .read i fun v => replay d (!p) is (d.step s (d.label p v))

theorem replay_attains_exact (d : Cube S A) (x : Tape) (p : Bool) (is : List Nat) (s : S) :
    run x (replay d p is s) = (is, (word d x p is).foldl d.step s) := by
  induction is generalizing p s with
  | nil => rfl
  | cons i is ih => simp only [replay, run, ih, word, List.foldl_cons]

def suffixReplay (d : Cube S A) (c : Cut) := replay d false (slots c) d.start

theorem suffix_replay_attains_exact (d : Cube S A) (c : Cut) :
    Exact d c (suffixReplay d c) ∧
    ∀ x, (run x (suffixReplay d c)).1.length = c.T - c.e := by
  constructor
  · intro x
    rw [suffixReplay, replay_attains_exact, cold_from_checkpoint]
  · intro x
    rw [suffixReplay, replay_attains_exact]
    exact (slots_spec c).1

theorem raw_suffix_probe_budget_iff (d : Cube S A) (c : Cut) (budget : Nat) :
    Fits d c budget ↔ c.T - c.e ≤ budget := by
  constructor
  · rintro ⟨q, ok, bound⟩
    exact Nat.le_trans (raw_path_floor d c q ok (fun _ => false)) (bound _)
  · intro h
    obtain ⟨ok, cost⟩ := suffix_replay_attains_exact d c
    exact ⟨_, ok, fun x => Nat.le_trans (Nat.le_of_eq (cost x)) h⟩

/-! Ordered transformation monoid. Multiplication executes the left map first.
The semantic statements hold for every state type. A map on Fin m has m rows. -/

def join (f g : S → S) (s : S) := g (f s)

theorem endomorphism_laws (f g k : S → S) :
    join id f = f ∧ join f id = f ∧ join (join f g) k = join f (join g k) :=
  ⟨rfl, rfl, rfl⟩

def productMaps (fs : List (S → S)) := fs.foldr join id

def eventMap (step : S → A → S) (a : A) (s : S) := step s a

def summary (step : S → A → S) (xs : List A) :=
  productMaps (xs.map (eventMap step))

theorem product_append (fs gs : List (S → S)) :
    productMaps (fs ++ gs) = join (productMaps fs) (productMaps gs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change join f (productMaps (fs ++ gs)) = _
    rw [ih]
    rfl

theorem foldl_lifts_to_endomorphism_monoid (step : S → A → S) (xs : List A) :
    (∀ s, xs.foldl step s = summary step xs s) ∧
    summary step [] = id ∧
    ∀ ys, summary step (xs ++ ys) = join (summary step xs) (summary step ys) := by
  refine ⟨?_, rfl, ?_⟩
  · intro s
    induction xs generalizing s with
    | nil => rfl
    | cons a xs ih => exact ih (step s a)
  · intro ys
    rw [summary, List.map_append, product_append]
    rfl

/-- Exact agreement for all entering states determines the entire table. -/
theorem summary_unique (step : S → A → S) (xs : List A) (f : S → S) :
    (∀ s, f s = xs.foldl step s) ↔ f = summary step xs := by
  have correct := (foldl_lifts_to_endomorphism_monoid step xs).1
  constructor
  · intro h
    exact funext (fun s => (h s).trans (correct s))
  · rintro rfl s
    exact (correct s).symm

theorem finite_table_gather {m : Nat} (left right : Fin m → Fin m) (i : Fin m) :
    join left right i = right (left i) := rfl

theorem identity_leaf_excision (step : S → A → S) (u v : List A) (a : A) :
    productMaps (((u ++ a :: v).map (eventMap step)).set u.length id) =
      summary step (u ++ v) := by
  rw [List.map_append, List.map_cons, List.set_append_right _ _
    (Nat.le_of_eq (List.length_map (as := u) (eventMap step))), List.length_map, Nat.sub_self, List.set_cons_zero,
    product_append, (foldl_lifts_to_endomorphism_monoid step u).2.2]
  rfl

/-! Perfect cached tree, padded on the right by identities. The update receives
only the old tree, the index, the height and a replacement. Neither the original
word nor its bit oracle is an input. The returned counter charges one join per
visited branch. The build invariant below also certifies subsequent updates. -/

inductive Tree (S : Type) where
  | leaf (f : S → S)
  | branch (f : S → S) (left right : Tree S)

def root : Tree S → (S → S)
  | .leaf f => f
  | .branch f _ _ => f

def pair (l r : Tree S) := Tree.branch (join (root l) (root r)) l r

def build : Nat → List (S → S) → Tree S
  | 0, fs => .leaf (fs.headD id)
  | h + 1, fs =>
    pair (build h (fs.take (2 ^ h))) (build h (fs.drop (2 ^ h)))

def replaceMap (v : S → S) : Nat → Nat → Tree S → Tree S × Nat
  | 0, _, _ => (.leaf v, 0)
  | _ + 1, _, .leaf f => (.leaf f, 0)
  | h + 1, i, .branch _ l r =>
    if i < 2 ^ h then
      let z := replaceMap v h i l
      (pair z.1 r, z.2 + 1)
    else
      let z := replaceMap v h (i - 2 ^ h) r
      (pair l z.1, z.2 + 1)

theorem build_correct (h : Nat) (fs : List (S → S)) (cap : fs.length ≤ 2 ^ h) :
    root (build h fs) = productMaps fs := by
  induction h generalizing fs with
  | zero =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      cases fs with
      | nil => rfl
      | cons g gs => simp at cap
  | succ h ih =>
    rw [Nat.pow_succ] at cap
    have lc : (fs.take (2 ^ h)).length ≤ 2 ^ h := by rw [List.length_take]; omega
    have rc : (fs.drop (2 ^ h)).length ≤ 2 ^ h := by rw [List.length_drop]; omega
    change join (root (build h (fs.take (2 ^ h)))) (root (build h (fs.drop (2 ^ h)))) = _
    rw [ih _ lc, ih _ rc, ← product_append, List.take_append_drop]

theorem replace_equals_rebuild (h i : Nat) (fs : List (S → S)) (v : S → S)
    (valid : i < fs.length) (cap : fs.length ≤ 2 ^ h) :
    replaceMap v h i (build h fs) = (build h (fs.set i v), h) := by
  induction h generalizing fs i with
  | zero =>
    cases fs with
    | nil => simp at valid
    | cons f fs =>
      rw [Nat.pow_zero, List.length_cons] at cap
      rw [List.length_cons] at valid
      have : i = 0 := by omega
      subst i
      rfl
  | succ h ih =>
    rw [Nat.pow_succ] at cap
    by_cases left : i < 2 ^ h
    · have validL : i < (fs.take (2 ^ h)).length := by rw [List.length_take]; omega
      have capL : (fs.take (2 ^ h)).length ≤ 2 ^ h := by rw [List.length_take]; omega
      rw [build, pair, replaceMap, ite_eq_left left, ih _ _ validL capL, build,
          List.take_set, List.drop_set_of_lt left]
    · have validR : i - 2 ^ h < (fs.drop (2 ^ h)).length := by rw [List.length_drop]; omega
      have capR : (fs.drop (2 ^ h)).length ≤ 2 ^ h := by rw [List.length_drop]; omega
      rw [build, pair, replaceMap, ite_eq_right left, ih _ _ validR capR, build,
          List.take_set_of_le (Nat.le_of_not_gt left), List.drop_set, ite_eq_right left]

def height (n : Nat) := if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem height_iff_capacity (n h : Nat) : height n ≤ h ↔ n ≤ 2 ^ h := by
  unfold height
  split
  · have : 0 < 2 ^ h := Nat.pow_pos (by decide)
    omega
  · have nonzero : n - 1 ≠ 0 := by omega
    have := Nat.log2_lt (k := h) nonzero
    omega

def edit (step : S → A → S) (xs : List A) (i : Nat) :=
  replaceMap id (height xs.length) i (build (height xs.length) (xs.map (eventMap step)))

/-- Every real slot is reachable at depth ceil(log2 T), also for non-powers of two.
The equality of trees in replace_equals_rebuild is stronger than a root-only test. -/
theorem logarithmic_excision (step : S → A → S) (u v : List A) (a : A) :
    let result := edit step (u ++ a :: v) u.length
    result.2 = height (u ++ a :: v).length ∧
    ∀ s, root result.1 s = (u ++ v).foldl step s := by
  let xs := u ++ a :: v
  have cap : (xs.map (eventMap step)).length ≤ 2 ^ height xs.length := by
    rw [List.length_map]
    exact (height_iff_capacity _ _).mp (Nat.le_refl _)
  have valid : u.length < (xs.map (eventMap step)).length := by simp [xs]
  have after : ((xs.map (eventMap step)).set u.length id).length ≤ 2 ^ height xs.length := by
    rw [List.length_set]
    exact cap
  dsimp only [edit]
  rw [replace_equals_rebuild _ _ _ _ valid cap]
  refine ⟨rfl, fun s => ?_⟩
  rw [build_correct _ _ after, identity_leaf_excision]
  exact ((foldl_lifts_to_endomorphism_monoid step (u ++ v)).1 s).symm

theorem cached_repair (d : Cube S A) (c : Cut) (x : Tape) :
    let result := edit d.step (trace d c x) (c.e - 1)
    result.2 = height c.T ∧ root result.1 d.start = cold d c x := by
  have len : (before d c).length = c.e - 1 := List.length_replicate
  obtain ⟨cost, sound⟩ :=
    logarithmic_excision d.step (before d c) (word d x false (slots c)) d.receipt
  rw [len] at cost sound
  rw [show (before d c ++ d.receipt :: word d x false (slots c)).length = c.T
    from trace_length d c x] at cost
  refine ⟨cost, ?_⟩
  rw [cold_from_checkpoint]
  simpa only [trace, List.foldl_append, checkpoint] using sound d.start

/-! The fast representation supplies information that is absent from the raw game. -/

def suffixMap (d : Cube S A) (c : Cut) (x : Tape) :=
  summary d.step (word d x false (slots c))

theorem stored_map_zero_reads (d : Cube S A) (c : Cut) (x : Tape) :
    run x (.stop (suffixMap d c x d.start)) = ([], cold d c x) := by
  rw [cold_from_checkpoint, (foldl_lifts_to_endomorphism_monoid d.step _).1]
  rfl

theorem advice_must_distinguish {B : Type} (d : Cube S A) (c : Cut)
    (advice : Tape → B) (decode : B → S) (ok : ∀ x, decode (advice x) = cold d c x)
    (x : Tape) (j : Nat) (hj : j ∈ slots c) :
    advice (flipAt x j) ≠ advice x := by
  intro h
  exact every_slot_pivotal d c x j hj
    ((ok _).symm.trans ((congrArg decode h).trans (ok x)))

/-! Three states, the same alphabet, and a genuinely nonassociative left fold.
The zero letter swaps lo and mark. The other two letters are inverse cycles.
The public phase alternates which cycle represents a one. -/

inductive Tri where
  | lo | hi | mark
  deriving DecidableEq

open Tri

def triStep : Tri → Tri → Tri
  | lo,   lo   => mark
  | hi,   lo   => hi
  | mark, lo   => lo
  | lo,   hi   => hi
  | hi,   hi   => mark
  | mark, hi   => lo
  | lo,   mark => mark
  | hi,   mark => lo
  | mark, mark => hi

def triLabel (p v : Bool) : Tri := if v then (if p then mark else hi) else lo

def shadow (p : Bool) : Tri := if p then lo else mark

def three : Cube Tri Tri where
  step := triStep
  start := hi
  pad := lo
  receipt := hi
  label := triLabel
  hidden := shadow
  live p s := s ≠ shadow p
  idle := rfl
  hit := rfl
  ready := by decide
  blind := by intro p v; cases p <;> cases v <;> rfl
  closed := by intro p v s; cases p <;> cases v <;> cases s <;> decide
  separate := by intro p v s; cases p <;> cases v <;> cases s <;> decide
  inject := by intro p v s t; cases p <;> cases v <;> cases s <;> cases t <;> decide

theorem three_noncommuting_nonassociative :
    triStep lo mark ≠ triStep mark lo ∧
    triStep (triStep lo lo) lo ≠ triStep lo (triStep lo lo) ∧
    ∀ p, let f := eventMap triStep (triLabel p false)
         let g := eventMap triStep (triLabel p true)
         join f g ≠ join g f := by
  refine ⟨by decide, by decide, ?_⟩
  intro p
  dsimp only
  intro h
  have eq := congrFun h hi
  cases p <;> exact absurd eq (by decide)

def phaseAfter : Bool → List Nat → Bool
  | p, [] => p
  | p, _ :: is => phaseAfter (!p) is

def parityFrom (x : Tape) : Bool → List Nat → Bool
  | b, [] => b
  | b, i :: is => parityFrom x (b ^^ x i) is

def activeCode (p b : Bool) := if b then hi else if p then mark else lo

theorem three_live_code (p b : Bool) (is : List Nat) (x : Tape) :
    (word three x p is).foldl triStep (activeCode p b) =
      activeCode (phaseAfter p is) (parityFrom x b is) := by
  induction is generalizing p b with
  | nil => rfl
  | cons i is ih =>
    have step : triStep (activeCode p b) (three.label p (x i)) =
        activeCode (!p) (b ^^ x i) := by
      cases p <;> cases b <;> cases x i <;> rfl
    rw [word, List.foldl_cons, step, phaseAfter, parityFrom, ih]

/-- One precomputed bit works for this fixed cut. A one-symbol alphabet fails
when at least one raw coordinate is present. The prepass itself is not free. -/
theorem one_bit_escape (c : Cut) (nonempty : c.e < c.T) :
    (∀ x, run x (.stop (activeCode (phaseAfter false (slots c))
      (parityFrom x true (slots c)))) = ([], cold three c x)) ∧
    ¬ (∃ enc : Tape → Unit, ∃ dec : Unit → Tri, ∀ x, dec (enc x) = cold three c x) := by
  constructor
  · intro x
    rw [cold_from_checkpoint]
    exact congrArg (fun s => ([], s)) (three_live_code false true (slots c) x).symm
  · rintro ⟨enc, dec, ok⟩
    have hj : c.e + 1 ∈ slots c := ((slots_spec c).2.2 _).mpr (by omega)
    exact advice_must_distinguish three c enc dec ok (fun _ => false) _ hj rfl

/-- On a promised alias the two successive updates are inverses. Even though
the common bit is unknown, a constant answer is exact for this two-slot word. -/
theorem aliased_pair_countermodel (x : Tape) (i : Nat) :
    run x (.stop hi) = ([], (word three x false [i, i]).foldl triStep hi) ∧
    ¬ Fits three ⟨3, 1, by decide, by decide⟩ 0 := by
  constructor
  · simp only [word, List.foldl_cons, List.foldl_nil]
    cases x i <;> rfl
  · rw [raw_suffix_probe_budget_iff]
    decide

/-- Uniform separation over all cuts, with a strict instance of seven raw reads
versus three joins. These are prices in different access models. -/
theorem three_state_same_system_separation_witness :
    (∀ c b, Fits three c b ↔ c.T - c.e ≤ b) ∧
    (∀ c x, let z := edit triStep (trace three c x) (c.e - 1)
            z.2 = height c.T ∧ root z.1 hi = cold three c x) ∧
    (let c : Cut := ⟨8, 1, by decide, by decide⟩
     Fits three c 7 ∧ ¬ Fits three c 6 ∧ height c.T = 3 ∧
     cold three c (fun _ => false) ≠ cold three c (fun i => decide (i = 6))) := by
  refine ⟨raw_suffix_probe_budget_iff three, cached_repair three, ?_⟩
  dsimp only
  rw [raw_suffix_probe_budget_iff, raw_suffix_probe_budget_iff]
  decide

/-! A second, fixed binary alphabet on every suffix slot. Four active bit pairs
and a killed state. Swapping the coordinates and optionally flipping the second
one gives two permutations that differ everywhere on the active set. -/

abbrev Five := Option (Bool × Bool)

def fiveStep : Five → Option Bool → Five
  | some (a, b), some v => some (b, a ^^ v)
  | _, _ => none

def five : Cube Five (Option Bool) where
  step := fiveStep
  start := some (false, false)
  pad := some false
  receipt := none
  label _ v := some v
  hidden _ := none
  live _ s := s ≠ none
  idle := rfl
  hit := rfl
  ready := by decide
  blind := by intros; rfl
  closed := by
    intro p v s
    rcases s with _ | ⟨a, b⟩ <;> simp [fiveStep]
  separate := by
    intro p v s
    rcases s with _ | ⟨a, b⟩
    · simp
    · cases v <;> cases a <;> simp [fiveStep]
  inject := by
    intro p v s t
    rcases s with _ | ⟨a, b⟩ <;> rcases t with _ | ⟨c, d⟩ <;> simp [fiveStep]
    cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fixed_alphabet_order_witness :
    let c : Cut := ⟨7, 3, by decide, by decide⟩
    Fits five c 4 ∧ ¬ Fits five c 3 ∧
    (trace five c (fun i => decide (i = 4))).foldl fiveStep five.start = none ∧
    (trace five c (fun i => decide (i = 5))).foldl fiveStep five.start = none ∧
    cold five c (fun i => decide (i = 4)) = some (true, false) ∧
    cold five c (fun i => decide (i = 5)) = some (false, true) := by
  dsimp only
  rw [raw_suffix_probe_budget_iff, raw_suffix_probe_budget_iff]
  decide

end V8M06

#print axioms V8M06.slots_spec
#print axioms V8M06.word_length
#print axioms V8M06.trace_length
#print axioms V8M06.checkpoint
#print axioms V8M06.hot_prefix_blind
#print axioms V8M06.original_hot_equal
#print axioms V8M06.cold_from_checkpoint
#print axioms V8M06.word_congr
#print axioms V8M06.live_fold_injective
#print axioms V8M06.flip_changes_fold
#print axioms V8M06.every_slot_pivotal
#print axioms V8M06.transcript_congr
#print axioms V8M06.every_exact_path_covers
#print axioms V8M06.raw_path_floor
#print axioms V8M06.tight_cover_perm
#print axioms V8M06.optimal_path_iff_perm
#print axioms V8M06.replay_attains_exact
#print axioms V8M06.suffix_replay_attains_exact
#print axioms V8M06.raw_suffix_probe_budget_iff
#print axioms V8M06.endomorphism_laws
#print axioms V8M06.product_append
#print axioms V8M06.foldl_lifts_to_endomorphism_monoid
#print axioms V8M06.summary_unique
#print axioms V8M06.finite_table_gather
#print axioms V8M06.identity_leaf_excision
#print axioms V8M06.build_correct
#print axioms V8M06.replace_equals_rebuild
#print axioms V8M06.height_iff_capacity
#print axioms V8M06.logarithmic_excision
#print axioms V8M06.cached_repair
#print axioms V8M06.stored_map_zero_reads
#print axioms V8M06.advice_must_distinguish
#print axioms V8M06.three_noncommuting_nonassociative
#print axioms V8M06.three_live_code
#print axioms V8M06.one_bit_escape
#print axioms V8M06.aliased_pair_countermodel
#print axioms V8M06.three_state_same_system_separation_witness
#print axioms V8M06.fixed_alphabet_order_witness
