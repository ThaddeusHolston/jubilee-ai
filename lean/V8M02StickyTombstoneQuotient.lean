import Init

/-!
# V8-M02. Exact predictive state for sticky finite-key membership

Keys are fixed identities. All edit words are legal, including deletion of a
fresh key and repeated enrollment. Queries are read-only Boolean membership
tests for any key. We count distinguishable states of autonomous deterministic
machines, including any information consulted at the next edit or query.
No constraint on the physical representation or time per operation is used.
-/

set_option autoImplicit false

namespace V8M02

/-! ## Finite counting without a cardinality library -/

/-- A list with no repetitions, covering the whole type. -/
def ExactSize (X : Type) (m : Nat) : Prop :=
  ∃ xs : List X, xs.Nodup ∧ (∀ x, x ∈ xs) ∧ xs.length = m

variable {X Y : Type} {n m k : Nat}

theorem size_le_of_cover (h : ExactSize X m) (ys : List X) (cover : ∀ x, x ∈ ys) :
    m ≤ ys.length := by
  obtain ⟨xs, distinct, _, rfl⟩ := h
  exact distinct.length_le_of_subset (fun {x} _ => cover x)

theorem size_unique (a : ExactSize X m) (b : ExactSize X k) : m = k := by
  have bound {i j : Nat} (u : ExactSize X i) (v : ExactSize X j) : i ≤ j := by
    obtain ⟨ys, _, cover, rfl⟩ := v
    exact size_le_of_cover u ys cover
  exact Nat.le_antisymm (bound a b) (bound b a)

theorem size_transport (h : ExactSize X m) (f : X → Y) (g : Y → X)
    (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y) : ExactSize Y m := by
  obtain ⟨xs, distinct, all, rfl⟩ := h
  refine ⟨xs.map f, ?_, fun y => List.mem_map.mpr ⟨g y, all _, right y⟩, List.length_map f⟩
  exact List.Pairwise.map f (fun a b ne eq =>
    ne ((left a).symm.trans ((congrArg g eq).trans (left b)))) distinct

def prepend (a : X) (tail : Fin n → X) : Fin (n + 1) → X :=
  Fin.cases (motive := fun _ => X) a tail

/-- Lexicographic enumeration, with the first key varying slowest. -/
def tables (alphabet : List X) : (d : Nat) → List (Fin d → X)
  | 0 => [fun i => Fin.elim0 i]
  | d + 1 => alphabet.flatMap fun a => (tables alphabet d).map (prepend a)

theorem tables_length (alphabet : List X) (d : Nat) :
    (tables alphabet d).length = alphabet.length ^ d := by
  induction d with
  | zero => simp [tables]
  | succ d ih =>
    simp only [tables, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]

theorem tables_cover {alphabet : List X} (all : ∀ x, x ∈ alphabet) (t : Fin n → X) :
    t ∈ tables alphabet n := by
  induction n with
  | zero =>
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    refine List.mem_flatMap.mpr ⟨t 0, all _, List.mem_map.mpr
      ⟨fun i => t i.succ, ih _, ?_⟩⟩
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [prepend]

theorem tables_nodup {alphabet : List X} (distinct : alphabet.Nodup) (d : Nat) :
    (tables alphabet d).Nodup := by
  induction d with
  | zero => simp [tables]
  | succ d ih =>
    rw [tables, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro a _
      refine List.Pairwise.map (prepend a) ?_ ih
      intro x y ne eq
      apply ne
      funext j
      simpa [prepend] using congrFun eq j.succ
    · refine List.Pairwise.imp ?_ distinct
      intro a b ne x hx y hy eq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
      apply ne
      simpa [prepend] using congrFun eq 0

theorem table_size (h : ExactSize X k) (d : Nat) : ExactSize (Fin d → X) (k ^ d) := by
  obtain ⟨xs, distinct, all, rfl⟩ := h
  exact ⟨tables xs d, tables_nodup distinct _, tables_cover all, tables_length xs d⟩

abbrev View (d : Nat) := Fin d → Bool

theorem live_table_size (d : Nat) : ExactSize (View d) (2 ^ d) :=
  table_size (X := Bool) ⟨[false, true], by decide, by intro x; cases x <;> decide, rfl⟩ d

/-! ## Machines and continuation equivalence -/

inductive Edit (d : Nat) where
  | enroll (i : Fin d)
  | excise (i : Fin d)
  deriving DecidableEq

open Edit
abbrev Word (d : Nat) := List (Edit d)
abbrev Policy (d : Nat) := Word d → View d

structure Machine (d : Nat) (S : Type) where
  start : S
  step : S → Edit d → S
  query : S → View d

def run (M : Machine n X) (w : Word n) := w.foldl M.step M.start

def Realizes (M : Machine n X) (p : Policy n) : Prop :=
  ∀ w, M.query (run M w) = p w

def Nerode (p : Policy n) (u v : Word n) : Prop :=
  ∀ w, p (u ++ w) = p (v ++ w)

abbrev Classes (p : Policy n) := Quot (Nerode p)

theorem run_snoc (M : Machine n X) (w : Word n) (e : Edit n) :
    run M (w ++ [e]) = M.step (run M w) e := by simp [run, List.foldl_append]

theorem run_spec (M : Machine n X) (norm : Word n → X) (z : norm [] = M.start)
    (s : ∀ w e, norm (w ++ [e]) = M.step (norm w) e) (w : Word n) :
    run M w = norm w := by
  have aux (v u : Word n) : v.foldl M.step (norm u) = norm (u ++ v) := by
    induction v generalizing u with
    | nil => simp
    | cons e v ih => rw [List.foldl_cons, ← s, ih, List.append_assoc]; rfl
  simpa only [z, List.nil_append, run] using aux w []

variable {M : Machine n X} {p : Policy n} {u v : Word n}

theorem nerode_of_run_eq (ok : Realizes M p) (eq : run M u = run M v) :
    Nerode p u v := by
  intro w
  rw [← ok, ← ok]
  unfold run at *
  rw [List.foldl_append, List.foldl_append, eq]

/-- A complete invariant with a realizing word for each value counts the actual quotient. -/
theorem quotient_size (p : Policy n) (norm : Word n → X) (rep : X → Word n)
    (sectionLaw : ∀ x, norm (rep x) = x)
    (kernel : ∀ a b, Nerode p a b ↔ norm a = norm b) (count : ExactSize X m) :
    ExactSize (Classes p) m := by
  let encode (x : X) := Quot.mk (Nerode p) (rep x)
  let decode : Classes p → X := Quot.lift norm (fun a b h => (kernel a b).mp h)
  refine size_transport count encode decode sectionLaw ?_
  intro q
  refine Quot.ind (β := fun z => encode (decode z) = z) ?_ q
  intro w
  exact Quot.sound ((kernel _ _).mpr (sectionLaw (norm w)))

/-! ## Independent cold predicate and incremental sticky realization -/

inductive Status where
  | fresh
  | live
  | excised
  deriving DecidableEq, BEq

open Status
abbrev State (d : Nat) := Fin d → Status

def alphabet := [fresh, live, excised]

theorem state_size (d : Nat) : ExactSize (State d) (3 ^ d) :=
  table_size (X := Status) ⟨alphabet, by decide, by intro x; cases x <;> simp [alphabet], rfl⟩ d

/-- Excision wins even if it preceded the first enrollment. -/
def cold (w : Word n) : State n := fun i =>
  if excise i ∈ w then excised else if enroll i ∈ w then live else fresh

def visible (s : State n) : View n := fun i => decide (s i = live)
def sticky (w : Word n) : View n := visible (cold w)

def activate : Status → Status
  | excised => excised
  | _ => live

def step (s : State n) : Edit n → State n
  | enroll i => fun j => if j = i then activate (s j) else s j
  | excise i => fun j => if j = i then excised else s j

def hot (d : Nat) : Machine d (State d) := ⟨fun _ => fresh, step, visible⟩

theorem sticky_query_iff (w : Word n) (i : Fin n) :
    sticky w i = true ↔ enroll i ∈ w ∧ excise i ∉ w := by
  simp [sticky, visible, cold]
  split <;> simp_all

theorem no_resurrection (w tail : Word n) (i : Fin n) :
    sticky (w ++ [excise i] ++ tail) i = false := by
  simp [sticky, visible, cold]

theorem cold_snoc (w : Word n) (e : Edit n) : cold (w ++ [e]) = step (cold w) e := by
  funext j
  cases e with
  | enroll i =>
    by_cases h : j = i
    · subst j
      simp [cold, step]
      split <;> first | rfl | split <;> rfl
    · simp [cold, step, h]
  | excise i =>
    by_cases h : j = i <;> simp [cold, step, h]

theorem hot_eq_cold (w : Word n) : run (hot n) w = cold w :=
  run_spec (hot n) cold (by funext i; simp [cold, hot]) cold_snoc w

theorem hot_realizes (d : Nat) : Realizes (hot d) sticky := by
  intro w
  rw [hot_eq_cold]
  rfl

/-- The final sticky table is invariant under any permutation of an edit block.
    Intermediate answers during the block are not being identified. -/
theorem sticky_order_invariant (pre post : Word n) (perm : u.Perm v) :
    run (hot n) (pre ++ u ++ post) = run (hot n) (pre ++ v ++ post) := by
  rw [hot_eq_cold, hot_eq_cold]
  funext i
  have h := (perm.append_left pre).append_right post
  simp only [cold, h.mem_iff]

/-- No event for a fresh cell, one event for every other cell. -/
def emit (s : State n) (i : Fin n) : Option (Edit n) :=
  match s i with
  | fresh => none
  | live => some (enroll i)
  | excised => some (excise i)

def canonical (s : State n) : Word n := (List.finRange n).filterMap (emit s)

theorem canonical_enroll (s : State n) (i : Fin n) :
    enroll i ∈ canonical s ↔ s i = live := by
  rw [canonical, List.mem_filterMap]
  constructor
  · rintro ⟨j, _, h⟩
    unfold emit at h
    cases hj : s j <;> simp [hj] at h
    exact h ▸ hj
  · intro h
    exact ⟨i, List.mem_finRange i, by simp [emit, h]⟩

theorem canonical_excise (s : State n) (i : Fin n) :
    excise i ∈ canonical s ↔ s i = excised := by
  rw [canonical, List.mem_filterMap]
  constructor
  · rintro ⟨j, _, h⟩
    unfold emit at h
    cases hj : s j <;> simp [hj] at h
    exact h ▸ hj
  · intro h
    exact ⟨i, List.mem_finRange i, by simp [emit, h]⟩

theorem cold_canonical (s : State n) : cold (canonical s) = s := by
  funext i
  simp only [cold, canonical_excise, canonical_enroll]
  cases s i <;> rfl

theorem hot_reachable (s : State n) : run (hot n) (canonical s) = s :=
  (hot_eq_cold _).trans (cold_canonical s)

/-! ## Complete separating probes and the lower bound -/

/-- A present answer and one hypothetical local edit suffice. -/
def identify (now after : Bool) : Status :=
  if now then live else if after then fresh else excised

theorem probe_recovers (w : Word n) (i : Fin n) :
    identify (sticky w i) (sticky (w ++ [enroll i]) i) = cold w i := by
  rw [sticky, sticky, cold_snoc]
  cases h : cold w i <;> simp [visible, step, h, activate, identify]

theorem sticky_nerode_iff (a b : Word n) :
    Nerode sticky a b ↔ cold a = cold b := by
  constructor
  · intro h
    have now : sticky a = sticky b := by simpa using h []
    funext i
    rw [← probe_recovers a, ← probe_recovers b, now, h [enroll i]]
  · intro h
    apply nerode_of_run_eq (hot_realizes n)
    rw [hot_eq_cold, hot_eq_cold, h]

theorem sticky_class_eq_iff (a b : Word n) :
    Quot.mk (Nerode sticky) a = Quot.mk (Nerode sticky) b ↔ cold a = cold b := by
  constructor
  · exact congrArg (Quot.lift cold (fun x y h => (sticky_nerode_iff x y).mp h))
  · exact fun h => Quot.sound ((sticky_nerode_iff a b).mpr h)

/-- Equal live replies now, separated by the legal suffix consisting of one enrollment. -/
theorem tombstone_classes_distinct (i : Fin n) :
    sticky ([] : Word n) = sticky [enroll i, excise i] ∧
    ¬ Nerode sticky [] [enroll i, excise i] ∧
    Quot.mk (Nerode sticky) [] ≠ Quot.mk (Nerode sticky) [enroll i, excise i] := by
  have diff : cold ([] : Word n) ≠ cold [enroll i, excise i] := by
    intro h
    have e := congrFun h i
    simp [cold] at e
  refine ⟨?_, fun h => diff ((sticky_nerode_iff _ _).mp h),
    fun h => diff ((sticky_class_eq_iff _ _).mp h)⟩
  funext j
  by_cases h : j = i <;> simp [sticky, visible, cold, h]

theorem sticky_serve_classes_eq_three_pow (d : Nat) :
    ExactSize (Classes (sticky (n := d))) (3 ^ d) :=
  quotient_size sticky cold canonical cold_canonical sticky_nerode_iff (state_size d)

theorem sticky_class_count_unique {d c : Nat} (h : ExactSize (Classes (sticky (n := d))) c) :
    c = 3 ^ d := size_unique h (sticky_serve_classes_eq_three_pow d)

/-- The decoder does not need a log or a chosen representative. -/
def recover (A : Machine n X) (x : X) : State n :=
  fun i => identify (A.query x i) (A.query (A.step x (enroll i)) i)

theorem recover_run (ok : Realizes M sticky) (w : Word n) :
    recover M (run M w) = cold w := by
  funext i
  unfold recover
  rw [← run_snoc, ok, ok, probe_recovers]

theorem recover_unique (ok : Realizes M sticky) (g : X → State n)
    (consistent : ∀ w, g (run M w) = cold w) (reachable : ∀ x, ∃ w, run M w = x) :
    g = recover M := by
  funext x
  obtain ⟨w, rfl⟩ := reachable x
  rw [consistent, recover_run ok]

theorem recover_step (ok : Realizes M sticky) (w : Word n) (e : Edit n) :
    recover M (M.step (run M w) e) = step (recover M (run M w)) e := by
  rw [← run_snoc, recover_run ok, recover_run ok, cold_snoc]

/-- Even a list covering only reachable states, with repetitions, must be this long. -/
theorem reachable_lower_bound (ok : Realizes M sticky) (xs : List X)
    (cover : ∀ w, run M w ∈ xs) : 3 ^ n ≤ xs.length := by
  rw [← List.length_map (recover M) (as := xs)]
  apply size_le_of_cover (state_size n)
  intro s
  exact List.mem_map.mpr ⟨_, cover (canonical s), (recover_run ok _).trans (cold_canonical s)⟩

theorem sticky_machine_bound (ok : Realizes M sticky) (size : ExactSize X m) :
    3 ^ n ≤ m := by
  obtain ⟨xs, _, all, rfl⟩ := size
  exact reachable_lower_bound ok xs (fun _ => all _)

theorem sticky_minimum (d : Nat) :
    (∃ A : Machine d (State d), Realizes A sticky ∧ ExactSize (State d) (3 ^ d)) ∧
    (∀ (S : Type) (A : Machine d S) (b : Nat), Realizes A sticky → ExactSize S b → 3 ^ d ≤ b) :=
  ⟨⟨hot d, hot_realizes d, state_size d⟩, fun _ _ _ ok size => sticky_machine_bound ok size⟩

/-- Strict obstruction for any encoding and any query decoder, even with unused states. -/
theorem binary_budget_impossible (pos : 0 < n) (A : Machine n X)
    (size : ExactSize X m) (small : m ≤ 2 ^ n) : ¬ Realizes A sticky := by
  intro ok
  have gap : 2 ^ n < 3 ^ n := Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt pos)
  exact Nat.not_le_of_lt gap (Nat.le_trans (sticky_machine_bound ok size) small)

theorem live_view_alone_not_realizable (pos : 0 < n) (A : Machine n (View n)) :
    ¬ Realizes A sticky := binary_budget_impossible pos A (live_table_size n) (Nat.le_refl _)

/-- A machine attaining the bound has no extra states, even unreachable ones.
    Replaying the canonical word is the inverse of the probe decoder. -/
theorem optimal_roundtrip (ok : Realizes M sticky) (size : ExactSize X (3 ^ n)) (x : X) :
    run M (canonical (recover M x)) = x := by
  let f (s : State n) := run M (canonical s)
  have left (s : State n) : recover M (f s) = s :=
    (recover_run ok _).trans (cold_canonical s)
  obtain ⟨ts, nd, _, len⟩ := state_size n
  obtain ⟨xs, _, all, bound⟩ := size
  have injective : (ts.map f).Nodup :=
    List.Pairwise.map f (fun a b ne eq =>
      ne ((left a).symm.trans ((congrArg (recover M) eq).trans (left b)))) nd
  have present : x ∈ ts.map f := by
    apply Classical.byContradiction
    intro missing
    have tooMany : (x :: ts.map f).Nodup := List.nodup_cons.mpr ⟨missing, injective⟩
    have le := tooMany.length_le_of_subset (l₂ := xs) (fun {y} _ => all y)
    rw [List.length_cons, List.length_map, len, bound] at le
    exact Nat.not_succ_le_self _ le
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp present
  rw [left]

/-- Forgetting future edits leaves precisely the Boolean cube of current answers. -/
def liveWord (b : View n) : Word n :=
  canonical (fun i => if b i then live else fresh)

theorem sticky_view_reachable (b : View n) : sticky (liveWord b) = b := by
  unfold liveWord sticky
  rw [cold_canonical]
  funext i
  cases h : b i <;> simp [visible, h]

def sameNow (a b : Word n) : Prop := sticky a = sticky b

theorem current_classes_eq_two_pow (d : Nat) :
    ExactSize (Quot (sameNow (n := d))) (2 ^ d) := by
  let encode (b : View d) := Quot.mk sameNow (liveWord b)
  let decode : Quot (sameNow (n := d)) → View d := Quot.lift sticky (fun _ _ h => h)
  refine size_transport (live_table_size d) encode decode sticky_view_reachable ?_
  intro q
  refine Quot.ind (β := fun z => encode (decode z) = z) ?_ q
  intro w
  exact Quot.sound (show sameNow (liveWord (sticky w)) w from sticky_view_reachable _)

/-! ## Removing persistence: last write wins -/

/-- The first matching command in a newest-first list answers the query. -/
def latest (i : Fin n) : Word n → Bool
  | [] => false
  | enroll j :: xs => if i = j then true else latest i xs
  | excise j :: xs => if i = j then false else latest i xs

def nonSticky (w : Word n) : View n := fun i => latest i w.reverse

def overwrite (b : View n) : Edit n → View n
  | enroll j => fun i => if i = j then true else b i
  | excise j => fun i => if i = j then false else b i

def binary (d : Nat) : Machine d (View d) := ⟨fun _ => false, overwrite, id⟩

theorem binary_run (w : Word n) : run (binary n) w = nonSticky w := by
  apply run_spec (binary n) nonSticky rfl
  intro u e
  funext i
  cases e <;> simp [nonSticky, latest, binary, overwrite]

theorem binary_realizes (d : Nat) : Realizes (binary d) nonSticky := binary_run

def writeView (b : View n) : Word n :=
  (List.finRange n).map fun i => if b i then enroll i else excise i

theorem non_sticky_reachable (b : View n) : nonSticky (writeView b) = b := by
  funext i
  have aux (xs : List (Fin n)) (h : i ∈ xs) :
      latest i (xs.map (fun j => if b j then enroll j else excise j)) = b i := by
    induction xs with
    | nil => simp at h
    | cons j xs ih =>
      by_cases eq : i = j
      · subst j
        cases hb : b i <;> simp [hb, latest]
      · have mem : i ∈ xs := (List.mem_cons.mp h).resolve_left eq
        cases hb : b j <;> simp [hb, latest, eq, ih mem]
  unfold nonSticky writeView
  rw [← List.map_reverse]
  exact aux _ (by simp [List.mem_finRange])

theorem non_sticky_nerode_iff (a b : Word n) :
    Nerode nonSticky a b ↔ nonSticky a = nonSticky b := by
  constructor
  · intro h
    simpa using h []
  · intro h
    apply nerode_of_run_eq (binary_realizes n)
    rw [binary_run, binary_run, h]

theorem non_sticky_2pow_countermodel (d : Nat) :
    Realizes (binary d) nonSticky ∧ ExactSize (View d) (2 ^ d) ∧
    ExactSize (Classes (nonSticky (n := d))) (2 ^ d) ∧
    ∀ i : Fin d, nonSticky [enroll i, excise i, enroll i] i = true ∧
      sticky [enroll i, excise i, enroll i] i = false := by
  refine ⟨binary_realizes d, live_table_size d,
    quotient_size nonSticky nonSticky writeView non_sticky_reachable
      non_sticky_nerode_iff (live_table_size d), ?_⟩
  intro i
  simp [nonSticky, latest, sticky, visible, cold]

theorem empty_key_boundary : Realizes (binary 0) sticky ∧
    ExactSize (Classes (sticky (n := 0))) 1 ∧ ExactSize (View 0) 1 := by
  refine ⟨?_, sticky_serve_classes_eq_three_pow 0, live_table_size 0⟩
  intro w
  funext i
  exact Fin.elim0 i

/-! ## Executable small instances

Enumerate canonical histories, actually replay them, and deduplicate answer
vectors. The second probe per key is complete by `probe_recovers`. -/

def replies (A : Machine n X) (x : X) : List Bool :=
  (List.finRange n).map (A.query x)

def probeCounts (d : Nat) : Nat × Nat :=
  let A := hot d
  let states := (tables alphabet d).map (fun s => run A (canonical s))
  let now := states.map (replies A)
  let both := states.map fun x =>
    (replies A x, (List.finRange d).map fun i => A.query (A.step x (enroll i)) i)
  (both.eraseDups.length, now.eraseDups.length)

theorem witness_n2_nine_classes :
    probeCounts 2 = (9, 4) ∧
    replies (hot 2) (run (hot 2) [enroll 0, enroll 1, excise 0, enroll 0]) = [false, true] := by
  decide +kernel

theorem witness_n3_twenty_seven_classes :
    probeCounts 3 = (27, 8) ∧
    replies (hot 3) (run (hot 3) [excise 1, enroll 2, enroll 1, enroll 0]) =
      [true, false, true] := by
  decide +kernel

theorem concrete_quotients :
    ExactSize (Classes (sticky (n := 2))) 9 ∧ ExactSize (Quot (sameNow (n := 2))) 4 ∧
    ExactSize (Classes (sticky (n := 3))) 27 ∧ ExactSize (Quot (sameNow (n := 3))) 8 :=
  ⟨sticky_serve_classes_eq_three_pow 2, current_classes_eq_two_pow 2,
    sticky_serve_classes_eq_three_pow 3, current_classes_eq_two_pow 3⟩

end V8M02

#print axioms V8M02.size_le_of_cover
#print axioms V8M02.size_unique
#print axioms V8M02.size_transport
#print axioms V8M02.tables_length
#print axioms V8M02.tables_cover
#print axioms V8M02.tables_nodup
#print axioms V8M02.table_size
#print axioms V8M02.live_table_size
#print axioms V8M02.run_snoc
#print axioms V8M02.run_spec
#print axioms V8M02.nerode_of_run_eq
#print axioms V8M02.quotient_size
#print axioms V8M02.state_size
#print axioms V8M02.sticky_query_iff
#print axioms V8M02.no_resurrection
#print axioms V8M02.cold_snoc
#print axioms V8M02.hot_eq_cold
#print axioms V8M02.hot_realizes
#print axioms V8M02.sticky_order_invariant
#print axioms V8M02.canonical_enroll
#print axioms V8M02.canonical_excise
#print axioms V8M02.cold_canonical
#print axioms V8M02.hot_reachable
#print axioms V8M02.probe_recovers
#print axioms V8M02.sticky_nerode_iff
#print axioms V8M02.sticky_class_eq_iff
#print axioms V8M02.tombstone_classes_distinct
#print axioms V8M02.sticky_serve_classes_eq_three_pow
#print axioms V8M02.sticky_class_count_unique
#print axioms V8M02.recover_run
#print axioms V8M02.recover_unique
#print axioms V8M02.recover_step
#print axioms V8M02.reachable_lower_bound
#print axioms V8M02.sticky_machine_bound
#print axioms V8M02.sticky_minimum
#print axioms V8M02.binary_budget_impossible
#print axioms V8M02.live_view_alone_not_realizable
#print axioms V8M02.optimal_roundtrip
#print axioms V8M02.sticky_view_reachable
#print axioms V8M02.current_classes_eq_two_pow
#print axioms V8M02.binary_run
#print axioms V8M02.binary_realizes
#print axioms V8M02.non_sticky_reachable
#print axioms V8M02.non_sticky_nerode_iff
#print axioms V8M02.non_sticky_2pow_countermodel
#print axioms V8M02.empty_key_boundary
#print axioms V8M02.witness_n2_nine_classes
#print axioms V8M02.witness_n3_twenty_seven_classes
#print axioms V8M02.concrete_quotients
