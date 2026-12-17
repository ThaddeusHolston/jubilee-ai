import Init

/- V5-M14. One generation domain. Snapshot selection is upstream of this
   machine. Only a writer commit and an atomic check-and-release are visible.
   A reader index includes its fixed request. Lookup restarts that lane.
   Invalid phase order cancels it. No private work is itself a publication. -/
set_option autoImplicit false
namespace V5M14

abbrev Bytes := List UInt8

structure Fact where
  aliasId : Nat
  stamp : Nat
  payload : Bytes
  deriving DecidableEq

structure Root where
  gen : Nat
  head : Option Fact
  deriving DecidableEq

-- The argument of excise is the newly selected survivor, possibly missing.
-- These are committed projections, never commands to prune a version log.
inductive Edit where
  | supersede (winner : Fact)
  | excise (survivor : Option Fact)
  | reissue (winner : Fact)
  deriving DecidableEq

def install (s : Root) (e : Edit) : Root :=
  ⟨s.gen + 1, match e with
    | .supersede f | .reissue f => some f
    | .excise x => x⟩

structure Codec where
  load : Nat → Fact → Bytes
  logits : Nat → Fact → Bytes → Bytes
  render : Nat → Fact → Bytes → Bytes → Bytes

structure Bundle where
  kv : Bytes
  scores : Bytes
  wire : Bytes
  deriving DecidableEq

abbrev Reply := Option Bundle

def fetch (c : Codec) (i : Nat) (s : Root) : Bytes :=
  match s.head with
  | none => []
  | some f => c.load i f

def finish (c : Codec) (i : Nat) (s : Root) (kv : Bytes) : Reply :=
  s.head.map fun f =>
    let z := c.logits i f kv
    ⟨kv, z, c.render i f kv z⟩

-- Sequential specification rebuilds everything from the current winner.
def cold (c : Codec) (i : Nat) (s : Root) : Reply :=
  s.head.map fun f =>
    let k := c.load i f
    let z := c.logits i f k
    ⟨k, z, c.render i f k z⟩

theorem pipeline_cold (c : Codec) (i : Nat) (s : Root) :
    finish c i s (fetch c i s) = cold c i s := by
  cases s with
  | mk g h => cases h <;> rfl

inductive Action where
  | lookup | loadKV | generate | release
  deriving DecidableEq

inductive Cmd where
  | reader (lane : Nat) (a : Action)
  | commit (writer : Nat) (edit : Edit)
  deriving DecidableEq

inductive Stage where
  | idle
  | pinned (s : Root)
  | loaded (s : Root) (kv : Bytes)
  | ready (s : Root) (out : Reply)
  deriving DecidableEq

structure Machine where
  root : Root
  slot : Nat → Stage

def start (s : Root) : Machine := ⟨s, fun _ => .idle⟩

def localStep (c : Codec) (s : Root) (i : Nat) : Stage → Action → Stage
  | _, .lookup => .pinned s
  | .pinned p, .loadKV => .loaded p (fetch c i p)
  | .loaded p k, .generate => .ready p (finish c i p k)
  | _, _ => .idle

def move (c : Codec) (m : Machine) : Cmd → Machine
  | .commit _ e => ⟨install m.root e, m.slot⟩
  | .reader i a =>
    ⟨m.root, fun j => if j = i then localStep c m.root i (m.slot i) a else m.slot j⟩

def run (c : Codec) (m : Machine) (xs : List Cmd) : Machine := xs.foldl (move c) m

inductive Event where
  | wrote (writer gen : Nat) (e : Edit)
  | returned (lane gen : Nat) (out : Reply)
  deriving DecidableEq

abbrev Gate := Root → Root → Bool
def generation : Gate := fun pin now => decide (pin.gen = now.gen)
def aliasOf (s : Root) := s.head.map Fact.aliasId
def idOnly : Gate := fun pin now => decide (aliasOf pin = aliasOf now)

-- Observation and state transition use the same pre-state. No unlocked send.
def emit (gate : Gate) (m : Machine) : Cmd → List Event
  | .commit w e => [.wrote w (m.root.gen + 1) e]
  | .reader i .release =>
    match m.slot i with
    | .ready p v => if gate p m.root then [.returned i p.gen v] else []
    | _ => []
  | _ => []

def trace (c : Codec) (gate : Gate) (m : Machine) : List Cmd → List Event
  | [] => []
  | x :: xs => emit gate m x ++ trace c gate (move c m x) xs

-- Independent schedule projection. Its four-state monitors never inspect
-- a generation, a winner or any computed value. Every commit clears them.
inductive Mark where
  | empty | begun | warm | complete
  deriving DecidableEq

abbrev Plan := Nat → Mark
def blank : Plan := fun _ => .empty

def tick : Mark → Action → Mark
  | _, .lookup => .begun
  | .begun, .loadKV => .warm
  | .warm, .generate => .complete
  | _, _ => .empty

def advance (p : Plan) : Cmd → Plan
  | .commit _ _ => blank
  | .reader i a => fun j => if j = i then tick (p i) a else p j

inductive Op where
  | write (w : Nat) (e : Edit)
  | read (i : Nat)
  deriving DecidableEq

def select (p : Plan) : Cmd → List Op
  | .commit w e => [.write w e]
  | .reader i .release => if p i = .complete then [.read i] else []
  | _ => []

def project (p : Plan) : List Cmd → List Op
  | [] => []
  | x :: xs => select p x ++ project (advance p x) xs

def serial (c : Codec) (s : Root) : List Op → List Event
  | [] => []
  | .write w e :: xs => .wrote w (s.gen + 1) e :: serial c (install s e) xs
  | .read i :: xs => .returned i s.gen (cold c i s) :: serial c s xs

-- A live stage carries exact data. Stale private buffers are unrestricted.
inductive Tracks (c : Codec) (s : Root) (i : Nat) : Stage → Mark → Prop where
  | idle : Tracks c s i .idle .empty
  | pin : Tracks c s i (.pinned s) .begun
  | load : Tracks c s i (.loaded s (fetch c i s)) .warm
  | ready : Tracks c s i (.ready s (cold c i s)) .complete
  | oldPin (p : Root) (lt : p.gen < s.gen) : Tracks c s i (.pinned p) .empty
  | oldLoad (p : Root) (k : Bytes) (lt : p.gen < s.gen) :
      Tracks c s i (.loaded p k) .empty
  | oldReady (p : Root) (v : Reply) (lt : p.gen < s.gen) :
      Tracks c s i (.ready p v) .empty

def Sync (c : Codec) (m : Machine) (p : Plan) : Prop :=
  ∀ i, Tracks c m.root i (m.slot i) (p i)

theorem local_tracks {c : Codec} {s : Root} {i : Nat} {b : Stage} {d : Mark}
    (h : Tracks c s i b d) (a : Action) :
    Tracks c s i (localStep c s i b a) (tick d a) := by
  cases h <;> cases a <;> simp only [localStep, tick, pipeline_cold] <;>
    constructor <;> assumption

theorem commit_tracks {c : Codec} {s : Root} {i : Nat} {b : Stage} {d : Mark}
    (h : Tracks c s i b d) (e : Edit) :
    Tracks c (install s e) i b .empty := by
  cases h <;> constructor <;> simp only [install] <;> omega

theorem move_sync {c : Codec} {m : Machine} {p : Plan} (h : Sync c m p) (x : Cmd) :
    Sync c (move c m x) (advance p x) := by
  intro j
  cases x with
  | commit w e => exact commit_tracks (h j) e
  | reader i a =>
    by_cases eq : j = i
    · subst j
      simpa only [move, advance, ite_true] using local_tracks (h i) a
    · simpa only [move, advance, ite_eq_right eq] using h j

theorem run_sync (c : Codec) (s : Root) (xs : List Cmd) :
    Sync c (run c (start s) xs) (xs.foldl advance blank) := by
  have lift (ys : List Cmd) (m : Machine) (p : Plan) (h : Sync c m p) :
      Sync c (run c m ys) (ys.foldl advance p) := by
    induction ys generalizing m p with
    | nil => exact h
    | cons x ys ih => exact ih _ _ (move_sync h x)
  exact lift xs _ _ (fun _ => .idle)

theorem release_exact {c : Codec} {m : Machine} {p : Plan} (h : Sync c m p) (i : Nat) :
    emit generation m (.reader i .release) =
      if p i = .complete then [.returned i m.root.gen (cold c i m.root)] else [] := by
  unfold emit
  generalize hb : m.slot i = b
  generalize hd : p i = d
  have ht := h i
  rw [hb, hd] at ht
  cases ht with
  | oldReady u v lt => simp [hb, generation, Nat.ne_of_lt lt]
  | _ => simp [hb, generation]

theorem serial_step {c : Codec} {m : Machine} {p : Plan} (h : Sync c m p)
    (x : Cmd) (rest : List Op) :
    emit generation m x ++ serial c (move c m x).root rest =
      serial c m.root (select p x ++ rest) := by
  cases x with
  | commit w e => rfl
  | reader i a =>
    cases a with
    | release =>
      rw [release_exact h]
      by_cases ok : p i = .complete <;> simp [select, ok, serial, move]
    | _ => rfl

-- Successful reads (including a current miss) linearize at release.
-- Failed attempts are private retries. Every schedule prefix is covered.
theorem linearizable (c : Codec) (s : Root) (xs : List Cmd) :
    trace c generation (start s) xs = serial c s (project blank xs) := by
  have lift (ys : List Cmd) (m : Machine) (p : Plan) (h : Sync c m p) :
      trace c generation m ys = serial c m.root (project p ys) := by
    induction ys generalizing m p with
    | nil => rfl
    | cons x ys ih =>
      rw [trace, project, ih _ _ (move_sync h x)]
      exact serial_step h x _
  exact lift xs (start s) blank (fun _ => .idle)

theorem visible_iff (c : Codec) (s : Root) (xs : List Cmd) (i g : Nat) (v : Reply) :
    let m := run c (start s) xs
    emit generation m (.reader i .release) = [.returned i g v] ↔
      xs.foldl advance blank i = .complete ∧ g = m.root.gen ∧ v = cold c i m.root := by
  dsimp only
  rw [release_exact (run_sync c s xs)]
  by_cases ok : xs.foldl advance blank i = .complete <;> simp [ok, eq_comm]

theorem no_stale_channels (c : Codec) (s : Root) (xs : List Cmd) (i g : Nat) (b : Bundle)
    (pub : emit generation (run c (start s) xs) (.reader i .release) =
      [.returned i g (some b)]) :
    let now := (run c (start s) xs).root
    g = now.gen ∧ ∃ f, now.head = some f ∧ b.kv = c.load i f ∧
      b.scores = c.logits i f b.kv ∧ b.wire = c.render i f b.kv b.scores := by
  obtain ⟨_, hg, hv⟩ := (visible_iff c s xs i g (some b)).mp pub
  refine ⟨hg, ?_⟩
  unfold cold at hv
  cases h : (run c (start s) xs).root.head with
  | none => simp [h] at hv
  | some f =>
    rw [h, Option.map_some, Option.some.injEq] at hv
    subst b
    exact ⟨f, rfl, rfl, rfl, rfl⟩

theorem miss_iff (c : Codec) (s : Root) (xs : List Cmd) (i g : Nat) :
    let m := run c (start s) xs
    emit generation m (.reader i .release) = [.returned i g none] ↔
      xs.foldl advance blank i = .complete ∧ g = m.root.gen ∧ m.root.head = none := by
  dsimp only
  refine (visible_iff c s xs i g none).trans ?_
  cases h : (run c (start s) xs).root.head <;> simp [cold, h]

theorem release_consumes (c : Codec) (m : Machine) (i : Nat) (gate : Gate) :
    (move c m (.reader i .release)).slot i = .idle ∧
    emit gate (move c m (.reader i .release)) (.reader i .release) = [] := by
  simp [move, emit]
  cases m.slot i <;> simp [localStep]

def commits (xs : List Cmd) : Nat :=
  (xs.filter fun x => match x with | .commit _ _ => true | _ => false).length

theorem generation_count (c : Codec) (m : Machine) (xs : List Cmd) :
    (run c m xs).root.gen = m.root.gen + commits xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    change (run c (move c m x) xs).root.gen = _
    rw [ih]
    cases x <;> simp [commits, move, install] <;> omega

def Away (i : Nat) : List Cmd → Prop
  | [] => True
  | .commit _ _ :: xs => Away i xs
  | .reader j _ :: xs => i ≠ j ∧ Away i xs

theorem slot_preserved (c : Codec) (m : Machine) (i : Nat) (xs : List Cmd) (h : Away i xs) :
    (run c m xs).slot i = m.slot i := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    change (run c (move c m x) xs).slot i = _
    cases x with
    | commit w e => exact ih _ h
    | reader j a =>
      rw [ih _ h.2]
      simp [move, h.1]

def work (i : Nat) (a b d : List Cmd) : List Cmd :=
  [.reader i .lookup] ++ a ++ [.reader i .loadKV] ++ b ++ [.reader i .generate] ++ d

theorem interval_buffer (c : Codec) (m : Machine) (i : Nat) (a b d : List Cmd)
    (ha : Away i a) (hb : Away i b) (hd : Away i d) :
    (run c m (work i a b d)).slot i = .ready m.root (cold c i m.root) := by
  have gap (xs : List Cmd) (u : Machine) (h : Away i xs) :
      (xs.foldl (move c) u).slot i = u.slot i := slot_preserved c u i xs h
  simp only [run, work, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [gap d _ hd]
  simp only [move, ite_true]
  rw [gap b _ hb]
  simp only [ite_true]
  rw [gap a _ ha]
  simp [localStep, pipeline_cold]

-- Exact conflict criterion, even for an unchanged serving projection.
theorem interval_release (c : Codec) (m : Machine) (i : Nat) (a b d : List Cmd)
    (ha : Away i a) (hb : Away i b) (hd : Away i d) :
    emit generation (run c m (work i a b d)) (.reader i .release) =
      if commits (work i a b d) = 0 then [.returned i m.root.gen (cold c i m.root)] else [] := by
  simp [emit, interval_buffer c m i a b d ha hb hd, generation, generation_count]

def attempt (i : Nat) : List Cmd :=
  [.reader i .lookup, .reader i .loadKV, .reader i .generate, .reader i .release]

theorem quiescent_retry (c : Codec) (m : Machine) (i : Nat) :
    trace c generation m (attempt i) = [.returned i m.root.gen (cold c i m.root)] ∧
    (run c m (attempt i)).slot i = .idle := by
  simp [trace, attempt, emit, move, localStep, generation, pipeline_cold, run]

theorem trace_append (c : Codec) (g : Gate) (m : Machine) (xs ys : List Cmd) :
    trace c g m (xs ++ ys) = trace c g m xs ++ trace c g (run c m xs) ys := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, trace, ih, List.append_assoc, run,
      List.foldl_cons]

-- Reach any strictly later root in the abstract committed-projection alphabet.
-- The intervening commits may even keep the same survivor.
def cuts (x : Option Fact) : Nat → List Cmd
  | 0 => []
  | n+1 => .commit 0 (.excise x) :: cuts x n

theorem cuts_run (c : Codec) (m : Machine) (x : Option Fact) (n : Nat) :
    run c m (cuts x (n+1)) = ⟨⟨m.root.gen + (n+1), x⟩, m.slot⟩ := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    change run c (move c m (.commit 0 (.excise x))) (cuts x (n+1)) = _
    rw [ih]
    simp [move, install, Nat.add_assoc, Nat.add_comm 1]

def Adequate (g : Gate) : Prop :=
  (∀ p, g p p = true) ∧ (∀ p q, p.gen < q.gen → g p q = false)

theorem exact_gate_step {c : Codec} {m : Machine} {p : Plan} (h : Sync c m p)
    {g : Gate} (ok : Adequate g) (x : Cmd) : emit g m x = emit generation m x := by
  cases x with
  | commit w e => rfl
  | reader i a =>
    cases a with
    | release =>
      have ht := h i
      generalize hb : m.slot i = b at ht
      generalize p i = d at ht
      cases ht with
      | oldReady u v lt => simp [emit, hb, ok.2 u _ lt, generation, Nat.ne_of_lt lt]
      | _ => simp [emit, hb, ok.1, generation]
    | _ => rfl

-- Necessity includes both progress on a clean snapshot and conflict rejection.
-- Only reachable pin/current pairs are constrained. Event stamps are observable.
theorem gate_characterization (c : Codec) (g : Gate) :
    (∀ s xs, trace c g (start s) xs = serial c s (project blank xs)) ↔ Adequate g := by
  constructor
  · intro spec
    have eq (s : Root) (xs : List Cmd) :=
      (spec s xs).trans (linearizable c s xs).symm
    have last (s : Root) (xs : List Cmd) :
        emit g (run c (start s) xs) (.reader 0 .release) =
        emit generation (run c (start s) xs) (.reader 0 .release) := by
      have both := eq s (xs ++ [.reader 0 .release])
      rw [trace_append, trace_append, eq s xs] at both
      simpa only [trace, List.append_nil] using List.append_cancel_left both
    constructor
    · intro p
      have u := eq p (attempt 0)
      simpa [trace, attempt, move, localStep, start, emit, generation] using u
    · intro p q lt
      obtain ⟨n, hn⟩ : ∃ n, q.gen = p.gen + (n+1) := ⟨q.gen - p.gen - 1, by omega⟩
      let prep : List Cmd := [.reader 0 .lookup, .reader 0 .loadKV, .reader 0 .generate]
      have u := last p (prep ++ cuts q.head (n+1))
      change emit g (run c (run c (start p) prep) (cuts q.head (n+1))) _ =
        emit generation (run c (run c (start p) prep) (cuts q.head (n+1))) _ at u
      rw [cuts_run] at u
      have rootEq : (⟨p.gen + (n+1), q.head⟩ : Root) = q := by rw [← hn]
      simpa [prep, run, move, localStep, start, emit, rootEq, generation, Nat.ne_of_lt lt] using u
  · intro ok s xs
    have same (ys : List Cmd) (m : Machine) (p : Plan) (h : Sync c m p) :
        trace c g m ys = trace c generation m ys := by
      induction ys generalizing m p with
      | nil => rfl
      | cons x ys ih =>
        rw [trace, trace, exact_gate_step h ok x, ih _ _ (move_sync h x)]
    exact (same xs (start s) blank (fun _ => .idle)).trans (linearizable c s xs)

-- Concrete codec. All three channels contain content, never the generation.
def demo : Codec :=
  ⟨fun i f => UInt8.ofNat i :: f.payload, fun _ _ k => 41 :: k, fun _ _ _ z => 93 :: z⟩

def oldA : Fact := ⟨7, 101, [11]⟩
def midB : Fact := ⟨8, 102, [17]⟩
def newA : Fact := ⟨7, 103, [29]⟩
def firstRoot : Root := ⟨5, some oldA⟩
def lastRoot : Root := ⟨7, some newA⟩
def oldOut : Bundle := ⟨[1,11], [41,1,11], [93,41,1,11]⟩
def newOut : Bundle := ⟨[1,29], [41,1,29], [93,41,1,29]⟩
def stepB : Cmd := .commit 10 (.supersede midB)
def stepA : Cmd := .commit 20 (.reissue newA)

def abaWork : List Cmd :=
  work 1 [stepB] [] [stepA]

def pending : Machine := run demo (start firstRoot) abaWork

theorem id_only_aba :
    aliasOf firstRoot = aliasOf lastRoot ∧ oldA.stamp < midB.stamp ∧
    midB.stamp < newA.stamp ∧ pending.root = lastRoot ∧
    pending.slot 1 = .ready firstRoot (some oldOut) ∧
    emit idOnly pending (.reader 1 .release) = [.returned 1 5 (some oldOut)] ∧
    emit generation pending (.reader 1 .release) = [] ∧
    cold demo 1 pending.root = some newOut ∧
    oldOut.kv ≠ newOut.kv ∧ oldOut.scores ≠ newOut.scores ∧ oldOut.wire ≠ newOut.wire := by
  decide

theorem no_alias_gate (c : Codec) (test : Option Nat → Option Nat → Bool) :
    ¬ (∀ s xs, trace c (fun p q => test (aliasOf p) (aliasOf q)) (start s) xs =
      serial c s (project blank xs)) := by
  intro h
  obtain ⟨same, old⟩ := (gate_characterization c _).mp h
  have yes : test (some 7) (some 7) = true := same firstRoot
  have no : test (some 7) (some 7) = false := old firstRoot lastRoot (by decide)
  exact Bool.noConfusion (yes.symm.trans no)

-- An unlocked send can use an obsolete approval even without ABA.
def checked : Machine := run demo (start firstRoot) (work 1 [] [] [])
def afterCheck : Machine := move demo checked stepB

theorem detached_check_leaks :
    emit generation checked (.reader 1 .release) = [.returned 1 5 (some oldOut)] ∧
    emit (fun _ _ => true) afterCheck (.reader 1 .release) = [.returned 1 5 (some oldOut)] ∧
    emit generation afterCheck (.reader 1 .release) = [] ∧
    cold demo 1 afterCheck.root = some ⟨[1,17], [41,1,17], [93,41,1,17]⟩ := by
  decide

-- A rollback can restore identical bytes. The old attempt is still invalid.
theorem rollback_same_bytes :
    let t := run demo (start firstRoot)
      (work 1 [] [stepB, .commit 20 (.excise (some oldA))] [])
    t.root = ⟨7, some oldA⟩ ∧ cold demo 1 t.root = some oldOut ∧
    emit generation t (.reader 1 .release) = [] ∧
    emit idOnly t (.reader 1 .release) = [.returned 1 5 (some oldOut)] := by
  decide

def overlap : List Cmd :=
  [.reader 1 .lookup, stepB, .reader 2 .lookup, .reader 1 .loadKV,
   .reader 2 .loadKV, .reader 2 .generate, .reader 2 .release, .reader 1 .generate,
   stepA, .reader 1 .release] ++ attempt 1 ++
  [.reader 2 .lookup, .reader 2 .loadKV, .commit 10 (.excise none),
   .reader 2 .generate, .reader 2 .release] ++ attempt 2

def observed : List Event :=
  [.wrote 10 6 (.supersede midB),
   .returned 2 6 (some ⟨[2,17], [41,2,17], [93,41,2,17]⟩),
   .wrote 20 7 (.reissue newA), .returned 1 7 (some newOut),
   .wrote 10 8 (.excise none), .returned 2 8 none]

-- Two readers, two writers, three commits, two rejected attempts, two
-- live answers and an explicit current miss. The final cut removes all winners.
theorem realizability :
    Adequate generation ∧
    Sync demo pending (abaWork.foldl advance blank) ∧
    Away 1 [stepB] ∧ Away 1 [] ∧ Away 1 [stepA] ∧
    commits abaWork = 2 ∧
    trace demo generation (start firstRoot) overlap = observed ∧
    serial demo firstRoot (project blank overlap) = observed ∧
    emit generation (run demo (start firstRoot) (work 1 [] [] [])) (.reader 1 .release) =
      [.returned 1 5 (some oldOut)] ∧
    (run demo (start firstRoot) overlap).root = ⟨8, none⟩ := by
  refine ⟨(gate_characterization demo generation).mp (linearizable demo),
    run_sync demo firstRoot abaWork, trivial, trivial, trivial, ?_⟩
  decide

#print axioms pipeline_cold
#print axioms local_tracks
#print axioms commit_tracks
#print axioms move_sync
#print axioms run_sync
#print axioms release_exact
#print axioms serial_step
#print axioms linearizable
#print axioms visible_iff
#print axioms no_stale_channels
#print axioms miss_iff
#print axioms release_consumes
#print axioms generation_count
#print axioms slot_preserved
#print axioms interval_buffer
#print axioms interval_release
#print axioms quiescent_retry
#print axioms trace_append
#print axioms cuts_run
#print axioms exact_gate_step
#print axioms gate_characterization
#print axioms id_only_aba
#print axioms no_alias_gate
#print axioms detached_check_leaks
#print axioms rollback_same_bytes
#print axioms realizability

end V5M14
