import Init

/- V5-M36. Public observations only. A Nat payload is a lossless finite word
   (e.g. a serialized crop), never a floating-point approximation or hash. -/
set_option autoImplicit false
namespace Frontier36

-- Positions in the frozen seed permutation. Slot 10i+r belongs to block i.
abbrev Stage := Fin 100
abbrev Slot := Fin 1000
abbrev Crop := Fin 13 × Fin 13
abbrev History := List (Crop × Nat)
abbrev Logits := Slot → Option Int

def mask (j : Stage) : Nat := 2 ^ (j.val + 1) - 1

theorem prefix_mask (j : Stage) (k : Nat) :
    mask j < 2 ^ (j.val + 1) ∧ mask j < 2 ^ 100 ∧
    ((mask j).testBit (k / 10) = true ↔ k < 10 * (j.val + 1)) := by
  have p : 0 < 2 ^ (j.val + 1) := Nat.pow_pos (by decide)
  have lt : mask j < 2 ^ (j.val + 1) := Nat.sub_lt p (by decide)
  refine ⟨lt, Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) j.isLt), ?_⟩
  rw [mask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

structure Image where
  preview : Nat
  tape : Nat
  raw : Slot → Int
  sensor : Crop → Nat

def restricted (j : Stage) (w : Image) : Logits := fun k =>
  if (mask j).testBit (k.val / 10) then some (w.raw k) else none

def Common (j : Stage) (a b : Image) : Prop :=
  a.preview = b.preview ∧ a.tape = b.tape ∧
    ∀ k : Slot, k.val < 10 * (j.val + 1) → a.raw k = b.raw k

theorem restricted_eq (j : Stage) (a b : Image) (h : Common j a b) :
    restricted j a = restricted j b := by
  funext k
  unfold restricted
  split
  · next hbit => rw [h.2.2 k ((prefix_mask j k.val).2.2.mp hbit)]
  · rfl

-- The policy may change its next request after each reply. No unpaid read
-- at exhaustion. Repeating the same crop consumes a second unit.
abbrev Reader (α : Type) := Nat → Nat → Logits → History → α
def readPublic {α : Type} (j : Stage) (w : Image) (p : Reader α) (h : History) : α :=
  p w.preview w.tape (restricted j w) h

def buy (j : Stage) (w : Image) (p : Reader (Option Crop)) :
    Nat → History → History
  | 0, _ => []
  | f+1, h =>
    match readPublic j w p h with
    | none => []
    | some c => (c, w.sensor c) :: buy j w p f (h ++ [(c, w.sensor c)])

theorem charged (j : Stage) (w : Image) (p : Reader (Option Crop))
    (f : Nat) (h : History) : (buy j w p f h).length ≤ f := by
  induction f generalizing h with
  | zero => exact Nat.le_refl _
  | succ f ih =>
    rw [buy]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

def Paid (a b : Image) (xs : History) : Prop :=
  ∀ r ∈ xs, a.sensor r.1 = b.sensor r.1

theorem adaptive_coupling (j : Stage) (a b : Image) (p : Reader (Option Crop))
    (f : Nat) (h : History) (same : Common j a b) (agree : Paid a b (buy j a p f h)) :
    buy j a p f h = buy j b p f h := by
  induction f generalizing h with
  | zero => rfl
  | succ f ih =>
    have req : readPublic j b p h = readPublic j a p h := by
      rw [readPublic, readPublic, same.1, same.2.1, restricted_eq j a b same]
    rw [buy, buy, req]
    rw [buy] at agree
    cases hc : readPublic j a p h with
    | none => rfl
    | some c =>
      rw [hc] at agree
      have ans : a.sensor c = b.sensor c := agree (c, a.sensor c) (List.mem_cons_self)
      have rest := ih (h ++ [(c, a.sensor c)]) (fun r hr => agree r (List.mem_cons_of_mem _ hr))
      simp only [← ans, rest]

def observe (j : Stage) (w : Image) (p : Reader (Option Crop)) (out : Reader Nat) :=
  let path := buy j w p 2 []
  (path, readPublic j w out path)

theorem image_noninterference (j : Stage) (a b : Image) (p : Reader (Option Crop))
    (out : Reader Nat) (same : Common j a b) (agree : Paid a b (buy j a p 2 [])) :
    observe j a p out = observe j b p out ∧
    50176 + 3136 * (observe j a p out).1.length ≤ 56448 := by
  constructor
  · simp only [observe, readPublic, adaptive_coupling j a b p 2 [] same agree,
      same.1, same.2.1, restricted_eq j a b same]
  · change 50176 + 3136 * (buy j a p 2 []).length ≤ 56448
    have := charged j a p 2 []
    omega

-- Global time is zero-based. Label i arrives AFTER decision i+16.
structure Stream where
  frame : Nat → Nat
  tape : Nat → Nat
  label : Nat → Fin 50

structure Arm (S : Type) where
  predict : S → Nat → Nat → Nat
  update : S → Nat → Nat → Nat → Option (Fin 50) → S

def release (fit : Bool) (w : Stream) (t : Nat) : Option (Fin 50) :=
  if fit = true ∧ 16 ≤ t then some (w.label (t-16)) else none

abbrev Event := (Nat × Nat) × Nat
def key (w : Stream) (t : Nat) := (t, w.tape t)

def play {S : Type} (p : Arm S) (init : S) (fit : Bool) (w : Stream) (start : Nat) :
    Nat → List Event × S
  | 0 => ([], init)
  | n+1 =>
    let (xs, s) := play p init fit w start n
    let t := start+n
    let y := p.predict s (w.frame t) (w.tape t)
    (xs ++ [(key w t, y)], p.update s (w.frame t) (w.tape t) y (release fit w t))

def Frames (a b : Stream) (start n : Nat) : Prop :=
  ∀ t, start ≤ t → t < start+n → a.frame t = b.frame t ∧ a.tape t = b.tape t

def Released (fit : Bool) (a b : Stream) (stop : Nat) : Prop :=
  fit = true → ∀ i, i+16 < stop → a.label i = b.label i

theorem state_prefix {S : Type} (p : Arm S) (init : S) (fit : Bool)
    (a b : Stream) (start n : Nat) (fr : Frames a b start n)
    (lab : Released fit a b (start+n)) :
    play p init fit a start n = play p init fit b start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun t lo hi => fr t lo (by omega))
      (fun hf i hi => lab hf i (by omega))
    have now := fr (start+n) (by omega) (by omega)
    have r : release fit a (start+n) = release fit b (start+n) := by
      unfold release
      split
      · next h => rw [lab h.1 (start+n-16) (by omega)]
      · rfl
    simp only [play, prev, key, now.1, now.2, r]

theorem decision_prefix {S : Type} (p : Arm S) (init : S) (fit : Bool)
    (a b : Stream) (start n : Nat) (fr : Frames a b start (n+1))
    (lab : Released fit a b (start+n)) :
    (play p init fit a start (n+1)).1 = (play p init fit b start (n+1)).1 := by
  have prev := state_prefix p init fit a b start n (fun t lo hi => fr t lo (by omega)) lab
  have now := fr (start+n) (by omega) (by omega)
  simp only [play, key, prev, now.1, now.2]

theorem heldout_reset {S : Type} (p : Arm S) (snapshot : S) (a b : Stream)
    (start : Nat) (fr : Frames a b start 32) :
    play p snapshot false a start 32 = play p snapshot false b start 32 := by
  apply state_prefix _ _ _ _ _ _ _ fr
  intro hf
  cases hf

theorem clock_exact {S : Type} (p : Arm S) (init : S) (fit : Bool)
    (w : Stream) (start n : Nat) :
    (play p init fit w start n).1.map Prod.fst =
      (List.range n).map (fun i => key w (start+i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [play, List.map_append, ih, List.range_succ, List.map_cons, List.map_nil]

theorem paired_replay {S T : Type} (p : Arm S) (q : Arm T) (s : S) (z : T)
    (w : Stream) (start n : Nat) :
    (play p s false w start n).1.map Prod.fst =
    (play q z false w start n).1.map Prod.fst ∧
    (play p s false w start n).1.length = n := by
  have h := clock_exact p s false w start n
  exact ⟨h.trans (clock_exact q z false w start n).symm,
    by simpa using congrArg List.length h⟩

-- Public evidence log in descending (publication, version) order per key.
-- No future expiry metadata is handed to the generator.
abbrev Task := Fin 50
structure Doc where
  entity : Nat
  pub : Nat
  version : Nat
  since : Nat
  untilExcl : Nat
  body : Nat
  deriving DecidableEq

structure Query where
  entity : Nat
  asOf : Nat
  prompt : Nat

def eligible (q : Query) (d : Doc) : Bool :=
  decide (d.entity = q.entity ∧ d.pub ≤ q.asOf ∧ d.since ≤ q.asOf ∧ q.asOf < d.untilExcl)

def newer (a b : Doc) : Prop :=
  a.pub > b.pub ∨ (a.pub = b.pub ∧ a.version > b.version)

def pick (q : Query) (ds : List Doc) := (ds.filter (eligible q)).head?

theorem current_version (q : Query) (ds : List Doc) (d : Doc)
    (order : ds.Pairwise newer) (found : pick q ds = some d) :
    d ∈ ds ∧ (d.entity = q.entity ∧ d.pub ≤ q.asOf ∧ d.since ≤ q.asOf ∧ q.asOf < d.untilExcl) ∧
    ∀ x ∈ ds, eligible q x = true → x = d ∨ newer d x := by
  induction ds with
  | nil => simp [pick] at found
  | cons x xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp order
    cases e : eligible q x with
    | true =>
      have eq : x = d := by simpa [pick, e] using found
      subst x
      refine ⟨List.mem_cons_self, by simpa [eligible] using e, ?_⟩
      intro y hy _
      exact (List.mem_cons.mp hy).imp_right (first y)
    | false =>
      have r := ih tail (by simpa [pick, e] using found)
      refine ⟨List.mem_cons_of_mem _ r.1, r.2.1, ?_⟩
      intro y hy ey
      rcases List.mem_cons.mp hy with rfl | h
      · simp [e] at ey
      · exact r.2.2 y h ey

theorem no_evidence (q : Query) (ds : List Doc) :
    pick q ds = none ↔ ∀ d ∈ ds, eligible q d = false := by
  simp [pick]

-- Slot 3 modulo 4 is a paired revision family (12 out of 50).
structure Item where
  task : Task
  original : Query
  updated : Query

def revision (i : Item) := decide (i.task.val % 4 = 3)
abbrev Generate := Nat → Nat → Option (Nat × Nat) → Option Nat
abbrev Judge := Query → Nat → Bool
abbrev Answer := Option Nat × Option Nat

structure Vault where
  docs : List Doc
  judge : Judge

def ask (g : Generate) (v : Vault) (q : Query) : Option Nat :=
  g q.prompt q.asOf ((pick q v.docs).map (fun d => (d.version, d.body)))

def commit (g : Generate) (v : Vault) (i : Item) : Answer :=
  (ask g v i.original, if revision i then ask g v i.updated else none)

def hidden (i : Item) (d : Doc) : Prop :=
  eligible i.original d = false ∧ (revision i = true → eligible i.updated d = false)

theorem invisible_splice (q : Query) (xs mid ys : List Doc)
    (h : ∀ d ∈ mid, eligible q d = false) :
    pick q (xs ++ mid ++ ys) = pick q (xs ++ ys) := by
  have empty : mid.filter (eligible q) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    obtain ⟨m, e⟩ := List.mem_filter.mp hd
    exact Bool.noConfusion ((h d m).symm.trans e)
  simp [pick, List.filter_append, empty]

-- Can splice anywhere and swap the entire grader, even on the two-call path.
theorem grader_noninterference (g : Generate) (i : Item) (u v : Judge)
    (xs mid ys : List Doc) (h : ∀ d ∈ mid, hidden i d) :
    commit g ⟨xs ++ mid ++ ys, u⟩ i = commit g ⟨xs ++ ys, v⟩ i := by
  have ho := invisible_splice i.original xs mid ys (fun d m => (h d m).1)
  cases e : revision i with
  | false => simp only [commit, ask, ho, e, Bool.false_eq_true, ite_false]
  | true =>
    have hn := invisible_splice i.updated xs mid ys (fun d m => (h d m).2 e)
    simp only [commit, ask, ho, hn]

def scored (j : Judge) (q : Query) : Option Nat → Bool
  | none => false
  | some y => j q y

def hit (j : Judge) (i : Item) (a : Answer) : Bool :=
  scored j i.original a.1 && (!revision i || scored j i.updated a.2)

theorem revision_gate (j : Judge) (i : Item) (h : revision i = true) (a : Answer) :
    hit j i a = true ↔
    (∃ x, a.1 = some x ∧ j i.original x = true) ∧
    (∃ y, a.2 = some y ∧ j i.updated y = true) := by
  rcases a with ⟨_|x, _|y⟩ <;> simp [hit, h, scored]

def outcomes (g : Generate) (v : Vault) (bank : List Item) : List Bool :=
  bank.map fun i => hit v.judge i (commit g v i)

theorem failed_attempt (j : Judge) (i : Item) (a : Answer)
    (failed : a.1 = none ∨ (revision i = true ∧ a.2 = none)) :
    hit j i a = false := by
  rcases failed with h | ⟨r, h⟩
  · simp [hit, h, scored]
  · simp [hit, r, h, scored]

theorem pass_one_accounting (g : Generate) (v : Vault) (bank : List Item) :
    (outcomes g v bank).length = bank.length ∧
    (outcomes g v bank).count true + (outcomes g v bank).count false = bank.length := by
  constructor
  · simp only [outcomes, List.length_map]
  · induction bank with
    | nil => rfl
    | cons i is ih =>
      cases h : hit v.judge i (commit g v i) <;>
        simp [outcomes, h] at ih ⊢ <;> omega

theorem fixed_fifty (g : Generate) (v : Vault) (bank : Task → List Item) (m : Nat)
    (balanced : ∀ t, (bank t).length = m) :
    (outcomes g v ((List.finRange 50).flatMap bank)).length = 50 * m := by
  have size (ts : List Task) : (ts.flatMap bank).length = ts.length * m := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.flatMap_cons, List.length_append, balanced, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm m]
  rw [(pass_one_accounting _ _ _).1, size, List.length_finRange]

-- Executable strict witnesses. A changed private field eventually matters
-- once released. A changed judge affects scores but cannot change commitments.
def photo (z : Nat) : Image :=
  ⟨5, 9, fun k => if k.val < 10 then 7 else Int.ofNat z,
    fun c => if c.1.val < 2 then c.1.val + 3 else z⟩
def buyer : Reader (Option Crop) := fun _ _ _ h =>
  if h.isEmpty then some (0, 0) else
    if h.head?.map Prod.snd = some 3 then some (1, 0) else none
def answer : Reader Nat := fun _ _ _ h => (h.map Prod.snd).sum

def movie (x : Fin 50) : Stream := ⟨fun t => t+1, fun t => 2*t, fun _ => x⟩
def learner : Arm Nat :=
  ⟨fun s f _ => s+f, fun s _ _ _ y => (y.map Fin.val).getD s⟩

def old : Doc := ⟨2, 3, 1, 3, 20, 17⟩
def replacement : Doc := ⟨2, 8, 2, 8, 20, 31⟩
def later : Doc := ⟨2, 12, 3, 12, 20, 99⟩
def pair : Item := ⟨3, ⟨2, 5, 7⟩, ⟨2, 8, 7⟩⟩
def bot : Generate := fun p _ e => if p = 0 then none else e.map Prod.snd
def oracle : Judge := fun q x => x == (if q.asOf < 8 then 17 else 31)
def reject : Judge := fun _ _ => false
def bank50 (t : Task) : List Item := [{pair with task := t}]
def timeout : Item := ⟨4, ⟨2, 5, 0⟩, pair.updated⟩

theorem joint_realizability :
    Common 0 (photo 41) (photo 42) ∧
    Paid (photo 41) (photo 42) (buy 0 (photo 41) buyer 2 []) ∧
    (photo 41).sensor (2, 0) ≠ (photo 42).sensor (2, 0) ∧
    restricted 1 (photo 41) 10 ≠ restricted 1 (photo 42) 10 ∧
    observe 0 (photo 41) buyer answer = ([((0, 0), 3), ((1, 0), 4)], 7) ∧
    Frames (movie 4) (movie 6) 0 17 ∧ Released true (movie 4) (movie 6) 16 ∧
    (play learner 0 true (movie 4) 0 17).1 = (play learner 0 true (movie 6) 0 17).1 ∧
    (play learner 0 true (movie 4) 0 18).1 ≠ (play learner 0 true (movie 6) 0 18).1 ∧
    Frames (movie 4) (movie 6) 5 32 ∧
    (play learner 0 false (movie 4) 5 32).1.length = 32 ∧
    [later, replacement, old].Pairwise newer ∧
    (∀ d ∈ [later], hidden pair d) ∧ revision pair = true ∧
    (∀ t, (bank50 t).length = 1) ∧
    commit bot ⟨[later, replacement, old], reject⟩ pair = (some 17, some 31) ∧
    outcomes bot ⟨[replacement, old], oracle⟩ [pair, timeout] = [true, false] ∧
    outcomes bot ⟨[replacement, old], reject⟩ [pair, timeout] = [false, false] ∧
    outcomes bot ⟨[old], oracle⟩ [pair, timeout] = [false, false] := by
  have common : Common 0 (photo 41) (photo 42) := by
    refine ⟨rfl, rfl, ?_⟩
    intro k hk
    have lt : k.val < 10 := hk
    simp [photo, lt]
  have paid : Paid (photo 41) (photo 42) (buy 0 (photo 41) buyer 2 []) := by
    intro r hr
    change r ∈ [((0, 0), 3), ((1, 0), 4)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  have fr : Frames (movie 4) (movie 6) 0 17 := fun _ _ _ => ⟨rfl, rfl⟩
  have lab : Released true (movie 4) (movie 6) 16 := by intro _ i h; omega
  refine ⟨common, paid, by decide, by decide, rfl, fr, lab,
    decision_prefix learner 0 true _ _ 0 16 fr lab, ?_, fun _ _ _ => ⟨rfl, rfl⟩,
    (paired_replay learner learner 0 1 (movie 4) 5 32).2, ?_, ?_, rfl,
    fun _ => rfl, rfl, rfl, rfl, rfl⟩
  · intro eq
    have last := congrArg List.getLast? eq
    change some ((17, 34), 22) = (some ((17, 34), 24) : Option Event) at last
    revert last
    decide
  · simp [List.pairwise_cons, newer, later, replacement, old]
  · intro d hd
    have e : d = later := by simpa using hd
    subst d
    exact ⟨rfl, fun _ => rfl⟩

end Frontier36

#print axioms Frontier36.prefix_mask
#print axioms Frontier36.restricted_eq
#print axioms Frontier36.charged
#print axioms Frontier36.adaptive_coupling
#print axioms Frontier36.image_noninterference
#print axioms Frontier36.state_prefix
#print axioms Frontier36.decision_prefix
#print axioms Frontier36.heldout_reset
#print axioms Frontier36.clock_exact
#print axioms Frontier36.paired_replay
#print axioms Frontier36.current_version
#print axioms Frontier36.no_evidence
#print axioms Frontier36.invisible_splice
#print axioms Frontier36.grader_noninterference
#print axioms Frontier36.revision_gate
#print axioms Frontier36.failed_attempt
#print axioms Frontier36.pass_one_accounting
#print axioms Frontier36.fixed_fifty
#print axioms Frontier36.joint_realizability
