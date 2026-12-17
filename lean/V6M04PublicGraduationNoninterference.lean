import Init

/-!
V6-M04. Public graduation is a deterministic transducer on finalized attempts.
Private events are silent, including withdrawals. Coins are indexed inputs, not
a shared stream. Histories and the public tape are chronological. The epoch
stack and receipt log are newest first. No assumption of fair scheduling,
authenticity, coin quality, or physical erasure is proved by these definitions.
-/
set_option autoImplicit false

namespace V6M04

structure Rules where
  voters : Nat
  quorum : Nat
  deriving DecidableEq

/-- One preselected public candidate. A missing yes is an abstention.
Only authenticated roster slots 0..voters-1 contribute, each at most once. -/
structure Window where
  tick : Nat
  parent : Nat
  eid : Nat
  payload : Nat
  exogenous : Bool
  consent : Bool
  valid : Bool
  yes : List Nat
  deriving DecidableEq

inductive Verdict where
  | retry | gap | parent | epoch | veto | short | grant
  deriving DecidableEq

structure Board where
  next : Nat
  stack : List Nat
  log : List (Window × Verdict)
  deriving DecidableEq

def genesis (d : Nat) : Board := ⟨1, [d], []⟩

def tally (r : Rules) (w : Window) : Nat :=
  ((List.range r.voters).filter fun i => decide (i ∈ w.yes)).length

def verdict (r : Rules) (b : Board) (w : Window) : Verdict :=
  if w.tick < b.next then .retry
  else if b.next < w.tick then .gap
  else if w.parent ≠ b.stack.headD 0 then .parent
  else if w.eid ≠ b.stack.length then .epoch
  else if ¬(w.exogenous ∧ w.consent ∧ w.valid) then .veto
  else if 0 < r.quorum ∧ r.quorum ≤ tally r w then .grant else .short

def finalize (r : Rules) (b : Board) (w : Window) : Board :=
  let v := verdict r b w
  ⟨if w.tick = b.next then b.next + 1 else b.next,
   if v = .grant then w.payload :: b.stack else b.stack,
   (w,v) :: b.log⟩

theorem grant_iff (r : Rules) (b : Board) (w : Window) :
    verdict r b w = .grant ↔
    w.tick = b.next ∧ w.parent = b.stack.headD 0 ∧ w.eid = b.stack.length ∧
    w.exogenous ∧ w.consent ∧ w.valid ∧ 0 < r.quorum ∧ r.quorum ≤ tally r w := by
  unfold verdict
  by_cases t : w.tick = b.next
  · simp [t]
    grind
  · rcases Nat.lt_or_gt_of_ne t with h | h <;> simp [h, t, Nat.not_lt_of_ge (Nat.le_of_lt h)]

theorem tally_ext (r : Rules) (w u : Window)
    (h : ∀ i, i < r.voters → (i ∈ w.yes ↔ i ∈ u.yes)) : tally r w = tally r u := by
  unfold tally
  congr 1
  apply List.filter_congr
  intro i hi
  simp only [h i (List.mem_range.mp hi)]

/-- Once consumed, a tick cannot graduate again, even with different evidence. -/
theorem spent_barrier (r : Rules) (b : Board) (w : Window) (t : w.tick = b.next)
    (middle : List Window) (u : Window) (old : u.tick ≤ w.tick) :
    verdict r (middle.foldl (finalize r) (finalize r b w)) u = .retry := by
  have mono : ∀ (xs : List Window) (a : Board), a.next ≤ (xs.foldl (finalize r) a).next := by
    intro xs
    induction xs with
    | nil => intro a; exact Nat.le_refl _
    | cons x xs ih =>
      intro a
      apply Nat.le_trans _ (ih (finalize r a x))
      simp [finalize]
      split <;> omega
  have h := mono middle (finalize r b w)
  have j : b.next + 1 ≤ (middle.foldl (finalize r) (finalize r b w)).next := by
    simpa only [show (finalize r b w).next = b.next + 1 by simp [finalize, t]] using h
  have early : u.tick < (middle.foldl (finalize r) (finalize r b w)).next := by omega
  simp [verdict, early]

abbrev Coin := Fin 4
abbrev Covers := Nat → Nat → Coin

def rr (bit : Bool) (coin : Coin) : Bool := if coin.val = 3 then !bit else bit

inductive Cell where
  | vacant | live (report : Bool) | blocked
  deriving DecidableEq

def Cell.clear : Cell → Cell
  | .blocked => .blocked
  | _ => .vacant

def Cell.record (c : Cell) (z : Bool) : Cell :=
  if c = .vacant then .live z else c

def Cell.read : Cell → Option Bool
  | .live z => some z
  | _ => none

structure World where
  board : Board
  bank : Nat → Cell

def start (d : Nat) : World := ⟨genesis d, fun _ => .vacant⟩

/-- A strict majority wakes only the revocable shadow. No mutable wake flag.
A missing or blocked slot uses its own response-to-zero cover. -/
def shadow (n : Nat) (cover : Covers) (s : World) : Bool :=
  let reports := (List.range n).filter fun i =>
    (s.bank i).read.getD (rr false (cover s.board.next i))
  decide (n < 2 * reports.length)

inductive Event where
  | cast (owner : Nat) (bit : Bool) (coin : Coin)
  | withdraw (owner : Nat)
  | close (attempt : Window)
  deriving DecidableEq

def step (r : Rules) (s : World) : Event → World
  | .cast i x c => ⟨s.board, fun j => if j = i then (s.bank j).record (rr x c) else s.bank j⟩
  | .withdraw i => ⟨s.board, fun j => if j = i then .blocked else s.bank j⟩
  | .close w => ⟨finalize r s.board w, fun j =>
      if w.tick = s.board.next then (s.bank j).clear else s.bank j⟩

def run (r : Rules) (s : World) (xs : List Event) : World := xs.foldl (step r) s

def visible : Event → Option Window
  | .close w => some w
  | _ => none

def tape (xs : List Event) : List Window := xs.filterMap visible

def keep (ids : List Nat) : Event → Bool
  | .cast i _ _ | .withdraw i => decide (i ∉ ids)
  | .close _ => true

def omitOwners (ids : List Nat) (xs : List Event) := xs.filter (keep ids)

/-- Projection onto *all* finalized attempts, including failures and duplicates. -/
theorem public_fold (r : Rules) (s : World) (xs : List Event) :
    (run r s xs).board = (tape xs).foldl (finalize r) s.board := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    change (run r (step r s e) xs).board = _
    rw [ih]
    cases e <;> rfl

theorem two_schedules (r : Rules) (s t : World) (xs ys : List Event)
    (base : s.board = t.board) (same : tape xs = tape ys) :
    (run r s xs).board = (run r t ys).board := by
  rw [public_fold, public_fold, base, same]

def checkTrace (r : Rules) (b : Board) (ws : List Window)
    (receipts : List (Window × Verdict)) : Bool :=
  decide (receipts = (ws.foldl (finalize r) b).log.reverse)

theorem checkTrace_iff (r : Rules) (s : World) (xs : List Event)
    (receipts : List (Window × Verdict)) :
    checkTrace r s.board (tape xs) receipts = true ↔
    receipts = (run r s xs).board.log.reverse := by
  rw [public_fold]
  exact decide_eq_true_iff

/-! An exact converse for an arbitrary observation, including implementations
with hidden state. Every occurrence of an owner is removed together. -/

def NoPivot {A : Type} (f : List Event → A) : Prop :=
  ∀ (xs : List Event) (i : Nat), f xs = f (omitOwners [i] xs)

def H1 {A : Type} (f : List Event → A) : Prop :=
  ∀ xs ys, tape xs = tape ys → f xs = f ys

theorem tape_omit (ids : List Nat) (xs : List Event) :
    tape (omitOwners ids xs) = tape xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold omitOwners tape at *
    rw [List.filter_cons]
    cases e with
    | close w => exact congrArg (List.cons w) ih
    | cast i x c => split <;> exact ih
    | withdraw i => split <;> exact ih

private theorem combine (i : Nat) (ids : List Nat) (xs : List Event) :
    omitOwners ids (omitOwners [i] xs) = omitOwners (i :: ids) xs := by
  unfold omitOwners
  rw [List.filter_filter]
  congr 1
  funext e
  cases e <;> simp [keep, Bool.and_comm]

def owners (xs : List Event) : List Nat :=
  xs.filterMap fun e => match e with
    | .cast i _ _ | .withdraw i => some i
    | .close _ => none

private theorem strip (ids : List Nat) (xs : List Event)
    (all : ∀ i ∈ owners xs, i ∈ ids) :
    omitOwners ids xs = (tape xs).map Event.close := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold omitOwners
    rw [List.filter_cons]
    cases e with
    | close w => exact congrArg (List.cons (.close w)) (ih all)
    | cast i b c =>
      have h : i ∈ ids := all i (.head _)
      simp only [keep, h, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun j hj => all j (.tail _ hj))
    | withdraw i =>
      have h : i ∈ ids := all i (.head _)
      simp only [keep, h, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun j hj => all j (.tail _ hj))

/-- Fix all public inputs and the indexed tapes. Even an arbitrary stateful
observer is independent of private interleaving iff it has no pivotal owner. -/
theorem withdrawal_iff_H1 {A : Type} (f : List Event → A) : NoPivot f ↔ H1 f := by
  constructor
  · intro safe
    have many : ∀ ids xs, f xs = f (omitOwners ids xs) := by
      intro ids
      induction ids with
      | nil =>
        have h : keep [] = fun _ => true := by funext e; cases e <;> simp [keep]
        intro xs
        unfold omitOwners
        rw [List.filter_eq_self.mpr (fun _ _ => by rw [h])]
      | cons i ids ih =>
        intro xs
        rw [← combine, ← ih, ← safe]
    have erase : ∀ xs, f xs = f ((tape xs).map Event.close) := by
      intro xs
      exact (many (owners xs) xs).trans (congrArg f (strip _ _ (fun _ h => h)))
    intro xs ys h
    exact (erase xs).trans ((congrArg (fun ws => f (ws.map Event.close)) h).trans (erase ys).symm)
  · intro h xs i
    exact h _ _ (tape_omit [i] xs).symm

/-- One silent edit has to be harmless in every future context. A test just
after the edit (empty suffix) misses delayed interference. -/
theorem contextual_iff {A : Type} (f : List Event → A) :
    NoPivot f ↔ ∀ a z e, visible e = none → f (a ++ e :: z) = f (a ++ z) := by
  rw [withdrawal_iff_H1]
  constructor
  · intro h a z e he
    apply h
    simp [tape, he]
  · intro h
    have stripOne : ∀ a xs, f (a ++ xs) = f (a ++ (tape xs).map Event.close) := by
      intro a xs
      induction xs generalizing a with
      | nil => rfl
      | cons e xs ih =>
        cases e with
        | cast i b c => exact (h a xs (.cast i b c) rfl).trans (ih a)
        | withdraw i => exact (h a xs (.withdraw i) rfl).trans (ih a)
        | close w =>
          have ht := ih (a ++ [.close w])
          rw [List.append_assoc, List.append_assoc] at ht
          exact ht
    intro xs ys hxy
    have a := stripOne [] xs
    have b := stripOne [] ys
    rw [hxy] at a
    exact a.trans b.symm

/-! Two versions of cold replay. The control plane can start pre-blocked.
The serving view can also be compared with a genuinely absent owner. -/

def mask (sticky : Bool) (ids : List Nat) (s : World) : World :=
  ⟨s.board, fun i => if i ∈ ids then (if sticky then .blocked else .vacant) else s.bank i⟩

def serve (s : World) : Board × (Nat → Option Bool) := (s.board, fun i => (s.bank i).read)

def Related (sticky : Bool) (ids : List Nat) (hot cold : World) : Prop :=
  mask sticky ids hot = cold

private theorem world_ext {s t : World} (b : s.board = t.board)
    (c : ∀ i, s.bank i = t.bank i) : s = t := by
  cases s
  cases t
  exact congr (congrArg World.mk b) (funext c)

/-- The graph of erasure matches retained transitions in both executions.
An erased private transition has an empty matching path on the cold side. -/
theorem matched_step (r : Rules) (sticky : Bool) (ids : List Nat) (s t : World)
    (rel : Related sticky ids s t) (e : Event) :
    Related sticky ids (step r s e) (if keep ids e then step r t e else t) := by
  unfold Related at *
  subst t
  cases e with
  | cast i x c =>
    by_cases h : i ∈ ids <;> simp [keep, h] <;>
      refine world_ext (by rfl) ?_ <;> intro j <;> by_cases hj : j = i <;> simp [step, mask, hj, h]
  | withdraw i =>
    by_cases h : i ∈ ids <;> simp [keep, h] <;>
      refine world_ext (by rfl) ?_ <;> intro j <;> by_cases hj : j = i <;> simp [step, mask, hj, h]
  | close w =>
    refine world_ext (by rfl) ?_
    intro j
    by_cases h : j ∈ ids <;> cases sticky <;>
      by_cases hw : w.tick = s.board.next <;> simp [mask, step, keep, h, hw, Cell.clear]

/-- Every finite prefix, arbitrary future interleavings, both erasure modes. -/
theorem public_trace_bisimulation_under_withdrawal (r : Rules) (sticky : Bool)
    (ids : List Nat) (s t : World) (rel : Related sticky ids s t) (xs : List Event) :
    Related sticky ids (run r s xs) (run r t (omitOwners ids xs)) ∧
    (run r s xs).board = (run r t (omitOwners ids xs)).board := by
  have lift : ∀ (a b : World), Related sticky ids a b →
      Related sticky ids (run r a xs) (run r b (omitOwners ids xs)) := by
    induction xs with
    | nil => exact fun _ _ h => h
    | cons e xs ih =>
      intro a b h
      have m := matched_step r sticky ids a b h e
      cases k : keep ids e <;> simp [k] at m <;>
        simpa only [run, omitOwners, List.filter_cons, k, Bool.false_eq_true, ↓reduceIte,
          List.foldl_cons] using ih _ _ m
  have h := lift s t rel
  have hb := congrArg World.board (show mask sticky ids (run r s xs) = _ from h)
  exact ⟨h, hb⟩

def revoke (r : Rules) (s : World) (ids : List Nat) : World :=
  run r s (ids.map Event.withdraw)

theorem revoke_mask (r : Rules) (s : World) (ids : List Nat) :
    revoke r s ids = mask true ids s := by
  induction ids generalizing s with
  | nil =>
    refine world_ext (by rfl) ?_
    intro j
    simp [mask, revoke, run]
  | cons i ids ih =>
    change revoke r (step r s (.withdraw i)) ids = _
    rw [ih]
    refine world_ext (by rfl) ?_
    intro j
    by_cases h : j = i <;> simp [mask, step, h]

/-- Set equality suffices, even with retries. Equality is of private cells,
sticky blocks, full public receipts and every epoch, not just the active id. -/
theorem order_invariance (r : Rules) (s : World) (ids js : List Nat)
    (same : ∀ i, i ∈ ids ↔ i ∈ js) :
    revoke r s ids = revoke r s js := by
  rw [revoke_mask, revoke_mask]
  refine world_ext (by rfl) ?_
  intro i
  simp [mask, same i]

theorem hot_cold (r : Rules) (d : Nat) (xs : List Event) (ids : List Nat) :
    revoke r (run r (start d) xs) ids =
      run r (mask true ids (start d)) (omitOwners ids xs) ∧
    serve (revoke r (run r (start d) xs) ids) =
      serve (run r (start d) (omitOwners ids xs)) := by
  rw [revoke_mask]
  have a := public_trace_bisimulation_under_withdrawal r true ids (start d) _ rfl xs
  have b := public_trace_bisimulation_under_withdrawal r false ids (start d) _ rfl xs
  have vacant : mask false ids (start d) = start d := by
    refine world_ext (by rfl) ?_
    intro i
    simp [mask, start]
  rw [vacant] at b
  refine ⟨a.1, ?_⟩
  rw [← show mask false ids (run r (start d) xs) = _ from b.1]
  unfold serve
  apply congrArg (Prod.mk _)
  funext i
  by_cases h : i ∈ ids <;> simp [mask, h, Cell.read]

/-- Reverse lifting of every retained cold input, including a public attempt.
Suppressed inputs are not in the filtered alphabet. -/
theorem lift_retained (r : Rules) (sticky : Bool) (ids : List Nat) (s t : World)
    (rel : Related sticky ids s t) (e : Event) (allowed : keep ids e = true) :
    Related sticky ids (step r s e) (step r t e) ∧
    (step r s e).board = (step r t e).board := by
  have h := matched_step r sticky ids s t rel e
  simp only [allowed, ↓reduceIte] at h
  have hb := congrArg World.board (show mask sticky ids (step r s e) = _ from h)
  exact ⟨h, hb⟩

theorem shadow_hot_cold (r : Rules) (d n : Nat) (c : Covers)
    (xs : List Event) (ids : List Nat) :
    shadow n c (revoke r (run r (start d) xs) ids) =
    shadow n c (run r (start d) (omitOwners ids xs)) := by
  let wake := fun v : Board × (Nat → Option Bool) =>
    decide (n < 2 * ((List.range n).filter fun i =>
      (v.2 i).getD (rr false (c v.1.next i))).length)
  exact congrArg wake (hot_cold r d xs ids).2

/-- Each round may generate arbitrarily many private actions. A public
controller may adapt to previous public outcomes, including retries.
A common round count is essential (no secret-dependent stopping). -/
def drive (r : Rules) (choose : Board → Window) : World → List (List Event) → World
  | s, [] => s
  | s, xs :: rest =>
    let a := run r s (xs.filter fun e => (visible e).isNone)
    drive r choose (step r a (.close (choose a.board))) rest

private theorem quiet (r : Rules) (s : World) (xs : List Event) :
    (run r s (xs.filter fun e => (visible e).isNone)).board = s.board := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    rw [List.filter_cons]
    cases e with
    | close _ => exact ih s
    | cast i x c => exact ih (step r s (.cast i x c))
    | withdraw i => exact ih (step r s (.withdraw i))

theorem public_feedback (r : Rules) (choose : Board → Window) (s t : World)
    (xs ys : List (List Event)) (base : s.board = t.board) (rounds : xs.length = ys.length) :
    (drive r choose s xs).board = (drive r choose t ys).board := by
  induction xs generalizing s t ys with
  | nil =>
    cases ys with
    | nil => exact base
    | cons _ _ => simp at rounds
  | cons x xs ih =>
    cases ys with
    | nil => simp at rounds
    | cons y ys =>
      rw [drive, drive]
      apply ih
      · simp only [step, quiet, base]
      · exact Nat.succ.inj rounds

/-- For durable observations, exact hot/cold agreement for a single appended
withdrawal at each prefix is equivalent to independence of *all* private events. -/
theorem irreversible_iff {A : Type} (f : List Event → A) :
    ((∀ xs i, f (xs ++ [.withdraw i]) = f xs) ∧
     (∀ xs i, f (xs ++ [.withdraw i]) = f (omitOwners [i] xs))) ↔ H1 f := by
  constructor
  · rintro ⟨durable, replay⟩
    exact (withdrawal_iff_H1 f).mp (fun xs i => (durable xs i).symm.trans (replay xs i))
  · intro h
    have durable : ∀ xs i, f (xs ++ [.withdraw i]) = f xs := by
      intro xs i
      exact h _ _ (by rw [tape, List.filterMap_append]; exact List.append_nil _)
    exact ⟨durable, fun xs i => (durable xs i).trans ((withdrawal_iff_H1 f).mpr h xs i)⟩

abbrev Packet := Nat × Bool × Coin
def post (p : Packet) := Event.cast p.1 p.2.1 p.2.2

theorem deposit_permutation (r : Rules) (s : World) (xs ys : List Packet)
    (perm : xs.Perm ys) (unique : (xs.map Prod.fst).Nodup) :
    run r s (xs.map post) = run r s (ys.map post) := by
  induction perm generalizing s with
  | nil => rfl
  | cons x _ ih => exact ih (step r s (post x)) (List.nodup_cons.mp unique).2
  | swap x y xs =>
    have ne : y.1 ≠ x.1 := fun h => (List.nodup_cons.mp unique).1 (by simp [h])
    have swap : step r (step r s (post y)) (post x) = step r (step r s (post x)) (post y) := by
      refine world_ext (by rfl) ?_
      intro j
      by_cases h : j = y.1 <;> simp [step, post, h, ne]
    exact congrArg (fun a => run r a (xs.map post)) swap
  | trans p _ ih jh => exact (ih s unique).trans (jh s ((p.map Prod.fst).nodup_iff.mp unique))

/-! Concrete deployment-sized syntax is unnecessary for the pivot. Three
private slots and two independent two-bit inputs already realize both edges. -/

def rules : Rules := ⟨3,2⟩
def w1 : Window := ⟨1,11,1,22,true,true,true,[0,1]⟩
def w2 : Window := {w1 with tick := 2}
def w3 : Window := ⟨3,22,2,33,true,true,true,[2,0]⟩

def coins (v : Coin) : Covers := fun _ i => if i = 1 then v else 1
def votes (u : Coin) : List Event := [.cast 0 true 0, .cast 1 true u]
def poll (v : Coin) (xs : List Event) := shadow 3 (coins v) (run rules (start 11) xs)

theorem pivot_law (u v : Coin) :
    poll v (votes u) = rr true u ∧
    poll v (omitOwners [1] (votes u)) = rr false v ∧
    poll v (votes u ++ [.withdraw 1]) = rr false v := by
  have choices : ∀ i : Coin, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases choices u with rfl | rfl | rfl | rfl <;>
    rcases choices v with rfl | rfl | rfl | rfl <;> decide

def draws : List Coin := [0,1,2,3]
def edge (x y : Bool) : Nat :=
  ((draws.flatMap fun u => draws.map fun v =>
    (poll v (votes u), poll v (omitOwners [1] (votes u)))).count (x,y))

theorem pivot_counts : edge true false = 9 ∧ edge false true = 1 ∧
    edge true true = 3 ∧ edge false false = 3 := by decide

/-- Sharp for any target type, including publication times and receipt logs. -/
theorem selector_iff {A : Type} (choose : Bool → A) :
    NoPivot (fun xs => choose (poll 0 xs)) ↔ choose true = choose false := by
  constructor
  · intro h
    exact h (votes 0) 1
  · intro h xs i
    change choose (poll 0 xs) = choose (poll 0 (omitOwners [i] xs))
    cases poll 0 xs <;> cases poll 0 (omitOwners [i] xs) <;> simp [h]

/-- Bad scheduler. In the sleeping branch a qualified first attempt is
falsely marked short, then the very same candidate appears one tick late. -/
def scheduled (awake : Bool) : Board :=
  let b := genesis 11
  let first := if awake then finalize rules b w1 else
    {b with next := 2, log := [(w1,.short)]}
  finalize rules first w2

theorem timing_countermodel :
    (scheduled true).stack = [22,11] ∧ (scheduled false).stack = [22,11] ∧
    (scheduled true).next = (scheduled false).next ∧
    checkTrace rules (genesis 11) [w1,w2] (scheduled true).log.reverse = true ∧
    checkTrace rules (genesis 11) [w1,w2] (scheduled false).log.reverse = false ∧
    ¬NoPivot (fun xs => (scheduled (poll 0 xs)).log) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact mt (selector_iff (fun z => (scheduled z).log)).mp (by decide)

/-- Lower and upper gate edges, including retry after a refusal. -/
theorem boundary_witness :
    let b := genesis 11
    let miss := {w1 with yes := [0,0,3]}
    verdict rules b miss = .short ∧
    verdict rules b {w1 with yes := [1,0,1,3]} = .grant ∧
    verdict ⟨3,0⟩ b w1 = .short ∧
    verdict rules b {w1 with consent := false} = .veto ∧
    verdict rules b {w1 with exogenous := false} = .veto ∧
    verdict rules b {w1 with valid := false} = .veto ∧
    verdict rules b {w1 with eid := 2} = .epoch ∧
    verdict rules b {w1 with parent := 22} = .parent ∧
    verdict rules b w2 = .gap ∧
    verdict rules (finalize rules b miss) w1 = .retry ∧
    verdict rules (finalize rules b miss) w2 = .grant := by decide

/-- Each conflicting report is first-wins. Blocks survive a barrier, but
treating absence as a block for future unfiltered events would be unsound. -/
theorem order_countermodel :
    let a := Event.cast 0 true 1
    let b := Event.cast 0 true 3
    let x := start 11
    (run rules x [a,b]).bank 0 = .live true ∧
    (run rules x [b,a]).bank 0 = .live false ∧
    (run rules x [.withdraw 0,.close w1,a]).bank 0 = .blocked ∧
    (run rules x [.close w1,a]).bank 0 = .live true ∧
    (run rules x [.close w1,.close w2]).board.next ≠
      (run rules x [.close w2,.close w1]).board.next := by decide

theorem feedback_witness :
    let plan := fun b : Board => if b.next = 1 then w1 else w3
    let a := drive rules plan (start 11) [votes 0, [.withdraw 1]]
    let b := drive rules plan (start 11) [[], []]
    a.board = b.board ∧ a.board.stack = [22,11] ∧
    a.board.log.reverse.map Prod.snd = [.grant,.gap] ∧
    a.bank 1 = .blocked ∧ b.bank 1 = .vacant ∧
    a.board ≠ (drive rules plan (start 11) [[]]).board ∧
    (run rules (start 11) (votes 0)).bank 1 =
      (run rules (start 11) (votes 0).reverse).bank 1 := by decide

def mixed : List Event :=
  votes 0 ++ [.cast 1 false 1, .close w2, .withdraw 1, .close w1, .cast 2 false 3,
    .close w1, .cast 1 true 1, .close w2, .cast 0 true 3, .close w3,
    .cast 0 true 2, .cast 2 true 1]

theorem mixed_witness :
    let a := run rules (start 11) mixed
    let z := revoke rules a [2,1,2]
    a.board.stack = [33,22,11] ∧ a.board.next = 4 ∧
    a.board.log.reverse.map Prod.snd = [.gap,.grant,.retry,.parent,.grant] ∧
    a.bank 1 = .blocked ∧ shadow 3 (coins 0) a = true ∧ shadow 3 (coins 0) z = false ∧
    z.bank 0 = .live true ∧ z.bank 2 = .blocked ∧ z.board = a.board := by decide

/-- Compact executable seam. Code 7 indicates no public receipt yet, cell
codes 0..3 denote vacant, negative, positive and blocked, respectively. -/
def code : Verdict → Nat
  | .retry => 0 | .gap => 1 | .parent => 2 | .epoch => 3
  | .veto => 4 | .short => 5 | .grant => 6

def sample (s : World) : List Nat :=
  let b := s.board
  let cell := fun i => match s.bank i with
    | .vacant => 0 | .live false => 1 | .live true => 2 | .blocked => 3
  [b.next, b.stack.headD 0, b.stack.length, b.log.length,
   (b.log.head?.map fun x => code x.2).getD 7, cell 0, cell 1, cell 2,
   (shadow 3 (coins 0) s).toNat]

def seam : List (List Nat) :=
  let xs := mixed ++ [.withdraw 2,.withdraw 1,.withdraw 2]
  let b := genesis 11
  let gates := [w1, w2, {w1 with tick := 0}, {w1 with parent := 0},
    {w1 with eid := 2}, {w1 with exogenous := false}, {w1 with consent := false},
    {w1 with valid := false}, {w1 with yes := [0,0,3]}, {w1 with yes := [1,0,1,3]}]
  [draws.map (fun i => (rr false i).toNat), draws.map (fun i => (rr true i).toNat),
    [edge true false, edge false true, edge true true, edge false false],
    gates.map (fun w => code (verdict rules b w))] ++
  (List.range (xs.length + 1)).map (fun k => sample (run rules (start 11) (xs.take k)))

#eval "M04=" ++ toString seam

end V6M04

#print axioms V6M04.grant_iff
#print axioms V6M04.tally_ext
#print axioms V6M04.spent_barrier
#print axioms V6M04.public_fold
#print axioms V6M04.two_schedules
#print axioms V6M04.checkTrace_iff
#print axioms V6M04.tape_omit
#print axioms V6M04.combine
#print axioms V6M04.strip
#print axioms V6M04.withdrawal_iff_H1
#print axioms V6M04.contextual_iff
#print axioms V6M04.world_ext
#print axioms V6M04.matched_step
#print axioms V6M04.public_trace_bisimulation_under_withdrawal
#print axioms V6M04.revoke_mask
#print axioms V6M04.order_invariance
#print axioms V6M04.hot_cold
#print axioms V6M04.lift_retained
#print axioms V6M04.shadow_hot_cold
#print axioms V6M04.quiet
#print axioms V6M04.public_feedback
#print axioms V6M04.irreversible_iff
#print axioms V6M04.deposit_permutation
#print axioms V6M04.pivot_law
#print axioms V6M04.pivot_counts
#print axioms V6M04.selector_iff
#print axioms V6M04.timing_countermodel
#print axioms V6M04.boundary_witness
#print axioms V6M04.order_countermodel
#print axioms V6M04.feedback_witness
#print axioms V6M04.mixed_witness
