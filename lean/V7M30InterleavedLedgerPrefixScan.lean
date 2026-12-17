import Init

/-!
# W5 · Interleaved evidence and blocked first passage

Tickets index immutable signed rows. A cut is permanent, including a cut
received before its row. Distinct occurrences needing multiplicity get
distinct tickets. Candidate order and the encoder are frozen for a replay.

Only the current snapshot commutes. Prefix questions use the original
event clock, including zero deltas. Index zero denotes the first event.
-/
set_option autoImplicit false

namespace Jubilee.V7M30

variable {n m : Nat}

abbrev Book (n m : Nat) := Fin n → Fin m → Int

inductive Event (n : Nat) where
  | ingest (id : Fin n)
  | excise (id : Fin n)
  deriving DecidableEq, Repr

inductive Mark where
  | fresh
  | live
  | dead
  deriving DecidableEq, Repr

structure Ledger (n m : Nat) where
  mark : Fin n → Mark
  total : Fin m → Int

def empty : Ledger n m := ⟨fun _ => .fresh, fun _ => 0⟩

def Event.ticket : Event n → Fin n
  | .ingest i | .excise i => i

def transition : Event n → Mark → Mark
  | .ingest _, .fresh => .live
  | .ingest _, old => old
  | .excise _, _ => .dead

/-- Only a newly live ticket credits its row. Only a live cut debits it. -/
def changeBy (x : Int) : Event n → Mark → Int
  | .ingest _, .fresh => x
  | .excise _, .live => -x
  | _, _ => 0

def delta (b : Book n m) (s : Ledger n m) (e : Event n) (c : Fin m) : Int :=
  changeBy (b e.ticket c) e (s.mark e.ticket)

def step (b : Book n m) (s : Ledger n m) (e : Event n) : Ledger n m :=
  ⟨fun i => if i = e.ticket then transition e (s.mark i) else s.mark i,
   fun c => s.total c + delta b s e c⟩

def hot (b : Book n m) (es : List (Event n)) := es.foldl (step b) empty

/-- A second algorithm. Resolve membership in two sets, then sum the
surviving rows in ticket order, without looking at intermediate states. -/
def disposition (es : List (Event n)) (i : Fin n) : Mark :=
  if .excise i ∈ es then .dead else if .ingest i ∈ es then .live else .fresh

def credit (a : Mark) (x : Int) : Int := if a = .live then x else 0

def replay (b : Book n m) (f : Fin n → Mark) (c : Fin m) : Int :=
  ((List.finRange n).map (fun i => credit (f i) (b i c))).sum

def cold (b : Book n m) (es : List (Event n)) : Ledger n m :=
  ⟨disposition es, replay b (disposition es)⟩

theorem survivor_iff (es : List (Event n)) (i : Fin n) :
    disposition es i = .live ↔ .ingest i ∈ es ∧ .excise i ∉ es := by
  unfold disposition
  split <;> simp_all

theorem disposition_snoc (es : List (Event n)) (e : Event n) (i : Fin n) :
    disposition (es ++ [e]) i =
      if i = e.ticket then transition e (disposition es i) else disposition es i := by
  cases e with
  | ingest j | excise j =>
    by_cases h : i = j
    · subst j
      by_cases hd : Event.excise i ∈ es <;> by_cases hi : Event.ingest i ∈ es <;>
        simp [disposition, Event.ticket, hd, hi, transition]
    · simp [disposition, Event.ticket, h]

theorem credit_transition (e : Event n) (a : Mark) (x : Int) :
    credit (transition e a) x = credit a x + changeBy x e a := by
  cases e <;> cases a <;> simp [transition, changeBy, credit] <;> omega

private theorem sum_change (ids : List (Fin n)) (unique : ids.Nodup)
    (f g : Fin n → Int) (i : Fin n) (d : Int)
    (atId : g i = f i + d) (other : ∀ j, j ≠ i → g j = f j) :
    (ids.map g).sum = (ids.map f).sum + if i ∈ ids then d else 0 := by
  induction ids with
  | nil => simp
  | cons j ids ih =>
    obtain ⟨hj, hu⟩ := List.nodup_cons.mp unique
    by_cases h : j = i
    · subst j
      simp only [List.map_cons, List.sum_cons, ih hu, atId, List.mem_cons, true_or,
        ite_eq_left, ite_eq_right hj]
      omega
    · simp only [List.map_cons, List.sum_cons, ih hu, other j h, List.mem_cons,
        Ne.symm h, false_or, Int.add_assoc]

theorem replay_snoc (b : Book n m) (es : List (Event n)) (e : Event n) (c : Fin m) :
    replay b (disposition (es ++ [e])) c =
      replay b (disposition es) c + delta b (cold b es) e c := by
  have h := sum_change (List.finRange n) (List.nodup_finRange n)
    (fun j => credit (disposition es j) (b j c))
    (fun j => credit (disposition (es ++ [e]) j) (b j c))
    e.ticket (delta b (cold b es) e c)
    (by rw [disposition_snoc, ite_eq_left rfl]; exact credit_transition _ _ _)
    (by intro j hj; rw [disposition_snoc, ite_eq_right hj])
  rw [ite_eq_left (List.mem_finRange _)] at h
  exact h

theorem cold_step (b : Book n m) (es : List (Event n)) (e : Event n) :
    step b (cold b es) e = cold b (es ++ [e]) := by
  exact congr (congrArg Ledger.mk (funext fun i => (disposition_snoc es e i).symm))
    (funext fun c => (replay_snoc b es e c).symm)

theorem resume_replay (b : Book n m) (past future : List (Event n)) :
    future.foldl (step b) (cold b past) = cold b (past ++ future) := by
  induction future generalizing past with
  | nil => simp
  | cons e es ih => rw [List.foldl_cons, cold_step, ih, List.append_assoc, List.singleton_append]

private theorem zero_sum (ids : List (Fin n)) :
    (ids.map fun _ => (0 : Int)).sum = 0 := by
  induction ids <;> simp_all

theorem cold_empty (b : Book n m) : cold b [] = empty := by
  unfold cold empty
  congr 1
  funext c
  simp [replay, credit, disposition, zero_sum]

/-- Equality includes the entire ticket map, including prior tombstones. -/
theorem mixed_stream_hot_eq_cold (b : Book n m) (es : List (Event n)) :
    hot b es = cold b es := by
  unfold hot
  rw [← cold_empty b, resume_replay, List.nil_append]

theorem evidence_ledger_perm_invariant (b : Book n m) {xs ys : List (Event n)}
    (p : xs.Perm ys) : hot b xs = hot b ys := by
  have h : disposition xs = disposition ys := by
    funext i
    simp only [disposition, p.mem_iff]
  rw [mixed_stream_hot_eq_cold, mixed_stream_hot_eq_cold]
  unfold cold
  rw [h]

theorem sticky_excision (b : Book n m) (past future : List (Event n)) (i : Fin n)
    (cut : Event.excise i ∈ past) :
    (hot b (past ++ future)).mark i = .dead ∧
    hot b (past ++ [.ingest i]) = hot b past := by
  rw [mixed_stream_hot_eq_cold, mixed_stream_hot_eq_cold, mixed_stream_hot_eq_cold]
  have h : disposition (past ++ [.ingest i]) = disposition past := by
    funext j
    rw [disposition_snoc]
    by_cases hj : j = i
    · subst j; simp [Event.ticket, disposition, cut, transition]
    · simp [Event.ticket, hj]
  simp [cold, h, disposition, cut]

/-! ## Canonical little-endian snapshot

For the fixed-width wire the host range-checks all fields. The mathematical
equalities below hold even before imposing those representation limits.
A dead ticket emits its key alone and no signed evidence. -/

def le64 (x : Int) : List UInt8 :=
  (List.range 8).map fun k => ((Int64.ofInt x).toUInt64.toNat / 256^k).toUInt8

def vectorBytes (v : Fin m → Int) : List UInt8 :=
  (List.finRange m).flatMap fun c => le64 (v c)

def ticketBytes (b : Book n m) (s : Ledger n m) (i : Fin n) : List UInt8 :=
  match s.mark i with
  | .fresh => []
  | .live => [1] ++ le64 i.val ++ vectorBytes (b i)
  | .dead => [2] ++ le64 i.val

def mask (threshold : Fin m → Int) (s : Ledger n m) : List UInt8 :=
  (List.finRange m).map fun c => if threshold c ≤ s.total c then 1 else 0

def wire (b : Book n m) (threshold : Fin m → Int) (s : Ledger n m) : List UInt8 :=
  [77, 51, 48, 1] ++ le64 n ++ le64 m ++ vectorBytes threshold ++
  (List.finRange n).flatMap (ticketBytes b s) ++ [0] ++ vectorBytes s.total ++ mask threshold s

theorem canonical_bytes (b : Book n m) (t : Fin m → Int) {xs ys : List (Event n)}
    (p : xs.Perm ys) :
    wire b t (hot b xs) = wire b t (cold b ys) := by
  rw [evidence_ledger_perm_invariant b p, mixed_stream_hot_eq_cold]

theorem canonical_digest (b : Book n m) (t : Fin m → Int) {xs ys : List (Event n)}
    (p : xs.Perm ys) (hash : List UInt8 → List UInt8) :
    hash (wire b t (hot b xs)) = hash (wire b t (cold b ys)) :=
  congrArg hash (canonical_bytes b t p)

theorem mask_cell (t : Fin m → Int) (s : Ledger n m) (c : Fin m) :
    (mask t s)[c.val]? = some (if t c ≤ s.total c then 1 else 0) := by
  have h : c.val < (List.finRange m).length := by simp
  rw [mask, List.getElem?_map, List.getElem?_eq_getElem h, List.getElem_finRange]
  rfl

theorem withdrawal_iff (b : Book n m) (t : Fin m → Int) (c : Fin m)
    (past edits : List (Event n)) :
    ((mask t (hot b past))[c.val]? = some 1 ∧
     (mask t (hot b (past ++ edits)))[c.val]? = some 0) ↔
      t c ≤ replay b (disposition past) c ∧
      replay b (disposition (past ++ edits)) c < t c := by
  rw [mask_cell, mask_cell, mixed_stream_hot_eq_cold, mixed_stream_hot_eq_cold]
  simp only [cold]
  by_cases h : t c ≤ replay b (disposition past) c <;>
    by_cases k : t c ≤ replay b (disposition (past ++ edits)) c <;>
    simp [h, k] <;> omega

/-! ## Integer scan

The serial oracle reads one signed increment at a time and may stop early.
The blocked implementation computes all zero-based local sums independently,
scans the block totals exclusively and broadcasts one carry per block.
Empty blocks and an incomplete final block are legal.
-/

def serial (s : Int) : List Int → List Int
  | [] => []
  | x :: xs => (s + x) :: serial (s + x) xs

def serialHit (t s : Int) : List Int → Option Nat
  | [] => none
  | x :: xs =>
    if t ≤ s + x then some 0 else (serialHit t (s+x) xs).map Nat.succ

def firstGE (t : Int) : List Int → Option Nat
  | [] => none
  | y :: ys => if t ≤ y then some 0 else (firstGE t ys).map Nat.succ

def exclusive (s : Int) : List Int → List Int
  | [] => []
  | x :: xs => s :: exclusive (s + x) xs

def shiftBlock (carry : Int) (lanes : List Int) : List Int :=
  lanes.map (fun v => carry + v)

def blocked (s : Int) (bs : List (List Int)) : List Int :=
  (List.zipWith shiftBlock (exclusive s (bs.map List.sum)) (bs.map (serial 0))).flatten

def blockedHit (t s : Int) (bs : List (List Int)) := firstGE t (blocked s bs)

theorem serial_length (s : Int) (xs : List Int) :
    (serial s xs).length = xs.length := by
  induction xs generalizing s <;> simp_all [serial]

theorem serial_append (s : Int) (xs ys : List Int) :
    serial s (xs ++ ys) = serial s xs ++ serial (s + xs.sum) ys := by
  induction xs generalizing s with
  | nil => simp [serial]
  | cons x xs ih => simp [serial, ih, Int.add_assoc]

theorem broadcast_exact (s a : Int) (xs : List Int) :
    shiftBlock s (serial a xs) = serial (s + a) xs := by
  unfold shiftBlock
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [serial, ih, Int.add_assoc]

theorem blocked_prefix_exact (s : Int) (bs : List (List Int)) :
    blocked s bs = serial s bs.flatten := by
  induction bs generalizing s with
  | nil => rfl
  | cons xs bs ih =>
    change shiftBlock s (serial 0 xs) ++ blocked (s + xs.sum) bs =
      serial s (xs ++ bs.flatten)
    rw [broadcast_exact, Int.add_zero, ih, serial_append]

theorem firstGE_serial (t s : Int) (xs : List Int) :
    firstGE t (serial s xs) = serialHit t s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [serial, firstGE, serialHit, ih]

/-- Full inclusive trace and zero-based first passage on any ordered tiling. -/
theorem segmented_scan_refines_serial (t s : Int) (bs : List (List Int)) :
    blocked s bs = serial s bs.flatten ∧
    blockedHit t s bs = serialHit t s bs.flatten := by
  refine ⟨blocked_prefix_exact s bs, ?_⟩
  rw [blockedHit, blocked_prefix_exact, firstGE_serial]

structure Segment where
  prior : Int
  threshold : Int
  blocks : List (List Int)

def scanSegment (r : Segment) :=
  (blocked r.prior r.blocks, blockedHit r.threshold r.prior r.blocks)

def serialSegment (r : Segment) :=
  (serial r.prior r.blocks.flatten, serialHit r.threshold r.prior r.blocks.flatten)

theorem batch_exact (rows : List Segment) :
    rows.map scanSegment = rows.map serialSegment := by
  have eq : scanSegment = serialSegment := by
    funext r
    obtain ⟨a, h⟩ := segmented_scan_refines_serial r.threshold r.prior r.blocks
    rw [scanSegment, serialSegment, a, h]
  rw [eq]

/-- Width is w+1. Each nonempty call consumes at least the head. -/
def tiles (w : Nat) : List Int → List (List Int)
  | [] => []
  | x :: xs => (x :: xs.take w) :: tiles w (xs.drop w)
termination_by xs => xs.length
decreasing_by simp; omega

theorem tiles_flatten (w : Nat) (xs : List Int) : (tiles w xs).flatten = xs := by
  induction xs using tiles.induct w with
  | case1 => rw [tiles]; rfl
  | case2 x xs ih =>
    rw [tiles, List.flatten_cons, ih, List.cons_append, List.take_append_drop]

theorem tiles_width (w : Nat) (xs : List Int) :
    ∀ ys ∈ tiles w xs, 0 < ys.length ∧ ys.length ≤ w+1 := by
  induction xs using tiles.induct w with
  | case1 => simp [tiles]
  | case2 x xs ih =>
    rw [tiles]
    intro ys hy
    rcases List.mem_cons.mp hy with rfl | tail
    · simp [Nat.min_le_left]
    · exact ih ys tail

theorem width_independent (t s : Int) (xs : List Int) (w : Nat) :
    blocked s (tiles w xs) = serial s xs ∧
      blockedHit t s (tiles w xs) = serialHit t s xs := by
  simpa only [tiles_flatten] using segmented_scan_refines_serial t s (tiles w xs)

/-! ## Least-index specification, including misses

The upper certificate is a crossing at i. The matching lower certificate
rules out each shorter nonempty prefix. Signs may change arbitrarily.
-/

def atLane (s : Int) (xs : List Int) (i : Nat) : Int :=
  s + (xs.take (i+1)).sum

def Earliest (len : Nat) (score : Nat → Int) (t : Int) (i : Nat) : Prop :=
  i < len ∧ t ≤ score i ∧ ∀ j, j < i → score j < t

theorem atLane_succ (s x : Int) (xs : List Int) (i : Nat) :
    atLane s (x :: xs) (i+1) = atLane (s+x) xs i := by
  simp [atLane, Int.add_assoc]

theorem earliest_succ (s t x : Int) (xs : List Int) (i : Nat) :
    Earliest (x :: xs).length (atLane s (x :: xs)) t (i+1) ↔
    s+x < t ∧ Earliest xs.length (atLane (s+x) xs) t i := by
  have h0 : atLane s (x :: xs) 0 = s + x := by simp [atLane]
  simp only [Earliest, List.length_cons, Nat.succ_lt_succ_iff, atLane_succ]
  constructor
  · rintro ⟨hi, h, before⟩
    exact ⟨h0 ▸ before 0 (by omega), hi, h, fun j hj =>
      (atLane_succ s x xs j) ▸ before (j+1) (by omega)⟩
  · rintro ⟨low, hi, h, before⟩
    refine ⟨hi, h, ?_⟩
    intro j hj
    cases j with
    | zero => rwa [h0]
    | succ j => rw [atLane_succ]; exact before j (by omega)

theorem serial_hit_iff (t s : Int) (xs : List Int) (i : Nat) :
    serialHit t s xs = some i ↔ Earliest xs.length (atLane s xs) t i := by
  induction xs generalizing s i with
  | nil => simp [serialHit, Earliest]
  | cons x xs ih =>
    cases i with
    | zero =>
      by_cases h : t ≤ s+x
      · simp [serialHit, Earliest, atLane, h]
      · rw [serialHit, ite_eq_right h]
        cases serialHit t (s+x) xs <;> simp [Earliest, atLane, h]
    | succ i =>
      rw [earliest_succ, serialHit]
      by_cases h : t ≤ s+x
      · simp [h, Int.not_lt.mpr h]
      · rw [ite_eq_right h, ← ih]
        have low : s+x < t := by omega
        cases serialHit t (s+x) xs <;> simp [low]

theorem serial_miss_iff (t s : Int) (xs : List Int) :
    serialHit t s xs = none ↔ ∀ j, j < xs.length → atLane s xs j < t := by
  induction xs generalizing s with
  | nil => simp [serialHit]
  | cons x xs ih =>
    have h0 : atLane s (x :: xs) 0 = s + x := by simp [atLane]
    rw [serialHit]
    constructor
    · intro hn j hj
      split at hn
      · contradiction
      · rename_i low
        cases j with
        | zero => rw [h0]; omega
        | succ j =>
          rw [atLane_succ]
          exact (ih (s+x)).mp (by simpa using hn) j (Nat.lt_of_succ_lt_succ hj)
    · intro low
      have a := low 0 (by simp)
      rw [h0] at a
      have rest := (ih (s+x)).mpr fun j hj => by
        rw [← atLane_succ]
        exact low (j+1) (Nat.succ_lt_succ hj)
      rw [ite_eq_right (by omega), rest]
      rfl

theorem first_crossing_index_exact (t s : Int) (bs : List (List Int)) (i : Nat) :
    blockedHit t s bs = some i ↔
    i < bs.flatten.length ∧ t ≤ s + (bs.flatten.take (i+1)).sum ∧
      ∀ j, j < i → s + (bs.flatten.take (j+1)).sum < t := by
  rw [(segmented_scan_refines_serial t s bs).2]
  exact serial_hit_iff t s bs.flatten i

theorem no_crossing_exact (t s : Int) (bs : List (List Int)) :
    blockedHit t s bs = none ↔
      ∀ j, j < bs.flatten.length → s + (bs.flatten.take (j+1)).sum < t := by
  rw [(segmented_scan_refines_serial t s bs).2]
  exact serial_miss_iff t s bs.flatten

/-! ## From provenance events to batched lanes

The host resolves the per-ticket effects in order. It keeps zeroes for
retries and for tickets cut before posting, so ranks remain event indices.
-/

def changes (b : Book n m) (c : Fin m) (s : Ledger n m) : List (Event n) → List Int
  | [] => []
  | e :: es => delta b s e c :: changes b c (step b s e) es

theorem changes_length (b : Book n m) (c : Fin m) (s : Ledger n m) (es : List (Event n)) :
    (changes b c s es).length = es.length := by
  induction es generalizing s <;> simp_all [changes]

theorem changes_take (b : Book n m) (c : Fin m) (s : Ledger n m)
    (es : List (Event n)) (k : Nat) :
    s.total c + ((changes b c s es).take k).sum =
      ((es.take k).foldl (step b) s).total c := by
  induction es generalizing s k with
  | nil => simp [changes]
  | cons e es ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [changes, List.take_succ_cons, List.sum_cons, ← Int.add_assoc,
        List.take_succ_cons, List.foldl_cons]
      exact ih (step b s e) k

theorem prefix_replay (b : Book n m) (c : Fin m) (es : List (Event n)) (i : Nat) :
    atLane 0 (changes b c empty es) i = (cold b (es.take (i+1))).total c := by
  rw [← mixed_stream_hot_eq_cold]
  exact changes_take b c empty es (i+1)

/-- End to end. The first device lane is characterized by independent
survivor replay at every relevant event prefix, for any positive width. -/
theorem mixed_first_exact (b : Book n m) (c : Fin m) (es : List (Event n))
    (t : Int) (w i : Nat) :
    blockedHit t 0 (tiles w (changes b c empty es)) = some i ↔
      Earliest es.length (fun j => (cold b (es.take (j+1))).total c) t i := by
  rw [(width_independent t 0 _ w).2, serial_hit_iff, changes_length,
      funext (prefix_replay b c es)]

theorem mixed_miss_exact (b : Book n m) (c : Fin m) (es : List (Event n))
    (t : Int) (w : Nat) :
    blockedHit t 0 (tiles w (changes b c empty es)) = none ↔
      ∀ j, j < es.length → (cold b (es.take (j+1))).total c < t := by
  rw [(width_independent t 0 _ w).2, serial_miss_iff, changes_length,
      funext (prefix_replay b c es)]

/-! ## Fixed-width refinement

Local prefix and reduction additions are Int32. Carries and broadcasts
use Int64, widening each signed local value before adding. The absolute
mass certificate works for either sign and any cancellation pattern.
-/

def mass : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + mass xs

theorem mass_append (xs ys : List Int) :
    mass (xs ++ ys) = mass xs + mass ys := by
  induction xs <;> simp_all [mass, Nat.add_assoc]

theorem sum_abs_le (xs : List Int) : xs.sum.natAbs ≤ mass xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    exact Nat.le_trans (Int.natAbs_add_le x xs.sum) (Nat.add_le_add_left ih _)

theorem lane_abs_le (s : Int) (xs : List Int) :
    ∀ y ∈ serial s xs, y.natAbs ≤ s.natAbs + mass xs := by
  induction xs generalizing s with
  | nil => simp [serial]
  | cons x xs ih =>
    intro y hy
    have bound := Int.natAbs_add_le s x
    rw [mass]
    rcases List.mem_cons.mp hy with rfl | tail
    · omega
    · have := ih (s+x) y tail
      omega

private theorem signed_range {a : Int} {limit : Nat} (h : a.natAbs < limit) :
    -(limit : Int) ≤ a ∧ a < (limit : Int) := by omega

theorem signed32_exact (a : Int) (h : a.natAbs < 2^31) : (Int32.ofInt a).toInt = a :=
  Int32.toInt_ofInt_of_le (signed_range h).1 (signed_range h).2

theorem signed64_exact (a : Int) (h : a.natAbs < 2^63) : (Int64.ofInt a).toInt = a :=
  Int64.toInt_ofInt_of_le (signed_range h).1 (signed_range h).2

def lanes32 (a : Int32) : List Int → List Int32
  | [] => []
  | x :: xs =>
    let next := a + Int32.ofInt x
    next :: lanes32 next xs

def sum32 (xs : List Int) := (xs.map Int32.ofInt).sum

def offsets64 (s : Int64) : List (List Int) → List Int64
  | [] => []
  | xs :: bs => s :: offsets64 (s + Int64.ofInt (sum32 xs).toInt) bs

def broadcast64 (s : Int64) (vs : List Int32) : List Int :=
  vs.map fun x => (s + Int64.ofInt x.toInt).toInt

def machine (s : Int) (bs : List (List Int)) : List Int :=
  (List.zipWith broadcast64 (offsets64 (Int64.ofInt s) bs) (bs.map (lanes32 0))).flatten

def machineHit (t s : Int) (bs : List (List Int)) :=
  firstGE (Int64.ofInt t).toInt (machine s bs)

theorem lanes32_cast (a : Int) (xs : List Int) :
    lanes32 (Int32.ofInt a) xs = (serial a xs).map Int32.ofInt := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [lanes32, serial, List.map_cons, ← Int32.ofInt_add, ih]

theorem sum32_exact (xs : List Int) (h : mass xs < 2^31) :
    (sum32 xs).toInt = xs.sum := by
  have eq : sum32 xs = Int32.ofInt xs.sum := by
    unfold sum32
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, Int32.ofInt_add]
  rw [eq]
  exact signed32_exact _ (Nat.lt_of_le_of_lt (sum_abs_le _) h)

private theorem budget_split (a b c cap : Nat) (h : a + (b+c) < cap) :
    a+b < cap ∧ a+b+c < cap := by omega

theorem broadcast64_exact (s : Int) (xs : List Int)
    (tile : mass xs < 2^31) (wide : s.natAbs + mass xs < 2^63) :
    broadcast64 (Int64.ofInt s) (lanes32 0 xs) = shiftBlock s (serial 0 xs) := by
  change broadcast64 (Int64.ofInt s) (lanes32 (Int32.ofInt 0) xs) = _
  rw [lanes32_cast, broadcast64, List.map_map, shiftBlock]
  apply List.map_congr_left
  intro v hv
  have hv' : v.natAbs ≤ mass xs := by simpa using lane_abs_le 0 xs v hv
  have hv32 := signed32_exact v (Nat.lt_of_le_of_lt hv' tile)
  have hv64 := Nat.lt_of_le_of_lt (Nat.le_trans (Int.natAbs_add_le s v)
    (Nat.add_le_add_left hv' s.natAbs)) wide
  simp only [Function.comp_apply, hv32, ← Int64.ofInt_add, signed64_exact _ hv64]

theorem machine_exact (s : Int) (bs : List (List Int))
    (tilesFit : ∀ xs ∈ bs, mass xs < 2^31)
    (wide : s.natAbs + mass bs.flatten < 2^63) :
    machine s bs = blocked s bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons xs bs ih =>
    have small := tilesFit xs (by simp)
    rw [List.flatten_cons, mass_append] at wide
    obtain ⟨headFit, allFit⟩ := budget_split _ _ _ _ wide
    have tailFit := Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.le_trans (Int.natAbs_add_le s xs.sum)
        (Nat.add_le_add_left (sum_abs_le xs) s.natAbs)) (mass bs.flatten)) allFit
    have next := ih (s + xs.sum) (fun ys hy => tilesFit ys (by simp [hy])) tailFit
    simp only [machine, List.map_cons, offsets64, List.zipWith_cons_cons, List.flatten_cons,
      sum32_exact xs small, ← Int64.ofInt_add, broadcast64_exact s xs small headFit]
    exact congrArg (shiftBlock s (serial 0 xs) ++ ·) next

theorem fixed_width_refines_serial (t s : Int) (bs : List (List Int))
    (tilesFit : ∀ xs ∈ bs, mass xs < 2^31)
    (wide : s.natAbs + mass bs.flatten < 2^63)
    (thresholdFit : -2^63 ≤ t ∧ t < 2^63) :
    machine s bs = serial s bs.flatten ∧ machineHit t s bs = serialHit t s bs.flatten := by
  rw [machineHit, Int64.toInt_ofInt_of_le thresholdFit.1 thresholdFit.2,
    machine_exact s bs tilesFit wide, blocked_prefix_exact, firstGE_serial]
  exact ⟨rfl, rfl⟩

def deviceSegment (r : Segment) :=
  (machine r.prior r.blocks, machineHit r.threshold r.prior r.blocks)

def Fits (r : Segment) : Prop :=
  (∀ xs ∈ r.blocks, mass xs < 2^31) ∧
  r.prior.natAbs + mass r.blocks.flatten < 2^63 ∧
  -2^63 ≤ r.threshold ∧ r.threshold < 2^63

/-- A ragged batch can mix lengths, initial balances and cutoffs. -/
theorem fixed_batch_exact (rows : List Segment) (h : ∀ r ∈ rows, Fits r) :
    rows.map deviceSegment = rows.map serialSegment := by
  apply List.map_congr_left
  intro r hr
  obtain ⟨localFit, wide, thresholdFit⟩ := h r hr
  obtain ⟨p, q⟩ := fixed_width_refines_serial _ _ _ localFit wide thresholdFit
  rw [deviceSegment, serialSegment, p, q]

/-- The fixed-width kernel can consume resolved changes directly.
Both the successful index and absence of a hit are observable. -/
theorem mixed_machine_exact (b : Book n m) (c : Fin m) (es : List (Event n))
    (t : Int) (w : Nat)
    (small : ∀ xs ∈ tiles w (changes b c empty es), mass xs < 2^31)
    (wide : mass (changes b c empty es) < 2^63)
    (fit : -2^63 ≤ t ∧ t < 2^63) :
    let result := machineHit t 0 (tiles w (changes b c empty es))
    let score := fun j => (cold b (es.take (j+1))).total c
    (∀ i, result = some i ↔ Earliest es.length score t i) ∧
      (result = none ↔ ∀ j, j < es.length → score j < t) := by
  have hw : (0 : Int).natAbs + mass (tiles w (changes b c empty es)).flatten < 2^63 := by
    simpa only [tiles_flatten, Int.natAbs_zero, Nat.zero_add] using wide
  have eq := (fixed_width_refines_serial t 0 _ small hw fit).2.trans
    (segmented_scan_refines_serial t 0 _).2.symm
  dsimp only
  rw [eq]
  exact ⟨mixed_first_exact b c es t w, mixed_miss_exact b c es t w⟩

/-! ## Concrete executions and failed relaxations -/

def fixture : Book 4 3 := fun i c =>
  match i.val, c.val with
  | 0, 0 => 6 | 0, 1 => -2 | 0, _ => 4
  | 1, 0 => -3 | 1, 1 => 7 | 1, _ => -1
  | 2, 0 => 5 | 2, 1 => -4 | 2, _ => 8
  | _, 0 => 9 | _, 1 => 8 | _, _ => -8

def trial : List (Event 4) :=
  [.ingest 0, .ingest 1, .excise 0, .ingest 0, .excise 3, .ingest 2]

def levels (c : Fin 3) : Int := if c = 0 then 5 else if c = 1 then 4 else 7

theorem interleaving_witness :
    let r := hot fixture trial
    (List.finRange 4).map r.mark = [.dead, .live, .live, .dead] ∧
    (List.finRange 3).map r.total = [2,3,7] ∧
    mask levels r = [0,0,1] ∧
    mask levels (hot fixture (trial.take 1)) = [1,0,0] ∧
    (List.finRange 3).map (cold fixture trial.reverse).total = [2,3,7] ∧
    (List.finRange 3).map (hot fixture
      (trial ++ [.ingest 3, .excise 0, .ingest 2])).total = [2,3,7] := by decide

/-- Literal cross-language test vector, including two negative signed cells,
two tombstones, the separator and the current threshold mask. -/
theorem wire_witness :
    wire fixture levels (hot fixture trial) =
      [77,51,48,1,4,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,
       5,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,
       2,0,0,0,0,0,0,0,0,
       1,1,0,0,0,0,0,0,0,253,255,255,255,255,255,255,255,7,0,0,0,0,0,0,0,255,255,255,255,255,255,255,255,
       1,2,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,252,255,255,255,255,255,255,255,8,0,0,0,0,0,0,0,
       2,3,0,0,0,0,0,0,0,0,
       2,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,1] := by decide

theorem interleaved_scan_witness :
    changes fixture 0 empty trial = [6,-3,-6,0,0,5] ∧
    changes fixture 1 empty trial = [-2,7,2,0,0,-4] ∧
    changes fixture 2 empty trial = [4,-1,-4,0,0,8] ∧
    machineHit 5 0 (tiles 1 (changes fixture 0 empty trial)) = some 0 ∧
    machineHit 4 0 (tiles 1 (changes fixture 1 empty trial)) = some 1 ∧
    machineHit 7 0 (tiles 1 (changes fixture 2 empty trial)) = some 5 := by
  have h₀ : changes fixture 0 empty trial = [6,-3,-6,0,0,5] := by decide
  have h₁ : changes fixture 1 empty trial = [-2,7,2,0,0,-4] := by decide
  have h₂ : changes fixture 2 empty trial = [4,-1,-4,0,0,8] := by decide
  rw [h₀, h₁, h₂]
  simp only [tiles, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  decide

theorem signed_scan_witness :
    let bs : List (List Int) := [[3,-4],[],[5,2,-9],[8]]
    machine (-2) bs = [1,-3,2,4,-5,3] ∧
    machineHit 4 (-2) bs = some 3 ∧ serialHit 4 (-2) bs.flatten = some 3 ∧
    machineHit 5 (-2) bs = none := by decide

/-- Discarding a cut when the ticket is absent destroys commutation. -/
def forgetful (s : Mark) : Event 4 → Mark
  | .excise _ => if s = .live then .dead else s
  | .ingest i => transition (.ingest i : Event 4) s

theorem tombstone_obstruction :
    let a : List (Event 4) := [.excise 0, .ingest 0]
    a.foldl forgetful .fresh = .live ∧ a.reverse.foldl forgetful .fresh = .dead ∧
    (hot fixture a).mark 0 = .dead ∧ (hot fixture a.reverse).mark 0 = .dead := by decide

/-- A permuted stream can end at the same total and lose its only crossing. -/
theorem order_obstruction :
    let a : List Int := [1,1,-1]
    a.sum = a.reverse.sum ∧ a.sum < 2 ∧
    serialHit 2 0 a = some 1 ∧ serialHit 2 0 a.reverse = none := by decide

theorem carry_obstruction :
    let bs : List (List Int) := [[3],[2,-6]]
    blockedHit 5 0 bs = some 1 ∧ firstGE 5 (bs.map (serial 0)).flatten = none := by decide

/-- Same mathematical increments, distinct tilings. Only the wide join
preserves the crossing beyond the largest signed 32-bit lane. -/
theorem overflow_obstruction :
    let x : Int := 2147483647
    serialHit (x+1) 0 [x,1] = some 1 ∧
    machineHit (x+1) 0 [[x,1]] = none ∧
    machineHit (x+1) 0 [[x],[1]] = some 1 := by decide

end Jubilee.V7M30

#print axioms Jubilee.V7M30.survivor_iff
#print axioms Jubilee.V7M30.disposition_snoc
#print axioms Jubilee.V7M30.credit_transition
#print axioms Jubilee.V7M30.replay_snoc
#print axioms Jubilee.V7M30.cold_step
#print axioms Jubilee.V7M30.resume_replay
#print axioms Jubilee.V7M30.cold_empty
#print axioms Jubilee.V7M30.mixed_stream_hot_eq_cold
#print axioms Jubilee.V7M30.evidence_ledger_perm_invariant
#print axioms Jubilee.V7M30.sticky_excision
#print axioms Jubilee.V7M30.canonical_bytes
#print axioms Jubilee.V7M30.canonical_digest
#print axioms Jubilee.V7M30.mask_cell
#print axioms Jubilee.V7M30.withdrawal_iff
#print axioms Jubilee.V7M30.serial_length
#print axioms Jubilee.V7M30.serial_append
#print axioms Jubilee.V7M30.broadcast_exact
#print axioms Jubilee.V7M30.blocked_prefix_exact
#print axioms Jubilee.V7M30.firstGE_serial
#print axioms Jubilee.V7M30.segmented_scan_refines_serial
#print axioms Jubilee.V7M30.batch_exact
#print axioms Jubilee.V7M30.tiles_flatten
#print axioms Jubilee.V7M30.tiles_width
#print axioms Jubilee.V7M30.width_independent
#print axioms Jubilee.V7M30.atLane_succ
#print axioms Jubilee.V7M30.earliest_succ
#print axioms Jubilee.V7M30.serial_hit_iff
#print axioms Jubilee.V7M30.serial_miss_iff
#print axioms Jubilee.V7M30.first_crossing_index_exact
#print axioms Jubilee.V7M30.no_crossing_exact
#print axioms Jubilee.V7M30.changes_length
#print axioms Jubilee.V7M30.changes_take
#print axioms Jubilee.V7M30.prefix_replay
#print axioms Jubilee.V7M30.mixed_first_exact
#print axioms Jubilee.V7M30.mixed_miss_exact
#print axioms Jubilee.V7M30.mass_append
#print axioms Jubilee.V7M30.sum_abs_le
#print axioms Jubilee.V7M30.lane_abs_le
#print axioms Jubilee.V7M30.signed32_exact
#print axioms Jubilee.V7M30.signed64_exact
#print axioms Jubilee.V7M30.lanes32_cast
#print axioms Jubilee.V7M30.sum32_exact
#print axioms Jubilee.V7M30.broadcast64_exact
#print axioms Jubilee.V7M30.machine_exact
#print axioms Jubilee.V7M30.fixed_width_refines_serial
#print axioms Jubilee.V7M30.fixed_batch_exact
#print axioms Jubilee.V7M30.mixed_machine_exact
#print axioms Jubilee.V7M30.interleaving_witness
#print axioms Jubilee.V7M30.wire_witness
#print axioms Jubilee.V7M30.interleaved_scan_witness
#print axioms Jubilee.V7M30.signed_scan_witness
#print axioms Jubilee.V7M30.tombstone_obstruction
#print axioms Jubilee.V7M30.order_obstruction
#print axioms Jubilee.V7M30.carry_obstruction
#print axioms Jubilee.V7M30.overflow_obstruction