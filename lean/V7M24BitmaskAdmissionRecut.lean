import Init

/-!
# V7-M24 · Packed admission and pinned recutting

Each immutable ID occupies a permanent lane. A log contains delivery events,
never competing payloads. Freeze the query and the resolved row-local inputs
across an excision. Epoch changes invalidate conversations, not row scores.
-/

set_option autoImplicit false
namespace V7M24

structure Pin where
  context : Nat
  valid : Nat
  known : Nat
  epoch : Nat
  deriving DecidableEq

def Pin.bump (p : Pin) : Pin := { p with epoch := p.epoch + 1 }

/-- Axis-frame sufficient statistics. offSq is a sum of Q24 squares.
    tangent, radiusSq and threshold are Q32. inScope includes the categorical
    match for this query. The applicability interval is half open. -/
structure Row where
  safe : Bool
  inScope : Bool
  first : Nat
  past : Nat
  seen : Nat
  offSq : Nat
  tangent : Nat
  radiusSq : Nat
  threshold : Nat

abbrev Bank := Nat → Row

def hinge (r : Row) := 256 * r.offSq + (r.tangent - r.radiusSq)

def high (s : Nat) := s + (max 4294967296 s + 430 + 99999) / 100000

/-- Denominator-cleared specification only. Never multiply this out on device. -/
def Padded (s t : Nat) : Prop :=
  1000000000000 * s + 10000000 * max 4294967296 s + 4294967296 ≤ 1000000000000 * t

instance (s t : Nat) : Decidable (Padded s t) := by unfold Padded; infer_instance

theorem ceiling_pad (s a t : Nat) :
    s + (a + 430 + 99999) / 100000 ≤ t ↔
      1000000000000 * s + 10000000 * a + 4294967296 ≤ 1000000000000 * t := by
  omega

theorem high_iff_padded (s t : Nat) : high s ≤ t ↔ Padded s t :=
  ceiling_pad s (max 4294967296 s) t

/-- Upper and lower boundaries coincide at a single integer tick. -/
theorem least_threshold (s : Nat) :
    Padded s (high s) ∧ ∀ t, Padded s t → high s ≤ t :=
  ⟨(high_iff_padded _ _).mp (Nat.le_refl _), fun _ => (high_iff_padded _ _).mpr⟩

theorem sum_bound (xs : List Nat) (m : Nat) (h : ∀ x ∈ xs, x ≤ m) :
    xs.sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (h x (by simp))

/-- At most 4096 residual and 32 tangent terms. Each squared Q12
    difference is at most 268435456, each Q8 weight at most 4096. -/
theorem axis_bounds (r : Row) (off tan : List Nat)
    (ho : off.length ≤ 4096) (ht : tan.length ≤ 32)
    (so : r.offSq = off.sum) (st : r.tangent = tan.sum)
    (bo : ∀ x ∈ off, x ≤ 268435456) (bt : ∀ x ∈ tan, x ≤ 4096 * 268435456) :
    hinge r ≤ 316659348799488 ∧
    max 4294967296 (hinge r) + 430 + 99999 < 9223372036854775808 ∧
    high (hinge r) < 9223372036854775808 := by
  have a := sum_bound off _ bo
  have b := sum_bound tan _ bt
  unfold high hinge
  omega

def eligible (p : Pin) (r : Row) : Bool :=
  r.safe && r.inScope && decide (r.first ≤ p.valid) && decide (p.valid < r.past) &&
    decide (r.seen ≤ p.known)

inductive Event where
  | put (i : Nat)
  | erase (i : Nat)
  deriving DecidableEq

abbrev Log := List Event

def live (l : Log) (i : Nat) : Bool := decide (.put i ∈ l ∧ .erase i ∉ l)

def flags (p : Pin) (b : Bank) (l : Log) (i : Nat) : Bool :=
  live l i && eligible p (b i) && decide (high (hinge (b i)) ≤ (b i).threshold)

/-- Independent scalar oracle, using the rational inequality. -/
def admitSkill (k : Nat) (p : Pin) (b : Bank) (l : Log) : List Nat :=
  (List.range k).filter fun i =>
    live l i && eligible p (b i) && decide (Padded (hinge (b i)) (b i).threshold)

/-! ## Little-endian 32-lane ballots -/

def ballot (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => ballot f n ||| (if f n then 2^n else 0)

theorem ballot_bit (f : Nat → Bool) (n j : Nat) :
    (ballot f n).testBit j = (decide (j < n) && f j) := by
  induction n with
  | zero => simp [ballot]
  | succ n ih =>
    rw [ballot, Nat.testBit_or, ih]
    rcases Nat.lt_trichotomy j n with h | h | h
    · have e := Nat.ne_of_gt h
      cases f n <;> simp [h, Nat.lt_succ_of_lt h, e]
    · subst j
      cases f n <;> simp
    · have e := Nat.ne_of_lt h
      cases f n <;> simp [Nat.not_lt.mpr (Nat.le_of_lt h), Nat.not_lt.mpr h,
        e]

def nwords (k : Nat) := (k + 31) / 32

def block (k : Nat) (f : Nat → Bool) (w : Nat) :=
  ballot (fun j => decide (w * 32 + j < k) && f (w * 32 + j)) 32

def pack (k : Nat) (f : Nat → Bool) : List Nat :=
  (List.range (nwords k)).map (block k f)

def lane (ws : List Nat) (i : Nat) : Bool :=
  (ws[i / 32]?.getD 0).testBit (i % 32)

def compact (k : Nat) (ws : List Nat) := (List.range k).filter (lane ws)

def packed (k : Nat) (p : Pin) (b : Bank) (l : Log) := pack k (flags p b l)

theorem pack_length (k : Nat) (f : Nat → Bool) :
    (pack k f).length = nwords k := by simp [pack]

theorem block_fits (k : Nat) (f : Nat → Bool) (w : Nat) :
    block k f w < 2^32 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  simp [block, ballot_bit, Nat.not_lt.mpr hj]

theorem tail_zero (k : Nat) (f : Nat → Bool) (w j : Nat) (h : k ≤ w * 32 + j) :
    (block k f w).testBit j = false := by
  simp [block, ballot_bit, Nat.not_lt.mpr h]

theorem lane_pack (k : Nat) (f : Nat → Bool) (i : Nat) :
    lane (pack k f) i = (decide (i < k) && f i) := by
  unfold lane pack
  rw [List.getElem?_map]
  by_cases h : i / 32 < nwords k
  · rw [List.getElem?_range h]
    have a : i / 32 * 32 + i % 32 = i := by omega
    simp [block, ballot_bit, a, Nat.mod_lt i (by decide : 0 < 32)]
  · have a : ¬ i < k := by unfold nwords at h; omega
    rw [List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_gt h)]
    simp [a]

theorem packed_flags_iff_padded_hinge (k : Nat) (p : Pin) (b : Bank) (l : Log) (i : Nat) :
    lane (packed k p b l) i = true ↔
      i < k ∧ .put i ∈ l ∧ .erase i ∉ l ∧ (b i).safe = true ∧
      (b i).inScope = true ∧ (b i).first ≤ p.valid ∧ p.valid < (b i).past ∧
      (b i).seen ≤ p.known ∧ Padded (hinge (b i)) (b i).threshold := by
  simp [packed, lane_pack, flags, live, eligible, high_iff_padded, and_assoc]

theorem packed_bitmask_eq_list_admit (k : Nat) (p : Pin) (b : Bank) (l : Log) :
    compact k (packed k p b l) = admitSkill k p b l := by
  apply List.filter_congr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp [packed, lane_pack, List.mem_range.mp hi, flags, high_iff_padded]

theorem compact_unique (k : Nat) (ws : List Nat) : (compact k ws).Nodup :=
  List.nodup_range.filter _

/-- Stable compaction. Each block begins at the number of prior one-bits. -/
theorem scan_scatter (xs ys : List Nat) (ws : List Nat) (j : Nat) :
    let front := xs.filter (lane ws)
    let back := ys.filter (lane ws)
    ((xs ++ ys).filter (lane ws))[front.length + j]? = back[j]? := by
  simp [List.getElem?_append_right]

def maskAnd (a b : List Nat) := List.zipWith (fun x y => x &&& y) a b

theorem pack_and (k : Nat) (f g : Nat → Bool) :
    maskAnd (pack k f) (pack k g) = pack k (fun i => f i && g i) := by
  unfold maskAnd pack
  rw [List.zipWith_map, List.zipWith_self]
  apply List.map_inj_left.mpr
  intro w _
  apply Nat.eq_of_testBit_eq
  intro j
  simp [block, ballot_bit, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

theorem exact_word_budget (k w : Nat) : nwords k ≤ w ↔ k ≤ 32 * w := by
  unfold nwords
  omega

/-! ## Two implementations of excision -/

def keep (z : List Nat) (i : Nat) := decide (i ∉ z)

def survivors (l : Log) (z : List Nat) : Log :=
  l.filter fun e => match e with
    | .put i => decide (.erase i ∉ l ∧ i ∉ z)
    | .erase _ => false

def clear (k : Nat) (ws z : List Nat) := maskAnd ws (pack k (keep z))

theorem survivor_live (l : Log) (z : List Nat) (i : Nat) :
    live (survivors l z) i = (live l i && keep z i) := by
  apply Bool.eq_iff_iff.mpr
  simp [survivors, live, keep, and_assoc]

theorem packed_hot_eq_cold (k : Nat) (p : Pin) (b : Bank) (l : Log) (z : List Nat) :
    clear k (packed k p b l) z = packed k p.bump b (survivors l z) := by
  unfold clear packed
  rw [pack_and]
  apply congrArg (pack k)
  funext i
  apply Bool.eq_iff_iff.mpr
  have ep : eligible p.bump (b i) = eligible p (b i) := rfl
  simp [flags, survivor_live, ep, and_left_comm, and_comm]

theorem clear_twice (k : Nat) (f : Nat → Bool) (a z : List Nat) :
    clear k (clear k (pack k f) a) z = clear k (pack k f) (a ++ z) := by
  simp only [clear, pack_and]
  apply congrArg (pack k)
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [keep, and_assoc]

theorem sticky_erase (k : Nat) (p : Pin) (b : Bank) (l later : Log) (i : Nat)
    (h : Event.erase i ∈ l) :
    lane (packed k p b (l ++ later)) i = false := by
  simp [packed, lane_pack, flags, live, h]

theorem packed_perm (k : Nat) (p : Pin) (b : Bank) {l l' : Log} (h : l.Perm l') :
    packed k p b l = packed k p b l' := by
  unfold packed
  apply congrArg (pack k)
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [flags, live, h.mem_iff]

theorem clear_perm (k : Nat) (ws : List Nat) {z z' : List Nat} (hz : z.Perm z') :
    clear k ws z = clear k ws z' := by
  have e : keep z = keep z' := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [keep, hz.mem_iff]
  unfold clear
  rw [e]

/-! ## Replay with fresh questions

The first cell is the distinguished null. Ask membership in the live right half.
The responder sees the actual IDs in that half, never a position in an old trace.
-/

structure Step where
  question : List Nat
  reply : Bool
  deriving DecidableEq

structure Run where
  trace : List Step
  pick : Option Nat
  deriving DecidableEq

abbrev Answer := List Nat → Bool
abbrev Cells := List (Option Nat)

def splitAtHalf (xs : Cells) := xs.length / 2

def play (answer : Answer) : Nat → Cells → Run
  | 0, xs => ⟨[], xs.head?.join⟩
  | d+1, xs =>
    if xs.length ≤ 1 then ⟨[], xs.head?.join⟩ else
    let mid := splitAtHalf xs
    let right := xs.drop mid
    let q := right.filterMap id
    let bit := answer q
    let rest := play answer d (if bit then right else xs.take mid)
    ⟨⟨q, bit⟩ :: rest.trace, rest.pick⟩

def depth (m : Nat) := if m = 0 then 0 else m.log2 + 1

def replay (ids : List Nat) (answer : Answer) :=
  play answer (depth ids.length) (none :: ids.map some)

theorem depth_capacity (m : Nat) : m + 1 ≤ 2 ^ depth m := by
  unfold depth
  split
  · subst m; decide
  · exact Nat.lt_log2_self

theorem play_cost (answer : Answer) (d : Nat) (xs : Cells) :
    (play answer d xs).trace.length ≤ d := by
  induction d generalizing xs with
  | zero => simp [play]
  | succ d ih =>
    rw [play]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

theorem play_member (answer : Answer) (d : Nat) (xs : Cells) (i : Nat)
    (h : (play answer d xs).pick = some i) : some i ∈ xs := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      change x = some i at h
      exact List.mem_cons.mpr (Or.inl h.symm)
  | succ d ih =>
    rw [play] at h
    split at h
    · cases xs with
      | nil => contradiction
      | cons x xs =>
        change x = some i at h
        exact List.mem_cons.mpr (Or.inl h.symm)
    · simp only at h
      split at h
      · exact List.mem_of_mem_drop (ih _ h)
      · exact List.mem_of_mem_take (ih _ h)

def memberAnswer (i : Nat) : Answer := fun q => q.contains i

theorem play_truth (i d : Nat) (xs : Cells) (cap : xs.length ≤ 2^d)
    (h : some i ∈ xs) : (play (memberAnswer i) d xs).pick = some i := by
  have leaf (xs : Cells) (h : some i ∈ xs) (e : xs.length ≤ 1) : xs.head?.join = some i := by
    cases xs with
    | nil => contradiction
    | cons x ys =>
      have he : ys = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at e; omega)
      subst ys
      simp at h
      rw [← h]
      rfl
  induction d generalizing xs with
  | zero => exact leaf xs h (by simpa using cap)
  | succ d ih =>
    rw [play]
    split
    · exact leaf xs h (by assumption)
    · simp only
      rw [Nat.pow_succ] at cap
      split
      · rename_i hyes
        simp [memberAnswer] at hyes
        apply ih
        · simp only [List.length_drop, splitAtHalf]; omega
        · exact hyes
      · rename_i hno
        simp [memberAnswer] at hno
        have either : some i ∈ xs.take (splitAtHalf xs) ∨ some i ∈ xs.drop (splitAtHalf xs) := by
          rw [← List.mem_append, List.take_append_drop]; exact h
        apply ih
        · simp only [List.length_take, splitAtHalf]; omega
        · exact either.resolve_right hno

theorem replay_truth (ids : List Nat) (i : Nat) (h : i ∈ ids) :
    (replay ids (memberAnswer i)).pick = some i := by
  apply play_truth
  · simpa using depth_capacity ids.length
  · simp [h]

theorem play_null (d : Nat) (xs : Cells) :
    (play (fun _ => false) d (none :: xs)).pick = none := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    rw [play]
    split
    · rfl
    · rename_i h
      have e : 0 < splitAtHalf (none :: xs) := by
        unfold splitAtHalf; omega
      cases a : splitAtHalf (none :: xs) with
      | zero => omega
      | succ m => exact ih (xs.take m)

/-! ## Byte projection

The mask is fixed-width little endian. Arbitrary natural metadata uses
unsigned base-128 with continuation bits, so no field is silently truncated.
-/

abbrev Bytes := List UInt8

def le : Nat → Nat → Bytes
  | 0, _ => []
  | d+1, n => UInt8.ofNat n :: le d (n / 256)

def readLE : Bytes → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * readLE xs

theorem le_length (d n : Nat) : (le d n).length = d := by
  induction d generalizing n <;> simp [le, *]

theorem le_roundtrip (d n : Nat) (h : n < 256^d) : readLE (le d n) = n := by
  induction d generalizing n with
  | zero =>
    rw [Nat.pow_zero] at h
    change 0 = n
    omega
  | succ d ih =>
    rw [Nat.pow_succ] at h
    have e : n / 256 < 256^d := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    rw [le, readLE, ih _ e, UInt8.toNat_ofNat']
    exact Nat.mod_add_div n 256

def maskBytes (ws : List Nat) : Bytes := ws.flatMap (le 4)

def unpack : Nat → Bytes → List Nat
  | 0, _ => []
  | n+1, bs => readLE (bs.take 4) :: unpack n (bs.drop 4)

theorem mask_size (ws : List Nat) : (maskBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (le 4 x ++ maskBytes xs).length = _
    rw [List.length_append, le_length, ih, List.length_cons]
    omega

theorem mask_roundtrip (ws : List Nat) (h : ∀ w ∈ ws, w < 2^32) :
    unpack ws.length (maskBytes ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have a : readLE (le 4 w) = w := le_roundtrip 4 w (h w (by simp))
    have t : (le 4 w ++ maskBytes ws).take 4 = le 4 w := by
      simpa only [le_length] using @List.take_left UInt8 (le 4 w) (maskBytes ws)
    have u : (le 4 w ++ maskBytes ws).drop 4 = maskBytes ws := by
      simpa only [le_length] using @List.drop_left UInt8 (le 4 w) (maskBytes ws)
    change unpack (ws.length + 1) (le 4 w ++ maskBytes ws) = _
    rw [unpack, t, u, a, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem wire_to_list (k : Nat) (p : Pin) (b : Bank) (l : Log) :
    compact k (unpack (nwords k) (maskBytes (packed k p b l))) = admitSkill k p b l := by
  have h : ∀ w ∈ packed k p b l, w < 2^32 := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
    exact block_fits _ _ _
  have e := mask_roundtrip _ h
  rw [show (packed k p b l).length = nwords k from pack_length _ _] at e
  rw [e, packed_bitmask_eq_list_admit]

def varNat (n : Nat) : Bytes :=
  if n < 128 then [UInt8.ofNat n]
  else UInt8.ofNat (128 + n % 128) :: varNat (n / 128)
termination_by n
decreasing_by omega

def vectorBytes (ids : List Nat) := varNat ids.length ++ ids.flatMap varNat

def stepBytes (s : Step) : Bytes := vectorBytes s.question ++ [if s.reply then 1 else 0]

def runBytes (r : Run) : Bytes :=
  varNat r.trace.length ++ r.trace.flatMap stepBytes ++
    match r.pick with
    | none => [0]
    | some i => 1 :: varNat i

structure Session where
  pin : Pin
  words : List Nat
  history : List Step
  deriving DecidableEq

def recut (k : Nat) (s : Session) (z : List Nat) : Session :=
  ⟨s.pin.bump, clear k s.words z, []⟩

def cold (k : Nat) (p : Pin) (b : Bank) (l : Log) (z : List Nat) : Session :=
  ⟨p.bump, packed k p.bump b (survivors l z), []⟩

def serving (k : Nat) (s : Session) (a : Answer) : Bytes :=
  let ids := compact k s.words
  [77, 50, 52, 1] ++ varNat s.pin.context ++ varNat s.pin.valid ++
    varNat s.pin.known ++ varNat s.pin.epoch ++ varNat k ++ maskBytes s.words ++
    vectorBytes ids ++ runBytes (replay ids a)

theorem recut_eq_cold (k : Nat) (p : Pin) (b : Bank) (l : Log) (z : List Nat)
    (past : List Step) :
    recut k ⟨p, packed k p b l, past⟩ z = cold k p b l z := by
  simp [recut, cold, packed_hot_eq_cold]

theorem recut_no_resurrection (k : Nat) (p : Pin) (b : Bank) (l : Log)
    (z : List Nat) (past : List Step) (a : Answer) (i : Nat) (hi : i ∈ z) :
    let fresh := recut k ⟨p, packed k p b l, past⟩ z
    (replay (compact k fresh.words) a).pick ≠ some i := by
  intro fresh h
  have hm := play_member _ _ _ _ h
  simp only [List.mem_cons, List.mem_map, Option.some.injEq, reduceCtorEq,
    false_or, exists_eq_right] at hm
  have hb := (List.mem_filter.mp hm).2
  unfold fresh at hb
  rw [recut_eq_cold] at hb
  simp [cold, packed, lane_pack, flags, survivor_live, keep, hi] at hb

theorem fresh_replay_bytes_eq_cold (k : Nat) (p : Pin) (b : Bank) (l : Log)
    (z : List Nat) (past : List Step) (a : Answer) :
    serving k (recut k ⟨p, packed k p b l, past⟩ z) a =
      serving k (cold k p b l z) a := by
  rw [recut_eq_cold]

theorem packed_recut_perm_invariant (k : Nat) (p : Pin) (b : Bank) {l l' : Log}
    {z z' : List Nat} (hl : l.Perm l') (hz : z.Perm z') (old old' : List Step) (a : Answer) :
    let left := recut k ⟨p, packed k p b l, old⟩ z
    let right := recut k ⟨p, packed k p b l', old'⟩ z'
    left.words = right.words ∧ serving k left a = serving k right a := by
  intro left right
  have e : left = right := by
    unfold left right recut
    rw [packed_perm k p b hl]
    exact congrArg (fun ws => Session.mk p.bump ws []) (clear_perm k _ hz)
  rw [e]
  exact ⟨rfl, rfl⟩

/-! ## Completeness of the wire format and the replay domain -/

/-- At fixed capacity even one different lane changes the bytes. -/
theorem mask_bytes_iff (k : Nat) (f g : Nat → Bool) :
    maskBytes (pack k f) = maskBytes (pack k g) ↔ ∀ i < k, f i = g i := by
  have inv (t : Nat → Bool) : unpack (nwords k) (maskBytes (pack k t)) = pack k t := by
    rw [← pack_length k t]
    apply mask_roundtrip
    intro w hw
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
    exact block_fits _ _ _
  constructor
  · intro h i hi
    have e := (inv f).symm.trans ((congrArg (unpack (nwords k)) h).trans (inv g))
    simpa [lane_pack, hi] using congrArg (fun ws => lane ws i) e
  · intro h
    apply congrArg maskBytes
    unfold pack
    apply List.map_inj_left.mpr
    intro w _
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : w * 32 + j < k
    · simp [block, ballot_bit, h _ hj]
    · simp [block, ballot_bit, hj]

/-- Retain erase events in the authoritative log even when the cold serving
    projection omits them. Later deliveries cannot defeat the new denials. -/
theorem append_erases (k : Nat) (p : Pin) (b : Bank) (l : Log) (z : List Nat) :
    packed k p.bump b (l ++ z.map Event.erase) = clear k (packed k p b l) z := by
  rw [packed_hot_eq_cold]
  unfold packed
  apply congrArg (pack k)
  funext i
  have e : live (l ++ z.map Event.erase) i = live (survivors l z) i := by
    rw [survivor_live]
    apply Bool.eq_iff_iff.mpr
    simp [live, keep, and_assoc]
  rw [flags, flags, e]

theorem absent_replies (i d : Nat) (xs : Cells) (h : some i ∉ xs) :
    play (memberAnswer i) d xs = play (fun _ => false) d xs := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    have hn : memberAnswer i ((xs.drop (splitAtHalf xs)).filterMap id) = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      apply h
      apply List.mem_of_mem_drop (i := splitAtHalf xs)
      simpa [memberAnswer] using e
    have ht : some i ∉ xs.take (splitAtHalf xs) :=
      fun hm => h (List.mem_of_mem_take hm)
    rw [play]
    conv => rhs; rw [play]
    simp only [hn, Bool.false_eq_true, ↓reduceIte, ih _ ht]

theorem replay_exact (ids : List Nat) (i : Nat) :
    (replay ids (memberAnswer i)).pick = if i ∈ ids then some i else none := by
  by_cases h : i ∈ ids
  · rw [ite_eq_left h, replay_truth _ _ h]
  · have hn : some i ∉ (none :: ids.map some) := by simp [h]
    rw [ite_eq_right h, replay, absent_replies _ _ _ hn, play_null]

theorem fresh_decision (k : Nat) (p : Pin) (b : Bank) (l : Log)
    (z : List Nat) (past : List Step) (i : Nat) :
    let s := recut k ⟨p, packed k p b l, past⟩ z
    (replay (compact k s.words) (memberAnswer i)).pick =
      if i ∈ admitSkill k p b l ∧ i ∉ z then some i else none := by
  intro s
  rw [replay_exact, ← packed_bitmask_eq_list_admit]
  change (if i ∈ compact k (clear k (packed k p b l) z) then _ else _) = _
  simp [compact, clear, packed, pack_and, lane_pack, keep, and_assoc]

/-! ## Atomic publication

A ticket is issued by the authority for a specific immutable session.
A pin identifies the whole snapshot, including query and policy. The
outstanding nonce is retired in the very same transition as publication.
-/

structure Authority where
  current : Pin
  veto : Bool
  spent : List Nat
  deriving DecidableEq

def commit (u : Authority) (s : Session) (nonce : Nat) (payload : Bytes) :
    Option (Bytes × Authority) :=
  if u.veto = false ∧ s.pin = u.current ∧ nonce ∉ u.spent then
    some (payload, {u with spent := nonce :: u.spent})
  else none

theorem commit_iff (u : Authority) (s : Session) (n : Nat) (bs out : Bytes) (v : Authority) :
    commit u s n bs = some (out, v) ↔
      u.veto = false ∧ s.pin = u.current ∧ n ∉ u.spent ∧
      bs = out ∧ {u with spent := n :: u.spent} = v := by
  simp [commit, and_assoc]

theorem spent_once (u v : Authority) (s t : Session) (n : Nat) (bs out bs' : Bytes)
    (h : commit u s n bs = some (out, v)) :
    commit v t n bs' = none := by
  obtain ⟨_, _, _, _, rfl⟩ := (commit_iff _ _ _ _ _ _).mp h
  simp [commit]

theorem stale_after_recut (k : Nat) (s : Session) (z : List Nat)
    (u : Authority) (h : u.current = (recut k s z).pin) (n : Nat) (bs : Bytes) :
    commit u s n bs = none := by
  have ne : s.pin ≠ s.pin.bump := by
    intro e
    have a := congrArg Pin.epoch e
    simp [Pin.bump] at a
  simp [commit, h, recut, ne]

theorem recut_publish (k : Nat) (p : Pin) (b : Bank) (l : Log) (z : List Nat)
    (past : List Step) (a : Answer) (n : Nat) (u : Authority)
    (ht : u.current = p.bump) (hv : u.veto = false) (hn : n ∉ u.spent) :
    let fresh := recut k ⟨p, packed k p b l, past⟩ z
    commit u fresh n (serving k fresh a) =
      some (serving k (cold k p b l z) a, {u with spent := n :: u.spent}) := by
  intro fresh
  apply (commit_iff _ _ _ _ _ _).mpr
  exact ⟨hv, ht.symm, hn, fresh_replay_bytes_eq_cold _ _ _ _ _ _ _, rfl⟩

/-! ## Executable boundary, cross-word and mid-conversation fixtures -/

def demoPin : Pin := ⟨24, 7, 11, 3⟩

def demoRow : Row := ⟨true, true, 7, 8, 11, 1, 300, 256, 43250⟩

def demoBank : Bank
  | 3 => {demoRow with threshold := 43249}
  | 4 => {demoRow with past := 7}
  | 5 => {demoRow with seen := 12}
  | 6 => {demoRow with safe := false}
  | _ => demoRow

def demoLog : Log := [.put 2, .put 0, .put 1, .put 0, .put 3, .put 4,
  .put 5, .put 6, .erase 7, .put 7]

theorem boundary_witness :
    hinge demoRow = 300 ∧ high 300 = 43250 ∧
    admitSkill 8 demoPin demoBank demoLog = [0,1,2] ∧
    packed 8 demoPin demoBank demoLog = [7] := by decide

theorem word_witness :
    let ws := pack 35 (fun i => decide (i = 0 ∨ 31 ≤ i))
    ws = [2147483649, 7] ∧ maskBytes ws = [1,0,0,128,7,0,0,0] ∧
    clear 35 ws [31,33] = [1,5] := by decide

theorem mid_session_witness :
    let start : Session := ⟨demoPin, packed 8 demoPin demoBank demoLog, [⟨[1,2],true⟩]⟩
    let s := recut 8 start [2]
    s.pin.epoch = 4 ∧ s.words = [3] ∧ s.history = [] ∧
    serving 8 s (memberAnswer 1) =
      [77,50,52,1,24,7,11,4,8,3,0,0,0,2,0,1,2,2,0,1,1,1,1,1,1,1] := by
  decide +kernel

/-- Incorrect implementation for the obstruction only. It consumes positional
    answers, losing the predicate to which each answer was bound. -/
def blindReplay : List Bool → Cells → Option Nat
  | [], xs => xs.head?.join
  | bit :: bits, xs =>
    if xs.length ≤ 1 then xs.head?.join else
    blindReplay bits (if bit then xs.drop (splitAtHalf xs) else xs.take (splitAtHalf xs))

theorem stale_tape_obstruction :
    let old := replay [0,1,2] (memberAnswer 1)
    let newRun := replay [0,1] (memberAnswer 1)
    old.trace = [⟨[1,2], true⟩, ⟨[2], false⟩] ∧
    newRun.trace = [⟨[0,1], true⟩, ⟨[1], true⟩] ∧
    old.pick = some 1 ∧ newRun.pick = some 1 ∧
    blindReplay (old.trace.map Step.reply) [none, some 0, some 1] = some 0 := by decide

theorem additive_pad_obstruction :
    let s := 4294999999
    s + (max 4294967296 s + 99999) / 100000 ≤ 4295042949 ∧
    ¬ Padded s 4295042949 ∧ high s = 4295042950 := by decide

theorem changed_clock_obstruction :
    let shifted := {demoPin.bump with valid := 8}
    clear 8 (packed 8 demoPin demoBank demoLog) [2] = [3] ∧
    packed 8 shifted demoBank (survivors demoLog [2]) = [0] := by decide

end V7M24

#print axioms V7M24.ceiling_pad
#print axioms V7M24.high_iff_padded
#print axioms V7M24.least_threshold
#print axioms V7M24.sum_bound
#print axioms V7M24.axis_bounds
#print axioms V7M24.ballot_bit
#print axioms V7M24.pack_length
#print axioms V7M24.block_fits
#print axioms V7M24.tail_zero
#print axioms V7M24.lane_pack
#print axioms V7M24.packed_flags_iff_padded_hinge
#print axioms V7M24.packed_bitmask_eq_list_admit
#print axioms V7M24.compact_unique
#print axioms V7M24.scan_scatter
#print axioms V7M24.pack_and
#print axioms V7M24.exact_word_budget
#print axioms V7M24.survivor_live
#print axioms V7M24.packed_hot_eq_cold
#print axioms V7M24.clear_twice
#print axioms V7M24.sticky_erase
#print axioms V7M24.packed_perm
#print axioms V7M24.clear_perm
#print axioms V7M24.depth_capacity
#print axioms V7M24.play_cost
#print axioms V7M24.play_member
#print axioms V7M24.play_truth
#print axioms V7M24.replay_truth
#print axioms V7M24.play_null
#print axioms V7M24.le_length
#print axioms V7M24.le_roundtrip
#print axioms V7M24.mask_size
#print axioms V7M24.mask_roundtrip
#print axioms V7M24.wire_to_list
#print axioms V7M24.recut_eq_cold
#print axioms V7M24.recut_no_resurrection
#print axioms V7M24.fresh_replay_bytes_eq_cold
#print axioms V7M24.packed_recut_perm_invariant
#print axioms V7M24.mask_bytes_iff
#print axioms V7M24.append_erases
#print axioms V7M24.absent_replies
#print axioms V7M24.replay_exact
#print axioms V7M24.fresh_decision
#print axioms V7M24.commit_iff
#print axioms V7M24.spent_once
#print axioms V7M24.stale_after_recut
#print axioms V7M24.recut_publish
#print axioms V7M24.boundary_witness
#print axioms V7M24.word_witness
#print axioms V7M24.mid_session_witness
#print axioms V7M24.stale_tape_obstruction
#print axioms V7M24.additive_pad_obstruction
#print axioms V7M24.changed_clock_obstruction
