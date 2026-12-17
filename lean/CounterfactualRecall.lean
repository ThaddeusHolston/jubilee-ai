import Init

/- M47. Newest slot first, after choosing the physical query boundary.
   A dead slot is none. Keys and jump targets are natural numbers.
   Stopping, missing and spending all the fuel are different outcomes. -/
namespace M47

inductive Op where
  | go (k : Nat)
  | stop (b : Bool)
  deriving DecidableEq, Repr

inductive End where
  | done (b : Bool)
  | missing
  | spent
  deriving DecidableEq, Repr

abbrev Slot := Option (Nat × Op)
abbrev Reply := List Op × End

def latest : List Slot → Nat → Option Op
  | [], _ => none
  | none :: xs, k => latest xs k
  | some (j,v) :: xs, k => if j = k then some v else latest xs k

-- Declarative witnesses have to account for every newer physical slot.
inductive Newest (k : Nat) : List Slot → Option Op → Prop where
  | empty : Newest k [] none
  | blank {xs v} : Newest k xs v → Newest k (none :: xs) v
  | hit {xs v} : Newest k (some (k,v) :: xs) (some v)
  | skip {j w xs v} : j ≠ k → Newest k xs v → Newest k (some (j,w) :: xs) v

theorem newest_iff (k : Nat) (xs : List Slot) (v : Option Op) :
    Newest k xs v ↔ latest xs k = v := by
  constructor
  · intro h
    induction h with
    | empty => rfl
    | blank _ ih => exact ih
    | hit => simp [latest]
    | skip ne _ ih => simp [latest, ne, ih]
  · intro h
    subst v
    induction xs with
    | nil => exact .empty
    | cons x xs ih =>
      cases x with
      | none => exact .blank ih
      | some x =>
        obtain ⟨j,w⟩ := x
        by_cases e : j = k
        · subst j
          simp [latest]
          exact .hit
        · simp [latest, e]
          exact .skip e ih

def run (xs : List Slot) : Nat → Nat → Reply
  | 0, _ => ([], .spent)
  | f+1, k =>
    match latest xs k with
    | none => ([], .missing)
    | some (.stop b) => ([.stop b], .done b)
    | some (.go j) =>
      let y := run xs f j
      (.go j :: y.1, y.2)

inductive Walk (xs : List Slot) : Nat → Nat → Reply → Prop where
  | zero {k} : Walk xs 0 k ([], .spent)
  | miss {k f} : Newest k xs none → Walk xs (f+1) k ([], .missing)
  | halt {k f b} : Newest k xs (some (.stop b)) →
      Walk xs (f+1) k ([.stop b], .done b)
  | next {k f j t e} : Newest k xs (some (.go j)) → Walk xs f j (t,e) →
      Walk xs (f+1) k (.go j :: t,e)

theorem walk_iff (xs : List Slot) (f k : Nat) (y : Reply) :
    Walk xs f k y ↔ run xs f k = y := by
  constructor
  · intro h
    induction h with
    | zero => rfl
    | miss p => simp [run, (newest_iff ..).mp p]
    | halt p => simp [run, (newest_iff ..).mp p]
    | next p _ ih => simp [run, (newest_iff ..).mp p, ih]
  · intro h
    subst y
    induction f generalizing k with
    | zero => exact .zero
    | succ f ih =>
      cases h : latest xs k with
      | none =>
        simp only [run, h]
        exact .miss ((newest_iff ..).mpr h)
      | some v =>
        cases v with
        | stop b =>
          simp only [run, h]
          exact .halt ((newest_iff ..).mpr h)
        | go j =>
          have hy := ih j
          cases he : run xs f j with
          | mk t e =>
            rw [he] at hy
            simp only [run, h, he]
            exact .next ((newest_iff ..).mpr h) hy

def maskFrom (dead : Nat → Bool) : Nat → List Slot → List Slot
  | _, [] => []
  | t, x :: xs => (if dead t then none else x) :: maskFrom dead (t+1) xs

def mask (xs : List Slot) (dead : Nat → Bool) : List Slot := maskFrom dead 0 xs

theorem unique_after_mask (xs : List Slot) (dead : Nat → Bool) (f k : Nat) :
    ∃ y, Walk (mask xs dead) f k y ∧ ∀ z, Walk (mask xs dead) f k z → z = y := by
  refine ⟨run (mask xs dead) f k, (walk_iff ..).mpr rfl, ?_⟩
  intro z hz
  exact ((walk_iff ..).mp hz).symm

-- Assume an index implements latest at every key. The conclusion
-- includes the entire adaptive path and applies even to cyclic graphs.
def indexed (get : Nat → Option Op) : Nat → Nat → Reply
  | 0, _ => ([], .spent)
  | f+1, k =>
    match get k with
    | none => ([], .missing)
    | some (.stop b) => ([.stop b], .done b)
    | some (.go j) =>
      let y := indexed get f j
      (.go j :: y.1, y.2)

theorem indexed_refines (xs : List Slot) (get : Nat → Option Op)
    (valid : ∀ k, Newest k xs (get k)) (f k : Nat) :
    indexed get f k = run xs f k := by
  induction f generalizing k with
  | zero => rfl
  | succ f ih =>
    simp only [indexed, run, (newest_iff ..).mp (valid k)]
    cases get k with
    | none => rfl
    | some v => cases v <;> simp [ih]

-- Logical postings, with physical positions counted from the newest
-- slot. Implementations may obtain the command from the raw time slot.
def postings (k : Nat) : Nat → List Slot → List (Nat × Op)
  | _, [] => []
  | t, none :: xs => postings k (t+1) xs
  | t, some (j,v) :: xs =>
    if j = k then (t,v) :: postings k (t+1) xs else postings k (t+1) xs

theorem postings_head (k t : Nat) (xs : List Slot) :
    (postings k t xs).head?.map Prod.snd = latest xs k := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih (t+1)
    | some v =>
      obtain ⟨j,w⟩ := v
      by_cases e : j = k <;> simp [postings, latest, e, ih]

theorem postings_repair (k t : Nat) (xs : List Slot) (dead : Nat → Bool) :
    (postings k t xs).filter (fun p => !dead p.1) =
      postings k t (maskFrom dead t xs) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simpa [maskFrom, postings] using ih (t+1)
    | some v =>
      obtain ⟨j,w⟩ := v
      by_cases e : j = k <;> cases hd : dead t <;>
        simp [postings, maskFrom, hd, e, ih]

theorem hot_eq_cold (xs : List Slot) (dead : Nat → Bool) (f k : Nat) :
    indexed (fun j => ((postings j 0 xs).filter
      (fun p => !dead p.1)).head?.map Prod.snd) f k = run (mask xs dead) f k := by
  apply indexed_refines
  intro j
  rw [newest_iff, postings_repair, postings_head]
  rfl

-- A vector of hidden order bits. Each triple starts with a cover jump
-- to 0. Two older jumps to distinct keys differ ONLY by their order.
def closed : Nat → Bool := fun _ => false
def one (j : Nat) : Nat → Bool := fun i => decide (i = j)
def shift (m : Nat → Bool) : Nat → Bool := fun i => m (i+1)

def jump (i : Nat) (b : Bool) : Slot := some (i+3, .go b.toNat)

def bank (i : Nat) (m : Nat → Bool) : List Bool → List Slot
  | [] => [some (0,.stop false), some (1,.stop true)]
  | b :: bs =>
    (if m 0 then none else jump i false) :: jump i b :: jump i (!b) ::
      bank (i+1) (shift m) bs

def noise : Slot := some (2, .go 2)

def frame (r : Nat) (m : Nat → Bool) (bs : List Bool) : List Slot :=
  List.replicate r noise ++ bank 0 m bs

theorem bank_length (i : Nat) (m : Nat → Bool) (bs : List Bool) :
    (bank i m bs).length = 3 * bs.length + 2 := by
  induction bs generalizing i m with
  | nil => rfl
  | cons b bs ih => simp [bank, ih, Nat.mul_succ, Nat.add_assoc]

theorem bank_perm (i : Nat) (m : Nat → Bool) (a b : List Bool)
    (len : a.length = b.length) : (bank i m a).Perm (bank i m b) := by
  induction a generalizing i m b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have sub := ih (i+1) (shift m) ys (Nat.succ.inj len)
      simp only [bank]
      apply List.Perm.cons
      have main := sub.cons (jump i (!x)) |>.cons (jump i x)
      cases x <;> cases y
      · exact main
      · exact main.trans (.swap _ _ _)
      · exact main.trans (.swap _ _ _)
      · exact main

theorem bank_pre (i k : Nat) (a b : List Bool) (len : a.length = b.length) :
    latest (bank i closed a) k = latest (bank i closed b) k := by
  induction a generalizing i b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have sub := ih (i+1) ys (Nat.succ.inj len)
      by_cases h : i+3 = k <;>
        simp [bank, jump, latest, h, show shift closed = closed from rfl,
          show closed 0 = false from rfl, sub]

theorem bank_bit (i j : Nat) (m : Nat → Bool) (bs : List Bool) (b : Bool)
    (h : bs[j]? = some b) :
    latest (bank i m bs) (i+j+3) =
      some (.go (if m j then b.toNat else 0)) := by
  induction bs generalizing i j m with
  | nil => simp at h
  | cons x xs ih =>
    cases j with
    | zero =>
      simp at h
      subst x
      cases hm : m 0 <;> simp [bank, hm, jump, latest]
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have recStep := ih (i+1) j (shift m) h
      rw [show i+1+j+3 = i+(j+1)+3 by omega] at recStep
      simp only [shift] at recStep
      have ne : i+3 ≠ i+(j+1)+3 := by omega
      cases hm : m 0 <;> simp only [bank, hm, jump, Bool.false_eq_true, ↓reduceIte, latest, ne, recStep] <;> rfl

theorem bank_terminal (i : Nat) (m : Nat → Bool) (bs : List Bool) (b : Bool) :
    latest (bank i m bs) b.toNat = some (.stop b) := by
  induction bs generalizing i m with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    have ne : i+3 ≠ b.toNat := by cases b <;> simp <;> omega
    cases hm : m 0 <;> simp [bank, hm, jump, latest, ne, ih]

theorem pad_latest (r k : Nat) (xs : List Slot) (h : 2 ≠ k) :
    latest (List.replicate r noise ++ xs) k = latest xs k := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [List.replicate_succ, noise, latest, h] at ih ⊢
    exact ih

theorem frame_answer (r j f : Nat) (m : Nat → Bool) (bs : List Bool) (b : Bool)
    (h : bs[j]? = some b) :
    run (frame r m bs) (f+2) (j+3) =
      let v := if m j then b else false
      ([.go v.toNat, .stop v], .done v) := by
  have a := bank_bit 0 j m bs b h
  rw [Nat.zero_add] at a
  have src : latest (frame r m bs) (j+3) =
      some (.go (if m j then b.toNat else 0)) :=
    (pad_latest r _ _ (by omega)).trans a
  have tgt (v : Bool) : latest (frame r m bs) v.toNat = some (.stop v) :=
    (pad_latest r _ _ (by cases v <;> decide)).trans (bank_terminal ..)
  cases b <;> cases e : m j <;>
    simp [run, src, e, show latest (frame r m bs) 0 = some (.stop false) from tgt false,
      show latest (frame r m bs) 1 = some (.stop true) from tgt true]

-- The switch mask really does remove exactly one physical slot.
theorem shift_one (j : Nat) : shift (one (j+1)) = one j := by
  funext t
  simp [shift, one]

theorem bank_erase (i j : Nat) (bs : List Bool) (hj : j < bs.length) :
    (bank i closed bs).set (3*j) none = bank i (one j) bs := by
  induction bs generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      have h : shift (one 0) = closed := by funext k; simp [shift, one, closed]
      simp [bank, h, show shift closed = closed from rfl, show one 0 0 = true from rfl]
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
      simp only [bank, Nat.mul_succ, List.set_cons_succ, shift_one,
        show one (j+1) 0 = false from rfl, show closed 0 = false from rfl,
        show shift closed = closed from rfl, ih (i+1) j hj]

theorem frame_erase (r j : Nat) (bs : List Bool) (hj : j < bs.length) :
    (frame r closed bs).set (r+3*j) none = frame r (one j) bs := by
  induction r with
  | zero => rw [Nat.zero_add]; exact bank_erase 0 j bs hj
  | succ r ih =>
    unfold frame at *
    rw [List.replicate_succ, Nat.succ_add, List.cons_append, List.cons_append,
      List.set_cons_succ, ih]

def ViewEq (r : Nat) (x y : List Slot) : Prop :=
  x.take r = y.take r ∧ x.Perm y

theorem common_view (r : Nat) (m : Nat → Bool) (a b : List Bool)
    (len : a.length = b.length) : ViewEq r (frame r m a) (frame r m b) := by
  constructor
  · unfold frame
    have h (zs : List Slot) :
        (List.replicate r noise ++ zs).take r = List.replicate r noise := by
      simp
    rw [h, h]
  · exact (bank_perm 0 m a b len).append_left _

theorem common_map (r : Nat) (a b : List Bool) (len : a.length = b.length) :
    latest (frame r closed a) = latest (frame r closed b) := by
  funext k
  induction r with
  | zero => exact bank_pre 0 k a b len
  | succ r ih =>
    unfold frame at *
    rw [List.replicate_succ, List.cons_append, List.cons_append]
    change (if 2 = k then _ else _) = (if 2 = k then _ else _)
    rw [ih]

theorem answer_bit (r j f : Nat) (bs : List Bool) (b : Bool)
    (h : bs[j]? = some b) :
    (run (frame r (one j) bs) (f+2) (j+3)).2 = .done b := by
  rw [frame_answer r j f _ bs b h]
  simp [one]

-- Any radius, even when the reader has the full multiset and the old
-- map. The erased position is the same. Radius counts physical slots.
theorem no_fixed_radius (r f : Nat) (read : List Slot → End)
    (locality : ∀ x y, ViewEq r x y → read x = read y) :
    ∃ a b : List Slot, latest a = latest b ∧ ViewEq r a b ∧
      let x := a.set r none
      let y := b.set r none
      ViewEq r x y ∧ read x = read y ∧
      (run x (f+2) 3).2 = .done false ∧ (run y (f+2) 3).2 = .done true ∧
      (read x ≠ (run x (f+2) 3).2 ∨ read y ≠ (run y (f+2) 3).2) := by
  refine ⟨frame r closed [false], frame r closed [true], common_map _ _ _ rfl,
    common_view _ _ _ _ rfl, ?_⟩
  have he (b : Bool) : (frame r closed [b]).set r none = frame r (one 0) [b] :=
    frame_erase r 0 [b] (by simp)
  dsimp only
  rw [he, he]
  have hv := common_view r (one 0) [false] [true] rfl
  have eq := locality _ _ hv
  have l := answer_bit r 0 f [false] false rfl
  have u := answer_bit r 0 f [true] true rfl
  refine ⟨hv, eq, l, u, ?_⟩
  by_cases ok : read (frame r (one 0) [false]) = .done false
  · exact Or.inr (by rw [← eq, ok, u]; decide)
  · exact Or.inl (by rw [l]; exact ok)

-- Necessity of one independent order bit per switch. Even with free
-- selector j, every exact representation separates all equal-length words.
theorem order_injective {C : Type} (r f n : Nat) (code : List Slot → C)
    (decode : C → Nat → End)
    (exactRead : ∀ bs : List Bool, bs.length = n → ∀ j, j < n →
      decode (code (frame r closed bs)) j =
        (run ((frame r closed bs).set (r+3*j) none) (f+2) (j+3)).2)
    (a b : List Bool) (ha : a.length = n) (hb : b.length = n)
    (eq : code (frame r closed a) = code (frame r closed b)) : a = b := by
  apply List.ext_getElem (ha.trans hb.symm)
  intro j ja jb
  have hj : j < n := ha ▸ ja
  have e := (exactRead a ha j hj).symm.trans
    ((congrArg (fun c => decode c j) eq).trans (exactRead b hb j hj))
  rw [frame_erase r j a ja, frame_erase r j b jb,
      answer_bit r j f a a[j] (List.getElem?_eq_getElem ja),
      answer_bit r j f b b[j] (List.getElem?_eq_getElem jb)] at e
  exact End.done.inj e

theorem order_suffices (r f j : Nat) (bs : List Bool) (hj : j < bs.length) :
    (run ((frame r closed bs).set (r+3*j) none) (f+2) (j+3)).2 =
      .done bs[j] := by
  rw [frame_erase r j bs hj]
  exact answer_bit r j f bs bs[j] (List.getElem?_eq_getElem hj)

-- Stretch the gap between the erased write and the older alternatives.
-- Choose any position i in an interval of w+1 possible cover slots.
-- After erasure even the complete masked stream is independent of i.
def vacant (n : Nat) := List.replicate n (none : Slot)

def pending (r w i : Nat) (old bit : Bool) : List Slot :=
  vacant (r+i) ++ (jump 0 old :: (vacant (w-i) ++ frame r (one 0) [bit]))

def hidden (r w : Nat) (bit : Bool) : List Slot :=
  vacant (r+w+1) ++ frame r (one 0) [bit]

theorem same_masked_source (r w i : Nat) (hi : i ≤ w) (old bit : Bool) :
    (pending r w i old bit).set (r+i) none = hidden r w bit := by
  unfold pending vacant
  rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
    List.set_cons_zero, ← List.cons_append, ← List.replicate_succ,
    ← List.append_assoc, List.replicate_append_replicate]
  rw [show r+i+(w-i+1) = r+w+1 by omega]
  rfl

theorem vacant_latest (n k : Nat) (xs : List Slot) :
    latest (vacant n ++ xs) k = latest xs k := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem masked_view (r w : Nat) (a b : Bool) :
    ViewEq (r+w+1+r) (hidden r w a) (hidden r w b) := by
  obtain ⟨h, p⟩ := common_view r (one 0) [a] [b] rfl
  refine ⟨?_, p.append_left _⟩
  unfold hidden
  rw [show r+w+1+r = (vacant (r+w+1)).length+r by simp [vacant],
      List.take_length_add_append, List.take_length_add_append, h]

theorem pending_map (r w i : Nat) (old a b : Bool) :
    latest (pending r w i old a) = latest (pending r w i old b) := by
  funext k
  unfold pending
  rw [vacant_latest, vacant_latest]
  by_cases h : 3 = k
  · simp [jump, latest, h]
  · simp only [jump, latest, Nat.zero_add, h, ↓reduceIte, vacant_latest]
    by_cases h2 : 2 = k
    · subst k
      cases r with
      | zero => rfl
      | succ r => rfl
    · unfold frame
      rw [pad_latest _ _ _ h2, pad_latest _ _ _ h2]
      simp [bank, one, jump, latest, h]

theorem run_of_latest {xs ys : List Slot} (eq : ∀ k, latest xs k = latest ys k)
    (fuel key : Nat) : run xs fuel key = run ys fuel key := by
  let get := latest xs
  have a (k : Nat) : Newest k xs (get k) := (newest_iff ..).mpr rfl
  have b (k : Nat) : Newest k ys (get k) := (newest_iff ..).mpr (eq k).symm
  exact (indexed_refines xs get a fuel key).symm.trans (indexed_refines ys get b fuel key)

theorem pending_answer (r w i f : Nat) (old bit : Bool) :
    run (pending r w i old bit) (f+2) 3 =
      ([.go old.toNat, .stop old], .done old) := by
  have key : latest (pending r w i old bit) 3 = some (.go old.toNat) := by
    unfold pending
    rw [vacant_latest]
    rfl
  have term : latest (pending r w i old bit) old.toNat = some (.stop old) := by
    have ne : 3 ≠ old.toNat := by cases old <;> decide
    have ne2 : 2 ≠ old.toNat := by cases old <;> decide
    simp only [pending, vacant_latest, jump, latest, Nat.zero_add, ne, ↓reduceIte, frame]
    rw [pad_latest _ _ _ ne2, bank_terminal]
  simp only [run, key, term]

theorem hidden_answer (r w f : Nat) (b : Bool) :
    run (hidden r w b) (f+2) 3 = ([.go b.toNat, .stop b], .done b) := by
  have h := frame_answer r 0 f (one 0) [b] b rfl
  have he : run (hidden r w b) (f+2) 3 = run (frame r (one 0) [b]) (f+2) 3 := by
    exact run_of_latest (fun k => vacant_latest _ k _) _ _
  rw [he]
  exact h

-- The reader can use the entire old map, site and a view of the new
-- stream through at least r older slots beyond the cover plus its bag.
-- At each site one answer is a no-op and the other is a flip.
theorem blind_separation (r w i f : Nat) (hi : i ≤ w) (old : Bool)
    (read : (Nat → Option Op) → Nat → List Slot → End)
    (loc : ∀ t s x y, ViewEq (r+w+1+r) x y → read t s x = read t s y) :
    ∃ b : Bool, let xs := pending r w i old b
                let ys := xs.set (r+i) none
                read (latest xs) (r+i) ys ≠ (run ys (f+2) 3).2 := by
  by_cases ok : read (latest (pending r w i old false)) (r+i) (hidden r w false) = .done false
  · refine ⟨true, ?_⟩
    dsimp only
    rw [same_masked_source r w i hi, hidden_answer, pending_map r w i old true false,
      loc _ _ _ _ (masked_view r w true false), ok]
    decide
  · refine ⟨false, ?_⟩
    dsimp only
    rw [same_masked_source r w i hi, hidden_answer]
    exact ok

-- Construct 2^n distinct values directly, without assuming a finite
-- code type or fixing a particular order in which to enumerate states.
theorem distinct_values {C : Type} (n : Nat) (enc : List Bool → C)
    (inj : ∀ a b : List Bool, a.length = n → b.length = n → enc a = enc b → a = b) :
    ∃ xs : List C, xs.Nodup ∧ xs.length = 2^n ∧
      ∀ x ∈ xs, ∃ bs : List Bool, bs.length = n ∧ enc bs = x := by
  induction n generalizing enc with
  | zero =>
    refine ⟨[enc []], by simp, rfl, ?_⟩
    intro x hx
    exact ⟨[], rfl, (List.mem_singleton.mp hx).symm⟩
  | succ n ih =>
    have branch (b : Bool) := ih (fun s => enc (b :: s)) (by
      intro a c ha hc e
      exact (List.cons.inj (inj _ _ (by simp [ha]) (by simp [hc]) e)).2)
    obtain ⟨xs, nx, lx, hx⟩ := branch false
    obtain ⟨ys, ny, ly, hy⟩ := branch true
    refine ⟨xs ++ ys, List.nodup_append.mpr ⟨nx, ny, ?_⟩,
      by simp [lx, ly, Nat.pow_succ, Nat.mul_two], ?_⟩
    · intro x xmem y ymem eq
      obtain ⟨a, ha, ea⟩ := hx x xmem
      obtain ⟨b, hb, eb⟩ := hy y ymem
      have e := inj (false :: a) (true :: b) (by simp [ha]) (by simp [hb])
        (ea.trans (eq.trans eb.symm))
      cases e
    · intro x xm
      rcases List.mem_append.mp xm with xl | xr
      · obtain ⟨a, ha, ea⟩ := hx x xl
        exact ⟨false :: a, by simp [ha], ea⟩
      · obtain ⟨b, hb, eb⟩ := hy x xr
        exact ⟨true :: b, by simp [hb], eb⟩

theorem state_floor {C : Type} (r f n : Nat) (code : List Slot → C)
    (decode : C → Nat → End)
    (exactRead : ∀ bs : List Bool, bs.length = n → ∀ j, j < n →
      decode (code (frame r closed bs)) j =
        (run ((frame r closed bs).set (r+3*j) none) (f+2) (j+3)).2)
    (states : List C)
    (covers : ∀ bs : List Bool, bs.length = n → code (frame r closed bs) ∈ states) :
    2^n ≤ states.length := by
  obtain ⟨xs, nd, size, mem⟩ := distinct_values n (fun bs => code (frame r closed bs))
    (order_injective r f n code decode exactRead)
  rw [← size]
  apply nd.length_le_of_subset
  intro x hx
  obtain ⟨bs, len, rfl⟩ := mem x hx
  exact covers bs len

-- Block semantics. A plane selection emits only live lanes matching
-- the tag, in newest-first order. Count actual candidate-word loads,
-- separately from directory and plane accesses.
def candidates (tag : Nat → Nat) (k : Nat) : List Slot → List (Nat × Op)
  | [] => []
  | none :: xs => candidates tag k xs
  | some (j,v) :: xs =>
    if tag j = tag k then (j,v) :: candidates tag k xs else candidates tag k xs

def verifyKey (k : Nat) : List (Nat × Op) → Option Op × Nat
  | [] => (none, 0)
  | (j,v) :: xs =>
    if j = k then (some v, 1) else
    let t := verifyKey k xs
    (t.1, t.2+1)

def probe (tag : Nat → Nat) (k : Nat) (xs : List Slot) :=
  verifyKey k (candidates tag k xs)

theorem probe_correct (tag : Nat → Nat) (k : Nat) (xs : List Slot) :
    (probe tag k xs).1 = latest xs k := by
  unfold probe
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih
    | some p =>
      obtain ⟨j,v⟩ := p
      by_cases e : j = k
      · subst j
        simp [candidates, verifyKey, latest]
      · by_cases t : tag j = tag k <;> simp [candidates, verifyKey, latest, e, t, ih]

theorem exact_lane_cost (tag : Nat → Nat) (k : Nat) (xs : List Slot)
    (uniq : ∀ j v, some (j,v) ∈ xs → tag j = tag k → j = k) :
    (probe tag k xs).2 = (latest xs k).isSome.toNat := by
  unfold probe
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    specialize ih (fun j v m => uniq j v (.tail _ m))
    cases x with
    | none => exact ih
    | some p =>
      obtain ⟨j,v⟩ := p
      by_cases t : tag j = tag k
      · have e := uniq j v (.head _) t
        subst j
        simp [candidates, verifyKey, latest]
      · have ne : j ≠ k := fun e => t (congrArg tag e)
        simp [candidates, latest, ne, t, ih]

def choose (a b : Option Op) := match a with
  | none => b
  | some v => some v

theorem latest_append (a b : List Slot) (k : Nat) :
    latest (a ++ b) k = choose (latest a k) (latest b k) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih
    | some p =>
      obtain ⟨j,v⟩ := p
      by_cases e : j = k <;> simp [latest, e, choose, ih]

-- pick models the most recent occupied older block. Its recursive
-- definition specifies the directory result, not an implementation cost.
def pick (k : Nat) : List (List Slot) → List Slot
  | [] => []
  | b :: bs => if (latest b k).isSome then b else pick k bs

theorem pick_correct (k : Nat) (bs : List (List Slot)) :
    latest (pick k bs) k = latest bs.flatten k := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatten_cons, latest_append, pick]
    cases e : latest b k <;> simp [choose, e, ih]

def blockGet (tag : Nat → Nat) (part : List Slot) (older : List (List Slot)) (k : Nat) :=
  choose (probe tag k part).1 (probe tag k (pick k older)).1

theorem block_walk (tag : Nat → Nat) (part : List Slot) (older : List (List Slot))
    (fuel start : Nat) :
    indexed (blockGet tag part older) fuel start = run (part ++ older.flatten) fuel start := by
  apply indexed_refines
  intro k
  rw [newest_iff, latest_append]
  unfold blockGet
  rw [probe_correct, probe_correct, pick_correct]

-- This reader recomputes the selected block on each hop. No shortcut
-- for a repeated key. The bill below prices candidate-word loads alone.
def visits (tag : Nat → Nat) (b : List Slot) : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, k =>
    let t := probe tag k b
    t.2 + match t.1 with
      | some (.go j) => visits tag b f j
      | _ => 0

def hostile (n j k : Nat) : List Slot :=
  List.replicate n (some (j, .stop false) : Slot) ++ [some (k, .go k)]

theorem collision_probe (tag : Nat → Nat) (n j k : Nat) (ne : j ≠ k)
    (eq : tag j = tag k) :
    probe tag k (hostile n j k) = (some (.go k), n+1) := by
  unfold hostile probe
  induction n with
  | zero => simp [candidates, verifyKey]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, candidates, eq, ↓reduceIte,
      verifyKey, ne, ih]

theorem collision_bill (tag : Nat → Nat) (n j k fuel : Nat) (ne : j ≠ k)
    (eq : tag j = tag k) :
    visits tag (hostile n j k) fuel k = (n+1)*fuel ∧
    (run (hostile n j k) fuel k).2 = .spent := by
  have hp := collision_probe tag n j k ne eq
  have hl : latest (hostile n j k) k = some (.go k) :=
    (probe_correct tag k _).symm.trans (congrArg Prod.fst hp)
  induction fuel with
  | zero => exact ⟨by simp [visits], rfl⟩
  | succ f ih =>
    simp only [visits, hp, run, hl, ih.1, ih.2, Nat.mul_succ]
    exact ⟨Nat.add_comm _ _, trivial⟩

-- Deadline equivalence for this particular directory/plane algorithm.
-- Bounded sources and jump targets. A terminal needs no next key.
def InRange (xs : List Slot) : Prop :=
  ∀ j v, some (j,v) ∈ xs → j < 256 ∧ ∀ a, v = .go a → a < 256

def Separates (tag : Nat → Nat) : Prop :=
  ∀ j k, j < 256 → k < 256 → tag j = tag k → j = k

theorem latest_mem (xs : List Slot) (k : Nat) (v : Op)
    (h : latest xs k = some v) : some (k,v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases x with
    | none => exact .tail _ (ih h)
    | some p =>
      obtain ⟨j,w⟩ := p
      by_cases e : j = k
      · subst j
        simp [latest] at h
        subst w
        exact .head _
      · simp only [latest, e, ↓reduceIte] at h
        exact .tail _ (ih h)

theorem pick_subset (k : Nat) (bs : List (List Slot)) :
    pick k bs ⊆ bs.flatten := by
  induction bs with
  | nil => exact fun _ h => h
  | cons b bs ih =>
    intro x hx
    rw [List.flatten_cons, List.mem_append]
    unfold pick at hx
    split at hx
    · exact .inl hx
    · exact .inr (ih hx)

-- One directory field. A partial probe is charged if the key occurs
-- anywhere in that physical block, even after the cut. No older probe
-- after a successful partial hit. d counts planes including liveness.
def lookupCost (tag : Nat → Nat) (d : Nat) (future part : List Slot)
    (bs : List (List Slot)) (k : Nat) : Nat :=
  1 + (if !part.isEmpty && (latest (future ++ part) k).isSome then
         d + (probe tag k part).2 else 0) +
      (if (probe tag k part).1.isSome then 0 else
         if (latest (pick k bs) k).isSome then d + (probe tag k (pick k bs)).2 else 0)

theorem lookup_bound (tag : Nat → Nat) (d : Nat) (future part : List Slot)
    (bs : List (List Slot)) (k : Nat) (sep : Separates tag)
    (valid : InRange (part ++ bs.flatten)) (hk : k < 256) :
    lookupCost tag d future part bs k ≤ 2*d+2 := by
  have cost (xs : List Slot) (sub : xs ⊆ part ++ bs.flatten) :=
    exact_lane_cost tag k xs (fun j v m => sep j k (valid j v (sub m)).1 hk)
  have a := cost part (fun _ h => List.mem_append.mpr (.inl h))
  have b := cost (pick k bs) (fun _ h => List.mem_append.mpr (.inr (pick_subset k bs h)))
  unfold lookupCost
  rw [a, b, probe_correct]
  cases latest part k <;> cases latest (pick k bs) k <;>
    simp <;> split <;> omega

def readCost (tag : Nat → Nat) (d : Nat) (future part : List Slot)
    (bs : List (List Slot)) : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, k =>
    lookupCost tag d future part bs k +
      match blockGet tag part bs k with
      | some (.go j) => readCost tag d future part bs f j
      | _ => 0

theorem block_get_correct (tag : Nat → Nat) (part : List Slot)
    (bs : List (List Slot)) (k : Nat) :
    blockGet tag part bs k = latest (part ++ bs.flatten) k := by
  unfold blockGet
  rw [probe_correct, probe_correct, pick_correct, latest_append]

theorem read_bound (tag : Nat → Nat) (d : Nat) (future part : List Slot)
    (bs : List (List Slot)) (f k : Nat) (sep : Separates tag)
    (valid : InRange (part ++ bs.flatten)) (hk : k < 256) :
    readCost tag d future part bs f k ≤ (2*d+2)*f := by
  induction f generalizing k with
  | zero => simp [readCost]
  | succ f ih =>
    rw [readCost, Nat.mul_succ, Nat.add_comm ((2*d+2)*f)]
    refine Nat.add_le_add (lookup_bound tag d future part bs k sep valid hk) ?_
    rw [block_get_correct]
    cases h : latest (part ++ bs.flatten) k with
    | none => exact Nat.zero_le _
    | some op =>
      cases op with
      | stop b => exact Nat.zero_le _
      | go j =>
        exact ih j ((valid k _ (latest_mem _ k _ h)).2 j rfl)

-- Erasing a live slot reads and zeroes it, clears d plane bits via
-- read/modify/write, probes the resulting block and may clear a directory bit.
def editCost (tag : Nat → Nat) (d k : Nat) (rest : List Slot) : Nat :=
  2 + 3*d + (probe tag k rest).2 + (if (probe tag k rest).1.isSome then 0 else 2)

theorem edit_bound (tag : Nat → Nat) (d k : Nat) (rest : List Slot)
    (sep : Separates tag) (valid : InRange rest) (hk : k < 256) :
    editCost tag d k rest ≤ 3*d+4 := by
  have c := exact_lane_cost tag k rest (fun j v m => sep j k (valid j v m).1 hk)
  unfold editCost
  rw [c, probe_correct]
  cases latest rest k <;> simp <;> omega

theorem hostile_read (tag : Nat → Nat) (d n j k f : Nat) (ne : j ≠ k)
    (eq : tag j = tag k) :
    readCost tag d [] [] [hostile n j k] f k = (1+(d+(n+1)))*f := by
  have hp := collision_probe tag n j k ne eq
  have hl : latest (hostile n j k) k = some (.go k) :=
    (probe_correct tag k _).symm.trans (congrArg Prod.fst hp)
  have pickEq : pick k [hostile n j k] = hostile n j k := by simp [pick, hl]
  have hop : lookupCost tag d [] [] [hostile n j k] k = 1+(d+(n+1)) := by
    simp [lookupCost, pickEq, hp, probe_correct, latest, hl]
  have next : blockGet tag [] [hostile n j k] k = some (.go k) := by
    simp [block_get_correct, hl]
  induction f with
  | zero => simp [readCost]
  | succ f ih =>
    rw [readCost, hop, next, Nat.mul_succ]
    exact (congrArg (fun t => 1+(d+(n+1))+t) ih).trans (Nat.add_comm _ _)

def Meets (tag : Nat → Nat) (d : Nat) : Prop :=
  ∀ future part bs k, (future ++ part).length ≤ 64 → part.length < 64 →
    bs.length ≤ 64 → (∀ b ∈ bs, b.length = 64) →
    InRange (future ++ part ++ bs.flatten) → k < 256 →
    readCost tag d future part bs 32 k ≤ 640

theorem deadline_iff (tag : Nat → Nat) (d : Nat) (budget : d ≤ 9) :
    Meets tag d ↔ Separates tag := by
  constructor
  · intro good j k hj hk eq
    by_cases h : j = k
    · exact h
    · have impossible := good [] [] [hostile 63 j k] k (by decide) (by decide)
        (by simp) (by simp [hostile]) (by
          intro i v hx
          simp [hostile] at hx
          rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hj]
          · simp [hk]) hk
      rw [hostile_read tag d 63 j k 32 h eq] at impossible
      omega
  · intro sep future part bs k _ _ _ _ valid hk
    have h : InRange (part ++ bs.flatten) := by
      rw [List.append_assoc] at valid
      exact fun j v m => valid j v (List.mem_append.mpr (.inr m))
    exact Nat.le_trans (read_bound tag d future part bs 32 k sep h hk) (by omega)

theorem slice_service (future part : List Slot) (bs : List (List Slot))
    (k : Nat) (hk : k < 256) (valid : InRange (part ++ bs.flatten))
    (rest : List Slot) (edited : InRange rest) :
    indexed (blockGet id part bs) 32 k = run (part ++ bs.flatten) 32 k ∧
    editCost id 9 k rest ≤ 31 ∧ readCost id 9 future part bs 32 k ≤ 640 := by
  have sep : Separates id := fun _ _ _ _ e => e
  exact ⟨block_walk .., edit_bound id 9 k rest sep edited hk,
    read_bound id 9 future part bs 32 k sep valid hk⟩

end M47
