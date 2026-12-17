import Init

/- V5-M24. Fixed grid, physical byte addresses, and a four-lane publication protocol.
   A resident byte has no poison bit. Conflict lives only in an intermediate result.
   The only responses are accept/refuse, never an intermediate prediction. -/
set_option autoImplicit false
namespace M24

abbrev Code := Fin 256
abbrev Sample := Fin 386
abbrev Summary := Option Code
def low (b : Code) := (b.val - 1) / 2
def high (b : Code) := if b.val = 0 then 127 else b.val / 2
def Holds : Summary → Nat → Prop
  | none, _ => False
  | some b, j => low b ≤ j ∧ j ≤ high b

def narrow (l h : Nat) : Summary :=
  if l ≤ h then some (Fin.ofNat 256 (1+l+h)) else none

def leaf (x : Sample) : Summary := narrow ((x.val-2)/3) (min 127 (x.val/3))

def combine : Summary → Summary → Summary
  | some a, some b =>
    if a.val = 0 then some b
    else if b.val = 0 then some a
    else narrow (max (low a) (low b)) (min (high a) (high b))
  | _, _ => none

theorem resident_invariants (a : Code) :
    low a ≤ high a ∧ high a ≤ 127 ∧
    (a.val = 0 ∨ (high a ≤ low a + 1 ∧ 1 + low a + high a = a.val)) := by
  unfold low high
  split <;> omega

theorem unique_encoding {u v : Summary} (h : ∀ j, Holds u j ↔ Holds v j) : u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some b => exact False.elim ((h (low b)).mpr ⟨Nat.le_refl _, (resident_invariants b).1⟩)
  | some a =>
    have ha := resident_invariants a
    have left := (h (low a)).mp ⟨Nat.le_refl _, ha.1⟩
    cases v with
    | none => exact False.elim left
    | some b =>
      have hb := resident_invariants b
      have right := (h (high a)).mp ⟨ha.1, Nat.le_refl _⟩
      have revL := (h (low b)).mpr ⟨Nat.le_refl _, hb.1⟩
      have revH := (h (high b)).mpr ⟨hb.1, Nat.le_refl _⟩
      simp only [Holds] at left right revL revH
      apply congrArg some
      apply Fin.ext
      have z (c : Code) (hc : c.val = 0) : low c = 0 ∧ high c = 127 := by
        simp [low, high, hc]
      by_cases za : a.val = 0
      · have := z a za
        by_cases zb : b.val = 0 <;> omega
      · by_cases zb : b.val = 0
        · have := z b zb
          omega
        · omega

theorem narrow_spec {l h : Nat} (small : h ≤ 127) (width : h ≤ l+1) (j : Nat) :
    Holds (narrow l h) j ↔ l ≤ j ∧ j ≤ h := by
  unfold narrow
  split
  · have lim : 1+l+h < 256 := by omega
    simp only [Holds, low, high, Fin.val_ofNat, Nat.mod_eq_of_lt lim]
    split <;> omega
  · next bad => exact ⟨False.elim, fun p => bad (Nat.le_trans p.1 p.2)⟩

theorem leaf_spec (x : Sample) (j : Nat) :
    Holds (leaf x) j ↔ j ≤ 127 ∧ 3*j ≤ x.val ∧ x.val ≤ 3*j+4 := by
  unfold leaf
  rw [narrow_spec (by omega) (by omega)]
  omega

theorem combine_spec (u v : Summary) (j : Nat) :
    Holds (combine u v) j ↔ Holds u j ∧ Holds v j := by
  cases u with
  | none => simp [combine, Holds]
  | some a =>
    cases v with
    | none => simp [combine, Holds]
    | some b =>
      have ha := resident_invariants a
      have hb := resident_invariants b
      rw [combine]
      split
      · next z =>
        have l : low a = 0 := by simp [low, z]
        have r : high a = 127 := by simp [high, z]
        simp only [Holds]; omega
      · split
        · next z =>
          have l : low b = 0 := by simp [low, z]
          have r : high b = 127 := by simp [high, z]
          simp only [Holds]; omega
        · rw [narrow_spec (by omega) (by omega)]
          simp only [Holds]; omega

inductive Tree where
  | one (x : Sample)
  | fork (a b : Tree)

def leaves : Tree → List Sample
  | .one x => [x]
  | .fork a b => leaves a ++ leaves b

def reduce : Tree → Summary
  | .one x => leaf x
  | .fork a b => combine (reduce a) (reduce b)

def Fits (j : Nat) (x : Sample) : Prop := 3*j ≤ x.val ∧ x.val ≤ 3*j+4
def Allowed (b : Code) (xs : List Sample) (j : Nat) : Prop :=
  Holds (some b) j ∧ ∀ x ∈ xs, Fits j x

theorem tree_spec (t : Tree) (j : Nat) :
    Holds (reduce t) j ↔ j ≤ 127 ∧ ∀ x ∈ leaves t, Fits j x := by
  induction t with
  | one x => simp [reduce, leaves, Fits, leaf_spec]
  | fork a b ia ib =>
    simp only [reduce, combine_spec, ia, ib, leaves, List.forall_mem_append]
    exact ⟨fun p => ⟨p.1.1,p.1.2,p.2.2⟩, fun p => ⟨⟨p.1,p.2.1⟩,p.1,p.2.2⟩⟩

def propose (b : Code) (t : Tree) := combine (some b) (reduce t)

theorem proposal_spec (b : Code) (t : Tree) (j : Nat) :
    Holds (propose b t) j ↔ Allowed b (leaves t) j := by
  rw [propose, combine_spec, tree_spec]
  have h := resident_invariants b
  exact ⟨fun p => ⟨p.1,p.2.2⟩, fun p => ⟨p.1,Nat.le_trans p.1.2 h.2.1,p.2⟩⟩

theorem proposal_order (b : Code) {t u : Tree} (p : (leaves t).Perm (leaves u)) :
    propose b t = propose b u := by
  apply unique_encoding
  intro j
  simp only [proposal_spec, Allowed, p.mem_iff]

theorem refusal_iff (b : Code) (t : Tree) :
    propose b t = none ↔ ¬ ∃ j, Allowed b (leaves t) j := by
  constructor
  · rintro eq ⟨j,h⟩
    have bad := (proposal_spec b t j).mpr h
    rw [eq] at bad
    exact bad
  · intro no
    cases eq : propose b t with
    | none => rfl
    | some c =>
      apply False.elim
      apply no
      refine ⟨low c, (proposal_spec b t _).mp ?_⟩
      rw [eq]
      exact ⟨Nat.le_refl _, (resident_invariants c).1⟩

def center (b : Code) := 3*high b+2

theorem readout_bound {b c : Code} {t : Tree} (ok : propose b t = some c)
    {x : Sample} (mem : x ∈ leaves t) :
    c.val ≠ 0 ∧ center c ≤ 385 ∧ x.val ≤ center c+2 ∧ center c ≤ x.val+2 := by
  have cert (j : Nat) (h : Holds (some c) j) : Fits j x := by
    rw [← ok] at h
    exact ((proposal_spec b t j).mp h).2 x mem
  have hc := resident_invariants c
  have l := cert (low c) ⟨Nat.le_refl _, hc.1⟩
  have r := cert (high c) ⟨hc.1, Nat.le_refl _⟩
  unfold Fits at l r
  unfold center
  refine ⟨?_, by omega⟩
  intro z
  simp [low, high, z] at l r
  omega

/- ByteArray is the serialized object. Words are four consecutive lanes,
   starting at a four-byte boundary relative to the arena's aligned base. -/
abbrev Arena := {a : ByteArray // a.size = 2032}
abbrev Pos := Fin 2032
abbrev Ctx := Fin 1000
abbrev Lane := Fin 4
abbrev Block := Fin 508
abbrev Word := Lane → Code

def addr (i : Ctx) : Pos := ⟨1000+i.val, by omega⟩
def block (i : Ctx) : Block := ⟨250+i.val/4, by omega⟩
def lane (i : Ctx) : Lane := ⟨i.val%4, by omega⟩
def offset (w : Block) (k : Lane) : Pos := ⟨4*w.val+k.val, by omega⟩

theorem layout (i : Ctx) :
    offset (block i) (lane i) = addr i ∧
    ∀ k, 1000 ≤ (offset (block i) k).val ∧ (offset (block i) k).val < 2000 := by
  constructor
  · apply Fin.ext
    simp only [offset, block, lane, addr]
    omega
  · intro k
    simp only [offset, block]
    omega

theorem disjoint {i j : Ctx} (h : i ≠ j) :
    addr i ≠ addr j ∧ (block i = block j → lane i ≠ lane j) := by
  have ne : addr i ≠ addr j := by
    intro eq
    apply h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val eq)
  refine ⟨ne, fun hw hk => ne ?_⟩
  rw [← (layout i).1, ← (layout j).1, hw, hk]

def read (a : Arena) (p : Pos) : Code := a.val[p.val]!.toFin
def store (a : Arena) (p : Pos) (b : Code) : Arena :=
  ⟨a.val.set! p.val (UInt8.ofFin b), by rw [ByteArray.size_set!, a.property]⟩
def field (a : Arena) (i : Ctx) := read a (addr i)
def load (a : Arena) (w : Block) : Word := fun k => read a (offset w k)

theorem store_spec (a : Arena) (p q : Pos) (b : Code) :
    read (store a p b) q = if p = q then b else read a q := by
  have hp : p.val < a.val.size := by rw [a.property]; exact p.isLt
  unfold read store
  simp only [ByteArray.getElem!_set! _ _ _ _ hp]
  by_cases h : p = q
  · subst q; simp only [ite_true]; rfl
  · have ne : p.val ≠ q.val := fun e => h (Fin.ext e)
    simp only [ite_eq_right h, ite_eq_right ne]

theorem arena_ext {a b : Arena} (h : ∀ p, read a p = read b p) : a = b := by
  apply Subtype.ext
  apply ByteArray.ext_getElem (a.property.trans b.property.symm)
  intro i hi hj
  have hi' : i < 2032 := by rw [← a.property]; exact hi
  have same : a.val[i]! = b.val[i]! := UInt8.toFin_inj.mp (h ⟨i, hi'⟩)
  rw [getElem!_pos a.val i hi, getElem!_pos b.val i hj] at same
  exact same

theorem load_field (a : Arena) (i : Ctx) : load a (block i) (lane i) = field a i := by
  unfold load field
  rw [(layout i).1]

def patch (u : Word) (k : Lane) (c : Code) : Word := fun l => if k = l then c else u l

theorem masked_store (a : Arena) (i : Ctx) (c : Code) :
    load (store a (addr i) c) (block i) = patch (load a (block i)) (lane i) c := by
  funext k
  unfold load patch
  rw [store_spec, ← (layout i).1]
  have eq : offset (block i) (lane i) = offset (block i) k ↔ lane i = k :=
    ⟨fun h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)), fun h => by rw [h]⟩
  simp only [eq]

/- A completed operation has one Boolean response. No store on conflict. -/
def publish (a : Arena) (i : Ctx) : Summary → Arena × Bool
  | none => (a, false)
  | some c => (store a (addr i) c, true)

def serial (a : Arena) (i : Ctx) (t : Tree) := publish a i (propose (field a i) t)

theorem commit_spec (a : Arena) (i : Ctx) (t : Tree) :
    ((serial a i t).2 = false ↔ ¬ ∃ j, Allowed (field a i) (leaves t) j) ∧
    ((serial a i t).2 = false → (serial a i t).1 = a) ∧
    ((serial a i t).2 = true → ∀ j, Holds (some (field (serial a i t).1 i)) j ↔
      Allowed (field a i) (leaves t) j) := by
  rw [← refusal_iff]
  unfold serial
  cases eq : propose (field a i) t with
  | none => simp [publish]
  | some c =>
    simp only [publish, Bool.true_eq_false, Option.some_ne_none, iff_self, false_implies,
      true_implies, true_and]
    intro j
    rw [← proposal_spec, eq]
    unfold field
    rw [store_spec, ite_eq_left rfl]

theorem frame (a : Arena) (i : Ctx) (t : Tree) (p : Pos) (h : addr i ≠ p) :
    read (serial a i t).1 p = read a p := by
  unfold serial
  cases propose (field a i) t with
  | none => rfl
  | some c => simp only [publish, store_spec, ite_eq_right h]

theorem neighbor (a : Arena) {i j : Ctx} (ne : i ≠ j) (t : Tree) :
    field (serial a i t).1 j = field a j :=
  frame a i t _ (disjoint ne).1

theorem outside_bank (a : Arena) (i : Ctx) (t : Tree) (p : Pos)
    (outside : p.val < 1000 ∨ 2000 ≤ p.val) : read (serial a i t).1 p = read a p := by
  apply frame
  intro eq
  rw [← eq] at outside
  simp only [addr] at outside
  omega

/- Word compare/exchange. Snapshot is a four-byte value, not an extra arena.
   A failed comparison has no response. Success includes a validated refusal. -/
def attempt (a : Arena) (i : Ctx) (t : Tree) (snap : Word) : Arena × Option Bool :=
  if ∀ k, snap k = load a (block i) k then
    let r := publish a i (propose (snap (lane i)) t)
    (r.1, some r.2)
  else (a, none)

theorem retry_stutters (a : Arena) (i : Ctx) (t : Tree) (snap : Word)
    (changed : snap ≠ load a (block i)) : attempt a i t snap = (a, none) := by
  unfold attempt
  rw [ite_eq_right (fun e => changed (funext e))]

theorem linearization_point (a : Arena) (i : Ctx) (t : Tree) (snap : Word)
    (valid : snap = load a (block i)) :
    attempt a i t snap = ((serial a i t).1, some (serial a i t).2) := by
  subst snap
  unfold attempt serial
  rw [ite_eq_left (fun _ => rfl), load_field]

structure Try where
  id : Nat
  ctx : Ctx
  batch : Tree
  seen : Word

abbrev Reply := Nat × Bool
def execute : Arena → List Try → Arena × List Reply
  | a, [] => (a, [])
  | a, e::es =>
    let r := attempt a e.ctx e.batch e.seen
    let rest := execute r.1 es
    match r.2 with
    | none => rest
    | some y => (rest.1, (e.id,y)::rest.2)

def acceptedComparisons : Arena → List Try → List Try
  | _, [] => []
  | a, e::es =>
    let r := attempt a e.ctx e.batch e.seen
    if r.2.isSome then e :: acceptedComparisons r.1 es else acceptedComparisons r.1 es

def reference : Arena → List Try → Arena × List Reply
  | a, [] => (a, [])
  | a, e::es =>
    let r := serial a e.ctx e.batch
    let rest := reference r.1 es
    (rest.1, (e.id,r.2)::rest.2)

theorem linearizable (a : Arena) (es : List Try) :
    (acceptedComparisons a es).Sublist es ∧
    execute a es = reference a (acceptedComparisons a es) := by
  induction es generalizing a with
  | nil => exact ⟨.slnil, rfl⟩
  | cons e es ih =>
    by_cases h : e.seen = load a (block e.ctx)
    · have step := linearization_point a e.ctx e.batch e.seen h
      have sub := ih (serial a e.ctx e.batch).1
      simp only [acceptedComparisons, execute, step, Option.isSome_some, ite_true, reference]
      exact ⟨.cons_cons _ sub.1, by rw [sub.2]⟩
    · have step := retry_stutters a e.ctx e.batch e.seen h
      simp only [acceptedComparisons, execute, step, Option.isSome_none, Bool.false_eq_true,
        ite_false]
      exact ⟨.cons _ (ih a).1, (ih a).2⟩

/- A tree is one transaction. Feasible trees may also be expanded to
   individually successful updates, or repartitioned without byte drift. -/
def flatten : List Tree → List Sample
  | [] => []
  | t::ts => leaves t ++ flatten ts

def run : Arena → Ctx → List Tree → Arena × List Bool
  | a, _, [] => (a, [])
  | a, i, t::ts =>
    let u := serial a i t
    let v := run u.1 i ts
    (v.1, u.2 :: v.2)

theorem run_frame (a : Arena) (i : Ctx) (ts : List Tree) (p : Pos) (h : addr i ≠ p) :
    read (run a i ts).1 p = read a p := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    simp only [run]
    rw [ih, frame _ _ _ _ h]

theorem successful_run (a : Arena) (i : Ctx) (ts : List Tree) {k : Nat}
    (ok : Allowed (field a i) (flatten ts) k) :
    (run a i ts).2 = List.replicate ts.length true ∧
    ∀ j, Holds (some (field (run a i ts).1 i)) j ↔ Allowed (field a i) (flatten ts) j := by
  induction ts generalizing a with
  | nil => simp [run, Allowed, flatten]
  | cons t ts ih =>
    simp only [Allowed, flatten, List.forall_mem_append] at ok
    have step := commit_spec a i t
    have pass : (serial a i t).2 = true := by
      cases e : (serial a i t).2 with
      | true => rfl
      | false => exact False.elim ((step.1.mp e) ⟨k,ok.1,ok.2.1⟩)
    have next := ih (serial a i t).1 ⟨(step.2.2 pass k).mpr ⟨ok.1,ok.2.1⟩,ok.2.2⟩
    simp only [run, List.length_cons, List.replicate_succ, pass, next.1, true_and]
    intro j
    rw [next.2]
    simp only [Allowed, step.2.2 pass, flatten, List.forall_mem_append, and_assoc]

theorem repartition (a : Arena) (i : Ctx) {ts us : List Tree} {k : Nat}
    (ok : Allowed (field a i) (flatten ts) k) (perm : (flatten ts).Perm (flatten us)) :
    (run a i ts).1 = (run a i us).1 := by
  have congr (j : Nat) : Allowed (field a i) (flatten ts) j ↔
      Allowed (field a i) (flatten us) j := by simp only [Allowed, perm.mem_iff]
  have left := successful_run a i ts ok
  have right := successful_run a i us ((congr _).mp ok)
  apply arena_ext
  intro p
  by_cases eq : addr i = p
  · subst p
    apply Option.some.inj
    apply unique_encoding
    intro j
    exact (left.2 j).trans ((congr j).trans (right.2 j).symm)
  · rw [run_frame a i ts p eq, run_frame a i us p eq]

theorem singleton_expansion (xs : List Sample) : flatten (xs.map Tree.one) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [flatten, leaves, ih]

theorem tree_linearizes (a : Arena) (i : Ctx) (t : Tree) {k : Nat}
    (ok : Allowed (field a i) (leaves t) k) :
    (serial a i t).2 = true ∧
    run a i ((leaves t).map Tree.one) =
      ((serial a i t).1, List.replicate (leaves t).length true) := by
  have yes : Allowed (field a i) (flatten [t]) k := by simpa [flatten] using ok
  have perm : (flatten [t]).Perm (flatten ((leaves t).map Tree.one)) := by
    rw [singleton_expansion]; simp [flatten]
  have votes := (successful_run a i [t] yes).1
  have more := (successful_run a i ((leaves t).map Tree.one)
    (k := k) (by rw [singleton_expansion]; exact ok)).1
  rw [List.length_map] at more
  exact ⟨(List.cons.inj votes).1, Prod.ext (repartition a i yes perm).symm more⟩

theorem promised_prefix (a : Arena) (i : Ctx) (ts : List Tree) (start : Nat)
    (initial : field a i = 0) (limit : start ≤ 383)
    (span : ∀ x ∈ flatten ts, start ≤ x.val ∧ x.val ≤ start+2) :
    (run a i ts).2 = List.replicate ts.length true ∧
    ∀ x ∈ flatten ts, let y := center (field (run a i ts).1 i)
                     x.val ≤ y+2 ∧ y ≤ x.val+2 := by
  have ok : Allowed (field a i) (flatten ts) (start/3) := by
    constructor
    · rw [initial]
      simp [Holds, low, high]
      omega
    · intro x mem
      have := span x mem
      unfold Fits
      omega
  have got := successful_run a i ts ok
  refine ⟨got.1, ?_⟩
  intro x mem
  let c := field (run a i ts).1 i
  have h : Holds (some c) (high c) := ⟨(resident_invariants c).1, Nat.le_refl _⟩
  have fit : Fits (high c) x := ((got.2 _).mp h).2 x mem
  change x.val ≤ center c + 2 ∧ center c ≤ x.val + 2
  unfold Fits at fit
  unfold center
  omega

/- Concrete four-lane contention in the full 2,032-byte arena. -/
def blank : Arena := ⟨⟨Array.replicate 2032 0⟩, by simp [ByteArray.size]⟩
def first : Tree := .one 2
def pair : Tree := .fork (.one 3) (.one 4)
def startMem := store blank (addr 1) 255

theorem blank_read (p : Pos) : read blank p = 0 := by
  have hp : p.val < blank.val.size := by rw [blank.property]; exact p.isLt
  unfold read
  rw [getElem!_pos blank.val p.val hp]
  exact congrArg UInt8.toFin (Array.getElem_replicate (n := 2032) (v := (0 : UInt8))
    (i := p.val) (by simp))

section
variable (a : Arena)
def afterFirst := (serial a 0 first).1
def oldWord := load a (block 0)
def schedule : List Try :=
  [⟨7,0,first,oldWord a⟩, ⟨8,0,pair,oldWord a⟩, ⟨8,0,pair,load (afterFirst a) (block 0)⟩,
   ⟨9,0,.one 5,load (afterFirst a) (block 0)⟩]

theorem contention_trace (empty : field a 0 = 0) (nextByte : field a 1 = 255) :
    (oldWord a) ≠ load (afterFirst a) (block 0) ∧
    attempt (afterFirst a) 0 pair (oldWord a) = ((afterFirst a), none) ∧
    (execute a (schedule a)).2 = [(7,true),(8,true),(9,false)] ∧
    field (execute a (schedule a)).1 0 = 1 ∧
    field (execute a (schedule a)).1 1 = 255 ∧
    center (field (execute a (schedule a)).1 0) + 2 = 4 := by
  have got : propose (field a 0) first = some 1 := by rw [empty]; decide
  have changed : field (afterFirst a) 0 = 1 := by
    unfold afterFirst serial
    rw [got]
    simp [publish, field, store_spec]
  have stale : (oldWord a) ≠ load (afterFirst a) (block 0) := by
    intro h
    have eq := congrFun h (lane 0)
    unfold oldWord at eq
    rw [load_field, load_field, changed, empty] at eq
    exact (by decide : (0 : Code) ≠ 1) eq
  refine ⟨stale, retry_stutters _ _ _ _ stale, ?_⟩
  · have same : serial (afterFirst a) 0 pair = ((afterFirst a), true) := by
      have val : propose (field (afterFirst a) 0) pair = some 1 := by rw [changed]; decide
      unfold serial
      rw [val]
      apply Prod.ext
      · apply arena_ext
        intro p
        simp only [publish, store_spec]
        split
        · next e => subst p; exact changed.symm
        · rfl
      · rfl
    have refuse : serial (afterFirst a) 0 (.one 5) = ((afterFirst a), false) := by
      unfold serial
      rw [changed]
      rfl
    have step : attempt a 0 first (oldWord a) = ((afterFirst a), some true) := by
      rw [linearization_point a 0 first (oldWord a) rfl]
      apply Prod.ext
      · rfl
      · simp [serial, got, publish]
    have again := linearization_point (afterFirst a) 0 pair _ rfl
    have last := linearization_point (afterFirst a) 0 (.one 5) _ rfl
    rw [same] at again
    rw [refuse] at last
    have kept : field (afterFirst a) 1 = 255 := by
      unfold afterFirst
      rw [neighbor _ (by decide)]
      exact nextByte
    simp only [schedule, execute, step, retry_stutters _ _ _ _ stale, again, last,
      changed, kept]
    decide

end

theorem realizable :
    (0 : Ctx) ≠ 1 ∧ block 0 = block 1 ∧ field startMem 0 = 0 ∧
    Allowed (field startMem 0) (flatten [first,pair]) 0 ∧
    (flatten [first,pair]).Perm (flatten [pair,first]) ∧
    (∀ x ∈ flatten [first,pair], 2 ≤ x.val ∧ x.val ≤ 2+2) ∧
    (oldWord startMem) ≠ load (afterFirst startMem) (block 0) ∧
    attempt (afterFirst startMem) 0 pair (oldWord startMem) = ((afterFirst startMem), none) ∧
    (execute startMem (schedule startMem)).2 = [(7,true),(8,true),(9,false)] ∧
    field (execute startMem (schedule startMem)).1 0 = 1 ∧
    field (execute startMem (schedule startMem)).1 1 = 255 ∧
    center (field (execute startMem (schedule startMem)).1 0) + 2 = 4 := by
  have empty : field startMem 0 = 0 := by
    unfold field startMem
    rw [store_spec, ite_eq_right (by decide), blank_read]
  have kept : field startMem 1 = 255 := by simp [field, startMem, store_spec]
  refine ⟨by decide, by decide, empty, ?_, ?_, ?_, contention_trace startMem empty kept⟩
  · rw [empty]
    simp [Allowed, Holds, flatten, leaves, first, pair, Fits, low, high]
    decide
  · exact List.perm_append_comm
  · simp [flatten, first, pair, leaves]
    decide

theorem lost_update :
    propose 0 first = some 1 ∧ propose 0 pair = some 2 ∧
    propose 1 pair = some 1 ∧ propose 2 first = some 1 ∧
    center 2 = 5 ∧ center 2 > 2+2 ∧
    propose 1 (.one 5) = none ∧ propose 3 first = none := by
  decide

#print axioms resident_invariants
#print axioms unique_encoding
#print axioms narrow_spec
#print axioms leaf_spec
#print axioms combine_spec
#print axioms tree_spec
#print axioms proposal_spec
#print axioms proposal_order
#print axioms refusal_iff
#print axioms readout_bound
#print axioms layout
#print axioms disjoint
#print axioms store_spec
#print axioms arena_ext
#print axioms load_field
#print axioms masked_store
#print axioms commit_spec
#print axioms frame
#print axioms neighbor
#print axioms outside_bank
#print axioms retry_stutters
#print axioms linearization_point
#print axioms linearizable
#print axioms run_frame
#print axioms successful_run
#print axioms repartition
#print axioms singleton_expansion
#print axioms tree_linearizes
#print axioms promised_prefix
#print axioms blank_read
#print axioms contention_trace
#print axioms realizable
#print axioms lost_update

end M24
