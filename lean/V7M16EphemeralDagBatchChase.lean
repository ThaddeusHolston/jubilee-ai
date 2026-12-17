import Init

/-!
Query-local occurrence storage and integer chase. Parents are indices in a
selected topological order. The fact index stores no channel or graph edges.
Keys are natural numbers. Wire payloads are full UInt64 words, including zero.
-/
set_option autoImplicit false
namespace Jubilee.V7.M16

structure Node where
  rel : Nat
  parents : List Nat

structure Plan where
  count : Nat
  seed : UInt64
  node : Nat → Node
  prior : ∀ i, i < count → ∀ j ∈ (node i).parents, j < i

/-- Dependency edges and any extra simultaneous reads require different slots. -/
def Proper (d : Plan) (live : Nat → Nat → Prop) (m : Nat) (c : Nat → Nat) : Prop :=
  (∀ i < d.count, c i < m) ∧
  ∀ i < d.count, ∀ j < d.count, i ≠ j →
    (i ∈ (d.node j).parents ∨ j ∈ (d.node i).parents ∨ live i j) → c i ≠ c j

theorem ephemeral_dag_coloring_le_h (d : Plan) (live : Nat → Nat → Prop)
    {H : Nat} (budget : d.count ≤ H) : Proper d live H id :=
  ⟨fun _ hi => Nat.lt_of_lt_of_le hi budget, fun _ _ _ _ ne _ => ne⟩

theorem full_conflict_chi_eq_h (d : Plan) (m : Nat) :
    (∃ c, Proper d (fun _ _ => True) m c) ↔ d.count ≤ m := by
  constructor
  · rintro ⟨c, bound, sep⟩
    have nd : ((List.range d.count).map c).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j hi hj ne
      exact sep i (List.mem_range.mp hi) j (List.mem_range.mp hj)
        ne (.inr (.inr trivial))
    have sub : (List.range d.count).map c ⊆ List.range m := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact List.mem_range.mpr (bound i (List.mem_range.mp hi))
    simpa using nd.length_le_of_subset sub
  · exact fun h => ⟨id, ephemeral_dag_coloring_le_h d _ h⟩

/- Binary search works on a half-open interval. The fuel is a structural
   termination bound. Closed lanes stop immediately. -/
def mid (lo hi : Nat) := lo + (hi - lo) / 2

def lower (key : Nat → Nat) (x : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let j := mid lo hi
      if key j < x then lower key x fuel (j+1) hi else lower key x fuel lo j
    else lo

theorem mid_inside {lo hi : Nat} (h : lo < hi) : lo ≤ mid lo hi ∧ mid lo hi < hi := by
  unfold mid
  omega

theorem lower_bounds (key : Nat → Nat) (x f lo hi : Nat) (h : lo ≤ hi) :
    lo ≤ lower key x f lo hi ∧ lower key x f lo hi ≤ hi := by
  induction f generalizing lo hi with
  | zero => exact ⟨Nat.le_refl _, h⟩
  | succ f ih =>
    simp only [lower]
    split
    · rename_i gap
      have hm := mid_inside gap
      split
      · have := ih (mid lo hi + 1) hi (by omega)
        omega
      · have := ih lo (mid lo hi) hm.1
        omega
    · exact ⟨Nat.le_refl _, h⟩

/-- For sorted data the returned cut is exactly searchsorted(side=left),
    even in the presence of duplicate keys. -/
theorem lower_partition (key : Nat → Nat) (x f lo hi : Nat)
    (fuel : hi - lo ≤ f)
    (sorted : ∀ i j, lo ≤ i → i ≤ j → j < hi → key i ≤ key j)
    (i : Nat) (a : lo ≤ i) (b : i < hi) :
    key i < x ↔ i < lower key x f lo hi := by
  induction f generalizing lo hi with
  | zero => omega
  | succ f ih =>
    have gap : lo < hi := by omega
    have hm := mid_inside gap
    simp only [lower, ite_eq_left gap]
    split
    · rename_i lt
      by_cases left : i ≤ mid lo hi
      · have small := Nat.lt_of_le_of_lt (sorted i _ a left hm.2) lt
        have bd := lower_bounds key x f (mid lo hi + 1) hi (by omega)
        omega
      · exact ih _ _ (by omega)
          (fun j k hj jk hk => sorted j k (by omega) jk hk) (by omega) b
    · rename_i ge
      by_cases right : mid lo hi ≤ i
      · have big := sorted _ i hm.1 right b
        have bd := lower_bounds key x f lo (mid lo hi) hm.1
        omega
      · exact ih _ _ (by omega)
          (fun j k hj jk hk => sorted j k hj jk (by omega)) a (by omega)

/-- Absolute/relative interval simulation. Nothing outside the slice is read. -/
theorem lower_translate (flat key : Nat → Nat) (x off f lo hi : Nat)
    (same : ∀ i, lo ≤ i → i < hi → flat (off+i) = key i) :
    lower flat x f (off+lo) (off+hi) = off + lower key x f lo hi := by
  induction f generalizing lo hi with
  | zero => rfl
  | succ f ih =>
    by_cases gap : lo < hi
    · have hm := mid_inside gap
      have shift : mid (off+lo) (off+hi) = off + mid lo hi := by unfold mid; omega
      simp only [lower, ite_eq_left gap, ite_eq_left (Nat.add_lt_add_left gap off), shift,
        same _ hm.1 hm.2, Nat.add_assoc]
      split
      · exact ih _ _ (fun i a b => same i (by omega) b)
      · exact ih _ _ (fun i a b => same i a (by omega))
    · have stop : ¬ off + lo < off + hi := by omega
      simp only [lower, ite_eq_right gap, ite_eq_right stop]

abbrev Cell := Option UInt64
abbrev Lookup := Nat → Cell

structure Table where
  size : Nat
  key : Nat → Nat
  val : Nat → UInt64

structure Segments where
  start : Nat → Nat
  len : Nat → Nat
  key : Nat → Nat
  val : Nat → UInt64

def Matches (z : Segments) (b : Nat) (t : Table) : Prop :=
  z.len b = t.size ∧ ∀ i < t.size,
    z.key (z.start b + i) = t.key i ∧ z.val (z.start b + i) = t.val i

def fetch (key : Nat → Nat) (val : Nat → UInt64) (x stop p : Nat) : Cell :=
  if p < stop then (if key p = x then some (val p) else none) else none

def search (t : Table) (x : Nat) : Cell :=
  fetch t.key t.val x t.size (lower t.key x t.size 0 t.size)

def position (z : Segments) (b x : Nat) : Nat :=
  lower z.key x (z.len b) (z.start b) (z.start b + z.len b)

def segmented (z : Segments) (b x : Nat) : Cell :=
  fetch z.key z.val x (z.start b + z.len b) (position z b x)

theorem segmented_position_exact (z : Segments) (b : Nat) (t : Table)
    (h : Matches z b t) (x : Nat) :
    position z b x = z.start b + lower t.key x t.size 0 t.size := by
  unfold position
  rw [h.1]
  exact lower_translate _ _ _ _ _ 0 _ (fun i _ hi => (h.2 i hi).1)

theorem segmented_search_row_exact (z : Segments) (b : Nat) (t : Table)
    (h : Matches z b t) : segmented z b = search t := by
  funext x
  unfold segmented search
  rw [segmented_position_exact z b t h, h.1]
  generalize lower t.key x t.size 0 t.size = p
  by_cases hp : p < t.size
  · simp only [fetch, Nat.add_lt_add_iff_left, hp, ite_true, (h.2 p hp).1, (h.2 p hp).2]
  · simp only [fetch, Nat.add_lt_add_iff_left, ite_eq_right hp]

def Strict (t : Table) := ∀ i j, i < j → j < t.size → t.key i < t.key j

theorem search_iff (t : Table) (s : Strict t) (x : Nat) (v : UInt64) :
    search t x = some v ↔ ∃ i < t.size, t.key i = x ∧ t.val i = v := by
  let p := lower t.key x t.size 0 t.size
  change fetch t.key t.val x t.size p = some v ↔ _
  constructor
  · unfold fetch
    split
    · rename_i hp
      split
      · rename_i eq
        exact fun hv => ⟨p, hp, eq, Option.some.inj hv⟩
      · intro h; cases h
    · intro h; cases h
  · rintro ⟨i, hi, eq, ev⟩
    have sorted : ∀ a b, 0 ≤ a → a ≤ b → b < t.size → t.key a ≤ t.key b := by
      intro a b _ ab hb
      cases Nat.eq_or_lt_of_le ab with
      | inl e => rw [e]; exact Nat.le_refl _
      | inr lt => exact Nat.le_of_lt (s _ _ lt hb)
    have cut : ∀ j, j < t.size → (t.key j < x ↔ j < p) :=
      fun j hj => lower_partition _ _ _ _ _ (by omega) sorted j (Nat.zero_le _) hj
    have pi : p = i := by
      have ub := cut i hi
      by_cases lt : p < i
      · have := (cut p (by omega)).mp (eq ▸ s p i lt hi)
        omega
      · omega
    simp only [fetch, pi, ite_eq_left hi, ite_eq_left eq, ev]


/- A single sorted effective view per lane. UID is an edit identity, never
   a port. Uniqueness of keys is enforced on the resolved table. -/
structure Fact where
  uid : Nat
  code : Nat
  word : UInt64

def Indexed (t : Table) (bank : List Fact) : Prop :=
  Strict t ∧ ∀ x v, (∃ i < t.size, t.key i = x ∧ t.val i = v) ↔
    ∃ e ∈ bank, e.code = x ∧ e.word = v

theorem search_perm {a b : List Fact} {t u : Table}
    (ha : Indexed t a) (hb : Indexed u b) (order : a.Perm b) :
    search t = search u := by
  funext x
  apply Option.ext
  intro v
  rw [search_iff t ha.1, search_iff u hb.1, ha.2, hb.2]
  simp only [order.mem_iff]

def cut (uid : Nat) (bank : List Fact) := bank.filter fun e => e.uid != uid

theorem excise_fresh (l r : List Fact) (e : Fact)
    (fresh : ∀ a ∈ l ++ r, a.uid ≠ e.uid) : cut e.uid (l ++ e :: r) = l ++ r := by
  have keep : cut e.uid (l ++ r) = l ++ r :=
    List.filter_eq_self.mpr fun x h => bne_iff_ne.mpr (fresh x h)
  unfold cut at keep ⊢
  rw [List.filter_append, List.filter_cons]
  simpa only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.filter_append] using keep

def keyCode (s r : Nat) := 65536 * s + r

theorem keyCode_injective (a b r s : Nat) (hr : r < 65536) (hs : s < 65536) :
    keyCode a r = keyCode b s ↔ a = b ∧ r = s := by
  unfold keyCode
  omega

theorem keyCode_fits {s r : Nat} (h : s < 2^48) (g : r < 65536) :
    keyCode s r < 2^64 := by
  calc
    _ < 65536 * s + 65536 := Nat.add_lt_add_left g _
    _ = 65536 * (s+1) := (Nat.mul_succ _ _).symm
    _ ≤ 65536 * 2^48 := Nat.mul_le_mul_left _ h
    _ = _ := by decide

abbrev Memory := Nat → Cell

/-- A nonempty port list has a strict XOR join. Any failed input poisons
    the join. A root instead reads the query seed. -/
def joinWords (m : Memory) : List Nat → Cell
  | [] => some 0
  | j :: js => (m j).bind fun x => (joinWords m js).map fun y => x ^^^ y

def subject (seed : UInt64) (m : Memory) (ps : List Nat) : Cell :=
  if ps.isEmpty then some seed else joinWords m ps

def step (find : Lookup) (seed : UInt64) (r : Nat) (ps : List Nat) (m : Memory) : Cell :=
  (subject seed m ps).bind fun s =>
    if s.toNat < 2^48 ∧ r < 65536 then find (keyCode s.toNat r) else none

theorem missing_parent_blocks (m : Memory) (ps : List Nat) (j : Nat)
    (hj : j ∈ ps) (dead : m j = none) (find : Lookup) (seed : UInt64) (r : Nat) :
    step find seed r ps m = none := by
  have miss : joinWords m ps = none := by
    induction ps with
    | nil => cases hj
    | cons a ps ih =>
      cases List.mem_cons.mp hj with
      | inl e => subst a; simp [joinWords, dead]
      | inr mem => simp [joinWords, ih mem]
  cases ps with
  | nil => cases hj
  | cons a ps => simp [step, subject, miss]

def scalar (d : Plan) (find : Lookup) : Nat → Memory
  | 0 => fun _ => none
  | n+1 =>
    let prev := scalar d find n
    fun j => if j = n then
        if n < d.count then step find d.seed (d.node n).rel (d.node n).parents prev
        else none
      else prev j

theorem uncommitted_empty (d : Plan) (find : Lookup) (n j : Nat) (future : n ≤ j) :
    scalar d find n j = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scalar, ite_eq_right (show j ≠ n by omega)]
    exact ih (by omega)

theorem committed_stable (d : Plan) (find : Lookup) (j n : Nat) (h : j < n) :
    scalar d find n j = scalar d find (j+1) j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : j = n
    · rw [e]
    · simpa only [scalar, ite_eq_right e] using ih (by omega)

theorem parent_committed (d : Plan) (find : Lookup) (i j : Nat)
    (hi : i < d.count) (hj : j ∈ (d.node i).parents) :
    scalar d find i j = scalar d find d.count j := by
  have earlier := d.prior i hi j hj
  exact (committed_stable d find j i earlier).trans
    (committed_stable d find j d.count (Nat.lt_trans earlier hi)).symm

theorem scalar_done (d : Plan) (find : Lookup) (n : Nat) (h : d.count ≤ n) :
    scalar d find n = scalar d find d.count := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    by_cases he : d.count = n+1
    · rw [he]
    · have le : d.count ≤ n := by omega
      funext j
      rw [← ih le]
      simp only [scalar, ite_eq_right (Nat.not_lt.mpr le)]
      split
      · rename_i e
        subst j
        exact (uncommitted_empty d find n n (Nat.le_refl _)).symm
      · rfl

/-- Rebuilds may use different physical arrays. The same resolved facts
    suffice for equality of every committed and uncommitted cell. -/
theorem replay_perm (d : Plan) (n : Nat) {a b : List Fact} {t u : Table}
    (ha : Indexed t a) (hb : Indexed u b) (order : a.Perm b) :
    scalar d (search t) n = scalar d (search u) n := by
  rw [search_perm ha hb order]

theorem hot_eq_cold (d : Plan) (n : Nat) (l r : List Fact) (e : Fact)
    (fresh : ∀ a ∈ l ++ r, a.uid ≠ e.uid) {t u : Table}
    (hot : Indexed t (cut e.uid (l ++ e :: r))) (cold : Indexed u (l ++ r)) :
    scalar d (search t) n = scalar d (search u) n := by
  rw [excise_fresh l r e fresh] at hot
  exact replay_perm d n hot cold (.refl _)

def slot (B b i : Nat) := B * i + b

theorem slot_decode {B b : Nat} (hb : b < B) (i : Nat) :
    slot B b i / B = i ∧ slot B b i % B = b := by
  have pos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  unfold slot
  rw [Nat.mul_add_div pos, Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

theorem slot_in_range {B b i H : Nat} (hb : b < B) (hi : i < H) :
    slot B b i < B * H := by
  calc
    _ < B * i + B := Nat.add_lt_add_left hb _
    _ = B * (i+1) := (Nat.mul_succ B i).symm
    _ ≤ B * H := Nat.mul_le_mul_left _ hi

theorem slot_no_alias {B b c i j : Nat} (hb : b < B) (hc : c < B)
    (same : slot B b i = slot B c j) : i = j ∧ b = c := by
  have x := slot_decode hb i
  rw [same] at x
  have y := slot_decode hc j
  exact ⟨x.1.symm.trans y.1, x.2.symm.trans y.2⟩

/-- Lane vectors for seed and count. The other planes use occurrence-major
    addressing. A port slice is the ordered list read at its offset and count. -/
structure Code where
  count : Nat → Nat
  seed : Nat → UInt64
  rel : Nat → Nat
  ports : Nat → List Nat

def Compiled (p : Code) (B b : Nat) (d : Plan) : Prop :=
  p.count b = d.count ∧ p.seed b = d.seed ∧ ∀ i < d.count,
    p.rel (slot B b i) = (d.node i).rel ∧ p.ports (slot B b i) = (d.node i).parents

def pack (B : Nat) (ds : Nat → Plan) : Code where
  count b := (ds b).count
  seed b := (ds b).seed
  rel a := ((ds (a%B)).node (a/B)).rel
  ports a := ((ds (a%B)).node (a/B)).parents

theorem pack_exact (ds : Nat → Plan) {B b : Nat} (hb : b < B) :
    Compiled (pack B ds) B b (ds b) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i _
  obtain ⟨q, r⟩ := slot_decode hb i
  simp only [pack, q, r, and_self]

/-- The parent buffer is flat. Consecutive offsets delimit one occurrence,
    with an empty span for a root or a padded lane. -/
def base (xs : List (List Nat)) (i : Nat) := (xs.take i).flatten.length

def portSpan (xs : List (List Nat)) (i : Nat) :=
  (xs.flatten.drop (base xs i)).take (base xs (i+1) - base xs i)

theorem portSpan_exact (xs : List (List Nat)) (i : Nat) (hi : i < xs.length) :
    portSpan xs i = xs[i] := by
  have width : base xs (i+1) - base xs i = xs[i].length := by
    unfold base
    rw [List.take_succ_eq_append_getElem hi, List.flatten_append, List.length_append,
      Nat.add_sub_cancel_left, List.flatten_cons, List.flatten_nil, List.append_nil]
  have splitAt : xs.flatten = (xs.take i).flatten ++ (xs[i] ++ (xs.drop (i+1)).flatten) := by
    have e := congrArg List.flatten (List.take_append_drop i xs)
    rw [List.drop_eq_getElem_cons hi, List.flatten_append, List.flatten_cons] at e
    exact e.symm
  unfold portSpan
  rw [width, splitAt]
  exact (congrArg (List.take xs[i].length) List.drop_left).trans List.take_left

def portRows (p : Code) (B H : Nat) :=
  (List.range (B * H)).map fun a =>
    if a / B < p.count (a % B) then p.ports a else []

def compress (p : Code) (B H : Nat) : Code :=
  {p with ports := portSpan (portRows p B H)}

theorem compress_exact (p : Code) {B b H : Nat} (hb : b < B)
    (d : Plan) (fits : d.count ≤ H) (cp : Compiled p B b d) :
    Compiled (compress p B H) B b d := by
  refine ⟨cp.1, cp.2.1, ?_⟩
  intro i hi
  have lt := slot_in_range hb (Nat.lt_of_lt_of_le hi fits)
  have inRows : slot B b i < (portRows p B H).length := by simpa [portRows] using lt
  refine ⟨(cp.2.2 i hi).1, ?_⟩
  change portSpan (portRows p B H) _ = _
  rw [portSpan_exact _ _ inRows]
  obtain ⟨q, r⟩ := slot_decode hb i
  simp only [portRows, List.getElem_map, List.getElem_range, q, r, cp.1,
    ite_eq_left hi, (cp.2.2 i hi).2]

structure Slab where
  valid : Nat → Bool
  word : Nat → UInt64

def fields (o : Cell) : Bool × UInt64 := (o.isSome, o.getD 0)

def readLane (s : Slab) (B b : Nat) : Memory := fun i =>
  let a := slot B b i
  if s.valid a then some (s.word a) else none

/-- One barrier commits only stripe n. All source loads come from old. -/
def commit (old : Slab) (B n : Nat) (f : Nat → Cell) : Slab where
  valid a := if a/B = n then (fields (f (a%B))).1 else old.valid a
  word a := if a/B = n then (fields (f (a%B))).2 else old.word a

def stripe (s : Slab) (B b i : Nat) := (s.valid (slot B b i), s.word (slot B b i))

theorem commit_exact (old : Slab) {B b : Nat} (hb : b < B) (n i : Nat) (f : Nat → Cell) :
    stripe (commit old B n f) B b i =
      if i = n then fields (f b) else stripe old B b i := by
  obtain ⟨q, r⟩ := slot_decode hb i
  simp only [stripe, commit, q, r]
  split <;> rfl

theorem readback (s : Slab) (B b : Nat) (m : Memory)
    (h : ∀ i, stripe s B b i = fields (m i)) : readLane s B b = m := by
  funext i
  have e := h i
  unfold stripe fields at e
  have a := congrArg Prod.fst e
  have w := congrArg Prod.snd e
  cases hm : m i <;> simp [readLane, hm] at a w ⊢ <;> simp [a, w]

def replay (p : Code) (z : Segments) (B : Nat) : Nat → Slab
  | 0 => ⟨fun _ => false, fun _ => 0⟩
  | n+1 =>
    let old := replay p z B n
    commit old B n fun b =>
      if n < p.count b then
        let a := slot B b n
        step (segmented z b) (p.seed b) (p.rel a) (p.ports a) (readLane old B b)
      else none

/-- Equality includes both planes, invalid payload bits, all prefixes,
    nonuniform plan lengths and arbitrary padding outside active descriptors. -/
theorem soa_replay_eq_scalar (p : Code) (z : Segments) {B b : Nat} (hb : b < B)
    (d : Plan) (t : Table) (cp : Compiled p B b d) (hz : Matches z b t) (n : Nat) :
    ∀ i, stripe (replay p z B n) B b i = fields (scalar d (search t) n i) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro i
    have reads := readback _ _ _ _ ih
    simp only [replay, commit_exact _ hb, scalar, cp.1, cp.2.1, reads,
      segmented_search_row_exact z b t hz]
    by_cases eq : i = n
    · by_cases live : n < d.count
      · simp only [ite_eq_left eq, ite_eq_left live, (cp.2.2 n live).1, (cp.2.2 n live).2]
      · simp only [ite_eq_left eq, ite_eq_right live]
    · simp only [ite_eq_right eq, ih]

def le64 (w : UInt64) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat (w.toNat / 256^i)

def emit (H : Nat) (m : Memory) : List UInt8 :=
  (List.range H).flatMap fun i =>
    (if (m i).isSome then 1 else 0) :: le64 ((m i).getD 0)

def packet (p : Code) (z : Segments) (B b rounds : Nat) :=
  emit (p.count b) (readLane (replay p z B rounds) B b)

theorem packet_scalar (p : Code) (z : Segments) {B b : Nat} (hb : b < B)
    (d : Plan) (t : Table) (cp : Compiled p B b d) (hz : Matches z b t)
    (rounds : Nat) (done : d.count ≤ rounds) :
    packet p z B b rounds = emit d.count (scalar d (search t) d.count) := by
  unfold packet
  rw [cp.1, readback _ _ _ _ (soa_replay_eq_scalar p z hb d t cp hz rounds),
    scalar_done d _ rounds done]

theorem batch16_vs_batch1_zero_diff (p q : Code) (z y : Segments)
    (b : Fin 16) (d : Plan) (t : Table) (n : Nat) (h : d.count ≤ n)
    (mixed : Compiled p 16 b.val d) (single : Compiled q 1 0 d)
    (hz : Matches z b.val t) (hy : Matches y 0 t) :
    packet p z 16 b.val n = packet q y 1 0 d.count := by
  rw [packet_scalar p z b.isLt d t mixed hz n h,
    packet_scalar q y (by decide : 0 < 1) d t single hy d.count (Nat.le_refl _)]

/- Concrete realizations. Branches 1 and 2 both consume occurrence 0.
   Their join needs 6 XOR 7 = 1 to select the terminal payload. -/
def diamond : Plan where
  count := 4
  seed := 1
  node i := match i with
    | 0 => ⟨1, []⟩
    | 1 => ⟨2, [0]⟩
    | 2 => ⟨3, [0]⟩
    | _ => ⟨4, [1,2]⟩
  prior := by
    intro i hi j hj
    match i with
    | 0 | 1 | 2 | _+3 => simp at hj <;> omega

def exampleTable : Table where
  size := 4
  key i := [65537,65540,131074,131075][i]?.getD 0
  val i := [2,0x0123456789abcdef,6,7][i]?.getD 0

theorem witness_diamond :
    let m := scalar diamond (search exampleTable) 4
    m 0 = some 2 ∧ m 1 = some 6 ∧ m 2 = some 7 ∧ m 3 = some 0x0123456789abcdef ∧
    ¬ ∃ c, Proper diamond (fun _ _ => True) 3 c := by
  dsimp only
  rw [full_conflict_chi_eq_h]
  decide

def short : Plan where
  count := 1
  seed := 1
  node _ := ⟨4, []⟩
  prior := by simp

def mixedPlans (b : Nat) := if b = 15 then diamond else short

def mixedIndex : Segments where
  start b := if b = 15 then 4 else if b = 1 then 1 else 0
  len b := if b = 15 then 4 else 1
  key a := if a < 4 then (if a = 0 then 65537 else 65540) else exampleTable.key (a-4)
  val a := if a < 4 then (if a = 0 then 2 else 0) else exampleTable.val (a-4)

def mixedCode := pack 16 mixedPlans

theorem witness_mixed16 :
    packet mixedCode mixedIndex 16 0 4 = [0,0,0,0,0,0,0,0,0] ∧
    packet mixedCode mixedIndex 16 1 4 = [1,0,0,0,0,0,0,0,0] ∧
    packet mixedCode mixedIndex 16 15 4 =
      [1,2,0,0,0,0,0,0,0, 1,6,0,0,0,0,0,0,0, 1,7,0,0,0,0,0,0,0,
       1,239,205,171,137,103,69,35,1] := by decide

/-- A successful hit at the next row's first key is a false positive
    when a local end check is replaced by a physical allocation check. -/
theorem counter_segment_bleed :
    position mixedIndex 0 65540 = 1 ∧ segmented mixedIndex 0 65540 = none ∧
    fetch mixedIndex.key mixedIndex.val 65540 8 (position mixedIndex 0 65540) = some 0 ∧
    segmented mixedIndex 1 65540 = some 0 := by decide

theorem counter_shared_lane :
    let s := replay mixedCode mixedIndex 16 4
    readLane s 16 0 0 = none ∧ readLane s 16 1 0 = some 0 ∧
    readLane s 16 15 3 ≠ readLane s 16 0 3 := by decide

theorem counter_unsorted :
    let t : Table := ⟨2, fun i => if i = 0 then 8 else 3, fun _ => 17⟩
    t.key 0 = 8 ∧ search t 8 = none := by decide

end Jubilee.V7.M16

#print axioms Jubilee.V7.M16.ephemeral_dag_coloring_le_h
#print axioms Jubilee.V7.M16.full_conflict_chi_eq_h
#print axioms Jubilee.V7.M16.mid_inside
#print axioms Jubilee.V7.M16.lower_bounds
#print axioms Jubilee.V7.M16.lower_partition
#print axioms Jubilee.V7.M16.lower_translate
#print axioms Jubilee.V7.M16.segmented_position_exact
#print axioms Jubilee.V7.M16.segmented_search_row_exact
#print axioms Jubilee.V7.M16.search_iff
#print axioms Jubilee.V7.M16.search_perm
#print axioms Jubilee.V7.M16.excise_fresh
#print axioms Jubilee.V7.M16.keyCode_injective
#print axioms Jubilee.V7.M16.keyCode_fits
#print axioms Jubilee.V7.M16.missing_parent_blocks
#print axioms Jubilee.V7.M16.uncommitted_empty
#print axioms Jubilee.V7.M16.committed_stable
#print axioms Jubilee.V7.M16.parent_committed
#print axioms Jubilee.V7.M16.scalar_done
#print axioms Jubilee.V7.M16.replay_perm
#print axioms Jubilee.V7.M16.hot_eq_cold
#print axioms Jubilee.V7.M16.slot_decode
#print axioms Jubilee.V7.M16.slot_in_range
#print axioms Jubilee.V7.M16.slot_no_alias
#print axioms Jubilee.V7.M16.pack_exact
#print axioms Jubilee.V7.M16.portSpan_exact
#print axioms Jubilee.V7.M16.compress_exact
#print axioms Jubilee.V7.M16.commit_exact
#print axioms Jubilee.V7.M16.readback
#print axioms Jubilee.V7.M16.soa_replay_eq_scalar
#print axioms Jubilee.V7.M16.packet_scalar
#print axioms Jubilee.V7.M16.batch16_vs_batch1_zero_diff
#print axioms Jubilee.V7.M16.witness_diamond
#print axioms Jubilee.V7.M16.witness_mixed16
#print axioms Jubilee.V7.M16.counter_segment_bleed
#print axioms Jubilee.V7.M16.counter_shared_lane
#print axioms Jubilee.V7.M16.counter_unsorted
