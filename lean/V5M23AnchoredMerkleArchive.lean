import Init

/-! V5-M23. A balanced positional archive. Hash assumptions are restricted to
    pairs of inputs in the compared openings, never global for fixed-size hashes. -/
namespace M23

def depth (k : Nat) := if k ≤ 1 then 0 else (k - 1).log2 + 1

theorem depth_le_iff (k d : Nat) : depth k ≤ d ↔ k ≤ 2 ^ d := by
  unfold depth
  split
  next h =>
    have := Nat.one_le_pow d 2 (by decide)
    omega
  next h =>
    have hlog := Nat.log2_lt (k := d) (n := k - 1) (by omega)
    omega

theorem depth_tight (k : Nat) :
    k ≤ 2 ^ depth k ∧ (∀ d, d < depth k → 2 ^ d < k) := by
  refine ⟨(depth_le_iff k _).mp (Nat.le_refl _), ?_⟩
  intro d hd
  exact Nat.lt_of_not_ge fun he => (Nat.not_le_of_lt hd) ((depth_le_iff k d).mpr he)

-- No unrolling of large trees.
theorem million_frontier (k : Nat) :
    (depth k ≤ 20 ↔ k ≤ 1048576) ∧ (524288 < k → 1048576 ≥ k → depth k = 20) := by
  have hu : depth k ≤ 20 ↔ k ≤ 1048576 := depth_le_iff k 20
  have hl : depth k ≤ 19 ↔ k ≤ 524288 := depth_le_iff k 19
  exact ⟨hu, by omega⟩

structure Record where
  id : Nat
  payload : Nat
  deriving DecidableEq

structure Snapshot where
  store : Nat
  epoch : Nat
  count : Nat
  atPos : Nat → Record

structure Header (D : Type) where
  store : Nat
  epoch : Nat
  count : Nat
  root : D
  deriving DecidableEq

inductive Input (D : Type) where
  | leaf (index : Nat) (r : Record)
  | pad
  | node (left right : D)
  | tip (a : Header D)

variable {D : Type} (H : Input D → D)

def tree (s : Snapshot) (b : Nat) : Nat → D
  | 0 => H (if b < s.count then .leaf b (s.atPos b) else .pad)
  | d + 1 => H (.node (tree s b d) (tree s (b + 2 ^ d) d))

def siblings (s : Snapshot) (b i : Nat) : Nat → List D
  | 0 => []
  | d + 1 =>
    let m := b + 2 ^ d
    if i < m then tree H s m d :: siblings s b i d
    else tree H s b d :: siblings s m i d

def manifest (s : Snapshot) : Header D :=
  ⟨s.store, s.epoch, s.count, tree H s 0 (depth s.count)⟩

def proofFor (s : Snapshot) (i : Nat) := siblings H s 0 i (depth s.count)

-- Root first. The verifier only knows the opening and the requested position.
def frame (i : Nat) (r : Record) (b : Nat) : List D → Input D
  | [] => .leaf i r
  | t :: p =>
    let m := b + 2 ^ p.length
    if i < m then .node (H (frame i r b p)) t
    else .node t (H (frame i r m p))

theorem path_length (s : Snapshot) (b i d : Nat) : (siblings H s b i d).length = d := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    simp only [siblings]
    split <;> simp [ih]

theorem path_reconstruct (s : Snapshot) (i : Nat) (hi : i < s.count)
    (b d : Nat) (lo : b ≤ i) (up : i < b + 2 ^ d) :
    H (frame H i (s.atPos i) b (siblings H s b i d)) = tree H s b d := by
  induction d generalizing b with
  | zero =>
    have : b = i := by simp only [Nat.pow_zero] at up; omega
    subst b
    simp [siblings, frame, tree, hi]
  | succ d ih =>
    rw [Nat.pow_succ] at up
    by_cases h : i < b + 2 ^ d
    · simp only [siblings, ite_eq_left h, frame, path_length, tree, ih b lo h]
    · simp only [siblings, ite_eq_right h, frame, path_length, tree,
        ih (b + 2 ^ d) (by omega) (by omega)]

-- The finite no-collision event. Only compare corresponding frames. In the
-- malformed-length case the verifier rejects before any path assumption is used.
def Binds (a b : Input D) : Prop := H a = H b → a = b

def PathBound (i : Nat) (r v : Record) (b : Nat) : List D → List D → Prop
  | [], [] => Binds H (.leaf i r) (.leaf i v)
  | t :: p, u :: q =>
    Binds H (frame H i r b (t :: p)) (frame H i v b (u :: q)) ∧
    PathBound i r v (if i < b + 2 ^ p.length then b else b + 2 ^ p.length) p q
  | _, _ => True

theorem path_unique (i : Nat) (r v : Record) (b : Nat) (p q : List D)
    (len : p.length = q.length) (hb : PathBound H i r v b p q)
    (eq : H (frame H i r b p) = H (frame H i v b q)) :
    r = v ∧ p = q := by
  induction p generalizing q b with
  | nil =>
    cases q with
    | nil =>
      have e : Input.leaf (D := D) i r = .leaf i v := hb eq
      exact ⟨(Input.leaf.inj e).2, rfl⟩
    | cons => simp at len
  | cons t p ih =>
    cases q with
    | nil => simp at len
    | cons u q =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      rw [PathBound] at hb
      have e := hb.1 eq
      have sub := hb.2
      by_cases h : i < b + 2 ^ p.length
      · simp only [frame, ← len, ite_eq_left h, Input.node.injEq] at e
        rw [ite_eq_left h] at sub
        obtain ⟨hr, hp⟩ := ih b q len sub e.1
        exact ⟨hr, by rw [e.2, hp]⟩
      · simp only [frame, ← len, ite_eq_right h, Input.node.injEq] at e
        rw [ite_eq_right h] at sub
        obtain ⟨hr, hp⟩ := ih _ q len sub e.2
        exact ⟨hr, by rw [e.1, hp]⟩

structure Opening (D : Type) where
  hdr : Header D
  row : Record
  path : List D
  deriving DecidableEq

def honest (s : Snapshot) (i : Nat) : Opening D :=
  ⟨manifest H s, s.atPos i, proofFor H s i⟩

def tipHash (a : Header D) := H (.tip a)

def Accept (store i key : Nat) (w : Option D) (o : Opening D) : Prop :=
  w = some (tipHash H o.hdr) ∧ o.hdr.store = store ∧ i < o.hdr.count ∧
  o.row.id = key ∧ o.path.length = depth o.hdr.count ∧
  H (frame H i o.row 0 o.path) = o.hdr.root

theorem honest_pass (s : Snapshot) (i : Nat) (hi : i < s.count) :
    Accept H s.store i (s.atPos i).id (some (tipHash H (manifest H s))) (honest H s i) := by
  refine ⟨rfl, rfl, hi, rfl, path_length H s 0 i _, ?_⟩
  exact path_reconstruct H s i hi 0 _ (Nat.zero_le _) (by
    simpa using Nat.lt_of_lt_of_le hi (depth_tight s.count).1)

-- The independent service returns the latest authenticated tipHash or fails closed.
-- It is quantified over every disk header, including restored and fabricated ones.
structure Wall (store : Nat) (allowed : Record → Prop) (log : Nat → Snapshot)
    (read : Nat → Header D → Option D) : Prop where
  home : ∀ n, (log n).store = store
  grows : ∀ m n, m < n → (log m).epoch < (log n).epoch
  consent : ∀ n i, i < (log n).count → allowed ((log n).atPos i)
  current : ∀ n a z, read n a = some z → z = tipHash H (manifest H (log n))

variable {store : Nat} {allowed : Record → Prop} {log : Nat → Snapshot}
  {read : Nat → Header D → Option D}

theorem tip_binding (wall : Wall H store allowed log read) (n i key : Nat) (o : Opening D)
    (ht : Binds H (.tip o.hdr) (.tip (manifest H (log n))))
    (ok : Accept H store i key (read n o.hdr) o) :
    o.hdr = manifest H (log n) := by
  exact Input.tip.inj (ht (wall.current n o.hdr _ ok.1))

theorem recall_iff (wall : Wall H store allowed log read) (n i key : Nat) (o : Opening D)
    (ht : Binds H (.tip o.hdr) (.tip (manifest H (log n))))
    (hp : PathBound H i o.row ((log n).atPos i) 0 o.path (proofFor H (log n) i)) :
    Accept H store i key (read n o.hdr) o ↔
    read n o.hdr ≠ none ∧ i < (log n).count ∧ ((log n).atPos i).id = key ∧
    allowed o.row ∧ o = honest H (log n) i := by
  constructor
  · intro ok
    have ha := tip_binding H wall n i key o ht ok
    obtain ⟨hw, _, hi, hk, hl, hr⟩ := ok
    rw [ha] at hi hl hr
    have hx := honest_pass H (log n) i hi
    have hlen := hx.2.2.2.2.1
    have hroot := hx.2.2.2.2.2
    obtain ⟨he, ep⟩ := path_unique H i o.row ((log n).atPos i) 0 o.path
      (proofFor H (log n) i) (hl.trans hlen.symm) hp (hr.trans hroot.symm)
    refine ⟨by simp [hw], hi, he ▸ hk, he.symm ▸ wall.consent n i hi, ?_⟩
    cases o
    simp only [honest, Opening.mk.injEq]
    exact ⟨ha, he, ep⟩
  · rintro ⟨hw, hi, hk, _, rfl⟩
    cases e : read n (honest H (log n) i).hdr with
    | none => exact False.elim (hw e)
    | some z =>
      rw [wall.current n _ z e, ← hk, ← wall.home n]
      exact honest_pass H _ _ hi

theorem accepted_depth (wall : Wall H store allowed log read) (n i key : Nat) (o : Opening D)
    (ht : Binds H (.tip o.hdr) (.tip (manifest H (log n))))
    (ok : Accept H store i key (read n o.hdr) o) (d : Nat) :
    o.path.length ≤ d ↔ (log n).count ≤ 2 ^ d := by
  rw [ok.2.2.2.2.1, tip_binding H wall n i key o ht ok]
  exact depth_le_iff _ d

theorem reject_deviation (wall : Wall H store allowed log read) (n i key : Nat) (o : Opening D)
    (ht : Binds H (.tip o.hdr) (.tip (manifest H (log n))))
    (bad : o.hdr.store ≠ store ∨ o.hdr.epoch < (log n).epoch ∨
      (log n).epoch < o.hdr.epoch ∨ o.hdr.count ≠ (log n).count ∨
      o.hdr.root ≠ (manifest H (log n)).root) :
    ¬ Accept H store i key (read n o.hdr) o := by
  intro ok
  rw [tip_binding H wall n i key o ht ok] at bad
  simp [manifest, wall.home n] at bad

theorem reject_absent (a i key : Nat) (o : Opening D) :
    ¬ Accept H a i key none o := by
  intro h
  cases h.1

theorem reject_other_commit (wall : Wall H store allowed log read)
    (m n i key : Nat) (diff : m ≠ n) (o : Opening D) (he : o.hdr.epoch = (log m).epoch)
    (ht : Binds H (.tip o.hdr) (.tip (manifest H (log n)))) :
    ¬ Accept H store i key (read n o.hdr) o := by
  apply reject_deviation H wall n i key o ht
  rw [he]
  rcases Nat.lt_or_gt_of_ne diff with h | h
  · exact Or.inr (Or.inl (wall.grows m n h))
  · exact Or.inr (Or.inr (Or.inl (wall.grows n m h)))

-- Concrete reduction to a collision among the two short verification traces.
def calls (i : Nat) (r : Record) (b : Nat) : List D → List (Input D)
  | [] => [.leaf i r]
  | t :: p => frame H i r b (t :: p) ::
    calls i r (if i < b + 2 ^ p.length then b else b + 2 ^ p.length) p

def traceOf (i : Nat) (o : Opening D) := Input.tip o.hdr :: calls H i o.row 0 o.path

theorem trace_length (i : Nat) (o : Opening D) :
    (traceOf H i o).length = o.path.length + 2 := by
  have aux (b : Nat) (p : List D) : (calls H i o.row b p).length = p.length + 1 := by
    induction p generalizing b with
    | nil => rfl
    | cons t p ih => simp [calls, ih]
  simp [traceOf, aux]

theorem trace_binding (i : Nat) (r v : Record) (b : Nat) (p q : List D)
    (len : p.length = q.length)
    (safe : ∀ a ∈ calls H i r b p, ∀ c ∈ calls H i v b q, Binds H a c) :
    PathBound H i r v b p q := by
  induction p generalizing b q with
  | nil =>
    cases q with
    | nil => exact safe _ (by simp [calls]) _ (by simp [calls])
    | cons => simp at len
  | cons t p ih =>
    cases q with
    | nil => simp at len
    | cons u q =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [calls, ← len] at safe
      exact ⟨safe _ List.mem_cons_self _ List.mem_cons_self,
        ih _ q len (fun a ha c hc => safe a (List.mem_cons_of_mem _ ha)
          c (List.mem_cons_of_mem _ hc))⟩

theorem forgery_collision (wall : Wall H store allowed log read) (n i key : Nat) (o : Opening D)
    (ok : Accept H store i key (read n o.hdr) o) (bad : o ≠ honest H (log n) i) :
    ∃ a ∈ traceOf H i o, ∃ c ∈ traceOf H i (honest H (log n) i), a ≠ c ∧ H a = H c := by
  apply Classical.byContradiction
  intro no
  have safe : ∀ a ∈ traceOf H i o, ∀ c ∈ traceOf H i (honest H (log n) i), Binds H a c :=
    fun a ha c hc e => Classical.byContradiction fun ne => no ⟨a, ha, c, hc, ne, e⟩
  have ht : Binds H (.tip o.hdr) (.tip (manifest H (log n))) :=
    safe _ List.mem_cons_self _ List.mem_cons_self
  have len := ok.2.2.2.2.1
  rw [tip_binding H wall n i key o ht ok] at len
  have hp := trace_binding H i o.row ((log n).atPos i) 0 o.path (proofFor H (log n) i)
    (len.trans (path_length H (log n) 0 i _).symm)
    (fun a ha c hc => safe a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc))
  exact bad ((recall_iff H wall n i key o ht hp).mp ok).2.2.2.2

-- Even an internally consistent alternative tree cannot change a queried row.
theorem reject_record_fork (wall : Wall H store allowed log read)
    (n i : Nat) (fork : Snapshot) (diff : fork.atPos i ≠ (log n).atPos i)
    (ht : Binds H (.tip (manifest H fork)) (.tip (manifest H (log n))))
    (hp : PathBound H i (fork.atPos i) ((log n).atPos i) 0
      (proofFor H fork i) (proofFor H (log n) i)) :
    ¬ Accept H store i (fork.atPos i).id (read n (manifest H fork)) (honest H fork i) := by
  intro h
  have he := (recall_iff H wall n i _ (honest H fork i) ht hp).mp h
  exact diff (congrArg Opening.row he.2.2.2.2)

-- Give a distinguisher even the whole visible archive, in addition to a proof.
-- No extra state survives a joint reset. The hidden time is not an input.
structure View (D : Type) where
  visible : Snapshot
  ordinal : Nat
  answer : Opening D
  witness : Option D

def viewAt (log : Nat → Snapshot) (read : Nat → Header D → Option D) (disk clock i : Nat) :
    View D :=
  ⟨log disk, i, honest H (log disk) i, read clock (manifest H (log disk))⟩

def serves (a : Nat) (v : View D) :=
  Accept H a v.ordinal v.answer.row.id v.witness v.answer

def loss (predicted truth : Bool) : Nat := if predicted = truth then 0 else 1

-- One intact world, one disk-only rollback and one joint rollback. The two
-- indistinguishable worlds have opposite labels, even for a fixed random tape.
theorem joint_frontier {Tape : Type} (wall : Wall H store allowed log read)
    (m n i : Nat) (lt : m < n) (hi : i < (log m).count)
    (live : read m (manifest H (log m)) ≠ none)
    (ht : Binds H (.tip (manifest H (log m))) (.tip (manifest H (log n))))
    (test : View D → Tape → Bool) (coins : Tape) :
    let clean := viewAt H log read m m i
    let stale := viewAt H log read m n i
    let reset := { stale with witness := read m stale.answer.hdr }
    (log m).epoch < (log n).epoch ∧ serves H store clean ∧ ¬ serves H store stale ∧
      reset = clean ∧ serves H store reset ∧
      loss (test clean coins) true + loss (test reset coins) false = 1 := by
  have valid : serves H store (viewAt H log read m m i) := by
    unfold serves
    simp only [viewAt]
    cases e : read m (manifest H (log m)) with
    | none => exact False.elim (live e)
    | some z =>
      rw [wall.current m _ z e, ← wall.home m]
      exact honest_pass H _ _ hi
  refine ⟨wall.grows m n lt, valid,
    reject_other_commit H wall m n i _ (Nat.ne_of_lt lt) (honest H (log m) i) rfl ht,
    rfl, valid, ?_⟩
  change loss (test (viewAt H log read m m i) coins) true +
    loss (test (viewAt H log read m m i) coins) false = 1
  cases test (viewAt H log read m m i) coins <;> decide

-- Free constructors are an explicit realizability model, not a fixed-width hash.
inductive Token where
  | wrap (msg : Input Token)

theorem free_binding (a b : Input Token) : Binds Token.wrap a b :=
  fun eq => Token.wrap.inj eq

theorem free_path (i : Nat) (r v : Record) (b : Nat) (p q : List Token) :
    PathBound Token.wrap i r v b p q := by
  induction p generalizing b q with
  | nil => cases q <;> simp only [PathBound, free_binding]
  | cons t p ih =>
    cases q with
    | nil => trivial
    | cons u q => exact ⟨free_binding _ _, ih _ _⟩

def demo (n : Nat) : Snapshot := ⟨7, n + 1, n + 3, fun i => ⟨2 * i + 1, 40 + i⟩⟩
def permitted (r : Record) := r.id % 2 = 1
def online (n : Nat) (_ : Header Token) := some (tipHash Token.wrap (manifest Token.wrap (demo n)))

theorem demo_wall : Wall Token.wrap 7 permitted demo online where
  home := fun _ => rfl
  grows := fun m n h => Nat.add_lt_add_right h 1
  consent := by
    intro n i _
    simp only [permitted, demo]
    omega
  current := fun _ _ _ eq => (Option.some.inj eq).symm

def exampleRow := honest Token.wrap (demo 0) 2

theorem realizable :
    Wall Token.wrap 7 permitted demo online ∧
    (∀ a b, Binds Token.wrap a b) ∧
    (∀ i r v b p q, PathBound Token.wrap i r v b p q) ∧
    (demo 0).count = 3 ∧ (demo 1).count = 4 ∧ (demo 0).atPos 0 ≠ (demo 0).atPos 2 ∧
    exampleRow.row = ⟨5, 42⟩ ∧ exampleRow.path.length = 2 ∧
    (online 0 exampleRow.hdr ≠ none) ∧
    Accept Token.wrap 7 2 5 (online 0 exampleRow.hdr) exampleRow ∧
    ¬ Accept Token.wrap 7 2 5 (online 1 exampleRow.hdr) exampleRow ∧
    Accept Token.wrap 7 3 7 (online 1 exampleRow.hdr) (honest Token.wrap (demo 1) 3) ∧
    ¬ permitted ⟨4, 42⟩ := by
  exact ⟨demo_wall, free_binding, free_path, rfl, rfl, by decide, rfl, rfl,
    (by intro h; cases h), honest_pass Token.wrap (demo 0) 2 (by decide),
    reject_other_commit Token.wrap demo_wall 0 1 2 5 (by decide) exampleRow rfl (free_binding _ _),
    honest_pass Token.wrap (demo 1) 3 (by decide), by unfold permitted; decide⟩

-- A single failed binding suffices. Keep the tip and node constructors intact.
def lossy : Input Token → Token
  | .leaf i r => .wrap (.leaf i ⟨r.id, 0⟩)
  | x => .wrap x

def wrong : Opening Token := { honest lossy (demo 0) 2 with row := ⟨5, 99⟩ }

theorem collision_control :
    wrong.row ≠ (demo 0).atPos 2 ∧
    ¬ Binds lossy (.leaf 2 wrong.row) (.leaf 2 ((demo 0).atPos 2)) ∧
    Accept lossy 7 2 5 (some (tipHash lossy (manifest lossy (demo 0)))) wrong := by
  refine ⟨by decide, ?_, rfl, rfl, by decide, rfl, rfl, rfl⟩
  intro hb
  exact (show wrong.row ≠ (demo 0).atPos 2 by decide) (Input.leaf.inj (hb rfl)).2

end M23

#print axioms M23.depth_le_iff
#print axioms M23.depth_tight
#print axioms M23.million_frontier
#print axioms M23.path_length
#print axioms M23.path_reconstruct
#print axioms M23.path_unique
#print axioms M23.honest_pass
#print axioms M23.tip_binding
#print axioms M23.recall_iff
#print axioms M23.accepted_depth
#print axioms M23.reject_deviation
#print axioms M23.reject_absent
#print axioms M23.reject_other_commit
#print axioms M23.trace_length
#print axioms M23.trace_binding
#print axioms M23.forgery_collision
#print axioms M23.reject_record_fork
#print axioms M23.joint_frontier
#print axioms M23.free_binding
#print axioms M23.free_path
#print axioms M23.demo_wall
#print axioms M23.realizable
#print axioms M23.collision_control
