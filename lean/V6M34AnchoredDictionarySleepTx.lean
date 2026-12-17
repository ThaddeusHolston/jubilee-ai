import Init

/-!
Jubilee V6-M34. Exact fixed-width minimax coding of a normalized two-sided
integer dictionary, followed by revocable, lossless sleep. Every code uses
the same public profile, binding order and framing. Physical overhead is
accounted for separately. The only imported library is Init.
-/
set_option autoImplicit false
namespace Jubilee.V6M34

/- Mixed-radix arithmetic. First field most significant. -/
structure Rank (α : Type) (n : Nat) where
  put : α → Fin n
  get : Fin n → α
  read : ∀ x, get (put x) = x
  write : ∀ i, put (get i) = i

variable {α β : Type} {m n : Nat}

def digit (m : Nat) : Rank (Fin m) m := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
def only : Rank Unit 1 := ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun i => Fin.ext (by omega)⟩

def join (i : Fin m) (j : Fin n) : Fin (m*n) :=
  ⟨j.val + n*i.val, by
    have h := Nat.mul_le_mul_left n i.isLt
    rw [Nat.mul_succ, Nat.mul_comm n m] at h
    omega⟩

def splitPair (z : Fin (m*n)) : Fin m × Fin n :=
  have hn : 0 < n := by
    cases n with
    | zero => simp at z; exact Fin.elim0 z
    | succ => exact Nat.succ_pos _
  (⟨z.val/n, (Nat.div_lt_iff_lt_mul hn).2 z.isLt⟩, ⟨z.val%n, Nat.mod_lt _ hn⟩)

theorem split_join (i : Fin m) (j : Fin n) : splitPair (join i j) = (i,j) := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  apply Prod.ext <;> apply Fin.ext <;>
    simp [splitPair, join, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

theorem join_split (z : Fin (m*n)) : join (splitPair z).1 (splitPair z).2 = z := by
  apply Fin.ext
  exact (Nat.add_comm _ _).trans (Nat.div_add_mod _ _)

def pair (a : Rank α m) (b : Rank β n) : Rank (α × β) (m*n) where
  put x := join (a.put x.1) (b.put x.2)
  get i := (a.get (splitPair i).1, b.get (splitPair i).2)
  read x := by simp [split_join, a.read, b.read]
  write i := by simp [a.write, b.write, join_split]

def alt (a : Rank α m) (b : Rank β n) : Rank (Sum α β) (m+n) where
  put := Sum.elim (fun x => Fin.castAdd n (a.put x)) (fun y => Fin.natAdd m (b.put y))
  get := Fin.addCases (motive := fun _ => Sum α β)
    (fun i => .inl (a.get i)) (fun j => .inr (b.get j))
  read x := by cases x <;> simp [a.read, b.read]
  write i := by
    induction i using Fin.addCases <;> simp [a.write, b.write]

def prepend (x : α) (xs : Fin n → α) : Fin (n+1) → α :=
  Fin.cases (motive := fun _ => α) x xs

def vector (a : Rank α m) : (k : Nat) → Rank (Fin k → α) (m^k)
  | 0 => ⟨fun _ => 0, fun _ => Fin.elim0, fun _ => funext fun i => Fin.elim0 i,
          fun i => Fin.ext (by simp at *; omega)⟩
  | k+1 => by
    rw [Nat.pow_succ']
    let p := pair a (vector a k)
    exact {
      put := fun f => p.put (f 0, fun i => f i.succ)
      get := fun i => prepend (p.get i).1 (p.get i).2
      read := by
        intro f
        rw [p.read]
        funext i
        induction i using Fin.cases <;> simp [prepend]
      write := by
        intro i
        simp [prepend, p.write] }

theorem pigeon {f : Fin m → Fin n} (inj : ∀ i j, f i = f j → i = j) : m ≤ n := by
  have nd : ((List.finRange m).map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp
      (fun {i j} h e => h (inj i j e)) (List.nodup_finRange m))
  have sub : (List.finRange m).map f ⊆ List.finRange n := fun {_} _ => List.mem_finRange _
  simpa using nd.length_le_of_subset sub

/-- A fixed-width code is required only to reproduce observable answers. -/
def Fits (view : α → β) (space : Nat) : Prop :=
  ∃ (enc : α → Fin space) (dec : Fin space → Option β), ∀ x, dec (enc x) = some (view x)

theorem exact_space (a : Rank α m) (view : α → β)
    (sep : ∀ x y, view x = view y → x = y) (space : Nat) :
    Fits view space ↔ m ≤ space := by
  constructor
  · rintro ⟨enc, dec, ok⟩
    apply pigeon (f := fun i => enc (a.get i))
    intro i j h
    have ev : some (view (a.get i)) = some (view (a.get j)) :=
      (ok _).symm.trans ((congrArg dec h).trans (ok _))
    simpa [a.write] using congrArg a.put (sep _ _ (Option.some.inj ev))
  · intro h
    refine ⟨fun x => Fin.castLE h (a.put x),
      fun i => if hi : i.val < m then some (view (a.get ⟨i.val, hi⟩)) else none, ?_⟩
    intro x
    simp [Fin.castLE, (a.put x).isLt, a.read]

def width (states : Nat) := if states ≤ 1 then 0 else (states-1).log2 + 1

theorem width_exact (states bits : Nat) : states ≤ 2^bits ↔ width states ≤ bits := by
  unfold width
  split
  · have := Nat.pow_le_pow_right (n := 2) (i := 0) (by decide) (Nat.zero_le bits)
    simp only [Nat.pow_zero] at this
    omega
  · constructor
    · intro h
      have lo := Nat.log2_self_le (n := states-1) (by omega)
      by_cases t : bits ≤ (states-1).log2
      · have := Nat.pow_le_pow_right (n := 2) (by decide) t
        omega
      · omega
    · intro h
      have u := Nat.lt_log2_self (n := states-1)
      have := Nat.pow_le_pow_right (n := 2) (by decide) h
      omega

/- Sparse little alphabet: 0 means absent. A nonzero digit consumes one
   unit of cap, with the zero branch ranked before all nonzero branches. -/
def ways (q : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | d+1, h+1 => ways q d (h+1) + q * ways q d h

def Sparse (q : Nat) : Nat → Nat → Type
  | 0, _ => Unit
  | _+1, 0 => Unit
  | d+1, h+1 => Sum (Sparse q d (h+1)) (Fin q × Sparse q d h)

def sparseRank (q : Nat) : (d h : Nat) → Rank (Sparse q d h) (ways q d h)
  | 0, _ => only
  | _+1, 0 => only
  | d+1, h+1 => alt (sparseRank q d (h+1)) (pair (digit q) (sparseRank q d h))

def expand (q : Nat) : (d h : Nat) → Sparse q d h → Fin d → Nat
  | 0, _, _ => Fin.elim0
  | _+1, 0, _ => fun _ => 0
  | d+1, h+1, x => Sum.elim (fun t => prepend 0 (expand q d (h+1) t))
      (fun t => prepend (t.1.val+1) (expand q d h t.2)) x

theorem expand_injective (q d h : Nat) (x y : Sparse q d h)
    (eq : expand q d h x = expand q d h y) : x = y := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    cases h with
    | zero => rfl
    | succ h =>
      have hd := congrFun eq 0
      have tl := funext fun i : Fin d => congrFun eq i.succ
      change Sum _ _ at x y
      cases x <;> cases y <;> simp [expand, prepend] at hd tl ⊢
      · exact congrArg Sum.inl (ih _ _ _ tl)
      · exact congrArg Sum.inr (Prod.ext (Fin.ext hd) (ih _ _ _ tl))

theorem sparse_cap (q d h : Nat) (x : Sparse q d h) :
    (List.ofFn (expand q d h x)).countP (fun i => i != 0) ≤ h := by
  induction d generalizing h with
  | zero => simp
  | succ d ih =>
    cases h with
    | zero =>
      apply Nat.le_of_eq
      rw [List.countP_eq_zero]
      simp [List.mem_ofFn, expand]
    | succ h =>
      change Sum _ _ at x
      cases x with
      | inl t =>
        simpa [List.ofFn_succ, List.countP_cons, expand, prepend] using ih (h+1) t
      | inr t =>
        simpa [List.ofFn_succ, List.countP_cons, expand, prepend] using ih h t.2

/-- U=[I;A], V=[I;B]. r,s are pivot counts, a,b tail lengths.
    c,d encode centered factor/core entries. g,w are positive magnitude
    limits, l counts visible routes, h limits exceptions per task. -/
structure Profile where
  r : Nat
  s : Nat
  a : Nat
  b : Nat
  k : Nat
  c : Nat
  d : Nat
  g : Nat
  w : Nat
  l : Nat
  h : Nat

abbrev Mat (m n : Nat) (X : Type) := Fin m → Fin n → X
abbrev Task (p : Profile) :=
  Fin p.l × Mat p.r p.s (Fin p.d) × Sparse (2*p.w) (p.a*p.b) p.h
abbrev Book (p : Profile) :=
  Mat p.a p.r (Fin p.c) × Mat p.b p.s (Fin p.c) ×
    Mat p.r p.s (Fin (2*p.g)) × (Fin p.k → Task p)

def states (p : Profile) :=
  (p.c^p.r)^p.a * ((p.c^p.s)^p.b * (((2*p.g)^p.s)^p.r *
    (p.l * ((p.d^p.s)^p.r * ways (2*p.w) (p.a*p.b) p.h))^p.k))

def matrixRank (x y z : Nat) := vector (vector (digit z) y) x

def canonical (p : Profile) : Rank (Book p) (states p) :=
  pair (matrixRank p.a p.r p.c) (pair (matrixRank p.b p.s p.c)
    (pair (matrixRank p.r p.s (2*p.g)) (vector (pair (digit p.l)
      (pair (matrixRank p.r p.s p.d) (sparseRank (2*p.w) (p.a*p.b) p.h))) p.k)))

def center {q : Nat} (v : Fin q) : Int := (v.val : Int) - ↑(q/2)
def nz (bound x : Nat) : Int :=
  if x = 0 then 0 else if x ≤ bound then (x : Int) - bound - 1 else (x : Int) - bound

theorem nz_unique (b x y : Nat) (e : nz b x = nz b y) : x = y := by
  unfold nz at e
  repeat first | omega | split at e

def factor {rows rank c : Nat} (a : Mat rows rank (Fin c))
    (i : Fin rank) : Sum (Fin rank) (Fin rows) → Int :=
  Sum.elim (fun j => if i = j then 1 else 0) (fun u => center (a u i))

abbrev Rows (p : Profile) := Sum (Fin p.r) (Fin p.a)
abbrev Cols (p : Profile) := Sum (Fin p.s) (Fin p.b)
variable {p : Profile}

def gain (x : Book p) (i : Fin p.r) (j : Fin p.s) := nz p.g ((x.2.2.1 i j).val+1)

/-- All rank-one unit probes, including signed orientation and scale. -/
def probes (x : Book p) (i : Fin p.r) (j : Fin p.s) (u : Rows p) (v : Cols p) :=
  gain x i j * factor x.1 i u * factor x.2.1 j v

def core (x : Book p) (t : Fin p.k) (i : Fin p.r) (j : Fin p.s) :=
  gain x i j * center ((x.2.2.2 t).2.1 i j)

def mix (x : Book p) (t : Fin p.k) (u : Rows p) (v : Cols p) :=
  ((List.finRange p.r).map fun i =>
    ((List.finRange p.s).map fun j =>
      core x t i j * factor x.1 i u * factor x.2.1 j v).sum).sum

def residual (x : Book p) (t : Fin p.k) (i : Fin p.a) (j : Fin p.b) :=
  nz p.w (expand (2*p.w) (p.a*p.b) p.h (x.2.2.2 t).2.2 (join i j))

/-- Evaluate the pivot block directly. Only the tail × tail block has exceptions. -/
def answer (x : Book p) (t : Fin p.k) : Rows p → Cols p → Int
  | .inl i, .inl j => core x t i j
  | .inr i, .inr j => mix x t (.inr i) (.inr j) + residual x t i j
  | u, v => mix x t u v

def service (x : Book p) := (probes x, (fun t => (x.2.2.2 t).1), answer x)

theorem gain_ne (x : Book p) (i : Fin p.r) (j : Fin p.s) : gain x i j ≠ 0 := by
  intro h
  have := nz_unique p.g _ 0 (h.trans (by simp [nz]))
  omega

theorem center_unique {q : Nat} {x y : Fin q} (eq : center x = center y) : x = y := by
  apply Fin.ext
  unfold center at eq
  omega

theorem anchors_separate (i₀ : Fin p.r) (j₀ : Fin p.s) (x y : Book p)
    (eq : probes x = probes y) :
    x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 := by
  have g (i : Fin p.r) (j : Fin p.s) : gain x i j = gain y i j := by
    simpa [probes, factor] using congrFun (congrFun (congrFun (congrFun eq i) j) (.inl i)) (.inl j)
  refine ⟨?_, ?_, ?_⟩
  · funext u i
    apply center_unique
    apply Int.eq_of_mul_eq_mul_left (gain_ne y i j₀)
    simpa [probes, factor, g] using
      congrFun (congrFun (congrFun (congrFun eq i) j₀) (.inr u)) (.inl j₀)
  · funext v j
    apply center_unique
    apply Int.eq_of_mul_eq_mul_left (gain_ne y i₀ j)
    simpa [probes, factor, g] using
      congrFun (congrFun (congrFun (congrFun eq i₀) j) (.inl i₀)) (.inr v)
  · funext i j
    exact Fin.ext (Nat.succ.inj (nz_unique p.g _ _ (g i j)))

theorem service_separates (i₀ : Fin p.r) (j₀ : Fin p.s) (x y : Book p)
    (eq : service x = service y) : x = y := by
  have ⟨ea, eb, eg⟩ := anchors_separate i₀ j₀ x y (congrArg Prod.fst eq)
  have ha : answer x = answer y := congrArg (fun z => z.2.2) eq
  have hc : core x = core y := by
    funext t i j
    exact congrFun (congrFun (congrFun ha t) (.inl i)) (.inl j)
  have hm : mix x = mix y := by unfold mix; rw [hc, ea, eb]
  refine Prod.ext ea (Prod.ext eb (Prod.ext eg ?_))
  funext t
  refine Prod.ext (congrFun (congrArg (fun z => z.2.1) eq) t) (Prod.ext ?_ ?_)
  · funext i j
    have e := congrFun (congrFun (congrFun hc t) i) j
    unfold core gain at e
    rw [eg] at e
    exact center_unique (Int.eq_of_mul_eq_mul_left (gain_ne y i j) e)
  · apply expand_injective
    funext z
    let i := (splitPair z).1
    let j := (splitPair z).2
    have e := congrFun (congrFun (congrFun ha t) (.inr i)) (.inr j)
    change mix x t _ _ + residual x t i j = mix y t _ _ + residual y t i j at e
    rw [hm] at e
    have h := Int.add_left_cancel e
    simp only [residual, i, j, join_split] at h
    exact nz_unique _ _ _ h

/-- Exact minimax budget including sparse exceptions, routes and signed gains.
    A fixed frame consumes header bits even when the alphabet is a singleton. -/
def Framed (p : Profile) (header budget : Nat) :=
  header ≤ budget ∧ Fits (@service p) (2^(budget-header))

theorem anchored_residual_exact_budget (i : Fin p.r) (j : Fin p.s) (header budget : Nat) :
    Framed p header budget ↔ header + width (states p) ≤ budget := by
  unfold Framed
  rw [exact_space (canonical p) _ (service_separates i j), width_exact]
  omega

theorem canonical_roundtrip (x : Book p) :
    (canonical p).get ((canonical p).put x) = x ∧
    service ((canonical p).get ((canonical p).put x)) = service x := by
  rw [(canonical p).read]
  exact ⟨rfl,rfl⟩

theorem one_bit_short (i : Fin p.r) (j : Fin p.s) (header budget : Nat)
    (h : budget + 1 = header + width (states p)) : ¬Framed p header budget := by
  rw [anchored_residual_exact_budget i j]
  omega

/-- Relate the direct pivot decoder to the sum over all atoms. -/
theorem delta_sum {k : Nat} (f : Fin k → Int) (i : Fin k) (xs : List (Fin k))
    (nd : xs.Nodup) :
    (xs.map fun j => f j * (if j = i then 1 else 0)).sum = if i ∈ xs then f i else 0 := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨hm, ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.sum_cons, ih ht]
    by_cases e : j = i
    · subst j; simp [hm]
    · simp [e, Ne.symm e]

theorem pivot_mix (x : Book p) (t : Fin p.k) (i : Fin p.r) (j : Fin p.s) :
    mix x t (.inl i) (.inl j) = core x t i j := by
  have row (u : Fin p.r) :
      ((List.finRange p.s).map fun v =>
        core x t u v * factor x.1 u (.inl i) * factor x.2.1 v (.inl j)).sum =
        core x t u j * factor x.1 u (.inl i) := by
    simpa [factor, List.mem_finRange] using
      delta_sum (fun v => core x t u v * factor x.1 u (.inl i)) j _ (List.nodup_finRange p.s)
  unfold mix
  simp only [row]
  simpa [factor, List.mem_finRange] using
    delta_sum (fun u => core x t u j) i _ (List.nodup_finRange p.r)

/-- A nonempty residual, negative orientation, visible route and a non-power-of-two space. -/
abbrev tiny : Profile := ⟨1,1,1,2,1,3,3,1,1,2,1⟩
def exampleBook : Book tiny :=
  (fun _ _ => 2, fun i _ => if i.val = 0 then 0 else 2, fun _ _ => 0,
   fun _ => (1, fun _ _ => 2, Sum.inl (Sum.inr (1, ()))))

theorem codec_witness :
    ways 2 2 1 = 5 ∧ states tiny = 1620 ∧
    ((canonical tiny).put exampleBook).val = 1227 ∧
    probes exampleBook 0 0 (.inr 0) (.inr 1) = -1 ∧
    residual exampleBook 0 0 1 = 1 ∧
    answer exampleBook 0 (.inr 0) (.inr 0) = 1 ∧
    answer exampleBook 0 (.inr 0) (.inr 1) = 0 ∧
    Framed tiny 280 291 ∧ ¬Framed tiny 280 290 := by
  rw [anchored_residual_exact_budget (p := tiny) 0 0, anchored_residual_exact_budget (p := tiny) 0 0]
  decide

/-- Removing the disjoint pivot convention permits a core/residual collision.
    With no public probe, simultaneous factor negation is invisible as well. -/
theorem ambiguity_witness :
    (1 : Int) * 2 + (-1) = 1 * 1 + 0 ∧ (2 : Int) ≠ 1 ∧
    (3 : Int) * (-2) = (-3) * 2 ∧ (3 : Int) ≠ -3 ∧
    width (states tiny / 2) = 10 ∧ width (states tiny) = 11 := by decide

/- Transaction layer. Rows are immutable bindings in canonical ID order.
   deps is the full transitive set of revocable ancestors. The dictionary
   probes are frozen public data. No private ancestor enters that prefix. -/
structure Row where
  key : Nat
  deps : List Nat
  threshold : Nat
  route : Nat
  cells : List Int
  deriving DecidableEq

structure Image where
  anchors : List Int
  rows : List Row
  deriving DecidableEq

def needs (r : Row) (id : Nat) : Bool := decide (r.key = id ∨ id ∈ r.deps)
def clear (dead : List Nat) (r : Row) := dead.all fun i => !(needs r i)
def cold (base : Image) (arrived dead : List Nat) : Image :=
  { base with rows := base.rows.filter (fun r => decide (r.key ∈ arrived) && clear dead r) }

def cut (v : Image) (id : Nat) : Image :=
  { v with rows := v.rows.filter (fun r => !(needs r id)) }

def hot (v : Image) (ids : List Nat) : Image := ids.foldl cut v

theorem clear_spec (dead : List Nat) (r : Row) :
    clear dead r = true ↔ ∀ i, i ∈ dead → r.key ≠ i ∧ i ∉ r.deps := by
  simp [clear, List.all_eq_true, needs]

theorem replay_perm (base : Image) {a a' d d' : List Nat} (pa : a.Perm a') (pd : d.Perm d') :
    cold base a d = cold base a' d' := by
  have g : ∀ r, clear d r = clear d' r := by
    intro r
    rw [Bool.eq_iff_iff, clear_spec, clear_spec]
    simp only [pd.mem_iff]
  unfold cold
  simp only [pa.mem_iff, g]

theorem hot_step (base : Image) (a d : List Nat) (i : Nat) :
    cut (cold base a d) i = cold base a (d ++ [i]) := by
  simp only [cut, cold, List.filter_filter, clear, List.all_append, List.all_cons,
    List.all_nil, Bool.and_true]
  simp only [Bool.and_left_comm, Bool.and_comm]

theorem hot_eq_cold (base : Image) (a d cuts : List Nat) :
    hot (cold base a d) cuts = cold base a (d ++ cuts) := by
  induction cuts generalizing d with
  | nil => simp [hot]
  | cons i rest ih =>
    change hot (cut (cold base a d) i) rest = _
    rw [hot_step, ih]
    simp

theorem sticky (base : Image) (a d more : List Nat) (r : Row) (id : Nat)
    (killed : id ∈ d) (linked : r.key = id ∨ id ∈ r.deps) :
    r ∉ (cold base a (d ++ more)).rows := by
  intro h
  obtain ⟨_, hb⟩ := List.mem_filter.mp h
  have e := (clear_spec _ _).mp (Bool.and_eq_true _ _ |>.mp hb).2 id
    (List.mem_append_left _ killed)
  exact linked.elim e.1 e.2

/-- The full grid is intersected in scratch. An empty result blocks the entire batch. -/
def within (j t : Nat) := decide (t ≤ 385 ∧ t ≤ 3*j+4 ∧ 3*j ≤ t)
def band (rs : List Row) :=
  (List.range 128).filter (fun j => rs.all (fun r => within j r.threshold))

theorem band_exact (rs : List Row) (j : Nat) :
    j ∈ band rs ↔ j < 128 ∧
      ∀ r, r ∈ rs → r.threshold ≤ 385 ∧ r.threshold ≤ 3*j+4 ∧ 3*j ≤ r.threshold := by
  simp [band, List.all_eq_true, within]

theorem band_perm {rs ts : List Row} (hp : rs.Perm ts) : band rs = band ts := by
  apply List.filter_congr
  intro j _
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, hp.mem_iff]

theorem cut_widens (s : Image) (i j : Nat) (h : j ∈ band s.rows) :
    j ∈ band (cut s i).rows := by
  obtain ⟨b, ok⟩ := (band_exact _ _).mp h
  exact (band_exact _ _).mpr ⟨b, fun r hr => ok r (List.mem_filter.mp hr).1⟩

/-- All caches, guard bytes, canonical re-encoding and private hashes can be
    deterministic functions of this projection. No dependence on history. -/
theorem permutation_digest {base : Image} {a a' d d' extra extra' : List Nat}
    (pa : a.Perm a') (pd : d.Perm d') (pe : extra.Perm extra') (emit : Image → α) :
    emit (hot (cold base a d) extra) = emit (cold base a' (d' ++ extra')) := by
  rw [hot_eq_cold, replay_perm base pa (pd.append pe)]

abbrev Wire := List UInt8

structure Published where
  epoch : Nat
  wire : Wire
  cache : Image
  deriving DecidableEq

structure Store where
  live : Published
  tip : Nat
  refused : Nat
  dead : List Nat
  deriving DecidableEq

structure Plan where
  expected : Nat
  candidate : Wire
  consent : Bool
  mature : Bool
  frozen : Bool
  evidence : Bool
  funded : Bool
  fee : Nat
  risk : Nat

/-- Parse includes round-trip canonicality. Binding, freshness of evidence
    and cryptographic checks are supplied by the host, never by the proposer.
    Costs are in bits. tip is a non-reusable audit revision. -/
def Allowed (parse : Wire → Option Image) (s : Store) (q : Plan) : Prop :=
  q.expected = s.tip ∧ q.consent = true ∧ q.mature = true ∧ q.frozen = true ∧
  q.evidence = true ∧ q.funded = true ∧ s.live.cache.rows.all (clear s.dead) = true ∧
  band s.live.cache.rows ≠ [] ∧ parse q.candidate = some s.live.cache ∧
  8*q.candidate.length + q.fee + q.risk < 8*s.live.wire.length

instance (parse : Wire → Option Image) (s : Store) (q : Plan) :
    Decidable (Allowed parse s q) := by unfold Allowed; infer_instance

def publish (s : Store) (q : Plan) : Store :=
  { s with live := ⟨s.live.epoch+1, q.candidate, s.live.cache⟩, tip := s.tip+1 }
def quarantine (s : Store) : Store := { s with tip := s.tip+1, refused := s.refused+1 }
def sleep (parse : Wire → Option Image) (s : Store) (q : Plan) :=
  if Allowed parse s q then publish s q else quarantine s

variable (parse : Wire → Option Image) (s : Store) (q : Plan)

theorem commit_iff : sleep parse s q = publish s q ↔ Allowed parse s q := by
  unfold sleep
  split
  · simp_all
  · rename_i h
    simp [h, quarantine, publish]

theorem quarantine_iff : sleep parse s q = quarantine s ↔ ¬Allowed parse s q := by
  unfold sleep
  split
  · rename_i h
    simp [h, quarantine, publish]
  · simp_all

theorem consistent_swap (old : parse s.live.wire = some s.live.cache) :
    parse (sleep parse s q).live.wire = some s.live.cache ∧
    (sleep parse s q).live.cache = s.live.cache ∧ (sleep parse s q).dead = s.dead ∧
    (sleep parse s q).tip = s.tip+1 := by
  unfold sleep
  split
  · rename_i h
    exact ⟨h.2.2.2.2.2.2.2.2.1,rfl,rfl,rfl⟩
  · exact ⟨old,rfl,rfl,rfl⟩

theorem consumed (fresh : q.expected = s.tip) :
    sleep parse (sleep parse s q) q = quarantine (sleep parse s q) := by
  rw [quarantine_iff]
  intro ok
  have eq := ok.1
  unfold sleep at eq
  split at eq <;> simp [fresh, publish, quarantine] at eq

theorem publish_or_quarantine_hot_eq_cold
    (old : parse s.live.wire = some s.live.cache)
    (base : Image) (a a' d' more more' : List Nat)
    (prior : s.live.cache = cold base a s.dead)
    (pa : a.Perm a') (pd : s.dead.Perm d') (pe : more.Perm more') (emit : Image → α) :
    ((sleep parse s q = publish s q ∧ Allowed parse s q) ∨
      (sleep parse s q = quarantine s ∧ ¬Allowed parse s q)) ∧
    parse (sleep parse s q).live.wire = some s.live.cache ∧
    emit (hot (sleep parse s q).live.cache more) = emit (cold base a' (d' ++ more')) := by
  have hs := consistent_swap parse s q old
  refine ⟨?_, hs.1, ?_⟩
  · by_cases h : Allowed parse s q
    · exact .inl ⟨(commit_iff _ _ _).2 h, h⟩
    · exact .inr ⟨(quarantine_iff _ _ _).2 h, h⟩
  · rw [hs.2.1, prior]
    exact permutation_digest pa pd pe emit

/-- A mixed history may contain repeated cuts, late arrivals and replays.
    Enrollment rebuilds by key, deletion incrementally filters the live cache. -/
abbrev Event := Bool × Nat
def marks (b : Bool) (es : List Event) :=
  es.filterMap (fun e => if e.1 = b then some e.2 else none)

def play (base : Image) (a d : List Nat) (v : Image) : List Event → Image
  | [] => v
  | (true,i)::es => play base (a ++ [i]) d (cold base (a ++ [i]) d) es
  | (false,i)::es => play base a (d ++ [i]) (cut v i) es

theorem mixed_replay (base : Image) (a d : List Nat) (es : List Event) :
    play base a d (cold base a d) es =
      cold base (a ++ marks true es) (d ++ marks false es) := by
  induction es generalizing a d with
  | nil => simp [play, marks]
  | cons e es ih =>
    obtain ⟨b,i⟩ := e
    cases b <;> simp [play, hot_step, ih, marks]

theorem factorial_replay (base : Image) (a d : List Nat) {es fs : List Event}
    (perm : es.Perm fs) :
    play base a d (cold base a d) es = play base a d (cold base a d) fs := by
  rw [mixed_replay, mixed_replay]
  exact replay_perm base ((perm.filterMap _).append_left a) ((perm.filterMap _).append_left d)

/-- Decode a canonical compressed wire. 'unframe' checks schema, binding
    metadata, padding, and the mixed-radix range. 'render' serializes all
    probes, task answers, routes and the fixed binding metadata. -/
abbrev Answers (p : Profile) :=
  (Fin p.r → Fin p.s → Rows p → Cols p → Int) ×
  (Fin p.k → Fin p.l) × (Fin p.k → Rows p → Cols p → Int)

def unpack (p : Profile) (render : Answers p → Image) (unframe : Wire → Option (Fin (states p)))
    (w : Wire) := (unframe w).map fun z => render (service ((canonical p).get z))

def ready (s : Store) (q : Plan) : Prop :=
  q.expected = s.tip ∧ q.consent = true ∧ q.mature = true ∧ q.frozen = true ∧
  q.evidence = true ∧ q.funded = true ∧ s.live.cache.rows.all (clear s.dead) = true ∧
  band s.live.cache.rows ≠ []

/-- Exact strict publication frontier for a packed service, in physical bits.
    Authorization, ancestor checks, grid and replay are all mandatory. -/
theorem packed_commit_iff (x : Book p) (render : Answers p → Image)
    (unframe : Wire → Option (Fin (states p))) (overhead : Nat)
    (decoder : parse q.candidate = unpack p render unframe q.candidate)
    (wire : unframe q.candidate = some ((canonical p).put x))
    (size : q.candidate.length = overhead + (width (states p)+7)/8) :
    sleep parse s q = publish s q ↔
      ready s q ∧ render (service x) = s.live.cache ∧
      8*(overhead + (width (states p)+7)/8) + q.fee + q.risk + 1 ≤ 8*s.live.wire.length := by
  rw [commit_iff]
  simp only [Allowed, decoder, unpack, wire, Option.map_some, (canonical p).read,
    Option.some.injEq, size, ready, and_assoc, Nat.lt_iff_add_one_le]

/- Small executable fixtures. A and B have one common ancestor. Their
   joint intersection is {0}. Removing A restores {0,1} for B. -/
def ra : Row := ⟨1,[9],1,0,[3,-1]⟩
def rb : Row := ⟨2,[9],3,1,[-2,4]⟩
def rc : Row := ⟨3,[],4,0,[5,1]⟩
def demo : Image := ⟨[2,-1],[ra,rb,rc]⟩
def bad : Image := { demo with rows := [ra,{rb with threshold := 8},rc] }
def stale : Image := { demo with rows := [ra,{rb with cells := [-2,5]},rc] }
def fixture (v : Image) : Store := ⟨⟨3,[0,1,2,3],v⟩,7,1,[]⟩
def trial : Plan := ⟨7,[1,2],true,true,true,true,true,8,7⟩
def decodeDemo (v : Image) (w : Wire) : Option Image :=
  if w = [1,2] ∨ w = [0,1,2,3] then some v else if w = [2,1] then some stale else none

theorem commit_witness :
    sleep (decodeDemo demo) (fixture demo) trial = publish (fixture demo) trial ∧
    sleep (decodeDemo demo) (publish (fixture demo) trial) trial =
      quarantine (publish (fixture demo) trial) ∧
    8*(35+(width (states tiny)+7)/8) = 296 ∧
    8*(35+(width (states tiny)+7)/8)+375 < 672 ∧
    ¬8*(35+(width (states tiny)+7)/8)+376 < 672 := by decide

theorem quarantine_witness :
    sleep (decodeDemo bad) (fixture bad) trial = quarantine (fixture bad) ∧
    sleep (decodeDemo demo) (fixture demo) {trial with risk := 8} = quarantine (fixture demo) ∧
    sleep (decodeDemo demo) (fixture demo) {trial with expected := 6} = quarantine (fixture demo) ∧
    sleep (decodeDemo demo) (fixture demo) {trial with candidate := [2,1]} = quarantine (fixture demo) ∧
    sleep (decodeDemo demo) {fixture demo with dead := [9]} trial =
      quarantine {fixture demo with dead := [9]} := by decide

theorem replay_witness :
    hot demo [9] = cold demo [3,2,1] [9] ∧ (hot demo [9]).rows = [rc] ∧
    (play demo [] [] (cold demo [] []) [(false,9),(true,2),(true,3),(true,1)]).rows = [rc] ∧
    band demo.rows = [0] ∧ band (cut demo 1).rows = [0,1] ∧
    band [ra] ≠ [] ∧ band bad.rows = [] := by decide

/-- An ID-only purge, retained old guard, unordered concatenation and
    route-only replay each give a distinguishable wrong projection. -/
theorem replay_countermodels :
    demo.rows.filter (fun r => r.key != 9) ≠ (hot demo [9]).rows ∧
    band demo.rows ≠ band (cut demo 1).rows ∧ [ra,rb] ≠ [rb,ra] ∧
    stale.rows.map Row.route = demo.rows.map Row.route ∧ stale ≠ demo ∧
    band stale.rows = band demo.rows := by decide

/- Byte-level bridge fixture. The dense input is a pinned reference vector.
   The compact header binds key 1, no ancestors, threshold 3 and guard byte 1. -/
def denseTiny : Wire :=
  [77,51,52,49,0,1,1,1,2,1,3,3,1,1,2,1,136,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,3,0,1,1,
   255,255,255,255,1,0,0,0,255,255,255,255,255,255,255,255,1,0,0,0,255,255,255,255,
   255,255,255,255,1,0,0,0,255,255,255,255,255,255,255,255,1,0,0,0,0,0,0,0]
def headTiny : Wire :=
  [77,51,52,49,1,1,1,1,2,1,3,3,1,1,2,1,11,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,3,0,1]

def indexTiny (w : Wire) : Option (Fin (states tiny)) :=
  if w.take 35 = headTiny then
    match w.drop 35 with
    | [lo,hi] =>
      let z := lo.toNat + 256*hi.toNat
      if h : z < states tiny then some ⟨z,h⟩ else none
    | _ => none
  else none

def cellsTiny (f : Rows tiny → Cols tiny → Int) :=
  [f (.inl 0) (.inl 0), f (.inl 0) (.inr 0), f (.inl 0) (.inr 1),
   f (.inr 0) (.inl 0), f (.inr 0) (.inr 0), f (.inr 0) (.inr 1)]
def renderTiny (x : Answers tiny) : Image :=
  ⟨cellsTiny (x.1 0 0), [⟨1,[],3,(x.2.1 0).val,cellsTiny (x.2.2 0)⟩]⟩
def decodeTiny (w : Wire) :=
  if w = denseTiny then some (renderTiny (service exampleBook))
  else unpack tiny renderTiny indexTiny w
def startTiny : Store := ⟨⟨0,denseTiny,renderTiny (service exampleBook)⟩,0,0,[]⟩
def proposalTiny (risk : Nat) : Plan :=
  ⟨0,headTiny ++ [203,4],true,true,true,true,true,8,risk⟩

theorem packed_frontier_witness (risk : Nat) :
    sleep decodeTiny startTiny (proposalTiny risk) = publish startTiny (proposalTiny risk)
      ↔ risk ≤ 367 := by
  rw [packed_commit_iff decodeTiny startTiny (proposalTiny risk) exampleBook renderTiny indexTiny 35
    (by rfl) (by rfl) (by rfl)]
  have h : ready startTiny (proposalTiny risk) := by
    unfold ready
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide⟩
  rw [and_iff_right h, and_iff_right (show renderTiny (service exampleBook) = startTiny.live.cache from rfl)]
  change 8*(35+(width (states tiny)+7)/8) + 8 + risk + 1 ≤ 8*denseTiny.length ↔ _
  rw [show width (states tiny) = 11 by decide, show denseTiny.length = 84 by decide]
  omega

theorem packed_rejection_witness :
    sleep decodeTiny startTiny (proposalTiny 368) = quarantine startTiny ∧
    indexTiny (headTiny ++ [84,6]) = none ∧
    renderTiny (service exampleBook) =
      ⟨[-1,1,-1,-1,1,-1],[⟨1,[],3,1,[-1,1,-1,-1,1,0]⟩]⟩ := by
  rw [quarantine_iff, ← commit_iff, packed_frontier_witness]
  decide

#print axioms split_join
#print axioms join_split
#print axioms pigeon
#print axioms exact_space
#print axioms width_exact
#print axioms expand_injective
#print axioms sparse_cap
#print axioms nz_unique
#print axioms gain_ne
#print axioms center_unique
#print axioms anchors_separate
#print axioms service_separates
#print axioms anchored_residual_exact_budget
#print axioms canonical_roundtrip
#print axioms one_bit_short
#print axioms delta_sum
#print axioms pivot_mix
#print axioms codec_witness
#print axioms ambiguity_witness
#print axioms clear_spec
#print axioms replay_perm
#print axioms hot_step
#print axioms hot_eq_cold
#print axioms sticky
#print axioms band_exact
#print axioms band_perm
#print axioms cut_widens
#print axioms permutation_digest
#print axioms commit_iff
#print axioms quarantine_iff
#print axioms consistent_swap
#print axioms consumed
#print axioms publish_or_quarantine_hot_eq_cold
#print axioms mixed_replay
#print axioms factorial_replay
#print axioms packed_commit_iff
#print axioms commit_witness
#print axioms quarantine_witness
#print axioms replay_witness
#print axioms replay_countermodels
#print axioms packed_frontier_witness
#print axioms packed_rejection_witness
end Jubilee.V6M34
