import Init

/-!
# Omega-5 · exact-two diagnosis and reversible Page scans

Ranks are zero based. A request retains a half-open interval in scratch.
The only observation is one pinned OR bit. A worker may thread a serve
snapshot, but must return it unchanged on each call at this pin.
All scores below are exact signed ticks in chronological order.
-/

set_option autoImplicit false

namespace Jubilee.V8.M30

abbrev Pair := Nat × Nat
abbrev Span := Nat × Nat

/-- A finite adaptive policy. The labels can be arbitrary binary questions. -/
inductive Plan (Q : Type) where
  | leaf (answer : Pair)
  | ask (q : Q) (yes no : Plan Q)

variable {Q S : Type}

def run (bit : Q → Bool) : Plan Q → Pair
  | .leaf p => p
  | .ask q l r => if bit q then run bit l else run bit r

def transcript (bit : Q → Bool) : Plan Q → List (Q × Bool)
  | .leaf _ => []
  | .ask q l r => (q, bit q) :: (if bit q then transcript bit l else transcript bit r)

/-- Only leaves reachable within k probes count, even on an unbalanced tree. -/
def within : Nat → Plan Q → List Pair
  | _, .leaf p => [p]
  | 0, .ask .. => []
  | k+1, .ask _ l r => within k l ++ within k r

theorem within_capacity (k : Nat) (t : Plan Q) : (within k t).length ≤ 2^k := by
  induction k generalizing t with
  | zero => cases t <;> simp [within]
  | succ k ih =>
    cases t with
    | leaf => exact Nat.one_le_two_pow
    | ask q l r =>
      rw [within, List.length_append, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (ih l) (ih r)

theorem within_reached (bit : Q → Bool) (t : Plan Q) (k : Nat)
    (h : (transcript bit t).length ≤ k) : run bit t ∈ within k t := by
  induction t generalizing k with
  | leaf p => simp [run, within]
  | ask q l r il ir =>
    cases k with
    | zero => simp [transcript] at h
    | succ k =>
      cases e : bit q <;> simp [run, within, transcript, e] at h ⊢
      · exact .inr (ir k h)
      · exact .inl (il k h)

def worlds : Nat → List Pair
  | 0 => []
  | n+1 => worlds n ++ (List.range n).map (fun i => (i, n))

theorem worlds_iff (n x y : Nat) : (x, y) ∈ worlds n ↔ x < y ∧ y < n := by
  induction n with
  | zero => simp [worlds]
  | succ n ih =>
    simp only [worlds, List.mem_append, ih, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨i,hi,e,f⟩) <;> omega
    · intro h
      by_cases e : y = n
      · exact .inr ⟨x, by omega, rfl, e.symm⟩
      · exact .inl (by omega)

theorem worlds_nodup (n : Nat) : (worlds n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [worlds, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · simpa [List.Nodup, List.pairwise_map] using (List.nodup_range (n := n))
    · intro p hp q hq e
      subst q
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      exact Nat.lt_irrefl n ((worlds_iff _ _ _).mp hp).2

theorem worlds_count (n : Nat) : 2 * (worlds n).length + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [worlds, List.length_append, List.length_map, List.length_range, Nat.succ_mul n (n+1),
      Nat.mul_succ n n]
    omega

theorem worlds_200 : (worlds 200).length = 19900 := by
  have h := worlds_count 200
  omega

def Solves (bit : Pair → Q → Bool) (t : Plan Q) (k : Nat) : Prop :=
  ∀ x y, x < y → y < 200 →
    run (bit (x,y)) t = (x,y) ∧ (transcript (bit (x,y)) t).length ≤ k

/-- No OR restriction needed for the lower bound. Only actual path lengths are charged. -/
theorem binary_floor {bit : Pair → Q → Bool} {t : Plan Q} {k : Nat}
    (h : Solves bit t k) : 15 ≤ k := by
  have sub : worlds 200 ⊆ within k t := by
    rintro ⟨x,y⟩ hp
    obtain ⟨a,b⟩ := (worlds_iff _ _ _).mp hp
    obtain ⟨e,c⟩ := h x y a b
    rw [← e]
    exact within_reached _ _ _ c
  have cap := Nat.le_trans ((worlds_nodup 200).length_le_of_subset sub) (within_capacity k t)
  rw [worlds_200] at cap
  by_cases small : k ≤ 14
  · have bad := Nat.le_trans cap (Nat.pow_le_pow_right (by decide : 0 < 2) small)
    exact False.elim ((by decide : ¬19900 ≤ 2^14) bad)
  · omega

def intervalOR (p : Pair) (q : Span) : Bool :=
  decide ((q.1 ≤ p.1 ∧ p.1 < q.2) ∨ (q.1 ≤ p.2 ∧ p.2 < q.2))

/-- Low bit = rank zero. The shift form avoids subtracting large masks. -/
def pack (q : Span) : Nat := (2^(q.2 - q.1) - 1) <<< q.1

def packedOR (p : Pair) (m : Nat) : Bool := m.testBit p.1 || m.testBit p.2

theorem pack_spec (q : Span) (i : Nat) :
    (pack q).testBit i = true ↔ q.1 ≤ i ∧ i < q.2 := by
  simp only [pack, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem packed_refines_interval (p : Pair) (q : Span) :
    packedOR p (pack q) = intervalOR p q := by
  apply Bool.eq_iff_iff.mpr
  simp only [packedOR, Bool.or_eq_true, pack_spec, intervalOR, decide_eq_true_eq]

theorem fault_order_invariance (x y : Nat) : packedOR (x,y) = packedOR (y,x) := by
  funext m
  exact Bool.or_comm _ _

/-- Fuel bounds tree construction. Stop immediately on a singleton. -/
def locate (next : Nat → Plan Span) : Nat → Nat → Nat → Plan Span
  | 0, a, _ => next a
  | n+1, a, b =>
    if a+1 < b then
      let m := (a+b)/2
      .ask (a,m) (locate next n a m) (locate next n m b)
    else next a

/-- All the queried subintervals have the same least remaining positive rank. -/
theorem locate_correct (next : Nat → Plan Span) (bit : Span → Bool) (z k a b : Nat)
    (hz : a ≤ z) (hb : z < b) (width : b ≤ a + 2^k)
    (cut : ∀ u v, a ≤ u → u ≤ z → (bit (u,v) = true ↔ z < v)) :
    run bit (locate next k a b) = run bit (next z) ∧
    (transcript bit (locate next k a b)).length ≤ k + (transcript bit (next z)).length := by
  induction k generalizing a b with
  | zero =>
    rw [Nat.pow_zero] at width
    have e : z = a := by omega
    subst z
    simp [locate]
  | succ k ih =>
    rw [Nat.pow_succ] at width
    by_cases size : a+1 < b
    · rw [locate, ite_eq_left size]
      dsimp only
      by_cases small : z < (a+b)/2
      · have e := (cut a ((a+b)/2) (Nat.le_refl _) hz).mpr small
        obtain ⟨hr,ht⟩ := ih a ((a+b)/2) hz small (by omega) cut
        simp only [run, transcript, e, ↓reduceIte, List.length_cons, hr, true_and]
        omega
      · have e : ¬ bit (a,(a+b)/2) = true := fun h =>
          small ((cut _ _ (Nat.le_refl _) hz).mp h)
        obtain ⟨hr,ht⟩ := ih ((a+b)/2) b (by omega) hb (by omega)
          (fun u v hu => cut u v (by omega))
        simp only [run, transcript, ite_eq_right e, List.length_cons, hr, true_and]
        omega
    · have e : z = a := by omega
      subst z
      simp [locate, size]

def finish (k x : Nat) : Plan Span :=
  locate (fun y => .leaf (x,y)) k (x+1) 200

def band (a b i j : Nat) : Plan Span := locate (finish j) i a b

def Wins (p : Pair) (t : Plan Span) (k : Nat) : Prop :=
  run (intervalOR p) t = p ∧ (transcript (intervalOR p) t).length ≤ k

theorem band_correct (x y a b i j : Nat) (hx : a ≤ x) (hb : x < b)
    (hxy : x < y) (hy : y < 200) (hi : b ≤ a + 2^i) (hj : 200 ≤ a+1 + 2^j) :
    Wins (x,y) (band a b i j) (i+j) := by
  obtain ⟨e,c⟩ := locate_correct (finish j) (intervalOR (x,y)) x i a b hx hb hi
    (by intro u v hu hz; simp only [intervalOR, decide_eq_true_eq]; omega)
  obtain ⟨f,d⟩ := locate_correct (fun z => .leaf (x,z)) (intervalOR (x,y)) y j (x+1) 200
    hxy hy (by omega) (by intro u v hu hz; simp only [intervalOR, decide_eq_true_eq]; omega)
  change run _ (finish j x) = (x,y) at f
  change (transcript _ (finish j x)).length ≤ j + 0 at d
  exact ⟨e.trans f, Nat.le_trans c (Nat.add_le_add_left d i)⟩

def five : Plan Span :=
  .ask (0,64) (band 0 64 6 8)
    (.ask (64,112)
      (.ask (64,80) (band 64 80 4 8) (band 80 112 5 7))
      (.ask (112,144) (band 112 144 5 7) (band 144 199 6 6)))

theorem split_correct {x y a b k : Nat} {l r : Plan Span} (ha : a ≤ x) (hxy : x < y)
    (yes : x < b → Wins (x,y) l k) (no : b ≤ x → Wins (x,y) r k) :
    Wins (x,y) (.ask (a,b) l r) (k+1) := by
  have e : intervalOR (x,y) (a,b) = true ↔ x < b := by
    simp only [intervalOR, decide_eq_true_eq]; omega
  by_cases h : x < b
  · simpa only [Wins, run, transcript, e, h, ↓reduceIte, List.length_cons,
      Nat.succ_le_succ_iff] using yes h
  · simpa only [Wins, run, transcript, e, h, ↓reduceIte, List.length_cons,
      Nat.succ_le_succ_iff] using no (by omega)

theorem five_correct : Solves intervalOR five 15 := by
  intro x y hxy hy
  change Wins (x,y) five 15
  unfold five
  refine split_correct (Nat.zero_le _) hxy (fun h =>
    band_correct x y 0 64 6 8 (Nat.zero_le _) h hxy hy (by decide) (by decide)) ?_
  intro h64
  refine split_correct h64 hxy ?_ ?_
  · intro h112
    refine split_correct h64 hxy ?_ ?_
    · exact fun h => band_correct x y 64 80 4 8 h64 h hxy hy (by decide) (by decide)
    · exact fun h => band_correct x y 80 112 5 7 h h112 hxy hy (by decide) (by decide)
  · intro h112
    refine split_correct h112 hxy ?_ ?_
    · exact fun h => band_correct x y 112 144 5 7 h112 h hxy hy (by decide) (by decide)
    · exact fun h => band_correct x y 144 199 6 6 h (by omega) hxy hy (by decide) (by decide)

/-- Compilation preserves branching and charges exactly the same probes. -/
def compile : Plan Span → Plan Nat
  | .leaf p => .leaf p
  | .ask q l r => .ask (pack q) (compile l) (compile r)

def encodeProbe (v : Span × Bool) : Nat × Bool := (pack v.1, v.2)

theorem compile_trace (p : Pair) (t : Plan Span) :
    run (packedOR p) (compile t) = run (intervalOR p) t ∧
    transcript (packedOR p) (compile t) = (transcript (intervalOR p) t).map encodeProbe := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | ask q l r il ir =>
    cases h : intervalOR p q <;>
      simp [compile, transcript, run, packed_refines_interval, h, encodeProbe,
        il.1, il.2, ir.1, ir.2]

theorem packed_solves : Solves packedOR (compile five) 15 := by
  intro x y hxy hy
  obtain ⟨a,b⟩ := five_correct x y hxy hy
  obtain ⟨e,f⟩ := compile_trace (x,y) five
  exact ⟨e.trans a, by rw [f, List.length_map]; exact b⟩

theorem budget_iff (k : Nat) : (∃ t, Solves packedOR t k) ↔ 15 ≤ k := by
  constructor
  · rintro ⟨t,h⟩
    exact binary_floor h
  · intro h
    refine ⟨compile five, ?_⟩
    intro x y xy hy
    obtain ⟨e,c⟩ := packed_solves x y xy hy
    exact ⟨e, Nat.le_trans c h⟩

/-- Interpreter threads the actual worker return value to the next call. -/
def execute (worker : S → Nat → Bool × S) (s : S) : Plan Nat → (Pair × List (Nat × Bool)) × S
  | .leaf p => ((p, []), s)
  | .ask m l r =>
    let out := worker s m
    let rest := if out.1 then execute worker out.2 l else execute worker out.2 r
    ((rest.1.1, (m,out.1) :: rest.1.2), rest.2)

theorem pinned_execution (worker : S → Nat → Bool × S) (s : S) (bit : Nat → Bool)
    (pin : ∀ m, worker s m = (bit m,s)) (t : Plan Nat) :
    execute worker s t = ((run bit t, transcript bit t), s) := by
  induction t with
  | leaf => rfl
  | ask m l r il ir =>
    cases e : bit m <;> simp [execute, run, transcript, pin, e, il, ir]

/-- Full state identity implies bit equality under every deterministic serve encoder. -/
theorem five_band_pair_compiler_refines_opt15 (worker : S → Nat → Bool × S) (s : S)
    (D_serve : S → List UInt8) (x y : Nat) (xy : x < y) (hy : y < 200)
    (pin : ∀ m, worker s m = (packedOR (x,y) m,s)) :
    let out := execute worker s (compile five)
    out.1.1 = (x,y) ∧ out.1.2 = (transcript (intervalOR (x,y)) five).map encodeProbe ∧
    out.1.2.length ≤ 15 ∧ out.2 = s ∧ D_serve out.2 = D_serve s ∧
    (∀ k, (∃ t, Solves packedOR t k) ↔ 15 ≤ k) := by
  dsimp only
  rw [pinned_execution worker s _ pin]
  obtain ⟨a,b⟩ := packed_solves x y xy hy
  exact ⟨a, (compile_trace _ _).2, b, rfl, rfl, budget_iff⟩

theorem tight_pair_witness :
    run (intervalOR (17,143)) five = (17,143) ∧
    (transcript (intervalOR (17,143)) five).length = 15 := by decide

theorem tail_pair_witness :
    run (intervalOR (198,199)) five = (198,199) ∧
    (transcript (intervalOR (198,199)) five).length = 9 := by decide

theorem and_oracle_failure :
    run (fun q => decide (q.1 ≤ 0 ∧ 150 < q.2)) five ≠ (0,150) := by decide

/-! ## Chronological max-plus reduction and an inclusive prefix scan -/

structure Aff where
  a : Int
  b : Int
  deriving DecidableEq

def act (f : Aff) (s : Int) : Int := max f.a (s + f.b)

/-- Left argument acts first. -/
def thenAff (f g : Aff) : Aff := ⟨max g.a (f.a + g.b), f.b + g.b⟩

theorem act_then (f g : Aff) (s : Int) :
    act (thenAff f g) s = act g (act f s) := by
  simp only [act, thenAff]
  omega

theorem max_plus_affine_assoc (f g h : Aff) :
    thenAff (thenAff f g) h = thenAff f (thenAff g h) := by
  simp only [thenAff, Aff.mk.injEq]
  constructor <;> omega

/-- No finite intercept represents the identity on all of Int. -/
theorem no_finite_identity (f : Aff) : act f (f.a - 1) ≠ f.a - 1 := by
  unfold act
  omega

def cat : Option Aff → Option Aff → Option Aff
  | none, g => g
  | f, none => f
  | some f, some g => some (thenAff f g)

def advance : Option Aff → Int → Int
  | none, s => s
  | some f, s => act f s

theorem cat_assoc (f g h : Option Aff) : cat (cat f g) h = cat f (cat g h) := by
  cases f <;> cases g <;> cases h <;> simp [cat, max_plus_affine_assoc]

theorem advance_cat (f g : Option Aff) (s : Int) :
    advance (cat f g) s = advance g (advance f s) := by
  cases f <;> cases g <;> simp [cat, advance, act_then]

/-- Page convention: reset before the increment. A prefix may end negative. -/
def step (s x : Int) : Int := max 0 s + x

theorem tick_action (s x : Int) : act ⟨x,x⟩ s = step s x := by
  simp only [act, step]
  omega

abbrev Row := Nat × Int
abbrev Cut := List Nat
abbrev Trace := List (Nat × Int)

def survivors (D : Cut) (xs : List Row) := xs.filter (fun r => decide (r.1 ∉ D))

def serial (s : Int) : List Row → Trace
  | [] => []
  | r :: rs => (r.1, step s r.2) :: serial (step s r.2) rs

def terminal (s : Int) (xs : List Row) := xs.foldl (fun t r => step t r.2) s

theorem serial_append (s : Int) (xs ys : List Row) :
    serial s (xs ++ ys) = serial s xs ++ serial (terminal s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, serial, ih, terminal, List.foldl_cons]

/-- Online tombstone skipping, with no filtered intermediate ledger. -/
def stream (D : Cut) (s : Int) : List Row → Trace
  | [] => []
  | r :: rs =>
    if r.1 ∈ D then stream D s rs
    else (r.1, step s r.2) :: stream D (step s r.2) rs

theorem stream_cold (D : Cut) (s : Int) (xs : List Row) :
    stream D s xs = serial s (survivors D xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.1 ∈ D <;> simp [stream, h, ih, survivors, serial]

/-- A cached up-sweep total and a down-sweep emitting *every* surviving prefix.
The right child can start from the left summary without waiting for its trace. -/
structure Segment where
  total : Option Aff
  emit : Int → Trace

def empty : Segment := ⟨none, fun _ => []⟩

def single (r : Row) : Segment :=
  ⟨some ⟨r.2, r.2⟩, fun s => [(r.1, step s r.2)]⟩

def link (u v : Segment) : Segment :=
  ⟨cat u.total v.total, fun s => u.emit s ++ v.emit (advance u.total s)⟩

def Refines (u : Segment) (xs : List Row) : Prop :=
  ∀ s, advance u.total s = terminal s xs ∧ u.emit s = serial s xs

theorem empty_refines : Refines empty [] := fun _ => ⟨rfl,rfl⟩

theorem single_refines (r : Row) : Refines (single r) [r] :=
  fun s => ⟨tick_action s r.2, rfl⟩

theorem link_refines {u v : Segment} {xs ys : List Row}
    (hu : Refines u xs) (hv : Refines v ys) : Refines (link u v) (xs ++ ys) := by
  intro s
  simp only [link, advance_cat, (hu s).1, (hu s).2, (hv (terminal s xs)).1,
    (hv (terminal s xs)).2, serial_append]
  simp only [terminal, List.foldl_append, and_self]

/-- A sequential block at the depth limit. Excised rows contribute the exact identity. -/
def chain (D : Cut) : List Row → Segment
  | [] => empty
  | r :: rs => if r.1 ∈ D then chain D rs else link (single r) (chain D rs)

theorem chain_refines (D : Cut) (xs : List Row) : Refines (chain D xs) (survivors D xs) := by
  induction xs with
  | nil => exact empty_refines
  | cons r rs ih =>
    by_cases h : r.1 ∈ D
    · simpa [chain, h, survivors] using ih
    · simpa [chain, h, survivors] using link_refines (single_refines r) ih

/-- Split at the floor midpoint. Empty, odd, short and all-excised blocks are legal. -/
def dyadic (D : Cut) : Nat → List Row → Segment
  | 0, xs => chain D xs
  | d+1, xs =>
    if xs.length ≤ 1 then chain D xs
    else
      let m := xs.length / 2
      link (dyadic D d (xs.take m)) (dyadic D d (xs.drop m))

theorem dyadic_refines (D : Cut) (d : Nat) (xs : List Row) :
    Refines (dyadic D d xs) (survivors D xs) := by
  induction d generalizing xs with
  | zero => exact chain_refines _ _
  | succ d ih =>
    rw [dyadic]
    split
    · exact chain_refines _ _
    · have h := link_refines (ih (xs.take (xs.length/2))) (ih (xs.drop (xs.length/2)))
      simpa only [survivors, ← List.filter_append, List.take_append_drop] using h

def blocked (D : Cut) (d : Nat) : List (List Row) → Segment
  | [] => empty
  | xs :: more => link (dyadic D d xs) (blocked D d more)

theorem blocked_refines (D : Cut) (d : Nat) (bs : List (List Row)) :
    Refines (blocked D d bs) (survivors D bs.flatten) := by
  induction bs with
  | nil => exact empty_refines
  | cons xs bs ih =>
    simpa only [blocked, survivors, List.flatten_cons, List.filter_append] using
      link_refines (dyadic_refines D d xs) ih

theorem blocked_scan_eq_stream (D : Cut) (d : Nat) (bs : List (List Row)) (s : Int) :
    (blocked D d bs).emit s = stream D s bs.flatten ∧
    advance (blocked D d bs).total s = terminal s (survivors D bs.flatten) := by
  rw [stream_cold]
  exact ⟨(blocked_refines D d bs s).2, (blocked_refines D d bs s).1⟩

/-- A clean checkpoint is reusable only for the very same surviving prefix. -/
theorem checkpoint_replay (D : Cut) (d : Nat) (pre post : List Row) (s : Int) :
    let u := dyadic D d pre
    u.emit s ++ (dyadic D d post).emit (advance u.total s) =
      serial s (survivors D (pre ++ post)) := by
  simpa only [survivors, List.filter_append, link] using
    (link_refines (dyadic_refines D d pre) (dyadic_refines D d post) s).2

/-! ## A latched crossing is raw evidence. Publication requires a separate guard. -/

def crossed (θ : Int) (ts : Trace) := ts.any (fun t => decide (θ ≤ t.2))

def guard (prior raw : Bool) := prior && raw

structure Projection where
  trace : Trace
  born : Bool
  deriving DecidableEq

def project (θ : Int) (prior : Bool) (ts : Trace) : Projection :=
  ⟨ts, guard prior (crossed θ ts)⟩

def hot (θ : Int) (prior : Bool) (D : Cut) (d : Nat) (bs : List (List Row)) :=
  project θ prior ((blocked D d bs).emit 0)

def cold (θ : Int) (prior : Bool) (D : Cut) (xs : List Row) :=
  project θ prior (serial 0 (survivors D xs))

/-- Equality of full traces, including the first hit and its original episode ID.
The guard constrains the published bit, not the algebraic scan. -/
theorem dyadic_maxplus_scan_eq_cold_recompute (θ : Int) (prior : Bool) (D : Cut)
    (d : Nat) (bs : List (List Row)) :
    (blocked D d bs).emit 0 = stream D 0 bs.flatten ∧
    stream D 0 bs.flatten = serial 0 (survivors D bs.flatten) ∧
    hot θ prior D d bs = cold θ prior D bs.flatten ∧
    (∀ encode : Projection → List UInt8,
      encode (hot θ prior D d bs) = encode (cold θ prior D bs.flatten)) := by
  have a := (blocked_scan_eq_stream D d bs 0).1
  have b := stream_cold D 0 bs.flatten
  have c : hot θ prior D d bs = cold θ prior D bs.flatten := by
    unfold hot cold
    rw [a,b]
  exact ⟨a,b,c,fun encode => congrArg encode c⟩

/-- Exactly the V7-M29 one-transaction contract. The initial prior is the
archived crossing. Later transactions use the last published bit. -/
theorem guard_unique (prior raw b : Bool) :
    ((prior = true → b = raw) ∧ (prior = false → b = false)) ↔
      b = guard prior raw := by
  cases prior <;> cases raw <;> cases b <;> decide

theorem unbirth_contract (θ : Int) (prior : Bool) (D : Cut) (d : Nat)
    (bs : List (List Row)) :
    (prior = true → (hot θ prior D d bs).born =
      crossed θ (serial 0 (survivors D bs.flatten))) ∧
    (prior = false → (hot θ prior D d bs).born = false) := by
  rw [(dyadic_maxplus_scan_eq_cold_recompute θ prior D d bs).2.2.1]
  exact (guard_unique _ _ _).mpr rfl

theorem guard_gap_iff (prior raw : Bool) :
    guard prior raw ≠ raw ↔ prior = false ∧ raw = true := by
  cases prior <;> cases raw <;> decide

theorem cut_extensionality {D E : Cut} (same : ∀ i, i ∈ D ↔ i ∈ E)
    (θ : Int) (prior : Bool) (d e : Nat) (bs cs : List (List Row))
    (order : bs.flatten = cs.flatten) :
    hot θ prior D d bs = hot θ prior E e cs := by
  rw [(dyadic_maxplus_scan_eq_cold_recompute θ prior D d bs).2.2.1,
      (dyadic_maxplus_scan_eq_cold_recompute θ prior E e cs).2.2.1, order]
  simp only [cold, survivors, same]

theorem batch_perm {D E : Cut} (perm : D.Perm E) (θ : Int) (prior : Bool)
    (d : Nat) (bs : List (List Row)) : hot θ prior D d bs = hot θ prior E d bs :=
  cut_extensionality (fun _ => perm.mem_iff) θ prior d d bs bs rfl

theorem candidate_perm {α : Type} {xs ys : List α} (perm : xs.Perm ys)
    (evaluate : α → Projection) :
    (xs.filter (fun i => (evaluate i).born)).Perm
      (ys.filter (fun i => (evaluate i).born)) :=
  perm.filter _

def rawHit (θ : Int) (D : Cut) (xs : List Row) :=
  crossed θ (serial 0 (survivors D xs))

def commitMany (θ : Int) (xs : List Row) (D : Cut) (prior : Bool) : List Cut → Bool
  | [] => prior
  | E :: es => commitMany θ xs (D ++ E) (guard prior (rawHit θ (D ++ E) xs)) es

theorem sticky_unbirth (θ : Int) (xs : List Row) (D : Cut) (prior : Bool) (es : List Cut)
    (born : commitMany θ xs D prior es = true) : prior = true := by
  induction es generalizing D prior with
  | nil => exact born
  | cons e es ih =>
    rw [commitMany] at born
    exact (Bool.and_eq_true _ _ |>.mp (ih _ _ born)).1

def noise : List Row := [(0,2),(1,-4),(2,2)]

theorem unbirth_guard_mandatory_countermodel :
    serial 0 noise = [(0,2),(1,-2),(2,2)] ∧
    rawHit 4 [] noise = false ∧ rawHit 4 [1] noise = true ∧
    (hot 4 (rawHit 4 [] noise) [1] 2 [noise]).trace = [(0,2),(2,4)] ∧
    (cold 4 (rawHit 4 [] noise) [1] noise).born = false := by decide

theorem actual_unbirth_witness :
    rawHit 5 [] [(7,3),(8,2),(9,-9)] = true ∧
    hot 5 true [8] 3 [[(7,3)], [], [(8,2),(9,-9)]] = ⟨[(7,3),(9,-6)],false⟩ := by decide

theorem retained_crossing_witness :
    hot 5 true [2] 2 [[(1,3),(2,-1)],[(3,3),(4,-9)]] =
      ⟨[(1,3),(3,6),(4,-3)],true⟩ := by decide

theorem time_order_noncomm_witness :
    thenAff ⟨2,2⟩ ⟨-4,-4⟩ ≠ thenAff ⟨-4,-4⟩ ⟨2,2⟩ ∧
    terminal 0 [(0,2),(1,-4)] = -2 ∧ terminal 0 [(1,-4),(0,2)] = 2 ∧
    rawHit 4 [] noise = false ∧ rawHit 4 [] [(1,-4),(0,2),(2,2)] = true := by decide

/-- Permuting independent cuts inside one transaction is different from
committing intermediate decisions. The latter are observable and sticky. -/
theorem commit_order_obstruction :
    let xs := (3,4) :: noise
    rawHit 4 [] xs = true ∧ rawHit 4 [3,1] xs = true ∧
    commitMany 4 xs [] true [[3],[1]] = false ∧
    commitMany 4 xs [] true [[1],[3]] = true := by decide

/-! ## Optional set-based policy for independently committed deletions

For a fixed archive, the largest deletion-antitone minorant of the raw
crossing is its conjunction over all subcuts. For Page it suffices to
remove just the nonnegative optional rows. Scores must be frozen by ID.
This stricter policy is separate from the one-batch V7-M29 equality.
-/

def lowCut (g : Nat → Int) (D : Cut) := D.filter (fun i => decide (0 ≤ g i))

theorem crossed_cons (θ : Int) (i : Nat) (v : Int) (ts : Trace) :
    crossed θ ((i,v) :: ts) = true ↔ θ ≤ v ∨ crossed θ ts = true := by
  simp [crossed]

theorem low_stream_le (θ : Int) (pos : 0 < θ) (g : Nat → Int)
    (D E : Cut) (sub : E ⊆ D) (xs : List Row)
    (fixed : ∀ r ∈ xs, g r.1 = r.2) (s t : Int) (le : max 0 s ≤ max 0 t) (live : t < θ) :
    crossed θ (stream (lowCut g D) s xs) = true → crossed θ (stream E t xs) = true := by
  induction xs generalizing s t with
  | nil => exact fun h => h
  | cons r xs ih =>
    have hr := fixed r (by simp)
    have tail := ih (fun u hu => fixed u (List.mem_cons_of_mem _ hu))
    have elig : r.1 ∈ lowCut g D ↔ r.1 ∈ D ∧ 0 ≤ r.2 := by
      simp [lowCut, hr]
    rw [stream, stream]
    by_cases a : r.1 ∈ lowCut g D
    · rw [ite_eq_left a]
      have plus := (elig.mp a).2
      by_cases b : r.1 ∈ E
      · rw [ite_eq_left b]
        exact tail s t le live
      · rw [ite_eq_right b, crossed_cons]
        by_cases c : θ ≤ step t r.2
        · exact fun _ => .inl c
        · exact fun h => .inr (tail s (step t r.2) (by unfold step; omega) (by omega) h)
    · rw [ite_eq_right a, crossed_cons]
      by_cases b : r.1 ∈ E
      · rw [ite_eq_left b]
        have neg : ¬0 ≤ r.2 := fun p => a (elig.mpr ⟨sub b,p⟩)
        rintro (hit | h)
        · unfold step at hit
          omega
        · exact tail (step s r.2) t (by unfold step; omega) live h
      · rw [ite_eq_right b, crossed_cons]
        by_cases c : θ ≤ step t r.2
        · exact fun _ => .inl c
        · rintro (hit | h)
          · unfold step at hit c
            omega
          · exact .inr (tail (step s r.2) (step t r.2) (by unfold step; omega) (by omega) h)

theorem all_subcuts_iff (θ : Int) (pos : 0 < θ) (g : Nat → Int)
    (D : Cut) (xs : List Row) (fixed : ∀ r ∈ xs, g r.1 = r.2) :
    rawHit θ (lowCut g D) xs = true ↔ ∀ E : Cut, E ⊆ D → rawHit θ E xs = true := by
  constructor
  · intro h E sub
    have a := low_stream_le θ pos g D E sub xs fixed 0 0 (Int.le_refl _) pos
    rw [stream_cold, stream_cold] at a
    exact a h
  · intro h
    exact h _ (fun _ hm => (List.mem_filter.mp hm).1)

theorem greatest_antitone_guard (θ : Int) (pos : 0 < θ) (g : Nat → Int)
    (xs : List Row) (fixed : ∀ r ∈ xs, g r.1 = r.2)
    (f : Cut → Bool) (anti : ∀ D E, E ⊆ D → f D = true → f E = true)
    (safe : ∀ D, f D = true → rawHit θ D xs = true) (D : Cut) (h : f D = true) :
    rawHit θ (lowCut g D) xs = true := by
  apply (all_subcuts_iff θ pos g D xs fixed).mpr
  exact fun E sub => safe E (anti D E sub h)

theorem low_guard_antitone (θ : Int) (pos : 0 < θ) (g : Nat → Int)
    (xs : List Row) (fixed : ∀ r ∈ xs, g r.1 = r.2) (D E : Cut) (sub : E ⊆ D)
    (h : rawHit θ (lowCut g D) xs = true) : rawHit θ (lowCut g E) xs = true := by
  apply (all_subcuts_iff θ pos g E xs fixed).mpr
  exact fun F hf => (all_subcuts_iff θ pos g D xs fixed).mp h F (fun _ hi => sub (hf hi))

/-! Kernel dependency audit -/
#print axioms within_capacity
#print axioms within_reached
#print axioms worlds_iff
#print axioms worlds_nodup
#print axioms worlds_count
#print axioms worlds_200
#print axioms binary_floor
#print axioms pack_spec
#print axioms packed_refines_interval
#print axioms fault_order_invariance
#print axioms locate_correct
#print axioms band_correct
#print axioms split_correct
#print axioms five_correct
#print axioms compile_trace
#print axioms packed_solves
#print axioms budget_iff
#print axioms pinned_execution
#print axioms five_band_pair_compiler_refines_opt15
#print axioms tight_pair_witness
#print axioms tail_pair_witness
#print axioms and_oracle_failure
#print axioms act_then
#print axioms max_plus_affine_assoc
#print axioms no_finite_identity
#print axioms cat_assoc
#print axioms advance_cat
#print axioms tick_action
#print axioms serial_append
#print axioms stream_cold
#print axioms empty_refines
#print axioms single_refines
#print axioms link_refines
#print axioms chain_refines
#print axioms dyadic_refines
#print axioms blocked_refines
#print axioms blocked_scan_eq_stream
#print axioms checkpoint_replay
#print axioms dyadic_maxplus_scan_eq_cold_recompute
#print axioms guard_unique
#print axioms unbirth_contract
#print axioms guard_gap_iff
#print axioms cut_extensionality
#print axioms batch_perm
#print axioms candidate_perm
#print axioms sticky_unbirth
#print axioms unbirth_guard_mandatory_countermodel
#print axioms actual_unbirth_witness
#print axioms retained_crossing_witness
#print axioms time_order_noncomm_witness
#print axioms commit_order_obstruction
#print axioms crossed_cons
#print axioms low_stream_le
#print axioms all_subcuts_iff
#print axioms greatest_antitone_guard
#print axioms low_guard_antitone

end Jubilee.V8.M30
