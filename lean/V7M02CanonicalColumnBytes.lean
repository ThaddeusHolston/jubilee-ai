import Init

/-!
V7-M02. One exact lane per request. Finite BF16 values and private deltas
share the unit 2^(-133). The stamp is an audit fence outside serving bytes.
Only port reads enter a private computation. A cut keeps surviving slots.
-/
set_option autoImplicit false
namespace V7M02

abbrev Bytes := List UInt8

/-! One rounding decision, including binade carries. -/

def gap (a b : Nat) := a - b + (b - a)

def evenQuot (n u : Nat) : Nat :=
  let q := n / u
  let r := n % u
  if 2*r < u ∨ (2*r = u ∧ q % 2 = 0) then q else q + 1

theorem nearest_cell (n u : Nat) (hu : 0 < u) :
    gap n (evenQuot n u * u) = min (n%u) (u-n%u) ∧
    (2*(n%u) = u → evenQuot n u % 2 = 0) := by
  have := Nat.mod_add_div' n u
  have := Nat.mod_lt n hu
  simp only [evenQuot]
  split
  · unfold gap
    omega
  · rw [Nat.succ_mul]
    unfold gap
    omega

/-- Magnitude indices concatenate exponent and fraction. Extend beyond
the last finite value only to locate the overflow boundary. -/
def band (i : Nat) := i / 128 - 1
def tick (i : Nat) := (i - band i * 128) * 2 ^ band i
def shift (n : Nat) := n.log2 - 7
def unit (n : Nat) := 2 ^ shift n
def floorCode (n : Nat) := shift n * 128 + n / unit n
def roundCode (n : Nat) := shift n * 128 + evenQuot n (unit n)

theorem decode_window (s q : Nat) (lo : s = 0 ∨ 128 ≤ q) (hi : q ≤ 256) :
    tick (s * 128 + q) = q * 2^s := by
  unfold tick band
  by_cases e : q = 256
  · subst q
    rw [show (s * 128 + 256) / 128 - 1 = s+1 by omega,
        show s * 128 + 256 - (s+1)*128 = 128 by omega, Nat.pow_succ]
    rw [Nat.mul_comm (2^s) 2, ← Nat.mul_assoc]
  · rw [show (s * 128 + q) / 128 - 1 = s by omega, Nat.add_sub_cancel_left]

theorem adjacent_ticks (i : Nat) : tick (i+1) = tick i + 2 ^ band i := by
  let s := band i
  let q := i - s*128
  have e : i = s*128 + q := by unfold q s band; omega
  have lo : s = 0 ∨ 128 ≤ q := by unfold q s band; omega
  have hi : q < 256 := by unfold q s band; omega
  change tick (i+1) = tick i + 2^s
  rw [e, Nat.add_assoc, decode_window s (q+1) (by omega) hi,
      decode_window s q lo (by omega), Nat.succ_mul]

theorem ticks_mono {i j : Nat} (h : i ≤ j) : tick i ≤ tick j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [adjacent_ticks]; exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem significand_window (n : Nat) :
    (shift n = 0 ∨ 128 ≤ n / unit n) ∧ n / unit n < 256 := by
  have pos : 0 < unit n := Nat.pow_pos (by decide)
  constructor
  · by_cases e : shift n = 0
    · exact .inl e
    right
    have nz : n ≠ 0 := by intro h; subst n; exact e rfl
    rw [Nat.le_div_iff_mul_le pos]
    unfold unit
    rw [show 128 = 2^7 by decide, ← Nat.pow_add,
        show 7 + shift n = n.log2 by unfold shift at *; omega]
    exact Nat.log2_self_le nz
  · rw [Nat.div_lt_iff_lt_mul pos]
    unfold unit
    rw [show 256 = 2^8 by decide, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by unfold shift; omega))

theorem bf16_bracket (n : Nat) :
    tick (floorCode n) = n / unit n * unit n ∧
    tick (floorCode n + 1) = n / unit n * unit n + unit n := by
  obtain ⟨lo, hi⟩ := significand_window n
  unfold floorCode
  rw [decode_window _ _ lo (by omega), Nat.add_assoc,
      decode_window (shift n) (n / unit n + 1) (by omega) hi, Nat.succ_mul]
  exact ⟨rfl, rfl⟩

theorem bf16_distance_and_parity (n : Nat) :
    gap n (tick (roundCode n)) = min (n % unit n) (unit n - n % unit n) ∧
    (2 * (n % unit n) = unit n → roundCode n % 2 = 0) := by
  obtain ⟨lo, hi⟩ := significand_window n
  have p : evenQuot n (unit n) = n / unit n ∨
      evenQuot n (unit n) = n / unit n + 1 := by
    simp only [evenQuot]; split <;> simp
  obtain ⟨a,b⟩ := nearest_cell n (unit n) (Nat.pow_pos (by decide))
  unfold roundCode
  rw [decode_window (shift n) (evenQuot n (unit n)) (by omega) (by omega)]
  exact ⟨a, fun h => by have := b h; omega⟩

/-- Global optimum, even against magnitudes across a binade boundary. -/
theorem bf16_nearest (n i : Nat) :
    gap n (tick (roundCode n)) ≤ gap n (tick i) := by
  rw [(bf16_distance_and_parity n).1]
  obtain ⟨a,b⟩ := bf16_bracket n
  have := Nat.mod_add_div' n (unit n)
  unfold gap
  by_cases h : i ≤ floorCode n
  · have := ticks_mono h
    omega
  · have := ticks_mono (show floorCode n + 1 ≤ i by omega)
    omega

/-- The tight error in twice-tick units is one spacing. -/
theorem half_ulp_exact :
    (∀ n, 2 * gap n (tick (roundCode n)) ≤ unit n) ∧
    (∃ n, 0 < unit n ∧ 2 * gap n (tick (roundCode n)) = unit n) := by
  refine ⟨fun n => ?_, 257, by decide +kernel⟩
  rw [(bf16_distance_and_parity n).1]
  omega

structure Base where
  negative : Bool
  magnitude : Fin 32640
  deriving DecidableEq

def signed (negative : Bool) (n : Nat) : Int :=
  if negative then -(n : Int) else (n : Int)

def Base.exact (b : Base) := signed b.negative (tick b.magnitude.val)
def word (negative : Bool) (m : Nat) : Bytes :=
  [UInt8.ofNat (m%256), UInt8.ofNat (m/256 + if negative then 128 else 0)]
def Base.bits (b : Base) := word b.negative b.magnitude.val

def finish (z : Int) : Option Bytes :=
  let m := roundCode z.natAbs
  if m < 32640 then some (word (decide (z < 0)) m) else none

def pool (base : Base) (xs : List Int) : Option Bytes :=
  match xs with
  | [] => some base.bits
  | x :: tail => finish (base.exact + (x :: tail).sum)

theorem single_rne (base : Base) (xs : List Int) (h : xs ≠ []) :
    pool base xs = finish (base.exact + xs.sum) := by
  cases xs with
  | nil => contradiction
  | cons => rfl

theorem exact_sum_perm {xs ys : List Int} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem pool_perm (base : Base) {xs ys : List Int} (p : xs.Perm ys) :
    pool base xs = pool base ys := by
  cases xs with
  | nil => rw [← List.Perm.nil_eq p]
  | cons x xs =>
    have n : ys ≠ [] := by have := p.length_eq; intro e; simp [e] at this
    rw [single_rne _ _ (by simp), single_rne _ _ n, exact_sum_perm p]

/-! Owner-indexed capabilities. The program is shared across the two
worlds. Neither a bank lookup nor a foreign owner is a read constructor. -/

structure Pin where
  epoch : Nat
  context : Nat
  trunk : Int
  commons : Option Int
  veto : Bool
  base : Base
  deriving DecidableEq

def pin (k ctx : Nat) (x d : Int) (consent veto : Bool) (b : Base) : Pin :=
  ⟨k, ctx, x, if consent then some d else none, veto, b⟩

structure Block where
  trunkMix : Int
  publicMix : Int
  knot : Int
  weight : Int

structure Owner (i : Nat) where
  role : Nat
  seed : Int
  target : Int
  threshold : Int
  gain : Int
  layers : List Block
  deep : 2 ≤ layers.length

structure World where
  input : Pin
  own : (i : Nat) → Owner i

inductive Port (i : Nat) : Type → Type 1 where
  | own : Port i (Owner i)
  | trunk : Port i Int
  | commons : Port i (Option Int)
  | veto : Port i Bool

def readPort {i : Nat} {α : Type} (w : World) : Port i α → α
  | .own => w.own i
  | .trunk => w.input.trunk
  | .commons => w.input.commons
  | .veto => w.input.veto

inductive Plan (i : Nat) : Type → Type 1 where
  | pure {α : Type} (x : α) : Plan i α
  | fetch {α : Type} (p : Port i α) : Plan i α
  | bind {α β : Type} (a : Plan i α) (k : α → Plan i β) : Plan i β

def eval {i : Nat} {α : Type} (w : World) : Plan i α → α
  | .pure x => x
  | .fetch p => readPort w p
  | .bind a k => eval w (k (eval w a))

theorem reachable_column_depends_only_on_owner_and_pin
    {i : Nat} {α : Type} (t : Plan i α) {w v : World}
    (owner : w.own i = v.own i) (frozen : w.input = v.input) :
    eval w t = eval v t := by
  induction t with
  | pure => rfl
  | fetch p => cases p <;> simp only [eval, readPort, owner, frozen]
  | bind a k ih kh => simp only [eval, ih]; exact kh _

structure Slot where
  role : Nat
  threshold : Int
  gain : Int
  bias : Int
  layers : List Block
  delta : Option Int

def residual (x d h : Int) (b : Block) : Int :=
  h + b.weight * max (h + b.trunkMix * x + b.publicMix * d - b.knot) 0

/-- One private residual fit, then a gated private stack. -/
def assemble {i : Nat} (o : Owner i) (x : Int) (d : Option Int) (veto : Bool) : Slot :=
  let bias := o.seed + (o.target - x)
  let dx := if !veto && decide (o.threshold ≤ x)
    then some (o.gain * o.layers.foldl (residual x (d.getD 0)) x + bias)
    else none
  ⟨o.role, o.threshold, o.gain, bias, o.layers, dx⟩

def column (i : Nat) : Plan i Slot :=
  .bind (.fetch .own) fun o =>
  .bind (.fetch .trunk) fun x =>
  .bind (.fetch .commons) fun d =>
  .bind (.fetch .veto) fun v => .pure (assemble o x d v)

def fresh (w : World) (i : Nat) := eval w (column i)

theorem denied_commons_erased (k ctx : Nat) (x d e : Int) (v : Bool) (b : Base)
    (own : (j : Nat) → Owner j) (i : Nat) :
    fresh ⟨pin k ctx x d false v b, own⟩ i =
    fresh ⟨pin k ctx x e false v b, own⟩ i := rfl

theorem veto_no_delta (w : World) (i : Nat) (h : w.input.veto = true) :
    (fresh w i).delta = none := by
  change (assemble (w.own i) w.input.trunk w.input.commons w.input.veto).delta = _
  simp [assemble, h]

/-! Canonical byte stream. ULEB128 for unbounded naturals, ZigZag for
signed fields, explicit tags, and two raw little-endian BF16 octets. -/

def putNat (n : Nat) : Bytes :=
  if h : n < 128 then [UInt8.ofNat n]
  else UInt8.ofNat (128 + n % 128) :: putNat (n / 128)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def getNat : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: bs =>
    if b.toNat < 128 then some (b.toNat, bs)
    else (getNat bs).map fun p => (b.toNat - 128 + 128*p.1, p.2)

theorem nat_prefix_roundtrip (n : Nat) (tail : Bytes) :
    getNat (putNat n ++ tail) = some (n, tail) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [putNat]
    split
    · next h =>
      have e : (UInt8.ofNat n).toNat = n := by rw [UInt8.toNat_ofNat']; omega
      simp [getNat, e, h]
    · next h =>
      have e : (UInt8.ofNat (128 + n%128)).toNat = 128 + n%128 := by
        rw [UInt8.toNat_ofNat']; omega
      have t := ih (n/128) (Nat.div_lt_self (by omega) (by decide))
      rw [List.cons_append, getNat, e, ite_eq_right (by omega), t]
      simp [Nat.mod_add_div]

def putInt : Int → Bytes
  | .ofNat n => putNat (2*n)
  | .negSucc n => putNat (2*n+1)

def putOpt : Option Int → Bytes
  | none => [0]
  | some z => 1 :: putInt z

def putBlock (b : Block) : Bytes :=
  putInt b.trunkMix ++ putInt b.publicMix ++ putInt b.knot ++ putInt b.weight

abbrev Row := Nat × Slot

def putRow (r : Row) : Bytes :=
  let s := r.2
  putNat r.1 ++ putNat s.role ++ putInt s.threshold ++ putInt s.gain ++ putInt s.bias ++
    putNat s.layers.length ++ s.layers.flatMap putBlock ++ putOpt s.delta

def putPin (p : Pin) : Bytes :=
  putNat p.epoch ++ putNat p.context ++ putInt p.trunk ++ putOpt p.commons ++
    [if p.veto then 1 else 0] ++ p.base.bits

def output (p : Pin) (rows : List Row) : Option Bytes :=
  pool p.base (rows.filterMap fun r => r.2.delta)

def encode (p : Pin) (rows : List Row) : Option Bytes :=
  (output p rows).map fun bits =>
    [86,55,67,50] ++ putPin p ++ putNat rows.length ++ rows.flatMap putRow ++ bits

def order (ids : List Nat) := ids.mergeSort fun a b => decide (a ≤ b)

theorem order_perm (ids : List Nat) : (order ids).Perm ids :=
  List.mergeSort_perm _ _

theorem order_sorted (ids : List Nat) : (order ids).Pairwise (· ≤ ·) := by
  let cmp := fun a b : Nat => decide (a ≤ b)
  have tr : ∀ a b c, cmp a b → cmp b c → cmp a c := by
    simp only [cmp, decide_eq_true_eq]; intros; omega
  have tot : ∀ a b, (cmp a b || cmp b a) = true := by
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; intros; omega
  simpa only [order, cmp, decide_eq_true_eq] using List.pairwise_mergeSort tr tot ids

theorem order_unique {xs ys : List Nat} (h : xs.Perm ys) : order xs = order ys :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b)
    (order_sorted xs) (order_sorted ys) (((order_perm xs).trans h).trans (order_perm ys).symm)

def rebuild (w : World) (ids : List Nat) : List Row :=
  (order ids).map fun i => (i, fresh w i)

def cold (w : World) (ids : List Nat) := encode w.input (rebuild w ids)

def delSHA (digest : Bytes → Bytes) (a b : Bytes) : Nat :=
  if digest a = digest b then 0 else 1

/-- Quantifies over all permutations, with the full record and a supplied digest. -/
theorem canonical_pool_perm_invariant (w : World) (digest : Bytes → Bytes)
    {xs ys : List Nat} (h : xs.Perm ys) :
    rebuild w xs = rebuild w ys ∧
    output w.input (rebuild w xs) = output w.input (rebuild w ys) ∧
    cold w xs = cold w ys ∧ (cold w xs).map digest = (cold w ys).map digest := by
  simp only [cold, rebuild, order_unique h, and_self]

theorem same_survivors_same_bytes {w v : World} {xs ys : List Nat}
    (hx : xs.Nodup) (hy : ys.Nodup) (keys : ∀ i, i ∈ xs ↔ i ∈ ys)
    (hp : w.input = v.input) (ho : ∀ i ∈ xs, w.own i = v.own i) :
    cold w xs = cold v ys := by
  have eq := order_unique ((List.perm_ext_iff_of_nodup hx hy).mpr keys)
  unfold cold rebuild
  rw [hp, ← eq]
  apply congrArg (encode v.input)
  apply List.map_congr_left
  intro i h
  exact congrArg (Prod.mk i) (reachable_column_depends_only_on_owner_and_pin (column i)
    (ho i ((order_perm xs).mem_iff.mp h)) hp)

theorem closed_rows_bypass (p : Pin) (rows : List Row)
    (h : ∀ r ∈ rows, r.2.delta = none) : output p rows = some p.base.bits := by
  have e : (rows.filterMap fun r => r.2.delta) = [] := by
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      rw [List.filterMap_cons, h r (by simp)]
      exact ih (fun s hs => h s (by simp [hs]))
  rw [output, e]; rfl

/-! An immutable state machine. Each event consumes one non-reused
generation, including a refused attempt. Only the live view is encoded.
The owner directory (including the role map) is fixed in one lineage. -/

abbrev Cache := Nat → Option Slot

structure State where
  w : World
  live : List Nat
  deadKeys : List Nat
  deadRoles : List Nat
  cache : Cache
  generation : Nat

def start (w : World) : State := ⟨w, [], [], [], fun _ => none, 0⟩
def role (w : World) (i : Nat) := (w.own i).role

def allowed (s : State) (i : Nat) : Bool :=
  decide (i ∉ s.deadKeys ∧ role s.w i ∉ s.deadRoles ∧ role s.w i ∉ s.live.map (role s.w))

def enroll (s : State) (i : Nat) : State :=
  if allowed s i then
    { s with live := i :: s.live, cache := fun j =>
        if j = i then some (fresh s.w i) else s.cache j }
  else s

def keep (w : World) (i j : Nat) : Bool := decide (role w j ≠ role w i)

def cut (s : State) (i : Nat) : State :=
  { s with live := s.live.filter (keep s.w i)
           deadKeys := i :: s.deadKeys
           deadRoles := role s.w i :: s.deadRoles
           cache := fun j => if keep s.w i j then s.cache j else none }

def rotate (s : State) (p : Pin) : State :=
  let w := { s.w with input := p }
  { s with w, cache := fun j => if j ∈ s.live then some (fresh w j) else none }

inductive Event where
  | add (key : Nat)
  | drop (key : Nat)
  | repin (p : Pin)

def step (s : State) (e : Event) : State :=
  let t := match e with
    | .add i => enroll s i
    | .drop i => cut s i
    | .repin p => rotate s p
  { t with generation := s.generation + 1 }

def run (s : State) (es : List Event) := es.foldl step s

def Valid (s : State) : Prop :=
  (s.live.map (role s.w)).Nodup ∧
  (∀ j ∈ s.live, j ∉ s.deadKeys ∧ role s.w j ∉ s.deadRoles) ∧
  ∀ j, s.cache j = if j ∈ s.live then some (fresh s.w j) else none

theorem valid_start (w : World) : Valid (start w) := by simp [Valid, start]

theorem valid_enroll {s : State} (v : Valid s) (i : Nat) : Valid (enroll s i) := by
  unfold enroll
  split
  · next h =>
    obtain ⟨key, tag, new⟩ := of_decide_eq_true h
    refine ⟨List.nodup_cons.mpr ⟨new, v.1⟩, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | old
      · exact ⟨key, tag⟩
      · exact v.2.1 j old
    · intro j
      by_cases e : j = i
      · subst j; simp
      · simp [e, v.2.2 j]
  · exact v

theorem valid_cut {s : State} (v : Valid s) (i : Nat) : Valid (cut s i) := by
  refine ⟨?_, ?_, ?_⟩
  · exact v.1.sublist ((List.filter_sublist (p := keep s.w i) (l := s.live)).map _)
  · intro j hj
    obtain ⟨mem,k⟩ := List.mem_filter.mp hj
    have diff : role s.w j ≠ role s.w i := of_decide_eq_true k
    have ne : j ≠ i := fun e => diff (congrArg (role s.w) e)
    obtain ⟨a,b⟩ := v.2.1 j mem
    simp [cut, ne, diff, a, b]
  · intro j
    cases h : keep s.w i j <;> simp [cut, h, v.2.2 j]

theorem valid_rotate {s : State} (v : Valid s) (p : Pin) : Valid (rotate s p) :=
  ⟨v.1, v.2.1, fun _ => rfl⟩

theorem valid_step {s : State} (v : Valid s) (e : Event) : Valid (step s e) := by
  cases e with
  | add i => exact valid_enroll v i
  | drop i => exact valid_cut v i
  | repin p => exact valid_rotate v p

theorem valid_run {s : State} (v : Valid s) (es : List Event) : Valid (run s es) := by
  induction es generalizing s with
  | nil => exact v
  | cons e es ih => exact ih (valid_step v e)

theorem sticky_role_retry (s : State) (i j : Nat) (h : role s.w j = role s.w i) :
    enroll (cut s i) j = cut s i := by simp [enroll, allowed, cut, h]

theorem survivor_cache_kept (s : State) (i j : Nat) (h : role s.w j ≠ role s.w i) :
    (cut s i).cache j = s.cache j := by simp [cut, keep, h]

def hotRows (s : State) : List Row :=
  (order s.live).filterMap fun i => (s.cache i).map (Prod.mk i)

def hot (s : State) := encode s.w.input (hotRows s)

theorem cache_refines_rebuild {s : State} (v : Valid s) :
    hotRows s = rebuild s.w s.live := by
  have sub (xs : List Nat) (h : ∀ i ∈ xs, i ∈ s.live) :
      (xs.filterMap fun i => (s.cache i).map (Prod.mk i)) =
        xs.map fun i => (i, fresh s.w i) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.filterMap_cons, v.2.2 i, ite_eq_left (h i (by simp)), Option.map_some,
        List.map_cons, ih (fun j hj => h j (by simp [hj]))]
  exact sub _ (fun _ => (order_perm s.live).mem_iff.mp)

theorem hot_cut_eq_cold {s : State} (v : Valid s) (i : Nat) {ids : List Nat}
    (p : s.live.Perm ids) :
    hot (cut s i) = cold s.w (ids.filter (keep s.w i)) := by
  rw [hot, cache_refines_rebuild (valid_cut v i)]
  change cold s.w (s.live.filter (keep s.w i)) = _
  exact (canonical_pool_perm_invariant _ id (p.filter _)).2.2.1

def stamp (s : State) := (s.generation, s.w.input)

/-- Compare once against the current state in the same lineage. -/
def publish (snapshot now : State) : Option Bytes :=
  if stamp snapshot = stamp now then hot snapshot else none

theorem generation_run (s : State) (es : List Event) :
    (run s es).generation = s.generation + es.length := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    change (run (step s e) es).generation = _
    rw [ih, List.length_cons]
    change s.generation + 1 + es.length = _
    omega

theorem stamp_fence (s : State) (later : List Event) :
    stamp s = stamp (run s later) ↔ later = [] := by
  constructor
  · intro h
    have g : s.generation = (run s later).generation := congrArg Prod.fst h
    rw [generation_run] at g
    exact List.length_eq_zero_iff.mp (by omega)
  · intro h; subst later; rfl

theorem stale_read_rejected (s : State) (later : List Event) (h : later ≠ []) :
    publish s (run s later) = none := by simp [publish, stamp_fence, h]

/-- No cache correctness premise. Arbitrary history before acquisition,
arbitrary events between acquisition and the final publication check. -/
theorem published_bytes_eq_cold_at_stamp (w : World) (history later : List Event) (b : Bytes) :
    let snap := run (start w) history
    let now := run snap later
    publish snap now = some b ↔ stamp snap = stamp now ∧ cold now.w now.live = some b := by
  intro snap now
  have v : Valid snap := valid_run (valid_start w) history
  change publish snap (run snap later) = some b ↔ _
  by_cases h : later = []
  · subst later
    change publish snap snap = some b ↔ stamp snap = stamp snap ∧ cold snap.w snap.live = some b
    simp [publish, hot, cache_refines_rebuild v, cold]
  · have bad : stamp snap ≠ stamp now := fun e => h ((stamp_fence snap later).mp e)
    rw [stale_read_rejected _ _ h]
    simp [bad]

theorem published_delSHA_zero (w : World) (history later : List Event)
    (digest : Bytes → Bytes) (a b : Bytes)
    (ok : publish (run (start w) history) (run (run (start w) history) later) = some a)
    (ref : let now := run (run (start w) history) later
           cold now.w now.live = some b) :
    a = b ∧ delSHA digest a b = 0 := by
  have e := ((published_bytes_eq_cold_at_stamp w history later a).mp ok).2
  have eq := Option.some.inj (e.symm.trans ref)
  simp [eq, delSHA]

/-! Real enrollment journals. A batch must have distinct roles before
any order is tried. Otherwise first acceptance could select a winner. -/

def insertAll (w : World) (ids : List Nat) := run (start w) (ids.map Event.add)

theorem insert_shape (w : World) (ids : List Nat) (ok : (ids.map (role w)).Nodup) :
    (insertAll w ids).w = w ∧ (insertAll w ids).live = ids.reverse ∧
    (insertAll w ids).deadKeys = [] ∧ (insertAll w ids).deadRoles = [] := by
  suffices aux : ∀ xs : List Nat, (xs.map (role w)).Nodup →
      (insertAll w xs.reverse).w = w ∧ (insertAll w xs.reverse).live = xs ∧
      (insertAll w xs.reverse).deadKeys = [] ∧ (insertAll w xs.reverse).deadRoles = [] by
    have hr := ((List.reverse_perm ids).map (role w)).symm.nodup ok
    simpa only [List.reverse_reverse] using aux ids.reverse hr
  intro xs
  induction xs with
  | nil => intro; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons i xs ih =>
    intro h
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨a,b,c,d⟩ := ih h.2
    have e : insertAll w (i::xs).reverse = step (insertAll w xs.reverse) (.add i) := by
      simp [insertAll, run, List.foldl_append]
    have allow : allowed (insertAll w xs.reverse) i = true := by
      simp [allowed, a, b, c, d, h.1]
    rw [e]
    simp only [step, enroll, allow, ite_true, a, b, c, d, and_self]

theorem enrollment_digest_invariant (w : World) (digest : Bytes → Bytes)
    {xs ys : List Nat} (p : xs.Perm ys) (ok : (xs.map (role w)).Nodup) :
    hot (insertAll w xs) = hot (insertAll w ys) ∧
    (hot (insertAll w xs)).map digest = (hot (insertAll w ys)).map digest := by
  have refine (ids : List Nat) (h : (ids.map (role w)).Nodup) :
      hot (insertAll w ids) = cold w ids := by
    have v : Valid (insertAll w ids) := valid_run (valid_start w) _
    obtain ⟨a,b,_⟩ := insert_shape w ids h
    rw [hot, cache_refines_rebuild v, a, b]
    exact (canonical_pool_perm_invariant _ id (List.reverse_perm ids)).2.2.1
  rw [refine xs ok, refine ys ((p.map _).nodup ok)]
  exact (canonical_pool_perm_invariant w digest p).2.2

/-- Reuse exact surviving slots after any accepted enrollment permutation.
The reference discards the removed role before computing a single stack. -/
theorem journal_cut_eq_fresh (w : World) {xs ys : List Nat} (p : xs.Perm ys)
    (ok : (xs.map (role w)).Nodup) (i : Nat) :
    hot (cut (insertAll w xs) i) = cold w (ys.filter (keep w i)) := by
  have v : Valid (insertAll w xs) := valid_run (valid_start w) _
  obtain ⟨a,b,_⟩ := insert_shape w xs ok
  have perm : (insertAll w xs).live.Perm ys := by rw [b]; exact (List.reverse_perm xs).trans p
  rw [hot_cut_eq_cold v i perm, a]

/-! A binary32 obstruction, in exact integer coordinates of unit one.
For these additions all operands and results are finite normal or zero.
The significand has 24 bits. No host floating arithmetic enters the proof. -/

def round24 (z : Int) : Int :=
  let u := 2 ^ (z.natAbs.log2 - 23)
  signed (decide (z < 0)) (evenQuot z.natAbs u * u)

def arrivalSum (xs : List Int) := xs.foldl (fun a x => round24 (a+x)) 0

def orderA : List Int := [16777216, 1, -16777216]
def orderB : List Int := [16777216, -16777216, 1]

theorem unsorted_fold_drift_countermodel :
    orderA.Perm orderB ∧ orderA.sum = 1 ∧ orderB.sum = 1 ∧
    arrivalSum orderA = 0 ∧ arrivalSum orderB = 1 ∧
    finish (arrivalSum orderA * 2^133) ≠ finish (arrivalSum orderB * 2^133) := by
  refine ⟨List.Perm.cons _ (List.Perm.swap _ _ _), ?_⟩
  decide +kernel

theorem premature_rounding_countermodel :
    roundCode 257 = 256 ∧ tick (roundCode 257) = 256 ∧
    finish (257+1) = some [1,1] ∧
    finish ((tick (roundCode 257) : Int)+1) = some [0,1] := by decide +kernel

/-! Closing a gate affects the manifest, but not the output lane. -/

theorem order_filter (ids : List Nat) (k : Nat → Bool) :
    order (ids.filter k) = (order ids).filter k := by
  have p := (order_perm (ids.filter k)).trans ((order_perm ids).filter k).symm
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b)
    (order_sorted _) ((order_sorted ids).sublist (List.filter_sublist)) p

theorem off_gate_output (w : World) (ids : List Nat) (k : Nat → Bool)
    (closed : ∀ i ∈ ids, k i = false → (fresh w i).delta = none) :
    output w.input (rebuild w (ids.filter k)) = output w.input (rebuild w ids) := by
  let values := fun xs : List Nat =>
    (xs.map fun i => (i, fresh w i)).filterMap fun r => r.2.delta
  have same (xs : List Nat) (h : ∀ i ∈ xs, i ∈ ids) : values (xs.filter k) = values xs := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have e := ih (fun j hj => h j (by simp [hj]))
      cases t : k i with
      | false =>
        simp only [values, List.filter_cons, t, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.filterMap_cons, closed i (h i (by simp)) t]
        exact e
      | true =>
        simp only [values, List.filter_cons, t, ↓reduceIte, List.map_cons, List.filterMap_cons]
        unfold values at e
        rw [e]
  unfold output rebuild
  rw [order_filter]
  exact congrArg (pool w.input.base) (same _ (fun _ => (order_perm ids).mem_iff.mp))

/-! End-to-end witnesses. Keys 9 and 90 share a role. -/

def demoOwner (i : Nat) : Owner i :=
  if i = 9 ∨ i = 90 then
    ⟨19, 1, 2, 3, 1, [⟨0,1,0,1⟩, ⟨1,0,5,2⟩, ⟨0,0,1,1⟩], by decide⟩
  else
    ⟨i+10, 2, 6, -2, -1, [⟨1,0,0,1⟩, ⟨0,0,3,-1⟩], by decide⟩

def demoPin (consent : Bool) := pin 7 11 3 2 consent false ⟨false, ⟨256, by decide⟩⟩
def demo : World := ⟨demoPin true, demoOwner⟩
def pair := insertAll demo [4,9]
def survivor := run pair [.drop 9, .add 90, .add 9]
def golden : Bytes :=
  [86,55,67,50, 7,11,6,1,4,0,0,1, 1, 4,14,3,1,10,2, 2,0,0,2,0,0,6,1, 1,4, 1,1]

theorem pair_order : order pair.live = [4,9] := by
  have p : pair.live.Perm [4,9] := List.Perm.swap 4 9 []
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b)
    (order_sorted _) (by decide) ((order_perm _).trans p)

theorem cofire_witness :
    (fresh demo 9).delta = some 39 ∧ (fresh demo 4).delta = some 2 ∧
    (fresh ⟨demoPin false, demoOwner⟩ 9).delta = some 27 ∧
    (hotRows pair).map Prod.fst = [4,9] ∧
    output demo.input (hotRows pair) = some [20,1] := by
  unfold hotRows
  rw [pair_order]
  decide +kernel

set_option maxRecDepth 4096 in
theorem publication_witness :
    survivor.live = [4] ∧ survivor.generation = 5 ∧
    publish survivor survivor = some golden ∧ cold demo [4] = some golden := by
  decide +kernel

theorem signed_zero_and_carry_witness :
    pool ⟨true, ⟨0, by decide⟩⟩ [] = some [0,128] ∧
    pool ⟨true, ⟨0, by decide⟩⟩ [3,-3] = some [0,0] ∧
    finish (-259) = some [2,129] ∧ finish 511 = some [128,1] ∧
    finish (511 * 2^252) = none ∧ finish (511 * 2^252 - 1) = some [127,127] := by
  decide +kernel

/-- A context rotates away and back, with a cut in between. Comparing
only the pin now accepts an obsolete two-column receipt. -/
def afterABA := run pair [.repin (demoPin false), .drop 9, .repin (demoPin true)]

set_option maxRecDepth 4096 in
theorem aba_countermodel :
    pair.w.input = afterABA.w.input ∧ pair.generation < afterABA.generation ∧
    hot pair ≠ hot afterABA ∧ hot afterABA = some golden ∧
    publish pair afterABA = none := by
  unfold hot hotRows
  rw [pair_order]
  decide +kernel

/-- A detached foreign scalar used as the side operand breaks slot reuse. -/
theorem foreign_activation_countermodel :
    (assemble (demoOwner 9) 3 (some 2) false).delta = some 39 ∧
    (assemble (demoOwner 9) 3 (some 0) false).delta = some 27 := by decide +kernel

#print axioms nearest_cell
#print axioms decode_window
#print axioms adjacent_ticks
#print axioms ticks_mono
#print axioms significand_window
#print axioms bf16_bracket
#print axioms bf16_distance_and_parity
#print axioms bf16_nearest
#print axioms half_ulp_exact
#print axioms single_rne
#print axioms exact_sum_perm
#print axioms pool_perm
#print axioms reachable_column_depends_only_on_owner_and_pin
#print axioms denied_commons_erased
#print axioms veto_no_delta
#print axioms nat_prefix_roundtrip
#print axioms order_perm
#print axioms order_sorted
#print axioms order_unique
#print axioms canonical_pool_perm_invariant
#print axioms same_survivors_same_bytes
#print axioms closed_rows_bypass
#print axioms valid_start
#print axioms valid_enroll
#print axioms valid_cut
#print axioms valid_rotate
#print axioms valid_step
#print axioms valid_run
#print axioms sticky_role_retry
#print axioms survivor_cache_kept
#print axioms cache_refines_rebuild
#print axioms hot_cut_eq_cold
#print axioms generation_run
#print axioms stamp_fence
#print axioms stale_read_rejected
#print axioms published_bytes_eq_cold_at_stamp
#print axioms published_delSHA_zero
#print axioms insert_shape
#print axioms enrollment_digest_invariant
#print axioms journal_cut_eq_fresh
#print axioms unsorted_fold_drift_countermodel
#print axioms premature_rounding_countermodel
#print axioms order_filter
#print axioms off_gate_output
#print axioms pair_order
#print axioms cofire_witness
#print axioms publication_witness
#print axioms signed_zero_and_carry_witness
#print axioms aba_countermodel
#print axioms foreign_activation_countermodel

end V7M02
