import Init

/- V4-M37. Deletion by conjunction, biased exact lift after arbitrary word trees,
   and the least set of named ranked rows needed under unrestricted deletion. -/
namespace Miner37

abbrev Mask := Nat → Bool
def meet (a b : Mask) : Mask := fun i => a i && b i

structure Row (α : Type) where
  dep : List Nat
  value : α
  deriving DecidableEq, Repr

def live (a : Mask) (x : Row α) : Bool := x.dep.all a
def cut (a : Mask) (xs : List (Row α)) := xs.filter (live a)

theorem live_meet (a b : Mask) (x : Row α) :
    live (meet a b) x = (live a x && live b x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [live, List.all_eq_true, meet, Bool.and_eq_true]
  exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩

theorem cut_twice (a b : Mask) (xs : List (Row α)) :
    cut b (cut a xs) = cut (meet a b) xs := by
  simp only [cut, List.filter_filter, show live (α := α) (meet a b) =
      (fun x => live a x && live b x) from funext (live_meet a b), Bool.and_comm]

inductive Expr where
  | lit (z : Int)
  | plus (x y : Expr)
  | gate (key : Nat) (x : Expr)

def eval (m : Mask) : Expr → Int
  | .lit z => z
  | .plus x y => eval m x + eval m y
  | .gate i x => if m i then eval m x else 0

def lo : Expr → Int
  | .lit z => z
  | .plus x y => lo x + lo y
  | .gate _ x => min 0 (lo x)

def hi : Expr → Int
  | .lit z => z
  | .plus x y => hi x + hi y
  | .gate _ x => max 0 (hi x)

theorem band (m : Mask) (x : Expr) : lo x ≤ eval m x ∧ eval m x ≤ hi x := by
  induction x with
  | lit z => simp [eval, lo, hi]
  | plus x y hx hy => simp only [lo, hi, eval]; omega
  | gate i x hx => simp only [lo, hi, eval]; split <;> omega

def emit (d : List Nat) : Expr → List (Row Int)
  | .lit z => [⟨d, z⟩]
  | .plus x y => emit d x ++ emit d y
  | .gate i x => emit (i :: d) x

def total : List (Row Int) → Int
  | [] => 0
  | x :: xs => x.value + total xs

theorem total_append (xs ys : List (Row Int)) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append, total, ih]; omega

theorem emit_exact (d : List Nat) (x : Expr) (m : Mask) :
    total (cut m (emit d x)) = if d.all m then eval m x else 0 := by
  induction x generalizing d with
  | lit z => cases h : d.all m <;> simp [cut, emit, live, h, total, eval]
  | plus x y hx hy =>
    rw [emit, cut, List.filter_append, total_append]
    change total (cut m (emit d x)) + total (cut m (emit d y)) = _
    rw [hx, hy, eval]
    split <;> simp
  | gate i x hx =>
    rw [emit, hx, List.all_cons, eval]
    cases m i <;> cases d.all m <;> rfl

abbrev Cell (w : Nat) := Row (BitVec w)
def pin (w : Nat) (x : Row Int) : Cell w := ⟨x.dep, BitVec.ofInt w x.value⟩
def bank (w : Nat) (x : Expr) (a : Mask) :=
  (cut a (emit [] x)).map (pin w)

theorem reuse (w : Nat) (x : Expr) (a b : Mask) :
    cut b (bank w x a) = bank w x (meet a b) := by
  unfold bank
  rw [← cut_twice, cut, List.filter_map]
  rfl

inductive Tree (w : Nat) where
  | empty
  | leaf (x : Cell w)
  | fork (a b : Tree w)

def leaves : Tree w → List (Cell w)
  | .empty => []
  | .leaf x => [x]
  | .fork a b => leaves a ++ leaves b

def run : Tree w → BitVec w
  | .empty => 0
  | .leaf x => x.value
  | .fork a b => run a + run b

def reduce : List (Cell w) → BitVec w
  | [] => 0
  | x :: xs => x.value + reduce xs

theorem reduce_append (xs ys : List (Cell w)) :
    reduce (xs ++ ys) = reduce xs + reduce ys := by
  induction xs with
  | nil => simp [reduce]
  | cons x xs ih => rw [List.cons_append, reduce, ih, reduce, BitVec.add_assoc]

theorem tree_fold (t : Tree w) : run t = reduce (leaves t) := by
  induction t with
  | empty => rfl
  | leaf x => simp [run, leaves, reduce]
  | fork a b ha hb => rw [run, ha, hb, leaves, reduce_append]

theorem reduce_perm {xs ys : List (Cell w)} (p : xs.Perm ys) :
    reduce xs = reduce ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [reduce, reduce, ih]
  | swap x y xs =>
    simp only [reduce]
    rw [← BitVec.add_assoc, BitVec.add_comm y.value x.value, BitVec.add_assoc]
  | trans _ _ h g => exact h.trans g

theorem reduce_pinned (w : Nat) (xs : List (Row Int)) :
    reduce (xs.map (pin w)) = BitVec.ofInt w (total xs) := by
  induction xs with
  | nil => simp [reduce, total]
  | cons x xs ih =>
    rw [List.map_cons, reduce, ih, total, BitVec.ofInt_add]
    rfl

def modulus (w : Nat) : Int := ↑(2 ^ w : Nat)
def liftWord (L : Int) (r : BitVec w) : Int :=
  L + ↑(r + BitVec.ofInt w (-L)).toNat

theorem lift_exact {L z : Int} (h₀ : L ≤ z) (h₁ : z - L < modulus w) :
    liftWord L (BitVec.ofInt w z) = z := by
  unfold liftWord
  unfold modulus at h₁
  rw [← BitVec.ofInt_add, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega),
      Int.toNat_of_nonneg (by omega)]
  omega

-- Little-endian, bias 32768. Every byte pair has one exact signed value.
abbrev Wire := BitVec 8 × BitVec 8
def pack (z : Int) : Wire :=
  let u := (z + 32768).toNat
  (BitVec.ofNat 8 u, BitVec.ofNat 8 (u / 256))
def unpack (b : Wire) : Int := ↑b.1.toNat + 256 * (b.2.toNat : Int) - 32768
def sign (z : Int) : Int := if z < 0 then -1 else if z = 0 then 0 else 1

theorem roundtrip {z : Int} (h₀ : -32768 ≤ z) (h₁ : z < 32768) :
    unpack (pack z) = z := by
  simp only [unpack, pack, BitVec.toNat_ofNat, show 2^8 = (256 : Nat) by decide]
  omega

def Fits (w : Nat) (x : Expr) : Prop :=
  hi x - lo x < modulus w ∧ -32768 ≤ lo x ∧ hi x < 32768

def atBase (L : Int) (t : Tree w) : Wire := pack (liftWord L (run t))
def machine (x : Expr) (t : Tree w) : Wire := atBase (lo x) t
def cold (x : Expr) (m : Mask) : Wire := pack (eval m x)

theorem wire_with_bounds {x : Expr} {a b : Mask} {t : Tree w}
    {L U : Int} (bounds : ∀ m, L ≤ eval m x ∧ eval m x ≤ U)
    (ok : U - L < modulus w ∧ -32768 ≤ L ∧ U < 32768)
    (cover : (leaves t).Perm (cut b (bank w x a))) :
    cut b (bank w x a) = bank w x (meet a b) ∧
    atBase L t = cold x (meet a b) ∧
    unpack (atBase L t) = eval (meet a b) x ∧
    sign (unpack (atBase L t)) = sign (eval (meet a b) x) := by
  have same := reuse w x a b
  rw [same] at cover
  have r := (tree_fold t).trans (reduce_perm cover)
  simp only [bank, reduce_pinned, emit_exact, List.all_nil, ↓reduceIte] at r
  obtain ⟨h, j, k⟩ := ok
  obtain ⟨u, v⟩ := bounds (meet a b)
  have e : atBase L t = pack (eval (meet a b) x) := by
    rw [atBase, r, lift_exact u (by omega)]
  have d := roundtrip (z := eval (meet a b) x) (by omega) (by omega)
  exact ⟨same, e, by rw [e, d], by rw [e, d]⟩

theorem wire_restrict_refines {x : Expr} {a b : Mask} {t : Tree w}
    (ok : Fits w x) (cover : (leaves t).Perm (cut b (bank w x a))) :
    cut b (bank w x a) = bank w x (meet a b) ∧
    machine x t = cold x (meet a b) ∧
    unpack (machine x t) = eval (meet a b) x ∧
    sign (unpack (machine x t)) = sign (eval (meet a b) x) := by
  exact wire_with_bounds (fun m => band m x) ok cover

theorem certified_unit {x : Expr} {a b : Mask} {t : Tree w}
    (ok : Fits w x) (cover : (leaves t).Perm (cut b (bank w x a)))
    (positive : 1 ≤ lo x) :
    1 ≤ unpack (machine x t) ∧ sign (unpack (machine x t)) = 1 := by
  rw [(wire_restrict_refines ok cover).2.2.1]
  have h := (band (meet a b) x).1
  unfold sign
  constructor
  · omega
  · split
    · omega
    · split <;> omega

theorem periodic (w : Nat) (z : Int) :
    BitVec.ofInt w (z + modulus w) = BitVec.ofInt w z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  simpa only [modulus, Int.mul_one] using
    congrArg Int.toNat (Int.add_mul_emod_self_left z (modulus w) 1)

-- The decoder gets only the residue and fixed interval, with no live mask.
theorem exact_window_iff (w : Nat) (L U : Int) :
    (∃ f : BitVec w → Int, ∀ z : Int, L ≤ z → z ≤ U → f (BitVec.ofInt w z) = z) ↔
    U - L < modulus w := by
  constructor
  · rintro ⟨f, good⟩
    have hp : 0 < modulus w := Int.natCast_pos.mpr (Nat.two_pow_pos w)
    apply Decidable.byContradiction
    intro h
    have a := good L (by omega) (by omega)
    have b := good (L + modulus w) (by omega) (by omega)
    rw [periodic] at b
    omega
  · intro h
    exact ⟨liftWord L, fun _ a b => lift_exact a (by omega)⟩

theorem sign_window_iff (w : Nat) (L U : Int) :
    (∃ f : BitVec w → Int, ∀ z : Int, L ≤ z → z ≤ U → f (BitVec.ofInt w z) = sign z) ↔
    U - L < modulus w ∨ 0 < L ∨ U < 0 := by
  constructor
  · rintro ⟨f, good⟩
    have hp : 0 < modulus w := Int.natCast_pos.mpr (Nat.two_pow_pos w)
    apply Decidable.byContradiction
    intro h
    let q := max L (-modulus w)
    have a := good q (by unfold q; omega) (by unfold q; omega)
    have b := good (q + modulus w) (by unfold q; omega) (by unfold q; omega)
    rw [periodic] at b
    have bad := a.symm.trans b
    unfold sign q at bad
    split at bad <;> split at bad <;> try omega
    all_goals repeat first | omega | split at bad
  · rintro (h | h | h)
    · obtain ⟨f, hf⟩ := (exact_window_iff w L U).mpr h
      exact ⟨fun r => sign (f r), fun z a b => congrArg sign (hf z a b)⟩
    · refine ⟨fun _ => 1, ?_⟩
      intro z a _
      simp [sign, show ¬ z < 0 by omega, show z ≠ 0 by omega]
    · refine ⟨fun _ => -1, ?_⟩
      intro z _ b
      simp [sign, show z < 0 by omega]

-- Ties to even on a two-unit grid. The single rounded quotient loses trits.
def halfEven (z : Int) : Int :=
  let q := z / 2
  if z % 2 = 0 ∨ q % 2 = 0 then q else q + 1

theorem rounded_collision :
    halfEven (-1) = 0 ∧ halfEven 0 = 0 ∧ halfEven 1 = 0 ∧
    ¬ ∃ f : Int → Int, ∀ z : Int, -1 ≤ z → z ≤ 1 → f (halfEven z) = sign z := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨f, h⟩
  have a := h (-1) (by decide) (by decide)
  have b := h 1 (by decide) (by decide)
  rw [show halfEven (-1) = 0 by decide, show sign (-1) = -1 by decide] at a
  rw [show halfEven 1 = 0 by decide, show sign 1 = 1 by decide] at b
  omega

-- Immutable precedence (including all tie breaks), arbitrary positive supports.
-- A candidate's value is its unique name. The list order encodes rank.
abbrev Candidate := Row Nat
abbrev Ranked := List Candidate
def alone (x : Candidate) : Mask := fun i => x.dep.contains i
def top (k : Nat) (m : Mask) (xs : Ranked) := (cut m xs).take k
def keep (k : Nat) (pre : Ranked) (x : Candidate) : Bool :=
  decide ((cut (alone x) pre).length < k)

def prune (k : Nat) (pre : Ranked) : Ranked → Ranked
  | [] => []
  | x :: xs =>
    let tail := prune k (pre ++ [x]) xs
    if keep k pre x then x :: tail else tail

theorem alone_live (x : Candidate) : live (alone x) x = true := by
  exact List.all_eq_true.mpr fun _ hi => List.contains_iff_mem.mpr hi

theorem keep_stable {m : Mask} {x : Candidate} (hx : live m x = true)
    (pre : Ranked) : cut (alone x) (cut m pre) = cut (alone x) pre := by
  rw [cut_twice]
  have e : meet m (alone x) = alone x := by
    funext i
    unfold meet
    cases ha : alone x i with
    | false => simp
    | true =>
      have mem : i ∈ x.dep := List.contains_iff_mem.mp ha
      have h := List.all_eq_true.mp hx i mem
      simp [h]
  rw [e]

theorem cut_append (m : Mask) (xs ys : List (Row α)) :
    cut m (xs ++ ys) = cut m xs ++ cut m ys := List.filter_append _ _

theorem prune_commutes (k : Nat) (m : Mask) (pre xs : Ranked) :
    cut m (prune k pre xs) = prune k (cut m pre) (cut m xs) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    have step := ih (pre ++ [x])
    rw [cut_append] at step
    cases e : live m x with
    | false =>
      have h : cut m (x :: xs) = cut m xs := by simp [cut, e]
      have z : cut m [x] = [] := by simp [cut, e]
      rw [z, List.append_nil] at step
      rw [h, prune]
      cases keep k pre x <;> simp [cut, e] at step ⊢ <;> exact step
    | true =>
      have h : cut m (x :: xs) = x :: cut m xs := by simp [cut, e]
      have z : cut m [x] = [x] := by simp [cut, e]
      have j : keep k (cut m pre) x = keep k pre x := by
        rw [keep, keep, keep_stable e]
      rw [z] at step
      rw [h, prune, prune, j]
      cases keep k pre x <;> simp [cut, e] at step ⊢ <;> exact step

theorem prune_top (k : Nat) (m : Mask) (pre xs : Ranked) :
    top k m (pre ++ prune k pre xs) = top k m (pre ++ xs) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    have step := ih (pre ++ [x])
    simp only [List.append_assoc, List.singleton_append] at step
    rw [prune]
    by_cases h : keep k pre x = true
    · simp only [h, ↓reduceIte]
      exact step
    · simp only [h]
      cases e : live m x with
      | false =>
        simpa only [top, cut, List.filter_append, List.filter_cons, e, Bool.false_eq_true,
          ↓reduceIte] using step
      | true =>
        have short : k ≤ (cut (alone x) pre).length := by
          unfold keep at h
          simp at h
          exact h
        rw [← keep_stable e pre] at short
        have enough := Nat.le_trans short (List.length_filter_le (live (alone x)) (cut m pre))
        rw [top, top, cut_append, cut_append, List.take_append_of_le_length enough,
          List.take_append_of_le_length enough]

theorem top_restrict (k : Nat) (m : Mask) (xs : Ranked) :
    top k m (prune k [] xs) = top k m xs := prune_top k m [] xs

theorem kept_reachable (k : Nat) (pre xs : Ranked) (x : Candidate)
    (h : x ∈ prune k pre xs) : x ∈ top k (alone x) (pre ++ xs) := by
  induction xs generalizing pre with
  | nil => simp [prune] at h
  | cons y ys ih =>
    have step : x ∈ prune k (pre ++ [y]) ys → x ∈ top k (alone x) (pre ++ y :: ys) := by
      intro mem
      simpa only [List.append_assoc, List.singleton_append] using ih (pre ++ [y]) mem
    rw [prune] at h
    split at h
    next hkeep =>
      rcases List.mem_cons.mp h with eq | mem
      · subst y
        have a : (cut (alone x) pre).length < k := of_decide_eq_true hkeep
        obtain ⟨n, hn⟩ : ∃ n, k - (cut (alone x) pre).length = n + 1 :=
          ⟨k - (cut (alone x) pre).length - 1, by omega⟩
        rw [top, cut_append, List.take_append, hn]
        exact List.mem_append_right _ (by simp [cut, alone_live])
      · exact step mem
    next => exact step h

theorem least_named_cache (k : Nat) (xs cache : Ranked)
    (correct : ∀ m, top k m cache = top k m xs) :
    ∀ x ∈ prune k [] xs, x ∈ cache := by
  intro x h
  have g : x ∈ top k (alone x) xs := kept_reachable k [] xs x h
  rw [← correct] at g
  exact (List.mem_filter.mp (List.mem_of_mem_take g)).1

-- Cutover publishes an immutable tuple. The epoch is a sideband stamp.
structure Payload (w : Nat) where
  cells : List (Cell w)
  wire : Wire
  ranked : Ranked
  answer : Ranked

def build (w k : Nat) (x : Expr) (xs : Ranked) (m : Mask) : Payload w :=
  ⟨bank w x m, cold x m, prune k [] (cut m xs), top k m xs⟩

def update (k : Nat) (x : Expr) (old : Payload w) (b : Mask) (t : Tree w) : Payload w :=
  let ranks := cut b old.ranked
  ⟨cut b old.cells, machine x t, ranks, ranks.take k⟩

theorem payload_exact {x : Expr} {a b : Mask} {t : Tree w} (k : Nat) (xs : Ranked)
    (ok : Fits w x) (cover : (leaves t).Perm (cut b (bank w x a))) :
    update k x (build w k x xs a) b t = build w k x xs (meet a b) := by
  obtain ⟨c, e, _⟩ := wire_restrict_refines ok cover
  have p : cut b (prune k [] (cut a xs)) = prune k [] (cut (meet a b) xs) := by
    rw [prune_commutes, cut_twice]
    rfl
  have t₀ : (cut b (prune k [] (cut a xs))).take k = top k (meet a b) xs := by
    change top k b (prune k [] (cut a xs)) = _
    rw [top_restrict, top, cut_twice]
    rfl
  rw [p] at t₀
  simp only [update, build, c, e, t₀, p]

-- Prepared and published payloads have the same type. Epochs never repeat.
-- 'release' models a single atomic compare-and-emit, not a split check/use.
def commit (base : Nat) (current : Nat × α) (next : α) :=
  if base = current.1 then (base + 1, next) else current
def release (ticket : Nat × α) (current : Nat × α) : Option α :=
  if ticket.1 = current.1 then some ticket.2 else none

theorem one_cut {x : Expr} {a b : Mask} {t : Tree w} (k n : Nat) (xs : Ranked)
    (ok : Fits w x) (cover : (leaves t).Perm (cut b (bank w x a))) :
    let old := (n, build w k x xs a)
    let now := commit n old (update k x old.2 b t)
    now = (n + 1, build w k x xs (meet a b)) ∧ release old now = none ∧
      ∀ rival, commit n now rival = now := by
  simp [release, commit, payload_exact k xs ok cover]

-- In particular, an old top two list can survive in part and still be stale.
theorem stale_runner_up :
    let a : Candidate := ⟨[0], 7⟩
    let b : Candidate := ⟨[1], 8⟩
    let c : Candidate := ⟨[2], 9⟩
    let m : Mask := fun i => decide (i ≠ 1)
    cut m [a,b] = [a] ∧ top 2 m [a,b,c] = [a,c] ∧
      prune 2 [] [a,b,c] = [a,b,c] := by decide

def zig : Expr := .plus (.lit 1) (.gate 0 (.plus (.lit 255) (.gate 1
    (.plus (.lit (-255)) (.gate 2 (.plus (.lit 255) (.gate 3 (.lit (-255)))))))))

theorem zig_example : lo zig = 1 ∧ hi zig = 256 ∧ Fits 8 zig ∧
    eval (fun _ => true) zig = 1 ∧ eval (fun i => decide (i ≠ 1)) zig = 256 ∧
    pack 1 = (1, 128) ∧ pack 256 = (0, 129) := by
  unfold Fits
  decide

-- Scout port, positive owner. Three opposite peers, variants (2,2,3).
def port : Expr :=
  .plus (.lit 5) (.plus (.gate 0 (.lit 1)) (.plus (.gate 1 (.lit 1))
    (.plus (.gate 2 (.lit 2)) (.plus (.gate 0 (.gate 1 (.lit (-4))))
      (.plus (.gate 0 (.gate 2 (.lit (-2)))) (.gate 1 (.gate 2 (.lit (-2)))))))))

theorem port_band (m : Mask) : 1 ≤ eval m port ∧ eval m port ≤ 7 := by
  simp only [port, eval]
  cases m 0 <;> cases m 1 <;> cases m 2 <;> decide

theorem three_bits_suffice {a b : Mask} {t : Tree 3}
    (cover : (leaves t).Perm (cut b (bank 3 port a))) :
    atBase 1 t = cold port (meet a b) ∧ 1 ≤ unpack (atBase 1 t) := by
  have h := wire_with_bounds port_band (by decide) cover
  exact ⟨h.2.1, by rw [h.2.2.1]; exact (port_band _).1⟩

theorem two_bits_fail :
    ¬ ∃ f : BitVec 2 → Int, ∀ m, f (BitVec.ofInt 2 (eval m port)) = eval m port := by
  rintro ⟨f, good⟩
  have a := good (fun _ => true)
  have b := good (fun _ => false)
  rw [show eval (fun _ => true) port = 1 by decide] at a
  rw [show eval (fun _ => false) port = 5 by decide,
      show BitVec.ofInt 2 5 = BitVec.ofInt 2 1 by decide] at b
  omega

-- Separate noncommutative lane. None is an empty product, rendered as I.
structure Mat where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

def mul (p : Nat) (x y : Mat) : Mat :=
  ⟨(x.a*y.a + x.b*y.c) % p, (x.a*y.b + x.b*y.d) % p,
   (x.c*y.a + x.d*y.c) % p, (x.c*y.b + x.d*y.d) % p⟩

theorem dot_assoc (p a b c d e f g h : Nat) :
    ((a*c + b*e) % p * g + (a*d + b*f) % p * h) % p =
    (a * ((c*g + d*h) % p) + b * ((e*g + f*h) % p)) % p := by
  rw [Nat.add_mod, Nat.mod_mul_mod, Nat.mod_mul_mod, ← Nat.add_mod,
      Nat.add_mod (a * ((c*g + d*h) % p)), Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.add_mod]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  ac_rfl

theorem mul_assoc (p : Nat) (x y z : Mat) :
    mul p (mul p x y) z = mul p x (mul p y z) := by
  simp only [mul, dot_assoc]

def combine (p : Nat) : Option Mat → Option Mat → Option Mat
  | none, y => y
  | x, none => x
  | some x, some y => some (mul p x y)

theorem combine_assoc (p : Nat) (x y z : Option Mat) :
    combine p (combine p x y) z = combine p x (combine p y z) := by
  cases x <;> cases y <;> cases z <;> simp [combine, mul_assoc]

inductive Plan where
  | empty
  | step (r : Row Mat)
  | fork (x y : Plan)

def sequence : Plan → List (Row Mat)
  | .empty => []
  | .step r => [r]
  | .fork x y => sequence x ++ sequence y

def contract (p : Nat) : Plan → Option Mat
  | .empty => none
  | .step r => some r.value
  | .fork x y => combine p (contract p x) (contract p y)

def serial (p : Nat) : List (Row Mat) → Option Mat
  | [] => none
  | r :: xs => combine p (some r.value) (serial p xs)

theorem serial_append (p : Nat) (xs ys : List (Row Mat)) :
    serial p (xs ++ ys) = combine p (serial p xs) (serial p ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, serial, ih, serial, combine_assoc]

theorem ordered_fold (p : Nat) (t : Plan) : contract p t = serial p (sequence t) := by
  induction t with
  | empty => rfl
  | step r => rfl
  | fork x y hx hy => rw [contract, hx, hy, sequence, serial_append]

theorem ordered_restrict (p : Nat) (xs : List (Row Mat)) (a b : Mask) (t : Plan)
    (order : sequence t = cut b (cut a xs)) :
    contract p t = serial p (cut (meet a b) xs) := by
  rw [ordered_fold, order, cut_twice]

theorem dot_width {a b c d : Nat} (ha : a ≤ 65520) (hb : b ≤ 65520)
    (hc : c ≤ 65520) (hd : d ≤ 65520) :
    a*b + c*d < 2^33 := by
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul ha hb)
    (Nat.mul_le_mul hc hd)) (by decide)

theorem matrix_witness :
    let x : Mat := ⟨2,1,1,0⟩
    let y : Mat := ⟨3,65520,1,0⟩
    mul 65521 x y = ⟨7,65519,3,65520⟩ ∧ mul 65521 y x = ⟨5,3,2,1⟩ ∧
    2^32 ≤ 65520*65520 + 65520*65520 ∧
    ((65520*65520 + 65520*65520) % 2^32) % 65521 = 65298 ∧
    (65520*65520 + 65520*65520) % 65521 = 2 := by decide

end Miner37
