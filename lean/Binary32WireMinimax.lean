import Init

/- V3-A05. Binary32 in units of 2^(-149).
   The Wire and Cyclic namespaces below adapt W11-A75-R2 countermodel.lean
   (lines 210-342,417-466,468-550). Rounding follows Maxwell's magnitude layout.
   [PROVED-LEAN] The claims of this file are its checked theorem statements. -/
namespace Binary32
set_option exponentiation.threshold 512
set_option maxHeartbeats 800000

abbrev B : Nat := 2^23
def M : Nat := (2^24-1)*2^253
theorem M_pos : 0 < M := by decide

structure Binary32Word where
  sign : Bool
  exp : Fin 256
  frac : Fin B
  deriving DecidableEq

def zero (b : Bool) : Binary32Word := ⟨b, 0, 0⟩
def inf (b : Bool) : Binary32Word := ⟨b, 255, 0⟩
def qNaN : Binary32Word := ⟨false, 255, ⟨2^22, by decide⟩⟩
def maxWord (b : Bool) : Binary32Word := ⟨b, 254, ⟨B-1, by decide⟩⟩
def finite (w : Binary32Word) := w.exp.val < 255
def signed (b : Bool) (x : Nat) : Int := if b then -(x:Int) else x
def magnitude (w : Binary32Word) : Nat :=
  if w.exp.val = 0 then w.frac.val else (B+w.frac.val)*2^(w.exp.val-1)
def value (w : Binary32Word) : Int := signed w.sign (magnitude w)
def negZero (w : Binary32Word) := decide (w = zero true)

theorem signed_add (b : Bool) (x y : Nat) :
    signed b (x+y) = signed b x + signed b y := by
  cases b <;> simp [signed, Int.neg_add]

theorem signed_flip (b : Bool) (x : Nat) : signed (!b) x = -signed b x := by
  cases b <;> simp [signed]

theorem max_value (b : Bool) : value (maxWord b) = signed b M := by
  cases b <;> decide

theorem lattice_bound (w : Binary32Word) (hw : finite w) : (value w).natAbs ≤ M := by
  have a : (value w).natAbs = magnitude w := by unfold value signed; split <;> simp
  rw [a]
  unfold magnitude
  split
  · exact Nat.le_trans (Nat.le_of_lt w.frac.isLt) (by decide : B ≤ M)
  · unfold finite at hw
    exact Nat.mul_le_mul (show B + w.frac.val ≤ 2^24-1 by have := w.frac.isLt; unfold B at *; omega)
      (Nat.pow_le_pow_right (by decide) (show w.exp.val-1 ≤ 253 by omega))

def near (a d : Nat) : Nat :=
  if d < 2*(a%d) ∨ (d = 2*(a%d) ∧ a/d%2 = 1) then a/d+1 else a/d
def shift (a : Nat) := min (a.log2-23) 253
def rmag (a : Nat) := min (255*B) (shift a * B + near a (2^shift a))
def fields (b : Bool) (u : Nat) (h : u ≤ 255*B) : Binary32Word :=
  ⟨b, ⟨u/B, by unfold B at *; omega⟩, ⟨u%B, Nat.mod_lt _ (by decide)⟩⟩
def roundToBinary32RNE (z : Int) (allNeg : Bool) : Binary32Word :=
  fields (decide (z < 0 ∨ (z = 0 ∧ allNeg = true))) (rmag z.natAbs) (Nat.min_le_left _ _)
def rawMag (w : Binary32Word) := w.exp.val * B + w.frac.val

theorem round_fields (z : Int) (nz : Bool) :
    rawMag (roundToBinary32RNE z nz) = rmag z.natAbs := by
  unfold rawMag roundToBinary32RNE fields
  dsimp
  rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

theorem rne_gradual {a : Nat} (h : a < 2*B) : rmag a = a := by
  have hl : a.log2 ≤ 23 := by
    by_cases e : a = 0
    · subst a; decide
    apply Nat.le_of_not_gt
    intro he
    have u := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 24 ≤ a.log2 by omega)) (Nat.log2_self_le e)
    exact Nat.not_le_of_lt h u
  have hs : shift a = 0 := by unfold shift; omega
  simp [rmag, hs, near, Nat.mod_one, Nat.min_eq_right (show a ≤ 255*B by unfold B at *; omega)]

theorem rne_interval {a s q r : Nat} (hs : s ≤ 253) (lo : B ≤ q) (hi : q < 2*B)
    (hr : r < 2^s) (ha : a = q*2^s + r) :
    rmag a = s*B + q + (if 2^s < 2*r ∨ (2^s = 2*r ∧ q%2 = 1) then 1 else 0) := by
  have bot : 2^(23+s) ≤ a := by
    rw [Nat.pow_add]; exact Nat.le_trans (Nat.mul_le_mul_right _ lo) (by omega)
  have top : a < 2^(24+s) := by
    rw [Nat.pow_add]
    have h := Nat.mul_le_mul_right (2^s) (show q+1 ≤ 2^24 from hi)
    rw [Nat.succ_mul] at h
    omega
  have nz : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) bot)
  have hl := (Nat.le_log2 nz).2 bot
  have hu : a.log2 < 24+s := Nat.lt_of_not_ge fun h =>
    Nat.not_le_of_lt top (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) (Nat.log2_self_le nz))
  have sh : shift a = s := by unfold shift; omega
  have div : a/2^s = q := by
    rw [ha, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hr, Nat.zero_add]
  have rem : a%2^s = r := by rw [ha, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  unfold rmag near
  rw [sh, div, rem]
  have cap : s*B + (q+1) ≤ 255*B := by
    clear bot top hl hu div rem sh ha nz hr lo
    unfold B at *
    omega
  split
  · rw [Nat.min_eq_right cap, Nat.add_assoc]
  · rw [Nat.min_eq_right (Nat.le_trans (Nat.le_succ (s*B+q)) cap), Nat.add_zero]

theorem rne_overflow {a : Nat} (h : 2^277 ≤ a) : rmag a = 255*B := by
  have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h)
  have hl := (Nat.le_log2 nz).2 h
  have e : shift a = 253 := by clear h nz; unfold shift; omega
  have q : 2*B ≤ a/2^253 := (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_trans (by decide : 2*B*2^253 ≤ 2^277) h)
  apply Nat.min_eq_left
  rw [e]
  clear h nz hl e
  generalize 2^253 = d at q ⊢
  unfold near
  split <;> unfold B at * <;> omega

theorem rne_zero (z : Int) (nz : Bool) :
    rawMag (roundToBinary32RNE z nz) = 0 ↔ z = 0 := by
  rw [round_fields]
  by_cases h : z.natAbs < 2*B
  · rw [rne_gradual h]; omega
  have ne : z ≠ 0 := by intro e; subst z; exact h (by decide)
  have l := (Nat.le_log2 (show z.natAbs ≠ 0 by omega)).2
    (show 2^24 ≤ z.natAbs from Nat.le_of_not_gt h)
  have hs : 0 < shift z.natAbs := by unfold shift; omega
  have hp := Nat.mul_pos hs (show 0 < B by decide)
  unfold rmag
  have : 0 < 255*B := by decide
  omega

theorem rne_sign (b : Bool) (x : Nat) (hx : 0 < x) (nz : Bool) :
    (roundToBinary32RNE (signed b x) nz).sign = b := by
  change decide (signed b x < 0 ∨ (signed b x = 0 ∧ nz = true)) = b
  cases b <;> simp [signed] <;> omega

theorem rne_signed_zero (nz : Bool) : roundToBinary32RNE 0 nz = zero nz := by
  cases nz <;> decide

namespace Wire
/- A common neutral period for every residue. X is the alphabet of short
   signed partials. P and N append opposite extremes. A certificate for
   short, legal tests replaces a universal assumption of cancellativity. -/
def rep {S : Type} (f : S → S) : Nat → S → S
  | 0, x => x
  | n+1, x => f (rep f n x)

theorem rep_add {S : Type} (f : S → S) (i j : Nat) (x : S) :
    rep f (i+j) x = rep f j (rep f i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

theorem commute_iter {S : Type} {f g : S → S} (c : ∀ x, g (f x) = f (g x))
    (k : Nat) (x : S) : g (rep f k x) = rep f k (g x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,rep,c,ih]

theorem undo_iter {S : Type} {p d : S → S} (c : ∀ x, d (p x) = p (d x))
    {x : S} (h : d (p x) = x) (n k : Nat) :
    rep d k (rep p (n+k) x) = rep p n x := by
  have base (m : Nat) : d (p (rep p m x)) = rep p m x := by
    induction m with
    | zero => exact h
    | succ m ih => rw [rep,c,ih]
  induction k with
  | zero => rfl
  | succ k ih =>
    change d (rep d k (p (rep p (n+k) x))) = _
    rw [commute_iter (f := d) (g := d) (fun _ => rfl),base,ih]

abbrev Small (m : Nat) := Bool × Fin 12000 × Fin m
abbrev Labels (m : Nat) := Small m × Fin 3
def index {m : Nat} (x : Labels m) : Nat := 3*x.1.2.1.val+x.2.val

structure Tests (S : Type) (m : Nat) where
  turn : Bool → S → S
  pair : S → S
  cancel : Bool → S → S
  -- cancel b appends the opposite extreme and one more neutral pair
  comm : ∀ b x, cancel b (turn b x) = turn b (cancel b x)
  twice : ∀ b x, cancel b (turn b x) = pair (pair x)
  short : Small m → S
  back : Small m → S → S
  neutral : S → Prop
  reset : ∀ x (i : Nat), i ≤ 1 → neutral (back x (rep pair i (short x)))
  swap : ∀ x a, back x (pair a) = pair (back x a)
  residue : Bool → Fin m → S → S
  move : ∀ b r a, residue b r (pair a) = pair (residue b r a)
  -- Short sums can be separated by appending the negative of either.
  smallTest : ∀ x y (i j : Fin 3),
    rep pair i.val (short x) = rep pair j.val (short y) → x = y
  -- Only sign and zero-side tests, on representatives of legal length.
  signs : ∀ a, neutral a → ∀ b c r s (i j : Nat), i < 36000 → j < 36000 →
    rep (turn b) i (residue b r a) = rep (turn c) j (residue c s a) → b = c
  atZero : ∀ a, neutral a → ∀ b r s (j : Nat), j < 36000 →
    residue b r a = rep (turn b) j (residue b s a) → j = 0 ∧ r = s

variable {S : Type} {m : Nat} (t : Tests S m)

theorem pump {x : Small m} {i j : Fin 3} (lt : i.val < j.val)
    (eq : rep t.pair i.val (t.short x) = rep t.pair j.val (t.short x)) :
    ∃ a, t.neutral a ∧ t.pair (t.pair a) = a := by
  let a := t.back x (rep t.pair i.val (t.short x))
  refine ⟨a,t.reset x i.val (by omega),?_⟩
  have one : j.val = i.val + 1 ∨ j.val = i.val + 2 := by omega
  dsimp [a]
  rcases one with h|h
  · rw [h,rep] at eq
    have e := congrArg (t.back x) eq
    rw [t.swap] at e
    rw [← e,← e]
  · rw [h,rep,rep] at eq
    have e := congrArg (t.back x) eq
    rw [t.swap,t.swap] at e
    exact e.symm

theorem from_zero {a : S} (ha : t.neutral a) (st : t.pair (t.pair a) = a)
    (b : Bool) (r s : Fin m) (i j : Nat) (le : i ≤ j) (hj : j < 36000)
    (eq : rep (t.turn b) i (t.residue b r a) = rep (t.turn b) j (t.residue b s a)) :
    i = j ∧ r = s := by
  have fix (z : Fin m) :
      t.cancel b (t.turn b (t.residue b z a)) = t.residue b z a := by
    rw [t.twice,← t.move,← t.move,st]
  have k := congrArg (rep (t.cancel b) i) eq
  have left := undo_iter (t.comm b) (fix r) 0 i
  rw [Nat.zero_add] at left
  have right := undo_iter (t.comm b) (fix s) (j-i) i
  rw [Nat.sub_add_cancel le] at right
  rw [left,right] at k
  have z := t.atZero a ha b r s (j-i) (by omega) k
  exact ⟨by omega,z.2⟩

include t in
theorem many_states : ∃ enc : Labels m → S, ∀ x y, enc x = enc y → x = y := by
  by_cases cyc : ∃ a, t.neutral a ∧ t.pair (t.pair a) = a
  · obtain ⟨a,ha,st⟩ := cyc
    refine ⟨fun x => rep (t.turn x.1.1) (index x) (t.residue x.1.1 x.1.2.2 a),?_⟩
    rintro ⟨⟨b,k,r⟩,u⟩ ⟨⟨c,l,s⟩,v⟩ eq
    simp only [index] at eq
    have hi : 3*k.val+u.val < 36000 := by omega
    have hj : 3*l.val+v.val < 36000 := by omega
    have bc := t.signs _ ha _ _ _ _ _ _ hi hj eq
    subst c
    have same : 3*k.val+u.val = 3*l.val+v.val ∧ r = s := by
      rcases Nat.le_total (3*k.val+u.val) (3*l.val+v.val) with h|h
      · exact from_zero t ha st b r s _ _ h hj eq
      · obtain ⟨f,g⟩ := from_zero t ha st b s r _ _ h hi eq.symm
        exact ⟨f.symm,g.symm⟩
    have kl : k = l := Fin.ext (by omega)
    have uv : u = v := Fin.ext (by omega)
    rw [kl,uv,same.2]
  · refine ⟨fun x => rep t.pair x.2.val (t.short x.1),?_⟩
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    have e := t.smallTest x y i j eq
    subst y
    by_cases h : i.val = j.val
    · rw [Fin.ext h]
    · rcases Nat.lt_or_gt_of_ne h with a|a
      · exact False.elim (cyc (pump t a eq))
      · exact False.elim (cyc (pump t a eq.symm))

-- Numeric bounds are checked by closed arithmetic, separate from small indices.
set_option exponentiation.threshold 512 in
theorem bills :
    2^293 < 72000*((2^24-1)*2^253) ∧
    2*65536*((2^24-1)*2^253)+5 ≤ 2^294 ∧
    2^292 < 2*(32768-12)*((2^24-1)*2^253)-1 ∧
    2*32768*((2^24-1)*2^253)+2 ≤ 2^293 ∧
    2*(12000+12)+4+36000+24 ≤ 65536 := by decide
end Wire
namespace Wire
def unpack {m : Nat} (x : Fin (m*72000)) : Labels m :=
  ((decide (x.val%6 < 3),
    ⟨(x.val%72000)/6,by omega⟩,
    ⟨x.val/72000,(Nat.div_lt_iff_lt_mul (by decide)).mpr x.isLt⟩),
    ⟨x.val%3,by omega⟩)

theorem unique_label {m : Nat} (x y : Fin (m*72000))
    (h : unpack x = unpack y) : x = y := by
  have h1 : decide (x.val%6 < 3) = decide (y.val%6 < 3) :=
    congrArg (fun a : Labels m => a.1.1) h
  have h2 : (x.val%72000)/6 = (y.val%72000)/6 :=
    congrArg (fun a : Labels m => a.1.2.1.val) h
  have h3 : x.val/72000 = y.val/72000 :=
    congrArg (fun a : Labels m => a.1.2.2.val) h
  have h4 : x.val%3 = y.val%3 := congrArg (fun a : Labels m => a.2.val) h
  apply Fin.ext
  by_cases p : x.val%6 < 3
  · have q : y.val%6 < 3 := of_decide_eq_true (h1.symm.trans (decide_eq_true p))
    omega
  · have q : ¬y.val%6 < 3 := of_decide_eq_false (h1.symm.trans (decide_eq_false p))
    omega

theorem pigeon {n k : Nat} (f : Fin n → Fin k) (h : ∀ x y, f x = f y → x = y) :
    n ≤ k := by
  have nd : ((List.finRange n).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp (fun {a b} ne he => ne (h a b he))
  have sub : (List.finRange n).map f ⊆ List.finRange k :=
    fun _ _ => List.mem_finRange _
  simpa using nd.length_le_of_subset sub

theorem width_floor {m w : Nat} (t : Tests (Fin (2^w)) m) :
    m * 72000 ≤ 2^w := by
  obtain ⟨enc,inj⟩ := many_states t
  exact pigeon (fun x : Fin (m*72000) => enc (unpack x))
    (fun x y he => unique_label x y (inj _ _ he))

theorem bit_floor {m w j : Nat} (t : Tests (Fin (2^w)) m)
    (large : 2^j < 72000*m) : j < w := by
  have b := width_floor t
  rw [Nat.mul_comm] at b
  exact Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge
      (Nat.le_trans b (Nat.pow_le_pow_right (by decide) h)) large)

set_option exponentiation.threshold 512 in
theorem binary32_lower {w : Nat} (t : Tests (Fin (2^w)) ((2^24-1)*2^253)) :
    294 ≤ w := bit_floor t bills.1

end Wire

namespace Cyclic
/- Finite-input upper construction. none is reserved for all-negative-zero.
   m is the maximum allowed absolute sum in lattice units. -/
abbrev Word (m : Nat) := Option (Fin (2*m+1))

def pack (m : Nat) (x : Int) : Fin (2*m+1) :=
  ⟨(x % (2*(m:Int)+1)).toNat, by
    have h := Int.emod_lt_of_pos x (show 0 < 2*(m:Int)+1 by omega)
    omega⟩

theorem packed (m : Nat) (x : Int) :
    ((pack m x).val : Int) = x % (2*(m:Int)+1) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

def merge {m : Nat} : Word m → Word m → Word m
  | none, a => a
  | a, none => a
  | some x, some y => some (pack m ((x.val:Int)+y.val))

def unpack {m : Nat} (x : Fin (2*m+1)) : Int :=
  ((x.val:Int)+m) % (2*(m:Int)+1) - m

theorem roundtrip {m : Nat} (x : Int) (lo : -(m:Int) ≤ x) (hi : x ≤ m) :
    unpack (pack m x) = x := by
  unfold unpack
  rw [packed,Int.emod_add_emod,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem hom (m : Nat) (x y : Int) :
    merge (some (pack m x)) (some (pack m y)) = some (pack m (x+y)) := by
  simp only [merge,packed]
  apply congrArg some
  apply Fin.ext
  change ((x % _ + y % _) % _).toNat = ((x+y) % _).toNat
  rw [← Int.add_emod]

theorem assoc {m : Nat} (x y z : Word m) :
    merge (merge x y) z = merge x (merge y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  simp only [merge,packed]
  apply congrArg some
  apply Fin.ext
  simp only [pack,Int.emod_add_emod,Int.add_emod_emod,Int.add_assoc]

theorem comm {m : Nat} (x y : Word m) : merge x y = merge y x := by
  cases x <;> cases y <;> try rfl
  simp only [merge,Int.add_comm]

def encode (m : Nat) : Option Int → Word m := Option.map (pack m)
def decode {m : Nat} : Word m → Option Int := Option.map unpack
def exactAdd : Option Int → Option Int → Option Int
  | none, a => a
  | a, none => a
  | some x, some y => some (x+y)

theorem exact_merge (m : Nat) (x y : Option Int) :
    merge (encode m x) (encode m y) = encode m (exactAdd x y) := by
  cases x <;> cases y <;> try rfl
  exact hom m _ _

theorem terminal {m : Nat} (x : Option Int)
    (ok : ∀ v, x = some v → -(m:Int) ≤ v ∧ v ≤ m) :
    decode (encode m x) = x := by
  cases x with
  | none => rfl
  | some v =>
    obtain ⟨lo,hi⟩ := ok v rfl
    exact congrArg some (roundtrip v lo hi)

def transport {m w : Nat} (fits : 2*m+2 ≤ 2^w) : Word m → Fin (2^w)
  | none => ⟨0, by omega⟩
  | some x => ⟨x.val+1, by omega⟩

theorem transport_injective {m w : Nat} (fits : 2*m+2 ≤ 2^w) (a b : Word m)
    (same : transport fits a = transport fits b) : a = b := by
  have k := congrArg Fin.val same
  cases a <;> cases b <;> simp only [transport] at k <;> try rfl
  all_goals first | omega | exact congrArg some (Fin.ext (Nat.succ.inj k))

set_option exponentiation.threshold 512 in
theorem binary32_fits : 2*(65536*((2^24-1)*2^253))+2 ≤ 2^294 := by decide
end Cyclic



inductive Tree where
  | leaf : Binary32Word → Tree
  | node : Tree → Tree → Tree

namespace Tree
def len : Tree → Nat
  | .leaf _ => 1
  | .node l r => l.len+r.len
def total : Tree → Int
  | .leaf w => value w
  | .node l r => l.total+r.total
def legal : Tree → Prop
  | .leaf w => finite w
  | .node l r => l.legal ∧ r.legal
def sameSign (b : Bool) : Tree → Prop
  | .leaf w => w.sign = b
  | .node l r => sameSign b l ∧ sameSign b r
def minus : Tree → Bool
  | .leaf w => negZero w
  | .node l r => l.minus && r.minus
def result (t : Tree) := roundToBinary32RNE t.total t.minus

theorem bound (t : Tree) (h : t.legal) : t.total.natAbs ≤ t.len*M := by
  induction t with
  | leaf w => simpa only [len,total,Nat.one_mul] using lattice_bound w h
  | node l r il ir =>
    rw [len,total,Nat.add_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (il h.1) (ir h.2))

theorem minus_zero (t : Tree) (h : t.minus = true) : t.total = 0 := by
  induction t with
  | leaf w =>
    have e : w = zero true := of_decide_eq_true h
    subst w
    decide
  | node l r il ir =>
    rw [minus, Bool.and_eq_true] at h
    rw [total,il h.1,ir h.2,Int.zero_add]
end Tree

theorem chunk_word (b : Bool) (s : Nat) (hs : s ≤ 253) (d : Nat) (hd : d < 2*B) :
    ∃ w, finite w ∧ w.sign = b ∧ magnitude w = d*2^s := by
  induction s generalizing d with
  | zero =>
    by_cases h : d < B
    · exact ⟨⟨b, 0, ⟨d,h⟩⟩, by change 0 < 255; decide, rfl, by simp [magnitude]⟩
    · refine ⟨⟨b, 1, ⟨d-B, by omega⟩⟩, by change 1 < 255; decide, rfl, ?_⟩
      simp [magnitude,Nat.add_sub_of_le (Nat.le_of_not_gt h)]
  | succ s ih =>
    by_cases h : d < B
    · obtain ⟨w,hw,hb,e⟩ := ih (by omega) (d*2) (by omega)
      exact ⟨w, hw, hb, e.trans (by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2])⟩
    · refine ⟨⟨b, ⟨s+2,by omega⟩, ⟨d-B, by omega⟩⟩, ?_, rfl, ?_⟩
      · change s+2 < 255; omega
      · simp [magnitude, Nat.add_sub_of_le (Nat.le_of_not_gt h)]

theorem digits (b : Bool) (n s z : Nat) (hs : s+23*n ≤ 253)
    (hz : z ≤ (2*B-1)*B^n) :
    ∃ t : Tree, t.legal ∧ t.sameSign b ∧ t.len = n+1 ∧ t.total = signed b (z*2^s) := by
  induction n generalizing s z with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at hz
    obtain ⟨w,hw,e,f⟩ := chunk_word b s (by omega) z (by unfold B at *; omega)
    exact ⟨.leaf w,hw,e,rfl,by rw [Tree.total,value,e,f]⟩
  | succ n ih =>
    have hq : z/B ≤ (2*B-1)*B^n := by
      rw [Nat.pow_succ, ← Nat.mul_assoc] at hz
      exact Nat.le_trans (Nat.div_le_div_right hz) (Nat.le_of_eq (Nat.mul_div_cancel _ (by decide)))
    have hr := Nat.mod_lt z (show 0 < B by decide)
    obtain ⟨w,hw,e,f⟩ := chunk_word b s (by omega) (z%B) (by omega)
    obtain ⟨t,ht,sg,ln,tot⟩ := ih (s+23) (z/B) (by omega) hq
    refine ⟨.node (.leaf w) t, ⟨hw,ht⟩, ⟨e,sg⟩, ?_, ?_⟩
    · rw [Tree.len, Tree.len, ln]; omega
    · rw [Tree.total,Tree.total,value,e,f,tot,← signed_add]
      have k : z / B * 2^(s+23) = B*(z/B)*2^s := by
        rw [Nat.add_comm s, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm (z/B)]
      rw [k,← Nat.add_mul, Nat.mod_add_div]

theorem twelve_word_representation (b : Bool) (z : Nat) (hz : z ≤ M) :
    ∃ t : Tree, t.legal ∧ t.sameSign b ∧ t.len = 12 ∧ t.total = signed b z := by
  have e : M = (2*B-1)*B^11 := by decide
  rw [e] at hz
  simpa only [Nat.pow_zero,Nat.mul_one] using digits b 11 0 z (by decide) hz

structure Machine (S : Type) where
  init : Binary32Word → S
  merge : S → S → S
  finalize : S → Binary32Word
  assoc : ∀ a b c, merge (merge a b) c = merge a (merge b c)
  comm : ∀ a b, merge a b = merge b a

namespace Machine
variable {S : Type} (p : Machine S)

def run : Tree → S
  | .leaf w => p.init w
  | .node x y => p.merge (run x) (run y)

def correct := ∀ t : Tree, t.legal → t.len ≤ 65536 → p.finalize (p.run t) = t.result

def Reach (a : S) (n : Nat) (v : Int) :=
  ∃ t : Tree, t.legal ∧ t.len = n ∧ t.total = v ∧ p.run t = a

theorem combine {a c : S} {n k : Nat} {v w : Int}
    (h : p.Reach a n v) (g : p.Reach c k w) : p.Reach (p.merge a c) (n+k) (v+w) := by
  obtain ⟨t,ht,rfl,rfl,rfl⟩ := h
  obtain ⟨u,hu,rfl,rfl,rfl⟩ := g
  exact ⟨.node t u, ⟨ht,hu⟩,rfl,rfl,rfl⟩

theorem observed (ok : p.correct) {a : S} {n : Nat} {v : Int}
    (h : p.Reach a n v) (hn : n ≤ 60052) :
    ∃ nz, p.finalize a = roundToBinary32RNE v nz := by
  obtain ⟨t,ht,rfl,rfl,rfl⟩ := h
  exact ⟨t.minus,ok t ht (by omega)⟩

theorem separate (ok : p.correct) {a c d : S} {n k l : Nat} {v w : Int}
    (h : p.Reach a n v) (g : p.Reach c k w) (f : p.Reach d l (-v))
    (hn : n+l ≤ 60052) (hk : k+l ≤ 60052) (eq : a = c) : v = w := by
  subst c
  obtain ⟨x,hx⟩ := p.observed ok (p.combine h f) hn
  obtain ⟨y,hy⟩ := p.observed ok (p.combine g f) hk
  have hz := (rne_zero _ y).mp (by rw [← hy,hx]; exact (rne_zero _ x).mpr (by omega))
  omega

theorem commute (x y a : S) :
    p.merge x (p.merge y a) = p.merge y (p.merge x a) := by
  rw [← p.assoc, p.comm x, p.assoc]

open Wire

noncomputable def piece (b : Bool) (r : Fin M) :=
  p.run (twelve_word_representation b (r.val+1) r.isLt).choose

theorem piece_ok (b : Bool) (r : Fin M) : p.Reach (p.piece b r) 12 (signed b (r.val+1)) := by
  have h := (twelve_word_representation b (r.val+1) r.isLt).choose_spec
  exact ⟨_,h.1,h.2.2.1,h.2.2.2,rfl⟩

def turn (b : Bool) := p.merge (p.init (maxWord b))
def pair (a : S) := p.turn false (p.turn true a)
def cancel (b : Bool) (a : S) := p.pair (p.turn (!b) a)
noncomputable def residue (b : Bool) (r : Fin M) := p.merge (p.piece b r)
noncomputable def block (b : Bool) (q : Nat) (r : Fin M) := rep (p.turn b) q (p.piece b r)
noncomputable def short (x : Small M) := p.block x.1 x.2.1.val x.2.2
noncomputable def opposite (x : Small M) := p.block (!x.1) x.2.1.val x.2.2
def neutral (a : S) := ∃ n, n ≤ 24028 ∧ p.Reach a n 0

theorem turn_ok {a : S} {n : Nat} {z : Int} (b : Bool) (h : p.Reach a n z) :
    p.Reach (p.turn b a) (1+n) (signed b M + z) := by
  exact p.combine (a := p.init (maxWord b)) ⟨.leaf (maxWord b),
    by change 254 < 255; decide, rfl, max_value b, rfl⟩ h

theorem pairs_ok {a : S} {n : Nat} {z : Int} (h : p.Reach a n z) (i : Nat) :
    p.Reach (rep p.pair i a) (n+2*i) z := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have g := p.turn_ok false (p.turn_ok true ih)
    rw [← Int.add_assoc, show signed false M + signed true M = 0 from Int.add_right_neg _,
      Int.zero_add, show 1+(1+(n+2*i)) = n+2*(i+1) by omega] at g
    exact g

def size (m q r : Nat) := q*m + (r+1)

theorem unique_size {m q k : Nat} {r s : Fin m} (e : size m q r.val = size m k s.val) :
    q = k ∧ r = s := by
  unfold size at e
  have f (a b : Nat) (u v : Fin m) (h : a*m+(u.val+1) = b*m+(v.val+1)) : b ≤ a := by
    apply Nat.le_of_not_gt
    intro lt
    have z := Nat.mul_le_mul_right m lt
    rw [Nat.succ_mul] at z
    omega
  have eq := Nat.le_antisymm (f k q s r e.symm) (f q k r s e)
  subst k
  exact ⟨rfl,Fin.ext (by omega)⟩

theorem unique_signed {b c : Bool} {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (e : signed b x = signed c y) : b = c ∧ x = y := by
  cases b <;> cases c <;> simp [signed] at * <;> omega

theorem turns_ok {a : S} {n : Nat} (b : Bool) (r : Fin M) (q : Nat)
    (h : p.Reach a n (signed b (r.val+1))) :
    p.Reach (rep (p.turn b) q a) (n+q) (signed b (size M q r.val)) := by
  induction q with
  | zero => simpa only [size,Nat.zero_mul,Nat.zero_add,rep,Nat.add_zero] using h
  | succ q ih =>
    have g := p.turn_ok b ih
    rw [← signed_add,show 1+(n+q) = n+(q+1) by omega] at g
    have k : M + size M q r.val = size M (q+1) r.val := by
      unfold size; rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_comm M]
    rw [k] at g
    exact g

def label (x : Small M) := signed x.1 (size M x.2.1.val x.2.2.val)

theorem short_ok (x : Small M) (i : Nat) :
    p.Reach (rep p.pair i (p.short x)) (12+x.2.1.val+2*i) (label x) :=
  p.pairs_ok (p.turns_ok _ _ _ (p.piece_ok x.1 x.2.2)) i

theorem opposite_ok (x : Small M) : p.Reach (p.opposite x) (12+x.2.1.val) (-(label x)) := by
  unfold label
  rw [← signed_flip]
  exact p.turns_ok _ _ _ (p.piece_ok _ _)

theorem over_zero {a : S} {n : Nat} (h : p.Reach a n 0) (b : Bool) (r : Fin M) (i : Nat) :
    p.Reach (rep (p.turn b) i (p.residue b r a)) (12+n+i) (signed b (size M i r.val)) := by
  have g := p.combine (p.piece_ok b r) h
  rw [Int.add_zero] at g
  exact p.turns_ok _ _ _ g

theorem pair_swap (x a : S) : p.merge x (p.pair a) = p.pair (p.merge x a) := by
  unfold pair turn
  rw [p.commute x, p.commute x]

theorem twice (b : Bool) (a : S) : p.cancel b (p.turn b a) = p.pair (p.pair a) := by
  cases b
  · exact congrArg p.pair (p.commute _ _ _)
  · rfl

noncomputable def tests (ok : p.correct) : Tests S M where
  turn := p.turn
  pair := p.pair
  cancel := p.cancel
  comm := by
    intro b a
    unfold cancel turn
    rw [p.commute (p.init (maxWord (!b))),p.pair_swap]
  twice := p.twice
  short := p.short
  back := fun x => p.merge (p.opposite x)
  neutral := p.neutral
  reset := by
    intro x i hi
    have h := p.combine (p.opposite_ok x) (p.short_ok x i)
    rw [Int.add_left_neg] at h
    exact ⟨_, by omega,h⟩
  swap := fun _ => p.pair_swap _
  residue := p.residue
  move := fun _ _ => p.pair_swap _
  smallTest := by
    rintro ⟨b,q,r⟩ ⟨c,k,s⟩ i j he
    have eq := p.separate ok (p.short_ok (b,q,r) i.val) (p.short_ok (c,k,s) j.val)
      (p.opposite_ok (b,q,r)) (by dsimp; omega) (by dsimp; omega) he
    change signed b (size M q.val r.val) = signed c (size M k.val s.val) at eq
    obtain ⟨bc,e⟩ := unique_signed (by unfold size; omega) (by unfold size; omega) eq
    obtain ⟨qk,rs⟩ := unique_size e
    rw [bc,Fin.ext qk,rs]
  signs := by
    rintro a ⟨n,hn,h⟩ b c r s i j hi hj he
    obtain ⟨x,hx⟩ := p.observed ok (p.over_zero h b r i) (by omega)
    obtain ⟨y,hy⟩ := p.observed ok (p.over_zero h c s j) (by omega)
    have e := congrArg Binary32Word.sign (hx.symm.trans ((congrArg p.finalize he).trans hy))
    rw [rne_sign _ _ (by unfold size; omega),rne_sign _ _ (by unfold size; omega)] at e
    exact e
  atZero := by
    rintro a ⟨n,hn,h⟩ b r s j hj he
    have f := p.piece_ok (!b) r
    rw [signed_flip] at f
    have g := p.over_zero h b r 0
    simp only [size,Nat.zero_mul,Nat.zero_add] at g
    have eq := p.separate ok g (p.over_zero h b s j) f (by omega) (by omega) he
    have e := (unique_signed (by omega) (by unfold size; omega) eq).2
    have z : size M 0 r.val = size M j s.val := by
      simpa only [size, Nat.zero_mul,Nat.zero_add] using e
    obtain ⟨q,rs⟩ := unique_size z
    exact ⟨q.symm,rs⟩

end Machine

theorem binary32_uniform_294_lower_unconditional {w : Nat} (p : Machine (Fin (2^w)))
    (h : p.correct) : 294 ≤ w := Wire.binary32_lower (p.tests h)

theorem no_uniform_293 (p : Machine (Fin (2^293))) : ¬ p.correct := by
  intro h
  exact (by decide : ¬ 294 ≤ 293) (binary32_uniform_294_lower_unconditional p h)

namespace Machine
variable {S : Type} (p : Machine S)
def chain (xs : List Binary32Word) (last : Binary32Word) : Tree :=
  xs.foldr (fun w t => Tree.node (.leaf w) t) (.leaf last)
def linearCorrect := ∀ xs last, (chain xs last).legal → (chain xs last).len ≤ 65536 →
    p.finalize (p.run (chain xs last)) = (chain xs last).result
def flat : Tree → List Binary32Word × Binary32Word
  | .leaf w => ([],w)
  | .node l r => ((flat l).1 ++ (flat l).2 :: (flat r).1,(flat r).2)
def linear (t : Tree) := chain (flat t).1 (flat t).2

theorem spine (xs ys : List Binary32Word) (u v : Binary32Word) :
    let a := chain xs u
    let b := chain ys v
    let c := chain (xs ++ u :: ys) v
    p.run c = p.merge (p.run a) (p.run b) ∧ c.len = a.len+b.len ∧
    c.total = a.total+b.total ∧ c.minus = (a.minus && b.minus) ∧
    (c.legal ↔ a.legal ∧ b.legal) := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl,rfl,Iff.rfl⟩
  | cons x xs ih =>
    simp only [List.cons_append, chain, List.foldr_cons, run, Tree.len, Tree.total, Tree.minus,
      Tree.legal] at *
    rw [ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1,ih.2.2.2.2,p.assoc,Nat.add_assoc,Int.add_assoc,
      Bool.and_assoc,and_assoc]
    exact ⟨rfl,rfl,rfl,rfl,Iff.rfl⟩

theorem linear_equiv (t : Tree) : p.run (linear t) = p.run t ∧ (linear t).len = t.len ∧
    (linear t).total = t.total ∧ (linear t).minus = t.minus ∧ ((linear t).legal ↔ t.legal) := by
  induction t with
  | leaf => exact ⟨rfl,rfl,rfl,rfl,Iff.rfl⟩
  | node l r il ir =>
    have h := p.spine (flat l).1 (flat r).1 (flat l).2 (flat r).2
    simp only [linear,flat,run,Tree.len,Tree.total,Tree.minus,Tree.legal] at *
    rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,il.1,ir.1,il.2.1,ir.2.1,il.2.2.1,ir.2.2.1,
      il.2.2.2.1,ir.2.2.2.1,il.2.2.2.2,ir.2.2.2.2]
    exact ⟨rfl,rfl,rfl,rfl,Iff.rfl⟩

theorem of_sequences (ok : p.linearCorrect) : p.correct := by
  intro t ht hn
  obtain ⟨a,b,c,d,e⟩ := p.linear_equiv t
  have h : p.finalize (p.run (linear t)) = (linear t).result :=
    ok _ _ (e.mpr ht) (b.symm ▸ hn)
  rw [a,Tree.result,c,d] at h
  exact h
end Machine

theorem binary32_sequence_lower {w : Nat} (p : Machine (Fin (2^w))) (h : p.linearCorrect) :
    294 ≤ w := binary32_uniform_294_lower_unconditional p (p.of_sequences h)

inductive Ext (α : Type) where
  | num (a : α)
  | pos
  | neg
  | nan
namespace Ext
variable {α β : Type}
def lift (f : α → β) : Ext α → Ext β
  | .num a => .num (f a)
  | .pos => .pos
  | .neg => .neg
  | .nan => .nan
def mix (f : α → α → α) : Ext α → Ext α → Ext α
  | .num x, .num y => .num (f x y)
  | .nan, _ | _, .nan | .pos, .neg | .neg, .pos => .nan
  | .pos, _ | _, .pos => .pos
  | .neg, _ | _, .neg => .neg
theorem assoc {f : α → α → α} (h : ∀ x y z, f (f x y) z = f x (f y z)) (x y z : Ext α) :
    mix f (mix f x y) z = mix f x (mix f y z) := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact congrArg num (h _ _ _)
theorem comm {f : α → α → α} (h : ∀ x y, f x y = f y x) (x y : Ext α) :
    mix f x y = mix f y x := by
  cases x <;> cases y <;> first | rfl | exact congrArg num (h _ _)
theorem hom {f : α → α → α} {g : β → β → β} (e : α → β)
    (h : ∀ x y, g (e x) (e y) = e (f x y)) (x y : Ext α) :
    mix g (lift e x) (lift e y) = lift e (mix f x y) := by
  cases x <;> cases y <;> first | rfl | exact congrArg num (h _ _)
end Ext

def kind (w : Binary32Word) : Ext Unit :=
  if w.exp.val < 255 then .num ()
  else if w.frac.val ≠ 0 then .nan else if w.sign then .neg else .pos
def status : Tree → Ext Unit
  | .leaf w => kind w
  | .node a b => Ext.mix (fun _ _ => ()) (status a) (status b)

theorem numeric_iff (t : Tree) : status t = .num () ↔ t.legal := by
  induction t with
  | leaf w =>
    simp only [status,kind,Tree.legal,finite]
    split <;> simp_all only [iff_false]
    split <;> first | contradiction | simp | split <;> simp
  | node a b ia ib =>
    rw [status,Tree.legal,← ia,← ib]
    cases status a <;> cases status b <;> simp [Ext.mix]

def numeric (t : Tree) : Option Int := if t.minus then none else some t.total
def exactSum (t : Tree) := Ext.lift (fun _ => numeric t) (status t)
theorem numeric_node (t u : Tree) :
    numeric (.node t u) = Cyclic.exactAdd (numeric t) (numeric u) := by
  unfold numeric
  rw [Tree.minus,Tree.total]
  cases a : t.minus <;> cases b : u.minus <;> simp [Cyclic.exactAdd]
  · rw [u.minus_zero b,Int.add_zero]
  · rw [t.minus_zero a,Int.zero_add]
theorem exact_node (t u : Tree) :
    exactSum (.node t u) = Ext.mix Cyclic.exactAdd (exactSum t) (exactSum u) := by
  unfold exactSum
  rw [status,numeric_node]
  cases status t <;> cases status u <;> rfl

def finish : Ext (Option Int) → Binary32Word
  | .num none => roundToBinary32RNE 0 true
  | .num (some x) => roundToBinary32RNE x false
  | .pos => inf false
  | .neg => inf true
  | .nan => qNaN
def kulisch (t : Tree) : Binary32Word :=
  match status t with
  | .num _ => t.result
  | .pos => inf false
  | .neg => inf true
  | .nan => qNaN
theorem finish_exact (t : Tree) : finish (exactSum t) = kulisch t := by
  unfold exactSum kulisch
  cases status t <;> try rfl
  unfold numeric Tree.result
  cases h : t.minus
  · rfl
  · rw [t.minus_zero h]; rfl

def cap (n : Nat) := n*M
abbrev State (m : Nat) := Ext (Cyclic.Word m)
def encode (m : Nat) := Ext.lift (Cyclic.encode m)
def recover {m : Nat} : State m → Ext (Option Int) := Ext.lift Cyclic.decode
theorem exact_recover {n : Nat} (t : Tree) (h : t.len ≤ n) :
    recover (encode (cap n) (exactSum t)) = exactSum t := by
  unfold exactSum
  cases e : status t <;> try rfl
  have b : t.total.natAbs ≤ cap n := Nat.le_trans (t.bound ((numeric_iff t).mp e))
    (Nat.mul_le_mul_right _ h)
  apply congrArg Ext.num
  apply Cyclic.terminal
  intro v hv
  unfold numeric at hv
  split at hv
  · contradiction
  · have eq := Option.some.inj hv
    subst v
    generalize cap n = m at *
    omega

namespace Transport
def put {m w : Nat} (fits : 2*m+5 ≤ 2^w) : State m → Fin (2^w)
  | .num none => ⟨0, by omega⟩
  | .num (some x) => ⟨x.val+1, by omega⟩
  | .pos => ⟨2*m+2, by omega⟩
  | .neg => ⟨2*m+3, by omega⟩
  | .nan => ⟨2*m+4, by omega⟩
def get (m : Nat) {w : Nat} (a : Fin (2^w)) : State m :=
  if a.val = 0 then .num none
  else if h : a.val - 1 < 2*m+1 then .num (some ⟨a.val-1,h⟩)
  else if a.val = 2*m+2 then .pos
  else if a.val = 2*m+3 then .neg
  else .nan
variable {m w : Nat} (fits : 2*m+5 ≤ 2^w)
theorem inverse (s : State m) : get m (put fits s) = s := by
  cases s with
  | num x =>
    cases x with
    | none => simp [put,get]
    | some y => simp [put,get,y.isLt]
  | pos => simp [put,get]
  | neg => simp [put,get]
  | nan => simp [put,get]
include fits in
theorem onto (s : State m) : ∃ a : Fin (2^w), get m a = s := ⟨put fits s,inverse fits _⟩

def join (a b : Fin (2^w)) :=
  put fits (Ext.mix Cyclic.merge (get m a) (get m b))
theorem assoc (a b c : Fin (2^w)) :
    join fits (join fits a b) c = join fits a (join fits b c) := by
  unfold join
  rw [inverse,inverse,Ext.assoc Cyclic.assoc]
theorem comm (a b : Fin (2^w)) : join fits a b = join fits b a := by
  unfold join
  rw [Ext.comm Cyclic.comm]
def machine : Machine (Fin (2^w)) where
  init := fun x => put fits (encode m (exactSum (.leaf x)))
  merge := join fits
  finalize := fun a => finish (recover (get m a))
  assoc := assoc fits
  comm := comm fits
theorem run_exact (t : Tree) :
    (machine fits).run t = put fits (encode m (exactSum t)) := by
  induction t with
  | leaf => rfl
  | node l r il ir =>
    rw [Machine.run,il,ir,exact_node]
    change join fits _ _ = _
    unfold join encode
    rw [inverse,inverse,Ext.hom _ (Cyclic.exact_merge m)]
theorem decoded {n : Nat} (f : 2*cap n+5 ≤ 2^w) (t : Tree) (ht : t.len ≤ n) :
    recover (get (cap n) ((machine f).run t)) = exactSum t := by
  rw [run_exact,inverse,exact_recover t ht]
end Transport

theorem fits294 : 2*cap 65536+5 ≤ 2^294 := by decide
def uniform294 := Transport.machine fits294
theorem binary32_uniform_294_upper (t : Tree) (ht : t.len ≤ 65536) :
    uniform294.finalize (uniform294.run t) = kulisch t := by
  exact (congrArg finish (Transport.decoded fits294 t ht)).trans (finish_exact t)
theorem binary32_uniform_minimax :
    (∀ w, ∀ p : Machine (Fin (2^w)), p.linearCorrect → 294 ≤ w) ∧
    (∃ p : Machine (Fin (2^294)), p.correct) := by
  refine ⟨fun _ => binary32_sequence_lower,uniform294,?_⟩
  intro t ht hn
  rw [binary32_uniform_294_upper t hn,kulisch,(numeric_iff t).mpr ht]

namespace Equal
def N : Nat := 32768
def H : Nat := (N-12)*M

theorem extend (t : Tree) (ht : t.legal) (b : Bool) (a q : Nat)
    (h : t.total = signed b a) :
    ∃ u : Tree, u.legal ∧ u.len = t.len+q ∧ u.total = signed b (q*M+a) := by
  induction q with
  | zero => exact ⟨t,ht,rfl,by rw [Nat.zero_mul,Nat.zero_add,h]⟩
  | succ q ih =>
    obtain ⟨u,hu,ln,tot⟩ := ih
    refine ⟨.node (.leaf (maxWord b)) u,⟨by change 254 < 255; decide,hu⟩,?_,?_⟩
    · rw [Tree.len,Tree.len,ln]; omega
    · rw [Tree.total,Tree.total,max_value,tot,← signed_add,Nat.succ_mul,
        ← Nat.add_assoc,Nat.add_comm M]

theorem pad (t : Tree) (ht : t.legal) (q : Nat) :
    ∃ u : Tree, u.legal ∧ u.len = t.len+q ∧ u.total = t.total := by
  induction q with
  | zero => exact ⟨t,ht,rfl,rfl⟩
  | succ q ih =>
    obtain ⟨u,hu,ln,tot⟩ := ih
    refine ⟨.node u (.leaf (zero false)),⟨hu,by change 0 < 255; decide⟩,?_,?_⟩
    · rw [Tree.len,Tree.len,ln,Nat.add_assoc]
    · rw [Tree.total,Tree.total,tot,show value (zero false) = 0 by decide,Int.add_zero]

theorem witness (b : Bool) (x : Fin H) :
    ∃ u : Tree, u.legal ∧ u.len = N ∧ u.total = signed b (x.val+1) := by
  have lo : x.val / M < N-12 := (Nat.div_lt_iff_lt_mul M_pos).mpr x.isLt
  obtain ⟨t,ht,_,ln,tot⟩ := twelve_word_representation b (x.val%M+1) (Nat.mod_lt _ M_pos)
  obtain ⟨u,hu,lu,tu⟩ := extend t ht b _ (x.val/M) tot
  have le : u.len ≤ N := by
    rw [lu,ln,Nat.add_comm]; exact Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt lo) _) (Nat.le_of_eq (Nat.sub_add_cancel (by decide : 12 ≤ N)))
  obtain ⟨v,hv,lv,tv⟩ := pad u hu (N-u.len)
  refine ⟨v,hv,lv.trans (Nat.add_sub_of_le le),?_⟩
  rw [tv,tu,Nat.mul_comm,← Nat.add_assoc,Nat.add_comm (M*_),Nat.mod_add_div]

noncomputable def sample (b : Bool) (x : Fin H) := (witness b x).choose
theorem sample_ok (b : Bool) (x : Fin H) : (sample b x).legal ∧ (sample b x).len = N ∧
    (sample b x).total = signed b (x.val+1) := (witness b x).choose_spec

structure Split (A D : Type) where
  left : Tree → A
  right : Tree → D
  output : A → D → Binary32Word
namespace Split
variable {A D : Type} (p : Split A D)
def correct := ∀ x y : Tree, x.legal → y.legal → x.len = N → y.len = N →
    p.output (p.left x) (p.right y) = (Tree.node x y).result
def flip : Split D A := ⟨p.right,p.left,fun y x => p.output x y⟩
theorem flip_ok (h : p.correct) : p.flip.correct := by
  intro x y hx hy lx ly
  change p.output (p.left y) (p.right x) = _
  rw [h y x hy hx ly lx,Tree.result,Tree.result,Tree.total,Tree.total,Tree.minus,Tree.minus,
      Int.add_comm,Bool.and_comm]

theorem distinguish (ok : p.correct) {b c : Bool} {x y : Fin H}
    (e : p.left (sample b x) = p.left (sample c y)) : b = c ∧ x = y := by
  obtain ⟨hx,lx,tx⟩ := sample_ok b x
  obtain ⟨hy,ly,ty⟩ := sample_ok c y
  obtain ⟨hz,lz,tz⟩ := sample_ok (!b) x
  have k := ok _ _ hx hz lx lz
  rw [e,ok _ _ hy hz ly lz,Tree.result,Tree.result,Tree.total,Tree.total,tx,ty,tz,signed_flip] at k
  have g := congrArg rawMag k
  have a := (rne_zero _ _).mp (g.trans ((rne_zero _ _).mpr (by omega)))
  have v : signed b (x.val+1) = signed c (y.val+1) := by omega
  obtain ⟨bc,xy⟩ := Machine.unique_signed (by omega) (by omega) v
  exact ⟨bc, Fin.ext (Nat.succ.inj xy)⟩

def idx {m : Nat} (i : Fin (2*m)) : Bool × Fin m :=
  if h : i.val < m then (false,⟨i.val,h⟩) else (true,⟨i.val-m,by omega⟩)
theorem idx_inj {m : Nat} (i j : Fin (2*m)) (e : idx i = idx j) : i = j := by
  unfold idx at e
  split at e <;> split at e <;> simp at e <;> apply Fin.ext <;> omega
theorem left_floor {w : Nat} (s : Split (Fin (2^w)) D) (h : s.correct) :
    2*H ≤ 2^w := by
  apply Wire.pigeon (fun i : Fin (2*H) => s.left (sample (idx i).1 (idx i).2))
  intro i j he
  obtain ⟨a,b⟩ := s.distinguish h he
  exact idx_inj i j (Prod.ext a b)
theorem lower {w v : Nat} (s : Split (Fin (2^w)) (Fin (2^v))) (h : s.correct) :
    293 ≤ w ∧ 293 ≤ v := by
  have big : 2^292 < 2*H := by decide
  have step (i : Nat) (hi : 2*H ≤ 2^i) : 293 ≤ i :=
    Nat.lt_of_not_ge (fun g => Nat.not_le_of_lt big (Nat.le_trans hi
      (Nat.pow_le_pow_right (by decide) g)))
  exact ⟨step w (s.left_floor h), step v (s.flip.left_floor (s.flip_ok h))⟩
end Split

theorem finite_fits : 2*cap N+2 ≤ 2^293 := by decide
theorem all_fits : 2*cap N+5 ≤ 2^293 := by decide
def send := (Transport.machine all_fits).run
def receive (a b : Fin (2^293)) :=
  finish (Ext.mix Cyclic.exactAdd (recover (Transport.get (cap N) a))
    (recover (Transport.get (cap N) b)))
def protocol : Split (Fin (2^293)) (Fin (2^293)) := ⟨send,send,receive⟩
theorem upper (t u : Tree) (ht : t.len = N) (hu : u.len = N) :
    receive (send t) (send u) = kulisch (.node t u) := by
  unfold receive send
  rw [Transport.decoded all_fits t (Nat.le_of_eq ht),Transport.decoded all_fits u (Nat.le_of_eq hu),
    ← exact_node, finish_exact]

theorem finite_range (t : Tree) (ht : t.legal) : (send t).val < 2*cap N+2 := by
  unfold send
  rw [Transport.run_exact,exactSum,(numeric_iff t).mpr ht]
  have h {m w : Nat} (f : 2*m+5 ≤ 2^w) (a : Cyclic.Word m) :
      (Transport.put f (.num a)).val < 2*m+2 := by
    cases a <;> simp only [Transport.put] <;> omega
  exact h all_fits (Cyclic.encode _ (numeric t))

theorem protocol_ok : protocol.correct := by
  intro t u ht hu lt lu
  change receive (send t) (send u) = _
  rw [upper t u lt lu,kulisch,(numeric_iff (.node t u)).mpr ⟨ht,hu⟩]
end Equal

theorem binary32_equal_split_293_minimax :
    (∀ w v, ∀ s : Equal.Split (Fin (2^w)) (Fin (2^v)), s.correct → 293 ≤ w ∧ 293 ≤ v) ∧
    (∃ s : Equal.Split (Fin (2^293)) (Fin (2^293)), s.correct) :=
  ⟨fun _ _ => Equal.Split.lower,Equal.protocol,Equal.protocol_ok⟩

/- Adapted monotonicity lemmas from Jubilee AI MaxwellFundamentalCLTheorem.lean
   lines 16-77, Apache-2.0. -/
namespace Reference
def shift (f n : Nat) := min (n.log2 - f) 253
def mag (f n : Nat) := min (255 * 2^f) (shift f n * 2^f + near n (2 ^ shift f n))
theorem near_bounds (x d : Nat) : x / d ≤ near x d ∧ near x d ≤ x / d + 1 := by
  unfold near
  split <;> omega

theorem near_mono {x y : Nat} (d : Nat) (h : x ≤ y) : near x d ≤ near y d := by
  have hx := near_bounds x d
  have hy := near_bounds y d
  have hm : x / d ≤ y / d := Nat.div_le_div_right h
  by_cases hq : x / d = y / d
  · have a := Nat.mod_add_div x d
    rw [hq] at a
    have b := Nat.mod_add_div y d
    have hr : x % d ≤ y % d := by omega
    unfold near
    rw [hq]
    split <;> split <;> omega
  · omega
theorem shift_mono (f : Nat) {a b : Nat} (h : a ≤ b) : shift f a ≤ shift f b := by
  have hl : a.log2 ≤ b.log2 := by
    by_cases hz : a = 0
    · subst a
      exact Nat.zero_le _
    · exact (Nat.le_log2 (n := b) (by omega)).2 (Nat.le_trans (Nat.log2_self_le hz) h)
  unfold shift
  omega

theorem mag_mono (f : Nat) {a b : Nat} (h : a ≤ b) : mag f a ≤ mag f b := by
  have hs := shift_mono f h
  have hc : shift f a * 2^f + near a (2 ^ shift f a) ≤
      shift f b * 2^f + near b (2 ^ shift f b) := by
    by_cases he : shift f a = shift f b
    · rw [he]
      exact Nat.add_le_add_left (near_mono _ h) _
    have hb : b ≠ 0 := by
      intro hb
      have sab : a = b := by omega
      exact he (congrArg (shift f) sab)
    have ea : a.log2 + 1 ≤ (f+1) + shift f a := by unfold shift at *; omega
    have eb : f + shift f b ≤ b.log2 := by unfold shift at *; omega
    have ua := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := a))
      (Nat.pow_le_pow_right (n := 2) (by decide) ea)
    have lb := Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) eb)
      (Nat.log2_self_le hb)
    rw [Nat.pow_add, Nat.pow_succ] at ua
    rw [Nat.pow_add] at lb
    have qa := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).2 ua
    have qb := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).2 lb
    have ha := near_bounds a (2 ^ shift f a)
    have hb' := near_bounds b (2 ^ shift f b)
    have gap := Nat.mul_le_mul_right (2^f) (show shift f a + 1 ≤ shift f b by omega)
    rw [Nat.add_mul, Nat.one_mul] at gap
    omega
  unfold mag
  omega

end Reference

def cutoff := M+2^252
set_option maxRecDepth 4096 in
theorem midpoint : rmag cutoff = 255*B ∧ rmag (cutoff-1) < 255*B := by decide

theorem overflow_iff (a : Nat) : rmag a = 255*B ↔ cutoff ≤ a := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro lt
    have k : rmag a ≤ rmag (cutoff-1) := Reference.mag_mono 23 (Nat.le_sub_one_of_lt lt)
    rw [h] at k
    exact Nat.not_le_of_lt midpoint.2 k
  · intro h
    have k : rmag cutoff ≤ rmag a := Reference.mag_mono 23 h
    rw [midpoint.1] at k
    exact Nat.le_antisymm (Nat.min_le_left _ _) k

theorem canonical_overflow (z : Int) (nz : Bool) (h : cutoff ≤ z.natAbs) :
    roundToBinary32RNE z nz = inf (decide (z < 0)) := by
  have ne : z ≠ 0 := by
    intro e
    subst z
    exact (by decide : ¬ cutoff ≤ (0:Int).natAbs) h
  unfold roundToBinary32RNE
  simp only [ne,false_and,or_false]
  have top (b : Bool) (u : Nat) (hu : u ≤ 255*B) (e : u = 255*B) : fields b u hu = inf b := by
    subst u
    cases b <;> rfl
  exact top _ _ _ ((overflow_iff _).mpr h)

theorem normal_coverage {a : Nat} (lo : B ≤ a) (hi : a < 2^277) :
    ∃ s q r, s ≤ 253 ∧ B ≤ q ∧ q < 2*B ∧ r < 2^s ∧ a = q*2^s+r := by
  have ne := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < B) lo)
  have l := (Nat.le_log2 ne).mpr (show 2^23 ≤ a from lo)
  have u : a.log2 < 277 := Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt hi ((Nat.le_log2 ne).mp h))
  let s := a.log2 - 23
  have e : 23+s = a.log2 := Nat.add_sub_of_le l
  have h : s ≤ 253 := by clear hi; unfold s; omega
  have low : B * 2^s ≤ a := by unfold B; rw [← Nat.pow_add,e]; exact Nat.log2_self_le ne
  have high : a < 2*B*2^s := by
    rw [show 2*B = 2^24 by decide,← Nat.pow_add,show 24+s = a.log2+1 by clear hi; omega]
    exact Nat.lt_log2_self
  have p := Nat.pow_pos (n := s) (by decide : 0 < 2)
  exact ⟨s,a/2^s,a%2^s,h,(Nat.le_div_iff_mul_le p).mpr low,(Nat.div_lt_iff_lt_mul p).mpr high,
    Nat.mod_lt _ p,(by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div])⟩

theorem minus_legal (t : Tree) (h : t.minus = true) : t.legal := by
  induction t with
  | leaf w =>
    have e : w = zero true := of_decide_eq_true h
    subst w
    change 0 < 255
    decide
  | node l r il ir =>
    rw [Tree.minus, Bool.and_eq_true] at h
    exact ⟨il h.1,ir h.2⟩

theorem negative_zero_iff (t : Tree) : kulisch t = zero true ↔ t.minus = true := by
  constructor
  · intro h
    unfold kulisch at h
    cases e : status t <;> rw [e] at h
    · change roundToBinary32RNE t.total t.minus = zero true at h
      have z := (rne_zero _ _).mp (show rawMag (roundToBinary32RNE t.total t.minus) = 0 by
        rw [h]; rfl)
      rw [z,rne_signed_zero] at h
      exact congrArg Binary32Word.sign h
    all_goals
      have bad : (255:Nat) = 0 := congrArg (fun w : Binary32Word => w.exp.val) h
      exact False.elim ((by decide : ¬ (255:Nat) = 0) bad)
  · intro h
    rw [kulisch,(numeric_iff t).mpr (minus_legal t h)]
    exact (by rw [Tree.result,t.minus_zero h,h,rne_signed_zero])


def toBits (x : Binary32Word) : Fin (2^32) :=
  ⟨(if x.sign then 2^31 else 0) + x.exp.val*B + x.frac.val, by
    have h : x.frac.val < 2^23 := x.frac.isLt
    unfold B; split <;> omega⟩

def ofBits (u : Fin (2^32)) : Binary32Word :=
  ⟨decide (2^31 ≤ u.val),⟨u.val/B%256, Nat.mod_lt _ (by decide)⟩,
    ⟨u.val%B,Nat.mod_lt _ (by decide)⟩⟩

theorem word_roundtrip (x : Binary32Word) : ofBits (toBits x) = x := by
  rcases x with ⟨b,e,f⟩
  have h : f.val < 2^23 := f.isLt
  cases b <;> simp only [toBits, ofBits, B, Bool.false_eq_true, ite_false, ite_true,
    Binary32Word.mk.injEq, Fin.ext_iff, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

theorem bits_roundtrip (u : Fin (2^32)) : toBits (ofBits u) = u := by
  apply Fin.ext
  simp only [toBits,ofBits,decide_eq_true_eq,B]
  split <;> omega

theorem canonical_bits :
    (toBits qNaN).val = 0x7fc00000 ∧ (toBits (inf false)).val = 0x7f800000 ∧
    (toBits (inf true)).val = 0xff800000 ∧ (toBits (zero true)).val = 0x80000000 ∧
    (toBits (zero false)).val = 0 := by decide

namespace Transport
variable {m w : Nat} (f : 2*m+5 ≤ 2^w)
theorem identity (s : State m) :
    join f (put f (.num none)) (put f s) = put f s ∧
    join f (put f s) (put f (.num none)) = put f s := by
  rw [comm f (put f s)]
  unfold join
  rw [inverse,inverse]
  cases s <;> exact ⟨rfl,rfl⟩

theorem canonicalize (a : Fin (2^w)) :
    join f (put f (.num none)) a = put f (get m a) := by
  unfold join
  rw [inverse]
  cases get m a <;> rfl

theorem spare (a : Fin (2^w)) (h : 2*m+5 ≤ a.val) : get m a = .nan := by
  unfold get
  rw [ite_eq_right (by omega),dite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
end Transport

theorem uniform_wire_bits (t : Tree) (n : t.len ≤ 65536) :
    toBits (uniform294.finalize (uniform294.run t)) = toBits (kulisch t) :=
  congrArg toBits (binary32_uniform_294_upper t n)

theorem equal_wire_bits (t u : Tree) (ht : t.len = Equal.N) (hu : u.len = Equal.N) :
    toBits (Equal.receive (Equal.send t) (Equal.send u)) = toBits (kulisch (.node t u)) :=
  congrArg toBits (Equal.upper t u ht hu)

end Binary32

#print axioms Binary32.M_pos
#print axioms Binary32.signed_add
#print axioms Binary32.signed_flip
#print axioms Binary32.max_value
#print axioms Binary32.lattice_bound
#print axioms Binary32.round_fields
#print axioms Binary32.rne_gradual
#print axioms Binary32.rne_interval
#print axioms Binary32.rne_overflow
#print axioms Binary32.rne_zero
#print axioms Binary32.rne_sign
#print axioms Binary32.rne_signed_zero
#print axioms Binary32.Wire.rep_add
#print axioms Binary32.Wire.commute_iter
#print axioms Binary32.Wire.undo_iter
#print axioms Binary32.Wire.pump
#print axioms Binary32.Wire.from_zero
#print axioms Binary32.Wire.many_states
#print axioms Binary32.Wire.bills
#print axioms Binary32.Wire.unique_label
#print axioms Binary32.Wire.pigeon
#print axioms Binary32.Wire.width_floor
#print axioms Binary32.Wire.bit_floor
#print axioms Binary32.Wire.binary32_lower
#print axioms Binary32.Cyclic.packed
#print axioms Binary32.Cyclic.roundtrip
#print axioms Binary32.Cyclic.hom
#print axioms Binary32.Cyclic.assoc
#print axioms Binary32.Cyclic.comm
#print axioms Binary32.Cyclic.exact_merge
#print axioms Binary32.Cyclic.terminal
#print axioms Binary32.Cyclic.transport_injective
#print axioms Binary32.Cyclic.binary32_fits
#print axioms Binary32.Tree.bound
#print axioms Binary32.Tree.minus_zero
#print axioms Binary32.chunk_word
#print axioms Binary32.digits
#print axioms Binary32.twelve_word_representation
#print axioms Binary32.Machine.combine
#print axioms Binary32.Machine.observed
#print axioms Binary32.Machine.separate
#print axioms Binary32.Machine.commute
#print axioms Binary32.Machine.piece_ok
#print axioms Binary32.Machine.turn_ok
#print axioms Binary32.Machine.pairs_ok
#print axioms Binary32.Machine.unique_size
#print axioms Binary32.Machine.unique_signed
#print axioms Binary32.Machine.turns_ok
#print axioms Binary32.Machine.short_ok
#print axioms Binary32.Machine.opposite_ok
#print axioms Binary32.Machine.over_zero
#print axioms Binary32.Machine.pair_swap
#print axioms Binary32.Machine.twice
#print axioms Binary32.binary32_uniform_294_lower_unconditional
#print axioms Binary32.no_uniform_293
#print axioms Binary32.Machine.spine
#print axioms Binary32.Machine.linear_equiv
#print axioms Binary32.Machine.of_sequences
#print axioms Binary32.binary32_sequence_lower
#print axioms Binary32.Ext.assoc
#print axioms Binary32.Ext.comm
#print axioms Binary32.Ext.hom
#print axioms Binary32.numeric_iff
#print axioms Binary32.numeric_node
#print axioms Binary32.exact_node
#print axioms Binary32.finish_exact
#print axioms Binary32.exact_recover
#print axioms Binary32.Transport.inverse
#print axioms Binary32.Transport.onto
#print axioms Binary32.Transport.assoc
#print axioms Binary32.Transport.comm
#print axioms Binary32.Transport.run_exact
#print axioms Binary32.Transport.decoded
#print axioms Binary32.fits294
#print axioms Binary32.binary32_uniform_294_upper
#print axioms Binary32.binary32_uniform_minimax
#print axioms Binary32.Equal.extend
#print axioms Binary32.Equal.pad
#print axioms Binary32.Equal.witness
#print axioms Binary32.Equal.sample_ok
#print axioms Binary32.Equal.Split.flip_ok
#print axioms Binary32.Equal.Split.distinguish
#print axioms Binary32.Equal.Split.idx_inj
#print axioms Binary32.Equal.Split.left_floor
#print axioms Binary32.Equal.Split.lower
#print axioms Binary32.Equal.finite_fits
#print axioms Binary32.Equal.all_fits
#print axioms Binary32.Equal.upper
#print axioms Binary32.Equal.finite_range
#print axioms Binary32.Equal.protocol_ok
#print axioms Binary32.binary32_equal_split_293_minimax
#print axioms Binary32.Reference.near_bounds
#print axioms Binary32.Reference.near_mono
#print axioms Binary32.Reference.shift_mono
#print axioms Binary32.Reference.mag_mono
#print axioms Binary32.midpoint
#print axioms Binary32.overflow_iff
#print axioms Binary32.canonical_overflow
#print axioms Binary32.normal_coverage
#print axioms Binary32.minus_legal
#print axioms Binary32.negative_zero_iff
#print axioms Binary32.word_roundtrip
#print axioms Binary32.bits_roundtrip
#print axioms Binary32.canonical_bits
#print axioms Binary32.Transport.identity
#print axioms Binary32.Transport.canonicalize
#print axioms Binary32.Transport.spare
#print axioms Binary32.uniform_wire_bits
#print axioms Binary32.equal_wire_bits
