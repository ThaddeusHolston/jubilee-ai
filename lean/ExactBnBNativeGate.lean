import Init

/- V4-M21. Scalar ExactBnB on the signed code domain accepted by lookup.
   The semantics below covers one register-only Windows x64 leaf grammar. -/
namespace M21

structure Point where
  h : Int
  n : Int
  t : Int
  k : Int
  deriving DecidableEq, Repr

def upper (x : Point) : Int := x.h + x.h - x.n + x.t

inductive Gate where
  | cut | seed
  deriving DecidableEq, Repr

def spec (g : Gate) (x : Point) : Bool :=
  match g with
  | .cut => decide (x.k < upper x)
  | .seed => decide (x.k ≤ upper x)

abbrev Code (z : Int) := -127 ≤ z ∧ z ≤ 127

/-- Concatenated constant coordinate runs. Singletons suffice for arbitrary rows.
    The count d is a dimension bound when padding with zeros. -/
inductive Row : Int → Int → Int → Int → Prop where
  | head (m v q : Int) (hm : 0 ≤ m) (hv : Code v) (hq : Code q) :
      Row m (m * (v*q)) (m * (v*v)) 0
  | tail (m q : Int) (hm : 0 ≤ m) (hq : Code q) :
      Row m 0 0 (m * (q*q))
  | join {d a b c e i j l : Int} : Row d a b c → Row e i j l →
      Row (d+e) (a+i) (b+j) (c+l)

def Legal (d : Int) (x : Point) :=
  (∃ m, m ≤ d ∧ Row m x.h x.n x.t) ∧ -1000000000 ≤ x.k ∧ x.k ≤ 1000000000

theorem product_bounds {v q : Int} (hv : Code v) (hq : Code q) :
    -16129 ≤ v*q ∧ v*q ≤ 16129 := by
  unfold Code at *
  have h : (v*q).natAbs ≤ 127 * 127 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem square_nonneg (v : Int) : 0 ≤ v*v := by
  by_cases h : 0 ≤ v
  · exact Int.mul_nonneg h h
  · have t := Int.mul_nonneg (a := -v) (b := -v) (by omega) (by omega)
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at t
    exact t

theorem single {v q : Int} (hv : Code v) (hq : Code q) :
    -48387 ≤ v*q + v*q - v*v ∧ v*q + v*q - v*v ≤ 16129 := by
  have a := product_bounds hv hq
  have b := product_bounds hv hv
  have c := product_bounds hq hq
  have t := square_nonneg (v-q)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q v] at t
  omega

theorem row_bounds {d h n t : Int} (r : Row d h n t) :
    0 ≤ d ∧ -16129*d ≤ h ∧ h ≤ 16129*d ∧ 0 ≤ n ∧ n ≤ 16129*d ∧
    0 ≤ t ∧ t ≤ 16129*d ∧ -48387*d ≤ h+h-n+t ∧ h+h-n+t ≤ 16129*d := by
  induction r with
  | head m v q hm hv hq =>
    have a := Int.mul_le_mul_of_nonneg_left (product_bounds hv hq).1 hm
    have b := Int.mul_le_mul_of_nonneg_left (product_bounds hv hq).2 hm
    have c := Int.mul_nonneg hm (square_nonneg v)
    have e := Int.mul_le_mul_of_nonneg_left (product_bounds hv hv).2 hm
    have f := Int.mul_le_mul_of_nonneg_left (single hv hq).2 hm
    rw [Int.mul_sub, Int.mul_add] at f
    omega
  | tail m q hm hq =>
    have a := Int.mul_nonneg hm (square_nonneg q)
    have b := Int.mul_le_mul_of_nonneg_left (product_bounds hq hq).2 hm
    omega
  | join _ _ ih jh => omega

theorem full_score_safe (g : Gate) (x : Point) (dot norm : Int)
    (tail : 2*dot - norm ≤ x.t) (drop : spec g x = false) :
    match g with
    | .cut => 2*(x.h + dot) - (x.n + norm) ≤ x.k
    | .seed => 2*(x.h + dot) - (x.n + norm) < x.k := by
  cases g <;> simp [spec, upper] at drop <;> dsimp only <;>
    have h := of_decide_eq_false drop <;> omega

/- Capacity of the low-bit observation. An observer may also know the dimension,
   norm, query tail energy and threshold. No access to the discarded high bits. -/
def residue (m : Int) (x : Point) := upper x % m

def restore (m d z : Int) := (z + 48387*d) % m - 48387*d

theorem recover {d m : Int} {x : Point} (hx : Legal d x) (room : 64516*d < m) :
    restore m d (residue m x) = upper x := by
  obtain ⟨⟨_, le, r⟩, _⟩ := hx
  have hr := row_bounds r
  unfold restore residue upper
  rw [Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

def plus : Point := ⟨8388608,8386832,0,0⟩
def minus : Point := ⟨-8388608,8386832,0,0⟩

theorem collision :
    Legal 521 plus ∧ Legal 521 minus ∧
    residue 33554432 plus = residue 33554432 minus ∧
    spec .cut plus = true ∧ spec .cut minus = false := by
  have p := Row.join (Row.join (Row.head 519 127 127 (by decide) (by decide) (by decide))
    (Row.head 1 16 127 (by decide) (by decide) (by decide)))
    (Row.head 1 125 125 (by decide) (by decide) (by decide))
  have n := Row.join (Row.join (Row.head 519 (-127) 127 (by decide) (by decide) (by decide))
    (Row.head 1 (-16) 127 (by decide) (by decide) (by decide)))
    (Row.head 1 (-125) 125 (by decide) (by decide) (by decide))
  exact ⟨⟨⟨521, by decide, p⟩, by decide⟩, ⟨⟨521, by decide, n⟩, by decide⟩, by decide⟩

def CanRead (d m : Int) : Prop :=
  ∃ f : Int → Int → Int → Int → Bool, ∀ x : Point, Legal d x →
    f (residue m x) x.n x.t x.k = spec .cut x

theorem enough {d m : Int} (room : 64516*d < m) : CanRead d m := by
  refine ⟨fun z _ _ k => decide (k < restore m d z), ?_⟩
  intro x h
  dsimp only
  rw [recover h room]
  rfl

theorem impossible {d m : Int} (hd : 521 ≤ d) (hm : m ∣ 33554432) : ¬ CanRead d m := by
  obtain ⟨hp, hn, eq, pos, neg⟩ := collision
  have lift : ∀ x, Legal 521 x → Legal d x := by
    rintro x ⟨⟨a, ha, r⟩, hk⟩
    exact ⟨⟨a, by omega, r⟩, hk⟩
  have same : residue m plus = residue m minus := by
    unfold residue at *
    rw [← Int.emod_emod_of_dvd (upper plus) hm, ← Int.emod_emod_of_dvd (upper minus) hm, eq]
  rintro ⟨f, ok⟩
  have a := ok plus (lift _ hp)
  have b := ok minus (lift _ hn)
  rw [same, pos] at a
  rw [neg] at b
  exact Bool.noConfusion (a.symm.trans b)

theorem first_collision (d : Int) : CanRead d 33554432 ↔ d ≤ 520 := by
  constructor
  · intro h
    exact Int.le_of_not_gt (fun g => impossible (by omega) (Int.dvd_refl _) h)
  · intro h
    exact enough (by omega)

theorem sharp_width : CanRead 1024 67108864 ∧
    ∀ w : Nat, w ≤ 25 → ¬ CanRead 1024 ((2 : Int)^w) := by
  refine ⟨enough (by decide), ?_⟩
  intro w hw
  apply impossible (by decide)
  change (2 : Int)^w ∣ 2^25
  refine ⟨2^(25-w), ?_⟩
  rw [← Int.pow_add, Nat.add_sub_of_le hw]

/- Windows x64, offset 0, i32 lanes in ECX, EDX, R8D, R9D. EAX is the
   zero-extended result bit. The only alternative layout exchanges h and n.
   A decoder failure has no execution in this grammar. -/
inductive Layout where
  | win | swapped
  deriving DecidableEq, Repr

structure ABI where
  layout : Layout
  gate : Gate
  d : Int

structure Cert where
  width : Nat
  bias : Int

structure Block where
  addScore : Int
  mask : Nat
  addCut : Int
  cc : Nat

abbrev Bytes := List UInt8
abbrev Word := BitVec 32

def le32 (a b c d : Nat) := a + 256 * (b + 256 * (c + 256*d))

/-- Total decoder for the supported fused instruction sequence. The exact list
    pattern fixes instruction boundaries, registers, REX bits and the final RET. -/
def decode (bs : Bytes) : Option Block :=
  match bs.map UInt8.toNat with
  | 0x89 :: 0xc8 :: 0x01 :: 0xc8 :: 0x29 :: 0xd0 :: 0x44 :: 0x01 :: 0xc0 ::
     0x05 :: a :: b :: c :: d :: 0x25 :: e :: f :: g :: h :: 0x41 :: 0x81 :: 0xc1 :: i :: j :: k :: l ::
     0x44 :: 0x39 :: 0xc8 :: 0x0f :: cc :: 0xc0 :: 0x0f :: 0xb6 :: 0xc0 :: 0xc3 :: [] =>
    if cc = 0x9f ∨ cc = 0x9d ∨ cc = 0x97 then
      some ⟨le32 a b c d, le32 e f g h, le32 i j k l, cc⟩
    else none
  | _ => none

def tag : Gate → Nat
  | .cut => 0x9f
  | .seed => 0x9d

/-- Fused CMP and SETcc denotations on the two 32-bit operands, including SETA. -/
def setcc (cc : Nat) (lhs rhs : Word) : Bool :=
  if cc = 0x9f then rhs.slt lhs
  else if cc = 0x9d then rhs.sle lhs
  else rhs.ult lhs

def word := BitVec.ofInt 32

def evalBlock (b : Block) (abi : ABI) (x : Point) : Bool :=
  let ecx := word (if abi.layout = .win then x.h else x.n)
  let edx := word (if abi.layout = .win then x.n else x.h)
  let r8d := word x.t
  let r9d := word x.k
  let eax := ecx
  let eax := eax + ecx
  let eax := eax - edx
  let eax := eax + r8d
  let eax := eax + word b.addScore
  let eax := eax &&& BitVec.ofNat 32 b.mask
  let r9d := r9d + word b.addCut
  setcc b.cc eax r9d

def run (bs : Bytes) (abi : ABI) (x : Point) : Option Bool :=
  (decode bs).map fun b => evalBlock b abi x

abbrev Valid (b : Block) (a : ABI) (c : Cert) :=
  a.layout = .win ∧ b.cc = tag a.gate ∧
  (c.width = 25 ∨ c.width = 26) ∧ b.mask = 2^c.width - 1 ∧
  b.addScore = c.bias ∧ b.addCut = c.bias ∧
  1 ≤ a.d ∧ a.d ≤ 1024 ∧ 48387*a.d ≤ c.bias ∧
  c.bias + 16129*a.d < (2 : Int)^c.width

def CheckBlock (bs : Bytes) (a : ABI) (c : Cert) : Bool :=
  match decode bs with
  | none => false
  | some b => decide (Valid b a c)

abbrev InRange (a : ABI) (x : Point) :=
  -48387*a.d ≤ upper x ∧ upper x ≤ 16129*a.d ∧
  -1000000000 ≤ x.k ∧ x.k ≤ 1000000000

theorem legal_range {a : ABI} {x : Point} (h : Legal a.d x) : InRange a x := by
  obtain ⟨⟨_, le, r⟩, hk⟩ := h
  have hr := row_bounds r
  unfold InRange upper
  omega

theorem mask_exact {w : Nat} {z : Int} (hw : w = 25 ∨ w = 26)
    (lo : 0 ≤ z) (hi : z < (2 : Int)^w) :
    word z &&& BitVec.ofNat 32 (2^w - 1) = word z := by
  have small : 2^w - 1 < 2^32 := by rcases hw with rfl | rfl <;> decide
  have good : (word z).toNat < 2^w := by
    rw [word, BitVec.toNat_ofInt]
    rcases hw with rfl | rfl
    · change z < 33554432 at hi
      change (z % 4294967296).toNat < 33554432
      rw [Int.emod_eq_of_lt lo (by omega)]
      omega
    · change z < 67108864 at hi
      change (z % 4294967296).toNat < 67108864
      rw [Int.emod_eq_of_lt lo (by omega)]
      omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
    Nat.and_two_pow_sub_one_of_lt_two_pow good]

/-- Modular arithmetic is intentional. No intermediate signed-fit premise. -/
theorem eval_correct {a : ABI} {c : Cert} {b : Block} {x : Point}
    (v : Valid b a c) (hx : InRange a x) : evalBlock b a x = spec a.gate x := by
  obtain ⟨lay, cc, ww, mask, u, k, dl, dh, bl, bh⟩ := v
  have low : 0 ≤ upper x + c.bias := by omega
  have high : upper x + c.bias < (2 : Int)^c.width := by omega
  have small : (2 : Int)^c.width ≤ 67108864 := by rcases ww with h | h <;> rw [h] <;> decide
  have lhs : (word (upper x + c.bias)).toInt = upper x + c.bias :=
    BitVec.toInt_ofInt_eq_self (by decide) (by change -2147483648 ≤ _; omega)
      (by change _ < 2147483648; omega)
  have rhs : (word (x.k + c.bias)).toInt = x.k + c.bias :=
    BitVec.toInt_ofInt_eq_self (by decide) (by change -2147483648 ≤ _; omega)
      (by change _ < 2147483648; omega)
  simp only [evalBlock, lay, ite_true, cc, mask, u, k, word, BitVec.sub_eq_add_neg,
    ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← Int.sub_eq_add_neg]
  change setcc (tag a.gate) (word (upper x + c.bias) &&& BitVec.ofNat 32 (2^c.width - 1))
    (word (x.k + c.bias)) = _
  rw [mask_exact ww low high]
  cases a.gate
  · change decide ((word (x.k + c.bias)).toInt < (word (upper x + c.bias)).toInt) =
      decide (x.k < upper x)
    rw [lhs, rhs]
    exact decide_eq_decide.mpr (by omega)
  · change decide ((word (x.k + c.bias)).toInt ≤ (word (upper x + c.bias)).toInt) =
      decide (x.k ≤ upper x)
    rw [lhs, rhs]
    exact decide_eq_decide.mpr (by omega)

theorem checked_point {bs : Bytes} {a : ABI} {c : Cert} {x : Point}
    (hc : CheckBlock bs a c = true) (hx : InRange a x) :
    run bs a x = some (spec a.gate x) := by
  unfold CheckBlock at hc
  unfold run
  cases dec : decode bs with
  | none => rw [dec] at hc; contradiction
  | some b =>
    rw [dec] at hc
    have hv : Valid b a c := of_decide_eq_true hc
    exact congrArg some (eval_correct hv hx)

/- The wrapper sees only endpoints. The true integer point is a ghost for
   stating refinement. The two calls do not inspect or recompute that point. -/
structure Box where
  lo : Point
  hi : Point

def left (b : Box) : Point := ⟨b.lo.h,b.hi.n,b.lo.t,b.hi.k⟩
def right (b : Box) : Point := ⟨b.hi.h,b.lo.n,b.hi.t,b.lo.k⟩

abbrev Inside (b : Box) (x : Point) :=
  b.lo.h ≤ x.h ∧ x.h ≤ b.hi.h ∧ b.lo.n ≤ x.n ∧ x.n ≤ b.hi.n ∧
  b.lo.t ≤ x.t ∧ x.t ≤ b.hi.t ∧ b.lo.k ≤ x.k ∧ x.k ≤ b.hi.k

abbrev Lanes (x : Point) :=
  -2147483648 ≤ x.h ∧ x.h ≤ 2147483647 ∧ -2147483648 ≤ x.n ∧ x.n ≤ 2147483647 ∧
  -2147483648 ≤ x.t ∧ x.t ≤ 2147483647

abbrev Admitted (a : ABI) (b : Box) (x : Point) :=
  Inside b x ∧ Lanes b.lo ∧ Lanes b.hi ∧ InRange a (left b) ∧ InRange a (right b)

def merge (l r : Bool) : Option Bool := if l = r then some l else none

def RunsTo (bs : Bytes) (a : ABI) (b : Box) (r : Option Bool) : Prop :=
  ∃ l h, run bs a (left b) = some l ∧ run bs a (right b) = some h ∧ r = merge l h

theorem unanimous {b : Box} {x : Point} (g : Gate) (hx : Inside b x)
    (agree : spec g (left b) = spec g (right b)) :
    spec g (left b) = spec g x := by
  cases g <;> simp only [spec, left, right, upper] at agree ⊢ <;>
    apply decide_eq_decide.mpr <;> have hh := decide_eq_decide.mp agree <;>
    unfold Inside at hx <;> omega

theorem accepted_refines {bs : Bytes} {a : ABI} {c : Cert} {b : Box} {x : Point}
    (hc : CheckBlock bs a c = true) (hx : Admitted a b x) :
    ∀ r, RunsTo bs a b r → r = none ∨ r = some (spec a.gate x) := by
  obtain ⟨inb, _, _, lo, hi⟩ := hx
  rintro r ⟨l, h, hl, hh, rfl⟩
  rw [checked_point hc lo] at hl
  rw [checked_point hc hi] at hh
  cases Option.some.inj hl
  cases Option.some.inj hh
  unfold merge
  split
  · next agree => exact Or.inr (congrArg some (unanimous _ inb agree))
  · exact Or.inl rfl

/-- Necessity for any answer based on this rectangular information alone.
    Points need not be realizable by one fixed codebook. -/
theorem ambiguity_forces_abstention {b : Box} {x : Point} (g : Gate)
    (hx : Inside b x) (bad : spec g (left b) ≠ spec g (right b))
    (r : Option Bool) (safe : ∀ y, Inside b y → r = none ∨ r = some (spec g y)) :
    r = none := by
  have l := safe (left b) (by unfold Inside left at *; dsimp; omega)
  have h := safe (right b) (by unfold Inside right at *; dsimp; omega)
  rcases l with a | a
  · exact a
  rcases h with e | e
  · exact e
  exact False.elim (bad (Option.some.inj (a.symm.trans e)))

theorem total_run {bs : Bytes} {a : ABI} {c : Cert} {b : Box} {x : Point}
    (hc : CheckBlock bs a c = true) (hx : Admitted a b x) :
    RunsTo bs a b (merge (spec a.gate (left b)) (spec a.gate (right b))) :=
  ⟨_, _, checked_point hc hx.2.2.2.1, checked_point hc hx.2.2.2.2, rfl⟩

theorem all_rows_covered {bs : Bytes} {a : ABI} {c : Cert} {x : Point}
    (hc : CheckBlock bs a c = true) (dim : a.d ≤ 1024) (hx : Legal a.d x) :
    Admitted a ⟨x,x⟩ x ∧ RunsTo bs a ⟨x,x⟩ (some (spec a.gate x)) := by
  have r := legal_range (a := a) hx
  have p := checked_point hc r
  obtain ⟨⟨_, le, row⟩, _⟩ := hx
  have hr := row_bounds row
  have lanes : Lanes x := by unfold Lanes; omega
  exact ⟨⟨by unfold Inside; dsimp; omega, lanes, lanes, r, r⟩,
    ⟨_, _, p, p, by simp [merge]⟩⟩

def down (s p : Int) := s * (p / s)
def up (s p : Int) := -(s * (-p / s))

theorem outward {s l x h : Int} (hs : 0 < s) (hl : l ≤ x) (hh : x ≤ h) :
    down s l ≤ x ∧ x ≤ up s h := by
  have a := Int.mul_ediv_self_le (x := l) (k := s) (by omega)
  have b := Int.mul_ediv_self_le (x := -h) (k := s) (by omega)
  unfold down up
  omega

/- Integer model of just the reassociated binary32 pre-sum, RNE, for
   |z| ≤ 2^25. Above 2^24 the adjacent grid spacing is two. -/
def round24 (z : Int) : Int :=
  if -16777216 ≤ z ∧ z ≤ 16777216 then z
  else if z % 4 = 1 then z-1 else if z % 4 = 3 then z+1 else z

theorem presum_exact {d : Int} {x : Point} (h : Legal d x) (hd : d ≤ 520) :
    round24 (2*x.h + x.t) = 2*x.h + x.t := by
  obtain ⟨⟨_, _, row⟩, _⟩ := h
  have work : ∀ m a b c, Row m a b c → -32258*m ≤ 2*a+c ∧ 2*a+c ≤ 32258*m := by
    intro m a b c r
    induction r with
    | head m v q hm hv hq =>
      have l := Int.mul_le_mul_of_nonneg_left (product_bounds hv hq).1 hm
      have u := Int.mul_le_mul_of_nonneg_left (product_bounds hv hq).2 hm
      omega
    | tail m q hm hq =>
      have a := Int.mul_nonneg hm (square_nonneg q)
      have b := Int.mul_le_mul_of_nonneg_left (product_bounds hq hq).2 hm
      omega
    | join _ _ ih jh => omega
  have bound := work _ _ _ _ row
  unfold round24
  rw [ite_eq_left (by omega)]

def fp : Point := ⟨8387080,8387080,3249,8390328⟩

theorem first_fast_loss :
    Legal 521 fp ∧ spec .cut fp = true ∧
    round24 (2*fp.h + fp.t) - fp.n = fp.k ∧ upper fp = fp.k+1 := by
  have row := Row.join (Row.head 520 127 127 (by decide) (by decide) (by decide))
    (Row.tail 1 57 (by decide) (by decide))
  exact ⟨⟨⟨521, by decide, row⟩, by decide⟩, by decide⟩

/- Concrete loaded images. The last mask byte (offset 18) and condition byte
   (offset 30) are separate one-bit mutation sites. -/
def image (maskHi cc : UInt8) : Bytes :=
  [0x89,0xc8,0x01,0xc8,0x29,0xd0,0x44,0x01,0xc0,
   0x05,0x00,0x0c,0xf4,0x02,0x25,0xff,0xff,0xff,maskHi,
   0x41,0x81,0xc1,0x00,0x0c,0xf4,0x02,0x44,0x39,0xc8,
   0x0f,cc,0xc0,0x0f,0xb6,0xc0,0xc3]

def small : Bytes :=
  [0x89,0xc8,0x01,0xc8,0x29,0xd0,0x44,0x01,0xc0,
   0x05,0x18,0xee,0x7f,0x01,0x25,0xff,0xff,0xff,0x01,
   0x41,0x81,0xc1,0x18,0xee,0x7f,0x01,0x44,0x39,0xc8,
   0x0f,0x9f,0xc0,0x0f,0xb6,0xc0,0xc3]

def strict := image 3 0x9f
def inclusive := image 3 0x9d
def narrow := image 1 0x9f
def unsigned := image 3 0x97
def cut : ABI := ⟨.win,.cut,1024⟩
def seed : ABI := ⟨.win,.seed,1024⟩
def swapped : ABI := ⟨.swapped,.cut,1024⟩
def good : Cert := ⟨26,49548288⟩
def unitWin : Point := ⟨1,1,0,0⟩
def zero : Point := ⟨0,0,0,0⟩

theorem coverage :
    CheckBlock strict cut good = true ∧ CheckBlock inclusive seed good = true ∧
    CheckBlock small ⟨.win,.cut,520⟩ ⟨25,25161240⟩ = true ∧
    CheckBlock small ⟨.win,.cut,521⟩ ⟨25,25161240⟩ = false ∧
    run strict cut zero = some false ∧ run inclusive seed zero = some true ∧
    run strict cut unitWin = some true ∧
    run strict cut ⟨-16516096,16516096,0,0⟩ = some false ∧
    run strict cut ⟨16516096,16516096,0,16516095⟩ = some true := by decide

theorem smallest_lost_winner :
    Legal 1 unitWin ∧ upper unitWin = 1 ∧ spec .cut unitWin = true ∧
    run narrow cut unitWin = some false ∧ CheckBlock narrow cut good = false ∧
    CheckBlock narrow cut ⟨25,49548288⟩ = false ∧
    ∀ x : Point, 0 ≤ x.k → spec .cut x = true → 1 ≤ upper x := by
  have row := Row.head 1 1 1 (by decide) (by decide) (by decide)
  refine ⟨⟨⟨1, by decide, row⟩, by decide⟩, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  intro x k ok
  have : x.k < upper x := of_decide_eq_true ok
  omega

theorem tie_mutation :
    CheckBlock inclusive cut good = false ∧ run inclusive cut zero = some true ∧
    spec .cut zero = false ∧ CheckBlock strict seed good = false ∧
    run strict seed ⟨0,0,1,1⟩ = some false ∧ spec .seed ⟨0,0,1,1⟩ = true := by decide

/-- Rows A=(0,1), B=(1,0), q=(1,1), prefix length one. Eight filler rows
    (-1,0) fail their cuts. Under either mask B survives. With ten rows
    the engine compacts exactly when fewer than two survive. -/
def firstWins (bs : Bytes) : Bool :=
  let keepA := run bs seed ⟨0,0,1,1⟩ == some true
  let keepB := run bs seed ⟨1,1,1,1⟩ == some true
  let count := keepA.toNat + keepB.toNat
  if count < 10/5 then keepA else true

theorem incumbent_reversal :
    upper ⟨0,0,1,0⟩ = 1 ∧ upper ⟨1,1,1,0⟩ = 2 ∧ upper ⟨-1,1,1,0⟩ = -2 ∧
    2*(0*1+1*1 : Int)-(0*0+1*1) = 1 ∧ 2*(1*1+0*1 : Int)-(1*1+0*0) = 1 ∧
    run inclusive seed ⟨1,1,1,1⟩ = some true ∧ run strict seed ⟨1,1,1,1⟩ = some true ∧
    firstWins inclusive = true ∧ firstWins strict = false := by decide

theorem abi_mutation :
    CheckBlock strict swapped good = false ∧
    run strict swapped ⟨-1,1,0,0⟩ = some true ∧ spec .cut ⟨-1,1,0,0⟩ = false := by decide

/-- This separating example uses the wider signed scalar contract. -/
theorem signed_mutation :
    CheckBlock unsigned cut good = false ∧
    run unsigned cut ⟨0,0,0,-49548289⟩ = some false ∧
    run strict cut ⟨0,0,0,-49548289⟩ = some true ∧
    spec .cut ⟨0,0,0,-49548289⟩ = true := by decide

def uncertain : Box := ⟨zero, ⟨0,0,up 2 1,0⟩⟩
def lastTick : Point := ⟨0,0,1,0⟩

theorem rounding_mutation :
    Admitted cut uncertain lastTick ∧ RunsTo strict cut uncertain none ∧
    ¬ Inside ⟨zero,zero⟩ lastTick ∧ RunsTo strict cut ⟨zero,zero⟩ (some false) ∧
    spec .cut lastTick = true := by
  exact ⟨by decide, ⟨false,true,by decide,by decide,by decide⟩, by decide,
    ⟨false,false,by decide,by decide,by decide⟩, by decide⟩

def wrapPoint : Point := ⟨2000000000,2000000000,-1999999999,0⟩
def outlier : Point := ⟨0,0,67108865,1⟩

theorem intermediate_wrap :
    Admitted cut ⟨wrapPoint,wrapPoint⟩ wrapPoint ∧
    (word wrapPoint.h + word wrapPoint.h).toInt = -294967296 ∧
    run strict cut wrapPoint = some true ∧ upper wrapPoint = 1 := by decide

theorem missing_range :
    CheckBlock strict cut good = true ∧ Lanes outlier ∧ ¬ InRange cut outlier ∧
    run strict cut outlier = some false ∧ spec .cut outlier = true := by decide

/-- Two checked realizations, even with different code and certificates,
    give the same exact point answer for identical mathematical inputs. -/
theorem hot_eq_cold {hot cold : Bytes} {a : ABI} {u v : Cert} {x : Point}
    (hh : CheckBlock hot a u = true) (hc : CheckBlock cold a v = true)
    (hx : Legal a.d x) : run hot a x = run cold a x := by
  have r := legal_range (a := a) hx
  rw [checked_point hh r, checked_point hc r]

#eval IO.println ("M21_BYTES=" ++ toString
  ([strict,inclusive,small,narrow,unsigned].map (List.map UInt8.toNat)))
#print axioms product_bounds
#print axioms square_nonneg
#print axioms single
#print axioms row_bounds
#print axioms full_score_safe
#print axioms recover
#print axioms collision
#print axioms enough
#print axioms impossible
#print axioms first_collision
#print axioms sharp_width
#print axioms legal_range
#print axioms mask_exact
#print axioms eval_correct
#print axioms checked_point
#print axioms unanimous
#print axioms accepted_refines
#print axioms ambiguity_forces_abstention
#print axioms total_run
#print axioms all_rows_covered
#print axioms outward
#print axioms presum_exact
#print axioms first_fast_loss
#print axioms coverage
#print axioms smallest_lost_winner
#print axioms tie_mutation
#print axioms incumbent_reversal
#print axioms abi_mutation
#print axioms signed_mutation
#print axioms rounding_mutation
#print axioms intermediate_wrap
#print axioms missing_range
#print axioms hot_eq_cold
end M21
