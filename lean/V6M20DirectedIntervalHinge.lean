import Init

/-!
V6-M20. Exact rational semantics for finite binary32 and bfloat16 endpoints.
The search uses padded codes only as comparison sentinels. No saturation.
-/
set_option autoImplicit false
namespace V6M20

inductive Fmt where
  | fp32 | bf16
  deriving DecidableEq

open Fmt

def frac : Fmt → Nat | fp32 => 23 | bf16 => 7
def block (f : Fmt) := 2 ^ frac f
def last (f : Fmt) := 255 * block f - 1

/-- Positive magnitude code in units of the minimum positive subnormal. -/
def units (b i : Nat) : Nat :=
  if i / b = 0 then i % b else (b + i % b) * 2 ^ (i / b - 1)

def mag (f : Fmt) (i : Nat) : Rat :=
  (units (block f) i : Rat) / (2 : Rat) ^ (126 + frac f)

def Enc (f : Fmt) (z : Rat) : Prop :=
  ∃ i, i ≤ last f ∧ (z = mag f i ∨ z = -mag f i)

structure I where
  lo : Rat
  hi : Rat
  deriving DecidableEq

def Has (a : I) (x : Rat) := a.lo ≤ x ∧ x ≤ a.hi
def Bounded (f : Fmt) (x : Rat) := -mag f (last f) ≤ x ∧ x ≤ mag f (last f)

structure Tight (f : Fmt) (x : Rat) (a : I) : Prop where
  has : Has a x
  finite : Enc f a.lo ∧ Enc f a.hi
  down : ∀ z, Enc f z → z ≤ x → z ≤ a.lo
  up : ∀ z, Enc f z → x ≤ z → a.hi ≤ z

theorem units_strict {b i j : Nat} (hb : 0 < b) (h : i < j) : units b i < units b j := by
  have hm := Nat.mod_lt i hb
  have he : i / b ≤ j / b := Nat.div_le_div_right (Nat.le_of_lt h)
  unfold units
  by_cases eq : i / b = j / b
  · have hi := Nat.div_add_mod i b
    rw [eq] at hi
    have hj := Nat.div_add_mod j b
    have r : i % b < j % b := by omega
    rw [eq]
    split
    · exact r
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
  · have hl : i / b < j / b := Nat.lt_of_le_of_ne he eq
    rw [ite_eq_right (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hl))]
    split
    · exact Nat.lt_of_lt_of_le (show i % b < b + j % b by omega)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    · have e : i / b - 1 + 1 ≤ j / b - 1 := by
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by assumption))]
        exact Nat.le_sub_one_of_lt hl
      calc
        _ < (b * 2) * 2 ^ (i / b - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
        _ = b * 2 ^ (i / b - 1 + 1) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2]
        _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) e)

theorem mag_strict (f : Fmt) {i j : Nat} (h : i < j) : mag f i < mag f j := by
  unfold mag
  apply Rat.mul_lt_mul_of_pos_right
  · exact Rat.natCast_lt_natCast.mpr (units_strict (Nat.pow_pos (by decide)) h)
  · exact Rat.inv_pos.mpr (Rat.pow_pos (by decide))

theorem mag_mono (f : Fmt) {i j : Nat} (h : i ≤ j) : mag f i ≤ mag f j := by
  rcases Nat.eq_or_lt_of_le h with rfl | hs
  · exact Rat.le_refl
  · exact Rat.le_of_lt (mag_strict f hs)

theorem mag_zero (f : Fmt) : mag f 0 = 0 := by simp [mag, units, Rat.div_def]

theorem mag_nonneg (f : Fmt) (i : Nat) : 0 ≤ mag f i := by
  rw [← mag_zero f]
  exact mag_mono f (Nat.zero_le _)

def seek (f : Fmt) (x : Rat) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i =>
    let m := i + 2^n
    seek f x n (if mag f m ≤ x then m else i)

theorem seek_cell (f : Fmt) (x : Rat) (n i : Nat)
    (hl : mag f i ≤ x) (hu : x < mag f (i + 2^n)) :
    let k := seek f x n i
    mag f k ≤ x ∧ x < mag f (k+1) := by
  induction n generalizing i with
  | zero => exact ⟨hl,hu⟩
  | succ n ih =>
    simp only [seek]
    split
    · apply ih _ (by assumption)
      rw [Nat.pow_succ] at hu
      rwa [show i + 2^n + 2^n = i + 2^n * 2 by omega]
    · exact ih _ hl (Rat.not_le.mp (by assumption))

def posRound (f : Fmt) (x : Rat) : I :=
  let k := seek f x (frac f + 8) 0
  let a := mag f k
  ⟨a, if x ≤ a then a else mag f (k+1)⟩

theorem pos_tight (f : Fmt) (x : Rat) (hx : 0 ≤ x) (hc : x ≤ mag f (last f)) :
    Tight f x (posRound f x) := by
  have hmax : last f < 0 + 2 ^ (frac f + 8) := by cases f <;> decide
  have ht := mag_strict f hmax
  have hu : x < mag f (0 + 2 ^ (frac f + 8)) := by
    apply Rat.not_le.mp
    exact fun h => Rat.not_le.mpr ht (Rat.le_trans h hc)
  let k := seek f x (frac f + 8) 0
  obtain ⟨hl,hr⟩ : mag f k ≤ x ∧ x < mag f (k+1) :=
    seek_cell f x _ 0 (by rwa [mag_zero]) hu
  have hk : k ≤ last f := by
    apply Nat.le_of_not_gt
    exact fun h => Rat.not_le.mpr (mag_strict f h) (Rat.le_trans hl hc)
  have left : Enc f (mag f k) := ⟨k,hk,Or.inl rfl⟩
  change Tight f x ⟨mag f k, if x ≤ mag f k then mag f k else mag f (k+1)⟩
  refine ⟨⟨hl,?_⟩,⟨left,?_⟩,?_,?_⟩ <;> simp only
  · split
    · assumption
    · exact Rat.le_of_lt hr
  · split
    · exact left
    · refine ⟨k+1,?_,Or.inl rfl⟩
      by_cases h : k = last f
      · rw [← h] at hc
        contradiction
      · omega
  · rintro _ ⟨i,_,rfl | rfl⟩ hz
    · apply mag_mono
      apply Nat.le_of_not_gt
      exact fun h => Rat.not_le.mpr hr (Rat.le_trans (mag_mono f h) hz)
    · have hn := Rat.neg_le_neg (mag_nonneg f i)
      rw [Rat.neg_zero] at hn
      exact Rat.le_trans hn (mag_nonneg f k)
  · rintro z ⟨i,_,hi⟩ hz
    split
    · exact Rat.le_trans hl hz
    · rename_i h
      rcases hi with rfl | rfl
      · apply mag_mono
        apply Nat.lt_of_not_ge
        exact fun he => h (Rat.le_trans hz (mag_mono f he))
      · have hn := Rat.neg_le_neg (mag_nonneg f i)
        rw [Rat.neg_zero] at hn
        exact False.elim (h (Rat.le_trans hz (Rat.le_trans hn (mag_nonneg f k))))

def flip (a : I) : I := ⟨-a.hi,-a.lo⟩

theorem enc_neg {f : Fmt} {x : Rat} (h : Enc f x) : Enc f (-x) := by
  obtain ⟨k,hk,rfl | rfl⟩ := h
  · exact ⟨k,hk,Or.inr rfl⟩
  · exact ⟨k,hk,Or.inl (Rat.neg_neg _)⟩

theorem flip_tight {f : Fmt} {x : Rat} {a : I} (h : Tight f (-x) a) :
    Tight f x (flip a) := by
  refine ⟨⟨Rat.neg_le_iff.mpr h.has.2, Rat.le_neg_iff.mpr h.has.1⟩,
    ⟨enc_neg h.finite.2,enc_neg h.finite.1⟩,?_,?_⟩
  · exact fun z hz he => Rat.le_neg_iff.mpr (h.up (-z) (enc_neg hz) (Rat.neg_le_neg he))
  · exact fun z hz he => Rat.neg_le_iff.mpr (h.down (-z) (enc_neg hz) (Rat.neg_le_neg he))

def directed (f : Fmt) (x : Rat) : I :=
  if 0 ≤ x then posRound f x else flip (posRound f (-x))

theorem directed_tight (f : Fmt) (x : Rat) (h : Bounded f x) :
    Tight f x (directed f x) := by
  unfold directed
  split
  · exact pos_tight f x (by assumption) h.2
  · have hneg := Rat.neg_le_neg (Rat.le_of_lt (Rat.not_le.mp (by assumption : ¬ 0 ≤ x)))
    rw [Rat.neg_zero] at hneg
    exact flip_tight (pos_tight f (-x) hneg (Rat.neg_le_iff.mp h.1))

theorem directed_iff (f : Fmt) (x z : Rat) (h : Bounded f x) (hz : Enc f z) :
    (z ≤ (directed f x).lo ↔ z ≤ x) ∧ ((directed f x).hi ≤ z ↔ x ≤ z) := by
  have ht := directed_tight f x h
  exact ⟨⟨fun he => Rat.le_trans he ht.has.1, ht.down z hz⟩,
         ⟨Rat.le_trans ht.has.2, ht.up z hz⟩⟩

/-- Invalid ranges and unrepresentable outer endpoints cannot produce a certificate. -/
def pack (f : Fmt) (a : I) : Option I :=
  if -mag f (last f) ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ mag f (last f) then
    some ⟨(directed f a.lo).lo, (directed f a.hi).hi⟩
  else none

def Safe (f : Fmt) (a : I) (x : Rat) := Has a x ∧ Enc f a.lo ∧ Enc f a.hi

theorem pack_safe {f : Fmt} {a b : I} {x : Rat} (h : Has a x) (e : pack f a = some b) :
    Safe f b x := by
  unfold pack at e
  split at e
  · rename_i hb
    have l := directed_tight f a.lo ⟨hb.1,Rat.le_trans hb.2.1 hb.2.2⟩
    have r := directed_tight f a.hi ⟨Rat.le_trans hb.1 hb.2.1,hb.2.2⟩
    cases e
    exact ⟨⟨Rat.le_trans l.has.1 h.1,Rat.le_trans h.2 r.has.2⟩,l.finite.1,r.finite.2⟩
  · contradiction

theorem pack_minimal {f : Fmt} {a b c : I} (e : pack f a = some b)
    (hc : Enc f c.lo ∧ Enc f c.hi) :
    c.lo ≤ b.lo ∧ b.hi ≤ c.hi ↔ c.lo ≤ a.lo ∧ a.hi ≤ c.hi := by
  unfold pack at e
  split at e
  · rename_i h
    cases e
    exact and_congr (directed_iff f a.lo _ ⟨h.1,Rat.le_trans h.2.1 h.2.2⟩ hc.1).1
      (directed_iff f a.hi _ ⟨Rat.le_trans h.1 h.2.1,h.2.2⟩ hc.2).2
  · contradiction

def plus (a b : I) : I := ⟨a.lo+b.lo,a.hi+b.hi⟩
def minus (a b : I) : I := ⟨a.lo-b.hi,a.hi-b.lo⟩
def positive (a : I) : I := ⟨max 0 a.lo,max 0 a.hi⟩
def reciprocal (a : I) : I := ⟨a.hi⁻¹,a.lo⁻¹⟩

def times (a b : I) : I :=
  let ll := a.lo*b.lo
  let lh := a.lo*b.hi
  let hl := a.hi*b.lo
  let hh := a.hi*b.hi
  ⟨min (min ll lh) (min hl hh), max (max ll lh) (max hl hh)⟩

theorem plus_has {a b : I} {x y : Rat} (ha : Has a x) (hb : Has b y) :
    Has (plus a b) (x+y) := by unfold Has plus at *; grind

theorem minus_has {a b : I} {x y : Rat} (ha : Has a x) (hb : Has b y) :
    Has (minus a b) (x-y) := by unfold Has minus at *; grind

theorem positive_has {a : I} {x : Rat} (ha : Has a x) :
    Has (positive a) (max 0 x) := by unfold Has positive at *; grind

theorem inv_anti {x y : Rat} (hx : 0 < x) (h : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  have hy : 0 < y := by grind
  apply Rat.le_of_mul_le_mul_right _ hx
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hx), ← Rat.inv_mul_cancel _ (Rat.ne_of_gt hy)]
  exact Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.inv_pos.mpr hy))

theorem reciprocal_has {a : I} {x : Rat} (h : 0 < a.lo) (ha : Has a x) :
    Has (reciprocal a) x⁻¹ :=
  ⟨inv_anti (by unfold Has at ha; grind) ha.2,inv_anti h ha.1⟩

theorem scale_has {l u x : Rat} (y : Rat) (hl : l ≤ x) (hu : x ≤ u) :
    min (l*y) (u*y) ≤ x*y ∧ x*y ≤ max (l*y) (u*y) := by
  rcases Rat.nonneg_total y with h | h
  · have a := Rat.mul_le_mul_of_nonneg_right hl h
    have b := Rat.mul_le_mul_of_nonneg_right hu h
    grind
  · have a := Rat.mul_le_mul_of_nonneg_right hl h
    have b := Rat.mul_le_mul_of_nonneg_right hu h
    simp only [Rat.mul_neg] at a b
    grind

theorem times_has {a b : I} {x y : Rat} (ha : Has a x) (hb : Has b y) :
    Has (times a b) (x*y) := by
  have l := scale_has a.lo hb.1 hb.2
  have u := scale_has a.hi hb.1 hb.2
  rw [Rat.mul_comm _ a.lo, Rat.mul_comm _ a.lo, Rat.mul_comm _ a.lo] at l
  rw [Rat.mul_comm _ a.hi, Rat.mul_comm _ a.hi, Rat.mul_comm _ a.hi] at u
  have h := scale_has y ha.1 ha.2
  unfold Has times
  dsimp only
  grind

/-- Literals use storage format s. Every arithmetic node uses working format f. -/
inductive E where
  | lit (x : Rat)
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)
  | inv (a : E)
  | pos (a : E)

open E

def value : E → Rat
  | lit x => x
  | add a b => value a + value b
  | sub a b => value a - value b
  | mul a b => value a * value b
  | inv a => (value a)⁻¹
  | pos a => max 0 (value a)

def binary (f : Fmt) (op : I → I → I) : Option I → Option I → Option I
  | some a, some b => pack f (op a b)
  | _, _ => none

def bounds (s f : Fmt) : E → Option I
  | lit x => pack s ⟨x,x⟩
  | add a b => binary f plus (bounds s f a) (bounds s f b)
  | sub a b => binary f minus (bounds s f a) (bounds s f b)
  | mul a b => binary f times (bounds s f a) (bounds s f b)
  | inv a => (bounds s f a).bind fun i =>
      if 0 < i.lo then pack f (reciprocal i) else none
  | pos a => (bounds s f a).bind fun i => pack f (positive i)

theorem binary_has {f : Fmt} {op : I → I → I} {a b : Option I} {x y z : Rat}
    (ha : ∀ i, a = some i → Has i x) (hb : ∀ i, b = some i → Has i y)
    (step : ∀ {i j}, Has i x → Has j y → Has (op i j) z)
    (c : I) (e : binary f op a b = some c) : Has c z := by
  cases a <;> cases b <;> try contradiction
  exact (pack_safe (step (ha _ rfl) (hb _ rfl)) e).1

theorem bounds_contains (s f : Fmt) (a : E) :
    ∀ i, bounds s f a = some i → Has i (value a) := by
  induction a with
  | lit x => exact fun _ e => (pack_safe (a := ⟨x,x⟩) ⟨Rat.le_refl,Rat.le_refl⟩ e).1
  | add a b ha hb => exact binary_has ha hb plus_has
  | sub a b ha hb => exact binary_has ha hb minus_has
  | mul a b ha hb => exact binary_has ha hb times_has
  | inv a ha =>
    intro i e
    rw [bounds, Option.bind_eq_some_iff] at e
    obtain ⟨j,hj,h⟩ := e
    split at h
    · exact (pack_safe (reciprocal_has (by assumption) (ha j hj)) h).1
    · contradiction
  | pos a ha =>
    intro i e
    rw [bounds, Option.bind_eq_some_iff] at e
    obtain ⟨j,hj,h⟩ := e
    exact (pack_safe (positive_has (ha j hj)) h).1

/-- Left folds fix the reduction tree. Squaring intersects the product with [0,∞). -/
def sq (a : E) := pos (mul a a)
def sumE {n : Nat} (a : Fin n → E) :=
  (List.finRange n).foldl (fun t i => add t (a i)) (lit 0)
def sumQ {n : Nat} (a : Fin n → Rat) :=
  (List.finRange n).foldl (fun t i => t + a i) 0

theorem value_sq (a : E) : value (sq a) = value a * value a := by
  have h : 0 ≤ value a * value a := by
    rcases Rat.nonneg_total (value a) with h | h
    · exact Rat.mul_nonneg h h
    · have e := Rat.mul_nonneg h h
      rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at e
  exact ite_eq_left h

theorem value_fold {n : Nat} (a : Fin n → E) (l : List (Fin n)) (v : E) :
    value (l.foldl (fun t i => add t (a i)) v) =
      l.foldl (fun t i => t + value (a i)) (value v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => exact ih (add v (a i))

theorem value_sum {n : Nat} (a : Fin n → E) :
    value (sumE a) = sumQ (fun i => value (a i)) := value_fold a _ _

variable {d r : Nat}

/-- Supplied precision weights, arbitrary normal and tangent dimensions. -/
def weighted (q : Fin d → Rat) (c w : Fin r → Rat) (R : Rat) :=
  add (sumE fun i => sq (lit (q i)))
      (pos (sub (sumE fun j => mul (lit (w j)) (sq (lit (c j)))) (sq (lit R))))

theorem weighted_contains (s f : Fmt) (q : Fin d → Rat) (c w : Fin r → Rat) (R : Rat)
    (i : I) (h : bounds s f (weighted q c w R) = some i) :
    Has i (sumQ (fun k => q k * q k) +
      max 0 (sumQ (fun j => w j * (c j * c j)) - R*R)) := by
  have a := bounds_contains _ _ _ _ h
  simpa only [weighted,value_sum,value_sq,value] using a

/-- Frozen engine fit. No orthonormality assumption is needed for arithmetic. -/
structure Fit (d r : Nat) where
  center : Fin d → Rat
  basis : Fin d → Fin r → Rat
  scale : Fin r → Rat
  radius : Rat

def tube (m : Fit d r) (x : Fin d → Rat) (slack : Rat) : E :=
  let y := fun i => sub (lit (x i)) (lit (m.center i))
  let c := fun j => sumE fun i => mul (lit (m.basis i j)) (y i)
  let q := fun i => sub (y i) (sumE fun j => mul (lit (m.basis i j)) (c j))
  let a := sumE fun i => sq (q i)
  let b := sumE fun j => sq (mul (c j) (inv (lit (m.scale j))))
  add a (pos (sub b (sq (mul (lit slack) (lit m.radius)))))

def reference (m : Fit d r) (x : Fin d → Rat) (slack : Rat) : Rat :=
  let y := fun i => x i - m.center i
  let c := fun j => sumQ fun i => m.basis i j * y i
  let q := fun i => y i - sumQ fun j => m.basis i j * c j
  let a := sumQ fun i => q i * q i
  let b := sumQ fun j => (c j / m.scale j) * (c j / m.scale j)
  a + max 0 (b - (slack*m.radius)*(slack*m.radius))

theorem value_tube (m : Fit d r) (x : Fin d → Rat) (slack : Rat) :
    value (tube m x slack) = reference m x slack := by
  simp only [tube,reference,value_sum,value_sq,value,Rat.div_def]

theorem directed_hinge_contains (s f : Fmt) (m : Fit d r) (x : Fin d → Rat) (slack : Rat)
    (i : I) (h : bounds s f (tube m x slack) = some i) :
    Has i (reference m x slack) := by
  rw [← value_tube]
  exact bounds_contains _ _ _ _ h

/-- true = certified inside, false = strictly outside, none = unresolved. -/
def gate : Option I → Option I → Option Bool
  | some a, some t =>
    if a.hi ≤ t.lo then some true else if t.hi < a.lo then some false else none
  | _, _ => none

def Valid (a : I) := a.lo ≤ a.hi

theorem gate_inside_iff (a t : I) (ha : Valid a) (ht : Valid t) :
    gate (some a) (some t) = some true ↔ ∀ x y, Has a x → Has t y → x ≤ y := by
  constructor
  · intro h x y hx hy
    rw [gate] at h
    split at h
    · exact Rat.le_trans hx.2 (Rat.le_trans (by assumption) hy.1)
    · split at h <;> contradiction
  · intro h
    have e := h a.hi t.lo ⟨ha,Rat.le_refl⟩ ⟨Rat.le_refl,ht⟩
    simp [gate,e]

theorem gate_outside_iff (a t : I) (ha : Valid a) (ht : Valid t) :
    gate (some a) (some t) = some false ↔ ∀ x y, Has a x → Has t y → y < x := by
  constructor
  · intro h x y hx hy
    rw [gate] at h
    unfold Has at *
    split at h
    · contradiction
    · split at h
      · grind
      · contradiction
  · intro h
    have e := h a.lo t.hi ⟨Rat.le_refl,ha⟩ ⟨ht,Rat.le_refl⟩
    have hn : ¬ a.hi ≤ t.lo := by unfold Valid at *; grind
    simp [gate,e,hn]

theorem ambiguous_iff (a t : I) (ha : Valid a) (ht : Valid t) :
    gate (some a) (some t) = none ↔
      (∃ x y, Has a x ∧ Has t y ∧ x ≤ y) ∧ (∃ x y, Has a x ∧ Has t y ∧ y < x) := by
  constructor
  · intro h
    rw [gate] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · exact ⟨⟨a.lo,t.hi,⟨Rat.le_refl,ha⟩,⟨ht,Rat.le_refl⟩,Rat.not_lt.mp (by assumption)⟩,
               ⟨a.hi,t.lo,⟨ha,Rat.le_refl⟩,⟨Rat.le_refl,ht⟩,Rat.not_le.mp (by assumption)⟩⟩
  · rintro ⟨⟨x,y,hx,hy,hxy⟩,⟨z,u,hz,hu,hzu⟩⟩
    cases h : gate (some a) (some t) with
    | none => rfl
    | some b =>
      cases b
      · exact False.elim (Rat.not_lt.mpr hxy ((gate_outside_iff a t ha ht).mp h x y hx hy))
      · exact False.elim (Rat.not_le.mpr hzu ((gate_inside_iff a t ha ht).mp h z u hz hu))

/-- The threshold is stored outward too. No successful branch on a failed operation. -/
theorem gate_sound (s f : Fmt) (a : E) (tau : Rat) (b : Bool)
    (h : gate (bounds s f a) (bounds s f (lit tau)) = some b) :
    (b = true → value a ≤ tau) ∧ (b = false → tau < value a) := by
  cases ha : bounds s f a with
  | none => rw [ha] at h; contradiction
  | some i =>
    cases ht : bounds s f (lit tau) with
    | none => rw [ha,ht] at h; contradiction
    | some j =>
      rw [ha,ht] at h
      have hi := bounds_contains _ _ _ _ ha
      have hj := bounds_contains _ _ _ _ ht
      have vi : Valid i := Rat.le_trans hi.1 hi.2
      have vj : Valid j := Rat.le_trans hj.1 hj.2
      constructor
      · rintro rfl
        exact (gate_inside_iff i j vi vj).mp h _ _ hi hj
      · rintro rfl
        exact (gate_outside_iff i j vi vj).mp h _ _ hi hj

theorem shell_no_false_admission (s f : Fmt) (m : Fit d r) (x : Fin d → Rat)
    (slack tau : Rat) (h : tau < reference m x slack) :
    gate (bounds s f (tube m x slack)) (bounds s f (lit tau)) ≠ some true := by
  intro e
  rw [← value_tube] at h
  exact Rat.not_le.mpr h ((gate_sound s f _ _ _ e).1 rfl)

theorem enc_range (f : Fmt) (z : Rat) (hz : Enc f z) : Bounded f z := by
  obtain ⟨i,hi,h⟩ := hz
  have hm := mag_mono f hi
  have hn := mag_nonneg f i
  unfold Bounded
  grind

theorem finite_enclosure_iff (f : Fmt) (x : Rat) :
    (∃ a, Safe f a x) ↔ Bounded f x := by
  constructor
  · rintro ⟨a,h,l,u⟩
    exact ⟨Rat.le_trans (enc_range f _ l).1 h.1,Rat.le_trans h.2 (enc_range f _ u).2⟩
  · intro h
    have t := directed_tight f x h
    exact ⟨_,t.has,t.finite⟩

/-- A finite threshold can expose any inward error of the upper enclosure. -/
theorem all_thresholds_iff (x upperBound : Rat) :
    (∀ t : Rat, upperBound ≤ t → x ≤ t) ↔ x ≤ upperBound :=
  ⟨fun h => h _ Rat.le_refl,fun h _ ht => Rat.le_trans h ht⟩

/-- Nearest-even on the nonnegative in-range magnitude, used only for counterexamples. -/
def nearestPos (f : Fmt) (x : Rat) : Rat :=
  let a := posRound f x
  let k := seek f x (frac f + 8) 0
  if x-a.lo < a.hi-x ∨ (x-a.lo = a.hi-x ∧ k%2 = 0) then a.lo else a.hi

def rim (b : Rat) : E :=
  weighted (fun _ : Fin 1 => 1) (fun i : Fin 2 => if i.val = 0 then 1 else b)
    (fun _ => 1) 1

def frame : Fit 2 1 := ⟨fun _ => 0, fun i _ => if i.val = 0 then 1 else 0, fun _ => 1, 1⟩
def row (a : Rat) (i : Fin 2) := if i.val = 0 then a else 1

section Examples
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem format_witness :
    directed fp32 (1 + 1/16777216) = ⟨1,8388609/8388608⟩ ∧
    directed bf16 (-1 - 1/256) = ⟨-129/128,-1⟩ ∧
    directed bf16 (1 / 2^134) = ⟨0,1 / 2^133⟩ ∧
    directed fp32 (-1 / 2^150) = ⟨-1 / 2^149,0⟩ := by decide +kernel

theorem guards_witness :
    pack bf16 ⟨2^128,2^128⟩ = none ∧
    pack fp32 ⟨-2^128,-2^128⟩ = none ∧
    bounds bf16 fp32 (inv (lit (1/2^134))) = none ∧
    gate none (some ⟨1,1⟩) = none := by decide +kernel

/-- All operands up to the single inexact tangent addition are representable.
    Rounding that sum to nearest-even loses the entire positive hinge. -/
theorem fp32_rim_countermodel :
    value (rim (1/4096)) = 16777217/16777216 ∧
    1 + max 0 (nearestPos fp32 (1 + (1/4096)*(1/4096)) - 1) ≤ 1 ∧
    bounds fp32 fp32 (rim (1/4096)) = some ⟨1,8388609/8388608⟩ ∧
    gate (bounds fp32 fp32 (rim (1/4096))) (bounds fp32 fp32 (lit 1)) = none := by
  decide +kernel

theorem bf16_rim_countermodel :
    value (rim (1/16)) = 257/256 ∧
    1 + max 0 (nearestPos bf16 (1 + (1/16)*(1/16)) - 1) ≤ 1 ∧
    bounds bf16 bf16 (rim (1/16)) = some ⟨1,129/128⟩ ∧
    gate (bounds bf16 bf16 (rim (1/16))) (bounds bf16 bf16 (lit 1)) = none := by
  decide +kernel

/-- Uncertainty in the subtracted radius must be reversed. -/
theorem radius_countermodel :
    let a := weighted (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (fun _ => 1) (511/512)
    let b := directed bf16 (511/512)
    1 < value a ∧ 1 + max 0 (1 - b.hi*b.hi) ≤ 1 ∧
    bounds bf16 bf16 a = some ⟨1,129/128⟩ := by decide +kernel

theorem threshold_countermodel :
    let t := directed bf16 (511/512)
    (511/512 : Rat) < 1 ∧ 1 ≤ t.hi ∧ gate (some ⟨1,1⟩) (some t) = none ∧
    gate (some ⟨1,1⟩) (some ⟨1,1⟩) = some true := by decide +kernel

theorem mixed_witness :
    reference frame (row (257/256)) 1 = 66049/65536 ∧
    bounds bf16 fp32 (tube frame (row (257/256)) 1) = some ⟨1,8321/8192⟩ ∧
    gate (some ⟨1,8321/8192⟩) (some ⟨1,1⟩) = none := by decide +kernel

theorem active_witness :
    bounds bf16 fp32 (tube frame (row (-2)) 1) = some ⟨4,4⟩ ∧
    gate (some ⟨4,4⟩) (some ⟨4,4⟩) = some true ∧
    gate (some ⟨4,4⟩) (some ⟨2,3⟩) = some false := by decide +kernel

theorem flat_witness :
    bounds fp32 fp32 (tube frame (row (1/2)) 1) = some ⟨1,1⟩ ∧
    bounds bf16 bf16 (weighted (fun _ : Fin 1 => -1) (fun _ : Fin 1 => 2)
      (fun _ => 1/4) 1) = some ⟨1,1⟩ := by decide +kernel

end Examples
end V6M20

#print axioms V6M20.units_strict
#print axioms V6M20.mag_strict
#print axioms V6M20.mag_mono
#print axioms V6M20.mag_zero
#print axioms V6M20.mag_nonneg
#print axioms V6M20.seek_cell
#print axioms V6M20.pos_tight
#print axioms V6M20.enc_neg
#print axioms V6M20.flip_tight
#print axioms V6M20.directed_tight
#print axioms V6M20.directed_iff
#print axioms V6M20.pack_safe
#print axioms V6M20.pack_minimal
#print axioms V6M20.plus_has
#print axioms V6M20.minus_has
#print axioms V6M20.positive_has
#print axioms V6M20.inv_anti
#print axioms V6M20.reciprocal_has
#print axioms V6M20.scale_has
#print axioms V6M20.times_has
#print axioms V6M20.binary_has
#print axioms V6M20.bounds_contains
#print axioms V6M20.value_sq
#print axioms V6M20.value_fold
#print axioms V6M20.value_sum
#print axioms V6M20.weighted_contains
#print axioms V6M20.value_tube
#print axioms V6M20.directed_hinge_contains
#print axioms V6M20.gate_inside_iff
#print axioms V6M20.gate_outside_iff
#print axioms V6M20.ambiguous_iff
#print axioms V6M20.gate_sound
#print axioms V6M20.shell_no_false_admission
#print axioms V6M20.enc_range
#print axioms V6M20.finite_enclosure_iff
#print axioms V6M20.all_thresholds_iff
#print axioms V6M20.format_witness
#print axioms V6M20.guards_witness
#print axioms V6M20.fp32_rim_countermodel
#print axioms V6M20.bf16_rim_countermodel
#print axioms V6M20.radius_countermodel
#print axioms V6M20.threshold_countermodel
#print axioms V6M20.mixed_witness
#print axioms V6M20.active_witness
#print axioms V6M20.flat_witness
