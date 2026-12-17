import Init

/- V4-M36. Integer lattice shears, signed machine words, and one terminal projection.
   All expression leaves are instantiated. The checker can run before publication. -/
set_option autoImplicit false
namespace M36

def Fits (w : Nat) (x : Int) : Prop :=
  -(2 ^ (w - 1) : Int) ≤ x ∧ x < (2 ^ (w - 1) : Int)

inductive E where
  | lit (x : Int)
  | add (x y : E)
  | sub (x y : E)
  | mul (x y : E)

namespace E

def val : E → Int
  | lit n => n
  | add x y => x.val + y.val
  | sub x y => x.val - y.val
  | mul x y => x.val * y.val

def bits (w : Nat) : E → BitVec w
  | lit n => BitVec.ofInt w n
  | add x y => x.bits w + y.bits w
  | sub x y => x.bits w - y.bits w
  | mul x y => x.bits w * y.bits w

theorem residue (w : Nat) (e : E) : e.bits w = BitVec.ofInt w e.val := by
  induction e with
  | lit => rfl
  | add x y a b => rw [bits, val, a, b, BitVec.ofInt_add]
  | sub x y a b =>
    rw [bits, val, a, b, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
        BitVec.sub_eq_add_neg]
  | mul x y a b => rw [bits, val, a, b, BitVec.ofInt_mul]

def Every (P : E → Prop) : E → Prop
  | lit n => P (lit n)
  | add x y => Every P x ∧ Every P y ∧ P (add x y)
  | sub x y => Every P x ∧ Every P y ∧ P (sub x y)
  | mul x y => Every P x ∧ Every P y ∧ P (mul x y)

def Safe (w : Nat) (e : E) := e.Every (fun z => Fits w z.val)
def Exact (w : Nat) (e : E) := e.Every (fun z => (z.bits w).toInt = z.val)

theorem root {w : Nat} {e : E} (h : e.Safe w) : Fits w e.val := by
  cases e with
  | lit => exact h
  | _ => exact h.2.2

theorem decode {w : Nat} (hw : 0 < w) {e : E} (h : e.Safe w) :
    (e.bits w).toInt = e.val := by
  rw [residue, BitVec.toInt_ofInt_eq_self hw (root h).1 (root h).2]

theorem every_iff {w : Nat} (hw : 0 < w) (e : E) : e.Safe w ↔ e.Exact w := by
  have same : (fun z : E => Fits w z.val) = (fun z : E => (z.bits w).toInt = z.val) := by
    funext z
    apply propext
    constructor
    · intro h
      rw [residue, BitVec.toInt_ofInt_eq_self hw h.1 h.2]
    · intro h
      unfold Fits
      rw [← h]
      exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩
  unfold Safe Exact
  rw [same]

/-- Tight signed interval of *all* nodes of an instantiated trace. -/
def merge (x y : Int × Int) (z : Int) : Int × Int :=
  (min (min x.1 y.1) z, max (max x.2 y.2) z)

def span : E → Int × Int
  | lit n => (n,n)
  | add x y => merge x.span y.span (x.val + y.val)
  | sub x y => merge x.span y.span (x.val - y.val)
  | mul x y => merge x.span y.span (x.val * y.val)

def Inside (w : Nat) (p : Int × Int) :=
  -(2 ^ (w - 1) : Int) ≤ p.1 ∧ p.2 < (2 ^ (w - 1) : Int)

theorem merge_iff (w : Nat) (x y : Int × Int) (z : Int) :
    Inside w (merge x y z) ↔ Inside w x ∧ Inside w y ∧ Fits w z := by
  simp only [Inside, merge, Fits]
  omega

theorem span_iff (w : Nat) (e : E) : Inside w e.span ↔ e.Safe w := by
  unfold Safe
  induction e with
  | lit => exact Iff.rfl
  | _ => simp only [span, merge_iff, Every, val, *]

def check (w : Nat) (e : E) : Bool :=
  decide (-(2 ^ (w - 1) : Int) ≤ e.span.1 ∧ e.span.2 < (2 ^ (w - 1) : Int))

theorem check_iff (w : Nat) (e : E) : e.check w = true ↔ e.Safe w := by
  rw [check, decide_eq_true_eq]
  exact span_iff w e

theorem certified_iff {w : Nat} (hw : 0 < w) (e : E) :
    e.check w = true ↔ e.Exact w := (check_iff w e).trans (every_iff hw e)

end E
open E

/-- Input-coordinate normal form. P(u) = (d*u + b)*u + c. -/
structure Q (α : Type) where
  a : α
  d : α
  b : α
  c : α
  deriving DecidableEq

abbrev Key := Q Int
abbrev Plan := Q E

def Q.map {α β : Type} (f : α → β) (q : Q α) : Q β :=
  ⟨f q.a, f q.d, f q.b, f q.c⟩

def Q.All {α : Type} (P : α → Prop) (q : Q α) : Prop :=
  P q.a ∧ P q.d ∧ P q.b ∧ P q.c

def accept (w : Nat) (q : Plan) : Bool :=
  q.a.check w && q.d.check w && q.b.check w && q.c.check w

theorem accept_iff (w : Nat) (q : Plan) :
    accept w q = true ↔ q.All (Safe w) := by
  simp only [accept, Bool.and_eq_true, check_iff, Q.All, and_assoc]

theorem all_exact {w : Nat} (hw : 0 < w) (q : Plan) :
    accept w q = true ↔ q.All (Exact w) := by
  simp only [accept_iff, Q.All, every_iff hw]

def unpack {w : Nat} (q : Q (BitVec w)) : Key := q.map BitVec.toInt

theorem plan_decode {w : Nat} (hw : 0 < w) {q : Plan} (h : accept w q = true) :
    unpack (q.map (bits w)) = q.map val := by
  obtain ⟨ha,hd,hb,hc⟩ := (accept_iff w q).mp h
  simp only [unpack, Q.map, decode hw ha, decode hw hd, decode hw hb, decode hw hc]

def dbl (d t : Int) : E :=
  let v := mul (lit d) (lit t)
  add v v

def bend (d b t : Int) : E :=
  mul (add (mul (lit d) (lit t)) (lit b)) (lit t)

def lane (x y : Int) (z : E) := add (add (lit x) (lit y)) z

def build (p s : Key) : Plan :=
  ⟨add (lit p.a) (lit s.a), add (lit p.d) (lit s.d),
    lane p.b s.b (dbl s.d p.a), lane p.c s.c (bend s.d s.b p.a)⟩

def fuse (p s : Key) : Key := (build p s).map val
def idle : Key := ⟨0,0,0,0⟩

def act (q : Key) (z : Int × Int) : Int × Int :=
  (z.1 + q.a, z.2 + ((q.d*z.1 + q.b)*z.1 + q.c))

theorem act_fuse (p s : Key) (z : Int × Int) :
    act (fuse p s) z = act s (act p z) := by
  simp only [act, fuse, build, Q.map, lane, dbl, bend, val, Prod.mk.injEq]
  constructor <;> grind

theorem fusion_assoc (p k s : Key) : fuse (fuse p k) s = fuse p (fuse k s) := by
  simp only [fuse, build, Q.map, lane, dbl, bend, val, Q.mk.injEq]
  exact ⟨by omega, by omega, by grind, by grind⟩

def cold : List Key → Key
  | [] => idle
  | k :: ks => fuse k (cold ks)

theorem cold_run (ks : List Key) (z : Int × Int) :
    act (cold ks) z = ks.foldl (fun r k => act k r) z := by
  induction ks generalizing z with
  | nil => simp [cold, act, idle]
  | cons k ks ih => rw [cold, act_fuse, ih, List.foldl_cons]

theorem split_cold (xs ys : List Key) : cold (xs ++ ys) = fuse (cold xs) (cold ys) := by
  induction xs with
  | nil =>
    simp [cold, idle, fuse, build, Q.map, lane, dbl, bend, val]
  | cons k xs ih => simp only [List.cons_append, cold, ih, fusion_assoc]

/-- Any ordered binary shard tree, including an empty suffix. -/
inductive Tree where
  | empty
  | leaf (k : Key)
  | fork (l r : Tree)

def Tree.flat : Tree → List Key
  | .empty => []
  | .leaf k => [k]
  | .fork l r => l.flat ++ r.flat

def Tree.reduce (w : Nat) : Tree → Option Key
  | .empty => some idle
  | .leaf k => if accept w (build idle k) then some (unpack ((build idle k).map (bits w))) else none
  | .fork l r => do
    let x ← l.reduce w
    let y ← r.reduce w
    if accept w (build x y) then some (unpack ((build x y).map (bits w))) else none

theorem leaf_result (k : Key) : fuse idle k = cold [k] := by
  simp [cold, idle, fuse, build, Q.map, lane, dbl, bend, val]

theorem shard_sound {w : Nat} (hw : 0 < w) (t : Tree) (r : Key)
    (h : t.reduce w = some r) : r = cold t.flat := by
  induction t generalizing r with
  | empty => exact (Option.some.inj h).symm
  | leaf k =>
    simp only [Tree.reduce] at h
    split at h
    · rename_i ok
      rw [plan_decode hw ok, Option.some.injEq] at h
      exact h.symm.trans (leaf_result k)
    · contradiction
  | fork l d hl hd =>
    cases a : l.reduce w with
    | none => simp [Tree.reduce, a] at h
    | some x =>
      cases b : d.reduce w with
      | none => simp [Tree.reduce, a, b] at h
      | some y =>
        simp [Tree.reduce, a, b] at h
        obtain ⟨ok, h⟩ := h
        rw [plan_decode hw ok] at h
        rw [Tree.flat, split_cold, ← hl x a, ← hd y b]
        exact h.symm

/- A subtraction of two components. Choose a component with the accumulator's
   sign first if possible. Never form a negation of the most negative word. -/
def first (x u : Int) : Prop := (0 ≤ x ∧ 0 ≤ u) ∨ (x < 0 ∧ u < 0)
instance (x u : Int) : Decidable (first x u) := by unfold first; infer_instance

def takeTwo (x u v : E) :=
  if first x.val u.val then sub (sub x u) v else sub (sub x v) u

theorem take_val (x u v : E) : (takeTwo x u v).val = x.val - u.val - v.val := by
  unfold takeTwo
  split <;> simp only [val] <;> omega

theorem add_safe (w : Nat) (x y : E) :
    Safe w (add x y) ↔ Safe w x ∧ Safe w y ∧ Fits w (x.val + y.val) := Iff.rfl
theorem sub_safe (w : Nat) (x y : E) :
    Safe w (sub x y) ↔ Safe w x ∧ Safe w y ∧ Fits w (x.val - y.val) := Iff.rfl
theorem lit_safe (w : Nat) (n : Int) : Safe w (lit n) ↔ Fits w n := Iff.rfl

theorem take_safe (w : Nat) (x u v : E) :
    Safe w (takeTwo x u v) ↔
    Safe w x ∧ Safe w u ∧ Safe w v ∧ Fits w (x.val - u.val - v.val) := by
  by_cases hx : Safe w x
  · by_cases hu : Safe w u
    · by_cases hv : Safe w v
      · have fx := root hx
        have fu := root hu
        have fv := root hv
        unfold takeTwo first
        split <;> simp only [sub_safe, val, hx, hu, hv, true_and] <;> unfold Fits at * <;> omega
      · unfold takeTwo
        split <;> simp [sub_safe, hv]
    · unfold takeTwo
      split <;> simp [sub_safe, hu]
  · unfold takeTwo
    split <;> simp [sub_safe, hx]

def revise (r k : Int) (old own fresh : E) :=
  add (takeTwo (sub (lit r) old) own (lit k)) fresh

theorem lane_val (p y : Int) (u : E) : (lane p y u).val = p + y + u.val := rfl

theorem reverse_val (p k s : Int) (old own fresh : E) :
    (revise (lane (lane p k own).val s old).val k old own fresh).val =
      (lane p s fresh).val := by
  simp only [revise, val, take_val, lane_val]
  omega

theorem lane_safe (w : Nat) (p y : Int) (u : E) :
    Safe w (lane p y u) ↔
    Fits w p ∧ Fits w y ∧ Fits w (p+y) ∧ Safe w u ∧ Fits w (p+y+u.val) := by
  simp only [lane, add_safe, lit_safe, val, and_assoc]

/-- Both directions matter. A stopped reverse trace never strands an otherwise
    feasible target lane, provided the two old source lanes were certified. -/
theorem reverse_iff (w : Nat) (p k s : Int) (old own fresh : E)
    (h : Safe w (lane p k own)) (j : Safe w (lane (lane p k own).val s old)) :
    Safe w (revise (lane (lane p k own).val s old).val k old own fresh) ↔
    Safe w (lane p s fresh) := by
  simp only [revise, add_safe, take_safe, sub_safe, lit_safe, lane_safe, lane_val,
    val, take_val] at h j ⊢
  have a : p + k + own.val + s + old.val - old.val = p + k + own.val + s := by omega
  have b : p + k + own.val + s - own.val - k = p + s := by omega
  rw [a, b]
  simp only [h.1, h.2.1, h.2.2.2.1, j.2.1, j.2.2.1, j.2.2.2.1, j.2.2.2.2,
    true_and]

structure Tag where
  a : Int
  d : Int
  b : Int

def tag (s : Key) : Tag := ⟨s.a,s.d,s.b⟩

/-- Compile from root, key and tag only. The a lane checks both recovered
    shifts. Their values specialize the other lanes of this straight-line plan. -/
def erase (r k : Key) (s : Tag) : Plan :=
  let t := sub (lit r.a) (lit s.a)
  let m := sub t (lit k.a)
  ⟨add m (lit s.a), sub (lit r.d) (lit k.d),
   revise r.b k.b (dbl s.d t.val) (dbl k.d m.val) (dbl s.d m.val),
   revise r.c k.c (bend s.d s.b t.val) (bend k.d k.b m.val) (bend s.d s.b m.val)⟩

theorem erase_val (p k s : Key) :
    (erase (fuse (fuse p k) s) k (tag s)).map val = fuse p s := by
  simp only [erase, fuse, build, Q.map, tag, val, Int.add_sub_cancel, reverse_val,
    Q.mk.injEq]
  exact ⟨trivial, by omega, trivial, trivial⟩

theorem shift_iff (w : Nat) (p k s : Int)
    (h : Safe w (add (lit p) (lit k)))
    (j : Safe w (add (lit (p+k)) (lit s))) :
    Safe w (add (sub (sub (lit (p+k+s)) (lit s)) (lit k)) (lit s)) ↔
    Safe w (add (lit p) (lit s)) := by
  simp only [add_safe, sub_safe, lit_safe, val, Int.add_sub_cancel] at h j ⊢
  simp only [h.1, h.2.1, h.2.2, j.2.1, j.2.2, true_and]

theorem curve_iff (w : Nat) (p k s : Int)
    (h : Safe w (add (lit p) (lit k)))
    (j : Safe w (add (lit (p+k)) (lit s))) :
    Safe w (sub (lit (p+k+s)) (lit k)) ↔ Safe w (add (lit p) (lit s)) := by
  simp only [add_safe, sub_safe, lit_safe, val] at h j ⊢
  rw [show p+k+s-k=p+s by omega]
  simp only [h.1, h.2.1, j.2.1, j.2.2, true_and]

/-- Sharp same-width result, relative to a source cut aligned as (p*k)*s. -/
theorem no_extra_bit (w : Nat) (p k s : Key)
    (h : accept w (build p k) = true)
    (j : accept w (build (fuse p k) s) = true) :
    accept w (erase (fuse (fuse p k) s) k (tag s)) = true ↔
    accept w (build p s) = true := by
  simp only [accept_iff, Q.All, erase, fuse, build, Q.map, tag, val, Int.add_sub_cancel] at h j ⊢
  exact and_congr (shift_iff w _ _ _ h.1 j.1)
    (and_congr (curve_iff w _ _ _ h.2.1 j.2.1)
      (and_congr (reverse_iff w _ _ _ _ _ _ h.2.2.1 j.2.2.1)
        (reverse_iff w _ _ _ _ _ _ h.2.2.2 j.2.2.2)))

def commit (w : Nat) (q : Plan) : Option (Q (BitVec w)) :=
  if accept w q then some (q.map (bits w)) else none

/-- Success is equality of all four machine words, also for unaligned trees.
    Fusing the two virtual old cuts need not itself be safe in this theorem. -/
theorem edit_words {w : Nat} (hw : 0 < w) (xs ys : List Key) (k : Key)
    (q : Q (BitVec w))
    (h : commit w (erase (cold (xs ++ k :: ys)) k (tag (cold ys))) = some q) :
    unpack q = cold (xs ++ ys) ∧ q = (cold (xs ++ ys)).map (BitVec.ofInt w) := by
  rw [split_cold, cold, ← fusion_assoc] at h
  unfold commit at h
  split at h
  · rename_i ok
    cases h
    have e := (plan_decode hw ok).trans (erase_val (cold xs) k (cold ys))
    rw [← split_cold] at e
    refine ⟨e, ?_⟩
    rw [← e]
    simp only [unpack, Q.map, BitVec.ofInt_toInt]
  · contradiction

/- Projection to a finite S1E2M2 format. Units are 1/8. All exponents
   are finite. There is no negative zero. Classification sees the integer. -/
def evenDiv (n step : Nat) : Nat :=
  let q := n / step
  let r := n % step
  if 2*r > step ∨ (2*r = step ∧ q%2 = 1) then q+1 else q

def mag (n : Nat) : Nat :=
  if n < 16 then evenDiv n 2
  else if n < 32 then 4 + evenDiv n 4
  else min 15 (8 + evenDiv n 8)

def code (x : Int) : BitVec 5 :=
  let m := mag x.natAbs
  BitVec.ofNat 5 (if x < 0 ∧ m ≠ 0 then 16 + m else m)

theorem no_minus_zero (x : Int) : (code x).toNat ≠ 16 := by
  have b : mag x.natAbs ≤ 15 := by
    unfold mag evenDiv
    dsimp only
    split
    · split <;> omega
    · split
      · split <;> omega
      · omega
  simp only [code, BitVec.toNat_ofNat, show 2^5 = (32 : Nat) by decide]
  split <;> omega

abbrev Answer := BitVec 5 × BitVec 5 × Bool
def report (z : Int × Int) : Answer := (code z.1, code z.2, decide (0 < z.2))

def evalPlan (q : Key) (z : Int × Int) : E × E :=
  (add (lit z.1) (lit q.a), add (lit z.2) (add (bend q.d q.b z.1) (lit q.c)))

def serve {w : Nat} (q : Q (BitVec w)) (z : Int × Int) : Option Answer :=
  let es := evalPlan (unpack q) z
  if es.1.check w && es.2.check w then
    some (report ((es.1.bits w).toInt, (es.2.bits w).toInt))
  else none

theorem serve_exact {w : Nat} (hw : 0 < w) (q : Q (BitVec w)) (z : Int × Int)
    (out : Answer) (h : serve q z = some out) :
    out = report (act (unpack q) z) := by
  unfold serve at h
  dsimp only at h
  split at h
  · rename_i ok
    rw [Bool.and_eq_true, check_iff, check_iff] at ok
    rw [decode hw ok.1, decode hw ok.2, Option.some.injEq] at h
    exact h.symm
  · contradiction

/-- A pinned immutable snapshot. Epoch is control metadata, never a feature. -/
structure Snap (w : Nat) where
  epoch : Nat
  keys : List Key
  root : Q (BitVec w)

def Valid {w : Nat} (s : Snap w) := unpack s.root = cold s.keys

/-- At the compare-and-publish linearization point. A prepared cache has a
    specific origin and position. This relation requires the source slice
    and a successful reduction of that slice. No hash assumption. -/
inductive Step {w : Nat} (s : Snap w) : Snap w → Prop where
  | reject : Step s s
  | cut (base : Nat) (pre : List Key) (k : Key) (post : Tree)
      (suffixKey : Key) (q : Q (BitVec w))
      (current : base = s.epoch) (slice : s.keys = pre ++ k :: post.flat)
      (checked : post.reduce w = some suffixKey)
      (ok : commit w (erase (unpack s.root) k (tag suffixKey)) = some q) :
      Step s ⟨base+1, pre ++ post.flat, q⟩

theorem step_valid {w : Nat} (hw : 0 < w) {s t : Snap w} (h : Valid s) (st : Step s t) :
    Valid t ∧ (t = s ∨ t.epoch = s.epoch + 1) := by
  cases st with
  | reject => exact ⟨h, Or.inl rfl⟩
  | cut base pre k post sk q current slice checked ok =>
    rw [shard_sound hw post sk checked, h, slice] at ok
    exact ⟨(edit_words hw pre post.flat k q ok).1, Or.inr (congrArg Nat.succ current)⟩

inductive History {w : Nat} (s : Snap w) : Snap w → Prop where
  | start : History s s
  | next {t u : Snap w} : History s t → Step t u → History s u

theorem history_valid {w : Nat} (hw : 0 < w) {s t : Snap w} (h : Valid s)
    (path : History s t) : Valid t := by
  induction path with
  | start => exact h
  | next _ st ih => exact (step_valid hw ih st).1

theorem hot_eq_literal_cold {w : Nat} (hw : 0 < w) {s t : Snap w} (h : Valid s)
    (path : History s t) (z : Int × Int) (out : Answer) (ok : serve t.root z = some out) :
    out = report (t.keys.foldl (fun r k => act k r) z) := by
  have same := history_valid hw h path
  rw [serve_exact hw _ _ _ ok, same, cold_run]

/- Concrete separating instances. -/
def installed (z : Int × Int) := report (act ⟨0,1,0,0⟩ (act ⟨1,0,0,2⟩ z))
def removed (z : Int × Int) := report (act ⟨0,1,0,0⟩ z)

theorem cannot_debit_rounded :
    ¬ ∃ f : Answer → Answer, ∀ z, f (installed z) = removed z := by
  rintro ⟨f, hf⟩
  have merged : installed (0,0) = installed (0,2) := by decide
  have distinct : removed (0,0) ≠ removed (0,2) := by decide
  exact distinct ((hf (0,0)).symm.trans ((congrArg f merged).trans (hf (0,2))))

theorem parity_is_insufficient :
    let e := add (mul (lit 4) (lit 4)) (lit 1)
    e.bits 4 = (lit 1).bits 4 ∧ e.val = 17 ∧ e.check 4 = false := by decide

/-- A genuine interior cut. Materializing the constant difference +10
    would overflow even though every required four-bit trace succeeds. -/
theorem delta_gap :
    let p : Key := ⟨-1,0,0,0⟩
    let k : Key := ⟨2,0,0,0⟩
    let s : Key := ⟨0,1,5,0⟩
    let r := fuse (fuse p k) s
    accept 4 (build p k) = true ∧ accept 4 (build (fuse p k) s) = true ∧
    accept 4 (build p s) = true ∧ accept 4 (erase r k (tag s)) = true ∧
    r.c = 6 ∧ (fuse p s).c = -4 ∧
    (sub (lit r.c) (lit (fuse p s).c)).check 4 = false := by decide

theorem order_matters :
    let x := lit 7
    let u := lit (-1)
    let v := lit 1
    (sub (sub x u) v).check 4 = false ∧ (takeTwo x u v).check 4 = true ∧
    (takeTwo x u v).val = 7 := by decide


/- Absolute-mass envelope. One local closure rule covers any ordered split.
   Child budgets can include unused mass, e.g. deleted leaves. -/
abbrev Mass := Q Nat

def total (l r : Mass) : Mass := ⟨l.a+r.a, l.d+r.d, l.b+r.b, l.c+r.c⟩
def slopeCap (m : Mass) := m.b + 2*m.d*m.a
def constCap (m : Mass) := m.c + (m.d*m.a + m.b)*m.a

def Capped (q : Key) (m : Mass) :=
  q.a.natAbs ≤ m.a ∧ q.d.natAbs ≤ m.d ∧
  q.b.natAbs ≤ slopeCap m ∧ q.c.natAbs ≤ constCap m

def Room (w : Nat) (m : Mass) (x y : Nat) :=
  m.a + x < 2^(w-1) ∧ m.d < 2^(w-1) ∧
  m.d*x + slopeCap m < 2^(w-1) ∧
  y + ((m.d*x + slopeCap m)*x + constCap m) < 2^(w-1)

def Bounded (w : Nat) (e : E) (n : Nat) := e.Safe w ∧ e.val.natAbs ≤ n

theorem abs_fits {w n : Nat} {z : Int} (h : z.natAbs ≤ n) (hn : n < 2^(w-1)) :
    Fits w z := by
  have p : (2 : Int)^(w-1) = ↑((2 : Nat)^(w-1)) := by simp
  unfold Fits
  rw [p]
  omega

theorem blit {w n : Nat} {z : Int} (h : z.natAbs ≤ n) (hn : n < 2^(w-1)) :
    Bounded w (lit z) n := ⟨abs_fits h hn, h⟩

theorem badd {w n m : Nat} {x y : E} (a : Bounded w x n) (b : Bounded w y m)
    (h : n + m < 2^(w-1)) : Bounded w (add x y) (n+m) := by
  have le := Nat.le_trans (Int.natAbs_add_le x.val y.val) (Nat.add_le_add a.2 b.2)
  exact ⟨⟨a.1, b.1, abs_fits le h⟩, le⟩

theorem bmul {w n m : Nat} {x y : E} (a : Bounded w x n) (b : Bounded w y m)
    (h : n * m < 2^(w-1)) : Bounded w (mul x y) (n*m) := by
  have le : (x.val*y.val).natAbs ≤ n*m := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul a.2 b.2
  exact ⟨⟨a.1, b.1, abs_fits le h⟩, le⟩

theorem slope_split (l r : Mass) :
    slopeCap l + slopeCap r + (r.d*l.a + r.d*l.a) ≤ slopeCap (total l r) := by
  have e : slopeCap (total l r) =
      slopeCap l + slopeCap r + (r.d*l.a + r.d*l.a) + 2*l.d*r.a := by
    simp only [slopeCap, total]
    grind
  rw [e]
  omega

theorem const_split (l r : Mass) :
    constCap l + constCap r + (r.d*l.a + slopeCap r)*l.a ≤ constCap (total l r) := by
  have e : constCap (total l r) =
      constCap l + constCap r + (r.d*l.a + slopeCap r)*l.a +
        (l.b*r.a + l.d*r.a*r.a + 2*l.d*l.a*r.a) := by
    simp only [constCap, slopeCap, total]
    grind
  rw [e]
  omega

theorem join_bound {w x y : Nat} {p s : Key} {l r : Mass}
    (hl : Capped p l) (hr : Capped s r) (room : Room w (total l r) x y) :
    accept w (build p s) = true ∧ Capped (fuse p s) (total l r) := by
  obtain ⟨la, ld, lb, lc⟩ := hl
  obtain ⟨ra, rd, rb, rc⟩ := hr
  obtain ⟨ha, hd, hb, hc⟩ := room
  change l.a + r.a + x < _ at ha
  change l.d + r.d < _ at hd
  have bs := slope_split l r
  have cs := const_split l r
  have pa := blit (w := w) la (by omega)
  have qa := blit (w := w) ra (by omega)
  have pd := blit (w := w) ld (by omega)
  have qd := blit (w := w) rd (by omega)
  have pb := blit (w := w) lb (by omega)
  have qb := blit (w := w) rb (by omega)
  have pc := blit (w := w) lc (by omega)
  have qc := blit (w := w) rc (by omega)
  have dt := bmul qd pa (by omega)
  have db := badd dt dt (by omega)
  have dc := bmul (badd dt qb (by omega)) pa (by omega)
  have a := badd pa qa (by omega)
  have d := badd pd qd hd
  have b := badd (badd pb qb (by omega)) db (by omega)
  have c := badd (badd pc qc (by omega)) dc (by omega)
  exact ⟨(accept_iff w _).mpr ⟨a.1, d.1, b.1, c.1⟩,
    a.2, d.2, Nat.le_trans b.2 bs, Nat.le_trans c.2 cs⟩

theorem eval_bound {w x y : Nat} {q : Key} {m : Mass} {z : Int × Int}
    (h : Capped q m) (hx : z.1.natAbs ≤ x) (hy : z.2.natAbs ≤ y)
    (room : Room w m x y) :
    (evalPlan q z).1.check w = true ∧ (evalPlan q z).2.check w = true := by
  obtain ⟨qa, qd, qb, qc⟩ := h
  obtain ⟨ha, hd, hb, hc⟩ := room
  have u := blit (w := w) hx (by omega)
  have v := blit (w := w) hy (by omega)
  have a := blit (w := w) qa (by omega)
  have d := blit (w := w) qd hd
  have b := blit (w := w) qb (by omega)
  have c := blit (w := w) qc (by omega)
  have f := bmul d u (by omega)
  have g := bmul (badd f b hb) u (by omega)
  rw [check_iff, check_iff]
  exact ⟨(badd u a (by omega)).1, (badd v (badd g c (by omega)) hc).1⟩

def extreme (m : Mass) : Key := fuse ⟨↑m.a,0,0,0⟩ ⟨0,↑m.d,↑m.b,↑m.c⟩

theorem extreme_form (m : Mass) :
    extreme m = ⟨↑m.a, ↑m.d, ↑(slopeCap m), ↑(constCap m)⟩ := by
  simp [extreme, fuse, build, lane, dbl, bend, Q.map, val, slopeCap, constCap]
  grind

theorem extreme_cap (m : Mass) : Capped (extreme m) m := by
  rw [extreme_form]
  simp [Capped]

/-- All four positive caps are simultaneous actual intermediates of a single
    two-site instance, even if the payload contains zeros. -/
theorem sharp_room (w x y : Nat) (m : Mass) :
    ((evalPlan (extreme m) (↑x, ↑y)).1.check w = true ∧
     (evalPlan (extreme m) (↑x, ↑y)).2.check w = true) ↔ Room w m x y := by
  constructor
  · rw [extreme_form, check_iff, check_iff]
    rintro ⟨u, v⟩
    have ha := (root u).2
    have hd := (root v.2.1.1.1.1.1).2
    have hb := (root v.2.1.1.1).2
    have hc := (root v).2
    simp only [evalPlan, bend, val] at ha hd hb hc
    unfold Room
    have p : (2 : Int)^(w-1) = ↑((2 : Nat)^(w-1)) := by simp
    rw [p] at ha hd hb hc
    rw [Nat.add_comm m.a x]
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hd, by exact_mod_cast hb,
      by exact_mod_cast hc⟩
  · intro h
    exact eval_bound (extreme_cap m) (by simp) (by simp) h

end M36

#print axioms M36.E.residue
#print axioms M36.E.root
#print axioms M36.E.decode
#print axioms M36.E.every_iff
#print axioms M36.E.merge_iff
#print axioms M36.E.span_iff
#print axioms M36.E.check_iff
#print axioms M36.E.certified_iff
#print axioms M36.accept_iff
#print axioms M36.all_exact
#print axioms M36.plan_decode
#print axioms M36.act_fuse
#print axioms M36.fusion_assoc
#print axioms M36.cold_run
#print axioms M36.split_cold
#print axioms M36.leaf_result
#print axioms M36.shard_sound
#print axioms M36.take_val
#print axioms M36.add_safe
#print axioms M36.sub_safe
#print axioms M36.lit_safe
#print axioms M36.take_safe
#print axioms M36.lane_val
#print axioms M36.reverse_val
#print axioms M36.lane_safe
#print axioms M36.reverse_iff
#print axioms M36.erase_val
#print axioms M36.shift_iff
#print axioms M36.curve_iff
#print axioms M36.no_extra_bit
#print axioms M36.edit_words
#print axioms M36.no_minus_zero
#print axioms M36.serve_exact
#print axioms M36.step_valid
#print axioms M36.history_valid
#print axioms M36.hot_eq_literal_cold
#print axioms M36.cannot_debit_rounded
#print axioms M36.parity_is_insufficient
#print axioms M36.delta_gap
#print axioms M36.order_matters
#print axioms M36.abs_fits
#print axioms M36.blit
#print axioms M36.badd
#print axioms M36.bmul
#print axioms M36.slope_split
#print axioms M36.const_split
#print axioms M36.join_bound
#print axioms M36.eval_bound
#print axioms M36.extreme_form
#print axioms M36.extreme_cap
#print axioms M36.sharp_room
