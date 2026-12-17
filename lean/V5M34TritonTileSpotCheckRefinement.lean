import Init

/-! V5-M34. A mask denotes a subset of tile positions, even for equal tile values.
    Uniform probability is represented by a pair (favourable count, total count).
    The certificate part works in units of the minimum positive binary32 value. -/
set_option autoImplicit false
set_option exponentiation.threshold 512
namespace M34

abbrev Mask := List Bool

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n (k+1) + binom n k

def masks : Nat → Nat → List Mask
  | 0, 0 => [[]]
  | 0, _+1 => []
  | n+1, 0 => (masks n 0).map (false :: ·)
  | n+1, k+1 => (masks n (k+1)).map (false :: ·) ++ (masks n k).map (true :: ·)

theorem masks_spec (n k : Nat) (s : Mask) :
    s ∈ masks n k ↔ s.length = n ∧ s.count true = k := by
  induction n generalizing k s with
  | zero => cases k <;> cases s <;> simp [masks]
  | succ n ih =>
    cases k <;> cases s with
    | nil => simp [masks]
    | cons b t => cases b <;> simp [masks, ih]

private theorem distinctHeads (b : Bool) (xs : List Mask) (h : xs.Nodup) :
    (xs.map (b :: ·)).Nodup := by
  simpa [List.Nodup, List.pairwise_map] using h

theorem masks_unique (n k : Nat) : (masks n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [masks]
  | succ n ih =>
    cases k with
    | zero => exact distinctHeads _ _ (ih 0)
    | succ k =>
      rw [masks, List.nodup_append]
      refine ⟨distinctHeads _ _ (ih _), distinctHeads _ _ (ih _), ?_⟩
      intro a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      simp

theorem masks_card (n k : Nat) : (masks n k).length = binom n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k <;> simp [masks, ih, binom]

theorem supported (n k : Nat) : 0 < binom n k ↔ k ≤ n := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero => simp [binom]
    | succ k =>
      rw [binom]
      have h := ih k
      have g := ih (k+1)
      omega

-- True means a hit. Unequal lengths are rejected, even on the empty sample.
def hit : Mask → Mask → Bool
  | [], [] => false
  | b :: bs, s :: ss => (b && s) || hit bs ss
  | _, _ => true

def misses (b : Mask) (k : Nat) :=
  (masks b.length k).countP (fun s => !(hit b s))

def freq (b : Mask) (k : Nat) : Nat × Nat :=
  let u := masks b.length k
  (u.countP (hit b), u.length)

private theorem miss_count (b : Mask) (k : Nat) :
    misses b k = binom (b.count false) k := by
  unfold misses
  induction b generalizing k with
  | nil => cases k <;> rfl
  | cons x b ih =>
    cases k <;> cases x <;>
      simp only [List.length_cons, masks, List.countP_append, List.countP_map,
        Function.comp_def, hit, Bool.false_and, Bool.true_and, Bool.false_or,
        Bool.true_or, Bool.not_true, List.countP_false, Function.const_apply,
        List.count_cons, ih] <;> simp [binom]

theorem hypergeometric (b : Mask) (k : Nat) (valid : k ≤ b.length) :
    let n := b.length
    let f := b.count true
    0 < (freq b k).2 ∧ misses b k = binom (n-f) k ∧
      freq b k = (binom n k - binom (n-f) k, binom n k) := by
  have splitCount : b.count false + b.count true = b.length := by
    clear valid
    induction b with
    | nil => rfl
    | cons a t ih => cases a <;> simp <;> omega
  have m := miss_count b k
  rw [show b.count false = b.length - b.count true by omega] at m
  have eq : (masks b.length k).length =
      (masks b.length k).countP (hit b) + misses b k :=
    List.length_eq_countP_add_countP (hit b)
  rw [masks_card, m] at eq
  simp only [freq, masks_card]
  exact ⟨(supported _ _).mpr valid, m, Prod.ext (by dsimp; omega) rfl⟩

theorem certain_iff (b : Mask) (k : Nat) (valid : k ≤ b.length) :
    misses b k = 0 ↔ b.length - b.count true < k := by
  rw [(hypergeometric b k valid).2.1]
  have h := supported (b.length - b.count true) k
  omega

-- Double count subsets with one marked selected position.
private theorem marked (n k : Nat) :
    (k+1) * binom (n+1) (k+1) = (n+1) * binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have h : binom (n+1) 1 = n+1 := by simpa [binom] using ih 0
      simp [binom] at h ⊢
      omega
    | succ k =>
      rw [binom, Nat.mul_add, ih (k+1), Nat.succ_mul (k+1), ih k,
          show binom (n+1) (k+1) = binom n (k+1) + binom n k by rw [binom], Nat.succ_mul (n+1), Nat.mul_add]
      omega

theorem single_fault (b : Mask) (k : Nat) (one : b.count true = 1)
    (valid : k ≤ b.length) : b.length * (freq b k).1 = k * (freq b k).2 := by
  rw [(hypergeometric b k valid).2.2, one]
  have pos : 0 < b.length := by have h := List.count_le_length (a := true) (l := b); omega
  generalize b.length = m at *
  cases m with
  | zero => contradiction
  | succ n =>
    cases k with
    | zero => simp [binom]
    | succ k =>
      simp only [Nat.add_sub_cancel, binom, Nat.add_sub_cancel_left]
      exact (marked n k).symm

theorem threshold_256 (b : Mask) (k : Nat) (size : b.length = 256)
    (one : b.count true = 1) (valid : k ≤ b.length) :
    99 * (freq b k).2 ≤ 100 * (freq b k).1 ↔ 254 ≤ k := by
  have h := single_fault b k one valid
  rw [size] at h
  have p := (hypergeometric b k valid).1
  constructor
  · intro lo
    apply Nat.le_of_not_gt
    intro hsmall
    have ht := Nat.mul_le_mul_right (freq b k).2 (show k ≤ 253 by omega)
    omega
  · intro ge
    have ht := Nat.mul_le_mul_right (freq b k).2 ge
    omega

/- Finite MW-E5 profile, lane projection. A Frame pairs an independently
   supplied input tile at a fixed position with one submitted record.
   "ordinary" means some leaf differs in bits from negative zero. -/
abbrev B : Nat := 2^23
def maxWord : Nat := (2^24 - 1) * 2^253

structure Word where
  neg : Bool
  exp : Fin 255
  frac : Fin B

def units (w : Word) : Int :=
  let m := if w.exp.val = 0 then w.frac.val else (B+w.frac.val)*2^(w.exp.val-1)
  if w.neg then -(m : Int) else m

def ordinary (w : Word) : Bool :=
  !(w.neg && decide (w.exp.val = 0) && decide (w.frac.val = 0))

structure Acc where
  z : Int
  ord : Bool
  deriving DecidableEq

def total (xs : List Word) : Acc := ⟨(xs.map units).sum, xs.any ordinary⟩

def add (a b : Acc) : Acc := ⟨a.z + b.z, a.ord || b.ord⟩

-- Binary32 output word, including overflow to signed infinity. Only the
-- all-minus-zero case uses the separate zero sign bit.
def finish (a : Acc) : Nat :=
  if !a.ord then 2^31 else
  let m := a.z.natAbs
  let s := min (m.log2 - 23) 253
  let d := 2^s
  let q := m/d
  let t := 2*(m%d)
  let v := if d < t ∨ (d = t ∧ q%2 = 1) then q+1 else q
  (if a.z < 0 then 2^31 else 0) + min (255*B) (s*B + v)

structure Frame where
  input : List Word
  claim : Acc
  post : Acc
  narrowed : Bool

def inputs (rs : List Frame) := (rs.map Frame.input).flatten

def faults (rs : List Frame) : Mask :=
  rs.map fun r => decide (r.claim ≠ total r.input)

def validAcc (k : Nat) (a : Acc) : Bool :=
  decide (a.z.natAbs ≤ k * maxWord) && (a.ord || decide (a.z = 0))

def shape (rs : List Frame) : Bool :=
  decide (0 < rs.length ∧ (inputs rs).length ≤ 65536) &&
    rs.all (fun r => decide (0 < r.input.length) &&
      validAcc r.input.length r.claim && validAcc 65536 r.post)

def replay (a : Acc) (out : Nat) : List Frame → Bool
  | [] => decide (out = finish a)
  | r :: rs => decide (r.post = add a r.claim) && replay r.post out rs

def gate (rs : List Frame) (out : Nat) : Bool :=
  shape rs && !(rs.any Frame.narrowed) && replay (total []) out rs

def reject (rs : List Frame) (out : Nat) (s : Mask) : Bool :=
  !(gate rs out) || hit (faults rs) s

def allTiles (rs : List Frame) := List.replicate rs.length true

theorem reject_narrowing (rs : List Frame) (out : Nat) (s : Mask)
    (r : Frame) (present : r ∈ rs) (narrow : r.narrowed = true) :
    reject rs out s = true := by
  have h : rs.any Frame.narrowed = true := List.any_eq_true.mpr ⟨r,present,narrow⟩
  simp [reject, gate, h]

-- A malformed or incoherent transcript is rejected for every mask.
-- Otherwise the only random event is an exact sampled tile mismatch.
theorem audit_law (rs : List Frame) (out k : Nat) (valid : k ≤ rs.length) :
    let n := rs.length
    let f := (faults rs).count true
    let u := masks n k
    0 < u.length ∧ u.length = binom n k ∧
      u.countP (reject rs out) =
        if gate rs out then binom n k - binom (n-f) k else binom n k := by
  have len : (faults rs).length = rs.length := by simp [faults]
  have h := (hypergeometric (faults rs) k (by omega)).2.2
  simp only [freq, len, Prod.mk.injEq] at h
  dsimp only
  refine ⟨by rw [masks_card]; exact (supported _ _).mpr valid, masks_card _ _, ?_⟩
  unfold reject
  cases e : gate rs out <;> simp [masks_card, h.1]

def LocalOK (rs : List Frame) : Prop := ∀ r ∈ rs, r.claim = total r.input

private theorem all_clear (rs : List Frame) :
    hit (faults rs) (allTiles rs) = false ↔ LocalOK rs := by
  induction rs with
  | nil => simp [faults, allTiles, hit, LocalOK]
  | cons r rs ih =>
    unfold faults allTiles LocalOK at *
    simp at ih
    simp [List.replicate_succ, hit, ih]

private theorem concat (p q : List Word) : total (p ++ q) = add (total p) (total q) := by
  simp [total, add, List.sum_append]

-- This predicate uses the flat, untrusted-claim-independent leaf sequence.
def Prefixes (before : List Word) (rs : List Frame) : Prop :=
  ∀ (p : List Frame) (r : Frame) (q : List Frame), rs = p ++ r :: q →
    r.post = total ((before ++ inputs p) ++ r.input)

private theorem replay_iff (rs : List Frame) (out : Nat) (pre : List Word)
    (h : LocalOK rs) :
    replay (total pre) out rs = true ↔
      Prefixes pre rs ∧ out = finish (total (pre ++ inputs rs)) := by
  induction rs generalizing pre with
  | nil => simp [replay, inputs, Prefixes]
  | cons r rs ih =>
    have head := h r (by simp)
    have tail : LocalOK rs := fun a ha => h a (by simp [ha])
    have step : Prefixes pre (r :: rs) ↔
        r.post = total (pre ++ r.input) ∧ Prefixes (pre ++ r.input) rs := by
      constructor
      · intro g
        refine ⟨by simpa [inputs] using g [] r rs rfl, ?_⟩
        intro p x q e
        simpa [inputs] using g (r :: p) x q (by simp [e])
      · rintro ⟨a,b⟩ p x q eq
        cases p with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at eq
          rw [← eq.1]
          simpa [inputs] using a
        | cons y p =>
          simp only [List.cons_append, List.cons.injEq] at eq
          rw [← eq.1]
          simpa [inputs] using b p x q eq.2
    rw [replay, Bool.and_eq_true, decide_eq_true_eq, head, ← concat, step, and_assoc]
    by_cases eq : r.post = total (pre ++ r.input)
    · rw [eq, ih _ tail]
      simp [inputs]
    · simp [eq]

/-- Exact characterization includes all internal prefix states, the policy
    against narrowing, and a single final rounding of the original leaves. -/
theorem full_refinement (rs : List Frame) (out : Nat) :
    reject rs out (allTiles rs) = false ↔
      shape rs = true ∧ rs.any Frame.narrowed = false ∧ LocalOK rs ∧
      Prefixes [] rs ∧ out = finish (total (inputs rs)) := by
  simp only [reject, Bool.or_eq_false_iff, Bool.not_eq_false', all_clear, gate,
    Bool.and_eq_true, Bool.not_eq_true']
  by_cases h : LocalOK rs
  · rw [replay_iff _ _ _ h]
    simp [h, and_assoc]
  · simp [h]

theorem changed_prefix_rejected (p : List Frame) (r : Frame) (q : List Frame)
    (out : Nat) (drift : r.post ≠ total (inputs p ++ r.input)) :
    let rs := p ++ r :: q
    reject rs out (allTiles rs) = true := by
  dsimp only
  cases e : reject (p ++ r :: q) out (allTiles (p ++ r :: q)) with
  | true => rfl
  | false =>
    have h := ((full_refinement _ _).mp e).2.2.2.1 p r q rfl
    exact False.elim (drift h)

-- Units of 2^-149. The first subtotal is an odd-significand tie.
-- Mocking up its rounded value changes a later cancellation from 3 to 4.
def cliff : Word := ⟨false, 2, 0⟩
def negCliff : Word := ⟨true, 2, 0⟩
def three : Word := ⟨false, 0, 3⟩
def one : Word := ⟨false, 0, 1⟩
def minusOne : Word := ⟨true, 0, 1⟩
def num (z : Int) : Acc := ⟨z, true⟩

def demo (d : Int) (tag : Bool) : List Frame :=
  [⟨[cliff,three], num (16777219+d), num (16777219+d), tag⟩,
   ⟨[negCliff], num (-16777216), num (3+d), false⟩,
   ⟨[one], num 1, num (4+d), false⟩,
   ⟨[minusOne], num (-1), num (3+d), false⟩]

theorem realized_audit :
    let good := demo 0 false
    let bad := demo 1 false
    (inputs good).length = 5 ∧ good.length = 4 ∧
    reject good 3 (allTiles good) = false ∧
    finish (total [cliff,three]) = 16777218 ∧ units ⟨false,2,2⟩ = 16777220 ∧
    finish (total (inputs bad)) = 3 ∧ gate bad 4 = true ∧
    (faults bad).count true = 1 ∧ 2 < bad.length ∧
    freq (faults bad) 2 = (3,6) ∧
    (masks 4 2).countP (reject bad 4) = 3 ∧
    reject bad 4 [false,true,false,true] = false ∧
    reject bad 4 (allTiles bad) = true ∧
    reject (demo 1 true) 4 [false,true,false,true] = true ∧
    reject (demo 0 true) 3 [false,true,false,true] = true := by decide

-- Two opposite errors preserve the entire final word. Both errors are visible
-- locally and the miss event at k=2 consists of exactly one mask.
def paired : List Frame :=
  [⟨[cliff,three], num 16777220, num 16777220, false⟩,
   ⟨[negCliff], num (-16777217), num 3, false⟩,
   ⟨[one], num 1, num 4, false⟩,
   ⟨[minusOne], num (-1), num 3, false⟩]

theorem masked_cancellation :
    gate paired 3 = true ∧ finish (total (inputs paired)) = 3 ∧
    faults paired = [true,true,false,false] ∧
    (masks 4 2).countP (reject paired 3) = 5 ∧
    misses (faults paired) 2 = 1 ∧ misses (faults paired) 3 = 0 ∧
    reject paired 3 (allTiles paired) = true := by decide

theorem realized_threshold :
    let b := true :: List.replicate 255 false
    b.length = 256 ∧ b.count true = 1 ∧
    ∀ k ≤ b.length, 99 * (freq b k).2 ≤ 100 * (freq b k).1 ↔ 254 ≤ k := by
  let b := true :: List.replicate 255 false
  have size : b.length = 256 := by rw [show b.length = (List.replicate 255 false).length + 1 from List.length_cons, List.length_replicate]
  have oneFault : b.count true = 1 := by
    change (true :: List.replicate 255 false).count true = 1
    rw [List.count_cons, List.count_eq_countP, List.countP_replicate]
    decide
  exact ⟨size, oneFault, fun k hk => threshold_256 b k size oneFault hk⟩

end M34

#print axioms M34.masks_spec
#print axioms M34.masks_unique
#print axioms M34.masks_card
#print axioms M34.supported
#print axioms M34.hypergeometric
#print axioms M34.certain_iff
#print axioms M34.single_fault
#print axioms M34.threshold_256
#print axioms M34.reject_narrowing
#print axioms M34.audit_law
#print axioms M34.full_refinement
#print axioms M34.changed_prefix_rejected
#print axioms M34.realized_audit
#print axioms M34.masked_cancellation
#print axioms M34.realized_threshold
#print axioms M34.distinctHeads
#print axioms M34.miss_count
#print axioms M34.marked
#print axioms M34.all_clear
#print axioms M34.concat
#print axioms M34.replay_iff
