/- Jubilee v2, algebraic cores. All integers are mathematical integers.
   The compilation, observation and authentication interfaces in the paper
   give the precise refinement obligations for a runtime. -/
import Init

set_option autoImplicit false
namespace Seven

-- 1. A record key binds its payload. Use set union, never add duplicate deliveries.
structure Audit (I : Type) where
  enrolled : I → Prop
  killed : I → Prop

variable {I : Type}

def join (a b : Audit I) : Audit I :=
  ⟨fun i => a.enrolled i ∨ b.enrolled i, fun i => a.killed i ∨ b.killed i⟩

def live (a : Audit I) (i : I) : Prop := a.enrolled i ∧ ¬ a.killed i

theorem join_assoc (a b c : Audit I) : join (join a b) c = join a (join b c) := by
  simp [join, or_assoc]

theorem join_comm (a b : Audit I) : join a b = join b a := by
  simp [join, or_comm]

theorem join_idem (a : Audit I) : join a a = a := by simp [join]

theorem sticky (a b : Audit I) (i : I) (h : a.killed i) : ¬ live (join a b) i :=
  fun hl => hl.2 (Or.inl h)

def kill (a : Audit I) (s : I → Prop) : Audit I :=
  ⟨a.enrolled, fun i => a.killed i ∨ s i⟩

def cold (a : Audit I) (s : I → Prop) : Audit I :=
  ⟨fun i => a.enrolled i ∧ ¬ s i, a.killed⟩

def project {R P : Type} (rag : (I → Prop) → R) (param : (I → Prop) → P)
    (a : Audit I) : R × P := (rag (live a), param (live a))

theorem hybrid_hot_cold {R P : Type} (rag : (I → Prop) → R) (param : (I → Prop) → P)
    (a : Audit I) (s : I → Prop) :
    project rag param (kill a s) = project rag param (cold a s) := by
  have h : live (kill a s) = live (cold a s) := by
    funext i
    simp [live, kill, cold, not_or, and_assoc, and_comm, and_left_comm]
  simp only [project, h]

-- 2. Every scalar of an additive sufficient statistic, including each Gram entry.
def total (f : I → Int) : List I → Int
  | [] => 0
  | i :: xs => f i + total f xs

theorem total_perm (f : I → Int) {xs ys : List I} (p : xs.Perm ys) :
    total f xs = total f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]
  | swap => simp only [total]; omega
  | trans _ _ h k => exact h.trans k

theorem subtract_subset (f : I → Int) (del : I → Bool) (xs : List I) :
    total f xs - total f (xs.filter del) = total f (xs.filter (fun i => !(del i))) := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih => cases h : del i <;> simp [List.filter, h, total] <;> omega

theorem rebuild_any {Y : Type} (read : Int → Y) (f : I → Int) (del : I → Bool)
    {xs ys : List I} (p : xs.Perm ys) :
    read (total f xs - total f (xs.filter del)) =
    read (total f (ys.filter (fun i => !(del i)))) := by
  rw [subtract_subset, total_perm f (p.filter _)]

-- TV is an upper bound on each event difference. Units can be counts.
theorem orphan_floor (n alpha tv takeOrphan takeLive : Nat)
    (coverage : n ≤ takeLive + alpha) (event : takeLive ≤ takeOrphan + tv) :
    n - alpha - tv ≤ takeOrphan := by omega

theorem exclusive_identical (n r s : Nat) (exclusive : r + s ≤ n) :
    2 * r ≤ n ∨ 2 * s ≤ n := by omega

-- 3. An arbitrary fixed test direction is a linear functional on the bank.
theorem orthogonal_unchanged (f : I → Int) (xs : List I) (i : I)
    (orth : ∀ j ∈ xs, f j = 0) : total f (i :: xs) = f i := by
  have hz : total f xs = 0 := by
    induction xs with
    | nil => rfl
    | cons j ys ih =>
      rw [total, orth j (by simp), ih (fun k hk => orth k (by simp [hk])), Int.add_zero]
  simp [total, hz]

theorem consensus (f : I → Int) (xs : List I) (i : I)
    (allies : ∀ j ∈ xs, 0 ≤ f j) : f i ≤ total f (i :: xs) := by
  have hn : 0 ≤ total f xs := by
    induction xs with
    | nil => exact Int.le_refl 0
    | cons j ys ih =>
      exact Int.add_nonneg (allies j (by simp)) (ih (fun k hk => allies k (by simp [hk])))
  rw [total]
  omega

def budget (f : I → Int) : List I → Nat
  | [] => 0
  | i :: xs => (f i).natAbs + budget f xs

theorem all_subsets_safe (f : I → Int) {xs ys : List I} {m : Nat}
    (sub : ys.Sublist xs) (ok : budget f xs ≤ m) :
    budget f ys ≤ m ∧ (total f ys).natAbs ≤ m := by
  have h : budget f ys ≤ budget f xs := by
    clear ok
    induction sub <;> simp [budget] <;> omega
  have tri : ∀ zs, (total f zs).natAbs ≤ budget f zs := by
    intro zs
    induction zs with
    | nil => simp [budget, total]
    | cons i zs ih =>
      rw [budget, total]
      have hh := Int.natAbs_add_le (f i) (total f zs)
      omega
  exact ⟨Nat.le_trans h ok, Nat.le_trans (tri ys) (Nat.le_trans h ok)⟩

theorem veto_priority (n : Nat) (h : 0 < n) (choice : I) :
    (if 0 < n then (none : Option I) else some choice) = none := by simp [h]

-- 4. Integer scaled interval endpoints. Both rows pay their own evaluation error.
theorem affine_pair_guard (a b common ea eb ideal radius : Int)
    (ha : a - common ≤ ideal + ea) (hb : common - b ≤ eb) (hi : ideal ≤ radius) :
    a - b ≤ radius + ea + eb := by omega

theorem margin_needed (bad good db dg b : Int)
    (cap : dg - db ≤ b) (flip : bad + db ≤ good + dg) : bad - good ≤ b := by omega

def trust (alignment candidate : Int) := if 0 < alignment then candidate else 0

theorem no_transfer (a c : Int) (h : a ≤ 0) : trust a c = 0 :=
  by simp [trust, Int.not_lt.mpr h]

-- One scalar coordinate of the Dixon invariant, after applying linearity.
theorem lift_step (b ax p r ay radix next : Int)
    (inv : b - ax = p * r) (digit : r - ay = radix * next) :
    b - (ax + p * ay) = (p * radix) * next := by
  rw [Int.mul_assoc, ← digit, Int.mul_sub, ← inv]
  omega

-- 5. Arbitrary causal graph. Edges point from input to consumer.
inductive Dirty (edge : I → I → Prop) (root : I → Prop) : I → Prop
  | seed {i} : root i → Dirty edge root i
  | step {i j} : Dirty edge root i → edge i j → Dirty edge root j

theorem least_dirty {edge : I → I → Prop} {root closed : I → Prop}
    (seeds : ∀ i, root i → closed i)
    (forward : ∀ i j, closed i → edge i j → closed j)
    {i : I} (h : Dirty edge root i) : closed i := by
  induction h with
  | seed r => exact seeds _ r
  | step _ e ih => exact forward _ _ ih e

theorem dirty_union (edge : I → I → Prop) (a b : I → Prop) (v : I) :
    Dirty edge (fun i => a i ∨ b i) v ↔ Dirty edge a v ∨ Dirty edge b v := by
  constructor
  · apply least_dirty
    · intro i hi
      exact hi.imp Dirty.seed Dirty.seed
    · intro i j h e
      exact h.imp (fun x => .step x e) (fun x => .step x e)
  · intro h
    cases h with
    | inl ha => exact least_dirty (fun _ x => .seed (.inl x)) (fun _ _ x e => .step x e) ha
    | inr hb => exact least_dirty (fun _ x => .seed (.inr x)) (fun _ _ x e => .step x e) hb

theorem ring_no_inverse {Obs Out : Type} (ring : I → Obs) (need : I → Out)
    (x y : I) (same : ring x = ring y) (diff : need x ≠ need y) :
    ¬ ∃ recover : Obs → Out, ∀ z, recover (ring z) = need z := by
  rintro ⟨f, hf⟩
  exact diff ((hf x).symm.trans ((congrArg f same).trans (hf y)))

theorem cow_scrub (live retired : I → Prop) (before after : I → Nat)
    (disjoint : ∀ i, live i → ¬ retired i)
    (writes : ∀ i, ¬ retired i → after i = before i) :
    ∀ i, live i → after i = before i := fun i h => writes i (disjoint i h)

theorem compact_left_pad (n : Nat) (xs : List I) :
    ((List.replicate n (none : Option I)) ++ xs.map some).filterMap id = xs := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

-- 6. Integer mass tree. Node capital is probability times wealth in common units.
inductive BetTree where
  | leaf (mass capital : Nat)
  | fork (mass capital : Nat) (l r : BetTree)

def BetTree.cap : BetTree → Nat
  | .leaf _ c | .fork _ c _ _ => c

def BetTree.fair : BetTree → Prop
  | .leaf _ _ => True
  | .fork _ c l r => l.cap + r.cap ≤ c ∧ l.fair ∧ r.fair

def BetTree.hit (q : Nat) : BetTree → Nat
  | .leaf m c => if q * m ≤ c then m else 0
  | .fork m c l r => if q * m ≤ c then m else l.hit q + r.hit q

theorem ville_tree (q : Nat) (t : BetTree) (hf : t.fair) : q * t.hit q ≤ t.cap := by
  induction t with
  | leaf m c =>
    simp only [BetTree.hit, BetTree.cap]
    split <;> simp_all
  | fork m c l r il ir =>
    obtain ⟨h, hl, hr⟩ := hf
    simp only [BetTree.hit, BetTree.cap]
    split
    · assumption
    · rw [Nat.mul_add]
      exact Nat.le_trans (Nat.add_le_add (il hl) (ir hr)) h

theorem directed_bet (w up down stake : Nat)
    (hu : up ≤ w + stake) (hd : down + stake ≤ w) : up + down ≤ 2 * w := by omega

theorem codec_injective {Y : Type} (enc : I → Y) (dec : Y → Option I)
    (rt : ∀ i, dec (enc i) = some i) {a b : I} (h : enc a = enc b) : a = b :=
  Option.some.inj ((rt a).symm.trans ((congrArg dec h).trans (rt b)))

theorem ghost_isolated (id ghost : I) (hne : id ≠ ghost) (a : Audit I) :
    live (kill a (fun i => i = ghost)) id ↔ live a id := by simp [live, kill, hne]

-- 7. Signed payload bound for 55+56+56+56+56 bits, and native SUM variant.
theorem low_guard (s : Int) (lo : -(127 * (2^55 - 1)) ≤ s)
    (hi : s ≤ 127 * (2^55 - 1)) : -(2^62) < s ∧ s < 2^62 := by omega

theorem other_guard (s carry : Int) (lo : -(127 * 2^56) ≤ s) (hi : s ≤ 127 * 2^56)
    (cl : -127 ≤ carry) (ch : carry ≤ 127) :
    -(2^63) < s + carry ∧ s + carry < 2^63 := by omega

theorem packed_count (s c : Int) (lo : -(127 * 2^49) ≤ s) (hi : s ≤ 127 * 2^49)
    (cl : 0 ≤ c) (ch : c ≤ 127) :
    -(2^63) < 128*s+c ∧ 128*s+c < 2^63 ∧
    (128*s+c) / 128 = s ∧ (128*s+c) % 128 = c := by omega

theorem binary32_safe (m : Nat) (h : m ≤ 2^24-1) : 127 * 2^22 * m ≤ 2^53 := by omega

theorem bf16_safe (m : Nat) (h : m ≤ 2^8-1) : 127 * 2^28 * m ≤ 2^53 := by omega

theorem lost_bit : (8 * 2^27 + 1) * 2^23 + 1 = 2^53 + 2^23 + (1 : Nat) := by decide

-- Factorization criterion with a constructive section on realized images.
theorem survivor_factorization {X Y : Type} (view : I → X) (out : I → Y)
    (sectionOf : X → I) (realized : ∀ x, view (sectionOf x) = x) :
    (∀ a b, view a = view b → out a = out b) ↔
    ∃ f : X → Y, (∀ i, out i = f (view i)) ∧
      ∀ g : X → Y, (∀ i, out i = g (view i)) → g = f := by
  constructor
  · intro constant
    refine ⟨fun x => out (sectionOf x), fun i => constant _ _ (realized _).symm, ?_⟩
    intro g equal
    funext x
    exact ((equal (sectionOf x)).trans (congrArg g (realized x))).symm
  · rintro ⟨f, agree, _⟩ a b h
    rw [agree a, agree b, h]

theorem admission_crossover (fixedN fixedP readsN readsP : Int) :
    fixedP + readsP < fixedN + readsN ↔ fixedP - fixedN < readsN - readsP := by omega

-- Interval containment for a ring at a proper positive cut after overflow.
theorem oldest_evicted (T c r : Nat) (hr : 0 < r) (overflow : r < T)
    (earlier : c < T) (positive : 0 < c) :
    c - r < T - r ∧ c - r < c := by omega

theorem first_dirty_prefix (dirty : Nat → Prop) (t : Nat) (atCut : dirty t)
    (before : ∀ j, j < t → ¬ dirty j) (c : Nat) :
    (∀ j, j < c → ¬ dirty j) ↔ c ≤ t := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun hc => h t hc atCut)
  · exact fun h j hj => before j (Nat.lt_of_lt_of_le hj h)

-- An additive wire count stays in the first field up to and including 127.
theorem packed_add (s t a b : Int) :
    (128*s+a) + (128*t+b) = 128*(s+t)+(a+b) := by omega

theorem sharp_range_midpoint :
    let a : Nat := 2^24 - 1
    let b := a
    let exact := (65*a - 61*a)*2^23 + b
    let middle := (2^26-2)*2^23
    65*a > 2^30 ∧ exact + 1 = middle ∧
      (65*a - 61*a + 2)*2^23 = middle ∧
      (2^26-4)*2^23 < exact ∧ ((2^26-4)/4)%2 = 1 := by decide

#print axioms survivor_factorization
#print axioms admission_crossover
#print axioms oldest_evicted
#print axioms first_dirty_prefix
#print axioms packed_add
#print axioms sharp_range_midpoint
#print axioms join_assoc
#print axioms join_comm
#print axioms join_idem
#print axioms sticky
#print axioms hybrid_hot_cold
#print axioms total_perm
#print axioms subtract_subset
#print axioms rebuild_any
#print axioms orphan_floor
#print axioms exclusive_identical
#print axioms orthogonal_unchanged
#print axioms consensus
#print axioms all_subsets_safe
#print axioms veto_priority
#print axioms affine_pair_guard
#print axioms margin_needed
#print axioms no_transfer
#print axioms lift_step
#print axioms least_dirty
#print axioms dirty_union
#print axioms ring_no_inverse
#print axioms cow_scrub
#print axioms compact_left_pad
#print axioms ville_tree
#print axioms directed_bet
#print axioms codec_injective
#print axioms ghost_isolated
#print axioms low_guard
#print axioms other_guard
#print axioms packed_count
#print axioms binary32_safe
#print axioms bf16_safe
#print axioms lost_bit
end Seven
