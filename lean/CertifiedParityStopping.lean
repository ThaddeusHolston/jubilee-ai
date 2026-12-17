import Init

/- V4-M41. S06 count compiler, exact replay filter and continuation bound.
   All arithmetic here is over naturals. Codes are values, not memory addresses. -/
namespace M41

inductive Mark where
  | drop | wait | win
  deriving DecidableEq, Repr

open Mark

def judge (a r p q : Nat) : Mark :=
  if a*q ≤ p then drop else if r*p ≤ q then win else wait

-- A conservative interval at a common positive scale, with inclusive exits.
def filterStep (a r p q lo hi unit : Nat) : Mark :=
  if a*unit ≤ lo then drop
  else if r*hi ≤ unit then win
  else if hi < a*unit ∧ unit < r*lo then wait
  else judge a r p q

theorem filter_exact (a r p q lo hi unit : Nat)
    (hq : 0 < q) (hu : 0 < unit) (sep : 1 < r*a)
    (l : lo*q ≤ p*unit) (h : p*unit ≤ hi*q) :
    filterStep a r p q lo hi unit = judge a r p q := by
  have low (b : a*unit ≤ lo) : a*q ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ hu
    rw [Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right q b) l
  have high (b : r*hi ≤ unit) : r*p ≤ q := by
    apply Nat.le_of_mul_le_mul_right _ hu
    rw [Nat.mul_assoc, Nat.mul_comm q unit]
    exact Nat.le_trans (Nat.mul_le_mul_left r h) (by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ b)
  unfold filterStep
  split
  next b => simp [judge, low b]
  split
  next b =>
    have z := high b
    have nd : ¬ a*q ≤ p := by
      intro e
      have v := Nat.mul_le_mul_left r e
      rw [← Nat.mul_assoc] at v
      have bad := Nat.mul_lt_mul_of_pos_right sep hq
      rw [Nat.one_mul] at bad
      exact (Nat.not_le_of_gt bad) (Nat.le_trans v z)
    simp [judge, nd, z]
  split
  next b =>
    have nd : p < a*q := by
      apply Nat.lt_of_mul_lt_mul_right
      rw [Nat.mul_right_comm a]
      exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right b.1 hq)
    have nw : q < r*p := by
      suffices q*unit < r*p*unit from Nat.lt_of_mul_lt_mul_right this
      rw [Nat.mul_comm q unit, Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le (by rw [← Nat.mul_assoc]; exact
        Nat.mul_lt_mul_of_pos_right b.2 hq) (Nat.mul_le_mul_left r l)
    simp [judge, Nat.not_le_of_gt nd, Nat.not_le_of_gt nw]
  rfl

-- true = strict, false = inclusive. Cut d is the first passing match count.
def pass (s : Bool) (x y : Nat) : Prop := if s then x < y else x ≤ y
instance (s : Bool) (x y : Nat) : Decidable (pass s x y) := by
  unfold pass; infer_instance

def Cut (s : Bool) (x y d : Nat) : Prop :=
  ∀ m, pass s x (y * 31^m) ↔ d ≤ m

def tick (s : Bool) (x y d : Nat) : Nat :=
  if pass s (x*16) (y*31^d) then 0 else 1

theorem advance_cut {s : Bool} {x y d : Nat} (h : Cut s x y d) :
    Cut s (x*16) y (d + tick s x y d) := by
  intro m
  have bound : tick s x y d ≤ 1 := by unfold tick; split <;> decide
  rcases Nat.lt_trichotomy m d with lt | eq | gt
  · have hn : ¬ pass s x (y*31^m) := fun p => (Nat.not_le_of_gt lt) ((h m).mp p)
    cases s <;> simp [pass] at hn ⊢ <;> omega
  · subst m
    unfold tick
    split <;> simp_all
  · have hm : m = (m-1)+1 := by omega
    have z := (h (m-1)).mpr (by omega)
    have t : d + tick s x y d ≤ m := by omega
    rw [iff_true_intro t, iff_true]
    conv => rhs; rhs; rw [hm, Nat.pow_succ]
    rw [← Nat.mul_assoc]
    cases s <;> simp [pass] at z ⊢ <;> omega

def D (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => D a n + tick true (16^n) a (D a n)

def C : Nat → Nat
  | 0 => 3
  | n+1 => C n + tick false (4096*16^n) 1 (C n)

theorem cutD (a n : Nat) (ha : 1 < a) : Cut true (16^n) a (D a n) := by
  induction n with
  | zero =>
    intro m
    have ge : a*1 ≤ a*31^m := Nat.mul_le_mul_left a (Nat.pow_pos (by decide))
    simp [D, pass] at ge ⊢
    omega
  | succ n ih =>
    rw [D, Nat.pow_succ]
    exact advance_cut ih

theorem cutC (n : Nat) : Cut false (4096*16^n) 1 (C n) := by
  induction n with
  | zero =>
    intro m
    simp only [C, pass, Bool.false_eq_true, ite_false, Nat.one_mul, Nat.pow_zero, Nat.mul_one]
    constructor
    · intro h
      apply Nat.le_of_not_lt
      intro l
      have h' := Nat.pow_le_pow_right (n := 31) (by decide) (show m ≤ 2 by omega)
      exact (show ¬4096 ≤ 31^2 by decide) (Nat.le_trans h h')
    · intro h
      exact Nat.le_trans (show 4096 ≤ 31^3 by decide) (Nat.pow_le_pow_right (by decide) h)
  | succ n ih =>
    rw [C, Nat.pow_succ, ← Nat.mul_assoc]
    exact advance_cut ih

def exactMark (a n m : Nat) := judge a 4096 (16^n) (31^m)
def classify (d c m : Nat) := if m < d then drop else if c ≤ m then win else wait

theorem compiled_exact (a n m : Nat) (ha : 1 < a) :
    classify (D a n) (C n) m = exactMark a n m := by
  have hd := cutD a n ha m
  have hc := cutC n m
  simp [pass] at hd hc
  have e : m < D a n ↔ a * 31^m ≤ 16^n := by omega
  simp only [classify, exactMark, judge, e, ← hc]

theorem gap_bound (a n k : Nat) (ha : 1 < a) (hk : 4096*a ≤ 31^k) :
    C n ≤ D a n + k := by
  have d := (cutD a n ha (D a n)).mpr (Nat.le_refl _)
  apply (cutC n _).mp
  simp [pass] at d ⊢
  rw [Nat.pow_add, Nat.mul_comm (31^D a n)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt d)) (by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hk)

def barrier (t : Nat) := 40*t*(t+1)
def top := 2^64 - 1

theorem ticket_budget (t : Nat) (h : t ≤ top) : 4096 * barrier t ≤ 31^30 := by
  have b : barrier t ≤ barrier top :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.add_le_add_right h 1)
  exact Nat.le_trans (Nat.mul_le_mul_left 4096 b) (by decide)

theorem five_bits (t n m : Nat) (ht : t ≤ top) (ha : 1 < barrier t)
    (live : exactMark (barrier t) n m = wait) :
    D (barrier t) n ≤ m ∧ m - D (barrier t) n < 30 := by
  have b := gap_bound _ n _ ha (ticket_budget t ht)
  rw [← compiled_exact _ _ _ ha] at live
  unfold classify at live
  split at live
  · contradiction
  split at live
  · contradiction
  omega

-- The device receives the drop increment and shared new gap, no products.
def residual (r b inc gap : Nat) : Mark × Nat :=
  if r+b < inc then (drop, 0)
  else if gap ≤ r+b-inc then (win, 0) else (wait, r+b-inc)

theorem residual_step (a n m b : Nat) (ha : 1 < a) (hm : D a n ≤ m) :
    residual (m-D a n) b (tick true (16^n) a (D a n)) (C (n+1)-D a (n+1)) =
      (exactMark a (n+1) (m+b),
       if exactMark a (n+1) (m+b) = wait then m+b-D a (n+1) else 0) := by
  rw [← compiled_exact _ _ _ ha]
  unfold residual classify
  have step : D a (n+1) = D a n + tick true (16^n) a (D a n) := rfl
  rw [step]
  split
  · rw [ite_eq_left (by omega : m+b < D a n + tick true (16^n) a (D a n))]
    rfl
  · rw [ite_eq_right (by omega : ¬m+b < D a n + tick true (16^n) a (D a n))]
    split
    · rw [ite_eq_left (by omega : C (n+1) ≤ m+b)]
      rfl
    · rw [ite_eq_right (by omega : ¬ C (n+1) ≤ m+b)]
      simp
      omega

abbrev Hit := Option (Nat × Mark)

def first (n : Nat) : List Mark → Hit
  | [] => none
  | wait :: xs => first (n+1) xs
  | e :: _ => some (n+1,e)

structure Box (a r : Nat) where
  p : Nat
  q : Nat
  lo : Nat
  hi : Nat
  unit : Nat
  positive : 0 < q
  scale : 0 < unit
  left : lo*q ≤ p*unit
  right : p*unit ≤ hi*q

theorem interval_first {a r : Nat} (xs : List (Box a r)) (sep : 1 < r*a) :
    first 0 (xs.map fun x => filterStep a r x.p x.q x.lo x.hi x.unit) =
    first 0 (xs.map fun x => judge a r x.p x.q) := by
  apply congrArg (first 0)
  exact List.map_congr_left fun x _ => filter_exact _ _ _ _ _ _ _ x.positive x.scale sep x.left x.right

def serial (a : Nat) : Nat → Nat → List Bool → Hit
  | _, _, [] => none
  | n, m, x :: xs =>
    let e := exactMark a (n+1) (m+x.toNat)
    if e = wait then serial a (n+1) (m+x.toNat) xs else some (n+1,e)

def device (a : Nat) : Nat → Nat → List Bool → Hit
  | _, _, [] => none
  | n, r, x :: xs =>
    let z := residual r x.toNat (tick true (16^n) a (D a n)) (C (n+1)-D a (n+1))
    if z.1 = wait then device a (n+1) z.2 xs else some (n+1,z.1)

theorem first_refines (a : Nat) (ha : 1 < a) (xs : List Bool) (n m : Nat)
    (hm : D a n ≤ m) :
    device a n (m-D a n) xs = serial a n m xs := by
  induction xs generalizing n m with
  | nil => rfl
  | cons x xs ih =>
    simp only [device, serial, residual_step a n m _ ha hm]
    split
    next waitNow =>
      have h := waitNow
      rw [← compiled_exact _ _ _ ha] at h
      have ok : D a (n+1) ≤ m+x.toNat := by
        unfold classify at h
        split at h
        · contradiction
        omega
      simp [ih _ _ ok]
    next => simp

-- Minimal rank wins. B exceeds every id, H bounds every lane tape.
-- Timeout sorts before every drop. Later drops sort before earlier drops.
def rank (H B id : Nat) : Hit → Nat
  | some (n,win) => n*B+id
  | some (n,drop) => (H+1)*B + 1 + (H-n)
  | _ => (H+1)*B

abbrev Lane := Nat × List Bool
def reduce {α : Type} (z : Nat) (f : α → Nat) : List α → Nat
  | [] => z
  | x :: xs => min (f x) (reduce z f xs)

theorem reduce_perm {α : Type} (z : Nat) (f : α → Nat) {xs ys : List α}
    (p : xs.Perm ys) : reduce z f xs = reduce z f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [reduce, ih]
  | swap => simp only [reduce, Nat.min_left_comm]
  | trans _ _ l r => exact Eq.trans l r

theorem reduce_append {α : Type} (z : Nat) (f : α → Nat) (xs ys : List α) :
    reduce z f (xs ++ ys) = min (reduce z f xs) (reduce z f ys) := by
  induction xs with
  | nil =>
    have h : reduce z f ys ≤ z := by
      induction ys with
      | nil => exact Nat.le_refl _
      | cons y ys ih => exact Nat.le_trans (Nat.min_le_right _ _) ih
    simp only [List.nil_append, reduce]
    omega
  | cons x xs ih => simp only [List.cons_append, reduce, ih, Nat.min_assoc]

def cpu (a H B : Nat) (x : Lane) := rank H B x.1 (serial a 0 0 x.2)
def gpu (a H B : Nat) (x : Lane) := rank H B x.1 (device a 0 0 x.2)

theorem projected_stop (a H B z : Nat) (ha : 1 < a) (keep : Lane → Bool)
    (xs ys : List Lane) (p : xs.Perm ys) :
    reduce z (gpu a H B) (xs.filter keep) = reduce z (cpu a H B) (ys.filter keep) := by
  have h : gpu a H B = cpu a H B := by
    funext x
    have same := first_refines a ha x.2 0 0 (show D a 0 ≤ 0 from Nat.le_refl 0)
    exact congrArg (rank H B x.1) same
  rw [h]
  exact reduce_perm _ _ (p.filter keep)

-- Exact certificate for reusing a previously issued global rank.
theorem unchanged_iff {α : Type} (z : Nat) (f : α → Nat)
    (keep : α → Bool) (xs : List α) :
    reduce z f xs = reduce z f (xs.filter keep) ↔
      reduce z f (xs.filter keep) ≤ reduce z f (xs.filter (fun x => !(keep x))) := by
  have part : reduce z f xs =
      min (reduce z f (xs.filter keep)) (reduce z f (xs.filter (fun x => !(keep x)))) := by
    induction xs with
    | nil => simp [reduce]
    | cons x xs ih =>
      cases h : keep x <;> simp [h, reduce, ih] <;> omega
  rw [part]
  omega

structure Event where
  owner : Nat
  ticket : Nat
  lanes : List Lane

def logRow (z : Nat) (f : Lane → Nat) (e : Event) :=
  (e.owner, e.ticket, reduce z f e.lanes)

-- A surviving event can lose competitors. It must retain a minimizing witness.
theorem stream_projection (a H B z : Nat) (ha : 1 < a) (ys : List Event)
    (retain : Event → Bool) (keep : Event → Lane → Bool)
    (cert : ∀ e ∈ ys, retain e = true →
       reduce z (cpu a H B) (e.lanes.filter (keep e)) ≤
       reduce z (cpu a H B) (e.lanes.filter fun x => !(keep e x)))
    (wire : List (Nat × Nat × Nat) → List UInt8) :
    wire ((ys.filter retain).map (logRow z (gpu a H B))) =
    wire ((ys.filter retain).map fun e =>
      (e.owner, e.ticket, reduce z (cpu a H B) (e.lanes.filter (keep e)))) := by
  apply congrArg wire
  apply List.map_congr_left
  intro e he
  obtain ⟨mem, kept⟩ := List.mem_filter.mp he
  have allKeep := projected_stop a H B z ha (fun _ => true) e.lanes e.lanes (.refl _)
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at allKeep
  simp only [logRow, allKeep, (unchanged_iff _ _ _ _).mpr (cert e mem kept)]

-- Lower bound. At the largest ticket, encode independent counts by late matches.
def late (m : Fin 30) (j : Nat) := j - (33-m.val)

theorem late_path (m : Fin 30) (j : Nat) :
    late m 0 = 0 ∧ late m 33 = m.val ∧
    (late m (j+1) = late m j ∨ late m (j+1) = late m j + 1) := by
  unfold late
  omega

theorem reachable_live (m : Fin 30) (j : Nat) (hj : j ≤ 33) :
    exactMark (barrier top) j (late m j) = wait := by
  have nd : 16^j < barrier top * 31^late m j := by
    have small : 16^33 < barrier top := by decide
    have pos : 1 ≤ 31^late m j := Nat.pow_pos (by decide)
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hj)
      (Nat.lt_of_lt_of_le small (by simpa using Nat.mul_le_mul_left (barrier top) pos))
  have nw : 31^late m j < 4096*16^j := by
    by_cases zero : late m j = 0
    · rw [zero, Nat.pow_zero]
      have le : 1 ≤ 16^j := Nat.pow_pos (by decide)
      exact Nat.lt_of_lt_of_le (show 1 < 4096*1 by decide) (Nat.mul_le_mul_left _ le)
    have t : late m j + (33-j) ≤ 29 := by unfold late at *; omega
    have e : j+(33-j) = 33 := by omega
    have bound := Nat.pow_le_pow_right (n := 31) (by decide) t
    have z := Nat.lt_of_le_of_lt bound (show 31^29 < 4096*16^33 by decide)
    rw [Nat.pow_add] at z
    have lhs := Nat.mul_le_mul_left (31^late m j) (Nat.pow_le_pow_left
      (show 16 ≤ 31 by decide) (33-j))
    apply Nat.lt_of_mul_lt_mul_right (a := 16^(33-j))
    rw [Nat.mul_assoc, ← Nat.pow_add, e]
    exact Nat.lt_of_le_of_lt lhs z
  simp [exactMark, judge, Nat.not_le_of_gt nd, Nat.not_le_of_gt nw]

def reaches (m : Fin 30) (k : Nat) : Prop := 4096*16^(33+k) ≤ 31^(m.val+k)
instance (m : Fin 30) (k : Nat) : Decidable (reaches m k) := by
  unfold reaches; infer_instance

def Arrives (m : Fin 30) (k : Nat) : Prop :=
  reaches m k ∧ ∀ j, j < k → ¬ reaches m j

-- Target matches every time, all other lanes mismatch. Even when every other
-- lane drops, a live target prevents the composite alarm.
theorem selector (m u : Fin 30) (k : Nat) :
    (exactMark (barrier top) (33+k) (m.val+k) = if reaches m k then win else wait) ∧
    exactMark (barrier top) (33+k) u.val ≠ win := by
  have x : 16^33 < barrier top * 31^m.val := by
    have p : 1 ≤ 31^m.val := Nat.pow_pos (by decide)
    exact Nat.lt_of_lt_of_le (show 16^33 < barrier top by decide)
      (by simpa using Nat.mul_le_mul_left (barrier top) p)
  have nd : 16^(33+k) < barrier top * 31^(m.val+k) := by
    rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_le x (Nat.pow_le_pow_left (by decide) k) (Nat.pow_pos (by decide))
  have nw : 31^u.val < 4096 * 16^(33+k) := by
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show u.val ≤ 29 by omega))
      (Nat.lt_of_lt_of_le (show 31^29 < 4096*16^33 by decide)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))))
  constructor
  · simp [exactMark, judge, Nat.not_le_of_gt nd, reaches]
  · simp [exactMark, judge, Nat.not_le_of_gt nw]
    split <;> decide

theorem distinguishable (m : Fin 30) : ∃ k ≤ 151, Arrives m k := by
  have search (b : Nat) (p : reaches m b) : ∃ k ≤ b, Arrives m k := by
    induction b with
    | zero => exact ⟨0, Nat.le_refl _, p, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    | succ b ih =>
      by_cases prev : reaches m b
      · obtain ⟨k,h,t⟩ := ih prev
        exact ⟨k,Nat.le_succ_of_le h,t⟩
      refine ⟨b+1, Nat.le_refl _, p, ?_⟩
      intro j hj q
      apply prev
      unfold reaches at q ⊢
      have v : j + (b-j) = b := by omega
      have mul := Nat.mul_le_mul q (Nat.pow_le_pow_left (show 16 ≤ 31 by decide) (b-j))
      rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_assoc, Nat.add_assoc m.val, v] at mul
      exact mul
  apply search
  exact Nat.le_trans (show 4096*16^(33+151) ≤ 31^151 by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

theorem different_times {m u : Fin 30} {k : Nat} (lt : m.val < u.val)
    (x : Arrives m k) (y : Arrives u k) : False := by
  cases k with
  | zero =>
    exact (show ¬ 4096*16^33 ≤ 31^29 by decide) (Nat.le_trans x.1
      (Nat.pow_le_pow_right (by decide) (show m.val + 0 ≤ 29 by omega)))
  | succ k =>
    apply y.2 k (Nat.lt_succ_self k)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_succ _))) (Nat.le_trans x.1 (Nat.pow_le_pow_right (by decide)
        (show m.val + (k+1) ≤ u.val+k by omega)))

def digits (L : Nat) (x : Fin (30^L)) (i : Fin L) : Fin 30 :=
  ⟨x.val / 30^i.val % 30, Nat.mod_lt _ (by decide)⟩

theorem digits_injective (L : Nat) : Function.Injective (digits L) := by
  have aux (n x y : Nat) (hx : x < 30^n) (hy : y < 30^n)
      (eq : ∀ i < n, x/30^i % 30 = y/30^i % 30) : x = y := by
    induction n generalizing x y with
    | zero => rw [Nat.pow_zero] at hx hy; omega
    | succ n ih =>
      rw [Nat.pow_succ] at hx hy
      have h := eq 0 (Nat.succ_pos _)
      simp only [Nat.pow_zero, Nat.div_one] at h
      have q : x/30 = y/30 := by
        apply ih _ _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx)
          ((Nat.div_lt_iff_lt_mul (by decide)).mpr hy)
        intro i hi
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
        exact eq (i+1) (Nat.succ_lt_succ hi)
      omega
  intro x y h
  exact Fin.ext (aux _ _ _ x.isLt y.isLt fun i hi => congrArg Fin.val (congrFun h ⟨i,hi⟩))

-- All evidence-dependent memory at the cut is in 'state'. Future inputs
-- select a coordinate. Shared ticket, lane identities and clock are fixed.
theorem state_lower (L N : Nat) (state : (Fin L → Fin 30) → Fin N)
    (readTime : Fin N → Fin L → Nat)
    (correct : ∀ x i, Arrives (x i) (readTime (state x) i)) :
    30^L ≤ N := by
  have inj : Function.Injective state := by
    intro x y e
    funext i
    have h := correct x i
    rw [e] at h
    rcases Nat.lt_trichotomy (x i).val (y i).val with lt | eq | gt
    · exact False.elim (different_times lt h (correct y i))
    · exact Fin.ext eq
    · exact False.elim (different_times gt (correct y i) h)
  let f := state ∘ digits L
  have uniq : ((List.finRange (30^L)).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h eq => h (digits_injective L (inj eq))) (List.nodup_finRange _)
  have count := uniq.length_le_of_subset (l₂ := List.finRange N) (fun a _ => List.mem_finRange a)
  simpa using count

theorem four_lane_bits (w : Nat) (state : (Fin 4 → Fin 30) → Fin (2^w))
    (readTime : Fin (2^w) → Fin 4 → Nat)
    (correct : ∀ x i, Arrives (x i) (readTime (state x) i)) : 20 ≤ w := by
  have n := state_lower _ _ state readTime correct
  apply Nat.le_of_not_lt
  intro lt
  have h := Nat.pow_le_pow_right (n := 2) (by decide) (show w ≤ 19 by omega)
  exact (show ¬ 30^4 ≤ 2^19 by decide) (Nat.le_trans n h)

-- Chronological admissions. bank stores unique keys. The potential tapes for
-- each event are independent of which rivals happen to be enrolled.
abbrev Bank := List Nat
abbrev Row := Nat × Nat × Nat
abbrev Policy := Event → List Lane → Nat
abbrev Alarm := Event → Nat → Bool

def active (e : Event) (b : Bank) := e.lanes.filter fun l => decide (l.1 ∈ b)
def grow (b : Bank) (key : Nat) (yes : Bool) : Bank :=
  if yes && !(decide (key ∈ b)) then key :: b else b

def run (f : Policy) (alarm : Alarm) : Bank → List Event → Bank × List Row
  | b, [] => (b, [])
  | b, e :: es =>
    let v := f e (active e b)
    let tail := run f alarm (grow b e.owner (alarm e v)) es
    (tail.1, (e.owner,e.ticket,v) :: tail.2)

-- Local check on the FULL trajectory only, no counterfactual bank in recursion.
def Certified (f : Policy) (alarm : Alarm) (k : Nat → Bool) : Bank → List Event → Prop
  | _, [] => True
  | b, e :: es =>
    let xs := active e b
    let v := f e xs
    (k e.owner = true → v = f e (xs.filter fun l => k l.1)) ∧
    Certified f alarm k (grow b e.owner (alarm e v)) es

theorem raw_projection (f g : Policy) (same : ∀ e xs, f e xs = g e xs)
    (alarm : Alarm) (k : Nat → Bool) (es : List Event) (b : Bank)
    (valid : Certified f alarm k b es) :
    run g alarm (b.filter k) (es.filter fun e => k e.owner) =
      ((run f alarm b es).1.filter k, (run f alarm b es).2.filter fun row => k row.1) := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    simp only [Certified] at valid
    have tail := ih _ valid.2
    have splitBank : active e (b.filter k) = (active e b).filter (fun l => k l.1) := by
      simp [active, List.filter_filter, Bool.and_comm]
    cases h : k e.owner with
    | false =>
      have gone (v : Bool) : (grow b e.owner v).filter k = b.filter k := by
        unfold grow
        split <;> simp [h]
      rw [gone] at tail
      simpa only [List.filter_cons, h, Bool.false_eq_true, ite_false, run] using tail
    | true =>
      have retain (v : Bool) : (grow b e.owner v).filter k = grow (b.filter k) e.owner v := by
        simp [grow, List.mem_filter, h]
        split <;> simp [h]
      rw [retain] at tail
      have agree : g e (active e (b.filter k)) = f e (active e b) := by
        rw [← same, splitBank, ← valid.1 h]
      simp only [List.filter_cons, h, ite_true, run, agree, tail]

-- Immutable root. Compare the epoch and replace BOTH fields in one abstract step.
structure Root (α : Type) where
  epoch : Nat
  image : α

def publish {α : Type} (expected limit : Nat) (next : α) (current : Root α) : Root α :=
  if expected = current.epoch ∧ current.epoch < limit then ⟨expected+1,next⟩ else current

theorem stale_excluded {α : Type} (r : Root α) (limit : Nat) (new lateImage : α)
    (room : r.epoch < limit) :
    publish r.epoch limit lateImage (publish r.epoch limit new r) =
      (⟨r.epoch+1,new⟩ : Root α) := by
  simp [publish, room]

-- Time-sharded reduction is safe after the ordered prefix counts are known.
def marks (a : Nat) : Nat → Nat → List Bool → List Mark
  | _, _, [] => []
  | n, m, x :: xs =>
    exactMark a (n+1) (m+x.toNat) :: marks a (n+1) (m+x.toNat) xs

theorem ordered_marks (a n m : Nat) (xs : List Bool) :
    first n (marks a n m xs) = serial a n m xs := by
  induction xs generalizing n m with
  | nil => rfl
  | cons x xs ih =>
    cases h : exactMark a (n+1) (m+x.toNat) <;> simp [marks, serial, h, first, ih]

def stamp : Nat → List Mark → List (Nat × Mark)
  | _, [] => []
  | n, x :: xs => (n+1,x) :: stamp (n+1) xs

def code (H : Nat) : Hit → Nat
  | some (i,drop) => 2*i
  | some (i,win) => 2*i+1
  | _ => 2*(H+1)

theorem time_min (H n : Nat) (xs : List Mark) (len : n+xs.length ≤ H) :
    reduce (2*(H+1)) (fun p => code H (some p)) (stamp n xs) = code H (first n xs) ∧
    2*(n+1) ≤ code H (first n xs) ∧ code H (first n xs) ≤ 2*(H+1) := by
  induction xs generalizing n with
  | nil => simp [reduce, stamp, code, first] at *; omega
  | cons x xs ih =>
    rw [List.length_cons] at len
    obtain ⟨e, l, h⟩ := ih (n+1) (by omega)
    rw [stamp, reduce, e]
    cases x <;> simp only [first, code] at l h ⊢ <;> omega

theorem time_shards (a H : Nat) (xs : List Bool)
    (len : (marks a 0 0 xs).length ≤ H) (arrivals : List (Nat × Mark))
    (order : arrivals.Perm (stamp 0 (marks a 0 0 xs))) :
    reduce (2*(H+1)) (fun p => code H (some p)) arrivals = code H (serial a 0 0 xs) := by
  rw [reduce_perm _ _ order, (time_min H 0 _ (by simpa using len)).1, ordered_marks]

-- A five-bit unsigned lane with sticky terminal tags. The subtract is guarded.
def packStep (r b inc gap : Nat) : Nat :=
  if 30 ≤ r then r else
  let s := (r + b) % 32
  if s < inc then 30 else
  let z := (s - inc) % 32
  if gap ≤ z then 31 else z

def tag (z : Mark × Nat) : Nat :=
  match z.1 with
  | drop => 30
  | win => 31
  | wait => z.2

theorem bounded_step (r b inc gap : Nat) (hr : r < 30) (hb : b ≤ 1) (hg : gap ≤ 30) :
    packStep r b inc gap = tag (residual r b inc gap) ∧
    packStep r b inc gap < 32 ∧
    (packStep r b inc gap < 30 ↔ (residual r b inc gap).1 = wait) := by
  have s : (r+b) % 32 = r+b := Nat.mod_eq_of_lt (by omega)
  have z : (r+b-inc) % 32 = r+b-inc := Nat.mod_eq_of_lt (by omega)
  simp only [packStep, residual, Nat.not_le_of_gt hr, ite_false, s, z]
  split
  · simp [tag]
  · split
    · simp [tag]
    · simp [tag]; omega

theorem packed_exact (t n m : Nat) (b : Bool) (ht : t ≤ top) (ha : 1 < barrier t)
    (live : exactMark (barrier t) n m = wait) :
    let a := barrier t
    let z := packStep (m-D a n) b.toNat (tick true (16^n) a (D a n)) (C (n+1)-D a (n+1))
    z = tag (exactMark a (n+1) (m+b.toNat), m+b.toNat-D a (n+1)) ∧ z < 32 := by
  obtain ⟨l,h⟩ := five_bits t n m ht ha live
  have gap := gap_bound _ (n+1) _ ha (ticket_budget t ht)
  have e := bounded_step _ b.toNat (tick true (16^n) (barrier t) (D (barrier t) n))
    (C (n+1)-D (barrier t) (n+1)) h (by cases b <;> decide) (by omega)
  rw [residual_step _ _ _ _ ha l] at e
  refine ⟨e.1.trans ?_,e.2.1⟩
  cases exactMark (barrier t) (n+1) (m+b.toNat) <;> rfl

-- Equal ordered rows force every local test on the full trajectory.
-- This converse would be false for final membership alone.
theorem necessary (f : Policy) (alarm : Alarm) (k : Nat → Bool)
    (es : List Event) (b : Bank)
    (rows : (run f alarm (b.filter k) (es.filter fun e => k e.owner)).2 =
      (run f alarm b es).2.filter fun row => k row.1) :
    Certified f alarm k b es := by
  induction es generalizing b with
  | nil => trivial
  | cons e es ih =>
    have splitBank : active e (b.filter k) = (active e b).filter (fun l => k l.1) := by
      simp [active, List.filter_filter, Bool.and_comm]
    simp only [Certified]
    cases h : k e.owner with
    | false =>
      have gone (v : Bool) : (grow b e.owner v).filter k = b.filter k := by
        unfold grow
        split <;> simp [h]
      refine ⟨by simp, ih _ ?_⟩
      rw [gone]
      simpa only [List.filter_cons, h, Bool.false_eq_true, ite_false, run] using rows
    | true =>
      have retain (v : Bool) : (grow b e.owner v).filter k = grow (b.filter k) e.owner v := by
        simp [grow, List.mem_filter, h]
        split <;> simp [h]
      simp only [List.filter_cons, h, ite_true, run, List.cons.injEq, Prod.mk.injEq,
        true_and] at rows
      refine ⟨fun _ => ?_, ih _ ?_⟩
      · rw [← splitBank, rows.1]
      · rw [retain]
        have rest := rows.2
        rw [rows.1] at rest
        exact rest

def ranked (cmp : Nat → Nat → Nat → Lane → Nat) (H z : Event → Nat) (B : Nat) :
    Policy := fun e => reduce (z e) (cmp (barrier e.ticket) (H e) B)

-- H and the neutral element z can depend on the original event. For legal
-- tickets the compiled policy and the serial one agree at every reachable bank.
theorem certified_iff (H z : Event → Nat) (B : Nat) (alarm : Alarm)
    (k : Nat → Bool) (es : List Event) (b : Bank)
    (positive : ∀ e ∈ es, e.ticket ≠ 0) :
    Certified (ranked cpu H z B) alarm k b es ↔
      run (ranked gpu H z B) alarm (b.filter k) (es.filter fun e => k e.owner) =
        ((run (ranked cpu H z B) alarm b es).1.filter k,
         (run (ranked cpu H z B) alarm b es).2.filter fun row => k row.1) := by
  have eq : run (ranked gpu H z B) alarm (b.filter k) (es.filter fun e => k e.owner) =
      run (ranked cpu H z B) alarm (b.filter k) (es.filter fun e => k e.owner) := by
    suffices aux : ∀ (ys : List Event) (bank : Bank), (∀ e ∈ ys, e.ticket ≠ 0) →
        run (ranked gpu H z B) alarm bank ys = run (ranked cpu H z B) alarm bank ys by
      exact aux _ _ fun e h => positive e (List.mem_filter.mp h).1
    intro ys
    induction ys with
    | nil => intros; rfl
    | cons e ys ih =>
      intro bank pos
      have ht : 1 ≤ e.ticket := Nat.one_le_iff_ne_zero.mpr (pos e (by simp))
      have ha : 1 < barrier e.ticket := Nat.lt_of_lt_of_le (show 1 < 40*1*1 by decide)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 40 ht) (Nat.succ_pos _))
      have same : ranked gpu H z B e = ranked cpu H z B e := by
        funext xs
        have p := projected_stop _ (H e) B (z e) ha (fun _ => true) xs xs (.refl _)
        rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at p
        exact p
      simp only [run, same, ih _ (fun a h => pos a (List.mem_cons_of_mem _ h))]
  rw [eq]
  exact ⟨raw_projection _ _ (fun _ _ => rfl) _ _ _ _, fun h =>
    necessary _ _ _ _ _ (congrArg Prod.snd h)⟩

-- An attained score below the neutral element survives exactly when a
-- minimizing lane survives. Ties at the final drop can have many witnesses.
theorem minimizing_witness {α : Type} (z : Nat) (f : α → Nat)
    (keep : α → Bool) (xs : List α) (realized : reduce z f xs < z) :
    reduce z f xs = reduce z f (xs.filter keep) ↔
      ∃ x ∈ xs, keep x = true ∧ f x = reduce z f xs := by
  have lower (ys : List α) (x : α) (hx : x ∈ ys) : reduce z f ys ≤ f x := by
    induction ys with
    | nil => simp at hx
    | cons y ys ih =>
      rw [reduce]
      rcases List.mem_cons.mp hx with rfl | h
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih h)
  have attained (ys : List α) (h : reduce z f ys < z) :
      ∃ x ∈ ys, f x = reduce z f ys := by
    induction ys with
    | nil => exact False.elim ((Nat.lt_irrefl z) h)
    | cons y ys ih =>
      rw [reduce] at h ⊢
      by_cases le : f y ≤ reduce z f ys
      · exact ⟨y, List.mem_cons_self, (Nat.min_eq_left le).symm⟩
      · obtain ⟨x,hx,e⟩ := ih (by omega)
        exact ⟨x, List.mem_cons_of_mem _ hx, e.trans (by omega)⟩
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := attained (xs.filter keep) (h ▸ realized)
    obtain ⟨m,k⟩ := List.mem_filter.mp hx
    exact ⟨x,m,k,e.trans h.symm⟩
  · rintro ⟨x,hx,k,e⟩
    have le := lower (xs.filter keep) x (List.mem_filter.mpr ⟨hx,k⟩)
    obtain ⟨y,hy,ey⟩ := attained (xs.filter keep) (by omega)
    have bound := lower xs y (List.mem_filter.mp hy).1
    omega

end M41

#print axioms M41.filter_exact
#print axioms M41.advance_cut
#print axioms M41.cutD
#print axioms M41.cutC
#print axioms M41.compiled_exact
#print axioms M41.gap_bound
#print axioms M41.ticket_budget
#print axioms M41.five_bits
#print axioms M41.residual_step
#print axioms M41.interval_first
#print axioms M41.first_refines
#print axioms M41.reduce_perm
#print axioms M41.reduce_append
#print axioms M41.projected_stop
#print axioms M41.unchanged_iff
#print axioms M41.stream_projection
#print axioms M41.late_path
#print axioms M41.reachable_live
#print axioms M41.selector
#print axioms M41.distinguishable
#print axioms M41.different_times
#print axioms M41.digits_injective
#print axioms M41.state_lower
#print axioms M41.four_lane_bits
#print axioms M41.raw_projection
#print axioms M41.stale_excluded
#print axioms M41.ordered_marks
#print axioms M41.time_min
#print axioms M41.time_shards
#print axioms M41.bounded_step
#print axioms M41.packed_exact
#print axioms M41.necessary
#print axioms M41.certified_iff
#print axioms M41.minimizing_witness
