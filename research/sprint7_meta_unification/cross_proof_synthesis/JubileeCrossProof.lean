import Init

/- [PROVED] Abstract contracts only. Chronological product means left word first. -/
set_option autoImplicit false
namespace CrossProof

structure Action (M X : Type) where
  one : M
  join : M → M → M
  run : X → M → X
  left : ∀ a, join one a = a
  right : ∀ a, join a one = a
  assoc : ∀ a b c, join (join a b) c = join a (join b c)
  idle : ∀ s, run s one = s
  seq : ∀ s a b, run s (join a b) = run (run s a) b

namespace Action
variable {M X I : Type} (A : Action M X)

/-- [PROVED] One receipt for a whole block, arbitrary suffix, repeated blocks allowed. -/
theorem debit_iff (a : M) (undo : X → X) :
    (∀ s b, undo (A.run (A.run s a) b) = A.run s b) ↔
    (∀ s, undo (A.run s a) = s) ∧
    (∀ s b, A.run (A.run s a) b = A.run (A.run s b) a) := by
  constructor
  · intro h
    have last (s : X) : undo (A.run s a) = s := by
      simpa only [A.idle] using h s A.one
    refine ⟨last, fun s b => ?_⟩
    have h' := h s (A.join b a)
    rw [A.seq, A.seq, last] at h'
    exact h'
  · rintro ⟨last, commute⟩ s b
    rw [commute, last]

def fold (f : I → M) : List I → M
  | [] => A.one
  | i :: is => A.join (f i) (fold f is)

theorem fold_append (f : I → M) (u v : List I) :
    A.fold f (u ++ v) = A.join (A.fold f u) (A.fold f v) := by
  induction u with
  | nil => simp [fold, A.left]
  | cons _ _ ih => simp [fold, ih, A.assoc]

inductive Tree (I : Type) where
  | empty
  | leaf (i : I)
  | branch (l r : Tree I)

def word : Tree I → List I
  | .empty => []
  | .leaf i => [i]
  | .branch l r => word l ++ word r

def reduce (f : I → M) : Tree I → M
  | .empty => A.one
  | .leaf i => f i
  | .branch l r => A.join (reduce f l) (reduce f r)

def prune (keep : I → Bool) : Tree I → Tree I
  | .empty => .empty
  | .leaf i => if keep i then .leaf i else .empty
  | .branch l r => .branch (prune keep l) (prune keep r)

theorem tree_lift (f : I → M) (keep : I → Bool) (t : Tree I) :
    A.reduce f (prune keep t) = A.fold f ((word t).filter keep) := by
  induction t with
  | empty => rfl
  | leaf i => cases h : keep i <;> simp [prune, h, reduce, word, fold, A.right]
  | branch l r hl hr =>
    simp only [prune, reduce, word, List.filter_append, A.fold_append, hl, hr]

/-- [PROVED] A hot receipt and a tree cut act identically on every initial state.
    No global commutativity, no inverse for the prefix or suffix. -/
theorem two_lifts (f : I → M) (keep : I → Bool) (t : Tree I)
    (u v : List I) (a : M) (undo : X → X)
    (cut : (word t).filter keep = u ++ v)
    (before : A.reduce f t = A.join (A.join (A.fold f u) a) (A.fold f v))
    (last : ∀ s, undo (A.run s a) = s)
    (comm : ∀ s b, A.run (A.run s a) b = A.run (A.run s b) a)
    (s : X) :
    undo (A.run s (A.reduce f t)) = A.run s (A.reduce f (prune keep t)) := by
  rw [before, A.tree_lift, cut, A.fold_append, A.seq, A.seq, A.seq]
  exact (A.debit_iff a undo).2 ⟨last, comm⟩ _ _

/-- [PROVED] For one contiguous erased word the two factorizations follow from the mask. -/
theorem span (f : I → M) (keep : I → Bool) (t : Tree I)
    (u d v : List I) (undo : X → X) (hist : word t = u ++ d ++ v)
    (hu : u.filter keep = u) (hd : d.filter keep = []) (hv : v.filter keep = v)
    (last : ∀ s, undo (A.run s (A.fold f d)) = s)
    (comm : ∀ s b, A.run (A.run s (A.fold f d)) b = A.run (A.run s b) (A.fold f d))
    (s : X) :
    undo (A.run s (A.reduce f t)) = A.run s (A.reduce f (prune keep t)) := by
  have all (w : Tree I) : A.reduce f w = A.fold f (word w) := by
    induction w with
    | empty => rfl
    | leaf i => simp [reduce, word, fold, A.right]
    | branch l r hl hr => simp only [reduce, word, A.fold_append, hl, hr]
  apply A.two_lifts f keep t u v (A.fold f d) undo _ _ last comm s
  · simp [hist, List.filter_append, hu, hd, hv]
  · rw [all, hist, A.fold_append, A.fold_append]
end Action

/-- [PROVED] A constructive section only on realized observations suffices. -/
theorem fiber_on_image {S O Y : Type} (obs : S → O) (goal : S → Y)
    (pick : O → S) (onImage : ∀ s, obs (pick (obs s)) = obs s) :
    (∃ d : O → Y, ∀ s, d (obs s) = goal s) ↔
    (∀ s t, obs s = obs t → goal s = goal t) := by
  constructor
  · rintro ⟨d, hd⟩ s t e
    exact (hd s).symm.trans ((congrArg d e).trans (hd t))
  · intro h
    exact ⟨fun o => goal (pick o), fun s => h _ _ (onImage s)⟩

/- [PROVED] Homogeneous scale on protected data. Only inverses of scales are used. -/
structure Gauge (G X : Type) extends Action G X where
  inv : G → G
  cancel : ∀ g, join g (inv g) = one
  back : ∀ g, join (inv g) g = one
  scale : X → G
  homogeneous : ∀ x g, scale (run x g) = join (scale x) g

namespace Gauge
variable {G X : Type} (A : Gauge G X)

def norm (x : X) : X := A.run x (A.inv (A.scale x))

theorem restore (x : X) : A.run (A.norm x) (A.scale x) = x := by
  rw [norm, ← A.seq, A.back, A.idle]

theorem normalize_orbit (x : X) (g : G) : A.norm (A.run x g) = A.norm x := by
  have eq : A.run x g = A.run (A.norm x) (A.scale (A.run x g)) := by
    rw [A.homogeneous, A.seq, A.restore]
  unfold norm
  conv => lhs; arg 2; rw [eq]
  rw [← A.seq, A.cancel, A.idle]
  rfl

theorem protected_iff (x y : X) :
    A.norm y = A.norm x ↔ ∃ g : G, A.run x g = y := by
  constructor
  · intro h
    refine ⟨A.join (A.inv (A.scale x)) (A.scale y), ?_⟩
    rw [A.seq]
    change A.run (A.norm x) (A.scale y) = y
    rw [← h, A.restore]
  · rintro ⟨g, rfl⟩
    exact A.normalize_orbit x g

theorem unique_scale (x y : X) (g : G) (h : A.run x g = y) :
    g = A.join (A.inv (A.scale x)) (A.scale y) := by
  rw [← h, A.homogeneous, ← A.assoc, A.back, A.left]
end Gauge

section Box
variable {I : Type}

def pos : List Int → Nat
  | [] => 0
  | x :: xs => x.toNat + pos xs

def neg : List Int → Nat
  | [] => 0
  | x :: xs => (-x).toNat + neg xs

theorem enclosed {xs ys : List Int} (h : ys.Sublist xs) :
    -(neg xs : Int) ≤ ys.sum ∧ ys.sum ≤ (pos xs : Int) := by
  induction h with
  | slnil => simp [pos, neg]
  | cons _ _ ih => simp only [pos, neg, Int.natCast_add]; omega
  | cons_cons _ _ ih => simp only [pos, neg, List.sum_cons, Int.natCast_add]; omega

def P (xs : List (I → Int)) (i : I) := pos (xs.map (fun x => x i))
def N (xs : List (I → Int)) (i : I) := neg (xs.map (fun x => x i))
def total (xs : List (I → Int)) (i : I) := (xs.map (fun x => x i)).sum

def sq (f : I → Nat) : List I → Nat
  | [] => 0
  | i :: is => (f i)^2 + sq f is

def radiusSq (p n : I → Nat) := sq (fun i => max (p i) (n i))
def normSq (xs : List (I → Int)) := sq (fun i => (total xs i).natAbs)

/-- [PROVED] The same survivor mask is applied in all columns. -/
theorem box_sound {xs ys : List (I → Int)} (h : ys.Sublist xs) (coords : List I) :
    normSq ys coords ≤ radiusSq (P xs) (N xs) coords := by
  unfold normSq radiusSq
  induction coords with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    apply Nat.add_le_add _ ih
    apply Nat.pow_le_pow_left
    have he := enclosed (h.map (fun x => x i))
    simp only [total, P, N]
    omega

def corner (p n : I → Nat) (i : I) : Int :=
  if n i ≤ p i then (p i : Int) else -(n i : Int)
def other (p n : I → Nat) (i : I) : Int :=
  if n i ≤ p i then -(n i : Int) else (p i : Int)

theorem realize (p n : I → Nat) :
    P [corner p n, other p n] = p ∧ N [corner p n, other p n] = n := by
  constructor <;> funext i <;> simp only [P, N, List.map, pos, neg, corner, other] <;>
    split <;> omega

theorem attain (p n : I → Nat) : normSq [corner p n] = radiusSq p n := by
  have h : (fun i => (total [corner p n] i).natAbs) = (fun i => max (p i) (n i)) := by
    funext i
    simp only [total, List.map, List.sum_cons, List.sum_nil, corner]
    split <;> omega
  unfold normSq radiusSq
  rw [h]

/-- [PROVED] Pointwise least squared Euclidean certificate from ONLY two sign totals.
    An unconstrained pair of rows realizes the extremal corner for each pair of totals. -/
theorem box_minimal (coords : List I) (g : (I → Nat) → (I → Nat) → Nat)
    (safe : ∀ xs ys : List (I → Int), ys.Sublist xs → normSq ys coords ≤ g (P xs) (N xs))
    (p n : I → Nat) : radiusSq p n coords ≤ g p n := by
  have h := safe [corner p n, other p n] [corner p n]
    (List.Sublist.cons_cons _ (List.Sublist.cons _ .slnil))
  rw [(realize p n).1, (realize p n).2, attain] at h
  exact h

/-- [PROVED] Exact cap test uniform over all inputs sharing these two summaries. -/
theorem box_exact (coords : List I) (p n : I → Nat) (cap : Nat) :
    (∀ xs ys : List (I → Int), P xs = p → N xs = n → ys.Sublist xs →
      normSq ys coords ≤ cap) ↔ radiusSq p n coords ≤ cap := by
  constructor
  · intro h
    rw [← attain]
    exact h _ _ (realize p n).1 (realize p n).2
      (List.Sublist.cons_cons _ (List.Sublist.cons _ .slnil))
  · rintro h xs ys rfl rfl sub
    exact Nat.le_trans (box_sound sub coords) h

def energy (cs : List I) : List (I → Int) → Nat
  | [] => 0
  | x :: xs => sq (fun i => (x i).natAbs) cs + energy cs xs

theorem energy_sub {xs ys : List (I → Int)} (sub : ys.Sublist xs) (cs : List I) :
    energy cs ys ≤ energy cs xs := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [energy]; omega
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

/-- [OBSTRUCTION] Actual 16-bit-grid block guard. Even the old absolute column guard passes. -/
theorem deletion_breaks_block :
    let a := 2^28
    let cap := 2^62 - 1
    7*a ≤ 2^31-1 ∧ 7*(2*a^2) ≤ cap ∧ 2*(5*a)^2 ≤ cap ∧ cap < 2*(6*a)^2 := by
  decide

/-- [OBSTRUCTION] A row matrix [1,1] maps [1,1] to 2 at unit entry cap. -/
theorem entrywise_not_spectral : (1+1 : Nat)^2 > 1^2 * (1^2+1^2) := by decide
end Box

/- [PROVED] Reference maximum on a finite grid, without a square root primitive. -/
def grid (rhs n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if (k+1)^2*n ≤ rhs then k+1 else grid rhs n k

theorem grid_iff (rhs n k m : Nat) :
    m ≤ grid rhs n k ↔ m ≤ k ∧ m^2*n ≤ rhs := by
  induction k with
  | zero =>
    simp only [grid]
    by_cases h : m = 0
    · simp [h]
    · omega
  | succ k ih =>
    rw [grid]
    split
    · rename_i h
      exact ⟨fun le => ⟨le, Nat.le_trans (Nat.mul_le_mul_right n
        (Nat.pow_le_pow_left le 2)) h⟩, And.left⟩
    · rw [ih]
      constructor
      · exact fun h => ⟨Nat.le.step h.1, h.2⟩
      · rintro ⟨le, fit⟩
        by_cases e : m = k+1
        · subst m; contradiction
        · exact ⟨by omega, fit⟩

/-- [PROVED] Joint subset guard and maximal grid attenuation, including zero energy. -/
theorem safe_block {I : Type} (cs : List I) {xs ys : List (I → Int)} (h : ys.Sublist xs)
    (cap q c : Nat) (he : energy cs xs ≤ cap) (hn : radiusSq (P xs) (N xs) cs ≤ cap) :
    let n := normSq ys cs
    let e := energy cs ys
    let rhs := min e c * q^2
    let m := grid rhs n q
    e ≤ cap ∧ n ≤ cap ∧ m ≤ q ∧ m^2*n ≤ rhs ∧
      ∀ j, j ≤ q → j^2*n ≤ rhs → j ≤ m := by
  intro n e rhs m
  have fit := (grid_iff rhs n q m).mp (Nat.le_refl _)
  exact ⟨Nat.le_trans (energy_sub h cs) he, Nat.le_trans (box_sound h cs) hn,
    fit.1, fit.2, fun j hj hfit => (grid_iff rhs n q j).mpr ⟨hj, hfit⟩⟩

/- [PROVED] Positive integer edge weights with common denominators on matching prefixes.
   The Boolean marks a visit to the edited support. -/
structure Edge where
  inside : Bool
  p : Nat
  q : Nat

def weight (f : Edge → Nat) : List Edge → Nat
  | [] => 1
  | e :: es => f e * weight f es

def locked (es : List Edge) : Prop :=
  ∀ e ∈ es, e.inside = false → e.p = e.q ∧ 0 < e.p

theorem split_weight (f : Edge → Nat) (es : List Edge) :
    weight f es = weight f (es.filter Edge.inside) *
      weight f (es.filter (fun u => !u.inside)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [weight, ih]
    cases h : e.inside <;>
      simp only [List.filter_cons, h, Bool.not_true, Bool.not_false, reduceCtorEq,
        ↓reduceIte, weight] <;> simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem outside (l : List Edge) (hl : locked l) :
    weight Edge.p (l.filter (fun u => !u.inside)) =
      weight Edge.q (l.filter (fun u => !u.inside)) ∧
    0 < weight Edge.p (l.filter (fun u => !u.inside)) := by
  induction l with
  | nil => exact ⟨rfl, by decide⟩
  | cons a l ih =>
    obtain ⟨eq, pos⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    cases ha : a.inside with
    | true => simpa [List.filter_cons, ha] using And.intro eq pos
    | false =>
      obtain ⟨eqA, posA⟩ := hl a List.mem_cons_self ha
      simp only [List.filter_cons, ha, Bool.not_false, ↓reduceIte, weight]
      exact ⟨by rw [eqA, eq], Nat.mul_pos posA pos⟩

theorem trajectory_iff (es : List Edge) (h : locked es) :
    weight Edge.p es = weight Edge.q es ↔
    weight Edge.p (es.filter Edge.inside) = weight Edge.q (es.filter Edge.inside) := by
  obtain ⟨eq, pos⟩ := outside _ h
  rw [split_weight, split_weight Edge.q, ← eq]
  exact ⟨Nat.eq_of_mul_eq_mul_right pos, fun h' => congrArg (· * _) h'⟩

/-- [OBSTRUCTION] Same-prefix outside probabilities are unchanged. Marginal mixtures differ.
    First-step weights (2,2,4) vs (3,1,4). Second outside weights (3,1,2) over 4. -/
theorem prefix_mixture :
    2*3+2*1+4*2 = 16 ∧ 3*3+1*1+4*2 = 18 ∧ (16 : Nat) ≠ 18 := by decide

theorem cancellation_path :
    let es : List Edge := [⟨true,2,3⟩, ⟨true,3,2⟩, ⟨false,4,4⟩]
    weight Edge.p es = weight Edge.q es ∧ (2 : Nat) ≠ 3 := by decide

section ROC
variable {I : Type}

def mass (p : I → Nat) (a : I → Bool) : List I → Nat
  | [] => 0
  | i :: is => (if a i then p i else 0) + mass p a is

def excess (p q : I → Nat) (u v : Nat) : List I → Nat
  | [] => 0
  | i :: is => (v*p i - u*q i) + excess p q u v is

/-- [PROVED] Every nonnegative rational slope, including vertical and horizontal limits. -/
theorem roc_line (p q : I → Nat) (u v : Nat) (a : I → Bool) (is : List I) :
    v*mass p a is ≤ u*mass q a is + excess p q u v is := by
  induction is with
  | nil => simp [mass, excess]
  | cons i is ih =>
    cases h : a i <;> simp only [mass, excess, h, reduceCtorEq, ↓reduceIte,
      Nat.mul_add, Nat.mul_zero] <;> omega

theorem roc_attained (p q : I → Nat) (u v : Nat) (is : List I) :
    let a := fun i => decide (u*q i < v*p i)
    v*mass p a is = u*mass q a is + excess p q u v is := by
  intro a
  induction is with
  | nil => simp [mass, excess]
  | cons i is ih =>
    by_cases h : u*q i < v*p i
    · have e : a i = true := decide_eq_true h
      simp only [mass, excess, e, ↓reduceIte, Nat.mul_add]
      omega
    · have e : a i = false := decide_eq_false h
      simp only [mass, excess, e, reduceCtorEq, ↓reduceIte, Nat.mul_add, Nat.mul_zero]
      omega
end ROC

/-- [OBSTRUCTION] Local downward rounding can destroy fairness relative to a rounded parent. -/
theorem rounded_parent :
    (1+1 : Nat) ≤ 2*1 ∧ (0 : Nat) ≤ 1 ∧ ¬ (1+1 : Nat) ≤ 2*0 := by decide

/-- [PROVED] A common size-independent fixed overhead and two scaled wire costs. -/
theorem crossover (extra bandwidth oldWire newWire : Nat) (h : newWire ≤ oldWire) :
    extra * bandwidth + newWire < oldWire ↔ extra * bandwidth < oldWire - newWire := by
  omega

/-- [PROVED] Signed interaction in 1/10000 point units using the displayed decimals. -/
theorem interaction : (0 : Int) - (-2667) - 3333 = -666 := by decide

/-- [PROVED] Actual maximum profile. One bit on all seven shared rows frees 3136 bytes. -/
theorem packet :
    (1024 + 2*(1024+4) + 7*(1792+4) + 25*(258+4) + 25*(263+4) +
      14*(263+4+4) : Nat) = 32671 ∧ 7*3584/8 = 3136 ∧ 4*3584/8 < 2048 := by decide


#print axioms Action.debit_iff
#print axioms Action.fold_append
#print axioms Action.tree_lift
#print axioms Action.two_lifts
#print axioms Action.span
#print axioms fiber_on_image
#print axioms Gauge.restore
#print axioms Gauge.normalize_orbit
#print axioms Gauge.protected_iff
#print axioms Gauge.unique_scale
#print axioms enclosed
#print axioms box_sound
#print axioms realize
#print axioms attain
#print axioms box_minimal
#print axioms box_exact
#print axioms energy_sub
#print axioms deletion_breaks_block
#print axioms entrywise_not_spectral
#print axioms grid_iff
#print axioms safe_block
#print axioms split_weight
#print axioms outside
#print axioms trajectory_iff
#print axioms prefix_mixture
#print axioms cancellation_path
#print axioms roc_line
#print axioms roc_attained
#print axioms rounded_parent
#print axioms crossover
#print axioms interaction
#print axioms packet

end CrossProof
