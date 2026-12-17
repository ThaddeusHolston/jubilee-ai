import Init

/- V5-M20. One public context, one fixed grid, arbitrary proposals.
   A conflict is a transient result. The resident machine is Mealy. -/
set_option autoImplicit false
namespace M20

inductive Grid where
  | two
  | one
  deriving DecidableEq

def Grid.last : Grid → Nat | .two => 127 | .one => 383
def Grid.rad : Grid → Nat | .two => 2 | .one => 1
def Grid.left : Grid → Nat → Nat | .two, j => 3*j | .one, j => j
def Grid.right (g : Grid) (j : Nat) := g.left j + 2*g.rad
def Grid.center (g : Grid) (j : Nat) := g.left j + g.rad
def Grid.width : Grid → Nat | .two => 1 | .one => 2
def Grid.size : Grid → Nat | .two => 256 | .one => 1150

abbrev Input := Fin 386
variable {g : Grid}

def Covers (g : Grid) (j : Nat) (x : Input) : Prop :=
  g.left j ≤ x.val ∧ x.val ≤ g.right j

def Common (g : Grid) (xs : List Input) (j : Nat) : Prop :=
  j ≤ g.last ∧ ∀ x ∈ xs, Covers g j x

theorem exact_radius (g : Grid) (j : Nat) (x : Input) :
    Covers g j x ↔ x.val ≤ g.center j + g.rad ∧ g.center j ≤ x.val + g.rad := by
  unfold Covers Grid.center Grid.right
  omega

structure Band (g : Grid) where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi
  capped : hi ≤ g.last
  shape : (lo = 0 ∧ hi = g.last) ∨ hi ≤ lo + g.width
  deriving DecidableEq

def Has (a : Band g) (j : Nat) : Prop := a.lo ≤ j ∧ j ≤ a.hi
def fresh (g : Grid) : Band g := ⟨0, g.last, Nat.zero_le _, Nat.le_refl _, .inl ⟨rfl,rfl⟩⟩

theorem band_ext {a b : Band g} (h : ∀ j, Has a j ↔ Has b j) : a = b := by
  have al := (h a.lo).mp ⟨Nat.le_refl _, a.ordered⟩
  have ah := (h a.hi).mp ⟨a.ordered, Nat.le_refl _⟩
  have bl := (h b.lo).mpr ⟨Nat.le_refl _, b.ordered⟩
  have bh := (h b.hi).mpr ⟨b.ordered, Nat.le_refl _⟩
  have e := Nat.le_antisymm bl.1 al.1
  have f := Nat.le_antisymm ah.2 bh.2
  cases a
  cases b
  simp_all only

def atom (g : Grid) (x : Input) : Band g :=
  match g with
  | .two => ⟨(x.val-2)/3, min 127 (x.val/3), by omega,
      by simp only [Grid.last]; omega, .inr (by simp only [Grid.width]; omega)⟩
  | .one => ⟨x.val-2, min 383 x.val, by omega,
      by simp only [Grid.last]; omega, .inr (by simp only [Grid.width]; omega)⟩

theorem atom_exact (g : Grid) (x : Input) (j : Nat) :
    Has (atom g x) j ↔ j ≤ g.last ∧ Covers g j x := by
  cases g <;> simp only [Has, atom, Covers, Grid.right, Grid.left, Grid.last, Grid.rad] <;> omega

/- A transient conflict propagates through a whole reduction.
   There is no resident code for it. -/
abbrev Trial (g : Grid) := Option (Band g)

def merge : Trial g → Trial g → Trial g
  | some a, some b =>
    if ok : max a.lo b.lo ≤ min a.hi b.hi then
      some ⟨max a.lo b.lo, min a.hi b.hi, ok, Nat.le_trans (Nat.min_le_left _ _) a.capped,
        by have ha := a.shape; have hb := b.shape; omega⟩
    else none
  | _, _ => none

def Holds : Trial g → Nat → Prop
  | none, _ => False
  | some a, j => Has a j

theorem merge_semantics (u v : Trial g) (j : Nat) :
    Holds (merge u v) j ↔ Holds u j ∧ Holds v j := by
  cases u <;> cases v
  · simp [merge, Holds]
  · simp [merge, Holds]
  · simp [merge, Holds]
  simp only [merge]
  split <;> simp only [Holds, Has, false_iff] <;> omega

theorem populated (u : Trial g) : u.isSome = true ↔ ∃ j, Holds u j := by
  cases u with
  | none => simp [Holds]
  | some a => exact ⟨fun _ => ⟨a.lo, Nat.le_refl _, a.ordered⟩, fun _ => rfl⟩

theorem trial_ext {u v : Trial g} (h : ∀ j, Holds u j ↔ Holds v j) : u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some b => exact False.elim ((h b.lo).mpr ⟨Nat.le_refl _, b.ordered⟩)
  | some a =>
    cases v with
    | none => exact False.elim ((h a.lo).mp ⟨Nat.le_refl _, a.ordered⟩)
    | some b => exact congrArg some (band_ext h)

theorem reduction_laws (u v w : Trial g) :
    merge u v = merge v u ∧ merge (merge u v) w = merge u (merge v w) ∧
    merge u u = u ∧ merge u (some (fresh g)) = u ∧ merge u none = none := by
  have bound (j : Nat) (h : Holds u j) : j ≤ g.last := by
    cases u with
    | none => exact False.elim h
    | some a => exact Nat.le_trans (show Has a j from h).2 a.capped
  refine ⟨trial_ext (fun j => ?_), trial_ext (fun j => ?_), trial_ext (fun j => ?_),
    trial_ext (fun j => ?_), trial_ext (fun j => ?_)⟩
  · simp only [merge_semantics, and_comm]
  · simp only [merge_semantics, and_assoc]
  · simp only [merge_semantics, and_self]
  · rw [merge_semantics]
    exact ⟨And.left, fun h => ⟨h, Nat.zero_le _, bound j h⟩⟩
  · rw [merge_semantics]; simp [Holds]

def publish (a : Band g) (u : Trial g) : Bool × Band g := (u.isSome, u.getD a)
def offer (a b : Band g) := publish a (merge (some a) (some b))
def step (a : Band g) (x : Input) := offer a (atom g x)

theorem refusal_identity (a : Band g) (u : Trial g) (h : (publish a u).1 = false) :
    (publish a u).2 = a := by
  cases u <;> simp_all [publish]

theorem offer_exact (a b : Band g) :
    ((offer a b).1 = true ↔ ∃ j, Has a j ∧ Has b j) ∧
    ((offer a b).1 = true → ∀ j, Has (offer a b).2 j ↔ Has a j ∧ Has b j) ∧
    ((offer a b).1 = false → (offer a b).2 = a) := by
  refine ⟨?_, ?_, refusal_identity a _⟩
  · change (merge (some a) (some b)).isSome = true ↔ _
    rw [populated]; simp only [merge_semantics]; rfl
  · unfold offer publish
    have eq (j : Nat) := merge_semantics (some a) (some b) j
    cases e : merge (some a) (some b) with
    | none => simp
    | some c =>
      intro _ j
      change Has c j ↔ _
      simpa only [e, Holds] using eq j

theorem feasible_commit (a b c : Band g) (j : Nat)
    (ha : Has a j) (hb : Has b j) (hc : Has c j) :
    (offer a b).1 = true ∧ (offer b c).1 = true ∧
    (offer (offer a b).2 c).1 = true ∧ (offer a (offer b c).2).1 = true ∧
    offer a b = offer b a ∧ offer (offer a b).2 c = offer a (offer b c).2 := by
  have ab := (offer_exact a b).1.mpr ⟨j,ha,hb⟩
  have ba := (offer_exact b a).1.mpr ⟨j,hb,ha⟩
  have bc := (offer_exact b c).1.mpr ⟨j,hb,hc⟩
  have u := (offer_exact a b).2.1 ab
  have v := (offer_exact b c).2.1 bc
  have p := (offer_exact (offer a b).2 c).1.mpr ⟨j,(u j).mpr ⟨ha,hb⟩,hc⟩
  have q := (offer_exact a (offer b c).2).1.mpr ⟨j,ha,(v j).mpr ⟨hb,hc⟩⟩
  refine ⟨ab, bc, p, q, Prod.ext (ab.trans ba.symm) (band_ext fun k => ?_),
    Prod.ext (p.trans q.symm) (band_ext fun k => ?_)⟩
  · rw [u, (offer_exact b a).2.1 ba, and_comm]
  · rw [(offer_exact _ _).2.1 p, (offer_exact _ _).2.1 q, u, v, and_assoc]

/- An independent history specification, retaining accepted inputs in reverse.
   This list is ghost data. Only the band crosses an event boundary. -/
def viable (g : Grid) (xs : List Input) : Bool :=
  (List.range (g.last+1)).any fun j =>
    xs.all fun x => decide (g.left j ≤ x.val ∧ x.val ≤ g.right j)

theorem viable_spec (g : Grid) (xs : List Input) :
    viable g xs = true ↔ ∃ j, Common g xs j := by
  simp only [viable, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, List.all_eq_true,
    decide_eq_true_eq, Common, Covers]

def retain (g : Grid) (ys : List Input) (x : Input) :=
  if viable g (x :: ys) then x :: ys else ys
def kept (g : Grid) (xs : List Input) := xs.foldl (retain g) []
def advance (a : Band g) (x : Input) := (step a x).2
def run (g : Grid) (xs : List Input) := xs.foldl advance (fresh g)

theorem step_spec (a : Band g) (x : Input) :
    ((step a x).1 = true ↔ ∃ j, Has a j ∧ Covers g j x) ∧
    ((step a x).1 = true → ∀ j, Has (advance a x) j ↔ Has a j ∧ Covers g j x) ∧
    ((step a x).1 = false → advance a x = a) := by
  have aux (j : Nat) : Has a j ∧ Has (atom g x) j ↔ Has a j ∧ Covers g j x := by
    rw [atom_exact]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, Nat.le_trans h.1.2 a.capped, h.2⟩⟩
  obtain ⟨ok,yes,no⟩ := offer_exact a (atom g x)
  exact ⟨ok.trans (exists_congr aux), fun h j => (yes h j).trans (aux j), no⟩

theorem transition_refines {a : Band g} {ys : List Input}
    (inv : ∀ j, Has a j ↔ Common g ys j) (x : Input) :
    (step a x).1 = viable g (x :: ys) ∧
    ∀ j, Has (advance a x) j ↔ Common g (retain g ys x) j := by
  have eq (j : Nat) : Has a j ∧ Covers g j x ↔ Common g (x :: ys) j := by
    rw [inv]
    simp only [Common, List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩, fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
  obtain ⟨ok,yes,no⟩ := step_spec a x
  have e := ok.trans ((exists_congr eq).trans (viable_spec g (x :: ys)).symm)
  have v : (step a x).1 = viable g (x :: ys) := Bool.eq_iff_iff.mpr e
  refine ⟨v, fun j => ?_⟩
  unfold retain
  rw [← v]
  cases h : (step a x).1 with
  | false => simp only [no h, Bool.false_eq_true, ite_false, inv j]
  | true => exact (yes h j).trans (eq j)

theorem history_invariant (g : Grid) (xs : List Input) (j : Nat) :
    Has (run g xs) j ↔ Common g (kept g xs) j := by
  suffices ∀ (a : Band g) (ys : List Input), (∀ k, Has a k ↔ Common g ys k) →
      ∀ k, Has (xs.foldl advance a) k ↔ Common g (xs.foldl (retain g) ys) k by
    exact this (fresh g) [] (by simp [Has, fresh, Common]) j
  induction xs with
  | nil => exact fun _ _ h => h
  | cons x xs ih =>
    intro a ys h
    exact ih _ _ (transition_refines h x).2

theorem online_iff (g : Grid) (xs : List Input) (x : Input) :
    (step (run g xs) x).1 = true ↔ ∃ j, Common g (x :: kept g xs) j := by
  rw [(transition_refines (history_invariant g xs) x).1, viable_spec]

theorem readout_bound (g : Grid) (xs : List Input) (x : Input) (hx : x ∈ kept g xs) :
    let y := g.center (run g xs).hi
    x.val ≤ y + g.rad ∧ y ≤ x.val + g.rad := by
  have h := (history_invariant g xs (run g xs).hi).mp ⟨(run g xs).ordered,Nat.le_refl _⟩
  exact (exact_radius _ _ _).mp (h.2 x hx)

/- Any common witness survives every step, in any order. -/
def AllYes (a : Band g) : List Input → Prop
  | [] => True
  | x :: xs => (step a x).1 = true ∧ AllYes (advance a x) xs

theorem feasible_stream (a : Band g) (xs : List Input) (i : Nat)
    (ha : Has a i) (hx : ∀ x ∈ xs, Covers g i x) :
    AllYes a xs ∧ ∀ j, Has (xs.foldl advance a) j ↔ Has a j ∧ ∀ x ∈ xs, Covers g j x := by
  induction xs generalizing a with
  | nil => simp [AllYes]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    have ok := (step_spec a x).1.mpr ⟨i,ha,hx.1⟩
    have yes := (step_spec a x).2.1 ok
    obtain ⟨all,h⟩ := ih (advance a x) ((yes i).mpr ⟨ha,hx.1⟩) hx.2
    refine ⟨⟨ok,all⟩, fun j => ?_⟩
    rw [List.foldl_cons, h, yes, List.forall_mem_cons, and_assoc]

theorem feasible_order (a : Band g) (xs ys : List Input) (perm : xs.Perm ys) (i : Nat)
    (ha : Has a i) (hx : ∀ x ∈ xs, Covers g i x) :
    AllYes a xs ∧ AllYes a ys ∧ xs.foldl advance a = ys.foldl advance a := by
  have eq (j : Nat) : (∀ x ∈ xs, Covers g j x) ↔ ∀ x ∈ ys, Covers g j x :=
    ⟨fun h x m => h x (perm.mem_iff.mpr m), fun h x m => h x (perm.mem_iff.mp m)⟩
  obtain ⟨u,p⟩ := feasible_stream a xs i ha hx
  obtain ⟨v,q⟩ := feasible_stream a ys i ha ((eq i).mp hx)
  exact ⟨u,v,band_ext fun j => by rw [p,q,eq]⟩

/- Explicit binary trees. Validate the whole batch before publishing. -/
inductive Tree where
  | empty
  | leaf (x : Input)
  | node (l r : Tree)

def leaves : Tree → List Input
  | .empty => []
  | .leaf x => [x]
  | .node l r => leaves l ++ leaves r

def reduce (g : Grid) : Tree → Trial g
  | .empty => some (fresh g)
  | .leaf x => some (atom g x)
  | .node l r => merge (reduce g l) (reduce g r)

theorem tree_semantics (g : Grid) (t : Tree) (j : Nat) :
    Holds (reduce g t) j ↔ Common g (leaves t) j := by
  induction t with
  | empty => simp [reduce,leaves,Holds,Has,fresh,Common]
  | leaf x =>
    change Has (atom g x) j ↔ Common g [x] j
    simp [atom_exact, Common]
  | node l r p q =>
    rw [reduce, merge_semantics,p,q,leaves]
    simp only [Common,List.forall_mem_append]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

theorem arbitrary_tree_order (g : Grid) (t u : Tree) (h : (leaves t).Perm (leaves u)) :
    reduce g t = reduce g u := by
  apply trial_ext
  intro j
  rw [tree_semantics, tree_semantics]
  exact ⟨fun p => ⟨p.1,fun x e => p.2 x (h.mem_iff.mpr e)⟩,
    fun p => ⟨p.1,fun x e => p.2 x (h.mem_iff.mp e)⟩⟩

def batch (a : Band g) (t : Tree) := publish a (merge (some a) (reduce g t))

theorem atomic_batch (a : Band g) (t : Tree) :
    ((batch a t).1 = true ↔ ∃ j, Has a j ∧ Common g (leaves t) j) ∧
    ((batch a t).1 = true → AllYes a (leaves t) ∧ (batch a t).2 = (leaves t).foldl advance a) ∧
    ((batch a t).1 = false → (batch a t).2 = a) := by
  have sem (j : Nat) : Holds (merge (some a) (reduce g t)) j ↔
      Has a j ∧ Common g (leaves t) j := by
    rw [merge_semantics,tree_semantics]
    rfl
  have ok := (populated _).trans (exists_congr sem)
  refine ⟨ok, fun h => ?_, refusal_identity a _⟩
  obtain ⟨i,ha,hx⟩ := ok.mp h
  obtain ⟨yes,eq⟩ := feasible_stream a (leaves t) i ha hx.2
  refine ⟨yes, band_ext fun j => ?_⟩
  rw [eq]
  have bound : Has a j → j ≤ g.last := fun p => Nat.le_trans p.2 a.capped
  unfold batch publish at *
  cases e : merge (some a) (reduce g t) with
  | none => simp [e] at h
  | some b =>
    have q := sem j
    rw [e] at q
    change Has b j ↔ _
    rw [show Has b j ↔ _ from q]
    exact ⟨fun p => ⟨p.1,p.2.2⟩, fun p => ⟨p.1,bound p.1,p.2⟩⟩

/- Extreme proposals are both reachability generators and one-letter tests. -/
def first (a : Band g) : Input :=
  ⟨g.left a.lo, by
    have h := Nat.le_trans a.ordered a.capped
    cases g <;> simp only [Grid.left, Grid.last] at * <;> omega⟩

def finalX (a : Band g) : Input :=
  ⟨g.right a.hi, by
    have h := a.capped
    cases g <;> simp only [Grid.right, Grid.left, Grid.rad, Grid.last] at * <;> omega⟩

def generators (a : Band g) : List Input :=
  if a.lo = 0 ∧ a.hi = g.last then [] else
    [first ⟨a.hi,a.hi,Nat.le_refl _,a.capped,.inr (Nat.le_add_right _ _)⟩,
     finalX ⟨a.lo,a.lo,Nat.le_refl _,Nat.le_trans a.ordered a.capped,.inr (Nat.le_add_right _ _)⟩]

theorem generator_spec (a : Band g) :
    (generators a).length ≤ 2 ∧ ∀ j, Common g (generators a) j ↔ Has a j := by
  unfold generators
  split
  · rename_i h
    simp [Common, Has, h.1, h.2]
  · rename_i h
    have w := a.shape.resolve_left h
    have cap := a.capped
    refine ⟨by simp, fun j => ?_⟩
    cases g <;>
      simp only [Common, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true, Covers, first, finalX, Grid.right, Grid.rad, Grid.left, Grid.width, Has] at * <;>
      omega

theorem reachable (a : Band g) :
    AllYes (fresh g) (generators a) ∧ run g (generators a) = a := by
  have eq := (generator_spec a).2
  have witness := (eq a.lo).mpr ⟨Nat.le_refl _,a.ordered⟩
  obtain ⟨yes,h⟩ := feasible_stream (fresh g) (generators a) a.lo
    ⟨Nat.zero_le _,witness.1⟩ witness.2
  refine ⟨yes, band_ext fun j => ?_⟩
  unfold run
  rw [h, ← eq]
  simp [Has, fresh, Common]

theorem window (a : Band g) (x : Input) :
    (step a x).1 = true ↔ g.left a.lo ≤ x.val ∧ x.val ≤ g.right a.hi := by
  rw [(step_spec a x).1]
  have cap := a.capped
  have ord := a.ordered
  constructor
  · rintro ⟨j,h,hx⟩
    cases g <;> simp only [Has,Covers,Grid.right,Grid.left,Grid.rad] at * <;> omega
  · intro h
    refine ⟨max a.lo (atom g x).lo, ?_⟩
    cases g <;> simp only [Has,Covers,Grid.right,Grid.left,Grid.rad,Grid.last,atom] at * <;> omega

def probe (a b : Band g) : Input :=
  if a.lo < b.lo then first a else if b.lo < a.lo then first b else
  if a.hi < b.hi then finalX b else finalX a

theorem probe_distinguishes {a b : Band g} (ne : a ≠ b) :
    (step a (probe a b)).1 ≠ (step b (probe a b)).1 := by
  have diff : a.lo ≠ b.lo ∨ a.hi ≠ b.hi := by
    by_cases p : a.lo = b.lo
    · exact .inr fun q => ne (band_ext fun j => by simp only [Has,p,q])
    · exact .inl p
  have u := a.ordered
  have v := b.ordered
  intro eq
  have h := (window a (probe a b)).symm.trans ((iff_of_eq (congrArg (· = true) eq)).trans
    (window b (probe a b)))
  rw [iff_def] at h
  unfold probe at h
  cases g <;> simp only [first,finalX,Grid.left,Grid.right,Grid.rad] at h <;>
    split at h <;> repeat' first | (simp only at h; omega) | split at h

theorem separate {a b : Band g} (ne : a ≠ b) :
    ∃ x : Input, (step a x).1 ≠ (step b x).1 :=
  ⟨probe a b, probe_distinguishes ne⟩

def FutureEq (g : Grid) (xs ys : List Input) : Prop :=
  ∀ (w : List Input) (x : Input),
    viable g (x :: kept g (xs ++ w)) = viable g (x :: kept g (ys ++ w))

theorem nerode (g : Grid) (xs ys : List Input) :
    FutureEq g xs ys ↔ run g xs = run g ys := by
  have obs (zs : List Input) (x : Input) := (transition_refines (history_invariant g zs) x).1
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    obtain ⟨x,d⟩ := separate ne
    apply d
    rw [obs, obs]
    simpa using h [] x
  · intro e w x
    rw [← obs, ← obs]
    unfold run at *
    rw [List.foldl_append, List.foldl_append, e]

/- Dense enumeration. On the coarser grid this preserves S04 byte order. -/
def rank : Grid → Nat → Nat → Nat
  | .two, l, h => if h > l+1 then 0 else 1 + l + h
  | .one, l, h => if h > l+2 then 0 else
    if h = l then 1+l else if h = l+1 then 385+l else 768+l

def number (a : Band g) := rank g a.lo a.hi

def endpoints (g : Grid) (n : Nat) : Nat × Nat :=
  if n = 0 then (0,g.last) else
    match g with
    | .two => ((n-1)/2, n/2)
    | .one => if n ≤ 384 then (n-1,n-1) else
              if n ≤ 767 then (n-385,n-384) else (n-768,n-766)

theorem number_bound (a : Band g) : number a < g.size := by
  have s := a.shape
  have c := a.capped
  have o := a.ordered
  cases g <;> simp only [number,rank,Grid.size,Grid.last,Grid.width] at * <;>
    split <;> repeat' first | omega | split

def encode (a : Band g) : Fin g.size := ⟨number a, number_bound a⟩

theorem endpoints_shape (g : Grid) (n : Fin g.size) :
    let p := endpoints g n.val
    p.1 ≤ p.2 ∧ p.2 ≤ g.last ∧ ((p.1 = 0 ∧ p.2 = g.last) ∨ p.2 ≤ p.1 + g.width) := by
  have h := n.isLt
  cases g <;> simp only [endpoints,Grid.size,Grid.last,Grid.width] at * <;>
    split <;> repeat' first | omega | split

def decode (g : Grid) (n : Fin g.size) : Band g :=
  let h := endpoints_shape g n
  ⟨(endpoints g n.val).1,(endpoints g n.val).2,h.1,h.2.1,h.2.2⟩

theorem decode_encode (a : Band g) : decode g (encode a) = a := by
  have s := a.shape
  have c := a.capped
  have o := a.ordered
  apply band_ext
  intro j
  cases g <;> simp only [Has,decode,encode,endpoints,number,rank,Grid.last,Grid.width] at * <;>
    split <;> repeat' first | omega | split

theorem encode_decode (g : Grid) (n : Fin g.size) : encode (decode g n) = n := by
  have h := n.isLt
  apply Fin.ext
  cases g <;> simp only [encode,number,rank,decode,endpoints,Grid.last,Grid.size] at * <;>
    split <;> repeat' first | omega | split

theorem every_code (g : Grid) (n : Fin g.size) :
    ∃ xs : List Input, xs.length ≤ 2 ∧ AllYes (fresh g) xs ∧ encode (run g xs) = n := by
  let a := decode g n
  exact ⟨generators a, (generator_spec a).1, (reachable a).1,
    (congrArg encode (reachable a).2).trans (encode_decode g n)⟩

theorem unseen_only (g : Grid) (xs : List Input) :
    number (run g xs) = 0 ↔ xs = [] := by
  have entered (a : Band g) (x : Input) (h : (step a x).1 = true) :
      advance a x ≠ fresh g := by
    intro e
    have f (j : Nat) (hj : j ≤ g.last) : Covers g j x :=
      (((step_spec a x).2.1 h j).mp (by rw [e]; exact ⟨Nat.zero_le _, hj⟩)).2
    have l := f 0 (Nat.zero_le _)
    have r := f g.last (Nat.le_refl _)
    cases g <;> simp only [Covers,Grid.left,Grid.right,Grid.rad,Grid.last] at l r <;> omega
  have stays (ys : List Input) (a : Band g) (h : a ≠ fresh g) : ys.foldl advance a ≠ fresh g := by
    induction ys generalizing a with
    | nil => exact h
    | cons x ys ih =>
      apply ih
      cases e : (step a x).1 with
      | true => exact entered a x e
      | false => rwa [(step_spec a x).2.2 e]
  have z : number (fresh g) = 0 := by cases g <;> rfl
  cases xs with
  | nil => exact ⟨fun _ => rfl, fun _ => z⟩
  | cons x xs =>
    have h := (window (fresh g) x).mpr (by
      cases g <;> simp only [fresh,Grid.left,Grid.right,Grid.last,Grid.rad] <;> omega)
    constructor
    · intro e
      have k : encode (run g (x :: xs)) = encode (fresh g) := Fin.ext (e.trans z.symm)
      have eq := congrArg (decode g) k
      rw [decode_encode,decode_encode] at eq
      exact False.elim (stays xs _ (entered _ _ h) eq)
    · intro e
      cases e

/- A competitor can use arbitrary finite memory and arbitrary encodings.
   Even a competitor allowed to change memory on refusal pays the lower bound. -/
structure Machine (n : Nat) where
  start : Fin n
  tick : Fin n → Input → Bool × Fin n

variable {n : Nat}

def state (M : Machine n) (xs : List Input) :=
  xs.foldl (fun q x => (M.tick q x).2) M.start

def Correct (g : Grid) (M : Machine n) : Prop :=
  ∀ xs x, (M.tick (state M xs) x).1 = viable g (x :: kept g xs)

def Stable (M : Machine n) : Prop :=
  ∀ xs x, (M.tick (state M xs) x).1 = false → (M.tick (state M xs) x).2 = state M xs

def Service (g : Grid) (n : Nat) : Prop := ∃ M : Machine n, Correct g M ∧ Stable M

def store (room : g.size ≤ n) (a : Band g) : Fin n :=
  ⟨number a, Nat.lt_of_lt_of_le (number_bound a) room⟩

def load (g : Grid) (q : Fin n) : Band g :=
  if h : q.val < g.size then decode g ⟨q.val,h⟩ else fresh g

theorem load_store (room : g.size ≤ n) (a : Band g) : load g (store room a) = a := by
  unfold load store
  rw [dite_eq_left (number_bound a)]
  exact decode_encode a

def compiled (room : g.size ≤ n) : Machine n where
  start := store room (fresh g)
  tick q x := let t := step (load g q) x
              (t.1, store room t.2)

theorem no_spares (room : g.size ≤ n) (q : Fin n) (x : Input) :
    (compiled room).start.val < g.size ∧ ((compiled room).tick q x).2.val < g.size :=
  ⟨number_bound _, number_bound _⟩

theorem compiled_run (room : g.size ≤ n) (xs : List Input) :
    state (compiled room) xs = store room (run g xs) := by
  suffices ∀ a : Band g,
      xs.foldl (fun q x => ((compiled room).tick q x).2) (store room a) =
        store room (xs.foldl advance a) from this _
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro a
    rw [List.foldl_cons, List.foldl_cons]
    change xs.foldl _ (store room (step (load g (store room a)) x).2) = _
    rw [load_store]
    exact ih _

theorem attained (room : g.size ≤ n) :
    Correct g (compiled room) ∧ Stable (compiled room) := by
  constructor
  · intro xs x
    rw [compiled_run]
    simp only [compiled, load_store]
    exact (transition_refines (history_invariant g xs) x).1
  · intro xs x
    rw [compiled_run]
    simp only [compiled, load_store]
    exact fun h => congrArg (store room) ((step_spec _ _).2.2 h)

theorem state_lower (M : Machine n) (ok : Correct g M) : g.size ≤ n := by
  let f := fun q : Fin g.size => state M (generators (decode g q))
  have obs (a : Band g) (x : Input) :
      (M.tick (state M (generators a)) x).1 = (step a x).1 := by
    rw [ok, ← (transition_refines (history_invariant g (generators a)) x).1, (reachable a).2]
  have inj (p q : Fin g.size) (e : f p = f q) : p = q := by
    have same : decode g p = decode g q := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨x,diff⟩ := separate ne
      apply diff
      rw [← obs, ← obs]
      exact congrArg (fun z => (M.tick z x).1) e
    exact (encode_decode _ p).symm.trans ((congrArg encode same).trans (encode_decode _ q))
  have nd : ((List.finRange g.size).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp
      (fun {a b} ne e => ne (inj a b e)))
  have incl : (List.finRange g.size).map f ⊆ List.finRange n := fun _ _ => List.mem_finRange _
  simpa using nd.length_le_of_subset incl

theorem exact_budget (g : Grid) (n : Nat) : Service g n ↔ g.size ≤ n :=
  ⟨fun ⟨M,h,_⟩ => state_lower M h, fun room => ⟨compiled room,attained room⟩⟩

theorem scout_counts (n : Nat) :
    (Service .two n ↔ 256 ≤ n) ∧ (Service .one n ↔ 1150 ≤ n) :=
  ⟨exact_budget .two n, exact_budget .one n⟩

theorem bit_frontier (b : Nat) :
    (Service .two (2^b) ↔ 8 ≤ b) ∧ (Service .one (2^b) ↔ 11 ≤ b) := by
  rw [(scout_counts _).1, (scout_counts _).2]
  constructor
  · constructor
    · intro h
      by_cases d : b ≤ 7
      · have e := Nat.pow_le_pow_right (n := 2) (by decide) d
        omega
      · omega
    · intro h
      exact Nat.pow_le_pow_right (n := 2) (by decide) h
  · constructor
    · intro h
      by_cases d : b ≤ 10
      · have e := Nat.pow_le_pow_right (n := 2) (by decide) d
        omega
      · omega
    · intro h
      exact Nat.le_trans (show 1150 ≤ 2^11 by decide) (Nat.pow_le_pow_right (by decide) h)

theorem concrete_witness :
    Service .two 256 ∧ Service .one 1150 ∧
    number (run .two [3]) = 2 ∧ number (run .two [6]) = 4 ∧
    number (run .two [3,6]) = 3 ∧ number (run .two [6,3]) = 3 ∧
    (step (run .two [3,6]) 0).1 = false ∧
    number (run .two [3,6,0]) = 3 ∧ (step (run .two [3,6,0]) 5).1 = true ∧
    number (run .one [102]) = 868 ∧ number (run .one [102,104]) = 103 ∧
    (step (run .one [102,104]) 105).1 = false ∧
    number (run .one [102,104,105]) = 103 := by
  exact ⟨(exact_budget _ _).mpr (by decide), (exact_budget _ _).mpr (by decide), by decide⟩

theorem incompatible_orders :
    (step (run .two [0]) 385).1 = false ∧ (step (run .two [385]) 0).1 = false ∧
    number (run .two [0,385]) = 1 ∧ number (run .two [385,0]) = 255 ∧
    merge (some (atom .two 0)) (some (atom .two 385)) = none := by
  decide

end M20
