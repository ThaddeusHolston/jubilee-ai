/-!
# V7-M13 — Wall W3: typed precondition-cone compact-ellipsoid inverse index and exact branch-and-bound retrieval

Pure `Init` Lean 4.36.0 module: no Mathlib, no Std import, no custom axioms and no proof or
compilation escape hatches of any kind (audited in REPORT.md). Every recursion is
structural; every concrete witness is checked by kernel evaluation (`decide` / `rfl`).

Synthesis of the two Stage-1 W3 scouts: the typed `(PreconditionCone, PostconditionDelta,
ScopeTag)` interface of V7-C03 (there a radius-0 exact key) is generalised to a compact diagonal
ellipsoid over a `D`-axis signed integer state, and the shifted-centre inverse and node-gap
pruning sketched in V7-A03 are proved exact here for a B&B tree of any shape.

* §1  finite sums over `Nat` (`sumTo`): monotonicity, congruence, single-term domination;
* §2  typed interfaces, the closed ellipsoid gate, the live step, compactness (`gate_compact`);
* §3  the shifted inverse record and `shifted_stab_iff_live_step` (exact inverse of the live step);
* §4  typed bounding boxes, the gap lower bound, `prune_sound`, and
      `ellipsoid_bnb_exact_retrieval` (retrieved list = filter of the bank: zero false
      negatives, zero false hits) with the work sandwich `hits ≤ tested ≤ bank`;
* §5  a deterministic halving builder that always yields a well-formed index, type buckets,
      and the exact inverse (destination-keyed) index;
* §6  `k!` enrollment-order invariance and literal `Hot == Cold` excision of the whole index
      (`typed_index_perm_invariant_and_hot_eq_cold`);
* §7  concrete 2-D realizability witnesses;
* §8  obstruction countermodels: uncovered box (false negative), box-only acceptance
      (false hit), uid collision (excision overshoot), untyped gate (cross-scope hit),
      zero weight (unbounded cone).
-/

set_option autoImplicit false

namespace JubileeV7.M13

/-! ## §1  Finite sums -/

/-- `sumTo n f = f 0 + … + f (n - 1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_mono : ∀ (n : Nat) (f g : Nat → Nat), (∀ j, j < n → f j ≤ g j) →
    sumTo n f ≤ sumTo n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h =>
    Nat.add_le_add (sumTo_mono n f g (fun j hj => h j (Nat.lt_succ_of_lt hj)))
      (h n (Nat.lt_succ_self n))

theorem sumTo_congr (n : Nat) (f g : Nat → Nat) (h : ∀ j, j < n → f j = g j) :
    sumTo n f = sumTo n g :=
  Nat.le_antisymm (sumTo_mono n f g (fun j hj => Nat.le_of_eq (h j hj)))
    (sumTo_mono n g f (fun j hj => Nat.le_of_eq (h j hj).symm))

theorem term_le_sumTo : ∀ (n : Nat) (f : Nat → Nat) (j : Nat), j < n → f j ≤ sumTo n f
  | 0, _, j, h => absurd h (Nat.not_lt_zero j)
  | n + 1, f, j, h => by
    show f j ≤ sumTo n f + f n
    by_cases hj : j < n
    · have := term_le_sumTo n f j hj
      omega
    · have hjn : j = n := by omega
      rw [hjn]
      exact Nat.le_add_left (f n) (sumTo n f)

/-- Boolean `if` on a literal condition, by kernel evaluation. -/
theorem ite_false_eq {α : Type} (x y : α) : (if false = true then x else y) = y := rfl

theorem ite_true_eq {α : Type} (x y : α) : (if true = true then x else y) = x := rfl

/-! ## §2  Typed semantic interfaces (no static band, no pre-wired edge) -/

/-- ScopeTag: the semantic namespace a fact lives in (authority and policy snapshots are bound
outside this kernel). -/
structure ScopeTag where
  ns : Nat

/-- PreconditionCone: an input kind plus a compact closed diagonal ellipsoid
`Σ_{j<D} w_j (x_j - c_j)^2 ≤ R` over the fixed-scale signed integer state. -/
structure PreconditionCone where
  kind : Nat
  center : Nat → Int
  weight : Nat → Nat
  radiusSq : Nat

/-- PostconditionDelta: an output kind plus an exact integer translation `x ↦ x + Δ`. -/
structure PostconditionDelta where
  kind : Nat
  delta : Nat → Int

/-- A typed skill interface with a stable unique id `sid`. It stores no predecessor, no
successor, no task chain, no band and no layer. -/
structure Iface where
  sid : Nat
  scope : ScopeTag
  pre : PreconditionCone
  post : PostconditionDelta

/-- A typed state: scope, kind and a `D`-axis signed integer vector. -/
structure Point where
  scope : Nat
  kind : Nat
  x : Nat → Int

theorem point_ext {p q : Point} (h1 : p.scope = q.scope) (h2 : p.kind = q.kind)
    (h3 : ∀ j, p.x j = q.x j) : p = q := by
  obtain ⟨s1, k1, x1⟩ := p
  obtain ⟨s2, k2, x2⟩ := q
  have hx : x1 = x2 := funext h3
  dsimp only at h1 h2
  subst h1 h2 hx
  rfl

/-- Weighted squared distance of `x` to the cone centre over the first `D` axes. -/
def energy (D : Nat) (P : PreconditionCone) (x : Nat → Int) : Nat :=
  sumTo D (fun j => P.weight j * (x j - P.center j).natAbs ^ 2)

/-- The typed closed ellipsoid gate (scope, input kind, then the ellipsoid). -/
def gate (D : Nat) (a : Iface) (s : Point) : Bool :=
  s.scope == a.scope.ns && s.kind == a.pre.kind && decide (energy D a.pre s.x ≤ a.pre.radiusSq)

/-- The live forward step. -/
def push (D : Nat) (a : Iface) (s : Point) : Option Point :=
  if gate D a s then some ⟨a.scope.ns, a.post.kind, fun j => s.x j + a.post.delta j⟩ else none

theorem gate_iff (D : Nat) (a : Iface) (s : Point) :
    gate D a s = true ↔
      s.scope = a.scope.ns ∧ s.kind = a.pre.kind ∧ energy D a.pre s.x ≤ a.pre.radiusSq := by
  simp [gate, and_assoc]

theorem push_eq_some_iff (D : Nat) (a : Iface) (s t : Point) :
    push D a s = some t ↔
      gate D a s = true ∧ t = ⟨a.scope.ns, a.post.kind, fun j => s.x j + a.post.delta j⟩ := by
  unfold push
  cases gate D a s with
  | false =>
    rw [ite_false_eq]
    constructor
    · intro hc
      cases hc
    · intro hc
      cases hc.1
  | true =>
    rw [ite_true_eq]
    constructor
    · intro hc
      exact ⟨rfl, (Option.some.inj hc).symm⟩
    · intro hc
      rw [hc.2]

/-- **Compactness.** With strictly positive weights on every live axis, any accepted state is
within `√R` of the centre on each axis: the cone section is a bounded ellipsoid. -/
theorem gate_compact (D : Nat) (a : Iface) (s : Point) (hw : ∀ j, j < D → 1 ≤ a.pre.weight j)
    (hg : gate D a s = true) :
    ∀ j, j < D → (s.x j - a.pre.center j).natAbs ^ 2 ≤ a.pre.radiusSq := by
  intro j hj
  have he := ((gate_iff D a s).mp hg).2.2
  have ht : a.pre.weight j * (s.x j - a.pre.center j).natAbs ^ 2 ≤ energy D a.pre s.x :=
    term_le_sumTo D (fun j => a.pre.weight j * (s.x j - a.pre.center j).natAbs ^ 2) j hj
  have hm : (s.x j - a.pre.center j).natAbs ^ 2 ≤
      a.pre.weight j * (s.x j - a.pre.center j).natAbs ^ 2 :=
    Nat.le_mul_of_pos_left _ (hw j hj)
  exact Nat.le_trans hm (Nat.le_trans ht he)

/-! ## §3  The shifted inverse record and the exact inverse of the live step -/

/-- Centre of the cone translated by the postcondition: `c + Δ`. -/
def shiftedCenter (a : Iface) : Nat → Int := fun j => a.pre.center j + a.post.delta j

/-- The record stored in the destination-keyed inverse index: keyed by the output kind, centred
at `c + Δ`, same weights and threshold, reversed translation. -/
def shiftIface (a : Iface) : Iface :=
  { sid := a.sid, scope := a.scope,
    pre := { kind := a.post.kind, center := shiftedCenter a, weight := a.pre.weight,
             radiusSq := a.pre.radiusSq },
    post := { kind := a.pre.kind, delta := fun j => - a.post.delta j } }

/-- A shifted stab: test a concrete target against the shifted cone, without first subtracting
`Δ` from an arbitrary (possibly out-of-support) target. -/
def shiftedStab (D : Nat) (a : Iface) (t : Point) : Bool := gate D (shiftIface a) t

/-- The canonical preimage of a target under `a`. -/
def preimage (a : Iface) (t : Point) : Point :=
  ⟨a.scope.ns, a.pre.kind, fun j => t.x j - a.post.delta j⟩

theorem shifted_energy (D : Nat) (a : Iface) (t : Point) :
    energy D (shiftIface a).pre t.x = energy D a.pre (preimage a t).x := by
  unfold energy
  apply sumTo_congr
  intro j _
  show a.pre.weight j * (t.x j - (a.pre.center j + a.post.delta j)).natAbs ^ 2 =
    a.pre.weight j * (t.x j - a.post.delta j - a.pre.center j).natAbs ^ 2
  have h : t.x j - (a.pre.center j + a.post.delta j) = t.x j - a.post.delta j - a.pre.center j := by
    omega
  rw [h]

/-- **THEOREM (`shifted_stab_iff_live_step`, exact inverse-index equivalence).**
A shifted stab of the target `t` succeeds **iff** the live forward step from the canonical
preimage lands exactly on `t`, **iff** some live step lands on `t`; and that preimage is the
only state from which `a` reaches `t`. Boundary equality (`E = R`), negative deltas and
scope/kind isolation are all covered: the statement is unconditional. -/
theorem shifted_stab_iff_live_step (D : Nat) (a : Iface) (t : Point) :
    (shiftedStab D a t = true ↔ push D a (preimage a t) = some t) ∧
    (shiftedStab D a t = true ↔ ∃ s, push D a s = some t) ∧
    (∀ s, push D a s = some t → s = preimage a t) := by
  have uniq : ∀ s, push D a s = some t → s = preimage a t := by
    intro s hs
    obtain ⟨hg, ht⟩ := (push_eq_some_iff D a s t).mp hs
    obtain ⟨h1, h2, _⟩ := (gate_iff D a s).mp hg
    subst ht
    apply point_ext
    · exact h1
    · exact h2
    · intro j
      show s.x j = s.x j + a.post.delta j - a.post.delta j
      omega
  have key : shiftedStab D a t = true ↔ push D a (preimage a t) = some t := by
    rw [push_eq_some_iff]
    unfold shiftedStab
    rw [gate_iff, gate_iff, shifted_energy]
    constructor
    · intro h
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨⟨rfl, rfl, h3⟩, ?_⟩
      apply point_ext
      · exact h1
      · exact h2
      · intro j
        show t.x j = t.x j - a.post.delta j + a.post.delta j
        omega
    · intro h
      obtain ⟨⟨_, _, h3⟩, ht⟩ := h
      refine ⟨?_, ?_, h3⟩
      · exact congrArg Point.scope ht
      · exact congrArg Point.kind ht
  refine ⟨key, ⟨fun h => ⟨preimage a t, key.mp h⟩, ?_⟩, uniq⟩
  intro hex
  obtain ⟨s, hs⟩ := hex
  have hs' := uniq s hs
  rw [hs'] at hs
  exact key.mpr hs
/-! ## §4  Typed bounding boxes and exact branch-and-bound retrieval -/

/-- A typed node summary: one `(scope, kind)` per subtree, a centre bounding box `[lo, hi]`,
per-axis weight minima and the maximal threshold. Minima may come from different facts. -/
structure Box where
  scope : Nat
  kind : Nat
  lo : Nat → Int
  hi : Nat → Int
  wmin : Nat → Nat
  rmax : Nat

/-- Per-axis distance from `x` to the interval `[lo, hi]` (zero inside). -/
def gap (lo hi x : Int) : Nat := max (lo - x).toNat (x - hi).toNat

/-- The node lower bound `LB = Σ_j wmin_j · gap_j²`. -/
def lowerBound (D : Nat) (b : Box) (x : Nat → Int) : Nat :=
  sumTo D (fun j => b.wmin j * gap (b.lo j) (b.hi j) (x j) ^ 2)

/-- Discard a node on a type mismatch or when `LB > R⁺`. -/
def prune (D : Nat) (b : Box) (q : Point) : Bool :=
  q.scope != b.scope || q.kind != b.kind || decide (b.rmax < lowerBound D b q.x)

/-- `b` soundly summarises the fact `a` on the first `D` axes. -/
abbrev Covers (D : Nat) (b : Box) (a : Iface) : Prop :=
  a.scope.ns = b.scope ∧ a.pre.kind = b.kind ∧ a.pre.radiusSq ≤ b.rmax ∧
  ∀ j, j < D → b.lo j ≤ a.pre.center j ∧ a.pre.center j ≤ b.hi j ∧ b.wmin j ≤ a.pre.weight j

theorem gap_le (lo hi x c : Int) (h1 : lo ≤ c) (h2 : c ≤ hi) : gap lo hi x ≤ (x - c).natAbs := by
  unfold gap
  omega

theorem lb_le_energy (D : Nat) (b : Box) (a : Iface) (x : Nat → Int) (hc : Covers D b a) :
    lowerBound D b x ≤ energy D a.pre x := by
  unfold lowerBound energy
  apply sumTo_mono
  intro j hj
  obtain ⟨hlo, hhi, hw⟩ := hc.2.2.2 j hj
  exact Nat.mul_le_mul hw (Nat.pow_le_pow_left (gap_le _ _ _ _ hlo hhi) 2)

/-- **Pruning is sound.** A covered fact can never pass the gate at a pruned node. -/
theorem prune_sound (D : Nat) (b : Box) (a : Iface) (q : Point) (hc : Covers D b a)
    (hp : prune D b q = true) : gate D a q = false := by
  cases hg : gate D a q with
  | false => rfl
  | true =>
    exfalso
    have hlb := lb_le_energy D b a q.x hc
    obtain ⟨hs, hk, he⟩ := (gate_iff D a q).mp hg
    obtain ⟨cs, ck, cr, _⟩ := hc
    have hs' : q.scope = b.scope := hs.trans cs
    have hk' : q.kind = b.kind := hk.trans ck
    simp [prune, hs', hk'] at hp
    omega

/-- A B&B index tree of arbitrary shape. -/
inductive Node where
  | leaf : List Iface → Node
  | inner : Box → Node → Node → Node

/-- The facts of a tree, left to right. -/
def Node.facts : Node → List Iface
  | .leaf L => L
  | .inner _ l r => l.facts ++ r.facts

/-- Well-formedness: every inner box covers every fact below it. -/
def WF (D : Nat) : Node → Prop
  | .leaf _ => True
  | .inner b l r => (∀ a ∈ l.facts ++ r.facts, Covers D b a) ∧ WF D l ∧ WF D r

/-- Branch-and-bound retrieval: prune by box, verify every surviving leaf fact exactly. -/
def retrieve (D : Nat) (q : Point) : Node → List Iface
  | .leaf L => L.filter (fun a => gate D a q)
  | .inner b l r => if prune D b q then [] else retrieve D q l ++ retrieve D q r

/-- Work counter: individual leaf facts whose gate is evaluated. -/
def tested (D : Nat) (q : Point) : Node → Nat
  | .leaf L => L.length
  | .inner b l r => if prune D b q then 0 else tested D q l + tested D q r

theorem filter_false_of_all {α : Type} (p : α → Bool) :
    ∀ (L : List α), (∀ a ∈ L, p a = false) → L.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    have ih := filter_false_of_all p xs (fun a ha => h a (List.mem_cons.mpr (Or.inr ha)))
    simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, ih]

/-- **THEOREM (`ellipsoid_bnb_exact_retrieval`, Upper == Lower).** On any well-formed tree,
branch-and-bound retrieval returns *exactly* the bank's gate-filter, in bank order: no fact is
falsely pruned and no fact is falsely accepted. -/
theorem ellipsoid_bnb_exact_retrieval (D : Nat) (q : Point) :
    ∀ t : Node, WF D t → retrieve D q t = t.facts.filter (fun a => gate D a q)
  | .leaf _, _ => rfl
  | .inner b l r, h => by
    obtain ⟨hc, hl, hr⟩ := h
    have il := ellipsoid_bnb_exact_retrieval D q l hl
    have ir := ellipsoid_bnb_exact_retrieval D q r hr
    show (if prune D b q = true then [] else retrieve D q l ++ retrieve D q r) =
      (l.facts ++ r.facts).filter (fun a => gate D a q)
    cases hp : prune D b q with
    | false =>
      rw [ite_false_eq, il, ir, List.filter_append]
    | true =>
      rw [ite_true_eq]
      exact (filter_false_of_all _ _ (fun a ha => prune_sound D b a q (hc a ha) hp)).symm

theorem bnb_no_false_negative (D : Nat) (q : Point) (t : Node) (hw : WF D t) (a : Iface)
    (ha : a ∈ t.facts) (hg : gate D a q = true) : a ∈ retrieve D q t := by
  rw [ellipsoid_bnb_exact_retrieval D q t hw]
  exact List.mem_filter.mpr ⟨ha, hg⟩

theorem bnb_no_false_hit (D : Nat) (q : Point) (t : Node) (hw : WF D t) (a : Iface)
    (ha : a ∈ retrieve D q t) : a ∈ t.facts ∧ gate D a q = true := by
  rw [ellipsoid_bnb_exact_retrieval D q t hw] at ha
  exact List.mem_filter.mp ha

/-- Work sandwich, upper half: never more leaf tests than facts. -/
theorem tested_le_facts (D : Nat) (q : Point) : ∀ t : Node, tested D q t ≤ t.facts.length
  | .leaf _ => Nat.le_refl _
  | .inner b l r => by
    have il := tested_le_facts D q l
    have ir := tested_le_facts D q r
    show (if prune D b q = true then 0 else tested D q l + tested D q r) ≤
      (l.facts ++ r.facts).length
    rw [List.length_append]
    cases prune D b q with
    | false => rw [ite_false_eq]; omega
    | true => rw [ite_true_eq]; omega

/-- Work sandwich, lower half: every reported hit was individually tested. -/
theorem hits_le_tested (D : Nat) (q : Point) : ∀ t : Node, (retrieve D q t).length ≤ tested D q t
  | .leaf L => List.length_filter_le _ L
  | .inner b l r => by
    have il := hits_le_tested D q l
    have ir := hits_le_tested D q r
    show (if prune D b q = true then [] else retrieve D q l ++ retrieve D q r).length ≤
      (if prune D b q = true then 0 else tested D q l + tested D q r)
    cases prune D b q with
    | false => rw [ite_false_eq, ite_false_eq, List.length_append]; omega
    | true => rw [ite_true_eq, ite_true_eq]; exact Nat.le_refl 0

/-! ## §5  Deterministic builder, type buckets and the inverse index -/

def intLow (f : Iface → Int) : List Iface → Int
  | [] => 0
  | [a] => f a
  | a :: b :: rest => min (f a) (intLow f (b :: rest))

def intHigh (f : Iface → Int) : List Iface → Int
  | [] => 0
  | [a] => f a
  | a :: b :: rest => max (f a) (intHigh f (b :: rest))

def natLow (f : Iface → Nat) : List Iface → Nat
  | [] => 0
  | [a] => f a
  | a :: b :: rest => min (f a) (natLow f (b :: rest))

def natHigh (f : Iface → Nat) : List Iface → Nat
  | [] => 0
  | a :: rest => max (f a) (natHigh f rest)

theorem intLow_le (f : Iface → Int) : ∀ (L : List Iface) (a : Iface), a ∈ L → intLow f L ≤ f a
  | [], _, h => by cases h
  | [b], a, h => by
    cases h with
    | head => exact Int.le_refl _
    | tail _ h' => cases h'
  | b :: c :: rest, a, h => by
    have ih := intLow_le f (c :: rest)
    show min (f b) (intLow f (c :: rest)) ≤ f a
    cases h with
    | head => omega
    | tail _ h' => have := ih a h'; omega

theorem le_intHigh (f : Iface → Int) : ∀ (L : List Iface) (a : Iface), a ∈ L → f a ≤ intHigh f L
  | [], _, h => by cases h
  | [b], a, h => by
    cases h with
    | head => exact Int.le_refl _
    | tail _ h' => cases h'
  | b :: c :: rest, a, h => by
    have ih := le_intHigh f (c :: rest)
    show f a ≤ max (f b) (intHigh f (c :: rest))
    cases h with
    | head => omega
    | tail _ h' => have := ih a h'; omega

theorem natLow_le (f : Iface → Nat) : ∀ (L : List Iface) (a : Iface), a ∈ L → natLow f L ≤ f a
  | [], _, h => by cases h
  | [b], a, h => by
    cases h with
    | head => exact Nat.le_refl _
    | tail _ h' => cases h'
  | b :: c :: rest, a, h => by
    have ih := natLow_le f (c :: rest)
    show min (f b) (natLow f (c :: rest)) ≤ f a
    cases h with
    | head => omega
    | tail _ h' => have := ih a h'; omega

theorem le_natHigh (f : Iface → Nat) : ∀ (L : List Iface) (a : Iface), a ∈ L → f a ≤ natHigh f L
  | [], _, h => by cases h
  | b :: rest, a, h => by
    have ih := le_natHigh f rest
    show f a ≤ max (f b) (natHigh f rest)
    cases h with
    | head => omega
    | tail _ h' => have := ih a h'; omega

/-- The tight box of a fact list under one type `(σ, κ)`. -/
def boxOf (σ κ : Nat) (L : List Iface) : Box :=
  { scope := σ, kind := κ,
    lo := fun j => intLow (fun a => a.pre.center j) L,
    hi := fun j => intHigh (fun a => a.pre.center j) L,
    wmin := fun j => natLow (fun a => a.pre.weight j) L,
    rmax := natHigh (fun a => a.pre.radiusSq) L }

/-- Every fact of the list lives in scope `σ` with input kind `κ`. -/
abbrev Typed (σ κ : Nat) (L : List Iface) : Prop := ∀ a ∈ L, a.scope.ns = σ ∧ a.pre.kind = κ

theorem boxOf_covers (D σ κ : Nat) (L : List Iface) (hT : Typed σ κ L) :
    ∀ a ∈ L, Covers D (boxOf σ κ L) a := by
  intro a ha
  exact ⟨(hT a ha).1, (hT a ha).2, le_natHigh (fun a => a.pre.radiusSq) L a ha,
    fun j _ => ⟨intLow_le (fun a => a.pre.center j) L a ha,
      le_intHigh (fun a => a.pre.center j) L a ha, natLow_le (fun a => a.pre.weight j) L a ha⟩⟩

/-- Deterministic halving builder (fuel = list length; leaves hold at most `cap` facts). -/
def build (σ κ cap : Nat) : Nat → List Iface → Node
  | 0, L => .leaf L
  | f + 1, L =>
    if L.length ≤ cap then .leaf L
    else .inner (boxOf σ κ L) (build σ κ cap f (L.take (L.length / 2)))
      (build σ κ cap f (L.drop (L.length / 2)))

theorem build_facts (σ κ cap : Nat) : ∀ (f : Nat) (L : List Iface), (build σ κ cap f L).facts = L
  | 0, _ => rfl
  | f + 1, L => by
    simp only [build]
    split
    · rfl
    · have h1 := build_facts σ κ cap f (L.take (L.length / 2))
      have h2 := build_facts σ κ cap f (L.drop (L.length / 2))
      show (build σ κ cap f (L.take (L.length / 2))).facts ++
        (build σ κ cap f (L.drop (L.length / 2))).facts = L
      rw [h1, h2, List.take_append_drop]

theorem build_wf (D σ κ cap : Nat) :
    ∀ (f : Nat) (L : List Iface), Typed σ κ L → WF D (build σ κ cap f L)
  | 0, _, _ => trivial
  | f + 1, L, hT => by
    simp only [build]
    split
    · trivial
    · simp only [WF]
      refine ⟨?_, build_wf D σ κ cap f _ ?_, build_wf D σ κ cap f _ ?_⟩
      · rw [build_facts, build_facts, List.take_append_drop]
        exact boxOf_covers D σ κ L hT
      · intro a ha
        exact hT a (List.mem_of_mem_take ha)
      · intro a ha
        exact hT a (List.mem_of_mem_drop ha)

def buildIndex (σ κ cap : Nat) (L : List Iface) : Node := build σ κ cap L.length L

/-- A query against the forward (source-keyed) index of one type bucket. -/
def query (D σ κ cap : Nat) (L : List Iface) (q : Point) : List Iface :=
  retrieve D q (buildIndex σ κ cap L)

theorem query_exact (D σ κ cap : Nat) (L : List Iface) (q : Point) (hT : Typed σ κ L) :
    query D σ κ cap L q = L.filter (fun a => gate D a q) := by
  unfold query buildIndex
  rw [ellipsoid_bnb_exact_retrieval D q _ (build_wf D σ κ cap _ L hT), build_facts]

theorem filter_congr' {α : Type} (p r : α → Bool) :
    ∀ (L : List α), (∀ a ∈ L, p a = r a) → L.filter p = L.filter r
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    have ih := filter_congr' p r xs (fun a ha => h a (List.mem_cons.mpr (Or.inr ha)))
    simp only [List.filter_cons, hx, ih]

/-- The `(σ, κ)` type bucket of an arbitrary mixed bank. -/
def bucket (σ κ : Nat) (L : List Iface) : List Iface :=
  L.filter (fun a => a.scope.ns == σ && a.pre.kind == κ)

theorem bucket_typed (σ κ : Nat) (L : List Iface) : Typed σ κ (bucket σ κ L) := by
  intro a ha
  have h := (List.mem_filter.mp ha).2
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- Typed bucketing loses nothing: querying the right bucket equals filtering the whole bank. -/
theorem typed_bucket_exact (D σ κ cap : Nat) (L : List Iface) (q : Point)
    (hs : q.scope = σ) (hk : q.kind = κ) :
    query D σ κ cap (bucket σ κ L) q = L.filter (fun a => gate D a q) := by
  rw [query_exact D σ κ cap _ q (bucket_typed σ κ L)]
  unfold bucket
  rw [List.filter_filter]
  apply filter_congr'
  intro a _
  cases hg : gate D a q with
  | false => simp
  | true =>
    obtain ⟨h1, h2, _⟩ := (gate_iff D a q).mp hg
    have e1 : a.scope.ns = σ := h1.symm.trans hs
    have e2 : a.pre.kind = κ := h2.symm.trans hk
    simp [e1, e2]

/-- The destination-keyed inverse index: shifted records, one tree per `(σ, output kind)`. -/
def inverseIndex (σ κ' cap : Nat) (L : List Iface) : Node := buildIndex σ κ' cap (L.map shiftIface)

theorem shift_typed (σ κ' : Nat) (L : List Iface)
    (hT : ∀ a ∈ L, a.scope.ns = σ ∧ a.post.kind = κ') : Typed σ κ' (L.map shiftIface) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact hT a ha

/-- **Exact inverse retrieval.** The B&B inverse index returns a fact's shifted record **iff**
some live step of that fact lands on the target. -/
theorem inverse_index_exact (D σ κ' cap : Nat) (L : List Iface) (t : Point)
    (hT : ∀ a ∈ L, a.scope.ns = σ ∧ a.post.kind = κ') (a : Iface) (ha : a ∈ L) :
    shiftIface a ∈ retrieve D t (inverseIndex σ κ' cap L) ↔ ∃ s, push D a s = some t := by
  have hq := query_exact D σ κ' cap (L.map shiftIface) t (shift_typed σ κ' L hT)
  unfold query at hq
  unfold inverseIndex
  rw [hq, List.mem_filter, ← (shifted_stab_iff_live_step D a t).2.1]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, h⟩⟩

/-! ## §6  `k!` enrollment-order invariance and `Hot == Cold` excision -/

theorem typed_perm {σ κ : Nat} {L L' : List Iface} (hT : Typed σ κ L) (hp : L.Perm L') :
    Typed σ κ L' :=
  fun a ha => hT a (hp.mem_iff.mpr ha)

theorem retrieve_perm (D : Nat) (q : Point) (t1 t2 : Node) (h1 : WF D t1) (h2 : WF D t2)
    (hp : t1.facts.Perm t2.facts) : (retrieve D q t1).Perm (retrieve D q t2) := by
  rw [ellipsoid_bnb_exact_retrieval D q t1 h1, ellipsoid_bnb_exact_retrieval D q t2 h2]
  exact hp.filter _

theorem query_perm (D σ κ cap : Nat) (q : Point) {L L' : List Iface} (hT : Typed σ κ L)
    (hp : L.Perm L') : (query D σ κ cap L q).Perm (query D σ κ cap L' q) := by
  rw [query_exact D σ κ cap L q hT, query_exact D σ κ cap L' q (typed_perm hT hp)]
  exact hp.filter _

def minCons (x : Nat) : Option Nat → Nat
  | none => x
  | some m => min x m

/-- Minimum of a list of stable ids (`none` on the empty list). -/
def minOpt : List Nat → Option Nat
  | [] => none
  | x :: xs => some (minCons x (minOpt xs))

theorem minOpt_eq_none (L : List Nat) : minOpt L = none ↔ L = [] := by
  cases L <;> simp [minOpt]

theorem minOpt_spec : ∀ (L : List Nat) (m : Nat), minOpt L = some m → m ∈ L ∧ ∀ y ∈ L, m ≤ y
  | [], m, h => by simp [minOpt] at h
  | x :: xs, m, h => by
    have hm : minCons x (minOpt xs) = m := by simpa [minOpt] using h
    cases hx : minOpt xs with
    | none =>
      rw [hx] at hm
      have hxs : xs = [] := (minOpt_eq_none xs).mp hx
      subst hxs
      simp only [minCons] at hm
      subst hm
      refine ⟨List.mem_cons.mpr (Or.inl rfl), fun y hy => ?_⟩
      simp at hy
      omega
    | some m' =>
      rw [hx] at hm
      simp only [minCons] at hm
      obtain ⟨hm1, hm2⟩ := minOpt_spec xs m' hx
      refine ⟨?_, ?_⟩
      · by_cases hle : x ≤ m'
        · have e : m = x := by omega
          rw [e]
          exact List.mem_cons.mpr (Or.inl rfl)
        · have e : m = m' := by omega
          rw [e]
          exact List.mem_cons.mpr (Or.inr hm1)
      · intro y hy
        rcases List.mem_cons.mp hy with hy | hy
        · omega
        · have := hm2 y hy
          omega

/-- The canonical winner depends only on membership. -/
theorem minOpt_congr (L M : List Nat) (h : ∀ x, x ∈ L ↔ x ∈ M) : minOpt L = minOpt M := by
  cases hL : minOpt L with
  | none =>
    have hL0 := (minOpt_eq_none L).mp hL
    cases hM : minOpt M with
    | none => rfl
    | some m =>
      have hmem := (h m).mpr (minOpt_spec M m hM).1
      rw [hL0] at hmem
      cases hmem
  | some x =>
    cases hM : minOpt M with
    | none =>
      have hM0 := (minOpt_eq_none M).mp hM
      have hmem := (h x).mp (minOpt_spec L x hL).1
      rw [hM0] at hmem
      cases hmem
    | some y =>
      have hx := minOpt_spec L x hL
      have hy := minOpt_spec M y hM
      have h1 : x ≤ y := hx.2 y ((h y).mpr hy.1)
      have h2 : y ≤ x := hy.2 x ((h x).mp hx.1)
      rw [Nat.le_antisymm h1 h2]

/-- Deterministic winner: least stable id among the retrieved facts. -/
def winnerSid (D σ κ cap : Nat) (L : List Iface) (q : Point) : Option Nat :=
  minOpt ((query D σ κ cap L q).map Iface.sid)

theorem winner_perm (D σ κ cap : Nat) (q : Point) {L L' : List Iface} (hT : Typed σ κ L)
    (hp : L.Perm L') : winnerSid D σ κ cap L q = winnerSid D σ κ cap L' q :=
  minOpt_congr _ _ (fun _ => ((query_perm D σ κ cap q hT hp).map Iface.sid).mem_iff)

/-- Excise every fact stamped with id `u`. -/
def excise (L : List Iface) (u : Nat) : List Iface := L.filter (fun a => a.sid != u)

theorem excise_fresh (L : List Iface) (u : Nat) (h : ∀ a ∈ L, a.sid ≠ u) : excise L u = L := by
  unfold excise
  apply List.filter_eq_self.mpr
  intro a ha
  exact bne_iff_ne.mpr (h a ha)

/-- Bit-exact excision of a freshly stamped fact, wherever it was enrolled. -/
theorem hot_eq_cold_bank (B C : List Iface) (e : Iface)
    (hB : ∀ a ∈ B, a.sid ≠ e.sid) (hC : ∀ a ∈ C, a.sid ≠ e.sid) :
    excise (B ++ e :: C) e.sid = B ++ C := by
  have h1 := excise_fresh B e.sid hB
  have h2 := excise_fresh C e.sid hC
  unfold excise at h1 h2 ⊢
  rw [List.filter_append, List.filter_cons, h1, h2]
  simp

/-- **THEOREM (`typed_index_perm_invariant_and_hot_eq_cold`).** For a typed bucket:
(i) every one of the `k!` enrollment orders yields a permutation-equal retrieval and the
identical deterministic winner; (ii) excising a freshly stamped fact rebuilds *literally the same
index tree* as the cold bank (so every serialisation digest agrees, `DelSHA = 0`) and the same
answers. -/
theorem typed_index_perm_invariant_and_hot_eq_cold (D σ κ cap : Nat) (q : Point)
    (L L' : List Iface) (hT : Typed σ κ L) (hp : L.Perm L')
    (B C : List Iface) (e : Iface) (hB : ∀ a ∈ B, a.sid ≠ e.sid) (hC : ∀ a ∈ C, a.sid ≠ e.sid) :
    (query D σ κ cap L q).Perm (query D σ κ cap L' q) ∧
    winnerSid D σ κ cap L q = winnerSid D σ κ cap L' q ∧
    buildIndex σ κ cap (excise (B ++ e :: C) e.sid) = buildIndex σ κ cap (B ++ C) ∧
    query D σ κ cap (excise (B ++ e :: C) e.sid) q = query D σ κ cap (B ++ C) q := by
  have hc := hot_eq_cold_bank B C e hB hC
  exact ⟨query_perm D σ κ cap q hT hp, winner_perm D σ κ cap q hT hp,
    by rw [hc], by rw [hc]⟩
/-! ## §7  Concrete realizability witnesses (`D = 2`, kernel-checked) -/

/-- A two-axis integer vector. -/
def v2 (a b : Int) : Nat → Int := fun j => if j = 0 then a else b

/-- Two-axis weights. -/
def w2 (a b : Nat) : Nat → Nat := fun j => if j = 0 then a else b

def mkIface (sid σ src dst : Nat) (c : Nat → Int) (w : Nat → Nat) (r : Nat) (d : Nat → Int) :
    Iface :=
  { sid := sid, scope := ⟨σ⟩, pre := ⟨src, c, w, r⟩, post := ⟨dst, d⟩ }

/-- Disc of radius 2 at the origin; postcondition shifts by `(5, -3)`. -/
def f1 : Iface := mkIface 1 1 10 20 (v2 0 0) (w2 1 1) 4 (v2 5 (-3))
/-- Anisotropic ellipse at `(3, 1)` (`|x-3| ≤ 3`, `2|y-1| ≤ 3`); shifts by `(-2, 2)`. -/
def f2 : Iface := mkIface 2 1 10 20 (v2 3 1) (w2 1 4) 9 (v2 (-2) 2)
/-- A far cone at `(10, 10)`. -/
def f3 : Iface := mkIface 3 1 10 20 (v2 10 10) (w2 2 2) 8 (v2 1 1)
/-- A far disc at `(12, 9)`. -/
def f5 : Iface := mkIface 5 1 10 20 (v2 12 9) (w2 1 1) 4 (v2 0 0)
/-- A radius-0 exact key at `(1, 0)`: the V7-C03 typed-key special case. -/
def fNew : Iface := mkIface 9 1 10 20 (v2 1 0) (w2 1 1) 0 (v2 0 0)

def bank4 : List Iface := [f1, f2, f3, f5]
def q0 : Point := ⟨1, 10, v2 1 0⟩

/-- **WITNESS 1 (nontrivial exact B&B).** Two genuine ellipsoid hits (one anisotropic), the far
subtree is pruned by the gap bound, so only 2 of 4 facts are tested, and the answer is exactly
the bank filter. -/
theorem witness_bnb_2d :
    (query 2 1 10 1 bank4 q0).map Iface.sid = [1, 2] ∧
    tested 2 q0 (buildIndex 1 10 1 bank4) = 2 ∧ bank4.length = 4 ∧
    query 2 1 10 1 bank4 q0 = bank4.filter (fun a => gate 2 a q0) :=
  ⟨by decide, by decide, rfl, query_exact 2 1 10 1 bank4 q0 (by decide)⟩

def tHit : Point := ⟨1, 20, v2 7 (-3)⟩
def tMiss : Point := ⟨1, 20, v2 8 (-3)⟩
def tScope : Point := ⟨2, 20, v2 7 (-3)⟩

/-- **WITNESS 2 (exact inverse with tangent boundary and negative delta).** The shifted stab of
`(7, -3)` hits `f1` exactly on its boundary (`E = R = 4`), a one-tick shift misses, a foreign
scope misses, a live step really lands on the target, and the B&B inverse index over the whole
bank returns exactly `f1`. -/
theorem witness_shifted_inverse :
    shiftedStab 2 f1 tHit = true ∧ shiftedStab 2 f1 tMiss = false ∧
    shiftedStab 2 f1 tScope = false ∧
    energy 2 f1.pre (preimage f1 tHit).x = f1.pre.radiusSq ∧
    (∃ s, push 2 f1 s = some tHit) ∧
    (retrieve 2 tHit (inverseIndex 1 20 1 bank4)).map Iface.sid = [1] := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  exact (shifted_stab_iff_live_step 2 f1 tHit).2.1.mp (by decide)

def hotBank : List Iface := [f1, f2] ++ fNew :: [f3, f5]

/-- **WITNESS 3 (`Hot == Cold`).** Enrolling the exact key mid-bank adds hit `9`; excising it
restores the cold answers and the literally identical index tree. -/
theorem witness_hot_eq_cold :
    (query 2 1 10 1 hotBank q0).map Iface.sid = [1, 2, 9] ∧
    (query 2 1 10 1 (excise hotBank fNew.sid) q0).map Iface.sid = [1, 2] ∧
    buildIndex 1 10 1 (excise hotBank fNew.sid) = buildIndex 1 10 1 bank4 :=
  ⟨by decide, by decide,
    (typed_index_perm_invariant_and_hot_eq_cold 2 1 10 1 q0 bank4 bank4 (by decide)
      (List.Perm.refl _) [f1, f2] [f3, f5] fNew (by decide) (by decide)).2.2.1⟩

/-- **WITNESS 4 (all `3! = 6` enrollment orders).** Each order retrieves all three hits and
selects the same winner. -/
theorem witness_k_factorial :
    ∀ L ∈ [[f1, f2, fNew], [f1, fNew, f2], [f2, f1, fNew], [f2, fNew, f1], [fNew, f1, f2],
      [fNew, f2, f1]],
      winnerSid 2 1 10 1 L q0 = some 1 ∧ ((query 2 1 10 1 L q0).map Iface.sid).length = 3 := by
  decide

/-! ## §8  Obstruction countermodels (necessity of the key hypotheses) -/

/-- A box that under-reports the maximal threshold (`R⁺ = 3 < 4 = R(f1)`). -/
def badBox : Box :=
  { scope := 1, kind := 10, lo := v2 0 0, hi := v2 0 0, wmin := w2 1 1, rmax := 3 }
def badTree : Node := .inner badBox (.leaf [f1]) (.leaf [])
def qT : Point := ⟨1, 10, v2 2 0⟩

/-- **OBSTRUCTION 1 (the cover hypothesis `WF` is necessary).** Without it, B&B prunes a
tangent query that the fact accepts: a false negative, and exactness fails. -/
theorem bnb_needs_cover_countermodel :
    gate 2 f1 qT = true ∧ (retrieve 2 qT badTree).length = 0 ∧
    (badTree.facts.filter (fun a => gate 2 a qT)).length = 1 ∧ ¬ WF 2 badTree := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h
  obtain ⟨hc, _, _⟩ := h
  have hr := (hc f1 (show f1 ∈ [f1] ++ [] from List.mem_cons.mpr (Or.inl rfl))).2.2.1
  exact absurd hr (by decide)

def fA : Iface := mkIface 11 1 10 20 (v2 0 0) (w2 1 1) 1 (v2 0 0)
def fB : Iface := mkIface 12 1 10 20 (v2 10 0) (w2 100 100) 100 (v2 0 0)
def mixTree : Node := .inner (boxOf 1 10 [fA, fB]) (.leaf [fA]) (.leaf [fB])
def qM : Point := ⟨1, 10, v2 5 0⟩

/-- **OBSTRUCTION 2 (leaf verification is necessary).** The weight minimum comes from `fA` and
the threshold maximum from `fB`; the sound box cannot prune `qM`, yet neither fact accepts it.
Accepting on an unpruned box would report two false hits. -/
theorem leaf_verification_countermodel :
    WF 2 mixTree ∧ prune 2 (boxOf 1 10 [fA, fB]) qM = false ∧
    tested 2 qM mixTree = 2 ∧ (retrieve 2 qM mixTree).length = 0 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  show (∀ a ∈ [fA] ++ [fB], Covers 2 (boxOf 1 10 [fA, fB]) a) ∧ True ∧ True
  exact ⟨boxOf_covers 2 1 10 [fA, fB] (by decide), trivial, trivial⟩

def fDup : Iface := mkIface 9 1 10 20 (v2 12 9) (w2 1 1) 4 (v2 0 0)

/-- **OBSTRUCTION 3 (stamp freshness is necessary for `Hot == Cold`).** On a uid collision,
excision also deletes the colliding resident fact. -/
theorem uid_collision_countermodel :
    (excise ([fDup] ++ fNew :: [f2]) fNew.sid).map Iface.sid = [2] ∧
    ([fDup] ++ [f2]).map Iface.sid = [9, 2] ∧
    ¬ (∀ a ∈ [fDup], a.sid ≠ fNew.sid) := by
  decide

/-- The ellipsoid test with the ScopeTag and kind checks erased. -/
def untypedGate (D : Nat) (a : Iface) (s : Point) : Bool :=
  decide (energy D a.pre s.x ≤ a.pre.radiusSq)

def qForeign : Point := ⟨2, 10, v2 1 0⟩
def qWrongKind : Point := ⟨1, 20, v2 1 0⟩

/-- **OBSTRUCTION 4 (typing is necessary).** Geometry alone accepts a foreign-scope state and a
wrong-kind state; the typed gate rejects both. -/
theorem untyped_gate_countermodel :
    untypedGate 2 f1 qForeign = true ∧ gate 2 f1 qForeign = false ∧
    untypedGate 2 f1 qWrongKind = true ∧ gate 2 f1 qWrongKind = false ∧
    (bank4.filter (fun a => untypedGate 2 a qForeign)).map Iface.sid = [1, 2] ∧
    (bank4.filter (fun a => gate 2 a qForeign)).length = 0 := by
  decide

def fZ : Iface := mkIface 7 1 10 20 (v2 0 0) (w2 1 0) 4 (v2 0 0)
def pZ (n : Int) : Point := ⟨1, 10, v2 0 n⟩

/-- **OBSTRUCTION 5 (positive weights are necessary for compactness).** A zero weight on one
axis makes the cone section unbounded, so the conclusion of `gate_compact` fails. -/
theorem zero_weight_unbounded_countermodel :
    (∀ n : Int, gate 2 fZ (pZ n) = true) ∧
    ¬ (∀ j, j < 2 → ((pZ 3).x j - fZ.pre.center j).natAbs ^ 2 ≤ fZ.pre.radiusSq) := by
  refine ⟨fun n => ?_, fun h => absurd (h 1 (by decide)) (by decide)⟩
  simp [gate, energy, sumTo, fZ, pZ, mkIface, v2, w2]

end JubileeV7.M13