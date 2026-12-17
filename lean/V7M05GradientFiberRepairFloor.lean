/-
  V7-M05 — Stage-2 Miner (Claude, slot 03/18) — Wall W1
  Non-Commutative Deep Gradient Suffix Fibers & Minimum Repair Alphabet.

  Backend: pure `Init` (zero Mathlib, zero `Std`), Lean 4.36.0.
  Discipline: no escape hatches, no custom axioms, kernel-checked `decide` only; standard axioms only.

  Setting. A finite family `fam` of allowed training suffixes `s : S`. After the full history
  (enrolled tenant A, then suffix `s`) the engine observes the HOT parameter state `hot s : X`.
  Exact excision of A must return the COLD state `cold s : X` (the suffix trained without A).
  A repair operator sees only the hot state and one side symbol drawn from an alphabet of
  size `m`: `Repair hot cold fam m`.

  Core result (Upper == Lower, `minimum_repair_alphabet_eq_max_fiber`):
      Repair hot cold fam m  ↔  maxFiber hot cold fam ≤ m,
  where `maxFiber` is the largest number of DISTINCT cold goals sharing one observed hot
  state. The least exact side alphabet is therefore exactly `maxFiber` — attained by an
  explicit in-fiber index code, and no alphabet one symbol smaller works.

  Gradient instance. Two scalar weights `(u, v)` of a 2-layer net `y = v·u` (input 1).
  Tenant A's frozen layer-1 receipt is `u ↦ u + 1`. Suffix `q` is tenant B's exact layer-2
  gradient step on squared loss with targets {4, 2 × q}; B's gradient reads A's MUTABLE
  layer-1 weight. All `N` suffixes collide at the common hot state `(2, 5)` while their cold
  goals `(1, q + 4)` are pairwise distinct, so the minimum repair alphabet is exactly `N`.
  Countermodels: (i) reading the frozen PUBLIC coordinate `u = 1` instead collapses every
  fiber to size 1 and an O(1) local undo exists; (ii) a collision WITHOUT distinct goals
  needs only one symbol — so both coupling and goal-distinctness are necessary.
-/

set_option autoImplicit false

namespace V7M05

/-! ## 1. Finite combinatorics in pure `Init` -/

/-- Pairwise-distinct list (own definition, no library dependence). -/
def Distinct {α : Type} : List α → Prop
  | []     => True
  | a :: l => a ∉ l ∧ Distinct l

/-- Remove every occurrence of `v`. -/
def dropVal (v : Nat) : List Nat → List Nat
  | []     => []
  | a :: l => if a = v then dropVal v l else a :: dropVal v l

theorem mem_dropVal {v x : Nat} {l : List Nat} (h : x ∈ dropVal v l) : x ∈ l ∧ x ≠ v := by
  induction l with
  | nil => simp [dropVal] at h
  | cons a l ih =>
    simp only [dropVal] at h
    by_cases ha : a = v
    · rw [ite_eq_left ha] at h
      exact ⟨List.mem_cons_of_mem a (ih h).1, (ih h).2⟩
    · rw [ite_eq_right ha] at h
      cases h with
      | head => exact ⟨List.mem_cons_self, ha⟩
      | tail _ h' => exact ⟨List.mem_cons_of_mem a (ih h').1, (ih h').2⟩

theorem distinct_dropVal (v : Nat) {l : List Nat} (h : Distinct l) : Distinct (dropVal v l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    simp only [Distinct] at h
    simp only [dropVal]
    by_cases ha : a = v
    · rw [ite_eq_left ha]; exact ih h.2
    · rw [ite_eq_right ha]
      exact ⟨fun hm => h.1 (mem_dropVal hm).1, ih h.2⟩

theorem length_dropVal_absent {v : Nat} {l : List Nat} (h : v ∉ l) :
    (dropVal v l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [dropVal]
    have hav : a ≠ v := fun e => h (e ▸ List.mem_cons_self)
    have hl : v ∉ l := fun hm => h (List.mem_cons_of_mem a hm)
    rw [ite_eq_right hav]
    simp only [List.length_cons, ih hl]

theorem length_dropVal {v : Nat} {l : List Nat} (h : Distinct l) :
    l.length ≤ (dropVal v l).length + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [Distinct] at h
    simp only [dropVal, List.length_cons]
    by_cases ha : a = v
    · rw [ite_eq_left ha]
      have hv : v ∉ l := ha ▸ h.1
      rw [length_dropVal_absent hv]; omega
    · rw [ite_eq_right ha]
      have := ih h.2
      simp only [List.length_cons]; omega

/-- Pigeonhole: a distinct list of naturals all below `m` has length at most `m`. -/
theorem pigeonhole : ∀ (m : Nat) (l : List Nat), Distinct l → (∀ x, x ∈ l → x < m) →
    l.length ≤ m := by
  intro m
  induction m with
  | zero =>
    intro l _ hb
    cases l with
    | nil => simp
    | cons a l => exact absurd (hb a List.mem_cons_self) (Nat.not_lt_zero a)
  | succ m ih =>
    intro l hd hb
    have h1 := length_dropVal (v := m) hd
    have h2 := ih (dropVal m l) (distinct_dropVal m hd) (fun x hx => by
      have := mem_dropVal hx
      have := hb x this.1
      omega)
    omega

/-- Codes of a distinct list under a map that is injective on it are distinct. -/
theorem distinct_map_of_inj {α : Type} (f : α → Nat) : ∀ (l : List α), Distinct l →
    (∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) → Distinct (l.map f) := by
  intro l
  induction l with
  | nil => intro _ _; trivial
  | cons a l ih =>
    intro hd hi
    simp only [Distinct] at hd
    simp only [List.map_cons, Distinct]
    refine ⟨?_, ih hd.2 (fun x y hx hy => hi x y (List.mem_cons_of_mem a hx)
      (List.mem_cons_of_mem a hy))⟩
    intro hm
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    have := hi b a (List.mem_cons_of_mem a hb) List.mem_cons_self hfb
    exact hd.1 (this ▸ hb)

/-- Injection into `{0, …, m-1}` bounds the length of a distinct list. -/
theorem inj_bound {α : Type} (f : α → Nat) (m : Nat) (l : List α) (hd : Distinct l)
    (hlt : ∀ a, a ∈ l → f a < m) (hi : ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) :
    l.length ≤ m := by
  have h := pigeonhole m (l.map f) (distinct_map_of_inj f l hd hi) (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hlt a ha)
  simpa using h

section Dedup
variable {X : Type} [DecidableEq X]

/-- Order-preserving (last-occurrence) deduplication. -/
def dedup : List X → List X
  | []     => []
  | a :: l => if a ∈ dedup l then dedup l else a :: dedup l

theorem mem_dedup {x : X} : ∀ {l : List X}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | a :: l => by
    have ih := @mem_dedup x l
    simp only [dedup]
    by_cases ha : a ∈ dedup l
    · rw [ite_eq_left ha]
      constructor
      · intro h; exact List.mem_cons_of_mem a (ih.mp h)
      · intro h
        cases h with
        | head => exact ha
        | tail _ h' => exact ih.mpr h'
    · rw [ite_eq_right ha]
      constructor
      · intro h
        cases h with
        | head => exact List.mem_cons_self
        | tail _ h' => exact List.mem_cons_of_mem a (ih.mp h')
      · intro h
        cases h with
        | head => exact List.mem_cons_self
        | tail _ h' => exact List.mem_cons_of_mem a (ih.mpr h')

theorem distinct_dedup : ∀ (l : List X), Distinct (dedup l)
  | [] => trivial
  | a :: l => by
    simp only [dedup]
    by_cases ha : a ∈ dedup l
    · rw [ite_eq_left ha]; exact distinct_dedup l
    · rw [ite_eq_right ha]; exact ⟨ha, distinct_dedup l⟩

/-- Position of `a` in a list (first match). -/
def idx (a : X) : List X → Nat
  | []     => 0
  | b :: l => if b = a then 0 else idx a l + 1

/-- `n`-th element with an explicit default. -/
def nthD (d : X) : List X → Nat → X
  | [],     _     => d
  | b :: _, 0     => b
  | _ :: l, n + 1 => nthD d l n

theorem idx_lt {a : X} : ∀ {l : List X}, a ∈ l → idx a l < l.length
  | [], h => by simp at h
  | b :: l, h => by
    simp only [idx, List.length_cons]
    by_cases hb : b = a
    · rw [ite_eq_left hb]; omega
    · rw [ite_eq_right hb]
      have hl : a ∈ l := by
        cases h with
        | head => exact absurd rfl hb
        | tail _ h' => exact h'
      have := idx_lt hl
      omega

theorem nthD_idx (d a : X) : ∀ {l : List X}, a ∈ l → nthD d l (idx a l) = a
  | [], h => by simp at h
  | b :: l, h => by
    simp only [idx]
    by_cases hb : b = a
    · rw [ite_eq_left hb]; exact hb
    · rw [ite_eq_right hb]
      have hl : a ∈ l := by
        cases h with
        | head => exact absurd rfl hb
        | tail _ h' => exact h'
      exact nthD_idx d a hl

end Dedup

/-! ## 2. Suffix fibers, repair alphabets, and the exact floor -/

section Fibers
variable {S X : Type} [DecidableEq X]

/-- Cold goals of the suffixes in `fam` whose hot state is `x` (with repetition). -/
def goalsAt (hot cold : S → X) (x : X) : List S → List X
  | []       => []
  | s :: fam => if hot s = x then cold s :: goalsAt hot cold x fam else goalsAt hot cold x fam

theorem mem_goalsAt (hot cold : S → X) (x g : X) : ∀ (fam : List S),
    g ∈ goalsAt hot cold x fam ↔ ∃ s, s ∈ fam ∧ hot s = x ∧ cold s = g
  | [] => by simp [goalsAt]
  | s :: fam => by
    have ih := mem_goalsAt hot cold x g fam
    simp only [goalsAt]
    by_cases hs : hot s = x
    · rw [ite_eq_left hs]
      constructor
      · intro h
        cases h with
        | head => exact ⟨s, List.mem_cons_self, hs, rfl⟩
        | tail _ h' =>
          obtain ⟨t, ht, h1, h2⟩ := ih.mp h'
          exact ⟨t, List.mem_cons_of_mem s ht, h1, h2⟩
      · rintro ⟨t, ht, h1, h2⟩
        cases ht with
        | head => exact h2 ▸ List.mem_cons_self
        | tail _ ht' => exact List.mem_cons_of_mem _ (ih.mpr ⟨t, ht', h1, h2⟩)
    · rw [ite_eq_right hs]
      constructor
      · intro h
        obtain ⟨t, ht, h1, h2⟩ := ih.mp h
        exact ⟨t, List.mem_cons_of_mem s ht, h1, h2⟩
      · rintro ⟨t, ht, h1, h2⟩
        cases ht with
        | head => exact absurd h1 hs
        | tail _ ht' => exact ih.mpr ⟨t, ht', h1, h2⟩

/-- The fiber over an observed hot state: its DISTINCT cold goals. -/
def fiber (hot cold : S → X) (fam : List S) (x : X) : List X :=
  dedup (goalsAt hot cold x fam)

theorem mem_fiber (hot cold : S → X) (fam : List S) (x g : X) :
    g ∈ fiber hot cold fam x ↔ ∃ s, s ∈ fam ∧ hot s = x ∧ cold s = g := by
  unfold fiber
  rw [mem_dedup]
  exact mem_goalsAt hot cold x g fam

/-- Running maximum of fiber sizes over the observed hot states of `l ⊆ fam`. -/
def maxFiberAux (hot cold : S → X) (fam : List S) : List S → Nat
  | []     => 0
  | s :: l =>
    let a := (fiber hot cold fam (hot s)).length
    let r := maxFiberAux hot cold fam l
    if a ≤ r then r else a

/-- Largest number of distinct cold goals sharing one observed hot state. -/
def maxFiber (hot cold : S → X) (fam : List S) : Nat := maxFiberAux hot cold fam fam

theorem le_maxFiberAux (hot cold : S → X) (fam : List S) {s : S} :
    ∀ {l : List S}, s ∈ l → (fiber hot cold fam (hot s)).length ≤ maxFiberAux hot cold fam l
  | [], h => by simp at h
  | t :: l, h => by
    simp only [maxFiberAux]
    cases h with
    | head => split <;> omega
    | tail _ h' =>
      have := le_maxFiberAux hot cold fam h'
      split <;> omega

theorem maxFiberAux_le (hot cold : S → X) (fam : List S) (m : Nat) :
    ∀ (l : List S), (∀ s, s ∈ l → (fiber hot cold fam (hot s)).length ≤ m) →
      maxFiberAux hot cold fam l ≤ m
  | [], _ => Nat.zero_le m
  | t :: l, h => by
    simp only [maxFiberAux]
    have h1 := h t List.mem_cons_self
    have h2 := maxFiberAux_le hot cold fam m l (fun s hs => h s (List.mem_cons_of_mem t hs))
    split <;> omega

/-- Exact suffix-blind repair with an `m`-symbol side alphabet: the repair operator sees the
    hot state and one side symbol `< m`, and must return the cold state for EVERY suffix. -/
def Repair (hot cold : S → X) (fam : List S) (m : Nat) : Prop :=
  ∃ (encode : S → Nat) (decode : X → Nat → X),
    ∀ s, s ∈ fam → encode s < m ∧ decode (hot s) (encode s) = cold s

/-- Suffix-independent local undo: a function of the hot state alone. -/
def LocalUndo (hot cold : S → X) (fam : List S) : Prop :=
  ∃ d : X → X, ∀ s, s ∈ fam → d (hot s) = cold s

/-- Decidable search for a suffix realizing goal `g` at hot state `x`; returns its code. -/
def pickCode (hot cold : S → X) (encode : S → Nat) (x g : X) : List S → Nat
  | []     => 0
  | s :: l => if hot s = x ∧ cold s = g then encode s else pickCode hot cold encode x g l

theorem pickCode_spec (hot cold : S → X) (encode : S → Nat) (x g : X) :
    ∀ (l : List S), (∃ s, s ∈ l ∧ hot s = x ∧ cold s = g) →
      ∃ s, s ∈ l ∧ hot s = x ∧ cold s = g ∧ pickCode hot cold encode x g l = encode s
  | [], ⟨_, h, _⟩ => by simp at h
  | t :: l, ⟨s, hs, h1, h2⟩ => by
    simp only [pickCode]
    by_cases ht : hot t = x ∧ cold t = g
    · rw [ite_eq_left ht]; exact ⟨t, List.mem_cons_self, ht.1, ht.2, rfl⟩
    · rw [ite_eq_right ht]
      have hs' : s ∈ l := by
        cases hs with
        | head => exact absurd ⟨h1, h2⟩ ht
        | tail _ h' => exact h'
      obtain ⟨u, hu, k1, k2, k3⟩ := pickCode_spec hot cold encode x g l ⟨s, hs', h1, h2⟩
      exact ⟨u, List.mem_cons_of_mem t hu, k1, k2, k3⟩

/-- LOWER bound: every exact repair alphabet is at least as large as every fiber. -/
theorem fiber_le_of_repair (hot cold : S → X) (fam : List S) (m : Nat)
    (h : Repair hot cold fam m) (x : X) : (fiber hot cold fam x).length ≤ m := by
  obtain ⟨encode, decode, hr⟩ := h
  apply inj_bound (pickCode hot cold encode x · fam) m _ (distinct_dedup _)
  · intro g hg
    obtain ⟨s, hs, _, _, hc⟩ :=
      pickCode_spec hot cold encode x g fam ((mem_fiber hot cold fam x g).mp hg)
    rw [hc]; exact (hr s hs).1
  · intro a b ha hb hab
    obtain ⟨sa, hsa, ka1, ka2, ka3⟩ :=
      pickCode_spec hot cold encode x a fam ((mem_fiber hot cold fam x a).mp ha)
    obtain ⟨sb, hsb, kb1, kb2, kb3⟩ :=
      pickCode_spec hot cold encode x b fam ((mem_fiber hot cold fam x b).mp hb)
    have e : encode sa = encode sb := by rw [← ka3, ← kb3]; exact hab
    have da := (hr sa hsa).2
    have db := (hr sb hsb).2
    rw [ka1, e] at da
    rw [kb1] at db
    rw [← ka2, ← kb2, ← da, ← db]

/-- UPPER bound: the in-fiber index code with alphabet `maxFiber` repairs exactly. -/
theorem repair_at_maxFiber (hot cold : S → X) (fam : List S) :
    Repair hot cold fam (maxFiber hot cold fam) := by
  refine ⟨fun s => idx (cold s) (fiber hot cold fam (hot s)),
          fun x r => nthD x (fiber hot cold fam x) r, ?_⟩
  intro s hs
  have hm : cold s ∈ fiber hot cold fam (hot s) :=
    (mem_fiber hot cold fam (hot s) (cold s)).mpr ⟨s, hs, rfl, rfl⟩
  refine ⟨?_, nthD_idx _ _ hm⟩
  have h1 := idx_lt hm
  have h2 := le_maxFiberAux hot cold fam hs
  unfold maxFiber
  dsimp only
  omega

omit [DecidableEq X] in
/-- Monotonicity: a larger alphabet never hurts. -/
theorem repair_mono (hot cold : S → X) (fam : List S) {m m' : Nat} (hle : m ≤ m')
    (h : Repair hot cold fam m) : Repair hot cold fam m' := by
  obtain ⟨e, d, hr⟩ := h
  exact ⟨e, d, fun s hs => ⟨Nat.lt_of_lt_of_le (hr s hs).1 hle, (hr s hs).2⟩⟩

/-- **V7-M05 core (Upper == Lower).** An exact suffix-blind repair with an `m`-symbol side
    alphabet exists iff `m` is at least the maximum fiber size. -/
theorem minimum_repair_alphabet_eq_max_fiber (hot cold : S → X) (fam : List S) (m : Nat) :
    Repair hot cold fam m ↔ maxFiber hot cold fam ≤ m := by
  constructor
  · intro h
    exact maxFiberAux_le hot cold fam m fam (fun s _ => fiber_le_of_repair hot cold fam m h _)
  · intro h
    exact repair_mono hot cold fam h (repair_at_maxFiber hot cold fam)

/-- Sharpness: `maxFiber` is attained and one symbol fewer is impossible. -/
theorem repair_floor_tight (hot cold : S → X) (fam : List S) :
    Repair hot cold fam (maxFiber hot cold fam) ∧
      (0 < maxFiber hot cold fam → ¬ Repair hot cold fam (maxFiber hot cold fam - 1)) := by
  refine ⟨repair_at_maxFiber hot cold fam, fun hpos h => ?_⟩
  have := (minimum_repair_alphabet_eq_max_fiber hot cold fam _).mp h
  omega

/-- `maxFiber` is determined by the repair predicate (alphabet ladder characterization). -/
theorem maxFiber_unique (hot cold : S → X) (fam : List S) (n : Nat)
    (h : ∀ m, Repair hot cold fam m ↔ n ≤ m) : maxFiber hot cold fam = n := by
  have a := (minimum_repair_alphabet_eq_max_fiber hot cold fam n).mp ((h n).mpr (Nat.le_refl n))
  have b := (h (maxFiber hot cold fam)).mp (repair_at_maxFiber hot cold fam)
  omega

/-- k!-order (and duplication) invariance: the minimum alphabet depends only on WHICH
    suffixes are allowed, never on the enumeration order of the family. -/
theorem maxFiber_order_invariant (hot cold : S → X) (fam fam' : List S)
    (h : ∀ s, s ∈ fam ↔ s ∈ fam') : maxFiber hot cold fam = maxFiber hot cold fam' := by
  have hr : ∀ m, Repair hot cold fam m ↔ Repair hot cold fam' m := by
    intro m
    constructor
    · rintro ⟨e, d, k⟩; exact ⟨e, d, fun s hs => k s ((h s).mpr hs)⟩
    · rintro ⟨e, d, k⟩; exact ⟨e, d, fun s hs => k s ((h s).mp hs)⟩
  apply maxFiber_unique
  intro m
  rw [← minimum_repair_alphabet_eq_max_fiber, hr m]

omit [DecidableEq X] in
/-- A local undo is exactly a repair with a one-symbol alphabet. -/
theorem localUndo_iff_repair_one (hot cold : S → X) (fam : List S) :
    LocalUndo hot cold fam ↔ Repair hot cold fam 1 := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨fun _ => 0, fun x _ => d x, fun s hs => ⟨Nat.zero_lt_one, hd s hs⟩⟩
  · rintro ⟨e, d, hr⟩
    refine ⟨fun x => d x 0, fun s hs => ?_⟩
    have h := hr s hs
    have he : e s = 0 := by omega
    rw [← he]; exact h.2

/-- **V7-M05 impossibility.** If any observed hot state carries two distinct cold goals,
    NO suffix-independent local undo exists — at any computational cost. -/
theorem local_undo_impossibility_of_fiber_gt_one (hot cold : S → X) (fam : List S)
    (h : 1 < maxFiber hot cold fam) : ¬ LocalUndo hot cold fam := by
  intro hu
  have := (minimum_repair_alphabet_eq_max_fiber hot cold fam 1).mp
    ((localUndo_iff_repair_one hot cold fam).mp hu)
  omega

/-- Converse (sharpness of the impossibility): fibers of size ≤ 1 yield a local undo. -/
theorem local_undo_of_fiber_le_one (hot cold : S → X) (fam : List S)
    (h : maxFiber hot cold fam ≤ 1) : LocalUndo hot cold fam :=
  (localUndo_iff_repair_one hot cold fam).mpr
    ((minimum_repair_alphabet_eq_max_fiber hot cold fam 1).mpr h)

/-- **Collision floor.** If the suffixes of `l ⊆ fam` all collide at one hot state `x0` and
    their cold goals are pairwise distinct, every exact repair needs ≥ `l.length` symbols. -/
theorem fiber_collision_floor (hot cold : S → X) (fam l : List S) (x0 : X)
    (hsub : ∀ s, s ∈ l → s ∈ fam) (hhot : ∀ s, s ∈ l → hot s = x0)
    (hd : Distinct (l.map cold)) (m : Nat) (h : Repair hot cold fam m) : l.length ≤ m := by
  obtain ⟨encode, decode, hr⟩ := h
  have hlen : (l.map cold).length = l.length := List.length_map _
  have key : ∀ a b, a ∈ l.map cold → b ∈ l.map cold →
      pickCode hot cold encode x0 a l = pickCode hot cold encode x0 b l → a = b := by
    intro a b ha hb hab
    obtain ⟨sa0, hsa0, rfl⟩ := List.mem_map.mp ha
    obtain ⟨sb0, hsb0, rfl⟩ := List.mem_map.mp hb
    obtain ⟨sa, hsa, ka1, ka2, ka3⟩ :=
      pickCode_spec hot cold encode x0 (cold sa0) l ⟨sa0, hsa0, hhot sa0 hsa0, rfl⟩
    obtain ⟨sb, hsb, kb1, kb2, kb3⟩ :=
      pickCode_spec hot cold encode x0 (cold sb0) l ⟨sb0, hsb0, hhot sb0 hsb0, rfl⟩
    have e : encode sa = encode sb := by rw [← ka3, ← kb3]; exact hab
    have da := (hr sa (hsub sa hsa)).2
    have db := (hr sb (hsub sb hsb)).2
    rw [ka1, e] at da
    rw [kb1] at db
    rw [← ka2, ← kb2, ← da, ← db]
  have hb := inj_bound (pickCode hot cold encode x0 · l) m (l.map cold) hd
    (fun g hg => by
      obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hg
      obtain ⟨s, hs, _, _, k⟩ :=
        pickCode_spec hot cold encode x0 (cold s0) l ⟨s0, hs0, hhot s0 hs0, rfl⟩
      rw [k]; exact (hr s (hsub s hs)).1) key
  omega

end Fibers

/-! ## 3. The non-commutative 2-weight bilinear gradient family -/

/-- `(u, v)`: layer-1 weight `u` (tenant A's coordinate), layer-2 weight `v` (tenant B's). -/
abbrev State := Int × Int

def initial : State := (1, 1)

/-- Tenant A's frozen layer-1 receipt (one exact gradient step of `½(uv − 2)²` from (1,1)). -/
def addA (s : State) : State := (s.1 + 1, s.2)
def undoA (s : State) : State := (s.1 - 1, s.2)

/-- Suffix `q`: tenant B's exact layer-2 step on `½ Σ_j (v·u − y_j)²`, targets `{4} ∪ {2}^q`,
    unit learning rate: `v ← v + u·(Σ y − n·u·v)` with `n = q + 1`, `Σ y = 2n + 2`.
    The gradient READS the mutable layer-1 weight `u` — the coupling. -/
def updateB (q : Nat) (s : State) : State :=
  (s.1, s.2 + s.1 * ((2 * ((q : Int) + 1) + 2) - ((q : Int) + 1) * s.1 * s.2))

/-- Observed hot state: A enrolled, then suffix `q`. -/
def hotB (q : Nat) : State := updateB q (addA initial)
/-- Required cold state: suffix `q` trained with A never enrolled. -/
def coldB (q : Nat) : State := updateB q initial

/-- Allowed-suffix family `{0, …, N-1}` (descending enumeration). -/
def upto : Nat → List Nat
  | 0     => []
  | n + 1 => n :: upto n

theorem mem_upto {x : Nat} : ∀ {n : Nat}, x ∈ upto n ↔ x < n
  | 0 => by simp [upto]
  | n + 1 => by
    simp only [upto, List.mem_cons]
    rw [mem_upto]
    omega

theorem length_upto : ∀ n : Nat, (upto n).length = n
  | 0 => rfl
  | n + 1 => by simp only [upto, List.length_cons, length_upto n]

/-- Closed form: every suffix lands on the SAME hot state; cold goals are `(1, q + 4)`. -/
theorem suffix_family (q : Nat) : hotB q = (2, 5) ∧ coldB q = (1, (q : Int) + 4) := by
  refine ⟨?_, ?_⟩
  · show ((1 : Int) + 1, (1 : Int) + (1 + 1) *
        ((2 * ((q : Int) + 1) + 2) - ((q : Int) + 1) * (1 + 1) * 1)) = (2, 5)
    have e3 : ((q : Int) + 1) * (1 + 1) * 1 = 2 * (q : Int) + 2 := by omega
    have e4 : (2 * ((q : Int) + 1) + 2) - (2 * (q : Int) + 2) = 2 := by omega
    rw [e3, e4]
    rfl
  · show ((1 : Int), (1 : Int) + 1 *
        ((2 * ((q : Int) + 1) + 2) - ((q : Int) + 1) * 1 * 1)) = (1, (q : Int) + 4)
    have e2 : ((q : Int) + 1) * 1 * 1 = (q : Int) + 1 := by omega
    have e5 : (1 : Int) + ((2 * ((q : Int) + 1) + 2) - ((q : Int) + 1)) = (q : Int) + 4 := by
      omega
    rw [e2, Int.one_mul, e5]

/-- A's step is invertible, yet A and B do not commute: the obstruction is NOT information
    loss but non-commutativity of coupled updates. -/
theorem coupled_updates_noncommute :
    (∀ s, undoA (addA s) = s) ∧
    updateB 0 (addA initial) ≠ addA (updateB 0 initial) := by
  refine ⟨fun s => ?_, by decide⟩
  simp only [undoA, addA, Int.add_sub_cancel]

theorem distinct_cold_upto : ∀ n : Nat, Distinct ((upto n).map coldB)
  | 0 => trivial
  | n + 1 => by
    simp only [upto, List.map_cons, Distinct]
    refine ⟨?_, distinct_cold_upto n⟩
    intro hm
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
    have hq' := mem_upto.mp hq
    rw [(suffix_family q).2, (suffix_family n).2] at he
    have := congrArg Prod.snd he
    simp only at this
    omega

/-- Exact gradient-family alphabet: `N` colliding suffixes need exactly `N` side symbols. -/
theorem gradient_repair_exact (N m : Nat) :
    Repair hotB coldB (upto N) m ↔ N ≤ m := by
  constructor
  · intro h
    have := fiber_collision_floor hotB coldB (upto N) (upto N) (2, 5) (fun _ hs => hs)
      (fun q _ => (suffix_family q).1) (distinct_cold_upto N) m h
    rw [length_upto] at this
    exact this
  · intro h
    refine ⟨fun q => q, fun _ r => (1, (r : Int) + 4), fun q hq => ⟨?_, ?_⟩⟩
    · have := mem_upto.mp hq
      show q < m
      omega
    · exact (suffix_family q).2.symm

/-- The maximum fiber of the gradient family is exactly `N` (Upper == Lower, all `N`). -/
theorem gradient_max_fiber_eq (N : Nat) : maxFiber hotB coldB (upto N) = N :=
  maxFiber_unique hotB coldB (upto N) N (gradient_repair_exact N)

/-- **Witness 1 (gradient collision, concrete).** Two suffixes collide at hot `(2, 5)` with
    different cold goals; the computed max fiber at `N = 4` is `4`; at `N = 257` exactly 257
    symbols (⌈log₂ 257⌉ = 9 bits) are necessary and sufficient. -/
theorem gradient_fiber_collision_witness :
    hotB 0 = (2, 5) ∧ hotB 3 = (2, 5) ∧ coldB 0 = (1, 4) ∧ coldB 3 = (1, 7) ∧
    coldB 0 ≠ coldB 3 ∧ maxFiber hotB coldB (upto 4) = 4 ∧
    fiber hotB coldB (upto 4) (2, 5) = [(1, 7), (1, 6), (1, 5), (1, 4)] ∧
    Repair hotB coldB (upto 257) 257 ∧ ¬ Repair hotB coldB (upto 257) 256 ∧
    ¬ LocalUndo hotB coldB (upto 2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (gradient_repair_exact 257 257).mpr (Nat.le_refl _),
    fun h => absurd ((gradient_repair_exact 257 256).mp h) (by decide), ?_⟩
  apply local_undo_impossibility_of_fiber_gt_one
  rw [gradient_max_fiber_eq]; decide

/-- Direct two-suffix collision: no function of the hot state alone repairs both. -/
theorem two_suffix_obstruction :
    ¬ ∃ d : State → State, d (hotB 0) = coldB 0 ∧ d (hotB 3) = coldB 3 := by
  rintro ⟨d, h0, h3⟩
  have e : hotB 0 = hotB 3 := by decide
  have bad : coldB 0 ≠ coldB 3 := by decide
  exact bad (h0.symm.trans ((congrArg d e).trans h3))

/-! ## 4. Countermodels: necessity of coupling and of distinct goals -/

/-- Decoupled control: B's layer-2 step reads the frozen PUBLIC coordinate `u = 1`
    (read-only port) instead of A's mutable weight. -/
def publicB (q : Nat) (s : State) : State := (s.1, (updateB q (1, s.2)).2)
def hotP (q : Nat) : State := publicB q (addA initial)
def coldP (q : Nat) : State := publicB q initial

/-- With the read-only port the updates commute with A, so `undoA` is an exact O(1) local
    undo for every suffix — fibers have size 1. -/
theorem public_port_commutes (q : Nat) (s : State) : undoA (publicB q (addA s)) = publicB q s := by
  simp only [undoA, publicB, addA, Int.add_sub_cancel]

/-- **Countermodel (necessity of mutable coupling).** Same targets and same suffix family,
    but B reads the frozen public coordinate: the max fiber collapses to 1 for EVERY `N` and a
    zero-side-information local undo (`undoA`) is exact, whereas on the coupled path the same
    `undoA` misses the cold goal. -/
theorem coupling_necessary_countermodel (N : Nat) :
    LocalUndo hotP coldP (upto N) ∧ maxFiber hotP coldP (upto N) ≤ 1 ∧
    hotP 3 = (2, 7) ∧ coldP 3 = (1, 7) ∧ undoA (hotB 3) ≠ coldB 3 := by
  have hl : LocalUndo hotP coldP (upto N) :=
    ⟨undoA, fun q _ => public_port_commutes q initial⟩
  refine ⟨hl, ?_, by decide, by decide, by decide⟩
  exact (minimum_repair_alphabet_eq_max_fiber hotP coldP (upto N) 1).mp
    ((localUndo_iff_repair_one hotP coldP (upto N)).mp hl)

/-- **Countermodel (necessity of distinct goals in `fiber_collision_floor`).** Four suffixes
    collide at one hot state, but their cold goals coincide: one symbol suffices, so a bare
    collision does NOT force `N` symbols. -/
theorem distinct_goals_necessary :
    (∀ s, s ∈ upto 4 → (fun _ : Nat => (0 : Int)) s = 0) ∧
    ¬ Distinct ((upto 4).map (fun _ : Nat => (7 : Int))) ∧
    Repair (fun _ : Nat => (0 : Int)) (fun _ : Nat => (7 : Int)) (upto 4) 1 ∧
    ¬ (∀ m, Repair (fun _ : Nat => (0 : Int)) (fun _ : Nat => (7 : Int)) (upto 4) m →
          (upto 4).length ≤ m) := by
  have hr : Repair (fun _ : Nat => (0 : Int)) (fun _ : Nat => (7 : Int)) (upto 4) 1 :=
    ⟨fun _ => 0, fun _ _ => 7, fun _ _ => ⟨Nat.zero_lt_one, rfl⟩⟩
  refine ⟨fun _ _ => rfl, ?_, hr, fun h => absurd (h 1 hr) (by decide)⟩
  intro hd
  exact hd.1 List.mem_cons_self

/-- **Witness 2 (max, not sum).** Mixed family over hot states `s % 2`: fibers of sizes 3 and
    2; the floor is the MAXIMUM 3 (not the 5 suffixes, not a sum of fibers). -/
theorem mixed_fiber_witness :
    maxFiber (fun s : Nat => s % 2) (fun s : Nat => s) [0, 1, 2, 3, 4] = 3 ∧
    Repair (fun s : Nat => s % 2) (fun s : Nat => s) [0, 1, 2, 3, 4] 3 ∧
    ¬ Repair (fun s : Nat => s % 2) (fun s : Nat => s) [0, 1, 2, 3, 4] 2 ∧
    maxFiber (fun s : Nat => s % 2) (fun s : Nat => s) [4, 3, 2, 1, 0] = 3 := by
  have h3 : maxFiber (fun s : Nat => s % 2) (fun s : Nat => s) [0, 1, 2, 3, 4] = 3 := by decide
  refine ⟨h3, ?_, ?_, by decide⟩
  · rw [minimum_repair_alphabet_eq_max_fiber, h3]; decide
  · rw [minimum_repair_alphabet_eq_max_fiber, h3]; decide

/-! ## 5. Bridge to `JubileeCrossProof.Action.debit_iff` -/

/-- Field-for-field copy of `JubileeCrossProof.Action`, restated for standalone compilation. -/
structure Action (M X : Type) where
  one   : M
  join  : M → M → M
  run   : X → M → X
  left  : ∀ a, join one a = a
  right : ∀ a, join a one = a
  assoc : ∀ a b c, join (join a b) c = join a (join b c)
  idle  : ∀ s, run s one = s
  seq   : ∀ s a b, run s (join a b) = run (run s a) b

/-- Necessity direction of `Action.debit_iff` (same proof as the v6 baseline). -/
theorem Action.debit_necessary {M X : Type} (A : Action M X) (a : M) (undo : X → X)
    (h : ∀ s b, undo (A.run (A.run s a) b) = A.run s b) :
    (∀ s, undo (A.run s a) = s) ∧ (∀ s b, A.run (A.run s a) b = A.run (A.run s b) a) := by
  have last (s : X) : undo (A.run s a) = s := by
    simpa only [A.idle] using h s A.one
  refine ⟨last, fun s b => ?_⟩
  have h' := h s (A.join b a)
  rw [A.seq, A.seq, last] at h'
  exact h'

/-- Chronological action of state endomorphisms: `join a b = b ∘ a`. -/
def weightAction : Action (State → State) State where
  one   := id
  join  := fun a b s => b (a s)
  run   := fun s a => a s
  left  := fun _ => rfl
  right := fun _ => rfl
  assoc := fun _ _ _ => rfl
  idle  := fun _ => rfl
  seq   := fun _ _ _ => rfl

/-- Through the v6 debit law: no undo of A commutes past every later update. -/
theorem gradient_no_debit :
    ¬ ∃ d : State → State, ∀ s (b : State → State), d (b (addA s)) = b s := by
  rintro ⟨d, h⟩
  have hc := (Action.debit_necessary weightAction addA d h).2 initial (updateB 0)
  exact coupled_updates_noncommute.2 hc

end V7M05

#print axioms V7M05.pigeonhole
#print axioms V7M05.inj_bound
#print axioms V7M05.fiber_le_of_repair
#print axioms V7M05.repair_at_maxFiber
#print axioms V7M05.minimum_repair_alphabet_eq_max_fiber
#print axioms V7M05.repair_floor_tight
#print axioms V7M05.maxFiber_unique
#print axioms V7M05.maxFiber_order_invariant
#print axioms V7M05.localUndo_iff_repair_one
#print axioms V7M05.local_undo_impossibility_of_fiber_gt_one
#print axioms V7M05.local_undo_of_fiber_le_one
#print axioms V7M05.fiber_collision_floor
#print axioms V7M05.suffix_family
#print axioms V7M05.coupled_updates_noncommute
#print axioms V7M05.gradient_repair_exact
#print axioms V7M05.gradient_max_fiber_eq
#print axioms V7M05.gradient_fiber_collision_witness
#print axioms V7M05.two_suffix_obstruction
#print axioms V7M05.public_port_commutes
#print axioms V7M05.coupling_necessary_countermodel
#print axioms V7M05.distinct_goals_necessary
#print axioms V7M05.mixed_fiber_witness
#print axioms V7M05.gradient_no_debit
