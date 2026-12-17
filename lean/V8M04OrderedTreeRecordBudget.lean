import Init

/-!
# V8-M04 · Ordered eager product trees

Every fork owns a distinct, current product record. Leaf storage is free in
the internal-write metric. A microstep may change one internal record and
may pass through inconsistent states. Both endpoints of an edit must be
valid. The topology and the ordered leaf addresses stay fixed across edits.
No cancellation, commutation or effective equality test is required.
-/

set_option autoImplicit false

namespace V8M04

structure Law (M : Type) where
  one : M
  mul : M → M → M
  left : ∀ a, mul one a = a
  right : ∀ a, mul a one = a
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

variable {M : Type} (L : Law M)

def cold (xs : List M) : M := xs.foldr L.mul L.one

theorem cold_append (xs ys : List M) :
    cold L (xs ++ ys) = L.mul (cold L xs) (cold L ys) := by
  induction xs with
  | nil => exact (L.left _).symm
  | cons x xs ih =>
    change L.mul x (cold L (xs ++ ys)) = L.mul (L.mul x (cold L xs)) _
    rw [ih, L.assoc]

theorem cold_neutral (xs ys : List M) :
    cold L (xs ++ L.one :: ys) = cold L (xs ++ ys) := by
  rw [cold_append, cold_append]
  exact congrArg (L.mul (cold L xs)) (L.left (cold L ys))

inductive Shape where
  | tip
  | fork (l r : Shape)

def slots : Shape → Nat
  | .tip => 1
  | .fork l r => slots l + slots r

def height : Shape → Nat
  | .tip => 0
  | .fork l r => max (height l) (height r) + 1

/-- A well-typed route ends at exactly one leaf. -/
inductive Route : Shape → Type where
  | here : Route .tip
  | left {l r : Shape} : Route l → Route (.fork l r)
  | right {l r : Shape} : Route r → Route (.fork l r)

variable {t l r : Shape}

def depth : {s : Shape} → Route s → Nat
  | _, .here => 0
  | _, .left p => depth p + 1
  | _, .right p => depth p + 1

theorem depth_le_height (p : Route t) : depth p ≤ height t := by
  induction p with
  | here => exact Nat.le_refl _
  | left _ ih | right _ ih => simp only [depth, height]; omega

theorem deepest (s : Shape) : ∃ p : Route s, depth p = height s := by
  induction s with
  | tip => exact ⟨.here, rfl⟩
  | fork a b ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    by_cases h : height a ≤ height b
    · exact ⟨.right q, by rw [depth, height, hq, Nat.max_eq_right h]⟩
    · exact ⟨.left p, by rw [depth, height, hp, Nat.max_eq_left (by omega)]⟩

/-- Explicit records allow comparison with arbitrary competing outputs. -/
inductive Cache (X : Type) : Shape → Type where
  | leaf (x : X) : Cache X .tip
  | node {a b : Shape} (x : X) (u : Cache X a) (v : Cache X b) : Cache X (.fork a b)

def root : {s : Shape} → Cache M s → M
  | _, .leaf x => x
  | _, .node x _ _ => x

def word : {s : Shape} → Cache M s → List M
  | _, .leaf x => [x]
  | _, .node _ u v => word u ++ word v

def readAt : {s : Shape} → Cache M s → Route s → M
  | _, .leaf x, .here => x
  | _, .node _ u _, .left p => readAt u p
  | _, .node _ _ v, .right p => readAt v p

def Valid : {s : Shape} → Cache M s → Prop
  | _, .leaf _ => True
  | _, .node x u v => x = L.mul (root u) (root v) ∧ Valid u ∧ Valid v

def combine (u : Cache M l) (v : Cache M r) : Cache M (.fork l r) :=
  .node (L.mul (root u) (root v)) u v

def build : (s : Shape) → (Route s → M) → Cache M s
  | .tip, f => .leaf (f .here)
  | .fork a b, f =>
    combine L (build a (fun p => f (.left p))) (build b (fun p => f (.right p)))

theorem build_valid (s : Shape) (f : Route s → M) : Valid L (build L s f) := by
  induction s with
  | tip => trivial
  | fork a b ha hb => exact ⟨rfl, ha _, hb _⟩

theorem read_build (p : Route t) (f : Route t → M) : readAt (build L t f) p = f p := by
  induction p with
  | here => rfl
  | left _ ih => exact ih (fun q => f (.left q))
  | right _ ih => exact ih (fun q => f (.right q))

theorem valid_unique {u v : Cache M t} (hu : Valid L u) (hv : Valid L v)
    (eq : ∀ q, readAt u q = readAt v q) : u = v := by
  induction u with
  | leaf x =>
    cases v with
    | leaf y => exact congrArg Cache.leaf (eq .here)
  | node x a b ia ib =>
    cases v with
    | node y c d =>
      have ac := ia hu.2.1 hv.2.1 (fun q => eq (.left q))
      have bd := ib hu.2.2 hv.2.2 (fun q => eq (.right q))
      subst c; subst d
      rw [hu.1, hv.1]

theorem valid_root {u : Cache M t} (h : Valid L u) : root u = cold L (word u) := by
  induction u with
  | leaf x => exact (L.right x).symm
  | node x u v iu iv =>
    rw [root, word, cold_append, ← iu h.2.1, ← iv h.2.2]
    exact h.1

/-- Recompute only the ancestors, using the unmodified sibling in order. -/
def put (x : M) : {s : Shape} → Cache M s → Route s → Cache M s
  | _, .leaf _, .here => .leaf x
  | _, .node _ u v, .left p => combine L (put x u p) v
  | _, .node _ u v, .right p => combine L u (put x v p)

theorem put_valid (x : M) (u : Cache M t) (p : Route t) (hu : Valid L u) :
    Valid L (put L x u p) := by
  induction p with
  | here => cases u; trivial
  | left p ih => cases u; exact ⟨rfl, ih _ hu.2.1, hu.2.2⟩
  | right p ih => cases u; exact ⟨rfl, hu.2.1, ih _ hu.2.2⟩

theorem read_put_same (x : M) (u : Cache M t) (p : Route t) :
    readAt (put L x u p) p = x := by
  induction p with
  | here => cases u; rfl
  | left _ ih | right _ ih => cases u; exact ih _

theorem read_put_other (x : M) (u : Cache M t) (p q : Route t) (hne : q ≠ p) :
    readAt (put L x u p) q = readAt u q := by
  induction p with
  | here => cases q; exact False.elim (hne rfl)
  | left _ ih =>
    cases u
    cases q with
    | left q => exact ih _ q (fun e => hne (congrArg Route.left e))
    | right _ => rfl
  | right _ ih =>
    cases u
    cases q with
    | left _ => rfl
    | right q => exact ih _ q (fun e => hne (congrArg Route.right e))

/-- Leaf specification independent of the cached recomputation algorithm. -/
def Correct (u v : Cache M t) (p : Route t) (x : M) : Prop :=
  Valid L v ∧ readAt v p = x ∧ ∀ q, q ≠ p → readAt v q = readAt u q

theorem correct_iff {u v : Cache M t} (hu : Valid L u) (p : Route t) (x : M) :
    Correct L u v p x ↔ v = put L x u p := by
  constructor
  · rintro ⟨hv, hp, hq⟩
    apply valid_unique L hv (put_valid L x u p hu)
    intro q
    by_cases e : q = p
    · subst q; rw [hp, read_put_same]
    · rw [hq q e, read_put_other L x u p q e]
  · rintro rfl
    exact ⟨put_valid L x u p hu, read_put_same L x u p, read_put_other L x u p⟩

/-- The two lists are fixed by the selected route for every replacement. -/
theorem split_route (u : Cache M t) (p : Route t) :
    ∃ xs ys, word u = xs ++ readAt u p :: ys ∧
      ∀ x, word (put L x u p) = xs ++ x :: ys := by
  induction p with
  | here => cases u; exact ⟨[], [], rfl, fun _ => rfl⟩
  | left p ih =>
    cases u with
    | node _ a b =>
      obtain ⟨xs, ys, h, e⟩ := ih a
      refine ⟨xs, ys ++ word b, ?_, ?_⟩
      · simp [word, readAt, h]
      · intro x; simp [put, combine, word, e]
  | right p ih =>
    cases u with
    | node _ a b =>
      obtain ⟨xs, ys, h, e⟩ := ih b
      refine ⟨word a ++ xs, ys, ?_, ?_⟩
      · simp [word, readAt, h]
      · intro x; simp [put, combine, word, e]

theorem tree_excision_eq_cold_fold (u : Cache M t) (p : Route t) (hu : Valid L u) :
    Valid L (put L L.one u p) ∧
    ∃ xs ys, word u = xs ++ readAt u p :: ys ∧
      word (put L L.one u p) = xs ++ L.one :: ys ∧
      root (put L L.one u p) = cold L (xs ++ ys) := by
  obtain ⟨xs, ys, h, e⟩ := split_route L u p
  have hv := put_valid L L.one u p hu
  exact ⟨hv, xs, ys, h, e _, by rw [valid_root L hv, e, cold_neutral]⟩

def eraseMany (u : Cache M t) (ps : List (Route t)) : Cache M t :=
  ps.foldl (put L L.one) u

theorem eraseMany_valid (ps : List (Route t)) (u : Cache M t) (hu : Valid L u) :
    Valid L (eraseMany L u ps) := by
  induction ps generalizing u with
  | nil => exact hu
  | cons p _ ih => exact ih _ (put_valid L L.one u p hu)

theorem eraseMany_read (ps : List (Route t)) (u : Cache M t) (q : Route t) :
    (q ∈ ps → readAt (eraseMany L u ps) q = L.one) ∧
    (q ∉ ps → readAt (eraseMany L u ps) q = readAt u q) := by
  induction ps generalizing u with
  | nil => exact ⟨fun h => (List.not_mem_nil h).elim, fun _ => rfl⟩
  | cons p ps ih =>
    have hi := ih (put L L.one u p)
    constructor
    · intro h
      by_cases hq : q ∈ ps
      · exact hi.1 hq
      · have e := (List.mem_cons.mp h).resolve_right hq
        subst q
        exact (hi.2 hq).trans (read_put_same L _ _ _)
    · intro h
      exact (hi.2 (fun e => h (List.mem_cons.mpr (.inr e)))).trans
        (read_put_other L _ _ _ _ (fun e => h (List.mem_cons.mpr (.inl e))))

/-- Includes repeated deletions. This does not permute the chronological word. -/
theorem eraseMany_set_eq (u : Cache M t) (hu : Valid L u) (ps qs : List (Route t))
    (same : ∀ q, q ∈ ps ↔ q ∈ qs) : eraseMany L u ps = eraseMany L u qs := by
  apply valid_unique L (eraseMany_valid L ps u hu) (eraseMany_valid L qs u hu)
  intro q
  have a := eraseMany_read L ps u q
  have b := eraseMany_read L qs u q
  by_cases h : q ∈ ps
  · exact (a.1 h).trans (b.1 ((same q).mp h)).symm
  · exact (a.2 h).trans (b.2 (mt (same q).mpr h)).symm

theorem eraseMany_perm (u : Cache M t) (hu : Valid L u) {ps qs : List (Route t)}
    (h : ps.Perm qs) : eraseMany L u ps = eraseMany L u qs :=
  eraseMany_set_eq L u hu ps qs (fun _ => h.mem_iff)

/-- Original chronological addresses, independent of cache contents. -/
def addresses : (s : Shape) → List (Route s)
  | .tip => [.here]
  | .fork a b => (addresses a).map Route.left ++ (addresses b).map Route.right

theorem addresses_length (s : Shape) : (addresses s).length = slots s := by
  induction s with
  | tip => rfl
  | fork _ _ ha hb => simp [addresses, slots, ha, hb]

theorem word_map (u : Cache M t) : word u = (addresses t).map (readAt u) := by
  induction u with
  | leaf => rfl
  | node _ _ _ ha hb =>
    simp only [word, addresses, List.map_append, List.map_map, Function.comp_def, readAt, ha, hb]

theorem chronological_fold (xs : List M) (start : M) :
    xs.foldl L.mul start = L.mul start (cold L xs) := by
  induction xs generalizing start with
  | nil => exact (L.right start).symm
  | cons x xs ih =>
    rw [List.foldl_cons, ih, L.assoc]
    rfl

/-- Physically omit the selected addresses in the independent cold reference. -/
theorem eraseMany_eq_cold_survivors [DecidableEq (Route t)] (u : Cache M t) (hu : Valid L u)
    (ps : List (Route t)) :
    root (eraseMany L u ps) =
      (((addresses t).filter (fun q => decide (q ∉ ps))).map (readAt u)).foldl L.mul L.one := by
  rw [valid_root L (eraseMany_valid L ps u hu), word_map, chronological_fold, L.left]
  generalize addresses t = qs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have h := eraseMany_read L ps u q
    rw [List.map_cons, List.filter_cons]
    change L.mul (readAt (eraseMany L u ps) q)
      (cold L (qs.map (readAt (eraseMany L u ps)))) = _
    rw [ih]
    by_cases e : q ∈ ps
    · simp [e, h.1 e, L.left]
    · simp only [e, not_false_eq_true, decide_true, ite_true, List.map_cons, h.2 e]
      rfl

/-! ## Exact internal-write accounting

The endpoint difference is a mathematical quantity. The eager algorithm
above makes no equality decisions. A schedule can interleave arbitrary
writes and even overwrite the same record more than once.
-/

noncomputable def fee (x y : M) : Nat := by
  classical
  exact if x = y then 0 else 1

noncomputable def delta : {s : Shape} → Cache M s → Cache M s → Nat
  | _, .leaf _, .leaf _ => 0
  | _, .node x a b, .node y c d => delta a c + delta b d + fee x y

theorem delta_self (u : Cache M t) : delta u u = 0 := by
  induction u with
  | leaf => rfl
  | node _ _ _ ha hb => simp [delta, ha, hb, fee]

theorem fee_triangle (x y z : M) : fee x z ≤ fee x y + fee y z := by
  unfold fee
  split <;> split <;> split <;> simp_all

theorem delta_triangle (u v w : Cache M t) :
    delta u w ≤ delta u v + delta v w := by
  induction u with
  | leaf => cases v; cases w; exact Nat.le_refl _
  | node x a b ia ib =>
    cases v with
    | node y c d =>
      cases w with
      | node z e f =>
        have h := fee_triangle x y z
        have hl := ia c e
        have hr := ib d f
        simp only [delta]
        omega

/-- Physical schedules. Each internal write targets one record. The
    intermediate caches in a sequence need not have valid products. -/
inductive Writes {X : Type} : {s : Shape} → Cache X s → Cache X s → Nat → Prop where
  | skip {s} (a : Cache X s) : Writes a a 0
  | leaf (x y : X) : Writes (.leaf x) (.leaf y) 0
  | top {a b} (x y : X) (c : Cache X a) (d : Cache X b) :
      Writes (.node x c d) (.node y c d) 1
  | left {a b n} {c e : Cache X a} (x : X) (d : Cache X b) :
      Writes c e n → Writes (.node x c d) (.node x e d) n
  | right {a b n} {d f : Cache X b} (x : X) (c : Cache X a) :
      Writes d f n → Writes (.node x c d) (.node x c f) n
  | seq {s n m} {a b c : Cache X s} :
      Writes a b n → Writes b c m → Writes a c (n + m)

theorem writes_lower {u v : Cache M t} {n : Nat} (h : Writes u v n) : delta u v ≤ n := by
  induction h with
  | skip a => simp [delta_self]
  | leaf => exact Nat.le_refl _
  | top => simp only [delta, delta_self, Nat.zero_add, fee]; split <;> decide
  | left _ _ _ ih | right _ _ _ ih => simpa [delta, delta_self, fee] using ih
  | seq h₁ h₂ ih₁ ih₂ => exact Nat.le_trans (delta_triangle _ _ _) (Nat.add_le_add ih₁ ih₂)

theorem writes_attain (u v : Cache M t) : Writes u v (delta u v) := by
  induction u with
  | leaf x => cases v; exact .leaf _ _
  | node x a b ia ib =>
    cases v with
    | node y c d =>
      rw [delta]
      apply Writes.seq (Writes.seq (.left x b (ia c)) (.right x c (ib d)))
      by_cases h : x = y
      · subst y; simp [fee]; exact .skip _
      · simp [fee, h]; exact .top _ _ _ _

/-- A path refresh uses at most one changed record per ancestor. -/
theorem put_delta_le (u : Cache M t) (p : Route t) (x : M) :
    delta u (put L x u p) ≤ depth p := by
  induction p with
  | here => cases u; exact Nat.le_refl _
  | left p ih =>
    cases u with
    | node y a b =>
      have h := ih a
      simp only [put, combine, delta, delta_self, depth, fee]
      split <;> omega
  | right p ih =>
    cases u with
    | node y a b =>
      have h := ih b
      simp only [put, combine, delta, delta_self, depth, fee]
      split <;> omega

/-- Feasibility ranges over all legal schedules and final caches. -/
def CanEdit (u : Cache M t) (p : Route t) (x : M) (b : Nat) : Prop :=
  ∃ v n, Correct L u v p x ∧ Writes u v n ∧ n ≤ b

theorem edit_cost_iff (u : Cache M t) (hu : Valid L u) (p : Route t) (x : M) (b : Nat) :
    CanEdit L u p x b ↔ delta u (put L x u p) ≤ b := by
  constructor
  · rintro ⟨v, n, hv, hw, hn⟩
    rw [← (correct_iff L hu p x).mp hv]
    exact Nat.le_trans (writes_lower hw) hn
  · intro h
    exact ⟨_, _, (correct_iff L hu p x).mpr rfl, writes_attain _ _, h⟩

/-- Full eager refresh has an explicit schedule of exactly one write per
    ancestor, including redundant writes when products coincide. -/
theorem refresh_writes (u : Cache M t) (p : Route t) (x : M) :
    Writes u (put L x u p) (depth p) := by
  induction p with
  | here => cases u; exact .leaf _ _
  | left p ih =>
    cases u with
    | node y a b =>
      exact Writes.seq (.left y b (ih a)) (.top _ _ _ _)
  | right p ih =>
    cases u with
    | node y a b =>
      exact Writes.seq (.right y a (ih b)) (.top _ _ _ _)

def blank (s : Shape) : Cache M s := build L s (fun _ => L.one)

theorem blank_root (s : Shape) : root (blank L s) = L.one := by
  induction s with
  | tip => rfl
  | fork a b ha hb =>
    change L.mul (root (blank L a)) (root (blank L b)) = L.one
    rw [ha, hb, L.left]

theorem blank_restore (p : Route t) (x : M) :
    put L L.one (put L x (blank L t) p) p = blank L t := by
  have h := build_valid L t (fun _ => L.one)
  apply valid_unique L (put_valid L _ _ _ (put_valid L _ _ _ h)) h
  intro q
  by_cases e : q = p
  · subst q; rw [read_put_same, read_build]
  · rw [read_put_other L _ _ _ q e, read_put_other L _ _ _ q e]

theorem isolated_root (p : Route t) (x : M) : root (put L x (blank L t) p) = x := by
  induction p with
  | here => rfl
  | @left a b p ih =>
    change L.mul (root (put L x (blank L a) p)) (root (blank L b)) = x
    rw [ih, blank_root, L.right]
  | @right a b p ih =>
    change L.mul (root (blank L a)) (root (put L x (blank L b) p)) = x
    rw [ih, blank_root, L.left]

theorem isolated_delta (p : Route t) (x : M) (hx : x ≠ L.one) :
    delta (put L x (blank L t) p) (blank L t) = depth p := by
  induction p with
  | here => rfl
  | @left a b p ih =>
    change delta (put L x (blank L a) p) (blank L a) + delta (blank L b) (blank L b) +
      fee (root (put L x (blank L (.fork a b)) (.left p))) (root (blank L (.fork a b))) = _
    rw [ih, delta_self, isolated_root, blank_root, depth]
    simp [fee, hx]
  | @right a b p ih =>
    change delta (blank L a) (blank L a) + delta (put L x (blank L b) p) (blank L b) +
      fee (root (put L x (blank L (.fork a b)) (.right p))) (root (blank L (.fork a b))) = _
    rw [ih, delta_self, isolated_root, blank_root, depth]
    simp [fee, hx]

/-- Every route is realizable. On the isolated nonidentity instance an
    arbitrary correct schedule needs exactly the depth as minimum budget. -/
theorem isolated_route_depth_exact (p : Route t) (x : M) (hx : x ≠ L.one) (b : Nat) :
    let u := put L x (blank L t) p
    Valid L u ∧ readAt u p = x ∧ (∀ q, q ≠ p → readAt u q = L.one) ∧
      root u = x ∧ put L L.one u p = blank L t ∧
      (CanEdit L u p L.one b ↔ depth p ≤ b) := by
  have h := put_valid L x (blank L t) p (build_valid L _ _)
  refine ⟨h, read_put_same L _ _ _, ?_, isolated_root L p x, blank_restore L p x, ?_⟩
  · intro q e
    rw [read_put_other L _ _ _ q e]
    exact read_build L q (fun _ => L.one)
  · rw [edit_cost_iff L _ h, blank_restore, isolated_delta L p x hx]

/-! ## From fixed shapes to the exact minimax budget -/

def Fits (s : Shape) (b : Nat) : Prop :=
  ∀ (u : Cache M s), Valid L u → ∀ p, CanEdit L u p L.one b

def Feasible (n b : Nat) : Prop := ∃ s, slots s = n ∧ Fits L s b

theorem fixed_shape_iff (x : M) (hx : x ≠ L.one) (s : Shape) (b : Nat) :
    Fits L s b ↔ height s ≤ b := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := deepest s
    obtain ⟨hu, _, _, _, _, cost⟩ := isolated_route_depth_exact L p x hx b
    rw [← hp]
    exact cost.mp (h _ hu p)
  · intro hb u hu p
    exact (edit_cost_iff L u hu p L.one b).mpr
      (Nat.le_trans (put_delta_le L u p _) (Nat.le_trans (depth_le_height p) hb))

theorem all_replacements_iff (x : M) (hx : x ≠ L.one) (s : Shape) (b : Nat) :
    (∀ (u : Cache M s), Valid L u → ∀ p y, CanEdit L u p y b) ↔ height s ≤ b := by
  constructor
  · intro h
    exact (fixed_shape_iff L x hx s b).mp (fun u hu p => h u hu p L.one)
  · intro hb u hu p y
    exact ⟨_, _, (correct_iff L hu p y).mpr rfl, refresh_writes L u p y,
      Nat.le_trans (depth_le_height p) hb⟩

theorem capacity (s : Shape) (b : Nat) (h : height s ≤ b) : slots s ≤ 2 ^ b := by
  induction s generalizing b with
  | tip => exact Nat.two_pow_pos _
  | fork a c ia ic =>
    cases b with
    | zero => simp [height] at h
    | succ b =>
      rw [height] at h
      have ha := ia b (by omega)
      have hc := ic b (by omega)
      rw [slots, Nat.pow_succ]
      omega

/-- Construct exactly n real slots. Collapse a redundant top level if
    possible, otherwise split off a full left half. Domain 1 ≤ n ≤ 2^b. -/
def pack : Nat → Nat → Shape
  | 0, _ => .tip
  | b + 1, n =>
    if n ≤ 2 ^ b then pack b n
    else .fork (pack b (2 ^ b)) (pack b (n - 2 ^ b))

theorem pack_spec (b n : Nat) (pos : 0 < n) (fit : n ≤ 2 ^ b) :
    slots (pack b n) = n ∧ height (pack b n) ≤ b := by
  induction b generalizing n with
  | zero =>
    rw [Nat.pow_zero] at fit
    exact ⟨by rw [pack, slots]; omega, Nat.le_refl _⟩
  | succ b ih =>
    rw [pack]
    split
    · rename_i h
      have q := ih n pos h
      exact ⟨q.1, Nat.le_succ_of_le q.2⟩
    · rw [Nat.pow_succ] at fit
      obtain ⟨al, ah⟩ := ih (2 ^ b) (Nat.two_pow_pos b) (Nat.le_refl _)
      obtain ⟨cl, ch⟩ := ih (n - 2 ^ b) (by omega) (by omega)
      rw [slots, al, cl, height]
      omega

theorem eager_tree_record_budget_iff (x : M) (hx : x ≠ L.one) (n b : Nat) (pos : 0 < n) :
    Feasible L n b ↔ n ≤ 2 ^ b := by
  constructor
  · rintro ⟨s, rfl, h⟩
    exact capacity s b ((fixed_shape_iff L x hx s b).mp h)
  · intro h
    obtain ⟨hs, hh⟩ := pack_spec b n pos h
    exact ⟨_, hs, (fixed_shape_iff L x hx _ b).mpr hh⟩

/-- Integer ceiling log, including the singleton case. -/
def ceilLog (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem ceilLog_le_iff (n b : Nat) : ceilLog n ≤ b ↔ n ≤ 2 ^ b := by
  unfold ceilLog
  split
  · have h := Nat.two_pow_pos b
    omega
  · have h := Nat.log2_lt (k := b) (n := n - 1) (by omega)
    omega

theorem optimal_pack (n : Nat) (pos : 0 < n) :
    slots (pack (ceilLog n) n) = n ∧ height (pack (ceilLog n) n) = ceilLog n := by
  obtain ⟨hs, hh⟩ := pack_spec (ceilLog n) n pos ((ceilLog_le_iff n _).mp (Nat.le_refl _))
  refine ⟨hs, Nat.le_antisymm hh ((ceilLog_le_iff n _).mpr ?_)⟩
  have cap := capacity (pack (ceilLog n) n) _ (Nat.le_refl _)
  rw [hs] at cap
  exact cap

theorem minimum_unique (x : M) (hx : x ≠ L.one) (n b : Nat) (pos : 0 < n) :
    (Feasible L n b ∧ ∀ c, Feasible L n c → b ≤ c) ↔ b = ceilLog n := by
  have e (c : Nat) : Feasible L n c ↔ ceilLog n ≤ c :=
    (eager_tree_record_budget_iff L x hx n c pos).trans (ceilLog_le_iff n c).symm
  constructor
  · rintro ⟨h, least⟩
    exact Nat.le_antisymm (least _ ((e _).mpr (Nat.le_refl _))) ((e _).mp h)
  · rintro rfl
    exact ⟨(e _).mpr (Nat.le_refl _), fun c => (e c).mp⟩

/-- A concrete losing input exists on every candidate topology below budget. -/
theorem below_log_tree_obstruction (x : M) (hx : x ≠ L.one) (s : Shape) (b : Nat)
    (small : b < ceilLog (slots s)) :
    ∃ (p : Route s) (u : Cache M s), Valid L u ∧ root u = x ∧
      root (put L L.one u p) = L.one ∧ ¬ CanEdit L u p L.one b := by
  obtain ⟨p, hp⟩ := deepest s
  obtain ⟨hu, _, _, hr, he, cost⟩ := isolated_route_depth_exact L p x hx b
  refine ⟨p, _, hu, hr, ?_, ?_⟩
  · rw [he, blank_root]
  · intro h
    have e := hp ▸ cost.mp h
    exact Nat.not_le_of_lt small ((ceilLog_le_iff _ _).mpr (capacity s b e))

/-! ## Concrete witnesses and scope tests -/

def lastLaw : Law (Option Bool) where
  one := none
  mul a b := match b with | none => a | some v => some v
  left a := by cases a <;> rfl
  right _ := rfl
  assoc a b c := by cases c <;> rfl

def concatLaw : Law (List Nat) where
  one := []
  mul := List.append
  left _ := rfl
  right := List.append_nil
  assoc := List.append_assoc

theorem witness_t8_b3_t9_b4 :
    (Feasible lastLaw 8 3 ∧ ¬ Feasible lastLaw 8 2) ∧
    (Feasible concatLaw 9 4 ∧ ¬ Feasible concatLaw 9 3) := by
  have a := eager_tree_record_budget_iff lastLaw (some true) (by decide) 8
  have b := eager_tree_record_budget_iff concatLaw [7] (by decide) 9
  rw [a 3 (by decide), a 2 (by decide), b 4 (by decide), b 3 (by decide)]
  decide

def sample : Cache (List Nat) (.fork (.fork .tip .tip) (.fork .tip .tip)) :=
  combine concatLaw (combine concatLaw (.leaf [4]) (.leaf [1]))
    (combine concatLaw (.leaf [9]) (.leaf [2]))

theorem witness_ordered_excision :
    Valid concatLaw sample ∧ root sample = [4, 1, 9, 2] ∧
      root (put concatLaw [] sample (.right (.left .here))) = [4, 1, 2] ∧
      ¬ CanEdit concatLaw sample (.right (.left .here)) [] 1 := by
  have h : Valid concatLaw sample := by
    simp [sample, combine, Valid]
  refine ⟨h, rfl, rfl, ?_⟩
  rw [edit_cost_iff concatLaw sample h]
  simp [sample, combine, put, delta, fee, root, concatLaw]

/-- Masked change. A positive depth does not force a write on every input. -/
theorem witness_masked_leaf :
    let u := combine lastLaw (.leaf (some false)) (.leaf (some true))
    Valid lastLaw u ∧ readAt u (.left .here) ≠ lastLaw.one ∧
      depth (Route.left (r := .tip) .here) = 1 ∧
      CanEdit lastLaw u (.left .here) lastLaw.one 0 := by
  let u := combine lastLaw (.leaf (some false)) (.leaf (some true))
  have h : Valid lastLaw u := ⟨rfl, trivial, trivial⟩
  exact ⟨h, by decide, rfl, _, _, (correct_iff lastLaw h _ _).mpr rfl,
    Writes.left _ _ (.leaf _ _), Nat.le_refl _⟩

def trivialLaw : Law Unit where
  one := ()
  mul _ _ := ()
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

/-- Without a nonidentity element even nine slots need no internal writes. -/
theorem singleton_countermodel : Feasible trivialLaw 9 0 ∧ ¬ (9 ≤ (2 : Nat) ^ 0) := by
  refine ⟨⟨pack 4 9, by decide, ?_⟩, by decide⟩
  intro u hu p
  exact ⟨u, 0, ⟨hu, rfl, fun _ _ => rfl⟩, .skip u, Nat.le_refl _⟩

end V8M04

#print axioms V8M04.cold_append
#print axioms V8M04.cold_neutral
#print axioms V8M04.depth_le_height
#print axioms V8M04.deepest
#print axioms V8M04.build_valid
#print axioms V8M04.read_build
#print axioms V8M04.valid_unique
#print axioms V8M04.valid_root
#print axioms V8M04.put_valid
#print axioms V8M04.read_put_same
#print axioms V8M04.read_put_other
#print axioms V8M04.correct_iff
#print axioms V8M04.split_route
#print axioms V8M04.tree_excision_eq_cold_fold
#print axioms V8M04.eraseMany_valid
#print axioms V8M04.eraseMany_read
#print axioms V8M04.eraseMany_set_eq
#print axioms V8M04.eraseMany_perm
#print axioms V8M04.addresses_length
#print axioms V8M04.word_map
#print axioms V8M04.chronological_fold
#print axioms V8M04.eraseMany_eq_cold_survivors
#print axioms V8M04.delta_self
#print axioms V8M04.fee_triangle
#print axioms V8M04.delta_triangle
#print axioms V8M04.writes_lower
#print axioms V8M04.writes_attain
#print axioms V8M04.put_delta_le
#print axioms V8M04.edit_cost_iff
#print axioms V8M04.refresh_writes
#print axioms V8M04.blank_root
#print axioms V8M04.blank_restore
#print axioms V8M04.isolated_root
#print axioms V8M04.isolated_delta
#print axioms V8M04.isolated_route_depth_exact
#print axioms V8M04.fixed_shape_iff
#print axioms V8M04.all_replacements_iff
#print axioms V8M04.capacity
#print axioms V8M04.pack_spec
#print axioms V8M04.eager_tree_record_budget_iff
#print axioms V8M04.ceilLog_le_iff
#print axioms V8M04.optimal_pack
#print axioms V8M04.minimum_unique
#print axioms V8M04.below_log_tree_obstruction
#print axioms V8M04.witness_t8_b3_t9_b4
#print axioms V8M04.witness_ordered_excision
#print axioms V8M04.witness_masked_leaf
#print axioms V8M04.singleton_countermodel
