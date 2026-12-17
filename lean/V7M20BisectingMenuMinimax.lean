import Init

/-!
# W4: exact noiseless binary identification

One common passive observation fixes the support. Several worlds can demand the
same decision. A probe is charged once per answer. The menu can depend on the
remaining support. Policies see answers only. Their cost is bounded on the
actual worlds, so inaccessible branches cannot inflate the lower bound.

A bisection halves *leaf capacity*. At a nonpower of two there can be spare
slots, and a decision present on both sides consumes one of them. The finite
checker works on supports without enumerating policies or guessing outputs.
-/

set_option autoImplicit false
namespace V7M20

def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem clog2_le_iff (n d : Nat) : clog2 n ≤ d ↔ n ≤ 2 ^ d := by
  unfold clog2
  split
  · have : 0 < 2 ^ d := Nat.pow_pos (by decide)
    omega
  · constructor
    · intro h
      have := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := n - 1))
        (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      omega
    · intro h
      apply Nat.le_of_not_gt
      intro bad
      have := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show d ≤ (n - 1).log2 by omega)) (Nat.log2_self_le (n := n - 1) (by omega))
      omega

theorem capacity_clog2 (m : Nat) : m ≤ 2 ^ clog2 m :=
  (clog2_le_iff m _).mp (Nat.le_refl _)

inductive Tree (Q : Type) where
  | leaf (decision : Nat)
  | ask (q : Q) (no yes : Tree Q)

variable {W Q : Type}

def Tree.run : Tree Q → (Q → Bool) → Nat
  | .leaf i, _ => i
  | .ask q l r, reply => if reply q then r.run reply else l.run reply

def Tree.steps : Tree Q → (Q → Bool) → Nat
  | .leaf _, _ => 0
  | .ask q l r, reply => (if reply q then r.steps reply else l.steps reply) + 1

def Tree.depth : Tree Q → Nat
  | .leaf _ => 0
  | .ask _ l r => max l.depth r.depth + 1

theorem steps_le_depth (T : Tree Q) (reply : Q → Bool) : T.steps reply ≤ T.depth := by
  induction T with
  | leaf => exact Nat.le_refl _
  | ask q l r hl hr =>
    simp only [Tree.steps, Tree.depth]
    split <;> omega

abbrev Menu (W Q : Type) := List W → Q → Prop

def free : Menu W Q := fun _ _ => True

section Support
variable (t : W → Nat) (a : Q → W → Bool) (M : Menu W Q)

def labels : List W → List Nat
  | [] => []
  | w :: S => t w :: (labels S).erase (t w)

def width (S : List W) := (labels t S).length

def cell (S : List W) (q : Q) (b : Bool) := S.filter fun w => a q w == b

theorem mem_labels (S : List W) (i : Nat) :
    i ∈ labels t S ↔ ∃ w ∈ S, t w = i := by
  induction S with
  | nil => simp [labels]
  | cons w S ih =>
    by_cases e : i = t w
    · subst i
      exact iff_of_true (by simp [labels]) ⟨w, by simp, rfl⟩
    · rw [labels, List.mem_cons, List.mem_erase_of_ne e, ih]
      simp only [List.mem_cons]
      grind

theorem labels_nodup (S : List W) : (labels t S).Nodup := by
  induction S with
  | nil => simp [labels]
  | cons w S ih =>
    rw [labels, List.nodup_cons]
    exact ⟨ih.not_mem_erase, ih.erase _⟩

theorem width_id (S : List Nat) (nd : S.Nodup) : width id S = S.length := by
  have same (i : Nat) : i ∈ labels id S ↔ i ∈ S := by simp [mem_labels]
  exact Nat.le_antisymm
    ((labels_nodup id S).length_le_of_subset (fun {i} => (same i).mp))
    (nd.length_le_of_subset (fun {i} => (same i).mpr))

theorem pure_iff (S : List W) : width t S ≤ 1 ↔ ∃ i, ∀ w ∈ S, t w = i := by
  constructor
  · intro h
    refine ⟨(labels t S).headD 0, fun w hw => ?_⟩
    have mem := (mem_labels t S (t w)).mpr ⟨w, hw, rfl⟩
    unfold width at h
    revert mem h
    cases labels t S with
    | nil => simp
    | cons i tail => cases tail <;> simp
  · rintro ⟨i, same⟩
    have sub : labels t S ⊆ [i] := by
      intro j hj
      obtain ⟨w, hw, rfl⟩ := (mem_labels t S j).mp hj
      simp [same w hw]
    exact (labels_nodup t S).length_le_of_subset sub

theorem mem_cell (S : List W) (q : Q) (b : Bool) (w : W) :
    w ∈ cell a S q b ↔ w ∈ S ∧ a q w = b := by simp [cell]

def Legal : List W → Tree Q → Prop
  | _, .leaf _ => True
  | S, .ask q l r =>
    M S q ∧ Legal (cell a S q false) l ∧ Legal (cell a S q true) r

def Solves (S : List W) (d : Nat) (T : Tree Q) :=
  Legal a M S T ∧ ∀ w ∈ S, T.run (fun q => a q w) = t w ∧ T.steps (fun q => a q w) ≤ d

def Feasible (S : List W) (d : Nat) := ∃ T, Solves t a M S d T

def Optimal (S : List W) (d : Nat) :=
  Feasible t a M S d ∧ ∀ e, Feasible t a M S e → d ≤ e

theorem free_legal (S : List W) (T : Tree Q) : Legal a free S T := by
  induction T generalizing S with
  | leaf => trivial
  | ask _ _ _ l r => exact ⟨trivial, l _, r _⟩

theorem pure_feasible (S : List W) (d : Nat) (h : width t S ≤ 1) :
    Feasible t a M S d := by
  obtain ⟨i, same⟩ := (pure_iff t S).mp h
  exact ⟨.leaf i, trivial, fun w hw => ⟨(same w hw).symm, Nat.zero_le _⟩⟩

theorem feasible_zero (S : List W) : Feasible t a M S 0 ↔ width t S ≤ 1 := by
  refine ⟨?_, pure_feasible t a M S 0⟩
  rintro ⟨T, _, h⟩
  apply (pure_iff t S).mpr
  cases T with
  | leaf i => exact ⟨i, fun w hw => (h w hw).1.symm⟩
  | ask q l r =>
    refine ⟨0, fun w hw => ?_⟩
    have bad := (h w hw).2
    simp [Tree.steps] at bad

theorem fork_iff (S : List W) (d : Nat) (q : Q) (l r : Tree Q) :
    Solves t a M S (d + 1) (.ask q l r) ↔ M S q ∧
    Solves t a M (cell a S q false) d l ∧ Solves t a M (cell a S q true) d r := by
  constructor
  · rintro ⟨⟨hq, hl, hr⟩, h⟩
    refine ⟨hq, ⟨hl, ?_⟩, ⟨hr, ?_⟩⟩
    all_goals
      intro w hw
      obtain ⟨hs, bit⟩ := (mem_cell _ _ _ _ _).mp hw
      simpa [Tree.run, Tree.steps, bit] using h w hs
  · rintro ⟨hq, ⟨hl, left⟩, ⟨hr, right⟩⟩
    refine ⟨⟨hq, hl, hr⟩, fun w hw => ?_⟩
    cases bit : a q w with
    | false =>
      simpa [Tree.run, Tree.steps, bit] using left w ((mem_cell _ _ _ _ _).mpr ⟨hw, bit⟩)
    | true =>
      simpa [Tree.run, Tree.steps, bit] using right w ((mem_cell _ _ _ _ _).mpr ⟨hw, bit⟩)

theorem feasible_succ (S : List W) (d : Nat) :
    Feasible t a M S (d + 1) ↔ width t S ≤ 1 ∨
      ∃ q, M S q ∧ Feasible t a M (cell a S q false) d ∧ Feasible t a M (cell a S q true) d := by
  constructor
  · rintro ⟨T, h⟩
    cases T with
    | leaf i => exact Or.inl ((pure_iff t S).mpr ⟨i, fun w hw => (h.2 w hw).1.symm⟩)
    | ask q l r =>
      obtain ⟨hq, hl, hr⟩ := (fork_iff t a M S d q l r).mp h
      exact Or.inr ⟨q, hq, ⟨l, hl⟩, r, hr⟩
  · rintro (h | ⟨q, hq, ⟨l, hl⟩, r, hr⟩)
    · exact pure_feasible t a M S _ h
    · exact ⟨_, (fork_iff t a M S d q l r).mpr ⟨hq, hl, hr⟩⟩

def side (S : List W) (q : Q) (b : Bool) := width t (cell a S q b)

theorem split_cover (S : List W) (q : Q) :
    width t S ≤ side t a S q false + side t a S q true := by
  have sub : labels t S ⊆ labels t (cell a S q false) ++ labels t (cell a S q true) := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := (mem_labels t S i).mp hi
    rw [List.mem_append, mem_labels, mem_labels]
    cases bit : a q w
    · exact Or.inl ⟨w, (mem_cell _ _ _ _ _).mpr ⟨hw, bit⟩, rfl⟩
    · exact Or.inr ⟨w, (mem_cell _ _ _ _ _).mpr ⟨hw, bit⟩, rfl⟩
  simpa only [side, width, List.length_append] using (labels_nodup t S).length_le_of_subset sub

theorem decision_bound (S : List W) (d : Nat) (h : Feasible t a M S d) :
    width t S ≤ 2 ^ d := by
  induction d generalizing S with
  | zero => exact (feasible_zero t a M S).mp h
  | succ d ih =>
    rcases (feasible_succ t a M S d).mp h with pure | ⟨q, _, hl, hr⟩
    · exact Nat.le_trans pure (Nat.pow_pos (by decide))
    have l := ih _ hl
    have r := ih _ hr
    have cov := split_cover t a S q
    unfold side at cov
    rw [Nat.pow_succ]
    omega

theorem adaptive_lower (S : List W) (d : Nat) (h : Feasible t a M S d) :
    clog2 (width t S) ≤ d :=
  (clog2_le_iff _ _).mpr (decision_bound t a M S d h)

/-- Duplicate consumption is counted by decision, even for many worlds per decision. -/
def overlap (S : List W) (q : Q) :=
  (labels t (cell a S q false)).countP (labels t (cell a S q true)).contains

theorem split_accounting (S : List W) (q : Q) :
    width t S + overlap t a S q = side t a S q false + side t a S q true := by
  let L := labels t (cell a S q false)
  let R := labels t (cell a S q true)
  let U := L.filter (fun i => !R.contains i) ++ R
  have nd : U.Nodup := by
    refine List.nodup_append.mpr ⟨(labels_nodup t _).filter _, labels_nodup t _, ?_⟩
    intro i hi j hj eq
    have h : i ∉ R := by simpa using (List.mem_filter.mp hi).2
    exact h (eq.symm ▸ hj)
  have same (i : Nat) : i ∈ U ↔ i ∈ labels t S := by
    have sides : i ∈ labels t S ↔ i ∈ L ∨ i ∈ R := by
      simp only [L, R, mem_labels, mem_cell]
      constructor
      · rintro ⟨w, hw, h⟩
        cases e : a q w
        · exact Or.inl ⟨w, ⟨hw, e⟩, h⟩
        · exact Or.inr ⟨w, ⟨hw, e⟩, h⟩
      · rintro (⟨w, ⟨hw, _⟩, h⟩ | ⟨w, ⟨hw, _⟩, h⟩) <;> exact ⟨w, hw, h⟩
    rw [sides]
    by_cases h : i ∈ R <;> simp [U, h]
  have len : U.length = width t S := Nat.le_antisymm
    (nd.length_le_of_subset (fun {i} => (same i).mp))
    ((labels_nodup t S).length_le_of_subset (fun {i} => (same i).mpr))
  have counts := List.length_eq_countP_add_countP R.contains (l := L)
  have neg : (fun i => decide (¬ R.contains i = true)) = (fun i => !R.contains i) := by
    funext i
    cases R.contains i <;> rfl
  rw [neg] at counts
  change width t S + L.countP R.contains = L.length + R.length
  rw [← len, List.length_append, ← List.countP_eq_length_filter]
  omega

/-- Each half contains real decisions and unused slots. A label in both
    children also spends one unit of the parent's spare capacity. -/
def Split (S : List W) (q : Q) (d : Nat) :=
  ∃ u v : Nat, side t a S q false + u = 2 ^ d ∧ side t a S q true + v = 2 ^ d ∧
    width t S + overlap t a S q + u + v = 2 ^ (d + 1)

theorem split_iff (S : List W) (q : Q) (d : Nat) :
    Split t a S q d ↔ side t a S q false ≤ 2 ^ d ∧ side t a S q true ≤ 2 ^ d := by
  unfold Split
  rw [Nat.pow_succ, split_accounting]
  constructor
  · rintro ⟨u, v, hu, hv, _⟩
    omega
  · intro h
    exact ⟨2 ^ d - side t a S q false, 2 ^ d - side t a S q true, by omega⟩

theorem saturated_split (S : List W) (q : Q) (d : Nat)
    (full : width t S = 2 ^ (d + 1)) (split : Split t a S q d) :
    side t a S q false = 2 ^ d ∧ side t a S q true = 2 ^ d ∧ overlap t a S q = 0 := by
  obtain ⟨u, v, hu, hv, sum⟩ := split
  omega

/-- Local bisection certificates follow the chosen questions at reachable cells.
    Inherited budgets can exceed the ceiling log of a child. -/
def Bisecting : Nat → List W → Prop
  | 0, S => width t S ≤ 1
  | d + 1, S => width t S ≤ 1 ∨ ∃ q, M S q ∧ Split t a S q d ∧
      Bisecting d (cell a S q false) ∧ Bisecting d (cell a S q true)

theorem feasible_iff_bisecting (d : Nat) (S : List W) :
    Feasible t a M S d ↔ Bisecting t a M d S := by
  induction d generalizing S with
  | zero => exact feasible_zero t a M S
  | succ d ih =>
    rw [feasible_succ, Bisecting]
    constructor
    · rintro (h | ⟨q, hq, l, r⟩)
      · exact Or.inl h
      · exact Or.inr ⟨q, hq, (split_iff t a S q d).mpr
          ⟨decision_bound t a M _ d l, decision_bound t a M _ d r⟩,
          (ih _).mp l, (ih _).mp r⟩
    · rintro (h | ⟨q, hq, _, l, r⟩)
      · exact Or.inl h
      · exact Or.inr ⟨q, hq, (ih _).mpr l, (ih _).mpr r⟩

theorem menu_attains_clog2_iff_bisecting (S : List W) :
    Optimal t a M S (clog2 (width t S)) ↔ Bisecting t a M (clog2 (width t S)) S := by
  rw [← feasible_iff_bisecting]
  exact ⟨And.left, fun h => ⟨h, adaptive_lower t a M S⟩⟩

/-- The stronger convention demands a near-half split on every impure sub-support. -/
def HalvesEverySubset (S : List W) :=
  ∀ U : List W, U ⊆ S → 1 < width t U →
    ∃ q, M U q ∧ ∀ b, 2 * side t a U q b ≤ width t U + 1

theorem halving_suffices (S : List W) (h : HalvesEverySubset t a M S) :
    Optimal t a M S (clog2 (width t S)) := by
  have build (d : Nat) (U : List W) (sub : U ⊆ S) (cap : width t U ≤ 2 ^ d) :
      Feasible t a M U d := by
    induction d generalizing U with
    | zero => exact pure_feasible t a M U _ cap
    | succ d ih =>
      rw [feasible_succ]
      by_cases small : width t U ≤ 1
      · exact Or.inl small
      obtain ⟨q, hq, halves⟩ := h U sub (by omega)
      have child (b : Bool) : Feasible t a M (cell a U q b) d := by
        apply ih
        · exact fun _ hw => sub ((mem_cell _ _ _ _ _).mp hw).1
        · rw [Nat.pow_succ] at cap
          have hb := halves b
          unfold side at hb
          omega
      exact Or.inr ⟨q, hq, child false, child true⟩
  exact ⟨build _ S (fun _ hw => hw) (capacity_clog2 _), adaptive_lower t a M S⟩

def listed (qs : List W → List Q) : Menu W Q := fun S q => q ∈ qs S

def checkMenu (qs : List W → List Q) : Nat → List W → Bool
  | 0, S => decide (width t S ≤ 1)
  | d + 1, S => decide (width t S ≤ 1) || (qs S).any fun q =>
      decide (side t a S q false ≤ 2 ^ d) && decide (side t a S q true ≤ 2 ^ d) &&
      checkMenu qs d (cell a S q false) && checkMenu qs d (cell a S q true)

theorem checkMenu_spec (qs : List W → List Q) (d : Nat) (S : List W) :
    checkMenu t a qs d S = true ↔ Feasible t a (listed qs) S d := by
  rw [feasible_iff_bisecting]
  induction d generalizing S with
  | zero => simp [checkMenu, Bisecting]
  | succ d ih =>
    simp only [checkMenu, Bisecting, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, ih, listed, split_iff, and_assoc]

end Support

/-! ## Matching policies on a canonical ordinal domain -/

def cut (pivot x : Nat) := decide (pivot ≤ x)

def median : Nat → Nat → Nat → Tree Nat
  | 0, lo, _ => .leaf lo
  | d + 1, lo, n =>
    if n ≤ 1 then .leaf lo else
      .ask (lo + n / 2) (median d lo (n / 2)) (median d (lo + n / 2) (n - n / 2))

theorem median_spec (d lo n : Nat) (cap : n ≤ 2 ^ d) :
    (median d lo n).depth ≤ d ∧
      ∀ x, lo ≤ x → x < lo + n → (median d lo n).run (fun q => cut q x) = x := by
  induction d generalizing lo n with
  | zero =>
    rw [Nat.pow_zero] at cap
    exact ⟨Nat.le_refl _, fun x _ _ => by simp only [median, Tree.run]; omega⟩
  | succ d ih =>
    rw [Nat.pow_succ] at cap
    rw [median]
    split
    · exact ⟨Nat.zero_le _, fun x _ _ => by simp only [Tree.run]; omega⟩
    · obtain ⟨dl, left⟩ := ih lo (n / 2) (by omega)
      obtain ⟨dr, right⟩ := ih (lo + n / 2) (n - n / 2) (by omega)
      constructor
      · simp only [Tree.depth]
        omega
      · intro x hx hy
        simp only [Tree.run, cut, decide_eq_true_eq]
        split
        · exact right x (by omega) (by omega)
        · exact left x hx (by omega)

theorem median_solves (m d : Nat) (cap : m ≤ 2 ^ d) :
    Solves id cut free (List.range m) d (median d 0 m) := by
  obtain ⟨depth, correct⟩ := median_spec d 0 m cap
  refine ⟨free_legal _ _ _, fun x hx => ⟨?_, Nat.le_trans (steps_le_depth _ _) depth⟩⟩
  exact correct x (Nat.zero_le _) (by simpa using List.mem_range.mp hx)

theorem ranks_width (m : Nat) : width id (List.range m) = m := by
  rw [width_id _ List.nodup_range, List.length_range]

theorem threshold_budget_iff (m d : Nat) :
    Feasible id cut free (List.range m) d ↔ clog2 m ≤ d := by
  constructor
  · intro h
    simpa only [ranks_width] using adaptive_lower id cut free _ _ h
  · intro h
    exact ⟨_, median_solves m d ((clog2_le_iff m d).mp h)⟩

/-- Upper = lower, with an executable tree and a converse for arbitrary menus. -/
theorem active_depth_eq_clog2_all_m (m : Nat) :
    Optimal id cut free (List.range m) (clog2 m) ∧
    Solves id cut free (List.range m) (clog2 m) (median (clog2 m) 0 m) ∧
    ∀ (U P : Type) (t : U → Nat) (a : P → U → Bool) (M : Menu U P)
      (S : List U) (d : Nat), width t S = m → Feasible t a M S d → clog2 m ≤ d := by
  refine ⟨⟨⟨_, median_solves m _ (capacity_clog2 m)⟩, fun d => (threshold_budget_iff m d).mp⟩,
    median_solves m _ (capacity_clog2 m), ?_⟩
  intro U P t a M S d eq h
  rw [← eq]
  exact adaptive_lower t a M S d h

def indicator (q x : Nat) := decide (x = q)

/-- Along an all-negative history, each test can remove at most one decision. -/
theorem singleton_lower (t : W → Nat) (M : Menu W Nat) (S : List W) (d : Nat)
    (h : Feasible t (fun q w => indicator q (t w)) M S d) : width t S ≤ d + 1 := by
  induction d generalizing S with
  | zero => exact (feasible_zero _ _ _ _).mp h
  | succ d ih =>
    rcases (feasible_succ _ _ _ _ _).mp h with pure | ⟨q, _, hl, _⟩
    · omega
    have bound := ih _ hl
    have sub : labels t S ⊆ q :: labels t (cell (fun p w => indicator p (t w)) S q false) := by
      intro i hi
      obtain ⟨w, hw, rfl⟩ := (mem_labels t S i).mp hi
      rw [List.mem_cons, mem_labels]
      by_cases e : t w = q
      · exact Or.inl e
      · exact Or.inr ⟨w, by simp [mem_cell, hw, indicator, e], rfl⟩
    have len := (labels_nodup t S).length_le_of_subset sub
    rw [List.length_cons] at len
    exact Nat.le_trans len (Nat.succ_le_succ bound)

def scan : List Nat → Tree Nat
  | [] => .leaf 0
  | x :: xs => if xs.isEmpty then .leaf x else .ask x (scan xs) (.leaf x)

theorem scan_spec (S : List Nat) :
    (scan S).depth = S.length - 1 ∧ ∀ x ∈ S, (scan S).run (fun q => indicator q x) = x := by
  induction S with
  | nil => simp [scan, Tree.depth]
  | cons i S ih =>
    cases S with
    | nil => simp [scan, Tree.depth, Tree.run]
    | cons j rest =>
      rw [scan, ite_eq_right (by simp)]
      constructor
      · simp [Tree.depth, ih.1]
      · intro x hx
        by_cases e : x = i
        · simp [Tree.run, indicator, e]
        · have h := ih.2 x ((List.mem_cons.mp hx).resolve_left e)
          simpa [Tree.run, indicator, e] using h

theorem singleton_menu_forces_m_minus_1 (m : Nat) :
    Optimal id indicator free (List.range m) (m - 1) := by
  constructor
  · obtain ⟨depth, correct⟩ := scan_spec (List.range m)
    rw [List.length_range] at depth
    exact ⟨_, free_legal _ _ _, fun x hx =>
      ⟨correct x hx, Nat.le_trans (steps_le_depth _ _) (Nat.le_of_eq depth)⟩⟩
  · intro d h
    have bound := singleton_lower id free (List.range m) d h
    rw [ranks_width] at bound
    omega

/-! ## Passive decisions with a common random tape -/

theorem zero_probe_constant (T : Tree Q) (h : T.depth = 0) :
    ∃ i, ∀ reply, T.run reply = i := by
  cases T with
  | leaf i => exact ⟨i, fun _ => rfl⟩
  | ask => simp [Tree.depth] at h

/-- Count successes once per tape. Off-support decisions spend mass as well. -/
theorem passive_mass (S draws : List Nat) (nd : S.Nodup) :
    (S.map (fun i => draws.count i)).sum ≤ draws.length := by
  induction draws with
  | nil =>
    have zero (xs : List Nat) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
      induction xs <;> simp_all
    simp [zero]
  | cons x xs ih =>
    have add (ys : List Nat) :
        (ys.map (fun i => (x :: xs).count i)).sum =
        (ys.map (fun i => xs.count i)).sum + ys.count x := by
      induction ys with
      | nil => simp
      | cons y ys h =>
        simp only [List.map_cons, List.sum_cons, h]
        rw [List.count_cons, List.count_cons]
        by_cases e : x = y
        · subst y
          simp <;> omega
        · simp [e, Ne.symm e] <;> omega
    rw [add, nd.count, List.length_cons]
    split <;> omega

theorem at_most_average (f : Nat → Nat) (S : List Nat) (ne : S ≠ []) :
    ∃ i ∈ S, S.length * f i ≤ (S.map f).sum := by
  induction S with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs = []
    · subst xs
      exact ⟨x, by simp, by simp⟩
    obtain ⟨y, hy, h⟩ := ih empty
    rw [List.length_cons, List.map_cons, List.sum_cons]
    by_cases e : f x ≤ f y
    · refine ⟨x, by simp, ?_⟩
      rw [Nat.succ_mul]
      have := Nat.mul_le_mul_left xs.length e
      omega
    · refine ⟨y, List.mem_cons_of_mem _ hy, ?_⟩
      rw [Nat.succ_mul]
      omega

/-- One entry per equally likely tape, independent of the hidden class.
    For a nonempty tape space, divide by m times its size to read the probability. -/
theorem passive_zero_probe_ceiling_one_over_m (m : Nat) (hm : 0 < m) (draws : List Nat) :
    ∃ i < m, m * draws.count i ≤ draws.length := by
  obtain ⟨i, hi, h⟩ := at_most_average (fun j => draws.count j) (List.range m)
    (by simp [Nat.ne_of_gt hm])
  rw [List.length_range] at h
  exact ⟨i, List.mem_range.mp hi, Nat.le_trans h (passive_mass _ _ List.nodup_range)⟩

theorem uniform_passive_attains (m : Nat) (hm : 0 < m) :
    0 < (List.range m).length ∧ ∀ i < m, m * (List.range m).count i = (List.range m).length := by
  refine ⟨by simpa using hm, fun i hi => ?_⟩
  rw [List.nodup_range.count_of_mem (List.mem_range.mpr hi), List.length_range, Nat.mul_one]

/-- Nonempty prefix sum, so the ordered-mass result needs only addition. -/
def massThrough {A : Type} [Add A] (p : Nat → A) : Nat → A
  | 0 => p 0
  | n + 1 => massThrough p n + p (n + 1)

/-- Arbitrary ordered masses, without a finite-tape assumption. For probability
    masses take u = 1/m. The budget then says that live outputs use at most
    unit mass. The remaining mass may be assigned to abstention. -/
theorem passive_common_law_ceiling {A : Type} [Add A] [LE A] [LT A]
    (m : Nat) (hm : 0 < m) (p : Nat → A) (u : A)
    (dual : ∀ x y : A, x < y ↔ ¬ y ≤ x)
    (inc : ∀ x y z w : A, x < y → z < w → x + z < y + w)
    (budget : massThrough p (m - 1) ≤ massThrough (fun _ => u) (m - 1)) :
    ∃ i < m, p i ≤ u := by
  apply Classical.byContradiction
  intro bad
  have above (i : Nat) (hi : i < m) : u < p i :=
    (dual _ _).mpr (fun h => bad ⟨i, hi, h⟩)
  have strict (j : Nat) (hj : j < m) :
      massThrough (fun _ => u) j < massThrough p j := by
    induction j with
    | zero => exact above 0 hj
    | succ j ih => exact inc _ _ _ _ (ih (by omega)) (above _ hj)
  exact (dual _ _).mp (strict (m - 1) (by omega)) budget

/-- A different zero-probe law for each truth can win everywhere. -/
theorem revealed_label_obstruction :
    (∀ i < 5, 5 * ([i] : List Nat).count i > [i].length) ∧
    ¬ ∃ draws : List Nat, ∀ i < 5, 5 * draws.count i > draws.length := by
  constructor
  · intro i _
    simp
  · rintro ⟨draws, win⟩
    obtain ⟨i, hi, h⟩ := passive_zero_probe_ceiling_one_over_m 5 (by decide) draws
    exact Nat.not_lt_of_ge h (win i hi)

/-! ## Rebuild ranks and programs after excision -/

def live (k : Nat) (puts denies : List Nat) :=
  (List.range k).filter fun i => puts.contains i && !(denies.contains i)

def program (ids : List Nat) : List Nat × Option (Tree Nat) :=
  (ids, if ids.isEmpty then none else some (median (clog2 ids.length) 0 ids.length))

theorem program_decodes (ids : List Nat) (i : Nat) (hi : i < ids.length) :
    ∃ T, (program ids).2 = some T ∧
      (program ids).1[T.run (fun q => cut q i)]? = ids[i]? ∧
      T.steps (fun q => cut q i) ≤ clog2 ids.length := by
  have ne : ids ≠ [] := by intro e; simp [e] at hi
  obtain ⟨run, cost⟩ := (median_solves _ _ (capacity_clog2 ids.length)).2 i (List.mem_range.mpr hi)
  refine ⟨median (clog2 ids.length) 0 ids.length, by simp [program, ne], ?_, cost⟩
  rw [run]
  rfl

theorem order_invariance (k : Nat) {p p' z z' : List Nat} (hp : p.Perm p') (hz : z.Perm z') :
    program (live k p z) = program (live k p' z') := by
  have eq : (fun i => p.contains i && !(z.contains i)) =
      (fun i => p'.contains i && !(z'.contains i)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [hp.mem_iff, hz.mem_iff]
  unfold live
  rw [eq]

theorem hot_eq_cold (k : Nat) (p z : List Nat) :
    let hot := (live k p []).filter (fun i => !(z.contains i))
    let cold := live k (p.filter (fun i => !(z.contains i))) []
    program hot = program cold ∧ program (live k p z) = program cold := by
  have eq : (fun i => p.contains i && !(z.contains i)) =
      (fun i => (p.filter (fun j => !(z.contains j))).contains i) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp
  have hot : (live k p []).filter (fun i => !(z.contains i)) = live k p z := by
    simp only [live, List.contains_nil, Bool.not_false, Bool.and_true, List.filter_filter]
    apply congrArg (fun f : Nat → Bool => (List.range k).filter f)
    funext i
    exact Bool.and_comm _ _
  have cold : live k (p.filter (fun i => !(z.contains i))) [] = live k p z := by
    simp only [live, List.contains_nil, Bool.not_false, Bool.and_true, eq]
  exact ⟨congrArg program (hot.trans cold.symm), congrArg program cold.symm⟩

theorem no_resurrection (k i : Nat) (p z more later : List Nat) (hi : i ∈ z) :
    i ∉ live k (p ++ later) (z ++ more) := by
  simp [live, hi]

theorem menu_order_invariance (t : W → Nat) (a : Q → W → Bool)
    (qs rs : List W → List Q) (perm : ∀ S, (qs S).Perm (rs S)) (d : Nat) (S : List W) :
    checkMenu t a qs d S = checkMenu t a rs d S := by
  have eq : listed qs = listed rs := by
    funext U q
    exact propext (perm U).mem_iff
  apply Bool.eq_iff_iff.mpr
  rw [checkMenu_spec, checkMenu_spec, eq]

/-! ## Realizers and obstructions -/

theorem nine_median_witness :
    Optimal id cut free (List.range 9) 4 ∧
    (median 4 0 9).steps (fun q => cut q 0) = 3 ∧
    (median 4 0 9).steps (fun q => cut q 8) = 4 ∧
    (median 4 0 9).run (fun q => cut q 8) = 8 := by
  exact ⟨(active_depth_eq_clog2_all_m 9).1, by decide⟩

/-- Two pairs and all singletons. No question cuts six labels into triples. -/
def pairs : Nat → Nat → Bool
  | 0, x => decide (x < 2)
  | 1, x => decide (2 ≤ x ∧ x < 4)
  | q + 2, x => indicator q x

def sixMenu (_ : List Nat) := List.range 8

theorem six_without_halves :
    Optimal id pairs (listed sixMenu) (List.range 6) 3 ∧
    ¬ HalvesEverySubset id pairs (listed sixMenu) (List.range 6) := by
  have cap : checkMenu id pairs sixMenu 3 (List.range 6) = true := by decide
  have small : (List.range 8).all (fun q =>
      decide (side id pairs (List.range 6) q true ≤ 2)) = true := by decide
  constructor
  · refine ⟨(checkMenu_spec _ _ _ _ _).mp cap, fun d h => ?_⟩
    have low := adaptive_lower _ _ _ _ _ h
    rw [ranks_width] at low
    exact low
  · intro halves
    obtain ⟨q, hq, good⟩ := halves (List.range 6) (fun _ h => h) (by rw [ranks_width]; decide)
    have right := of_decide_eq_true (List.all_eq_true.mp small q hq)
    have left := good false
    have cov := split_cover id pairs (List.range 6) q
    rw [ranks_width] at cov left
    omega

/-- World 5 and world 0 share a decision, on opposite sides of the first cut. -/
def aliasLabel (x : Nat) := if x = 5 then 0 else x
def aliasMenu (_ : List Nat) := [3, 1, 2, 4, 5]

theorem shared_decision_witness :
    width aliasLabel (List.range 6) = 5 ∧ overlap aliasLabel cut (List.range 6) 3 = 1 ∧
    Optimal aliasLabel cut (listed aliasMenu) (List.range 6) 3 := by
  have cap : checkMenu aliasLabel cut aliasMenu 3 (List.range 6) = true := by decide
  exact ⟨by decide, by decide, (checkMenu_spec _ _ _ _ _).mp cap,
    fun d h => adaptive_lower _ _ _ _ d h⟩

/-- A balanced root plus pairwise separation still need not provide the right continuations. -/
def rootOnly : Nat → Nat → Bool
  | 0, x => decide (x < 4)
  | q + 1, x => indicator q x

def eightMenu (_ : List Nat) := List.range 9

theorem balanced_root_obstruction :
    Split id rootOnly (List.range 8) 0 2 ∧
    (∀ x < 8, ∀ y < 8, x ≠ y →
      ∃ q ∈ eightMenu (List.range 8), rootOnly q x ≠ rootOnly q y) ∧
    ¬ Feasible id rootOnly (listed eightMenu) (List.range 8) 3 := by
  refine ⟨(split_iff _ _ _ _ _).mpr (by decide), ?_, ?_⟩
  · intro x hx y _ ne
    refine ⟨x + 1, List.mem_range.mpr (by omega), ?_⟩
    simp [rootOnly, indicator, Ne.symm ne]
  · rw [← checkMenu_spec]
    decide

theorem singleton_gap_obstruction :
    Optimal id indicator free (List.range 9) 8 ∧
    ¬ Bisecting id indicator free (clog2 9) (List.range 9) := by
  have opt := singleton_menu_forces_m_minus_1 9
  refine ⟨opt, fun bad => ?_⟩
  have low := opt.2 _ ((feasible_iff_bisecting _ _ _ _ _).mpr bad)
  exact (by decide : ¬ 9 - 1 ≤ clog2 9) low

theorem stale_rank_obstruction :
    live 7 [6, 0, 2, 5, 2] [0] = [2, 5, 6] ∧
    (live 7 [6, 0, 2, 5, 2] [])[1]? ≠ (live 7 [6, 0, 2, 5, 2] [0])[1]? := by decide

end V7M20

#print axioms V7M20.clog2_le_iff
#print axioms V7M20.capacity_clog2
#print axioms V7M20.steps_le_depth
#print axioms V7M20.mem_labels
#print axioms V7M20.labels_nodup
#print axioms V7M20.width_id
#print axioms V7M20.pure_iff
#print axioms V7M20.mem_cell
#print axioms V7M20.free_legal
#print axioms V7M20.pure_feasible
#print axioms V7M20.feasible_zero
#print axioms V7M20.fork_iff
#print axioms V7M20.feasible_succ
#print axioms V7M20.split_cover
#print axioms V7M20.decision_bound
#print axioms V7M20.adaptive_lower
#print axioms V7M20.split_accounting
#print axioms V7M20.split_iff
#print axioms V7M20.saturated_split
#print axioms V7M20.feasible_iff_bisecting
#print axioms V7M20.menu_attains_clog2_iff_bisecting
#print axioms V7M20.halving_suffices
#print axioms V7M20.checkMenu_spec
#print axioms V7M20.median_spec
#print axioms V7M20.median_solves
#print axioms V7M20.ranks_width
#print axioms V7M20.threshold_budget_iff
#print axioms V7M20.active_depth_eq_clog2_all_m
#print axioms V7M20.singleton_lower
#print axioms V7M20.scan_spec
#print axioms V7M20.singleton_menu_forces_m_minus_1
#print axioms V7M20.zero_probe_constant
#print axioms V7M20.passive_mass
#print axioms V7M20.at_most_average
#print axioms V7M20.passive_zero_probe_ceiling_one_over_m
#print axioms V7M20.uniform_passive_attains
#print axioms V7M20.passive_common_law_ceiling
#print axioms V7M20.revealed_label_obstruction
#print axioms V7M20.program_decodes
#print axioms V7M20.order_invariance
#print axioms V7M20.hot_eq_cold
#print axioms V7M20.no_resurrection
#print axioms V7M20.menu_order_invariance
#print axioms V7M20.nine_median_witness
#print axioms V7M20.six_without_halves
#print axioms V7M20.shared_decision_witness
#print axioms V7M20.balanced_root_obstruction
#print axioms V7M20.singleton_gap_obstruction
#print axioms V7M20.stale_rank_obstruction
