import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Exact wave width for a resolved occurrence graph

A vertex is a call site in one execution, even when several calls share a skill.
An active edge forbids co-location. A wave has unlimited capacity subject only to
these pairwise exclusions. Wave numbers are interchangeable, with no timing order.
The result is per snapshot. Costs of discovering conflicts and of changing an
allocation between snapshots are outside the model.
-/

set_option autoImplicit false

namespace Jubilee.V8.M16

open SimpleGraph Finset
noncomputable section

variable {V : Type*} (G : SimpleGraph V)

/-- A family of stable waves covering the calls. Even redundant coverage is allowed. -/
def Waves (c : ℕ) : Prop :=
  ∃ W : Fin c → Set V, (∀ v, ∃ i, v ∈ W i) ∧
    ∀ i, ∀ u ∈ W i, ∀ v ∈ W i, ¬ G.Adj u v

/-- Select one covering wave per call, or take the fibers of a coloring. -/
theorem waves_iff_colorable (c : ℕ) : Waves G c ↔ G.Colorable c := by
  constructor
  · rintro ⟨W, cover, stable⟩
    choose f hf using cover
    refine ⟨Coloring.mk f ?_⟩
    intro u v e same
    exact stable (f u) u (hf u) v (same.symm ▸ hf v) e
  · rintro ⟨f⟩
    exact ⟨fun i => {v | f v = i}, fun v => ⟨f v, rfl⟩,
      fun _ _ hu _ hv e => f.valid e (Eq.trans hu (Eq.symm hv))⟩

/-- Directed parent links and live hazards become undirected exclusions.
A DAG supplies these links after resolution. No acyclicity is needed here. -/
def conflicts (parent live : V → V → Prop) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (parent u v ∨ parent v u ∨ live u v ∨ live v u)
  symm := ⟨by
    rintro u v ⟨ne, h⟩
    exact ⟨ne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem conflicts_exact (parent live : V → V → Prop) {c : ℕ} (f : V → Fin c) :
    (∀ u v, (conflicts parent live).Adj u v → f u ≠ f v) ↔
    ∀ u v, u ≠ v → (parent u v ∨ parent v u ∨ live u v) → f u ≠ f v := by
  constructor
  · intro h u v ne he
    apply h u v
    exact ⟨ne, by tauto⟩
  · rintro h u v ⟨ne, e | e | e | e⟩
    · exact h u v ne (.inl e)
    · exact h u v ne (.inr (.inl e))
    · exact h u v ne (.inr (.inr e))
    · exact (h v u ne.symm (.inr (.inr e))).symm

variable [Fintype V]

/-- Natural-valued form of Mathlib's chromatic number. -/
abbrev chi := G.chromaticNumber.toNat

theorem cast_chi : (chi G : ℕ∞) = G.chromaticNumber :=
  ENat.natCast_toNat (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne

theorem waves_iff_chi_le (c : ℕ) : Waves G c ↔ chi G ≤ c := by
  rw [waves_iff_colorable, ← chromaticNumber_le_iff_colorable,
    ← ENat.natCast_le_natCast, cast_chi]

theorem waves_attained : Waves G (chi G) := (waves_iff_chi_le G _).2 le_rfl

theorem finite_wave_budget : ∃ c, Waves G c :=
  ⟨Fintype.card V, (waves_iff_colorable G _).2 G.colorable_of_fintype⟩

open scoped Classical in
def occurrenceWidth := Nat.find (finite_wave_budget G)

theorem occurrence_width_eq_chi : occurrenceWidth G = chi G := by
  classical
  exact le_antisymm (Nat.find_min' (finite_wave_budget G) (waves_attained G))
    ((waves_iff_chi_le G _).1 (Nat.find_spec (finite_wave_budget G)))

theorem optimal_budget_unique {c : ℕ} (hc : Waves G c)
    (minimal : ∀ k < c, ¬ Waves G k) : c = chi G := by
  exact le_antisymm (le_of_not_gt fun h => minimal _ h (waves_attained G))
    ((waves_iff_chi_le G c).1 hc)

theorem under_chi_forces_collision {c : ℕ} (h : c < chi G) (f : V → Fin c) :
    ∃ u v, G.Adj u v ∧ f u = f v := by
  by_contra! sep
  exact h.not_ge ((waves_iff_chi_le G c).1 ((waves_iff_colorable G c).2
    ⟨Coloring.mk f (fun {u v} e => sep u v e)⟩))

theorem optimal_uses_all (f : G.Coloring (Fin (chi G))) : Function.Surjective f :=
  (chromaticNumber_eq_iff_forall_surjective G.colorable_chromaticNumber_of_fintype).1
    (cast_chi G).symm f

theorem clique_le_chi : G.cliqueNum ≤ chi G := by
  rw [← ENat.natCast_le_natCast, cast_chi]
  exact G.cliqueNum_le_chromaticNumber

theorem full_conflict_iff : occurrenceWidth G = Fintype.card V ↔ G = ⊤ := by
  rw [occurrence_width_eq_chi, ← ENat.natCast_inj, cast_chi, chromaticNumber_eq_card_iff]

theorem width_mono {H : SimpleGraph V} (sub : G ≤ H) :
    occurrenceWidth G ≤ occurrenceWidth H := by
  rw [occurrence_width_eq_chi, occurrence_width_eq_chi, ← ENat.natCast_le_natCast,
    cast_chi, cast_chi]
  exact chromaticNumber_mono H sub

theorem width_relabel {W : Type*} [Fintype W] {H : SimpleGraph W} (e : G ≃g H) :
    occurrenceWidth G = occurrenceWidth H := by
  rw [occurrence_width_eq_chi, occurrence_width_eq_chi, chi, chi, SimpleGraph.chromaticNumber_congr e]

theorem all_collide_iff (c : ℕ) :
    (∀ f : V → Fin c, ∃ u v, G.Adj u v ∧ f u = f v) ↔ c < chi G := by
  refine ⟨?_, under_chi_forces_collision G⟩
  intro allBad
  by_contra! enough
  obtain ⟨f⟩ := (waves_iff_colorable G c).1 ((waves_iff_chi_le G c).2 enough)
  obtain ⟨u, v, e, same⟩ := allBad f
  exact f.valid e same

/-! ## First fit in reverse elimination order

The clock increases in *coloring* order. Thus earlier adjacent vertices are
exactly the later neighbors in the elimination order. Only comparisons matter.
-/

theorem missing_exists (s : Finset ℕ) : ∃ n, n ∉ s := by
  exact ⟨s.sup id + 1, fun h =>
    (Nat.not_succ_le_self _) (le_sup (f := id) h)⟩

def firstFree (s : Finset ℕ) := Nat.find (missing_exists s)

theorem firstFree_fresh (s : Finset ℕ) : firstFree s ∉ s :=
  Nat.find_spec (missing_exists s)

theorem firstFree_le_card (s : Finset ℕ) : firstFree s ≤ s.card := by
  have sub : range (firstFree s) ⊆ s := by
    intro i hi
    exact not_not.mp (Nat.find_min (missing_exists s) (mem_range.mp hi))
  simpa only [card_range] using card_le_card sub

variable (r : V → ℕ)

open scoped Classical in
def earlier (v : V) : Finset V := univ.filter fun u => r u < r v ∧ G.Adj v u

theorem mem_earlier {v u : V} : u ∈ earlier G r v ↔ r u < r v ∧ G.Adj v u := by
  classical
  simp [earlier]

/-- A checkable PEO certificate. Reading the clock backwards eliminates vertices. -/
def PEO : Prop :=
  Function.Injective r ∧ ∀ v a b, r a < r v → r b < r v →
    G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b

/-- Synchronous evaluation of the acyclic first-fit recurrence with finite fuel. -/
def paint : ℕ → V → ℕ
  | 0, _ => 0
  | k + 1, v => firstFree ((earlier G r v).image (paint k))

def greedy (v : V) := paint G r (r v + 1) v

theorem paint_stable (k l : ℕ) (v : V) (hk : r v < k) (hl : r v < l) :
    paint G r k v = paint G r l v := by
  induction k generalizing l v with
  | zero => omega
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [paint, paint]
      apply congrArg firstFree
      apply Finset.image_congr
      intro u hu
      have lt := ((mem_earlier G r).mp hu).1
      exact ih l u (by omega) (by omega)

theorem greedy_equation (v : V) :
    greedy G r v = firstFree ((earlier G r v).image (greedy G r)) := by
  rw [greedy, paint]
  apply congrArg firstFree
  apply Finset.image_congr
  intro u hu
  exact paint_stable G r (r v) (r u + 1) u ((mem_earlier G r).mp hu).1 (by omega)

/-- The least unused label is forced at each step, even on a non-PEO order. -/
theorem greedy_unique (f : V → ℕ)
    (rule : ∀ v, f v = firstFree ((earlier G r v).image f)) : f = greedy G r := by
  funext v
  suffices ∀ k, ∀ w, r w < k → f w = greedy G r w from this (r v + 1) v (by omega)
  intro k
  induction k with
  | zero => intro w hw; omega
  | succ k ih =>
    intro w hw
    rw [rule w, greedy_equation]
    apply congrArg firstFree
    apply Finset.image_congr
    intro u hu
    have lt := ((mem_earlier G r).mp hu).1
    exact ih u (by omega)

theorem greedy_proper (inj : Function.Injective r) {u v : V} (e : G.Adj u v) :
    greedy G r u ≠ greedy G r v := by
  have sep (a b : V) (lt : r a < r b) (edge : G.Adj b a) :
      greedy G r a ≠ greedy G r b := by
    intro same
    have hit := mem_image_of_mem (greedy G r) ((mem_earlier G r).2 ⟨lt, edge⟩)
    rw [same, greedy_equation G r b] at hit
    exact firstFree_fresh _ hit
  rcases lt_or_gt_of_ne (inj.ne e.ne) with h | h
  · exact sep u v h e.symm
  · exact (sep v u h e).symm

/-- Physical palette size, including any gaps. The empty maximum is zero. -/
def greedyWidth := univ.sup fun v => greedy G r v + 1

theorem chi_le_greedy (inj : Function.Injective r) : chi G ≤ greedyWidth G r := by
  apply (waves_iff_chi_le G _).1
  apply (waves_iff_colorable G _).2
  apply (colorable_iff_exists_bdd_nat_coloring _).2
  refine ⟨Coloring.mk (greedy G r) (fun {_ _} => greedy_proper G r inj), ?_⟩
  intro v
  exact le_sup (f := fun w => greedy G r w + 1) (mem_univ v)

def pivotWidth := univ.sup fun v => (earlier G r v).card + 1

theorem greedy_le_pivot : greedyWidth G r ≤ pivotWidth G r := by
  apply Finset.sup_le
  intro v hv
  apply le_trans _ (le_sup (f := fun u => (earlier G r u).card + 1) hv)
  apply Nat.add_le_add_right
  rw [greedy_equation]
  exact (firstFree_le_card _).trans card_image_le

open scoped Classical in
theorem peo_pivot_clique (h : PEO G r) (v : V) :
    G.IsClique (↑(insert v (earlier G r v)) : Set V) := by
  classical
  rw [coe_insert, isClique_insert]
  constructor
  · intro a ha b hb ne
    obtain ⟨ha', ea⟩ := (mem_earlier G r).1 ha
    obtain ⟨hb', eb⟩ := (mem_earlier G r).1 hb
    exact h.2 v a b ha' hb' ea eb ne
  · exact fun _ hb _ => ((mem_earlier G r).1 hb).2

theorem peo_pivot_bound (h : PEO G r) : pivotWidth G r ≤ G.cliqueNum := by
  classical
  apply Finset.sup_le
  intro v _
  have nv : v ∉ earlier G r v := fun hv => (lt_irrefl _) ((mem_earlier G r).1 hv).1
  have bound := (peo_pivot_clique G r h v).card_le_cliqueNum
  rw [card_insert_of_notMem nv] at bound
  exact bound

theorem peo_greedy_exact (h : PEO G r) :
    greedyWidth G r = pivotWidth G r ∧ pivotWidth G r = G.cliqueNum ∧
      G.cliqueNum = chi G := by
  have a := chi_le_greedy G r h.1
  have b := greedy_le_pivot G r
  have c := peo_pivot_bound G r h
  have d := clique_le_chi G
  omega

/-- A nonempty plan supplies an actual tight pivot, including singleton plans. -/
theorem peo_tight_pivot [Nonempty V] (h : PEO G r) :
    ∃ v, (earlier G r v).card + 1 = chi G := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup univ
    (show (univ : Finset V).Nonempty from univ_nonempty)
    (fun u => (earlier G r u).card + 1)
  obtain ⟨_, b, c⟩ := peo_greedy_exact G r h
  exact ⟨v, hv.symm.trans (b.trans c)⟩

/-! ## The hereditary simplicial-vertex criterion for chordal plans

A certificate can also be obtained by repeatedly choosing a simplicial vertex.
This characterization uses induced subplans directly, without a cycle search.
-/

def SimplicialOn (s : Finset V) (v : V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b

def HereditarySimplicial : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, SimplicialOn G s v

omit [Fintype V] in
theorem peo_hereditary (h : PEO G r) : HereditarySimplicial G := by
  intro s hs
  obtain ⟨v, hv, mx⟩ := exists_max_image s r hs
  refine ⟨v, hv, ?_⟩
  intro a ha b hb ea eb ne
  exact h.2 v a b (lt_of_le_of_ne (mx a ha) (h.1.ne ea.ne.symm))
    (lt_of_le_of_ne (mx b hb) (h.1.ne eb.ne.symm)) ea eb ne

omit [Fintype V] in
/-- Number the pivot last in coloring order. Later recursive choices have
strictly smaller clocks, so the construction has no ties. -/
theorem build_order (h : HereditarySimplicial G) (s : Finset V) :
    ∃ t : V → ℕ, (∀ v ∈ s, t v < s.card) ∧ Set.InjOn t ↑s ∧
      ∀ v ∈ s, ∀ a ∈ s, ∀ b ∈ s, t a < t v → t b < t v →
        G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with empty | ne
    · subst s
      exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    obtain ⟨x, hx, sx⟩ := h s ne
    obtain ⟨t, bd, inj, good⟩ := ih (s.erase x) (erase_ssubset hx)
    let f (v : V) := if v = x then (s.erase x).card else t v
    have smaller := card_lt_card (erase_ssubset hx)
    have below (v : V) (hv : v ∈ s) (n : v ≠ x) : t v < (s.erase x).card :=
      bd v (mem_erase.mpr ⟨n, hv⟩)
    have upper (v : V) (hv : v ∈ s) : f v ≤ (s.erase x).card := by
      unfold f
      split
      · exact le_rfl
      · exact (below v hv ‹_›).le
    refine ⟨f, fun v hv => (upper v hv).trans_lt smaller, ?_, ?_⟩
    · intro a ha b hb e
      by_cases ax : a = x
      · by_cases bx : b = x
        · exact ax.trans bx.symm
        · simp only [f, ite_eq_left ax, ite_eq_right bx] at e
          exact ((below b hb bx).ne e.symm).elim
      · by_cases bx : b = x
        · simp only [f, ite_eq_right ax, ite_eq_left bx] at e
          exact ((below a ha ax).ne e).elim
        · simp only [f, ite_eq_right ax, ite_eq_right bx] at e
          exact inj (mem_erase.mpr ⟨ax, ha⟩) (mem_erase.mpr ⟨bx, hb⟩) e
    · intro v hv a ha b hb av bv ea eb ab
      by_cases vx : v = x
      · subst v
        exact sx a ha b hb ea eb ab
      have fx : f x = (s.erase x).card := ite_eq_left rfl
      have ax : a ≠ x := fun z => (av.trans_le (upper v hv)).ne ((congrArg f z).trans fx)
      have bx : b ≠ x := fun z => (bv.trans_le (upper v hv)).ne ((congrArg f z).trans fx)
      simp only [f, ite_eq_right vx, ite_eq_right ax, ite_eq_right bx] at av bv
      exact good v (mem_erase.mpr ⟨vx, hv⟩) a (mem_erase.mpr ⟨ax, ha⟩)
        b (mem_erase.mpr ⟨bx, hb⟩) av bv ea eb ab

theorem chordal_peo_iff : HereditarySimplicial G ↔ ∃ t, PEO G t := by
  constructor
  · intro h
    obtain ⟨t, _, inj, good⟩ := build_order G h univ
    exact ⟨t, fun {_ _} => inj (mem_univ _) (mem_univ _),
      fun v a b => good v (mem_univ _) a (mem_univ _) b (mem_univ _)⟩
  · rintro ⟨t, p⟩
    exact peo_hereditary G t p

theorem chordal_greedy_exact (h : HereditarySimplicial G) :
    ∃ t, PEO G t ∧ greedyWidth G t = G.cliqueNum ∧ G.cliqueNum = chi G := by
  obtain ⟨t, p⟩ := (chordal_peo_iff G).1 h
  obtain ⟨a, b, c⟩ := peo_greedy_exact G t p
  exact ⟨t, p, a.trans b, c⟩

omit [Fintype V] in
/-- Reusing the order after removing occurrences requires induced conflicts. -/
theorem peo_induced (p : PEO G r) (s : Set V) :
    PEO (G.induce s) (fun v => r v.val) := by
  refine ⟨p.1.comp Subtype.val_injective, ?_⟩
  intro v a b ha hb ea eb ne
  exact p.2 v.val a.val b.val ha hb ea eb (fun e => ne (Subtype.ext e))

/-! ## One contiguous lifetime per occurrence

The caller must verify the entire graph, including parent hazards, against
the half-open ranges. An endpoint tie frees the old slot before reuse.
-/

variable (lo hi : V → ℕ)

def IntervalPlan : Prop :=
  (∀ v, lo v < hi v) ∧
  ∀ u v, G.Adj u v ↔ u ≠ v ∧ lo u < hi v ∧ lo v < hi u

def StartOrder : Prop :=
  Function.Injective r ∧ ∀ u v, r u < r v → lo u ≤ lo v

/-- Use any injective enumeration for deterministic ties. -/
theorem start_order_exists : ∃ t : V → ℕ, StartOrder t lo := by
  let idV := Fintype.equivFin V
  let t (v : V) := lo v * Fintype.card V + (idV v).val
  have lt (u v : V) (h : lo u < lo v) : t u < t v := by
    have a := Nat.mul_le_mul_right (Fintype.card V) (show lo u + 1 ≤ lo v from h)
    rw [Nat.add_mul, Nat.one_mul] at a
    exact lt_of_lt_of_le (Nat.add_lt_add_left (idV u).isLt _)
      (a.trans (Nat.le_add_right _ _))
  refine ⟨t, ?_, fun u v h => le_of_not_gt fun hl => (lt v u hl).not_ge h.le⟩
  intro u v e
  have eq : lo u = lo v := le_antisymm (le_of_not_gt fun h => (lt v u h).ne e.symm)
    (le_of_not_gt fun h => (lt u v h).ne e)
  unfold t at e
  rw [eq] at e
  exact idV.injective (Fin.ext (Nat.add_left_cancel e))

def active (t : ℕ) := univ.filter fun v => lo v ≤ t ∧ t < hi v

def peak := univ.sup fun v => (active lo hi (lo v)).card

theorem active_clique (h : IntervalPlan G lo hi) (t : ℕ) :
    G.IsClique (↑(active lo hi t) : Set V) := by
  intro u hu v hv ne
  obtain ⟨_, hu₁, hu₂⟩ := mem_filter.mp hu
  obtain ⟨_, hv₁, hv₂⟩ := mem_filter.mp hv
  exact (h.2 u v).2 ⟨ne, hu₁.trans_lt hv₂, hv₁.trans_lt hu₂⟩

theorem earlier_active (h : IntervalPlan G lo hi) (order : StartOrder r lo) (v : V) :
    earlier G r v ⊆ active lo hi (lo v) := by
  intro u hu
  obtain ⟨lt, e⟩ := (mem_earlier G r).1 hu
  exact mem_filter.mpr ⟨mem_univ _, order.2 u v lt, ((h.2 v u).1 e).2.1⟩

theorem interval_peo (h : IntervalPlan G lo hi) (order : StartOrder r lo) : PEO G r := by
  refine ⟨order.1, ?_⟩
  intro v a b ha hb ea eb ne
  have sub := earlier_active G r lo hi h order v
  exact active_clique G lo hi h (lo v)
    (sub ((mem_earlier G r).2 ⟨ha, ea⟩)) (sub ((mem_earlier G r).2 ⟨hb, eb⟩)) ne

theorem interval_pivot_le_peak (h : IntervalPlan G lo hi) (order : StartOrder r lo) :
    pivotWidth G r ≤ peak lo hi := by
  classical
  apply Finset.sup_le
  intro v hv
  have nv : v ∉ earlier G r v := fun hv' => (lt_irrefl _) ((mem_earlier G r).1 hv').1
  have sub : insert v (earlier G r v) ⊆ active lo hi (lo v) :=
    insert_subset (mem_filter.mpr ⟨hv, le_rfl, h.1 v⟩) (earlier_active G r lo hi h order v)
  rw [← card_insert_of_notMem nv]
  exact (card_le_card sub).trans (le_sup (f := fun w => (active lo hi (lo w)).card) hv)

theorem interval_greedy_eq_clique_eq_chi (h : IntervalPlan G lo hi)
    (order : StartOrder r lo) :
    greedyWidth G r = peak lo hi ∧ peak lo hi = G.cliqueNum ∧ G.cliqueNum = chi G := by
  have a := interval_pivot_le_peak G r lo hi h order
  have b : peak lo hi ≤ G.cliqueNum :=
    Finset.sup_le fun v _ => (active_clique G lo hi h (lo v)).card_le_cliqueNum
  obtain ⟨c, d, e⟩ := peo_greedy_exact G r (interval_peo G r lo hi h order)
  omega

theorem interval_peak_exact (h : IntervalPlan G lo hi) :
    peak lo hi = chi G ∧ ∀ t, (active lo hi t).card ≤ peak lo hi := by
  obtain ⟨t, ht⟩ := start_order_exists lo
  obtain ⟨_, a, b⟩ := interval_greedy_eq_clique_eq_chi G t lo hi h ht
  exact ⟨a.trans b, fun k => a.symm ▸ (active_clique G lo hi h k).card_le_cliqueNum⟩

/-- Either a verified reverse PEO or verified lifetimes and a start order suffice. -/
theorem peo_and_interval_greedy_exact
    (cert : PEO G r ∨ ∃ l h : V → ℕ, IntervalPlan G l h ∧ StartOrder r l) :
    (∀ u v, G.Adj u v → greedy G r u ≠ greedy G r v) ∧
      greedyWidth G r = G.cliqueNum ∧ G.cliqueNum = chi G ∧ chi G = occurrenceWidth G := by
  have ok : PEO G r := by
    rcases cert with p | ⟨l, h, i, o⟩
    · exact p
    · exact interval_peo G r l h i o
  obtain ⟨a, b, c⟩ := peo_greedy_exact G r ok
  exact ⟨fun _ _ => greedy_proper G r ok.1, a.trans b, c, (occurrence_width_eq_chi G).symm⟩

/-! ## Finite traces and sharpness -/

/-- A local trace checker for supplied colors. Every skipped label must have
an earlier adjacent owner, and the chosen label must be available. -/
def FirstFit (f : V → ℕ) : Prop :=
  ∀ v, (∀ u, r u < r v → G.Adj v u → f u ≠ f v) ∧
    ∀ i < f v, ∃ u, r u < r v ∧ G.Adj v u ∧ f u = i

theorem firstFit_iff (f : V → ℕ) : FirstFit G r f ↔ f = greedy G r := by
  constructor
  · intro h
    apply greedy_unique
    intro v
    apply le_antisymm
    · by_contra! lt
      obtain ⟨u, a, b, e⟩ := (h v).2 _ lt
      exact firstFree_fresh _ (mem_image.mpr ⟨u, (mem_earlier G r).2 ⟨a, b⟩, e⟩)
    · apply Nat.find_min' (missing_exists _)
      intro hit
      obtain ⟨u, hu, e⟩ := mem_image.mp hit
      obtain ⟨a, b⟩ := (mem_earlier G r).1 hu
      exact (h v).1 u a b e
  · rintro rfl v
    constructor
    · intro u lt e same
      have hit := mem_image_of_mem (greedy G r) ((mem_earlier G r).2 ⟨lt, e⟩)
      rw [same, greedy_equation G r v] at hit
      exact firstFree_fresh _ hit
    · intro i lt
      rw [greedy_equation] at lt
      have hit := not_not.mp (Nat.find_min (missing_exists _) lt)
      obtain ⟨u, hu, he⟩ := mem_image.mp hit
      obtain ⟨a, b⟩ := (mem_earlier G r).1 hu
      exact ⟨u, a, b, he⟩

abbrev C5 := cycleGraph 5

theorem c5_triangle_free : C5.CliqueFree 3 := by
  have no : ∀ a b c, ¬ (C5.Adj a b ∧ C5.Adj a c ∧ C5.Adj b c) := by decide
  intro s h
  obtain ⟨a, b, c, ab, ac, bc, _⟩ := is3Clique_iff.mp h
  exact no a b c ⟨ab, ac, bc⟩

theorem c5_clique_two : C5.cliqueNum = 2 := by
  have edge : C5.IsClique (↑({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by
    rw [coe_insert, coe_singleton, isClique_pair]
    exact fun _ => by decide
  have lo' := edge.card_le_cliqueNum
  have two : ({0, 1} : Finset (Fin 5)).card = 2 := by decide
  rw [two] at lo'
  refine le_antisymm ?_ lo'
  by_contra! h
  obtain ⟨s, hs⟩ := C5.exists_isNClique_cliqueNum
  exact c5_triangle_free.mono (show 3 ≤ C5.cliqueNum from h) s hs

theorem c5_triangle_free_chi3_countermodel :
    C5.CliqueFree 3 ∧ C5.cliqueNum = 2 ∧ chi C5 = 3 ∧
      (∀ f : Fin 5 → Fin 2, ∃ u v, C5.Adj u v ∧ f u = f v) ∧
      ¬ ∃ t, PEO C5 t := by
  have three : chi C5 = 3 := by
    unfold chi C5
    rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) ⟨2, rfl⟩]
    rfl
  refine ⟨c5_triangle_free, c5_clique_two, three,
    fun f => under_chi_forces_collision C5 (by omega) f, ?_⟩
  rintro ⟨t, ht⟩
  have e := (peo_greedy_exact C5 t ht).2.2
  have two := c5_clique_two
  omega

/-- Half-open integer lifetimes. -/
def intervalGraph (start stop : V → ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ start u < stop v ∧ start v < stop u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def chain4 := intervalGraph (V := Fin 4) Fin.val (fun i => i.val + 2)

theorem chain4_realized :
    IntervalPlan chain4 Fin.val (fun i => i.val + 2) ∧
    greedy chain4 Fin.val = (fun i => i.val % 2) ∧
    greedyWidth chain4 Fin.val = 2 ∧ chi chain4 = 2 := by
  have ip : IntervalPlan chain4 Fin.val (fun i => i.val + 2) :=
    ⟨fun i => by dsimp; omega, fun _ _ => Iff.rfl⟩
  have ord : StartOrder (V := Fin 4) Fin.val Fin.val :=
    ⟨Fin.val_injective, fun _ _ h => le_of_lt h⟩
  have tr : FirstFit chain4 Fin.val (fun i => i.val % 2) := by
    unfold FirstFit chain4 intervalGraph
    decide
  have g := ((firstFit_iff _ _ _).mp tr).symm
  have w : greedyWidth chain4 Fin.val = 2 := by
    rw [greedyWidth, g]
    decide
  obtain ⟨a, b, c⟩ := interval_greedy_eq_clique_eq_chi _ _ _ _ ip ord
  exact ⟨ip, g, w, (a.trans (b.trans c)).symm.trans w⟩

/-- Three core vertices form a triangle. Each extra vertex sees two of them. -/
def sun6 : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨
    (u.val < 3 ∧ 3 ≤ v.val ∧ u.val ≠ v.val % 3) ∨
    (v.val < 3 ∧ 3 ≤ u.val ∧ v.val ≠ u.val % 3))
  symm := ⟨by
    rintro u v ⟨ne, e⟩
    exact ⟨ne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem sun6_realized :
    PEO sun6 Fin.val ∧ greedy sun6 Fin.val = (fun i => i.val % 3) ∧
    sun6.cliqueNum = 3 ∧ chi sun6 = 3 := by
  have p : PEO sun6 Fin.val := by
    refine ⟨Fin.val_injective, ?_⟩
    unfold sun6
    decide
  have tr : FirstFit sun6 Fin.val (fun i => i.val % 3) := by
    unfold FirstFit sun6
    decide
  have g := ((firstFit_iff _ _ _).mp tr).symm
  have w : greedyWidth sun6 Fin.val = 3 := by
    rw [greedyWidth, g]
    decide
  obtain ⟨a, b, c⟩ := peo_greedy_exact _ _ p
  exact ⟨p, g, (a.trans b).symm.trans w, (a.trans (b.trans c)).symm.trans w⟩

/-- Processing the two ends of a path first can waste a slot. -/
def badClock (v : Fin 4) : ℕ :=
  if v.val = 0 then 0 else if v.val = 3 then 1 else v.val + 1

theorem wrong_order_obstruction :
    Function.Injective badClock ∧ ¬ PEO chain4 badClock ∧
    greedyWidth chain4 badClock = 3 ∧ chi chain4 = 2 := by
  have inj : Function.Injective badClock := by unfold Function.Injective badClock; decide
  have tr : FirstFit chain4 badClock (fun i => i.val % 3) := by
    unfold FirstFit chain4 intervalGraph badClock
    decide
  have w : greedyWidth chain4 badClock = 3 := by
    rw [greedyWidth, ← (firstFit_iff _ _ _).mp tr]
    decide
  have two := chain4_realized.2.2.2
  refine ⟨inj, ?_, w, two⟩
  intro p
  obtain ⟨a, b, c⟩ := peo_greedy_exact _ _ p
  omega

/-- Strict precedence is a different constraint from reusable scratch slots. -/
theorem strict_rounds_obstruction :
    chi chain4 = 2 ∧
    (∀ c, (∃ t : Fin 4 → Fin c, t 0 < t 1 ∧ t 1 < t 2 ∧ t 2 < t 3) ↔ 4 ≤ c) := by
  refine ⟨chain4_realized.2.2.2, ?_⟩
  intro c
  constructor
  · rintro ⟨t, a, b, d⟩
    omega
  · intro h
    exact ⟨fun i => ⟨i.val, i.isLt.trans_le h⟩, ⟨Nat.zero_lt_succ _, Nat.lt_succ_self _, Nat.lt_succ_self _⟩⟩

end
end Jubilee.V8.M16

#print axioms Jubilee.V8.M16.waves_iff_colorable
#print axioms Jubilee.V8.M16.conflicts_exact
#print axioms Jubilee.V8.M16.cast_chi
#print axioms Jubilee.V8.M16.waves_iff_chi_le
#print axioms Jubilee.V8.M16.waves_attained
#print axioms Jubilee.V8.M16.finite_wave_budget
#print axioms Jubilee.V8.M16.occurrence_width_eq_chi
#print axioms Jubilee.V8.M16.optimal_budget_unique
#print axioms Jubilee.V8.M16.under_chi_forces_collision
#print axioms Jubilee.V8.M16.optimal_uses_all
#print axioms Jubilee.V8.M16.clique_le_chi
#print axioms Jubilee.V8.M16.full_conflict_iff
#print axioms Jubilee.V8.M16.width_mono
#print axioms Jubilee.V8.M16.width_relabel
#print axioms Jubilee.V8.M16.all_collide_iff
#print axioms Jubilee.V8.M16.missing_exists
#print axioms Jubilee.V8.M16.firstFree_fresh
#print axioms Jubilee.V8.M16.firstFree_le_card
#print axioms Jubilee.V8.M16.mem_earlier
#print axioms Jubilee.V8.M16.paint_stable
#print axioms Jubilee.V8.M16.greedy_equation
#print axioms Jubilee.V8.M16.greedy_unique
#print axioms Jubilee.V8.M16.greedy_proper
#print axioms Jubilee.V8.M16.chi_le_greedy
#print axioms Jubilee.V8.M16.greedy_le_pivot
#print axioms Jubilee.V8.M16.peo_pivot_clique
#print axioms Jubilee.V8.M16.peo_pivot_bound
#print axioms Jubilee.V8.M16.peo_greedy_exact
#print axioms Jubilee.V8.M16.peo_tight_pivot
#print axioms Jubilee.V8.M16.peo_hereditary
#print axioms Jubilee.V8.M16.build_order
#print axioms Jubilee.V8.M16.chordal_peo_iff
#print axioms Jubilee.V8.M16.chordal_greedy_exact
#print axioms Jubilee.V8.M16.peo_induced
#print axioms Jubilee.V8.M16.start_order_exists
#print axioms Jubilee.V8.M16.active_clique
#print axioms Jubilee.V8.M16.earlier_active
#print axioms Jubilee.V8.M16.interval_peo
#print axioms Jubilee.V8.M16.interval_pivot_le_peak
#print axioms Jubilee.V8.M16.interval_greedy_eq_clique_eq_chi
#print axioms Jubilee.V8.M16.interval_peak_exact
#print axioms Jubilee.V8.M16.peo_and_interval_greedy_exact
#print axioms Jubilee.V8.M16.firstFit_iff
#print axioms Jubilee.V8.M16.c5_triangle_free
#print axioms Jubilee.V8.M16.c5_clique_two
#print axioms Jubilee.V8.M16.c5_triangle_free_chi3_countermodel
#print axioms Jubilee.V8.M16.chain4_realized
#print axioms Jubilee.V8.M16.sun6_realized
#print axioms Jubilee.V8.M16.wrong_order_obstruction
#print axioms Jubilee.V8.M16.strict_rounds_obstruction
