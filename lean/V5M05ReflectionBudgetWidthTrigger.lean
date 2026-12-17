import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# V5-M05 — Exact reflection-budget rank law `min(d, r, a+m)` and multi-layer width trigger

Jubilee AI v5.0, Stage-2 miner V5-M05 (Pillar 1). Lean 4.36.0 + Mathlib.

Conventions. `E` is a finite-dimensional real inner-product space, `W : E →ₗ F` a frozen linear
layer, `S ≤ E` the contrast subspace (`d = finrank S`), `r = finrank (range W)`. A robe word is a
list of normals; `hh v` is the Householder reflection in `(ℝ ∙ v)ᗮ` (the zero normal is the
identity) and in `word l` the LAST list element acts first. `rk W S l` is the restricted rank of
`W ∘ word l` on `S`. A budget-`m` robe prepends at most `m` reflections to a base word `l0`, whose
restricted rank is `a = rk W S l0` (take `l0 = []` for the unrobed layer).

Main results (all new relative to v1.0–v4.0 and the Stage-1 seeds):
* `rk_cons_le` — one reflection raises restricted rank by at most one (rank-one update).
* `rk_step` — frame-free constructive step: if `rk < min(d, r)` a single rational-style normal
  `v = y + t•x` (lost direction `x`, visible witness `y`, `⟪v,x⟫ = 1`) raises rank by exactly one.
* `reflection_budget_rank_law` — Theorem B: `max_{|R| ≤ m} rk = min(d, r, a+m)`, both halves.
* `min_reflections_exact` — the optimum `min(d,r)` is reachable with `m` reflections iff
  `min(d,r) ≤ a + m`; i.e. the fewest reflections is exactly `min(d,r) - a`.
* `budget_width_law` — with `m` reflections, `k` linear side lanes suffice iff
  `d - min(d, r, a+m) ≤ k`, i.e. `Δ*(m) = max(0, d-r, d-a-m)`; `budget_width_law_max` states the
  max form; `width_saturates` gives `Δ_min = max(0, d-r)` once `m ≥ min(d,r) - a`;
  `short_budget_costs_width` is the sharpness statement.
* `stage_sufficient` / `stage_bottleneck` — one frozen layer with a robe of at most `dim S`
  reflections and a new-neuron update `N` of rank at most `Δ`: injective on `T` iff
  `dim T ≤ rk W + Δ` and `dim T ≤ dim Y`.
* `multilayer_width_trigger` — `L` frozen linear layers with interleaved robes and new-neuron
  updates: injective on `S` iff for every layer `dim S ≤ rk W_l + Δ_l` and `dim S ≤ dim E_{l+1}`.
* Witnesses: `witness_budget_strict` (`ℝ⁴`, `d = r = 2`, `a = 0`: one reflection gives rank 1 and
  needs one lane, two reflections give rank 2 and need none) and `witness_two_layer` (a rank-1
  bottleneck layer needs exactly one new neuron; zero new neurons is infeasible).
-/

set_option autoImplicit false
noncomputable section

namespace JubileeV5.M05

open Module LinearMap Submodule
open scoped InnerProductSpace

/-! ## Part 0. Side-lane bookkeeping -/

section Lanes
variable {V G : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup G] [Module ℝ G]

omit [FiniteDimensional ℝ V] in
/-- Injective stacked observation forces at least `dim ker A` lanes. -/
theorem lanes_needed {n : ℕ} (A : V →ₗ[ℝ] G) (Q : V →ₗ[ℝ] (Fin n → ℝ))
    (h : Function.Injective (A.prod Q)) : finrank ℝ A.ker ≤ n := by
  have hi : Function.Injective (Q ∘ₗ A.ker.subtype) := by
    intro x y hxy
    apply Subtype.ext
    apply h
    exact Prod.ext ((mem_ker.mp x.2).trans (mem_ker.mp y.2).symm) hxy
  have := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_fin_fun] at this

/-- Exactly `dim ker A` lanes suffice (coordinates of a kernel projection). -/
theorem lanes_suffice (A : V →ₗ[ℝ] G) :
    ∃ Q : V →ₗ[ℝ] (Fin (finrank ℝ A.ker) → ℝ), Function.Injective (A.prod Q) := by
  obtain ⟨C, hC⟩ := A.ker.exists_isCompl
  let e := (Module.finBasis ℝ A.ker).equivFun
  refine ⟨e.toLinearMap ∘ₗ A.ker.projectionOnto C hC, ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h1 : A x = 0 := congrArg Prod.fst hx
  have h2 : e (A.ker.projectionOnto C hC x) = 0 := congrArg Prod.snd hx
  have h3 : A.ker.projectionOnto C hC ((⟨x, h1⟩ : A.ker) : V) = ⟨x, h1⟩ :=
    Submodule.projectionOnto_apply_left hC _
  rw [e.map_eq_zero_iff] at h2
  have h4 : (⟨x, h1⟩ : A.ker) = 0 := h3.symm.trans h2
  exact congrArg Subtype.val h4
end Lanes

/-! ## Part 1. Householder words and the restricted rank of a cut -/

section Robes
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- One Householder reflection; the zero normal is the identity. -/
def hh (v : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ v)ᗮ.reflection

/-- A robe word; the last list element acts first. -/
def word (l : List E) : E ≃ₗᵢ[ℝ] E := (l.map hh).prod

omit [FiniteDimensional ℝ E] in
theorem word_cons_apply (v : E) (l : List E) (x : E) : word (v :: l) x = hh v (word l x) := by
  simp only [word, List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul,
    Function.comp_apply]

omit [FiniteDimensional ℝ E] in
/-- Closed form of a reflection: a rank-one update along the normal. -/
theorem hh_formula (v z : E) : hh v z = z - (2 * (⟪v, z⟫_ℝ / ⟪v, v⟫_ℝ)) • v := by
  set c : ℝ := ⟪v, z⟫_ℝ / ⟪v, v⟫_ℝ with hc
  have hw : z - c • v ∈ (ℝ ∙ v)ᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right]
    by_cases hv : v = 0
    · simp [hv]
    · rw [hc, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hv), sub_self]
  have hsplit : hh v z = hh v (z - c • v) + c • hh v v := by
    rw [← map_smul, ← map_add, sub_add_cancel]
  rw [hsplit]
  change (ℝ ∙ v)ᗮ.reflection (z - c • v) + c • (ℝ ∙ v)ᗮ.reflection v = _
  rw [reflection_mem_subspace_eq_self hw, reflection_orthogonalComplement_singleton_eq_neg,
    smul_neg, two_mul, add_smul]
  abel

variable {F : Type} [AddCommGroup F] [Module ℝ F]

/-- The protected cut `W ∘ word l` restricted to the contrast space `S`. -/
def cut (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l : List E) : S →ₗ[ℝ] F :=
  W ∘ₗ ((word l).toLinearMap ∘ₗ S.subtype)

/-- Restricted rank of the cut. -/
def rk (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l : List E) : ℕ := finrank ℝ (cut W S l).range

omit [FiniteDimensional ℝ E] in
theorem cut_apply (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l : List E) (s : S) :
    cut W S l s = W (word l (s : E)) := rfl

omit [FiniteDimensional ℝ E] in
theorem cut_cons_apply (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (v : E) (l : List E) (s : S) :
    cut W S (v :: l) s = cut W S l s - (2 * (⟪v, word l (s : E)⟫_ℝ / ⟪v, v⟫_ℝ)) • W v := by
  rw [cut_apply, cut_apply, word_cons_apply, hh_formula, map_sub, map_smul]

theorem rk_le_dim (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l : List E) :
    rk W S l ≤ finrank ℝ S := LinearMap.finrank_range_le _

theorem rk_le_rank (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l : List E) :
    rk W S l ≤ finrank ℝ (range W) := Submodule.finrank_mono (range_comp_le_range _ _)

/-- **Upper step.** Prepending one reflection raises the restricted rank by at most one. -/
theorem rk_cons_le (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (v : E) (l : List E) :
    rk W S (v :: l) ≤ rk W S l + 1 := by
  have hle : (cut W S (v :: l)).range ≤ (cut W S l).range ⊔ (ℝ ∙ W v) := by
    intro y hy
    obtain ⟨s, rfl⟩ := LinearMap.mem_range.mp hy
    rw [cut_cons_apply]
    exact sub_mem (mem_sup_left (mem_range_self _ s))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (cut W S l).range (ℝ ∙ W v)
  have h3 : finrank ℝ (ℝ ∙ W v) ≤ 1 := by simpa using finrank_span_le_card ({W v} : Set F)
  have h4 : rk W S (v :: l) ≤ finrank ℝ ((cut W S l).range ⊔ (ℝ ∙ W v) : Submodule ℝ F) := h1
  have h5 : rk W S l = finrank ℝ (cut W S l).range := rfl
  omega

/-- **Budget upper bound.** `m` prepended reflections raise the rank by at most `m`. -/
theorem rk_append_le (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l l0 : List E) :
    rk W S (l ++ l0) ≤ rk W S l0 + l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have := rk_cons_le W S v (l ++ l0)
    simp only [List.cons_append, List.length_cons]
    omega

/-- **Frame-free constructive step.** Below the cap `min(d, r)`, one reflection with normal
`v = y + t • x` (`x` a lost direction, `W y` outside the current image, `⟪v, x⟫ = 1`) raises the
restricted rank by exactly one. No SVD and no norm matching are used. -/
theorem rk_step (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l : List E)
    (hd : rk W S l < finrank ℝ S) (hr : rk W S l < finrank ℝ (range W)) :
    ∃ v : E, rk W S (v :: l) = rk W S l + 1 := by
  have hrn : rk W S l + finrank ℝ (cut W S l).ker = finrank ℝ S :=
    LinearMap.finrank_range_add_finrank_ker _
  have hker : (cut W S l).ker ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hrn
    omega
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hWx : W (word l (s : E)) = 0 := LinearMap.mem_ker.mp hs
  have hx0 : word l (s : E) ≠ 0 := by
    intro h
    exact hs0 (Submodule.coe_eq_zero.mp ((word l).map_eq_zero_iff.mp h))
  have hlt : (cut W S l).range < range W := by
    refine lt_of_le_of_ne (range_comp_le_range _ _) ?_
    intro h
    have : rk W S l = finrank ℝ (range W) := by
      unfold rk
      rw [h]
    omega
  obtain ⟨w, hwW, hwA⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hwW
  have hxx : ⟪word l (s : E), word l (s : E)⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hx0
  obtain ⟨v, hv⟩ : ∃ v : E, v = y + ((1 - ⟪word l (s : E), y⟫_ℝ) /
      ⟪word l (s : E), word l (s : E)⟫_ℝ) • word l (s : E) := ⟨_, rfl⟩
  have hvx : ⟪v, word l (s : E)⟫_ℝ = 1 := by
    have hc : ⟪y, word l (s : E)⟫_ℝ = ⟪word l (s : E), y⟫_ℝ := real_inner_comm _ _
    rw [hv, inner_add_left, real_inner_smul_left, div_mul_cancel₀ _ hxx, hc]
    ring
  have hv0 : ⟪v, v⟫_ℝ ≠ 0 := by
    refine inner_self_ne_zero.mpr ?_
    intro h
    rw [h, inner_zero_left] at hvx
    exact zero_ne_one hvx
  have hWv : W v = W y := by
    rw [hv, map_add, map_smul, hWx, smul_zero, add_zero]
  have hform : ∀ s' : S, cut W S (v :: l) s' =
      cut W S l s' - (2 * (⟪v, word l (s' : E)⟫_ℝ / ⟪v, v⟫_ℝ)) • W y := by
    intro s'
    rw [cut_cons_apply, hWv]
  have hy : W y ∈ (cut W S (v :: l)).range := by
    have h0 := hform s
    rw [show cut W S l s = 0 from hWx, hvx, zero_sub] at h0
    have hc : (2 * (1 / ⟪v, v⟫_ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (one_div_ne_zero hv0)
    have : W y = (2 * (1 / ⟪v, v⟫_ℝ))⁻¹ • -(cut W S (v :: l) s) := by
      rw [h0, neg_neg, inv_smul_smul₀ hc]
    rw [this]
    exact smul_mem _ _ (neg_mem (mem_range_self _ _))
  have hA : (cut W S l).range ≤ (cut W S (v :: l)).range := by
    intro z hz
    obtain ⟨s', rfl⟩ := LinearMap.mem_range.mp hz
    have : cut W S l s' = cut W S (v :: l) s' +
        (2 * (⟪v, word l (s' : E)⟫_ℝ / ⟪v, v⟫_ℝ)) • W y := by
      rw [hform s']
      abel
    rw [this]
    exact add_mem (mem_range_self _ _) (smul_mem _ _ hy)
  have hsup : (cut W S l).range ⊔ (ℝ ∙ W y) ≤ (cut W S (v :: l)).range :=
    sup_le hA ((span_singleton_le_iff_mem _ _).mpr hy)
  have hlt2 : (cut W S l).range < (cut W S l).range ⊔ (ℝ ∙ W y) := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    apply hwA
    rw [h]
    exact mem_sup_right (mem_span_singleton_self _)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt2
  have h2 := Submodule.finrank_mono hsup
  have h3 := rk_cons_le W S v l
  have h4 : rk W S (v :: l) = finrank ℝ (cut W S (v :: l)).range := rfl
  have h5 : rk W S l = finrank ℝ (cut W S l).range := rfl
  exact ⟨v, by omega⟩

/-- Greedy attainment with a budget of `m` reflections. -/
theorem budget_attained (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l0 : List E) (m : ℕ) :
    ∃ l : List E, l.length ≤ m ∧
      rk W S (l ++ l0) = min (finrank ℝ S) (min (finrank ℝ (range W)) (rk W S l0 + m)) := by
  induction m with
  | zero =>
    have h1 := rk_le_dim W S l0
    have h2 := rk_le_rank W S l0
    refine ⟨[], by simp, ?_⟩
    simp only [List.nil_append]
    omega
  | succ m ih =>
    obtain ⟨l, hl, he⟩ := ih
    have h1 := rk_le_dim W S (l ++ l0)
    have h2 := rk_le_rank W S (l ++ l0)
    by_cases hc : rk W S (l ++ l0) < finrank ℝ S ∧ rk W S (l ++ l0) < finrank ℝ (range W)
    · obtain ⟨v, hv⟩ := rk_step W S (l ++ l0) hc.1 hc.2
      refine ⟨v :: l, by simp only [List.length_cons]; omega, ?_⟩
      rw [List.cons_append, hv]
      omega
    · rw [not_and_or] at hc
      exact ⟨l, by omega, by omega⟩

/-- **Theorem B (exact reflection-budget rank law).** Over all words of at most `m` reflections
prepended to `l0`, the best restricted rank is exactly `min(d, r, a + m)` with `a = rk W S l0`. -/
theorem reflection_budget_rank_law (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l0 : List E) (m : ℕ) :
    (∀ l : List E, l.length ≤ m →
      rk W S (l ++ l0) ≤ min (finrank ℝ S) (min (finrank ℝ (range W)) (rk W S l0 + m))) ∧
    ∃ l : List E, l.length ≤ m ∧
      rk W S (l ++ l0) = min (finrank ℝ S) (min (finrank ℝ (range W)) (rk W S l0 + m)) := by
  refine ⟨fun l hl => ?_, budget_attained W S l0 m⟩
  have h1 := rk_le_dim W S (l ++ l0)
  have h2 := rk_le_rank W S (l ++ l0)
  have h3 := rk_append_le W S l l0
  omega

omit [FiniteDimensional ℝ E] in
theorem cut_nil (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) : cut W S [] = W ∘ₗ S.subtype :=
  LinearMap.ext fun _ => rfl

/-- Theorem B for the unrobed layer: `a = rank (W|_S)`. -/
theorem reflection_budget_rank_law_unrobed (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (m : ℕ) :
    (∀ l : List E, l.length ≤ m → rk W S l ≤ min (finrank ℝ S)
      (min (finrank ℝ (range W)) (finrank ℝ (W ∘ₗ S.subtype).range + m))) ∧
    ∃ l : List E, l.length ≤ m ∧ rk W S l = min (finrank ℝ S)
      (min (finrank ℝ (range W)) (finrank ℝ (W ∘ₗ S.subtype).range + m)) := by
  have ha : rk W S [] = finrank ℝ (W ∘ₗ S.subtype).range := by
    unfold rk
    rw [cut_nil]
  obtain ⟨hup, l, hl, he⟩ := reflection_budget_rank_law W S [] m
  rw [ha] at hup he
  refine ⟨fun l' hl' => ?_, l, hl, ?_⟩
  · simpa using hup l' hl'
  · simpa using he

/-- **Fewest reflections.** The optimum `min(d, r)` is reachable within budget `m` iff
`min(d, r) ≤ a + m`; so exactly `min(d, r) - a` reflections are necessary and sufficient. -/
theorem min_reflections_exact (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l0 : List E) (m : ℕ) :
    (∃ l : List E, l.length ≤ m ∧
      rk W S (l ++ l0) = min (finrank ℝ S) (finrank ℝ (range W))) ↔
    min (finrank ℝ S) (finrank ℝ (range W)) ≤ rk W S l0 + m := by
  obtain ⟨hup, l, hl, he⟩ := reflection_budget_rank_law W S l0 m
  constructor
  · rintro ⟨l', hl', he'⟩
    have := hup l' hl'
    omega
  · intro h
    exact ⟨l, hl, by omega⟩

/-- Budgeted side-lane feasibility: at most `m` prepended reflections and at most `k` lanes. -/
def feasibleB (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l0 : List E) (m k : ℕ) : Prop :=
  ∃ l : List E, l.length ≤ m ∧ ∃ n ≤ k, ∃ Q : S →ₗ[ℝ] (Fin n → ℝ),
    Function.Injective ((cut W S (l ++ l0)).prod Q)

/-- **Joint budget–width law.** `k` lanes suffice under budget `m` iff `d - min(d, r, a+m) ≤ k`. -/
theorem budget_width_law (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l0 : List E) (m k : ℕ) :
    feasibleB W S l0 m k ↔
      finrank ℝ S - min (finrank ℝ S) (min (finrank ℝ (range W)) (rk W S l0 + m)) ≤ k := by
  obtain ⟨hup, l, hl, he⟩ := reflection_budget_rank_law W S l0 m
  constructor
  · rintro ⟨l', hl', n, hn, Q, hQ⟩
    have h1 := lanes_needed _ Q hQ
    have h2 : rk W S (l' ++ l0) + finrank ℝ (cut W S (l' ++ l0)).ker = finrank ℝ S :=
      LinearMap.finrank_range_add_finrank_ker _
    have h3 := hup l' hl'
    omega
  · intro hk
    obtain ⟨Q, hQ⟩ := lanes_suffice (cut W S (l ++ l0))
    have h2 : rk W S (l ++ l0) + finrank ℝ (cut W S (l ++ l0)).ker = finrank ℝ S :=
      LinearMap.finrank_range_add_finrank_ker _
    exact ⟨l, hl, _, by omega, Q, hQ⟩

/-- The width price in max form: `Δ*(m) = max(0, d - r, d - a - m)` (truncated subtraction). -/
theorem budget_width_law_max (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l0 : List E) (m k : ℕ) :
    feasibleB W S l0 m k ↔
      max (finrank ℝ S - finrank ℝ (range W)) (finrank ℝ S - (rk W S l0 + m)) ≤ k := by
  rw [budget_width_law]
  omega

/-- Once `m ≥ min(d, r) - a`, the price is the unbudgeted `Δ_min = max(0, d - r)`. -/
theorem width_saturates (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l0 : List E) (m k : ℕ)
    (hm : min (finrank ℝ S) (finrank ℝ (range W)) ≤ rk W S l0 + m) :
    feasibleB W S l0 m k ↔ finrank ℝ S - finrank ℝ (range W) ≤ k := by
  rw [budget_width_law]
  omega

/-- **Sharpness.** If the budget is short (`a + m < min(d, r)`), the unbudgeted width
`max(0, d - r)` is infeasible: exactly `min(d,r) - a - m` extra lanes are forced. -/
theorem short_budget_costs_width (W : E →ₗ[ℝ] F) (S : Submodule ℝ E) (l0 : List E) (m : ℕ)
    (hm : rk W S l0 + m < min (finrank ℝ S) (finrank ℝ (range W))) :
    ¬ feasibleB W S l0 m (finrank ℝ S - finrank ℝ (range W)) ∧
    feasibleB W S l0 m (finrank ℝ S - (rk W S l0 + m)) := by
  rw [budget_width_law, budget_width_law]
  omega
end Robes

/-! ## Part 2. One frozen layer with a robe and a rank-`Δ` new-neuron update -/

section Stage
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

/-- A stage: robe word `l` on the input, then the frozen layer `W` plus a new-neuron update `N`
(new rows in reserved output slots form an update of rank at most their number). -/
def stage (W N : X →ₗ[ℝ] Y) (l : List X) : X →ₗ[ℝ] Y := (W + N) ∘ₗ (word l).toLinearMap

omit [FiniteDimensional ℝ Y] in
theorem rank_add_le (W N : X →ₗ[ℝ] Y) :
    finrank ℝ (W + N).range ≤ finrank ℝ (range W) + finrank ℝ (range N) := by
  have : (W + N).range ≤ range W ⊔ range N := by
    intro z hz
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hz
    rw [LinearMap.add_apply]
    exact add_mem_sup (mem_range_self _ _) (mem_range_self _ _)
  exact (Submodule.finrank_mono this).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- **Necessity at any depth.** If a stage is injective after any linear prefix `P`, the prefix
domain fits through the stage: `dim Z ≤ rk W + rk N` and `dim Z ≤ dim Y`. -/
theorem stage_bottleneck {Z : Type} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (W N : X →ₗ[ℝ] Y) (l : List X) (P : Z →ₗ[ℝ] X)
    (h : Function.Injective (stage W N l ∘ₗ P)) :
    finrank ℝ Z ≤ finrank ℝ (range W) + finrank ℝ (range N) ∧ finrank ℝ Z ≤ finrank ℝ Y := by
  have hz := LinearMap.finrank_range_of_inj h
  have h1 : (stage W N l ∘ₗ P).range ≤ (W + N).range :=
    (range_comp_le_range _ _).trans (range_comp_le_range _ _)
  refine ⟨?_, LinearMap.finrank_le_finrank_of_injective h⟩
  have h2 := Submodule.finrank_mono h1
  have h3 := rank_add_le W N
  omega

/-- **Sufficiency at one layer.** If `dim T ≤ rk W + Δ` and `dim T ≤ dim Y`, a robe of at most
`dim T` reflections and a new-neuron update of rank at most `Δ` make the stage injective on `T`. -/
theorem stage_sufficient (W : X →ₗ[ℝ] Y) (T : Submodule ℝ X) (Δ : ℕ)
    (hΔ : finrank ℝ T ≤ finrank ℝ (range W) + Δ) (hY : finrank ℝ T ≤ finrank ℝ Y) :
    ∃ l : List X, l.length ≤ finrank ℝ T ∧ ∃ N : X →ₗ[ℝ] Y, finrank ℝ (range N) ≤ Δ ∧
      Function.Injective (stage W N l ∘ₗ T.subtype) := by
  obtain ⟨l, hl, he⟩ := budget_attained W T [] (finrank ℝ T)
  rw [List.append_nil] at he
  have hrn : rk W T l + finrank ℝ (cut W T l).ker = finrank ℝ T :=
    LinearMap.finrank_range_add_finrank_ker _
  obtain ⟨Q, hQ⟩ := lanes_suffice (cut W T l)
  obtain ⟨C, hC⟩ := (cut W T l).range.exists_isCompl
  have hCdim : rk W T l + finrank ℝ C = finrank ℝ Y := Submodule.finrank_add_eq_of_isCompl hC
  have hnC : finrank ℝ (cut W T l).ker ≤ finrank ℝ C := by omega
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hnC
  let ι : (Fin (finrank ℝ (cut W T l).ker) → ℝ) →ₗ[ℝ] Y :=
    C.subtype ∘ₗ Fintype.linearCombination ℝ f
  have hι : Function.Injective ι :=
    C.subtype_injective.comp (linearIndependent_iff_injective_fintypeLinearCombination.mp hf)
  obtain ⟨Q', hQ'⟩ := LinearMap.exists_extend Q
  refine ⟨l, hl, ι ∘ₗ Q' ∘ₗ (word l).symm.toLinearMap, ?_, ?_⟩
  · have h1 : range (ι ∘ₗ Q' ∘ₗ (word l).symm.toLinearMap) ≤ range ι := range_comp_le_range _ _
    have h2 := LinearMap.finrank_range_le ι
    rw [Module.finrank_fin_fun] at h2
    have h3 := Submodule.finrank_mono h1
    omega
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    have hQt : Q' (t : X) = Q t := LinearMap.congr_fun hQ' t
    have key : (stage W (ι ∘ₗ Q' ∘ₗ (word l).symm.toLinearMap) l ∘ₗ T.subtype) t =
        cut W T l t + ι (Q t) := by
      change W (word l (t : X)) + ι (Q' ((word l).symm (word l (t : X)))) =
        W (word l (t : X)) + ι (Q t)
      rw [LinearIsometryEquiv.symm_apply_apply, hQt]
    rw [key] at ht
    have hA : cut W T l t = 0 := by
      have hmem : cut W T l t ∈ C := by
        rw [eq_neg_of_add_eq_zero_left ht]
        exact neg_mem (Submodule.coe_mem _)
      exact (Submodule.disjoint_def.mp hC.disjoint) _ (mem_range_self _ _) hmem
    have hι0 : ι (Q t) = 0 := by rw [hA, zero_add] at ht; exact ht
    have hQ0 : Q t = 0 := hι (hι0.trans (map_zero ι).symm)
    have hpair : (cut W T l).prod Q t = 0 := Prod.ext hA hQ0
    exact hQ ((hpair).trans (map_zero _).symm)
end Stage

/-! ## Part 3. `L` frozen linear layers with interleaved robes and new neurons -/

section Chain
variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

/-- Composite of the first `n` stages. -/
def run (G : ∀ i, E i →ₗ[ℝ] E (i + 1)) : (n : ℕ) → E 0 →ₗ[ℝ] E n
  | 0 => LinearMap.id
  | n + 1 => G n ∘ₗ run G n

omit [∀ i, FiniteDimensional ℝ (E i)] in
theorem run_inj_le (G : ∀ i, E i →ₗ[ℝ] E (i + 1)) (S : Submodule ℝ (E 0)) (L : ℕ)
    (h : Function.Injective (run G L ∘ₗ S.subtype)) :
    ∀ n ≤ L, Function.Injective (run G n ∘ₗ S.subtype) := by
  induction L with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    exact h
  | succ L ih =>
    intro n hn
    rcases Nat.lt_or_ge n (L + 1) with hlt | hge
    · refine ih ?_ n (by omega)
      intro x y hxy
      exact h (congrArg (G L) hxy)
    · obtain rfl : n = L + 1 := by omega
      exact h

/-- Necessity: every layer must carry the whole contrast space. -/
theorem chain_necessary (W N : ∀ i, E i →ₗ[ℝ] E (i + 1)) (l : ∀ i, List (E i))
    (S : Submodule ℝ (E 0)) (L : ℕ)
    (h : Function.Injective (run (fun i => stage (W i) (N i) (l i)) L ∘ₗ S.subtype)) :
    ∀ i < L, finrank ℝ S ≤ finrank ℝ (range (W i)) + finrank ℝ (range (N i)) ∧
      finrank ℝ S ≤ finrank ℝ (E (i + 1)) := by
  intro i hi
  have hinj := run_inj_le _ S L h (i + 1) hi
  refine stage_bottleneck (W i) (N i) (l i)
    (run (fun i => stage (W i) (N i) (l i)) i ∘ₗ S.subtype) ?_
  intro x y hxy
  exact hinj hxy

/-- Images of `S` along a chosen stage policy. -/
def imgs (G : ∀ i, Submodule ℝ (E i) → (E i →ₗ[ℝ] E (i + 1))) (S : Submodule ℝ (E 0)) :
    (n : ℕ) → Submodule ℝ (E n)
  | 0 => S
  | n + 1 => (imgs G S n).map (G n (imgs G S n))

/-- Sufficiency: layer-wise capacity lets us choose every robe and new-neuron update. -/
theorem chain_sufficient (W : ∀ i, E i →ₗ[ℝ] E (i + 1)) (Δ : ℕ → ℕ) (S : Submodule ℝ (E 0))
    (L : ℕ) (h : ∀ i < L, finrank ℝ S ≤ finrank ℝ (range (W i)) + Δ i ∧
      finrank ℝ S ≤ finrank ℝ (E (i + 1))) :
    ∃ (l : ∀ i, List (E i)) (N : ∀ i, E i →ₗ[ℝ] E (i + 1)),
      (∀ i < L, (l i).length ≤ finrank ℝ S ∧ finrank ℝ (range (N i)) ≤ Δ i) ∧
      Function.Injective (run (fun i => stage (W i) (N i) (l i)) L ∘ₗ S.subtype) := by
  have choice : ∀ i (T : Submodule ℝ (E i)), ∃ p : List (E i) × (E i →ₗ[ℝ] E (i + 1)),
      finrank ℝ (range p.2) ≤ Δ i ∧ p.1.length ≤ finrank ℝ T ∧
      (finrank ℝ T ≤ finrank ℝ (range (W i)) + Δ i → finrank ℝ T ≤ finrank ℝ (E (i + 1)) →
        Function.Injective (stage (W i) p.2 p.1 ∘ₗ T.subtype)) := by
    intro i T
    by_cases hc : finrank ℝ T ≤ finrank ℝ (range (W i)) + Δ i ∧
        finrank ℝ T ≤ finrank ℝ (E (i + 1))
    · obtain ⟨l, hl, N, hN, hinj⟩ := stage_sufficient (W i) T (Δ i) hc.1 hc.2
      exact ⟨(l, N), hN, hl, fun _ _ => hinj⟩
    · refine ⟨([], 0), ?_, ?_, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
      · change finrank ℝ (range (0 : E i →ₗ[ℝ] E (i + 1))) ≤ Δ i
        rw [LinearMap.range_zero, finrank_bot]
        exact Nat.zero_le _
      · exact Nat.zero_le _
  choose p hpN hpl hpinj using choice
  let G : ∀ i, Submodule ℝ (E i) → (E i →ₗ[ℝ] E (i + 1)) :=
    fun i T => stage (W i) (p i T).2 (p i T).1
  have inv : ∀ n ≤ L,
      Function.Injective (run (fun i => G i (imgs G S i)) n ∘ₗ S.subtype) ∧
      (run (fun i => G i (imgs G S i)) n ∘ₗ S.subtype).range = imgs G S n := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨S.subtype_injective, ?_⟩
      change (LinearMap.id ∘ₗ S.subtype).range = S
      rw [LinearMap.id_comp, Submodule.range_subtype]
    | succ n ih =>
      intro hn
      obtain ⟨hi, hr⟩ := ih (by omega)
      have hdim : finrank ℝ (imgs G S n) = finrank ℝ S := by
        rw [← hr]
        exact LinearMap.finrank_range_of_inj hi
      have hstage := hpinj n (imgs G S n) (by rw [hdim]; exact (h n (by omega)).1)
        (by rw [hdim]; exact (h n (by omega)).2)
      constructor
      · intro x y hxy
        have hx : (run (fun i => G i (imgs G S i)) n ∘ₗ S.subtype) x ∈ imgs G S n :=
          hr ▸ mem_range_self _ x
        have hy : (run (fun i => G i (imgs G S i)) n ∘ₗ S.subtype) y ∈ imgs G S n :=
          hr ▸ mem_range_self _ y
        have := @hstage ⟨_, hx⟩ ⟨_, hy⟩ hxy
        exact hi (congrArg Subtype.val this)
      · change (G n (imgs G S n) ∘ₗ (run (fun i => G i (imgs G S i)) n ∘ₗ S.subtype)).range =
          (imgs G S n).map (G n (imgs G S n))
        rw [LinearMap.range_comp, hr]
  refine ⟨fun i => (p i (imgs G S i)).1, fun i => (p i (imgs G S i)).2, ?_, (inv L le_rfl).1⟩
  intro i hi
  obtain ⟨hinj, hr⟩ := inv i (by omega)
  have hdim : finrank ℝ (imgs G S i) = finrank ℝ S := by
    rw [← hr]
    exact LinearMap.finrank_range_of_inj hinj
  exact ⟨(hpl i _).trans hdim.le, hpN i _⟩

/-- **Multi-layer width trigger (exact).** `L` frozen linear layers with interleaved robes (each at
most `dim S` reflections) and new-neuron updates of rank at most `Δ_l` can be made injective on
`S` iff every layer satisfies `dim S ≤ rk W_l + Δ_l` and has room `dim S ≤ dim E_{l+1}`. -/
theorem multilayer_width_trigger (W : ∀ i, E i →ₗ[ℝ] E (i + 1)) (Δ : ℕ → ℕ)
    (S : Submodule ℝ (E 0)) (L : ℕ) :
    (∃ (l : ∀ i, List (E i)) (N : ∀ i, E i →ₗ[ℝ] E (i + 1)),
      (∀ i < L, (l i).length ≤ finrank ℝ S ∧ finrank ℝ (range (N i)) ≤ Δ i) ∧
      Function.Injective (run (fun i => stage (W i) (N i) (l i)) L ∘ₗ S.subtype)) ↔
    ∀ i < L, finrank ℝ S ≤ finrank ℝ (range (W i)) + Δ i ∧
      finrank ℝ S ≤ finrank ℝ (E (i + 1)) := by
  constructor
  · rintro ⟨l, N, hb, hinj⟩ i hi
    obtain ⟨h1, h2⟩ := chain_necessary W N l S L hinj i hi
    exact ⟨by have := (hb i hi).2; omega, h2⟩
  · exact chain_sufficient W Δ S L

/-- The per-layer minimal new width is exactly `Δ_l = max(0, d - rk W_l)` (under room). -/
theorem minimal_width_vector (W : ∀ i, E i →ₗ[ℝ] E (i + 1)) (S : Submodule ℝ (E 0)) (L : ℕ)
    (hroom : ∀ i < L, finrank ℝ S ≤ finrank ℝ (E (i + 1))) (Δ : ℕ → ℕ) :
    (∃ (l : ∀ i, List (E i)) (N : ∀ i, E i →ₗ[ℝ] E (i + 1)),
      (∀ i < L, (l i).length ≤ finrank ℝ S ∧ finrank ℝ (range (N i)) ≤ Δ i) ∧
      Function.Injective (run (fun i => stage (W i) (N i) (l i)) L ∘ₗ S.subtype)) ↔
    ∀ i < L, finrank ℝ S - finrank ℝ (range (W i)) ≤ Δ i := by
  rw [multilayer_width_trigger]
  constructor
  · intro h i hi
    have := (h i hi).1
    omega
  · intro h i hi
    exact ⟨by have := h i hi; omega, hroom i hi⟩
end Chain

/-! ## Part 4. Concrete nontrivial realizability witnesses in `ℝ⁴` -/

section Witness

abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The standard orthonormal basis of `ℝ⁴`. -/
def b : OrthonormalBasis (Fin 4) ℝ E4 := EuclideanSpace.basisFun (Fin 4) ℝ

theorem b_inner (i j : Fin 4) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp b.orthonormal i j

/-- Contrast space `S = span{e₂, e₃}`. -/
def wS : Submodule ℝ E4 := span ℝ (Set.range (b ∘ ![2, 3]))

/-- Visible plane `K = span{e₀, e₁}`. -/
def wK : Submodule ℝ E4 := span ℝ (Set.range (b ∘ ![0, 1]))

/-- Frozen layer reading the first two coordinates (orthogonal projection onto `K`). -/
def wW : E4 →ₗ[ℝ] E4 := (wK.starProjection : E4 →L[ℝ] E4)

theorem wS_dim : finrank ℝ wS = 2 :=
  finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ (by decide))

theorem wK_dim : finrank ℝ wK = 2 :=
  finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ (by decide))

theorem wW_rank : finrank ℝ (range wW) = 2 := by
  unfold wW
  rw [Submodule.range_starProjection, wK_dim]

theorem wS_perp : wS ≤ wKᗮ := by
  have : wS ⟂ wK := by
    refine Submodule.isOrtho_span.mpr ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simp only [Function.comp_apply, b_inner]
    fin_cases i <;> fin_cases j <;> simp
  exact this

theorem wW_on_S (s : wS) : wW (s : E4) = 0 := by
  unfold wW
  exact (starProjection_apply_eq_zero_iff wK).mpr (wS_perp s.2)

theorem wa_zero : rk wW wS [] = 0 := by
  unfold rk
  rw [LinearMap.range_eq_bot.mpr (LinearMap.ext fun s => wW_on_S s), finrank_bot]

theorem wW_b0 : wW (b 0) = b 0 := by
  have hb : b 0 ∈ wK := subset_span ⟨0, rfl⟩
  change wK.starProjection (b 0) = b 0
  exact starProjection_eq_self_iff.mpr hb

theorem wW_b2 : wW (b 2) = 0 := wW_on_S ⟨b 2, subset_span ⟨0, rfl⟩⟩

/-- **Explicit certificate.** The single rational normal `v = e₀ + e₂` (the frame-free step with
lost direction `x = e₂`, visible witness `y = e₀`, `⟪v, x⟫ = 1`) lifts the restricted rank of the
`ℝ⁴` witness from `0` to exactly `1`; it sends `e₂ ↦ -e₀`. -/
theorem witness_explicit_normal :
    cut wW wS [b 0 + b 2] ⟨b 2, subset_span ⟨0, rfl⟩⟩ = -b 0 ∧ rk wW wS [b 0 + b 2] = 1 := by
  have hmem : b 2 ∈ wS := subset_span ⟨0, rfl⟩
  have hval : cut wW wS [b 0 + b 2] ⟨b 2, hmem⟩ = -b 0 := by
    rw [cut_cons_apply]
    change wW (b 2) - (2 * (⟪b 0 + b 2, b 2⟫_ℝ / ⟪b 0 + b 2, b 0 + b 2⟫_ℝ)) • wW (b 0 + b 2) = -b 0
    simp only [map_add, wW_b0, wW_b2, add_zero, inner_add_left, inner_add_right, b_inner]
    norm_num
  have hup : rk wW wS [b 0 + b 2] ≤ 1 := by
    have := rk_append_le wW wS [b 0 + b 2] []
    rw [List.append_nil, wa_zero] at this
    simpa using this
  have hne : (cut wW wS [b 0 + b 2]).range ≠ ⊥ := by
    intro h
    have hm : cut wW wS [b 0 + b 2] ⟨b 2, hmem⟩ ∈ (cut wW wS [b 0 + b 2]).range :=
      mem_range_self _ _
    rw [h, mem_bot, hval, neg_eq_zero] at hm
    exact b.orthonormal.ne_zero 0 hm
  have hpos : rk wW wS [b 0 + b 2] ≠ 0 := fun h => hne (Submodule.finrank_eq_zero.mp h)
  exact ⟨hval, by omega⟩

/-- **Witness (budget is binding).** On `ℝ⁴` with `W` reading two coordinates and `S` the other
two (`d = r = 2`, `a = 0`): one reflection reaches rank exactly 1 and needs one side lane; two
reflections reach rank 2 and need none. In particular `d ≤ r` alone does not license zero width
under a one-reflection budget. -/
theorem witness_budget_strict :
    finrank ℝ wS = 2 ∧ finrank ℝ (range wW) = 2 ∧ rk wW wS [] = 0 ∧
    (∀ l : List E4, l.length ≤ 1 → rk wW wS l ≤ 1) ∧
    (∃ l : List E4, l.length ≤ 1 ∧ rk wW wS l = 1) ∧
    (∃ l : List E4, l.length ≤ 2 ∧ rk wW wS l = 2) ∧
    ¬ feasibleB wW wS [] 1 0 ∧ feasibleB wW wS [] 1 1 ∧
    feasibleB wW wS [] 2 0 ∧ ¬ feasibleB wW wS [] 0 1 := by
  obtain ⟨u1, l1, hl1, e1⟩ := reflection_budget_rank_law wW wS [] 1
  obtain ⟨_, l2, hl2, e2⟩ := reflection_budget_rank_law wW wS [] 2
  rw [List.append_nil, wS_dim, wW_rank, wa_zero] at e1 e2
  refine ⟨wS_dim, wW_rank, wa_zero, fun l hl => ?_, ⟨l1, hl1, by omega⟩, ⟨l2, hl2, by omega⟩,
    ?_, ?_, ?_, ?_⟩
  · have := u1 l hl
    rw [List.append_nil, wS_dim, wW_rank, wa_zero] at this
    omega
  all_goals rw [budget_width_law, wS_dim, wW_rank, wa_zero]; omega

/-- Constant-width residual-stream family for the two-layer witness. -/
abbrev Fam : ℕ → Type := fun _ => E4

/-- Layer 0 is a rank-1 bottleneck (projection onto `e₀`); later layers are the identity. -/
def cW : ∀ i, Fam i →ₗ[ℝ] Fam (i + 1)
  | 0 => (((ℝ ∙ b 0).starProjection : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4)
  | _ + 1 => LinearMap.id

theorem cW0_rank : finrank ℝ (range (cW 0)) = 1 := by
  change finrank ℝ (range (((ℝ ∙ b 0).starProjection : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4)) = 1
  rw [Submodule.range_starProjection, finrank_span_singleton (b.orthonormal.ne_zero 0)]

theorem cW1_rank : finrank ℝ (range (cW 1)) = 4 := by
  change finrank ℝ (range (LinearMap.id : E4 →ₗ[ℝ] E4)) = 4
  rw [LinearMap.range_id, finrank_top, finrank_euclideanSpace_fin]

/-- **Witness (multi-layer width trigger).** Two layers on `ℝ⁴`, contrast space of dimension 2,
layer 0 of rank 1: one new neuron at layer 0 (and none at layer 1) is feasible; with no new
neurons the chain can never be injective. -/
theorem witness_two_layer :
    (∃ (l : ∀ i, List (Fam i)) (N : ∀ i, Fam i →ₗ[ℝ] Fam (i + 1)),
      (∀ i < 2, (l i).length ≤ finrank ℝ wS ∧
        finrank ℝ (range (N i)) ≤ (fun i => if i = 0 then 1 else 0) i) ∧
      Function.Injective (run (fun i => stage (cW i) (N i) (l i)) 2 ∘ₗ wS.subtype)) ∧
    ¬ (∃ (l : ∀ i, List (Fam i)) (N : ∀ i, Fam i →ₗ[ℝ] Fam (i + 1)),
      (∀ i < 2, (l i).length ≤ finrank ℝ wS ∧ finrank ℝ (range (N i)) ≤ (fun _ => 0) i) ∧
      Function.Injective (run (fun i => stage (cW i) (N i) (l i)) 2 ∘ₗ wS.subtype)) := by
  have h4 : finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  constructor
  · rw [multilayer_width_trigger]
    intro i hi
    interval_cases i
    · refine ⟨?_, ?_⟩
      · rw [wS_dim, cW0_rank]; simp
      · rw [wS_dim]; change 2 ≤ finrank ℝ E4; omega
    · refine ⟨?_, ?_⟩
      · rw [wS_dim, cW1_rank]; simp
      · rw [wS_dim]; change 2 ≤ finrank ℝ E4; omega
  · rw [multilayer_width_trigger]
    intro h
    have := (h 0 (by omega)).1
    rw [wS_dim, cW0_rank] at this
    omega

end Witness

end JubileeV5.M05

#print axioms JubileeV5.M05.lanes_needed
#print axioms JubileeV5.M05.lanes_suffice
#print axioms JubileeV5.M05.word_cons_apply
#print axioms JubileeV5.M05.hh_formula
#print axioms JubileeV5.M05.cut_apply
#print axioms JubileeV5.M05.cut_cons_apply
#print axioms JubileeV5.M05.rk_le_dim
#print axioms JubileeV5.M05.rk_le_rank
#print axioms JubileeV5.M05.rk_cons_le
#print axioms JubileeV5.M05.rk_append_le
#print axioms JubileeV5.M05.rk_step
#print axioms JubileeV5.M05.budget_attained
#print axioms JubileeV5.M05.reflection_budget_rank_law
#print axioms JubileeV5.M05.cut_nil
#print axioms JubileeV5.M05.reflection_budget_rank_law_unrobed
#print axioms JubileeV5.M05.min_reflections_exact
#print axioms JubileeV5.M05.budget_width_law
#print axioms JubileeV5.M05.budget_width_law_max
#print axioms JubileeV5.M05.width_saturates
#print axioms JubileeV5.M05.short_budget_costs_width
#print axioms JubileeV5.M05.rank_add_le
#print axioms JubileeV5.M05.stage_bottleneck
#print axioms JubileeV5.M05.stage_sufficient
#print axioms JubileeV5.M05.run_inj_le
#print axioms JubileeV5.M05.chain_necessary
#print axioms JubileeV5.M05.chain_sufficient
#print axioms JubileeV5.M05.multilayer_width_trigger
#print axioms JubileeV5.M05.minimal_width_vector
#print axioms JubileeV5.M05.b_inner
#print axioms JubileeV5.M05.wS_dim
#print axioms JubileeV5.M05.wK_dim
#print axioms JubileeV5.M05.wW_rank
#print axioms JubileeV5.M05.wS_perp
#print axioms JubileeV5.M05.wW_on_S
#print axioms JubileeV5.M05.wa_zero
#print axioms JubileeV5.M05.wW_b0
#print axioms JubileeV5.M05.wW_b2
#print axioms JubileeV5.M05.witness_explicit_normal
#print axioms JubileeV5.M05.witness_budget_strict
#print axioms JubileeV5.M05.cW0_rank
#print axioms JubileeV5.M05.cW1_rank
#print axioms JubileeV5.M05.witness_two_layer
