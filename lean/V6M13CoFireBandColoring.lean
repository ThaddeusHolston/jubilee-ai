import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# V6-M13 / Wall 3 — Co-Fire Graph-Coloring Band Allocator & Leakage Bounds

Mathlib, Lean 4.36.0, `-DwarningAsError=true`: zero `sorry`/`admit`, zero custom axioms,
zero `native_decide`, zero `implemented_by`, `autoImplicit false`.

Stage-1 (V6-C03 `band_readout_exact`) assumed *pairwise-disjoint deposit supports* inside one
fired set and read only coordinates where the skill's own deposit is nonzero; V6-A03
`band_capacity` counted private blocks (`W*r ≤ D`). Both force one band per skill, which the
pigeonhole rules out at `K = 10000`, `d = 3584`.

This module replaces private bands by a **proper colouring of the co-fire graph** `G` plus a
**block layout** (coordinate `i` belongs to band `i / r`), so `K` is unbounded and only the
number of colours `m` pays for coordinates (`m * r ≤ d`).

* `band_decomposition`, `leakage_decomposition`: exact formula for every coordinate:
  `stream S i = h0 i + delta k i + Σ_{k' ∈ collisions} delta k' i`.
* `colored_band_readout_exact`: proper colouring + co-fire set ⇒ zero leakage on the
  WHOLE band of `k` (including coordinates where `delta k i = 0`).
* `silent_band_exact`, `w6_read_port_countermodel`: an unfired read port is silent iff no
  co-fired skill shares its colour; co-fire colouring alone is not enough for gate read ports.
* `leakage_bound` / `leakage_sharp`: `|leak| ≤ #collisions * B`, attained with equality by
  unit deposits.
* `exact_readout_forces_proper`, `proper_iff_exact`: the converse; exact readout for all
  co-fire sets holds IFF the colouring is proper.
* `bands_ge_cofire_clique`: every proper colouring uses `≥ |S|` colours for any co-fire set `S`.
* `hop_coloring_proper`, `task_packing_exact`: task-partitioned co-fire graphs are coloured by
  hop slot, so `χ = L` (Upper == Lower) and `K` is unconstrained.
* `layout_fits_iff`: block layout of `m` bands of width `r` fits in `d` iff `m * r ≤ d`.
* `complete_cofire_needs_K`, `qwen_private_bands_impossible`, `qwen_depth_449_impossible`,
  `qwen_task_packing`: the sharp pigeonhole at `K = 10000`, `d = 3584`.
* `proper_of_subgraph`, `stream_relabel`, `proper_relabel`: excision needs no re-colouring
  (hot layout == cold layout) and the allocator is invariant under all `K!` enrolment orders.
-/

set_option autoImplicit false

namespace JubileeV6.M13CoFireBandColoring

open scoped BigOperators
open Finset

/-- Integer residual-stream vector. -/
abbrev Vec (d : ℕ) := Fin d → ℤ

section Core

variable {K d : ℕ}

/-- Residual stream after the co-fired set `S` deposits (Abelian, order-free). -/
def stream (h0 : Vec d) (delta : Fin K → Vec d) (S : Finset (Fin K)) : Vec d :=
  fun i => h0 i + ∑ k ∈ S, delta k i

/-- Block band layout: coordinate `i` belongs to band `i / r`. -/
def bandOf (r : ℕ) (i : Fin d) : ℕ := i.val / r

/-- Every deposit of skill `k` lies inside the band of its colour `c k`. -/
def Supported (r : ℕ) (c : Fin K → ℕ) (delta : Fin K → Vec d) : Prop :=
  ∀ k i, delta k i ≠ 0 → bandOf r i = c k

/-- `c` is a proper colouring of the co-fire graph `G`. -/
def Proper (G : Fin K → Fin K → Prop) (c : Fin K → ℕ) : Prop :=
  ∀ a b, a ≠ b → G a b → c a ≠ c b

/-- `S` is a co-fire set: every pair of distinct members is joined in `G` (either direction). -/
def CoFire (G : Fin K → Fin K → Prop) (S : Finset (Fin K)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G a b ∨ G b a

/-- Co-fired skills other than `k` that share `k`'s band colour. -/
def collisions (c : Fin K → ℕ) (S : Finset (Fin K)) (k : Fin K) : Finset (Fin K) :=
  (S.erase k).filter (fun k' => c k' = c k)

/-- Unit deposits: `+1` on every coordinate of the skill's band. -/
def unitBank (r : ℕ) (c : Fin K → ℕ) : Fin K → Vec d :=
  fun k i => if bandOf r i = c k then 1 else 0

/-! ## 1. Exact band decomposition and leakage -/

/-- **Band decomposition.** Under a supported layout, coordinate `i` only sees the co-fired
skills whose colour is `i`'s band. -/
theorem band_decomposition {r : ℕ} (c : Fin K → ℕ) (delta : Fin K → Vec d)
    (hs : Supported r c delta) (h0 : Vec d) (S : Finset (Fin K)) (i : Fin d) :
    stream h0 delta S i = h0 i + ∑ k ∈ S.filter (fun k => c k = bandOf r i), delta k i := by
  simp only [stream]
  congr 1
  rw [sum_filter]
  apply sum_congr rfl
  intro k _
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (hs k i hne).symm

/-- **Leakage decomposition (exact).** For `k ∈ S` and `i` in `k`'s band the readout is
`h0 i + delta k i` plus the deposits of the same-colour co-fired skills, and nothing else. -/
theorem leakage_decomposition {r : ℕ} (c : Fin K → ℕ) (delta : Fin K → Vec d)
    (hs : Supported r c delta) (h0 : Vec d) (S : Finset (Fin K)) {k : Fin K} (hk : k ∈ S)
    {i : Fin d} (hb : bandOf r i = c k) :
    stream h0 delta S i = h0 i + delta k i + ∑ k' ∈ collisions c S k, delta k' i := by
  rw [band_decomposition c delta hs h0 S i, hb]
  have hsplit : S.filter (fun k' => c k' = c k) = insert k (collisions c S k) := by
    ext x
    simp only [collisions, mem_filter, mem_insert, mem_erase]
    constructor
    · rintro ⟨hx, hc⟩
      by_cases hxk : x = k
      · exact Or.inl hxk
      · exact Or.inr ⟨⟨hxk, hx⟩, hc⟩
    · rintro (hxk | ⟨⟨_, hx⟩, hc⟩)
      · subst hxk
        exact ⟨hk, rfl⟩
      · exact ⟨hx, hc⟩
  have hnot : k ∉ collisions c S k := by simp [collisions]
  rw [hsplit, sum_insert hnot, add_assoc]

/-- **Colored band readout is exact (sharper Stage-1 generalization).** A proper colouring of
the co-fire graph gives zero leakage on EVERY coordinate of `k`'s band, for any number of skills
`K`, including band coordinates where `delta k i = 0`. -/
theorem colored_band_readout_exact {r : ℕ} (G : Fin K → Fin K → Prop) (c : Fin K → ℕ)
    (hp : Proper G c) (delta : Fin K → Vec d) (hs : Supported r c delta) (h0 : Vec d)
    (S : Finset (Fin K)) (hcf : CoFire G S) {k : Fin K} (hk : k ∈ S) {i : Fin d}
    (hb : bandOf r i = c k) :
    stream h0 delta S i = h0 i + delta k i := by
  have hempty : collisions c S k = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro x hx hc
    obtain ⟨hxk, hxS⟩ := mem_erase.mp hx
    rcases hcf x hxS k hk hxk with h | h
    · exact hp x k hxk h hc
    · exact hp k x (Ne.symm hxk) h hc.symm
  rw [leakage_decomposition c delta hs h0 S hk hb, hempty, sum_empty, add_zero]

/-- **Silent read port.** If no co-fired skill shares `p`'s colour, every coordinate of `p`'s
band reads exactly `h0`: an unfired (or excised) predecessor reads as silent, exactly as it would
with a private band. A gate reading `p`'s band therefore needs `c p` distinct from the colours of
everything that fires in that query (read-port edges of the allocator graph `G⁺`). -/
theorem silent_band_exact {r : ℕ} (c : Fin K → ℕ) (delta : Fin K → Vec d)
    (hs : Supported r c delta) (h0 : Vec d) (S : Finset (Fin K)) (p : Fin K)
    (hsil : ∀ k ∈ S, c k ≠ c p) {i : Fin d} (hb : bandOf r i = c p) :
    stream h0 delta S i = h0 i := by
  have hempty : S.filter (fun k => c k = bandOf r i) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro x hx hc
    exact hsil x hx (hc.trans hb)
  rw [band_decomposition c delta hs h0 S i, hempty, sum_empty, add_zero]

/-- **Leakage bound.** With per-coordinate deposit magnitude `≤ B`, the readout error of `k`
is at most `#collisions * B`. -/
theorem leakage_bound {r : ℕ} (c : Fin K → ℕ) (delta : Fin K → Vec d)
    (hs : Supported r c delta) (h0 : Vec d) (S : Finset (Fin K)) {k : Fin K} (hk : k ∈ S)
    {i : Fin d} (hb : bandOf r i = c k) (B : ℤ) (hB : ∀ k' j, |delta k' j| ≤ B) :
    |stream h0 delta S i - h0 i - delta k i| ≤ ((collisions c S k).card : ℤ) * B := by
  have e : stream h0 delta S i - h0 i - delta k i = ∑ k' ∈ collisions c S k, delta k' i := by
    rw [leakage_decomposition c delta hs h0 S hk hb]
    ring
  rw [e]
  calc |∑ k' ∈ collisions c S k, delta k' i|
      ≤ ∑ k' ∈ collisions c S k, |delta k' i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k' ∈ collisions c S k, B := sum_le_sum (fun k' _ => hB k' i)
    _ = ((collisions c S k).card : ℤ) * B := by rw [sum_const, nsmul_eq_mul]

theorem unitBank_supported {r : ℕ} (c : Fin K → ℕ) :
    Supported r c (unitBank (d := d) r c) := by
  intro k i h
  by_contra hb
  exact h (by simp [unitBank, hb])

/-- **Leakage bound is sharp.** Unit deposits realise the bound with `B = 1` exactly:
the readout is `1 + #collisions`. -/
theorem leakage_sharp {r : ℕ} (c : Fin K → ℕ) (S : Finset (Fin K)) {k : Fin K} (hk : k ∈ S)
    {i : Fin d} (hb : bandOf r i = c k) :
    stream (fun _ => 0) (unitBank r c) S i = 1 + ((collisions c S k).card : ℤ) := by
  rw [leakage_decomposition c (unitBank r c) (unitBank_supported c) (fun _ => 0) S hk hb]
  have h1 : unitBank r c k i = 1 := by simp [unitBank, hb]
  have h2 : ∑ k' ∈ collisions c S k, unitBank r c k' i = ∑ _k' ∈ collisions c S k, (1 : ℤ) := by
    apply sum_congr rfl
    intro k' hk'
    have hc : c k' = c k := (mem_filter.mp hk').2
    simp [unitBank, hb, hc]
  rw [h1, h2, sum_const, nsmul_eq_mul, mul_one]
  show (0 : ℤ) + 1 + _ = _
  ring

/-! ## 2. Converse: exact readout forces a proper colouring -/

/-- **Necessity.** If every band is non-empty (`c k * r < d`, `r > 0`) and the unit bank reads
exactly on every co-fire set, the colouring is proper. -/
theorem exact_readout_forces_proper {r : ℕ} (hr : 0 < r) (G : Fin K → Fin K → Prop)
    (c : Fin K → ℕ) (hfit : ∀ k, c k * r < d)
    (hexact : ∀ S : Finset (Fin K), CoFire G S → ∀ k ∈ S, ∀ i : Fin d, bandOf r i = c k →
      stream (fun _ => 0) (unitBank r c) S i = 1) :
    Proper G c := by
  intro a b hab hG hc
  let i : Fin d := ⟨c a * r, hfit a⟩
  have hb : bandOf r i = c a := Nat.mul_div_cancel _ hr
  have hco : CoFire G {a, b} := by
    intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at hxy ⊢
    · exact absurd rfl hxy
    · exact Or.inl hG
    · exact Or.inr hG
    · exact absurd rfl hxy
  have hmem : b ∈ collisions c {a, b} a :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm hab, mem_insert.mpr (Or.inr (mem_singleton_self b))⟩,
      hc.symm⟩
  have hcard : 1 ≤ (collisions c {a, b} a).card := card_pos.mpr ⟨b, hmem⟩
  have e1 := hexact {a, b} hco a (mem_insert_self a {b}) i hb
  rw [leakage_sharp c {a, b} (mem_insert_self a {b}) hb] at e1
  omega

/-- **Characterisation (Upper == Lower for correctness).** -/
theorem proper_iff_exact {r : ℕ} (hr : 0 < r) (G : Fin K → Fin K → Prop) (c : Fin K → ℕ)
    (hfit : ∀ k, c k * r < d) :
    Proper G c ↔
      ∀ S : Finset (Fin K), CoFire G S → ∀ k ∈ S, ∀ i : Fin d, bandOf r i = c k →
        stream (fun _ => 0) (unitBank r c) S i = 1 := by
  constructor
  · intro hp S hcf k hk i hb
    rw [colored_band_readout_exact G c hp (unitBank r c) (unitBank_supported c) _ S hcf hk hb]
    simp [unitBank, hb]
  · exact exact_readout_forces_proper hr G c hfit

/-! ## 3. How many bands: clique lower bound, hop-slot upper bound -/

/-- **Lower bound.** A proper colouring with colours `< m` needs `m ≥ |S|` for every
co-fire set `S` (so `χ(G) ≥ ω(G)`). -/
theorem bands_ge_cofire_clique (G : Fin K → Fin K → Prop) (c : Fin K → ℕ) (hp : Proper G c)
    {m : ℕ} (hm : ∀ k, c k < m) (S : Finset (Fin K)) (hcf : CoFire G S) : S.card ≤ m := by
  have hinj : Set.InjOn c S := by
    intro a ha b hb hab
    by_contra hne
    rcases hcf a ha b hb hne with h | h
    · exact hp a b hne h hab
    · exact hp b a (Ne.symm hne) h hab.symm
  calc S.card = (S.image c).card := (card_image_of_injOn hinj).symm
    _ ≤ (range m).card := card_le_card (fun x hx => by
        obtain ⟨k, _, rfl⟩ := mem_image.mp hx
        exact mem_range.mpr (hm k))
    _ = m := card_range m

/-- Skills co-fire only inside their own task, and distinct co-firing skills sit in distinct
hop slots. -/
def TaskPartitioned (G : Fin K → Fin K → Prop) (task pos : Fin K → ℕ) : Prop :=
  ∀ a b, a ≠ b → G a b → task a = task b ∧ pos a ≠ pos b

/-- **Upper bound.** For task-partitioned co-fire graphs the hop slot is a proper colouring. -/
theorem hop_coloring_proper (G : Fin K → Fin K → Prop) (task pos : Fin K → ℕ)
    (hT : TaskPartitioned G task pos) : Proper G pos :=
  fun a b hab hG => (hT a b hab hG).2

/-- **Packing theorem (K ≫ d).** Task-partitioned co-fire, hop depth `L`, band width `r`:
every co-fired skill reads exactly, and all bands sit inside `L * r` coordinates, independent
of the number of skills `K`. -/
theorem task_packing_exact {r L : ℕ} (G : Fin K → Fin K → Prop) (task pos : Fin K → ℕ)
    (hT : TaskPartitioned G task pos) (hL : ∀ k, pos k < L) (delta : Fin K → Vec d)
    (hs : Supported r pos delta) (h0 : Vec d) (S : Finset (Fin K)) (hcf : CoFire G S) :
    (∀ k ∈ S, ∀ i : Fin d, bandOf r i = pos k → stream h0 delta S i = h0 i + delta k i) ∧
    (∀ k t, t < r → pos k * r + t < L * r) := by
  refine ⟨fun k hk i hb =>
    colored_band_readout_exact G pos (hop_coloring_proper G task pos hT) delta hs h0 S hcf hk hb,
    fun k t ht => ?_⟩
  have : (pos k + 1) * r ≤ L * r := Nat.mul_le_mul (hL k) (le_refl r)
  rw [Nat.add_mul, one_mul] at this
  omega

/-- **Block layout capacity.** `m` bands of width `r` fit in `d` coordinates iff `m * r ≤ d`. -/
theorem layout_fits_iff (m r d : ℕ) :
    (∀ j < m, ∀ t < r, j * r + t < d) ↔ m * r ≤ d := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr]
    have h1 := h (m - 1) (by omega) (r - 1) (by omega)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e : (m' + 1 - 1) * r + r = (m' + 1) * r := by simp [Nat.add_mul]
    omega
  · intro h j hj t ht
    have : (j + 1) * r ≤ m * r := Nat.mul_le_mul (by omega) (le_refl r)
    rw [Nat.add_mul, one_mul] at this
    omega

/-- **Complete co-fire forces private bands.** If all `K` skills co-fire, any proper colouring
needs `K` colours; the identity colouring achieves it (Upper == Lower = `K`). -/
theorem complete_cofire_needs_K (G : Fin K → Fin K → Prop) (c : Fin K → ℕ) (hp : Proper G c)
    {m : ℕ} (hm : ∀ k, c k < m) (hall : CoFire G univ) : K ≤ m := by
  have := bands_ge_cofire_clique G c hp hm univ hall
  simpa using this

theorem identity_coloring_proper (G : Fin K → Fin K → Prop) :
    Proper G (fun k => k.val) :=
  fun _ _ hab _ e => hab (Fin.ext e)

/-! ## 4. Excision and `K!` order invariance -/

/-- **Hot == Cold layout.** Excision only deletes co-fire edges, so the existing colouring
stays proper: no surviving skill moves band. -/
theorem proper_of_subgraph (G G' : Fin K → Fin K → Prop) (hsub : ∀ a b, G' a b → G a b)
    (c : Fin K → ℕ) (hp : Proper G c) : Proper G' c :=
  fun a b hab h => hp a b hab (hsub a b h)

theorem stream_relabel (h0 : Vec d) (delta : Fin K → Vec d) (σ : Equiv.Perm (Fin K))
    (S : Finset (Fin K)) :
    stream h0 (fun k => delta (σ k)) (S.map σ.symm.toEmbedding) = stream h0 delta S := by
  funext i
  simp [stream, sum_map]

theorem proper_relabel (G : Fin K → Fin K → Prop) (c : Fin K → ℕ) (σ : Equiv.Perm (Fin K)) :
    Proper (fun a b => G (σ a) (σ b)) (fun k => c (σ k)) ↔ Proper G c := by
  constructor
  · intro h a b hab hG
    have := h (σ.symm a) (σ.symm b) (fun e => hab (σ.symm.injective e)) (by simpa using hG)
    simpa using this
  · intro h a b hab hG
    exact h (σ a) (σ b) (fun e => hab (σ.injective e)) hG

end Core

/-! ## 5. Sharp pigeonhole at Qwen2.5-7B width (`K = 10000`, `d = 3584`) -/

theorem qwen_capacity_witness :
    448 * 8 ≤ 3584 ∧ ¬ 449 * 8 ≤ 3584 ∧ 3584 * 1 ≤ 3584 ∧ ¬ 3585 * 1 ≤ 3584 ∧
    ¬ 10000 * 1 ≤ 3584 := by
  decide

/-- **Private bands are impossible at `K = 10000`.** If all 10000 skills co-fire, no proper
colouring fits `d = 3584` for any band width `r ≥ 1`. -/
theorem qwen_private_bands_impossible (G : Fin 10000 → Fin 10000 → Prop) (hall : CoFire G univ)
    (c : Fin 10000 → ℕ) (hp : Proper G c) {m r : ℕ} (hm : ∀ k, c k < m) (hr : 1 ≤ r) :
    ¬ m * r ≤ 3584 := by
  intro h
  have hK := complete_cofire_needs_K G c hp hm hall
  have hmr : m * 1 ≤ m * r := Nat.mul_le_mul (le_refl m) hr
  omega

/-- **Depth 449 at `r = 8` is impossible**, whatever `K` is. -/
theorem qwen_depth_449_impossible {K : ℕ} (G : Fin K → Fin K → Prop) (c : Fin K → ℕ)
    (hp : Proper G c) {m : ℕ} (hm : ∀ k, c k < m) (S : Finset (Fin K)) (hcf : CoFire G S)
    (hS : S.card = 449) : ¬ m * 8 ≤ 3584 := by
  intro h
  have := bands_ge_cofire_clique G c hp hm S hcf
  omega

/-- **Depth 448 at `r = 8` always packs `K = 10000` into `d = 3584`.** -/
theorem qwen_task_packing (G : Fin 10000 → Fin 10000 → Prop) (task pos : Fin 10000 → ℕ)
    (hT : TaskPartitioned G task pos) (hL : ∀ k, pos k < 448) :
    Proper G pos ∧ (∀ k t, t < 8 → pos k * 8 + t < 3584) := by
  refine ⟨hop_coloring_proper G task pos hT, fun k t ht => ?_⟩
  have := hL k
  omega

/-- Concrete `K = 10000` task-partitioned instance: task `k / 448`, hop slot `k % 448`. -/
def qwenG (a b : Fin 10000) : Prop := a.val / 448 = b.val / 448
def qwenTask (k : Fin 10000) : ℕ := k.val / 448
def qwenPos (k : Fin 10000) : ℕ := k.val % 448

theorem qwen_realizable :
    TaskPartitioned qwenG qwenTask qwenPos ∧ (∀ k, qwenPos k < 448) ∧ Proper qwenG qwenPos := by
  have hT : TaskPartitioned qwenG qwenTask qwenPos := by
    intro a b hab hG
    refine ⟨hG, fun e => hab (Fin.ext ?_)⟩
    simp only [qwenG, qwenPos] at hG e
    omega
  exact ⟨hT, fun k => Nat.mod_lt _ (by norm_num), hop_coloring_proper _ _ _ hT⟩

/-! ## 6. Concrete realizability witnesses and countermodels (`K = 6 > d = 3`) -/

/-- Two tasks × three hops: task `k / 3`, hop slot `k % 3`; co-fire inside a task only. -/
def w6G (a b : Fin 6) : Prop := a.val / 3 = b.val / 3
def w6Pos (k : Fin 6) : ℕ := k.val % 3
/-- Skill `k` deposits `k + 2` on coordinate `k % 3` (band width `r = 1`). -/
def w6Delta : Fin 6 → Vec 3 := fun k i => if i.val = k.val % 3 then (k.val : ℤ) + 2 else 0

theorem w6_proper : Proper w6G w6Pos := by
  unfold Proper w6G w6Pos
  decide

theorem w6_supported : Supported 1 w6Pos w6Delta := by
  unfold Supported bandOf w6Pos w6Delta
  decide

theorem w6_cofire_task0 : CoFire w6G {0, 1, 2} := by
  unfold CoFire w6G
  decide

theorem w6_cofire_task1 : CoFire w6G {3, 4, 5} := by
  unfold CoFire w6G
  decide

/-- **Witness (6 skills, 3 coordinates, zero leakage).** Both task read-outs are exact. -/
theorem w6_readout_exact :
    stream (fun _ => 0) w6Delta {0, 1, 2} = (fun i => (i.val : ℤ) + 2) ∧
    stream (fun _ => 0) w6Delta {3, 4, 5} = (fun i => (i.val : ℤ) + 5) := by
  decide

/-- **Witness (Upper == Lower, χ = 3).** The hop colouring uses 3 colours and no proper
colouring of `w6G` fits in 2. -/
theorem w6_chi_eq_three :
    (∀ k, w6Pos k < 3) ∧
    ∀ c : Fin 6 → ℕ, Proper w6G c → (∀ k, c k < 2) → False := by
  refine ⟨fun k => Nat.mod_lt _ (by norm_num), fun c hp hc => ?_⟩
  have := bands_ge_cofire_clique w6G c hp hc {0, 1, 2} w6_cofire_task0
  have h3 : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
  omega

/-- **Countermodel (co-fire colouring alone does not silence read ports).** Under the proper
hop colouring, skill `3` (task 1, slot 0) does not fire on task 0's query, yet its band reads
skill 0's deposit `2` instead of `0`: a reader of skill 3 would fire spuriously unless the
allocator also separates read ports (`silent_band_exact`) or the gate carries a task context. -/
theorem w6_read_port_countermodel :
    Proper w6G w6Pos ∧ (3 : Fin 6) ∉ ({0, 1, 2} : Finset (Fin 6)) ∧
    bandOf 1 (0 : Fin 3) = w6Pos 3 ∧ stream (fun _ => 0) w6Delta {0, 1, 2} 0 = 2 := by
  exact ⟨w6_proper, by decide, by decide, by decide⟩

/-- **Countermodel (improper colouring).** All six skills in one band of width 1: task 0's
read-out of skill 0 is `2 + 3 + 4 = 9`, not `2`. Leakage `7` = deposits of the 2 colliders. -/
def w1Delta : Fin 6 → Vec 1 := fun k _ => (k.val : ℤ) + 2

theorem w6_improper_countermodel :
    ¬ Proper w6G (fun _ => 0) ∧
    stream (fun _ => 0) w1Delta {0, 1, 2} 0 = 9 ∧
    stream (fun _ => 0) w1Delta {0, 1, 2} 0 ≠ 0 + w1Delta 0 0 ∧
    (collisions (fun _ : Fin 6 => (0 : ℕ)) {0, 1, 2} 0).card = 2 := by
  refine ⟨?_, ?_⟩
  · unfold Proper w6G
    decide
  · decide

/-- **Witness (leakage bound attained).** Unit bank, everyone in band 0: read-out `3 = 1 + 2`. -/
theorem w6_leakage_sharp_witness :
    stream (fun _ => 0) (unitBank (d := 1) 1 (fun _ : Fin 6 => 0)) {0, 1, 2} 0 = 3 := by
  decide

end JubileeV6.M13CoFireBandColoring

#print axioms JubileeV6.M13CoFireBandColoring.band_decomposition
#print axioms JubileeV6.M13CoFireBandColoring.leakage_decomposition
#print axioms JubileeV6.M13CoFireBandColoring.colored_band_readout_exact
#print axioms JubileeV6.M13CoFireBandColoring.silent_band_exact
#print axioms JubileeV6.M13CoFireBandColoring.leakage_bound
#print axioms JubileeV6.M13CoFireBandColoring.unitBank_supported
#print axioms JubileeV6.M13CoFireBandColoring.leakage_sharp
#print axioms JubileeV6.M13CoFireBandColoring.exact_readout_forces_proper
#print axioms JubileeV6.M13CoFireBandColoring.proper_iff_exact
#print axioms JubileeV6.M13CoFireBandColoring.bands_ge_cofire_clique
#print axioms JubileeV6.M13CoFireBandColoring.hop_coloring_proper
#print axioms JubileeV6.M13CoFireBandColoring.task_packing_exact
#print axioms JubileeV6.M13CoFireBandColoring.layout_fits_iff
#print axioms JubileeV6.M13CoFireBandColoring.complete_cofire_needs_K
#print axioms JubileeV6.M13CoFireBandColoring.identity_coloring_proper
#print axioms JubileeV6.M13CoFireBandColoring.proper_of_subgraph
#print axioms JubileeV6.M13CoFireBandColoring.stream_relabel
#print axioms JubileeV6.M13CoFireBandColoring.proper_relabel
#print axioms JubileeV6.M13CoFireBandColoring.qwen_capacity_witness
#print axioms JubileeV6.M13CoFireBandColoring.qwen_private_bands_impossible
#print axioms JubileeV6.M13CoFireBandColoring.qwen_depth_449_impossible
#print axioms JubileeV6.M13CoFireBandColoring.qwen_task_packing
#print axioms JubileeV6.M13CoFireBandColoring.qwen_realizable
#print axioms JubileeV6.M13CoFireBandColoring.w6_proper
#print axioms JubileeV6.M13CoFireBandColoring.w6_supported
#print axioms JubileeV6.M13CoFireBandColoring.w6_cofire_task0
#print axioms JubileeV6.M13CoFireBandColoring.w6_cofire_task1
#print axioms JubileeV6.M13CoFireBandColoring.w6_readout_exact
#print axioms JubileeV6.M13CoFireBandColoring.w6_chi_eq_three
#print axioms JubileeV6.M13CoFireBandColoring.w6_read_port_countermodel
#print axioms JubileeV6.M13CoFireBandColoring.w6_improper_countermodel
#print axioms JubileeV6.M13CoFireBandColoring.w6_leakage_sharp_witness
