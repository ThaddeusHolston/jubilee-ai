import Mathlib

/-!
# V5-M01 — Sufficient-Statistic Read-Share (SSRS) Heads: Exact Revocable Live Pooled Transfer

Claude Stage-2 Miner V5-M01, Pillar 1. Standalone: imports only Mathlib, re-uses no Jubilee or
Stage-1 module, and restates no Stage-1 theorem verbatim.

Generalizes `V5C01.twoTier_excision` (a restriction of a concept assignment) to **additive
per-tenant sufficient statistics** in an arbitrary commutative monoid / group `M`:

* `suffStat φ` — the additive hom `Multiset X →+ M`, `m ↦ Σ_{x ∈ m} φ x` (Gram, moment, counts).
* `suffStat_pooled`, `live_head_eq_pooled` — for EVERY head `h : M → Y`,
  `h (commons + Σ_{i ∈ L} s_i) = h (statistic of the pooled multiset of commons ∪ live data)`.
* `rsState_excise` — for EVERY deletion set `Del ⊆ L` (all `2^|L|` subsets), subtracting
  `Σ_{i ∈ Del} s_i` gives the cold state `commons + Σ_{i ∈ L \ Del} s_i` exactly (`AddCommGroup`).
* `hot_eq_cold_pooled`, `hotExcise_hotCold`, `ssrs_headline` — the excised head equals the head
  cold-trained on the pooled retained data, and it factors through retained data only
  (`Hot == Cold`, `DelSHA == 0`), for every subset in `L.powerset`.
* `monoid_drop_excision` — monoid-only version (drop stored blocks; no subtraction needed).
* `merged_excisable_of_group`, `merged_not_excisable` — sharpness: merged-only storage can be
  exactly excised in a group, and NOT in the non-cancellative monoid `WithTop ℕ`.
* `hotColdT_iff`, `h1_promotion_iff`, `witness_h1_adaptive_leak` — adaptive-leakage exclusion
  (H1): a promotion gate that folds a nonzero payload permanently into the commons keeps
  `Hot == Cold` iff the gate is a function of retained data; an explicit gate reading the
  excised tenant breaks it.
* `adjSolve_normal`, `adjSolve_unique`, `ridge_exact_field` — integer-exact ridge / LDA heads
  `adj(A) b` solve the normal equations `A w = det(A) b`, and over a field equal `det(A) • A⁻¹ b`.
* `ridgeStat_gram` — the pooled ridge statistic is exactly `(Σ x xᵀ, Σ y x)`.
* `ssrs_ridge_lda_headline` — the headline instantiated at the ridge and LDA heads.
* `witness_*` — explicit non-degenerate integer instance (3 tenants + commons, `d = 2`):
  live ridge head `(51, -7)` classifies tenant 0's test point correctly (score `-58`), the
  isolated bank head `(1, 1)` does not (score `0`); excising tenant 1 gives exactly the cold head
  `(17, -3)`; the live LDA head `(21, 0)` is correct (score `-315`) while tenant 0's isolated LDA
  head is the zero vector.

Standard axioms only; see the `#print axioms` audit at the end.
-/

set_option autoImplicit false

namespace V5M01

open Finset Matrix

/-! ## Part I. Generic additive read-share calculus -/

section Generic

variable {τ X M Y : Type*}

/-- Sufficient statistic of a multiset of samples: the additive hom `m ↦ Σ_{x ∈ m} φ x`. -/
def suffStat [AddCommMonoid M] (φ : X → M) : Multiset X →+ M :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom φ)

theorem suffStat_apply [AddCommMonoid M] (φ : X → M) (m : Multiset X) :
    suffStat φ m = (m.map φ).sum := rfl

/-- Read-share state: commons statistic plus the statistics of the live tenants `L`. -/
def rsState [AddCommMonoid M] (c : M) (s : τ → M) (L : Finset τ) : M := c + ∑ i ∈ L, s i

/-- Pooled data of the commons `C` and the live tenants `L` (order-free multiset union). -/
def pooled (C : Multiset X) (D : τ → Multiset X) (L : Finset τ) : Multiset X :=
  C + ∑ i ∈ L, D i

/-- The statistic of the pooled data is the read-share state. -/
theorem suffStat_pooled [AddCommMonoid M] (φ : X → M) (C : Multiset X) (D : τ → Multiset X)
    (L : Finset τ) :
    suffStat φ (pooled C D L) = rsState (suffStat φ C) (fun i => suffStat φ (D i)) L := by
  simp only [pooled, rsState, map_add, map_sum]

/-- **Live == pooled.** For every head `h`, the live read-share head equals the head trained on
the pooled data of the commons and all live tenants. -/
theorem live_head_eq_pooled [AddCommMonoid M] (φ : X → M) (h : M → Y) (C : Multiset X)
    (D : τ → Multiset X) (L : Finset τ) :
    h (rsState (suffStat φ C) (fun i => suffStat φ (D i)) L) = h (suffStat φ (pooled C D L)) := by
  rw [suffStat_pooled]

variable [DecidableEq τ]

/-- **Monoid excision (drop-only).** With per-tenant blocks stored, dropping the blocks of `Del`
gives the head cold-trained on the retained pooled data; no subtraction is needed. -/
theorem monoid_drop_excision [AddCommMonoid M] (φ : X → M) (h : M → Y) (C : Multiset X)
    (D : τ → Multiset X) (L Del : Finset τ) :
    h (rsState (suffStat φ C) (fun i => suffStat φ (D i)) (L \ Del)) =
      h (suffStat φ (pooled C D (L \ Del))) :=
  live_head_eq_pooled φ h C D (L \ Del)

/-- **Subtractive excision, any deletion subset.** -/
theorem rsState_excise [AddCommGroup M] (c : M) (s : τ → M) {L Del : Finset τ}
    (hsub : Del ⊆ L) :
    rsState c s L - ∑ i ∈ Del, s i = rsState c s (L \ Del) := by
  unfold rsState
  rw [← Finset.sum_sdiff hsub]
  abel

/-- Hot post-excision head: subtract the statistics of `Del` from the live state, then apply `h`. -/
def hotExcise [AddCommGroup M] (φ : X → M) (h : M → Y) (C : Multiset X) (L Del : Finset τ)
    (D : τ → Multiset X) : Y :=
  h (rsState (suffStat φ C) (fun i => suffStat φ (D i)) L - ∑ i ∈ Del, suffStat φ (D i))

/-- **Hot == cold pooled retrain.** -/
theorem hot_eq_cold_pooled [AddCommGroup M] (φ : X → M) (h : M → Y) (C : Multiset X)
    {L Del : Finset τ} (hsub : Del ⊆ L) (D : τ → Multiset X) :
    hotExcise φ h C L Del D = h (suffStat φ (pooled C D (L \ Del))) := by
  unfold hotExcise
  rw [rsState_excise _ _ hsub, suffStat_pooled]

/-- Exact `Hot == Cold` on tenant-data worlds: the post-excision value is a function of the data
of the retained tenants `R` alone (`DelSHA == 0` against that cold trainer). -/
def HotColdT (R : Finset τ) (post : (τ → Multiset X) → Y) : Prop :=
  ∃ cold : ((i : R) → Multiset X) → Y, ∀ D, post D = cold (fun i => D i.1)

/-- Factorization criterion: `Hot == Cold` iff the value is invariant under every change of the
excised tenants' data. -/
theorem hotColdT_iff (R : Finset τ) (post : (τ → Multiset X) → Y) :
    HotColdT R post ↔ ∀ D D' : τ → Multiset X, (∀ i ∈ R, D i = D' i) → post D = post D' := by
  constructor
  · rintro ⟨cold, hc⟩ D D' hag
    rw [hc D, hc D']
    congr 1
    funext i
    exact hag i.1 i.2
  · intro hf
    refine ⟨fun d => post (fun i => if hi : i ∈ R then d ⟨i, hi⟩ else 0), fun D => hf _ _ ?_⟩
    intro i hi
    simp [hi]

/-- The subtractively excised SSRS head is `Hot == Cold` w.r.t. the retained tenants. -/
theorem hotExcise_hotCold [AddCommGroup M] (φ : X → M) (h : M → Y) (C : Multiset X)
    {L Del : Finset τ} (hsub : Del ⊆ L) :
    HotColdT (L \ Del) (hotExcise φ h C L Del) := by
  refine ⟨fun d => h (suffStat φ C + ∑ i ∈ (L \ Del).attach, suffStat φ (d i)), fun D => ?_⟩
  rw [hot_eq_cold_pooled φ h C hsub D, suffStat_pooled]
  simp only [rsState]
  rw [Finset.sum_attach (L \ Del) (fun i => suffStat φ (D i))]

/-- **SSRS headline.** Live read-share head == pooled head; and for EVERY deletion subset
`Del ∈ L.powerset` (all `2^|L|`), subtractive excision == cold pooled retrain on `L \ Del`,
and the excised head factors through retained data (`Hot == Cold`). -/
theorem ssrs_headline [AddCommGroup M] (φ : X → M) (h : M → Y) (C : Multiset X)
    (D : τ → Multiset X) (L : Finset τ) :
    h (rsState (suffStat φ C) (fun i => suffStat φ (D i)) L) = h (suffStat φ (pooled C D L)) ∧
    ∀ Del ∈ L.powerset,
      hotExcise φ h C L Del D = h (suffStat φ (pooled C D (L \ Del))) ∧
      HotColdT (L \ Del) (hotExcise φ h C L Del) := by
  refine ⟨live_head_eq_pooled φ h C D L, fun Del hDel => ?_⟩
  have hsub := Finset.mem_powerset.mp hDel
  exact ⟨hot_eq_cold_pooled φ h C hsub D, hotExcise_hotCold φ h C hsub⟩

/-- Bit-exact state form (`h = id`): every deletion subset gives the cold state itself. -/
theorem ssrs_state_bitexact [AddCommGroup M] (φ : X → M) (C : Multiset X)
    (D : τ → Multiset X) (L : Finset τ) :
    ∀ Del ∈ L.powerset,
      rsState (suffStat φ C) (fun i => suffStat φ (D i)) L - ∑ i ∈ Del, suffStat φ (D i) =
        suffStat φ (pooled C D (L \ Del)) := fun _Del hDel =>
  hot_eq_cold_pooled φ id C (Finset.mem_powerset.mp hDel) D

end Generic

/-! ## Part II. Sharpness: cancellation is what makes merged-only excision exact -/

section Sharp

/-- In any commutative group, merged-only storage is exactly excisable (subtract). -/
theorem merged_excisable_of_group {M : Type*} [AddCommGroup M] :
    ∃ ex : M → M → M, ∀ a s, ex (a + s) s = a :=
  ⟨fun t s => t - s, fun a s => add_sub_cancel_right a s⟩

/-- **Countermodel.** In the non-cancellative commutative monoid `WithTop ℕ`, no excision map can
recover the retained part from the merged state: `0 + ⊤ = 1 + ⊤`. -/
theorem merged_not_excisable :
    ¬ ∃ ex : WithTop ℕ → WithTop ℕ → WithTop ℕ, ∀ a s, ex (a + s) s = a := by
  rintro ⟨ex, hex⟩
  have h0 := hex 0 ⊤
  have h1 := hex 1 ⊤
  rw [WithTop.add_top] at h0 h1
  rw [h0] at h1
  exact absurd h1 (by decide)

end Sharp

/-! ## Part III. Adaptive-leakage exclusion (H1) -/

section H1

variable {τ X M Y : Type*} [DecidableEq τ]

/-- Post-excision value under a promotion gate `γ`: if `γ` fires, the payload `a` is folded
permanently into the commons and is never subtracted at excision. -/
def promoPost [AddCommGroup M] (h : M → Y) (γ : (τ → Multiset X) → Bool) (a : M)
    (base : (τ → Multiset X) → M) (D : τ → Multiset X) : Y :=
  h ((if γ D then a else 0) + base D)

/-- **H1, exact.** With an injective head, a nonzero payload and an exactly revocable base, the
promoted system is `Hot == Cold` iff the gate depends on retained data only. -/
theorem h1_promotion_iff [AddCommGroup M] (R : Finset τ) (h : M → Y)
    (hinj : Function.Injective h) (γ : (τ → Multiset X) → Bool) {a : M} (ha : a ≠ 0)
    (base : (τ → Multiset X) → M) (hbase : HotColdT R base) :
    HotColdT R (promoPost h γ a base) ↔
      ∀ D D' : τ → Multiset X, (∀ i ∈ R, D i = D' i) → γ D = γ D' := by
  rw [hotColdT_iff] at hbase ⊢
  constructor
  · intro hp D D' hag
    have e := hinj (hp D D' hag)
    rw [hbase D D' hag] at e
    have e2 := add_right_cancel e
    cases hD : γ D <;> cases hD' : γ D' <;> simp_all
  · intro hg D D' hag
    simp only [promoPost, hg D D' hag, hbase D D' hag]

/-- Retained base for the H1 witness: tenant 0's sum (tenant 1 is the excised tenant). -/
def baseW (D : Fin 2 → Multiset ℤ) : ℤ := (D 0).sum

/-- Adaptive gate: promotes when the excised tenant 1's data has positive sum (violates H1). -/
def gateAdaptive (D : Fin 2 → Multiset ℤ) : Bool := decide (0 < (D 1).sum)

/-- Gate reading only retained data (satisfies H1 for this excision). -/
def gateRetained (D : Fin 2 → Multiset ℤ) : Bool := decide (0 < (D 0).sum)

/-- **H1 witness (non-degenerate).** A one-bit adaptive promotion of payload `5` that reads the
excised tenant breaks `Hot == Cold`; the same promotion gated on retained data keeps it. -/
theorem witness_h1_adaptive_leak :
    ¬ HotColdT ({0} : Finset (Fin 2)) (promoPost id gateAdaptive (5 : ℤ) baseW) ∧
    HotColdT ({0} : Finset (Fin 2)) (promoPost id gateRetained (5 : ℤ) baseW) := by
  have hb : HotColdT ({0} : Finset (Fin 2)) baseW := by
    rw [hotColdT_iff]
    intro D D' hag
    simp [baseW, hag 0 (by simp)]
  refine ⟨?_, ?_⟩
  · rw [h1_promotion_iff _ id Function.injective_id _ (by decide) baseW hb]
    intro hg
    have := hg (fun _ => 0) (fun i => if i = 0 then 0 else {1}) (by
      intro i hi
      simp at hi
      simp [hi])
    simp [gateAdaptive] at this
  · rw [h1_promotion_iff _ id Function.injective_id _ (by decide) baseW hb]
    intro D D' hag
    simp [gateRetained, hag 0 (by simp)]

end H1

/-! ## Part IV. Integer-exact ridge and LDA heads on (Gram, moment) statistics -/

section Heads

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]

/-- Exact division-free solve `adj(A) b`. -/
def adjSolve (A : Matrix n n K) (b : n → K) : n → K := A.adjugate *ᵥ b

/-- `adj(A) b` solves the normal equations scaled by `det A`. -/
theorem adjSolve_normal (A : Matrix n n K) (b : n → K) :
    A *ᵥ adjSolve A b = A.det • b := by
  rw [adjSolve, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Every solution `w` of `A w = b` satisfies `det(A) • w = adj(A) b`. -/
theorem adjSolve_unique (A : Matrix n n K) (b w : n → K) (hw : A *ᵥ w = b) :
    A.det • w = adjSolve A b := by
  rw [adjSolve, ← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- Ridge statistic of one labelled sample `(x, y)`: `(x xᵀ, y x)`. -/
def ridgeStat (p : (n → K) × K) : Matrix n n K × (n → K) := (vecMulVec p.1 p.1, p.2 • p.1)

/-- Integer-exact ridge head `adj(G + λ I) b` (`= det · (G + λ I)⁻¹ b` over a field). -/
def ridgeHead (lam : K) (st : Matrix n n K × (n → K)) : n → K :=
  adjSolve (st.1 + lam • (1 : Matrix n n K)) st.2

omit [Fintype n] [DecidableEq n] in
/-- The pooled ridge statistic is exactly `(Σ x xᵀ, Σ y x)`. -/
theorem ridgeStat_gram (m : Multiset ((n → K) × K)) :
    suffStat ridgeStat m =
      ((m.map fun p => vecMulVec p.1 p.1).sum, (m.map fun p => p.2 • p.1).sum) := by
  induction m using Multiset.induction_on with
  | empty => simp [suffStat_apply]; rfl
  | cons p m ih =>
    rw [suffStat_apply] at ih
    simp only [suffStat_apply, Multiset.map_cons, Multiset.sum_cons, ih]
    rfl

/-- Ridge head solves `(G + λ I) w = det(G + λ I) b`. -/
theorem ridgeHead_solves (lam : K) (st : Matrix n n K × (n → K)) :
    (st.1 + lam • (1 : Matrix n n K)) *ᵥ ridgeHead lam st =
      (st.1 + lam • (1 : Matrix n n K)).det • st.2 :=
  adjSolve_normal _ _

/-- Over a field with `det ≠ 0`, the ridge solution is `det⁻¹ • ridgeHead`: the integer head is
the exact ridge head up to the positive/negative scalar `det`. -/
theorem ridge_exact_field {F : Type*} [Field F] (lam : F) (st : Matrix n n F × (n → F))
    (hdet : (st.1 + lam • (1 : Matrix n n F)).det ≠ 0) (w : n → F)
    (hw : (st.1 + lam • (1 : Matrix n n F)) *ᵥ w = st.2) :
    w = ((st.1 + lam • (1 : Matrix n n F)).det)⁻¹ • ridgeHead lam st := by
  rw [ridgeHead, ← adjSolve_unique _ _ w hw, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- LDA statistic of one sample `(x, label)`: `(x xᵀ, n₊, n₋, s₊, s₋)`. -/
def ldaStat (p : (n → K) × Bool) : Matrix n n K × K × K × (n → K) × (n → K) :=
  if p.2 then (vecMulVec p.1 p.1, 1, 0, p.1, 0) else (vecMulVec p.1 p.1, 0, 1, 0, p.1)

/-- Scaled within-class scatter `n₊ n₋ Σ_W = n₊ n₋ G − n₋ s₊ s₊ᵀ − n₊ s₋ s₋ᵀ`. -/
def ldaScatter (st : Matrix n n K × K × K × (n → K) × (n → K)) : Matrix n n K :=
  (st.2.1 * st.2.2.1) • st.1 - st.2.2.1 • vecMulVec st.2.2.2.1 st.2.2.2.1 -
    st.2.1 • vecMulVec st.2.2.2.2 st.2.2.2.2

/-- Scaled class-mean difference `n₊ n₋ (μ₊ − μ₋) = n₋ s₊ − n₊ s₋`. -/
def ldaDir (st : Matrix n n K × K × K × (n → K) × (n → K)) : n → K :=
  st.2.2.1 • st.2.2.2.1 - st.2.1 • st.2.2.2.2

/-- Integer-exact shrinkage-LDA head `adj(n₊n₋Σ_W + λ I)(n₋ s₊ − n₊ s₋)`. -/
def ldaHead (lam : K) (st : Matrix n n K × K × K × (n → K) × (n → K)) : n → K :=
  adjSolve (ldaScatter st + lam • (1 : Matrix n n K)) (ldaDir st)

/-- LDA head solves its scaled normal equations. -/
theorem ldaHead_solves (lam : K) (st : Matrix n n K × K × K × (n → K) × (n → K)) :
    (ldaScatter st + lam • (1 : Matrix n n K)) *ᵥ ldaHead lam st =
      (ldaScatter st + lam • (1 : Matrix n n K)).det • ldaDir st :=
  adjSolve_normal _ _

/-- **SSRS headline for ridge AND LDA.** Both live heads equal their pooled heads, and both are
exactly excisable for every deletion subset, with `Hot == Cold`. -/
theorem ssrs_ridge_lda_headline {τ : Type*} [DecidableEq τ] (lam : K)
    (Cr : Multiset ((n → K) × K)) (Dr : τ → Multiset ((n → K) × K))
    (Cl : Multiset ((n → K) × Bool)) (Dl : τ → Multiset ((n → K) × Bool)) (L : Finset τ) :
    (ridgeHead lam (rsState (suffStat ridgeStat Cr) (fun i => suffStat ridgeStat (Dr i)) L) =
        ridgeHead lam (suffStat ridgeStat (pooled Cr Dr L)) ∧
      ∀ Del ∈ L.powerset,
        hotExcise ridgeStat (ridgeHead lam) Cr L Del Dr =
          ridgeHead lam (suffStat ridgeStat (pooled Cr Dr (L \ Del))) ∧
        HotColdT (L \ Del) (hotExcise ridgeStat (ridgeHead lam) Cr L Del)) ∧
    (ldaHead lam (rsState (suffStat ldaStat Cl) (fun i => suffStat ldaStat (Dl i)) L) =
        ldaHead lam (suffStat ldaStat (pooled Cl Dl L)) ∧
      ∀ Del ∈ L.powerset,
        hotExcise ldaStat (ldaHead lam) Cl L Del Dl =
          ldaHead lam (suffStat ldaStat (pooled Cl Dl (L \ Del))) ∧
        HotColdT (L \ Del) (hotExcise ldaStat (ldaHead lam) Cl L Del)) :=
  ⟨ssrs_headline ridgeStat (ridgeHead lam) Cr Dr L, ssrs_headline ldaStat (ldaHead lam) Cl Dl L⟩

/-- Explicit `2 × 2` form of `adjSolve` (used to evaluate the witness). -/
theorem adjSolve_fin_two (A : Matrix (Fin 2) (Fin 2) K) (b : Fin 2 → K) :
    adjSolve A b = ![A 1 1 * b 0 - A 0 1 * b 1, -(A 1 0 * b 0) + A 0 0 * b 1] := by
  ext i
  fin_cases i <;>
    simp [adjSolve, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg]

end Heads

/-! ## Part V. Explicit non-degenerate realizability witness -/

section Witness

/-- Commons data: one consented labelled sample. -/
def wC : Multiset ((Fin 2 → ℤ) × ℤ) := {(![3, 1], 1)}

/-- Three revocable tenants (feature, bias coordinate), labels `±1`. -/
def wD : Fin 3 → Multiset ((Fin 2 → ℤ) × ℤ) :=
  ![{(![1, 1], 1)}, {(![-2, 1], -1), (![2, 1], 1)}, {(![-1, 1], -1)}]

/-- Tenant 0's held-out test point (label `-1`). -/
def wX : Fin 2 → ℤ := ![-1, 1]

/-- The same instance with Boolean labels for LDA (`true` ↔ `+1`). -/
def wCl : Multiset ((Fin 2 → ℤ) × Bool) := {(![3, 1], true)}

def wDl : Fin 3 → Multiset ((Fin 2 → ℤ) × Bool) :=
  ![{(![1, 1], true)}, {(![-2, 1], false), (![2, 1], true)}, {(![-1, 1], false)}]

theorem witness_stats :
    suffStat ridgeStat (pooled wC wD Finset.univ) = (!![19, 3; 3, 5], ![9, 1]) ∧
    suffStat ridgeStat (wD 0) = (!![1, 1; 1, 1], ![1, 1]) ∧
    suffStat ridgeStat (pooled wC wD {0, 2}) = (!![11, 3; 3, 3], ![5, 1]) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [ridgeStat_gram, pooled, wC, wD, Fin.sum_univ_three] <;> decide

/-- Every block of the witness is nonzero (no degenerate tenant, nonzero commons). -/
theorem witness_blocks_nonzero :
    suffStat ridgeStat wC ≠ 0 ∧ ∀ i, suffStat ridgeStat (wD i) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simp only [ridgeStat_gram, wC]; decide
  · intro i; fin_cases i <;> simp only [ridgeStat_gram, wD] <;> decide

/-- **Live transfer witness.** The live read-share ridge head (`λ = 1`) is `(51, -7)` with
`det = 111 > 0` and classifies tenant 0's test point correctly (score `-58 < 0`); tenant 0's
isolated bank head is `(1, 1)` and does not (score `0`). -/
theorem witness_live_transfer :
    ridgeHead (1 : ℤ) (suffStat ridgeStat (pooled wC wD Finset.univ)) = ![51, -7] ∧
    ((!![19, 3; 3, 5] : Matrix (Fin 2) (Fin 2) ℤ) + (1 : ℤ) • 1).det = 111 ∧
    wX ⬝ᵥ ridgeHead (1 : ℤ) (suffStat ridgeStat (pooled wC wD Finset.univ)) = -58 ∧
    ridgeHead (1 : ℤ) (suffStat ridgeStat (wD 0)) = ![1, 1] ∧
    wX ⬝ᵥ ridgeHead (1 : ℤ) (suffStat ridgeStat (wD 0)) = 0 := by
  obtain ⟨h1, h2, -⟩ := witness_stats
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, ridgeHead, adjSolve_fin_two]; decide
  · rw [Matrix.det_fin_two]; decide
  · rw [h1, ridgeHead, adjSolve_fin_two]; decide
  · rw [h2, ridgeHead, adjSolve_fin_two]; decide
  · rw [h2, ridgeHead, adjSolve_fin_two]; decide

/-- **Excision witness.** Subtracting tenant 1 from the live state gives exactly the cold head
`(17, -3)` trained on commons + tenants `{0, 2}` (still correct, score `-20`), which differs from
the live head `(51, -7)`: the read-share transfer of tenant 1 vanishes on excision. -/
theorem witness_excise_tenant1 :
    hotExcise ridgeStat (ridgeHead (1 : ℤ)) wC Finset.univ {1} wD =
      ridgeHead (1 : ℤ) (suffStat ridgeStat (pooled wC wD {0, 2})) ∧
    ridgeHead (1 : ℤ) (suffStat ridgeStat (pooled wC wD {0, 2})) = ![17, -3] ∧
    wX ⬝ᵥ ridgeHead (1 : ℤ) (suffStat ridgeStat (pooled wC wD {0, 2})) = -20 ∧
    ridgeHead (1 : ℤ) (suffStat ridgeStat (pooled wC wD {0, 2})) ≠
      ridgeHead (1 : ℤ) (suffStat ridgeStat (pooled wC wD Finset.univ)) := by
  obtain ⟨h1, -, h3⟩ := witness_stats
  have e : (Finset.univ : Finset (Fin 3)) \ {1} = {0, 2} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hot_eq_cold_pooled _ _ _ (Finset.subset_univ _), e]
  · rw [h3, ridgeHead, adjSolve_fin_two]; decide
  · rw [h3, ridgeHead, adjSolve_fin_two]; decide
  · rw [h1, h3, ridgeHead, ridgeHead, adjSolve_fin_two, adjSolve_fin_two]; decide

/-- **All `2^3 = 8` deletion subsets** of the witness are exactly `Hot == Cold`, for both heads. -/
theorem witness_all_subsets :
    ∀ Del ∈ (Finset.univ : Finset (Fin 3)).powerset,
      (hotExcise ridgeStat (ridgeHead (1 : ℤ)) wC Finset.univ Del wD =
          ridgeHead (1 : ℤ) (suffStat ridgeStat (pooled wC wD (Finset.univ \ Del))) ∧
        HotColdT (Finset.univ \ Del) (hotExcise ridgeStat (ridgeHead (1 : ℤ)) wC Finset.univ Del)) ∧
      (hotExcise ldaStat (ldaHead (1 : ℤ)) wCl Finset.univ Del wDl =
          ldaHead (1 : ℤ) (suffStat ldaStat (pooled wCl wDl (Finset.univ \ Del))) ∧
        HotColdT (Finset.univ \ Del) (hotExcise ldaStat (ldaHead (1 : ℤ)) wCl Finset.univ Del)) :=
  fun Del hDel =>
    ⟨(ssrs_headline ridgeStat (ridgeHead (1 : ℤ)) wC wD Finset.univ).2 Del hDel,
     (ssrs_headline ldaStat (ldaHead (1 : ℤ)) wCl wDl Finset.univ).2 Del hDel⟩

/-- **LDA witness.** The live LDA statistic is `(n₊, n₋) = (3, 2)`, `s₊ = (6, 3)`,
`s₋ = (-3, 2)`; the live LDA head is `(21, 0)` and the midpoint rule scores tenant 0's test
point `-315 < 0` (correct). Tenant 0 alone has a single class: its isolated LDA head is `0`. -/
theorem witness_lda :
    ldaHead (1 : ℤ) (suffStat ldaStat (pooled wCl wDl Finset.univ)) = ![21, 0] ∧
    (2 * 3 * 2 : ℤ) * (wX ⬝ᵥ ![21, 0]) - (![21, 0] ⬝ᵥ (2 • ![6, 3] + 3 • ![-3, 2])) = -315 ∧
    ldaHead (1 : ℤ) (suffStat ldaStat (wDl 0)) = 0 := by
  refine ⟨?_, by decide, ?_⟩
  · rw [ldaHead, adjSolve_fin_two]
    simp only [suffStat_apply, pooled, wCl, wDl, Fin.sum_univ_three]
    decide
  · rw [ldaHead, adjSolve_fin_two]
    simp only [suffStat_apply, wDl]
    decide

end Witness

end V5M01

/-! ## Axiom audit -/
#print axioms V5M01.ssrs_headline
#print axioms V5M01.ssrs_ridge_lda_headline
#print axioms V5M01.merged_not_excisable
#print axioms V5M01.h1_promotion_iff
#print axioms V5M01.witness_h1_adaptive_leak
#print axioms V5M01.ridge_exact_field
#print axioms V5M01.witness_live_transfer
#print axioms V5M01.witness_excise_tenant1
#print axioms V5M01.witness_all_subsets
#print axioms V5M01.witness_lda
