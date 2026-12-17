import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# V5-M15 — Paraphrase-Equivariant Orthonormal Quotient Routing & Protected Polarity Foil Bounds

Jubilee AI v5.0 · Operation Complete Horizon · Stage-2 miner V5-M15 (Claude, Pillar 3).

Generalises the Stage-1 seed `resid_coset_invariant` (V5-C03: coordinate subspace, `List Int`)
to an ARBITRARY orthonormal frame in an arbitrary real inner-product space, with a bridge to
matrix frames `U : Matrix (Fin d) (Fin r) ℝ`, `Uᵀ * U = 1`, acting on `EuclideanSpace ℝ (Fin d)`.

* §1 Frame calculus: tangent projector `tproj`, quotient map `qmap = I − UUᵀ`, residual.
* §2 Coset invariance (`resid_coset_invariant_frame`) and its converse: `qmap` is a
  maximal invariant (`qmap_eq_iff_coset`).
* §3 Quotient-nearest routing over many skills is invariant under the paraphrase submodule
  `⋂ₖ span(Uₖ)` (`route_invariant`, `wins_invariant`).
* §4 Summed residuals = Gaussian profile log-likelihood (`profile_isGreatest`), and the
  profile LLR between two affine manifolds is `(ΣRⱼ − ΣRₖ)/(2σ²)` (`profile_llr`).
* §5 Winner stability under near-tangent edits with a strict `2ε` unsquared gap
  (`winner_stable`, `admission_stable`) and sharpness of the constant (`gap_two_eps_sharp`).
* §6 Protected polarity foils: separation when `‖Q n‖ > 2ε` (`foil_protected`), exact
  collision when the quotient is over-wide (`foil_collision`, `foil_no_router`).
* §7 Matrix bridge + concrete non-axis realizability witnesses in ℝ³.
-/

set_option autoImplicit false

namespace V5M15

open scoped InnerProductSpace
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## §1 Frame calculus -/

section Frame

variable {r : ℕ}

/-- Frame synthesis `U a = Σᵢ aᵢ uᵢ`. -/
noncomputable def frame (u : Fin r → E) (a : Fin r → ℝ) : E := ∑ i, a i • u i

/-- Frame analysis `Uᵀ x = (⟪uᵢ, x⟫)ᵢ`. -/
noncomputable def coef (u : Fin r → E) (x : E) : Fin r → ℝ := fun i => ⟪u i, x⟫_ℝ

/-- Tangent projector `UUᵀ x`. -/
noncomputable def tproj (u : Fin r → E) (x : E) : E := frame u (coef u x)

/-- Quotient map `(I − UUᵀ) x`, the orthogonal residual vector. -/
noncomputable def qmap (u : Fin r → E) (x : E) : E := x - tproj u x

/-- Residual energy of `x` to the affine skill manifold `μ + span(U)`. -/
noncomputable def resid (u : Fin r → E) (μ x : E) : ℝ := ‖qmap u (x - μ)‖ ^ 2

/-- Unsquared quotient distance. -/
noncomputable def qdist (u : Fin r → E) (μ x : E) : ℝ := ‖qmap u (x - μ)‖

theorem frame_add (u : Fin r → E) (a b : Fin r → ℝ) :
    frame u (a + b) = frame u a + frame u b := by
  simp [frame, add_smul, Finset.sum_add_distrib]

theorem frame_sub (u : Fin r → E) (a b : Fin r → ℝ) :
    frame u (a - b) = frame u a - frame u b := by
  simp [frame, sub_smul, Finset.sum_sub_distrib]

theorem frame_zero (u : Fin r → E) : frame u 0 = 0 := by
  simp [frame]

theorem coef_add (u : Fin r → E) (x y : E) : coef u (x + y) = coef u x + coef u y := by
  funext i; simp [coef, inner_add_right]

theorem coef_sub (u : Fin r → E) (x y : E) : coef u (x - y) = coef u x - coef u y := by
  funext i; simp [coef, inner_sub_right]

theorem qmap_add (u : Fin r → E) (x y : E) : qmap u (x + y) = qmap u x + qmap u y := by
  simp only [qmap, tproj, coef_add, frame_add]; abel

theorem qmap_sub (u : Fin r → E) (x y : E) : qmap u (x - y) = qmap u x - qmap u y := by
  simp only [qmap, tproj, coef_sub, frame_sub]; abel

variable {u : Fin r → E}

/-- Analysis after synthesis is the identity: `Uᵀ U = I`. -/
theorem coef_frame (hu : Orthonormal ℝ u) (a : Fin r → ℝ) : coef u (frame u a) = a := by
  funext i
  exact hu.inner_right_fintype a i

/-- The quotient map kills the tangent space. -/
theorem qmap_frame (hu : Orthonormal ℝ u) (a : Fin r → ℝ) : qmap u (frame u a) = 0 := by
  simp [qmap, tproj, coef_frame hu]

/-- The residual is orthogonal to every frame vector. -/
theorem coef_qmap (hu : Orthonormal ℝ u) (x : E) : coef u (qmap u x) = 0 := by
  rw [qmap, coef_sub]
  simp [tproj, coef_frame hu]

theorem inner_frame_qmap (hu : Orthonormal ℝ u) (a : Fin r → ℝ) (x : E) :
    ⟪frame u a, qmap u x⟫_ℝ = 0 := by
  have h := coef_qmap hu x
  simp only [frame, sum_inner, inner_smul_left]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hi : ⟪u i, qmap u x⟫_ℝ = 0 := congrFun h i
  simp [hi]

/-- Pythagoras across the quotient decomposition. -/
theorem norm_sq_split (hu : Orthonormal ℝ u) (a : Fin r → ℝ) (x : E) :
    ‖qmap u x + frame u a‖ ^ 2 = ‖qmap u x‖ ^ 2 + ‖frame u a‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_comm, inner_frame_qmap hu]
  ring

theorem decomp (x : E) : x = qmap u x + tproj u x := by
  simp [qmap]

/-- The quotient map is non-expansive. -/
theorem qmap_norm_le (hu : Orthonormal ℝ u) (x : E) : ‖qmap u x‖ ≤ ‖x‖ := by
  have h : ‖x‖ ^ 2 = ‖qmap u x‖ ^ 2 + ‖tproj u x‖ ^ 2 := by
    conv_lhs => rw [decomp (u := u) x]
    exact norm_sq_split hu _ x
  have h0 : 0 ≤ ‖tproj u x‖ ^ 2 := by positivity
  have h1 : 0 ≤ ‖qmap u x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

end Frame

/-! ## §2 Coset invariance for an arbitrary orthonormal frame -/

section Coset

variable {r : ℕ} {u : Fin r → E}

/-- **Paraphrase equivariance (general frame).** The residual vector is constant on cosets
`x + span(U)`: it descends to the quotient `E ⧸ span(U)`. -/
theorem qmap_coset (hu : Orthonormal ℝ u) (x : E) (a : Fin r → ℝ) :
    qmap u (x + frame u a) = qmap u x := by
  rw [qmap_add, qmap_frame hu, add_zero]

/-- **`resid_coset_invariant` for an arbitrary orthonormal frame and any affine centre.** -/
theorem resid_coset_invariant_frame (hu : Orthonormal ℝ u) (μ x : E) (a : Fin r → ℝ) :
    resid u μ (x + frame u a) = resid u μ x := by
  have : x + frame u a - μ = (x - μ) + frame u a := by abel
  rw [resid, resid, this, qmap_coset hu]

/-- **Maximal invariance.** Two points have the same residual vector iff they differ by a
paraphrase translation, so `qmap` separates every pair of distinct cosets. -/
theorem qmap_eq_iff_coset (hu : Orthonormal ℝ u) (x y : E) :
    qmap u x = qmap u y ↔ ∃ a : Fin r → ℝ, y = x + frame u a := by
  constructor
  · intro h
    refine ⟨coef u (y - x), ?_⟩
    have h0 : qmap u (y - x) = 0 := by rw [qmap_sub, h, sub_self]
    have h1 : y - x = tproj u (y - x) := by
      have := decomp (u := u) (y - x)
      rw [h0, zero_add] at this
      exact this
    have h2 : y = x + (y - x) := by abel
    exact h2.trans (congrArg (x + ·) h1)
  · rintro ⟨a, rfl⟩
    exact (qmap_coset hu x a).symm

/-- Nearest-point identity: distance² to any point of `μ + span(U)` splits into residual
energy plus a tangent displacement. -/
theorem dist_sq_affine (hu : Orthonormal ℝ u) (μ x : E) (a : Fin r → ℝ) :
    ‖x - (μ + frame u a)‖ ^ 2 = resid u μ x + ‖frame u (coef u (x - μ) - a)‖ ^ 2 := by
  have h : x - (μ + frame u a) = qmap u (x - μ) + frame u (coef u (x - μ) - a) := by
    rw [frame_sub]
    simp only [qmap, tproj]
    abel
  rw [h, norm_sq_split hu, resid]

theorem resid_le_dist_sq (hu : Orthonormal ℝ u) (μ x : E) (a : Fin r → ℝ) :
    resid u μ x ≤ ‖x - (μ + frame u a)‖ ^ 2 := by
  rw [dist_sq_affine hu]
  have : 0 ≤ ‖frame u (coef u (x - μ) - a)‖ ^ 2 := by positivity
  linarith

theorem resid_attained (hu : Orthonormal ℝ u) (μ x : E) :
    ‖x - (μ + frame u (coef u (x - μ)))‖ ^ 2 = resid u μ x := by
  rw [dist_sq_affine hu, sub_self, frame_zero]
  simp

end Coset

/-! ## §3 Quotient-nearest routing is invariant under the paraphrase subgroup -/

section Routing

variable {ι : Type*} {r : ι → ℕ}

/-- The paraphrase subgroup: translations tangent to EVERY skill manifold, `⋂ₖ span(Uₖ)`. -/
noncomputable def paraphrase (u : (k : ι) → Fin (r k) → E) : Submodule ℝ E :=
  ⨅ k, Submodule.span ℝ (Set.range (u k))

/-- Score vector of all skills. -/
noncomputable def score (u : (k : ι) → Fin (r k) → E) (μ : ι → E) (x : E) : ι → ℝ :=
  fun k => resid (u k) (μ k) x

theorem mem_span_frame {n : ℕ} {w : Fin n → E} {v : E}
    (hv : v ∈ Submodule.span ℝ (Set.range w)) : ∃ a : Fin n → ℝ, v = frame w a := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  exact ⟨c, hc.symm⟩

variable {u : (k : ι) → Fin (r k) → E}

/-- Every skill score is invariant under the paraphrase subgroup. -/
theorem score_invariant (hu : ∀ k, Orthonormal ℝ (u k)) (μ : ι → E) (x v : E)
    (hv : v ∈ paraphrase u) : score u μ (x + v) = score u μ x := by
  funext k
  have hvk : v ∈ Submodule.span ℝ (Set.range (u k)) := by
    have := (Submodule.mem_iInf (fun k => Submodule.span ℝ (Set.range (u k)))).mp hv k
    exact this
  obtain ⟨a, rfl⟩ := mem_span_frame hvk
  exact resid_coset_invariant_frame (hu k) (μ k) x a

/-- **Routing invariance.** ANY router that reads only the score vector (argmin, gapped
argmin, abstaining argmin, …) gives the same output on all paraphrase translates. -/
theorem route_invariant {β : Type*} (ρ : (ι → ℝ) → β) (hu : ∀ k, Orthonormal ℝ (u k))
    (μ : ι → E) (x v : E) (hv : v ∈ paraphrase u) :
    ρ (score u μ (x + v)) = ρ (score u μ x) := by
  rw [score_invariant hu μ x v hv]

/-- Strict gapped quotient-nearest winner. -/
def wins (s : ι → ℝ) (k : ι) (γ : ℝ) : Prop := ∀ j, j ≠ k → s k + γ < s j

theorem wins_unique (s : ι → ℝ) (k k' : ι) (γ : ℝ) (hγ : 0 ≤ γ)
    (hk : wins s k γ) (hk' : wins s k' γ) : k = k' := by
  by_contra h
  have h1 := hk k' (Ne.symm h)
  have h2 := hk' k h
  linarith

theorem wins_invariant (hu : ∀ k, Orthonormal ℝ (u k)) (μ : ι → E) (x v : E)
    (hv : v ∈ paraphrase u) (k : ι) (γ : ℝ) :
    wins (score u μ (x + v)) k γ ↔ wins (score u μ x) k γ := by
  rw [score_invariant hu μ x v hv]

/-- The paraphrase subgroup acts: invariance survives any finite composition of paraphrases. -/
theorem score_invariant_list (hu : ∀ k, Orthonormal ℝ (u k)) (μ : ι → E) (x : E) :
    ∀ vs : List E, (∀ v ∈ vs, v ∈ paraphrase u) → score u μ (x + vs.sum) = score u μ x := by
  intro vs hvs
  exact score_invariant hu μ x vs.sum (list_sum_mem hvs)

end Routing

/-! ## §4 Summed residuals = Gaussian profile log-likelihood -/

section Profile

variable {r n : ℕ}

/-- Isotropic Gaussian log-density in dimension `d` with variance `σ²`. -/
noncomputable def gaussLog (d : ℕ) (σ : ℝ) (x c : E) : ℝ :=
  -((d : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) - ‖x - c‖ ^ 2 / (2 * σ ^ 2)

/-- Attainable log-likelihoods of `n` views when every view carries its own nuisance point
`cₜ = μ + U aₜ` on the affine skill manifold (a paraphrase may move anywhere on it). -/
def profileSet (d : ℕ) (σ : ℝ) (u : Fin r → E) (μ : E) (xs : Fin n → E) : Set ℝ :=
  {L | ∃ a : Fin n → Fin r → ℝ, L = ∑ t, gaussLog d σ (xs t) (μ + frame u (a t))}

/-- **Profile likelihood theorem.** The supremum over all per-view nuisances is attained and
equals `n·log-normaliser − (Σₜ Rₖ(xₜ))/(2σ²)`. -/
theorem profile_isGreatest (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0) {u : Fin r → E}
    (hu : Orthonormal ℝ u) (μ : E) (xs : Fin n → E) :
    IsGreatest (profileSet d σ u μ xs)
      ((n : ℝ) * (-((d : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2))
        - (∑ t, resid u μ (xs t)) / (2 * σ ^ 2)) := by
  have hs : 0 < 2 * σ ^ 2 := by positivity
  have key : ∀ (f : Fin n → ℝ),
      ∑ t, (-((d : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) - f t / (2 * σ ^ 2)) =
        (n : ℝ) * (-((d : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2))
          - (∑ t, f t) / (2 * σ ^ 2) := by
    intro f
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_div]
  constructor
  · refine ⟨fun t => coef u (xs t - μ), ?_⟩
    simp only [gaussLog, resid_attained hu]
    exact (key _).symm
  · rintro L ⟨a, rfl⟩
    rw [← key]
    refine Finset.sum_le_sum (fun t _ => ?_)
    simp only [gaussLog]
    have h := resid_le_dist_sq hu μ (xs t) (a t)
    have : resid u μ (xs t) / (2 * σ ^ 2) ≤ ‖xs t - (μ + frame u (a t))‖ ^ 2 / (2 * σ ^ 2) :=
      div_le_div_of_nonneg_right h hs.le
    linarith

/-- **Profile LLR between two affine manifolds = scaled difference of summed residuals.** -/
theorem profile_llr (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0) {r' : ℕ} {u : Fin r → E} {w : Fin r' → E}
    (hu : Orthonormal ℝ u) (hw : Orthonormal ℝ w) (μ ν : E) (xs : Fin n → E) {Lk Lj : ℝ}
    (hk : IsGreatest (profileSet d σ u μ xs) Lk) (hj : IsGreatest (profileSet d σ w ν xs) Lj) :
    Lk - Lj = ((∑ t, resid w ν (xs t)) - ∑ t, resid u μ (xs t)) / (2 * σ ^ 2) := by
  rw [hk.unique (profile_isGreatest d hσ hu μ xs), hj.unique (profile_isGreatest d hσ hw ν xs)]
  ring

/-- Maximum profile likelihood ⇔ minimum summed residual (SPRT over views = quotient routing). -/
theorem profile_order (d : ℕ) {σ : ℝ} (hσ : σ ≠ 0) {r' : ℕ} {u : Fin r → E} {w : Fin r' → E}
    (hu : Orthonormal ℝ u) (hw : Orthonormal ℝ w) (μ ν : E) (xs : Fin n → E) {Lk Lj : ℝ}
    (hk : IsGreatest (profileSet d σ u μ xs) Lk) (hj : IsGreatest (profileSet d σ w ν xs) Lj) :
    Lj < Lk ↔ ∑ t, resid u μ (xs t) < ∑ t, resid w ν (xs t) := by
  have h := profile_llr d hσ hu hw μ ν xs hk hj
  have hs : 0 < 2 * σ ^ 2 := by positivity
  constructor
  · intro hlt
    have : 0 < ((∑ t, resid w ν (xs t)) - ∑ t, resid u μ (xs t)) / (2 * σ ^ 2) := by linarith
    have := (div_pos_iff_of_pos_right hs).mp this
    linarith
  · intro hlt
    have : 0 < ((∑ t, resid w ν (xs t)) - ∑ t, resid u μ (xs t)) / (2 * σ ^ 2) :=
      div_pos (by linarith) hs
    linarith

end Profile

/-! ## §5 Winner stability under near-tangent edits -/

section Stability

variable {r : ℕ}

/-- The unsquared quotient distance is 1-Lipschitz in the quotient displacement. -/
theorem qdist_lipschitz {u : Fin r → E} (μ x x' : E) :
    |qdist u μ x' - qdist u μ x| ≤ ‖qmap u (x' - x)‖ := by
  have h : qmap u (x' - μ) = qmap u (x - μ) + qmap u (x' - x) := by
    rw [← qmap_add]; congr 1; abel
  have := abs_norm_sub_norm_le (qmap u (x' - μ)) (qmap u (x - μ))
  rw [qdist, qdist]
  calc |‖qmap u (x' - μ)‖ - ‖qmap u (x - μ)‖| ≤ ‖qmap u (x' - μ) - qmap u (x - μ)‖ := this
    _ = ‖qmap u (x' - x)‖ := by rw [h, add_sub_cancel_left]

variable {ι : Type*} {rr : ι → ℕ} {u : (k : ι) → Fin (rr k) → E}

/-- **Winner stability.** If every skill sees a quotient displacement `≤ ε` and the winner
leads every rival by an unsquared gap `> 2ε`, the winner is unchanged after the edit. -/
theorem winner_stable (μ : ι → E) (x x' : E) (ε : ℝ)
    (hε : ∀ k, ‖qmap (u k) (x' - x)‖ ≤ ε) (k : ι)
    (hgap : ∀ j, j ≠ k → qdist (u k) (μ k) x + 2 * ε < qdist (u j) (μ j) x) :
    ∀ j, j ≠ k → qdist (u k) (μ k) x' < qdist (u j) (μ j) x' := by
  intro j hj
  have hk := abs_le.mp (le_trans (qdist_lipschitz (u := u k) (μ k) x x') (hε k))
  have hj' := abs_le.mp (le_trans (qdist_lipschitz (u := u j) (μ j) x x') (hε j))
  have := hgap j hj
  linarith [hk.1, hk.2, hj'.1, hj'.2]

/-- Any edit of ambient size `≤ ε` is near-tangent for every skill (projectors are contractions). -/
theorem winner_stable_ambient (hu : ∀ k, Orthonormal ℝ (u k)) (μ : ι → E) (x x' : E) (ε : ℝ)
    (hε : ‖x' - x‖ ≤ ε) (k : ι)
    (hgap : ∀ j, j ≠ k → qdist (u k) (μ k) x + 2 * ε < qdist (u j) (μ j) x) :
    ∀ j, j ≠ k → qdist (u k) (μ k) x' < qdist (u j) (μ j) x' :=
  winner_stable μ x x' ε (fun k => le_trans (qmap_norm_le (hu k) _) hε) k hgap

/-- Admission is preserved: `qdist ≤ √c − ε` before the edit ⇒ `qdist ≤ √c` after it. -/
theorem admission_stable {w : Fin r → E} (μ x x' : E) (ε c : ℝ)
    (hε : ‖qmap w (x' - x)‖ ≤ ε) (h : qdist w μ x ≤ Real.sqrt c - ε) :
    qdist w μ x' ≤ Real.sqrt c := by
  have := abs_le.mp (le_trans (qdist_lipschitz (u := w) μ x x') hε)
  linarith [this.2]

end Stability

/-! ## §6 Protected polarity foils -/

section Foil

variable {r : ℕ} {u : Fin r → E}

/-- **Protected foil bound.** A fact key `μ` and its polarity foil `μ + n` share the skill frame.
If the query is within `ε` of the fact manifold and the quotient-visible part of the polarity
edit exceeds `2ε`, the fact key strictly beats the foil. -/
theorem foil_protected (μ n x : E) (ε : ℝ) (hx : qdist u μ x ≤ ε)
    (hn : 2 * ε < ‖qmap u n‖) : qdist u μ x < qdist u (μ + n) x := by
  have h : qmap u (x - (μ + n)) = qmap u (x - μ) - qmap u n := by
    rw [← qmap_sub]; congr 1; abel
  have hrev := norm_sub_norm_le (qmap u n) (qmap u (x - μ))
  have hsym : ‖qmap u n - qmap u (x - μ)‖ = ‖qmap u (x - μ) - qmap u n‖ := norm_sub_rev _ _
  simp only [qdist] at hx ⊢
  rw [h]
  linarith

/-- Symmetric statement for foil queries: they are never routed to the fact key. -/
theorem foil_query_protected (μ n x : E) (ε : ℝ) (hx : qdist u (μ + n) x ≤ ε)
    (hn : 2 * ε < ‖qmap u n‖) : qdist u (μ + n) x < qdist u μ x := by
  have h : qmap u (x - μ) = qmap u (x - (μ + n)) + qmap u n := by
    rw [← qmap_add]; congr 1; abel
  have h2 := norm_sub_le (qmap u (x - (μ + n)) + qmap u n) (qmap u (x - (μ + n)))
  rw [add_sub_cancel_left] at h2
  simp only [qdist] at hx ⊢
  rw [h]
  linarith

/-- **Polarity-foil collision (over-wide quotient).** If the polarity edit `n` lies in the
registered paraphrase span, fact and foil are at identical quotient distance from EVERY query. -/
theorem foil_collision (hu : Orthonormal ℝ u) (μ n : E) (hn : n ∈ Submodule.span ℝ (Set.range u))
    (x : E) : qdist u (μ + n) x = qdist u μ x := by
  obtain ⟨a, rfl⟩ := mem_span_frame hn
  have : x - (μ + frame u a) = (x - μ) + frame u (-a) := by
    rw [show (-a) = (0 : Fin r → ℝ) - a by simp, frame_sub]
    simp [frame]; abel
  rw [qdist, qdist, this, qmap_coset hu]

/-- …hence no score-reading router can serve both a fact query and its foil correctly. -/
theorem foil_no_router {ι β : Type*} {rr : ι → ℕ} {w : (k : ι) → Fin (rr k) → E}
    (hw : ∀ k, Orthonormal ℝ (w k)) (μ : ι → E) (x n : E) (hn : n ∈ paraphrase w)
    (ρ : (ι → ℝ) → β) (bFact bFoil : β) (hne : bFact ≠ bFoil) :
    ¬ (ρ (score w μ x) = bFact ∧ ρ (score w μ (x + n)) = bFoil) := by
  rintro ⟨h1, h2⟩
  rw [route_invariant ρ hw μ x n hn, h1] at h2
  exact hne h2

end Foil

/-! ## §7 Matrix bridge (`Uᵀ U = I` over ℝᵈ) and concrete realizability witnesses -/

section Matrix

variable {d r : ℕ}

/-- Column `j` of a real `d × r` matrix as a vector of `ℝᵈ`. -/
noncomputable def col (U : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => U i j)

theorem col_inner (U : Matrix (Fin d) (Fin r) ℝ) (i j : Fin r) :
    ⟪col U i, col U j⟫_ℝ = (U.transpose * U) i j := by
  simp [col, PiLp.inner_apply, Matrix.mul_apply, mul_comm]

/-- **Bridge.** `Uᵀ U = I` ⇔ the columns form an orthonormal frame of `ℝᵈ`. -/
theorem col_orthonormal_iff (U : Matrix (Fin d) (Fin r) ℝ) :
    Orthonormal ℝ (col U) ↔ U.transpose * U = 1 := by
  rw [orthonormal_iff_ite]
  constructor
  · intro h; ext i j; rw [← col_inner, h, Matrix.one_apply]
  · intro h i j; rw [col_inner, h, Matrix.one_apply]

/-- **`resid_coset_invariant` for an arbitrary matrix frame `Uᵀ U = I` over `ℝᵈ`.** -/
theorem resid_coset_invariant (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1)
    (μ x : EuclideanSpace ℝ (Fin d)) (a : Fin r → ℝ) :
    resid (col U) μ (x + frame (col U) a) = resid (col U) μ x :=
  resid_coset_invariant_frame ((col_orthonormal_iff U).mpr hU) μ x a

end Matrix

/-! ### Concrete witnesses in ℝ³ with a NON-axis frame `u = (3/5, 4/5, 0)` -/

section Witness

/-- Skill frame (one column, not a coordinate axis). -/
noncomputable def UA : Matrix (Fin 3) (Fin 1) ℝ := !![3/5; 4/5; 0]

/-- Over-wide frame that ALSO registers the polarity axis `e₃` as a paraphrase direction. -/
noncomputable def UW : Matrix (Fin 3) (Fin 2) ℝ := !![3/5, 0; 4/5, 0; 0, 1]

theorem UA_orth : UA.transpose * UA = 1 := by
  ext i j; fin_cases i; fin_cases j
  norm_num [UA, Matrix.mul_apply, Fin.sum_univ_succ]

theorem UW_orth : UW.transpose * UW = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [UW, Matrix.mul_apply, Fin.sum_univ_succ]

noncomputable def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

theorem norm_vec3_sq (a b c : ℝ) : ‖vec3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [vec3, Fin.sum_univ_succ]
  ring

theorem norm_vec3 (a b c : ℝ) : ‖vec3 a b c‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [← norm_vec3_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Quotient map of the non-axis frame on a general point: `(I − uuᵀ) (p,q,s)`. -/
theorem qmap_UA (p q s : ℝ) :
    qmap (col UA) (vec3 p q s) =
      vec3 (p - 3/5 * (3/5 * p + 4/5 * q)) (q - 4/5 * (3/5 * p + 4/5 * q)) s := by
  ext i
  fin_cases i <;>
    simp [qmap, tproj, frame, coef, col, UA, vec3, PiLp.inner_apply, Fin.sum_univ_succ] <;> ring

/-- **Nontrivial realizability witness.** Every hypothesis of §2, §5 and §6 holds jointly on a
non-degenerate instance: non-axis orthonormal frame, fact key `0`, foil key `n = 2e₃`
(polarity orthogonal to the frame), query `x = 5u + ½e₃` (a paraphrase plus off-manifold
noise), edit budget `ε = ½`. The paraphrase translate `x + 7u` keeps residual `¼`; the fact
wins with unsquared distances `½ < 3/2`; the protected margin `‖Q n‖ = 2 > 2ε = 1`. -/
theorem realizability_witness :
    UA.transpose * UA = 1 ∧
    resid (col UA) 0 (vec3 3 4 (1/2)) = 1/4 ∧
    resid (col UA) 0 (vec3 3 4 (1/2) + frame (col UA) (fun _ => 7)) = 1/4 ∧
    qdist (col UA) 0 (vec3 3 4 (1/2)) = 1/2 ∧
    qdist (col UA) (0 + vec3 0 0 2) (vec3 3 4 (1/2)) = 3/2 ∧
    ‖qmap (col UA) (vec3 0 0 2)‖ = 2 ∧
    qdist (col UA) 0 (vec3 3 4 (1/2)) ≤ (1/2 : ℝ) ∧
    2 * (1/2 : ℝ) < ‖qmap (col UA) (vec3 0 0 2)‖ ∧
    qdist (col UA) 0 (vec3 3 4 (1/2)) < qdist (col UA) (0 + vec3 0 0 2) (vec3 3 4 (1/2)) := by
  have hq : qmap (col UA) (vec3 3 4 (1/2)) = vec3 0 0 (1/2) := by
    rw [qmap_UA]; congr 1 <;> norm_num
  have hn : qmap (col UA) (vec3 0 0 2) = vec3 0 0 2 := by
    rw [qmap_UA]; congr 1 <;> norm_num
  have hxμ : vec3 3 4 (1/2) - 0 = vec3 3 4 (1/2) := sub_zero _
  have hfoil : vec3 3 4 (1/2) - (0 + vec3 0 0 2) = vec3 3 4 (-3/2) := by
    ext i; fin_cases i <;> norm_num [vec3]
  have hq2 : qmap (col UA) (vec3 3 4 (-3/2)) = vec3 0 0 (-3/2) := by
    rw [qmap_UA]; congr 1 <;> norm_num
  have d1 : qdist (col UA) 0 (vec3 3 4 (1/2)) = 1/2 := by
    rw [qdist, hxμ, hq, norm_vec3]
    rw [show (0:ℝ) ^ 2 + 0 ^ 2 + (1/2) ^ 2 = (1/2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have d2 : qdist (col UA) (0 + vec3 0 0 2) (vec3 3 4 (1/2)) = 3/2 := by
    rw [qdist, hfoil, hq2, norm_vec3]
    rw [show (0:ℝ) ^ 2 + 0 ^ 2 + (-3/2) ^ 2 = (3/2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have d3 : ‖qmap (col UA) (vec3 0 0 2)‖ = 2 := by
    rw [hn, norm_vec3]
    rw [show (0:ℝ) ^ 2 + 0 ^ 2 + 2 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have r1 : resid (col UA) 0 (vec3 3 4 (1/2)) = 1/4 := by
    rw [resid, hxμ, hq, norm_vec3_sq]; norm_num
  refine ⟨UA_orth, r1, ?_, d1, d2, d3, by rw [d1], by rw [d3]; norm_num, by rw [d1, d2]; norm_num⟩
  rw [resid_coset_invariant UA UA_orth, r1]

/-- The foil hypotheses of `foil_protected` are realised, so the theorem is non-vacuous. -/
theorem foil_witness_via_theorem :
    qdist (col UA) 0 (vec3 3 4 (1/2)) < qdist (col UA) (0 + vec3 0 0 2) (vec3 3 4 (1/2)) :=
  foil_protected 0 (vec3 0 0 2) (vec3 3 4 (1/2)) (1/2)
    realizability_witness.2.2.2.2.2.2.1 realizability_witness.2.2.2.2.2.2.2.1

/-- **Explicit polarity-foil collision counterexample.** With the over-wide frame `UW`
(which registers the polarity axis `e₃` as a paraphrase), fact key `0` and foil key `2e₃`
are at IDENTICAL quotient distance from every query of ℝ³; e.g. the fact query above. -/
theorem polarity_collision_counterexample :
    UW.transpose * UW = 1 ∧ vec3 0 0 2 ∈ Submodule.span ℝ (Set.range (col UW)) ∧
    ∀ x : EuclideanSpace ℝ (Fin 3), qdist (col UW) (0 + vec3 0 0 2) x = qdist (col UW) 0 x := by
  have hmem : vec3 0 0 2 ∈ Submodule.span ℝ (Set.range (col UW)) := by
    have h1 : col UW 1 ∈ Submodule.span ℝ (Set.range (col UW)) :=
      Submodule.subset_span ⟨1, rfl⟩
    have h2 : vec3 0 0 2 = (2 : ℝ) • col UW 1 := by
      ext i; fin_cases i <;> simp [vec3, col, UW]
    rw [h2]
    exact Submodule.smul_mem _ _ h1
  refine ⟨UW_orth, hmem, fun x => ?_⟩
  exact foil_collision ((col_orthonormal_iff UW).mpr UW_orth) 0 (vec3 0 0 2) hmem x

/-- **Sharpness of the `2ε` constant (both `winner_stable` and `foil_protected`).**
Fact key `0`, foil key `e₃` (polarity margin `‖Q e₃‖ = 1`), budget `ε = ½`, so the margin is
exactly `2ε` (not strict). The fact query `(3,4,0)` sits at distances `0` vs `1` (gap `= 2ε`);
an edit of quotient size `ε` to `(3,4,½)` — still within `ε` of the fact manifold — produces an
exact tie `½ = ½`. Hence the strict inequality in both theorems cannot be weakened to `≤`. -/
theorem gap_two_eps_sharp :
    qdist (col UA) 0 (vec3 3 4 0) = 0 ∧
    qdist (col UA) (vec3 0 0 1) (vec3 3 4 0) = 1 ∧
    ‖qmap (col UA) (vec3 0 0 1)‖ = 1 ∧
    ‖qmap (col UA) (vec3 3 4 (1/2) - vec3 3 4 0)‖ = 1/2 ∧
    qdist (col UA) 0 (vec3 3 4 (1/2)) = qdist (col UA) (vec3 0 0 1) (vec3 3 4 (1/2)) := by
  have e1 : vec3 3 4 0 - 0 = vec3 3 4 0 := sub_zero _
  have e2 : vec3 3 4 0 - vec3 0 0 1 = vec3 3 4 (-1) := by
    ext i; fin_cases i <;> norm_num [vec3]
  have e3 : vec3 3 4 (1/2) - vec3 3 4 0 = vec3 0 0 (1/2) := by
    ext i; fin_cases i <;> norm_num [vec3]
  have e4 : vec3 3 4 (1/2) - 0 = vec3 3 4 (1/2) := sub_zero _
  have e5 : vec3 3 4 (1/2) - vec3 0 0 1 = vec3 3 4 (-1/2) := by
    ext i; fin_cases i <;> norm_num [vec3]
  have q : ∀ s : ℝ, qmap (col UA) (vec3 3 4 s) = vec3 0 0 s := by
    intro s; rw [qmap_UA]; congr 1 <;> norm_num
  have q0 : qmap (col UA) (vec3 0 0 (1/2)) = vec3 0 0 (1/2) := by
    rw [qmap_UA]; congr 1 <;> norm_num
  have nz : ∀ s : ℝ, ‖vec3 0 0 s‖ = |s| := by
    intro s; rw [norm_vec3]; simp [Real.sqrt_sq_eq_abs]
  have q1 : qmap (col UA) (vec3 0 0 1) = vec3 0 0 1 := by
    rw [qmap_UA]; congr 1 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [qdist, e1, q, nz]; simp
  · rw [qdist, e2, q, nz]; norm_num
  · rw [q1, nz]; norm_num
  · rw [e3, q0, nz]; norm_num
  · rw [qdist, qdist, e4, e5, q, q, nz, nz]; norm_num

end Witness

end V5M15

/-! ## Axiom audit (expected: only `propext`, `Classical.choice`, `Quot.sound`) -/
#print axioms V5M15.resid_coset_invariant
#print axioms V5M15.qmap_eq_iff_coset
#print axioms V5M15.route_invariant
#print axioms V5M15.profile_llr
#print axioms V5M15.profile_order
#print axioms V5M15.winner_stable_ambient
#print axioms V5M15.foil_protected
#print axioms V5M15.foil_no_router
#print axioms V5M15.realizability_witness
#print axioms V5M15.polarity_collision_counterexample
#print axioms V5M15.gap_two_eps_sharp
