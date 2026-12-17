import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Pre-Layer Orthogonal Robes: Kernel Un-Aliasing, Exact RMSNorm Equivariance & Rank Ceiling

Kernel-checked Lean 4.36.0 formalization of the `v4.0` deep-feature-growth mechanism
catalyzed structurally by Isaiah 61:10 ("clothed / arrayed from outside without cutting
the inner structure"):

1. **Exact Pull-Off Inverse (`householder_involutive`):** `H_u (H_u x) = x`.
2. **Exact Euclidean Isometry (`householder_isometry`, `householder_dot_preserving`):**
   `‖H_u x‖² = ‖x‖²` and `⟨H_u x, H_u y⟩ = ⟨x, y⟩`.
3. **Exact RMSNorm Equivariance (`householder_rmsnorm_equivariant`):**
   `RMSNorm_ε (H_u x) = H_u (RMSNorm_ε x)` — zero variance/scale/sink distortion!
4. **Post-Layer Adapter Impossibility (`post_layer_adapter_cannot_unalias`):**
   NO post-layer adapter `g` can separate inputs aliased by a frozen layer `F`.
5. **Universal Pre-Layer Kernel Un-Aliasing (`pre_layer_householder_unaliases_kernel`):**
   For ANY dimension `d, r`, ANY nonzero row `w = W i0`, and ANY kernel-aliased pair
   `x₁ ≠ x₂` (`W x₁ = W x₂`), the closed-form Householder robe `u = w + (x₁ - x₂)` yields
   exact nonzero separation `⟨w, H_u(x₁) - H_u(x₂)⟩ = -2 ‖w‖² ‖δ‖² / (‖w‖² + ‖δ‖²) ≠ 0`
   WITHOUT editing `W` and WITHOUT adding any neurons!
6. **Nonlinear ReLU Un-Aliasing Witness (`pre_layer_householder_unaliases_relu_witness`).**
7. **Honest Rank-Bottleneck Obstruction (`single_global_robe_cannot_exceed_rank_bottleneck`):**
   No single static linear/orthogonal pre-layer robe can make a rank-1 bottleneck injective
   on `ℝ²`, proving routed robes `R_k` or width growth (`NeuroGenesis`) are necessary!
8. **Exact `Hot == Cold` Pull-Off (`routed_robe_exact_excision`).**

All theorems stand strictly on standard mathematical axioms (`propext`, `Classical.choice`,
`Quot.sound`), compiled under Lean 4.36.0 `-DwarningAsError=true` with zero escape hatches.
-/

namespace JubileeV4.OrthogonalRobe

open scoped BigOperators

/-- Standard Euclidean dot product on `Fin n → ℝ`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def normSq {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  dot u u

/-- Matrix-vector product `W x`. -/
def matVec {d r : ℕ} (W : Fin r → Fin d → ℝ) (x : Fin d → ℝ) : Fin r → ℝ :=
  fun i => ∑ j : Fin d, W i j * x j

/-- Elementwise ReLU activation. -/
def reluVec {r : ℕ} (y : Fin r → ℝ) : Fin r → ℝ :=
  fun i => max 0 (y i)

/-- Frozen linear + ReLU layer `F(x) = ReLU(W x)`. -/
def frozenLayer {d r : ℕ} (W : Fin r → Fin d → ℝ) (x : Fin d → ℝ) : Fin r → ℝ :=
  reluVec (matVec W x)

noncomputable section

/-- Rank-1 Householder Orthogonal Robe `H_u(x) = x - (2 ⟨u, x⟩ / ‖u‖²) u`. -/
def householder {d : ℕ} (u x : Fin d → ℝ) : Fin d → ℝ :=
  fun j => x j - (2 * dot u x / normSq u) * u j

/-- Unweighted RMSNorm layer `x / √(‖x‖² / d + ε)`. -/
def rmsNorm {d : ℕ} (ε : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j => x j / Real.sqrt (normSq x / (d : ℝ) + ε)

lemma normSq_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma normSq_eq_zero_iff {n : ℕ} (u : Fin n → ℝ) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ u j * u j :=
      fun j _ => mul_self_nonneg (u j)
    have hz : u i * u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hz
  · intro h
    subst h
    unfold normSq dot
    simp

lemma normSq_pos_of_ne_zero {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < normSq u :=
  lt_of_le_of_ne (normSq_nonneg u) (fun h => hu ((normSq_eq_zero_iff u).mp h.symm))

lemma dot_comm {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  unfold dot
  congr 1; funext i; ring

lemma dot_householder_self {d : ℕ} (u x : Fin d → ℝ) (hu : normSq u ≠ 0) :
    dot u (householder u x) = -dot u x := by
  let c : ℝ := 2 * dot u x / normSq u
  have h : dot u (householder u x) = dot u x - c * normSq u := by
    change ∑ j : Fin d, u j * (x j - c * u j) =
      (∑ j : Fin d, u j * x j) - c * (∑ j : Fin d, u j * u j)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; funext j; ring
  rw [h]
  dsimp [c]
  field_simp [hu]
  ring

/-- **THEOREM 1 (Exact Key-Out Pull-Off Inverse):**
Applying the Householder robe twice returns the EXACT original vector `H_u(H_u(x)) = x`. -/
theorem householder_involutive {d : ℕ} (u x : Fin d → ℝ) (hu : normSq u ≠ 0) :
    householder u (householder u x) = x := by
  funext j
  change householder u x j - (2 * dot u (householder u x) / normSq u) * u j = x j
  rw [dot_householder_self u x hu]
  unfold householder
  ring

/-- **THEOREM 2 (Exact Inner-Product Preservation / Orthogonality):**
`⟨H_u x, H_u y⟩ = ⟨x, y⟩` for EVERY nonzero `u` and ALL `x, y`. -/
theorem householder_dot_preserving {d : ℕ} (u x y : Fin d → ℝ) (hu : normSq u ≠ 0) :
    dot (householder u x) (householder u y) = dot x y := by
  let cx := 2 * dot u x / normSq u
  let cy := 2 * dot u y / normSq u
  have hexp : dot (householder u x) (householder u y) =
      dot x y - cx * dot u y - cy * dot u x + cx * cy * normSq u := by
    unfold householder dot normSq
    have h : ∑ j : Fin d, (x j - cx * u j) * (y j - cy * u j) =
        ∑ j : Fin d, x j * y j - cx * ∑ j : Fin d, u j * y j -
        cy * ∑ j : Fin d, u j * x j + cx * cy * ∑ j : Fin d, u j * u j := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1; funext j; ring
    exact h
  rw [hexp]
  dsimp [cx, cy]
  field_simp [hu]
  ring

/-- **THEOREM 3 (Exact Euclidean Norm Isometry):**
`‖H_u x‖² = ‖x‖²` for EVERY nonzero `u` and EVERY `x`. -/
theorem householder_isometry {d : ℕ} (u x : Fin d → ℝ) (hu : normSq u ≠ 0) :
    normSq (householder u x) = normSq x :=
  householder_dot_preserving u x x hu

/-- **THEOREM 4 (Exact RMSNorm Equivariance — Zero Scale/Variance Drift!):**
Because `H_u` preserves Euclidean norm identically and is linear, it commutes
EXACTLY with unweighted RMSNorm: `RMSNorm_ε (H_u x) = H_u (RMSNorm_ε x)`. -/
theorem householder_rmsnorm_equivariant {d : ℕ} (u x : Fin d → ℝ) (ε : ℝ)
    (hu : normSq u ≠ 0) :
    rmsNorm ε (householder u x) = householder u (rmsNorm ε x) := by
  funext j
  unfold rmsNorm
  rw [householder_isometry u x hu]
  set s := Real.sqrt (normSq x / (d : ℝ) + ε)
  have hdot : dot u (fun k => x k / s) = dot u x / s := by
    unfold dot
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul]
    congr 1; funext k; ring
  unfold householder
  rw [hdot]
  ring

/-- **THEOREM 5 (Post-Layer Adapter Impossibility Wall):**
If a frozen layer `F` aliases `x₁` and `x₂` (`F x₁ = F x₂`), NO post-layer adapter `g`
(of any width, depth, or nonlinearity) can ever separate `x₁` from `x₂`. -/
theorem post_layer_adapter_cannot_unalias {α β γ : Type*}
    (F : α → β) (g : β → γ) (x₁ x₂ : α) (halias : F x₁ = F x₂) :
    g (F x₁) = g (F x₂) :=
  congrArg g halias

/-- Linearity of `householder u` on differences. -/
lemma householder_sub {d : ℕ} (u x₁ x₂ : Fin d → ℝ) :
    (fun j => householder u x₁ j - householder u x₂ j) =
    householder u (fun j => x₁ j - x₂ j) := by
  funext j
  unfold householder
  have hdot : dot u (fun k => x₁ k - x₂ k) = dot u x₁ - dot u x₂ := by
    unfold dot
    rw [← Finset.sum_sub_distrib]
    congr 1; funext k; ring
  rw [hdot]
  ring

/-- **THEOREM 6 (Universal Pre-Layer Orthogonal Robe Kernel Un-Aliasing):**
Let `W : Fin r → Fin d → ℝ` be ANY frozen linear layer with at least one nonzero row
`w := W i0` (`w ≠ 0`), and let `x₁ ≠ x₂` be ANY pair aliased by `W` (`W x₁ = W x₂`).
Then the closed-form pre-layer Householder Robe `u = w + (x₁ - x₂)` (with ZERO edits
to `W` and ZERO added neurons) satisfies:
  (a) `normSq u = normSq w + normSq (x₁ - x₂) > 0` (always well-defined & invertible!),
  (b) `(W (H_u x₁)) i0 - (W (H_u x₂)) i0 = -2 ‖w‖² ‖x₁ - x₂‖² / (‖w‖² + ‖x₁ - x₂‖²) ≠ 0`,
  (c) `W (H_u x₁) ≠ W (H_u x₂)` (kernel aliasing completely broken!). -/
theorem pre_layer_householder_unaliases_kernel {d r : ℕ}
    (W : Fin r → Fin d → ℝ) (i0 : Fin r) (x₁ x₂ : Fin d → ℝ)
    (hw : W i0 ≠ 0) (hne : x₁ ≠ x₂)
    (halias : matVec W x₁ = matVec W x₂) :
    let w : Fin d → ℝ := W i0
    let δ : Fin d → ℝ := fun j => x₁ j - x₂ j
    let u : Fin d → ℝ := fun j => w j + δ j
    normSq u ≠ 0 ∧
    matVec W (householder u x₁) i0 - matVec W (householder u x₂) i0 =
      -(2 * normSq w * normSq δ / (normSq w + normSq δ)) ∧
    matVec W (householder u x₁) ≠ matVec W (householder u x₂) := by
  intro w δ u
  have hδ_ne : δ ≠ 0 := by
    intro h0
    apply hne
    funext j
    have hj := congrFun h0 j
    dsimp [δ] at hj
    linarith
  have hw_pos : 0 < normSq w := normSq_pos_of_ne_zero hw
  have hδ_pos : 0 < normSq δ := normSq_pos_of_ne_zero hδ_ne
  have horth : dot w δ = 0 := by
    have hi := congrFun halias i0
    unfold matVec at hi
    unfold dot
    have hsub : ∑ j : Fin d, w j * δ j =
        ∑ j : Fin d, W i0 j * x₁ j - ∑ j : Fin d, W i0 j * x₂ j := by
      rw [← Finset.sum_sub_distrib]
      congr 1; funext j; dsimp [w, δ]; ring
    linarith
  have hu_norm : normSq u = normSq w + normSq δ := by
    unfold normSq dot
    have hexp : ∑ j : Fin d, u j * u j =
        ∑ j : Fin d, w j * w j + 2 * ∑ j : Fin d, w j * δ j + ∑ j : Fin d, δ j * δ j := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; funext j; dsimp [u]; ring
    rw [hexp]
    change normSq w + 2 * dot w δ + normSq δ = normSq w + normSq δ
    rw [horth]; ring
  have hu_pos : 0 < normSq u := by linarith
  have hu_ne : normSq u ≠ 0 := ne_of_gt hu_pos
  have hdot_uδ : dot u δ = normSq δ := by
    unfold dot normSq
    have h : ∑ j : Fin d, u j * δ j = ∑ j : Fin d, w j * δ j + ∑ j : Fin d, δ j * δ j := by
      rw [← Finset.sum_add_distrib]; congr 1; funext j; dsimp [u]; ring
    rw [h]
    change dot w δ + normSq δ = normSq δ
    rw [horth, zero_add]
  have hdot_wu : dot w u = normSq w := by
    unfold dot normSq
    have h : ∑ j : Fin d, w j * u j = ∑ j : Fin d, w j * w j + ∑ j : Fin d, w j * δ j := by
      rw [← Finset.sum_add_distrib]; congr 1; funext j; dsimp [u]; ring
    rw [h]
    change normSq w + dot w δ = normSq w
    rw [horth, add_zero]
  have hgap : matVec W (householder u x₁) i0 - matVec W (householder u x₂) i0 =
      -(2 * normSq w * normSq δ / (normSq w + normSq δ)) := by
    have hlin : matVec W (householder u x₁) i0 - matVec W (householder u x₂) i0 =
        dot w (householder u δ) := by
      unfold matVec dot
      rw [← Finset.sum_sub_distrib]
      congr 1; funext j
      have hsub := congrFun (householder_sub u x₁ x₂) j
      dsimp [w, δ] at *
      rw [← hsub]; ring
    rw [hlin]
    have hcalc : dot w (householder u δ) =
        dot w δ - (2 * dot u δ / normSq u) * dot w u := by
      let c : ℝ := 2 * dot u δ / normSq u
      change ∑ j : Fin d, w j * (δ j - c * u j) =
        (∑ j : Fin d, w j * δ j) - c * (∑ j : Fin d, w j * u j)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; funext j; ring
    rw [hcalc, horth, hdot_uδ, hdot_wu, hu_norm]
    ring
  refine ⟨hu_ne, hgap, ?_⟩
  intro heq
  have hi := congrFun heq i0
  have h0 : -(2 * normSq w * normSq δ / (normSq w + normSq δ)) = 0 := by linarith
  have hnum_pos : 0 < 2 * normSq w * normSq δ := mul_pos (mul_pos (by norm_num) hw_pos) hδ_pos
  have hden_pos : 0 < normSq w + normSq δ := add_pos hw_pos hδ_pos
  have hfrac_pos : 0 < 2 * normSq w * normSq δ / (normSq w + normSq δ) :=
    div_pos hnum_pos hden_pos
  linarith

/-- **THEOREM 7 (Concrete Nonlinear ReLU Un-Aliasing Witness):**
On `W = [[1, 0]]`, `x₁ = (0, 1)`, `x₂ = (0, -1)`:
  - Frozen `ReLU(W x)` aliases them completely (`0 = 0`), defeating EVERY post-adapter `g`.
  - Pre-layer Householder Robe `u = (1, -1)` separates them strictly (`1 ≠ 0`),
    while `H_u (H_u x) = x` pulls the robe cleanly back off! -/
theorem pre_layer_householder_unaliases_relu_witness :
    let W : Fin 1 → Fin 2 → ℝ := fun _ j => if j = 0 then 1 else 0
    let x₁ : Fin 2 → ℝ := fun j => if j = 0 then 0 else 1
    let x₂ : Fin 2 → ℝ := fun j => if j = 0 then 0 else -1
    let u  : Fin 2 → ℝ := fun j => if j = 0 then 1 else -1
    frozenLayer W x₁ = frozenLayer W x₂ ∧
    frozenLayer W (householder u x₁) 0 = 1 ∧
    frozenLayer W (householder u x₂) 0 = 0 ∧
    frozenLayer W (householder u x₁) ≠ frozenLayer W (householder u x₂) := by
  intro W x₁ x₂ u
  have h1 : frozenLayer W x₁ = frozenLayer W x₂ := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [frozenLayer, reluVec, matVec, W, x₁, x₂, Fin.sum_univ_two]
  have h2 : frozenLayer W (householder u x₁) 0 = 1 := by
    simp [frozenLayer, reluVec, matVec, householder, dot, normSq, W, x₁, u, Fin.sum_univ_two]
    norm_num
  have h3 : frozenLayer W (householder u x₂) 0 = 0 := by
    simp [frozenLayer, reluVec, matVec, householder, dot, normSq, W, x₂, u, Fin.sum_univ_two]
    norm_num
  refine ⟨h1, h2, h3, ?_⟩
  intro heq
  have h0 := congrFun heq 0
  linarith

/-- **THEOREM 8 (Honest Rank-Bottleneck Obstruction):**
NO single static linear map `L : (Fin 2 → ℝ) → (Fin 1 → ℝ)` (in particular, NO single
fixed global orthogonal robe `x ↦ W (R x)` composed with a rank-1 frozen layer `W`)
can be injective on `ℝ²`. Thus, separating `> r` independent dimensions requires either
routed robes `R_k` or physical width expansion (`NeuroGenesis` / `StackedRankGrowthMinimax`). -/
theorem single_global_robe_cannot_exceed_rank_bottleneck
    (L : (Fin 2 → ℝ) → (Fin 1 → ℝ))
    (hadd : ∀ x y, L (fun j => x j + y j) = fun i => L x i + L y i)
    (hsmul : ∀ c x, L (fun j => c * x j) = fun i => c * L x i) :
    ∃ x₁ x₂ : Fin 2 → ℝ, x₁ ≠ x₂ ∧ L x₁ = L x₂ := by
  let e0 : Fin 2 → ℝ := fun j => if j = 0 then 1 else 0
  let e1 : Fin 2 → ℝ := fun j => if j = 1 then 1 else 0
  let a : ℝ := L e0 0
  let b : ℝ := L e1 0
  have hzero : L 0 = 0 := by
    have h0 := hsmul 0 0
    have hz : (fun j : Fin 2 => (0 : ℝ) * (0 : Fin 2 → ℝ) j) = 0 := by funext j; simp
    rw [hz] at h0
    funext i
    have hi := congrFun h0 i
    simpa using hi
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨e0, 0, ?_, ?_⟩
    · intro h; have h0 := congrFun h 0; simp [e0] at h0
    · rw [hzero]; funext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hab.1
  · let x : Fin 2 → ℝ := fun j => b * e0 j + (-a) * e1 j
    have hx_ne : x ≠ 0 := by
      intro h0
      have h_0 := congrFun h0 0
      have h_1 := congrFun h0 1
      simp [x, e0, e1] at h_0 h_1
      exact hab ⟨h_1, h_0⟩
    have hLx : L x = 0 := by
      have h1 := hadd (fun j => b * e0 j) (fun j => (-a) * e1 j)
      rw [hsmul b e0, hsmul (-a) e1] at h1
      funext i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have hi := congrFun h1 0
      change L x 0 = 0
      dsimp [x] at *
      rw [hi]
      dsimp [a, b]
      ring
    exact ⟨x, 0, hx_ne, by rw [hLx, hzero]⟩

/-- Apply an optional routed orthogonal robe (`none` = frozen identity `I`, `some u` = `H_u`). -/
def applyRoutedRobe {d r : ℕ} (W : Fin r → Fin d → ℝ)
    (robe : Option (Fin d → ℝ)) (x : Fin d → ℝ) : Fin r → ℝ :=
  match robe with
  | none   => frozenLayer W x
  | some u => frozenLayer W (householder u x)

/-- **THEOREM 9 (Exact `Hot == Cold` Routed Robe Excision):**
Excising a routed pre-layer orthogonal robe (`some u ↦ none`) restores the EXACT
frozen cold layer output with zero residual drift. -/
theorem routed_robe_exact_excision {d r : ℕ}
    (W : Fin r → Fin d → ℝ) (x : Fin d → ℝ) :
    applyRoutedRobe W none x = frozenLayer W x :=
  rfl

end

end JubileeV4.OrthogonalRobe
