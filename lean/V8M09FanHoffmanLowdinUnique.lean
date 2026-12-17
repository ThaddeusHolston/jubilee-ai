import Mathlib

/-!
# V8-M09 (Pillar O2): square-root-free Fan–Hoffman identity, unique Löwdin optimality,
# two-sided `O(m) × O(K)` / `S_K` equivariance, and sharp necessity of PSD / PD.

Setting: `W, W⋆ : Matrix m n R` ("frames", `m` = ambient dimension, `n` = `K` columns),
`H : Matrix n n R`, `M = W⋆ H`, `frob2 A = tr(Aᵀ A)` (the squared Frobenius norm).

## Proved (Lean 4, Mathlib; only `propext`, `Classical.choice`, `Quot.sound`)

* `fan_hoffman_gap_gram`  — over ANY commutative ring: if `Wᵀ W = W⋆ᵀ W⋆` (equal Gram
  matrices, no orthonormality needed) and `Hᵀ = H`, then
  `‖W − W⋆H‖² − ‖W⋆ − W⋆H‖² = tr((W − W⋆) H (W − W⋆)ᵀ)`.
* `fan_hoffman_gap_exact` — the frame case `Wᵀ W = W⋆ᵀ W⋆ = 1` (the V8-M09 mandate).
* `fan_hoffman_gap_linear` — first-order form `2 tr H − 2 tr(Wᵀ W⋆ H)`, no symmetry needed.
* `lowdin_isLeast_unique` — over `ℝ`, `H` symmetric positive definite: `W⋆` attains the
  infimum of `‖W − M‖²` over all frames, is the UNIQUE minimizer, and beats every other frame
  strictly.
* `lowdinMap_isLeast_unique`, `polar_identified` — the literal Löwdin map
  `M ↦ M (MᵀM)^{-1/2}` (Mathlib `CFC.sqrt`) is a frame and the unique minimizer whenever
  `MᵀM` is invertible, and it returns `W⋆` on `M = W⋆ H` (`H ≻ 0`), with `MᵀM = H²`
  (`gram_eq_sq`, square-root-free).
* `lowdin_orth_equivariant` — two-sided: for `U ∈ O(m)` (`UᵀU = 1`) and `Q ∈ O(K)`, the
  unique minimizer for `U M Q` is `U W⋆ Q`, with the same optimal value.
* `lowdin_perm_equivariant` — the `S_K` corollary (every permutation matrix, so all `K!`
  column orders).
* `lowdin_minimizer_forces_psd` / `lowdin_uniqueness_forces_pd` — general converses via
  Householder reflections: if `W⋆` minimizes over all frames then `H`'s quadratic form is PSD
  (no symmetry assumed); if moreover it is the unique minimizer then `H` is PD.
  Hence `lowdin_min_iff_psd` and `lowdin_unique_iff_pd` (sharp characterizations for `Hᵀ = H`).
* Countermodels: `psd_necessary_countermodel` (`H = −1`: strictly beaten),
  `singular_nonunique_countermodel` (`H = diag(1,0)`: two distinct minimizers).
* Witnesses: `witness_rect_3x2` (`3×2` frame), `witness_rot_2x2` (square rotation + `S_2`).

## Scope boundaries (not claimed here)

* No floating-point / numerical-stability statement; the runtime algorithm is checked
  empirically by `verify.py`, not in Lean.
* PD/PSD are the real quadratic-form notions (`PD`, `PSD` below); the bridge to Mathlib's
  `Matrix.PosDef` is proved (`pd_of_posDef`, `posDef_of_pd`). Complex/unitary case not covered.
* Uniqueness is over the set `{W | Wᵀ W = 1}` only; nothing is claimed about other
  constraint sets or about rank-deficient `M` beyond the countermodel.
-/

set_option autoImplicit false

noncomputable section

namespace V8M09

open Matrix Finset
open scoped MatrixOrder

/-! ## Part I. Commutative-ring core (square-root-free) -/

section Ring

variable {R : Type*} [CommRing R]
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Orthonormal frame (Stiefel point): `Uᵀ U = 1`. -/
def IsFrame [DecidableEq n] (U : Matrix m n R) : Prop := Uᵀ * U = 1

/-- Orthogonal square matrix: `Qᵀ Q = 1` and `Q Qᵀ = 1`. -/
def IsOrth [DecidableEq n] (Q : Matrix n n R) : Prop := Qᵀ * Q = 1 ∧ Q * Qᵀ = 1

/-- Squared Frobenius norm `tr(Aᵀ A)`. -/
def frob2 (A : Matrix m n R) : R := (Aᵀ * A).trace

theorem frob2_eq_sum (A : Matrix m n R) : frob2 A = ∑ i, ∑ j, A i j * A i j := by
  unfold frob2
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem trace_cross (A B : Matrix m n R) : (Aᵀ * B).trace = (Bᵀ * A).trace := by
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem frob2_sub (A B : Matrix m n R) :
    frob2 (A - B) = frob2 A - 2 * (Aᵀ * B).trace + frob2 B := by
  unfold frob2
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
  rw [trace_cross B A]; ring

/-- First-order (linear) gap form. Needs only equal Gram traces and a frame `W⋆`;
no symmetry of `H`. -/
theorem fan_hoffman_gap_linear [DecidableEq n] {W Ws : Matrix m n R} (H : Matrix n n R)
    (hG : (Wᵀ * W).trace = (Wsᵀ * Ws).trace) (hWs : IsFrame Ws) :
    frob2 (W - Ws * H) - frob2 (Ws - Ws * H) = 2 * H.trace - 2 * (Wᵀ * (Ws * H)).trace := by
  have hs : (Wsᵀ * (Ws * H)).trace = H.trace := by
    unfold IsFrame at hWs; rw [← Matrix.mul_assoc, hWs, Matrix.one_mul]
  rw [frob2_sub, frob2_sub, hs]
  unfold frob2
  rw [hG]; ring

/-- **Exact gap on a Gram level set (any commutative ring).** If `Wᵀ W = W⋆ᵀ W⋆` and `Hᵀ = H`
then the excess distortion is the `H`-sandwich of `W − W⋆`. No orthonormality is needed. -/
theorem fan_hoffman_gap_gram {W Ws : Matrix m n R} {H : Matrix n n R}
    (hG : Wᵀ * W = Wsᵀ * Ws) (hH : Hᵀ = H) :
    frob2 (W - Ws * H) - frob2 (Ws - Ws * H) = ((W - Ws) * H * (W - Ws)ᵀ).trace := by
  have key : (Wsᵀ * (W * H)).trace = (Wᵀ * (Ws * H)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hH, Matrix.mul_assoc, Matrix.trace_mul_comm H,
      Matrix.mul_assoc]
  have hww : (Wᵀ * (W * H)).trace = (Wsᵀ * (Ws * H)).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hG]
  have hWW : frob2 W = frob2 Ws := by unfold frob2; rw [hG]
  have hr : ((W - Ws) * H * (W - Ws)ᵀ).trace =
      (Wᵀ * (W * H)).trace - (Wᵀ * (Ws * H)).trace - (Wsᵀ * (W * H)).trace
        + (Wsᵀ * (Ws * H)).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
    ring
  rw [hr, frob2_sub, frob2_sub, hWW, hww, key]; ring

/-- **V8-M09 core: exact square-root-free Fan–Hoffman Frobenius gap identity.**
Over any commutative ring, for frames `W`, `W⋆` and `Hᵀ = H`, with `M = W⋆ H`:
`‖W − M‖² − ‖W⋆ − M‖² = tr((W − W⋆) H (W − W⋆)ᵀ)`. -/
theorem fan_hoffman_gap_exact [DecidableEq n] {W Ws M : Matrix m n R} {H : Matrix n n R} (hW : IsFrame W)
    (hWs : IsFrame Ws) (hM : M = Ws * H) (hH : Hᵀ = H) :
    frob2 (W - M) - frob2 (Ws - M) = ((W - Ws) * H * (W - Ws)ᵀ).trace := by
  subst hM
  unfold IsFrame at hW hWs
  exact fan_hoffman_gap_gram (by rw [hW, hWs]) hH

theorem frame_mul_orth [DecidableEq n] {U : Matrix m n R} (hU : IsFrame U) {Q : Matrix n n R}
    (hQ : Qᵀ * Q = 1) : IsFrame (U * Q) := by
  unfold IsFrame at hU ⊢
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, hQ]

omit [Fintype n] in
theorem orth_mul_frame [DecidableEq m] [DecidableEq n] {V : Matrix m m R} (hV : Vᵀ * V = 1) {U : Matrix m n R}
    (hU : IsFrame U) : IsFrame (V * U) := by
  unfold IsFrame at hU ⊢
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, hU]

theorem frob2_orth_left [DecidableEq m] {V : Matrix m m R} (hV : Vᵀ * V = 1) (A : Matrix m n R) :
    frob2 (V * A) = frob2 A := by
  unfold frob2
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]

theorem frob2_orth_right [DecidableEq n] {Q : Matrix n n R} (hQ : Q * Qᵀ = 1) (A : Matrix m n R) :
    frob2 (A * Q) = frob2 A := by
  unfold frob2
  rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hQ, Matrix.mul_one]

/-- Permutation matrices are orthogonal (`S_K ⊂ O(K)`). -/
theorem permMatrix_isOrth [DecidableEq n] (σ : Equiv.Perm n) : IsOrth (σ.permMatrix R) := by
  constructor
  · rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]
  · rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]

end Ring

/-! ## Part II. Real layer: PSD / PD quadratic forms, unique optimality -/

section Real

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Positive semidefinite (real quadratic-form sense). -/
def PSD (H : Matrix n n ℝ) : Prop := ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (H *ᵥ v)

/-- Positive definite (real quadratic-form sense). -/
def PD (H : Matrix n n ℝ) : Prop := ∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (H *ᵥ v)

theorem PD.psd {H : Matrix n n ℝ} (h : PD H) : PSD H := by
  intro v
  by_cases hv : v = 0
  · subst hv; simp
  · exact (h v hv).le

/-- Bridge: Mathlib's `Matrix.PosDef` gives `PD`. -/
theorem pd_of_posDef {H : Matrix n n ℝ} (hp : H.PosDef) : PD H := fun v hv => by
  simpa using hp.dotProduct_mulVec_pos hv

/-- Bridge: symmetric + `PD` gives Mathlib's `Matrix.PosDef`. -/
theorem posDef_of_pd {H : Matrix n n ℝ} (hH : Hᵀ = H) (hpd : PD H) : H.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hH)
    (fun x hx => by simpa using hpd x hx)

theorem trace_sandwich (D : Matrix m n ℝ) (H : Matrix n n ℝ) :
    (D * H * Dᵀ).trace = ∑ i, D i ⬝ᵥ (H *ᵥ D i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem lowdin_global_min [DecidableEq n] {W Ws M : Matrix m n ℝ} {H : Matrix n n ℝ} (hW : IsFrame W)
    (hWs : IsFrame Ws) (hM : M = Ws * H) (hH : Hᵀ = H) (hpsd : PSD H) :
    frob2 (Ws - M) ≤ frob2 (W - M) := by
  have g := fan_hoffman_gap_exact hW hWs hM hH
  rw [trace_sandwich] at g
  have : 0 ≤ ∑ i, (W - Ws) i ⬝ᵥ (H *ᵥ (W - Ws) i) :=
    Finset.sum_nonneg fun i _ => hpsd _
  linarith

theorem lowdin_unique_minimizer [DecidableEq n] {W Ws M : Matrix m n ℝ} {H : Matrix n n ℝ} (hW : IsFrame W)
    (hWs : IsFrame Ws) (hM : M = Ws * H) (hH : Hᵀ = H) (hpd : PD H)
    (heq : frob2 (W - M) = frob2 (Ws - M)) : W = Ws := by
  have g := fan_hoffman_gap_exact hW hWs hM hH
  rw [trace_sandwich, heq, sub_self] at g
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hpd.psd ((W - Ws) i)).mp g.symm
  have hrow : ∀ i, (W - Ws) i = 0 := by
    intro i
    by_contra hne
    have := hpd _ hne
    rw [hz i (Finset.mem_univ _)] at this
    exact lt_irrefl _ this
  have : W - Ws = 0 := by ext i j; exact congrFun (hrow i) j
  exact sub_eq_zero.mp this

theorem lowdin_strict [DecidableEq n] {W Ws M : Matrix m n ℝ} {H : Matrix n n ℝ} (hW : IsFrame W)
    (hWs : IsFrame Ws) (hM : M = Ws * H) (hH : Hᵀ = H) (hpd : PD H) (hne : W ≠ Ws) :
    frob2 (Ws - M) < frob2 (W - M) :=
  lt_of_le_of_ne (lowdin_global_min hW hWs hM hH hpd.psd)
    (fun h => hne (lowdin_unique_minimizer hW hWs hM hH hpd h.symm))

/-- **V8-M09: unique global Löwdin optimality.** With `M = W⋆ H`, `H` symmetric PD, the value
`‖W⋆ − M‖²` is the least distortion over all frames, attained only at `W⋆`, and every other
frame is strictly worse. -/
theorem lowdin_isLeast_unique [DecidableEq n] {Ws M : Matrix m n ℝ} {H : Matrix n n ℝ}
    (hWs : IsFrame Ws) (hM : M = Ws * H) (hH : Hᵀ = H) (hpd : PD H) :
    IsLeast {x : ℝ | ∃ W : Matrix m n ℝ, IsFrame W ∧ x = frob2 (W - M)} (frob2 (Ws - M)) ∧
    (∀ W : Matrix m n ℝ, IsFrame W → frob2 (W - M) = frob2 (Ws - M) → W = Ws) ∧
    (∀ W : Matrix m n ℝ, IsFrame W → W ≠ Ws → frob2 (Ws - M) < frob2 (W - M)) :=
  ⟨⟨⟨Ws, hWs, rfl⟩, by
      rintro x ⟨W, hW, rfl⟩
      exact lowdin_global_min hW hWs hM hH hpd.psd⟩,
    fun W hW heq => lowdin_unique_minimizer hW hWs hM hH hpd heq,
    fun W hW hne => lowdin_strict hW hWs hM hH hpd hne⟩

theorem quad_conj (Q H : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((Qᵀ * H * Q) *ᵥ v) = (Q *ᵥ v) ⬝ᵥ (H *ᵥ (Q *ᵥ v)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- **V8-M09: two-sided `O(m) × O(K)` equivariance.** If `W⋆` is the Löwdin factor of
`M = W⋆ H`, then for `U` with `UᵀU = 1` and orthogonal `Q`, the problem for `U M Q` has the
Löwdin factorisation `(U W⋆ Q)(Qᵀ H Q)`, its unique nearest frame is `U W⋆ Q`, and the optimal
value is unchanged. -/
theorem lowdin_orth_equivariant [DecidableEq m] [DecidableEq n] {Ws : Matrix m n ℝ} {H : Matrix n n ℝ}
    (hWs : IsFrame Ws) (hH : Hᵀ = H) (hpd : PD H)
    {U : Matrix m m ℝ} (hU : Uᵀ * U = 1) {Q : Matrix n n ℝ} (hQ : IsOrth Q) :
    IsFrame (U * Ws * Q) ∧ U * (Ws * H) * Q = (U * Ws * Q) * (Qᵀ * H * Q) ∧
    (Qᵀ * H * Q)ᵀ = Qᵀ * H * Q ∧ PD (Qᵀ * H * Q) ∧
    (∀ W, IsFrame W → frob2 (U * Ws * Q - U * (Ws * H) * Q) ≤ frob2 (W - U * (Ws * H) * Q)) ∧
    (∀ W, IsFrame W → frob2 (W - U * (Ws * H) * Q) = frob2 (U * Ws * Q - U * (Ws * H) * Q) →
      W = U * Ws * Q) ∧
    frob2 (U * Ws * Q - U * (Ws * H) * Q) = frob2 (Ws - Ws * H) := by
  have hF : IsFrame (U * Ws * Q) := frame_mul_orth (orth_mul_frame hU hWs) hQ.1
  have hM' : U * (Ws * H) * Q = (U * Ws * Q) * (Qᵀ * H * Q) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ, hQ.2, Matrix.one_mul]
  have hH' : (Qᵀ * H * Q)ᵀ = Qᵀ * H * Q := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH,
      Matrix.mul_assoc]
  have hpd' : PD (Qᵀ * H * Q) := by
    intro v hv
    rw [quad_conj]
    refine hpd _ fun h0 => hv ?_
    have : Qᵀ *ᵥ (Q *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hQ.1, Matrix.one_mulVec]
    rw [← this, h0, Matrix.mulVec_zero]
  have hval : frob2 (U * Ws * Q - U * (Ws * H) * Q) = frob2 (Ws - Ws * H) := by
    rw [show U * Ws * Q - U * (Ws * H) * Q = U * (Ws - Ws * H) * Q by
      rw [Matrix.mul_sub, Matrix.sub_mul], frob2_orth_right hQ.2, frob2_orth_left hU]
  exact ⟨hF, hM', hH', hpd', fun W hW => lowdin_global_min hW hF hM' hH' hpd'.psd,
    fun W hW heq => lowdin_unique_minimizer hW hF hM' hH' hpd' heq, hval⟩

/-- **`S_K` equivariance (all `K!` column orders).** For every permutation `σ` with permutation
matrix `P`, the unique nearest frame of `M P` is `W⋆ P`, at the same optimal value. -/
theorem lowdin_perm_equivariant [DecidableEq m] [DecidableEq n] {Ws : Matrix m n ℝ} {H : Matrix n n ℝ}
    (hWs : IsFrame Ws) (hH : Hᵀ = H) (hpd : PD H) (σ : Equiv.Perm n) :
    IsFrame (Ws * σ.permMatrix ℝ) ∧
    (∀ W, IsFrame W → frob2 (W - Ws * H * σ.permMatrix ℝ) =
        frob2 (Ws * σ.permMatrix ℝ - Ws * H * σ.permMatrix ℝ) → W = Ws * σ.permMatrix ℝ) ∧
    (∀ W, IsFrame W → frob2 (Ws * σ.permMatrix ℝ - Ws * H * σ.permMatrix ℝ) ≤
        frob2 (W - Ws * H * σ.permMatrix ℝ)) ∧
    frob2 (Ws * σ.permMatrix ℝ - Ws * H * σ.permMatrix ℝ) = frob2 (Ws - Ws * H) := by
  obtain ⟨hF, -, -, -, hmin, huniq, hval⟩ :=
    lowdin_orth_equivariant hWs hH hpd (U := 1) (by simp) (permMatrix_isOrth σ)
  simp only [Matrix.one_mul] at hF hmin huniq hval
  exact ⟨hF, huniq, hmin, hval⟩

/-! ### Householder reflections and the sharp converses -/

/-- Rank-one outer product `v vᵀ`. -/
def outer (v : n → ℝ) : Matrix n n ℝ := Matrix.of fun i j => v i * v j

/-- Squared Euclidean norm `∑ vᵢ²`. -/
def sqn (v : n → ℝ) : ℝ := ∑ i, v i * v i

/-- Householder reflection `1 − (2/‖v‖²) v vᵀ` (square-root-free). -/
def householder [DecidableEq n] (v : n → ℝ) : Matrix n n ℝ := 1 - (2 / sqn v) • outer v

theorem sqn_pos {v : n → ℝ} (hv : v ≠ 0) : 0 < sqn v := by
  unfold sqn
  have h0 : 0 ≤ ∑ i, v i * v i := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    apply hv
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp h.symm i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.mp this

omit [Fintype n] in
theorem outer_transpose (v : n → ℝ) : (outer v)ᵀ = outer v := by
  ext i j; simp [outer, mul_comm]

theorem outer_mul_outer (v : n → ℝ) : outer v * outer v = sqn v • outer v := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, sqn,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem householder_symm [DecidableEq n] (v : n → ℝ) : (householder v)ᵀ = householder v := by
  unfold householder
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, outer_transpose]

theorem householder_sq [DecidableEq n] {v : n → ℝ} (hv : v ≠ 0) : householder v * householder v = 1 := by
  have hc : (2 / sqn v) * sqn v = 2 := div_mul_cancel₀ 2 (sqn_pos hv).ne'
  unfold householder
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, outer_mul_outer, smul_smul]
  rw [hc]
  module

theorem householder_isOrth [DecidableEq n] {v : n → ℝ} (hv : v ≠ 0) : IsOrth (householder v) := by
  rw [IsOrth, householder_symm]
  exact ⟨householder_sq hv, householder_sq hv⟩

theorem trace_outer_mul (v : n → ℝ) (H : Matrix n n ℝ) :
    (outer v * H).trace = v ⬝ᵥ (H *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outer, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Householder gap (exact).** Reflecting the Löwdin candidate by `Q_v` changes the
distortion by exactly `(4/‖v‖²) · vᵀ H v`. No symmetry of `H` is assumed. -/
theorem householder_gap [DecidableEq n] {Ws : Matrix m n ℝ} (hWs : IsFrame Ws) {v : n → ℝ} (hv : v ≠ 0)
    (H : Matrix n n ℝ) :
    frob2 (Ws * householder v - Ws * H) - frob2 (Ws - Ws * H) =
      (4 / sqn v) * (v ⬝ᵥ (H *ᵥ v)) := by
  have hF : IsFrame (Ws * householder v) := frame_mul_orth hWs (householder_isOrth hv).1
  have hG : ((Ws * householder v)ᵀ * (Ws * householder v)).trace = (Wsᵀ * Ws).trace := by
    unfold IsFrame at hF hWs; rw [hF, hWs]
  have e : (Ws * householder v)ᵀ * (Ws * H) = householder v * H := by
    unfold IsFrame at hWs
    rw [Matrix.transpose_mul, householder_symm, Matrix.mul_assoc, ← Matrix.mul_assoc Wsᵀ, hWs,
      Matrix.one_mul]
  have t : (householder v * H).trace = H.trace - (2 / sqn v) * (v ⬝ᵥ (H *ᵥ v)) := by
    unfold householder
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
      trace_outer_mul, smul_eq_mul]
  rw [fan_hoffman_gap_linear H hG hWs, e, t]; ring

/-- **Converse (PSD is necessary).** If `W⋆` minimizes `‖W − W⋆H‖²` over all frames, then the
quadratic form of `H` is positive semidefinite. Holds for every `H` (no symmetry assumed). -/
theorem lowdin_minimizer_forces_psd [DecidableEq n] {Ws : Matrix m n ℝ} (hWs : IsFrame Ws) (H : Matrix n n ℝ)
    (hmin : ∀ W : Matrix m n ℝ, IsFrame W → frob2 (Ws - Ws * H) ≤ frob2 (W - Ws * H)) :
    PSD H := by
  intro v
  by_cases hv : v = 0
  · subst hv; simp
  have g := householder_gap hWs hv H
  have hle := hmin _ (frame_mul_orth hWs (householder_isOrth hv).1)
  have hc : 0 < 4 / sqn v := div_pos (by norm_num) (sqn_pos hv)
  by_contra hneg
  have : (4 / sqn v) * (v ⬝ᵥ (H *ᵥ v)) < 0 := mul_neg_of_pos_of_neg hc (not_le.mp hneg)
  linarith

/-- **Converse (PD is necessary for uniqueness).** If `W⋆` is the unique minimizer over all
frames, then `H`'s quadratic form is positive definite: a null direction `v` would give a
distinct Householder-reflected minimizer. -/
theorem lowdin_uniqueness_forces_pd [DecidableEq n] {Ws : Matrix m n ℝ} (hWs : IsFrame Ws) (H : Matrix n n ℝ)
    (hmin : ∀ W : Matrix m n ℝ, IsFrame W → frob2 (Ws - Ws * H) ≤ frob2 (W - Ws * H))
    (huniq : ∀ W : Matrix m n ℝ, IsFrame W → frob2 (W - Ws * H) = frob2 (Ws - Ws * H) →
      W = Ws) :
    PD H := by
  intro v hv
  rcases (lowdin_minimizer_forces_psd hWs H hmin v).lt_or_eq with h | h
  · exact h
  exfalso
  have g := householder_gap hWs hv H
  rw [← h, mul_zero, sub_eq_zero] at g
  have hfix := huniq _ (frame_mul_orth hWs (householder_isOrth hv).1) g
  have hQ : householder v = 1 := by
    unfold IsFrame at hWs
    calc householder v = Wsᵀ * (Ws * householder v) := by
          rw [← Matrix.mul_assoc, hWs, Matrix.one_mul]
      _ = 1 := by rw [hfix, hWs]
  unfold householder at hQ
  have hz : (2 / sqn v) • outer v = 0 := sub_eq_self.mp hQ
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hii := congrFun (congrFun hz i) i
  rw [Matrix.smul_apply, smul_eq_mul, outer, Matrix.of_apply, Matrix.zero_apply] at hii
  rcases mul_eq_zero.mp hii with h1 | h1
  · exact (div_pos (by norm_num : (0 : ℝ) < 2) (sqn_pos hv)).ne' h1
  · exact hi (mul_self_eq_zero.mp h1)

/-- **Sharp characterization (minimality).** For symmetric `H` and a frame `W⋆`:
`W⋆` is a global minimizer of `‖W − W⋆H‖²` over frames iff `H` is PSD. -/
theorem lowdin_min_iff_psd [DecidableEq n] {Ws : Matrix m n ℝ} (hWs : IsFrame Ws) {H : Matrix n n ℝ}
    (hH : Hᵀ = H) :
    (∀ W : Matrix m n ℝ, IsFrame W → frob2 (Ws - Ws * H) ≤ frob2 (W - Ws * H)) ↔ PSD H :=
  ⟨lowdin_minimizer_forces_psd hWs H, fun hp _ hW => lowdin_global_min hW hWs rfl hH hp⟩

/-- **Sharp characterization (unique minimality).** For symmetric `H` and a frame `W⋆`:
`W⋆` is the unique global minimizer iff `H` is PD. -/
theorem lowdin_unique_iff_pd [DecidableEq n] {Ws : Matrix m n ℝ} (hWs : IsFrame Ws) {H : Matrix n n ℝ}
    (hH : Hᵀ = H) :
    ((∀ W : Matrix m n ℝ, IsFrame W → frob2 (Ws - Ws * H) ≤ frob2 (W - Ws * H)) ∧
      (∀ W : Matrix m n ℝ, IsFrame W → frob2 (W - Ws * H) = frob2 (Ws - Ws * H) → W = Ws)) ↔
      PD H :=
  ⟨fun h => lowdin_uniqueness_forces_pd hWs H h.1 h.2, fun hp =>
    ⟨fun _ hW => lowdin_global_min hW hWs rfl hH hp.psd,
      fun _ hW heq => lowdin_unique_minimizer hW hWs rfl hH hp heq⟩⟩

/-! ### The literal Löwdin map `M (MᵀM)^{-1/2}` -/

/-- Square-root-free Gram identity: `M = W⋆ H`, `Hᵀ = H` gives `MᵀM = H²`, i.e. `H = G^{1/2}`. -/
theorem gram_eq_sq [DecidableEq n] {Ws : Matrix m n ℝ} {H : Matrix n n ℝ} (hWs : IsFrame Ws) (hH : Hᵀ = H) :
    (Ws * H)ᵀ * (Ws * H) = H * H := by
  unfold IsFrame at hWs
  rw [Matrix.transpose_mul, hH, Matrix.mul_assoc, ← Matrix.mul_assoc Wsᵀ, hWs, Matrix.one_mul]

/-- `G^{1/2}` for `G = MᵀM` (Mathlib continuous functional calculus). -/
def gramRoot [DecidableEq n] (M : Matrix m n ℝ) : Matrix n n ℝ := CFC.sqrt (Mᵀ * M)

/-- The Löwdin map `M ↦ M G^{-1/2}`. -/
def lowdinMap [DecidableEq n] (M : Matrix m n ℝ) : Matrix m n ℝ := M * (gramRoot M)⁻¹

theorem polar_certificate [DecidableEq n] (M : Matrix m n ℝ) (h : IsUnit (Mᵀ * M)) :
    (gramRoot M).PosDef ∧ IsFrame (lowdinMap M) ∧ lowdinMap M * gramRoot M = M := by
  have g : 0 ≤ Mᵀ * M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self M).nonneg
  have p : (gramRoot M).PosDef :=
    (CFC.sqrt_nonneg (Mᵀ * M)).posSemidef.posDef_iff_isUnit.mpr
      ((CFC.isUnit_sqrt_iff _ g).mpr h)
  have s : (gramRoot M)⁻¹ᵀ = (gramRoot M)⁻¹ := (isHermitian_iff_isSymm.mp p.isHermitian).inv
  have e : gramRoot M * gramRoot M = Mᵀ * M := CFC.sqrt_mul_sqrt_self _ g
  have i := Matrix.nonsing_inv_mul (gramRoot M) (isUnit_iff_isUnit_det _ |>.mp p.isUnit)
  have j := Matrix.mul_nonsing_inv (gramRoot M) (isUnit_iff_isUnit_det _ |>.mp p.isUnit)
  refine ⟨p, ?_, ?_⟩
  · rw [IsFrame, lowdinMap, Matrix.transpose_mul, s, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ,
      ← e, Matrix.mul_assoc (gramRoot M), j, Matrix.mul_one, i]
  · rw [lowdinMap, Matrix.mul_assoc, i, Matrix.mul_one]

/-- **V8-M09: the Löwdin map is the unique nearest frame** whenever `G = MᵀM` is invertible. -/
theorem lowdinMap_isLeast_unique [DecidableEq n] (M : Matrix m n ℝ) (h : IsUnit (Mᵀ * M)) :
    IsFrame (lowdinMap M) ∧
    IsLeast {x : ℝ | ∃ W : Matrix m n ℝ, IsFrame W ∧ x = frob2 (W - M)}
      (frob2 (lowdinMap M - M)) ∧
    (∀ W : Matrix m n ℝ, IsFrame W → frob2 (W - M) = frob2 (lowdinMap M - M) →
      W = lowdinMap M) := by
  obtain ⟨p, hF, he⟩ := polar_certificate M h
  have hS : (gramRoot M)ᵀ = gramRoot M := isHermitian_iff_isSymm.mp p.isHermitian
  obtain ⟨h1, h2, -⟩ := lowdin_isLeast_unique hF he.symm hS (pd_of_posDef p)
  exact ⟨hF, h1, h2⟩

/-- **Polar identification.** On `M = W⋆ H` with `H` symmetric PD, `G = MᵀM = H²` is
invertible and the Löwdin map returns exactly `W⋆`: `W⋆ = M G^{-1/2}`. -/
theorem polar_identified [DecidableEq n] {Ws : Matrix m n ℝ} {H : Matrix n n ℝ} (hWs : IsFrame Ws)
    (hH : Hᵀ = H) (hpd : PD H) :
    IsUnit ((Ws * H)ᵀ * (Ws * H)) ∧ lowdinMap (Ws * H) = Ws := by
  have hp := posDef_of_pd hH hpd
  have hu : IsUnit ((Ws * H)ᵀ * (Ws * H)) := by
    rw [gram_eq_sq hWs hH]; exact hp.isUnit.mul hp.isUnit
  refine ⟨hu, ?_⟩
  obtain ⟨hF, ⟨-, hlow⟩, -⟩ := lowdinMap_isLeast_unique (Ws * H) hu
  obtain ⟨-, huniq, -⟩ := lowdin_isLeast_unique hWs rfl hH hpd
  exact huniq _ hF
    (le_antisymm (hlow ⟨Ws, hWs, rfl⟩) (lowdin_global_min hF hWs rfl hH hpd.psd))

end Real

/-! ## Part III. Countermodels (necessity of PSD and of PD / nonsingularity) -/

/-- **Countermodel (PSD is necessary).** `M = 1 · (−1)` with `H = −1` symmetric but not PSD:
the would-be factor `W⋆ = 1` is beaten strictly by the frame `−1` (distortion `0 < 8`). -/
theorem psd_necessary_countermodel :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1 * (-1)
    IsFrame (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ IsFrame (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (-1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -1 ∧ ¬ PSD (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    frob2 ((-1 : Matrix (Fin 2) (Fin 2) ℝ) - M) = 0 ∧
    frob2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M) = 8 ∧
    frob2 ((-1 : Matrix (Fin 2) (Fin 2) ℝ) - M) < frob2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M) := by
  intro M
  have h8 : frob2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M) = 8 := by
    simp only [M, frob2]
    simp [Matrix.trace, Fin.sum_univ_succ, Matrix.mul_apply, Matrix.one_apply]; norm_num
  have h0 : frob2 ((-1 : Matrix (Fin 2) (Fin 2) ℝ) - M) = 0 := by
    simp [M, frob2]
  refine ⟨by simp [IsFrame], by simp [IsFrame], by simp, fun h => ?_, h0, h8,
    by rw [h0, h8]; norm_num⟩
  have := h (fun _ => 1)
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ] at this
  norm_num at this

/-- **Countermodel (PD / nonsingularity is necessary for uniqueness).** For `H = diag(1, 0)`
(symmetric PSD but singular, `M = diag(1,0)` rank-deficient), the frames `1` and
`diag(1, −1)` are two distinct global minimizers. -/
theorem singular_nonunique_countermodel :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let W2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    IsFrame (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ IsFrame W2 ∧ W2 ≠ 1 ∧ PSD M ∧ ¬ PD M ∧
    frob2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M) = frob2 (W2 - M) ∧
    (∀ W : Matrix (Fin 2) (Fin 2) ℝ, IsFrame W →
      frob2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M) ≤ frob2 (W - M)) ∧
    (∀ W : Matrix (Fin 2) (Fin 2) ℝ, IsFrame W → frob2 (W2 - M) ≤ frob2 (W - M)) := by
  intro M W2
  have hM1 : M = 1 * M := (Matrix.one_mul M).symm
  have hMs : Mᵀ = M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hpsd : PSD M := by
    intro v; simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]; nlinarith [sq_nonneg (v 0)]
  have hmin : ∀ W : Matrix (Fin 2) (Fin 2) ℝ, IsFrame W →
      frob2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M) ≤ frob2 (W - M) := fun W hW =>
    lowdin_global_min hW (by simp [IsFrame]) hM1 hMs hpsd
  have heq : frob2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) - M) = frob2 (W2 - M) := by
    simp only [M, W2, frob2]
    simp [Matrix.trace, Fin.sum_univ_succ, Matrix.mul_apply, Matrix.one_apply]
  refine ⟨by simp [IsFrame], ?_, fun h => ?_, hpsd, fun h => ?_, heq, hmin,
    fun W hW => heq ▸ hmin W hW⟩
  · unfold IsFrame W2; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · have := congrFun (congrFun h 1) 1
    simp [W2] at this; norm_num at this
  · have := h ![0, 1] (by intro h0; have := congrFun h0 1; simp at this)
    simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_succ] at this

/-! ## Part IV. Concrete nontrivial realizability witnesses -/

/-- PD criterion for a symmetric `2×2` block: `a > 0`, `ad − b² > 0`. -/
theorem pd_two {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b * b) : PD !![a, b; b, d] := by
  intro v hv
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  simp
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro h0; exact hv (by ext i; fin_cases i <;> simp [h0, h1])
    rw [h1]
    nlinarith [mul_self_pos.mpr h0]
  · nlinarith [sq_nonneg (a * v 0 + b * v 1), mul_pos hdet (mul_self_pos.mpr h1)]

/-- `3×2` frame with rational entries. -/
def Ua : Matrix (Fin 3) (Fin 2) ℝ := !![2/3, 2/3; 2/3, -1/3; 1/3, -2/3]
/-- Symmetric PD factor `[[4,3],[3,4]]` (eigenvalues 7, 1). -/
def H43 : Matrix (Fin 2) (Fin 2) ℝ := !![4, 3; 3, 4]
/-- Rational rotation (QR factor of `H43`). -/
def Q43 : Matrix (Fin 2) (Fin 2) ℝ := !![4/5, -3/5; 3/5, 4/5]

theorem Ua_frame : IsFrame Ua := by
  unfold IsFrame Ua; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem Q43_orth : IsOrth Q43 := by
  unfold IsOrth Q43; constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem H43_symm : H43ᵀ = H43 := by
  unfold H43; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem H43_pd : PD H43 := pd_two (by norm_num) (by norm_num)

/-- **Witness 1 (rectangular `d = 3 > K = 2`).** `M = Ua · H43`: the Löwdin map returns `Ua`;
`Ua` is the unique strict minimizer; the competing frame `Ua · Q43` (the QR factor) has
distortion `196/5` vs `36`, and the gap `16/5` equals the sandwich trace computed entrywise. -/
theorem witness_rect_3x2 :
    IsFrame Ua ∧ PD H43 ∧ lowdinMap (Ua * H43) = Ua ∧
    frob2 (Ua - Ua * H43) = 36 ∧ frob2 (Ua * Q43 - Ua * H43) = 196 / 5 ∧
    ((Ua * Q43 - Ua) * H43 * (Ua * Q43 - Ua)ᵀ).trace = 16 / 5 ∧
    (∀ W, IsFrame W → W ≠ Ua → frob2 (Ua - Ua * H43) < frob2 (W - Ua * H43)) := by
  have h36 : frob2 (Ua - Ua * H43) = 36 := by
    simp only [frob2, Ua, H43]
    simp [Matrix.trace, Fin.sum_univ_succ, Matrix.mul_apply]; norm_num
  have h39 : frob2 (Ua * Q43 - Ua * H43) = 196 / 5 := by
    simp only [frob2, Ua, H43, Q43]
    simp [Matrix.trace, Fin.sum_univ_succ, Matrix.mul_apply]; norm_num
  have hs : ((Ua * Q43 - Ua) * H43 * (Ua * Q43 - Ua)ᵀ).trace = 16 / 5 := by
    rw [trace_sandwich]
    simp only [Ua, H43, Q43]
    simp [Fin.sum_univ_succ, dotProduct, Matrix.mulVec]; norm_num
  exact ⟨Ua_frame, H43_pd, (polar_identified Ua_frame H43_symm H43_pd).2, h36, h39, hs,
    fun W hW hne => lowdin_strict hW Ua_frame rfl H43_symm H43_pd hne⟩

/-- Rational rotation by the `(3,4,5)` angle. -/
def Rot : Matrix (Fin 2) (Fin 2) ℝ := !![3/5, -4/5; 4/5, 3/5]
/-- Symmetric PD factor `[[2,−1],[−1,2]]` (eigenvalues 1, 3). -/
def H21 : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]

theorem Rot_orth : IsOrth Rot := by
  unfold IsOrth Rot; constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem H21_symm : H21ᵀ = H21 := by
  unfold H21; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem H21_pd : PD H21 := pd_two (by norm_num) (by norm_num)

/-- **Witness 2 (square rotation + `S_2`).** `M = Rot · H21`: Löwdin map returns `Rot`;
optimal value `4`; identity frame has distortion `36/5`, gap `16/5` = sandwich trace;
under the column swap `σ = (0 1)` the unique minimizer of `M P_σ` is `Rot P_σ`, value `4`. -/
theorem witness_rot_2x2 :
    IsFrame Rot ∧ PD H21 ∧ lowdinMap (Rot * H21) = Rot ∧
    frob2 (Rot - Rot * H21) = 4 ∧ frob2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Rot * H21) = 36 / 5 ∧
    (((1 : Matrix (Fin 2) (Fin 2) ℝ) - Rot) * H21 * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Rot)ᵀ).trace
      = 16 / 5 ∧
    frob2 (Rot * (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ -
      Rot * H21 * (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) = 4 ∧
    (∀ W, IsFrame W → frob2 (W - Rot * H21 * (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) =
      frob2 (Rot * (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ -
        Rot * H21 * (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) →
      W = Rot * (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) := by
  have hF : IsFrame Rot := Rot_orth.1
  have h4 : frob2 (Rot - Rot * H21) = 4 := by
    simp only [frob2, Rot, H21]
    simp [Matrix.trace, Fin.sum_univ_succ, Matrix.mul_apply]; norm_num
  have h36 : frob2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Rot * H21) = 36 / 5 := by
    simp only [frob2, Rot, H21]
    simp [Matrix.trace, Fin.sum_univ_succ, Matrix.mul_apply, Matrix.one_apply]; norm_num
  have hs : (((1 : Matrix (Fin 2) (Fin 2) ℝ) - Rot) * H21 *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Rot)ᵀ).trace = 16 / 5 := by
    simp only [Rot, H21]
    simp [Matrix.trace, Fin.sum_univ_succ, Matrix.mul_apply, Matrix.one_apply]; norm_num
  obtain ⟨-, huniq, -, hval⟩ := lowdin_perm_equivariant hF H21_symm H21_pd
    (Equiv.swap (0 : Fin 2) 1)
  exact ⟨hF, H21_pd, (polar_identified hF H21_symm H21_pd).2, h4, h36, hs, hval.trans h4,
    huniq⟩

end V8M09
