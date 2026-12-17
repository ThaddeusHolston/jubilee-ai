import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# V8-M10. Positive reduced QR, Löwdin, and sharp polar regret

Real rectangular matrices. The objective uses exactly the given M. A guard that
normalizes columns first must instantiate M with its normalized stack. PositiveQR
is a certificate of unpivoted reduced QR in the given column order. Full rank is
derived from this certificate. Spectral extrema require at least one column.
-/
set_option autoImplicit false
noncomputable section
namespace V8M10
open Matrix
open scoped MatrixOrder

abbrev Mat (d k : ℕ) := Matrix (Fin d) (Fin k) ℝ
variable {d k : ℕ}

def Frame (W : Mat d k) : Prop := Wᵀ * W = 1
def gram (M : Mat d k) : Mat k k := Mᵀ * M
def frob2 (D : Mat d k) : ℝ := (Dᵀ * D).trace
def loss (W M : Mat d k) : ℝ := frob2 (W - M)
def Nearest (M W : Mat d k) : Prop :=
  Frame W ∧ ∀ X, Frame X → loss W M ≤ loss X M

def root (M : Mat d k) : Mat k k := CFC.sqrt (gram M)
def lowdin (M : Mat d k) : Mat d k := M * (root M)⁻¹

structure PositiveQR (M Q : Mat d k) (R : Mat k k) : Prop where
  frame : Frame Q
  factor : M = Q * R
  upper : R.IsUpperTriangular
  pos : ∀ i, 0 < R i i

variable {U W M Q : Mat d k} {R H V : Mat k k}

theorem gram_product {n : ℕ} (hu : Frame U) (A : Mat k n) :
    gram (U * A) = Aᵀ * A := by
  unfold Frame at hu
  rw [gram, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]

theorem frame_product {n : ℕ} {V : Mat k n} (hu : Frame U) (hv : Frame V) : Frame (U * V) :=
  (gram_product hu V).trans hv

theorem loss_expansion (hw : Frame W) (M : Mat d k) :
    loss W M = (1 : Mat k k).trace + frob2 M - 2 * (Wᵀ * M).trace := by
  have hc : (Mᵀ * W).trace = (Wᵀ * M).trace := by
    rw [← trace_transpose (Mᵀ * W), transpose_mul, transpose_transpose]
  unfold Frame at hw
  unfold loss frob2
  rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hw,
    trace_sub, trace_sub, trace_sub, hc]
  ring

/-- The gap identity needs symmetry alone. -/
theorem polar_deficit (hu : Frame U) (hw : Frame W) (hs : Hᵀ = H) :
    loss W (U * H) - loss U (U * H) = ((W - U) * H * (W - U)ᵀ).trace := by
  rw [loss_expansion hw, loss_expansion hu, trace_mul_cycle (W - U) H (W - U)ᵀ]
  have cross : (Uᵀ * W * H).trace = (Wᵀ * U * H).trace := by
    rw [← trace_transpose (Uᵀ * W * H), transpose_mul, hs, transpose_mul,
      transpose_transpose, trace_mul_comm H]
  unfold Frame at hw hu
  simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    hw, hu, Matrix.one_mul, trace_sub, cross]
  ring

theorem sandwich_positive (hp : H.PosDef) {D : Mat d k} (hn : D ≠ 0) :
    0 < (D * H * Dᵀ).trace := by
  have entry (i : Fin d) : (D * H * Dᵀ).diag i =
      star (D.row i) ⬝ᵥ (H *ᵥ D.row i) := by
    rw [Matrix.mul_assoc, diag_apply, Matrix.mul_apply]
    simp [dotProduct, mulVec, Matrix.mul_apply]
  obtain ⟨i, hi⟩ : ∃ i, D.row i ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext fun i j => congrFun (h i) j)
  apply Finset.sum_pos' _ ⟨i, Finset.mem_univ _, by
    rw [entry]; exact hp.dotProduct_mulVec_pos hi⟩
  intro j _
  rw [entry]
  by_cases hj : D.row j = 0
  · simp [hj]
  · exact (hp.dotProduct_mulVec_pos hj).le

theorem polar_strict (hu : Frame U) (hp : H.PosDef) (hw : Frame W) (h : W ≠ U) :
    loss U (U * H) < loss W (U * H) := by
  apply sub_pos.mp
  rw [polar_deficit hu hw (isHermitian_iff_isSymm.mp hp.isHermitian).eq]
  exact sandwich_positive hp (sub_ne_zero.mpr h)

theorem polar_nearest_iff (hu : Frame U) (hp : H.PosDef) :
    Nearest (U * H) W ↔ W = U := by
  constructor
  · intro hw
    by_contra h
    exact (polar_strict hu hp hw.1 h).not_ge (hw.2 U hu)
  · rintro rfl
    refine ⟨hu, fun X hx => ?_⟩
    by_cases he : X = W
    · rw [he]
    · exact (polar_strict hu hp hx he).le

theorem gram_nonneg (M : Mat d k) : 0 ≤ gram M := by
  simpa only [gram, conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_conjTranspose_mul_self M).nonneg

theorem root_square (M : Mat d k) : root M * root M = gram M :=
  CFC.sqrt_mul_sqrt_self _ (gram_nonneg M)

theorem polar_certificate (h : IsUnit (gram M)) :
    (root M).PosDef ∧ Frame (lowdin M) ∧ lowdin M * root M = M := by
  have p : (root M).PosDef := (CFC.sqrt_nonneg (gram M)).posSemidef.posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff _ (gram_nonneg M)).mpr h)
  have s : (root M)⁻¹ᵀ = (root M)⁻¹ := (isHermitian_iff_isSymm.mp p.isHermitian).inv
  have e : root M * root M = Mᵀ * M := root_square M
  have i := Matrix.nonsing_inv_mul (root M) ((isUnit_iff_isUnit_det _).mp p.isUnit)
  have j := Matrix.mul_nonsing_inv (root M) ((isUnit_iff_isUnit_det _).mp p.isUnit)
  refine ⟨p, ?_, ?_⟩
  · rw [Frame, lowdin, transpose_mul, s, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ,
      ← e, Matrix.mul_assoc (root M), j, Matrix.mul_one, i]
  · rw [lowdin, Matrix.mul_assoc, i, Matrix.mul_one]

theorem lowdin_unique (h : IsUnit (gram M)) : Nearest M W ↔ W = lowdin M := by
  obtain ⟨p, hu, he⟩ := polar_certificate h
  have t := polar_nearest_iff (W := W) hu p
  rwa [he] at t

theorem lowdin_product (hu : Frame U) (hp : H.PosDef) : lowdin (U * H) = U := by
  have g : IsUnit (gram (U * H)) := by
    rw [gram_product hu, (isHermitian_iff_isSymm.mp hp.isHermitian).eq]
    exact hp.isUnit.mul hp.isUnit
  exact (polar_nearest_iff hu hp).mp ((lowdin_unique g).mpr rfl)

theorem PositiveQR.full_rank (qr : PositiveQR M Q R) : IsUnit (gram M) := by
  have det : R.det ≠ 0 := qr.upper.det_ne_zero_iff.mpr fun i => (qr.pos i).ne'
  rw [qr.factor, gram_product qr.frame, isUnit_iff_isUnit_det, det_mul, det_transpose]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero det det)

/-- Induct on the row. Earlier rows are already diagonal, so the inner
product of columns i and j reduces to the single term Rii Rij. -/
theorem upper_diagonal_of_gram (ht : R.IsUpperTriangular)
    (hn : ∀ i, R i i ≠ 0) (hg : (Rᵀ * R).IsDiag) : R.IsDiag := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro j hij
    have h : (Rᵀ * R) i j = 0 := hg hij
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), transpose_apply] at h
    · exact (mul_eq_zero.mp h).resolve_left (hn i)
    · intro t _ hti
      rw [transpose_apply]
      rcases lt_or_gt_of_ne hti with hlt | hgt
      · rw [show R t i = 0 from ih t hlt hti, zero_mul]
      · rw [ht (i := t) (j := i) hgt, zero_mul]

theorem PositiveQR.diagonal_iff (qr : PositiveQR M Q R) :
    R.IsDiag ↔ (gram M).IsDiag := by
  rw [qr.factor, gram_product qr.frame]
  constructor
  · intro h
    rw [← h.diagonal_diag, diagonal_transpose, diagonal_mul_diagonal]
    exact isDiag_diagonal _
  · exact upper_diagonal_of_gram qr.upper (fun i => (qr.pos i).ne')

theorem PositiveQR.triangular_factor (qr : PositiveQR M Q R) : Qᵀ * M = R := by
  rw [qr.factor, ← Matrix.mul_assoc, show Qᵀ * Q = 1 from qr.frame, Matrix.one_mul]

/-- Exactly pairwise orthogonal input columns. No unit-norm assumption. -/
theorem positive_qr_nearest_iff_diagonal_gram (qr : PositiveQR M Q R) :
    Nearest M Q ↔ (gram M).IsDiag := by
  rw [← qr.diagonal_iff]
  constructor
  · intro h
    obtain ⟨hp, hu, he⟩ := polar_certificate qr.full_rank
    have eq := (lowdin_unique qr.full_rank).mp h
    have er : R = root M := by
      rw [← qr.triangular_factor, eq]
      exact (congrArg (fun X => (lowdin M)ᵀ * X) he.symm).trans
        (by rw [← Matrix.mul_assoc, show (lowdin M)ᵀ * lowdin M = 1 from hu, Matrix.one_mul])
    have hs : Rᵀ = R := by rw [er]; exact isHermitian_iff_isSymm.mp hp.isHermitian
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (congrArg (fun A : Mat k k => A i j) hs.symm).trans (qr.upper hlt)
    · exact qr.upper hgt
  · intro hd
    have hp : R.PosDef := hd.diagonal_diag ▸ (PosDef.diagonal (d := R.diag) qr.pos)
    rw [qr.factor]
    exact (polar_nearest_iff qr.frame hp).mpr rfl

theorem positive_qr_eq_lowdin_iff (qr : PositiveQR M Q R) :
    Q = lowdin M ↔ (gram M).IsDiag :=
  (lowdin_unique qr.full_rank).symm.trans (positive_qr_nearest_iff_diagonal_gram qr)

theorem positive_qr_strict_iff (qr : PositiveQR M Q R) :
    loss (lowdin M) M < loss Q M ↔ ¬ (gram M).IsDiag := by
  rw [← positive_qr_eq_lowdin_iff qr]
  constructor
  · rintro h eq
    rw [eq] at h
    exact lt_irrefl _ h
  · intro h
    obtain ⟨p, hu, he⟩ := polar_certificate qr.full_rank
    have t := polar_strict hu p qr.frame h
    rwa [he] at t

/-! ## Spectral resolution and attainable endpoints -/

theorem root_hermitian (M : Mat d k) : (root M).IsHermitian :=
  (CFC.sqrt_nonneg (gram M)).posSemidef.isHermitian

/-- Singular values, indexed by the orthonormal eigenbasis of the positive root.
No ordering, simplicity, or choice of signs in the basis is required. -/
def sigma (M : Mat d k) : Fin k → ℝ := (root_hermitian M).eigenvalues
def axes (M : Mat d k) : Mat k k := (root_hermitian M).eigenvectorUnitary

theorem axes_orthogonal (M : Mat d k) :
    Frame (axes M) ∧ axes M * (axes M)ᵀ = 1 := by
  let v := (root_hermitian M).eigenvectorUnitary
  have h : star (v.val) * v.val = 1 ∧ v.val * star (v.val) = 1 := v.property
  simp only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  exact h

theorem root_spectral (M : Mat d k) :
    root M = axes M * diagonal (sigma M) * (axes M)ᵀ := by
  simpa only [axes, sigma, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
    (root_hermitian M).spectral_theorem

theorem singular_values_positive (h : IsUnit (gram M)) (i : Fin k) :
    0 < sigma M i := (polar_certificate h).1.eigenvalues_pos i

theorem gram_spectral (M : Mat d k) :
    gram M = axes M * diagonal (fun i => sigma M i ^ 2) * (axes M)ᵀ := by
  have e : (axes M)ᵀ * axes M = 1 := (axes_orthogonal M).1
  rw [← root_square M, root_spectral M]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (axes M)ᵀ (axes M), e, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal (sigma M)) (diagonal (sigma M)), diagonal_mul_diagonal]
  simp only [sq]

def energy (D : Mat d k) (i : Fin k) : ℝ := (Dᵀ * D) i i

theorem energy_nonneg (D : Mat d k) (i : Fin k) : 0 ≤ energy D i := by
  rw [energy, Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg (D j i)

theorem energy_sum (D : Mat d k) (hv : V * Vᵀ = 1) :
    ∑ i, energy (D * V) i = frob2 D := by
  change ((D * V)ᵀ * (D * V)).trace = _
  rw [transpose_mul, ← Matrix.mul_assoc, trace_mul_comm _ V, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hv, Matrix.one_mul, frob2]

theorem weighted_energy (D : Mat d k) (M : Mat d k) :
    (D * root M * Dᵀ).trace = ∑ i, energy (D * axes M) i * sigma M i := by
  rw [root_spectral M, ← Matrix.mul_assoc D, ← Matrix.mul_assoc D, Matrix.mul_assoc _ (axes M)ᵀ,
    ← transpose_mul, trace_mul_cycle]
  simp only [Matrix.trace, diag_apply, mul_diagonal, energy]

def sigmaMin (M : Mat d k) [NeZero k] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (sigma M)
def sigmaMax (M : Mat d k) [NeZero k] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (sigma M)

/-- The sandwich bounds hold even for a displacement unrelated to frames. -/
theorem sandwich_bounds [NeZero k] (M D : Mat d k) :
    sigmaMin M * frob2 D ≤ (D * root M * Dᵀ).trace ∧
    (D * root M * Dᵀ).trace ≤ sigmaMax M * frob2 D := by
  rw [weighted_energy, ← energy_sum D (axes_orthogonal M).2,
    mul_comm (sigmaMin M), mul_comm (sigmaMax M), Finset.sum_mul, Finset.sum_mul]
  constructor
  · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (Finset.inf'_le (sigma M) hi) (energy_nonneg _ _)
  · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (Finset.le_sup' (sigma M) hi) (energy_nonneg _ _)

theorem lowdin_deficit (h : IsUnit (gram M)) (hw : Frame W) :
    loss W M - loss (lowdin M) M =
      ((W - lowdin M) * root M * (W - lowdin M)ᵀ).trace := by
  obtain ⟨p, hu, he⟩ := polar_certificate h
  have t := polar_deficit hu hw (isHermitian_iff_isSymm.mp p.isHermitian).eq
  rwa [he] at t

/-- Flip one right singular direction, leaving all its orthogonal directions fixed. -/
def flipSign (a i : Fin k) : ℝ := if i = a then -1 else 1
def reflectFrame (U : Mat d k) (V : Mat k k) (a : Fin k) : Mat d k :=
  U * V * diagonal (flipSign a) * Vᵀ

theorem reflect_frame (hu : Frame U) (hv : Frame V) (hv' : V * Vᵀ = 1) (a : Fin k) :
    Frame (reflectFrame U V a) := by
  have hs : Frame (diagonal (flipSign a)) := by
    rw [Frame, diagonal_transpose, diagonal_mul_diagonal]
    have h : (fun i => flipSign a i * flipSign a i) = fun _ => (1 : ℝ) := by
      funext i
      by_cases e : i = a <;> simp [flipSign, e]
    rw [h, diagonal_one]
  exact frame_product (frame_product (frame_product hu hv) hs)
    (by rw [Frame, transpose_transpose, hv'])

theorem reflect_energy (hu : Frame U) (hv : Frame V) (a i : Fin k) :
    energy ((reflectFrame U V a - U) * V) i = if i = a then 4 else 0 := by
  have hd : (reflectFrame U V a - U) * V =
      U * V * diagonal (fun j => flipSign a j - 1) := by
    rw [reflectFrame, Matrix.sub_mul, Matrix.mul_assoc _ Vᵀ, show Vᵀ * V = 1 from hv,
      Matrix.mul_one, ← diagonal_sub, diagonal_one, Matrix.mul_sub, Matrix.mul_one]
  rw [hd]
  change gram (U * V * diagonal (fun j => flipSign a j - 1)) i i = _
  rw [gram_product (frame_product hu hv), diagonal_transpose, diagonal_mul_diagonal,
    diagonal_apply_eq]
  by_cases e : i = a <;> norm_num [flipSign, e]

/-- Every singular value, including either endpoint, is a feasible regret ratio. -/
theorem singular_value_attained (h : IsUnit (gram M)) (a : Fin k) :
    ∃ W, Frame W ∧ frob2 (W - lowdin M) = 4 ∧
      loss W M - loss (lowdin M) M = 4 * sigma M a := by
  have hu := (polar_certificate h).2.1
  obtain ⟨hv, hv'⟩ := axes_orthogonal M
  have hw := reflect_frame hu hv hv' a
  refine ⟨_, hw, ?_, ?_⟩
  · rw [← energy_sum _ hv']
    simp [reflect_energy hu hv]
  · rw [lowdin_deficit h hw, weighted_energy]
    simp [reflect_energy hu hv, ite_mul]

/-- Sharp two-sided estimate for every full-rank stack with at least one column.
Each endpoint has an orthonormal witness at squared distance four. -/
theorem polar_deficit_spectral_endpoints [NeZero k] (h : IsUnit (gram M)) :
    0 < sigmaMin M ∧
    (∀ W, Frame W →
      loss W M - loss (lowdin M) M =
        ((W - lowdin M) * root M * (W - lowdin M)ᵀ).trace ∧
      sigmaMin M * frob2 (W - lowdin M) ≤ loss W M - loss (lowdin M) M ∧
      loss W M - loss (lowdin M) M ≤ sigmaMax M * frob2 (W - lowdin M)) ∧
    (∃ W, Frame W ∧ frob2 (W - lowdin M) = 4 ∧
      loss W M - loss (lowdin M) M = 4 * sigmaMin M) ∧
    (∃ W, Frame W ∧ frob2 (W - lowdin M) = 4 ∧
      loss W M - loss (lowdin M) M = 4 * sigmaMax M) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (sigma M)
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (sigma M)
  unfold sigmaMin sigmaMax
  refine ⟨by rw [ha]; exact singular_values_positive h a, ?_,
    by rw [ha]; exact singular_value_attained h a,
    by rw [hb]; exact singular_value_attained h b⟩
  intro W hw
  refine ⟨lowdin_deficit h hw, ?_⟩
  rw [lowdin_deficit h hw]
  exact sandwich_bounds M _

/-- Orthogonal changes of column coordinates transport the unique optimum. -/
theorem lowdin_mul_orthogonal (h : IsUnit (gram M)) (hv : Frame V) (hv' : V * Vᵀ = 1) :
    lowdin (M * V) = lowdin M * V := by
  obtain ⟨hp, hu, he⟩ := polar_certificate h
  have hi : Function.Injective V.mulVec := by
    have hl : Function.LeftInverse Vᵀ.mulVec V.mulVec := by
      intro x
      rw [mulVec_mulVec, show Vᵀ * V = 1 from hv, one_mulVec]
    exact hl.injective
  have p : (Vᵀ * root M * V).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hp.conjTranspose_mul_mul_same hi
  have e : lowdin M * V * (Vᵀ * root M * V) = M * V := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (lowdin M) V Vᵀ,
      hv', Matrix.mul_one, he]
  have t := lowdin_product (frame_product hu hv) p
  rwa [e] at t

theorem lowdin_permutation (h : IsUnit (gram M)) (π : Equiv.Perm (Fin k)) :
    lowdin (M * π.permMatrix ℝ) = lowdin M * π.permMatrix ℝ := by
  apply lowdin_mul_orthogonal h
  · rw [Frame, transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  · rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-! ## Uniqueness of the QR certificate and a diagnostic permutation -/

/-- Recover the triangular factor from the Gram matrix one row at a time.
Positivity selects the diagonal sign at each step. -/
theorem PositiveQR.unique {Q' : Mat d k} {S : Mat k k}
    (qr : PositiveQR M Q R) (qr' : PositiveQR M Q' S) : Q = Q' ∧ R = S := by
  have g : Rᵀ * R = Sᵀ * S := by
    rw [← gram_product qr.frame, ← gram_product qr'.frame, ← qr.factor, ← qr'.factor]
  have rows : ∀ i j, R i j = S i j := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have step (j : Fin k) : R i i * R i j - S i i * S i j = 0 := by
        have he : (Rᵀ * R) i j - (Sᵀ * S) i j = 0 := by rw [g, sub_self]
        rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at he
        · exact he
        · intro t _ hti
          rw [transpose_apply, transpose_apply]
          rcases lt_or_gt_of_ne hti with hlt | hgt
          · rw [ih t hlt i, ih t hlt j, sub_self]
          · rw [qr.upper (i := t) (j := i) hgt, qr'.upper (i := t) (j := i) hgt,
              zero_mul, zero_mul, sub_self]
      have diagEq : R i i = S i i := by
        have hz : (R i i - S i i) * (R i i + S i i) = 0 := by linarith [step i]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
          (add_pos (qr.pos i) (qr'.pos i)).ne')
      intro j
      have he := sub_eq_zero.mp (step j)
      rw [diagEq] at he
      exact mul_left_cancel₀ (qr'.pos i).ne' he
  have er : R = S := Matrix.ext rows
  have eq : Q * R = Q' * R := by rw [← qr.factor, er, ← qr'.factor]
  have det : IsUnit R.det := isUnit_iff_ne_zero.mpr
    (qr.upper.det_ne_zero_iff.mpr fun i => (qr.pos i).ne')
  have t := congrArg (fun A : Mat d k => A * R⁻¹) eq
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ det, Matrix.mul_one] at t
  exact ⟨t, er⟩

theorem perm_conjugate_entry (π : Equiv.Perm (Fin k)) (A : Mat k k) (i j : Fin k) :
    ((π.permMatrix ℝ)ᵀ * A * π.permMatrix ℝ) i j = A (π.symm i) (π.symm j) := by
  rw [transpose_permMatrix]
  unfold Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem PositiveQR.perm_eq_of_diagonal {Q' : Mat d k} {S : Mat k k}
    (qr : PositiveQR M Q R) (π : Equiv.Perm (Fin k))
    (qr' : PositiveQR (M * π.permMatrix ℝ) Q' S) (hg : (gram M).IsDiag) :
    Q' = Q * π.permMatrix ℝ := by
  have hd : (gram (M * π.permMatrix ℝ)).IsDiag := by
    rw [gram, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Mᵀ M]
    intro i j hij
    rw [perm_conjugate_entry]
    exact hg (π.symm.injective.ne hij)
  rw [(positive_qr_eq_lowdin_iff qr').mpr hd, lowdin_permutation qr.full_rank,
    (positive_qr_eq_lowdin_iff qr).mpr hg]

/-- Reversing the entire order detects every failure of the diagonal criterion.
An arbitrary single swap need not do so. -/
theorem positive_qr_reversal_iff {Q' : Mat d k} {S : Mat k k}
    (qr : PositiveQR M Q R)
    (qr' : PositiveQR (M * (@Fin.revPerm k).permMatrix ℝ) Q' S) :
    Q' = Q * (@Fin.revPerm k).permMatrix ℝ ↔ (gram M).IsDiag := by
  refine ⟨?_, qr.perm_eq_of_diagonal _ qr'⟩
  intro eq
  have e : S = ((@Fin.revPerm k).permMatrix ℝ)ᵀ * R * (@Fin.revPerm k).permMatrix ℝ := by
    rw [← qr'.triangular_factor, eq, transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Qᵀ M, qr.triangular_factor]
  apply qr.diagonal_iff.mp
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have t : S i.rev j.rev = 0 := qr'.upper (Fin.rev_lt_rev.mpr hlt)
    rw [e, perm_conjugate_entry] at t
    change R i.rev.rev j.rev.rev = 0 at t
    rwa [Fin.rev_rev, Fin.rev_rev] at t
  · exact qr.upper hgt

/-! ## Exact realizations and the QR sign obstruction -/

def stretch : Mat 2 2 := !![4, 3; 3, 4]
def turn : Mat 2 2 := !![4/5, -3/5; 3/5, 4/5]
def tri : Mat 2 2 := !![5, 24/5; 0, 7/5]
def embed : Mat 3 2 := !![2/3, 2/3; 2/3, -1/3; 1/3, -2/3]
def exchange : Mat 2 2 := !![0, 1; 1, 0]

theorem stretch_pos : stretch.PosDef := by
  let B : Mat 3 2 := !![1, 1; 1, 1; 1, 1]
  have h : stretch = diagonal ![1, 1] + Bᴴ * B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [stretch, B, diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [h]
  apply PosDef.add_posSemidef _ (posSemidef_conjTranspose_mul_self B)
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem stretch_qr : PositiveQR stretch turn tri := by
  constructor
  · unfold Frame
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [turn, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [stretch, turn, tri, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i j h
    change j < i at h
    fin_cases i <;> fin_cases j <;> norm_num [tri] at *
  · intro i
    fin_cases i <;> norm_num [tri]

theorem embed_frame : Frame embed := by
  unfold Frame
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [embed, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem PositiveQR.left_isometry (qr : PositiveQR M Q R) {n : ℕ}
    {A : Mat n d} (ha : Frame A) : PositiveQR (A * M) (A * Q) R :=
  ⟨frame_product ha qr.frame, by rw [qr.factor, Matrix.mul_assoc], qr.upper, qr.pos⟩

theorem loss_left_isometry (hu : Frame U) (A B : Mat k k) :
    loss (U * A) (U * B) = loss A B := by
  unfold loss
  rw [← Matrix.mul_sub]
  exact congrArg Matrix.trace (gram_product hu (A - B))

/-- A non-axis 3 by 2 example. The inequalities concern the unscaled input. -/
theorem witness_qr_strictly_worse_rational :
    let M := embed * stretch
    let Q := embed * turn
    PositiveQR M Q tri ∧ lowdin M = embed ∧ Nearest M embed ∧
    loss embed M = 36 ∧ loss Q M = 196 / 5 ∧ loss embed M < loss Q M := by
  have hl : loss embed (embed * stretch) = 36 := by
    have t := loss_left_isometry embed_frame 1 stretch
    rw [Matrix.mul_one] at t
    rw [t]
    norm_num [loss, frob2, stretch, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply]
  have hq : loss (embed * turn) (embed * stretch) = 196 / 5 := by
    rw [loss_left_isometry embed_frame]
    norm_num [loss, frob2, turn, stretch, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  exact ⟨stretch_qr.left_isometry embed_frame, lowdin_product embed_frame stretch_pos,
    (polar_nearest_iff embed_frame stretch_pos).mpr rfl, hl, hq, by rw [hl, hq]; norm_num⟩

theorem exchange_perm : exchange = (Equiv.swap (0 : Fin 2) 1).permMatrix ℝ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exchange]

/-- Compare outputs in matching column order. Drift here is squared Frobenius. -/
theorem witness_qr_perm_drift_vs_lowdin_zero :
    PositiveQR stretch turn tri ∧
    PositiveQR (stretch * exchange) (exchange * turn) tri ∧
    frob2 (exchange * turn - turn * exchange) = 72 / 25 ∧
    frob2 (lowdin (stretch * exchange) - lowdin stretch * exchange) = 0 := by
  have hs : Frame exchange := by
    unfold Frame
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [exchange, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have hc : stretch * exchange = exchange * stretch := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [stretch, exchange, Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨stretch_qr, hc.symm ▸ stretch_qr.left_isometry hs, ?_, ?_⟩
  · norm_num [frob2, turn, exchange, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [exchange_perm, lowdin_permutation stretch_qr.full_rank, sub_self]
    simp [frob2]

/-- Orthogonal columns need not have unit length for QR to be optimal. -/
theorem witness_nonunit_diagonal :
    let D : Mat 2 2 := diagonal ![2, 3]
    PositiveQR D 1 D ∧ Nearest D 1 ∧ lowdin D = 1 ∧ gram D ≠ 1 := by
  intro D
  have qr : PositiveQR D 1 D := by
    refine ⟨by simp [Frame], (Matrix.one_mul _).symm, ?_, ?_⟩
    · intro i j h
      exact diagonal_apply_ne _ (ne_of_gt (show j < i from h))
    · intro i
      fin_cases i <;> norm_num [D, diagonal_apply]
  have hd := qr.diagonal_iff.mp (isDiag_diagonal _)
  refine ⟨qr, (positive_qr_nearest_iff_diagonal_gram qr).mpr hd,
    ((positive_qr_eq_lowdin_iff qr).mpr hd).symm, ?_⟩
  intro e
  have t := congrArg (fun A : Mat 2 2 => A 0 0) e
  norm_num [gram, D, diagonal_transpose, diagonal_mul_diagonal] at t

/-- Without sign fixing, the other QR conditions and a diagonal, invertible
Gram matrix can all hold while the candidate loses eight units of loss. -/
theorem obstruction_negative_diagonal :
    let Q : Mat 2 2 := -1
    let R : Mat 2 2 := -1
    let M : Mat 2 2 := 1
    Frame Q ∧ M = Q * R ∧ R.IsUpperTriangular ∧ R 0 0 < 0 ∧
    IsUnit (gram M) ∧ (gram M).IsDiag ∧ loss Q M = 8 ∧ loss M M = 0 ∧
    ¬ Nearest M Q := by
  intro Q R M
  have bad : loss Q M = 8 := by
    simp only [loss, frob2, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply,
      Matrix.sub_apply, Q, M, Matrix.neg_apply]
    norm_num [Matrix.one_apply, Fin.sum_univ_succ]
  have good : loss M M = 0 := by simp [loss, frob2]
  refine ⟨by simp [Frame, Q], by simp [M, Q, R], ?_, by norm_num [R],
    by simp [gram, M], ?_, bad, good, ?_⟩
  · intro i j h
    simp [R, ne_of_gt (show j < i from h)]
  · intro i j h
    simp [gram, M, h]
  · intro hn
    have h := hn.2 M (by simp [Frame, M])
    rw [bad, good] at h
    norm_num at h

end V8M10

#print axioms V8M10.gram_product
#print axioms V8M10.frame_product
#print axioms V8M10.loss_expansion
#print axioms V8M10.polar_deficit
#print axioms V8M10.sandwich_positive
#print axioms V8M10.polar_strict
#print axioms V8M10.polar_nearest_iff
#print axioms V8M10.gram_nonneg
#print axioms V8M10.root_square
#print axioms V8M10.polar_certificate
#print axioms V8M10.lowdin_unique
#print axioms V8M10.lowdin_product
#print axioms V8M10.PositiveQR.full_rank
#print axioms V8M10.upper_diagonal_of_gram
#print axioms V8M10.PositiveQR.diagonal_iff
#print axioms V8M10.PositiveQR.triangular_factor
#print axioms V8M10.positive_qr_nearest_iff_diagonal_gram
#print axioms V8M10.positive_qr_eq_lowdin_iff
#print axioms V8M10.positive_qr_strict_iff
#print axioms V8M10.root_hermitian
#print axioms V8M10.axes_orthogonal
#print axioms V8M10.root_spectral
#print axioms V8M10.singular_values_positive
#print axioms V8M10.gram_spectral
#print axioms V8M10.energy_nonneg
#print axioms V8M10.energy_sum
#print axioms V8M10.weighted_energy
#print axioms V8M10.sandwich_bounds
#print axioms V8M10.lowdin_deficit
#print axioms V8M10.reflect_frame
#print axioms V8M10.reflect_energy
#print axioms V8M10.singular_value_attained
#print axioms V8M10.polar_deficit_spectral_endpoints
#print axioms V8M10.lowdin_mul_orthogonal
#print axioms V8M10.lowdin_permutation
#print axioms V8M10.PositiveQR.unique
#print axioms V8M10.perm_conjugate_entry
#print axioms V8M10.PositiveQR.perm_eq_of_diagonal
#print axioms V8M10.positive_qr_reversal_iff
#print axioms V8M10.stretch_pos
#print axioms V8M10.stretch_qr
#print axioms V8M10.embed_frame
#print axioms V8M10.PositiveQR.left_isometry
#print axioms V8M10.loss_left_isometry
#print axioms V8M10.witness_qr_strictly_worse_rational
#print axioms V8M10.exchange_perm
#print axioms V8M10.witness_qr_perm_drift_vs_lowdin_zero
#print axioms V8M10.witness_nonunit_diagonal
#print axioms V8M10.obstruction_negative_diagonal
