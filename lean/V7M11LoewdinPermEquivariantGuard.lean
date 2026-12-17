import Mathlib

/-!
# V7-M11 — Wall 2: Loewdin Symmetric Orthogonalization Guard
# Permutation Equivariance, Exact Gram = I, Hot == Cold, and the μ = 1 Obstruction

Jubilee AI v7.0 Stage-2 miner `V7-M11` (Claude, Wall W2). Standalone: imports only Mathlib and
re-uses no Jubilee module. Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

A multi-skill adapter frame is a real matrix `U : Matrix m ι ℝ` whose columns (indexed by the
skill type `ι`) are the adapter directions. Its Gram matrix is `G = Uᵀ U`. The Loewdin guard is
`loewdin U = U · G^{-1/2}`, where `G^{-1/2}` is defined through Mathlib's continuous functional
calculus for Hermitian matrices (`cfc (fun x ↦ (√x)⁻¹) G`), so it is a canonical function of `G`
(no eigenbasis choice enters the definition).

## Core theorems
* `invSqrt_submatrix` — `(G.submatrix e e)^{-1/2} = (G^{-1/2}).submatrix e e` for every relabelling
  `e : κ ≃ ι` (star-algebra homomorphisms commute with the CFC).
* `loewdin_submatrix`, `loewdin_perm_equivariant` — **permutation equivariance**
  `(U Π)(Πᵀ G Π)^{-1/2} = U G^{-1/2} Π`, stated literally with the permutation matrix `Π`.
* `gram_spectrum_pos` — an invertible Gram matrix has strictly positive spectrum.
* `invSqrt_sandwich`, `loewdin_gram_eq_one` — **exact Gram = I**: `(U G^{-1/2})ᵀ (U G^{-1/2}) = 1`.
* `loewdin_crosstalk_zero`, `loewdin_parseval` — zero inter-skill crosstalk, and the guarded
  stack is an isometry on coefficient space (layer gain exactly `s`, no `1 + (K-1)μ` factor).
* `loewdin_order_invariant`, `loewdin_hot_eq_cold`, `loewdin_hot_orders_agree` — **Hot == Cold**:
  recomputing the guard on the live survivor set in any of the `k!` enrollment orders and
  relabelling back gives exactly the cold rebuild.
* `loewdin_fixes_orthonormal` — an already orthonormal frame is left unchanged.

## Obstructions / countermodels
* `gram_schmidt_order_dependent_countermodel` — sequential Gram–Schmidt is **not**
  permutation-equivariant (`a = e₁`, `b = (3/5, 4/5)`), while Loewdin on the same frame is.
* `gram_schmidt_hot_ne_cold_countermodel` — retaining Gram–Schmidt columns after revoking the
  first skill differs from the cold rebuild.
* `loewdin_singular_at_mu_one` — **μ = 1 collinearity obstruction**: if two skill columns are
  collinear, `det G = 0`, `G` is not invertible, and **no** recombination `U X` has Gram `1`.
  Hence the invertibility hypothesis of `loewdin_gram_eq_one` is necessary.
* `loewdin_two_skill_threshold` — for two unit skills with coherence `μ`, the guard reaches
  Gram `1` **iff** `μ² < 1`: the threshold is exactly `|μ| = 1`.

## Realizability witnesses
* `witness_two_skill_coherent` — non-orthogonal unit frame with coherence `3/5`.
* `witness_three_skill_cycle` — non-orthogonal 3-skill frame, 3-cycle equivariance, all `3!`
  orders agree, and revocation of skill `0` is Hot == Cold.
* `witness_collinear_mu_one` — the concrete `μ = 1` frame `[e₁, e₁]` with Gram `𝟙 𝟙ᵀ`.
-/

set_option autoImplicit false

namespace V7M11

open Matrix

noncomputable section

/-! ## Part A — definitions -/

section Defs

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- Scalar profile of the inverse square root, `x ↦ (√x)⁻¹`. -/
def isqrtFun (x : ℝ) : ℝ := (Real.sqrt x)⁻¹

/-- Gram matrix `G = Uᵀ U` of an adapter frame (columns are skills). -/
def gram (U : Matrix m ι ℝ) : Matrix ι ι ℝ := Uᵀ * U

/-- `G^{-1/2}` through the continuous functional calculus. -/
def invSqrt (G : Matrix ι ι ℝ) : Matrix ι ι ℝ := cfc isqrtFun G

/-- Loewdin symmetric orthogonalization `U G^{-1/2}`. -/
def loewdin (U : Matrix m ι ℝ) : Matrix m ι ℝ := U * invSqrt (gram U)

end Defs

/-! ## Part B — basic facts -/

section Basic

variable {m ι κ : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem isqrt_sandwich {x : ℝ} (hx : 0 < x) : isqrtFun x * x * isqrtFun x = 1 := by
  unfold isqrtFun
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  calc (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹ = x / (Real.sqrt x * Real.sqrt x) := by ring
    _ = 1 := by rw [h2]; exact div_self hx.ne'

omit [Fintype ι] [DecidableEq ι] in
theorem gram_isHermitian (U : Matrix m ι ℝ) : (gram U).IsHermitian := by
  unfold gram
  have h := isHermitian_conjTranspose_mul_self U
  rwa [conjTranspose_eq_transpose_of_trivial] at h

theorem continuousOn_spectrum (f : ℝ → ℝ) (G : Matrix ι ι ℝ) :
    ContinuousOn f (spectrum ℝ G) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

omit [DecidableEq ι] in
/-- Quadratic form of the Gram matrix: `vᵀ G v = ‖U v‖²`. -/
theorem gram_quad (U : Matrix m ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (gram U *ᵥ v) = (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := by
  unfold gram
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [DecidableEq κ] in
theorem dot_self_nonneg' (v : κ → ℝ) : 0 ≤ v ⬝ᵥ v := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- `G^{-1/2}` is symmetric. -/
theorem invSqrt_transpose (G : Matrix ι ι ℝ) : (invSqrt G)ᵀ = invSqrt G := by
  have h : star (invSqrt G) = invSqrt G := (cfc_predicate isqrtFun G).star_eq
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

end Basic

/-! ## Part C — permutation equivariance -/

section Equivariance

variable {m ι κ : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Conjugation by a relabelling, `M ↦ Πᵀ M Π`, as a star-algebra homomorphism. -/
def permConj (e : κ ≃ ι) : Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix κ κ ℝ where
  toFun M := M.submatrix e e
  map_one' := submatrix_one_equiv e
  map_mul' M N := (submatrix_mul_equiv M N e e e).symm
  map_zero' := by ext; simp
  map_add' M N := by ext; simp
  commutes' r := by ext i j; simp [algebraMap_matrix_apply]
  map_star' M := by simp [star_eq_conjTranspose]

theorem continuous_permConj (e : κ ≃ ι) : Continuous (permConj e) :=
  show Continuous fun M : Matrix ι ι ℝ => M.submatrix e e from
    continuous_id.matrix_submatrix _ _

/-- The inverse square root commutes with every relabelling of the skills. -/
theorem invSqrt_submatrix (G : Matrix ι ι ℝ) (hG : G.IsHermitian) (e : κ ≃ ι) :
    invSqrt (G.submatrix e e) = (invSqrt G).submatrix e e :=
  ((permConj e).map_cfc isqrtFun G (continuousOn_spectrum _ _) (continuous_permConj e)
    hG.isSelfAdjoint (hG.submatrix e).isSelfAdjoint).symm

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem gram_submatrix (U : Matrix m ι ℝ) (e : κ ≃ ι) :
    gram (U.submatrix id e) = (gram U).submatrix e e := by
  ext i j
  simp [gram, Matrix.mul_apply]

/-- Permutation equivariance, relabelling form: `L(U ∘ e) = L(U) ∘ e`. -/
theorem loewdin_submatrix (U : Matrix m ι ℝ) (e : κ ≃ ι) :
    loewdin (U.submatrix id e) = (loewdin U).submatrix id e := by
  unfold loewdin
  rw [gram_submatrix, invSqrt_submatrix _ (gram_isHermitian U)]
  ext r k
  simp only [Matrix.mul_apply, submatrix_apply, id]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The permutation matrix `Π` of a relabelling `e : κ ≃ ι`. -/
def permMat (e : κ ≃ ι) : Matrix ι κ ℝ := Matrix.of fun i k => if i = e k then 1 else 0

omit [Fintype κ] [DecidableEq κ] in
theorem mul_permMat {n : Type*} (A : Matrix n ι ℝ) (e : κ ≃ ι) :
    A * permMat e = A.submatrix id e := by
  ext r k
  simp [permMat, Matrix.mul_apply]

omit [Fintype κ] [DecidableEq κ] in
theorem permMat_transpose_mul {n : Type*} (A : Matrix ι n ℝ) (e : κ ≃ ι) :
    (permMat e)ᵀ * A = A.submatrix e id := by
  ext k c
  simp [permMat, Matrix.mul_apply]

/-- **Loewdin permutation equivariance**: `(U Π)(Πᵀ G Π)^{-1/2} = U G^{-1/2} Π`. -/
theorem loewdin_perm_equivariant (U : Matrix m ι ℝ) (e : κ ≃ ι) :
    (U * permMat e) * invSqrt ((permMat e)ᵀ * gram U * permMat e) =
      U * invSqrt (gram U) * permMat e := by
  have h1 : (permMat e)ᵀ * gram U * permMat e = (gram U).submatrix e e := by
    rw [permMat_transpose_mul, mul_permMat]
    rfl
  rw [h1, mul_permMat, mul_permMat, ← gram_submatrix]
  exact loewdin_submatrix U e

end Equivariance

/-! ## Part D — exact Gram = I (zero inter-skill crosstalk) -/

section GramOne

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- An invertible Gram matrix has strictly positive spectrum. -/
theorem gram_spectrum_pos (U : Matrix m ι ℝ) (hU : IsUnit (gram U)) :
    ∀ x ∈ spectrum ℝ (gram U), 0 < x := by
  intro x hx
  by_contra hneg'
  have hneg : x ≤ 0 := not_lt.mp hneg'
  rw [spectrum.mem_iff] at hx
  apply hx
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hGv : gram U *ᵥ v = x • v := by
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
      sub_eq_zero] at hv
    exact hv.symm
  have hquad : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = x * (v ⬝ᵥ v) := by
    rw [← gram_quad, hGv, dotProduct_smul, smul_eq_mul]
  have hvv := dot_self_nonneg' v
  have hUU := dot_self_nonneg' (U *ᵥ v)
  have hzero : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = 0 := le_antisymm (by rw [hquad]; nlinarith) hUU
  have hUv : U *ᵥ v = 0 := dotProduct_self_eq_zero.mp hzero
  have hG0 : gram U *ᵥ v = 0 := by
    unfold gram
    rw [← mulVec_mulVec, hUv, mulVec_zero]
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU))
    (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hG0⟩)

/-- `G^{-1/2} G G^{-1/2} = 1` whenever the spectrum of the Hermitian `G` is positive. -/
theorem invSqrt_sandwich (G : Matrix ι ι ℝ) (hG : G.IsHermitian)
    (hpos : ∀ x ∈ spectrum ℝ G, 0 < x) : invSqrt G * G * invSqrt G = 1 := by
  have hsa : IsSelfAdjoint G := hG.isSelfAdjoint
  have hid : cfc (fun x : ℝ => x) G = G := cfc_id' ℝ G hsa
  unfold invSqrt
  calc cfc isqrtFun G * G * cfc isqrtFun G
      = cfc isqrtFun G * cfc (fun x : ℝ => x) G * cfc isqrtFun G := by rw [hid]
    _ = cfc (fun x => isqrtFun x * x * isqrtFun x) G := by
        rw [← cfc_mul isqrtFun (fun x : ℝ => x) G (continuousOn_spectrum _ _)
            (continuousOn_spectrum _ _),
          ← cfc_mul (fun x : ℝ => isqrtFun x * x) isqrtFun G (continuousOn_spectrum _ _)
            (continuousOn_spectrum _ _)]
    _ = cfc (fun _ : ℝ => (1 : ℝ)) G := cfc_congr fun x hx => isqrt_sandwich (hpos x hx)
    _ = 1 := cfc_const_one ℝ G hsa

/-- **Exact Gram = I**: the Loewdin guard of a frame with invertible Gram is orthonormal. -/
theorem loewdin_gram_eq_one (U : Matrix m ι ℝ) (hU : IsUnit (gram U)) :
    gram (loewdin U) = 1 := by
  have h := invSqrt_sandwich (gram U) (gram_isHermitian U) (gram_spectrum_pos U hU)
  have hXt : (invSqrt (gram U))ᵀ = invSqrt (gram U) := invSqrt_transpose _
  have hg : gram U = Uᵀ * U := rfl
  show (U * invSqrt (gram U))ᵀ * (U * invSqrt (gram U)) = 1
  rw [transpose_mul, hXt]
  calc invSqrt (gram U) * Uᵀ * (U * invSqrt (gram U))
      = invSqrt (gram U) * (Uᵀ * U) * invSqrt (gram U) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [← hg]; exact h

/-- Zero inter-skill crosstalk: guarded columns are pairwise orthogonal unit vectors. -/
theorem loewdin_crosstalk_zero (U : Matrix m ι ℝ) (hU : IsUnit (gram U)) (i j : ι) :
    ∑ r, loewdin U r i * loewdin U r j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (loewdin_gram_eq_one U hU) i) j
  simpa [gram, Matrix.mul_apply, Matrix.one_apply] using h

/-- Parseval: the guarded stack is an isometry on adapter coefficients, so the per-layer gain is
exactly the adapter scale (no `1 + (K-1)μ` Gershgorin amplification). -/
theorem loewdin_parseval (U : Matrix m ι ℝ) (hU : IsUnit (gram U)) (a : ι → ℝ) :
    (loewdin U *ᵥ a) ⬝ᵥ (loewdin U *ᵥ a) = a ⬝ᵥ a := by
  rw [← gram_quad, loewdin_gram_eq_one U hU, one_mulVec]

theorem invSqrt_one : invSqrt (1 : Matrix ι ι ℝ) = 1 := by
  unfold invSqrt
  rw [← map_one (algebraMap ℝ (Matrix ι ι ℝ)), cfc_algebraMap]
  simp [isqrtFun]

/-- An already orthonormal frame is a fixed point of the guard. -/
theorem loewdin_fixes_orthonormal (U : Matrix m ι ℝ) (hU : gram U = 1) : loewdin U = U := by
  unfold loewdin
  rw [hU, invSqrt_one, Matrix.mul_one]

end GramOne

/-! ## Part E — order invariance and Hot == Cold revocation -/

section HotCold

variable {m ι κ : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `k!` order invariance: computing the guard in any enrollment order and relabelling back
gives the canonical guard. -/
theorem loewdin_order_invariant (U : Matrix m ι ℝ) (e : κ ≃ ι) :
    (loewdin (U.submatrix id e)).submatrix id e.symm = loewdin U := by
  rw [loewdin_submatrix, submatrix_submatrix]
  ext r k
  simp

/-- Survivor frame after revoking the skills in `D`. -/
def survivors (U : Matrix m ι ℝ) (D : Finset ι) : Matrix m {i // i ∉ D} ℝ :=
  U.submatrix id Subtype.val

/-- **Hot == Cold**: after revoking `D`, the hot path (live survivors held in an arbitrary
order `hot`) recomputes exactly the cold rebuild of the survivor set. -/
theorem loewdin_hot_eq_cold (U : Matrix m ι ℝ) (D : Finset ι) {n : ℕ}
    (hot : Fin n ≃ {i // i ∉ D}) :
    (loewdin ((survivors U D).submatrix id hot)).submatrix id hot.symm =
      loewdin (survivors U D) :=
  loewdin_order_invariant _ hot

/-- Column receipt form of Hot == Cold: each surviving skill gets the same guarded column. -/
theorem loewdin_hot_eq_cold_column (U : Matrix m ι ℝ) (D : Finset ι) {n : ℕ}
    (hot : Fin n ≃ {i // i ∉ D}) (r : m) (s : {i // i ∉ D}) :
    loewdin ((survivors U D).submatrix id hot) r (hot.symm s) = loewdin (survivors U D) r s :=
  congrFun (congrFun (loewdin_hot_eq_cold U D hot) r) s

/-- Any two hot enrollment orders of the same survivor set give identical guarded frames. -/
theorem loewdin_hot_orders_agree (U : Matrix m ι ℝ) (D : Finset ι) {n : ℕ}
    (hot₁ hot₂ : Fin n ≃ {i // i ∉ D}) :
    (loewdin ((survivors U D).submatrix id hot₁)).submatrix id hot₁.symm =
      (loewdin ((survivors U D).submatrix id hot₂)).submatrix id hot₂.symm := by
  rw [loewdin_hot_eq_cold, loewdin_hot_eq_cold]

end HotCold

/-! ## Part F — Gram–Schmidt countermodels -/

section GramSchmidt

/-- Normalization `v / ‖v‖`. -/
def nrm {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v

/-- Classical sequential Gram–Schmidt on an ordered pair of skills `(a, b)`. -/
def gsPair {n : ℕ} (a b : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (nrm a, nrm (b - (b ⬝ᵥ nrm a) • nrm a))

/-- Skill directions of the countermodel: `a = e₁`, `b = (3/5, 4/5)`, both unit. -/
def ga : Fin 2 → ℝ := ![1, 0]
def gb : Fin 2 → ℝ := ![3/5, 4/5]

theorem nrm_ga : nrm ga = ga := by
  have h : ga ⬝ᵥ ga = 1 := by simp [ga, dotProduct, Fin.sum_univ_two]
  rw [nrm, h, Real.sqrt_one, inv_one, one_smul]

theorem nrm_gb : nrm gb = gb := by
  have h : gb ⬝ᵥ gb = 1 := by norm_num [gb, dotProduct, Fin.sum_univ_two]
  rw [nrm, h, Real.sqrt_one, inv_one, one_smul]

/-- **Gram–Schmidt is order dependent.** Swapping the enrollment order of the two skills must,
for an equivariant guard, swap the outputs; Gram–Schmidt instead returns `b` itself first
(first coordinate `3/5`) whereas the swapped original output is orthogonal to `a` (first
coordinate `0`). The Loewdin guard on the same frame is equivariant. -/
theorem gram_schmidt_order_dependent_countermodel :
    (gsPair gb ga).1 ≠ (gsPair ga gb).2 ∧ (gsPair gb ga).1 0 = 3 / 5 ∧
      (gsPair ga gb).2 0 = 0 ∧
      ∀ U : Matrix (Fin 2) (Fin 2) ℝ, loewdin (U.submatrix id (Equiv.swap 0 1)) =
        (loewdin U).submatrix id (Equiv.swap 0 1) := by
  have h1 : (gsPair gb ga).1 0 = 3 / 5 := by
    show nrm gb 0 = 3 / 5
    rw [nrm_gb]
    simp [gb]
  have h2 : (gsPair ga gb).2 0 = 0 := by
    simp [gsPair, nrm, ga, gb, dotProduct, Fin.sum_univ_two]
  refine ⟨fun h => ?_, h1, h2, fun U => loewdin_submatrix U _⟩
  have := congrFun h 0
  rw [h1, h2] at this
  norm_num at this

/-- **Gram–Schmidt is not Hot == Cold.** Enroll `[a, b]`, revoke `a`: the retained hot column
for `b` was orthogonalized against the revoked `a` and differs from the cold rebuild `nrm b`. -/
theorem gram_schmidt_hot_ne_cold_countermodel :
    (gsPair ga gb).2 ≠ nrm gb := by
  intro h
  have := congrFun h 0
  have h2 : (gsPair ga gb).2 0 = 0 := by
    simp [gsPair, nrm, ga, gb, dotProduct, Fin.sum_univ_two]
  rw [h2, nrm_gb] at this
  norm_num [gb] at this

end GramSchmidt

/-! ## Part G — the μ = 1 collinearity obstruction -/

section Obstruction

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- **μ = 1 obstruction.** If skill `j` is collinear with skill `i ≠ j` (for unit columns this
is exactly coherence `|G i j| = 1`), the Gram matrix is singular and no recombination `U X`
whatsoever is orthonormal — in particular the Loewdin guard cannot reach Gram `1`. -/
theorem loewdin_singular_at_mu_one (U : Matrix m ι ℝ) {i j : ι} (hij : i ≠ j) (c : ℝ)
    (hcol : ∀ r, U r j = c * U r i) :
    (gram U).det = 0 ∧ ¬ IsUnit (gram U) ∧ ∀ X : Matrix ι ι ℝ, gram (U * X) ≠ 1 := by
  set v : ι → ℝ := Pi.single j 1 - c • Pi.single i 1 with hvdef
  have hv0 : v ≠ 0 := by
    intro h
    have := congrFun h j
    simp [v, hij.symm] at this
  have hUv : U *ᵥ v = 0 := by
    funext r
    rw [hvdef, mulVec_sub, mulVec_smul, mulVec_single_one, mulVec_single_one]
    simp [hcol]
  have hG0 : gram U *ᵥ v = 0 := by
    unfold gram
    rw [← mulVec_mulVec, hUv, mulVec_zero]
  have hdet : (gram U).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hG0⟩
  refine ⟨hdet, fun hu => ?_, fun X hX => ?_⟩
  · exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)) hdet
  · have e : gram (U * X) = Xᵀ * gram U * X := by
      simp only [gram, transpose_mul, Matrix.mul_assoc]
    have hd : (gram (U * X)).det = 0 := by
      rw [e, det_mul, det_mul, hdet]; ring
    rw [hX, det_one] at hd
    exact one_ne_zero hd

/-- Two unit skills with coherence `μ` (`|μ| ≤ 1`). -/
def U2 (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, μ; 0, Real.sqrt (1 - μ ^ 2)]

theorem gram_U2 {μ : ℝ} (h : μ ^ 2 ≤ 1) : gram (U2 μ) = !![1, μ; μ, 1] := by
  have hs : Real.sqrt (1 - μ ^ 2) * Real.sqrt (1 - μ ^ 2) = 1 - μ ^ 2 :=
    Real.mul_self_sqrt (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, U2, Matrix.mul_apply, Fin.sum_univ_two, hs]
  ring

/-- **Exact threshold.** For two unit skills of coherence `μ`, the Loewdin guard reaches
Gram `1` if and only if `μ² < 1`; it fails exactly at `|μ| = 1`. -/
theorem loewdin_two_skill_threshold {μ : ℝ} (h : μ ^ 2 ≤ 1) :
    gram (loewdin (U2 μ)) = 1 ↔ μ ^ 2 < 1 := by
  constructor
  · intro hg
    by_contra hlt
    have h1 : μ ^ 2 = 1 := le_antisymm h (not_lt.mp hlt)
    have hcol : ∀ r, U2 μ r 1 = μ * U2 μ r 0 := by
      intro r
      fin_cases r <;> simp [U2, h1]
    exact (loewdin_singular_at_mu_one (U2 μ) (i := 0) (j := 1) (by decide) μ hcol).2.2 _ hg
  · intro hlt
    apply loewdin_gram_eq_one
    rw [Matrix.isUnit_iff_isUnit_det, gram_U2 h, det_fin_two_of, isUnit_iff_ne_zero]
    nlinarith

end Obstruction

/-! ## Part H — concrete realizability witnesses -/

section Witnesses

/-- Two unit skills `e₁` and `(3/5, 4/5)`, coherence `3/5`. -/
def Ugs : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3/5; 0, 4/5]

theorem witness_two_skill_coherent :
    gram Ugs = !![1, 3/5; 3/5, 1] ∧ IsUnit (gram Ugs) ∧ gram (loewdin Ugs) = 1 ∧
      loewdin Ugs ≠ Ugs ∧
      loewdin (Ugs.submatrix id (Equiv.swap 0 1)) =
        (loewdin Ugs).submatrix id (Equiv.swap 0 1) := by
  have hg : gram Ugs = !![1, 3/5; 3/5, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [gram, Ugs, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : IsUnit (gram Ugs) := by
    rw [Matrix.isUnit_iff_isUnit_det, hg, det_fin_two_of, isUnit_iff_ne_zero]
    norm_num
  refine ⟨hg, hu, loewdin_gram_eq_one Ugs hu, fun h => ?_, loewdin_submatrix Ugs _⟩
  have h1 := loewdin_gram_eq_one Ugs hu
  rw [h, hg] at h1
  have := congrFun (congrFun h1 0) 1
  norm_num at this

/-- Three non-orthogonal skills `e₁`, `e₁ + e₂`, `e₁ + e₂ + e₃`. -/
def U3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 0, 1, 1; 0, 0, 1]

theorem U3_gram_isUnit : IsUnit (gram U3) := by
  have hd : U3.det = 1 := by simp [U3, Matrix.det_fin_three]
  rw [Matrix.isUnit_iff_isUnit_det, gram, det_mul, det_transpose, hd]
  norm_num

theorem witness_three_skill_cycle :
    IsUnit (gram U3) ∧ gram (loewdin U3) = 1 ∧ loewdin U3 ≠ U3 ∧
      loewdin (U3.submatrix id (finRotate 3)) = (loewdin U3).submatrix id (finRotate 3) ∧
      (∀ e : Equiv.Perm (Fin 3), (loewdin (U3.submatrix id e)).submatrix id e.symm = loewdin U3) ∧
      (∀ hot : Fin 2 ≃ {i // i ∉ ({0} : Finset (Fin 3))},
        (loewdin ((survivors U3 {0}).submatrix id hot)).submatrix id hot.symm =
          loewdin (survivors U3 {0})) := by
  refine ⟨U3_gram_isUnit, loewdin_gram_eq_one U3 U3_gram_isUnit, fun h => ?_,
    loewdin_submatrix U3 _, fun e => loewdin_order_invariant U3 e,
    fun hot => loewdin_hot_eq_cold U3 {0} hot⟩
  have h1 := loewdin_gram_eq_one U3 U3_gram_isUnit
  rw [h] at h1
  have := congrFun (congrFun h1 0) 1
  simp [gram, U3, Matrix.mul_apply, Fin.sum_univ_three] at this

/-- The concrete `μ = 1` frame: both skills equal `e₁`, Gram `𝟙 𝟙ᵀ`, no orthonormalization. -/
def Ucol : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]

theorem witness_collinear_mu_one :
    gram Ucol = !![1, 1; 1, 1] ∧ (gram Ucol).det = 0 ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℝ, gram (Ucol * X) ≠ 1 := by
  have hg : gram Ucol = !![1, 1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gram, Ucol, Matrix.mul_apply, Fin.sum_univ_two]
  have hobs := loewdin_singular_at_mu_one Ucol (i := 0) (j := 1) (by decide) 1
    (by intro r; fin_cases r <;> simp [Ucol])
  exact ⟨hg, hobs.1, hobs.2.2⟩

end Witnesses

end

end V7M11

#print axioms V7M11.invSqrt_submatrix
#print axioms V7M11.loewdin_perm_equivariant
#print axioms V7M11.loewdin_gram_eq_one
#print axioms V7M11.loewdin_crosstalk_zero
#print axioms V7M11.loewdin_parseval
#print axioms V7M11.loewdin_fixes_orthonormal
#print axioms V7M11.loewdin_order_invariant
#print axioms V7M11.loewdin_hot_eq_cold
#print axioms V7M11.loewdin_hot_orders_agree
#print axioms V7M11.gram_schmidt_order_dependent_countermodel
#print axioms V7M11.gram_schmidt_hot_ne_cold_countermodel
#print axioms V7M11.loewdin_singular_at_mu_one
#print axioms V7M11.loewdin_two_skill_threshold
#print axioms V7M11.witness_two_skill_coherent
#print axioms V7M11.witness_three_skill_cycle
#print axioms V7M11.witness_collinear_mu_one
