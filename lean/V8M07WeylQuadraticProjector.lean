import Mathlib

/-!
# V8-M07 — O2: Weyl `O(r)` orbit quotient over any commutative ring, and
# linearity of every quadratic `O(r)`-invariant in the projector `P = U Uᵀ`

Stage-2 miner `V8-M07` (Pillar O2, Jubilee AI v8.0 *Operation Omega Optimality*).
Self-contained: imports only Mathlib and re-uses no Jubilee or scout module.
Kernel foundations used: `propext`, `Classical.choice`, `Quot.sound` only (see REPORT.md for the
`#print` audit). No incomplete proofs, no added postulates, no compiler-trust tactics.

## Part A — Weyl orbit quotient (any commutative ring `R`)
* `weyl_frame_iff`: for frames `Uᵀ U = 1`, `Vᵀ V = 1`,
  `SameSpan U V ↔ U Uᵀ = V Vᵀ` and `U Uᵀ = V Vᵀ ↔ ∃ Q, Qᵀ Q = Q Qᵀ = 1 ∧ V = U Q`.
  The gauge is explicit: `Q = Uᵀ V` (`frame_factor`).
* `invariant_factors_iff`: a statistic on frames is `O(r)`-invariant iff it factors through
  `U ↦ U Uᵀ`; `factor_unique`: the factor is unique on the image of the projector map.
* Countermodel `frame_hypothesis_necessary`: without `Vᵀ V = 1` the equivalence fails
  (`V = 2 e₁` spans the same line as `e₁`, but the projectors differ and no orthogonal gauge exists).

## Part B — quadratic invariants are linear in `P`
`quadForm K U = Σ_{a,b} u_aᵀ K_{ab} u_b` is the general homogeneous quadratic form in the entries
of `U` (column `u_a`, block coefficients `K_{ab}`).
* `quadForm_eq_diagPart_of_sign_invariant`: invariance under the column sign flips alone kills
  every cross-column term on frames, assuming only that `4` is a non-zero-divisor in `R`.
* `quadratic_Br_invariant_linear`: invariance under sign flips and cyclic column shifts (a subgroup of
  the hyperoctahedral group `B_r ⊂ O(r)`) gives `r · f(U) = ⟨Σ_a K_aa, U Uᵀ⟩` on frames.
* `quadratic_invariant_linear_in_proj`: over any field of characteristic `0` (in particular `ℝ`),
  with `r ≥ 1`, **every** `O(r)`-invariant quadratic form on frames equals `⟨C, P⟩` with explicit
  `C = r⁻¹ Σ_a K_aa`. `quadratic_invariant_iff_linear_in_proj` adds the converse, so the class is
  exactly the linear functionals of `P`. `affine_quadratic_invariant_linear_in_proj` extends the
  result to inhomogeneous degree `≤ 2` polynomials (constant + linear + quadratic).
* Countermodels: `invariance_hypothesis_necessary` (the non-invariant quadratic `U₀₀²` does not
  factor through `P`) and `rank_zero_obstruction` (at `r = 0` an invariant constant is not linear in `P`).
* `linear_mean_collapse`: naive linear averaging of frames vanishes on the antipodal pair
  `U, -U` of the identical subspace, while the projector pool is `2 U Uᵀ ≠ 0`.

## Witnesses
`witness_weyl_rot_3x2` (3-4-5 rotation gauge on a non-axis `3×2` frame, gauge recovered as
`Uᵀ V`), `witness_quadratic_3x2` (an explicit invariant quadratic read as `⟨C, P⟩ = 11/3` on both
frames, with `C` recovered by the formula), `witness_weyl_swap_3x2` (reflection gauge).

## Scope (no overclaim)
* "Quadratic" means a polynomial of degree `≤ 2` in the entries of `U`. Higher-degree invariants
  are not linear in `P` in general (for example `tr(P A P B)`); this module says nothing about them.
* The result does not claim that `C` is unique: on `0 < r < m` it is unique only up to `C + λ I`
  paired with a constant shift (not formalised here).
* The real-valued corollaries need `r ≥ 1` and characteristic `0` (`4` and `r` invertible); the
  ring-level theorem states exactly which divisibility it uses.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace V8M07

open Matrix Finset

/-! ## Part A. Weyl `O(r)` orbit quotient of the projector map -/

section Weyl

variable {R : Type*} [CommRing R]
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- An orthonormal frame: `Uᵀ U = 1`. -/
def IsFrame (U : Matrix m n R) : Prop := Uᵀ * U = 1

/-- The orthogonal projector of a frame. -/
def proj (U : Matrix m n R) : Matrix m m R := U * Uᵀ

/-- Two-sided orthogonality of a square gauge (`Q ∈ O(r)`). -/
def IsOrth (Q : Matrix n n R) : Prop := Qᵀ * Q = 1 ∧ Q * Qᵀ = 1

/-- Same column span, as mutual factorisation (exact matrix form of `col U = col V`). -/
def SameSpan (U V : Matrix m n R) : Prop :=
  (∃ X : Matrix n n R, V = U * X) ∧ (∃ Y : Matrix n n R, U = V * Y)

theorem proj_symm (U : Matrix m n R) : (proj U)ᵀ = proj U := by
  unfold proj; rw [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem proj_mul_orth (U : Matrix m n R) {Q : Matrix n n R} (hQ : Q * Qᵀ = 1) :
    proj (U * Q) = proj U := by
  unfold proj
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul]

theorem proj_absorb {U : Matrix m n R} (hU : IsFrame U) (X : Matrix n n R) :
    proj U * (U * X) = U * X := by
  unfold proj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]

/-- Mutual absorption forces equal projectors (no frame hypothesis needed). -/
theorem proj_eq_of_mutual {U V : Matrix m n R} (hUV : proj U * V = V) (hVU : proj V * U = U) :
    proj U = proj V := by
  have h1 : proj U * proj V = proj V := by
    unfold proj at hUV ⊢; rw [← Matrix.mul_assoc, hUV]
  have h2 : proj V * proj U = proj U := by
    unfold proj at hVU ⊢; rw [← Matrix.mul_assoc, hVU]
  calc proj U = (proj U)ᵀ := (proj_symm U).symm
    _ = (proj V * proj U)ᵀ := by rw [h2]
    _ = proj U * proj V := by rw [Matrix.transpose_mul, proj_symm, proj_symm]
    _ = proj V := h1

/-- Equal projectors give the explicit orthogonal gauge `Q = Uᵀ V` with `V = U Q`. -/
theorem frame_factor {U V : Matrix m n R} (hU : IsFrame U) (hV : IsFrame V)
    (h : proj U = proj V) : V = U * (Uᵀ * V) ∧ IsOrth (Uᵀ * V) := by
  have hVV : proj V * V = V := by
    unfold proj; rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hUU : proj U * U = U := by
    unfold proj; rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h] at hVV
    unfold proj at hVV
    rw [Matrix.mul_assoc] at hVV
    exact hVV.symm
  · have e : (Uᵀ * V)ᵀ * (Uᵀ * V) = Vᵀ * (proj U * V) := by
      unfold proj
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [e, h, hVV]; exact hV
  · have e : (Uᵀ * V) * (Uᵀ * V)ᵀ = Uᵀ * (proj V * U) := by
      unfold proj
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [e, ← h, hUU]; exact hU

/-- **V8-M07 (Weyl equivalence).** For orthonormal frames over any commutative ring:
same span ⇔ same projector ⇔ related by an orthogonal gauge. -/
theorem weyl_frame_iff {U V : Matrix m n R} (hU : IsFrame U) (hV : IsFrame V) :
    (SameSpan U V ↔ proj U = proj V) ∧
    (proj U = proj V ↔ ∃ Q : Matrix n n R, IsOrth Q ∧ V = U * Q) := by
  refine ⟨⟨fun ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun ⟨Q, hQ, hVQ⟩ => ?_⟩⟩
  · refine proj_eq_of_mutual ?_ ?_
    · rw [hX]; exact proj_absorb hU X
    · rw [hY]; exact proj_absorb hV Y
  · exact ⟨⟨_, (frame_factor hU hV h).1⟩, ⟨_, (frame_factor hV hU h.symm).1⟩⟩
  · exact ⟨_, (frame_factor hU hV h).2, (frame_factor hU hV h).1⟩
  · rw [hVQ]; exact (proj_mul_orth U hQ.2).symm

/-- The gauge of `weyl_frame_iff` is unique: if `V = U Q` then necessarily `Q = Uᵀ V`. -/
theorem gauge_unique {U : Matrix m n R} (hU : IsFrame U) {Q : Matrix n n R} :
    Uᵀ * (U * Q) = Q := by
  rw [← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem frame_mul_orth {U : Matrix m n R} (hU : IsFrame U) {Q : Matrix n n R} (hQ : IsOrth Q) :
    IsFrame (U * Q) := by
  unfold IsFrame
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, hQ.1]

/-- `O(r)`-invariance of a statistic on frames. -/
def OrInvariant {α : Type*} (f : Matrix m n R → α) : Prop :=
  ∀ (U : Matrix m n R) (Q : Matrix n n R), IsFrame U → IsOrth Q → f (U * Q) = f U

/-- **V8-M07 (universal orbit-quotient property).** A statistic on frames is `O(r)`-invariant
iff it factors through the projector map `U ↦ U Uᵀ` (any codomain, any commutative ring). -/
theorem invariant_factors_iff {α : Type*} (f : Matrix m n R → α) :
    OrInvariant f ↔ ∃ g : Matrix m m R → α, ∀ U, IsFrame U → f U = g (proj U) := by
  classical
  constructor
  · intro hf
    refine ⟨fun P => f (Classical.epsilon fun V : Matrix m n R => IsFrame V ∧ proj V = P),
      fun U hU => ?_⟩
    have hex : ∃ V : Matrix m n R, IsFrame V ∧ proj V = proj U := ⟨U, hU, rfl⟩
    obtain ⟨hV, hPV⟩ := Classical.epsilon_spec hex
    obtain ⟨hUV, hQ⟩ := frame_factor hV hU hPV
    exact (congrArg f hUV).trans (hf _ _ hV hQ)
  · rintro ⟨g, hg⟩ U Q hU hQ
    rw [hg _ (frame_mul_orth hU hQ), hg _ hU, proj_mul_orth U hQ.2]

/-- Uniqueness of the factor on the image of the projector map. -/
theorem factor_unique {α : Type*} (f : Matrix m n R → α) (g g' : Matrix m m R → α)
    (hg : ∀ U, IsFrame U → f U = g (proj U)) (hg' : ∀ U, IsFrame U → f U = g' (proj U))
    (U : Matrix m n R) (hU : IsFrame U) : g (proj U) = g' (proj U) :=
  (hg U hU).symm.trans (hg' U hU)

end Weyl

/-! ## Part B. Quadratic invariants are linear functionals of `P` -/

section Quadratic

variable {R : Type*} [CommRing R]
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Column `a` of `U`. -/
def col (U : Matrix m n R) (a : n) : m → R := fun i => U i a

/-- The `(a, b)` block term `u_aᵀ K_{ab} u_b`. -/
def qterm (K : n → n → Matrix m m R) (U : Matrix m n R) (a b : n) : R :=
  col U a ⬝ᵥ (K a b *ᵥ col U b)

/-- The general homogeneous quadratic form in the entries of `U`. -/
def quadForm (K : n → n → Matrix m m R) (U : Matrix m n R) : R :=
  ∑ a, ∑ b, qterm K U a b

/-- The same-column (diagonal) part of `quadForm`. -/
def diagPart (K : n → n → Matrix m m R) (U : Matrix m n R) : R :=
  ∑ a, qterm K U a a

/-- The Frobenius pairing `⟨C, P⟩ = Σ_{ij} C_ij P_ij`, a linear functional of `P`. -/
def pairing (C P : Matrix m m R) : R := ∑ i, ∑ j, C i j * P i j

theorem pairing_add_right (C P P' : Matrix m m R) :
    pairing C (P + P') = pairing C P + pairing C P' := by
  simp only [pairing, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairing_smul_right (C P : Matrix m m R) (t : R) :
    pairing C (t • P) = t * pairing C P := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pairing_add_left (C C' P : Matrix m m R) :
    pairing (C + C') P = pairing C P + pairing C' P := by
  simp only [pairing, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem pairing_smul_left (C P : Matrix m m R) (t : R) :
    pairing (t • C) P = t * pairing C P := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pairing_sum_left {ι : Type*} [Fintype ι] (F : ι → Matrix m m R) (P : Matrix m m R) :
    pairing (∑ a, F a) P = ∑ a, pairing (F a) P := by
  simp only [pairing, Matrix.sum_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem pairing_sum_right {ι : Type*} [Fintype ι] (C : Matrix m m R) (F : ι → Matrix m m R) :
    pairing C (∑ t, F t) = ∑ t, pairing C (F t) := by
  simp only [pairing, Matrix.sum_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem pairing_one (P : Matrix m m R) : pairing 1 P = P.trace := by
  simp [pairing, Matrix.one_apply, Matrix.trace]

/-- `Σ_b u_bᵀ C u_b = ⟨C, U Uᵀ⟩` for every matrix `U` (no frame hypothesis). -/
theorem sum_col_quad_eq_pairing (C : Matrix m m R) (U : Matrix m n R) :
    ∑ b, col U b ⬝ᵥ (C *ᵥ col U b) = pairing C (proj U) := by
  simp only [col, dotProduct, mulVec, pairing, proj, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring

/-- Sign of the column-`c` flip at column `a`. -/
def sgn (c a : n) : R := if a = c then -1 else 1

/-- The column sign flip `D_c = diag(±1)` (an element of the hyperoctahedral group). -/
def flipD (c : n) : Matrix n n R := diagonal (sgn c)

theorem sgn_mul_self (c a : n) : sgn (R := R) c a * sgn c a = 1 := by
  unfold sgn; split_ifs <;> simp

theorem flipD_orth (c : n) : IsOrth (flipD (R := R) c) := by
  have h : flipD (R := R) c * flipD c = 1 := by
    rw [flipD, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [sgn_mul_self]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have ht : (flipD (R := R) c)ᵀ = flipD c := Matrix.diagonal_transpose _
  exact ⟨by rw [ht, h], by rw [ht, h]⟩

theorem col_mul_diagonal (U : Matrix m n R) (d : n → R) (a : n) :
    col (U * diagonal d) a = d a • col U a := by
  funext i; simp [col, Matrix.mul_diagonal, mul_comm]

theorem quadForm_mul_diagonal (K : n → n → Matrix m m R) (U : Matrix m n R) (d : n → R) :
    quadForm K (U * diagonal d) = ∑ a, ∑ b, d a * d b * qterm K U a b := by
  unfold quadForm qterm
  simp only [col_mul_diagonal, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Counting identity: `Σ_c (1 - s_c(a) s_c(b)) = 4·[a ≠ b]`. -/
theorem sum_one_sub_sgn (a b : n) :
    ∑ c, (1 - sgn (R := R) c a * sgn c b) = 4 - 4 * (if a = b then 1 else 0) := by
  have h : ∀ c, (1 - sgn (R := R) c a * sgn c b) =
      2 * (if a = c then 1 else 0) + 2 * (if b = c then 1 else 0)
        - 4 * (if a = c then (if a = b then 1 else 0) else 0) := by
    intro c
    unfold sgn
    by_cases hac : a = c
    · subst hac
      by_cases hba : b = a
      · subst hba; norm_num
      · norm_num [hba, Ne.symm hba]
    · by_cases hbc : b = c
      · subst hbc; norm_num [hac]
      · norm_num [hac, hbc]
  rw [Finset.sum_congr rfl fun c _ => h c]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Summing the flip defects over all columns isolates `4 ×` the cross-column part. -/
theorem four_mul_offdiag (K : n → n → Matrix m m R) (U : Matrix m n R) :
    ∑ c : n, (quadForm K U - quadForm K (U * flipD (R := R) c)) =
      4 * (quadForm K U - diagPart K U) := by
  have hq : ∀ c : n, quadForm K U - quadForm K (U * flipD (R := R) c) =
      ∑ a, ∑ b, (1 - sgn (R := R) c a * sgn c b) * qterm K U a b := by
    intro c
    have e : quadForm K (U * flipD (R := R) c) = ∑ a, ∑ b, sgn (R := R) c a * sgn c b * qterm K U a b :=
      quadForm_mul_diagonal K U (sgn c)
    rw [e]
    unfold quadForm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  calc ∑ c : n, (quadForm K U - quadForm K (U * flipD (R := R) c))
      = ∑ c, ∑ a, ∑ b, (1 - sgn (R := R) c a * sgn c b) * qterm K U a b :=
        Finset.sum_congr rfl fun c _ => hq c
    _ = ∑ a, ∑ b, (∑ c, (1 - sgn (R := R) c a * sgn c b)) * qterm K U a b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ a, ∑ b, (4 - 4 * (if a = b then 1 else 0)) * qterm K U a b := by
        simp only [sum_one_sub_sgn]
    _ = 4 * (quadForm K U - diagPart K U) := by
        simp only [sub_mul, mul_assoc, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        unfold quadForm diagPart
        ring

/-- **Sign flips kill cross-column terms.** If `4` is a non-zero-divisor and the quadratic form is
invariant at `U` under every column sign flip, it equals its diagonal part at `U`. -/
theorem quadForm_eq_diagPart_of_sign_invariant (h4 : ∀ x : R, 4 * x = 0 → x = 0)
    (K : n → n → Matrix m m R) (U : Matrix m n R)
    (hs : ∀ c : n, quadForm K (U * flipD (R := R) c) = quadForm K U) :
    quadForm K U = diagPart K U := by
  have h0 : ∑ c : n, (quadForm K U - quadForm K (U * flipD (R := R) c)) = 0 := by simp [hs]
  rw [four_mul_offdiag] at h0
  exact sub_eq_zero.mp (h4 _ h0)

/-- `quadForm` is even: `f(-U) = f(U)`. -/
theorem quadForm_neg (K : n → n → Matrix m m R) (U : Matrix m n R) :
    quadForm K (-U) = quadForm K U := by
  have hc : ∀ a, col (-U) a = -col U a := fun a => by funext i; simp [col]
  simp only [quadForm, qterm, hc, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Coefficients of `U ↦ ⟨C, U Uᵀ⟩` as a quadratic form: `K_{ab} = δ_{ab} C`. -/
def diagCoeff (C : Matrix m m R) : n → n → Matrix m m R := fun a b => if a = b then C else 0

theorem quadForm_diagCoeff (C : Matrix m m R) (U : Matrix m n R) :
    quadForm (diagCoeff C) U = pairing C (proj U) := by
  rw [← sum_col_quad_eq_pairing]
  unfold quadForm qterm diagCoeff
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Every linear functional `⟨C, P⟩` of the projector is an `O(r)`-invariant quadratic form
(the converse direction: realizability of the whole class). -/
theorem linear_in_proj_invariant (C : Matrix m m R) :
    OrInvariant (quadForm (diagCoeff (n := n) C)) :=
  (invariant_factors_iff _).2 ⟨pairing C, fun U _ => quadForm_diagCoeff C U⟩

/-- Additive (unnormalised) projector pool of `k` frames. -/
def pool {k : ℕ} (U : Fin k → Matrix m n R) : Matrix m m R := ∑ t, proj (U t)

/-- `k!` order invariance: the pool does not depend on the order of the frames. -/
theorem pool_perm_invariant {k : ℕ} (U : Fin k → Matrix m n R) (σ : Equiv.Perm (Fin k)) :
    pool (U ∘ σ) = pool U :=
  Equiv.sum_comp σ (fun t => proj (U t))

/-- A quadratic reader loses nothing on the pool: the sum of readouts is the readout of the pool. -/
theorem pool_readout_exact {k : ℕ} (C : Matrix m m R) (U : Fin k → Matrix m n R) :
    ∑ t, pairing C (proj (U t)) = pairing C (pool U) :=
  (pairing_sum_right C _).symm

end Quadratic

section Shift

variable {R : Type*} [CommRing R]
variable {m : Type*} [Fintype m] [DecidableEq m]
variable {r : ℕ} [NeZero r]

/-- The cyclic column shift `a ↦ a + k` as a permutation matrix. -/
def shift (k : Fin r) : Matrix (Fin r) (Fin r) R := Matrix.of fun i j => if i = j + k then 1 else 0

theorem mul_shift (U : Matrix m (Fin r) R) (k : Fin r) :
    U * shift (R := R) k = U.submatrix id (· + k) := by
  ext x j
  simp [shift, Matrix.mul_apply]

theorem shift_orth (k : Fin r) : IsOrth (shift (R := R) k) := by
  have h : (shift (R := R) k)ᵀ * shift (R := R) k = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [shift, Matrix.mul_apply, Function.swap]
    · simp [shift, Matrix.mul_apply, Function.swap, Matrix.one_apply_ne hij, Ne.symm hij]
  exact ⟨h, mul_eq_one_comm.mp h⟩

/-- **V8-M07 (ring-level quadratic linearity).** Over any commutative ring in which `4` is a
non-zero-divisor, a quadratic form on `m × r` frames that is invariant under column sign flips and
cyclic column shifts satisfies `r · f(U) = ⟨Σ_a K_aa, U Uᵀ⟩` on every frame. -/
theorem quadratic_Br_invariant_linear (h4 : ∀ x : R, 4 * x = 0 → x = 0)
    (K : Fin r → Fin r → Matrix m m R)
    (hs : ∀ U : Matrix m (Fin r) R, IsFrame U →
      ∀ c : Fin r, quadForm K (U * flipD (R := R) c) = quadForm K U)
    (hc : ∀ U : Matrix m (Fin r) R, IsFrame U →
      ∀ k : Fin r, quadForm K (U * shift (R := R) k) = quadForm K U)
    (U : Matrix m (Fin r) R) (hU : IsFrame U) :
    (r : R) * quadForm K U = pairing (∑ a, K a a) (proj U) := by
  have hsf : ∀ k : Fin r, IsFrame (U * shift (R := R) k) := fun k => frame_mul_orth hU (shift_orth k)
  have step : ∀ k : Fin r,
      quadForm K U = ∑ a, col U (a + k) ⬝ᵥ (K a a *ᵥ col U (a + k)) := by
    intro k
    rw [← hc U hU k, quadForm_eq_diagPart_of_sign_invariant h4 K _ (hs _ (hsf k)), diagPart,
      mul_shift]
    rfl
  calc (r : R) * quadForm K U = ∑ _k : Fin r, quadForm K U := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ k : Fin r, ∑ a, col U (a + k) ⬝ᵥ (K a a *ᵥ col U (a + k)) :=
        Finset.sum_congr rfl fun k _ => step k
    _ = ∑ a, ∑ b, col U b ⬝ᵥ (K a a *ᵥ col U b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ =>
          Fintype.sum_equiv (Equiv.addLeft a) _ (fun b => col U b ⬝ᵥ (K a a *ᵥ col U b))
            (fun _ => rfl)
    _ = ∑ a, pairing (K a a) (proj U) :=
        Finset.sum_congr rfl fun a _ => sum_col_quad_eq_pairing _ _
    _ = pairing (∑ a, K a a) (proj U) := (pairing_sum_left _ _).symm

end Shift

section Field

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
variable {m : Type*} [Fintype m] [DecidableEq m]
variable {r : ℕ} [NeZero r]

theorem four_regular (x : 𝕜) (h : 4 * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- **V8-M07 (`quadratic_invariant_linear_in_proj`).** Over a field of characteristic `0`
(e.g. `ℝ`) with `r ≥ 1`, every `O(r)`-invariant quadratic form on frames is a linear functional of
`P = U Uᵀ`, with the explicit coefficient `C = r⁻¹ Σ_a K_aa`. -/
theorem quadratic_invariant_linear_in_proj (K : Fin r → Fin r → Matrix m m 𝕜)
    (hK : OrInvariant (quadForm K)) :
    ∀ U : Matrix m (Fin r) 𝕜, IsFrame U →
      quadForm K U = pairing ((r : 𝕜)⁻¹ • ∑ a, K a a) (proj U) := by
  intro U hU
  have hr : (r : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have key := quadratic_Br_invariant_linear four_regular K
    (fun V hV c => hK V _ hV (flipD_orth c)) (fun V hV k => hK V _ hV (shift_orth k)) U hU
  rw [pairing_smul_left, ← key, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

/-- The class of `O(r)`-invariant quadratic forms on frames is exactly the class of linear
functionals of the projector. -/
theorem quadratic_invariant_iff_linear_in_proj (K : Fin r → Fin r → Matrix m m 𝕜) :
    OrInvariant (quadForm K) ↔
      ∃ C : Matrix m m 𝕜, ∀ U : Matrix m (Fin r) 𝕜, IsFrame U → quadForm K U = pairing C (proj U) :=
  ⟨fun hK => ⟨_, quadratic_invariant_linear_in_proj K hK⟩,
    fun ⟨C, hC⟩ => (invariant_factors_iff _).2 ⟨pairing C, hC⟩⟩

/-- Linear part of a degree-`≤ 2` polynomial in the entries of `U`. -/
def linForm (L U : Matrix m (Fin r) 𝕜) : 𝕜 := ∑ i, ∑ a, L i a * U i a

/-- General polynomial of degree `≤ 2`: constant + linear + quadratic. -/
def affQuad (c : 𝕜) (L : Matrix m (Fin r) 𝕜) (K : Fin r → Fin r → Matrix m m 𝕜)
    (U : Matrix m (Fin r) 𝕜) : 𝕜 :=
  c + linForm L U + quadForm K U

theorem linForm_neg (L U : Matrix m (Fin r) 𝕜) : linForm L (-U) = -linForm L U := by
  simp [linForm, Finset.sum_neg_distrib]

theorem trace_proj (U : Matrix m (Fin r) 𝕜) (hU : IsFrame U) : (proj U).trace = r := by
  unfold proj
  rw [Matrix.trace_mul_comm, hU, Matrix.trace_one, Fintype.card_fin]

/-- **Inhomogeneous extension.** Every `O(r)`-invariant polynomial of degree `≤ 2` in the entries
of a frame is a linear functional of `P` (`r ≥ 1`, characteristic `0`). The linear part is forced
to vanish by `Q = -1`, and the constant is absorbed through `tr P = r`. -/
theorem affine_quadratic_invariant_linear_in_proj (c : 𝕜) (L : Matrix m (Fin r) 𝕜)
    (K : Fin r → Fin r → Matrix m m 𝕜) (hf : OrInvariant (affQuad c L K)) :
    ∃ C : Matrix m m 𝕜, ∀ U : Matrix m (Fin r) 𝕜, IsFrame U →
      affQuad c L K U = pairing C (proj U) := by
  have hr : (r : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hneg1 : IsOrth (-1 : Matrix (Fin r) (Fin r) 𝕜) := ⟨by simp, by simp⟩
  have hlin : ∀ U : Matrix m (Fin r) 𝕜, IsFrame U → linForm L U = 0 := by
    intro U hU
    have h := hf U _ hU hneg1
    rw [Matrix.mul_neg, Matrix.mul_one] at h
    unfold affQuad at h
    rw [linForm_neg, quadForm_neg] at h
    have h2 : 2 * linForm L U = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hq : OrInvariant (quadForm K) := by
    intro U Q hU hQ
    have h := hf U Q hU hQ
    unfold affQuad at h
    rw [hlin _ (frame_mul_orth hU hQ), hlin _ hU] at h
    linear_combination h
  refine ⟨(r : 𝕜)⁻¹ • ∑ a, K a a + (c / r) • 1, fun U hU => ?_⟩
  rw [pairing_add_left, ← quadratic_invariant_linear_in_proj K hq U hU, pairing_smul_left,
    pairing_one, trace_proj U hU]
  unfold affQuad
  rw [hlin U hU, div_mul_cancel₀ c hr]
  ring

end Field

/-- Real specialisation of `quadratic_invariant_linear_in_proj`. -/
theorem quadratic_invariant_linear_in_proj_real {m : Type*} [Fintype m] [DecidableEq m]
    {r : ℕ} [NeZero r] (K : Fin r → Fin r → Matrix m m ℝ) (hK : OrInvariant (quadForm K)) :
    ∃ C : Matrix m m ℝ, ∀ U : Matrix m (Fin r) ℝ, IsFrame U → quadForm K U = pairing C (proj U) :=
  ⟨_, quadratic_invariant_linear_in_proj K hK⟩

/-! ## Countermodels -/

/-- **Countermodel (linear frame averaging collapses).** `U` and `-U = U·(-1)` are frames of the
identical subspace; their linear mean is `0`, while the projector pool is `2 U Uᵀ ≠ 0` with
trace `2r`. -/
theorem linear_mean_collapse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty n] (U : Matrix m n ℝ) (hU : IsFrame U) :
    IsFrame (-U) ∧ proj (-U) = proj U ∧ (1 / 2 : ℝ) • (U + -U) = 0 ∧
    (proj U + proj (-U)).trace = 2 * Fintype.card n ∧ proj U + proj (-U) ≠ 0 ∧
    IsOrth (-1 : Matrix n n ℝ) ∧ U * (-1 : Matrix n n ℝ) = -U := by
  have hneg : IsFrame (-U) := by
    unfold IsFrame at *; rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hU]
  have hp : proj (-U) = proj U := by
    unfold proj; rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have htr : (proj U).trace = Fintype.card n := by
    unfold proj; rw [Matrix.trace_mul_comm, hU, Matrix.trace_one]
  have htr2 : (proj U + proj (-U)).trace = 2 * Fintype.card n := by
    rw [hp, Matrix.trace_add, htr]; ring
  have hcard : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  refine ⟨hneg, hp, by simp, htr2, fun h0 => ?_, ⟨by simp, by simp⟩, by simp⟩
  rw [h0, Matrix.trace_zero] at htr2; linarith

/-- The axis line `e₁ ⊂ ℝ²` as a `2 × 1` frame. -/
def e1 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- **Countermodel (frame hypothesis is necessary in `weyl_frame_iff`).** `e₁` and `2 e₁` span
the same line, yet `2 e₁` is not a frame, the projectors differ and no orthogonal gauge exists. -/
theorem frame_hypothesis_necessary :
    IsFrame e1 ∧ ¬ IsFrame ((2 : ℝ) • e1) ∧ SameSpan e1 ((2 : ℝ) • e1) ∧
    proj e1 ≠ proj ((2 : ℝ) • e1) ∧
    ¬ ∃ Q : Matrix (Fin 1) (Fin 1) ℝ, IsOrth Q ∧ (2 : ℝ) • e1 = e1 * Q := by
  refine ⟨?_, ?_, ⟨⟨!![2], ?_⟩, ⟨!![1 / 2], ?_⟩⟩, ?_, ?_⟩
  · unfold IsFrame e1; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [e1, Matrix.mul_apply] at this
    norm_num at this
  · ext i j; fin_cases i <;> fin_cases j <;> simp [e1, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [e1, Matrix.mul_apply]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [proj, e1, Matrix.mul_apply] at this
    norm_num at this
  · rintro ⟨Q, hQ, h⟩
    have h00 := congrFun (congrFun h 0) 0
    simp [e1, Matrix.mul_apply] at h00
    have hq := congrFun (congrFun hQ.1 0) 0
    simp [Matrix.mul_apply] at hq
    rw [← h00] at hq
    norm_num at hq

/-- The coordinate swap gauge on `ℝ²`. -/
def Swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The non-invariant quadratic `U ↦ U₀₀²` on `2 × 2` frames. -/
def Kcorner : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => if a = 0 ∧ b = 0 then !![1, 0; 0, 0] else 0

theorem quadForm_Kcorner (U : Matrix (Fin 2) (Fin 2) ℝ) : quadForm Kcorner U = U 0 0 ^ 2 := by
  simp [quadForm, qterm, col, Kcorner, Fin.sum_univ_two, dotProduct, mulVec]
  ring

/-- **Countermodel (invariance is necessary).** On `2 × 2` frames (orthogonal matrices) every
projector equals `1`, but the quadratic `U₀₀²` takes the values `1` and `0`: it is not
`O(2)`-invariant and factors through no function of `P` whatsoever. -/
theorem invariance_hypothesis_necessary :
    IsFrame (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ IsFrame Swap ∧
    proj (1 : Matrix (Fin 2) (Fin 2) ℝ) = proj Swap ∧
    quadForm Kcorner 1 = 1 ∧ quadForm Kcorner Swap = 0 ∧
    ¬ OrInvariant (quadForm Kcorner) ∧
    ¬ ∃ g : Matrix (Fin 2) (Fin 2) ℝ → ℝ,
      ∀ U : Matrix (Fin 2) (Fin 2) ℝ, IsFrame U → quadForm Kcorner U = g (proj U) := by
  have h1 : IsFrame (1 : Matrix (Fin 2) (Fin 2) ℝ) := by unfold IsFrame; simp
  have hS : IsFrame Swap := by
    unfold IsFrame Swap; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
  have hSorth : IsOrth Swap := ⟨hS, by
    unfold Swap; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ]⟩
  have hp : proj (1 : Matrix (Fin 2) (Fin 2) ℝ) = proj Swap := by
    rw [← Matrix.one_mul Swap]; exact (proj_mul_orth _ hSorth.2).symm
  have v1 : quadForm Kcorner 1 = 1 := by rw [quadForm_Kcorner]; simp
  have v0 : quadForm Kcorner Swap = 0 := by rw [quadForm_Kcorner]; simp [Swap]
  refine ⟨h1, hS, hp, v1, v0, fun hinv => ?_, fun ⟨g, hg⟩ => ?_⟩
  · have := hinv 1 Swap h1 hSorth
    rw [Matrix.one_mul, v0, v1] at this
    norm_num at this
  · have e1' := hg 1 h1
    have e2' := hg Swap hS
    rw [v1, hp] at e1'
    rw [v0] at e2'
    rw [← e2'] at e1'
    norm_num at e1'

/-- **Countermodel (`r ≥ 1` is necessary for the inhomogeneous extension).** At `r = 0` the only
projector is `0`, so the invariant constant `1` is no linear functional of `P`. -/
theorem rank_zero_obstruction :
    OrInvariant (affQuad (1 : ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ) (fun _ _ => 0)) ∧
    ¬ ∃ C : Matrix (Fin 1) (Fin 1) ℝ, ∀ U : Matrix (Fin 1) (Fin 0) ℝ, IsFrame U →
      affQuad (1 : ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ) (fun _ _ => 0) U = pairing C (proj U) := by
  have hval : ∀ U : Matrix (Fin 1) (Fin 0) ℝ,
      affQuad (1 : ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ) (fun _ _ => 0) U = 1 := by
    intro U; simp [affQuad, linForm, quadForm]
  refine ⟨fun U Q _ _ => by rw [hval, hval], fun ⟨C, hC⟩ => ?_⟩
  have hF : IsFrame (0 : Matrix (Fin 1) (Fin 0) ℝ) := by
    unfold IsFrame; exact Subsingleton.elim _ _
  have h := hC 0 hF
  rw [hval] at h
  simp [pairing, proj] at h

/-! ## Witnesses -/

/-- A non-axis `3 × 2` frame. -/
def Ua : Matrix (Fin 3) (Fin 2) ℝ := !![2/3, 2/3; 2/3, -1/3; 1/3, -2/3]

/-- The `3-4-5` rotation gauge. -/
def Rot345 : Matrix (Fin 2) (Fin 2) ℝ := !![3/5, -4/5; 4/5, 3/5]

/-- The rotated frame `V = Ua · Rot345`, written out exactly. -/
def Vrot : Matrix (Fin 3) (Fin 2) ℝ := !![14/15, -2/15; 2/15, -11/15; -1/3, -2/3]

theorem Ua_frame : IsFrame Ua := by
  unfold IsFrame Ua; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem Rot345_orth : IsOrth Rot345 := by
  unfold IsOrth Rot345; constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem Vrot_eq : Ua * Rot345 = Vrot := by
  unfold Ua Rot345 Vrot; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- **Witness 1 (`witness_weyl_rot_3x2`).** A genuine rotation gauge on a non-axis `3 × 2` frame:
both are frames, they span the same plane, the projectors agree, the gauge is recovered exactly
as `Uaᵀ Vrot`, and the frames themselves differ. -/
theorem witness_weyl_rot_3x2 :
    IsFrame Ua ∧ IsFrame Vrot ∧ IsOrth Rot345 ∧ Vrot ≠ Ua ∧
    SameSpan Ua Vrot ∧ proj Ua = proj Vrot ∧ Uaᵀ * Vrot = Rot345 ∧
    proj Ua = !![8/9, 2/9, -2/9; 2/9, 5/9, 4/9; -2/9, 4/9, 5/9] := by
  have hV : IsFrame Vrot := by rw [← Vrot_eq]; exact frame_mul_orth Ua_frame Rot345_orth
  have hp : proj Ua = proj Vrot := by rw [← Vrot_eq, proj_mul_orth Ua Rot345_orth.2]
  refine ⟨Ua_frame, hV, Rot345_orth, fun h => ?_, ((weyl_frame_iff Ua_frame hV).1).2 hp, hp,
    by rw [← Vrot_eq]; exact gauge_unique Ua_frame, ?_⟩
  · have := congrFun (congrFun h 0) 0
    simp [Ua, Vrot] at this
    norm_num at this
  · unfold proj Ua; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- Witness reflection gauge (`det = -1`) on the same frame. -/
theorem witness_weyl_swap_3x2 :
    IsOrth Swap ∧ Ua * Swap ≠ Ua ∧ proj (Ua * Swap) = proj Ua ∧ Uaᵀ * (Ua * Swap) = Swap := by
  have hS : IsOrth Swap := by
    unfold IsOrth Swap; constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨hS, fun h => ?_, proj_mul_orth Ua hS.2, gauge_unique Ua_frame⟩
  have := congrFun (congrFun h 1) 0
  simp [Ua, Swap, Matrix.mul_apply, Fin.sum_univ_succ] at this
  norm_num at this

/-- The diagonal readout `C₃ = diag(1, 2, 3)`. -/
def C3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 2, 0; 0, 0, 3]

/-- **Witness 2 (`witness_quadratic_3x2`).** The quadratic form `K = δ_ab C₃` on `3 × 2` frames is
`O(2)`-invariant; the explicit formula `r⁻¹ Σ_a K_aa` recovers `C₃`, and both the frame `Ua` and
its rotation `Vrot` read the same nonzero value `11/3 = ⟨C₃, P⟩`. -/
theorem witness_quadratic_3x2 :
    OrInvariant (quadForm (diagCoeff (n := Fin 2) C3)) ∧
    ((2 : ℕ) : ℝ)⁻¹ • ∑ a : Fin 2, diagCoeff (n := Fin 2) C3 a a = C3 ∧
    quadForm (diagCoeff (n := Fin 2) C3) Ua = 11 / 3 ∧
    quadForm (diagCoeff (n := Fin 2) C3) Vrot = 11 / 3 := by
  have hUa : quadForm (diagCoeff (n := Fin 2) C3) Ua = 11 / 3 := by
    rw [quadForm_diagCoeff, (witness_weyl_rot_3x2).2.2.2.2.2.2.2]
    simp [pairing, C3, Fin.sum_univ_succ]
    norm_num
  refine ⟨linear_in_proj_invariant C3, ?_, hUa, ?_⟩
  · rw [show (∑ a : Fin 2, diagCoeff (n := Fin 2) C3 a a) = C3 + C3 by
      rw [Fin.sum_univ_two]; simp [diagCoeff], ← two_smul ℝ C3, smul_smul]
    norm_num
  · rw [quadForm_diagCoeff, ← (witness_weyl_rot_3x2).2.2.2.2.2.1, ← quadForm_diagCoeff, hUa]

end V8M07
