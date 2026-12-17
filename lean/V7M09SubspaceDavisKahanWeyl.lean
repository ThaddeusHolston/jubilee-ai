import Mathlib

/-!
# V7-M09 — Wall 2: full subspace Davis–Kahan `sin Θ` (Frobenius), the Weyl step,
# and exact fixed-population principal-angle laws for deleting tenants

Stage-2 miner `V7-M09` (Claude, slot 05/18) for Jubilee AI v7.0. Standalone: imports only
Mathlib. Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Every statement lives in an arbitrary real inner-product space `F` (finite-dimensional only
where the dimension count of Courant–Fischer is needed). A family of `r` columns
`V : Fin r → F` plays the role of a `d × r` matrix, and `frob V = √(Σⱼ ‖V j‖²)` is its
Frobenius norm. For orthonormal columns `Ṽ` and `Q` the projector onto the complement of the
clean top-`r` space, `frob (Q ∘ Ṽ) = ‖sin Θ‖_F`.

## Part B1 — subspace Davis–Kahan
* `dk_column` — one column: `(μ − λ) ‖Q v‖ ≤ ‖E v‖` whenever `A v + E v = μ v`, `Q` is a
  contraction commuting with `A`, and the Rayleigh quotient of `A` on `ran Q` is `≤ λ`.
  No self-adjointness or idempotence of `Q` is used (strictly weaker than the scout seed).
* `dk_sin_theta_subspace_sq`, `dk_sin_theta_subspace` — the Frobenius law
  `(λ̃_r − λ_{r+1}) ‖Q Ṽ‖_F ≤ ‖E Ṽ‖_F` for every column family whose eigenvalues are `≥ λ̃_r`.
* `dk_sin_theta_subspace_sharp` — equality on an explicit witness at an *intermediate* angle
  (`sin Θ = 4/5`, the perturbed top eigenvector is unique: spectrum `{2, 1}`).
* `dk_full_flip_attained` — equality at `sin Θ = 1` (eigenvalue crossing).
* `dk_constant_optimal` — no constant `κ < 1` can replace `1` (`Upper == Lower`).
* `dk_obstruction_rayleigh` — countermodel: without the complement Rayleigh bound the law fails.

## Part B2 — Weyl / Courant–Fischer step
* `weyl_rayleigh_shift` — `⟪x, (A+E)x⟫ ≥ (λ − ‖E‖) ‖x‖²` on every vector where `⟪x, Ax⟫ ≥ λ‖x‖²`.
* `weyl_eigenvalue_lower_bound` — `λ̃_r ≥ λ_r − ‖E‖`, proved from the two spectral subspaces
  (top-`r` of `A`, bottom-`(n−r+1)` of `A + E`) by the dimension count `r + (n−r+1) > n`.
* `weyl_attained` — equality `λ̃_r = λ_r − ‖E‖`.
* `weyl_obstruction_dimension` — countermodel: with `dim S + dim W = n` the conclusion fails.

## Part B3 — deleting `c` tenants from an `N`-tenant pool
* `deletion_contraction_bound`, `deletion_weyl_gap`, `deletion_dk_sin_theta` — removing `c`
  contractive tenant deposits is a perturbation of operator norm `≤ c`, so the survivor gap is
  `≥ λ_r − c` and `(λ̃_r − λ_{r+1}) ‖Q Ṽ‖_F ≤ c ‖Ṽ‖_F`.
* `deletion_angle_disk`, `deletion_angle_capacity`, `fixed_population_deletion_angle_bound` —
  the exact fixed-population law in the principal plane: with clean sum `G` (length `g`),
  survivor sum `T` of `n` unit deposits, deleted sum `G − T` of `c` unit deposits,
  `cos 2θ ≥ √(1 − c²/g²)` always and `cos 2θ ≥ (g² + n² − c²)/(2 g n)` when `g² > c² + n²`.
* `fixed_population_deletion_angle_exact` — both branches attained (`Upper == Lower`).
* `deletion_capacity_obstruction` — the capacity branch is false without `g² > c² + n²`.

## Part B4 — exact ledger algebra (Hot == Cold, `k!` order invariance)
* `ledger_hot_eq_cold`, `ledger_order_invariant`, `pool_deletion_shift_exact`,
  `pool_hot_eq_cold`, `pool_deletion_shift_norm`.
-/

set_option autoImplicit false

noncomputable section

namespace V7M09

open scoped InnerProductSpace
open Finset

section Core

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Frobenius norm of a column family `V : Fin r → F` (a `d × r` matrix). -/
def frob {r : ℕ} (V : Fin r → F) : ℝ := Real.sqrt (∑ j, ‖V j‖ ^ 2)

omit [InnerProductSpace ℝ F] in
theorem frob_nonneg {r : ℕ} (V : Fin r → F) : 0 ≤ frob V := Real.sqrt_nonneg _

omit [InnerProductSpace ℝ F] in
theorem frob_sq {r : ℕ} (V : Fin r → F) : frob V ^ 2 = ∑ j, ‖V j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [InnerProductSpace ℝ F] in
theorem frob_single (x : F) : frob (fun _ : Fin 1 => x) = ‖x‖ := by
  simp [frob, Real.sqrt_sq (norm_nonneg x)]

/-- The rank-one operator `x ↦ ⟪a, x⟫ b` (the matrix `b aᵀ`). -/
def rankOne (a b : F) : F →ₗ[ℝ] F where
  toFun x := ⟪a, x⟫_ℝ • b
  map_add' x y := by simp only [inner_add_right, add_smul]
  map_smul' t x := by simp only [real_inner_smul_right, smul_smul, RingHom.id_apply]

@[simp] theorem rankOne_apply (a b x : F) : rankOne a b x = ⟪a, x⟫_ℝ • b := rfl

/-! ### Part B1 — subspace Davis–Kahan -/

/-- One-column Davis–Kahan: `(μ − λ) ‖Q v‖ ≤ ‖E v‖`. `Q` need only be a contraction commuting
with `A` whose range carries Rayleigh quotients of `A` at most `λ`. -/
theorem dk_column (A E Q : F →ₗ[ℝ] F) (lam mu : ℝ) (v : F)
    (hQA : ∀ x, Q (A x) = A (Q x))
    (hQc : ∀ x, ‖Q x‖ ≤ ‖x‖)
    (hRay : ∀ x, ⟪Q x, A (Q x)⟫_ℝ ≤ lam * ‖Q x‖ ^ 2)
    (heig : A v + E v = mu • v) :
    (mu - lam) * ‖Q v‖ ≤ ‖E v‖ := by
  have hEv : E v = mu • v - A v := by rw [← heig]; abel
  have hQE : Q (E v) = mu • Q v - A (Q v) := by rw [hEv, map_sub, map_smul, hQA]
  have hin : ⟪Q v, Q (E v)⟫_ℝ = mu * ‖Q v‖ ^ 2 - ⟪Q v, A (Q v)⟫_ℝ := by
    rw [hQE, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hlow : (mu - lam) * ‖Q v‖ ^ 2 ≤ ⟪Q v, Q (E v)⟫_ℝ := by
    rw [hin]; nlinarith [hRay v]
  have hup : ⟪Q v, Q (E v)⟫_ℝ ≤ ‖Q v‖ * ‖E v‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hQc _) (norm_nonneg _))
  rcases (norm_nonneg (Q v)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · have h2 : ‖Q v‖ * ((mu - lam) * ‖Q v‖) ≤ ‖Q v‖ * ‖E v‖ := by nlinarith
    exact le_of_mul_le_mul_left h2 hpos

/-- Squared Frobenius Davis–Kahan: `(λ̃_r − λ_{r+1})² ‖Q Ṽ‖_F² ≤ ‖E Ṽ‖_F²`. -/
theorem dk_sin_theta_subspace_sq {r : ℕ} (A E Q : F →ₗ[ℝ] F) (lam mu : ℝ)
    (mus : Fin r → ℝ) (V : Fin r → F)
    (hQA : ∀ x, Q (A x) = A (Q x))
    (hQc : ∀ x, ‖Q x‖ ≤ ‖x‖)
    (hRay : ∀ x, ⟪Q x, A (Q x)⟫_ℝ ≤ lam * ‖Q x‖ ^ 2)
    (heig : ∀ j, A (V j) + E (V j) = mus j • V j) (hmu : ∀ j, mu ≤ mus j)
    (hgap : lam ≤ mu) :
    (mu - lam) ^ 2 * ∑ j, ‖Q (V j)‖ ^ 2 ≤ ∑ j, ‖E (V j)‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hc := dk_column A E Q lam (mus j) (V j) hQA hQc hRay (heig j)
  have h1 : (mu - lam) * ‖Q (V j)‖ ≤ ‖E (V j)‖ :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [hmu j]) (norm_nonneg _)) hc
  have h0 : 0 ≤ (mu - lam) * ‖Q (V j)‖ := mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith

/-- **Subspace Davis–Kahan `sin Θ` theorem (Frobenius).** If every column of `Ṽ` is an
eigenvector of `A + E` with eigenvalue `≥ λ̃_r`, then `(λ̃_r − λ_{r+1}) ‖Q Ṽ‖_F ≤ ‖E Ṽ‖_F`.
Holds for every sign of the gap (it is vacuous when `λ̃_r ≤ λ_{r+1}`). -/
theorem dk_sin_theta_subspace {r : ℕ} (A E Q : F →ₗ[ℝ] F) (lam mu : ℝ)
    (mus : Fin r → ℝ) (V : Fin r → F)
    (hQA : ∀ x, Q (A x) = A (Q x))
    (hQc : ∀ x, ‖Q x‖ ≤ ‖x‖)
    (hRay : ∀ x, ⟪Q x, A (Q x)⟫_ℝ ≤ lam * ‖Q x‖ ^ 2)
    (heig : ∀ j, A (V j) + E (V j) = mus j • V j) (hmu : ∀ j, mu ≤ mus j) :
    (mu - lam) * frob (fun j => Q (V j)) ≤ frob (fun j => E (V j)) := by
  have hQ0 := frob_nonneg (fun j => Q (V j))
  have hE0 := frob_nonneg (fun j => E (V j))
  rcases le_or_gt mu lam with h | h
  · nlinarith
  · have hsq := dk_sin_theta_subspace_sq A E Q lam mu mus V hQA hQc hRay heig hmu h.le
    have hl : 0 ≤ (mu - lam) * frob (fun j => Q (V j)) := mul_nonneg (by linarith) hQ0
    have h2 : ((mu - lam) * frob (fun j => Q (V j))) ^ 2 ≤ frob (fun j => E (V j)) ^ 2 := by
      rw [mul_pow, frob_sq, frob_sq]; exact hsq
    nlinarith

/-- A perturbation with `‖E x‖ ≤ L ‖x‖` has `‖E V‖_F ≤ L ‖V‖_F`. -/
theorem frob_comp_le {r : ℕ} (E : F →ₗ[ℝ] F) (L : ℝ) (hL : 0 ≤ L)
    (hE : ∀ x, ‖E x‖ ≤ L * ‖x‖) (V : Fin r → F) :
    frob (fun j => E (V j)) ≤ L * frob V := by
  have h : ∑ j, ‖E (V j)‖ ^ 2 ≤ L ^ 2 * ∑ j, ‖V j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := hE (V j)
    have h0 := norm_nonneg (E (V j))
    nlinarith [mul_le_mul h1 h1 h0 (h0.trans h1)]
  calc frob (fun j => E (V j)) ≤ Real.sqrt (L ^ 2 * ∑ j, ‖V j‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = L * frob V := by
      unfold frob; rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]

/-! ### Part B2 — Weyl / Courant–Fischer step -/

/-- Rayleigh form of Weyl: a perturbation of operator norm `≤ ‖E‖` lowers a Rayleigh lower
bound by at most `‖E‖`. -/
theorem weyl_rayleigh_shift (A E : F →ₗ[ℝ] F) (opE lam : ℝ) (x : F)
    (hE : ∀ y, ‖E y‖ ≤ opE * ‖y‖) (hx : lam * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ) :
    (lam - opE) * ‖x‖ ^ 2 ≤ ⟪x, (A + E) x⟫_ℝ := by
  rw [LinearMap.add_apply, inner_add_right]
  have h1 : -(‖x‖ * ‖E x‖) ≤ ⟪x, E x⟫_ℝ := by
    have := abs_real_inner_le_norm x (E x)
    linarith [neg_abs_le ⟪x, E x⟫_ℝ]
  have h2 : ‖x‖ * ‖E x‖ ≤ ‖x‖ * (opE * ‖x‖) :=
    mul_le_mul_of_nonneg_left (hE x) (norm_nonneg x)
  nlinarith

/-- **Weyl's eigenvalue stability, `λ̃_r ≥ λ_r − ‖E‖`.** `S` is the top-`r` spectral subspace of
`A` (Rayleigh quotients `≥ λ_r`), `W` the bottom spectral subspace of `A + E` belonging to
`λ̃_r, …, λ̃_n` (Rayleigh quotients `≤ λ̃_r`). Since `dim S + dim W = r + (n − r + 1) > n`,
they meet in a nonzero vector, which yields the bound (Courant–Fischer, proved here). -/
theorem weyl_eigenvalue_lower_bound [FiniteDimensional ℝ F] (A E : F →ₗ[ℝ] F)
    (S W : Submodule ℝ F) (lam_r lamt_r opE : ℝ)
    (hS : ∀ x ∈ S, lam_r * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ)
    (hW : ∀ x ∈ W, ⟪x, (A + E) x⟫_ℝ ≤ lamt_r * ‖x‖ ^ 2)
    (hdim : Module.finrank ℝ F < Module.finrank ℝ S + Module.finrank ℝ W)
    (hE : ∀ y, ‖E y‖ ≤ opE * ‖y‖) :
    lam_r - opE ≤ lamt_r := by
  have hne : S ⊓ W ≠ ⊥ := by
    intro hbot
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq S W
    rw [hbot] at h1
    simp only [finrank_bot, add_zero] at h1
    have h2 := Submodule.finrank_le (S ⊔ W)
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxS : x ∈ S := (Submodule.mem_inf.mp hx).1
  have hxW : x ∈ W := (Submodule.mem_inf.mp hx).2
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have h1 := weyl_rayleigh_shift A E opE lam_r x hE (hS x hxS)
  exact le_of_mul_le_mul_right (h1.trans (hW x hxW)) hpos

/-! ### Part B3 — deleting `c` tenants -/

/-- Deleting `c` contractive deposits is a perturbation of operator norm at most `c`. -/
theorem deletion_contraction_bound {c : ℕ} (P : Fin c → F →ₗ[ℝ] F)
    (hP : ∀ j x, ‖P j x‖ ≤ ‖x‖) (x : F) :
    ‖(∑ j, P j) x‖ ≤ c * ‖x‖ := by
  rw [LinearMap.sum_apply]
  calc ‖∑ j, P j x‖ ≤ ∑ j, ‖P j x‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin c, ‖x‖ := Finset.sum_le_sum fun j _ => hP j x
    _ = c * ‖x‖ := by simp

/-- Survivor gap after deleting `c` contractive deposits: `λ_r(S_K) ≥ λ_r(S_N) − c`. -/
theorem deletion_weyl_gap [FiniteDimensional ℝ F] {c : ℕ} (SN : F →ₗ[ℝ] F)
    (P : Fin c → F →ₗ[ℝ] F) (hP : ∀ j x, ‖P j x‖ ≤ ‖x‖)
    (S W : Submodule ℝ F) (lam_r lamK_r : ℝ)
    (hS : ∀ x ∈ S, lam_r * ‖x‖ ^ 2 ≤ ⟪x, SN x⟫_ℝ)
    (hW : ∀ x ∈ W, ⟪x, (SN - ∑ j, P j) x⟫_ℝ ≤ lamK_r * ‖x‖ ^ 2)
    (hdim : Module.finrank ℝ F < Module.finrank ℝ S + Module.finrank ℝ W) :
    lam_r - c ≤ lamK_r := by
  refine weyl_eigenvalue_lower_bound SN (-(∑ j, P j)) S W lam_r lamK_r c hS ?_ hdim ?_
  · intro x hx
    rw [← sub_eq_add_neg]
    exact hW x hx
  · intro y
    rw [LinearMap.neg_apply, norm_neg]
    exact deletion_contraction_bound P hP y

/-- Davis–Kahan after deleting `c` contractive deposits:
`(λ̃_r − λ_{r+1}) ‖Q Ṽ‖_F ≤ c ‖Ṽ‖_F` (`= c √r` for orthonormal `Ṽ`). -/
theorem deletion_dk_sin_theta {r c : ℕ} (SN Q : F →ₗ[ℝ] F) (P : Fin c → F →ₗ[ℝ] F)
    (hP : ∀ j x, ‖P j x‖ ≤ ‖x‖) (lam mu : ℝ) (mus : Fin r → ℝ) (V : Fin r → F)
    (hQA : ∀ x, Q (SN x) = SN (Q x))
    (hQc : ∀ x, ‖Q x‖ ≤ ‖x‖)
    (hRay : ∀ x, ⟪Q x, SN (Q x)⟫_ℝ ≤ lam * ‖Q x‖ ^ 2)
    (heig : ∀ j, (SN - ∑ i, P i) (V j) = mus j • V j) (hmu : ∀ j, mu ≤ mus j) :
    (mu - lam) * frob (fun j => Q (V j)) ≤ c * frob V := by
  have heig' : ∀ j, SN (V j) + (-(∑ i, P i)) (V j) = mus j • V j := by
    intro j
    rw [← heig j, LinearMap.sub_apply, LinearMap.neg_apply, sub_eq_add_neg]
  have h1 := dk_sin_theta_subspace SN (-(∑ i, P i)) Q lam mu mus V hQA hQc hRay heig' hmu
  have h2 := frob_comp_le (-(∑ i, P i)) c (Nat.cast_nonneg c) (fun y => by
    rw [LinearMap.neg_apply, norm_neg]; exact deletion_contraction_bound P hP y) V
  exact h1.trans h2

/-- Disk branch of the fixed-population law, in any inner-product space: if the deleted part
`G − T` has length `≤ c ≤ ‖G‖`, then `√(‖G‖² − c²) ‖T‖ ≤ ⟪G, T⟫`, i.e.
`cos 2θ ≥ √(1 − c²/g²)`. -/
theorem deletion_angle_disk (G T : F) (c : ℝ) (hc : ‖G - T‖ ≤ c) (hcg : c ≤ ‖G‖) :
    Real.sqrt (‖G‖ ^ 2 - c ^ 2) * ‖T‖ ≤ ⟪G, T⟫_ℝ := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have hlaw := norm_sub_sq_real G T
  have hsq : ‖G - T‖ ^ 2 ≤ c ^ 2 := by nlinarith [norm_nonneg (G - T)]
  have hs0 : 0 ≤ Real.sqrt (‖G‖ ^ 2 - c ^ 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (‖G‖ ^ 2 - c ^ 2) ^ 2 = ‖G‖ ^ 2 - c ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  nlinarith [sq_nonneg (‖T‖ - Real.sqrt (‖G‖ ^ 2 - c ^ 2))]

/-- Capacity branch: if moreover the `n` survivors give `‖T‖ ≤ n` and `g² > c² + n²`, then
`(g² + n² − c²) ‖T‖ ≤ 2 n ⟪G, T⟫`, i.e. `cos 2θ ≥ (g² + n² − c²)/(2 g n)`. -/
theorem deletion_angle_capacity (G T : F) (c n : ℝ) (hc : ‖G - T‖ ≤ c) (hn : ‖T‖ ≤ n)
    (hcap : c ^ 2 + n ^ 2 < ‖G‖ ^ 2) :
    (‖G‖ ^ 2 + n ^ 2 - c ^ 2) * ‖T‖ ≤ 2 * n * ⟪G, T⟫_ℝ := by
  have hlaw := norm_sub_sq_real G T
  have hsq : ‖G - T‖ ^ 2 ≤ c ^ 2 := by nlinarith [norm_nonneg (G - T)]
  have ht0 := norm_nonneg T
  have hn0 : 0 ≤ n := ht0.trans hn
  have hR : ‖G‖ ^ 2 + ‖T‖ ^ 2 - c ^ 2 ≤ 2 * ⟪G, T⟫_ℝ := by nlinarith
  have key : 0 ≤ (n - ‖T‖) * (‖G‖ ^ 2 - c ^ 2 - n * ‖T‖) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hn hn0]
  nlinarith [mul_le_mul_of_nonneg_left hR hn0]

omit [InnerProductSpace ℝ F] in
/-- `n` survivors and `c` deleted unit deposits: the deleted part has length `≤ c`, the
survivor part length `≤ n`. -/
theorem population_deletion_radius {n c : ℕ} (u : Fin n → F) (w : Fin c → F)
    (hu : ∀ i, ‖u i‖ = 1) (hw : ∀ j, ‖w j‖ = 1) :
    ‖(∑ i, u i + ∑ j, w j) - ∑ i, u i‖ ≤ c ∧ ‖∑ i, u i‖ ≤ n := by
  constructor
  · rw [add_sub_cancel_left]
    calc ‖∑ j, w j‖ ≤ ∑ j, ‖w j‖ := norm_sum_le _ _
      _ = c := by simp [hw]
  · calc ‖∑ i, u i‖ ≤ ∑ i, ‖u i‖ := norm_sum_le _ _
      _ = n := by simp [hu]

/-- **Fixed-population deletion law (bounds).** An `N = n + c` tenant pool of unit
(traceless, principal-plane) deposits loses `c` of them. With `G` the clean sum and `T` the
survivor sum, both branches of the sharp angle law hold. -/
theorem fixed_population_deletion_angle_bound {n c : ℕ} (u : Fin n → F) (w : Fin c → F)
    (hu : ∀ i, ‖u i‖ = 1) (hw : ∀ j, ‖w j‖ = 1) :
    ((c : ℝ) ≤ ‖∑ i, u i + ∑ j, w j‖ →
      Real.sqrt (‖∑ i, u i + ∑ j, w j‖ ^ 2 - (c : ℝ) ^ 2) * ‖∑ i, u i‖
        ≤ ⟪∑ i, u i + ∑ j, w j, ∑ i, u i⟫_ℝ) ∧
    ((c : ℝ) ^ 2 + (n : ℝ) ^ 2 < ‖∑ i, u i + ∑ j, w j‖ ^ 2 →
      (‖∑ i, u i + ∑ j, w j‖ ^ 2 + (n : ℝ) ^ 2 - (c : ℝ) ^ 2) * ‖∑ i, u i‖
        ≤ 2 * n * ⟪∑ i, u i + ∑ j, w j, ∑ i, u i⟫_ℝ) := by
  obtain ⟨hc, hn⟩ := population_deletion_radius u w hu hw
  exact ⟨fun hcg => deletion_angle_disk _ _ _ hc hcg,
    fun hcap => deletion_angle_capacity _ _ _ _ hc hn hcap⟩

end Core

/-! ### Explicit witnesses on an orthonormal pair -/

section Witness

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem inner_facts (e f : F) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) :
    ⟪e, e⟫_ℝ = 1 ∧ ⟪f, f⟫_ℝ = 1 ∧ ⟪f, e⟫_ℝ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq, he]; norm_num
  · rw [real_inner_self_eq_norm_sq, hf]; norm_num
  · rw [real_inner_comm]; exact hef

theorem norm_eq_of_inner {x : F} {a : ℝ} (ha : 0 ≤ a) (h : ⟪x, x⟫_ℝ = a ^ 2) : ‖x‖ = a := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg x]

/-- Clean pooled operator `A = 2 e eᵀ` (spectrum `{2, 0}`, gap 2). -/
def wA (e : F) : F →ₗ[ℝ] F := (2 : ℝ) • rankOne e e

/-- Complement projector `Q = f fᵀ`. -/
def wQ (f : F) : F →ₗ[ℝ] F := rankOne f f

/-- Symmetric perturbation with matrix `[[-16, 12], [12, 41]] / 25`; `A + E` has spectrum
`{2, 1}` with top eigenvector `(3e + 4f)/5`. -/
def wE (e f : F) : F →ₗ[ℝ] F :=
  (-16 / 25 : ℝ) • rankOne e e + (12 / 25 : ℝ) • rankOne e f + (12 / 25 : ℝ) • rankOne f e +
    (41 / 25 : ℝ) • rankOne f f

/-- The perturbed top eigenvector `(3/5) e + (4/5) f`. -/
def wV (e f : F) : Fin 1 → F := fun _ => (3 / 5 : ℝ) • e + (4 / 5 : ℝ) • f

/-- **Sharpness of subspace Davis–Kahan at an intermediate angle.** All hypotheses of
`dk_sin_theta_subspace` hold with `λ_{r+1} = 0`, `λ̃_r = 2`; the column is a unit vector; the
orthogonal unit vector `(4/5) e − (3/5) f` is the other eigenvector (eigenvalue `1 < 2`, so the
perturbed top space is unique); `‖Q Ṽ‖_F = sin Θ = 4/5`, `‖E Ṽ‖_F = 8/5`, and the bound is an
equality: `(2 − 0) · 4/5 = 8/5`. -/
theorem dk_sin_theta_subspace_sharp (e f : F) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫_ℝ = 0) :
    (∀ x, wQ f (wA e x) = wA e (wQ f x)) ∧ (∀ x, ‖wQ f x‖ ≤ ‖x‖) ∧
    (∀ x, ⟪wQ f x, wA e (wQ f x)⟫_ℝ ≤ 0 * ‖wQ f x‖ ^ 2) ∧
    (∀ j, wA e (wV e f j) + wE e f (wV e f j) = (2 : ℝ) • wV e f j) ∧
    ⟪wV e f 0, wV e f 0⟫_ℝ = 1 ∧
    (wA e + wE e f) ((4 / 5 : ℝ) • e - (3 / 5 : ℝ) • f) = (1 : ℝ) • ((4 / 5 : ℝ) • e - (3 / 5 : ℝ) • f) ∧
    frob (fun j => wQ f (wV e f j)) = 4 / 5 ∧ frob (fun j => wE e f (wV e f j)) = 8 / 5 ∧
    (2 - 0) * frob (fun j => wQ f (wV e f j)) = frob (fun j => wE e f (wV e f j)) := by
  obtain ⟨hee, hff, hfe⟩ := inner_facts e f he hf hef
  have hQV : wQ f (wV e f 0) = (4 / 5 : ℝ) • f := by
    simp only [wQ, wV, rankOne_apply, inner_add_right, real_inner_smul_right, hff, hfe]
    norm_num
  have hEV : wE e f (wV e f 0) = (8 / 5 : ℝ) • f := by
    simp only [wE, wV, LinearMap.add_apply, LinearMap.smul_apply, rankOne_apply,
      inner_add_right, real_inner_smul_right, hee, hff, hef, hfe]
    module
  have fQ : frob (fun j => wQ f (wV e f j)) = 4 / 5 := by
    rw [show (fun j => wQ f (wV e f j)) = fun _ : Fin 1 => (4 / 5 : ℝ) • f from
      funext fun j => by rw [Subsingleton.elim j 0, hQV], frob_single, norm_smul, hf]
    norm_num
  have fE : frob (fun j => wE e f (wV e f j)) = 8 / 5 := by
    rw [show (fun j => wE e f (wV e f j)) = fun _ : Fin 1 => (8 / 5 : ℝ) • f from
      funext fun j => by rw [Subsingleton.elim j 0, hEV], frob_single, norm_smul, hf]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fQ, fE, ?_⟩
  · intro x
    simp [wQ, wA, rankOne_apply, hef, hfe]
  · intro x
    rw [wQ, rankOne_apply, norm_smul, hf, mul_one, Real.norm_eq_abs]
    simpa [hf] using abs_real_inner_le_norm f x
  · intro x
    simp [wQ, wA, rankOne_apply, hef]
  · intro j
    rw [Subsingleton.elim j 0, hEV]
    simp only [wA, wV, LinearMap.smul_apply, rankOne_apply, inner_add_right,
      real_inner_smul_right, hee, hef]
    module
  · simp only [wV, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hee, hff, hef, hfe]
    norm_num
  · simp only [wA, wE, LinearMap.add_apply, LinearMap.smul_apply, rankOne_apply,
      inner_sub_right, real_inner_smul_right, hee, hff, hef, hfe]
    module
  · rw [fQ, fE]; norm_num

/-- Equality at `sin Θ = 1`: `A = 2 e eᵀ`, `E = 3 f fᵀ`; the eigenvalues cross and the new top
eigenvector `f` lies entirely in the old complement. `(3 − 0) · 1 = 3 = ‖E f‖`. -/
theorem dk_full_flip_attained (e f : F) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) :
    wA e f + (3 : ℝ) • rankOne f f f = (3 : ℝ) • f ∧
    wA e e + (3 : ℝ) • rankOne f f e = (2 : ℝ) • e ∧
    frob (fun _ : Fin 1 => wQ f f) = 1 ∧ frob (fun _ : Fin 1 => ((3 : ℝ) • rankOne f f) f) = 3 ∧
    (3 - 0) * frob (fun _ : Fin 1 => wQ f f) = frob (fun _ : Fin 1 => ((3 : ℝ) • rankOne f f) f) := by
  obtain ⟨-, hff, hfe⟩ := inner_facts e f he hf hef
  have h1 : frob (fun _ : Fin 1 => wQ f f) = 1 := by
    rw [frob_single, wQ, rankOne_apply, hff, one_smul, hf]
  have h3 : frob (fun _ : Fin 1 => ((3 : ℝ) • rankOne f f) f) = 3 := by
    rw [frob_single, LinearMap.smul_apply, rankOne_apply, hff, one_smul, norm_smul, hf]
    norm_num
  refine ⟨?_, ?_, h1, h3, ?_⟩
  · simp [wA, rankOne_apply, hef, hf]
  · simp [wA, rankOne_apply, hfe, he]
  · rw [h1, h3]; norm_num

/-- Hypotheses of the subspace law for the full-flip data, packaged. -/
theorem dk_full_flip_hyps (e f : F) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) :
    (∀ x, wQ f (wA e x) = wA e (wQ f x)) ∧ (∀ x, ‖wQ f x‖ ≤ ‖x‖) ∧
    (∀ x, ⟪wQ f x, wA e (wQ f x)⟫_ℝ ≤ 0 * ‖wQ f x‖ ^ 2) ∧
    (∀ j : Fin 1, wA e ((fun _ => f) j) + ((3 : ℝ) • rankOne f f) ((fun _ => f) j) =
      (3 : ℝ) • (fun _ => f) j) := by
  obtain ⟨-, -, hfe⟩ := inner_facts e f he hf hef
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp [wQ, wA, rankOne_apply, hef, hfe]
  · intro x
    rw [wQ, rankOne_apply, norm_smul, hf, mul_one, Real.norm_eq_abs]
    simpa [hf] using abs_real_inner_le_norm f x
  · intro x
    simp [wQ, wA, rankOne_apply, hef]
  · intro j
    simp [wA, rankOne_apply, hef, hf]

/-- Disk branch attained: `n = 6` survivors `e,e,e,e,f,−f` (sum `4e`), `c = 3` deleted copies
of `f`; `g = 5`, `‖T‖ = 4`, `⟪G,T⟫ = 16 = √(25 − 9) · 4`. -/
theorem disk_branch_attained (e f : F) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) :
    let u : Fin 6 → F := ![e, e, e, e, f, -f]
    let w : Fin 3 → F := fun _ => f
    (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧
    ‖∑ i, u i + ∑ j, w j‖ = 5 ∧ ‖∑ i, u i‖ = 4 ∧
    ⟪∑ i, u i + ∑ j, w j, ∑ i, u i⟫_ℝ = 16 ∧
    Real.sqrt (‖∑ i, u i + ∑ j, w j‖ ^ 2 - (3 : ℝ) ^ 2) * ‖∑ i, u i‖ =
      ⟪∑ i, u i + ∑ j, w j, ∑ i, u i⟫_ℝ ∧
    ¬ ((‖∑ i, u i + ∑ j, w j‖ ^ 2 + (6 : ℝ) ^ 2 - (3 : ℝ) ^ 2) * ‖∑ i, u i‖
        ≤ 2 * 6 * ⟪∑ i, u i + ∑ j, w j, ∑ i, u i⟫_ℝ) := by
  intro u w
  obtain ⟨hee, hff, hfe⟩ := inner_facts e f he hf hef
  have hT : ∑ i, u i = (4 : ℝ) • e := by
    simp only [u, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    module
  have hD : ∑ j, w j = (3 : ℝ) • f := by
    simp only [w, Fin.sum_univ_succ, Fin.sum_univ_zero]
    module
  have hGG : ⟪(4 : ℝ) • e + (3 : ℝ) • f, (4 : ℝ) • e + (3 : ℝ) • f⟫_ℝ = (5 : ℝ) ^ 2 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hee, hff, hef, hfe]
    norm_num
  have hTT : ⟪(4 : ℝ) • e, (4 : ℝ) • e⟫_ℝ = (4 : ℝ) ^ 2 := by
    simp only [real_inner_smul_left, real_inner_smul_right, hee]; norm_num
  have hGT : ⟪(4 : ℝ) • e + (3 : ℝ) • f, (4 : ℝ) • e⟫_ℝ = 16 := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hee, hfe]
    norm_num
  have nG := norm_eq_of_inner (by norm_num) hGG
  have nT := norm_eq_of_inner (by norm_num) hTT
  have h16 : Real.sqrt ((5 : ℝ) ^ 2 - 3 ^ 2) = 4 := by
    rw [show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, fun _ => hf, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [u, he, hf]
  · rw [hT, hD, nG]
  · rw [hT, nT]
  · rw [hT, hD, hGT]
  · rw [hT, hD, nG, nT, hGT, h16]; norm_num
  · rw [hT, hD, nG, nT, hGT]; norm_num

/-- Capacity branch attained: `n = 8` survivors all equal to `e`, `c = 5` deleted copies of the
unit vector `(3/5) e + (4/5) f`; `G = 11 e + 4 f`, `g² = 137 > 25 + 64`, and
`(g² + n² − c²) ‖T‖ = 1408 = 2 n ⟪G, T⟫`. -/
theorem capacity_branch_attained (e f : F) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫_ℝ = 0) :
    let u : Fin 8 → F := fun _ => e
    let w : Fin 5 → F := fun _ => (3 / 5 : ℝ) • e + (4 / 5 : ℝ) • f
    (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧
    (5 : ℝ) ^ 2 + (8 : ℝ) ^ 2 < ‖∑ i, u i + ∑ j, w j‖ ^ 2 ∧
    ‖∑ i, u i + ∑ j, w j‖ ^ 2 = 137 ∧ ‖∑ i, u i‖ = 8 ∧
    ⟪∑ i, u i + ∑ j, w j, ∑ i, u i⟫_ℝ = 88 ∧
    (‖∑ i, u i + ∑ j, w j‖ ^ 2 + (8 : ℝ) ^ 2 - (5 : ℝ) ^ 2) * ‖∑ i, u i‖ =
      2 * 8 * ⟪∑ i, u i + ∑ j, w j, ∑ i, u i⟫_ℝ := by
  intro u w
  obtain ⟨hee, hff, hfe⟩ := inner_facts e f he hf hef
  have hT : ∑ i, u i = (8 : ℝ) • e := by
    simp only [u, Fin.sum_univ_succ, Fin.sum_univ_zero]
    module
  have hG : ∑ i, u i + ∑ j, w j = (11 : ℝ) • e + (4 : ℝ) • f := by
    simp only [u, w, Fin.sum_univ_succ, Fin.sum_univ_zero]
    module
  have hww : ⟪(3 / 5 : ℝ) • e + (4 / 5 : ℝ) • f, (3 / 5 : ℝ) • e + (4 / 5 : ℝ) • f⟫_ℝ =
      (1 : ℝ) ^ 2 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hee, hff, hef, hfe]
    norm_num
  have hGG : ‖(11 : ℝ) • e + (4 : ℝ) • f‖ ^ 2 = 137 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hee, hff, hef, hfe]
    norm_num
  have hTT : ⟪(8 : ℝ) • e, (8 : ℝ) • e⟫_ℝ = (8 : ℝ) ^ 2 := by
    simp only [real_inner_smul_left, real_inner_smul_right, hee]; norm_num
  have hGT : ⟪(11 : ℝ) • e + (4 : ℝ) • f, (8 : ℝ) • e⟫_ℝ = 88 := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hee, hfe]
    norm_num
  have nT := norm_eq_of_inner (by norm_num) hTT
  refine ⟨fun _ => he, fun _ => norm_eq_of_inner (by norm_num) hww, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hG, hGG]; norm_num
  · rw [hG, hGG]
  · rw [hT, nT]
  · rw [hG, hT, hGT]
  · rw [hG, hT, hGG, nT, hGT]; norm_num

end Witness

/-! ### Concrete instantiation in `ℝ²` and the sharpness/obstruction theorems -/

section Concrete

/-- The standard orthonormal pair of Euclidean `ℝ²`. -/
theorem euclid2_pair :
    ∃ e f : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e, f⟫_ℝ = 0 := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  exact ⟨_, _, h.1 0, h.1 1, h.2 (by decide : (0 : Fin 2) ≠ 1)⟩

/-- **The Davis–Kahan constant 1 is optimal** (`Upper == Lower`): for every `κ < 1` there are
data in `ℝ²` satisfying all hypotheses of `dk_sin_theta_subspace` that violate the
`κ`-strengthened inequality. -/
theorem dk_constant_optimal (κ : ℝ) (hκ : κ < 1) :
    ∃ (A E Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (V : Fin 1 → EuclideanSpace ℝ (Fin 2)) (mus : Fin 1 → ℝ) (lam mu : ℝ),
      (∀ x, Q (A x) = A (Q x)) ∧ (∀ x, ‖Q x‖ ≤ ‖x‖) ∧
      (∀ x, ⟪Q x, A (Q x)⟫_ℝ ≤ lam * ‖Q x‖ ^ 2) ∧
      (∀ j, A (V j) + E (V j) = mus j • V j) ∧ (∀ j, mu ≤ mus j) ∧
      ¬ ((mu - lam) * frob (fun j => Q (V j)) ≤ κ * frob (fun j => E (V j))) := by
  obtain ⟨e, f, he, hf, hef⟩ := euclid2_pair
  obtain ⟨h1, h2, h3, h4⟩ := dk_full_flip_hyps e f he hf hef
  obtain ⟨-, -, hq, hE, -⟩ := dk_full_flip_attained e f he hf hef
  refine ⟨wA e, (3 : ℝ) • rankOne f f, wQ f, fun _ => f, fun _ => 3, 0, 3, h1, h2, h3, h4,
    fun _ => le_rfl, ?_⟩
  rw [hq, hE]
  intro h
  linarith

/-- The intermediate-angle sharp witness, instantiated in `ℝ²`. -/
theorem dk_sharp_euclid2 :
    ∃ (A E Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (V : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      (∀ x, Q (A x) = A (Q x)) ∧ (∀ x, ‖Q x‖ ≤ ‖x‖) ∧
      (∀ x, ⟪Q x, A (Q x)⟫_ℝ ≤ 0 * ‖Q x‖ ^ 2) ∧
      (∀ j, A (V j) + E (V j) = (2 : ℝ) • V j) ∧
      frob (fun j => Q (V j)) = 4 / 5 ∧
      (2 - 0) * frob (fun j => Q (V j)) = frob (fun j => E (V j)) := by
  obtain ⟨e, f, he, hf, hef⟩ := euclid2_pair
  obtain ⟨h1, h2, h3, h4, -, -, h7, -, h9⟩ := dk_sin_theta_subspace_sharp e f he hf hef
  exact ⟨wA e, wE e f, wQ f, wV e f, h1, h2, h3, h4, h7, h9⟩

/-- **Obstruction: the complement Rayleigh bound is necessary.** In `ℝ` with `A = id`, `E = 0`,
`Q = id`, `v = 1`, `μ = 1`, `λ = 0`, every other hypothesis holds, the Rayleigh bound fails,
and so does the conclusion (`1 ≤ 0`). -/
theorem dk_obstruction_rayleigh :
    ∃ (A E Q : ℝ →ₗ[ℝ] ℝ) (lam mu v : ℝ),
      (∀ x, Q (A x) = A (Q x)) ∧ (∀ x, ‖Q x‖ ≤ ‖x‖) ∧ A v + E v = mu • v ∧
      ¬ (∀ x, ⟪Q x, A (Q x)⟫_ℝ ≤ lam * ‖Q x‖ ^ 2) ∧
      ¬ ((mu - lam) * ‖Q v‖ ≤ ‖E v‖) := by
  refine ⟨LinearMap.id, 0, LinearMap.id, 0, 1, 1, fun _ => rfl, fun _ => le_rfl, by simp,
    ?_, by simp⟩
  intro h
  have := h 1
  norm_num at this

/-- **Weyl is attained:** `A = 3·id`, `E = −id` on `ℝ`, `λ_1 = 3`, `‖E‖ = 1`, `λ̃_1 = 2`. -/
theorem weyl_attained :
    ∃ (A E : ℝ →ₗ[ℝ] ℝ) (S W : Submodule ℝ ℝ),
      (∀ x ∈ S, (3 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ) ∧
      (∀ x ∈ W, ⟪x, (A + E) x⟫_ℝ ≤ (2 : ℝ) * ‖x‖ ^ 2) ∧
      Module.finrank ℝ ℝ < Module.finrank ℝ S + Module.finrank ℝ W ∧
      (∀ y, ‖E y‖ ≤ (1 : ℝ) * ‖y‖) ∧ (A + E) 1 = (2 : ℝ) • (1 : ℝ) ∧
      (3 : ℝ) - 1 = 2 := by
  refine ⟨(3 : ℝ) • LinearMap.id, -LinearMap.id, ⊤, ⊤, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro x _
    simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, le_refl]
  · intro x _
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.id_apply,
      inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  · simp
  · intro y; simp
  · simp; norm_num

/-- **Obstruction: the dimension count is necessary for Weyl.** With `dim S + dim W = n`
(`S = ℝ`, `W = 0`) every other hypothesis holds and `λ_r − ‖E‖ ≤ λ̃_r` fails. -/
theorem weyl_obstruction_dimension :
    ∃ (A E : ℝ →ₗ[ℝ] ℝ) (S W : Submodule ℝ ℝ) (lam_r lamt_r opE : ℝ),
      (∀ x ∈ S, lam_r * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ) ∧
      (∀ x ∈ W, ⟪x, (A + E) x⟫_ℝ ≤ lamt_r * ‖x‖ ^ 2) ∧
      (∀ y, ‖E y‖ ≤ opE * ‖y‖) ∧
      Module.finrank ℝ S + Module.finrank ℝ W = Module.finrank ℝ ℝ ∧
      ¬ (lam_r - opE ≤ lamt_r) := by
  refine ⟨LinearMap.id, 0, ⊤, ⊥, 1, -5, 0, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro x _
    rw [LinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
  · intro x hx
    rw [Submodule.mem_bot] at hx
    subst hx
    simp
  · intro y; simp
  · simp

/-- **Fixed-population deletion law, exact.** The two-branch lower bound on `cos 2θ` holds for
every population of unit deposits in every real inner-product space, and in `ℝ²` each branch is
attained with equality (disk branch: `N = 9, c = 3, g = 5`; capacity branch:
`N = 13, c = 5, g² = 137`). -/
theorem fixed_population_deletion_angle_exact :
    (∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n c : ℕ}
        (u : Fin n → F) (w : Fin c → F), (∀ i, ‖u i‖ = 1) → (∀ j, ‖w j‖ = 1) →
      ((c : ℝ) ≤ ‖∑ i, u i + ∑ j, w j‖ →
        Real.sqrt (‖∑ i, u i + ∑ j, w j‖ ^ 2 - (c : ℝ) ^ 2) * ‖∑ i, u i‖
          ≤ ⟪∑ i, u i + ∑ j, w j, ∑ i, u i⟫_ℝ) ∧
      ((c : ℝ) ^ 2 + (n : ℝ) ^ 2 < ‖∑ i, u i + ∑ j, w j‖ ^ 2 →
        (‖∑ i, u i + ∑ j, w j‖ ^ 2 + (n : ℝ) ^ 2 - (c : ℝ) ^ 2) * ‖∑ i, u i‖
          ≤ 2 * n * ⟪∑ i, u i + ∑ j, w j, ∑ i, u i⟫_ℝ)) ∧
    (∃ (u : Fin 6 → EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧ ‖∑ i, u i‖ ≠ 0 ∧
      Real.sqrt (‖∑ i, u i + ∑ j, w j‖ ^ 2 - (3 : ℝ) ^ 2) * ‖∑ i, u i‖ =
        ⟪∑ i, u i + ∑ j, w j, ∑ i, u i⟫_ℝ) ∧
    (∃ (u : Fin 8 → EuclideanSpace ℝ (Fin 2)) (w : Fin 5 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧ ‖∑ i, u i‖ ≠ 0 ∧
      (5 : ℝ) ^ 2 + (8 : ℝ) ^ 2 < ‖∑ i, u i + ∑ j, w j‖ ^ 2 ∧
      (‖∑ i, u i + ∑ j, w j‖ ^ 2 + (8 : ℝ) ^ 2 - (5 : ℝ) ^ 2) * ‖∑ i, u i‖ =
        2 * 8 * ⟪∑ i, u i + ∑ j, w j, ∑ i, u i⟫_ℝ) := by
  obtain ⟨e, f, he, hf, hef⟩ := euclid2_pair
  refine ⟨fun u w hu hw => fixed_population_deletion_angle_bound u w hu hw, ?_, ?_⟩
  · obtain ⟨hu, hw, -, hT, -, heq, -⟩ := disk_branch_attained e f he hf hef
    exact ⟨_, _, hu, hw, by rw [hT]; norm_num, heq⟩
  · obtain ⟨hu, hw, hcap, -, hT, -, heq⟩ := capacity_branch_attained e f he hf hef
    exact ⟨_, _, hu, hw, by rw [hT]; norm_num, hcap, heq⟩

/-- **Obstruction: the capacity hypothesis `g² > c² + n²` is necessary.** The disk-branch
population (`g = 5, c = 3, n = 6`, so `g² ≤ c² + n²`) violates the capacity inequality. -/
theorem deletion_capacity_obstruction :
    ∃ (u : Fin 6 → EuclideanSpace ℝ (Fin 2)) (w : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖w j‖ = 1) ∧
      ¬ ((3 : ℝ) ^ 2 + (6 : ℝ) ^ 2 < ‖∑ i, u i + ∑ j, w j‖ ^ 2) ∧
      ¬ ((‖∑ i, u i + ∑ j, w j‖ ^ 2 + (6 : ℝ) ^ 2 - (3 : ℝ) ^ 2) * ‖∑ i, u i‖
          ≤ 2 * 6 * ⟪∑ i, u i + ∑ j, w j, ∑ i, u i⟫_ℝ) := by
  obtain ⟨e, f, he, hf, hef⟩ := euclid2_pair
  obtain ⟨hu, hw, hG, -, -, -, hno⟩ := disk_branch_attained e f he hf hef
  exact ⟨_, _, hu, hw, by rw [hG]; norm_num, hno⟩

end Concrete

/-! ### Part B4 — exact ledger algebra -/

section Ledger

variable {M : Type*} [AddCommGroup M] {T : Type*}

/-- Pooled ledger `S(A) = Σ_{t ∈ A} Q_t` over any additive group of deposits. -/
def ledger (Q : T → M) (A : Finset T) : M := ∑ t ∈ A, Q t

/-- **Hot == Cold** (`DelSHA == 0`): subtracting the deleted deposits from the hot ledger gives
exactly the cold ledger recomputed from the survivors. -/
theorem ledger_hot_eq_cold [DecidableEq T] (Q : T → M) {A Del : Finset T} (h : Del ⊆ A) :
    ledger Q A - ledger Q Del = ledger Q (A \ Del) := by
  unfold ledger
  rw [← Finset.sum_sdiff h]
  abel

/-- **`k!` order invariance:** every enrollment order gives the same ledger. -/
theorem ledger_order_invariant {k : ℕ} (Q : Fin k → M) (σ : Equiv.Perm (Fin k)) :
    ∑ i, Q (σ i) = ∑ i, Q i :=
  Equiv.sum_comp σ Q

variable [Module ℝ M]

/-- **Exact deletion shift of the mean pool:** with `k` survivors (sum `SK`) and `m` deleted
(sum `SD`), `P̄_N − P̄_K = (m/N) (P̄_D − P̄_K)`, `N = k + m`. -/
theorem pool_deletion_shift_exact (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (SK SD : M) :
    ((k + m : ℝ)⁻¹ • (SK + SD)) - (k : ℝ)⁻¹ • SK =
      ((m : ℝ) / (k + m)) • ((m : ℝ)⁻¹ • SD - (k : ℝ)⁻¹ • SK) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hN : (k + m : ℝ) ≠ 0 := by positivity
  have h1 : (m : ℝ) / (k + m) * (m : ℝ)⁻¹ = (k + m : ℝ)⁻¹ := by field_simp
  have h2 : (m : ℝ) / (k + m) * (k : ℝ)⁻¹ = (k : ℝ)⁻¹ - (k + m : ℝ)⁻¹ := by
    field_simp; ring
  rw [smul_sub, smul_smul, smul_smul, h1, h2, sub_smul, smul_add]
  abel

/-- **Hot == Cold for the mean pool:** the survivor mean is recovered exactly from the running
full mean and the deleted mean. -/
theorem pool_hot_eq_cold (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (SK SD : M) :
    ((k + m : ℝ) / k) • ((k + m : ℝ)⁻¹ • (SK + SD)) - ((m : ℝ) / k) • ((m : ℝ)⁻¹ • SD) =
      (k : ℝ)⁻¹ • SK := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hN : (k + m : ℝ) ≠ 0 := by positivity
  have h1 : (k + m : ℝ) / k * (k + m : ℝ)⁻¹ = (k : ℝ)⁻¹ := by field_simp
  have h2 : (m : ℝ) / k * (m : ℝ)⁻¹ = (k : ℝ)⁻¹ := by field_simp
  rw [smul_smul, smul_smul, h1, h2, smul_add]
  abel

end Ledger

/-- The deletion shift has norm exactly `(m/N) ‖P̄_D − P̄_K‖`. -/
theorem pool_deletion_shift_norm {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (SK SD : M) :
    ‖((k + m : ℝ)⁻¹ • (SK + SD)) - (k : ℝ)⁻¹ • SK‖ =
      (m : ℝ) / (k + m) * ‖(m : ℝ)⁻¹ • SD - (k : ℝ)⁻¹ • SK‖ := by
  rw [pool_deletion_shift_exact k m hk hm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

end V7M09

#print axioms V7M09.dk_column
#print axioms V7M09.dk_sin_theta_subspace
#print axioms V7M09.dk_sin_theta_subspace_sharp
#print axioms V7M09.dk_full_flip_attained
#print axioms V7M09.dk_constant_optimal
#print axioms V7M09.dk_sharp_euclid2
#print axioms V7M09.dk_obstruction_rayleigh
#print axioms V7M09.weyl_rayleigh_shift
#print axioms V7M09.weyl_eigenvalue_lower_bound
#print axioms V7M09.weyl_attained
#print axioms V7M09.weyl_obstruction_dimension
#print axioms V7M09.deletion_weyl_gap
#print axioms V7M09.deletion_dk_sin_theta
#print axioms V7M09.deletion_angle_disk
#print axioms V7M09.deletion_angle_capacity
#print axioms V7M09.fixed_population_deletion_angle_bound
#print axioms V7M09.fixed_population_deletion_angle_exact
#print axioms V7M09.deletion_capacity_obstruction
#print axioms V7M09.ledger_hot_eq_cold
#print axioms V7M09.ledger_order_invariant
#print axioms V7M09.pool_deletion_shift_exact
#print axioms V7M09.pool_hot_eq_cold
#print axioms V7M09.pool_deletion_shift_norm
