import Mathlib

/-!
# V7-M07 — Wall W2: Basis-Free Inward-Quantized Grassmannian Projector Ledger

Stage-2 miner `V7-M07` (Claude). Self-contained: imports only Mathlib and re-uses no other
Jubilee module. Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

A tenant `t` contributes the rank-`r` subspace spanned by an orthonormal basis `U_t`
(`U_tᵀ U_t = 1`). The runtime stores the integer code `Q_t = inward(s · U_t U_tᵀ)` and pools
`S = Σ_t Q_t` in the exact abelian group `ℤ^{d×d}`.

## Catalogue
* Projector algebra (any commutative ring): `proj_basis_invariant` (`(U O)(U O)ᵀ = U Uᵀ` for
  every `O` with `O Oᵀ = 1`), `proj_symm`, `proj_idem`, `trace_proj_eq_rank`,
  `frobSq_eq_trace_mul_transpose`, `frobSq_proj_eq_rank` (exact `‖U Uᵀ‖_F² = r`).
* Inward quantizer: `inward_sq_le`, `inward_sq_eq_iff`, `inward_intCast`, `inward_of_bracket`.
* Code: `code_basis_invariant`, **`inward_quant_sensitivity_le_scale_sq_r`**
  (`‖Q(P)‖_F² ≤ s² r` for every real scale `s`), `inward_sensitivity_attained_iff_exact`
  (Upper == Lower: equality holds exactly when the code is lossless).
* Ledger: **`projector_basis_free_add_comm_group`** (per-tenant `O(r)` gauges, any enrolment
  order, revocation by subtraction in any `AddCommGroup`), `ledger_excise_one`,
  `ledger_hot_eq_cold`, `delSHA_zero`, `ledger_list_order_invariant`, `ledger_perm_invariant`,
  `order_count` (`k!` orders), `ledger_neighbor_sensitivity`.
* Round-to-nearest: `rne` (ties to even), `rne_near`, `rne_ties_to_even`, `nearest_int_eq`,
  **`rne_breaks_sensitivity_countermodel`** (every round-to-nearest quantizer, RNE included,
  gives `18 > 16 = s² r` on the Pythagorean projector at scale 4; inward gives `7 ≤ 16`).
* Pythagorean witnesses: **`rational_basis_integral_projector`** (for every Pythagorean triple
  `a² + b² = c²` the scale-`c²` inward code is the exact integer projector, idempotent up to
  scale, trace `c²`, attaining `‖Q‖_F² = (c²)² · 1`), `witness_pythagorean_3_4_5`,
  `witness_pythagorean_5_12_13`, `witness_rotation_invariance`, `witness_integer_ledger`.
* Obstructions: `rne_breaks_sensitivity_countermodel`, `obstruction_non_orthonormal_frame`
  (`Uᵀ U = 1` is necessary), `obstruction_inward_not_injective` (the code is lossy below the
  integrality scale: two different subspaces share one code).
-/

set_option autoImplicit false

noncomputable section

namespace V7M07

open Matrix Finset

/-! ## 1. Projector algebra over any commutative ring -/

section Projector

variable {d r : ℕ} {R : Type*} [CommRing R]

/-- Orthogonal projector `U Uᵀ` of a column basis `U`. -/
def proj (U : Matrix (Fin d) (Fin r) R) : Matrix (Fin d) (Fin d) R := U * Uᵀ

/-- Squared Frobenius norm `Σ_ij M_ij²`. -/
def frobSq {n : Type*} [Fintype n] {S : Type*} [CommRing S] (M : Matrix n n S) : S :=
  ∑ i, ∑ j, M i j * M i j

/-- `O(r)` basis invariance: any `O` with `O Oᵀ = 1` (rotations, sign flips, permutations)
leaves the projector unchanged. -/
theorem proj_basis_invariant (U : Matrix (Fin d) (Fin r) R) (O : Matrix (Fin r) (Fin r) R)
    (hO : O * Oᵀ = 1) : proj (U * O) = proj U := by
  unfold proj
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O, hO, Matrix.one_mul]

theorem proj_symm (U : Matrix (Fin d) (Fin r) R) : (proj U)ᵀ = proj U := by
  unfold proj
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem proj_idem (U : Matrix (Fin d) (Fin r) R) (hU : Uᵀ * U = 1) :
    proj U * proj U = proj U := by
  unfold proj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]

theorem trace_proj_eq_rank (U : Matrix (Fin d) (Fin r) R) (hU : Uᵀ * U = 1) :
    Matrix.trace (proj U) = r := by
  unfold proj
  rw [Matrix.trace_mul_comm, hU, Matrix.trace_one, Fintype.card_fin]

theorem frobSq_eq_trace_mul_transpose {n : Type*} [Fintype n] (M : Matrix n n R) :
    frobSq M = Matrix.trace (M * Mᵀ) := by
  simp [frobSq, Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply]

/-- Exact Frobenius sensitivity: `‖U Uᵀ‖_F² = r` for every orthonormal rank-`r` basis,
independently of `d` and of the basis (an equality, not a bound). -/
theorem frobSq_proj_eq_rank (U : Matrix (Fin d) (Fin r) R) (hU : Uᵀ * U = 1) :
    frobSq (proj U) = r := by
  rw [frobSq_eq_trace_mul_transpose, proj_symm U, proj_idem U hU, trace_proj_eq_rank U hU]

end Projector

/-! ## 2. Inward (toward-zero) quantization -/

section Inward

/-- Inward (toward-zero) integer quantizer. -/
def inward (x : ℝ) : ℤ := if x < 0 then -⌊-x⌋ else ⌊x⌋

theorem inward_sq_le (x : ℝ) :
    ((inward x : ℤ) : ℝ) ^ 2 ≤ x ^ 2 ∧ |((inward x : ℤ) : ℝ) - x| < 1 := by
  unfold inward
  split
  · rename_i hx
    have ha : (0 : ℝ) ≤ ⌊-x⌋ := by
      exact_mod_cast Int.floor_nonneg.mpr (by linarith : 0 ≤ -x)
    rw [Int.cast_neg, neg_sq, abs_lt]
    have hb := Int.floor_le (-x)
    have hc := Int.lt_floor_add_one (-x)
    exact ⟨by nlinarith, by constructor <;> linarith⟩
  · rename_i hx
    have ha : (0 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr (le_of_not_gt hx)
    rw [abs_lt]
    have hb := Int.floor_le x
    have hc := Int.lt_floor_add_one x
    exact ⟨by nlinarith, by constructor <;> linarith⟩

/-- The per-entry inward bound is tight exactly at the integers. -/
theorem inward_sq_eq_iff (x : ℝ) :
    ((inward x : ℤ) : ℝ) ^ 2 = x ^ 2 ↔ ((inward x : ℤ) : ℝ) = x := by
  constructor
  · intro h
    unfold inward at h ⊢
    split_ifs at h ⊢ with hx
    · have ha : (0 : ℝ) ≤ ⌊-x⌋ := by
        exact_mod_cast Int.floor_nonneg.mpr (by linarith : 0 ≤ -x)
      have hb := Int.floor_le (-x)
      push_cast at h ⊢
      apply le_antisymm <;> nlinarith
    · have ha : (0 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr (not_lt.mp hx)
      have hb := Int.floor_le x
      apply le_antisymm <;> nlinarith
  · intro h
    rw [h]

theorem inward_intCast (n : ℤ) : inward (n : ℝ) = n := by
  unfold inward
  split_ifs with h
  · rw [← Int.cast_neg, Int.floor_intCast, neg_neg]
  · exact Int.floor_intCast n

theorem inward_of_bracket {x : ℝ} {n : ℤ} (h0 : (0 : ℝ) ≤ n) (hlo : (n : ℝ) ≤ x)
    (hhi : x < n + 1) : inward x = n := by
  unfold inward
  split_ifs with h
  · exact absurd h (not_lt.mpr (h0.trans hlo))
  · exact Int.floor_eq_iff.mpr ⟨hlo, hhi⟩

end Inward

/-! ## 3. The integer projector code and its exact sensitivity -/

section Code

variable {d r : ℕ}

/-- Integer code `inward(s · U Uᵀ)` of a real basis at real scale `s`. -/
def code (s : ℝ) (U : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => inward (s * proj U i j)

/-- Squared Frobenius norm of an integer matrix, read in `ℝ`. -/
def energy {n : Type*} [Fintype n] (Q : Matrix n n ℤ) : ℝ :=
  ∑ i, ∑ j, ((Q i j : ℤ) : ℝ) ^ 2

theorem code_basis_invariant (s : ℝ) (U : Matrix (Fin d) (Fin r) ℝ)
    (O : Matrix (Fin r) (Fin r) ℝ) (hO : O * Oᵀ = 1) : code s (U * O) = code s U := by
  unfold code
  rw [proj_basis_invariant U O hO]

/-- **Wall-2 sensitivity ceiling.** For every orthonormal rank-`r` basis and every real scale
`s`, the inward code satisfies `‖Q(P)‖_F² ≤ s² · r`. -/
theorem inward_quant_sensitivity_le_scale_sq_r (s : ℝ) (U : Matrix (Fin d) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) : energy (code s U) ≤ s ^ 2 * r := by
  rw [← frobSq_proj_eq_rank U hU, energy, frobSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (inward_sq_le (s * proj U i j)).1
  simp only [code, Matrix.of_apply]
  exact h.trans (le_of_eq (by ring))

/-- **Upper == Lower.** The ceiling `s² r` is attained exactly when the code is lossless,
i.e. `Q = s · U Uᵀ` entrywise. Saturation is itself a losslessness certificate. -/
theorem inward_sensitivity_attained_iff_exact (s : ℝ) (U : Matrix (Fin d) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) :
    energy (code s U) = s ^ 2 * r ↔ ∀ i j, ((code s U i j : ℤ) : ℝ) = s * proj U i j := by
  have ht : s ^ 2 * (r : ℝ) = ∑ i, ∑ j, (s * proj U i j) ^ 2 := by
    rw [← frobSq_proj_eq_rank U hU, frobSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hp : ∀ i j, ((code s U i j : ℤ) : ℝ) ^ 2 ≤ (s * proj U i j) ^ 2 := fun i j => by
    simpa only [code, Matrix.of_apply] using (inward_sq_le (s * proj U i j)).1
  have hrow : ∀ i, (∑ j, ((code s U i j : ℤ) : ℝ) ^ 2 = ∑ j, (s * proj U i j) ^ 2) ↔
      ∀ j, ((code s U i j : ℤ) : ℝ) ^ 2 = (s * proj U i j) ^ 2 := fun i => by
    rw [Finset.sum_eq_sum_iff_of_le (fun j _ => hp i j)]
    simp
  rw [ht, energy, Finset.sum_eq_sum_iff_of_le (fun i _ => Finset.sum_le_sum fun j _ => hp i j)]
  constructor
  · intro h i j
    have h1 := (hrow i).1 (h i (Finset.mem_univ _)) j
    simp only [code, Matrix.of_apply] at h1 ⊢
    exact (inward_sq_eq_iff _).1 h1
  · intro h i _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h i j]

end Code

/-! ## 4. The pooled ledger: AddCommGroup, `k!` order invariance, Hot == Cold -/

section Ledger

/-- **Basis-free AddCommGroup ledger.** Let every tenant `t` be enrolled with an arbitrary
`O(r)` gauge `O t`, in an arbitrary interleaved order `live` that is a permutation of
`keep ++ del`, and let `enc` be any encoder of projectors into an abelian group (for example the
integer inward code). Subtracting the deleted tenants, re-encoded in their reference gauge,
leaves exactly the cold rebuild over the kept tenants. -/
theorem projector_basis_free_add_comm_group {d r : ℕ} {G : Type*} [AddCommGroup G] {ι : Type*}
    (enc : Matrix (Fin d) (Fin d) ℝ → G) (U : ι → Matrix (Fin d) (Fin r) ℝ)
    (O : ι → Matrix (Fin r) (Fin r) ℝ) (hO : ∀ t, O t * (O t)ᵀ = 1)
    (live keep del : List ι) (hp : live.Perm (keep ++ del)) :
    (live.map fun t => enc (proj (U t * O t))).sum - (del.map fun t => enc (proj (U t))).sum =
      (keep.map fun t => enc (proj (U t))).sum := by
  have e : (fun t => enc (proj (U t * O t))) = fun t => enc (proj (U t)) :=
    funext fun t => by rw [proj_basis_invariant (U t) (O t) (hO t)]
  rw [e, (hp.map _).sum_eq, List.map_append, List.sum_append, add_sub_cancel_right]

variable {G : Type*} [AddCommGroup G] {ι : Type*}

/-- Pooled ledger `S(A) = Σ_{t ∈ A} Q_t`. -/
def ledger (Q : ι → G) (A : Finset ι) : G := ∑ t ∈ A, Q t

theorem ledger_excise_one [DecidableEq ι] (Q : ι → G) {A : Finset ι} {t : ι} (ht : t ∈ A) :
    ledger Q A - Q t = ledger Q (A.erase t) := by
  unfold ledger
  rw [← Finset.add_sum_erase A Q ht]
  abel

/-- Hot == Cold: subtracting any enrolled subset equals the cold rebuild without it. -/
theorem ledger_hot_eq_cold [DecidableEq ι] (Q : ι → G) {A Del : Finset ι} (h : Del ⊆ A) :
    ledger Q A - ledger Q Del = ledger Q (A \ Del) := by
  unfold ledger
  rw [← Finset.sum_sdiff h]
  abel

/-- `DelSHA == 0`: hot-minus-deleted and the cold rebuild differ by exactly zero, so any
canonical serialization (and its SHA-256) agrees. -/
theorem delSHA_zero [DecidableEq ι] (Q : ι → G) {A Del : Finset ι} (h : Del ⊆ A) :
    ledger Q A - ledger Q Del - ledger Q (A \ Del) = 0 := by
  rw [ledger_hot_eq_cold Q h, sub_self]

theorem ledger_list_order_invariant (Q : ι → G) {l₁ l₂ : List ι} (h : l₁.Perm l₂) :
    (l₁.map Q).sum = (l₂.map Q).sum :=
  (h.map Q).sum_eq

/-- Every one of the `k!` enrolment orders yields the same ledger. -/
theorem ledger_perm_invariant {k : ℕ} (Q : Fin k → G) (σ : Equiv.Perm (Fin k)) :
    ∑ i, Q (σ i) = ∑ i, Q i :=
  Equiv.sum_comp σ Q

/-- There are exactly `k!` enrolment orders. -/
theorem order_count (k : ℕ) : Fintype.card (Equiv.Perm (Fin k)) = k.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Neighbouring ledgers (one tenant added or removed) differ by a single code, whose energy
is at most `s² r`: the exact add/remove-one sensitivity of the pooled integer ledger. -/
theorem ledger_neighbor_sensitivity {d r : ℕ} {τ : Type*} [DecidableEq τ] (s : ℝ)
    (U : τ → Matrix (Fin d) (Fin r) ℝ) (hU : ∀ t, (U t)ᵀ * U t = 1) {A : Finset τ} {t : τ}
    (ht : t ∈ A) :
    energy (ledger (fun u => code s (U u)) A - ledger (fun u => code s (U u)) (A.erase t)) ≤
      s ^ 2 * r := by
  rw [← ledger_excise_one (fun u => code s (U u)) ht, sub_sub_cancel]
  exact inward_quant_sensitivity_le_scale_sq_r s (U t) (hU t)

end Ledger

/-! ## 5. Round-to-nearest breaks the ceiling -/

section Nearest

/-- Round half to even (IEEE-754 `roundTiesToEven`), as `numpy.rint` does. -/
def rne (x : ℝ) : ℤ :=
  if x - ⌊x⌋ < 1 / 2 then ⌊x⌋
  else if 1 / 2 < x - ⌊x⌋ then ⌊x⌋ + 1
  else if Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1

theorem rne_near (x : ℝ) : |((rne x : ℤ) : ℝ) - x| ≤ 1 / 2 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  unfold rne
  split_ifs with ha hb hc <;> (try push_cast) <;> rw [abs_le] <;> constructor <;> linarith

theorem rne_ties_to_even : rne (1 / 2) = 0 ∧ rne (3 / 2) = 2 ∧ rne (5 / 2) = 2 := by
  have f1 : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have f3 : ⌊(3 / 2 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have f5 : ⌊(5 / 2 : ℝ)⌋ = 2 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [rne, f1]; norm_num
  · rw [rne, f3]; norm_num [Int.not_even_one]
  · rw [rne, f5]; norm_num

/-- Any integer within `1/2` of a point strictly inside `(n - 1/2, n + 1/2)` is `n`. -/
theorem nearest_int_eq {q n : ℤ} {x : ℝ} (h : |(q : ℝ) - x| ≤ 1 / 2)
    (hlo : (n : ℝ) - 1 / 2 < x) (hhi : x < n + 1 / 2) : q = n := by
  rw [abs_le] at h
  have a : ((n - 1 : ℤ) : ℝ) < q := by push_cast; linarith [h.1]
  have b : (q : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith [h.2]
  have a' : n - 1 < q := by exact_mod_cast a
  have b' : q < n + 1 := by exact_mod_cast b
  omega

/-- The Pythagorean rank-1 basis `u = (3/5, 4/5)`. -/
def tilted : Matrix (Fin 2) (Fin 1) ℝ := !![3 / 5; 4 / 5]

theorem tilted_orthonormal : tiltedᵀ * tilted = 1 := by
  ext i j
  fin_cases i; fin_cases j
  norm_num [tilted, Matrix.mul_apply, Fin.sum_univ_two]

theorem proj_tilted_apply :
    proj tilted 0 0 = 9 / 25 ∧ proj tilted 0 1 = 12 / 25 ∧ proj tilted 1 0 = 12 / 25 ∧
      proj tilted 1 1 = 16 / 25 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [proj, tilted, Matrix.mul_apply, Fin.sum_univ_one]

theorem code4_tilted : code 4 tilted = !![1, 1; 1, 2] := by
  obtain ⟨p00, p01, p10, p11⟩ := proj_tilted_apply
  ext i j
  fin_cases i <;> fin_cases j
  · show inward (4 * proj tilted 0 0) = 1
    rw [p00]; exact inward_of_bracket (by norm_num) (by norm_num) (by norm_num)
  · show inward (4 * proj tilted 0 1) = 1
    rw [p01]; exact inward_of_bracket (by norm_num) (by norm_num) (by norm_num)
  · show inward (4 * proj tilted 1 0) = 1
    rw [p10]; exact inward_of_bracket (by norm_num) (by norm_num) (by norm_num)
  · show inward (4 * proj tilted 1 1) = 2
    rw [p11]; exact inward_of_bracket (by norm_num) (by norm_num) (by norm_num)

/-- **Countermodel (necessity of inward rounding).** For the orthonormal Pythagorean basis
`u = (3/5, 4/5)` at scale `s = 4` (so `s² r = 16`), EVERY round-to-nearest quantizer `q`
(`|q x − x| ≤ 1/2`), in particular IEEE round-half-to-even, produces the code `[[1,2],[2,3]]`
with `‖q(sP)‖_F² = 18 > 16`, while the inward code `[[1,1],[1,2]]` has energy `7 ≤ 16`. -/
theorem rne_breaks_sensitivity_countermodel :
    tiltedᵀ * tilted = 1 ∧
      (∀ q : ℝ → ℤ, (∀ x, |((q x : ℤ) : ℝ) - x| ≤ 1 / 2) →
        energy (Matrix.of fun i j => q (4 * proj tilted i j)) = 18) ∧
      energy (Matrix.of fun i j => rne (4 * proj tilted i j)) = 18 ∧
      energy (code 4 tilted) = 7 ∧
      energy (code 4 tilted) ≤ (4 : ℝ) ^ 2 * (1 : ℕ) ∧
      (4 : ℝ) ^ 2 * (1 : ℕ) < 18 := by
  obtain ⟨p00, p01, p10, p11⟩ := proj_tilted_apply
  have hnear : ∀ q : ℝ → ℤ, (∀ x, |((q x : ℤ) : ℝ) - x| ≤ 1 / 2) →
      energy (Matrix.of fun i j => q (4 * proj tilted i j)) = 18 := by
    intro q hq
    have e00 : q (4 * proj tilted 0 0) = 1 :=
      nearest_int_eq (hq _) (by rw [p00]; norm_num) (by rw [p00]; norm_num)
    have e01 : q (4 * proj tilted 0 1) = 2 :=
      nearest_int_eq (hq _) (by rw [p01]; norm_num) (by rw [p01]; norm_num)
    have e10 : q (4 * proj tilted 1 0) = 2 :=
      nearest_int_eq (hq _) (by rw [p10]; norm_num) (by rw [p10]; norm_num)
    have e11 : q (4 * proj tilted 1 1) = 3 :=
      nearest_int_eq (hq _) (by rw [p11]; norm_num) (by rw [p11]; norm_num)
    simp only [energy, Fin.sum_univ_two, Matrix.of_apply, e00, e01, e10, e11]
    norm_num
  refine ⟨tilted_orthonormal, hnear, hnear rne rne_near, ?_, ?_, by norm_num⟩
  · rw [code4_tilted]
    norm_num [energy, Fin.sum_univ_two]
  · exact inward_quant_sensitivity_le_scale_sq_r 4 tilted tilted_orthonormal

end Nearest

/-! ## 6. Pythagorean-rational exact projector witnesses -/

section Pythagorean

/-- The rational unit basis `(a/c, b/c)` of a Pythagorean triple. -/
def pyth (a b c : ℤ) : Matrix (Fin 2) (Fin 1) ℝ := !![(a : ℝ) / c; (b : ℝ) / c]

/-- The integer matrix `c² · u uᵀ = [[a², ab], [ab, b²]]`. -/
def pythCode (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a * a, a * b; a * b, b * b]

theorem proj_pyth_scaled (a b c : ℤ) (hc : c ≠ 0) (i j : Fin 2) :
    (c : ℝ) ^ 2 * proj (pyth a b c) i j = ((pythCode a b i j : ℤ) : ℝ) := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  fin_cases i <;> fin_cases j <;>
    simp [proj, pyth, pythCode, Matrix.mul_apply] <;> field_simp

/-- **Exact rational projector witnesses.** For every Pythagorean triple `a² + b² = c²`
(`c ≠ 0`), `u = (a/c, b/c)` is orthonormal and its scale-`c²` inward code is EXACTLY the
integer projector `[[a², ab], [ab, b²]]`: symmetric, idempotent up to scale, trace `c²`, and it
attains the sensitivity ceiling `‖Q‖_F² = (c²)² · 1`. -/
theorem rational_basis_integral_projector (a b c : ℤ) (hc : c ≠ 0) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    (pyth a b c)ᵀ * pyth a b c = 1 ∧
      code ((c : ℝ) ^ 2) (pyth a b c) = pythCode a b ∧
      pythCode a b * pythCode a b = c ^ 2 • pythCode a b ∧
      (pythCode a b)ᵀ = pythCode a b ∧
      Matrix.trace (pythCode a b) = c ^ 2 ∧
      energy (code ((c : ℝ) ^ 2) (pyth a b c)) = ((c : ℝ) ^ 2) ^ 2 * (1 : ℕ) := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (c : ℝ) ^ 2 := by exact_mod_cast h
  have hcode : code ((c : ℝ) ^ 2) (pyth a b c) = pythCode a b := by
    ext i j
    simp only [code, Matrix.of_apply]
    rw [proj_pyth_scaled a b c hc i j, inward_intCast]
  refine ⟨?_, hcode, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [pyth, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    linear_combination hR
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pythCode, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (a * a) * h
    · linear_combination (a * b) * h
    · linear_combination (a * b) * h
    · linear_combination (b * b) * h
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [pythCode, Matrix.trace, Fin.sum_univ_two]
    linear_combination h
  · rw [hcode]
    simp [energy, pythCode, Fin.sum_univ_two]
    linear_combination ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2) * hR

/-- Witness 1: the `(3,4,5)` basis at scale 25 is the exact code `[[9,12],[12,16]]`,
attaining `‖Q‖_F² = 625 = 25² · 1`. -/
theorem witness_pythagorean_3_4_5 :
    (pyth 3 4 5)ᵀ * pyth 3 4 5 = 1 ∧
      code 25 (pyth 3 4 5) = !![9, 12; 12, 16] ∧
      energy (code 25 (pyth 3 4 5)) = (25 : ℝ) ^ 2 * (1 : ℕ) := by
  obtain ⟨h1, h2, -, -, -, h6⟩ :=
    rational_basis_integral_projector 3 4 5 (by norm_num) (by norm_num)
  have hs : ((5 : ℤ) : ℝ) ^ 2 = 25 := by norm_num
  rw [hs] at h2 h6
  refine ⟨h1, h2.trans ?_, h6⟩
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Witness 2: the `(5,12,13)` basis at scale 169 is the exact code `[[25,60],[60,144]]`,
attaining `‖Q‖_F² = 169² · 1`. -/
theorem witness_pythagorean_5_12_13 :
    (pyth 5 12 13)ᵀ * pyth 5 12 13 = 1 ∧
      code 169 (pyth 5 12 13) = !![25, 60; 60, 144] ∧
      energy (code 169 (pyth 5 12 13)) = (169 : ℝ) ^ 2 * (1 : ℕ) := by
  obtain ⟨h1, h2, -, -, -, h6⟩ :=
    rational_basis_integral_projector 5 12 13 (by norm_num) (by norm_num)
  have hs : ((13 : ℤ) : ℝ) ^ 2 = 169 := by norm_num
  rw [hs] at h2 h6
  refine ⟨h1, h2.trans ?_, h6⟩
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- A rank-2 basis of `ℝ³` and the Pythagorean rotation `[[3/5, −4/5], [4/5, 3/5]]`. -/
def U3 : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
def Rot : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]

/-- Witness 3: a genuine basis change (`U3 · Rot ≠ U3`) leaves the projector and its integer
code unchanged, and the rotated code obeys the rank-2 ceiling `7² · 2`. -/
theorem witness_rotation_invariance :
    Rot * Rotᵀ = 1 ∧ U3 * Rot ≠ U3 ∧ proj (U3 * Rot) = proj U3 ∧
      code 7 (U3 * Rot) = code 7 U3 ∧ U3ᵀ * U3 = 1 ∧ frobSq (proj U3) = 2 ∧
      energy (code 7 (U3 * Rot)) ≤ (7 : ℝ) ^ 2 * (2 : ℕ) := by
  have hR : Rot * Rotᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Rot, Matrix.mul_apply, Fin.sum_univ_two]
  have hU : U3ᵀ * U3 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U3, Matrix.mul_apply, Fin.sum_univ_three]
  have hc : code 7 (U3 * Rot) = code 7 U3 := code_basis_invariant 7 U3 Rot hR
  refine ⟨hR, ?_, proj_basis_invariant U3 Rot hR, hc, hU, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num [U3, Rot, Matrix.mul_apply, Fin.sum_univ_two] at this
  · rw [frobSq_proj_eq_rank U3 hU]; norm_num
  · rw [hc]
    exact inward_quant_sensitivity_le_scale_sq_r 7 U3 hU

/-- Scale-25 integer codes of `(3,4)/5`, `(4,−3)/5` and `(5,0)/5`. -/
def Qa : Matrix (Fin 2) (Fin 2) ℤ := !![9, 12; 12, 16]
def Qb : Matrix (Fin 2) (Fin 2) ℤ := !![16, -12; -12, 9]
def Qc : Matrix (Fin 2) (Fin 2) ℤ := !![25, 0; 0, 0]
def Qbank : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![Qa, Qb, Qc]

/-- Witness 4: an exact integer ledger. The two complementary tenants pool to `25 · I`;
excising any tenant or subset equals the cold rebuild; all `3! = 6` orders agree. -/
theorem witness_integer_ledger :
    Qa = pythCode 3 4 ∧ Qb = pythCode 4 (-3) ∧ Qc = pythCode 5 0 ∧
      ledger Qbank {0, 1} = (25 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      ledger Qbank Finset.univ = !![50, 0; 0, 25] ∧
      ledger Qbank Finset.univ - Qbank 2 = ledger Qbank {0, 1} ∧
      ledger Qbank Finset.univ - ledger Qbank {0, 2} = ledger Qbank {1} ∧
      Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧
      ∀ σ : Equiv.Perm (Fin 3), ∑ i, Qbank (σ i) = ∑ i, Qbank i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun σ => ledger_perm_invariant Qbank σ⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · unfold ledger
    rw [Finset.sum_pair (by decide)]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [ledger_excise_one Qbank (Finset.mem_univ 2)]; rfl
  · rw [ledger_hot_eq_cold Qbank (Finset.subset_univ _)]; rfl
  · rw [order_count]; rfl

end Pythagorean

/-! ## 7. Obstructions -/

section Obstructions

/-- A non-orthonormal frame (`‖u‖ = 2`). -/
def U2 : Matrix (Fin 2) (Fin 1) ℝ := !![2; 0]

/-- **Obstruction (necessity of `Uᵀ U = 1`).** Without orthonormality the ceiling fails:
the frame `(2, 0)` at scale 1 has `‖Q‖_F² = 16 > 1 = s² r`. -/
theorem obstruction_non_orthonormal_frame :
    U2ᵀ * U2 ≠ 1 ∧ energy (code 1 U2) = 16 ∧ (1 : ℝ) ^ 2 * (1 : ℕ) < 16 := by
  have p00 : proj U2 0 0 = 4 := by norm_num [proj, U2, Matrix.mul_apply, Fin.sum_univ_one]
  have p01 : proj U2 0 1 = 0 := by norm_num [proj, U2, Matrix.mul_apply, Fin.sum_univ_one]
  have p10 : proj U2 1 0 = 0 := by norm_num [proj, U2, Matrix.mul_apply, Fin.sum_univ_one]
  have p11 : proj U2 1 1 = 0 := by norm_num [proj, U2, Matrix.mul_apply, Fin.sum_univ_one]
  have c00 : code 1 U2 0 0 = 4 := by
    simp only [code, Matrix.of_apply]; rw [p00, one_mul]
    exact inward_of_bracket (by norm_num) (by norm_num) (by norm_num)
  have c01 : code 1 U2 0 1 = 0 := by
    simp only [code, Matrix.of_apply]; rw [p01, mul_zero]
    exact inward_of_bracket (by norm_num) (by norm_num) (by norm_num)
  have c10 : code 1 U2 1 0 = 0 := by
    simp only [code, Matrix.of_apply]; rw [p10, mul_zero]
    exact inward_of_bracket (by norm_num) (by norm_num) (by norm_num)
  have c11 : code 1 U2 1 1 = 0 := by
    simp only [code, Matrix.of_apply]; rw [p11, mul_zero]
    exact inward_of_bracket (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, by norm_num⟩
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num [U2, Matrix.mul_apply, Fin.sum_univ_two] at this
  · simp only [energy, Fin.sum_univ_two, c00, c01, c10, c11]
    norm_num

/-- A second Pythagorean basis `(20/29, 21/29)`. -/
def other : Matrix (Fin 2) (Fin 1) ℝ := !![20 / 29; 21 / 29]

/-- **Obstruction (honest scope boundary).** Below the integrality scale the inward code is
lossy: two different orthonormal subspaces share the same scale-4 code, so no decoder can
recover both projectors from the ledger. -/
theorem obstruction_inward_not_injective :
    otherᵀ * other = 1 ∧ proj tilted ≠ proj other ∧ code 4 tilted = code 4 other ∧
      ¬ ∃ D : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℝ,
        D (code 4 tilted) = proj tilted ∧ D (code 4 other) = proj other := by
  have q00 : proj other 0 0 = 400 / 841 := by
    norm_num [proj, other, Matrix.mul_apply, Fin.sum_univ_one]
  have q01 : proj other 0 1 = 420 / 841 := by
    norm_num [proj, other, Matrix.mul_apply, Fin.sum_univ_one]
  have q10 : proj other 1 0 = 420 / 841 := by
    norm_num [proj, other, Matrix.mul_apply, Fin.sum_univ_one]
  have q11 : proj other 1 1 = 441 / 841 := by
    norm_num [proj, other, Matrix.mul_apply, Fin.sum_univ_one]
  have hco : code 4 other = !![1, 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j
    · show inward (4 * proj other 0 0) = 1
      rw [q00]; exact inward_of_bracket (by norm_num) (by norm_num) (by norm_num)
    · show inward (4 * proj other 0 1) = 1
      rw [q01]; exact inward_of_bracket (by norm_num) (by norm_num) (by norm_num)
    · show inward (4 * proj other 1 0) = 1
      rw [q10]; exact inward_of_bracket (by norm_num) (by norm_num) (by norm_num)
    · show inward (4 * proj other 1 1) = 2
      rw [q11]; exact inward_of_bracket (by norm_num) (by norm_num) (by norm_num)
  have heq : code 4 tilted = code 4 other := code4_tilted.trans hco.symm
  have hne : proj tilted ≠ proj other := by
    intro h
    have := congrFun (congrFun h 0) 0
    rw [proj_tilted_apply.1, q00] at this
    norm_num at this
  refine ⟨?_, hne, heq, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    norm_num [other, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨D, ht, ho⟩
    rw [heq, ho] at ht
    exact hne ht.symm

end Obstructions

end V7M07

end

#print axioms V7M07.proj_basis_invariant
#print axioms V7M07.frobSq_proj_eq_rank
#print axioms V7M07.inward_quant_sensitivity_le_scale_sq_r
#print axioms V7M07.inward_sensitivity_attained_iff_exact
#print axioms V7M07.projector_basis_free_add_comm_group
#print axioms V7M07.ledger_hot_eq_cold
#print axioms V7M07.delSHA_zero
#print axioms V7M07.ledger_perm_invariant
#print axioms V7M07.order_count
#print axioms V7M07.ledger_neighbor_sensitivity
#print axioms V7M07.rne_near
#print axioms V7M07.rne_ties_to_even
#print axioms V7M07.rne_breaks_sensitivity_countermodel
#print axioms V7M07.rational_basis_integral_projector
#print axioms V7M07.witness_pythagorean_3_4_5
#print axioms V7M07.witness_pythagorean_5_12_13
#print axioms V7M07.witness_rotation_invariance
#print axioms V7M07.witness_integer_ledger
#print axioms V7M07.obstruction_non_orthonormal_frame
#print axioms V7M07.obstruction_inward_not_injective
