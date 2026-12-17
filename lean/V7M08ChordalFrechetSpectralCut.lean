import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Orthogonal projector consensus in a real Grassmannian

A tenant list may contain repeated planes. Its cost is the sum of half squared
Frobenius distances. Coordinates at the spectral boundary are free precisely
inside the tied block. Indices are zero-based, so an interior rank r separates
indices r - 1 and r. All spectral values use sum units.
-/

set_option autoImplicit false
noncomputable section
namespace V7M08

open Matrix Finset

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
variable {d r : ℕ} {P Q S : Mat d}

/-- Trace gives the rank for these matrices, as proved below. -/
structure Plane (r : ℕ) (P : Mat d) : Prop where
  symm : Pᵀ = P
  idem : P * P = P
  tr : P.trace = (r : ℝ)

theorem trace_eq_rank (hs : Pᵀ = P) (hi : P * P = P) :
    P.trace = (P.rank : ℝ) := by
  classical
  have h : P.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hs
  have he := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [RCLike.ofReal_real_eq_id, Function.id_comp] at he
  have hd : diagonal h.eigenvalues * diagonal h.eigenvalues = diagonal h.eigenvalues := by
    rw [← he, ← map_mul, hi]
  rw [Matrix.diagonal_mul_diagonal] at hd
  rw [h.trace_eq_sum_eigenvalues, h.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx := congrArg (fun X : Mat d => X i i) hd
  simp only [diagonal_apply_eq] at hx
  change h.eigenvalues i = if h.eigenvalues i ≠ 0 then 1 else 0
  split
  · rename_i hn
    exact mul_left_cancel₀ hn (hx.trans (mul_one _).symm)
  · rename_i hz
    exact not_ne_iff.mp hz

theorem plane_iff_rank : Plane r P ↔ Pᵀ = P ∧ P * P = P ∧ P.rank = r := by
  constructor
  · intro h
    refine ⟨h.symm, h.idem, ?_⟩
    exact_mod_cast (trace_eq_rank h.symm h.idem).symm.trans h.tr
  · rintro ⟨hs, hi, hr⟩
    exact ⟨hs, hi, by rw [trace_eq_rank hs hi, hr]⟩

/-- Squared extrinsic chordal distance, also defined on ambient matrices. -/
def chord (P Q : Mat d) : ℝ := (∑ i, ∑ j, (P i j - Q i j)^2) / 2

def cost (L : List (Mat d)) (P : Mat d) : ℝ := (L.map fun A => chord A P).sum

def score (L : List (Mat d)) (P : Mat d) : ℝ := (L.map fun A => (A * P).trace).sum

def Minimizer (L : List (Mat d)) (r : ℕ) (P : Mat d) : Prop :=
  Plane r P ∧ ∀ Q, Plane r Q → cost L P ≤ cost L Q

def Maximizer (L : List (Mat d)) (r : ℕ) (P : Mat d) : Prop :=
  Plane r P ∧ ∀ Q, Plane r Q → score L Q ≤ score L P

theorem chord_nonneg (P Q : Mat d) : 0 ≤ chord P Q :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

theorem chord_zero_iff : chord P Q = 0 ↔ P = Q := by
  unfold chord
  rw [div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0)]
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)).mp h i (mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      sq_nonneg _)).mp hi j (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · rintro rfl
    simp

theorem chord_trace (hp : Plane r P) (hq : Plane r Q) :
    chord P Q = (r : ℝ) - (P * Q).trace := by
  have he : (∑ i, ∑ j, (P i j - Q i j)^2) = ((P - Q) * (P - Q)ᵀ).trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]
  rw [chord, he, transpose_sub, hp.symm, hq.symm, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, hp.idem, hq.idem, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, hp.tr, hq.tr, Matrix.trace_mul_comm Q P]
  ring

variable {L K : List (Mat d)}

theorem pool_symmetric (h : ∀ A ∈ L, Plane r A) : L.sumᵀ = L.sum := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.sum_cons, transpose_add, (h A (by simp)).symm, ih (fun B hb => h B (by simp [hb]))]

theorem score_pool (L : List (Mat d)) (P : Mat d) : score L P = (L.sum * P).trace := by
  induction L with
  | nil => simp [score]
  | cons A L ih =>
    simp only [score, List.map_cons, List.sum_cons, Matrix.add_mul, Matrix.trace_add] at *
    rw [ih]

theorem cost_score (h : ∀ A ∈ L, Plane r A) (hp : Plane r P) :
    cost L P = (L.length : ℝ) * r - score L P := by
  induction L with
  | nil => simp [cost, score]
  | cons A L ih =>
    have hL := ih fun B hb => h B (by simp [hb])
    simp only [cost, score, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at hL ⊢
    rw [chord_trace (h A (by simp)) hp, hL]
    ring

theorem maximizer_iff_minimizer (h : ∀ A ∈ L, Plane r A) :
    Maximizer L r P ↔ Minimizer L r P := by
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨hp, fun Q hq => ?_⟩
    rw [cost_score h hp, cost_score h hq]
    exact sub_le_sub_left (hm Q hq) _
  · rintro ⟨hp, hm⟩
    refine ⟨hp, fun Q hq => ?_⟩
    have hh := hm Q hq
    rw [cost_score h hp, cost_score h hq] at hh
    linarith

theorem order_invariant (p : L.Perm K) (P : Mat d) :
    L.sum = K.sum ∧ cost L P = cost K P ∧ score L P = score K P :=
  ⟨p.sum_eq, (p.map _).sum_eq, (p.map _).sum_eq⟩

theorem excision_minimizer {D : List (Mat d)} (p : L.Perm (K ++ D))
    (h : ∀ A ∈ K, Plane r A) :
    Minimizer K r P ↔ Plane r P ∧
      ∀ Q, Plane r Q → ((L.sum - D.sum) * Q).trace ≤ ((L.sum - D.sum) * P).trace := by
  rw [← maximizer_iff_minimizer h, p.sum_eq, List.sum_append, add_sub_cancel_right]
  simp only [Maximizer, score_pool]

/-- Spectral data include the entire diagonalization. No optimality assumption. -/
structure Cut (S : Mat d) (r : ℕ) where
  pos : 0 < r
  lt : r < d
  U : Mat d
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1
  lam : Fin d → ℝ
  sorted : Antitone lam
  diagEq : Uᵀ * S * U = diagonal lam

/-- Reindex the columns too. Mathlib orders eigenvalues₀ on a cardinal index. -/
theorem cut_exists (hs : Sᵀ = S) (hr : 0 < r) (hd : r < d) : Nonempty (Cut S r) := by
  have h : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hs
  let V : Mat d := h.eigenvectorUnitary
  let f := Fin.castOrderIso (Fintype.card_fin d).symm
  let g : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e := f.toEquiv.trans g
  let U := V.submatrix (Equiv.refl (Fin d)) e
  have hv : Vᵀ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hu : Uᵀ * U = 1 := by
    unfold U
    rw [transpose_submatrix, submatrix_mul_equiv, hv, submatrix_one_equiv]
  refine ⟨⟨hr, hd, U, hu, mul_eq_one_comm.mp hu, h.eigenvalues ∘ e, ?_, ?_⟩⟩
  · have he : h.eigenvalues ∘ e = h.eigenvalues₀ ∘ f := by
      funext i
      change h.eigenvalues₀ (g.symm (g (f i))) = _
      rw [g.symm_apply_apply]
      rfl
    rw [he]
    exact h.eigenvalues₀_antitone.comp_monotone f.monotone
  · have hvd : Vᵀ * S * V = diagonal h.eigenvalues := by
      simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
        using h.conjStarAlgAut_star_eigenvectorUnitary
    unfold U
    rw [transpose_submatrix]
    change Vᵀ.submatrix e (Equiv.refl _) *
        S.submatrix (Equiv.refl _) (Equiv.refl _) * V.submatrix (Equiv.refl _) e = _
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hvd, submatrix_diagonal_equiv]

/-- A projector's diagonal entry is its squared row length. -/
theorem row_energy (hs : Pᵀ = P) (hi : P * P = P) (i : Fin d) :
    ∑ j, (P i j)^2 = P i i := by
  calc
    _ = (P * Pᵀ) i i := by simp [Matrix.mul_apply, pow_two]
    _ = _ := by rw [hs, hi]

theorem occupancy (hp : Plane r P) (i : Fin d) : 0 ≤ P i i ∧ P i i ≤ 1 := by
  have h : (P i i)^2 ≤ P i i := by
    conv_rhs => rw [← row_energy hp.symm hp.idem i]
    exact single_le_sum (f := fun j => (P i j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  constructor <;> nlinarith [sq_nonneg (P i i), sq_nonneg (P i i - 1)]

theorem row_zero (hs : Pᵀ = P) (hi : P * P = P) {i : Fin d} (h : P i i = 0) :
    ∀ j, P i j = 0 := by
  have hz := (row_energy hs hi i).trans h
  intro j
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp hz j (mem_univ _))

theorem row_one (hp : Plane r P) {i : Fin d} (h : P i i = 1) :
    ∀ j, P i j = (1 : Mat d) i j := by
  have hs : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hp.symm]
  have hi : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp.idem,
      sub_self, sub_zero]
  intro j
  exact (sub_eq_zero.mp (row_zero hs hi (i := i) (by simp [h]) j)).symm

def mask (T : Finset (Fin d)) (i : Fin d) : ℝ := if i ∈ T then 1 else 0

theorem mask_sum (T : Finset (Fin d)) (v : Fin d → ℝ) :
    ∑ i, v i * mask T i = ∑ i ∈ T, v i := by
  simp only [mask, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, univ_inter]

theorem mask_plane (T : Finset (Fin d)) : Plane T.card (diagonal (mask T)) := by
  refine ⟨diagonal_transpose _, ?_, ?_⟩
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i ∈ T <;> simp [mask, hi]
  · rw [trace_diagonal]
    simpa using mask_sum T (fun _ => 1)

theorem rotate_plane (hp : Plane r P) {V : Mat d} (hv : Vᵀ * V = 1) :
    Plane r (V * P * Vᵀ) := by
  constructor
  · rw [transpose_mul, transpose_mul, transpose_transpose, hp.symm, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ,
      ← Matrix.mul_assoc Vᵀ, hv, Matrix.one_mul, ← Matrix.mul_assoc P, hp.idem,
      Matrix.mul_assoc]
  · rw [trace_mul_cycle, hv, Matrix.one_mul, hp.tr]

namespace Cut
variable (E : Cut S r)

def a : Fin d := ⟨r - 1, by have := E.lt; omega⟩
def b : Fin d := ⟨r, E.lt⟩
def top : Finset (Fin d) := Iio E.b
def gap : ℝ := E.lam E.a - E.lam E.b
def mid : ℝ := (E.lam E.a + E.lam E.b) / 2
def value : ℝ := ∑ i ∈ E.top, E.lam i
def coords (P : Mat d) : Mat d := E.Uᵀ * P * E.U
def select (T : Finset (Fin d)) : Mat d := E.U * diagonal (mask T) * E.Uᵀ
def winner : Mat d := E.select E.top

theorem top_card : E.top.card = r := Fin.card_Iio E.b

theorem mem_a : E.a ∈ E.top := by
  rw [top, mem_Iio]
  change r - 1 < r
  have := E.pos
  omega

theorem not_mem_b : E.b ∉ E.top := by simp [top]

theorem upper {i : Fin d} (hi : i ∈ E.top) : E.lam E.a ≤ E.lam i := by
  apply E.sorted
  rw [top, mem_Iio] at hi
  change i.val < r at hi
  change i.val ≤ r - 1
  omega

theorem lower {i : Fin d} (hi : i ∉ E.top) : E.lam i ≤ E.lam E.b := by
  rw [top, mem_Iio, not_lt] at hi
  exact E.sorted hi

theorem gap_nonneg : 0 ≤ E.gap :=
  sub_nonneg.mpr (E.sorted (le_of_lt (mem_Iio.mp E.mem_a)))

theorem coords_plane (hp : Plane r P) : Plane r (E.coords P) := by
  simpa only [coords, transpose_transpose] using
    rotate_plane hp (V := E.Uᵀ) (by rw [transpose_transpose, E.right])

theorem coords_injective : Function.Injective E.coords := by
  have h (A : Mat d) : E.U * E.coords A * E.Uᵀ = A := by
    rw [coords, ← Matrix.mul_assoc, ← Matrix.mul_assoc, E.right, Matrix.one_mul,
      Matrix.mul_assoc, E.right, Matrix.mul_one]
  intro A B he
  rw [← h A, ← h B, he]

theorem coords_select (T : Finset (Fin d)) : E.coords (E.select T) = diagonal (mask T) := by
  rw [coords, select, ← Matrix.mul_assoc, ← Matrix.mul_assoc, E.left, Matrix.one_mul,
    Matrix.mul_assoc, E.left, Matrix.mul_one]

theorem select_plane {T : Finset (Fin d)} (ht : T.card = r) : Plane r (E.select T) := by
  have hm := mask_plane T
  rw [ht] at hm
  exact rotate_plane hm E.left

theorem winner_plane : Plane r E.winner := E.select_plane E.top_card

theorem trace_formula (P : Mat d) :
    (S * P).trace = ∑ i, E.lam i * E.coords P i i := by
  have he : diagonal E.lam * E.coords P = E.Uᵀ * (S * P) * E.U := by
    rw [← E.diagEq, coords, Matrix.mul_assoc, ← Matrix.mul_assoc E.U,
      ← Matrix.mul_assoc E.U, E.right, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  calc
    _ = (diagonal E.lam * E.coords P).trace := by
      rw [he, trace_mul_cycle, E.right, Matrix.one_mul]
    _ = _ := by simp [Matrix.trace, Matrix.diag, diagonal_mul]

theorem select_trace (T : Finset (Fin d)) :
    (S * E.select T).trace = ∑ i ∈ T, E.lam i := by
  rw [E.trace_formula, E.coords_select]
  simp only [diagonal_apply_eq, mask_sum]

theorem winner_trace : (S * E.winner).trace = E.value := E.select_trace E.top

/-- The threshold may be shifted arbitrarily since the two traces coincide. -/
def term (P : Mat d) (c : ℝ) (i : Fin d) : ℝ :=
  (E.lam i - c) * (mask E.top i - E.coords P i i)

theorem regret (hp : Plane r P) (c : ℝ) :
    E.value - (S * P).trace = ∑ i, E.term P c i := by
  have hm : ∑ i, mask E.top i = (r : ℝ) := by
    simpa [E.top_card] using mask_sum E.top (fun _ => 1)
  have hc : ∑ i, E.coords P i i = (r : ℝ) := (E.coords_plane hp).tr
  rw [E.trace_formula, value]
  simp only [term, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
    mask_sum, hm, hc]
  ring

theorem mid_bounds : E.lam E.b ≤ E.mid ∧ E.mid ≤ E.lam E.a := by
  have h := E.gap_nonneg
  unfold gap at h
  unfold mid
  constructor <;> linarith

theorem term_nonneg (hp : Plane r P) (i : Fin d) : 0 ≤ E.term P E.mid i := by
  have ho := occupancy (E.coords_plane hp) i
  unfold term mask
  by_cases hi : i ∈ E.top
  · rw [ite_eq_left hi]
    exact mul_nonneg (sub_nonneg.mpr (E.mid_bounds.2.trans (E.upper hi)))
      (sub_nonneg.mpr ho.2)
  · rw [ite_eq_right hi]
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ((E.lower hi).trans E.mid_bounds.1)) (sub_nonpos.mpr ho.1)

theorem ky_fan (hp : Plane r P) : (S * P).trace ≤ E.value := by
  rw [← sub_nonneg, E.regret hp E.mid]
  exact sum_nonneg fun i _ => E.term_nonneg hp i

/-- Equality with the exhibited maximum, in any orthogonal eigenbasis. -/
theorem upper_eq_lower : IsGreatest {x : ℝ | ∃ A, Plane r A ∧ (S * A).trace = x} E.value :=
  ⟨⟨E.winner, E.winner_plane, E.winner_trace⟩, by
    rintro x ⟨A, ha, rfl⟩
    exact E.ky_fan ha⟩

/-- The strict upper spectral block is fixed, the strict lower block is killed.
Symmetry makes the same statements true of columns. At a tie the central
block can be any orthogonal projection completing the required rank. -/
def TopCut (P : Mat d) : Prop :=
  Plane r P ∧
  (∀ i, E.mid < E.lam i → ∀ j, E.coords P i j = (1 : Mat d) i j) ∧
  (∀ i, E.lam i < E.mid → ∀ j, E.coords P i j = 0)

theorem top_cut_iff_trace :
    E.TopCut P ↔ Plane r P ∧ (S * P).trace = E.value := by
  constructor
  · rintro ⟨hp, high, low⟩
    refine ⟨hp, Eq.symm (sub_eq_zero.mp ?_)⟩
    rw [E.regret hp E.mid]
    apply sum_eq_zero
    intro i _
    unfold term mask
    rcases lt_trichotomy (E.lam i) E.mid with hl | he | hh
    · have hn : i ∉ E.top := fun hi => hl.not_ge (E.mid_bounds.2.trans (E.upper hi))
      rw [ite_eq_right hn, low i hl, sub_self, mul_zero]
    · rw [he, sub_self, zero_mul]
    · have ht : i ∈ E.top :=
        Classical.byContradiction fun hn => hh.not_ge ((E.lower hn).trans E.mid_bounds.1)
      rw [ite_eq_left ht, high i hh, Matrix.one_apply_eq, sub_self, mul_zero]
  · rintro ⟨hp, he⟩
    have hz : ∑ i, E.term P E.mid i = 0 := by rw [← E.regret hp, he, sub_self]
    have hi (i : Fin d) (hne : E.lam i ≠ E.mid) :
        mask E.top i = E.coords P i i := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        E.term_nonneg hp j)).mp hz i (mem_univ _)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
    have hc := E.coords_plane hp
    refine ⟨hp, ?_, ?_⟩
    · intro i hh
      have ht : i ∈ E.top :=
        Classical.byContradiction fun hn => hh.not_ge ((E.lower hn).trans E.mid_bounds.1)
      exact row_one hc (by rw [← hi i hh.ne', mask, ite_eq_left ht])
    · intro i hl
      have hn : i ∉ E.top := fun ht => hl.not_ge (E.mid_bounds.2.trans (E.upper ht))
      exact row_zero hc.symm hc.idem (by rw [← hi i hl.ne, mask, ite_eq_right hn])

/-- Exact gap coefficient in front of the missing upper mass. -/
theorem gap_regret (hp : Plane r P) :
    E.gap * (∑ i ∈ E.top, (1 - E.coords P i i)) ≤ E.value - (S * P).trace := by
  rw [E.regret hp (E.lam E.b), Finset.mul_sum]
  conv_lhs => rw [← univ_inter E.top, ← Finset.sum_ite_mem]
  refine sum_le_sum fun i _ => ?_
  have ho := occupancy (E.coords_plane hp) i
  unfold term mask
  by_cases hi : i ∈ E.top
  · simp only [ite_eq_left hi, gap]
    exact mul_le_mul_of_nonneg_right (sub_le_sub (E.upper hi) le_rfl)
      (sub_nonneg.mpr ho.2)
  · simp only [ite_eq_right hi]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (E.lower hi))
      (sub_nonpos.mpr ho.1)

theorem missing_mass (hp : Plane r P) :
    chord E.winner P = ∑ i ∈ E.top, (1 - E.coords P i i) := by
  have ht : (E.winner * P).trace = ∑ i ∈ E.top, E.coords P i i := by
    rw [winner, select, trace_mul_cycle, trace_mul_cycle,
      ← Matrix.mul_assoc, ← mask_sum E.top (fun i => E.coords P i i)]
    simp only [Matrix.trace, Matrix.diag, coords, Matrix.mul_diagonal]
  rw [chord_trace E.winner_plane hp, ht, Finset.sum_sub_distrib, Finset.sum_const,
    E.top_card, nsmul_eq_mul, mul_one]

theorem gap_chord (hp : Plane r P) :
    E.gap * chord E.winner P ≤ E.value - (S * P).trace := by
  rw [E.missing_mass hp]
  exact E.gap_regret hp

/-- Exchange the last selected and first omitted eigenvectors. -/
def swapped : Finset (Fin d) := insert E.b (E.top.erase E.a)

theorem swapped_card : E.swapped.card = r := by
  have hn : E.b ∉ E.top.erase E.a := fun h => E.not_mem_b (mem_of_mem_erase h)
  rw [swapped, card_insert_of_notMem hn, card_erase_of_mem E.mem_a, E.top_card]
  have := E.pos
  omega

theorem swap_deficit : E.value - (S * E.select E.swapped).trace = E.gap := by
  have hn : E.b ∉ E.top.erase E.a := fun h => E.not_mem_b (mem_of_mem_erase h)
  rw [E.select_trace, swapped, sum_insert hn, value, gap]
  linarith only [add_sum_erase E.top E.lam E.mem_a]

theorem swap_distance : chord E.winner (E.select E.swapped) = 1 := by
  rw [E.missing_mass (E.select_plane E.swapped_card), E.coords_select]
  have ha : E.a ≠ E.b := fun he => E.not_mem_b (he ▸ E.mem_a)
  rw [← add_sum_erase E.top (fun i => 1 - diagonal (mask E.swapped) i i) E.mem_a]
  have hn : E.a ∉ E.swapped := by simp [swapped, ha]
  rw [diagonal_apply_eq, mask, ite_eq_right hn, sub_zero]
  refine (add_eq_left.mpr (sum_eq_zero ?_))
  intro i hi
  have ht : i ∈ E.swapped := mem_insert_of_mem hi
  rw [diagonal_apply_eq, mask, ite_eq_left ht, sub_self]

theorem unique_top_iff : (∃! P, E.TopCut P) ↔ 0 < E.gap := by
  have hw : E.TopCut E.winner := E.top_cut_iff_trace.mpr ⟨E.winner_plane, E.winner_trace⟩
  constructor
  · intro hu
    by_contra hn
    have hz := le_antisymm (le_of_not_gt hn) E.gap_nonneg
    have hs : E.TopCut (E.select E.swapped) :=
      E.top_cut_iff_trace.mpr ⟨E.select_plane E.swapped_card,
        (sub_eq_zero.mp (E.swap_deficit.trans hz)).symm⟩
    have h0 := chord_zero_iff.mpr (hu.unique hw hs)
    rw [E.swap_distance] at h0
    norm_num at h0
  · intro hg
    refine ⟨E.winner, hw, fun A ha => ?_⟩
    have hb := E.gap_chord ha.1
    rw [(E.top_cut_iff_trace.mp ha).2, sub_self] at hb
    have hh : chord E.winner A ≤ 0 := nonpos_of_mul_nonpos_right hb hg
    exact (chord_zero_iff.mp (le_antisymm hh (chord_nonneg _ _))).symm

end Cut

theorem top_cut_iff_score_maximizer (E : Cut L.sum r) :
    E.TopCut P ↔ Maximizer L r P := by
  rw [E.top_cut_iff_trace]
  simp only [Maximizer, score_pool]
  constructor
  · rintro ⟨hp, he⟩
    exact ⟨hp, fun _ hq => (E.ky_fan hq).trans_eq he.symm⟩
  · rintro ⟨hp, hm⟩
    exact ⟨hp, le_antisymm (E.ky_fan hp) (E.winner_trace.symm.trans_le
      (hm E.winner E.winner_plane))⟩

theorem top_cut_iff_chordal_minimizer (h : ∀ A ∈ L, Plane r A) (E : Cut L.sum r) :
    E.TopCut P ↔ Minimizer L r P :=
  (top_cut_iff_score_maximizer E).trans (maximizer_iff_minimizer h)

theorem frechet_unique_iff_positive_gap (h : ∀ A ∈ L, Plane r A) (E : Cut L.sum r) :
    (∃! P, Minimizer L r P) ↔ 0 < E.gap := by
  simp only [← top_cut_iff_chordal_minimizer h E]
  exact E.unique_top_iff

theorem frechet_minimum (h : ∀ A ∈ L, Plane r A) (E : Cut L.sum r) :
    Minimizer L r E.winner ∧ cost L E.winner = (L.length : ℝ) * r - E.value := by
  refine ⟨(top_cut_iff_chordal_minimizer h E).mp
    (E.top_cut_iff_trace.mpr ⟨E.winner_plane, E.winner_trace⟩), ?_⟩
  rw [cost_score h E.winner_plane, score_pool, E.winner_trace]

theorem frechet_exists (h : ∀ A ∈ L, Plane r A) (hr : 0 < r) (hd : r < d) :
    ∃ P, Minimizer L r P := by
  obtain ⟨E⟩ := cut_exists (pool_symmetric h) hr hd
  exact ⟨_, (frechet_minimum h E).1⟩

theorem cut_independent (E F : Cut L.sum r) : E.TopCut P ↔ F.TopCut P := by
  rw [top_cut_iff_score_maximizer E, top_cut_iff_score_maximizer F]

/-- Symmetric decoded deposits need not themselves be projectors.
Their least-squares offset is independent of the candidate plane. -/
theorem ambient_offset (hs : Sᵀ = S) (hp : Plane r P) :
    chord S P + (S * P).trace = ((S * S).trace + (r : ℝ)) / 2 := by
  have he : (∑ i, ∑ j, (S i j - P i j)^2) = ((S - P) * (S - P)ᵀ).trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]
  rw [chord, he, transpose_sub, hs, hp.symm, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, hp.idem, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    hp.tr, Matrix.trace_mul_comm P S]
  ring

theorem ambient_difference (h : ∀ A ∈ L, Aᵀ = A) (hp : Plane r P) (hq : Plane r Q) :
    cost L P - cost L Q = score L Q - score L P := by
  induction L with
  | nil => simp [cost, score]
  | cons A L ih =>
    have ht := ih fun B hb => h B (by simp [hb])
    have ha := h A (by simp)
    simp only [cost, score, List.map_cons, List.sum_cons] at ht ⊢
    linarith only [ht, ambient_offset ha hp, ambient_offset ha hq]

theorem top_cut_iff_ambient_fit (h : ∀ A ∈ L, Aᵀ = A) (E : Cut L.sum r) :
    E.TopCut P ↔ Minimizer L r P := by
  rw [top_cut_iff_score_maximizer E]
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨hp, fun Q hq => ?_⟩
    rw [← sub_nonpos, ambient_difference h hp hq]
    exact sub_nonpos.mpr (hm Q hq)
  · rintro ⟨hp, hm⟩
    refine ⟨hp, fun Q hq => ?_⟩
    rw [← sub_nonpos, ← ambient_difference h hp hq]
    exact sub_nonpos.mpr (hm Q hq)

/-- An affine multiple of a plane gives an exact distance certificate even
if the individual summands do not commute. -/
theorem affine_excess (h : ∀ A ∈ L, Plane r A) (hp : Plane r P) (hq : Plane r Q)
    {u v : ℝ} (hs : L.sum = u • (1 : Mat d) + v • P) :
    cost L Q - cost L P = v * chord P Q := by
  rw [cost_score h hq, cost_score h hp, chord_trace hp hq, score_pool, score_pool, hs]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hp.idem, trace_add,
    trace_smul, hq.tr, hp.tr, smul_eq_mul]
  ring

theorem affine_unique (h : ∀ A ∈ L, Plane r A) (hp : Plane r P)
    {u v : ℝ} (hs : L.sum = u • (1 : Mat d) + v • P) (hv : 0 < v) :
    ∀ Q, Minimizer L r Q ↔ Q = P := by
  have hm : Minimizer L r P := by
    refine ⟨hp, fun A ha => sub_nonneg.mp ?_⟩
    rw [affine_excess h hp ha hs]
    exact mul_nonneg hv.le (chord_nonneg _ _)
  intro Q
  constructor
  · intro hq
    have he := affine_excess h hp hq.1 hs
    rw [le_antisymm (hq.2 P hp) (hm.2 Q hq.1), sub_self] at he
    exact (chord_zero_iff.mp ((mul_eq_zero.mp he.symm).resolve_left hv.ne')).symm
  · rintro rfl
    exact hm

theorem singleton_mean (hp : Plane r P) : Minimizer [P] r Q ↔ Q = P := by
  exact affine_unique (by simpa) hp (u := 0) (v := 1) (by simp) one_pos Q

section Examples

def X : Mat 2 := !![1, 0; 0, 0]
def Y : Mat 2 := !![0, 0; 0, 1]
def tilt : Mat 2 := !![9/25, 12/25; 12/25, 16/25]
def near : Mat 2 := !![400/841, 420/841; 420/841, 441/841]
def bisector : Mat 2 := !![4/5, 2/5; 2/5, 1/5]

theorem line_certificates :
    Plane 1 X ∧ Plane 1 Y ∧ Plane 1 tilt ∧ Plane 1 near ∧ Plane 1 bisector := by
  have line (a b c : ℝ) (ha : a*a+b*b = a) (hb : a*b+b*c = b)
      (hc : b*b+c*c = c) (ht : a+c = 1) : Plane 1 (!![a,b; b,c] : Mat 2) := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    · simpa [Matrix.trace, Fin.sum_univ_two] using ht
  unfold X Y tilt near bisector
  exact ⟨line _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    line _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    line _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    line _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    line _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Every line minimizes, including two mutually orthogonal answers. -/
theorem orthogonal_saturation_countermodel :
    Plane 1 X ∧ Plane 1 Y ∧ X * Y = 0 ∧ X + Y = 1 ∧ X ≠ Y ∧
    (∀ A, Plane 1 A → cost [X,Y] A = 1 ∧ Minimizer [X,Y] 1 A) ∧
    ¬ (∃! A, Minimizer [X,Y] 1 A) := by
  obtain ⟨hx, hy, _⟩ := line_certificates
  have hs : X + Y = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Y, Matrix.one_apply]
  have hn : X ≠ Y := by
    intro he
    have ht := congrArg (fun M : Mat 2 => M 0 0) he
    norm_num [X,Y] at ht
  have hh : ∀ A ∈ [X,Y], Plane 1 A := by simp [hx, hy]
  have hc (A) (ha : Plane 1 A) : cost [X,Y] A = 1 := by
    rw [cost_score hh ha, score_pool]
    norm_num [hs, ha.tr]
  have hm (A) (ha : Plane 1 A) : Minimizer [X,Y] 1 A :=
    ⟨ha, fun B hb => le_of_eq ((hc A ha).trans (hc B hb).symm)⟩
  refine ⟨hx, hy, ?_, hs, hn, fun A ha => ⟨hc A ha, hm A ha⟩,
    fun hu => hn (hu.unique (hm X hx) (hm Y hy))⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [X,Y, Matrix.mul_apply, Fin.sum_univ_two]

/-- Nonorthogonal, noncommuting votes have a unique new mean. -/
theorem noncommuting_bisector_witness :
    Plane 1 X ∧ Plane 1 tilt ∧ X * tilt ≠ tilt * X ∧
    (∀ A, Minimizer [X,tilt] 1 A ↔ A = bisector) ∧
    cost [X,tilt] bisector = 2/5 ∧
    (∀ A, Plane 1 A → cost [X,tilt] A - 2/5 = (6/5) * chord bisector A) := by
  obtain ⟨hx, _, ht, _, hb⟩ := line_certificates
  have hh : ∀ A ∈ [X,tilt], Plane 1 A := by simp [hx, ht]
  have hs : [X,tilt].sum = (2/5 : ℝ) • (1 : Mat 2) + (6/5 : ℝ) • bisector := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X,tilt,bisector, Matrix.one_apply]
  have hc : cost [X,tilt] bisector = 2/5 := by
    norm_num [cost, chord, X, tilt, bisector, Fin.sum_univ_two]
  refine ⟨hx, ht, ?_, affine_unique hh hb hs (by norm_num), hc, fun A ha => ?_⟩
  · intro he
    have ht' := congrArg (fun M : Mat 2 => M 0 1) he
    norm_num [X,tilt, Matrix.mul_apply, Fin.sum_univ_two] at ht'
  · rw [← hc]
    exact affine_excess hh hb ha hs

def xy : Mat 3 := diagonal ![1,1,0]
def xz : Mat 3 := diagonal ![1,0,1]
def yz : Mat 3 := diagonal ![0,1,1]
def panel : List (Mat 3) := [xz,yz,xy,xy]

/-- The two leading eigenvalues coincide. Their joint plane is identifiable. -/
theorem repeated_leader_witness :
    (∀ A ∈ panel, Plane 2 A) ∧ panel.sum = diagonal ![3,3,2] ∧
    (∀ A, Minimizer panel 2 A ↔ A = xy) ∧ cost panel xy = 2 ∧
    ∃ E : Cut panel.sum 2, E.lam = ![3,3,2] ∧ E.gap = 1 := by
  have hx : Plane 2 xy := by
    refine ⟨diagonal_transpose _, ?_, ?_⟩
    · rw [xy, diagonal_mul_diagonal]
      congr 1
      funext i
      fin_cases i <;> norm_num
    · norm_num [xy, trace_diagonal, Fin.sum_univ_three]
  have hy : Plane 2 xz := by
    refine ⟨diagonal_transpose _, ?_, ?_⟩
    · rw [xz, diagonal_mul_diagonal]
      congr 1
      funext i
      fin_cases i <;> norm_num
    · norm_num [xz, trace_diagonal, Fin.sum_univ_three]
  have hz : Plane 2 yz := by
    refine ⟨diagonal_transpose _, ?_, ?_⟩
    · rw [yz, diagonal_mul_diagonal]
      congr 1
      funext i
      fin_cases i <;> norm_num
    · norm_num [yz, trace_diagonal, Fin.sum_univ_three]
  have hh : ∀ A ∈ panel, Plane 2 A := by simp [panel, hx, hy, hz]
  have hs : panel.sum = diagonal ![3,3,2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [panel, xy, xz, yz, diagonal_apply]
  have he : panel.sum = (2 : ℝ) • (1 : Mat 3) + (1 : ℝ) • xy := by
    rw [hs]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [xy, diagonal_apply, Matrix.one_apply]
  have hm : Antitone (![3,3,2] : Fin 3 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num
  let E : Cut panel.sum 2 := ⟨by decide, by decide, 1, by simp, by simp,
    ![3,3,2], hm, by simpa using hs⟩
  refine ⟨hh, hs, affine_unique hh hx he one_pos, ?_, E, rfl, ?_⟩
  · rw [cost_score hh hx, score_pool, hs, xy, diagonal_mul_diagonal, trace_diagonal]
    norm_num [panel, Fin.sum_univ_three]
  · change (3 : ℝ) - 2 = 1
    norm_num

/-- Entrywise truncation toward zero at scale four. -/
def code4 (P : Mat 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  P.map fun x => if x < 0 then -⌊-4 * x⌋ else ⌊4 * x⌋

/-- Two rational lines, one integer observation and disjoint unique means. -/
theorem finite_code_mean_loss_witness :
    Plane 1 tilt ∧ Plane 1 near ∧ tilt ≠ near ∧
    code4 tilt = !![1,1;1,2] ∧ code4 tilt = code4 near ∧
    (∀ P, Minimizer [tilt] 1 P ↔ P = tilt) ∧
    (∀ P, Minimizer [near] 1 P ↔ P = near) ∧
    ¬ ∃ D : Matrix (Fin 2) (Fin 2) ℤ → Mat 2,
      Minimizer [tilt] 1 (D (code4 tilt)) ∧ Minimizer [near] 1 (D (code4 near)) := by
  obtain ⟨_, _, ht, hn, _⟩ := line_certificates
  have he : code4 tilt = code4 near := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [code4, tilt, near]
  have hd : tilt ≠ near := by
    intro heq
    have h := congrArg (fun M : Mat 2 => M 0 0) heq
    norm_num [tilt, near] at h
  refine ⟨ht, hn, hd, ?_, he, fun _ => singleton_mean ht, fun _ => singleton_mean hn, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [code4, tilt]
  · rintro ⟨D, h₁, h₂⟩
    rw [he] at h₁
    exact hd (((singleton_mean ht).mp h₁).symm.trans ((singleton_mean hn).mp h₂))

def slope (x : ℝ) : Mat 2 :=
  !![1 / (1 + x^2), x / (1 + x^2); x / (1 + x^2), x^2 / (1 + x^2)]

theorem slope_plane (x : ℝ) : Plane 1 (slope x) := by
  have hn : 1 + x^2 ≠ 0 := by nlinarith [sq_nonneg x]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [slope, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp
  · simp [slope, Matrix.trace, Fin.sum_univ_two]
    field_simp

theorem slope_injective : Function.Injective slope := by
  have h (x : ℝ) : slope x 0 1 / slope x 0 0 = x := by
    have hn : 1 + x^2 ≠ 0 := by nlinarith [sq_nonneg x]
    simp [slope]
    field_simp
  intro x y he
  rw [← h x, ← h y, he]

/-- No finite alphabet can recover every exact singleton mean. -/
theorem no_finite_decoder {C : Type} [Finite C] (encode : Mat 2 → C) (decode : C → Mat 2) :
    ¬ ∀ P, Plane 1 P → Minimizer [P] 1 (decode (encode P)) := by
  intro h
  have hi : Function.Injective (encode ∘ slope) := by
    intro x y he
    apply slope_injective
    have eq (t : ℝ) := (singleton_mean (slope_plane t)).mp (h _ (slope_plane t))
    change encode (slope x) = encode (slope y) at he
    exact (eq x).symm.trans ((congrArg decode he).trans (eq y))
  exact @not_finite ℝ _ (Finite.of_injective _ hi)

end Examples
end V7M08

#print axioms V7M08.trace_eq_rank
#print axioms V7M08.plane_iff_rank
#print axioms V7M08.chord_nonneg
#print axioms V7M08.chord_zero_iff
#print axioms V7M08.chord_trace
#print axioms V7M08.pool_symmetric
#print axioms V7M08.score_pool
#print axioms V7M08.cost_score
#print axioms V7M08.maximizer_iff_minimizer
#print axioms V7M08.order_invariant
#print axioms V7M08.excision_minimizer
#print axioms V7M08.cut_exists
#print axioms V7M08.row_energy
#print axioms V7M08.occupancy
#print axioms V7M08.row_zero
#print axioms V7M08.row_one
#print axioms V7M08.mask_sum
#print axioms V7M08.mask_plane
#print axioms V7M08.rotate_plane
#print axioms V7M08.Cut.top_card
#print axioms V7M08.Cut.mem_a
#print axioms V7M08.Cut.not_mem_b
#print axioms V7M08.Cut.upper
#print axioms V7M08.Cut.lower
#print axioms V7M08.Cut.gap_nonneg
#print axioms V7M08.Cut.coords_plane
#print axioms V7M08.Cut.coords_injective
#print axioms V7M08.Cut.coords_select
#print axioms V7M08.Cut.select_plane
#print axioms V7M08.Cut.winner_plane
#print axioms V7M08.Cut.trace_formula
#print axioms V7M08.Cut.select_trace
#print axioms V7M08.Cut.winner_trace
#print axioms V7M08.Cut.regret
#print axioms V7M08.Cut.mid_bounds
#print axioms V7M08.Cut.term_nonneg
#print axioms V7M08.Cut.ky_fan
#print axioms V7M08.Cut.upper_eq_lower
#print axioms V7M08.Cut.top_cut_iff_trace
#print axioms V7M08.Cut.gap_regret
#print axioms V7M08.Cut.missing_mass
#print axioms V7M08.Cut.gap_chord
#print axioms V7M08.Cut.swapped_card
#print axioms V7M08.Cut.swap_deficit
#print axioms V7M08.Cut.swap_distance
#print axioms V7M08.Cut.unique_top_iff
#print axioms V7M08.top_cut_iff_score_maximizer
#print axioms V7M08.top_cut_iff_chordal_minimizer
#print axioms V7M08.frechet_unique_iff_positive_gap
#print axioms V7M08.frechet_minimum
#print axioms V7M08.frechet_exists
#print axioms V7M08.cut_independent
#print axioms V7M08.ambient_offset
#print axioms V7M08.ambient_difference
#print axioms V7M08.top_cut_iff_ambient_fit
#print axioms V7M08.affine_excess
#print axioms V7M08.affine_unique
#print axioms V7M08.singleton_mean
#print axioms V7M08.line_certificates
#print axioms V7M08.orthogonal_saturation_countermodel
#print axioms V7M08.noncommuting_bisector_witness
#print axioms V7M08.repeated_leader_witness
#print axioms V7M08.finite_code_mean_loss_witness
#print axioms V7M08.slope_plane
#print axioms V7M08.slope_injective
#print axioms V7M08.no_finite_decoder
