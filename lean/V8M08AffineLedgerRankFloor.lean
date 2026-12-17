import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real projector ledgers

We use the orthogonal-projector model of Gr(r,p). Each record is one such
matrix. Repetitions are legal. The requested statistic is the matrix sum.
The real dimension bound counts the coordinates of an additive ledger with
an affine decoder for a fixed positive count. It says nothing about bits or
arbitrary nonlinear decoding. Inward codes form a different statistic.
-/

set_option autoImplicit false
noncomputable section
namespace V8M08

open Matrix Module

abbrev Mat (p : ℕ) := Matrix (Fin p) (Fin p) ℝ
abbrev Vec (q : ℕ) := Fin q → ℝ
abbrev Gr (p r : ℕ) := {A : Mat p // Aᵀ = A ∧ A * A = A ∧ A.trace = (r : ℝ)}

variable {p r q N : ℕ}

/-- Trace really is the dimension of the projected subspace. -/
theorem range_rank (P : Gr p r) :
    finrank ℝ (LinearMap.range P.val.toLin') = r := by
  have hi : IsIdempotentElem P.val.toLin' := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, P.property.2.1]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace
  rw [Matrix.trace_toLin'_eq, P.property.2.2] at ht
  exact_mod_cast ht.symm

/-- The frame convention used by a QR-based bank gives points in this model. -/
def ofFrame (U : Matrix (Fin p) (Fin r) ℝ) (h : Uᵀ * U = 1) : Gr p r :=
  ⟨U * Uᵀ, by simp, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, h, Matrix.one_mul],
    by rw [trace_mul_comm, h, trace_one, Fintype.card_fin]⟩

/-- A symmetric projection is determined by its range. -/
theorem range_injective :
    Function.Injective (fun P : Gr p r => LinearMap.range P.val.toLin') := by
  have absorb (P Q : Gr p r)
      (h : LinearMap.range Q.val.toLin' ≤ LinearMap.range P.val.toLin') :
      P.val * Q.val = Q.val := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := h (LinearMap.mem_range_self Q.val.toLin' x)
    rw [LinearMap.comp_apply, ← hy, ← Matrix.toLin'_mul_apply, P.property.2.1]
  intro P Q h
  have e := congrArg Matrix.transpose (absorb P Q (le_of_eq h.symm))
  rw [transpose_mul, P.property.1, Q.property.1, absorb Q P (le_of_eq h)] at e
  exact Subtype.ext e

/-! ## A projective line with a fixed orthogonal complement -/

def mask (S : Finset (Fin p)) : Mat p :=
  diagonal (fun a => if a ∈ S then 1 else 0)

def block (i j : Fin p) (a b c : ℝ) : Mat p :=
  single i i a + single i j b + single j i b + single j j c

theorem mask_laws (S : Finset (Fin p)) :
    (mask S)ᵀ = mask S ∧ mask S * mask S = mask S ∧ (mask S).trace = S.card := by
  refine ⟨diagonal_transpose _, ?_, ?_⟩
  · unfold mask
    rw [diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp
  · simp [mask]

theorem block_square {i j : Fin p} (h : i ≠ j) (a b c : ℝ) :
    block i j a b c * block i j a b c =
      block i j (a*a + b*b) (a*b + b*c) (b*b + c*c) := by
  simp [block, add_mul, mul_add, h, Ne.symm h, single_add, mul_comm b a, mul_comm c b]
  abel

/-- Rotate the remaining axis inside a coordinate plane. -/
def plane (S : Finset (Fin p)) (i j : Fin p) (h : i ≠ j) (hi : i ∉ S) (hj : j ∉ S)
    (hc : S.card + 1 = r) (a b c : ℝ) (hs : a + c = 1) (he : b*b = a*c) : Gr p r := by
  have hb : (block i j a b c)ᵀ = block i j a b c := by
    simp only [block, transpose_add, transpose_single]
    abel
  have heq : block i j a b c * block i j a b c = block i j a b c := by
    rw [block_square h, he, show a*a + a*c = a by rw [← mul_add, hs, mul_one],
      show a*b + b*c = b by rw [mul_comm a, ← mul_add, hs, mul_one],
      show a*c + c*c = c by rw [← add_mul, hs, one_mul]]
  obtain ⟨hm, hm2, ht⟩ := mask_laws S
  have hz : mask S * block i j a b c = 0 := by
    ext x y
    unfold mask
    rw [diagonal_mul]
    by_cases hx : i = x
    · subst x
      simp [hi]
    by_cases hy : j = x
    · subst x
      simp [hj]
    simp [block, hx, hy]
  have hz' := congrArg Matrix.transpose hz
  rw [transpose_mul, hm, hb, transpose_zero] at hz'
  refine ⟨mask S + block i j a b c, by rw [transpose_add, hm, hb], ?_, ?_⟩
  · rw [add_mul, mul_add, mul_add, hm2, heq, hz, hz', zero_add, add_zero]
  · rw [trace_add, ht, ← hc]
    simp [block, h, Ne.symm h, hs]

theorem padding (hr : 0 < r) (hp : r < p) {i j : Fin p} (h : i ≠ j) :
    ∃ S : Finset (Fin p), i ∉ S ∧ j ∉ S ∧ S.card + 1 = r := by
  have ha : r - 1 ≤ (Finset.univ \ ({i, j} : Finset (Fin p))).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [h]
    omega
  obtain ⟨S, hs, he⟩ := Finset.exists_subset_card_eq ha
  exact ⟨S, fun hi => (Finset.mem_sdiff.mp (hs hi)).2 (by simp),
    fun hj => (Finset.mem_sdiff.mp (hs hj)).2 (by simp), by omega⟩

def chart (S : Finset (Fin p)) (i j : Fin p) (h : i ≠ j) (hi : i ∉ S) (hj : j ∉ S)
    (hc : S.card + 1 = r) (t : ℝ) : Gr p r :=
  plane S i j h hi hj hc (1 / (1 + t^2)) (t / (1 + t^2)) (t^2 / (1 + t^2))
    (by field_simp) (by ring)

theorem read_slope (S : Finset (Fin p)) (i j : Fin p) (h : i ≠ j) (hi : i ∉ S)
    (hj : j ∉ S) (hc : S.card + 1 = r) (t : ℝ) :
    (chart S i j h hi hj hc t).val j i / (chart S i j h hi hj hc t).val i i = t := by
  simp [chart, plane, mask, block, hi, h, Ne.symm h]
  field_simp

theorem grassmann_chart (hr : 0 < r) (hp : r < p) :
    ∃ f : ℝ → Gr p r, Function.Injective f := by
  let i : Fin p := ⟨0, by omega⟩
  let j : Fin p := ⟨1, by omega⟩
  have h : i ≠ j := by simp [i, j]
  obtain ⟨S, hi, hj, hc⟩ := padding hr hp h
  exact ⟨chart S i j h hi hj hc,
    Function.LeftInverse.injective (g := fun P : Gr p r => P.val j i / P.val i i)
      (read_slope S i j h hi hj hc)⟩

theorem countable_grassmann_obstruction (hr : 0 < r) (hp : r < p)
    {Y : Type*} [Countable Y] (encode : Gr p r → Y) :
    ∃ P Q : Gr p r, encode P = encode Q ∧ P ≠ Q := by
  obtain ⟨_, hf⟩ := grassmann_chart hr hp
  apply Function.not_injective_iff.mp
  intro hinj
  exact not_countable (hinj.comp hf).countable

theorem integer_ledger_obstruction (hr : 0 < r) (hp : r < p)
    (encode : Gr p r → Fin q → ℤ) :
    ∃ P Q : Gr p r, encode P = encode Q ∧ P ≠ Q :=
  countable_grassmann_obstruction hr hp encode

/-! ## One coordinate per unordered pair, except a distinguished diagonal -/

def width (p : ℕ) := p * (p + 1) / 2 - 1

/-- Translation space common to all nonempty symmetric trace slices. -/
def directions (p : ℕ) : Submodule ℝ (Mat p) where
  carrier := {A | Aᵀ = A ∧ A.trace = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B ha hb
    exact ⟨by rw [transpose_add, ha.1, hb.1], by rw [trace_add, ha.2, hb.2, add_zero]⟩
  smul_mem' := by
    intro a A ha
    exact ⟨by rw [transpose_smul, ha.1], by rw [trace_smul, ha.2, smul_zero]⟩

abbrev Slot (k : Fin p) := {z : Sym2 (Fin p) // z ≠ s(k, k)}

theorem slot_count (k : Fin p) : Fintype.card (Slot k) = width p := by
  rw [show Fintype.card (Slot k) = _ from Fintype.card_subtype_compl (· = s(k, k)),
    Fintype.card_subtype_eq, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, Nat.mul_comm (p+1)]
  rfl

def pack (k : Fin p) (A : Mat p) (ha : Aᵀ = A) : Slot k → ℝ :=
  fun z => Sym2.lift ⟨fun i j => A i j, fun i j =>
    congrArg (fun M : Mat p => M j i) ha⟩ z.val

def atPair (k : Fin p) (x : Slot k → ℝ) (z : Sym2 (Fin p)) : ℝ :=
  if h : z ≠ s(k, k) then x ⟨z, h⟩ else 0

def blank (k : Fin p) : (Slot k → ℝ) →ₗ[ℝ] Mat p where
  toFun x := Matrix.of fun i j => atPair k x s(i, j)
  map_add' := by
    intro x y
    ext i j
    change atPair k (x + y) s(i, j) = atPair k x s(i, j) + atPair k y s(i, j)
    unfold atPair
    split <;> simp
  map_smul' := by
    intro a x
    ext i j
    change atPair k (a • x) s(i, j) = a • atPair k x s(i, j)
    unfold atPair
    split <;> simp

/-- Fill the omitted diagonal by the negative sum of the other diagonals. -/
def unpack (k : Fin p) : (Slot k → ℝ) →ₗ[ℝ] Mat p where
  toFun x := blank k x - single k k (blank k x).trace
  map_add' := by
    intro x y
    rw [map_add, trace_add, single_add]
    abel
  map_smul' := by
    intro a x
    rw [map_smul, trace_smul, RingHom.id_apply, smul_sub, smul_single]

theorem blank_pack (k : Fin p) (A : Mat p) (ha : Aᵀ = A) :
    blank k (pack k A ha) = A - single k k (A k k) := by
  ext i j
  change atPair k (pack k A ha) s(i, j) = A i j - single k k (A k k) i j
  by_cases h : i = k ∧ j = k
  · rcases h with ⟨rfl, rfl⟩
    simp [atPair]
  have hn : s(i, j) ≠ s(k, k) := by simp [h]
  have hm : ¬(k = i ∧ k = j) := fun e => h ⟨e.1.symm, e.2.symm⟩
  rw [atPair, dite_eq_left hn, single_apply_of_ne _ _ _ _ _ hm, sub_zero]
  rfl

/-- Exact affine decoding on the entire symmetric trace slice. -/
theorem affine_reconstruction (k : Fin p) (A : Mat p) (ha : Aᵀ = A) :
    unpack k (pack k A ha) + single k k A.trace = A := by
  change blank k _ - single k k (blank k _).trace + _ = _
  rw [blank_pack, trace_sub, trace_single_eq_same, sub_eq_add_neg A.trace,
    single_add, ← single_neg]
  abel

theorem unpack_mem (k : Fin p) (x : Slot k → ℝ) : unpack k x ∈ directions p := by
  have hs : (blank k x)ᵀ = blank k x := by
    ext i j
    change atPair k x s(j, i) = atPair k x s(i, j)
    rw [Sym2.eq_swap (a := j) (b := i)]
  change blank k x - single k k (blank k x).trace ∈ directions p
  exact ⟨by rw [transpose_sub, hs, transpose_single],
    by rw [trace_sub, trace_single_eq_same, sub_self]⟩

theorem unpack_injective (k : Fin p) : Function.Injective (unpack k) := by
  intro x y e
  funext z
  obtain ⟨z, hz⟩ := z
  induction z using Sym2.ind with
  | _ i j =>
    have hm : ¬(k = i ∧ k = j) := by
      rintro ⟨rfl, rfl⟩
      exact hz rfl
    have h := congrArg (fun M : Mat p => M i j) e
    change atPair k x s(i, j) - single k k (blank k x).trace i j =
      atPair k y s(i, j) - single k k (blank k y).trace i j at h
    simp only [atPair, dite_eq_left hz, single_apply_of_ne _ _ _ _ _ hm, sub_zero] at h
    exact h

theorem unpack_range (k : Fin p) : LinearMap.range (unpack k) = directions p := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact unpack_mem k x
  · intro A ha
    refine ⟨pack k A ha.1, ?_⟩
    simpa [ha.2] using affine_reconstruction k A ha.1

theorem symmetric_trace_r_dim_exact (hp : 0 < p) :
    finrank ℝ (directions p) = p * (p + 1) / 2 - 1 := by
  let k : Fin p := ⟨0, hp⟩
  rw [← unpack_range k, LinearMap.finrank_range_of_inj (unpack_injective k),
    finrank_pi, slot_count]
  rfl

/-! ## Necessity on actual projectors, via two-coordinate changes -/

def HasDifferences (r : ℕ) (W : Submodule ℝ (Mat p)) : Prop :=
  ∀ P Q : Gr p r, P.val - Q.val ∈ W

variable {W : Submodule ℝ (Mat p)}

theorem diagonal_swaps (hr : 0 < r) (hp : r < p) (hw : HasDifferences r W)
    (i j : Fin p) : single i i (1 : ℝ) - single j j 1 ∈ W := by
  by_cases h : i = j
  · rw [h, sub_self]
    exact W.zero_mem
  obtain ⟨S, hi, hj, hc⟩ := padding hr hp h
  have hmem := hw (plane S i j h hi hj hc 1 0 0 (by norm_num) (by norm_num))
    (plane S i j h hi hj hc 0 0 1 (by norm_num) (by norm_num))
  simpa [plane, block] using hmem

theorem off_diagonal_swaps (hr : 0 < r) (hp : r < p) (hw : HasDifferences r W)
    {i j : Fin p} (h : i ≠ j) : single i j (1 : ℝ) + single j i 1 ∈ W := by
  obtain ⟨S, hi, hj, hc⟩ := padding hr hp h
  have hmem := hw (plane S i j h hi hj hc (1/2) (1/2) (1/2) (by norm_num) (by norm_num))
    (plane S i j h hi hj hc (1/2) (-(1/2)) (1/2) (by norm_num) (by norm_num))
  have hd (u v : Fin p) : single u v (1 : ℝ) =
      single u v (1/2) + single u v (1/2) := by rw [← single_add]; norm_num
  rw [hd i j, hd j i]
  simp only [plane, block, ← single_neg] at hmem
  convert hmem using 1
  abel

theorem differences_force_directions (hr : 0 < r) (hp : r < p) (hw : HasDifferences r W) :
    directions p ≤ W := by
  let k : Fin p := ⟨0, by omega⟩
  have aux (X : Mat p) :
      X + Xᵀ - (X.trace + X.trace) • single k k (1 : ℝ) ∈ W := by
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B ha hb =>
      rw [transpose_add, trace_add]
      convert W.add_mem ha hb using 1
      simp only [add_smul]
      abel
    | h_std_basis i j x =>
      rw [transpose_single]
      by_cases h : i = j
      · subst j
        rw [trace_single_eq_same]
        have hm := W.smul_mem x (diagonal_swaps hr hp hw i k)
        simp only [smul_sub, smul_single, smul_eq_mul, mul_one] at hm
        rw [add_smul, smul_single, smul_eq_mul, mul_one]
        convert W.add_mem hm hm using 1
        abel
      · rw [trace_single_eq_of_ne _ _ _ h, add_zero, zero_smul, sub_zero]
        simpa only [smul_add, smul_single, smul_eq_mul, mul_one] using
          W.smul_mem x (off_diagonal_swaps hr hp hw h)
  intro A ha
  have he := aux A
  rw [ha.1, ha.2, add_zero, zero_smul, sub_zero, ← two_smul ℝ A] at he
  simpa using W.smul_mem (2 : ℝ)⁻¹ he

theorem projector_difference_span (hr : 0 < r) (hp : r < p) :
    Submodule.span ℝ {A : Mat p | ∃ P Q : Gr p r, P.val - Q.val = A} = directions p := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨P, Q, rfl⟩
    exact ⟨by rw [transpose_sub, P.property.1, Q.property.1],
      by rw [trace_sub, P.property.2.2, Q.property.2.2, sub_self]⟩
  · exact differences_force_directions hr hp fun P Q =>
      Submodule.subset_span ⟨P, Q, rfl⟩

/-! ## Fixed-count additive ledgers -/

def pool (T : Fin N → Gr p r) : Mat p := ∑ i, (T i).val

theorem pool_laws (T : Fin N → Gr p r) :
    (pool T)ᵀ = pool T ∧ (pool T).trace = (N : ℝ) * r := by
  constructor
  · unfold pool
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun i _ => (T i).property.1
  · simp [pool, trace_sum, fun i => (T i).property.2.2]

/-- No linearity, regularity or continuity assumption on the deposit function. -/
def Decodes (N : ℕ) (e : Gr p r → Vec q) (L : Vec q →ₗ[ℝ] Mat p) (b : Mat p) : Prop :=
  ∀ T : Fin N → Gr p r, L (∑ i, e (T i)) + b = pool T

def Ledger (p r N q : ℕ) : Prop :=
  ∃ (e : Gr p r → Vec q) (L : Vec q →ₗ[ℝ] Mat p) (b : Mat p), Decodes N e L b

variable {e : Gr p r → Vec q} {L : Vec q →ₗ[ℝ] Mat p} {b : Mat p}

/-- For necessity it suffices to compare two pools differing at one index. -/
theorem decoder_differences (hn : 0 < N) (hd : Decodes N e L b) :
    HasDifferences r (LinearMap.range L) := by
  intro P Q
  cases N with
  | zero => omega
  | succ n =>
    let T : Fin n → Gr p r := fun _ => P
    have ha := hd (Fin.cons P T)
    have hb := hd (Fin.cons Q T)
    simp only [pool, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_add] at ha hb
    refine ⟨e P - e Q, ?_⟩
    rw [map_sub]
    simpa only [add_sub_add_right_eq_sub] using congrArg₂ (· - ·) ha hb

theorem decoder_range (hr : 0 < r) (hp : r < p) (hn : 0 < N)
    (hd : Decodes N e L b) : directions p ≤ LinearMap.range L :=
  differences_force_directions hr hp (decoder_differences hn hd)

theorem affine_lower_bound (hr : 0 < r) (hp : r < p) (hn : 0 < N)
    (hd : Decodes N e L b) : width p ≤ q := by
  have h := (Submodule.finrank_mono (decoder_range hr hp hn hd)).trans L.finrank_range_le
  rwa [symmetric_trace_r_dim_exact (by omega), finrank_pi, Fintype.card_fin] at h

/-- The same per-record coordinates work for every N, including zero. -/
theorem packed_sum (k : Fin p) (T : Fin N → Gr p r) :
    unpack k (∑ i, pack k (T i).val (T i).property.1) +
      single k k ((N : ℝ) * r) = pool T := by
  have he : (∑ i, pack k (T i).val (T i).property.1) = pack k (pool T) (pool_laws T).1 := by
    funext z
    obtain ⟨z, _⟩ := z
    induction z using Sym2.ind with
    | _ i j =>
      rw [Finset.sum_apply]
      exact (Matrix.sum_apply i j Finset.univ (fun a => (T a).val)).symm
  rw [← (pool_laws T).2, he, affine_reconstruction]

/-- Padding into any larger coordinate space preserves one common encoder and linear part. -/
theorem simultaneous_upper_bound (hp : 0 < p) (hq : width p ≤ q) (r : ℕ) :
    ∃ (f : Gr p r → Vec q) (D : Vec q →ₗ[ℝ] Mat p) (c : ℕ → Mat p),
      ∀ n, Decodes n f D (c n) := by
  let k : Fin p := ⟨0, hp⟩
  have hdim : finrank ℝ (Slot k → ℝ) ≤ finrank ℝ (Vec q) := by
    rwa [finrank_pi, finrank_pi, slot_count, Fintype.card_fin]
  obtain ⟨u, hu⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨v, hv⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  refine ⟨fun P => u (pack k P.val P.property.1), (unpack k).comp v,
    fun n => single k k ((n : ℝ) * r), ?_⟩
  intro n T
  have vu : ∀ z, v (u z) = z := fun z => DFunLike.congr_fun hv z
  rw [← map_sum, LinearMap.comp_apply, vu]
  exact packed_sum k T

/-- A sharp coordinate count for arbitrary deposits and exact affine readout. -/
theorem universal_affine_ledger_rank_iff (hr : 0 < r) (hp : r < p) (hn : 0 < N) :
    Ledger p r N q ↔ p * (p + 1) / 2 - 1 ≤ q := by
  constructor
  · rintro ⟨_, _, _, hd⟩
    exact affine_lower_bound hr hp hn hd
  · intro h
    obtain ⟨f, D, c, hc⟩ := simultaneous_upper_bound (by omega : 0 < p) h r
    exact ⟨f, D, c N, hc N⟩

/-- At the floor, the decoder has no invisible coordinates. -/
theorem minimal_decoder_rigidity (hr : 0 < r) (hp : r < p) (hn : 0 < N)
    (hq : q = width p) (hd : Decodes N e L b) :
    LinearMap.range L = directions p ∧ Function.Injective L := by
  have h := decoder_range hr hp hn hd
  have hk := L.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at hk
  have ht : finrank ℝ (directions p) = width p := symmetric_trace_r_dim_exact (by omega)
  have hm := Submodule.finrank_mono h
  exact ⟨(Submodule.eq_of_le_of_finrank_le h (by omega)).symm,
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))⟩

theorem minimal_code_unique (hr : 0 < r) (hp : r < p) (hn : 0 < N)
    (hq : q = width p) (hd : Decodes N e L b) (x y : Vec q)
    (h : L x + b = L y + b) : x = y :=
  (minimal_decoder_rigidity hr hp hn hq hd).2 (add_right_cancel h)

/-- Removing the count from the readout forces one more dimension, already
for just the empty pool and singletons sharing one decoder. -/
theorem hidden_count_lower (hr : 0 < r) (hp : r < p)
    (h0 : Decodes 0 e L b) (h1 : Decodes 1 e L b) : width p < q := by
  obtain ⟨f, _⟩ := grassmann_chart hr hp
  let P := f 0
  have hb : b = 0 := by simpa [pool] using h0 (fun _ => P)
  have hP : P.val ∈ LinearMap.range L := ⟨e P, by
    simpa [pool, hb] using h1 (fun _ => P)⟩
  have hlt : directions p < LinearMap.range L := by
    refine lt_iff_le_not_ge.mpr ⟨decoder_range hr hp (by decide) h1, ?_⟩
    intro hle
    have hz : P.val.trace = 0 := (hle hP).2
    rw [P.property.2.2] at hz
    exact (Nat.cast_ne_zero.mpr hr.ne') hz
  have h := (Submodule.finrank_lt_finrank_of_lt hlt).trans_le L.finrank_range_le
  rwa [symmetric_trace_r_dim_exact (by omega), finrank_pi, Fintype.card_fin] at h

theorem empty_pool_zero_width (p r : ℕ) : Ledger p r 0 0 := by
  exact ⟨fun _ => 0, 0, 0, fun T => by simp [pool]⟩

theorem zero_count_countermodel : Ledger 4 2 0 0 ∧ ¬ Ledger 4 2 1 0 := by
  refine ⟨empty_pool_zero_width _ _, ?_⟩
  rw [universal_affine_ledger_rank_iff (by decide) (by decide) (by decide)]
  decide

theorem plane_ledger_witness : Ledger 4 2 5 9 ∧ ¬ Ledger 4 2 5 8 := by
  simp only [universal_affine_ledger_rank_iff (r := 2) (p := 4) (N := 5)
    (by decide) (by decide) (by decide)]
  decide

theorem hyperplane_ledger_witness : Ledger 7 6 3 27 ∧ ¬ Ledger 7 6 3 26 := by
  simp only [universal_affine_ledger_rank_iff (r := 6) (p := 7) (N := 3)
    (by decide) (by decide) (by decide)]
  decide

/-! ## RP¹ and entrywise truncation toward zero -/

def line (t : ℝ) : Gr 2 1 :=
  chart ∅ 0 1 (by decide) (by simp) (by simp) rfl t

theorem slope_left_inverse (t : ℝ) : (line t).val 1 0 / (line t).val 0 0 = t :=
  read_slope ∅ 0 1 (by decide) (by simp) (by simp) rfl t

theorem line_injective : Function.Injective line :=
  Function.LeftInverse.injective (g := fun P : Gr 2 1 => P.val 1 0 / P.val 0 0)
    slope_left_inverse

theorem line_entries (t : ℝ) :
    (line t).val = !![1 / (1 + t^2), t / (1 + t^2);
      t / (1 + t^2), t^2 / (1 + t^2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [line, chart, plane, mask, block]

def inward (x : ℝ) : ℤ := if x < 0 then -⌊-x⌋ else ⌊x⌋

def code (scale : ℕ) (P : Gr p r) : Matrix (Fin p) (Fin p) ℤ :=
  Matrix.of fun i j => inward (scale * P.val i j)

/-- Two lines on opposite sides of the first axis share the very same integer bank entry. -/
theorem integer_quant_collision_witness :
    line (1/20000) ≠ line (-1/20000) ∧
    code 10000 (line (1/20000)) = !![9999, 0; 0, 0] ∧
    code 10000 (line (-1/20000)) = !![9999, 0; 0, 0] := by
  refine ⟨fun h => (by norm_num : (1:ℝ)/20000 ≠ -1/20000) (line_injective h), ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [code, line_entries, inward, Int.floor_eq_iff]

theorem integer_no_decoder :
    ¬ ∃ D : Matrix (Fin 2) (Fin 2) ℤ → Gr 2 1, ∀ P, D (code 10000 P) = P := by
  rintro ⟨D, hd⟩
  obtain ⟨hne, ha, hb⟩ := integer_quant_collision_witness
  exact hne ((hd _).symm.trans ((congrArg D (ha.trans hb.symm)).trans (hd _)))

/-- The real trace shortcut can lose a tick even for a known count of one.
The retained upper-triangle entries agree, but the omitted diagonals differ. -/
theorem rounded_trace_countermodel :
    code 10000 (line 3) = !![1000, 3000; 3000, 9000] ∧
    code 10000 (line (29999/10000)) = !![1000, 3000; 3000, 8999] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [code, line_entries, inward, Int.floor_eq_iff]

/-- A sum cannot identify the underlying tenants, even before quantization. -/
theorem pool_ambiguity :
    (line 1).val + (line (-1)).val = (line 2).val + (line (-1/2)).val ∧
    line 1 ≠ line 2 ∧ line 1 ≠ line (-1/2) := by
  refine ⟨?_, fun h => (by norm_num : (1:ℝ) ≠ 2) (line_injective h),
    fun h => (by norm_num : (1:ℝ) ≠ -1/2) (line_injective h)⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [line_entries]

end V8M08

#print axioms V8M08.range_rank
#print axioms V8M08.range_injective
#print axioms V8M08.mask_laws
#print axioms V8M08.block_square
#print axioms V8M08.padding
#print axioms V8M08.read_slope
#print axioms V8M08.grassmann_chart
#print axioms V8M08.countable_grassmann_obstruction
#print axioms V8M08.integer_ledger_obstruction
#print axioms V8M08.slot_count
#print axioms V8M08.blank_pack
#print axioms V8M08.affine_reconstruction
#print axioms V8M08.unpack_mem
#print axioms V8M08.unpack_injective
#print axioms V8M08.unpack_range
#print axioms V8M08.symmetric_trace_r_dim_exact
#print axioms V8M08.diagonal_swaps
#print axioms V8M08.off_diagonal_swaps
#print axioms V8M08.differences_force_directions
#print axioms V8M08.projector_difference_span
#print axioms V8M08.pool_laws
#print axioms V8M08.decoder_differences
#print axioms V8M08.decoder_range
#print axioms V8M08.affine_lower_bound
#print axioms V8M08.packed_sum
#print axioms V8M08.simultaneous_upper_bound
#print axioms V8M08.universal_affine_ledger_rank_iff
#print axioms V8M08.minimal_decoder_rigidity
#print axioms V8M08.minimal_code_unique
#print axioms V8M08.hidden_count_lower
#print axioms V8M08.empty_pool_zero_width
#print axioms V8M08.zero_count_countermodel
#print axioms V8M08.plane_ledger_witness
#print axioms V8M08.hyperplane_ledger_witness
#print axioms V8M08.slope_left_inverse
#print axioms V8M08.line_injective
#print axioms V8M08.line_entries
#print axioms V8M08.integer_quant_collision_witness
#print axioms V8M08.integer_no_decoder
#print axioms V8M08.rounded_trace_countermodel
#print axioms V8M08.pool_ambiguity
