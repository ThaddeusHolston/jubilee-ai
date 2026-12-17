import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Fixed-route K-LoRA stacks

The linear sum, the real energy guard and the rounded implementation have
different moduli. All frame estimates refer to the active set before transport.
The layer index runs from zero. A cost paid at i sees only gains strictly after i.
-/

set_option autoImplicit false
noncomputable section
namespace V7M12
open Finset
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {k : ℕ}

/-! ## GESB on one block, including all switches and exact cancellation -/

def energy (x : Fin k → H) : ℝ := ∑ i, ‖x i‖ ^ 2

def atten (e n : ℝ) : ℝ := if n ≤ e then 1 else e / n

def gesb (x : Fin k → H) : H :=
  atten (energy x) (‖∑ i, x i‖ ^ 2) • ∑ i, x i

theorem atten_spec {e n : ℝ} (he : 0 ≤ e) :
    0 ≤ atten e n ∧ atten e n ≤ 1 ∧ atten e n * n ≤ e ∧
      (atten e n < 1 → atten e n * n = e ∧ e < n) := by
  unfold atten
  split
  · rename_i h
    simp [h]
  · rename_i h
    have hn := he.trans_lt (lt_of_not_ge h)
    have hl : e / n ≤ 1 := (div_le_one hn).mpr (lt_of_not_ge h).le
    simp [div_nonneg he hn.le, hl, div_mul_cancel₀ _ hn.ne', lt_of_not_ge h]

omit [InnerProductSpace ℝ H] in
theorem sum_sq_bound (x : Fin k → H) :
    ‖∑ i, x i‖ ^ 2 ≤ (k : ℝ) * energy x := by
  have h := norm_sum_le (univ : Finset (Fin k)) x
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa [energy] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖x i‖)

theorem scaled_dist_sq (z w : H) (a b : ℝ) :
    ‖a • z - b • w‖ ^ 2 =
      a^2 * ‖z‖^2 - 2*a*b*⟪z,w⟫_ℝ + b^2 * ‖w‖^2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Scale the two endpoints by the opposite energies. The input distance
squared picks up exactly their product, without any division near zero. -/
theorem swapped_energy (x y : Fin k → H) :
    energy (fun i => energy y • x i - energy x • y i) =
      energy x * energy y * energy (fun i => x i - y i) := by
  let e := energy x
  let d := energy y
  change (∑ i, ‖d • x i - e • y i‖ ^ 2) = e * d * ∑ i, ‖x i - y i‖ ^ 2
  simp only [scaled_dist_sq]
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib,
    ← Finset.mul_sum]
  change d^2 * e - 2*d*e*(∑ i, ⟪x i,y i⟫_ℝ) + e^2 * d =
    e*d*(e - 2*(∑ i, ⟪x i,y i⟫_ℝ) + d)
  ring

/-- A scalar comparison with two available chord bounds. -/
theorem atten_chord {e d A B c T : ℝ}
    (he : 0 ≤ e) (hd : 0 ≤ d) (hB : B ≤ (k : ℝ) * d) (ht : 0 ≤ T)
    (h1 : A - 2*c + B ≤ T)
    (h2 : d^2*A - 2*d*e*c + e^2*B ≤ e*d*T)
    (hab : atten d B ≤ atten e A) :
    (atten e A)^2*A - 2*atten e A*atten d B*c + (atten d B)^2*B ≤ T := by
  obtain ⟨ha, ha', hA, _⟩ := atten_spec (n := A) he
  obtain ⟨hb, hb', _, hb1⟩ := atten_spec (n := B) hd
  have hh := mul_le_mul_of_nonneg_right
    (show atten e A * atten d B ≤ 1 by nlinarith) ht
  by_cases h : atten d B = atten e A
  · rw [h] at hh ⊢
    linarith only [hh, mul_le_mul_of_nonneg_left h1 (sq_nonneg (atten e A))]
  obtain ⟨hbB, hlt⟩ := hb1 ((lt_of_le_of_ne hab h).trans_le ha')
  rcases le_total e d with hed | hde
  · have hs := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab)
      (sub_nonpos.mpr (hA.trans (hed.trans hbB.ge)))
    linarith only [hh, hs, mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hb)]
  · have dp : 0 < d := by
      by_contra! hzero
      have eq := le_antisymm hzero hd
      rw [eq, mul_zero] at hB
      linarith
    have ed := mul_pos (dp.trans_le hde) dp
    have hu := mul_le_mul hab hde hd ha
    have hv : d * (atten e A * A) ≤ e * (atten d B * B) := by
      rw [hbB, mul_comm e]
      exact mul_le_mul_of_nonneg_left hA hd
    have hs := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
    apply le_of_mul_le_mul_left _ ed
    linarith only [hs, mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hb),
      mul_le_mul_of_nonneg_left hh ed.le]

theorem gesb_ordered (x y : Fin k → H)
    (h : atten (energy y) (‖∑ i, y i‖^2) ≤ atten (energy x) (‖∑ i, x i‖^2)) :
    ‖gesb x - gesb y‖ ^ 2 ≤ (k : ℝ) * energy (fun i => x i - y i) := by
  rw [gesb, gesb, scaled_dist_sq]
  refine atten_chord (by unfold energy; positivity) (by unfold energy; positivity)
    (sum_sq_bound y) (by unfold energy; positivity) ?_ ?_ h
  · simpa only [sum_sub_distrib, norm_sub_sq_real] using sum_sq_bound (fun i => x i - y i)
  · have u := sum_sq_bound (fun i => energy y • x i - energy x • y i)
    rw [sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, scaled_dist_sq,
      swapped_energy] at u
    linarith only [u]

/-- The global bound holds even if the segment crosses the switch surface.
No differentiability premise and no minimum energy are needed. -/
theorem gesb_global_sq (x y : Fin k → H) :
    ‖gesb x - gesb y‖^2 ≤ (k : ℝ) * energy (fun i => x i - y i) := by
  rcases le_total (atten (energy y) (‖∑ i, y i‖^2))
      (atten (energy x) (‖∑ i, x i‖^2)) with h | h
  · exact gesb_ordered x y h
  · have u := gesb_ordered y x h
    simp only [energy, norm_sub_rev (y _) (x _), norm_sub_rev (gesb y) (gesb x)] at u
    exact u

/-- Input radius may include both endpoint quantization errors.
The two final decode errors are charged separately. -/
theorem gesb_global_lip_tube (x y : Fin k → H) (u v : H) {r p q : ℝ}
    (hr : 0 ≤ r) (hxy : energy (fun i => x i - y i) ≤ r^2)
    (hu : ‖u - gesb x‖ ≤ p) (hv : ‖v - gesb y‖ ≤ q) :
    ‖u - v‖ ≤ Real.sqrt k * r + p + q := by
  have hs := (gesb_global_sq x y).trans (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg k))
  have hh : ‖gesb x - gesb y‖ ≤ Real.sqrt k * r := by
    have hh' : (Real.sqrt k * r)^2 = (k : ℝ) * r^2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    nlinarith only [hs, hh', show 0 ≤ Real.sqrt k * r by positivity]
  rw [norm_sub_rev] at hv
  have h₁ := dist_triangle u (gesb x) v
  have h₂ := dist_triangle (gesb x) (gesb y) v
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h₁ h₂
  linarith only [h₁, h₂, hu, hv, hh]

/-- In mean/deviation coordinates the attenuated radial differential has
one squared slack. w is transverse mean speed, t is the deviation/mean ratio. -/
theorem gesb_differential_slack (t a b w : ℝ) :
    (1+t^2)^2 * (a^2+b^2+w^2) -
      (((1-t^2)*a + 2*t*b)^2 + (1+t^2)^2*w^2) = (2*t*a - (1-t^2)*b)^2 := by
  ring

theorem gesb_differential_bound {t K : ℝ} (h : 1+t^2 ≤ K) (a b w : ℝ) :
    ((1-t^2)*a + 2*t*b)^2 + (1+t^2)^2*w^2 ≤ K^2*(a^2+b^2+w^2) := by
  have hp := pow_le_pow_left₀ (by positivity) h 2
  linarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ a^2+b^2+w^2 by positivity),
    gesb_differential_slack t a b w, sq_nonneg (2*t*a - (1-t^2)*b)]

/-- Add one to each entry of a zero-sum background. The second endpoint
lies exactly on the switch. This realizes the sharp squared constant at every width. -/
theorem gesb_sharp_witness (m : ℕ) :
    ∃ x y : Fin (m+1) → ℝ, 0 < energy (fun i => x i - y i) ∧
      ‖gesb x - gesb y‖^2 = ((m+1 : ℕ) : ℝ) * energy (fun i => x i - y i) := by
  let x : Fin (m+1) → ℝ := fun i => 1 - if i = 0 then ((m : ℝ)+1) else 0
  let y : Fin (m+1) → ℝ := fun i => 2 - if i = 0 then ((m : ℝ)+1) else 0
  have hx : ∑ i, x i = 0 := by simp [x, sum_sub_distrib]
  have hy : ∑ i, y i = (m : ℝ)+1 := by simp [y, sum_sub_distrib]; ring
  have hd : energy (fun i => x i - y i) = (m : ℝ)+1 := by
    simp [energy, x, y, sub_sub_sub_cancel_right]
    norm_num
  have hp (i : Fin (m+1)) :
      ‖y i‖^2 = 4 + if i = 0 then (1-(m : ℝ))^2 - 4 else 0 := by
    by_cases h : i = 0 <;> simp [y, h, Real.norm_eq_abs, sq_abs] <;> ring
  have he : energy y = ‖∑ i, y i‖^2 := by
    rw [hy]
    simp only [energy, hp, sum_add_distrib]
    simp [Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨x, y, hd.symm ▸ (by positivity : 0 < (m : ℝ)+1), ?_⟩
  rw [gesb, gesb, hx, smul_zero, he, atten, ite_eq_left le_rfl, one_smul, hy, hd]
  simp [sq]
  ring

/-! ## Two-sided block interference

Take vᵢ to be the orthogonal projection of an input difference onto the ith
right span and uᵢ its mapped left contribution. This allows unequal ranks.
The overlap tests use the actual vectors and follow from principal cosine caps.
-/

def band (n : ℕ) (μ : ℝ) : ℝ := 1 + ((n : ℝ) - 1) * μ

def coherent (μ : ℝ) (u : Fin k → H) : Prop :=
  ∀ i j, i ≠ j → |⟪u i, u j⟫_ℝ| ≤ μ * (‖u i‖ * ‖u j‖)

theorem band_nonneg (hk : 1 ≤ k) {μ : ℝ} (hm : 0 ≤ μ) : 0 ≤ band k μ := by
  have ht : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr ht) hm)

theorem gram_gershgorin {μ : ℝ} (hm : 0 ≤ μ) (u : Fin k → H) (hc : coherent μ u) :
    ‖∑ i, u i‖ ^ 2 ≤ band k μ * energy u := by
  have hp (i j : Fin k) : ⟪u i, u j⟫_ℝ ≤
      (if i = j then (1-μ)*‖u i‖^2 else 0) + μ * (‖u i‖ * ‖u j‖) := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
      exact le_of_eq (by ring)
    · rw [ite_eq_right h, zero_add]
      exact (le_abs_self _).trans (hc i j h)
  have hcs : (∑ i, ‖u i‖)^2 ≤ (k : ℝ) * energy u := by
    simpa [energy] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖u i‖)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]
  calc
    _ ≤ ∑ i, ∑ j, ((if i = j then (1-μ)*‖u i‖^2 else 0) + μ * (‖u i‖ * ‖u j‖)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hp i j
    _ = (1-μ)*energy u + μ * (∑ i, ‖u i‖)^2 := by
      simp only [energy, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← Finset.mul_sum,
        ← Finset.sum_mul, sq]
    _ ≤ _ := by
      unfold band
      linarith only [mul_le_mul_of_nonneg_left hcs hm]

theorem projection_energy (hk : 1 ≤ k) {μ : ℝ} (hm : 0 ≤ μ) (x : H) (v : Fin k → H)
    (hc : coherent μ v) (hp : ∀ i, ⟪v i, x⟫_ℝ = ‖v i‖^2) :
    energy v ≤ band k μ * ‖x‖^2 := by
  have h : energy v ≤ ‖∑ i, v i‖ * ‖x‖ := by
    simpa only [sum_inner, hp, energy] using real_inner_le_norm (∑ i, v i) x
  have h0 : 0 ≤ energy v := by unfold energy; positivity
  by_cases hz : energy v = 0
  · rw [hz]
    exact mul_nonneg (band_nonneg hk hm) (sq_nonneg _)
  have hs := pow_le_pow_left₀ h0 h 2
  rw [mul_pow] at hs
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne h0 (Ne.symm hz))
  linarith only [hs, mul_le_mul_of_nonneg_right (gram_gershgorin hm v hc) (sq_nonneg ‖x‖)]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

omit [InnerProductSpace ℝ H] in
theorem mapped_energy (hk : 1 ≤ k) {ν s : ℝ} (hn : 0 ≤ ν)
    (x : G) (v : Fin k → G) (u : Fin k → H) (hv : coherent ν v)
    (hp : ∀ i, ⟪v i, x⟫_ℝ = ‖v i‖^2) (hs : ∀ i, ‖u i‖ ≤ s * ‖v i‖) :
    energy u ≤ s^2 * (band k ν * ‖x‖^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (projection_energy hk hn x v hv hp) (sq_nonneg s))
  unfold energy
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hs i) 2

theorem two_sided_interference (hk : 1 ≤ k) {μ ν s : ℝ} (hm : 0 ≤ μ) (hn : 0 ≤ ν)
    (x : G) (v : Fin k → G) (u : Fin k → H) (hv : coherent ν v) (hu : coherent μ u)
    (hp : ∀ i, ⟪v i, x⟫_ℝ = ‖v i‖^2) (hs : ∀ i, ‖u i‖ ≤ s * ‖v i‖) :
    ‖∑ i, u i‖^2 ≤ s^2 * band k μ * band k ν * ‖x‖^2 := by
  refine (gram_gershgorin hm u hu).trans ?_
  exact (mul_le_mul_of_nonneg_left (mapped_energy hk hn x v u hv hp hs)
    (band_nonneg hk hm)).trans_eq (by ring)

theorem polar_no_interference (hk : 1 ≤ k) {s : ℝ}
    (x : G) (v : Fin k → G) (u : Fin k → H) (hv : coherent 0 v) (hu : coherent 0 u)
    (hp : ∀ i, ⟪v i, x⟫_ℝ = ‖v i‖^2) (hs : ∀ i, ‖u i‖ ≤ s * ‖v i‖) :
    ‖∑ i, u i‖^2 ≤ s^2 * ‖x‖^2 ∧ gesb u = ∑ i, u i := by
  have h : ‖∑ i, u i‖^2 ≤ energy u := by
    simpa [band] using gram_gershgorin le_rfl u hu
  exact ⟨by simpa [band] using two_sided_interference hk le_rfl le_rfl x v u hv hu hp hs,
    by rw [gesb, atten, ite_eq_left h, one_smul]⟩

/-- An untransported energy guard has a different two-input estimate. -/
theorem gesb_mapped_sq (hk : 1 ≤ k) {ν s : ℝ} (hn : 0 ≤ ν)
    (x : G) (v : Fin k → G) (u w : Fin k → H) (hv : coherent ν v)
    (hp : ∀ i, ⟪v i, x⟫_ℝ = ‖v i‖^2) (hs : ∀ i, ‖u i - w i‖ ≤ s * ‖v i‖) :
    ‖gesb u - gesb w‖^2 ≤ (k : ℝ) * (s^2 * (band k ν * ‖x‖^2)) :=
  (gesb_global_sq u w).trans (mul_le_mul_of_nonneg_left
    (mapped_energy hk hn x v (fun i => u i - w i) hv hp hs) (Nat.cast_nonneg _))

/-! ## Real rank-one extremizers with a common axis and private coordinates -/

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Option (Fin n))

def frame (μ : ℝ) (i : Fin k) : Ambient k :=
  EuclideanSpace.single none (Real.sqrt μ) +
  EuclideanSpace.single (some i) (Real.sqrt (1-μ))

def axis (n : ℕ) (μ : ℝ) : Ambient n := ∑ i, frame μ i

def bank (s μ ν : ℝ) (x : Ambient k) : Ambient k :=
  ∑ i : Fin k, (s * ⟪frame ν i, x⟫_ℝ) • frame μ i

theorem frame_gram {μ : ℝ} (hm : μ ∈ Set.Icc (0 : ℝ) 1) (i j : Fin k) :
    ⟪frame μ i, frame μ j⟫_ℝ = μ + if i = j then 1-μ else 0 := by
  simp only [frame, inner_add_left, inner_add_right, EuclideanSpace.inner_single_left,
    conj_trivial, PiLp.single_apply]
  by_cases h : i = j
  · subst j
    simp [← sq, Real.sq_sqrt hm.1, Real.sq_sqrt (sub_nonneg.mpr hm.2)]
  · simp [h, ← sq, Real.sq_sqrt hm.1]

theorem axis_response {μ : ℝ} (hm : μ ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) :
    ⟪frame μ i, axis k μ⟫_ℝ = band k μ := by
  simp [axis, inner_sum, frame_gram hm, sum_add_distrib, band]
  ring

theorem axis_energy (n : ℕ) {μ : ℝ} (hm : μ ∈ Set.Icc (0 : ℝ) 1) :
    ‖axis n μ‖^2 = (n : ℝ) * band n μ := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; unfold axis
  rw [sum_inner]
  simp [axis_response hm]

theorem bank_on_axis {ν : ℝ} (hn : ν ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (s μ t : ℝ) :
    bank s μ ν (t • axis n ν) = (s * band n ν * t) • axis n μ := by
  unfold bank
  simp only [real_inner_smul_right, axis_response hn]
  rw [axis, Finset.smul_sum]
  exact sum_congr rfl fun i _ => by rw [show s*(t*band n ν) = s*band n ν*t by ring]

/-- Distinct left and right correlations may simultaneously saturate the
product. Zero correlations also realize the ideal polar gain. -/
theorem two_sided_interference_attained (n : ℕ) {μ ν : ℝ}
    (hm : μ ∈ Set.Icc (0 : ℝ) 1) (hn : ν ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    ‖bank s μ ν (axis n ν)‖^2 = s^2 * band n μ * band n ν * ‖axis n ν‖^2 := by
  have h := bank_on_axis hn n s μ 1
  rw [one_smul, mul_one] at h
  rw [h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, axis_energy n hm, axis_energy n hn]
  ring

theorem polar_witness_50 :
    ‖axis 50 0‖^2 = 50 ∧ ‖bank (1/2) 0 0 (axis 50 0)‖^2 = 25/2 := by
  have h : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [two_sided_interference_attained 50 h h, axis_energy 50 h]
  norm_num [band]

/-! ## Time-ordered propagation and equality -/

def gain (K : ℕ → ℕ) (L s μ : ℕ → ℝ) (j : ℕ) : ℝ :=
  L j * s j * band (K j) (μ j)

def envelope (g c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, c i * ∏ j ∈ Ico (i+1) n, g j

theorem envelope_succ (g c : ℕ → ℝ) (n : ℕ) :
    envelope g c (n+1) = g n * envelope g c n + c n := by
  unfold envelope
  rw [sum_range_succ, Ico_self, prod_empty, mul_one, Finset.mul_sum]
  refine congrArg (· + c n) (sum_congr rfl fun i hi => ?_)
  rw [prod_Ico_succ_top (Nat.succ_le_of_lt (mem_range.mp hi))]
  ring

/-- Also covers an initial error, a residual bypass or a separately
certified guard by inserting its actual full transition modulus in g. -/
theorem propagate (g c e : ℕ → ℝ) (n : ℕ)
    (hg : ∀ i < n, 0 ≤ g i) (hs : ∀ i < n, e (i+1) ≤ g i * e i + c i) :
    e n ≤ e 0 * (∏ j ∈ range n, g j) + envelope g c n := by
  induction n with
  | zero => simp [envelope]
  | succ n ih =>
    have h := ih (fun i hi => hg i (Nat.lt_succ_of_lt hi))
      (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    rw [prod_range_succ, envelope_succ]
    linarith only [hs n (Nat.lt_succ_self n),
      mul_le_mul_of_nonneg_left h (hg n (Nat.lt_succ_self n))]

/-- One step on the serial path. The frozen outer map contributes L, and
the independently bounded same-input discrepancy contributes c. -/
theorem layer_step (hk : 1 ≤ k) {μ L s c : ℝ}
    (hm : 0 ≤ μ) (hl : 0 ≤ L) (hs : 0 ≤ s)
    (x : G) (v : Fin k → G) (u : Fin k → H) (hv : coherent μ v) (hu : coherent μ u)
    (hp : ∀ i, ⟪v i, x⟫_ℝ = ‖v i‖^2) (hb : ∀ i, ‖u i‖ ≤ s * ‖v i‖)
    {next : ℝ} (h : next ≤ L * ‖∑ i, u i‖ + c) :
    next ≤ L * s * band k μ * ‖x‖ + c := by
  have hsq := two_sided_interference hk hm hm x v u hv hu hp hb
  have hn := band_nonneg hk hm
  have hle : ‖∑ i, u i‖ ≤ s * band k μ * ‖x‖ := by
    have hsq' : ‖∑ i, u i‖^2 ≤ (s * band k μ * ‖x‖)^2 := by
      linarith only [hsq]
    nlinarith only [hsq', show 0 ≤ s * band k μ * ‖x‖ by positivity]
  linarith only [h, mul_le_mul_of_nonneg_left hle hl]

theorem gain_nonneg (K : ℕ → ℕ) (L s μ : ℕ → ℝ) {i : ℕ}
    (h : 1 ≤ K i ∧ 0 ≤ L i ∧ 0 ≤ s i ∧ 0 ≤ μ i) : 0 ≤ gain K L s μ i :=
  mul_nonneg (mul_nonneg h.2.1 h.2.2.1) (band_nonneg h.1 h.2.2.2)

/-- The exact closed form is a sum of costs times strict suffix products.
No division by a layer gain is used, so a zero layer resets earlier errors. -/
theorem stacked_klora_envelope_closed_form (K : ℕ → ℕ) (L s μ c e : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, 1 ≤ K i ∧ 0 ≤ L i ∧ 0 ≤ s i ∧ 0 ≤ μ i)
    (h0 : e 0 = 0) (hs : ∀ i < n, e (i+1) ≤ gain K L s μ i * e i + c i) :
    e n ≤ ∑ i ∈ range n, c i * ∏ j ∈ Ico (i+1) n,
      L j * s j * (1 + ((K j : ℝ)-1) * μ j) := by
  have u := propagate _ _ _ n (fun i hi => gain_nonneg K L s μ (h i hi)) hs
  rwa [h0, zero_mul, zero_add] at u

/-- Upper equals lower over nonnegative trajectories under the scalar budgets. -/
theorem envelope_isGreatest (g c : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    IsGreatest {z : ℝ | ∃ e : ℕ → ℝ, e 0 = 0 ∧ (∀ i, 0 ≤ e i) ∧
      (∀ i, e (i+1) ≤ g i * e i + c i) ∧ z = e n} (envelope g c n) := by
  constructor
  · refine ⟨envelope g c, by simp [envelope], ?_, fun i => (envelope_succ g c i).le, rfl⟩
    intro i
    exact sum_nonneg fun j _ => mul_nonneg (hc j) (prod_nonneg fun a _ => hg a)
  · rintro z ⟨e, he, _, hs, rfl⟩
    simpa [he] using propagate g c e n (fun i _ => hg i) (fun i _ => hs i)

/-- Every depth, with actual aligned rank-one maps and injected costs. -/
theorem aligned_affine_stack (n : ℕ) {μ : ℝ} (hm : μ ∈ Set.Icc (0 : ℝ) 1)
    (s c : ℕ → ℝ) :
    let a := axis n μ
    let t := envelope (fun j => s j * band n μ) c
    t 0 • a = 0 ∧ ∀ i, bank (s i) μ μ (t i • a) + c i • a = t (i+1) • a := by
  intro a t
  refine ⟨by simp [t, envelope], ?_⟩
  intro i
  rw [bank_on_axis hm, ← add_smul, show t (i+1) = s i * band n μ * t i + c i from
    envelope_succ _ _ _]

theorem aligned_24layer_blowup_witness :
    let a := axis 10 (3/10)
    let T : Ambient 10 → Ambient 10 := bank (1/2) (3/10) (3/10)
    ‖a‖^2 = 37 ∧ (∀ n : ℕ, T^[n] a = ((37/20 : ℝ)^n) • a) ∧
      (10 : ℝ)^6 * ‖a‖ < ‖T^[24] a‖ ∧ ((1/2 : ℝ)^24 < 1) := by
  intro a T
  have hm : (3/10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have ha : ‖a‖^2 = 37 := by rw [axis_energy 10 hm]; norm_num [band]
  have hit (n : ℕ) : T^[n] a = ((37/20 : ℝ)^n) • a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold T a
      rw [bank_on_axis hm, pow_succ']
      norm_num [band]
  refine ⟨ha, hit, ?_, by norm_num⟩
  rw [hit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_lt_mul_of_pos_right (by norm_num) (by nlinarith [norm_nonneg a])

/-- Without a fixed route, a single constant residual can jump across zero. -/
theorem gate_jump_obstruction :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |(if 0 < x then (1 : ℝ) else 0) - 0| ≤ C * |x-0| := by
  rintro ⟨C, hC, h⟩
  have hp : 0 < C+1 := by linarith
  have hx := one_div_pos.mpr hp
  have hu := h (1/(C+1))
  rw [ite_eq_left hx, sub_zero, sub_zero, abs_one, abs_of_pos hx, ← mul_div_assoc,
    mul_one, le_div_iff₀ hp] at hu
  linarith

/-! ## Priority arbitration and exact-Z reservations

Identifiers index immutable records. A is the set of BASE-active non-safety
IDs. A safety veto bypasses this entire path. Re-elect after each deletion.
-/

structure Route where
  lane : ℕ → ℕ
  scope : ℕ → Option ℕ
  tier : ℕ → ℕ

def beats (r : Route) (j i : ℕ) : Bool :=
  r.lane j == r.lane i && (r.scope i).isSome && r.scope i == r.scope j &&
  (r.tier j > r.tier i || (r.tier j == r.tier i && j < i))

def arbitrate (r : Route) (veto : Bool) (A : Finset ℕ) : Finset ℕ :=
  if veto then ∅ else A.filter fun i => ∀ j ∈ A, beats r j i = false

def coherence (pair : ℕ → ℕ → NNReal) (A : Finset ℕ) : NNReal :=
  (A ×ˢ A).sup fun p => if p.1 = p.2 then 0 else pair p.1 p.2

theorem veto_bypass (r : Route) (A : Finset ℕ) : arbitrate r true A = ∅ := rfl

theorem winners_subset (r : Route) (veto : Bool) (A : Finset ℕ) :
    arbitrate r veto A ⊆ A := by
  cases veto
  · exact filter_subset _ _
  · exact empty_subset _

/-- This compares one election to all its candidates, never two elections
on different candidate sets. The pair scores must use the same frames. -/
theorem arbitrated_coherence_monotone (r : Route) (veto : Bool)
    (A : Finset ℕ) (pair : ℕ → ℕ → NNReal) :
    coherence pair (arbitrate r veto A) ≤ coherence pair A ∧
    (arbitrate r veto A).card ≤ A.card := by
  have h := winners_subset r veto A
  exact ⟨Finset.sup_mono (product_subset_product h h), card_le_card h⟩

theorem survivor_order_invariant {α : Type*} (r : Route) (b : Bool)
    (compile : Finset ℕ → α) {a c : List ℕ} (h : a.Perm c) :
    compile (arbitrate r b a.toFinset) = compile (arbitrate r b c.toFinset) := by
  have he : a.toFinset = c.toFinset := by
    ext i
    rw [List.mem_toFinset, List.mem_toFinset]
    exact h.mem_iff
  rw [he]

theorem survivor_hot_eq_cold {α : Type*} (r : Route) (b : Bool)
    (compile : Finset ℕ → α) (live del cold : Finset ℕ)
    (h : ∀ i, i ∈ cold ↔ i ∈ live ∧ i ∉ del) :
    compile (arbitrate r b (live \ del)) = compile (arbitrate r b cold) := by
  rw [show live \ del = cold from Finset.ext fun i => mem_sdiff.trans (h i).symm]

def demo : Route := ⟨fun _ => 0, fun i => if i < 3 then some 7 else none,
  fun i => if i = 0 then 1 else 2⟩

theorem priority_snapback :
    arbitrate demo false {0,1,2,3} = {1,3} ∧
    arbitrate demo false {0,2,3} = {2,3} ∧ arbitrate demo false {0,3} = {0,3} := by
  decide

/-- Reserve every possibly live record, including today's losing overrides.
This coordinate certificate bounds both the signed sum and the self energy. -/
theorem symL1_hereditary {A S : Finset ℕ} (h : S ⊆ A) (z : ℕ → ℤ) {cap : ℤ}
    (hc : ∑ i ∈ A, |z i| ≤ cap) :
    |∑ i ∈ S, z i| ≤ cap ∧ (∑ i ∈ S, z i ^ 2) ≤ cap ^ 2 := by
  have hh := (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => abs_nonneg (z i))).trans hc
  refine ⟨(Finset.abs_sum_le_sum_abs _ _).trans hh, ?_⟩
  have hu := sum_sq_le_sq_sum_of_nonneg (s := S) (f := fun i => |z i|)
    (fun i _ => abs_nonneg _)
  simp only [sq_abs] at hu
  exact hu.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hh 2)

/-- A sufficient block box for all re-elections and all summation prefixes.
N is recomputed from Z. E alone cannot bound N. -/
theorem gesb_z_block_guard {d : ℕ} (r : Route) (b : Bool) {A S : Finset ℕ}
    (h : S ⊆ A) (z : Fin d → ℕ → ℤ) (cap : Fin d → ℤ)
    (hc : ∀ j, ∑ i ∈ A, |z j i| ≤ cap j) :
    let W := arbitrate r b S
    (∑ j, (∑ i ∈ W, z j i)^2) ≤ ∑ j, (cap j)^2 ∧
    (∑ j, ∑ i ∈ W, (z j i)^2) ≤ ∑ j, (cap j)^2 := by
  intro W
  have hh (j : Fin d) := symL1_hereditary ((winners_subset r b S).trans h) (z j) (hc j)
  refine ⟨sum_le_sum fun j _ => ?_, sum_le_sum fun j _ => (hh j).2⟩
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh j).1 2

theorem cancellation_obstruction :
    let z : ℕ → ℤ := fun i => if i = 0 then 100 else -100
    |∑ i ∈ ({0,1} : Finset ℕ), z i| ≤ 50 ∧
      50 < |∑ i ∈ ({0} : Finset ℕ), z i| := by
  decide

/-! ## Foreign leakage and guarded stacks -/

/-- Here k counts only the foreign adapters. Test against a unit vector
in the target span, with output overlap at most μ. -/
theorem projected_interference (hk : 1 ≤ k) {μ ν s : ℝ} (hn : 0 ≤ ν)
    (x : G) (v : Fin k → G) (u : Fin k → H) (z : H) (hv : coherent ν v)
    (hp : ∀ i, ⟪v i, x⟫_ℝ = ‖v i‖^2) (hs : ∀ i, ‖u i‖ ≤ s * ‖v i‖)
    (hz : ∀ i, |⟪u i, z⟫_ℝ| ≤ μ * ‖u i‖) :
    ⟪∑ i, u i, z⟫_ℝ ^ 2 ≤ μ^2 * k * s^2 * band k ν * ‖x‖^2 := by
  rw [sum_inner]
  have ht : |∑ i, ⟪u i, z⟫_ℝ| ≤ μ * ∑ i, ‖u i‖ := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hz i)
  have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs, mul_pow] at h
  have hc : (∑ i, ‖u i‖)^2 ≤ (k : ℝ) * energy u := by
    simpa [energy] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖u i‖)
  have he := hc.trans (mul_le_mul_of_nonneg_left
    (mapped_energy hk hn x v u hv hp hs) (Nat.cast_nonneg k))
  linarith only [h, mul_le_mul_of_nonneg_left he (sq_nonneg μ)]

theorem projected_attained (n : ℕ) {μ ν : ℝ}
    (hm : μ ∈ Set.Icc (0 : ℝ) 1) (hn : ν ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    let u := fun i : Fin n => (s * ⟪frame ν i, axis n ν⟫_ℝ) • frame μ i.castSucc
    ⟪∑ i, u i, frame μ (Fin.last n)⟫_ℝ ^ 2 =
      μ^2 * n * s^2 * band n ν * ‖axis n ν‖^2 := by
  intro u
  rw [sum_inner, axis_energy n hn]
  simp [u, real_inner_smul_left, axis_response hn, frame_gram hm, Fin.castSucc_ne_last]
  ring

/-- Orthogonal transport on each entire guard block makes the real decoder
linear there. Quantization, decode and same-input discrepancies enter c. -/
theorem polar_gesb_stack (K : ℕ → ℕ) (L s c : ℕ → ℝ) (n : ℕ)
    (x : ℕ → G) (v : ∀ i, Fin (K i) → G) (u w : ∀ i, Fin (K i) → H)
    (h0 : x 0 = 0)
    (h : ∀ i < n, 1 ≤ K i ∧ 0 ≤ L i ∧ 0 ≤ s i)
    (frames : ∀ i < n, coherent 0 (v i) ∧ coherent 0 (u i) ∧ coherent 0 (w i) ∧
      coherent 0 (fun j => u i j - w i j))
    (proj : ∀ i < n, ∀ j, ⟪v i j, x i⟫_ℝ = ‖v i j‖^2)
    (core : ∀ i < n, ∀ j, ‖u i j - w i j‖ ≤ s i * ‖v i j‖)
    (step : ∀ i < n, ‖x (i+1)‖ ≤ L i * ‖gesb (u i) - gesb (w i)‖ + c i) :
    ‖x n‖ ≤ envelope (fun j => L j * s j) c n := by
  have linear {m : ℕ} (y : Fin m → H) (hy : coherent 0 y) : gesb y = ∑ j, y j := by
    have hu : ‖∑ j, y j‖^2 ≤ energy y := by
      simpa [band] using gram_gershgorin le_rfl y hy
    rw [gesb, atten, ite_eq_left hu, one_smul]
  have hs (i : ℕ) (hi : i < n) : ‖x (i+1)‖ ≤ L i * s i * ‖x i‖ + c i := by
    obtain ⟨hk, hl, ht⟩ := h i hi
    obtain ⟨hv, hu, hw, hd⟩ := frames i hi
    have hh := step i hi
    rw [linear _ hu, linear _ hw, ← sum_sub_distrib] at hh
    simpa [band] using layer_step hk le_rfl hl ht (x i) (v i)
      (fun j => u i j - w i j) hv hd (proj i hi) (core i hi) hh
  simpa [h0] using propagate (fun j => L j * s j) c (fun j => ‖x j‖) n
    (fun i hi => mul_nonneg (h i hi).2.1 (h i hi).2.2) hs

/-- Convert per-adapter Euclidean rounding radii into a two-endpoint tube.
For a d-coordinate block at scale Q, take δ = sqrt(d)/(2Q). -/
theorem gesb_rounding_tube (x y xq yq : Fin k → H) {δ r : ℝ}
    (hd : 0 ≤ δ) (hr : 0 ≤ r) (h : energy (fun i => x i - y i) ≤ r^2)
    (hx : ∀ i, ‖xq i - x i‖ ≤ δ) (hy : ∀ i, ‖yq i - y i‖ ≤ δ) :
    ‖gesb xq - gesb yq‖ ≤ Real.sqrt k * r + 2*k*δ := by
  have one (a b : Fin k → H) (ha : ∀ i, ‖a i - b i‖ ≤ δ) :
      ‖gesb a - gesb b‖ ≤ (k : ℝ)*δ := by
    have he : energy (fun i => a i - b i) ≤ (k : ℝ)*δ^2 := by
      simpa only [energy, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (ha i) 2))
    have hs := (gesb_global_sq a b).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k))
    nlinarith only [hs, show 0 ≤ (k : ℝ)*δ by positivity]
  linarith only [gesb_global_lip_tube x y _ _ hr h (one xq x hx) (one yq y hy)]

end V7M12

#print axioms V7M12.atten_spec
#print axioms V7M12.sum_sq_bound
#print axioms V7M12.scaled_dist_sq
#print axioms V7M12.swapped_energy
#print axioms V7M12.atten_chord
#print axioms V7M12.gesb_ordered
#print axioms V7M12.gesb_global_sq
#print axioms V7M12.gesb_global_lip_tube
#print axioms V7M12.gesb_differential_slack
#print axioms V7M12.gesb_differential_bound
#print axioms V7M12.gesb_sharp_witness
#print axioms V7M12.band_nonneg
#print axioms V7M12.gram_gershgorin
#print axioms V7M12.projection_energy
#print axioms V7M12.mapped_energy
#print axioms V7M12.two_sided_interference
#print axioms V7M12.polar_no_interference
#print axioms V7M12.gesb_mapped_sq
#print axioms V7M12.frame_gram
#print axioms V7M12.axis_response
#print axioms V7M12.axis_energy
#print axioms V7M12.bank_on_axis
#print axioms V7M12.two_sided_interference_attained
#print axioms V7M12.polar_witness_50
#print axioms V7M12.envelope_succ
#print axioms V7M12.propagate
#print axioms V7M12.layer_step
#print axioms V7M12.gain_nonneg
#print axioms V7M12.stacked_klora_envelope_closed_form
#print axioms V7M12.envelope_isGreatest
#print axioms V7M12.aligned_affine_stack
#print axioms V7M12.aligned_24layer_blowup_witness
#print axioms V7M12.gate_jump_obstruction
#print axioms V7M12.veto_bypass
#print axioms V7M12.winners_subset
#print axioms V7M12.arbitrated_coherence_monotone
#print axioms V7M12.survivor_order_invariant
#print axioms V7M12.survivor_hot_eq_cold
#print axioms V7M12.priority_snapback
#print axioms V7M12.symL1_hereditary
#print axioms V7M12.gesb_z_block_guard
#print axioms V7M12.cancellation_obstruction
#print axioms V7M12.projected_interference
#print axioms V7M12.projected_attained
#print axioms V7M12.polar_gesb_stack
#print axioms V7M12.gesb_rounding_tube
