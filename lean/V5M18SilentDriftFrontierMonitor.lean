import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! V5-M18. A stopped integer monitor, Gaussian testing and authority separation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal BigOperators
namespace M18

/- Joint Lebesgue density of the full independent Gaussian transcript. -/
variable {n : ℕ}

def joint (m : Fin n → ℝ) (v : ℝ≥0) (x : Fin n → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal (m i) v (x i)

theorem density_law (m : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∀ x, 0 < joint m v x) ∧ Integrable (joint m v) ∧ (∫ x, joint m v x) = 1 := by
  refine ⟨fun x => prod_pos (fun i _ => gaussianPDFReal_pos _ _ _ hv), ?_, ?_⟩
  · exact Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun i => gaussianPDFReal (m i) v) (fun i => integrable_gaussianPDFReal _ _)
  · unfold joint
    rw [integral_fintype_prod_volume_eq_prod (fun i => gaussianPDFReal (m i) v)]
    simp [integral_gaussianPDFReal_eq_one _ hv]

def score (m : ℝ) (v : ℝ≥0) (x : ℝ) := (m / v) * x - m^2 / (2 * v)

theorem scalar_score (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal m v x) - Real.log (gaussianPDFReal 0 v x) = score m v x := by
  have h : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  unfold gaussianPDFReal score
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp]
  ring

theorem score_mean (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x => gaussianPDFReal m v x * score m v x) ∧
    (∫ x, gaussianPDFReal m v x * score m v x) = m^2 / (2 * v) := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
    (memLp_id_gaussianReal (μ := m) (v := v) 1).integrable (by simp)
  have hs : Integrable (score m v) (gaussianReal m v) :=
    (hi.const_mul _).sub (integrable_const _)
  constructor
  · rw [gaussianReal_of_var_ne_zero _ hv,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)] at hs
    simpa only [toReal_gaussianPDF, smul_eq_mul] using hs
  · have h := integral_gaussianReal_eq_integral_smul (μ := m) (f := score m v) hv
    simp only [smul_eq_mul] at h
    rw [← h]
    unfold score
    rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
      integral_id_gaussianReal, integral_const]
    simp only [probReal_univ, one_smul]
    ring

theorem score_coordinate (m : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (i : Fin n) :
    Integrable (fun x => joint m v x * score (m i) v (x i)) ∧
    (∫ x, joint m v x * score (m i) v (x i)) = (m i)^2 / (2 * v) := by
  let f := fun (j : Fin n) (y : ℝ) => gaussianPDFReal (m j) v y *
    if j = i then score (m j) v y else 1
  have e : (fun x => joint m v x * score (m i) v (x i)) =
      (fun x : Fin n → ℝ => ∏ j, f j (x j)) := by
    funext x
    simp only [f, joint, prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte]
  rw [e]
  constructor
  · apply Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ)) (f := f)
    intro j
    by_cases h : j = i
    · simpa [f, h] using (score_mean (m i) hv).1
    · simpa [f, h] using integrable_gaussianPDFReal (m j) v
  · rw [integral_fintype_prod_volume_eq_prod f, prod_eq_single i]
    · simpa [f] using (score_mean (m i) hv).2
    · intro j _ h
      simp [f, h, integral_gaussianPDFReal_eq_one _ hv]
    · simp

def infoTerm {X : Type} (q p : X → ℝ) (x : X) := q x * Real.log (q x / p x)

theorem gaussian_information (m : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (infoTerm (joint m v) (joint 0 v)) ∧
    (∫ x, infoTerm (joint m v) (joint 0 v) x) = ∑ i, (m i)^2 / (2 * v) := by
  have e : infoTerm (joint m v) (joint 0 v) =
      fun x => ∑ i, joint m v x * score (m i) v (x i) := by
    funext x
    rw [infoTerm, Real.log_div ((density_law m hv).1 x).ne'
      ((density_law (0 : Fin n → ℝ) hv).1 x).ne', ← mul_sum]
    congr 1
    unfold joint
    rw [Real.log_prod (fun _ _ => (gaussianPDFReal_pos _ _ _ hv).ne'),
      Real.log_prod (fun _ _ => (gaussianPDFReal_pos _ _ _ hv).ne'), ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => scalar_score (m i) hv (x i)
  rw [e]
  have hi := fun (i : Fin n) (_ : i ∈ univ) => (score_coordinate m hv i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun i _ => (score_coordinate m hv i).2

def ramp (n : ℕ) (δ : ℝ) (i : Fin n) := δ * ((i.val : ℝ) + 1) / n
def cW (n : ℕ) : ℝ := ((n : ℝ) + 1) * (2 * n + 1) / (12 * n)

theorem ramp_energy (hn : 0 < n) (δ : ℝ) {σ : ℝ} (hs : 0 < σ) :
    (∑ i, ramp n δ i ^ 2 / (2 * σ^2)) = δ^2 * cW n / σ^2 := by
  have ss : ∀ k : ℕ, (∑ i ∈ range k, ((i : ℝ) + 1)^2) =
      (k : ℝ) * (k+1) * (2*k+1) / 6 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  calc
    _ = δ^2 / ((n : ℝ)^2 * (2 * σ^2)) * ∑ i : Fin n, ((i.val : ℝ) + 1)^2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by unfold ramp; ring
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1)^2), ss]
      unfold cW
      field_simp
      ring

/- The two supporting slopes in WaldActiveRoutingMinimax.decisionDPI,
   now integrated against general densities and randomized decisions. -/
section Decision
variable {X : Type} [MeasureSpace X] {q p f : X → ℝ}

def Test (f : X → ℝ) : Prop := Measurable f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1
def accept (p f : X → ℝ) : ℝ := ∫ x, p x * f x

theorem test_integrable (hp : Integrable p) (hf : Test f) :
    Integrable (fun x => p x * f x) :=
  hp.mul_bdd hf.1.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1]
    exact (hf.2 x).2)

theorem acceptance_bounds (hp : Integrable p) (hpos : ∀ x, 0 < p x)
    (h1 : (∫ x, p x) = 1) (hf : Test f) : 0 ≤ accept p f ∧ accept p f ≤ 1 := by
  refine ⟨integral_nonneg (fun x => mul_nonneg (hpos x).le (hf.2 x).1), ?_⟩
  exact (integral_mono (test_integrable hp hf) hp
    (fun x => mul_le_of_le_one_right (hpos x).le (hf.2 x).2)).trans h1.le

def credit (a b u w : ℝ) :=
  u * (Real.log a - Real.log b) + (1 + Real.log b) - (w * (a-b) + b)

theorem density_credit (hq : Integrable q) (hp : Integrable p)
    (hQ : ∀ x, 0 < q x) (hP : ∀ x, 0 < p x)
    (uq : (∫ x, q x) = 1) (up : (∫ x, p x) = 1)
    (hi : Integrable (infoTerm q p)) (hf : Test f)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    credit a b (accept q f) (accept p f) ≤ ∫ x, infoTerm q p x := by
  have l := ((test_integrable hq hf).mul_const (Real.log a - Real.log b))
  have r := hq.mul_const (1 + Real.log b)
  have s := (test_integrable hp hf).mul_const (a-b)
  have t := hp.mul_const b
  have h := integral_mono ((l.add r).sub (s.add t)) hi
  have point : ∀ x, (q x * f x * (Real.log a - Real.log b) + q x * (1 + Real.log b)) -
      (p x * f x * (a-b) + p x * b) ≤ infoTerm q p x := by
    intro x
    have aux (c : ℝ) (hc : 0 < c) :
        q x * (1 + Real.log c) - p x * c ≤ infoTerm q p x := by
      have z := Real.log_le_sub_one_of_pos (div_pos (mul_pos (hP x) hc) (hQ x))
      rw [Real.log_div (mul_pos (hP x) hc).ne' (hQ x).ne', Real.log_mul (hP x).ne' hc.ne'] at z
      have g := mul_le_mul_of_nonneg_left z (hQ x).le
      rw [mul_sub _ (p x * c / q x), mul_div_cancel₀ _ (hQ x).ne'] at g
      rw [infoTerm, Real.log_div (hQ x).ne' (hP x).ne']
      linarith only [g]
    linarith only [mul_le_mul_of_nonneg_right (aux a ha) (hf.2 x).1,
      mul_le_mul_of_nonneg_right (aux b hb) (sub_nonneg.mpr (hf.2 x).2)]
  specialize h point
  rw [integral_sub' (l.add r) (s.add t), integral_add' l r, integral_add' s t,
    integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const,
    uq, up, one_mul, one_mul] at h
  exact h

def kl (u α : ℝ) := u * Real.log (u/α) + (1-u) * Real.log ((1-u)/(1-α))

theorem level_credit {u w α K : ℝ} (hα : 0 < α) (hlt : α < 1)
    (hw : w ≤ α) (hu : α ≤ u) (hc : u ≤ 1)
    (h : ∀ a b : ℝ, 0 < a → 0 < b → credit a b u w ≤ K) : kl u α ≤ K := by
  have ha := div_pos (hα.trans_le hu) hα
  have h1 : 1 ≤ u/α := (one_le_div hα).mpr hu
  rcases hc.eq_or_lt with e|e
  · subst u
    by_contra! bad
    let b := min 1 ((kl 1 α - K) / 2)
    have hb : 0 < b := lt_min zero_lt_one (by linarith)
    have hb' : b ≤ (kl 1 α - K) / 2 := min_le_right _ _
    have bm : b ≤ 1 := min_le_left _ _
    have hm := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (bm.trans h1))
    have g := h _ _ ha hb
    unfold credit at g
    unfold kl at bad hb'
    have he : α * (1/α) = 1 := by field_simp
    linarith only [g, hm, he, hb', bad, mul_pos hα hb]
  · have hb := div_pos (sub_pos.mpr e) (sub_pos.mpr hlt)
    have h2 : (1-u)/(1-α) ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
    have g := h _ _ ha hb
    have hm := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (h2.trans h1))
    have e1 : α * (u/α) = u := by field_simp
    have e2 : (1-α) * ((1-u)/(1-α)) = 1-u :=
      mul_div_cancel₀ _ (sub_pos.mpr hlt).ne'
    unfold credit at g
    unfold kl
    linarith only [g, hm, e1, e2]

theorem le_cam_dual (hq : Integrable q) (hp : Integrable p) (hf : Test f) (price : ℝ) :
    accept q f - price * accept p f ≤ ∫ x, max (q x - price * p x) 0 := by
  unfold accept
  rw [← integral_const_mul, ← integral_sub (test_integrable hq hf)
    ((test_integrable hp hf).const_mul price)]
  apply integral_mono ((test_integrable hq hf).sub ((test_integrable hp hf).const_mul price))
    ((hq.sub (hp.const_mul price)).sup (integrable_zero _ _ _))
  intro x
  change q x * f x - price * (p x * f x) ≤ max (q x - price * p x) 0
  rw [← mul_assoc, ← sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (hf.2 x).1).trans
    (mul_le_of_le_one_right (le_max_right _ _) (hf.2 x).2)

end Decision

theorem gaussian_ceiling (hn : 0 < n) (δ : ℝ) {σ α : ℝ} (hs : 0 < σ)
    (hα : 0 < α) (hlt : α < 1) {f : (Fin n → ℝ) → ℝ} (hf : Test f)
    (size : accept (joint 0 ⟨σ^2, sq_nonneg σ⟩) f ≤ α)
    (power : α ≤ accept (joint (ramp n δ) ⟨σ^2, sq_nonneg σ⟩) f) :
    kl (accept (joint (ramp n δ) ⟨σ^2, sq_nonneg σ⟩) f) α ≤ δ^2 * cW n / σ^2 := by
  let v : ℝ≥0 := ⟨σ^2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have e : σ^2 = 0 := congrArg (fun z : ℝ≥0 => (z : ℝ)) h
    exact (pow_ne_zero _ hs.ne') e
  obtain ⟨hQ,hq,uq⟩ := density_law (ramp n δ) hv
  obtain ⟨hP,hp,up⟩ := density_law (0 : Fin n → ℝ) hv
  obtain ⟨hi,e⟩ := gaussian_information (ramp n δ) hv
  apply level_credit hα hlt size power (acceptance_bounds hq hQ uq hf).2
  intro a b ha hb
  exact (density_credit hq hp hQ hP uq up hi hf ha hb).trans
    (e.trans (ramp_energy hn δ hs)).le

theorem below_level_failure : 0 < kl 0 (1/2) := by
  norm_num [kl]
  exact Real.log_pos (by norm_num)

/- Active stake, scaled idle cash and common denominator. Release requests are
   functions only of the reversed past. Excess requests are clipped to cash. -/
structure Pot where
  active : ℕ
  idle : ℕ
  scale : ℕ
  deriving DecidableEq

def initial (u : ℕ) : Pot := ⟨0, u, 1⟩
def wealth (s : Pot) : ℝ := ((s.active : ℝ) + s.idle) / s.scale
def crossed (k : ℕ) (s : Pot) : Prop := k * s.scale ≤ s.active + s.idle
instance (k : ℕ) (s : Pot) : Decidable (crossed k s) := by
  unfold crossed
  infer_instance

def step (s : Pot) (r : ℕ) (bit : Bool) : Pot :=
  let z := min s.idle (r * s.scale)
  ⟨(if bit then 5 else 3) * (s.active + z), 4 * (s.idle - z), 4 * s.scale⟩

abbrev Schedule := List Bool → ℕ

theorem quarter_transfer (s : Pot) (hs : 0 < s.scale) (r : ℕ)
    {p q : ℝ} (h : p ≤ q) :
    p * wealth (step s r true) + q * wealth (step s r false) ≤ (p+q) * wealth s := by
  let z := min s.idle (r * s.scale)
  have h0 : 0 < (s.scale : ℝ) := by exact_mod_cast hs
  simp only [wealth, step, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat]
  rw [Nat.cast_sub (min_le_left s.idle (r * s.scale))]
  field_simp
  have g := mul_le_mul_of_nonneg_right h (show 0 ≤ (s.active : ℝ) + z by positivity)
  dsimp [z] at g
  linarith only [g]

section Stopping
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
abbrev Tree (Ω : Type) := List Bool → Set Ω

/-- Cylinder masses split at every prefix, including after arbitrary dependence.
    Inequalities allow loss of mass to censoring. -/
def Envelope (C : Tree Ω) : Prop := ∀ h,
  P.real (C (true :: h)) ≤ P.real (C (false :: h)) ∧
  P.real (C (true :: h)) + P.real (C (false :: h)) ≤ P.real (C h)

def hit (C : Tree Ω) (R : Schedule) (k : ℕ) : ℕ → List Bool → Pot → Set Ω
  | 0, h, s => if crossed k s then C h else ∅
  | n+1, h, s => if crossed k s then C h else
      hit C R k n (true :: h) (step s (R h) true) ∪
      hit C R k n (false :: h) (step s (R h) false)

omit [MeasurableSpace Ω] in
theorem hit_mono (C : Tree Ω) (R : Schedule) (k : ℕ) (h : List Bool) (s : Pot) :
    Monotone (fun n => hit C R k n h s) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s h with
  | zero => by_cases e : crossed k s <;> simp [hit, e]
  | succ n ih =>
    conv_lhs => rw [hit]
    conv_rhs => rw [hit]
    split
    · exact le_rfl
    · exact Set.union_subset_union (ih _ _) (ih _ _)

theorem stopped_bound {C : Tree Ω} (hC : Envelope P C) (R : Schedule) (k n : ℕ)
    (h : List Bool) (s : Pot) (hs : 0 < s.scale) :
    P.real (hit C R k n h s) * k ≤ P.real (C h) * wealth s := by
  have cash : ∀ (h : List Bool) (s : Pot), 0 < s.scale → crossed k s →
      P.real (C h) * k ≤ P.real (C h) * wealth s := by
    intro g t ht e
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    apply (le_div_iff₀ (by exact_mod_cast ht : 0 < (t.scale : ℝ))).mpr
    unfold crossed at e
    exact_mod_cast e
  induction n generalizing h s with
  | zero =>
    rw [hit]
    split
    · exact cash _ _ hs ‹_›
    · rw [measureReal_empty, zero_mul]
      exact mul_nonneg measureReal_nonneg (by unfold wealth; positivity)
  | succ n ih =>
    rw [hit]
    split
    · exact cash _ _ hs ‹_›
    · refine (mul_le_mul_of_nonneg_right (measureReal_union_le _ _) (Nat.cast_nonneg k)).trans ?_
      rw [add_mul]
      have st : 0 < 4 * s.scale := by omega
      exact (add_le_add (ih _ _ st) (ih _ _ st)).trans
        ((quarter_transfer s hs (R h) (hC h).1).trans
          (mul_le_mul_of_nonneg_right (hC h).2 (by unfold wealth; positivity)))

def ever (C : Tree Ω) (R : Schedule) (k u : ℕ) :=
  ⋃ n, hit C R k n [] (initial u)

theorem anytime_bound [IsFiniteMeasure P] {C : Tree Ω} (hC : Envelope P C) (R : Schedule)
    (k u : ℕ) (hk : 0 < k) :
    P (ever C R k u) ≤ ENNReal.ofReal (P.real (C []) * (u / (k : ℝ))) := by
  unfold ever
  rw [(hit_mono C R k [] (initial u)).measure_iUnion]
  apply iSup_le
  intro n
  have e := stopped_bound P hC R k n [] (initial u) (by simp [initial])
  simp only [initial, wealth, Nat.cast_zero, Nat.cast_one, zero_add, div_one] at e
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity : 0 < (k : ℝ))).mpr e)

theorem restart_bound [IsProbabilityMeasure P] (C : ℕ → Tree Ω)
    (hC : ∀ j, Envelope P (C j)) (R : ℕ → Schedule) (k u : ℕ → ℕ)
    (hk : ∀ j, 0 < k j) {α : ℝ} {b : ℕ → ℝ}
    (hb : HasSum b α) (pay : ∀ j, (u j : ℝ) / k j ≤ b j) :
    P (⋃ j, ever (C j) (R j) (k j) (u j)) ≤ ENNReal.ofReal α := by
  have hn : ∀ j, 0 ≤ b j := fun j => le_trans (by positivity) (pay j)
  rw [← hb.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hn hb.summable]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun j => ?_)
  refine (anytime_bound P (hC j) (R j) _ _ (hk j)).trans (ENNReal.ofReal_le_ofReal ?_)
  have mass : P.real (C j []) ≤ 1 := by
    simp
  exact (mul_le_of_le_one_left (by positivity) mass).trans (pay j)

end Stopping

theorem geometric_allocation (α : ℝ) :
    HasSum (fun j : ℕ => α / 2 * (1 / 2 : ℝ)^j) α := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (α/2)
  convert h using 1
  ring

/- Observability along one specified line. The entire embedding need not
   have full rank. A coordinate outside the kernel restores that line. -/
section Observation
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem line_rank (O : E →ₗ[ℝ] F) (z D : E) :
    Function.Injective (fun t : ℝ => O (z + t • D)) ↔ O D ≠ 0 := by
  constructor
  · intro inj e
    exact zero_ne_one (inj (a₁ := 0) (a₂ := 1) (by simp [e]))
  · intro nz a b h
    simp only [map_add, map_smul, add_right_inj] at h
    have e : (a - b) • O D = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right nz)

theorem invisible_tape {I A : Type} (O : E →ₗ[ℝ] F) {D : E} (h : O D = 0)
    (z : I → E) (noise : I → F) (r : I → ℝ) (decideTape : (I → F) → A) :
    decideTape (fun i => O (z i + r i • D) + noise i) =
    decideTape (fun i => O (z i) + noise i) := by simp [h]

theorem one_coordinate (O : (Fin n → ℝ) →ₗ[ℝ] F) (z D : Fin n → ℝ) (h : D ≠ 0) :
    ∃ i : Fin n, D i ≠ 0 ∧ Function.Injective
      (fun t : ℝ => (O.prod (LinearMap.proj i)) (z + t • D)) := by
  obtain ⟨i,hi⟩ : ∃ i, D i ≠ 0 := by
    by_contra! bad
    exact h (funext bad)
  refine ⟨i, hi, (line_rank _ _ _).mpr ?_⟩
  intro e
  exact hi (congrArg Prod.snd e)

end Observation

/- An Option is produced only after *external* validation. The review bit
   has no payload channel and cannot manufacture an authorization. -/
structure Event where
  alarm : Bool
  verified : Option ℕ

def issue (e : Event) : Option ℕ := if e.alarm then e.verified else none

def logWrites (events : List Event) := events.filterMap issue

theorem write_authority (events : List Event) (v : ℕ) :
    v ∈ logWrites events ↔ ∃ e ∈ events, e.alarm = true ∧ e.verified = some v := by
  simp [logWrites, issue]

theorem no_unverified_writes (events : List Event)
    (h : ∀ e ∈ events, e.verified = none) : logWrites events = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨e,he,_,hw⟩ := (write_authority events v).mp hv
  simp [h e he] at hw

/- Two histories survive through the first toss. Censor thereafter.
   Four of eight units start immediately, the remainder at the next tick. -/
def forkTree : Tree Bool
  | [] => Set.univ
  | [b] => {b}
  | _ => ∅

def fair : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure fair where
  measure_univ := by
    rw [fair, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card]
    norm_num [ENNReal.inv_mul_cancel]

theorem fork_law : Envelope fair forkTree := by
  intro h
  match h with
  | [] =>
    rw [forkTree, forkTree, forkTree, probReal_univ]
    norm_num [measureReal_def, fair, ENNReal.toReal_inv]
  | [_] => simp [forkTree, measureReal_nonneg]
  | _ :: _ :: _ => simp [forkTree]

def release4 : Schedule := fun _ => 4

theorem stopped_witness :
    Envelope fair forkTree ∧
    hit forkTree release4 9 2 [] (initial 8) = {true} ∧
    fair.real (hit forkTree release4 9 2 [] (initial 8)) = 1/2 ∧
    step (step (initial 8) 4 false) 4 true = ⟨140, 0, 16⟩ := by
  have e : hit forkTree release4 9 2 [] (initial 8) = {true} := by
    norm_num [hit, forkTree, release4, crossed, initial, step]
  refine ⟨fork_law, e, ?_, by decide⟩
  rw [e]
  norm_num [measureReal_def, fair, ENNReal.toReal_inv]

def D₂ : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
def first : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0

theorem rank_and_gate_witness :
    D₂ ≠ 0 ∧ first D₂ = 0 ∧
    Function.Injective (fun t : ℝ => (first.prod (LinearMap.proj 1)) (0 + t • D₂)) ∧
    logWrites [⟨true, none⟩, ⟨false, some 10⟩, ⟨true, some 17⟩] = [17] := by
  refine ⟨?_, by simp [first, D₂], (line_rank _ _ _).mpr ?_, by decide⟩
  · intro e
    have h := congrFun e 1
    norm_num [D₂] at h
  · intro e
    have h := congrArg Prod.snd e
    norm_num [D₂] at h

/- A sharp threshold for the entire NP support function, including TV
   at price one. No finite-atom or common-denominator restriction. -/
section Sharp
variable {X : Type} [MeasureSpace X] {q p : X → ℝ}

def reject (q p : X → ℝ) (price : ℝ) (x : X) : ℝ :=
  if price * p x < q x then 1 else 0

theorem exact_price (hq : Integrable q) (hp : Integrable p) (mq : Measurable q)
    (mp : Measurable p) (price : ℝ) :
    Test (reject q p price) ∧
    accept q (reject q p price) - price * accept p (reject q p price) =
    ∫ x, max (q x - price * p x) 0 := by
  have hf : Test (reject q p price) := by
    refine ⟨Measurable.ite (measurableSet_lt (measurable_const.mul mp) mq)
      measurable_const measurable_const, fun x => ?_⟩
    unfold reject
    split <;> norm_num
  refine ⟨hf, ?_⟩
  unfold accept
  rw [← integral_const_mul, ← integral_sub (test_integrable hq hf)
    ((test_integrable hp hf).const_mul price)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [reject]
  split
  next h => rw [max_eq_left (sub_nonneg.mpr h.le)]; ring
  next h => rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h))]; ring

end Sharp

def alt : (Fin 2 → ℝ) → ℝ := joint (ramp 2 1) 1
def base : (Fin 2 → ℝ) → ℝ := joint 0 1
def trial := reject alt base 1
def level := (accept base trial + accept alt trial) / 2

theorem gaussian_witness :
    Test trial ∧ 0 < level ∧ level < 1 ∧
    accept base trial < level ∧ level < accept alt trial ∧
    kl (accept alt trial) level ≤ cW 2 ∧ cW 2 = 5/8 := by
  obtain ⟨hQ,hq,uq⟩ := density_law (ramp 2 1) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  obtain ⟨hP,hp,up⟩ := density_law (0 : Fin 2 → ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have cq : Continuous alt := by unfold alt joint gaussianPDFReal; fun_prop
  have cp : Continuous base := by unfold base joint gaussianPDFReal; fun_prop
  obtain ⟨hf,eq⟩ := exact_price (q := alt) (p := base) hq hp cq.measurable cp.measurable 1
  have lt : base (ramp 2 1) < alt (ramp 2 1) := by
    have peak (y : ℝ) (hy : y ≠ 0) : gaussianPDFReal 0 1 y < gaussianPDFReal y 1 y := by
      unfold gaussianPDFReal
      apply mul_lt_mul_of_pos_left _ (by positivity)
      rw [Real.exp_lt_exp, sub_zero, sub_self]
      simp only [NNReal.coe_one, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, neg_zero, zero_div]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hy)) (by norm_num)
    rw [base, alt, joint, joint, Fin.prod_univ_two, Fin.prod_univ_two]
    exact mul_lt_mul (peak _ (by norm_num [ramp])) (peak _ (by norm_num [ramp])).le
      (gaussianPDFReal_pos _ _ _ one_ne_zero) (gaussianPDFReal_nonneg _ _ _)
  have tv : 0 < ∫ x, max (alt x - base x) 0 := by
    apply integral_pos_of_integrable_nonneg_ne_zero
      (x := ramp 2 1) ((cq.sub cp).max continuous_const)
      ((hq.sub hp).sup (integrable_zero _ _ _))
    · exact fun x => le_max_right _ _
    · exact (lt_max_of_lt_left (sub_pos.mpr lt)).ne'
  simp only [one_mul] at eq
  have gap : accept base trial < accept alt trial := sub_pos.mp (eq.symm ▸ tv)
  have lo : 0 ≤ accept base trial := (acceptance_bounds hp hP up hf).1
  have hi : accept alt trial ≤ 1 := (acceptance_bounds hq hQ uq hf).2
  have a : 0 < level := by unfold level; linarith
  have b : level < 1 := by unfold level; linarith
  have c : accept base trial < level := by unfold level; linarith
  have d : level < accept alt trial := by unfold level; linarith
  refine ⟨hf, a, b, c, d, ?_, by norm_num [cW]⟩
  have v1 : (⟨(1:ℝ)^2, sq_nonneg _⟩ : ℝ≥0) = 1 := by ext; norm_num
  have res := gaussian_ceiling (n := 2) (by decide) 1 (σ := 1) (by norm_num) a b
    (f := trial) hf
  rw [v1] at res
  specialize res c.le d.le
  rw [one_pow, one_mul, div_one] at res
  exact res

/- Concrete countable spending, with a positive-probability first crossing.
   Reusing the same fair coin on every restart is deliberately dependent. -/
theorem funded_witness :
    fair.real (hit forkTree release4 9 2 [] (initial 8)) = 1/2 ∧
    fair (⋃ j : ℕ, ever forkTree release4 (9 * 16^j) 8) ≤ ENNReal.ofReal (128/135) := by
  refine ⟨stopped_witness.2.2.1, ?_⟩
  have hs : HasSum (fun j : ℕ => (8/9 : ℝ) * (1/16 : ℝ)^j) (128/135) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16)
      (by norm_num)).mul_left (8/9) using 1
    norm_num
  apply restart_bound fair (fun _ => forkTree) (fun _ => fork_law)
    (fun _ => release4) (fun j => 9 * 16^j) (fun _ => 8) (fun j => by positivity) hs
  intro j
  push_cast
  rw [div_pow, one_pow]
  exact le_of_eq (by ring)

#print axioms density_law
#print axioms scalar_score
#print axioms score_mean
#print axioms score_coordinate
#print axioms gaussian_information
#print axioms ramp_energy
#print axioms test_integrable
#print axioms acceptance_bounds
#print axioms density_credit
#print axioms level_credit
#print axioms le_cam_dual
#print axioms gaussian_ceiling
#print axioms below_level_failure
#print axioms quarter_transfer
#print axioms hit_mono
#print axioms stopped_bound
#print axioms anytime_bound
#print axioms restart_bound
#print axioms geometric_allocation
#print axioms line_rank
#print axioms invisible_tape
#print axioms one_coordinate
#print axioms write_authority
#print axioms no_unverified_writes
#print axioms fork_law
#print axioms stopped_witness
#print axioms rank_and_gate_witness
#print axioms exact_price
#print axioms gaussian_witness
#print axioms funded_witness
end M18
