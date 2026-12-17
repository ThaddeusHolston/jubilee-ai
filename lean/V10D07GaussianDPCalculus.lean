module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace GaussianDP

/-! The Gaussian experiment is a concrete probability measure.  We use
threshold coordinates, so the endpoints never need an infinite quantile. -/

abbrev N (m : ℝ) := gaussianReal m 1
def Phi (z : ℝ) := (N 0).real (Iic z)

theorem phi_neg (z : ℝ) : Phi (-z) = 1 - Phi z := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have e : (N 0).map (fun x => -x) = N 0 := by
    unfold N
    rw [gaussianReal_map_neg, neg_zero]
  have h : (N 0).real (Ioi z) = Phi (-z) := by
    conv_lhs => rw [← e, measureReal_def, Measure.map_apply measurable_neg measurableSet_Ioi]
    have eq : (fun x : ℝ => -x) ⁻¹' Ioi z = Iio (-z) := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_Iio]
      constructor <;> intro h <;> linarith
    rw [eq, measure_congr (Iio_ae_eq_Iic' (measure_singleton (-z)))]
    rfl
  rw [← h, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rfl

theorem phi_zero : Phi 0 = 1 / 2 := by
  have h := phi_neg 0
  rw [neg_zero] at h
  linarith

private theorem pdf_cont : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal
  fun_prop

private theorem phi_diff {x y : ℝ} (h : x ≤ y) :
    Phi y - Phi x = ∫ t in x..y, gaussianPDFReal 0 1 t := by
  have e : Phi y = Phi x + (N 0).real (Ioc x y) := by
    unfold Phi
    rw [← Iic_union_Ioc_eq_Iic h]
    exact measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
  rw [e, add_sub_cancel_left, intervalIntegral.integral_of_le h, measureReal_def]
  unfold N
  rw [gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)

theorem phi_deriv (z : ℝ) : HasDerivAt Phi (gaussianPDFReal 0 1 z) z := by
  have e : Phi = fun x => Phi 0 + ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t := by
    funext x
    rcases le_total 0 x with h | h
    · rw [← phi_diff h, add_sub_cancel]
    · rw [intervalIntegral.integral_symm, ← phi_diff h]
      ring
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (pdf_cont.intervalIntegrable _ _)
    (pdf_cont.stronglyMeasurableAtFilter _ _) pdf_cont.continuousAt).const_add _

theorem phi_strict : StrictMono Phi :=
  strictMono_of_deriv_pos fun z => by
    rw [(phi_deriv z).deriv]
    exact gaussianPDFReal_pos 0 1 z one_ne_zero

theorem phi_bounds (z : ℝ) : 0 < Phi z ∧ Phi z < 1 := by
  have hp (x : ℝ) : 0 < Phi x :=
    (measureReal_nonneg : 0 ≤ Phi (x-1)).trans_lt (phi_strict (sub_one_lt x))
  have hn := hp (-z)
  rw [phi_neg] at hn
  exact ⟨hp z, by linarith⟩

theorem quantile {p : ℝ} (hp : 0 < p) (hp' : p < 1) : ∃ z, Phi z = p := by
  have eq : Phi = cdf (N 0) := funext fun x => (cdf_eq_real _ _).symm
  have l : Tendsto Phi atBot (𝓝 0) := eq.symm ▸ tendsto_cdf_atBot (N 0)
  have u : Tendsto Phi atTop (𝓝 1) := eq.symm ▸ tendsto_cdf_atTop (N 0)
  obtain ⟨x,hx⟩ := (l.eventually (gt_mem_nhds hp)).exists
  obtain ⟨y,hy⟩ := (u.eventually (lt_mem_nhds hp')).exists
  have xy := phi_strict.lt_iff_lt.mp (lt_trans hx hy)
  have hc : Continuous Phi := continuous_iff_continuousAt.mpr fun z => (phi_deriv z).continuousAt
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc xy.le hc.continuousOn (show p ∈ Icc _ _ from ⟨hx.le,hy.le⟩)
  exact ⟨z,hz⟩

/-- The miss probability at false-positive level Phi z. -/
def G (m z : ℝ) := 1 - Phi (z + m)

def ROC (m p q : ℝ) : Prop := ∀ z, p ≤ Phi z → q ≤ Phi (z + m)

theorem gaussian_order {a b : ℝ} : (∀ z, G b z ≤ G a z) ↔ a ≤ b := by
  simp only [G, sub_le_sub_iff_left, phi_strict.le_iff_le, add_le_add_iff_left, forall_const]

theorem dominance_refl (a z : ℝ) : G a z ≤ G a z := le_rfl

theorem roc_weaken {a b p q : ℝ} (h : ROC a p q) (hab : a ≤ b) : ROC b p q :=
  fun z hz => (h z hz).trans (phi_strict.monotone (add_le_add_right hab z))

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def Test (f : X → ℝ) : Prop := Measurable f ∧ ∀ x, f x ∈ Icc (0:ℝ) 1

theorem Test.int {f : X → ℝ} (hf : Test f) (P : Measure X) [IsProbabilityMeasure P] :
    Integrable f P := by
  refine (integrable_const (1 : ℝ)).mono' hf.1.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1]
  exact (hf.2 x).2

theorem Test.mean {f : X → ℝ} (hf : Test f) (P : Measure X) [IsProbabilityMeasure P] :
    (∫ x, f x ∂P) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun x => (hf.2 x).1), ?_⟩
  simpa using integral_mono (hf.int P) (integrable_const (1:ℝ)) (fun x => (hf.2 x).2)

/-- Relational extension. Two tests may differ away from paired states. -/
def Rel (R : X → X → Prop) (P Q : Measure X) (m : ℝ) : Prop :=
  ∀ f g, Test f → Test g → (∀ x y, R x y → g y ≤ f x) →
    ROC m (∫ x, f x ∂P) (∫ x, g x ∂Q)

def GDP (P Q : Measure X) (m : ℝ) : Prop :=
  ∀ f, Test f → ROC m (∫ x, f x ∂P) (∫ x, f x ∂Q)

variable {P Q : Measure X} {a b m : ℝ}

theorem equal_rel [IsProbabilityMeasure Q] : Rel Eq P Q m ↔ GDP P Q m := by
  constructor
  · exact fun h f hf => h f f hf hf (by rintro x _ rfl; exact le_rfl)
  · intro h f g hf hg e z hz
    exact (integral_mono (hg.int Q) (hf.int Q) (fun x => e x x rfl)).trans (h f hf z hz)

theorem same (P : Measure X) : GDP P P 0 := by
  intro f _ z hz
  rwa [add_zero]

theorem routing [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : GDP P Q m) {f : X → ℝ} (hf : Test f) {z : ℝ} (hz : (∫ x, f x ∂P) = Phi z) :
    Phi (z-m) ≤ (∫ x, f x ∂Q) ∧ (∫ x, f x ∂Q) ≤ Phi (z+m) := by
  refine ⟨?_, h f hf z hz.le⟩
  have hc : Test (fun x => 1-f x) :=
    ⟨measurable_const.sub hf.1, fun x => ⟨sub_nonneg.mpr (hf.2 x).2,
      sub_le_self _ (hf.2 x).1⟩⟩
  have e := h _ hc (-z)
  rw [integral_sub (integrable_const _) (hf.int P), integral_sub (integrable_const _) (hf.int Q),
      hz, phi_neg, show -z+m = -(z-m) by ring, phi_neg] at e
  simp only [integral_const, probReal_univ, one_smul] at e
  linarith [e le_rfl]

/-! A rational certificate. Differentiating the integrating factor once
suffices for the global even Taylor majorant. -/
private def poly (x : ℝ) := (1:ℝ) - x^1 / 1 + x^2 / 2 - x^3 / 6 + x^4 / 24 - x^5 / 120 + x^6 / 720 - x^7 / 5040 + x^8 / 40320
private def anti (x : ℝ) := x - x^3 / 6 + x^5 / 40 - x^7 / 336 + x^9 / 3456 - x^11 / 42240 + x^13 / 599040 - x^15 / 9676800 + x^17 / 175472640

set_option maxHeartbeats 800000 in
private theorem exp_bound (u : ℝ) (hu : 0 ≤ u) : Real.exp (-u) ≤ poly u := by
  have hd (x : ℝ) : HasDerivAt (fun t => poly t * Real.exp t)
      (x^8 / 40320 * Real.exp x) x := by
    have h := (((((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 1 x).div_const 1)).add ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 5 x).div_const 120)).add ((hasDerivAt_pow 6 x).div_const 720)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add ((hasDerivAt_pow 8 x).div_const 40320)).mul (Real.hasDerivAt_exp x)
    unfold poly
    convert h using 1
    norm_num
    ring
  have mono : Monotone (fun t => poly t * Real.exp t) := by
    apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    positivity
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have e := mono hu
  norm_num [poly] at e
  simpa [poly] using e

set_option maxHeartbeats 800000 in
private theorem anti_deriv (x : ℝ) : HasDerivAt anti (poly (x^2/2)) x := by
  have h := (((((((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 40)).sub ((hasDerivAt_pow 7 x).div_const 336)).add ((hasDerivAt_pow 9 x).div_const 3456)).sub ((hasDerivAt_pow 11 x).div_const 42240)).add ((hasDerivAt_pow 13 x).div_const 599040)).sub ((hasDerivAt_pow 15 x).div_const 9676800)).add ((hasDerivAt_pow 17 x).div_const 175472640))
  unfold anti poly
  convert h using 1
  · rfl
  · norm_num
    ring

set_option maxHeartbeats 800000 in
theorem phi_certificate : Phi (41/20) < 49/50 := by
  let s := Real.sqrt (2 * Real.pi)
  have hs : 25066 / 10000 ≤ s := by
    calc
      (25066:ℝ)/10000 = Real.sqrt ((25066/10000)^2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ s := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_d6])
  have hs' : 0 < s := by linarith
  have hd (x : ℝ) := (anti_deriv x).sub ((phi_deriv x).const_mul s)
  have mono : Monotone (fun x => anti x - s * Phi x) := by
    apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv, sub_nonneg]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, ← mul_assoc,
      show Real.sqrt (2 * Real.pi) = s from rfl, mul_inv_cancel₀ hs'.ne', one_mul, neg_div]
    exact exp_bound _ (by positivity)
  have e := mono (show (0 : ℝ) ≤ 41/20 by norm_num)
  norm_num [anti, phi_zero] at e
  apply lt_of_mul_lt_mul_left _ hs'.le
  linarith

theorem sovereign
    (h : GDP P Q m) {f : X → ℝ} (hf : Test f)
    (size : (∫ x, f x ∂P) ≤ 1/50) (power : 49/50 ≤ ∫ x, f x ∂Q) : 41/10 < m := by
  have hp := phi_certificate
  have hi := h f hf (-(41/20)) (by rw [phi_neg]; linarith)
  have := phi_strict.lt_iff_lt.mp (hp.trans_le (power.trans hi))
  linarith

/-! Gaussian experiments with a one-dimensional sufficient score.
The index is squared distance. No normalization at distance zero. -/

def wt (q t : ℝ) := Real.exp (t-q/2)

structure Shift (P Q : Measure X) (S : X → ℝ) (q : ℝ≥0) : Prop where
  meas : Measurable S
  base : P.map S = gaussianReal 0 q
  alt : Q.map S = gaussianReal q q
  finite : Integrable (fun x => wt q (S x)) P
  density : ∀ f, Test f → (∫ x, f x ∂Q) = ∫ x, wt q (S x) * f x ∂P

def square (a : ℝ) : ℝ≥0 := ⟨a^2, sq_nonneg _⟩

theorem scalar (a : ℝ) : Shift (N 0) (N a) (fun x => a*x) (square a) := by
  refine ⟨measurable_const_mul _, ?_, ?_, ?_, ?_⟩
  · unfold N square
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    rfl
  · unfold N square
    rw [gaussianReal_map_const_mul, mul_one]
    simp [sq]
    rfl
  · have h : Integrable (fun x => Real.exp (a*x)) (N 0) := integrable_exp_mul_gaussianReal a
    simp only [wt, sub_eq_add_neg, Real.exp_add]
    exact h.mul_const _
  · intro f _
    unfold N
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
        integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1
    funext x
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, wt,
      show (square a : ℝ) = a^2 from rfl, ← mul_assoc]
    rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    congr 3
    ring

private theorem sum_law {S : X → ℝ} {T : Y → ℝ} (hS : Measurable S) (hT : Measurable T)
    {A : Measure X} {B : Measure Y} [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    {x y : ℝ} {v w : ℝ≥0} (hx : A.map S = gaussianReal x v)
    (hy : B.map T = gaussianReal y w) :
    (A.prod B).map (fun p => S p.1 + T p.2) = gaussianReal (x+y) (v+w) := by
  rw [← gaussianReal_conv_gaussianReal, ← hx, ← hy]
  change _ = ((A.map S).prod (B.map T)).map (fun p => p.1 + p.2)
  rw [Measure.map_prod_map _ _ hS hT, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem bounded_mul {f g : X → ℝ} (hg : Integrable g P) (hf : Test f) :
    Integrable (fun x => g x * f x) P := by
  refine hg.mono (hg.aestronglyMeasurable.mul hf.1.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (f x), abs_of_nonneg (hf.2 x).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (hf.2 x).2

variable {S : X → ℝ} {T : Y → ℝ} {v w : ℝ≥0}

theorem tensor [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A B : Measure Y} [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (h : Shift P Q S v) (k : Shift A B T w) :
    Shift (P.prod A) (Q.prod B) (fun p => S p.1 + T p.2) (v+w) := by
  have fact : (fun p : X × Y => wt (↑(v+w : ℝ≥0)) (S p.1 + T p.2)) =
      fun p => wt v (S p.1) * wt w (T p.2) := by
    funext p
    simp only [wt, NNReal.coe_add, ← Real.exp_add]
    congr 1
    ring
  refine ⟨(h.meas.comp measurable_fst).add (k.meas.comp measurable_snd),
    by simpa using sum_law h.meas k.meas h.base k.base,
    by simpa using sum_law h.meas k.meas h.alt k.alt, ?_, ?_⟩
  · rw [fact]
    exact h.finite.mul_prod k.finite
  · intro f hf
    have sec (x : X) : Test (fun y => f (x,y)) :=
      ⟨hf.1.comp (measurable_const.prodMk measurable_id), fun y => hf.2 _⟩
    have avg : Test (fun x => ∫ y, f (x,y) ∂B) :=
      ⟨hf.1.stronglyMeasurable.integral_prod_right'.measurable, fun x => (sec x).mean B⟩
    have fi : Integrable (fun p : X × Y => wt (↑(v+w : ℝ≥0)) (S p.1+T p.2)) (P.prod A) := by
      rw [fact]
      exact h.finite.mul_prod k.finite
    rw [integral_prod _ (hf.int _), h.density _ avg, integral_prod _ (bounded_mul fi hf)]
    congr 1
    funext x
    rw [k.density _ (sec x), ← integral_const_mul]
    congr 1
    funext y
    dsimp only
    rw [show wt (↑(v+w : ℝ≥0)) (S x + T y) = wt v (S x) * wt w (T y)
          from congrFun fact (x,y), mul_assoc]

def hit (u x : ℝ) : ℝ := if u < x then 1 else 0

theorem hit_test (u : ℝ) : Test (hit u) := by
  refine ⟨Measurable.ite measurableSet_Ioi measurable_const measurable_const, fun x => ?_⟩
  unfold hit
  split <;> simp

theorem tail (u m : ℝ) : (∫ x, hit u x ∂N m) = Phi (m-u) := by
  have e : N m = (N 0).map (fun x => x+m) := by
    unfold N
    rw [gaussianReal_map_add_const, zero_add]
  rw [e, integral_map (by fun_prop) (hit_test u).1.aestronglyMeasurable]
  have st : (fun x => hit u (x+m)) = (Ioi (-(m-u))).indicator (1 : ℝ → ℝ) := by
    funext x
    simp only [hit, indicator, mem_Ioi, Pi.one_apply]
    split_ifs <;> first | rfl | linarith
  rw [st, integral_indicator_one measurableSet_Ioi,
    ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  change 1 - Phi (-(m-u)) = _
  rw [phi_neg, sub_sub_cancel]

private theorem score_tail (h : Shift P Q S v) (r : ℝ) (hr : 0 < r)
    (e : (v:ℝ) = r^2) (z : ℝ) :
    (∫ x, hit (-r*z) (S x) ∂P) = Phi z ∧
    (∫ x, hit (-r*z) (S x) ∂Q) = Phi (z+r) := by
  have aux (A : Measure X) (t : ℝ) (law : A.map S = gaussianReal (r*t) v) :
      (∫ x, hit (-r*z) (S x) ∂A) = Phi (z+t) := by
    have ev : square r = v := Subtype.ext e.symm
    have el : A.map S = (N t).map (fun x => r*x) := by
      unfold N
      rw [law, gaussianReal_map_const_mul, mul_one]
      exact congrArg _ ev.symm
    rw [← integral_map h.meas.aemeasurable (hit_test _).1.aestronglyMeasurable,
      el, integral_map (measurable_const_mul _).aemeasurable (hit_test _).1.aestronglyMeasurable]
    have et : (fun x => hit (-r*z) (r*x)) = hit (-z) := by
      funext x
      simp only [hit, neg_mul, ← mul_neg, mul_lt_mul_iff_right₀ hr]
    rw [et, tail]
    congr 1
    ring
  exact ⟨by simpa using aux P 0 (by simpa using h.base),
    aux Q r (by rw [h.alt, e, sq])⟩

/-- The exact Neyman-Pearson frontier, including strict minimality. -/
theorem exact_shift [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : Shift P Q S v) (hr : 0 < a) (e : (v:ℝ) = a^2) :
    GDP P Q m ↔ a ≤ m := by
  constructor
  · intro g
    have sp := score_tail h a hr e 0
    have ht : Test (fun x => hit (-a*0) (S x)) :=
      ⟨(hit_test _).1.comp h.meas, fun _ => (hit_test _).2 _⟩
    have r := g _ ht 0 sp.1.le
    rw [sp.2] at r
    simpa using phi_strict.le_iff_le.mp r
  · intro hm f hf
    refine roc_weaken (a := a) ?_ hm
    intro z hz
    let u := -a*z
    let t := fun x => hit u (S x)
    have ht : Test t := ⟨(hit_test _).1.comp h.meas, fun _ => (hit_test _).2 _⟩
    have sp := score_tail h a hr e z
    have mon : Monotone (wt v) := fun x y xy =>
      Real.exp_le_exp.mpr (sub_le_sub_right xy _)
    have bound (x : X) :
        wt v (S x)*f x - wt v u*f x ≤ wt v (S x)*t x - wt v u*t x := by
      rw [← sub_mul, ← sub_mul]
      unfold t hit
      split
      · next hx => exact mul_le_mul_of_nonneg_left (hf.2 x).2 (sub_nonneg.mpr (mon hx.le))
      · next hx => exact mul_le_mul_of_nonpos_left (hf.2 x).1 (sub_nonpos.mpr (mon (le_of_not_gt hx)))
    have bnd := integral_mono
      ((bounded_mul h.finite hf).sub ((hf.int P).const_mul (wt v u)))
      ((bounded_mul h.finite ht).sub ((ht.int P).const_mul (wt v u))) bound
    simp only [Pi.sub_apply, integral_sub (bounded_mul h.finite hf) ((hf.int P).const_mul _),
      integral_sub (bounded_mul h.finite ht) ((ht.int P).const_mul _),
      ← h.density _ hf, ← h.density _ ht, integral_const_mul] at bnd
    have sz : (∫ x, f x ∂P) ≤ ∫ x, t x ∂P := hz.trans sp.1.ge
    have hpos : 0 ≤ wt v u := (Real.exp_pos _).le
    have eta : (∫ x, t x ∂Q) = Phi (z+a) := sp.2
    linarith only [eta, bnd, mul_le_mul_of_nonneg_left sz hpos]


/-! Adaptive composition by two measurable threshold replacements. -/
def slice (m p y : ℝ) : ℝ := if Phi (m-y) < p then 1 else 0

private theorem slice_mean (m : ℝ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    (∫ y, slice m p y ∂N m) = p := by
  rcases hp.1.eq_or_lt with h | h
  · subst p
    simp [slice, fun x => (phi_bounds x).1.not_gt]
  rcases hp.2.eq_or_lt with k | k
  · subst p
    simp [slice, fun x => (phi_bounds x).2]
  obtain ⟨z,rfl⟩ := quantile h k
  have e : slice m (Phi z) = hit (m-z) := by
    funext y
    simp only [slice, hit, phi_strict.lt_iff_lt, sub_lt_comm]
  rw [e, tail, sub_sub_cancel]

private theorem slice_test (m : ℝ) {f : X → ℝ} (hf : Test f) :
    Test (fun p : ℝ × X => slice m (f p.2) p.1) := by
  have hm : Measurable Phi := phi_strict.monotone.measurable
  refine ⟨Measurable.ite (measurableSet_lt
    (hm.comp (measurable_const.sub measurable_fst)) (hf.1.comp measurable_snd))
    measurable_const measurable_const, fun x => ?_⟩
  simp only [slice]
  split <;> simp

private theorem slice_le {p q : ℝ} (h : ROC b p q) (y : ℝ) :
    slice b q y ≤ slice 0 p y := by
  unfold slice
  split_ifs with hq hp
  · exact le_rfl
  · have hh := h (0-y) (le_of_not_gt hp)
    rw [show 0-y+b = b-y by ring] at hh
    exact (hq.not_ge hh).elim
  · exact zero_le_one
  · exact le_rfl

private def avg (P : Measure X) (b : ℝ) (f : X → ℝ) (y : ℝ) :=
  ∫ x, slice b (f x) y ∂P

private theorem section_test (b y : ℝ) {f : X → ℝ} (hf : Test f) :
    Test (fun x => slice b (f x) y) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_const hf.1)
    measurable_const measurable_const, fun x => ?_⟩
  simp only [slice]
  split <;> simp

private theorem avg_test (P : Measure X) [IsProbabilityMeasure P] (b : ℝ)
    {f : X → ℝ} (hf : Test f) : Test (avg P b f) :=
  ⟨(slice_test b hf).1.stronglyMeasurable.integral_prod_right'.measurable,
    fun y => (section_test b y hf).mean P⟩

private theorem avg_mean (P : Measure X) [IsProbabilityMeasure P] (b : ℝ)
    {f : X → ℝ} (hf : Test f) :
    (∫ y, avg P b f y ∂N b) = ∫ x, f x ∂P := by
  unfold avg
  rw [integral_integral_swap ((slice_test b hf).int ((N b).prod P))]
  exact integral_congr_ae (ae_of_all _ fun x => slice_mean b (hf.2 x))

theorem tensor_exact (a b : ℝ) (hab : 0 < a^2+b^2) :
    GDP ((N 0).prod (N 0)) ((N a).prod (N b)) m ↔ Real.sqrt (a^2+b^2) ≤ m :=
  exact_shift (tensor (scalar a) (scalar b)) (Real.sqrt_pos.mpr hab) (Real.sq_sqrt hab.le).symm

private theorem tensor_bound (a b : ℝ) :
    GDP ((N 0).prod (N 0)) ((N a).prod (N b)) (Real.sqrt (a^2+b^2)) := by
  rcases (show 0 ≤ a^2+b^2 by positivity).eq_or_lt with h | h
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    rw [← h, Real.sqrt_zero, ha, hb]
    exact same _
  exact (tensor_exact a b h).mpr le_rfl

theorem adaptive [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : X → X → Prop} (h : Rel R P Q a) {f g : X → ℝ} (hf : Test f) (hg : Test g)
    (cond : ∀ x y, R x y → ROC b (f x) (g y)) :
    ROC (Real.sqrt (a^2+b^2)) (∫ x, f x ∂P) (∫ y, g y ∂Q) := by
  have point (t : ℝ) : ROC a (avg P 0 f t) (avg Q b g t) :=
    h _ _ (section_test 0 t hf) (section_test b t hg)
      (fun x y r => slice_le (cond x y r) t)
  have l := avg_test P 0 hf
  have r := avg_test Q b hg
  have e := equal_rel.mpr (tensor_bound a b) _ _ (slice_test 0 l) (slice_test a r)
    (by rintro ⟨s,t⟩ _ rfl; exact slice_le (point t) s)
  rw [integral_prod _ ((slice_test 0 l).int _), integral_prod _ ((slice_test a r).int _)] at e
  change ROC _ (∫ s, avg (N 0) 0 (avg P 0 f) s ∂N 0)
    (∫ s, avg (N b) a (avg Q b g) s ∂N a) at e
  rwa [avg_mean _ _ l, avg_mean _ _ r, avg_mean _ _ hf, avg_mean _ _ hg] at e


private theorem pull_mean {f : Y → ℝ} (hf : Test f) (K : Kernel X Y)
    [IsMarkovKernel K] : Test (fun x => ∫ y, f y ∂K x) :=
  ⟨hf.1.stronglyMeasurable.integral_kernel.measurable, fun x => hf.mean (K x)⟩

private theorem compose_mean {f : Y → ℝ} (hf : Test f) (K : Kernel X Y)
    [IsMarkovKernel K] (P : Measure X) [IsProbabilityMeasure P] :
    (∫ y, f y ∂(K ∘ₘ P)) = ∫ x, ∫ y, f y ∂K x ∂P := by
  have e := hf.int (K ∘ₘ P)
  rw [Measure.comp_eq_comp_const_apply] at e ⊢
  rw [Kernel.integral_comp e, Kernel.const_apply]

theorem postprocess [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : GDP P Q m) (K : Kernel X Y) [IsMarkovKernel K] :
    GDP (K ∘ₘ P) (K ∘ₘ Q) m := by
  intro f hf
  rw [compose_mean hf, compose_mean hf]
  exact h _ (pull_mean hf K)

theorem rel_bind [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : X → X → Prop} {D : Y → Y → Prop}
    (h : Rel R P Q a) (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (loc : ∀ x y, R x y → Rel D (K x) (L y) b) :
    Rel D (K ∘ₘ P) (L ∘ₘ Q) (Real.sqrt (a^2+b^2)) := by
  intro f g hf hg e
  rw [compose_mean hf, compose_mean hg]
  exact adaptive h (pull_mean hf K) (pull_mean hg L) (fun x y r => loc x y r f g hf hg e)

theorem adaptive_composition [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : GDP P Q a) (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (loc : ∀ x, GDP (K x) (L x) b) :
    GDP (K ∘ₘ P) (L ∘ₘ Q) (Real.sqrt (a^2+b^2)) :=
  equal_rel.mp (rel_bind (equal_rel.mpr h) K L (by
    rintro x _ rfl
    exact equal_rel.mpr (loc x)))

theorem map_privacy (h : GDP P Q a) (k : X → Y) (hk : Measurable k) :
    GDP (P.map k) (Q.map k) a := by
  intro f hf
  rw [integral_map hk.aemeasurable hf.1.aestronglyMeasurable,
    integral_map hk.aemeasurable hf.1.aestronglyMeasurable]
  exact h (fun x => f (k x)) ⟨hf.1.comp hk, fun x => hf.2 _⟩


/-! CT2. Whitened innovations and the signed contribution of one member. -/

theorem shift_bound [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : Shift P Q S v) :
    GDP P Q (Real.sqrt v) := by
  rcases (NNReal.coe_nonneg v).eq_or_lt with e | e
  · have hs : ∀ᵐ x ∂P, S x = 0 := by
      apply (ae_map_iff h.meas.aemeasurable (p := fun y => y = 0) (measurableSet_singleton 0)).mp
      rw [h.base, show v = 0 from Subtype.ext e.symm, gaussianReal_zero_var]
      exact (ae_dirac_iff (measurableSet_singleton 0)).mpr rfl
    intro f hf
    rw [h.density _ hf, ← e, Real.sqrt_zero]
    have u : (∫ x, wt 0 (S x)*f x ∂P) = ∫ x, f x ∂P := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      simp [wt,hx]
    rw [u]
    exact same P f hf
  · exact (exact_shift h (Real.sqrt_pos.mpr e) (Real.sq_sqrt e.le).symm).mpr le_rfl

def energy (s : List ℝ) : ℝ := (s.map (fun x => x^2)).sum

/-- A concrete product of scalar shifts. The empty stream carries a public dummy. -/
inductive White : List ℝ → {Z : Type} → [MeasurableSpace Z] → Measure Z → Measure Z → Prop
  | empty : White [] (N 0) (N 0)
  | cons {Z : Type} [MeasurableSpace Z] {A B : Measure Z} [IsProbabilityMeasure A]
      [IsProbabilityMeasure B] {s : List ℝ} (d : ℝ) (rest : White s A B) :
      White (d::s) ((N 0).prod A) ((N d).prod B)

theorem white_shift {s : List ℝ} (h : White s P Q) :
    ∃ (D : X → ℝ) (q : ℝ≥0), Shift P Q D q ∧ (q:ℝ) = energy s := by
  induction h with
  | empty => exact ⟨_,_, scalar 0, by simp [square,energy]; rfl⟩
  | @cons Z _ A B _ _ s d _ ih =>
    obtain ⟨D,q,hd,eq⟩ := ih
    refine ⟨_,_, tensor (scalar d) hd, ?_⟩
    rw [NNReal.coe_add,eq]
    simp [energy,square]
    rfl

def signed (rows : List (ℝ × ℝ)) (u : List ℝ) (σ : ℝ) :=
  rows.flatMap (fun p => u.map (fun t => (p.1-p.2)*t/σ))

private theorem scaled (u : List ℝ) (a σ : ℝ) :
    energy (u.map (fun t => a*t/σ)) = a^2 * energy u / σ^2 := by
  induction u with
  | nil => simp [energy]
  | cons t ts ih =>
    change (a*t/σ)^2 + energy (ts.map (fun z => a*z/σ)) = a^2 * (t^2 + energy ts) / σ^2
    rw [ih]
    ring

theorem signed_energy (rows : List (ℝ × ℝ)) (u : List ℝ) (σ : ℝ) :
    energy (signed rows u σ) =
      energy (rows.map fun p => p.1-p.2) * energy u / σ^2 := by
  induction rows with
  | nil => simp [energy,signed]
  | cons p ps ih =>
    have app (l r : List ℝ) : energy (l++r) = energy l + energy r := by
      simp [energy,List.sum_append]
    rw [show signed (p::ps) u σ = u.map (fun t => (p.1-p.2)*t/σ) ++ signed ps u σ
          from List.flatMap_cons, app, scaled, ih]
    change _ = ((p.1-p.2)^2 + energy (ps.map fun i => i.1-i.2)) * energy u / σ^2
    ring

private theorem columns (rows : List (ℝ × ℝ)) (nn : ∀ p ∈ rows, 0 ≤ p.1*p.2) :
    energy (rows.map fun p => p.1-p.2) ≤ energy (rows.map Prod.fst) + energy (rows.map Prod.snd) := by
  induction rows with
  | nil => simp [energy]
  | cons p ps ih =>
    have hp := nn p (by simp)
    have he := ih (fun t ht => nn t (List.mem_cons_of_mem _ ht))
    simp only [energy,List.map_cons,List.sum_cons] at he ⊢
    nlinarith only [hp,he]

theorem ct2d [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (rows : List (ℝ × ℝ)) (u : List ℝ) {C c σ : ℝ} (hs : 0 < σ) (hc : 0 ≤ C)
    (nn : ∀ p ∈ rows, 0 ≤ p.1*p.2) (hl : energy (rows.map Prod.fst) ≤ c)
    (hr : energy (rows.map Prod.snd) ≤ c) (clip : energy u ≤ C^2)
    (h : White (signed rows u σ) P Q) (K : Kernel X Y) [IsMarkovKernel K] :
    GDP (K ∘ₘ P) (K ∘ₘ Q) (C * Real.sqrt (2*c) / σ) := by
  obtain ⟨D,q,hd,e⟩ := white_shift h
  have nnE (l : List ℝ) : 0 ≤ energy l := by
    induction l with
    | nil => simp [energy]
    | cons t ts ih =>
      exact add_nonneg (sq_nonneg t) ih
  have h2 : 0 ≤ 2*c := by linarith [nnE (rows.map Prod.fst)]
  have col := columns rows nn
  have bound : Real.sqrt q ≤ C * Real.sqrt (2*c) / σ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [e,signed_energy,div_pow,mul_pow,Real.sq_sqrt h2,mul_comm (C^2)]
    exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) clip (nnE u) h2) (sq_nonneg σ)
  intro f hf
  exact roc_weaken (postprocess (shift_bound hd) K f hf) bound

/-! Symmetric block solves. A and N are invertible linear maps, with N
the innovation covariance. The second block can be an entire tick. -/
section Blocks
variable {I J : Type} [Fintype I] [Fintype J]

def dot (x y : I → ℝ) := ∑ i, x i * y i

theorem dot_sub (x y z : I → ℝ) : dot (x-y) z = dot x z - dot y z := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]

private theorem dot_sub_r (x y z : I → ℝ) : dot x (y-z) = dot x y - dot x z := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

structure Blocks (I J : Type) [Fintype I] [Fintype J] where
  A : (I → ℝ) ≃ₗ[ℝ] (I → ℝ)
  B : (J → ℝ) →ₗ[ℝ] (I → ℝ)
  Bt : (I → ℝ) →ₗ[ℝ] (J → ℝ)
  D : (J → ℝ) →ₗ[ℝ] (J → ℝ)
  N : (J → ℝ) ≃ₗ[ℝ] (J → ℝ)
  symmetric : ∀ x y, dot (A x) y = dot x (A y)
  adjoint : ∀ x y, dot x (B y) = dot (Bt x) y
  schur : ∀ y, N y = D y - Bt (A.symm (B y))
  positive : ∀ y, y ≠ 0 → 0 < dot (N y) y

variable (L : Blocks I J)

def residual (u : I → ℝ) (z : J → ℝ) := z - L.Bt (L.A.symm u)
def lastSol (u : I → ℝ) (z : J → ℝ) := L.N.symm (residual L u z)
def firstSol (u : I → ℝ) (z : J → ℝ) := L.A.symm u - L.A.symm (L.B (lastSol L u z))
def oldQ (u : I → ℝ) := dot u (L.A.symm u)
def newQ (u : I → ℝ) (z : J → ℝ) := dot u (firstSol L u z) + dot z (lastSol L u z)

theorem block_solve (u : I → ℝ) (z : J → ℝ) :
    L.A (firstSol L u z) + L.B (lastSol L u z) = u ∧
    L.Bt (firstSol L u z) + L.D (lastSol L u z) = z := by
  refine ⟨by simp [firstSol], ?_⟩
  have e : L.N (lastSol L u z) = residual L u z := L.N.apply_symm_apply _
  rw [L.schur] at e
  rw [firstSol,map_sub,sub_add_eq_add_sub,add_sub_assoc, e, residual,add_sub_cancel]

theorem schur_identity (u : I → ℝ) (z : J → ℝ) :
    newQ L u z - oldQ L u = dot (residual L u z) (L.N.symm (residual L u z)) := by
  have eq (t : J → ℝ) : dot u (L.A.symm (L.B t)) = dot (L.Bt (L.A.symm u)) t := by
    have e := L.symmetric (L.A.symm u) (L.A.symm (L.B t))
    rw [L.A.apply_symm_apply, L.A.apply_symm_apply,L.adjoint] at e
    exact e
  change newQ L u z - oldQ L u = dot (z - L.Bt (L.A.symm u)) (lastSol L u z)
  rw [newQ,oldQ,firstSol,dot_sub_r,eq,dot_sub]
  ring

theorem schur_monotone (u : I → ℝ) (z : J → ℝ) : oldQ L u ≤ newQ L u z := by
  rw [← sub_nonneg, schur_identity]
  generalize residual L u z = r
  by_cases h : L.N.symm r = 0
  · simp [h,dot]
  · simpa using (L.positive _ h).le

theorem freeze_iff (u : I → ℝ) : newQ L u 0 = oldQ L u ↔ L.Bt (L.A.symm u) = 0 := by
  rw [← sub_eq_zero,schur_identity,residual,zero_sub]
  constructor
  · intro h
    by_contra hn
    have hp := L.positive (L.N.symm (-(L.Bt (L.A.symm u)))) (by simpa using hn)
    rw [L.N.apply_symm_apply,h] at hp
    exact lt_irrefl _ hp
  · intro h
    simp [h,dot]

def unitVec [DecidableEq I] (i : I) : I → ℝ := fun j => if j = i then 1 else 0

theorem block_diagonal_iff [DecidableEq I] :
    (∀ i, newQ L (unitVec i) 0 = oldQ L (unitVec i)) ↔ L.B = 0 := by
  constructor
  · intro frozen
    apply LinearMap.ext
    intro y
    have e : L.A.symm (L.B y) = 0 := by
      funext i
      have d := L.symmetric (L.A.symm (unitVec i)) (L.A.symm (L.B y))
      rw [L.A.apply_symm_apply, L.A.apply_symm_apply, L.adjoint,
        (freeze_iff L _).mp (frozen i)] at d
      simpa [dot,unitVec] using d
    simpa using congrArg L.A e
  · intro h i
    simp [newQ,firstSol,h,oldQ,dot]

theorem universal_freeze [DecidableEq I] :
    (∀ u, newQ L u 0 = oldQ L u) ↔ L.B = 0 := by
  constructor
  · exact fun h => (block_diagonal_iff L).mp fun i => h _
  · intro h u
    simp [newQ,firstSol,h,oldQ,dot]

theorem all_ticks {ι : Type} (prefixes : ι → Blocks I J) [DecidableEq I] :
    (∀ t u, newQ (prefixes t) u 0 = oldQ (prefixes t) u) ↔
      ∀ t, (prefixes t).B = 0 := by
  simp only [universal_freeze]

theorem scalar_accrual (r ν : ℝ) (hν : 0 < ν) :
    0 ≤ r^2/ν ∧ (r^2/ν = 0 ↔ r = 0) :=
  ⟨div_nonneg (sq_nonneg _) hν.le, by simp [hν.ne']⟩

theorem singleton_witness [Nonempty I] (cost : I → ℝ) :
    ∃ i, (∑ j, cost j) ≤ (Fintype.card I : ℝ) * cost i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ cost Finset.univ_nonempty
  exact ⟨i, by simpa using Finset.sum_le_sum hi⟩

end Blocks


/-! CT3. Compile the ancestor DAG in topological order, inlining exact nodes.
The state holds source and previous private registers. Only the output of each
fresh kernel is written. A blocked path stops propagating differences. -/
section Lineage

abbrev State (Y : Type) := ℕ → Y

structure Gate (Y : Type) [MeasurableSpace Y] where
  key : ℕ
  reads : Finset ℕ
  mu : ℝ
  K : Kernel (State Y) Y
  markov : IsMarkovKernel K
  depends : ∀ x y, (∀ i ∈ reads, x i = y i) → K x = K y

attribute [instance] Gate.markov

def agree (D : Finset ℕ) (x y : State Y) := ∀ i, i ∉ D → x i = y i

def put (i : ℕ) (p : State Y × Y) := Function.update p.1 i p.2

private theorem put_meas (i : ℕ) : Measurable (put (Y := Y) i) := by
  apply Measurable.of_eval
  intro j
  by_cases e : j = i
  · subst j
    simpa [put] using (measurable_snd : Measurable (fun p : State Y × Y => p.2))
  · simp only [put,Function.update_of_ne e]
    exact (measurable_pi_apply j).comp measurable_fst

def transition (e : Gate Y) : Kernel (State Y) (State Y) :=
  (Kernel.prod Kernel.id e.K).map (put e.key)

instance step_markov (e : Gate Y) : IsMarkovKernel (transition e) :=
  Kernel.IsMarkovKernel.map _ (put_meas _)

private theorem eval_step (e : Gate Y) (x : State Y) {f : State Y → ℝ} (hf : Test f) :
    (∫ z, f z ∂transition e x) = ∫ t, f (Function.update x e.key t) ∂e.K x := by
  rw [transition, Kernel.map_apply _ (put_meas _), Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map (put_meas _) (by fun_prop),
    integral_map ((put_meas e.key).comp (show Measurable (Prod.mk x : Y → State Y × Y) by fun_prop)).aemeasurable hf.1.aestronglyMeasurable]
  rfl

def spill (D : Finset ℕ) (e : Gate Y) : Finset ℕ :=
  if Disjoint D e.reads then D else insert e.key D

def next (pay : Gate Y → Bool) (D : Finset ℕ) (e : Gate Y) :=
  if pay e then D else spill D e

def uniformAt (D : Finset ℕ) (e : Gate Y) :=
  ∀ x y, agree D x y → GDP (e.K x) (e.K y) e.mu

def fee (pay : Gate Y → Bool) (e : Gate Y) := if pay e then e.mu else 0

private theorem aligned {D : Finset ℕ} {x y : State Y} (h : agree D x y) (e : Gate Y)
    (p : GDP (e.K x) (e.K y) a) : Rel (agree D) (transition e x) (transition e y) a := by
  intro f g hf hg test
  rw [eval_step _ _ hf,eval_step _ _ hg]
  refine equal_rel.mpr p _ _ ⟨hf.1.comp (measurable_update x), fun t => hf.2 _⟩
    ⟨hg.1.comp (measurable_update y), fun t => hg.2 _⟩ ?_
  rintro t _ rfl
  apply test
  intro i hi
  by_cases he : i = e.key
  · subst i
    simp
  · simpa only [Function.update_of_ne he] using h i hi

private theorem unpaid {D : Finset ℕ} {x y : State Y} (h : agree D x y) (e : Gate Y) :
    Rel (agree (spill D e)) (transition e x) (transition e y) 0 := by
  unfold spill
  split
  · next hd =>
    have sameK := e.depends x y (fun i hi => h i (fun hi' => Finset.disjoint_left.mp hd hi' hi))
    exact aligned h e (by rw [sameK]; exact same _)
  · intro f g hf hg test z hz
    rw [eval_step _ _ hf] at hz
    rw [eval_step _ _ hg,add_zero]
    have all (t s : Y) :
        g (Function.update y e.key s) ≤ f (Function.update x e.key t) := by
      apply test
      intro i hi
      simp only [Finset.mem_insert,not_or] at hi
      simp only [Function.update_of_ne hi.1,h i hi.2]
    have le (s : Y) : g (Function.update y e.key s) ≤ Phi z := by
      have tf : Test (fun t => f (Function.update x e.key t)) :=
        ⟨hf.1.comp (measurable_update x),fun t => hf.2 _⟩
      have v := integral_mono (integrable_const _) (tf.int (e.K x)) (fun t => all t s)
      exact le_trans (by simpa using v) hz
    have tg : Test (fun t => g (Function.update y e.key t)) :=
      ⟨hg.1.comp (measurable_update y),fun t => hg.2 _⟩
    simpa using integral_mono (tg.int (e.K y)) (integrable_const _) le

def reach (pay : Gate Y → Bool) : Finset ℕ → List (Gate Y) → Finset ℕ
  | D, [] => D
  | D, e::es => reach pay (next pay D e) es

def cost (pay : Gate Y → Bool) : List (Gate Y) → ℝ
  | [] => 0
  | e::es => fee pay e ^ 2 + cost pay es

def valid (pay : Gate Y → Bool) : Finset ℕ → List (Gate Y) → Prop
  | _, [] => True
  | D, e::es => (pay e = true → uniformAt D e) ∧ valid pay (next pay D e) es

def runNet : List (Gate Y) → Measure (State Y) → Measure (State Y)
  | [], P => P
  | e::es, P => runNet es (transition e ∘ₘ P)

private theorem execute (pay : Gate Y → Bool) (es : List (Gate Y)) (D : Finset ℕ)
    (cert : valid pay D es) {A B : Measure (State Y)} [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] (ha : 0 ≤ a) (h : Rel (agree D) A B a) :
    Rel (agree (reach pay D es)) (runNet es A) (runNet es B)
      (Real.sqrt (a^2+cost pay es)) := by
  induction es generalizing D A B a with
  | nil => simpa [reach,runNet,cost,Real.sqrt_sq ha] using h
  | cons e es ih =>
    have loc (x y : State Y) (r : agree D x y) :
        Rel (agree (next pay D e)) (transition e x) (transition e y) (fee pay e) := by
      unfold next fee
      by_cases hp : pay e = true
      · rw [ite_eq_left hp,ite_eq_left hp]
        exact aligned r e (cert.1 hp x y r)
      · rw [ite_eq_right hp,ite_eq_right hp]
        exact unpaid r e
    have p := ih _ cert.2 (Real.sqrt_nonneg _) (rel_bind h _ _ loc)
    rw [Real.sq_sqrt (by positivity),add_assoc] at p
    exact p

def observe (out : State Y → X) (es : List (Gate Y)) (x : State Y) :=
  (runNet es (Measure.dirac x)).map out

theorem separating_plan (pay : Gate Y → Bool) (es : List (Gate Y)) (D : Finset ℕ)
    (cert : valid pay D es) {x y : State Y} (ini : agree D x y)
    (out : State Y → X) (hm : Measurable out)
    (blocked : ∀ l r, agree (reach pay D es) l r → out l = out r) :
    GDP (observe out es x) (observe out es y) (Real.sqrt (cost pay es)) := by
  have start : Rel (agree D) (Measure.dirac x) (Measure.dirac y) 0 := by
    intro f g hf hg rel z hz
    rw [integral_dirac' _ _ hf.1.stronglyMeasurable] at hz
    rw [integral_dirac' _ _ hg.1.stronglyMeasurable,add_zero]
    exact (rel x y ini).trans hz
  have r := execute pay es D cert le_rfl start
  rw [zero_pow (by decide : 2 ≠ 0),zero_add] at r
  intro f hf
  unfold observe
  rw [integral_map hm.aemeasurable hf.1.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.1.aestronglyMeasurable]
  have t : Test (fun z => f (out z)) := ⟨hf.1.comp hm,fun z => hf.2 _⟩
  exact r _ _ t t (fun l s hs => by rw [blocked l s hs])

def frontier (u : ℕ) (e : Gate Y) := decide (u ∈ e.reads)

theorem source_frontier (u : ℕ) (es : List (Gate Y))
    (source : ∀ e ∈ es, u ∈ e.reads → uniformAt {u} e)
    {x y : State Y} (ini : agree {u} x y) (out : State Y → X) (hm : Measurable out)
    (noExact : ∀ l r, agree {u} l r → out l = out r) :
    GDP (observe out es x) (observe out es y) (Real.sqrt (cost (frontier u) es)) := by
  have pair : valid (frontier u) {u} es ∧ reach (frontier u) {u} es = {u} := by
    induction es with
    | nil => exact ⟨trivial,rfl⟩
    | cons e es ih =>
      have n : next (frontier u) {u} e = {u} := by
        by_cases hu : u ∈ e.reads <;> simp [next,frontier,spill,hu]
      have p := ih (fun d hd => source d (List.mem_cons_of_mem _ hd))
      rw [valid,reach,n]
      exact ⟨⟨fun h => source e (by simp) (of_decide_eq_true h),p.1⟩,p.2⟩
  exact separating_plan _ _ _ pair.1 ini out hm (by rw [pair.2]; exact noExact)

def inputPrivate : Finset ℕ → List (Gate Y) → Prop
  | _, [] => True
  | D, e::es => uniformAt D e ∧ inputPrivate (spill D e) es

private theorem spill_subset {D F : Finset ℕ} (sub : D ⊆ F) (e : Gate Y) (pay : Gate Y → Bool) :
    next pay D e ⊆ spill F e := by
  have s : F ⊆ spill F e := by
    unfold spill
    split
    · exact Finset.Subset.refl _
    · exact Finset.subset_insert _ _
  unfold next
  split
  · exact sub.trans s
  · by_cases h : Disjoint F e.reads
    · rw [spill,ite_eq_left (Disjoint.mono_left sub h)]
      exact sub.trans s
    · unfold spill
      rw [ite_eq_right h]
      split
      · exact sub.trans (Finset.subset_insert _ _)
      · exact Finset.insert_subset_insert _ sub

private theorem input_valid (pay : Gate Y → Bool) (es : List (Gate Y)) {D F : Finset ℕ}
    (sub : D ⊆ F) (ip : inputPrivate F es) : valid pay D es := by
  induction es generalizing D F with
  | nil => trivial
  | cons e es ih =>
    exact ⟨fun _ x y h => ip.1 x y (fun i hi => h i (fun k => hi (sub k))),
      ih (spill_subset sub e pay) ip.2⟩

def cut (C : Finset ℕ) (e : Gate Y) := decide (e.key ∈ C)

def separates (u : ℕ) (out : State Y → X) (es : List (Gate Y)) (C : Finset ℕ) :=
  ∀ l r, agree (reach (cut C) {u} es) l r → out l = out r

theorem input_cut (u : ℕ) (es : List (Gate Y)) (ip : inputPrivate {u} es)
    {x y : State Y} (ini : agree {u} x y) (out : State Y → X) (hm : Measurable out)
    (C : Finset ℕ) (sep : separates u out es C) :
    GDP (observe out es x) (observe out es y) (Real.sqrt (cost (cut C) es)) :=
  separating_plan _ _ _ (input_valid _ _ (Finset.Subset.refl _) ip) ini out hm sep

theorem minimum_cut (u : ℕ) (es : List (Gate Y)) (ip : inputPrivate {u} es)
    {x y : State Y} (ini : agree {u} x y) (out : State Y → X) (hm : Measurable out)
    (cuts : Finset (Finset ℕ)) (ne : cuts.Nonempty)
    (sep : ∀ C ∈ cuts, separates u out es C) :
    ∃ C ∈ cuts, (∀ B ∈ cuts, cost (cut C) es ≤ cost (cut B) es) ∧
      GDP (observe out es x) (observe out es y) (Real.sqrt (cost (cut C) es)) := by
  obtain ⟨C,hC,lo⟩ := Finset.exists_min_image cuts (fun B => cost (cut B) es) ne
  exact ⟨C,hC,lo,input_cut u es ip ini out hm C (sep C hC)⟩

end Lineage

/-! CT3.b(iii). Raw observations under world x are X=a*x+Z1,
Y=b*x+Z2. The second gate publishes r*(X/a)+Y/b. -/

theorem gaussian_parameter (ha : 0 < a) :
    GDP (N 0) (N a) m ↔ a ≤ m := exact_shift (scalar a) ha rfl

theorem fixed_parent (ha : 0 < a) (y : ℝ) :
    GDP ((N 0).map (fun t => y+t/a)) ((N a).map (fun t => y+t/a)) a :=
  map_privacy ((gaussian_parameter ha).mpr le_rfl) _ (by fun_prop)

private theorem rescaled {d : ℝ} (hd : 0 < d) (hv : 0 < (v:ℝ)) :
    GDP (gaussianReal 0 v) (gaussianReal d v) m ↔ d / Real.sqrt v ≤ m := by
  let s := Real.sqrt v
  have hp : 0 < s := Real.sqrt_pos.mpr hv
  have ev : square s = v := Subtype.ext (Real.sq_sqrt hv.le)
  have scales (t : ℝ) : (N t).map (fun x => s*x) = gaussianReal (s*t) v := by
    unfold N
    rw [gaussianReal_map_const_mul, mul_one]
    exact congrArg _ ev
  have l : (N 0).map (fun x => s*x) = gaussianReal 0 v := by rw [scales,mul_zero]
  have r : (N (d/s)).map (fun x => s*x) = gaussianReal d v := by
    rw [scales,mul_div_cancel₀ _ hp.ne']
  rw [← l, ← r, ← gaussian_parameter (div_pos hd hp)]
  constructor
  · intro h
    have h' := map_privacy h (fun x => x/s) (by fun_prop)
    have e : (fun x : ℝ => x/s) ∘ (fun x => s*x) = id := by
      funext x
      simp [mul_div_cancel_left₀ _ hp.ne']
    rwa [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop),
      e,Measure.map_id,Measure.map_id] at h'
  · exact fun h => map_privacy h _ (by fun_prop)

def release (a b r : ℝ) (z : ℝ × ℝ) := (r/a)*z.1 + (1/b)*z.2

theorem two_edge_exact {r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < 1+r) :
    GDP (((N 0).prod (N 0)).map (release a b r))
        (((N a).prod (N b)).map (release a b r)) m ↔
      (1+r) / Real.sqrt ((r/a)^2+(1/b)^2) ≤ m := by
  have law (t u : ℝ) : (N t).map (fun x => u*x) = gaussianReal (u*t) (square u) := by
    unfold N square
    rw [gaussianReal_map_const_mul,mul_one]
    rfl
  have p (t u : ℝ) := sum_law (measurable_const_mul _) (measurable_const_mul _)
    (law t (r/a)) (law u (1/b))
  have e : r/a*a + 1/b*b = 1+r := by rw [div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ hb.ne',add_comm]
  unfold release
  rw [p 0 0,p a b,mul_zero,mul_zero,add_zero,e]
  exact rescaled hr (show 0 < (r/a)^2+(1/b)^2 by positivity)

theorem cut_window (ha : 0 < a) (hb : 0 < b) :
    ¬ GDP (((N 0).prod (N 0)).map (release a b 1))
        (((N a).prod (N b)).map (release a b 1)) b ↔ b^2 < 3*a^2 := by
  rw [two_edge_exact ha hb (by norm_num),not_le,lt_div_iff₀ (by positivity)]
  have e := Real.sq_sqrt (show 0 ≤ (1/a)^2+(1/b)^2 by positivity)
  rw [← sq_lt_sq₀ (by positivity) (by positivity),mul_pow,e]
  field_simp
  constructor <;> intro h <;> nlinarith

theorem sqrt_two_separation (ha : 0 < a) :
    (GDP (((N 0).prod (N 0)).map (release a a 1))
         (((N a).prod (N a)).map (release a a 1)) m ↔ Real.sqrt 2 * a ≤ m) ∧
    ¬ GDP (((N 0).prod (N 0)).map (release a a 1))
         (((N a).prod (N a)).map (release a a 1)) a := by
  refine ⟨?_, (cut_window ha ha).mpr (by nlinarith [sq_pos_of_pos ha])⟩
  rw [two_edge_exact ha ha (by norm_num)]
  have e : (1/a)^2+(1/a)^2 = 2/a^2 := by ring
  rw [e,Real.sqrt_div (by norm_num),Real.sqrt_sq ha.le]
  have f : (1+1)/(Real.sqrt 2/a) = Real.sqrt 2*a := by
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [f]

theorem dual_residual (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    (a^2+b^2)*((r/a)^2+(1/b)^2) - (1+r)^2 = (a/b-b*r/a)^2 := by
  field_simp
  ring

theorem weighted_attainment (ha : 0 < a) (hb : 0 < b) :
    GDP (((N 0).prod (N 0)).map (release a b ((a/b)^2)))
        (((N a).prod (N b)).map (release a b ((a/b)^2))) m ↔
      Real.sqrt (a^2+b^2) ≤ m := by
  let r := (a/b)^2
  have hr : 0 < 1+r := by unfold r; positivity
  rw [two_edge_exact ha hb hr]
  have e := dual_residual ha hb r
  have z : a/b-b*r/a = 0 := by unfold r; field_simp; ring
  rw [z,zero_pow (by decide : 2 ≠ 0),sub_eq_zero] at e
  have h : (1+r)/Real.sqrt ((r/a)^2+(1/b)^2) = Real.sqrt (a^2+b^2) := by
    rw [div_eq_iff (by positivity), ← Real.sqrt_mul (by positivity),e,Real.sqrt_sq hr.le]
  rw [h]


/-! Closed-interval trade-off curves, including the two endpoints. -/
abbrev Prob := Icc (0 : ℝ) 1

def level (z : ℝ) : Prob := ⟨Phi z,(phi_bounds z).1.le,(phi_bounds z).2.le⟩

def trade (P Q : Measure X) (p : Prob) : Prob :=
  sInf {r : Prob | ∃ f, Test f ∧ (∫ x, f x ∂P) ≤ p.val ∧ r.val = 1 - ∫ x, f x ∂Q}

def gaussianCurve (m : ℝ) : Prob → Prob := trade (N 0) (N m)

theorem trade_test [IsProbabilityMeasure Q] (p : Prob) {f : X → ℝ} (hf : Test f)
    (h : (∫ x, f x ∂P) ≤ p.val) :
    (trade P Q p).val ≤ 1 - ∫ x, f x ∂Q := by
  have hb := hf.mean Q
  let r : Prob := ⟨1 - ∫ x, f x ∂Q, sub_nonneg.mpr hb.2, sub_le_self _ hb.1⟩
  change trade P Q p ≤ r
  exact sInf_le ⟨f,hf,h,rfl⟩

theorem curve_at_level (hm : 0 ≤ m) (z : ℝ) :
    (gaussianCurve m (level z)).val = G m z := by
  have g : GDP (N 0) (N m) m := by
    rcases hm.eq_or_lt with h | h
    · subst m
      exact same _
    · exact (gaussian_parameter h).mpr le_rfl
  apply le_antisymm
  · have size : (∫ x, hit (-z) x ∂N 0) ≤ (level z).val := by
      rw [tail,zero_sub,neg_neg]
      exact le_rfl
    have e := trade_test (Q := N m) _ (hit_test _) size
    rw [tail,show m- -z = z+m by ring] at e
    exact e
  · have hm' : G m z ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (phi_bounds _).2.le, sub_le_self _ (phi_bounds _).1.le⟩
    change (⟨G m z, hm'⟩ : Prob) ≤ trade (N 0) (N m) (level z)
    apply le_sInf
    rintro r ⟨f,hf,hp,hr⟩
    change 1 - Phi (z+m) ≤ r.val
    rw [hr]
    exact sub_le_sub_left (g f hf z hp) _

theorem tradeoff_iff [IsProbabilityMeasure Q] (hm : 0 ≤ m) :
    GDP P Q m ↔ ∀ p, gaussianCurve m p ≤ trade P Q p := by
  constructor
  · intro h p
    apply le_sInf
    rintro r ⟨f,hf,hp,hr⟩
    change (gaussianCurve m p).val ≤ r.val
    rw [hr]
    rcases p.property.1.eq_or_lt with e | e
    · have eq : (∫ x, f x ∂Q) ≤ 0 := by
        by_contra! hq
        obtain ⟨t,ht⟩ := quantile (show 0 < (∫ x, f x ∂Q)/2 by positivity)
          (show (∫ x, f x ∂Q)/2 < 1 by linarith [(hf.mean Q).2])
        have j := h _ hf (t-m) (hp.trans (by rw [← e]; exact (phi_bounds _).1.le))
        rw [sub_add_cancel,ht] at j
        linarith
      exact (gaussianCurve m p).property.2.trans (by linarith)
    rcases p.property.2.eq_or_lt with u | u
    · have ht : Test (fun _ : ℝ => (1:ℝ)) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
      have j := trade_test (P := N 0) (Q := N m) p ht (by simp [u])
      simp only [integral_const,probReal_univ,one_smul,sub_self] at j
      exact j.trans (sub_nonneg.mpr (hf.mean Q).2)
    obtain ⟨z,hz⟩ := quantile e u
    have ep : p = level z := Subtype.ext hz.symm
    rw [ep,curve_at_level hm]
    exact sub_le_sub_left (h f hf z (hp.trans hz.ge)) _
  · intro h f hf z hz
    have j : (gaussianCurve m (level z)).val ≤ 1 - ∫ x, f x ∂Q :=
      le_trans (show (gaussianCurve m (level z)).val ≤ (trade P Q (level z)).val from
        h _) (trade_test _ hf hz)
    rw [curve_at_level hm,G] at j
    linarith

theorem closed_curve_order (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ p, gaussianCurve b p ≤ gaussianCurve a p := by
  have h : GDP (N 0) (N a) a := by
    rcases ha.eq_or_lt with e | e
    · subst a
      exact same _
    · exact (gaussian_parameter e).mpr le_rfl
  exact (tradeoff_iff (ha.trans hab)).mp (fun f hf => roc_weaken (h f hf) hab)

/-! Invertible recodings preserve the entire test region. -/
theorem recoverable (f : X → Y) (g : Y → X) (hf : Measurable f) (hg : Measurable g)
    (left : Function.LeftInverse g f) :
    GDP (P.map f) (Q.map f) m ↔ GDP P Q m := by
  constructor
  · intro h
    have j := map_privacy h g hg
    rwa [Measure.map_map hg hf,Measure.map_map hg hf,left.id,Measure.map_id,Measure.map_id] at j
  · exact fun h => map_privacy h _ hf

theorem white_exact [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : List ℝ} (h : White s P Q) (hm : 0 ≤ m) :
    GDP P Q m ↔ energy s ≤ m^2 := by
  obtain ⟨D,q,hd,e⟩ := white_shift h
  rcases (NNReal.coe_nonneg q).eq_or_lt with z | z
  · have g := shift_bound hd
    rw [← e,← z]
    rw [← z,Real.sqrt_zero] at g
    exact ⟨fun _ => sq_nonneg _,fun _ f hf => roc_weaken (g f hf) hm⟩
  · rw [exact_shift hd (Real.sqrt_pos.mpr z) (Real.sq_sqrt z.le).symm,
      e,Real.sqrt_le_iff,and_iff_right hm]

/-- W is the inverse noise factor and V the inverse covariance.
The adjoint identity is WᵀW = V, tested on every pair of vectors. -/
theorem mahalanobis {I : Type} [Fintype I] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : List ℝ} (h : White s P Q) (hm : 0 ≤ m)
    (f : X → Y) (g : Y → X) (hf : Measurable f) (hg : Measurable g)
    (left : Function.LeftInverse g f) (W V : (I → ℝ) →ₗ[ℝ] (I → ℝ))
    (factor : ∀ x y, dot (W x) (W y) = dot x (V y))
    (u : I → ℝ) (coords : energy s = dot (W u) (W u)) :
    GDP (P.map f) (Q.map f) m ↔ dot u (V u) ≤ m^2 := by
  rw [recoverable f g hf hg left,white_exact h hm,coords,factor]

section BlockRefinements
variable {I J : Type} [Fintype I] [Fintype J]

theorem solve_unique (L : Blocks I J) (u : I → ℝ) (z : J → ℝ)
    (x : I → ℝ) (y : J → ℝ) (h₁ : L.A x + L.B y = u) (h₂ : L.Bt x + L.D y = z) :
    x = firstSol L u z ∧ y = lastSol L u z := by
  have e : x = L.A.symm u - L.A.symm (L.B y) := by
    rw [← h₁,map_add,L.A.symm_apply_apply,add_sub_cancel_right]
  have hy : y = lastSol L u z := by
    rw [lastSol, ← L.N.injective.eq_iff,L.N.apply_symm_apply,L.schur,residual,← h₂]
    rw [e, map_sub]
    abel
  exact ⟨by rw [firstSol,← hy,e],hy⟩

theorem schur_scalar (L : Blocks I Unit) (u : I → ℝ) {ν : ℝ} (pos : 0 < ν)
    (hν : ∀ t, L.N t () = ν * t ()) :
    newQ L u 0 - oldQ L u = (L.Bt (L.A.symm u) ())^2 / ν := by
  let g := L.Bt (L.A.symm u)
  have h := hν (L.N.symm (-g))
  rw [L.N.apply_symm_apply] at h
  have t : L.N.symm (-g) () = -g () / ν := by
    rw [eq_div_iff pos.ne',mul_comm]
    exact h.symm
  rw [schur_identity,residual,zero_sub]
  change dot (-g) (L.N.symm (-g)) = g () ^ 2 / ν
  simp only [dot,Fintype.sum_unique,show (default : Unit) = () by rfl,t,Pi.neg_apply]
  ring

theorem diagonal_clock {ι : Type} (I : ι → Type) [∀ t, Fintype (I t)]
    [∀ t, DecidableEq (I t)] (L : ∀ t, Blocks (I t) J) :
    (∀ t i, newQ (L t) (unitVec i) 0 = oldQ (L t) (unitVec i)) ↔
      ∀ t, (L t).B = 0 := by
  simp only [block_diagonal_iff]

theorem quantitative_freeze [Nonempty I] [DecidableEq I] (L : Blocks I J)
    (h : L.B ≠ 0) :
    ∃ i, 0 < newQ L (unitVec i) 0 - oldQ L (unitVec i) ∧
      (∑ j, (newQ L (unitVec j) 0 - oldQ L (unitVec j))) ≤
        (Fintype.card I : ℝ) * (newQ L (unitVec i) 0 - oldQ L (unitVec i)) := by
  let d := fun i => newQ L (unitVec i) 0 - oldQ L (unitVec i)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have p : 0 < d i := by
    by_contra! hz
    apply h
    apply (block_diagonal_iff L).mp
    intro j
    exact le_antisymm (sub_nonpos.mp ((hi j (Finset.mem_univ _)).trans hz)) (schur_monotone _ _ _)
  refine ⟨i,p,?_⟩
  change (∑ j, d j) ≤ _ * d i
  simpa using Finset.sum_le_sum hi

end BlockRefinements

theorem weighted_cut_fails (ha : 0 < a) (hb : 0 < b) :
    ¬ GDP (((N 0).prod (N 0)).map (release a b ((a/b)^2)))
        (((N a).prod (N b)).map (release a b ((a/b)^2))) b := by
  rw [weighted_attainment ha hb,Real.sqrt_le_iff]
  exact fun h => (not_lt_of_ge h.2) (lt_add_of_pos_left _ (sq_pos_of_pos ha))

/-- A fixed finite second-edge budget cannot cover unbounded variation in the parent. -/
theorem unbounded_parent (m : ℝ) : ∃ y : ℝ, ¬ GDP (N 0) (N y) m := by
  refine ⟨|m|+1,?_⟩
  rw [gaussian_parameter (by positivity)]
  exact not_le.mpr ((le_abs_self _).trans_lt (lt_add_one _))

/-! Graph form: a surviving directed path is a subsequence of gates.
In a single-assignment DAG the register names are vertex names. -/
section Paths
inductive Path (pay : Gate Y → Bool) : ℕ → List (Gate Y) → ℕ → Prop
  | idle (i : ℕ) : Path pay i [] i
  | skip {i j : ℕ} {e : Gate Y} {es : List (Gate Y)} :
      Path pay i es j → Path pay i (e::es) j
  | cross {i j : ℕ} {e : Gate Y} {es : List (Gate Y)} :
      pay e = false → i ∈ e.reads → Path pay e.key es j → Path pay i (e::es) j

private theorem next_iff (pay : Gate Y → Bool) (D : Finset ℕ) (e : Gate Y) (j : ℕ) :
    j ∈ next pay D e ↔ j ∈ D ∨
      (j = e.key ∧ pay e = false ∧ ∃ i ∈ D, i ∈ e.reads) := by
  by_cases h : pay e = true
  · simp [next,h]
  · by_cases dis : Disjoint D e.reads
    · have n : ¬ ∃ i ∈ D, i ∈ e.reads := fun ⟨_,hi,he⟩ => Finset.disjoint_left.mp dis hi he
      simp [next,h,spill,dis,n]
    · have n : ∃ i ∈ D, i ∈ e.reads := Finset.not_disjoint_iff.mp dis
      simp [next,h,spill,dis,n,or_comm]

theorem path_iff (pay : Gate Y → Bool) (D : Finset ℕ) (es : List (Gate Y)) (j : ℕ) :
    j ∈ reach pay D es ↔ ∃ i ∈ D, Path pay i es j := by
  induction es generalizing D with
  | nil =>
    constructor
    · exact fun h => ⟨j,h,Path.idle j⟩
    · rintro ⟨i,hi,p⟩
      cases p
      exact hi
  | cons e es ih =>
    rw [reach,ih]
    constructor
    · rintro ⟨i,hi,p⟩
      rcases (next_iff _ _ _ _).mp hi with hd | ⟨rfl,hp,k,hk,hread⟩
      · exact ⟨i,hd,Path.skip p⟩
      · exact ⟨k,hk,Path.cross hp hread p⟩
    · rintro ⟨i,hi,p⟩
      cases p with
      | skip q => exact ⟨i,(next_iff _ _ _ _).mpr (.inl hi),q⟩
      | cross hp he q => exact ⟨e.key,(next_iff _ _ _ _).mpr (.inr ⟨rfl,hp,i,hi,he⟩),q⟩

def stops (u : ℕ) (parents : Finset ℕ) (es : List (Gate Y)) (C : Finset ℕ) :=
  ∀ j ∈ parents, ¬ Path (cut C) u es j

theorem path_minimum (u : ℕ) (es : List (Gate Y)) (ip : inputPrivate {u} es)
    {x y : State Y} (ini : agree {u} x y) (out : State Y → X) (hm : Measurable out)
    (parents : Finset ℕ) (depends : ∀ l r, (∀ i ∈ parents, l i = r i) → out l = out r)
    (witness : ∃ C ⊆ (es.map Gate.key).toFinset, stops u parents es C) :
    ∃ C ⊆ (es.map Gate.key).toFinset, stops u parents es C ∧
      (∀ B ⊆ (es.map Gate.key).toFinset, stops u parents es B → cost (cut C) es ≤ cost (cut B) es) ∧
      GDP (observe out es x) (observe out es y) (Real.sqrt (cost (cut C) es)) := by
  classical
  let cuts := (es.map Gate.key).toFinset.powerset.filter (stops u parents es)
  have mem (c : Finset ℕ) : c ∈ cuts ↔ c ⊆ (es.map Gate.key).toFinset ∧ stops u parents es c :=
    by simp [cuts]
  obtain ⟨w,hw,sw⟩ := witness
  have ne : cuts.Nonempty := ⟨w,(mem w).mpr ⟨hw,sw⟩⟩
  have sep (C) (hC : C ∈ cuts) : separates u out es C := by
    intro l r h
    apply depends
    intro i hi
    apply h i
    rw [path_iff]
    rintro ⟨j,hj,p⟩
    rw [Finset.mem_singleton.mp hj] at p
    exact ((mem C).mp hC).2 _ hi p
  obtain ⟨C,hC,lo,safe⟩ := minimum_cut u es ip ini out hm cuts ne sep
  exact ⟨C,((mem C).mp hC).1,((mem C).mp hC).2,
    fun B sub st => lo B ((mem B).mpr ⟨sub,st⟩),safe⟩

end Paths

/- Kernel dependency audit for every public theorem. -/
#print axioms phi_neg
#print axioms phi_zero
#print axioms phi_deriv
#print axioms phi_strict
#print axioms phi_bounds
#print axioms quantile
#print axioms gaussian_order
#print axioms dominance_refl
#print axioms roc_weaken
#print axioms Test.int
#print axioms Test.mean
#print axioms equal_rel
#print axioms same
#print axioms routing
#print axioms phi_certificate
#print axioms sovereign
#print axioms scalar
#print axioms tensor
#print axioms hit_test
#print axioms tail
#print axioms exact_shift
#print axioms tensor_exact
#print axioms adaptive
#print axioms postprocess
#print axioms rel_bind
#print axioms adaptive_composition
#print axioms map_privacy
#print axioms shift_bound
#print axioms white_shift
#print axioms signed_energy
#print axioms ct2d
#print axioms dot_sub
#print axioms block_solve
#print axioms schur_identity
#print axioms schur_monotone
#print axioms freeze_iff
#print axioms block_diagonal_iff
#print axioms universal_freeze
#print axioms all_ticks
#print axioms scalar_accrual
#print axioms singleton_witness
#print axioms separating_plan
#print axioms source_frontier
#print axioms input_cut
#print axioms minimum_cut
#print axioms gaussian_parameter
#print axioms fixed_parent
#print axioms two_edge_exact
#print axioms cut_window
#print axioms sqrt_two_separation
#print axioms dual_residual
#print axioms weighted_attainment
#print axioms trade_test
#print axioms curve_at_level
#print axioms tradeoff_iff
#print axioms closed_curve_order
#print axioms recoverable
#print axioms white_exact
#print axioms mahalanobis
#print axioms solve_unique
#print axioms schur_scalar
#print axioms diagonal_clock
#print axioms quantitative_freeze
#print axioms weighted_cut_fails
#print axioms unbounded_parent
#print axioms path_iff
#print axioms path_minimum

end GaussianDP

