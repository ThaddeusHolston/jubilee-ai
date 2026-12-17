import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Finset
namespace V6M22

/-! The two PSD branches are Q and F = Q + H. The budget b is already
squared. All comparisons use energy units, including the margin. -/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
         {ι : Type*} {r : ℕ}
abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E
def quad (A : Op E) (y : E) : ℝ := ⟪A y, y⟫_ℝ

structure Fit (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  μ : E
  Q : Op E
  F : Op E
  b : ℝ

def energy (a : Fit E) (y : E) : ℝ := max (quad a.Q y) (quad a.F y - a.b)
def score (a : Fit E) (x : E) : ℝ := energy a (x - a.μ)

section Basis
variable (u : Fin r → E) (w : Fin r → ℝ)

/-- Spectral multiplier on the tangent axes, identity on their complement. -/
def axes : Op E :=
  ContinuousLinearMap.id ℝ E +
    ∑ i, (innerSL ℝ (u i)).smulRight ((w i - 1) • u i)

def ellipsoid (μ : E) (b : ℝ) : Fit E := ⟨μ, axes u 0, axes u w, b⟩

private theorem axes_apply (y : E) :
    axes u w y = y + ∑ i, ((w i - 1) * ⟪u i, y⟫_ℝ) • u i := by
  simp only [axes, add_apply, ContinuousLinearMap.id_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul, mul_comm]

private theorem axes_quad (y : E) :
    quad (axes u w) y = ‖y‖^2 - (∑ i, ⟪u i, y⟫_ℝ^2) + ∑ i, w i * ⟪u i, y⟫_ℝ^2 := by
  rw [quad, axes_apply, inner_add_left, real_inner_self_eq_norm_sq, sum_inner]
  simp only [real_inner_smul_left, mul_assoc, ← sq, sub_mul, one_mul, sum_sub_distrib]
  ring

variable {u} (hu : Orthonormal ℝ u)
include hu

private theorem axes_sq (y : E) :
    ‖axes u w y‖^2 = ‖y‖^2 - (∑ i, ⟪u i, y⟫_ℝ^2) + ∑ i, w i ^ 2 * ⟪u i, y⟫_ℝ^2 := by
  let v := fun i => (w i - 1) * ⟪u i, y⟫_ℝ
  rw [axes_apply, norm_add_sq_real, real_inner_comm, ← real_inner_self_eq_norm_sq
    (∑ i, v i • u i), sum_inner, sum_inner, mul_sum]
  rw [add_assoc, ← sum_add_distrib, sub_eq_add_neg, add_assoc,
      ← sum_neg_distrib, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [real_inner_smul_left, hu.inner_right_fintype v i]
  unfold v
  ring

/-- Algebraic seam to the explicit residual used by the quotient router. -/
theorem compact_bridge (μ x : E) (b : ℝ) :
    let y := x - μ
    score (ellipsoid u w μ b) x =
      ‖y - ∑ i, ⟪u i, y⟫_ℝ • u i‖^2 + max 0 ((∑ i, w i * ⟪u i, y⟫_ℝ^2) - b) := by
  intro y
  have hz : axes u 0 y = y - ∑ i, ⟪u i, y⟫_ℝ • u i := by
    simp [axes_apply, sub_eq_add_neg, sum_neg_distrib]
  change max (quad (axes u 0) y) (quad (axes u w) y - b) = _
  rw [← hz, axes_sq _ hu, axes_quad, axes_quad, add_max]
  simp only [Pi.zero_apply, zero_mul, zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero]
  rw [← add_sub_assoc]

private theorem bessel (x : E) : ∑ i, ⟪u i, x⟫_ℝ^2 ≤ ‖x‖^2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using hu.sum_inner_products_le (s := univ) x

theorem axes_cap (L : ℝ) (hL : 1 ≤ L) (hw : ∀ i, |w i| ≤ L) : ‖axes u w‖ ≤ L := by
  have hl : 0 ≤ L := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ hl
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hl (norm_nonneg _)), axes_sq _ hu, mul_pow]
  have h : ∑ i, w i ^ 2 * ⟪u i, x⟫_ℝ^2 ≤ L^2 * ∑ i, ⟪u i, x⟫_ℝ^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      ((sq_le_sq).mpr ((hw i).trans (le_abs_self L))) (sq_nonneg _)
  linarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ L^2 by nlinarith))
    (sub_nonneg.mpr (bessel hu x))]

theorem axes_floor (m : ℝ) (hm : m ≤ 1) (hw : ∀ i, m ≤ w i) (x : E) :
    m * ‖x‖^2 ≤ quad (axes u w) x := by
  rw [axes_quad]
  have h : m * (∑ i, ⟪u i, x⟫_ℝ^2) ≤ ∑ i, w i * ⟪u i, x⟫_ℝ^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
  linarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr (bessel hu x))]
end Basis

def Floor (a : Fit E) : Prop := ∃ m : ℝ, 0 < m ∧ ∀ y, m * ‖y‖^2 ≤ quad a.F y

/-- Finite K, heterogeneous ranks, centers, thresholds and coercivity constants. -/
theorem router_accept_bounded [ProperSpace E] [Finite ι] (a : ι → Fit E) (τ : ι → ℝ)
    (h : ∀ i, Floor (a i)) :
    IsCompact (⋃ i, {x | score (a i) x ≤ τ i}) := by
  apply isCompact_iUnion
  intro i
  obtain ⟨m, hm, hl⟩ := h i
  apply (isCompact_closedBall (a i).μ (Real.sqrt ((τ i + (a i).b) / m))).of_isClosed_subset
    (isClosed_le (by unfold score energy quad; fun_prop) continuous_const)
  intro x hx
  have hs := (max_le_iff.mp (show energy (a i) (x - (a i).μ) ≤ τ i from hx)).2
  have hb : ‖x - (a i).μ‖^2 ≤ (τ i + (a i).b) / m := by
    rw [le_div_iff₀ hm]
    linarith [hl (x - (a i).μ)]
  rw [Metric.mem_closedBall, dist_eq_norm]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hb

section Drift
/-- Compare each branch on the old feature and charge movement at the new operator. -/
def cost (A B : Op E) (R η : ℝ) := ‖B - A‖ * R^2 + ‖B‖ * ((2 * R + η) * η)

private theorem bilinear_bound (A : Op E) (y z : E) :
    |⟪A y, z⟫_ℝ| ≤ ‖A‖ * ‖y‖ * ‖z‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm y) (norm_nonneg _))

theorem operator_drift (A B : Op E) (y z : E) (R η : ℝ)
    (hy : ‖y‖ ≤ R) (hd : ‖z - y‖ ≤ η) :
    |quad B z - quad A y| ≤ cost A B R η := by
  have hr := (norm_nonneg _).trans hy
  have he := (norm_nonneg _).trans hd
  have hz : ‖z‖ ≤ R + η := by
    linarith [norm_add_le (z - y) y, show ‖z - y + y‖ = ‖z‖ by rw [sub_add_cancel]]
  have eq : quad B z - quad A y =
      ⟪(B-A) y, y⟫_ℝ + (⟪B (z-y), z⟫_ℝ + ⟪B y, z-y⟫_ℝ) := by
    rw [quad, quad, sub_apply, map_sub, inner_sub_left, inner_sub_left, inner_sub_right]
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (le_trans (add_le_add (bilinear_bound _ _ _)
    ((abs_add_le _ _).trans (add_le_add (bilinear_bound _ _ _) (bilinear_bound _ _ _)))) ?_)
  calc
    _ ≤ ‖B-A‖ * R * R + (‖B‖ * η * (R+η) + ‖B‖ * R * η) := by gcongr
    _ = _ := by unfold cost; ring

def budget (a b : Fit E) (R η : ℝ) :=
  max (cost a.Q b.Q R η) (cost a.F b.F R η + |b.b - a.b|)

theorem epoch_bound (a b : Fit E) (x z : E) (R η : ℝ)
    (hx : ‖x - a.μ‖ ≤ R) (hd : ‖(z - b.μ) - (x - a.μ)‖ ≤ η) :
    |score b z - score a x| ≤ budget a b R η := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le_max (operator_drift _ _ _ _ R η hx hd) ?_)
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add_left (operator_drift _ _ _ _ R η hx hd) _)

omit [InnerProductSpace ℝ E] in
theorem transport_center (x z μ ν : E) (ε c : ℝ)
    (hx : ‖z - x‖ ≤ ε) (hc : ‖ν - μ‖ ≤ c) :
    ‖(z - ν) - (x - μ)‖ ≤ ε + c := by
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add hx hc)

def localCost (L R ε : ℝ) := L * ((2 * R + ε) * ε)

theorem compact_local (u : Fin r → E) (hu : Orthonormal ℝ u) (w : Fin r → ℝ)
    (μ x z : E) (b L ε : ℝ) (hL : 1 ≤ L) (hw : ∀ i, |w i| ≤ L)
    (hd : ‖z - x‖ ≤ ε) :
    |score (ellipsoid u w μ b) z - score (ellipsoid u w μ b) x| ≤
      localCost L ‖x - μ‖ ε := by
  have he := (norm_nonneg _).trans hd
  have hb := epoch_bound (ellipsoid u w μ b) (ellipsoid u w μ b) x z ‖x - μ‖ ε le_rfl
    (by simpa only [sub_sub_sub_cancel_right] using hd)
  refine hb.trans ?_
  simp only [budget, cost, ellipsoid, sub_self, norm_zero, zero_mul, zero_add,
    abs_zero, add_zero, localCost, max_le_iff]
  have ht : 0 ≤ (2 * ‖x - μ‖ + ε) * ε := by positivity
  exact ⟨mul_le_mul_of_nonneg_right (axes_cap 0 hu L hL (by intro i; simp; linarith)) ht,
    mul_le_mul_of_nonneg_right (axes_cap w hu L hL hw) ht⟩
end Drift

section Decisions
/-- Strict separation with a requested squared lead g. The gate is closed at τ. -/
def Wins (s : ι → ℝ) (k : ι) (τ g : ℝ) : Prop :=
  s k ≤ τ ∧ ∀ j, j ≠ k → s k + g < s j

def Box (lo hi s : ι → ℝ) : Prop := ∀ i, lo i ≤ s i ∧ s i ≤ hi i

def Cert (lo hi : ι → ℝ) (k : ι) (τ g : ℝ) : Prop :=
  hi k ≤ τ ∧ ∀ j, j ≠ k → hi k + g < lo j

/-- The adverse corner raises k and lowers all other skills simultaneously. -/
theorem corner_iff (lo hi : ι → ℝ) (k : ι) (τ g : ℝ) (h : ∀ i, lo i ≤ hi i) :
    (∀ s, Box lo hi s → Wins s k τ g) ↔ Cert lo hi k τ g := by
  classical
  constructor
  · intro all
    let s := fun i => if i = k then hi i else lo i
    have hb : Box lo hi s := by
      intro i
      unfold s
      split <;> exact (by constructor <;> first | exact h _ | exact le_rfl)
    obtain ⟨ht, hm⟩ := all s hb
    exact ⟨by simpa [s] using ht, fun j hj => by simpa [s, hj] using hm j hj⟩
  · rintro ⟨ht, hm⟩ s hs
    exact ⟨(hs k).2.trans ht, fun j hj => lt_of_le_of_lt (by gcongr; exact (hs k).2)
      ((hm j hj).trans_le (hs j).1)⟩

theorem compact_winner_stable (s t e : ι → ℝ) (k : ι) (τ g : ℝ)
    (err : ∀ i, |t i - s i| ≤ e i)
    (gate : s k + e k ≤ τ) (gap : ∀ j, j ≠ k → g + e k + e j < s j - s k) :
    Wins t k τ g := by
  have h := (abs_sub_le_iff.mp (err k)).1
  exact ⟨by linarith, fun j hj => by linarith [(abs_sub_le_iff.mp (err j)).2, gap j hj]⟩

theorem all_skills_epoch (a b : ι → Fit E) (x z : E) (R η : ι → ℝ)
    (k : ι) (τ g : ℝ) (hx : ∀ i, ‖x - (a i).μ‖ ≤ R i)
    (hd : ∀ i, ‖(z - (b i).μ) - (x - (a i).μ)‖ ≤ η i)
    (gate : score (a k) x + budget (a k) (b k) (R k) (η k) ≤ τ)
    (gap : ∀ j, j ≠ k → g + budget (a k) (b k) (R k) (η k) +
       budget (a j) (b j) (R j) (η j) < score (a j) x - score (a k) x) :
    Wins (fun i => score (b i) z) k τ g :=
  compact_winner_stable (fun i => score (a i) x) _ _ _ _ _
    (fun i => epoch_bound _ _ _ _ _ _ (hx i) (hd i)) gate gap

/-- No slack is spent for common-mode movement. -/
def Pass (s d : ι → ℝ) (k : ι) (τ g : ℝ) : Prop :=
  d k ≤ τ - s k ∧ ∀ j, j ≠ k → d k - d j + g < s j - s k

def Quarantine (s d : ι → ℝ) (k : ι) (τ g : ℝ) : Prop :=
  τ - s k < d k ∨ ∃ j, j ≠ k ∧ s j - s k ≤ d k - d j + g

theorem signed_slack (s t d : ι → ℝ) (k : ι) (τ g : ℝ)
    (h : ∀ i, d i = t i - s i) : Wins t k τ g ↔ Pass s d k τ g := by
  unfold Wins Pass
  simp only [h]
  constructor <;> rintro ⟨ht, hm⟩ <;> exact ⟨by linarith, fun j hj => by linarith [hm j hj]⟩

theorem quarantine_iff (s d : ι → ℝ) (k : ι) (τ g : ℝ) :
    Quarantine s d k τ g ↔ ¬ Pass s d k τ g := by
  unfold Quarantine Pass
  push Not
  rw [imp_iff_not_or, not_le]

def move (A B : Op E) (y z : E) :=
  quad (B - A) y + ⟪B (z-y), z⟫_ℝ + ⟪B y, z-y⟫_ℝ

private theorem move_eq (A B : Op E) (y z : E) :
    move A B y z = quad B z - quad A y := by
  simp only [move, quad, sub_apply, map_sub, inner_sub_left, inner_sub_right]
  ring

/-- The inactive branch first pays its distance below the old maximum. -/
def change (a b : Fit E) (x z : E) :=
  let y := x - a.μ
  let v := z - b.μ
  max (move a.Q b.Q y v - (score a x - quad a.Q y))
      (move a.F b.F y v - (b.b - a.b) - (score a x - (quad a.F y - a.b)))

theorem exact_change (a b : Fit E) (x z : E) :
    change a b x z = score b z - score a x := by
  unfold change
  simp only [move_eq]
  unfold score energy
  rw [← max_sub_sub_right (quad b.Q (z - b.μ)) (quad b.F (z - b.μ) - b.b)
    (max (quad a.Q (x - a.μ)) (quad a.F (x - a.μ) - a.b))]
  congr 1 <;> ring

/-- Under a valid old certificate on the same live IDs, this is a complete
dichotomy for the *actual* new strict decision, including changed threshold. -/
theorem drift_transfer_or_quarantine (a b : ι → Fit E) (x z : E)
    (k : ι) (τ g : ℝ) :
    let s := fun i => score (a i) x
    let t := fun i => score (b i) z
    let d := fun i => change (a i) (b i) x z
    (Pass s d k τ g ↔ Wins t k τ g) ∧ (Quarantine s d k τ g ↔ ¬ Wins t k τ g) := by
  intro s t d
  have h := signed_slack s t d k τ g (fun i => exact_change _ _ _ _)
  exact ⟨h.symm, (quarantine_iff ..).trans (not_congr h.symm)⟩

/-- Fin indices are sorted by increasing persistent ID. Raw engine tie policy. -/
def First {K : ℕ} (s : Fin K → ℝ) (k : Fin K) :=
  ∀ j, j ≠ k → s k < s j ∨ (s k = s j ∧ k < j)

theorem id_margin_iff {K : ℕ} (s t d : Fin K → ℝ) (k : Fin K)
    (h : ∀ i, d i = t i - s i) : First t k ↔
    ∀ j, j ≠ k → if k < j then d k - d j ≤ s j - s k else d k - d j < s j - s k := by
  unfold First
  simp only [h]
  apply forall_congr'
  intro j
  by_cases ht : k < j
  · simp only [ht, ite_true, and_true, ← le_iff_lt_or_eq]
    exact imp_congr_right fun _ => by constructor <;> intro hh <;> linarith
  · simp only [ht, ite_false, and_false, or_false]
    exact imp_congr_right fun _ => by constructor <;> intro hh <;> linarith

theorem root_gap_iff (a b g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g) :
    Real.sqrt a + g < Real.sqrt b ↔ g^2 + 2*g*Real.sqrt a < b - a := by
  rw [Real.lt_sqrt (by positivity)]
  constructor <;> intro h <;> nlinarith [Real.sq_sqrt ha]

end Decisions

section Identification
/-- Conditions for identifying the entire physical epoch, separate from
single-query decisions. Rank zero and zero budget need no such assumption
for the decision theorems. -/
def Sym (A : Op E) := ∀ x y, ⟪A x,y⟫_ℝ = ⟪A y,x⟫_ℝ
structure Regular (a : Fit E) : Prop where
  pos : 0 < a.b
  coercive : Floor a
  symQ : Sym a.Q
  symF : Sym a.F
  psd : ∀ y, quad a.Q y ≤ quad a.F y
  axis : ∃ y, quad a.Q y < quad a.F y

theorem axes_sym (u : Fin r → E) (w : Fin r → ℝ) : Sym (axes u w) := by
  intro x y
  simp only [axes_apply, inner_add_left, sum_inner, real_inner_smul_left]
  rw [real_inner_comm x y]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

private theorem recover_op (A B : Op E) (ha : Sym A) (hb : Sym B)
    (h : ∀ x, quad A x = quad B x) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  have ht := h (x + y)
  simp only [quad, map_add, inner_add_left, inner_add_right, ha y x, hb y x] at ht
  unfold quad at h
  linarith [h x, h y]

private theorem reflect_score (a : Fit E) (x : E) :
    score a (a.μ + a.μ - x) = score a x := by
  unfold score energy quad
  rw [show a.μ + a.μ - x - a.μ = -(x - a.μ) by abel]
  simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg]

private theorem center_unique [ProperSpace E] (a b : Fit E) (ha : Regular a)
    (h : ∀ x, score a x = score b x) : a.μ = b.μ := by
  have hc : IsCompact {x | score a x ≤ 0} := by
    simpa only [Set.iUnion_const] using router_accept_bounded (fun _ : Unit => a) (fun _ => 0) (fun _ => ha.coercive)
  have hz : score a a.μ ≤ 0 := by
    simp [score, energy, quad, ha.pos.le]
  let v := b.μ - a.μ
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn ⟨a.μ, hz⟩
    (show ContinuousOn (fun y => ⟪v,y⟫_ℝ) _ from (by fun_prop : Continuous (fun y => ⟪v,y⟫_ℝ)).continuousOn)
  have htr : score a (x + v + v) ≤ 0 := by
    rw [show x + v + v = b.μ + b.μ - (a.μ + a.μ - x) by unfold v; abel,
      h, reflect_score, ← h, reflect_score]
    exact hx
  have hn : ⟪v, x + v + v⟫_ℝ ≤ ⟪v, x⟫_ℝ := hm (a := x + v + v) htr
  rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq] at hn
  have h0 : ‖v‖ = 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

def ray (q f b t : ℝ) := max (t*q) (t*f-b)

private theorem ray_eval (a : Fit E) (y : E) (t : ℝ) (ht : 0 ≤ t) :
    energy a (Real.sqrt t • y) = ray (quad a.Q y) (quad a.F y) a.b t := by
  simp only [energy, ray, quad, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, Real.sq_sqrt ht]

private theorem small_ray (q f b Q F B : ℝ) (hB : 0 < B)
    (h : ∀ t, 0 ≤ t → ray q f b t = ray Q F B t) : q ≤ Q := by
  let t := B / (|F-Q| + 1)
  have ht : 0 < t := by unfold t; positivity
  have htB : t * (|F-Q| + 1) = B := div_mul_cancel₀ _ (by positivity)
  have hflat : t*F-B ≤ t*Q := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (F-Q)) ht.le]
  have he := h t ht.le
  rw [ray, ray, max_eq_left hflat] at he
  exact le_of_mul_le_mul_left ((le_max_left _ _).trans he.le) ht

private theorem large_ray (q f b Q F B : ℝ) (hb : 0 < b) (hB : 0 < B)
    (hF : Q ≤ F) (h : ∀ t, 0 ≤ t → ray q f b t = ray Q F B t) : f ≤ F := by
  by_contra! hn
  let t := (b+1)/(f-F)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have htB : t * (f-F) = b+1 := div_mul_cancel₀ _ (by linarith)
  have hu : ray Q F B t ≤ t*F := max_le (mul_le_mul_of_nonneg_left hF ht.le) (by linarith)
  have hlo : t*f-b ≤ ray q f b t := le_max_right _ _
  linarith [h t ht.le]

/-- All-query score equality identifies the center, normal projector,
weighted tangent form (F-Q) and radius. Gauge choices of U disappear. -/
theorem epoch_identifiable [ProperSpace E] (a b : Fit E) (ha : Regular a) (hb : Regular b) :
    (∀ x, score a x = score b x) ↔
    a.μ = b.μ ∧ a.Q = b.Q ∧ a.F = b.F ∧ a.b = b.b := by
  constructor
  · intro h
    have hc := center_unique a b ha h
    have hr : ∀ y t, 0 ≤ t → ray (quad a.Q y) (quad a.F y) a.b t =
        ray (quad b.Q y) (quad b.F y) b.b t := by
      intro y t ht
      rw [← ray_eval _ _ _ ht, ← ray_eval _ _ _ ht]
      simpa only [score, hc, add_sub_cancel_right] using h (Real.sqrt t • y + b.μ)
    have hq : a.Q = b.Q := recover_op _ _ ha.symQ hb.symQ fun y =>
      le_antisymm (small_ray _ _ _ _ _ _ hb.pos (hr y))
        (small_ray _ _ _ _ _ _ ha.pos (fun t ht => (hr y t ht).symm))
    have hf : a.F = b.F := recover_op _ _ ha.symF hb.symF fun y =>
      le_antisymm (large_ray _ _ _ _ _ _ ha.pos hb.pos (hb.psd y) (hr y))
        (large_ray _ _ _ _ _ _ hb.pos ha.pos (ha.psd y) (fun t ht => (hr y t ht).symm))
    refine ⟨hc, hq, hf, ?_⟩
    obtain ⟨y, hy⟩ := hb.axis
    let t := (a.b+b.b) / (quad b.F y - quad b.Q y)
    have ht : 0 < t := div_pos (add_pos ha.pos hb.pos) (sub_pos.mpr hy)
    have htB : t * (quad b.F y - quad b.Q y) = a.b+b.b :=
      div_mul_cancel₀ _ (sub_pos.mpr hy).ne'
    have he := hr y t ht.le
    rw [hq, hf, ray, ray, max_eq_right (by linarith [hb.pos]),
        max_eq_right (by linarith [ha.pos])] at he
    linarith
  · rintro ⟨hc, hq, hf, hr⟩ x
    simp only [score, energy, hc, hq, hf, hr]

theorem global_quarantine_iff [ProperSpace E] (a b : Fit E) (ha : Regular a) (hb : Regular b) :
    (∃ x, score a x ≠ score b x) ↔
      a.μ ≠ b.μ ∨ a.Q ≠ b.Q ∨ a.F ≠ b.F ∨ a.b ≠ b.b := by
  rw [← not_forall, epoch_identifiable a b ha hb]
  tauto
end Identification

theorem frame_regular (u : Fin r → E) (hu : Orthonormal ℝ u) (w : Fin r → ℝ)
    (μ : E) (b m : ℝ) (hb : 0 < b) (hm : 0 < m) (hm1 : m ≤ 1)
    (hw : ∀ i, m ≤ w i) (j : Fin r) : Regular (ellipsoid u w μ b) := by
  have hp : ∀ i, 0 < w i := fun i => hm.trans_le (hw i)
  refine ⟨hb, ⟨m, hm, axes_floor w hu m hm1 hw⟩, axes_sym u 0, axes_sym u w, ?_, ?_⟩
  · intro y
    simp only [ellipsoid, axes_quad, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _))
  · refine ⟨u j, ?_⟩
    simp only [ellipsoid, axes_quad, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    apply lt_add_of_pos_right
    apply sum_pos' (fun i _ => mul_nonneg (hp i).le (sq_nonneg _))
    exact ⟨j, mem_univ _, by simpa [hu.1 j] using hp j⟩

/-- A strict equality at the interval boundary can be realized by actual
ellipsoids with unchanged center and projector, even at positive score. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)
def unit (i : Fin 3) : Space := EuclideanSpace.single i 1
def probe : Space := EuclideanSpace.single 0 2 + unit 2
def line (i : Fin 3) (w b : ℝ) := ellipsoid (fun _ : Fin 1 => unit i) (fun _ => w) 0 b

private theorem line_score (i : Fin 3) (w b : ℝ) :
    score (line i w b) probe =
      max (5 - (probe i)^2) (5 - (probe i)^2 + w * (probe i)^2 - b) := by
  have hn : ‖probe‖^2 = 5 := by
    rw [probe, norm_add_sq_real]
    norm_num [unit, EuclideanSpace.inner_single_left]
  simp [score, line, energy, ellipsoid, axes_quad, hn, unit, EuclideanSpace.inner_single_left]

theorem positive_fit :
    Regular (line 0 2 4) ∧ score (line 0 2 4) probe = 5 := by
  constructor
  · exact frame_regular _ (by rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j;
                              simp [unit]) _ _ _ 1 (by norm_num) (by norm_num) le_rfl
      (by intro; norm_num) 0
  · simp only [line_score]; norm_num [probe, unit]

theorem scale_rotation :
    (line 0 1 4).Q = (line 0 4 4).Q ∧
    score (line 0 1 4) probe = 1 ∧ score (line 0 4 4) probe = 13 ∧
    score (line 1 1 4) probe = 5 ∧ score (line 0 1 2) probe = 3 := by
  exact ⟨rfl, by simp only [line_score]; norm_num [probe, unit]⟩

def bank (p q : ℝ) : Fin 3 → ℝ :=
  ![score (line 0 p 4) probe, score (line 0 q 4) probe, score (line 1 1 4) probe]

theorem three_way_witness :
    bank 1 (3/2) = ![1,3,5] ∧ bank (5/4) (5/4) = ![2,2,5] ∧
    bank (5/4) (3/2) = ![2,3,5] ∧ bank 1 (3/4) = ![1,1,5] := by
  simp only [bank, line_score]
  norm_num [unit, probe]

theorem sharp_boundary :
    Wins (bank 1 (3/2)) 0 2 0 ∧ Wins (bank (5/4) (3/2)) 0 2 0 ∧
    ¬ Wins (bank (5/4) (3/2)) 0 (199/100) 0 ∧
    ¬ Wins (bank (5/4) (5/4)) 0 2 0 ∧ First (bank (5/4) (5/4)) 0 ∧
    ¬ First (bank (5/4) (5/4)) 1 ∧ ¬ Wins (bank 1 (3/4)) 0 2 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := three_way_witness
  rw [h1,h2,h3,h4]
  norm_num [Wins, First, Fin.forall_fin_succ]

theorem signed_witness :
    Pass (![1,3,5] : Fin 3 → ℝ) ![1,0,0] 0 2 0 ∧
    Quarantine (![1,3,5] : Fin 3 → ℝ) ![1,-1,0] 0 2 0 ∧
    Quarantine (![1,3,5] : Fin 3 → ℝ) ![0,0,-5] 0 2 0 ∧
    Pass (![1,3,5] : Fin 3 → ℝ) ![8,8,8] 0 9 0 ∧
    ¬ Cert (![0,2,4] : Fin 3 → ℝ) ![2,4,6] 0 2 0 := by
  norm_num [Pass, Quarantine, Cert, Fin.forall_fin_succ, Fin.exists_fin_succ]

/-- The upper constant is attained outside the hinge. At the rim the
unsquared score violates every proposed finite Lipschitz constant. -/
theorem local_sharp (t : ℝ) (ht : 0 < t) :
    ray 0 4 1 ((2+t)^2) - ray 0 4 1 (2^2) = localCost 4 2 t := by
  unfold ray localCost
  rw [max_eq_right (by nlinarith), max_eq_right (by norm_num)]
  ring

theorem no_root_lipschitz (L : ℝ) (hl : 0 ≤ L) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      L * t < Real.sqrt (ray 0 1 1 ((1+t)^2)) - Real.sqrt (ray 0 1 1 1) := by
  let t := 1/(L^2+1)
  have ht : 0 < t := by unfold t; positivity
  have he : t*(L^2+1) = 1 := one_div_mul_cancel (by positivity)
  refine ⟨t, ht, by nlinarith [mul_nonneg ht.le (sq_nonneg L)], ?_⟩
  unfold ray
  rw [max_eq_right (by nlinarith), max_eq_right (by norm_num)]
  norm_num
  rw [Real.lt_sqrt (by positivity)]
  nlinarith [congrArg (fun s : ℝ => s*t) he]

theorem factor_two_iff (s : ι → ℝ) (k : ι) (τ g ε : ℝ) (he : 0 ≤ ε) :
    (∀ t, (∀ i, |t i - s i| ≤ ε) → Wins t k τ g) ↔
    s k + ε ≤ τ ∧ ∀ j, j ≠ k → g + 2*ε < s j - s k := by
  have h := corner_iff (fun i => s i - ε) (fun i => s i + ε) k τ g (by intro; linarith)
  have heq : ∀ t, (∀ i, |t i - s i| ≤ ε) ↔
      Box (fun i => s i - ε) (fun i => s i + ε) t := by
    intro t
    apply forall_congr'
    intro i
    rw [abs_sub_le_iff]
    constructor <;> rintro ⟨hl, hh⟩ <;> constructor <;> linarith
  simp only [heq, h, Cert]
  exact and_congr_right fun _ => forall_congr' fun j =>
    imp_congr_right fun _ => by constructor <;> intro hh <;> linarith

/-- Failure of the normal-only rule can be silent at arbitrarily many
probes in the orthogonal complement. -/
theorem silent_probes (s t : ℝ) :
    score (line 0 1 4) (s • unit 2) = score (line 0 4 4) (s • unit 2) ∧
    score (line 0 1 4) (t • unit 2) = score (line 1 1 4) (t • unit 2) := by
  simp [score, energy, line, ellipsoid, axes_quad, unit, EuclideanSpace.inner_single_left]

/-- Exact occupation of the matrix-change and feature-motion terms together. -/
theorem cost_attained :
    let A := ContinuousLinearMap.id ℝ ℝ
    let B := (2 : ℝ) • A
    |quad B 3 - quad A 2| = cost A B 2 1 ∧ cost A B 2 1 = 14 := by
  intro A B
  have h : B - A = A := by unfold B; rw [two_smul, add_sub_cancel_right]
  unfold cost
  rw [h]
  norm_num [A, B, quad, norm_smul]

theorem degenerate_budget :
    (∀ t : ℝ, 0 ≤ t → ray 0 3 0 t = ray 1 3 0 t) ∧
    (∀ t : ℝ, ray 1 1 2 t = ray 1 1 5 t) := by
  constructor
  · intro t ht
    unfold ray
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  · intro t
    unfold ray
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]

/-- No finite radius works for the union if even a single tangent has
zero precision and therefore an unbounded accepted ray. -/
theorem zero_weight_escape (R : ℝ) :
    ∃ y : Space, R < ‖y‖ ∧ score (line 0 0 4) y ≤ 0 := by
  refine ⟨(|R| + 1) • unit 0, ?_, ?_⟩
  · simp [norm_smul, Real.norm_eq_abs, unit]
    linarith [le_abs_self R, le_abs_self (|R| + 1)]
  · simp [score, energy, line, ellipsoid, axes_quad, unit,
      EuclideanSpace.inner_single_left, norm_smul, Real.norm_eq_abs]

/-- Nonempty compact union with two different centers. -/
theorem compact_pair :
    IsCompact (⋃ i : Bool, {x | score (ellipsoid (fun _ : Fin 1 => unit 0)
      (fun _ => 2) (if i then unit 1 else 0) 4) x ≤ 5}) := by
  apply router_accept_bounded
  intro i
  exact (frame_regular _ (by rw [orthonormal_iff_ite]; intro j k; fin_cases j; fin_cases k;
                             simp [unit]) _ _ _ 1 (by norm_num) (by norm_num) le_rfl
    (by intro; norm_num) 0).coercive

/-- Rotate the anisotropy by 90 degrees inside a fixed rank-two plane. -/
def plane (p q : ℝ) := ellipsoid (![unit 0, unit 1]) ![p,q] 0 4

theorem same_span_rotation :
    (plane 1 4).Q = (plane 4 1).Q ∧ score (plane 1 4) probe = 1 ∧
    score (plane 4 1) probe = 13 := by
  have hn : ‖probe‖^2 = 5 := by
    rw [probe, norm_add_sq_real]
    norm_num [unit, EuclideanSpace.inner_single_left]
  refine ⟨rfl, ?_⟩
  simp only [score, energy, plane, ellipsoid, sub_zero, axes_quad, hn, Fin.sum_univ_two]
  norm_num [unit, probe, EuclideanSpace.inner_single_left]

theorem actual_transfer :
    change (line 0 1 4) (line 0 4 4) probe probe = 12 ∧
    change (line 0 1 4) (line 1 1 4) probe probe = 4 ∧
    change (line 0 1 4) (line 0 1 2) probe probe = 2 := by
  obtain ⟨_, ha,hb,hc,hd⟩ := scale_rotation
  norm_num [exact_change, ha, hb, hc, hd]


end V6M22
end

#print axioms V6M22.axes_apply
#print axioms V6M22.axes_quad
#print axioms V6M22.axes_sq
#print axioms V6M22.compact_bridge
#print axioms V6M22.bessel
#print axioms V6M22.axes_cap
#print axioms V6M22.axes_floor
#print axioms V6M22.router_accept_bounded
#print axioms V6M22.bilinear_bound
#print axioms V6M22.operator_drift
#print axioms V6M22.epoch_bound
#print axioms V6M22.transport_center
#print axioms V6M22.compact_local
#print axioms V6M22.corner_iff
#print axioms V6M22.compact_winner_stable
#print axioms V6M22.all_skills_epoch
#print axioms V6M22.signed_slack
#print axioms V6M22.quarantine_iff
#print axioms V6M22.move_eq
#print axioms V6M22.exact_change
#print axioms V6M22.drift_transfer_or_quarantine
#print axioms V6M22.id_margin_iff
#print axioms V6M22.root_gap_iff
#print axioms V6M22.axes_sym
#print axioms V6M22.recover_op
#print axioms V6M22.reflect_score
#print axioms V6M22.center_unique
#print axioms V6M22.ray_eval
#print axioms V6M22.small_ray
#print axioms V6M22.large_ray
#print axioms V6M22.epoch_identifiable
#print axioms V6M22.global_quarantine_iff
#print axioms V6M22.frame_regular
#print axioms V6M22.line_score
#print axioms V6M22.positive_fit
#print axioms V6M22.scale_rotation
#print axioms V6M22.three_way_witness
#print axioms V6M22.sharp_boundary
#print axioms V6M22.signed_witness
#print axioms V6M22.local_sharp
#print axioms V6M22.no_root_lipschitz
#print axioms V6M22.factor_two_iff
#print axioms V6M22.silent_probes
#print axioms V6M22.cost_attained
#print axioms V6M22.degenerate_budget
#print axioms V6M22.zero_weight_escape
#print axioms V6M22.compact_pair
#print axioms V6M22.same_span_rotation
#print axioms V6M22.actual_transfer
