import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! M25. Real Euclidean GroupSort circuits. The cell certificate is checked on
the actual forward trajectory. Only the square hidden circuit is an isometry
on its cell. No orthogonality hypothesis is imposed on the output head. -/
noncomputable section
open scoped RealInnerProductSpace Topology
open Filter
namespace M25
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev O (n : ℕ) := V n ≃ₗᵢ[ℝ] V n
variable {n m : ℕ}

/-- Real skew condition in quadratic form, with the step absorbed into A. -/
def Skew (A : V n →ₗ[ℝ] V n) := ∀ x, ⟪A x, x⟫ = 0

theorem plus_bijective (A : V n →ₗ[ℝ] V n) (h : Skew A) :
    Function.Bijective ⇑(LinearMap.id + A : V n →ₗ[ℝ] V n) := by
  suffices k : Function.Injective ⇑(LinearMap.id + A : V n →ₗ[ℝ] V n) from
    ⟨k, LinearMap.injective_iff_surjective.mp k⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  change x + A x = 0 at hx
  have hz := congrArg (fun y : V n => ⟪y, x⟫) hx
  simp only [inner_add_left, h x, add_zero, inner_zero_left, real_inner_self_eq_norm_sq] at hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

def resolvent (A : V n →ₗ[ℝ] V n) (h : Skew A) :=
  LinearEquiv.ofBijective (LinearMap.id + A) (plus_bijective A h)

def cayley (A : V n →ₗ[ℝ] V n) (h : Skew A) : O n :=
  let R := resolvent A h
  let U : V n →ₗᵢ[ℝ] V n :=
    { toLinearMap := (LinearMap.id - A).comp R.symm.toLinearMap
      norm_map' := by
        intro x
        change ‖R.symm x - A (R.symm x)‖ = ‖x‖
        rw [norm_sub_eq_norm_add (h (R.symm x))]
        exact congrArg norm (R.apply_symm_apply x) }
  U.toLinearIsometryEquiv rfl

/-- Realize the implicit solve uniquely, with no supplied inverse. -/
theorem cayley_iff (A : V n →ₗ[ℝ] V n) (h : Skew A) (x y : V n) :
    cayley A h x = y ↔ y + A y = x - A x := by
  let R := resolvent A h
  have eq : cayley A h x + A (cayley A h x) = x - A x := by
    obtain ⟨z, rfl⟩ := R.surjective x
    change (R.symm (R z) - A (R.symm (R z))) +
      A (R.symm (R z) - A (R.symm (R z))) = R z - A (R z)
    rw [R.symm_apply_apply]
    change (z - A z) + A (z - A z) = (z + A z) - A (z + A z)
    rw [map_add, map_sub]
    abel
  exact ⟨fun e => e ▸ eq, fun e => (plus_bijective A h).1 (eq.trans e.symm)⟩

def house (u : V n) : O n := (ℝ ∙ u)ᗮ.reflection

/-- Swaps and fixed coordinate signs generate signed permutations. -/
def swap (i j : Fin n) : O n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

def signs (s : Fin n → Bool) : O n :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i =>
    if s i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

inductive Layer (d : ℕ)
  | turn (q : O d)
  | sort (i j : Fin d)

def branch : Layer n → V n → O n
  | .turn q, _ => q
  | .sort i j, x => if x i ≤ x j then .refl ℝ _ else swap i j

def step (l : Layer n) (x : V n) := branch l x x

theorem comparator (i j : Fin n) (x : V n) :
    step (.sort i j) x i = min (x i) (x j) ∧
    step (.sort i j) x j = max (x i) (x j) ∧
    ∀ k, k ≠ i → k ≠ j → step (.sort i j) x k = x k := by
  unfold step
  by_cases h : x i ≤ x j
  · simp [branch, h]
  · have t := le_of_not_ge h
    simp only [branch, h, ite_false, min_eq_right t, max_eq_left t]
    have p (k : Fin n) : swap i j x k = x ((Equiv.swap i j) k) := rfl
    exact ⟨by rw [p, Equiv.swap_apply_left], by rw [p, Equiv.swap_apply_right],
      fun k a b => by rw [p, Equiv.swap_apply_of_ne_of_ne a b]⟩

def regular : Layer n → V n → Prop
  | .turn _, _ => True
  | .sort i j, x => x i ≠ x j

def run : List (Layer n) → V n → V n
  | [], x => x
  | l :: ls, x => run ls (step l x)

def interior : List (Layer n) → V n → Prop
  | [], _ => True
  | l :: ls, x => regular l x ∧ interior ls (step l x)

def chart : List (Layer n) → V n → O n
  | [], _ => .refl ℝ _
  | l :: ls, x => (branch l x).trans (chart ls (step l x))

theorem forward (ls : List (Layer n)) (x : V n) : run ls x = chart ls x x := by
  induction ls generalizing x with
  | nil => rfl
  | cons l ls ih => exact ih (step l x)

theorem radial (ls : List (Layer n)) (x : V n) : ‖run ls x‖ = ‖x‖ := by
  rw [forward, LinearIsometryEquiv.norm_map]

theorem stable_step (l : Layer n) (x : V n) (h : regular l x) :
    step l =ᶠ[𝓝 x] ⇑(branch l x) := by
  cases l with
  | turn q => exact EventuallyEq.rfl
  | sort i j =>
    have c (k : Fin n) : Continuous (fun z : V n => z k) := (EuclideanSpace.proj k).continuous
    rcases lt_or_gt_of_ne (show x i ≠ x j from h) with lt | gt
    · filter_upwards [(isOpen_lt (c i) (c j)).mem_nhds lt] with y hy
      change y i < y j at hy
      simp [step, branch, le_of_lt lt, le_of_lt hy]
    · filter_upwards [(isOpen_lt (c j) (c i)).mem_nhds gt] with y hy
      change y j < y i at hy
      simp [step, branch, not_le_of_gt gt, not_le_of_gt hy]

/-- A single open neighborhood works for every perturbation direction. -/
theorem cell (ls : List (Layer n)) (x : V n) (h : interior ls x) :
    run ls =ᶠ[𝓝 x] ⇑(chart ls x) := by
  induction ls generalizing x with
  | nil => exact EventuallyEq.rfl
  | cons l ls ih =>
    obtain ⟨a, b⟩ := (show regular l x ∧ interior ls (step l x) from h)
    have t : Tendsto (branch l x) (𝓝 x) (𝓝 (step l x)) :=
      (branch l x).continuous.continuousAt
    filter_upwards [stable_step l x a, t.eventually (ih (step l x) b)] with y hy hz
    change run ls (step l y) = chart ls (step l x) (branch l x y)
    rw [hy]
    exact hz

theorem derivative (ls : List (Layer n)) (x : V n) (h : interior ls x) :
    HasFDerivAt (run ls) (chart ls x : V n →L[ℝ] V n) x :=
  (chart ls x : V n →L[ℝ] V n).hasFDerivAt.congr_of_eventuallyEq (cell ls x h)

theorem gram_transport {ι : Type*} (ls : List (Layer n)) (x : V n) (h : interior ls x)
    (B : ι → V n) (i j : ι) :
    ⟪fderiv ℝ (run ls) x (B i), fderiv ℝ (run ls) x (B j)⟫ = ⟪B i, B j⟫ := by
  rw [(derivative ls x h).fderiv]
  exact (chart ls x).inner_map_map _ _

theorem tangent_norm (ls : List (Layer n)) (x : V n) (h : interior ls x) (v : V n) :
    ‖fderiv ℝ (run ls) x v‖ = ‖v‖ := by
  rw [(derivative ls x h).fderiv]
  exact (chart ls x).norm_map v

def policy (H : V n →L[ℝ] V m) (ls : List (Layer n)) := H ∘ run ls

theorem output_derivative (H : V n →L[ℝ] V m) (ls : List (Layer n)) (x : V n)
    (h : interior ls x) :
    fderiv ℝ (policy H ls) x = H.comp (chart ls x : V n →L[ℝ] V n) :=
  (H.hasFDerivAt.comp x (derivative ls x h)).fderiv

theorem output_range (H : V n →L[ℝ] V m) (ls : List (Layer n)) (x : V n)
    (h : interior ls x) :
    (fderiv ℝ (policy H ls) x).toLinearMap.range = H.toLinearMap.range := by
  rw [output_derivative H ls x h, ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (chart ls x).surjective)

theorem sharp_energy (H : V n →L[ℝ] V m) (ls : List (Layer n)) (x : V n)
    (h : interior ls x) (c : ℝ) (hc : 0 ≤ c) :
    (∀ v, ‖fderiv ℝ (policy H ls) x v‖ ^ 2 ≤ c * ‖v‖ ^ 2) ↔ ‖H‖ ^ 2 ≤ c := by
  rw [output_derivative H ls x h]
  let D := H.comp (chart ls x : V n →L[ℝ] V n)
  have hd : ‖D‖ = ‖H‖ := H.opNorm_comp_linearIsometryEquiv (chart ls x)
  rw [← hd]
  constructor
  · intro b
    have u : ‖D‖ ≤ Real.sqrt c := by
      apply D.opNorm_le_bound (Real.sqrt_nonneg _)
      intro v
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt hc]
      exact b v
    exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr u).trans_eq (Real.sq_sqrt hc)
  · intro b v
    have u := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (D.le_opNorm v)
    rw [mul_pow] at u
    exact u.trans (mul_le_mul_of_nonneg_right b (sq_nonneg _))

/-! Width 2n. A pair consists of one coordinate from each block.
The two blocks together carry the Euclidean direct-sum inner product. -/
def lowerWire (Q R : O n) (x : V n) := (7/10:ℝ) • Q x - (1/10:ℝ) • R (Q x)
def upperWire (Q R : O n) (x : V n) := (7/10:ℝ) • Q x + (1/10:ℝ) • R (Q x)

theorem lift_gram (Q R : O n) (x y : V n) :
    ⟪lowerWire Q R x, lowerWire Q R y⟫ + ⟪upperWire Q R x, upperWire Q R y⟫ = ⟪x,y⟫ := by
  simp only [lowerWire, upperWire, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map]
  ring

def lo (a b : V n) : V n := WithLp.toLp 2 (fun i => min (a i) (b i))
def hi (a b : V n) : V n := WithLp.toLp 2 (fun i => max (a i) (b i))

def decode (Q : O n) (T : V n →L[ℝ] V m) (a b : V n) :=
  T (Q.symm ((5/7:ℝ) • (a + b)))

/-- Every linear target is representable even when different comparisons fire. -/
theorem lifted_expression (Q R : O n) (T : V n →L[ℝ] V m) (x : V n) :
    let a := lowerWire Q R x
    let b := upperWire Q R x
    decode Q T (lo a b) (hi a b) = T x := by
  intro a b
  have t : (5/7:ℝ) • (lo a b + hi a b) = Q x := by
    ext i
    change (5/7:ℝ) * (min (a i) (b i) + max (a i) (b i)) = Q x i
    rw [min_add_max]
    change (5/7:ℝ) * ((7/10 * Q x i - 1/10 * R (Q x) i) +
      (7/10 * Q x i + 1/10 * R (Q x) i)) = Q x i
    ring
  unfold decode
  rw [t, Q.symm_apply_apply]

/-- Squared Frobenius loss before scaling, quantization or a shield.
S is precisely the set of columns erased from the orthogonal teacher. -/
def mismatch (S : Finset (Fin n)) (U Q : O n) :=
  ∑ i : Fin n, ‖U (EuclideanSpace.single i 1) -
    (if i ∈ S then 0 else Q (EuclideanSpace.single i 1))‖ ^ 2

theorem underfit (S : Finset (Fin n)) (U Q : O n) :
    (S.card : ℝ) ≤ mismatch S U Q ∧ mismatch S Q Q = (S.card : ℝ) := by
  have a (i : Fin n) : ‖(EuclideanSpace.single i 1 : V n)‖ = 1 := by
    change ‖(PiLp.single 2 i (1 : ℝ) : V n)‖ = 1
    rw [PiLp.norm_single]
    norm_num
  have b : (S.card : ℝ) = ∑ i : Fin n, if i ∈ S then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [b]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    by_cases h : i ∈ S
    · simp [h, a]
    · simp only [h, ite_false]
      exact sq_nonneg _
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ S <;> simp [h, a]

section Examples
def rotor : V 4 →ₗ[ℝ] V 4 where
  toFun x := !₂[-x 1, x 0, 0, 0]
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' := by
    intro r x
    ext i
    fin_cases i <;> simp

theorem rotor_skew : Skew rotor := by
  intro x
  simp [rotor, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem quarter (x : V 4) :
    cayley rotor rotor_skew x = !₂[x 1, -x 0, x 2, x 3] := by
  rw [cayley_iff]
  ext i
  fin_cases i <;> simp [rotor] <;> ring

def pairs : List (Layer 4) := [.sort 0 1, .sort 2 3]

def sums : V 4 →L[ℝ] V 2 := LinearMap.toContinuousLinearMap {
  toFun := fun x => !₂[x 0 + x 1, x 2 + x 3]
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro r x
    ext i
    fin_cases i <;> simp [mul_add] }

theorem pair_recovery (x : V 4) : policy sums pairs x = sums x := by
  let y := step (.sort 0 1) x
  let z := step (.sort 2 3) y
  obtain ⟨a,b,c⟩ := comparator 0 1 x
  obtain ⟨p,q,r⟩ := comparator 2 3 y
  change (!₂[z 0 + z 1, z 2 + z 3] : V 2) = !₂[x 0 + x 1, x 2 + x 3]
  have f : z 0 + z 1 = x 0 + x 1 := by
    unfold z
    rw [r 0 (by decide) (by decide), r 1 (by decide) (by decide)]
    unfold y
    rw [a, b, min_add_max]
  have g : z 2 + z 3 = x 2 + x 3 := by
    unfold z
    rw [p, q, min_add_max]
    unfold y
    rw [c 2 (by decide) (by decide), c 3 (by decide) (by decide)]
  rw [f, g]

theorem sums_onto : Function.Surjective sums := by
  intro v
  refine ⟨!₂[v 0, 0, v 1, 0], ?_⟩
  change (!₂[v 0 + 0, v 1 + 0] : V 2) = v
  ext i
  fin_cases i <;> simp

theorem sums_norm : ‖sums‖ ^ 2 = 2 := by
  have a : ‖sums‖ ≤ Real.sqrt 2 := by
    apply sums.opNorm_le_bound (Real.sqrt_nonneg _)
    intro x
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    change (∑ i, ((!₂[x 0 + x 1, x 2 + x 3] : V 2) i)^2) ≤ 2 * ∑ i, (x i)^2
    simp [Fin.sum_univ_succ]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 2 - x 3)]
  have b := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr a
  rw [Real.sq_sqrt (by norm_num)] at b
  let v : V 4 := !₂[1, 1, 0, 0]
  have e := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (sums.le_opNorm v)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq v] at e
  change (∑ i, ((!₂[(1:ℝ) + 1, 0 + 0] : V 2) i)^2) ≤ ‖sums‖ ^ 2 * ∑ i, (v i)^2 at e
  norm_num [v, Fin.sum_univ_succ] at e
  linarith

def point : V 4 := !₂[1, 2, 4, 3]
def normal : V 4 := !₂[-1, 2, 3, 4]
def demo : List (Layer 4) :=
  [.turn (cayley rotor rotor_skew), .sort 0 1, .sort 2 3, .turn (house normal)]

theorem mixed_witness :
    rotor point ≠ 0 ∧ normal ≠ 0 ∧ interior demo point ∧ run demo point = -normal ∧
    Module.finrank ℝ (fderiv ℝ (policy sums demo) point).toLinearMap.range = 2 ∧
    ‖fderiv ℝ (policy sums demo) point‖ ^ 2 = 2 := by
  let u : V 4 := !₂[2, -1, 4, 3]
  let v : V 4 := !₂[-1, 2, 4, 3]
  have a : step (.turn (cayley rotor rotor_skew)) point = u := quarter point
  have b : step (.sort 0 1) u = v := by
    have t : ¬ u 0 ≤ u 1 := by norm_num [u]
    simp only [step, branch, t, ite_false]
    ext i
    change u (Equiv.swap (0 : Fin 4) 1 i) = v i
    fin_cases i <;> norm_num [u, v, Equiv.swap_apply_def]
  have c : step (.sort 2 3) v = normal := by
    have t : ¬ v 2 ≤ v 3 := by norm_num [v]
    simp only [step, branch, t, ite_false]
    ext i
    change v (Equiv.swap (2 : Fin 4) 3 i) = normal i
    fin_cases i <;> norm_num [v, normal, Equiv.swap_apply_def]
  have good : interior demo point := by
    simp only [demo, interior, a, b, regular]
    norm_num [u, v]
  refine ⟨?_, ?_, good, ?_, ?_, ?_⟩
  · intro eq
    have := congrArg (fun z : V 4 => z 1) eq
    norm_num [point, rotor] at this
  · intro eq
    have := congrArg (fun z : V 4 => z 0) eq
    norm_num [normal] at this
  · simp only [demo, run, a, b, c]
    exact Submodule.reflection_orthogonalComplement_singleton_eq_neg normal
  · rw [output_range sums demo point good, LinearMap.range_eq_top.mpr sums_onto]
    simp [V]
  · rw [output_derivative sums demo point good, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
      sums_norm]

/-- The complementary head reads the difference of the sorted wires.
It realizes a genuinely nonlinear target without a change in hidden width. -/
def contrast (Q R : O n) (x : V n) : V n :=
  let a := lowerWire Q R x
  let b := upperWire Q R x
  (5:ℝ) • (hi a b - lo a b)

def magnitude (x : V n) : V n := WithLp.toLp 2 (fun i => |x i|)

theorem folded_expression (Q R : O n) (x : V n) :
    contrast Q R x = magnitude (R (Q x)) := by
  have scalar (r s : ℝ) :
      5 * (max (7/10*r - 1/10*s) (7/10*r + 1/10*s) -
        min (7/10*r - 1/10*s) (7/10*r + 1/10*s)) = |s| := by
    rcases le_total 0 s with h | h
    · have a : 7/10*r - 1/10*s ≤ 7/10*r + 1/10*s := by linarith
      rw [max_eq_right a, min_eq_left a, abs_of_nonneg h]
      ring
    · have a : 7/10*r + 1/10*s ≤ 7/10*r - 1/10*s := by linarith
      rw [max_eq_left a, min_eq_right a, abs_of_nonpos h]
      ring
  ext i
  exact scalar (Q x i) (R (Q x) i)

/-- Exact cost on an antipodal pair for any linear model and any equal targets. -/
theorem even_gap (L : V n →L[ℝ] V m) (x : V n) (y : V m) :
    ‖L x - y‖^2 + ‖L (-x) - y‖^2 = 2 * ‖y‖^2 + 2 * ‖L x‖^2 := by
  have h : -L x - y = -(L x + y) := by abel
  rw [map_neg, h, norm_neg, norm_sub_sq_real, norm_add_sq_real]
  ring

theorem folded_witness (L : V 4 →L[ℝ] V 2) :
    let Id4 : O 4 := .refl ℝ _
    let y : V 2 := !₂[3, 7]
    sums (contrast Id4 Id4 point) = y ∧ sums (contrast Id4 Id4 (-point)) = y ∧
    116 ≤ ‖L point - y‖^2 + ‖L (-point) - y‖^2 := by
  intro Id4 y
  have a : magnitude point = point := by
    ext i
    fin_cases i <;> norm_num [point, magnitude]
  have b : magnitude (-point) = point := by
    ext i
    fin_cases i <;> norm_num [point, magnitude]
  have s : sums point = y := by
    change (!₂[(1:ℝ)+2, 4+3] : V 2) = y
    norm_num [y]
  rw [folded_expression, folded_expression, even_gap]
  change sums (magnitude point) = y ∧ sums (magnitude (-point)) = y ∧ _
  rw [a, b, s]
  have e : ‖y‖^2 = 58 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [y, Fin.sum_univ_succ]
  exact ⟨rfl, rfl, by nlinarith [sq_nonneg ‖L point‖]⟩

def relu (x : V 2) : V 2 := WithLp.toLp 2 (fun i => max (x i) 0)

def mask : V 2 →L[ℝ] V 2 := LinearMap.toContinuousLinearMap {
  toFun := fun x => !₂[x 0, 0]
  map_add' := by intro x y; ext i; fin_cases i <;> simp
  map_smul' := by intro r x; ext i; fin_cases i <;> simp }

theorem relu_loss :
    let p : V 2 := !₂[1, -2]
    HasFDerivAt relu mask p ∧ fderiv ℝ relu p (!₂[0, 1]) = 0 ∧
    fderiv ℝ relu p (!₂[1, 0]) = !₂[1, 0] ∧
    Module.finrank ℝ (fderiv ℝ relu p).toLinearMap.range = 1 ∧
    interior [.sort 0 1] p ∧ ‖fderiv ℝ (run [.sort 0 1]) p (!₂[0, 1])‖ = 1 := by
  intro p
  have c (k : Fin 2) : Continuous (fun z : V 2 => z k) := (EuclideanSpace.proj k).continuous
  have d : HasFDerivAt relu mask p := by
    apply mask.hasFDerivAt.congr_of_eventuallyEq
    have hi : (0:ℝ) < p 0 := by norm_num [p]
    have lo : p 1 < (0:ℝ) := by norm_num [p]
    filter_upwards [(isOpen_lt (continuous_const (y := (0:ℝ))) (c 0)).mem_nhds hi,
      (isOpen_lt (c 1) (continuous_const (y := (0:ℝ)))).mem_nhds lo] with z hz hw
    change 0 < z 0 at hz
    change z 1 < 0 at hw
    change relu z = !₂[z 0, 0]
    ext i
    fin_cases i <;> simp [relu, hz.le, hw.le]
  have good : interior [.sort 0 1] p := by norm_num [interior, regular, p]
  rw [d.fderiv, tangent_norm _ _ good]
  refine ⟨d, ?_, rfl, ?_, good, ?_⟩
  · change (!₂[(0:ℝ), 0] : V 2) = 0
    ext i
    fin_cases i <;> simp
  · let e : V 2 := !₂[1, 0]
    have ne : e ≠ 0 := by
      intro he
      have := congrArg (fun z : V 2 => z 0) he
      norm_num [e] at this
    have r : mask.toLinearMap.range = ℝ ∙ e := by
      ext y
      rw [LinearMap.mem_range, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨x,rfl⟩
        refine ⟨x 0, ?_⟩
        change x 0 • e = (!₂[x 0, 0] : V 2)
        ext i
        fin_cases i <;> simp [e]
      · rintro ⟨a,rfl⟩
        exact ⟨a • e, by rw [map_smul]; rfl⟩
    rw [r, finrank_span_singleton ne]
  · have h := EuclideanSpace.real_norm_sq_eq (!₂[0, 1] : V 2)
    norm_num [Fin.sum_univ_succ] at h
    rcases h with h | h
    · exact h
    · linarith [norm_nonneg (!₂[0, 1] : V 2)]

theorem different_cells :
    let a : V 2 := !₂[1, 0]
    let b : V 2 := !₂[0, 1]
    let ls : List (Layer 2) := [.sort 0 1]
    interior ls a ∧ interior ls b ∧ ⟪a, b⟫ = 0 ∧ ⟪run ls a, run ls b⟫ = 1 := by
  intro a b ls
  have h : run ls a = b := by
    ext i
    fin_cases i
    · change step (.sort 0 1) a 0 = b 0
      rw [(comparator 0 1 a).1]
      norm_num [a,b]
    · change step (.sort 0 1) a 1 = b 1
      rw [(comparator 0 1 a).2.1]
      norm_num [a,b]
  have k : run ls b = b := by norm_num [ls, run, step, branch, b]
  rw [h,k]
  norm_num [a,b,ls,interior,regular,PiLp.inner_apply,Fin.sum_univ_succ]
  left
  have e : ‖(!₂[0, 1] : V 2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; norm_num [Fin.sum_univ_succ]
  nlinarith [norm_nonneg (!₂[0, 1] : V 2)]


def line : ℝ →L[ℝ] V 2 := LinearMap.toContinuousLinearMap {
  toFun := fun r => !₂[r, -r]
  map_add' := by intro x y; ext i; fin_cases i <;> simp [add_comm]
  map_smul' := by intro r x; ext i; fin_cases i <;> simp }

theorem tie_failure : ¬ DifferentiableAt ℝ (run [.sort 0 1] : V 2 → V 2) 0 := by
  intro h
  let ls : List (Layer 2) := [.sort 0 1]
  have f : DifferentiableAt ℝ (run ls) (line 0) := by rw [map_zero]; exact h
  have p : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ (run ls ∘ line) = abs := by
    funext r
    change step (.sort 0 1) (line r) 1 = |r|
    rw [(comparator 0 1 (line r)).2.1]
    exact abs_eq_max_neg.symm
  apply not_differentiableAt_abs_zero
  rw [← p]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp 0
    (f.comp 0 line.differentiableAt)

end Examples
end M25

#print axioms M25.plus_bijective
#print axioms M25.cayley_iff
#print axioms M25.comparator
#print axioms M25.forward
#print axioms M25.radial
#print axioms M25.stable_step
#print axioms M25.cell
#print axioms M25.derivative
#print axioms M25.gram_transport
#print axioms M25.tangent_norm
#print axioms M25.output_derivative
#print axioms M25.output_range
#print axioms M25.sharp_energy
#print axioms M25.lift_gram
#print axioms M25.lifted_expression
#print axioms M25.underfit
#print axioms M25.rotor_skew
#print axioms M25.quarter
#print axioms M25.pair_recovery
#print axioms M25.sums_onto
#print axioms M25.sums_norm
#print axioms M25.mixed_witness
#print axioms M25.folded_expression
#print axioms M25.even_gap
#print axioms M25.folded_witness
#print axioms M25.relu_loss
#print axioms M25.different_cells
#print axioms M25.tie_failure
