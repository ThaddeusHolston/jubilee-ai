import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! V6-M12. One authority stratum, after arbitration. Finite alphabets, natural logs.
    Counts determine the quorum before tempering. Abstention is an absent target.
    The probability model is a finite law with arbitrary dependence across channels. -/
set_option autoImplicit false
noncomputable section
namespace JubileeV6.M12
open Finset Real

variable {I : Type} [Fintype I]

def normalize (P : I → ℝ) (i : I) := P i / ∑ j, P j
def sm (z : I → ℝ) := normalize (fun i => exp (z i))
def kl (q p : I → ℝ) := ∑ i, q i * (log (q i) - log (p i))
def tv (q p : I → ℝ) := (∑ i, |q i - p i|) / 2
def gain (q p p' : I → ℝ) := ∑ i, q i * (log (p' i) - log (p i))

/- Twice the scalar relative entropy remainder dominates a rational quadratic.
   Its gap as a function of y has a derivative with a cubic zero at x. -/
private theorem scalar (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    3 * (y-x)^2 / (x+2*y) ≤ 2 * (x * (log x - log y) - x + y) := by
  rcases hx.eq_or_lt with h | hx
  · subst x
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let F := fun t : ℝ => 2 * (x * (log x - log t) - x + t) - 3 * (t-x)^2 / (x+2*t)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt F (2 * (t-x)^3 / (t * (x+2*t)^2)) t := by
    have idt := hasDerivAt_id' t
    have hl := (((((Real.hasDerivAt_log ht.ne').const_sub (log x)).const_mul x).sub_const x).add
      idt).const_mul 2
    have hr := (((idt.sub_const x).pow 2).const_mul 3).div
      ((idt.const_mul 2).const_add x) (by dsimp; positivity)
    refine (hl.sub hr).congr_deriv ?_
    have hp : 0 < x + 2*t := by positivity
    simp only [Pi.pow_apply]
    field_simp
    ring
  have he : F x = 0 := by simp [F]
  have hle : F x ≤ F y := by
    rcases le_total x y with h | h
    · have hm : MonotoneOn F (Set.Icc x y) :=
        monotoneOn_of_deriv_nonneg (convex_Icc x y)
          (fun t ht => (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => (hd t (hx.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht' : x ≤ t := (interior_subset ht).1
            have hpos := hx.trans_le ht'
            rw [(hd t hpos).deriv]
            have := sub_nonneg.mpr ht'
            positivity)
      exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    · have hm : AntitoneOn F (Set.Icc y x) :=
        antitoneOn_of_deriv_nonpos (convex_Icc y x)
          (fun t ht => (hd t (hy.trans_le ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => (hd t (hy.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have ht' : t ≤ x := (interior_subset ht).2
            have hpos := hy.trans_le (interior_subset ht).1
            rw [(hd t hpos).deriv, show (t-x)^3 = -(x-t)^3 by ring]
            have := sub_nonneg.mpr ht'
            rw [mul_neg, neg_div]
            exact neg_nonpos.mpr (by positivity))
      exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
  rw [he] at hle
  exact sub_nonneg.mp hle

/-- Sharp finite Pinsker, including zero target coordinates. -/
theorem pinsker (q p : I → ℝ) (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (sq : ∑ i, q i = 1) (sp : ∑ i, p i = 1) : 2 * tv q p ^ 2 ≤ kl q p := by
  let L := ∑ i, |q i - p i|
  have step (i : I) :
      2*L*|q i-p i| - L^2/3*(q i+2*p i) ≤
      2 * (q i * (log (q i) - log (p i)) - q i + p i) := by
    apply le_trans _ (scalar _ _ (hq i) (hp i))
    have h : 0 < q i + 2*p i := by have := hq i; have := hp i; positivity
    rw [le_div_iff₀ h, ← neg_sub (q i) (p i), neg_sq, ← sq_abs (q i - p i)]
    linarith only [sq_nonneg (3*|q i-p i| - L*(q i+2*p i))]
  have H := sum_le_sum (s := univ) (fun i _ => step i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sq, sp] at H
  unfold tv kl
  dsimp [L] at H
  linarith only [H]

/-- Exact realized log score gain, so both signs and the equality case are observable. -/
theorem gain_identity (q p p' : I → ℝ) :
    kl q p' + gain q p p' = kl q p := by
  unfold kl gain
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem descent_iff (q z z' : I → ℝ) :
    kl q (sm z') < kl q (sm z) ↔ 0 < gain q (sm z) (sm z') := by
  constructor <;> intro h <;> linarith [gain_identity q (sm z) (sm z')]

/-- A lower bound on realized gain gives a residual TV budget in nats. -/
theorem residual_budget [Nonempty I] (P z z' : I → ℝ) (hP : ∀ i, 0 ≤ P i)
    (hs : 0 < ∑ i, P i) (δ : ℝ) (hd : δ ≤ gain (normalize P) (sm z) (sm z')) :
    2 * tv (normalize P) (sm z') ^ 2 + δ ≤ kl (normalize P) (sm z) := by
  have he : 0 < ∑ i, exp (z' i) := sum_pos (fun i _ => exp_pos _) univ_nonempty
  have h := pinsker (normalize P) (sm z')
    (fun i => div_nonneg (hP i) hs.le) (fun i => div_pos (exp_pos _) he)
    (by unfold normalize; simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ hs.ne')
    (by unfold sm normalize; simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ he.ne')
  linarith [gain_identity (normalize P) (sm z) (sm z')]

/- A positive threshold is represented as b+1. P is the tempered profile;
   beta = 1 leaves the evidence mass unchanged. -/
def peaks (b : ℕ) (u : I → ℕ) := univ.filter (fun i => b < u i)
def mass (β : ℝ) (u : I → ℕ) (i : I) := (u i : ℝ) ^ β
def target (b : ℕ) (β : ℝ) (u : I → ℕ) : Option (I → ℝ) :=
  if (peaks b u).card = 1 then some (normalize (mass β u)) else none

theorem abstain_iff (b : ℕ) (β : ℝ) (u : I → ℕ) :
    target b β u = none ↔ ¬ ∃! i, b < u i := by
  classical
  have h : (peaks b u).card = 1 ↔ ∃! i, b < u i := by
    rw [card_eq_one]
    constructor
    · rintro ⟨i, hi⟩
      have hmem (j : I) : b < u j ↔ j = i := by
        have hh : j ∈ peaks b u ↔ j ∈ ({i} : Finset I) := by rw [hi]
        simpa [peaks] using hh
      exact ⟨i, (hmem i).2 rfl, fun j hj => (hmem j).1 hj⟩
    · rintro ⟨i, hi, hu⟩
      refine ⟨i, ?_⟩
      ext j
      simp only [peaks, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨hu j, by rintro rfl; exact hi⟩
  simp [target, h]

theorem live_mass (b : ℕ) (β : ℝ) (u : I → ℕ) (i : I) (hi : b < u i) :
    0 < ∑ j, mass β u j := by
  have hi' : (0 : ℝ) < u i := by exact_mod_cast (Nat.zero_le b).trans_lt hi
  exact sum_pos' (fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    ⟨i, mem_univ _, Real.rpow_pos_of_pos hi' _⟩

theorem live_contract (b : ℕ) (β : ℝ) (hb : 0 < β) (u : I → ℕ)
    (i : I) (hi : b < u i) (hu : ∀ j, b < u j → j = i) :
    target b β u = some (normalize (mass β u)) ∧
    (∑ j, normalize (mass β u) j) = 1 ∧
    ∀ j, j ≠ i → normalize (mass β u) j < normalize (mass β u) i := by
  have hs := live_mass b β u i hi
  have hn : target b β u ≠ none := fun h => (abstain_iff _ _ _).mp h ⟨i, hi, hu⟩
  refine ⟨?_, by unfold normalize; simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ hs.ne', ?_⟩
  · unfold target at hn ⊢
    split at hn
    · exact ite_eq_left (by assumption)
    · exact (hn rfl).elim
  · intro j hj
    have hji : u j < u i := lt_of_le_of_lt (le_of_not_gt (fun h => hj (hu j h))) hi
    exact (div_lt_div_iff_of_pos_right hs).2
      (Real.rpow_lt_rpow (Nat.cast_nonneg _) (by exact_mod_cast hji) hb)

theorem live_descent [Nonempty I] (b : ℕ) (β : ℝ) (u : I → ℕ) (q z z' : I → ℝ)
    (h : target b β u = some q) (hd : 0 < gain q (sm z) (sm z')) :
    kl q (sm z') < kl q (sm z) ∧
    2 * tv q (sm z') ^ 2 + gain q (sm z) (sm z') ≤ kl q (sm z) := by
  have hn : target b β u ≠ none := by rw [h]; simp
  obtain ⟨i, hi, _⟩ := not_not.mp (mt (abstain_iff b β u).mpr hn)
  refine ⟨(descent_iff _ _ _).mpr hd, ?_⟩
  unfold target at h
  split at h
  · injection h with hq
    subst q
    exact residual_budget _ _ _ (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (live_mass b β u i hi) _ le_rfl
  · contradiction

def pair {T : Type} (a b : T) (i : Fin 2) := if i = 0 then a else b

theorem target_examples :
    target 1 1 (pair 3 1) = some (pair (3/4) (1/4)) ∧
    target 1 1 (pair 3 2) = none ∧ target 1 1 (pair 1 1) = none ∧
    target 1 1 (pair 0 0) = none := by
  have h := (live_contract 1 1 (by norm_num) (pair 3 1) 0 (by decide)
    (by intro j; fin_cases j <;> decide)).1
  refine ⟨h.trans (congrArg some ?_), ?_, ?_, ?_⟩
  · funext j
    fin_cases j <;> norm_num [normalize, mass, pair, Fin.sum_univ_two]
  all_goals
    unfold target
    exact ite_eq_right (by decide)

theorem zero_temperature_loses_peak :
    normalize (mass 0 (pair 3 1)) 0 = normalize (mass 0 (pair 3 1)) 1 := by
  simp [normalize, mass]

/- Strict improvement of the envelope need not give strict improvement of TV. -/
def start : Fin 2 → ℝ := pair (log 99) 0
def finish : Fin 2 → ℝ := fun _ => 0
def soft : Fin 2 → ℝ := pair (3/4) (1/4)

theorem descent_tv_reversal :
    target 1 1 (pair 3 1) = some soft ∧
    kl soft (sm finish) < kl soft (sm start) ∧
    tv soft (sm start) = 6/25 ∧ tv soft (sm finish) = 1/4 ∧
    gain soft (sm start) (sm start) = 0 := by
  have h0 : sm start = pair (99/100) (1/100) := by
    funext i
    fin_cases i <;> norm_num [sm, normalize, start, pair, Fin.sum_univ_two, exp_log]
  have h1 : sm finish = pair (1/2) (1/2) := by
    funext i
    fin_cases i <;> norm_num [sm, normalize, finish, pair, Fin.sum_univ_two]
  refine ⟨target_examples.1, (descent_iff _ _ _).2 ?_, ?_, ?_, by simp [gain]⟩
  · rw [h0, h1]
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < (99/100)^3 * (1/100))
      (by norm_num : (99/100:ℝ)^3 * (1/100) < (1/2)^4)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    rw [gain, Fin.sum_univ_two]
    change 0 < 3/4 * (log (1/2) - log (99/100)) + 1/4 * (log (1/2) - log (1/100))
    linarith
  · rw [h0]
    norm_num [tv, soft, pair, Fin.sum_univ_two]
  · rw [h1]
    norm_num [tv, soft, pair, Fin.sum_univ_two]

/- The constant is sharp even within live, three-label, strictly soft targets. -/
def triple {T : Type} (a b : T) (i : Fin 3) := if i = 0 then a else b
def balanced : Fin 3 → ℝ := triple (1/2) (1/4)
def tilt (t : ℝ) := triple ((1/2)*(1+t)) ((1/4)*(1-t))
def tiltedLogits (t : ℝ) (i : Fin 3) := log (tilt t i)

theorem live_balanced : target 1 1 (triple 2 1) = some balanced := by
  have h := (live_contract 1 1 (by norm_num) (triple 2 1) 0 (by decide)
    (by intro j; fin_cases j <;> decide)).1
  refine h.trans (congrArg some ?_)
  funext j
  fin_cases j <;> norm_num [normalize, mass, balanced, triple, Fin.sum_univ_three]

theorem tilt_exact (t : ℝ) (ht : 0 < t) (hu : t < 1) :
    tv balanced (sm (tiltedLogits t)) = t/2 ∧
    kl balanced (sm (tiltedLogits t)) = -log (1-t^2)/2 := by
  have hpos : ∀ i, 0 < tilt t i := by
    intro i
    have := sub_pos.mpr hu
    unfold tilt triple
    split <;> positivity
  have hsum : ∑ i, tilt t i = 1 := by
    simp [tilt, triple, Fin.sum_univ_three]
    ring
  have hsm : sm (tiltedLogits t) = tilt t := by
    funext i
    simp only [sm, normalize, tiltedLogits, fun j => exp_log (hpos j), hsum, div_one]
  rw [hsm]
  constructor
  · rw [tv, Fin.sum_univ_three]
    change (|1/2 - 1/2*(1+t)| + |1/4 - 1/4*(1-t)| + |1/4 - 1/4*(1-t)|)/2 = t/2
    rw [abs_of_neg (by linarith : (1:ℝ)/2 - 1/2*(1+t) < 0),
      abs_of_pos (by linarith : (0:ℝ) < 1/4 - 1/4*(1-t))]
    ring
  · have hplus : 0 < 1+t := by linarith
    have hminus : 0 < 1-t := by linarith
    rw [kl, Fin.sum_univ_three]
    change 1/2 * (log (1/2) - log (1/2*(1+t))) + 1/4 * (log (1/4) - log (1/4*(1-t))) +
      1/4 * (log (1/4) - log (1/4*(1-t))) = -log (1-t^2)/2
    rw [show 1-t^2 = (1+t)*(1-t) by ring,
      log_mul hplus.ne' hminus.ne', log_mul (by norm_num : (1:ℝ)/2 ≠ 0) hplus.ne',
      log_mul (by norm_num : (1:ℝ)/4 ≠ 0) hminus.ne']
    ring

theorem pinsker_sharp (c : ℝ) (hc : 2 < c) :
    ∃ z₀ z : Fin 3 → ℝ, kl balanced (sm z) < kl balanced (sm z₀) ∧
      0 < tv balanced (sm z) ∧ kl balanced (sm z) < c * tv balanced (sm z)^2 := by
  have hc' : 0 < c := by linarith
  let t := Real.sqrt ((c-2)/(2*c))
  have ha : 0 < (c-2)/(2*c) := div_pos (by linarith) (by positivity)
  have ht : 0 < t := sqrt_pos.2 ha
  have he : t^2 = (c-2)/(2*c) := Real.sq_sqrt ha.le
  have ht2 : t^2 < 1 := by rw [he, div_lt_iff₀ (by positivity)]; linarith
  have he' := (eq_div_iff (by positivity : 2*c ≠ 0)).mp he
  obtain ⟨hv, hk⟩ := tilt_exact t ht (by nlinarith)
  have ht1 : t < 1 := by nlinarith
  let u := (1+t)/2
  have hu : t < u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hu0 := ht.trans hu
  have hku := (tilt_exact u hu0 hu1).2
  have hl' := Real.log_lt_log (by nlinarith : 0 < 1-u^2) (by nlinarith : 1-u^2 < 1-t^2)
  refine ⟨tiltedLogits u, tiltedLogits t, by rw [hk, hku]; linarith, ?_⟩
  rw [hv, hk]
  refine ⟨by positivity, ?_⟩
  have hd := sub_pos.mpr ht2
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [Real.log_inv] at hl
  have hh : (1-t^2)⁻¹ - 1 < c * t^2 / 2 := by
    rw [sub_lt_iff_lt_add, ← one_div, div_lt_iff₀ hd]
    have : 0 < c*(1-t^2)-2 := by linarith
    linarith only [mul_pos this (pow_pos ht 2)]
  linarith

/- Split conformal. The test item is part of the N scores. Its own index
   never contributes a strictly smaller score. Ties therefore favor inclusion. -/
variable {N : ℕ}
def misses (s : Fin N → ℝ) (k : ℕ) (i : Fin N) : Prop :=
  k ≤ (univ.filter (fun j => s j < s i)).card

open Classical in
theorem rank_bound (s : Fin N → ℝ) (k : ℕ) (hk : k ≤ N) :
    (univ.filter (misses s k)).card + k ≤ N := by
  let B := univ.filter (misses s k)
  by_cases h : B.Nonempty
  · obtain ⟨i, hi, hmin⟩ := exists_min_image B s h
    have hsub : univ.filter (fun j => s j < s i) ⊆ univ.filter (fun j => ¬ misses s k j) := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _, fun hm => ?_⟩
      exact (not_lt_of_ge (hmin j (mem_filter.mpr ⟨mem_univ j, hm⟩))) (mem_filter.mp hj).2
    have hn := Nat.le_trans (show k ≤ (univ.filter (fun j => s j < s i)).card from
      (mem_filter.mp hi).2) (card_le_card hsub)
    have hc := card_filter_add_card_filter_not (s := univ) (misses s k)
    rw [card_univ, Fintype.card_fin] at hc
    exact (Nat.add_le_add_left hn _).trans hc.le
  · have he := not_nonempty_iff_eq_empty.mp h
    change B.card + k ≤ N
    simpa [he] using hk

theorem split_cut (N : ℕ) (α : ℝ) (ha : 0 ≤ α) :
    ⌈(1-α)*N⌉₊ ≤ N ∧ (1-α)*N ≤ (⌈(1-α)*N⌉₊ : ℝ) := by
  exact ⟨Nat.ceil_le.mpr (by nlinarith [mul_nonneg ha (Nat.cast_nonneg N : (0:ℝ) ≤ N)]),
    Nat.le_ceil _⟩

/-- Four distinct scores attain 1/4. One smaller rank doubles the miss rate.
    At a tie, replacing < with ≤ can instead exclude the entire panel. -/
theorem rank_examples :
    (univ.filter (fun i : Fin 4 => 3 ≤ (univ.filter
      (fun j : Fin 4 => j.val < i.val)).card)).card = 1 ∧
    (univ.filter (fun i : Fin 4 => 2 ≤ (univ.filter
      (fun j : Fin 4 => j.val < i.val)).card)).card = 2 ∧
    (univ.filter (fun _ : Fin 4 => 3 ≤ (univ.filter
      (fun _ : Fin 4 => (1:ℕ) ≤ 1)).card)).card = 4 := by decide

variable {Ω : Type} [Fintype Ω]
structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

open Classical

def flag (E : Prop) : ℝ := if E then 1 else 0
def risk (μ : Law Ω) (E : Ω → Prop) : ℝ := ∑ x, μ.w x * flag (E x)

/-- Only equal marginal rank tails are needed. A fully exchangeable vector
    supplies this symmetry. Independent channels are unnecessary. -/
theorem split_coverage (μ : Law Ω) (s : Ω → Fin N → ℝ) (test : Fin N) (α : ℝ)
    (ha : 0 ≤ α) (k : ℕ) (hk : k = ⌈(1-α)*N⌉₊)
    (hsym : ∀ j, risk μ (fun x => misses (s x) k j) =
      risk μ (fun x => misses (s x) k test)) :
    risk μ (fun x => misses (s x) k test) ≤ α := by
  have hN : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le test.val).trans_lt test.isLt
  have hc := split_cut N α ha
  rw [← hk] at hc
  have htot : (N : ℝ) * risk μ (fun x => misses (s x) k test) ≤ N - (k : ℝ) := by
    calc
      _ = ∑ j, risk μ (fun x => misses (s x) k j) := by simp_rw [hsym]; simp
      _ = ∑ x, μ.w x * ∑ j, (if misses (s x) k j then (1:ℝ) else 0) := by
        unfold risk flag
        rw [sum_comm]
        simp only [mul_sum]
      _ ≤ ∑ x, μ.w x * ((N:ℝ)-k) := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (μ.pos x)
        rw [sum_boole, le_sub_iff_add_le]
        exact_mod_cast rank_bound (s x) k hc.1
      _ = _ := by rw [← sum_mul, μ.total, one_mul]
  exact (mul_le_mul_iff_right₀ hN).mp (by linarith [hc.2])

variable {H : Type} [Fintype H]

/-- One channel can issue at most one unit. A covered non-singleton is silent. -/
def unit (C : Finset I) (i : I) : ℕ := if C = {i} then 1 else 0
def wrong (C : Finset I) (y : I) : ℕ := if C.card = 1 ∧ y ∉ C then 1 else 0
def profile (C : H → Finset I) (A : I → ℕ) (i : I) := A i + ∑ h, unit (C h) i
def effective (C : H → Finset I) (a : ℕ) (y : I) := a + ∑ h, wrong (C h) y

omit [Fintype I]

theorem wrong_iff (C : Finset I) (y : I) :
    wrong C y = 1 ↔ ∃ i, i ≠ y ∧ unit C i = 1 := by
  simp only [wrong, unit, ite_eq_left_iff, zero_ne_one, imp_false, not_not, card_eq_one]
  constructor
  · rintro ⟨⟨i, rfl⟩, hy⟩
    exact ⟨i, fun e => hy (by rw [e]; exact mem_singleton_self _), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, by simpa using Ne.symm hi⟩

/-- A wrong peak above budget implies excess, including in the presence of
    arbitrary additional units with per-wrong-label upper bound a. -/
theorem wrong_peak_excess (C : H → Finset I) (A : I → ℕ) (a b : ℕ) (i y : I)
    (hi : i ≠ y) (ha : A i ≤ a) (hp : b < profile C A i) :
    b < effective C a y := by
  apply lt_of_lt_of_le hp
  apply Nat.add_le_add ha
  apply sum_le_sum
  intro h _
  by_cases he : C h = {i}
  · simp [he, unit, wrong, Ne.symm hi]
  · simp [he, unit]

/-- Stronger tail version. Reserve r additional units, so r+1 mistakes
    are necessary. This is a marginal probability over the entire panel. -/
theorem excess_bound (μ : Law Ω) (C : Ω → H → Finset I) (y : Ω → I)
    (a : Ω → ℕ) (f r : ℕ) (α : H → ℝ) (ha : ∀ x, a x ≤ f)
    (hc : ∀ h, risk μ (fun x => y x ∉ C x h) ≤ α h) :
    ((r:ℝ)+1) * risk μ (fun x => f+r < effective (C x) (a x) (y x)) ≤ ∑ h, α h := by
  have point (x : Ω) :
      ((r:ℝ)+1) * flag (f+r < effective (C x) (a x) (y x)) ≤
        ∑ h, flag (y x ∉ C x h) := by
    unfold flag
    split
    next he =>
      rw [mul_one]
      unfold effective at he
      have hn : r+1 ≤ ∑ h, wrong (C x h) (y x) := by have := ha x; omega
      have hw : (r:ℝ)+1 ≤ ∑ h, (wrong (C x h) (y x) : ℝ) := by exact_mod_cast hn
      refine hw.trans (sum_le_sum ?_)
      intro h _
      by_cases hm : y x ∈ C x h
      · simp [wrong, hm]
      · simp [wrong, hm]; split <;> norm_num
    next =>
      rw [mul_zero]
      apply sum_nonneg
      intro h _
      split <;> norm_num
  calc
    _ ≤ ∑ x, μ.w x * ∑ h, flag (y x ∉ C x h) := by
      unfold risk
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (point x) (μ.pos x)
    _ = ∑ h, risk μ (fun x => y x ∉ C x h) := by
      unfold risk
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum (fun h _ => hc h)

theorem budgeted_channels (μ : Law Ω) (C : Ω → H → Finset I) (y : Ω → I)
    (a : Ω → ℕ) (f : ℕ) (α : H → ℝ) (δ : ℝ) (ha : ∀ x, a x ≤ f)
    (hc : ∀ h, risk μ (fun x => y x ∉ C x h) ≤ α h) (hd : ∑ h, α h ≤ δ) :
    risk μ (fun x => f < effective (C x) (a x) (y x)) ≤ δ := by
  simpa using (excess_bound μ C y a f 0 α ha hc).trans hd

/-- End-to-end bridge from the rank events of heterogeneous channels. -/
theorem conformal_excess (μ : Law Ω) (C : Ω → H → Finset I) (y : Ω → I)
    (a : Ω → ℕ) (f r : ℕ) (α : H → ℝ) (ha : ∀ x, a x ≤ f) (hα : ∀ h, 0 ≤ α h)
    (n : H → ℕ) (s : ∀ h, Ω → Fin (n h) → ℝ) (t : ∀ h, Fin (n h)) (k : H → ℕ)
    (hk : ∀ h, k h = ⌈(1-α h)*n h⌉₊)
    (hs : ∀ h j, risk μ (fun x => misses (s h x) (k h) j) =
      risk μ (fun x => misses (s h x) (k h) (t h)))
    (hc : ∀ h x, y x ∉ C x h ↔ misses (s h x) (k h) (t h)) :
    ((r:ℝ)+1) * risk μ (fun x => f+r < effective (C x) (a x) (y x)) ≤ ∑ h, α h := by
  apply excess_bound μ C y a f r α ha
  intro h
  have he : (fun x => y x ∉ C x h) = (fun x => misses (s h x) (k h) (t h)) :=
    funext (fun x => propext (hc h x))
  rw [he]
  exact split_coverage μ (s h) (t h) (α h) (hα h) (k h) (hk h) (hs h)

/-- Two channels with identical marginal risk. The same law can realize
    disjoint failures or perfectly synchronized failures. -/
def four : Law (Fin 4) where
  w := fun _ => 1/4
  pos := by intro; norm_num
  total := by norm_num [Fin.sum_univ_four]

def panel (together : Bool) (x : Fin 4) (h : Fin 2) : Finset (Fin 2) :=
  if x.val = (if together then 0 else h.val) then {1} else {0}

theorem disjoint_countermodel :
    (∀ h, risk four (fun x => 0 ∉ panel false x h) = 1/4) ∧
    risk four (fun x => 1 < effective (panel false x) 1 0) = 1/2 ∧
    (1/4:ℝ) < 1/2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro h
    fin_cases h <;> norm_num [risk, flag, four, panel, Fin.sum_univ_four]
  · simp only [effective, Fin.sum_univ_two]
    norm_num [risk, flag, four, panel, wrong, Fin.sum_univ_four]

theorem reserve_attained :
    (∀ h, risk four (fun x => 0 ∉ panel true x h) = 1/4) ∧
    risk four (fun x => 1+1 < effective (panel true x) 1 0) = 1/4 := by
  constructor
  · intro h
    norm_num [risk, flag, four, panel, Fin.sum_univ_four]
  · simp only [effective, Fin.sum_univ_two]
    norm_num [risk, flag, four, panel, wrong, Fin.sum_univ_four]

theorem covered_set_countermodel :
    (0:ℕ) ∈ ({0,1} : Finset ℕ) ∧ unit ({0,1} : Finset ℕ) 1 = 0 ∧
    (1:ℕ) ∈ ({0,1} : Finset ℕ) ∧ (1:ℕ) ≠ 0 := by
  norm_num [unit]

/- A spike at a uniformly random index has exchangeable scores and saturates
   split coverage. Always placing it last destroys the guarantee. -/
def spike (x i : Fin 4) : ℝ := if i = x then 1 else 0

theorem spike_miss (x j : Fin 4) : misses (spike x) 3 j ↔ x = j := by
  unfold misses
  by_cases h : j = x
  · subst j
    have he : univ.filter (fun i => spike x i < spike x x) = univ.erase x := by
      ext i
      by_cases hi : i = x <;> simp [spike, hi]
    rw [he, card_erase_of_mem (mem_univ x)]
    simp
  · have he : univ.filter (fun i => spike x i < spike x j) = ∅ := by
      ext i
      by_cases hi : i = x <;> simp [spike, hi, h]
    simp [he, Ne.symm h]

theorem symmetry_boundary :
    (∀ j, risk four (fun x => misses (spike x) 3 j) = 1/4) ∧
    risk four (fun _ => misses (spike 3) 3 3) = 1 := by
  constructor
  · intro j
    simp [risk, flag, spike_miss, mul_ite, four]
  · simp [risk, flag, spike_miss, four.total]

/-- Direct bound on an incorrect *live* quorum, before any model update.
    A is an extra profile, a bounds extra wrong units, b=f+r. -/
theorem wrong_quorum_risk (μ : Law Ω) (C : Ω → H → Finset I) (y : Ω → I)
    (A : Ω → I → ℕ) (a : Ω → ℕ) (f r : ℕ) (α : H → ℝ)
    (ha : ∀ x, a x ≤ f) (hA : ∀ x i, i ≠ y x → A x i ≤ a x)
    (hc : ∀ h, risk μ (fun x => y x ∉ C x h) ≤ α h) :
    ((r:ℝ)+1) * risk μ (fun x => ∃ i, i ≠ y x ∧ f+r < profile (C x) (A x) i ∧
      ∀ j, f+r < profile (C x) (A x) j → j = i) ≤ ∑ h, α h := by
  refine le_trans ?_ (excess_bound μ C y a f r α ha hc)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold risk flag
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (μ.pos x)
  split
  next he =>
    obtain ⟨i, hi, hp, _⟩ := he
    rw [ite_eq_left (wrong_peak_excess _ _ _ _ _ _ hi (hA x i hi) hp)]
  next => split <;> norm_num

/-- Add exactly one wrong background unit. The wrong class becomes
    the unique peak on both disjoint failures, or on the one joint failure. -/
def incorrect (shared : Bool) (b : ℕ) (x : Fin 4) : Prop :=
  let u := profile (panel shared x) (pair 0 1)
  ∃ i, i ≠ 0 ∧ b < u i ∧ ∀ j, b < u j → j = i

theorem wrong_quorum_attained :
    risk four (incorrect false 1) = 1/2 ∧ risk four (incorrect true 2) = 1/4 := by
  simp only [risk, Fin.sum_univ_four, incorrect, Fin.exists_fin_two, Fin.forall_fin_two,
    profile, Fin.sum_univ_two]
  norm_num [four, flag, unit, panel, pair]

end JubileeV6.M12
end

#print axioms JubileeV6.M12.scalar
#print axioms JubileeV6.M12.pinsker
#print axioms JubileeV6.M12.gain_identity
#print axioms JubileeV6.M12.descent_iff
#print axioms JubileeV6.M12.residual_budget
#print axioms JubileeV6.M12.abstain_iff
#print axioms JubileeV6.M12.live_mass
#print axioms JubileeV6.M12.live_contract
#print axioms JubileeV6.M12.live_descent
#print axioms JubileeV6.M12.target_examples
#print axioms JubileeV6.M12.zero_temperature_loses_peak
#print axioms JubileeV6.M12.descent_tv_reversal
#print axioms JubileeV6.M12.live_balanced
#print axioms JubileeV6.M12.tilt_exact
#print axioms JubileeV6.M12.pinsker_sharp
#print axioms JubileeV6.M12.rank_bound
#print axioms JubileeV6.M12.split_cut
#print axioms JubileeV6.M12.rank_examples
#print axioms JubileeV6.M12.split_coverage
#print axioms JubileeV6.M12.wrong_iff
#print axioms JubileeV6.M12.wrong_peak_excess
#print axioms JubileeV6.M12.excess_bound
#print axioms JubileeV6.M12.budgeted_channels
#print axioms JubileeV6.M12.conformal_excess
#print axioms JubileeV6.M12.disjoint_countermodel
#print axioms JubileeV6.M12.reserve_attained
#print axioms JubileeV6.M12.covered_set_countermodel
#print axioms JubileeV6.M12.spike_miss
#print axioms JubileeV6.M12.symmetry_boundary
#print axioms JubileeV6.M12.wrong_quorum_risk
#print axioms JubileeV6.M12.wrong_quorum_attained
