import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! V5-M38. Exact graph recovery under a hard bit budget, and a separate
    curvature certificate for deciding strict joint descent with side information. -/

open MeasureTheory Set
noncomputable section
namespace JubileeV5.M38

/- A graph is indexed by a fixed public flattening of the possible pairs.
   Each internal node reads one bit. A leaf names a whole graph. -/
abbrev Graph (n : ℕ) := Fin n → Bool

inductive Tree (n : ℕ) where
  | out (label : Graph n)
  | ask (i : Fin n) (no yes : Tree n)

variable {n q r : ℕ}

def run (x : Graph n) : Tree n → Graph n
  | .out y => y
  | .ask i a b => if x i then run x b else run x a

def depth : Tree n → ℕ
  | .out _ => 0
  | .ask _ a b => max (depth a) (depth b) + 1

def leaves : Tree n → ℕ
  | .out _ => 1
  | .ask _ a b => leaves a + leaves b

def labels : Tree n → Finset (Graph n)
  | .out y => {y}
  | .ask _ a b => labels a ∪ labels b

def hit (T : Tree n) (x : Graph n) : ℝ := if run x T = x then 1 else 0

theorem run_mem (T : Tree n) (x : Graph n) : run x T ∈ labels T := by
  induction T with
  | out => simp [run, labels]
  | ask i a b ha hb => cases h : x i <;> simp [run, labels, h, ha, hb]

theorem leaf_count (T : Tree n) :
    (labels T).card ≤ leaves T ∧ leaves T ≤ 2 ^ depth T := by
  induction T with
  | out => simp [labels, leaves, depth]
  | ask i a b ha hb =>
    have ha' := ha.2.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_max_left (depth a) (depth b)))
    have hb' := hb.2.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_max_right (depth a) (depth b)))
    simp only [labels, leaves, depth, pow_succ]
    exact ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add ha.1 hb.1), by omega⟩

theorem deterministic_ceiling (T : Tree n) (h : depth T ≤ q) :
    (∑ x, hit T x) ≤ (2 : ℝ)^q := by
  have sub : Finset.univ.filter (fun x => run x T = x) ⊆ labels T := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2 ▸ run_mem T x
  have hc := (Finset.card_le_card sub).trans ((leaf_count T).1.trans
    ((leaf_count T).2.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)))
  unfold hit
  rw [Finset.sum_boole]
  exact_mod_cast hc

/- A common, input-independent tape measure. Normalization permits both
   arbitrary probability laws and finite counting measure. -/
variable {Ω : Type*} [MeasurableSpace Ω]

def success (μ : Measure Ω) (T : Ω → Tree n) (x : Graph n) : ℝ :=
  (∫ w, hit (T w) x ∂μ) / μ.real univ

theorem total_success_le (μ : Measure Ω) [IsFiniteMeasure μ] (hm : 0 < μ.real univ)
    (T : Ω → Tree n) (hi : ∀ x, Integrable (fun w => hit (T w) x) μ)
    (hb : ∀ᵐ w ∂μ, depth (T w) ≤ q) :
    (∑ x, success μ T x) ≤ (2 : ℝ)^q := by
  have hsum : ∀ x ∈ (Finset.univ : Finset (Graph n)),
      Integrable (fun w => hit (T w) x) μ := fun x _ => hi x
  have bound : (fun w => ∑ x, hit (T w) x) ≤ᵐ[μ] (fun _ => (2 : ℝ)^q) :=
    hb.mono fun w hw => deterministic_ceiling (T w) hw
  unfold success
  rw [← Finset.sum_div, ← integral_finsetSum _ hsum, div_le_iff₀ hm]
  have h := integral_mono_ae (integrable_finsetSum _ hsum) (integrable_const _) bound
  rw [integral_const, smul_eq_mul, mul_comm] at h
  exact h

theorem randomized_ceiling (μ : Measure Ω) [IsFiniteMeasure μ] (hm : 0 < μ.real univ)
    (T : Ω → Tree n) (hi : ∀ x, Integrable (fun w => hit (T w) x) μ)
    (hb : ∀ᵐ w ∂μ, depth (T w) ≤ q) :
    ∃ x, success μ T x ≤ (2 : ℝ)^q / 2^n := by
  have hconst : (∑ _x : Graph n, (2 : ℝ)^q / 2^n) = 2^q := by
    simp only [Finset.sum_const, Finset.card_univ, Graph, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty
    ((total_success_le μ hm T hi hb).trans_eq hconst.symm)
  exact ⟨x, hx⟩

/- Compile a schedule and a decoder to an actual binary tree. -/
def compile : (k : ℕ) → (Fin k → Fin n) → (Graph k → Graph n) → Tree n
  | 0, _, f => .out (f Fin.elim0)
  | k+1, ix, f => .ask (ix 0)
      (compile k (ix ∘ Fin.succ) (fun y => f (Fin.cons false y)))
      (compile k (ix ∘ Fin.succ) (fun y => f (Fin.cons true y)))

theorem compile_spec (k : ℕ) (ix : Fin k → Fin n) (f : Graph k → Graph n) (x : Graph n) :
    depth (compile k ix f) = k ∧ run x (compile k ix f) = f (x ∘ ix) := by
  induction k with
  | zero =>
    have he : (Fin.elim0 : Graph 0) = x ∘ ix := funext fun i => Fin.elim0 i
    simp [compile, run, depth, he]
  | succ k ih =>
    have a := ih (ix ∘ Fin.succ) (fun y => f (Fin.cons false y))
    have b := ih (ix ∘ Fin.succ) (fun y => f (Fin.cons true y))
    simp only [compile, depth, run, a.1, b.1, max_self, a.2, b.2, true_and]
    have he : Fin.cons (x (ix 0)) (x ∘ (ix ∘ Fin.succ)) = x ∘ ix :=
      Fin.cons_self_tail (x ∘ ix)
    cases h : x (ix 0) <;> simp [h] at he ⊢ <;> rw [he]

def strategy (q : ℕ) (s : Graph r) : Tree (q+r) :=
  compile q (Fin.castAdd r) (fun y => Fin.append y s)

theorem unique_winning_suffix (s : Graph r) (x : Graph (q+r)) :
    depth (strategy q s) = q ∧
    (run x (strategy q s) = x ↔ s = fun i => x (Fin.natAdd q i)) := by
  have h := compile_spec q (Fin.castAdd r) (fun y => Fin.append y s) x
  refine ⟨h.1, ?_⟩
  rw [strategy, h.2]
  constructor
  · intro he
    funext i
    simpa only [Fin.append_right] using congrFun he (Fin.natAdd q i)
  · intro he
    rw [he]
    exact Fin.append_castAdd_natAdd

theorem fair_attainment (q r : ℕ) :
    0 < (Measure.count : Measure (Graph r)).real univ ∧
    (∀ s : Graph r, depth (strategy q s) = q) ∧
    (∀ x : Graph (q+r), Integrable (fun s => hit (strategy q s) x) Measure.count ∧
      success Measure.count (strategy q) x = (2 : ℝ)^q / 2^(q+r)) := by
  have mass : (Measure.count : Measure (Graph r)).real univ = (2 : ℝ)^r := by
    simp [Nat.card_eq_fintype_card, Graph]
  refine ⟨by rw [mass]; positivity, fun s => (unique_winning_suffix s (fun _ => false)).1, ?_⟩
  intro x
  refine ⟨Integrable.of_finite, ?_⟩
  rw [success, integral_count, mass]
  simp only [hit, (unique_winning_suffix _ x).2, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, pow_add]
  field_simp

def Achievable (n q : ℕ) (p : ℝ) : Prop :=
  ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S) (T : S → Tree n),
    IsFiniteMeasure μ ∧ 0 < μ.real univ ∧ (∀ᵐ s ∂μ, depth (T s) ≤ q) ∧
    ∀ x, Integrable (fun s => hit (T s) x) μ ∧ p ≤ success μ T x

theorem exact_frontier (hq : q ≤ n) (p : ℝ) :
    Achievable n q p ↔ p ≤ (2 : ℝ)^q / 2^n := by
  constructor
  · rintro ⟨S, m, μ, T, hf, hm, hb, hs⟩
    obtain ⟨x, hx⟩ := randomized_ceiling μ hm T (fun y => (hs y).1) hb
    exact (hs x).2.trans hx
  · intro hp
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
    obtain ⟨hm, hd, hs⟩ := fair_attainment q r
    exact ⟨Graph r, inferInstance, Measure.count, strategy q, inferInstance, hm,
      ae_of_all _ fun s => (hd s).le, fun x => ⟨(hs x).1, hp.trans_eq (hs x).2.symm⟩⟩

theorem graph_witness : Achievable 9 4 (1/32) ∧ ¬ Achievable 9 4 (1/31) := by
  rw [exact_frontier (by decide : 4 ≤ 9), exact_frontier (by decide : 4 ≤ 9)]
  norm_num

/- Only reachable branches need respect the budget. Truncation uses an
   arbitrary default label once a path would need an extra query. -/
def calls (x : Graph n) : Tree n → ℕ
  | .out _ => 0
  | .ask i a b => (if x i then calls x b else calls x a) + 1

def cut : ℕ → Tree n → Tree n
  | _, .out y => .out y
  | 0, .ask _ _ _ => .out (fun _ => false)
  | k+1, .ask i a b => .ask i (cut k a) (cut k b)

theorem cut_spec (T : Tree n) (k : ℕ) :
    depth (cut k T) ≤ k ∧ ∀ x, calls x T ≤ k → run x (cut k T) = run x T := by
  induction T generalizing k with
  | out => cases k <;> simp [cut, depth, run]
  | ask i a b ha hb =>
    cases k with
    | zero => simp [cut, depth, calls]
    | succ k =>
      constructor
      · simp [cut, depth, (ha k).1, (hb k).1]
      · intro x h
        cases e : x i <;> simp [calls, run, cut, e] at h ⊢
        · exact (ha k).2 x h
        · exact (hb k).2 x h

theorem reached_path_ceiling (μ : Measure Ω) [IsFiniteMeasure μ] (hm : 0 < μ.real univ)
    (T : Ω → Tree n) (hi : ∀ x, Integrable (fun w => hit (T w) x) μ)
    (hb : ∀ x, ∀ᵐ w ∂μ, calls x (T w) ≤ q) :
    ∃ x, success μ T x ≤ (2 : ℝ)^q / 2^n := by
  have eq (x : Graph n) : (fun w => hit (T w) x) =ᵐ[μ] fun w => hit (cut q (T w)) x :=
    (hb x).mono fun w hw => by simp only [hit, (cut_spec (T w) q).2 x hw]
  obtain ⟨x, hx⟩ := randomized_ceiling μ hm (fun w => cut q (T w))
    (fun x => (hi x).congr (eq x)) (ae_of_all _ fun w => (cut_spec (T w) q).1)
  exact ⟨x, (congrArg (fun a => a / μ.real univ) (integral_congr_ae (eq x))).trans_le hx⟩

/- Nonnegative loss family with arbitrary real cross coefficient k.
   The singleton observer sees the *entire* two real axis restrictions. -/
def loss (k a b : ℝ) : ℝ := (3 - a - b + a^2/2 + k*a*b)^2

def axes (k : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun a => loss k a 0, fun b => loss k 0 b)

def cross (k a b : ℝ) : ℝ := deriv (fun x => deriv (loss k x) b) a

theorem axes_constant (k j : ℝ) : axes k = axes j := by
  simp [axes, loss]

theorem derivative_b (k a b : ℝ) :
    deriv (loss k a) b = 2*(3-a-b+a^2/2+k*a*b)*(-1+k*a) := by
  have h := ((((hasDerivAt_id' b).const_sub (3-a)).add_const (a^2/2)).add
    ((hasDerivAt_id' b).const_mul (k*a))).fun_pow 2
  unfold loss
  simpa using h.deriv

theorem mixed_formula (k a b : ℝ) :
    cross k a b = 2*(-1+a+k*b)*(-1+k*a) + 2*k*(3-a-b+a^2/2+k*a*b) := by
  unfold cross
  simp_rw [derivative_b]
  have h := hasDerivAt_id' a
  have h1 := ((((h.const_sub 3).sub_const b).add ((h.fun_pow 2).div_const 2)).add
    ((h.const_mul k).mul_const b)).const_mul 2
  have h2 := (h.const_mul k).const_add (-1)
  exact (h1.mul h2).deriv.trans (by norm_num [Pi.add_apply]; ring)

theorem arbitrary_hidden_curvature (z : ℝ) :
    ∃ k, axes k = axes 0 ∧ cross k 0 0 = z ∧ ∀ a b, 0 ≤ loss k a b := by
  refine ⟨(z-2)/6, axes_constant _ _, ?_, fun a b => sq_nonneg _⟩
  rw [mixed_formula]
  ring

def coeff (v : Bool) : ℝ := if v then 7/2 else 0

def observations (x : Graph n) := fun i => axes (coeff (x i))

theorem pair_realization (x y : Graph n) :
    observations x = observations y ∧
    ∀ i, (cross (coeff (x i)) 0 0 = if x i then 23 else 2) ∧
      (loss (coeff (x i)) 1 1 = if x i then 25 else 9/4) ∧
      (loss (coeff (x i)) 1 1 > loss (coeff (x i)) 0 0 ↔ x i = true) := by
  refine ⟨funext fun _ => axes_constant _ _, ?_⟩
  intro i
  cases h : x i <;> norm_num [mixed_formula, coeff, loss]

theorem no_singleton_decoder (i : Fin n)
    (D : (Fin n → (ℝ → ℝ) × (ℝ → ℝ)) → ℝ) :
    ∃ x : Graph n, D (observations x) ≠ cross (coeff (x i)) 0 0 := by
  by_contra! hall
  have h := (pair_realization (fun _ : Fin n => false) (fun _ => true)).1
  have bad := congrArg D h
  rw [hall, hall] at bad
  norm_num [mixed_formula, coeff] at bad

/- All pair slices coexist in one nonnegative scalar objective. -/
variable {m : ℕ}

def pulse (i : Fin m) (a : ℝ) (p : Fin m) : ℝ := if i = p then a else 0

def bank (x : Graph (m*n)) (a : Fin m → ℝ) (b : Fin n → ℝ) : ℝ :=
  (3 - (∑ i, a i) - (∑ j, b j) + (∑ i, (a i)^2)/2 +
    ∑ i, ∑ j, coeff (x (finProdFinEquiv (i,j))) * a i * b j)^2

theorem bank_restriction (x : Graph (m*n)) (i : Fin m) (j : Fin n) (a b : ℝ) :
    bank x (pulse i a) (pulse j b) = loss (coeff (x (finProdFinEquiv (i,j)))) a b := by
  simp [bank, pulse, loss, mul_ite, ite_mul, ite_pow]

theorem real_ray_sign (k t : ℝ) (hk : 0 ≤ k) (ht : 0 < t) :
    (loss k t t < 9 ↔ t*(k+1/2) < 2) ∧ (loss k t t = 9 ↔ t*(k+1/2) = 2) ∧
    (9 < loss k t t ↔ 2 < t*(k+1/2)) := by
  let P := t*(6-2*t+t^2/2+k*t^2)
  have hp : 0 < P := mul_pos ht (by nlinarith [sq_nonneg (t-2), mul_nonneg hk (sq_nonneg t)])
  have he : loss k t t - 9 = P*(t*(k+1/2)-2) := by unfold P loss; ring
  have heq : P*(t*(k+1/2)-2) = 0 ↔ t*(k+1/2)-2 = 0 := by simp [hp.ne']
  have hlt : P*(t*(k+1/2)-2) < P*0 ↔ t*(k+1/2)-2 < 0 := mul_lt_mul_iff_right₀ hp
  have hgt : P*0 < P*(t*(k+1/2)-2) ↔ 0 < t*(k+1/2)-2 := mul_lt_mul_iff_right₀ hp
  rw [mul_zero] at hlt hgt
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_neg, he, hlt, sub_neg]
  · rw [← sub_eq_zero, he, heq, sub_eq_zero]
  · rw [← sub_pos, he, hgt, sub_pos]

/- The interval encloses the effective second-order coefficient. A whole
   segment C² certificate suffices by the Lagrange form of Taylor's theorem. -/
def Encloses (φ : ℝ → ℝ) (t R l u : ℝ) : Prop :=
  ∃ H ∈ Icc l u, φ t - φ 0 = t/2 * (t*H - 2*R)

def screen (t R l u : ℝ) : Option Bool :=
  if t*u < 2*R then some true else if 2*R ≤ t*l then some false else none

variable {φ : ℝ → ℝ} {t R l u : ℝ}

theorem segment_encloses (ht : 0 < t) (hc : ContDiffOn ℝ 2 φ (Icc 0 t))
    (hs : HasDerivAt φ (-R) 0) (hb : ∀ z ∈ Ioo 0 t, iteratedDeriv 2 φ z ∈ Icc l u) :
    Encloses φ t R l u := by
  have h' : ContDiffOn ℝ (↑(1 : ℕ) + 1) φ (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]
    norm_num
    exact hc
  obtain ⟨z, hz, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) ht.ne h'
  have hd : derivWithin φ (uIcc 0 t) 0 = -R :=
    hs.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc ht.ne _ left_mem_uIcc)
  rw [uIoo_of_lt ht] at hz
  refine ⟨_, hb z hz, ?_⟩
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hd] at he
  norm_num [Nat.factorial] at he
  linarith

theorem mixed_encloses {D C : ℝ → ℝ} {dl du cl cu : ℝ}
    (ht : 0 < t) (hc : ContDiffOn ℝ 2 φ (Icc 0 t)) (hs : HasDerivAt φ (-R) 0)
    (splitH : ∀ z ∈ Ioo 0 t, iteratedDeriv 2 φ z = D z + 2*C z)
    (hd : ∀ z ∈ Ioo 0 t, D z ∈ Icc dl du) (hm : ∀ z ∈ Ioo 0 t, C z ∈ Icc cl cu) :
    Encloses φ t R (dl+2*cl) (du+2*cu) := by
  apply segment_encloses ht hc hs
  intro z hz
  obtain ⟨h1, h2⟩ := hd z hz
  obtain ⟨h3, h4⟩ := hm z hz
  rw [splitH z hz]
  constructor <;> linarith

theorem exclusion_sound (ht : 0 < t) (h : Encloses φ t R l u) :
    (screen t R l u = some true → φ t < φ 0) ∧
    (screen t R l u = some false → φ 0 ≤ φ t) ∧
    ((screen t R l u).getD (decide (φ t < φ 0)) = true ↔ φ t < φ 0) := by
  obtain ⟨H, ⟨hl, hu⟩, he⟩ := h
  unfold screen
  split
  · next ha =>
      have hneg := mul_neg_of_pos_of_neg (half_pos ht)
        (sub_neg.mpr ((mul_le_mul_of_nonneg_left hu ht.le).trans_lt ha))
      have hh := sub_neg.mp (he.trans_lt hneg)
      simp [hh]
  · split
    · next hr =>
        have hpos := mul_nonneg (half_pos ht).le
          (sub_nonneg.mpr (hr.trans (mul_le_mul_of_nonneg_left hl ht.le)))
        have hh := sub_nonneg.mp (he.symm ▸ hpos : 0 ≤ φ t - φ 0)
        simp [hh, not_lt.mpr hh]
    · simp

def quad (R H z : ℝ) := -R*z + H*z^2/2

theorem quad_realizes (R H : ℝ) :
    ContDiff ℝ 2 (quad R H) ∧ HasDerivAt (quad R H) (-R) 0 ∧
      ∀ z, iteratedDeriv 2 (quad R H) z = H := by
  have hd (z : ℝ) : HasDerivAt (quad R H) (-R + H*z) z := by
    have h := hasDerivAt_id' z
    exact (((h.const_mul (-R)).add (((h.fun_pow 2).const_mul H).div_const 2))).congr_deriv
      (by norm_num; ring)
  refine ⟨by unfold quad; fun_prop, by simpa using hd 0, ?_⟩
  intro z
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (quad R H) = _ from
    funext (fun x => (hd x).deriv)]
  simp

theorem unresolved_sharp (ht : 0 < t) (h : screen t R l u = none) :
    Encloses (quad R l) t R l u ∧ Encloses (quad R u) t R l u ∧
    quad R l t < quad R l 0 ∧ quad R u 0 ≤ quad R u t := by
  have hlo : t*l < 2*R := by unfold screen at h; split_ifs at h; grind
  have hup : 2*R ≤ t*u := by unfold screen at h; split_ifs at h; grind
  have hlu := (lt_of_mul_lt_mul_left (hlo.trans_le hup) ht.le).le
  refine ⟨⟨l, ⟨le_rfl, hlu⟩, ?_⟩, ⟨u, ⟨hlu, le_rfl⟩, ?_⟩, ?_, ?_⟩
  · unfold quad; ring
  · unfold quad; ring
  · unfold quad; nlinarith [mul_lt_mul_of_pos_left hlo ht]
  · unfold quad; nlinarith [mul_le_mul_of_nonneg_left hup ht.le]

/- A concrete nonconstant path. D collects the two diagonal terms and C
   is the actual mixed derivative evaluated along the joint ray. -/
def ray (z : ℝ) := loss (7/2) z z
def diagSum (z : ℝ) := 10 - 36*z + 73*z^2
def mix (z : ℝ) := cross (7/2) z z

theorem ray_derivative (z : ℝ) : HasDerivAt ray (-12+56*z-48*z^2+64*z^3) z := by
  have h := hasDerivAt_id' z
  have hf := ((((h.const_sub 3).sub h).add ((h.fun_pow 2).div_const 2)).add
    ((h.const_mul (7/2)).mul h)).fun_pow 2
  exact hf.congr_deriv (by norm_num [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)

theorem ray_split (z : ℝ) :
    iteratedDeriv 2 ray z = diagSum z + 2*mix z ∧ mix z = 23-30*z+119*z^2/2 := by
  have h := hasDerivAt_id' z
  have hd := ((((h.const_mul 56).const_add (-12)).sub
    ((h.fun_pow 2).const_mul 48)).add ((h.fun_pow 3).const_mul 64))
  have hm : mix z = 23-30*z+119*z^2/2 := by unfold mix; rw [mixed_formula]; ring
  refine ⟨?_, hm⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv ray = _ from funext (fun x => (ray_derivative x).deriv), hm]
  exact hd.deriv.trans (by unfold diagSum; norm_num; ring)

theorem ray_intervals (ht : 0 < t) (ht1 : t ≤ 1) :
    Encloses ray t 12 43 153 ∧ (t ≤ 1/2 → Encloses ray t 12 43 57) := by
  have hc : ContDiffOn ℝ 2 ray (Icc 0 t) := by unfold ray loss; fun_prop
  have hs : HasDerivAt ray (-12) 0 := by simpa using ray_derivative 0
  have hd (z : ℝ) : 5 ≤ diagSum z := by
    unfold diagSum
    nlinarith [sq_nonneg (73*z-18)]
  have hm (z : ℝ) : 19 ≤ mix z := by
    rw [(ray_split z).2]
    nlinarith [sq_nonneg (119*z-30)]
  constructor
  · have h := mixed_encloses (dl := 5) (du := 47) (cl := 19) (cu := 53) ht hc hs
      (fun z _ => (ray_split z).1)
      (fun z hz => ⟨hd z, by unfold diagSum; nlinarith [hz.1, hz.2]⟩)
      (fun z hz => ⟨hm z, by rw [(ray_split z).2]; nlinarith [hz.1, hz.2]⟩)
    norm_num at h
    exact h
  · intro ht2
    have h := mixed_encloses (dl := 5) (du := 11) (cl := 19) (cu := 23) ht hc hs
      (fun z _ => (ray_split z).1)
      (fun z hz => ⟨hd z, by unfold diagSum; nlinarith [hz.1, hz.2]⟩)
      (fun z hz => ⟨hm z, by rw [(ray_split z).2]; nlinarith [hz.1, hz.2]⟩)
    norm_num at h
    exact h

theorem curvature_witness :
    (Encloses ray (1/4) 12 43 57 ∧ screen (1/4) 12 43 57 = some true ∧ ray (1/4) = 121/16) ∧
    (Encloses ray (1/2) 12 43 57 ∧ screen (1/2) 12 43 57 = none ∧ ray (1/2) = ray 0) ∧
    (Encloses ray (1/2) 12 48 49 ∧ screen (1/2) 12 48 49 = some false) ∧
    (Encloses ray 1 12 43 153 ∧ screen 1 12 43 153 = some false ∧ ray 1 = 25) ∧
    (screen 1 12 10 10 = some true ∧ ray 0 < ray 1) := by
  refine ⟨⟨(ray_intervals (by norm_num) (by norm_num)).2 (by norm_num), ?_⟩,
    ⟨(ray_intervals (by norm_num) (by norm_num)).2 (by norm_num), ?_⟩,
    ⟨⟨48, ?_, ?_⟩, ?_⟩, ⟨(ray_intervals (by norm_num) le_rfl).1, ?_⟩, ?_⟩ <;>
    norm_num [screen, ray, loss, Set.mem_Icc]

theorem clear_pair_bound (ht : 0 < t) (ht1 : t ≤ 1) :
    Encloses (fun z => loss 0 z z) t 12 5 14 ∧ screen t 12 5 14 = some true := by
  have hd (z : ℝ) : HasDerivAt (fun x => loss 0 x x) (-12+14*z-6*z^2+z^3) z := by
    have h := hasDerivAt_id' z
    have hf := (((h.const_sub 3).sub h).add ((h.fun_pow 2).div_const 2)).fun_pow 2
    simp only [loss, zero_mul, add_zero]
    exact hf.congr_deriv (by norm_num [Pi.add_apply, Pi.sub_apply]; ring)
  refine ⟨segment_encloses ht (by unfold loss; fun_prop) (by simpa using hd 0) ?_, ?_⟩
  · intro z hz
    have h := hasDerivAt_id' z
    have h2 := ((((h.const_mul 14).const_add (-12)).sub
      ((h.fun_pow 2).const_mul 6)).add (h.fun_pow 3))
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun x => loss 0 x x) = _ from funext (fun x => (hd x).deriv)]
    have he : deriv (fun x : ℝ => -12+14*x-6*x^2+x^3) z = 14-12*z+3*z^2 :=
      h2.deriv.trans (by norm_num; ring)
    rw [he]
    constructor <;> nlinarith [hz.1, hz.2]
  · simp [screen, show t*14 < 2*12 by linarith]

end JubileeV5.M38
end

#print axioms JubileeV5.M38.run_mem
#print axioms JubileeV5.M38.leaf_count
#print axioms JubileeV5.M38.deterministic_ceiling
#print axioms JubileeV5.M38.total_success_le
#print axioms JubileeV5.M38.randomized_ceiling
#print axioms JubileeV5.M38.compile_spec
#print axioms JubileeV5.M38.unique_winning_suffix
#print axioms JubileeV5.M38.fair_attainment
#print axioms JubileeV5.M38.exact_frontier
#print axioms JubileeV5.M38.graph_witness
#print axioms JubileeV5.M38.cut_spec
#print axioms JubileeV5.M38.reached_path_ceiling
#print axioms JubileeV5.M38.axes_constant
#print axioms JubileeV5.M38.derivative_b
#print axioms JubileeV5.M38.mixed_formula
#print axioms JubileeV5.M38.arbitrary_hidden_curvature
#print axioms JubileeV5.M38.pair_realization
#print axioms JubileeV5.M38.no_singleton_decoder
#print axioms JubileeV5.M38.bank_restriction
#print axioms JubileeV5.M38.real_ray_sign
#print axioms JubileeV5.M38.segment_encloses
#print axioms JubileeV5.M38.mixed_encloses
#print axioms JubileeV5.M38.exclusion_sound
#print axioms JubileeV5.M38.quad_realizes
#print axioms JubileeV5.M38.unresolved_sharp
#print axioms JubileeV5.M38.ray_derivative
#print axioms JubileeV5.M38.ray_split
#print axioms JubileeV5.M38.ray_intervals
#print axioms JubileeV5.M38.curvature_witness
#print axioms JubileeV5.M38.clear_pair_bound
