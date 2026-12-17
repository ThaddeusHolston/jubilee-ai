import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# V7-M06 · Transfer and the scope of a Stage-8A receipt

A score sees a single frozen port. Binary ties go to positive. The robustness
theorems give strict signed margin, so their conclusion is tie-independent.
The full-state comparator has unrestricted real coefficients and bias.
-/
set_option autoImplicit false
namespace V7M06

noncomputable section
variable {X : Type*} [PseudoMetricSpace X]

def signed (y : Bool) (s : ℝ) : ℝ := if y then s else -s

def label (s : ℝ) := decide (0 ≤ s)

def Lip (K : ℝ) (f : X → ℝ) : Prop :=
  ∀ x z, |f x - f z| ≤ K * dist x z

theorem signed_label {y : Bool} {s : ℝ} (h : 0 < signed y s) : label s = y := by
  cases y
  · have hs : s < 0 := by simpa [signed] using h
    simp [label, not_le.mpr hs]
  · have hs : 0 < s := by simpa [signed] using h
    simp [label, hs.le]

/-- Separate the port displacement from any additional score error. -/
theorem transferred_margin_lower {K μ e : ℝ} {f : X → ℝ} {x z : X} {y : Bool} {s : ℝ}
    (hf : Lip K f) (hm : μ ≤ signed y (f x)) (he : |f z - s| ≤ e) :
    μ - K * dist x z - e ≤ signed y s := by
  obtain ⟨l, r⟩ := abs_le.mp (hf x z)
  obtain ⟨a, b⟩ := abs_le.mp he
  cases y <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;> linarith

theorem score_error_label_preserved {K μ e : ℝ} {f : X → ℝ} {x z : X} {y : Bool} {s : ℝ}
    (hf : Lip K f) (hm : μ ≤ signed y (f x)) (he : |f z - s| ≤ e)
    (budget : K * dist x z + e < μ) : 0 < signed y s ∧ label s = y := by
  have bound := transferred_margin_lower hf hm he
  have pos : 0 < signed y s := by linarith
  exact ⟨pos, signed_label pos⟩

theorem margin_lipschitz_label_preserved {K μ : ℝ} {f : X → ℝ} {x z : X} {y : Bool}
    (hK : 0 < K) (hf : Lip K f) (hm : μ ≤ signed y (f x))
    (hz : dist x z < μ / K) :
    0 < signed y (f z) ∧ label (f z) = y ∧ label (f z) = label (f x) := by
  have h : K * dist x z < μ := by simpa [mul_comm] using (lt_div_iff₀ hK).mp hz
  have pos := lt_of_le_of_lt (mul_nonneg hK.le dist_nonneg) h
  obtain ⟨p, q⟩ := score_error_label_preserved hf hm
    (show |f z - f z| ≤ 0 by simp) (by simpa using h)
  exact ⟨p, q, q.trans (signed_label (pos.trans_le hm)).symm⟩

theorem ramp_lipschitz (a K : ℝ) (hk : 0 ≤ K) : Lip K (fun t : ℝ => a + K*t) := by
  intro x z
  rw [Real.dist_eq, show a + K*x - (a + K*z) = K*(x-z) by ring, abs_mul, abs_of_nonneg hk]

/-- Exact minimax budget on a closed ball. The adverse line and additive error
both point toward a tie on a negative sample. This also covers K = 0. -/
theorem worst_case_budget_iff (μ K r e : ℝ) (hk : 0 ≤ K) (hr : 0 ≤ r) (he : 0 ≤ e) :
    (∀ (f : ℝ → ℝ) (y : Bool) (z s : ℝ), Lip K f → μ ≤ signed y (f 0) →
      dist (0 : ℝ) z ≤ r → |f z - s| ≤ e → label s = y) ↔ K*r + e < μ := by
  constructor
  · intro h
    have bad := h (fun t => -μ + K*t) false r (-μ + K*r + e)
      (ramp_lipschitz _ _ hk) (by simp [signed]) (by simp [Real.dist_eq, abs_of_nonneg hr])
      (by simp [abs_of_nonneg he])
    simp [label] at bad
    linarith
  · intro budget f y z s hf hm hz hs
    exact (score_error_label_preserved hf hm hs
      (lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hz hk) _) budget)).2

theorem boundary_tie_countermodel :
    let f : ℝ → ℝ := fun t => -1 + 2*t
    Lip 2 f ∧ signed false (f 0) = 1 ∧ dist (0 : ℝ) (1/2) = 1/2 ∧
      label (f 0) = false ∧ label (f (1/2)) = true := by
  refine ⟨ramp_lipschitz _ _ (by norm_num), ?_⟩
  norm_num [signed, label, Real.dist_eq]

theorem nonlinear_transfer_witness :
    let f : ℝ → ℝ := fun t => 2*|t| - 1
    Lip 2 f ∧ signed false (f 0) = 1 ∧ signed true (f (-1)) = 1 ∧
      label (f (1/4)) = false ∧ label (f (-3/4)) = true := by
  constructor
  · intro x z
    rw [Real.dist_eq, show 2*|x| - 1 - (2*|z| - 1) = 2*(|x|-|z|) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le x z) (by norm_num)
  · norm_num [signed, label]

/-! ## Full hidden state. Interpolate differences on their linear span, then
extend the functional. No numerical rank oracle or trainability assumption. -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

theorem independent_linear_interpolation {v : ι → E} (hv : LinearIndependent ℝ v)
    (t : ι → ℝ) : ∃ w : E →ₗ[ℝ] ℝ, ∀ i, w (v i) = t i := by
  obtain ⟨w, hw⟩ := ((Finsupp.linearCombination ℝ t).comp hv.repr).exists_extend
  refine ⟨w, fun i => ?_⟩
  let z : Submodule.span ℝ (Set.range v) := ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  change (w.comp (Submodule.span ℝ (Set.range v)).subtype) z = t i
  rw [hw, LinearMap.comp_apply, hv.repr_eq_single i z rfl,
    Finsupp.linearCombination_single, one_smul]

theorem affine_interpolation {p : ι → E} (hp : AffineIndependent ℝ p) (t : ι → ℝ) :
    ∃ (w : E →ₗ[ℝ] ℝ) (b : ℝ), ∀ i, w (p i) + b = t i := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, 0, fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨a⟩ := h
    have hv := (affineIndependent_iff_linearIndependent_vsub ℝ p a).mp hp
    obtain ⟨w, hw⟩ := independent_linear_interpolation hv (fun i => t i.val - t a)
    refine ⟨w, t a - w (p a), fun i => ?_⟩
    by_cases hi : i = a
    · subst i
      ring
    · have eq : w (p i - p a) = t i - t a := hw ⟨i, hi⟩
      rw [map_sub] at eq
      linarith

def Shattered (p : ι → E) : Prop :=
  ∀ y : ι → Bool, ∃ (w : E →ₗ[ℝ] ℝ) (b : ℝ), ∀ i, 0 < signed (y i) (w (p i) + b)

theorem unit_margin_reader {p : ι → E} (hp : AffineIndependent ℝ p) (y : ι → Bool) :
    ∃ (w : E →ₗ[ℝ] ℝ) (b : ℝ), ∀ i, signed (y i) (w (p i) + b) = 1 := by
  obtain ⟨w, b, h⟩ := affine_interpolation hp (fun i => if y i then 1 else -1)
  refine ⟨w, b, fun i => ?_⟩
  rw [h]
  cases y i <;> simp [signed]

/-- Conversely, sign a nonzero affine dependence by its coefficients. A strict
reader would make a zero weighted sum strictly positive. -/
theorem shattering_iff_independent (p : ι → E) : Shattered p ↔ AffineIndependent ℝ p := by
  constructor
  · intro hs s a ha hsum i hi
    rw [Finset.weightedVSub_eq_linear_combination s ha] at hsum
    obtain ⟨w, b, hw⟩ := hs (fun j => decide (0 < a j))
    have zero : ∑ j ∈ s, a j * (w (p j) + b) = 0 := by
      have e := congrArg w hsum
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at e
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, e, ha, zero_mul, add_zero]
    have pos (j : ι) (h : a j ≠ 0) : 0 < a j * (w (p j) + b) := by
      have hj := hw j
      rcases lt_or_gt_of_ne h with l | r
      · simp [signed, not_lt.mpr l.le] at hj
        exact mul_pos_of_neg_of_neg l (by linarith)
      · simp [signed, r] at hj
        exact mul_pos r hj
    by_contra hn
    have strict : 0 < ∑ j ∈ s, a j * (w (p j) + b) := by
      apply Finset.sum_pos' _ ⟨i, hi, pos i hn⟩
      intro j _
      by_cases h : a j = 0
      · simp [h]
      · exact (pos j h).le
    exact (ne_of_gt strict) zero
  · intro hp y
    obtain ⟨w, b, hw⟩ := unit_margin_reader hp y
    exact ⟨w, b, fun i => by rw [hw]; exact zero_lt_one⟩

abbrev State (d : ℕ) := Fin d → ℝ

/-- All subfamilies of size at most d+1 are affinely independent. -/
def GeneralPosition {n d : ℕ} (p : Fin n → State d) : Prop :=
  ∀ m, m ≤ d + 1 → ∀ e : Fin m ↪ Fin n, AffineIndependent ℝ (p ∘ e)

theorem full_state_shattering_obstruction {n d : ℕ} {p : Fin n → State d}
    (size : n ≤ d + 1) (gp : GeneralPosition p) (y : Fin n → Bool) :
    ∃ (w : State d →ₗ[ℝ] ℝ) (b : ℝ), ∀ i,
      signed (y i) (w (p i) + b) = 1 ∧ label (w (p i) + b) = y i := by
  have hp : AffineIndependent ℝ p := gp n size (Function.Embedding.refl _)
  obtain ⟨w, b, hw⟩ := unit_margin_reader hp y
  exact ⟨w, b, fun i => ⟨hw i, signed_label (by rw [hw]; exact zero_lt_one)⟩⟩

theorem qwen_3585_obstruction {n : ℕ} {p : Fin n → State 3584}
    (size : n ≤ 3585) (gp : GeneralPosition p) (y : Fin n → Bool) :
    ∃ (w : State 3584 →ₗ[ℝ] ℝ) (b : ℝ), ∀ i, label (w (p i) + b) = y i := by
  obtain ⟨w, b, hw⟩ := full_state_shattering_obstruction size gp y
  exact ⟨w, b, fun i => (hw i).2⟩

theorem shattering_upper {n d : ℕ} {p : Fin n → State d} (hs : Shattered p) :
    n ≤ d + 1 := by
  have h := ((shattering_iff_independent p).mp hs).card_le_finrank_succ
  have e := (vectorSpan ℝ (Set.range p)).finrank_le
  simpa [State, Module.finrank_pi] using h.trans (Nat.add_le_add_right e 1)

/-- Matching upper and lower for the family of unrestricted affine readers. -/
theorem shattering_capacity_exact (d : ℕ) :
    (∀ n (p : Fin n → State d), Shattered p → n ≤ d + 1) ∧
    ∃ p : Fin (d+1) → State d, Shattered p := by
  have h : Fintype.card (Fin (d+1)) = Module.finrank ℝ (State d) + 1 := by
    simp [State]
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin (d+1)) ℝ (State d)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional h
  exact ⟨fun _ _ hs => shattering_upper hs, b, (shattering_iff_independent _).mpr b.ind⟩

/-- Distinct points can be collinear. A count alone cannot replace general position. -/
theorem collinear_countermodel :
    ∀ (w : State 2 →ₗ[ℝ] ℝ) (b : ℝ) (v : State 2),
      ¬ (label (w 0 + b) = false ∧ label (w v + b) = true ∧ label (w (v+v) + b) = false) := by
  intro w b v
  simp only [map_zero, zero_add, map_add, label, decide_eq_false_iff_not, decide_eq_true_eq]
  rintro ⟨h, k, l⟩
  linarith
end

/-! ## Matched alternating panel

Each ordered pair contributes at most one hit plus one upward crossing.
This is a transcript bound. A universal cap on a nonlinear class also
requires a proof that all its members obey the crossing budget.
-/

abbrev Bin := Fin 100
abbrev PairID := Fin 50
def leftBin (i : PairID) : Bin := ⟨2*i.val, by omega⟩
def rightBin (i : PairID) : Bin := ⟨2*i.val+1, by omega⟩

def hits (p : Bin → Bool) : ℕ :=
  ∑ i : PairID, ((!(p (leftBin i))).toNat + (p (rightBin i)).toNat)

def rises (p : Bin → Bool) : Finset PairID :=
  Finset.univ.filter fun i => p (leftBin i) = false ∧ p (rightBin i) = true

theorem paired_upper (p : Bin → Bool) : hits p ≤ 50 + (rises p).card := by
  unfold hits rises
  rw [Finset.card_filter]
  conv_rhs =>
    lhs
    rw [show (50 : ℕ) = ∑ _ : PairID, (1 : ℕ) by simp [PairID]]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases p (leftBin i) <;> cases p (rightBin i) <;> decide

theorem prediction_ceiling (p : Bin → Bool) : hits p ≤ 100 := by
  have h : (rises p).card ≤ 50 := Finset.card_le_univ _
  have := paired_upper p
  omega

theorem ordered_affine_ceiling (x : Bin → ℝ) (hx : StrictMono x) (a b : ℝ) :
    hits (fun i => label (a*x i+b)) ≤ 51 := by
  let p := fun i => label (a*x i+b)
  have unique : (rises p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have noTwo (i j : PairID) (hi : i ∈ rises p) (hj : j ∈ rises p) (lt : i < j) :
        False := by
      simp only [rises, Finset.mem_filter, p, label, decide_eq_false_iff_not,
        decide_eq_true_eq, not_le] at hi hj
      have u := hx (show leftBin i < rightBin i by
        change 2*i.val < 2*i.val+1; omega)
      have hij : i.val < j.val := lt
      have v := hx (show rightBin i < leftBin j by
        change 2*i.val+1 < 2*j.val; omega)
      rcases le_total 0 a with h | h
      · linarith [mul_le_mul_of_nonneg_left v.le h, hi.2.2, hj.2.1]
      · linarith [mul_le_mul_of_nonpos_left u.le h, hi.2.1, hi.2.2]
    intro i hi j hj
    exact le_antisymm (le_of_not_gt (noTwo j i hj hi)) (le_of_not_gt (noTwo i j hi hj))
  exact (paired_upper p).trans (Nat.add_le_add_left unique 50)

def scale : ℤ := 4096
def center (i : Bin) : ℤ := scale * i.val
def signBit (s : ℤ) := decide (0 ≤ s)

/-- Hinge sums with a common pre-block input. Odd knots bend downward first. -/
def teeth (x step : ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => teeth x step j + (if j % 2 = 0 then -2 else 2) *
      max (x - step * (j+1 : ℕ)) 0

def fold9 (step x : ℤ) := x + teeth x step 9
def deepQ (x : ℤ) := 2 * fold9 scale (fold9 (10*scale) x) - scale
def shallowQ (x : ℤ) := 2 * (x + teeth x scale 18) - scale
def affineQ (x : ℤ) := 2*x - scale

set_option maxRecDepth 4096 in
theorem fold_panel_witness :
    hits (signBit ∘ deepQ ∘ center) = 100 ∧
    hits (signBit ∘ shallowQ ∘ center) = 60 ∧
    (rises (signBit ∘ shallowQ ∘ center)).card = 10 ∧
    hits (signBit ∘ affineQ ∘ center) = 51 := by
  decide +kernel

theorem paired_capacity_exact :
    (∀ p, (rises p).card ≤ 10 → hits p ≤ 60) ∧
    ∃ p, (rises p).card = 10 ∧ hits p = 60 := by
  refine ⟨fun p h => (paired_upper p).trans (Nat.add_le_add_left h 50), _,
    fold_panel_witness.2.2.1, fold_panel_witness.2.1⟩

theorem ordered_affine_exact :
    (∀ (x : Bin → ℝ), StrictMono x → ∀ a b : ℝ, hits (fun i => label (a*x i+b)) ≤ 51) ∧
    ∃ (x : Bin → ℝ) (a b : ℝ), StrictMono x ∧ hits (fun i => label (a*x i+b)) = 51 := by
  refine ⟨ordered_affine_ceiling, fun i => (center i : ℝ), 2, -(scale : ℝ), ?_, ?_⟩
  · intro i j h
    have hij : i.val < j.val := h
    simp only [center, scale]
    exact_mod_cast (show (4096 : ℤ) * i.val < 4096 * j.val by omega)
  · have eq : (fun i => label (2*(center i : ℝ) + -(scale : ℝ))) =
        signBit ∘ affineQ ∘ center := by
      funext i
      simp only [Function.comp_apply, label, signBit, affineQ, ← sub_eq_add_neg]
      apply decide_eq_decide.mpr
      exact_mod_cast Iff.rfl
    rw [eq]
    exact fold_panel_witness.2.2.2

/-! ## Canonical survivor evidence at a fixed port and epoch

The hot path masks cached slots. Cold rebuilds from the surviving keys.
Each slot includes the immutable payload and its response. Any fixed encoder
of the keyed view can include the joined output and context as well.
-/
abbrev Bytes := List UInt8
abbrev View := ℕ → Option Bytes

def build (slot : ℕ → Bytes) (order : List ℕ) : View :=
  fun i => if i ∈ order then some (slot i) else none
def mask (cache : View) (cut : ℕ → Bool) : View :=
  fun i => if cut i then none else cache i
def delSHA (digest : Bytes → Bytes) (u v : Bytes) : ℕ :=
  if digest u = digest v then 0 else 1

theorem factorial_invariance (slot : ℕ → Bytes) {a b : List ℕ} (h : a.Perm b) :
    build slot a = build slot b := by
  funext i
  simp only [build, h.mem_iff]

theorem hot_eq_cold (slot : ℕ → Bytes) (cut : ℕ → Bool)
    {a b : List ℕ} (h : a.Perm b) :
    mask (build slot a) cut = build slot (b.filter fun i => !(cut i)) := by
  funext i
  cases hc : cut i <;> simp [mask, build, hc, h.mem_iff]

theorem bytes_and_digest_invariance (slot : ℕ → Bytes) (cut : ℕ → Bool)
    (encode : View → Bytes) (digest : Bytes → Bytes) {a b : List ℕ} (h : a.Perm b) :
    let hot := encode (mask (build slot a) cut)
    let cold := encode (build slot (b.filter fun i => !(cut i)))
    hot = cold ∧ delSHA digest hot cold = 0 := by
  simp [hot_eq_cold slot cut h, delSHA]

/-! ## Stage-8A. The plan is fixed outside the receipt. Each slot is one
distinct held-out prompt. A missing, vetoed or rejected cell fails coverage.
The replay table compares bytes, before applying any digest. -/

inductive Status where
  | scored | missing | veto | rejected
  deriving DecidableEq

structure Row where
  status : Status
  prompt : ℕ
  port : ℤ
  deep : ℤ
  shallow : ℤ

structure Plan (n : ℕ) where
  prompt : Fin n × Bin → ℕ
  train : Finset ℕ
  project : ℕ → ℤ
  deep : ℤ → ℤ
  shallow : ℤ → ℤ
  keys : List ℕ

structure Receipt (n : ℕ) where
  row : Fin n → Bin → Row
  denominator : ℕ
  hot : List ℕ → (ℕ → Bool) → Bytes
  cold : (ℕ → Bool) → Bytes

variable {n : ℕ}

def expected (p : Plan n) (s : Fin n) (i : Bin) : Row :=
  let id := p.prompt (s,i)
  let x := p.project id
  ⟨.scored, id, x, p.deep x, p.shallow x⟩

def InBin (x : ℤ) (i : Bin) := |x - center i| ≤ 1024

theorem chart_order (x : Bin → ℤ) (h : ∀ i, InBin (x i) i) : StrictMono x := by
  intro i j hij
  have lt : i.val < j.val := hij
  have u := abs_le.mp (h i)
  have v := abs_le.mp (h j)
  unfold center scale at u v
  omega

def count (r : Receipt n) (read : Row → ℤ) (s : Fin n) :=
  hits fun i => signBit (read (r.row s i))

def truth (i : Bin) := decide (i.val % 2 = 1)

theorem alternating_perfect : hits truth = 100 := by decide +kernel

/-- One Q12 tick is the unit of both coordinates and scores here. The
certificate needs no hit counts, only the center margins and error budgets. -/
theorem certified_stratum_perfect (r : Receipt n) (s : Fin n)
    {K μ e : ℝ} {f : ℝ → ℝ} (hk : 0 ≤ K) (hf : Lip K f)
    (hm : ∀ i, μ ≤ signed (truth i) (f (center i)))
    (bins : ∀ i, InBin (r.row s i).port i)
    (err : ∀ i, |f (r.row s i).port - (r.row s i).deep| ≤ e)
    (budget : K*1024 + e < μ) : count r Row.deep s = 100 := by
  have bits : (fun i => signBit (r.row s i).deep) = truth := by
    funext i
    have hd : dist (center i : ℝ) ((r.row s i).port : ℝ) ≤ 1024 := by
      rw [dist_comm, Real.dist_eq]
      have h := bins i
      unfold InBin at h
      exact_mod_cast h
    have h := score_error_label_preserved hf (hm i) (err i)
      (lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hd hk) _) budget)
    simpa [label, signBit] using h.2
  unfold count
  rw [bits, alternating_perfect]


/-! ## Exact Q12 transfer for the two concrete readers

For x ≥ z the difference of a single hinge is between zero and x-z.
It decreases as the threshold moves right. Retaining the next difference
in the induction invariant avoids multiplying a bound by the hinge count.
-/
def increment (x z step : ℤ) (j : ℕ) : ℤ :=
  max (x - step * (j+1 : ℕ)) 0 - max (z - step * (j+1 : ℕ)) 0

theorem increment_bounds {x z t : ℤ} (hz : z ≤ x) (ht : 0 ≤ t) (j : ℕ) :
    0 ≤ increment x z t j ∧ increment x z t j ≤ x-z ∧
    increment x z t (j+1) ≤ increment x z t j := by
  unfold increment
  have h : t * ((j+1 : ℕ) : ℤ) ≤ t * ((j+1+1 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (by omega) ht
  omega

theorem alternating_increment_bounds {x z t : ℤ} (hz : z ≤ x) (ht : 0 ≤ t) (j : ℕ) :
    let d := teeth x t j - teeth z t j
    (j % 2 = 0 → -2*(x-z) + 2*increment x z t j ≤ d ∧ d ≤ 0) ∧
    (j % 2 = 1 → -2*(x-z) ≤ d ∧ d ≤ -2*increment x z t j) := by
  induction j with
  | zero =>
    have h := increment_bounds hz ht 0
    simp only [teeth]
    omega
  | succ j ih =>
    have h := increment_bounds hz ht j
    have eq : teeth x t (j+1) - teeth z t (j+1) =
        teeth x t j - teeth z t j + (if j%2 = 0 then -2 else 2) * increment x z t j := by
      rw [teeth, teeth, increment, mul_sub]
      omega
    dsimp only at ih ⊢
    rw [eq]
    split <;> omega

theorem block_nonexpansive {t : ℤ} (ht : 0 ≤ t) (j : ℕ) (x z : ℤ) :
    |(x + teeth x t j) - (z + teeth z t j)| ≤ |x-z| := by
  have ordered (a b : ℤ) (h : b ≤ a) :
      |(a + teeth a t j) - (b + teeth b t j)| ≤ |a-b| := by
    have hi := alternating_increment_bounds h ht j
    have hn := (increment_bounds h ht j).1
    dsimp only at hi
    rw [abs_le, abs_of_nonneg (sub_nonneg.mpr h)]
    omega
  rcases le_total z x with h | h
  · exact ordered x z h
  · rw [abs_sub_comm, abs_sub_comm x z]
    exact ordered z x h

theorem fold_readers_lipschitz (x z : ℤ) :
    |deepQ x - deepQ z| ≤ 2*|x-z| ∧ |shallowQ x - shallowQ z| ≤ 2*|x-z| := by
  have a : |fold9 (10*scale) x - fold9 (10*scale) z| ≤ |x-z| :=
    block_nonexpansive (by decide) 9 x z
  have b : |fold9 scale (fold9 (10*scale) x) - fold9 scale (fold9 (10*scale) z)| ≤ |x-z| :=
    (block_nonexpansive (by decide) 9 _ _).trans a
  have c := block_nonexpansive (t := scale) (by decide) 18 x z
  unfold deepQ shallowQ
  rw [abs_le] at b c
  simp only [abs_le]
  omega

set_option maxRecDepth 4096 in
theorem center_margins : ∀ i : Bin,
    |deepQ (center i)| = scale ∧ scale ≤ |shallowQ (center i)| := by decide +kernel

theorem in_bin_stability {x : ℤ} {i : Bin} (h : InBin x i) :
    signBit (deepQ x) = signBit (deepQ (center i)) ∧
    signBit (shallowQ x) = signBit (shallowQ (center i)) ∧
    2048 ≤ |deepQ x| ∧ 2048 ≤ |shallowQ x| := by
  have m := center_margins i
  have l := fold_readers_lipschitz x (center i)
  unfold scale at m
  unfold InBin at h
  simp only [signBit, decide_eq_decide]
  simp only [abs_eq_max_neg] at m l h ⊢
  omega

/-- No reported hit counts are required for the concrete profile. -/
theorem fold_profile_exact (r : Receipt n) (s : Fin n)
    (hb : ∀ i, InBin (r.row s i).port i)
    (hd : ∀ i, (r.row s i).deep = deepQ (r.row s i).port)
    (hs : ∀ i, (r.row s i).shallow = shallowQ (r.row s i).port) :
    count r Row.deep s = 100 ∧ count r Row.shallow s = 60 := by
  have d : (fun i => signBit (r.row s i).deep) = signBit ∘ deepQ ∘ center := by
    funext i
    rw [hd]
    exact (in_bin_stability (hb i)).1
  have b : (fun i => signBit (r.row s i).shallow) = signBit ∘ shallowQ ∘ center := by
    funext i
    rw [hs]
    exact (in_bin_stability (hb i)).2.1
  unfold count
  rw [d, b]
  exact ⟨fold_panel_witness.1, fold_panel_witness.2.1⟩

def total (r : Receipt n) (read : Row → ℤ) := ∑ s, count r read s

def Matches (p : Plan n) (r : Receipt n) : Prop :=
  ∀ order, order.Perm p.keys → ∀ cut, r.hot order cut = r.cold cut

structure Accepted (p : Plan n) (r : Receipt n) : Prop where
  nonempty : 0 < n
  unique : Function.Injective p.prompt
  heldOut : ∀ a, p.prompt a ∉ p.train
  keysUnique : p.keys.Nodup
  complete : ∀ s i, r.row s i = expected p s i
  bins : ∀ s i, InBin (r.row s i).port i
  size : r.denominator = n * 100
  deepBar : ∀ s, 95 ≤ count r Row.deep s
  shallowBar : ∀ s, count r Row.shallow s ≤ 60
  replay : Matches p r

theorem distinct_held_out {p : Plan n} {r : Receipt n} (h : Accepted p r) :
    Function.Injective (fun a : Fin n × Bin => (r.row a.1 a.2).prompt) ∧
    ∀ s i, (r.row s i).prompt ∉ p.train ∧ (r.row s i).status = .scored := by
  constructor
  · intro a b e
    simp only [h.complete, expected, Prod.mk.eta] at e
    exact h.unique e
  · intro s i
    rw [h.complete]
    exact ⟨h.heldOut (s,i), rfl⟩

theorem replay_order_and_deletion {p : Plan n} {r : Receipt n} (h : Matches p r)
    (digest : Bytes → Bytes) {a b : List ℕ} (ha : a.Perm p.keys) (hb : b.Perm p.keys)
    (cut : ℕ → Bool) :
    r.hot a cut = r.hot b cut ∧ r.hot a cut = r.cold cut ∧
    delSHA digest (r.hot a cut) (r.cold cut) = 0 := by
  rw [h a ha cut, h b hb cut]
  simp [delSHA]

/-- Both absolute rate inequalities and the paired gap use exact integer
cross-products against the same denominator. No rounding or truncating subtraction. -/
def Gap (d s size : ℕ) : Prop :=
  95*size ≤ 100*d ∧ 100*s ≤ 60*size ∧ 100*s + 35*size ≤ 100*d

theorem pool_strata (d s : Fin n → ℕ) (hd : ∀ i, 95 ≤ d i) (hs : ∀ i, s i ≤ 60) :
    Gap (∑ i, d i) (∑ i, s i) (n * 100) := by
  have lo : n*95 ≤ ∑ i, d i := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i))
  have hi : ∑ i, s i ≤ n*60 := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i))
  unfold Gap
  omega

theorem accepted_receipt_implies_stratified_gap {p : Plan n} {r : Receipt n}
    (h : Accepted p r) (digest : Bytes → Bytes) :
    0 < r.denominator ∧ r.denominator = n * 100 ∧
    (∀ s, StrictMono (fun i => (r.row s i).port) ∧
      Gap (count r Row.deep s) (count r Row.shallow s) 100) ∧
    Gap (total r Row.deep) (total r Row.shallow) r.denominator ∧
    (∀ order, order.Perm p.keys → ∀ cut, r.hot order cut = r.cold cut ∧
      delSHA digest (r.hot order cut) (r.cold cut) = 0) := by
  refine ⟨by rw [h.size]; exact Nat.mul_pos h.nonempty (by decide), h.size, ?_, ?_, ?_⟩
  · intro s
    refine ⟨chart_order _ (h.bins s), ?_⟩
    have := h.deepBar s
    have := h.shallowBar s
    unfold Gap
    omega
  · rw [h.size]
    exact pool_strata _ _ h.deepBar h.shallowBar
  · intro order ho cut
    exact (replay_order_and_deletion h.replay digest ho ho cut).2

theorem duplicate_prompt_rejected {p : Plan n} {r : Receipt n} {a b : Fin n × Bin}
    (ne : a ≠ b) (same : (r.row a.1 a.2).prompt = (r.row b.1 b.2).prompt) :
    ¬ Accepted p r := by
  intro h
  have inj := (distinct_held_out h).1
  exact ne (inj same)

theorem incomplete_cell_rejected {p : Plan n} {r : Receipt n} {s : Fin n} {i : Bin}
    (bad : (r.row s i).status ≠ .scored) : ¬ Accepted p r := by
  intro h
  exact bad ((distinct_held_out h).2 s i).2

theorem pooled_only_countermodel :
    Gap (100+90) (50+70) 200 ∧ ¬ Gap 90 70 100 ∧
    40 + 35 ≤ 75 ∧ ¬ Gap 75 40 100 ∧ Gap 95 60 100 ∧ 60 + 36 > 95 := by
  unfold Gap
  decide

/-- A reference implementation with independent cold evaluation of survivors. -/
def reference (p : Plan n) (slot : ℕ → Bytes) (encode : View → Bytes) : Receipt n :=
  ⟨expected p, n*100, fun a cut => encode (mask (build slot a) cut),
    fun cut => encode (build slot (p.keys.filter fun i => !(cut i)))⟩

theorem reference_replay (p : Plan n) (slot : ℕ → Bytes) (encode : View → Bytes) :
    Matches p (reference p slot encode) := by
  intro order h cut
  exact congrArg encode (hot_eq_cold slot cut h)

/-- Two strata with 200 distinct prompts, held apart from training ID 200. -/
def demo : Plan 2 where
  prompt a := a.1.val * 100 + a.2.val
  train := {200}
  project j := scale * (j % 100 : ℕ)
  deep := deepQ
  shallow := shallowQ
  keys := [2,5]

def demoReceipt := reference demo (fun k => [k.toUInt8])
  (fun v => (v 2).getD [] ++ (v 5).getD [])

theorem demo_row (s : Fin 2) (i : Bin) :
    demoReceipt.row s i =
      ⟨.scored, s.val*100 + i.val, center i, deepQ (center i), shallowQ (center i)⟩ := by
  have e : (s.val*100 + i.val) % 100 = i.val := by omega
  simp only [demoReceipt, reference, expected, demo, e, center]

theorem accepted_panel_witness :
    Accepted demo demoReceipt ∧ total demoReceipt Row.deep = 200 ∧
      total demoReceipt Row.shallow = 120 ∧
      demoReceipt.hot [5,2] (fun _ => false) = [2,5] ∧
      demoReceipt.hot [5,2] (fun k => k == 2) = [5] := by
  have d (s : Fin 2) : count demoReceipt Row.deep s = 100 := by
    simp only [count, demo_row]
    exact fold_panel_witness.1
  have b (s : Fin 2) : count demoReceipt Row.shallow s = 60 := by
    simp only [count, demo_row]
    exact fold_panel_witness.2.1
  refine ⟨⟨by decide, ?_, ?_, by decide, fun _ _ => rfl, ?_, rfl,
    fun s => by rw [d]; decide, fun s => (b s).le, reference_replay _ _ _⟩,
    by simp [total, d], by simp [total, b], by decide, by decide⟩
  · rintro ⟨s,i⟩ ⟨t,j⟩ eq
    change s.val*100+i.val = t.val*100+j.val at eq
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · rintro ⟨s,i⟩
    simp [demo]
    omega
  · intro s i
    rw [demo_row]
    simp [InBin]

def reused : Receipt 2 :=
  { demoReceipt with row := fun _ i => demoReceipt.row 0 i }

/-- Perfect per-stratum scores still cannot rescue duplicated observations. -/
theorem duplicated_panel_countermodel :
    (∀ s, count reused Row.deep s = 100 ∧ count reused Row.shallow s = 60) ∧
    ¬ Accepted demo reused := by
  constructor
  · intro s
    simp only [count, reused, demo_row]
    exact ⟨fold_panel_witness.1, fold_panel_witness.2.1⟩
  · exact duplicate_prompt_rejected (a := (0,0)) (b := (1,0)) (by decide) rfl

end V7M06

#print axioms V7M06.signed_label
#print axioms V7M06.transferred_margin_lower
#print axioms V7M06.score_error_label_preserved
#print axioms V7M06.margin_lipschitz_label_preserved
#print axioms V7M06.ramp_lipschitz
#print axioms V7M06.worst_case_budget_iff
#print axioms V7M06.boundary_tie_countermodel
#print axioms V7M06.nonlinear_transfer_witness
#print axioms V7M06.independent_linear_interpolation
#print axioms V7M06.affine_interpolation
#print axioms V7M06.unit_margin_reader
#print axioms V7M06.shattering_iff_independent
#print axioms V7M06.full_state_shattering_obstruction
#print axioms V7M06.qwen_3585_obstruction
#print axioms V7M06.shattering_upper
#print axioms V7M06.shattering_capacity_exact
#print axioms V7M06.collinear_countermodel
#print axioms V7M06.paired_upper
#print axioms V7M06.prediction_ceiling
#print axioms V7M06.ordered_affine_ceiling
#print axioms V7M06.fold_panel_witness
#print axioms V7M06.paired_capacity_exact
#print axioms V7M06.ordered_affine_exact
#print axioms V7M06.factorial_invariance
#print axioms V7M06.hot_eq_cold
#print axioms V7M06.bytes_and_digest_invariance
#print axioms V7M06.chart_order
#print axioms V7M06.alternating_perfect
#print axioms V7M06.certified_stratum_perfect
#print axioms V7M06.increment_bounds
#print axioms V7M06.alternating_increment_bounds
#print axioms V7M06.block_nonexpansive
#print axioms V7M06.fold_readers_lipschitz
#print axioms V7M06.center_margins
#print axioms V7M06.in_bin_stability
#print axioms V7M06.fold_profile_exact
#print axioms V7M06.distinct_held_out
#print axioms V7M06.replay_order_and_deletion
#print axioms V7M06.pool_strata
#print axioms V7M06.accepted_receipt_implies_stratified_gap
#print axioms V7M06.duplicate_prompt_rejected
#print axioms V7M06.incomplete_cell_rejected
#print axioms V7M06.pooled_only_countermodel
#print axioms V7M06.reference_replay
#print axioms V7M06.demo_row
#print axioms V7M06.accepted_panel_witness
#print axioms V7M06.duplicated_panel_countermodel
