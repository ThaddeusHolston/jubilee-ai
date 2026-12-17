import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
noncomputable section
namespace Jubilee.Problem4

open Finset Real

/- [PROVED] Conditional probabilities are obtained from the FULL softmax. -/
theorem sum_over {I : Type*} (s : Finset I) (f : I → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, sum_mul]

section Support
variable {V : Type*} [Fintype V]

def mass (s : Finset V) (z : V → ℝ) := ∑ i ∈ s, exp (z i)
def prob (z : V → ℝ) (i : V) := exp (z i) / mass univ z
def cond (s : Finset V) (z : V → ℝ) (i : V) :=
  prob z i / ∑ j ∈ s, prob z j

omit [Fintype V] in
theorem mass_pos (s : Finset V) (hs : s.Nonempty) (z : V → ℝ) : 0 < mass s z :=
  sum_pos (fun i _ => exp_pos (z i)) hs

theorem cond_cancel (o : Finset V) (ho : o.Nonempty) (z : V → ℝ) (i : V) :
    cond o z i = exp (z i) / mass o z := by
  have hu : (univ : Finset V).Nonempty := ho.mono (subset_univ o)
  have hp := (mass_pos univ hu z).ne'
  unfold cond prob
  rw [← sum_over]
  change _ / (_ / mass univ z) = _
  rw [div_div_div_cancel_right₀ hp]
  rfl

theorem lemmaCPP_off_support_conditional_exact_invariance
    (o : Finset V) (ho : o.Nonempty) (z d : V → ℝ)
    (hs : ∀ j ∈ o, d j = 0) (i : V) (hi : i ∈ o) :
    cond o (z + d) i = cond o z i := by
  have hm : mass o (z + d) = mass o z :=
    sum_congr rfl fun j hj => by simp [hs j hj]
  rw [cond_cancel o ho, cond_cancel o ho, hm, Pi.add_apply, hs i hi, add_zero]

theorem off_support_tv_kl_zero (o : Finset V) (ho : o.Nonempty) (z d : V → ℝ)
    (hs : ∀ j ∈ o, d j = 0) :
    (∑ i ∈ o, |cond o (z+d) i - cond o z i|) / 2 = 0 ∧
    (∑ i ∈ o, cond o z i * (log (cond o z i) - log (cond o (z+d) i))) = 0 := by
  have h := lemmaCPP_off_support_conditional_exact_invariance o ho z d hs
  constructor
  · rw [sum_eq_zero (fun i hi => by rw [h i hi, sub_self, abs_zero]), zero_div]
  · exact sum_eq_zero fun i hi => by rw [h i hi, sub_self, mul_zero]

theorem off_target_ce_identity (z d : V → ℝ) (i : V) (h : d i = 0) :
    -log (prob (z+d) i) + log (prob z i) =
    log (mass univ (z+d)) - log (mass univ z) := by
  have hu : (univ : Finset V).Nonempty := ⟨i, mem_univ _⟩
  unfold prob
  rw [log_div (exp_pos _).ne' (mass_pos univ hu _).ne',
      log_div (exp_pos _).ne' (mass_pos univ hu _).ne', Pi.add_apply, h, add_zero]
  ring

variable [DecidableEq V]

def lock (s : Finset V) (z d : V → ℝ) (i : V) : ℝ :=
  if i ∈ s then (z+d) i + log (mass s z / mass s (z+d)) else z i

theorem lock_partition (s : Finset V) (hs : s.Nonempty) (z d : V → ℝ) :
    mass univ (lock s z d) = mass univ z := by
  have h1 : mass s (lock s z d) = mass s z := by
    calc
      _ = ∑ i ∈ s, exp ((z+d) i) * (mass s z / mass s (z+d)) := by
        refine sum_congr rfl fun i hi => ?_
        rw [lock, ite_eq_left hi, exp_add, exp_log (div_pos (mass_pos s hs _) (mass_pos s hs _))]
      _ = _ := by
        rw [← sum_mul]
        exact mul_div_cancel₀ _ (mass_pos s hs (z+d)).ne'
  have h2 : mass sᶜ (lock s z d) = mass sᶜ z :=
    sum_congr rfl fun i hi => by rw [lock, ite_eq_right (mem_compl.mp hi)]
  unfold mass at *
  rw [← sum_add_sum_compl s, h1, h2, sum_add_sum_compl]

theorem lock_outside_exact (s : Finset V) (hs : s.Nonempty) (z d : V → ℝ)
    (i : V) (hi : i ∉ s) : prob (lock s z d) i = prob z i := by
  unfold prob
  rw [lock_partition s hs, lock, ite_eq_right hi]

omit [Fintype V] in
theorem lock_preserves_task_gap (s : Finset V) (z d : V → ℝ)
    (i j : V) (hi : i ∈ s) (hj : j ∈ s) :
    lock s z d i - lock s z d j = (z+d) i - (z+d) j := by
  rw [lock, lock, ite_eq_left hi, ite_eq_left hj]
  ring

theorem margin_flip_25_witness :
    ∃ (s : Finset (Fin 4)) (z d : Fin 4 → ℝ),
      z 0 - z 1 = 25 ∧ lock s z d 1 - lock s z d 0 = 25 ∧
      (∀ i ∉ s, prob (lock s z d) i = prob z i) ∧
      cond sᶜ (z+d) 2 = cond sᶜ z 2 ∧ cond sᶜ (z+d) 3 = cond sᶜ z 3 := by
  let s : Finset (Fin 4) := {0,1}
  let z : Fin 4 → ℝ := fun i => if i = 0 then 25 else 0
  let d : Fin 4 → ℝ := fun i => if i = 1 then 50 else 0
  have hs : s.Nonempty := ⟨0, by decide +revert⟩
  have ho : sᶜ.Nonempty := ⟨2, by decide +revert⟩
  have hd : ∀ j ∈ sᶜ, d j = 0 := by
    intro j hj
    have h : j ≠ 1 := by intro he; subst j; simp [s] at hj
    simp [d,h]
  have hc := lemmaCPP_off_support_conditional_exact_invariance sᶜ ho z d hd
  refine ⟨s,z,d,?_,?_,lock_outside_exact s hs z d,hc 2 ?_,hc 3 ?_⟩
  · norm_num [z]
  · rw [lock_preserves_task_gap s z d 1 0 (by simp [s]) (by simp [s])]
    norm_num [z,d]
  · simp [s]
  · simp [s]
end Support


/- [PROVED] One block. The stored state is additive, the readout is not. -/
section Bank
variable {I : Type*} [Fintype I]

def energy (z : I → ℤ) : ℕ := ∑ i, (z i).natAbs ^ 2
abbrev State (I : Type*) := (I → ℤ) × ℤ
def contribution (z : I → ℤ) : State I := (z, (energy z : ℤ))
def bank (xs : List (I → ℤ)) : State I := (xs.map contribution).sum

theorem bank_perm {xs ys : List (I → ℤ)} (h : xs.Perm ys) :
    bank xs = bank ys := (h.map contribution).sum_eq

theorem hot_eq_cold {xs keep drop : List (I → ℤ)} (h : xs.Perm (keep ++ drop)) :
    bank xs - bank drop = bank keep := by
  rw [bank_perm h]
  simp [bank]

def step (q B N : ℕ) : ℕ :=
  if N = 0 then q else min q (Nat.sqrt (B * q ^ 2 / N))

theorem step_iff (q B N m : ℕ) :
    m ≤ step q B N ↔ m ≤ q ∧ m^2 * N ≤ B * q^2 := by
  by_cases h : N = 0
  · simp [step,h]
  · rw [step, ite_eq_right h, le_min_iff, Nat.le_sqrt, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h),
        sq m]

theorem step_optimal (q B N m : ℕ) (hq : m ≤ q) (he : m^2 * N ≤ B * q^2) :
    q - step q B N ≤ q - m :=
  Nat.sub_le_sub_left ((step_iff q B N m).mpr ⟨hq,he⟩) _

def budget (c : ℕ) (s : State I) := min s.2.toNat c
def psi (q c : ℕ) (s : State I) (i : I) : ℤ :=
  (step q (budget c s) (energy s.1) : ℤ) * s.1 i

theorem psi_perm (q c : ℕ) {xs ys : List (I → ℤ)} (h : xs.Perm ys) :
    psi q c (bank xs) = psi q c (bank ys) := by rw [bank_perm h]

theorem psi_hot_eq_cold (q c : ℕ) {xs keep drop : List (I → ℤ)}
    (h : xs.Perm (keep ++ drop)) :
    psi q c (bank xs - bank drop) = psi q c (bank keep) := by rw [hot_eq_cold h]

theorem psi_energy (q c : ℕ) (s : State I) :
    energy (psi q c s) ≤ budget c s * q^2 := by
  let a := step q (budget c s) (energy s.1)
  have he : energy (psi q c s) = a ^ 2 * energy s.1 := by
    unfold energy
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [psi, Int.natAbs_mul, mul_pow, a]
  rw [he]
  exact ((step_iff _ _ _ a).mp le_rfl).2

def readout (q c L : ℕ) (s : State I) (i : I) : ℝ :=
  (psi q c s i : ℝ) / (q * (L : ℝ))

theorem psi_readout_energy (q c L : ℕ) (hq : 0 < q) (hL : 0 < L) (s : State I) :
    (∑ i, readout q c L s i ^ 2) ≤ (budget c s : ℝ) / (L : ℝ)^2 := by
  have hi (z : ℤ) : (z : ℝ)^2 = ((z.natAbs ^ 2 : ℕ) : ℝ) := by
    simp
  have hm : (∑ i, (psi q c s i : ℝ)^2) = (energy (psi q c s) : ℝ) := by
    unfold energy
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ => hi _
  simp only [readout, div_pow]
  rw [← sum_over, hm, mul_pow]
  have hb : (energy (psi q c s) : ℝ) ≤ (budget c s : ℝ) * (q : ℝ)^2 := by
    exact_mod_cast psi_energy q c s
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (L : ℝ))]

/-- [PROVED] Squared induced two-norm bound for a matrix block, for every input. -/
theorem psi_p4_spectral {J : Type*} [Fintype J]
    (q c L : ℕ) (hq : 0 < q) (hL : 0 < L) (s : State (I × J))
    (τ : ℝ) (hcap : (c : ℝ) / (L : ℝ)^2 ≤ τ^2) (x : J → ℝ) :
    (∑ i : I, (∑ j, readout q c L s (i,j) * x j)^2) ≤ τ^2 * ∑ j, x j ^ 2 := by
  have he := psi_readout_energy q c L hq hL s
  rw [Fintype.sum_prod_type] at he
  have hbc : (budget c s : ℝ) ≤ c := by exact_mod_cast (min_le_right s.2.toNat c)
  calc
    _ ≤ ∑ i : I, (∑ j, readout q c L s (i,j) ^ 2) * ∑ j, x j ^ 2 :=
      sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (fun j => readout q c L s (i,j)) x
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun j _ => sq_nonneg _)
      exact he.trans ((div_le_div_of_nonneg_right hbc (sq_nonneg _)).trans hcap)

theorem aligned_improvement :
    step 16 2 4 = 11 ∧ 8 < step 16 2 4 ∧ 12^2 * 4 > 2 * 16^2 := by
  have hl : 11 ≤ step 16 2 4 := (step_iff _ _ _ _).mpr (by decide)
  have hu : ¬ 12 ≤ step 16 2 4 := by rw [step_iff]; decide
  omega

theorem no_universal_fidelity :
    ¬ ∃ a : ℝ, (∀ b ∈ Set.Icc (0 : ℝ) 1, (a-1)^2 ≤ (b-1)^2) ∧
      (∀ b ∈ Set.Icc (0 : ℝ) 1, a^2 ≤ b^2) := by
  rintro ⟨a,hf,hg⟩
  have h₁ := hf 1 ⟨by norm_num,le_rfl⟩
  have h₀ := hg 0 ⟨le_rfl,by norm_num⟩
  nlinarith [sq_nonneg (a-1/2)]
end Bank


/- [PROVED] Finite-vocabulary cross-entropy, including the first-order term. -/
section Loss
theorem line_upper (f g h : ℝ → ℝ) (B : ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hb : ∀ t, h t ≤ B) :
    f 1 - f 0 ≤ g 0 + B / 2 := by
  have aux : Antitone (fun t => g t - B*t) := by
    refine antitone_of_hasDerivAt_nonpos (f' := fun t => h t - B) ?_ ?_
    · intro t
      have hd := (hg t).sub ((hasDerivAt_id' t).const_mul B)
      rw [mul_one] at hd
      exact hd
    · exact fun t => sub_nonpos.mpr (hb t)
  let F (t : ℝ) := f t - g 0 * t - (B/2) * t^2
  let G (t : ℝ) := g t - g 0 - B*t
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    have hu := ((hf t).sub ((hasDerivAt_id' t).const_mul (g 0))).sub
      (((hasDerivAt_id' t).pow 2).const_mul (B/2))
    unfold F G
    convert hu using 1
    norm_num
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
    (fun t _ => hd t)
  have hx := aux ht.1.le
  simp only [F,G,sub_zero,div_one,zero_pow (by decide : 2 ≠ 0),one_pow,mul_zero,mul_one] at he
  dsimp at hx
  linarith

variable {V : Type*} [Fintype V]
def mg (z e : V → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i, exp (z i + t * e i) * e i ^ k
def ce (z e : V → ℝ) (y : V) (t : ℝ) : ℝ :=
  log (mg z e 0 t) - (z y + t * e y)
def slopeCE (z e : V → ℝ) (y : V) (t : ℝ) : ℝ :=
  mg z e 1 t / mg z e 0 t - e y
def curvature (z e : V → ℝ) (t : ℝ) : ℝ :=
  mg z e 2 t / mg z e 0 t - (mg z e 1 t / mg z e 0 t)^2

theorem mg_deriv (z e : V → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (mg z e k) (mg z e (k+1) t) t := by
  refine HasDerivAt.fun_sum (A := fun i u => exp (z i + u * e i) * e i ^ k)
    (A' := fun i => exp (z i + t * e i) * e i ^ (k+1)) ?_
  intro i _
  have hd := ((((hasDerivAt_id' t).mul_const (e i)).const_add (z i)).exp).mul_const (e i ^ k)
  convert hd using 1
  ring

theorem mg_pos (z e : V → ℝ) (y : V) (t : ℝ) : 0 < mg z e 0 t := by
  simp only [mg,pow_zero,mul_one]
  exact sum_pos (fun i _ => exp_pos _) ⟨y, mem_univ _⟩

theorem ce_deriv (z e : V → ℝ) (y : V) (t : ℝ) :
    HasDerivAt (ce z e y) (slopeCE z e y t) t := by
  have hd := ((mg_deriv z e 0 t).log (mg_pos z e y t).ne').sub
    (((hasDerivAt_id' t).mul_const (e y)).const_add (z y))
  rw [one_mul] at hd
  exact hd

theorem slopeCE_deriv (z e : V → ℝ) (y : V) (t : ℝ) :
    HasDerivAt (slopeCE z e y) (curvature z e t) t := by
  have hp := (mg_pos z e y t).ne'
  have hd := ((mg_deriv z e 1 t).div (mg_deriv z e 0 t) hp).sub_const (e y)
  unfold slopeCE curvature
  convert hd using 1
  field_simp

theorem variance_bound (z e : V → ℝ) (y : V) (t c R : ℝ)
    (h : ∀ i, (e i - c)^2 ≤ R) : curvature z e t ≤ R := by
  have ha : mg z e 2 t ≤ (2*c) * mg z e 1 t + (R-c^2) * mg z e 0 t := by
    unfold mg
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hi := mul_le_mul_of_nonneg_left (h i) (exp_pos (z i + t * e i)).le
    rw [pow_one,pow_zero]
    linarith
  have hp := mg_pos z e y t
  have hb : mg z e 2 t / mg z e 0 t ≤ 2*c*(mg z e 1 t / mg z e 0 t) + (R-c^2) := by
    rw [div_le_iff₀ hp, add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne']
    exact ha
  unfold curvature
  nlinarith only [hb, sq_nonneg (mg z e 1 t / mg z e 0 t - c)]

theorem ce_quadratic (z e : V → ℝ) (y : V) (c R : ℝ)
    (h : ∀ i, (e i - c)^2 ≤ R) :
    ce z e y 1 - ce z e y 0 ≤ slopeCE z e y 0 + R / 2 :=
  line_upper _ _ _ R (ce_deriv z e y) (slopeCE_deriv z e y)
    (fun t => variance_bound z e y t c R h)


theorem midpoint_certificate (e : V → ℝ) (y : V) :
    ∃ c : ℝ, ∀ i, (e i - c)^2 ≤ (∑ j, e j ^ 2) / 2 := by
  classical
  have hu : (univ : Finset V).Nonempty := ⟨y,mem_univ y⟩
  obtain ⟨a,_,ha⟩ := exists_min_image univ e hu
  obtain ⟨b,_,hb⟩ := exists_max_image univ e hu
  refine ⟨(e a + e b)/2, fun i => ?_⟩
  have hi := ha i (mem_univ i)
  have hj := hb i (mem_univ i)
  have hz : 0 ≤ ∑ j, e j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  by_cases hab : a = b
  · subst b
    rw [le_antisymm hj hi]
    linarith
  have hs : e a ^ 2 + e b ^ 2 ≤ ∑ j, e j ^ 2 := by
    have hx := sum_le_sum_of_subset_of_nonneg (f := fun j => e j ^ 2)
      (subset_univ ({a,b} : Finset V)) (fun _ _ _ => sq_nonneg _)
    simpa [hab] using hx
  nlinarith only [hs, sq_nonneg (e a + e b), mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj)]

theorem ce_l2_envelope (z e : V → ℝ) (y : V) :
    ce z e y 1 - ce z e y 0 ≤ slopeCE z e y 0 + (∑ i, e i ^ 2) / 4 := by
  obtain ⟨c,h⟩ := midpoint_certificate e y
  linarith only [ce_quadratic z e y c _ h]

def packetBytes (k : ℕ) : ℕ :=
  1024 + 2*(1024+4) + 7*(1792+4) + 25*(258+4) + 25*(263+4) + k*(263+4+4)

theorem packet_limit (k : ℕ) (hk : k ≤ 14) : packetBytes k ≤ 32671 ∧ packetBytes k < 32*1024 := by
  unfold packetBytes
  omega

variable {D A : Type*} [Fintype D] [Fintype A]
def dotR (v x : D → ℝ) := ∑ i, v i * x i
def errorVec (δ : V → D → ℝ) (x : D → ℝ) (i : V) := dotR (δ i) x
def quad (M : D → D → ℝ) (v : D → ℝ) := ∑ i, ∑ j, v i * M i j * v j

/-- [PROVED] The fixed metric must dominate validation second moments.
The average first variation must be nonpositive for the pure quadratic bound. -/
theorem own_route_quadratic_32KiB
    (s : Finset V) (hk : s.card ≤ 14) (M : D → D → ℝ) (δ : V → D → ℝ)
    (hs : ∀ i ∉ s, δ i = 0)
    (z : A → V → ℝ) (x : A → D → ℝ) (y : A → V) (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a)
    (hdom : ∀ v, (∑ a, w a * dotR v (x a) ^ 2) ≤ quad M v)
    (hgrad : (∑ a, w a * slopeCE (z a) (errorVec δ (x a)) (y a) 0) ≤ 0) :
    packetBytes s.card < 32*1024 ∧
      (∑ a, w a * (ce (z a) (errorVec δ (x a)) (y a) 1 -
        ce (z a) (errorVec δ (x a)) (y a) 0)) ≤ (∑ i ∈ s, quad M (δ i)) / 4 := by
  refine ⟨(packet_limit _ hk).2, ?_⟩
  have hsub : (∑ i ∈ s, quad M (δ i)) = ∑ i, quad M (δ i) := by
    refine sum_subset (subset_univ s) (fun i _ hi => ?_)
    simp [hs i hi, quad]
  rw [hsub]
  have hb := sum_le_sum (s := univ) (fun a _ =>
    mul_le_mul_of_nonneg_left (ce_l2_envelope (z a) (errorVec δ (x a)) (y a)) (hw a))
  simp only [mul_add, ← mul_div_assoc, mul_sum, sum_add_distrib, ← sum_over] at hb
  have hi : (∑ a, ∑ i, w a * errorVec δ (x a) i ^ 2) ≤ ∑ i, quad M (δ i) := by
    rw [sum_comm]
    exact sum_le_sum fun i _ => hdom (δ i)
  linarith only [hb,hi,hgrad]

theorem positive_gradient_obstruction :
    ¬ ∀ ε : ℝ, 0 < ε → ε + ε^2/2 ≤ ε^2/2 := by
  intro h
  have := h 1 zero_lt_one
  norm_num at this
end Loss
end Jubilee.Problem4

-- [PROVED] Kernel dependency audit
#print axioms Jubilee.Problem4.sum_over
#print axioms Jubilee.Problem4.mass_pos
#print axioms Jubilee.Problem4.cond_cancel
#print axioms Jubilee.Problem4.lemmaCPP_off_support_conditional_exact_invariance
#print axioms Jubilee.Problem4.off_support_tv_kl_zero
#print axioms Jubilee.Problem4.off_target_ce_identity
#print axioms Jubilee.Problem4.lock_partition
#print axioms Jubilee.Problem4.lock_outside_exact
#print axioms Jubilee.Problem4.lock_preserves_task_gap
#print axioms Jubilee.Problem4.margin_flip_25_witness
#print axioms Jubilee.Problem4.bank_perm
#print axioms Jubilee.Problem4.hot_eq_cold
#print axioms Jubilee.Problem4.step_iff
#print axioms Jubilee.Problem4.step_optimal
#print axioms Jubilee.Problem4.psi_perm
#print axioms Jubilee.Problem4.psi_hot_eq_cold
#print axioms Jubilee.Problem4.psi_energy
#print axioms Jubilee.Problem4.psi_readout_energy
#print axioms Jubilee.Problem4.psi_p4_spectral
#print axioms Jubilee.Problem4.aligned_improvement
#print axioms Jubilee.Problem4.no_universal_fidelity
#print axioms Jubilee.Problem4.line_upper
#print axioms Jubilee.Problem4.mg_deriv
#print axioms Jubilee.Problem4.mg_pos
#print axioms Jubilee.Problem4.ce_deriv
#print axioms Jubilee.Problem4.slopeCE_deriv
#print axioms Jubilee.Problem4.variance_bound
#print axioms Jubilee.Problem4.ce_quadratic
#print axioms Jubilee.Problem4.midpoint_certificate
#print axioms Jubilee.Problem4.ce_l2_envelope
#print axioms Jubilee.Problem4.packet_limit
#print axioms Jubilee.Problem4.own_route_quadratic_32KiB
#print axioms Jubilee.Problem4.positive_gradient_obstruction
