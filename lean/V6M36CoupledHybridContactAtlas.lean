import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
M36. A finite atlas of held, coupled second-order charts with simultaneous
Newton impacts. Units are consistent, time is real and local to each arc.
Normals point outwards. The contact solve uses the incoming mass. Changing
the metric is a separate, explicitly metered operation at the same instant.
-/
set_option autoImplicit false
namespace JubileeV6.M36
open Set
noncomputable section

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Rows (m n : ℕ) := Fin m → V n
variable {n m : ℕ}

def pair (x y : V n) : ℝ := ∑ i, x i * y i
def quad (p r c t : ℝ) := p + r*t + c*t^2
def vertex (r c : ℝ) := -r / (2*c)
def tests (p r c b T : ℝ) : Prop :=
  p ≤ b ∧ quad p r c T ≤ b ∧
    (c < 0 → vertex r c ∈ Icc 0 T → quad p r c (vertex r c) ≤ b)

/-- No time discretization. The third test is essential even for grazing contact. -/
theorem quadratic_iff {p r c b T : ℝ} (hT : 0 ≤ T) :
    tests p r c b T ↔ ∀ t ∈ Icc 0 T, quad p r c t ≤ b := by
  constructor
  · rintro ⟨h0, h1, hv⟩ t ⟨ht, he⟩
    rcases lt_or_ge c 0 with hc | hc
    · have eq : 2*c*vertex r c = -r := by
        unfold vertex
        exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hc.ne)
      have diff (s : ℝ) : quad p r c t - quad p r c s =
          c * ((t - vertex r c)^2 - (s - vertex r c)^2) := by
        unfold quad
        linear_combination (t-s) * eq
      by_cases left : vertex r c < 0
      · have d := mul_nonpos_of_nonpos_of_nonneg hc.le
          (show 0 ≤ (t - vertex r c)^2 - (0 - vertex r c)^2 by
            nlinarith [mul_nonpos_of_nonneg_of_nonpos ht left.le])
        have e := diff 0
        rw [show quad p r c 0 = p by simp [quad]] at e
        linarith
      by_cases right : T < vertex r c
      · have d := mul_nonpos_of_nonpos_of_nonneg hc.le
          (show 0 ≤ (t - vertex r c)^2 - (T - vertex r c)^2 by
            nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr right.le)])
        linarith [diff T]
      have d := mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg (t - vertex r c))
      have e := diff (vertex r c)
      rw [sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero] at e
      linarith [hv hc ⟨le_of_not_gt left, le_of_not_gt right⟩]
    · rcases hT.eq_or_lt with hz | hp
      · have : t = 0 := by linarith
        simpa [this, quad] using h0
      apply le_of_mul_le_mul_left _ hp
      unfold quad at h1 ⊢
      linarith only [mul_le_mul_of_nonneg_left h1 ht,
        mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr he),
        mul_nonneg (mul_nonneg (mul_nonneg hc ht) hT) (sub_nonneg.mpr he)]
  · intro h
    exact ⟨by simpa [quad] using h 0 ⟨le_rfl,hT⟩, h T ⟨hT,le_rfl⟩,
      fun _ hi => h _ hi⟩

structure Chart (n m : ℕ) where
  F : Rows n n
  J : Rows m n
  b : V m

structure State (n m : ℕ) where
  C : Chart n m
  q : V n
  v : V n
  bank : ℝ
  spent : ℝ

def inside (C : Chart n m) (q : V n) := ∀ i, pair (C.J i) q ≤ C.b i
def pos (q v a : V n) (t : ℝ) : V n := fun j => quad (q j) (v j) (a j/2) t
def vel (v a : V n) (t : ℝ) : V n := fun j => v j + a j*t

theorem trajectory (q v a : V n) (j : Fin n) (t : ℝ) :
    HasDerivAt (fun s => pos q v a s j) (vel v a t j) t ∧
    HasDerivAt (fun s => vel v a s j) (a j) t := by
  constructor
  · unfold pos quad vel
    convert (((hasDerivAt_id' t).const_mul (v j)).const_add (q j)).add
      (((hasDerivAt_id' t).pow 2).const_mul (a j/2)) using 1
    ring
  · simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (a j)).const_add (v j))

theorem project (x q v a : V n) (t : ℝ) :
    pair x (pos q v a t) = quad (pair x q) (pair x v) (pair x a/2) t := by
  unfold pair quad
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold pos quad
  ring

def box (d w : V n) := ∀ j, |w j| ≤ d j
def support (x d : V n) := ∑ j, |x j| * d j
def corner (x d : V n) : V n := fun j => if x j < 0 then -d j else d j

theorem worst_face (x a d : V n) (hd : ∀ j, 0 ≤ d j) :
    box d (corner x d) ∧ pair x (a + corner x d) = pair x a + support x d ∧
    ∀ w, box d w → pair x (a+w) ≤ pair x a + support x d := by
  refine ⟨fun j => ?_, ?_, ?_⟩
  · simp [corner, abs_of_nonneg (hd j), apply_ite (abs : ℝ → ℝ)]
  · unfold pair support
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.add_apply, mul_add]
    rcases lt_or_ge (x j) 0 with h | h
    · simp [corner, h, abs_of_neg h]
    · simp [corner, not_lt.mpr h, abs_of_nonneg h]
  · intro w hw
    unfold pair support
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [Pi.add_apply, mul_add]
    apply add_le_add_right
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _))

def tube (s : State n m) (a d : V n) (T : ℝ) :=
  ∀ i, tests (pair (s.C.J i) s.q) (pair (s.C.J i) s.v)
    ((pair (s.C.J i) a + support (s.C.J i) d)/2) (s.C.b i) T

/-- All active faces share one nominal acceleration, with a single quantifier
    over realizable perturbations. The maximizing corner may differ by face. -/
theorem joint_tube_iff (s : State n m) (a d : V n) {T : ℝ}
    (hd : ∀ j, 0 ≤ d j) (hT : 0 ≤ T) :
    tube s a d T ↔ ∀ w, box d w → ∀ t ∈ Icc 0 T, inside s.C (pos s.q s.v (a+w) t) := by
  constructor
  · intro h w hw t ht i
    rw [project]
    apply le_trans _ ((quadratic_iff hT).mp (h i) t ht)
    unfold quad
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ((worst_face (s.C.J i) a d hd).2.2 w hw)
        (by norm_num)) (sq_nonneg t)) _
  · intro h i
    obtain ⟨hc, he, _⟩ := worst_face (s.C.J i) a d hd
    apply (quadratic_iff hT).mpr
    intro t ht
    have e := h _ hc t ht i
    rwa [project, he] at e

/- The factor F models the full mass FᵀF, including off-diagonal terms. -/
def mass (F : Rows n n) (v : V n) : V n := fun j => ∑ i, F i j * pair (F i) v
def K (F : Rows n n) (v : V n) := ∑ i, (pair (F i) v)^2 / 2

theorem pair_mass (F : Rows n n) (x y : V n) :
    pair x (mass F y) = ∑ i, pair (F i) x * pair (F i) y := by
  change (∑ j, x j * ∑ i, F i j * pair (F i) y) =
    ∑ i, (∑ j, F i j * x j) * pair (F i) y
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem project_velocity (x v a : V n) (t : ℝ) :
    pair x (vel v a t) = pair x v + pair x a*t := by
  unfold pair vel
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]

theorem kinetic_arc (F : Rows n n) (v a : V n) (t : ℝ) :
    K F (vel v a t) = quad (K F v) (pair v (mass F a)) (K F a) t := by
  rw [pair_mass]
  unfold K quad
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [project_velocity]
  ring

theorem funding_iff (F : Rows n n) (v a : V n) {T paid : ℝ} (ht : 0 ≤ T)
    (hp : 0 ≤ paid) :
    K F (vel v a T) ≤ K F v + paid ↔
      ∀ t ∈ Icc 0 T, K F (vel v a t) ≤ K F v + paid := by
  simp only [kinetic_arc]
  rw [← quadratic_iff ht]
  have hK : 0 ≤ K F a := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
  simp [tests, not_lt.mpr hK, hp]

def push (J : Rows m n) (l : V m) : V n := fun j => ∑ i, l i * J i j

structure Newton (s : State n m) (y : V n) (l e : V m) : Prop where
  momentum : mass s.C.F y = mass s.C.F s.v - push s.C.J l
  normal : ∀ i, 0 ≤ l i ∧ 0 ≤ e i ∧ e i ≤ 1 ∧
    (l i ≠ 0 → pair (s.C.J i) s.q = s.C.b i ∧ 0 ≤ pair (s.C.J i) s.v ∧
      pair (s.C.J i) y = -e i * pair (s.C.J i) s.v)
  touch : ∀ i, pair (s.C.J i) s.q = s.C.b i →
    pair (s.C.J i) y ≤ -e i * max 0 (pair (s.C.J i) s.v)

def loss (s : State n m) (l e : V m) :=
  ∑ i, l i * (1-e i) * pair (s.C.J i) s.v / 2

theorem impulse_work (J : Rows m n) (l : V m) (x : V n) :
    pair x (push J l) = ∑ i, l i * pair (J i) x := by
  unfold pair push
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pair_sum (a b c : V n) : pair a (b+c) = pair a b + pair a c := by
  simp [pair, mul_add, Finset.sum_add_distrib]

theorem pair_sub (a b c : V n) : pair a (b-c) = pair a b - pair a c := by
  simp [pair, mul_sub, Finset.sum_sub_distrib]

def definite (F : Rows n n) := ∀ x y, x ≠ y → 0 < pair (x-y) (mass F x - mass F y)

/-- Every positive impulse supports the common feasible velocity set. -/
theorem normal_work {s : State n m} {y z : V n} {l k e : V m}
    (a : Newton s y l e) (b : Newton s z k e) : 0 ≤ pair (y-z) (push s.C.J l) := by
  rw [impulse_work]
  apply Finset.sum_nonneg
  intro i _
  by_cases hz : l i = 0
  · simp [hz]
  obtain ⟨on,closing,eq⟩ := (a.normal i).2.2.2 hz
  have h := b.touch i on
  rw [max_eq_right closing] at h
  rw [pair_sub, eq]
  exact mul_nonneg (a.normal i).1 (sub_nonneg.mpr h)

/-- Redundant normals can have many impulse splits, but the outgoing
    velocity is unique for a positive definite incoming metric. -/
theorem unique_velocity {s : State n m} {y z : V n} {l k e : V m}
    (pd : definite s.C.F) (a : Newton s y l e) (b : Newton s z k e) : y = z := by
  by_contra h
  have p := pd y z h
  rw [a.momentum, b.momentum, sub_sub_sub_cancel_left, pair_sub] at p
  have neg : pair (z-y) (push s.C.J k) = -pair (y-z) (push s.C.J k) := by
    rw [← neg_sub y z]
    simp only [pair, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  linarith only [p,neg,normal_work a b,normal_work b a]

theorem newton_loss {s : State n m} {y : V n} {l e : V m} (h : Newton s y l e) :
    0 ≤ loss s l e ∧ K s.C.F y + loss s l e = K s.C.F s.v := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    obtain ⟨hl, _, he, hi⟩ := h.normal i
    by_cases hz : l i = 0
    · simp [hz]
    exact div_nonneg (mul_nonneg (mul_nonneg hl (sub_nonneg.mpr he)) (hi hz).2.1)
      (by norm_num)
  · have work : pair (s.v+y) (push s.C.J l) = 2 * loss s l e := by
      rw [impulse_work, loss, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hz : l i = 0
      · simp [hz]
      rw [pair_sum, ((h.normal i).2.2.2 hz).2.2]
      ring
    have delta : pair (s.v+y) (mass s.C.F s.v) - pair (s.v+y) (mass s.C.F y) =
        2 * (K s.C.F s.v - K s.C.F y) := by
      rw [pair_mass, pair_mass, K, K, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pair_sum]
      ring
    have bal : mass s.C.F s.v = mass s.C.F y + push s.C.J l := by
      rw [h.momentum, sub_add_cancel]
    rw [bal, pair_sum, work] at delta
    linarith

def shift (s : State n m) (D : Chart n m) (y : V n) := K D.F y - K s.C.F y

/-- Dissipation offsets a metric jump but cannot create a spendable credit. -/
theorem reset_debit_iff {s : State n m} {y : V n} {l e : V m}
    (h : Newton s y l e) (D : Chart n m) (fee : ℝ) :
    max 0 (shift s D y - loss s l e) ≤ fee ↔
      0 ≤ fee ∧ K D.F y + (s.bank-fee) ≤ K s.C.F s.v + s.bank := by
  rw [max_le_iff]
  unfold shift
  have he := (newton_loss h).2
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a, by linarith⟩

structure Leg (n m : ℕ) where
  cmd : V n
  cap : V n
  nominal : V n
  rad : V n
  err : V n
  lo : ℝ
  T : ℝ
  hi : ℝ
  due : ℝ
  impulse : V m
  rest : V m
  dst : Chart n m
  outV : V n
  fee : ℝ
  hold : ℝ

variable (s : State n m) (g : Leg n m)

def pre (t : ℝ) : State n m :=
  ⟨s.C, pos s.q s.v (g.nominal+g.err) t, vel s.v (g.nominal+g.err) t,
    s.bank-g.due, s.spent+g.due⟩

def post (t : ℝ) : State n m :=
  ⟨g.dst, pos (pre s g g.T).q g.outV 0 t, g.outV, (pre s g g.T).bank-g.fee,
    (pre s g g.T).spent+g.fee⟩

def finish := post s g g.hold

/-- Physical consistency, separate from the acceptance decision. -/
structure Physical : Prop where
  force : mass s.C.F g.nominal = g.cmd
  sat : box g.cap g.cmd
  error : box g.rad g.err
  bracket : 0 ≤ g.lo ∧ g.lo ≤ g.T ∧ g.T ≤ g.hi
  dwell : 0 < g.hold
  jump : Newton (pre s g g.T) g.outV g.impulse g.rest

def safe (x : State n m) := inside x.C x.q ∧ 0 ≤ x.bank
def energy (x : State n m) := K x.C.F x.v + x.bank

/-- A comparison with the last issue boundary. There are no deposits. -/
structure Bound (x z : State n m) : Prop where
  ok : safe z
  balance : z.bank ≤ x.bank
  spent : x.spent ≤ z.spent
  conserved : z.bank + z.spent = x.bank + x.spent
  storage : energy z ≤ energy x

structure Gate : Prop where
  faces : tube s g.nominal g.rad g.hi
  paid : 0 ≤ g.due
  power : K s.C.F (pre s g g.T).v ≤ K s.C.F s.v + g.due
  reset : max 0 (shift (pre s g g.T) g.dst g.outV -
    loss (pre s g g.T) g.impulse g.rest) ≤ g.fee
  budget : g.due + g.fee ≤ s.bank
  landing : inside g.dst (pre s g g.T).q
  release : inside g.dst (finish s g).q

def Contract :=
  (∀ w, box g.rad w → ∀ t ∈ Icc 0 g.hi, inside s.C (pos s.q s.v (g.nominal+w) t)) ∧
  (∀ t ∈ Icc 0 g.T, Bound s (pre s g t)) ∧
  (∀ t ∈ Icc 0 g.hold, Bound (pre s g g.T) (post s g t))

theorem coast_iff (D : Chart n m) (q v : V n) {H : ℝ} (hH : 0 ≤ H) :
    inside D q ∧ inside D (pos q v 0 H) ↔ ∀ t ∈ Icc 0 H, inside D (pos q v 0 t) := by
  have zero (x : V n) : pair x 0 = 0 := by simp [pair]
  constructor
  · rintro ⟨ha,hb⟩ t ht i
    rw [project, zero, zero_div]
    apply (quadratic_iff hH).mp _ t ht
    have h := hb i
    rw [project, zero, zero_div] at h
    exact ⟨ha i,h,fun hneg => (lt_irrefl _ hneg).elim⟩
  · intro h
    have e : pos q v 0 0 = q := by funext j; simp [pos, quad]
    exact ⟨e ▸ h 0 ⟨le_rfl,hH⟩, h H ⟨hH,le_rfl⟩⟩

theorem gate_iff (h : Physical s g) : Gate s g ↔ Contract s g := by
  have ht := h.bracket.1.trans h.bracket.2.1
  have hd (j : Fin n) := (abs_nonneg _).trans (h.error j)
  have tubeEq := joint_tube_iff s g.nominal g.rad hd (ht.trans h.bracket.2.2)
  have jumpEq := reset_debit_iff h.jump g.dst g.fee
  have coastEq := coast_iff g.dst (pre s g g.T).q g.outV h.dwell.le
  constructor
  · intro ok
    have faces := tubeEq.mp ok.faces
    obtain ⟨fee, cost⟩ := jumpEq.mp ok.reset
    have funded := (funding_iff s.C.F s.v (g.nominal+g.err) ht ok.paid).mp ok.power
    have land := coastEq.mp ⟨ok.landing,ok.release⟩
    refine ⟨faces,?_,?_⟩
    · intro t hb
      refine ⟨⟨faces _ h.error t ⟨hb.1,hb.2.trans h.bracket.2.2⟩,?_⟩,?_,?_,?_,?_⟩
      all_goals simp only [energy, pre]
      all_goals linarith only [ok.budget, ok.paid, fee, funded t hb]
    · intro t hb
      refine ⟨⟨land t hb,?_⟩,?_,?_,?_,cost⟩
      all_goals simp only [pre, post]
      all_goals linarith only [ok.budget,fee]
  · rintro ⟨faces,first,last⟩
    have a := first g.T ⟨ht,le_rfl⟩
    have b := last g.hold ⟨h.dwell.le,le_rfl⟩
    have land := coastEq.mpr fun t hb => (last t hb).ok.1
    refine ⟨tubeEq.mpr faces,?_,?_,jumpEq.mpr ⟨?_,b.storage⟩,?_,land.1,land.2⟩
    · have z := a.balance
      simp only [pre] at z
      linarith
    · have z := a.storage
      simp only [energy,pre] at z ⊢
      linarith
    · have z := b.balance
      simp only [post] at z
      linarith
    · have z := b.ok.2
      simp only [post,pre] at z
      linarith

theorem bound_trans {x y z : State n m} (a : Bound x y) (b : Bound y z) : Bound x z :=
  ⟨b.ok,b.balance.trans a.balance,a.spent.trans b.spent,
    b.conserved.trans a.conserved,b.storage.trans a.storage⟩

def Certified : State n m → List (Leg n m) → Prop
  | _, [] => True
  | x, k::ks => Physical x k ∧ Gate x k ∧ Certified (finish x k) ks

/-- Both one-sided limits at every impact and every real point of each arc. -/
def Visits (z : State n m) : State n m → List (Leg n m) → Prop
  | x, [] => z = x
  | x, k::ks => z = x ∨ (∃ t ∈ Icc 0 k.T, z = pre x k t) ∨
    (∃ t ∈ Icc 0 k.hold, z = post x k t) ∨ Visits z (finish x k) ks

theorem hybrid_chart_and_reset_invariant (ks : List (Leg n m)) (z : State n m)
    (start : safe s) (run : Certified s ks) (hz : Visits z s ks) : Bound s z := by
  induction ks generalizing s with
  | nil =>
    rw [Visits] at hz
    subst z
    exact ⟨start,le_rfl,le_rfl,rfl,le_rfl⟩
  | cons k ks ih =>
    rw [Certified] at run
    obtain ⟨ph,ok,tail⟩ := run
    obtain ⟨_,a,b⟩ := (gate_iff s k ph).mp ok
    have p := a k.T ⟨ph.bracket.1.trans ph.bracket.2.1,le_rfl⟩
    have q : Bound s (finish s k) := bound_trans p (b k.hold ⟨ph.dwell.le,le_rfl⟩)
    rw [Visits] at hz
    rcases hz with rfl | ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩ | more
    · exact ⟨start,le_rfl,le_rfl,rfl,le_rfl⟩
    · exact a t ht
    · exact bound_trans p (b t ht)
    · exact bound_trans q (ih _ q.ok tail more)

/-- Ordered accounting through this leg and *any* observation of its suffix.
    Within each open arc the ledger is constant. -/
theorem tank_monotone (ks : List (Leg n m)) (z : State n m)
    (run : Certified s (g::ks)) (hz : Visits z (finish s g) ks) (u v : ℝ) :
    z.bank ≤ (post s g v).bank ∧ (post s g v).bank ≤ (pre s g u).bank ∧
    (pre s g u).bank ≤ s.bank ∧ s.spent ≤ (pre s g u).spent ∧
    (pre s g u).spent ≤ (post s g v).spent ∧ (post s g v).spent ≤ z.spent := by
  rw [Certified] at run
  obtain ⟨ph,ok,tail⟩ := run
  obtain ⟨_,a,b⟩ := (gate_iff s g ph).mp ok
  have p := a g.T ⟨ph.bracket.1.trans ph.bracket.2.1,le_rfl⟩
  have q := b g.hold ⟨ph.dwell.le,le_rfl⟩
  have r := hybrid_chart_and_reset_invariant _ ks z q.ok tail hz
  exact ⟨r.balance,q.balance,p.balance,p.spent,q.spent,r.spent⟩

/-- At positive closing speed, every strict extension of the source arc
    crosses its face. Grazing is different. -/
theorem strict_crossing {p r c t H : ℝ} (speed : 0 < r+2*c*t) (later : t < H) :
    ∃ u ∈ Ioc t H, quad p r c t < quad p r c u := by
  let d := min (H-t) ((r+2*c*t) / (|c|+1))
  have den : 0 < |c|+1 := by linarith [abs_nonneg c]
  have hd : 0 < d := lt_min (sub_pos.mpr later) (div_pos speed den)
  have step : d ≤ H-t := min_le_left _ _
  have small : d*(|c|+1) ≤ r+2*c*t := (le_div_iff₀ den).mp (min_le_right _ _)
  have pos : 0 < r+2*c*t+c*d := by
    linarith [mul_le_mul_of_nonneg_right (neg_abs_le c) hd.le]
  refine ⟨t+d,⟨by linarith,by linarith⟩,?_⟩
  unfold quad
  linarith only [mul_pos hd pos]

theorem closing_at_hi (ph : Physical s g) (ok : Gate s g) (i : Fin m)
    (on : pair (s.C.J i) (pre s g g.T).q = s.C.b i)
    (speed : 0 < pair (s.C.J i) (pre s g g.T).v) : g.T = g.hi := by
  apply le_antisymm ph.bracket.2.2
  by_contra! later
  simp only [pre,project] at on
  simp only [pre,project_velocity] at speed
  obtain ⟨u,hu,higher⟩ := strict_crossing (p := pair (s.C.J i) s.q)
    (r := pair (s.C.J i) s.v) (c := pair (s.C.J i) (g.nominal+g.err)/2)
    (by linarith) later
  have ht := ph.bracket.1.trans ph.bracket.2.1
  have bound := ((gate_iff s g ph).mp ok).1 _ ph.error u ⟨ht.trans hu.1.le,hu.2⟩ i
  rw [project] at bound
  exact higher.not_ge (bound.trans_eq on.symm)

/- Additive proposal layer. Only future commands may change on excision.
   A survivor list contains each key once. No plant state is replayed. -/
def view {k : ℕ} (book : Fin k → V n) (keys : List (Fin k)) : V n :=
  (keys.map book).sum

theorem survivor_order {k : ℕ} (book : Fin k → V n) {xs ys : List (Fin k)}
    (p : xs.Perm ys) : view book xs = view book ys :=
  (p.map book).sum_eq

theorem hot_cold {k : ℕ} (book : Fin k → V n) {xs ys : List (Fin k)} (i : Fin k)
    (p : xs.Perm (i::ys)) : view book xs - book i = view book ys := by
  rw [survivor_order book p]
  simp [view]

theorem no_refund (r : ℝ) (hr : 0 < r) :
    ¬ Bound s {s with bank := s.bank+r} := by
  intro h
  have hle : s.bank + r ≤ s.bank := h.balance
  linarith

/- A coupled two-contact corner. M = [[1,1],[1,2]], effective normal
   inverse mass [[2,1],[1,1]]. Nonzero error saturates both supports. -/
def initial : State 2 2 :=
  ⟨⟨![![1,1],![0,1]], ![![1,0],![1,1]], ![11/2,4]⟩, ![0,0], ![5,-1], 8, 0⟩

def strike : Leg 2 2 :=
  ⟨![-2,-4], ![4,4], ![0,-2], ![1,1], ![1,1], 1/2, 1, 1, 2, ![3,3],
    ![1/2,1/2], ⟨![![2,2],![0,4]], ![![1,1],![0,1]], ![4,-1/2]⟩, ![-3,1], 6, 1⟩

theorem initial_safe : safe initial := by
  refine ⟨?_, by norm_num [initial]⟩
  intro i
  fin_cases i <;> norm_num [initial,pair,Fin.sum_univ_two]

set_option maxHeartbeats 1000000 in
theorem simultaneous_impact : Physical initial strike := by
  refine ⟨?_,?_,?_,by norm_num [strike],by norm_num [strike],⟨?_,?_,?_⟩⟩
  · funext j
    fin_cases j <;> norm_num [mass,initial,strike,pair,Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [strike]
  · intro j
    fin_cases j <;> norm_num [strike]
  · funext j
    fin_cases j <;> norm_num [mass,push,initial,strike,pre,vel,pair,Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [initial,strike,pre,pos,quad,vel,pair,Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [initial,strike,pre,pos,quad,vel,pair,Fin.sum_univ_two]

theorem corner_unique (y : V 2) (l : V 2)
    (h : Newton (pre initial strike 1) y l strike.rest) : y = ![-3,1] := by
  apply unique_velocity _ h simultaneous_impact.jump
  intro x z ne
  by_contra! le
  norm_num [initial,pre,mass,pair,Fin.sum_univ_two] at le
  have h1 : x 1 = z 1 := by
    nlinarith [sq_nonneg (x 0 - z 0 + (x 1 - z 1))]
  have h0 : x 0 = z 0 := by nlinarith [sq_nonneg (x 0 - z 0)]
  apply ne
  funext j
  fin_cases j
  · exact h0
  · exact h1

theorem missed_contact :
    let x := pre initial strike 1
    mass x.C.F x.v = mass x.C.F x.v - push x.C.J 0 ∧
    ¬ Newton x x.v 0 strike.rest := by
  intro x
  refine ⟨by funext j; simp [push],?_⟩
  intro h
  have z := h.touch 0
  norm_num [x,pre,initial,strike,pos,quad,vel,pair,Fin.sum_univ_two] at z

set_option maxHeartbeats 1000000 in
theorem simultaneous_gate : Gate initial strike := by
  refine ⟨?_,by norm_num [strike],?_,?_,by norm_num [initial,strike],?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [tests,quad,support,initial,strike,pair,Fin.sum_univ_two]
  · norm_num [K,initial,strike,pre,vel,pair,Fin.sum_univ_two]
  · norm_num [shift,K,loss,initial,strike,pre,vel,pair,Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [initial,strike,pre,pos,quad,pair,Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [initial,strike,finish,post,pre,pos,quad,pair,Fin.sum_univ_two]

theorem certified_corner :
    Certified initial [strike] ∧
    (∀ z, Visits z initial [strike] → Bound initial z) ∧
    (finish initial strike).bank = 0 ∧ (finish initial strike).spent = 8 := by
  have h : Certified initial [strike] := ⟨simultaneous_impact,simultaneous_gate,True.intro⟩
  exact ⟨h,fun z => hybrid_chart_and_reset_invariant initial [strike] z initial_safe h,
    by norm_num [finish,pre,post,initial,strike]⟩

theorem sharp_metric_switch :
    loss (pre initial strike 1) strike.impulse strike.rest = 15/2 ∧
    shift (pre initial strike 1) strike.dst strike.outV = 27/2 ∧
    energy (post initial {strike with fee := 5} 0) >
      energy (pre initial strike 1) ∧
    energy (post initial strike 0) = energy (pre initial strike 1) := by
  norm_num [energy,K,shift,loss,pre,post,initial,strike,vel,pair,Fin.sum_univ_two]

theorem unsafe_release :
    inside strike.dst (post initial strike 0).q ∧
    ¬ inside strike.dst (post initial strike (3/2)).q := by
  constructor
  · intro i
    fin_cases i <;> norm_num [post,pre,initial,strike,pos,quad,pair,Fin.sum_univ_two]
  · intro h
    have z := h 1
    norm_num [post,pre,initial,strike,pos,quad,pair,Fin.sum_univ_two] at z

theorem grazing_and_hidden_crossing :
    tests 0 4 (-4) 1 1 ∧ quad 0 4 (-4) (1/2) = 1 ∧
    ∀ b : ℝ, 0 ≤ b → b < 1 → quad 0 4 (-4) 0 ≤ b ∧
      quad 0 4 (-4) 1 ≤ b ∧ ¬ tests 0 4 (-4) b 1 := by
  refine ⟨by norm_num [tests,vertex,quad],by norm_num [quad],?_⟩
  intro b hb h
  norm_num [tests,vertex,quad,hb,not_le.mpr h]

/-- Two opposite rows with radius (1,0). Each scalar controller can win,
    but no joint action works, even with unlimited authority. -/
theorem separate_commands_fail :
    (∃ u : V 2, box ![1,1] u ∧ tests 0 0 ((pair ![1,1] u + 1)/2) 0 1) ∧
    (∃ u : V 2, box ![1,1] u ∧ tests 0 0 ((pair ![-1,-1] u + 1)/2) 0 1) ∧
    ¬ ∃ u : V 2, tests 0 0 ((pair ![1,1] u + 1)/2) 0 1 ∧
      tests 0 0 ((pair ![-1,-1] u + 1)/2) 0 1 := by
  refine ⟨⟨![-1,0],?_,?_⟩,⟨![1,0],?_,?_⟩,?_⟩
  · intro j
    fin_cases j <;> norm_num
  · norm_num [tests,pair,quad,Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num
  · norm_num [tests,pair,quad,Fin.sum_univ_two]
  · rintro ⟨u,ha,hb⟩
    have a := ha.2.1
    have b := hb.2.1
    norm_num [quad,pair,Fin.sum_univ_two] at a b
    linarith

theorem cut_witness :
    view (![![2,3],![-4,1]] : Fin 2 → V 2) [0,1] - ![2,3] = ![-4,1] ∧
    view (![![2,3],![-4,1]] : Fin 2 → V 2) [0,0,1] - ![2,3] ≠ ![-4,1] ∧
    ¬ Bound (finish initial strike) {(finish initial strike) with bank := 0 + 1} := by
  refine ⟨?_,?_,?_⟩
  · simp [view]
  · intro h
    have z := congrFun h 0
    norm_num [view] at z
  · have h := no_refund (finish initial strike) 1 (by norm_num)
    have b := certified_corner.2.2.1
    simpa only [b] using h

theorem corner_tariff (f : ℝ) : Gate initial {strike with fee := f} ↔ f = 6 := by
  constructor
  · intro h
    have need : max 0 (shift (pre initial strike 1) strike.dst strike.outV -
        loss (pre initial strike 1) strike.impulse strike.rest) ≤ f := h.reset
    rw [sharp_metric_switch.1,sharp_metric_switch.2.1] at need
    have room : 2 + f ≤ 8 := h.budget
    linarith [(max_le_iff.mp need).2]
  · rintro rfl
    exact simultaneous_gate

theorem closing_witness :
    pair (initial.C.J 0) (pre initial strike 1).v = 6 ∧
    ∀ H : ℝ, 1 < H → ¬ Gate initial {strike with hi := H} := by
  have e : pair (initial.C.J 0) (pre initial strike 1).v = 6 := by
    norm_num [initial,strike,pre,vel,pair,Fin.sum_univ_two]
  refine ⟨e,?_⟩
  intro H late ok
  have ph : Physical initial {strike with hi := H} :=
    { simultaneous_impact with bracket := ⟨by norm_num [strike],by norm_num [strike],late.le⟩ }
  apply late.ne
  apply closing_at_hi _ _ ph ok 0
  · norm_num [initial,strike,pre,pos,quad,pair,Fin.sum_univ_two]
  · exact lt_of_lt_of_eq (by norm_num : (0:ℝ) < 6) e.symm

def singular : State 2 1 :=
  ⟨⟨![![1,0],![0,0]], ![![1,0]], ![1]⟩, ![1,0], ![2,3], 4, 0⟩

/-- A null axis leaves an arbitrary tangential velocity even with a genuine impact. -/
theorem singular_family : ¬ definite singular.C.F ∧
    ∀ z : ℝ, Newton singular ![-1,z] ![3] ![1/2] := by
  constructor
  · intro h
    have ne : (![0,1] : V 2) ≠ 0 := by
      intro h0
      have e := congrFun h0 1
      norm_num at e
    have p := h _ _ ne
    norm_num [singular,mass,pair,Fin.sum_univ_two] at p
  · intro z
    constructor
    · funext j
      fin_cases j <;> norm_num [singular,mass,push,pair,Fin.sum_univ_two]
    · intro i
      fin_cases i
      norm_num [singular,pair,Fin.sum_univ_two]
    · intro i
      fin_cases i
      norm_num [singular,pair,Fin.sum_univ_two]

end

#print axioms quadratic_iff
#print axioms trajectory
#print axioms project
#print axioms worst_face
#print axioms joint_tube_iff
#print axioms pair_mass
#print axioms project_velocity
#print axioms kinetic_arc
#print axioms funding_iff
#print axioms impulse_work
#print axioms pair_sum
#print axioms pair_sub
#print axioms normal_work
#print axioms unique_velocity
#print axioms newton_loss
#print axioms reset_debit_iff
#print axioms coast_iff
#print axioms gate_iff
#print axioms bound_trans
#print axioms hybrid_chart_and_reset_invariant
#print axioms tank_monotone
#print axioms strict_crossing
#print axioms closing_at_hi
#print axioms survivor_order
#print axioms hot_cold
#print axioms no_refund
#print axioms initial_safe
#print axioms simultaneous_impact
#print axioms corner_unique
#print axioms missed_contact
#print axioms simultaneous_gate
#print axioms certified_corner
#print axioms sharp_metric_switch
#print axioms unsafe_release
#print axioms grazing_and_hidden_crossing
#print axioms separate_commands_fail
#print axioms cut_witness
#print axioms corner_tariff
#print axioms closing_witness
#print axioms singular_family
end JubileeV6.M36
