import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# V6-M31 — Exact 2nd-order continuous-time delayed braking `tau_crit` and jitter bound

Jubilee AI v6.0, Stage-2 miner V6-M31 (Claude), Wall 6. Mathlib backend, Lean 4.36.0.
No proof holes, no custom axioms, no compiler-trusted evaluation, no implementation overrides.

Plant (relative degree two, continuous real time): position `x` (distance travelled toward
the wall, which sits at `h`), velocity `v`, net acceleration `u`, with **right** derivatives
`x' = v`, `v' = u` on `[0, ∞)` so bang-bang switches at the engagement instant are admissible.

* During the actuator dead time `[0, tau)` the net acceleration is at most `a_w`
  (worst disturbance + stale command).
* After engagement the safety brake delivers net deceleration at least `a_b` for the
  worst-case braking interval `T(tau) = (v0 + a_w tau) / a_b`, then holds (`u ≤ 0`).

Worst-case stopping distance:
`S(tau) = v0 tau + a_w tau^2 / 2 + (v0 + a_w tau)^2 / (2 a_b)`.

New relative to the Stage-1 scouts (read, not imported):
* `V6-C06` proves the 1st-order margin `tau_crit = h0 / dmax`; `V6-A06` proves the 2nd-order
  `peak ≤ W ↔ D ≤ crit` with the square-root closed form for `A > 0`, and the safe /
  unavoidable directions as separate implications.
* Here: the **universally quantified trajectory-level iff** in gap form
  (`Upper == Lower`) for every `a_w ≥ 0` (including the coasting case `a_w = 0`, with its
  linear closed form), the matching **converse against every controller** with an
  actuator floor, the exact attained peak, monotonicity + strict threshold
  characterisation of `tau_crit`, the **jitter theorems** (unknown delay in `[0, tau_max]`,
  and an arbitrary indexed family of time-varying per-intervention delays: `tau_max`
  governs), the **mean-delay breach countermodel**, and an exact bridge to the shipped
  `V4-M42` discrete latch-braking envelope (`compute_latch_braking_envelope`).
-/

set_option autoImplicit false

namespace JubileeV6.M31

open Set Filter Topology

noncomputable section

/-! ## Part 0. Closed forms -/

/-- Worst-case stopping distance after an actuator delay `tau`. -/
def stopDist (v0 aw ab tau : ℝ) : ℝ :=
  v0 * tau + aw * tau ^ 2 / 2 + (v0 + aw * tau) ^ 2 / (2 * ab)

/-- Worst-case braking interval after engagement. -/
def brakeTime (v0 aw ab tau : ℝ) : ℝ := (v0 + aw * tau) / ab

theorem brakeTime_nonneg {v0 aw ab tau : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (ht : 0 ≤ tau) : 0 ≤ brakeTime v0 aw ab tau := by
  unfold brakeTime
  positivity

theorem stopDist_nonneg {v0 aw ab tau : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (ht : 0 ≤ tau) : 0 ≤ stopDist v0 aw ab tau := by
  unfold stopDist
  positivity

/-- Quadratic normal form: `2 a_b S(tau) = a_w (a_w + a_b) tau^2 + 2 v0 (a_w + a_b) tau + v0^2`. -/
theorem stopDist_quadratic (v0 aw ab tau : ℝ) (hb : 0 < ab) :
    2 * ab * stopDist v0 aw ab tau =
      aw * (aw + ab) * tau ^ 2 + 2 * v0 * (aw + ab) * tau + v0 ^ 2 := by
  unfold stopDist
  field_simp
  ring

/-- Termwise lower/upper comparison used by both monotonicity statements. -/
theorem stopDist_terms {v0 aw ab t1 t2 : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) :
    v0 * t1 ≤ v0 * t2 ∧ aw * t1 ^ 2 / 2 ≤ aw * t2 ^ 2 / 2 ∧
      (v0 + aw * t1) ^ 2 / (2 * ab) ≤ (v0 + aw * t2) ^ 2 / (2 * ab) := by
  have sq : t1 * t1 ≤ t2 * t2 := mul_le_mul h12 h12 h1 (h1.trans h12)
  have hp : 0 ≤ v0 + aw * t1 := by positivity
  have hq : v0 + aw * t1 ≤ v0 + aw * t2 := by nlinarith
  have pq : (v0 + aw * t1) * (v0 + aw * t1) ≤ (v0 + aw * t2) * (v0 + aw * t2) :=
    mul_le_mul hq hq hp (hp.trans hq)
  refine ⟨mul_le_mul_of_nonneg_left h12 hv, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left sq ha]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith

/-- **Monotonicity.** A longer delay never shortens the worst-case stopping distance. -/
theorem stopDist_mono {v0 aw ab t1 t2 : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) : stopDist v0 aw ab t1 ≤ stopDist v0 aw ab t2 := by
  obtain ⟨e1, e2, e3⟩ := stopDist_terms hv ha hb h1 h12
  unfold stopDist
  linarith

/-- **Strict monotonicity** whenever the plant is not at rest with zero drift. -/
theorem stopDist_strictMono {v0 aw ab t1 t2 : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (hpos : 0 < v0 ∨ 0 < aw) (h1 : 0 ≤ t1) (h12 : t1 < t2) :
    stopDist v0 aw ab t1 < stopDist v0 aw ab t2 := by
  obtain ⟨e1, e2, e3⟩ := stopDist_terms hv ha hb h1 h12.le
  unfold stopDist
  rcases hpos with hv' | ha'
  · have : v0 * t1 < v0 * t2 := mul_lt_mul_of_pos_left h12 hv'
    linarith
  · have sq : t1 ^ 2 < t2 ^ 2 := by nlinarith
    have : aw * t1 ^ 2 < aw * t2 ^ 2 := mul_lt_mul_of_pos_left sq ha'
    linarith

/-- **`tau_crit` is a sharp threshold.** If `S(tau_c) = h`, then for every delay `tau ≥ 0`,
`S(tau) ≤ h ↔ tau ≤ tau_c`: the viable delays form exactly the interval `[0, tau_c]`. -/
theorem tau_crit_threshold {v0 aw ab tc h : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (hpos : 0 < v0 ∨ 0 < aw) (htc : 0 ≤ tc) (hS : stopDist v0 aw ab tc = h)
    {tau : ℝ} (ht : 0 ≤ tau) : stopDist v0 aw ab tau ≤ h ↔ tau ≤ tc := by
  constructor
  · intro hle
    by_contra hlt
    have := stopDist_strictMono hv ha hb hpos htc (lt_of_not_ge hlt)
    linarith
  · intro hle
    rw [← hS]
    exact stopDist_mono hv ha hb ht hle

/-- **Coasting closed form (`a_w = 0`).** The second-order analogue of `h0 / dmax`:
`tau_crit = (h - v0^2 / (2 a_b)) / v0`. -/
theorem tau_crit_coast {v0 ab h tau : ℝ} (hv : 0 < v0) :
    stopDist v0 0 ab tau ≤ h ↔ tau ≤ (h - v0 ^ 2 / (2 * ab)) / v0 := by
  have e : stopDist v0 0 ab tau = v0 * tau + v0 ^ 2 / (2 * ab) := by
    unfold stopDist
    ring
  rw [e, le_div_iff₀ hv]
  constructor <;> intro H <;> linarith [mul_comm tau v0]

/-- The braking parabola never climbs above its vertex. -/
theorem arc_le_peak {ab : ℝ} (hb : 0 < ab) (X V s : ℝ) :
    X + V * s + -ab * s ^ 2 / 2 ≤ X + V ^ 2 / (2 * ab) := by
  have e : X + V ^ 2 / (2 * ab) - (X + V * s + -ab * s ^ 2 / 2) = (V - ab * s) ^ 2 / (2 * ab) := by
    field_simp
    ring
  have : 0 ≤ (V - ab * s) ^ 2 / (2 * ab) := by positivity
  linarith

/-- ... and reaches it exactly at the stopping instant `s = V / a_b`. -/
theorem arc_at_stop {ab : ℝ} (hb : 0 < ab) (X V : ℝ) :
    X + V * (V / ab) + -ab * (V / ab) ^ 2 / 2 = X + V ^ 2 / (2 * ab) := by
  field_simp
  ring

/-! ## Part 1. One-sided comparison on a segment -/

theorem cmp {f g f' g' : ℝ → ℝ} {a b : ℝ}
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (df : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (dg : ∀ t ∈ Ico a b, HasDerivWithinAt g (g' t) (Ici t) t)
    (h0 : f a ≤ g a) (hd : ∀ t ∈ Ico a b, f' t ≤ g' t) :
    ∀ ⦃s⦄, s ∈ Icc a b → f s ≤ g s :=
  image_le_of_deriv_right_le_deriv_boundary cf df h0 cg dg hd

theorem lin_deriv (p r c t : ℝ) : HasDerivAt (fun s => p + r * (s - c)) r t := by
  simpa using (((hasDerivAt_id t).sub_const c).const_mul r).const_add p

theorem quad_deriv (p q r c t : ℝ) :
    HasDerivAt (fun s => p + q * (s - c) + r * (s - c) ^ 2 / 2) (q + r * (t - c)) t := by
  have h1 : HasDerivAt (fun s => s - c) 1 t := (hasDerivAt_id t).sub_const c
  have h2 : HasDerivAt (fun s => (s - c) ^ 2) (2 * (t - c)) t := by
    convert h1.pow 2 using 1
    norm_num
  convert ((h1.const_mul q).const_add p).add ((h2.const_mul r).div_const 2) using 1
  ring

/-! ## Part 2. Admissible trajectories -/

/-- A continuous-time double-integrator trajectory on `[0, ∞)` with right derivatives. -/
structure Traj (x v u : ℝ → ℝ) : Prop where
  cx : ContinuousOn x (Ici 0)
  cv : ContinuousOn v (Ici 0)
  dx : ∀ t, 0 ≤ t → HasDerivWithinAt x (v t) (Ici t) t
  dv : ∀ t, 0 ≤ t → HasDerivWithinAt v (u t) (Ici t) t

/-- Safety class: delay `tau` with drift at most `a_w`, then full braking for the worst-case
braking interval, then hold. Initial state at most `(0, v0)`. -/
structure Braked (v0 aw ab tau : ℝ) (x v u : ℝ → ℝ) : Prop extends Traj x v u where
  x0 : x 0 ≤ 0
  v0le : v 0 ≤ v0
  pre : ∀ t, 0 ≤ t → t < tau → u t ≤ aw
  brake : ∀ t, tau ≤ t → t < tau + brakeTime v0 aw ab tau → u t ≤ -ab
  hold : ∀ t, tau + brakeTime v0 aw ab tau ≤ t → u t ≤ 0

/-- Converse class: the adversary drives at `a_w` during the dead time and the actuator can
never decelerate faster than `a_b` afterwards. **No** other constraint on the controller. -/
structure Floored (v0 aw ab tau : ℝ) (x v u : ℝ → ℝ) : Prop extends Traj x v u where
  x0 : 0 ≤ x 0
  v0ge : v0 ≤ v 0
  push : ∀ t, 0 ≤ t → t < tau → aw ≤ u t
  floor : ∀ t, tau ≤ t → -ab ≤ u t

/-- Upper envelope on one segment with acceleration at most `r`. -/
theorem seg_upper {x v u : ℝ → ℝ} (P : Traj x v u) {a b X V r : ℝ} (ha : 0 ≤ a)
    (hx : x a ≤ X) (hv : v a ≤ V) (hu : ∀ t ∈ Ico a b, u t ≤ r) :
    ∀ s ∈ Icc a b, v s ≤ V + r * (s - a) ∧
      x s ≤ X + V * (s - a) + r * (s - a) ^ 2 / 2 := by
  have sub : Icc a b ⊆ Ici 0 := fun s hs => ha.trans hs.1
  have hvb : ∀ s ∈ Icc a b, v s ≤ V + r * (s - a) := by
    intro s hs
    exact cmp (P.cv.mono sub)
      (by fun_prop : Continuous fun s : ℝ => V + r * (s - a)).continuousOn
      (fun t ht => P.dv t (ha.trans ht.1)) (fun t _ => (lin_deriv V r a t).hasDerivWithinAt)
      (by simpa using hv) hu hs
  refine fun s hs => ⟨hvb s hs, ?_⟩
  exact cmp (P.cx.mono sub)
    (by fun_prop : Continuous fun s : ℝ => X + V * (s - a) + r * (s - a) ^ 2 / 2).continuousOn
    (fun t ht => P.dx t (ha.trans ht.1)) (fun t _ => (quad_deriv X V r a t).hasDerivWithinAt)
    (by simpa using hx) (fun t ht => hvb t (Ico_subset_Icc_self ht)) hs

/-- Lower envelope on one segment with acceleration at least `r`. -/
theorem seg_lower {x v u : ℝ → ℝ} (P : Traj x v u) {a b X V r : ℝ} (ha : 0 ≤ a)
    (hx : X ≤ x a) (hv : V ≤ v a) (hu : ∀ t ∈ Ico a b, r ≤ u t) :
    ∀ s ∈ Icc a b, V + r * (s - a) ≤ v s ∧
      X + V * (s - a) + r * (s - a) ^ 2 / 2 ≤ x s := by
  have sub : Icc a b ⊆ Ici 0 := fun s hs => ha.trans hs.1
  have hvb : ∀ s ∈ Icc a b, V + r * (s - a) ≤ v s := by
    intro s hs
    exact cmp (by fun_prop : Continuous fun s : ℝ => V + r * (s - a)).continuousOn
      (P.cv.mono sub) (fun t _ => (lin_deriv V r a t).hasDerivWithinAt)
      (fun t ht => P.dv t (ha.trans ht.1)) (by simpa using hv) hu hs
  refine fun s hs => ⟨hvb s hs, ?_⟩
  exact cmp
    (by fun_prop : Continuous fun s : ℝ => X + V * (s - a) + r * (s - a) ^ 2 / 2).continuousOn
    (P.cx.mono sub) (fun t _ => (quad_deriv X V r a t).hasDerivWithinAt)
    (fun t ht => P.dx t (ha.trans ht.1))
    (by simpa using hx) (fun t ht => hvb t (Ico_subset_Icc_self ht)) hs

/-! ## Part 3. Achievability (upper side) and converse (lower side) -/

/-- **Achievability.** If `S(tau) ≤ h`, every trajectory of the safety class stays behind
the wall for all time — dead-time arc, braking arc and the entire hold tail. -/
theorem braked_safe {v0 aw ab tau h : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (ht : 0 ≤ tau) (hS : stopDist v0 aw ab tau ≤ h) {x v u : ℝ → ℝ}
    (P : Braked v0 aw ab tau x v u) : ∀ t, 0 ≤ t → x t ≤ h := by
  have hT0 := brakeTime_nonneg hv ha hb ht
  set T := brakeTime v0 aw ab tau with hT
  have hVT : v0 + aw * tau = ab * T := by
    rw [hT, brakeTime]
    field_simp
  have p1 := seg_upper P.toTraj (le_refl 0) (b := tau) (X := 0) (V := v0) (r := aw)
    P.x0 P.v0le (fun t h => P.pre t h.1 h.2)
  have e1 := p1 tau ⟨ht, le_rfl⟩
  have p2 := seg_upper P.toTraj ht (b := tau + T) (X := v0 * tau + aw * tau ^ 2 / 2)
    (V := v0 + aw * tau) (r := -ab)
    (by linarith [e1.2, show (0 : ℝ) + v0 * (tau - 0) + aw * (tau - 0) ^ 2 / 2 =
      v0 * tau + aw * tau ^ 2 / 2 by ring])
    (by linarith [e1.1, show v0 + aw * (tau - 0) = v0 + aw * tau by ring])
    (fun t h => P.brake t h.1 h.2)
  have hc : tau ≤ tau + T := by linarith
  have e2 := p2 (tau + T) ⟨hc, le_rfl⟩
  have peakS : v0 * tau + aw * tau ^ 2 / 2 + (v0 + aw * tau) ^ 2 / (2 * ab) =
      stopDist v0 aw ab tau := rfl
  have xc : x (tau + T) ≤ stopDist v0 aw ab tau := by
    have := arc_le_peak hb (v0 * tau + aw * tau ^ 2 / 2) (v0 + aw * tau) (tau + T - tau)
    linarith [e2.2]
  have vc : v (tau + T) ≤ 0 := by
    have := e2.1
    rw [show tau + T - tau = T by ring] at this
    linarith
  intro t h0
  rcases le_or_gt t tau with h1 | h1
  · have b1 := (p1 t ⟨h0, h1⟩).2
    have sq : t * t ≤ tau * tau := mul_le_mul h1 h1 h0 ht
    have : 0 ≤ (v0 + aw * tau) ^ 2 / (2 * ab) := by positivity
    have : v0 * t ≤ v0 * tau := mul_le_mul_of_nonneg_left h1 hv
    nlinarith [mul_le_mul_of_nonneg_left sq ha]
  rcases le_or_gt t (tau + T) with h2 | h2
  · have b2 := (p2 t ⟨h1.le, h2⟩).2
    have := arc_le_peak hb (v0 * tau + aw * tau ^ 2 / 2) (v0 + aw * tau) (t - tau)
    linarith
  · have p3 := seg_upper P.toTraj (by linarith : (0 : ℝ) ≤ tau + T) (b := t)
      (X := x (tau + T)) (V := 0) (r := 0) le_rfl vc
      (fun s hs => P.hold s hs.1)
    have b3 := (p3 t ⟨h2.le, le_rfl⟩).2
    linarith

/-- **Converse against every controller.** Under the worst dead-time drift and an actuator
floor `-a_b`, the trajectory has travelled at least `S(tau)` at the worst-case stopping
instant, whatever the controller does. -/
theorem floored_reach {v0 aw ab tau : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (ht : 0 ≤ tau) {x v u : ℝ → ℝ} (P : Floored v0 aw ab tau x v u) :
    stopDist v0 aw ab tau ≤ x (tau + brakeTime v0 aw ab tau) := by
  have hT0 := brakeTime_nonneg hv ha hb ht
  set T := brakeTime v0 aw ab tau with hT
  have p1 := seg_lower P.toTraj (le_refl 0) (b := tau) (X := 0) (V := v0) (r := aw)
    P.x0 P.v0ge (fun t h => P.push t h.1 h.2)
  have e1 := p1 tau ⟨ht, le_rfl⟩
  have p2 := seg_lower P.toTraj ht (b := tau + T) (X := v0 * tau + aw * tau ^ 2 / 2)
    (V := v0 + aw * tau) (r := -ab)
    (by linarith [e1.2, show (0 : ℝ) + v0 * (tau - 0) + aw * (tau - 0) ^ 2 / 2 =
      v0 * tau + aw * tau ^ 2 / 2 by ring])
    (by linarith [e1.1, show v0 + aw * (tau - 0) = v0 + aw * tau by ring])
    (fun t h => P.floor t h.1)
  have e2 := (p2 (tau + T) ⟨by linarith, le_rfl⟩).2
  have hTv : T = (v0 + aw * tau) / ab := rfl
  rw [show tau + T - tau = T by ring, hTv,
    arc_at_stop hb (v0 * tau + aw * tau ^ 2 / 2) (v0 + aw * tau)] at e2
  exact e2

/-- **No controller can save a late brake.** If `h < S(tau)`, every trajectory of the
converse class crosses the wall at the worst-case stopping instant. -/
theorem no_controller_saves {v0 aw ab tau h : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (ht : 0 ≤ tau) (late : h < stopDist v0 aw ab tau) {x v u : ℝ → ℝ}
    (P : Floored v0 aw ab tau x v u) : h < x (tau + brakeTime v0 aw ab tau) :=
  lt_of_lt_of_le late (floored_reach hv ha hb ht P)

/-! ## Part 4. The extremal trajectory (realizability) -/

/-- Extremal position: drift at `a_w` until `tau`, then brake at `a_b` forever. -/
def wx (v0 aw ab tau t : ℝ) : ℝ :=
  v0 * min t tau + aw * (min t tau) ^ 2 / 2 + (v0 + aw * min t tau) * max (t - tau) 0 -
    ab * (max (t - tau) 0) ^ 2 / 2

/-- Extremal velocity. -/
def wv (v0 aw ab tau t : ℝ) : ℝ := v0 + aw * min t tau - ab * max (t - tau) 0

/-- Extremal (bang-bang) acceleration. -/
def wu (aw ab tau t : ℝ) : ℝ := if t < tau then aw else -ab

theorem wit_traj (v0 aw ab tau : ℝ) :
    Traj (wx v0 aw ab tau) (wv v0 aw ab tau) (wu aw ab tau) where
  cx := by
    have : Continuous (wx v0 aw ab tau) := by
      unfold wx
      fun_prop
    exact this.continuousOn
  cv := by
    have : Continuous (wv v0 aw ab tau) := by
      unfold wv
      fun_prop
    exact this.continuousOn
  dx := by
    intro t _
    rcases lt_or_ge t tau with hlt | hge
    · have hd := quad_deriv 0 v0 aw 0 t
      have heq : wx v0 aw ab tau =ᶠ[𝓝 t] fun s => 0 + v0 * (s - 0) + aw * (s - 0) ^ 2 / 2 :=
        (eventually_lt_nhds hlt).mono fun s hs => by
          simp only [wx, min_eq_left hs.le, max_eq_right (by linarith : s - tau ≤ 0)]
          ring
      have hval : wv v0 aw ab tau t = v0 + aw * (t - 0) := by
        simp only [wv, min_eq_left hlt.le, max_eq_right (by linarith : t - tau ≤ 0)]
        ring
      rw [hval]
      exact (hd.congr_of_eventuallyEq heq).hasDerivWithinAt
    · have hd := (quad_deriv (v0 * tau + aw * tau ^ 2 / 2) (v0 + aw * tau) (-ab) tau t)
      have hval : wv v0 aw ab tau t = v0 + aw * tau + -ab * (t - tau) := by
        simp only [wv, min_eq_right hge, max_eq_left (by linarith : 0 ≤ t - tau)]
        ring
      rw [hval]
      refine hd.hasDerivWithinAt.congr_of_mem (fun s hs => ?_) (show t ∈ Ici t from le_refl t)
      have hs' : tau ≤ s := hge.trans hs
      simp only [wx, min_eq_right hs', max_eq_left (by linarith : 0 ≤ s - tau)]
      ring
  dv := by
    intro t _
    rcases lt_or_ge t tau with hlt | hge
    · have hd := lin_deriv v0 aw 0 t
      have heq : wv v0 aw ab tau =ᶠ[𝓝 t] fun s => v0 + aw * (s - 0) :=
        (eventually_lt_nhds hlt).mono fun s hs => by
          simp only [wv, min_eq_left hs.le, max_eq_right (by linarith : s - tau ≤ 0)]
          ring
      have hval : wu aw ab tau t = aw := by simp [wu, hlt]
      rw [hval]
      exact (hd.congr_of_eventuallyEq heq).hasDerivWithinAt
    · have hd := lin_deriv (v0 + aw * tau) (-ab) tau t
      have hval : wu aw ab tau t = -ab := by simp [wu, not_lt.2 hge]
      rw [hval]
      refine hd.hasDerivWithinAt.congr_of_mem (fun s hs => ?_) (show t ∈ Ici t from le_refl t)
      have hs' : tau ≤ s := hge.trans hs
      simp only [wv, min_eq_right hs', max_eq_left (by linarith : 0 ≤ s - tau)]
      ring

/-- **Realizability (safety class).** The extremal trajectory obeys the safety controller. -/
theorem wit_braked {v0 aw ab tau : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (ht : 0 ≤ tau) : Braked v0 aw ab tau (wx v0 aw ab tau) (wv v0 aw ab tau) (wu aw ab tau) :=
  { wit_traj v0 aw ab tau with
    x0 := by
      simp only [wx, min_eq_left ht, zero_sub, max_eq_right (neg_nonpos.2 ht)]
      norm_num
    v0le := by
      simp only [wv, min_eq_left ht, zero_sub, max_eq_right (neg_nonpos.2 ht)]
      norm_num
    pre := fun t _ h => by simp [wu, h]
    brake := fun t h _ => by simp [wu, not_lt.2 h]
    hold := fun t h => by
      have := brakeTime_nonneg hv ha hb ht
      have : tau ≤ t := by linarith
      simp [wu, not_lt.2 this, hb.le] }

/-- **Realizability (converse class).** The extremal trajectory is also floored. -/
theorem wit_floored {v0 aw ab tau : ℝ} (ht : 0 ≤ tau) :
    Floored v0 aw ab tau (wx v0 aw ab tau) (wv v0 aw ab tau) (wu aw ab tau) :=
  { wit_traj v0 aw ab tau with
    x0 := by
      simp only [wx, min_eq_left ht, zero_sub, max_eq_right (neg_nonpos.2 ht)]
      norm_num
    v0ge := by
      simp only [wv, min_eq_left ht, zero_sub, max_eq_right (neg_nonpos.2 ht)]
      norm_num
    push := fun t _ h => by simp [wu, h]
    floor := fun t h => by simp [wu, not_lt.2 h] }

/-- **Exact attained peak (`Upper == Lower`).** The extremal trajectory reaches exactly
`S(tau)` at the worst-case stopping instant and never exceeds it. -/
theorem wit_peak {v0 aw ab tau : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab) (ht : 0 ≤ tau) :
    wx v0 aw ab tau (tau + brakeTime v0 aw ab tau) = stopDist v0 aw ab tau ∧
      ∀ t, 0 ≤ t → wx v0 aw ab tau t ≤ stopDist v0 aw ab tau := by
  have hT0 := brakeTime_nonneg hv ha hb ht
  refine ⟨?_, braked_safe hv ha hb ht le_rfl (wit_braked hv ha hb ht)⟩
  simp only [wx, min_eq_right (by linarith : tau ≤ tau + brakeTime v0 aw ab tau),
    show tau + brakeTime v0 aw ab tau - tau = brakeTime v0 aw ab tau by ring, max_eq_left hT0]
  unfold brakeTime stopDist
  field_simp
  ring

/-! ## Part 5. The exact viability theorem -/

/-- **Exact 2nd-order delayed-braking viability (main theorem).** For `v0, a_w ≥ 0`,
`a_b > 0`, `tau ≥ 0`: every trajectory of the safety class stays behind a wall at distance
`h` for all time **iff** `v0 tau + a_w tau^2/2 + (v0 + a_w tau)^2/(2 a_b) ≤ h`. -/
theorem exact_viability {v0 aw ab tau h : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (ht : 0 ≤ tau) :
    (∀ x v u : ℝ → ℝ, Braked v0 aw ab tau x v u → ∀ t, 0 ≤ t → x t ≤ h) ↔
      stopDist v0 aw ab tau ≤ h := by
  constructor
  · intro H
    have hT0 := brakeTime_nonneg hv ha hb ht
    have := H _ _ _ (wit_braked hv ha hb ht) (tau + brakeTime v0 aw ab tau) (by linarith)
    rwa [(wit_peak hv ha hb ht).1] at this
  · intro hS x v u P
    exact braked_safe hv ha hb ht hS P

/-- **Extremal converse, packaged.** Exactly when the certificate fails, an admissible
safety-class trajectory breaches, and so does every floored trajectory. -/
theorem extremal_converse {v0 aw ab tau h : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (ht : 0 ≤ tau) (late : h < stopDist v0 aw ab tau) :
    (∃ x v u : ℝ → ℝ, Braked v0 aw ab tau x v u ∧ ∃ t, 0 ≤ t ∧ h < x t) ∧
      ∀ x v u : ℝ → ℝ, Floored v0 aw ab tau x v u →
        h < x (tau + brakeTime v0 aw ab tau) := by
  have hT0 := brakeTime_nonneg hv ha hb ht
  refine ⟨⟨_, _, _, wit_braked hv ha hb ht, tau + brakeTime v0 aw ab tau, by linarith, ?_⟩,
    fun x v u P => no_controller_saves hv ha hb ht late P⟩
  rw [(wit_peak hv ha hb ht).1]
  exact late

/-! ## Part 6. Jitter: `tau_max` governs -/

/-- Safety predicate for a single intervention with delay `tau`. -/
def SafeAt (v0 aw ab h tau : ℝ) : Prop :=
  ∀ x v u : ℝ → ℝ, Braked v0 aw ab tau x v u → ∀ t, 0 ≤ t → x t ≤ h

/-- **Bounded jitter.** The engagement delay is unknown in `[0, tau_max]`: certified for
every realisable delay **iff** the certificate holds at `tau_max`. -/
theorem jitter_interval {v0 aw ab h tmax : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw) (hb : 0 < ab)
    (htm : 0 ≤ tmax) :
    (∀ tau, 0 ≤ tau → tau ≤ tmax → SafeAt v0 aw ab h tau) ↔ stopDist v0 aw ab tmax ≤ h := by
  constructor
  · intro H
    exact (exact_viability hv ha hb htm).1 (H tmax htm le_rfl)
  · intro hS tau h0 h1
    exact (exact_viability hv ha hb h0).2 ((stopDist_mono hv ha hb h0 h1).trans hS)

/-- **Time-varying jitter (`tau_max` governs).** For an arbitrary indexed family of
per-intervention delays `d k` (finite or infinite) whose supremum `tau_max` is attained,
every intervention is safe **iff** `S(tau_max) ≤ h`. -/
theorem jitter_max_governs {ι : Type*} {v0 aw ab h tmax : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw)
    (hb : 0 < ab) (d : ι → ℝ) (hnn : ∀ k, 0 ≤ d k) (hle : ∀ k, d k ≤ tmax)
    (hatt : ∃ k, d k = tmax) :
    (∀ k, SafeAt v0 aw ab h (d k)) ↔ stopDist v0 aw ab tmax ≤ h := by
  obtain ⟨k0, hk0⟩ := hatt
  have htm : 0 ≤ tmax := hk0 ▸ hnn k0
  constructor
  · intro H
    have := (exact_viability hv ha hb (hnn k0)).1 (H k0)
    rwa [hk0] at this
  · intro hS k
    exact (exact_viability hv ha hb (hnn k)).2
      ((stopDist_mono hv ha hb (hnn k) (hle k)).trans hS)

/-- **Sufficiency without attainment.** Any upper bound on the jitter certifies every
intervention (sound, possibly conservative when the supremum is not attained). -/
theorem jitter_bound_sufficient {ι : Type*} {v0 aw ab h tmax : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw)
    (hb : 0 < ab) (d : ι → ℝ) (hnn : ∀ k, 0 ≤ d k) (hle : ∀ k, d k ≤ tmax)
    (hS : stopDist v0 aw ab tmax ≤ h) : ∀ k, SafeAt v0 aw ab h (d k) := fun k =>
  (exact_viability hv ha hb (hnn k)).2 ((stopDist_mono hv ha hb (hnn k) (hle k)).trans hS)

/-- **Any sub-maximal statistic is unsound.** If one realised delay violates the certificate,
an admissible trajectory with that delay breaches — no matter what a mean, median or
quantile of the delays says. -/
theorem statistic_unsound {ι : Type*} {v0 aw ab h : ℝ} (hv : 0 ≤ v0) (ha : 0 ≤ aw)
    (hb : 0 < ab) (d : ι → ℝ) (hnn : ∀ k, 0 ≤ d k) (k : ι)
    (late : h < stopDist v0 aw ab (d k)) :
    ¬ SafeAt v0 aw ab h (d k) := by
  intro H
  exact absurd ((exact_viability hv ha hb (hnn k)).1 H) (not_le.2 late)

/-- **Mean-delay breach countermodel.** Delays `{0, 2}` (mean `1`), `v0 = a_w = a_b = 1`,
wall `7/2`: the mean-delay certificate passes with equality, yet the extremal trajectory
with the realised delay `2` crosses the wall (it travels `17/2`). -/
theorem mean_delay_breach :
    ((0 : ℝ) + 2) / 2 = 1 ∧ stopDist 1 1 1 (((0 : ℝ) + 2) / 2) = 7 / 2 ∧
      Braked 1 1 1 2 (wx 1 1 1 2) (wv 1 1 1 2) (wu 1 1 2) ∧
      wx 1 1 1 2 (2 + brakeTime 1 1 1 2) = 17 / 2 ∧ (7 : ℝ) / 2 < 17 / 2 := by
  have hp := (wit_peak (v0 := 1) (aw := 1) (ab := 1) (tau := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
  refine ⟨by norm_num, by norm_num [stopDist], wit_braked (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), ?_, by norm_num⟩
  rw [hp]
  norm_num [stopDist]

/-- The countermodel family fails the jitter certificate as a whole. -/
theorem mean_delay_family_unsafe :
    ¬ ∀ k : Fin 2, SafeAt 1 1 1 (7 / 2) (![0, 2] k) := by
  intro H
  have := (jitter_max_governs (v0 := 1) (aw := 1) (ab := 1) (h := 7 / 2) (tmax := 2)
    (by norm_num) (by norm_num) (by norm_num) (![0, 2] : Fin 2 → ℝ)
    (by intro k; fin_cases k <;> norm_num) (by intro k; fin_cases k <;> norm_num)
    ⟨1, by norm_num⟩).1 H
  norm_num [stopDist] at this

/-! ## Part 7. Concrete non-degenerate witnesses -/

/-- Robotics numbers: `v0 = 1 m/s`, `a_w = 2 m/s²`, `a_b = 5 m/s²`, wall at `13 cm`.
A `20 ms` delay is certified (`S = 0.12856 m`); `30 ms` is not (`S = 0.14326 m`). -/
theorem kill_bar_witness :
    stopDist 1 2 5 (2 / 100) = 1607 / 12500 ∧ stopDist 1 2 5 (3 / 100) = 7163 / 50000 ∧
      stopDist 1 2 5 (2 / 100) ≤ 13 / 100 ∧ (13 : ℝ) / 100 < stopDist 1 2 5 (3 / 100) := by
  norm_num [stopDist]

theorem kill_bar_20ms_safe : SafeAt 1 2 5 (13 / 100) (2 / 100) :=
  (exact_viability (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num [stopDist])

/-- Jitter `{10, 20, 30} ms`: the mean (`20 ms`) is certified, the maximum is not, so the
episode family is unsafe. -/
theorem kill_bar_jitter :
    stopDist 1 2 5 ((1 / 100 + 2 / 100 + 3 / 100) / 3) ≤ 13 / 100 ∧
      ¬ ∀ k : Fin 3, SafeAt 1 2 5 (13 / 100) (![1 / 100, 2 / 100, 3 / 100] k) := by
  refine ⟨by norm_num [stopDist], fun H => ?_⟩
  have := (jitter_max_governs (v0 := 1) (aw := 2) (ab := 5) (h := 13 / 100) (tmax := 3 / 100)
    (by norm_num) (by norm_num) (by norm_num) (![1 / 100, 2 / 100, 3 / 100] : Fin 3 → ℝ)
    (by intro k; fin_cases k <;> norm_num) (by intro k; fin_cases k <;> norm_num)
    ⟨2, by norm_num⟩).1 H
  norm_num [stopDist] at this

/-- Coasting witness: `v0 = 1`, `a_b = 5`, `h = 0.13` gives `tau_crit = 30 ms` exactly. -/
theorem coast_witness :
    stopDist 1 0 5 (3 / 100) = 13 / 100 ∧ ((13 : ℝ) / 100 - 1 ^ 2 / (2 * 5)) / 1 = 3 / 100 := by
  norm_num [stopDist]

/-- Threshold witness: with `S(tau_c) = 7/2` at `tau_c = 1`, delay `1/2` is viable and
delay `3/2` is not. -/
theorem threshold_witness :
    stopDist 1 1 1 (1 / 2) ≤ 7 / 2 ∧ ¬ stopDist 1 1 1 (3 / 2) ≤ 7 / 2 := by
  have hS : stopDist 1 1 1 1 = 7 / 2 := by norm_num [stopDist]
  have t1 := tau_crit_threshold (v0 := 1) (aw := 1) (ab := 1) (by norm_num) (by norm_num)
    (by norm_num) (Or.inl one_pos) (by norm_num) hS (tau := 1 / 2) (by norm_num)
  have t2 := tau_crit_threshold (v0 := 1) (aw := 1) (ab := 1) (by norm_num) (by norm_num)
    (by norm_num) (Or.inl one_pos) (by norm_num) hS (tau := 3 / 2) (by norm_num)
  exact ⟨t1.2 (by norm_num), fun h => absurd (t2.1 h) (by norm_num)⟩

/-! ## Part 8. Production bridge to `V4-M42` (`compute_latch_braking_envelope`)

The shipped discrete envelope with drive `4` per tick for `R` ticks then unit braking is
`disp = R v + 2 R (R + 1) + v_peak (v_peak - 1) / 2`, `v_peak = v + 4 R`. The continuous
certificate dominates it by exactly `v / 2`. -/

theorem latch_bridge (v R : ℝ) :
    stopDist v 4 1 R = R * v + 2 * R * (R + 1) + (v + 4 * R) * (v + 4 * R - 1) / 2 + v / 2 := by
  unfold stopDist
  ring

theorem latch_dominated {v R : ℝ} (hv : 0 ≤ v) :
    R * v + 2 * R * (R + 1) + (v + 4 * R) * (v + 4 * R - 1) / 2 ≤ stopDist v 4 1 R := by
  rw [latch_bridge]
  linarith

theorem latch_witness :
    stopDist 3 4 1 2 = 2 * 3 + 2 * 2 * 3 + 11 * 10 / 2 + 3 / 2 := by
  norm_num [stopDist]

end

end JubileeV6.M31

#print axioms JubileeV6.M31.stopDist_quadratic
#print axioms JubileeV6.M31.stopDist_mono
#print axioms JubileeV6.M31.stopDist_strictMono
#print axioms JubileeV6.M31.tau_crit_threshold
#print axioms JubileeV6.M31.tau_crit_coast
#print axioms JubileeV6.M31.braked_safe
#print axioms JubileeV6.M31.floored_reach
#print axioms JubileeV6.M31.no_controller_saves
#print axioms JubileeV6.M31.wit_braked
#print axioms JubileeV6.M31.wit_floored
#print axioms JubileeV6.M31.wit_peak
#print axioms JubileeV6.M31.exact_viability
#print axioms JubileeV6.M31.extremal_converse
#print axioms JubileeV6.M31.jitter_interval
#print axioms JubileeV6.M31.jitter_max_governs
#print axioms JubileeV6.M31.jitter_bound_sufficient
#print axioms JubileeV6.M31.statistic_unsound
#print axioms JubileeV6.M31.mean_delay_breach
#print axioms JubileeV6.M31.mean_delay_family_unsafe
#print axioms JubileeV6.M31.kill_bar_witness
#print axioms JubileeV6.M31.kill_bar_20ms_safe
#print axioms JubileeV6.M31.kill_bar_jitter
#print axioms JubileeV6.M31.coast_witness
#print axioms JubileeV6.M31.threshold_witness
#print axioms JubileeV6.M31.latch_bridge
#print axioms JubileeV6.M31.latch_dominated
#print axioms JubileeV6.M31.latch_witness
