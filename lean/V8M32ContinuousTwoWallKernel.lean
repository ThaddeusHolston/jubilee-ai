import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# V8-M32 • Signed, continuous-time, two-wall delayed viability

Unit mass, free motion, one engagement d ∈ [0,T]. The pre-engagement input is
the entire ball of net impulses of rate A. The subsequent load and command
have rates D and U, with b = U - D positive. All clocks run in real time.
The load impulse through the current instant is observed exactly. A single
brake, parameterized by engagement speed, acts on both walls and holds at rest.

The lower bound even permits commands with advance knowledge. The upper
bound uses instantaneous matched cancellation. No renewed latency, contact
reset, energy cap, drag, or restriction to a known pending command is imposed.
Impulses and interval integrals are the model primitives.
-/

set_option autoImplicit false
noncomputable section
namespace JubileeV8.M32

abbrev Signal := ℝ → ℝ

/-- Cumulative change in velocity since the phase began, with bounded increments. -/
structure Budget (k : ℝ) (f : Signal) : Prop where
  cont : Continuous f
  zero : f 0 = 0
  rate : ∀ s t : ℝ, 0 ≤ s → s ≤ t → |f t - f s| ≤ k * (t - s)

variable {q v A D U b T H d s t : ℝ} {f g c : Signal}

private theorem Budget.edge (p : Budget A f) (ht : 0 ≤ t) :
    - (A*t) ≤ f t ∧ f t ≤ A*t := by
  simpa [p.zero] using abs_le.mp (p.rate 0 t le_rfl ht)

private theorem Budget.flip (p : Budget A f) : Budget A (-f) := by
  refine ⟨p.cont.neg, by simp [p.zero], ?_⟩
  intro x y hx hy
  simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using p.rate x y hx hy

def line (k : ℝ) : Signal := fun x => k*x

private theorem straight (ha : 0 ≤ A) : Budget A (line A) := by
  refine ⟨by unfold line; fun_prop, mul_zero _, ?_⟩
  intro x y _ hxy
  unfold line
  rw [← mul_sub, abs_of_nonneg (mul_nonneg ha (sub_nonneg.mpr hxy))]

/-- Position on the pending clock. -/
def coast (q v : ℝ) (f : Signal) (t : ℝ) :=
  q + ∫ x in (0 : ℝ)..t, (v + f x)

/-- Position on the active clock, measured from engagement. -/
def after (q v d : ℝ) (f g c : Signal) (t : ℝ) :=
  coast q v f d + ∫ x in (0 : ℝ)..t, (v + f d + g x + c x)

def drift (q v A t : ℝ) := q + v*t + A*t^2/2
def room (v b : ℝ) := (max v 0)^2 / (2*b)
/-- F for a state already oriented toward the chosen wall. -/
def face (q v A b T : ℝ) := max q (drift q v A T + room (v+A*T) b)
/-- R is the larger of F for (q,v) and F for (-q,-v). -/
def radius (q v A b T : ℝ) := max (face q v A b T) (face (-q) (-v) A b T)

def turn (V b : ℝ) := max V 0 / b

abbrev Policy := ℝ → Signal → Signal

/-- Nonanticipation in the observed load impulse at fixed engagement speed. -/
def Causal (P : Policy) :=
  ∀ (V : ℝ) (g k : Signal) (t : ℝ), 0 ≤ t →
    (∀ x, 0 ≤ x → x ≤ t → g x = k x) → P V g t = P V k t

def Legal (D U : ℝ) (P : Policy) : Prop :=
  Causal P ∧ ∀ V g, Budget D g → Budget U (P V g)

def Safe (q v A D T H : ℝ) (P : Policy) : Prop :=
  ∀ d, 0 ≤ d → d ≤ T → ∀ f g, Budget A f → Budget D g →
    (∀ s, 0 ≤ s → s ≤ d → |coast q v f s| ≤ H) ∧
    ∀ t, 0 ≤ t → |after q v d f g (P (v+f d) g) t| ≤ H

def Viable (q v A D U T H : ℝ) : Prop :=
  ∃ P, Legal D U P ∧ Safe q v A D T H P

theorem initial_le_radius (q v A b T : ℝ) : |q| ≤ radius q v A b T := by
  rw [abs_eq_max_neg]
  exact max_le_max (le_max_left _ _) (le_max_left _ _)

theorem radius_reflection (q v A b T : ℝ) :
    radius (-q) (-v) A b T = radius q v A b T := by
  simp only [radius, neg_neg, max_comm]

/-! ## Delay comparison and the remaining countdown -/

private theorem linearArea (x a u : ℝ) :
    (∫ y in (0 : ℝ)..u, (x+a*y)) = x*u+a*u^2/2 := by
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => x) (g := fun y => a*y)
    (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul continuous_id').intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_id]
  ring

private theorem preExact (q v A T : ℝ) : coast q v (line A) T = drift q v A T := by
  unfold coast line drift
  rw [linearArea]
  ring

private theorem preBound (p : Budget A f) (hd : 0 ≤ d) :
    coast q v f d ≤ drift q v A d := by
  rw [← preExact]
  exact add_le_add_right (intervalIntegral.integral_mono_on hd
    ((continuous_const.add p.cont).intervalIntegrable _ _)
    ((continuous_const.add (continuous_const.mul continuous_id')).intervalIntegrable _ _)
    (fun x hx => add_le_add_right (p.edge hx.1).2 _)) _

private theorem reflectPre (q v d : ℝ) (f : Signal) :
    coast (-q) (-v) (-f) d = -coast q v f d := by
  unfold coast
  simp only [Pi.neg_apply, ← neg_add, intervalIntegral.integral_neg]

private theorem reflectPost (q v d : ℝ) (f g c : Signal) (t : ℝ) :
    after (-q) (-v) d (-f) (-g) (-c) t = -after q v d f g c t := by
  unfold after
  rw [reflectPre]
  simp only [Pi.neg_apply, ← neg_add, intervalIntegral.integral_neg]

private theorem roomMono {x y : ℝ} (h : x ≤ y) (hb : 0 < b) : room x b ≤ room y b := by
  unfold room
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) _

/-- The endpoint comparison needs a separate case for motion away from a wall. -/
private theorem faceBound (ha : 0 ≤ A) (hb : 0 < b) (hd : 0 ≤ d) (ht : d ≤ T) :
    drift q v A d + room (v+A*d) b ≤ face q v A b T := by
  unfold face
  rcases le_total (v+A*d) 0 with h|h
  · apply le_max_of_le_left
    rw [room, max_eq_right h, zero_pow (by decide : 2 ≠ 0), zero_div]
    unfold drift
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hd, mul_nonneg ha (sq_nonneg d)]
  · apply le_max_of_le_right
    have hdiff : 0 ≤ T-d := sub_nonneg.mpr ht
    have he : v+A*d ≤ v+A*T := by nlinarith
    apply add_le_add
    · unfold drift
      nlinarith [mul_nonneg h hdiff, mul_nonneg ha (sq_nonneg (T-d))]
    · exact roomMono he hb

theorem radius_delay_mono (ha : 0 ≤ A) (hb : 0 < b) (hd : 0 ≤ d) (ht : d ≤ T) :
    radius q v A b d ≤ radius q v A b T :=
  max_le_max (max_le (le_max_left _ _) (faceBound ha hb hd ht))
    (max_le (le_max_left _ _) (faceBound ha hb hd ht))

private theorem remaining (ha : 0 ≤ A) (hb : 0 < b) (hd : 0 ≤ d) (ht : d ≤ T)
    (p : Budget A f) :
    face (coast q v f d) (v+f d) A b (T-d) ≤ face q v A b T := by
  have pre := preBound (q := q) (v := v) p hd
  have e := (p.edge hd).2
  apply max_le
  · exact pre.trans ((le_add_of_nonneg_right (show 0 ≤ room (v+A*d) b by
      unfold room; positivity)).trans (faceBound ha hb hd ht))
  · apply le_max_of_le_right
    apply add_le_add _ (roomMono (by linarith) hb)
    unfold drift at *
    nlinarith [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr ht)]

theorem countdown_invariant (ha : 0 ≤ A) (hb : 0 < b) (hd : 0 ≤ d) (ht : d ≤ T)
    (p : Budget A f) :
    radius (coast q v f d) (v+f d) A b (T-d) ≤ radius q v A b T := by
  have m := remaining (q := -q) (v := -v) ha hb hd ht p.flip
  rw [reflectPre, Pi.neg_apply, ← neg_add] at m
  exact max_le_max (remaining ha hb hd ht p) m

/-! ## A shared causal brake and the exact stopping integral -/

def residual (V b x : ℝ) := max (V-b*x) 0 - max (-V-b*x) 0
def brake (b V : ℝ) (g : Signal) : Signal := fun x => residual V b x - V - g x

private theorem slopePos (hb : 0 < b) (hst : s ≤ t) (V : ℝ) :
    0 ≤ max (V-b*s) 0 - max (V-b*t) 0 ∧
    max (V-b*s) 0 - max (V-b*t) 0 ≤ b*(t-s) := by
  have h := mul_le_mul_of_nonneg_left hst hb.le
  refine ⟨sub_nonneg.mpr (max_le_max (by linarith) le_rfl), ?_⟩
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left (V-b*t) 0]) (by linarith [le_max_right (V-b*t) 0])

theorem brake_budget (hb : 0 < b) (p : Budget D g) (V : ℝ) :
    Budget (b+D) (brake b V g) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (show Continuous (fun x => residual V b x - V) by unfold residual; fun_prop).sub p.cont
  · simp only [brake, residual, mul_zero, sub_zero, p.zero]
    rcases le_total 0 V with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · intro x y hx hxy
    have h := abs_le.mp (p.rate x y hx hxy)
    have h1 := slopePos hb hxy V
    have h2 := slopePos hb hxy (-V)
    unfold brake residual
    apply abs_le.mpr
    constructor <;> linarith

theorem brake_causal (b : ℝ) : Causal (brake b) := by
  intro V g k t ht h
  unfold brake
  rw [h t ht le_rfl]

private theorem brakeFlip (b V : ℝ) (g : Signal) :
    brake b (-V) (-g) = -brake b V g := by
  funext x
  simp only [brake, residual, Pi.neg_apply, neg_neg]
  ring

theorem closed_speed (V b : ℝ) (g : Signal) :
    (fun x => V + g x + brake b V g x) = residual V b := by
  funext x
  unfold brake
  ring

private theorem turnArea (hb : 0 < b) (V : ℝ) :
    (∫ x in (0 : ℝ)..turn V b, (V+(-b)*x)) = room V b := by
  rw [linearArea]
  unfold room turn
  rcases le_total 0 V with h|h
  · rw [max_eq_left h]; field_simp; ring
  · rw [max_eq_right h]; ring

/-- Spent plus remaining positive area is constant, including across the stop. -/
theorem triangle_balance (hb : 0 < b) (ht : 0 ≤ t) (V : ℝ) :
    (∫ x in (0 : ℝ)..t, max (V-b*x) 0) + room (V-b*t) b = room V b := by
  let z := fun x : ℝ => max (V-b*x) 0
  have hz : Continuous z := by unfold z; fun_prop
  have early (s : ℝ) (hs : 0 ≤ s) (e : 0 ≤ V-b*s) :
      (∫ x in (0 : ℝ)..s, z x) = ∫ x in (0 : ℝ)..s, (V+(-b)*x) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hs]
    intro x hx
    unfold z
    rw [max_eq_left (by linarith [mul_le_mul_of_nonneg_left hx.2 hb.le] : 0 ≤ V-b*x)]
    ring
  change (∫ x in (0 : ℝ)..t, z x) + _ = _
  rcases le_total 0 (V-b*t) with h|h
  · have hv : 0 ≤ V := by linarith [mul_nonneg hb.le ht]
    rw [early t ht h, linearArea, room, room, max_eq_left h, max_eq_left hv]
    field_simp
    ring
  · let r := turn V b
    have hr : 0 ≤ r := div_nonneg (le_max_right _ _) hb.le
    have he : b*r = max V 0 := by unfold r turn; field_simp
    have hrt : r ≤ t := by
      apply (div_le_iff₀ hb).mpr
      exact max_le (by linarith) (by positivity)
    have head : (∫ x in (0 : ℝ)..r, z x) = room V b := by
      rcases le_total 0 V with hv|hv
      · rw [early r hr (by rw [he, max_eq_left hv]; linarith)]
        exact turnArea hb V
      · simp [r, turn, room, max_eq_right hv]
    have tail : (∫ x in r..t, z x) = ∫ _ in r..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hrt]
      intro x hx
      exact max_eq_right (by
        linarith [le_max_left V (0 : ℝ), mul_le_mul_of_nonneg_left hx.1 hb.le] : V-b*x ≤ 0)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hz.intervalIntegrable 0 r)
      (hz.intervalIntegrable r t), head, tail]
    simp [room, max_eq_right h]

/-- Closed form used by the runtime. No time discretization is involved. -/
theorem brake_position (hb : 0 < b) (ht : 0 ≤ t) (q v d : ℝ) (f g : Signal) :
    after q v d f g (brake b (v+f d) g) t =
      coast q v f d + (room (v+f d) b - room (v+f d-b*t) b) -
        (room (-(v+f d)) b - room (-(v+f d)-b*t) b) := by
  unfold after
  rw [closed_speed]
  let V := v+f d
  have ci (W : ℝ) : Continuous (fun x : ℝ => max (W-b*x) 0) := by fun_prop
  unfold residual
  rw [intervalIntegral.integral_sub ((ci V).intervalIntegrable _ _)
    ((ci (-V)).intervalIntegrable _ _)]
  linarith only [triangle_balance hb ht (v+f d), triangle_balance hb ht (-(v+f d))]

/-- At and after the stopping time the speed vanishes and the position is fixed. -/
theorem brake_and_hold (hb : 0 < b) (q v d : ℝ) (f g : Signal)
    (late : |v+f d| / b ≤ t) :
    residual (v+f d) b t = 0 ∧
    after q v d f g (brake b (v+f d) g) t =
      coast q v f d + room (v+f d) b - room (-(v+f d)) b := by
  have ht := (div_nonneg (abs_nonneg _) hb.le).trans late
  have h := (div_le_iff₀ hb).mp late
  have hp : v+f d-b*t ≤ 0 := by linarith [le_abs_self (v+f d)]
  have hm : -(v+f d)-b*t ≤ 0 := by linarith [neg_le_abs (v+f d)]
  rw [brake_position hb ht]
  simp only [residual, room, max_eq_right hp, max_eq_right hm]
  simp

private theorem zeroFace (hb : 0 < b) (q v A : ℝ) :
    face q v A b 0 = q + room v b := by
  have hn : 0 ≤ room v b := by unfold room; positivity
  simp [face, drift, max_eq_right (le_add_of_nonneg_right hn : q ≤ q + room v b)]

private theorem activeFace (hb : 0 < b) (ht : 0 ≤ t) (q v A d : ℝ) (f g : Signal) :
    face (after q v d f g (brake b (v+f d) g) t)
      (residual (v+f d) b t) A b 0 ≤ face (coast q v f d) (v+f d) A b 0 := by
  rw [zeroFace hb, zeroFace hb, brake_position hb ht]
  let V := v+f d
  have e : room (residual V b t) b ≤ room (V-b*t) b := by
    apply le_trans (roomMono (sub_le_self _ (le_max_right _ _)) hb)
    simp [room]
  have neg : room (-V-b*t) b ≤ room (-V) b :=
    roomMono (sub_le_self _ (mul_nonneg hb.le ht)) hb
  dsimp only [V] at e neg
  linarith only [e, neg]

/-- Once engaged, the zero-delay radius never exceeds its value at engagement. -/
theorem active_invariant (hb : 0 < b) (ht : 0 ≤ t) (q v A d : ℝ) (f g : Signal) :
    radius (after q v d f g (brake b (v+f d) g) t)
      (residual (v+f d) b t) A b 0 ≤ radius (coast q v f d) (v+f d) A b 0 := by
  have m := activeFace hb ht (-q) (-v) A d (-f) (-g)
  have e (x : ℝ) : residual (-x) b t = -residual x b t := by
    simp only [residual,neg_neg]
    ring
  rw [Pi.neg_apply, ← neg_add, brakeFlip, reflectPost, e, reflectPre] at m
  exact max_le_max (activeFace hb ht q v A d f g) m

theorem countdown_and_active_invariants (ha : 0 ≤ A) (hb : 0 < b)
    (hd : 0 ≤ d) (ht : d ≤ T) (p : Budget A f) (g : Signal) :
    (∀ s, 0 ≤ s → s ≤ d →
      radius (coast q v f s) (v+f s) A b (T-s) ≤ radius q v A b T) ∧
    ∀ t, 0 ≤ t → radius (after q v d f g (brake b (v+f d) g) t)
      (residual (v+f d) b t) A b 0 ≤ radius q v A b T := by
  refine ⟨fun _ hs hsd => countdown_invariant ha hb hs (hsd.trans ht) p, ?_⟩
  intro x hx
  exact (active_invariant hb hx q v A d f g).trans
    ((radius_delay_mono ha hb le_rfl (sub_nonneg.mpr ht)).trans (countdown_invariant ha hb hd ht p))

/-- The same legal policy works for all entry states with the certified radius. -/
theorem shared_causal_brake_safe (ha : 0 ≤ A) (hu : D < U)
    (ok : radius q v A (U-D) T ≤ H) :
    Legal D U (brake (U-D)) ∧ Safe q v A D T H (brake (U-D)) := by
  have hb := sub_pos.mpr hu
  refine ⟨⟨brake_causal _, fun V _ h => ?_⟩, ?_⟩
  · simpa only [sub_add_cancel] using brake_budget hb h V
  intro d hd ht f g p _
  obtain ⟨pre, post⟩ := countdown_and_active_invariants (q := q) (v := v) ha hb hd ht p g
  exact ⟨fun s hs hsd => (initial_le_radius ..).trans ((pre s hs hsd).trans ok),
    fun t h => (initial_le_radius ..).trans ((post t h).trans ok)⟩

theorem shared_brake (ha : 0 ≤ A) (hu : D < U)
    (ok : radius q v A (U-D) T ≤ H) : Viable q v A D U T H :=
  ⟨brake (U-D), shared_causal_brake_safe ha hu ok⟩

/-! ## The converse and equality on a tight outward arc -/

/-- Under a constant outward load, even a command chosen in hindsight
cannot reduce displacement below the braking triangle at the test time. -/
theorem outward_peak_lower (hu : D < U) (p : Budget U c) (q v A T : ℝ) :
    drift q v A T + room (v+A*T) (U-D) ≤
      after q v T (line A) (line D) c (turn (v+A*T) (U-D)) := by
  have hb := sub_pos.mpr hu
  have hr : 0 ≤ turn (v+A*T) (U-D) := div_nonneg (le_max_right _ _) hb.le
  rw [after, preExact, ← turnArea hb]
  apply add_le_add_right
  apply intervalIntegral.integral_mono_on hr
    ((continuous_const.add (continuous_const.mul continuous_id')).intervalIntegrable _ _)
    (((continuous_const.add (continuous_const.mul continuous_id')).add p.cont).intervalIntegrable _ _)
  intro x hx
  change v+A*T + (-(U-D))*x ≤ v+A*T + D*x + c x
  linarith [(p.edge hx.1).1]

/-- Rigidity in outward coordinates. If the tight stopping position is respected,
the entire command impulse up to the stop is the maximum braking line. -/
theorem tight_face_braking_rigidity (hu : D < U) (p : Budget U c)
    (moving : 0 < v+A*T)
    (tight : after q v T (line A) (line D) c (turn (v+A*T) (U-D)) ≤
      drift q v A T + room (v+A*T) (U-D)) :
    ∀ s, 0 ≤ s → s ≤ turn (v+A*T) (U-D) → c s = -(U*s) := by
  have hb := sub_pos.mpr hu
  have hr : 0 < turn (v+A*T) (U-D) :=
    div_pos (lt_of_lt_of_le moving (le_max_left _ _)) hb
  intro x hx hxr
  by_contra ne
  have lt := lt_of_le_of_ne (p.edge hx).1 (Ne.symm ne)
  let low : Signal := fun y => v+A*T + (-(U-D))*y
  let run : Signal := fun y => v+line A T + line D y + c y
  have hl : Continuous low := by unfold low; fun_prop
  have hf : Continuous run :=
    (continuous_const.add (continuous_const.mul continuous_id')).add p.cont
  have strict : (∫ y in (0 : ℝ)..turn (v+A*T) (U-D), low y) <
      ∫ y in (0 : ℝ)..turn (v+A*T) (U-D), run y := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hr hl.continuousOn hf.continuousOn
    · intro y hy
      unfold low run line
      linarith [(p.edge hy.1.le).1]
    · refine ⟨x, ⟨hx, hxr⟩, ?_⟩
      unfold low run line
      linarith
  unfold low run at strict
  rw [turnArea hb] at strict
  rw [after, preExact] at tight
  exact (not_lt_of_ge tight) (add_lt_add_right strict _)

def worstSign (q v A b T : ℝ) : ℝ :=
  if face (-q) (-v) A b T ≤ face q v A b T then 1 else -1

def push (σ k : ℝ) : Signal := fun x => σ * line k x

private theorem push_neg (k : ℝ) : push (-1) k = -line k := by
  funext x
  simp [push]

/-- Sign, inputs and time are fixed before the universal command quantifier. -/
structure Attack (q v A D U T σ : ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  pending : Budget A (push σ A)
  load : Budget D (push σ D)
  clock : 0 ≤ turn (σ*v+A*T) (U-D)
  lower : ∀ c, Budget U c → radius q v A (U-D) T ≤
    max (σ*q) (σ * after q v T (push σ A) (push σ D) c (turn (σ*v+A*T) (U-D)))

theorem common_attack (ha : 0 ≤ A) (hD : 0 ≤ D) (hu : D < U) (q v T : ℝ) :
    Attack q v A D U T (worstSign q v A (U-D) T) := by
  have hb := sub_pos.mpr hu
  have pos (x : ℝ) : 0 ≤ turn x (U-D) := div_nonneg (le_max_right _ _) hb.le
  have one (k : ℝ) : push 1 k = line k := by funext x; simp [push]
  unfold worstSign
  split
  next h =>
    refine ⟨Or.inl rfl, by rw [one]; exact straight ha, by rw [one]; exact straight hD, pos _, ?_⟩
    intro C hc
    rw [radius, max_eq_left h, face, one A, one D, one_mul, one_mul, one_mul]
    exact max_le_max le_rfl (outward_peak_lower hu hc q v A T)
  next h =>
    refine ⟨Or.inr rfl, ?_, ?_, pos _, ?_⟩
    · rw [push_neg]; exact (straight ha).flip
    · rw [push_neg]; exact (straight hD).flip
    intro C hc
    rw [radius, max_eq_right (le_of_not_ge h), face, push_neg, push_neg,
      neg_one_mul, neg_one_mul, neg_one_mul]
    have e := reflectPost q v T (-line A) (-line D) C (turn (-v+A*T) (U-D))
    rw [neg_neg, neg_neg] at e
    rw [← e]
    exact max_le_max le_rfl (outward_peak_lower hu hc.flip (-q) (-v) A T)

private theorem oriented_le {σ : ℝ} (hs : σ = 1 ∨ σ = -1) (x : ℝ) : σ*x ≤ |x| := by
  rcases hs with rfl|rfl
  · rw [one_mul]; exact le_abs_self x
  · rw [neg_one_mul]; exact neg_le_abs x

/-- From a physically safe start the signed excess occurs on the active clock. -/
theorem forced_margin {eps : ℝ} (ha : 0 ≤ A) (hD : 0 ≤ D) (hu : D < U)
    (inside : |q| ≤ H) (hp : 0 < eps) (bad : H+eps ≤ radius q v A (U-D) T) :
    ∃ σ, Attack q v A D U T σ ∧ ∀ c, Budget U c →
      H+eps ≤ σ * after q v T (push σ A) (push σ D) c (turn (σ*v+A*T) (U-D)) := by
  have a := common_attack ha hD hu q v T
  refine ⟨_, a, fun C hc => ?_⟩
  rcases le_max_iff.mp (bad.trans (a.lower C hc)) with h|h
  · exact False.elim ((not_lt_of_ge (h.trans ((oriented_le a.sign q).trans inside)))
      (lt_add_of_pos_right _ hp))
  · exact h

/-- Free position on the absolute clock. The two formulas agree at engagement. -/
def position (q v d : ℝ) (f g c : Signal) (x : ℝ) : ℝ :=
  if x < d then coast q v f x else after q v d f g c (x-d)

/-- One constant signed pair, full delay and one absolute observation time,
even when the initial position itself accounts for the entire excess. -/
theorem common_worst_disturbance_forced_margin {eps : ℝ}
    (ha : 0 ≤ A) (hD : 0 ≤ D) (hu : D < U) (hT : 0 ≤ T)
    (hp : 0 < eps) (bad : H+eps ≤ radius q v A (U-D) T) :
    ∃ σ τ, Attack q v A D U T σ ∧ 0 ≤ τ ∧
      (τ = 0 ∧ H < |q| ∨ τ = T + turn (σ*v+A*T) (U-D)) ∧
      ∀ c, Budget U c → H+eps ≤ |position q v T (push σ A) (push σ D) c τ| := by
  let σ := worstSign q v A (U-D) T
  have a : Attack q v A D U T σ := common_attack ha hD hu q v T
  by_cases h : H+eps ≤ |q|
  · refine ⟨σ, 0, a, le_rfl, Or.inl ⟨rfl, (lt_add_of_pos_right H hp).trans_le h⟩, fun C _ => ?_⟩
    rcases hT.eq_or_lt with eq|lt
    · subst T
      simpa [position, after, coast] using h
    · simpa [position, lt, coast] using h
  · let r := turn (σ*v+A*T) (U-D)
    have hr : 0 ≤ r := a.clock
    refine ⟨σ, T+r, a, add_nonneg hT hr, Or.inr rfl, fun C hc => ?_⟩
    rw [position, ite_eq_right (not_lt.mpr (le_add_of_nonneg_right hr)), add_sub_cancel_left]
    rcases le_max_iff.mp (bad.trans (a.lower C hc)) with e|e
    · exact False.elim (h (e.trans (oriented_le a.sign q)))
    · exact e.trans (oriented_le a.sign _)

/-! ## Attained value and exact entry -/

theorem two_wall_exact_entry_iff (ha : 0 ≤ A) (hD : 0 ≤ D) (hu : D < U) (hT : 0 ≤ T) :
    Viable q v A D U T H ↔ radius q v A (U-D) T ≤ H := by
  refine ⟨?_, shared_brake ha hu⟩
  rintro ⟨P, legal, safe⟩
  let σ := worstSign q v A (U-D) T
  have a : Attack q v A D U T σ := common_attack ha hD hu q v T
  obtain ⟨pre, post⟩ := safe T hT le_rfl _ _ a.pending a.load
  have hq : |q| ≤ H := by simpa [coast] using pre 0 le_rfl hT
  exact (a.lower _ (legal.2 (v+push σ A T) _ a.load)).trans
    (max_le ((oriented_le a.sign _).trans hq) ((oriented_le a.sign _).trans (post _ a.clock)))

/-- Same interface in terms of the residual authority b. -/
theorem exact_entry (ha : 0 ≤ A) (hD : 0 ≤ D) (hb : 0 < b) (hT : 0 ≤ T) :
    Viable q v A D (b+D) T H ↔ radius q v A b T ≤ H := by
  simpa only [add_sub_cancel_right] using
    (two_wall_exact_entry_iff (q := q) (v := v) (H := H) ha hD (lt_add_of_pos_left D hb) hT)

theorem least_viable_radius (ha : 0 ≤ A) (hD : 0 ≤ D) (hu : D < U) (hT : 0 ≤ T) (q v : ℝ) :
    IsLeast {h | Viable q v A D U T h} (radius q v A (U-D) T) :=
  ⟨shared_brake ha hu le_rfl, fun _ h => (two_wall_exact_entry_iff ha hD hu hT).mp h⟩

theorem unique_viable_threshold (ha : 0 ≤ A) (hD : 0 ≤ D) (hu : D < U) (hT : 0 ≤ T)
    (q v : ℝ) : ∃! r, ∀ h, Viable q v A D U T h ↔ r ≤ h := by
  refine ⟨_, fun _ => two_wall_exact_entry_iff ha hD hu hT, fun r dec => ?_⟩
  have least := least_viable_radius ha hD hu hT q v
  exact le_antisymm ((dec _).mp least.1) (least.2 ((dec r).mpr le_rfl))

/-- At the common test, the brake and the maximizing input pair attain the value.
The initial observation covers the inward case. -/
theorem saddle_point (ha : 0 ≤ A) (hD : 0 ≤ D) (hu : D < U) (hT : 0 ≤ T)
    (q v : ℝ) :
    ∃ σ, Attack q v A D U T σ ∧
      max |q| |after q v T (push σ A) (push σ D)
        (brake (U-D) (v+push σ A T) (push σ D)) (turn (σ*v+A*T) (U-D))| =
          radius q v A (U-D) T := by
  let σ := worstSign q v A (U-D) T
  have a : Attack q v A D U T σ := common_attack ha hD hu q v T
  obtain ⟨legal, safe⟩ := shared_causal_brake_safe (q := q) (v := v) (T := T) ha hu le_rfl
  refine ⟨σ, a, le_antisymm ?_ ?_⟩
  · exact max_le (initial_le_radius ..) ((safe T hT le_rfl _ _ a.pending a.load).2 _ a.clock)
  · exact (a.lower _ (legal.2 (v+push σ A T) _ a.load)).trans
      (max_le_max (oriented_le a.sign _) (oriented_le a.sign _))

/-! ## Realizations and obstructions -/

theorem right_wall_witness :
    radius (1/2) 1 2 5 (1/50) = 7857/12500 ∧
    worstSign (1/2) 1 2 5 (1/50) = 1 ∧
    Viable (1/2) 1 2 1 6 (1/50) (7857/12500) ∧
    ¬ Viable (1/2) 1 2 1 6 (1/50) (7857/12500-1/1000) := by
  rw [two_wall_exact_entry_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      two_wall_exact_entry_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [radius, worstSign, face, drift, room, max_def]

/-- Initial velocity points away from the maximizing (left) wall. -/
theorem reversal_witness :
    radius (-1) (1/4) 2 2 1 = 161/64 ∧
    worstSign (-1) (1/4) 2 2 1 = -1 ∧
    Viable (-1) (1/4) 2 1 3 1 (161/64) ∧ ¬ Viable (-1) (1/4) 2 1 3 1 2 := by
  rw [two_wall_exact_entry_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      two_wall_exact_entry_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [radius, worstSign, face, drift, room, max_def]

/-- A coasting queue leaves only a unit disturbance. Giving the adversary
another unit of stale drive enlarges the input set strictly. -/
theorem loose_queue_countermodel :
    (∀ F, Budget 1 F → Budget 2 F) ∧ Budget 2 (line 2) ∧ ¬ Budget 1 (line 2) ∧
    radius 0 1 1 2 (1/2) = 19/16 ∧ radius 0 1 2 2 (1/2) = 7/4 ∧
    Viable 0 1 1 1 3 (1/2) (5/4) ∧ ¬ Viable 0 1 2 1 3 (1/2) (5/4) := by
  refine ⟨?_, straight (by norm_num), ?_, ?_⟩
  · intro F h
    exact ⟨h.cont, h.zero, fun x y hx hy => (h.rate x y hx hy).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hy))⟩
  · intro h
    have bad := (h.edge (show (0 : ℝ) ≤ 1 by norm_num)).2
    norm_num [line] at bad
  · rw [two_wall_exact_entry_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        two_wall_exact_entry_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radius, face, drift, room, max_def]

/-- The reachable engagement state is safe on the active slice. Imposing
a fresh full latency there changes the game and destroys viability. -/
theorem delay_restart_countermodel :
    Viable 0 1 0 0 1 1 (3/2) ∧ Budget 0 (line 0) ∧
    coast 0 1 (line 0) 1 = 1 ∧ 1 + line 0 1 = 1 ∧
    radius 1 1 0 1 0 = 3/2 ∧ radius 1 1 0 1 1 = 5/2 ∧
    Viable 1 1 0 0 1 0 (3/2) ∧ ¬ Viable 1 1 0 0 1 1 (3/2) := by
  rw [preExact, two_wall_exact_entry_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      two_wall_exact_entry_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      two_wall_exact_entry_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [radius, face, drift, room, line, max_def]
  exact straight le_rfl

theorem loose_queue_and_delay_restart_countermodels :
    (Viable 0 1 1 1 3 (1/2) (5/4) ∧ ¬ Viable 0 1 2 1 3 (1/2) (5/4)) ∧
    (Viable 0 1 0 0 1 1 (3/2) ∧ coast 0 1 (line 0) 1 = 1 ∧
      Viable 1 1 0 0 1 0 (3/2) ∧ ¬ Viable 1 1 0 0 1 1 (3/2)) := by
  obtain ⟨_, _, _, _, _, h⟩ := loose_queue_countermodel
  obtain ⟨start, _, reach, _, _, _, active⟩ := delay_restart_countermodel
  exact ⟨h, start, reach, active⟩

/-- With equal rates U = D = 1 a positive speed cannot be stopped
against the adverse load, for any finite wall. -/
theorem zero_authority_obstruction (H : ℝ) : ¬ Viable 0 1 0 1 1 0 H := by
  rintro ⟨P, legal, safe⟩
  let C := P (1 + line 0 0) (line 1)
  have p : Budget 1 C := legal.2 _ _ (straight (by norm_num))
  let r := |H|+1
  have hr : 0 ≤ r := by unfold r; positivity
  have hit := (safe 0 le_rfl le_rfl _ _ (straight le_rfl) (straight (by norm_num))).2 r hr
  have low : (∫ _ in (0 : ℝ)..r, (1 : ℝ)) ≤
      ∫ x in (0 : ℝ)..r, (1 + line 0 0 + line 1 x + C x) := by
    apply intervalIntegral.integral_mono_on hr (continuous_const.intervalIntegrable _ _)
      (((continuous_const.add (continuous_const.mul continuous_id')).add p.cont).intervalIntegrable _ _)
    intro x hx
    change 1 ≤ 1 + 0*0 + 1*x + C x
    linarith [(p.edge hx.1).1]
  have too : r ≤ after 0 1 0 (line 0) (line 1) C r := by
    simpa only [after, coast, intervalIntegral.integral_same, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, zero_add] using low
  have fin : r ≤ H := too.trans ((le_abs_self _).trans hit)
  exact (not_lt_of_ge fin) (lt_of_le_of_lt (le_abs_self H) (lt_add_of_pos_right _ one_pos))

/-- A fixed open-loop command cannot in general replace the shared policy.
At rest with D = 1 and U = 2, opposite loads split positions by four at t = 2. -/
theorem open_loop_obstruction :
    Viable 0 0 0 1 2 0 1 ∧
    ∀ c, Budget 2 c → ∃ g, Budget 1 g ∧ 1 < |after 0 0 0 (line 0) g c 2| := by
  constructor
  · rw [two_wall_exact_entry_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radius, face, drift, room]
  intro C p
  have shift (k : ℝ) : after 0 0 0 (line 0) (line k) C 2 =
      2*k + ∫ x in (0 : ℝ)..2, C x := by
    unfold after coast line
    rw [intervalIntegral.integral_same, intervalIntegral.integral_add
      (f := fun x : ℝ => 0 + 0*0 + k*x) (g := C)
      ((continuous_const.add (continuous_const.mul continuous_id')).intervalIntegrable _ _)
      (p.cont.intervalIntegrable _ _), linearArea]
    ring
  have pos : Budget 1 (line 1) := straight (by norm_num)
  have neg : Budget 1 (line (-1)) := by
    have eq : line (-1) = -line 1 := by funext x; simp [line]
    rw [eq]
    exact pos.flip
  by_contra! h
  have high := (abs_le.mp (h _ pos)).2
  have low := (abs_le.mp (h _ neg)).1
  rw [shift] at high low
  linarith

end JubileeV8.M32
end

#print axioms JubileeV8.M32.initial_le_radius
#print axioms JubileeV8.M32.radius_reflection
#print axioms JubileeV8.M32.radius_delay_mono
#print axioms JubileeV8.M32.countdown_invariant
#print axioms JubileeV8.M32.brake_budget
#print axioms JubileeV8.M32.brake_causal
#print axioms JubileeV8.M32.closed_speed
#print axioms JubileeV8.M32.triangle_balance
#print axioms JubileeV8.M32.brake_position
#print axioms JubileeV8.M32.brake_and_hold
#print axioms JubileeV8.M32.active_invariant
#print axioms JubileeV8.M32.countdown_and_active_invariants
#print axioms JubileeV8.M32.shared_causal_brake_safe
#print axioms JubileeV8.M32.shared_brake
#print axioms JubileeV8.M32.outward_peak_lower
#print axioms JubileeV8.M32.tight_face_braking_rigidity
#print axioms JubileeV8.M32.common_attack
#print axioms JubileeV8.M32.forced_margin
#print axioms JubileeV8.M32.common_worst_disturbance_forced_margin
#print axioms JubileeV8.M32.two_wall_exact_entry_iff
#print axioms JubileeV8.M32.exact_entry
#print axioms JubileeV8.M32.least_viable_radius
#print axioms JubileeV8.M32.unique_viable_threshold
#print axioms JubileeV8.M32.saddle_point
#print axioms JubileeV8.M32.right_wall_witness
#print axioms JubileeV8.M32.reversal_witness
#print axioms JubileeV8.M32.loose_queue_countermodel
#print axioms JubileeV8.M32.delay_restart_countermodel
#print axioms JubileeV8.M32.loose_queue_and_delay_restart_countermodels
#print axioms JubileeV8.M32.zero_authority_obstruction
#print axioms JubileeV8.M32.open_loop_obstruction
