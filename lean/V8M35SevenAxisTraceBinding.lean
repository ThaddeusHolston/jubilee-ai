import Init

/-!
# V8-M35 — O6: single-trace 7-axis joint attainment binding

Jubilee AI v8.0, Stage-2 miner V8-M35 (Pillar O6). Pure `Init` backend, Lean 4.36.0.
No proof holes, no custom axioms, no compiler-trusted evaluation, no implementation overrides.

Stage 1 found the **separate-optima obstruction**: seven per-axis optimal systems do not, by
themselves, give one system that is optimal on all seven axes at once. This module closes that
gap for one explicit workload by putting every axis on **one** trace.

* **Part 0.** Counting floors used by the per-axis laws: pigeonhole, bit width, and the
  two-sided distortion law `n ≤ k (2r + 1)`.
* **Part 1.** The exact delayed viability kernel of the integer double integrator (the
  V8-C06 game, ported verbatim so this file stands alone). It discharges the viability axis.
* **Part 2.** The seven axes, the seven invariant laws, the per-axis sharp lower bounds
  `bound`, the per-axis achievability predicates `Achieves`, a floor theorem and an explicit
  attaining witness for every axis.
* **Part 3.** `JubileeV8Trace`: one state machine (`Ledger`, `step`, `run`) that tracks all
  seven performance coordinates and all seven invariant flags. Steps commute and are
  idempotent, so the final ledger and its digest do not depend on arrival order.
* **Part 4.** `one_trace_seven_bounds_joint`, `single_trace_invariants_preserved`,
  `joint_digest_hot_eq_cold_and_perm_invariant`, plus a second realizability witness.
* **Part 5.** Countermodels: `separate_optima_not_jointly_attainable` (a coupled world where
  every bound is attained separately and none jointly), the invariant-relaxation escape, and
  the coverage countermodel.

Scope (stated, not hidden): every axis is instantiated on **one fixed finite workload**. The
floors are proved for that workload only. Five axes use small stand-in problems (undo on an
8-cell store, 1-D codebook distortion, 8-route identification, a 0-DP release on an 11-point
path, 16-suspect blame). The wire axis uses the Binary32 separated-state count as an imported
number; its machine-distinguishability argument is not re-derived here. The invariant flags are
attestations carried by each certificate; their semantic content is gated, not re-proved.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace JubileeV8.M35

/-! ## Part 0 — counting floors -/

/-- **Pigeonhole.** An injective map `Fin n → Fin k` forces `n ≤ k`. -/
theorem pigeon {n k : Nat} (f : Fin n → Fin k) (h : ∀ x y, f x = f y → x = y) : n ≤ k := by
  have nd : ((List.finRange n).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp (fun {a b} ne he => ne (h a b he))
  have sub : (List.finRange n).map f ⊆ List.finRange k :=
    fun _ _ => List.mem_finRange _
  simpa using nd.length_le_of_subset sub

/-- **Width floor.** If `2^(b-1) < D`, every injective `w`-bit code for `D` states has `b ≤ w`. -/
theorem width_floor {D b w : Nat} (hb : 1 ≤ b) (hsep : 2 ^ (b - 1) < D)
    (f : Fin D → Fin (2 ^ w)) (inj : ∀ x y, f x = f y → x = y) : b ≤ w := by
  have hp := pigeon f inj
  refine Nat.le_of_not_lt fun hlt => ?_
  have hw := Nat.pow_le_pow_right (n := 2) (by decide) (show w ≤ b - 1 by omega)
  omega

/-- **Width attainment.** `D ≤ 2^w` gives an explicit injective `w`-bit code. -/
theorem inj_attain {D w : Nat} (h : D ≤ 2 ^ w) :
    ∃ f : Fin D → Fin (2 ^ w), ∀ x y, f x = f y → x = y :=
  ⟨fun x => Fin.castLE h x, fun x y e => by
    have hv : (Fin.castLE h x).val = (Fin.castLE h y).val := congrArg Fin.val e
    exact Fin.ext hv⟩

/-- Mixed-radix uniqueness: `m a + o = m b + p` with `o, p < m` forces `a = b` and `o = p`. -/
theorem mixed_radix_inj {m a b o p : Nat} (ho : o < m) (hp : p < m)
    (e : m * a + o = m * b + p) : a = b ∧ o = p := by
  have key : ∀ {a b o p : Nat}, o < m → m * a + o = m * b + p → ¬ a < b := by
    intro a b o p ho e hab
    have h := Nat.mul_le_mul (Nat.le_refl m) (show a + 1 ≤ b from hab)
    rw [Nat.mul_add, Nat.mul_one] at h
    generalize m * a = X at h e
    generalize m * b = Y at h e
    omega
  have h1 := key ho e
  have h2 := key hp e.symm
  have hab : a = b := by omega
  subst hab
  exact ⟨rfl, Nat.add_left_cancel e⟩

/-- **Distortion floor.** A codebook of `k` reconstructions with error at most `r` covers at
most `k (2r + 1)` inputs. -/
theorem distortion_floor {n k r : Nat} (enc : Fin n → Fin k) (dec : Fin k → Nat)
    (ok : ∀ x : Fin n, x.val ≤ dec (enc x) + r ∧ dec (enc x) ≤ x.val + r) :
    n ≤ k * (2 * r + 1) := by
  have off : ∀ x : Fin n, x.val + r - dec (enc x) < 2 * r + 1 := by
    intro x
    have := ok x
    omega
  have bound : ∀ x : Fin n,
      (2 * r + 1) * (enc x).val + (x.val + r - dec (enc x)) < k * (2 * r + 1) := by
    intro x
    have h1 := Nat.mul_le_mul (Nat.le_refl (2 * r + 1))
      (show (enc x).val + 1 ≤ k from (enc x).isLt)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 * r + 1) k] at h1
    have h2 := off x
    generalize (2 * r + 1) * (enc x).val = X at h1 ⊢
    generalize k * (2 * r + 1) = Y at h1 ⊢
    omega
  refine pigeon (fun x => ⟨(2 * r + 1) * (enc x).val + (x.val + r - dec (enc x)), bound x⟩) ?_
  intro x y e
  have ev : (2 * r + 1) * (enc x).val + (x.val + r - dec (enc x)) =
      (2 * r + 1) * (enc y).val + (y.val + r - dec (enc y)) := congrArg Fin.val e
  obtain ⟨h1, h2⟩ := mixed_radix_inj (off x) (off y) ev
  have hxy : enc x = enc y := Fin.ext h1
  have ox := ok x
  have oy := ok y
  rw [hxy] at h2 ox
  apply Fin.ext
  omega

/-- **Distortion achievability.** `n ≤ k (2r + 1)` yields an explicit codebook with error `≤ r`. -/
theorem distortion_achievable {n k r : Nat} (h : n ≤ k * (2 * r + 1)) :
    ∃ (enc : Fin n → Fin k) (dec : Fin k → Nat),
      ∀ x : Fin n, x.val ≤ dec (enc x) + r ∧ dec (enc x) ≤ x.val + r := by
  have hm : 0 < 2 * r + 1 := by omega
  refine ⟨fun x => ⟨x.val / (2 * r + 1), ?_⟩, fun c => (2 * r + 1) * c.val + r, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hm).2 (Nat.lt_of_lt_of_le x.isLt h)
  · intro x
    have dm := Nat.div_add_mod x.val (2 * r + 1)
    have ml := Nat.mod_lt x.val hm
    show x.val ≤ (2 * r + 1) * (x.val / (2 * r + 1)) + r + r ∧
      (2 * r + 1) * (x.val / (2 * r + 1)) + r ≤ x.val + r
    generalize (2 * r + 1) * (x.val / (2 * r + 1)) = X at dm ⊢
    generalize x.val % (2 * r + 1) = R at dm ml
    omega

/-- **Privacy-utility floor (0-DP on a path).** A release `M` that gives neighbouring inputs
`x, x+1` (for `x < 10`) the same output must answer every input in `0..10` with worst-case
absolute error at least `5`. -/
theorem privacy_floor {M : Nat → Int} {e : Nat} (hp : ∀ x, x < 10 → M x = M (x + 1))
    (ok : ∀ x : Nat, x ≤ 10 → (x : Int) ≤ M x + e ∧ M x ≤ (x : Int) + e) : 5 ≤ e := by
  have hc : ∀ x, x ≤ 10 → M x = M 0 := by
    intro x
    induction x with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      rw [← hp n (by omega)]
      exact ih (by omega)
  have h0 := ok 0 (by omega)
  have h10 := ok 10 (by omega)
  rw [hc 10 (by omega)] at h10
  omega

/-! ## Part 1 — exact delayed viability kernel (V8-C06 game, ported verbatim) -/

/-- State after `k` exact explicit-Euler steps of the integer double integrator. -/
def traj (q0 v0 : Int) (acc : Nat → Int) : Nat → Int × Int
  | 0 => (q0, v0)
  | k + 1 => ((traj q0 v0 acc k).1 + (traj q0 v0 acc k).2, (traj q0 v0 acc k).2 + acc k)

theorem traj_succ_fst (q0 v0 : Int) (acc : Nat → Int) (k : Nat) :
    (traj q0 v0 acc (k + 1)).1 = (traj q0 v0 acc k).1 + (traj q0 v0 acc k).2 := rfl

theorem traj_succ_snd (q0 v0 : Int) (acc : Nat → Int) (k : Nat) :
    (traj q0 v0 acc (k + 1)).2 = (traj q0 v0 acc k).2 + acc k := rfl

/-- **Comparison principle.** Larger accelerations and a larger initial state give a larger
position and velocity at every step. -/
theorem traj_mono {q0 v0 q1 v1 : Int} {a b : Nat → Int} (hq : q0 ≤ q1) (hv : v0 ≤ v1)
    (hab : ∀ k, a k ≤ b k) (k : Nat) :
    (traj q0 v0 a k).1 ≤ (traj q1 v1 b k).1 ∧ (traj q0 v0 a k).2 ≤ (traj q1 v1 b k).2 := by
  induction k with
  | zero => exact ⟨hq, hv⟩
  | succ k ih =>
    have h := hab k
    rw [traj_succ_fst, traj_succ_fst, traj_succ_snd, traj_succ_snd]
    omega

/-- Saturating actuator: commands outside `[-A, A]` are clipped. -/
def clamp (A x : Int) : Int := if x < -A then -A else if A < x then A else x

theorem clamp_ge {A : Int} (hA : 0 ≤ A) (x : Int) : -A ≤ clamp A x := by
  unfold clamp
  split
  · omega
  · split <;> omega

theorem clamp_le {A : Int} (hA : 0 ≤ A) (x : Int) : clamp A x ≤ A := by
  unfold clamp
  split
  · omega
  · split <;> omega

theorem clamp_top {A : Int} (hA : 0 ≤ A) : clamp A A = A := by
  unfold clamp
  split
  · omega
  · split <;> omega

theorem clamp_bot {A : Int} (hA : 0 ≤ A) : clamp A (-A) = -A := by
  unfold clamp
  split
  · rfl
  · split <;> omega

/-- Plant: actuator authority `A`, disturbance bound `W`, dead time `d` steps, wall `qmax`. -/
structure Plant where
  A : Int
  W : Int
  d : Nat
  qmax : Int

/-- Net applied acceleration: stale command during the dead time, saturated fresh command
afterwards, disturbance always added. -/
def applied (P : Plant) (stale : Int) (c w : Nat → Int) (k : Nat) : Int :=
  (if k < P.d then clamp P.A stale else clamp P.A (c k)) + w k

/-- Admissible disturbance sequences: `|w k| ≤ W` at every step. -/
def Admissible (P : Plant) (w : Nat → Int) : Prop := ∀ k, -P.W ≤ w k ∧ w k ≤ P.W

/-- Extremal acceleration profile: `A + W` during the dead time, `W - A` afterwards. -/
def extAcc (P : Plant) (k : Nat) : Int := if k < P.d then P.A + P.W else P.W - P.A

def extTraj (P : Plant) (q0 v0 : Int) : Nat → Int × Int := traj q0 v0 (extAcc P)

def runT (P : Plant) (q0 v0 stale : Int) (c w : Nat → Int) : Nat → Int × Int :=
  traj q0 v0 (applied P stale c w)

/-- The kernel: the extremal trajectory never passes the wall. -/
def Kernel (P : Plant) (q0 v0 : Int) : Prop := ∀ k, (extTraj P q0 v0 k).1 ≤ P.qmax

/-- Viability: some command sequence keeps every admissible run behind the wall. -/
def Viable (P : Plant) (q0 v0 : Int) : Prop :=
  ∃ c : Nat → Int, ∀ stale w, Admissible P w → ∀ k, (runT P q0 v0 stale c w k).1 ≤ P.qmax

/-- A strategy may read the whole disturbance sequence (stronger than any causal law). -/
abbrev Strategy := (Nat → Int) → (Nat → Int)

def advW (P : Plant) : Nat → Int := fun _ => P.W

def brake (P : Plant) : Nat → Int := fun _ => -P.A

theorem advW_admissible (P : Plant) (hW : 0 ≤ P.W) : Admissible P (advW P) :=
  fun _ => ⟨show -P.W ≤ P.W by omega, show P.W ≤ P.W by omega⟩

theorem ext_le_adv (P : Plant) (hA : 0 ≤ P.A) (c : Nat → Int) (k : Nat) :
    extAcc P k ≤ applied P P.A c (advW P) k := by
  have h1 := clamp_ge hA (c k)
  have h2 := clamp_top hA
  by_cases h : k < P.d <;> simp only [extAcc, applied, advW, h, ↓reduceIte] <;> omega

theorem brake_le_ext (P : Plant) (hA : 0 ≤ P.A) (stale : Int) (w : Nat → Int)
    (hw : Admissible P w) (k : Nat) : applied P stale (brake P) w k ≤ extAcc P k := by
  have h1 := clamp_le hA stale
  have h2 := clamp_bot hA
  have h3 := (hw k).2
  by_cases h : k < P.d <;> simp only [extAcc, applied, brake, h, ↓reduceIte] <;> omega

/-- Under the oblivious adversary every strategy rides at or above the extremal trajectory. -/
theorem every_strategy_above (P : Plant) (hA : 0 ≤ P.A) (q0 v0 : Int) (σ : Strategy)
    (k : Nat) : (extTraj P q0 v0 k).1 ≤ (runT P q0 v0 P.A (σ (advW P)) (advW P) k).1 :=
  (traj_mono (Int.le_refl q0) (Int.le_refl v0) (ext_le_adv P hA (σ (advW P))) k).1

/-- Braking stays at or below the extremal trajectory under every admissible disturbance. -/
theorem brake_below (P : Plant) (hA : 0 ≤ P.A) (q0 v0 stale : Int) (w : Nat → Int)
    (hw : Admissible P w) (k : Nat) :
    (runT P q0 v0 stale (brake P) w k).1 ≤ (extTraj P q0 v0 k).1 :=
  (traj_mono (Int.le_refl q0) (Int.le_refl v0) (brake_le_ext P hA stale w hw) k).1

/-- **Exact viability kernel.** Viable iff the extremal trajectory never passes the wall. -/
theorem kernel_exact (P : Plant) (hA : 0 ≤ P.A) (hW : 0 ≤ P.W) (q0 v0 : Int) :
    Kernel P q0 v0 ↔ Viable P q0 v0 := by
  constructor
  · intro hK
    exact ⟨brake P, fun stale w hw k =>
      Int.le_trans (brake_below P hA q0 v0 stale w hw k) (hK k)⟩
  · rintro ⟨c, hc⟩ k
    exact Int.le_trans (every_strategy_above P hA q0 v0 (fun _ => c) k)
      (hc P.A (advW P) (advW_admissible P hW) k)

theorem ext_after (P : Plant) {k : Nat} (hk : P.d ≤ k) : extAcc P k = P.W - P.A := by
  have h : ¬ k < P.d := by omega
  simp only [extAcc, h, ↓reduceIte]

/-- After the dead time, once the extremal velocity is non-positive, the extremal position is
non-increasing forever (needs braking authority `W ≤ A`). -/
theorem tail_down (P : Plant) (hAW : P.W ≤ P.A) {q0 v0 : Int} {H : Nat} (hH : P.d ≤ H)
    (hv : (extTraj P q0 v0 H).2 ≤ 0) (j : Nat) :
    (extTraj P q0 v0 (H + j)).1 ≤ (extTraj P q0 v0 H).1 ∧ (extTraj P q0 v0 (H + j)).2 ≤ 0 := by
  induction j with
  | zero => exact ⟨Int.le_refl _, hv⟩
  | succ j ih =>
    have e := ext_after P (k := H + j) (by omega)
    show (traj q0 v0 (extAcc P) (H + j + 1)).1 ≤ (traj q0 v0 (extAcc P) H).1 ∧
      (traj q0 v0 (extAcc P) (H + j + 1)).2 ≤ 0
    rw [traj_succ_fst, traj_succ_snd]
    unfold extTraj at ih hv
    omega

/-- **Finite certificate.** With braking authority, the kernel is a finite check up to any
horizon after the dead time at which the extremal velocity is non-positive. -/
theorem kernel_finite (P : Plant) (hAW : P.W ≤ P.A) {q0 v0 : Int} {H : Nat} (hH : P.d ≤ H)
    (hv : (extTraj P q0 v0 H).2 ≤ 0) :
    Kernel P q0 v0 ↔ ∀ k, k ≤ H → (extTraj P q0 v0 k).1 ≤ P.qmax := by
  constructor
  · intro hK k _
    exact hK k
  · intro hF k
    by_cases hk : k ≤ H
    · exact hF k hk
    · have e : H + (k - H) = k := by omega
      have t := (tail_down P hAW hH hv (k - H)).1
      rw [e] at t
      have := hF H (Nat.le_refl H)
      omega

/-- Boolean conjunction of `f 0, …, f n`. -/
def checkUpTo (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n + 1 => f (n + 1) && checkUpTo f n

theorem checkUpTo_sound (f : Nat → Bool) (n : Nat) :
    checkUpTo f n = true → ∀ k, k ≤ n → f k = true := by
  induction n with
  | zero =>
    intro h k hk
    have e : k = 0 := by omega
    subst e
    exact h
  | succ n ih =>
    intro h k hk
    simp only [checkUpTo, Bool.and_eq_true] at h
    by_cases e : k = n + 1
    · subst e
      exact h.1
    · exact ih h.2 k (by omega)

/-! ## Part 2 — seven axes, seven laws, sharp per-axis bounds -/

/-- The seven Omega performance coordinates. Lower is better on every axis. -/
inductive Axis where
  | undo
  | subspaceDistortion
  | routingQueries
  | privacyUtilityError
  | birthBlameDelay
  | exactWireBits
  | delayedViabilitySlack
  deriving DecidableEq, Repr

def Axis.all : List Axis :=
  [.undo, .subspaceDistortion, .routingQueries, .privacyUtilityError, .birthBlameDelay,
    .exactWireBits, .delayedViabilitySlack]

theorem Axis.mem_all (i : Axis) : i ∈ Axis.all := by
  cases i <;> decide

/-- The seven `OmegaInvariants` laws. -/
inductive Law where
  | hotEqCold
  | permInvariant
  | safetyDominant
  | anytimeValid
  | dpBounded
  | zeroWallBreach
  | exactWireNoDrift
  deriving DecidableEq, Repr

def Law.all : List Law :=
  [.hotEqCold, .permInvariant, .safetyDominant, .anytimeValid, .dpBounded, .zeroWallBreach,
    .exactWireNoDrift]

/-- The per-axis sharp lower bounds on the fixed workload. -/
def bound : Axis → Nat
  | .undo => 1
  | .subspaceDistortion => 1
  | .routingQueries => 3
  | .privacyUtilityError => 5
  | .birthBlameDelay => 4
  | .exactWireBits => 294
  | .delayedViabilitySlack => 0

/-- Undo workload: an 8-cell store; excising key `3` must reach the cold rebuild, in which
cell `3` holds the tombstone `0`. A plan is a list of single-cell writes. -/
def applyWrites (s : List Nat) (plan : List (Nat × Nat)) : List Nat :=
  plan.foldl (fun acc w => acc.set w.1 w.2) s

def undoHot : List Nat := [11, 12, 13, 14, 15, 16, 17, 18]
def undoCold : List Nat := [11, 12, 13, 0, 15, 16, 17, 18]

/-- Lattice magnitude bound `M` of `Binary32WireMinimax` (units of `2^-149`). -/
def M32 : Nat := (2 ^ 24 - 1) * 2 ^ 253
/-- Separated states forced by the Binary32 machine tests (imported count, not re-derived). -/
def D294 : Nat := 72000 * M32

/-- Viability workload: plant `A = 3`, `W = 1`, dead time `2`, start `(0, 2)`, certified wall
`38 + s`. The axis value `s` is the slack of the certified wall above the exact game value. -/
def razorPlant (s : Nat) : Plant := ⟨3, 1, 2, 38 + (s : Int)⟩
/-- The same plant with the wall one unit closer than the game value. -/
def razorTight : Plant := ⟨3, 1, 2, 37⟩

/-- `Achieves i c`: cost `c` on axis `i` is realized by an explicit, correct protocol on the
fixed workload. -/
def Achieves : Axis → Nat → Prop
  | .undo, u => ∃ plan : List (Nat × Nat), plan.length = u ∧ applyWrites undoHot plan = undoCold
  | .subspaceDistortion, r => ∃ (enc : Fin 10 → Fin 4) (dec : Fin 4 → Nat),
      ∀ x : Fin 10, x.val ≤ dec (enc x) + r ∧ dec (enc x) ≤ x.val + r
  | .routingQueries, q => ∃ f : Fin 8 → Fin (2 ^ q), ∀ x y, f x = f y → x = y
  | .privacyUtilityError, e => ∃ M : Nat → Int, (∀ x, x < 10 → M x = M (x + 1)) ∧
      ∀ x : Nat, x ≤ 10 → (x : Int) ≤ M x + e ∧ M x ≤ (x : Int) + e
  | .birthBlameDelay, t => ∃ f : Fin 16 → Fin (2 ^ t), ∀ x y, f x = f y → x = y
  | .exactWireBits, w => ∃ f : Fin D294 → Fin (2 ^ w), ∀ x y, f x = f y → x = y
  | .delayedViabilitySlack, s => Viable (razorPlant s) 0 2

theorem undo_floor {u : Nat} (h : Achieves .undo u) : 1 ≤ u := by
  obtain ⟨plan, hl, hp⟩ := h
  cases plan with
  | nil => exact absurd hp (by decide)
  | cons w ws =>
    rw [← hl]
    show 1 ≤ ws.length + 1
    omega

/-- **Per-axis floor.** Every achievable cost is at least the axis bound. -/
theorem axis_floor (i : Axis) (c : Nat) (h : Achieves i c) : bound i ≤ c := by
  cases i with
  | undo => exact undo_floor h
  | subspaceDistortion =>
    obtain ⟨enc, dec, ok⟩ := h
    have := distortion_floor enc dec ok
    show 1 ≤ c
    omega
  | routingQueries =>
    obtain ⟨f, inj⟩ := h
    exact width_floor (b := 3) (by decide) (by decide) f inj
  | privacyUtilityError =>
    obtain ⟨M, hp, ok⟩ := h
    exact privacy_floor hp ok
  | birthBlameDelay =>
    obtain ⟨f, inj⟩ := h
    exact width_floor (b := 4) (by decide) (by decide) f inj
  | exactWireBits =>
    obtain ⟨f, inj⟩ := h
    exact width_floor (b := 294) (by decide) (by decide) f inj
  | delayedViabilitySlack => exact Nat.zero_le c

theorem undo_attain : Achieves .undo 1 :=
  show ∃ plan : List (Nat × Nat), plan.length = 1 ∧ applyWrites undoHot plan = undoCold from
    ⟨[(3, 0)], rfl, by decide⟩

theorem distortion_attain : Achieves .subspaceDistortion 1 :=
  show ∃ (enc : Fin 10 → Fin 4) (dec : Fin 4 → Nat),
      ∀ x : Fin 10, x.val ≤ dec (enc x) + 1 ∧ dec (enc x) ≤ x.val + 1 from
    distortion_achievable (by decide)

theorem routing_attain : Achieves .routingQueries 3 :=
  show ∃ f : Fin 8 → Fin (2 ^ 3), ∀ x y, f x = f y → x = y from inj_attain (by decide)

theorem privacy_attain : Achieves .privacyUtilityError 5 :=
  show ∃ M : Nat → Int, (∀ x, x < 10 → M x = M (x + 1)) ∧
      ∀ x : Nat, x ≤ 10 → (x : Int) ≤ M x + ((5 : Nat) : Int) ∧ M x ≤ (x : Int) + ((5 : Nat) : Int) from
    ⟨fun _ => 5, fun _ _ => rfl, fun x hx => ⟨by dsimp only; omega, by dsimp only; omega⟩⟩

theorem blame_attain : Achieves .birthBlameDelay 4 :=
  show ∃ f : Fin 16 → Fin (2 ^ 4), ∀ x y, f x = f y → x = y from inj_attain (by decide)

theorem wire_attain : Achieves .exactWireBits 294 :=
  show ∃ f : Fin D294 → Fin (2 ^ 294), ∀ x y, f x = f y → x = y from inj_attain (by decide)

/-- The canonical razor state `(0, 2)` lies in the kernel of the wall `38`: its extremal peak
is exactly `38`. -/
theorem razor_kernel : Kernel (razorPlant 0) 0 2 := by
  have hv : (extTraj (razorPlant 0) 0 2 7).2 ≤ 0 := by decide
  refine (kernel_finite (razorPlant 0) (by decide) (by decide) hv).2 ?_
  intro k hk
  exact of_decide_eq_true
    (checkUpTo_sound (fun k => decide ((extTraj (razorPlant 0) 0 2 k).1 ≤ (razorPlant 0).qmax))
      7 (by decide) k hk)

theorem slack_attain : Achieves .delayedViabilitySlack 0 :=
  show Viable (razorPlant 0) 0 2 from
    (kernel_exact (razorPlant 0) (by decide) (by decide) 0 2).1 razor_kernel

/-- **Zero slack is tight.** One unit closer than the game value, no controller is viable. -/
theorem razor_tight_not_viable : ¬ Viable razorTight 0 2 := by
  intro hv
  have hK := (kernel_exact razorTight (by decide) (by decide) 0 2).2 hv
  have h := hK 7
  have e : (extTraj razorTight 0 2 7).1 = 38 := by decide
  change (extTraj razorTight 0 2 7).1 ≤ 37 at h
  omega

/-- **Per-axis attainment.** Every bound is realized by an explicit protocol. -/
theorem axis_attain (i : Axis) : Achieves i (bound i) := by
  cases i with
  | undo => exact undo_attain
  | subspaceDistortion => exact distortion_attain
  | routingQueries => exact routing_attain
  | privacyUtilityError => exact privacy_attain
  | birthBlameDelay => exact blame_attain
  | exactWireBits => exact wire_attain
  | delayedViabilitySlack => exact slack_attain

/-- **Per-axis sharpness (`Upper == Lower`).** Each bound is attained and nothing below it is. -/
theorem axis_sharp (i : Axis) :
    Achieves i (bound i) ∧ ∀ c, c < bound i → ¬ Achieves i c :=
  ⟨axis_attain i, fun c hc h => absurd (axis_floor i c h) (Nat.not_le_of_lt hc)⟩

/-! ## Part 3 — `JubileeV8Trace`: one ledger for all seven axes and all seven flags -/

/-- A certificate event: an axis, the cost it reports, and the seven invariant attestations. -/
structure Event where
  axis : Axis
  cost : Nat
  flags : Law → Bool

def allOn : Law → Bool := fun _ => true

def ev (i : Axis) (c : Nat) : Event := ⟨i, c, allOn⟩

/-- Best-cost merge of one ledger cell (a commutative idempotent join). -/
def merge : Option Nat → Option Nat → Option Nat
  | none, y => y
  | some x, none => some x
  | some x, some y => some (min x y)

/-- The `JubileeV8Trace` state: one cell per performance axis and one flag per law. -/
structure Ledger where
  cells : Axis → Option Nat
  flags : Law → Bool

def Ledger.empty : Ledger := ⟨fun _ => none, fun _ => true⟩

def upd (c : Axis → Option Nat) (i : Axis) (v : Nat) : Axis → Option Nat :=
  fun j => if j = i then merge (c j) (some v) else c j

/-- One transition of the trace machine. -/
def step (s : Ledger) (e : Event) : Ledger :=
  ⟨upd s.cells e.axis e.cost, fun k => s.flags k && e.flags k⟩

/-- Run a whole trace. -/
def run (s : Ledger) (l : List Event) : Ledger := l.foldl step s

def cost (s : Ledger) (i : Axis) : Nat := (s.cells i).getD 0

def OmegaInvariants (s : Ledger) : Prop := ∀ k, s.flags k = true

/-- Canonical, order-free digest of a ledger: cells in axis order, flags in law order. -/
def digest (s : Ledger) : List (Option Nat) × List Bool :=
  (Axis.all.map s.cells, Law.all.map s.flags)

theorem merge_rc (x : Option Nat) (a b : Nat) :
    merge (merge x (some a)) (some b) = merge (merge x (some b)) (some a) := by
  cases x with
  | none =>
    show some (min a b) = some (min b a)
    rw [Nat.min_comm]
  | some x =>
    show some (min (min x a) b) = some (min (min x b) a)
    rw [Nat.min_assoc, Nat.min_assoc, Nat.min_comm a b]

theorem merge_idem (x : Option Nat) (a : Nat) :
    merge (merge x (some a)) (some a) = merge x (some a) := by
  cases x with
  | none =>
    show some (min a a) = some a
    rw [Nat.min_self]
  | some x =>
    show some (min (min x a) a) = some (min x a)
    rw [Nat.min_assoc, Nat.min_self]

theorem band_rc (x a b : Bool) : (x && a && b) = (x && b && a) := by
  cases x <;> cases a <;> cases b <;> rfl

theorem band_idem (x a : Bool) : (x && a && a) = (x && a) := by
  cases x <;> cases a <;> rfl

theorem upd_comm (c : Axis → Option Nat) (i j : Axis) (a b : Nat) :
    upd (upd c i a) j b = upd (upd c j b) i a := by
  funext k
  by_cases hi : k = i
  · by_cases hj : k = j
    · simp only [upd, ite_eq_left hi, ite_eq_left hj]
      exact merge_rc _ _ _
    · simp only [upd, ite_eq_left hi, ite_eq_right hj]
  · by_cases hj : k = j
    · simp only [upd, ite_eq_right hi, ite_eq_left hj]
    · simp only [upd, ite_eq_right hi, ite_eq_right hj]

/-- **Steps commute.** -/
theorem step_comm (s : Ledger) (a b : Event) : step (step s a) b = step (step s b) a := by
  show Ledger.mk (upd (upd s.cells a.axis a.cost) b.axis b.cost)
      (fun k => s.flags k && a.flags k && b.flags k) =
    Ledger.mk (upd (upd s.cells b.axis b.cost) a.axis a.cost)
      (fun k => s.flags k && b.flags k && a.flags k)
  rw [upd_comm s.cells a.axis b.axis a.cost b.cost]
  congr 1
  funext k
  exact band_rc _ _ _

/-- **Steps are idempotent** (duplicate delivery is harmless). -/
theorem step_idem (s : Ledger) (e : Event) : step (step s e) e = step s e := by
  show Ledger.mk (upd (upd s.cells e.axis e.cost) e.axis e.cost)
      (fun k => s.flags k && e.flags k && e.flags k) =
    Ledger.mk (upd s.cells e.axis e.cost) (fun k => s.flags k && e.flags k)
  congr 1
  · funext j
    by_cases h : j = e.axis
    · simp only [upd, ite_eq_left h]
      exact merge_idem _ _
    · simp only [upd, ite_eq_right h]
  · funext k
    exact band_idem _ _

theorem run_cons (s : Ledger) (e : Event) (l : List Event) :
    run s (e :: l) = run (step s e) l := rfl

theorem run_append (s : Ledger) (l1 l2 : List Event) :
    run s (l1 ++ l2) = run (run s l1) l2 := by
  induction l1 generalizing s with
  | nil => rfl
  | cons e l ih => exact ih (step s e)

/-- **Order-free runs (`k!` invariance).** Permuted traces give the same ledger. -/
theorem run_perm {l l' : List Event} (h : l.Perm l') (s : Ledger) : run s l = run s l' := by
  induction h generalizing s with
  | nil => rfl
  | cons e _ ih => exact ih (step s e)
  | swap a b l => exact congrArg (fun t => run t l) (step_comm s b a)
  | trans _ _ ih1 ih2 => exact (ih1 s).trans (ih2 s)

/-- A flag survives a run iff it held initially and every event attests it. -/
theorem run_flag (s : Ledger) (l : List Event) (k : Law) :
    (run s l).flags k = true ↔ s.flags k = true ∧ ∀ e ∈ l, e.flags k = true := by
  induction l generalizing s with
  | nil =>
    exact ⟨fun h => ⟨h, fun e he => by cases he⟩, fun h => h.1⟩
  | cons e l ih =>
    rw [run_cons, ih]
    show (s.flags k && e.flags k) = true ∧ (∀ e' ∈ l, e'.flags k = true) ↔
      s.flags k = true ∧ ∀ e' ∈ e :: l, e'.flags k = true
    rw [Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun e' he' => ?_⟩
      cases he' with
      | head => exact h2
      | tail _ h => exact h3 _ h
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, h3 e (List.Mem.head l)⟩, fun e' he' => h3 e' (List.Mem.tail e he')⟩

/-- A cell is filled. -/
def Has (s : Ledger) (i : Axis) : Prop := ∃ c, s.cells i = some c

theorem merge_some (x : Option Nat) (v : Nat) : ∃ c, merge x (some v) = some c := by
  cases x with
  | none => exact ⟨v, rfl⟩
  | some x => exact ⟨min x v, rfl⟩

theorem step_has_keep {s : Ledger} {i : Axis} (e : Event) (h : Has s i) : Has (step s e) i := by
  obtain ⟨c, hc⟩ := h
  show ∃ c', (if i = e.axis then merge (s.cells i) (some e.cost) else s.cells i) = some c'
  by_cases hi : i = e.axis
  · rw [ite_eq_left hi]
    exact merge_some _ _
  · rw [ite_eq_right hi]
    exact ⟨c, hc⟩

theorem step_has_new (s : Ledger) (e : Event) : Has (step s e) e.axis := by
  show ∃ c', (if e.axis = e.axis then merge (s.cells e.axis) (some e.cost)
    else s.cells e.axis) = some c'
  rw [ite_eq_left (Eq.refl e.axis)]
  exact merge_some _ _

theorem run_has_keep {s : Ledger} {i : Axis} (l : List Event) (h : Has s i) :
    Has (run s l) i := by
  induction l generalizing s with
  | nil => exact h
  | cons e l ih => exact ih (step_has_keep e h)

theorem run_has (s : Ledger) {l : List Event} {e : Event} (he : e ∈ l) :
    Has (run s l) e.axis := by
  induction l generalizing s with
  | nil => cases he
  | cons a l ih =>
    cases he with
    | head => exact run_has_keep l (step_has_new s _)
    | tail _ h => exact ih (step s a) h

/-- Every filled cell is at or above its axis bound. -/
def Above (s : Ledger) : Prop := ∀ i c, s.cells i = some c → bound i ≤ c

theorem empty_above : Above Ledger.empty := by
  intro i c h
  cases h

theorem step_above {s : Ledger} {e : Event} (hs : Above s) (he : bound e.axis ≤ e.cost) :
    Above (step s e) := by
  intro i c h
  change (if i = e.axis then merge (s.cells i) (some e.cost) else s.cells i) = some c at h
  by_cases hi : i = e.axis
  · rw [ite_eq_left hi] at h
    cases hx : s.cells i with
    | none =>
      rw [hx] at h
      cases h
      rw [hi]
      exact he
    | some x =>
      rw [hx] at h
      cases h
      exact Nat.le_min.2 ⟨hs i x hx, by rw [hi]; exact he⟩
  · rw [ite_eq_right hi] at h
    exact hs i c h

theorem run_above {s : Ledger} {l : List Event} (hs : Above s)
    (hl : ∀ e ∈ l, bound e.axis ≤ e.cost) : Above (run s l) := by
  induction l generalizing s with
  | nil => exact hs
  | cons e l ih =>
    exact ih (step_above hs (hl e (List.Mem.head l))) (fun e' he' => hl e' (List.Mem.tail e he'))

/-- An event is backed if, whenever it attests all seven laws, its cost is achievable. An event
that drops a law is unconstrained (that is the relaxation escape). -/
def Backed (e : Event) : Prop := (∀ k, e.flags k = true) → Achieves e.axis e.cost

/-- Every axis is certified by at least one event. -/
def Covers (l : List Event) : Prop := ∀ i, ∃ e, e ∈ l ∧ e.axis = i

def TraceFeasible (l : List Event) : Prop := (∀ e ∈ l, Backed e) ∧ Covers l

def Dominates (l J : List Event) : Prop :=
  (∀ i, cost (run Ledger.empty l) i ≤ cost (run Ledger.empty J) i) ∧
    ∃ i, cost (run Ledger.empty l) i < cost (run Ledger.empty J) i

def AllBacked : List Event → Prop
  | [] => True
  | e :: l => Backed e ∧ AllBacked l

theorem allBacked_mem : ∀ {l : List Event}, AllBacked l → ∀ e ∈ l, Backed e
  | [], _, _, he => by cases he
  | _ :: l, h, e, he => by
    obtain ⟨ha, hl⟩ := h
    cases he with
    | head => exact ha
    | tail _ h' => exact allBacked_mem (l := l) hl e h'

theorem ev_backed {i : Axis} {c : Nat} (h : Achieves i c) : Backed (ev i c) := fun _ => h

/-- **Lower bound for every feasible, invariant-complete trace.** -/
theorem feasible_lower {l : List Event} (hf : TraceFeasible l)
    (ho : OmegaInvariants (run Ledger.empty l)) :
    ∀ i, ∃ c, (run Ledger.empty l).cells i = some c ∧ bound i ≤ c := by
  have hall : ∀ e ∈ l, ∀ k, e.flags k = true :=
    fun e he k => ((run_flag Ledger.empty l k).1 (ho k)).2 e he
  have hab : Above (run Ledger.empty l) :=
    run_above empty_above (fun e he => axis_floor e.axis e.cost (hf.1 e he (hall e he)))
  intro i
  obtain ⟨e, he, hei⟩ := hf.2 i
  obtain ⟨c, hc⟩ := run_has Ledger.empty he
  rw [hei] at hc
  exact ⟨c, hc, hab i c hc⟩

theorem feasible_cost_ge {l : List Event} (hf : TraceFeasible l)
    (ho : OmegaInvariants (run Ledger.empty l)) (i : Axis) :
    bound i ≤ cost (run Ledger.empty l) i := by
  obtain ⟨c, hc, hb⟩ := feasible_lower hf ho i
  show bound i ≤ ((run Ledger.empty l).cells i).getD 0
  rw [hc]
  exact hb

/-! ## Part 4 — one trace, seven bounds -/

/-- The canonical Jubilee configuration: one certificate per axis, each at its bound, each
attesting all seven laws. -/
def canonicalTrace : List Event := Axis.all.map fun i => ev i (bound i)

def canonicalDigest : List (Option Nat) × List Bool :=
  ([some 1, some 1, some 3, some 5, some 4, some 294, some 0],
    [true, true, true, true, true, true, true])

theorem canonical_feasible : TraceFeasible canonicalTrace := by
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
    exact ev_backed (axis_attain i)
  · intro i
    exact ⟨ev i (bound i), List.mem_map.2 ⟨i, Axis.mem_all i, rfl⟩, rfl⟩

theorem canonical_cells (i : Axis) : (run Ledger.empty canonicalTrace).cells i = some (bound i) := by
  cases i <;> rfl

theorem canonical_cost (i : Axis) : cost (run Ledger.empty canonicalTrace) i = bound i := by
  cases i <;> rfl

/-- **`one_trace_seven_bounds_joint`.** One concrete trace is feasible, keeps all seven
invariants, and attains all seven sharp bounds **simultaneously**. Every feasible
invariant-complete trace is pointwise at or above it, so nothing of that kind dominates it, and
any such trace that is pointwise no worse has exactly the same performance vector. -/
theorem one_trace_seven_bounds_joint :
    TraceFeasible canonicalTrace ∧ OmegaInvariants (run Ledger.empty canonicalTrace) ∧
    (∀ i, (run Ledger.empty canonicalTrace).cells i = some (bound i)) ∧
    (∀ l, TraceFeasible l → OmegaInvariants (run Ledger.empty l) →
      ∀ i, cost (run Ledger.empty canonicalTrace) i ≤ cost (run Ledger.empty l) i) ∧
    (¬ ∃ l, TraceFeasible l ∧ OmegaInvariants (run Ledger.empty l) ∧ Dominates l canonicalTrace) ∧
    (∀ l, TraceFeasible l → OmegaInvariants (run Ledger.empty l) →
      (∀ i, cost (run Ledger.empty l) i ≤ cost (run Ledger.empty canonicalTrace) i) →
      ∀ i, cost (run Ledger.empty l) i = bound i) := by
  refine ⟨canonical_feasible, fun k => by cases k <;> rfl, canonical_cells, ?_, ?_, ?_⟩
  · intro l hf ho i
    rw [canonical_cost]
    exact feasible_cost_ge hf ho i
  · rintro ⟨l, hf, ho, -, i, hi⟩
    have := feasible_cost_ge hf ho i
    rw [canonical_cost] at hi
    omega
  · intro l hf ho hle i
    have h1 := feasible_cost_ge hf ho i
    have h2 := hle i
    rw [canonical_cost] at h2
    omega

/-- **Single-axis forcing.** A feasible trace that beats any one bound has dropped a law. -/
theorem single_axis_forcing {l : List Event} (hf : TraceFeasible l) (i : Axis)
    (hi : cost (run Ledger.empty l) i < bound i) : ¬ OmegaInvariants (run Ledger.empty l) :=
  fun ho => absurd (feasible_cost_ge hf ho i) (Nat.not_le_of_lt hi)

theorem take_mem {l : List Event} {n : Nat} {e : Event} (h : e ∈ l.take n) : e ∈ l := by
  induction l generalizing n with
  | nil => cases n <;> cases h
  | cons a l ih =>
    cases n with
    | zero => cases h
    | succ n =>
      cases h with
      | head => exact List.Mem.head l
      | tail _ h' => exact List.Mem.tail a (ih h')

/-- **`single_trace_invariants_preserved`.** All seven flags hold at **every prefix** of the
canonical trace; more generally at every prefix of any trace whose events attest all laws. A
dropped law is sticky: no later event can restore it. -/
theorem single_trace_invariants_preserved :
    (∀ n, OmegaInvariants (run Ledger.empty (canonicalTrace.take n))) ∧
    (∀ l : List Event, (∀ e ∈ l, ∀ k, e.flags k = true) →
      ∀ n, OmegaInvariants (run Ledger.empty (l.take n))) ∧
    (∀ (l : List Event) (e : Event), e ∈ l → ∀ k, e.flags k = false →
      (run Ledger.empty l).flags k = false) := by
  have gen : ∀ l : List Event, (∀ e ∈ l, ∀ k, e.flags k = true) →
      ∀ n, OmegaInvariants (run Ledger.empty (l.take n)) :=
    fun l hl n k => (run_flag Ledger.empty _ k).2 ⟨rfl, fun e he => hl e (take_mem he) k⟩
  refine ⟨gen canonicalTrace ?_, gen, ?_⟩
  · intro e he k
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
    rfl
  · intro l e he k hk
    cases hr : (run Ledger.empty l).flags k with
    | false => rfl
    | true =>
      have := ((run_flag Ledger.empty l k).1 hr).2 e he
      rw [hk] at this
      cases this

/-- Hot arrival order with a checkpoint: certificates arrive in two batches, out of order. -/
def hotA : List Event := [ev .exactWireBits 294, ev .delayedViabilitySlack 0, ev .undo 1]
def hotB : List Event :=
  [ev .privacyUtilityError 5, ev .routingQueries 3, ev .birthBlameDelay 4,
    ev .subspaceDistortion 1]

/-- **`joint_digest_hot_eq_cold_and_perm_invariant`.** Any arrival order of the canonical
certificates, split at any checkpoint, gives the cold digest (Hot == Cold). Every permutation
gives the same ledger (`7!` orders, one ledger). Duplicate delivery changes nothing. The cold
digest is the explicit `canonicalDigest`. -/
theorem joint_digest_hot_eq_cold_and_perm_invariant :
    (∀ l1 l2 : List Event, (l1 ++ l2).Perm canonicalTrace →
      digest (run (run Ledger.empty l1) l2) = digest (run Ledger.empty canonicalTrace)) ∧
    (∀ l : List Event, l.Perm canonicalTrace →
      run Ledger.empty l = run Ledger.empty canonicalTrace) ∧
    (∀ (s : Ledger) (l : List Event) (e : Event), run s (l ++ [e, e]) = run s (l ++ [e])) ∧
    digest (run (run Ledger.empty hotA) hotB) = digest (run Ledger.empty canonicalTrace) ∧
    digest (run Ledger.empty canonicalTrace) = canonicalDigest := by
  refine ⟨fun l1 l2 h => ?_, fun l h => run_perm h _, fun s l e => ?_, by decide, by decide⟩
  · rw [← run_append]
    exact congrArg digest (run_perm h _)
  · rw [run_append, run_append]
    exact step_idem _ _

theorem undo_attain2 : Achieves .undo 2 :=
  show ∃ plan : List (Nat × Nat), plan.length = 2 ∧ applyWrites undoHot plan = undoCold from
    ⟨[(3, 0), (3, 0)], rfl, by decide⟩

theorem routing_attain4 : Achieves .routingQueries 4 :=
  show ∃ f : Fin 8 → Fin (2 ^ 4), ∀ x y, f x = f y → x = y from inj_attain (by decide)

theorem wire_attain295 : Achieves .exactWireBits 295 :=
  show ∃ f : Fin D294 → Fin (2 ^ 295), ∀ x y, f x = f y → x = y from inj_attain (by decide)

/-- A noisy production-style trace: worse certificates, duplicates, any order. -/
def noisyTrace : List Event :=
  [ev .exactWireBits 295, ev .routingQueries 4, ev .delayedViabilitySlack 0, ev .undo 2,
    ev .undo 1, ev .exactWireBits 294, ev .privacyUtilityError 5, ev .birthBlameDelay 4,
    ev .routingQueries 3, ev .subspaceDistortion 1, ev .privacyUtilityError 5]

/-- **Second realizability witness.** The noisy trace is feasible and converges to exactly the
canonical sharp ledger: the best certificate wins on every axis. -/
theorem noisy_trace_converges :
    TraceFeasible noisyTrace ∧ OmegaInvariants (run Ledger.empty noisyTrace) ∧
    digest (run Ledger.empty noisyTrace) = digest (run Ledger.empty canonicalTrace) := by
  refine ⟨⟨allBacked_mem ⟨ev_backed wire_attain295, ev_backed routing_attain4,
      ev_backed slack_attain, ev_backed undo_attain2, ev_backed undo_attain,
      ev_backed wire_attain, ev_backed privacy_attain, ev_backed blame_attain,
      ev_backed routing_attain, ev_backed distortion_attain, ev_backed privacy_attain, trivial⟩,
      fun i => by cases i <;> decide⟩, fun k => by cases k <;> rfl, by decide⟩

/-! ## Part 5 — countermodels -/

/-- Coupled world: the undo journal and the routing index share one resource, so their costs
cannot both sit at their floors. -/
def CoupledFeasible (l : List Event) : Prop :=
  TraceFeasible l ∧ bound .undo + bound .routingQueries + 1 ≤
    cost (run Ledger.empty l) .undo + cost (run Ledger.empty l) .routingQueries

def tUndo : List Event :=
  [ev .undo 1, ev .subspaceDistortion 1, ev .routingQueries 4, ev .privacyUtilityError 5,
    ev .birthBlameDelay 4, ev .exactWireBits 294, ev .delayedViabilitySlack 0]

def tRoute : List Event :=
  [ev .undo 2, ev .subspaceDistortion 1, ev .routingQueries 3, ev .privacyUtilityError 5,
    ev .birthBlameDelay 4, ev .exactWireBits 294, ev .delayedViabilitySlack 0]

theorem tUndo_coupled : CoupledFeasible tUndo :=
  ⟨⟨allBacked_mem ⟨ev_backed undo_attain, ev_backed distortion_attain,
      ev_backed routing_attain4, ev_backed privacy_attain, ev_backed blame_attain,
      ev_backed wire_attain, ev_backed slack_attain, trivial⟩,
    fun i => by cases i <;> decide⟩, by decide⟩

theorem tRoute_coupled : CoupledFeasible tRoute :=
  ⟨⟨allBacked_mem ⟨ev_backed undo_attain2, ev_backed distortion_attain,
      ev_backed routing_attain, ev_backed privacy_attain, ev_backed blame_attain,
      ev_backed wire_attain, ev_backed slack_attain, trivial⟩,
    fun i => by cases i <;> decide⟩, by decide⟩

theorem tUndo_cost (j : Axis) (hj : j ≠ .routingQueries) :
    cost (run Ledger.empty tUndo) j = bound j := by
  cases j <;> first | rfl | exact absurd rfl hj

theorem tRoute_cost (j : Axis) (hj : j ≠ .undo) :
    cost (run Ledger.empty tRoute) j = bound j := by
  cases j <;> first | rfl | exact absurd rfl hj

/-- **`separate_optima_not_jointly_attainable` (the Stage-1 obstruction, made exact).** In the
coupled world every one of the seven bounds is attained by some feasible invariant-complete
trace, yet no feasible trace attains all seven at once. Its Pareto front has two incomparable
points, each undominated. In the uncoupled world one trace attains all seven, and that trace is
infeasible in the coupled world. So separate optima do not imply a joint optimum: joint
attainment needs the product (uncoupled) structure as a hypothesis. -/
theorem separate_optima_not_jointly_attainable :
    (∀ i, ∃ l, CoupledFeasible l ∧ OmegaInvariants (run Ledger.empty l) ∧
      cost (run Ledger.empty l) i = bound i) ∧
    (¬ ∃ l, CoupledFeasible l ∧ ∀ i, cost (run Ledger.empty l) i = bound i) ∧
    (¬ Dominates tUndo tRoute ∧ ¬ Dominates tRoute tUndo) ∧
    (∀ l, CoupledFeasible l → OmegaInvariants (run Ledger.empty l) →
      ¬ Dominates l tUndo ∧ ¬ Dominates l tRoute) ∧
    (TraceFeasible canonicalTrace ∧ (∀ i, cost (run Ledger.empty canonicalTrace) i = bound i) ∧
      ¬ CoupledFeasible canonicalTrace) := by
  have oU : OmegaInvariants (run Ledger.empty tUndo) := fun k => by cases k <;> rfl
  have oR : OmegaInvariants (run Ledger.empty tRoute) := fun k => by cases k <;> rfl
  refine ⟨?_, ?_, ⟨fun h => absurd (h.1 .routingQueries) (by decide),
    fun h => absurd (h.1 .undo) (by decide)⟩, ?_,
    ⟨canonical_feasible, canonical_cost, fun h => absurd h.2 (by decide)⟩⟩
  · intro i
    cases i with
    | routingQueries => exact ⟨tRoute, tRoute_coupled, oR, rfl⟩
    | undo => exact ⟨tUndo, tUndo_coupled, oU, rfl⟩
    | subspaceDistortion => exact ⟨tUndo, tUndo_coupled, oU, rfl⟩
    | privacyUtilityError => exact ⟨tUndo, tUndo_coupled, oU, rfl⟩
    | birthBlameDelay => exact ⟨tUndo, tUndo_coupled, oU, rfl⟩
    | exactWireBits => exact ⟨tUndo, tUndo_coupled, oU, rfl⟩
    | delayedViabilitySlack => exact ⟨tUndo, tUndo_coupled, oU, rfl⟩
  · rintro ⟨l, ⟨_, hc⟩, he⟩
    rw [he .undo, he .routingQueries] at hc
    omega
  · intro l ⟨hf, hc⟩ ho
    have hL := feasible_cost_ge hf ho
    constructor
    · rintro ⟨hle, i, hi⟩
      have hu := hle .undo
      rw [tUndo_cost .undo (by decide)] at hu
      by_cases hir : i = .routingQueries
      · subst hir
        have e : cost (run Ledger.empty tUndo) .routingQueries = bound .routingQueries + 1 := rfl
        rw [e] at hi
        omega
      · rw [tUndo_cost i hir] at hi
        have := hL i
        omega
    · rintro ⟨hle, i, hi⟩
      have hr := hle .routingQueries
      rw [tRoute_cost .routingQueries (by decide)] at hr
      by_cases hiu : i = .undo
      · subst hiu
        have e : cost (run Ledger.empty tRoute) .undo = bound .undo + 1 := rfl
        rw [e] at hi
        omega
      · rw [tRoute_cost i hiu] at hi
        have := hL i
        omega

def wireOff : Law → Bool := fun k => if k = .exactWireNoDrift then false else true

/-- The canonical trace with the exact-wire law relaxed: a lossy 293-bit wire certificate. -/
def relaxedTrace : List Event :=
  [ev .undo 1, ev .subspaceDistortion 1, ev .routingQueries 3, ev .privacyUtilityError 5,
    ev .birthBlameDelay 4, ⟨.exactWireBits, 293, wireOff⟩, ev .delayedViabilitySlack 0]

/-- **Invariant-relaxation countermodel (the invariants are necessary).** Dropping the
exact-wire law yields a feasible trace that strictly dominates the canonical one, and it fails
`OmegaInvariants`. The 293-bit cost is not achievable losslessly. -/
theorem invariants_necessary_countermodel :
    TraceFeasible relaxedTrace ∧ Dominates relaxedTrace canonicalTrace ∧
    ¬ OmegaInvariants (run Ledger.empty relaxedTrace) ∧ ¬ Achieves .exactWireBits 293 := by
  refine ⟨⟨allBacked_mem ⟨ev_backed undo_attain, ev_backed distortion_attain,
      ev_backed routing_attain, ev_backed privacy_attain, ev_backed blame_attain,
      fun h => absurd (h .exactWireNoDrift) (by decide), ev_backed slack_attain, trivial⟩,
      fun i => by cases i <;> decide⟩,
    ⟨fun i => by cases i <;> decide, .exactWireBits, by decide⟩,
    fun h => absurd (h .exactWireNoDrift) (by decide),
    fun h => absurd (axis_floor _ _ h) (by decide)⟩

/-- The canonical trace without its wire certificate. -/
def partialTrace : List Event :=
  [ev .undo 1, ev .subspaceDistortion 1, ev .routingQueries 3, ev .privacyUtilityError 5,
    ev .birthBlameDelay 4, ev .delayedViabilitySlack 0]

/-- **Coverage countermodel (coverage is necessary).** Without a certificate on every axis, a
backed invariant-complete trace reports cost `0 < 294` on the uncovered wire axis. -/
theorem coverage_countermodel :
    (∀ e ∈ partialTrace, Backed e) ∧ OmegaInvariants (run Ledger.empty partialTrace) ∧
    cost (run Ledger.empty partialTrace) .exactWireBits < bound .exactWireBits ∧
    ¬ Covers partialTrace :=
  ⟨allBacked_mem ⟨ev_backed undo_attain, ev_backed distortion_attain, ev_backed routing_attain,
      ev_backed privacy_attain, ev_backed blame_attain, ev_backed slack_attain, trivial⟩,
    fun k => by cases k <;> rfl, by decide, fun h => absurd (h .exactWireBits) (by decide)⟩

end JubileeV8.M35

#print axioms JubileeV8.M35.one_trace_seven_bounds_joint
#print axioms JubileeV8.M35.single_trace_invariants_preserved
#print axioms JubileeV8.M35.separate_optima_not_jointly_attainable
#print axioms JubileeV8.M35.joint_digest_hot_eq_cold_and_perm_invariant
#print axioms JubileeV8.M35.noisy_trace_converges
#print axioms JubileeV8.M35.invariants_necessary_countermodel
#print axioms JubileeV8.M35.coverage_countermodel
#print axioms JubileeV8.M35.axis_sharp
#print axioms JubileeV8.M35.single_axis_forcing
#print axioms JubileeV8.M35.run_perm
#print axioms JubileeV8.M35.kernel_exact
#print axioms JubileeV8.M35.razor_tight_not_viable
#print axioms JubileeV8.M35.privacy_floor
#print axioms JubileeV8.M35.distortion_floor
