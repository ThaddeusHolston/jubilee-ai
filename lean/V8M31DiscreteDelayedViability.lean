/-!
# V8-M31 — O6: exact integer delayed viability kernel (pure `Init`)

Jubilee AI v8.0, Operation Omega Optimality, Stage-2 miner `V8-M31` (pillar O6).
Backend: pure `Init`, Lean 4.36.0, no library imports. Every proof is checked by the kernel;
the only trusted constants are the three standard ones (`propext`, `Classical.choice`,
`Quot.sound`).

## The game (all quantities are exact integers)

* Plant: the explicit-Euler double integrator `q' = q + v`, `v' = v + a`, with a one-sided wall
  `q ≤ qmax`.
* Actuator: saturating, every command is clipped to `[-A, A]`.
* Disturbance: additive, `|w k| ≤ W` at every step.
* Dead time: for the first `d` steps a stale command acts instead of the fresh one.
* Controllers: a strategy `σ : (ℕ → ℤ) → (ℕ → ℤ)` maps the disturbance sequence to a command
  sequence. Strategies may read the *whole* disturbance sequence (clairvoyant). Causal
  strategies, open-loop sequences and closed-loop state-feedback laws are special cases.

## Results

* `saddle_point_discrete_game`: the extremal trajectory (push `A + W` during the dead time,
  `W - A` afterwards) is the exact value of the game at every step: every strategy rides at or
  above it under one explicit oblivious adversary, the braking controller rides at or below it
  under every admissible adversary, and braking against that adversary attains it.
* `kernel_exact_and_maximal`: `Kernel ↔ Viable` for open-loop, causal and clairvoyant
  controllers alike (the information hierarchy collapses), and every sound safe set lies inside
  the kernel.
* `razor_outside_and_inside`, `razor_edge_zero_slack`, `razor_margin_exact`: the breach depth
  and the clearance both equal the extremal margin exactly, and both bounds are attained.
* `forced_collision_causal`: outside the kernel, every closed-loop state-feedback law (which
  induces a strictly causal strategy) breaches the wall.
* `kernel_decidable_finite_horizon`, `kernelCheck_iff`, `game_value_peak`: under `0 ≤ W < A`
  the kernel is decided by an explicit Boolean check over the horizon `d + toNat (v_d)`, and
  the exact worst-case peak of the game is a computable integer.
* `three_necessity_countermodels`: equal authority `W = A` (no horizon exists and the finite
  check is unsound), coasting from inside the kernel, and a benign known stale command.

## Scope (stated explicitly, nothing more is claimed)

* One-sided wall `q ≤ qmax` only. Braking forever is not safe for a two-sided wall, and the
  exact two-sided kernel is not treated here.
* The converse needs an adversarial stale command (countermodel 3).
* Discrete time and exact integers only. There is no bridge to continuous time in this module.
-/

set_option autoImplicit false

namespace JubileeV8.M31

/-! ## 1. Exact integer dynamics -/

/-- State after `k` exact explicit-Euler steps of the integer double integrator. -/
def traj (q0 v0 : Int) (acc : Nat → Int) : Nat → Int × Int
  | 0 => (q0, v0)
  | k + 1 => ((traj q0 v0 acc k).1 + (traj q0 v0 acc k).2, (traj q0 v0 acc k).2 + acc k)

theorem traj_succ_fst (q0 v0 : Int) (acc : Nat → Int) (k : Nat) :
    (traj q0 v0 acc (k + 1)).1 = (traj q0 v0 acc k).1 + (traj q0 v0 acc k).2 := rfl

theorem traj_succ_snd (q0 v0 : Int) (acc : Nat → Int) (k : Nat) :
    (traj q0 v0 acc (k + 1)).2 = (traj q0 v0 acc k).2 + acc k := rfl

/-- **Comparison principle.** A pointwise larger acceleration and a larger initial state give a
pointwise larger position and velocity at every step. -/
theorem traj_mono {q0 v0 q1 v1 : Int} {a b : Nat → Int} (hq : q0 ≤ q1) (hv : v0 ≤ v1)
    (hab : ∀ k, a k ≤ b k) (k : Nat) :
    (traj q0 v0 a k).1 ≤ (traj q1 v1 b k).1 ∧ (traj q0 v0 a k).2 ≤ (traj q1 v1 b k).2 := by
  induction k with
  | zero => exact ⟨hq, hv⟩
  | succ k ih =>
    have h := hab k
    rw [traj_succ_fst, traj_succ_fst, traj_succ_snd, traj_succ_snd]
    omega

/-- **Translation equivariance.** Shifting the initial position shifts every position by the
same amount and leaves every velocity unchanged. -/
theorem traj_shift (q0 v0 c : Int) (acc : Nat → Int) (k : Nat) :
    (traj (q0 + c) v0 acc k).1 = (traj q0 v0 acc k).1 + c ∧
      (traj (q0 + c) v0 acc k).2 = (traj q0 v0 acc k).2 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [traj_succ_fst, traj_succ_fst, traj_succ_snd, traj_succ_snd]
    omega

/-! ## 2. Saturating actuator -/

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

/-! ## 3. The delayed braking game -/

/-- Plant: actuator authority `A`, disturbance bound `W`, dead time `d` steps, wall `qmax`. -/
structure Plant where
  A : Int
  W : Int
  d : Nat
  qmax : Int

/-- Net applied acceleration: the stale command acts during the dead time and the saturated
fresh command acts afterwards. The disturbance is always added. -/
def applied (P : Plant) (stale : Int) (c w : Nat → Int) (k : Nat) : Int :=
  (if k < P.d then clamp P.A stale else clamp P.A (c k)) + w k

/-- Admissible disturbance sequences: `|w k| ≤ W` at every step. -/
def Admissible (P : Plant) (w : Nat → Int) : Prop := ∀ k, -P.W ≤ w k ∧ w k ≤ P.W

/-- Extremal acceleration profile: `A + W` during the dead time, `W - A` afterwards. -/
def extAcc (P : Plant) (k : Nat) : Int := if k < P.d then P.A + P.W else P.W - P.A

/-- The extremal trajectory. -/
def extTraj (P : Plant) (q0 v0 : Int) : Nat → Int × Int := traj q0 v0 (extAcc P)

/-- Run for a command sequence `c`, a stale command and a disturbance sequence. -/
def runT (P : Plant) (q0 v0 stale : Int) (c w : Nat → Int) : Nat → Int × Int :=
  traj q0 v0 (applied P stale c w)

/-- The kernel: the extremal trajectory never passes the wall. -/
def Kernel (P : Plant) (q0 v0 : Int) : Prop := ∀ k, (extTraj P q0 v0 k).1 ≤ P.qmax

/-- Open-loop viability: one fixed command sequence keeps every admissible run behind the wall,
whatever the stale command. -/
def Viable (P : Plant) (q0 v0 : Int) : Prop :=
  ∃ c : Nat → Int, ∀ stale w, Admissible P w → ∀ k, (runT P q0 v0 stale c w k).1 ≤ P.qmax

/-- A strategy maps the disturbance sequence to a command sequence. It may read the whole
disturbance sequence, so it has at least the power of every causal feedback law. -/
abbrev Strategy := (Nat → Int) → (Nat → Int)

/-- Strict causality: the command at step `k` depends only on disturbances before `k`. -/
def Causal (σ : Strategy) : Prop :=
  ∀ w w' : Nat → Int, ∀ k, (∀ j, j < k → w j = w' j) → σ w k = σ w' k

/-- Causal viability: a strictly causal strategy keeps every admissible run behind the wall. -/
def ViableCausal (P : Plant) (q0 v0 : Int) : Prop :=
  ∃ σ : Strategy, Causal σ ∧
    ∀ stale w, Admissible P w → ∀ k, (runT P q0 v0 stale (σ w) w k).1 ≤ P.qmax

/-- Clairvoyant viability: a strategy that knows the stale command and the whole disturbance
sequence in advance keeps every admissible run behind the wall. -/
def ViableClair (P : Plant) (q0 v0 : Int) : Prop :=
  ∃ σ : Int → Strategy,
    ∀ stale w, Admissible P w → ∀ k, (runT P q0 v0 stale (σ stale w) w k).1 ≤ P.qmax

/-- The oblivious adversary: maximal push at every step. -/
def advW (P : Plant) : Nat → Int := fun _ => P.W

/-- The certified controller: full braking command at every step. -/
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

theorem brake_adv_acc (P : Plant) (hA : 0 ≤ P.A) (k : Nat) :
    applied P P.A (brake P) (advW P) k = extAcc P k := by
  have h2 := clamp_top hA
  have h3 := clamp_bot hA
  by_cases h : k < P.d <;> simp only [extAcc, applied, brake, advW, h, ↓reduceIte] <;> omega

/-! ## 4. Saddle point -/

/-- **Lower envelope.** Under the oblivious adversary (stale command `A`, push `W`), every
strategy, causal or clairvoyant, rides at or above the extremal trajectory. -/
theorem every_strategy_above (P : Plant) (hA : 0 ≤ P.A) (q0 v0 : Int) (σ : Strategy)
    (k : Nat) : (extTraj P q0 v0 k).1 ≤ (runT P q0 v0 P.A (σ (advW P)) (advW P) k).1 :=
  (traj_mono (Int.le_refl q0) (Int.le_refl v0) (ext_le_adv P hA (σ (advW P))) k).1

/-- **Upper envelope.** The braking controller stays at or below the extremal trajectory under
every admissible disturbance and every stale command. -/
theorem brake_below (P : Plant) (hA : 0 ≤ P.A) (q0 v0 stale : Int) (w : Nat → Int)
    (hw : Admissible P w) (k : Nat) :
    (runT P q0 v0 stale (brake P) w k).1 ≤ (extTraj P q0 v0 k).1 :=
  (traj_mono (Int.le_refl q0) (Int.le_refl v0) (brake_le_ext P hA stale w hw) k).1

/-- **Attainment.** Braking against the oblivious adversary reproduces the extremal trajectory
exactly (positions and velocities). -/
theorem brake_attains (P : Plant) (hA : 0 ≤ P.A) (q0 v0 : Int) :
    runT P q0 v0 P.A (brake P) (advW P) = extTraj P q0 v0 := by
  unfold runT extTraj
  rw [show applied P P.A (brake P) (advW P) = extAcc P from
    funext fun k => brake_adv_acc P hA k]

/-- **`saddle_point_discrete_game` (`Upper == Lower`).** The extremal trajectory is the exact
value of the delayed braking game at every step: every strategy (causal or clairvoyant) is at
or above it under the explicit adversary, braking is at or below it under every admissible
adversary and every stale command, and braking against the explicit adversary attains it. -/
theorem saddle_point_discrete_game (P : Plant) (hA : 0 ≤ P.A) (q0 v0 : Int) :
    (∀ σ : Strategy, ∀ k,
      (extTraj P q0 v0 k).1 ≤ (runT P q0 v0 P.A (σ (advW P)) (advW P) k).1) ∧
    (∀ stale w, Admissible P w → ∀ k,
      (runT P q0 v0 stale (brake P) w k).1 ≤ (extTraj P q0 v0 k).1) ∧
    runT P q0 v0 P.A (brake P) (advW P) = extTraj P q0 v0 :=
  ⟨fun σ k => every_strategy_above P hA q0 v0 σ k,
    fun stale w hw k => brake_below P hA q0 v0 stale w hw k,
    brake_attains P hA q0 v0⟩

/-! ## 5. Exact kernel, information collapse and maximality -/

theorem kernel_to_viable (P : Plant) (hA : 0 ≤ P.A) {q0 v0 : Int} (hK : Kernel P q0 v0) :
    Viable P q0 v0 :=
  ⟨brake P, fun stale w hw k => Int.le_trans (brake_below P hA q0 v0 stale w hw k) (hK k)⟩

theorem kernel_to_viableCausal (P : Plant) (hA : 0 ≤ P.A) {q0 v0 : Int}
    (hK : Kernel P q0 v0) : ViableCausal P q0 v0 :=
  ⟨fun _ => brake P, fun _ _ _ _ => rfl,
    fun stale w hw k => Int.le_trans (brake_below P hA q0 v0 stale w hw k) (hK k)⟩

theorem viable_to_viableClair (P : Plant) {q0 v0 : Int} (h : Viable P q0 v0) :
    ViableClair P q0 v0 := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun _ _ => c, hc⟩

theorem viableCausal_to_viableClair (P : Plant) {q0 v0 : Int} (h : ViableCausal P q0 v0) :
    ViableClair P q0 v0 := by
  obtain ⟨σ, _, hσ⟩ := h
  exact ⟨fun _ => σ, hσ⟩

/-- Clairvoyant viability already forces kernel membership. -/
theorem viableClair_to_kernel (P : Plant) (hA : 0 ≤ P.A) (hW : 0 ≤ P.W) {q0 v0 : Int}
    (h : ViableClair P q0 v0) : Kernel P q0 v0 := by
  obtain ⟨σ, hσ⟩ := h
  intro k
  exact Int.le_trans (every_strategy_above P hA q0 v0 (σ P.A) k)
    (hσ P.A (advW P) (advW_admissible P hW) k)

/-- **Exact viability kernel.** A state is viable iff the extremal trajectory never passes the
wall. -/
theorem kernel_exact (P : Plant) (hA : 0 ≤ P.A) (hW : 0 ≤ P.W) (q0 v0 : Int) :
    Kernel P q0 v0 ↔ Viable P q0 v0 :=
  ⟨kernel_to_viable P hA,
    fun h => viableClair_to_kernel P hA hW (viable_to_viableClair P h)⟩

/-- **`kernel_exact_and_maximal`.** The kernel is exactly the open-loop, the causal and the
clairvoyant viability set (information beyond the plant state cannot enlarge it), every sound
safe set lies inside it, and the kernel itself is sound. -/
theorem kernel_exact_and_maximal (P : Plant) (hA : 0 ≤ P.A) (hW : 0 ≤ P.W) :
    (∀ q v, Kernel P q v ↔ Viable P q v) ∧
    (∀ q v, Kernel P q v ↔ ViableCausal P q v) ∧
    (∀ q v, Kernel P q v ↔ ViableClair P q v) ∧
    (∀ C : Int → Int → Prop, (∀ q v, C q v → ViableClair P q v) →
      ∀ q v, C q v → Kernel P q v) ∧
    (∀ q v, Kernel P q v → Viable P q v) :=
  ⟨fun q v => kernel_exact P hA hW q v,
    fun _ _ => ⟨kernel_to_viableCausal P hA,
      fun h => viableClair_to_kernel P hA hW (viableCausal_to_viableClair P h)⟩,
    fun _ _ => ⟨fun h => viable_to_viableClair P (kernel_to_viable P hA h),
      viableClair_to_kernel P hA hW⟩,
    fun _ hC q v hq => viableClair_to_kernel P hA hW (hC q v hq),
    fun _ _ hq => kernel_to_viable P hA hq⟩

/-! ## 6. Razor edge: exact breach depth and exact clearance -/

/-- **Forced breach depth.** If the extremal trajectory reaches `qmax + eps` at step `k`, then
under the explicit adversary every strategy reaches at least `qmax + eps` at step `k`. -/
theorem razor_outside (P : Plant) (hA : 0 ≤ P.A) {q0 v0 eps : Int} {k : Nat}
    (hk : P.qmax + eps ≤ (extTraj P q0 v0 k).1) (σ : Strategy) :
    P.qmax + eps ≤ (runT P q0 v0 P.A (σ (advW P)) (advW P) k).1 :=
  Int.le_trans hk (every_strategy_above P hA q0 v0 σ k)

/-- **Guaranteed clearance.** Extremal clearance `eps` gives clearance `eps` for the braking
controller under every admissible disturbance and every stale command. -/
theorem razor_inside (P : Plant) (hA : 0 ≤ P.A) {q0 v0 eps : Int}
    (hin : ∀ k, (extTraj P q0 v0 k).1 + eps ≤ P.qmax) (stale : Int) (w : Nat → Int)
    (hw : Admissible P w) (k : Nat) : (runT P q0 v0 stale (brake P) w k).1 + eps ≤ P.qmax := by
  have h1 := brake_below P hA q0 v0 stale w hw k
  have h2 := hin k
  omega

/-- **`razor_outside_and_inside`.** Both razor bounds hold and both are attained: the forced
breach depth is exactly the extremal excess (braking reaches it and no strategy does better),
and the guaranteed clearance is exactly the extremal clearance (the explicit adversary drives
the braking controller onto the extremal trajectory). -/
theorem razor_outside_and_inside (P : Plant) (hA : 0 ≤ P.A) (q0 v0 eps : Int) :
    (∀ k, P.qmax + eps ≤ (extTraj P q0 v0 k).1 →
      (∀ σ : Strategy, P.qmax + eps ≤ (runT P q0 v0 P.A (σ (advW P)) (advW P) k).1) ∧
      (runT P q0 v0 P.A (brake P) (advW P) k).1 = (extTraj P q0 v0 k).1) ∧
    ((∀ k, (extTraj P q0 v0 k).1 + eps ≤ P.qmax) →
      (∀ stale w, Admissible P w → ∀ k,
        (runT P q0 v0 stale (brake P) w k).1 + eps ≤ P.qmax) ∧
      ∀ k, (runT P q0 v0 P.A (brake P) (advW P) k).1 = (extTraj P q0 v0 k).1) := by
  have att : ∀ k, (runT P q0 v0 P.A (brake P) (advW P) k).1 = (extTraj P q0 v0 k).1 :=
    fun k => by rw [brake_attains P hA q0 v0]
  exact ⟨fun k hk => ⟨fun σ => razor_outside P hA hk σ, att k⟩,
    fun hin => ⟨fun stale w hw k => razor_inside P hA hin stale w hw k, att⟩⟩

/-- **Zero slack on the razor edge.** If the extremal trajectory touches the wall, then moving
the initial position one unit toward the wall leaves the kernel, and every strategy then
breaches by at least one unit. -/
theorem razor_edge_zero_slack (P : Plant) (hA : 0 ≤ P.A) {q0 v0 : Int} {k : Nat}
    (edge : (extTraj P q0 v0 k).1 = P.qmax) :
    ¬ Kernel P (q0 + 1) v0 ∧
      ∀ σ : Strategy, P.qmax + 1 ≤ (runT P (q0 + 1) v0 P.A (σ (advW P)) (advW P) k).1 := by
  have s := (traj_shift q0 v0 1 (extAcc P) k).1
  have hk : P.qmax + 1 ≤ (extTraj P (q0 + 1) v0 k).1 := by
    unfold extTraj at edge ⊢
    omega
  exact ⟨fun hK => by have := hK k; omega, fun σ => razor_outside P hA hk σ⟩

/-! ## 7. Forced collision for every strategy and for every causal closed loop -/

/-- **Forced collision outside the kernel.** Every strategy, causal or clairvoyant, breaches
the wall under the explicit oblivious adversary. -/
theorem forced_collision (P : Plant) (hA : 0 ≤ P.A) {q0 v0 : Int} (out : ¬ Kernel P q0 v0)
    (σ : Strategy) : ∃ k, P.qmax < (runT P q0 v0 P.A (σ (advW P)) (advW P) k).1 :=
  Classical.byContradiction fun hne => out fun k =>
    Classical.byContradiction fun hk => hne ⟨k, by
      have := every_strategy_above P hA q0 v0 σ k
      omega⟩

/-- Closed loop under a state-feedback law `κ (q, v)`: after the dead time the saturated
command `κ` of the *current* state acts. -/
def clTraj (P : Plant) (q0 v0 stale : Int) (κ : Int → Int → Int) (w : Nat → Int) :
    Nat → Int × Int
  | 0 => (q0, v0)
  | k + 1 =>
    ((clTraj P q0 v0 stale κ w k).1 + (clTraj P q0 v0 stale κ w k).2,
      (clTraj P q0 v0 stale κ w k).2 +
        ((if k < P.d then clamp P.A stale else
          clamp P.A (κ (clTraj P q0 v0 stale κ w k).1 (clTraj P q0 v0 stale κ w k).2)) + w k))

theorem clTraj_succ (P : Plant) (q0 v0 stale : Int) (κ : Int → Int → Int) (w : Nat → Int)
    (k : Nat) :
    clTraj P q0 v0 stale κ w (k + 1) =
      ((clTraj P q0 v0 stale κ w k).1 + (clTraj P q0 v0 stale κ w k).2,
        (clTraj P q0 v0 stale κ w k).2 +
          ((if k < P.d then clamp P.A stale else
            clamp P.A (κ (clTraj P q0 v0 stale κ w k).1 (clTraj P q0 v0 stale κ w k).2)) +
              w k)) := rfl

/-- The command sequence a feedback law actually issues along its closed loop. -/
def feedbackCmd (P : Plant) (q0 v0 stale : Int) (κ : Int → Int → Int) (w : Nat → Int)
    (k : Nat) : Int :=
  κ (clTraj P q0 v0 stale κ w k).1 (clTraj P q0 v0 stale κ w k).2

/-- The strategy induced by a feedback law. -/
def feedbackStrategy (P : Plant) (q0 v0 stale : Int) (κ : Int → Int → Int) : Strategy :=
  fun w => feedbackCmd P q0 v0 stale κ w

theorem runT_succ (P : Plant) (q0 v0 stale : Int) (c w : Nat → Int) (k : Nat) :
    runT P q0 v0 stale c w (k + 1) =
      ((runT P q0 v0 stale c w k).1 + (runT P q0 v0 stale c w k).2,
        (runT P q0 v0 stale c w k).2 + applied P stale c w k) := rfl

/-- The closed loop is the run of its own issued command sequence. -/
theorem clTraj_eq_runT (P : Plant) (q0 v0 stale : Int) (κ : Int → Int → Int)
    (w : Nat → Int) (k : Nat) :
    clTraj P q0 v0 stale κ w k = runT P q0 v0 stale (feedbackCmd P q0 v0 stale κ w) w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [clTraj_succ, runT_succ, ← ih]
    all_goals rfl

/-- The closed-loop state at step `k` depends only on disturbances before `k`. -/
theorem clTraj_causal (P : Plant) (q0 v0 stale : Int) (κ : Int → Int → Int)
    (w w' : Nat → Int) (k : Nat) :
    (∀ j, j < k → w j = w' j) → clTraj P q0 v0 stale κ w k = clTraj P q0 v0 stale κ w' k := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    rw [clTraj_succ, clTraj_succ, ih (fun j hj => h j (by omega)), h k (by omega)]

/-- Every state-feedback law induces a strictly causal strategy. -/
theorem feedbackStrategy_causal (P : Plant) (q0 v0 stale : Int) (κ : Int → Int → Int) :
    Causal (feedbackStrategy P q0 v0 stale κ) := by
  intro w w' k h
  show κ (clTraj P q0 v0 stale κ w k).1 (clTraj P q0 v0 stale κ w k).2 =
    κ (clTraj P q0 v0 stale κ w' k).1 (clTraj P q0 v0 stale κ w' k).2
  rw [clTraj_causal P q0 v0 stale κ w w' k h]

/-- **`forced_collision_causal`.** Outside the kernel, every closed-loop state-feedback law
`κ : ℤ → ℤ → ℤ` (an arbitrary function, no continuity or linearity assumed) is strictly
causal and still breaches the wall under the explicit adversary; so does every causal
strategy. -/
theorem forced_collision_causal (P : Plant) (hA : 0 ≤ P.A) {q0 v0 : Int}
    (out : ¬ Kernel P q0 v0) :
    (∀ κ : Int → Int → Int, Causal (feedbackStrategy P q0 v0 P.A κ) ∧
      ∃ k, P.qmax < (clTraj P q0 v0 P.A κ (advW P) k).1) ∧
    (∀ σ : Strategy, Causal σ →
      ∃ k, P.qmax < (runT P q0 v0 P.A (σ (advW P)) (advW P) k).1) := by
  refine ⟨fun κ => ⟨feedbackStrategy_causal P q0 v0 P.A κ, ?_⟩,
    fun σ _ => forced_collision P hA out σ⟩
  obtain ⟨k, hk⟩ := forced_collision P hA out (feedbackStrategy P q0 v0 P.A κ)
  refine ⟨k, ?_⟩
  rw [clTraj_eq_runT]
  exact hk

/-! ## 8. Finite horizon, executable checker and exact game value -/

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

/-- With braking authority, the kernel is decided by any horizon `H ≥ d` at which the extremal
velocity is non-positive. -/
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

/-- Under strict authority the extremal velocity drops by at least one per step after the
dead time. -/
theorem vel_drop (P : Plant) (hAW : P.W < P.A) (q0 v0 : Int) (j : Nat) :
    (extTraj P q0 v0 (P.d + j)).2 + j ≤ (extTraj P q0 v0 P.d).2 := by
  induction j with
  | zero =>
    show (extTraj P q0 v0 P.d).2 + ((0 : Nat) : Int) ≤ (extTraj P q0 v0 P.d).2
    omega
  | succ j ih =>
    have e := ext_after P (k := P.d + j) (by omega)
    show (traj q0 v0 (extAcc P) (P.d + j + 1)).2 + ((j + 1 : Nat) : Int) ≤
      (traj q0 v0 (extAcc P) P.d).2
    rw [traj_succ_snd]
    unfold extTraj at ih
    omega

/-- The explicit certificate horizon `d + toNat (v_d)`. -/
def horizon (P : Plant) (q0 v0 : Int) : Nat := P.d + (extTraj P q0 v0 P.d).2.toNat

/-- The explicit horizon always works under strict braking authority `W < A`. -/
theorem horizon_works (P : Plant) (hAW : P.W < P.A) (q0 v0 : Int) :
    P.d ≤ horizon P q0 v0 ∧ (extTraj P q0 v0 (horizon P q0 v0)).2 ≤ 0 := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have := vel_drop P hAW q0 v0 (extTraj P q0 v0 P.d).2.toNat
  unfold horizon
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

theorem checkUpTo_complete (f : Nat → Bool) (n : Nat) :
    (∀ k, k ≤ n → f k = true) → checkUpTo f n = true := by
  induction n with
  | zero => intro h; exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    intro h
    simp only [checkUpTo, Bool.and_eq_true]
    exact ⟨h (n + 1) (Nat.le_refl _), ih (fun k hk => h k (by omega))⟩

/-- **The runtime algorithm.** Check the extremal positions up to the explicit horizon. -/
def kernelCheck (P : Plant) (q0 v0 : Int) : Bool :=
  checkUpTo (fun k => decide ((extTraj P q0 v0 k).1 ≤ P.qmax)) (horizon P q0 v0)

/-- **The runtime algorithm is exactly correct** under `0 ≤ W < A`. -/
theorem kernelCheck_iff (P : Plant) (hW : 0 ≤ P.W) (hAW : P.W < P.A) (q0 v0 : Int) :
    kernelCheck P q0 v0 = true ↔ Viable P q0 v0 := by
  obtain ⟨hH, hv⟩ := horizon_works P hAW q0 v0
  rw [← kernel_exact P (by omega) hW q0 v0, kernel_finite P (Int.le_of_lt hAW) hH hv]
  constructor
  · intro h k hk
    exact of_decide_eq_true (checkUpTo_sound
      (fun k => decide ((extTraj P q0 v0 k).1 ≤ P.qmax)) (horizon P q0 v0) h k hk)
  · intro h
    exact checkUpTo_complete (fun k => decide ((extTraj P q0 v0 k).1 ≤ P.qmax))
      (horizon P q0 v0) (fun k hk => decide_eq_true (h k hk))

/-- Viability is decidable under `0 ≤ W < A`, by the certified checker. -/
def viableDecidable (P : Plant) (hW : 0 ≤ P.W) (hAW : P.W < P.A) (q0 v0 : Int) :
    Decidable (Viable P q0 v0) :=
  decidable_of_iff _ (kernelCheck_iff P hW hAW q0 v0)

/-- Integer maximum, written out so that every proof is a case split. -/
def imax (a b : Int) : Int := if a ≤ b then b else a

/-- Running maximum of `f 0, …, f n`. -/
def maxUpTo (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => imax (f (n + 1)) (maxUpTo f n)

theorem le_maxUpTo (f : Nat → Int) (n : Nat) : ∀ k, k ≤ n → f k ≤ maxUpTo f n := by
  induction n with
  | zero =>
    intro k hk
    have e : k = 0 := by omega
    subst e
    exact Int.le_refl _
  | succ n ih =>
    intro k hk
    show f k ≤ imax (f (n + 1)) (maxUpTo f n)
    unfold imax
    by_cases e : k = n + 1
    · subst e
      split <;> omega
    · have h := ih k (by omega)
      split <;> omega

theorem maxUpTo_attained (f : Nat → Int) (n : Nat) : ∃ k, k ≤ n ∧ maxUpTo f n = f k := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ n ih =>
    obtain ⟨j, hj, e⟩ := ih
    show ∃ k, k ≤ n + 1 ∧ imax (f (n + 1)) (maxUpTo f n) = f k
    unfold imax
    split
    · exact ⟨j, by omega, e⟩
    · exact ⟨n + 1, Nat.le_refl _, rfl⟩

/-- The extremal peak: the largest extremal position up to the certificate horizon. -/
def peak (P : Plant) (q0 v0 : Int) : Int :=
  maxUpTo (fun k => (extTraj P q0 v0 k).1) (horizon P q0 v0)

/-- Under `W < A` the peak is the supremum of the whole infinite extremal trajectory, and it is
attained at a step within the horizon. -/
theorem peak_sup (P : Plant) (hAW : P.W < P.A) (q0 v0 : Int) :
    (∀ k, (extTraj P q0 v0 k).1 ≤ peak P q0 v0) ∧
      ∃ k, k ≤ horizon P q0 v0 ∧ (extTraj P q0 v0 k).1 = peak P q0 v0 := by
  obtain ⟨hH, hv⟩ := horizon_works P hAW q0 v0
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hk : k ≤ horizon P q0 v0
    · exact le_maxUpTo (fun k => (extTraj P q0 v0 k).1) _ k hk
    · have e : horizon P q0 v0 + (k - horizon P q0 v0) = k := by omega
      have t := (tail_down P (Int.le_of_lt hAW) hH hv (k - horizon P q0 v0)).1
      rw [e] at t
      have m := le_maxUpTo (fun k => (extTraj P q0 v0 k).1) (horizon P q0 v0)
        (horizon P q0 v0) (Nat.le_refl _)
      exact Int.le_trans t m
  · obtain ⟨k, hk, e⟩ := maxUpTo_attained (fun k => (extTraj P q0 v0 k).1) (horizon P q0 v0)
    exact ⟨k, hk, e.symm⟩

/-- **Exact game value.** Under `0 ≤ W < A` the worst-case peak position of the delayed game is
the computable integer `peak`: the explicit adversary forces every strategy to reach it at one
step, braking never exceeds it against any admissible adversary, and braking attains it. -/
theorem game_value_peak (P : Plant) (hW : 0 ≤ P.W) (hAW : P.W < P.A) (q0 v0 : Int) :
    (∃ k, ∀ σ : Strategy, peak P q0 v0 ≤ (runT P q0 v0 P.A (σ (advW P)) (advW P) k).1) ∧
    (∀ stale w, Admissible P w → ∀ k, (runT P q0 v0 stale (brake P) w k).1 ≤ peak P q0 v0) ∧
    (∃ k, (runT P q0 v0 P.A (brake P) (advW P) k).1 = peak P q0 v0) := by
  have hA : 0 ≤ P.A := by omega
  obtain ⟨hsup, k, _, e⟩ := peak_sup P hAW q0 v0
  refine ⟨⟨k, fun σ => ?_⟩, fun stale w hw j => ?_, ⟨k, ?_⟩⟩
  · rw [← e]
    exact every_strategy_above P hA q0 v0 σ k
  · exact Int.le_trans (brake_below P hA q0 v0 stale w hw j) (hsup j)
  · rw [brake_attains P hA q0 v0]
    exact e

/-- **Exact margin.** Under `W < A`, a clearance `eps` holds along the whole extremal trajectory
iff `peak + eps ≤ qmax`; so the clearance and the breach depth are both `qmax - peak`. -/
theorem razor_margin_exact (P : Plant) (hAW : P.W < P.A) (q0 v0 eps : Int) :
    (∀ k, (extTraj P q0 v0 k).1 + eps ≤ P.qmax) ↔ peak P q0 v0 + eps ≤ P.qmax := by
  obtain ⟨hsup, k, _, e⟩ := peak_sup P hAW q0 v0
  constructor
  · intro h
    have := h k
    omega
  · intro h j
    have := hsup j
    omega

/-- **`kernel_decidable_finite_horizon`.** Under `0 ≤ W < A`: the explicit horizon works, the
kernel is the finite check up to it, the Boolean runtime algorithm decides viability exactly,
and viability is the single integer comparison `peak ≤ qmax`. -/
theorem kernel_decidable_finite_horizon (P : Plant) (hW : 0 ≤ P.W) (hAW : P.W < P.A)
    (q0 v0 : Int) :
    (P.d ≤ horizon P q0 v0 ∧ (extTraj P q0 v0 (horizon P q0 v0)).2 ≤ 0) ∧
    (Viable P q0 v0 ↔ ∀ k, k ≤ horizon P q0 v0 → (extTraj P q0 v0 k).1 ≤ P.qmax) ∧
    (kernelCheck P q0 v0 = true ↔ Viable P q0 v0) ∧
    (Viable P q0 v0 ↔ peak P q0 v0 ≤ P.qmax) := by
  have hA : 0 ≤ P.A := by omega
  obtain ⟨hH, hv⟩ := horizon_works P hAW q0 v0
  refine ⟨⟨hH, hv⟩, ?_, kernelCheck_iff P hW hAW q0 v0, ?_⟩
  · rw [← kernel_exact P hA hW q0 v0]
    exact kernel_finite P (Int.le_of_lt hAW) hH hv
  · rw [← kernel_exact P hA hW q0 v0]
    have m := razor_margin_exact P hAW q0 v0 0
    constructor
    · intro hK
      have := m.1 (fun k => by have := hK k; omega)
      omega
    · intro hp k
      have := m.2 (by omega) k
      omega

/-! ## 9. Concrete nontrivial witnesses (decided by the kernel) -/

/-- Plant `A = 3`, `W = 1`, dead time `2`, wall `38`: push `4`, net brake `2`. -/
def P0 : Plant := ⟨3, 1, 2, 38⟩
/-- The same plant with the wall one unit closer. -/
def P0n : Plant := ⟨3, 1, 2, 37⟩
/-- Plant `A = 5`, `W = 2`, dead time `3`, wall `66`: push `7`, net brake `3`. -/
def P1 : Plant := ⟨5, 2, 3, 66⟩
/-- The same plant with the wall one unit closer. -/
def P1n : Plant := ⟨5, 2, 3, 65⟩

/-- **Witness 1 (razor edge).** For `P0` the state `(0, 2)` has horizon `12`, extremal peak
exactly `38 = qmax`; the checker accepts it, so it is viable, and the state one unit closer is
outside the kernel. All hypotheses of the decidability theorem hold (`0 ≤ 1 < 3`). -/
theorem witness_P0_razor :
    (0 ≤ P0.W ∧ P0.W < P0.A) ∧ horizon P0 0 2 = 12 ∧ peak P0 0 2 = 38 ∧
      kernelCheck P0 0 2 = true ∧ Viable P0 0 2 ∧ Kernel P0 0 2 ∧ ¬ Kernel P0 1 2 := by
  have hc : kernelCheck P0 0 2 = true := by decide
  have hv : Viable P0 0 2 := (kernelCheck_iff P0 (by decide) (by decide) 0 2).1 hc
  have hk : Kernel P0 0 2 := (kernel_exact P0 (by decide) (by decide) 0 2).2 hv
  have he : (extTraj P0 0 2 7).1 = P0.qmax := by decide
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, hc, hv, hk, ?_⟩
  have z := (razor_edge_zero_slack P0 (by decide) he).1
  exact z

/-- **Witness 1′ (forced collision at the razor edge).** With the wall at `37`, every strategy
reaches at least `38` at step `7`, and braking reaches exactly `38`. -/
theorem witness_P0n_collision :
    (∀ σ : Strategy, P0n.qmax + 1 ≤ (runT P0n 0 2 P0n.A (σ (advW P0n)) (advW P0n) 7).1) ∧
      (runT P0n 0 2 P0n.A (brake P0n) (advW P0n) 7).1 = 38 :=
  ⟨fun σ => razor_outside P0n (by decide) (k := 7) (by decide) σ, by decide⟩

/-- **Witness 2 (longer dead time, net brake 3).** For `P1` the state `(-50, 1)` has horizon
`25` and peak exactly `66 = qmax`, so it is viable; with the wall at `65` every strategy reaches
at least `66` at step `11`. -/
theorem witness_P1 :
    horizon P1 (-50) 1 = 25 ∧ peak P1 (-50) 1 = 66 ∧ Viable P1 (-50) 1 ∧
      ¬ Viable P1n (-50) 1 ∧
      ∀ σ : Strategy, P1n.qmax + 1 ≤ (runT P1n (-50) 1 P1n.A (σ (advW P1n)) (advW P1n) 11).1 := by
  have hc : kernelCheck P1 (-50) 1 = true := by decide
  have hn : kernelCheck P1n (-50) 1 = false := by decide
  refine ⟨by decide, by decide, (kernelCheck_iff P1 (by decide) (by decide) (-50) 1).1 hc,
    fun hv => ?_, fun σ => razor_outside P1n (by decide) (k := 11) (by decide) σ⟩
  have := (kernelCheck_iff P1n (by decide) (by decide) (-50) 1).2 hv
  rw [hn] at this
  exact Bool.noConfusion this

/-! ## 10. Necessity countermodels -/

/-- No braking authority: `A = W = 1`, no dead time. -/
def Pz (qmax : Int) : Plant := ⟨1, 1, 0, qmax⟩

theorem pz_traj (qmax : Int) (k : Nat) :
    (extTraj (Pz qmax) 0 1 k).1 = (k : Int) ∧ (extTraj (Pz qmax) 0 1 k).2 = 1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have e := ext_after (Pz qmax) (k := k) (Nat.zero_le k)
    change extAcc (Pz qmax) k = 1 - 1 at e
    show (traj 0 1 (extAcc (Pz qmax)) (k + 1)).1 = ((k + 1 : Nat) : Int) ∧
      (traj 0 1 (extAcc (Pz qmax)) (k + 1)).2 = 1
    rw [traj_succ_fst, traj_succ_snd]
    unfold extTraj at ih
    omega

/-- **Countermodel 1 (`W < A` is needed).** With equal authority `W = A`, the moving state
`(0, 1)` is outside the kernel for every wall, so no controller, even a clairvoyant one, saves
it; no certificate horizon exists (the extremal velocity is `1` forever); and the finite
checker is unsound (it accepts `(0, 1)` for the wall `5` although the state is not viable). -/
theorem no_authority_countermodel :
    (∀ qmax : Int, ¬ Kernel (Pz qmax) 0 1 ∧ ¬ ViableClair (Pz qmax) 0 1 ∧
      ¬ Viable (Pz qmax) 0 1 ∧ ∀ H : Nat, ¬ (extTraj (Pz qmax) 0 1 H).2 ≤ 0) ∧
    kernelCheck (Pz 5) 0 1 = true := by
  refine ⟨fun qmax => ?_, by decide⟩
  have nk : ¬ Kernel (Pz qmax) 0 1 := by
    intro hK
    have h := hK (qmax.toNat + 1)
    have e := (pz_traj qmax (qmax.toNat + 1)).1
    change (extTraj (Pz qmax) 0 1 (qmax.toNat + 1)).1 ≤ qmax at h
    omega
  have hA : (0 : Int) ≤ (Pz qmax).A := by show (0 : Int) ≤ 1; decide
  have hW : (0 : Int) ≤ (Pz qmax).W := by show (0 : Int) ≤ 1; decide
  have nc : ¬ ViableClair (Pz qmax) 0 1 := fun h => nk (viableClair_to_kernel _ hA hW h)
  refine ⟨nk, nc, fun h => nc (viable_to_viableClair _ h), fun H hH => ?_⟩
  have := (pz_traj qmax H).2
  omega

/-- **Countermodel 2 (sufficiency is `∃`, not `∀`).** From the kernel state `(0, 2)` of `P0`,
the coasting controller `c ≡ 0` (causal, open-loop) breaches under an admissible adversary. -/
theorem coast_countermodel :
    Kernel P0 0 2 ∧ Causal (fun _ => fun _ => (0 : Int)) ∧ Admissible P0 (advW P0) ∧
      P0.qmax < (runT P0 0 2 P0.A (fun _ => 0) (advW P0) 5).1 ∧
      (runT P0 0 2 P0.A (fun _ => 0) (advW P0) 5).1 = 41 :=
  ⟨witness_P0_razor.2.2.2.2.2.1, fun _ _ _ _ => rfl, advW_admissible P0 (by decide),
    by decide, by decide⟩

/-- With a known braking stale command, the dead time is harmless: the run stays below the
zero-delay extremal trajectory. -/
theorem known_stale_brake (P : Plant) (hA : 0 ≤ P.A) (w : Nat → Int) (hw : Admissible P w)
    (q0 v0 : Int) (k : Nat) :
    (runT P q0 v0 (-P.A) (brake P) w k).1 ≤ (extTraj { P with d := 0 } q0 v0 k).1 := by
  refine (traj_mono (Int.le_refl q0) (Int.le_refl v0) (fun k => ?_) k).1
  have h2 := clamp_bot hA
  have h3 := (hw k).2
  have h0 : ¬ k < 0 := Nat.not_lt_zero k
  by_cases h : k < P.d <;> simp only [extAcc, applied, brake, h, h0, ↓reduceIte] <;> omega

/-- **Countermodel 3 (the adversarial stale command is needed).** `(0, 2)` is outside the
kernel of `P0n`, yet with a stale command known to be a full brake the braking controller is
safe against every admissible disturbance. -/
theorem stale_countermodel :
    ¬ Kernel P0n 0 2 ∧
      ∀ w, Admissible P0n w → ∀ k, (runT P0n 0 2 (-P0n.A) (brake P0n) w k).1 ≤ P0n.qmax := by
  constructor
  · intro hK
    have h := hK 7
    have e : (extTraj P0n 0 2 7).1 = 38 := by decide
    change (extTraj P0n 0 2 7).1 ≤ 37 at h
    omega
  · intro w hw k
    have hc : kernelCheck { P0n with d := 0 } 0 2 = true := by decide
    have hz : Kernel { P0n with d := 0 } 0 2 :=
      (kernel_exact { P0n with d := 0 } (by decide) (by decide) 0 2).2
        ((kernelCheck_iff { P0n with d := 0 } (by decide) (by decide) 0 2).1 hc)
    exact Int.le_trans (known_stale_brake P0n (by decide) w hw 0 2 k) (hz k)

/-- **`three_necessity_countermodels`.** Each hypothesis of the main theorems is needed:
(1) strict authority `W < A` for the horizon and the checker, (2) "some controller", not
"every controller", inside the kernel, and (3) an adversarial stale command for the converse. -/
theorem three_necessity_countermodels :
    ((∀ qmax : Int, ¬ Viable (Pz qmax) 0 1 ∧ ∀ H : Nat, ¬ (extTraj (Pz qmax) 0 1 H).2 ≤ 0) ∧
      kernelCheck (Pz 5) 0 1 = true ∧ ¬ Viable (Pz 5) 0 1) ∧
    (Kernel P0 0 2 ∧ P0.qmax < (runT P0 0 2 P0.A (fun _ => 0) (advW P0) 5).1) ∧
    (¬ Kernel P0n 0 2 ∧
      ∀ w, Admissible P0n w → ∀ k, (runT P0n 0 2 (-P0n.A) (brake P0n) w k).1 ≤ P0n.qmax) :=
  ⟨⟨fun qmax => ⟨(no_authority_countermodel.1 qmax).2.2.1,
      (no_authority_countermodel.1 qmax).2.2.2⟩,
    no_authority_countermodel.2, (no_authority_countermodel.1 5).2.2.1⟩,
    ⟨coast_countermodel.1, coast_countermodel.2.2.2.1⟩,
    stale_countermodel⟩

end JubileeV8.M31
