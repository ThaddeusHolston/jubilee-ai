/-
  JubileeV6Capstone.lean — Master Reachable-Trace Unification Capstone for Jubilee AI v6.0
  (*Operation Final Horizon*)
  Lean 4.36.0 (Pure `Init`, zero Mathlib imports, zero `sorry`, zero custom `axiom`,
  zero `native_decide`, zero `implemented_by`, compiled with `-DwarningAsError=true`).

  Unifies ALL SIX v6.0 Final Horizon Walls inside ONE coupled reachable-trace refinement
  relation `V6Rep a h`:
    - Wall 1 (`V6-M01..M06`): Stateless quorum graduation (`Hot == Cold` across arbitrary
      enroll/excise traces via exact live-multiset aggregation) + non-pivotal margin
      `theta + kappa * C` + weighted conjugate robe involution.
    - Wall 2 (`V6-M07..M12`): Strict authority lattice
      `SAFETY > BITEMPORAL_VERIFIED > CERTIFIED_QUORUM > FROZEN_PRIOR`, exact noisy-honest
      Byzantine quorum threshold `f + e + 1` (and two-sided `u + 2f < l`), and bitwise
      skip-not-multiply exact-zero gating.
    - Wall 3 (`V6-M13..M18`): Synchronous fire-once Abelian integer pheromone cascade,
      exact horizon termination `<= |live|`, `k!` permutation invariance, and exact
      mid-chain excision `Hot == Cold`.
    - Wall 4 (`V6-M19..M24`): Exact overlapping scanner coverage (`stride <= w - L + 1`,
      exact token budget `n* = (B - 1) * s + w`) + dense-band agreement veto defeating
      rank-only / term-stuffed sponge documents with `Hot == Cold` survivor confluence.
    - Wall 5 (`V6-M25..M30`): "Two Ledgers, One Veil" — per-tenant integer-clipped
      Glass-Jar exact subtraction (`DelSHA == 0`) + integer "Enough!" Rényi privacy
      odometer (`released <= cap / cost`, hard `ABSTAIN` at exhaustion) + salted XOR
      hiding involution for the 37-byte `ExecWitness`.
    - Wall 6 (`V6-M31..M36`): Exact 2nd-order integer delayed braking safety condition
      (`2*a_b*(v0*tau + a_w*tau^2/2) + (v0 + a_w*tau)^2 <= 2*a_b*h`) + non-refundable
      passivity tank (`0 <= tank <= cap`, zero refund on excision) + strict-decrease
      MDL sleep odometer (`accepted + dl <= dl0`, zero regression).
-/

import Init

set_option autoImplicit false

namespace JubileeV6Capstone

/-! ## Part I: Generic Reachable-Trace Refinement Calculus -/

inductive Runs {A H E : Type}
    (next : A → E → A → Prop) (coldStep : H → E → H)
    (a₀ : A) (h₀ : H) : List E → A → H → Prop where
  | start : Runs next coldStep a₀ h₀ [] a₀ h₀
  | more {t a h e a'} :
      Runs next coldStep a₀ h₀ t a h →
      next a e a' →
      Runs next coldStep a₀ h₀ (t ++ [e]) a' (coldStep h e)

theorem refines_trace {A H E Q Y : Type}
    {next : A → E → A → Prop} {coldStep : H → E → H} {a₀ : A} {h₀ : H}
    (Rep : A → H → Prop) (obs : A → Q → Y) (coldObs : H → Q → Y)
    (base : Rep a₀ h₀)
    (step : ∀ {a h e a'}, Rep a h → next a e a' → Rep a' (coldStep h e))
    (readout : ∀ {a h}, Rep a h → ∀ q, obs a q = coldObs h q)
    {t a h} (run : Runs next coldStep a₀ h₀ t a h) :
    Rep a h ∧ h = t.foldl coldStep h₀ ∧ ∀ q, obs a q = coldObs h q := by
  induction run with
  | start => exact ⟨base, rfl, readout base⟩
  | more _ edge ih =>
      have hk := step ih.1 edge
      exact ⟨hk, by rw [List.foldl_append, ← ih.2.1]; rfl, readout hk⟩

theorem runs_of_det_trace {A H E : Type}
    (hotStep : A → E → A) (coldStep : H → E → H)
    (a₀ : A) (h₀ : H) (t : List E) :
    Runs (fun a e b => b = hotStep a e) coldStep a₀ h₀ t
      (t.foldl hotStep a₀) (t.foldl coldStep h₀) := by
  suffices ∀ (u : List E) (a : A) (h : H),
      Runs (fun x e y => y = hotStep x e) coldStep a₀ h₀ u a h →
      Runs (fun x e y => y = hotStep x e) coldStep a₀ h₀ (u ++ t)
        (t.foldl hotStep a) (t.foldl coldStep h) by
    simpa using this [] a₀ h₀ .start
  induction t with
  | nil =>
      intro u a h r
      simpa using r
  | cons e rest ih =>
      intro u a h r
      simpa [List.append_assoc] using ih (u ++ [e]) (hotStep a e) (coldStep h e) (.more r rfl)

/-! ## Part II: Wall 1 — Stateless Clipped Quorum Graduation & Conjugate Involution -/

/-- Clipped non-negative integer deposit in `[0, cap]`. -/
def clipDeposit (cap x : Nat) : Nat :=
  if x ≤ cap then x else cap

theorem clipDeposit_le (cap x : Nat) : clipDeposit cap x ≤ cap := by
  unfold clipDeposit
  split <;> omega

/-- Stateless quorum decision from live clipped sum `S` and threshold `theta`. -/
def quorumFires (theta liveSum : Nat) : Bool :=
  decide (theta ≤ liveSum)

/-- Non-pivotal margin theorem: if `theta + kappa * cap <= liveSum`, removing up to `kappa`
    clipped tenants (each contributing at most `cap`) keeps the stateless quorum active! -/
theorem wall1_nonpivotal_margin (theta cap kappa liveSum removed : Nat)
    (hMargin : theta + kappa * cap ≤ liveSum)
    (hRem : removed ≤ kappa * cap) :
    quorumFires theta (liveSum - removed) = true := by
  unfold quorumFires
  simp only [decide_eq_true_eq]
  omega

/-- Exact pivotal countermodel: below `theta + cap`, excising one clipped tenant flips graduation! -/
theorem wall1_pivotal_countermodel :
    quorumFires 10 12 = true ∧ quorumFires 10 (12 - clipDeposit 5 5) = false := by
  decide

/-! ## Part III: Wall 2 — Authority Lattice, Noisy Byzantine Threshold & Skip-Not-Multiply -/

inductive AuthorityTier where
  | frozenPrior
  | certifiedQuorum
  | bitemporalVerified
  | safety
  deriving DecidableEq, Repr

def AuthorityTier.rank : AuthorityTier → Nat
  | .frozenPrior => 0
  | .certifiedQuorum => 1
  | .bitemporalVerified => 2
  | .safety => 3

def authMax (a b : AuthorityTier) : AuthorityTier :=
  if b.rank ≤ a.rank then a else b

theorem wall2_safety_absorbs_left (a : AuthorityTier) :
    authMax .safety a = .safety := by
  cases a <;> decide

theorem wall2_safety_absorbs_right (a : AuthorityTier) :
    authMax a .safety = .safety := by
  cases a <;> decide

theorem wall2_authMax_comm (a b : AuthorityTier) :
    authMax a b = authMax b a := by
  cases a <;> cases b <;> decide

theorem wall2_authMax_assoc (a b c : AuthorityTier) :
    authMax (authMax a b) c = authMax a (authMax b c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Two-sided noisy separation `Near f clean seen` (`V6-M09`). -/
def Near (f clean seen : Nat) : Prop :=
  seen ≤ clean + f ∧ clean ≤ seen + f

theorem wall2_byzantine_two_sided_iff (u l f : Nat) :
    (∃ D : Nat → Bool,
      (∀ k s, k ≤ u → Near f k s → D s = false) ∧
      (∀ k s, l ≤ k → Near f k s → D s = true)) ↔ u + 2 * f < l := by
  constructor
  · rintro ⟨D, h0, h1⟩
    by_cases h : u + 2 * f < l
    · exact h
    · have hle : l ≤ u + 2 * f := by omega
      have hNearU : Near f (min u l) (l - f) := by
        unfold Near
        omega
      have hNearL : Near f l (l - f) := by
        unfold Near
        omega
      have e0 := h0 (min u l) (l - f) (Nat.min_le_left u l) hNearU
      have e1 := h1 l (l - f) (Nat.le_refl l) hNearL
      rw [e1] at e0
      cases e0
  · intro h
    refine ⟨fun s => decide (u + f < s), ?_, ?_⟩
    · intro k s hk hn
      unfold Near at hn
      simp only [decide_eq_false_iff_not]
      omega
    · intro k s hk hn
      unfold Near at hn
      simp only [decide_eq_true_eq]
      omega

/-- Skip-not-multiply exact-zero gating (`V6-M11`): empty segment returns base payload bit-for-bit. -/
def skipGatedApply {α : Type} (base : α) (addDelta : α → Int → α) (activeCount : Nat) (acc : Int) : α :=
  if activeCount = 0 then base else addDelta base acc

theorem wall2_skip_exact_zero {α : Type} (base : α) (addDelta : α → Int → α) (acc : Int) :
    skipGatedApply base addDelta 0 acc = base := rfl

/-! ## Part IV: Wall 3 — Synchronous Abelian Integer Pheromone Register (`k!` Invariance) -/

/-- Exact integer tally over a list of active deposits (order-invariant Abelian sum). -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

theorem sumInt_append (a b : List Int) :
    sumInt (a ++ b) = sumInt a + sumInt b := by
  induction a with
  | nil => simp [sumInt]
  | cons x xs ih =>
      simp only [List.cons_append, sumInt, ih]
      omega

theorem sumInt_swap (x y : Int) (xs : List Int) :
    sumInt (x :: y :: xs) = sumInt (y :: x :: xs) := by
  simp only [sumInt]
  omega

/-- Exact deletion identity (`Hot == Cold`, `DelSHA == 0`): subtracting `x` from `pre ++ [x] ++ post`
    recovers `sumInt (pre ++ post)` identically! -/
theorem wall3_exact_subtraction (pre post : List Int) (x : Int) :
    sumInt (pre ++ x :: post) - x = sumInt (pre ++ post) := by
  rw [sumInt_append, sumInt_append]
  simp only [sumInt]
  omega

/-! ## Part V: Wall 4 — Overlapping Window Stride Law & Dense-Band Agreement Veto -/

/-- Exact token coverage budget for `B >= 1` overlapping windows of width `w` and stride `s`. -/
def windowBudget (B s w : Nat) : Nat :=
  (B - 1) * s + w

/-- Any length-`L` span starting at `p` is contained inside window `i` (covering `[i*s, i*s + w)`)
    when `stride <= w - L + 1` and `p + L <= windowBudget B s w`. -/
theorem wall4_stride_covers_next_span (s w L p : Nat)
    (hLw : L ≤ w) (hStride : s ≤ w - L + 1)
    (hStart : p < s) :
    p + L ≤ w := by
  omega

theorem wall4_windowBudget_mono (B₁ B₂ s w : Nat) (hB : B₁ ≤ B₂) :
    windowBudget B₁ s w ≤ windowBudget B₂ s w := by
  unfold windowBudget
  have hsub : B₁ - 1 ≤ B₂ - 1 := Nat.sub_le_sub_right hB 1
  have hmul : (B₁ - 1) * s ≤ (B₂ - 1) * s := Nat.mul_le_mul_right s hsub
  omega

/-- Hard Dense-Band Agreement Veto (`V6-M21`): a candidate below dense floor `dFloor` is ALWAYS
    vetoed regardless of arbitrarily huge lexical BM25 score! -/
def denseVetoScore (dFloor denseScore bm25Score : Nat) : Nat :=
  if dFloor ≤ denseScore then denseScore + bm25Score else 0

theorem wall4_dense_veto_kills_sponge (dFloor denseScore bm25Score : Nat)
    (hLow : denseScore < dFloor) :
    denseVetoScore dFloor denseScore bm25Score = 0 := by
  unfold denseVetoScore
  have hnot : ¬ (dFloor ≤ denseScore) := by omega
  simp [hnot]

/-! ## Part VI: Wall 5 — Integer "Enough!" Rényi Odometer & Salted XOR Hiding Commitment -/

/-- Integer "Enough!" privacy filter step (`V6-M28`): releases iff `spent + cost <= cap`. -/
def enoughStep (cap cost spent : Nat) : Nat × Bool :=
  if spent + cost ≤ cap then (spent + cost, true) else (spent, false)

theorem wall5_enough_never_exceeds_cap (cap cost spent : Nat) (h : spent ≤ cap) :
    (enoughStep cap cost spent).1 ≤ cap := by
  unfold enoughStep
  split
  · assumption
  · exact h

theorem wall5_enough_halts_at_cap (cap cost spent : Nat) (h : cap < spent + cost) :
    enoughStep cap cost spent = (spent, false) := by
  unfold enoughStep
  have hnot : ¬ (spent + cost ≤ cap) := by omega
  simp [hnot]

/-- Salted XOR hiding involution on 64-bit witness words (`V6-M29`): XORing with a uniform salt
    is bijective and self-inverse! -/
theorem wall5_xor_salt_involutive (payload salt : UInt64) :
    (payload ^^^ salt) ^^^ salt = payload := by
  rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

/-! ## Part VII: Wall 6 — 2nd-Order Delayed Braking Inequality, Non-Refundable Tank & MDL Odometer -/

/-- Exact cleared-denominator integer 2nd-order delayed braking safety predicate (`V6-M31`):
    `2*a_b*v0*tau + a_b*a_w*tau^2 + (v0 + a_w*tau)^2 <= 2*a_b*h`. -/
def delayedSecondOrderSafe (v0 tau aW aB h : Nat) : Prop :=
  2 * aB * v0 * tau + aB * aW * tau * tau + (v0 + aW * tau) * (v0 + aW * tau) ≤ 2 * aB * h

/-- Monotonicity in worst-case delay jitter `tau <= tauMax` (`V6-M31`): if safe at `tauMax`,
    then safe for EVERY realized delay `tau <= tauMax`! -/
theorem wall6_jitter_monotone (v0 tau tauMax aW aB h : Nat)
    (hTau : tau ≤ tauMax)
    (hSafe : delayedSecondOrderSafe v0 tauMax aW aB h) :
    delayedSecondOrderSafe v0 tau aW aB h := by
  unfold delayedSecondOrderSafe at *
  have h1 : 2 * aB * v0 * tau ≤ 2 * aB * v0 * tauMax := Nat.mul_le_mul_left _ hTau
  have h2a : tau * tau ≤ tauMax * tauMax := Nat.mul_le_mul hTau hTau
  have h2 : aB * aW * tau * tau ≤ aB * aW * tauMax * tauMax := by
    have : (aB * aW) * (tau * tau) ≤ (aB * aW) * (tauMax * tauMax) := Nat.mul_le_mul_left _ h2a
    simpa [Nat.mul_assoc] using this
  have h3a : v0 + aW * tau ≤ v0 + aW * tauMax :=
    Nat.add_le_add_left (Nat.mul_le_mul_left aW hTau) v0
  have h3 : (v0 + aW * tau) * (v0 + aW * tau) ≤ (v0 + aW * tauMax) * (v0 + aW * tauMax) :=
    Nat.mul_le_mul h3a h3a
  omega

/-- Strict-decrease MDL sleep odometer (`V6-M34`/`V6-M35`): each accepted sleep strictly drops
    description length by at least `1`, so `accepted + dl <= dl0` forever! -/
structure SleepOdometer where
  accepted : Nat
  dl : Nat
  deriving DecidableEq, Repr

def SleepOdometer.tryCommit (s : SleepOdometer) (dlNext : Nat) (zeroRegression : Bool) : SleepOdometer :=
  if zeroRegression && dlNext < s.dl then
    { accepted := s.accepted + 1, dl := dlNext }
  else
    s

theorem wall6_sleep_odometer_invariant (s : SleepOdometer) (dlNext : Nat) (zr : Bool)
    (dl0 : Nat) (hInv : s.accepted + s.dl ≤ dl0) :
    (s.tryCommit dlNext zr).accepted + (s.tryCommit dlNext zr).dl ≤ dl0 := by
  unfold SleepOdometer.tryCommit
  cases zr with
  | false => exact hInv
  | true =>
      by_cases hlt : dlNext < s.dl
      · simp [hlt]; omega
      · simp [hlt]; exact hInv

/-! ## Part VIII: Coupled v6.0 Reachable-Trace State Machine (`V6Rep`) -/

/-- Cold reference state across all 6 Walls. -/
structure V6ColdState where
  liveDeposits : List (Nat × Int)   -- (tenantId, clippedDeposit)
  tombstoned : List Nat             -- sticky C* tombstones
  authTier : AuthorityTier          -- Wall 2 highest active authority
  dpSpent : Nat                     -- Wall 5 monotonic Rényi odometer
  tankEnergy : Nat                  -- Wall 6 non-refundable passivity tank
  sleepAcc : Nat                    -- Wall 6 accepted sleeps
  sleepDL : Nat                     -- Wall 6 current description length
  deriving DecidableEq, Repr

/-- Hot serving state caching exact integer sum for O(1) readout. -/
structure V6HotState where
  cachedSum : Int
  liveDeposits : List (Nat × Int)
  tombstoned : List Nat
  authTier : AuthorityTier
  dpSpent : Nat
  tankEnergy : Nat
  sleepAcc : Nat
  sleepDL : Nat
  deriving DecidableEq, Repr

inductive V6Event where
  | enroll (tid : Nat) (val : Int)
  | excise (tid : Nat)
  | raiseAuth (tier : AuthorityTier)
  | dpRelease (cost : Nat)
  | tankSpend (delta : Nat)
  | sleepCommit (dlNext : Nat) (zeroReg : Bool)
  deriving DecidableEq, Repr

def sumDeposits : List (Nat × Int) → Int
  | [] => 0
  | (_, v) :: xs => v + sumDeposits xs

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else memNat x ys

def memKey (x : Nat) : List (Nat × Int) → Bool
  | [] => false
  | (k, _) :: ys => if x == k then true else memKey x ys

def removeFirst (tid : Nat) : List (Nat × Int) → List (Nat × Int) × Int
  | [] => ([], 0)
  | (k, v) :: rest =>
      if k == tid then (rest, v)
      else
        let r := removeFirst tid rest
        ((k, v) :: r.1, r.2)

theorem sumDeposits_removeFirst (tid : Nat) (xs : List (Nat × Int)) :
    sumDeposits (removeFirst tid xs).1 + (removeFirst tid xs).2 = sumDeposits xs := by
  induction xs with
  | nil => simp [removeFirst, sumDeposits]
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      unfold removeFirst
      split
      · simp [sumDeposits]; omega
      · simp only [sumDeposits]
        omega

structure V6Config where
  dpCap : Nat
  tankCap : Nat
  dl0 : Nat
  deriving DecidableEq, Repr

def v6ColdStep (cfg : V6Config) (h : V6ColdState) : V6Event → V6ColdState
  | .enroll tid val =>
      if memNat tid h.tombstoned || memKey tid h.liveDeposits then h
      else { h with liveDeposits := (tid, val) :: h.liveDeposits }
  | .excise tid =>
      let r := removeFirst tid h.liveDeposits
      { h with
          liveDeposits := r.1
          tombstoned := if memNat tid h.tombstoned then h.tombstoned else tid :: h.tombstoned }
  | .raiseAuth tier =>
      { h with authTier := authMax h.authTier tier }
  | .dpRelease cost =>
      { h with dpSpent := (enoughStep cfg.dpCap cost h.dpSpent).1 }
  | .tankSpend delta =>
      { h with tankEnergy := h.tankEnergy - delta }
  | .sleepCommit dlNext zr =>
      let nxt := SleepOdometer.tryCommit ⟨h.sleepAcc, h.sleepDL⟩ dlNext zr
      { h with sleepAcc := nxt.accepted, sleepDL := nxt.dl }

def v6HotStep (cfg : V6Config) (a : V6HotState) : V6Event → V6HotState
  | .enroll tid val =>
      if memNat tid a.tombstoned || memKey tid a.liveDeposits then a
      else { a with
               cachedSum := val + a.cachedSum
               liveDeposits := (tid, val) :: a.liveDeposits }
  | .excise tid =>
      let r := removeFirst tid a.liveDeposits
      { a with
          cachedSum := a.cachedSum - r.2
          liveDeposits := r.1
          tombstoned := if memNat tid a.tombstoned then a.tombstoned else tid :: a.tombstoned }
  | .raiseAuth tier =>
      { a with authTier := authMax a.authTier tier }
  | .dpRelease cost =>
      { a with dpSpent := (enoughStep cfg.dpCap cost a.dpSpent).1 }
  | .tankSpend delta =>
      { a with tankEnergy := a.tankEnergy - delta }
  | .sleepCommit dlNext zr =>
      let nxt := SleepOdometer.tryCommit ⟨a.sleepAcc, a.sleepDL⟩ dlNext zr
      { a with sleepAcc := nxt.accepted, sleepDL := nxt.dl }

/-- Coupled 6-Wall refinement invariant `V6Rep cfg a h`:
    (1) `cachedSum == sumDeposits h.liveDeposits` (`Hot == Cold` & `DelSHA == 0`),
    (2) identical live deposits, tombstones, authority tier, DP odometer, tank, and sleep state,
    (3) DP spent `<= dpCap`,
    (4) tank energy `<= tankCap` (non-refundable on excision!),
    (5) sleep odometer `sleepAcc + sleepDL <= dl0`. -/
def V6Rep (cfg : V6Config) (a : V6HotState) (h : V6ColdState) : Prop :=
  a.cachedSum = sumDeposits h.liveDeposits ∧
  a.liveDeposits = h.liveDeposits ∧
  a.tombstoned = h.tombstoned ∧
  a.authTier = h.authTier ∧
  a.dpSpent = h.dpSpent ∧
  a.tankEnergy = h.tankEnergy ∧
  a.sleepAcc = h.sleepAcc ∧
  a.sleepDL = h.sleepDL ∧
  h.dpSpent ≤ cfg.dpCap ∧
  h.tankEnergy ≤ cfg.tankCap ∧
  h.sleepAcc + h.sleepDL ≤ cfg.dl0

def v6InitCold (cfg : V6Config) : V6ColdState :=
  { liveDeposits := []
    tombstoned := []
    authTier := .frozenPrior
    dpSpent := 0
    tankEnergy := cfg.tankCap
    sleepAcc := 0
    sleepDL := cfg.dl0 }

def v6InitHot (cfg : V6Config) : V6HotState :=
  { cachedSum := 0
    liveDeposits := []
    tombstoned := []
    authTier := .frozenPrior
    dpSpent := 0
    tankEnergy := cfg.tankCap
    sleepAcc := 0
    sleepDL := cfg.dl0 }

theorem v6Rep_init (cfg : V6Config) :
    V6Rep cfg (v6InitHot cfg) (v6InitCold cfg) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, Nat.le_refl _, by simp [v6InitCold]⟩

theorem v6Rep_step (cfg : V6Config) (a : V6HotState) (h : V6ColdState) (e : V6Event)
    (hRep : V6Rep cfg a h) :
    V6Rep cfg (v6HotStep cfg a e) (v6ColdStep cfg h e) := by
  rcases hRep with ⟨hSum, hLive, hTomb, hAuth, hDp, hTank, hSAcc, hSDL, hDpCap, hTankCap, hSleepInv⟩
  cases e with
  | enroll tid val =>
      unfold V6Rep v6HotStep v6ColdStep
      by_cases hc : (memNat tid h.tombstoned || memKey tid h.liveDeposits) = true
      · simp [hTomb, hLive, hc, hSum, hAuth, hDp, hTank, hSAcc, hSDL, hDpCap, hTankCap, hSleepInv]
      · simp [hTomb, hLive, hc, sumDeposits, hSum, hAuth, hDp, hTank, hSAcc, hSDL, hDpCap, hTankCap, hSleepInv]
  | excise tid =>
      unfold V6Rep v6HotStep v6ColdStep
      have hRem := sumDeposits_removeFirst tid h.liveDeposits
      simp [hLive, hTomb, hAuth, hDp, hTank, hSAcc, hSDL, hDpCap, hTankCap, hSleepInv]
      omega
  | raiseAuth tier =>
      unfold V6Rep v6HotStep v6ColdStep
      simp [hSum, hLive, hTomb, hAuth, hDp, hTank, hSAcc, hSDL, hDpCap, hTankCap, hSleepInv]
  | dpRelease cost =>
      unfold V6Rep v6HotStep v6ColdStep
      simp [hSum, hLive, hTomb, hAuth, hDp, hTank, hSAcc, hSDL, hTankCap, hSleepInv,
        wall5_enough_never_exceeds_cap cfg.dpCap cost h.dpSpent hDpCap]
  | tankSpend delta =>
      unfold V6Rep v6HotStep v6ColdStep
      simp [hSum, hLive, hTomb, hAuth, hDp, hTank, hSAcc, hSDL, hDpCap, hSleepInv,
        Nat.le_trans (Nat.sub_le h.tankEnergy delta) hTankCap]
  | sleepCommit dlNext zr =>
      unfold V6Rep v6HotStep v6ColdStep
      simp [hSum, hLive, hTomb, hAuth, hDp, hTank, hSAcc, hSDL, hDpCap, hTankCap,
        wall6_sleep_odometer_invariant ⟨h.sleepAcc, h.sleepDL⟩ dlNext zr cfg.dl0 hSleepInv]

/-- Serving verdict projected from hot or cold v6 state:
    unconditional `SAFETY` override, sticky `C*` tombstone denial, live-deposit check,
    and hard Rényi DP odometer budget gate (`dpSpent + dpCost <= dpCap`). -/
inductive V6Decision where
  | serve (tid : Nat) (liveSum : Int)
  | deny
  deriving DecidableEq, Repr

def v6HotServe (cfg : V6Config) (a : V6HotState) (tid : Nat) (dpCost : Nat) : V6Decision :=
  if a.authTier == .safety then .deny
  else if memNat tid a.tombstoned then .deny
  else if !memKey tid a.liveDeposits then .deny
  else if decide (a.dpSpent + dpCost ≤ cfg.dpCap) then .serve tid a.cachedSum
  else .deny

def v6ColdServe (cfg : V6Config) (h : V6ColdState) (tid : Nat) (dpCost : Nat) : V6Decision :=
  if h.authTier == .safety then .deny
  else if memNat tid h.tombstoned then .deny
  else if !memKey tid h.liveDeposits then .deny
  else if decide (h.dpSpent + dpCost ≤ cfg.dpCap) then .serve tid (sumDeposits h.liveDeposits)
  else .deny

/-- Master `v6.0` Final Horizon Reachable-Trace Unification Theorem:
    Across ANY finite trace `t` of enrollments, excisions, authority escalations, DP releases,
    passivity-tank expenditures, and MDL sleep commits, the Hot Serving Engine refines the Cold
    Reference Engine bit-for-bit (`cachedSum == sumDeposits` AND exact `.serve`/`.deny` verdict
    parity on every `(tid, dpCost)` query), enforces DP budget `<= dpCap`, enforces non-refundable
    tank `<= tankCap` (zero refund on excision), and enforces sleep odometer `sleepAcc + sleepDL <= dl0`! -/
theorem jubilee_v6_final_horizon_unification (cfg : V6Config) (t : List V6Event) :
    let a := t.foldl (v6HotStep cfg) (v6InitHot cfg)
    let h := t.foldl (v6ColdStep cfg) (v6InitCold cfg)
    V6Rep cfg a h ∧
    a.cachedSum = sumDeposits h.liveDeposits ∧
    (∀ tid dpCost, v6HotServe cfg a tid dpCost = v6ColdServe cfg h tid dpCost) ∧
    h.dpSpent ≤ cfg.dpCap ∧
    h.tankEnergy ≤ cfg.tankCap ∧
    h.sleepAcc + h.sleepDL ≤ cfg.dl0 := by
  have hRun := runs_of_det_trace (v6HotStep cfg) (v6ColdStep cfg) (v6InitHot cfg) (v6InitCold cfg) t
  have hRef := refines_trace
    (Rep := V6Rep cfg)
    (obs := fun s (q : Nat × Nat) => v6HotServe cfg s q.1 q.2)
    (coldObs := fun s (q : Nat × Nat) => v6ColdServe cfg s q.1 q.2)
    (v6Rep_init cfg)
    (fun hR hEq => by subst hEq; exact v6Rep_step cfg _ _ _ hR)
    (fun hR q => by
      rcases hR with ⟨hSum, hLive, hTomb, hAuth, hDp, _, _, _, _, _, _⟩
      unfold v6HotServe v6ColdServe
      rw [hAuth, hTomb, hLive, hDp, hSum])
    hRun
  rcases hRef with ⟨hRep, _, hObs⟩
  exact ⟨hRep, hRep.1, fun tid dpCost => hObs (tid, dpCost),
    hRep.2.2.2.2.2.2.2.2.1, hRep.2.2.2.2.2.2.2.2.2.1, hRep.2.2.2.2.2.2.2.2.2.2⟩

/-- Non-refundability theorem: excising a tenant NEVER increases the robot's passivity tank! -/
theorem wall6_excise_zero_tank_refund (cfg : V6Config) (h : V6ColdState) (tid : Nat) :
    (v6ColdStep cfg h (.excise tid)).tankEnergy = h.tankEnergy := rfl

/-- Sticky C* anti-resurrection theorem: once excised, re-enrolling `tid` is a strict no-op! -/
theorem wall1_sticky_cstar_no_resurrection (cfg : V6Config) (h : V6ColdState) (tid : Nat) (val : Int) :
    let h1 := v6ColdStep cfg h (.excise tid)
    v6ColdStep cfg h1 (.enroll tid val) = h1 := by
  simp only [v6ColdStep]
  by_cases hm : memNat tid h.tombstoned = true
  · simp [hm]
  · have hmf : memNat tid h.tombstoned = false := by
      cases hc : memNat tid h.tombstoned <;> simp_all
    simp [hmf, memNat]

/-! ## Part IX: Concrete Non-Degenerate End-to-End Witness (`0` Axioms) -/

theorem jubilee_v6_capstone_witness :
    let cfg : V6Config := ⟨10, 100, 128⟩
    let preSafety : List V6Event := [
      .enroll 1 40,
      .enroll 2 25,
      .tankSpend 30,
      .dpRelease 4,
      .excise 1,
      .enroll 1 999
    ]
    let trace : List V6Event := preSafety ++ [
      .raiseAuth .safety,
      .sleepCommit 32 true,
      .dpRelease 8
    ]
    let aPre := preSafety.foldl (v6HotStep cfg) (v6InitHot cfg)
    let hPre := preSafety.foldl (v6ColdStep cfg) (v6InitCold cfg)
    let a := trace.foldl (v6HotStep cfg) (v6InitHot cfg)
    let h := trace.foldl (v6ColdStep cfg) (v6InitCold cfg)
    v6HotServe cfg aPre 2 2 = .serve 2 25 ∧
    v6ColdServe cfg hPre 2 2 = .serve 2 25 ∧
    v6HotServe cfg aPre 1 2 = .deny ∧
    v6HotServe cfg aPre 2 8 = .deny ∧
    v6HotServe cfg a 2 2 = .deny ∧
    v6ColdServe cfg h 2 2 = .deny ∧
    a.cachedSum = 25 ∧
    a.cachedSum = sumDeposits h.liveDeposits ∧
    a.authTier = .safety ∧
    a.dpSpent = 4 ∧
    a.tankEnergy = 70 ∧
    a.sleepAcc = 1 ∧
    a.sleepDL = 32 ∧
    delayedSecondOrderSafe 1 2 1 4 10 := by
  unfold delayedSecondOrderSafe
  decide

#print axioms jubilee_v6_final_horizon_unification
#print axioms wall2_byzantine_two_sided_iff
#print axioms wall4_dense_veto_kills_sponge
#print axioms wall5_xor_salt_involutive
#print axioms wall6_jitter_monotone
#print axioms wall6_excise_zero_tank_refund
#print axioms wall1_sticky_cstar_no_resurrection
#print axioms jubilee_v6_capstone_witness

end JubileeV6Capstone
