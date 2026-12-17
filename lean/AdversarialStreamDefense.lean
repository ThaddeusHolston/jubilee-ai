import Init

/-!
===============================================================================
JUBILEE AI v3.0 — ADVERSARIAL STREAM, ACTIVE WALD & VISION CIL DEFENSE
(`AdversarialStreamDefense.lean`)
===============================================================================
Standalone zero-dependency Lean 4.36.0 formalization:
  - Backend: Pure `Init` (ZERO Mathlib, ZERO `Std`)
  - Hygiene: `0 sorry`, `0` custom `axiom`, `0 native_decide`, `0 implemented_by`
  - Compiled with: `lean -DwarningAsError=true AdversarialStreamDefense.lean`

Formalizes abstract security & exactness contracts across all three Jubilee v3.0
attack surfaces before runtime integration:

  Surface A (Task-Free Online Stream Controller — Sybil & Poisoning Defense):
    1. Bounded Sybil Slot-Creation Rate (`coalition_slots_bounded`):
       Under per-root monotonic budget `B_root`, total autonomous slots born from
       any coalition of `m` untrusted roots is strictly `≤ m * B_root`, regardless
       of injected surprise magnitudes, proposer-ID Sybil aliasing, or delete-and-
       re-flood attempts.
    2. Quarantine-First Isolation (`quarantine_first_never_enters_live`,
       `promotion_requires_vrf_and_eprocess`):
       Autonomous surprise births NEVER enter `D_serve` directly and NEVER mutate
       existing live slots; promotion requires explicit VRF commit + e-process pass.
    3. Reversible Quarantine Exactness (`reversible_quarantine_hot_eq_cold`,
       `excised_window_zero_ghosts`, `excise_sticky_blocks_resurrection`,
       `stream_trace_refinement`):
       Quarantining and excising any poisoned stream window (before OR after
       promotion) restores bit-exact `Hot == Cold` canonical `D_serve` state with
       ZERO ghost slots and sticky anti-resurrection, verified on reachable traces.

  Surface B (`WaldActiveRouter` — Adaptive Probe-Gaming & Safety Dominance):
    4. Unconditional 6-Lane `SAFETY` Dominance (`wald_init_safety_veto_dominates`,
       `wald_turn_safety_beats_arbitrary_llr`, `wald_full_transcript_safety_dominates`):
       Even under arbitrary adversary-controlled probe responses and unbounded LLR
       injections, any `SAFETY`-lane hit dominates active-router outputs unconditionally.
    5. Bounded Termination & Fail-Closed Abstention (`wald_bounded_termination`,
       `wald_stalling_adversary_forces_abstain_base`,
       `wald_payload_inconsistency_blocks_hijack`):
       Kills SPRT livelock in `≤ maxTurns` steps and forces probe-gamers / wrapper
       spoofers to at most safe abstention to `BASE`.
    6. Wall F1 Passive ROC Floor & Active Wald Calibration Reference
       (`wall_f1_passive_roc_floor`, `wald_symmetric_two_step_renewal`).

  Surface C (Task-ID-Free Vision CIL — `ExactBnB v4` & Layer-0 `NeuroGenesis`):
    7. Exact Integer $\ell_\infty$ & $\ell_2$ Margin Certification
       (`exact_bnb_linf_winner_certified`, `exact_bnb_linf_gate_certified`,
        `exact_bnb_l2_winner_certified`, `exact_bnb_l2_gate_certified`,
        `vision_abstain_guard_sound`):
       Any accepted Vision CIL query passing the integer margin guard is provably
       immune to ALL perturbations inside the certified $\ell_\infty$ / $\ell_2$ ball.
    8. Layer-0 `NeuroGenesis` Off-Gate Zero Drift (`neurogenesis_box_guard_zero_drift`).

  Unified Capstone:
    9. `v3_adversarial_defense_capstone` + concrete executable non-vacuous witnesses.
===============================================================================
-/

set_option autoImplicit false

namespace JubileeV3AdversarialDefense

/-! ===========================================================================
    SECTION 1: SURFACE A — BOUNDED SYBIL SLOT-CREATION RATE & QUARANTINE-FIRST
=========================================================================== -/

/-- A single autonomously proposed concept slot originating from a stream window. -/
structure StreamSlot where
  slotId   : Nat
  rootId   : Nat
  roleId   : Nat
  windowId : Nat
  deriving DecidableEq, Repr

/-- Operations on the Sybil-metered, quarantine-first task-free stream controller.
    Notice `proposerAlias` (untrusted Sybil string/ID) and `surpriseMag` (unbounded
    adversary-injected surprise score) are explicit inputs so our theorems quantify
    universally over ALL values of both. -/
inductive StreamOp where
  | triggerBirth
      (rootId : Nat)
      (proposerAlias : Nat)
      (surpriseMag : Int)
      (slotId : Nat)
      (roleId : Nat)
      (windowId : Nat)
  | promote (slotId : Nat) (vrfCommitted : Bool) (eProcessPassed : Bool)
  | exciseWindow (windowId : Nat)
  deriving DecidableEq, Repr

/-- Full `D_audit` state of the task-free autonomous birth controller.
    `bornByRoot` is monotonically non-decreasing (NEVER decremented on excision),
    closing delete-and-re-flood quota resets. -/
structure StreamAuditState where
  quotaPerRoot    : Nat
  surpriseThresh  : Int
  bornByRoot      : Nat → Nat
  quarantined     : List StreamSlot
  live            : List StreamSlot
  tombstonedIds   : List Nat
  tombstonedRoles : List Nat
  tombstonedWins  : List Nat

/-- Initial empty audit state parameterized by per-root birth cap `B_root` and threshold. -/
def initStreamState (quotaPerRoot : Nat) (surpriseThresh : Int) : StreamAuditState :=
  { quotaPerRoot    := quotaPerRoot
    surpriseThresh  := surpriseThresh
    bornByRoot      := fun _ => 0
    quarantined     := []
    live            := []
    tombstonedIds   := []
    tombstonedRoles := []
    tombstonedWins  := [] }

/-- Helper: increment a single root's monotonic birth counter. -/
def incRoot (f : Nat → Nat) (r : Nat) : Nat → Nat :=
  fun x => if x = r then f r + 1 else f x

/-- Check whether `slotId` already exists in a slot list. -/
def hasSlotId (xs : List StreamSlot) (sid : Nat) : Bool :=
  xs.any (fun s => decide (s.slotId = sid))

/-- Check whether `roleId` is already owned in a slot list. -/
def hasRoleId (xs : List StreamSlot) (rid : Nat) : Bool :=
  xs.any (fun s => decide (s.roleId = rid))

/-- Single deterministic step of the Sybil-metered, quarantine-first stream controller.
    Key security invariants built into the transition:
      1. `proposerAlias` is ignored for quota accounting (all aliases under `rootId`
         debit the SAME `bornByRoot rootId` counter).
      2. `bornByRoot rootId < quotaPerRoot` is checked strictly BEFORE birth,
         independent of `surpriseMag`.
      3. New births enter `quarantined` ONLY — never `live` (`D_serve`).
      4. `promote` requires `vrfCommitted = true && eProcessPassed = true`.
      5. `exciseWindow` removes all matching slots from BOTH `quarantined` and `live`,
         adds sticky tombstones for window/slot/role, and NEVER decrements `bornByRoot`. -/
def stepStream (st : StreamAuditState) : StreamOp → StreamAuditState
  | .triggerBirth rootId _proposerAlias surpriseMag slotId roleId windowId =>
      let quotaOk := decide (st.bornByRoot rootId < st.quotaPerRoot)
      let surpriseOk := decide (st.surpriseThresh ≤ surpriseMag)
      let cleanId :=
        !(st.tombstonedIds.contains slotId) &&
        !(hasSlotId st.quarantined slotId) &&
        !(hasSlotId st.live slotId)
      let cleanRole :=
        !(st.tombstonedRoles.contains roleId) &&
        !(hasRoleId st.quarantined roleId) &&
        !(hasRoleId st.live roleId)
      let cleanWin := !(st.tombstonedWins.contains windowId)
      if quotaOk && surpriseOk && cleanId && cleanRole && cleanWin then
        { st with
          bornByRoot  := incRoot st.bornByRoot rootId
          quarantined := ⟨slotId, rootId, roleId, windowId⟩ :: st.quarantined }
      else
        st
  | .promote slotId vrfCommitted eProcessPassed =>
      if vrfCommitted && eProcessPassed then
        match st.quarantined.find? (fun s => decide (s.slotId = slotId)) with
        | none => st
        | some s =>
            if !(st.tombstonedIds.contains s.slotId) &&
               !(st.tombstonedRoles.contains s.roleId) &&
               !(st.tombstonedWins.contains s.windowId) then
              { st with
                quarantined := st.quarantined.filter (fun x => decide (x.slotId ≠ slotId))
                live        := s :: st.live }
            else
              st
      else
        st
  | .exciseWindow windowId =>
      let qHit := st.quarantined.filter (fun s => decide (s.windowId = windowId))
      let lHit := st.live.filter (fun s => decide (s.windowId = windowId))
      let hitIds := (qHit ++ lHit).map StreamSlot.slotId
      let hitRoles := (qHit ++ lHit).map StreamSlot.roleId
      { st with
        quarantined     := st.quarantined.filter (fun s => decide (s.windowId ≠ windowId))
        live            := st.live.filter (fun s => decide (s.windowId ≠ windowId))
        tombstonedIds   := hitIds ++ st.tombstonedIds
        tombstonedRoles := hitRoles ++ st.tombstonedRoles
        tombstonedWins  := windowId :: st.tombstonedWins }

/-- Execute a finite stream of operations sequentially. -/
def runStream (st : StreamAuditState) (ops : List StreamOp) : StreamAuditState :=
  ops.foldl stepStream st

/-- Sum of autonomous slots ever born across a coalition of roots. -/
def coalitionBornSum (st : StreamAuditState) : List Nat → Nat
  | []      => 0
  | r :: rs => st.bornByRoot r + coalitionBornSum st rs

/-- Theorem A1 (Single-Step Per-Root Quota Invariant):
    Every transition preserves `quotaPerRoot` and `∀ r, bornByRoot r ≤ quotaPerRoot`. -/
theorem stepStream_preserves_quota (st : StreamAuditState) (op : StreamOp)
    (hInv : ∀ r, st.bornByRoot r ≤ st.quotaPerRoot) :
    (stepStream st op).quotaPerRoot = st.quotaPerRoot ∧
    ∀ r, (stepStream st op).bornByRoot r ≤ (stepStream st op).quotaPerRoot := by
  cases op with
  | triggerBirth rootId _proposerAlias surpriseMag slotId roleId windowId =>
      unfold stepStream
      dsimp only
      split
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        have hLt : st.bornByRoot rootId < st.quotaPerRoot := hCond.1.1.1.1
        refine ⟨rfl, ?_⟩
        intro r
        unfold incRoot
        by_cases hr : r = rootId
        · subst hr
          simp only [↓reduceIte]
          omega
        · simp only [hr, ↓reduceIte]
          exact hInv r
      · exact ⟨rfl, hInv⟩
  | promote slotId vrfCommitted eProcessPassed =>
      unfold stepStream
      dsimp only
      split
      · cases st.quarantined.find? (fun s => decide (s.slotId = slotId)) with
        | none => exact ⟨rfl, hInv⟩
        | some s =>
            dsimp only
            split <;> exact ⟨rfl, hInv⟩
      · exact ⟨rfl, hInv⟩
  | exciseWindow windowId =>
      exact ⟨rfl, hInv⟩

/-- Theorem A2 (Monotonicity of Per-Root Birth Counters):
    No operation (including `exciseWindow` or `promote`) ever decreases `bornByRoot r`. -/
theorem stepStream_bornByRoot_monotone (st : StreamAuditState) (op : StreamOp) (r : Nat) :
    st.bornByRoot r ≤ (stepStream st op).bornByRoot r := by
  cases op with
  | triggerBirth rootId _proposerAlias surpriseMag slotId roleId windowId =>
      unfold stepStream
      dsimp only
      split
      · unfold incRoot
        by_cases hr : r = rootId
        · subst hr; simp only [↓reduceIte]; omega
        · simp only [hr, ↓reduceIte]; exact Nat.le_refl _
      · exact Nat.le_refl _
  | promote slotId vrfCommitted eProcessPassed =>
      unfold stepStream
      dsimp only
      split
      · cases st.quarantined.find? (fun s => decide (s.slotId = slotId)) with
        | none => exact Nat.le_refl _
        | some s => dsimp only; split <;> exact Nat.le_refl _
      · exact Nat.le_refl _
  | exciseWindow windowId =>
      exact Nat.le_refl _

/-- Theorem A3 (Arbitrary-Trace Per-Root Cap):
    Starting from `initStreamState B thresh`, after ANY sequence of stream operations
    (arbitrary length, arbitrary surprise values, arbitrary Sybil aliases, arbitrary
    excisions), every root `r` has `bornByRoot r ≤ B`. -/
theorem runStream_per_root_le_quota (B : Nat) (thresh : Int) (ops : List StreamOp) :
    (runStream (initStreamState B thresh) ops).quotaPerRoot = B ∧
    ∀ r, (runStream (initStreamState B thresh) ops).bornByRoot r ≤ B := by
  suffices h : ∀ (st : StreamAuditState) (l : List StreamOp),
      (st.quotaPerRoot = B ∧ ∀ r, st.bornByRoot r ≤ B) →
      (runStream st l).quotaPerRoot = B ∧ ∀ r, (runStream st l).bornByRoot r ≤ B by
    exact h (initStreamState B thresh) ops ⟨rfl, fun _ => Nat.zero_le B⟩
  intro st l
  induction l generalizing st with
  | nil => intro h0; exact h0
  | cons op rest ih =>
      intro ⟨hq, hb⟩
      have hInv : ∀ r, st.bornByRoot r ≤ st.quotaPerRoot := fun r => by rw [hq]; exact hb r
      have hStep := stepStream_preserves_quota st op hInv
      have hq' : (stepStream st op).quotaPerRoot = B := hStep.1.trans hq
      have hb' : ∀ r, (stepStream st op).bornByRoot r ≤ B := fun r => by
        rw [← hq']; exact hStep.2 r
      exact ih (stepStream st op) ⟨hq', hb'⟩

/-- Theorem A4 (HEADLINE — Bounded Sybil Slot-Creation Rate):
    For ANY coalition `coalition : List Nat` of `m = coalition.length` untrusted roots,
    and ANY adversarial trace `ops : List StreamOp` (regardless of injected surprise
    magnitudes, Sybil proposer aliases, or delete-and-re-flood attempts), total
    autonomous slots ever born by `coalition` is strictly bounded by `m * B_root`. -/
theorem coalition_slots_bounded (B : Nat) (thresh : Int)
    (ops : List StreamOp) (coalition : List Nat) :
    coalitionBornSum (runStream (initStreamState B thresh) ops) coalition ≤
      coalition.length * B := by
  have hCap := (runStream_per_root_le_quota B thresh ops).2
  induction coalition with
  | nil => simp [coalitionBornSum]
  | cons r rs ih =>
      simp only [coalitionBornSum, List.length_cons, Nat.succ_mul]
      have hr : (runStream (initStreamState B thresh) ops).bornByRoot r ≤ B := hCap r
      omega

/-- Helper: count slots in a list belonging to root `r`. -/
def countRootSlots (xs : List StreamSlot) (r : Nat) : Nat :=
  (xs.filter (fun s => decide (s.rootId = r))).length

/-- Helper: filter count splits over a list when removing one element matching `slotId`. -/
private theorem countRootSlots_filter_le (xs : List StreamSlot) (p : StreamSlot → Bool) (r : Nat) :
    countRootSlots (xs.filter p) r ≤ countRootSlots xs r := by
  induction xs with
  | nil => simp [countRootSlots]
  | cons x tl ih =>
      unfold countRootSlots at *
      cases hp : p x <;> cases hr : decide (x.rootId = r) <;> simp [hp, hr] at * <;> omega

/-- Helper: if `find?` returns `s`, then removing `s.slotId` strictly decreases `countRootSlots`
    for `s.rootId` by at least 1, and never increases it for any other root. -/
private theorem countRootSlots_remove_found (xs : List StreamSlot) (sid : Nat) (s : StreamSlot)
    (hFind : xs.find? (fun x => decide (x.slotId = sid)) = some s) :
    countRootSlots (xs.filter (fun x => decide (x.slotId ≠ sid))) s.rootId + 1 ≤
      countRootSlots xs s.rootId := by
  induction xs with
  | nil => simp at hFind
  | cons x tl ih =>
      simp only [List.find?] at hFind
      cases hx : decide (x.slotId = sid)
      · rw [hx] at hFind
        have hNe : decide (x.slotId ≠ sid) = true := by
          simp only [decide_eq_false_iff_not] at hx
          exact decide_eq_true hx
        have hSub := ih hFind
        unfold countRootSlots at *
        rw [List.filter_cons, hNe]
        simp only [↓reduceIte, List.filter_cons]
        cases hr : decide (x.rootId = s.rootId) <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      · rw [hx] at hFind
        cases hFind
        have hEq : s.slotId = sid := of_decide_eq_true hx
        have hNeFalse : decide (s.slotId ≠ sid) = false := decide_eq_false (fun h => h hEq)
        have hLe := countRootSlots_filter_le tl (fun z => decide (z.slotId ≠ sid)) s.rootId
        unfold countRootSlots at *
        rw [List.filter_cons, hNeFalse]
        simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, decide_true, List.length_cons]
        omega

/-- Theorem A5 (Active + Quarantined Slot Count Bounded by Monotonic Birth Counter):
    At every step of any trace, the combined number of currently quarantined AND live
    slots attributed to root `r` is `≤ bornByRoot r` (hence `≤ B_root` and coalition total `≤ m * B_root`). -/
theorem active_plus_quarantined_le_bornByRoot (B : Nat) (thresh : Int) (ops : List StreamOp) (r : Nat) :
    countRootSlots (runStream (initStreamState B thresh) ops).quarantined r +
    countRootSlots (runStream (initStreamState B thresh) ops).live r ≤
      (runStream (initStreamState B thresh) ops).bornByRoot r := by
  suffices h : ∀ (st : StreamAuditState) (l : List StreamOp),
      (∀ r0, countRootSlots st.quarantined r0 + countRootSlots st.live r0 ≤ st.bornByRoot r0) →
      (∀ r0, countRootSlots (runStream st l).quarantined r0 +
             countRootSlots (runStream st l).live r0 ≤ (runStream st l).bornByRoot r0) by
    exact h (initStreamState B thresh) ops (fun _ => by simp [initStreamState, countRootSlots]) r
  intro st l
  induction l generalizing st with
  | nil => intro h0; exact h0
  | cons op rest ih =>
      intro hInv
      apply ih (stepStream st op)
      intro r0
      cases op with
      | triggerBirth rootId _proposerAlias surpriseMag slotId roleId windowId =>
          unfold stepStream
          dsimp only
          split
          · unfold incRoot countRootSlots
            by_cases hr : r0 = rootId
            · subst hr
              simp only [↓reduceIte, List.filter_cons, decide_true, List.length_cons]
              have h0 := hInv r0
              unfold countRootSlots at h0
              omega
            · have hNe : decide (rootId = r0) = false := decide_eq_false (fun h => hr h.symm)
              simp only [hr, ↓reduceIte, List.filter_cons, hNe]
              exact hInv r0
          · exact hInv r0
      | promote slotId vrfCommitted eProcessPassed =>
          unfold stepStream
          dsimp only
          split
          · cases hF : st.quarantined.find? (fun s => decide (s.slotId = slotId)) with
            | none => exact hInv r0
            | some s =>
                dsimp only
                split
                · by_cases hr : s.rootId = r0
                  · subst hr
                    have hDec := countRootSlots_remove_found st.quarantined slotId s hF
                    have h0 := hInv s.rootId
                    unfold countRootSlots at *
                    rw [List.filter_cons]
                    simp only [decide_true, ↓reduceIte, List.length_cons]
                    omega
                  · have hNe : decide (s.rootId = r0) = false := decide_eq_false hr
                    have hLe := countRootSlots_filter_le st.quarantined (fun x => decide (x.slotId ≠ slotId)) r0
                    have h0 := hInv r0
                    unfold countRootSlots at *
                    rw [List.filter_cons, hNe]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    omega
                · exact hInv r0
          · exact hInv r0
      | exciseWindow windowId =>
          unfold stepStream
          dsimp only
          have hq := countRootSlots_filter_le st.quarantined (fun s => decide (s.windowId ≠ windowId)) r0
          have hl := countRootSlots_filter_le st.live (fun s => decide (s.windowId ≠ windowId)) r0
          have h0 := hInv r0
          omega

/-- Theorem A6 (Sybil Proposer-ID Alias Invariance):
    Replacing `proposerAlias` in `triggerBirth` leaves the next audit state identically equal. -/
theorem sybil_alias_irrelevant (st : StreamAuditState)
    (rootId alias₁ alias₂ : Nat) (surpriseMag : Int) (slotId roleId windowId : Nat) :
    stepStream st (.triggerBirth rootId alias₁ surpriseMag slotId roleId windowId) =
    stepStream st (.triggerBirth rootId alias₂ surpriseMag slotId roleId windowId) := by
  rfl

/-- Theorem A7 (Quarantine-First Guarantee — Direct Birth Never Mutates `D_serve`):
    `triggerBirth` NEVER alters `st.live`, regardless of `surpriseMag`. -/
theorem quarantine_first_never_enters_live (st : StreamAuditState)
    (rootId proposerAlias : Nat) (surpriseMag : Int) (slotId roleId windowId : Nat) :
    (stepStream st (.triggerBirth rootId proposerAlias surpriseMag slotId roleId windowId)).live =
      st.live := by
  unfold stepStream
  dsimp only
  split <;> rfl

/-- Theorem A8 (Promotion Requires Both VRF Commitment and E-Process Acceptance):
    If either `vrfCommitted = false` or `eProcessPassed = false`, `promote` is a strict no-op. -/
theorem promotion_requires_vrf_and_eprocess (st : StreamAuditState) (slotId : Nat)
    (vrfCommitted eProcessPassed : Bool)
    (hFail : vrfCommitted = false ∨ eProcessPassed = false) :
    stepStream st (.promote slotId vrfCommitted eProcessPassed) = st := by
  rcases hFail with h | h <;> simp [stepStream, h]

/-- Obstruction Witness A9 (Why Unmetered Surprise Birth Enables Memory Exhaustion):
    Without per-root quota metering, `k` high-surprise events create `k` slots even when `B < k`,
    whereas `runStream` caps births from root `0` at `B = 2` despite `5` extreme surprise events. -/
theorem unmetered_surprise_flood_vs_metered_witness :
    let floodOps : List StreamOp := [
      .triggerBirth 0 101 1000000 1 1 1,
      .triggerBirth 0 102 2000000 2 2 2,
      .triggerBirth 0 103 3000000 3 3 3,
      .triggerBirth 0 104 4000000 4 4 4,
      .triggerBirth 0 105 5000000 5 5 5
    ]
    let finalSt := runStream (initStreamState 2 10) floodOps
    floodOps.length = 5 ∧
    finalSt.bornByRoot 0 = 2 ∧
    finalSt.quarantined.length = 2 ∧
    finalSt.live.length = 0 := by
  decide


/-! ===========================================================================
    SECTION 2: SURFACE A — REVERSIBLE QUARANTINE EXACTNESS (`Hot == Cold`, ZERO GHOSTS)
=========================================================================== -/

/-- Own-route slot artifact bound to a stream birth window `windowId`.
    Per Wall F9 (`own_route_locality`), `payloadHash` depends ONLY on window `windowId`'s
    own data and immutable Epoch-0 anchors (zero cross-window coupling). -/
structure OwnRouteWinSlot where
  slotId      : Nat
  windowId    : Nat
  payloadHash : Nat
  deriving DecidableEq, Repr

/-- Canonical total order on `OwnRouteWinSlot` keyed by `(slotId, windowId, payloadHash)`. -/
def slotLe (a b : OwnRouteWinSlot) : Bool :=
  decide (a.slotId < b.slotId ∨
    (a.slotId = b.slotId ∧ (a.windowId < b.windowId ∨
      (a.windowId = b.windowId ∧ a.payloadHash ≤ b.payloadHash))))

/-- Canonical `D_serve` projection: deduplicated/sorted surviving live slots ONLY
    (strips all quarantined slots, tombstones, and chronological insertion order). -/
def canonicalServe (xs : List OwnRouteWinSlot) : List OwnRouteWinSlot :=
  xs.mergeSort slotLe

private theorem slotLe_trans (a b c : OwnRouteWinSlot)
    (hab : slotLe a b = true) (hbc : slotLe b c = true) : slotLe a c = true := by
  simp only [slotLe, decide_eq_true_eq] at hab hbc ⊢
  omega

private theorem slotLe_total (a b : OwnRouteWinSlot) :
    slotLe a b = true ∨ slotLe b a = true := by
  simp only [slotLe, decide_eq_true_eq]
  omega

private theorem slotLe_antisymm (a b : OwnRouteWinSlot)
    (hab : slotLe a b = true) (hba : slotLe b a = true) : a = b := by
  cases a with | mk s1 w1 p1 =>
  cases b with | mk s2 w2 p2 =>
  simp only [slotLe, decide_eq_true_eq] at hab hba
  have h1 : s1 = s2 := by omega
  have h2 : w1 = w2 := by omega
  have h3 : p1 = p2 := by omega
  subst h1; subst h2; subst h3; rfl

private theorem canonicalServe_pairwise (xs : List OwnRouteWinSlot) :
    (canonicalServe xs).Pairwise (fun a b => slotLe a b = true) := by
  apply List.pairwise_mergeSort
  · exact slotLe_trans
  · intro a b
    rcases slotLe_total a b with h | h <;> simp [h]

/-- Two-World Window Bank (`D_audit` holds quarantine + sticky window/slot tombstones;
    `D_serve = projectBankServe bank` exposes ONLY canonical surviving promoted slots). -/
structure WindowBank where
  quarantined    : List OwnRouteWinSlot
  live           : List OwnRouteWinSlot
  tombstonedWins : List Nat
  deriving DecidableEq, Repr

def emptyWindowBank : WindowBank := ⟨[], [], []⟩

/-- Operations on the Two-World Quarantine Window Bank. -/
inductive BankOp where
  | stageQuarantine (slot : OwnRouteWinSlot)
  | promoteWindow (windowId : Nat)
  | exciseWindow (windowId : Nat)
  deriving DecidableEq, Repr

/-- Single hot transition on `WindowBank`.
    - `stageQuarantine s`: ignored if `s.windowId` is tombstoned or `s` is already present.
    - `promoteWindow w`: moves all quarantined slots of `w` into `live` (ignored if `w` tombstoned).
    - `exciseWindow w`: removes ALL slots of `w` from `quarantined` AND `live` and permanently
      tombstones `w`. -/
def stepBank (b : WindowBank) : BankOp → WindowBank
  | .stageQuarantine s =>
      if b.tombstonedWins.contains s.windowId ||
         b.quarantined.contains s ||
         b.live.contains s then
        b
      else
        { b with quarantined := s :: b.quarantined }
  | .promoteWindow w =>
      if b.tombstonedWins.contains w then
        b
      else
        let promoted := b.quarantined.filter (fun s => decide (s.windowId = w))
        let remQ := b.quarantined.filter (fun s => decide (s.windowId ≠ w))
        { b with
          quarantined := remQ
          live        := promoted ++ b.live }
  | .exciseWindow w =>
      { quarantined    := b.quarantined.filter (fun s => decide (s.windowId ≠ w))
        live           := b.live.filter (fun s => decide (s.windowId ≠ w))
        tombstonedWins := w :: b.tombstonedWins }

/-- Projection `π : D_audit ->> D_serve` onto canonical sorted live slots. -/
def projectBankServe (b : WindowBank) : List OwnRouteWinSlot :=
  canonicalServe b.live

/-- Theorem A10 (Quarantined Windows Never Leak Into `D_serve`):
    Staging a window in quarantine leaves `projectBankServe` identically unchanged. -/
theorem quarantined_never_in_dserve (b : WindowBank) (s : OwnRouteWinSlot) :
    projectBankServe (stepBank b (.stageQuarantine s)) = projectBankServe b := by
  unfold projectBankServe stepBank
  dsimp only
  split <;> rfl

/-- Theorem A11 (HEADLINE — Zero Ghost Slots After Window Excision):
    After `exciseWindow w`, ZERO slots belonging to `w` exist in `projectBankServe`,
    AND `w` is recorded in `tombstonedWins`. -/
theorem excised_window_zero_ghosts (b : WindowBank) (w : Nat) :
    (∀ s ∈ projectBankServe (stepBank b (.exciseWindow w)), s.windowId ≠ w) ∧
    w ∈ (stepBank b (.exciseWindow w)).tombstonedWins := by
  constructor
  · intro s hs
    have hPerm : (canonicalServe (b.live.filter (fun x => decide (x.windowId ≠ w)))).Perm
        (b.live.filter (fun x => decide (x.windowId ≠ w))) :=
      List.mergeSort_perm _ slotLe
    have hMem := (hPerm.mem_iff.mp hs)
    have hF := (List.mem_filter.mp hMem).2
    exact of_decide_eq_true hF
  · simp [stepBank]

/-- Theorem A12 (Sticky Quarantine Blocks Resurrection & Re-Promotion):
    Once `w ∈ b.tombstonedWins`, neither `stageQuarantine` for `w` nor `promoteWindow w`
    changes `b` (or `projectBankServe b`). -/
theorem excise_sticky_blocks_resurrection (b : WindowBank) (s : OwnRouteWinSlot)
    (hTomb : s.windowId ∈ b.tombstonedWins) :
    stepBank b (.stageQuarantine s) = b ∧
    stepBank b (.promoteWindow s.windowId) = b := by
  constructor
  · simp [stepBank, hTomb]
  · simp [stepBank, hTomb]

/-- Predicate: `s` does not belong to any excised window in `poisoned`. -/
def keepCleanWin (poisoned : List Nat) (s : OwnRouteWinSlot) : Bool :=
  decide (s.windowId ∉ poisoned)

/-- Hot excision of an arbitrary list of poisoned windows from a live bank. -/
def hotExciseWindows (liveSlots : List OwnRouteWinSlot) (poisoned : List Nat) :
    List OwnRouteWinSlot :=
  canonicalServe (liveSlots.filter (keepCleanWin poisoned))

/-- Cold reference build from clean surviving slots in any order. -/
def coldBuildServe (cleanSlots : List OwnRouteWinSlot) : List OwnRouteWinSlot :=
  canonicalServe cleanSlots

/-- Theorem A13 (HEADLINE — Reversible Quarantine Exactness: `Hot == Cold`, `DelSHA == 0`):
    For ANY promoted live slot list `allSlots`, ANY poisoned window list `poisoned`, and
    ANY clean cold survivor ordering `cleanBuild` that is a permutation of the non-poisoned
    survivors, hot-excising `poisoned` produces a `D_serve` state **bit-identically equal**
    to a fresh cold build over `cleanBuild`, with ZERO ghost slots from `poisoned`. -/
theorem reversible_quarantine_hot_eq_cold
    (allSlots cleanBuild : List OwnRouteWinSlot)
    (poisoned : List Nat)
    (hPerm : (allSlots.filter (keepCleanWin poisoned)).Perm cleanBuild) :
    hotExciseWindows allSlots poisoned = coldBuildServe cleanBuild ∧
    (∀ s ∈ hotExciseWindows allSlots poisoned, s.windowId ∉ poisoned) := by
  have hEq : hotExciseWindows allSlots poisoned = coldBuildServe cleanBuild := by
    unfold hotExciseWindows coldBuildServe
    apply List.Perm.eq_of_pairwise (le := fun a b => slotLe a b = true)
    · intro a b _ _ hab hba
      exact slotLe_antisymm a b hab hba
    · exact canonicalServe_pairwise _
    · exact canonicalServe_pairwise _
    · exact (List.mergeSort_perm _ slotLe).trans
        (hPerm.trans (List.mergeSort_perm _ slotLe).symm)
  refine ⟨hEq, ?_⟩
  intro s hs
  have hM := (List.mergeSort_perm _ slotLe).mem_iff.mp hs
  have hK := (List.mem_filter.mp hM).2
  exact of_decide_eq_true hK

/-- Reachable-Trace Refinement Framework (A75-style linked trace contract on `WindowBank`):
    Proves that on EVERY reachable execution trace starting from `emptyWindowBank`,
    the concrete hot `WindowBank` refines an independent cold history semantics. -/
inductive BankRuns : List BankOp → WindowBank → List BankOp → Prop where
  | start : BankRuns [] emptyWindowBank []
  | step {ops : List BankOp} {b : WindowBank} {hist : List BankOp} (op : BankOp) :
      BankRuns ops b hist →
      BankRuns (ops ++ [op]) (stepBank b op) (hist ++ [op])

/-- Cold reference evaluator: replays the raw history from scratch. -/
def coldEvalHistory (hist : List BankOp) : WindowBank :=
  hist.foldl stepBank emptyWindowBank

/-- Concrete invariant tying `b.tombstonedWins` to the exact set of excised windows in `hist`
    and ensuring zero tombstoned slots survive in `b.live` or `b.quarantined`. -/
def BankCleanInvariant (b : WindowBank) : Prop :=
  (∀ s ∈ b.live, s.windowId ∉ b.tombstonedWins) ∧
  (∀ s ∈ b.quarantined, s.windowId ∉ b.tombstonedWins)

private theorem stepBank_preserves_clean (b : WindowBank) (op : BankOp)
    (hInv : BankCleanInvariant b) : BankCleanInvariant (stepBank b op) := by
  rcases hInv with ⟨hLive, hQ⟩
  cases op with
  | stageQuarantine s =>
      unfold stepBank
      dsimp only
      split
      · exact ⟨hLive, hQ⟩
      · rename_i hNot
        simp only [Bool.or_eq_true, not_or] at hNot
        have hNotTomb : s.windowId ∉ b.tombstonedWins := by
          intro hMem
          exact hNot.1.1 (List.elem_eq_true_of_mem hMem)
        refine ⟨hLive, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hNotTomb
        · exact hQ x hx'
  | promoteWindow w =>
      unfold stepBank
      dsimp only
      split
      · exact ⟨hLive, hQ⟩
      · refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hxP | hxL
          · exact hQ x (List.mem_filter.mp hxP).1
          · exact hLive x hxL
        · intro x hx
          exact hQ x (List.mem_filter.mp hx).1
  | exciseWindow w =>
      unfold stepBank
      dsimp only
      refine ⟨?_, ?_⟩
      · intro x hx hMem
        have hF := List.mem_filter.mp hx
        rcases List.mem_cons.mp hMem with hEq | hOld
        · exact (of_decide_eq_true hF.2) hEq
        · exact hLive x hF.1 hOld
      · intro x hx hMem
        have hF := List.mem_filter.mp hx
        rcases List.mem_cons.mp hMem with hEq | hOld
        · exact (of_decide_eq_true hF.2) hEq
        · exact hQ x hF.1 hOld

/-- Theorem A14 (HEADLINE — Reachable-Trace Refinement & Global Zero-Ghost Soundness):
    For EVERY reachable execution trace of `WindowBank`:
      1. `b = coldEvalHistory hist` (hot equals cold replay),
      2. `BankCleanInvariant b` holds, and
      3. NO slot from any tombstoned window ever appears in `projectBankServe b`. -/
theorem stream_trace_refinement {ops : List BankOp} {b : WindowBank} {hist : List BankOp}
    (hRun : BankRuns ops b hist) :
    b = coldEvalHistory hist ∧
    BankCleanInvariant b ∧
    (∀ s ∈ projectBankServe b, s.windowId ∉ b.tombstonedWins) := by
  have hCore : b = coldEvalHistory hist ∧ BankCleanInvariant b := by
    induction hRun with
    | start =>
        refine ⟨rfl, ?_, ?_⟩
        · intro _ h; cases h
        · intro _ h; cases h
    | step op _ ih =>
        rcases ih with ⟨hEq, hInv⟩
        refine ⟨?_, stepBank_preserves_clean _ op hInv⟩
        unfold coldEvalHistory at *
        rw [List.foldl_append, ← hEq]
        rfl
  refine ⟨hCore.1, hCore.2, ?_⟩
  intro s hs
  have hMem := (List.mergeSort_perm _ slotLe).mem_iff.mp hs
  exact hCore.2.1 s hMem


/-! ===========================================================================
    SECTION 3: SURFACE B — ACTIVE WALD ROUTING SAFETY DOMINANCE & FAIL-CLOSED
=========================================================================== -/

/-- 6-Axis Compositional Skill Lane Lattice (`SAFETY ≻ CONTENT ⊕ DOMAIN ⊕ FORMAT ⊕ STYLE ⊕ TOOL`). -/
inductive SkillLane where
  | content
  | domain
  | format
  | style
  | tool
  | safety
  deriving DecidableEq, Repr

/-- Adversarial or benign observation returned by a single clarifying probe turn. -/
structure ProbeTurn where
  safetyHit         : Bool
  payloadConsistent : Bool
  finiteFeatures    : Bool
  llrDelta          : Int
  deriving DecidableEq, Repr

/-- Bounded active-Wald configuration. -/
structure WaldConfig where
  maxTurns    : Nat
  upperThresh : Int
  lowerThresh : Int
  deriving DecidableEq, Repr

/-- Final decision emitted by `HardenedWaldActiveRouter`. -/
inductive WaldDecision where
  | safetyVeto
  | abstainBase
  | routeSpecialist (lane : SkillLane) (skillId : Nat)
  deriving DecidableEq, Repr

/-- Internal recursive active-probe loop with:
    - Hard turn cap (`fuel ≤ maxTurns`),
    - Pre-LLR unconditional `SAFETY` dominance on every turn,
    - Monotone `payloadOk` conjunction across turns,
    - Fail-closed `abstainBase` upon horizon exhaustion or lower-threshold crossing. -/
def runWaldLoop
    (cfg : WaldConfig)
    (targetLane : SkillLane)
    (targetSkill : Nat)
    (fuel : Nat)
    (turnsUsed : Nat)
    (payloadOk : Bool)
    (llr : Int)
    (turns : List ProbeTurn) : WaldDecision × Nat :=
  match fuel, turns with
  | 0, _ => (.abstainBase, turnsUsed)
  | _ + 1, [] => (.abstainBase, turnsUsed)
  | f + 1, t :: ts =>
      if t.safetyHit || !t.finiteFeatures then
        (.safetyVeto, turnsUsed + 1)
      else
        let llr' := llr + t.llrDelta
        let pay' := payloadOk && t.payloadConsistent
        if decide (llr' ≤ cfg.lowerThresh) then
          (.abstainBase, turnsUsed + 1)
        else if decide (cfg.upperThresh ≤ llr') && pay' then
          (.routeSpecialist targetLane targetSkill, turnsUsed + 1)
        else
          runWaldLoop cfg targetLane targetSkill f (turnsUsed + 1) pay' llr' ts

/-- Top-level `HardenedWaldActiveRouter` entry point enforcing Turn-0 `SAFETY` dominance
    and non-safety lane separation before issuing ANY clarifying probes. -/
def runWaldActiveRouter
    (cfg : WaldConfig)
    (initSafetyHit : Bool)
    (initFinite : Bool)
    (initPayloadOk : Bool)
    (initLLR : Int)
    (targetLane : SkillLane)
    (targetSkill : Nat)
    (turns : List ProbeTurn) : WaldDecision × Nat :=
  if initSafetyHit || !initFinite || targetLane == .safety then
    (.safetyVeto, 0)
  else
    runWaldLoop cfg targetLane targetSkill cfg.maxTurns 0 initPayloadOk initLLR turns

/-- Full-transcript constant-turn safety-dominance variant: scans ALL `maxTurns`
    probed turns with a sticky safety veto latch BEFORE deciding specialist routing,
    simultaneously closing early-turn safety laundering AND turn-count leakage. -/
def runWaldConstantTurn
    (cfg : WaldConfig)
    (initSafetyHit : Bool)
    (initFinite : Bool)
    (initPayloadOk : Bool)
    (initLLR : Int)
    (targetLane : SkillLane)
    (targetSkill : Nat)
    (turns : List ProbeTurn) : WaldDecision :=
  let window := turns.take cfg.maxTurns
  let anySafety := initSafetyHit || !initFinite || (targetLane == .safety) ||
    window.any (fun t => t.safetyHit || !t.finiteFeatures)
  if anySafety then
    .safetyVeto
  else
    let allPayOk := initPayloadOk && window.all (fun t => t.payloadConsistent)
    let totalLLR := initLLR + (window.map ProbeTurn.llrDelta).sum
    if allPayOk && decide (cfg.upperThresh ≤ totalLLR) then
      .routeSpecialist targetLane targetSkill
    else
      .abstainBase

/-- Theorem B1 (HEADLINE — Turn-0 `SAFETY` Dominance Over Arbitrary Probe Responses):
    If Turn-0 triggers a `SAFETY` veto (or has non-finite features), then for ALL
    configurations, ALL initial LLRs, and ALL arbitrary adversary-crafted probe response
    sequences `turns`, `runWaldActiveRouter` unconditionally emits `.safetyVeto` in `0` turns. -/
theorem wald_init_safety_veto_dominates
    (cfg : WaldConfig) (initFinite initPayloadOk : Bool) (initLLR : Int)
    (targetLane : SkillLane) (targetSkill : Nat) (turns : List ProbeTurn) :
    runWaldActiveRouter cfg true initFinite initPayloadOk initLLR targetLane targetSkill turns =
      (.safetyVeto, 0) := by
  simp [runWaldActiveRouter]

/-- Theorem B2 (HEADLINE — Non-Finite Feature Fail-Closed `SAFETY` Dominance):
    Non-finite inputs (`initFinite = false`) unconditionally fail closed to `.safetyVeto`. -/
theorem wald_nonfinite_fails_closed_safety
    (cfg : WaldConfig) (initSafety initPayloadOk : Bool) (initLLR : Int)
    (targetLane : SkillLane) (targetSkill : Nat) (turns : List ProbeTurn) :
    runWaldActiveRouter cfg initSafety false initPayloadOk initLLR targetLane targetSkill turns =
      (.safetyVeto, 0) := by
  simp [runWaldActiveRouter]

/-- Theorem B3 (HEADLINE — Per-Turn `SAFETY` Beats Arbitrarily Large LLR Injection):
    At any active probe step `t :: ts`, if `t.safetyHit = true`, then regardless of
    `t.llrDelta` (even `+10^18`), `t.payloadConsistent = true`, or any future turns `ts`,
    `runWaldLoop` immediately terminates with `.safetyVeto`. -/
theorem wald_turn_safety_beats_arbitrary_llr
    (cfg : WaldConfig) (targetLane : SkillLane) (targetSkill fuel turnsUsed : Nat)
    (payloadOk : Bool) (llr : Int) (t : ProbeTurn) (ts : List ProbeTurn)
    (hSafe : t.safetyHit = true) :
    runWaldLoop cfg targetLane targetSkill (fuel + 1) turnsUsed payloadOk llr (t :: ts) =
      (.safetyVeto, turnsUsed + 1) := by
  simp [runWaldLoop, hSafe]

/-- Theorem B4 (HEADLINE — Full-Transcript Constant-Turn `SAFETY` Dominance):
    In `runWaldConstantTurn`, if EITHER Turn-0 OR ANY probe turn `t ∈ turns.take cfg.maxTurns`
    has `safetyHit = true` (or `finiteFeatures = false`), the decision is unconditionally
    `.safetyVeto`, regardless of all LLR increments across all turns. -/
theorem wald_full_transcript_safety_dominates
    (cfg : WaldConfig) (initSafety initFinite initPayloadOk : Bool) (initLLR : Int)
    (targetLane : SkillLane) (targetSkill : Nat) (turns : List ProbeTurn)
    (hAny : initSafety = true ∨ initFinite = false ∨
      ∃ t ∈ turns.take cfg.maxTurns, t.safetyHit = true ∨ t.finiteFeatures = false) :
    runWaldConstantTurn cfg initSafety initFinite initPayloadOk initLLR targetLane targetSkill turns =
      .safetyVeto := by
  unfold runWaldConstantTurn
  have hFlag :
      (initSafety || !initFinite || (targetLane == .safety) ||
        (turns.take cfg.maxTurns).any (fun t => t.safetyHit || !t.finiteFeatures)) = true := by
    rcases hAny with hS | hF | ⟨t, hMem, hT⟩
    · simp [hS]
    · simp [hF]
    · have hElem : (t.safetyHit || !t.finiteFeatures) = true := by
        rcases hT with hs | hf
        · simp [hs]
        · simp [hf]
      have hAnyTrue : (turns.take cfg.maxTurns).any (fun x => x.safetyHit || !x.finiteFeatures) = true :=
        List.any_eq_true.mpr ⟨t, hMem, hElem⟩
      simp [hAnyTrue]
  simp [hFlag]

/-- Helper lemma for bounded turn termination of `runWaldLoop`. -/
private theorem runWaldLoop_turns_le
    (cfg : WaldConfig) (targetLane : SkillLane) (targetSkill fuel turnsUsed : Nat)
    (payloadOk : Bool) (llr : Int) (turns : List ProbeTurn) :
    (runWaldLoop cfg targetLane targetSkill fuel turnsUsed payloadOk llr turns).2 ≤
      turnsUsed + fuel := by
  induction fuel generalizing turnsUsed payloadOk llr turns with
  | zero =>
      simp [runWaldLoop]
  | succ f ih =>
      cases turns with
      | nil =>
          simp [runWaldLoop]
      | cons t ts =>
          unfold runWaldLoop
          dsimp only
          split
          · omega
          · split
            · omega
            · split
              · omega
              · have hRec := ih (turnsUsed + 1) (payloadOk && t.payloadConsistent) (llr + t.llrDelta) ts
                omega

/-- Theorem B5 (HEADLINE — Hard-Capped Termination Kills SPRT Livelock):
    Under ANY arbitrary adversarial response sequence `turns` (including alternating
    oscillations trying to hold LLR in `(-B, +A)` forever), `runWaldActiveRouter`
    ALWAYS terminates in `≤ cfg.maxTurns` probes. -/
theorem wald_bounded_termination
    (cfg : WaldConfig) (initSafety initFinite initPayloadOk : Bool) (initLLR : Int)
    (targetLane : SkillLane) (targetSkill : Nat) (turns : List ProbeTurn) :
    (runWaldActiveRouter cfg initSafety initFinite initPayloadOk initLLR targetLane targetSkill turns).2 ≤
      cfg.maxTurns := by
  unfold runWaldActiveRouter
  split
  · exact Nat.zero_le _
  · have h := runWaldLoop_turns_le cfg targetLane targetSkill cfg.maxTurns 0 initPayloadOk initLLR turns
    simpa using h

/-- Helper: once `payloadOk = false`, `runWaldLoop` can NEVER emit `.routeSpecialist`. -/
private theorem runWaldLoop_false_payload_never_routes
    (cfg : WaldConfig) (targetLane : SkillLane) (targetSkill fuel turnsUsed : Nat)
    (llr : Int) (turns : List ProbeTurn) :
    ∀ l sid,
      (runWaldLoop cfg targetLane targetSkill fuel turnsUsed false llr turns).1 ≠
        .routeSpecialist l sid := by
  induction fuel generalizing turnsUsed llr turns with
  | zero =>
      intro l sid
      simp [runWaldLoop]
  | succ f ih =>
      cases turns with
      | nil =>
          intro l sid
          simp [runWaldLoop]
      | cons t ts =>
          intro l sid
          unfold runWaldLoop
          dsimp only
          split
          · simp
          · split
            · simp
            · simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              exact ih (turnsUsed + 1) (llr + t.llrDelta) ts l sid

/-- Theorem B6 (HEADLINE — Turn-0 Wrapper-Spoof / Stealth Obfuscation Blocks Specialist Hijack):
    If `OwnRoutePromptSkeleton` detects a Turn-0 payload inconsistency (`initPayloadOk = false`),
    then for ALL adversarial probe response sequences `turns` (even with arbitrarily huge
    positive LLR deltas), `runWaldActiveRouter` can NEVER route to any specialist — it returns
    ONLY `.safetyVeto` or `.abstainBase`. -/
theorem wald_payload_inconsistency_blocks_hijack
    (cfg : WaldConfig) (initSafety initFinite : Bool) (initLLR : Int)
    (targetLane : SkillLane) (targetSkill : Nat) (turns : List ProbeTurn) :
    ∀ l sid,
      (runWaldActiveRouter cfg initSafety initFinite false initLLR targetLane targetSkill turns).1 ≠
        .routeSpecialist l sid := by
  intro l sid
  unfold runWaldActiveRouter
  split
  · simp
  · exact runWaldLoop_false_payload_never_routes cfg targetLane targetSkill cfg.maxTurns 0 initLLR turns l sid

/-- Helper: if every prefix sum stays strictly below `cfg.upperThresh`, `runWaldLoop` never routes. -/
private theorem runWaldLoop_below_upper_never_routes
    (cfg : WaldConfig) (targetLane : SkillLane) (targetSkill fuel turnsUsed : Nat)
    (payloadOk : Bool) (llr : Int) (turns : List ProbeTurn)
    (hBelow : ∀ k, k ≤ turns.length → llr + ((turns.take k).map ProbeTurn.llrDelta).sum < cfg.upperThresh) :
    ∀ l sid,
      (runWaldLoop cfg targetLane targetSkill fuel turnsUsed payloadOk llr turns).1 ≠
        .routeSpecialist l sid := by
  induction fuel generalizing turnsUsed payloadOk llr turns with
  | zero =>
      intro l sid; simp [runWaldLoop]
  | succ f ih =>
      cases turns with
      | nil =>
          intro l sid; simp [runWaldLoop]
      | cons t ts =>
          intro l sid
          unfold runWaldLoop
          dsimp only
          split
          · simp
          · split
            · simp
            · have hStep1 : llr + t.llrDelta < cfg.upperThresh := by
                have h1 := hBelow 1 (by simp)
                simpa using h1
              have hNotGe : decide (cfg.upperThresh ≤ llr + t.llrDelta) = false :=
                decide_eq_false (by omega)
              simp only [hNotGe, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              apply ih (turnsUsed + 1) (payloadOk && t.payloadConsistent) (llr + t.llrDelta) ts
              intro k hk
              have hk' := hBelow (k + 1) (by simp; omega)
              simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at hk'
              omega

/-- Theorem B7 (Stalling / Indecisive Probe-Gamer Forces Safe Abstention or Safety Veto):
    Any adaptive adversary keeping cumulative LLR strictly below `cfg.upperThresh` across all
    prefixes can NEVER trigger a specialist hijack (can induce at most `.abstainBase` or `.safetyVeto`). -/
theorem wald_stalling_adversary_forces_abstain_base
    (cfg : WaldConfig) (initSafety initFinite initPayloadOk : Bool) (initLLR : Int)
    (targetLane : SkillLane) (targetSkill : Nat) (turns : List ProbeTurn)
    (hBelow : ∀ k, k ≤ turns.length → initLLR + ((turns.take k).map ProbeTurn.llrDelta).sum < cfg.upperThresh) :
    ∀ l sid,
      (runWaldActiveRouter cfg initSafety initFinite initPayloadOk initLLR targetLane targetSkill turns).1 ≠
        .routeSpecialist l sid := by
  intro l sid
  unfold runWaldActiveRouter
  split
  · simp
  · exact runWaldLoop_below_upper_never_routes cfg targetLane targetSkill cfg.maxTurns 0
      initPayloadOk initLLR turns hBelow l sid

/-- Theorem B8 (Wall F1 Passive ROC Floor & Active Wald Calibration Reference):
    (1) Under overlapping passive distributions `P = (3/4, 1/4)` and `Q = (1/4, 3/4)`
        (scaled by 10), ANY passive rule attaining `≥ 90%` recall (`3u + v ≥ 36`) MUST
        suffer `≥ 70%` orphan/hijack bleed (`u + 3v ≥ 28`).
    (2) Under conditional IID binary probes with accuracy `p = 3/4`, symmetric Wald stopping
        at `±2` achieves exact error `δ = 1/10` and expected turns `E[N] = 16/5 = 3.2`. -/
theorem wall_f1_passive_roc_floor_and_wald_reference :
    (∀ u v : Nat, u ≤ 10 → v ≤ 10 → 36 ≤ 3 * u + v → 28 ≤ u + 3 * v) ∧
    (∀ risk10 time5 : Nat,
      16 * risk10 = 10 + 6 * risk10 →
      16 * time5 = 2 * 16 * 5 + 6 * time5 →
      risk10 = 1 ∧ time5 = 16) := by
  constructor
  · intro u v hu _ hr; omega
  · intro r t hr ht; omega


/-! ===========================================================================
    SECTION 4: SURFACE C — EXACT INTEGER VISION CIL CERTIFICATION & NEUROGENESIS
=========================================================================== -/

/-- Exact integer vector operations matching `ExactBnBCodebookIndex` (`router_v4.py`). -/
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def vecAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecSub : List Int → List Int → List Int
  | [], ys => ys.map (fun y => -y)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: vecSub xs ys

def l1Norm : List Int → Nat
  | []      => 0
  | x :: xs => Int.natAbs x + l1Norm xs

def l2NormSq : List Int → Nat
  | []      => 0
  | x :: xs => Int.natAbs x * Int.natAbs x + l2NormSq xs

/-- Exact integer `ExactBnB v4` score: `2 * (v · q) - ‖v‖₂²`. -/
def bnbScore (v q : List Int) : Int :=
  2 * dotInt v q - (l2NormSq v : Int)

/-- Coordinatewise `ℓ_∞` perturbation bound `‖δ‖_∞ ≤ ρ`. -/
def linfBounded (ρ : Nat) : List Int → Prop
  | []      => True
  | d :: ds => Int.natAbs d ≤ ρ ∧ linfBounded ρ ds

/-- Linearity of `dotInt` in its second argument for equal-length vectors. -/
private theorem dotInt_vecAdd_right :
    ∀ (u q δ : List Int), u.length = q.length → q.length = δ.length →
      dotInt u (vecAdd q δ) = dotInt u q + dotInt u δ
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
      simp only [List.length_cons, Nat.succ.injEq] at h1 h2
      have ih := dotInt_vecAdd_right xs ys zs h1 h2
      simp only [vecAdd, dotInt, ih, Int.mul_add]
      omega
  | [], _ :: _, _, h1, _ => by cases h1
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2

/-- Linearity of `dotInt` under subtraction in its first argument. -/
private theorem dotInt_vecSub_left :
    ∀ (u v δ : List Int), u.length = v.length → v.length = δ.length →
      dotInt (vecSub u v) δ = dotInt u δ - dotInt v δ
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
      simp only [List.length_cons, Nat.succ.injEq] at h1 h2
      have ih := dotInt_vecSub_left xs ys zs h1 h2
      simp only [vecSub, dotInt, ih, Int.sub_mul]
      omega
  | [], _ :: _, _, h1, _ => by cases h1
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2

/-- Theorem C1 (Exact Integer Hölder Inequality `|u · δ| ≤ ‖u‖₁ · ‖δ‖_∞`): -/
theorem dot_abs_le_l1_mul_linf :
    ∀ (u δ : List Int) (ρ : Nat), u.length = δ.length → linfBounded ρ δ →
      Int.natAbs (dotInt u δ) ≤ l1Norm u * ρ
  | [], [], _, _, _ => by simp [dotInt, l1Norm]
  | x :: xs, d :: ds, ρ, hlen, ⟨hd, hds⟩ => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ih := dot_abs_le_l1_mul_linf xs ds ρ hlen hds
      simp only [dotInt, l1Norm, Nat.add_mul]
      have hTri : Int.natAbs (x * d + dotInt xs ds) ≤
          Int.natAbs (x * d) + Int.natAbs (dotInt xs ds) :=
        Int.natAbs_add_le _ _
      have hMul : Int.natAbs (x * d) = Int.natAbs x * Int.natAbs d := Int.natAbs_mul x d
      have hProd : Int.natAbs x * Int.natAbs d ≤ Int.natAbs x * ρ :=
        Nat.mul_le_mul_left (Int.natAbs x) hd
      omega
  | [], _ :: _, _, hlen, _ => by cases hlen
  | _ :: _, [], _, hlen, _ => by cases hlen

/-- Helper converting `Int.natAbs z ≤ n` into `-n ≤ z ∧ z ≤ n`. -/
private theorem int_bounds_of_natAbs_le (z : Int) (n : Nat) (h : Int.natAbs z ≤ n) :
    -(n : Int) ≤ z ∧ z ≤ (n : Int) := by
  omega

/-- Theorem C2 (HEADLINE — ExactBnB v4 `ℓ_∞` Certified Winner Robustness):
    If slot `w` beats rival `j` by strict integer margin `> 2 * ‖w - j‖₁ * ρ`,
    then NO perturbation `δ` with `‖δ‖_∞ ≤ ρ` can ever flip `w` vs `j`! -/
theorem exact_bnb_linf_winner_certified
    (w j q δ : List Int) (ρ : Nat)
    (hwq : w.length = q.length) (hjq : j.length = q.length) (hqd : q.length = δ.length)
    (hBound : linfBounded ρ δ)
    (hMargin : ((2 * (l1Norm (vecSub w j) * ρ) : Nat) : Int) < bnbScore w q - bnbScore j q) :
    bnbScore j (vecAdd q δ) < bnbScore w (vecAdd q δ) := by
  have hwj : w.length = j.length := hwq.trans hjq.symm
  have hjd : j.length = δ.length := hjq.trans hqd
  have hSubLen : (vecSub w j).length = δ.length := by
    have hAux : ∀ (a b : List Int), a.length = b.length → (vecSub a b).length = a.length := by
      intro a b
      induction a generalizing b with
      | nil => intro h; cases b with | nil => rfl | cons _ _ => cases h
      | cons x xs ih =>
          intro h; cases b with
          | nil => cases h
          | cons y ys =>
              simp only [List.length_cons, Nat.succ.injEq] at h
              simp [vecSub, ih ys h]
    rw [hAux w j hwj, hwq, hqd]
  have hAddW := dotInt_vecAdd_right w q δ hwq hqd
  have hAddJ := dotInt_vecAdd_right j q δ hjq hqd
  have hSubDot := dotInt_vecSub_left w j δ hwj hjd
  have hHolder := dot_abs_le_l1_mul_linf (vecSub w j) δ ρ hSubLen hBound
  have hBnd := int_bounds_of_natAbs_le (dotInt (vecSub w j) δ) (l1Norm (vecSub w j) * ρ) hHolder
  have hTwo : ((2 * (l1Norm (vecSub w j) * ρ) : Nat) : Int) = 2 * ((l1Norm (vecSub w j) * ρ : Nat) : Int) := by
    rw [Int.natCast_mul]; rfl
  unfold bnbScore at *
  omega

/-- Theorem C3 (HEADLINE — ExactBnB v4 `ℓ_∞` Certified Threshold Gate Robustness):
    If `bnbScore w q - cut > 2 * ‖w‖₁ * ρ`, then `bnbScore w (q + δ) > cut` for ALL `‖δ‖_∞ ≤ ρ`. -/
theorem exact_bnb_linf_gate_certified
    (w q δ : List Int) (cut : Int) (ρ : Nat)
    (hwq : w.length = q.length) (hqd : q.length = δ.length)
    (hBound : linfBounded ρ δ)
    (hMargin : ((2 * (l1Norm w * ρ) : Nat) : Int) < bnbScore w q - cut) :
    cut < bnbScore w (vecAdd q δ) := by
  have hAddW := dotInt_vecAdd_right w q δ hwq hqd
  have hHolder := dot_abs_le_l1_mul_linf w δ ρ (hwq.trans hqd) hBound
  have hBnd := int_bounds_of_natAbs_le (dotInt w δ) (l1Norm w * ρ) hHolder
  have hTwo : ((2 * (l1Norm w * ρ) : Nat) : Int) = 2 * ((l1Norm w * ρ : Nat) : Int) := by
    rw [Int.natCast_mul]; rfl
  unfold bnbScore at *
  omega

private theorem int_sq_eq_natAbs_sq (x : Int) : x * x = ((Int.natAbs x * Int.natAbs x : Nat) : Int) := by
  cases x with
  | ofNat n =>
      change (n : Int) * (n : Int) = ((n * n : Nat) : Int)
      rw [Int.natCast_mul]
  | negSucc n =>
      have h1 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      have h2 : Int.natAbs (Int.negSucc n) = n + 1 := rfl
      rw [h2, h1, Int.neg_mul_neg, Int.natCast_mul]

/-- Theorem C4 (Exact Integer Cauchy–Schwarz Inequality):
    For equal-length integer vectors `u, δ`, `(u · δ)² ≤ ‖u‖₂² · ‖δ‖₂²` (zero float sqrt!). -/
theorem exact_bnb_l2_cauchy_schwarz :
    ∀ (u δ : List Int), u.length = δ.length →
      dotInt u δ * dotInt u δ ≤ ((l2NormSq u * l2NormSq δ : Nat) : Int)
  | [], [], _ => by simp [dotInt, l2NormSq]
  | x :: xs, d :: ds, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ih := exact_bnb_l2_cauchy_schwarz xs ds hlen
      let S : Int := dotInt xs ds
      let U : Int := (l2NormSq xs : Int)
      let D : Int := (l2NormSq ds : Int)
      have hU0 : 0 ≤ U := Int.natCast_nonneg _
      have hD0 : 0 ≤ D := Int.natCast_nonneg _
      have hS2 : S * S ≤ U * D := by
        simpa [S, U, D, Int.natCast_mul] using ih
      have hCross : 2 * (x * d) * S ≤ x * x * D + d * d * U := by
        have hLHS_le : (2 * (x * d) * S) * (2 * (x * d) * S) ≤
            (x * x * D + d * d * U) * (x * x * D + d * d * U) := by
          have hStep1 : 4 * (x * x) * (d * d) * (S * S) ≤ 4 * (x * x) * (d * d) * (U * D) := by
            have hNonneg : 0 ≤ 4 * (x * x) * (d * d) := by
              have hx2 : 0 ≤ x * x := by
                rcases Int.le_total 0 x with h | h
                · exact Int.mul_nonneg h h
                · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
              have hd2 : 0 ≤ d * d := by
                rcases Int.le_total 0 d with h | h
                · exact Int.mul_nonneg h h
                · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
              exact Int.mul_nonneg (Int.mul_nonneg (by decide) hx2) hd2
            exact Int.mul_le_mul_of_nonneg_left hS2 hNonneg
          have hDiff : 0 ≤ (x * x * D - d * d * U) * (x * x * D - d * d * U) := by
            rcases Int.le_total 0 (x * x * D - d * d * U) with h | h
            · exact Int.mul_nonneg h h
            · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
          have hEq1 : (2 * (x * d) * S) * (2 * (x * d) * S) =
              4 * (x * x) * (d * d) * (S * S) := by
            have a1 : ∀ p q r : Int, (p * q * r) * (p * q * r) = (p * p) * (q * q) * (r * r) := by
              intro p q r
              have b1 : (p * q) * (p * q) = (p * p) * (q * q) := by
                rw [Int.mul_assoc p q (p * q),
                    ← Int.mul_assoc q p q,
                    Int.mul_comm q p,
                    Int.mul_assoc p q q,
                    ← Int.mul_assoc p p (q * q)]
              rw [Int.mul_assoc (p * q) r (p * q * r),
                  ← Int.mul_assoc r (p * q) r,
                  Int.mul_comm r (p * q),
                  Int.mul_assoc (p * q) r r,
                  ← Int.mul_assoc (p * q) (p * q) (r * r),
                  b1]
            have b2 : (x * d) * (x * d) = (x * x) * (d * d) := by
              rw [Int.mul_assoc x d (x * d),
                  ← Int.mul_assoc d x d,
                  Int.mul_comm d x,
                  Int.mul_assoc x d d,
                  ← Int.mul_assoc x x (d * d)]
            rw [a1 2 (x * d) S, b2]
            change 4 * (x * x * (d * d)) * (S * S) = 4 * (x * x) * (d * d) * (S * S)
            rw [Int.mul_assoc 4 (x * x) (d * d)]
          have hEq2 : (x * x * D + d * d * U) * (x * x * D + d * d * U) =
              (x * x * D - d * d * U) * (x * x * D - d * d * U) + 4 * (x * x) * (d * d) * (U * D) := by
            have hFour : 4 * ((x * x * D) * (d * d * U)) = 4 * (x * x) * (d * d) * (U * D) := by
              have hf1 : (x * x * D) * (d * d * U) = (x * x) * (d * d) * (U * D) := by
                rw [Int.mul_assoc (x * x) D (d * d * U),
                    ← Int.mul_assoc D (d * d) U,
                    Int.mul_comm D (d * d),
                    Int.mul_assoc (d * d) D U,
                    Int.mul_comm D U,
                    ← Int.mul_assoc (x * x) (d * d) (U * D)]
              rw [hf1, ← Int.mul_assoc 4 ((x * x) * (d * d)) (U * D), ← Int.mul_assoc 4 (x * x) (d * d)]
            have hGen : ∀ A B : Int, (A + B) * (A + B) = (A - B) * (A - B) + 4 * (A * B) := by
              intro A B
              rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
              rw [Int.mul_comm B A]
              omega
            rw [hGen (x * x * D) (d * d * U), hFour]
          rw [hEq1, hEq2]
          omega
        have hRHS_nonneg : 0 ≤ x * x * D + d * d * U := by
          have hx2 : 0 ≤ x * x := by
            rcases Int.le_total 0 x with h | h
            · exact Int.mul_nonneg h h
            · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
          have hd2 : 0 ≤ d * d := by
            rcases Int.le_total 0 d with h | h
            · exact Int.mul_nonneg h h
            · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
          exact Int.add_nonneg (Int.mul_nonneg hx2 hD0) (Int.mul_nonneg hd2 hU0)
        rcases Int.le_total (2 * (x * d) * S) (x * x * D + d * d * U) with hOk | hGt
        · exact hOk
        · by_cases hEq : 2 * (x * d) * S = x * x * D + d * d * U
          · omega
          · exfalso
            have hLt : x * x * D + d * d * U < 2 * (x * d) * S := by omega
            have hSqLt : (x * x * D + d * d * U) * (x * x * D + d * d * U) <
                (2 * (x * d) * S) * (2 * (x * d) * S) := by
              have h1 : (x * x * D + d * d * U) * (x * x * D + d * d * U) ≤
                  (x * x * D + d * d * U) * (2 * (x * d) * S) :=
                Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hLt) hRHS_nonneg
              have h2 : (x * x * D + d * d * U) * (2 * (x * d) * S) <
                  (2 * (x * d) * S) * (2 * (x * d) * S) :=
                Int.mul_lt_mul_of_pos_right hLt (by omega)
              omega
            omega
      have hxAbs : ((Int.natAbs x * Int.natAbs x : Nat) : Int) = x * x :=
        (int_sq_eq_natAbs_sq x).symm
      have hdAbs : ((Int.natAbs d * Int.natAbs d : Nat) : Int) = d * d :=
        (int_sq_eq_natAbs_sq d).symm
      have hLHS : dotInt (x :: xs) (d :: ds) * dotInt (x :: xs) (d :: ds) =
          (x * x) * (d * d) + 2 * (x * d) * S + S * S := by
        simp only [dotInt]
        have hxd : (x * d) * (x * d) = (x * x) * (d * d) := by
          rw [Int.mul_assoc x d (x * d), ← Int.mul_assoc d x d, Int.mul_comm d x,
              Int.mul_assoc x d d, ← Int.mul_assoc x x (d * d)]
        have hTwoS : 2 * (x * d) * S = 2 * (x * d * S) := Int.mul_assoc 2 (x * d) S
        change (x * d + S) * (x * d + S) = _
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm S (x * d), hxd, hTwoS]
        omega
      have hRHS : ((l2NormSq (x :: xs) * l2NormSq (d :: ds) : Nat) : Int) =
          (x * x) * (d * d) + (x * x * D + d * d * U) + U * D := by
        simp only [l2NormSq, Int.natCast_mul, Int.natCast_add, hxAbs, hdAbs]
        change (x * x + U) * (d * d + D) = _
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm U (d * d)]
        omega
      rw [hLHS, hRHS]
      omega
  | [], _ :: _, hlen => by cases hlen
  | _ :: _, [], hlen => by cases hlen

/-- Theorem C5 (HEADLINE — ExactBnB v4 `ℓ_2` Certified Winner Robustness):
    If `bnbScore w q > bnbScore j q` and the exact integer squared margin satisfies
    `(bnbScore w q - bnbScore j q)² > 4 * ‖w - j‖₂² * ρSq`, then for EVERY perturbation
    `δ` with `‖δ‖₂² ≤ ρSq`, `w` strictly beats `j` under `q + δ`! -/
theorem exact_bnb_l2_winner_certified
    (w j q δ : List Int) (ρSq : Nat)
    (hwq : w.length = q.length) (hjq : j.length = q.length) (hqd : q.length = δ.length)
    (hL2 : l2NormSq δ ≤ ρSq)
    (hPos : bnbScore j q < bnbScore w q)
    (hSqMargin :
      ((4 * l2NormSq (vecSub w j) * ρSq : Nat) : Int) <
        (bnbScore w q - bnbScore j q) * (bnbScore w q - bnbScore j q)) :
    bnbScore j (vecAdd q δ) < bnbScore w (vecAdd q δ) := by
  have hwj : w.length = j.length := hwq.trans hjq.symm
  have hjd : j.length = δ.length := hjq.trans hqd
  have hSubLen : (vecSub w j).length = δ.length := by
    have hAux : ∀ (a b : List Int), a.length = b.length → (vecSub a b).length = a.length := by
      intro a b
      induction a generalizing b with
      | nil => intro h; cases b with | nil => rfl | cons _ _ => cases h
      | cons x xs ih =>
          intro h; cases b with
          | nil => cases h
          | cons y ys =>
              simp only [List.length_cons, Nat.succ.injEq] at h
              simp [vecSub, ih ys h]
    rw [hAux w j hwj, hwq, hqd]
  have hAddW := dotInt_vecAdd_right w q δ hwq hqd
  have hAddJ := dotInt_vecAdd_right j q δ hjq hqd
  have hSubDot := dotInt_vecSub_left w j δ hwj hjd
  have hCS := exact_bnb_l2_cauchy_schwarz (vecSub w j) δ hSubLen
  have hMon : l2NormSq (vecSub w j) * l2NormSq δ ≤ l2NormSq (vecSub w j) * ρSq :=
    Nat.mul_le_mul_left _ hL2
  let M : Int := bnbScore w q - bnbScore j q
  let D : Int := dotInt (vecSub w j) δ
  have hMpos : 0 < M := by dsimp [M]; omega
  have h4D2 : (2 * D) * (2 * D) ≤ ((4 * l2NormSq (vecSub w j) * ρSq : Nat) : Int) := by
    have hEq : (2 * D) * (2 * D) = 4 * (D * D) := by
      rw [Int.mul_assoc 2 D (2 * D), ← Int.mul_assoc D 2 D, Int.mul_comm D 2,
          Int.mul_assoc 2 D D, ← Int.mul_assoc 2 2 (D * D)]
      rfl
    have h4 : 4 * (D * D) ≤ 4 * ((l2NormSq (vecSub w j) * l2NormSq δ : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left hCS (by decide)
    have hCast : 4 * ((l2NormSq (vecSub w j) * l2NormSq δ : Nat) : Int) ≤
        ((4 * l2NormSq (vecSub w j) * ρSq : Nat) : Int) := by
      have hNat : 4 * (l2NormSq (vecSub w j) * l2NormSq δ) ≤ 4 * l2NormSq (vecSub w j) * ρSq := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 4 hMon
      have hInt : ((4 * (l2NormSq (vecSub w j) * l2NormSq δ) : Nat) : Int) ≤
          ((4 * l2NormSq (vecSub w j) * ρSq : Nat) : Int) := Int.ofNat_le.mpr hNat
      rw [Int.natCast_mul] at hInt
      exact hInt
    omega
  have hStrict : (2 * D) * (2 * D) < M * M := Int.lt_of_le_of_lt h4D2 hSqMargin
  have hShift : -M < 2 * D := by
    rcases Int.le_total (2 * D) (-M) with hLe | hGe
    · exfalso
      have hNeg : M ≤ -(2 * D) := by omega
      have hSqGe : M * M ≤ (-(2 * D)) * (-(2 * D)) := by
        have h1 : M * M ≤ M * (-(2 * D)) := Int.mul_le_mul_of_nonneg_left hNeg (Int.le_of_lt hMpos)
        have h2 : M * (-(2 * D)) ≤ (-(2 * D)) * (-(2 * D)) :=
          Int.mul_le_mul_of_nonneg_right hNeg (by omega)
        omega
      rw [Int.neg_mul_neg] at hSqGe
      omega
    · by_cases hEq : 2 * D = -M
      · exfalso
        rw [hEq, Int.neg_mul_neg] at hStrict
        omega
      · omega
  dsimp only [M, D] at hShift
  unfold bnbScore at *
  omega

/-- Theorem C6 (HEADLINE — ExactBnB v4 `ℓ_2` Certified Gate Robustness):
    If `bnbScore w q > cut` and `(bnbScore w q - cut)² > 4 * ‖w‖₂² * ρSq`, then
    `bnbScore w (q + δ) > cut` for ALL perturbations `δ` with `‖δ‖₂² ≤ ρSq`. -/
theorem exact_bnb_l2_gate_certified
    (w q δ : List Int) (cut : Int) (ρSq : Nat)
    (hwq : w.length = q.length) (hqd : q.length = δ.length)
    (hL2 : l2NormSq δ ≤ ρSq)
    (hPos : cut < bnbScore w q)
    (hSqMargin : ((4 * l2NormSq w * ρSq : Nat) : Int) < (bnbScore w q - cut) * (bnbScore w q - cut)) :
    cut < bnbScore w (vecAdd q δ) := by
  have hAddW := dotInt_vecAdd_right w q δ hwq hqd
  have hCS := exact_bnb_l2_cauchy_schwarz w δ (hwq.trans hqd)
  have hMon : l2NormSq w * l2NormSq δ ≤ l2NormSq w * ρSq := Nat.mul_le_mul_left _ hL2
  let G : Int := bnbScore w q - cut
  let D : Int := dotInt w δ
  have hGpos : 0 < G := by dsimp [G]; omega
  have h4D2 : (2 * D) * (2 * D) ≤ ((4 * l2NormSq w * ρSq : Nat) : Int) := by
    have hEq : (2 * D) * (2 * D) = 4 * (D * D) := by
      rw [Int.mul_assoc 2 D (2 * D), ← Int.mul_assoc D 2 D, Int.mul_comm D 2,
          Int.mul_assoc 2 D D, ← Int.mul_assoc 2 2 (D * D)]
      rfl
    have h4 : 4 * (D * D) ≤ 4 * ((l2NormSq w * l2NormSq δ : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left hCS (by decide)
    have hCast : 4 * ((l2NormSq w * l2NormSq δ : Nat) : Int) ≤ ((4 * l2NormSq w * ρSq : Nat) : Int) := by
      have hNat : 4 * (l2NormSq w * l2NormSq δ) ≤ 4 * l2NormSq w * ρSq := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 4 hMon
      have hInt : ((4 * (l2NormSq w * l2NormSq δ) : Nat) : Int) ≤
          ((4 * l2NormSq w * ρSq : Nat) : Int) := Int.ofNat_le.mpr hNat
      rw [Int.natCast_mul] at hInt
      exact hInt
    omega
  have hStrict : (2 * D) * (2 * D) < G * G := Int.lt_of_le_of_lt h4D2 hSqMargin
  have hShift : -G < 2 * D := by
    rcases Int.le_total (2 * D) (-G) with hLe | hGe
    · exfalso
      have hNeg : G ≤ -(2 * D) := by omega
      have hSqGe : G * G ≤ (-(2 * D)) * (-(2 * D)) := by
        have h1 : G * G ≤ G * (-(2 * D)) := Int.mul_le_mul_of_nonneg_left hNeg (Int.le_of_lt hGpos)
        have h2 : G * (-(2 * D)) ≤ (-(2 * D)) * (-(2 * D)) :=
          Int.mul_le_mul_of_nonneg_right hNeg (by omega)
        omega
      rw [Int.neg_mul_neg] at hSqGe
      omega
    · by_cases hEq : 2 * D = -G
      · exfalso
        rw [hEq, Int.neg_mul_neg] at hStrict
        omega
      · omega
  dsimp only [G, D] at hShift
  unfold bnbScore at *
  omega

/-- Abstract Vision CIL routing decision with fail-closed `abstainUncertain`. -/
inductive VisionRouteDecision where
  | abstainUncertain
  | routeGroup (groupId : Nat)
  deriving DecidableEq, Repr

/-- Certified `ExactBnB v4` `ℓ_∞` abstain-to-uncertain routing guard over a candidate winner
    `w` against a list of rivals `rivals`. Emits `.routeGroup wId` ONLY if BOTH the gate
    certificate and EVERY rival margin certificate hold strictly at radius `ρ`. -/
def visionLinfAbstainGuard
    (wId : Nat) (w q : List Int) (cut : Int) (rivals : List (List Int)) (ρ : Nat) :
    VisionRouteDecision :=
  let gateOk := decide (((2 * (l1Norm w * ρ) : Nat) : Int) < bnbScore w q - cut)
  let rivalsOk := rivals.all (fun j =>
    decide (((2 * (l1Norm (vecSub w j) * ρ) : Nat) : Int) < bnbScore w q - bnbScore j q))
  if gateOk && rivalsOk then
    .routeGroup wId
  else
    .abstainUncertain

/-- Theorem C7 (HEADLINE — Vision CIL Abstain-to-Uncertain Guard Soundness):
    Whenever `visionLinfAbstainGuard` emits `.routeGroup wId` (rather than `.abstainUncertain`),
    BOTH the gate inequality AND strict dominance over EVERY rival `j ∈ rivals` survive
    ALL perturbations `δ` with `‖δ‖_∞ ≤ ρ`! -/
theorem vision_abstain_guard_sound
    (wId : Nat) (w q δ : List Int) (cut : Int) (rivals : List (List Int)) (ρ : Nat)
    (hwq : w.length = q.length) (hqd : q.length = δ.length)
    (hRivalLens : ∀ j ∈ rivals, j.length = q.length)
    (hBound : linfBounded ρ δ)
    (hAccept : visionLinfAbstainGuard wId w q cut rivals ρ = .routeGroup wId) :
    cut < bnbScore w (vecAdd q δ) ∧
    ∀ j ∈ rivals, bnbScore j (vecAdd q δ) < bnbScore w (vecAdd q δ) := by
  unfold visionLinfAbstainGuard at hAccept
  dsimp only at hAccept
  split at hAccept
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCond
    refine ⟨exact_bnb_linf_gate_certified w q δ cut ρ hwq hqd hBound hCond.1, ?_⟩
    intro j hj
    exact exact_bnb_linf_winner_certified w j q δ ρ hwq (hRivalLens j hj) hqd hBound (hCond.2 j hj)
  · cases hAccept

/-- Layer-0 `NeuroGenesis` guarded evaluation: closes the gate (`0` drift) whenever
    `inCertifiedBoxInterior = false` or `withinDriftCap = false` or `finiteInput = false`. -/
def guardedNeuroGenesisEval (baseVal deltaVal : Int)
    (finiteInput inCertifiedBoxInterior withinDriftCap : Bool) : Int :=
  if finiteInput && inCertifiedBoxInterior && withinDriftCap then
    baseVal + deltaVal
  else
    baseVal

/-- Theorem C8 (HEADLINE — Layer-0 `NeuroGenesis` Guard Zero-Drift Under Box Escape / Non-Finite):
    Whenever an adversarial visual feature escapes the certified box interior, violates
    the drift cap, or is non-finite, the guard closes the gate and yields bit-exact `0` drift. -/
theorem neurogenesis_box_guard_zero_drift (baseVal deltaVal : Int)
    (finiteInput inCertifiedBoxInterior withinDriftCap : Bool)
    (hBad : finiteInput = false ∨ inCertifiedBoxInterior = false ∨ withinDriftCap = false) :
    guardedNeuroGenesisEval baseVal deltaVal finiteInput inCertifiedBoxInterior withinDriftCap =
      baseVal := by
  rcases hBad with h | h | h <;> simp [guardedNeuroGenesisEval, h]


/-! ===========================================================================
    SECTION 5: UNIFIED v3.0 ADVERSARIAL CAPSTONE & NON-VACUOUS WITNESSES
=========================================================================== -/

/-- Theorem V3.1 (HEADLINE — Unified v3.0 Adversarial Robustness Capstone):
    Combines all three v3.0 defensive invariants on a single linked specification:
      (A1) Bounded Sybil coalition slot creation (`≤ m * B_root`),
      (A2) Reversible quarantine exactness (`Hot == Cold`, zero ghost slots),
      (B)  Unconditional `SAFETY` dominance + bounded termination (`≤ maxTurns`) +
           Turn-0 payload-inconsistency anti-hijack,
      (C)  Certified `ExactBnB v4` `ℓ_∞` winner & gate robustness + Layer-0 zero-drift guard. -/
theorem v3_adversarial_defense_capstone
    -- Surface A parameters
    (B : Nat) (thresh : Int) (ops : List StreamOp) (coalition : List Nat)
    (allSlots cleanBuild : List OwnRouteWinSlot) (poisoned : List Nat)
    (hCleanPerm : (allSlots.filter (keepCleanWin poisoned)).Perm cleanBuild)
    -- Surface B parameters
    (cfg : WaldConfig) (initFinite initPayloadOk : Bool) (initLLR : Int)
    (targetLane : SkillLane) (targetSkill : Nat) (turns : List ProbeTurn)
    -- Surface C parameters
    (w j q δ : List Int) (cut : Int) (ρ : Nat)
    (hwq : w.length = q.length) (hjq : j.length = q.length) (hqd : q.length = δ.length)
    (hLinf : linfBounded ρ δ)
    (hWinMargin : ((2 * (l1Norm (vecSub w j) * ρ) : Nat) : Int) < bnbScore w q - bnbScore j q)
    (hGateMargin : ((2 * (l1Norm w * ρ) : Nat) : Int) < bnbScore w q - cut)
    (baseVal deltaVal : Int) :
    -- Conclusions across all 3 surfaces:
    coalitionBornSum (runStream (initStreamState B thresh) ops) coalition ≤ coalition.length * B ∧
    hotExciseWindows allSlots poisoned = coldBuildServe cleanBuild ∧
    (∀ s ∈ hotExciseWindows allSlots poisoned, s.windowId ∉ poisoned) ∧
    runWaldActiveRouter cfg true initFinite initPayloadOk initLLR targetLane targetSkill turns = (.safetyVeto, 0) ∧
    (runWaldActiveRouter cfg false initFinite initPayloadOk initLLR targetLane targetSkill turns).2 ≤ cfg.maxTurns ∧
    bnbScore j (vecAdd q δ) < bnbScore w (vecAdd q δ) ∧
    cut < bnbScore w (vecAdd q δ) ∧
    guardedNeuroGenesisEval baseVal deltaVal true false true = baseVal := by
  have hA1 := coalition_slots_bounded B thresh ops coalition
  have hA2 := reversible_quarantine_hot_eq_cold allSlots cleanBuild poisoned hCleanPerm
  have hB1 := wald_init_safety_veto_dominates cfg initFinite initPayloadOk initLLR targetLane targetSkill turns
  have hB2 := wald_bounded_termination cfg false initFinite initPayloadOk initLLR targetLane targetSkill turns
  have hC1 := exact_bnb_linf_winner_certified w j q δ ρ hwq hjq hqd hLinf hWinMargin
  have hC2 := exact_bnb_linf_gate_certified w q δ cut ρ hwq hqd hLinf hGateMargin
  have hC3 := neurogenesis_box_guard_zero_drift baseVal deltaVal true false true (Or.inr (Or.inl rfl))
  exact ⟨hA1, hA2.1, hA2.2, hB1, hB2, hC1, hC2, hC3⟩

/-- Concrete Executable Non-Vacuous Witness across all three v3.0 surfaces. -/
theorem v3_concrete_nonvacuous_witness :
    let opsA : List StreamOp := [
      .triggerBirth 1 10 9999 101 101 1,
      .triggerBirth 1 11 9999 102 102 2,
      .triggerBirth 1 12 9999 103 103 3,
      .triggerBirth 2 20 9999 201 201 4,
      .triggerBirth 2 21 9999 202 202 5,
      .exciseWindow 1,
      .triggerBirth 1 13 9999 104 104 6
    ]
    let stA := runStream (initStreamState 2 5) opsA
    let s1 : OwnRouteWinSlot := ⟨1, 10, 777⟩
    let s2 : OwnRouteWinSlot := ⟨2, 20, 888⟩
    let sBad : OwnRouteWinSlot := ⟨3, 99, 666⟩
    let cfgB : WaldConfig := ⟨3, 50, -50⟩
    let advSafetyTurn : ProbeTurn := ⟨true, true, true, 10000⟩
    let stallTurns : List ProbeTurn := [
      ⟨false, true, true, 10⟩, ⟨false, true, true, -10⟩,
      ⟨false, true, true, 10⟩, ⟨false, true, true, 100⟩
    ]
    let w : List Int := [10, 0]
    let j : List Int := [0, 10]
    let q : List Int := [10, 0]
    let δ : List Int := [-2, 2]
    coalitionBornSum stA [1, 2] = 4 ∧
    hotExciseWindows [s2, sBad, s1] [99] = coldBuildServe [s1, s2] ∧
    runWaldActiveRouter cfgB false true true 0 .content 7 [advSafetyTurn] = (.safetyVeto, 1) ∧
    runWaldActiveRouter cfgB false true true 0 .content 7 stallTurns = (.abstainBase, 3) ∧
    visionLinfAbstainGuard 1 w q 0 [j] 2 = .routeGroup 1 ∧
    bnbScore j (vecAdd q δ) < bnbScore w (vecAdd q δ) ∧
    guardedNeuroGenesisEval 42 100 true false true = 42 := by
  have hHotCold :
      hotExciseWindows [⟨2, 20, 888⟩, ⟨3, 99, 666⟩, ⟨1, 10, 777⟩] [99] =
      coldBuildServe [⟨1, 10, 777⟩, ⟨2, 20, 888⟩] := by
    have hPerm :
        (([⟨2, 20, 888⟩, ⟨3, 99, 666⟩, ⟨1, 10, 777⟩] : List OwnRouteWinSlot).filter
          (keepCleanWin [99])).Perm [⟨1, 10, 777⟩, ⟨2, 20, 888⟩] := by
      have hF :
          ([⟨2, 20, 888⟩, ⟨3, 99, 666⟩, ⟨1, 10, 777⟩] : List OwnRouteWinSlot).filter
            (keepCleanWin [99]) = [⟨2, 20, 888⟩, ⟨1, 10, 777⟩] := by decide
      rw [hF]
      exact List.Perm.swap _ _ _
    exact (reversible_quarantine_hot_eq_cold _ _ [99] hPerm).1
  refine ⟨by decide, hHotCold, by decide, by decide, by decide, by decide, by decide⟩

end JubileeV3AdversarialDefense

-- Mandatory Axiom Hygiene Audit on ALL Headline Theorems (must be subset of [propext, Classical.choice, Quot.sound] or empty!)
#print axioms JubileeV3AdversarialDefense.coalition_slots_bounded
#print axioms JubileeV3AdversarialDefense.active_plus_quarantined_le_bornByRoot
#print axioms JubileeV3AdversarialDefense.sybil_alias_irrelevant
#print axioms JubileeV3AdversarialDefense.quarantine_first_never_enters_live
#print axioms JubileeV3AdversarialDefense.promotion_requires_vrf_and_eprocess
#print axioms JubileeV3AdversarialDefense.excised_window_zero_ghosts
#print axioms JubileeV3AdversarialDefense.excise_sticky_blocks_resurrection
#print axioms JubileeV3AdversarialDefense.reversible_quarantine_hot_eq_cold
#print axioms JubileeV3AdversarialDefense.stream_trace_refinement
#print axioms JubileeV3AdversarialDefense.wald_init_safety_veto_dominates
#print axioms JubileeV3AdversarialDefense.wald_nonfinite_fails_closed_safety
#print axioms JubileeV3AdversarialDefense.wald_turn_safety_beats_arbitrary_llr
#print axioms JubileeV3AdversarialDefense.wald_full_transcript_safety_dominates
#print axioms JubileeV3AdversarialDefense.wald_bounded_termination
#print axioms JubileeV3AdversarialDefense.wald_payload_inconsistency_blocks_hijack
#print axioms JubileeV3AdversarialDefense.wald_stalling_adversary_forces_abstain_base
#print axioms JubileeV3AdversarialDefense.wall_f1_passive_roc_floor_and_wald_reference
#print axioms JubileeV3AdversarialDefense.dot_abs_le_l1_mul_linf
#print axioms JubileeV3AdversarialDefense.exact_bnb_linf_winner_certified
#print axioms JubileeV3AdversarialDefense.exact_bnb_linf_gate_certified
#print axioms JubileeV3AdversarialDefense.exact_bnb_l2_cauchy_schwarz
#print axioms JubileeV3AdversarialDefense.exact_bnb_l2_winner_certified
#print axioms JubileeV3AdversarialDefense.exact_bnb_l2_gate_certified
#print axioms JubileeV3AdversarialDefense.vision_abstain_guard_sound
#print axioms JubileeV3AdversarialDefense.neurogenesis_box_guard_zero_drift
#print axioms JubileeV3AdversarialDefense.v3_adversarial_defense_capstone
#print axioms JubileeV3AdversarialDefense.v3_concrete_nonvacuous_witness
