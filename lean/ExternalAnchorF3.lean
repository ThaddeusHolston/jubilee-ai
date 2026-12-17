/-
  ExternalAnchorF3.lean — Wall F3 Formal Impossibility & External Monotonic Witness Unlock
  Jubilee AI v3.0 (Lean 4.36.0, pure `Init`, zero Mathlib, zero `sorry`, zero custom `axiom`,
  zero `native_decide`, zero `implemented_by`, compiled with `-DwarningAsError=true`).

  Scope, Competitor Classes, Observation Alphabets, and Assumption Boundaries:
    1. Wall F3 Local-Only Impossibility (`wall_f3_local_only_whole_disk_rollback_impossibility`):
       - Competitor class: ALL deterministic verifiers `V : LocalDiskSnapshot -> AnchorVerdict`
         whose observation alphabet is restricted strictly to the four local disk files
         `(state.bin, wal.log, events.wal, epoch.hwm)` with zero external monotonic state.
       - Result: If a valid earlier snapshot `diskOld` was accepted at epoch `e1`, then after
         advancing to `e2 > e1`, an adversary who rolls back all four local files together to
         `diskOld` produces an observationally identical input to `V`, so `V` MUST still output
         `.accept` and CANNOT return `.rejectRollback`.
       - Concrete witness (`wall_f3_concrete_rollback_collision_witness`): Epoch 1 has a live
         GDPR-revocable skill; Epoch 2 excises it; whole-disk rollback restores Epoch 1 bytes
         verbatim and silently resurrects the excised skill under every local-only verifier.

    2. External Monotonic Transparency Witness (`ExternalWitnessCheckpoint`, `TransparencyLog`):
       - Observation alphabet extended with an independently signed, append-only monotonic
         external witness `(storeKey, extEpoch, extTipDigest, logIndex, prevLogHash, entryHash, sigValid)`
         maintained in a failure/rollback domain independent of local host storage (e.g., hardware
         TPM 2.0 NV monotonic counter or external transparency log with RFC 8032 Ed25519 receipt).
       - Soundness & Strict Rollback Detection (`verifyWithExternalWitness`):
         * Whenever `local.localEpoch < w.extEpoch`, unconditionally outputs `.rejectRollback`.
         * Whenever `local.localEpoch = w.extEpoch` and `local.localTip != w.extTipDigest`,
           unconditionally outputs `.rejectRollback` (catches equal-epoch fork/equivocation).
         * Missing witness, forged witness signature (`sigValid = false`), or wrong `storeKey`
           unconditionally outputs `.rejectInvalidWitness`.
         * Local epoch ahead of external witness (`local.localEpoch > w.extEpoch`) unconditionally
           outputs `.rejectUnanchoredLocal` (prepared-but-uncommitted local WAL cannot advance truth).
         * Exact biconditional (`external_witness_accept_iff`): `.accept` holds iff witness is
           valid for `expectedStoreKey`, local integrity holds, and `(localEpoch, localTip) = (extEpoch, extTipDigest)`.

    3. Assumption Boundary (Necessity of External Monotonicity):
       - `external_witness_compromised_rollback_boundary`: If the external witness itself is NOT
         monotonic and can be rolled back together with local disk to `(diskOld, wOld)`, then
         `verifyWithExternalWitness` returns `.accept` on the rolled-back pair. Independent fault
         domain + append-only monotonicity of the external witness is strictly necessary!
-/

import Init

set_option autoImplicit false

namespace JubileeV3ExternalAnchorF3

/-! ## Part I: Local-Only Disk Model & Wall F3 Impossibility -/

/-- Abstract cryptographic digest represented as a canonical `Nat` identifier. -/
abbrev Digest := Nat

/-- Local framed `state.bin` image on host disk. -/
structure LocalStateBin where
  epoch        : Nat
  tipDigest    : Digest
  payloadTag   : Nat
  macValid     : Bool
  deriving DecidableEq, Repr

/-- Local framed `wal.log` commit record on host disk. -/
structure LocalWalLog where
  txId         : Nat
  epoch        : Nat
  tipDigest    : Digest
  frameValid   : Bool
  deriving DecidableEq, Repr

/-- Local `events.wal` incremental delta stream summary on host disk. -/
structure LocalEventsWal where
  deltaCount   : Nat
  lastEpoch    : Nat
  lastTip      : Digest
  chainValid   : Bool
  deriving DecidableEq, Repr

/-- Local authenticated `epoch.hwm` high-water mark stored on the same host disk. -/
structure LocalEpochHwm where
  snapEpoch    : Nat
  commitEpoch  : Nat
  tipDigest    : Digest
  macValid     : Bool
  deriving DecidableEq, Repr

/-- Complete four-file local filesystem image (`state.bin`, `wal.log`, `events.wal`, `epoch.hwm`). -/
structure LocalDiskSnapshot where
  storeKey     : Nat
  stateBin     : Option LocalStateBin
  walLog       : Option LocalWalLog
  eventsWal    : Option LocalEventsWal
  epochHwm     : Option LocalEpochHwm
  deriving DecidableEq, Repr

/-- Fail-closed verification verdict alphabet for local and external anti-rollback verifiers. -/
inductive AnchorVerdict where
  | accept
  | rejectRollback
  | rejectInvalidWitness
  | rejectUnanchoredLocal
  | rejectCorruptLocal
  deriving DecidableEq, Repr

/-- Whole-disk storage snapshot rollback operator: replaces all four local host disk files
    simultaneously with a previously captured byte-identical snapshot `oldSnap`. -/
def wholeDiskRollback (_currentSnap oldSnap : LocalDiskSnapshot) : LocalDiskSnapshot :=
  oldSnap

/-- Competitor class: ANY deterministic local-only verifier whose sole input is `LocalDiskSnapshot`. -/
abbrev LocalOnlyVerifier := LocalDiskSnapshot → AnchorVerdict

/-- Wall F3 Impossibility Theorem (Whole-Disk Snapshot Rollback):
    For ANY deterministic local-only verifier `V`, if a valid committed snapshot `diskOld`
    at epoch `e1` was accepted (`V diskOld = .accept`), then after advancing to any later
    snapshot `diskNew` at epoch `e2 > e1`, rolling back all four local files together to `diskOld`
    forces `V (wholeDiskRollback diskNew diskOld) = .accept` (and strictly `≠ .rejectRollback`). -/
theorem wall_f3_local_only_whole_disk_rollback_impossibility
    (V : LocalOnlyVerifier)
    (diskOld diskNew : LocalDiskSnapshot)
    (hAccOld : V diskOld = .accept) :
    V (wholeDiskRollback diskNew diskOld) = .accept ∧
    V (wholeDiskRollback diskNew diskOld) ≠ .rejectRollback := by
  unfold wholeDiskRollback
  refine ⟨hAccOld, ?_⟩
  rw [hAccOld]
  intro hContra
  cases hContra

/-- Local-only cryptographic checker verifying all four local files agree with `epoch.hwm`. -/
def localOnlyCheck (expectedStoreKey : Nat) (d : LocalDiskSnapshot) : AnchorVerdict :=
  if d.storeKey != expectedStoreKey then
    .rejectCorruptLocal
  else
    match d.stateBin, d.epochHwm with
    | some sb, some hwm =>
        if sb.macValid && hwm.macValid &&
           decide (sb.epoch = hwm.commitEpoch) &&
           decide (sb.tipDigest = hwm.tipDigest) &&
           decide (hwm.snapEpoch ≤ hwm.commitEpoch)
        then .accept
        else .rejectCorruptLocal
    | _, _ => .rejectCorruptLocal

/-- Concrete Wall F3 Two-Epoch Collision Witness:
    - `diskE1`: Epoch 1, skill `42` is LIVE (`payloadTag = 42`, tip `1001`), all local MACs valid.
    - `diskE2`: Epoch 2, skill `42` is EXCISED (`payloadTag = 0`, tip `2002`), all local MACs valid.
    - Rolling back all 4 local files from `diskE2` to `diskE1` is accepted by `localOnlyCheck`
      AND by EVERY local-only verifier that accepted `diskE1`, silently resurrecting skill `42`! -/
def wallF3DiskE1 : LocalDiskSnapshot :=
  { storeKey  := 7
    stateBin  := some ⟨1, 1001, 42, true⟩
    walLog    := none
    eventsWal := some ⟨1, 1, 1001, true⟩
    epochHwm  := some ⟨1, 1, 1001, true⟩ }

def wallF3DiskE2 : LocalDiskSnapshot :=
  { storeKey  := 7
    stateBin  := some ⟨2, 2002, 0, true⟩
    walLog    := none
    eventsWal := some ⟨2, 2, 2002, true⟩
    epochHwm  := some ⟨2, 2, 2002, true⟩ }

theorem wall_f3_concrete_rollback_collision_witness :
    wallF3DiskE1 ≠ wallF3DiskE2 ∧
    localOnlyCheck 7 wallF3DiskE1 = .accept ∧
    localOnlyCheck 7 wallF3DiskE2 = .accept ∧
    localOnlyCheck 7 (wholeDiskRollback wallF3DiskE2 wallF3DiskE1) = .accept ∧
    (∀ V : LocalOnlyVerifier, V wallF3DiskE1 = .accept →
      V (wholeDiskRollback wallF3DiskE2 wallF3DiskE1) = .accept) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro V hAcc
  exact (wall_f3_local_only_whole_disk_rollback_impossibility V wallF3DiskE1 wallF3DiskE2 hAcc).1

/-! ## Part II: External Monotonic Transparency Witness Contract (Wall F3 Unlock) -/

/-- Independently signed external checkpoint emitted by an append-only transparency log
    or hardware TPM 2.0 monotonic NV counter outside the host's local storage domain. -/
structure ExternalWitnessCheckpoint where
  storeKey     : Nat
  logIndex     : Nat
  extEpoch     : Nat
  extTipDigest : Digest
  prevLogHash  : Digest
  entryHash    : Digest
  sigValid     : Bool
  deriving DecidableEq, Repr

/-- Local state claim extracted from host disk (`state.bin` + replayed `events.wal` + `epoch.hwm`). -/
structure LocalStateClaim where
  storeKey         : Nat
  localEpoch       : Nat
  localTip         : Digest
  localIntegrityOk : Bool
  deriving DecidableEq, Repr

/-- Extract a `LocalStateClaim` deterministically from a `LocalDiskSnapshot`. -/
def extractLocalClaim (expectedStoreKey : Nat) (d : LocalDiskSnapshot) : LocalStateClaim :=
  match d.stateBin, d.epochHwm with
  | some sb, some hwm =>
      let intact :=
        (d.storeKey == expectedStoreKey) &&
        sb.macValid && hwm.macValid &&
        decide (sb.epoch = hwm.commitEpoch) &&
        decide (sb.tipDigest = hwm.tipDigest) &&
        decide (hwm.snapEpoch ≤ hwm.commitEpoch)
      { storeKey := d.storeKey
        localEpoch := sb.epoch
        localTip := sb.tipDigest
        localIntegrityOk := intact }
  | _, _ =>
      { storeKey := d.storeKey
        localEpoch := 0
        localTip := 0
        localIntegrityOk := false }

/-- Fail-closed external-witness verifier (`Wall F3` unlock):
    1. Reject missing witness, invalid Ed25519 signature, or cross-store replay (`.rejectInvalidWitness`).
    2. Unconditionally detect rollback whenever `localEpoch < extEpoch` OR
       (`localEpoch = extEpoch ∧ localTip ≠ extTipDigest`) -> `.rejectRollback`!
    3. Reject corrupt local disk files (`.rejectCorruptLocal`).
    4. Reject unanchored local advance `localEpoch > extEpoch` (`.rejectUnanchoredLocal`).
    5. Accept ONLY when witness is valid, local files are intact, and `(localEpoch, localTip) = (extEpoch, extTipDigest)`. -/
def verifyWithExternalWitness
    (expectedStoreKey : Nat)
    (claim : LocalStateClaim)
    (witness : Option ExternalWitnessCheckpoint) : AnchorVerdict :=
  match witness with
  | none => .rejectInvalidWitness
  | some w =>
      if (!w.sigValid) || (w.storeKey != expectedStoreKey) then
        .rejectInvalidWitness
      else if claim.localEpoch < w.extEpoch then
        .rejectRollback
      else if claim.localEpoch == w.extEpoch && claim.localTip != w.extTipDigest then
        .rejectRollback
      else if !claim.localIntegrityOk || (claim.storeKey != expectedStoreKey) then
        .rejectCorruptLocal
      else if claim.localEpoch > w.extEpoch then
        .rejectUnanchoredLocal
      else
        .accept

/-- Strict Rollback Detection Theorem A (Epoch Regression):
    Whenever a valid witness for `expectedStoreKey` stands at `w.extEpoch` and local disk claims
    `claim.localEpoch < w.extEpoch`, `verifyWithExternalWitness` unconditionally outputs `.rejectRollback`. -/
theorem external_witness_strict_rollback_epoch_lt
    (expectedStoreKey : Nat)
    (claim : LocalStateClaim)
    (w : ExternalWitnessCheckpoint)
    (hSig : w.sigValid = true)
    (hStore : w.storeKey = expectedStoreKey)
    (hLt : claim.localEpoch < w.extEpoch) :
    verifyWithExternalWitness expectedStoreKey claim (some w) = .rejectRollback := by
  unfold verifyWithExternalWitness
  simp [hSig, hStore, hLt]

/-- Strict Rollback Detection Theorem B (Equal-Epoch Tip Equivocation / Fork):
    Whenever a valid witness for `expectedStoreKey` stands at `(w.extEpoch, w.extTipDigest)` and
    local disk claims the same epoch `claim.localEpoch = w.extEpoch` with a conflicting tip
    `claim.localTip ≠ w.extTipDigest`, `verifyWithExternalWitness` unconditionally outputs `.rejectRollback`. -/
theorem external_witness_strict_rollback_tip_mismatch
    (expectedStoreKey : Nat)
    (claim : LocalStateClaim)
    (w : ExternalWitnessCheckpoint)
    (hSig : w.sigValid = true)
    (hStore : w.storeKey = expectedStoreKey)
    (hEq : claim.localEpoch = w.extEpoch)
    (hNeTip : claim.localTip ≠ w.extTipDigest) :
    verifyWithExternalWitness expectedStoreKey claim (some w) = .rejectRollback := by
  unfold verifyWithExternalWitness
  have hNeBool : (claim.localTip != w.extTipDigest) = true := by
    simp [bne_iff_ne, hNeTip]
  simp [hSig, hStore, hEq, hNeBool]

/-- Combined Wall F3 Strict Rollback Detection Theorem:
    Whenever `claim.localEpoch < w.extEpoch ∨ (claim.localEpoch = w.extEpoch ∧ claim.localTip ≠ w.extTipDigest)`,
    the verifier unconditionally outputs `.rejectRollback`! -/
theorem external_witness_strict_rollback_detection
    (expectedStoreKey : Nat)
    (claim : LocalStateClaim)
    (w : ExternalWitnessCheckpoint)
    (hSig : w.sigValid = true)
    (hStore : w.storeKey = expectedStoreKey)
    (hRollback : claim.localEpoch < w.extEpoch ∨
                 (claim.localEpoch = w.extEpoch ∧ claim.localTip ≠ w.extTipDigest)) :
    verifyWithExternalWitness expectedStoreKey claim (some w) = .rejectRollback := by
  rcases hRollback with hLt | ⟨hEq, hNe⟩
  · exact external_witness_strict_rollback_epoch_lt expectedStoreKey claim w hSig hStore hLt
  · exact external_witness_strict_rollback_tip_mismatch expectedStoreKey claim w hSig hStore hEq hNe

/-- Missing external witness ALWAYS fails closed (never defaults to genesis / accept). -/
theorem external_witness_missing_fails_closed
    (expectedStoreKey : Nat) (claim : LocalStateClaim) :
    verifyWithExternalWitness expectedStoreKey claim none = .rejectInvalidWitness := by
  rfl

/-- Forged external witness signature ALWAYS fails closed. -/
theorem external_witness_forged_sig_fails_closed
    (expectedStoreKey : Nat) (claim : LocalStateClaim) (w : ExternalWitnessCheckpoint)
    (hBadSig : w.sigValid = false) :
    verifyWithExternalWitness expectedStoreKey claim (some w) = .rejectInvalidWitness := by
  unfold verifyWithExternalWitness
  simp [hBadSig]

/-- Cross-store external witness replay (`w.storeKey ≠ expectedStoreKey`) ALWAYS fails closed. -/
theorem external_witness_wrong_store_fails_closed
    (expectedStoreKey : Nat) (claim : LocalStateClaim) (w : ExternalWitnessCheckpoint)
    (hWrongStore : w.storeKey ≠ expectedStoreKey) :
    verifyWithExternalWitness expectedStoreKey claim (some w) = .rejectInvalidWitness := by
  unfold verifyWithExternalWitness
  have hBne : (w.storeKey != expectedStoreKey) = true := by simp [bne_iff_ne, hWrongStore]
  simp [hBne]

/-- Unanchored local advance (`claim.localEpoch > w.extEpoch`) ALWAYS fails closed. -/
theorem external_witness_unanchored_advance_fails_closed
    (expectedStoreKey : Nat) (claim : LocalStateClaim) (w : ExternalWitnessCheckpoint)
    (hSig : w.sigValid = true)
    (hStore : w.storeKey = expectedStoreKey)
    (hLocOk : claim.localIntegrityOk = true)
    (hLocStore : claim.storeKey = expectedStoreKey)
    (hAhead : claim.localEpoch > w.extEpoch) :
    verifyWithExternalWitness expectedStoreKey claim (some w) = .rejectUnanchoredLocal := by
  unfold verifyWithExternalWitness
  have hNotLt : ¬ (claim.localEpoch < w.extEpoch) := by omega
  have hNeEq : (claim.localEpoch == w.extEpoch) = false := beq_false_of_ne (by omega)
  simp [hSig, hStore, hLocOk, hLocStore, hNotLt, hNeEq, hAhead]

/-- Exact Soundness & Completeness Biconditional (`ACCEPT ↔` all 6 witness & local obligations hold). -/
theorem external_witness_accept_iff
    (expectedStoreKey : Nat) (claim : LocalStateClaim) (w : ExternalWitnessCheckpoint) :
    verifyWithExternalWitness expectedStoreKey claim (some w) = .accept ↔
      (w.sigValid = true ∧
       w.storeKey = expectedStoreKey ∧
       claim.localIntegrityOk = true ∧
       claim.storeKey = expectedStoreKey ∧
       claim.localEpoch = w.extEpoch ∧
       claim.localTip = w.extTipDigest) := by
  constructor
  · intro hAcc
    unfold verifyWithExternalWitness at hAcc
    by_cases hW : (!w.sigValid) || (w.storeKey != expectedStoreKey)
    · simp [hW] at hAcc
    · simp only [hW, Bool.false_eq_true, ↓reduceIte] at hAcc
      have hW' : w.sigValid = true ∧ w.storeKey = expectedStoreKey := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hW
        cases hS : w.sigValid with
        | false => exact absurd hS hW.1
        | true => exact ⟨rfl, Decidable.byContradiction hW.2⟩
      by_cases hLt : claim.localEpoch < w.extEpoch
      · simp [hLt] at hAcc
      · simp only [hLt, ↓reduceIte] at hAcc
        by_cases hTipBad : (claim.localEpoch == w.extEpoch && claim.localTip != w.extTipDigest) = true
        · simp [hTipBad] at hAcc
        · simp only [hTipBad] at hAcc
          by_cases hLocBad : (!claim.localIntegrityOk || (claim.storeKey != expectedStoreKey)) = true
          · simp [hLocBad] at hAcc
          · simp only [hLocBad] at hAcc
            by_cases hGt : claim.localEpoch > w.extEpoch
            · simp [hGt] at hAcc
            · have hEpEq : claim.localEpoch = w.extEpoch := by omega
              have hTipEq : claim.localTip = w.extTipDigest := by
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, not_and] at hTipBad
                exact Decidable.byContradiction (hTipBad hEpEq)
              have hLocOk : claim.localIntegrityOk = true ∧ claim.storeKey = expectedStoreKey := by
                simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hLocBad
                cases hI : claim.localIntegrityOk with
                | false => exact absurd hI hLocBad.1
                | true => exact ⟨rfl, Decidable.byContradiction hLocBad.2⟩
              exact ⟨hW'.1, hW'.2, hLocOk.1, hLocOk.2, hEpEq, hTipEq⟩
  · rintro ⟨hSig, hWStore, hLocOk, hCStore, hEp, hTip⟩
    unfold verifyWithExternalWitness
    simp [hSig, hWStore, hLocOk, hCStore, hEp, hTip]

/-! ## Part III: Append-Only Monotonic Transparency Log & Permanence Proofs -/

/-- Append-only external transparency log storing checkpoints newest-first (`head` = latest tip). -/
abbrev TransparencyLog := List ExternalWitnessCheckpoint

/-- Latest checkpoint published to the external transparency log. -/
def latestWitness (log : TransparencyLog) : Option ExternalWitnessCheckpoint :=
  log.head?

/-- Monotonicity, signature validity, hash-chain linkage, and zero-equivocation invariant
    for an append-only external transparency log bound to `expectedStoreKey`. -/
def ValidTransparencyLog (expectedStoreKey : Nat) : TransparencyLog → Prop
  | [] => True
  | [w] =>
      w.sigValid = true ∧
      w.storeKey = expectedStoreKey ∧
      w.logIndex = 0 ∧
      w.prevLogHash = 0
  | w :: prev :: rest =>
      ValidTransparencyLog expectedStoreKey (prev :: rest) ∧
      w.sigValid = true ∧
      w.storeKey = expectedStoreKey ∧
      w.logIndex = prev.logIndex + 1 ∧
      w.prevLogHash = prev.entryHash ∧
      (prev.extEpoch < w.extEpoch ∨
        (prev.extEpoch = w.extEpoch ∧ prev.extTipDigest = w.extTipDigest))

/-- Checked monotonic publish operation onto the append-only external transparency log. -/
def publishExternalCheckpoint
    (expectedStoreKey : Nat)
    (log : TransparencyLog)
    (newEpoch : Nat)
    (newTip : Digest)
    (newEntryHash : Digest) : TransparencyLog :=
  match log with
  | [] =>
      [{ storeKey := expectedStoreKey
         logIndex := 0
         extEpoch := newEpoch
         extTipDigest := newTip
         prevLogHash := 0
         entryHash := newEntryHash
         sigValid := true }]
  | prev :: rest =>
      if prev.extEpoch < newEpoch then
        { storeKey := expectedStoreKey
          logIndex := prev.logIndex + 1
          extEpoch := newEpoch
          extTipDigest := newTip
          prevLogHash := prev.entryHash
          entryHash := newEntryHash
          sigValid := true } :: prev :: rest
      else
        prev :: rest

/-- Every `publishExternalCheckpoint` call preserves `ValidTransparencyLog`. -/
theorem publish_preserves_valid_log
    (expectedStoreKey : Nat)
    (log : TransparencyLog)
    (newEpoch : Nat) (newTip newEntryHash : Digest)
    (hValid : ValidTransparencyLog expectedStoreKey log) :
    ValidTransparencyLog expectedStoreKey
      (publishExternalCheckpoint expectedStoreKey log newEpoch newTip newEntryHash) := by
  cases log with
  | nil =>
      exact ⟨rfl, rfl, rfl, rfl⟩
  | cons prev rest =>
      unfold publishExternalCheckpoint
      by_cases hLt : prev.extEpoch < newEpoch
      · simp only [hLt, ↓reduceIte]
        exact ⟨hValid, rfl, rfl, rfl, rfl, Or.inl hLt⟩
      · simp only [hLt, ↓reduceIte]
        exact hValid

/-- Monotonicity along the log: every checkpoint in a valid transparency log has `extEpoch`
    bounded above by the latest (head) checkpoint's `extEpoch`, and if equal in epoch,
    its `extTipDigest` MUST equal the head's `extTipDigest` (zero equivocation!). -/
theorem valid_log_head_dominates_all
    (expectedStoreKey : Nat)
    (head : ExternalWitnessCheckpoint)
    (tail : TransparencyLog)
    (hValid : ValidTransparencyLog expectedStoreKey (head :: tail)) :
    head.sigValid = true ∧
    head.storeKey = expectedStoreKey ∧
    ∀ w ∈ (head :: tail),
      w.extEpoch ≤ head.extEpoch ∧
      (w.extEpoch = head.extEpoch → w.extTipDigest = head.extTipDigest) := by
  induction tail generalizing head with
  | nil =>
      obtain ⟨hSig, hStore, _, _⟩ := hValid
      refine ⟨hSig, hStore, ?_⟩
      intro w hw
      rcases List.mem_singleton.mp hw with rfl
      exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | cons prev rest ih =>
      obtain ⟨hRest, hSig, hStore, _, _, hMono⟩ := hValid
      obtain ⟨_, _, hDomPrev⟩ := ih prev hRest
      refine ⟨hSig, hStore, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hMemTail
      · exact ⟨Nat.le_refl _, fun _ => rfl⟩
      · obtain ⟨hLePrev, hEqPrev⟩ := hDomPrev w hMemTail
        rcases hMono with hStrict | ⟨hEqHead, hTipHead⟩
        · constructor
          · omega
          · intro hEq; omega
        · constructor
          · omega
          · intro hEq
            have hWPrev : w.extEpoch = prev.extEpoch := by omega
            exact (hEqPrev hWPrev).trans hTipHead

/-- Whole-Disk Rollback Permanently Caught Once External Log Advances:
    If a valid transparency log contains an earlier checkpoint `wOld` and has advanced to a
    strictly newer head `wHead` (`wOld.extEpoch < wHead.extEpoch`), then ANY local disk claim
    rolled back to `wOld.extEpoch` is unconditionally rejected with `.rejectRollback`! -/
theorem external_log_catches_whole_disk_rollback_after_advance
    (expectedStoreKey : Nat)
    (wHead : ExternalWitnessCheckpoint) (tail : TransparencyLog)
    (hValid : ValidTransparencyLog expectedStoreKey (wHead :: tail))
    (claimRolledBack : LocalStateClaim)
    (hStale : claimRolledBack.localEpoch < wHead.extEpoch) :
    verifyWithExternalWitness expectedStoreKey claimRolledBack (latestWitness (wHead :: tail)) =
      .rejectRollback := by
  obtain ⟨hSig, hStore, _⟩ := valid_log_head_dominates_all expectedStoreKey wHead tail hValid
  exact external_witness_strict_rollback_epoch_lt expectedStoreKey claimRolledBack wHead hSig hStore hStale

/-! ## Part IV: Explicit Assumption Boundary & Non-Vacuous End-to-End Witness -/

/-- Assumption Boundary Theorem (Necessity of Independent Monotonic Witness Domain):
    If the external witness itself is NOT monotonic and an attacker rolls back BOTH the local disk
    AND the external witness back to `(diskE1, witnessE1)`, then `verifyWithExternalWitness` returns
    `.accept`. Thus Wall F3 is unlocked ONLY when the external witness lives in an append-only
    monotonic failure domain that cannot be rolled back alongside local disk storage. -/
theorem external_witness_compromised_rollback_boundary :
    let w1 : ExternalWitnessCheckpoint :=
      { storeKey := 7, logIndex := 0, extEpoch := 1, extTipDigest := 1001,
        prevLogHash := 0, entryHash := 5001, sigValid := true }
    let c1 := extractLocalClaim 7 wallF3DiskE1
    verifyWithExternalWitness 7 c1 (some w1) = .accept := by
  decide

/-- Concrete Non-Vacuous Wall F3 End-to-End Witness:
    1. Start with empty transparency log for store `7`.
    2. Publish Epoch 1 (`tip = 1001`) and advance to Epoch 2 (`tip = 2002`, skill 42 excised).
    3. Prove the resulting 2-entry transparency log satisfies `ValidTransparencyLog 7`.
    4. Roll back all 4 local disk files from `wallF3DiskE2` to `wallF3DiskE1`.
    5. Prove:
       - `localOnlyCheck 7 (wholeDiskRollback wallF3DiskE2 wallF3DiskE1) = .accept` (local-only FAILS!),
       - `verifyWithExternalWitness 7 (extractLocalClaim 7 (wholeDiskRollback ...)) (latestWitness log2) = .rejectRollback` (Wall F3 UNLOCKED!),
       - Equal-epoch forked disk `(epoch = 2, tip = 9999)` also yields `.rejectRollback`,
       - Clean Epoch 2 disk `wallF3DiskE2` yields `.accept`! -/
theorem external_anchor_f3_non_vacuous_witness :
    let log1 := publishExternalCheckpoint 7 [] 1 1001 5001
    let log2 := publishExternalCheckpoint 7 log1 2 2002 5002
    let rolledDisk := wholeDiskRollback wallF3DiskE2 wallF3DiskE1
    let forkedE2 : LocalStateClaim := ⟨7, 2, 9999, true⟩
    ValidTransparencyLog 7 log2 ∧
    localOnlyCheck 7 rolledDisk = .accept ∧
    verifyWithExternalWitness 7 (extractLocalClaim 7 rolledDisk) (latestWitness log2) = .rejectRollback ∧
    verifyWithExternalWitness 7 forkedE2 (latestWitness log2) = .rejectRollback ∧
    verifyWithExternalWitness 7 (extractLocalClaim 7 wallF3DiskE2) (latestWitness log2) = .accept := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  exact publish_preserves_valid_log 7
    (publishExternalCheckpoint 7 [] 1 1001 5001) 2 2002 5002
    (publish_preserves_valid_log 7 [] 1 1001 5001 trivial)

end JubileeV3ExternalAnchorF3

#print axioms JubileeV3ExternalAnchorF3.wall_f3_local_only_whole_disk_rollback_impossibility
#print axioms JubileeV3ExternalAnchorF3.wall_f3_concrete_rollback_collision_witness
#print axioms JubileeV3ExternalAnchorF3.external_witness_strict_rollback_epoch_lt
#print axioms JubileeV3ExternalAnchorF3.external_witness_strict_rollback_tip_mismatch
#print axioms JubileeV3ExternalAnchorF3.external_witness_strict_rollback_detection
#print axioms JubileeV3ExternalAnchorF3.external_witness_accept_iff
#print axioms JubileeV3ExternalAnchorF3.publish_preserves_valid_log
#print axioms JubileeV3ExternalAnchorF3.valid_log_head_dominates_all
#print axioms JubileeV3ExternalAnchorF3.external_log_catches_whole_disk_rollback_after_advance
#print axioms JubileeV3ExternalAnchorF3.external_witness_compromised_rollback_boundary
#print axioms JubileeV3ExternalAnchorF3.external_anchor_f3_non_vacuous_witness
