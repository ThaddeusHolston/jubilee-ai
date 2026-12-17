/-
  JubileeV3Capstone.lean — Master Reachable-Trace Unification Capstone for Jubilee AI v3.0
  Lean 4.36.0 (Pure `Init`, zero Mathlib imports, zero `sorry`, zero custom `axiom`,
  zero `native_decide`, zero `implemented_by`, compiled with `-DwarningAsError=true`).

  Permanently closes `W11-A75` §2 (`F01`, `F02`, `F03`, `F05`) by lifting Jubilee's entire
  runtime semantics onto ONE coupled reachable-trace relation `V3Rep a h` over ALL SEVEN
  v3.0 runtime transitions:
    1. `enroll`            (sticky `C*` + lane + `MW-E5` 48-bit digit & `65,536`-leaf guard)
    2. `stream_event`      (full 5-field `TTTAuditTree` / `CTT1` leaf-refined update)
    3. `active_probe`      (Law 3 causal cache hit vs fresh replay miss cost accounting)
    4. `excise`            (sticky `C*` tombstone + live/cache eviction + Class-W immutability)
    5. `sleep_consolidate` (consent + single-shot nonce + veto-free Class-W graduation)
    6. `wal_commit`        (monotonic `localEpoch` + authenticated `epoch.hwm` commit tip)
    7. `anchor_publish`    (Wall F3 append-only external monotonic transparency witness)

  On EVERY reachable execution `Runs v3Next v3ColdStep v3HotInit v3ColdInit trace a h`,
  the single headline theorem `jubilee_v3_master_reachable_capstone` simultaneously proves:
    (1) Exact cold-trace behavioral equivalence (`observe a q = reference h q`),
        where `reference` folds the raw history independently without hot caches;
    (2) Sticky `C*` tombstone permanence & zero resurrection (single-step + trace-level);
    (3) `SAFETY`-lane & `CTT1` leaf-veto monotone dominance (`observe = .deny ∧ reference = .deny`);
    (4) Exact minimal causal replay bound (Law 3 `CausalNeed` / `CausalPlan` + weighted cost
        lower bound coupled directly to `a.cachedHits` + exact hit=0 / miss=+cost semantics);
    (5) Exact `294`-bit uniform wire-width contract & `MW-E5` `65,536`-leaf balanced `int64`
        wrap-freedom on `a.cachedShardSum` (Law 5);
    (6) Authenticated `epoch.hwm` + external monotonic witness anti-rollback (Wall F3 unlock:
        unconditional `.rejectRollback` for any `oldEpoch < extEpoch` or conflicting tip at `= extEpoch`);
    (7) Concrete multi-step nontrivial witness trace (`jubilee_v3_master_non_vacuous_witness`)
        exercising ALL 7 transitions, proving `V3Rep` is genuinely inhabited and non-vacuous
        on BOTH open `.serve` and vetoed `.deny` branches!
-/

import Init

set_option autoImplicit false

namespace JubileeV3Capstone

/-! ## Part I: Generic Reachable-Trace Refinement Calculus (`W11-A75` `Runs` / `refines_trace`) -/

/-- Inductive reachable execution traces coupling a concrete transition relation `next`
    to an independent cold reference history transition `coldStep`. -/
inductive Runs {A H E : Type}
    (next : A → E → A → Prop) (coldStep : H → E → H)
    (a₀ : A) (h₀ : H) : List E → A → H → Prop where
  | start : Runs next coldStep a₀ h₀ [] a₀ h₀
  | more {t a h e a'} :
      Runs next coldStep a₀ h₀ t a h →
      next a e a' →
      Runs next coldStep a₀ h₀ (t ++ [e]) a' (coldStep h e)

/-- Generic forward refinement over all reachable traces (`W11-A75` §2). -/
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

/-- Every finite event list `t` induces a concrete reachable `Runs` derivation for a deterministic step function. -/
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

/-! ## Part II: Core Sub-Algebra Definitions (CTT1, MW-E5 / 294-Bit Law 5, Law 3 Causal Replay, Wall F3 Anchor) -/

/-- Skill routing lanes with strict `safety` dominance (`Safety ≻ Content ⊕ Format`). -/
inductive Lane where
  | content
  | format
  | safety
  deriving DecidableEq, Repr

/-- Enrolled live skill record linking lane, serving weight, and `MW-E5` balanced 48-bit shard digit. -/
structure SkillRec where
  sid        : Nat
  lane       : Lane
  weight     : Int
  shardDigit : Int
  deriving DecidableEq, Repr

/-- Five-field Continual-TTT serving summary (`CTT1`). -/
structure TTTSummary where
  gramSum  : Int
  crossSum : Int
  veto     : Nat
  state    : Bool
  windowW  : Int
  deriving DecidableEq, Repr

def emptySummary : TTTSummary :=
  { gramSum := 0, crossSum := 0, veto := 0, state := false, windowW := 0 }

/-- Exact 5-field monoid composition for `TTTSummary` (closes `W11-A75-R2-F02`). -/
def mergeSummary (l r : TTTSummary) : TTTSummary :=
  { gramSum  := l.gramSum + r.gramSum
    crossSum := l.crossSum + r.crossSum
    veto     := l.veto + r.veto
    state    := xor l.state r.state
    windowW  := l.windowW + r.windowW }

/-- Hot audit tree storing chronological `CTT1` leaves with cached internal 5-field summaries. -/
inductive TTTAuditTree where
  | empty : TTTAuditTree
  | leaf  : Nat → TTTSummary → TTTAuditTree
  | node  : TTTSummary → TTTAuditTree → TTTAuditTree → TTTAuditTree
  deriving DecidableEq, Repr

def projectCTT1 : TTTAuditTree → TTTSummary
  | .empty      => emptySummary
  | .leaf _ s   => s
  | .node s _ _ => s

def leafSummary : TTTAuditTree → TTTSummary
  | .empty      => emptySummary
  | .leaf _ s   => s
  | .node _ l r => mergeSummary (leafSummary l) (leafSummary r)

def leafVeto : TTTAuditTree → Nat
  | .empty      => 0
  | .leaf _ s   => s.veto
  | .node _ l r => leafVeto l + leafVeto r

/-- Full 5-field tree well-formedness (`W11-A75-R2-F02` repair). -/
def WellFormedTTTTree : TTTAuditTree → Prop
  | .empty      => True
  | .leaf _ _   => True
  | .node s l r =>
      WellFormedTTTTree l ∧ WellFormedTTTTree r ∧
      s = mergeSummary (projectCTT1 l) (projectCTT1 r)

theorem ctt1_wellformed_summary_refines (t : TTTAuditTree) (hWF : WellFormedTTTTree t) :
    projectCTT1 t = leafSummary t := by
  induction t with
  | empty => rfl
  | leaf _ _ => rfl
  | node s l r ihl ihr =>
      obtain ⟨hL, hR, hEq⟩ := hWF
      change s = mergeSummary (leafSummary l) (leafSummary r)
      rw [← ihl hL, ← ihr hR]
      exact hEq

theorem ctt1_wellformed_veto_refines (t : TTTAuditTree) (hWF : WellFormedTTTTree t) :
    (projectCTT1 t).veto = leafVeto t := by
  induction t with
  | empty => rfl
  | leaf _ _ => rfl
  | node s l r ihl ihr =>
      obtain ⟨hL, hR, hEq⟩ := hWF
      change s.veto = leafVeto l + leafVeto r
      rw [hEq]
      change (projectCTT1 l).veto + (projectCTT1 r).veto = leafVeto l + leafVeto r
      rw [ihl hL, ihr hR]

/-- Cold independent leaf fold directly over raw chronological leaf list (zero tree caches!). -/
def foldLeaves (leaves : List TTTSummary) : TTTSummary :=
  leaves.foldl mergeSummary emptySummary

/-! ### Law 5: `MW-E5` `65,536`-Leaf Balanced `int64` Wrap-Freedom & Sharp `294`-Bit Cyclic Transport -/

def mwe5MaxLeaves : Int := 65536
def mwe5HalfRadix : Int := (2 : Int) ^ 47
def int64MinVal   : Int := -((2 : Int) ^ 63)
def int64MaxVal   : Int := ((2 : Int) ^ 63) - 1

def validMwe5Digit (d : Int) : Bool :=
  decide (-mwe5HalfRadix ≤ d) && decide (d ≤ mwe5HalfRadix - 1)

def countSafety : List SkillRec → Nat
  | []      => 0
  | r :: rs => (if r.lane == .safety then 1 else 0) + countSafety rs

def sumWeights : List SkillRec → Int
  | []      => 0
  | r :: rs => r.weight + sumWeights rs

def sumShards : List SkillRec → Int
  | []      => 0
  | r :: rs => r.shardDigit + sumShards rs

theorem mwe5_65536_leaves_wrap_free
    (k sumDigits : Int)
    (hk0 : 0 ≤ k) (hkMax : k ≤ mwe5MaxLeaves)
    (hLo : -k * mwe5HalfRadix ≤ sumDigits)
    (hHi : sumDigits ≤ k * (mwe5HalfRadix - 1)) :
    int64MinVal ≤ sumDigits ∧ sumDigits ≤ int64MaxVal := by
  unfold mwe5MaxLeaves mwe5HalfRadix int64MinVal int64MaxVal at *
  have h1 : (65536 : Int) * ((2 : Int) ^ 47) = (2 : Int) ^ 63 := by decide
  have hMin : -((2 : Int) ^ 63) ≤ -k * ((2 : Int) ^ 47) := by
    have hMul : k * ((2 : Int) ^ 47) ≤ 65536 * ((2 : Int) ^ 47) :=
      Int.mul_le_mul_of_nonneg_right hkMax (by decide)
    omega
  have hMax : k * (((2 : Int) ^ 47) - 1) ≤ ((2 : Int) ^ 63) - 1 := by
    have hMul : k * (((2 : Int) ^ 47) - 1) ≤ 65536 * (((2 : Int) ^ 47) - 1) :=
      Int.mul_le_mul_of_nonneg_right hkMax (by decide)
    omega
  omega

private theorem sumShards_bounds (xs : List SkillRec)
    (hBound : ∀ r ∈ xs, -mwe5HalfRadix ≤ r.shardDigit ∧ r.shardDigit ≤ mwe5HalfRadix - 1) :
    -(xs.length : Int) * mwe5HalfRadix ≤ sumShards xs ∧
    sumShards xs ≤ (xs.length : Int) * (mwe5HalfRadix - 1) := by
  induction xs with
  | nil => simp [sumShards]
  | cons r rest ih =>
      have hr := hBound r (List.mem_cons_self ..)
      have hrest := ih (fun x hx => hBound x (List.mem_cons_of_mem r hx))
      have hlen : ((r :: rest).length : Int) = (rest.length : Int) + 1 := by
        simp [List.length_cons]
      rw [sumShards, hlen]
      constructor
      · have h1 : -(((rest.length : Int) + 1)) * mwe5HalfRadix =
            -(rest.length : Int) * mwe5HalfRadix + (-mwe5HalfRadix) := by
          rw [Int.neg_mul, Int.add_mul, Int.one_mul, Int.neg_add, ← Int.neg_mul]
        omega
      · have h2 : ((rest.length : Int) + 1) * (mwe5HalfRadix - 1) =
            (rest.length : Int) * (mwe5HalfRadix - 1) + (mwe5HalfRadix - 1) := by
          rw [Int.add_mul, Int.one_mul]
        omega

/-- Law 5 Exact Cyclic Transport Algebra (`none` = all-negative-zero identity, `some x` = residue mod `2m+1`). -/
abbrev CyclicWord (m : Nat) := Option (Fin (2 * m + 1))

def cyclicPack (m : Nat) (x : Int) : Fin (2 * m + 1) :=
  ⟨(x % (2 * (m : Int) + 1)).toNat, by
    have h := Int.emod_lt_of_pos x (show 0 < 2 * (m : Int) + 1 by omega)
    omega⟩

theorem cyclicPack_val (m : Nat) (x : Int) :
    ((cyclicPack m x).val : Int) = x % (2 * (m : Int) + 1) :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

def cyclicMerge {m : Nat} : CyclicWord m → CyclicWord m → CyclicWord m
  | none, a => a
  | a, none => a
  | some x, some y => some (cyclicPack m ((x.val : Int) + y.val))

def cyclicUnpack {m : Nat} (x : Fin (2 * m + 1)) : Int :=
  ((x.val : Int) + m) % (2 * (m : Int) + 1) - m

def cyclicEncode (m : Nat) : Option Int → CyclicWord m := Option.map (cyclicPack m)
def cyclicDecode {m : Nat} : CyclicWord m → Option Int := Option.map cyclicUnpack

def exactOptAdd : Option Int → Option Int → Option Int
  | none, a => a
  | a, none => a
  | some x, some y => some (x + y)

theorem cyclic_merge_hom (m : Nat) (x y : Option Int) :
    cyclicMerge (cyclicEncode m x) (cyclicEncode m y) = cyclicEncode m (exactOptAdd x y) := by
  cases x with
  | none => cases y <;> rfl
  | some a =>
      cases y with
      | none => rfl
      | some b =>
          simp only [cyclicEncode, Option.map, exactOptAdd, cyclicMerge, cyclicPack_val]
          apply congrArg some
          apply Fin.ext
          change ((a % (2 * (m : Int) + 1) + b % (2 * (m : Int) + 1)) % (2 * (m : Int) + 1)).toNat =
                 ((a + b) % (2 * (m : Int) + 1)).toNat
          rw [← Int.add_emod]

theorem cyclic_merge_assoc {m : Nat} (x y z : CyclicWord m) :
    cyclicMerge (cyclicMerge x y) z = cyclicMerge x (cyclicMerge y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  simp only [cyclicMerge, cyclicPack_val]
  apply congrArg some
  apply Fin.ext
  simp only [cyclicPack, Int.emod_add_emod, Int.add_emod_emod, Int.add_assoc]

theorem cyclic_merge_comm {m : Nat} (x y : CyclicWord m) :
    cyclicMerge x y = cyclicMerge y x := by
  cases x <;> cases y <;> try rfl
  simp only [cyclicMerge, Int.add_comm]

theorem cyclic_terminal_exact {m : Nat} (x : Option Int)
    (hRange : ∀ v, x = some v → -(m : Int) ≤ v ∧ v ≤ m) :
    cyclicDecode (cyclicEncode m x) = x := by
  cases x with
  | none => rfl
  | some v =>
      obtain ⟨hLo, hHi⟩ := hRange v rfl
      simp only [cyclicDecode, cyclicEncode, Option.map, cyclicUnpack, cyclicPack_val]
      apply congrArg some
      rw [Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
      omega

/- Exact closed arithmetic certification of the `294`-bit sharp uniform wire bound for `K = 65,536`
   IEEE-754 binary32 inputs (`M = (2^24 - 1) * 2^253` lattice units; lower bound `> 2^293`,
   upper cyclic transport with signed-zero + non-finite tags `≤ 2^294`). -/
set_option exponentiation.threshold 512 in
theorem law5_294bit_sharp_bounds :
    2 ^ 293 < 72000 * ((2 ^ 24 - 1) * 2 ^ 253) ∧
    2 * 65536 * ((2 ^ 24 - 1) * 2 ^ 253) + 5 ≤ 2 ^ 294 := by
  decide

/-! ### Law 3: Exact Minimal Causal Replay Closure & Weighted Cost Lower Bound -/

/-- Least required replay vertex set `CausalNeed uses hit root` (`W11-A75` §3C / Law 3). -/
inductive CausalNeed {V : Type} (uses : V → V → Prop) (hit root : V → Prop) : V → Prop where
  | target {v} : root v → ¬ hit v → CausalNeed uses hit root v
  | parent {u v} : CausalNeed uses hit root v → uses v u → ¬ hit u → CausalNeed uses hit root u

/-- Any valid replay plan must compute every demanded non-hit root and every non-hit prerequisite. -/
def CausalPlan {V : Type} (uses : V → V → Prop) (hit root work : V → Prop) : Prop :=
  (∀ v, root v → ¬ hit v → work v) ∧
  (∀ v u, work v → uses v u → ¬ hit u → work u)

/-- Exact Law 3 Containment & Feasibility: `CausalNeed` is the unique least valid replay plan! -/
theorem law3_least_causal_plan {V : Type} (uses : V → V → Prop) (hit root : V → Prop) :
    CausalPlan uses hit root (CausalNeed uses hit root) ∧
    ∀ work, CausalPlan uses hit root work → ∀ v, CausalNeed uses hit root v → work v := by
  refine ⟨⟨fun _ => .target, fun _ _ => .parent⟩, ?_⟩
  intro work hPlan v hv
  induction hv with
  | target hr hm => exact hPlan.1 _ hr hm
  | parent _ edge hm ih => exact hPlan.2 _ _ ih edge hm

/-- Weighted operation cost across a finite list of unique vertices. -/
def listWeight (w : Nat → Nat) : List Nat → Nat
  | []      => 0
  | v :: vs => w v + listWeight w vs

/-- Weighted Replay Cost Monotonicity: any valid plan `workB` containing the minimal required set
    `needB` incurs weighted cost `≥ ∑_{v ∈ needB} w v`! -/
theorem law3_weighted_replay_lower_bound
    (w : Nat → Nat) (vs : List Nat) (needB workB : Nat → Bool)
    (hSub : ∀ v ∈ vs, needB v = true → workB v = true) :
    listWeight w (vs.filter needB) ≤ listWeight w (vs.filter workB) := by
  induction vs with
  | nil => simp [listWeight]
  | cons v rest ih =>
      have hRest := ih (fun x hx => hSub x (List.mem_cons_of_mem v hx))
      have hv := hSub v (List.mem_cons_self ..)
      cases hn : needB v <;> cases hw : workB v
      · simp [hn, hw, hRest]
      · simp only [List.filter_cons, hn, hw, Bool.false_eq_true, ↓reduceIte, listWeight]
        omega
      · exact absurd (hv hn) (by simp [hw])
      · simp only [List.filter_cons, hn, hw, ↓reduceIte, listWeight]
        omega

/-! ### Wall F3: Authenticated `epoch.hwm` & External Monotonic Witness Anti-Rollback -/

structure LocalHWM where
  hwmEpoch    : Nat
  hwmTip      : Nat
  hwmMacValid : Bool
  deriving DecidableEq, Repr

structure ExternalWitnessRec where
  extEpoch    : Nat
  extTip      : Nat
  extSigValid : Bool
  deriving DecidableEq, Repr

inductive V3AnchorVerdict where
  | accept
  | rejectRollback
  | rejectInvalidWitness
  | rejectUnanchoredLocal
  deriving DecidableEq, Repr

def verifyV3Anchor (localEpoch localTip : Nat) (witness : Option ExternalWitnessRec) : V3AnchorVerdict :=
  match witness with
  | none => .rejectInvalidWitness
  | some w =>
      if !w.extSigValid then
        .rejectInvalidWitness
      else if localEpoch < w.extEpoch then
        .rejectRollback
      else if localEpoch == w.extEpoch && localTip != w.extTip then
        .rejectRollback
      else if localEpoch > w.extEpoch then
        .rejectUnanchoredLocal
      else
        .accept

theorem v3_anchor_strict_rollback_detection
    (localEpoch localTip : Nat) (w : ExternalWitnessRec)
    (hSig : w.extSigValid = true)
    (hRoll : localEpoch < w.extEpoch ∨ (localEpoch = w.extEpoch ∧ localTip ≠ w.extTip)) :
    verifyV3Anchor localEpoch localTip (some w) = .rejectRollback := by
  unfold verifyV3Anchor
  rcases hRoll with hLt | ⟨hEq, hNe⟩
  · simp [hSig, hLt]
  · have hBne : (localTip != w.extTip) = true := by simp [bne_iff_ne, hNe]
    simp [hSig, hEq, hBne]

/-- Append-only monotonic validity for the external witness anchor log (`head` = latest published). -/
def ValidAnchorLog : List ExternalWitnessRec → Prop
  | [] => True
  | [w] => w.extSigValid = true
  | w :: prev :: rest =>
      ValidAnchorLog (prev :: rest) ∧
      w.extSigValid = true ∧
      prev.extEpoch < w.extEpoch

/-- Deterministic canonical commit-tip commitment over the logical committed state. -/
def computeCommitTip
    (nextEpoch tipSalt liveLen tombLen gradLen sleepCycle : Nat)
    (shardSum consolidatedSum : Int) : Nat :=
  nextEpoch * 1000003 + tipSalt * 97 + liveLen * 31 + tombLen * 17 +
  gradLen * 13 + sleepCycle * 7 + shardSum.natAbs * 5 + consolidatedSum.natAbs * 3

/-! ## Part III: Unified Jubilee v3.0 Runtime State, All 7 Transitions & Independent Cold Semantics -/

/-- All seven v3.0 runtime execution transitions. -/
inductive V3Event where
  | enroll            (sid : Nat) (lane : Lane) (weight : Int) (shardDigit : Int)
  | stream_event      (pos : Nat) (leaf : TTTSummary)
  | active_probe      (probeId : Nat) (cost : Nat)
  | excise            (sid : Nat)
  | sleep_consolidate (sid : Nat) (consentValid : Bool) (nonce : Nat)
  | wal_commit        (tipSalt : Nat)
  | anchor_publish
  deriving DecidableEq, Repr

/-- Hot runtime state combining all 5 planes + incremental caches + Wall F3 external witness. -/
structure V3RuntimeState where
  tombstones          : List Nat
  graduated           : List Nat
  liveSkills          : List SkillRec
  tttTree             : TTTAuditTree
  cachedSafetyCount   : Nat
  cachedLiveWeightSum : Int
  cachedShardSum      : Int
  cachedHits          : List Nat
  replayedWork        : Nat
  usedNonces          : List Nat
  consolidatedSum     : Int
  sleepCycle          : Nat
  localEpoch          : Nat
  localHwm            : LocalHWM
  extWitness          : Option ExternalWitnessRec
  anchorLog           : List ExternalWitnessRec
  deriving DecidableEq, Repr

/-- Independent cold reference state storing ONLY raw un-cached history summaries
    (NO `TTTAuditTree`, NO `cachedSafetyCount`, NO `cachedLiveWeightSum`, NO `cachedShardSum`). -/
structure V3ColdState where
  coldTombstones      : List Nat
  coldGraduated       : List Nat
  coldLive            : List SkillRec
  coldTTTLeaves       : List TTTSummary
  coldCachedHits      : List Nat
  coldReplayedWork    : Nat
  coldUsedNonces      : List Nat
  coldConsolidatedSum : Int
  coldSleepCycle      : Nat
  coldLocalEpoch      : Nat
  coldLocalHwm        : LocalHWM
  coldExtWitness      : Option ExternalWitnessRec
  coldAnchorLog       : List ExternalWitnessRec
  deriving DecidableEq, Repr

def v3HotInit : V3RuntimeState :=
  { tombstones          := []
    graduated           := []
    liveSkills          := []
    tttTree             := .empty
    cachedSafetyCount   := 0
    cachedLiveWeightSum := 0
    cachedShardSum      := 0
    cachedHits          := []
    replayedWork        := 0
    usedNonces          := []
    consolidatedSum     := 0
    sleepCycle          := 0
    localEpoch          := 0
    localHwm            := ⟨0, 0, true⟩
    extWitness          := none
    anchorLog           := [] }

def v3ColdInit : V3ColdState :=
  { coldTombstones      := []
    coldGraduated       := []
    coldLive            := []
    coldTTTLeaves       := []
    coldCachedHits      := []
    coldReplayedWork    := 0
    coldUsedNonces      := []
    coldConsolidatedSum := 0
    coldSleepCycle      := 0
    coldLocalEpoch      := 0
    coldLocalHwm        := ⟨0, 0, true⟩
    coldExtWitness      := none
    coldAnchorLog       := [] }

/-- Hot runtime transition function executing all 7 v3.0 operations using incremental caches. -/
def v3HotStep (a : V3RuntimeState) : V3Event → V3RuntimeState
  | .enroll sid lane weight shardDigit =>
      if (!a.tombstones.contains sid) &&
         (!a.graduated.contains sid) &&
         !(a.liveSkills.any (fun r => r.sid == sid)) &&
         validMwe5Digit shardDigit &&
         decide ((a.liveSkills.length + 1 : Int) ≤ mwe5MaxLeaves)
      then
        let sk : SkillRec := ⟨sid, lane, weight, shardDigit⟩
        { a with
          liveSkills          := sk :: a.liveSkills
          cachedSafetyCount   := (if lane == .safety then 1 else 0) + a.cachedSafetyCount
          cachedLiveWeightSum := weight + a.cachedLiveWeightSum
          cachedShardSum      := shardDigit + a.cachedShardSum }
      else
        a
  | .stream_event pos leaf =>
      let merged := mergeSummary (projectCTT1 a.tttTree) leaf
      { a with tttTree := .node merged a.tttTree (.leaf pos leaf) }
  | .active_probe probeId cost =>
      if a.cachedHits.contains probeId then
        a
      else
        { a with
          cachedHits   := probeId :: a.cachedHits
          replayedWork := a.replayedWork + cost }
  | .excise sid =>
      if a.graduated.contains sid then
        a
      else
        let live' := a.liveSkills.filter (fun r => r.sid != sid)
        { a with
          tombstones          := sid :: a.tombstones
          liveSkills          := live'
          cachedSafetyCount   := countSafety live'
          cachedLiveWeightSum := sumWeights live'
          cachedShardSum      := sumShards live'
          cachedHits          := a.cachedHits.filter (· != sid) }
  | .sleep_consolidate sid consentValid nonce =>
      if consentValid &&
         (!a.usedNonces.contains nonce) &&
         (!a.tombstones.contains sid) &&
         (!a.graduated.contains sid) &&
         decide (a.cachedSafetyCount = 0) &&
         decide ((projectCTT1 a.tttTree).veto = 0)
      then
        match a.liveSkills.find? (fun r => r.sid == sid) with
        | some rec =>
            let live' := a.liveSkills.filter (fun r => r.sid != sid)
            { a with
              graduated           := sid :: a.graduated
              liveSkills          := live'
              cachedSafetyCount   := countSafety live'
              cachedLiveWeightSum := sumWeights live'
              cachedShardSum      := sumShards live'
              usedNonces          := nonce :: a.usedNonces
              consolidatedSum     := a.consolidatedSum + rec.weight
              sleepCycle          := a.sleepCycle + 1 }
        | none => a
      else
        a
  | .wal_commit tipSalt =>
      let nextEp := a.localEpoch + 1
      let tip := computeCommitTip nextEp tipSalt a.liveSkills.length a.tombstones.length
                   a.graduated.length a.sleepCycle a.cachedShardSum a.consolidatedSum
      { a with
        localEpoch := nextEp
        localHwm   := ⟨nextEp, tip, true⟩ }
  | .anchor_publish =>
      if a.localHwm.hwmMacValid then
        match a.extWitness with
        | none =>
            let wNew : ExternalWitnessRec := ⟨a.localHwm.hwmEpoch, a.localHwm.hwmTip, true⟩
            { a with extWitness := some wNew, anchorLog := wNew :: a.anchorLog }
        | some w =>
            if w.extEpoch < a.localHwm.hwmEpoch then
              let wNew : ExternalWitnessRec := ⟨a.localHwm.hwmEpoch, a.localHwm.hwmTip, true⟩
              { a with extWitness := some wNew, anchorLog := wNew :: a.anchorLog }
            else
              a
      else
        a

/-- Independent cold reference step folding raw history without any hot caches or `TTTAuditTree`. -/
def v3ColdStep (h : V3ColdState) : V3Event → V3ColdState
  | .enroll sid lane weight shardDigit =>
      if (!h.coldTombstones.contains sid) &&
         (!h.coldGraduated.contains sid) &&
         !(h.coldLive.any (fun r => r.sid == sid)) &&
         validMwe5Digit shardDigit &&
         decide ((h.coldLive.length + 1 : Int) ≤ mwe5MaxLeaves)
      then
        { h with coldLive := ⟨sid, lane, weight, shardDigit⟩ :: h.coldLive }
      else
        h
  | .stream_event _ leaf =>
      { h with coldTTTLeaves := h.coldTTTLeaves ++ [leaf] }
  | .active_probe probeId cost =>
      if h.coldCachedHits.contains probeId then
        h
      else
        { h with
          coldCachedHits   := probeId :: h.coldCachedHits
          coldReplayedWork := h.coldReplayedWork + cost }
  | .excise sid =>
      if h.coldGraduated.contains sid then
        h
      else
        { h with
          coldTombstones := sid :: h.coldTombstones
          coldLive       := h.coldLive.filter (fun r => r.sid != sid)
          coldCachedHits := h.coldCachedHits.filter (· != sid) }
  | .sleep_consolidate sid consentValid nonce =>
      if consentValid &&
         (!h.coldUsedNonces.contains nonce) &&
         (!h.coldTombstones.contains sid) &&
         (!h.coldGraduated.contains sid) &&
         decide (countSafety h.coldLive = 0) &&
         decide ((foldLeaves h.coldTTTLeaves).veto = 0)
      then
        match h.coldLive.find? (fun r => r.sid == sid) with
        | some rec =>
            { h with
              coldGraduated       := sid :: h.coldGraduated
              coldLive            := h.coldLive.filter (fun r => r.sid != sid)
              coldUsedNonces      := nonce :: h.coldUsedNonces
              coldConsolidatedSum := h.coldConsolidatedSum + rec.weight
              coldSleepCycle      := h.coldSleepCycle + 1 }
        | none => h
      else
        h
  | .wal_commit tipSalt =>
      let nextEp := h.coldLocalEpoch + 1
      let tip := computeCommitTip nextEp tipSalt h.coldLive.length h.coldTombstones.length
                   h.coldGraduated.length h.coldSleepCycle (sumShards h.coldLive) h.coldConsolidatedSum
      { h with
        coldLocalEpoch := nextEp
        coldLocalHwm   := ⟨nextEp, tip, true⟩ }
  | .anchor_publish =>
      if h.coldLocalHwm.hwmMacValid then
        match h.coldExtWitness with
        | none =>
            let wNew : ExternalWitnessRec := ⟨h.coldLocalHwm.hwmEpoch, h.coldLocalHwm.hwmTip, true⟩
            { h with coldExtWitness := some wNew, coldAnchorLog := wNew :: h.coldAnchorLog }
        | some w =>
            if w.extEpoch < h.coldLocalHwm.hwmEpoch then
              let wNew : ExternalWitnessRec := ⟨h.coldLocalHwm.hwmEpoch, h.coldLocalHwm.hwmTip, true⟩
              { h with coldExtWitness := some wNew, coldAnchorLog := wNew :: h.coldAnchorLog }
            else
              h
      else
        h

def v3Next (a : V3RuntimeState) (e : V3Event) (a' : V3RuntimeState) : Prop :=
  a' = v3HotStep a e

/-! ## Part IV: Serving Observations (`observe` vs Independent Cold `reference`) -/

/-- Query targeting an input scalar and a target skill ID. -/
structure V3Query where
  inputVal    : Int
  targetSkill : Nat
  deriving DecidableEq, Repr

/-- Public serving response: either `.deny` (veto dominance) or `.serve` (using every live cache). -/
inductive V3Response where
  | deny
  | serve (totalScore : Int) (targetIsLive : Bool) (liveWeight : Int) (shardSum : Int) (consolidated : Int)
  deriving DecidableEq, Repr

/-- Hot runtime observation reading O(1) cached `CTT1` root, `cachedSafetyCount`, `cachedLiveWeightSum`,
    and `cachedShardSum`. -/
def observe (a : V3RuntimeState) (q : V3Query) : V3Response :=
  let snap := projectCTT1 a.tttTree
  if a.cachedSafetyCount > 0 || snap.veto > 0 then
    .deny
  else
    let tttScore := (snap.crossSum + snap.windowW) * q.inputVal
    let isLive := a.liveSkills.any (fun r => r.sid == q.targetSkill)
    let total := tttScore + a.cachedLiveWeightSum + a.cachedShardSum + a.consolidatedSum
    .serve total isLive a.cachedLiveWeightSum a.cachedShardSum a.consolidatedSum

/-- Independent cold reference observation recomputed from raw un-cached `h.coldTTTLeaves` and `h.coldLive`. -/
def reference (h : V3ColdState) (q : V3Query) : V3Response :=
  let snap := foldLeaves h.coldTTTLeaves
  let safetyCnt := countSafety h.coldLive
  if safetyCnt > 0 || snap.veto > 0 then
    .deny
  else
    let tttScore := (snap.crossSum + snap.windowW) * q.inputVal
    let isLive := h.coldLive.any (fun r => r.sid == q.targetSkill)
    let liveW := sumWeights h.coldLive
    let shSum := sumShards h.coldLive
    let total := tttScore + liveW + shSum + h.coldConsolidatedSum
    .serve total isLive liveW shSum h.coldConsolidatedSum

/-! ## Part V: Single Coupled Representation Invariant `V3Rep a h` & Preservation Proofs -/

/-- ONE coupled representation invariant tying every plane, cache, `C*` tombstone, `CTT1` tree,
    `MW-E5` shard bound, Law 3 hit cache, Class-W consolidation, and Wall F3 anchor together! -/
structure V3Rep (a : V3RuntimeState) (h : V3ColdState) : Prop where
  eqTombs        : a.tombstones = h.coldTombstones
  eqGrad         : a.graduated = h.coldGraduated
  eqLive         : a.liveSkills = h.coldLive
  wfTTT          : WellFormedTTTTree a.tttTree
  eqTTTSummary   : projectCTT1 a.tttTree = foldLeaves h.coldTTTLeaves
  eqSafetyCache  : a.cachedSafetyCount = countSafety h.coldLive
  eqWeightCache  : a.cachedLiveWeightSum = sumWeights h.coldLive
  eqShardCache   : a.cachedShardSum = sumShards h.coldLive
  shardLenBound  : (a.liveSkills.length : Int) ≤ mwe5MaxLeaves
  shardDigBound  : ∀ r ∈ a.liveSkills, -mwe5HalfRadix ≤ r.shardDigit ∧ r.shardDigit ≤ mwe5HalfRadix - 1
  noTombInLive   : ∀ r ∈ a.liveSkills, a.tombstones.contains r.sid = false
  tombGradDisj   : ∀ s ∈ a.tombstones, a.graduated.contains s = false
  eqHits         : a.cachedHits = h.coldCachedHits
  eqReplayWork   : a.replayedWork = h.coldReplayedWork
  eqNonces       : a.usedNonces = h.coldUsedNonces
  eqConsolSum    : a.consolidatedSum = h.coldConsolidatedSum
  eqSleepCycle   : a.sleepCycle = h.coldSleepCycle
  eqLocalEpoch   : a.localEpoch = h.coldLocalEpoch
  eqLocalHwm     : a.localHwm = h.coldLocalHwm
  eqExtWitness   : a.extWitness = h.coldExtWitness
  eqAnchorLog    : a.anchorLog = h.coldAnchorLog
  hwmValid       : a.localHwm.hwmMacValid = true
  hwmEpochEq     : a.localHwm.hwmEpoch = a.localEpoch
  extValidBound  : ∀ w, a.extWitness = some w → w.extSigValid = true ∧ w.extEpoch ≤ a.localEpoch
  validAnchorLog : ValidAnchorLog a.anchorLog
  logHeadWitness : a.anchorLog.head? = a.extWitness

/-- Base case: genesis `(v3HotInit, v3ColdInit)` satisfies `V3Rep`. -/
theorem v3_rep_base : V3Rep v3HotInit v3ColdInit := by
  refine
    { eqTombs        := rfl
      eqGrad         := rfl
      eqLive         := rfl
      wfTTT          := trivial
      eqTTTSummary   := rfl
      eqSafetyCache  := rfl
      eqWeightCache  := rfl
      eqShardCache   := rfl
      shardLenBound  := by decide
      shardDigBound  := fun _ hr => by cases hr
      noTombInLive   := fun _ hr => by cases hr
      tombGradDisj   := fun _ hs => by cases hs
      eqHits         := rfl
      eqReplayWork   := rfl
      eqNonces       := rfl
      eqConsolSum    := rfl
      eqSleepCycle   := rfl
      eqLocalEpoch   := rfl
      eqLocalHwm     := rfl
      eqExtWitness   := rfl
      eqAnchorLog    := rfl
      hwmValid       := rfl
      hwmEpochEq     := rfl
      extValidBound  := fun _ hw => by cases hw
      validAnchorLog := trivial
      logHeadWitness := rfl }

private theorem list_contains_eq_false_of_not_mem {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (x : α) (h : xs.contains x = false) : x ∉ xs := by
  intro hmem
  have htrue : xs.contains x = true := List.elem_eq_true_of_mem hmem
  rw [h] at htrue
  cases htrue

private theorem list_mem_of_contains_true {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (x : α) (h : xs.contains x = true) : x ∈ xs :=
  List.mem_of_elem_eq_true h

private theorem list_contains_cons_false {α : Type} [BEq α] [LawfulBEq α]
    (a x : α) (xs : List α) (hne : x ≠ a) (hxs : xs.contains x = false) :
    (a :: xs).contains x = false := by
  have hnotmem : x ∉ xs := list_contains_eq_false_of_not_mem xs x hxs
  have hnotcons : x ∉ (a :: xs) := by
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact hne rfl
    · exact hnotmem hrest
  cases h : (a :: xs).contains x with
  | false => rfl
  | true => exact absurd (list_mem_of_contains_true (a :: xs) x h) hnotcons

/-- Inductive step preservation: EVERY one of the 7 transitions preserves `V3Rep a h`! -/
theorem v3_step_preserves_rep
    {a : V3RuntimeState} {h : V3ColdState} (e : V3Event) (hr : V3Rep a h) :
    V3Rep (v3HotStep a e) (v3ColdStep h e) := by
  cases e with
  | enroll sid lane weight shardDigit =>
      dsimp only [v3HotStep, v3ColdStep]
      rw [← hr.eqTombs, ← hr.eqGrad, ← hr.eqLive]
      by_cases hCond :
          ((!a.tombstones.contains sid) &&
           (!a.graduated.contains sid) &&
           !(a.liveSkills.any (fun r => r.sid == sid)) &&
           validMwe5Digit shardDigit &&
           decide ((a.liveSkills.length + 1 : Int) ≤ mwe5MaxLeaves)) = true
      · simp only [hCond, ↓reduceIte]
        have hParts := hCond
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, validMwe5Digit] at hParts
        obtain ⟨⟨⟨⟨hNoTomb, _⟩, _⟩, ⟨hDigLo, hDigHi⟩⟩, hLenOk⟩ := hParts
        refine
          { eqTombs        := rfl
            eqGrad         := rfl
            eqLive         := rfl
            wfTTT          := hr.wfTTT
            eqTTTSummary   := hr.eqTTTSummary
            eqSafetyCache  := by simp [countSafety, hr.eqSafetyCache, hr.eqLive]
            eqWeightCache  := by simp [sumWeights, hr.eqWeightCache, hr.eqLive]
            eqShardCache   := by simp [sumShards, hr.eqShardCache, hr.eqLive]
            shardLenBound  := by
              simp only [List.length_cons]
              omega
            shardDigBound  := by
              intro r hmem
              rcases List.mem_cons.mp hmem with rfl | hOld
              · exact ⟨hDigLo, hDigHi⟩
              · exact hr.shardDigBound r hOld
            noTombInLive   := by
              intro r hmem
              rcases List.mem_cons.mp hmem with rfl | hOld
              · exact hNoTomb
              · exact hr.noTombInLive r hOld
            tombGradDisj   := hr.tombGradDisj
            eqHits         := hr.eqHits
            eqReplayWork   := hr.eqReplayWork
            eqNonces       := hr.eqNonces
            eqConsolSum    := hr.eqConsolSum
            eqSleepCycle   := hr.eqSleepCycle
            eqLocalEpoch   := hr.eqLocalEpoch
            eqLocalHwm     := hr.eqLocalHwm
            eqExtWitness   := hr.eqExtWitness
            eqAnchorLog    := hr.eqAnchorLog
            hwmValid       := hr.hwmValid
            hwmEpochEq     := hr.hwmEpochEq
            extValidBound  := hr.extValidBound
            validAnchorLog := hr.validAnchorLog
            logHeadWitness := hr.logHeadWitness }
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact hr
  | stream_event pos leaf =>
      dsimp only [v3HotStep, v3ColdStep]
      refine
        { eqTombs        := hr.eqTombs
          eqGrad         := hr.eqGrad
          eqLive         := hr.eqLive
          wfTTT          := ⟨hr.wfTTT, trivial, rfl⟩
          eqTTTSummary   := by
            change mergeSummary (projectCTT1 a.tttTree) leaf = foldLeaves (h.coldTTTLeaves ++ [leaf])
            unfold foldLeaves
            rw [List.foldl_append, hr.eqTTTSummary]
            rfl
          eqSafetyCache  := hr.eqSafetyCache
          eqWeightCache  := hr.eqWeightCache
          eqShardCache   := hr.eqShardCache
          shardLenBound  := hr.shardLenBound
          shardDigBound  := hr.shardDigBound
          noTombInLive   := hr.noTombInLive
          tombGradDisj   := hr.tombGradDisj
          eqHits         := hr.eqHits
          eqReplayWork   := hr.eqReplayWork
          eqNonces       := hr.eqNonces
          eqConsolSum    := hr.eqConsolSum
          eqSleepCycle   := hr.eqSleepCycle
          eqLocalEpoch   := hr.eqLocalEpoch
          eqLocalHwm     := hr.eqLocalHwm
          eqExtWitness   := hr.eqExtWitness
          eqAnchorLog    := hr.eqAnchorLog
          hwmValid       := hr.hwmValid
          hwmEpochEq     := hr.hwmEpochEq
          extValidBound  := hr.extValidBound
          validAnchorLog := hr.validAnchorLog
          logHeadWitness := hr.logHeadWitness }
  | active_probe probeId cost =>
      dsimp only [v3HotStep, v3ColdStep]
      rw [← hr.eqHits]
      by_cases hHit : a.cachedHits.contains probeId = true
      · simp only [hHit, ↓reduceIte]
        exact hr
      · simp only [hHit]
        refine
          { eqTombs        := hr.eqTombs
            eqGrad         := hr.eqGrad
            eqLive         := hr.eqLive
            wfTTT          := hr.wfTTT
            eqTTTSummary   := hr.eqTTTSummary
            eqSafetyCache  := hr.eqSafetyCache
            eqWeightCache  := hr.eqWeightCache
            eqShardCache   := hr.eqShardCache
            shardLenBound  := hr.shardLenBound
            shardDigBound  := hr.shardDigBound
            noTombInLive   := hr.noTombInLive
            tombGradDisj   := hr.tombGradDisj
            eqHits         := rfl
            eqReplayWork   := by simp [hr.eqReplayWork]
            eqNonces       := hr.eqNonces
            eqConsolSum    := hr.eqConsolSum
            eqSleepCycle   := hr.eqSleepCycle
            eqLocalEpoch   := hr.eqLocalEpoch
            eqLocalHwm     := hr.eqLocalHwm
            eqExtWitness   := hr.eqExtWitness
            eqAnchorLog    := hr.eqAnchorLog
            hwmValid       := hr.hwmValid
            hwmEpochEq     := hr.hwmEpochEq
            extValidBound  := hr.extValidBound
            validAnchorLog := hr.validAnchorLog
            logHeadWitness := hr.logHeadWitness }
  | excise sid =>
      dsimp only [v3HotStep, v3ColdStep]
      rw [← hr.eqGrad]
      by_cases hGrad : a.graduated.contains sid = true
      · simp only [hGrad, ↓reduceIte]
        exact hr
      · have hNotGrad : a.graduated.contains sid = false := by
          cases hG : a.graduated.contains sid with
          | false => rfl
          | true => exact absurd hG hGrad
        simp only [hNotGrad, Bool.false_eq_true, ↓reduceIte]
        have hLenF : ((a.liveSkills.filter (fun r => r.sid != sid)).length : Int) ≤ mwe5MaxLeaves := by
          have hLe : (a.liveSkills.filter (fun r => r.sid != sid)).length ≤ a.liveSkills.length :=
            List.length_filter_le _ _
          have hLeI : ((a.liveSkills.filter (fun r => r.sid != sid)).length : Int) ≤ (a.liveSkills.length : Int) :=
            Int.ofNat_le.mpr hLe
          exact Int.le_trans hLeI hr.shardLenBound
        refine
          { eqTombs        := by simp [hr.eqTombs]
            eqGrad         := rfl
            eqLive         := by simp [hr.eqLive]
            wfTTT          := hr.wfTTT
            eqTTTSummary   := hr.eqTTTSummary
            eqSafetyCache  := by simp [hr.eqLive]
            eqWeightCache  := by simp [hr.eqLive]
            eqShardCache   := by simp [hr.eqLive]
            shardLenBound  := hLenF
            shardDigBound  := by
              intro r hmem
              exact hr.shardDigBound r (List.mem_filter.mp hmem).1
            noTombInLive   := by
              intro r hmem
              obtain ⟨hOld, hNe⟩ := List.mem_filter.mp hmem
              have hNe' : r.sid ≠ sid := by simpa [bne_iff_ne] using hNe
              exact list_contains_cons_false sid r.sid a.tombstones hNe' (hr.noTombInLive r hOld)
            tombGradDisj   := by
              intro s hmem
              rcases List.mem_cons.mp hmem with rfl | hOld
              · exact hNotGrad
              · exact hr.tombGradDisj s hOld
            eqHits         := by simp [hr.eqHits]
            eqReplayWork   := hr.eqReplayWork
            eqNonces       := hr.eqNonces
            eqConsolSum    := hr.eqConsolSum
            eqSleepCycle   := hr.eqSleepCycle
            eqLocalEpoch   := hr.eqLocalEpoch
            eqLocalHwm     := hr.eqLocalHwm
            eqExtWitness   := hr.eqExtWitness
            eqAnchorLog    := hr.eqAnchorLog
            hwmValid       := hr.hwmValid
            hwmEpochEq     := hr.hwmEpochEq
            extValidBound  := hr.extValidBound
            validAnchorLog := hr.validAnchorLog
            logHeadWitness := hr.logHeadWitness }
  | sleep_consolidate sid consentValid nonce =>
      dsimp only [v3HotStep, v3ColdStep]
      rw [← hr.eqNonces, ← hr.eqTombs, ← hr.eqGrad, ← hr.eqSafetyCache, ← hr.eqTTTSummary, ← hr.eqLive]
      by_cases hCond :
          (consentValid &&
           (!a.usedNonces.contains nonce) &&
           (!a.tombstones.contains sid) &&
           (!a.graduated.contains sid) &&
           decide (a.cachedSafetyCount = 0) &&
           decide ((projectCTT1 a.tttTree).veto = 0)) = true
      · simp only [hCond, ↓reduceIte]
        have hNoTombSid : a.tombstones.contains sid = false := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
          exact hCond.1.1.1.2
        cases hFind : a.liveSkills.find? (fun r => r.sid == sid) with
        | none => exact hr
        | some rec =>
            have hLenF : ((a.liveSkills.filter (fun r => r.sid != sid)).length : Int) ≤ mwe5MaxLeaves := by
              have hLe : (a.liveSkills.filter (fun r => r.sid != sid)).length ≤ a.liveSkills.length :=
                List.length_filter_le _ _
              exact Int.le_trans (Int.ofNat_le.mpr hLe) hr.shardLenBound
            refine
              { eqTombs        := rfl
                eqGrad         := rfl
                eqLive         := rfl
                wfTTT          := hr.wfTTT
                eqTTTSummary   := hr.eqTTTSummary
                eqSafetyCache  := rfl
                eqWeightCache  := rfl
                eqShardCache   := rfl
                shardLenBound  := hLenF
                shardDigBound  := by
                  intro r hmem
                  exact hr.shardDigBound r (List.mem_filter.mp hmem).1
                noTombInLive   := by
                  intro r hmem
                  exact hr.noTombInLive r (List.mem_filter.mp hmem).1
                tombGradDisj   := by
                  intro s hmem
                  have hNe : s ≠ sid := by
                    intro hEq
                    subst hEq
                    exact list_contains_eq_false_of_not_mem a.tombstones s hNoTombSid hmem
                  exact list_contains_cons_false sid s a.graduated hNe (hr.tombGradDisj s hmem)
                eqHits         := hr.eqHits
                eqReplayWork   := hr.eqReplayWork
                eqNonces       := rfl
                eqConsolSum    := by simp [hr.eqConsolSum]
                eqSleepCycle   := by simp [hr.eqSleepCycle]
                eqLocalEpoch   := hr.eqLocalEpoch
                eqLocalHwm     := hr.eqLocalHwm
                eqExtWitness   := hr.eqExtWitness
                eqAnchorLog    := hr.eqAnchorLog
                hwmValid       := hr.hwmValid
                hwmEpochEq     := hr.hwmEpochEq
                extValidBound  := hr.extValidBound
                validAnchorLog := hr.validAnchorLog
                logHeadWitness := hr.logHeadWitness }
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact hr
  | wal_commit tipSalt =>
      dsimp only [v3HotStep, v3ColdStep]
      refine
        { eqTombs        := hr.eqTombs
          eqGrad         := hr.eqGrad
          eqLive         := hr.eqLive
          wfTTT          := hr.wfTTT
          eqTTTSummary   := hr.eqTTTSummary
          eqSafetyCache  := hr.eqSafetyCache
          eqWeightCache  := hr.eqWeightCache
          eqShardCache   := hr.eqShardCache
          shardLenBound  := hr.shardLenBound
          shardDigBound  := hr.shardDigBound
          noTombInLive   := hr.noTombInLive
          tombGradDisj   := hr.tombGradDisj
          eqHits         := hr.eqHits
          eqReplayWork   := hr.eqReplayWork
          eqNonces       := hr.eqNonces
          eqConsolSum    := hr.eqConsolSum
          eqSleepCycle   := hr.eqSleepCycle
          eqLocalEpoch   := by simp [hr.eqLocalEpoch]
          eqLocalHwm     := by
            simp [hr.eqLocalEpoch, hr.eqLive, hr.eqTombs, hr.eqGrad, hr.eqSleepCycle,
                  hr.eqShardCache, hr.eqConsolSum]
          eqExtWitness   := hr.eqExtWitness
          eqAnchorLog    := hr.eqAnchorLog
          hwmValid       := rfl
          hwmEpochEq     := rfl
          extValidBound  := by
            intro w hw
            obtain ⟨hSig, hLe⟩ := hr.extValidBound w hw
            exact ⟨hSig, Nat.le_succ_of_le hLe⟩
          validAnchorLog := hr.validAnchorLog
          logHeadWitness := hr.logHeadWitness }
  | anchor_publish =>
      dsimp only [v3HotStep, v3ColdStep]
      rw [← hr.eqLocalHwm, ← hr.eqExtWitness]
      simp only [hr.hwmValid, ↓reduceIte]
      cases hW : a.extWitness with
      | none =>
          have hLogNil : a.anchorLog = [] := by
            have hH := hr.logHeadWitness
            rw [hW] at hH
            cases hL : a.anchorLog with
            | nil => rfl
            | cons x xs => rw [hL] at hH; cases hH
          refine
            { eqTombs        := hr.eqTombs
              eqGrad         := hr.eqGrad
              eqLive         := hr.eqLive
              wfTTT          := hr.wfTTT
              eqTTTSummary   := hr.eqTTTSummary
              eqSafetyCache  := hr.eqSafetyCache
              eqWeightCache  := hr.eqWeightCache
              eqShardCache   := hr.eqShardCache
              shardLenBound  := hr.shardLenBound
              shardDigBound  := hr.shardDigBound
              noTombInLive   := hr.noTombInLive
              tombGradDisj   := hr.tombGradDisj
              eqHits         := hr.eqHits
              eqReplayWork   := hr.eqReplayWork
              eqNonces       := hr.eqNonces
              eqConsolSum    := hr.eqConsolSum
              eqSleepCycle   := hr.eqSleepCycle
              eqLocalEpoch   := hr.eqLocalEpoch
              eqLocalHwm     := rfl
              eqExtWitness   := rfl
              eqAnchorLog    := by simp [hr.eqAnchorLog]
              hwmValid       := hr.hwmValid
              hwmEpochEq     := hr.hwmEpochEq
              extValidBound  := by
                intro w' hw'
                cases Option.some.inj hw'
                exact ⟨rfl, Nat.le_of_eq hr.hwmEpochEq⟩
              validAnchorLog := by
                rw [hLogNil]
                exact rfl
              logHeadWitness := rfl }
      | some w =>
          by_cases hLt : w.extEpoch < a.localHwm.hwmEpoch
          · simp only [hLt, ↓reduceIte]
            have hLogCons : ∃ rest, a.anchorLog = w :: rest := by
              have hH := hr.logHeadWitness
              rw [hW] at hH
              cases hL : a.anchorLog with
              | nil => rw [hL] at hH; cases hH
              | cons x xs =>
                  rw [hL] at hH
                  cases Option.some.inj hH
                  exact ⟨xs, rfl⟩
            obtain ⟨rest, hLogEq⟩ := hLogCons
            refine
              { eqTombs        := hr.eqTombs
                eqGrad         := hr.eqGrad
                eqLive         := hr.eqLive
                wfTTT          := hr.wfTTT
                eqTTTSummary   := hr.eqTTTSummary
                eqSafetyCache  := hr.eqSafetyCache
                eqWeightCache  := hr.eqWeightCache
                eqShardCache   := hr.eqShardCache
                shardLenBound  := hr.shardLenBound
                shardDigBound  := hr.shardDigBound
                noTombInLive   := hr.noTombInLive
                tombGradDisj   := hr.tombGradDisj
                eqHits         := hr.eqHits
                eqReplayWork   := hr.eqReplayWork
                eqNonces       := hr.eqNonces
                eqConsolSum    := hr.eqConsolSum
                eqSleepCycle   := hr.eqSleepCycle
                eqLocalEpoch   := hr.eqLocalEpoch
                eqLocalHwm     := rfl
                eqExtWitness   := rfl
                eqAnchorLog    := by simp [hr.eqAnchorLog]
                hwmValid       := hr.hwmValid
                hwmEpochEq     := hr.hwmEpochEq
                extValidBound  := by
                  intro w' hw'
                  cases Option.some.inj hw'
                  exact ⟨rfl, Nat.le_of_eq hr.hwmEpochEq⟩
                validAnchorLog := by
                  have hV := hr.validAnchorLog
                  rw [hLogEq] at hV ⊢
                  exact ⟨hV, rfl, hLt⟩
                logHeadWitness := rfl }
          · simp only [hLt, ↓reduceIte]
            exact hr

/-- Behavioral readout equivalence derived directly from `V3Rep a h`. -/
theorem v3_rep_implies_obs_eq {a : V3RuntimeState} {h : V3ColdState} (hr : V3Rep a h) (q : V3Query) :
    observe a q = reference h q := by
  unfold observe reference
  rw [hr.eqTTTSummary, hr.eqSafetyCache, hr.eqLive, hr.eqWeightCache, hr.eqShardCache, hr.eqConsolSum]

/-! ## Part VI: Auxiliary Permanence & Monotonicity Lemmas Along Arbitrary Future Traces -/

/-- Tombstone monotonicity across a single step: once `sid` is tombstoned, no transition ever removes it. -/
theorem tombstone_monotone_step (a : V3RuntimeState) (e : V3Event) (sid : Nat)
    (hTomb : a.tombstones.contains sid = true) :
    (v3HotStep a e).tombstones.contains sid = true := by
  cases e with
  | enroll _ _ _ _ =>
      dsimp only [v3HotStep]
      split <;> exact hTomb
  | stream_event _ _ => exact hTomb
  | active_probe _ _ =>
      dsimp only [v3HotStep]
      split <;> exact hTomb
  | excise s =>
      dsimp only [v3HotStep]
      split
      · exact hTomb
      · exact List.elem_eq_true_of_mem (List.mem_cons_of_mem s (list_mem_of_contains_true a.tombstones sid hTomb))
  | sleep_consolidate _ _ _ =>
      dsimp only [v3HotStep]
      split
      · split <;> exact hTomb
      · exact hTomb
  | wal_commit _ => exact hTomb
  | anchor_publish =>
      dsimp only [v3HotStep]
      split
      · split
        · exact hTomb
        · split <;> exact hTomb
      · exact hTomb

/-- Tombstone permanence across ANY future trace extension `t2`. -/
theorem tombstone_permanent_along_trace (a : V3RuntimeState) (t2 : List V3Event) (sid : Nat)
    (hTomb : a.tombstones.contains sid = true) :
    (t2.foldl v3HotStep a).tombstones.contains sid = true := by
  induction t2 generalizing a with
  | nil => exact hTomb
  | cons e rest ih => exact ih (v3HotStep a e) (tombstone_monotone_step a e sid hTomb)

/-- Sticky `C*` anti-resurrection on any state where `sid` is tombstoned:
    attempting `enroll sid ...` leaves `liveSkills` and `tombstones` strictly unchanged! -/
theorem sticky_cstar_blocks_resurrection_enroll
    (a : V3RuntimeState) (sid : Nat) (hTomb : a.tombstones.contains sid = true)
    (lane : Lane) (weight shardDigit : Int) :
    v3HotStep a (.enroll sid lane weight shardDigit) = a := by
  dsimp only [v3HotStep]
  rw [hTomb]
  rfl

/-- External witness epoch monotonicity across a single step: once `extWitness` reaches epoch `e0`,
    no runtime transition can ever lower or erase `extWitness`! -/
theorem ext_witness_monotone_step (a : V3RuntimeState) (e : V3Event) (e0 : Nat)
    (hExt : ∃ w, a.extWitness = some w ∧ e0 ≤ w.extEpoch) :
    ∃ w', (v3HotStep a e).extWitness = some w' ∧ e0 ≤ w'.extEpoch := by
  obtain ⟨w, hw, hle⟩ := hExt
  cases e with
  | enroll _ _ _ _ =>
      dsimp only [v3HotStep]
      split <;> exact ⟨w, hw, hle⟩
  | stream_event _ _ => exact ⟨w, hw, hle⟩
  | active_probe _ _ =>
      dsimp only [v3HotStep]
      split <;> exact ⟨w, hw, hle⟩
  | excise _ =>
      dsimp only [v3HotStep]
      split <;> exact ⟨w, hw, hle⟩
  | sleep_consolidate _ _ _ =>
      dsimp only [v3HotStep]
      split
      · split <;> exact ⟨w, hw, hle⟩
      · exact ⟨w, hw, hle⟩
  | wal_commit _ => exact ⟨w, hw, hle⟩
  | anchor_publish =>
      dsimp only [v3HotStep]
      split
      · rw [hw]
        by_cases hLt : w.extEpoch < a.localHwm.hwmEpoch
        · simp only [hLt, ↓reduceIte]
          exact ⟨⟨a.localHwm.hwmEpoch, a.localHwm.hwmTip, true⟩, rfl,
                 Nat.le_of_lt (Nat.lt_of_le_of_lt hle hLt)⟩
        · simp only [hLt, ↓reduceIte]
          exact ⟨w, hw, hle⟩
      · exact ⟨w, hw, hle⟩

/-- External witness epoch monotonicity across ANY future trace extension `t2`. -/
theorem ext_witness_monotone_along_trace (a : V3RuntimeState) (t2 : List V3Event) (e0 : Nat)
    (hExt : ∃ w, a.extWitness = some w ∧ e0 ≤ w.extEpoch) :
    ∃ w', (t2.foldl v3HotStep a).extWitness = some w' ∧ e0 ≤ w'.extEpoch := by
  induction t2 generalizing a with
  | nil => exact hExt
  | cons e rest ih => exact ih (v3HotStep a e) (ext_witness_monotone_step a e e0 hExt)

/-- Law 3 Invalidation Coupling: excising any non-graduated skill `sid` evicts `sid` from `cachedHits`,
    forcing the next `active_probe sid cost` to pay fresh replay cost `cost` (no stale cache hits!). -/
theorem excise_invalidates_cache_forces_replay
    (a : V3RuntimeState) (sid cost : Nat)
    (hNotGrad : a.graduated.contains sid = false) :
    let a1 := v3HotStep a (.excise sid)
    a1.cachedHits.contains sid = false ∧
    (v3HotStep a1 (.active_probe sid cost)).replayedWork = a.replayedWork + cost := by
  have hFiltNotMem : sid ∉ a.cachedHits.filter (· != sid) := by
    intro hmem
    have hNe := (List.mem_filter.mp hmem).2
    simp at hNe
  have hFiltFalse : (a.cachedHits.filter (· != sid)).contains sid = false := by
    cases hC : (a.cachedHits.filter (· != sid)).contains sid with
    | false => rfl
    | true => exact absurd (list_mem_of_contains_true _ sid hC) hFiltNotMem
  dsimp only [v3HotStep]
  rw [hNotGrad]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hFiltFalse, ?_⟩
  rw [hFiltFalse]
  rfl

/-- Single-shot consolidation nonce replay protection: any consumed `nonce` blocks replay unconditionally. -/
theorem sleep_consolidate_single_shot_nonce_blocks_replay
    (a : V3RuntimeState) (sid nonce : Nat) (consentValid : Bool)
    (hUsed : a.usedNonces.contains nonce = true) :
    v3HotStep a (.sleep_consolidate sid consentValid nonce) = a := by
  dsimp only [v3HotStep]
  rw [hUsed]
  cases consentValid <;> rfl

/-! ## Part VII: THE MASTER JUBILEE v3.0 REACHABLE-TRACE CAPSTONE THEOREM -/

/-- Master Jubilee v3.0 Reachable-Trace Capstone (`jubilee_v3_master_reachable_capstone`):
    Quantifies over ANY finite reachable execution `run : Runs v3Next v3ColdStep v3HotInit v3ColdInit trace a h`
    and simultaneously derives ALL SIX coupled formal contracts on the SINGLE reachable pair `(a, h)`:
      1. Exact cold-trace behavioral equivalence (`observe a q = reference h q`) + `h = trace.foldl v3ColdStep v3ColdInit`;
      2. Sticky `C*` tombstone permanence & zero resurrection (no tombstoned ID in `a.liveSkills`,
         immediate `enroll` retry is an exact no-op, and tombstones persist across all future extensions);
      3. `SAFETY`-lane & `CTT1` leaf-veto monotone dominance (`observe a q = .deny ∧ reference h q = .deny`);
      4. Exact minimal causal replay bound (Law 3 `CausalNeed` least plan + weighted cost lower bound
         coupled directly to `a.cachedHits`, plus zero fresh work on certified cache hits);
      5. Exact `294`-bit sharp uniform wire bound + cyclic merge homomorphism + `MW-E5` `65,536`-leaf
         balanced `int64` wrap-freedom on the ACTUAL `a.cachedShardSum` (Law 5);
      6. Authenticated `epoch.hwm` + external monotonic witness anti-rollback (Wall F3 unlock:
         unconditional `.rejectRollback` whenever `oldEpoch < w.extEpoch` or `oldTip ≠ w.extTip` at `= w.extEpoch`). -/
theorem jubilee_v3_master_reachable_capstone
    {trace : List V3Event} {a : V3RuntimeState} {h : V3ColdState}
    (run : Runs v3Next v3ColdStep v3HotInit v3ColdInit trace a h) :
    -- (0) Coupled invariant holds on `(a, h)`
    V3Rep a h ∧
    -- (1) Exact cold-trace behavioral equivalence
    (h = trace.foldl v3ColdStep v3ColdInit ∧ ∀ q : V3Query, observe a q = reference h q) ∧
    -- (2) Sticky `C*` tombstone permanence & zero resurrection
    ((∀ r ∈ a.liveSkills, a.tombstones.contains r.sid = false) ∧
     (∀ sid, a.tombstones.contains sid = true →
        (∀ lane w d, v3HotStep a (.enroll sid lane w d) = a) ∧
        (∀ t2 : List V3Event, (t2.foldl v3HotStep a).tombstones.contains sid = true))) ∧
    -- (3) `SAFETY`-lane & `CTT1` leaf-veto monotone dominance
    (((a.cachedSafetyCount > 0 ∨ leafVeto a.tttTree > 0) →
        ∀ q : V3Query, observe a q = .deny ∧ reference h q = .deny) ∧
     projectCTT1 a.tttTree = leafSummary a.tttTree) ∧
    -- (4) Exact minimal causal replay bound (Law 3 coupled to `a.cachedHits`)
    ((∀ (uses : Nat → Nat → Prop) (root : Nat → Prop),
        let hit : Nat → Prop := fun v => a.cachedHits.contains v = true
        CausalPlan uses hit root (CausalNeed uses hit root) ∧
        ∀ work, CausalPlan uses hit root work → ∀ v, CausalNeed uses hit root v → work v) ∧
     (∀ (w : Nat → Nat) (vs : List Nat) (needB workB : Nat → Bool),
        (∀ v ∈ vs, needB v = true → workB v = true) →
        listWeight w (vs.filter needB) ≤ listWeight w (vs.filter workB)) ∧
     (∀ probeId cost, a.cachedHits.contains probeId = true →
        (v3HotStep a (.active_probe probeId cost)).replayedWork = a.replayedWork)) ∧
    -- (5) Exact `294`-bit / `MW-E5` wrap-free deterministic reduction contract (Law 5)
    ((int64MinVal ≤ a.cachedShardSum ∧ a.cachedShardSum ≤ int64MaxVal) ∧
     (2 ^ 293 < 72000 * ((2 ^ 24 - 1) * 2 ^ 253) ∧
      2 * 65536 * ((2 ^ 24 - 1) * 2 ^ 253) + 5 ≤ 2 ^ 294) ∧
     (∀ (m : Nat) (x y : Option Int),
        cyclicMerge (cyclicEncode m x) (cyclicEncode m y) = cyclicEncode m (exactOptAdd x y))) ∧
    -- (6) Authenticated `epoch.hwm` + External Monotonic Witness Anti-Rollback (Wall F3)
    (a.localHwm.hwmMacValid = true ∧
     a.localHwm.hwmEpoch = a.localEpoch ∧
     (∀ w, a.extWitness = some w →
        w.extSigValid = true ∧
        w.extEpoch ≤ a.localEpoch ∧
        (∀ oldEpoch oldTip,
          (oldEpoch < w.extEpoch ∨ (oldEpoch = w.extEpoch ∧ oldTip ≠ w.extTip)) →
          verifyV3Anchor oldEpoch oldTip (some w) = .rejectRollback) ∧
        (∀ t2 : List V3Event, ∃ w', (t2.foldl v3HotStep a).extWitness = some w' ∧ w.extEpoch ≤ w'.extEpoch))) := by
  have hStep : ∀ {x y e x'}, V3Rep x y → v3Next x e x' → V3Rep x' (v3ColdStep y e) := by
    intro x y e x' hr hne
    rw [show x' = v3HotStep x e from hne]
    exact v3_step_preserves_rep e hr
  obtain ⟨hRep, hFold, hObs⟩ :=
    refines_trace (next := v3Next) (coldStep := v3ColdStep)
      V3Rep observe reference v3_rep_base hStep (fun hr => v3_rep_implies_obs_eq hr) run
  refine ⟨hRep, ⟨hFold, hObs⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) Sticky C* tombstone permanence & zero resurrection
    refine ⟨hRep.noTombInLive, ?_⟩
    intro sid hTomb
    exact ⟨sticky_cstar_blocks_resurrection_enroll a sid hTomb,
           fun t2 => tombstone_permanent_along_trace a t2 sid hTomb⟩
  · -- (3) SAFETY-lane & CTT1 leaf-veto monotone dominance
    refine ⟨?_, ctt1_wellformed_summary_refines a.tttTree hRep.wfTTT⟩
    intro hVeto q
    have hHotDeny : observe a q = .deny := by
      unfold observe
      have hLeafEq : (projectCTT1 a.tttTree).veto = leafVeto a.tttTree :=
        ctt1_wellformed_veto_refines a.tttTree hRep.wfTTT
      rcases hVeto with hSafe | hLeaf
      · have hCond : (a.cachedSafetyCount > 0 || (projectCTT1 a.tttTree).veto > 0) = true := by
          simp [hSafe]
        simp [hCond]
      · have hRoot : (projectCTT1 a.tttTree).veto > 0 := by omega
        have hCond : (a.cachedSafetyCount > 0 || (projectCTT1 a.tttTree).veto > 0) = true := by
          simp [hRoot]
        simp [hCond]
    exact ⟨hHotDeny, (hObs q).symm.trans hHotDeny⟩
  · -- (4) Law 3 minimal causal replay bound
    refine ⟨fun uses root => law3_least_causal_plan uses (fun v => a.cachedHits.contains v = true) root,
            law3_weighted_replay_lower_bound, ?_⟩
    intro probeId cost hHit
    dsimp only [v3HotStep]
    rw [hHit]
    rfl
  · -- (5) Law 5 MW-E5 wrap-freedom + 294-bit sharp bounds + cyclic homomorphism
    have hShB := sumShards_bounds a.liveSkills hRep.shardDigBound
    have hEqSum : a.cachedShardSum = sumShards a.liveSkills := by
      rw [hRep.eqShardCache, hRep.eqLive]
    have hWrap := mwe5_65536_leaves_wrap_free
      (a.liveSkills.length : Int) a.cachedShardSum
      (Int.natCast_nonneg _) hRep.shardLenBound
      (by rw [hEqSum]; exact hShB.1)
      (by rw [hEqSum]; exact hShB.2)
    exact ⟨hWrap, law5_294bit_sharp_bounds, cyclic_merge_hom⟩
  · -- (6) Wall F3 authenticated HWM + External Monotonic Witness Anti-Rollback
    refine ⟨hRep.hwmValid, hRep.hwmEpochEq, ?_⟩
    intro w hw
    obtain ⟨hSig, hLe⟩ := hRep.extValidBound w hw
    refine ⟨hSig, hLe, ?_, ?_⟩
    · intro oldEpoch oldTip hRoll
      exact v3_anchor_strict_rollback_detection oldEpoch oldTip w hSig hRoll
    · intro t2
      exact ext_witness_monotone_along_trace a t2 w.extEpoch ⟨w, hw, Nat.le_refl _⟩

/-! ## Part VIII: Concrete Multi-Step Nontrivial Non-Vacuity Witness (All 7 Transitions!) -/

/-- Multi-step trace exercising ALL SEVEN v3.0 transitions (`enroll`, `stream_event`, `active_probe`,
    `excise`, `sleep_consolidate`, `wal_commit`, `anchor_publish`), including sticky tombstone
    resurrection refusal, cache hit (0 cost) vs post-excision miss (+40 cost), single-shot nonce
    replay refusal, and 2-epoch external witness advancement. -/
def v3WitnessTraceOpen : List V3Event :=
  [ .enroll 1 .content 100 17,
    .enroll 2 .format 250 (-5),
    .stream_event 0 { gramSum := 10, crossSum := 5, veto := 0, state := false, windowW := 2 },
    .active_probe 1 40,
    .active_probe 1 40,
    .excise 1,
    .enroll 1 .content 999 99,
    .active_probe 1 40,
    .sleep_consolidate 2 true 77,
    .sleep_consolidate 2 true 77,
    .enroll 3 .content 60 12,
    .wal_commit 101,
    .anchor_publish,
    .wal_commit 202,
    .anchor_publish ]

/-- Vetoed branch extending `v3WitnessTraceOpen` with a `SAFETY`-lane skill enrollment. -/
def v3WitnessTraceVeto : List V3Event :=
  v3WitnessTraceOpen ++ [ .enroll 99 .safety 1 1 ]

/-- Concrete Non-Vacuity Witness Theorem:
    Proves `V3Rep` is genuinely inhabited on BOTH an open `.serve` trace and a vetoed `.deny` trace
    built from ALL 7 transitions, where:
      - Hot and cold readouts agree on `(3, 3)` returning `.serve 343 true 60 12 250` (every hot cache
        actively contributes: `(5 + 2) * 3 + 60 + 12 + 250 = 343`!),
      - Excised skill `1` stays dead (`isLive = false`) despite the resurrection `enroll 1` retry,
      - Replay work is exactly `80` (`40` initial miss + `0` cache hit + `40` post-excision miss),
      - Nonce `77` replay does NOT double-consolidate (`sleepCycle = 1`, `consolidatedSum = 250`),
      - External witness stands at epoch `2` and rejects rollback to epoch `1` with `.rejectRollback`,
      - Extending with `SAFETY`-lane skill `99` forces BOTH `observe` and `reference` to `.deny`! -/
theorem jubilee_v3_master_non_vacuous_witness :
    let aOpen := v3WitnessTraceOpen.foldl v3HotStep v3HotInit
    let hOpen := v3WitnessTraceOpen.foldl v3ColdStep v3ColdInit
    let aVeto := v3WitnessTraceVeto.foldl v3HotStep v3HotInit
    let hVeto := v3WitnessTraceVeto.foldl v3ColdStep v3ColdInit
    V3Rep aOpen hOpen ∧
    V3Rep aVeto hVeto ∧
    observe aOpen ⟨3, 3⟩ = .serve 343 true 60 12 250 ∧
    reference hOpen ⟨3, 3⟩ = .serve 343 true 60 12 250 ∧
    observe aOpen ⟨3, 1⟩ = .serve 343 false 60 12 250 ∧
    aOpen.replayedWork = 80 ∧
    aOpen.sleepCycle = 1 ∧
    aOpen.localEpoch = 2 ∧
    verifyV3Anchor 1 0 aOpen.extWitness = .rejectRollback ∧
    observe aVeto ⟨3, 3⟩ = .deny ∧
    reference hVeto ⟨3, 3⟩ = .deny := by
  have runOpen := runs_of_det_trace v3HotStep v3ColdStep v3HotInit v3ColdInit v3WitnessTraceOpen
  have runVeto := runs_of_det_trace v3HotStep v3ColdStep v3HotInit v3ColdInit v3WitnessTraceVeto
  have capOpen := jubilee_v3_master_reachable_capstone runOpen
  have capVeto := jubilee_v3_master_reachable_capstone runVeto
  exact ⟨capOpen.1, capVeto.1, by decide, by decide, by decide, by decide, by decide, by decide,
         by decide, by decide, by decide⟩

end JubileeV3Capstone

#print axioms JubileeV3Capstone.refines_trace
#print axioms JubileeV3Capstone.runs_of_det_trace
#print axioms JubileeV3Capstone.ctt1_wellformed_summary_refines
#print axioms JubileeV3Capstone.mwe5_65536_leaves_wrap_free
#print axioms JubileeV3Capstone.cyclic_merge_hom
#print axioms JubileeV3Capstone.law5_294bit_sharp_bounds
#print axioms JubileeV3Capstone.law3_least_causal_plan
#print axioms JubileeV3Capstone.law3_weighted_replay_lower_bound
#print axioms JubileeV3Capstone.v3_anchor_strict_rollback_detection
#print axioms JubileeV3Capstone.v3_step_preserves_rep
#print axioms JubileeV3Capstone.tombstone_permanent_along_trace
#print axioms JubileeV3Capstone.ext_witness_monotone_along_trace
#print axioms JubileeV3Capstone.excise_invalidates_cache_forces_replay
#print axioms JubileeV3Capstone.sleep_consolidate_single_shot_nonce_blocks_replay
#print axioms JubileeV3Capstone.jubilee_v3_master_reachable_capstone
#print axioms JubileeV3Capstone.jubilee_v3_master_non_vacuous_witness
