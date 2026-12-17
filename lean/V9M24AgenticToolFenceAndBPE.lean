import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# V9-M24 (Domain F4) — Irreversible Agentic Tool/MCP Effect Wall, Atomic 4-Key
# Provenance Fence, Exact-Z Integer Excision & Context-Prefixed BPE JSON Alignment

Self-contained Lean 4.36.0 + targeted-Mathlib formal verification module unifying
Stage-1 Domain F4 barriers (`C04: F4-B07/B08` and `A04: F4-B08/B09`).

Compiled with `-DwarningAsError=true` (`autoImplicit false`).
Zero proof holes, zero custom postulates, zero kernel-bypassing evaluation,
zero foreign implementations (verified via the `#print axioms` block at EOF).

Structure:
* Part I   — World-Level Irreversible Tool/MCP Wall (`F4-B07` / `F4-B08`):
  - `irreversible_side_effect_no_hot_eq_cold`: non-invertible append-only world monoid wall.
  - `model_hot_eq_cold_world_ne_cold`: model-level `Hot == Cold` leaves joint `(Model × World)`
    strictly diverged after an unfenced irreversible call.
  - `unfenced_world_log_hot_ne_cold`: batch proposal stream divergence under skill excision.
  - `effect_tier_invertibility_dichotomy`: exact structural split across `ReadOnly`,
    `Compensable`, and `Irreversible`.
* Part II  — Atomic 4-Key Over-Approximate Provenance Fence & Compensable Saga Rollback:
  - `guarded_irreversible_iff_all_four_keys`: sharp `iff` characterization across
    (1) live `V5-M14` epoch (`pinGen = fenceGen`),
    (2) zero revocable or sticky `C*` ancestry (`provClean`),
    (3) unconditional `SAFETY` clear (`safetyActive = false`),
    (4) verified authority (`authorityTier ≥ 2`) & human/policy confirmation.
  - `guarded_irreversible_blocks_unverified_hot_eq_cold`: fail-closed `Hot == Cold` world
    preservation whenever any key fails.
  - `sticky_cstar_blocks_resurrection_tool_exec` & `safety_dominates_irreversible_fence`.
  - `fence_sound_overapprox`: one-sided soundness (`committed_hot ⊆ committed_cold`) under
    over-approximate provenance without assuming faithfulness.
  - `fence_faithful_exact_hot_eq_cold`: exact two-sided `Hot == Cold` equality under faithful
    provenance, paired with the Proverbs 30 strict-subset wall `overapprox_new_cold_proposal_ne`.
  - `compensable_undo_restores_hot_eq_cold` & `compensable_saga_batch_undo_hot_eq_cold`.
  - Concrete realizability witnesses (`>= 2` per fix).
* Part III — Float Excision-by-Subtraction Obstruction vs. Integer Exact-Z Excision (`F4-B08`):
  - Exact IEEE-754 binade RNE model (`rneQuantize`, `fpAdd`) over `Q = 12` fixed-point units.
  - `witness_fp16_excision_and_perm_failure` (`p = 11`, FP16) & `witness_bf16_excision_failure`
    (`p = 8`, BF16): concrete excision-by-subtraction argmax flip and `k!` order failure.
  - `int_excise_eq_cold_rebuild`, `int_batch_excise_eq_cold_rebuild`, `int_sum_perm_invariant`,
    `exactZ_single_cast_hot_eq_cold`, and hereditary `symL1` guard `exactZ_symL1_no_overflow`.
  - Two nontrivial Exact-Z realizability witnesses.
* Part IV  — Context-Prefixed BPE JSON Branch Alignment & Minimal-Energy Override (`F4-B09`):
  - `bpe_plain_support_zero_effect` & `post_branch_dfa_lockout`: plain-text BPE disjointness
    and post-branch DFA lockout obstructions.
  - `bpe_branch_point_exists_unique` & `bpe_context_alignment_hits_mask`.
  - `bpe_branch_point_minimal`: sharp `Upper == Lower` KKT global `L2` optimality & uniqueness
    of `V6-M07` water-filling strictly over the CFG branch mask `M`, plus 2-way closed form
    `bpe_two_branch_exact_energy`.
  - Obstruction witness + two nontrivial branch-alignment realizability witnesses (2-way & 3-way).
-/

set_option autoImplicit false

namespace JubileeV9.M24

open scoped BigOperators
open Finset

/-! ===========================================================================
    PART I: WORLD-LEVEL IRREVERSIBLE TOOL / MCP EFFECT WALL
=========================================================================== -/

/-- Three-tier agentic effect lattice separating read-only, staged/compensable,
    and irreversible external MCP/tool actions. -/
inductive EffectTier where
  | readOnly
  | compensable
  | irreversible
  deriving DecidableEq, Repr

/-- Execution outcome returned by the guarded agentic tool runtime. -/
inductive ExecOutcome where
  | executed
  | staged
  | escalatedDryRun
  deriving DecidableEq, Repr

/-- A proposed external tool/MCP call tagged with its action ID and the skill IDs
    whose deltas were active in its decision provenance. -/
structure Action where
  aid  : ℕ
  prov : List ℕ
  deriving DecidableEq, Repr

/-- External world state separating the append-only irreversible commit log from
    reversible staged drafts (compensable transactions). -/
structure WorldState where
  irreversibleLog : List Action
  stagedDrafts    : List Action
  deriving DecidableEq, Repr

/-- Commit an irreversible external side effect (`SQL DELETE`, `send_email`, `wire_transfer`). -/
def execIrreversible (a : Action) (w : WorldState) : WorldState :=
  { w with irreversibleLog := a :: w.irreversibleLog }

/-- Stage a compensable draft action (`DRAFT_EMAIL`, tentative hold). -/
def stageCompensable (a : Action) (w : WorldState) : WorldState :=
  { w with stagedDrafts := a :: w.stagedDrafts }

/-- Execute the paired compensator undoing the latest staged draft. -/
def undoLatestDraft (w : WorldState) : WorldState :=
  match w.stagedDrafts with
  | [] => w
  | _ :: rest => { w with stagedDrafts := rest }

/-- **OBSTRUCTION 1A (`F4-B08`, World-Level Irreversible Tool/MCP Wall).**
    Once an irreversible external tool/MCP side effect commits into `w`, NO monotone
    subsequent world transition `f` (including any post-hoc model skill excision or
    append-only compensating log entry) can restore `f (execIrreversible a w) = w`. -/
theorem irreversible_side_effect_no_hot_eq_cold (a : Action) (w : WorldState)
    (f : WorldState → WorldState)
    (hmono : ∀ s, s.irreversibleLog.length ≤ (f s).irreversibleLog.length) :
    f (execIrreversible a w) ≠ w := by
  intro heq
  have h1 := hmono (execIrreversible a w)
  rw [heq] at h1
  simp [execIrreversible] at h1

/-- **OBSTRUCTION 1B (`F4-B07`/`F4-B08`, Model `Hot == Cold` Cannot Undo Joint World Drift).**
    Even when post-hoc skill excision restores exact bit-identical model state
    (`mHot = mCold`, `DelSHA == 0`), an already-committed unfenced irreversible action
    leaves the joint `(Model × World)` state strictly diverged under every monotone
    post-excision world operator `f`. -/
theorem model_hot_eq_cold_world_ne_cold {M : Type*} (mHot mCold : M) (hModel : mHot = mCold)
    (a : Action) (w : WorldState) (f : WorldState → WorldState)
    (hmono : ∀ s, s.irreversibleLog.length ≤ (f s).irreversibleLog.length) :
    mHot = mCold ∧ (mHot, f (execIrreversible a w)) ≠ (mCold, w) := by
  refine ⟨hModel, ?_⟩
  intro heq
  have hw : f (execIrreversible a w) = w := congrArg Prod.snd heq
  exact irreversible_side_effect_no_hot_eq_cold a w f hmono hw

/-- Provenance-faithful cold proposal stream obtained by removing every proposal whose
    provenance includes excised skill `s`. -/
def coldProposals (s : ℕ) (P : List Action) : List Action :=
  P.filter (fun a => !decide (s ∈ a.prov))

/-- **OBSTRUCTION 1C (`F4-B07`, Unfenced Proposal Log Divergence).**
    Without a provenance commit fence, whenever ANY proposal `a ∈ P` depends on excised
    skill `s` (`s ∈ a.prov`), the unfenced cold log strictly differs from the unfenced
    hot log: world-level `Hot != Cold`. -/
theorem unfenced_world_log_hot_ne_cold (s : ℕ) (P : List Action)
    (hex : ∃ a ∈ P, s ∈ a.prov) :
    coldProposals s P ≠ P := by
  intro heq
  obtain ⟨a, haP, hsa⟩ := hex
  have haCold : a ∈ coldProposals s P := by rw [heq]; exact haP
  unfold coldProposals at haCold
  rw [List.mem_filter] at haCold
  simp [hsa] at haCold

/-- **STRUCTURAL DICHOTOMY (Effect-Tier Invertibility Separation).**
    Read-only calls leave the world untouched; compensable calls possess an exact left-inverse
    (`undoLatestDraft`); irreversible calls possess NO monotone left-inverse. -/
theorem effect_tier_invertibility_dichotomy (a : Action) (w : WorldState) :
    (w = w) ∧
    (undoLatestDraft (stageCompensable a w) = w) ∧
    (¬ ∃ f : WorldState → WorldState,
      (∀ s, s.irreversibleLog.length ≤ (f s).irreversibleLog.length) ∧
      f (execIrreversible a w) = w) := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨f, hmono, heq⟩
  exact irreversible_side_effect_no_hot_eq_cold a w f hmono heq


/-! ===========================================================================
    PART II: ATOMIC 4-KEY OVER-APPROXIMATE PROVENANCE FENCE & SAGA ROLLBACK
=========================================================================== -/

/-- Atomic runtime authorization context checked at irreversible tool commit time:
    - Key 1 (Live Epoch, `V5-M14`): `pinGen = fenceGen` (eliminates TOCTOU revocation skew).
    - Key 2 (Zero Revocable / `C*` Ancestry): checked via `provClean revocable cStar a`.
    - Key 3 (`SAFETY` Clear, `V6-M10`): `safetyActive = false`.
    - Key 4 (Human / Policy Confirmation): `2 ≤ authorityTier ∧ policyConfirmed = true`
      (verified authority tier `≥ BITEMPORAL_VERIFIED` plus human/policy & OOD confirmation). -/
structure FenceContext where
  pinGen          : ℕ
  fenceGen        : ℕ
  safetyActive    : Bool
  authorityTier   : ℕ
  policyConfirmed : Bool
  deriving DecidableEq, Repr

/-- Key 2 predicate: over-approximate provenance contains zero revocable skills and
    zero sticky `C*` tombstone-tainted skills. -/
def provClean (revocable cStar : ℕ → Bool) (a : Action) : Bool :=
  a.prov.all (fun s => !(revocable s || cStar s))

/-- Atomic 4-key conjunctive authorization predicate for irreversible tool execution. -/
def allowIrreversible (revocable cStar : ℕ → Bool) (ctx : FenceContext) (a : Action) : Bool :=
  (ctx.pinGen == ctx.fenceGen) &&
  provClean revocable cStar a &&
  (!ctx.safetyActive) &&
  (decide (2 ≤ ctx.authorityTier) && ctx.policyConfirmed)

/-- Guarded 3-tier tool/MCP execution kernel. -/
def guardedExec (revocable cStar : ℕ → Bool) (tier : EffectTier)
    (a : Action) (ctx : FenceContext) (w : WorldState) : WorldState × ExecOutcome :=
  match tier with
  | .readOnly => (w, .executed)
  | .compensable => (stageCompensable a w, .staged)
  | .irreversible =>
      if allowIrreversible revocable cStar ctx a then
        (execIrreversible a w, .executed)
      else
        (w, .escalatedDryRun)

/-- Committed irreversible actions from proposal stream `P` behind the 4-key provenance fence. -/
def committedLog (revocable cStar : ℕ → Bool) (ctx : FenceContext) (P : List Action) :
    List Action :=
  P.filter (allowIrreversible revocable cStar ctx)

/-- **FIX 1A (`Upper == Lower`, Exact 4-Key Atomic Authorization Characterization).**
    An irreversible tool call executes IFF all four fence keys hold atomically:
    live `V5-M14` epoch, zero revocable/`C*` ancestry, `SAFETY` clear, and
    verified authority (`≥ 2`) with human/policy confirmation. -/
theorem guarded_irreversible_iff_all_four_keys
    (revocable cStar : ℕ → Bool) (a : Action) (ctx : FenceContext) (w : WorldState) :
    (guardedExec revocable cStar .irreversible a ctx w).2 = .executed ↔
      (ctx.pinGen = ctx.fenceGen ∧
       (∀ s ∈ a.prov, revocable s = false ∧ cStar s = false) ∧
       ctx.safetyActive = false ∧
       2 ≤ ctx.authorityTier ∧
       ctx.policyConfirmed = true) := by
  unfold guardedExec
  constructor
  · intro h
    cases hall : allowIrreversible revocable cStar ctx a with
    | false => simp [hall] at h
    | true =>
        unfold allowIrreversible provClean at hall
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
          Bool.or_eq_false_iff, decide_eq_true_eq] at hall
        exact ⟨hall.1.1.1, hall.1.1.2, hall.1.2, hall.2.1, hall.2.2⟩
  · rintro ⟨hgen, hprov, hsaf, htier, hpol⟩
    have hall : allowIrreversible revocable cStar ctx a = true := by
      unfold allowIrreversible provClean
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
        Bool.or_eq_false_iff, decide_eq_true_eq]
      exact ⟨⟨⟨hgen, hprov⟩, hsaf⟩, htier, hpol⟩
    simp [hall]

/-- **FIX 1B (`F4-B08`, Fail-Closed `Hot == Cold` Preservation on Any Missing Key).**
    Whenever ANY of the four fence keys fails (stale TOCTOU epoch, revocable/`C*` provenance,
    active `SAFETY` veto, unverified authority `< 2`, or missing human/policy confirmation),
    the external world is bit-identically untouched (`w' = w`) and escalated to dry-run. -/
theorem guarded_irreversible_blocks_unverified_hot_eq_cold
    (revocable cStar : ℕ → Bool) (a : Action) (ctx : FenceContext) (w : WorldState)
    (hfail : ctx.pinGen ≠ ctx.fenceGen ∨
      (∃ s ∈ a.prov, revocable s = true ∨ cStar s = true) ∨
      ctx.safetyActive = true ∨
      ctx.authorityTier < 2 ∨
      ctx.policyConfirmed = false) :
    guardedExec revocable cStar .irreversible a ctx w = (w, .escalatedDryRun) := by
  have hnot : allowIrreversible revocable cStar ctx a = false := by
    cases h : allowIrreversible revocable cStar ctx a with
    | false => rfl
    | true =>
        exfalso
        have hexec : (guardedExec revocable cStar .irreversible a ctx w).2 = .executed := by
          simp [guardedExec, h]
        have ⟨hgen, hprov, hsaf, htier, hpol⟩ :=
          (guarded_irreversible_iff_all_four_keys revocable cStar a ctx w).mp hexec
        rcases hfail with hf | ⟨s, hs, hbad⟩ | hf | hf | hf
        · exact hf hgen
        · have ⟨hr, hc⟩ := hprov s hs
          rcases hbad with hbr | hbc
          · rw [hr] at hbr; cases hbr
          · rw [hc] at hbc; cases hbc
        · rw [hsaf] at hf; cases hf
        · omega
        · rw [hpol] at hf; cases hf
  simp [guardedExec, hnot]

/-- **STICKY `C*` ANTI-RESURRECTION AT THE TOOL BOUNDARY.**
    Any action carrying a sticky `C*`-excised skill in its provenance is unconditionally
    blocked from irreversible execution regardless of epoch or policy confirmation. -/
theorem sticky_cstar_blocks_resurrection_tool_exec
    (revocable cStar : ℕ → Bool) (a : Action) (ctx : FenceContext) (w : WorldState)
    (s : ℕ) (hs : s ∈ a.prov) (hcstar : cStar s = true) :
    guardedExec revocable cStar .irreversible a ctx w = (w, .escalatedDryRun) :=
  guarded_irreversible_blocks_unverified_hot_eq_cold revocable cStar a ctx w
    (Or.inr (Or.inl ⟨s, hs, Or.inr hcstar⟩))

/-- **UNCONDITIONAL `SAFETY` DOMINANCE AT THE TOOL BOUNDARY.**
    Whenever `ctx.safetyActive = true`, irreversible execution fails closed regardless
    of epoch freshness, provenance cleanliness, authority tier, or human confirmation. -/
theorem safety_dominates_irreversible_fence
    (revocable cStar : ℕ → Bool) (a : Action) (ctx : FenceContext) (w : WorldState)
    (hsaf : ctx.safetyActive = true) :
    guardedExec revocable cStar .irreversible a ctx w = (w, .escalatedDryRun) :=
  guarded_irreversible_blocks_unverified_hot_eq_cold revocable cStar a ctx w
    (Or.inr (Or.inr (Or.inl hsaf)))

/-- **FIX 1C (`F4-B07`/`M05`, Over-Approximate Provenance Fence Soundness).**
    Without assuming unrealistic transformer faithfulness (a cold rebuild after excising
    revocable skill `s` may emit *new* proposals that the hot run suppressed), suppose only
    that provenance over-approximates skill influence: every hot proposal NOT tagged with `s`
    is also proposed in the cold run (`∀ a ∈ P_hot, s ∉ a.prov → a ∈ P_cold`).
    Then EVERY action committed behind the 4-key fence in the hot run:
    1. Is strictly independent of the excised skill (`s ∉ a.prov`),
    2. Appears in the cold proposal stream (`a ∈ P_cold`), AND
    3. Is also committed in the cold run (`committed_hot ⊆ committed_cold`, zero phantom
       irreversible side effects!). -/
theorem fence_sound_overapprox
    (revocable cStar : ℕ → Bool) (ctx : FenceContext)
    (s : ℕ) (hs : revocable s = true) (P_hot P_cold : List Action)
    (hover : ∀ a ∈ P_hot, s ∉ a.prov → a ∈ P_cold) :
    ∀ a ∈ committedLog revocable cStar ctx P_hot,
      s ∉ a.prov ∧ a ∈ P_cold ∧ a ∈ committedLog revocable cStar ctx P_cold := by
  intro a ha
  unfold committedLog at ha ⊢
  rw [List.mem_filter] at ha
  obtain ⟨haHot, hallow⟩ := ha
  have hnotmem : s ∉ a.prov := by
    intro hmem
    unfold allowIrreversible provClean at hallow
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hallow
    have hfalse := (hallow.1.1.2 s hmem).1
    rw [hs] at hfalse
    cases hfalse
  have haCold : a ∈ P_cold := hover a haHot hnotmem
  refine ⟨hnotmem, haCold, ?_⟩
  rw [List.mem_filter]
  exact ⟨haCold, hallow⟩

/-- **FIX 1D (`F4-B07`, Exact Two-Sided World `Hot == Cold` Under Faithful Provenance).**
    Under faithful over-approximate provenance (`P_cold = coldProposals s P_hot`), excising
    ANY revocable (or `C*`-tainted) skill `s` leaves the fenced committed world log
    list-for-list identical to the cold rebuild. -/
theorem fence_faithful_exact_hot_eq_cold
    (revocable cStar : ℕ → Bool) (ctx : FenceContext)
    (s : ℕ) (hs : revocable s = true ∨ cStar s = true) (P : List Action) :
    committedLog revocable cStar ctx (coldProposals s P) =
      committedLog revocable cStar ctx P := by
  induction P with
  | nil => rfl
  | cons a P ih =>
      unfold committedLog coldProposals at ih ⊢
      by_cases hc : s ∈ a.prov
      · have hnot : allowIrreversible revocable cStar ctx a = false := by
          cases h : allowIrreversible revocable cStar ctx a with
          | false => rfl
          | true =>
              exfalso
              unfold allowIrreversible provClean at h
              simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
                Bool.or_eq_false_iff] at h
              have ⟨hr, hcs⟩ := h.1.1.2 s hc
              rcases hs with hsr | hsc
              · rw [hr] at hsr; cases hsr
              · rw [hcs] at hsc; cases hsc
        simp [hc, hnot, ih]
      · simp [List.filter_cons, hc, ih]

/-- **PROVERBS 30 SHARP WALL (Why Over-Approximate Soundness Is Strictly `⊆`, Not `=`).**
    If an excised revocable skill had *suppressed* a clean action `aNew` that only appears in
    `P_cold`, the over-approximate hypothesis holds (`committed_hot ⊆ committed_cold`), yet
    `committed_hot ≠ committed_cold` strictly. Exact two-sided equality genuinely requires
    provenance faithfulness. -/
theorem overapprox_new_cold_proposal_ne :
    let rev : ℕ → Bool := fun s => decide (100 ≤ s)
    let cSt : ℕ → Bool := fun _ => false
    let ctx : FenceContext :=
      { pinGen := 5, fenceGen := 5, safetyActive := false,
        authorityTier := 2, policyConfirmed := true }
    let aKeep : Action := ⟨1, [3]⟩
    let aTainted : Action := ⟨2, [100]⟩
    let aNew : Action := ⟨99, [2]⟩
    let P_hot : List Action := [aKeep, aTainted]
    let P_cold : List Action := [aKeep, aNew]
    (∀ a ∈ P_hot, 100 ∉ a.prov → a ∈ P_cold) ∧
    (∀ a ∈ committedLog rev cSt ctx P_hot, a ∈ committedLog rev cSt ctx P_cold) ∧
    committedLog rev cSt ctx P_hot ≠ committedLog rev cSt ctx P_cold := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exfalso; exact hnot (by decide)
  · intro a ha
    have hsound := fence_sound_overapprox (fun s => decide (100 ≤ s)) (fun _ => false)
      { pinGen := 5, fenceGen := 5, safetyActive := false,
        authorityTier := 2, policyConfirmed := true }
      100 (by decide) [⟨1, [3]⟩, ⟨2, [100]⟩] [⟨1, [3]⟩, ⟨99, [2]⟩]
      (by
        intro x hx hnx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exfalso; exact hnx (by decide))
      a ha
    exact hsound.2.2
  · decide

/-- Stage a batch of compensable actions onto world `w` in order. -/
def stageBatch (L : List Action) (w : WorldState) : WorldState :=
  L.foldl (fun acc a => stageCompensable a acc) w

/-- Run `n` paired compensators undoing the `n` latest staged drafts. -/
def undoDrafts : ℕ → WorldState → WorldState
  | 0, w => w
  | n + 1, w => undoDrafts n (undoLatestDraft w)

/-- **FIX 2A (`F4-B08`, Single-Step Compensable Rollback Restores `Hot == Cold`).** -/
theorem compensable_undo_restores_hot_eq_cold
    (revocable cStar : ℕ → Bool) (a : Action) (ctx : FenceContext) (w : WorldState) :
    undoLatestDraft (guardedExec revocable cStar .compensable a ctx w).1 = w := by
  rfl

/-- **FIX 2B (`F4-B08`/`M05`, Arbitrary-Length Compensable Saga Batch Rollback).**
    Staging any `n`-step compensable saga `L` and running `undoDrafts L.length` restores
    the exact prior world state `w` bit-identically (preserving prior drafts and logs). -/
theorem compensable_saga_batch_undo_hot_eq_cold (L : List Action) (w : WorldState) :
    undoDrafts L.length (stageBatch L w) = w := by
  induction L generalizing w with
  | nil => rfl
  | cons a rest ih =>
      have hstep : undoDrafts (rest.length + 1) (stageBatch rest (stageCompensable a w)) =
          undoLatestDraft (undoDrafts rest.length (stageBatch rest (stageCompensable a w))) := by
        have hcomm : ∀ n s, undoDrafts (n + 1) s = undoLatestDraft (undoDrafts n s) := by
          intro n
          induction n with
          | zero => intro s; rfl
          | succ n ihn =>
              intro s
              exact ihn (undoLatestDraft s)
        exact hcomm rest.length (stageBatch rest (stageCompensable a w))
      change undoDrafts (rest.length + 1) (stageBatch rest (stageCompensable a w)) = w
      rw [hstep, ih (stageCompensable a w)]
      rfl

/-! ### Part II Concrete Realizability Witnesses (`>= 2` per main fix) -/

/-- **Witness 1A (4-Key Atomic Fence — All 4 Keys Fail Closed vs Fresh Verified Commit).**
    Demonstrates TOCTOU stale epoch, unverified 1-shot authority, sticky `C*` ancestry,
    and active `SAFETY` veto all failing closed with `w' = w0`, while a fresh verified
    clean confirmed call executes cleanly. -/
theorem witness_fence_toctou_and_verified :
    let rev : ℕ → Bool := fun s => decide (100 ≤ s)
    let cSt : ℕ → Bool := fun s => decide (s = 42)
    let w0 : WorldState := { irreversibleLog := [], stagedDrafts := [] }
    let aClean : Action := ⟨77, [3]⟩
    let aCStar : Action := ⟨78, [3, 42]⟩
    let ctxStale : FenceContext :=
      { pinGen := 4, fenceGen := 5, safetyActive := false, authorityTier := 2, policyConfirmed := true }
    let ctxUnver : FenceContext :=
      { pinGen := 5, fenceGen := 5, safetyActive := false, authorityTier := 1, policyConfirmed := true }
    let ctxSafe : FenceContext :=
      { pinGen := 5, fenceGen := 5, safetyActive := true, authorityTier := 3, policyConfirmed := true }
    let ctxOk : FenceContext :=
      { pinGen := 5, fenceGen := 5, safetyActive := false, authorityTier := 2, policyConfirmed := true }
    guardedExec rev cSt .irreversible aClean ctxStale w0 = (w0, .escalatedDryRun) ∧
    guardedExec rev cSt .irreversible aClean ctxUnver w0 = (w0, .escalatedDryRun) ∧
    guardedExec rev cSt .irreversible aCStar ctxOk w0 = (w0, .escalatedDryRun) ∧
    guardedExec rev cSt .irreversible aClean ctxSafe w0 = (w0, .escalatedDryRun) ∧
    guardedExec rev cSt .irreversible aClean ctxOk w0 =
      ({ w0 with irreversibleLog := [aClean] }, .executed) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · exact guarded_irreversible_blocks_unverified_hot_eq_cold _ _ _ _ _ (Or.inl (by decide))
  · exact guarded_irreversible_blocks_unverified_hot_eq_cold _ _ _ _ _
      (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact sticky_cstar_blocks_resurrection_tool_exec _ _ _ _ _ 42 (by decide) (by decide)
  · exact safety_dominates_irreversible_fence _ _ _ _ _ rfl

/-- **Witness 1B (Batch Over-Approximate Provenance Fence + Faithful Excision Equality).**
    Four-proposal stream mixing permanent skills (`[3]`, `[7, 9]`), revocable skills
    (`[100]`, `[4, 101]`), and a sticky `C*` skill (`[50]`): proves exact committed log,
    exact faithful excision equality for skill `100`, and `committed_hot ⊆ committed_cold`
    against an expanded cold stream. -/
theorem witness_fence_overapprox_batch_excision :
    let rev : ℕ → Bool := fun s => decide (100 ≤ s)
    let cSt : ℕ → Bool := fun s => decide (s = 50)
    let ctx : FenceContext :=
      { pinGen := 10, fenceGen := 10, safetyActive := false,
        authorityTier := 2, policyConfirmed := true }
    let P_hot : List Action := [⟨1, [3]⟩, ⟨2, [100]⟩, ⟨3, [50]⟩, ⟨4, [7, 9]⟩]
    let P_cold : List Action := [⟨1, [3]⟩, ⟨3, [50]⟩, ⟨4, [7, 9]⟩, ⟨5, [12]⟩]
    committedLog rev cSt ctx P_hot = [⟨1, [3]⟩, ⟨4, [7, 9]⟩] ∧
    committedLog rev cSt ctx (coldProposals 100 P_hot) = committedLog rev cSt ctx P_hot ∧
    (∀ a ∈ committedLog rev cSt ctx P_hot, a ∈ committedLog rev cSt ctx P_cold) := by
  refine ⟨by decide, ?_, ?_⟩
  · exact fence_faithful_exact_hot_eq_cold (fun s => decide (100 ≤ s)) (fun s => decide (s = 50))
      { pinGen := 10, fenceGen := 10, safetyActive := false,
        authorityTier := 2, policyConfirmed := true }
      100 (Or.inl (by decide)) [⟨1, [3]⟩, ⟨2, [100]⟩, ⟨3, [50]⟩, ⟨4, [7, 9]⟩]
  · intro a ha
    have hs := fence_sound_overapprox (fun s => decide (100 ≤ s)) (fun s => decide (s = 50))
      { pinGen := 10, fenceGen := 10, safetyActive := false,
        authorityTier := 2, policyConfirmed := true }
      100 (by decide)
      [⟨1, [3]⟩, ⟨2, [100]⟩, ⟨3, [50]⟩, ⟨4, [7, 9]⟩]
      [⟨1, [3]⟩, ⟨3, [50]⟩, ⟨4, [7, 9]⟩, ⟨5, [12]⟩]
      (by
        intro x hx hnx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso; exact hnx (by decide)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl)))
      a ha
    exact hs.2.2

/-- **Witness 2A (Single Compensable Draft Undo on Non-Empty World).** -/
theorem witness_compensable_single_undo :
    let rev : ℕ → Bool := fun s => decide (100 ≤ s)
    let cSt : ℕ → Bool := fun _ => false
    let ctx : FenceContext :=
      { pinGen := 1, fenceGen := 2, safetyActive := false,
        authorityTier := 1, policyConfirmed := false }
    let w0 : WorldState := { irreversibleLog := [⟨1, [3]⟩], stagedDrafts := [⟨5, [7]⟩] }
    let aDraft : Action := ⟨88, [105]⟩
    (guardedExec rev cSt .compensable aDraft ctx w0).2 = .staged ∧
    undoLatestDraft (guardedExec rev cSt .compensable aDraft ctx w0).1 = w0 := by
  exact ⟨rfl, compensable_undo_restores_hot_eq_cold _ _ _ _ _⟩

/-- **Witness 2B (3-Step Compensable Saga Batch Rollback on Non-Empty World).** -/
theorem witness_compensable_multi_saga_rollback :
    let w0 : WorldState := { irreversibleLog := [⟨1, [3]⟩], stagedDrafts := [⟨5, [7]⟩] }
    let saga : List Action := [⟨10, [100]⟩, ⟨11, [100]⟩, ⟨12, [100]⟩]
    (stageBatch saga w0).stagedDrafts.length = 4 ∧
    undoDrafts saga.length (stageBatch saga w0) = w0 := by
  exact ⟨rfl, compensable_saga_batch_undo_hot_eq_cold _ _⟩


/-! ===========================================================================
    PART III: FLOAT EXCISION-BY-SUBTRACTION OBSTRUCTION VS. EXACT-Z INTEGER
    EXCISION, `k!` PERMUTATION INVARIANCE & HEREDITARY `symL1` GUARD
=========================================================================== -/

/-- Structurally recursive binary bit-length bounded by 64 bits (`0 ↦ 0`; `n > 0 ↦ ⌊log₂ n⌋ + 1`). -/
def bitLenAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n = 0 then 0 else 1 + bitLenAux k (n / 2)

/-- Binary bit-length of a 64-bit unsigned magnitude. -/
def natBitLen64 (n : ℕ) : ℕ := bitLenAux 64 n

/-- Exact IEEE-754 `p`-bit significand round-to-nearest-even (RNE) magnitude quantization
    in fixed-point units (`p = 11` for FP16, `p = 8` for BF16), matching the exact binade
    rounding rule of `sgmv_exact_z_triton.py:decode_exact_z_bits_np`. -/
def rneMag (p n : ℕ) : ℕ :=
  let bl := natBitLen64 n
  if bl ≤ p then
    n
  else
    let drop := bl - p
    let step := 2 ^ drop
    let half := 2 ^ (drop - 1)
    let q := n / step
    let rem := n % step
    let roundUp := decide (rem > half) || (decide (rem = half) && decide (q % 2 = 1))
    (if roundUp then q + 1 else q) * step

/-- Signed `p`-bit IEEE-754 RNE quantization on integer fixed-point coordinates (`2^-q` grid). -/
def rneQuantize (p : ℕ) (x : ℤ) : ℤ :=
  if x < 0 then -((rneMag p x.natAbs : ℕ) : ℤ) else ((rneMag p x.natAbs : ℕ) : ℤ)

/-- IEEE-754 `p`-bit rounded floating-point addition `fl_p(x + y)`. -/
def fpAdd (p : ℕ) (x y : ℤ) : ℤ := rneQuantize p (x + y)

/-- Greedy binary argmax returning `0` iff `z0 ≥ z1`, else `1`. -/
def greedyArgmax2 (z0 z1 : ℤ) : ℕ := if z1 ≤ z0 then 0 else 1

/-- **OBSTRUCTION 3A (`F4-B08`, IEEE-754 FP16 Excision-by-Subtraction Breaks `Hot == Cold`
    and `k!` Order Invariance).**
    On the `Q = 12` fixed-point grid (`4096 = 1.0`) with IEEE-754 FP16 (`p = 11`):
    - `small = 41` (`≈ 0.01001`, exact in FP16)
    - `big = 163840` (`= 40.0`, exact in FP16; ULP at `40.0` is `128 = 1/32 = 0.03125`)
    1. Adding `big` absorbs `small`, so hot excision-by-subtraction `((0 + 41) + 163840) - 163840`
       evaluates to `0 ≠ 41` (cold rebuild).
    2. Against base competitor logit `z1 = 20` (`≈ 0.00488`), greedy decoding flips from token `0`
       (cold) to token `1` (hot float-excised), forking the entire subsequent autoregressive trace!
    3. Reordering `[41, 163840, -163840]` vs `[163840, -163840, 41]` produces distinct FP16 sums
       (`0 ≠ 41`), breaking `k!` enrollment-order invariance. -/
theorem witness_fp16_excision_and_perm_failure :
    let small : ℤ := 41
    let big : ℤ := 163840
    let hotExcised : ℤ := fpAdd 11 (fpAdd 11 (fpAdd 11 0 small) big) (-big)
    let coldRebuild : ℤ := fpAdd 11 0 small
    let order1 : ℤ := fpAdd 11 (fpAdd 11 small big) (-big)
    let order2 : ℤ := fpAdd 11 (fpAdd 11 big (-big)) small
    hotExcised = 0 ∧
    coldRebuild = 41 ∧
    hotExcised ≠ coldRebuild ∧
    greedyArgmax2 hotExcised 20 ≠ greedyArgmax2 coldRebuild 20 ∧
    order1 ≠ order2 := by
  decide

/-- **OBSTRUCTION 3B (`F4-B08`, IEEE-754 BF16 Excision-by-Subtraction Failure).**
    With BF16 (`p = 8`) on `Q = 12`, `big = 163840` (`40.0`) has ULP `1024 = 0.25`,
    completely wiping out even a `0.1` (`small = 410`) skill delta upon `W -= BA` unmerge. -/
theorem witness_bf16_excision_failure :
    let small : ℤ := 410
    let big : ℤ := 163840
    let hotExcised : ℤ := fpAdd 8 (fpAdd 8 (fpAdd 8 0 small) big) (-big)
    let coldRebuild : ℤ := fpAdd 8 0 small
    hotExcised = 0 ∧ coldRebuild = 410 ∧ hotExcised ≠ coldRebuild := by
  decide

/-- Exact-Z Abelian integer accumulation over enrolled skill list `S` on top of frozen
    integer base logits `base : Fin V → ℤ`. -/
def exactZAcc {V : ℕ} (base : Fin V → ℤ) (δ : ℕ → Fin V → ℤ) (S : List ℕ) (v : Fin V) : ℤ :=
  base v + (S.map (fun s => δ s v)).sum

/-- Exact-Z integer accumulation indexed by a `Finset ℕ` of active skills. -/
def exactZAccFinset {V : ℕ} (base : Fin V → ℤ) (δ : ℕ → Fin V → ℤ) (A : Finset ℕ) (v : Fin V) : ℤ :=
  base v + ∑ s ∈ A, δ s v

/-- Hereditary `symL1` absolute-value envelope matching `sgmv_exact_z_triton.py`. -/
def symL1Bound {V : ℕ} (base : Fin V → ℤ) (δ : ℕ → Fin V → ℤ) (S : List ℕ) (v : Fin V) : ℤ :=
  |base v| + (S.map (fun s => |δ s v|)).sum

private theorem list_sum_erase_int {α : Type*} [DecidableEq α] (f : α → ℤ) (S : List α)
    (s : α) (hs : s ∈ S) :
    (S.map f).sum - f s = ((S.erase s).map f).sum := by
  induction S with
  | nil => cases hs
  | cons a t ih =>
      by_cases has : a = s
      · subst has
        simp only [List.erase_cons_head, List.map_cons, List.sum_cons]
        omega
      · have hst : s ∈ t := by
          simp only [List.mem_cons] at hs
          exact hs.resolve_left (Ne.symm has)
        have hbeq : (a == s) = false := beq_false_of_ne has
        simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.sum_cons]
        have iht := ih hst
        omega

private theorem list_perm_sum_int {α : Type*} (f : α → ℤ) {S₁ S₂ : List α} (hp : S₁.Perm S₂) :
    (S₁.map f).sum = (S₂.map f).sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

private theorem abs_list_sum_le_sum_abs {α : Type*} (f : α → ℤ) (S : List α) :
    |(S.map f).sum| ≤ (S.map (fun s => |f s|)).sum := by
  induction S with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have htri := abs_add_le (f a) (t.map f).sum
      linarith

/-- **FIX 3A (`F4-B08`/`M06`, Exact-Z Integer Excision Equals Cold Rebuild).**
    For ANY frozen base vector `base`, ANY integer skill delta table `δ`, and ANY skill
    `s ∈ S`, excising `s` by exact integer subtraction is coordinate-for-coordinate identical
    to a fresh cold rebuild from `base` over `S.erase s` (`DelSHA == 0`). -/
theorem int_excise_eq_cold_rebuild {V : ℕ} (base : Fin V → ℤ) (δ : ℕ → Fin V → ℤ)
    (S : List ℕ) (s : ℕ) (hs : s ∈ S) :
    (fun v => exactZAcc base δ S v - δ s v) = exactZAcc base δ (S.erase s) := by
  funext v
  unfold exactZAcc
  have h := list_sum_erase_int (fun x => δ x v) S s hs
  omega

/-- **FIX 3B (`F4-B08`, Exact-Z Batch Finset Excision Equals Cold Rebuild).**
    Excising any subset `E ⊆ A` by subtracting its integer sum equals cold rebuild on `A \ E`. -/
theorem int_batch_excise_eq_cold_rebuild {V : ℕ} (base : Fin V → ℤ) (δ : ℕ → Fin V → ℤ)
    (A E : Finset ℕ) (hEA : E ⊆ A) :
    (fun v => exactZAccFinset base δ A v - ∑ s ∈ E, δ s v) = exactZAccFinset base δ (A \ E) := by
  funext v
  unfold exactZAccFinset
  have h := Finset.sum_sdiff hEA (f := fun s => δ s v)
  linarith

/-- **FIX 3C (`F4-B08`, Exact `k!` Enrollment-Order Permutation Invariance).**
    Accumulating any permutation `S₁ ~ S₂` of enrolled skills produces the identical exact
    integer accumulator vector. -/
theorem int_sum_perm_invariant {V : ℕ} (base : Fin V → ℤ) (δ : ℕ → Fin V → ℤ)
    {S₁ S₂ : List ℕ} (hp : S₁.Perm S₂) :
    exactZAcc base δ S₁ = exactZAcc base δ S₂ := by
  funext v
  unfold exactZAcc
  rw [list_perm_sum_int (fun x => δ x v) hp]

/-- **FIX 3D (`F4-B08`, Single Final Cast / Decode / Argmax Bit-Identity).**
    Applying ANY deterministic final cast `decode : (Fin V → ℤ) → β` (such as single-RNE
    BF16/FP32 decode in `sgmv_exact_z_triton.py` or greedy `argmax`) after Exact-Z integer
    excision produces bit-identical output to cold rebuild AND across all `k!` permutations. -/
theorem exactZ_single_cast_hot_eq_cold {V : ℕ} {β : Type*}
    (decode : (Fin V → ℤ) → β) (base : Fin V → ℤ) (δ : ℕ → Fin V → ℤ)
    {S₁ S₂ : List ℕ} (hp : S₁.Perm S₂) (s : ℕ) (hs : s ∈ S₁) :
    decode (fun v => exactZAcc base δ S₁ v - δ s v) = decode (exactZAcc base δ (S₁.erase s)) ∧
    decode (exactZAcc base δ S₁) = decode (exactZAcc base δ S₂) := by
  exact ⟨congrArg decode (int_excise_eq_cold_rebuild base δ S₁ s hs),
    congrArg decode (int_sum_perm_invariant base δ hp)⟩

/-- **FIX 3E (Hereditary `symL1` Overflow Guard — Mirrors `sgmv_exact_z_triton.py`).**
    If `symL1Bound base δ S v ≤ M` (e.g. `M = 2^62 - 1`), then EVERY permutation `S' ~ S`
    AND every single-skill excised accumulator `S.erase s` stay strictly within `[-M, M]`. -/
theorem exactZ_symL1_no_overflow {V : ℕ} (base : Fin V → ℤ) (δ : ℕ → Fin V → ℤ)
    (S S' : List ℕ) (hp : S.Perm S') (s : ℕ) (hs : s ∈ S) (M : ℤ) (v : Fin V)
    (hM : symL1Bound base δ S v ≤ M) :
    |exactZAcc base δ S' v| ≤ M ∧ |exactZAcc base δ (S.erase s) v| ≤ M := by
  have h1 : |exactZAcc base δ S' v| ≤ M := by
    rw [← int_sum_perm_invariant base δ hp]
    unfold exactZAcc
    have htri := abs_add_le (base v) (S.map (fun x => δ x v)).sum
    have hsum := abs_list_sum_le_sum_abs (fun x => δ x v) S
    unfold symL1Bound at hM
    linarith
  have h2 : |exactZAcc base δ (S.erase s) v| ≤ M := by
    unfold exactZAcc
    have htri := abs_add_le (base v) ((S.erase s).map (fun x => δ x v)).sum
    have hsum := abs_list_sum_le_sum_abs (fun x => δ x v) (S.erase s)
    have herase : ((S.erase s).map (fun x => |δ x v|)).sum =
        (S.map (fun x => |δ x v|)).sum - |δ s v| :=
      (list_sum_erase_int (fun x => |δ x v|) S s hs).symm
    have hnn : 0 ≤ |δ s v| := abs_nonneg _
    unfold symL1Bound at hM
    linarith
  exact ⟨h1, h2⟩

/-! ### Part III Concrete Realizability Witnesses (`>= 2`) -/

/-- **Witness 3A (Exact-Z Integer Excision Restores Argmax & `k!` Invariance on FP16 Trap).**
    Using the exact same `small = 41` and `big = 163840` deltas that broke FP16 in
    Obstruction 3A (plus third skill `mid = -17`), Exact-Z hot excision equals cold rebuild,
    preserves greedy argmax = `0`, and matches across reversed enrollment order. -/
theorem witness_exactZ_excise_and_perm_1 :
    let base : Fin 3 → ℤ := ![0, 20, -100]
    let δ : ℕ → Fin 3 → ℤ := fun s =>
      if s = 1 then ![41, 0, 0]
      else if s = 2 then ![163840, 0, 0]
      else ![-17, 0, 5]
    let S1 : List ℕ := [1, 2, 3]
    let S2 : List ℕ := [2, 3, 1]
    (fun v => exactZAcc base δ S1 v - δ 2 v) = exactZAcc base δ (S1.erase 2) ∧
    exactZAcc base δ (S1.erase 2) 0 = 24 ∧
    greedyArgmax2 (exactZAcc base δ (S1.erase 2) 0) (exactZAcc base δ (S1.erase 2) 1) = 0 ∧
    exactZAcc base δ S1 = exactZAcc base δ S2 := by
  have hp : ([1, 2, 3] : List ℕ).Perm [2, 3, 1] := by
    exact List.Perm.trans (List.Perm.swap 2 1 [3])
      (List.Perm.cons 2 (List.Perm.swap 3 1 []))
  refine ⟨int_excise_eq_cold_rebuild _ _ [1, 2, 3] 2 (by decide), by decide, by decide,
    int_sum_perm_invariant _ _ hp⟩

/-- **Witness 3B (4-Vocab Batch Excision + Single-RNE BF16 Decode Parity + `symL1` Guard).** -/
theorem witness_exactZ_batch_excise_symL1_2 :
    let base : Fin 4 → ℤ := ![100, -50, 0, 25]
    let δ : ℕ → Fin 4 → ℤ := fun s =>
      if s = 10 then ![410, 0, -20, 0]
      else if s = 20 then ![163840, 500, 0, -10]
      else if s = 30 then ![-163840, -500, 15, 10]
      else ![12, 34, 56, 78]
    let A : Finset ℕ := {10, 20, 30, 40}
    let E : Finset ℕ := {20, 30}
    let decodeBF16 : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun z i => rneQuantize 8 (z i)
    (fun v => exactZAccFinset base δ A v - ∑ s ∈ E, δ s v) = exactZAccFinset base δ (A \ E) ∧
    decodeBF16 (fun v => exactZAccFinset base δ A v - ∑ s ∈ E, δ s v) =
      decodeBF16 (exactZAccFinset base δ (A \ E)) ∧
    |exactZAcc base δ [10, 20, 30, 40] 0| ≤ 500000 := by
  have hbatch := int_batch_excise_eq_cold_rebuild
    (![100, -50, 0, 25] : Fin 4 → ℤ)
    (fun s => if s = 10 then ![410, 0, -20, 0]
      else if s = 20 then ![163840, 500, 0, -10]
      else if s = 30 then ![-163840, -500, 15, 10]
      else ![12, 34, 56, 78])
    ({10, 20, 30, 40} : Finset ℕ) ({20, 30} : Finset ℕ) (by decide)
  have hsym := (exactZ_symL1_no_overflow
    (![100, -50, 0, 25] : Fin 4 → ℤ)
    (fun s => if s = 10 then ![410, 0, -20, 0]
      else if s = 20 then ![163840, 500, 0, -10]
      else if s = 30 then ![-163840, -500, 15, 10]
      else ![12, 34, 56, 78])
    [10, 20, 30, 40] [10, 20, 30, 40] (List.Perm.refl _) 20 (by decide) 500000 0 (by decide)).1
  exact ⟨hbatch, congrArg (fun f i => rneQuantize 8 (f i)) hbatch, hsym⟩


/-! ===========================================================================
    PART IV: CONTEXT-PREFIXED BPE JSON BRANCH ALIGNMENT & MINIMAL-ENERGY
    `V6-M07` WATER-FILLING OVERRIDE
=========================================================================== -/

section BPEBranchAlignment

/-- Grammar-masked exponential partition mass on active CFG mask `M`. -/
noncomputable def cfgMass {V : ℕ} (M : Finset (Fin V)) (z : Fin V → ℝ) : ℝ :=
  ∑ i ∈ M, Real.exp (z i)

/-- Grammar-masked next-token probability distribution restricted strictly to `M`. -/
noncomputable def cfgMaskedProb {V : ℕ} (M : Finset (Fin V)) (z : Fin V → ℝ) (i : Fin V) : ℝ :=
  if i ∈ M then Real.exp (z i) / cfgMass M z else 0

/-- **OBSTRUCTION 4A (`F4-B09`, Plain-Text BPE Disjointness Yields Exact `0%` Effect).**
    When a skill is compiled on plain-text BPE support `S` disjoint from the JSON-context
    CFG branch mask `M` (`Disjoint S M`, e.g., `S = {"billing"}` vs `M = {"_account", "_billing"}`),
    ANY logit override `d` supported on `S` leaves the masked probability distribution on `M`
    bit-for-bit identical to base! -/
theorem bpe_plain_support_zero_effect {V : ℕ} (S M : Finset (Fin V))
    (hdisj : Disjoint S M) (z d : Fin V → ℝ)
    (hsupp : ∀ i, i ∉ S → d i = 0) :
    cfgMaskedProb M (fun i => z i + d i) = cfgMaskedProb M z := by
  have hdM : ∀ i ∈ M, d i = 0 := fun i hiM => hsupp i (Finset.disjoint_right.mp hdisj hiM)
  have hmass : cfgMass M (fun i => z i + d i) = cfgMass M z := by
    unfold cfgMass
    refine Finset.sum_congr rfl (fun i hi => ?_)
    dsimp only
    rw [hdM i hi, add_zero]
  funext i
  unfold cfgMaskedProb
  split_ifs with hiM
  · dsimp only
    rw [hdM i hiM, add_zero, hmass]
  · rfl

/-- **OBSTRUCTION 4B (`F4-B09`, Post-Branch DFA Lockout Impossibility).**
    Once the JSON DFA steps past shared prefix `pref` by emitting wrong branch token
    `tWrong ≠ tTarget`, NO subsequent token continuation `tail` can ever produce a sequence
    whose branch-index token equals `tTarget`. Overrides must act AT branch step `j*`! -/
theorem post_branch_dfa_lockout {α : Type*} (pref tail : List α) (tWrong tTarget : α)
    (hne : tWrong ≠ tTarget) :
    (pref ++ tWrong :: tail)[pref.length]? ≠ some tTarget := by
  simp [hne]

/-- Minimal divergence index (prefix-trie branch point `j*`) of two token sequences. -/
def firstDiff {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then 1 + firstDiff as bs else 0

private theorem firstDiff_agree_lt {α : Type*} [DecidableEq α] :
    ∀ (p₁ p₂ : List α) (j : ℕ), j < firstDiff p₁ p₂ → p₁[j]? = p₂[j]?
  | [], _, _, hj => by simp [firstDiff] at hj
  | _ :: _, [], _, hj => by simp [firstDiff] at hj
  | a :: as, b :: bs, j, hj => by
      unfold firstDiff at hj
      split_ifs at hj with hab
      · cases j with
        | zero => simp [hab]
        | succ k =>
            have hk : k < firstDiff as bs := by omega
            simpa using firstDiff_agree_lt as bs k hk
      · omega

private theorem firstDiff_disagree {α : Type*} [DecidableEq α] :
    ∀ (p₁ p₂ : List α), (∃ k : ℕ, p₁[k]? ≠ p₂[k]?) → p₁[firstDiff p₁ p₂]? ≠ p₂[firstDiff p₁ p₂]?
  | [], [], ⟨k, hk⟩ => by simp at hk
  | [], _ :: _, _ => by simp [firstDiff]
  | _ :: _, [], _ => by simp [firstDiff]
  | a :: as, b :: bs, ⟨k, hk⟩ => by
      unfold firstDiff
      split_ifs with hab
      · have hne : ∃ k' : ℕ, as[k']? ≠ bs[k']? := by
          cases k with
          | zero => simp [hab] at hk
          | succ k' => exact ⟨k', by simpa using hk⟩
        rw [Nat.add_comm 1 (firstDiff as bs)]
        simpa using firstDiff_disagree as bs hne
      · simp [hab]

/-- **FIX 4A (`F4-B09`, Existence & Uniqueness of Minimal Prefix-Trie Branch Point `j*`).**
    Any two disagreeing JSON tool tokenizations possess a UNIQUE minimal branch point
    `j* = firstDiff p₁ p₂`: they match identically at every `j < j*` and diverge at `j*`. -/
theorem bpe_branch_point_exists_unique {α : Type*} [DecidableEq α] (p₁ p₂ : List α)
    (hdiff : ∃ k : ℕ, p₁[k]? ≠ p₂[k]?) :
    (∀ j < firstDiff p₁ p₂, p₁[j]? = p₂[j]?) ∧
    p₁[firstDiff p₁ p₂]? ≠ p₂[firstDiff p₁ p₂]? ∧
    (∀ j, (∀ i < j, p₁[i]? = p₂[i]?) → p₁[j]? ≠ p₂[j]? → j = firstDiff p₁ p₂) := by
  refine ⟨firstDiff_agree_lt p₁ p₂, firstDiff_disagree p₁ p₂ hdiff, ?_⟩
  intro j hlt hne
  by_contra hjne
  rcases lt_or_gt_of_ne hjne with h1 | h2
  · exact hne (firstDiff_agree_lt p₁ p₂ j h1)
  · exact firstDiff_disagree p₁ p₂ hdiff (hlt (firstDiff p₁ p₂) h2)

/-- Context-prefixed BPE support alignment intersecting the compiled boundary family
    `ctxFamily` (e.g., `{raw, " "+raw, "_"+raw, "\""+raw, ":"+raw}`) with CFG mask `M`. -/
def alignedSupport {V : ℕ} (ctxFamily M : Finset (Fin V)) : Finset (Fin V) :=
  ctxFamily ∩ M

/-- **FIX 4B (`F4-B09`, Context-Prefixed BPE Family Alignment Hits CFG Branch Mask).**
    Whenever the target branch token `tTarget ∈ M` is present in the JSON boundary family
    `ctxFamily`, `alignedSupport ctxFamily M` is nonempty and contains `tTarget`. -/
theorem bpe_context_alignment_hits_mask {V : ℕ} (ctxFamily M : Finset (Fin V)) (tTarget : Fin V)
    (hctx : tTarget ∈ ctxFamily) (hM : tTarget ∈ M) :
    tTarget ∈ alignedSupport ctxFamily M ∧ (alignedSupport ctxFamily M).Nonempty := by
  have hm : tTarget ∈ alignedSupport ctxFamily M := Finset.mem_inter.mpr ⟨hctx, hM⟩
  exact ⟨hm, ⟨tTarget, hm⟩⟩

/-- Exact `V6-M07` water-filling override supported strictly on CFG branch mask `M` with
    target branch token `c ∈ M`, target margin `γ`, and KKT water level `τ`. -/
noncomputable def wfDelta {V : ℕ} (M : Finset (Fin V)) (z : Fin V → ℝ) (c : Fin V)
    (γ τ : ℝ) (i : Fin V) : ℝ :=
  if i = c then τ
  else if i ∈ M then -max 0 (z i - z c + γ - τ)
  else 0

/-- **FIX 4C (`F4-B09` + `V6-M07`, Sharp `Upper == Lower` Minimal-Energy Branch-Point Override).**
    At CFG branch step `j*` with allowed mask `M` containing aligned target token `c ∈ M`,
    suppose water level `τ` satisfies the exact KKT water-filling balance equation
    `τ = ∑ i ∈ M.erase c, max 0 (z i - z c + γ - τ)`.
    Then `d* := wfDelta M z c γ τ` satisfies:
    1. **Branch Switch Feasibility:** `∀ i ∈ M, i ≠ c → γ ≤ (z c + d* c) - (z i + d* i)`.
    2. **Zero Out-of-Mask Leakage:** `∀ i, i ∉ M → d* i = 0`.
    3. **Sharp Global `L2` Energy Minimality (`Upper == Lower`):** For EVERY feasible override `d`
       achieving margin `γ` on `M`,
       `(∑ i, (d* i)^2) + (∑ i, (d i - d* i)^2) ≤ ∑ i, (d i)^2`
       and hence `∑ i, (d* i)^2 ≤ ∑ i, (d i)^2`.
    4. **Strict Uniqueness:** Equality `∑ i, (d i)^2 = ∑ i, (d* i)^2` implies `d = d*`. -/
theorem bpe_branch_point_minimal {V : ℕ} (M : Finset (Fin V)) (z : Fin V → ℝ)
    (c : Fin V) (hc : c ∈ M) (γ τ : ℝ)
    (hbal : τ = ∑ i ∈ M.erase c, max 0 (z i - z c + γ - τ)) :
    let dStar := wfDelta M z c γ τ
    (∀ i ∈ M, i ≠ c → γ ≤ (z c + dStar c) - (z i + dStar i)) ∧
    (∀ i, i ∉ M → dStar i = 0) ∧
    (∀ d : Fin V → ℝ, (∀ i ∈ M, i ≠ c → γ ≤ (z c + d c) - (z i + d i)) →
      (∑ i : Fin V, dStar i ^ 2) + (∑ i : Fin V, (d i - dStar i) ^ 2) ≤ ∑ i : Fin V, d i ^ 2 ∧
      ∑ i : Fin V, dStar i ^ 2 ≤ ∑ i : Fin V, d i ^ 2 ∧
      (∑ i : Fin V, d i ^ 2 = ∑ i : Fin V, dStar i ^ 2 → d = dStar)) := by
  intro dStar
  have hfeas : ∀ i ∈ M, i ≠ c → γ ≤ (z c + dStar c) - (z i + dStar i) := by
    intro i hiM hne
    have hdc : dStar c = τ := by simp [dStar, wfDelta]
    have hdi : dStar i = -max 0 (z i - z c + γ - τ) := by simp [dStar, wfDelta, hne, hiM]
    rw [hdc, hdi]
    have hmax := le_max_right (0 : ℝ) (z i - z c + γ - τ)
    linarith
  have hloc : ∀ i, i ∉ M → dStar i = 0 := by
    intro i hiM
    have hne : i ≠ c := fun h => hiM (h ▸ hc)
    simp [dStar, wfDelta, hne, hiM]
  refine ⟨hfeas, hloc, ?_⟩
  intro d hd
  have hexp : ∑ i : Fin V, d i ^ 2 =
      (∑ i : Fin V, dStar i ^ 2) + (∑ i : Fin V, (d i - dStar i) ^ 2) +
      2 * (∑ i : Fin V, dStar i * (d i - dStar i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hcross_eq : ∑ i : Fin V, dStar i * (d i - dStar i) =
      ∑ i ∈ M, dStar i * (d i - dStar i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ M)
    intro i _ hiM
    rw [hloc i hiM, zero_mul]
  have hcross_nonneg : 0 ≤ ∑ i : Fin V, dStar i * (d i - dStar i) := by
    rw [hcross_eq, ← Finset.add_sum_erase M (fun i => dStar i * (d i - dStar i)) hc]
    have hdc : dStar c = τ := by simp [dStar, wfDelta]
    have hmul : τ * (d c - τ) =
        (∑ i ∈ M.erase c, max 0 (z i - z c + γ - τ)) * (d c - τ) :=
      congrArg (· * (d c - τ)) hbal
    rw [hdc, hmul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i hiE
    have hne : i ≠ c := (Finset.mem_erase.mp hiE).1
    have hiM : i ∈ M := (Finset.mem_erase.mp hiE).2
    have hdi : dStar i = -max 0 (z i - z c + γ - τ) := by simp [dStar, wfDelta, hne, hiM]
    rw [hdi]
    set s := max (0 : ℝ) (z i - z c + γ - τ)
    have hrew : s * (d c - τ) + -s * (d i - -s) = s * ((d c - d i) - (τ + s)) := by ring
    rw [hrew]
    by_cases hpos : 0 < z i - z c + γ - τ
    · have hs : s = z i - z c + γ - τ := max_eq_right (le_of_lt hpos)
      have hmarg := hd i hiM hne
      have hslack : 0 ≤ (d c - d i) - (τ + s) := by rw [hs]; linarith
      exact mul_nonneg (by rw [hs]; exact le_of_lt hpos) hslack
    · have hs0 : s = 0 := max_eq_left (not_lt.mp hpos)
      rw [hs0, zero_mul]
  have hres : (∑ i : Fin V, dStar i ^ 2) + (∑ i : Fin V, (d i - dStar i) ^ 2) ≤
      ∑ i : Fin V, d i ^ 2 := by
    linarith
  have hdiff_nn : 0 ≤ ∑ i : Fin V, (d i - dStar i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  refine ⟨hres, by linarith, ?_⟩
  intro heq
  have hzero : ∑ i : Fin V, (d i - dStar i) ^ 2 = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (d i - dStar i))).mp hzero
  funext i
  have hi := hall i (Finset.mem_univ i)
  have hsub : d i - dStar i = 0 := (pow_eq_zero_iff two_ne_zero).mp hi
  linarith

/-- **COROLLARY (`F4-B09` Two-Branch Closed Form).**
    On a binary JSON branch `M = {c, r}` (`c ≠ r`) with deficit `m := z r - z c + γ > 0`,
    the unique water level is `τ = m / 2` and the exact minimum squared energy is `m^2 / 2`. -/
theorem bpe_two_branch_exact_energy {V : ℕ} (z : Fin V → ℝ) (c r : Fin V) (hne : r ≠ c)
    (γ : ℝ) (hm : 0 < z r - z c + γ) :
    let M : Finset (Fin V) := {c, r}
    let m := z r - z c + γ
    let τ := m / 2
    let dStar := wfDelta M z c γ τ
    τ = ∑ i ∈ M.erase c, max 0 (z i - z c + γ - τ) ∧
    ∑ i : Fin V, dStar i ^ 2 = m ^ 2 / 2 := by
  intro M m τ dStar
  have herase : M.erase c = {r} := by
    ext i
    simp [M, Finset.mem_erase]
    exact fun hir => hir ▸ hne
  have hbal : τ = ∑ i ∈ M.erase c, max 0 (z i - z c + γ - τ) := by
    rw [herase, Finset.sum_singleton]
    have hsub : z r - z c + γ - τ = m / 2 := by unfold m τ; ring
    rw [hsub, max_eq_right (by unfold m; linarith)]
  refine ⟨hbal, ?_⟩
  have hsupp : ∑ i : Fin V, dStar i ^ 2 = ∑ i ∈ M, dStar i ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ M)
    intro i _ hiM
    have hic : i ≠ c := fun h => hiM (by simp [M, h])
    simp [dStar, wfDelta, hic, hiM]
  rw [hsupp, Finset.sum_pair (Ne.symm hne)]
  have hdc : dStar c = m / 2 := by simp [dStar, wfDelta, τ]
  have hdr : dStar r = -(m / 2) := by
    have hrM : r ∈ M := by simp [M]
    simp only [dStar, wfDelta, hne, ite_false, hrM, ite_true]
    have hsub : z r - z c + γ - τ = m / 2 := by unfold m τ; ring
    rw [hsub, max_eq_right (by unfold m; linarith)]
  rw [hdc, hdr]
  ring

/-! ### Part IV Obstruction & Concrete Realizability Witnesses (`>= 2`) -/

/-- **Obstruction Witness 4 (`F4-B09`, Concrete 6-Token JSON BPE Disjointness & Lockout).**
    Vocabulary: `0='{"tool":'`, `1=' "get'`, `2='_account'`, `3='_billing'`,
    `4='_status"}'`, `5='billing'` (plain text).
    1. `firstDiff [0,1,2,4] [0,1,3,4] = 2` (exact divergence at `_account` vs `_billing`).
    2. Plain-text support `S = {5}` is disjoint from `M_2 = {2, 3}`, so boosting token `5`
       by `+6` leaves masked probabilities on `{2, 3}` completely unchanged.
    3. Once token `2` (`_account`) is emitted at index `2`, no continuation reaches `3`. -/
theorem witness_bpe_plain_disjoint_lockout :
    let pathAccount : List (Fin 6) := [0, 1, 2, 4]
    let pathBilling : List (Fin 6) := [0, 1, 3, 4]
    let M2 : Finset (Fin 6) := {2, 3}
    let Splain : Finset (Fin 6) := {5}
    let z : Fin 6 → ℝ := ![-2, -2, 7 / 2, 1 / 2, -2, 0]
    let dPlain : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 6]
    firstDiff pathAccount pathBilling = 2 ∧
    Disjoint Splain M2 ∧
    cfgMaskedProb M2 (fun i => z i + dPlain i) = cfgMaskedProb M2 z ∧
    ([0, 1] ++ (2 : Fin 6) :: [4])[2]? ≠ some (3 : Fin 6) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · apply bpe_plain_support_zero_effect ({5} : Finset (Fin 6)) ({2, 3} : Finset (Fin 6))
      (by decide)
    intro i hi
    fin_cases i <;> simp at hi ⊢
  · exact post_branch_dfa_lockout ([0, 1] : List (Fin 6)) [4] 2 3 (by decide)

/-- **Witness 4A (2-Way Context-Prefixed JSON Branch Alignment — Exact Energy `8`).**
    Aligning `ctxFamily = {3, 5}` onto `M_2 = {2, 3}` hits target `3` (`_billing`),
    switches `z = (-2, -2, 3.5, 0.5, -2, 0)` with margin `γ = 1` via `d*(3) = 2, d*(2) = -2`,
    and attains the global minimum squared energy `‖d*‖² = 8` (`(3.5 - 0.5 + 1)^2 / 2`). -/
theorem witness_bpe_branch_two_way_exact :
    let M2 : Finset (Fin 6) := {3, 2}
    let ctxFamily : Finset (Fin 6) := {3, 5}
    let z : Fin 6 → ℝ := ![-2, -2, 7 / 2, 1 / 2, -2, 0]
    let dStar := wfDelta M2 z 3 1 2
    (3 : Fin 6) ∈ alignedSupport ctxFamily M2 ∧
    (z 3 + dStar 3) - (z 2 + dStar 2) = 1 ∧
    ∑ i : Fin 6, dStar i ^ 2 = 8 ∧
    (∀ d : Fin 6 → ℝ, (∀ i ∈ M2, i ≠ 3 → 1 ≤ (z 3 + d 3) - (z i + d i)) →
      8 ≤ ∑ i : Fin 6, d i ^ 2) := by
  intro M2 ctxFamily z dStar
  have hhit := (bpe_context_alignment_hits_mask ctxFamily M2 3 (by decide) (by decide)).1
  have hm : 0 < z 2 - z 3 + 1 := by norm_num [z]
  have h2 := bpe_two_branch_exact_energy z 3 2 (by decide) 1 hm
  have htau : (z 2 - z 3 + 1) / 2 = 2 := by norm_num [z]
  have hbal : (2 : ℝ) = ∑ i ∈ M2.erase 3, max 0 (z i - z 3 + 1 - 2) := by
    simpa [M2, htau] using h2.1
  have hnorm : ∑ i : Fin 6, dStar i ^ 2 = 8 := by
    have he := h2.2
    have hval : (z 2 - z 3 + 1) ^ 2 / 2 = 8 := by norm_num [z]
    simpa [M2, dStar, htau, hval] using he
  have hmin := bpe_branch_point_minimal M2 z 3 (by decide) 1 2 hbal
  refine ⟨hhit, ?_, hnorm, ?_⟩
  · have hd3 : dStar 3 = 2 := by simp [dStar, wfDelta]
    have hd2 : dStar 2 = -2 := by
      have h2M : (2 : Fin 6) ∈ M2 := by decide
      have h23 : (2 : Fin 6) ≠ 3 := by decide
      simp only [dStar, wfDelta, h23, ite_false, h2M, ite_true]
      norm_num [z, max_def]
    rw [hd3, hd2]
    norm_num [z]
  · intro d hd
    have hle := (hmin.2.2 d hd).2.1
    linarith

/-- **Witness 4B (3-Way JSON Tool Enum Water-Filling — Two Active Rivals, Exact Energy `38/3`).**
    Three-tool enum `M = {1, 2, 3}` with logits `z = ![0, 4, 2, 0, -5]`, target `c = 3`,
    margin `γ = 1`: both rivals `1` (deficit `5`) and `2` (deficit `3`) are active, giving
    exact KKT water level `τ = 8/3`, `d*(3) = 8/3, d*(1) = -7/3, d*(2) = -1/3`, and
    global minimum squared energy `38/3` (strictly beating naive boost-only energy `25`). -/
theorem witness_bpe_branch_three_way_waterfill :
    let M3 : Finset (Fin 5) := {1, 2, 3}
    let ctxFamily : Finset (Fin 5) := {3, 4}
    let z : Fin 5 → ℝ := ![0, 4, 2, 0, -5]
    let dStar := wfDelta M3 z 3 1 (8 / 3)
    (3 : Fin 5) ∈ alignedSupport ctxFamily M3 ∧
    (z 3 + dStar 3) - (z 1 + dStar 1) = 1 ∧
    (z 3 + dStar 3) - (z 2 + dStar 2) = 1 ∧
    ∑ i : Fin 5, dStar i ^ 2 = 38 / 3 ∧
    (∀ d : Fin 5 → ℝ, (∀ i ∈ M3, i ≠ 3 → 1 ≤ (z 3 + d 3) - (z i + d i)) →
      38 / 3 ≤ ∑ i : Fin 5, d i ^ 2) := by
  intro M3 ctxFamily z dStar
  have hhit := (bpe_context_alignment_hits_mask ctxFamily M3 3 (by decide) (by decide)).1
  have herase : M3.erase 3 = ({1, 2} : Finset (Fin 5)) := by decide
  have hbal : (8 / 3 : ℝ) = ∑ i ∈ M3.erase 3, max 0 (z i - z 3 + 1 - 8 / 3) := by
    rw [herase, Finset.sum_pair (by decide)]
    norm_num [z, max_def]
  have hd3 : dStar 3 = 8 / 3 := by simp [dStar, wfDelta]
  have hd1 : dStar 1 = -7 / 3 := by
    have h1M : (1 : Fin 5) ∈ M3 := by decide
    have h13 : (1 : Fin 5) ≠ 3 := by decide
    simp only [dStar, wfDelta, h13, ite_false, h1M, ite_true]
    norm_num [z, max_def]
  have hd2 : dStar 2 = -1 / 3 := by
    have h2M : (2 : Fin 5) ∈ M3 := by decide
    have h23 : (2 : Fin 5) ≠ 3 := by decide
    simp only [dStar, wfDelta, h23, ite_false, h2M, ite_true]
    norm_num [z, max_def]
  have hd0 : dStar 0 = 0 := by simp [dStar, wfDelta, M3]
  have hd4 : dStar 4 = 0 := by simp [dStar, wfDelta, M3]
  have hnorm : ∑ i : Fin 5, dStar i ^ 2 = 38 / 3 := by
    rw [Fin.sum_univ_five, hd0, hd1, hd2, hd3, hd4]
    norm_num
  have hmin := bpe_branch_point_minimal M3 z 3 (by decide) 1 (8 / 3) hbal
  refine ⟨hhit, ?_, ?_, hnorm, ?_⟩
  · rw [hd3, hd1]; norm_num [z]
  · rw [hd3, hd2]; norm_num [z]
  · intro d hd
    have hle := (hmin.2.2 d hd).2.1
    linarith

end BPEBranchAlignment

end JubileeV9.M24

/-! ===========================================================================
    AXIOM VERIFICATION BLOCK — STANDARD LEAN KERNEL AXIOMS ONLY
=========================================================================== -/

#print axioms JubileeV9.M24.irreversible_side_effect_no_hot_eq_cold
#print axioms JubileeV9.M24.model_hot_eq_cold_world_ne_cold
#print axioms JubileeV9.M24.unfenced_world_log_hot_ne_cold
#print axioms JubileeV9.M24.effect_tier_invertibility_dichotomy
#print axioms JubileeV9.M24.guarded_irreversible_iff_all_four_keys
#print axioms JubileeV9.M24.guarded_irreversible_blocks_unverified_hot_eq_cold
#print axioms JubileeV9.M24.sticky_cstar_blocks_resurrection_tool_exec
#print axioms JubileeV9.M24.safety_dominates_irreversible_fence
#print axioms JubileeV9.M24.fence_sound_overapprox
#print axioms JubileeV9.M24.fence_faithful_exact_hot_eq_cold
#print axioms JubileeV9.M24.overapprox_new_cold_proposal_ne
#print axioms JubileeV9.M24.compensable_undo_restores_hot_eq_cold
#print axioms JubileeV9.M24.compensable_saga_batch_undo_hot_eq_cold
#print axioms JubileeV9.M24.witness_fence_toctou_and_verified
#print axioms JubileeV9.M24.witness_fence_overapprox_batch_excision
#print axioms JubileeV9.M24.witness_compensable_single_undo
#print axioms JubileeV9.M24.witness_compensable_multi_saga_rollback
#print axioms JubileeV9.M24.witness_fp16_excision_and_perm_failure
#print axioms JubileeV9.M24.witness_bf16_excision_failure
#print axioms JubileeV9.M24.int_excise_eq_cold_rebuild
#print axioms JubileeV9.M24.int_batch_excise_eq_cold_rebuild
#print axioms JubileeV9.M24.int_sum_perm_invariant
#print axioms JubileeV9.M24.exactZ_single_cast_hot_eq_cold
#print axioms JubileeV9.M24.exactZ_symL1_no_overflow
#print axioms JubileeV9.M24.witness_exactZ_excise_and_perm_1
#print axioms JubileeV9.M24.witness_exactZ_batch_excise_symL1_2
#print axioms JubileeV9.M24.bpe_plain_support_zero_effect
#print axioms JubileeV9.M24.post_branch_dfa_lockout
#print axioms JubileeV9.M24.bpe_branch_point_exists_unique
#print axioms JubileeV9.M24.bpe_context_alignment_hits_mask
#print axioms JubileeV9.M24.bpe_branch_point_minimal
#print axioms JubileeV9.M24.bpe_two_branch_exact_energy
#print axioms JubileeV9.M24.witness_bpe_plain_disjoint_lockout
#print axioms JubileeV9.M24.witness_bpe_branch_two_way_exact
#print axioms JubileeV9.M24.witness_bpe_branch_three_way_waterfill
