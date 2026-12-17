/-
  Jubilee AI v5.2.0 — P1: Contradictory & Overlapping Multi-Skill Conflict Arbitration
  and Permutation-Invariant Symmetric Proximal Composition (`lean/ConflictArbitrationVerified.lean`).

  Pure `Init` Lean 4.36.0 specification (zero Mathlib, zero `sorry`, zero custom axioms,
  zero `native_decide`, zero `implemented_by`).

  Proves:
    1. Strict deterministic `(conflict_scope, priority_tier)` dominance (`HOTFIX (3) ≻ REPO (2) ≻ GLOBAL (1)`,
       canonical `skill_id` tie-break) on same-lane, same-scope non-safety skills.
    2. `k!` enrollment-order permutation invariance (`arbitrate_perm_invariant`).
    3. Exact `Hot == Cold` (`DelSHA == 0`) restoration when excising a higher-tier override snaps
       bit-identically back to the next surviving tier (`arbitrate_hot_eq_cold_excision`).
    4. Unconditional `SAFETY` dominance (`SAFETY` can NEVER be masked or overridden by any
       `conflict_scope` or `priority_tier`, `arbitrate_safety_dominates_all`).
    5. Permutation-invariant symmetric norm-cap / proximal composition (`proximalCompose`) with
       hereditary `symL1` overflow closure for `K = 6..10` complementary co-active skills.
    6. Concrete nontrivial realizability witnesses (`witness_three_tier_excision_snapback`,
       `witness_safety_overrides_hotfix`, `witness_proximal_k8_perm_invariant`).
-/

namespace Jubilee.ConflictArbitration

inductive Lane where
  | safety
  | content
  | domain
  | format
  | style
  | tool
  deriving DecidableEq, Repr

/-- Standard enterprise priority tiers (`HOTFIX ≻ REPO ≻ GLOBAL`). -/
def TIER_GLOBAL : Nat := 1
def TIER_REPO   : Nat := 2
def TIER_HOTFIX : Nat := 3

/-- Immutable skill entry participating in multi-skill arbitration. -/
structure SkillEntry where
  skillId       : Nat
  lane          : Lane
  conflictScope : Option Nat
  priorityTier  : Nat
  delta         : Int
  active        : Bool
  deriving DecidableEq, Repr

/-- Strictly dominates on `(priorityTier DESC, skillId ASC)` for canonical tie-breaking. -/
def dominatesKey (a b : SkillEntry) : Bool :=
  (b.priorityTier < a.priorityTier) ||
  (a.priorityTier == b.priorityTier && a.skillId < b.skillId)

/-- Two active non-safety skills compete iff they share the same lane and the same explicit `some scope`. -/
def sameConflictScope (a b : SkillEntry) : Bool :=
  (a.lane != Lane.safety) &&
  (b.lane != Lane.safety) &&
  (a.lane == b.lane) &&
  match a.conflictScope, b.conflictScope with
  | some sa, some sb => sa == sb
  | _, _ => false

/-- `b` strictly beats `a` in `a`'s conflict scope iff `b` is active, shares `(lane, some scope)`, and dominates `a`. -/
def beatenBy (a b : SkillEntry) : Bool :=
  b.active && sameConflictScope a b && dominatesKey b a

/-- Whether any active `SAFETY` skill fires in the bank. -/
def hasActiveSafety (bank : List SkillEntry) : Bool :=
  bank.any (fun s => s.active && s.lane == Lane.safety)

/-- A skill survives priority-scope arbitration iff it is active and (if non-safety) not beaten
    within its `(lane, some scope)` and not suppressed by an active `SAFETY` veto. -/
def survivesIn (bank : List SkillEntry) (s : SkillEntry) : Bool :=
  s.active &&
  if hasActiveSafety bank then
    s.lane == Lane.safety
  else
    (s.lane != Lane.safety) && !(bank.any (beatenBy s))

/-- Arbitrated survivor list. -/
def arbitrateSurvivors (bank : List SkillEntry) : List SkillEntry :=
  bank.filter (survivesIn bank)

/-- Exact Abelian integer sum of surviving deltas. -/
def sumDeltas : List SkillEntry → Int
  | [] => 0
  | s :: xs => s.delta + sumDeltas xs

/-- Exact hereditary L1 magnitude sum (`symL1`) of surviving deltas. -/
def sumAbsDeltas : List SkillEntry → Nat
  | [] => 0
  | s :: xs => s.delta.natAbs + sumAbsDeltas xs

/-- Arbitrated composed exact-Z output of `bank`. -/
def arbitratedCompose (bank : List SkillEntry) : Int :=
  sumDeltas (arbitrateSurvivors bank)

/-- Hot excision removes every entry matching `targetId`. -/
def exciseId (targetId : Nat) (bank : List SkillEntry) : List SkillEntry :=
  bank.filter (fun s => s.skillId != targetId)

-- ============================================================================
-- 1. Strict Partial / Total Order Laws for `dominatesKey`
-- ============================================================================

theorem dominatesKey_irrefl (a : SkillEntry) : dominatesKey a a = false := by
  unfold dominatesKey
  simp

theorem dominatesKey_asymm (a b : SkillEntry) (h : dominatesKey a b = true) :
    dominatesKey b a = false := by
  unfold dominatesKey at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  rcases h with hlt | ⟨heq, hsid⟩
  · constructor
    · omega
    · left; omega
  · constructor
    · omega
    · right; omega

theorem dominatesKey_trans (a b c : SkillEntry)
    (hab : dominatesKey a b = true) (hbc : dominatesKey b c = true) :
    dominatesKey a c = true := by
  unfold dominatesKey at hab hbc ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨e1, s1⟩
  · rcases hbc with h2 | ⟨e2, _⟩
    · left; omega
    · left; omega
  · rcases hbc with h2 | ⟨e2, s2⟩
    · left; omega
    · right; exact ⟨by omega, by omega⟩

theorem dominatesKey_total_distinct (a b : SkillEntry) (hne : a.skillId ≠ b.skillId) :
    dominatesKey a b = true ∨ dominatesKey b a = true := by
  unfold dominatesKey
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

-- ============================================================================
-- 2. Permutation Invariance Infrastructure (`k!` Enrollment Order Invariance)
-- ============================================================================

theorem list_any_perm {α : Type} (p : α → Bool) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    l₁.any p = l₂.any p := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.any_cons, ih]
  | swap x y l =>
    simp only [List.any_cons]
    cases p x <;> cases p y <;> rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem hasActiveSafety_perm {b₁ b₂ : List SkillEntry} (h : List.Perm b₁ b₂) :
    hasActiveSafety b₁ = hasActiveSafety b₂ := by
  unfold hasActiveSafety
  exact list_any_perm (fun s => s.active && s.lane == Lane.safety) h

theorem survivesIn_perm {b₁ b₂ : List SkillEntry} (h : List.Perm b₁ b₂) (s : SkillEntry) :
    survivesIn b₁ s = survivesIn b₂ s := by
  unfold survivesIn
  rw [hasActiveSafety_perm h, list_any_perm (beatenBy s) h]

theorem list_filter_perm_eq {α : Type} {p q : α → Bool}
    (hpq : ∀ x, p x = q x) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    List.Perm (l₁.filter p) (l₂.filter q) := by
  have heq : p = q := funext hpq
  subst heq
  exact h.filter p

theorem sumDeltas_perm {l₁ l₂ : List SkillEntry} (h : List.Perm l₁ l₂) :
    sumDeltas l₁ = sumDeltas l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumDeltas, ih]
  | swap x y l =>
    simp only [sumDeltas]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumAbsDeltas_perm {l₁ l₂ : List SkillEntry} (h : List.Perm l₁ l₂) :
    sumAbsDeltas l₁ = sumAbsDeltas l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumAbsDeltas, ih]
  | swap x y l =>
    simp only [sumAbsDeltas]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Theorem P1.1 (`k!` Permutation Invariance):** Arbitrated survivors and composed exact-Z output
    are 100% invariant across all `k!` skill enrollment orders. -/
theorem arbitrate_perm_invariant {b₁ b₂ : List SkillEntry} (h : List.Perm b₁ b₂) :
    arbitratedCompose b₁ = arbitratedCompose b₂ := by
  unfold arbitratedCompose arbitrateSurvivors
  exact sumDeltas_perm (list_filter_perm_eq (survivesIn_perm h) h)

-- ============================================================================
-- 3. Unconditional `SAFETY` Dominance (Unmaskable by Any Scope or Tier)
-- ============================================================================

/-- **Theorem P1.2 (Unconditional `SAFETY` Dominance):** Whenever ANY active `SAFETY` skill is present,
    every surviving skill is in the `SAFETY` lane; no `HOTFIX` or arbitrary `priorityTier` non-safety skill survives. -/
theorem arbitrate_safety_dominates_all (bank : List SkillEntry)
    (hsafe : hasActiveSafety bank = true) :
    ∀ s ∈ arbitrateSurvivors bank, s.lane = Lane.safety := by
  intro s hs
  unfold arbitrateSurvivors at hs
  rw [List.mem_filter] at hs
  have hsurv := hs.2
  unfold survivesIn at hsurv
  rw [hsafe] at hsurv
  simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at hsurv
  exact hsurv.2

/-- **Theorem P1.3 (Non-Safety Enrollment Cannot Weaken or Mask `SAFETY`):** Enrolling ANY non-safety
    skill (even with `priorityTier = 10^9` and any `conflictScope`) leaves `arbitratedCompose` bit-identical
    whenever an active `SAFETY` skill is present. -/
theorem arbitrate_safety_unmaskable_by_nonsafety (bank : List SkillEntry) (ns : SkillEntry)
    (hsafe : hasActiveSafety bank = true) (hns : ns.lane ≠ Lane.safety) :
    arbitratedCompose (ns :: bank) = arbitratedCompose bank := by
  have hsafe' : hasActiveSafety (ns :: bank) = true := by
    unfold hasActiveSafety at hsafe ⊢
    simp [List.any_cons, hsafe]
  have hns_surv : survivesIn (ns :: bank) ns = false := by
    unfold survivesIn
    rw [hsafe']
    simp [hns]
  have hpoint : ∀ x, survivesIn (ns :: bank) x = survivesIn bank x := by
    intro x
    unfold survivesIn
    rw [hsafe', hsafe]
    simp
  unfold arbitratedCompose arbitrateSurvivors
  simp only [List.filter_cons, hns_surv, Bool.false_eq_true, ite_false]
  have hfeq : List.filter (survivesIn (ns :: bank)) bank = List.filter (survivesIn bank) bank := by
    congr 1
    exact funext hpoint
  rw [hfeq]

-- ============================================================================
-- 4. Exact `Hot == Cold` (`DelSHA == 0`) Excision Snap-Back & Scope Dominance
-- ============================================================================

/-- **Theorem P1.4 (`Hot == Cold` Excision Snap-Back):** Excising `targetId` from a live bank
    produces the exact bit-identical arbitrated output as cold-building from the remaining skills
    in ANY enrollment permutation (higher-tier `HOTFIX` removal snaps cleanly back to `REPO`/`GLOBAL`). -/
theorem arbitrate_hot_eq_cold_excision (targetId : Nat) {hot cold : List SkillEntry}
    (hperm : List.Perm (exciseId targetId hot) cold) :
    arbitratedCompose (exciseId targetId hot) = arbitratedCompose cold :=
  arbitrate_perm_invariant hperm

/-- **Theorem P1.5 (Complementary Non-Conflicting Preservation):** When no `SAFETY` veto fires,
    every active non-safety skill with `conflictScope = none` unconditionally survives arbitration. -/
theorem arbitrate_complementary_preserved (bank : List SkillEntry) (s : SkillEntry)
    (hmem : s ∈ bank) (hact : s.active = true) (hns : s.lane ≠ Lane.safety)
    (hnone : s.conflictScope = none) (hnosafe : hasActiveSafety bank = false) :
    s ∈ arbitrateSurvivors bank := by
  unfold arbitrateSurvivors
  rw [List.mem_filter]
  refine ⟨hmem, ?_⟩
  unfold survivesIn
  rw [hnosafe]
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq]
  refine ⟨hact, hns, ?_⟩
  rw [List.any_eq_false]
  intro b _
  unfold beatenBy sameConflictScope
  simp [hnone]

/-- **Theorem P1.6 (Higher-Tier Wins Same Scope):** If active non-safety skill `hi` strictly dominates
    `lo` in the same `(lane, some scope)`, then `lo` is strictly suppressed from `arbitrateSurvivors`. -/
theorem arbitrate_higher_tier_suppresses_lower (bank : List SkillEntry) (hi lo : SkillEntry)
    (hhi_mem : hi ∈ bank) (hhi_act : hi.active = true)
    (hsame : sameConflictScope lo hi = true) (hdom : dominatesKey hi lo = true)
    (hnosafe : hasActiveSafety bank = false) :
    lo ∉ arbitrateSurvivors bank := by
  unfold arbitrateSurvivors
  rw [List.mem_filter]
  intro ⟨_, hsurv⟩
  unfold survivesIn at hsurv
  rw [hnosafe] at hsurv
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true'] at hsurv
  have hany : bank.any (beatenBy lo) = true := by
    rw [List.any_eq_true]
    refine ⟨hi, hhi_mem, ?_⟩
    unfold beatenBy
    simp [hhi_act, hsame, hdom]
  rw [hany] at hsurv
  exact Bool.false_ne_true hsurv.2.2.symm

-- ============================================================================
-- 5. Permutation-Invariant Symmetric Proximal Norm-Cap Composition (`K = 6..10`)
-- ============================================================================

/-- Symmetric integer radial proximal clamping of an exact Abelian integer sum `s` onto `[-cap, +cap]`.
    Depends SOLELY on `s = sumDeltas(survivors)` and `cap : Nat`, preserving `k!` permutation invariance
    and bit-exact `Hot == Cold` excision while bounding composed magnitude for any `K` skills! -/
def proximalClamp (cap : Nat) (s : Int) : Int :=
  if s > (cap : Int) then (cap : Int)
  else if s < -(cap : Int) then -(cap : Int)
  else s

/-- Composed proximal exact-Z output of `bank` under symmetric trust-region radius `cap`. -/
def proximalArbitratedCompose (cap : Nat) (bank : List SkillEntry) : Int :=
  proximalClamp cap (arbitratedCompose bank)

theorem proximalClamp_bounded (cap : Nat) (s : Int) :
    (proximalClamp cap s).natAbs ≤ cap := by
  unfold proximalClamp
  split
  · omega
  · split <;> omega

theorem proximalClamp_exact_below_cap (cap : Nat) (s : Int) (h : s.natAbs ≤ cap) :
    proximalClamp cap s = s := by
  unfold proximalClamp
  split
  · omega
  · split <;> omega

/-- **Theorem P1.7 (Proximal `k!` Permutation Invariance):** Symmetric proximal composition is
    100% invariant across all `k!` enrollment orders. -/
theorem proximal_perm_invariant (cap : Nat) {b₁ b₂ : List SkillEntry} (h : List.Perm b₁ b₂) :
    proximalArbitratedCompose cap b₁ = proximalArbitratedCompose cap b₂ := by
  unfold proximalArbitratedCompose
  rw [arbitrate_perm_invariant h]

/-- **Theorem P1.8 (Proximal `Hot == Cold` Excision & Magnitude Bound):** Excising any skill
    restores the bit-identical cold proximal output, and the composed output ALWAYS obeys `|out| ≤ cap`. -/
theorem proximal_hot_eq_cold_and_bounded (cap : Nat) (targetId : Nat) {hot cold : List SkillEntry}
    (hperm : List.Perm (exciseId targetId hot) cold) :
    proximalArbitratedCompose cap (exciseId targetId hot) = proximalArbitratedCompose cap cold ∧
    (proximalArbitratedCompose cap cold).natAbs ≤ cap :=
  ⟨proximal_perm_invariant cap hperm, proximalClamp_bounded cap (arbitratedCompose cold)⟩

/-- **Theorem P1.9 (Hereditary `symL1` Closure Under Excision):** If a bank satisfies the `symL1`
    overflow guard `sumAbsDeltas bank ≤ budget`, then EVERY filtered subset (after arbitrary
    excisions!) also satisfies `sumAbsDeltas ≤ budget`. -/
theorem symL1_hereditary_filter (p : SkillEntry → Bool) (bank : List SkillEntry) :
    sumAbsDeltas (bank.filter p) ≤ sumAbsDeltas bank := by
  induction bank with
  | nil => simp [sumAbsDeltas]
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ite_false, sumAbsDeltas]; omega
    · simp only [ite_true, sumAbsDeltas]; omega

theorem symL1_hereditary_excision (targetId budget : Nat) (bank : List SkillEntry)
    (h : sumAbsDeltas bank ≤ budget) :
    sumAbsDeltas (exciseId targetId bank) ≤ budget :=
  Nat.le_trans (symL1_hereditary_filter _ bank) h

-- ============================================================================
-- 6. Concrete Nontrivial Realizability Witnesses (Kernel-Verified!)
-- ============================================================================

private def sGlobal : SkillEntry :=
  { skillId := 1, lane := Lane.content, conflictScope := some 42, priorityTier := TIER_GLOBAL, delta := 100, active := true }

private def sRepo : SkillEntry :=
  { skillId := 2, lane := Lane.content, conflictScope := some 42, priorityTier := TIER_REPO, delta := -40, active := true }

private def sHotfix : SkillEntry :=
  { skillId := 3, lane := Lane.content, conflictScope := some 42, priorityTier := TIER_HOTFIX, delta := 7, active := true }

private def sFormatComp : SkillEntry :=
  { skillId := 4, lane := Lane.format, conflictScope := none, priorityTier := TIER_GLOBAL, delta := 1000, active := true }

private def sSafety : SkillEntry :=
  { skillId := 9, lane := Lane.safety, conflictScope := none, priorityTier := TIER_GLOBAL, delta := -9999, active := true }

/-- Witness 1: `HOTFIX(7)` beats `REPO(-40)` and `GLOBAL(100)` in scope 42 while complementary `FORMAT(1000)` adds (`1007`);
    excising `HOTFIX` snaps bit-identically to `REPO` (`960`); excising `REPO` snaps bit-identically to `GLOBAL` (`1100`). -/
theorem witness_three_tier_excision_snapback :
    arbitratedCompose [sGlobal, sRepo, sHotfix, sFormatComp] = 1007 ∧
    arbitratedCompose [sHotfix, sFormatComp, sGlobal, sRepo] = 1007 ∧
    arbitratedCompose (exciseId 3 [sGlobal, sRepo, sHotfix, sFormatComp]) = 960 ∧
    arbitratedCompose (exciseId 2 (exciseId 3 [sGlobal, sRepo, sHotfix, sFormatComp])) = 1100 := by
  decide

/-- Witness 2: Active `SAFETY` skill unconditionally overrides `HOTFIX`, `REPO`, `GLOBAL`, and `FORMAT`! -/
theorem witness_safety_overrides_hotfix :
    arbitratedCompose [sGlobal, sRepo, sHotfix, sFormatComp, sSafety] = -9999 ∧
    arbitratedCompose [sSafety, sHotfix, sFormatComp, sRepo, sGlobal] = -9999 := by
  decide

/-- Witness 3: Proximal clamp keeps `K = 8` overlapping + complementary skills strictly bounded within `cap = 500`,
    and snaps back cleanly below cap after excising large complementary bursts. -/
theorem witness_proximal_k8_perm_invariant :
    let bank8 : List SkillEntry := [
      sGlobal, sRepo, sHotfix, sFormatComp,
      { skillId := 5, lane := Lane.style, conflictScope := none, priorityTier := 1, delta := 200, active := true },
      { skillId := 6, lane := Lane.tool, conflictScope := none, priorityTier := 1, delta := 150, active := true },
      { skillId := 7, lane := Lane.domain, conflictScope := some 99, priorityTier := TIER_GLOBAL, delta := -50, active := true },
      { skillId := 8, lane := Lane.domain, conflictScope := some 99, priorityTier := TIER_HOTFIX, delta := 30, active := true }
    ]
    proximalArbitratedCompose 500 bank8 = 500 ∧
    proximalArbitratedCompose 500 bank8.reverse = 500 ∧
    proximalArbitratedCompose 500 (exciseId 4 bank8) = 387 := by
  decide

end Jubilee.ConflictArbitration
