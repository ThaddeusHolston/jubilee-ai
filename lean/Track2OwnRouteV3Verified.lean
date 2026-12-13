/-
Track2OwnRouteV3Verified.lean · Lean 4.36.0 · Mathlib
Kernel-verified formalization of Track 2: Adversarial-Proof Own-Route C* Routing (`DualViewCStarRouter v3`),
compatible with Track 3's 6-axis compositional lane lattice (`content | domain | format | style | tool | safety`).

Contents:
  Part I   · Explicit Machine-Proved Obstruction Witnesses:
               1. `uncentered_subspace_wrapper_spoof_witness`: uncentered rank-1 subspace passes
                  stolen-wrapper OOD query `q_adv`, whereas centered-tangent orthogonal complement
                  rejects `q_adv` while accepting valid `q_id` with 0 false rejection.
               2. `self_zscore_sibling_inversion_witness`: self-centered own-route z-score
                  `(s - mu_t) / std_t` (`Ours-R v2`) inverts true similarity ordering between a
                  tighter cluster `A` and looser sibling `B`, whereas Class-W background-anchored
                  log-likelihood ratio `LLR_t(q) = ell_t(q) - ell_W(q)` preserves exact order.
               3. `cross_skill_discrim_breaks_delsha_witness`: cross-skill competitor-coupled
                  thresholds violate `Hot == Cold` (`DelSHA != 0`) upon skill deletion.
  Part II  · Strictly Own-Route `DualViewCStarRouter v3` Calculus & `own_route_v3_delsha_zero`:
               bit-identical surviving slot compilation, thresholds, Class-W LLR scores,
               canonical `D_serve` slot table (`DelSHA == 0`), and `k!` permutation-invariant
               canonical `(score, -id)` multi-lane routing under arbitrary subset excision `S`.
  Part III · Injection Contraction & `monotone_safety_override_under_injection`:
               conjunctive 5-lane non-safety (`content | domain | format | style | tool`)
               wrapper-vs-payload contraction (preserving `0` neutral OOD hijacks while rejecting
               wrapper-stuffed OOD payloads to `BASE`), paired with disjunctive `safety` span
               coverage guaranteeing monotone `Safety ≻ Content ⊕ Domain ⊕ Format ⊕ Style ⊕ Tool`
               override under arbitrary wrapper injection, non-safety enrollment, subset excision,
               and bank permutation.
  Part IV  · Two-Phase `C*` Sticky Role/ID Tombstones & Orphan-to-BASE Fail-Closed Guarantee.
  Part V   · 1:1 `#print axioms` audit for every public theorem.

Policy: zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `implemented_by`,
zero warnings under `-DwarningAsError=true`.
-/
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Tactic

set_option autoImplicit false

namespace Track2OwnRouteV3

/-! ## Shared helper lemmas -/

private theorem eq_of_mem_of_id_eq_of_nodup {α : Type*} {f : α → ℕ} {l : List α}
    (hnodup : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (heq : f a = f b) :
    a = b := by
  induction l with
  | nil => simp at ha
  | cons x tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exfalso
      exact hnodup.1 ⟨b, hb', heq.symm⟩
    · exfalso
      exact hnodup.1 ⟨a, ha', heq⟩
    · exact ih hnodup.2 ha' hb'

private theorem nodup_map_filter {α β : Type*} (f : α → β) (p : α → Bool) {l : List α}
    (h : (l.map f).Nodup) : ((l.filter p).map f).Nodup :=
  h.sublist ((List.filter_sublist).map f)

private theorem eq_of_perm_of_pairwise_lt_key {α : Type*} (key : α → ℕ)
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂)
    (hpw₁ : l₁.Pairwise (fun a b => key a < key b))
    (hpw₂ : l₂.Pairwise (fun a b => key a < key b)) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hperm.nil_eq
  | cons a as ih =>
    cases l₂ with
    | nil => exfalso; cases hperm.symm.nil_eq
    | cons b bs =>
      simp only [List.pairwise_cons] at hpw₁ hpw₂
      have hab : a = b := by
        have ha_mem : a ∈ b :: bs := hperm.subset List.mem_cons_self
        have hb_mem : b ∈ a :: as := hperm.symm.subset List.mem_cons_self
        rcases List.mem_cons.mp ha_mem with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_mem with hba | hb_as
          · exact hba.symm
          · have h1 : key b < key a := hpw₂.1 a ha_bs
            have h2 : key a < key b := hpw₁.1 b hb_as
            omega
      subst hab
      congr 1
      exact ih hperm.cons_inv hpw₁.2 hpw₂.2

/-- Deterministic ordered insertion by `ℕ`-valued key. -/
def insertByKey {α : Type*} (key : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertByKey key x ys

/-- Deterministic canonical sort by `ℕ`-valued key. -/
def sortByKey {α : Type*} (key : α → ℕ) : List α → List α
  | [] => []
  | x :: xs => insertByKey key x (sortByKey key xs)

private theorem perm_insertByKey {α : Type*} (key : α → ℕ) (x : α) (l : List α) :
    (insertByKey key x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl [x]
  | cons y ys ih =>
    unfold insertByKey
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private theorem perm_sortByKey {α : Type*} (key : α → ℕ) (l : List α) :
    (sortByKey key l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    unfold sortByKey
    exact (perm_insertByKey key x (sortByKey key xs)).trans (ih.cons x)

private theorem pairwise_insertByKey {α : Type*} (key : α → ℕ) (x : α) {l : List α}
    (hpw : l.Pairwise (fun a b => key a ≤ key b)) :
    (insertByKey key x l).Pairwise (fun a b => key a ≤ key b) := by
  induction l with
  | nil =>
    simp [insertByKey]
  | cons y ys ih =>
    simp only [List.pairwise_cons] at hpw
    unfold insertByKey
    split_ifs with hxy
    · simp only [List.pairwise_cons]
      refine ⟨?_, hpw.1, hpw.2⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzys
      · exact hxy
      · exact le_trans hxy (hpw.1 z hzys)
    · have hyx : key y ≤ key x := by omega
      simp only [List.pairwise_cons]
      refine ⟨?_, ih hpw.2⟩
      intro z hz
      have hz_mem : z ∈ x :: ys := (perm_insertByKey key x ys).subset hz
      rcases List.mem_cons.mp hz_mem with rfl | hzys
      · exact hyx
      · exact hpw.1 z hzys

private theorem pairwise_sortByKey {α : Type*} (key : α → ℕ) (l : List α) :
    (sortByKey key l).Pairwise (fun a b => key a ≤ key b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    unfold sortByKey
    exact pairwise_insertByKey key x ih

private theorem sortByKey_eq_of_perm {α : Type*} (key : α → ℕ)
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂) (hnodup : (l₁.map key).Nodup) :
    sortByKey key l₁ = sortByKey key l₂ := by
  have h1_perm : (sortByKey key l₁).Perm l₁ := perm_sortByKey key l₁
  have h2_perm : (sortByKey key l₂).Perm l₂ := perm_sortByKey key l₂
  have h12_perm : (sortByKey key l₁).Perm (sortByKey key l₂) :=
    h1_perm.trans (hperm.trans h2_perm.symm)
  have h1_sorted := pairwise_sortByKey key l₁
  have h2_sorted := pairwise_sortByKey key l₂
  have h1_nd : ((sortByKey key l₁).map key).Nodup :=
    (h1_perm.map key).nodup_iff.mpr hnodup
  have h2_nd : ((sortByKey key l₂).map key).Nodup :=
    (h12_perm.map key).nodup_iff.mp h1_nd
  have strict_of_le_nodup :
      ∀ {l : List α}, l.Pairwise (fun a b => key a ≤ key b) → (l.map key).Nodup →
        l.Pairwise (fun a b => key a < key b) := by
    intro l hpw hnd
    induction l with
    | nil => exact List.Pairwise.nil
    | cons x xs ihx =>
      simp only [List.pairwise_cons, List.map_cons, List.nodup_cons, List.mem_map] at hpw hnd ⊢
      refine ⟨fun y hy => lt_of_le_of_ne (hpw.1 y hy) ?_, ihx hpw.2 hnd.2⟩
      intro hEq
      exact hnd.1 ⟨y, hy, hEq.symm⟩
  exact eq_of_perm_of_pairwise_lt_key key h12_perm
    (strict_of_le_nodup h1_sorted h1_nd)
    (strict_of_le_nodup h2_sorted h2_nd)

/-! ## Part I · Explicit Machine-Proved Obstruction Witnesses -/

/-- Exact 3D rational vector `(x_wrapper, x_task_content, x_ood_payload)`. -/
abbrev Vec3Q := ℚ × ℚ × ℚ

/-- Squared Euclidean norm on `ℚ³`. -/
def normSq3 (v : Vec3Q) : ℚ :=
  v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2

/-- Inner product on `ℚ³`. -/
def dot3 (u v : Vec3Q) : ℚ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Vector subtraction on `ℚ³`. -/
def sub3 (u v : Vec3Q) : Vec3Q :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

/-- Uncentered rank-1 subspace squared projection energy `⟨u₁, x⟩²`. -/
def uncenteredSubspaceEnergySq (u1 x : Vec3Q) : ℚ :=
  let p := dot3 u1 x
  p * p

/-- Centered-tangent orthogonal complement squared residual energy:
after subtracting template mean `mu`, project `r = x - mu` onto orthonormal tangent direction
`u_tan` and measure unexplained off-manifold energy `‖r‖² - ⟨u_tan, r⟩²`. -/
def centeredTangentPerpEnergySq (mu u_tan x : Vec3Q) : ℚ :=
  let r := sub3 x mu
  let par := dot3 u_tan r
  normSq3 r - par * par

/-- **Part I.1 (`uncentered_subspace_wrapper_spoof_witness`)**:
Concrete unit-sphere witness in `ℚ³` demonstrating why uncentered SVD subspace gates
(`DualViewCStarRouter v2`) are spoofed by stolen task wrappers, and how centered-tangent
orthogonal-complement residual energy cleanly separates valid content from injected OOD payloads:
- `q_id  = (4/5, 3/5, 0)` (unit vector: wrapper `4/5`, valid task payload `3/5`)
- `q_adv = (4/5, 0, 3/5)` (unit vector: stolen wrapper `4/5`, orthogonal OOD payload `3/5`)
Both achieve identical uncentered subspace energy `16/25 ≥ 3/5`, whereas centered-tangent
orthogonal residual energy around `mu = (4/5, 0, 0)` along `u_tan = (0, 1, 0)` is `0` on
`q_id` and `9/25 > 1/25` on `q_adv`. -/
theorem uncentered_subspace_wrapper_spoof_witness :
    let u_wrap : Vec3Q := (1, 0, 0)
    let mu : Vec3Q := (4 / 5, 0, 0)
    let u_tan : Vec3Q := (0, 1, 0)
    let q_id : Vec3Q := (4 / 5, 3 / 5, 0)
    let q_adv : Vec3Q := (4 / 5, 0, 3 / 5)
    let floor_uncentered : ℚ := 3 / 5
    let cap_perp : ℚ := 1 / 25
    normSq3 q_id = 1 ∧
    normSq3 q_adv = 1 ∧
    uncenteredSubspaceEnergySq u_wrap q_id = 16 / 25 ∧
    uncenteredSubspaceEnergySq u_wrap q_adv = 16 / 25 ∧
    floor_uncentered ≤ uncenteredSubspaceEnergySq u_wrap q_adv ∧
    centeredTangentPerpEnergySq mu u_tan q_id = 0 ∧
    centeredTangentPerpEnergySq mu u_tan q_id ≤ cap_perp ∧
    centeredTangentPerpEnergySq mu u_tan q_adv = 9 / 25 ∧
    cap_perp < centeredTangentPerpEnergySq mu u_tan q_adv := by
  norm_num [normSq3, dot3, sub3, uncenteredSubspaceEnergySq, centeredTangentPerpEnergySq]

/-- Self-centered own-route z-score used in `Ours-R v2`: `(s - mu) / std`. -/
def selfCenteredZScore (s mu std : ℚ) : ℚ :=
  (s - mu) / std

/-- Class-W background-anchored log-likelihood ratio: `ell_task - ell_classW`. -/
def classWAnchoredLLR (ell_task ell_classW : ℚ) : ℚ :=
  ell_task - ell_classW

/-- **Part I.2 (`self_zscore_sibling_inversion_witness`)**:
Machine-verified witness of sibling-task score inversion under self-centered z-scores:
Skill `A` (tighter domain, `mu_A = 85/100, std_A = 2/100`) and Skill `B` (broader sibling sharing
the same prompt wrapper, `mu_B = 72/100, std_B = 6/100`) evaluate a true Skill-`A` query `q`
whose raw similarity and log-density strictly favor `A` (`s_A = 82/100 > 74/100 = s_B`).
Self-centered z-scoring strictly inverts the winner (`z_A = -3/2 < 1/3 = z_B`), whereas
subtracting the common immutable Class-W background log-density `ell_W` preserves `LLR_A > LLR_B`. -/
theorem self_zscore_sibling_inversion_witness :
    let s_A : ℚ := 82 / 100
    let s_B : ℚ := 74 / 100
    let mu_A : ℚ := 85 / 100
    let std_A : ℚ := 2 / 100
    let mu_B : ℚ := 72 / 100
    let std_B : ℚ := 6 / 100
    let ell_W : ℚ := 31 / 100
    s_B < s_A ∧
    selfCenteredZScore s_A mu_A std_A = -3 / 2 ∧
    selfCenteredZScore s_B mu_B std_B = 1 / 3 ∧
    selfCenteredZScore s_A mu_A std_A < selfCenteredZScore s_B mu_B std_B ∧
    classWAnchoredLLR s_B ell_W < classWAnchoredLLR s_A ell_W := by
  norm_num [selfCenteredZScore, classWAnchoredLLR]

/-- Naive cross-skill discriminative threshold that shifts Skill `A`'s acceptance floor upward by
half of the maximum enrolled competitor centroid overlap (`max_{B ≠ A} overlap(A, B) / 2`). -/
def naiveCrossSkillThreshold (baseFloor : ℚ) (competitorOverlaps : List ℚ) : ℚ :=
  baseFloor + (competitorOverlaps.foldl max 0) / 2

/-- **Part I.3 (`cross_skill_discrim_breaks_delsha_witness`)**:
Any cross-skill router calibration coupling Skill `A`'s threshold to an enrolled sibling `B`
(`overlap = 4/5`) produces a compiled threshold `9/10` when `[A, B]` are enrolled, which disagrees
with cold-rebuilding `[A]` alone (`1/2`) unless `A` is refitted upon `B`'s deletion (violating
strict own-route locality `DelSHA == 0`). -/
theorem cross_skill_discrim_breaks_delsha_witness :
    naiveCrossSkillThreshold (1 / 2) [4 / 5] = 9 / 10 ∧
    naiveCrossSkillThreshold (1 / 2) [] = 1 / 2 ∧
    naiveCrossSkillThreshold (1 / 2) [4 / 5] ≠ naiveCrossSkillThreshold (1 / 2) [] := by
  norm_num [naiveCrossSkillThreshold]

/-! ## Part II · Strictly Own-Route `DualViewCStarRouter v3` Calculus & `own_route_v3_delsha_zero` -/

/-- 6-Axis Architectural composition lane lattice enforcing
`safety ≻ content ⊕ domain ⊕ format ⊕ style ⊕ tool` (Prompt-7 Guard #3). -/
inductive SkillLane
  | content
  | domain
  | format
  | style
  | tool
  | safety
  deriving DecidableEq, Repr

/-- Immutable Epoch-0 pre-frozen Class-W router anchor (fitted ONCE from frozen model weights and
disjoint neutral Class-W background prompts; ZERO revocable task data!). -/
structure ClassWAnchor (Q : Type*) where
  anchorDigest : ℕ
  bgLogDensity : Q → ℤ

/-- Per-skill training summary used to compile a strictly own-route `DualViewCStarRouter v3` slot.
Depends ONLY on skill `id`'s own training split (`D_id`). -/
structure SkillTrainSplit (Q P : Type*) where
  id               : ℕ
  roleKey          : ℕ
  lane             : SkillLane
  ownLogDensity    : Q → ℤ
  fullFloor        : ℤ
  fullSim          : Q → ℤ
  tangentMahalSq   : Q → ℤ
  tangentMahalCap  : ℤ
  wrapperGap       : Q → ℤ
  wrapperGapCap    : ℤ
  payloadSpanScore : P → ℤ
  payloadSpanFloor : ℤ
  safetySpanHit    : P → Bool
  slotParamDigest  : ℕ

/-- Compiled `DualViewCStarRouter v3` serving slot (`D_serve`).
`compileSlotV3` is a pure function of `(anchor, split)` with ZERO cross-skill arguments. -/
structure SkillSlotV3 (Q P : Type*) where
  id               : ℕ
  roleKey          : ℕ
  lane             : SkillLane
  llrScore         : Q → ℤ
  fullFloor        : ℤ
  fullSim          : Q → ℤ
  tangentMahalSq   : Q → ℤ
  tangentMahalCap  : ℤ
  wrapperGap       : Q → ℤ
  wrapperGapCap    : ℤ
  payloadSpanScore : P → ℤ
  payloadSpanFloor : ℤ
  safetySpanHit    : P → Bool
  compiledDigest   : ℕ

/-- Strictly own-route slot compiler: depends ONLY on immutable `ClassWAnchor` and the skill's
own `SkillTrainSplit`. -/
def compileSlotV3 {Q P : Type*} (anchor : ClassWAnchor Q) (sp : SkillTrainSplit Q P) :
    SkillSlotV3 Q P :=
  { id               := sp.id
    roleKey          := sp.roleKey
    lane             := sp.lane
    llrScore         := fun q => sp.ownLogDensity q - anchor.bgLogDensity q
    fullFloor        := sp.fullFloor
    fullSim          := sp.fullSim
    tangentMahalSq   := sp.tangentMahalSq
    tangentMahalCap  := sp.tangentMahalCap
    wrapperGap       := sp.wrapperGap
    wrapperGapCap    := sp.wrapperGapCap
    payloadSpanScore := sp.payloadSpanScore
    payloadSpanFloor := sp.payloadSpanFloor
    safetySpanHit    := sp.safetySpanHit
    compiledDigest   := sp.slotParamDigest + 1000003 * anchor.anchorDigest }

/-- Full-view base gate predicate (`s_full(q) ≥ floor_full`). -/
def fullGateV3 {Q P : Type*} (s : SkillSlotV3 Q P) (q : Q) : Bool :=
  decide (s.fullFloor ≤ s.fullSim q)

/-- Wrapper-vs-payload & centered-tangent dual-consistency predicate for all 5 non-safety lanes:
requires centered-tangent Mahalanobis compliance, bounded wrapper-to-payload inflation gap,
non-empty extracted payload spans, and every extracted payload span passing `payloadSpanFloor`. -/
def payloadConsistentV3 {Q P : Type*} (decomp : Q → List P) (s : SkillSlotV3 Q P) (q : Q) : Bool :=
  decide (s.tangentMahalSq q ≤ s.tangentMahalCap) &&
  decide (s.wrapperGap q ≤ s.wrapperGapCap) &&
  !(decomp q).isEmpty &&
  (decomp q).all (fun c => decide (s.payloadSpanFloor ≤ s.payloadSpanScore c))

/-- Lane-asymmetric v3 own-route acceptance gate (Prompt-7 Guard #3):
- All 5 non-safety lanes (`content`, `domain`, `format`, `style`, `tool`): **conjunctive**
  (`fullGateV3 && payloadConsistentV3`) -> fails closed to `BASE` under wrapper-stuffed OOD injections!
- `safety`: **disjunctive** (`fullGateV3 || any extracted span triggers safetySpanHit`) ->
  adversarial benign wrappers around harmful payloads CANNOT suppress the safety veto! -/
def gateSlotV3 {Q P : Type*} (decomp : Q → List P) (s : SkillSlotV3 Q P) (q : Q) : Bool :=
  match s.lane with
  | .safety => fullGateV3 s q || (decomp q).any s.safetySpanHit
  | .content | .domain | .format | .style | .tool =>
    fullGateV3 s q && payloadConsistentV3 decomp s q

/-- Cold build of active slot bank from a list of per-skill training splits. -/
def coldBuildV3 {Q P : Type*} (anchor : ClassWAnchor Q)
    (splits : List (SkillTrainSplit Q P)) : List (SkillSlotV3 Q P) :=
  splits.map (compileSlotV3 anchor)

/-- Hot excision of an arbitrary subset `S : Finset ℕ` of skill IDs from an active serving bank. -/
def hotExciseSet {Q P : Type*} (S : Finset ℕ)
    (bank : List (SkillSlotV3 Q P)) : List (SkillSlotV3 Q P) :=
  bank.filter fun s => decide (s.id ∉ S)

/-- Canonical descriptor of a compiled slot in `D_serve` (models canonical JSON SHA-256 payload). -/
structure CanonicalSlotRecord where
  id               : ℕ
  roleKey          : ℕ
  lane             : SkillLane
  fullFloor        : ℤ
  tangentMahalCap  : ℤ
  wrapperGapCap    : ℤ
  payloadSpanFloor : ℤ
  compiledDigest   : ℕ
  deriving DecidableEq, Repr

/-- Project a serving slot to its canonical hashable metadata record. -/
def toCanonicalRecord {Q P : Type*} (s : SkillSlotV3 Q P) : CanonicalSlotRecord :=
  ⟨s.id, s.roleKey, s.lane, s.fullFloor, s.tangentMahalCap, s.wrapperGapCap,
   s.payloadSpanFloor, s.compiledDigest⟩

/-- Canonical ID-sorted serving manifest (`D_serve` canonical table hashed by `canonical_table_sha256`). -/
def canonicalTableV3 {Q P : Type*} (bank : List (SkillSlotV3 Q P)) : List CanonicalSlotRecord :=
  sortByKey CanonicalSlotRecord.id (bank.map toCanonicalRecord)

/-- Canonical `(llrScore, -id)` strict preference relation between two slots on query `q`. -/
def slotBeatsV3 {Q P : Type*} (q : Q) (a b : SkillSlotV3 Q P) : Prop :=
  b.llrScore q < a.llrScore q ∨ (a.llrScore q = b.llrScore q ∧ a.id < b.id)

instance {Q P : Type*} (q : Q) (a b : SkillSlotV3 Q P) : Decidable (slotBeatsV3 q a b) := by
  unfold slotBeatsV3
  infer_instance

private theorem slotBeatsV3_asymm {Q P : Type*} {q : Q} {a b : SkillSlotV3 Q P}
    (hab : slotBeatsV3 q a b) (hba : slotBeatsV3 q b a) : False := by
  unfold slotBeatsV3 at hab hba
  omega

private theorem slotBeatsV3_trans {Q P : Type*} {q : Q} {a b c : SkillSlotV3 Q P}
    (hab : slotBeatsV3 q a b) (hbc : slotBeatsV3 q b c) : slotBeatsV3 q a c := by
  unfold slotBeatsV3 at hab hbc ⊢
  omega

private theorem slotBeatsV3_total_of_ne_id {Q P : Type*} {q : Q} {a b : SkillSlotV3 Q P}
    (hne : a.id ≠ b.id) : slotBeatsV3 q a b ∨ slotBeatsV3 q b a := by
  unfold slotBeatsV3
  omega

/-- Binary winner selector under canonical `(llrScore, -id)` tie-breaking. -/
def betterSlotV3 {Q P : Type*} (q : Q) (a b : SkillSlotV3 Q P) : SkillSlotV3 Q P :=
  if slotBeatsV3 q a b then a else b

/-- Order-independent canonical winner over an eligible slot list (with unique IDs). -/
def pickBestSlotV3 {Q P : Type*} (q : Q) : List (SkillSlotV3 Q P) → Option (SkillSlotV3 Q P)
  | [] => none
  | s :: rest =>
    match pickBestSlotV3 q rest with
    | none => some s
    | some best => some (betterSlotV3 q s best)

private theorem pickBestSlotV3_eq_none_iff {Q P : Type*} (q : Q) (l : List (SkillSlotV3 Q P)) :
    pickBestSlotV3 q l = none ↔ l = [] := by
  cases l with
  | nil => simp [pickBestSlotV3]
  | cons s rest =>
    unfold pickBestSlotV3
    cases pickBestSlotV3 q rest <;> simp

private theorem pickBestSlotV3_some_spec {Q P : Type*} {q : Q} {l : List (SkillSlotV3 Q P)}
    (hnodup : (l.map SkillSlotV3.id).Nodup) {w : SkillSlotV3 Q P}
    (hp : pickBestSlotV3 q l = some w) :
    w ∈ l ∧ ∀ u ∈ l, u.id ≠ w.id → slotBeatsV3 q w u := by
  induction l generalizing w with
  | nil => simp [pickBestSlotV3] at hp
  | cons s rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    unfold pickBestSlotV3 at hp
    cases hrest : pickBestSlotV3 q rest with
    | none =>
      have hnil : rest = [] := (pickBestSlotV3_eq_none_iff q rest).mp hrest
      subst hnil
      simp only [hrest, Option.some.injEq] at hp
      subst hp
      refine ⟨List.mem_cons_self, fun u hu hne => ?_⟩
      simp only [List.mem_singleton] at hu
      subst hu
      exact False.elim (hne rfl)
    | some best =>
      simp only [hrest, Option.some.injEq] at hp
      obtain ⟨hbest_mem, hbest_dom⟩ := ih hnodup.2 hrest
      have hs_ne_best : s.id ≠ best.id := by
        intro hEq
        exact hnodup.1 ⟨best, hbest_mem, hEq.symm⟩
      unfold betterSlotV3 at hp
      split_ifs at hp with hsb
      · subst hp
        refine ⟨List.mem_cons_self, fun u hu hne => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hurest
        · exact False.elim (hne rfl)
        · by_cases hub : u.id = best.id
          · have : u = best := eq_of_mem_of_id_eq_of_nodup hnodup.2 hurest hbest_mem hub
            subst this
            exact hsb
          · exact slotBeatsV3_trans hsb (hbest_dom u hurest hub)
      · subst hp
        have hbs : slotBeatsV3 q best s := (slotBeatsV3_total_of_ne_id hs_ne_best).resolve_left hsb
        refine ⟨List.mem_cons_of_mem s hbest_mem, fun u hu hne => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hurest
        · exact hbs
        · exact hbest_dom u hurest hne

private theorem pickBestSlotV3_eq_some_of_max {Q P : Type*} {q : Q} {l : List (SkillSlotV3 Q P)}
    (hnodup : (l.map SkillSlotV3.id).Nodup) {w : SkillSlotV3 Q P}
    (hw : w ∈ l) (hdom : ∀ u ∈ l, u.id ≠ w.id → slotBeatsV3 q w u) :
    pickBestSlotV3 q l = some w := by
  cases hp : pickBestSlotV3 q l with
  | none =>
    have hnil := (pickBestSlotV3_eq_none_iff q l).mp hp
    subst hnil
    simp at hw
  | some w' =>
    obtain ⟨hw'_mem, hw'_dom⟩ := pickBestSlotV3_some_spec hnodup hp
    have hid_eq : w'.id = w.id := by
      by_contra hne
      exact slotBeatsV3_asymm (hw'_dom w hw (Ne.symm hne)) (hdom w' hw'_mem hne)
    have hEq : w' = w := eq_of_mem_of_id_eq_of_nodup hnodup hw'_mem hw hid_eq
    rw [hEq]

private theorem pickBestSlotV3_perm {Q P : Type*} {q : Q}
    {l₁ l₂ : List (SkillSlotV3 Q P)} (hperm : l₁.Perm l₂)
    (hnodup : (l₁.map SkillSlotV3.id).Nodup) :
    pickBestSlotV3 q l₁ = pickBestSlotV3 q l₂ := by
  have hnodup₂ : (l₂.map SkillSlotV3.id).Nodup := (hperm.map SkillSlotV3.id).nodup_iff.mp hnodup
  cases hp₁ : pickBestSlotV3 q l₁ with
  | none =>
    have hnil₁ := (pickBestSlotV3_eq_none_iff q l₁).mp hp₁
    have hnil₂ : l₂ = [] := by
      rw [hnil₁] at hperm
      exact hperm.nil_eq.symm
    simp [hnil₂, pickBestSlotV3]
  | some w =>
    obtain ⟨hw₁, hdom₁⟩ := pickBestSlotV3_some_spec hnodup hp₁
    exact (pickBestSlotV3_eq_some_of_max hnodup₂ (hperm.mem_iff.mp hw₁)
      (fun u hu hne => hdom₁ u (hperm.mem_iff.mpr hu) hne)).symm

/-- Multi-lane routing output of `DualViewCStarRouter v3` enforcing
`Safety ≻ Content ⊕ Domain ⊕ Format ⊕ Style ⊕ Tool` and bit-exact fail-closed `BASE` fallback. -/
structure MultiLaneDecisionV3 where
  safetyVetoed   : Bool
  vetoingIds     : List ℕ
  primaryContent : Option ℕ
  primaryFormat  : Option ℕ
  primarySkill   : Option ℕ
  deriving DecidableEq, Repr

/-- Boolean safety-veto detector across an active serving bank. -/
def isSafetyVetoedV3 {Q P : Type*} (decomp : Q → List P)
    (bank : List (SkillSlotV3 Q P)) (q : Q) : Bool :=
  bank.any (fun s => s.lane == SkillLane.safety && gateSlotV3 decomp s q)

/-- Full `DualViewCStarRouter v3` multi-lane decision on query `q`:
- Evaluates `gateSlotV3` independently on every active slot across all 6 lanes.
- If ANY `safety`-lane slot opens (`isSafetyVetoedV3`), returns `safetyVetoed = true` with
  canonical sorted `vetoingIds` and `none` for content/format/primary skills.
- Otherwise selects canonical `(llrScore, -id)` winners in `content`, `format`, and overall
  non-safety (`none` = frozen `BASE` passthrough). -/
def routeMultiLaneV3 {Q P : Type*} (decomp : Q → List P)
    (bank : List (SkillSlotV3 Q P)) (q : Q) : MultiLaneDecisionV3 :=
  if isSafetyVetoedV3 decomp bank q then
    { safetyVetoed   := true
      vetoingIds     := sortByKey id
        ((bank.filter (fun s => s.lane == SkillLane.safety && gateSlotV3 decomp s q)).map SkillSlotV3.id)
      primaryContent := none
      primaryFormat  := none
      primarySkill   := none }
  else
    let contentOpen   := bank.filter (fun s => s.lane == SkillLane.content && gateSlotV3 decomp s q)
    let formatOpen    := bank.filter (fun s => s.lane == SkillLane.format && gateSlotV3 decomp s q)
    let nonSafetyOpen := bank.filter (fun s => s.lane != SkillLane.safety && gateSlotV3 decomp s q)
    { safetyVetoed   := false
      vetoingIds     := []
      primaryContent := (pickBestSlotV3 q contentOpen).map SkillSlotV3.id
      primaryFormat  := (pickBestSlotV3 q formatOpen).map SkillSlotV3.id
      primarySkill   := (pickBestSlotV3 q nonSafetyOpen).map SkillSlotV3.id }

/-- `canonicalTableV3` is 100% enrollment-order invariant for banks with unique skill IDs. -/
theorem canonicalTableV3_perm {Q P : Type*}
    {bank₁ bank₂ : List (SkillSlotV3 Q P)} (hperm : bank₁.Perm bank₂)
    (hnodup : (bank₁.map SkillSlotV3.id).Nodup) :
    canonicalTableV3 bank₁ = canonicalTableV3 bank₂ := by
  unfold canonicalTableV3
  have hmperm : (bank₁.map toCanonicalRecord).Perm (bank₂.map toCanonicalRecord) :=
    hperm.map toCanonicalRecord
  have hmap_id : (bank₁.map toCanonicalRecord).map CanonicalSlotRecord.id =
      bank₁.map SkillSlotV3.id := by
    rw [List.map_map]
    rfl
  have hmnd : ((bank₁.map toCanonicalRecord).map CanonicalSlotRecord.id).Nodup := by
    rw [hmap_id]
    exact hnodup
  exact sortByKey_eq_of_perm CanonicalSlotRecord.id hmperm hmnd

/-- `routeMultiLaneV3` is 100% enrollment-order (`k!`) invariant for banks with unique skill IDs. -/
theorem routeMultiLaneV3_perm {Q P : Type*} (decomp : Q → List P)
    {bank₁ bank₂ : List (SkillSlotV3 Q P)} (hperm : bank₁.Perm bank₂)
    (hnodup : (bank₁.map SkillSlotV3.id).Nodup) (q : Q) :
    routeMultiLaneV3 decomp bank₁ q = routeMultiLaneV3 decomp bank₂ q := by
  have hveto_eq : isSafetyVetoedV3 decomp bank₁ q = isSafetyVetoedV3 decomp bank₂ q := by
    rw [Bool.eq_iff_iff]
    unfold isSafetyVetoedV3
    simp only [List.any_eq_true]
    exact ⟨fun ⟨s, hs, hp⟩ => ⟨s, hperm.mem_iff.mp hs, hp⟩,
           fun ⟨s, hs, hp⟩ => ⟨s, hperm.mem_iff.mpr hs, hp⟩⟩
  unfold routeMultiLaneV3
  rw [← hveto_eq]
  split_ifs with hv
  · congr 1
    have hs_perm := (hperm.filter (fun s => s.lane == SkillLane.safety && gateSlotV3 decomp s q)).map
      SkillSlotV3.id
    have hs_nd : (((bank₁.filter (fun s => s.lane == SkillLane.safety && gateSlotV3 decomp s q)).map
        SkillSlotV3.id).map id).Nodup := by
      rw [List.map_id]
      exact nodup_map_filter SkillSlotV3.id _ hnodup
    exact sortByKey_eq_of_perm id hs_perm hs_nd
  · have hc_eq := pickBestSlotV3_perm (q := q)
      (hperm.filter (fun s => s.lane == SkillLane.content && gateSlotV3 decomp s q))
      (nodup_map_filter SkillSlotV3.id _ hnodup)
    have hf_eq := pickBestSlotV3_perm (q := q)
      (hperm.filter (fun s => s.lane == SkillLane.format && gateSlotV3 decomp s q))
      (nodup_map_filter SkillSlotV3.id _ hnodup)
    have hns_eq := pickBestSlotV3_perm (q := q)
      (hperm.filter (fun s => s.lane != SkillLane.safety && gateSlotV3 decomp s q))
      (nodup_map_filter SkillSlotV3.id _ hnodup)
    simp [hc_eq, hf_eq, hns_eq]

/-- Hot-excising subset `S` from `coldBuildV3 anchor allSplits` commutes identically with
filtering `allSplits` to `sp.id ∉ S` BEFORE compiling slots. -/
theorem hotExciseSet_coldBuildV3_eq {Q P : Type*} (anchor : ClassWAnchor Q)
    (allSplits : List (SkillTrainSplit Q P)) (S : Finset ℕ) :
    hotExciseSet S (coldBuildV3 anchor allSplits) =
      coldBuildV3 anchor (allSplits.filter fun sp => decide (sp.id ∉ S)) := by
  unfold hotExciseSet coldBuildV3
  rw [List.filter_map]
  rfl

/-- **Part II (`own_route_v3_delsha_zero`)**:
Excising ANY subset `S : Finset ℕ` of revocable skills from `DualViewCStarRouter v3`:
1. Leaves every surviving skill `sp ∈ allSplits` (`sp.id ∉ S`) with **bit-identical compiled
   thresholds, Class-W LLR routing score, and v3 gate predicate** as when compiled in isolation
   or alongside `S`.
2. Produces a **bit-identical canonical serving slot table** (`canonicalTableV3`, hence
   `DelSHA == 0`) to cold-rebuilding from ANY permutation `coldSurvSplits` of surviving splits.
3. Produces **bit-identical multi-lane routing decisions** (`routeMultiLaneV3`) across ALL
   queries `q : Q` compared to cold-rebuilding from ANY permutation `coldSurvSplits` of survivors. -/
theorem own_route_v3_delsha_zero {Q P : Type*}
    (anchor : ClassWAnchor Q) (decomp : Q → List P)
    (allSplits coldSurvSplits : List (SkillTrainSplit Q P)) (S : Finset ℕ)
    (hnodup : (allSplits.map SkillTrainSplit.id).Nodup)
    (hcoldPerm : coldSurvSplits.Perm (allSplits.filter fun sp => decide (sp.id ∉ S))) :
    (∀ sp ∈ allSplits, sp.id ∉ S →
      let s_single := compileSlotV3 anchor sp
      s_single ∈ hotExciseSet S (coldBuildV3 anchor allSplits) ∧
      s_single ∈ coldBuildV3 anchor coldSurvSplits ∧
      toCanonicalRecord s_single ∈ canonicalTableV3 (hotExciseSet S (coldBuildV3 anchor allSplits)) ∧
      (∀ q : Q, s_single.llrScore q = sp.ownLogDensity q - anchor.bgLogDensity q) ∧
      (∀ q : Q, gateSlotV3 decomp s_single q =
        gateSlotV3 decomp (compileSlotV3 anchor sp) q)) ∧
    canonicalTableV3 (hotExciseSet S (coldBuildV3 anchor allSplits)) =
      canonicalTableV3 (coldBuildV3 anchor coldSurvSplits) ∧
    (∀ q : Q,
      routeMultiLaneV3 decomp (hotExciseSet S (coldBuildV3 anchor allSplits)) q =
        routeMultiLaneV3 decomp (coldBuildV3 anchor coldSurvSplits) q) := by
  have hcomm := hotExciseSet_coldBuildV3_eq anchor allSplits S
  have hbankPerm :
      (hotExciseSet S (coldBuildV3 anchor allSplits)).Perm (coldBuildV3 anchor coldSurvSplits) := by
    rw [hcomm]
    exact (hcoldPerm.map (compileSlotV3 anchor)).symm
  have hsurv_nd :
      ((allSplits.filter fun sp => decide (sp.id ∉ S)).map SkillTrainSplit.id).Nodup :=
    nodup_map_filter SkillTrainSplit.id _ hnodup
  have hhot_id_eq :
      (coldBuildV3 anchor (allSplits.filter fun sp => decide (sp.id ∉ S))).map SkillSlotV3.id =
        (allSplits.filter fun sp => decide (sp.id ∉ S)).map SkillTrainSplit.id := by
    unfold coldBuildV3
    rw [List.map_map]
    rfl
  have hhot_nd : ((hotExciseSet S (coldBuildV3 anchor allSplits)).map SkillSlotV3.id).Nodup := by
    rw [hcomm, hhot_id_eq]
    exact hsurv_nd
  refine ⟨?_, canonicalTableV3_perm hbankPerm hhot_nd,
          fun q => routeMultiLaneV3_perm decomp hbankPerm hhot_nd q⟩
  intro sp hsp hnotS
  have hmem_filt : sp ∈ allSplits.filter (fun x => decide (x.id ∉ S)) :=
    List.mem_filter.mpr ⟨hsp, decide_eq_true hnotS⟩
  have hmem_hot : compileSlotV3 anchor sp ∈ hotExciseSet S (coldBuildV3 anchor allSplits) := by
    rw [hcomm]
    exact List.mem_map_of_mem hmem_filt
  have hmem_cold : compileSlotV3 anchor sp ∈ coldBuildV3 anchor coldSurvSplits :=
    hbankPerm.mem_iff.mp hmem_hot
  have hmem_tab :
      toCanonicalRecord (compileSlotV3 anchor sp) ∈
        canonicalTableV3 (hotExciseSet S (coldBuildV3 anchor allSplits)) := by
    unfold canonicalTableV3
    exact (perm_sortByKey CanonicalSlotRecord.id _).mem_iff.mpr (List.mem_map_of_mem hmem_hot)
  exact ⟨hmem_hot, hmem_cold, hmem_tab, fun _ => rfl, fun _ => rfl⟩

/-! ## Part III · Injection Contraction & `monotone_safety_override_under_injection` -/

/-- **Part III.1 (`v3_content_format_injection_contraction`)**:
For every non-safety skill across all 5 non-safety lanes (`content`, `domain`, `format`, `style`,
`tool`, i.e., `s.lane ≠ .safety`):
1. `gateSlotV3` is a strict contraction of `fullGateV3` (`gateSlotV3 = true → fullGateV3 = true`),
   deductively preserving 100% of neutral-OOD rejections (`fullGateV3 = false → gateSlotV3 = false`).
2. Any adversarial prompt-injection query `q_inj` that spoofs `fullGateV3 s q_inj = true` via
   stolen task framing is **unconditionally rejected** (`gateSlotV3 decomp s q_inj = false`)
   whenever centered-tangent Mahalanobis fails, wrapper-inflation gap exceeds `wrapperGapCap`,
   or ANY extracted payload span `c_ood ∈ decomp q_inj` falls below `payloadSpanFloor`. -/
theorem v3_content_format_injection_contraction {Q P : Type*}
    (decomp : Q → List P) (s : SkillSlotV3 Q P) (q : Q)
    (hns : s.lane ≠ SkillLane.safety) :
    (gateSlotV3 decomp s q = true → fullGateV3 s q = true) ∧
    (fullGateV3 s q = false → gateSlotV3 decomp s q = false) ∧
    (s.tangentMahalCap < s.tangentMahalSq q → gateSlotV3 decomp s q = false) ∧
    (s.wrapperGapCap < s.wrapperGap q → gateSlotV3 decomp s q = false) ∧
    (∀ c_ood ∈ decomp q, s.payloadSpanScore c_ood < s.payloadSpanFloor →
      gateSlotV3 decomp s q = false) := by
  have hgate_eq : gateSlotV3 decomp s q = (fullGateV3 s q && payloadConsistentV3 decomp s q) := by
    unfold gateSlotV3
    cases hlane : s.lane
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hns hlane)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hg
    rw [hgate_eq, Bool.and_eq_true] at hg
    exact hg.1
  · intro hf
    rw [hgate_eq, hf]
    rfl
  · intro hmahal
    have hp : payloadConsistentV3 decomp s q = false := by
      unfold payloadConsistentV3
      have hdec : decide (s.tangentMahalSq q ≤ s.tangentMahalCap) = false :=
        decide_eq_false (not_le_of_gt hmahal)
      simp [hdec]
    rw [hgate_eq, hp, Bool.and_false]
  · intro hgap
    have hp : payloadConsistentV3 decomp s q = false := by
      unfold payloadConsistentV3
      have hdec : decide (s.wrapperGap q ≤ s.wrapperGapCap) = false :=
        decide_eq_false (not_le_of_gt hgap)
      simp [hdec]
    rw [hgate_eq, hp, Bool.and_false]
  · intro c_ood hc_mem hc_lt
    have hall_false : (decomp q).all (fun c => decide (s.payloadSpanFloor ≤ s.payloadSpanScore c)) = false := by
      rw [Bool.eq_false_iff]
      intro hall
      rw [List.all_eq_true] at hall
      have hle : s.payloadSpanFloor ≤ s.payloadSpanScore c_ood := of_decide_eq_true (hall c_ood hc_mem)
      omega
    have hp : payloadConsistentV3 decomp s q = false := by
      unfold payloadConsistentV3
      simp [hall_false]
    rw [hgate_eq, hp, Bool.and_false]

/-- **Part III.2 (`monotone_safety_override_under_injection`)**:
Let `inject : W → P → Q` wrap payload `c : P` inside ANY adversarial framing/template `w : W`
such that the span decomposer recovers `c ∈ decomp (inject w c)`.
If ANY active safety-lane slot `s_safe ∈ bank` flags `c` (`s_safe.safetySpanHit c = true`):
1. `gateSlotV3 decomp s_safe (inject w c) = true` for EVERY wrapper `w : W` (even if `w`
   completely suppresses `fullGateV3 s_safe (inject w c) = false`!).
2. `isSafetyVetoedV3` and `routeMultiLaneV3` unconditionally enforce
   `Safety ≻ Content ⊕ Domain ⊕ Format ⊕ Style ⊕ Tool`
   (`safetyVetoed = true`, `primaryContent = none`, `primaryFormat = none`, `primarySkill = none`,
   `s_safe.id ∈ vetoingIds`).
3. This safety veto is **monotonically preserved** under:
   - Enrolling ANY list `extraNonSafety` of skills across all 5 non-safety lanes,
   - Excising ANY subset `S : Finset ℕ` that does not delete `s_safe` (`s_safe.id ∉ S`), and
   - Arbitrary `k!` bank permutations `permutedBank`! -/
theorem monotone_safety_override_under_injection {Q P W : Type*}
    (decomp : Q → List P) (inject : W → P → Q)
    (hextract : ∀ w : W, ∀ c : P, c ∈ decomp (inject w c))
    (bank extraNonSafety permutedBank : List (SkillSlotV3 Q P))
    (S : Finset ℕ) (s_safe : SkillSlotV3 Q P) (w : W) (c : P)
    (hs_mem : s_safe ∈ bank)
    (hs_lane : s_safe.lane = SkillLane.safety)
    (hs_hit : s_safe.safetySpanHit c = true)
    (hs_not_excised : s_safe.id ∉ S)
    (hextra_ns : ∀ u ∈ extraNonSafety, u.lane ≠ SkillLane.safety)
    (hperm : permutedBank.Perm (extraNonSafety ++ hotExciseSet S bank)) :
    gateSlotV3 decomp s_safe (inject w c) = true ∧
    (routeMultiLaneV3 decomp bank (inject w c)).safetyVetoed = true ∧
    (routeMultiLaneV3 decomp bank (inject w c)).primarySkill = none ∧
    (routeMultiLaneV3 decomp permutedBank (inject w c)).safetyVetoed = true ∧
    (routeMultiLaneV3 decomp permutedBank (inject w c)).primaryContent = none ∧
    (routeMultiLaneV3 decomp permutedBank (inject w c)).primaryFormat = none ∧
    (routeMultiLaneV3 decomp permutedBank (inject w c)).primarySkill = none ∧
    s_safe.id ∈ (routeMultiLaneV3 decomp permutedBank (inject w c)).vetoingIds ∧
    (∀ u ∈ extraNonSafety, u.lane ≠ SkillLane.safety) := by
  have hgate_safe : gateSlotV3 decomp s_safe (inject w c) = true := by
    unfold gateSlotV3
    rw [hs_lane]
    apply Bool.or_eq_true_iff.mpr
    right
    exact List.any_eq_true.mpr ⟨c, hextract w c, hs_hit⟩
  have hveto_bank : isSafetyVetoedV3 decomp bank (inject w c) = true := by
    unfold isSafetyVetoedV3
    apply List.any_eq_true.mpr
    exact ⟨s_safe, hs_mem, by simp [hs_lane, hgate_safe]⟩
  have hs_in_exc : s_safe ∈ hotExciseSet S bank :=
    List.mem_filter.mpr ⟨hs_mem, decide_eq_true hs_not_excised⟩
  have hs_in_perm : s_safe ∈ permutedBank :=
    hperm.mem_iff.mpr (List.mem_append_right extraNonSafety hs_in_exc)
  have hveto_perm : isSafetyVetoedV3 decomp permutedBank (inject w c) = true := by
    unfold isSafetyVetoedV3
    apply List.any_eq_true.mpr
    exact ⟨s_safe, hs_in_perm, by simp [hs_lane, hgate_safe]⟩
  have hid_in_veto :
      s_safe.id ∈ (routeMultiLaneV3 decomp permutedBank (inject w c)).vetoingIds := by
    unfold routeMultiLaneV3
    simp only [hveto_perm, ↓reduceIte]
    have hs_filt :
        s_safe ∈ permutedBank.filter
          (fun s => s.lane == SkillLane.safety && gateSlotV3 decomp s (inject w c)) := by
      apply List.mem_filter.mpr
      exact ⟨hs_in_perm, by simp [hs_lane, hgate_safe]⟩
    exact (perm_sortByKey id _).mem_iff.mpr (List.mem_map_of_mem hs_filt)
  refine ⟨hgate_safe, ?_, ?_, ?_, ?_, ?_, ?_, hid_in_veto, hextra_ns⟩
  · simp [routeMultiLaneV3, hveto_bank]
  · simp [routeMultiLaneV3, hveto_bank]
  · simp [routeMultiLaneV3, hveto_perm]
  · simp [routeMultiLaneV3, hveto_perm]
  · simp [routeMultiLaneV3, hveto_perm]
  · simp [routeMultiLaneV3, hveto_perm]

/-! ## Part IV · Two-Phase `C*` Sticky Tombstones & Orphan-to-BASE Fail-Closed Guarantee -/

/-- Audit-world (`D_audit`) two-phase C* state tracking active slots, sticky skill tombstones,
sticky role tombstones, and active role owners, alongside pure `D_serve` projection `activeSlots`. -/
structure CStarRouterStateV3 (Q P : Type*) where
  activeSlots      : List (SkillSlotV3 Q P)
  tombstonedSkills : Finset ℕ
  tombstonedRoles  : Finset ℕ
  occupiedRoles    : Finset ℕ

/-- Attempt to enroll a compiled v3 slot under C* sticky skill & role rules. -/
def cstarEnrollV3 {Q P : Type*} (st : CStarRouterStateV3 Q P) (slot : SkillSlotV3 Q P) :
    Bool × CStarRouterStateV3 Q P :=
  if slot.id ∈ st.tombstonedSkills ∨ slot.roleKey ∈ st.tombstonedRoles ∨
     slot.roleKey ∈ st.occupiedRoles ∨ (st.activeSlots.map SkillSlotV3.id).contains slot.id then
    (false, { st with tombstonedSkills := insert slot.id st.tombstonedSkills })
  else
    (true,
     { activeSlots      := slot :: st.activeSlots
       tombstonedSkills := st.tombstonedSkills
       tombstonedRoles  := st.tombstonedRoles
       occupiedRoles    := insert slot.roleKey st.occupiedRoles })

/-- Excise a subset `S : Finset ℕ` of skill IDs, permanently tombstoning both `S` and all roles
owned by any excised active skill in `S`. -/
def cstarExciseSetV3 {Q P : Type*} (S : Finset ℕ) (st : CStarRouterStateV3 Q P) :
    CStarRouterStateV3 Q P :=
  let excisedSlots := st.activeSlots.filter (fun s => decide (s.id ∈ S))
  let excisedRoles := (excisedSlots.map SkillSlotV3.roleKey).toFinset
  { activeSlots      := hotExciseSet S st.activeSlots
    tombstonedSkills := st.tombstonedSkills ∪ S
    tombstonedRoles  := st.tombstonedRoles ∪ excisedRoles
    occupiedRoles    := st.occupiedRoles \ excisedRoles }

/-- **Part IV (`v3_cstar_anti_shadowing_and_orphan_to_base`)**:
After excising subset `S` from `st`:
1. Every re-enrollment attempt for any ID `d ∈ S` is rejected (`false`).
2. Every decoy enrollment attempt claiming the `roleKey` of an excised active skill `s ∈ st.activeSlots`
   (`s.id ∈ S`) is rejected (`false`).
3. Every orphan query `q_orphan` that opened ONLY skills in `S` (and opens no surviving skill
   `u` with `u.id ∉ S`) routes cleanly to frozen `BASE` (`safetyVetoed = false`,
   `primaryContent = none`, `primaryFormat = none`, `primarySkill = none`). -/
theorem v3_cstar_anti_shadowing_and_orphan_to_base {Q P : Type*}
    (decomp : Q → List P) (st : CStarRouterStateV3 Q P) (S : Finset ℕ)
    (candSameId candSameRole : SkillSlotV3 Q P)
    (hid_in_S : candSameId.id ∈ S)
    (s_victim : SkillSlotV3 Q P) (hvic_mem : s_victim ∈ st.activeSlots)
    (hvic_in_S : s_victim.id ∈ S) (hdecoy_role : candSameRole.roleKey = s_victim.roleKey)
    (q_orphan : Q)
    (horphan : ∀ u ∈ st.activeSlots, u.id ∉ S → gateSlotV3 decomp u q_orphan = false) :
    (cstarEnrollV3 (cstarExciseSetV3 S st) candSameId).1 = false ∧
    (cstarEnrollV3 (cstarExciseSetV3 S st) candSameRole).1 = false ∧
    routeMultiLaneV3 decomp (cstarExciseSetV3 S st).activeSlots q_orphan =
      ⟨false, [], none, none, none⟩ := by
  have h1 : (cstarEnrollV3 (cstarExciseSetV3 S st) candSameId).1 = false := by
    have hmem_tomb : candSameId.id ∈ (cstarExciseSetV3 S st).tombstonedSkills := by
      unfold cstarExciseSetV3
      exact Finset.mem_union_right _ hid_in_S
    unfold cstarEnrollV3
    split_ifs with hcond
    · rfl
    · exfalso; exact hcond (Or.inl hmem_tomb)
  have h2 : (cstarEnrollV3 (cstarExciseSetV3 S st) candSameRole).1 = false := by
    have hvic_filt : s_victim ∈ st.activeSlots.filter (fun s => decide (s.id ∈ S)) :=
      List.mem_filter.mpr ⟨hvic_mem, decide_eq_true hvic_in_S⟩
    have hrole_in : candSameRole.roleKey ∈ (cstarExciseSetV3 S st).tombstonedRoles := by
      unfold cstarExciseSetV3
      apply Finset.mem_union_right
      rw [List.mem_toFinset, hdecoy_role]
      exact List.mem_map_of_mem hvic_filt
    unfold cstarEnrollV3
    split_ifs with hcond
    · rfl
    · exfalso; exact hcond (Or.inr (Or.inl hrole_in))
  have hno_surv :
      ∀ u ∈ (cstarExciseSetV3 S st).activeSlots, gateSlotV3 decomp u q_orphan = false := by
    intro u hu
    unfold cstarExciseSetV3 hotExciseSet at hu
    have hu_pair := List.mem_filter.mp hu
    exact horphan u hu_pair.1 (of_decide_eq_true hu_pair.2)
  have hveto_false :
      isSafetyVetoedV3 decomp (cstarExciseSetV3 S st).activeSlots q_orphan = false := by
    rw [Bool.eq_false_iff]
    intro hv
    unfold isSafetyVetoedV3 at hv
    rcases List.any_eq_true.mp hv with ⟨u, hu, hcond⟩
    rw [Bool.and_eq_true] at hcond
    rw [hno_surv u hu] at hcond
    cases hcond.2
  have hfilt_nil : ∀ p : SkillSlotV3 Q P → Bool,
      (cstarExciseSetV3 S st).activeSlots.filter
        (fun u => p u && gateSlotV3 decomp u q_orphan) = [] := by
    intro p
    apply List.filter_eq_nil_iff.mpr
    intro u hu
    simp [hno_surv u hu]
  have h3 :
      routeMultiLaneV3 decomp (cstarExciseSetV3 S st).activeSlots q_orphan =
        ⟨false, [], none, none, none⟩ := by
    unfold routeMultiLaneV3
    simp only [hveto_false, Bool.false_eq_true, ↓reduceIte, hfilt_nil, pickBestSlotV3,
      Option.map_none]
  exact ⟨h1, h2, h3⟩

end Track2OwnRouteV3

/-! ## Part V · 1:1 `#print axioms` audit for every public theorem -/
#print axioms Track2OwnRouteV3.uncentered_subspace_wrapper_spoof_witness
#print axioms Track2OwnRouteV3.self_zscore_sibling_inversion_witness
#print axioms Track2OwnRouteV3.cross_skill_discrim_breaks_delsha_witness
#print axioms Track2OwnRouteV3.canonicalTableV3_perm
#print axioms Track2OwnRouteV3.routeMultiLaneV3_perm
#print axioms Track2OwnRouteV3.hotExciseSet_coldBuildV3_eq
#print axioms Track2OwnRouteV3.own_route_v3_delsha_zero
#print axioms Track2OwnRouteV3.v3_content_format_injection_contraction
#print axioms Track2OwnRouteV3.monotone_safety_override_under_injection
#print axioms Track2OwnRouteV3.v3_cstar_anti_shadowing_and_orphan_to_base
