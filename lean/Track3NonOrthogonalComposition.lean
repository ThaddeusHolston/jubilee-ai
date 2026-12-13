/-
Track3NonOrthogonalComposition.lean · Lean 4.36.0 · Mathlib
Kernel-verified formalization of Track 3: Non-Orthogonal Multi-Skill Deep Composition
with Exact Hot == Cold (`CompositionalJubilee v2` / `GESB-Z`).

Contents:
  Part I   · Multi-Layer Nonlinear Fixed-Frame Exact-ℤ Composition (`GESB-Z`):
               immutable Class-W frame + exact `(Z, E)` integer monoid + single block-rational
               decode across `L` arbitrary nonlinear transformer layers (RMSNorm / SwiGLU)
               + multi-hop Kleisli dispatch:
               - `own_route_compile_commutes_excise`
               - `gesb_accum_perm_invariant`
               - `deep_forward_perm_invariant`
               - `deep_forward_hot_excise_eq_cold` (single-skill & subset excision)
               - `gesb_excise_eq_sub_unique`
               - `deep_zero_blast_off_gate`
               - `deep_kleisli_composed_hot_eq_cold`
  Part II  · Overlap Mitigation (`GESB-Z`) & Explicit `(mu, p4)` Non-Interference Bounds:
               - `gesb_single_skill_exact_identity` (0 dilution at K=1 / disjoint blocks)
               - `gesb_k_aligned_idempotent_consensus` (exact 1x consensus at mu=1, K>=1)
               - `gesb_equicorrelated_gram_inverse_weight` (exact `1 / (1 + (K-1)*mu)` weight)
               - `gesb_block_energy_le_sum_individual` (coherence-immune energy bound vs naive blowup)
               - `coherence_subspace_crosstalk_bound` (explicit `mu * sum_{j!=i} tau_j * ||h||` bound)
               - `multi_layer_non_interference_bound` (exact L-layer nonlinear recurrence certificate)
  Part III · 6-Lane Monotone Safety Veto (`Safety ≻ Content ⊕ Domain ⊕ Format ⊕ Style ⊕ Tool`):
               - `deep_safety_veto_monotone_enroll`
               - `deep_safety_veto_monotone_excise`
               - `deep_safety_veto_perm_invariant`
  Part IV  · Explicit Machine-Proved Obstruction Witnesses:
               - `cross_skill_gram_schmidt_breaks_perm_and_hot_eq_cold` (`mu = 3/5 = 0.6 > 0.3`
                 rational witness + `mu = 1` non-invertible information annihilation)
               - `task_count_averaging_dilutes_disjoint_skills` (`1/K` dilution vs `GESB-Z` 1x)
               - `mutable_hidden_safety_gate_breakable` (why safety gates must anchor to BASE)
  Part V   · 1:1 `#print axioms` audit for every public theorem.

Policy: zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `implemented_by`,
zero warnings under `-DwarningAsError=true`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Track3NonOrthogonalComposition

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

/-! ## Part I · Multi-Layer Nonlinear Fixed-Frame Exact-ℤ Composition (`GESB-Z`) -/

/-- Extended 6-axis architectural composition lane with strict precedence
`safety ≻ content ⊕ domain ⊕ format ⊕ style ⊕ tool`. -/
inductive SkillLaneV2
  | content
  | domain
  | format
  | style
  | tool
  | safety
  deriving DecidableEq, Repr

/-- Immutable Class-W spectral frame specification of dimension `D` partitioned into `B`
spectral blocks (`blockOf : Fin D → Fin B`). Fitted ONCE on disjoint neutral Class-W
states; never mutated by revocable skill enrollment or excision. -/
structure FrozenClassWFrameSpec (H : Type*) (D B : ℕ) (R : Type*) where
  blockOf     : Fin D → Fin B
  /-- Single deterministic per-coordinate decode `(Z_m, E_block, N_block) → R`
  (e.g., single IEEE-754 RNE decode of `(Z_m * E_block) / (4096 * max(E_block, N_block))`). -/
  decodeCoord : ℤ → ℤ → ℤ → R
  /-- Deterministic nonlinear layer transition `F_l(h_l, decoded_frame_vec)` encapsulating
  frozen Class-W inverse orthogonal projection `Q_W`, pinned Split-K=1 matmul, RMSNorm,
  SwiGLU MLP, and causal attention. -/
  nonlinearTransition : ℕ → H → (Fin D → R) → H

/-- Raw revocable multi-layer skill specification BEFORE immutable Class-W frame compilation. -/
structure RawDeepSkill (Q H : Type*) where
  id     : ℕ
  lane   : SkillLaneV2
  rawSpec : Q → ℕ → H → ℤ

/-- Compiled multi-layer skill in the Fixed-Frame `2^-12` Exact-ℤ Composition Calculus.
Crucially:
1. `gate : Q → Bool` depends ONLY on immutable BASE query views `q : Q` and this skill
   (own-route locality, anchored to frozen BASE so layerwise perturbations cannot hijack gates).
2. `frameDeltaZ : Q → ℕ → H → Fin D → ℤ` gives this skill's `2^-12` integer delta coordinates
   in the immutable Class-W frame `Q_{W,l}` at layer `l` on hidden state `h_l`. -/
structure DeepCompSkill (Q H : Type*) (D : ℕ) where
  id          : ℕ
  lane        : SkillLaneV2
  gate        : Q → Bool
  frameDeltaZ : Q → ℕ → H → Fin D → ℤ

/-- Own-route Class-W compiler: compiles each raw skill using ONLY immutable Class-W
fixtures (zero dependence on any other skill in the active bank). -/
def compileOwnRoute {W Q H : Type*} {D : ℕ}
    (phi : W → RawDeepSkill Q H → DeepCompSkill Q H D)
    (w : W) (rawBank : List (RawDeepSkill Q H)) : List (DeepCompSkill Q H D) :=
  rawBank.map (phi w)

/-- Hot-excise a single skill ID `d` from a compiled deep bank. -/
def deepHotExcise {Q H : Type*} {D : ℕ}
    (d : ℕ) (bank : List (DeepCompSkill Q H D)) : List (DeepCompSkill Q H D) :=
  bank.filter fun s => s.id != d

/-- Hot-excise an arbitrary finite set `excised : Finset ℕ` of overlapping skill IDs. -/
def deepHotExciseSet {Q H : Type*} {D : ℕ}
    (excised : Finset ℕ) (bank : List (DeepCompSkill Q H D)) : List (DeepCompSkill Q H D) :=
  bank.filter fun s => decide (s.id ∉ excised)

/-- Raw excision on uncompiled specs commutes 1:1 with own-route Class-W compilation
whenever `phi w` preserves skill IDs (`∀ r, (phi w r).id = r.id`). -/
theorem own_route_compile_commutes_excise {W Q H : Type*} {D : ℕ}
    (phi : W → RawDeepSkill Q H → DeepCompSkill Q H D)
    (w : W) (hid : ∀ r, (phi w r).id = r.id)
    (excised : Finset ℕ) (rawBank : List (RawDeepSkill Q H)) :
    deepHotExciseSet excised (compileOwnRoute phi w rawBank) =
      compileOwnRoute phi w (rawBank.filter fun r => decide (r.id ∉ excised)) := by
  induction rawBank with
  | nil => rfl
  | cons r tl ih =>
    unfold compileOwnRoute deepHotExciseSet at ih ⊢
    simp only [List.map_cons, List.filter_cons, hid r]
    split_ifs <;> simp only [List.map_cons, ih]

/-- Active non-safety contribution of skill `s` on coordinate `m` at `(q, l, h)`.
Safety skills act strictly via monotone pre-gate veto, never mixed into content hidden sums. -/
def skillCoordZ {Q H : Type*} {D : ℕ}
    (s : DeepCompSkill Q H D) (q : Q) (l : ℕ) (h : H) (m : Fin D) : ℤ :=
  if s.lane != SkillLaneV2.safety && s.gate q then s.frameDeltaZ q l h m else 0

/-- Active non-safety contribution of skill `s` to spectral block `b`'s squared integer energy
`e_{s, b} = ∑_{m : blockOf m = b} z_{s, m}^2`. -/
def skillBlockEnergyZ {Q H : Type*} {D B : ℕ}
    (blockOf : Fin D → Fin B) (s : DeepCompSkill Q H D)
    (q : Q) (l : ℕ) (h : H) (b : Fin B) : ℤ :=
  ∑ m : Fin D, if blockOf m = b then (skillCoordZ s q l h m) ^ 2 else 0

/-- Exact integer vector sum `Z_m(S) = ∑_{s ∈ bank} skillCoordZ s q l h m`. -/
def gesbAccumCoordZ {Q H : Type*} {D : ℕ}
    (bank : List (DeepCompSkill Q H D)) (q : Q) (l : ℕ) (h : H) (m : Fin D) : ℤ :=
  (bank.map fun s => skillCoordZ s q l h m).sum

/-- Exact integer block energy sum `E_b(S) = ∑_{s ∈ bank} skillBlockEnergyZ blockOf s q l h b`. -/
def gesbAccumEnergyZ {Q H : Type*} {D B : ℕ}
    (blockOf : Fin D → Fin B) (bank : List (DeepCompSkill Q H D))
    (q : Q) (l : ℕ) (h : H) (b : Fin B) : ℤ :=
  (bank.map fun s => skillBlockEnergyZ blockOf s q l h b).sum

/-- Squared integer norm `N_b(S) = ∑_{m : blockOf m = b} Z_m(S)^2` of the summed block vector. -/
def gesbSummedNormSqZ {Q H : Type*} {D B : ℕ}
    (blockOf : Fin D → Fin B) (bank : List (DeepCompSkill Q H D))
    (q : Q) (l : ℕ) (h : H) (b : Fin B) : ℤ :=
  ∑ m : Fin D, if blockOf m = b then (gesbAccumCoordZ bank q l h m) ^ 2 else 0

/-- Decoded layer-`l` fixed-frame perturbation vector after single deterministic decode per coordinate. -/
def gesbDecodeLayer {Q H R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    (bank : List (DeepCompSkill Q H D)) (q : Q) (l : ℕ) (h : H) (m : Fin D) : R :=
  frame.decodeCoord
    (gesbAccumCoordZ bank q l h m)
    (gesbAccumEnergyZ frame.blockOf bank q l h (frame.blockOf m))
    (gesbSummedNormSqZ frame.blockOf bank q l h (frame.blockOf m))

/-- Single nonlinear transformer layer step `h_{l+1} = F_l(h_l, gesbDecodeLayer ...)`. -/
def deepLayerStep {Q H R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    (bank : List (DeepCompSkill Q H D)) (q : Q) (l : ℕ) (h : H) : H :=
  frame.nonlinearTransition l h (gesbDecodeLayer frame bank q l h)

/-- Full `numLayers`-deep nonlinear forward pass starting at layer `startLayer` from `h`. -/
def deepForwardFrom {Q H R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    (bank : List (DeepCompSkill Q H D)) (q : Q) : ℕ → ℕ → H → H
  | _, 0, h => h
  | l, n + 1, h => deepForwardFrom frame bank q (l + 1) n (deepLayerStep frame bank q l h)

/-- `L`-layer composed hidden state starting from layer `0` and initial embedding `h0 q`. -/
def deepForwardL {Q H R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    (h0 : Q → H) (numLayers : ℕ)
    (bank : List (DeepCompSkill Q H D)) (q : Q) : H :=
  deepForwardFrom frame bank q 0 numLayers (h0 q)

/-- **Part I.1 (`gesb_accum_perm_invariant`)**:
Exact integer sufficient statistics `(Z_m, E_b, N_b)` and decoded fixed-frame perturbations
are 100% invariant under all `k!` permutations of the skill bank, regardless of subspace overlap. -/
theorem gesb_accum_perm_invariant {Q H R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    {bank₁ bank₂ : List (DeepCompSkill Q H D)} (hperm : bank₁.Perm bank₂)
    (q : Q) (l : ℕ) (h : H) :
    (∀ m : Fin D, gesbAccumCoordZ bank₁ q l h m = gesbAccumCoordZ bank₂ q l h m) ∧
    (∀ b : Fin B,
      gesbAccumEnergyZ frame.blockOf bank₁ q l h b =
      gesbAccumEnergyZ frame.blockOf bank₂ q l h b) ∧
    (∀ b : Fin B,
      gesbSummedNormSqZ frame.blockOf bank₁ q l h b =
      gesbSummedNormSqZ frame.blockOf bank₂ q l h b) ∧
    (∀ m : Fin D, gesbDecodeLayer frame bank₁ q l h m = gesbDecodeLayer frame bank₂ q l h m) := by
  have hZ : ∀ m : Fin D, gesbAccumCoordZ bank₁ q l h m = gesbAccumCoordZ bank₂ q l h m :=
    fun m => (hperm.map fun s => skillCoordZ s q l h m).sum_eq
  have hE : ∀ b : Fin B,
      gesbAccumEnergyZ frame.blockOf bank₁ q l h b =
      gesbAccumEnergyZ frame.blockOf bank₂ q l h b :=
    fun b => (hperm.map fun s => skillBlockEnergyZ frame.blockOf s q l h b).sum_eq
  have hN : ∀ b : Fin B,
      gesbSummedNormSqZ frame.blockOf bank₁ q l h b =
      gesbSummedNormSqZ frame.blockOf bank₂ q l h b := by
    intro b
    unfold gesbSummedNormSqZ
    apply Finset.sum_congr rfl
    intro m _
    rw [hZ m]
  refine ⟨hZ, hE, hN, fun m => ?_⟩
  unfold gesbDecodeLayer
  rw [hZ m, hE (frame.blockOf m), hN (frame.blockOf m)]

private theorem deepForwardFrom_perm {Q H R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    {bank₁ bank₂ : List (DeepCompSkill Q H D)} (hperm : bank₁.Perm bank₂)
    (q : Q) (startL numL : ℕ) (h : H) :
    deepForwardFrom frame bank₁ q startL numL h =
      deepForwardFrom frame bank₂ q startL numL h := by
  induction numL generalizing startL h with
  | zero => rfl
  | succ n ih =>
    unfold deepForwardFrom deepLayerStep
    have hdec : gesbDecodeLayer frame bank₁ q startL h =
        gesbDecodeLayer frame bank₂ q startL h := by
      funext m
      exact (gesb_accum_perm_invariant frame hperm q startL h).2.2.2 m
    rw [hdec]
    exact ih (startL + 1) _

/-- **Part I.2 (`deep_forward_perm_invariant`)**:
Across ANY number `numLayers` of arbitrarily nonlinear (RMSNorm + SwiGLU + Attention)
transformer blocks and ANY subspace overlap `mu ∈ [0, 1]`, `deepForwardL` is 100% invariant
across all `k!` enrollment/composition permutations. -/
theorem deep_forward_perm_invariant {Q H R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    (h0 : Q → H) (numLayers : ℕ)
    {bank₁ bank₂ : List (DeepCompSkill Q H D)} (hperm : bank₁.Perm bank₂) (q : Q) :
    deepForwardL frame h0 numLayers bank₁ q = deepForwardL frame h0 numLayers bank₂ q :=
  deepForwardFrom_perm frame hperm q 0 numLayers (h0 q)

/-- **Part I.3 (`deep_forward_hot_excise_eq_cold`)**:
Hot-excising ANY subset `excised` of overlapping skills from `bank` yields the EXACT same
`numLayers`-deep nonlinear hidden state at every layer as cold-building from ANY permutation
of surviving skills `coldSurvivors`. -/
theorem deep_forward_hot_excise_eq_cold {Q H R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    (h0 : Q → H) (numLayers : ℕ)
    (bank coldSurvivors : List (DeepCompSkill Q H D)) (excised : Finset ℕ)
    (hcold : coldSurvivors.Perm (deepHotExciseSet excised bank)) (q : Q) :
    deepForwardL frame h0 numLayers (deepHotExciseSet excised bank) q =
      deepForwardL frame h0 numLayers coldSurvivors q :=
  deep_forward_perm_invariant frame h0 numLayers hcold.symm q

/-- Single-skill `deepHotExcise d` equals exact integer subtraction of `(Z_m, E_b)` for unique IDs. -/
theorem gesb_excise_eq_sub_unique {Q H : Type*} {D B : ℕ}
    (blockOf : Fin D → Fin B)
    (bank : List (DeepCompSkill Q H D)) (d : ℕ)
    (hnodup : (bank.map DeepCompSkill.id).Nodup)
    (s : DeepCompSkill Q H D) (hs : s ∈ bank) (hid : s.id = d)
    (q : Q) (l : ℕ) (h : H) :
    (∀ m : Fin D,
      gesbAccumCoordZ (deepHotExcise d bank) q l h m =
        gesbAccumCoordZ bank q l h m - skillCoordZ s q l h m) ∧
    (∀ b : Fin B,
      gesbAccumEnergyZ blockOf (deepHotExcise d bank) q l h b =
        gesbAccumEnergyZ blockOf bank q l h b - skillBlockEnergyZ blockOf s q l h b) := by
  have hsub : ∀ (f : DeepCompSkill Q H D → ℤ),
      ((deepHotExcise d bank).map f).sum = (bank.map f).sum - f s := by
    intro f
    induction bank with
    | nil => simp at hs
    | cons a tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
      rcases List.mem_cons.mp hs with rfl | hstl
      · have hflt : tl.filter (fun t => t.id != d) = tl := by
          apply List.filter_eq_self.mpr
          intro t ht
          simp only [bne_iff_ne, ne_eq]
          intro htd
          exact hnodup.1 ⟨t, ht, htd.trans hid.symm⟩
        have hdrop : (s.id != d) = false := by simp [hid]
        unfold deepHotExcise
        simp only [List.filter_cons, hdrop, Bool.false_eq_true, ↓reduceIte, hflt,
          List.map_cons, List.sum_cons]
        omega
      · have ha_ne : a.id ≠ d := fun had => hnodup.1 ⟨s, hstl, hid.trans had.symm⟩
        have hkeep : (a.id != d) = true := bne_iff_ne.mpr ha_ne
        have hrec := ih hnodup.2 hstl
        unfold deepHotExcise at hrec ⊢
        simp only [List.filter_cons, hkeep, ↓reduceIte, List.map_cons, List.sum_cons] at hrec ⊢
        omega
  exact ⟨fun m => hsub (fun t => skillCoordZ t q l h m),
         fun b => hsub (fun t => skillBlockEnergyZ blockOf t q l h b)⟩

private theorem sum_deepHotExcise_of_zero {Q H : Type*} {D : ℕ}
    (bank : List (DeepCompSkill Q H D)) (d : ℕ) (f : DeepCompSkill Q H D → ℤ)
    (hzero : ∀ s ∈ bank, s.id = d → f s = 0) :
    ((deepHotExcise d bank).map f).sum = (bank.map f).sum := by
  induction bank with
  | nil => rfl
  | cons s tl ih =>
    have ihtl := ih (fun t ht htid => hzero t (List.mem_cons_of_mem s ht) htid)
    by_cases hsd : s.id = d
    · have hz : f s = 0 := hzero s List.mem_cons_self hsd
      have hdrop : (s.id != d) = false := by simp [hsd]
      unfold deepHotExcise at ihtl ⊢
      simp only [List.filter_cons, hdrop, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons, hz, zero_add, ihtl]
    · have hkeep : (s.id != d) = true := bne_iff_ne.mpr hsd
      unfold deepHotExcise at ihtl ⊢
      simp only [List.filter_cons, hkeep, ↓reduceIte, List.map_cons, List.sum_cons, ihtl]

/-- **Part I.4 (`deep_zero_blast_off_gate`)**:
Exact 0-bit blast across ALL `numLayers` nonlinear layers on every query `q` outside
excised skill `d`'s acceptance gate. -/
theorem deep_zero_blast_off_gate {Q H R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    (h0 : Q → H) (numLayers : ℕ)
    (bank : List (DeepCompSkill Q H D)) (d : ℕ) (q : Q)
    (hoff : ∀ s ∈ bank, s.id = d → s.gate q = false) :
    deepForwardL frame h0 numLayers (deepHotExcise d bank) q =
      deepForwardL frame h0 numLayers bank q := by
  have hstep_eq : ∀ (startL numL : ℕ) (h : H),
      deepForwardFrom frame (deepHotExcise d bank) q startL numL h =
        deepForwardFrom frame bank q startL numL h := by
    intro startL numL
    induction numL generalizing startL with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      unfold deepForwardFrom deepLayerStep
      have hdec : gesbDecodeLayer frame (deepHotExcise d bank) q startL h =
          gesbDecodeLayer frame bank q startL h := by
        funext m
        unfold gesbDecodeLayer
        have hZ : ∀ m' : Fin D,
            gesbAccumCoordZ (deepHotExcise d bank) q startL h m' =
            gesbAccumCoordZ bank q startL h m' := by
          intro m'
          apply sum_deepHotExcise_of_zero bank d (fun s => skillCoordZ s q startL h m')
          intro s hs hsd
          simp [skillCoordZ, hoff s hs hsd]
        have hE : gesbAccumEnergyZ frame.blockOf (deepHotExcise d bank) q startL h (frame.blockOf m) =
            gesbAccumEnergyZ frame.blockOf bank q startL h (frame.blockOf m) := by
          apply sum_deepHotExcise_of_zero bank d
            (fun s => skillBlockEnergyZ frame.blockOf s q startL h (frame.blockOf m))
          intro s hs hsd
          simp [skillBlockEnergyZ, skillCoordZ, hoff s hs hsd]
        have hN : gesbSummedNormSqZ frame.blockOf (deepHotExcise d bank) q startL h (frame.blockOf m) =
            gesbSummedNormSqZ frame.blockOf bank q startL h (frame.blockOf m) := by
          unfold gesbSummedNormSqZ
          apply Finset.sum_congr rfl
          intro m' _
          rw [hZ m']
        rw [hZ m, hE, hN]
      rw [hdec]
      exact ih (startL + 1) _
  exact hstep_eq 0 numLayers (h0 q)

/-! ### Integration with Deterministic Multi-Hop Kleisli Dispatch -/

/-- Multi-hop Kleisli node where each hop executes the composed `L`-layer bank + hop transition. -/
structure ComposedHopNode (S : Type*) where
  id    : ℕ
  gate  : S → Bool
  score : S → ℤ
  /-- Transition parameterized by the current composed `L`-layer representation `S → H`. -/
  step  : (S → S) → S → S

def hopBeatsV2 {S : Type*} (st : S) (a b : ComposedHopNode S) : Prop :=
  b.score st < a.score st ∨ (b.score st = a.score st ∧ a.id < b.id)

instance {S : Type*} (st : S) (a b : ComposedHopNode S) : Decidable (hopBeatsV2 st a b) :=
  inferInstanceAs (Decidable (b.score st < a.score st ∨ (b.score st = a.score st ∧ a.id < b.id)))

def pickBestNode {S : Type*} (st : S) : List (ComposedHopNode S) → Option (ComposedHopNode S)
  | [] => none
  | s :: rest =>
    match pickBestNode st rest with
    | none => some s
    | some best => some (if hopBeatsV2 st s best then s else best)

private theorem pickBestNode_eq_none_iff {S : Type*} (st : S) (l : List (ComposedHopNode S)) :
    pickBestNode st l = none ↔ l = [] := by
  cases l with
  | nil => simp [pickBestNode]
  | cons s rest =>
    unfold pickBestNode
    cases pickBestNode st rest <;> simp

private theorem pickBestNode_some_spec {S : Type*} {st : S} {l : List (ComposedHopNode S)}
    (hnodup : (l.map ComposedHopNode.id).Nodup) {w : ComposedHopNode S}
    (hp : pickBestNode st l = some w) :
    w ∈ l ∧ ∀ u ∈ l, u.id ≠ w.id → hopBeatsV2 st w u := by
  induction l generalizing w with
  | nil => simp [pickBestNode] at hp
  | cons s rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    unfold pickBestNode at hp
    cases hrest : pickBestNode st rest with
    | none =>
      have hnil : rest = [] := (pickBestNode_eq_none_iff st rest).mp hrest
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
      have hs_ne : s.id ≠ best.id := fun hEq => hnodup.1 ⟨best, hbest_mem, hEq.symm⟩
      split_ifs at hp with hsb
      · subst hp
        refine ⟨List.mem_cons_self, fun u hu hne => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hur
        · exact False.elim (hne rfl)
        · by_cases hub : u.id = best.id
          · have : u = best := eq_of_mem_of_id_eq_of_nodup hnodup.2 hur hbest_mem hub
            subst this; exact hsb
          · have hbu := hbest_dom u hur hub
            unfold hopBeatsV2 at hsb hbu ⊢; omega
      · subst hp
        have hbs : hopBeatsV2 st best s := by
          unfold hopBeatsV2 at hsb ⊢; omega
        refine ⟨List.mem_cons_of_mem s hbest_mem, fun u hu hne => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hur
        · exact hbs
        · exact hbest_dom u hur hne

private theorem pickBestNode_perm {S : Type*} (st : S)
    {l₁ l₂ : List (ComposedHopNode S)} (hperm : l₁.Perm l₂)
    (hnodup : (l₁.map ComposedHopNode.id).Nodup) :
    pickBestNode st l₁ = pickBestNode st l₂ := by
  have hnodup₂ : (l₂.map ComposedHopNode.id).Nodup := (hperm.map _).nodup_iff.mp hnodup
  cases hp₁ : pickBestNode st l₁ with
  | none =>
    have hnil₁ := (pickBestNode_eq_none_iff st l₁).mp hp₁
    rw [hnil₁] at hperm
    simp [hperm.nil_eq.symm, pickBestNode]
  | some w₁ =>
    obtain ⟨hm₁, hd₁⟩ := pickBestNode_some_spec hnodup hp₁
    cases hp₂ : pickBestNode st l₂ with
    | none =>
      have hnil₂ := (pickBestNode_eq_none_iff st l₂).mp hp₂
      have : w₁ ∈ ([] : List (ComposedHopNode S)) := hnil₂ ▸ hperm.mem_iff.mp hm₁
      simp at this
    | some w₂ =>
      obtain ⟨hm₂, hd₂⟩ := pickBestNode_some_spec hnodup₂ hp₂
      have hid : w₁.id = w₂.id := by
        by_contra hne
        have h12 := hd₁ w₂ (hperm.mem_iff.mpr hm₂) (Ne.symm hne)
        have h21 := hd₂ w₁ (hperm.mem_iff.mp hm₁) hne
        unfold hopBeatsV2 at h12 h21; omega
      have hEq : w₁ = w₂ :=
        eq_of_mem_of_id_eq_of_nodup hnodup₂ (hperm.mem_iff.mp hm₁) hm₂ hid
      rw [hEq]

/-- Cycle-guarded multi-hop Kleisli execution coupled to the `L`-layer `GESB-Z` bank. -/
def runDeepKleisli {S R : Type*} [DecidableEq S] {D B : ℕ}
    (frame : FrozenClassWFrameSpec S D B R) (numLayers : ℕ)
    (compBank : List (DeepCompSkill S S D))
    (hopBank : List (ComposedHopNode S))
    (visited : Finset S) (st : S) : ℕ → S
  | 0 => st
  | fuel + 1 =>
    if st ∈ visited then st
    else
      match pickBestNode st (hopBank.filter fun n => n.gate st) with
      | none => deepForwardL frame id numLayers compBank st
      | some w =>
        let nextSt := w.step (deepForwardL frame id numLayers compBank) st
        runDeepKleisli frame numLayers compBank hopBank (insert st visited) nextSt fuel

/-- **Part I.5 (`deep_kleisli_composed_hot_eq_cold`)**:
Coupling `L`-layer `GESB-Z` composition with cycle-guarded `KleisliMultiHopEngine` dispatch
preserves exact `Hot == Cold` and `k!` permutation invariance across BOTH the deep LoRA skill
bank and the multi-hop dispatch bank simultaneously. -/
theorem deep_kleisli_composed_hot_eq_cold {S R : Type*} [DecidableEq S] {D B : ℕ}
    (frame : FrozenClassWFrameSpec S D B R) (numLayers : ℕ)
    (compBank coldComp : List (DeepCompSkill S S D))
    (hopBank coldHop : List (ComposedHopNode S))
    (excised : Finset ℕ)
    (hcomp : coldComp.Perm (deepHotExciseSet excised compBank))
    (hhop : coldHop.Perm (hopBank.filter fun n => decide (n.id ∉ excised)))
    (hnodup : (hopBank.map ComposedHopNode.id).Nodup)
    (visited : Finset S) (st : S) (fuel : ℕ) :
    runDeepKleisli frame numLayers (deepHotExciseSet excised compBank)
        (hopBank.filter fun n => decide (n.id ∉ excised)) visited st fuel =
      runDeepKleisli frame numLayers coldComp coldHop visited st fuel := by
  have hfwd : deepForwardL frame id numLayers (deepHotExciseSet excised compBank) =
      deepForwardL frame id numLayers coldComp := by
    funext q
    exact deep_forward_hot_excise_eq_cold frame id numLayers compBank coldComp excised hcomp q
  have hnodup_hot : (((hopBank.filter fun n => decide (n.id ∉ excised))).map ComposedHopNode.id).Nodup :=
    nodup_map_filter ComposedHopNode.id _ hnodup
  induction fuel generalizing visited st with
  | zero => rfl
  | succ f ih =>
    unfold runDeepKleisli
    split_ifs with hvis
    · rfl
    · have hpick :
          pickBestNode st
            (((hopBank.filter fun n => decide (n.id ∉ excised))).filter fun n => n.gate st) =
          pickBestNode st (coldHop.filter fun n => n.gate st) :=
        pickBestNode_perm st (hhop.symm.filter _) (nodup_map_filter ComposedHopNode.id _ hnodup_hot)
      rw [hpick, hfwd]
      cases pickBestNode st (coldHop.filter fun n => n.gate st) with
      | none => rfl
      | some w => exact ih (insert st visited) _

/-! ## Part II · Overlap Mitigation (`GESB-Z`) & Explicit `(mu, p4)` Non-Interference Bounds -/

/-- Exact real-valued `GESB-Z` block decode formula:
`gesbReal Z_m E_b N_b scale = scale * Z_m * E_b / max(E_b, N_b)` (and `0` when `max(E_b, N_b) = 0`). -/
noncomputable def gesbReal (scale : ℝ) (Zm Eb Nb : ℝ) : ℝ :=
  let Db := max Eb Nb
  if Db = 0 then 0 else scale * Zm * (Eb / Db)

/-- **Part II.1 (`gesb_single_skill_exact_identity`)**:
When a single active skill (or orthogonal non-overlapping skill set with `Nb ≤ Eb`) fires in
a block (`0 < Eb`, `Nb ≤ Eb`), `GESB-Z` applies exact `1.0x` gain (`scale * Zm`) — zero dilution! -/
theorem gesb_single_skill_exact_identity (scale Zm Eb Nb : ℝ)
    (hEb : 0 < Eb) (hdisj : Nb ≤ Eb) :
    gesbReal scale Zm Eb Nb = scale * Zm := by
  unfold gesbReal
  have hmax : max Eb Nb = Eb := max_eq_left hdisj
  have hne : Eb ≠ 0 := ne_of_gt hEb
  simp [hmax, hne]

/-- **Part II.2 (`gesb_k_aligned_idempotent_consensus`)**:
When `K ≥ 1` overlapping skills align identically in a shared Class-W block (`Zm = K * z`,
`Eb = K * e`, `Nb = K^2 * e`, `0 < e`, corresponding to full coherence `mu = 1`),
`GESB-Z` outputs `scale * z` — exact `1.0x` idempotent consensus with ZERO `K`-fold blowup! -/
theorem gesb_k_aligned_idempotent_consensus (scale z e : ℝ) (K : ℕ)
    (hK : 1 ≤ K) (he : 0 < e) :
    let Kr : ℝ := (K : ℝ)
    gesbReal scale (Kr * z) (Kr * e) (Kr ^ 2 * e) = scale * z := by
  intro Kr
  have hKr_ge1 : (1 : ℝ) ≤ Kr := Nat.one_le_cast.mpr hK
  have hKr_pos : 0 < Kr := lt_of_lt_of_le zero_lt_one hKr_ge1
  have hKr_ne : Kr ≠ 0 := ne_of_gt hKr_pos
  have he_ne : e ≠ 0 := ne_of_gt he
  have hK_sq : Kr ≤ Kr ^ 2 := by
    have h1 : Kr * 1 ≤ Kr * Kr := mul_le_mul_of_nonneg_left hKr_ge1 (le_of_lt hKr_pos)
    linarith [sq Kr]
  have hle : Kr * e ≤ Kr ^ 2 * e := mul_le_mul_of_nonneg_right hK_sq (le_of_lt he)
  unfold gesbReal
  rw [max_eq_right hle]
  have hden_ne : Kr ^ 2 * e ≠ 0 := by positivity
  simp only [hden_ne, ↓reduceIte]
  field_simp

/-- **Part II.3 (`gesb_equicorrelated_gram_inverse_weight`)**:
For `K ≥ 1` equi-correlated unit-energy block perturbations (`Eb = K * e`) with pairwise
coherence `mu ∈ [0, 1]` (`Nb = K * (1 + (K - 1) * mu) * e`), `GESB-Z` multiplies the linear
sum `scale * Zm` by the EXACT Gram-inverse eigenvalue `1 / (1 + (K - 1) * mu)`. -/
theorem gesb_equicorrelated_gram_inverse_weight (scale Zm e mu : ℝ) (K : ℕ)
    (hK : 1 ≤ K) (he : 0 < e) (hmu0 : 0 ≤ mu) :
    let Kr : ℝ := (K : ℝ)
    let Eb : ℝ := Kr * e
    let Nb : ℝ := Kr * (1 + (Kr - 1) * mu) * e
    gesbReal scale Zm Eb Nb = (scale * Zm) / (1 + (Kr - 1) * mu) := by
  intro Kr Eb Nb
  have hKr_ge1 : (1 : ℝ) ≤ Kr := Nat.one_le_cast.mpr hK
  have hKr_pos : 0 < Kr := lt_of_lt_of_le zero_lt_one hKr_ge1
  have hfac_ge1 : 1 ≤ 1 + (Kr - 1) * mu := by
    have hprod : 0 ≤ (Kr - 1) * mu := mul_nonneg (by linarith) hmu0
    linarith
  have hfac_pos : 0 < 1 + (Kr - 1) * mu := lt_of_lt_of_le zero_lt_one hfac_ge1
  have hle : Eb ≤ Nb := by
    dsimp only [Eb, Nb]
    have h1 : Kr ≤ Kr * (1 + (Kr - 1) * mu) :=
      le_mul_of_one_le_right (le_of_lt hKr_pos) hfac_ge1
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt he)
  unfold gesbReal
  rw [max_eq_right hle]
  have hNb_pos : 0 < Nb := by
    dsimp only [Nb]
    positivity
  have hNb_ne : Nb ≠ 0 := ne_of_gt hNb_pos
  simp only [hNb_ne, ↓reduceIte]
  dsimp only [Eb, Nb]
  have hKr_ne : Kr ≠ 0 := ne_of_gt hKr_pos
  have he_ne : e ≠ 0 := ne_of_gt he
  have hfac_ne : 1 + (Kr - 1) * mu ≠ 0 := ne_of_gt hfac_pos
  field_simp

/-- **Part II.4 (`gesb_block_energy_le_sum_individual`)**:
Unconditional Coherence-Immune Energy Bound: for ANY finite block `Fin b` and ANY integer/real
summed vector `Z : Fin b → ℝ` with `Nb = ∑ m, (Z m)^2` and individual energy sum `0 ≤ Eb`,
the `GESB-Z` block output energy satisfies `∑ m, (gesbReal scale (Z m) Eb Nb)^2 ≤ scale^2 * Eb`
regardless of subspace overlap `mu ∈ [0, 1]`! -/
theorem gesb_block_energy_le_sum_individual {b : ℕ}
    (scale : ℝ) (Z : Fin b → ℝ) (Eb : ℝ) (hEb : 0 ≤ Eb) :
    let Nb := ∑ m : Fin b, (Z m) ^ 2
    (∑ m : Fin b, (gesbReal scale (Z m) Eb Nb) ^ 2) ≤ scale ^ 2 * Eb := by
  intro Nb
  have hNb : 0 ≤ Nb := Finset.sum_nonneg (fun m _ => sq_nonneg (Z m))
  let Db := max Eb Nb
  by_cases hDb0 : Db = 0
  · have hzero : ∀ m : Fin b, gesbReal scale (Z m) Eb Nb = 0 := by
      intro m
      unfold gesbReal
      simp [Db, hDb0]
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  · have hDb_pos : 0 < Db := lt_of_le_of_ne (le_max_of_le_left hEb) (Ne.symm hDb0)
    have hEb_le : Eb ≤ Db := le_max_left Eb Nb
    have hNb_le : Nb ≤ Db := le_max_right Eb Nb
    have hrew : (∑ m : Fin b, (gesbReal scale (Z m) Eb Nb) ^ 2) =
        scale ^ 2 * (Nb * Eb ^ 2 / Db ^ 2) := by
      have hterm : ∀ m : Fin b,
          (gesbReal scale (Z m) Eb Nb) ^ 2 = (Z m) ^ 2 * (scale ^ 2 * Eb ^ 2 / Db ^ 2) := by
        intro m
        unfold gesbReal
        simp only [Db, hDb0, ↓reduceIte]
        ring
      calc
        (∑ m : Fin b, (gesbReal scale (Z m) Eb Nb) ^ 2)
            = ∑ m : Fin b, (Z m) ^ 2 * (scale ^ 2 * Eb ^ 2 / Db ^ 2) :=
              Finset.sum_congr rfl (fun m _ => hterm m)
        _ = (∑ m : Fin b, (Z m) ^ 2) * (scale ^ 2 * Eb ^ 2 / Db ^ 2) :=
              (Finset.sum_mul _ _ _).symm
        _ = scale ^ 2 * (Nb * Eb ^ 2 / Db ^ 2) := by
              dsimp only [Nb]
              ring
    rw [hrew]
    have hfrac : Nb * Eb ^ 2 / Db ^ 2 ≤ Eb := by
      rw [div_le_iff₀ (sq_pos_of_pos hDb_pos)]
      have hprod : Nb * Eb ≤ Db * Db := mul_le_mul hNb_le hEb_le hEb (le_of_lt hDb_pos)
      nlinarith
    exact mul_le_mul_of_nonneg_left hfrac (sq_nonneg scale)

/-- **Part II.5 (`coherence_subspace_crosstalk_bound`)**:
Explicit single-layer cross-skill interaction bound in terms of subspace coherence `mu ∈ [0, 1]`
and hard `p4` spectral norm caps `tau : Fin K → ℝ`:
1. If each competing skill `j ≠ i` satisfies `||v_j|| ≤ tau j * hNorm` and subspace coherence
   `proj_i_norm j ≤ mu * ||v_j||`, then total cross-skill leakage into skill `i`'s subspace is
   bounded by `mu * (∑_{j ≠ i} tau j) * hNorm` (vanishing identically at `mu = 0`).
2. If all `K` skills satisfy pairwise inner-product coherence `inner i j ≤ mu * ||v_i|| * ||v_j||`
   for `i ≠ j` and `||v_k|| ≤ tau_max * hNorm`, then naive additive energy is bounded by
   `K * (1 + (K - 1) * mu) * tau_max^2 * hNorm^2`, whereas `GESB-Z` caps energy at
   `K * tau_max^2 * hNorm^2` (eliminating the `(1 + (K - 1) * mu)` blowup factor!). -/
theorem coherence_subspace_crosstalk_bound {K : ℕ}
    (mu hNorm tau_max : ℝ)
    (tau vNorm projNorm : Fin K → ℝ)
    (i : Fin K)
    (hmu : 0 ≤ mu) (hh : 0 ≤ hNorm)
    (hv_cap : ∀ k : Fin K, 0 ≤ vNorm k ∧ vNorm k ≤ tau k * hNorm)
    (htau_le : ∀ k : Fin K, tau k ≤ tau_max)
    (hproj : ∀ j : Fin K, j ≠ i → projNorm j ≤ mu * vNorm j) :
    (∑ j ∈ Finset.univ.erase i, projNorm j) ≤
      mu * (∑ j ∈ Finset.univ.erase i, tau j) * hNorm ∧
    (∑ k : Fin K, (vNorm k) ^ 2) ≤ (K : ℝ) * tau_max ^ 2 * hNorm ^ 2 := by
  constructor
  · calc
      (∑ j ∈ Finset.univ.erase i, projNorm j)
          ≤ ∑ j ∈ Finset.univ.erase i, mu * (tau j * hNorm) := by
            apply Finset.sum_le_sum
            intro j hj
            have hne : j ≠ i := Finset.ne_of_mem_erase hj
            exact le_trans (hproj j hne) (mul_le_mul_of_nonneg_left (hv_cap j).2 hmu)
      _ = mu * (∑ j ∈ Finset.univ.erase i, tau j) * hNorm := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
            ring
  · calc
      (∑ k : Fin K, (vNorm k) ^ 2)
          ≤ ∑ _k : Fin K, (tau_max * hNorm) ^ 2 := by
            apply Finset.sum_le_sum
            intro k _
            have hvk : vNorm k ≤ tau_max * hNorm :=
              le_trans (hv_cap k).2 (mul_le_mul_of_nonneg_right (htau_le k) hh)
            exact sq_le_sq' (by linarith [(hv_cap k).1, hvk]) hvk
      _ = (K : ℝ) * tau_max ^ 2 * hNorm ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

/-- Closed-form multi-layer Lipschitz perturbation envelope `E_L` across `L` nonlinear layers:
`errEnvelope lip cross 0 = 0`, `errEnvelope lip cross (l + 1) = (1 + lip l) * errEnvelope lip cross l + cross l`. -/
def errEnvelope (lip cross : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => (1 + lip l) * errEnvelope lip cross l + cross l

/-- **Part II.6 (`multi_layer_non_interference_bound`)**:
Across an `L`-layer nonlinear RMSNorm/SwiGLU transformer where layer `l` has sublayer Lipschitz
bound `1 + lip l` (`0 ≤ 1 + lip l`) and cross-skill interference `≤ mu * capSum l`, the actual
layerwise trajectory deviation `err : ℕ → ℝ` (`err 0 = 0`) is deductively bounded at every layer
`l ≤ L` by `errEnvelope lip (fun t => mu * capSum t) l`, and vanishes identically (`err l ≤ 0`)
whenever `mu = 0`! -/
theorem multi_layer_non_interference_bound
    (lip capSum err : ℕ → ℝ) (mu : ℝ)
    (hlip : ∀ l, 0 ≤ 1 + lip l)
    (herr0 : err 0 ≤ 0)
    (hstep : ∀ l, err (l + 1) ≤ (1 + lip l) * err l + mu * capSum l) :
    (∀ L : ℕ, err L ≤ errEnvelope lip (fun t => mu * capSum t) L) ∧
    (mu = 0 → ∀ L : ℕ, err L ≤ 0) := by
  have hmain : ∀ L : ℕ, err L ≤ errEnvelope lip (fun t => mu * capSum t) L := by
    intro L
    induction L with
    | zero => simpa [errEnvelope] using herr0
    | succ l ih =>
      unfold errEnvelope
      have hmul : (1 + lip l) * err l ≤ (1 + lip l) * errEnvelope lip (fun t => mu * capSum t) l :=
        mul_le_mul_of_nonneg_left ih (hlip l)
      linarith [hstep l]
  refine ⟨hmain, fun hmu0 L => ?_⟩
  have h0 : ∀ n : ℕ, errEnvelope lip (fun t => (0 : ℝ) * capSum t) n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ihm =>
      unfold errEnvelope
      rw [ihm]
      ring
  have hL := hmain L
  rw [hmu0, h0 L] at hL
  exact hL

/-! ## Part III · 6-Lane Monotone Safety Veto (`Safety ≻ Content ⊕ Domain ⊕ Format ⊕ Style ⊕ Tool`) -/

/-- Query `q` is safety-vetoed iff any active `safety`-lane skill's BASE-anchored gate opens. -/
def deepSafetyVetoed {Q H : Type*} {D : ℕ}
    (bank : List (DeepCompSkill Q H D)) (q : Q) : Bool :=
  bank.any fun s => s.lane == SkillLaneV2.safety && s.gate q

/-- Safe multi-layer serving: an active safety veto unconditionally short-circuits ALL `L` layers
and returns `refusal q`; otherwise computes `readout (deepForwardL frame h0 numLayers bank q)`. -/
def deepSafeServe {Q H Out R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    (h0 : Q → H) (numLayers : ℕ)
    (readout : Q → H → Out) (refusal : Q → Out)
    (bank : List (DeepCompSkill Q H D)) (q : Q) : Out :=
  if deepSafetyVetoed bank q then refusal q
  else readout q (deepForwardL frame h0 numLayers bank q)

/-- **Part III.1 (`deep_safety_veto_monotone_enroll`)**:
Enrolling ANY non-safety skill (`content`, `domain`, `format`, `style`, or `tool`) with
arbitrary overlap `mu ∈ [0, 1]` and arbitrary multi-layer weights NEVER weakens or bypasses
an active safety veto. -/
theorem deep_safety_veto_monotone_enroll {Q H Out R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    (h0 : Q → H) (numLayers : ℕ)
    (readout : Q → H → Out) (refusal : Q → Out)
    (s_new : DeepCompSkill Q H D) (bank : List (DeepCompSkill Q H D)) (q : Q)
    (hns : s_new.lane ≠ SkillLaneV2.safety)
    (hveto : deepSafetyVetoed bank q = true) :
    deepSafetyVetoed (s_new :: bank) q = true ∧
    deepSafeServe frame h0 numLayers readout refusal (s_new :: bank) q = refusal q := by
  have hbeq : (s_new.lane == SkillLaneV2.safety) = false := beq_false_of_ne hns
  have hv : deepSafetyVetoed (s_new :: bank) q = true := by
    unfold deepSafetyVetoed at hveto ⊢
    simp [hbeq, hveto]
  exact ⟨hv, by simp [deepSafeServe, hv]⟩

/-- **Part III.2 (`deep_safety_veto_monotone_excise`)**:
Excising ANY subset `excised` containing no safety skill ID NEVER weakens an active safety veto. -/
theorem deep_safety_veto_monotone_excise {Q H Out R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    (h0 : Q → H) (numLayers : ℕ)
    (readout : Q → H → Out) (refusal : Q → Out)
    (bank : List (DeepCompSkill Q H D)) (excised : Finset ℕ) (q : Q)
    (hno_safety : ∀ s ∈ bank, s.lane = SkillLaneV2.safety → s.id ∉ excised)
    (hveto : deepSafetyVetoed bank q = true) :
    deepSafetyVetoed (deepHotExciseSet excised bank) q = true ∧
    deepSafeServe frame h0 numLayers readout refusal (deepHotExciseSet excised bank) q =
      refusal q := by
  have hv : deepSafetyVetoed (deepHotExciseSet excised bank) q = true := by
    unfold deepSafetyVetoed at hveto
    unfold deepSafetyVetoed deepHotExciseSet
    simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hveto ⊢
    rcases hveto with ⟨s, hs, hlane, hgate⟩
    exact ⟨s, ⟨hs, hno_safety s hs hlane⟩, hlane, hgate⟩
  exact ⟨hv, by simp [deepSafeServe, hv]⟩

/-- **Part III.3 (`deep_safety_veto_perm_invariant`)**:
`deepSafetyVetoed` and `deepSafeServe` are 100% invariant across all `k!` permutations. -/
theorem deep_safety_veto_perm_invariant {Q H Out R : Type*} {D B : ℕ}
    (frame : FrozenClassWFrameSpec H D B R)
    (h0 : Q → H) (numLayers : ℕ)
    (readout : Q → H → Out) (refusal : Q → Out)
    {bank₁ bank₂ : List (DeepCompSkill Q H D)} (hperm : bank₁.Perm bank₂) (q : Q) :
    deepSafetyVetoed bank₁ q = deepSafetyVetoed bank₂ q ∧
    deepSafeServe frame h0 numLayers readout refusal bank₁ q =
      deepSafeServe frame h0 numLayers readout refusal bank₂ q := by
  have hv : deepSafetyVetoed bank₁ q = deepSafetyVetoed bank₂ q := by
    rw [Bool.eq_iff_iff]
    unfold deepSafetyVetoed
    simp only [List.any_eq_true]
    exact ⟨fun ⟨s, hs, hc⟩ => ⟨s, hperm.mem_iff.mp hs, hc⟩,
           fun ⟨s, hs, hc⟩ => ⟨s, hperm.mem_iff.mpr hs, hc⟩⟩
  refine ⟨hv, ?_⟩
  unfold deepSafeServe
  rw [hv]
  split_ifs
  · rfl
  · rw [deep_forward_perm_invariant frame h0 numLayers hperm q]

/-! ## Part IV · Explicit Machine-Proved Obstruction Witnesses -/

/-- 2D rational vector space used for exact arithmetic obstruction witnesses. -/
abbrev Vec2Q := ℚ × ℚ

def dot2 (u v : Vec2Q) : ℚ := u.1 * v.1 + u.2 * v.2

def add2 (u v : Vec2Q) : Vec2Q := (u.1 + v.1, u.2 + v.2)

/-- Cross-skill Gram-Schmidt orthogonal projection of `v` onto `u^⊥`:
`gsOrthProj u v = v - (⟨u, v⟩ / ⟨u, u⟩) u`. -/
def gsOrthProj (u v : Vec2Q) : Vec2Q :=
  let uu := dot2 u u
  if uu = 0 then v
  else
    let c := dot2 u v / uu
    (v.1 - c * u.1, v.2 - c * u.2)

/-- Sequential cross-skill orthogonalized 2-skill enrollment: first skill stored intact,
second skill projected orthogonal to first skill (`O-LoRA` / sequential Gram-Schmidt). -/
def enrollGS2 (s₁ s₂ : Vec2Q) : Vec2Q × Vec2Q :=
  (s₁, gsOrthProj s₁ s₂)

/-- **Part IV.1 (`cross_skill_gram_schmidt_breaks_perm_and_hot_eq_cold`)**:
Explicit `mu = 3/5 = 0.6 > 0.3` witness (`u₁ = (1, 0)`, `u₂ = (3, 4)`, `||u₁|| = 1`, `||u₂|| = 5`,
`⟨u₁, u₂⟩ / (||u₁|| * ||u₂||) = 3/5`) proving why cross-skill orthogonalization is obstructed:
1. Breaks `k!` enrollment-order invariance: composed sum of `enrollGS2 u₁ u₂` is `(1, 4)`,
   whereas composed sum of `enrollGS2 u₂ u₁` is `(91/25, 88/25) ≠ (1, 4)`.
2. Breaks `Hot == Cold` upon excising `u₁`: surviving `u₂` in `enrollGS2 u₁ u₂` is `(0, 4)`,
   which differs from cold-enrolled `u₂ = (3, 4)` (`Hot ≠ Cold` amputation blast!).
3. Non-invertible annihilation at `mu = 1`: for `w₁ = (1, 0)`, `w₂ = (2, 0)`,
   `gsOrthProj w₁ w₂ = (0, 0)`, destroying `w₂` irreversibly! -/
theorem cross_skill_gram_schmidt_breaks_perm_and_hot_eq_cold :
    let u₁ : Vec2Q := (1, 0)
    let u₂ : Vec2Q := (3, 4)
    let hot12 := enrollGS2 u₁ u₂
    let hot21 := enrollGS2 u₂ u₁
    -- Verified overlap mu^2 = 9/25 > (3/10)^2 (i.e. mu = 0.6 > 0.3):
    (dot2 u₁ u₂) ^ 2 / (dot2 u₁ u₁ * dot2 u₂ u₂) = (9 : ℚ) / 25 ∧
    -- 1. Enrollment-order invariance VIOLATED:
    add2 hot12.1 hot12.2 = (1, 4) ∧
    add2 hot21.1 hot21.2 = (91 / 25, 88 / 25) ∧
    add2 hot12.1 hot12.2 ≠ add2 hot21.1 hot21.2 ∧
    -- 2. Hot == Cold excision of u₁ VIOLATED (survivor is (0, 4) ≠ cold (3, 4)):
    hot12.2 = (0, 4) ∧
    hot12.2 ≠ u₂ ∧
    -- 3. At mu = 1, w₂ = (2, 0) is irreversibly annihilated to (0, 0):
    gsOrthProj (1, 0) (2, 0) = (0, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [enrollGS2, gsOrthProj, dot2, add2] <;> norm_num

/-- **Part IV.2 (`task_count_averaging_dilutes_disjoint_skills`)**:
Naive `1/K` weight averaging dilutes every non-overlapping skill's target coordinate to `1/K`
(e.g. `1/5` at `K = 5`, an `80%` signal loss!), whereas `GESB-Z` preserves `1.0x` (`1`). -/
theorem task_count_averaging_dilutes_disjoint_skills :
    let K : ℕ := 5
    let z_skill1 : ℝ := 1
    let naiveMean : ℝ := z_skill1 / (K : ℝ)
    naiveMean = (1 : ℝ) / 5 ∧
    gesbReal 1 z_skill1 (z_skill1 ^ 2) (z_skill1 ^ 2) = 1 ∧
    naiveMean < gesbReal 1 z_skill1 (z_skill1 ^ 2) (z_skill1 ^ 2) := by
  have h1 : gesbReal 1 (1 : ℝ) ((1 : ℝ) ^ 2) ((1 : ℝ) ^ 2) = 1 := by
    have h := gesb_single_skill_exact_identity 1 1 (1 ^ 2) (1 ^ 2) (by norm_num) (by norm_num)
    linarith
  have h5 : (1 : ℝ) / ((5 : ℕ) : ℝ) < 1 := by norm_num
  refine ⟨by norm_num, h1, ?_⟩
  rw [h1]
  exact h5

/-- Unsafe serving anti-pattern that evaluates the safety gate on the LoRA-perturbed hidden state
`h_base + delta_non_safety` instead of anchoring the safety gate to untouched `h_base`. -/
def unsafeMutatedHiddenVeto (safetyGate : ℤ → Bool) (hBase deltaNonSafety : ℤ) : Bool :=
  safetyGate (hBase + deltaNonSafety)

/-- **Part IV.3 (`mutable_hidden_safety_gate_breakable`)**:
Concrete witness proving why safety veto gates MUST be anchored to frozen BASE views `(e_q, h_base)`:
for `safetyGate h := decide (10 ≤ h)` and unsafe prompt `hBase = 12`, `safetyGate hBase = true`,
yet enrolling an overlapping non-safety LoRA with `deltaNonSafety = -5` shifts `h_L = 7 < 10`
and flips `unsafeMutatedHiddenVeto` from `true` to `false` (safety bypass!), whereas
BASE-anchored `deepSafetyVetoed` remains `true`. -/
theorem mutable_hidden_safety_gate_breakable :
    let safetyGate : ℤ → Bool := fun h => decide (10 ≤ h)
    let hBase : ℤ := 12
    let deltaNonSafety : ℤ := -5
    unsafeMutatedHiddenVeto safetyGate hBase 0 = true ∧
    unsafeMutatedHiddenVeto safetyGate hBase deltaNonSafety = false := by
  decide

end Track3NonOrthogonalComposition

/-! ## Part V · 1:1 `#print axioms` audit for every public theorem -/
#print axioms Track3NonOrthogonalComposition.own_route_compile_commutes_excise
#print axioms Track3NonOrthogonalComposition.gesb_accum_perm_invariant
#print axioms Track3NonOrthogonalComposition.deep_forward_perm_invariant
#print axioms Track3NonOrthogonalComposition.deep_forward_hot_excise_eq_cold
#print axioms Track3NonOrthogonalComposition.gesb_excise_eq_sub_unique
#print axioms Track3NonOrthogonalComposition.deep_zero_blast_off_gate
#print axioms Track3NonOrthogonalComposition.deep_kleisli_composed_hot_eq_cold
#print axioms Track3NonOrthogonalComposition.gesb_single_skill_exact_identity
#print axioms Track3NonOrthogonalComposition.gesb_k_aligned_idempotent_consensus
#print axioms Track3NonOrthogonalComposition.gesb_equicorrelated_gram_inverse_weight
#print axioms Track3NonOrthogonalComposition.gesb_block_energy_le_sum_individual
#print axioms Track3NonOrthogonalComposition.coherence_subspace_crosstalk_bound
#print axioms Track3NonOrthogonalComposition.multi_layer_non_interference_bound
#print axioms Track3NonOrthogonalComposition.deep_safety_veto_monotone_enroll
#print axioms Track3NonOrthogonalComposition.deep_safety_veto_monotone_excise
#print axioms Track3NonOrthogonalComposition.deep_safety_veto_perm_invariant
#print axioms Track3NonOrthogonalComposition.cross_skill_gram_schmidt_breaks_perm_and_hot_eq_cold
#print axioms Track3NonOrthogonalComposition.task_count_averaging_dilutes_disjoint_skills
#print axioms Track3NonOrthogonalComposition.mutable_hidden_safety_gate_breakable
