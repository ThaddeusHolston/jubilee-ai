import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# V6-M29 (Wall 5): Salted hiding `ExecWitness` commitments

Stage-1 scout `V6-C05` found that the 37-byte `ExecWitness` frame
(`<IBqq` header = seq u32, tag u8, arg0 i64, arg1 i64, then a 16-byte
`state_digest = SHA-256(ledger)[:16]`) is a public, deterministic function of
ledger membership, hence a perfect membership oracle.  This module proves the
fix and its sharp converse.

Model.  A salt `s` is drawn uniformly from a finite set `S`, independently of
the snapshot noise.  A *commitment scheme* is any map `com : S → D → C` from a
salt and a membership-dependent payload `d` to the published field.  The
published transcript of one release is the pair (snapshot `y`, frame `c`).

Results (all `Upper == Lower` / iff statements):

* `transcript_dp_iff_snapshot_dp` — if `com` is hiding, the transcript pair is
  `(γ, δ)`-DP **iff** the snapshot pair is, for *every* `γ, δ` and *every*
  pair of payloads `d, d'` (transcript DP == snapshot DP, exactly).
* `hiding_iff_zero_leak` — sharp converse: hiding is *necessary and
  sufficient* for frames to add zero privacy loss on top of any snapshot law.
* `otp_hiding` — uniformly salted group masking `s + d` (XOR on `Bits n`) is
  hiding; instantiated at the production widths (16-byte digest field,
  32-byte sensitive payload `arg0‖arg1‖digest`, and `n` frames with fresh
  salts).
* Countermodels (one generic `separating` lemma, three instances):
  unsalted digest (`AUROC = 1`, no `(γ, δ < 1)`-DP even when the snapshot is
  perfectly private), header-only leak (`arg0 = H(tid)` left public), and
  salt reuse across two frames.
* `hiding_auc_half` — under hiding with equal snapshot laws, *every*
  transcript scoring rule has `AUROC = 1/2` exactly.

The scout lemmas (`hs_prod_fresh`, `deterministic_snapshot_obstruction`, the
AUROC ceilings) are not re-proved: they concern snapshots; this file handles the
frame channel, so any snapshot-level DP ceiling transfers unchanged through
`transcript_dp_iff_snapshot_dp`.
-/

set_option autoImplicit false

noncomputable section

namespace V6M29

open Finset

/-! ## §0 Events, masses, event-level DP, AUROC -/

section Basics

variable {α : Type*} [Fintype α]

/-- Mass of a Boolean event under a (finite, real-valued) law. -/
def mass (P : α → ℝ) (E : α → Bool) : ℝ := ∑ a, if E a then P a else 0

/-- Event-level `(γ, δ)`-DP for one ordered pair of worlds (`γ = e^ε`). -/
def DPev (γ δ : ℝ) (P Q : α → ℝ) : Prop := ∀ E : α → Bool, mass P E ≤ γ * mass Q E + δ

/-- A probability law on a finite set. -/
def IsProb (P : α → ℝ) : Prop := (∀ a, 0 ≤ P a) ∧ ∑ a, P a = 1

/-- Mann–Whitney kernel: `1` if the positive scores higher, `1/2` on ties. -/
def kern (x y : ℝ) : ℝ := if y < x then 1 else if x = y then 1 / 2 else 0

/-- AUROC of score `s` with positives `~ P` (member world) and negatives `~ Q`. -/
def auc (P Q : α → ℝ) (s : α → ℝ) : ℝ := ∑ a, ∑ b, P a * Q b * kern (s a) (s b)

theorem kern_add_swap (x y : ℝ) : kern x y + kern y x = 1 := by
  rcases lt_trichotomy x y with h | rfl | h
  · simp [kern, h, not_lt.mpr h.le, h.ne]
  · simp [kern]; norm_num
  · simp [kern, h, not_lt.mpr h.le, h.ne]

/-- Identical laws give `AUROC = 1/2` for every scoring rule. -/
theorem auc_self_half (J : α → ℝ) (s : α → ℝ) (hJ : ∑ a, J a = 1) : auc J J s = 1 / 2 := by
  have hswap : ∑ a, ∑ b, J a * J b * kern (s a) (s b)
      = ∑ a, ∑ b, J a * J b * kern (s b) (s a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hk : ∑ a, ∑ b, J a * J b * (kern (s a) (s b) + kern (s b) (s a)) = 1 := by
    simp only [kern_add_swap, mul_one, ← Finset.mul_sum, hJ]
  have h2 : auc J J s + auc J J s = 1 := by
    unfold auc
    nth_rewrite 2 [hswap]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    exact hk
  linarith

/-- Pointwise likelihood-ratio bound gives event-level DP. -/
theorem dp_of_pointwise {γ δ : ℝ} {P Q : α → ℝ} (h : ∀ a, P a ≤ γ * Q a) (hδ : 0 ≤ δ) :
    DPev γ δ P Q := by
  intro E
  unfold mass
  rw [Finset.mul_sum]
  have : ∑ a, (if E a then P a else 0) ≤ ∑ a, γ * (if E a then Q a else 0) :=
    Finset.sum_le_sum fun a _ => by
      split_ifs
      · exact h a
      · simp
  linarith

end Basics

/-! ## §1 Generic salted commitments: frame law, joint transcript law -/

section Generic

variable {S D C Y : Type*} [Fintype S] [Fintype C] [DecidableEq C] [Fintype Y]

/-- Law of the published field when the salt is uniform on `S`. -/
def frameLaw (com : S → D → C) (d : D) (c : C) : ℝ :=
  ((univ.filter fun s => com s d = c).card : ℝ) / (Fintype.card S : ℝ)

/-- Perfect hiding: the frame law does not depend on the payload. -/
def Hiding (com : S → D → C) : Prop := ∀ d d' c, frameLaw com d c = frameLaw com d' c

/-- Transcript law of one release: independent snapshot `y ~ P` and frame. -/
def joint (com : S → D → C) (P : Y → ℝ) (d : D) : Y × C → ℝ :=
  fun p => P p.1 * frameLaw com d p.2

omit [Fintype C] in
theorem frameLaw_nonneg (com : S → D → C) (d : D) (c : C) : 0 ≤ frameLaw com d c := by
  unfold frameLaw; positivity

theorem card_fibers_sum (com : S → D → C) (d : D) :
    ∑ c, (univ.filter fun s => com s d = c).card = Fintype.card S := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem frameLaw_sum_one [Nonempty S] (com : S → D → C) (d : D) :
    ∑ c, frameLaw com d c = 1 := by
  unfold frameLaw
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, card_fibers_sum]
  have hpos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  exact mul_inv_cancel₀ (ne_of_gt hpos)

/-- Simulation identity: every transcript event is a frame-law mixture of snapshot events. -/
theorem joint_mass (com : S → D → C) (P : Y → ℝ) (d : D) (E : Y × C → Bool) :
    mass (joint com P d) E = ∑ c, frameLaw com d c * mass P (fun y => E (y, c)) := by
  unfold mass joint
  conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  split_ifs <;> ring

theorem marginal_mass [Nonempty S] (com : S → D → C) (P : Y → ℝ) (d : D) (E : Y → Bool) :
    mass (joint com P d) (fun p => E p.1) = mass P E := by
  rw [joint_mass]
  show ∑ c, frameLaw com d c * mass P E = mass P E
  rw [← Finset.sum_mul, frameLaw_sum_one, one_mul]

theorem joint_mass_frame (com : S → D → C) (P : Y → ℝ) (d : D) (F : C → Bool)
    (E : Y × C → Bool) (hE : ∀ p, E p = F p.2) :
    mass (joint com P d) E = (∑ y, P y) * mass (frameLaw com d) F := by
  rw [joint_mass]
  simp only [mass, hE]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : F c = true <;> simp [hc, mul_comm]

theorem joint_sum_one [Nonempty S] (com : S → D → C) (d : D) {P : Y → ℝ}
    (hP : ∑ y, P y = 1) : ∑ p, joint com P d p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint, ← Finset.mul_sum, frameLaw_sum_one, mul_one, hP]

omit [Fintype C] [Fintype Y] in
/-- Under hiding the whole transcript law is payload-free. -/
theorem hiding_joint_eq {com : S → D → C} (hH : Hiding com) (P : Y → ℝ) (d d' : D) :
    joint com P d = joint com P d' := by
  funext p; unfold joint; rw [hH d d' p.2]

/-- Snapshot DP is necessary for transcript DP (any `com`, no hiding needed). -/
theorem snapshot_dp_of_transcript_dp [Nonempty S] (com : S → D → C) {γ δ : ℝ}
    {P Q : Y → ℝ} {d d' : D} (h : DPev γ δ (joint com P d) (joint com Q d')) :
    DPev γ δ P Q := by
  intro E
  have := h (fun p => E p.1)
  rwa [marginal_mass, marginal_mass] at this

/-- Hiding lifts snapshot DP to the full transcript with the *same* `(γ, δ)`. -/
theorem transcript_dp_of_snapshot_dp [Nonempty S] {com : S → D → C} (hH : Hiding com)
    {γ δ : ℝ} {P Q : Y → ℝ} (h : DPev γ δ P Q) (d d' : D) :
    DPev γ δ (joint com P d) (joint com Q d') := by
  intro E
  rw [joint_mass, joint_mass]
  have hsum : ∑ c, frameLaw com d c * mass P (fun y => E (y, c))
      ≤ ∑ c, frameLaw com d c * (γ * mass Q (fun y => E (y, c)) + δ) :=
    Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h _) (frameLaw_nonneg _ _ _)
  calc ∑ c, frameLaw com d c * mass P (fun y => E (y, c))
      ≤ ∑ c, frameLaw com d c * (γ * mass Q (fun y => E (y, c)) + δ) := hsum
    _ = ∑ c, (γ * (frameLaw com d' c * mass Q (fun y => E (y, c))) + frameLaw com d' c * δ) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hH d d' c]; ring
    _ = γ * ∑ c, frameLaw com d' c * mass Q (fun y => E (y, c)) + δ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, frameLaw_sum_one, one_mul]

/-- **Main theorem (transcript DP == snapshot DP).** -/
theorem transcript_dp_iff_snapshot_dp [Nonempty S] {com : S → D → C} (hH : Hiding com)
    (γ δ : ℝ) (P Q : Y → ℝ) (d d' : D) :
    DPev γ δ (joint com P d) (joint com Q d') ↔ DPev γ δ P Q :=
  ⟨snapshot_dp_of_transcript_dp com, fun h => transcript_dp_of_snapshot_dp hH h d d'⟩

/-- **Sharp converse.** Hiding is necessary and sufficient for the frame channel
to add zero privacy loss (`(1, 0)`-DP for every snapshot law and every payload pair). -/
theorem hiding_iff_zero_leak [Nonempty S] [Nonempty Y] [DecidableEq Y] (com : S → D → C) :
    Hiding com ↔ ∀ P : Y → ℝ, IsProb P → ∀ d d' : D, DPev 1 0 (joint com P d) (joint com P d') := by
  constructor
  · intro hH P _ d d'
    exact transcript_dp_of_snapshot_dp hH (fun E => by simp) d d'
  · intro h d d' c
    obtain ⟨y0⟩ := ‹Nonempty Y›
    let P : Y → ℝ := fun y => if y = y0 then 1 else 0
    have hP : IsProb P := ⟨fun y => by simp only [P]; split_ifs <;> norm_num, by simp [P]⟩
    have key : ∀ e e' : D, frameLaw com e c ≤ frameLaw com e' c := by
      intro e e'
      have h1 := h P hP e e' (fun p => decide (p.2 = c))
      rw [joint_mass_frame com P e (fun c' => decide (c' = c)) _ (fun _ => rfl),
        joint_mass_frame com P e' (fun c' => decide (c' = c)) _ (fun _ => rfl), hP.2] at h1
      simpa [mass] using h1
    exact le_antisymm (key d d') (key d' d)

/-- Under hiding and equal snapshot laws, every transcript score has AUROC exactly `1/2`. -/
theorem hiding_auc_half [Nonempty S] {com : S → D → C} (hH : Hiding com) {P : Y → ℝ}
    (hP : ∑ y, P y = 1) (d d' : D) (s : Y × C → ℝ) :
    auc (joint com P d) (joint com P d') s = 1 / 2 := by
  rw [hiding_joint_eq hH P d d']
  exact auc_self_half _ s (joint_sum_one com d' hP)

/-! ### Separating frames: one generic countermodel -/

omit [Fintype C] in
theorem frameLaw_zero (com : S → D → C) (d : D) (c : C) {F : C → Bool} {b : Bool}
    (hF : ∀ s, F (com s d) = b) (hc : F c ≠ b) : frameLaw com d c = 0 := by
  have hcard : (univ.filter fun s => com s d = c).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ h
    have := hF s
    rw [h] at this
    exact hc this
  simp [frameLaw, hcard]

/-- If a public test `F` on frames is always true under `d` and always false
under `d'`, no `(γ, δ < 1)`-DP holds for the transcript, whatever the snapshots. -/
theorem separating_breaks_dp [Nonempty S] {com : S → D → C} {F : C → Bool} {d d' : D}
    (hd : ∀ s, F (com s d) = true) (hd' : ∀ s, F (com s d') = false)
    {P Q : Y → ℝ} (hP : IsProb P) (hQ : IsProb Q) {γ δ : ℝ} (hδ : δ < 1) :
    ¬ DPev γ δ (joint com P d) (joint com Q d') := by
  intro h
  have h1 := h (fun p => F p.2)
  rw [joint_mass_frame com P d F _ (fun _ => rfl), joint_mass_frame com Q d' F _ (fun _ => rfl),
    hP.2, hQ.2] at h1
  have m1 : mass (frameLaw com d) F = 1 := by
    unfold mass
    rw [← frameLaw_sum_one com d]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rfl
    · rw [frameLaw_zero com d c hd hc]
  have m0 : mass (frameLaw com d') F = 0 := by
    unfold mass
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs with hc
    · exact frameLaw_zero com d' c hd' (by rw [hc]; decide)
    · rfl
  rw [m1, m0] at h1
  norm_num at h1
  linarith

/-- A separating frame test is a perfect membership attack: `AUROC = 1`. -/
theorem separating_auc_one [Nonempty S] {com : S → D → C} {F : C → Bool} {d d' : D}
    (hd : ∀ s, F (com s d) = true) (hd' : ∀ s, F (com s d') = false)
    {P Q : Y → ℝ} (hP : ∑ y, P y = 1) (hQ : ∑ y, Q y = 1) :
    auc (joint com P d) (joint com Q d') (fun p => if F p.2 then 1 else 0) = 1 := by
  have key : ∀ a b : Y × C,
      joint com P d a * joint com Q d' b * kern (if F a.2 then 1 else 0) (if F b.2 then 1 else 0)
        = joint com P d a * joint com Q d' b := by
    intro a b
    by_cases ha : F a.2 = true
    · by_cases hb : F b.2 = true
      · have : frameLaw com d' b.2 = 0 := frameLaw_zero com d' b.2 hd' (by rw [hb]; decide)
        simp [joint, this]
      · simp [ha, hb, kern]
    · have : frameLaw com d a.2 = 0 := frameLaw_zero com d a.2 hd ha
      simp [joint, this]
  unfold auc
  simp only [key, ← Finset.mul_sum, joint_sum_one com d' hQ, mul_one, joint_sum_one com d hP]

omit [Fintype C] in
/-- A separating test refutes hiding. -/
theorem separating_not_hiding [Nonempty S] {com : S → D → C} {F : C → Bool} {d d' : D}
    (hd : ∀ s, F (com s d) = true) (hd' : ∀ s, F (com s d') = false) : ¬ Hiding com := by
  intro hH
  obtain ⟨s0⟩ := ‹Nonempty S›
  have h1 : frameLaw com d' (com s0 d) = 0 :=
    frameLaw_zero com d' _ hd' (by rw [hd s0]; decide)
  have h2 : 0 < frameLaw com d (com s0 d) := by
    unfold frameLaw
    apply div_pos
    · exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s0, by simp⟩)
    · exact_mod_cast Fintype.card_pos
  rw [hH d d'] at h2
  linarith

end Generic

/-! ## §2 The fix: uniformly salted group masking (one-time pad / XOR) -/

section OTP

variable {G Y : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype Y]

/-- Salted mask `com s d = s + d` (XOR when `G = Bits n`). -/
def otp (s d : G) : G := s + d

theorem otp_fiber (d c : G) : (univ.filter fun s : G => otp s d = c) = {c - d} := by
  ext s
  rw [Finset.mem_filter, Finset.mem_singleton, eq_sub_iff_add_eq]
  simp [otp]

theorem otp_frameLaw (d c : G) : frameLaw (otp (G := G)) d c = 1 / (Fintype.card G : ℝ) := by
  unfold frameLaw; rw [otp_fiber]; simp

/-- **The fix is hiding.** -/
theorem otp_hiding : Hiding (otp (G := G)) := fun d d' c => by
  rw [otp_frameLaw, otp_frameLaw]

theorem otp_transcript_dp_iff (γ δ : ℝ) (P Q : Y → ℝ) (d d' : G) :
    DPev γ δ (joint otp P d) (joint otp Q d') ↔ DPev γ δ P Q := by
  have : Nonempty G := ⟨0⟩
  exact transcript_dp_iff_snapshot_dp otp_hiding γ δ P Q d d'

end OTP

/-! ## §3 Production widths of the 37-byte frame -/

/-- `n` bits under XOR. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-- Masking the 16-byte `state_digest` field. -/
theorem digest16_xor_hiding : Hiding (otp (G := Bits 128)) := otp_hiding

/-- Masking every membership-dependent byte: `arg0 ‖ arg1 ‖ state_digest` (32 bytes). -/
theorem payload32_xor_hiding : Hiding (otp (G := Bits 256)) := otp_hiding

/-- A transcript of `n` frames with fresh independent salts is hiding as a whole. -/
theorem fresh_salts_transcript_hiding (n : ℕ) : Hiding (otp (G := Fin n → Bits 256)) :=
  otp_hiding

theorem digest16_frameLaw (d c : Bits 128) :
    frameLaw (otp (G := Bits 128)) d c = 1 / 2 ^ 128 := by
  rw [otp_frameLaw]
  simp [Bits, ZMod.card]
  norm_num

/-! ## §4 Countermodels -/

section Counter

variable {Y : Type*} [Fintype Y]

/-- Unsalted publication (production `v5.2`): the frame is the digest itself. -/
def unsalted {C : Type*} (_ : Unit) (d : C) : C := d

theorem unsalted_breaks_dp {C : Type*} [Fintype C] [DecidableEq C] {d d' : C} (hne : d ≠ d')
    {P Q : Y → ℝ} (hP : IsProb P) (hQ : IsProb Q) {γ δ : ℝ} (hδ : δ < 1) :
    ¬ DPev γ δ (joint unsalted P d) (joint unsalted Q d') :=
  separating_breaks_dp (com := unsalted) (d := d) (d' := d') (F := fun c => decide (c = d))
    (by intro s; simp [unsalted]) (by intro s; simp [unsalted, hne.symm]) hP hQ hδ

/-- Sharp separation: a perfectly private snapshot (`(1,0)`-DP) still yields no
`(γ, δ < 1)` transcript guarantee once the unsalted digest is published. -/
theorem unsalted_transcript_ne_snapshot {C : Type*} [Fintype C] [DecidableEq C] {d d' : C}
    (hne : d ≠ d') {P : Y → ℝ} (hP : IsProb P) {γ δ : ℝ} (hδ : δ < 1) :
    DPev 1 0 P P ∧ ¬ DPev γ δ (joint unsalted P d) (joint unsalted P d') :=
  ⟨fun E => by simp, unsalted_breaks_dp hne hP hP hδ⟩

theorem unsalted_auroc_one {C : Type*} [Fintype C] [DecidableEq C] {d d' : C} (hne : d ≠ d')
    {P Q : Y → ℝ} (hP : ∑ y, P y = 1) (hQ : ∑ y, Q y = 1) :
    auc (joint unsalted P d) (joint unsalted Q d')
      (fun p => if decide (p.2 = d) then 1 else 0) = 1 :=
  separating_auc_one (com := unsalted) (d := d) (d' := d') (F := fun c => decide (c = d))
    (by intro s; simp [unsalted]) (by intro s; simp [unsalted, hne.symm]) hP hQ

theorem unsalted_not_hiding {C : Type*} [Fintype C] [DecidableEq C] {d d' : C} (hne : d ≠ d') :
    ¬ Hiding (unsalted (C := C)) :=
  separating_not_hiding (com := unsalted) (d := d) (d' := d') (F := fun c => decide (c = d))
    (by intro s; simp [unsalted]) (by intro s; simp [unsalted, hne.symm])

/-- Partial fix: digest masked, header argument (e.g. `arg0 = SHA-256(tid)[:4]`) left public. -/
def headerLeak {G A : Type*} [Add G] (s : G) (da : G × A) : G × A := (s + da.1, da.2)

theorem header_leak_breaks_dp {G A : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq A] {g g' : G} {a a' : A} (hne : a ≠ a') {P Q : Y → ℝ}
    (hP : IsProb P) (hQ : IsProb Q) {γ δ : ℝ} (hδ : δ < 1) :
    ¬ DPev γ δ (joint headerLeak P (g, a)) (joint headerLeak Q (g', a')) := by
  have : Nonempty G := ⟨0⟩
  exact separating_breaks_dp (com := headerLeak) (d := (g, a)) (d' := (g', a'))
    (F := fun c => decide (c.2 = a)) (by intro s; simp [headerLeak])
    (by intro s; simp [headerLeak, hne.symm]) hP hQ hδ

theorem header_leak_auroc_one {G A : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq A] {g g' : G} {a a' : A} (hne : a ≠ a') {P Q : Y → ℝ}
    (hP : ∑ y, P y = 1) (hQ : ∑ y, Q y = 1) :
    auc (joint headerLeak P (g, a)) (joint headerLeak Q (g', a'))
      (fun p => if decide (p.2.2 = a) then 1 else 0) = 1 := by
  have : Nonempty G := ⟨0⟩
  exact separating_auc_one (com := headerLeak) (d := (g, a)) (d' := (g', a'))
    (F := fun c => decide (c.2 = a)) (by intro s; simp [headerLeak])
    (by intro s; simp [headerLeak, hne.symm]) hP hQ

theorem header_leak_not_hiding {G A : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq A] {g g' : G} {a a' : A} (hne : a ≠ a') :
    ¬ Hiding (headerLeak (G := G) (A := A)) := by
  have : Nonempty G := ⟨0⟩
  exact separating_not_hiding (com := headerLeak) (d := (g, a)) (d' := (g', a')) (F := fun c => decide (c.2 = a))
    (by intro s; simp [headerLeak]) (by intro s; simp [headerLeak, hne.symm])

/-- Salt reuse across two frames (e.g. the enroll and the excise frame). -/
def reuse {G : Type*} [Add G] (s : G) (d : Fin 2 → G) : Fin 2 → G := fun i => s + d i

theorem reuse_breaks_dp {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {d d' : Fin 2 → G} (hne : d' 0 - d' 1 ≠ d 0 - d 1) {P Q : Y → ℝ}
    (hP : IsProb P) (hQ : IsProb Q) {γ δ : ℝ} (hδ : δ < 1) :
    ¬ DPev γ δ (joint reuse P d) (joint reuse Q d') := by
  have : Nonempty G := ⟨0⟩
  exact separating_breaks_dp (com := reuse) (d := d) (d' := d')
    (F := fun c => decide (c 0 - c 1 = d 0 - d 1))
    (by intro s; simp [reuse, add_sub_add_left_eq_sub])
    (by intro s; simp [reuse, add_sub_add_left_eq_sub, hne]) hP hQ hδ

theorem reuse_not_hiding {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {d d' : Fin 2 → G} (hne : d' 0 - d' 1 ≠ d 0 - d 1) : ¬ Hiding (reuse (G := G)) := by
  have : Nonempty G := ⟨0⟩
  exact separating_not_hiding (com := reuse) (d := d) (d' := d') (F := fun c => decide (c 0 - c 1 = d 0 - d 1))
    (by intro s; simp [reuse, add_sub_add_left_eq_sub])
    (by intro s; simp [reuse, add_sub_add_left_eq_sub, hne])

end Counter

/-! ## §5 Concrete non-degenerate realizability witnesses -/

/-- Randomized-response snapshot pair (exact `γ = 3`). -/
def rrP : Fin 2 → ℝ := ![3 / 4, 1 / 4]
def rrQ : Fin 2 → ℝ := ![1 / 4, 3 / 4]

theorem rrP_prob : IsProb rrP :=
  ⟨fun a => by fin_cases a <;> norm_num [rrP], by norm_num [rrP, Fin.sum_univ_two]⟩

theorem rrQ_prob : IsProb rrQ :=
  ⟨fun a => by fin_cases a <;> norm_num [rrQ], by norm_num [rrQ, Fin.sum_univ_two]⟩

theorem witness_snapshot_profile : DPev 3 0 rrP rrQ ∧ ¬ DPev 2 0 rrP rrQ := by
  refine ⟨dp_of_pointwise (fun a => by fin_cases a <;> simp [rrP, rrQ] <;> norm_num) le_rfl, ?_⟩
  intro h
  have := h (fun a => decide (a = 0))
  simp [mass, rrP, rrQ] at this
  norm_num at this

/-- The exact snapshot profile (`γ = 3` holds, `γ = 2` fails) transfers verbatim
to the transcript with salted frames over `ZMod 4`, for distinct ledgers `0 ≠ 1`. -/
theorem witness_transcript_profile :
    DPev 3 0 (joint otp rrP (0 : ZMod 4)) (joint otp rrQ (1 : ZMod 4)) ∧
      ¬ DPev 2 0 (joint otp rrP (0 : ZMod 4)) (joint otp rrQ (1 : ZMod 4)) :=
  ⟨(otp_transcript_dp_iff 3 0 rrP rrQ 0 1).mpr witness_snapshot_profile.1,
    fun h => witness_snapshot_profile.2 ((otp_transcript_dp_iff 2 0 rrP rrQ 0 1).mp h)⟩

theorem witness_otp_law : frameLaw (otp (G := ZMod 4)) 1 3 = 1 / 4 := by
  rw [otp_frameLaw, ZMod.card]; norm_num

theorem witness_fresh_two_frames :
    frameLaw (otp (G := Fin 2 → ZMod 4)) ![0, 1] ![2, 3] = 1 / 16 := by
  rw [otp_frameLaw]; simp [ZMod.card]

/-- Unsalted digests over two ledgers: perfect snapshot, AUROC 1, no DP for `δ = 1/2`. -/
theorem witness_unsalted :
    DPev 1 0 rrP rrP ∧ ¬ DPev 100 (1 / 2) (joint unsalted rrP (0 : Fin 2)) (joint unsalted rrP 1) ∧
      auc (joint unsalted rrP (0 : Fin 2)) (joint unsalted rrP 1)
        (fun p => if decide (p.2 = 0) then 1 else 0) = 1 := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨fun E => by simp, ?_, ?_⟩
  · exact unsalted_breaks_dp hne rrP_prob rrP_prob (by norm_num)
  · exact unsalted_auroc_one hne rrP_prob.2 rrP_prob.2

/-- Salted frames, same RR snapshot: every score (here the unsalted attack) has AUROC `1/2`. -/
theorem witness_salted_half :
    auc (joint otp rrP (0 : ZMod 4)) (joint otp rrP 1)
      (fun p => if decide (p.2 = 0) then 1 else 0) = 1 / 2 := by
  have : Nonempty (ZMod 4) := ⟨0⟩
  exact hiding_auc_half otp_hiding rrP_prob.2 0 1 _

theorem witness_header_leak :
    ¬ Hiding (headerLeak (G := ZMod 2) (A := ZMod 4)) ∧
      auc (joint headerLeak rrP ((0 : ZMod 2), (1 : ZMod 4))) (joint headerLeak rrP (0, 2))
        (fun p => if decide (p.2.2 = 1) then 1 else 0) = 1 :=
  ⟨header_leak_not_hiding (g := 0) (g' := 0) (a := 1) (a' := 2) (by decide),
    header_leak_auroc_one (by decide) rrP_prob.2 rrP_prob.2⟩

theorem witness_salt_reuse :
    ¬ Hiding (reuse (G := ZMod 4)) ∧
      ¬ DPev 100 (1 / 2) (joint reuse rrP (![0, 1] : Fin 2 → ZMod 4)) (joint reuse rrP ![0, 2]) := by
  have hne : (![0, 2] : Fin 2 → ZMod 4) 0 - (![0, 2] : Fin 2 → ZMod 4) 1
      ≠ (![0, 1] : Fin 2 → ZMod 4) 0 - (![0, 1] : Fin 2 → ZMod 4) 1 := by decide
  exact ⟨reuse_not_hiding hne, reuse_breaks_dp hne rrP_prob rrP_prob (by norm_num)⟩

end V6M29

end

#print axioms V6M29.transcript_dp_iff_snapshot_dp
#print axioms V6M29.hiding_iff_zero_leak
#print axioms V6M29.hiding_auc_half
#print axioms V6M29.otp_hiding
#print axioms V6M29.otp_transcript_dp_iff
#print axioms V6M29.digest16_xor_hiding
#print axioms V6M29.payload32_xor_hiding
#print axioms V6M29.fresh_salts_transcript_hiding
#print axioms V6M29.digest16_frameLaw
#print axioms V6M29.separating_breaks_dp
#print axioms V6M29.separating_auc_one
#print axioms V6M29.separating_not_hiding
#print axioms V6M29.unsalted_breaks_dp
#print axioms V6M29.unsalted_transcript_ne_snapshot
#print axioms V6M29.unsalted_auroc_one
#print axioms V6M29.unsalted_not_hiding
#print axioms V6M29.header_leak_breaks_dp
#print axioms V6M29.header_leak_auroc_one
#print axioms V6M29.header_leak_not_hiding
#print axioms V6M29.reuse_breaks_dp
#print axioms V6M29.reuse_not_hiding
#print axioms V6M29.witness_snapshot_profile
#print axioms V6M29.witness_transcript_profile
#print axioms V6M29.witness_otp_law
#print axioms V6M29.witness_fresh_two_frames
#print axioms V6M29.witness_unsalted
#print axioms V6M29.witness_salted_half
#print axioms V6M29.witness_header_leak
#print axioms V6M29.witness_salt_reuse
