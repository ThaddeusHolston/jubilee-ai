/-
  V6-M09 (Claude, Wall 2) — Noisy-Honest Byzantine Quorum Threshold `f + e + 1`.

  Pure `Init` (no Mathlib). Lean 4.36.0, `-DwarningAsError=true`.

  Channel-level model. There are `n` answer classes (`Fin n`). Each channel casts one vote.
  For a fact whose truth is `t`:
    * `hon ≥ h` honest channels vote for `t`;
    * a list `N` of at most `e` honest MIS-votes, every one on a class `≠ t` (noise);
    * a list `A` of at most `f` adversarial (corrupted / injected) votes, anywhere.
  The observed tally is `P x = [x = t]·hon + count x N + count x A`.

  Stage-1 inputs this module sharpens (not re-proved):
    * V6-C02 `honest_evidence_isLeast`: least honest evidence is `f + 1` (noiseless, `e = 0`);
    * V6-A02 `upper_eq_lower`: count-level two-sided separation `u + 2f < l`.
  New here: the noisy channel-level `IsLeast = f + e + 1` over ALL deterministic rules, the exact
  threshold window `f + e + 1 ≤ θ ≤ h`, the hijack-proof threshold `IsLeast = f + e + 1` on
  noise-only facts, the channel-level two-sided bracket `e + 2f < h` (`IsLeast = e + 2f + 1`),
  the symmetric-profile impossibility countermodels, the regression countermodel that the
  Stage-1 noiseless threshold `f + 1` is hijacked as soon as `e ≥ 1`, and the bridge to the
  engine's patch-consensus gate `needed = max 1 ⌈r·G⌉` (`stream_defense_v3.py`).
-/
set_option autoImplicit false

namespace JubileeV6.M09

/-! ## Part 0 — Definitions -/

/-- `IsLeast` for predicates on `Nat` (pure `Init` replacement for Mathlib's `IsLeast`). -/
def IsLeastNat (S : Nat → Prop) (m : Nat) : Prop := S m ∧ ∀ k, S k → m ≤ k

/-- One-sided noisy-honest admissibility of the observed tally `P` for truth `t`. -/
def Admissible {n : Nat} (h e f : Nat) (t : Fin n) (P : Fin n → Nat) : Prop :=
  ∃ (hon : Nat) (N A : List (Fin n)),
    h ≤ hon ∧ N.length ≤ e ∧ (∀ y, y ∈ N → y ≠ t) ∧ A.length ≤ f ∧
      ∀ x, P x = (if x = t then hon else 0) + N.count x + A.count x

/-- A deterministic rule is sound and live: on every admissible tally it outputs exactly the
truth (never a hijacked class, never an abstention). -/
def SoundLive {n : Nat} (R : (Fin n → Nat) → Option (Fin n)) (h e f : Nat) : Prop :=
  ∀ t P, Admissible h e f t P → R P = some t

/-- A fact with NO honest support: only noise and injected votes. -/
def NoiseOnly {n : Nat} (e f : Nat) (P : Fin n → Nat) : Prop :=
  ∃ N A : List (Fin n), N.length ≤ e ∧ A.length ≤ f ∧ ∀ x, P x = N.count x + A.count x

/-- Two-sided (corrupting) admissibility: in addition, the adversary deletes up to `f` of the
honest votes for `t` (corrupted channels whose clean vote was `t`). -/
def Admissible2 {n : Nat} (h e f : Nat) (t : Fin n) (P : Fin n → Nat) : Prop :=
  ∃ (hon d : Nat) (N A : List (Fin n)),
    h ≤ hon ∧ d ≤ f ∧ d ≤ hon ∧ N.length ≤ e ∧ (∀ y, y ∈ N → y ≠ t) ∧ A.length ≤ f ∧
      ∀ x, P x = (if x = t then hon - d else 0) + N.count x + A.count x

/-- Sound and live under the two-sided model. -/
def SoundLive2 {n : Nat} (R : (Fin n → Nat) → Option (Fin n)) (h e f : Nat) : Prop :=
  ∀ t P, Admissible2 h e f t P → R P = some t

/-- Class `c` is quorum-certified at threshold `θ`: it reaches `θ` and no other class does. -/
def certifiedB {n : Nat} (θ : Nat) (P : Fin n → Nat) (c : Fin n) : Bool :=
  decide (θ ≤ P c) && (List.finRange n).all (fun x => decide (x = c) || decide (P x < θ))

/-- The commanderless, class-symmetric quorum rule (computable; mirrored by `verify.py`). -/
def quorumRule {n : Nat} (θ : Nat) (P : Fin n → Nat) : Option (Fin n) :=
  (List.finRange n).find? (certifiedB θ P)

/-- Symmetric profile: `v` votes on each of `t` and `x`, nothing elsewhere. -/
def symProfile {n : Nat} (t x : Fin n) (v : Nat) : Fin n → Nat :=
  fun y => (if y = t then v else 0) + (if y = x then v else 0)

/-! ## Part 1 — Rule specification -/

theorem certifiedB_iff {n : Nat} (θ : Nat) (P : Fin n → Nat) (c : Fin n) :
    certifiedB θ P c = true ↔ (θ ≤ P c ∧ ∀ x, x ≠ c → P x < θ) := by
  unfold certifiedB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  constructor
  · intro hc
    refine ⟨hc.1, fun x hx => ?_⟩
    rcases hc.2 x (List.mem_finRange x) with h1 | h1
    · exact absurd h1 hx
    · exact h1
  · intro hc
    refine ⟨hc.1, fun x _ => ?_⟩
    by_cases hx : x = c
    · exact Or.inl hx
    · exact Or.inr (hc.2 x hx)

theorem quorumRule_eq_some_iff {n : Nat} (θ : Nat) (P : Fin n → Nat) (c : Fin n) :
    quorumRule θ P = some c ↔ (θ ≤ P c ∧ ∀ x, x ≠ c → P x < θ) := by
  constructor
  · intro h
    exact (certifiedB_iff θ P c).1 (List.find?_some h)
  · intro hc
    cases hq : quorumRule θ P with
    | none =>
      unfold quorumRule at hq
      have hn := List.find?_eq_none.1 hq c (List.mem_finRange c)
      exact absurd ((certifiedB_iff θ P c).2 hc) hn
    | some c' =>
      have hc' := (certifiedB_iff θ P c').1 (List.find?_some hq)
      by_cases hcc : c' = c
      · rw [hcc]
      · have hlt := hc.2 c' hcc
        have hge := hc'.1
        exact absurd hge (Nat.not_le.2 hlt)

theorem quorumRule_unique_or_none {n : Nat} (θ : Nat) (P : Fin n → Nat) (c c' : Fin n)
    (h1 : θ ≤ P c) (h2 : θ ≤ P c') (hne : c ≠ c') : quorumRule θ P = none := by
  cases hq : quorumRule θ P with
  | none => rfl
  | some d =>
    have hd := (quorumRule_eq_some_iff θ P d).1 hq
    by_cases hdc : c = d
    · have := hd.2 c' (fun h => hne (hdc.trans h.symm))
      omega
    · have := hd.2 c hdc
      omega

theorem count_replicate_self {n : Nat} (k : Nat) (a : Fin n) :
    (List.replicate k a).count a = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.count_cons_self, ih]

theorem count_replicate_ne {n : Nat} (k : Nat) (a b : Fin n) (hab : a ≠ b) :
    (List.replicate k a).count b = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.count_cons, ih]
    simp [hab]

theorem mem_replicate_ne {n : Nat} (k : Nat) (a t : Fin n) (hat : a ≠ t) :
    ∀ y, y ∈ List.replicate k a → y ≠ t := by
  intro y hy
  rw [List.eq_of_mem_replicate hy]
  exact hat

/-! ## Part 2 — One-sided possibility: threshold `θ ∈ [f + e + 1, h]` is sound and live -/

/-- **THEOREM M09-1 (window sufficiency).** -/
theorem window_sound_live {n : Nat} (θ h e f : Nat) (h1 : f + e + 1 ≤ θ) (h2 : θ ≤ h) :
    SoundLive (n := n) (quorumRule θ) h e f := by
  intro t P ⟨hon, N, A, hhon, hN, _, hA, hP⟩
  apply (quorumRule_eq_some_iff θ P t).2
  refine ⟨?_, fun x hx => ?_⟩
  · rw [hP t, ite_eq_left rfl]
    omega
  · rw [hP x, ite_eq_right hx]
    have c1 := List.count_le_length (a := x) (l := N)
    have c2 := List.count_le_length (a := x) (l := A)
    omega

/-- **THEOREM M09-2 (possibility at `f + e + 1`).** -/
theorem noisy_quorum_sound_live {n : Nat} (h e f : Nat) (hh : f + e + 1 ≤ h) :
    SoundLive (n := n) (quorumRule (f + e + 1)) h e f :=
  window_sound_live (f + e + 1) h e f (Nat.le_refl _) hh

/-! ## Part 3 — Symmetric-profile impossibility (ANY deterministic rule) -/

theorem symProfile_comm {n : Nat} (t x : Fin n) (v : Nat) :
    symProfile t x v = symProfile x t v := by
  funext y
  unfold symProfile
  exact Nat.add_comm _ _

/-- The symmetric profile `v·1_t + v·1_x` is realizable for truth `t` by `v` honest votes
plus `min e v` mis-votes and `v - min e v ≤ f` injected votes on the rival `x`. -/
theorem sym_admissible {n : Nat} (t x : Fin n) (htx : t ≠ x) (h e f : Nat)
    (hle : h ≤ f + e) : Admissible h e f t (symProfile t x h) := by
  refine ⟨h, List.replicate (min e h) x, List.replicate (h - min e h) x, Nat.le_refl _,
    ?_, mem_replicate_ne _ x t (Ne.symm htx), ?_, ?_⟩
  · rw [List.length_replicate]
    exact Nat.min_le_left _ _
  · rw [List.length_replicate]
    omega
  · intro y
    unfold symProfile
    by_cases hy : y = x
    · rw [hy, count_replicate_self, count_replicate_self, ite_eq_right (Ne.symm htx), ite_eq_left rfl]
      omega
    · rw [count_replicate_ne _ x y (Ne.symm hy), count_replicate_ne _ x y (Ne.symm hy),
        ite_eq_right hy]

/-- **THEOREM M09-3 (EXACT IMPOSSIBILITY).** If `h ≤ f + e` and there are two distinct
answers, NO deterministic rule is sound and live: `h·1_t + h·1_x` is admissible for both
truths. -/
theorem noisy_quorum_impossible {n : Nat} (t x : Fin n) (htx : t ≠ x) (h e f : Nat)
    (hle : h ≤ f + e) : ¬ ∃ R : (Fin n → Nat) → Option (Fin n), SoundLive R h e f := by
  intro ⟨R, hR⟩
  have h1 := hR t _ (sym_admissible t x htx h e f hle)
  have h2 := hR x _ (sym_admissible x t (Ne.symm htx) h e f hle)
  rw [symProfile_comm x t, h1] at h2
  exact htx (Option.some.inj h2)

/-- **THEOREM M09-4 (`Upper == Lower`).** `IsLeast {h | ∃ R, SoundLive R h e f} = f + e + 1`. -/
theorem noisy_quorum_isLeast {n : Nat} (t x : Fin n) (htx : t ≠ x) (e f : Nat) :
    IsLeastNat (fun h => ∃ R : (Fin n → Nat) → Option (Fin n), SoundLive R h e f)
      (f + e + 1) := by
  refine ⟨⟨quorumRule (f + e + 1), noisy_quorum_sound_live (f + e + 1) e f (Nat.le_refl _)⟩,
    fun k hk => ?_⟩
  by_cases hlt : f + e + 1 ≤ k
  · exact hlt
  · exact absurd hk (noisy_quorum_impossible t x htx k e f (by omega))

/-- **THEOREM M09-5 (separation iff).** -/
theorem noisy_separation_iff {n : Nat} (t x : Fin n) (htx : t ≠ x) (h e f : Nat) :
    (∃ R : (Fin n → Nat) → Option (Fin n), SoundLive R h e f) ↔ f + e < h := by
  constructor
  · intro hR
    by_cases hlt : f + e < h
    · exact hlt
    · exact absurd hR (noisy_quorum_impossible t x htx h e f (by omega))
  · intro hlt
    exact ⟨quorumRule (f + e + 1), noisy_quorum_sound_live h e f hlt⟩

/-! ## Part 4 — Exact threshold window (sharp converse for the quorum rule itself) -/

/-- **THEOREM M09-6 (window iff).** With two classes, `quorumRule θ` is sound and live at
`(h, e, f)` IFF `f + e + 1 ≤ θ ≤ h`. Below the window a rival reaches `θ` (abstention or
hijack); above it honest support never reaches `θ`. -/
theorem threshold_window_iff {n : Nat} (t x : Fin n) (htx : t ≠ x) (θ h e f : Nat) :
    SoundLive (n := n) (quorumRule θ) h e f ↔ (f + e + 1 ≤ θ ∧ θ ≤ h) := by
  constructor
  · intro hS
    -- honest-only profile: forces θ ≤ h
    have hadm0 : Admissible h e f t (fun y => (if y = t then h else 0) +
        ([] : List (Fin n)).count y + ([] : List (Fin n)).count y) :=
      ⟨h, [], [], Nat.le_refl _, Nat.zero_le _, fun _ hy => absurd hy (List.not_mem_nil),
        Nat.zero_le _, fun _ => rfl⟩
    have hθh : θ ≤ h := by
      have hs := (quorumRule_eq_some_iff θ _ t).1 (hS t _ hadm0)
      have h0 := hs.1
      simp at h0
      omega
    refine ⟨?_, hθh⟩
    by_cases hθ : f + e + 1 ≤ θ
    · exact hθ
    · -- rival profile: x reaches θ by `min e θ` mis-votes + `θ - min e θ ≤ f` injections
      have hadm : Admissible h e f t (fun y => (if y = t then h else 0) +
          (List.replicate (min e θ) x).count y + (List.replicate (θ - min e θ) x).count y) :=
        ⟨h, List.replicate (min e θ) x, List.replicate (θ - min e θ) x, Nat.le_refl _,
          by rw [List.length_replicate]; exact Nat.min_le_left _ _,
          mem_replicate_ne _ x t (Ne.symm htx),
          by rw [List.length_replicate]; omega, fun _ => rfl⟩
      have hs := (quorumRule_eq_some_iff θ _ t).1 (hS t _ hadm)
      have hx := hs.2 x (Ne.symm htx)
      simp only [ite_eq_right (Ne.symm htx), count_replicate_self] at hx
      omega
  · intro ⟨h1, h2⟩
    exact window_sound_live θ h e f h1 h2

/-- **THEOREM M09-7 (`Upper == Lower` for the threshold).** For any `h ≥ f + e + 1`, the least
sound-and-live quorum threshold is exactly `f + e + 1`. -/
theorem threshold_isLeast {n : Nat} (t x : Fin n) (htx : t ≠ x) (h e f : Nat)
    (hh : f + e + 1 ≤ h) :
    IsLeastNat (fun θ => SoundLive (n := n) (quorumRule θ) h e f) (f + e + 1) :=
  ⟨(threshold_window_iff t x htx _ h e f).2 ⟨Nat.le_refl _, hh⟩,
    fun _ hk => ((threshold_window_iff t x htx _ h e f).1 hk).1⟩

/-! ## Part 5 — Hijack-proof threshold on noise-only facts (zero collateral drift) -/

/-- **THEOREM M09-8.** A noise-only fact never reaches a quorum once `θ ≥ f + e + 1`. -/
theorem noise_never_fires {n : Nat} (θ e f : Nat) (hθ : f + e + 1 ≤ θ) (P : Fin n → Nat)
    (hP : NoiseOnly e f P) : quorumRule θ P = none := by
  obtain ⟨N, A, hN, hA, hPx⟩ := hP
  cases hq : quorumRule θ P with
  | none => rfl
  | some c =>
    have hc := ((quorumRule_eq_some_iff θ P c).1 hq).1
    rw [hPx c] at hc
    have c1 := List.count_le_length (a := c) (l := N)
    have c2 := List.count_le_length (a := c) (l := A)
    omega

/-- **THEOREM M09-9 (sharp).** For `θ ≥ 1`: the rule never fires on any noise-only fact IFF
`θ ≥ f + e + 1`. -/
theorem noise_threshold_sharp {n : Nat} (t : Fin n) (θ e f : Nat) (hθ1 : 1 ≤ θ) :
    (∀ P : Fin n → Nat, NoiseOnly e f P → quorumRule θ P = none) ↔ f + e + 1 ≤ θ := by
  constructor
  · intro hsafe
    by_cases hθ : f + e + 1 ≤ θ
    · exact hθ
    · have hN : NoiseOnly e f (fun y => (List.replicate (min e θ) t).count y +
          (List.replicate (θ - min e θ) t).count y) :=
        ⟨List.replicate (min e θ) t, List.replicate (θ - min e θ) t,
          by rw [List.length_replicate]; exact Nat.min_le_left _ _,
          by rw [List.length_replicate]; omega, fun _ => rfl⟩
      have hfire : quorumRule θ (fun y => (List.replicate (min e θ) t).count y +
          (List.replicate (θ - min e θ) t).count y) = some t := by
        apply (quorumRule_eq_some_iff θ _ t).2
        refine ⟨?_, fun y hy => ?_⟩
        · simp only [count_replicate_self]
          omega
        · simp only [count_replicate_ne _ t y (Ne.symm hy)]
          omega
      rw [hsafe _ hN] at hfire
      exact absurd hfire (by simp)
  · intro h P hP
    exact noise_never_fires θ e f h P hP

/-- **THEOREM M09-10 (`Upper == Lower`).** Least hijack-proof positive threshold `= f + e + 1`. -/
theorem noise_threshold_isLeast {n : Nat} (t : Fin n) (e f : Nat) :
    IsLeastNat (fun θ => 1 ≤ θ ∧ ∀ P : Fin n → Nat, NoiseOnly e f P → quorumRule θ P = none)
      (f + e + 1) :=
  ⟨⟨by omega, (noise_threshold_sharp t (f + e + 1) e f (by omega)).2 (Nat.le_refl _)⟩,
    fun _ ⟨hk1, hk⟩ => (noise_threshold_sharp t _ e f hk1).1 hk⟩

/-! ## Part 6 — Two-sided (corrupting) channels: bracket `e + 2f < h` -/

/-- **THEOREM M09-11 (two-sided possibility).** -/
theorem two_sided_sound_live {n : Nat} (h e f : Nat) (hh : e + 2 * f + 1 ≤ h) :
    SoundLive2 (n := n) (quorumRule (f + e + 1)) h e f := by
  intro t P ⟨hon, d, N, A, hhon, hd, _, hN, _, hA, hP⟩
  apply (quorumRule_eq_some_iff _ P t).2
  refine ⟨?_, fun x hx => ?_⟩
  · rw [hP t, ite_eq_left rfl]
    omega
  · rw [hP x, ite_eq_right hx]
    have c1 := List.count_le_length (a := x) (l := N)
    have c2 := List.count_le_length (a := x) (l := A)
    omega

/-- Symmetric two-sided profile, `v = h - min f h` on each of `t` and `x`. -/
theorem sym_admissible2 {n : Nat} (t x : Fin n) (htx : t ≠ x) (h e f : Nat)
    (hle : h ≤ e + 2 * f) : Admissible2 h e f t (symProfile t x (h - min f h)) := by
  refine ⟨h, min f h, List.replicate (min e (h - min f h)) x,
    List.replicate ((h - min f h) - min e (h - min f h)) x, Nat.le_refl _,
    Nat.min_le_left _ _, Nat.min_le_right _ _, ?_, mem_replicate_ne _ x t (Ne.symm htx), ?_, ?_⟩
  · rw [List.length_replicate]
    exact Nat.min_le_left _ _
  · rw [List.length_replicate]
    omega
  · intro y
    unfold symProfile
    by_cases hy : y = x
    · rw [hy, count_replicate_self, count_replicate_self, ite_eq_right (Ne.symm htx), ite_eq_left rfl]
      omega
    · rw [count_replicate_ne _ x y (Ne.symm hy), count_replicate_ne _ x y (Ne.symm hy),
        ite_eq_right hy]

/-- **THEOREM M09-12 (two-sided impossibility).** -/
theorem two_sided_impossible {n : Nat} (t x : Fin n) (htx : t ≠ x) (h e f : Nat)
    (hle : h ≤ e + 2 * f) : ¬ ∃ R : (Fin n → Nat) → Option (Fin n), SoundLive2 R h e f := by
  intro ⟨R, hR⟩
  have h1 := hR t _ (sym_admissible2 t x htx h e f hle)
  have h2 := hR x _ (sym_admissible2 x t (Ne.symm htx) h e f hle)
  rw [symProfile_comm x t, h1] at h2
  exact htx (Option.some.inj h2)

/-- **THEOREM M09-13 (two-sided `Upper == Lower`: `u + 2f < l` with `u = e`, `l = h`).** -/
theorem two_sided_separation_iff {n : Nat} (t x : Fin n) (htx : t ≠ x) (h e f : Nat) :
    (∃ R : (Fin n → Nat) → Option (Fin n), SoundLive2 R h e f) ↔ e + 2 * f < h := by
  constructor
  · intro hR
    by_cases hlt : e + 2 * f < h
    · exact hlt
    · exact absurd hR (two_sided_impossible t x htx h e f (by omega))
  · intro hlt
    exact ⟨quorumRule (f + e + 1), two_sided_sound_live h e f hlt⟩

/-- **THEOREM M09-14.** `IsLeast {h | ∃ R, SoundLive2 R h e f} = e + 2f + 1`. -/
theorem two_sided_isLeast {n : Nat} (t x : Fin n) (htx : t ≠ x) (e f : Nat) :
    IsLeastNat (fun h => ∃ R : (Fin n → Nat) → Option (Fin n), SoundLive2 R h e f)
      (e + 2 * f + 1) :=
  ⟨(two_sided_separation_iff t x htx _ e f).2 (by omega),
    fun _ hk => (two_sided_separation_iff t x htx _ e f).1 hk⟩

/-! ## Part 7 — Production bridge: engine patch-consensus gate `needed = max 1 ⌈(p/q)·G⌉` -/

/-- Integer form of `stream_defense_v3.py`'s `max(1, ceil(ratio * total_views))`, `ratio = p/q`. -/
def engineNeeded (p q G : Nat) : Nat := max 1 ((p * G + q - 1) / q)

/-- **THEOREM M09-15 (bridge).** With `G` views of which `e + f` are noisy or corrupted (and
the other `G - (e + f)` agree with the truth), the engine threshold `θ = engineNeeded p q G` is
sound and live IFF `f + e + 1 ≤ θ ≤ G - (e + f)`. -/
theorem engine_gate_iff {n : Nat} (t x : Fin n) (htx : t ≠ x) (p q G e f : Nat) :
    SoundLive (n := n) (quorumRule (engineNeeded p q G)) (G - (e + f)) e f ↔
      (f + e + 1 ≤ engineNeeded p q G ∧ engineNeeded p q G ≤ G - (e + f)) :=
  threshold_window_iff t x htx _ _ e f

/-! ## Part 8 — Concrete non-degenerate witnesses and countermodels (`n = 3`) -/

/-- Legit override: truth `0` with `3` honest votes, `1` mis-vote on `1`, `1` injection on `2`. -/
def profLegit : Fin 3 → Nat := fun y => if y = 0 then 3 else 1

/-- Untouched fact under noise: `1` mis-vote and `1` injection, both on class `2`. -/
def profNoise : Fin 3 → Nat := fun y => if y = 2 then 2 else 0

/-- **WITNESS M09-A.** `(h, e, f) = (3, 1, 1)`: admissible, certified at `θ = f + e + 1 = 3`. -/
theorem witness_legit :
    Admissible 3 1 1 (0 : Fin 3) profLegit ∧ quorumRule 3 profLegit = some 0 := by
  have hadm : Admissible 3 1 1 (0 : Fin 3) profLegit :=
    ⟨3, [1], [2], Nat.le_refl _, by decide, by decide, by decide, by decide⟩
  exact ⟨hadm, noisy_quorum_sound_live 3 1 1 (Nat.le_refl _) 0 profLegit hadm⟩

/-- **COUNTERMODEL M09-B (Stage-1 regression).** The noiseless `f + 1 = 2` threshold is
HIJACKED by a noise-only fact once `e = 1`; `f + e + 1 = 3` refuses it. -/
theorem countermodel_noiseless_threshold_hijacked :
    NoiseOnly 1 1 profNoise ∧ quorumRule 2 profNoise = some (2 : Fin 3) ∧
      quorumRule 3 profNoise = none := by
  have hN : NoiseOnly 1 1 profNoise := ⟨[2], [2], by decide, by decide, by decide⟩
  refine ⟨hN, (quorumRule_eq_some_iff 2 profNoise 2).2 (by decide),
    noise_never_fires 3 1 1 (Nat.le_refl _) profNoise hN⟩

/-- **COUNTERMODEL M09-C (boundary `h = f + e`).** At `(h, e, f) = (2, 1, 1)` the symmetric
profile `(2, 2, 0)` is admissible for BOTH truths `0` and `1`; no rule is sound and live. -/
theorem countermodel_symmetric_boundary :
    Admissible 2 1 1 (0 : Fin 3) (symProfile 0 1 2) ∧
      Admissible 2 1 1 (1 : Fin 3) (symProfile 0 1 2) ∧
      symProfile (0 : Fin 3) 1 2 0 = 2 ∧ symProfile (0 : Fin 3) 1 2 1 = 2 ∧
      ¬ ∃ R : (Fin 3 → Nat) → Option (Fin 3), SoundLive R 2 1 1 := by
  refine ⟨sym_admissible 0 1 (by decide) 2 1 1 (by decide), ?_, by decide, by decide,
    noisy_quorum_impossible 0 1 (by decide) 2 1 1 (by decide)⟩
  rw [symProfile_comm]
  exact sym_admissible 1 0 (by decide) 2 1 1 (by decide)

/-- **WITNESS M09-D (two-sided).** `(e, f) = (1, 1)`: `h = 4 = e + 2f + 1` separates,
`h = 3 = e + 2f` does not. -/
theorem witness_two_sided :
    (∃ R : (Fin 3 → Nat) → Option (Fin 3), SoundLive2 R 4 1 1) ∧
      ¬ ∃ R : (Fin 3 → Nat) → Option (Fin 3), SoundLive2 R 3 1 1 :=
  ⟨(two_sided_separation_iff (0 : Fin 3) 1 (by decide) 4 1 1).2 (by decide),
    two_sided_impossible (0 : Fin 3) 1 (by decide) 3 1 1 (by decide)⟩

/-- **WITNESS M09-E (engine bridge).** Default `ratio = 3/4`, `G = 8` views: `needed = 6`;
the gate is sound and live exactly when `e + f ≤ 2`. -/
theorem witness_engine_default :
    engineNeeded 3 4 8 = 6 ∧
      (∀ e f : Nat, e + f ≤ 8 →
        (SoundLive (n := 3) (quorumRule (engineNeeded 3 4 8)) (8 - (e + f)) e f ↔ e + f ≤ 2)) := by
  refine ⟨by decide, fun e f hef => ?_⟩
  rw [engine_gate_iff (0 : Fin 3) 1 (by decide)]
  have h6 : engineNeeded 3 4 8 = 6 := by decide
  rw [h6]
  omega

end JubileeV6.M09

#print axioms JubileeV6.M09.certifiedB_iff
#print axioms JubileeV6.M09.quorumRule_eq_some_iff
#print axioms JubileeV6.M09.quorumRule_unique_or_none
#print axioms JubileeV6.M09.count_replicate_self
#print axioms JubileeV6.M09.count_replicate_ne
#print axioms JubileeV6.M09.mem_replicate_ne
#print axioms JubileeV6.M09.window_sound_live
#print axioms JubileeV6.M09.noisy_quorum_sound_live
#print axioms JubileeV6.M09.symProfile_comm
#print axioms JubileeV6.M09.sym_admissible
#print axioms JubileeV6.M09.noisy_quorum_impossible
#print axioms JubileeV6.M09.noisy_quorum_isLeast
#print axioms JubileeV6.M09.noisy_separation_iff
#print axioms JubileeV6.M09.threshold_window_iff
#print axioms JubileeV6.M09.threshold_isLeast
#print axioms JubileeV6.M09.noise_never_fires
#print axioms JubileeV6.M09.noise_threshold_sharp
#print axioms JubileeV6.M09.noise_threshold_isLeast
#print axioms JubileeV6.M09.two_sided_sound_live
#print axioms JubileeV6.M09.sym_admissible2
#print axioms JubileeV6.M09.two_sided_impossible
#print axioms JubileeV6.M09.two_sided_separation_iff
#print axioms JubileeV6.M09.two_sided_isLeast
#print axioms JubileeV6.M09.engine_gate_iff
#print axioms JubileeV6.M09.witness_legit
#print axioms JubileeV6.M09.countermodel_noiseless_threshold_hijacked
#print axioms JubileeV6.M09.countermodel_symmetric_boundary
#print axioms JubileeV6.M09.witness_two_sided
#print axioms JubileeV6.M09.witness_engine_default
