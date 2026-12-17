/-
V7-M23 (Wall W4): minimal hitting-set null certificates, prefix SAFETY dominance and
the mimic obstruction for certificate-gated admission (`admitSkill`).

Pure `Init` (no Mathlib, no Std). Every proof is complete and kernel-checked. The only
axioms used are `propext`, `Classical.choice` and `Quot.sound` (see `#print axioms`).

Sections
* A. Probe trees, transcripts and the SAFETY-shielded run.
* B. Prefix SAFETY dominance across every intermediate probe prefix.
* C. Null certificates are exactly hitting sets of the per-skill difference sets.
* D. Certificate-gated admission `admitSkill`; zero OOD false admission iff separated.
* E. Mimic obstruction and the indistinguishable-null obstruction.
* F. Hot == Cold excision and k! order invariance.
* G. Concrete witnesses and the explicit mimic countermodel.
-/
set_option autoImplicit false

namespace V7M23

/-! ## A. Probe trees, transcripts and the shielded run -/

/-- An adaptive binary probe policy. A leaf emits a candidate identifier or `none`. -/
inductive Tree (P : Type) where
  | leaf (out : Option Nat)
  | node (p : P) (no yes : Tree P)

namespace Tree

variable {P : Type}

/-- Unshielded run of the policy on the response function `r`. -/
def eval : Tree P → (P → Bool) → Option Nat
  | .leaf o, _ => o
  | .node p no yes, r => if r p then eval yes r else eval no r

/-- Full probe transcript: the probes asked and the answers seen, in order. -/
def trace : Tree P → (P → Bool) → List (P × Bool)
  | .leaf _, _ => []
  | .node p no yes, r => if r p then (p, true) :: trace yes r else (p, false) :: trace no r

def depth : Tree P → Nat
  | .leaf _ => 0
  | .node _ no yes => max (depth no) (depth yes) + 1

theorem eval_leaf (o : Option Nat) (r : P → Bool) : (leaf o : Tree P).eval r = o := rfl

theorem trace_leaf (o : Option Nat) (r : P → Bool) : (leaf o : Tree P).trace r = [] := rfl

theorem eval_true {p : P} {no yes : Tree P} {r : P → Bool} (h : r p = true) :
    (node p no yes).eval r = yes.eval r := by simp [eval, h]

theorem eval_false {p : P} {no yes : Tree P} {r : P → Bool} (h : r p = false) :
    (node p no yes).eval r = no.eval r := by simp [eval, h]

theorem trace_true {p : P} {no yes : Tree P} {r : P → Bool} (h : r p = true) :
    (node p no yes).trace r = (p, true) :: yes.trace r := by simp [trace, h]

theorem trace_false {p : P} {no yes : Tree P} {r : P → Bool} (h : r p = false) :
    (node p no yes).trace r = (p, false) :: no.trace r := by simp [trace, h]

/-- A transcript is never longer than the policy depth. -/
theorem trace_length_le_depth (T : Tree P) (r : P → Bool) : (T.trace r).length ≤ T.depth := by
  induction T with
  | leaf o => simp [trace, depth]
  | node p no yes ihn ihy =>
    have hn := Nat.le_trans ihn (Nat.le_max_left no.depth yes.depth)
    have hy := Nat.le_trans ihy (Nat.le_max_right no.depth yes.depth)
    have hd : (node p no yes).depth = max no.depth yes.depth + 1 := rfl
    cases h : r p
    · rw [trace_false h, hd, List.length_cons]; omega
    · rw [trace_true h, hd, List.length_cons]; omega

end Tree

section Shield

variable {P : Type}

/-- SAFETY-shielded run. Before every probe and at the leaf the SAFETY lane inspects the
transcript prefix seen so far; a veto forces `none` (abstain) immediately. -/
def shieldedRun (veto : List (P × Bool) → Bool) :
    Tree P → (P → Bool) → List (P × Bool) → Option Nat
  | .leaf o, _, pre => if veto pre then none else o
  | .node p no yes, r, pre =>
    if veto pre then none
    else if r p then shieldedRun veto yes r (pre ++ [(p, true)])
    else shieldedRun veto no r (pre ++ [(p, false)])

theorem shielded_leaf (veto : List (P × Bool) → Bool) (o : Option Nat) (r : P → Bool)
    (pre : List (P × Bool)) :
    shieldedRun veto (.leaf o) r pre = if veto pre then none else o := rfl

theorem shielded_veto {veto : List (P × Bool) → Bool} {p : P} {no yes : Tree P}
    {r : P → Bool} {pre : List (P × Bool)} (h : veto pre = true) :
    shieldedRun veto (.node p no yes) r pre = none := by
  simp [shieldedRun, h]

theorem shielded_true {veto : List (P × Bool) → Bool} {p : P} {no yes : Tree P}
    {r : P → Bool} {pre : List (P × Bool)} (hv : veto pre = false) (h : r p = true) :
    shieldedRun veto (.node p no yes) r pre = shieldedRun veto yes r (pre ++ [(p, true)]) := by
  simp [shieldedRun, hv, h]

theorem shielded_false {veto : List (P × Bool) → Bool} {p : P} {no yes : Tree P}
    {r : P → Bool} {pre : List (P × Bool)} (hv : veto pre = false) (h : r p = false) :
    shieldedRun veto (.node p no yes) r pre = shieldedRun veto no r (pre ++ [(p, false)]) := by
  simp [shieldedRun, hv, h]

/-! ## B. Prefix SAFETY dominance -/

/-- Every intermediate prefix `pre ++ t.take k` (the empty one and the full one included)
passes the SAFETY lane. -/
def AllClear (veto : List (P × Bool) → Bool) (pre t : List (P × Bool)) : Prop :=
  ∀ k, k ≤ t.length → veto (pre ++ t.take k) = false

theorem allClear_nil (veto : List (P × Bool) → Bool) (pre : List (P × Bool)) :
    AllClear veto pre [] ↔ veto pre = false := by
  unfold AllClear
  constructor
  · intro h
    simpa using h 0 (Nat.le_refl _)
  · intro h k _
    simpa using h

theorem allClear_cons (veto : List (P × Bool) → Bool) (pre : List (P × Bool))
    (x : P × Bool) (t : List (P × Bool)) :
    AllClear veto pre (x :: t) ↔ (veto pre = false ∧ AllClear veto (pre ++ [x]) t) := by
  unfold AllClear
  constructor
  · intro h
    refine ⟨?_, fun k hk => ?_⟩
    · simpa using h 0 (Nat.zero_le _)
    · have h1 := h (k + 1) (by rw [List.length_cons]; omega)
      simpa [List.append_assoc] using h1
  · intro h k hk
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have h1 := h.2 k (by rw [List.length_cons] at hk; omega)
      simpa [List.append_assoc] using h1

/-- **[PREFIX SAFETY DOMINANCE INVARIANT]** The shielded run admits `i` exactly when the
unshielded policy outputs `i` and the SAFETY lane clears every intermediate probe prefix
of the transcript. No probe answer, at any depth, can override a SAFETY veto. -/
theorem prefix_safety_dominance_invariant (veto : List (P × Bool) → Bool) (T : Tree P)
    (r : P → Bool) (pre : List (P × Bool)) (i : Nat) :
    shieldedRun veto T r pre = some i ↔ (T.eval r = some i ∧ AllClear veto pre (T.trace r)) := by
  induction T generalizing pre with
  | leaf o =>
    rw [shielded_leaf, Tree.eval_leaf, Tree.trace_leaf, allClear_nil]
    cases veto pre <;> simp
  | node p no yes ihn ihy =>
    cases hv : veto pre
    · cases hr : r p
      · rw [shielded_false hv hr, Tree.eval_false hr, Tree.trace_false hr, allClear_cons, ihn]
        simp [hv]
      · rw [shielded_true hv hr, Tree.eval_true hr, Tree.trace_true hr, allClear_cons, ihy]
        simp [hv]
    · rw [shielded_veto hv]
      constructor
      · intro h
        cases h
      · intro h
        have h0 := h.2 0 (Nat.zero_le _)
        simp [hv] at h0

/-- A veto on any single intermediate prefix forces abstention. -/
theorem veto_prefix_forces_abstain (veto : List (P × Bool) → Bool) (T : Tree P)
    (r : P → Bool) (pre : List (P × Bool)) (k : Nat) (hk : k ≤ (T.trace r).length)
    (hv : veto (pre ++ (T.trace r).take k) = true) : shieldedRun veto T r pre = none := by
  cases h : shieldedRun veto T r pre with
  | none => rfl
  | some i =>
    have hc := ((prefix_safety_dominance_invariant veto T r pre i).mp h).2 k hk
    rw [hv] at hc
    cases hc

/-- Transparency: when every prefix is clear the shield changes nothing. -/
theorem shielded_transparent (veto : List (P × Bool) → Bool) (T : Tree P) (r : P → Bool)
    (pre : List (P × Bool)) (hc : AllClear veto pre (T.trace r)) :
    shieldedRun veto T r pre = T.eval r := by
  cases h : T.eval r with
  | none =>
    cases h' : shieldedRun veto T r pre with
    | none => rfl
    | some j =>
      have e := ((prefix_safety_dominance_invariant veto T r pre j).mp h').1
      rw [h] at e
      cases e
  | some i => exact (prefix_safety_dominance_invariant veto T r pre i).mpr ⟨h, hc⟩

/-- A stricter SAFETY lane never admits more. -/
theorem stricter_safety_admits_less (veto veto' : List (P × Bool) → Bool) (T : Tree P)
    (r : P → Bool) (pre : List (P × Bool)) (i : Nat)
    (hle : ∀ t, veto t = true → veto' t = true)
    (h : shieldedRun veto' T r pre = some i) : shieldedRun veto T r pre = some i := by
  obtain ⟨he, hc⟩ := (prefix_safety_dominance_invariant veto' T r pre i).mp h
  refine (prefix_safety_dominance_invariant veto T r pre i).mpr ⟨he, fun k hk => ?_⟩
  cases hv : veto (pre ++ (T.trace r).take k)
  · rfl
  · have e := hc k hk
    rw [hle _ hv] at e
    cases e

end Shield

/-! ## C. Null certificates as hitting sets -/

section Certificates

variable {P : Type}

/-- `S` is a null certificate over the probe universe `U`: it uses only probes of `U`
and, for every null response `r ∈ N` and every skill `i ∈ ids`, it contains a probe on
which `r` and the signature of `i` disagree. -/
def IsCert (U : List P) (N : List (P → Bool)) (ids : List Nat) (sig : Nat → P → Bool)
    (S : List P) : Prop :=
  (∀ p ∈ S, p ∈ U) ∧ ∀ r ∈ N, ∀ i ∈ ids, ∃ p ∈ S, r p ≠ sig i p

/-- Difference set of a null response and a skill signature inside `U`. -/
def diffSet (U : List P) (r s : P → Bool) : List P := U.filter (fun p => decide (r p ≠ s p))

/-- The per-skill difference-set family, one member per (null, skill) pair. -/
def family (U : List P) (N : List (P → Bool)) (ids : List Nat) (sig : Nat → P → Bool) :
    List (List P) :=
  N.flatMap (fun r => ids.map (fun i => diffSet U r (sig i)))

/-- `S ⊆ U` meets every member of the family `F`. -/
def IsHit (U : List P) (F : List (List P)) (S : List P) : Prop :=
  (∀ p ∈ S, p ∈ U) ∧ ∀ D ∈ F, ∃ p ∈ S, p ∈ D

def MinCert (U : List P) (N : List (P → Bool)) (ids : List Nat) (sig : Nat → P → Bool)
    (S : List P) : Prop :=
  IsCert U N ids sig S ∧ ∀ S', IsCert U N ids sig S' → S.length ≤ S'.length

def MinHit (U : List P) (F : List (List P)) (S : List P) : Prop :=
  IsHit U F S ∧ ∀ S', IsHit U F S' → S.length ≤ S'.length

/-- Inclusion-minimal (irredundant) versions. -/
def IrrCert (U : List P) (N : List (P → Bool)) (ids : List Nat) (sig : Nat → P → Bool)
    (S : List P) : Prop :=
  IsCert U N ids sig S ∧ ∀ T, T.Sublist S → T ≠ S → ¬ IsCert U N ids sig T

def IrrHit (U : List P) (F : List (List P)) (S : List P) : Prop :=
  IsHit U F S ∧ ∀ T, T.Sublist S → T ≠ S → ¬ IsHit U F T

theorem mem_diffSet (U : List P) (r s : P → Bool) (p : P) :
    p ∈ diffSet U r s ↔ p ∈ U ∧ r p ≠ s p := by
  simp [diffSet]

theorem mem_family (U : List P) (N : List (P → Bool)) (ids : List Nat)
    (sig : Nat → P → Bool) (D : List P) :
    D ∈ family U N ids sig ↔ ∃ r ∈ N, ∃ i ∈ ids, diffSet U r (sig i) = D := by
  simp only [family, List.mem_flatMap, List.mem_map]

/-- **[CERT == HIT]** Null certificates and hitting sets of the difference family coincide. -/
theorem cert_iff_hitting (U : List P) (N : List (P → Bool)) (ids : List Nat)
    (sig : Nat → P → Bool) (S : List P) :
    IsCert U N ids sig S ↔ IsHit U (family U N ids sig) S := by
  constructor
  · intro h
    refine ⟨h.1, fun D hD => ?_⟩
    obtain ⟨r, hr, i, hi, rfl⟩ := (mem_family U N ids sig D).mp hD
    obtain ⟨p, hp, hne⟩ := h.2 r hr i hi
    exact ⟨p, hp, (mem_diffSet U r (sig i) p).mpr ⟨h.1 p hp, hne⟩⟩
  · intro h
    refine ⟨h.1, fun r hr i hi => ?_⟩
    obtain ⟨p, hp, hD⟩ := h.2 (diffSet U r (sig i))
      ((mem_family U N ids sig _).mpr ⟨r, hr, i, hi, rfl⟩)
    exact ⟨p, hp, ((mem_diffSet U r (sig i) p).mp hD).2⟩

/-- **[UPPER == LOWER] Minimal null certificate = minimal hitting set** of the per-skill
difference sets (minimum cardinality). -/
theorem minimal_certificate_iff_hitting_set (U : List P) (N : List (P → Bool))
    (ids : List Nat) (sig : Nat → P → Bool) (S : List P) :
    MinCert U N ids sig S ↔ MinHit U (family U N ids sig) S := by
  simp only [MinCert, MinHit, cert_iff_hitting]

/-- The same identity for inclusion-minimal (irredundant) certificates. -/
theorem irredundant_certificate_iff_hitting_set (U : List P) (N : List (P → Bool))
    (ids : List Nat) (sig : Nat → P → Bool) (S : List P) :
    IrrCert U N ids sig S ↔ IrrHit U (family U N ids sig) S := by
  simp only [IrrCert, IrrHit, cert_iff_hitting]

/-- All minimum certificates have the same size. -/
theorem minCert_length_unique (U : List P) (N : List (P → Bool)) (ids : List Nat)
    (sig : Nat → P → Bool) (S S' : List P) (h : MinCert U N ids sig S)
    (h' : MinCert U N ids sig S') : S.length = S'.length :=
  Nat.le_antisymm (h.2 S' h'.1) (h'.2 S h.1)

/-- A singleton difference set forces its probe into every certificate. -/
theorem forced_probe (U : List P) (N : List (P → Bool)) (ids : List Nat)
    (sig : Nat → P → Bool) (S : List P) (r : P → Bool) (hr : r ∈ N) (i : Nat)
    (hi : i ∈ ids) (p : P) (hD : diffSet U r (sig i) = [p])
    (hS : IsCert U N ids sig S) : p ∈ S := by
  obtain ⟨q, hq, hne⟩ := hS.2 r hr i hi
  have hmem : q ∈ diffSet U r (sig i) := (mem_diffSet U r (sig i) q).mpr ⟨hS.1 q hq, hne⟩
  rw [hD, List.mem_singleton] at hmem
  rw [← hmem]
  exact hq

/-- A certificate exists iff no difference set is empty (and then `U` itself is one). -/
theorem cert_exists_iff (U : List P) (N : List (P → Bool)) (ids : List Nat)
    (sig : Nat → P → Bool) :
    (∃ S, IsCert U N ids sig S) ↔ ∀ r ∈ N, ∀ i ∈ ids, diffSet U r (sig i) ≠ [] := by
  constructor
  · intro h r hr i hi hD
    obtain ⟨S, hS⟩ := h
    obtain ⟨q, hq, hne⟩ := hS.2 r hr i hi
    have hmem : q ∈ diffSet U r (sig i) := (mem_diffSet U r (sig i) q).mpr ⟨hS.1 q hq, hne⟩
    rw [hD] at hmem
    cases hmem
  · intro h
    refine ⟨U, fun p hp => hp, fun r hr i hi => ?_⟩
    cases hD : diffSet U r (sig i) with
    | nil => exact absurd hD (h r hr i hi)
    | cons p rest =>
      have hp : p ∈ diffSet U r (sig i) := by rw [hD]; simp
      exact ⟨p, ((mem_diffSet U r (sig i) p).mp hp).1, ((mem_diffSet U r (sig i) p).mp hp).2⟩

/-- **[OBSTRUCTION]** A null response that agrees with some skill on every probe of `U`
admits no certificate at all. -/
theorem indistinguishable_null_no_certificate (U : List P) (N : List (P → Bool))
    (ids : List Nat) (sig : Nat → P → Bool) (r : P → Bool) (hr : r ∈ N) (i : Nat)
    (hi : i ∈ ids) (hmim : ∀ p ∈ U, r p = sig i p) (S : List P) :
    ¬ IsCert U N ids sig S := by
  intro hS
  obtain ⟨q, hq, hne⟩ := hS.2 r hr i hi
  exact hne (hmim q (hS.1 q hq))

/-- Executable certificate check. -/
def certB [DecidableEq P] (U : List P) (N : List (P → Bool)) (ids : List Nat)
    (sig : Nat → P → Bool) (S : List P) : Bool :=
  S.all (fun p => decide (p ∈ U)) &&
    N.all (fun r => ids.all (fun i => S.any (fun p => decide (r p ≠ sig i p))))

theorem certB_iff [DecidableEq P] (U : List P) (N : List (P → Bool)) (ids : List Nat)
    (sig : Nat → P → Bool) (S : List P) :
    certB U N ids sig S = true ↔ IsCert U N ids sig S := by
  simp [certB, IsCert, List.all_eq_true, List.any_eq_true]

end Certificates

/-! ## D. Certificate-gated admission -/

section Admission

variable {P : Type}

/-- Certificate agreement: the query matches the signature of `i` on every probe of `S`. -/
def certOK (sig : Nat → P → Bool) (S : List P) (r : P → Bool) (i : Nat) : Bool :=
  S.all (fun p => decide (r p = sig i p))

/-- Certificate-gated admission. The decoder proposes an identifier; it is admitted only
if it is a live skill and the query agrees with its signature on the certificate `S`. -/
def admitSkill (dec : (P → Bool) → Option Nat) (ids : List Nat) (sig : Nat → P → Bool)
    (S : List P) (r : P → Bool) : Option Nat :=
  match dec r with
  | none => none
  | some i => if decide (i ∈ ids) && certOK sig S r i then some i else none

theorem certOK_iff (sig : Nat → P → Bool) (S : List P) (r : P → Bool) (i : Nat) :
    certOK sig S r i = true ↔ ∀ p ∈ S, r p = sig i p := by
  simp [certOK]

/-- Exact characterisation of an admission. -/
theorem admitSkill_eq_some (dec : (P → Bool) → Option Nat) (ids : List Nat)
    (sig : Nat → P → Bool) (S : List P) (r : P → Bool) (i : Nat) :
    admitSkill dec ids sig S r = some i ↔
      (dec r = some i ∧ i ∈ ids ∧ ∀ p ∈ S, r p = sig i p) := by
  unfold admitSkill
  cases hd : dec r with
  | none => simp
  | some j =>
    dsimp only
    by_cases hc : (decide (j ∈ ids) && certOK sig S r j) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq, certOK_iff] at hc
      constructor
      · intro h
        cases h
        exact ⟨rfl, hc.1, hc.2⟩
      · intro h
        exact h.1
    · rw [ite_eq_right hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq, certOK_iff] at hc
      constructor
      · intro h
        cases h
      · intro h
        cases h.1
        exact absurd ⟨h.2.1, h.2.2⟩ hc

/-- SAFETY of the gate: every admission is a live skill, certificate-consistent, and the
decoder's own proposal. -/
theorem admitSkill_sound (dec : (P → Bool) → Option Nat) (ids : List Nat)
    (sig : Nat → P → Bool) (S : List P) (r : P → Bool) (i : Nat)
    (h : admitSkill dec ids sig S r = some i) : i ∈ ids ∧ ∀ p ∈ S, r p = sig i p :=
  ((admitSkill_eq_some dec ids sig S r i).mp h).2

/-- Completeness on in-distribution queries. -/
theorem admitSkill_complete (dec : (P → Bool) → Option Nat) (ids : List Nat)
    (sig : Nat → P → Bool) (S : List P) (c : Nat) (hc : c ∈ ids)
    (hd : dec (sig c) = some c) : admitSkill dec ids sig S (sig c) = some c :=
  (admitSkill_eq_some dec ids sig S (sig c) c).mpr ⟨hd, hc, fun _ _ => rfl⟩

/-- **[ZERO OOD FALSE ADMISSION IFF SEPARATED]** Over every decoder (the worst case), no
null response in `N` is ever admitted iff `S` separates every null from every skill. -/
theorem zero_ood_false_admit_iff_separated (ids : List Nat) (sig : Nat → P → Bool)
    (S : List P) (N : List (P → Bool)) :
    (∀ dec : (P → Bool) → Option Nat, ∀ r ∈ N, admitSkill dec ids sig S r = none) ↔
      (∀ r ∈ N, ∀ i ∈ ids, ∃ p ∈ S, r p ≠ sig i p) := by
  constructor
  · intro h r hr i hi
    apply Classical.byContradiction
    intro hneg
    have hall : ∀ p ∈ S, r p = sig i p := fun p hp =>
      Classical.byContradiction (fun hne => hneg ⟨p, hp, hne⟩)
    have hadm : admitSkill (fun _ => some i) ids sig S r = some i :=
      (admitSkill_eq_some (fun _ => some i) ids sig S r i).mpr ⟨rfl, hi, hall⟩
    have hz := h (fun _ => some i) r hr
    rw [hadm] at hz
    cases hz
  · intro h dec r hr
    cases e : admitSkill dec ids sig S r with
    | none => rfl
    | some i =>
      obtain ⟨hi, hc⟩ := admitSkill_sound dec ids sig S r i e
      obtain ⟨p, hp, hne⟩ := h r hr i hi
      exact absurd (hc p hp) hne

/-- A null certificate gives zero OOD false admission for every decoder. -/
theorem cert_zero_ood (U : List P) (N : List (P → Bool)) (ids : List Nat)
    (sig : Nat → P → Bool) (S : List P) (h : IsCert U N ids sig S)
    (dec : (P → Bool) → Option Nat) (r : P → Bool) (hr : r ∈ N) :
    admitSkill dec ids sig S r = none :=
  (zero_ood_false_admit_iff_separated ids sig S N).mpr h.2 dec r hr

/-- Full pipeline SAFETY: the shielded tree followed by the gate admits `i` only if every
prefix was cleared, the tree proposed `i`, `i` is live and the certificate agrees. -/
theorem shielded_admission_safety (veto : List (P × Bool) → Bool) (T : Tree P)
    (ids : List Nat) (sig : Nat → P → Bool) (S : List P) (r : P → Bool) (i : Nat)
    (h : admitSkill (fun q => shieldedRun veto T q []) ids sig S r = some i) :
    AllClear veto [] (T.trace r) ∧ T.eval r = some i ∧ i ∈ ids ∧ ∀ p ∈ S, r p = sig i p := by
  obtain ⟨hd, hi, hc⟩ := (admitSkill_eq_some _ ids sig S r i).mp h
  obtain ⟨he, hcl⟩ := (prefix_safety_dominance_invariant veto T r [] i).mp hd
  exact ⟨hcl, he, hi, hc⟩

end Admission

/-! ## E. Mimic obstruction -/

section Mimic

variable {P : Type}

/-- A decoder that reads only the probes in `S`. -/
def Local (S : List P) (dec : (P → Bool) → Option Nat) : Prop :=
  ∀ r r' : P → Bool, (∀ p ∈ S, r p = r' p) → dec r = dec r'

/-- **[MIMIC OBSTRUCTION]** If a null response mimics a live skill `c` on `S`, then every
`S`-local decoder that is complete on the skills falsely admits it as `c`, gate included.
Separation by `S` is therefore necessary, not just sufficient. -/
theorem mimic_ood_obstruction (dec : (P → Bool) → Option Nat) (ids : List Nat)
    (sig : Nat → P → Bool) (S : List P) (hloc : Local S dec)
    (hcomp : ∀ i ∈ ids, dec (sig i) = some i) (r : P → Bool) (c : Nat) (hc : c ∈ ids)
    (hmim : ∀ p ∈ S, r p = sig c p) : admitSkill dec ids sig S r = some c :=
  (admitSkill_eq_some dec ids sig S r c).mpr
    ⟨(hloc r (sig c) hmim).trans (hcomp c hc), hc, hmim⟩

end Mimic

/-! ## F. Hot == Cold and k! order invariance -/

section Invariance

variable {P : Type}

theorem opt_ext (a b : Option Nat) (h : ∀ j, a = some j ↔ b = some j) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      have e := (h j).mpr rfl
      cases e
  | some i => exact ((h i).mp rfl).symm

theorem filter_eq_some (x : Option Nat) (keep : Nat → Bool) (j : Nat) :
    x.filter keep = some j ↔ (x = some j ∧ keep j = true) := by
  cases x with
  | none => simp [Option.filter]
  | some i =>
    constructor
    · intro h
      cases hk : keep i
      · simp [Option.filter, hk] at h
      · simp [Option.filter, hk] at h
        subst h
        exact ⟨rfl, hk⟩
    · intro h
      obtain ⟨e, hk⟩ := h
      cases e
      simp [Option.filter, hk]

/-- **[Hot == Cold]** Filtering the hot admission by `keep` equals a cold admission over the
excised live set. An excised skill never resurrects. -/
theorem hot_eq_cold (dec : (P → Bool) → Option Nat) (ids : List Nat) (sig : Nat → P → Bool)
    (S : List P) (r : P → Bool) (keep : Nat → Bool) :
    (admitSkill dec ids sig S r).filter keep = admitSkill dec (ids.filter keep) sig S r := by
  apply opt_ext
  intro j
  rw [filter_eq_some, admitSkill_eq_some, admitSkill_eq_some, List.mem_filter]
  constructor
  · intro h
    exact ⟨h.1.1, ⟨h.1.2.1, h.2⟩, h.1.2.2⟩
  · intro h
    exact ⟨⟨h.1, h.2.1.1, h.2.2⟩, h.2.1.2⟩

/-- Excision keeps a certificate a certificate. -/
theorem cert_excise (U : List P) (N : List (P → Bool)) (ids : List Nat)
    (sig : Nat → P → Bool) (S : List P) (keep : Nat → Bool) (h : IsCert U N ids sig S) :
    IsCert U N (ids.filter keep) sig S :=
  ⟨h.1, fun r hr i hi => h.2 r hr i (List.mem_filter.mp hi).1⟩

/-- **[k! order invariance]** Admission depends on neither the order of the live set nor the
order of the certificate. -/
theorem admitSkill_perm (dec : (P → Bool) → Option Nat) {ids ids' : List Nat}
    (sig : Nat → P → Bool) {S S' : List P} (r : P → Bool) (hi : ids.Perm ids')
    (hS : S.Perm S') : admitSkill dec ids sig S r = admitSkill dec ids' sig S' r := by
  apply opt_ext
  intro j
  rw [admitSkill_eq_some, admitSkill_eq_some, hi.mem_iff]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun p hp => h.2.2 p (hS.mem_iff.mpr hp)⟩
  · intro h
    exact ⟨h.1, h.2.1, fun p hp => h.2.2 p (hS.mem_iff.mp hp)⟩

theorem cert_perm {U : List P} {N N' : List (P → Bool)} {ids ids' : List Nat}
    {sig : Nat → P → Bool} {S S' : List P} (hN : N.Perm N') (hi : ids.Perm ids')
    (hS : S.Perm S') : IsCert U N ids sig S ↔ IsCert U N' ids' sig S' := by
  constructor
  · intro h
    refine ⟨fun p hp => h.1 p (hS.mem_iff.mpr hp), fun r hr i hi' => ?_⟩
    obtain ⟨p, hp, hne⟩ := h.2 r (hN.mem_iff.mpr hr) i (hi.mem_iff.mpr hi')
    exact ⟨p, hS.mem_iff.mp hp, hne⟩
  · intro h
    refine ⟨fun p hp => h.1 p (hS.mem_iff.mp hp), fun r hr i hi' => ?_⟩
    obtain ⟨p, hp, hne⟩ := h.2 r (hN.mem_iff.mp hr) i (hi.mem_iff.mp hi')
    exact ⟨p, hS.mem_iff.mpr hp, hne⟩

/-- The minimum certificate is invariant under any reordering of the null class and of the
skill bank. -/
theorem minCert_perm {U : List P} {N N' : List (P → Bool)} {ids ids' : List Nat}
    {sig : Nat → P → Bool} {S : List P} (hN : N.Perm N') (hi : ids.Perm ids') :
    MinCert U N ids sig S ↔ MinCert U N' ids' sig S := by
  have e : ∀ T : List P, IsCert U N ids sig T ↔ IsCert U N' ids' sig T :=
    fun T => cert_perm hN hi (List.Perm.refl T)
  simp only [MinCert, e]

end Invariance

theorem two_le_length {α : Type} (l : List α) (a b : α) (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : 2 ≤ l.length := by
  match l, ha, hb with
  | [], ha, _ => cases ha
  | [_], ha, hb =>
    rw [List.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _, _, _ =>
    simp only [List.length_cons]
    omega

/-! ## G. Concrete witnesses and countermodels -/

namespace Fixture

def bits (b0 b1 b2 b3 : Bool) : Nat → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | _ => false

/-- Probe universe. -/
def U : List Nat := [0, 1, 2, 3]
/-- Live overlapping skills. -/
def ids : List Nat := [0, 1, 2]
/-- Signatures on probes 0..3: skill 0 = 1100, skill 1 = 1010, skill 2 = 0110. -/
def sig : Nat → Nat → Bool
  | 0 => bits true true false false
  | 1 => bits true false true false
  | 2 => bits false true true false
  | _ => bits false false false false
/-- Null class: two OOD responses, 1000 and 0001. -/
def nullA : Nat → Bool := bits true false false false
def nullB : Nat → Bool := bits false false false true
def N : List (Nat → Bool) := [nullA, nullB]
/-- A null that copies skill 0 on all of `U`. -/
def nullC : Nat → Bool := bits true true false false

def S12 : List Nat := [1, 2]
def S01 : List Nat := [0, 1]

/-- The six per-skill difference sets of the fixture. -/
theorem diff_witness :
    diffSet U nullA (sig 0) = [1] ∧ diffSet U nullA (sig 1) = [2] ∧
    diffSet U nullA (sig 2) = [0, 1, 2] ∧ diffSet U nullB (sig 0) = [0, 1, 3] ∧
    diffSet U nullB (sig 1) = [0, 2, 3] ∧ diffSet U nullB (sig 2) = [1, 2, 3] := by
  decide

theorem fixture_lower (S : List Nat) (h : IsCert U N ids sig S) : 2 ≤ S.length := by
  have h1 : 1 ∈ S :=
    forced_probe U N ids sig S nullA (by simp [N]) 0 (by simp [ids]) 1 diff_witness.1 h
  have h2 : 2 ∈ S :=
    forced_probe U N ids sig S nullA (by simp [N]) 1 (by simp [ids]) 2 diff_witness.2.1 h
  exact two_le_length S 1 2 h1 h2 (by decide)

/-- **[WITNESS 1]** `[1, 2]` is a minimum null certificate of size exactly 2, equivalently a
minimum hitting set of the difference family; its reordering is also minimum; `[0, 1]`
and `[1]` are not certificates. -/
theorem minimal_null_certificate_witness :
    MinCert U N ids sig S12 ∧ MinHit U (family U N ids sig) S12 ∧ S12.length = 2 ∧
    MinCert U N ids sig [2, 1] ∧ ¬ IsCert U N ids sig S01 ∧ ¬ IsCert U N ids sig [1] := by
  have hmin : MinCert U N ids sig S12 :=
    ⟨(certB_iff U N ids sig S12).mp rfl, fun S' h => fixture_lower S' h⟩
  refine ⟨hmin, (minimal_certificate_iff_hitting_set U N ids sig S12).mp hmin, rfl,
    ⟨(certB_iff U N ids sig [2, 1]).mp rfl, fun S' h => fixture_lower S' h⟩, ?_, ?_⟩
  · intro h
    have e := (certB_iff U N ids sig S01).mpr h
    have f : certB U N ids sig S01 = false := rfl
    rw [f] at e
    cases e
  · intro h
    have e := (certB_iff U N ids sig [1]).mpr h
    have f : certB U N ids sig [1] = false := rfl
    rw [f] at e
    cases e

/-- Fixture decision tree: probe 0, then probe 1. -/
def T : Tree Nat := .node 0 (.leaf (some 2)) (.node 1 (.leaf (some 1)) (.leaf (some 0)))

def noVeto : List (Nat × Bool) → Bool := fun _ => false
/-- SAFETY lane vetoes the intermediate prefix "probe 0 answered yes". -/
def vetoP0 : List (Nat × Bool) → Bool := fun pre => decide (pre = [(0, true)])

def pipeline (veto : List (Nat × Bool) → Bool) (live : List Nat) (S : List Nat)
    (r : Nat → Bool) : Option Nat :=
  admitSkill (fun q => shieldedRun veto T q []) live sig S r

/-- **[WITNESS 2]** End-to-end pipeline: with the certificate `[1, 2]` all three skills are
admitted and both nulls abstain; with `[0, 1]` the mimic `nullA` is falsely admitted as
skill 1; a veto on the intermediate prefix `[(0, true)]` blocks skills 0 and 1 mid-probe
while skill 2 still passes; excising skill 1 makes its query abstain (no resurrection). -/
theorem pipeline_witness :
    pipeline noVeto ids S12 (sig 0) = some 0 ∧ pipeline noVeto ids S12 (sig 1) = some 1 ∧
    pipeline noVeto ids S12 (sig 2) = some 2 ∧
    pipeline noVeto ids S12 nullA = none ∧ pipeline noVeto ids S12 nullB = none ∧
    T.eval nullA = some 1 ∧ pipeline noVeto ids S01 nullA = some 1 ∧
    pipeline vetoP0 ids S12 (sig 0) = none ∧ pipeline vetoP0 ids S12 (sig 1) = none ∧
    pipeline vetoP0 ids S12 (sig 2) = some 2 ∧
    pipeline noVeto (ids.filter (fun i => i != 1)) S12 (sig 1) = none ∧
    pipeline noVeto (ids.filter (fun i => i != 1)) S12 (sig 0) = some 0 := by
  decide

/-- Zero OOD false admission on the fixture, for every decoder whatsoever. -/
theorem fixture_zero_ood :
    ∀ dec : (Nat → Bool) → Option Nat, ∀ r ∈ N, admitSkill dec ids sig S12 r = none :=
  fun dec r hr =>
    cert_zero_ood U N ids sig S12 (certB_iff U N ids sig S12 |>.mp rfl) dec r hr

/-- `S01`-local decoder, complete on the three skills. -/
def dec01 (r : Nat → Bool) : Option Nat :=
  match r 0, r 1 with
  | true, true => some 0
  | true, false => some 1
  | false, true => some 2
  | false, false => none

theorem dec01_local : Local S01 dec01 := by
  intro r r' h
  have h0 : r 0 = r' 0 := h 0 (by simp [S01])
  have h1 : r 1 = r' 1 := h 1 (by simp [S01])
  simp only [dec01, h0, h1]

theorem dec01_complete : ∀ i ∈ ids, dec01 (sig i) = some i := by
  decide

/-- **[COUNTERMODEL: MIMIC OOD OBSTRUCTION]** With the non-separating probe set `[0, 1]`, the
null `nullA` mimics skill 1; a local decoder complete on the skills then falsely admits it
through the gate, so zero OOD false admission fails, while the separating certificate
`[1, 2]` rejects it. Separation is necessary. -/
theorem mimic_ood_obstruction_countermodel :
    Local S01 dec01 ∧ (∀ i ∈ ids, dec01 (sig i) = some i) ∧
    (∀ p ∈ S01, nullA p = sig 1 p) ∧ admitSkill dec01 ids sig S01 nullA = some 1 ∧
    ¬ (∀ r ∈ N, ∀ i ∈ ids, ∃ p ∈ S01, r p ≠ sig i p) ∧
    admitSkill dec01 ids sig S12 nullA = none := by
  have hmim : ∀ p ∈ S01, nullA p = sig 1 p := by decide
  have hadm : admitSkill dec01 ids sig S01 nullA = some 1 :=
    mimic_ood_obstruction dec01 ids sig S01 dec01_local dec01_complete nullA 1
      (by decide) hmim
  refine ⟨dec01_local, dec01_complete, hmim, hadm, ?_, by decide⟩
  intro hsep
  have hz := (zero_ood_false_admit_iff_separated ids sig S01 N).mpr hsep dec01 nullA
    (by simp [N])
  rw [hadm] at hz
  cases hz

/-- **[COUNTERMODEL]** Adding a null that copies skill 0 on every probe destroys every
certificate: no probe budget achieves zero OOD false admission. -/
theorem indistinguishable_null_witness (S : List Nat) : ¬ IsCert U (nullC :: N) ids sig S :=
  indistinguishable_null_no_certificate U (nullC :: N) ids sig nullC (by simp) 0
    (by simp [ids]) (by decide) S

/-- k! witness: reordering the bank and the certificate changes no admission. -/
theorem perm_witness (dec : (Nat → Bool) → Option Nat) (r : Nat → Bool) :
    admitSkill dec ids sig S12 r = admitSkill dec [2, 0, 1] sig [2, 1] r :=
  admitSkill_perm dec sig r (by decide) (by decide)

end Fixture

end V7M23

#print axioms V7M23.prefix_safety_dominance_invariant
#print axioms V7M23.veto_prefix_forces_abstain
#print axioms V7M23.shielded_transparent
#print axioms V7M23.stricter_safety_admits_less
#print axioms V7M23.cert_iff_hitting
#print axioms V7M23.minimal_certificate_iff_hitting_set
#print axioms V7M23.irredundant_certificate_iff_hitting_set
#print axioms V7M23.forced_probe
#print axioms V7M23.cert_exists_iff
#print axioms V7M23.indistinguishable_null_no_certificate
#print axioms V7M23.admitSkill_eq_some
#print axioms V7M23.zero_ood_false_admit_iff_separated
#print axioms V7M23.shielded_admission_safety
#print axioms V7M23.mimic_ood_obstruction
#print axioms V7M23.hot_eq_cold
#print axioms V7M23.admitSkill_perm
#print axioms V7M23.minCert_perm
#print axioms V7M23.Fixture.minimal_null_certificate_witness
#print axioms V7M23.Fixture.pipeline_witness
#print axioms V7M23.Fixture.fixture_zero_ood
#print axioms V7M23.Fixture.mimic_ood_obstruction_countermodel
#print axioms V7M23.Fixture.indistinguishable_null_witness
#print axioms V7M23.Fixture.perm_witness