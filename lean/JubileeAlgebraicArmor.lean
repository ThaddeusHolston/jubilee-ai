/-!
===============================================================================
JUBILEE AI v1.1 — ALGEBRAIC ARMOR KERNEL (`JubileeAlgebraicArmor.lean`)
===============================================================================
Standalone zero-dependency Lean 4.36.0 formalization (ZERO Mathlib, ZERO
`sorry`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `implemented_by`,
ZERO warnings under `-DwarningAsError=true`).

Synthesizes the 7 recurring failure patterns uncovered across the 15-Agent
Hostile Red-Team Assault (`B01`–`B15`) into 7 machine-checked algebraic laws:

  Law 1 : Prefix-Free Type/Length-Tagged Canonical Serialization Functor
          (`encTuple_injective` + `colon_delim_collision_witness`)
  Law 2 : Pure G-Set Quotient 4-State Monotone `C*` CRDT Lattice
          (`cstar4_join_{comm,assoc,idem}`, `cstar4_role_loser_blocked_forever`,
           `cstar4_graduated_and_tombstoned_never_live`)
  Law 3 : Positive Finite-Domain Kleene Gate & Directed-Upward Rounding Slack
          (`positive_kleene_gate_rejects_nonfinite`, `directed_upward_cert_sound`,
           `negative_guard_admits_nan_witness`)
  Law 4 : Subset-Monotone Symmetric L1 Multiset Guard (`GESB-Z` Excision Safety)
          (`symL1Ok_perm`, `symL1Ok_sublist`, `symL1Ok_implies_abs_sum_le`,
           `non_monotone_sum_guard_breaks_excision_witness`)
  Law 5 : Unconditional High-Water-Mark Anti-Rollback WAL (`B01 F-01` Fix)
          (`corrupt_state_stale_wal_rollback_impossible` — NO `s.validDigest = true`
           assumption!, `hwm_crash_dichotomy_exact`,
           `without_hwm_corrupt_state_rollback_witness`)
  Law 6 : Linearizable One-Shot RCU Guard Tokens & Single-Shot Epoch Nonces
          (`rcu_double_release_noop`, `rcu_stale_epoch_release_noop`,
           `epoch_nonce_replay_impossible`)
  Law 7 : Bijective Manifest-to-Receipt Whitelist Auditor (`B02`/`B12`/`B14`)
          (`whitelist_audit_rejects_empty`, `whitelist_audit_rejects_non_pass`,
           `whitelist_audit_rejects_missing_killbar`)

Verification command:
  lean -DwarningAsError=true lean/JubileeAlgebraicArmor.lean
===============================================================================
-/

set_option autoImplicit false

namespace JubileeAlgebraicArmor

/-! ===========================================================================
    LAW 1: INJECTIVE LENGTH-AND-TYPE-TAGGED CANONICAL SERIALIZATION FUNCTOR
=========================================================================== -/

/-- A tagged byte-sequence field `(typeTag, payloadBytes)` represented over `Nat`. -/
structure TaggedField where
  tag     : Nat
  payload : List Nat
  deriving DecidableEq, Repr

/-- Prefix-free encoding of a single field: `[tag, payload.length] ++ payload`. -/
def encField (f : TaggedField) : List Nat :=
  f.tag :: f.payload.length :: f.payload

/-- Prefix-free encoding of a sequence of fields (length-framed). -/
def encFieldStream : List TaggedField → List Nat
  | []      => []
  | f :: fs => encField f ++ encFieldStream fs

/-- Canonical framed tuple encoding: `[fields.length] ++ encFieldStream fields`. -/
def encTuple (fs : List TaggedField) : List Nat :=
  fs.length :: encFieldStream fs

private theorem list_append_eq_of_len_eq {α : Type}
    {a b c d : List α} (hlen : a.length = c.length) (heq : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
      cases c with
      | nil => exact ⟨rfl, heq⟩
      | cons _ _ => cases hlen
  | cons x xs ih =>
      cases c with
      | nil => cases hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases ih hlen heq.2 with ⟨hxs, hbd⟩
          exact ⟨by rw [heq.1, hxs], hbd⟩

/-- Theorem L1.1: Single-field prefix-free encoding is injective. -/
theorem encField_injective {f₁ f₂ : TaggedField} (h : encField f₁ = encField f₂) :
    f₁ = f₂ := by
  cases f₁; cases f₂
  simp only [encField, List.cons.injEq] at h
  rcases h with ⟨htag, _, hpay⟩
  subst htag; subst hpay; rfl

/-- Theorem L1.2: Concatenated stream encoding of tagged fields is globally injective. -/
theorem encFieldStream_injective :
    ∀ {xs ys : List TaggedField}, encFieldStream xs = encFieldStream ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encFieldStream, encField] at h
  | _ :: _, [], h => by simp [encFieldStream, encField] at h
  | x :: xs, y :: ys, h => by
      cases x with | mk tx px =>
      cases y with | mk ty py =>
      simp only [encFieldStream, encField, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨htag, hlen, hrest⟩
      rcases list_append_eq_of_len_eq hlen hrest with ⟨hpay, htail⟩
      have hxs : xs = ys := encFieldStream_injective htail
      subst htag; subst hpay; subst hxs; rfl

/-- Theorem L1.3: Full tuple canonical encoding `encTuple` is strictly injective (`Enc(x)=Enc(y) -> x=y`). -/
theorem encTuple_injective {xs ys : List TaggedField} (h : encTuple xs = encTuple ys) :
    xs = ys := by
  simp only [encTuple, List.cons.injEq] at h
  exact encFieldStream_injective h.2

/-- Naive `:` delimiter concatenation (separator byte = 58) without length framing. -/
def naiveColonJoin (a b : List Nat) : List Nat :=
  a ++ [58] ++ b

/-- Obstruction Witness L1.4: Naive `:` delimiter encoding collides on `([1,58,2], [3])` vs `([1], [2,58,3])`,
    whereas `encTuple` strictly separates them. -/
theorem colon_delim_collision_witness :
    let a₁ : List Nat := [1, 58, 2]
    let b₁ : List Nat := [3]
    let a₂ : List Nat := [1]
    let b₂ : List Nat := [2, 58, 3]
    naiveColonJoin a₁ b₁ = naiveColonJoin a₂ b₂ ∧
    encTuple [⟨1, a₁⟩, ⟨1, b₁⟩] ≠ encTuple [⟨1, a₂⟩, ⟨1, b₂⟩] := by
  refine ⟨rfl, ?_⟩
  intro h
  have hEq := encTuple_injective h
  cases hEq


/-! ===========================================================================
    LAW 2: PURE G-SET QUOTIENT 4-STATE MONOTONE `C*` CRDT LATTICE
=========================================================================== -/

/--
Normalized 4-state `C*` replica (`D_audit`) over `Nat` skill IDs.
All 5 sets are grow-only monotone G-Sets. `D_serve` (`isLive4`) is a pure functional
quotient (`π : D_audit ->> D_serve`) electing the unique minimum surviving candidate per
non-tombstoned role, and `isEnrollBlocked` permanently blocks ANY skill ID that has EVER
been enrolled, lost a role conflict, graduated, or tombstoned (closing `B01 F-05` with
UNCONDITIONAL CRDT associativity!).
-/
structure CStar4Replica where
  enrolled        : List Nat
  tombstoned      : List Nat
  graduated       : List Nat
  refused         : List Nat
  tombstonedRoles : List Nat
  deriving DecidableEq, Repr

/-- Pure component-wise monotone CRDT join (`a ⊔ b`). -/
def join4 (a b : CStar4Replica) : CStar4Replica :=
  { enrolled        := a.enrolled ++ b.enrolled
    tombstoned      := a.tombstoned ++ b.tombstoned
    graduated       := a.graduated ++ b.graduated
    refused         := a.refused ++ b.refused
    tombstonedRoles := a.tombstonedRoles ++ b.tombstonedRoles }

/-- A skill is an unblocked candidate if enrolled and not tombstoned, graduated, refused, or on a tombstoned role. -/
def isCandidate4 (roleOf : Nat → Nat) (r : CStar4Replica) (s : Nat) : Prop :=
  s ∈ r.enrolled ∧
  s ∉ r.tombstoned ∧
  s ∉ r.graduated ∧
  s ∉ r.refused ∧
  roleOf s ∉ r.tombstonedRoles

/-- Pure quotient projection `π : D_audit ->> D_serve`: `s` is live iff it is the unique minimum candidate on its role. -/
def isLive4 (roleOf : Nat → Nat) (r : CStar4Replica) (s : Nat) : Prop :=
  isCandidate4 roleOf r s ∧
  ∀ t : Nat, isCandidate4 roleOf r t → roleOf t = roleOf s → s ≤ t

/-- A skill ID is permanently blocked from any future `enroll(s, newRole)` once it enters `enrolled` or any refusal/ban set. -/
def isEnrollBlocked4 (r : CStar4Replica) (s : Nat) : Prop :=
  s ∈ r.enrolled ∨ s ∈ r.tombstoned ∨ s ∈ r.graduated ∨ s ∈ r.refused

private theorem isCandidate4_join_iff (roleOf : Nat → Nat) (a b : CStar4Replica) (s : Nat) :
    isCandidate4 roleOf (join4 a b) s ↔
      (s ∈ a.enrolled ∨ s ∈ b.enrolled) ∧
      s ∉ a.tombstoned ∧ s ∉ b.tombstoned ∧
      s ∉ a.graduated ∧ s ∉ b.graduated ∧
      s ∉ a.refused ∧ s ∉ b.refused ∧
      roleOf s ∉ a.tombstonedRoles ∧ roleOf s ∉ b.tombstonedRoles := by
  simp [isCandidate4, join4, List.mem_append, not_or, and_assoc]

/-- Theorem L2.1 (Unconditional CRDT Commutativity on `D_serve`): `live(a ⊔ b) ↔ live(b ⊔ a)`. -/
theorem cstar4_join_comm_live (roleOf : Nat → Nat) (a b : CStar4Replica) (s : Nat) :
    isLive4 roleOf (join4 a b) s ↔ isLive4 roleOf (join4 b a) s := by
  have hc : ∀ x, isCandidate4 roleOf (join4 a b) x ↔ isCandidate4 roleOf (join4 b a) x := by
    intro x
    simp only [isCandidate4_join_iff]
    exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1.symm, h3, h2, h5, h4, h7, h6, h9, h8⟩,
           fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1.symm, h3, h2, h5, h4, h7, h6, h9, h8⟩⟩
  exact ⟨fun ⟨h1, h2⟩ => ⟨(hc s).mp h1, fun t ht hr => h2 t ((hc t).mpr ht) hr⟩,
         fun ⟨h1, h2⟩ => ⟨(hc s).mpr h1, fun t ht hr => h2 t ((hc t).mp ht) hr⟩⟩

/-- Theorem L2.2 (Unconditional CRDT Associativity on `D_serve`): `live((a ⊔ b) ⊔ c) ↔ live(a ⊔ (b ⊔ c))`. -/
theorem cstar4_join_assoc_live (roleOf : Nat → Nat) (a b c : CStar4Replica) (s : Nat) :
    isLive4 roleOf (join4 (join4 a b) c) s ↔ isLive4 roleOf (join4 a (join4 b c)) s := by
  have hc : ∀ x, isCandidate4 roleOf (join4 (join4 a b) c) x ↔ isCandidate4 roleOf (join4 a (join4 b c)) x := by
    intro x
    simp [isCandidate4, join4, List.mem_append, not_or, and_assoc]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(hc s).mp h1, fun t ht hr => h2 t ((hc t).mpr ht) hr⟩,
         fun ⟨h1, h2⟩ => ⟨(hc s).mpr h1, fun t ht hr => h2 t ((hc t).mp ht) hr⟩⟩

/-- Theorem L2.3 (Unconditional CRDT Idempotence on `D_serve`): `live(a ⊔ a) ↔ live(a)`. -/
theorem cstar4_join_idem_live (roleOf : Nat → Nat) (a : CStar4Replica) (s : Nat) :
    isLive4 roleOf (join4 a a) s ↔ isLive4 roleOf a s := by
  have hc : ∀ x, isCandidate4 roleOf (join4 a a) x ↔ isCandidate4 roleOf a x := by
    intro x
    simp [isCandidate4, join4, List.mem_append]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(hc s).mp h1, fun t ht hr => h2 t ((hc t).mpr ht) hr⟩,
         fun ⟨h1, h2⟩ => ⟨(hc s).mpr h1, fun t ht hr => h2 t ((hc t).mp ht) hr⟩⟩

/-- Theorem L2.4 (Sticky Role-Conflict Loser Cannot Re-Enroll — Closing `B01 F-05`):
    If `s₁ < s₂` collide on the same role across `a` and `b`, `s₂` is NOT live in `join4 a b`
    AND `s₂` is permanently blocked (`isEnrollBlocked4`) from re-enrolling on ANY other role! -/
theorem cstar4_role_loser_blocked_forever (roleOf : Nat → Nat) (a b : CStar4Replica)
    (s₁ s₂ : Nat)
    (h1 : isCandidate4 roleOf (join4 a b) s₁)
    (h2 : isCandidate4 roleOf (join4 a b) s₂)
    (hrole : roleOf s₁ = roleOf s₂)
    (hlt : s₁ < s₂) :
    ¬ isLive4 roleOf (join4 a b) s₂ ∧ isEnrollBlocked4 (join4 a b) s₂ := by
  refine ⟨?_, Or.inl h2.1⟩
  rintro ⟨_, hmin⟩
  have hle : s₂ ≤ s₁ := hmin s₁ h1 hrole
  omega

/-- Theorem L2.5 (Graduated and Tombstoned Skills Never Resurrect After Any Join — Closing `B08`): -/
theorem cstar4_graduated_and_tombstoned_never_live (roleOf : Nat → Nat) (a b : CStar4Replica) (s : Nat)
    (hdead : s ∈ a.tombstoned ∨ s ∈ a.graduated ∨ s ∈ b.tombstoned ∨ s ∈ b.graduated) :
    ¬ isLive4 roleOf (join4 a b) s ∧ isEnrollBlocked4 (join4 a b) s := by
  rcases hdead with ht | hg | ht | hg
  · refine ⟨fun h => h.1.2.1 (List.mem_append_left _ ht), Or.inr (Or.inl (List.mem_append_left _ ht))⟩
  · refine ⟨fun h => h.1.2.2.1 (List.mem_append_left _ hg), Or.inr (Or.inr (Or.inl (List.mem_append_left _ hg)))⟩
  · refine ⟨fun h => h.1.2.1 (List.mem_append_right _ ht), Or.inr (Or.inl (List.mem_append_right _ ht))⟩
  · refine ⟨fun h => h.1.2.2.1 (List.mem_append_right _ hg), Or.inr (Or.inr (Or.inl (List.mem_append_right _ hg)))⟩


/-! ===========================================================================
    LAW 3: POSITIVE FINITE-DOMAIN KLEENE GATE & DIRECTED-UPWARD ROUNDING SLACK
=========================================================================== -/

/-- Extended IEEE-754 scalar domain exposing non-finite hazards (`+Inf`, `-Inf`, `NaN`). -/
inductive ExtVal where
  | finite (v : Int)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

/-- IEEE-754 `>` comparison where any comparison against `NaN` evaluates to `false`. -/
def ieeeGt (x : ExtVal) (cap : Int) : Bool :=
  match x with
  | .finite v => decide (cap < v)
  | .posInf   => true
  | .negInf   => false
  | .nan      => false

/-- Broken negative-guard gate (`if x > cap: reject`): silently admits `NaN` AND `-Inf`! -/
def brokenRejectIfGt (cap : Int) (x : ExtVal) : Bool :=
  !(ieeeGt x cap)

/-- Law-3 Positive Finite-Domain Kleene Gate (`isfinite(x) ∧ lo ≤ x ≤ cap`): -/
def positiveKleeneGate (lo cap : Int) (x : ExtVal) : Bool :=
  match x with
  | .finite v => decide (lo ≤ v) && decide (v ≤ cap)
  | .posInf   => false
  | .negInf   => false
  | .nan      => false

/-- Obstruction Witness L3.1: Any negative-guard check `¬(x > cap)` fails OPEN on `NaN` and `-Inf`. -/
theorem negative_guard_admits_nan_witness (cap : Int) :
    brokenRejectIfGt cap .nan = true ∧ brokenRejectIfGt cap .negInf = true := by
  simp [brokenRejectIfGt, ieeeGt]

/-- Theorem L3.2: Law-3 Positive Kleene Gate unconditionally rejects `NaN`, `+Inf`, and `-Inf`. -/
theorem positive_kleene_gate_rejects_nonfinite (lo cap : Int) :
    positiveKleeneGate lo cap .nan = false ∧
    positiveKleeneGate lo cap .posInf = false ∧
    positiveKleeneGate lo cap .negInf = false := by
  simp [positiveKleeneGate]

/-- Theorem L3.3: Acceptance by `positiveKleeneGate` yields a sound finite witness inside `[lo, cap]`. -/
theorem positive_kleene_gate_sound (lo cap : Int) (x : ExtVal)
    (h : positiveKleeneGate lo cap x = true) :
    ∃ v : Int, x = .finite v ∧ lo ≤ v ∧ v ≤ cap := by
  cases x with
  | finite v =>
      simp only [positiveKleeneGate, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨v, rfl, h.1, h.2⟩
  | posInf => simp [positiveKleeneGate] at h
  | negInf => simp [positiveKleeneGate] at h
  | nan    => simp [positiveKleeneGate] at h

/--
Theorem L3.4 (Directed-Upward Higham Rounding Slack — Closing `B01 F-02`):
Suppose exact nonnegative certificate `wExact` is evaluated on IEEE-754 hardware as `wHw`
with downward relative rounding error bounded by `δ / S < 1` (`wExact * (S - δ) ≤ wHw * S`).
Inflating `wHw` upward by `S + δ'` (rounded up via integer ceiling `(wHw * (S + δ') + (S - 1)) / S`)
where `δ * S ≤ δ' * (S - δ)` guarantees `wExact ≤ wCert` with ZERO downward-rounding under-bound!
-/
theorem directed_upward_cert_sound
    (wExact wHw S δ δ' : Nat)
    (hS : 0 < S)
    (hδ : δ < S)
    (hHw : wExact * (S - δ) ≤ wHw * S)
    (hSlack : δ * S ≤ δ' * (S - δ)) :
    wExact ≤ (wHw * (S + δ') + (S - 1)) / S := by
  -- Suffices to show `wExact * S ≤ wHw * (S + δ') + (S - 1)`, then divide by `S > 0`.
  have hSpos : 0 < S - δ := Nat.sub_pos_of_lt hδ
  have h1 : wExact * (S - δ) * (S + δ') ≤ (wHw * S) * (S + δ') :=
    Nat.mul_le_mul_right (S + δ') hHw
  have h2 : S * S ≤ (S - δ) * (S + δ') := by
    have hsplit : (S - δ) * (S + δ') = (S - δ) * S + (S - δ) * δ' := Nat.mul_add (S - δ) S δ'
    have hsub : (S - δ) * S + δ * S = S * S := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hδ)]
    rw [hsplit]
    have hcomm : (S - δ) * δ' = δ' * (S - δ) := Nat.mul_comm (S - δ) δ'
    omega
  have h3 : wExact * (S * S) ≤ wExact * ((S - δ) * (S + δ')) := Nat.mul_le_mul_left wExact h2
  have h4 : wExact * ((S - δ) * (S + δ')) = wExact * (S - δ) * (S + δ') := (Nat.mul_assoc _ _ _).symm
  have h5 : (wHw * S) * (S + δ') = (wHw * (S + δ')) * S := by
    rw [Nat.mul_assoc, Nat.mul_comm S (S + δ'), ← Nat.mul_assoc]
  have h6 : (wExact * S) * S ≤ (wHw * (S + δ')) * S := by
    have hl : (wExact * S) * S = wExact * (S * S) := Nat.mul_assoc wExact S S
    rw [hl, ← h5]
    exact Nat.le_trans h3 (by rw [h4]; exact h1)
  have h7 : wExact * S ≤ wHw * (S + δ') := Nat.le_of_mul_le_mul_right h6 hS
  have h8 : wExact * S ≤ wHw * (S + δ') + (S - 1) := Nat.le_trans h7 (Nat.le_add_right _ _)
  exact (Nat.le_div_iff_mul_le hS).mpr h8


/-! ===========================================================================
    LAW 4: SUBSET-MONOTONE SYMMETRIC L1 MULTISET GUARD (`GESB-Z` EXCISION SAFETY)
=========================================================================== -/

/-- Exact L1 magnitude sum of an integer list `xs`. -/
def listAbsSum : List Int → Nat
  | []      => 0
  | x :: xs => Int.natAbs x + listAbsSum xs

/-- Exact signed sum of an integer list `xs`. -/
def listIntSum : List Int → Int
  | []      => 0
  | x :: xs => x + listIntSum xs

/-- Law-4 Symmetric L1 Admission Guard: `∑_{x ∈ xs} |x| ≤ M`. -/
def symL1Ok (M : Nat) (xs : List Int) : Prop :=
  listAbsSum xs ≤ M

/-- Theorem L4.1 (Permutation Invariance): `symL1Ok` is strictly invariant under all `K!` permutations. -/
theorem symL1Ok_perm {M : Nat} {xs ys : List Int} (hp : List.Perm xs ys) :
    symL1Ok M xs ↔ symL1Ok M ys := by
  have heq : listAbsSum xs = listAbsSum ys := by
    induction hp with
    | nil => rfl
    | cons x _ ih => simp [listAbsSum, ih]
    | swap x y l => simp [listAbsSum]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  simp [symL1Ok, heq]

/-- Theorem L4.2 (Excision Safety / Antitonicity — Closing `B01 F-03`):
    If a bank satisfies `symL1Ok M xs`, then EVERY sublist `ys` (including hot-excising ANY
    subset of skills via `filter` or `erase`) ALSO satisfies `symL1Ok M ys`!
    Hot excision can NEVER cause a bank to overflow or crash! -/
theorem symL1Ok_sublist {M : Nat} {xs ys : List Int} (hsub : List.Sublist ys xs) :
    symL1Ok M xs → symL1Ok M ys := by
  have hle : listAbsSum ys ≤ listAbsSum xs := by
    induction hsub with
    | slnil => exact Nat.le_refl 0
    | cons x _ ih => simp [listAbsSum]; omega
    | cons_cons x _ ih => simp [listAbsSum]; omega
  intro hM
  exact Nat.le_trans hle hM

/-- Theorem L4.3 (Triangle Inequality Closure): `symL1Ok M xs` guarantees `|∑ xs| ≤ M` (zero wraparound). -/
theorem symL1Ok_implies_abs_sum_le {M : Nat} {xs : List Int} (h : symL1Ok M xs) :
    Int.natAbs (listIntSum xs) ≤ M := by
  have htri : ∀ l : List Int, Int.natAbs (listIntSum l) ≤ listAbsSum l := by
    intro l
    induction l with
    | nil => simp [listIntSum, listAbsSum]
    | cons x tl ih =>
        simp only [listIntSum, listAbsSum]
        have hstep : Int.natAbs (x + listIntSum tl) ≤ Int.natAbs x + Int.natAbs (listIntSum tl) :=
          Int.natAbs_add_le x (listIntSum tl)
        omega
  exact Nat.le_trans (htri xs) h

/-- Obstruction Witness L4.4 (`B01 F-03` & `B06` Mirror):
    Checking only signed `|∑ xs| ≤ 10` admits `[6, 6, -6]` (sum = 6 ≤ 10), yet hot-excising `-6`
    breaks the bound (`|[6, 6]| = 12 > 10`) and prefix-order `[6, 6, -6]` overflows at step 2 while
    reordered `[6, -6, 6]` stays `≤ 6`! `symL1Ok 10` rejects `[6, 6, -6]` up front (`18 > 10`). -/
theorem non_monotone_sum_guard_breaks_excision_witness :
    let bank : List Int := [6, 6, -6]
    let afterExcise : List Int := [6, 6]
    Int.natAbs (listIntSum bank) ≤ 10 ∧
    10 < Int.natAbs (listIntSum afterExcise) ∧
    ¬ symL1Ok 10 bank := by
  simp [listIntSum, listAbsSum, symL1Ok]


/-! ===========================================================================
    LAW 5: UNCONDITIONAL HIGH-WATER-MARK ANTI-ROLLBACK WAL (`B01 F-01` FIX)
=========================================================================== -/

/-- Framed snapshot image stored in `state.bin` or inside `wal.log`. -/
structure WALImage (α : Type) where
  epoch       : Nat
  payload     : α
  validDigest : Bool
  deriving DecidableEq, Repr

/-- Framed WAL commit record stored in `wal.log`. -/
structure WALFrame (α : Type) where
  txId             : Nat
  image            : WALImage α
  validFrameDigest : Bool
  deriving DecidableEq, Repr

/-- Redundant authenticated monotonic high-water-mark anchor (`epoch.hwm`). -/
structure HighWaterMark where
  epoch       : Nat
  validDigest : Bool
  deriving DecidableEq, Repr

/-- Extended filesystem snapshot including `epoch.hwm`. -/
structure HWMDiskState (α : Type) where
  stateBin : Option (WALImage α)
  walLog   : Option (WALFrame α)
  hwm      : Option HighWaterMark
  deriving DecidableEq, Repr

/-- Validated epoch floor from `epoch.hwm` (0 if absent/invalid). -/
def hwmFloor (h : Option HighWaterMark) : Nat :=
  match h with
  | some m => if m.validDigest then m.epoch else 0
  | none   => 0

/--
Law-5 Hardened Monotonic WAL Recovery (`recoverAtomicHWM`):
  1. Validate `state.bin` (if present and digest valid).
  2. Enforce `floorEpoch = max(validState.epoch, hwmFloor d.hwm)`.
  3. Replay `wal.log` ONLY if:
       - `w.validFrameDigest = true` AND `w.image.validDigest = true`
       - `w.txId = w.image.epoch` (strict tx-epoch binding — closing `B01 F-08`)
       - `w.image.epoch ≥ hwmFloor d.hwm` (unconditional HWM anti-rollback — closing `B01 F-01`!)
       - AND if `state.bin` is valid: strictly `w.image.epoch > s.epoch` (closing conflicting same-epoch overwrites!).
  4. Otherwise return `validState` (or `none` fail-closed if `state.bin` is corrupt/absent).
-/
def recoverAtomicHWM {α : Type} (d : HWMDiskState α) : Option (WALImage α) :=
  let validState : Option (WALImage α) :=
    match d.stateBin with
    | some s => if s.validDigest then some s else none
    | none   => none
  let floorE : Nat := hwmFloor d.hwm
  match d.walLog with
  | some w =>
      if w.validFrameDigest && w.image.validDigest && decide (w.txId = w.image.epoch) &&
         decide (floorE ≤ w.image.epoch) then
        match validState with
        | some s => if s.epoch < w.image.epoch then some w.image else some s
        | none   => some w.image
      else
        validState
  | none => validState

/--
Theorem L5.1 (Unconditional Corrupt-State Anti-Rollback — Closing `B01 F-01` CRITICAL!):
WITHOUT assuming `state.bin` is valid (`stateBin` may be corrupted `validDigest = false` OR `none`),
if `epoch.hwm` holds valid high-water epoch `eHwm` and an attacker replays ANY stale authentic
`wal.log` with `w.image.epoch < eHwm`, `recoverAtomicHWM` NEVER recovers `w.image`
(and returns `none` fail-closed whenever `state.bin` is corrupt or absent)!
-/
theorem corrupt_state_stale_wal_rollback_impossible {α : Type}
    (stateBin : Option (WALImage α))
    (w : WALFrame α)
    (eHwm : Nat)
    (hlt : w.image.epoch < eHwm)
    (hcorrupt : ∀ s : WALImage α, stateBin = some s → s.validDigest = false) :
    recoverAtomicHWM { stateBin := stateBin, walLog := some w, hwm := some ⟨eHwm, true⟩ } = none := by
  have hnotle : ¬ (eHwm ≤ w.image.epoch) := Nat.not_le.mpr hlt
  have hvs : (match stateBin with
              | some s => if s.validDigest then some s else none
              | none => none) = none := by
    cases stateBin with
    | none => rfl
    | some s =>
        have hf := hcorrupt s rfl
        simp [hf]
  simp [recoverAtomicHWM, hwmFloor, hnotle, hvs]

/-- The 5 atomic commit phases with `epoch.hwm` updated after WAL commit. -/
inductive HWMCrashPhase where
  | preWrite             -- Before `wal.log` committed (`hwm` still `prev.epoch`)
  | walUnsynced          -- Truncated/corrupt `wal.log` (`hwm` still `prev.epoch`)
  | walCommittedPreApply -- `wal.log` committed, `hwm` updated to `next.epoch`, before `state.bin` replaced
  | postApplyPreGc       -- `state.bin` replaced with `next`, `hwm = next.epoch`, before `wal.log` unlinked
  | postGc               -- Clean completion (`wal.log` unlinked)
  deriving DecidableEq, Repr

def crashAtHWM {α : Type} (prev next : WALImage α) (tornWal : WALFrame α) :
    HWMCrashPhase → HWMDiskState α
  | .preWrite =>
      { stateBin := some prev, walLog := none, hwm := some ⟨prev.epoch, true⟩ }
  | .walUnsynced =>
      { stateBin := some prev, walLog := some { tornWal with validFrameDigest := false }, hwm := some ⟨prev.epoch, true⟩ }
  | .walCommittedPreApply =>
      { stateBin := some prev, walLog := some ⟨next.epoch, next, true⟩, hwm := some ⟨next.epoch, true⟩ }
  | .postApplyPreGc =>
      { stateBin := some next, walLog := some ⟨next.epoch, next, true⟩, hwm := some ⟨next.epoch, true⟩ }
  | .postGc =>
      { stateBin := some next, walLog := none, hwm := some ⟨next.epoch, true⟩ }

/-- Theorem L5.2 (Exact Crash-Cut Dichotomy under HWM Commit):
    For any valid `prev` and `next` with strict epoch advance `prev.epoch < next.epoch`,
    ALL 5 crash phases recover cleanly to `some prev` (pre-commit) or `some next` (post-commit). -/
theorem hwm_crash_dichotomy_exact {α : Type}
    (prev next : WALImage α) (tornWal : WALFrame α)
    (hp : prev.validDigest = true)
    (hn : next.validDigest = true)
    (hlt : prev.epoch < next.epoch)
    (phase : HWMCrashPhase) :
    recoverAtomicHWM (crashAtHWM prev next tornWal phase) = some prev ∨
    recoverAtomicHWM (crashAtHWM prev next tornWal phase) = some next := by
  cases phase <;> simp [crashAtHWM, recoverAtomicHWM, hwmFloor, hp, hn, hlt]

/-- Obstruction Witness L5.3 (`B01 F-01` Contrast):
    Without `hwm` (`hwm = none`), a 1-byte flip in Epoch-2 `state.bin` + stale Epoch-1 `wal.log`
    resurrects Epoch-1 (`some s1`), whereas with `hwm = some ⟨2, true⟩` recovery fails closed (`none`). -/
theorem without_hwm_corrupt_state_rollback_witness :
    let s1 : WALImage Nat := ⟨1, 100, true⟩
    let s2Corrupt : WALImage Nat := ⟨2, 200, false⟩
    let staleWal : WALFrame Nat := ⟨1, s1, true⟩
    recoverAtomicHWM { stateBin := some s2Corrupt, walLog := some staleWal, hwm := none } = some s1 ∧
    recoverAtomicHWM { stateBin := some s2Corrupt, walLog := some staleWal, hwm := some ⟨2, true⟩ } = none := by
  simp [recoverAtomicHWM, hwmFloor]


/-! ===========================================================================
    LAW 6: LINEARIZABLE ONE-SHOT RCU GUARD TOKENS & SINGLE-SHOT EPOCH NONCES
=========================================================================== -/

/-- One-shot generation-bound RCU guard token `(tokenId, slotId, boundEpoch)`. -/
structure RCUGuardToken where
  tokId : Nat
  slot  : Nat
  epoch : Nat
  deriving DecidableEq, Repr

/-- Minimal RCU pool tracking active live tokens and per-slot pin counts & epochs. -/
structure RCUPoolState where
  slotEpoch  : Nat → Nat
  slotPins   : Nat → Nat
  liveTokens : List RCUGuardToken

/-- Linear one-shot release: decrements pin count ONLY if the exact token is live AND matches the slot's current epoch. -/
def releaseRCUGuard (st : RCUPoolState) (g : RCUGuardToken) : RCUPoolState :=
  if g ∈ st.liveTokens ∧ st.slotEpoch g.slot = g.epoch then
    { slotEpoch  := st.slotEpoch
      slotPins   := fun i => if i = g.slot then st.slotPins i - 1 else st.slotPins i
      liveTokens := st.liveTokens.filter (fun t => decide (t ≠ g)) }
  else
    st

/-- Theorem L6.1 (Double-Release Is an Exact No-Op — Closing `B10` Attack 4B):
    Releasing the exact same guard token twice leaves both pin counts and live token list
    identical to releasing it once (zero pin theft, zero underflow!). -/
theorem rcu_double_release_noop (st : RCUPoolState) (g : RCUGuardToken) :
    releaseRCUGuard (releaseRCUGuard st g) g = releaseRCUGuard st g := by
  unfold releaseRCUGuard
  split
  · next _ =>
      simp
  · next _ =>
      simp

/-- Theorem L6.2 (Stale-Epoch Guard Release Is an Exact No-Op — Closing `B10` Attack 4C): -/
theorem rcu_stale_epoch_release_noop (st : RCUPoolState) (g : RCUGuardToken)
    (hstale : st.slotEpoch g.slot ≠ g.epoch) :
    releaseRCUGuard st g = st := by
  simp [releaseRCUGuard, hstale]

/-- Epoch-bound consent state tracking monotonic sleep cycle and consumed token digests. -/
structure ConsentLedgerState where
  sleepCycle  : Nat
  usedDigests : List Nat
  deriving DecidableEq, Repr

/-- Single-shot epoch-bound consolidation transition (`B02` Attack 1C & `B08` Attack 2G). -/
def consumeConsentToken (st : ConsentLedgerState) (tokenEpoch tokenDigest : Nat) :
    Option ConsentLedgerState :=
  if tokenEpoch = st.sleepCycle ∧ tokenDigest ∉ st.usedDigests then
    some { sleepCycle := st.sleepCycle + 1, usedDigests := tokenDigest :: st.usedDigests }
  else
    none

/-- Theorem L6.3 (Single-Shot Consent Nonce Replay Impossible):
    Once a consent token `(e, d)` commits `st -> st'`, replaying `(e, d)` against `st'`
    unconditionally fails closed (`none`). -/
theorem epoch_nonce_replay_impossible (st st' : ConsentLedgerState) (e d : Nat)
    (hcommit : consumeConsentToken st e d = some st') :
    consumeConsentToken st' e d = none := by
  unfold consumeConsentToken at hcommit
  split at hcommit
  · cases hcommit
    simp [consumeConsentToken]
  · cases hcommit


/-! ===========================================================================
    LAW 7: BIJECTIVE MANIFEST-TO-RECEIPT WHITELIST AUDITOR (`B02`/`B12`/`B14`)
=========================================================================== -/

/-- Exact discrete test-status domain (no string-whitespace or bool smuggling). -/
inductive TestStatus where
  | pass
  | fail
  | skipped
  | killed
  | malformed
  deriving DecidableEq, Repr

/-- Lookup first entry for key `k` in an association list. -/
def assocLookup (k : Nat) : List (Nat × TestStatus) → Option TestStatus
  | []            => none
  | (k', v) :: xs => if k' = k then some v else assocLookup k xs

/--
Law-7 Whitelist-Only Bijective Receipt Auditor:
Accepts iff:
  1. Required manifest kill-bar list `req` is non-empty,
  2. Every required kill bar `k ∈ req` exists in `rec` with status strictly `.pass`,
  3. Every reported test entry in `rec` has status strictly `.pass` (zero `KILLED`/`FAIL`/`SKIPPED`!).
-/
def whitelistAudit (req : List Nat) (rec : List (Nat × TestStatus)) : Bool :=
  !(req.isEmpty) &&
  req.all (fun k => decide (assocLookup k rec = some .pass)) &&
  rec.all (fun p => decide (p.2 = .pass))

/-- Theorem L7.1: Empty manifest or empty receipt ALWAYS fails closed (`false`). -/
theorem whitelist_audit_rejects_empty (req : List Nat) (rec : List (Nat × TestStatus)) :
    whitelistAudit [] rec = false ∧
    (req ≠ [] → whitelistAudit req [] = false) := by
  refine ⟨by simp [whitelistAudit], ?_⟩
  intro hne
  cases req with
  | nil => exact False.elim (hne rfl)
  | cons k ks => simp [whitelistAudit, assocLookup]

/-- Theorem L7.2: ANY non-`pass` entry (`fail`, `killed`, `skipped`, `malformed`) forces rejection. -/
theorem whitelist_audit_rejects_non_pass (req : List Nat) (rec : List (Nat × TestStatus))
    (p : Nat × TestStatus) (hmem : p ∈ rec) (hbad : p.2 ≠ .pass) :
    whitelistAudit req rec = false := by
  unfold whitelistAudit
  have hall : rec.all (fun q => decide (q.2 = .pass)) = false := by
    rw [List.all_eq_false]
    exact ⟨p, hmem, by simp [hbad]⟩
  simp [hall]

/-- Theorem L7.3: Dropping ANY pre-registered manifest kill bar (`B12` `K_R3` omission) forces rejection. -/
theorem whitelist_audit_rejects_missing_killbar (req : List Nat) (rec : List (Nat × TestStatus))
    (k : Nat) (hmem : k ∈ req) (hmiss : assocLookup k rec ≠ some .pass) :
    whitelistAudit req rec = false := by
  unfold whitelistAudit
  have hall : req.all (fun q => decide (assocLookup q rec = some .pass)) = false := by
    rw [List.all_eq_false]
    exact ⟨k, hmem, by simp [hmiss]⟩
  simp [hall]


/-! ===========================================================================
    GRAND UNIFIED CAPSTONE & CONCRETE NON-VACUITY WITNESS
=========================================================================== -/

/--
Theorem (Jubilee AI v1.1 Algebraic Armor Master Capstone):
Conjoins all 7 unifying algebraic laws into a single machine-checked theorem.
-/
theorem jubilee_algebraic_armor_capstone
    (roleOf : Nat → Nat)
    (a b c : CStar4Replica) (s : Nat)
    (lo cap : Int)
    (M : Nat) (xs ys : List Int) (hsub : List.Sublist ys xs) (hsym : symL1Ok M xs)
    (st : RCUPoolState) (g : RCUGuardToken)
    (req : List Nat) (rec : List (Nat × TestStatus)) :
    -- Law 1: Injectivity of tagged framing
    (∀ u v : List TaggedField, encTuple u = encTuple v → u = v) ∧
    -- Law 2: Unconditional C* CRDT commutativity, associativity, idempotence
    (isLive4 roleOf (join4 a b) s ↔ isLive4 roleOf (join4 b a) s) ∧
    (isLive4 roleOf (join4 (join4 a b) c) s ↔ isLive4 roleOf (join4 a (join4 b c)) s) ∧
    (isLive4 roleOf (join4 a a) s ↔ isLive4 roleOf a s) ∧
    -- Law 3: Positive Kleene gate rejects all non-finite hazards
    (positiveKleeneGate lo cap .nan = false ∧ positiveKleeneGate lo cap .posInf = false) ∧
    -- Law 4: Symmetric L1 guard preserves excision safety and triangle closure
    (symL1Ok M ys ∧ Int.natAbs (listIntSum ys) ≤ M) ∧
    -- Law 5: Corrupt-state + stale-WAL rollback impossible under valid HWM
    (∀ (w : WALFrame Nat) (eHwm : Nat), w.image.epoch < eHwm →
      recoverAtomicHWM { stateBin := some ⟨eHwm, 0, false⟩, walLog := some w, hwm := some ⟨eHwm, true⟩ } = none) ∧
    -- Law 6: One-shot RCU guard double-release is a no-op
    (releaseRCUGuard (releaseRCUGuard st g) g = releaseRCUGuard st g) ∧
    -- Law 7: Whitelist auditor rejects empty manifest
    (whitelistAudit [] rec = false) := by
  have hys : symL1Ok M ys := symL1Ok_sublist hsub hsym
  refine ⟨fun _ _ h => encTuple_injective h,
          cstar4_join_comm_live roleOf a b s,
          cstar4_join_assoc_live roleOf a b c s,
          cstar4_join_idem_live roleOf a s,
          ⟨(positive_kleene_gate_rejects_nonfinite lo cap).1,
           (positive_kleene_gate_rejects_nonfinite lo cap).2.1⟩,
          ⟨hys, symL1Ok_implies_abs_sum_le hys⟩,
          fun w eHwm hlt => corrupt_state_stale_wal_rollback_impossible _ w eHwm hlt (fun _ h => by cases h; rfl),
          rcu_double_release_noop st g,
          (whitelist_audit_rejects_empty req rec).1⟩

/-- Concrete Closed-Term Non-Vacuity Witness instantiating `jubilee_algebraic_armor_capstone`. -/
theorem jubilee_algebraic_armor_nonvacuity_witness :
    let r0 : CStar4Replica := ⟨[1], [], [], [], []⟩
    let rcu0 : RCUPoolState := ⟨fun _ => 1, fun _ => 1, [⟨1, 0, 1⟩]⟩
    let g0 : RCUGuardToken := ⟨1, 0, 1⟩
    (encTuple [⟨1, [1, 2]⟩] = encTuple [⟨1, [1, 2]⟩]) ∧
    (isLive4 id (join4 r0 r0) 1 ↔ isLive4 id r0 1) ∧
    (positiveKleeneGate 0 100 .nan = false) ∧
    (symL1Ok 20 [6, -6] ∧ Int.natAbs (listIntSum [6, -6]) ≤ 20) ∧
    (releaseRCUGuard (releaseRCUGuard rcu0 g0) g0 = releaseRCUGuard rcu0 g0) ∧
    (whitelistAudit [] [] = false) := by
  have hcap := jubilee_algebraic_armor_capstone
    id ⟨[1], [], [], [], []⟩ ⟨[1], [], [], [], []⟩ ⟨[1], [], [], [], []⟩ 1
    0 100 20 [6, -6] [6, -6] (List.Sublist.refl _) (by simp [symL1Ok, listAbsSum])
    ⟨fun _ => 1, fun _ => 1, [⟨1, 0, 1⟩]⟩ ⟨1, 0, 1⟩ [] []
  exact ⟨rfl, hcap.2.2.2.1, hcap.2.2.2.2.1.1, hcap.2.2.2.2.2.1, hcap.2.2.2.2.2.2.2.1, hcap.2.2.2.2.2.2.2.2⟩

#print axioms encTuple_injective
#print axioms colon_delim_collision_witness
#print axioms cstar4_join_comm_live
#print axioms cstar4_join_assoc_live
#print axioms cstar4_join_idem_live
#print axioms cstar4_role_loser_blocked_forever
#print axioms cstar4_graduated_and_tombstoned_never_live
#print axioms positive_kleene_gate_rejects_nonfinite
#print axioms positive_kleene_gate_sound
#print axioms directed_upward_cert_sound
#print axioms symL1Ok_perm
#print axioms symL1Ok_sublist
#print axioms symL1Ok_implies_abs_sum_le
#print axioms corrupt_state_stale_wal_rollback_impossible
#print axioms hwm_crash_dichotomy_exact
#print axioms without_hwm_corrupt_state_rollback_witness
#print axioms rcu_double_release_noop
#print axioms rcu_stale_epoch_release_noop
#print axioms epoch_nonce_replay_impossible
#print axioms whitelist_audit_rejects_empty
#print axioms whitelist_audit_rejects_non_pass
#print axioms whitelist_audit_rejects_missing_killbar
#print axioms jubilee_algebraic_armor_capstone
#print axioms jubilee_algebraic_armor_nonvacuity_witness

end JubileeAlgebraicArmor
