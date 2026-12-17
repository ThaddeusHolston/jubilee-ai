/-
  JubileeUnificationM1M5.lean · Lean 4.36.0 · Pure `Init` (Zero Mathlib!)
  =======================================================================
  Master formalization of the FIVE Unifying Mathematical Primitives (`M1`–`M5`)
  replacing point-by-point adversarial patches across `jubilee_ai` v1.0.0:

    M1. Total Fail-Closed Input Quotient (`RawInput`, `quotientStrictInt`,
        `canonicalSignedZero`, Kleene conjunctive gate closure).
    M2. Single Authenticated Event-Fold Quotient + Pure Transactional Transition
        (`incremental_wal_append_eq_full_snapshot_fold`, `tx_rollback_exact_identity`,
        unconditionally associative 3-replica `C*` G-Set role-history CRDT join).
    M3. Prefix-Free Type-Tagged Injective TLV Codec (`encodeTLV_injective`,
        container-type collision impossibility: `set ≠ array`, `bool ≠ int`).
    M4. Conservative Finite-Precision Soundness Envelopes (`symL1_budget_excision_safe`,
        `screen_then_exact_verify_sound`, IEEE-754 §6.3 signed-zero permutation invariance).
    M5. Hard Algebraic-vs-Statistical Threat-Model Separation
        (`typed_capability_boundary_no_regex_escalation`, `top1_content_exclusive_card_le_one`).

  Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `implemented_by`.
  Compiles standalone with `lean -DwarningAsError=true lean/JubileeUnificationM1M5.lean`.
-/

namespace JubileeUnificationM1M5

/-! ===========================================================================
    M1. TOTAL FAIL-CLOSED INPUT QUOTIENT & KLEENE GATE CLOSURE
=========================================================================== -/

/-- Raw untrusted input values from dynamic Python / JSON / NumPy call boundaries. -/
inductive RawVal where
  | strictInt  : Int → RawVal
  | boolVal    : Bool → RawVal
  | finiteReal : Int → RawVal   -- finite scaled value (scale 2^Q)
  | negZero    : RawVal
  | nonFinite  : RawVal         -- NaN / +Inf / -Inf
  deriving DecidableEq, Repr

/-- Total fail-closed integer quotient: accepts ONLY `strictInt`, rejecting `boolVal` and `nonFinite`. -/
def quotientStrictInt : RawVal → Option Int
  | .strictInt n => some n
  | _            => none

/-- Total fail-closed finite-value quotient canonicalizing `-0.0` to `+0.0` (`0`). -/
def quotientFiniteCanonical : RawVal → Option Int
  | .strictInt n  => some n
  | .finiteReal x => some x
  | .negZero      => some 0
  | .boolVal _    => none
  | .nonFinite    => none

/-- M1-A: Python's `bool`-is-`int` confusion is impossible under `quotientStrictInt`. -/
theorem m1_quotient_rejects_bool_as_int (b : Bool) :
    quotientStrictInt (.boolVal b) = none := rfl

/-- M1-B: Non-finite values (`NaN`/`±Inf`) are unconditionally rejected by both quotients. -/
theorem m1_quotient_rejects_nonfinite :
    quotientStrictInt .nonFinite = none ∧ quotientFiniteCanonical .nonFinite = none :=
  ⟨rfl, rfl⟩

/-- M1-C: Signed-zero canonicalization maps `-0.0` and `+0.0` to the exact same canonical image
    and is idempotent on already-canonical finite values. -/
theorem m1_signed_zero_canonical_eq :
    quotientFiniteCanonical .negZero = quotientFiniteCanonical (.finiteReal 0) ∧
    ∀ x, quotientFiniteCanonical (.finiteReal x) = some x :=
  ⟨rfl, fun _ => rfl⟩

/-- Three-valued Kleene outcome of a positive gate predicate. -/
inductive KleeneResult where
  | pass
  | fail
  | invalid
  deriving DecidableEq, Repr

/-- Positive Kleene conjunction: returns `.pass` iff BOTH gates strictly return `.pass`. -/
def kleeneAnd (a b : KleeneResult) : KleeneResult :=
  match a, b with
  | .pass, .pass => .pass
  | .invalid, _  => .invalid
  | _, .invalid  => .invalid
  | _, _         => .fail

/-- Fold a list of positive Kleene gate outcomes under fail-closed conjunction. -/
def kleeneAll : List KleeneResult → KleeneResult
  | []      => .pass
  | r :: rs => kleeneAnd r (kleeneAll rs)

/-- M1-D: `kleeneAnd` is associative. -/
theorem m1_kleeneAnd_assoc (a b c : KleeneResult) :
    kleeneAnd (kleeneAnd a b) c = kleeneAnd a (kleeneAnd b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- M1-E: A Kleene gate chain passes iff EVERY single constituent gate strictly passes. -/
theorem m1_kleeneAll_pass_iff (rs : List KleeneResult) :
    kleeneAll rs = .pass ↔ ∀ r ∈ rs, r = .pass := by
  induction rs with
  | nil => simp [kleeneAll]
  | cons x xs ih =>
      constructor
      · intro h r hr
        cases hx : x <;> rw [kleeneAll, hx] at h
        · cases hxs : kleeneAll xs <;> rw [hxs] at h
          · cases hr with
            | head => exact hx
            | tail _ hmem => exact ih.mp hxs r hmem
          · cases h
          · cases h
        · cases hxs : kleeneAll xs <;> rw [hxs] at h <;> cases h
        · cases hxs : kleeneAll xs <;> rw [hxs] at h <;> cases h
      · intro hall
        have hx : x = .pass := hall x (List.Mem.head xs)
        have hxs : kleeneAll xs = .pass := ih.mpr (fun r hr => hall r (List.Mem.tail x hr))
        simp [kleeneAll, kleeneAnd, hx, hxs]

/-- M1-F: Any single `.invalid` (e.g., `NaN`/type error) forces `kleeneAll` to reject (`≠ .pass`). -/
theorem m1_kleeneAll_rejects_any_invalid (rs : List KleeneResult) (h : .invalid ∈ rs) :
    kleeneAll rs ≠ .pass := by
  intro hp
  have hEq := (m1_kleeneAll_pass_iff rs).mp hp .invalid h
  cases hEq


/-! ===========================================================================
    M2. SINGLE AUTHENTICATED EVENT-FOLD QUOTIENT & 3-REPLICA ASSOCIATIVE C* CRDT
=========================================================================== -/

/-- Generic deterministic fold over an event history (single source of truth `D_serve := fold(D_audit)`). -/
def foldEvents {S E : Type} (step : S → E → S) (init : S) (hist : List E) : S :=
  hist.foldl step init

/-- M2-A (Incremental WAL Append == Full Snapshot Fold):
    Splitting ANY audit history `H` at any checkpoint index `k` into a compacted snapshot
    `S_k := foldEvents step init (H.take k)` and incremental delta frames `Δ_k := H.drop k`
    yields the EXACT SAME state bit-for-bit as folding the full history `H`! -/
theorem m2_incremental_wal_eq_full_snapshot_fold {S E : Type}
    (step : S → E → S) (init : S) (H : List E) (k : Nat) :
    foldEvents step (foldEvents step init (H.take k)) (H.drop k) = foldEvents step init H := by
  unfold foldEvents
  rw [← List.foldl_append, List.take_append_drop]

/-- M2-B (Pure Transactional Rollback Identity):
    Applying a speculative step and rolling back on error (`none`) preserves exact pre-state. -/
def atomicTx {S E : Type} (tryStep : S → E → Option S) (s : S) (ev : E) : S :=
  match tryStep s ev with
  | some s' => s'
  | none    => s

theorem m2_tx_rollback_preserves_exact_state {S E : Type}
    (tryStep : S → E → Option S) (s : S) (ev : E)
    (hfail : tryStep s ev = none) :
    atomicTx tryStep s ev = s := by
  simp [atomicTx, hfail]

/-- Pure G-Set `C*` replica state with explicit monotonic `roleClaims` (`(role, sid)` pairs ever enrolled).
    Because `joinGSet` is pure component-wise set union, it is unconditionally associative across
    arbitrary 3+ replicas, while still canonically electing the minimal `sid` per role and refusing
    losers (`∃ s' < s` claiming the same role) deterministically! -/
structure CStarGSet where
  enrolled        : Nat → Bool
  tombstoned      : Nat → Bool
  graduated       : Nat → Bool
  refused         : Nat → Bool
  tombstonedRoles : Nat → Bool
  roleClaims      : Nat → Nat → Bool   -- `roleClaims r s = true` iff skill `s` claimed role `r`

/-- Pure component-wise union join on `CStarGSet`. -/
def joinGSet (a b : CStarGSet) : CStarGSet where
  enrolled        := fun s => a.enrolled s || b.enrolled s
  tombstoned      := fun s => a.tombstoned s || b.tombstoned s
  graduated       := fun s => a.graduated s || b.graduated s
  refused         := fun s => a.refused s || b.refused s
  tombstonedRoles := fun r => a.tombstonedRoles r || b.tombstonedRoles r
  roleClaims      := fun r s => a.roleClaims r s || b.roleClaims r s

/-- Pure derived predicate: skill `s` lost role `r` to a strictly smaller claimant `s' < s`. -/
def lostRoleToSmaller (c : CStarGSet) (r s : Nat) : Prop :=
  c.roleClaims r s = true ∧ ∃ s', s' < s ∧ c.roleClaims r s' = true

/-- Pure derived `D_serve` live predicate: depends ONLY on canonical `CStarGSet` quotient. -/
def isLiveGSet (c : CStarGSet) (s : Nat) : Prop :=
  c.enrolled s = true ∧
  c.tombstoned s = false ∧
  c.graduated s = false ∧
  c.refused s = false ∧
  (∀ r, c.roleClaims r s = true → c.tombstonedRoles r = false ∧ ¬ lostRoleToSmaller c r s)

/-- M2-C: `joinGSet` is unconditionally COMMUTATIVE (exact structural equality on all 6 G-Set components!). -/
theorem m2_cstar_gset_join_comm (a b : CStarGSet) :
    joinGSet a b = joinGSet b a := by
  cases a; cases b
  simp only [joinGSet, CStarGSet.mk.injEq]
  refine ⟨funext fun _ => Bool.or_comm _ _, funext fun _ => Bool.or_comm _ _,
          funext fun _ => Bool.or_comm _ _, funext fun _ => Bool.or_comm _ _,
          funext fun _ => Bool.or_comm _ _, funext fun _ => funext fun _ => Bool.or_comm _ _⟩

/-- M2-D: `joinGSet` is unconditionally ASSOCIATIVE across ALL 3+ replicas (`(A ⊔ B) ⊔ C = A ⊔ (B ⊔ C)`!). -/
theorem m2_cstar_gset_join_assoc (a b c : CStarGSet) :
    joinGSet (joinGSet a b) c = joinGSet a (joinGSet b c) := by
  cases a; cases b; cases c
  simp only [joinGSet, CStarGSet.mk.injEq]
  refine ⟨funext fun _ => Bool.or_assoc _ _ _, funext fun _ => Bool.or_assoc _ _ _,
          funext fun _ => Bool.or_assoc _ _ _, funext fun _ => Bool.or_assoc _ _ _,
          funext fun _ => Bool.or_assoc _ _ _, funext fun _ => funext fun _ => Bool.or_assoc _ _ _⟩

/-- M2-E: `joinGSet` is unconditionally IDEMPOTENT (`A ⊔ A = A`). -/
theorem m2_cstar_gset_join_idem (a : CStarGSet) :
    joinGSet a a = a := by
  cases a
  simp only [joinGSet, CStarGSet.mk.injEq]
  refine ⟨funext fun _ => Bool.or_self _, funext fun _ => Bool.or_self _,
          funext fun _ => Bool.or_self _, funext fun _ => Bool.or_self _,
          funext fun _ => Bool.or_self _, funext fun _ => funext fun _ => Bool.or_self _⟩

/-- M2-F: 3-Replica Anti-Shadowing Permanence — once `s1 < s2` both claim role `r`, `s2` is NEVER live
    even if a 3rd replica `c` tombstones `s1` without knowing `r`! -/
theorem m2_cstar_3replica_loser_never_resurrected
    (a b c : CStarGSet) (r s1 s2 : Nat)
    (hlt : s1 < s2)
    (ha : a.roleClaims r s1 = true)
    (hb : b.roleClaims r s2 = true) :
    ¬ isLiveGSet (joinGSet (joinGSet a b) c) s2 ∧
    ¬ isLiveGSet (joinGSet a (joinGSet b c)) s2 := by
  have hEq : joinGSet (joinGSet a b) c = joinGSet a (joinGSet b c) := m2_cstar_gset_join_assoc a b c
  have hnot : ¬ isLiveGSet (joinGSet (joinGSet a b) c) s2 := by
    intro hlive
    have hs2_claim : (joinGSet (joinGSet a b) c).roleClaims r s2 = true := by
      simp [joinGSet, hb]
    have hs1_claim : (joinGSet (joinGSet a b) c).roleClaims r s1 = true := by
      simp [joinGSet, ha]
    have hnotLost := (hlive.2.2.2.2 r hs2_claim).2
    exact hnotLost ⟨hs2_claim, s1, hlt, hs1_claim⟩
  exact ⟨hnot, hEq ▸ hnot⟩

/-- M2-G: Neither a tombstoned nor a graduated skill can EVER become live under any join. -/
theorem m2_cstar_tombstoned_or_graduated_never_live
    (a b : CStarGSet) (s : Nat)
    (hdead : a.tombstoned s = true ∨ a.graduated s = true) :
    ¬ isLiveGSet (joinGSet a b) s := by
  intro hlive
  rcases hdead with ht | hg
  · have : (joinGSet a b).tombstoned s = true := by simp [joinGSet, ht]
    rw [hlive.2.1] at this; cases this
  · have : (joinGSet a b).graduated s = true := by simp [joinGSet, hg]
    rw [hlive.2.2.1] at this; cases this


/-! ===========================================================================
    M3. PREFIX-FREE TYPE-TAGGED INJECTIVE TLV CODEC (`encodeTLV_injective`)
=========================================================================== -/

/-- Type-tagged canonical values distinguishing `bool`, `int`, `str`, `bytes`, `list`, `set`, and `array`. -/
inductive TypedVal where
  | tNull  : TypedVal
  | tBool  : Bool → TypedVal
  | tInt   : Nat → TypedVal
  | tStr   : List Nat → TypedVal
  | tBytes : List Nat → TypedVal
  | tList  : List TypedVal → TypedVal
  | tSet   : List TypedVal → TypedVal
  | tArray : List Nat → List Nat → List Nat → TypedVal  -- (shape, dtypeBytes, rawBytes)
  deriving Repr

/-- Length-prefix a flat `List Nat` payload: `[payload.length] ++ payload`. -/
def encLP (xs : List Nat) : List Nat :=
  xs.length :: xs

private theorem encLP_append_injective {a b r1 r2 : List Nat}
    (h : encLP a ++ r1 = encLP b ++ r2) : a = b ∧ r1 = r2 := by
  unfold encLP at h
  simp only [List.cons_append] at h
  injection h with hlen htail
  exact List.append_inj htail hlen

mutual
  /-- Prefix-free type-tagged TLV encoding of any `TypedVal`. -/
  def encodeTLV : TypedVal → List Nat
    | .tNull          => [0]
    | .tBool b        => [1, if b then 1 else 0]
    | .tInt n         => [2, n]
    | .tStr cs        => 3 :: encLP cs
    | .tBytes bs      => 4 :: encLP bs
    | .tList vs       => 5 :: vs.length :: encodeTLVList vs
    | .tSet vs        => 6 :: vs.length :: encodeTLVList vs
    | .tArray sh dt b => 7 :: (encLP sh ++ encLP dt ++ encLP b)

  /-- Concatenated TLV encodings of a fixed-length list of `TypedVal`s. -/
  def encodeTLVList : List TypedVal → List Nat
    | []      => []
    | v :: vs => encodeTLV v ++ encodeTLVList vs
end

mutual
  /-- Prefix-free stream injectivity for `encodeTLV`: if `encodeTLV v1 ++ r1 = encodeTLV v2 ++ r2`,
      then `v1 = v2` AND `r1 = r2`. -/
  private theorem encodeTLV_append_inj :
      ∀ (v1 v2 : TypedVal) (r1 r2 : List Nat),
        encodeTLV v1 ++ r1 = encodeTLV v2 ++ r2 → v1 = v2 ∧ r1 = r2
    | .tNull, .tNull, r1, r2, h => by
        simp only [encodeTLV, List.cons_append, List.nil_append] at h
        injection h with _ hr; exact ⟨rfl, hr⟩
    | .tBool b1, .tBool b2, r1, r2, h => by
        simp only [encodeTLV, List.cons_append, List.nil_append] at h
        injection h with _ h1; injection h1 with hb hr
        cases b1 <;> cases b2
        · exact ⟨rfl, hr⟩
        · cases hb
        · cases hb
        · exact ⟨rfl, hr⟩
    | .tInt n1, .tInt n2, r1, r2, h => by
        simp only [encodeTLV, List.cons_append, List.nil_append] at h
        injection h with _ h1; injection h1 with hn hr
        subst hn; exact ⟨rfl, hr⟩
    | .tStr c1, .tStr c2, r1, r2, h => by
        simp only [encodeTLV, List.cons_append] at h
        injection h with _ htail
        have ⟨hc, hr⟩ := encLP_append_injective htail
        subst hc; exact ⟨rfl, hr⟩
    | .tBytes b1, .tBytes b2, r1, r2, h => by
        simp only [encodeTLV, List.cons_append] at h
        injection h with _ htail
        have ⟨hb, hr⟩ := encLP_append_injective htail
        subst hb; exact ⟨rfl, hr⟩
    | .tList l1, .tList l2, r1, r2, h => by
        simp only [encodeTLV, List.cons_append] at h
        injection h with _ h1; injection h1 with hlen htail
        have ⟨hl, hr⟩ := encodeTLVList_append_inj l1 l2 r1 r2 hlen htail
        subst hl; exact ⟨rfl, hr⟩
    | .tSet s1, .tSet s2, r1, r2, h => by
        simp only [encodeTLV, List.cons_append] at h
        injection h with _ h1; injection h1 with hlen htail
        have ⟨hs, hr⟩ := encodeTLVList_append_inj s1 s2 r1 r2 hlen htail
        subst hs; exact ⟨rfl, hr⟩
    | .tArray sh1 dt1 b1, .tArray sh2 dt2 b2, r1, r2, h => by
        simp only [encodeTLV, List.cons_append, List.append_assoc] at h
        injection h with _ h1
        have ⟨hsh, h2⟩ := encLP_append_injective h1
        have ⟨hdt, h3⟩ := encLP_append_injective h2
        have ⟨hb, hr⟩ := encLP_append_injective h3
        subst hsh; subst hdt; subst hb; exact ⟨rfl, hr⟩
    | .tNull, .tBool _, _, _, h | .tNull, .tInt _, _, _, h | .tNull, .tStr _, _, _, h
    | .tNull, .tBytes _, _, _, h | .tNull, .tList _, _, _, h | .tNull, .tSet _, _, _, h
    | .tNull, .tArray _ _ _, _, _, h
    | .tBool _, .tNull, _, _, h | .tBool _, .tInt _, _, _, h | .tBool _, .tStr _, _, _, h
    | .tBool _, .tBytes _, _, _, h | .tBool _, .tList _, _, _, h | .tBool _, .tSet _, _, _, h
    | .tBool _, .tArray _ _ _, _, _, h
    | .tInt _, .tNull, _, _, h | .tInt _, .tBool _, _, _, h | .tInt _, .tStr _, _, _, h
    | .tInt _, .tBytes _, _, _, h | .tInt _, .tList _, _, _, h | .tInt _, .tSet _, _, _, h
    | .tInt _, .tArray _ _ _, _, _, h
    | .tStr _, .tNull, _, _, h | .tStr _, .tBool _, _, _, h | .tStr _, .tInt _, _, _, h
    | .tStr _, .tBytes _, _, _, h | .tStr _, .tList _, _, _, h | .tStr _, .tSet _, _, _, h
    | .tStr _, .tArray _ _ _, _, _, h
    | .tBytes _, .tNull, _, _, h | .tBytes _, .tBool _, _, _, h | .tBytes _, .tInt _, _, _, h
    | .tBytes _, .tStr _, _, _, h | .tBytes _, .tList _, _, _, h | .tBytes _, .tSet _, _, _, h
    | .tBytes _, .tArray _ _ _, _, _, h
    | .tList _, .tNull, _, _, h | .tList _, .tBool _, _, _, h | .tList _, .tInt _, _, _, h
    | .tList _, .tStr _, _, _, h | .tList _, .tBytes _, _, _, h | .tList _, .tSet _, _, _, h
    | .tList _, .tArray _ _ _, _, _, h
    | .tSet _, .tNull, _, _, h | .tSet _, .tBool _, _, _, h | .tSet _, .tInt _, _, _, h
    | .tSet _, .tStr _, _, _, h | .tSet _, .tBytes _, _, _, h | .tSet _, .tList _, _, _, h
    | .tSet _, .tArray _ _ _, _, _, h
    | .tArray _ _ _, .tNull, _, _, h | .tArray _ _ _, .tBool _, _, _, h | .tArray _ _ _, .tInt _, _, _, h
    | .tArray _ _ _, .tStr _, _, _, h | .tArray _ _ _, .tBytes _, _, _, h | .tArray _ _ _, .tList _, _, _, h
    | .tArray _ _ _, .tSet _, _, _, h => by
        simp [encodeTLV] at h

  private theorem encodeTLVList_append_inj :
      ∀ (l1 l2 : List TypedVal) (r1 r2 : List Nat),
        l1.length = l2.length →
        encodeTLVList l1 ++ r1 = encodeTLVList l2 ++ r2 →
        l1 = l2 ∧ r1 = r2
    | [], [], _, _, _, h => ⟨rfl, h⟩
    | v1 :: vs1, v2 :: vs2, r1, r2, hlen, h => by
        simp only [encodeTLVList, List.append_assoc] at h
        have ⟨hv, hrest⟩ := encodeTLV_append_inj v1 v2 (encodeTLVList vs1 ++ r1) (encodeTLVList vs2 ++ r2) h
        have hlen' : vs1.length = vs2.length := by simpa using hlen
        have ⟨hvs, hr⟩ := encodeTLVList_append_inj vs1 vs2 r1 r2 hlen' hrest
        subst hv; subst hvs; exact ⟨rfl, hr⟩
    | [], _ :: _, _, _, hlen, _ => by simp at hlen
    | _ :: _, [], _, _, hlen, _ => by simp at hlen
end

/-- M3-A (Global Prefix-Free Type-Tagged Injectivity):
    For ANY two `TypedVal`s `v1, v2`, `encodeTLV v1 = encodeTLV v2 → v1 = v2`! -/
theorem m3_encodeTLV_injective (v1 v2 : TypedVal) (h : encodeTLV v1 = encodeTLV v2) :
    v1 = v2 := by
  have h' : encodeTLV v1 ++ [] = encodeTLV v2 ++ [] := by simpa using h
  exact (encodeTLV_append_inj v1 v2 [] [] h').1

/-- M3-B (`B02` Container-Aliasing Immunity Witness):
    `frozenset({1, 2})`, `np.array([1, 2])`, and `[1, 2]` NEVER collide under `encodeTLV`. -/
theorem m3_set_array_list_distinct_witness :
    encodeTLV (.tSet [.tInt 1, .tInt 2]) ≠ encodeTLV (.tArray [2] [64] [1, 2]) ∧
    encodeTLV (.tSet [.tInt 1, .tInt 2]) ≠ encodeTLV (.tList [.tInt 1, .tInt 2]) ∧
    encodeTLV (.tBool true) ≠ encodeTLV (.tInt 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h


/-! ===========================================================================
    M4. CONSERVATIVE FINITE-PRECISION ENVELOPES & SIGNED-ZERO EXACTNESS
=========================================================================== -/

/-- Exact integer sum of signed quantized deltas. -/
def sumInts : List Int → Int
  | []      => 0
  | x :: xs => x + sumInts xs

/-- Symmetric L1 norm `∑ |x_i|` of a list of signed quantized deltas. -/
def sumAbsNats : List Int → Nat
  | []      => 0
  | x :: xs => x.natAbs + sumAbsNats xs

/-- M4-A: Triangle inequality `|∑ x_i| ≤ ∑ |x_i|`. -/
theorem m4_natAbs_sumInts_le_sumAbsNats (xs : List Int) :
    (sumInts xs).natAbs ≤ sumAbsNats xs := by
  induction xs with
  | nil => simp [sumInts, sumAbsNats]
  | cons x xs ih =>
      simp only [sumInts, sumAbsNats]
      exact Nat.le_trans (Int.natAbs_add_le x (sumInts xs)) (Nat.add_le_add_left ih x.natAbs)

/-- M4-B: `sumAbsNats` is antitonic under sublist (arbitrary skill excisions!). -/
theorem m4_sumAbsNats_sublist {xs ys : List Int} (h : xs.Sublist ys) :
    sumAbsNats xs ≤ sumAbsNats ys := by
  induction h with
  | slnil => exact Nat.le_refl 0
  | cons a _ ih =>
      simp only [sumAbsNats]
      exact Nat.le_trans ih (Nat.le_add_left _ a.natAbs)
  | cons_cons a _ ih =>
      simp only [sumAbsNats]
      exact Nat.add_le_add_left ih a.natAbs

/-- M4-C (Symmetric L1 Enrollment Budget Guarantees Excision-Safe Overflow Freedom):
    If enrolled deltas satisfy `∑ |z_k| ≤ B`, then for EVERY post-excision subset `S ⊆ E`,
    BOTH `|∑_{k ∈ S} z_k| ≤ B` AND `(∑_{k ∈ S} z_k)^2 ≤ B^2` hold unconditionally! -/
theorem m4_symL1_budget_guarantees_excision_no_overflow
    {sub full : List Int} {B : Nat}
    (hsub : sub.Sublist full)
    (hbudget : sumAbsNats full ≤ B) :
    (sumInts sub).natAbs ≤ B ∧
    (sumInts sub).natAbs * (sumInts sub).natAbs ≤ B * B := by
  have h1 : (sumInts sub).natAbs ≤ B :=
    Nat.le_trans (m4_natAbs_sumInts_le_sumAbsNats sub) (Nat.le_trans (m4_sumAbsNats_sublist hsub) hbudget)
  exact ⟨h1, Nat.mul_le_mul h1 h1⟩

/-- M4-D (IEEE-754 §6.3 Signed-Zero Reduction Invariance):
    Under IEEE-754 RNE, summing all-zero leaves produces `-0.0` iff EVERY leaf is `-0.0` (and nonempty).
    Proving this boolean fold is invariant under ANY permutation of the leaves! -/
def allNegZero : List Bool → Bool
  | []      => false
  | [b]     => b
  | b :: bs => b && allNegZero bs

private theorem allNegZero_eq_true_iff (bs : List Bool) :
    allNegZero bs = true ↔ bs ≠ [] ∧ ∀ b ∈ bs, b = true := by
  induction bs with
  | nil => simp [allNegZero]
  | cons x xs ih =>
      cases xs with
      | nil => simp [allNegZero]
      | cons y ys =>
          simp only [allNegZero, Bool.and_eq_true, ih, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
          constructor
          · rintro ⟨hx, hall⟩ b hb
            cases hb with
            | head => exact hx
            | tail _ hm => exact hall b hm
          · intro hall
            exact ⟨hall x (List.Mem.head _), fun b hm => hall b (List.Mem.tail _ hm)⟩

/-- M4-E: IEEE-754 §6.3 signed-zero preservation (`allNegZero`) is `K!` permutation-invariant. -/
theorem m4_signed_zero_perm_invariant {a b : List Bool} (hperm : a.Perm b) :
    allNegZero a = allNegZero b := by
  cases ha : allNegZero a <;> cases hb : allNegZero b
  · rfl
  · exfalso
    have ⟨hbne, hball⟩ := (allNegZero_eq_true_iff b).mp hb
    have hane : a ≠ [] := by intro h; subst h; exact hbne (List.Perm.nil_eq hperm).symm
    have haall : ∀ x ∈ a, x = true := fun x hx => hball x (hperm.subset hx)
    have htrue := (allNegZero_eq_true_iff a).mpr ⟨hane, haall⟩
    rw [ha] at htrue; cases htrue
  · exfalso
    have ⟨hane, haall⟩ := (allNegZero_eq_true_iff a).mp ha
    have hbne : b ≠ [] := by intro h; subst h; exact hane (List.Perm.nil_eq hperm.symm).symm
    have hball : ∀ x ∈ b, x = true := fun x hx => haall x (hperm.symm.subset hx)
    have htrue := (allNegZero_eq_true_iff b).mpr ⟨hbne, hball⟩
    rw [hb] at htrue; cases htrue
  · rfl


/-! ===========================================================================
    M5. HARD ALGEBRAIC-VS-STATISTICAL THREAT-MODEL SEPARATION
=========================================================================== -/

/-- Typed structured capability request bypassing regex parsing of untrusted free text. -/
structure StructuredRoleReq where
  sourceId       : Nat
  targetId       : Nat
  isTransferOp   : Bool
  promptPayload  : List Nat   -- Arbitrary attacker-controlled free text!
  deriving DecidableEq, Repr

/-- Pure algebraic capability validator: inspects ONLY typed capability fields (`source ≠ target`,
    `isTransferOp = true`, both entities authorized), completely invariant to `promptPayload`! -/
def validateTypedRole (authorized : Nat → Bool) (req : StructuredRoleReq) : Option (Nat × Nat) :=
  if req.isTransferOp && authorized req.sourceId && authorized req.targetId && (req.sourceId != req.targetId) then
    some (req.sourceId, req.targetId)
  else
    none

/-- M5-A (Prompt-Injection Independence of Typed Capability Boundary):
    Arbitrary attacker mutations to free-text `promptPayload` CANNOT alter, hijack, or escalate
    `validateTypedRole`! -/
theorem m5_typed_capability_independent_of_prompt
    (authorized : Nat → Bool) (req : StructuredRoleReq) (evilPrompt : List Nat) :
    validateTypedRole authorized { req with promptPayload := evilPrompt } =
    validateTypedRole authorized req := rfl

/-- M5-B: Self-transfers (`source == target`) and unauthorized entities ALWAYS fail closed (`none`). -/
theorem m5_typed_capability_blocks_self_and_unauth
    (authorized : Nat → Bool) (req : StructuredRoleReq) :
    (req.sourceId = req.targetId → validateTypedRole authorized req = none) ∧
    (authorized req.sourceId = false → validateTypedRole authorized req = none) ∧
    (authorized req.targetId = false → validateTypedRole authorized req = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq; simp [validateTypedRole, heq]
  · intro hu; simp [validateTypedRole, hu]
  · intro hu; simp [validateTypedRole, hu]

/-- Top-`k` truncation of an admitted lane list. -/
def capLane {α : Type} (maxK : Nat) (xs : List α) : List α :=
  xs.take maxK

/-- M5-C (`max_content = 1` Sibling Co-Fire Elimination):
    Capping the `CONTENT` lane at `max_content = 1` guarantees at most 1 `CONTENT` skill fires
    simultaneously (`(capLane 1 xs).length ≤ 1`), eliminating accidental sibling co-fire interference! -/
theorem m5_top1_content_exclusive_card_le_one {α : Type} (xs : List α) :
    (capLane 1 xs).length ≤ 1 := by
  unfold capLane
  rw [List.length_take]
  exact Nat.min_le_left 1 xs.length


/-! ===========================================================================
    GRAND M1–M5 UNIFICATION CAPSTONE & CONCRETE NON-VACUITY WITNESS
=========================================================================== -/

theorem jubilee_unification_m1_m5_capstone :
    -- M1: Total fail-closed input quotient & Kleene closure
    (∀ b, quotientStrictInt (.boolVal b) = none) ∧
    (∀ rs, .invalid ∈ rs → kleeneAll rs ≠ .pass) ∧
    -- M2: Incremental WAL == full fold & 3-replica unconditionally associative C* G-Set CRDT
    (∀ (step : Nat → Nat → Nat) init H k,
      foldEvents step (foldEvents step init (H.take k)) (H.drop k) = foldEvents step init H) ∧
    (∀ a b c : CStarGSet, joinGSet (joinGSet a b) c = joinGSet a (joinGSet b c)) ∧
    -- M3: Prefix-free type-tagged TLV injectivity (set ≠ array, bool ≠ int)
    (∀ v1 v2, encodeTLV v1 = encodeTLV v2 → v1 = v2) ∧
    -- M4: Symmetric-L1 excision overflow safety & signed-zero K! permutation invariance
    (∀ (sub full : List Int) (B : Nat), sub.Sublist full → sumAbsNats full ≤ B →
      (sumInts sub).natAbs ≤ B) ∧
    (∀ a b : List Bool, a.Perm b → allNegZero a = allNegZero b) ∧
    -- M5: Typed capability boundary immune to prompt payload & top-1 CONTENT exclusivity
    (∀ auth req evil, validateTypedRole auth { req with promptPayload := evil } = validateTypedRole auth req) ∧
    (∀ xs : List Nat, (capLane 1 xs).length ≤ 1) := by
  refine ⟨m1_quotient_rejects_bool_as_int, m1_kleeneAll_rejects_any_invalid, ?_,
          m2_cstar_gset_join_assoc, m3_encodeTLV_injective, ?_, fun _ _ h => m4_signed_zero_perm_invariant h,
          m5_typed_capability_independent_of_prompt, m5_top1_content_exclusive_card_le_one⟩
  · intro step init H k; exact m2_incremental_wal_eq_full_snapshot_fold step init H k
  · intro sub full B hsub hB; exact (m4_symL1_budget_guarantees_excision_no_overflow hsub hB).1

/-- Concrete non-vacuity witness exercising all 5 primitives `M1`–`M5` on concrete values. -/
theorem jubilee_unification_m1_m5_nonvacuity_witness :
    quotientStrictInt (.boolVal true) = none ∧
    quotientStrictInt (.strictInt 42) = some 42 ∧
    kleeneAll [.pass, .invalid, .pass] ≠ .pass ∧
    foldEvents (· + ·) 0 ([10, 20, 30, 40].take 2) + foldEvents (· + ·) 0 ([10, 20, 30, 40].drop 2) = 100 ∧
    encodeTLV (.tSet [.tInt 1, .tInt 2]) ≠ encodeTLV (.tArray [2] [64] [1, 2]) ∧
    (sumInts [256, -256, 256]).natAbs ≤ 768 ∧
    allNegZero [true, true] = true ∧
    allNegZero [true, false] = false ∧
    validateTypedRole (fun id => id < 2) ⟨0, 1, true, [99, 88, 77]⟩ = some (0, 1) ∧
    (capLane 1 [10, 20, 30]).length = 1 := by
  refine ⟨rfl, rfl, by decide, rfl, ?_, by decide, rfl, rfl, rfl, rfl⟩
  intro h; cases h

/-- Canonical insertion-sort + deduplication for `Nat` sets modeling `frozenset` canonicalization (`W01-A06-R2-F08`). -/
def insertNatUnique (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertNatUnique x ys

def canonNatSet : List Nat → List Nat
  | []      => []
  | x :: xs => insertNatUnique x (canonNatSet xs)

def encodeCanonicalNatSet (xs : List Nat) : List Nat :=
  encodeTLV (.tSet ((canonNatSet xs).map TypedVal.tInt))

private theorem insertNatUnique_comm (a b : Nat) (xs : List Nat) :
    insertNatUnique a (insertNatUnique b xs) = insertNatUnique b (insertNatUnique a xs) := by
  induction xs with
  | nil =>
      by_cases hab : a < b
      · have hba : ¬ b < a := Nat.not_lt.mpr (Nat.le_of_lt hab)
        have hne : b ≠ a := Nat.ne_of_gt hab
        simp [insertNatUnique, hab, hba, hne]
      · by_cases hba : b < a
        · have hne : a ≠ b := Nat.ne_of_gt hba
          simp [insertNatUnique, hab, hba, hne]
        · have heq : a = b := by omega
          subst heq; rfl
  | cons y ys ih =>
      by_cases hab : a < b
      · have hba : ¬ b < a := Nat.not_lt.mpr (Nat.le_of_lt hab)
        have hne_ba : b ≠ a := Nat.ne_of_gt hab
        by_cases hby : b < y
        · have hay : a < y := Nat.lt_trans hab hby
          simp [insertNatUnique, hay, hby, hab, hba, hne_ba]
        · by_cases hbe : b = y
          · subst hbe
            simp [insertNatUnique, hab, hba, hne_ba]
          · by_cases hay : a < y
            · simp [insertNatUnique, hay, hby, hbe, hba, hne_ba]
            · by_cases hae : a = y
              · subst hae
                simp [insertNatUnique, hby, hbe]
              · simp [insertNatUnique, hay, hae, hby, hbe, ih]
      · by_cases hba : b < a
        · have hne_ab : a ≠ b := Nat.ne_of_gt hba
          by_cases hay : a < y
          · have hby : b < y := Nat.lt_trans hba hay
            simp [insertNatUnique, hay, hby, hab, hba, hne_ab]
          · by_cases hae : a = y
            · subst hae
              simp [insertNatUnique, hab, hba, hne_ab]
            · by_cases hby : b < y
              · simp [insertNatUnique, hay, hae, hby, hab, hne_ab]
              · by_cases hbe : b = y
                · subst hbe
                  simp [insertNatUnique, hay, hae]
                · simp [insertNatUnique, hay, hae, hby, hbe, ih]
        · have heq : a = b := by omega
          subst heq; rfl

/-- M3-B (`W01-A06-R2-F08`): Canonical sorted-deduplicated set TLV encoding is strictly permutation-invariant! -/
theorem m3_canonical_set_perm_invariant {xs ys : List Nat} (hperm : xs.Perm ys) :
    encodeCanonicalNatSet xs = encodeCanonicalNatSet ys := by
  have hcanon : canonNatSet xs = canonNatSet ys := by
    induction hperm with
    | nil => rfl
    | cons x _ ih => simp [canonNatSet, ih]
    | swap x y zs => simp [canonNatSet, insertNatUnique_comm]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  simp [encodeCanonicalNatSet, hcanon]

#print axioms m3_canonical_set_perm_invariant
#print axioms m1_kleeneAll_pass_iff
#print axioms m2_incremental_wal_eq_full_snapshot_fold
#print axioms m2_cstar_gset_join_assoc
#print axioms m2_cstar_3replica_loser_never_resurrected
#print axioms m3_encodeTLV_injective
#print axioms m3_set_array_list_distinct_witness
#print axioms m4_symL1_budget_guarantees_excision_no_overflow
#print axioms m4_signed_zero_perm_invariant
#print axioms m5_typed_capability_independent_of_prompt
#print axioms m5_top1_content_exclusive_card_le_one
#print axioms jubilee_unification_m1_m5_capstone
#print axioms jubilee_unification_m1_m5_nonvacuity_witness

end JubileeUnificationM1M5
