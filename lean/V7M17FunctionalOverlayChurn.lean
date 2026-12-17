/-!
# V7-M17 — Wall 3: Functional Overlay Under Edit Churn
## Replace semantics, sticky `C*` anti-resurrection, serial-history order invariance

Pure `Init` Lean 4.36.0 (no Mathlib, no Std import), `0 sorry`, `0` custom axioms,
`0 native_decide`, `0 implemented_by`, `0 unsafe`, `0 partial`.
Compiles under `-DwarningAsError=true`.

Model. A knowledge-edit overlay is driven by a *history* of operations:
* `enroll f` — enroll a typed fact `f = (uid, subj, rel, obj)`;
* `revoke u` — revoke stamp `u` and record it in the sticky journal `C*`;
* `replace u f` — the macro `[revoke u, enroll f]` (excise old stamp, enroll a fresh one).

An `enroll` is refused when its stamp is already retired (`u ∈ C*`) or already live.
A `revoke` is accepted even before the stamp is ever enrolled (pre-emptive tombstone).
This makes the overlay a two-phase set: the live set is *exactly*
`{f | enroll f ∈ H} \ {f | revoke f.uid ∈ H}` (`live_iff`, both inclusions), so it is a
function of the history's *multiset* of operations, not of its serialisation.

Results:
* §2  `live_iff` / `cstar_iff` — exact (Upper == Lower) membership law for any history with
      injective stamps;
* §3  `serial_history_perm_invariant` — under the explicit `HistFunctional` hypothesis, every
      serialisation (all `k!` orders) of a churn history gives the same live set, the same
      `C*` journal and the same multi-hop answer;
* §4  `functional_overlay_sticky_cstar` — once a stamp is revoked, no continuation of the
      history (even one that re-enrolls that stamp with any content, with or without stamp
      injectivity) can resurrect it, and no lookup ever resolves to it;
      `replace_semantics`, `hot_eq_cold_live_literal`, `hot_eq_cold_interleaved`;
* §5  canonical precedence (max-stamp wins) as the only alternative remedy:
      `canonical_precedence_history_invariant` needs no `Functional` hypothesis;
* §6  witnesses and countermodels: `nonfunctional_order_drift_countermodel` (Functional is
      necessary for plain resolution), `nonsticky_order_drift_countermodel` (`C*` is
      necessary), `uid_reuse_order_drift_countermodel` (stamp injectivity is necessary).

Scope: key-level overlay only; derived-answer caches and cascades are out of scope.
-/

namespace JubileeV7.M17

/-! ## §1  Facts, operations, the sticky-journal state machine -/

/-- A typed knowledge-edit fact: enrollment stamp, PreconditionCone anchor `subj`,
ScopeTag `rel`, PostconditionDelta `obj`. -/
structure Fact where
  uid : Nat
  subj : Nat
  rel : Nat
  obj : Nat
deriving DecidableEq, Repr

/-- One churn operation. -/
inductive Op where
  | enroll (f : Fact)
  | revoke (u : Nat)
deriving DecidableEq, Repr

/-- Overlay state: live facts and the sticky retired-stamp journal `C*`. -/
structure St where
  live : List Fact
  cstar : List Nat
deriving DecidableEq, Repr

def St.empty : St := ⟨[], []⟩

/-- An enrollment is refused if its stamp is retired or already live. -/
def blocked (st : St) (f : Fact) : Bool :=
  st.cstar.contains f.uid || st.live.any (fun g => g.uid == f.uid)

/-- One step of the churn state machine. -/
def step (st : St) : Op → St
  | .enroll f => if blocked st f then st else { st with live := f :: st.live }
  | .revoke u => { live := st.live.filter (fun g => g.uid != u), cstar := u :: st.cstar }

/-- Run a serial history left to right. -/
def runFrom : St → List Op → St
  | st, [] => st
  | st, op :: ops => runFrom (step st op) ops

/-- Replay a whole history from the empty overlay. -/
def replay (H : List Op) : St := runFrom St.empty H

/-- Replace semantics: excise the old stamp, then enroll a fresh one. -/
def replaceOps (u : Nat) (f : Fact) : List Op := [.revoke u, .enroll f]

/-- Every enrolled stamp names exactly one fact content. -/
def UidInjective (H : List Op) : Prop :=
  ∀ a b, Op.enroll a ∈ H → Op.enroll b ∈ H → a.uid = b.uid → a = b

/-- The explicit Functional hypothesis at the history level: two facts that are enrolled and
never revoked agree on every typed key they share. Replaced facts are exempt. -/
def HistFunctional (H : List Op) : Prop :=
  ∀ a b, Op.enroll a ∈ H → Op.enroll b ∈ H → Op.revoke a.uid ∉ H → Op.revoke b.uid ∉ H →
    a.subj = b.subj → a.rel = b.rel → a.obj = b.obj

/-- Functional overlay list: one live postcondition per typed key. -/
def Functional (L : List Fact) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a.subj = b.subj → a.rel = b.rel → a.obj = b.obj

theorem runFrom_append (st : St) (A B : List Op) :
    runFrom st (A ++ B) = runFrom (runFrom st A) B := by
  induction A generalizing st with
  | nil => rfl
  | cons op ops ih => exact ih (step st op)

theorem blocked_iff (st : St) (f : Fact) :
    blocked st f = true ↔ (f.uid ∈ st.cstar ∨ ∃ g ∈ st.live, g.uid = f.uid) := by
  simp [blocked, List.any_eq_true]

/-! ## §2  Exact membership law (Upper == Lower) -/

/-- The invariant linking a state to the prefix of the history that produced it. -/
def Inv (P : List Op) (st : St) : Prop :=
  (∀ x, x ∈ st.live ↔ (Op.enroll x ∈ P ∧ Op.revoke x.uid ∉ P)) ∧
  (∀ u, u ∈ st.cstar ↔ Op.revoke u ∈ P)

theorem inv_empty : Inv [] St.empty := by
  refine ⟨fun x => ?_, fun u => ?_⟩ <;> simp [St.empty]

theorem inv_step (P : List Op) (st : St) (op : Op) (hI : Inv P st)
    (hinj : UidInjective (P ++ [op])) : Inv (P ++ [op]) (step st op) := by
  obtain ⟨hL, hC⟩ := hI
  cases op with
  | enroll f =>
    have hrev : ∀ u, Op.revoke u ∈ P ++ [Op.enroll f] ↔ Op.revoke u ∈ P := by
      intro u; simp
    have henr : ∀ x, Op.enroll x ∈ P ++ [Op.enroll f] ↔ (Op.enroll x ∈ P ∨ x = f) := by
      intro x; simp
    by_cases hb : blocked st f = true
    · have hs : step st (Op.enroll f) = st := by simp [step, hb]
      rw [hs]
      refine ⟨fun x => ?_, fun u => by rw [hrev, hC]⟩
      rw [henr, hrev, hL]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact ⟨h1, h2⟩
        · subst h1
          rcases (blocked_iff st x).mp hb with hc | ⟨g, hg, hgu⟩
          · exact absurd ((hC _).mp hc) h2
          · have hgP := ((hL g).mp hg).1
            have hgx : g = x := hinj g x (List.mem_append_left _ hgP)
              (List.mem_append_right _ (List.mem_singleton_self _)) hgu
            exact (hL x).mp (hgx ▸ hg)
    · have hs : step st (Op.enroll f) = { st with live := f :: st.live } := by
        simp [step, hb]
      rw [hs]
      refine ⟨fun x => ?_, fun u => by rw [hrev, hC]⟩
      show x ∈ f :: st.live ↔ _
      rw [List.mem_cons, henr, hrev, hL]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · subst h
          refine ⟨Or.inr rfl, fun hr => hb ?_⟩
          exact (blocked_iff st x).mpr (Or.inl ((hC _).mpr hr))
        · exact ⟨Or.inl h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl h1
  | revoke u =>
    refine ⟨fun x => ?_, fun v => ?_⟩
    · show x ∈ st.live.filter (fun g => g.uid != u) ↔ _
      rw [List.mem_filter, hL]
      simp only [List.mem_append, List.mem_singleton, Op.revoke.injEq, bne_iff_ne, ne_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨Or.inl h1, fun h => ?_⟩
        rcases h with h | h
        · exact h2 h
        · exact h3 h
      · rintro ⟨h1 | h1, h2⟩
        · exact ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩
        · cases h1
    · show v ∈ u :: st.cstar ↔ _
      rw [List.mem_cons, hC]
      simp only [List.mem_append, List.mem_singleton, Op.revoke.injEq]
      exact Or.comm

theorem inv_runFrom : ∀ (ops P : List Op) (st : St), Inv P st → UidInjective (P ++ ops) →
    Inv (P ++ ops) (runFrom st ops)
  | [], P, st, hI, _ => by simpa [runFrom] using hI
  | op :: ops, P, st, hI, hinj => by
    have hinj1 : UidInjective (P ++ [op]) := fun a b ha hb hab =>
      hinj a b (by simp at ha ⊢; rcases ha with h | h <;> simp [h])
        (by simp at hb ⊢; rcases hb with h | h <;> simp [h]) hab
    have h1 := inv_step P st op hI hinj1
    have h2 := inv_runFrom ops (P ++ [op]) (step st op) h1 (by simpa using hinj)
    simpa [runFrom] using h2

theorem inv_replay (H : List Op) (hinj : UidInjective H) : Inv H (replay H) := by
  have := inv_runFrom H [] St.empty inv_empty (by simpa using hinj)
  simpa [replay] using this

/-- **THEOREM M17-1 (Exact live-set law, Upper == Lower).** For every churn history with
injective stamps, a fact is live **iff** it was enrolled and its stamp was never revoked.
Both inclusions hold: no live fact is unjustified, no justified fact is missing. -/
theorem live_iff (H : List Op) (hinj : UidInjective H) (x : Fact) :
    x ∈ (replay H).live ↔ (Op.enroll x ∈ H ∧ Op.revoke x.uid ∉ H) :=
  (inv_replay H hinj).1 x

/-- **THEOREM M17-2 (Exact journal law).** A stamp is in `C*` iff the history revokes it. -/
theorem cstar_iff (H : List Op) (hinj : UidInjective H) (u : Nat) :
    u ∈ (replay H).cstar ↔ Op.revoke u ∈ H :=
  (inv_replay H hinj).2 u

theorem uidInjective_perm {H1 H2 : List Op} (hp : H1.Perm H2) (h : UidInjective H1) :
    UidInjective H2 := fun a b ha hb hab =>
  h a b (hp.mem_iff.mpr ha) (hp.mem_iff.mpr hb) hab

theorem histFunctional_perm {H1 H2 : List Op} (hp : H1.Perm H2) (h : HistFunctional H1) :
    HistFunctional H2 := fun a b ha hb hra hrb hs hr =>
  h a b (hp.mem_iff.mpr ha) (hp.mem_iff.mpr hb) (fun x => hra (hp.mem_iff.mp x))
    (fun x => hrb (hp.mem_iff.mp x)) hs hr

/-- The live overlay of a functional history is a functional overlay list. -/
theorem live_functional (H : List Op) (hinj : UidInjective H) (hf : HistFunctional H) :
    Functional (replay H).live := by
  intro a ha b hb hs hr
  obtain ⟨ha1, ha2⟩ := (live_iff H hinj a).mp ha
  obtain ⟨hb1, hb2⟩ := (live_iff H hinj b).mp hb
  exact hf a b ha1 hb1 ha2 hb2 hs hr

/-- Live stamps are unique: two live facts with one stamp are the same fact. -/
theorem live_uid_unique (H : List Op) (hinj : UidInjective H) :
    ∀ a ∈ (replay H).live, ∀ b ∈ (replay H).live, a.uid = b.uid → a = b := by
  intro a ha b hb hab
  exact hinj a b ((live_iff H hinj a).mp ha).1 ((live_iff H hinj b).mp hb).1 hab

/-! ## §3  Query-time resolution and serial-history order invariance -/

abbrev Base := Nat → Nat → Option Nat

def keyMatch (s r : Nat) (k : Fact) : Bool := k.subj == s && k.rel == r

theorem keyMatch_iff (s r : Nat) (k : Fact) :
    keyMatch s r k = true ↔ k.subj = s ∧ k.rel = r := by
  simp [keyMatch]

/-- Overlay-then-frozen-base resolution of one typed key. -/
def lookup (base : Base) (L : List Fact) (s r : Nat) : Option Nat :=
  match L.find? (keyMatch s r) with
  | some k => some k.obj
  | none => base s r

/-- Deterministic multi-hop chase along a relation chain. -/
def chase (hopF : Nat → Nat → Option Nat) : List Nat → Nat → Option Nat
  | [], s => some s
  | r :: rs, s =>
    match hopF r s with
    | some s' => chase hopF rs s'
    | none => none

def answer (base : Base) (L : List Fact) (s : Nat) (rels : List Nat) : Option Nat :=
  chase (fun r s' => lookup base L s' r) rels s

/-- Resolution of a functional overlay depends only on its membership. -/
theorem lookup_congr (base : Base) {L M : List Fact} (hmem : ∀ x, x ∈ L ↔ x ∈ M)
    (hf : Functional L) (s r : Nat) : lookup base L s r = lookup base M s r := by
  unfold lookup
  cases hL : L.find? (keyMatch s r) with
  | none =>
    cases hM : M.find? (keyMatch s r) with
    | none => rfl
    | some c =>
      exfalso
      exact List.find?_eq_none.mp hL c ((hmem c).mpr (List.mem_of_find?_eq_some hM))
        (List.find?_some hM)
  | some b =>
    cases hM : M.find? (keyMatch s r) with
    | none =>
      exfalso
      exact List.find?_eq_none.mp hM b ((hmem b).mp (List.mem_of_find?_eq_some hL))
        (List.find?_some hL)
    | some c =>
      have hbm : b ∈ L := List.mem_of_find?_eq_some hL
      have hbp := (keyMatch_iff s r b).mp (List.find?_some hL)
      have hcm : c ∈ L := (hmem c).mpr (List.mem_of_find?_eq_some hM)
      have hcp := (keyMatch_iff s r c).mp (List.find?_some hM)
      have hobj : b.obj = c.obj :=
        hf b hbm c hcm (by rw [hbp.1, hcp.1]) (by rw [hbp.2, hcp.2])
      show some b.obj = some c.obj
      rw [hobj]

theorem answer_congr (base : Base) {L M : List Fact} (hmem : ∀ x, x ∈ L ↔ x ∈ M)
    (hf : Functional L) (s : Nat) (rels : List Nat) :
    answer base L s rels = answer base M s rels := by
  have h : (fun r s' => lookup base L s' r) = (fun r s' => lookup base M s' r) := by
    funext r s'
    exact lookup_congr base hmem hf s' r
  unfold answer
  rw [h]

/-- A live fact of a functional overlay is exactly what its own key resolves to. -/
theorem lookup_of_mem (base : Base) {L : List Fact} (hf : Functional L) {x : Fact}
    (hx : x ∈ L) : lookup base L x.subj x.rel = some x.obj := by
  unfold lookup
  cases h : L.find? (keyMatch x.subj x.rel) with
  | none =>
    exact absurd ((keyMatch_iff x.subj x.rel x).mpr ⟨rfl, rfl⟩)
      (by simpa using List.find?_eq_none.mp h x hx)
  | some k =>
    have hk := (keyMatch_iff x.subj x.rel k).mp (List.find?_some h)
    have hkm := List.mem_of_find?_eq_some h
    show some k.obj = some x.obj
    rw [hf k hkm x hx hk.1 hk.2]

/-- **THEOREM M17-3 (`serial_history_perm_invariant`).** Under the explicit Functional
hypothesis and injective stamps, any two serialisations of the same multiset of churn
operations (enrollments, revocations, replacements — all `k!` orders) yield the identical
live set, the identical sticky journal `C*`, and the identical answer to every multi-hop
query against every frozen base. -/
theorem serial_history_perm_invariant (base : Base) {H1 H2 : List Op} (hp : H1.Perm H2)
    (hinj : UidInjective H1) (hf : HistFunctional H1) :
    (∀ x, x ∈ (replay H1).live ↔ x ∈ (replay H2).live) ∧
    (∀ u, u ∈ (replay H1).cstar ↔ u ∈ (replay H2).cstar) ∧
    (∀ s rels, answer base (replay H1).live s rels = answer base (replay H2).live s rels) := by
  have hinj2 := uidInjective_perm hp hinj
  have hmem : ∀ x, x ∈ (replay H1).live ↔ x ∈ (replay H2).live := by
    intro x
    rw [live_iff H1 hinj, live_iff H2 hinj2, hp.mem_iff, hp.mem_iff]
  refine ⟨hmem, fun u => ?_, fun s rels => ?_⟩
  · rw [cstar_iff H1 hinj, cstar_iff H2 hinj2, hp.mem_iff]
  · exact answer_congr base hmem (live_functional H1 hinj hf) s rels

/-! ## §4  Sticky `C*`, replace semantics, `Hot == Cold` -/

/-- Stamp `u` is retired in `st` and no live fact carries it. -/
def Retired (u : Nat) (st : St) : Prop := u ∈ st.cstar ∧ ∀ x ∈ st.live, x.uid ≠ u

theorem retired_step (u : Nat) (st : St) (op : Op) (h : Retired u st) :
    Retired u (step st op) := by
  obtain ⟨hc, hl⟩ := h
  cases op with
  | enroll f =>
    by_cases hb : blocked st f = true
    · have hs : step st (Op.enroll f) = st := by simp [step, hb]
      rw [hs]; exact ⟨hc, hl⟩
    · have hs : step st (Op.enroll f) = { st with live := f :: st.live } := by
        simp [step, hb]
      rw [hs]
      refine ⟨hc, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with h | h
      · subst h
        intro hxu
        exact hb ((blocked_iff st x).mpr (Or.inl (hxu ▸ hc)))
      · exact hl x h
  | revoke v =>
    refine ⟨List.mem_cons_of_mem v hc, fun x hx => ?_⟩
    exact hl x (List.mem_filter.mp hx).1

theorem retired_runFrom (u : Nat) : ∀ (ops : List Op) (st : St), Retired u st →
    Retired u (runFrom st ops)
  | [], _, h => h
  | op :: ops, st, h => retired_runFrom u ops (step st op) (retired_step u st op h)

theorem retired_after_revoke (u : Nat) (st : St) : Retired u (step st (Op.revoke u)) := by
  refine ⟨List.mem_cons_self .., fun x hx => ?_⟩
  have := (List.mem_filter.mp hx).2
  simpa using this

/-- **THEOREM M17-4 (`functional_overlay_sticky_cstar`, anti-resurrection).** Once a history
revokes stamp `u`, then for **every** continuation `T` — including continuations that
re-enroll a fact under stamp `u` with arbitrary content, and with no stamp-injectivity or
Functional assumption at all — the stamp stays in `C*`, no live fact carries it, and no
typed-key resolution of the overlay ever returns a fact stamped `u`. -/
theorem functional_overlay_sticky_cstar (H T : List Op) (u : Nat) (hrev : Op.revoke u ∈ H) :
    u ∈ (replay (H ++ T)).cstar ∧
    (∀ x ∈ (replay (H ++ T)).live, x.uid ≠ u) ∧
    (∀ s r k, (replay (H ++ T)).live.find? (keyMatch s r) = some k → k.uid ≠ u) := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hrev
  have hR : Retired u (replay (H ++ T)) := by
    unfold replay
    rw [hAB, List.append_assoc, runFrom_append, List.cons_append]
    exact retired_runFrom u (B ++ T) _ (retired_after_revoke u _)
  exact ⟨hR.1, hR.2, fun s r k hk => hR.2 k (List.mem_of_find?_eq_some hk)⟩

/-- **THEOREM M17-5 (Replace semantics).** Appending `replace u f` (revoke `u`, enroll fresh
`f`) to a functional history makes `f`'s key resolve to `f.obj`, removes every fact stamped
`u` from the overlay, and retires `u` in `C*`. -/
theorem replace_semantics (base : Base) (H : List Op) (u : Nat) (f : Fact)
    (hfresh : f.uid ≠ u) (hnr : Op.revoke f.uid ∉ H)
    (hinj : UidInjective (H ++ replaceOps u f)) (hf : HistFunctional (H ++ replaceOps u f)) :
    lookup base (replay (H ++ replaceOps u f)).live f.subj f.rel = some f.obj ∧
    (∀ x ∈ (replay (H ++ replaceOps u f)).live, x.uid ≠ u) ∧
    u ∈ (replay (H ++ replaceOps u f)).cstar := by
  have hlive : f ∈ (replay (H ++ replaceOps u f)).live := by
    rw [live_iff _ hinj]
    refine ⟨by simp [replaceOps], fun h => ?_⟩
    simp [replaceOps] at h
    rcases h with h | h
    · exact hnr h
    · exact hfresh h
  refine ⟨lookup_of_mem base (live_functional _ hinj hf) hlive, ?_, ?_⟩
  · intro x hx
    rw [live_iff _ hinj] at hx
    intro hxu
    exact hx.2 (by simp [replaceOps, hxu])
  · rw [cstar_iff _ hinj]; simp [replaceOps]

/-- **THEOREM M17-6 (`Hot == Cold`, overlay bytes).** Enrolling a fresh fact and then revoking
its stamp leaves the live overlay *literally the same list* as never enrolling it; only the
sticky journal grows by the tombstone. Every overlay digest coincides (`DelSHA = 0`). -/
theorem hot_eq_cold_live_literal (H : List Op) (e : Fact)
    (hfresh : ∀ x ∈ (replay H).live, x.uid ≠ e.uid) :
    (replay (H ++ [Op.enroll e, Op.revoke e.uid])).live = (replay H).live ∧
    (replay (H ++ [Op.enroll e, Op.revoke e.uid])).cstar = e.uid :: (replay H).cstar := by
  unfold replay at hfresh ⊢
  rw [runFrom_append]
  generalize hst : runFrom St.empty H = st
  rw [hst] at hfresh
  have hflt : st.live.filter (fun g => g.uid != e.uid) = st.live := by
    apply List.filter_eq_self.mpr
    intro k hk
    exact bne_iff_ne.mpr (hfresh k hk)
  by_cases hb : blocked st e = true
  · simp [runFrom, step, hb, hflt]
  · simp [runFrom, step, hb, hflt]

/-- **THEOREM M17-7 (`Hot == Cold` under interleaved churn).** Enrolling a fresh fact at any
point of a functional history and revoking it at the end gives the same live membership
and the same answer to every multi-hop query as the cold history that never saw it. -/
theorem hot_eq_cold_interleaved (base : Base) (H M : List Op) (e : Fact)
    (hfresh : ∀ op ∈ H ++ M, op ≠ Op.revoke e.uid ∧ ∀ g, op = Op.enroll g → g.uid ≠ e.uid)
    (hinj : UidInjective (H ++ M)) (hf : HistFunctional (H ++ M)) :
    (∀ x, x ∈ (replay (H ++ Op.enroll e :: M ++ [Op.revoke e.uid])).live ↔
      x ∈ (replay (H ++ M)).live) ∧
    (∀ s rels, answer base (replay (H ++ Op.enroll e :: M ++ [Op.revoke e.uid])).live s rels =
      answer base (replay (H ++ M)).live s rels) := by
  have hmemHot : ∀ op, op ∈ H ++ Op.enroll e :: M ++ [Op.revoke e.uid] ↔
      (op ∈ H ++ M ∨ op = Op.enroll e ∨ op = Op.revoke e.uid) := by
    intro op; simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · rintro ((h | h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr h
  have hinjHot : UidInjective (H ++ Op.enroll e :: M ++ [Op.revoke e.uid]) := by
    intro a b ha hb hab
    rcases (hmemHot _).mp ha with ha | ha | ha
    · rcases (hmemHot _).mp hb with hb | hb | hb
      · exact hinj a b ha hb hab
      · cases hb; exact absurd hab ((hfresh _ ha).2 a rfl)
      · cases hb
    · cases ha
      rcases (hmemHot _).mp hb with hb | hb | hb
      · exact absurd hab.symm ((hfresh _ hb).2 b rfl)
      · cases hb; rfl
      · cases hb
    · cases ha
  have hmem : ∀ x, x ∈ (replay (H ++ Op.enroll e :: M ++ [Op.revoke e.uid])).live ↔
      x ∈ (replay (H ++ M)).live := by
    intro x
    rw [live_iff _ hinjHot, live_iff _ hinj, hmemHot, hmemHot]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun h => h2 (Or.inl h)⟩
      rcases h1 with h1 | h1 | h1
      · exact h1
      · cases h1; exact absurd (Or.inr (Or.inr rfl)) h2
      · cases h1
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inl h1, fun h => ?_⟩
      rcases h with h | h | h
      · exact h2 h
      · cases h
      · injection h with h; exact (hfresh _ h1).2 x rfl h
  refine ⟨hmem, fun s rels => ?_⟩
  exact (answer_congr base (fun x => (hmem x).symm) (live_functional _ hinj hf) s rels).symm

/-! ## §5  Canonical precedence: the alternative to Functional uniqueness -/

/-- Canonical precedence: among live facts matching the key, the maximal stamp wins. -/
def pick (s r : Nat) : List Fact → Option Fact
  | [] => none
  | x :: xs =>
    if keyMatch s r x then
      match pick s r xs with
      | none => some x
      | some y => if y.uid ≤ x.uid then some x else some y
    else pick s r xs

def lookupCanon (base : Base) (L : List Fact) (s r : Nat) : Option Nat :=
  match pick s r L with
  | some k => some k.obj
  | none => base s r

def answerCanon (base : Base) (L : List Fact) (s : Nat) (rels : List Nat) : Option Nat :=
  chase (fun r s' => lookupCanon base L s' r) rels s

theorem pick_some (s r : Nat) : ∀ (L : List Fact) (k : Fact), pick s r L = some k →
    k ∈ L ∧ keyMatch s r k = true ∧ ∀ y ∈ L, keyMatch s r y = true → y.uid ≤ k.uid
  | [], _, h => by simp [pick] at h
  | x :: xs, k, h => by
    by_cases hx : keyMatch s r x = true
    · cases hp : pick s r xs with
      | none =>
        have hk : k = x := by simp [pick, hx, hp] at h; exact h.symm
        subst hk
        refine ⟨List.mem_cons_self .., hx, fun y hy hym => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exfalso
          have hnone : ∀ z ∈ xs, keyMatch s r z = false := by
            intro z hz
            cases hz' : keyMatch s r z with
            | false => rfl
            | true =>
              have := pick_ne_none s r xs z hz hz'
              exact absurd hp this
          rw [hnone y hy] at hym; cases hym
      | some y =>
        have ih := pick_some s r xs y hp
        by_cases hle : y.uid ≤ x.uid
        · have hk : k = x := by simp [pick, hx, hp, hle] at h; exact h.symm
          subst hk
          refine ⟨List.mem_cons_self .., hx, fun z hz hzm => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact Nat.le_refl _
          · exact Nat.le_trans (ih.2.2 z hz hzm) hle
        · have hk : k = y := by simp [pick, hx, hp, hle] at h; exact h.symm
          subst hk
          refine ⟨List.mem_cons_of_mem _ ih.1, ih.2.1, fun z hz hzm => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact Nat.le_of_lt (Nat.lt_of_not_le hle)
          · exact ih.2.2 z hz hzm
    · have hx' : keyMatch s r x = false := by simpa using hx
      have h' : pick s r xs = some k := by simpa [pick, hx'] using h
      have ih := pick_some s r xs k h'
      refine ⟨List.mem_cons_of_mem _ ih.1, ih.2.1, fun z hz hzm => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [hx'] at hzm; cases hzm
      · exact ih.2.2 z hz hzm
where
  pick_ne_none (s r : Nat) : ∀ (L : List Fact) (z : Fact), z ∈ L → keyMatch s r z = true →
      pick s r L ≠ none
    | [], _, hz, _ => by cases hz
    | x :: xs, z, hz, hzm => by
      by_cases hx : keyMatch s r x = true
      · cases hp : pick s r xs with
        | none => simp [pick, hx, hp]
        | some y =>
          by_cases hle : y.uid ≤ x.uid <;> simp [pick, hx, hp, hle]
      · have hx' : keyMatch s r x = false := by simpa using hx
        have hzx : z ∈ xs := by
          rcases List.mem_cons.mp hz with rfl | hz
          · rw [hx'] at hzm; cases hzm
          · exact hz
        simpa [pick, hx'] using pick_ne_none s r xs z hzx hzm

theorem pick_none (s r : Nat) (L : List Fact) (h : pick s r L = none) :
    ∀ z ∈ L, keyMatch s r z = false := by
  intro z hz
  cases hz' : keyMatch s r z with
  | false => rfl
  | true => exact absurd h (pick_some.pick_ne_none s r L z hz hz')

/-- Canonical-precedence resolution depends only on membership, for any stamp-unique
overlay: no Functional hypothesis is needed. -/
theorem lookupCanon_congr (base : Base) {L M : List Fact} (hmem : ∀ x, x ∈ L ↔ x ∈ M)
    (huniq : ∀ a ∈ L, ∀ b ∈ L, a.uid = b.uid → a = b) (s r : Nat) :
    lookupCanon base L s r = lookupCanon base M s r := by
  unfold lookupCanon
  cases hL : pick s r L with
  | none =>
    cases hM : pick s r M with
    | none => rfl
    | some c =>
      have hc := pick_some s r M c hM
      exact absurd (pick_none s r L hL c ((hmem c).mpr hc.1)) (by rw [hc.2.1]; decide)
  | some b =>
    cases hM : pick s r M with
    | none =>
      have hb := pick_some s r L b hL
      exact absurd (pick_none s r M hM b ((hmem b).mp hb.1)) (by rw [hb.2.1]; decide)
    | some c =>
      have hb := pick_some s r L b hL
      have hc := pick_some s r M c hM
      have h1 : c.uid ≤ b.uid := hb.2.2 c ((hmem c).mpr hc.1) hc.2.1
      have h2 : b.uid ≤ c.uid := hc.2.2 b ((hmem b).mp hb.1) hb.2.1
      have hbc : b = c := huniq b hb.1 c ((hmem c).mpr hc.1) (Nat.le_antisymm h2 h1)
      rw [hbc]

/-- **THEOREM M17-8 (Canonical precedence is order invariant without Functional).** With
max-stamp precedence, every serialisation of a stamp-injective churn history gives the same
multi-hop answers, even when two live facts share a typed key. -/
theorem canonical_precedence_history_invariant (base : Base) {H1 H2 : List Op}
    (hp : H1.Perm H2) (hinj : UidInjective H1) (s : Nat) (rels : List Nat) :
    answerCanon base (replay H1).live s rels = answerCanon base (replay H2).live s rels := by
  have hinj2 := uidInjective_perm hp hinj
  have hmem : ∀ x, x ∈ (replay H1).live ↔ x ∈ (replay H2).live := by
    intro x
    rw [live_iff H1 hinj, live_iff H2 hinj2, hp.mem_iff, hp.mem_iff]
  have h : (fun r s' => lookupCanon base (replay H1).live s' r) =
      (fun r s' => lookupCanon base (replay H2).live s' r) := by
    funext r s'
    exact lookupCanon_congr base hmem (live_uid_unique H1 hinj) s' r
  unfold answerCanon
  rw [h]

/-! ## §6  Concrete witnesses and countermodels -/

/-- Frozen base KB. Cold chain `1 -10-> 2 -11-> 3 -12-> 4`; branch `5 -11-> 6 -12-> 7`;
tail `8 -12-> 9`. -/
def wBase : Base := fun s r =>
  if s = 1 ∧ r = 10 then some 2 else
  if s = 2 ∧ r = 11 then some 3 else
  if s = 3 ∧ r = 12 then some 4 else
  if s = 5 ∧ r = 11 then some 6 else
  if s = 6 ∧ r = 12 then some 7 else
  if s = 8 ∧ r = 12 then some 9 else none

def q3 : List Nat := [10, 11, 12]

def e1 : Fact := ⟨100, 1, 10, 5⟩
def e2 : Fact := ⟨200, 5, 11, 8⟩
/-- Replacement for `e2` on the same typed key `(5, 11)`. -/
def e3 : Fact := ⟨300, 5, 11, 6⟩

/-- A churn history: enroll `e1`, enroll `e2`, then `replace 200 e3`. -/
def churnA : List Op := [.enroll e1, .enroll e2] ++ replaceOps 200 e3
/-- Serialisation with the revocation *before* `e2` is ever enrolled. -/
def churnB : List Op := [.revoke 200, .enroll e3, .enroll e2, .enroll e1]
/-- A third serialisation. -/
def churnC : List Op := [.enroll e3, .enroll e1, .revoke 200, .enroll e2]

/-- **Witness 1 (3-hop ripple under churn, three serialisations).** Cold answer `4`; with
`e1, e2` live the ripple is `9`; after `replace 200 e3` the ripple is `7` in all three
serialisations, including the one where the revocation precedes `e2`'s enrollment (only
sticky `C*` blocks that late enrollment). -/
theorem witness_churn_serialisations :
    answer wBase (replay []).live 1 q3 = some 4 ∧
    answer wBase (replay [.enroll e1, .enroll e2]).live 1 q3 = some 9 ∧
    answer wBase (replay churnA).live 1 q3 = some 7 ∧
    answer wBase (replay churnB).live 1 q3 = some 7 ∧
    answer wBase (replay churnC).live 1 q3 = some 7 ∧
    200 ∈ (replay churnB).cstar ∧ (replay churnB).live.all (fun g => g.uid != 200) := by
  decide

/-- Stamp injectivity and Functional hold for the churn history (so M17-3 applies). -/
theorem witness_churn_hypotheses :
    UidInjective churnA ∧ HistFunctional churnA ∧ churnA.Perm churnB ∧ churnA.Perm churnC := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb hab
    simp [churnA, replaceOps] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | rfl | (simp [e1, e2, e3] at hab)
  · intro a b ha hb hra hrb hs hr
    simp [churnA, replaceOps] at ha hb hra hrb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | rfl | (simp [e1, e2, e3] at hs hr hra hrb)
  · decide
  · decide

/-- **Witness 2 (`Hot == Cold`, literal overlay bytes and answers).** A fresh edit `e1`
enrolled into the churned overlay and then revoked leaves the live list identical to the
cold list and the 3-hop answer back at `7`; the journal carries the extra tombstone. -/
theorem witness_hot_eq_cold :
    (replay (churnA ++ [.enroll ⟨400, 1, 10, 8⟩, .revoke 400])).live = (replay churnA).live ∧
    answer wBase (replay (churnA ++ [.enroll ⟨400, 1, 10, 8⟩])).live 1 [10, 12] = some 9 ∧
    answer wBase (replay (churnA ++ [.enroll ⟨400, 1, 10, 8⟩, .revoke 400])).live 1 q3 =
      some 7 ∧
    (replay (churnA ++ [.enroll ⟨400, 1, 10, 8⟩, .revoke 400])).cstar = [400, 200] := by
  decide

/-- **Witness 3 (anti-resurrection).** Re-enrolling the retired stamp `200` with fresh content
is refused: the overlay is unchanged and the answer stays `7`. -/
theorem witness_no_resurrection :
    (replay (churnA ++ [.enroll ⟨200, 2, 11, 3⟩, .enroll e2])).live = (replay churnA).live ∧
    answer wBase (replay (churnA ++ [.enroll e2])).live 1 q3 = some 7 := by
  decide

def c1 : Fact := ⟨1, 1, 10, 5⟩
def c2 : Fact := ⟨2, 1, 10, 8⟩

/-- **COUNTERMODEL M17-C1 (`nonfunctional_order_drift_countermodel`).** Two live facts on one
typed key: stamps injective, the two histories are permutations, but `HistFunctional` fails
and plain overlay resolution drifts with enrollment order (`none` vs `7`). Canonical
precedence (max stamp) removes the drift (`9` in both orders). So Functional uniqueness, or
a canonical precedence, is strictly necessary for M17-3. -/
theorem nonfunctional_order_drift_countermodel :
    [Op.enroll c1, Op.enroll c2].Perm [Op.enroll c2, Op.enroll c1] ∧
    UidInjective [Op.enroll c1, Op.enroll c2] ∧
    ¬ HistFunctional [Op.enroll c1, Op.enroll c2] ∧
    answer wBase (replay [.enroll c1, .enroll c2]).live 1 [10, 12] = some 9 ∧
    answer wBase (replay [.enroll c2, .enroll c1]).live 1 q3 = some 7 ∧
    answer wBase (replay [.enroll c1, .enroll c2]).live 1 q3 ≠
      answer wBase (replay [.enroll c2, .enroll c1]).live 1 q3 ∧
    answerCanon wBase (replay [.enroll c1, .enroll c2]).live 1 [10, 12] = some 9 ∧
    answerCanon wBase (replay [.enroll c2, .enroll c1]).live 1 [10, 12] = some 9 := by
  refine ⟨List.Perm.swap _ _ _, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · intro a b ha hb hab
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | rfl | (simp [c1, c2] at hab)
  · intro h
    have := h c1 c2 (by simp) (by simp) (by simp) (by simp) rfl rfl
    simp [c1, c2] at this

/-- Plain overlay without a sticky journal: revoke deletes, enroll checks only live stamps. -/
def plainStep (L : List Fact) : Op → List Fact
  | .enroll f => if L.any (fun g => g.uid == f.uid) then L else f :: L
  | .revoke u => L.filter (fun g => g.uid != u)

def plainReplay (H : List Op) : List Fact := H.foldl plainStep []

/-- **COUNTERMODEL M17-C2 (`nonsticky_order_drift_countermodel`).** Without `C*`, a revocation
and an enrollment of the same stamp do not commute, and a revoked stamp resurrects. The
histories are permutations with injective stamps and a functional live set, so the
sticky journal is strictly necessary for M17-3 and M17-4. -/
theorem nonsticky_order_drift_countermodel :
    [Op.enroll e1, Op.revoke 100].Perm [Op.revoke 100, Op.enroll e1] ∧
    UidInjective [Op.enroll e1, Op.revoke 100] ∧
    HistFunctional [Op.enroll e1, Op.revoke 100] ∧
    plainReplay [.enroll e1, .revoke 100] = [] ∧
    plainReplay [.revoke 100, .enroll e1] = [e1] ∧
    answer wBase (plainReplay [.enroll e1, .revoke 100]) 1 q3 = some 4 ∧
    answer wBase (plainReplay [.revoke 100, .enroll e1]) 1 q3 = some 7 ∧
    plainReplay [.enroll e1, .revoke 100, .enroll e1] = [e1] ∧
    (replay [.enroll e1, .revoke 100]).live = [] ∧
    (replay [.revoke 100, .enroll e1]).live = [] ∧
    (replay [.enroll e1, .revoke 100, .enroll e1]).live = [] := by
  refine ⟨List.Perm.swap _ _ _, ?_, ?_, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  · intro a b ha hb _
    simp at ha hb
    rw [ha, hb]
  · intro a b ha _ hra _ _ _
    simp at ha hra
    subst ha
    exact absurd rfl hra

/-- **COUNTERMODEL M17-C3 (`uid_reuse_order_drift_countermodel`).** Two different facts under
one stamp on *different* keys (so the live set is trivially functional): the second
enrollment is refused, and which one survives depends on order (`7` vs `9`). Stamp
injectivity is strictly necessary for M17-3. -/
theorem uid_reuse_order_drift_countermodel :
    ¬ UidInjective [Op.enroll ⟨1, 1, 10, 5⟩, Op.enroll ⟨1, 2, 11, 8⟩] ∧
    HistFunctional [Op.enroll ⟨1, 1, 10, 5⟩, Op.enroll ⟨1, 2, 11, 8⟩] ∧
    answer wBase (replay [.enroll ⟨1, 1, 10, 5⟩, .enroll ⟨1, 2, 11, 8⟩]).live 1 q3 = some 7 ∧
    answer wBase (replay [.enroll ⟨1, 2, 11, 8⟩, .enroll ⟨1, 1, 10, 5⟩]).live 1 q3 = some 9 := by
  refine ⟨fun h => ?_, ?_, by decide, by decide⟩
  · have := h ⟨1, 1, 10, 5⟩ ⟨1, 2, 11, 8⟩ (by simp) (by simp) rfl
    simp at this
  · intro a b ha hb _ _ hs hr
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hs hr ⊢

end JubileeV7.M17

#print axioms JubileeV7.M17.live_iff
#print axioms JubileeV7.M17.cstar_iff
#print axioms JubileeV7.M17.live_functional
#print axioms JubileeV7.M17.lookup_congr
#print axioms JubileeV7.M17.lookup_of_mem
#print axioms JubileeV7.M17.serial_history_perm_invariant
#print axioms JubileeV7.M17.functional_overlay_sticky_cstar
#print axioms JubileeV7.M17.replace_semantics
#print axioms JubileeV7.M17.hot_eq_cold_live_literal
#print axioms JubileeV7.M17.hot_eq_cold_interleaved
#print axioms JubileeV7.M17.lookupCanon_congr
#print axioms JubileeV7.M17.canonical_precedence_history_invariant
#print axioms JubileeV7.M17.witness_churn_serialisations
#print axioms JubileeV7.M17.witness_churn_hypotheses
#print axioms JubileeV7.M17.witness_hot_eq_cold
#print axioms JubileeV7.M17.witness_no_resurrection
#print axioms JubileeV7.M17.nonfunctional_order_drift_countermodel
#print axioms JubileeV7.M17.nonsticky_order_drift_countermodel
#print axioms JubileeV7.M17.uid_reuse_order_drift_countermodel
