/-!
===============================================================================
V5-M13 — Bitemporal Supersession-Excision Lattice & Per-Key Index Refinement
(`proof.lean`)
===============================================================================
Jubilee AI v5.0 — Operation Complete Horizon — Stage-2 miner V5-M13 (Claude),
Pillar 3. Extends the Stage-1 V5-C03 monotone supersession lattice
(`V5C03.best`, `V5C03.step`) along the four axes assigned in the C03 dossier:

  1. Bitemporal events: valid time `vt` × transaction time `tt`, total order
     `(vt, tt, id, val)`; as-of queries `asOf ops V T k` ("what did the store
     believe at transaction time T about the fact valid at V").
  2. Key-range subject excision `exciseRange lo hi cut`: purge every event of
     keys in `[lo, hi)` recorded before `cut`, sticky against late redelivery,
     while facts recorded at/after `cut` re-enter.
  3. Explicit equal-version conflict surfacing: `conflictB` flags exactly the
     histories where the bitemporal order cannot separate the served head from a
     different payload (same `vt` AND same `tt`); with no flag the id tie-break
     is semantically irrelevant (`no_conflict_canonical`).
  4. An executable per-key predecessor index (`Store`: descending sorted index +
     sticky excision records) with a forward-simulation step refinement
     (`heap_step_refines`) against the specification `best ∘ survivors`, which
     is the serving function that V5-C03 proved its `step` engine computes.

Standalone, core `Init` only (no Mathlib), 0 `sorry`, 0 custom `axiom`,
0 `native_decide`, 0 `implemented_by`, clean under `-DwarningAsError=true`.

Scope (honest): the Lean index is a sorted list. It proves the *specification*
any priority-queue realisation must meet (head = maximum, contents = surviving
same-key events, payload purged). The O(log n) bound belongs to the Python
indexed binary heap in `verify.py`, which is checked against the same
specification there; no complexity bound is proved in Lean.
===============================================================================
-/

set_option autoImplicit false

namespace V5M13

/-! ## 1. Bitemporal events, operations, total order -/

/-- A bitemporal fact event: excision handle `id`, fact slot `key`,
    valid time `vt`, transaction (ingest) time `tt`, payload `val`. -/
structure BEv where
  id  : Nat
  key : Nat
  vt  : Nat
  tt  : Nat
  val : Nat
deriving DecidableEq, Repr

/-- Stream operations: assert, excise an id, or excise a subject key range
    `[lo, hi)` for every event recorded strictly before `cut`. -/
inductive Op where
  | assert (e : BEv)
  | excise (i : Nat)
  | exciseRange (lo hi cut : Nat)
deriving DecidableEq, Repr

/-- Total lexicographic order on `(vt, tt, id, val)`. -/
def leB (a b : BEv) : Bool :=
  decide (a.vt < b.vt ∨ (a.vt = b.vt ∧ a.tt < b.tt) ∨ (a.vt = b.vt ∧ a.tt = b.tt ∧ a.id < b.id) ∨
    (a.vt = b.vt ∧ a.tt = b.tt ∧ a.id = b.id ∧ a.val ≤ b.val))

theorem leB_iff (a b : BEv) : leB a b = true ↔
    (a.vt < b.vt ∨ (a.vt = b.vt ∧ a.tt < b.tt) ∨ (a.vt = b.vt ∧ a.tt = b.tt ∧ a.id < b.id) ∨
      (a.vt = b.vt ∧ a.tt = b.tt ∧ a.id = b.id ∧ a.val ≤ b.val)) := by
  simp [leB]

theorem leB_refl (a : BEv) : leB a a = true := by
  rw [leB_iff]; omega

theorem leB_trans (a b c : BEv) (h1 : leB a b = true) (h2 : leB b c = true) : leB a c = true := by
  rw [leB_iff] at h1 h2 ⊢; omega

theorem leB_total (a b : BEv) (h : leB a b = false) : leB b a = true := by
  have h' : ¬ (leB a b = true) := by simp [h]
  rw [leB_iff] at h'
  rw [leB_iff]; omega

theorem leB_antisymm (a b : BEv) (h1 : leB a b = true) (h2 : leB b a = true) (hk : a.key = b.key) :
    a = b := by
  rw [leB_iff] at h1 h2
  cases a with
  | mk i1 k1 v1 t1 x1 =>
    cases b with
    | mk i2 k2 v2 t2 x2 =>
      simp only at h1 h2 hk
      simp only [BEv.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 2. Specification: the serving projection `best` -/

/-- Supersession step: keep the lexicographically later event. -/
def pick : Option BEv → BEv → Option BEv
  | none, e => some e
  | some m, e => if leB m e then some e else some m

theorem pick_ne_none (a : Option BEv) (e : BEv) : pick a e ≠ none := by
  cases a with
  | none => simp [pick]
  | some m =>
    simp only [pick]
    split <;> simp

/-- Latest version of key `k` in a list of events. -/
def best : List BEv → Nat → Option BEv
  | [], _ => none
  | e :: t, k => if e.key = k then pick (best t k) e else best t k

theorem best_none (l : List BEv) (k : Nat) (h : best l k = none) : ∀ x ∈ l, x.key ≠ k := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons e t ih =>
    intro x hx
    by_cases he : e.key = k
    · simp only [best, he, ↓reduceIte] at h
      exact absurd h (pick_ne_none _ _)
    · simp only [best, he, ↓reduceIte] at h
      rcases List.mem_cons.mp hx with hxe | hx
      · rw [hxe]; exact he
      · exact ih h x hx

/-- The served event is a member of the key and dominates every same-key member. -/
theorem best_spec (l : List BEv) (k : Nat) (m : BEv) (h : best l k = some m) :
    m ∈ l ∧ m.key = k ∧ ∀ x ∈ l, x.key = k → leB x m = true := by
  induction l generalizing m with
  | nil => simp [best] at h
  | cons e t ih =>
    by_cases he : e.key = k
    · simp only [best, he, ↓reduceIte] at h
      cases hb : best t k with
      | none =>
        rw [hb] at h
        simp only [pick, Option.some.injEq] at h
        subst h
        refine ⟨by simp, he, ?_⟩
        intro x hx hxk
        rcases List.mem_cons.mp hx with hxe | hx
        · rw [hxe]; exact leB_refl _
        · exact absurd hxk (best_none t k hb x hx)
      | some a =>
        rw [hb] at h
        obtain ⟨ha, _, hamax⟩ := ih a hb
        cases hae : leB a e with
        | true =>
          simp only [pick, hae, ↓reduceIte, Option.some.injEq] at h
          subst h
          refine ⟨by simp, he, ?_⟩
          intro x hx hxk
          rcases List.mem_cons.mp hx with hxe | hx
          · rw [hxe]; exact leB_refl _
          · exact leB_trans _ _ _ (hamax x hx hxk) hae
        | false =>
          simp only [pick, hae, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          obtain ⟨_, hak, _⟩ := ih a hb
          refine ⟨List.mem_cons_of_mem _ ha, hak, ?_⟩
          intro x hx hxk
          rcases List.mem_cons.mp hx with hxe | hx
          · rw [hxe]; exact leB_total _ _ hae
          · exact hamax x hx hxk
    · simp only [best, he, ↓reduceIte] at h
      obtain ⟨hm, hk, hmax⟩ := ih m h
      refine ⟨List.mem_cons_of_mem _ hm, hk, ?_⟩
      intro x hx hxk
      rcases List.mem_cons.mp hx with hxe | hx
      · rw [hxe] at hxk; exact absurd hxk he
      · exact hmax x hx hxk

theorem best_eq_of_max (l : List BEv) (k : Nat) (m : BEv) (hm : m ∈ l) (hk : m.key = k)
    (hmax : ∀ x ∈ l, x.key = k → leB x m = true) : best l k = some m := by
  cases h : best l k with
  | none => exact absurd hk (best_none l k h m hm)
  | some m' =>
    obtain ⟨hm', hk', hmax'⟩ := best_spec l k m' h
    have e := leB_antisymm m' m (hmax m' hm' hk') (hmax' m hm hk) (by rw [hk', hk])
    rw [e]

/-- The serving projection depends only on the membership predicate. -/
theorem best_congr (l₁ l₂ : List BEv) (k : Nat) (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    best l₁ k = best l₂ k := by
  cases h1 : best l₁ k with
  | none =>
    cases h2 : best l₂ k with
    | none => rfl
    | some m =>
      obtain ⟨hm, hk, _⟩ := best_spec l₂ k m h2
      exact absurd hk (best_none l₁ k h1 m ((h m).mpr hm))
  | some m =>
    obtain ⟨hm, hk, hmax⟩ := best_spec l₁ k m h1
    exact (best_eq_of_max l₂ k m ((h m).mp hm) hk (fun x hx hxk => hmax x ((h x).mpr hx) hxk)).symm

theorem best_none_of (l : List BEv) (k : Nat) (h : ∀ x ∈ l, x.key ≠ k) : best l k = none := by
  cases hb : best l k with
  | none => rfl
  | some m => exact absurd (best_spec l k m hb).2.1 (h m (best_spec l k m hb).1)

/-! ## 3. Excision semantics: id and key-range, both sticky -/

/-- Does operation `o` excise event `e`? -/
def hitB (e : BEv) : Op → Bool
  | .assert _ => false
  | .excise i => decide (e.id = i)
  | .exciseRange lo hi cut => decide (lo ≤ e.key ∧ e.key < hi ∧ e.tt < cut)

/-- `e` is excised by some operation anywhere in the stream (before or after it). -/
def killedB (ops : List Op) (e : BEv) : Bool := ops.any (hitB e)

def asserts : List Op → List BEv
  | [] => []
  | .assert e :: t => e :: asserts t
  | .excise _ :: t => asserts t
  | .exciseRange _ _ _ :: t => asserts t

/-- Surviving (un-excised) events, in arrival order. -/
def survivors (ops : List Op) : List BEv :=
  (asserts ops).filter (fun e => !killedB ops e)

theorem mem_asserts (ops : List Op) (x : BEv) : x ∈ asserts ops ↔ Op.assert x ∈ ops := by
  induction ops with
  | nil => simp [asserts]
  | cons o t ih => cases o <;> simp [asserts, ih]

theorem killedB_false_iff (ops : List Op) (x : BEv) :
    killedB ops x = false ↔ ∀ o ∈ ops, hitB x o = false := by
  unfold killedB
  constructor
  · intro h o ho
    cases hh : hitB x o with
    | false => rfl
    | true => rw [List.any_eq_true.mpr ⟨o, ho, hh⟩] at h; exact absurd h (by decide)
  · intro h
    cases hb : ops.any (hitB x) with
    | false => rfl
    | true =>
      obtain ⟨o, ho, hp⟩ := List.any_eq_true.mp hb
      rw [h o ho] at hp; exact absurd hp (by decide)

theorem mem_survivors (ops : List Op) (x : BEv) :
    x ∈ survivors ops ↔ Op.assert x ∈ ops ∧ killedB ops x = false := by
  simp only [survivors, List.mem_filter, mem_asserts]
  cases killedB ops x <;> simp

/-- Survivor membership, stated purely on the operation set. -/
theorem mem_survivors' (ops : List Op) (x : BEv) :
    x ∈ survivors ops ↔ Op.assert x ∈ ops ∧ ∀ o ∈ ops, hitB x o = false := by
  rw [mem_survivors, killedB_false_iff]

theorem killedB_snoc (ops : List Op) (o : Op) (x : BEv) :
    killedB (ops ++ [o]) x = (killedB ops x || hitB x o) := by
  simp [killedB, List.any_append]

theorem killedB_snoc_assert (ops : List Op) (e x : BEv) :
    killedB (ops ++ [Op.assert e]) x = killedB ops x := by
  rw [killedB_snoc]; cases killedB ops x <;> rfl

theorem mem_surv_snoc_assert (ops : List Op) (e x : BEv) :
    x ∈ survivors (ops ++ [Op.assert e]) ↔ (x ∈ survivors ops ∨ (x = e ∧ killedB ops e = false)) := by
  rw [mem_survivors, mem_survivors, killedB_snoc_assert, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨ha | ha, hn⟩
    · exact Or.inl ⟨ha, hn⟩
    · have hxe : x = e := Op.assert.inj ha
      subst hxe; exact Or.inr ⟨rfl, hn⟩
  · rintro (⟨ha, hn⟩ | ⟨hx, hn⟩)
    · exact ⟨Or.inl ha, hn⟩
    · subst hx; exact ⟨Or.inr rfl, hn⟩

theorem mem_surv_snoc_exc (ops : List Op) (o : Op) (ho : ∀ e, o ≠ Op.assert e) (x : BEv) :
    x ∈ survivors (ops ++ [o]) ↔ (x ∈ survivors ops ∧ hitB x o = false) := by
  rw [mem_survivors, mem_survivors, killedB_snoc, Bool.or_eq_false_iff, List.mem_append,
    List.mem_singleton]
  constructor
  · rintro ⟨ha | ha, hn1, hn2⟩
    · exact ⟨⟨ha, hn1⟩, hn2⟩
    · exact absurd ha.symm (ho x)
  · rintro ⟨⟨ha, hn1⟩, hn2⟩
    exact ⟨Or.inl ha, hn1, hn2⟩

/-- Survivors depend only on the operation set (any order, any duplication). -/
theorem surv_congr (ops₁ ops₂ : List Op) (h : ∀ o, o ∈ ops₁ ↔ o ∈ ops₂) (x : BEv) :
    x ∈ survivors ops₁ ↔ x ∈ survivors ops₂ := by
  rw [mem_survivors', mem_survivors', h]
  constructor
  · rintro ⟨ha, hk⟩; exact ⟨ha, fun o ho => hk o ((h o).mpr ho)⟩
  · rintro ⟨ha, hk⟩; exact ⟨ha, fun o ho => hk o ((h o).mp ho)⟩

/-- Current serving specification. -/
def serve (ops : List Op) (k : Nat) : Option BEv := best (survivors ops) k

/-- Bitemporal window: valid at or before `V`, recorded at or before `T`. -/
def inWin (V T : Nat) (e : BEv) : Bool := decide (e.vt ≤ V ∧ e.tt ≤ T)

/-- Bitemporal as-of specification. -/
def asOf (ops : List Op) (V T k : Nat) : Option BEv := best ((survivors ops).filter (inWin V T)) k

/-! ## 4. Executable per-key predecessor index (`Store`) -/

/-- Descending order relation of the per-key index. -/
def Rd (a b : BEv) : Prop := leB b a = true

/-- Ordered insertion into a descending index. -/
def ins (e : BEv) : List BEv → List BEv
  | [] => [e]
  | a :: t => if leB a e then e :: a :: t else a :: ins e t

theorem mem_ins (e x : BEv) : ∀ l : List BEv, x ∈ ins e l ↔ x = e ∨ x ∈ l
  | [] => by simp [ins]
  | a :: t => by
    by_cases h : leB a e = true
    · simp only [ins, h, ↓reduceIte]
      simp
    · simp only [ins, h, Bool.false_eq_true, ↓reduceIte]
      rw [List.mem_cons, mem_ins e x t, List.mem_cons]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)

theorem ins_sorted (e : BEv) : ∀ l : List BEv, l.Pairwise Rd → (ins e l).Pairwise Rd
  | [], _ => by simp [ins]
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    by_cases h : leB a e = true
    · simp only [ins, h, ↓reduceIte]
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, hl.1, hl.2⟩
      rcases List.mem_cons.mp hb with hb | hb
      · rw [hb]; exact h
      · exact leB_trans _ _ _ (hl.1 b hb) h
    · simp only [ins, h, Bool.false_eq_true, ↓reduceIte]
      have hf : leB a e = false := by
        cases hh : leB a e with
        | false => rfl
        | true => exact absurd hh h
      rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, ins_sorted e t hl.2⟩
      rcases (mem_ins e b t).mp hb with hb | hb
      · rw [hb]; exact leB_total _ _ hf
      · exact hl.1 b hb

theorem pw_filter (p : BEv → Bool) : ∀ l : List BEv, l.Pairwise Rd → (l.filter p).Pairwise Rd
  | [], _ => List.Pairwise.nil
  | a :: t, h => by
    rw [List.pairwise_cons] at h
    cases hp : p a with
    | true =>
      simp only [List.filter, hp]
      rw [List.pairwise_cons]
      exact ⟨fun b hb => h.1 b (List.mem_filter.mp hb).1, pw_filter p t h.2⟩
    | false =>
      simp only [List.filter, hp]
      exact pw_filter p t h.2

/-- Executable store: per-key descending index + sticky excision records (no payloads). -/
structure Store where
  idx  : Nat → List BEv
  tomb : List Op

def Store.empty : Store := ⟨fun _ => [], []⟩

def blockedB (s : Store) (e : BEv) : Bool := s.tomb.any (hitB e)

/-- Assert: blocked by a sticky record → no-op; duplicate → no-op; else ordered insert. -/
def sAssert (s : Store) (e : BEv) : Store :=
  if blockedB s e then s
  else if e ∈ s.idx e.key then s
  else ⟨fun k => if e.key = k then ins e (s.idx k) else s.idx k, s.tomb⟩

/-- Excise (id or range): record sticky, physically purge every matching payload. -/
def sExcise (s : Store) (o : Op) : Store :=
  ⟨fun k => (s.idx k).filter (fun x => !hitB x o), o :: s.tomb⟩

def sStep (s : Store) : Op → Store
  | .assert e => sAssert s e
  | .excise i => sExcise s (.excise i)
  | .exciseRange lo hi cut => sExcise s (.exciseRange lo hi cut)

def run (ops : List Op) : Store := ops.foldl sStep Store.empty

/-- Hot serving: head of the per-key index. -/
def serveH (ops : List Op) (k : Nat) : Option BEv := ((run ops).idx k).head?

/-- Hot as-of: first index entry inside the bitemporal window (predecessor scan). -/
def asOfH (ops : List Op) (V T k : Nat) : Option BEv := (((run ops).idx k).filter (inWin V T)).head?

/-- Simulation invariant linking the store to the specification. -/
abbrev SInv (s : Store) (ops : List Op) : Prop :=
  (∀ e, blockedB s e = killedB ops e) ∧
  (∀ k x, x ∈ s.idx k ↔ x ∈ survivors ops ∧ x.key = k) ∧
  (∀ k, (s.idx k).Pairwise Rd)

theorem sinv_empty : SInv Store.empty [] := by
  refine ⟨fun _ => rfl, fun k x => ?_, fun _ => List.Pairwise.nil⟩
  simp [Store.empty, survivors, asserts]

theorem sinv_assert (s : Store) (ops : List Op) (e : BEv) (hi : SInv s ops) :
    SInv (sAssert s e) (ops ++ [Op.assert e]) := by
  obtain ⟨hb, hm, hs⟩ := hi
  have hk : ∀ x, killedB (ops ++ [Op.assert e]) x = killedB ops x :=
    fun x => killedB_snoc_assert ops e x
  by_cases hbl : blockedB s e = true
  · have heq : sAssert s e = s := by unfold sAssert; rw [ite_eq_left hbl]
    rw [heq]
    have hke : killedB ops e = true := by rw [← hb]; exact hbl
    refine ⟨fun x => by rw [hk]; exact hb x, fun k x => ?_, hs⟩
    rw [hm, mem_surv_snoc_assert]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
    · rintro ⟨h1 | ⟨_, h3⟩, h2⟩
      · exact ⟨h1, h2⟩
      · rw [hke] at h3; exact absurd h3 (by decide)
  · have hbf : blockedB s e = false := by
      cases hh : blockedB s e with
      | false => rfl
      | true => exact absurd hh hbl
    have hke : killedB ops e = false := by rw [← hb]; exact hbf
    by_cases hin : e ∈ s.idx e.key
    · have heq : sAssert s e = s := by unfold sAssert; rw [ite_eq_right hbl, ite_eq_left hin]
      rw [heq]
      have he_surv : e ∈ survivors ops := ((hm _ _).mp hin).1
      refine ⟨fun x => by rw [hk]; exact hb x, fun k x => ?_, hs⟩
      rw [hm, mem_surv_snoc_assert]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
      · rintro ⟨h1 | ⟨h1, _⟩, h2⟩
        · exact ⟨h1, h2⟩
        · rw [h1]; rw [h1] at h2; exact ⟨he_surv, h2⟩
    · have heq : sAssert s e =
          ⟨fun k => if e.key = k then ins e (s.idx k) else s.idx k, s.tomb⟩ := by
        unfold sAssert; rw [ite_eq_right hbl, ite_eq_right hin]
      rw [heq]
      refine ⟨fun x => by rw [hk]; exact hb x, fun k x => ?_, fun k => ?_⟩
      · show x ∈ (if e.key = k then ins e (s.idx k) else s.idx k) ↔ _
        rw [mem_surv_snoc_assert]
        by_cases hek : e.key = k
        · rw [ite_eq_left hek, mem_ins, hm]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact ⟨Or.inr ⟨h, hke⟩, by rw [h]; exact hek⟩
            · exact ⟨Or.inl h1, h2⟩
          · rintro ⟨h1 | ⟨h1, _⟩, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl h1
        · rw [ite_eq_right hek, hm]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
          · rintro ⟨h1 | ⟨h1, _⟩, h2⟩
            · exact ⟨h1, h2⟩
            · exact absurd (by rw [← h1]; exact h2) hek
      · show (if e.key = k then ins e (s.idx k) else s.idx k).Pairwise Rd
        by_cases hek : e.key = k
        · rw [ite_eq_left hek]; exact ins_sorted e _ (hs k)
        · rw [ite_eq_right hek]; exact hs k

theorem sinv_excise (s : Store) (ops : List Op) (o : Op) (ho : ∀ e, o ≠ Op.assert e)
    (hi : SInv s ops) : SInv (sExcise s o) (ops ++ [o]) := by
  obtain ⟨hb, hm, hs⟩ := hi
  refine ⟨fun x => ?_, fun k x => ?_, fun k => pw_filter _ _ (hs k)⟩
  · show (o :: s.tomb).any (hitB x) = _
    rw [killedB_snoc, ← hb x]
    show (hitB x o || blockedB s x) = (blockedB s x || hitB x o)
    exact Bool.or_comm _ _
  · show x ∈ (s.idx k).filter (fun y => !hitB y o) ↔ _
    simp only [List.mem_filter]
    rw [mem_surv_snoc_exc ops o ho, hm]
    cases hitB x o <;> simp

theorem sinv_step (s : Store) (ops : List Op) (o : Op) (hi : SInv s ops) :
    SInv (sStep s o) (ops ++ [o]) := by
  cases o with
  | assert e => exact sinv_assert s ops e hi
  | excise i => exact sinv_excise s ops _ (fun _ h => Op.noConfusion h) hi
  | exciseRange lo up c => exact sinv_excise s ops _ (fun _ h => Op.noConfusion h) hi

theorem sinv_run_pre : ∀ (rest pre : List Op), SInv (run pre) pre →
    SInv (run (pre ++ rest)) (pre ++ rest)
  | [], pre, h => by simpa using h
  | o :: rest, pre, h => by
    have h1 : SInv (run (pre ++ [o])) (pre ++ [o]) := by
      have e : run (pre ++ [o]) = sStep (run pre) o := by simp [run, List.foldl_append]
      rw [e]; exact sinv_step _ _ _ h
    have h2 := sinv_run_pre rest (pre ++ [o]) h1
    simpa [List.append_assoc] using h2

theorem sinv_run (ops : List Op) : SInv (run ops) ops := by
  have h := sinv_run_pre ops [] sinv_empty
  simpa using h

/-- The head of a sorted index whose contents are the key-`k` part of `L` is `best L k`. -/
theorem head_best (l L : List BEv) (k : Nat) (hs : l.Pairwise Rd)
    (hm : ∀ x, x ∈ l ↔ x ∈ L ∧ x.key = k) : l.head? = best L k := by
  cases l with
  | nil =>
    refine (best_none_of L k (fun x hx hxk => ?_)).symm
    have h := (hm x).mpr ⟨hx, hxk⟩
    simp at h
  | cons m t =>
    have hmL := (hm m).mp (by simp)
    rw [List.pairwise_cons] at hs
    refine (best_eq_of_max L k m hmL.1 hmL.2 (fun x hx hxk => ?_)).symm
    rcases List.mem_cons.mp ((hm x).mpr ⟨hx, hxk⟩) with h | h
    · rw [h]; exact leB_refl m
    · exact hs.1 x h

/-! ## 5. Main refinement theorem and its consequences -/

/-- **heap_step_refines** (forward simulation): one store step preserves the
    simulation invariant and the new index head is exactly the specification
    `best ∘ survivors` of the extended stream, for every key. -/
theorem heap_step_refines (s : Store) (ops : List Op) (o : Op) (hi : SInv s ops) :
    SInv (sStep s o) (ops ++ [o]) ∧ ∀ k, ((sStep s o).idx k).head? = serve (ops ++ [o]) k := by
  have h := sinv_step s ops o hi
  exact ⟨h, fun k => head_best _ _ k (h.2.2 k) (h.2.1 k)⟩

/-- Whole-run refinement: hot index serving equals the specification. -/
theorem heap_serve_refines (ops : List Op) (k : Nat) : serveH ops k = serve ops k :=
  head_best _ _ k ((sinv_run ops).2.2 k) ((sinv_run ops).2.1 k)

/-- Bitemporal refinement: the predecessor scan equals the as-of specification. -/
theorem asOf_refines (ops : List Op) (V T k : Nat) : asOfH ops V T k = asOf ops V T k := by
  have h := sinv_run ops
  apply head_best _ _ k (pw_filter _ _ (h.2.2 k))
  intro x
  simp only [List.mem_filter]
  rw [h.2.1 k x]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- Hot == Cold: running the store over the raw stream serves exactly what a
    cold replay of the surviving events (no excisions) serves, at every key and
    every bitemporal window. -/
theorem hot_eq_cold (ops : List Op) :
    serveH ops = serveH ((survivors ops).map Op.assert) ∧
    ∀ V T k, asOfH ops V T k = asOfH ((survivors ops).map Op.assert) V T k := by
  have hmem : ∀ x, x ∈ survivors ((survivors ops).map Op.assert) ↔ x ∈ survivors ops := by
    intro x
    rw [mem_survivors' ((survivors ops).map Op.assert) x]
    constructor
    · rintro ⟨ha, _⟩
      obtain ⟨a, ha, hax⟩ := List.mem_map.mp ha
      rw [← Op.assert.inj hax]; exact ha
    · intro hx
      refine ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, fun o ho => ?_⟩
      obtain ⟨a, _, hao⟩ := List.mem_map.mp ho
      rw [← hao]; rfl
  refine ⟨funext fun k => ?_, fun V T k => ?_⟩
  · rw [heap_serve_refines, heap_serve_refines]
    exact best_congr _ _ k (fun x => (hmem x).symm)
  · rw [asOf_refines, asOf_refines]
    apply best_congr
    intro x
    simp only [List.mem_filter]
    rw [hmem x]

/-- Church–Rosser confluence of the executable store: any two streams with the same
    operation set (any interleaving, duplicates, tombstones before events, id or range
    excisions in any order, any shard-merge order) serve identically. -/
theorem heap_confluent (ops₁ ops₂ : List Op) (h : ∀ o, o ∈ ops₁ ↔ o ∈ ops₂) :
    serveH ops₁ = serveH ops₂ := by
  funext k
  rw [heap_serve_refines, heap_serve_refines]
  exact best_congr _ _ k (surv_congr ops₁ ops₂ h)

theorem asOf_confluent (ops₁ ops₂ : List Op) (h : ∀ o, o ∈ ops₁ ↔ o ∈ ops₂) (V T k : Nat) :
    asOfH ops₁ V T k = asOfH ops₂ V T k := by
  rw [asOf_refines, asOf_refines]
  apply best_congr
  intro x
  simp only [List.mem_filter]
  rw [surv_congr ops₁ ops₂ h x]

theorem heap_perm (ops₁ ops₂ : List Op) (h : ops₁.Perm ops₂) : serveH ops₁ = serveH ops₂ :=
  heap_confluent ops₁ ops₂ (fun _ => h.mem_iff)

/-- Three replica shards merged in all six orders serve identically. -/
theorem shard_merge_six_orders (a b c : List Op) :
    serveH (a ++ b ++ c) = serveH (a ++ c ++ b) ∧ serveH (a ++ b ++ c) = serveH (b ++ a ++ c) ∧
    serveH (a ++ b ++ c) = serveH (b ++ c ++ a) ∧ serveH (a ++ b ++ c) = serveH (c ++ a ++ b) ∧
    serveH (a ++ b ++ c) = serveH (c ++ b ++ a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact heap_confluent _ _ (fun o => by
      simp only [List.mem_append, or_assoc, or_comm, or_left_comm])

/-- Zero stale-fact bleed (bitemporal): the as-of answer is a surviving event of the key
    inside the window, and no surviving in-window event of the key is bitemporally later. -/
theorem no_stale_bleed_bt (ops : List Op) (V T k : Nat) (m : BEv) (h : asOfH ops V T k = some m) :
    m.key = k ∧ m ∈ survivors ops ∧ inWin V T m = true ∧
      ∀ x ∈ survivors ops, x.key = k → inWin V T x = true →
        (x.vt < m.vt ∨ (x.vt = m.vt ∧ x.tt ≤ m.tt)) := by
  rw [asOf_refines] at h
  obtain ⟨hm, hk, hmax⟩ := best_spec _ _ _ h
  have hm' := List.mem_filter.mp hm
  refine ⟨hk, hm'.1, hm'.2, fun x hx hxk hw => ?_⟩
  have hl := hmax x (List.mem_filter.mpr ⟨hx, hw⟩) hxk
  rw [leB_iff] at hl
  omega

theorem no_stale_bleed_now (ops : List Op) (k : Nat) (m : BEv) (h : serveH ops k = some m) :
    m.key = k ∧ m ∈ survivors ops ∧
      ∀ x ∈ survivors ops, x.key = k → (x.vt < m.vt ∨ (x.vt = m.vt ∧ x.tt ≤ m.tt)) := by
  rw [heap_serve_refines] at h
  obtain ⟨hm, hk, hmax⟩ := best_spec _ _ _ h
  refine ⟨hk, hm, fun x hx hxk => ?_⟩
  have hl := hmax x hx hxk
  rw [leB_iff] at hl
  omega

/-- Zero ghost resurrection: an event matched by ANY excision in the stream (id or
    key-range, arriving before or after it, redelivered or not) is never served at
    any bitemporal window. -/
theorem no_ghost_bt (ops : List Op) (o : Op) (ho : o ∈ ops) (V T k : Nat) (m : BEv)
    (h : asOfH ops V T k = some m) : hitB m o = false :=
  ((mem_survivors' ops m).mp (no_stale_bleed_bt ops V T k m h).2.1).2 o ho

theorem no_ghost_id (ops : List Op) (i : Nat) (hx : Op.excise i ∈ ops) (k : Nat) (m : BEv)
    (h : serveH ops k = some m) : m.id ≠ i := by
  have hs := (no_stale_bleed_now ops k m h).2.1
  have := ((mem_survivors' ops m).mp hs).2 _ hx
  simpa [hitB] using this

theorem no_ghost_range (ops : List Op) (lo hi cut : Nat) (hx : Op.exciseRange lo hi cut ∈ ops)
    (k : Nat) (m : BEv) (h : serveH ops k = some m) :
    ¬ (lo ≤ m.key ∧ m.key < hi ∧ m.tt < cut) := by
  have hs := (no_stale_bleed_now ops k m h).2.1
  have := ((mem_survivors' ops m).mp hs).2 _ hx
  simpa [hitB] using this

/-- Physical purge: no index cell anywhere holds a payload matched by any excision. -/
theorem excise_purges (ops : List Op) (o : Op) (ho : o ∈ ops) (k : Nat) (x : BEv)
    (hx : x ∈ (run ops).idx k) : hitB x o = false :=
  ((mem_survivors' ops x).mp (((sinv_run ops).2.1 k x).mp hx).1).2 o ho

/-- Transaction-time immutability: recording a fact at `tt > T` never changes what the
    store believed at transaction time `T` (late arrivals cannot rewrite the past;
    only excision may, by design). -/
theorem tt_past_immutable (ops : List Op) (e : BEv) (V T k : Nat) (h : T < e.tt) :
    asOfH (ops ++ [Op.assert e]) V T k = asOfH ops V T k := by
  rw [asOf_refines, asOf_refines]
  apply best_congr
  intro x
  simp only [List.mem_filter]
  rw [mem_surv_snoc_assert]
  constructor
  · rintro ⟨hx | ⟨hxe, _⟩, hw⟩
    · exact ⟨hx, hw⟩
    · rw [hxe] at hw
      have hw' : e.vt ≤ V ∧ e.tt ≤ T := of_decide_eq_true hw
      omega
  · rintro ⟨hx, hw⟩; exact ⟨Or.inl hx, hw⟩

/-- Survivor membership is restored exactly by excising a fresh superseder. -/
theorem surv_rollback_mem (pre post : List Op) (s : BEv)
    (hfresh : ∀ e, Op.assert e ∈ pre ++ post → e.id ≠ s.id) (x : BEv) :
    x ∈ survivors (pre ++ Op.assert s :: post ++ [Op.excise s.id]) ↔ x ∈ survivors (pre ++ post) := by
  have mem_mid : ∀ o : Op, o ∈ pre ++ Op.assert s :: post ++ [Op.excise s.id] ↔
      (o ∈ pre ++ post ∨ o = Op.assert s ∨ o = Op.excise s.id) := by
    intro o
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, false_or, or_assoc, or_comm]
  rw [mem_survivors', mem_survivors', mem_mid]
  constructor
  · rintro ⟨ha, hk⟩
    have hxs : x.id ≠ s.id := by
      have := hk (Op.excise s.id) ((mem_mid _).mpr (Or.inr (Or.inr rfl)))
      simpa [hitB] using this
    refine ⟨?_, fun o ho => hk o ((mem_mid o).mpr (Or.inl ho))⟩
    rcases ha with ha | ha | ha
    · exact ha
    · exact absurd (congrArg BEv.id (Op.assert.inj ha)) hxs
    · exact Op.noConfusion ha
  · rintro ⟨ha, hk⟩
    have hid : x.id ≠ s.id := hfresh x ha
    refine ⟨Or.inl ha, fun o ho => ?_⟩
    rcases (mem_mid o).mp ho with ho | ho | ho
    · exact hk o ho
    · rw [ho]; rfl
    · rw [ho]; simp [hitB, hid]

/-- Exact rollback restoration at every bitemporal window and every key. -/
theorem rollback_restores_bt (pre post : List Op) (s : BEv)
    (hfresh : ∀ e, Op.assert e ∈ pre ++ post → e.id ≠ s.id) (V T k : Nat) :
    asOfH (pre ++ Op.assert s :: post ++ [Op.excise s.id]) V T k = asOfH (pre ++ post) V T k := by
  rw [asOf_refines, asOf_refines]
  apply best_congr
  intro x
  simp only [List.mem_filter]
  rw [surv_rollback_mem pre post s hfresh x]

theorem rollback_restores_now (pre post : List Op) (s : BEv)
    (hfresh : ∀ e, Op.assert e ∈ pre ++ post → e.id ≠ s.id) :
    serveH (pre ++ Op.assert s :: post ++ [Op.excise s.id]) = serveH (pre ++ post) := by
  funext k
  rw [heap_serve_refines, heap_serve_refines]
  exact best_congr _ _ k (surv_rollback_mem pre post s hfresh)

/-! ## 6. Explicit equal-version conflict surfacing -/

/-- Semantic conflict: two surviving events of key `k` at the bitemporal top
    `(vt, tt)` carrying different payloads. -/
def Conflict (l : List BEv) (k : Nat) : Prop :=
  ∃ x ∈ l, ∃ y ∈ l, x.key = k ∧ y.key = k ∧ x.vt = y.vt ∧ x.tt = y.tt ∧ x.val ≠ y.val ∧
    ∀ z ∈ l, z.key = k → (z.vt < x.vt ∨ (z.vt = x.vt ∧ z.tt ≤ x.tt))

/-- Executable conflict flag (checks the head's `(vt, tt)` class only). -/
def conflictB (l : List BEv) (k : Nat) : Bool :=
  match best l k with
  | none => false
  | some m => l.any (fun x => decide (x.key = k ∧ x.vt = m.vt ∧ x.tt = m.tt ∧ x.val ≠ m.val))

/-- The flag is exactly the semantic conflict. -/
theorem conflictB_iff (l : List BEv) (k : Nat) : conflictB l k = true ↔ Conflict l k := by
  unfold conflictB Conflict
  cases hb : best l k with
  | none =>
    dsimp only
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨x, hx, _, _, hxk, _⟩
    exact best_none l k hb x hx hxk
  | some m =>
    obtain ⟨hm, hmk, hmax⟩ := best_spec l k m hb
    dsimp only
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hd⟩
      obtain ⟨hxk, hxv, hxt, hxval⟩ := of_decide_eq_true hd
      refine ⟨m, hm, x, hx, hmk, hxk, hxv.symm, hxt.symm, fun h => hxval h.symm, ?_⟩
      intro z hz hzk
      have := hmax z hz hzk
      rw [leB_iff] at this; omega
    · rintro ⟨x, hx, y, hy, hxk, hyk, hxy, hxyt, hval, hxmax⟩
      have h1 := hmax x hx hxk
      rw [leB_iff] at h1
      have h2 := hxmax m hm hmk
      have hv : x.vt = m.vt := by omega
      have ht : x.tt = m.tt := by omega
      by_cases hxm : x.val = m.val
      · exact ⟨y, hy, decide_eq_true ⟨hyk, by omega, by omega, fun h => hval (hxm.trans h.symm)⟩⟩
      · exact ⟨x, hx, decide_eq_true ⟨hxk, hv, ht, hxm⟩⟩

theorem conflict_congr (l₁ l₂ : List BEv) (k : Nat) (h : ∀ x, x.key = k → (x ∈ l₁ ↔ x ∈ l₂)) :
    Conflict l₁ k → Conflict l₂ k := by
  rintro ⟨x, hx, y, hy, hxk, hyk, hv, ht, hval, hmax⟩
  exact ⟨x, (h x hxk).mp hx, y, (h y hyk).mp hy, hxk, hyk, hv, ht, hval,
    fun z hz hzk => hmax z ((h z hzk).mpr hz) hzk⟩

theorem conflictB_congr (l₁ l₂ : List BEv) (k : Nat) (h : ∀ x, x.key = k → (x ∈ l₁ ↔ x ∈ l₂)) :
    conflictB l₁ k = conflictB l₂ k := by
  have h' : ∀ x, x.key = k → (x ∈ l₂ ↔ x ∈ l₁) := fun x hx => (h x hx).symm
  cases h1 : conflictB l₁ k <;> cases h2 : conflictB l₂ k
  · rfl
  · exact absurd ((conflictB_iff l₁ k).mpr (conflict_congr l₂ l₁ k h' ((conflictB_iff l₂ k).mp h2)))
      (by rw [h1]; decide)
  · exact absurd ((conflictB_iff l₂ k).mpr (conflict_congr l₁ l₂ k h ((conflictB_iff l₁ k).mp h1)))
      (by rw [h2]; decide)
  · rfl

/-- Hot conflict flag, computed from the per-key index alone. -/
def conflictH (ops : List Op) (k : Nat) : Bool := conflictB ((run ops).idx k) k

/-- The index-local flag equals the flag on the full survivor set, and is confluent. -/
theorem conflict_refines (ops : List Op) (k : Nat) :
    conflictH ops k = conflictB (survivors ops) k := by
  apply conflictB_congr
  intro x hxk
  rw [(sinv_run ops).2.1 k x]
  exact ⟨fun h => h.1, fun h => ⟨h, hxk⟩⟩

theorem conflict_confluent (ops₁ ops₂ : List Op) (h : ∀ o, o ∈ ops₁ ↔ o ∈ ops₂) (k : Nat) :
    conflictH ops₁ k = conflictH ops₂ k := by
  rw [conflict_refines, conflict_refines]
  exact conflictB_congr _ _ k (fun x _ => surv_congr ops₁ ops₂ h x)

/-- No flag ⇒ the tie-break is semantically irrelevant: every surviving event of the
    key at the served `(vt, tt)` carries the served payload. -/
theorem no_conflict_canonical (ops : List Op) (k : Nat) (m : BEv) (hs : serveH ops k = some m)
    (hc : conflictH ops k = false) (x : BEv) (hx : x ∈ survivors ops) (hxk : x.key = k)
    (hxv : x.vt = m.vt) (hxt : x.tt = m.tt) : x.val = m.val := by
  rw [heap_serve_refines] at hs
  unfold serve at hs
  rw [conflict_refines] at hc
  unfold conflictB at hc
  rw [hs] at hc
  dsimp only at hc
  by_cases h : x.val = m.val
  · exact h
  · rw [List.any_eq_true.mpr ⟨x, hx, decide_eq_true ⟨hxk, hxv, hxt, h⟩⟩] at hc
    exact absurd hc (by decide)

/-! ## 7. Countermodels: destructive LWW and arrival-order tie-break -/

/-- Naive destructive last-write-wins store (no version log, no sticky records). -/
def lwwStep (s : Nat → Option BEv) : Op → (Nat → Option BEv)
  | .assert e => fun k => if e.key = k then pick (s k) e else s k
  | o => fun k => match s k with
    | some c => if hitB c o then none else some c
    | none => none

def lww (ops : List Op) : Nat → Option BEv := ops.foldl lwwStep (fun _ => none)

/-- Arrival-order tie-break on `(vt, tt)`: later arrival wins ties. -/
def pickArr : Option BEv → BEv → Option BEv
  | none, e => some e
  | some m, e => if m.vt < e.vt ∨ (m.vt = e.vt ∧ m.tt ≤ e.tt) then some e else some m

def arrServe (ops : List Op) (k : Nat) : Option BEv :=
  (survivors ops).foldl (fun acc e => if e.key = k then pickArr acc e else acc) none

def ca : BEv := ⟨1, 7, 5, 3, 100⟩
def cb : BEv := ⟨2, 7, 5, 3, 200⟩
def cc : BEv := ⟨3, 7, 4, 1, 50⟩

/-- Sharpness of the conflict flag: under a clock tie (same `vt`, same `tt`) the
    arrival-order store is NOT confluent (two orders serve different payloads),
    while the index store serves one canonical head and raises the flag. -/
theorem tie_break_countermodel :
    arrServe [.assert ca, .assert cb] 7 = some cb ∧
    arrServe [.assert cb, .assert ca] 7 = some ca ∧
    serveH [.assert ca, .assert cb] 7 = some cb ∧
    serveH [.assert cb, .assert ca] 7 = some cb ∧
    conflictH [.assert ca, .assert cb] 7 = true ∧
    conflictH [.assert ca, .assert cb, .excise 2] 7 = false ∧
    serveH [.assert ca, .assert cb, .excise 2] 7 = some ca := by decide

/-- Destructive LWW loses the prior on head excision (id or subject range) and
    resurrects a redelivered excised fact; the index store does neither. -/
theorem lww_countermodels :
    lww [.assert cc, .assert ca, .excise 1] 7 = none ∧
    serveH [.assert cc, .assert ca, .excise 1] 7 = some cc ∧
    lww [.assert cc, .assert ca, .excise 1, .assert ca] 7 = some ca ∧
    serveH [.assert cc, .assert ca, .excise 1, .assert ca] 7 = some cc ∧
    lww [.assert cc, .assert ca, .exciseRange 7 8 2, .assert ca] 7 = some ca ∧
    serveH [.assert cc, .assert ca, .exciseRange 7 8 2] 7 = some ca ∧
    serveH [.assert cc, .assert ca, .exciseRange 7 8 4] 7 = none := by decide

/-! ## 8. Concrete nontrivial realisability witnesses -/

-- id, key, vt, tt, val
def e1 : BEv := ⟨1, 10, 1, 1, 100⟩
def e2 : BEv := ⟨2, 10, 2, 2, 200⟩
def e3 : BEv := ⟨3, 10, 3, 5, 300⟩   -- excised before it arrives
def c2 : BEv := ⟨10, 10, 2, 8, 250⟩  -- late correction of e2: same vt, later tt
def e4 : BEv := ⟨4, 11, 1, 3, 50⟩    -- subject-range excised (tt 3 < cut 4)
def e6 : BEv := ⟨11, 12, 1, 2, 70⟩   -- subject-range excised (tt 2 < cut 4)
def e5 : BEv := ⟨5, 11, 2, 7, 60⟩    -- recorded after the cut: survives
def f1 : BEv := ⟨6, 20, 1, 1, 7⟩
def f2 : BEv := ⟨7, 20, 2, 4, 8⟩     -- head, later excised: rollback to f1
def g1 : BEv := ⟨8, 30, 4, 6, 1⟩
def g2 : BEv := ⟨9, 30, 4, 6, 2⟩     -- clock tie with g1, different payload

/-- Tombstone before event, duplicate delivery, subject-range excision, a late
    bitemporal correction, a head excision with rollback and a clock-tie conflict. -/
def histA : List Op :=
  [.assert e1, .excise 3, .assert f1, .assert e2, .assert e4, .assert e6, .assert g1,
   .assert e3, .assert f2, .assert e2, .exciseRange 11 13 4, .assert e5, .assert g2,
   .excise 7, .assert c2]

/-- A shuffled permutation of `histA`. -/
def histB : List Op :=
  [.assert c2, .excise 7, .assert g2, .assert e5, .exciseRange 11 13 4, .assert e2,
   .assert f2, .assert e3, .assert g1, .assert e6, .assert e4, .assert e2, .assert f1,
   .excise 3, .assert e1]

/-- **Main realisability witness**: every phenomenon of the module fires on one
    non-degenerate history, and the shuffled replica agrees. -/
theorem bitemporal_witness :
    serveH histA 10 = some c2 ∧ serveH histA 11 = some e5 ∧ serveH histA 12 = none ∧
    serveH histA 20 = some f1 ∧ serveH histA 30 = some g2 ∧
    asOfH histA 10 5 10 = some e2 ∧ asOfH histA 1 10 10 = some e1 ∧
    asOfH histA 10 6 11 = none ∧ asOfH histA 10 10 20 = some f1 ∧
    conflictH histA 30 = true ∧ conflictH histA 10 = false ∧
    (run histA).idx 10 = [c2, e2, e1] ∧ (run histA).idx 11 = [e5] ∧
    (run histA).tomb = [.excise 7, .exciseRange 11 13 4, .excise 3] ∧
    serveH histB 10 = some c2 ∧ serveH histB 20 = some f1 ∧ serveH histB 30 = some g2 ∧
    asOfH histB 10 5 10 = some e2 ∧ histA.Perm histB := by decide

theorem bitemporal_witness_confluent : serveH histA = serveH histB :=
  heap_perm histA histB bitemporal_witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

def preW : List Op := [.assert e1, .assert e2]
def postW : List Op := [.assert f1]
def sW : BEv := ⟨12, 10, 3, 9, 999⟩

theorem preW_postW_fresh : ∀ e, Op.assert e ∈ preW ++ postW → e.id ≠ sW.id := by
  intro e he
  simp only [preW, postW, List.cons_append, List.nil_append, List.mem_cons, Op.assert.injEq,
    List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl <;> decide

/-- Rollback realisability: the hypothesis of `rollback_restores_bt` holds on a concrete
    instance where the superseder really is the served head before its excision. -/
theorem rollback_witness :
    serveH (preW ++ Op.assert sW :: postW) 10 = some sW ∧
    serveH (preW ++ Op.assert sW :: postW ++ [Op.excise sW.id]) 10 = some e2 ∧
    serveH (preW ++ Op.assert sW :: postW ++ [Op.excise sW.id]) = serveH (preW ++ postW) ∧
    (∀ V T k, asOfH (preW ++ Op.assert sW :: postW ++ [Op.excise sW.id]) V T k =
      asOfH (preW ++ postW) V T k) :=
  ⟨by decide, by decide, rollback_restores_now preW postW sW preW_postW_fresh,
   rollback_restores_bt preW postW sW preW_postW_fresh⟩

end V5M13

#print axioms V5M13.heap_step_refines
#print axioms V5M13.hot_eq_cold
#print axioms V5M13.heap_confluent
#print axioms V5M13.rollback_restores_bt
#print axioms V5M13.conflictB_iff
#print axioms V5M13.no_conflict_canonical
#print axioms V5M13.bitemporal_witness
#print axioms V5M13.rollback_witness
