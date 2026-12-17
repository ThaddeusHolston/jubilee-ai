import Init

/-!
# V7-M35 / Wall 6 — Multi-Root Transitive Descendant Cone == Ancestry,
# Minimal Repair Work & Bit-Exact Non-Descendants

Stage-2 miner `V7-M35` (Claude, slot 18/18). Backend: pure `Init`, Lean 4.36.0,
`-DwarningAsError=true`. No proof holes, no custom axioms, no kernel bypasses, no
compiler overrides: every theorem depends only on the standard Lean axioms, as the
audit block of print commands at the end of the file shows. Self-contained: it imports
nothing from the Stage-1 scouts or from the v6.0.0 tree.

## Model
* `Rec = ⟨id, epoch, deps⟩` is one authenticated derivation record; `Built L` is the
  append-only admission discipline of `D_audit` (fresh id, every dependency already
  present with a strictly smaller epoch, epochs strictly increasing).
* `cone R L` is the single forward pass over the ledger in creation order that marks a
  record when it is a root or reads a marked record (the runtime quarantine algorithm).
* `replay rd c g L m` re-derives, in creation order, exactly the records whose id is
  selected by the mask `c` (reading `rd r`); `cold g L m` re-derives everything;
  `hot R f g L m` starts from the archived `D_serve` image `cold f L m` and recomputes
  only the cone with the repaired skills `g`.

## Main results
* `cone_eq_transitive_ancestry` — on `Built` ledgers, cone membership of an id is
  exactly: it names a ledger record that is a root or transitively reads a root
  (any number of roots). Necessity of `Built`: `forward_ref_breaks_ancestry`.
* `published_cone_repair_eq_cold` — the hot cone repair, atomically published over the
  archive, equals the full cold rebuild (`Hot == Cold`, `DelSHA == 0`), for values of
  ANY type (bytes included).
* `non_descendants_bit_identical` — every id outside the transitive-ancestry cone is
  bit-for-bit untouched by staging and by publication and already equals the cold
  rebuild (`0.0` drift).
* `multi_root_cone_work_minimal` — `Upper == Lower`: the cone is a universally safe
  recompute mask, every universally safe mask contains it, hence its weighted work is
  the exact minimum (the pure-`Init` analogue of `Replay.min_legal_replay_work` with
  hits = archived non-descendants; `cone_least_closed` is the analogue of
  `Replay.least_plan`, and `single_root_affected_iff_desc` the multi-root lift of
  V6-M15 `affected_iff_desc`).
* `replay_swap`, `coneR_swap` — `k!` order invariance for causally independent siblings.

## Witnesses / obstructions
* `two_root_witness`, `two_root_ancestry_witness`, `or_realization_witness`
  (realizability).
* `forward_ref_breaks_ancestry` (`Built` is necessary), `skip_descendant_breaks`
  (the whole cone is necessary), `offledger_read_breaks` (authenticated reads are
  necessary).
-/

set_option autoImplicit false

namespace Jubilee.V7.M35

/-! ## 1. Authenticated derivation ledger -/

/-- One derivation record: skill id, creation epoch, canonical dependency set. -/
structure Rec where
  id    : Nat
  epoch : Nat
  deps  : List Nat
  deriving DecidableEq, Repr

abbrev Ledger := List Rec

def fresh (L : Ledger) (i : Nat) : Bool := L.all (fun q => q.id != i)

def depOk (L : Ledger) (e p : Nat) : Bool :=
  L.any (fun q => q.id == p && decide (q.epoch < e))

/-- Append-only admission rule for `D_audit`. -/
def admitRec (L : Ledger) (r : Rec) : Bool :=
  fresh L r.id && r.deps.all (depOk L r.epoch) && L.all (fun q => decide (q.epoch < r.epoch))

inductive Built : Ledger → Prop
  | nil : Built []
  | snoc {L : Ledger} {r : Rec} : Built L → admitRec L r = true → Built (L ++ [r])

theorem admitRec_spec {L : Ledger} {r : Rec} (h : admitRec L r = true) :
    (∀ q ∈ L, q.id ≠ r.id) ∧ (∀ p ∈ r.deps, ∃ q ∈ L, q.id = p ∧ q.epoch < r.epoch) ∧
    (∀ q ∈ L, q.epoch < r.epoch) := by
  simp only [admitRec, fresh, depOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem deps_resolve {L : Ledger} (h : Built L) :
    ∀ a ∈ L, ∀ p ∈ a.deps, ∃ q ∈ L, q.id = p := by
  induction h with
  | nil => intro a ha; simp at ha
  | @snoc L r _ hr ih =>
    intro a ha p hp
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨q, hq, e⟩ := ih a ha p hp
      exact ⟨q, List.mem_append_left _ hq, e⟩
    · have har : a = r := List.mem_singleton.mp ha
      rw [har] at hp
      obtain ⟨q, hq, e, _⟩ := (admitRec_spec hr).2.1 p hp
      exact ⟨q, List.mem_append_left _ hq, e⟩

/-- Every logged dependency edge strictly decreases the creation epoch. -/
theorem dep_epoch_lt {L : Ledger} (h : Built L) :
    ∀ a ∈ L, ∀ b ∈ L, b.id ∈ a.deps → b.epoch < a.epoch := by
  induction h with
  | nil => intro a ha; simp at ha
  | @snoc L r hL hr ih =>
    obtain ⟨hfr, hdep, hmono⟩ := admitRec_spec hr
    intro a ha b hb hab
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · exact ih a ha b hb hab
    · have hbr : b = r := List.mem_singleton.mp hb
      rw [hbr] at hab
      obtain ⟨q, hq, e⟩ := deps_resolve hL a ha r.id hab
      exact absurd e (hfr q hq)
    · have har : a = r := List.mem_singleton.mp ha
      rw [har]
      exact hmono b hb
    · have har : a = r := List.mem_singleton.mp ha
      have hbr : b = r := List.mem_singleton.mp hb
      rw [har, hbr] at hab
      obtain ⟨q, hq, e, _⟩ := hdep _ hab
      exact absurd e (hfr q hq)

/-- Every dependency of an admitted record resolves to an earlier-epoch record. -/
theorem built_deps_lt {L : Ledger} (h : Built L) :
    ∀ a ∈ L, ∀ p ∈ a.deps, ∃ q ∈ L, q.id = p ∧ q.epoch < a.epoch := by
  intro a ha p hp
  obtain ⟨q, hq, e⟩ := deps_resolve h a ha p hp
  exact ⟨q, hq, e, dep_epoch_lt h a ha q hq (by rw [e]; exact hp)⟩

/-- Skill ids are unique in an admitted ledger. -/
theorem ids_unique {L : Ledger} (h : Built L) : ∀ a ∈ L, ∀ b ∈ L, a.id = b.id → a = b := by
  induction h with
  | nil => intro a ha; simp at ha
  | @snoc L r _ hr ih =>
    have hfr := (admitRec_spec hr).1
    intro a ha b hb e
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · exact ih a ha b hb e
    · rw [List.mem_singleton.mp hb] at e; exact absurd e (hfr a ha)
    · rw [List.mem_singleton.mp ha] at e; exact absurd e.symm (hfr b hb)
    · rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]

/-- Well-founded induction along creation epochs. -/
theorem epoch_induction {L : Ledger} (P : Rec → Prop)
    (step : ∀ x ∈ L, (∀ q ∈ L, q.epoch < x.epoch → P q) → P x) : ∀ x ∈ L, P x := by
  have key : ∀ n, ∀ x ∈ L, x.epoch < n → P x := by
    intro n
    induction n with
    | zero => intro x _ hx; exact absurd hx (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx hlt
      exact step x hx (fun q hq hq' => ih q hq (by omega))
  exact fun x hx => key (x.epoch + 1) x hx (Nat.lt_succ_self _)

/-- Ancestry: `Anc L a b` means `a` transitively reads `b` along logged edges. -/
inductive Anc (L : Ledger) : Rec → Rec → Prop
  | one {a b : Rec} : a ∈ L → b ∈ L → b.id ∈ a.deps → Anc L a b
  | trans {a b c : Rec} : Anc L a b → Anc L b c → Anc L a c

theorem anc_mono {L : Ledger} (M : Ledger) {a b : Rec} (h : Anc L a b) : Anc (L ++ M) a b := by
  induction h with
  | one ha hb e => exact Anc.one (List.mem_append_left _ ha) (List.mem_append_left _ hb) e
  | trans _ _ ih1 ih2 => exact Anc.trans ih1 ih2

/-- The first edge of an ancestry chain. -/
theorem anc_head {L : Ledger} {a c : Rec} (h : Anc L a c) :
    ∃ b ∈ L, b.id ∈ a.deps ∧ (b = c ∨ Anc L b c) := by
  induction h with
  | one _ hb e => exact ⟨_, hb, e, Or.inl rfl⟩
  | trans _ h2 ih1 _ =>
    obtain ⟨b', hb', e, hor⟩ := ih1
    rcases hor with hbb | h'
    · subst hbb
      exact ⟨_, hb', e, Or.inr h2⟩
    · exact ⟨b', hb', e, Or.inr (Anc.trans h' h2)⟩

theorem anc_epoch_lt {L : Ledger} (h : Built L) {a b : Rec} (hab : Anc L a b) :
    b.epoch < a.epoch := by
  induction hab with
  | one ha hb e => exact dep_epoch_lt h _ ha _ hb e
  | trans _ _ ih1 ih2 => omega

/-- An admitted ledger has no ancestry cycle. -/
theorem acyclic {L : Ledger} (h : Built L) (a : Rec) : ¬ Anc L a a := fun hc => by
  have := anc_epoch_lt h hc
  omega

/-- An edge leaving an old record stays inside the old prefix. -/
theorem old_edge_old {L : Ledger} {r : Rec} (hL : Built L) (hr : admitRec L r = true)
    {a b : Rec} (ha : a ∈ L) (hb : b ∈ L ++ [r]) (e : b.id ∈ a.deps) : b ∈ L := by
  rcases List.mem_append.mp hb with hb | hb
  · exact hb
  · have hbr : b = r := List.mem_singleton.mp hb
    rw [hbr] at e
    obtain ⟨q, hq, eq⟩ := deps_resolve hL a ha r.id e
    exact absurd eq ((admitRec_spec hr).1 q hq)

/-- An edge leaving the newly admitted record lands in the old prefix. -/
theorem new_edge_old {L : Ledger} {r : Rec} (hr : admitRec L r = true)
    {b : Rec} (hb : b ∈ L ++ [r]) (e : b.id ∈ r.deps) : b ∈ L := by
  rcases List.mem_append.mp hb with hb | hb
  · exact hb
  · have hbr : b = r := List.mem_singleton.mp hb
    rw [hbr] at e
    obtain ⟨q, hq, eq, _⟩ := (admitRec_spec hr).2.1 r.id e
    exact absurd eq ((admitRec_spec hr).1 q hq)

/-- Admitting a record never creates new ancestry among old records. -/
theorem anc_restrict {L : Ledger} {r : Rec} (hL : Built L) (hr : admitRec L r = true)
    {a b : Rec} (h : Anc (L ++ [r]) a b) : a ∈ L → b ∈ L ∧ Anc L a b := by
  induction h with
  | one _ hb e =>
    intro haL
    have hbL := old_edge_old hL hr haL hb e
    exact ⟨hbL, Anc.one haL hbL e⟩
  | trans _ _ ih1 ih2 =>
    intro haL
    obtain ⟨hbL, h1⟩ := ih1 haL
    obtain ⟨hcL, h2⟩ := ih2 hbL
    exact ⟨hcL, Anc.trans h1 h2⟩

/-- Executable ledger checker (mirrored by `verify.py`). -/
def checkFrom : Ledger → Ledger → Bool
  | _, [] => true
  | acc, r :: rs => admitRec acc r && checkFrom (acc ++ [r]) rs

theorem checkFrom_sound :
    ∀ (rs acc : Ledger), Built acc → checkFrom acc rs = true → Built (acc ++ rs) := by
  intro rs
  induction rs with
  | nil => intro acc h _; simpa using h
  | cons r rs ih =>
    intro acc h hc
    simp only [checkFrom, Bool.and_eq_true] at hc
    have := ih (acc ++ [r]) (Built.snoc h hc.1) hc.2
    simpa using this

def verifyLedger (L : Ledger) : Bool := checkFrom [] L

theorem verify_sound {L : Ledger} (h : verifyLedger L = true) : Built L := by
  have := checkFrom_sound L [] Built.nil h
  simpa using this

/-! ## 2. Multi-root quarantine cone == transitive ancestry -/

/-- One creation-order step of the forward quarantine pass. -/
def coneStep (R : Nat → Bool) (rd : Rec → List Nat) (r : Rec) (c : Nat → Bool) : Nat → Bool :=
  fun j => (j == r.id && (R r.id || (rd r).any c)) || c j

/-- Forward closure of the roots `R` along the read relation `rd`, in creation order. -/
def coneR (R : Nat → Bool) (rd : Rec → List Nat) : Ledger → (Nat → Bool) → Nat → Bool
  | [], c => c
  | r :: rs, c => coneR R rd rs (coneStep R rd r c)

/-- The runtime quarantine cone over the authenticated (logged) reads. -/
def cone (R : Nat → Bool) (L : Ledger) : Nat → Bool := coneR R Rec.deps L (fun _ => false)

theorem coneR_append (R : Nat → Bool) (rd : Rec → List Nat) :
    ∀ (L₁ L₂ : Ledger) (c : Nat → Bool),
      coneR R rd (L₁ ++ L₂) c = coneR R rd L₂ (coneR R rd L₁ c)
  | [], _, _ => rfl
  | r :: rs, L₂, c => by
    simp only [List.cons_append, coneR]
    exact coneR_append R rd rs L₂ _

theorem cone_snoc (R : Nat → Bool) (L : Ledger) (r : Rec) (j : Nat) :
    cone R (L ++ [r]) j = ((j == r.id && (R r.id || r.deps.any (cone R L))) || cone R L j) := by
  rw [cone, coneR_append]
  rfl

/-- `i` names a ledger record that is a root or transitively reads a root. -/
def InCone (R : Nat → Bool) (L : Ledger) (i : Nat) : Prop :=
  ∃ x ∈ L, x.id = i ∧ (R i = true ∨ ∃ y ∈ L, R y.id = true ∧ Anc L x y)

/-- **Cone == transitive ancestry (multi-root `coneR_iff_anc`).** On an authenticated
`Built` ledger the one-pass quarantine cone of ANY root set is exactly the set of
records that are roots or transitive descendants (readers) of a root. -/
theorem cone_eq_transitive_ancestry {L : Ledger} (h : Built L) (R : Nat → Bool) :
    ∀ i, cone R L i = true ↔ InCone R L i := by
  induction h with
  | nil => intro i; simp [cone, coneR, InCone]
  | @snoc L r hL hr ih =>
    obtain ⟨hfr, _, _⟩ := admitRec_spec hr
    have hrL' : r ∈ L ++ [r] := List.mem_append_right _ (List.mem_singleton_self _)
    have hcr : cone R L r.id = false := by
      cases hc : cone R L r.id
      · rfl
      · obtain ⟨x, hx, e, _⟩ := (ih r.id).mp hc
        exact absurd e (hfr x hx)
    intro i
    rw [cone_snoc]
    by_cases hi : i = r.id
    · rw [hi, hcr, beq_self_eq_true, Bool.true_and, Bool.or_false]
      constructor
      · intro hc
        rw [Bool.or_eq_true] at hc
        rcases hc with hR | hany
        · exact ⟨r, hrL', rfl, Or.inl hR⟩
        · obtain ⟨p, hp, hcp⟩ := List.any_eq_true.mp hany
          obtain ⟨x, hx, e, hor⟩ := (ih p).mp hcp
          have hxL' : x ∈ L ++ [r] := List.mem_append_left _ hx
          have edge : Anc (L ++ [r]) r x := Anc.one hrL' hxL' (by rw [e]; exact hp)
          refine ⟨r, hrL', rfl, Or.inr ?_⟩
          rcases hor with hRp | ⟨y, hy, hRy, hxy⟩
          · exact ⟨x, hxL', by rw [e]; exact hRp, edge⟩
          · exact ⟨y, List.mem_append_left _ hy, hRy, Anc.trans edge (anc_mono _ hxy)⟩
      · rintro ⟨x, hx, e, hor⟩
        have hxr : x = r := by
          rcases List.mem_append.mp hx with hx | hx
          · exact absurd e (hfr x hx)
          · exact List.mem_singleton.mp hx
        rcases hor with hR | ⟨y, hy, hRy, hxy⟩
        · simp [hR]
        · rw [hxr] at hxy
          obtain ⟨b, hb, eb, hor2⟩ := anc_head hxy
          have hbL := new_edge_old hr hb eb
          have hcb : cone R L b.id = true := by
            apply (ih b.id).mpr
            rcases hor2 with hby | hby
            · exact ⟨b, hbL, rfl, Or.inl (by rw [hby]; exact hRy)⟩
            · obtain ⟨hyL, hby'⟩ := anc_restrict hL hr hby hbL
              exact ⟨b, hbL, rfl, Or.inr ⟨y, hyL, hRy, hby'⟩⟩
          rw [Bool.or_eq_true]
          exact Or.inr (List.any_eq_true.mpr ⟨b.id, eb, hcb⟩)
    · have hne : (i == r.id) = false := by simpa using hi
      rw [hne, Bool.false_and, Bool.false_or, ih i]
      constructor
      · rintro ⟨x, hx, e, hor⟩
        refine ⟨x, List.mem_append_left _ hx, e, ?_⟩
        rcases hor with hR | ⟨y, hy, hRy, hxy⟩
        · exact Or.inl hR
        · exact Or.inr ⟨y, List.mem_append_left _ hy, hRy, anc_mono _ hxy⟩
      · rintro ⟨x, hx, e, hor⟩
        have hxL : x ∈ L := by
          rcases List.mem_append.mp hx with hx | hx
          · exact hx
          · rw [List.mem_singleton.mp hx] at e; exact absurd e.symm hi
        refine ⟨x, hxL, e, ?_⟩
        rcases hor with hR | ⟨y, _, hRy, hxy⟩
        · exact Or.inl hR
        · obtain ⟨hyL, hxy'⟩ := anc_restrict hL hr hxy hxL
          exact Or.inr ⟨y, hyL, hRy, hxy'⟩

theorem cone_ids {L : Ledger} (h : Built L) (R : Nat → Bool) {i : Nat}
    (hc : cone R L i = true) : ∃ x ∈ L, x.id = i := by
  obtain ⟨x, hx, e, _⟩ := (cone_eq_transitive_ancestry h R i).mp hc
  exact ⟨x, hx, e⟩

/-- **Least closed plan** (pure-`Init` analogue of `Replay.least_plan`). The cone contains
the roots, is closed under readers, and is contained in every such set. -/
theorem cone_least_closed {L : Ledger} (h : Built L) (R : Nat → Bool) :
    (∀ x ∈ L, R x.id = true → cone R L x.id = true) ∧
    (∀ a ∈ L, ∀ p ∈ a.deps, cone R L p = true → cone R L a.id = true) ∧
    (∀ W : Nat → Bool, (∀ x ∈ L, R x.id = true → W x.id = true) →
      (∀ a ∈ L, ∀ p ∈ a.deps, W p = true → W a.id = true) →
      ∀ i, cone R L i = true → W i = true) := by
  refine ⟨fun x hx hR => (cone_eq_transitive_ancestry h R x.id).mpr ⟨x, hx, rfl, Or.inl hR⟩,
    ?_, ?_⟩
  · intro a ha p hp hcp
    obtain ⟨x, hx, e, hor⟩ := (cone_eq_transitive_ancestry h R p).mp hcp
    have edge : Anc L a x := Anc.one ha hx (by rw [e]; exact hp)
    apply (cone_eq_transitive_ancestry h R a.id).mpr
    refine ⟨a, ha, rfl, Or.inr ?_⟩
    rcases hor with hRp | ⟨y, hy, hRy, hxy⟩
    · exact ⟨x, hx, by rw [e]; exact hRp, edge⟩
    · exact ⟨y, hy, hRy, Anc.trans edge hxy⟩
  · intro W hroot hcl i hc
    obtain ⟨x, hx, e, hor⟩ := (cone_eq_transitive_ancestry h R i).mp hc
    rw [← e]
    have back : ∀ a b : Rec, Anc L a b → W b.id = true → W a.id = true := by
      intro a b hab
      induction hab with
      | one ha _ e' => exact fun hw => hcl _ ha _ e' hw
      | trans _ _ ih1 ih2 => exact fun hw => ih1 (ih2 hw)
    rcases hor with hR | ⟨y, hy, hRy, hxy⟩
    · exact hroot x hx (by rw [e]; exact hR)
    · exact back x y hxy (hroot y hy hRy)

/-- **Bridge to V6-M15 `affected_iff_desc`** (single excision `d`): the cone of the single
root `d` is `d` itself (if admitted) plus every transitive descendant of the record `d`. -/
theorem single_root_affected_iff_desc {L : Ledger} (h : Built L) (d : Nat) (i : Nat) :
    cone (fun j => j == d) L i = true ↔
      ∃ x ∈ L, x.id = i ∧ (i = d ∨ ∃ y ∈ L, y.id = d ∧ Anc L x y) := by
  rw [cone_eq_transitive_ancestry h]
  constructor
  · rintro ⟨x, hx, e, hor⟩
    refine ⟨x, hx, e, ?_⟩
    rcases hor with hR | ⟨y, hy, hRy, hxy⟩
    · exact Or.inl (by simpa using hR)
    · exact Or.inr ⟨y, hy, by simpa using hRy, hxy⟩
  · rintro ⟨x, hx, e, hor⟩
    refine ⟨x, hx, e, ?_⟩
    rcases hor with hR | ⟨y, hy, hRy, hxy⟩
    · exact Or.inl (by simp [hR])
    · exact Or.inr ⟨y, hy, by simp [hRy], hxy⟩

/-! ## 3. Masked creation-order replay, cold rebuild, hot cone repair, publication -/

section Replay

variable {α : Type}

def upd (m : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else m j

/-- One creation-order step: recompute record `r` iff the mask selects its id. -/
def stepR (rd : Rec → List Nat) (c : Nat → Bool) (g : Nat → List α → α) (r : Rec)
    (m : Nat → α) : Nat → α :=
  if c r.id then upd m r.id (g r.id ((rd r).map m)) else m

/-- Masked re-derivation in creation order (cost = number of masked records). -/
def replay (rd : Rec → List Nat) (c : Nat → Bool) (g : Nat → List α → α) :
    Ledger → (Nat → α) → Nat → α
  | [], m => m
  | r :: rs, m => replay rd c g rs (stepR rd c g r m)

/-- Cold rebuild: re-derive every record over the authenticated reads. -/
def cold (g : Nat → List α → α) (L : Ledger) (m : Nat → α) : Nat → α :=
  replay Rec.deps (fun _ => true) g L m

/-- Hot surgical repair: start from the archived `D_serve` image (`cold f`) and recompute
only the cone of the roots `R` with the repaired skills `g`. -/
def hot (R : Nat → Bool) (f g : Nat → List α → α) (L : Ledger) (m : Nat → α) : Nat → α :=
  replay Rec.deps (cone R L) g L (cold f L m)

/-- Atomic publication: one swap of every masked row from the staged image. -/
def publish (mask : Nat → Bool) (stage serve : Nat → α) : Nat → α :=
  fun j => if mask j then stage j else serve j

theorem stepR_off (rd : Rec → List Nat) (c : Nat → Bool) (g : Nat → List α → α) (r : Rec)
    (m : Nat → α) {j : Nat} (hj : j ≠ r.id) : stepR rd c g r m j = m j := by
  cases hc : c r.id <;> simp [stepR, upd, hc, hj]

theorem stepR_at_on (rd : Rec → List Nat) (c : Nat → Bool) (g : Nat → List α → α) (r : Rec)
    (m : Nat → α) (hc : c r.id = true) : stepR rd c g r m r.id = g r.id ((rd r).map m) := by
  simp [stepR, upd, hc]

theorem stepR_at_off (rd : Rec → List Nat) (c : Nat → Bool) (g : Nat → List α → α) (r : Rec)
    (m : Nat → α) (hc : c r.id = false) : stepR rd c g r m r.id = m r.id := by
  simp [stepR, hc]

theorem stepR_mask_off (rd : Rec → List Nat) (c : Nat → Bool) (g : Nat → List α → α)
    (r : Rec) (m : Nat → α) {j : Nat} (hj : c j = false) : stepR rd c g r m j = m j := by
  by_cases e : j = r.id
  · rw [e] at hj ⊢
    exact stepR_at_off rd c g r m hj
  · exact stepR_off rd c g r m e

theorem replay_append (rd : Rec → List Nat) (c : Nat → Bool) (g : Nat → List α → α) :
    ∀ (L₁ L₂ : Ledger) (m : Nat → α),
      replay rd c g (L₁ ++ L₂) m = replay rd c g L₂ (replay rd c g L₁ m)
  | [], _, _ => rfl
  | r :: rs, L₂, m => by
    simp only [List.cons_append, replay]
    exact replay_append rd c g rs L₂ _

/-- Unmasked rows are never written (bit-for-bit untouched). -/
theorem replay_mask_off (rd : Rec → List Nat) (c : Nat → Bool) (g : Nat → List α → α)
    {j : Nat} (hj : c j = false) : ∀ (L : Ledger) (m : Nat → α), replay rd c g L m j = m j
  | [], _ => rfl
  | r :: rs, m => by
    simp only [replay]
    rw [replay_mask_off rd c g hj rs, stepR_mask_off rd c g r m hj]

/-- Ids absent from the ledger are never written. -/
theorem replay_not_id (rd : Rec → List Nat) (c : Nat → Bool) (g : Nat → List α → α)
    {j : Nat} : ∀ (L : Ledger) (m : Nat → α), (∀ x ∈ L, x.id ≠ j) → replay rd c g L m j = m j
  | [], _, _ => rfl
  | r :: rs, m, hj => by
    simp only [replay]
    rw [replay_not_id rd c g rs _ (fun x hx => hj x (List.mem_cons_of_mem _ hx)),
      stepR_off rd c g r m (fun e => hj r (by simp) e.symm)]

/-- **Fixpoint equation.** On a `Built` ledger, a masked record's final value is its skill
applied to the FINAL values of its authenticated reads. -/
theorem replay_fix {L : Ledger} (h : Built L) (c : Nat → Bool) (g : Nat → List α → α)
    (m : Nat → α) :
    ∀ x ∈ L, c x.id = true →
      replay Rec.deps c g L m x.id = g x.id (x.deps.map (replay Rec.deps c g L m)) := by
  induction h with
  | nil => intro x hx; simp at hx
  | @snoc L r hL hr ih =>
    obtain ⟨hfr, hdep, _⟩ := admitRec_spec hr
    have hsnoc : replay Rec.deps c g (L ++ [r]) m =
        stepR Rec.deps c g r (replay Rec.deps c g L m) := by
      rw [replay_append]
      rfl
    intro x hx hcx
    rw [hsnoc]
    rcases List.mem_append.mp hx with hx | hx
    · rw [stepR_off _ _ _ _ _ (hfr x hx), ih x hx hcx]
      congr 1
      apply List.map_congr_left
      intro p hp
      obtain ⟨q, hq, e⟩ := deps_resolve hL x hx p hp
      have hp' : p ≠ r.id := by rw [← e]; exact hfr q hq
      rw [stepR_off _ _ _ _ _ hp']
    · have hxr : x = r := List.mem_singleton.mp hx
      rw [hxr] at hcx ⊢
      rw [stepR_at_on _ _ _ _ _ hcx]
      congr 1
      apply List.map_congr_left
      intro p hp
      obtain ⟨q, hq, e, _⟩ := hdep p hp
      have hp' : p ≠ r.id := by rw [← e]; exact hfr q hq
      rw [stepR_off _ _ _ _ _ hp']

theorem cold_fix {L : Ledger} (h : Built L) (g : Nat → List α → α) (m : Nat → α)
    (x : Rec) (hx : x ∈ L) : cold g L m x.id = g x.id (x.deps.map (cold g L m)) :=
  replay_fix h (fun _ => true) g m x hx rfl

theorem hot_fix {L : Ledger} (h : Built L) (R : Nat → Bool) (f g : Nat → List α → α)
    (m : Nat → α) (x : Rec) (hx : x ∈ L) (hc : cone R L x.id = true) :
    hot R f g L m x.id = g x.id (x.deps.map (hot R f g L m)) :=
  replay_fix h (cone R L) g (cold f L m) x hx hc

/-- **Surgical locality** (any number of roots, any read relation, any common mask,
values of any type). Outside the cone of `R`, re-deriving with `f` and with `g`
(which agree off `R`) gives identical values. -/
theorem surgical (R : Nat → Bool) (rd : Rec → List Nat) (c : Nat → Bool)
    (f g : Nat → List α → α) (hfg : ∀ i, R i = false → f i = g i) :
    ∀ (L : Ledger) (m m' : Nat → α) (k : Nat → Bool), (∀ j, k j = false → m j = m' j) →
      ∀ j, coneR R rd L k j = false → replay rd c f L m j = replay rd c g L m' j := by
  intro L
  induction L with
  | nil => intro m m' k hk j hj; exact hk j hj
  | cons r rs ih =>
    intro m m' k hk j hj
    simp only [coneR] at hj
    simp only [replay]
    apply ih _ _ _ _ j hj
    intro j' hj'
    simp only [coneStep, Bool.or_eq_false_iff] at hj'
    obtain ⟨hcond, hk'⟩ := hj'
    by_cases hjr : j' = r.id
    · rw [hjr, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff] at hcond
      obtain ⟨hR, hany⟩ := hcond
      rw [hjr]
      cases hcr : c r.id
      · rw [stepR_at_off _ _ _ _ _ hcr, stepR_at_off _ _ _ _ _ hcr]
        rw [hjr] at hk'
        exact hk r.id hk'
      · rw [stepR_at_on _ _ _ _ _ hcr, stepR_at_on _ _ _ _ _ hcr]
        rw [hfg r.id hR]
        congr 1
        apply List.map_congr_left
        intro p hp
        apply hk
        cases hkp : k p
        · rfl
        · have h3 := List.any_eq_true.mpr ⟨p, hp, hkp⟩
          rw [hany] at h3
          exact absurd h3 (by decide)
    · rw [stepR_off _ _ _ _ _ hjr, stepR_off _ _ _ _ _ hjr]
      exact hk j' hk'

/-- `Hot == Cold`: the hot cone repair equals the full cold rebuild (`DelSHA == 0`). -/
theorem hot_eq_cold {L : Ledger} (h : Built L) (R : Nat → Bool) (f g : Nat → List α → α)
    (hfg : ∀ i, R i = false → f i = g i) (m : Nat → α) : hot R f g L m = cold g L m := by
  have off : ∀ j, cone R L j = false → hot R f g L m j = cold g L m j := by
    intro j hj
    have e1 : hot R f g L m j = cold f L m j := replay_mask_off _ _ _ hj L _
    rw [e1]
    exact surgical R Rec.deps (fun _ => true) f g hfg L m m (fun _ => false)
      (fun _ _ => rfl) j hj
  have onL : ∀ x ∈ L, hot R f g L m x.id = cold g L m x.id := by
    refine epoch_induction (fun x => hot R f g L m x.id = cold g L m x.id) ?_
    intro x hx ih
    cases hc : cone R L x.id
    · exact off _ hc
    · rw [hot_fix h R f g m x hx hc, cold_fix h g m x hx]
      congr 1
      apply List.map_congr_left
      intro p hp
      obtain ⟨q, hq, e, hlt⟩ := built_deps_lt h x hx p hp
      rw [← e]
      exact ih q hq hlt
  funext j
  cases hc : cone R L j
  · exact off j hc
  · obtain ⟨x, hx, e⟩ := cone_ids h R hc
    rw [← e]
    exact onL x hx

/-- **Atomic cone publication == cold rebuild.** Staging the hot cone repair and swapping
exactly the cone rows of the serving archive in one step yields the full cold rebuild
(`DelSHA == 0`, zero surviving poisoned descendants). Moreover the staged image already
equals the serving archive off the cone, so swapping the whole image is equivalent. -/
theorem published_cone_repair_eq_cold {L : Ledger} (h : Built L) (R : Nat → Bool)
    (f g : Nat → List α → α) (hfg : ∀ i, R i = false → f i = g i) (m : Nat → α) :
    publish (cone R L) (hot R f g L m) (cold f L m) = cold g L m ∧
      publish (cone R L) (hot R f g L m) (cold f L m) = hot R f g L m ∧
      (∀ j, cone R L j = false → hot R f g L m j = cold f L m j) := by
  have hc := hot_eq_cold h R f g hfg m
  have off : ∀ j, cone R L j = false → hot R f g L m j = cold f L m j :=
    fun j hj => replay_mask_off _ _ _ hj L _
  have hpub : publish (cone R L) (hot R f g L m) (cold f L m) = hot R f g L m := by
    funext j
    cases hj : cone R L j
    · simp [publish, hj, off j hj]
    · simp [publish, hj]
  exact ⟨hpub.trans hc, hpub, off⟩

/-- **Every non-descendant stays bit-for-bit untouched.** For any id that is neither a
root record nor a transitive reader of a root, the staged repair, the published image and
the cold rebuild all carry exactly the archived value (`0.0` drift), for any value type. -/
theorem non_descendants_bit_identical {L : Ledger} (h : Built L) (R : Nat → Bool)
    (f g : Nat → List α → α) (hfg : ∀ i, R i = false → f i = g i) (m : Nat → α) :
    ∀ i, ¬ InCone R L i →
      hot R f g L m i = cold f L m i ∧ cold g L m i = cold f L m i ∧
        publish (cone R L) (hot R f g L m) (cold f L m) i = cold f L m i := by
  intro i hi
  have hc : cone R L i = false := by
    cases e : cone R L i
    · rfl
    · exact absurd ((cone_eq_transitive_ancestry h R i).mp e) hi
  refine ⟨replay_mask_off _ _ _ hc L _, ?_, ?_⟩
  · exact (surgical R Rec.deps (fun _ => true) f g hfg L m m (fun _ => false)
      (fun _ _ => rfl) i hc).symm
  · simp [publish, hc]

/-- Record-level form: a non-root record with no root ancestor is untouched. -/
theorem non_descendant_record {L : Ledger} (h : Built L) (R : Nat → Bool)
    (f g : Nat → List α → α) (hfg : ∀ i, R i = false → f i = g i) (m : Nat → α)
    (x : Rec) (hx : x ∈ L) (hR : R x.id = false)
    (hnd : ¬ ∃ y ∈ L, R y.id = true ∧ Anc L x y) :
    hot R f g L m x.id = cold f L m x.id ∧ cold g L m x.id = cold f L m x.id := by
  have hi : ¬ InCone R L x.id := by
    rintro ⟨x', hx', e, hor⟩
    have hxx : x' = x := ids_unique h x' hx' x hx e
    rcases hor with hR' | ⟨y, hy, hRy, hxy⟩
    · rw [hR] at hR'; exact absurd hR' (by decide)
    · rw [hxx] at hxy; exact hnd ⟨y, hy, hRy, hxy⟩
  have := non_descendants_bit_identical h R f g hfg m x.id hi
  exact ⟨this.1, this.2.1⟩

theorem upd_comm (m : Nat → α) {a b : Nat} (hab : a ≠ b) (u v : α) :
    upd (upd m a u) b v = upd (upd m b v) a u := by
  funext j
  simp only [upd]
  by_cases ha : j = a <;> by_cases hb : j = b <;> simp_all

/-- **`k!` order invariance.** Two causally independent records commute, for every mask
(cold rebuild and hot repair alike). -/
theorem replay_swap (rd : Rec → List Nat) (c : Nat → Bool) (g : Nat → List α → α)
    (a b : Rec) (rs : Ledger) (m : Nat → α) (hab : a.id ≠ b.id) (ha : a.id ∉ rd b)
    (hb : b.id ∉ rd a) :
    replay rd c g (a :: b :: rs) m = replay rd c g (b :: a :: rs) m := by
  have e1 : ∀ m' : Nat → α, (rd b).map (stepR rd c g a m') = (rd b).map m' := by
    intro m'
    apply List.map_congr_left
    intro p hp
    exact stepR_off rd c g a m' (fun e => ha (e ▸ hp))
  have e2 : ∀ m' : Nat → α, (rd a).map (stepR rd c g b m') = (rd a).map m' := by
    intro m'
    apply List.map_congr_left
    intro p hp
    exact stepR_off rd c g b m' (fun e => hb (e ▸ hp))
  have comm : stepR rd c g b (stepR rd c g a m) = stepR rd c g a (stepR rd c g b m) := by
    funext j
    by_cases hja : j = a.id
    · have hjb : j ≠ b.id := by rw [hja]; exact hab
      rw [stepR_off _ _ _ _ _ hjb, hja]
      cases hca : c a.id
      · rw [stepR_at_off _ _ _ _ _ hca, stepR_at_off _ _ _ _ _ hca, stepR_off _ _ _ _ _ hab]
      · rw [stepR_at_on _ _ _ _ _ hca, stepR_at_on _ _ _ _ _ hca, e2]
    · by_cases hjb : j = b.id
      · rw [stepR_off _ _ _ _ _ hja, hjb]
        cases hcb : c b.id
        · rw [stepR_at_off _ _ _ _ _ hcb, stepR_at_off _ _ _ _ _ hcb,
            stepR_off _ _ _ _ _ (Ne.symm hab)]
        · rw [stepR_at_on _ _ _ _ _ hcb, stepR_at_on _ _ _ _ _ hcb, e1]
      · rw [stepR_off _ _ _ _ _ hja, stepR_off _ _ _ _ _ hjb, stepR_off _ _ _ _ _ hja,
          stepR_off _ _ _ _ _ hjb]
  simp only [replay]
  rw [comm]

end Replay

theorem any_congr_mem {l : List Nat} {p q : Nat → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- `k!` order invariance of the quarantine pass for independent siblings. -/
theorem coneR_swap (R : Nat → Bool) (rd : Rec → List Nat) (a b : Rec) (rs : Ledger)
    (c : Nat → Bool) (ha : a.id ∉ rd b) (hb : b.id ∉ rd a) :
    coneR R rd (a :: b :: rs) c = coneR R rd (b :: a :: rs) c := by
  have e1 : (rd b).any (coneStep R rd a c) = (rd b).any c := by
    apply any_congr_mem
    intro p hp
    have : p ≠ a.id := fun e => ha (e ▸ hp)
    simp [coneStep, this]
  have e2 : (rd a).any (coneStep R rd b c) = (rd a).any c := by
    apply any_congr_mem
    intro p hp
    have : p ≠ b.id := fun e => hb (e ▸ hp)
    simp [coneStep, this]
  simp only [coneR]
  congr 1
  funext j
  show ((j == b.id && (R b.id || (rd b).any (coneStep R rd a c))) || coneStep R rd a c j) =
    ((j == a.id && (R a.id || (rd a).any (coneStep R rd b c))) || coneStep R rd b c j)
  rw [e1, e2]
  simp only [coneStep]
  cases (j == a.id && (R a.id || (rd a).any c)) <;>
    cases (j == b.id && (R b.id || (rd b).any c)) <;> simp

/-! ## 4. `Upper == Lower`: minimal repair work -/

/-- Monotone-OR poison semantics: a root carries the bit `b`, every other skill ORs its reads. -/
def orSkill (R : Nat → Bool) (b : Bool) (i : Nat) (xs : List Bool) : Bool :=
  if R i then b else xs.any (fun z => z)

theorem orSkill_agree (R : Nat → Bool) :
    ∀ i, R i = false → orSkill R false i = orSkill R true i := by
  intro i hi
  funext xs
  simp [orSkill, hi]

theorem replay_or_false (R : Nat → Bool) (rd : Rec → List Nat) (c : Nat → Bool) :
    ∀ L : Ledger, replay rd c (orSkill R false) L (fun _ => false) = fun _ => false
  | [] => rfl
  | r :: rs => by
    have hs : stepR rd c (orSkill R false) r (fun _ => false) = fun _ => false := by
      funext j
      cases hc : c r.id <;> simp [stepR, upd, orSkill, hc]
    simp only [replay]
    rw [hs]
    exact replay_or_false R rd c rs

/-- The OR realization lights up EVERY cone member (worst-case tightness of the cone). -/
theorem or_true_on_cone {L : Ledger} (h : Built L) (R : Nat → Bool) :
    ∀ x ∈ L, cone R L x.id = true → cold (orSkill R true) L (fun _ => false) x.id = true := by
  refine epoch_induction
    (fun x => cone R L x.id = true → cold (orSkill R true) L (fun _ => false) x.id = true) ?_
  intro x hx ih hc
  rw [cold_fix h _ _ x hx]
  cases hR : R x.id
  · simp only [orSkill, hR, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨x', hx', e, hor⟩ := (cone_eq_transitive_ancestry h R x.id).mp hc
    have hxx : x' = x := ids_unique h x' hx' x hx e
    rcases hor with hR' | ⟨y, hy, hRy, hxy⟩
    · rw [hR] at hR'; exact absurd hR' (by decide)
    · rw [hxx] at hxy
      obtain ⟨b, hb, eb, hor2⟩ := anc_head hxy
      have hcb : cone R L b.id = true := by
        apply (cone_eq_transitive_ancestry h R b.id).mpr
        rcases hor2 with hby | hby
        · exact ⟨b, hb, rfl, Or.inl (by rw [hby]; exact hRy)⟩
        · exact ⟨b, hb, rfl, Or.inr ⟨y, hy, hRy, hby⟩⟩
      have hlt : b.epoch < x.epoch := dep_epoch_lt h x hx b hb eb
      have hv := ih b hb hlt hcb
      exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨b.id, eb, rfl⟩, hv⟩
  · simp [orSkill, hR]

/-- A recompute mask is **universally safe** if, for every skill semantics agreeing off the
roots (Boolean poison bits suffice), recomputing exactly the masked records over the
archive reproduces the cold rebuild. -/
def Safe (L : Ledger) (R : Nat → Bool) (W : Nat → Bool) : Prop :=
  ∀ (f g : Nat → List Bool → Bool), (∀ i, R i = false → f i = g i) →
    ∀ m : Nat → Bool, replay Rec.deps W g L (cold f L m) = cold g L m

/-- Weighted recompute work of a mask (the evaluations `replay` performs). -/
def work (w : Nat → Nat) (c : Nat → Bool) : Ledger → Nat
  | [] => 0
  | r :: rs => (if c r.id then w r.id else 0) + work w c rs

theorem work_mono (w : Nat → Nat) {c₁ c₂ : Nat → Bool} :
    ∀ L : Ledger, (∀ x ∈ L, c₁ x.id = true → c₂ x.id = true) → work w c₁ L ≤ work w c₂ L
  | [], _ => Nat.le_refl _
  | r :: rs, hsub => by
    have ih := work_mono w rs (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    have hr := hsub r (by simp)
    simp only [work]
    cases h1 : c₁ r.id
    · cases h2 : c₂ r.id <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · rw [hr h1]
      simp only [↓reduceIte]
      omega

/-- **Multi-root minimal repair work (`Upper == Lower`).** On a `Built` ledger:
(1) the cone is a universally safe recompute mask (upper bound);
(2) every universally safe mask recomputes every cone record (lower bound);
(3) hence the cone's weighted work is the exact minimum over safe masks, for ANY weights;
(4) and it never exceeds the full cold rebuild. -/
theorem multi_root_cone_work_minimal {L : Ledger} (h : Built L) (R : Nat → Bool)
    (w : Nat → Nat) :
    Safe L R (cone R L) ∧
      (∀ W, Safe L R W → ∀ x ∈ L, cone R L x.id = true → W x.id = true) ∧
      (∀ W, Safe L R W → work w (cone R L) L ≤ work w W L) ∧
      work w (cone R L) L ≤ work w (fun _ => true) L := by
  have upper : Safe L R (cone R L) := fun f g hfg m => hot_eq_cold h R f g hfg m
  have lower : ∀ W, Safe L R W → ∀ x ∈ L, cone R L x.id = true → W x.id = true := by
    intro W hW x hx hc
    cases hWx : W x.id
    · exfalso
      have e := congrFun (hW (orSkill R false) (orSkill R true) (orSkill_agree R)
        (fun _ => false)) x.id
      rw [replay_mask_off _ _ _ hWx] at e
      have e0 : cold (orSkill R false) L (fun _ => false) x.id = false := by
        show replay Rec.deps (fun _ => true) (orSkill R false) L (fun _ => false) x.id = false
        rw [replay_or_false]
      rw [e0, or_true_on_cone h R x hx hc] at e
      exact absurd e (by decide)
    · rfl
  exact ⟨upper, lower, fun W hW => work_mono w L (lower W hW),
    work_mono w L (fun _ _ _ => rfl)⟩

/-! ## 5. Concrete nontrivial realizability witnesses -/

/-- Two Day-1 roots (0, 1), a join (4), an unrelated branch (5 → 6) and a shared
descendant (7) that reads both the poisoned join and the clean branch. -/
def twoRootL : Ledger :=
  [⟨0, 0, []⟩, ⟨1, 1, []⟩, ⟨2, 2, [0]⟩, ⟨3, 3, [1]⟩, ⟨4, 4, [2, 3]⟩, ⟨5, 5, []⟩,
    ⟨6, 6, [5]⟩, ⟨7, 7, [4, 6]⟩]

def twoR (i : Nat) : Bool := i == 0 || i == 1

def sumI (xs : List Int) : Int := xs.foldl (· + ·) 0

/-- Day-1 poisoned content on both roots. -/
def fPoison (i : Nat) (xs : List Int) : Int := sumI xs + (if twoR i then 100 else 1)

/-- Repaired content on both roots. -/
def fClean (i : Nat) (xs : List Int) : Int := sumI xs + (if twoR i then 0 else 1)

def zeroV : Nat → Int := fun _ => 0

def snap8 (m : Nat → Int) : List Int := [m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7]

theorem twoRoot_built : Built twoRootL := verify_sound (by decide)

theorem fPoison_agree : ∀ i, twoR i = false → fPoison i = fClean i := by
  intro i hi
  funext xs
  simp [fPoison, fClean, hi]

/-- **Witness 1.** Cone = {0,1,2,3,4,7}; every cone member really changes (tight), the
non-descendants 5, 6 do not; hot repair = cold rebuild; 6 recomputations instead of 8. -/
theorem two_root_witness :
    (List.range 8).map (cone twoR twoRootL) =
        [true, true, true, true, true, false, false, true] ∧
      snap8 (cold fPoison twoRootL zeroV) = [100, 100, 101, 101, 203, 1, 2, 206] ∧
      snap8 (cold fClean twoRootL zeroV) = [0, 0, 1, 1, 3, 1, 2, 6] ∧
      snap8 (hot twoR fPoison fClean twoRootL zeroV) = snap8 (cold fClean twoRootL zeroV) ∧
      work (fun _ => 1) (cone twoR twoRootL) twoRootL = 6 ∧
      work (fun _ => 1) (fun _ => true) twoRootL = 8 := by
  decide

/-- **Witness 2.** The ancestry side is inhabited: 7 transitively reads root 0 through the
join, so `InCone` holds and agrees with the computed cone; 6 has no root ancestor. -/
theorem two_root_ancestry_witness :
    Anc twoRootL ⟨7, 7, [4, 6]⟩ ⟨0, 0, []⟩ ∧ InCone twoR twoRootL 7 ∧
      cone twoR twoRootL 7 = true ∧ ¬ InCone twoR twoRootL 6 := by
  have a74 : Anc twoRootL ⟨7, 7, [4, 6]⟩ ⟨4, 4, [2, 3]⟩ :=
    Anc.one (by decide) (by decide) (by decide)
  have a42 : Anc twoRootL ⟨4, 4, [2, 3]⟩ ⟨2, 2, [0]⟩ := Anc.one (by decide) (by decide) (by decide)
  have a20 : Anc twoRootL ⟨2, 2, [0]⟩ ⟨0, 0, []⟩ := Anc.one (by decide) (by decide) (by decide)
  have a70 := Anc.trans a74 (Anc.trans a42 a20)
  have hin : InCone twoR twoRootL 7 := ⟨_, by decide, rfl, Or.inr ⟨_, by decide, by decide, a70⟩⟩
  refine ⟨a70, hin, (cone_eq_transitive_ancestry twoRoot_built twoR 7).mpr hin, ?_⟩
  intro h6
  have := (cone_eq_transitive_ancestry twoRoot_built twoR 6).mpr h6
  exact absurd this (by decide)

/-- **Witness 3.** The OR poison realization used in the lower bound is attained: its cold
rebuild lights exactly the computed cone. Re-ordering the independent siblings 2 and 3
leaves the cold rebuild unchanged (`k!`). -/
theorem or_realization_witness :
    (List.range 8).map (cold (orSkill twoR true) twoRootL (fun _ => false)) =
        (List.range 8).map (cone twoR twoRootL) ∧
      snap8 (cold fClean
          [⟨0, 0, []⟩, ⟨1, 1, []⟩, ⟨3, 3, [1]⟩, ⟨2, 2, [0]⟩, ⟨4, 4, [2, 3]⟩, ⟨5, 5, []⟩,
            ⟨6, 6, [5]⟩, ⟨7, 7, [4, 6]⟩] zeroV) =
        snap8 (cold fClean twoRootL zeroV) := by
  decide

/-! ## 6. Obstructions / countermodels -/

/-- A forward reference: record 1 reads skill 0, which is admitted only afterwards. -/
def fwdL : Ledger := [⟨1, 0, [0]⟩, ⟨0, 1, []⟩]

def root0 (i : Nat) : Bool := i == 0

/-- **Necessity of `Built`.** Without prefix/epoch admission the one-pass cone misses a
true transitive descendant of the root, so `cone_eq_transitive_ancestry` fails. -/
theorem forward_ref_breaks_ancestry :
    verifyLedger fwdL = false ∧ ¬ Built fwdL ∧ cone root0 fwdL 1 = false ∧
      InCone root0 fwdL 1 ∧ ¬ (∀ i, cone root0 fwdL i = true ↔ InCone root0 fwdL i) := by
  have hin : InCone root0 fwdL 1 :=
    ⟨⟨1, 0, [0]⟩, by decide, rfl,
      Or.inr ⟨⟨0, 1, []⟩, by decide, rfl, Anc.one (by decide) (by decide) (by decide)⟩⟩
  have hcone : cone root0 fwdL 1 = false := by decide
  refine ⟨by decide, ?_, hcone, hin, ?_⟩
  · intro hb
    have := dep_epoch_lt hb ⟨1, 0, [0]⟩ (by decide) ⟨0, 1, []⟩ (by decide) (by decide)
    exact absurd this (by decide)
  · intro hall
    have := (hall 1).mpr hin
    rw [hcone] at this
    exact absurd this (by decide)

/-- The cone minus the join record 4. -/
def skipMask (i : Nat) : Bool := cone twoR twoRootL i && i != 4

/-- **Necessity of recomputing the whole cone.** Skipping one interior descendant leaves
poison at that record AND at its downstream reader 7, and the mask is not safe. -/
theorem skip_descendant_breaks :
    replay Rec.deps skipMask fClean twoRootL (cold fPoison twoRootL zeroV) 4 = 203 ∧
      cold fClean twoRootL zeroV 4 = 3 ∧
      replay Rec.deps skipMask fClean twoRootL (cold fPoison twoRootL zeroV) 7 ≠
        cold fClean twoRootL zeroV 7 ∧
      ¬ Safe twoRootL twoR skipMask := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro hs
  have := (multi_root_cone_work_minimal twoRoot_built twoR (fun _ => 1)).2.1 skipMask hs
    ⟨4, 4, [2, 3]⟩ (by decide) (by decide)
  exact absurd this (by decide)

/-- Skill 5 really reads root 0, but the ledger logs `deps = []` (unauthenticated read). -/
def offRd (r : Rec) : List Nat := if r.id = 5 then [0] else r.deps

/-- **Necessity of authenticated reads.** If the true read relation differs from the
logged one, the logged cone leaves a poisoned non-logged descendant in place. -/
theorem offledger_read_breaks :
    cone twoR twoRootL 5 = false ∧
      replay offRd (cone twoR twoRootL) fClean twoRootL
          (replay offRd (fun _ => true) fPoison twoRootL zeroV) 5 = 101 ∧
      replay offRd (fun _ => true) fClean twoRootL zeroV 5 = 1 ∧
      coneR twoR offRd twoRootL (fun _ => false) 5 = true := by
  decide

end Jubilee.V7.M35

-- AXIOM-AUDIT
#print axioms Jubilee.V7.M35.admitRec_spec
#print axioms Jubilee.V7.M35.deps_resolve
#print axioms Jubilee.V7.M35.dep_epoch_lt
#print axioms Jubilee.V7.M35.built_deps_lt
#print axioms Jubilee.V7.M35.ids_unique
#print axioms Jubilee.V7.M35.epoch_induction
#print axioms Jubilee.V7.M35.anc_mono
#print axioms Jubilee.V7.M35.anc_head
#print axioms Jubilee.V7.M35.anc_epoch_lt
#print axioms Jubilee.V7.M35.acyclic
#print axioms Jubilee.V7.M35.old_edge_old
#print axioms Jubilee.V7.M35.new_edge_old
#print axioms Jubilee.V7.M35.anc_restrict
#print axioms Jubilee.V7.M35.checkFrom_sound
#print axioms Jubilee.V7.M35.verify_sound
#print axioms Jubilee.V7.M35.coneR_append
#print axioms Jubilee.V7.M35.cone_snoc
#print axioms Jubilee.V7.M35.cone_eq_transitive_ancestry
#print axioms Jubilee.V7.M35.cone_ids
#print axioms Jubilee.V7.M35.cone_least_closed
#print axioms Jubilee.V7.M35.single_root_affected_iff_desc
#print axioms Jubilee.V7.M35.stepR_off
#print axioms Jubilee.V7.M35.stepR_at_on
#print axioms Jubilee.V7.M35.stepR_at_off
#print axioms Jubilee.V7.M35.stepR_mask_off
#print axioms Jubilee.V7.M35.replay_append
#print axioms Jubilee.V7.M35.replay_mask_off
#print axioms Jubilee.V7.M35.replay_not_id
#print axioms Jubilee.V7.M35.replay_fix
#print axioms Jubilee.V7.M35.cold_fix
#print axioms Jubilee.V7.M35.hot_fix
#print axioms Jubilee.V7.M35.surgical
#print axioms Jubilee.V7.M35.hot_eq_cold
#print axioms Jubilee.V7.M35.published_cone_repair_eq_cold
#print axioms Jubilee.V7.M35.non_descendants_bit_identical
#print axioms Jubilee.V7.M35.non_descendant_record
#print axioms Jubilee.V7.M35.upd_comm
#print axioms Jubilee.V7.M35.replay_swap
#print axioms Jubilee.V7.M35.any_congr_mem
#print axioms Jubilee.V7.M35.coneR_swap
#print axioms Jubilee.V7.M35.orSkill_agree
#print axioms Jubilee.V7.M35.replay_or_false
#print axioms Jubilee.V7.M35.or_true_on_cone
#print axioms Jubilee.V7.M35.work_mono
#print axioms Jubilee.V7.M35.multi_root_cone_work_minimal
#print axioms Jubilee.V7.M35.twoRoot_built
#print axioms Jubilee.V7.M35.fPoison_agree
#print axioms Jubilee.V7.M35.two_root_witness
#print axioms Jubilee.V7.M35.two_root_ancestry_witness
#print axioms Jubilee.V7.M35.or_realization_witness
#print axioms Jubilee.V7.M35.forward_ref_breaks_ancestry
#print axioms Jubilee.V7.M35.skip_descendant_breaks
#print axioms Jubilee.V7.M35.offledger_read_breaks
