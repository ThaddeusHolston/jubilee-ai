/-
  V8M01RevCLUniversalEndpoints.lean
  Jubilee AI v8.0 (Operation Omega Optimality), Stage-2 miner V8-M01, pillar O1.
  Backend: pure `Init` (no Mathlib), Lean 4.36.0, standalone, `-DwarningAsError=true`.
  Zero escape hatches and zero custom axioms (audited token list in REPORT.md).
  `#print axioms` on the key theorems lists only
  `propext`, `Classical.choice` and `Quot.sound` (or a subset).

  [PROVED] Scope.  Fix an operation alphabet `Op`, an observation type `O` and ONE observable
  contract `f : List Op → O`.  `Obj f` is the category RevCL_f of pointed deterministic
  realizations of `f`; morphisms preserve the base point, every operation and every query.
    * `free f` (free audit log, D_audit^free) is initial in ALL of `Obj f` (no reachability).
    * `minimal f` (Myhill-Nerode residual quotient, D_serve^min) is terminal among REACHABLE
      objects; the terminal map is surjective and its kernel is exactly future-equivalence.
    * For reachable `M` and any `N`: a morphism `M → N` exists iff the run-kernel of `M`
      refines the run-kernel of `N`; it is then unique, and surjective when `N` is reachable.
      Canonical factorization  free ↠ M ↠ N ↠ min  commutes.
    * Countermodels: reachability is necessary (a junk fixed state: its kernel refines the
      Nerode kernel, yet no morphism to `minimal` exists); a fixed contract is necessary (no
      state map can cross two different contracts); the serve quotient can be strictly coarser
      than a reachable realization (2-bit counter, and then no morphism min → counter); the
      live view alone cannot realize a sticky contract (tombstones are forced).
    * Contract layer: a `Policy` (sticky C*, k! order invariance over enroll blocks) transfers
      to every realization; Hot == Cold holds as equality of served observations and of
      canonical serve images.
  [SCOPE] Byte-level hashing (DelSHA) is NOT modeled in Lean; it is checked in `verify.py`
  (EMPIRICAL CPU).  `MaxwellCore` mirrors only the root/step/serve shape of the v7
  `Maxwell.Machine` interface; it is NOT imported, so the bridge is to that interface shape.
  Nothing here concerns cost, throughput or physical layout.
-/

set_option autoImplicit false

namespace V8M01

/-! ## 1. The category RevCL_f of realizations of a fixed contract -/

section RevCL
variable {Op O : Type} {f : List Op → O}

/-- A pointed deterministic realization of the contract `f`. -/
structure Obj (Op O : Type) (f : List Op → O) where
  St : Type
  init : St
  act : St → Op → St
  obs : St → O
  realizes : ∀ l : List Op, obs (l.foldl act init) = f l

def Obj.run (M : Obj Op O f) (l : List Op) : M.St := l.foldl M.act M.init

theorem Obj.run_snoc (M : Obj Op O f) (l : List Op) (op : Op) :
    M.run (l ++ [op]) = M.act (M.run l) op := by
  unfold Obj.run
  rw [List.foldl_append]
  rfl

/-- Morphisms of RevCL_f: base point, operation and query preserving state maps. -/
structure Hom (M N : Obj Op O f) where
  map : M.St → N.St
  map_init : map M.init = N.init
  map_act : ∀ s op, map (M.act s op) = N.act (map s) op
  map_obs : ∀ s, N.obs (map s) = M.obs s

theorem Hom.ext' {M N : Obj Op O f} (g h : Hom M N) (e : ∀ s, g.map s = h.map s) : g = h := by
  obtain ⟨gm, _, _, _⟩ := g
  obtain ⟨hm, _, _, _⟩ := h
  have hg : gm = hm := funext fun s => e s
  subst hg
  rfl

def Hom.id (M : Obj Op O f) : Hom M M :=
  ⟨fun s => s, rfl, fun _ _ => rfl, fun _ => rfl⟩

def Hom.comp {M N P : Obj Op O f} (g : Hom M N) (h : Hom N P) : Hom M P :=
  ⟨fun s => h.map (g.map s),
   by rw [g.map_init, h.map_init],
   by intro s op; rw [g.map_act, h.map_act],
   by intro s; rw [h.map_obs, g.map_obs]⟩

theorem Hom.comp_assoc {M N P Q : Obj Op O f} (g : Hom M N) (h : Hom N P) (k : Hom P Q) :
    (g.comp h).comp k = g.comp (h.comp k) := Hom.ext' _ _ fun _ => rfl

theorem Hom.id_comp {M N : Obj Op O f} (g : Hom M N) : (Hom.id M).comp g = g :=
  Hom.ext' _ _ fun _ => rfl

theorem Hom.comp_id {M N : Obj Op O f} (g : Hom M N) : g.comp (Hom.id N) = g :=
  Hom.ext' _ _ fun _ => rfl

theorem Hom.map_foldl {M N : Obj Op O f} (g : Hom M N) (l : List Op) (s : M.St) :
    g.map (l.foldl M.act s) = l.foldl N.act (g.map s) := by
  induction l generalizing s with
  | nil => rfl
  | cons op l ih =>
    show g.map (l.foldl M.act (M.act s op)) = l.foldl N.act (N.act (g.map s) op)
    rw [ih, g.map_act]

theorem Hom.map_run {M N : Obj Op O f} (g : Hom M N) (l : List Op) :
    g.map (M.run l) = N.run l := by
  unfold Obj.run
  rw [g.map_foldl, g.map_init]

/-- Surjectivity of a plain function. -/
def Surj {α β : Type} (m : α → β) : Prop := ∀ b, ∃ a, m a = b

/-- Existence and uniqueness of a morphism (stated without Mathlib's `∃!`). -/
def UniqueHom (M N : Obj Op O f) : Prop := Nonempty (Hom M N) ∧ ∀ g h : Hom M N, g = h

/-- Every state is reached by replaying some log from the base point. -/
def Reachable (M : Obj Op O f) : Prop := ∀ s, ∃ l, M.run l = s

/-! ### 1a. Initial object: the free audit log D_audit^free -/

theorem foldl_snoc_id (acc l : List Op) :
    l.foldl (fun x op => x ++ [op]) acc = acc ++ l := by
  induction l generalizing acc with
  | nil => simp
  | cons op l ih =>
    show l.foldl (fun x op => x ++ [op]) (acc ++ [op]) = acc ++ op :: l
    rw [ih]
    simp

def free (f : List Op → O) : Obj Op O f where
  St := List Op
  init := []
  act := fun x op => x ++ [op]
  obs := f
  realizes := by
    intro l
    show f (l.foldl (fun x op => x ++ [op]) []) = f l
    rw [foldl_snoc_id]
    rfl

theorem free_run (l : List Op) : (free f).run l = l := by
  show l.foldl (fun x op => x ++ [op]) [] = l
  rw [foldl_snoc_id]
  rfl

/-- The audit replay map `free f → M`. -/
def fromFree (M : Obj Op O f) : Hom (free f) M where
  map := M.run
  map_init := rfl
  map_act := by
    intro l op
    exact M.run_snoc l op
  map_obs := by
    intro l
    exact M.realizes l

theorem free_initial (M : Obj Op O f) (g : Hom (free f) M) : g = fromFree M :=
  Hom.ext' _ _ fun l => by
    exact (congrArg g.map (free_run l)).symm.trans (g.map_run l)

/-- [KEY, initiality] The free audit log has exactly one morphism into EVERY object of
    RevCL_f (reachable or not), namely the replay map `fromFree`. -/
theorem free_initial_unique (M : Obj Op O f) :
    UniqueHom (free f) M ∧ ∀ g : Hom (free f) M, g = fromFree M :=
  ⟨⟨⟨fromFree M⟩, fun g h => (free_initial M g).trans (free_initial M h).symm⟩, free_initial M⟩

/-- The replay map is onto exactly when the object is reachable. -/
theorem fromFree_surj_iff_reachable (M : Obj Op O f) : Surj (fromFree M).map ↔ Reachable M :=
  Iff.rfl

theorem free_reachable : Reachable (free f) := fun l => ⟨l, free_run l⟩

/-! ### 1b. Terminal object among reachable objects: D_serve^min -/

/-- Logs are Nerode-equivalent when no future suffix separates them. -/
def Nerode (f : List Op → O) (a b : List Op) : Prop := ∀ suf, f (a ++ suf) = f (b ++ suf)

theorem nerode_snoc {a b : List Op} (h : Nerode f a b) (op : Op) :
    Nerode f (a ++ [op]) (b ++ [op]) := by
  intro suf
  simp only [List.append_assoc, List.singleton_append]
  exact h (op :: suf)

def minAct (f : List Op → O) (q : Quot (Nerode f)) (op : Op) : Quot (Nerode f) :=
  Quot.lift (fun l => Quot.mk (Nerode f) (l ++ [op]))
    (fun _ _ h => Quot.sound (nerode_snoc h op)) q

def minObs (f : List Op → O) (q : Quot (Nerode f)) : O :=
  Quot.lift f (fun a b h => by
    have e := h []
    simp only [List.append_nil] at e
    exact e) q

theorem minAct_foldl (acc l : List Op) :
    l.foldl (minAct f) (Quot.mk (Nerode f) acc) = Quot.mk (Nerode f) (acc ++ l) := by
  induction l generalizing acc with
  | nil => simp
  | cons op l ih =>
    show l.foldl (minAct f) (Quot.mk (Nerode f) (acc ++ [op])) =
      Quot.mk (Nerode f) (acc ++ op :: l)
    rw [ih]
    simp

def minimal (f : List Op → O) : Obj Op O f where
  St := Quot (Nerode f)
  init := Quot.mk (Nerode f) []
  act := minAct f
  obs := minObs f
  realizes := by
    intro l
    show minObs f (l.foldl (minAct f) (Quot.mk (Nerode f) [])) = f l
    rw [minAct_foldl]
    rfl

theorem minimal_run (l : List Op) : (minimal f).run l = Quot.mk (Nerode f) l := by
  show l.foldl (minAct f) (Quot.mk (Nerode f) []) = Quot.mk (Nerode f) l
  rw [minAct_foldl]
  rfl

/-- Two logs have the same serve class iff they are Nerode-equivalent (no `Quot.exact`). -/
theorem minimal_mk_eq_iff (a b : List Op) :
    Quot.mk (Nerode f) a = Quot.mk (Nerode f) b ↔ Nerode f a b := by
  constructor
  · intro h suf
    have e := congrArg (fun q => minObs f (suf.foldl (minAct f) q)) h
    simp only [minAct_foldl] at e
    exact e
  · exact Quot.sound

theorem minimal_reachable : Reachable (minimal f) := by
  intro q
  induction q using Quot.ind with
  | mk l => exact ⟨l, minimal_run l⟩

/-- Two logs reaching the same state of ANY realization are Nerode-equivalent. -/
theorem nerode_of_run_eq (M : Obj Op O f) {a b : List Op} (h : M.run a = M.run b) :
    Nerode f a b := by
  intro suf
  rw [← M.realizes, ← M.realizes, List.foldl_append, List.foldl_append]
  exact congrArg (fun s => M.obs (suf.foldl M.act s)) h

/-- The serve reduction `M → minimal f` of a reachable realization. -/
noncomputable def toMin (M : Obj Op O f) (hr : Reachable M) : Hom M (minimal f) where
  map := fun s => Quot.mk (Nerode f) (Classical.choose (hr s))
  map_init := by
    show Quot.mk (Nerode f) _ = Quot.mk (Nerode f) []
    apply Quot.sound
    apply nerode_of_run_eq M
    rw [Classical.choose_spec (hr M.init)]
    rfl
  map_act := by
    intro s op
    show Quot.mk (Nerode f) (Classical.choose (hr (M.act s op))) =
      Quot.mk (Nerode f) (Classical.choose (hr s) ++ [op])
    apply Quot.sound
    apply nerode_of_run_eq M
    rw [Classical.choose_spec (hr (M.act s op)), M.run_snoc, Classical.choose_spec (hr s)]
  map_obs := by
    intro s
    show f (Classical.choose (hr s)) = M.obs s
    rw [← M.realizes]
    exact congrArg M.obs (Classical.choose_spec (hr s))

/-- Any two morphisms out of a reachable object coincide. -/
theorem homs_agree_reachable {M N : Obj Op O f} (hr : Reachable M) (g h : Hom M N) : g = h :=
  Hom.ext' _ _ fun s => by
    obtain ⟨l, rfl⟩ := hr s
    rw [g.map_run, h.map_run]

theorem minimal_terminal (M : Obj Op O f) (hr : Reachable M) (g : Hom M (minimal f)) :
    g = toMin M hr := homs_agree_reachable hr g _

theorem toMin_surjective (M : Obj Op O f) (hr : Reachable M) : Surj (toMin M hr).map := by
  intro q
  induction q using Quot.ind with
  | mk l => exact ⟨M.run l, by rw [Hom.map_run, minimal_run]⟩

/-- [KEY, terminality] For every reachable realization there is exactly one morphism into
    D_serve^min, it is `toMin`, and it is surjective. -/
theorem minimal_terminal_surjective (M : Obj Op O f) (hr : Reachable M) :
    UniqueHom M (minimal f) ∧ (∀ g : Hom M (minimal f), g = toMin M hr) ∧
      Surj (toMin M hr).map :=
  ⟨⟨⟨toMin M hr⟩, fun g h => homs_agree_reachable hr g h⟩, minimal_terminal M hr,
   toMin_surjective M hr⟩

/-! ### 1c. Kernels: future-equivalence and kernel refinement -/

/-- Two states of `M` are future-equivalent when no future operation sequence separates them. -/
def FutureEq (M : Obj Op O f) (s t : M.St) : Prop :=
  ∀ suf : List Op, M.obs (suf.foldl M.act s) = M.obs (suf.foldl M.act t)

theorem futureEq_run_iff (M : Obj Op O f) (a b : List Op) :
    FutureEq M (M.run a) (M.run b) ↔ Nerode f a b := by
  constructor
  · intro h suf
    rw [← M.realizes, ← M.realizes, List.foldl_append, List.foldl_append]
    exact h suf
  · intro h suf
    have e := h suf
    rw [← M.realizes, ← M.realizes, List.foldl_append, List.foldl_append] at e
    exact e

/-- [Exact kernel] The terminal map identifies two states iff they are future-equivalent. -/
theorem toMin_kernel (M : Obj Op O f) (hr : Reachable M) (s t : M.St) :
    (toMin M hr).map s = (toMin M hr).map t ↔ FutureEq M s t := by
  obtain ⟨a, rfl⟩ := hr s
  obtain ⟨b, rfl⟩ := hr t
  rw [Hom.map_run, Hom.map_run, minimal_run, minimal_run]
  exact (minimal_mk_eq_iff a b).trans (futureEq_run_iff M a b).symm

/-- Any morphism only identifies future-equivalent states (no reachability needed). -/
theorem Hom.kernel_futureEq {M N : Obj Op O f} (g : Hom M N) {s t : M.St}
    (h : g.map s = g.map t) : FutureEq M s t := by
  intro suf
  rw [← g.map_obs, ← g.map_obs, g.map_foldl, g.map_foldl, h]

/-- Kernel refinement: every pair of logs that `M` identifies is identified by `N`. -/
def Refines (M N : Obj Op O f) : Prop := ∀ a b : List Op, M.run a = M.run b → N.run a = N.run b

theorem refines_of_hom {M N : Obj Op O f} (g : Hom M N) : Refines M N := by
  intro a b h
  rw [← g.map_run, ← g.map_run, h]

theorem refines_free (M : Obj Op O f) : Refines (free f) M := refines_of_hom (fromFree M)

/-- Every realization (reachable or not) refines the Nerode kernel. -/
theorem refines_min (M : Obj Op O f) : Refines M (minimal f) := by
  intro a b h
  rw [minimal_run, minimal_run]
  exact Quot.sound (nerode_of_run_eq M h)

/-- The morphism induced by a kernel refinement out of a reachable object. -/
noncomputable def homOfRefines (M N : Obj Op O f) (hr : Reachable M) (ref : Refines M N) :
    Hom M N where
  map := fun s => N.run (Classical.choose (hr s))
  map_init := by
    show N.run (Classical.choose (hr M.init)) = N.run []
    exact ref _ _ (Classical.choose_spec (hr M.init))
  map_act := by
    intro s op
    show N.run (Classical.choose (hr (M.act s op))) =
      N.act (N.run (Classical.choose (hr s))) op
    rw [← N.run_snoc]
    apply ref
    rw [Classical.choose_spec (hr (M.act s op)), M.run_snoc, Classical.choose_spec (hr s)]
  map_obs := by
    intro s
    show N.obs ((Classical.choose (hr s)).foldl N.act N.init) = M.obs s
    rw [N.realizes, ← M.realizes]
    exact congrArg M.obs (Classical.choose_spec (hr s))

theorem hom_surj_of_reachable {M N : Obj Op O f} (hN : Reachable N) (g : Hom M N) :
    Surj g.map := by
  intro t
  obtain ⟨l, rfl⟩ := hN t
  exact ⟨M.run l, g.map_run l⟩

/-- [KEY, intermediate criterion] Out of a reachable realization, an audit-to-serve
    homomorphism `M → N` exists iff the run-kernel of `M` refines that of `N`. -/
theorem intermediate_serve_hom_iff_kernel_refines (M N : Obj Op O f) (hr : Reachable M) :
    Nonempty (Hom M N) ↔ Refines M N :=
  ⟨fun ⟨g⟩ => refines_of_hom g, fun ref => ⟨homOfRefines M N hr ref⟩⟩

theorem intermediate_unique_iff (M N : Obj Op O f) (hr : Reachable M) :
    UniqueHom M N ↔ Refines M N :=
  ⟨fun h => h.1.elim refines_of_hom,
   fun ref => ⟨⟨homOfRefines M N hr ref⟩, fun g h => homs_agree_reachable hr g h⟩⟩

/-- [KEY, canonical factorization] For reachable `M`, `N` with `M` refining `N`, the unique
    surjective `h : M → N` makes  free → M → N → min  commute with both endpoint maps. -/
theorem revcl_canonical_factorization (M N : Obj Op O f) (hM : Reachable M) (hN : Reachable N)
    (ref : Refines M N) :
    ∃ h : Hom M N, (∀ g : Hom M N, g = h) ∧ Surj h.map ∧
      (fromFree M).comp h = fromFree N ∧ h.comp (toMin N hN) = toMin M hM ∧
      ((fromFree M).comp h).comp (toMin N hN) = fromFree (minimal f) := by
  refine ⟨homOfRefines M N hM ref, fun g => homs_agree_reachable hM g _,
    hom_surj_of_reachable hN _, free_initial N _, homs_agree_reachable hM _ _,
    free_initial _ _⟩

/-- [Hot == Cold] The incrementally maintained (hot) state and the cold replay of the audit
    log have the same canonical serve image, and all realizations serve the same answer. -/
theorem hot_eq_cold (M N : Obj Op O f) (hr : Reachable M) (l : List Op) :
    (toMin M hr).map (M.run l) = (minimal f).run l ∧ M.obs (M.run l) = N.obs (N.run l) :=
  ⟨(toMin M hr).map_run l, (M.realizes l).trans (N.realizes l).symm⟩

/-! ### 1d. Fixed contract scope -/

/-- A state map between realizations of possibly DIFFERENT contracts. -/
structure RawHom {f₁ f₂ : List Op → O} (M : Obj Op O f₁) (N : Obj Op O f₂) where
  map : M.St → N.St
  map_init : map M.init = N.init
  map_act : ∀ s op, map (M.act s op) = N.act (map s) op
  map_obs : ∀ s, N.obs (map s) = M.obs s

/-- Any operation- and query-preserving state map forces the two contracts to coincide. -/
theorem rawHom_forces_same_spec {f₁ f₂ : List Op → O} (M : Obj Op O f₁) (N : Obj Op O f₂)
    (h : RawHom M N) : ∀ l, f₁ l = f₂ l := by
  have aux : ∀ (v : List Op) (s : M.St), h.map (v.foldl M.act s) = v.foldl N.act (h.map s) := by
    intro v
    induction v with
    | nil => intro s; rfl
    | cons op v ih =>
      intro s
      show h.map (v.foldl M.act (M.act s op)) = v.foldl N.act (N.act (h.map s) op)
      rw [ih, h.map_act]
  intro l
  rw [← M.realizes, ← N.realizes, ← h.map_obs, aux, h.map_init]

end RevCL

/-! ## 2. Witness 1: a reachable 2-bit counter strictly refines its serve quotient -/

def cAct (s : Bool × Bool) (_ : Unit) : Bool × Bool := (s.1 != s.2, !s.2)
def cSpec (l : List Unit) : Bool := (l.foldl cAct (false, false)).2

def counterObj : Obj Unit Bool cSpec where
  St := Bool × Bool
  init := (false, false)
  act := cAct
  obs := fun s => s.2
  realizes := fun _ => rfl

theorem counter_reachable : Reachable counterObj := by
  intro s
  obtain ⟨a, b⟩ := s
  cases a <;> cases b
  · exact ⟨[], rfl⟩
  · exact ⟨[()], rfl⟩
  · exact ⟨[(), ()], rfl⟩
  · exact ⟨[(), (), ()], rfl⟩

theorem cAct_snd_congr (suf : List Unit) :
    ∀ s t : Bool × Bool, s.2 = t.2 → (suf.foldl cAct s).2 = (suf.foldl cAct t).2 := by
  induction suf with
  | nil => intro s t h; exact h
  | cons u suf ih =>
    intro s t h
    apply ih
    show (!s.2) = (!t.2)
    rw [h]

theorem counter_nerode : Nerode cSpec [] [(), ()] := by
  intro suf
  show (([] ++ suf).foldl cAct (false, false)).2 = (([(), ()] ++ suf).foldl cAct (false, false)).2
  rw [List.foldl_append, List.foldl_append]
  exact cAct_snd_congr suf _ _ rfl

/-- [Witness] The terminal map from the reachable 4-state counter is onto but NOT injective:
    D_serve^min is strictly coarser than this realization. -/
theorem counter_quotient_strict :
    ∃ s t : Bool × Bool, s ≠ t ∧
      (toMin counterObj counter_reachable).map s = (toMin counterObj counter_reachable).map t := by
  refine ⟨(false, false), (true, false), by decide, ?_⟩
  have e1 : ((false, false) : Bool × Bool) = counterObj.run [] := rfl
  have e2 : ((true, false) : Bool × Bool) = counterObj.run [(), ()] := rfl
  rw [e1, e2, Hom.map_run, Hom.map_run, minimal_run, minimal_run]
  exact Quot.sound counter_nerode

/-- [Sharpness of the criterion] `minimal cSpec` does not refine the counter, hence there is
    no morphism back from D_serve^min to the counter. -/
theorem counter_min_not_refines :
    ¬ Refines (minimal cSpec) counterObj ∧ ¬ Nonempty (Hom (minimal cSpec) counterObj) := by
  have bad : ¬ Refines (minimal cSpec) counterObj := by
    intro ref
    have e : ((false, false) : Bool × Bool) = (true, false) :=
      ref [] [(), ()] (by rw [minimal_run, minimal_run]; exact Quot.sound counter_nerode)
    exact absurd e (by decide)
  exact ⟨bad, fun ⟨g⟩ => bad (refines_of_hom g)⟩

/-! ## 3. Contract layer: sticky C*, k! order invariance, Hot == Cold -/

inductive Edit (K : Type) where
  | enroll (k : K)
  | excise (k : K)
  deriving DecidableEq

/-- A fixed revocable policy: served observation, live predicate, sticky C*, and
    invariance of the served observation under every reordering of an enroll block. -/
structure Policy (K O : Type) where
  f : List (Edit K) → O
  live : O → K → Bool
  sticky : ∀ w i, Edit.excise i ∈ w → live (f w) i = false
  order : ∀ (p s : List (Edit K)) (xs ys : List K), xs.Perm ys →
    f (p ++ xs.map Edit.enroll ++ s) = f (p ++ ys.map Edit.enroll ++ s)

/-- The contract laws transfer to every reachable realization, together with both universal
    endpoints and Hot == Cold. -/
theorem revcl_contract_endpoints {K O : Type} (P : Policy K O) (M : Obj (Edit K) O P.f)
    (hr : Reachable M) :
    UniqueHom (free P.f) M ∧ UniqueHom M (minimal P.f) ∧
    (∀ w i, Edit.excise i ∈ w → P.live (M.obs (M.run w)) i = false) ∧
    (∀ (p s : List (Edit K)) (xs ys : List K), xs.Perm ys →
      M.obs (M.run (p ++ xs.map Edit.enroll ++ s)) =
      M.obs (M.run (p ++ ys.map Edit.enroll ++ s))) ∧
    (∀ w, (toMin M hr).map (M.run w) = (minimal P.f).run w) := by
  refine ⟨(free_initial_unique M).1, (minimal_terminal_surjective M hr).1, ?_, ?_,
    fun w => (toMin M hr).map_run w⟩
  · intro w i h
    have e : M.obs (M.run w) = P.f w := M.realizes w
    rw [e]
    exact P.sticky w i h
  · intro p s xs ys hp
    have e1 : M.obs (M.run (p ++ xs.map Edit.enroll ++ s)) = P.f (p ++ xs.map Edit.enroll ++ s) :=
      M.realizes _
    have e2 : M.obs (M.run (p ++ ys.map Edit.enroll ++ s)) = P.f (p ++ ys.map Edit.enroll ++ s) :=
      M.realizes _
    rw [e1, e2]
    exact P.order p s xs ys hp

/-- Live bit of key `k`: enrolled at some point and never excised. -/
def liveBit (w : List (Edit Bool)) (k : Bool) : Bool :=
  decide (Edit.enroll k ∈ w ∧ Edit.excise k ∉ w)

def liveSpec (w : List (Edit Bool)) : Bool × Bool := (liveBit w true, liveBit w false)

def livePolicy : Policy Bool (Bool × Bool) where
  f := liveSpec
  live o k := if k then o.1 else o.2
  sticky w i h := by cases i <;> simp [liveSpec, liveBit, h]
  order p s xs ys hp := by
    have perm := ((hp.map (Edit.enroll (K := Bool))).append_left p).append_right s
    simp only [liveSpec, liveBit, perm.mem_iff]

/-! ### Witness 2: a reachable 9-state sticky audit (three statuses per key) -/

inductive KS where
  | fresh
  | live
  | dead
  deriving DecidableEq

def ksStep (k : Bool) (s : KS) : Edit Bool → KS
  | .enroll j => if j = k then (if s = .dead then .dead else .live) else s
  | .excise j => if j = k then .dead else s

def ksOf (w : List (Edit Bool)) (k : Bool) : KS :=
  if Edit.excise k ∈ w then .dead else if Edit.enroll k ∈ w then .live else .fresh

theorem ksStep_ksOf (p : List (Edit Bool)) (k : Bool) (e : Edit Bool) :
    ksStep k (ksOf p k) e = ksOf (p ++ [e]) k := by
  cases e with
  | enroll j =>
    cases j <;> cases k <;>
      by_cases h1 : Edit.excise true ∈ p <;> by_cases h2 : Edit.enroll true ∈ p <;>
      by_cases h3 : Edit.excise false ∈ p <;> by_cases h4 : Edit.enroll false ∈ p <;>
      simp [ksStep, ksOf, h1, h2, h3, h4]
  | excise j =>
    cases j <;> cases k <;>
      by_cases h1 : Edit.excise true ∈ p <;> by_cases h2 : Edit.enroll true ∈ p <;>
      by_cases h3 : Edit.excise false ∈ p <;> by_cases h4 : Edit.enroll false ∈ p <;>
      simp [ksStep, ksOf, h1, h2, h3, h4]

theorem ksOf_live (w : List (Edit Bool)) (k : Bool) :
    decide (ksOf w k = .live) = liveBit w k := by
  by_cases h1 : Edit.excise k ∈ w <;> by_cases h2 : Edit.enroll k ∈ w <;>
    simp [ksOf, liveBit, h1, h2]

abbrev AudS := KS × KS

def audStep (s : AudS) (e : Edit Bool) : AudS := (ksStep true s.1 e, ksStep false s.2 e)

def audObs (s : AudS) : Bool × Bool := (decide (s.1 = .live), decide (s.2 = .live))

def absAud (w : List (Edit Bool)) : AudS := (ksOf w true, ksOf w false)

theorem aud_fold (w : List (Edit Bool)) :
    ∀ p, w.foldl audStep (absAud p) = absAud (p ++ w) := by
  induction w with
  | nil => intro p; simp
  | cons e w ih =>
    intro p
    have st : audStep (absAud p) e = absAud (p ++ [e]) := by
      show (ksStep true (ksOf p true) e, ksStep false (ksOf p false) e) =
        (ksOf (p ++ [e]) true, ksOf (p ++ [e]) false)
      rw [ksStep_ksOf, ksStep_ksOf]
    show w.foldl audStep (audStep (absAud p) e) = absAud (p ++ e :: w)
    rw [st, ih]
    simp

def auditObj : Obj (Edit Bool) (Bool × Bool) liveSpec where
  St := AudS
  init := (.fresh, .fresh)
  act := audStep
  obs := audObs
  realizes := by
    intro w
    show audObs (w.foldl audStep (absAud [])) = liveSpec w
    rw [aud_fold]
    show (decide (ksOf ([] ++ w) true = .live), decide (ksOf ([] ++ w) false = .live)) =
      (liveBit w true, liveBit w false)
    rw [List.nil_append, ksOf_live, ksOf_live]

theorem auditObj_run (w : List (Edit Bool)) :
    auditObj.run w = w.foldl audStep ((KS.fresh, KS.fresh) : AudS) := rfl

/-- [Witness] All 3 × 3 audit states are reachable. -/
theorem audit_reachable : Reachable auditObj := by
  intro s
  obtain ⟨a, b⟩ := s
  cases a <;> cases b
  · exact ⟨[], rfl⟩
  · exact ⟨[.enroll false], rfl⟩
  · exact ⟨[.excise false], rfl⟩
  · exact ⟨[.enroll true], rfl⟩
  · exact ⟨[.enroll true, .enroll false], rfl⟩
  · exact ⟨[.enroll true, .excise false], rfl⟩
  · exact ⟨[.excise true], rfl⟩
  · exact ⟨[.excise true, .enroll false], rfl⟩
  · exact ⟨[.excise true, .excise false], rfl⟩

/-- [Witness, k! invariance] Enrollments commute at the state level for every state. -/
theorem audit_enroll_commute (s : AudS) (a b : Bool) :
    audStep (audStep s (.enroll a)) (.enroll b) = audStep (audStep s (.enroll b)) (.enroll a) := by
  cases a <;> cases b <;> rfl

/-- [Witness, sticky C*] A tombstoned key is not resurrected by a later enrollment. -/
theorem audit_no_resurrection :
    liveSpec [.enroll true, .excise true, .enroll true] = (false, false) := by decide

/-- [Witness] fresh / live / tombstoned are three distinct serve classes for one key, although
    fresh and tombstoned serve the same live view now. -/
theorem audit_tombstone_classes :
    liveSpec [] = liveSpec [.excise true] ∧
    ¬ Nerode liveSpec [] [.excise true] ∧
    ¬ Nerode liveSpec [] [.enroll true] ∧
    ¬ Nerode liveSpec [.enroll true] [.excise true] := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro h
    exact absurd (h [.enroll true]) (by decide)
  · intro h
    exact absurd (h []) (by decide)
  · intro h
    exact absurd (h []) (by decide)

/-- [Obstruction] Sticky C* forces tombstones: NO machine whose state is the live view itself
    (started at the empty live view) realizes `liveSpec`. -/
theorem live_view_alone_not_realizable (act : Bool × Bool → Edit Bool → Bool × Bool) :
    ¬ ∀ l : List (Edit Bool), l.foldl act (false, false) = liveSpec l := by
  intro h
  have k1 : act (false, false) (.excise true) = (false, false) :=
    (h [.excise true]).trans (by decide)
  have k2 : act (act (false, false) (.excise true)) (.enroll true) = (false, false) :=
    (h [.excise true, .enroll true]).trans (by decide)
  have k3 : act (false, false) (.enroll true) = (true, false) :=
    (h [.enroll true]).trans (by decide)
  rw [k1, k3] at k2
  exact absurd k2 (by decide)

/-- [Witness, full contract] The sticky audit satisfies every RevCL endpoint law. -/
theorem audit_contract_witness :
    UniqueHom (free liveSpec) auditObj ∧ UniqueHom auditObj (minimal liveSpec) ∧
    (∀ w i, Edit.excise i ∈ w → livePolicy.live (auditObj.obs (auditObj.run w)) i = false) ∧
    (∀ (p s : List (Edit Bool)) (xs ys : List Bool), xs.Perm ys →
      auditObj.obs (auditObj.run (p ++ xs.map Edit.enroll ++ s)) =
      auditObj.obs (auditObj.run (p ++ ys.map Edit.enroll ++ s))) ∧
    (∀ w, (toMin auditObj audit_reachable).map (auditObj.run w) = (minimal liveSpec).run w) :=
  revcl_contract_endpoints livePolicy auditObj audit_reachable

/-! ## 4. Converse countermodels -/

/-! ### 4a. Reachability is necessary: a junk fixed state -/

def junkAct (s : Option Bool) (_ : Unit) : Option Bool := s.map (fun b => !b)
def junkSpec (l : List Unit) : Bool := (l.foldl junkAct (some false)).getD false

/-- `none` is an unreachable junk state fixed by every operation. -/
def junkObj : Obj Unit Bool junkSpec where
  St := Option Bool
  init := some false
  act := junkAct
  obs := fun s => s.getD false
  realizes := fun _ => rfl

theorem junk_some (l : List Unit) : ∀ b : Bool, ∃ c, l.foldl junkAct (some b) = some c := by
  induction l with
  | nil => intro b; exact ⟨b, rfl⟩
  | cons u l ih =>
    intro b
    exact ih (!b)

theorem junk_flip (q : Quot (Nerode junkSpec)) :
    minObs junkSpec (minAct junkSpec q ()) = !(minObs junkSpec q) := by
  induction q using Quot.ind with
  | mk l =>
  show junkSpec (l ++ [()]) = !(junkSpec l)
  unfold junkSpec
  rw [List.foldl_append]
  obtain ⟨c, hc⟩ := junk_some l false
  rw [hc]
  rfl

theorem junk_no_hom (g : Hom junkObj (minimal junkSpec)) : False := by
  have hfix : g.map none = minAct junkSpec (g.map none) () := g.map_act none ()
  have k := junk_flip (g.map none)
  rw [← hfix] at k
  revert k
  cases minObs junkSpec (g.map none) <;> decide

theorem junk_not_reachable : ¬ Reachable junkObj := by
  intro hr
  exact junk_no_hom (toMin junkObj hr)

/-- [KEY, converse] Drop reachability and terminality fails: the junk realization serves the
    contract exactly and its kernel refines the Nerode kernel, yet NO morphism into
    D_serve^min exists.  So the reachability hypothesis of the iff is necessary. -/
theorem junk_state_breaks_terminality_witness :
    (∀ l, junkObj.obs (junkObj.run l) = junkSpec l) ∧
    ¬ Reachable junkObj ∧
    Refines junkObj (minimal junkSpec) ∧
    ¬ Nonempty (Hom junkObj (minimal junkSpec)) :=
  ⟨junkObj.realizes, junk_not_reachable, refines_min junkObj, fun ⟨g⟩ => junk_no_hom g⟩

/-! ### 4b. Fixed contract scope is necessary -/

def liveSpecSwap (w : List (Edit Bool)) : Bool × Bool := (liveBit w false, liveBit w true)

/-- [Converse] Two different sticky contracts allow no operation- and query-preserving state
    map between ANY of their realizations. -/
theorem fixed_policy_scope_necessary (M : Obj (Edit Bool) (Bool × Bool) liveSpec)
    (N : Obj (Edit Bool) (Bool × Bool) liveSpecSwap) : ¬ Nonempty (RawHom M N) :=
  fun ⟨h⟩ => absurd (rawHom_forces_same_spec M N h [.enroll true]) (by decide)

/-! ## 5. Bridge to the v7 `Maxwell.Machine` interface shape -/

section MaxwellBridge
variable {H Ev Q : Type}

/-- Root/step/serve shape of v7 `Maxwell.Machine` (serve = run at the fixed reference).
    A mirror of the interface, not an import. -/
structure MaxwellCore (H Ev Q : Type) where
  root : H
  step : H → Ev → H
  serve : H → Q

def MaxwellCore.spec (m : MaxwellCore H Ev Q) (l : List Ev) : Q :=
  m.serve (l.foldl m.step m.root)

def MaxwellCore.toObj (m : MaxwellCore H Ev Q) : Obj Ev Q m.spec where
  St := H
  init := m.root
  act := m.step
  obs := m.serve
  realizes := fun _ => rfl

/-- v7 continuation equivalence `Maxwell.FutureEq`, transcribed. -/
def MaxwellCore.FutureEq (m : MaxwellCore H Ev Q) (a b : H) : Prop :=
  ∀ es : List Ev, m.serve (es.foldl m.step a) = m.serve (es.foldl m.step b)

/-- The realization carried by a predictive projection `(project, next, out)`. -/
def MaxwellCore.predObj (m : MaxwellCore H Ev Q) {T : Type} (project : H → T)
    (next : T → Ev → T) (out : T → Q)
    (hstep : ∀ a e, project (m.step a e) = next (project a) e)
    (hobs : ∀ a, m.serve a = out (project a)) : Obj Ev Q m.spec where
  St := T
  init := project m.root
  act := next
  obs := out
  realizes := by
    intro l
    have aux : ∀ (v : List Ev) (a : H), project (v.foldl m.step a) = v.foldl next (project a) := by
      intro v
      induction v with
      | nil => intro a; rfl
      | cons e v ih =>
        intro a
        show project (v.foldl m.step (m.step a e)) = v.foldl next (next (project a) e)
        rw [ih, hstep]
    show out (l.foldl next (project m.root)) = m.serve (l.foldl m.step m.root)
    rw [hobs, aux]

def MaxwellCore.predHom (m : MaxwellCore H Ev Q) {T : Type} (project : H → T)
    (next : T → Ev → T) (out : T → Q)
    (hstep : ∀ a e, project (m.step a e) = next (project a) e)
    (hobs : ∀ a, m.serve a = out (project a)) :
    Hom m.toObj (m.predObj project next out hstep hobs) :=
  ⟨project, rfl, hstep, fun a => (hobs a).symm⟩

/-- [Bridge] v7 `predictive_minimality` is the kernel law of a RevCL morphism. -/
theorem maxwell_predictive_minimality_bridge (m : MaxwellCore H Ev Q) {T : Type}
    (project : H → T) (next : T → Ev → T) (out : T → Q)
    (hstep : ∀ a e, project (m.step a e) = next (project a) e)
    (hobs : ∀ a, m.serve a = out (project a)) (a b : H) (he : project a = project b) :
    m.FutureEq a b :=
  Hom.kernel_futureEq (m.predHom project next out hstep hobs) he

/-- [Bridge] For a reachable Maxwell-shaped machine: its continuation equivalence is exactly
    the kernel of the terminal serve map, and its intermediate serve homomorphisms are
    classified by kernel refinement. -/
theorem maxwell_bridge (m : MaxwellCore H Ev Q) (hr : Reachable m.toObj) :
    (∀ a b : H, (toMin m.toObj hr).map a = (toMin m.toObj hr).map b ↔ m.FutureEq a b) ∧
    (∀ N : Obj Ev Q m.spec, Nonempty (Hom m.toObj N) ↔ Refines m.toObj N) :=
  ⟨fun a b => toMin_kernel m.toObj hr a b,
   fun N => intermediate_serve_hom_iff_kernel_refines m.toObj N hr⟩

/-- [Bridge, normal form] A reachable predictive projection is the middle leg of the canonical
    factorization: the serve reduction factors through it. -/
theorem maxwell_normal_form_factors_through_min (m : MaxwellCore H Ev Q)
    (hr : Reachable m.toObj) {T : Type} (project : H → T) (next : T → Ev → T) (out : T → Q)
    (hstep : ∀ a e, project (m.step a e) = next (project a) e)
    (hobs : ∀ a, m.serve a = out (project a))
    (hp : Reachable (m.predObj project next out hstep hobs)) :
    (m.predHom project next out hstep hobs).comp (toMin _ hp) = toMin m.toObj hr :=
  homs_agree_reachable hr _ _

end MaxwellBridge

/-! ## 6. Packaged main law -/

/-- [MAIN] Universal endpoints of RevCL_f for a reachable realization `M`. -/
theorem revcl_universal_endpoints {Op O : Type} {f : List Op → O} (M : Obj Op O f)
    (hr : Reachable M) :
    UniqueHom (free f) M ∧ UniqueHom M (minimal f) ∧ Surj (toMin M hr).map ∧
    (∀ s t, (toMin M hr).map s = (toMin M hr).map t ↔ FutureEq M s t) ∧
    (fromFree M).comp (toMin M hr) = fromFree (minimal f) :=
  ⟨(free_initial_unique M).1, (minimal_terminal_surjective M hr).1, toMin_surjective M hr,
   toMin_kernel M hr, free_initial _ _⟩

end V8M01
