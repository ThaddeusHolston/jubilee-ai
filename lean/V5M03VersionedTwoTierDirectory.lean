import Init

/-!
V5-M03. Histories, public tapes and rows are newest first. Each adoption
installs a fresh public version. Private ids are owner-scoped, first wins.
The promotion policy may inspect the raw prefix, including erased data.
-/
set_option autoImplicit false
namespace JubileeV5.M03

structure Row where
  id : Nat
  key : Nat
  value : Nat
  deriving DecidableEq

inductive Event where
  | adopt (payload : Nat)
  | put (owner : Nat) (row : Row)
  | erase (owner : Nat)

abbrev Hist := List Event
abbrev Slot := Option (List Row)   -- none = sealed, some [] = never written
abbrev Mask := Nat → Bool
abbrev Policy (A : Type) := Nat → Hist → A
variable {A : Type}

def pub : Hist → List Nat
  | [] => []
  | .adopt p :: h => p :: pub h
  | .put _ _ :: h | .erase _ :: h => pub h

def localTo (i : Nat) : Event → Bool
  | .adopt _ => false
  | .put j _ | .erase j => i == j

def own (i : Nat) (h : Hist) := h.filter (localTo i)

def addRow (r : Row) (xs : List Row) : List Row :=
  if xs.any (fun t => t.id == r.id) then xs else r :: xs

structure Dir (A : Type) where
  epoch : Nat
  manifest : Option A
  cell : Nat → Slot

def edit (d : Dir A) (j : Nat) (f : Slot → Slot) : Dir A :=
  {d with cell := fun i => if i = j then f (d.cell i) else d.cell i}

def step (g : Policy A) (h : Hist) (d : Dir A) : Event → Dir A
  | .adopt p => ⟨d.epoch + 1, some (g p h), d.cell⟩
  | .put j r => edit d j (Option.map (addRow r))
  | .erase j => edit d j (fun _ => none)

def hot (g : Policy A) : Hist → Dir A
  | [] => ⟨0, none, fun _ => some []⟩
  | e :: h => step g h (hot g h) e

def maskDir (m : Mask) (d : Dir A) : Dir A :=
  {d with cell := fun i => if m i then none else d.cell i}

def nobody : Mask := fun _ => false

-- Independent normal form: inspect erasures first, fold only survivor rows.
def isErase : Event → Bool
  | .erase _ => true
  | _ => false

def rows : Hist → List Row
  | [] => []
  | .put _ r :: h => addRow r (rows h)
  | .adopt _ :: h | .erase _ :: h => rows h

def rebuild (t : Hist) : Slot :=
  if t.any isErase then none else some (rows t)

def liftPub (ps : List Nat) : Hist := ps.map Event.adopt

def publicImage (g : Policy A) : List Nat → Option A
  | [] => none
  | p :: ps => some (g p (liftPub ps))

def cold (g : Policy A) (m : Mask) (h : Hist) : Dir A :=
  ⟨(pub h).length, publicImage g (pub h),
   fun i => if m i then none else rebuild (own i h)⟩

def Exogenous (g : Policy A) : Prop :=
  ∃ f : Nat → List Nat → A, ∀ p h, g p h = f p (pub h)

theorem pub_lift (ps : List Nat) : pub (liftPub ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.cons p) ih

theorem canonical_policy {g : Policy A} (hg : Exogenous g) (p : Nat) (h : Hist) :
    g p h = g p (liftPub (pub h)) := by
  obtain ⟨f, hf⟩ := hg
  rw [hf, hf, pub_lift]

theorem split_replay (g : Policy A) (i : Nat) (h : Hist) :
    (hot g h).cell i = rebuild (own i h) := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    cases e with
    | adopt p => simpa [hot, step, own, localTo] using ih
    | erase j =>
      by_cases hij : i = j
      · subst j
        simp [hot, step, edit, own, localTo, rebuild, isErase]
      · simpa [hot, step, edit, own, localTo, hij] using ih
    | put j r =>
      by_cases hij : i = j
      · subst j
        have ho : own i (.put i r :: h) = .put i r :: own i h := by
          simp [own, localTo]
        simp only [hot, step, edit, ite_true, ih, ho, rebuild, List.any_cons, isErase,
          Bool.false_or, rows]
        split <;> rfl
      · simpa [hot, step, edit, own, localTo, hij] using ih

theorem public_replay {g : Policy A} (hg : Exogenous g) (h : Hist) :
    (hot g h).epoch = (pub h).length ∧
    (hot g h).manifest = publicImage g (pub h) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons e h ih =>
    cases e with
    | adopt p => exact ⟨congrArg Nat.succ ih.1, congrArg some (canonical_policy hg p h)⟩
    | put | erase => exact ih

theorem projection {g : Policy A} (hg : Exogenous g) (m : Mask) (h : Hist) :
    maskDir m (hot g h) = cold g m h := by
  obtain ⟨he, hm⟩ := public_replay hg h
  unfold maskDir cold
  rw [he, hm]
  congr 1
  funext i
  rw [split_replay]

theorem hot_cold {g : Policy A} (hg : Exogenous g) (h : Hist) :
    hot g h = cold g nobody h := projection hg nobody h

theorem double_seal (m n : Mask) (d : Dir A) :
    maskDir m (maskDir n d) = maskDir (fun i => m i || n i) d := by
  unfold maskDir
  congr 1
  funext i
  by_cases e : m i = true <;> simp [e]

theorem erase_absorbs (g : Policy A) (i : Nat) (h later : Hist) :
    (hot g (later ++ .erase i :: h)).cell i = none := by
  rw [split_replay]
  simp [rebuild, own, List.filter_append, localTo, isErase]

-- Once an id has occurred, a retry can never displace its value. If
-- erasure intervened, the terminal slot also satisfies this predicate.
def blocked (id : Nat) : Slot → Prop
  | none => True
  | some xs => xs.any (fun r => r.id == id) = true

theorem delayed_retry (g : Policy A) (i : Nat) (h later : Hist)
    (r s : Row) (hid : r.id = s.id) :
    hot g (.put i s :: (later ++ .put i r :: h)) = hot g (later ++ .put i r :: h) := by
  have past : blocked s.id ((hot g (later ++ .put i r :: h)).cell i) := by
    induction later with
    | nil =>
      simp only [List.nil_append, hot, step, edit, ite_true]
      cases (hot g h).cell i with
      | none => trivial
      | some xs =>
        change blocked s.id (some (addRow r xs))
        unfold addRow
        split <;> simp_all [blocked]
    | cons e t ih =>
      rw [List.cons_append, hot]
      cases e with
      | adopt => exact ih
      | erase j =>
        by_cases e : i = j
        · simp [step, edit, e, blocked]
        · simpa [step, edit, e] using ih
      | put j a =>
        by_cases e : i = j
        · subst j
          simp only [step, edit, ite_true]
          cases ec : (hot g (t ++ .put i r :: h)).cell i with
          | none => trivial
          | some xs =>
            rw [ec] at ih
            change blocked s.id (some (addRow a xs))
            unfold addRow
            split
            · exact ih
            · simp only [blocked, List.any_cons]
              rw [show xs.any (fun z => z.id == s.id) = true from ih, Bool.or_true]
        · simpa [step, edit, e] using ih
  rw [hot]
  simp only [step, edit]
  congr 1
  funext j
  by_cases e : j = i
  · subst j
    cases ec : (hot g (later ++ .put i r :: h)).cell i with
    | none => simp
    | some xs =>
      rw [ec] at past
      simp only [blocked] at past
      simp [addRow, past]
  · simp [e]

-- Erase all private commands of the selected owners at the source.
def strip (m : Mask) : Hist → Hist
  | [] => []
  | .adopt p :: h => .adopt p :: strip m h
  | .put j r :: h => if m j then strip m h else .put j r :: strip m h
  | .erase j :: h => if m j then strip m h else .erase j :: strip m h

theorem strip_public (m : Mask) (h : Hist) : pub (strip m h) = pub h := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    cases e with
    | adopt p => exact congrArg (List.cons p) ih
    | put j | erase j => cases hj : m j <;> simp [strip, hj, pub, ih]

theorem strip_private (m : Mask) (h : Hist) (i : Nat) :
    own i (strip m h) = if m i then [] else own i h := by
  unfold own
  induction h with
  | nil => simp [strip]
  | cons e h ih =>
    cases e with
    | adopt p => simpa [strip, localTo] using ih
    | put j | erase j =>
      by_cases hij : i = j
      · subst j
        cases hi : m i <;> simp [strip, hi, localTo, ih]
      · cases hj : m j <;> simp [strip, hj, localTo, hij, ih]

theorem filtered_square {g : Policy A} (hg : Exogenous g) (m : Mask) (h : Hist) :
    maskDir m (hot g h) = maskDir m (hot g (strip m h)) := by
  rw [projection hg, projection hg]
  unfold cold
  rw [strip_public]
  congr 1
  funext i
  rw [strip_private]
  cases m i <;> rfl

-- A full effective port. The common manifest remains visible on a miss.
structure Port (A : Type) where
  epoch : Nat
  manifest : Option A
  slot : Slot
  hit : Option Nat
  deriving DecidableEq

def lookup (s : Slot) (k : Nat) : Option Nat :=
  s.bind fun xs => (xs.find? (fun r => r.key == k)).map Row.value

def serve (d : Dir A) (i k : Nat) : Port A :=
  ⟨d.epoch, d.manifest, d.cell i, lookup (d.cell i) k⟩

def Same (i : Nat) (h t : Hist) := pub h = pub t ∧ own i h = own i t

def Strict (g : Policy A) : Prop :=
  ∀ i k h t, Same i h t → serve (hot g h) i k = serve (hot g t) i k

def MissOnly (g : Policy A) : Prop :=
  ∀ i k h t, Same i h t → (serve (hot g h) i k).hit = none →
    (serve (hot g t) i k).hit = none → serve (hot g h) i k = serve (hot g t) i k

theorem foreign_ports {g : Policy A} (hg : Exogenous g) : Strict g := by
  intro i k h t eq
  rw [hot_cold hg, hot_cold hg]
  simp only [serve, cold, eq.1, eq.2]

theorem masked_survivor {g : Policy A} (hg : Exogenous g) (m : Mask) (i k : Nat)
    (h : Hist) (hi : m i = false) :
    serve (hot g (strip m h)) i k = serve (hot g h) i k :=
  foreign_ports hg i k _ _ ⟨strip_public m h, by rw [strip_private, hi]; rfl⟩

-- Install after either prefix and then seal the observer. No successful
-- lookup is needed to distinguish two different promoted images.
theorem miss_separates {g : Policy A} (hg : MissOnly g) (p i : Nat) (h t : Hist)
    (hs : Same i h t) : g p h = g p t := by
  have eq : Same i (.erase i :: .adopt p :: h) (.erase i :: .adopt p :: t) := by
    refine ⟨congrArg (List.cons p) hs.1, ?_⟩
    simpa [own, localTo] using hs.2
  have a := hg i 0 _ _ eq (by simp [serve, hot, step, edit, lookup])
    (by simp [serve, hot, step, edit, lookup])
  exact Option.some.inj (congrArg Port.manifest a)

theorem misses_force_public {g : Policy A} (hg : MissOnly g) : Exogenous g := by
  refine ⟨fun p ps => g p (liftPub ps), ?_⟩
  intro p h
  let m : Mask := fun j => j != 0
  have empty : own 1 (liftPub (pub h)) = [] := by
    simp [own, liftPub, localTo]
  exact (miss_separates hg p 0 h (strip m h)
    ⟨(strip_public m h).symm, by rw [strip_private]; rfl⟩).trans
      (miss_separates hg p 1 _ _
        ⟨by rw [strip_public, pub_lift], by rw [strip_private, empty]; rfl⟩)

def Commutes (g : Policy A) : Prop :=
  ∀ m h, maskDir m (hot g h) = cold g m h

theorem strict_iff (g : Policy A) : Strict g ↔ Exogenous g :=
  ⟨fun hs => misses_force_public (fun i k h t e _ _ => hs i k h t e), foreign_ports⟩

theorem miss_iff (g : Policy A) : MissOnly g ↔ Exogenous g :=
  ⟨misses_force_public, fun hg i k h t e _ _ => foreign_ports hg i k h t e⟩

theorem projection_iff (g : Policy A) : Commutes g ↔ Exogenous g := by
  refine ⟨fun hc => ⟨fun p ps => g p (liftPub ps), ?_⟩, projection⟩
  intro p h
  exact Option.some.inj (congrArg Dir.manifest (hc nobody (.adopt p :: h)))

theorem directory_iff (g : Policy A) : Commutes g ∧ Strict g ↔ Exogenous g :=
  ⟨fun h => (strict_iff g).mp h.2, fun hg => ⟨projection hg, foreign_ports hg⟩⟩

-- A compact validation rule for a ticket minted on this same lineage,
-- with owner & query bound throughout. Equality never relies on a digest.
def Grows (a b : Slot) : Prop :=
  a = b ∨ b = none ∨ ∃ xs ys : List Row, a = some xs ∧ b = some ys ∧ xs.length < ys.length

theorem grows_trans {a b c : Slot} (u : Grows a b) (v : Grows b c) : Grows a c := by
  rcases u with rfl | hb | ⟨xs, ys, rfl, rfl, lt⟩
  · exact v
  · subst b
    rcases v with e | e | ⟨_, _, e, _⟩
    · exact Or.inr (Or.inl e.symm)
    · exact Or.inr (Or.inl e)
    · contradiction
  · rcases v with rfl | e | ⟨ys', zs, e, rfl, lt'⟩
    · exact Or.inr (Or.inr ⟨xs, ys, rfl, rfl, lt⟩)
    · exact Or.inr (Or.inl e)
    · cases e
      exact Or.inr (Or.inr ⟨xs, zs, rfl, rfl, Nat.lt_trans lt lt'⟩)

def Advances (a b : Dir A) (i : Nat) : Prop :=
  ((a.epoch = b.epoch ∧ a.manifest = b.manifest) ∨ a.epoch < b.epoch) ∧
  Grows (a.cell i) (b.cell i)

theorem advances_step (g : Policy A) (h : Hist) (e : Event) (i : Nat) :
    Advances (hot g h) (hot g (e :: h)) i := by
  cases e with
  | adopt p => exact ⟨Or.inr (Nat.lt_succ_self _), Or.inl rfl⟩
  | erase j =>
    refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
    by_cases hij : i = j <;> simp [hot, step, edit, Grows, hij]
  | put j r =>
    refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
    by_cases hij : i = j
    · subst j
      simp only [hot, step, edit, ite_true]
      cases (hot g h).cell i with
      | none => exact Or.inl rfl
      | some xs =>
        change Grows (some xs) (some (addRow r xs))
        unfold addRow
        split
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨xs, r :: xs, rfl, rfl, Nat.lt_succ_self _⟩)
    · simp [hot, step, edit, Grows, hij]

theorem advances_trace (g : Policy A) (h later : Hist) (i : Nat) :
    Advances (hot g h) (hot g (later ++ h)) i := by
  induction later with
  | nil => exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
  | cons e t ih =>
    have s := advances_step g (t ++ h) e i
    rw [List.cons_append]
    refine ⟨?_, grows_trans ih.2 s.2⟩
    rcases ih.1 with ⟨a, b⟩ | a <;> rcases s.1 with ⟨c, d⟩ | c
    · exact Or.inl ⟨a.trans c, b.trans d⟩
    · exact Or.inr (a.symm ▸ c)
    · exact Or.inr (c ▸ a)
    · exact Or.inr (Nat.lt_trans a c)

abbrev Stamp := Nat × Option Nat

def stamp (d : Dir A) (i : Nat) : Stamp := (d.epoch, (d.cell i).map List.length)

def commit (a b : Dir A) (i k : Nat) : Option (Port A) :=
  if stamp a i = stamp b i then some (serve a i k) else none

theorem no_aba {a b : Dir A} {i : Nat} (u : Advances a b i) (k : Nat) :
    stamp a i = stamp b i ↔ serve a i k = serve b i k := by
  constructor
  · intro eq
    have he : a.epoch = b.epoch := congrArg Prod.fst eq
    have hv : (a.cell i).map List.length = (b.cell i).map List.length := congrArg Prod.snd eq
    have hm := (u.1.resolve_right (Nat.ne_of_lt · he)).2
    have hc : a.cell i = b.cell i := by
      rcases u.2 with ec | eb | ⟨xs, ys, ex, ey, lt⟩
      · exact ec
      · rw [eb] at hv ⊢
        cases hx : a.cell i <;> simp [hx] at hv ⊢
      · rw [ex, ey] at hv
        exact (Nat.ne_of_lt lt (Option.some.inj hv)).elim
    simp only [serve, he, hm, hc]
  · intro eq
    exact congrArg (fun p => (p.epoch, p.slot.map List.length)) eq

theorem stale_iff (g : Policy A) (h later : Hist) (i k : Nat) :
    commit (hot g h) (hot g (later ++ h)) i k = none ↔
    serve (hot g h) i k ≠ serve (hot g (later ++ h)) i k := by
  unfold commit Ne
  rw [← no_aba (advances_trace g h later i) k]
  split <;> simp_all

theorem commit_cold {g : Policy A} (hg : Exogenous g) (h later : Hist)
    (i k : Nat) (v : Port A) (hc : commit (hot g h) (hot g (later ++ h)) i k = some v) :
    v = serve (cold g nobody (later ++ h)) i k := by
  unfold commit at hc
  split at hc
  next he =>
    rw [← hot_cold hg]
    exact (Option.some.inj hc).symm.trans ((no_aba (advances_trace g h later i) k).mp he)
  next => contradiction

theorem retry_read {g : Policy A} (hg : Exogenous g) (h : Hist) (i k : Nat) :
    commit (hot g h) (hot g h) i k = some (serve (cold g nobody h) i k) := by
  simp [commit, hot_cold hg]

theorem foreign_commit {g : Policy A} (hg : Exogenous g) (i k : Nat)
    (h t u v : Hist) (a : Same i h t) (b : Same i u v) :
    commit (hot g h) (hot g u) i k = commit (hot g t) (hot g v) i k := by
  have eq (x y : Hist) (e : Same i x y) : stamp (hot g x) i = stamp (hot g y) i :=
    congrArg (fun p => (p.epoch, p.slot.map List.length)) (foreign_ports hg i k x y e)
  rw [commit, commit, eq h t a, eq u v b, foreign_ports hg i k h t a]

-- A public, nonconstant, order-sensitive manifest.
def good : Policy Nat := fun p h => 10 * p + (pub h).headD 0
def start : Hist := [.put 0 ⟨4, 2, 9⟩, .adopt 3, .put 1 ⟨5, 2, 11⟩]
def nextH : Hist := .adopt 8 :: start
def finish : Hist :=
  [.put 1 ⟨6, 2, 44⟩, .erase 1, .erase 1, .put 0 ⟨4, 2, 99⟩,
   .put 0 ⟨7, 3, 17⟩] ++ nextH

theorem realized :
    Exogenous good ∧ Commutes good ∧ Strict good ∧ MissOnly good ∧
    maskDir (fun i => i == 0) (hot good finish) = cold good (fun i => i == 0) finish ∧
    (hot good start).manifest = some 30 ∧ (hot good finish).manifest = some 83 ∧
    (serve (hot good start) 1 2).hit = some 11 ∧
    (serve (hot good finish) 0 2).hit = some 9 ∧
    (serve (hot good finish) 0 3).hit = some 17 ∧
    (serve (hot good finish) 0 8).hit = none ∧
    (hot good finish).cell 1 = none ∧ (hot good finish).cell 2 = some [] ∧
    commit (hot good start) (hot good nextH) 0 2 = none ∧
    commit (hot good nextH) (hot good finish) 0 2 = none ∧
    commit (hot good nextH) (hot good finish) 1 2 = none ∧
    commit (hot good nextH) (hot good finish) 2 2 =
      some (serve (hot good finish) 2 2) ∧
    commit (hot good finish) (hot good finish) 0 2 =
      some (serve (cold good nobody finish) 0 2) := by
  have hg : Exogenous good := ⟨fun p ps => 10 * p + ps.headD 0, fun _ _ => rfl⟩
  refine ⟨hg, projection hg, foreign_ports hg, (miss_iff good).mpr hg, projection hg _ _, ?_⟩
  decide

-- A foreign retry changes promotion even though no directory entry changes.
def countRaw : Policy Nat := fun _ h => h.length
def once : Hist := [.put 0 ⟨1, 2, 9⟩]
def twice : Hist := .put 0 ⟨1, 2, 9⟩ :: once

theorem retry_leak :
    hot countRaw once = hot countRaw twice ∧
    (serve (hot countRaw (.adopt 5 :: once)) 1 4).hit = none ∧
    (serve (hot countRaw (.adopt 5 :: twice)) 1 4).hit = none ∧
    (hot countRaw (.adopt 5 :: once)).manifest = some 1 ∧
    (hot countRaw (.adopt 5 :: twice)).manifest = some 2 ∧
    ¬ Exogenous countRaw ∧ ¬ MissOnly countRaw ∧ ¬ Strict countRaw ∧ ¬ Commutes countRaw := by
  have bad : ¬ Exogenous countRaw := by
    rintro ⟨f, hf⟩
    have eq : countRaw 5 once = countRaw 5 twice := (hf 5 once).trans (hf 5 twice).symm
    exact (by decide : countRaw 5 once ≠ countRaw 5 twice) eq
  exact ⟨(delayed_retry countRaw 0 [] [] ⟨1, 2, 9⟩ ⟨1, 2, 9⟩ rfl).symm,
    by decide, by decide, rfl, rfl, bad, fun h => bad ((miss_iff _).mp h),
    fun h => bad ((strict_iff _).mp h), fun h => bad ((projection_iff _).mp h)⟩

#print axioms pub_lift
#print axioms canonical_policy
#print axioms split_replay
#print axioms public_replay
#print axioms projection
#print axioms hot_cold
#print axioms double_seal
#print axioms erase_absorbs
#print axioms delayed_retry
#print axioms strip_public
#print axioms strip_private
#print axioms filtered_square
#print axioms foreign_ports
#print axioms masked_survivor
#print axioms miss_separates
#print axioms misses_force_public
#print axioms strict_iff
#print axioms miss_iff
#print axioms projection_iff
#print axioms directory_iff
#print axioms grows_trans
#print axioms advances_step
#print axioms advances_trace
#print axioms no_aba
#print axioms stale_iff
#print axioms commit_cold
#print axioms retry_read
#print axioms foreign_commit
#print axioms realized
#print axioms retry_leak

end JubileeV5.M03
