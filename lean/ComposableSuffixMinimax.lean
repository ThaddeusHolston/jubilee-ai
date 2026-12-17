import Init

/-!
V4-M01. Exact size of a deterministic, canonical, ordered segment summary.
Products act right to left. The counted resource is the alphabet, not table space.
The concrete quotient operations below do not need a representative selector.
-/
set_option autoImplicit false

namespace Suffix

class Laws (G : Type) where
  unitG : G
  prod : G → G → G
  back : G → G
  assoc : ∀ x y z, prod (prod x y) z = prod x (prod y z)
  left : ∀ x, prod unitG x = x
  right : ∀ x, prod x unitG = x
  il : ∀ x, prod (back x) x = unitG
  ir : ∀ x, prod x (back x) = unitG

open Laws
local infixl:70 " ⋆ " => Laws.prod
variable {G I X : Type} [Laws G]

theorem undoL (a b : G) : back a ⋆ (a ⋆ b) = b := by
  rw [← assoc, il, left]

theorem undoR (a b : G) : a ⋆ (back a ⋆ b) = b := by
  rw [← assoc, ir, left]

theorem invUnique (a b : G) (h : a ⋆ b = unitG) : back a = b := by
  rw [← undoL a b, h, right]

theorem invInv (a : G) : back (back a) = a := invUnique _ _ (il a)

theorem invProd (a b : G) : back (a ⋆ b) = back b ⋆ back a := by
  apply invUnique
  rw [assoc, undoR, ir]

def conj (a b : G) := a ⋆ b ⋆ back a

theorem conjProd (a b c : G) : conj (a ⋆ b) c = conj a (conj b c) := by
  simp only [conj, invProd, assoc]

theorem conjUnit (a : G) : conj unitG a = a := by
  have h : back (unitG : G) = unitG := invUnique _ _ (left _)
  rw [conj, h, left, right]

theorem conjInj (a u v : G) : conj a u = conj a v ↔ u = v := by
  constructor
  · intro h
    have e := congrArg (conj (back a)) h
    simpa only [← conjProd, il, conjUnit] using e
  · exact congrArg (conj a)

theorem conjFix (a b : G) : conj a b = b ↔ a ⋆ b = b ⋆ a := by
  constructor
  · intro h
    have t := congrArg (fun z => z ⋆ a) h
    simpa only [conj, assoc, il, right] using t
  · intro h
    rw [conj, h, assoc, ir, right]

/-- The edit itself is a group element. The transport is its conjugated inverse. -/
def debit (s k : G) := back (conj s k)

structure Action (G X : Type) [Laws G] where
  run : G → X → X
  seq : ∀ g h z, run (g ⋆ h) z = run g (run h z)
  idle : ∀ z, run unitG z = z

def Faithful (A : Action G X) := ∀ x y, (∀ z, A.run x z = A.run y z) → x = y

theorem amendment (s k p : G) : debit s k ⋆ (s ⋆ (k ⋆ p)) = s ⋆ p := by
  have h : conj s k ⋆ (s ⋆ p) = s ⋆ (k ⋆ p) := by
    rw [conj, assoc, undoL, assoc]
  exact (congrArg (fun a => debit s k ⋆ a) h.symm).trans (undoL _ _)

theorem hot_eq_cold (A : Action G X) (s k : G) (p : X) :
    A.run (debit s k) (A.run s (A.run k p)) = A.run s p := by
  have h := amendment s k unitG
  rw [right, right] at h
  rw [← A.seq s, ← A.seq, h]

/-- A live-image contract forces the entire answer map because every state occurs. -/
theorem forced (A : Action G X) (s k : G) (d : X → X)
    (h : ∀ p, d (A.run s (A.run k p)) = A.run s p) (z : X) :
    d z = A.run (debit s k) z := by
  let p := A.run (back k) (A.run (back s) z)
  have hz : A.run s (A.run k p) = z := by
    unfold p
    rw [← A.seq k, ir, A.idle, ← A.seq, ir, A.idle]
  rw [← hz, h, hot_eq_cold]

def Central (E : I → G) (d : G) := ∀ i, d ⋆ E i = E i ⋆ d

def Core (E : I → G) (d : G) := ∀ r : G, Central E (back r ⋆ d ⋆ r)

def Ctx (E : I → G) (x y : G) :=
  ∀ l r i, debit (l ⋆ (x ⋆ r)) (E i) = debit (l ⋆ (y ⋆ r)) (E i)

theorem debit_iff (x y k : G) :
    debit x k = debit y k ↔ (back y ⋆ x) ⋆ k = k ⋆ (back y ⋆ x) := by
  have h : debit x k = debit y k ↔ conj x k = conj y k := by
    constructor
    · intro he
      simpa only [debit, invInv] using congrArg back he
    · exact congrArg back
  rw [h, ← conjInj (back y), ← conjProd, ← conjProd, il, conjUnit, conjFix]

theorem sandwich (l x y r : G) :
    back (l ⋆ (y ⋆ r)) ⋆ (l ⋆ (x ⋆ r)) = back r ⋆ (back y ⋆ x) ⋆ r := by
  rw [invProd, assoc, undoL, invProd]
  simp only [assoc]

/-- The right multipliers alone determine the test. R need not be closed here. -/
theorem restricted_iff (E : I → G) (R : G → Prop) (x y : G) :
    (∀ l r, R r → ∀ i, debit (l ⋆ (x ⋆ r)) (E i) = debit (l ⋆ (y ⋆ r)) (E i)) ↔
    ∀ r, R r → Central E (back r ⋆ (back y ⋆ x) ⋆ r) := by
  constructor
  · intro h r hr i
    have a := (debit_iff _ _ _).mp (h unitG r hr i)
    rwa [sandwich] at a
  · intro h l r hr i
    rw [debit_iff, sandwich]
    exact h r hr i

theorem ctx_iff_core (E : I → G) (x y : G) :
    Ctx E x y ↔ Core E (back y ⋆ x) := by
  simpa only [Ctx, Core, forall_const] using restricted_iff E (fun _ => True) x y

theorem contextual_debit_iff (A : Action G X) (hf : Faithful A) (E : I → G) (x y : G) :
    (∀ l r i z, A.run (debit (l ⋆ (x ⋆ r)) (E i)) z =
      A.run (debit (l ⋆ (y ⋆ r)) (E i)) z) ↔ Core E (back y ⋆ x) := by
  rw [← ctx_iff_core]
  exact ⟨fun h l r i => hf _ _ (h l r i), fun h l r i z => congrArg (fun a => A.run a z) (h l r i)⟩

def ctxSetoid (E : I → G) : Setoid G where
  r := Ctx E
  iseqv := ⟨fun _ _ _ _ => rfl, fun h l r i => (h l r i).symm,
    fun h k l r i => (h l r i).trans (k l r i)⟩

theorem ctx_prod (E : I → G) {x x' y y' : G}
    (h : Ctx E x x') (j : Ctx E y y') : Ctx E (x ⋆ y) (x' ⋆ y') := by
  intro l r i
  have a := h l (y ⋆ r) i
  have b := j (l ⋆ x') r i
  simp only [assoc] at a b ⊢
  exact a.trans b

abbrev Tag (E : I → G) := Quotient (ctxSetoid E)
def tag (E : I → G) (x : G) : Tag E := Quotient.mk _ x

theorem tag_eq_iff (E : I → G) (x y : G) :
    tag E x = tag E y ↔ Core E (back y ⋆ x) :=
  (Iff.intro (fun h => Quotient.exact h) (fun h => Quotient.sound (s := ctxSetoid E) h) : tag E x = tag E y ↔ Ctx E x y).trans
    (ctx_iff_core E x y)

def merge (E : I → G) (a b : Tag E) : Tag E :=
  Quotient.liftOn₂ a b (fun x y => tag E (x ⋆ y))
    (fun _ _ _ _ hx hy => Quotient.sound (ctx_prod E hx hy))

def correction (E : I → G) (t : Tag E) (i : I) : G :=
  Quotient.liftOn t (fun x => debit x (E i)) (by
    intro x y h
    have e : Ctx E x y := h
    simpa only [left, right] using e unitG unitG i)

theorem tag_amend (E : I → G) (s p : G) (i : I) :
    merge E (tag E (correction E (tag E s) i)) (tag E (s ⋆ (E i ⋆ p))) =
      tag E (s ⋆ p) :=
  congrArg (tag E) (amendment s (E i) p)

structure Machine (G I X M : Type) where
  enc : G → M
  join : M → M → M
  read : M → I → X → X

variable {M : Type}

structure Correct (A : Action G X) (E : I → G) (m : Machine G I X M) : Prop where
  combine : ∀ x y, m.join (m.enc x) (m.enc y) = m.enc (x ⋆ y)
  cold : ∀ s i p, m.read (m.enc s) i (A.run s (A.run (E i) p)) = A.run s p

def encoder (A : Action G X) (E : I → G) : Machine G I X (Tag E) :=
  ⟨tag E, merge E, fun t i => A.run (correction E t i)⟩

theorem quotient_upper (A : Action G X) (E : I → G) : Correct A E (encoder A E) :=
  ⟨fun _ _ => rfl, fun s i p => hot_eq_cold A s (E i) p⟩

theorem collision_lower (A : Action G X) (hf : Faithful A) (E : I → G)
    (m : Machine G I X M) (ok : Correct A E m) {x y : G} (h : m.enc x = m.enc y) :
    tag E x = tag E y := by
  rw [tag_eq_iff, ← contextual_debit_iff A hf]
  intro l r i z
  have hd (s : G) := forced A s (E i) (m.read (m.enc s) i) (ok.cold s i) z
  have he : m.enc (l ⋆ (x ⋆ r)) = m.enc (l ⋆ (y ⋆ r)) := by
    rw [← ok.combine, ← ok.combine x, h, ok.combine, ok.combine]
  rw [← hd, ← hd, he]

/-! Finite counting from a covering list. The list may contain duplicates. -/
section Count
variable {S T U V : Type}

def uniqueList [DecidableEq T] : List T → List T
  | [] => []
  | a :: xs =>
      let t := uniqueList xs
      if a ∈ t then t else a :: t

theorem uniqueList_spec [DecidableEq T] (xs : List T) :
    (uniqueList xs).Nodup ∧ ∀ a, a ∈ uniqueList xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [uniqueList]
  | cons a xs ih =>
    rw [uniqueList]
    split
    · rename_i h
      refine ⟨ih.1, fun b => ?_⟩
      rw [List.mem_cons, ← ih.2]
      exact ⟨Or.inr, fun t => t.elim (fun e => e.symm ▸ h) id⟩
    · rename_i h
      exact ⟨List.nodup_cons.mpr ⟨h, ih.1⟩, fun b => by simp only [List.mem_cons, ih.2]⟩

open scoped Classical in
noncomputable def alphabet (xs : List S) (f : S → T) := uniqueList (xs.map f)

/-- A functional relation has a table, with arbitrary defaults off its domain. -/
theorem table [Nonempty V] (R : U → V → Prop)
    (h : ∀ u v w, R u v → R u w → v = w) :
    ∃ d : U → V, ∀ u v, R u v → d u = v := by
  classical
  have ex (u : U) : ∃ v, ∀ w, R u w → v = w := by
    by_cases hu : ∃ v, R u v
    · obtain ⟨v, hv⟩ := hu
      exact ⟨v, fun w hw => h u v w hv hw⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty V), fun w hw => (hu ⟨w, hw⟩).elim⟩
  exact ⟨fun u => Classical.choose (ex u), fun u => Classical.choose_spec (ex u)⟩

theorem count_lower [Nonempty T] (xs : List S) (f : S → T) {b : Nat} (c : S → Fin b)
    (h : ∀ x y, c x = c y → f x = f y) : (alphabet xs f).length ≤ b := by
  classical
  obtain ⟨d, hd⟩ := table (fun u v => ∃ x, c x = u ∧ f x = v) (by
    rintro _ _ _ ⟨x, rfl, rfl⟩ ⟨y, hy, rfl⟩
    exact h x y hy.symm)
  have sub : alphabet xs f ⊆ (List.finRange b).map d := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ((uniqueList_spec (xs.map f)).2 v |>.mp hv)
    exact List.mem_map.mpr ⟨c x, List.mem_finRange _, hd _ _ ⟨x, rfl, rfl⟩⟩
  simpa only [alphabet, List.length_map, List.length_finRange] using
    (uniqueList_spec (xs.map f)).1.length_le_of_subset sub

theorem number_classes (xs : List S) (all : ∀ x, x ∈ xs) (f : S → T) {b : Nat}
    (h : (alphabet xs f).length ≤ b) :
    ∃ c : S → Fin b, ∀ x y, c x = c y ↔ f x = f y := by
  classical
  let ts := alphabet xs f
  have small (x : S) : ts.idxOf (f x) < ts.length := by
    apply List.idxOf_lt_length_of_mem
    exact ((uniqueList_spec (xs.map f)).2 _).mpr (List.mem_map.mpr ⟨x, all x, rfl⟩)
  let c (x : S) : Fin b := ⟨ts.idxOf (f x), Nat.lt_of_lt_of_le (small x) h⟩
  refine ⟨c, fun x y => ?_⟩
  constructor
  · intro e
    have he : ts.idxOf (f x) = ts.idxOf (f y) := congrArg Fin.val e
    have hx := List.getElem_idxOf (small x)
    have eq : (⟨_, small x⟩ : Fin ts.length) = ⟨_, small y⟩ := Fin.ext he
    exact hx.symm.trans ((congrArg ts.get eq).trans (List.getElem_idxOf (small y)))
  · intro e
    exact Fin.ext (congrArg ts.idxOf e)

theorem representative [Nonempty S] (c : S → M) :
    ∃ rep : M → S, ∀ x, c (rep (c x)) = c x := by
  classical
  have ex (m : M) : ∃ x, ∀ y, c y = m → c x = c y := by
    by_cases hm : ∃ y, c y = m
    · obtain ⟨y, hy⟩ := hm
      exact ⟨y, fun _ he => hy.trans he.symm⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty S), fun y h => (hm ⟨y,h⟩).elim⟩
  exact ⟨fun m => Classical.choose (ex m), fun x => Classical.choose_spec (ex (c x)) x rfl⟩

end Count

theorem finite_minimax (A : Action G X) (hf : Faithful A) (E : I → G)
    (xs : List G) (all : ∀ x, x ∈ xs) (b : Nat) :
    (∃ m : Machine G I X (Fin b), Correct A E m) ↔ (alphabet xs (tag E)).length ≤ b := by
  constructor
  · rintro ⟨m, hm⟩
    letI : Nonempty (Tag E) := ⟨tag E unitG⟩
    exact count_lower xs (tag E) m.enc (fun _ _ h => collision_lower A hf E m hm h)
  · intro h
    obtain ⟨c, hc⟩ := number_classes xs all (tag E) h
    letI : Nonempty G := ⟨unitG⟩
    obtain ⟨r, hr⟩ := representative c
    have same (x : G) : tag E (r (c x)) = tag E x := (hc _ _).mp (hr x)
    refine ⟨⟨c, fun a b => c (r a ⋆ r b), fun a i => A.run (correction E (tag E (r a)) i)⟩,
      ?_, ?_⟩
    · intro x y
      apply (hc (r (c x) ⋆ r (c y)) (x ⋆ y)).mpr
      change merge E (tag E (r (c x))) (tag E (r (c y))) = merge E (tag E x) (tag E y)
      rw [same, same]
    · intro s i p
      change A.run (correction E (tag E (r (c s))) i) _ = _
      rw [same]
      exact hot_eq_cold A s (E i) p

/-! Shared queries can have partial, even inconsistent, required answers.
Only legal pairs/updates constrain the tables. There is no side channel. -/
section Partial
variable {S Q Y U : Type}

structure Stable (F : S → Q → Y → Prop) (B : S → S → S → Prop)
    (D : U → S → S → Prop) (c : S → M) : Prop where
  safe : ∀ x y q v w, c x = c y → F x q v → F y q w → v = w
  binary : ∀ x y z a b d, c x = c a → c y = c b → B x y z → B a b d → c z = c d
  unary : ∀ u x y z w, c x = c y → D u x z → D u y w → c z = c w

def Realizes (F : S → Q → Y → Prop) (B : S → S → S → Prop) (D : U → S → S → Prop)
    (c : S → M) :=
  ∃ (read : M → Q → Y) (join : M → M → M) (edit : U → M → M),
    (∀ x q v, F x q v → read (c x) q = v) ∧
    (∀ x y z, B x y z → join (c x) (c y) = c z) ∧
    (∀ u x z, D u x z → edit u (c x) = c z)

theorem stable_iff [Nonempty Y] [Nonempty M] (F : S → Q → Y → Prop)
    (B : S → S → S → Prop) (D : U → S → S → Prop) (c : S → M) :
    Realizes F B D c ↔ Stable F B D c := by
  constructor
  · rintro ⟨read, join, edit, hr, hj, he⟩
    constructor
    · intro x y q v w h a b
      rw [← hr _ _ _ a, ← hr _ _ _ b, h]
    · intro x y z a b d h k e f
      rw [← hj _ _ _ e, ← hj _ _ _ f, h, k]
    · intro u x y z w h e f
      rw [← he _ _ _ e, ← he _ _ _ f, h]
  · intro h
    obtain ⟨read, hr⟩ := table (fun p : M × Q => fun v => ∃ x, c x = p.1 ∧ F x p.2 v) (by
      rintro _ _ _ ⟨x, hx, a⟩ ⟨y, hy, b⟩
      exact h.safe _ _ _ _ _ (hx.trans hy.symm) a b)
    obtain ⟨join, hj⟩ := table (fun p : M × M => fun v =>
      ∃ x y z, c x = p.1 ∧ c y = p.2 ∧ B x y z ∧ c z = v) (by
      rintro _ _ _ ⟨x,y,z,hx,hy,e,rfl⟩ ⟨a,b,d,ha,hb,f,rfl⟩
      exact h.binary _ _ _ _ _ _ (hx.trans ha.symm) (hy.trans hb.symm) e f)
    obtain ⟨edit, he⟩ := table (fun p : U × M => fun v =>
      ∃ x z, c x = p.2 ∧ D p.1 x z ∧ c z = v) (by
      rintro _ _ _ ⟨x,z,hx,e,rfl⟩ ⟨y,w,hy,f,rfl⟩
      exact h.unary _ _ _ _ _ (hx.trans hy.symm) e f)
    exact ⟨fun m q => read (m,q), fun a b => join (a,b), fun u a => edit (u,a),
      fun x q v e => hr _ _ ⟨x,rfl,e⟩, fun x y z e => hj _ _ ⟨x,y,z,rfl,rfl,e,rfl⟩,
      fun u x z e => he _ _ ⟨x,z,rfl,e,rfl⟩⟩

end Partial

/-! Exact partial-image price with total group merges. No transitivity of
compatibility is assumed. Each admissible normal subgroup is a candidate. -/

structure Normal (G : Type) [Laws G] where
  mem : G → Prop
  id_mem : mem unitG
  mul_mem : ∀ a b, mem a → mem b → mem (a ⋆ b)
  inv_mem : ∀ a, mem a → mem (back a)
  normal : ∀ r a, mem a → mem (back r ⋆ a ⋆ r)

def Cong (c : G → M) :=
  ∀ x y a b, c x = c y → c a = c b → c (x ⋆ a) = c (y ⋆ b)

def kernel (c : G → M) (h : Cong c) : Normal G where
  mem x := c x = c unitG
  id_mem := rfl
  mul_mem := by
    intro a b ha hb
    simpa only [left] using h a unitG b unitG ha hb
  inv_mem := by
    intro a ha
    have e := h (back a) (back a) a unitG rfl ha
    rw [il, right] at e
    exact e.symm
  normal := by
    intro r a ha
    have e := h _ _ r r (h (back r) (back r) a unitG rfl ha) rfl
    rwa [right, il] at e

theorem kernel_iff (c : G → M) (h : Cong c) (x y : G) :
    c x = c y ↔ (kernel c h).mem (back y ⋆ x) := by
  change _ ↔ c (back y ⋆ x) = c unitG
  constructor
  · intro e
    simpa only [il] using h (back y) (back y) x y rfl e
  · intro e
    simpa only [undoR, right] using h y y _ _ rfl e

def coreNormal (E : I → G) : Normal G :=
  kernel (tag E) (by
    intro x y a b h j
    change merge E (tag E x) (tag E a) = merge E (tag E y) (tag E b)
    rw [h,j])

theorem core_mem (E : I → G) (x : G) : (coreNormal E).mem x ↔ Core E x := by
  change tag E x = tag E unitG ↔ _
  have h : back (unitG : G) = unitG := invUnique _ _ (left _)
  rw [tag_eq_iff, h, left]

namespace Normal
variable (N : Normal G)

def coset (x : G) := fun z => N.mem (back x ⋆ z)

theorem sym (x y : G) (h : N.mem (back y ⋆ x)) : N.mem (back x ⋆ y) := by
  have e := N.inv_mem _ h
  rwa [invProd, invInv] at e

theorem trans (x y z : G) (h : N.mem (back y ⋆ x)) (k : N.mem (back z ⋆ y)) :
    N.mem (back z ⋆ x) := by
  have e := N.mul_mem _ _ k h
  rwa [assoc, undoR] at e

theorem coset_eq (x y : G) : N.coset x = N.coset y ↔ N.mem (back y ⋆ x) := by
  constructor
  · intro e
    change N.coset y x
    rw [← e, coset, il]
    exact N.id_mem
  · intro h
    funext z
    exact propext ⟨fun hz => N.trans z x y hz h, fun hz => N.trans z y x hz (N.sym x y h)⟩

theorem coset_cong : Cong N.coset := by
  intro x y a b h k
  rw [coset_eq] at h k ⊢
  have u := N.normal a _ h
  have v := N.mul_mem _ _ k u
  rw [assoc (back b) a, assoc (back a), undoR] at v
  rw [invProd]
  simpa only [assoc] using v

end Normal

section GroupPartial
variable {Q Y U : Type}

/-- Every reachable conflict difference must be avoided. Unary updates
need only respect equality when both transitions are legal. -/
def Admissible (N : Normal G) (F : G → Q → Y → Prop) (D : U → G → G → Prop) :=
  (∀ x y q v w, N.mem (back y ⋆ x) → F x q v → F y q w → v = w) ∧
  (∀ u x y z w, N.mem (back y ⋆ x) → D u x z → D u y w → N.mem (back w ⋆ z))

def multRel (x y z : G) := x ⋆ y = z

theorem partial_minimax [Nonempty Y] (F : G → Q → Y → Prop) (D : U → G → G → Prop)
    (xs : List G) (all : ∀ x, x ∈ xs) (b : Nat) [Nonempty (Fin b)] :
    (∃ c : G → Fin b, Realizes F multRel D c) ↔
    ∃ N : Normal G, Admissible N F D ∧ (alphabet xs N.coset).length ≤ b := by
  constructor
  · rintro ⟨c, h⟩
    have s := (stable_iff _ _ _ _).mp h
    have hc : Cong c := fun x y a d hx ha => s.binary x a _ y d _ hx ha rfl rfl
    refine ⟨kernel c hc, ⟨?_, ?_⟩, ?_⟩
    · intro x y q v w e
      exact s.safe x y q v w ((kernel_iff c hc x y).mpr e)
    · intro u x y z w e a d
      exact (kernel_iff c hc z w).mp (s.unary u x y z w ((kernel_iff c hc x y).mpr e) a d)
    · exact count_lower xs _ c (fun x y e =>
        ((kernel c hc).coset_eq x y).mpr ((kernel_iff c hc x y).mp e))
  · rintro ⟨N, ⟨safe, step⟩, small⟩
    obtain ⟨c,hc⟩ := number_classes xs all N.coset small
    have eq (x y : G) := (hc x y).trans (N.coset_eq x y)
    refine ⟨c, (stable_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
    · intro x y q v w h
      exact safe x y q v w ((eq x y).mp h)
    · intro x y z a d w h k u v
      unfold multRel at u v
      rw [← u, ← v, hc]
      exact N.coset_cong x a y d ((hc x a).mp h) ((hc y d).mp k)
    · intro u x y z w h a d
      exact (eq z w).mpr (step u x y z w ((eq x y).mp h) a d)

end GroupPartial

/-! A segment may have several realizable messages. Arbitrary adjacent
realizations must interoperate. Under total group products this buys no symbols. -/
section History
variable {Q Y U : Type}

def Shared (R : G → M → Prop) (x y : G) := ∃ m, R x m ∧ R y m

structure Cover (F : G → Q → Y → Prop) (D : U → G → G → Prop)
    (R : G → M → Prop) where
  total : ∀ x, ∃ m, R x m
  join : M → M → M
  read : M → Q → Y
  edit : U → M → M
  product : ∀ x y a b, R x a → R y b → R (x ⋆ y) (join a b)
  valid : ∀ x a q v, R x a → F x q v → read a q = v
  update : ∀ u x y a, R x a → D u x y → R y (edit u a)

variable {F : G → Q → Y → Prop} {D : U → G → G → Prop} {R : G → M → Prop}

theorem shared_refl (H : Cover F D R) (x : G) : Shared R x x := by
  obtain ⟨a,h⟩ := H.total x
  exact ⟨a,h,h⟩

theorem shared_mul (H : Cover F D R) {x y a b : G}
    (e : Shared R x y) (k : Shared R a b) : Shared R (x ⋆ a) (y ⋆ b) := by
  obtain ⟨m,hx,hy⟩ := e
  obtain ⟨n,ha,hb⟩ := k
  exact ⟨_, H.product _ _ _ _ hx ha, H.product _ _ _ _ hy hb⟩

/-- A common middle inverse turns two overlaps into one. -/
theorem shared_trans (H : Cover F D R) {x y z : G}
    (a : Shared R x y) (b : Shared R y z) : Shared R x z := by
  have h := shared_mul H (shared_mul H a (shared_refl H (back y))) b
  rwa [assoc, il, right, ir, left] at h

theorem normalize [Nonempty M] [Nonempty Y] (H : Cover F D R) :
    ∃ c : G → M, Realizes F multRel D c ∧ ∀ x y, c x = c y ↔ Shared R x y := by
  letI : Nonempty G := ⟨unitG⟩
  have symm {x y : G} : Shared R x y → Shared R y x := by
    rintro ⟨m,hx,hy⟩
    exact ⟨m,hy,hx⟩
  have eq (x y : G) : Shared R x = Shared R y ↔ Shared R x y := by
    constructor
    · intro h
      rw [h]
      exact shared_refl H y
    · intro h
      funext z
      exact propext ⟨shared_trans H (symm h), shared_trans H h⟩
  obtain ⟨rep, hr⟩ := representative (Shared R)
  let choose (x : G) := Classical.choose (H.total x)
  let c (x : G) := choose (rep (Shared R x))
  have hc (x y : G) : c x = c y ↔ Shared R x y := by
    constructor
    · intro h
      have hx : R (rep (Shared R x)) (c x) := Classical.choose_spec (H.total _)
      have hy : R (rep (Shared R y)) (c y) := Classical.choose_spec (H.total _)
      rw [h] at hx
      exact shared_trans H (symm ((eq _ _).mp (hr x)))
        (shared_trans H ⟨_,hx,hy⟩ ((eq _ _).mp (hr y)))
    · intro h
      exact congrArg (fun t => choose (rep t)) ((eq x y).mpr h)
  refine ⟨c, (stable_iff _ _ _ _).mpr ⟨?_,?_,?_⟩, hc⟩
  · intro x y q v w h f g
    obtain ⟨m,hx,hy⟩ := (hc _ _).mp h
    exact (H.valid _ _ _ _ hx f).symm.trans (H.valid _ _ _ _ hy g)
  · intro x y z a b d e f k l
    unfold multRel at k l
    rw [← k, ← l, hc]
    exact shared_mul H ((hc _ _).mp e) ((hc _ _).mp f)
  · intro u x y z w h k l
    obtain ⟨m,hx,hy⟩ := (hc _ _).mp h
    exact (hc _ _).mpr ⟨_, H.update _ _ _ _ hx k, H.update _ _ _ _ hy l⟩

theorem cover_minimax [Nonempty Y] (F : G → Q → Y → Prop) (D : U → G → G → Prop)
    (xs : List G) (all : ∀ x, x ∈ xs) (b : Nat) [Nonempty (Fin b)] :
    (∃ R : G → Fin b → Prop, Nonempty (Cover F D R)) ↔
      ∃ N : Normal G, Admissible N F D ∧ (alphabet xs N.coset).length ≤ b := by
  rw [← partial_minimax F D xs all b]
  constructor
  · rintro ⟨R,⟨H⟩⟩
    obtain ⟨c,ok,_⟩ := normalize H
    exact ⟨c,ok⟩
  · rintro ⟨c,read,join,edit,hr,hj,he⟩
    refine ⟨fun x m => c x = m, ⟨⟨fun x => ⟨c x,rfl⟩, join, read, edit, ?_,?_,?_⟩⟩⟩
    · rintro x y _ _ rfl rfl
      exact (hj x y _ rfl).symm
    · rintro x _ q v rfl h
      exact hr x q v h
    · rintro u x y _ rfl h
      exact (he u x y h).symm

end History

/-! Six actual permutations, encoded by i+3a for r^i s^a.
Here r = (012), s = (01). Suffixes are products of these maps. -/
namespace Six
abbrev P := Fin 6

def compose (x y : P) : P :=
  let i := (x.val + if x.val < 3 then y.val % 3 else 3 - y.val % 3) % 3
  let j := if (x.val < 3) = (y.val < 3) then 0 else 3
  ⟨(i + j) % 6, Nat.mod_lt _ (by decide)⟩

def inverse (x : P) : P := if x = 1 then 2 else if x = 2 then 1 else x

set_option maxRecDepth 4096 in
instance lawsP : Laws P where
  unitG := 0
  prod := compose
  back := inverse
  assoc := by decide
  left := by decide
  right := by decide
  il := by decide
  ir := by decide

def perm (x : P) (z : Fin 3) : Fin 3 :=
  ⟨(x.val + if x.val < 3 then z.val else 4 - z.val) % 3, Nat.mod_lt _ (by decide)⟩

def natural : Action P (Fin 3) where
  run := perm
  seq := by decide
  idle := by decide

theorem faithful : Faithful natural := by
  unfold Faithful
  decide

theorem split :
    (∀ z, perm (debit 0 (3 : P)) z = perm (debit 3 (3 : P)) z) ∧
    perm (debit ((0 : P) ⋆ 5) 3) 0 ≠ perm (debit ((3 : P) ⋆ 5) 3) 0 := by
  decide

theorem trivial_core (d : P) : Core (fun _ : Unit => (3 : P)) d ↔ d = 0 := by
  constructor
  · intro h
    have test : ∀ x : P, x ⋆ 3 = 3 ⋆ x →
        (back 5 ⋆ x ⋆ 5) ⋆ 3 = 3 ⋆ (back 5 ⋆ x ⋆ 5) → x = 0 := by decide
    have he := h unitG ()
    have hi : back (unitG : P) = unitG := invUnique _ _ (left _)
    rw [hi, left, right] at he
    exact test d he (h 5 ())
  · rintro rfl
    have t : ∀ r : P, (back r ⋆ 0 ⋆ r) ⋆ 3 = 3 ⋆ (back r ⋆ 0 ⋆ r) := by decide
    exact fun r _ => t r

def colour (x : P) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

/-- The three colours work for arbitrary public left extensions and
right extensions from {1,s}. Both operands cannot be arbitrary summaries. -/
theorem restricted_three :
    ∀ x y : P, colour x = colour y ↔
      ∀ l r : P, r = 0 ∨ r = 3 → debit (l ⋆ (x ⋆ r)) 3 = debit (l ⋆ (y ⋆ r)) 3 := by
  have test : ∀ x y : P, colour x = colour y ↔
      ∀ r : P, r = 0 ∨ r = 3 →
        (back r ⋆ (back y ⋆ x) ⋆ r) ⋆ 3 = 3 ⋆ (back r ⋆ (back y ⋆ x) ⋆ r) := by decide
  intro x y
  have h := restricted_iff (fun _ : Unit => (3 : P)) (fun r => r = 0 ∨ r = 3) x y
  constructor
  · exact fun e l r hr => h.mpr (fun a ha _ => (test x y).mp e a ha) l r hr ()
  · exact fun f => (test x y).mpr (fun a ha => h.mp (fun l r hr _ => f l r hr) a ha ())

/-- Now the states are group elements under the left regular action.
The same two pre-edit states are reachable for each suffix. -/
def reachable (p : P) := p = 0 ∨ p = 1
def live (x p : P) := x ⋆ (3 ⋆ p)
def partialRead (c : P → M) :=
  ∃ d : M → P → P, ∀ x p, reachable p → d (c x) (live x p) = x ⋆ p

theorem colour_works : partialRead colour := by
  have safe : ∀ x y p q : P, (p = 0 ∨ p = 1) → (q = 0 ∨ q = 1) →
      colour x = colour y → live x p = live y q → x ⋆ p = y ⋆ q := by decide
  obtain ⟨d, hd⟩ := table (fun t : Fin 3 × P => fun v =>
    ∃ x p, reachable p ∧ colour x = t.1 ∧ live x p = t.2 ∧ x ⋆ p = v) (by
      rintro _ _ _ ⟨x,p,hp,ex,ep,rfl⟩ ⟨y,q,hq,ey,eq,rfl⟩
      exact safe x y p q hp hq (ex.trans ey.symm) (ep.trans eq.symm))
  exact ⟨fun a z => d (a,z), fun x p hp => hd _ _ ⟨x,p,hp,rfl,rfl,rfl⟩⟩

theorem same_implies (c : P → M) (h : partialRead c) (x y p q : P)
    (hp : reachable p) (hq : reachable q) (e : c x = c y) (k : live x p = live y q) :
    x ⋆ p = y ⋆ q := by
  obtain ⟨d,hd⟩ := h
  rw [← hd _ _ hp, ← hd _ _ hq, e, k]

theorem injection_size {n b : Nat} (c : Fin n → Fin b)
    (inj : ∀ x y, c x = c y → x = y) : n ≤ b := by
  obtain ⟨d,hd⟩ := table (V := Option (Fin n)) (fun m t => ∃ x, c x = m ∧ some x = t) (by
    rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,hy,rfl⟩
    exact congrArg some (inj x y hy.symm))
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have sub : List.finRange (n+1) ⊆ (List.finRange b).map (fun m => (d m).getD 0) := by
      intro x _
      refine List.mem_map.mpr ⟨c x, List.mem_finRange _, ?_⟩
      rw [hd _ _ ⟨x,rfl,rfl⟩]
      rfl
    simpa only [List.length_map, List.length_finRange] using
      (List.nodup_finRange _).length_le_of_subset sub

theorem three_lower {b : Nat} (c : P → Fin b) (h : partialRead c) : 3 ≤ b := by
  let embed (i : Fin 3) : P := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
  have t : ∀ i j : Fin 3, (∀ p q : P, (p = 0 ∨ p = 1) → (q = 0 ∨ q = 1) →
      live (embed i) p = live (embed j) q → embed i ⋆ p = embed j ⋆ q) → i = j := by
    unfold embed
    decide
  exact injection_size (fun i => c (embed i)) (fun i j e => t i j
    (fun p q hp hq => same_implies c h _ _ p q hp hq e))

theorem rotation_forced (N : Normal P) (d : P) (nd : N.mem d) (ne : d ≠ 0) :
    N.mem 1 := by
  have t : ∀ a : P, a ≠ 0 → a = 1 ∨ a ⋆ a = 1 ∨
      (a ⋆ (back 1 ⋆ a ⋆ 1)) ⋆ (a ⋆ (back 1 ⋆ a ⋆ 1)) = 1 := by decide
  rcases t d ne with e | e | e
  · exact e ▸ nd
  · rw [← e]
    exact N.mul_mem _ _ nd nd
  · have h := N.mul_mem _ _ nd (N.normal 1 d nd)
    rw [← e]
    exact N.mul_mem _ _ h h

theorem six_lower {b : Nat} (c : P → Fin b) (h : partialRead c) (j : Cong c) : 6 ≤ b := by
  have forbid : ¬ (kernel c j).mem 1 := by
    intro e
    have same : c 1 = c 0 := e
    have a := same_implies c h 1 0 1 0 (Or.inr rfl) (Or.inl rfl) same (by decide)
    exact (by decide : (1 : P) ⋆ 1 ≠ 0 ⋆ 0) a
  apply injection_size c
  intro x y e
  have hn := (kernel_iff c j x y).mp e
  have hz : back y ⋆ x = unitG :=
    Classical.byContradiction (fun ne => forbid (rotation_forced _ _ hn ne))
  exact (undoR y x).symm.trans ((congrArg (fun a => y ⋆ a) hz).trans (right _))

theorem six_upper : partialRead (fun x => x) ∧ Cong (fun x : P => x) := by
  constructor
  · exact ⟨fun x z => debit x 3 ⋆ z, fun x p _ => amendment x 3 p⟩
  · rintro x y a b rfl rfl
    rfl

end Six

end Suffix

#print axioms Suffix.undoL
#print axioms Suffix.undoR
#print axioms Suffix.invUnique
#print axioms Suffix.invInv
#print axioms Suffix.invProd
#print axioms Suffix.conjProd
#print axioms Suffix.conjUnit
#print axioms Suffix.conjInj
#print axioms Suffix.conjFix
#print axioms Suffix.amendment
#print axioms Suffix.hot_eq_cold
#print axioms Suffix.forced
#print axioms Suffix.debit_iff
#print axioms Suffix.sandwich
#print axioms Suffix.restricted_iff
#print axioms Suffix.ctx_iff_core
#print axioms Suffix.contextual_debit_iff
#print axioms Suffix.ctx_prod
#print axioms Suffix.tag_eq_iff
#print axioms Suffix.tag_amend
#print axioms Suffix.quotient_upper
#print axioms Suffix.collision_lower
#print axioms Suffix.uniqueList_spec
#print axioms Suffix.table
#print axioms Suffix.count_lower
#print axioms Suffix.number_classes
#print axioms Suffix.representative
#print axioms Suffix.finite_minimax
#print axioms Suffix.stable_iff
#print axioms Suffix.kernel_iff
#print axioms Suffix.core_mem
#print axioms Suffix.Normal.sym
#print axioms Suffix.Normal.trans
#print axioms Suffix.Normal.coset_eq
#print axioms Suffix.Normal.coset_cong
#print axioms Suffix.partial_minimax
#print axioms Suffix.shared_refl
#print axioms Suffix.shared_mul
#print axioms Suffix.shared_trans
#print axioms Suffix.normalize
#print axioms Suffix.cover_minimax
#print axioms Suffix.Six.faithful
#print axioms Suffix.Six.split
#print axioms Suffix.Six.trivial_core
#print axioms Suffix.Six.restricted_three
#print axioms Suffix.Six.colour_works
#print axioms Suffix.Six.same_implies
#print axioms Suffix.Six.injection_size
#print axioms Suffix.Six.three_lower
#print axioms Suffix.Six.rotation_forced
#print axioms Suffix.Six.six_lower
#print axioms Suffix.Six.six_upper
