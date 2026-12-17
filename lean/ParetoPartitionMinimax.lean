import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Lattice.Fold

/- V3-A01. Mathematical declarations below carry [PROVED-LEAN].
   [DERIVED-ANALYTIC] Model conventions and boundaries are detailed in REPORT.md. -/
set_option autoImplicit false
namespace Law1
open scoped Classical
noncomputable section

variable {X Y Z : Type}

abbrev width [Fintype X] (f : X → Y) := Fintype.card (Set.range f)

theorem width_bounds [Fintype X] (f : X → Y) (start : X) :
    0 < width f ∧ width f ≤ Fintype.card X := by
  have : Nonempty (Set.range f) := ⟨Set.rangeFactorization f start⟩
  exact ⟨Fintype.card_pos, Fintype.card_range_le f⟩

def rep (f : X → Y) (y : Set.range f) : X := y.property.choose

theorem rep_spec (f : X → Y) (y : Set.range f) : f (rep f y) = y.val :=
  y.property.choose_spec

def rank [Fintype X] (f : X → Y) {m : ℕ} (h : width f ≤ m) (x : X) : Fin m :=
  Fin.castLE h (Fintype.equivFin (Set.range f) (Set.rangeFactorization f x))

theorem rank_eq [Fintype X] (f : X → Y) {m : ℕ} (h : width f ≤ m) (x y : X) :
    rank f h x = rank f h y ↔ f x = f y := by
  unfold rank
  rw [(Fin.castLE_injective h).eq_iff, (Fintype.equivFin _).injective.eq_iff]
  exact Subtype.ext_iff

theorem width_lower [Fintype X] [Fintype Z] (f : X → Y) (label : X → Z)
    (h : ∀ x y, label x = label y → f x = f y) : width f ≤ Fintype.card Z := by
  apply Fintype.card_le_of_injective (fun t : Set.range f => label (rep f t))
  intro u v e
  exact Subtype.ext ((rep_spec f u).symm.trans ((h _ _ e).trans (rep_spec f v)))

theorem strict_split [Fintype X] (f : X → Y) (g : X → Z)
    (h : ∀ x y, g x = g y → f x = f y)
    (bad : ¬ ∀ x y, f x = f y → g x = g y) : width f < width g := by
  let back : Set.range g → Set.range f := fun t => Set.rangeFactorization f (rep g t)
  have hb (x : X) : back (Set.rangeFactorization g x) = Set.rangeFactorization f x :=
    Subtype.ext (h _ _ (rep_spec g (Set.rangeFactorization g x)))
  apply Fintype.card_lt_of_surjective_not_injective back
  · rintro ⟨_, x, rfl⟩
    exact ⟨_, hb x⟩
  · intro hi
    apply bad
    intro x y e
    have he : back (Set.rangeFactorization g x) = back (Set.rangeFactorization g y) := by
      rw [hb, hb]
      exact Subtype.ext e
    exact congrArg Subtype.val (hi he)

section Refinement
variable {H A O : Type} (δ : H → A → H) (obs : H → O)

def refine_step (R : H → H → Prop) (x y : H) :=
  R x y ∧ ∀ a, R (δ x a) (δ y a)

def level : ℕ → H → H → Prop
  | 0 => fun x y => obs x = obs y
  | n+1 => refine_step δ (level n)

theorem level_equiv (n : ℕ) : Equivalence (level δ obs n) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  | succ n ih =>
    exact ⟨fun x => ⟨ih.refl x, fun _ => ih.refl _⟩,
      fun h => ⟨ih.symm h.1, fun a => ih.symm (h.2 a)⟩,
      fun h k => ⟨ih.trans h.1 k.1, fun a => ih.trans (h.2 a) (k.2 a)⟩⟩

theorem level_eq (n : ℕ) (x y : H) :
    level δ obs n x = level δ obs n y ↔ level δ obs n x y := by
  have e := level_equiv δ obs n
  constructor
  · intro h
    rw [h]
    exact e.refl _
  · intro h
    funext z
    exact propext ⟨e.trans (e.symm h), e.trans h⟩

def Fixed (n : ℕ) := level δ obs n = level δ obs (n+1)

theorem more_blocks [Fintype H] (n : ℕ) (hn : ¬ Fixed δ obs n) :
    width (level δ obs n) < width (level δ obs (n+1)) := by
  apply strict_split
  · intro x y h
    exact (level_eq _ _ _ _ _).mpr (((level_eq δ obs (n+1) x y).mp h).1)
  · intro back
    apply hn
    funext x y
    exact propext ⟨fun h => (level_eq _ _ (n+1) _ _).mp
      (back x y ((level_eq _ _ n _ _).mpr h)), fun h => h.1⟩

theorem split_count [Fintype H] (start : H) (n : ℕ) (hn : ¬ Fixed δ obs n) :
    n+2 ≤ width (level δ obs (n+1)) := by
  induction n with
  | zero =>
    have h := (width_bounds (level δ obs 0) start).1
    exact Nat.succ_le_of_lt (lt_of_le_of_lt h (more_blocks _ _ 0 hn))
  | succ n ih =>
    have prev : ¬ Fixed δ obs n := fun e => hn (congrArg (refine_step δ) e)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih prev) (more_blocks _ _ _ hn))

theorem termination [Fintype H] (start : H) :
    Fixed δ obs (Fintype.card H - 1) := by
  by_contra h
  have lo := split_count δ obs start _ h
  have hi := (width_bounds (level δ obs (Fintype.card H - 1 + 1)) start).2
  omega

def Future (x y : H) := ∀ w : List A, obs (w.foldl δ x) = obs (w.foldl δ y)

theorem fixed_future (n : ℕ) (hf : Fixed δ obs n) (x y : H) :
    level δ obs n x y ↔ Future δ obs x y := by
  constructor
  · intro he w
    induction w generalizing x y with
    | nil =>
      change obs x = obs y
      suffices ∀ k, level δ obs k x y → obs x = obs y from this n he
      intro k
      induction k with
      | zero => exact id
      | succ k ih => exact fun h => ih h.1
    | cons a w ih =>
      unfold Fixed at hf
      rw [hf] at he
      exact ih _ _ (he.2 a)
  · suffices ∀ k u v, Future δ obs u v → level δ obs k u v from this n x y
    intro k
    induction k with
    | zero => exact fun _ _ h => h []
    | succ k ih =>
      exact fun _ _ h => ⟨ih _ _ h, fun a => ih _ _ (fun w => h (a :: w))⟩

end Refinement

section Machines
variable {H A Y : Type}

structure Spec (H A Y : Type) where
  start : H
  step : H → A → H
  reach : ∀ x, ∃ w : List A, w.foldl step start = x
  D : H → H → Prop
  equivD : Equivalence D
  serve : A → Prop
  allowed : H → A → Y → Prop
  preserve : H → A → A → Prop
  deletion : A → Prop
  cold : H → A → H
  loss : (H → A → Y) → ℕ

variable (p : Spec H A Y) (g : H → A → Y) (S : H → H)

structure Valid : Prop where
  legal : ∀ x a, p.allowed x a (g x a)
  protected_eq : ∀ x a q, p.preserve x a q → g (p.step x a) q = g x q
  cold_eq : ∀ x a, p.deletion a → Future p.step g (p.step x a) (p.cold x a)
  private_eq : ∀ x y, p.D x y → S x = S y
  read_eq : ∀ x y, S x = S y → ∀ q, p.serve q → g x q = g y q

def view (x : H) := (S x, g x)

structure Machine (A Y : Type) (m n : ℕ) where
  initial : Fin m × Fin n
  tick : Fin m × Fin n → A → Fin m × Fin n
  read : Fin m → A → Y
  emit : Fin m × Fin n → A → Y

variable {m n : ℕ}
def atRef (w : List A) := w.foldl p.step p.start
def atM (M : Machine A Y m n) (w : List A) := w.foldl M.tick M.initial

structure Realizes (M : Machine A Y m n) : Prop where
  partition : ∀ w v, (atM M w).1 = (atM M v).1 ↔ S (atRef p w) = S (atRef p v)
  answers : ∀ w, M.emit (atM M w) = g (atRef p w)
  onlyServe : ∀ w q, p.serve q → M.read (atM M w).1 q = g (atRef p w) q

variable [Fintype H]

def J := level p.step (view g S) (Fintype.card H - 1)

theorem J_future (x y : H) :
    J p g S x = J p g S y ↔ Future p.step (view g S) x y :=
  (level_eq _ _ _ _ _).trans (fixed_future _ _ _ (termination _ _ p.start) x y)

def fiber (s : H) (u : {x // S x = s}) := J p g S u.val

def peak := Finset.univ.sup (fun s => width (fiber p g S s))

theorem peak_iff : peak p g S ≤ n ↔ ∀ s, width (fiber p g S s) ≤ n := by
  simp only [peak, Finset.sup_le_iff, Finset.mem_univ, true_implies]

def chosen (x : H) := (p.reach x).choose

omit [Fintype H] in
theorem chosen_spec (x : H) : atRef p (chosen p x) = x := (p.reach x).choose_spec

theorem collision {M : Machine A Y m n} (r : Realizes p g S M) (w v : List A)
    (e : atM M w = atM M v) : J p g S (atRef p w) = J p g S (atRef p v) := by
  apply (J_future _ _ _ _ _).mpr
  intro u
  have h : atM M (w ++ u) = atM M (v ++ u) := by
    unfold atM at *
    rw [List.foldl_append, List.foldl_append, e]
  have hv : view g S (atRef p (w ++ u)) = view g S (atRef p (v ++ u)) :=
    Prod.ext ((r.partition _ _).mp (congrArg Prod.fst h))
      ((r.answers _).symm.trans ((congrArg M.emit h).trans (r.answers _)))
  simpa only [atRef, List.foldl_append] using hv

theorem lower {M : Machine A Y m n} (r : Realizes p g S M) :
    width S ≤ m ∧ peak p g S ≤ n := by
  constructor
  · rw [← Fintype.card_fin m]
    apply width_lower S (fun x => (atM M (chosen p x)).1)
    intro x y h
    simpa only [chosen_spec] using (r.partition (chosen p x) (chosen p y)).mp h
  · apply (peak_iff _ _ _).mpr
    intro s
    rw [← Fintype.card_fin n]
    apply width_lower _ (fun u => (atM M (chosen p u.val)).2)
    intro x y h
    have hs := (r.partition (chosen p x.val) (chosen p y.val)).mpr (by
      rw [chosen_spec, chosen_spec, x.property, y.property])
    have hc := collision _ _ _ r _ _ (Prod.ext hs h)
    rw [chosen_spec, chosen_spec] at hc
    exact hc

def localRank (hn : peak p g S ≤ n) (x : H) : Fin n :=
  rank (fiber p g S (S x)) ((peak_iff _ _ _).mp hn (S x)) ⟨x, rfl⟩

theorem localRank_spec (hn : peak p g S ≤ n) (x y : H) (h : S x = S y) :
    localRank p g S hn x = localRank p g S hn y ↔ J p g S x = J p g S y := by
  have aux (s : H) (z : H) (e : S z = s) :
      localRank p g S hn z =
        rank (fiber p g S s) ((peak_iff _ _ _).mp hn s) ⟨z,e⟩ := by
    subst s
    rfl
  rw [aux (S y) x h, aux (S y) y rfl, rank_eq]
  rfl

def pack (hm : width S ≤ m) (hn : peak p g S ≤ n) (x : H) :=
  (rank S hm x, localRank p g S hn x)

theorem pack_spec (hm : width S ≤ m) (hn : peak p g S ≤ n) (x y : H) :
    pack p g S hm hn x = pack p g S hm hn y ↔ Future p.step (view g S) x y := by
  rw [← J_future]
  constructor
  · intro e
    have hs := (rank_eq S hm x y).mp (congrArg Prod.fst e)
    exact (localRank_spec _ _ _ hn x y hs).mp (congrArg Prod.snd e)
  · intro e
    have hs : S x = S y := congrArg Prod.fst (((J_future _ _ _ x y).mp e) [])
    exact Prod.ext ((rank_eq S hm x y).mpr hs) ((localRank_spec _ _ _ hn x y hs).mpr e)

def lookup (start : X) (f : X → Z) (z : Z) : X :=
  if h : ∃ x, f x = z then h.choose else start

theorem lookup_spec (start : X) (f : X → Z) (x : X) :
    f (lookup start f (f x)) = f x := by
  have h : ∃ y, f y = f x := ⟨x,rfl⟩
  rw [lookup, dite_eq_left h]
  exact h.choose_spec

def synth (hm : width S ≤ m) (hn : peak p g S ≤ n) : Machine A Y m n where
  initial := pack p g S hm hn p.start
  tick z a := pack p g S hm hn (p.step (lookup p.start (pack p g S hm hn) z) a)
  read s := g (lookup p.start (rank S hm) s)
  emit z := g (lookup p.start (pack p g S hm hn) z)

theorem trace_agreement (hm : width S ≤ m) (hn : peak p g S ≤ n) (w : List A) (x : H) :
    w.foldl (synth p g S hm hn).tick (pack p g S hm hn x) =
      pack p g S hm hn (w.foldl p.step x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have h := (pack_spec p g S hm hn _ _).mp (lookup_spec p.start _ x)
    have tick : (synth p g S hm hn).tick (pack p g S hm hn x) a =
        pack p g S hm hn (p.step x a) :=
      (pack_spec p g S hm hn _ _).mpr (fun u => h (a :: u))
    rw [List.foldl_cons, tick, ih, List.foldl_cons]

theorem upper (v : Valid p g S) (hm : width S ≤ m) (hn : peak p g S ≤ n) :
    Realizes p g S (synth p g S hm hn) := by
  have ht (w : List A) : atM (synth p g S hm hn) w = pack p g S hm hn (atRef p w) :=
    trace_agreement p g S hm hn w p.start
  constructor
  · intro w u
    rw [ht,ht]
    exact rank_eq S hm _ _
  · intro w
    rw [ht]
    have h := (pack_spec p g S hm hn _ _).mp (lookup_spec p.start _ (atRef p w))
    exact congrArg Prod.snd (h [])
  · intro w q hq
    rw [ht]
    exact v.read_eq _ _ ((rank_eq S hm _ _).mp (lookup_spec p.start _ (atRef p w))) q hq

theorem exact_labels (v : Valid p g S) :
    (∃ M : Machine A Y m n, Realizes p g S M) ↔ width S ≤ m ∧ peak p g S ≤ n := by
  constructor
  · rintro ⟨M,h⟩
    exact lower _ _ _ h
  · rintro ⟨hm,hn⟩
    exact ⟨_,upper _ _ _ v hm hn⟩

def attainable (b a t : ℕ) :=
  ∃ (f : H → A → Y) (s : H → H), Valid p f s ∧ p.loss f ≤ t ∧
    ∃ M : Machine A Y (2^b) (2^a), Realizes p f s M

theorem minimax (b a t : ℕ) :
    attainable p b a t ↔ ∃ (f : H → A → Y) (s : H → H),
      Valid p f s ∧ p.loss f ≤ t ∧ width s ≤ 2^b ∧ peak p f s ≤ 2^a := by
  constructor
  · rintro ⟨f,s,v,l,h⟩
    exact ⟨f,s,v,l,(exact_labels _ _ _ v).mp h⟩
  · rintro ⟨f,s,v,l,h⟩
    exact ⟨f,s,v,l,(exact_labels _ _ _ v).mpr h⟩

theorem pareto_complete (b a t : ℕ)
    (minimal : ∀ i j k, i ≤ b → j ≤ a → k ≤ t →
      (∃ (f : H → A → Y) (s : H → H),
        Valid p f s ∧ p.loss f ≤ k ∧ width s ≤ 2^i ∧ peak p f s ≤ 2^j) →
      i = b ∧ j = a ∧ k = t)
    (i j k : ℕ) (hi : i ≤ b) (hj : j ≤ a) (hk : k ≤ t)
    (competitor : attainable p i j k) : i = b ∧ j = a ∧ k = t :=
  minimal i j k hi hj hk ((minimax _ _ _ _).mp competitor)

end Machines

namespace Witness

def next : Fin 5 → Fin 5 := ![1,3,4,3,0]
def answer : Fin 5 → Fin 3 := ![0,0,1,0,2]
def block : Fin 5 → Fin 5 := ![0,0,0,3,3]
def naive : Fin 5 → Fin 2 := ![0,0,1,0,1]

def exampleSpec : Spec (Fin 5) Unit (Fin 3) where
  start := 2
  step x _ := next x
  reach := by
    intro x
    fin_cases x
    · exact ⟨[(),()],rfl⟩
    · exact ⟨[(),(),()],rfl⟩
    · exact ⟨[],rfl⟩
    · exact ⟨[(),(),(),()],rfl⟩
    · exact ⟨[()],rfl⟩
  D x y := block x = block y
  equivD := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  serve _ := False
  allowed x _ y := y = answer x
  preserve _ _ _ := False
  deletion _ := False
  cold x _ := x
  loss _ := 0

def out (x : Fin 5) (_ : Unit) := answer x

theorem old_classes (x y : Fin 5) :
    Future exampleSpec.step out x y ↔ answer x = answer y := by
  constructor
  · exact fun h => congrFun (h []) ()
  · intro e w
    induction w generalizing x y with
    | nil => exact funext (fun _ => e)
    | cons a w ih =>
      have hs : ∀ i j, answer i = answer j → answer (next i) = answer (next j) := by decide
      exact ih _ _ (hs _ _ e)

theorem naive_fits :
    Valid exampleSpec out block ∧ width block ≤ 2 ∧
    ∀ x y, block x = block y → naive x = naive y → Future exampleSpec.step out x y := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ _ h => h.elim, fun _ _ h => h.elim,
    fun _ _ h => h, fun _ _ _ _ h => h.elim⟩, ?_, ?_⟩
  · rw [← Fintype.card_bool]
    apply width_lower block (fun x => decide (block x = 0))
    decide
  · simp only [old_classes]
    decide

theorem spurious : ¬ attainable exampleSpec 1 1 0 := by
  intro h
  obtain ⟨g,S,v,_,_,ha⟩ := (minimax _ _ _ _).mp h
  have hg : g = out := funext (fun x => funext (fun a => v.legal x a))
  subst g
  let e := localRank exampleSpec out S ha
  have s01 : S 0 = S 1 := v.private_eq 0 1 rfl
  have s02 : S 0 = S 2 := v.private_eq 0 2 rfl
  have s34 : S 3 = S 4 := v.private_eq 3 4 rfl
  have hf (x y) (hs : S x = S y) (he : e x = e y) :=
    (J_future exampleSpec out S x y).mp
      ((localRank_spec exampleSpec out S ha x y hs).mp he)
  have lim (x y z) (hxy : e x ≠ e y) (hyz : e y ≠ e z) (hxz : e x ≠ e z) : False := by
    have small : ∀ i j k : Fin (2^1), i ≠ j → j ≠ k → i ≠ k → False := by decide
    exact small _ _ _ hxy hyz hxz
  have diff (x y) (hs : S x = S y) (d : answer x ≠ answer y) : e x ≠ e y :=
    fun he => d (congrFun (congrArg Prod.snd (hf x y hs he [])) ())
  by_cases h03 : S 0 = S 3
  · have h04 := h03.trans s34
    exact lim 0 2 4 (diff _ _ s02 (by decide))
      (diff _ _ (s02.symm.trans h04) (by decide)) (diff _ _ h04 (by decide))
  · have ne : e 0 ≠ e 1 := by
      intro eq
      have st : S 1 = S 3 := congrArg Prod.fst (hf 0 1 s01 eq [()])
      exact h03 (s01.trans st)
    exact lim 0 1 2 ne (diff _ _ (s01.symm.trans s02) (by decide))
      (diff _ _ s02 (by decide))

end Witness

namespace Coding

abbrev Word (d : ℕ) := Fin (2^d)

def wt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, x => x % 2 + wt d (x / 2)

variable {d r k : ℕ}
def diff (x y : Word d) : Word d :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

def dist (x y : Word d) := wt d (diff x y).val

theorem wt_zero (d : ℕ) : wt d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [wt,ih]

theorem cancel (x y : Word d) : diff (diff x y) y = x := by
  apply Fin.ext
  simp only [diff, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

def Cover (d r k : ℕ) :=
  ∃ c : Fin k → Word d, ∀ x : Word d, ∃ i, dist x (c i) ≤ r

theorem full (d r : ℕ) : Cover d r (2^d) := by
  refine ⟨id,fun x => ⟨x,?_⟩⟩
  simp only [dist, diff, id, Nat.xor_self, wt_zero, Nat.zero_le]

def K (d r : ℕ) := Nat.find (show ∃ n, Cover d r n from ⟨_,full d r⟩)

theorem minimum (d r : ℕ) : Cover d r (K d r) :=
  Nat.find_spec (show ∃ n, Cover d r n from ⟨_,full d r⟩)

theorem cheapest (h : Cover d r k) : K d r ≤ k :=
  Nat.find_min' (show ∃ n, Cover d r n from ⟨_,full d r⟩) h

theorem live_lower {L : Type} [Fintype L] (enc : Word d → L) (dec : L → Word d)
    (h : ∀ x, dist x (dec (enc x)) ≤ r) : K d r ≤ Fintype.card L := by
  apply cheapest
  refine ⟨fun i => dec ((Fintype.equivFin L).symm i),fun x => ⟨Fintype.equivFin L (enc x),?_⟩⟩
  simpa only [Equiv.symm_apply_apply] using h x

theorem live_upper (d r : ℕ) :
    ∃ (enc : Word d → Fin (K d r)) (dec : Fin (K d r) → Word d),
      (∀ x, dist x (dec (enc x)) ≤ r) ∧ Function.Surjective enc := by
  obtain ⟨c,hc⟩ := minimum d r
  let enc := fun x => (hc x).choose
  have he (x) : dist x (c (enc x)) ≤ r := (hc x).choose_spec
  refine ⟨enc,c,he,?_⟩
  by_contra bad
  have lt := Fintype.card_lt_of_injective_not_surjective
    (fun t : Set.range enc => t.val) Subtype.val_injective (by
      intro onto
      apply bad
      intro y
      obtain ⟨z,rfl⟩ := onto y
      exact z.property)
  rw [Fintype.card_fin] at lt
  exact Nat.not_le_of_gt lt
    (live_lower (Set.rangeFactorization enc) (fun t => c t.val) he)

theorem exact_live :
    (∃ (enc : Word d → Fin k) (dec : Fin k → Word d),
      ∀ x, dist x (dec (enc x)) ≤ r) ↔ K d r ≤ k := by
  constructor
  · rintro ⟨enc,dec,h⟩
    simpa only [Fintype.card_fin] using live_lower enc dec h
  · intro hk
    obtain ⟨e,c,h,_⟩ := live_upper d r
    let defaultWord : Word d := ⟨0,Nat.two_pow_pos _⟩
    refine ⟨fun x => Fin.castLE hk (e x),
      fun i => if hi : i.val < K d r then c ⟨i.val,hi⟩ else defaultWord,?_⟩
    intro x
    simpa only [Fin.val_castLE, dite_eq_left (e x).isLt] using h x

theorem volume_lower {v : ℕ} (mask : Fin v → Word d)
    (all : ∀ z : Word d, wt d z.val ≤ r → ∃ i, mask i = z) :
    2^d ≤ K d r * v := by
  obtain ⟨c,hc⟩ := minimum d r
  let f : Fin (K d r) × Fin v → Word d := fun ij => diff (mask ij.2) (c ij.1)
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨i,hi⟩ := hc x
    obtain ⟨j,hj⟩ := all (diff x (c i)) hi
    exact ⟨(i,j),by change diff (mask j) (c i) = x; rw [hj,cancel]⟩
  simpa only [Word,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_surjective f onto

theorem K_pos (d r : ℕ) : 0 < K d r := by
  obtain ⟨_,hc⟩ := minimum d r
  obtain ⟨i,_⟩ := hc ⟨0,Nat.two_pow_pos _⟩
  exact Nat.zero_lt_of_lt i.isLt

theorem cube3 :
    K 3 0 = 8 ∧ K 3 1 = 2 ∧ K 3 2 = 2 ∧ K 3 3 = 1 := by
  have h0 := volume_lower (d:=3) (r:=0) (v:=1) (fun _ => 0) (by decide)
  have h1 := cheapest (show Cover 3 1 2 from ⟨![0,7],by decide⟩)
  have h2 := cheapest (show Cover 3 2 2 from ⟨![0,7],by decide⟩)
  have h3 := cheapest (show Cover 3 3 1 from ⟨fun _ => 0,by decide⟩)
  have lower2 (j : ℕ) (hj : j ≤ 2) : 2 ≤ K 3 j := by
    obtain ⟨c,h⟩ := minimum 3 j
    obtain ⟨i,_⟩ := h 0
    have opp : ∀ y : Word 3, ∃ x, 2 < dist x y := by decide
    obtain ⟨x,hx⟩ := opp (c i)
    obtain ⟨l,hl⟩ := h x
    by_contra bad
    have same : l = i := Fin.ext (by omega)
    rw [same] at hl
    omega
  have h01 := cheapest (full 3 0)
  have h11 := lower2 1 (by decide)
  have h21 := lower2 2 (by decide)
  have h31 := K_pos 3 3
  omega

def cw7 : Fin 16 → Word 7 := ![0,7,25,30,42,45,51,52,75,76,82,85,97,102,120,127]

-- [DERIVED-ANALYTIC] Each 32-bit row packs eight 4-bit indices, low nibble first.
def row7 : Fin 16 → ℕ := ![286265344,324633632,330787360,857940770,492266688,1414874196,1735878247,4082590766,498698944,2308540553,3132861114,4089023022,3721252300,4250502350,4256656078,4294901486]

def enc7 (x : Word 7) : Fin 16 :=
  ⟨row7 ⟨x.val / 8,by have := x.isLt; change x.val < 128 at this; omega⟩ /
    16^(x.val % 8) % 16,Nat.mod_lt _ (by decide)⟩

def mask7 : Fin 8 → Word 7 := ![0,1,2,4,8,16,32,64]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hamming_checks :
    (∀ x : Word 7, dist x (cw7 (enc7 x)) ≤ 1) ∧
    (∀ z : Word 7, wt 7 z.val ≤ 1 → ∃ i, mask7 i = z) ∧
    (∀ i j, i ≠ j → 3 ≤ dist (cw7 i) (cw7 j)) := by
  constructor
  · decide
  constructor
  · decide
  · decide

theorem perfect7 : K 7 1 = 16 := by
  have lo := volume_lower (r:=1) mask7 hamming_checks.2.1
  have hi := cheapest (show Cover 7 1 16 from
    ⟨cw7,fun x => ⟨enc7 x,hamming_checks.1 x⟩⟩)
  omega

end Coding

namespace Independent

-- [DERIVED-ANALYTIC] X is a separated behavior space. V is the mandated
-- serving partition. T is reused locally, with a saturated fiber.
structure Profile (X V T : Type) where
  visible : X → V
  extra : X → T
  onto : Function.Surjective visible
  separate : ∀ x y, visible x = visible y → extra x = extra y → x = y
  worst : T → X
  same : ∀ i j, visible (worst i) = visible (worst j)
  back : ∀ i, extra (worst i) = i

variable {V T B C E L : Type}

def product (p : Profile X V T) (q : Profile Y B C) : Profile (X × Y) (V × B) (T × C) where
  visible := Prod.map p.visible q.visible
  extra := Prod.map p.extra q.extra
  onto := p.onto.prodMap q.onto
  separate _ _ h k := Prod.ext
    (p.separate _ _ (congrArg Prod.fst h) (congrArg Prod.fst k))
    (q.separate _ _ (congrArg Prod.snd h) (congrArg Prod.snd k))
  worst := Prod.map p.worst q.worst
  same _ _ := Prod.ext (p.same _ _) (q.same _ _)
  back _ := Prod.ext (p.back _) (q.back _)

def Bills (p : Profile X V T) (j b a : ℕ) :=
  ∃ (packed : X → Fin j) (s : X → Fin b) (u : X → Fin a),
    Function.Injective packed ∧
    (∀ x y, s x = s y ↔ p.visible x = p.visible y) ∧
    ∀ x y, s x = s y → u x = u y → x = y

def number [Fintype X] {m : ℕ} (h : Fintype.card X ≤ m) (x : X) :=
  Fin.castLE h (Fintype.equivFin X x)

theorem number_inj [Fintype X] {m : ℕ} (h : Fintype.card X ≤ m) :
    Function.Injective (number h) :=
  (Fin.castLE_injective h).comp (Fintype.equivFin X).injective

theorem exact_bills [Fintype X] [Fintype V] [Fintype T] (p : Profile X V T) (j b a : ℕ) :
    Bills p j b a ↔ Fintype.card X ≤ j ∧ Fintype.card V ≤ b ∧ Fintype.card T ≤ a := by
  constructor
  · rintro ⟨z,s,u,hz,hs,hu⟩
    have hv : Function.Injective (fun v => s (Function.surjInv p.onto v)) := by
      intro v w he
      have h := (hs _ _).mp he
      simpa only [Function.surjInv_eq] using h
    have ha : Function.Injective (fun i => u (p.worst i)) := by
      intro i l he
      have hw := hu _ _ ((hs _ _).mpr (p.same i l)) he
      exact (p.back i).symm.trans ((congrArg p.extra hw).trans (p.back l))
    simpa only [Fintype.card_fin] using And.intro (Fintype.card_le_of_injective _ hz)
      (And.intro (Fintype.card_le_of_injective _ hv) (Fintype.card_le_of_injective _ ha))
  · rintro ⟨hj,hb,ha⟩
    exact ⟨number hj,fun x => number hb (p.visible x),fun x => number ha (p.extra x),
      number_inj hj,fun _ _ => (number_inj hb).eq_iff,
      fun x y h k => p.separate x y (number_inj hb h) (number_inj ha k)⟩

abbrev Cell (L : Type) := Option (Option L)
def live (x : Cell L) := x.join
def blocked : Cell L → Bool
  | some none => true
  | _ => false

def inactive : Bool → Cell L
  | false => none
  | true => some none

theorem cell_separated (x y : Cell L) (h : live x = live y)
    (k : blocked x = blocked y) : x = y := by
  match x,y with
  | none,none | some none,some none => rfl
  | some (some _),some (some _) => exact congrArg some h
  | none,some none | some none,none => contradiction
  | none,some (some _) | some (some _),none
  | some none,some (some _) | some (some _),some none => contradiction

def single (L : Type) : Profile (Cell L) (Option L) Bool where
  visible := live
  extra := blocked
  onto v := ⟨some v,rfl⟩
  separate := cell_separated
  worst := inactive
  same i j := by cases i <;> cases j <;> rfl
  back i := by cases i <;> rfl

abbrev Keys (n q : ℕ) := Fin n → Cell (Fin q)
def keys (n q : ℕ) : Profile (Keys n q) (Fin n → Option (Fin q)) (Fin n → Bool) where
  visible x i := live (x i)
  extra x i := blocked (x i)
  onto v := ⟨fun i => some (v i),rfl⟩
  separate _ _ h k := funext (fun i => cell_separated _ _ (congrFun h i) (congrFun k i))
  worst t i := inactive (t i)
  same i j := funext (fun k => (single (Fin q)).same (i k) (j k))
  back i := funext (fun k => (single (Fin q)).back (i k))

theorem key_counts (n q j b a : ℕ) :
    Bills (keys n q) j b a ↔ (q+2)^n ≤ j ∧ (q+1)^n ≤ b ∧ 2^n ≤ a := by
  rw [exact_bills]
  simp only [Keys,Cell,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,
    Fintype.card_bool,Nat.add_assoc]

theorem binary_three (j b a : ℕ) :
    Bills (keys 3 2) j b a ↔ 64 ≤ j ∧ 27 ≤ b ∧ 8 ≤ a := key_counts 3 2 j b a

def collapsed (X : Type) [Nonempty X] : Profile X X Unit where
  visible := id
  extra _ := ()
  onto := Function.surjective_id
  separate _ _ h _ := h
  worst _ := Classical.arbitrary X
  same _ _ := rfl
  back _ := rfl

theorem no_readmission {A : Type} (n q : ℕ) (δ : Keys n q → A → Keys n q)
    (h : ∀ x y, (keys n q).visible x = (keys n q).visible y →
      ∀ a, (keys n q).visible (δ x a) = (keys n q).visible (δ y a))
    (x y : Keys n q) :
    Future δ (keys n q).visible x y ↔ (keys n q).visible x = (keys n q).visible y := by
  constructor
  · exact fun e => e []
  · intro e w
    induction w generalizing x y with
    | nil => exact e
    | cons a w ih => exact ih _ _ (h _ _ e a)

theorem collapsed_counts (n q j b a : ℕ) :
    Bills (collapsed (Fin n → Option (Fin q))) j b a ↔
    (q+1)^n ≤ j ∧ (q+1)^n ≤ b ∧ 1 ≤ a := by
  rw [exact_bills]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_unit]

open Coding
theorem transfer_product [Fintype X] [Fintype V] [Fintype T]
    (p : Profile X V T) (d r j b a : ℕ) :
    Bills (product p (single (Fin (K d r)))) j b a ↔
      Fintype.card X * (K d r + 2) ≤ j ∧ Fintype.card V * (K d r + 1) ≤ b ∧
      Fintype.card T * 2 ≤ a := by
  rw [exact_bills]
  simp only [Cell,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    Fintype.card_bool,Nat.add_assoc]

theorem combined_counts (n q d r j b a : ℕ) :
    Bills (product (keys n q) (single (Fin (K d r)))) j b a ↔
      (q+2)^n * (K d r + 2) ≤ j ∧ (q+1)^n * (K d r + 1) ≤ b ∧
      2^n * 2 ≤ a := by
  rw [transfer_product]
  simp only [Keys,Cell,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,
    Fintype.card_bool,Nat.add_assoc]

-- [PROVED-LEAN] Even a different decoder image at each fixed base requires K outputs.
theorem slice_lower {d r : ℕ} (pred : Word d → Word d)
    (h : ∀ x, dist x (pred x) ≤ r) : K d r ≤ Fintype.card (Set.range pred) :=
  live_lower (Set.rangeFactorization pred) Subtype.val h

inductive Operation (d : ℕ)
  | register : Word d → Operation d
  | erase : Operation d
  | query : Operation d

def update {d : ℕ} (enc : Word d → L) (s : Cell L) : Operation d → Cell L
  | .register x => if s.isSome then s else some (some (enc x))
  | .erase => some none
  | .query => s

def project {d : ℕ} (enc : Word d → L) (s : Cell (Word d)) := s.map (Option.map enc)

theorem source_projection {d : ℕ} (enc : Word d → L) (s : Cell (Word d))
    (w : List (Operation d)) :
    project enc (w.foldl (update id) s) = w.foldl (update enc) (project enc s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have h : project enc (update id s a) = update enc (project enc s) a := by
      cases a <;> cases s <;> rfl
    rw [List.foldl_cons, List.foldl_cons, ih,h]

theorem source_reset {d : ℕ} (enc : Word d → L) (s t : Cell L)
    (w : List (Operation d)) :
    (Operation.erase :: w).foldl (update enc) s =
      (Operation.erase :: w).foldl (update enc) t := rfl

theorem dec_injective {d r : ℕ} (enc : Word d → Fin (K d r)) (c : Fin (K d r) → Word d)
    (h : ∀ x, dist x (c (enc x)) ≤ r) : Function.Injective c := by
  by_contra bad
  have lt := Fintype.card_lt_of_surjective_not_injective (Set.rangeFactorization c)
    Set.rangeFactorization_surjective (by
      intro hi
      exact bad (fun _ _ e => hi (Subtype.ext e)))
  rw [Fintype.card_fin] at lt
  exact Nat.not_le_of_gt lt (live_lower (fun x => Set.rangeFactorization c (enc x))
    Subtype.val h)

end Independent

namespace Independent
open Coding
variable {V T L : Type} {d r : ℕ}

theorem select_distinct (pred : Word d → Word d) (h : ∀ x, dist x (pred x) ≤ r) :
    ∃ f : Fin (K d r) → Word d, Function.Injective (fun i => pred (f i)) := by
  let y := fun i => (Fintype.equivFin (Set.range pred)).symm (Fin.castLE (slice_lower pred h) i)
  refine ⟨fun i => rep pred (y i),?_⟩
  intro i j e
  have he : y i = y j := Subtype.ext
    ((rep_spec pred (y i)).symm.trans (e.trans (rep_spec pred (y j))))
  exact Fin.castLE_injective _ ((Fintype.equivFin _).symm.injective he)

def relabel (f : X → Y) (s : Cell X) := s.map (Option.map f)

theorem relabel_sep (f : X → Y) (g : Y → L) (h : Function.Injective (fun i => g (f i)))
    (s t : Cell X) (v : (live (relabel f s)).map g = (live (relabel f t)).map g)
    (a : blocked (relabel f s) = blocked (relabel f t)) : s = t := by
  apply cell_separated
  · apply Option.map_injective h
    have eq (u : Cell X) :
        (live (relabel f u)).map g = (live u).map (fun i => g (f i)) := by
      match u with
      | none | some none | some (some _) => rfl
    rw [eq,eq] at v
    exact v
  · have eq (u : Cell X) : blocked (relabel f u) = blocked u := by
      match u with
      | none | some none | some (some _) => rfl
    rw [eq,eq] at a
    exact a

-- [PROVED-LEAN] Raw histories, arbitrary base-dependent live prediction.
-- The only privacy premise needed here concerns the all-inactive peak.
theorem arbitrary_product_lower [Fintype X] [Fintype V] [Fintype T]
    (p : Profile X V T) (pred : X → Word d → Word d)
    (accuracy : ∀ x z, dist z (pred x z) ≤ r)
    {j b a : ℕ} (z : X → Cell (Word d) → Fin j)
    (s : X → Cell (Word d) → Fin b) (u : X → Cell (Word d) → Fin a)
    (joint : ∀ x y i l, z x i = z y l →
      x = y ∧ (live i).map (pred x) = (live l).map (pred y) ∧ blocked i = blocked l)
    (readout : ∀ x y i l, s x i = s y l →
      p.visible x = p.visible y ∧ (live i).map (pred x) = (live l).map (pred y))
    (privacy : ∀ t t' c c', s (p.worst t) (inactive c) = s (p.worst t') (inactive c'))
    (jointPair : ∀ x y i l, s x i = s y l → u x i = u y l → z x i = z y l) :
    Fintype.card X * (K d r + 2) ≤ j ∧ Fintype.card V * (K d r + 1) ≤ b ∧
      Fintype.card T * 2 ≤ a := by
  let f := fun x => (select_distinct (pred x) (accuracy x)).choose
  have inj (x) : Function.Injective (fun i => pred x (f x i)) :=
    (select_distinct (pred x) (accuracy x)).choose_spec
  have hj : Function.Injective (fun w : X × Cell (Fin (K d r)) =>
      z w.1 (relabel (f w.1) w.2)) := by
    rintro ⟨x,i⟩ ⟨y,l⟩ e
    obtain ⟨rfl,hv,ha⟩ := joint x y _ _ e
    exact Prod.ext rfl (relabel_sep _ _ (inj x) i l hv ha)
  let base := Function.surjInv p.onto
  have hb : Function.Injective (fun w : V × Option (Fin (K d r)) =>
      s (base w.1) (some (w.2.map (f (base w.1))))) := by
    rintro ⟨v,i⟩ ⟨w,l⟩ e
    obtain ⟨hv,hc⟩ := readout (base v) (base w) _ _ e
    have same : v = w := by simpa only [base,Function.surjInv_eq] using hv
    subst w
    refine Prod.ext rfl ?_
    apply Option.map_injective (inj (base v))
    change (i.map (f (base v))).map (pred (base v)) =
      (l.map (f (base v))).map (pred (base v)) at hc
    simpa only [Option.map_map,Function.comp_def] using hc
  have ha : Function.Injective (fun w : T × Bool => u (p.worst w.1) (inactive w.2)) := by
    rintro ⟨t,c⟩ ⟨t',c'⟩ e
    obtain ⟨hx,_,hc⟩ := joint _ _ _ _ (jointPair _ _ _ _ (privacy t t' c c') e)
    apply Prod.ext
    · exact (p.back t).symm.trans ((congrArg p.extra hx).trans (p.back t'))
    · exact ((single (Word d)).back c).symm.trans (hc.trans ((single (Word d)).back c'))
  simpa only [Cell,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,
    Fintype.card_bool,Nat.add_assoc] using And.intro (Fintype.card_le_of_injective _ hj)
      (And.intro (Fintype.card_le_of_injective _ hb) (Fintype.card_le_of_injective _ ha))

end Independent

namespace Independent
-- [PROVED-LEAN] register is accepted on unseen and denied on a tombstone.
-- Together with the live response this separates every coordinate.
def accepts (x : Cell X) := x.isNone

theorem observations_separate (n q : ℕ) (x y : Keys n q)
    (hv : ∀ i, live (x i) = live (y i))
    (ht : ∀ i, accepts (x i) = accepts (y i)) : x = y := by
  funext i
  have h := hv i
  have k := ht i
  match hx : x i, hy : y i with
  | none,none => rfl
  | some _,some _ => exact congrArg some (by rw [hx,hy] at h; exact h)
  | none,some _ | some _,none => rw [hx,hy] at k; contradiction

end Independent

namespace Coding
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem hamming_linear :
    cw7 0 = 0 ∧ dist (cw7 0) (cw7 1) = 3 ∧
    ∀ i j, cw7 (enc7 (diff (cw7 i) (cw7 j))) = diff (cw7 i) (cw7 j) := by
  decide
end Coding

end
end Law1

#print axioms Law1.width_bounds
#print axioms Law1.rep_spec
#print axioms Law1.rank_eq
#print axioms Law1.width_lower
#print axioms Law1.strict_split
#print axioms Law1.level_equiv
#print axioms Law1.level_eq
#print axioms Law1.more_blocks
#print axioms Law1.split_count
#print axioms Law1.termination
#print axioms Law1.fixed_future
#print axioms Law1.J_future
#print axioms Law1.peak_iff
#print axioms Law1.chosen_spec
#print axioms Law1.collision
#print axioms Law1.lower
#print axioms Law1.localRank_spec
#print axioms Law1.pack_spec
#print axioms Law1.lookup_spec
#print axioms Law1.trace_agreement
#print axioms Law1.upper
#print axioms Law1.exact_labels
#print axioms Law1.minimax
#print axioms Law1.pareto_complete
#print axioms Law1.Witness.old_classes
#print axioms Law1.Witness.naive_fits
#print axioms Law1.Witness.spurious
#print axioms Law1.Coding.wt_zero
#print axioms Law1.Coding.cancel
#print axioms Law1.Coding.full
#print axioms Law1.Coding.minimum
#print axioms Law1.Coding.cheapest
#print axioms Law1.Coding.live_lower
#print axioms Law1.Coding.live_upper
#print axioms Law1.Coding.exact_live
#print axioms Law1.Coding.volume_lower
#print axioms Law1.Coding.K_pos
#print axioms Law1.Coding.cube3
#print axioms Law1.Coding.hamming_checks
#print axioms Law1.Coding.perfect7
#print axioms Law1.Independent.number_inj
#print axioms Law1.Independent.exact_bills
#print axioms Law1.Independent.cell_separated
#print axioms Law1.Independent.key_counts
#print axioms Law1.Independent.binary_three
#print axioms Law1.Independent.no_readmission
#print axioms Law1.Independent.collapsed_counts
#print axioms Law1.Independent.transfer_product
#print axioms Law1.Independent.combined_counts
#print axioms Law1.Independent.slice_lower
#print axioms Law1.Independent.source_projection
#print axioms Law1.Independent.source_reset
#print axioms Law1.Independent.dec_injective
#print axioms Law1.Independent.select_distinct
#print axioms Law1.Independent.relabel_sep
#print axioms Law1.Independent.arbitrary_product_lower
#print axioms Law1.Independent.observations_separate
#print axioms Law1.Coding.hamming_linear
