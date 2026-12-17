import Init

/-!
V10-D08. Sticky delivery, additive presentations and the cost of hidden state.
All kernels are pointwise. No representative selection is used.
-/
set_option autoImplicit false
namespace Jubilee.V10.D08

variable {K S A B O : Type}

structure Bank (A : Type) where
  z : A
  add : A → A → A
  neg : A → A
  assoc : ∀ x y t, add (add x y) t = add x (add y t)
  comm : ∀ x y, add x y = add y x
  unit : ∀ x, add x z = x
  inv : ∀ x, add x (neg x) = z

namespace Bank
variable (g : Bank A)
theorem left (x : A) : g.add g.z x = x := (g.comm _ _).trans (g.unit _)
theorem undo (x y : A) : g.add (g.add x y) (g.neg y) = x := by
  rw [g.assoc, g.inv, g.unit]
theorem cancel {x y t : A} (e : g.add x t = g.add y t) : x = y := by
  rw [← g.undo x t, ← g.undo y t, e]
theorem swap (x y t : A) : g.add x (g.add y t) = g.add y (g.add x t) := by
  rw [← g.assoc, g.comm x y, g.assoc]
theorem four (x y u v : A) :
    g.add (g.add x y) (g.add u v) = g.add (g.add x u) (g.add y v) := by
  rw [g.assoc, g.swap y u, g.assoc]

def sum (v : K → A) (xs : List K) (s : K → Bool) : A :=
  xs.foldr (fun i r => if s i then g.add (v i) r else r) g.z
theorem cons (v : K → A) (i : K) (xs : List K) (s : K → Bool) :
    g.sum v (i :: xs) s = if s i then g.add (v i) (g.sum v xs s) else g.sum v xs s := rfl
theorem empty (v : K → A) (xs : List K) : g.sum v xs (fun _ => false) = g.z := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact ih
end Bank

abbrev Bits (K : Type) := K → Bool
def cup (s t : Bits K) : Bits K := fun k => s k || t k
def cap (s t : Bits K) : Bits K := fun k => s k && t k
def atom [DecidableEq K] (i : K) : Bits K := fun k => decide (k = i)
def Modular (g : Bank A) (f : Bits K → A) : Prop :=
  f (fun _ => false) = g.z ∧ ∀ s t, g.add (f (cup s t)) (f (cap s t)) = g.add (f s) (f t)

theorem sum_modular (g : Bank A) (v : K → A) (xs : List K) :
    Modular g (g.sum v xs) := by
  refine ⟨g.empty _ _, fun s t => ?_⟩
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [Bank.cons, show cup s t i = (s i || t i) from rfl,
      show cap s t i = (s i && t i) from rfl]
    cases s i <;> cases t i <;> simp only [Bool.false_or, Bool.true_or,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
    · exact ih
    · rw [g.assoc, ih, g.swap]
    · rw [g.assoc, ih, g.assoc]
    · rw [g.four, ih, g.four (v i) (v i)]

section Finite
variable [DecidableEq K]
structure Keys (K : Type) where
  xs : List K
  distinct : xs.Nodup
  cover : ∀ k, k ∈ xs

def cut (xs : List K) (s : Bits K) : Bits K := fun k => decide (k ∈ xs) && s k

theorem reconstruct (g : Bank A) (f : Bits K → A) (h : Modular g f)
    (xs : List K) (nd : xs.Nodup) (s : Bits K) :
    f (cut xs s) = g.sum (fun i => f (atom i)) xs s := by
  induction xs with
  | nil =>
    have he : cut [] s = fun _ => false := by funext k; simp [cut]
    rw [he]; exact h.1
  | cons i xs ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp nd
    rw [Bank.cons, ← ih hn]
    cases hs : s i with
    | false =>
      have e : cut (i :: xs) s = cut xs s := by
        funext k; by_cases hk : k = i
        · subst k; simp [cut, hs]
        · simp [cut, hk]
      exact congrArg f e
    | true =>
      have e : cut (i :: xs) s = cup (atom i) (cut xs s) := by
        funext k; by_cases hk : k = i
        · subst k; simp [cut, cup, atom, hs]
        · simp [cut, cup, atom, hk]
      have d : cap (atom i) (cut xs s) = fun _ => false := by
        funext k; by_cases hk : k = i
        · subst k; simp [cut, cap, atom, hi]
        · simp [cap, atom, hk]
      have m := h.2 (atom i) (cut xs s)
      rw [d, h.1, g.unit, ← e] at m
      exact m

theorem valuation_normal_form (g : Bank A) (f : Bits K → A) (D : Keys K) :
    Modular g f ↔ ∀ s, f s = g.sum (fun i => f (atom i)) D.xs s := by
  constructor
  · intro h s
    have e : cut D.xs s = s := by funext k; simp [cut, D.cover]
    exact (congrArg f e.symm).trans (reconstruct g f h _ D.distinct s)
  · intro h
    rw [funext h]; exact sum_modular _ _ _

theorem singleton_sum (g : Bank A) (v : K → A) (D : Keys K) (i : K) :
    g.sum v D.xs (atom i) = v i := by
  suffices e : ∀ xs : List K, xs.Nodup →
      g.sum v xs (atom i) = if i ∈ xs then v i else g.z by
    simpa only [ite_eq_left (D.cover i)] using e D.xs D.distinct
  intro xs nd
  induction xs with
  | nil => simp [Bank.sum]
  | cons k xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rw [Bank.cons, ih ht]
    by_cases hk : k = i
    · subst k; simp [atom, hn, g.unit]
    · simp [atom, hk, Ne.symm hk]

omit [DecidableEq K] in
theorem hot_debit (g : Bank A) (f : Bits K → A) (h : Modular g f) (s t : Bits K) :
    f (fun i => s i && !(t i)) = g.add (f s) (g.neg (f (cap s t))) := by
  let d : Bits K := fun i => s i && !(t i)
  have u : cup d (cap s t) = s := by funext i; simp only [cup, cap, d]; cases s i <;> cases t i <;> rfl
  have z : cap d (cap s t) = fun _ => false := by
    funext i; simp only [cap, d]; cases s i <;> cases t i <;> rfl
  have m := h.2 d (cap s t)
  rw [u, z, h.1, g.unit] at m
  rw [m, g.undo]

inductive Mark where | fresh | live | dead
  deriving DecidableEq
open Mark
def join : Mark → Mark → Mark
  | fresh, b => b
  | live, dead => dead
  | live, _ => live
  | dead, _ => dead
def meet : Mark → Mark → Mark
  | fresh, _ => fresh
  | live, fresh => fresh
  | live, _ => live
  | dead, b => b
abbrev Table (K : Type) := K → Mark
def merge (a b : Table K) : Table K := fun k => join (a k) (b k)
def view (a : Table K) : Bits K := fun i => decide (a i = live)
def pureLive (s : Bits K) : Table K := fun k => if s k then live else fresh
omit [DecidableEq K] in
theorem view_pure (s : Bits K) : view (pureLive s) = s := by
  funext k; unfold view pureLive; cases s k <;> rfl

omit [DecidableEq K] in
theorem sticky_modular (g : Bank A) (v : K → A) (xs : List K) (a b : Table K) :
    g.add (g.sum v xs (view (merge a b))) (g.sum v xs (view (fun k => meet (a k) (b k)))) =
    g.add (g.sum v xs (view a)) (g.sum v xs (view b)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [Bank.cons, show view (merge a b) i = decide (join (a i) (b i) = live) from rfl,
      show view (fun k => meet (a k) (b k)) i = decide (meet (a i) (b i) = live) from rfl,
      show view a i = decide (a i = live) from rfl, show view b i = decide (b i = live) from rfl]
    simp only [meet] at ih
    cases a i <;> cases b i <;> simp only [join, meet, decide_true, decide_false, reduceCtorEq,
      ite_false, ite_true] <;> first
      | exact ih
      | rw [g.assoc, ih, g.assoc]
      | rw [g.assoc, ih, g.swap]
      | solve | rw [g.swap, ih, g.swap]
      | solve | rw [g.swap, ih, g.assoc]
      | rw [g.four, ih, g.four (v i) (v i)]

inductive Edit (K : Type) where | put (i : K) | kill (i : K)
  deriving DecidableEq
open Edit
abbrev Word (K : Type) := List (Edit K)
def stamp : Edit K → Table K
  | put i => fun k => if k = i then live else fresh
  | kill i => fun k => if k = i then dead else fresh
def audit : Word K → Table K
  | [] => fun _ => fresh
  | e :: w => merge (stamp e) (audit w)
theorem audit_append (w u : Word K) : audit (w ++ u) = merge (audit w) (audit u) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    funext k
    simp only [List.cons_append, audit, ih, merge]
    cases stamp e k <;> cases audit w k <;> cases audit u k <;> rfl

def emitAt (a : Table K) (i : K) : Word K :=
  match a i with
  | fresh => []
  | live => [put i]
  | dead => [kill i]
def emit (D : Keys K) (a : Table K) := D.xs.flatMap (emitAt a)

theorem audit_emit (D : Keys K) (a : Table K) : audit (emit D a) = a := by
  funext k
  suffices e : ∀ xs : List K, audit (xs.flatMap (emitAt a)) k = if k ∈ xs then a k else fresh by
    exact (e D.xs).trans (ite_eq_left (D.cover _))
  intro xs
  induction xs with
  | nil => simp [audit]
  | cons i xs ih =>
    rw [List.flatMap_cons, audit_append]
    simp only [merge, ih]
    by_cases hk : k = i
    · subst k; cases ha : a i <;> by_cases hm : i ∈ xs <;> simp [emitAt, ha, audit, merge, stamp, join, hm]
    · cases ha : a i <;> simp [emitAt, ha, audit, merge, stamp, join, hk]

def run (step : Edit K → S → S) (s : S) (w : Word K) := w.foldr step s
structure Laws (step : Edit K → S → S) : Prop where
  commute : ∀ e f s, step e (step f s) = step f (step e s)
  dup : ∀ e s, step e (step e s) = step e s
  sticky : ∀ i s, step (put i) (step (kill i) s) = step (kill i) s

omit [DecidableEq K] in
theorem redundant (step : Edit K → S → S) (L : Laws step) (s : S)
    (e : Edit K) (w : Word K) (he : e ∈ w) :
    step e (run step s w) = run step s w := by
  induction w with
  | nil => cases he
  | cons f w ih =>
    change step e (step f (run step s w)) = step f (run step s w)
    rcases List.mem_cons.mp he with rfl | h
    · exact L.dup _ _
    · rw [L.commute, ih h]

theorem absorbs (step : Edit K → S → S) (L : Laws step) (s : S) (e : Edit K) (w : Word K)
    (h : ∀ k, join (stamp e k) (audit w k) = audit w k) :
    step e (run step s w) = run step s w := by
  have status (i : K) : audit w i =
      if kill i ∈ w then dead else if put i ∈ w then live else fresh := by
    clear h
    induction w with
    | nil => simp [audit]
    | cons f w ih =>
      simp only [audit, merge, ih]
      cases f with
      | put j =>
        by_cases hij : i = j
        · subst j; by_cases d : kill i ∈ w <;> by_cases p : put i ∈ w <;> simp [stamp, d, join, p]
        · simp [stamp, hij, join]
      | kill j =>
        by_cases hij : i = j
        · subst j; simp [stamp, join]
        · simp [stamp, hij, join]
  cases e with
  | kill i =>
    apply redundant step L
    by_cases d : kill i ∈ w
    · exact d
    · have hi := h i
      by_cases p : put i ∈ w <;> simp [status, stamp, join, d, p] at hi
  | put i =>
    by_cases d : kill i ∈ w
    · have r := redundant step L s _ w d
      exact (congrArg (step (put i)) r.symm).trans ((L.sticky i _).trans r)
    · apply redundant step L
      by_cases p : put i ∈ w
      · exact p
      · have hi := h i
        simp [status, stamp, join, d, p] at hi

theorem dominated (step : Edit K → S → S) (L : Laws step) (s : S) (u w : Word K)
    (h : merge (audit u) (audit w) = audit w) :
    run step s (u ++ w) = run step s w := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    have split (k : K) : join (stamp e k) (audit w k) = audit w k ∧
        join (audit u k) (audit w k) = audit w k := by
      have hk := congrFun h k
      simp only [audit, merge] at hk
      have aux : ∀ a b c, join (join a b) c = c → join a c = c ∧ join b c = c := by
        intro a b c; cases a <;> cases b <;> cases c <;> simp [join]
      exact aux _ _ _ hk
    change step e (run step s (u ++ w)) = _
    rw [ih (funext fun k => (split k).2)]
    exact absorbs step L s e w (fun k => (split k).1)

omit [DecidableEq K] in
theorem commute_words (step : Edit K → S → S) (L : Laws step) (s : S) (u w : Word K) :
    run step s (u ++ w) = run step s (w ++ u) := by
  have slide (e : Edit K) (t : S) : step e (run step t w) = run step (step e t) w := by
    induction w with
    | nil => rfl
    | cons f w ih =>
      change step e (step f (run step t w)) = step f (run step (step e t) w)
      rw [L.commute, ih]
  induction u with
  | nil => rw [List.append_nil]; rfl
  | cons e u ih =>
    change step e (run step s (u ++ w)) = _
    rw [ih]
    simp only [run, List.foldr_append, List.foldr_cons]
    exact slide e (run step s u)

theorem audit_kernel (step : Edit K → S → S) (L : Laws step) (s : S) (u w : Word K)
    (h : audit u = audit w) : run step s u = run step s w := by
  have idem (a : Table K) : merge a a = a := by
    funext k; simp only [merge]; cases a k <;> rfl
  rw [← dominated step L s w u (by rw [h, idem]), commute_words step L]
  exact dominated step L s u w (by rw [h, idem])

def Factors (step : Edit K → S → S) (s : S) (q : Table K → S) :=
  ∀ w, q (audit w) = run step s w

theorem audit_universal (D : Keys K) (step : Edit K → S → S) (s : S)
    (reach : ∀ x, ∃ w, run step s w = x) :
    Laws step ↔ ∃ q, Factors step s q ∧ (∀ x, ∃ t, q t = x) ∧
      ∀ r, Factors step s r → r = q := by
  constructor
  · intro L
    let q := fun a => run step s (emit D a)
    have fac : Factors step s q := fun w => audit_kernel step L s _ _ (audit_emit D _)
    refine ⟨q, fac, ?_, ?_⟩
    · intro x; obtain ⟨w, h⟩ := reach x; exact ⟨audit w, (fac w).trans h⟩
    · intro r hr; funext a
      exact (congrArg r (audit_emit D a).symm).trans (hr _)
  · rintro ⟨q, hq, _⟩
    have agree (u w : Word K) (h : audit u = audit w) : run step s u = run step s w :=
      (hq u).symm.trans ((congrArg q h).trans (hq w))
    constructor
    · intro e f x; obtain ⟨w, rfl⟩ := reach x
      apply agree (e :: f :: w) (f :: e :: w)
      funext k; simp only [audit, merge]
      cases stamp e k <;> cases stamp f k <;> cases audit w k <;> rfl
    · intro e x; obtain ⟨w, rfl⟩ := reach x
      apply agree (e :: e :: w) (e :: w)
      funext k; simp only [audit, merge]; cases stamp e k <;> cases audit w k <;> rfl
    · intro i x; obtain ⟨w, rfl⟩ := reach x
      apply agree (put i :: kill i :: w) (kill i :: w)
      funext k; by_cases h : k = i <;> simp [audit, merge, stamp, h, join]

def SameFuture (F : Bits K → O) (a b : Table K) : Prop :=
  ∀ t, F (view (merge a t)) = F (view (merge b t))

def probe (i : K) (r : Mark) : Table K := fun k => if k = i then r else dead

theorem probe_view (a : Table K) (i : K) (r : Mark) :
    view (merge a (probe i r)) =
      if join (a i) r = live then atom i else fun _ => false := by
  funext k; by_cases h : k = i
  · subst k; cases ha : a i <;> cases r <;> simp [view, merge, probe, join, atom, ha]
  · cases ha : a k <;> split <;> simp [view, merge, probe, h, ha, join, atom]

theorem probe_separates (F : Bits K → O) (a b : Table K) (h : SameFuture F a b)
    (i : K) (ne : F (atom i) ≠ F (fun _ => false)) : a i = b i := by
  have p := h (probe i fresh)
  have q := h (probe i live)
  rw [probe_view, probe_view] at p q
  cases ha : a i <;> cases hb : b i <;>
    simp [ha, hb, join, ne, Ne.symm ne] at p q ⊢

theorem predictive_kernel (F : Bits K → O)
    (support : ∀ x y : Bits K, (∀ i, F (atom i) ≠ F (fun _ => false) → x i = y i) → F x = F y)
    (a b : Table K) :
    SameFuture F a b ↔ ∀ i, F (atom i) ≠ F (fun _ => false) → a i = b i := by
  constructor
  · exact probe_separates F a b
  · intro h t; apply support; intro i ne
    simp only [view, merge, h i ne]; rfl

theorem additive_nerode [DecidableEq A] (g : Bank A) (D : Keys K) (v : K → A) (a b : Table K) :
    SameFuture (g.sum v D.xs) a b ↔ ∀ i, v i ≠ g.z → a i = b i := by
  constructor
  · intro h i hi; apply probe_separates _ a b h i
    rw [singleton_sum, g.empty]; exact hi
  · intro h t
    suffices p : ∀ xs : List K, g.sum v xs (view (merge a t)) = g.sum v xs (view (merge b t)) from p _
    intro xs; induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [Bank.cons, Bank.cons, ih]
      by_cases he : v i = g.z
      · simp [he, g.left]
      · simp only [view, merge, h i he]; rfl

def Survivor (f : Word K → O) := ∀ u w, view (audit u) = view (audit w) → f u = f w
def liveMap (D : Keys K) (f : Word K → O) (x : Bits K) := f (emit D (pureLive x))

theorem survivor_factor (D : Keys K) (f : Word K → O) :
    Survivor f ↔ ∃ F : Bits K → O, (∀ w, f w = F (view (audit w))) ∧
      ∀ H : Bits K → O, (∀ w, f w = H (view (audit w))) → H = F := by
  constructor
  · intro h
    refine ⟨liveMap D f, fun w => h _ _ (by rw [audit_emit, view_pure]), ?_⟩
    intro H e; funext x; symm
    exact (e (emit D (pureLive x))).trans (by rw [audit_emit, view_pure])
  · rintro ⟨F, h, _⟩ u w e; rw [h, h w, e]

def xorBank (K : Type) : Bank (Bits K) where
  z := fun _ => false
  add := fun x y i => xor (x i) (y i)
  neg := id
  assoc := by intro x y z; funext i; dsimp only; cases x i <;> cases y i <;> cases z i <;> rfl
  comm := by intro x y; funext i; cases x i <;> cases y i <;> rfl
  unit := by intro x; funext i; cases x i <;> rfl
  inv := by intro x; funext i; change xor (x i) (x i) = false; cases x i <;> rfl

theorem readout_iff (D : Keys K) (f : Word K → O) :
    Survivor f ↔ ∃ (B : Type) (g : Bank B) (v : K → B) (ψ : B → O),
      ∀ w, f w = ψ (g.sum v D.xs (view (audit w))) := by
  constructor
  · intro h
    have m : Modular (xorBank K) id := by
      refine ⟨rfl, fun s t => ?_⟩
      funext k
      change xor (s k || t k) (s k && t k) = xor (s k) (t k)
      cases s k <;> cases t k <;> rfl
    obtain ⟨F, e, _⟩ := (survivor_factor D f).mp h
    refine ⟨Bits K, xorBank K, atom, F, fun w => (e w).trans (congrArg F ?_)⟩
    exact (valuation_normal_form _ _ D).mp m _
  · rintro ⟨B, g, v, ψ, h⟩ u w e; rw [h, h w, e]
end Finite

/- The integer presentation, as a finite equational proof system.
   Its only data-dependent rule is 'pair'. -/
inductive Term (K : Type) where
  | zero
  | gen (i : K)
  | plus (a b : Term K)
  | minus (a : Term K)
open Term

def wordSum (xs : List K) (s : Bits K) : Term K :=
  xs.foldr (fun i r => if s i then plus (gen i) r else r) zero

inductive Der (D : Keys K) (F : Bits K → O) : Term K → Term K → Prop where
  | refl (x) : Der D F x x
  | sym {x y} : Der D F x y → Der D F y x
  | chain {x y z} : Der D F x y → Der D F y z → Der D F x z
  | add {x y u v} : Der D F x y → Der D F u v → Der D F (plus x u) (plus y v)
  | neg {x y} : Der D F x y → Der D F (minus x) (minus y)
  | assoc (x y z) : Der D F (plus (plus x y) z) (plus x (plus y z))
  | comm (x y) : Der D F (plus x y) (plus y x)
  | unit (x) : Der D F (plus x zero) x
  | inv (x) : Der D F (plus x (minus x)) zero
  | pair {s t} : F s = F t → Der D F (wordSum D.xs s) (wordSum D.xs t)

def relations (D : Keys K) (F : Bits K → O) : Setoid (Term K) where
  r := Der D F
  iseqv := ⟨Der.refl, Der.sym, Der.chain⟩

abbrev Envelope (D : Keys K) (F : Bits K → O) := Quotient (relations D F)
def pack (D : Keys K) (F : Bits K → O) : Term K → Envelope D F := Quotient.mk _
def letters (D : Keys K) (F : Bits K → O) (i : K) := pack D F (gen i)
def universal (D : Keys K) (F : Bits K → O) : Bank (Envelope D F) where
  z := pack D F zero
  add := Quotient.lift₂ (fun x y => pack D F (plus x y))
    (fun _ _ _ _ p q => Quotient.sound (Der.add p q))
  neg := Quotient.lift (fun x => pack D F (minus x))
    (fun _ _ p => Quotient.sound (Der.neg p))
  assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
    Quotient.sound (Der.assoc (D := D) (F := F) a b c)
  comm := fun x y => Quotient.inductionOn₂ x y fun a b =>
    Quotient.sound (Der.comm (D := D) (F := F) a b)
  unit := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound (Der.unit (D := D) (F := F) a)
  inv := fun x => Quotient.inductionOn x fun a =>
    Quotient.sound (Der.inv (D := D) (F := F) a)

def eval (g : Bank A) (v : K → A) : Term K → A
  | zero => g.z
  | gen i => v i
  | plus x y => g.add (eval g v x) (eval g v y)
  | minus x => g.neg (eval g v x)

theorem eval_sum (g : Bank A) (v : K → A) (xs : List K) (s : Bits K) :
    eval g v (wordSum xs s) = g.sum v xs s := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change eval g v (if s i then plus (gen i) (wordSum xs s) else wordSum xs s) = _
    rw [Bank.cons]; cases s i
    · exact ih
    · exact congrArg (g.add (v i)) ih

def Respects (D : Keys K) (F : Bits K → O) (g : Bank A) (v : K → A) :=
  ∀ s t, F s = F t → g.sum v D.xs s = g.sum v D.xs t

theorem both_eq (f : A → A → A) {x y u v : A} (a : x = y) (b : u = v) :
    f x u = f y v := by rw [a, b]

theorem soundness {D : Keys K} {F : Bits K → O} (g : Bank A) (v : K → A)
    (h : Respects D F g v) {a b : Term K} (r : Der D F a b) :
    eval g v a = eval g v b := by
  induction r with
  | refl => rfl
  | sym _ p => exact p.symm
  | chain _ _ p q => exact p.trans q
  | add _ _ p q => exact both_eq g.add p q
  | neg _ p => exact congrArg g.neg p
  | assoc => exact g.assoc _ _ _
  | comm => exact g.comm _ _
  | unit => exact g.unit _
  | inv => exact g.inv _
  | pair e => rw [eval_sum, eval_sum]; exact h _ _ e

theorem pack_sum (D : Keys K) (F : Bits K → O) (xs : List K) (s : Bits K) :
    pack D F (wordSum xs s) = (universal D F).sum (letters D F) xs s := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change pack D F (if s i then plus (gen i) (wordSum xs s) else wordSum xs s) = _
    rw [Bank.cons]; cases s i
    · exact ih
    · exact congrArg ((universal D F).add (letters D F i)) ih

theorem envelope_respects (D : Keys K) (F : Bits K → O) :
    Respects D F (universal D F) (letters D F) := by
  intro s t e; rw [← pack_sum, ← pack_sum]
  exact @Quotient.sound _ (relations D F) _ _ (Der.pair e)

structure Maps (g : Bank A) (v : K → A) (h : Bank B) (w : K → B) (φ : A → B) : Prop where
  zero : φ g.z = h.z
  add : ∀ a b, φ (g.add a b) = h.add (φ a) (φ b)
  neg : ∀ a, φ (g.neg a) = h.neg (φ a)
  letter : ∀ i, φ (v i) = w i

def Initial (D : Keys K) (F : Bits K → O) (g : Bank A) (v : K → A) :=
  Respects D F g v ∧ ∀ (B : Type) (h : Bank B) (w : K → B), Respects D F h w →
    ∃ φ, Maps g v h w φ ∧ ∀ ψ, Maps g v h w ψ → ψ = φ

theorem envelope_initial (D : Keys K) (F : Bits K → O) :
    Initial D F (universal D F) (letters D F) := by
  refine ⟨envelope_respects D F, ?_⟩
  intro B h w hw
  let φ : Envelope D F → B := Quotient.lift (eval h w) (fun _ _ r => soundness h w hw r)
  refine ⟨φ, ⟨rfl, ?_, ?_, fun _ => rfl⟩, ?_⟩
  · intro x y; exact Quotient.inductionOn₂ x y fun _ _ => rfl
  · intro x; exact Quotient.inductionOn x fun _ => rfl
  · intro ψ m; funext x
    refine Quotient.inductionOn x ?_
    intro a
    change ψ (pack D F a) = eval h w a
    induction a with
    | zero => exact m.zero
    | gen i => exact m.letter i
    | plus a b p q => exact (m.add (pack D F a) (pack D F b)).trans (both_eq h.add p q)
    | minus a p => exact (m.neg (pack D F a)).trans (congrArg h.neg p)

theorem canonical_iso {D : Keys K} {F : Bits K → O} {g : Bank A} {v : K → A}
    {h : Bank B} {w : K → B} (p : Initial D F g v) (q : Initial D F h w) :
    ∃ φ ψ, Maps g v h w φ ∧ Maps h w g v ψ ∧ (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) ∧
      ∀ θ, Maps g v h w θ → θ = φ := by
  obtain ⟨φ, a, u⟩ := p.2 B h w q.1
  obtain ⟨ψ, b, _⟩ := q.2 A g v p.1
  refine ⟨φ, ψ, a, b, ?_, ?_, u⟩
  · obtain ⟨r, _, ur⟩ := p.2 A g v p.1
    have e := ur (fun x => ψ (φ x)) ⟨by rw [a.zero, b.zero],
      by intro i j; rw [a.add, b.add], by intro i; rw [a.neg, b.neg],
      by intro i; rw [a.letter, b.letter]⟩
    exact fun x => congrFun (e.trans (ur id ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩).symm) x
  · obtain ⟨r, _, ur⟩ := q.2 B h w q.1
    have e := ur (fun y => φ (ψ y)) ⟨by rw [b.zero, a.zero],
      by intro i j; rw [b.add, a.add], by intro i; rw [b.neg, a.neg],
      by intro i; rw [b.letter, a.letter]⟩
    exact fun y => congrFun (e.trans (ur id ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩).symm) y

def Closed (D : Keys K) (F : Bits K → O) :=
  ∀ s t, Der D F (wordSum D.xs s) (wordSum D.xs t) → F s = F t

theorem exact_iff_closed (D : Keys K) (F : Bits K → O) :
    (∃ (A : Type) (g : Bank A) (v : K → A), ∀ s t,
      F s = F t ↔ g.sum v D.xs s = g.sum v D.xs t) ↔ Closed D F := by
  constructor
  · rintro ⟨A, g, v, h⟩ s t p
    have r := soundness g v (D := D) (F := F) (fun x y => (h x y).mp) p
    rw [eval_sum, eval_sum] at r
    exact (h s t).mpr r
  · intro h
    refine ⟨Envelope D F, universal D F, letters D F, fun s t => ⟨envelope_respects D F s t, ?_⟩⟩
    intro e; rw [← pack_sum, ← pack_sum] at e
    exact h s t (Quotient.exact e)

theorem universal_two_world [DecidableEq K] (D : Keys K) (f : Word K → O) :
    (∃ (A : Type) (g : Bank A) (v : K → A), ∀ u w, f u = f w ↔
      g.sum v D.xs (view (audit u)) = g.sum v D.xs (view (audit w))) ↔
      Survivor f ∧ Closed D (liveMap D f) := by
  constructor
  · rintro ⟨A, g, v, h⟩
    refine ⟨fun u w e => (h u w).mpr (by rw [e]), (exact_iff_closed D _).mp ⟨A, g, v, ?_⟩⟩
    intro s t
    simpa only [audit_emit, view_pure, liveMap] using h (emit D (pureLive s)) (emit D (pureLive t))
  · rintro ⟨hf, hc⟩
    obtain ⟨A, g, v, h⟩ := (exact_iff_closed D _).mpr hc
    have fac (w : Word K) : f w = liveMap D f (view (audit w)) := hf _ _ (by rw [audit_emit, view_pure])
    refine ⟨A, g, v, fun u w => ?_⟩
    rw [fac u, fac w]; exact h _ _

/- Minimal finite tests. Masks use A,B,C from least to most significant bit. -/
abbrev Mask := Fin 8
abbrev Label := Fin 5
abbrev Dir := Fin 3

def lab (m : Mask) : Label :=
  match m.val with
  | 0 => 0
  | 1 | 6 => 1
  | 2 | 5 => 2
  | 3 | 4 => 3
  | _ => 4

def lo (i : Dir) : Mask := if i = 0 then 1 else if i = 1 then 2 else 4
def hi (i : Dir) : Mask := 7 - lo i
def bit (i : Dir) (m : Mask) : Bool := decide (m.val &&& (lo i).val ≠ 0)
def editCode (i : Dir) (putting : Bool) (y : Label) : Label :=
  let j : Label := ⟨i.val + 1, by omega⟩
  if y = 0 || y = 4 then j else if y = j then (if putting then 4 else 0) else 1 - j - y

theorem local_reversible : ∀ i : Dir, ∀ m : Mask,
    (bit i m = true → editCode i false (lab m) = lab (m - lo i)) ∧
    (bit i m = false → editCode i true (lab m) = lab (m + lo i)) := by decide

def cube (g : Bank A) (a b c : A) (m : Mask) : A :=
  match m.val with
  | 0 => g.z
  | 1 => a
  | 2 => b
  | 3 => g.add a b
  | 4 => c
  | 5 => g.add a c
  | 6 => g.add b c
  | _ => g.add (g.add a b) c

theorem opposite_trade (g : Bank A) (a b c : A)
    (p : a = g.add b c) (q : b = g.add a c) (r : c = g.add a b) :
    g.add (g.add a b) c = g.z := by
  have h : g.add c c = g.z := by
    apply g.cancel (t := a)
    rw [g.left, g.comm _ a, ← g.assoc, ← q, ← p]
  exact (congrArg (fun x => g.add x c) r.symm).trans h

theorem no_exact_cube (g : Bank A) (a b c : A)
    (h : ∀ x y, lab x = lab y ↔ cube g a b c x = cube g a b c y) : False := by
  have e := opposite_trade g a b c ((h 1 6).mp rfl) ((h 2 5).mp rfl) ((h 4 3).mp rfl)
  exact (by decide : lab 7 ≠ lab 0) ((h 7 0).mpr e)

def cyclic4 : Bank (Fin 4) where
  z := 0
  add := (· + ·)
  neg := Neg.neg
  assoc := by decide
  comm := by decide
  unit := by decide
  inv := by decide

def pattern4 [DecidableEq O] (a b c d : O) :=
  (decide (a = b), decide (a = c), decide (a = d),
   decide (b = c), decide (b = d), decide (c = d))

theorem square_minimal [DecidableEq O] (a b c d : O)
    (h : a = b ↔ c = d) (k : a = c ↔ b = d) :
    ∃ x y : Fin 4, pattern4 a b c d = pattern4 cyclic4.z x y (cyclic4.add x y) := by
  by_cases p : a = b
  · have q := h.mp p
    subst b; subst d
    by_cases t : a = c
    · subst c; exact ⟨0, 0, by simp [pattern4] <;> decide⟩
    · exact ⟨0, 1, by simp [pattern4, t] <;> decide⟩
  · have q := mt h.mpr p
    by_cases r : a = c
    · have z := k.mp r
      subst c; subst d
      exact ⟨1, 0, by simp [pattern4, p, Ne.symm p] <;> decide⟩
    · have z := mt k.mpr r
      by_cases t : a = d <;> by_cases u : b = c
      · exact ⟨2, 2, by
                        unfold pattern4
                        rw [decide_eq_false p, decide_eq_false q, decide_eq_false r, decide_eq_false z,
                          decide_eq_true t, decide_eq_true u]
                        decide⟩
      · exact ⟨1, 3, by
                        unfold pattern4
                        rw [decide_eq_false p, decide_eq_false q, decide_eq_false r, decide_eq_false z,
                          decide_eq_true t, decide_eq_false u]
                        decide⟩
      · exact ⟨1, 1, by
                        unfold pattern4
                        rw [decide_eq_false p, decide_eq_false q, decide_eq_false r, decide_eq_false z,
                          decide_eq_false t, decide_eq_true u]
                        decide⟩
      · exact ⟨1, 2, by
                        unfold pattern4
                        rw [decide_eq_false p, decide_eq_false q, decide_eq_false r, decide_eq_false z,
                          decide_eq_false t, decide_eq_false u]
                        decide⟩

def cyclic6 : Bank (Fin 6) where
  z := 0
  add := (· + ·)
  neg := Neg.neg
  assoc := by decide
  comm := by decide
  unit := by decide
  inv := by decide

def read6 (n : Fin 6) : Label :=
  match n.val with
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 4 => 2
  | _ => 3

theorem optimal_six : (∀ m, read6 (cube cyclic6 1 4 3 m) = lab m) ∧
    (∀ y, ∃ m, cube cyclic6 1 4 3 m = y) := by decide

theorem no_coarsest (g : Bank A) (a b c : A)
    (ok : ∀ x y, cube g a b c x = cube g a b c y → lab x = lab y)
    (r : ∀ x y, cube cyclic6 1 4 3 x = cube cyclic6 1 4 3 y → cube g a b c x = cube g a b c y)
    (s : ∀ x y, cube cyclic6 1 3 4 x = cube cyclic6 1 3 4 y → cube g a b c x = cube g a b c y) :
    False := by
  have e := opposite_trade g a b c (r 1 6 rfl) (r 2 5 rfl) (s 4 3 rfl)
  exact (by decide : lab 7 ≠ lab 0) (ok 7 0 e)

theorem other_six : (∀ x y, cube cyclic6 1 3 4 x = cube cyclic6 1 3 4 y → lab x = lab y) ∧
    (∀ y, ∃ m, cube cyclic6 1 3 4 m = y) := by decide

/- Tensor lower bound. X is the previous set of attainable sums. -/
namespace Growth
variable (g : Bank A) (a b c : A)
def delta : A := g.add (g.add b c) (g.neg a)
def prev (i : Dir) : A := if i = 0 then g.z else if i = 1 then delta g a b c else g.add c c
def nextD (i : Dir) : A := if i = 0 then delta g a b c else if i = 1 then g.add c c else g.add (g.add a b) c

theorem path (i : Dir) :
    g.add (prev g a b c i) (cube g a b c (hi i)) =
    g.add (nextD g a b c i) (cube g a b c (lo i)) := by
  have p : g.add (delta g a b c) a = g.add b c := by
    unfold delta; rw [g.assoc, g.comm (g.neg a), g.inv, g.unit]
  have cases3 : ∀ j : Dir, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl
  · exact (g.left _).trans p.symm
  · change g.add (delta g a b c) (g.add a c) = g.add (g.add c c) b
    rw [← g.assoc, p, g.assoc, g.comm b]
  · change g.add (g.add c c) (g.add a b) = g.add (g.add (g.add a b) c) c
    rw [g.comm, g.assoc (g.add a b)]

def Sep (X : A → Prop) :=
  ∀ x y, X x → X y → ∀ m n,
    g.add x (cube g a b c m) = g.add y (cube g a b c n) → lab m = lab n

def pick (X : A → Prop) [DecidablePred X] (x : A) : Dir :=
  if X (g.add x (delta g a b c)) then (if X (g.add x (g.add c c)) then 2 else 1) else 0

def base (y : Label) : Mask :=
  match y.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | _ => 7

abbrev Slot := Option Label

def grow (X : A → Prop) [DecidablePred X] (x : A) : Slot → A
  | some y => g.add x (cube g a b c (base y))
  | none =>
    let i := pick g a b c X x
    g.add (g.add x (prev g a b c i)) (cube g a b c (hi i))

def Larger (X : A → Prop) (z : A) := ∃ x m, X x ∧ z = g.add x (cube g a b c m)

variable {g a b c} {X : A → Prop} [DecidablePred X]
theorem first_exit (sep : Sep g a b c X) {x : A} (hx : X x) :
    X (g.add x (prev g a b c (pick g a b c X x))) ∧
    ¬ X (g.add x (nextD g a b c (pick g a b c X x))) := by
  have last : ¬ X (g.add x (g.add (g.add a b) c)) := by
    intro h
    exact (by decide : lab 7 ≠ lab 0) (sep _ _ hx h 7 0 (g.unit _).symm)
  unfold pick
  split
  · split
    · exact ⟨by assumption, last⟩
    · exact ⟨by assumption, by assumption⟩
  · exact ⟨by change X (g.add x g.z); rw [g.unit]; exact hx, by assumption⟩

theorem attainable (sep : Sep g a b c X) {x : A} (hx : X x) (s : Slot) :
    Larger g a b c X (grow g a b c X x s) := by
  cases s with
  | some y => exact ⟨x, base y, hx, rfl⟩
  | none => exact ⟨_, _, (first_exit sep hx).1, rfl⟩

theorem extra_new (sep : Sep g a b c X) {x y : A} (hx : X x) (hy : X y) (j : Label) :
    grow g a b c X x none ≠ grow g a b c X y (some j) := by
  intro e
  let i := pick g a b c X x
  obtain ⟨hp, hn⟩ := first_exit sep hx
  have lbl := sep _ _ hp hy (hi i) (base j) e
  have bEq : ∀ i j, lab (hi i) = lab (base j) → base j = lo i := by decide
  change g.add (g.add x (prev g a b c i)) (cube g a b c (hi i)) =
    g.add y (cube g a b c (base j)) at e
  rw [bEq i j lbl, g.assoc, path, ← g.assoc] at e
  exact hn ((g.cancel e).symm ▸ hy)

theorem sixfold (sep : Sep g a b c X) {x y : A} (hx : X x) (hy : X y) (s t : Slot)
    (e : grow g a b c X x s = grow g a b c X y t) : x = y ∧ s = t := by
  cases s with
  | some j =>
    cases t with
    | none => exact False.elim (extra_new sep hy hx j e.symm)
    | some k =>
      have inj : ∀ j k, lab (base j) = lab (base k) → j = k := by decide
      have p := inj _ _ (sep _ _ hx hy (base j) (base k) e)
      subst k
      exact ⟨g.cancel (t := cube g a b c (base j)) e, rfl⟩
  | none =>
    cases t with
    | some k => exact False.elim (extra_new sep hx hy k e)
    | none =>
      have inj : ∀ i j, lab (hi i) = lab (hi j) → i = j := by decide
      have p := inj _ _ (sep _ _ (first_exit sep hx).1 (first_exit sep hy).1
        (hi (pick g a b c X x)) (hi (pick g a b c X y)) e)
      simp only [grow, p] at e
      exact ⟨g.cancel (g.cancel e), rfl⟩

inductive Stages (g : Bank A) : Nat → (A → Prop) → Prop where
  | start : Stages g 0 (fun x => x = g.z)
  | step {n : Nat} {X : A → Prop} (a b c : A) (test : DecidablePred X) :
      Stages g n X → Sep g a b c X → Stages g (n+1) (Larger g a b c X)

def Digits : Nat → Type
  | 0 => Unit
  | n+1 => Digits n × Slot

omit [DecidablePred X] in
theorem tensor_lower {n : Nat} (st : Stages g n X) :
    ∃ p : Digits n → A, (∀ i, X (p i)) ∧ ∀ i j, p i = p j → i = j := by
  induction st with
  | start => exact ⟨fun _ => g.z, fun _ => rfl, fun i j _ => by cases i; cases j; rfl⟩
  | @step n X a b c test _ sep ih =>
    obtain ⟨p, hp, ip⟩ := ih
    letI := test
    refine ⟨fun z : Digits n × Slot => grow g a b c X (p z.1) z.2,
      fun z => attainable sep (hp _) _, ?_⟩
    rintro ⟨i,s⟩ ⟨j,t⟩ e
    obtain ⟨q,r⟩ := sixfold sep (hp i) (hp j) s t e
    rw [ip i j q, r]
end Growth

open Mark Edit
/- Independence and boundary cases. -/
theorem one_layer (op : A → A → A) (e x : A) (unit : op x e = x)
    (idem : op x x = x) (lc : ∀ a b, op x a = op x b → a = b) : x = e :=
  lc _ _ (idem.trans unit.symm)

def flipM : Mark → Mark | fresh => live | live => fresh | dead => dead
def paint (b : Bool) : Mark → Mark
  | dead => dead
  | _ => if b then live else fresh

theorem drop_duplicate :
    (∀ s, flipM dead = dead ∧ (fun _ : Mark => dead) (flipM s) = dead) ∧
    flipM (flipM fresh) ≠ flipM fresh := by
  exact ⟨fun _ => ⟨rfl,rfl⟩, by decide⟩

theorem drop_order :
    (∀ i s, paint i (paint i s) = paint i s ∧ paint i dead = dead) ∧
    paint true (paint false fresh) ≠ paint false (paint true fresh) := by
  exact ⟨by intro i s; cases i <;> cases s <;> exact ⟨rfl,rfl⟩, by decide⟩

def setOn (_ : Bool) := true
theorem drop_absorption :
    (∀ b : Bool, setOn (setOn b) = setOn b ∧ setOn (id b) = id (setOn b)) ∧
    setOn (id false) ≠ id false ∧
    audit [put (),kill ()] = audit [kill ()] := by
  exact ⟨fun _ => ⟨rfl,rfl⟩, by decide, by funext i; cases i; rfl⟩

theorem unreachable_junk :
    (∀ w : Word Unit, run (fun _ b => b) false w = false) ∧
    ¬ (∀ b : Bool, ∃ w : Word Unit, run (fun _ b => b) false w = b) := by
  have t (w : Word Unit) : run (fun _ b => b) false w = false := by
    induction w with | nil => rfl | cons _ _ h => exact h
  refine ⟨t, ?_⟩
  intro h; obtain ⟨w,hw⟩ := h true
  exact Bool.false_ne_true ((t w).symm.trans hw)

theorem drop_survivor :
    ¬ Survivor (fun w : Word Unit => decide (audit w () = dead)) := by
  intro h
  have e := h [] [kill ()] (by funext i; cases i; rfl)
  exact Bool.false_ne_true e

theorem now_not_predictive :
    view (audit ([] : Word Unit)) = view (audit [kill ()]) ∧
    view (audit [put ()]) ≠ view (audit [kill (),put ()]) := by
  exact ⟨by funext i; cases i; rfl, fun h => Bool.false_ne_true (congrFun h ()).symm⟩

theorem reentry :
    view (audit [put (),kill (),put ()]) () = false ∧
    view (audit [put false,kill false,put true]) true = true ∧
    setOn false ≠ false := by exact ⟨rfl,rfl,by decide⟩

theorem or_collision (debit : Bool → Bool)
    (h : ∀ x : Bool, debit (true || x) = x) : False :=
  Bool.false_ne_true ((h false).symm.trans (h true))

theorem debit_only :
    (∃ d e : Nat → Nat, d 0 = 0 ∧ d 2 = 1 ∧ e 1 = 0 ∧ e 2 = 0) ∧
    (¬ ∃ credit : Nat → Nat, credit 0 = 1 ∧ credit 0 = 2) := by
  refine ⟨⟨fun n => n / 2, fun _ => 0, rfl,rfl,rfl,rfl⟩, ?_⟩
  rintro ⟨f,h,k⟩; exact (by decide : (1 : Nat) ≠ 2) (h.symm.trans k)

theorem nonunit_debit :
    (∀ p s : Nat, (p + 1 + s) - 1 = p + s) ∧ ¬ ∃ n : Nat, 1 + n = 0 := by
  constructor
  · intro p s; omega
  · rintro ⟨n,h⟩; omega

theorem commuting_required (mul : A → A → A) (e : A) (left : ∀ x, mul e x = x)
    (right : ∀ x, mul x e = x) (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (r : A) (d : A → A) (h : ∀ p s, d (mul (mul p r) s) = mul p s) (x : A) :
    mul r x = mul x r := by
  have a := h e (mul x r)
  have b := h (mul r x) e
  rw [left, left] at a
  rw [right, right, assoc r x r] at b
  exact b.symm.trans a

def trans01 (i : Dir) : Dir := if i = 0 then 1 else if i = 1 then 0 else 2
def trans12 (i : Dir) : Dir := if i = 0 then 0 else if i = 1 then 2 else 1

theorem order_witness : (∀ i, trans01 (trans01 i) = i ∧ trans12 (trans12 i) = i) ∧
    trans01 (trans12 0) ≠ trans12 (trans01 0) := by decide

def constOne (_ : Bool) : Fin 4 := 1
theorem zero_needed :
    (∀ x y : Bool, constOne (x || y) + constOne (x && y) = constOne x + constOne y) ∧
    constOne false ≠ 0 := by decide

theorem interaction :
    (false && false) = false ∧ (true && false) = false ∧ (false && true) = false ∧
    (true && true) ≠ ((true && false) ^^ (false && true)) := by decide

theorem distinct_completions : (0 : Fin 4) ≠ 1 ∧ (0 : Fin 6) ≠ 1 ∧
    (1 : Fin 4) + 1 + 1 + 1 = 0 ∧ (1 : Fin 6) + 1 + 1 + 1 ≠ 0 := by decide

/- A certificate contains only sums of equal-output pairs, with orientations.
   The empty presentation (identity observation) gives the free group. -/
abbrev Free (D : Keys K) := Envelope D (id : Bits K → Bits K)
def freeG (D : Keys K) : Bank (Free D) := universal D id
def point (D : Keys K) (s : Bits K) : Free D := pack D id (wordSum D.xs s)

inductive Batch (D : Keys K) (F : Bits K → O) : Free D → Free D → Prop where
  | nil : Batch D F (freeG D).z (freeG D).z
  | one {s t} : F s = F t → Batch D F (point D s) (point D t)
  | flip {x y} : Batch D F x y → Batch D F y x
  | pair {x y u v} : Batch D F x y → Batch D F u v →
      Batch D F ((freeG D).add x u) ((freeG D).add y v)

def Balance (D : Keys K) (F : Bits K → O) (x y : Free D) :=
  ∃ a b, Batch D F a b ∧ (freeG D).add x a = (freeG D).add y b

theorem balance_refl {D : Keys K} {F : Bits K → O} {x y : Free D} (h : x = y) :
    Balance D F x y := ⟨_, _, .nil, by rw [h]⟩

theorem balance_chain {D : Keys K} {F : Bits K → O} {x y z : Free D}
    (p : Balance D F x y) (q : Balance D F y z) : Balance D F x z := by
  obtain ⟨a,b,r,e⟩ := p
  obtain ⟨c,d,t,f⟩ := q
  refine ⟨_, _, .pair r t, ?_⟩
  let g := freeG D
  rw [← g.assoc, e, g.assoc y, g.comm b c, ← g.assoc, f, g.assoc, g.comm d b]

theorem neg_cross (g : Bank A) (x y b : A) :
    g.add (g.add (g.neg x) b) (g.add x y) = g.add b y := by
  rw [g.four, g.comm (g.neg x), g.inv, g.left]

theorem derivation_balance {D : Keys K} {F : Bits K → O} {x y : Term K}
    (h : Der D F x y) : Balance D F (pack D id x) (pack D id y) := by
  let g := freeG D
  let u : Term K → Free D := pack D id
  induction h with
  | refl => exact balance_refl rfl
  | sym _ p =>
    obtain ⟨_,_,r,e⟩ := p
    exact ⟨_,_,.flip r,e.symm⟩
  | chain _ _ p q => exact balance_chain p q
  | @add x y z w _ _ p q =>
    obtain ⟨a,b,r,e⟩ := p
    obtain ⟨c,d,t,f⟩ := q
    refine ⟨_,_,.pair r t, ?_⟩
    change g.add (g.add (u x) (u z)) (g.add a c) = g.add (g.add (u y) (u w)) (g.add b d)
    change g.add (u x) a = g.add (u y) b at e
    change g.add (u z) c = g.add (u w) d at f
    rw [g.four, e, f, g.four]
  | @neg x y _ p =>
    obtain ⟨a,b,r,e⟩ := p
    refine ⟨_,_,.flip r, ?_⟩
    change g.add (g.neg (u x)) b = g.add (g.neg (u y)) a
    change g.add (u x) a = g.add (u y) b at e
    apply g.cancel (t := g.add (u x) (u y))
    rw [neg_cross, g.comm (u x) (u y), neg_cross, g.comm b, g.comm a, e]
  | assoc x y z => exact balance_refl (g.assoc (u x) (u y) (u z))
  | comm x y => exact balance_refl (g.comm (u x) (u y))
  | unit x => exact balance_refl (g.unit (u x))
  | inv x => exact balance_refl (g.inv (u x))
  | @pair s t e => exact ⟨_,_,.one e.symm, g.comm (point D s) (point D t)⟩

theorem balance_complete {D : Keys K} {F : Bits K → O} {s t : Bits K}
    (p : Balance D F (point D s) (point D t)) :
    Der D F (wordSum D.xs s) (wordSum D.xs t) := by
  let g := universal D F
  let v := letters D F
  have h : Respects D (id : Bits K → Bits K) g v := by
    intro x y e; change x = y at e; rw [e]
  obtain ⟨φ,m,_⟩ := (envelope_initial D id).2 _ g v h
  have lift (x : Term K) : φ (pack D id x) = pack D F x := by
    induction x with
    | zero => exact m.zero
    | gen i => exact m.letter i
    | plus a b l r => exact (m.add _ _).trans (both_eq g.add l r)
    | minus a e => exact (m.neg _).trans (congrArg g.neg e)
  have batches {x y} (b : Batch D F x y) : φ x = φ y := by
    induction b with
    | nil => rfl
    | @one s t e =>
      unfold point; rw [lift, lift]
      exact @Quotient.sound _ (relations D F) _ _ (Der.pair e)
    | flip _ e => exact e.symm
    | pair _ _ l r => exact (m.add _ _).trans ((both_eq g.add l r).trans (m.add _ _).symm)
  obtain ⟨a,b,r,e⟩ := p
  have eq := (m.add (point D s) a).symm.trans ((congrArg φ e).trans (m.add (point D t) b))
  rw [batches r] at eq
  have eq' := g.cancel eq
  unfold point at eq'
  rw [lift, lift] at eq'
  exact Quotient.exact eq'

theorem finite_trade_criterion (D : Keys K) (F : Bits K → O) :
    (∃ (A : Type) (g : Bank A) (v : K → A), ∀ s t,
      F s = F t ↔ g.sum v D.xs s = g.sum v D.xs t) ↔
    ∀ s t, Balance D F (point D s) (point D t) → F s = F t := by
  rw [exact_iff_closed]
  exact ⟨fun h s t p => h s t (balance_complete p),
    fun h s t r => h s t (derivation_balance r)⟩

theorem debit_fiber (before after : K → O) (pick : O → K)
    (available : ∀ i, after (pick (after i)) = after i) :
    (∃ debit : O → O, ∀ i, debit (after i) = before i) ↔
    ∀ i j, after i = after j → before i = before j := by
  constructor
  · rintro ⟨d,h⟩ i j e; rw [← h i, ← h j, e]
  · intro h; exact ⟨fun y => before (pick y), fun i => h _ _ (available i)⟩

#print axioms Bank.left
#print axioms Bank.undo
#print axioms Bank.cancel
#print axioms Bank.swap
#print axioms Bank.four
#print axioms Bank.cons
#print axioms Bank.empty
#print axioms sum_modular
#print axioms reconstruct
#print axioms valuation_normal_form
#print axioms singleton_sum
#print axioms hot_debit
#print axioms view_pure
#print axioms sticky_modular
#print axioms audit_append
#print axioms audit_emit
#print axioms redundant
#print axioms absorbs
#print axioms dominated
#print axioms commute_words
#print axioms audit_kernel
#print axioms audit_universal
#print axioms probe_view
#print axioms probe_separates
#print axioms predictive_kernel
#print axioms additive_nerode
#print axioms survivor_factor
#print axioms readout_iff
#print axioms eval_sum
#print axioms both_eq
#print axioms soundness
#print axioms pack_sum
#print axioms envelope_respects
#print axioms envelope_initial
#print axioms canonical_iso
#print axioms exact_iff_closed
#print axioms universal_two_world
#print axioms local_reversible
#print axioms opposite_trade
#print axioms no_exact_cube
#print axioms square_minimal
#print axioms optimal_six
#print axioms no_coarsest
#print axioms other_six
#print axioms Growth.path
#print axioms Growth.first_exit
#print axioms Growth.attainable
#print axioms Growth.extra_new
#print axioms Growth.sixfold
#print axioms Growth.tensor_lower
#print axioms one_layer
#print axioms drop_duplicate
#print axioms drop_order
#print axioms drop_absorption
#print axioms unreachable_junk
#print axioms drop_survivor
#print axioms now_not_predictive
#print axioms reentry
#print axioms or_collision
#print axioms debit_only
#print axioms nonunit_debit
#print axioms commuting_required
#print axioms order_witness
#print axioms zero_needed
#print axioms interaction
#print axioms distinct_completions
#print axioms balance_refl
#print axioms balance_chain
#print axioms neg_cross
#print axioms derivation_balance
#print axioms balance_complete
#print axioms finite_trade_criterion
#print axioms debit_fiber
end Jubilee.V10.D08
