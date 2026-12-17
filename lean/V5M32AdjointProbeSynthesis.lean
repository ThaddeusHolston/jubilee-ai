import Init

/- V5-M32. Finite public support, deterministic binary programs and exact
   integer units. A class is a decision, not necessarily a single world. -/
set_option autoImplicit false
namespace M32

section Support
variable {W Q : Type} (t : W → Nat) (a : Q → W → Bool)

def classes : List W → List Nat
  | [] => []
  | w :: ws => t w :: (classes ws).erase (t w)

theorem classes_spec (S : List W) (i : Nat) :
    i ∈ classes t S ↔ ∃ w ∈ S, t w = i := by
  induction S with
  | nil => simp [classes]
  | cons w S ih =>
    by_cases e : i = t w
    · subst i
      exact iff_of_true (by simp [classes]) ⟨w, by simp, rfl⟩
    · rw [classes, List.mem_cons, List.mem_erase_of_ne e, ih]
      simp only [List.mem_cons]
      grind

theorem classes_unique (S : List W) : (classes t S).Nodup := by
  induction S with
  | nil => simp [classes]
  | cons w S ih =>
    rw [classes, List.nodup_cons]
    exact ⟨ih.not_mem_erase, ih.erase _⟩

def cell (S : List W) (q : Q) (b : Bool) : List W :=
  S.filter (fun w => a q w == b)

theorem cell_spec (S : List W) (q : Q) (b : Bool) (i : Nat) :
    i ∈ classes t (cell a S q b) ↔ ∃ w ∈ S, a q w = b ∧ t w = i := by
  simp only [classes_spec, cell, List.mem_filter, beq_iff_eq]
  grind

theorem pure_iff (S : List W) :
    (classes t S).length ≤ 1 ↔ ∀ x ∈ S, ∀ y ∈ S, t x = t y := by
  constructor
  · intro h x hx y hy
    have u := (classes_spec t S (t x)).mpr ⟨x,hx,rfl⟩
    have v := (classes_spec t S (t y)).mpr ⟨y,hy,rfl⟩
    revert h u v
    cases classes t S with
    | nil => simp
    | cons i l =>
      cases l <;> simp <;> grind
  · intro h
    cases S with
    | nil => simp [classes]
    | cons w ws =>
      have sub : classes t (w :: ws) ⊆ [t w] := by
        intro i hi
        obtain ⟨x,hx,rfl⟩ := (classes_spec t _ _).mp hi
        simp [h x hx w (by simp)]
      exact (classes_unique t _).length_le_of_subset sub

-- The menu may be recomputed after each reply. 'can' quantifies over
-- contingent choices, with a free terminal decision on a pure support.
def can (menu : List W → List Q) : Nat → List W → Prop
  | 0, S => (classes t S).length ≤ 1
  | d+1, S => (classes t S).length ≤ 1 ∨
      ∃ q ∈ menu S, ∀ b, can menu d (cell a S q b)

def separates (S : List W) (qs : List Q) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, t x ≠ t y → ∃ q ∈ qs, a q x ≠ a q y

theorem separation_needed (qs : List Q) (d : Nat) (S : List W)
    (h : can t a (fun _ => qs) d S) : separates t a S qs := by
  induction d generalizing S with
  | zero =>
    intro x hx y hy ne
    exact (ne ((pure_iff t S).mp h x hx y hy)).elim
  | succ d ih =>
    intro x hx y hy ne
    rw [can] at h
    rcases h with p | ⟨q,hq,c⟩
    · exact (ne ((pure_iff t S).mp p x hx y hy)).elim
    by_cases e : a q x = a q y
    · exact ih _ (c (a q y)) x (by simp [cell,hx,e]) y (by simp [cell,hy]) ne
    · exact ⟨q,hq,e⟩

theorem separation_schedule (qs : List Q) (S : List W) (plan : List Q)
    (sub : plan ⊆ qs) (h : separates t a S plan) :
    can t a (fun _ => qs) plan.length S := by
  induction plan generalizing S with
  | nil =>
    apply (pure_iff t S).mpr
    intro x hx y hy
    apply Decidable.byContradiction
    intro ne
    obtain ⟨_, u, _⟩ := h x hx y hy ne
    simp at u
  | cons q rest ih =>
    rw [List.length_cons, can]
    refine Or.inr ⟨q, sub (by simp), fun b => ih _ (fun _ hm => sub (List.mem_cons_of_mem _ hm)) ?_⟩
    intro x hx y hy ne
    simp only [cell, List.mem_filter, beq_iff_eq] at hx hy
    obtain ⟨r, hr, diff⟩ := h x hx.1 y hy.1 ne
    exact ⟨r, (List.mem_cons.mp hr).resolve_left (by
      intro eq
      subst r
      exact diff (hx.2.trans hy.2.symm)), diff⟩

theorem support_separation (S : List W) (qs : List Q) :
    (∃ d, can t a (fun _ => qs) d S) ↔ separates t a S qs := by
  constructor
  · rintro ⟨d,h⟩
    exact separation_needed t a qs d S h
  · intro h
    exact ⟨qs.length, separation_schedule t a qs S qs (fun _ u => u) h⟩

-- A target present on both sides consumes at least one extra slot.
def branch (S : List W) (q : Q) (b : Bool) := classes t (cell a S q b)

theorem split_accounting (S : List W) (q : Q) :
    let L := branch t a S q false
    let R := branch t a S q true
    (classes t S).length ≤ L.length + R.length ∧
    (∀ i ∈ L, i ∈ R → (classes t S).length < L.length + R.length) := by
  intro L R
  have sub : classes t S ⊆ L ++ R := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := (classes_spec t _ _).mp hi
    apply List.mem_append.mpr
    cases e : a q w with
    | false => exact Or.inl ((cell_spec t a S q false _).mpr ⟨w,hw,e,rfl⟩)
    | true => exact Or.inr ((cell_spec t a S q true _).mpr ⟨w,hw,e,rfl⟩)
  constructor
  · simpa only [List.length_append] using (classes_unique t S).length_le_of_subset sub
  intro i hl hr
  have sub' : classes t S ⊆ L.erase i ++ R := by
    intro j hj
    apply List.mem_append.mpr
    by_cases e : j = i
    · exact Or.inr (e.symm ▸ hr)
    rw [List.mem_erase_of_ne e]
    exact List.mem_append.mp (sub hj)
  have u := (classes_unique t S).length_le_of_subset sub'
  rw [List.length_append, List.length_erase_of_mem hl] at u
  have := List.length_pos_of_mem hl
  omega

variable (menu : List W → List Q)

theorem decision_bound (d : Nat) (S : List W) (h : can t a menu d S) :
    (classes t S).length ≤ 2^d := by
  induction d generalizing S with
  | zero => exact h
  | succ d ih =>
    rw [can] at h
    rcases h with p | ⟨q,_,c⟩
    · exact Nat.le_trans p (Nat.pow_pos (by decide))
    have l := ih _ (c false)
    have r := ih _ (c true)
    have u := (split_accounting t a S q).1
    unfold branch at u
    rw [Nat.pow_succ]
    omega

-- This predicate requires actual questions from the prefix menu throughout.
def balanced : Nat → List W → Prop
  | 0, S => (classes t S).length = 1
  | d+1, S => ∃ q ∈ menu S,
      (∀ i ∈ branch t a S q false, i ∉ branch t a S q true) ∧
      ∀ b, (branch t a S q b).length = 2^d ∧ balanced d (cell a S q b)

theorem full_depth_iff (d : Nat) (S : List W) (full : (classes t S).length = 2^d) :
    can t a menu d S ↔ balanced t a menu d S := by
  induction d generalizing S with
  | zero => simp [can, balanced, full]
  | succ d ih =>
    rw [can, balanced]
    rw [Nat.pow_succ] at full
    have pos : 0 < 2^d := Nat.pow_pos (by decide)
    constructor
    · rintro (p | ⟨q,hq,c⟩)
      · omega
      have l : (branch t a S q false).length ≤ 2^d := decision_bound t a menu d _ (c false)
      have r : (branch t a S q true).length ≤ 2^d := decision_bound t a menu d _ (c true)
      obtain ⟨u,v⟩ := split_accounting t a S q
      refine ⟨q,hq,?_,?_⟩
      · intro i hl hr
        have := v i hl hr
        omega
      · intro b
        have e : (branch t a S q b).length = 2^d := by cases b <;> omega
        exact ⟨e,(ih _ e).mp (c b)⟩
    · rintro ⟨q,hq,_,c⟩
      exact Or.inr ⟨q,hq,fun b => (ih _ (c b).1).mpr (c b).2⟩

theorem minimax (d : Nat) (S : List W) (full : (classes t S).length = 2^d)
    (real : balanced t a menu d S) :
    can t a menu d S ∧ ∀ m, can t a menu m S → d ≤ m := by
  refine ⟨(full_depth_iff t a menu d S full).mpr real, ?_⟩
  intro m h
  have bound := decision_bound t a menu m S h
  rw [full] at bound
  exact Nat.le_of_not_gt (fun hlt => Nat.not_lt_of_ge bound (Nat.pow_lt_pow_right (by decide) hlt))

end Support

abbrev Vec := Nat → Int
abbrev Radii := Nat → Nat

def dot (p v : Vec) : List Nat → Int
  | [] => 0
  | i :: is => p i * v i + dot p v is

def radius (e : Radii) (v : Vec) : List Nat → Nat
  | [] => 0
  | i :: is => e i * (v i).natAbs + radius e v is

def Box (s h : Vec) (r : Radii) := ∀ i, (s i - h i).natAbs ≤ r i

theorem projection_bound (p h v : Vec) (e : Radii) (ok : Box p h e) (cs : List Nat) :
    (dot p v cs - dot h v cs).natAbs ≤ radius e v cs := by
  induction cs with
  | nil => simp [dot, radius]
  | cons i cs ih =>
    simp only [dot, radius]
    rw [show p i * v i + dot p v cs - (h i * v i + dot h v cs) =
      (p i - h i) * v i + (dot p v cs - dot h v cs) by grind]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (ok i)) ih

theorem nuisance_invariance (p x v : Vec) (cs : List Nat) (z : Int)
    (orth : dot p v cs = 0) :
    dot p (fun i => x i + z * v i) cs = dot p x cs := by
  have lin : dot p (fun i => x i + z * v i) cs = dot p x cs + z * dot p v cs := by
    clear orth
    induction cs with
    | nil => simp [dot]
    | cons i cs ih => simp only [dot, ih]; grind
  rw [lin, orth, Int.mul_zero, Int.add_zero]

-- Replicate each rank m times. The other coordinates contribute the
-- same sum u for each rank. Their aggregate disappears from the contrast.
def contrast (l r x y : Int) := r*x - l*y

theorem product_contrast (l r x y m u s : Int) :
    contrast (l*m) (r*m) (m*s*x + l*u) (m*s*y + r*u) =
    m*m*s * contrast l r x y := by
  unfold contrast
  grind

-- Exact one-axis weight times squared signed sensitivity. The denominator
-- is positive. Fractions are compared by cross multiplication.
structure Probe where
  axis : Nat
  num : Nat
  den : Nat
  positive : 0 < den
  deriving DecidableEq

def gain (axis : Nat) (L R : List Nat) : Probe :=
  let c := contrast L.length R.length L.sum R.sum
  ⟨axis, c.natAbs^2, max 1 (L.length * R.length * (L.length + R.length)^2),
    Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)⟩

def beats (s : Vec) (u v : Probe) : Prop :=
  (v.num * u.den) * (s v.axis).natAbs^2 < (u.num * v.den) * (s u.axis).natAbs^2

instance (s : Vec) (u v : Probe) : Decidable (beats s u v) := by
  unfold beats
  infer_instance

def top (s : Vec) (u : Probe) (others : List Probe) : Prop :=
  ∀ v ∈ others, beats s u v

def near (x : Int) (r : Nat) : Int :=
  if x < 0 then -((x.natAbs - r : Nat) : Int) else ((x.natAbs - r : Nat) : Int)

def far (x : Int) (r : Nat) : Int := if x < 0 then x - r else x + r

theorem endpoints (x : Int) (r : Nat) :
    (near x r - x).natAbs ≤ r ∧ (far x r - x).natAbs ≤ r ∧
    (near x r).natAbs = x.natAbs - r ∧ (far x r).natAbs = x.natAbs + r := by
  unfold near far
  split <;> omega

theorem square_bracket (z x : Int) (r : Nat) (ok : (z-x).natAbs ≤ r) :
    (near x r).natAbs^2 ≤ z.natAbs^2 ∧ z.natAbs^2 ≤ (far x r).natAbs^2 := by
  obtain ⟨_,_,a,b⟩ := endpoints x r
  rw [a,b]
  exact ⟨Nat.pow_le_pow_left (by omega) 2, Nat.pow_le_pow_left (by omega) 2⟩

-- ONE adverse vector. A shared axis cannot take two different errors.
def adverse (h : Vec) (r : Radii) (u : Probe) : Vec :=
  fun i => if i = u.axis then near (h i) (r i) else far (h i) (r i)

def certify (h : Vec) (r : Radii) (u : Probe) (others : List Probe) : Bool :=
  others.all (fun v => decide (beats (adverse h r u) u v))

theorem adverse_feasible (h : Vec) (r : Radii) (u : Probe) : Box (adverse h r u) h r := by
  intro i
  obtain ⟨l,k,_⟩ := endpoints (h i) (r i)
  unfold adverse
  split <;> assumption

theorem adverse_dominance (h s : Vec) (r : Radii) (u v : Probe) (ok : Box s h r)
    (win : beats (adverse h r u) u v) : beats s u v := by
  have lo := (square_bracket _ _ _ (ok u.axis)).1
  have hi := (square_bracket _ _ _ (ok v.axis)).2
  unfold beats at win ⊢
  by_cases eq : v.axis = u.axis
  · simp only [adverse, eq, ↓reduceIte] at win ⊢
    have pos : 0 < (near (h u.axis) (r u.axis)).natAbs^2 := by
      apply Nat.pos_of_ne_zero
      intro zero
      simp [zero] at win
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_right win) (Nat.lt_of_lt_of_le pos lo)
  · simp only [adverse, eq, ↓reduceIte] at win
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hi)
      (Nat.lt_of_lt_of_le win (Nat.mul_le_mul_left _ lo))

theorem certify_iff (h : Vec) (r : Radii) (u : Probe) (others : List Probe) :
    certify h r u others = true ↔ ∀ s, Box s h r → top s u others := by
  simp only [certify, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro test s ok v hv
    exact adverse_dominance h s r u v ok (test v hv)
  · intro robust
    exact robust _ (adverse_feasible h r u)

def sensitivities (p : Vec) (D : Nat → Vec) (cs : List Nat) : Vec :=
  fun i => dot p (D i) cs

def errors (e : Radii) (D : Nat → Vec) (cs : List Nat) : Radii :=
  fun i => radius e (D i) cs

theorem adjoint_top (p h : Vec) (e : Radii) (D : Nat → Vec) (cs : List Nat)
    (u : Probe) (others : List Probe) (ok : Box p h e)
    (pass : certify (sensitivities h D cs) (errors e D cs) u others = true) :
    top (sensitivities p D cs) u others := by
  apply (certify_iff _ _ _ _).mp pass
  exact fun i => projection_bound p h (D i) e ok cs

-- A unit error at the touching boundary can tie. One more unit of
-- separation is sufficient. A still larger uncertainty can reverse order.
def pair (x y : Int) : Vec := fun i => if i = 0 then x else y

theorem touching :
    let u := gain 0 [0,1] [2,3]
    let v := gain 1 [0,1] [2,3]
    beats (pair 5 3) u v ∧ certify (pair 5 3) (fun _ => 1) u [v] = false ∧
    Box (pair 4 4) (pair 5 3) (fun _ => 1) ∧ ¬ beats (pair 4 4) u v ∧
    certify (pair 6 3) (fun _ => 1) u [v] = true ∧
    Box (pair 3 5) (pair 5 3) (fun _ => 2) ∧ beats (pair 3 5) v u := by
  intro u v
  refine ⟨by decide +revert, by decide +revert, ?_, by decide +revert, by decide +revert,
    ?_, by decide +revert⟩ <;> intro i <;> simp only [pair] <;> split <;> decide

-- Compose the certificate with a state-dependent physical menu. Include
-- zero as a rival so even a singleton proposal must have positive gain.
def baseline : Probe := ⟨0,0,1,by decide⟩

section Policy
variable {W Q : Type} [DecidableEq Q]
variable (m : List W → List Q) (weight : List W → Q → Probe)

def alternatives (U : List W) (q : Q) : List Probe :=
  baseline :: ((m U).filter (fun j => decide (j ≠ q))).map (weight U)

def checked (h : Vec) (r : Radii) (U : List W) : List Q :=
  (m U).filter (fun q => certify h r (weight U q) (alternatives m weight U q))

theorem checked_sound (s h : Vec) (r : Radii) (U : List W) (q : Q)
    (ok : Box s h r) (allowed : q ∈ checked m weight h r U) :
    q ∈ m U ∧ beats s (weight U q) baseline ∧
    ∀ j ∈ m U, j ≠ q → beats s (weight U q) (weight U j) := by
  obtain ⟨mem,test⟩ := List.mem_filter.mp allowed
  have win := (certify_iff _ _ _ _).mp test s ok
  refine ⟨mem,win _ (by simp [alternatives]),?_⟩
  intro j hj ne
  apply win
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_filter.mpr
    ⟨hj,decide_eq_true ne⟩,rfl⟩)

theorem certified_minimax (t : W → Nat) (a : Q → W → Bool) (h : Vec) (r : Radii)
    (d : Nat) (U : List W) (full : (classes t U).length = 2^d)
    (real : balanced t a (checked m weight h r) d U) :
    can t a (checked m weight h r) d U ∧ can t a m d U ∧
    (∀ k, can t a m k U → d ≤ k) ∧
    ∀ p ph e D cs, Box p ph e → sensitivities ph D cs = h → errors e D cs = r →
      ∀ V q, q ∈ checked m weight h r V →
        top (sensitivities p D cs) (weight V q) (alternatives m weight V q) := by
  have c := (full_depth_iff t a _ d U full).mpr real
  refine ⟨c,?_,?_,?_⟩
  · clear full real
    induction d generalizing U with
    | zero => exact c
    | succ k ih =>
      rw [can] at c ⊢
      rcases c with stop | ⟨q,mem,sub⟩
      · exact Or.inl stop
      exact Or.inr ⟨q,(List.mem_filter.mp mem).1,fun b => ih _ (sub b)⟩
  · intro k tree
    have bd := decision_bound t a m k U tree
    rw [full] at bd
    exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge bd (Nat.pow_lt_pow_right (by decide) lt))
  · intro p ph e D cs ok he re V q mem
    apply adjoint_top p ph e D cs _ _ ok
    rw [he,re]
    exact (List.mem_filter.mp mem).2

end Policy

namespace Fixture
-- Four labels, four nuisance positions. Cuts act on x. The last program
-- asks for occupancy of the top row of a 2 by 2 nuisance panel.
abbrev W := Nat × Nat
def S : List W := (List.range 4).flatMap (fun x => (List.range 4).map (fun y => (x,y)))
def label (w : W) := w.1
def answer (q : Nat) (w : W) : Bool :=
  if q = 0 then decide (w.2 / 2 < 1) else decide (w.1 < q)
def menu (_ : List W) := [2,1,3,0]

def D (i : Nat) : Vec := if i = 0 then pair 3 4 else pair 4 (-3)
def p := pair 3 4
def h := pair 4 3
def e : Radii := fun _ => 1
def cs := [0,1]
def probeAt (U : List W) (q : Nat) : Probe :=
  let coord : W → Nat := if q = 0 then Prod.snd else Prod.fst
  gain (if q = 0 then 1 else 0) (branch coord answer U q true) (branch coord answer U q false)
def probe := probeAt S
def rivals := [probe 1, probe 3, probe 0]

theorem concrete_balance (qs : List W → List Nat) (root : 2 ∈ qs S)
    (yes : 1 ∈ qs (cell answer S 2 true)) (no : 3 ∈ qs (cell answer S 2 false)) :
    balanced label answer qs 2 S := by
  refine ⟨2, root, ?_, ?_⟩
  · intro i u v
    have l : branch label answer S 2 false = [2,3] := by decide
    have r : branch label answer S 2 true = [0,1] := by decide
    simp [l,r] at u v
    omega
  · intro b
    cases b
    · refine ⟨by decide,3,no,?_,?_⟩
      · intro i u v
        have l : branch label answer (cell answer S 2 false) 3 false = [3] := by decide
        have r : branch label answer (cell answer S 2 false) 3 true = [2] := by decide
        simp [l,r] at u v
        omega
      · intro c; cases c <;> simp only [balanced] <;> decide
    · refine ⟨by decide,1,yes,?_,?_⟩
      · intro i u v
        have l : branch label answer (cell answer S 2 true) 1 false = [1] := by decide
        have r : branch label answer (cell answer S 2 true) 1 true = [0] := by decide
        simp [l,r] at u v
        omega
      · intro c; cases c <;> simp only [balanced] <;> decide

theorem realizable :
    S.length = 16 ∧ (classes label S).length = 2^2 ∧
    balanced label answer menu 2 S ∧ separates label answer S (menu S) ∧
    can label answer menu 2 S ∧ (∀ d, can label answer menu d S → 2 ≤ d) ∧
    dot (D 0) (D 0) cs = 25 ∧ dot (D 1) (D 1) cs = 25 ∧
    dot p (D 0) cs = 25 ∧ dot p (D 1) cs = 0 ∧
    (∀ x z, dot p (fun i => x i + z * D 1 i) cs = dot p x cs) ∧
    (∀ b, branch label answer S 0 b = [0,1,2,3]) ∧
    p ≠ h ∧ Box p h e ∧
    sensitivities h D cs 0 = 24 ∧ sensitivities h D cs 1 = 7 ∧
    errors e D cs 0 = 7 ∧ errors e D cs 1 = 7 ∧
    certify (sensitivities h D cs) (errors e D cs) (probe 2) rivals = true ∧
    top (sensitivities p D cs) (probe 2) rivals := by
  have ok : Box p h e := by
    intro i
    simp only [p,h,pair,e]
    split <;> decide
  have pass : certify (sensitivities h D cs) (errors e D cs) (probe 2) rivals = true := by decide
  have real := concrete_balance menu (by decide) (by decide) (by decide)
  obtain ⟨c,m⟩ := minimax label answer menu 2 S (by decide) real
  refine ⟨by decide,by decide,real,separation_needed label answer (menu S) 2 S c,
    c,m,by decide,by decide,by decide,by decide,
    fun x z => nuisance_invariance p x (D 1) cs z (by decide),?_,?_,ok,by decide,by decide,
    by decide,by decide,pass,adjoint_top p h e D cs _ _ ok pass⟩
  · intro b; cases b <;> decide
  · intro eq
    have ne : p 0 ≠ h 0 := by decide
    exact ne (congrFun eq 0)

-- Tighten one component after calibration. The first certificate alone
-- does not license a second purchase at the smaller signal spread.
def fine := pair 4 4
def tol : Radii := fun i => if i = 0 then 1 else 0
def live (U : List W) := (menu U).filter (fun q =>
  !(cell answer U q true).isEmpty && !(cell answer U q false).isEmpty)
def policy (ph : Vec) (er : Radii) :=
  checked live probeAt (sensitivities ph D cs) (errors er D cs)

theorem end_to_end :
    Box p fine tol ∧ p ≠ fine ∧
    policy h e S = [2] ∧ policy h e (cell answer S 2 true) = [] ∧
    policy fine tol S = [2] ∧ policy fine tol (cell answer S 2 true) = [1] ∧
    policy fine tol (cell answer S 2 false) = [3] ∧
    can label answer (policy fine tol) 2 S ∧ can label answer live 2 S ∧
    (∀ k, can label answer live k S → 2 ≤ k) ∧
    ∀ V q, q ∈ policy fine tol V →
      top (sensitivities p D cs) (probeAt V q) (alternatives live probeAt V q) := by
  have ok : Box p fine tol := by
    intro i
    simp only [p,fine,pair,tol]
    split <;> decide
  have root : policy fine tol S = [2] := by decide
  have yes : policy fine tol (cell answer S 2 true) = [1] := by decide
  have no : policy fine tol (cell answer S 2 false) = [3] := by decide
  have real := concrete_balance (policy fine tol) (by simp [root]) (by simp [yes]) (by simp [no])
  obtain ⟨ca,cb,lb,win⟩ := certified_minimax live probeAt label answer
    (sensitivities fine D cs) (errors tol D cs) 2 S (by decide) real
  exact ⟨ok,fun eq => (by decide : p 0 ≠ fine 0) (congrFun eq 0),
    by decide,by decide,root,yes,no,ca,cb,lb,win p fine tol D cs ok rfl rfl⟩

def single (q : Nat) (w : W) := decide (label w = q)

theorem separation_alone :
    separates label single S [0,1,2,3] ∧
    ¬ can label single (fun _ => [0,1,2,3]) 2 S := by
  constructor
  · intro x hx y _ ne
    have mem : label x ∈ classes label S := (classes_spec label _ _).mpr ⟨x,hx,rfl⟩
    rw [show classes label S = [0,1,2,3] by decide] at mem
    exact ⟨label x,mem,by simp [single, Ne.symm ne]⟩
  · intro hcan
    obtain ⟨q,hq,_,c⟩ := (full_depth_iff label single _ 2 S (by decide)).mp hcan
    have eql := (c true).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> revert eql <;> decide

end Fixture
end M32

#print axioms M32.classes_spec
#print axioms M32.classes_unique
#print axioms M32.cell_spec
#print axioms M32.pure_iff
#print axioms M32.separation_needed
#print axioms M32.separation_schedule
#print axioms M32.support_separation
#print axioms M32.split_accounting
#print axioms M32.decision_bound
#print axioms M32.full_depth_iff
#print axioms M32.minimax
#print axioms M32.projection_bound
#print axioms M32.nuisance_invariance
#print axioms M32.product_contrast
#print axioms M32.endpoints
#print axioms M32.square_bracket
#print axioms M32.adverse_feasible
#print axioms M32.adverse_dominance
#print axioms M32.certify_iff
#print axioms M32.adjoint_top
#print axioms M32.touching
#print axioms M32.checked_sound
#print axioms M32.certified_minimax
#print axioms M32.Fixture.concrete_balance
#print axioms M32.Fixture.realizable
#print axioms M32.Fixture.end_to_end
#print axioms M32.Fixture.separation_alone
