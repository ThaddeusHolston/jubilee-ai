import Init

/- V4-M14. All quantities are exact integers. No floating point, solver plugin
   or external library. Signed q is a debit, negative q is regeneration or fill.
   First isolate the bank, then derive its interface from contact mechanics. -/
namespace M14

def post (cap b q : Int) : Int := min cap (b - q)

def Pays (cap b : Int) : List Int → Prop
  | [] => 0 ≤ b ∧ b ≤ cap
  | q :: qs => (0 ≤ b ∧ b ≤ cap) ∧ Pays cap (post cap b q) qs

def need : List Int → Int
  | [] => 0
  | q :: qs => max 0 (q + need qs)

def peak : List Int → Int
  | [] => 0
  | q :: qs => max (need (q :: qs)) (peak qs)

theorem need_nonneg (qs : List Int) : 0 ≤ need qs := by
  cases qs <;> simp only [need] <;> omega

theorem need_le_peak (qs : List Int) : need qs ≤ peak qs := by
  cases qs <;> simp only [peak, need] <;> omega

/-- Empty prefixes count. -/
theorem need_iff (qs : List Int) (b : Int) :
    need qs ≤ b ↔ ∀ u v : List Int, qs = u ++ v → u.sum ≤ b := by
  induction qs generalizing b with
  | nil =>
    constructor
    · intro h u v eq
      cases u with
      | nil => exact h
      | cons => contradiction
    · intro h
      exact h [] [] rfl
  | cons q qs ih =>
    rw [need]
    constructor
    · intro h u v eq
      cases u with
      | nil => simp only [List.sum_nil]; omega
      | cons p ps =>
        obtain ⟨rfl, tail⟩ := List.cons.inj eq
        have t := (ih (b-q)).mp (by omega) ps v tail
        rw [List.sum_cons]
        omega
    · intro h
      have z := h [] (q :: qs) rfl
      simp only [List.sum_nil] at z
      have t : need qs ≤ b - q := by
        apply (ih _).mpr
        intro u v eq
        have r := h (q :: u) v (by rw [eq]; rfl)
        rw [List.sum_cons] at r
        omega
      omega

/-- Every contiguous block is a prefix of a suffix. -/
theorem peak_iff (qs : List Int) (c : Int) :
    peak qs ≤ c ↔ ∀ u v w : List Int, qs = u ++ (v ++ w) → v.sum ≤ c := by
  induction qs with
  | nil =>
    constructor
    · intro h u v w eq
      cases u with
      | cons => contradiction
      | nil => exact (need_iff [] c).mp h v w eq
    · intro h
      exact h [] [] [] rfl
  | cons q qs ih =>
    rw [peak]
    constructor
    · intro h u v w eq
      cases u with
      | nil => exact (need_iff (q :: qs) c).mp (by omega) v w eq
      | cons p ps => exact ih.mp (by omega) ps v w (List.cons.inj eq).2
    · intro h
      have a := (need_iff (q :: qs) c).mpr (h [])
      have b := ih.mpr (fun u v w e => h (q :: u) v w (by rw [e]; rfl))
      omega

/-- Sharp two-threshold characterization for a clipping tank. -/
theorem pays_iff (c b : Int) (qs : List Int) :
    Pays c b qs ↔ b ≤ c ∧ need qs ≤ b ∧ peak qs ≤ c := by
  induction qs generalizing b with
  | nil => simp only [Pays, need, peak]; omega
  | cons q qs ih =>
    have hd := need_le_peak qs
    have hn := need_nonneg qs
    rw [Pays, ih, peak, need]
    simp only [post]
    omega

section Graph
variable {V : Type} (E : V → Int → V → Prop)

inductive Walk : V → List Int → V → Prop where
  | stop (x : V) : Walk x [] x
  | step {x y z : V} {q : Int} {qs : List Int} :
      E x q y → Walk y qs z → Walk x (q :: qs) z

def Robust (c : Int) (x : V) (b : Int) : Prop :=
  ∀ qs y, Walk E x qs y → Pays c b qs

def Certificate (c : Int) (R : V → Int) : Prop :=
  (∀ x, 0 ≤ R x ∧ R x ≤ c) ∧ (∀ x q y, E x q y → q + R y ≤ R x)

def Attained (R : V → Int) : Prop :=
  ∀ x, ∃ qs y, Walk E x qs y ∧ qs.sum = R x

theorem potential_bound {c : Int} {R : V → Int} (h : Certificate E c R)
    {x y : V} {qs : List Int} (w : Walk E x qs y) : qs.sum + R y ≤ R x := by
  induction w with
  | stop => simp
  | @step x m z q qs e _ ih =>
    have ht := h.2 x q m e
    rw [List.sum_cons]
    omega

theorem positive_cycle_obstruction {x : V} {qs : List Int}
    (w : Walk E x qs x) (pos : 0 < qs.sum) (c : Int) (R : V → Int) :
    ¬ Certificate E c R := by
  intro h
  have := potential_bound E h w
  omega

theorem table_pays {c b : Int} {R : V → Int} (h : Certificate E c R)
    {x : V} (lo : R x ≤ b) (hi : b ≤ c) : Robust E c x b := by
  intro qs y w
  induction w generalizing b with
  | stop x =>
    have := h.1 x
    rw [Pays]
    omega
  | @step x m z q qs e _ ih =>
    have a := h.1 x
    have d := h.1 m
    have s := h.2 x q m e
    rw [Pays]
    exact ⟨by omega, ih (by unfold post; omega) (by unfold post; omega)⟩

theorem robust_iff {c b : Int} {R : V → Int} (h : Certificate E c R)
    (tight : Attained E R) (x : V) : Robust E c x b ↔ R x ≤ b ∧ b ≤ c := by
  constructor
  · intro ok
    obtain ⟨qs,y,w,eq⟩ := tight x
    have a := (pays_iff c b qs).mp (ok qs y w)
    have d := (need_iff qs b).mp a.2.1 qs [] (by simp)
    omega
  · rintro ⟨lo,hi⟩
    exact table_pays E h lo hi

/-- Necessity even when an action is voluntary. The continuation is mandatory. -/
theorem latch_iff {c b q : Int} {R : V → Int} (h : Certificate E c R)
    (tight : Attained E R) (y : V) (lo : 0 ≤ b) (hi : b ≤ c) :
    (∀ qs z, Walk E y qs z → Pays c b (q :: qs)) ↔ q + R y ≤ b := by
  have hcap := h.1 y
  have eq := robust_iff E (b := post c b q) h tight y
  constructor
  · intro ok
    have s := eq.mp (fun qs z w => (ok qs z w).2)
    unfold post at s
    omega
  · intro ok qs z w
    exact ⟨⟨lo,hi⟩, eq.mpr (by unfold post; omega) qs z w⟩

/-- A nonempty, upper bounded set of integer costs has an attained maximum. -/
theorem integer_top (P : Int → Prop) (c : Int) (up : ∀ a, P a → a ≤ c)
    (start : P 0) : ∃ r, P r ∧ ∀ a, P a → a ≤ r := by
  classical
  suffices aux : ∀ n : Nat, ∀ x, P x → c - x ≤ (n : Int) →
      ∃ r, P r ∧ ∀ a, P a → a ≤ r by
    exact aux c.toNat 0 start (by omega)
  intro n
  induction n with
  | zero =>
    intro x hx gap
    refine ⟨x, hx, ?_⟩
    intro a ha
    have := up a ha
    omega
  | succ n ih =>
    intro x hx gap
    by_cases h : ∃ a, P a ∧ x < a
    · obtain ⟨a,ha,gt⟩ := h
      exact ih a ha (by omega)
    · refine ⟨x,hx,?_⟩
      intro a ha
      by_cases bad : x < a
      · exact False.elim (h ⟨a,ha,bad⟩)
      · omega

/-- Global duality. All vertices are possible starts, with all finite walks
    adversarial. No finiteness assumption on V or on branching. -/
theorem exact_reserve (c : Int) :
    (∀ x qs y, Walk E x qs y → qs.sum ≤ c) ↔
      ∃ R, Certificate E c R ∧ Attained E R := by
  constructor
  · intro bound
    let P (x : V) (a : Int) := ∃ qs y, Walk E x qs y ∧ qs.sum = a
    have best (x : V) : ∃ r, P x r ∧ ∀ a, P x a → a ≤ r := by
      apply integer_top (P x) c
      · rintro a ⟨qs,y,w,rfl⟩
        exact bound x qs y w
      · exact ⟨[],x,.stop x,rfl⟩
    let R (x : V) := Classical.choose (best x)
    have spec (x : V) : P x (R x) ∧ ∀ a, P x a → a ≤ R x :=
      Classical.choose_spec (best x)
    refine ⟨R, ⟨?_,?_⟩,fun x => (spec x).1⟩
    · intro x
      obtain ⟨qs,y,w,eq⟩ := (spec x).1
      have l := (spec x).2 0 ⟨[],x,.stop x,rfl⟩
      have u := bound x qs y w
      omega
    · intro x q y e
      obtain ⟨qs,z,w,eq⟩ := (spec y).1
      exact (spec x).2 _ ⟨q :: qs,z,.step e w,by rw [List.sum_cons, eq]⟩
  · rintro ⟨R,h,_⟩ x qs y w
    have a := potential_bound E h w
    have l := h.1 y
    have u := h.1 x
    omega

theorem capacity_iff (c : Int) :
    (∀ x, ∃ b, Robust E c x b) ↔ ∃ R, Certificate E c R ∧ Attained E R := by
  constructor
  · intro ok
    apply (exact_reserve E c).mp
    intro x qs y w
    obtain ⟨b,hb⟩ := ok x
    have a := (pays_iff c b qs).mp (hb qs y w)
    have t := (need_iff qs b).mp a.2.1 qs [] (by simp)
    omega
  · rintro ⟨R,h,_⟩ x
    exact ⟨R x, table_pays E h (by omega) (h.1 x).2⟩

end Graph

/- A unit oscillator in contact, at discrete event boundaries. H = x² + v².
   A flow uses the midpoint rule with step two. The work meter depends only
   on forces and displacement. Its conservation law must be proved. -/
structure Plant where
  x : Int
  v : Int
  live : Bool
  deriving DecidableEq, Repr

def energy (p : Plant) : Int := p.x * p.x + p.v * p.v

inductive Event where
  | switch (active : Bool)
  | zero (fee : Int)
  | fill (amount : Int)
  | flow (x v drive load drag : Int)
  | regen
  | dump
  | deliver
  deriving DecidableEq, Repr

def move (p : Plant) : Event → Plant
  | .switch a => {p with live := a}
  | .flow x v _ _ _ => ⟨x,v,p.live⟩
  | .regen | .dump | .deliver => {p with v := 0}
  | _ => p

structure Bill where
  q : Int
  heat : Int
  out : Int
  supply : Int
  deriving DecidableEq, Repr

def meter (p : Plant) : Event → Bill
  | .switch _ => ⟨0,0,0,0⟩
  | .zero k => ⟨k,k,0,0⟩
  | .fill a => ⟨-a,0,0,a⟩
  | .flow x _ f l r => ⟨f*(x-p.x), r*(x-p.x)*(x-p.x), l*(x-p.x), 0⟩
  | .regen => ⟨-(p.v*p.v),0,0,0⟩
  | .dump => ⟨0,p.v*p.v,0,0⟩
  | .deliver => ⟨0,0,p.v*p.v,0⟩

def Admissible (p : Plant) : Event → Prop
  | .switch _ => True
  | .zero k => p.v = 0 ∧ 0 ≤ k
  | .fill a => 0 ≤ a
  | .flow x v f l r =>
    0 ≤ x ∧ x-p.x = v+p.v ∧ v-p.v + (x+p.x) = f-l-r*(x-p.x) ∧
    0 ≤ l*(x-p.x) ∧ 0 ≤ r
  | _ => True

theorem flow_work (x v y w f l r : Int)
    (dx : y-x = w+v) (dv : w-v + (y+x) = f-l-r*(y-x)) :
    y*y + w*w + r*(y-x)*(y-x) + l*(y-x) = x*x + v*v + f*(y-x) := by
  have work := congrArg (fun a : Int => a * (y-x)) dv
  have kin := congrArg (fun a : Int => (w-v) * a) dx
  grind

theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have t := Int.mul_nonneg (a := -x) (b := -x) (by omega) (by omega)
    rw [Int.neg_mul_neg] at t
    exact t

theorem meter_sound (p : Plant) (e : Event) (h : Admissible p e) :
    energy (move p e) + (meter p e).heat + (meter p e).out =
      energy p + (meter p e).q + (meter p e).supply ∧
    0 ≤ (meter p e).heat ∧ 0 ≤ (meter p e).out ∧ 0 ≤ (meter p e).supply ∧
    (0 ≤ p.x → 0 ≤ (move p e).x) := by
  have k := square_nonneg p.v
  cases e with
  | flow x v f l r =>
    obtain ⟨hx,dx,dv,load,drag⟩ := h
    have diss := Int.mul_nonneg drag (square_nonneg (x-p.x))
    rw [← Int.mul_assoc] at diss
    exact ⟨by simpa only [energy, move, meter, Int.add_zero] using
      flow_work p.x p.v x v f l r dx dv, diss, load, Int.le_refl 0, fun _ => hx⟩
  | _ => simp [Admissible, move, meter, energy] at * <;> first | omega | grind

structure State where
  plant : Plant
  bank : Int
  deriving DecidableEq, Repr

def stored (s : State) := energy s.plant + s.bank

/-- mu models unmetered ledger edits. The honest implementation uses none. -/
abbrev Edit := Plant → Event → Int
def honest : Edit := fun _ _ => 0

def advance (c : Int) (mu : Edit) (s : State) (e : Event) : State :=
  ⟨move s.plant e, post c (s.bank + mu s.plant e) (meter s.plant e).q⟩

def spill (c : Int) (mu : Edit) (s : State) (e : Event) : Int :=
  max 0 (s.bank + mu s.plant e - (meter s.plant e).q - c)

theorem tank_split (c b q : Int) :
    post c b q + max 0 (b - q - c) = b - q := by
  simp only [post]
  omega

structure Totals where
  last : State
  heat : Int
  out : Int
  supply : Int
  edits : Int
  deriving DecidableEq, Repr

def run (c : Int) (mu : Edit) (s : State) : List Event → Totals
  | [] => ⟨s,0,0,0,0⟩
  | e :: es =>
    let a := run c mu (advance c mu s e) es
    let m := meter s.plant e
    ⟨a.last, m.heat + spill c mu s e + a.heat, m.out + a.out,
      m.supply + a.supply, mu s.plant e + a.edits⟩

def InRange (c : Int) (s : State) : Prop :=
  0 ≤ s.plant.x ∧ 0 ≤ s.bank ∧ s.bank ≤ c

def Valid (c : Int) (mu : Edit) (s : State) : List Event → Prop
  | [] => InRange c s
  | e :: es => InRange c s ∧ Admissible s.plant e ∧ Valid c mu (advance c mu s e) es

theorem defect_identity (c : Int) (mu : Edit) (s : State) (es : List Event)
    (ok : Valid c mu s es) :
    let a := run c mu s es
    stored a.last + a.heat + a.out = stored s + a.supply + a.edits ∧
    0 ≤ a.heat ∧ 0 ≤ a.out ∧ 0 ≤ a.supply ∧ InRange c a.last := by
  induction es generalizing s with
  | nil => exact ⟨by simp [run], Int.le_refl 0, Int.le_refl 0, Int.le_refl 0, ok⟩
  | cons e es ih =>
    obtain ⟨_,adm,tail⟩ := ok
    have loc := meter_sound _ _ adm
    have tank := tank_split c (s.bank + mu s.plant e) (meter s.plant e).q
    obtain ⟨eq,dh,dx,ds,last⟩ := ih _ tail
    have step : stored (advance c mu s e) + (meter s.plant e).heat +
        spill c mu s e + (meter s.plant e).out =
        stored s + (meter s.plant e).supply + mu s.plant e := by
      simp only [stored, advance, spill]
      omega
    have waste : 0 ≤ spill c mu s e := by simp only [spill]; omega
    simp only [run]
    exact ⟨by omega,by omega,by omega,by omega,last⟩

theorem edits_zero (c : Int) (s : State) (es : List Event) :
    (run c honest s es).edits = 0 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp only [run, ih, honest, Int.add_zero]

structure Trace where
  cap : Int
  initial : State
  events : List Event

def Trace.result (t : Trace) := run t.cap honest t.initial t.events
def Trace.final (t : Trace) := t.result.last
def dissipated (t : Trace) := t.result.heat
def exported (t : Trace) := t.result.out
def supplied (t : Trace) := t.result.supply
def LegalHybridTrace (t : Trace) := Valid t.cap honest t.initial t.events

theorem no_free_work {tr : Trace} (h : LegalHybridTrace tr) :
    stored tr.final + dissipated tr + exported tr ≤ stored tr.initial + supplied tr := by
  have law := (defect_identity _ _ _ _ h).1
  rw [edits_zero] at law
  unfold Trace.final dissipated exported supplied Trace.result
  omega

theorem closed_plant {tr : Trace} (h : LegalHybridTrace tr)
    (closed : tr.final.plant = tr.initial.plant) :
    tr.final.bank + dissipated tr + exported tr = tr.initial.bank + supplied tr := by
  have law := (defect_identity _ _ _ _ h).1
  rw [edits_zero] at law
  change stored tr.final + dissipated tr + exported tr =
    stored tr.initial + supplied tr + 0 at law
  unfold stored at law
  rw [closed] at law
  omega

def debits (p : Plant) : List Event → List Int
  | [] => []
  | e :: es => (meter p e).q :: debits (move p e) es

def Physical (p : Plant) : List Event → Prop
  | [] => True
  | e :: es => Admissible p e ∧ Physical (move p e) es

/-- Connect the reserve theorem to the actual event interpreter. -/
theorem valid_iff (c : Int) (s : State) (es : List Event) (hx : 0 ≤ s.plant.x)
    (hp : Physical s.plant es) :
    Valid c honest s es ↔ Pays c s.bank (debits s.plant es) := by
  induction es generalizing s with
  | nil => simp [Valid, InRange, Pays, debits, hx]
  | cons e es ih =>
    obtain ⟨adm,tail⟩ := hp
    have hn := (meter_sound _ _ adm).2.2.2.2 hx
    have eq := ih (advance c honest s e) hn tail
    rw [Valid, debits, Pays, eq]
    simp only [InRange, hx, adm, advance, honest, Int.add_zero, true_and]

/-- A potential on an overapproximation suffices. Each post-latch fallback
    trace to be covered needs a walk with its actual sequence of net debits. -/
theorem guarded_no_free_work {V : Type} {E : V → Int → V → Prop}
    {R : V → Int} {c : Int} (cert : Certificate E c R)
    (s : State) (e : Event) (es : List Event) (y z : V)
    (init : InRange c s) (phys : Physical s.plant (e :: es))
    (cover : Walk E y (debits (move s.plant e) es) z)
    (guard : (meter s.plant e).q + R y ≤ s.bank) :
    let t : Trace := ⟨c,s,e :: es⟩
    LegalHybridTrace t ∧ stored t.final + dissipated t + exported t ≤
      stored t.initial + supplied t := by
  have cap := cert.1 y
  have legal : LegalHybridTrace ⟨c,s,e :: es⟩ := by
    apply (valid_iff c s _ init.1 phys).mpr
    rw [debits, Pays]
    refine ⟨init.2, ?_⟩
    exact table_pays E cert (by simp only [post]; omega)
      (by simp only [post]; omega) _ _ cover
  exact ⟨legal, no_free_work legal⟩

/-- One realizable maximizing walk suffices for necessity. Even a conservative
    graph may be tight at this particular successor. -/
theorem physical_latch_iff {V : Type} {E : V → Int → V → Prop}
    {R : V → Int} {c : Int} (cert : Certificate E c R)
    (s : State) (e : Event) (y : V) (allowed : List Event → Prop)
    (init : InRange c s)
    (cover : ∀ es, allowed es → Physical s.plant (e :: es) ∧
      ∃ z, Walk E y (debits (move s.plant e) es) z)
    (sharp : ∃ es, allowed es ∧ (debits (move s.plant e) es).sum = R y) :
    (∀ es, allowed es → LegalHybridTrace ⟨c,s,e :: es⟩) ↔
      (meter s.plant e).q + R y ≤ s.bank := by
  constructor
  · intro ok
    obtain ⟨es,a,eq⟩ := sharp
    have paid := (valid_iff c s _ init.1 (cover es a).1).mp (ok es a)
    have needBound := ((pays_iff _ _ _).mp paid).2.1
    have whole := (need_iff _ _).mp needBound (debits s.plant (e :: es)) [] (by simp)
    rw [debits, List.sum_cons, eq] at whole
    exact whole
  · intro guard es a
    obtain ⟨phys,z,w⟩ := cover es a
    exact (guarded_no_free_work cert s e es y z init phys w guard).1

theorem join_runs (c : Int) (mu : Edit) (s : State) (a b : List Event)
    (ha : Valid c mu s a) (hb : Valid c mu (run c mu s a).last b) :
    Valid c mu s (a ++ b) ∧
    (let u := run c mu s a
     let v := run c mu u.last b
     run c mu s (a ++ b) =
       ⟨v.last, u.heat + v.heat, u.out + v.out, u.supply + v.supply, u.edits + v.edits⟩) := by
  induction a generalizing s with
  | nil => exact ⟨hb, by simp [run]⟩
  | cons e es ih =>
    obtain ⟨range,adm,tail⟩ := ha
    obtain ⟨ok,eq⟩ := ih _ tail hb
    constructor
    · exact ⟨range,adm,ok⟩
    · simp only [List.cons_append, run, eq, Int.add_assoc]


/- A complete countermodel. The cut occurs at x=v=1, before impact.
   The calibration fee is spent at exactly zero speed. -/
def home : State := ⟨⟨0,0,false⟩,2⟩
def lap : List Event :=
  [.switch true, .flow 1 1 2 0 0, .switch false, .regen, .zero 1,
   .flow 0 (-1) 0 0 0, .deliver]

def refund : Edit
  | p, .switch false => if p.live then 2 else 0
  | _, _ => 0

theorem honest_lap :
    Valid 3 honest home lap ∧
    run 3 honest home lap = ⟨⟨home.plant,0⟩,1,1,0,0⟩ := by
  constructor
  · simp only [lap, Valid, InRange, Admissible]
    decide
  · rfl

def laps : Nat → List Event
  | 0 => []
  | n+1 => lap ++ laps n

theorem refund_pump (n : Nat) :
    Valid 3 refund home (laps n) ∧
    run 3 refund home (laps n) = ⟨home,n,n,0,2*(n : Int)⟩ := by
  induction n with
  | zero =>
    constructor
    · simp only [laps, Valid, InRange]; decide
    · rfl
  | succ n ih =>
    have one : Valid 3 refund home lap := by
      simp only [lap, Valid, InRange, Admissible]
      decide
    have first : run 3 refund home lap = ⟨home,1,1,0,2⟩ := rfl
    obtain ⟨ok,eq⟩ := join_runs 3 refund home lap (laps n) one ih.1
    refine ⟨ok, ?_⟩
    simp only [first, ih.2] at eq
    rw [laps, eq]
    congr 1 <;> omega

/-- A state potential evaluated on the entire returned state cannot hide the pump. -/
theorem no_refund_storage (F : State → Int) :
    let a := run 3 refund home lap
    F a.last + a.out > F home + a.supply := by
  have first : run 3 refund home lap = ⟨home,1,1,0,2⟩ := rfl
  simp only [first]
  omega

theorem spill_trap :
    need [-3, 3] = 0 ∧ peak [-3, 3] = 3 ∧
    ¬ Pays 2 0 [-3, 3] ∧ Pays 3 0 [-3, 3] := by
  simp only [Pays, need, peak, post]
  decide

#print axioms need_nonneg
#print axioms need_le_peak
#print axioms need_iff
#print axioms peak_iff
#print axioms pays_iff
#print axioms potential_bound
#print axioms positive_cycle_obstruction
#print axioms table_pays
#print axioms robust_iff
#print axioms latch_iff
#print axioms integer_top
#print axioms exact_reserve
#print axioms capacity_iff
#print axioms flow_work
#print axioms square_nonneg
#print axioms meter_sound
#print axioms tank_split
#print axioms defect_identity
#print axioms edits_zero
#print axioms no_free_work
#print axioms closed_plant
#print axioms valid_iff
#print axioms guarded_no_free_work
#print axioms physical_latch_iff
#print axioms join_runs
#print axioms honest_lap
#print axioms refund_pump
#print axioms no_refund_storage
#print axioms spill_trap
end M14
