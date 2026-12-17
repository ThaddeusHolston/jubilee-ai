import Init

/- Finite laws with integer masses. Observation draws have a common
   denominator d. A stopped branch is padded by d, never by a paid draw. -/
namespace M48

def total {X : Type} (xs : List X) (f : X → Nat) : Nat :=
  (xs.map f).sum

theorem total_mono {X : Type} (xs : List X) (f g : X → Nat)
    (h : ∀ x, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add (h x) ih

theorem total_constant {X : Type} (xs : List X) (k : Nat) :
    total xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem total_perm {xs ys : List Nat} (hp : xs.Perm ys) (f : Nat → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap a b l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ l r => exact l.trans r

abbrev Trace := List (Nat × Nat)
abbrev Sensor := Trace → Nat → List Nat
abbrev Policy := Nat → Trace → Option Nat

-- A history lists the latest (action,response) first. Overspend is refused.
def run (price : Nat → Nat) (d : Nat) (law : Sensor) (pick : Policy)
    (test : Nat → Trace → Nat) : Nat → Nat → Trace → Nat
  | 0, b, h => test b h
  | n+1, b, h =>
    match pick b h with
    | none => d^(n+1) * test b h
    | some a =>
      if price a ≤ b then
        total (law h a) (fun y =>
          run price d law pick test n (b - price a) ((a,y)::h))
      else d^(n+1) * test b h

theorem common_mass (price : Nat → Nat) (d : Nat) (law : Sensor)
    (size : ∀ h a, (law h a).length = d) (pick : Policy) (n b : Nat) (h : Trace) :
    run price d law pick (fun _ _ => 1) n b h = d^n := by
  induction n generalizing b h with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    cases pick b h with
    | none => simp
    | some a =>
      simp only
      split
      · simp only [ih, total_constant, size, Nat.pow_succ, Nat.mul_comm]
      · simp

theorem stopped_equivalence (price : Nat → Nat) (d : Nat) (p q : Sensor)
    (same : ∀ h a, (p h a).Perm (q h a)) (pick : Policy)
    (test : Nat → Trace → Nat) (n b : Nat) (h : Trace) :
    run price d p pick test n b h = run price d q pick test n b h := by
  induction n generalizing b h with
  | zero => rfl
  | succ n ih =>
    rw [run, run]
    cases pick b h with
    | none => rfl
    | some a =>
      simp only
      split
      · simp only [ih, total]
        exact total_perm (same h a) _
      · rfl

-- One seed can correlate all policy coins with all readout coins.
-- The component can index both the world and a cost/error coordinate.
def risk (price : Nat → Nat) (d n cap : Nat) (seeds : List Nat)
    (law : Nat → Sensor) (pick : Nat → Policy)
    (readout : Nat → Nat → Trace → Nat) (loss : Nat → Nat → Trace → Nat → Nat)
    (i : Nat) : Nat :=
  total seeds (fun s => run price d (law i) (pick s)
    (fun b h => loss i b h (readout s b h)) n cap [])

theorem risk_vector (price : Nat → Nat) (d n cap : Nat) (seeds : List Nat)
    (p q : Nat → Sensor) (same : ∀ i h a, (p i h a).Perm (q i h a))
    (pick : Nat → Policy) (readout : Nat → Nat → Trace → Nat)
    (loss : Nat → Nat → Trace → Nat → Nat) :
    risk price d n cap seeds p pick readout loss =
      risk price d n cap seeds q pick readout loss := by
  funext i
  unfold risk
  have step := stopped_equivalence price d (p i) (q i) (same i)
  simp only [step]

/- Experiment m c a x y assigns mass to context c, sensor answer x
   and binary target y if a is queried. Use a common context/target
   marginal across actions for a causal interpretation. Both actions
   cost one. The decoder sees context, action and answer only. -/
abbrev Experiment := Nat → Bool → Nat → Bool → Nat
abbrev Decoder := Nat → Bool → Nat → Bool

def score (cs xs : List Nat) (m : Experiment) (choose : Nat → Bool)
    (guess : Decoder) : Nat :=
  total cs (fun c => total xs (fun x =>
    m c (choose c) x (!(guess c (choose c) x))))

def bayes (xs : List Nat) (m : Experiment) (c : Nat) (a : Bool) : Nat :=
  total xs (fun x => min (m c a x false) (m c a x true))

def decode (m : Experiment) : Decoder :=
  fun c a x => decide (m c a x false ≤ m c a x true)

theorem readout_lower (cs xs : List Nat) (m : Experiment)
    (choose : Nat → Bool) (guess : Decoder) :
    total cs (fun c => bayes xs m c (choose c)) ≤ score cs xs m choose guess := by
  apply total_mono
  intro c
  apply total_mono
  intro x
  cases guess c (choose c) x
  · exact Nat.min_le_right _ _
  · exact Nat.min_le_left _ _

theorem readout_attains (cs xs : List Nat) (m : Experiment)
    (choose : Nat → Bool) :
    score cs xs m choose (decode m) = total cs (fun c => bayes xs m c (choose c)) := by
  have eq (c : Nat) (a : Bool) (x : Nat) :
      m c a x (!(decode m c a x)) = min (m c a x false) (m c a x true) := by
    by_cases h : m c a x false ≤ m c a x true
    · simp [decode, h, Nat.min_eq_left h]
    · simp [decode, h, Nat.min_eq_right (Nat.le_of_not_ge h)]
  simp only [score, bayes, eq]

abbrev Costs := Nat → Bool → Nat

def opt (cs : List Nat) (r : Costs) : Nat :=
  total cs (fun c => min (r c false) (r c true))

def useView (r : Costs) (c : Nat) : Bool := decide (r c true ≤ r c false)

def constantCost (cs : List Nat) (r : Costs) (a : Bool) : Nat :=
  total cs (fun c => r c a)

def fixedOpt (cs : List Nat) (r : Costs) : Nat :=
  min (constantCost cs r false) (constantCost cs r true)

def regret (cs : List Nat) (r : Costs) (a : Bool) : Nat :=
  total cs (fun c => r c a - r c (!a))

theorem adaptive_attains (cs xs : List Nat) (m : Experiment) :
    score cs xs m (useView (bayes xs m)) (decode m) = opt cs (bayes xs m) := by
  rw [readout_attains]
  have eq (r : Costs) (c : Nat) : r c (useView r c) = min (r c false) (r c true) := by
    by_cases h : r c true ≤ r c false
    · simp [useView, h, Nat.min_eq_right h]
    · simp [useView, h, Nat.min_eq_left (Nat.le_of_not_ge h)]
  simp only [opt, eq]

theorem fixed_attains (cs xs : List Nat) (m : Experiment) :
    ∃ a, score cs xs m (fun _ => a) (decode m) = fixedOpt cs (bayes xs m) := by
  let r := bayes xs m
  by_cases h : constantCost cs r false ≤ constantCost cs r true
  · refine ⟨false, ?_⟩
    rw [readout_attains, fixedOpt, Nat.min_eq_left h]
    rfl
  · refine ⟨true, ?_⟩
    rw [readout_attains, fixedOpt, Nat.min_eq_right (Nat.le_of_not_ge h)]
    rfl

theorem adaptive_lower (cs xs seeds : List Nat) (m : Experiment)
    (choose : Nat → Nat → Bool) (guess : Nat → Decoder) :
    seeds.length * opt cs (bayes xs m) ≤
      total seeds (fun s => score cs xs m (choose s) (guess s)) := by
  rw [← total_constant]
  apply total_mono
  intro s
  apply Nat.le_trans _ (readout_lower cs xs m (choose s) (guess s))
  apply total_mono
  intro c
  cases choose s c
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_right _ _

theorem fixed_lower (cs xs seeds : List Nat) (m : Experiment)
    (choose : Nat → Bool) (guess : Nat → Decoder) :
    seeds.length * fixedOpt cs (bayes xs m) ≤
      total seeds (fun s => score cs xs m (fun _ => choose s) (guess s)) := by
  rw [← total_constant]
  apply total_mono
  intro s
  apply Nat.le_trans _ (readout_lower cs xs m (fun _ => choose s) (guess s))
  cases choose s
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_right _ _

theorem exact_premium (cs : List Nat) (r : Costs) :
    fixedOpt cs r = opt cs r + min (regret cs r false) (regret cs r true) := by
  have decomp (a : Bool) : constantCost cs r a = opt cs r + regret cs r a := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [constantCost, opt, regret, total, List.map_cons, List.sum_cons] at *
      cases a <;> simp only [Bool.not_true, Bool.not_false] at ih ⊢ <;> omega
  rw [fixedOpt, decomp, decomp]
  omega

theorem strict_iff_crossing (cs : List Nat) (r : Costs) :
    opt cs r < fixedOpt cs r ↔
      (∃ c ∈ cs, r c true < r c false) ∧ (∃ c ∈ cs, r c false < r c true) := by
  have pos (a : Bool) : 0 < regret cs r a ↔ ∃ c ∈ cs, r c (!a) < r c a := by
    induction cs with
    | nil => simp [regret, total]
    | cons c cs ih =>
      simp only [regret, total, List.map_cons, List.sum_cons] at ih ⊢
      have step (p q z : Nat) : 0 < p - q + z ↔ q < p ∨ 0 < z := by omega
      rw [step, ih]
      simp
  rw [exact_premium]
  have h0 := pos false
  have h1 := pos true
  simp only [Bool.not_true, Bool.not_false] at h0 h1
  rw [← h0, ← h1]
  omega

-- Two balanced contexts × two balanced labels × eight tickets.
-- The same two crossover rates are useful in both examples.
def channel (swap : Bool) : Experiment := fun c a x y =>
  let e := if a == (swap && c == 1) then 1 else 3
  if x == y.toNat then 8 - e else e

theorem separation :
    opt [0,1] (bayes [0,1] (channel true)) = 4 ∧
    fixedOpt [0,1] (bayes [0,1] (channel true)) = 8 ∧
    opt [0,1] (bayes [0,1] (channel false)) = 4 ∧
    fixedOpt [0,1] (bayes [0,1] (channel false)) = 4 := by decide

/- A nonempty finite menu with a default (e.g. stop), arbitrary extra
   actions and integer costs. A column may already include sensing price.
   These statements also apply to multiclass losses and empirical tables. -/

def best (f : Nat → Nat) (base : Nat) : List Nat → Nat
  | [] => base
  | a :: rest =>
    let b := best f base rest
    if f a ≤ f b then a else b

theorem best_spec (f : Nat → Nat) (base : Nat) (menu : List Nat) :
    best f base menu ∈ base :: menu ∧
    ∀ i ∈ base :: menu, f (best f base menu) ≤ f i := by
  induction menu with
  | nil => simp [best]
  | cons a rest ih =>
    let b := best f base rest
    have hb : b ∈ base :: rest := ih.1
    have le : ∀ i ∈ base :: rest, f b ≤ f i := ih.2
    change (if f a ≤ f b then a else b) ∈ base :: a :: rest ∧
      ∀ i ∈ base :: a :: rest, f (if f a ≤ f b then a else b) ≤ f i
    split
    · rename_i h
      refine ⟨by simp, ?_⟩
      intro i hi
      by_cases eq : i = a
      · subst i; exact Nat.le_refl _
      · exact Nat.le_trans h (le i (by simp only [List.mem_cons] at hi ⊢; simp [eq] at hi; exact hi))
    · rename_i h
      constructor
      · simp only [List.mem_cons] at hb ⊢
        rcases hb with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr h')
      intro i hi
      by_cases eq : i = a
      · subst i; exact Nat.le_of_not_ge h
      · exact le i (by simp only [List.mem_cons] at hi ⊢; simp [eq] at hi; exact hi)

abbrev Table := Nat → Nat → Nat

def rowMin (r : Table) (stop : Nat) (menu : List Nat) (c : Nat) : Nat :=
  r c (best (r c) stop menu)

def column (cs : List Nat) (r : Table) (a : Nat) : Nat :=
  total cs (fun c => r c a)

def gap (cs : List Nat) (r : Table) (stop : Nat) (menu : List Nat) (a : Nat) : Nat :=
  total cs (fun c => r c a - rowMin r stop menu c)

theorem menu_decomposition (cs : List Nat) (r : Table) (stop : Nat)
    (menu : List Nat) (a : Nat) (ha : a ∈ stop :: menu) :
    column cs r a = total cs (rowMin r stop menu) + gap cs r stop menu a := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h : rowMin r stop menu c ≤ r c a := (best_spec (r c) stop menu).2 a ha
    simp only [column, total, gap, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem menu_premium (cs : List Nat) (r : Table) (stop : Nat) (menu : List Nat) :
    column cs r (best (column cs r) stop menu) =
      total cs (rowMin r stop menu) +
        gap cs r stop menu (best (gap cs r stop menu) stop menu) := by
  let f := column cs r
  let g := gap cs r stop menu
  let a := best f stop menu
  let b := best g stop menu
  have ha : a ∈ stop :: menu := (best_spec f stop menu).1
  have hb : b ∈ stop :: menu := (best_spec g stop menu).1
  have x : f a ≤ f b := (best_spec f stop menu).2 b hb
  have y : g b ≤ g a := (best_spec g stop menu).2 a ha
  have p : f a = total cs (rowMin r stop menu) + g a :=
    menu_decomposition cs r stop menu a ha
  have q : f b = total cs (rowMin r stop menu) + g b :=
    menu_decomposition cs r stop menu b hb
  change f a = total cs (rowMin r stop menu) + g b
  omega

theorem no_common_winner (cs : List Nat) (r : Table) (stop : Nat) (menu : List Nat) :
    total cs (rowMin r stop menu) < column cs r (best (column cs r) stop menu) ↔
      ∀ a ∈ stop :: menu, ∃ c ∈ cs, rowMin r stop menu c < r c a := by
  have pos (a : Nat) : 0 < gap cs r stop menu a ↔
      ∃ c ∈ cs, rowMin r stop menu c < r c a := by
    induction cs with
    | nil => simp [gap, total]
    | cons c cs ih =>
      simp only [gap, total, List.map_cons, List.sum_cons] at ih ⊢
      have step (p q z : Nat) : 0 < p - q + z ↔ q < p ∨ 0 < z := by omega
      rw [step, ih]
      simp
  rw [menu_premium]
  have h := best_spec (gap cs r stop menu) stop menu
  constructor
  · intro strict a ha
    apply (pos a).mp
    have bound := h.2 a ha
    omega
  · intro all
    have hb := (pos _).mpr (all _ h.1)
    omega

-- Stop and a priced view are represented by (loss, extra units).
-- This comparison needs no subtraction or real arithmetic.
theorem buy_iff (before after units num den : Nat) :
    den * after + num * units < den * before ↔
      num * units < den * (before - after) := by
  rw [Nat.mul_sub]
  omega

end M48

#print axioms M48.best_spec
#print axioms M48.menu_decomposition
#print axioms M48.menu_premium
#print axioms M48.no_common_winner
#print axioms M48.buy_iff

#print axioms M48.total_mono
#print axioms M48.total_constant
#print axioms M48.total_perm
#print axioms M48.common_mass
#print axioms M48.stopped_equivalence
#print axioms M48.risk_vector
#print axioms M48.readout_lower
#print axioms M48.readout_attains
#print axioms M48.adaptive_attains
#print axioms M48.fixed_attains
#print axioms M48.adaptive_lower
#print axioms M48.fixed_lower
#print axioms M48.exact_premium
#print axioms M48.strict_iff_crossing
#print axioms M48.separation
