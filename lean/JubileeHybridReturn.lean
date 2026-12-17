import Init

namespace M49

def absI (x : Int) := max x (-x)
def pos2 (q : Int) := q + min q 192
def gain (g : Int) : Prop := g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 6
def sense (q y : Int) : Prop := q - 2 ≤ y ∧ y ≤ q + 2
def safe (q : Int) : Prop := -640 ≤ q ∧ q ≤ 640

/-- The position chart transports distance, even for different contact modes. -/
theorem chart_bounds (p q : Int) :
    absI (p-q) ≤ absI (pos2 p - pos2 q) ∧
    absI (pos2 p - pos2 q) ≤ 2 * absI (p-q) := by
  unfold absI pos2
  omega

def low (y : Int) := max (-640) (y-2)
def high (y : Int) := min 640 (y+2)
def left (y : Int) := max (-164) (-((640 + low y) / 6))
def right (y : Int) := min 164 ((640 - high y) / 6)
def shield (y p : Int) := max (left y) (min (right y) p)

theorem guard_sound (q y p g : Int) (hs : safe q) (hy : sense q y) (hg : gain g) :
    absI (shield y p) ≤ 164 ∧ safe (q + g * shield y p) := by
  unfold shield left right high low absI safe sense at *
  rcases hg with rfl | rfl | rfl | rfl <;> omega

/-- A signed, integer-scaled enclosure of the entire segment. -/
def hull (b q z : Int) : Prop :=
  ∀ a c : Int, 0 ≤ a → 0 ≤ c →
    -(a+c)*b ≤ a*q+c*z ∧ a*q+c*z ≤ (a+c)*b

theorem hull_of_endpoints (b q z : Int) (h : absI q ≤ b) (k : absI z ≤ b) :
    hull b q z := by
  unfold absI at h k
  intro a c ha hc
  have l := Int.mul_le_mul_of_nonneg_left (show -b ≤ q by omega) ha
  have r := Int.mul_le_mul_of_nonneg_left (show -b ≤ z by omega) hc
  have u := Int.mul_le_mul_of_nonneg_left (show q ≤ b by omega) ha
  have v := Int.mul_le_mul_of_nonneg_left (show z ≤ b by omega) hc
  simp only [Int.neg_mul, Int.mul_neg, Int.add_mul] at *
  omega

def brake (y : Int) : Int :=
  if y ≥ 4 then -(max 1 ((y-1)/4))
  else if y ≤ -4 then max 1 ((-y-1)/4)
  else 0

theorem brake_admitted (q y : Int) (hs : safe q) (hy : sense q y) :
    shield y (brake y) = brake y := by
  unfold shield left right high low safe sense brake at *
  split <;> try split
  all_goals omega

/-- A common comparison inequality, plus the essential final lattice step. -/
theorem brake_decay (q y g : Int) (hy : sense q y) (hg : gain g) :
    2 * absI (q + g * brake y) ≤ absI q + 6 ∧
    (absI q ≤ 6 → absI (q + g * brake y) ≤ 5) ∧
    (absI q ≤ 8 → absI (q + g * brake y) ≤ 6) := by
  unfold absI brake sense at *
  split <;> try split
  all_goals rcases hg with rfl | rfl | rfl | rfl <;> omega

structure Trace where
  q : Nat → Int
  y : Nat → Int
  g : Nat → Int
  proposal : Nat → Int
  cut : Nat

def action (t : Trace) (k : Nat) : Int :=
  shield (t.y k) (if k < t.cut then t.proposal k else brake (t.y k))

structure Admissible (t : Trace) : Prop where
  start : t.q 0 = 0
  read : ∀ k, sense (t.q k) (t.y k)
  mode : ∀ k, gain (t.g k)
  step : ∀ k, t.q (k+1) = t.q k + t.g k * action t k
  dwell : 6 ≤ t.cut
  same : t.g 0 = t.g 1
  launch : t.proposal 0 = 32
  reverse : t.proposal 1 = -32
  drive : ∀ k, 2 ≤ k → k < 6 → t.y k ≤ 194 → 32 ≤ t.proposal k

def AlwaysSafe (t : Trace) : Prop :=
  ∀ k, safe (t.q k) ∧ absI (action t k) ≤ 164 ∧ hull 640 (t.q k) (t.q (k+1))

def Within (t : Trace) (b : Int) : Prop :=
  ∀ n, t.cut + 10 ≤ n → absI (t.q n) ≤ b ∧ hull b (t.q n) (t.q (n+1))

def Progress (t : Trace) : Prop := ∃ n, 2 ≤ n ∧ n ≤ 6 ∧ 193 ≤ t.q n

theorem containment {t : Trace} (h : Admissible t) : AlwaysSafe t := by
  have one (k : Nat) (s : safe (t.q k)) :
      absI (action t k) ≤ 164 ∧ safe (t.q (k+1)) := by
    rw [h.step k]
    exact guard_sound _ _ _ _ s (h.read k) (h.mode k)
  have all (k : Nat) : safe (t.q k) := by
    induction k with
    | zero => rw [h.start]; unfold safe; decide
    | succ k ih => exact (one k ih).2
  intro k
  refine ⟨all k, (one k (all k)).1, hull_of_endpoints _ _ _ ?_ ?_⟩
  · have a := all k
    unfold safe absI at *
    omega
  · have a := all (k+1)
    unfold safe absI at *
    omega

theorem calibration {t : Trace} (h : Admissible t) :
    t.q 1 = t.g 0 * 32 ∧ t.q 2 = 0 := by
  have h0 := h.read 0
  have h1 := h.read 1
  have hcut := h.dwell
  have m := h.mode 0
  have a0 : action t 0 = 32 := by
    rw [action, ite_eq_left (show 0 < t.cut by omega), h.launch]
    rw [h.start] at h0
    unfold shield left right low high sense at *
    omega
  have q1 : t.q 1 = t.g 0 * 32 := by
    rw [h.step 0, h.start, a0, Int.zero_add]
  have a1 : action t 1 = -32 := by
    rw [action, ite_eq_left (show 1 < t.cut by omega), h.reverse]
    unfold shield left right low high sense gain at *
    omega
  refine ⟨q1, ?_⟩
  rw [h.step 1, a1, q1, ← h.same]
  omega

theorem contact_progress {t : Trace} (h : Admissible t) : Progress t := by
  apply Classical.byContradiction
  intro missed
  have go (k : Nat) (l : 2 ≤ k) (r : k < 6) : t.q k + 64 ≤ t.q (k+1) := by
    have small : t.q k < 193 := by
      apply Classical.byContradiction
      intro bad
      exact missed ⟨k,l,by omega,by omega⟩
    have sensor := h.read k
    unfold sense at sensor
    have p := h.drive k l r (by omega)
    have cut := h.dwell
    have a : 32 ≤ action t k := by
      rw [action, ite_eq_left (show k < t.cut by omega)]
      unfold shield right high
      omega
    rw [h.step k]
    have m := h.mode k
    rcases m with m | m | m | m <;> rw [m] <;> omega
  have q2 := (calibration h).2
  have q3 : t.q 2 + 64 ≤ t.q 3 := go 2 (by decide) (by decide)
  have q4 : t.q 3 + 64 ≤ t.q 4 := go 3 (by decide) (by decide)
  have q5 : t.q 4 + 64 ≤ t.q 5 := go 4 (by decide) (by decide)
  have q6 : t.q 5 + 64 ≤ t.q 6 := go 5 (by decide) (by decide)
  exact missed ⟨6, by decide, by decide, by omega⟩

theorem decay_deadline (e : Nat → Int) (first : e 0 ≤ 640)
    (step : ∀ i, 2 * e (i+1) ≤ e i + 6 ∧
      (e i ≤ 6 → e (i+1) ≤ 5) ∧ (e i ≤ 8 → e (i+1) ≤ 6)) :
    ∀ i, 10 ≤ i → e i ≤ 5 := by
  have bound : e 8 ≤ 8 := by
    have s0 : 2 * e 1 ≤ e 0 + 6 := (step 0).1
    have s1 : 2 * e 2 ≤ e 1 + 6 := (step 1).1
    have s2 : 2 * e 3 ≤ e 2 + 6 := (step 2).1
    have s3 : 2 * e 4 ≤ e 3 + 6 := (step 3).1
    have s4 : 2 * e 5 ≤ e 4 + 6 := (step 4).1
    have s5 : 2 * e 6 ≤ e 5 + 6 := (step 5).1
    have s6 : 2 * e 7 ≤ e 6 + 6 := (step 6).1
    have s7 : 2 * e 8 ≤ e 7 + 6 := (step 7).1
    omega
  have ninth : e 9 ≤ 6 := (step 8).2.2 bound
  intro i hi
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases k : i = 9
    · subst i
      exact (step 9).2.1 ninth
    · have a := ih (by omega)
      exact (step i).2.1 (by omega)

theorem terminal {t : Trace} (h : Admissible t) : Within t 5 := by
  have safeAll := containment h
  let e (i : Nat) := absI (t.q (t.cut+i))
  have step (i : Nat) : 2 * e (i+1) ≤ e i + 6 ∧
      (e i ≤ 6 → e (i+1) ≤ 5) ∧ (e i ≤ 8 → e (i+1) ≤ 6) := by
    unfold e
    rw [← Nat.add_assoc, h.step, action, ite_eq_right (by omega),
      brake_admitted _ _ (safeAll (t.cut+i)).1 (h.read _)]
    exact brake_decay _ _ _ (h.read _) (h.mode _)
  have first : e 0 ≤ 640 := by
    have x := (safeAll t.cut).1
    unfold safe at x
    simp only [e, Nat.add_zero, absI]
    omega
  have rest := decay_deadline e first step
  have atTime (n : Nat) (hn : t.cut + 10 ≤ n) : absI (t.q n) ≤ 5 := by
    have b := rest (n-t.cut) (by omega)
    unfold e at b
    rwa [Nat.add_sub_of_le (show t.cut ≤ n by omega)] at b
  intro n hn
  exact ⟨atTime n hn, hull_of_endpoints _ _ _ (atTime n hn) (atTime _ (by omega))⟩

theorem hybrid_return {t : Trace} (h : Admissible t) :
    AlwaysSafe t ∧ Within t 5 ∧ Progress t :=
  ⟨containment h, terminal h, contact_progress h⟩

/-- A genuine trajectory. It grazes, compresses, changes gain while
    compressed, then cuts at sample 6 and returns to rest. -/
def demoQ : Nat → Int
  | 0 => 0
  | 1 => 192
  | 2 => 0
  | 3 => 204
  | 4 => 204
  | 5 => 204
  | 6 => 204
  | 7 => 4
  | _ => 0

def demo : Trace where
  q := demoQ
  y := demoQ
  g := fun k => if k < 3 then 6 else if k < 6 then 2 else 4
  proposal := fun k => if k = 0 then 32 else if k = 1 then -32 else if k = 2 then 34 else 0
  cut := 6

theorem realized_contact : Admissible demo ∧ demo.q 1 = 192 ∧
    demo.q 3 = 204 ∧ demo.g 2 ≠ demo.g 3 ∧ demo.q demo.cut = 204 ∧ demo.q 8 = 0 := by
  refine ⟨?_, rfl, rfl, by decide, rfl, rfl⟩
  refine ⟨rfl, ?_, ?_, ?_, by decide, rfl, rfl, rfl, ?_⟩
  · intro k
    unfold sense
    change demoQ k - 2 ≤ demoQ k ∧ demoQ k ≤ demoQ k + 2
    omega
  · intro k
    simp only [demo, gain]
    split <;> try split
    all_goals omega
  · intro k
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | decide | skip
    have late : ¬ k + 8 < 6 := by omega
    have late' : ¬ k + 8 < 3 := by omega
    simp [action, demo, demoQ, late, late', shield, left, right, high, low, brake]
    decide
  · intro k hk lt
    have casesK : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases casesK with rfl | rfl | rfl | rfl <;> decide

/-- Post-cut game with a common initial memory. No hidden input is passed
    to the policy. A common random tape can be included in S. -/
abbrev Controller (S : Type) := Nat → S → Int → Int × S

def world {S : Type} (policy : Controller S) (init : S) (x : Int)
    (m err : Nat → Int) : Nat → Int × S
  | 0 => (x, init)
  | n+1 =>
    let z := world policy init x m err n
    let a := policy n z.2 (z.1 + err n)
    (z.1 + m n * a.1, a.2)

def settles {S : Type} (tr : Nat → Int × S) (r : Int) : Prop :=
  ∃ N : Nat, ∀ n, N ≤ n → absI (tr n).1 ≤ r

theorem indistinguishable {S : Type} (policy : Controller S) (init : S) (n : Nat) :
    let a := world policy init 199 (fun _ => 6) (fun _ => 2) n
    let b := world policy init 203 (fun _ => 6) (fun _ => -2) n
    a.2 = b.2 ∧ a.1 + 2 = b.1 - 2 ∧ ∃ j : Int, a.1 = 199 + 6*j := by
  induction n with
  | zero => exact ⟨rfl, rfl, 0, rfl⟩
  | succ n ih =>
    obtain ⟨mem, obs, j, hj⟩ := ih
    simp only [world, mem]
    rw [Int.sub_eq_add_neg] at obs
    let z := world policy init 203 (fun _ => 6) (fun _ => -2) n
    refine ⟨?_, ?_, j + (policy n z.2 (z.1 + -2)).1, ?_⟩
    all_goals rw [obs] <;> first | rfl | (unfold z; omega) | omega

/-- Even allowing unbounded commands and separate settling times does not help. -/
theorem return_lower {S : Type} (policy : Controller S) (init : S) (r : Int)
    (a : settles (world policy init 199 (fun _ => 6) (fun _ => 2)) r)
    (b : settles (world policy init 203 (fun _ => 6) (fun _ => -2)) r) : 5 ≤ r := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨k, hk⟩ := b
  have u := hi (max i k) (by omega)
  have v := hk (max i k) (by omega)
  obtain ⟨_, obs, j, hj⟩ := indistinguishable policy init (max i k)
  unfold absI at u v
  omega

def fallback : Controller Unit :=
  fun _ _ y => (shield y (brake y), ())

/-- Constructive bound for every safe start, with arbitrary switching at rest. -/
theorem recovery_upper (x : Int) (m b : Nat → Int) (hx : safe x)
    (hm : ∀ i, gain (m i)) (hb : ∀ i, absI (b i) ≤ 2) :
    let z := fun n => (world fallback () x m b n).1
    (∀ i, safe (z i) ∧ absI (fallback i () (z i + b i)).1 ≤ 164 ∧
      hull 640 (z i) (z (i+1))) ∧
    (∀ i, 10 ≤ i → absI (z i) ≤ 5 ∧ hull 5 (z i) (z (i+1))) := by
  intro z
  have read (i : Nat) : sense (z i) (z i + b i) := by
    have e := hb i
    unfold absI at e
    unfold sense
    omega
  have next (i : Nat) : z (i+1) =
      z i + m i * shield (z i+b i) (brake (z i+b i)) := rfl
  have inv (i : Nat) : safe (z i) := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [next]
      exact (guard_sound _ _ _ _ ih (read i) (hm i)).2
  have bounds (i : Nat) : absI (z i) ≤ 640 := by
    have h := inv i
    unfold safe at h
    unfold absI
    omega
  have win := decay_deadline (fun i => absI (z i)) (bounds 0) (by
    intro i
    rw [next, brake_admitted _ _ (inv i) (read i)]
    exact brake_decay _ _ _ (read i) (hm i))
  constructor
  · intro i
    exact ⟨inv i, (guard_sound _ _ (brake (z i+b i)) _ (inv i) (read i) (hm i)).1,
      hull_of_endpoints _ _ _ (bounds i) (bounds _)⟩
  · intro i hi
    exact ⟨win i hi, hull_of_endpoints _ _ _ (win i hi) (win _ (by omega))⟩

/-- A lower bound from compressed starts, matching the all-start upper bound.
    The two distinguished initial conditions must be in the start set. -/
theorem radius_iff (r : Int) (starts : Int → Prop) (a : starts 199) (b : starts 203) :
    (∃ (S : Type) (policy : Controller S) (init : S),
      ∀ (x : Int) (m e : Nat → Int), starts x → safe x →
        (∀ i, gain (m i)) → (∀ i, absI (e i) ≤ 2) →
        settles (world policy init x m e) r) ↔ 5 ≤ r := by
  constructor
  · rintro ⟨S, policy, init, h⟩
    apply return_lower policy init
    · exact h 199 _ _ a (by unfold safe; decide) (fun _ => Or.inr (Or.inr (Or.inr rfl)))
        (fun _ => by decide)
    · exact h 203 _ _ b (by unfold safe; decide) (fun _ => Or.inr (Or.inr (Or.inr rfl)))
        (fun _ => by decide)
  · intro hr
    refine ⟨Unit, fallback, (), ?_⟩
    intro x m e _ hx hm he
    have win := (recovery_upper x m e hx hm he).2
    exact ⟨10, fun i hi => Int.le_trans (win i hi).1 hr⟩

/-- Nine pulses are insufficient for this particular brake, starting in contact. -/
theorem brake_deadline_sharp :
    let z := world fallback () 518 (fun _ => 2) (fun _ => -2)
    (z 9).1 = 6 ∧ (z 10).1 = 4 := by
  decide

def risk (u : Int) :=
  max (absI (pos2 (2*u) - pos2 204)) (absI (pos2 (6*u) - pos2 204))

/-- Sharp minimax error in twice-position for any action shared by the
    two indistinguishable current readings. The witness survives the guard. -/
theorem frozen_minimax (y : Int) (hy : sense 0 y) :
    (∀ u, 156 ≤ risk u) ∧ risk (shield y 60) = 156 := by
  constructor
  · intro u
    unfold risk absI pos2
    omega
  · have eq : shield y 60 = 60 := by
      unfold shield left right low high sense at *
      omega
    rw [eq]
    decide

def infer (peak back : Int) := (peak-back+16)/32

theorem adaptive_shot (g peak back : Int) (hg : gain g)
    (hp : sense (g*32) peak) (hb : sense 0 back) :
    infer peak back = g ∧
    g * shield back (204 / infer peak back) = 204 := by
  have e : infer peak back = g := by
    unfold infer sense at *
    omega
  refine ⟨e, ?_⟩
  rw [e]
  unfold shield left right high low sense at *
  rcases hg with rfl | rfl | rfl | rfl <;> omega

theorem stopped_separates :
    (∀ g : Int, safe (0 + g * 0) ∧ hull 640 0 (0+g*0)) ∧
    ¬ (∃ n : Nat, 2 ≤ n ∧ n ≤ 6 ∧ (193 : Int) ≤ 0) := by
  constructor
  · intro g
    rw [Int.mul_zero, Int.add_zero]
    exact ⟨by unfold safe; decide, hull_of_endpoints _ _ _ (by decide) (by decide)⟩
  · omega

/-- Summed squared error for the paired shot, in the benchmark's scoring units. -/
def pairLoss (u : Int) :=
  let a := absI (pos2 (2*u) - pos2 204)
  let b := absI (pos2 (6*u) - pos2 204)
  a*a + b*b

theorem square_tangent (a d : Int) : 2*d*a - d*d ≤ a*a := by
  have h : 0 ≤ (a-d)*(a-d) := by
    by_cases k : d ≤ a
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a d] at h
  rw [Int.mul_assoc]
  omega

theorem paired_square_minimax (y : Int) (hy : sense 0 y) :
    (∀ u, 46800 ≤ pairLoss u) ∧ pairLoss (shield y 54) = 46800 := by
  constructor
  · intro u
    let a := absI (pos2 (2*u) - pos2 204)
    let b := absI (pos2 (6*u) - pos2 204)
    have line : 780 ≤ 3*a + 2*b := by
      unfold a b absI pos2
      omega
    have ha : 360*a - 32400 ≤ a*a := square_tangent a 180
    have hb : 240*b - 14400 ≤ b*b := square_tangent b 120
    change 46800 ≤ a*a + b*b
    omega
  · have eq : shield y 54 = 54 := by
      unfold shield left right low high sense at *
      omega
    rw [eq]
    decide

/-- With exact sensing, a one-tick gap can become five in one recovery
    pulse. A distance-to-home estimate differs from incremental contraction. -/
theorem expanding_pair :
    let f := fun q => q + 6 * shield q (brake q)
    absI (4 - 3) = 1 ∧ absI (f 4 - f 3) = 5 := by
  decide

/-- Integrated triangular speed at j/n, scaled by n^2. -/
def weight (n j : Int) :=
  if 2*j ≤ n then 2*j*j else n*n - 2*(n-j)*(n-j)

theorem pulse_enclosure (b q z n j : Int) (h : hull b q z)
    (start : 0 ≤ j) (finish : j ≤ n) :
    let s := (n*n - weight n j) * q + weight n j * z;
    -(n*n) * b ≤ s ∧ s ≤ (n*n) * b := by
  have half (i : Int) (hi : 0 ≤ i) (small : 2*i ≤ n) :
      0 ≤ 2*i*i ∧ 2*i*i ≤ n*n := by
    refine ⟨Int.mul_nonneg (by omega) hi, ?_⟩
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right small hi)
      (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
  have bounds : 0 ≤ weight n j ∧ weight n j ≤ n*n := by
    unfold weight
    split
    · exact half j start (by omega)
    · have t := half (n-j) (by omega) (by omega)
      omega
  have cert := h (n*n - weight n j) (weight n j) (by omega) bounds.1
  rw [Int.sub_add_cancel] at cert
  exact cert

#print axioms chart_bounds
#print axioms guard_sound
#print axioms hull_of_endpoints
#print axioms brake_admitted
#print axioms brake_decay
#print axioms containment
#print axioms calibration
#print axioms contact_progress
#print axioms decay_deadline
#print axioms terminal
#print axioms hybrid_return
#print axioms realized_contact
#print axioms indistinguishable
#print axioms return_lower
#print axioms recovery_upper
#print axioms radius_iff
#print axioms brake_deadline_sharp
#print axioms frozen_minimax
#print axioms adaptive_shot
#print axioms stopped_separates
#print axioms square_tangent
#print axioms paired_square_minimax
#print axioms expanding_pair
#print axioms pulse_enclosure
end M49
