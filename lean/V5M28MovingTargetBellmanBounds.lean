import Init

/- V5-M28. A fixed executed policy induces one stochastic row per state.
   All operator and trajectory statements are over exact rational coordinates.
   Index n denotes n+1 states, so the constant direction is never empty. -/
namespace M28

abbrev State (n : Nat) := Fin (n+1)
abbrev Vec (n : Nat) := State n → Rat
variable {n : Nat}

def Box (b x : Rat) : Prop := -b ≤ x ∧ x ≤ b
def Near (b : Rat) (x y : Vec n) : Prop := ∀ i, Box b (x i - y i)

theorem box_sum {b d x y : Rat} (hx : Box b x) (hy : Box d y) :
    Box (b+d) (x+y) ∧ (x+y = b+d ↔ x = b ∧ y = d) ∧ (x+y = -(b+d) ↔ x = -b ∧ y = -d) := by
  unfold Box at *
  grind

theorem box_scale {b x a : Rat} (ha : 0 ≤ a) (h : Box b x) :
    Box (a*b) (a*x) ∧ (a*x = a*b ↔ a = 0 ∨ x = b) ∧ (a*x = -(a*b) ↔ a = 0 ∨ x = -b) := by
  have l := Rat.mul_le_mul_of_nonneg_left h.1 ha
  have u := Rat.mul_le_mul_of_nonneg_left h.2 ha
  unfold Box
  grind [Rat.mul_eq_zero]

theorem box_signed {b x : Rat} (a : Rat) (h : Box b x) :
    Box (a.abs*b) (a*x) := by
  rcases (show 0 ≤ a ∨ a ≤ 0 from Rat.le_total) with hp | hm
  · rw [Rat.abs_of_nonneg hp]
    exact (box_scale hp h).1
  · rw [Rat.abs_of_nonpos hm]
    have ht := box_scale (show 0 ≤ -a by grind) (show Box b (-x) by unfold Box at *; grind)
    unfold Box at *
    grind

def total {I : Type} (l : List I) (f : I → Rat) := (l.map f).sum
def dot {I : Type} (l : List I) (p x : I → Rat) := total l fun j => p j * x j

theorem dot_const {I : Type} (l : List I) (p : I → Rat) (c : Rat) :
    dot l p (fun _ => c) = total l p * c := by
  induction l with
  | nil => simp [dot, total]
  | cons j l ih =>
    simp only [dot, total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    grind

theorem dot_band {I : Type} (l : List I) (p x y : I → Rat) (b : Rat)
    (hp : ∀ j, 0 ≤ p j) (h : ∀ j, Box b (x j - y j)) :
    Box (total l p * b) (dot l p x - dot l p y) := by
  induction l with
  | nil => simp [dot, total, Box]; grind
  | cons j l ih =>
    have t := box_sum (box_scale (hp j) (h j)).1 ih
    simp only [dot, total, List.map_cons, List.sum_cons, Box] at t ⊢
    grind

theorem mismatch_band {I : Type} (l : List I) (p q x : I → Rat) (g h b : Rat)
    (hx : ∀ j, Box b (x j)) :
    Box (total l (fun j => (g*p j - h*q j).abs) * b)
      (g * dot l p x - h * dot l q x) := by
  induction l with
  | nil => simp [dot, total, Box]; grind
  | cons j l ih =>
    have t := box_sum (box_signed (g*p j - h*q j) (hx j)) ih
    simp only [dot, total, List.map_cons, List.sum_cons, Box] at t ⊢
    grind

structure Model (n : Nat) where
  p : State n → Vec n
  r : Vec n
  g : Rat

def Legal (m : Model n) : Prop :=
  (0 ≤ m.g ∧ m.g < 1) ∧ (∀ i j, 0 ≤ m.p i j) ∧
  (∀ i, total (List.finRange (n+1)) (m.p i) = 1)

def T (m : Model n) (x : Vec n) : Vec n :=
  fun i => m.r i + m.g * dot (List.finRange (n+1)) (m.p i) x
def relax (m : Model n) (a : Rat) (x : Vec n) : Vec n :=
  fun i => (1-a)*x i + a*T m x i
def rho (a g : Rat) := 1-a+a*g
def StepSize (a : Rat) : Prop := 0 ≤ a ∧ a ≤ 1

theorem rate_range {a g : Rat} (ha : StepSize a) (hg : 0 ≤ g ∧ g < 1) :
    0 ≤ rho a g ∧ rho a g ≤ 1 ∧ (rho a g < 1 ↔ 0 < a) := by
  have l := Rat.mul_nonneg ha.1 hg.1
  have u := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hg.2) ha.1
  have s := fun h : 0 < a => Rat.mul_lt_mul_of_pos_left hg.2 h
  unfold StepSize at ha
  unfold rho
  grind

theorem relax_bound {m : Model n} {a b : Rat} {x y : Vec n}
    (hm : Legal m) (ha : StepSize a) (h : Near b x y) :
    Near (rho a m.g * b) (relax m a x) (relax m a y) := by
  intro i
  have d := dot_band (List.finRange (n+1)) (m.p i) x y b (hm.2.1 i) h
  rw [hm.2.2 i, Rat.one_mul] at d
  have t := box_sum (box_scale (show 0 ≤ 1-a by have := ha.2; grind) (h i)).1
    (box_scale (Rat.mul_nonneg ha.1 hm.1.1) d).1
  unfold Box at t
  unfold Box relax rho T
  grind

/-- Necessity already holds at each individual state, for this very kernel. -/
theorem sharp_row {m : Model n} {a : Rat} (hm : Legal m) (ha : StepSize a)
    (i : State n) (L : Rat) :
    (∀ x y : Vec n, ∀ b : Rat, 0 ≤ b → Near b x y →
      Box (L*b) (relax m a x i - relax m a y i)) ↔ rho a m.g ≤ L := by
  constructor
  · intro h
    have t := (h (fun _ => 1) (fun _ => 0) 1 (by decide)
      (by intro j; unfold Box; grind)).2
    unfold relax T at t
    rw [dot_const, dot_const, hm.2.2 i] at t
    unfold rho
    grind
  · intro h x y b hb hxy
    have t := relax_bound hm ha hxy i
    have u := Rat.mul_le_mul_of_nonneg_right h hb
    unfold Box at *
    grind

def charge (old cur : Model n) (B : Rat) (i : State n) :=
  (old.r i - cur.r i).abs +
    total (List.finRange (n+1)) (fun j => (old.g * old.p i j - cur.g * cur.p i j).abs) * B

/-- This certificate may be computed before applying the replay update. -/
theorem stale_rows (old cur : Model n) {x : Vec n} {B eta : Rat}
    (hx : ∀ j, Box B (x j)) (hc : ∀ i, charge old cur B i ≤ eta) :
    Near eta (T old x) (T cur x) := by
  intro i
  have d := mismatch_band (List.finRange (n+1)) (old.p i) (cur.p i) x old.g cur.g B hx
  have r := box_signed (old.r i - cur.r i) (show Box 1 1 by unfold Box; decide)
  have t := box_sum r d
  have u := hc i
  unfold charge at u
  unfold Box at t
  unfold Box T
  grind

/- Conditional means for executed actions (or for joint action/successor
   atoms). Zero behavior mass is allowed only away from target support. -/
def Covers {I : Type} (mu pi : I → Rat) := ∀ i, mu i = 0 → pi i = 0

theorem ratio_iff {I : Type} (mu pi : I → Rat) :
    Covers mu pi ↔ ∀ i, mu i * (pi i / mu i) = pi i := by
  constructor
  · intro h i
    by_cases hz : mu i = 0
    · rw [hz, h i hz, Rat.zero_mul]
    · rw [Rat.mul_comm, Rat.div_mul_cancel hz]
  · intro h i hz
    have u := h i
    rw [hz, Rat.zero_mul] at u
    exact u.symm

theorem replay_identity {I : Type} (l : List I) (mu pi f : I → Rat) (h : Covers mu pi) :
    dot l mu (fun i => (pi i / mu i) * f i) = dot l pi f := by
  have pt : (fun i => mu i * (pi i / mu i * f i)) = (fun i => pi i * f i) := by
    funext i
    rw [← Rat.mul_assoc, (ratio_iff mu pi).mp h i]
  unfold dot
  rw [pt]

structure Goal (n : Nat) where
  m : Model n
  z : Vec n

def Solved (u : Goal n) : Prop := Legal u.m ∧ ∀ i, T u.m u.z i = u.z i


theorem peak (v : Vec n) (l : List (State n)) :
    ∃ i, ∀ j ∈ l, (v j).abs ≤ (v i).abs := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨i, hi⟩ := ih
    rcases (show (v a).abs ≤ (v i).abs ∨ (v i).abs ≤ (v a).abs from Rat.le_total) with h | h
    · exact ⟨i, by intro j hj; cases List.mem_cons.mp hj with
                   | inl e => exact e.symm ▸ h
                   | inr u => exact hi j u⟩
    · refine ⟨a, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | u
      · exact Rat.le_refl
      · exact Rat.le_trans (hi j u) h

theorem abs_box (x b : Rat) : Box b x ↔ x.abs ≤ b := by
  unfold Box
  rcases (show 0 ≤ x ∨ x ≤ 0 from Rat.le_total) with h | h
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos h]; grind

/-- A residual at an arbitrary comparison vector suffices. In particular
    an old solution can be certified without first solving the new model. -/
theorem residual_radius {u : Goal n} {x : Vec n} {d e : Rat}
    (hu : Solved u) (hr : Near e x (T u.m x)) (he : e ≤ (1-u.m.g)*d) :
    Near d x u.z := by
  obtain ⟨i, hi⟩ := peak (fun j => x j-u.z j) (List.finRange (n+1))
  let r := (x i-u.z i).abs
  have hmax (j : State n) : (x j-u.z j).abs ≤ r := hi j (List.mem_finRange j)
  have hd := dot_band (List.finRange (n+1)) (u.m.p i) x u.z r (hu.1.2.1 i)
    (fun j => (abs_box _ _).mpr (hmax j))
  rw [hu.1.2.2 i, Rat.one_mul] at hd
  have ht := box_sum (hr i) (box_scale hu.1.1.1 hd).1
  have hz := hu.2 i
  have bound : Box (e+u.m.g*r) (x i-u.z i) := by
    unfold Box T at *
    grind
  have h : r ≤ e+u.m.g*r := (abs_box _ _).mp bound
  have hr' : (1-u.m.g)*r ≤ (1-u.m.g)*d := by grind
  have pos : 0 < 1-u.m.g := by have := hu.1.1.2; grind
  intro j
  exact (abs_box _ _).mpr (Rat.le_trans (hmax j) (Rat.le_of_mul_le_mul_left hr' pos))

theorem fixed_unique {u : Goal n} (hu : Solved u) (x : Vec n)
    (hx : ∀ i, T u.m x i = x i) : x = u.z := by
  have r : Near 0 x (T u.m x) := by intro i; rw [hx]; unfold Box; grind
  funext i
  have h := residual_radius (d := 0) hu r (by grind) i
  unfold Box at h
  grind

theorem drift_from_rows {v u : Goal n} {B d : Rat} (hv : Solved v) (hu : Solved u)
    (hx : ∀ j, Box B (v.z j)) (hc : ∀ i, charge v.m u.m B i ≤ (1-u.m.g)*d) :
    Near d v.z u.z := by
  apply residual_radius hu _ Rat.le_refl
  have h := stale_rows v.m u.m hx hc
  intro i
  have t := h i
  rw [hv.2 i] at t
  exact t

structure Tick (n : Nat) where
  cur : Goal n
  old : Model n
  a : Rat
  eta : Rat
  delta : Rat

def rate (s : Tick n) := rho s.a s.cur.m.g
def cost (s : Tick n) := s.a * s.eta + s.delta
def advance (s : Tick n) := relax s.old s.a
def Fits (s : Tick n) (x : Vec n) (u : Goal n) :=
  Solved s.cur ∧ Legal s.old ∧ StepSize s.a ∧
  Near s.eta (T s.old x) (T s.cur.m x) ∧ Near s.delta s.cur.z u.z

theorem tracking_step {s : Tick n} {x : Vec n} {u : Goal n} {b : Rat}
    (hs : Fits s x u) (hx : Near b x s.cur.z) :
    Near (rate s * b + cost s) (advance s x) u.z := by
  obtain ⟨⟨hm, hz⟩, _, ha, hb, hd⟩ := hs
  intro i
  have t := box_sum (relax_bound hm ha hx i) (box_sum (box_scale ha.1 (hb i)).1 (hd i)).1
  unfold relax at t
  rw [hz i] at t
  unfold Box at t
  unfold Box rate cost advance relax
  grind

def firstGoal (last : Goal n) : List (Tick n) → Goal n
  | [] => last
  | s :: _ => s.cur

def Valid (last : Goal n) : List (Tick n) → Vec n → Prop
  | [], _ => Solved last
  | s :: ss, x => Fits s x (firstGoal last ss) ∧ Valid last ss (advance s x)

def run : List (Tick n) → Vec n → Vec n
  | [], x => x
  | s :: ss, x => run ss (advance s x)

def gain : List (Tick n) → Rat
  | [] => 1
  | s :: ss => rate s * gain ss

/-- One term for each source time, multiplied only by later rates. -/
def forced (f : Tick n → Rat) : List (Tick n) → Rat
  | [] => 0
  | s :: ss => f s * gain ss + forced f ss

def bias (s : Tick n) := s.a * s.eta
def budget (ss : List (Tick n)) (b : Rat) :=
  b * gain ss + forced bias ss + forced Tick.delta ss

theorem unrolled {last : Goal n} {ss : List (Tick n)} {x : Vec n} {b : Rat}
    (hv : Valid last ss x) (h0 : Near b x (firstGoal last ss).z) :
    Near (budget ss b) (run ss x) last.z := by
  induction ss generalizing b x with
  | nil =>
    simp only [firstGoal] at h0
    simp only [budget, gain, forced, run, Rat.mul_one, Rat.add_zero]
    exact h0
  | cons s ss ih =>
    obtain ⟨hs, ht⟩ := hv
    have e : budget (s :: ss) b = budget ss (rate s*b + cost s) := by
      simp only [budget, gain, forced, cost, bias]
      grind
    rw [e, run]
    exact ih ht (tracking_step hs h0)

/-- The constant displacement survives a sequence of varying kernels
    exactly. Rewards cancel even if the models change on every step. -/
theorem offset_exact {m : Model n} (hm : Legal m) (x : Vec n) (a c : Rat) (i : State n) :
    relax m a (fun j => x j + c) i = relax m a x i + rho a m.g*c := by
  have aux (l : List (State n)) :
      dot l (m.p i) (fun j => x j+c) = dot l (m.p i) x + total l (m.p i)*c := by
    induction l with
    | nil => simp [dot, total]; grind
    | cons j l ih =>
      simp only [dot, total, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      grind
  unfold relax T rho
  rw [aux, hm.2.2 i]
  grind

theorem sharp_product (ss : List (Tick n)) (x : Vec n) (c : Rat)
    (h : ∀ s ∈ ss, Legal s.old ∧ s.old.g = s.cur.m.g) :
    run ss (fun i => x i+c) = fun i => run ss x i + gain ss*c := by
  induction ss generalizing x c with
  | nil => simp only [run, gain, Rat.one_mul]
  | cons s ss ih =>
    obtain ⟨hm, he⟩ := h s (by simp)
    have t : advance s (fun i => x i+c) = fun i => advance s x i + rate s*c := by
      funext i
      unfold advance rate
      rw [offset_exact hm, he]
    rw [run, t, ih _ _ (by intro u hu; exact h u (by simp [hu])), run, gain]
    funext i
    grind

namespace Witness
def profile (k : Rat) : Vec 2 := fun i =>
  (if i.val = 0 then -1 else if i.val = 1 then 0 else 1) + k

def rows (change : Bool) (i j : State 2) : Rat :=
  if change then
    if i.val = 1 then (if j.val = 1 then 3/4 else 1/8)
    else (if j.val = 1 then 1/2 else 1/4)
  else 1/3

def world (k g : Rat) (change : Bool) : Goal 2 :=
  ⟨⟨rows change, profile ((1-g)*k), g⟩, profile k⟩

def prior := world 1 (1/2) false
def here := world 0 (1/2) false
def later := world (-1) (1/4) true
def last := world (-2) (1/2) false
def s : Tick 2 := ⟨here, prior.m, 1/2, 1/2, 1⟩
def t : Tick 2 := ⟨later, here.m, 1, 19/16, 1⟩

set_option maxHeartbeats 4000000 in
/-- Two truly stale updates, both sharp. Every link, including the final
    fixed point, is verified. The replay models are successive past goals. -/
theorem attained :
    Solved prior ∧ Valid last [s,t] (profile 2) ∧ Near 2 (profile 2) here.z ∧
    (∀ i j, 0 < here.m.p i j ∧ 0 < later.m.p i j) ∧
    here.m.p 0 0 ≠ later.m.p 0 0 ∧ here.z 0 ≠ here.z 2 ∧
    rate s = 3/4 ∧ rate t = 1/4 ∧
    (∀ i, advance s (profile 2) i = profile (7/4) i) ∧
    budget [s,t] 2 = 23/8 ∧
    (∀ i, run [s,t] (profile 2) i - last.z i = budget [s,t] 2) := by
  simp only [Valid, firstGoal, Fits, Solved, Legal, StepSize, Near, Box]
  repeat' apply And.intro
  all_goals decide +kernel

theorem controls :
    Covers (fun i : State 2 => here.m.p 0 i) (later.m.p 0) ∧
    (∀ i, Box 3 (profile 2 i)) ∧
    (∀ i, charge prior.m here.m 3 i ≤ 1/2) ∧
    (∀ i, Box 2 (prior.z i)) ∧
    (∀ i, charge prior.m here.m 2 i ≤ (1-here.m.g)*1) ∧
    (∀ u ∈ [s], Legal u.old ∧ u.old.g = u.cur.m.g) := by
  simp only [Covers, Box, List.mem_singleton, forall_eq, Legal]
  decide +kernel
end Witness

namespace Projection
/- Action j sends either state to j. The distribution of the next state
   is the action law itself. Reward is zero and the feature is (1,2). -/
def law (p : Rat) : Vec 1 := fun i => if i.val = 0 then 1-p else p
def chain (p : Rat) : Model 1 := ⟨fun _ => law p, fun _ => 0, 7/8⟩
def mu := law (1/8)
def pi := law (7/8)
def stationary (d : Vec 1) (m : Model 1) :=
  ∀ j, dot (List.finRange 2) d (fun i => m.p i j) = d j

theorem full_support :
    Legal (chain (1/8)) ∧ Legal (chain (7/8)) ∧
    stationary mu (chain (1/8)) ∧ stationary pi (chain (7/8)) ∧
    (∀ i, 0 < mu i ∧ 0 < pi i) ∧ Covers mu pi ∧
    mu 0 * (pi 0 / mu 0) = pi 0 ∧ pi 1 / mu 1 = 7 := by
  unfold Legal stationary Covers
  repeat' apply And.intro
  all_goals decide +kernel

def features (w : Rat) : Vec 1 := fun i => if i.val = 0 then w else 2*w
def y (w : Rat) := (7/8 : Rat) * ((1/8 : Rat)*w + (7/8 : Rat)*(2*w))

theorem target_value (w : Rat) (i : State 1) :
    T (chain (7/8)) (features w) i = y w := by
  change 0 + (7/8 : Rat)*((1-7/8)*w + (7/8*(2*w) + 0)) = y w
  unfold y
  grind

def loss (d : Vec 1) (w z : Rat) :=
  d 0 * (z-y w)*(z-y w) + d 1 * (2*z-y w)*(2*z-y w)
def best (d : Vec 1) (w z : Rat) := ∀ u : Rat, loss d w z ≤ loss d w u

theorem strict_min (d : Vec 1) (w c b : Rat) (hb : 0 < b)
    (h : ∀ u, loss d w u = loss d w c + b*(u-c)*(u-c)) (z : Rat) :
    best d w z ↔ z = c := by
  have key (u : Rat) (hu : u ≠ c) : loss d w c < loss d w u := by
    have pos : 0 < (u-c)*(u-c) := by
      rcases (show 0 ≤ u-c ∨ u-c ≤ 0 from Rat.le_total) with l | r
      · exact Rat.mul_pos (by grind) (by grind)
      · have p := Rat.mul_pos (show 0 < -(u-c) by grind) (show 0 < -(u-c) by grind)
        grind
    have t := Rat.mul_pos hb pos
    rw [h u]
    grind
  constructor
  · intro hmin
    by_cases hn : z = c
    · exact hn
    have := hmin c
    have := key z hn
    grind
  · intro e u
    rw [e]
    by_cases hu : u = c
    · rw [hu]; exact Rat.le_refl
    · exact Rat.le_of_lt (key u hu)

def off : Rat := 945/704
def onPolicy : Rat := 1575/1856
def semi (w a : Rat) := w + a*(mu 0*(y w-w) + mu 1*2*(y w-2*w))

/-- Actual D-weighted projection by minimization, plus the distinct
    expected semi-gradient recursion and its on-policy projection control. -/
theorem projected_td (w z a : Rat) :
    (best mu w z ↔ z = off*w) ∧ 1 < off ∧
    (best pi w z ↔ z = onPolicy*w) ∧ (0 < onPolicy ∧ onPolicy < 1) ∧
    semi w a = (1+a*(241/512))*w ∧ (0 < a → 1 < 1+a*(241/512)) := by
  refine ⟨strict_min mu w (off*w) (11/8) (by decide +kernel) ?_ z,
    by decide +kernel, strict_min pi w (onPolicy*w) (29/8) (by decide +kernel) ?_ z,
    by decide +kernel, ?_, ?_⟩
  · intro u
    simp only [loss, mu, law, off, y]
    grind
  · intro u
    simp only [loss, pi, law, onPolicy, y]
    grind
  · simp only [semi, mu, law, y]
    grind
  · intro ha
    grind

theorem repeated_projection (z : Nat → Rat) (h : ∀ t, best mu (z t) (z (t+1))) (t : Nat) :
    z t = off^t * z 0 := by
  induction t with
  | zero => rw [Rat.pow_zero, Rat.one_mul]
  | succ t ih =>
    rw [(projected_td _ _ 1).1.mp (h t), ih, Rat.pow_succ]
    grind

end Projection

namespace Gap
open Projection (law)

/- Action j sets the successor to j. Even granting this transition map
   for free, the behavior law cannot identify the missing reward. -/
def reward (k : Rat) : Vec 1 := fun j => if j.val = 0 then 0 else 2*k
def mix (k : Rat) : Goal 1 :=
  ⟨⟨fun _ => law (1/2), fun _ => dot (List.finRange 2) (law (1/2)) (reward k), 1/2⟩,
    fun _ => 2*k⟩

abbrev Data := State 1 → Rat × Rat × State 1
def observe (p k : Rat) : Data := fun j => (law p j, law p j * reward k j, j)
def decode (d : Data) := (d 1).2.1 / (d 1).1

theorem missing_pair :
    Solved (mix 1) ∧ Solved (mix (-1)) ∧
    ¬ Covers (law 0) (law (1/2)) ∧ observe 0 1 = observe 0 (-1) ∧
    (∀ i, (mix 1).z i - (mix (-1)).z i = 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Solved Legal
    decide +kernel
  · unfold Solved Legal
    decide +kernel
  · intro h
    have h1 := h 1 (by decide +kernel)
    exact (show law (1/2) 1 ≠ 0 by decide +kernel) h1
  · funext j
    exact (show ∀ i, observe 0 1 i = observe 0 (-1) i by decide +kernel) j
  · decide +kernel

/-- Applies also after fixing an estimator's random tape. -/
theorem minimax_gap (b : Rat) (i : State 1) :
    (∃ estimate : Data → Rat,
      Box b (estimate (observe 0 1) - (mix 1).z i) ∧
      Box b (estimate (observe 0 (-1)) - (mix (-1)).z i)) ↔ 2 ≤ b := by
  rw [missing_pair.2.2.2.1]
  unfold Box
  change (∃ estimate : Data → Rat,
    (-b ≤ estimate (observe 0 (-1)) - 2*1 ∧ estimate (observe 0 (-1)) - 2*1 ≤ b) ∧
    (-b ≤ estimate (observe 0 (-1)) - 2*(-1) ∧ estimate (observe 0 (-1)) - 2*(-1) ≤ b)) ↔ _
  constructor
  · intro h
    obtain ⟨f, hp, hm⟩ := h
    grind
  · intro h
    exact ⟨fun _ => 0, by grind⟩

theorem support_restores (k p : Rat) (hp : 0 < p ∧ p < 1) :
    Covers (law p) (law (1/2)) ∧ ∀ i, decode (observe p k) = (mix k).z i := by
  constructor
  · intro j
    unfold law
    split <;> grind
  · intro i
    change p * (2*k) / p = 2*k
    rw [Rat.mul_comm, Rat.mul_div_cancel (show p ≠ 0 by grind)]

theorem coverage_witness :
    ((0 : Rat) < 1/8 ∧ (1/8 : Rat) < 1) ∧
    decode (observe (1/8) 1) = 2 ∧ decode (observe (1/8) (-1)) = -2 := by
  decide +kernel
end Gap

end M28
