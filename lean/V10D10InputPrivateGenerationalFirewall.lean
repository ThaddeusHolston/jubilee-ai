/- V10-D10 | Finite algebra for input-private distillation.
   Rat is exact.  Probability laws and the link to the Gaussian ROC are in REPORT.md.
   All finite sums use explicit lists, with multiplicity. -/
import Init

set_option autoImplicit false
namespace Jubilee.D10

def total {I : Type} (is : List I) (f : I → Rat) : Rat :=
  (is.map f).sum

theorem total_cons {I : Type} (i : I) (is : List I) (f : I → Rat) :
    total (i :: is) f = f i + total is f := by
  simp [total]

theorem total_mono {I : Type} (is : List I) (f g : I → Rat)
    (h : ∀ i, f i ≤ g i) : total is f ≤ total is g := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    rw [total_cons, total_cons]
    exact Rat.le_trans (Rat.add_le_add_right.mpr (h i)) (Rat.add_le_add_left.mpr ih)

theorem total_scale {I : Type} (is : List I) (a : Rat) (f : I → Rat) :
    total is (fun i => a * f i) = a * total is f := by
  induction is with
  | nil => simp [total]
  | cons i is ih => rw [total_cons, total_cons, ih, Rat.mul_add]

theorem total_add {I : Type} (is : List I) (f g : I → Rat) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => simp [total, Rat.add_zero]
  | cons i is ih =>
    rw [total_cons, total_cons, total_cons, ih]
    grind

theorem total_swap {I J : Type} (is : List I) (js : List J) (f : I → J → Rat) :
    total is (fun i => total js (f i)) = total js (fun j => total is (fun i => f i j)) := by
  induction is with
  | nil =>
    change 0 = total js (fun _ => 0)
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [total_cons, Rat.zero_add]
      exact ih
  | cons i is ih =>
    simp only [total_cons, ih, total_add]

theorem square_nonneg (x : Rat) : 0 ≤ x*x := by
  rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with h|h
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have he : x*x = (-x)*(-x) := by grind
    rw [he]
    exact Rat.mul_nonneg hn hn

def energy {I : Type} (is : List I) (x : I → Rat) : Rat :=
  total is (fun i => x i * x i)

theorem ball_diameter {I : Type} (is : List I) (x y : I → Rat) (r : Rat)
    (hx : energy is x ≤ r) (hy : energy is y ≤ r) :
    energy is (fun i => x i - y i) ≤ 4*r := by
  have h := total_mono is (fun i => (x i-y i)*(x i-y i))
    (fun i => 2*(x i*x i + y i*y i)) (by
      intro i
      have h0 := square_nonneg (x i + y i)
      have he : 2*(x i*x i + y i*y i) =
          (x i-y i)*(x i-y i) + (x i+y i)*(x i+y i) := by grind
      rw [he]
      grind)
  rw [total_scale, total_add] at h
  unfold energy at *
  grind

theorem antipodes_exact {I : Type} (is : List I) (x : I → Rat) :
    energy is (fun i => x i - -x i) = 4 * energy is x := by
  unfold energy
  rw [← total_scale]
  exact congrArg (total is) (funext fun i => by grind)

theorem simplex_diameter {I : Type} (is : List I) (x y : I → Rat)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (sx : total is x = 1) (sy : total is y = 1) :
    energy is (fun i => x i - y i) ≤ 2 := by
  have h := total_mono is (fun i => (x i-y i)*(x i-y i)) (fun i => x i+y i) (by
    intro i
    have a := Rat.mul_le_mul_of_nonneg_left (hx i).2 (hx i).1
    have b := Rat.mul_le_mul_of_nonneg_left (hy i).2 (hy i).1
    have c := Rat.mul_nonneg (hx i).1 (hy i).1
    have he : (x i-y i)*(x i-y i) = x i*x i+y i*y i-2*(x i*y i) := by grind
    rw [Rat.mul_one] at a b
    rw [he]
    grind)
  rw [total_add, sx, sy] at h
  rw [show (1:Rat)+1=2 by grind] at h
  exact h

theorem simplex_sharp :
    energy [false, true] (fun b => if b then 1 else -1) = 2 := by
  simp [energy, total]
  grind

/-- One direction of the full-range cut, for arbitrary reachable blocks.
    d i is the difference of two projected values. It is zero off the source mask. -/
theorem cut_diameter {I : Type} (is : List I) (w d m : I → Rat) (r load : Rat)
    (hw : ∀ i, 0 ≤ w i) (hr : 0 ≤ r) (hd : ∀ i, d i ≤ r*m i)
    (hl : total is (fun i => m i*w i) ≤ load) :
    total is (fun i => d i*w i) ≤ r*load := by
  have h := total_mono is (fun i => d i*w i) (fun i => r*(m i*w i)) (by
    intro i
    rw [← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right (hd i) (hw i))
  rw [total_scale] at h
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left hl hr)

/-- Fractional cover dual, also applied to directional block norms. -/
theorem cover_dual {I J : Type} (is : List I) (js : List J)
    (m : J → I → Rat) (w : I → Rat) (y : J → Rat) (cap : Rat)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ j, 0 ≤ y j)
    (hc : ∀ i, 1 ≤ total js (fun j => y j*m j i))
    (hl : ∀ j, total is (fun i => m j i*w i) ≤ cap) :
    total is w ≤ cap * total js y := by
  have h := total_mono is w (fun i => total js (fun j => y j*(m j i*w i))) (by
    intro i
    have ht := Rat.mul_le_mul_of_nonneg_right (hc i) (hw i)
    rw [Rat.one_mul, Rat.mul_comm, ← total_scale] at ht
    refine Rat.le_trans ht (total_mono js _ _ ?_)
    intro j
    have he : w i * (y j * m j i) = y j * (m j i * w i) := by grind
    rw [he]
    exact Rat.le_refl)
  rw [total_swap is js (fun i j => y j*(m j i*w i))] at h
  rw [← total_scale]
  refine Rat.le_trans h (total_mono js _ _ ?_)
  intro j
  rw [total_scale, Rat.mul_comm cap]
  exact Rat.mul_le_mul_of_nonneg_left (hl j) (hy j)

/-- b = squared covered budget, d = four times effective dimension.
    The left side is b times normalized squared risk at gain a. -/
def scaledLoss (b d a : Rat) : Rat := b*(1-a)*(1-a)+d*a*a

theorem loss_gap (b d a : Rat) :
    (b+d)*scaledLoss b d a = b*d + ((b+d)*a-b)*((b+d)*a-b) := by
  unfold scaledLoss
  grind

theorem sharp_gain (b d : Rat) (hp : 0 < b+d) :
    (b+d)*scaledLoss b d (b/(b+d)) = b*d := by
  rw [loss_gap, Rat.mul_comm (b+d) (b/(b+d)), Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  grind

theorem affine_threshold (b d e : Rat) (hb : 0 < b) (hp : 0 < b+d) :
    (∃ a, scaledLoss b d a ≤ b*e) ↔ d*(1-e) ≤ b*e := by
  have he : (b+d)*(b*e) = b*d + b*(b*e-d*(1-e)) := by grind
  constructor
  · rintro ⟨a, ha⟩
    have ht := Rat.mul_le_mul_of_nonneg_left ha (Rat.le_of_lt hp)
    rw [loss_gap, he] at ht
    have hs := square_nonneg ((b+d)*a-b)
    have hm : 0 ≤ b*(b*e-d*(1-e)) := Rat.le_trans hs (Rat.add_le_add_left.mp ht)
    have hh := Rat.le_of_mul_le_mul_left (a := 0) (b := b*e-d*(1-e))
      (by rw [Rat.mul_zero]; exact hm) hb
    grind
  · intro h
    refine ⟨b/(b+d), Rat.le_of_mul_le_mul_left ?_ hp⟩
    rw [sharp_gain b d hp, he]
    have hh := Rat.mul_nonneg (Rat.le_of_lt hb) (show 0 ≤ b*e-d*(1-e) by grind)
    grind

theorem prompt_threshold (k blocks nu floor tol : Rat)
    (hk : 0 < k) (hm : 0 < blocks) :
    (floor + nu/(k*blocks) ≤ tol) ↔ nu ≤ k*blocks*(tol-floor) := by
  have h := Rat.mul_pos hk hm
  have he : k*blocks*(floor + nu/(k*blocks)) = k*blocks*floor+nu := by
    rw [Rat.mul_add, Rat.mul_comm (k*blocks) (nu/_), Rat.div_mul_cancel (Rat.ne_of_gt h)]
  have hi : k*blocks*(tol-floor) = k*blocks*tol-k*blocks*floor := by grind
  rw [hi]
  constructor
  · intro h1
    have ht := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt h)
    rw [he] at ht
    grind
  · intro h1
    apply Rat.le_of_mul_le_mul_left _ h
    rw [he]
    grind

/-- One-input change per step. The score is the inverse normal CDF of a test. -/
theorem chain_score (f : Nat → Rat) (u : Rat)
    (h : ∀ i, f (i+1) ≤ f i + u) (i n : Nat) :
    f (i+n) ≤ f i + n*u := by
  induction n with
  | zero => simp [Rat.zero_mul, Rat.add_zero]
  | succ n ih =>
    have ht := Rat.le_trans (h (i+n)) (Rat.add_le_add_right.mpr ih)
    rw [show ((n+1 : Nat) : Rat) = (n:Rat)+1 by simp]
    rw [show f i + ((n:Rat)+1)*u = f i+n*u+u by grind]
    exact ht

theorem vote_envelope (f : Nat → Rat) (u : Rat)
    (h : ∀ i, f (i+1) ≤ f i + u) (i n : Nat)
    (hs : f i = - f (i+n)) :
    2*f (i+n) ≤ n*u := by
  have ht := chain_score f u h i n
  rw [hs] at ht
  grind

theorem ramp_attains (u : Rat) (i n : Nat) :
    let f := fun j : Nat => ((j:Rat)-i)*u + -((n:Rat)*u/2)
    (∀ j, f (j+1) = f j + u) ∧ f i = -f (i+n) ∧ 2*f (i+n) = n*u := by
  dsimp
  have he : (n:Rat)*u/2*2 = (n:Rat)*u := Rat.div_mul_cancel (by grind)
  constructor
  · intro j
    rw [show ((j+1 : Nat) : Rat) = (j:Rat)+1 by simp]
    grind
  · rw [show ((i+n : Nat) : Rat) = (i:Rat)+n by simp]
    grind

theorem source_only_failure (m : Rat) (hm : 0 < m) :
    m*m < 2*(m*m) := by
  have h := Rat.mul_pos hm hm
  grind

theorem triangle_cover :
    (∀ a b c : Rat, a+b ≤ 1 → b+c ≤ 1 → a+c ≤ 1 → 2*(a+b+c) ≤ 3) ∧
    (∃ a b c : Rat, a+b = 1 ∧ b+c = 1 ∧ a+c = 1 ∧ 2*(a+b+c) = 3) ∧
    (∀ a b c : Nat, 1 ≤ a+b → 1 ≤ b+c → 1 ≤ a+c → 2 ≤ a+b+c) := by
  refine ⟨?_, ⟨1/2, 1/2, 1/2, ?_⟩, ?_⟩
  · intros; grind
  · have h : (1:Rat)/2*2 = 1 := Rat.div_mul_cancel (by grind)
    grind
  · intros; omega

/-- Unroll a finite dataflow graph into an expression. Off-cut coins are
    fixed in the node functions. A transcript records the cut outputs. -/
inductive Flow where
  | source
  | fixed (v : Rat)
  | join (f : Rat → Rat → Rat) (a b : Flow)
  | gate (i : Nat) (f : Rat → Rat) (a : Flow)

def eval (x : Rat) : Flow → Rat
  | .source => x
  | .fixed v => v
  | .join f a b => f (eval x a) (eval x b)
  | .gate _ f a => f (eval x a)

def fenced (C : Nat → Prop) : Flow → Prop
  | .source => False
  | .fixed _ => True
  | .join _ a b => fenced C a ∧ fenced C b
  | .gate i _ a => C i ∨ fenced C a

def records (C : Nat → Prop) (y : Nat → Rat) (x : Rat) : Flow → Prop
  | .source | .fixed _ => True
  | .join _ a b => records C y x a ∧ records C y x b
  | .gate i f a => (C i → f (eval x a) = y i) ∧ records C y x a

theorem cut_factors (C : Nat → Prop) (y : Nat → Rat) (x z : Rat) (a : Flow)
    (h : fenced C a) (hx : records C y x a) (hz : records C y z a) :
    eval x a = eval z a := by
  induction a with
  | source => exact False.elim h
  | fixed => rfl
  | join f a b ia ib =>
    simp only [fenced, records] at h hx hz
    rw [eval, eval, ia h.1 hx.1 hz.1, ib h.2 hx.2 hz.2]
  | gate i f a ih =>
    simp only [fenced, records] at h hx hz
    rw [eval, eval]
    rcases h with c|d
    · exact (hx.1 c).trans (hz.1 c).symm
    · rw [ih d hx.2 hz.2]

theorem bypass :
    let a := Flow.join (· + ·) .source (.gate 0 (fun _ => 0) .source)
    let C := fun i : Nat => i = 0
    let y := fun _ : Nat => (0 : Rat)
    records C y 0 a ∧ records C y 1 a ∧ eval 0 a ≠ eval 1 a := by
  simp [records, eval, Rat.add_zero]

/-- A Gaussian cut certificate in squared, whitened coordinates. -/
theorem cut_energy {I J : Type} (is : List I) (js : List J)
    (shift : I → J → Rat) (cost : I → Rat)
    (h : ∀ i, energy js (shift i) ≤ cost i) :
    total is (fun i => energy js (shift i)) ≤ total is cost :=
  total_mono is _ _ h

def mv {I J : Type} (is : List I) (T : J → I → Rat) (x : I → Rat) (j : J) : Rat :=
  total is (fun i => T j i * x i)

def rhs {I A : Type} (rows : List A) (X : A → I → Rat) (y : A → Rat) (i : I) : Rat :=
  total rows (fun a => X a i * y a)

def gram {I A : Type} (rows : List A) (X : A → I → Rat) (i j : I) : Rat :=
  rhs rows X (fun a => X a j) i

theorem total_scale_right {I : Type} (is : List I) (a : Rat) (f : I → Rat) :
    total is (fun i => f i * a) = total is f * a := by
  rw [Rat.mul_comm, ← total_scale]
  apply congrArg (total is)
  funext i
  exact Rat.mul_comm _ _

theorem transport_rhs {I J A : Type} (is : List I) (T : J → I → Rat)
    (rows : List A) (X : A → I → Rat) (y : A → Rat) (j : J) :
    rhs rows (fun a => mv is T (X a)) y j = mv is T (rhs rows X y) j := by
  unfold rhs mv
  simp only [← total_scale_right, ← total_scale]
  rw [total_swap rows is]
  apply congrArg (total is)
  funext i
  apply congrArg (total rows)
  funext a
  grind

theorem transport_gram {I J A : Type} (is : List I) (T : J → I → Rat)
    (rows : List A) (X : A → I → Rat) (j k : J) :
    gram rows (fun a => mv is T (X a)) j k =
      total is (fun i => T j i * total is (fun l => T k l * gram rows X i l)) := by
  unfold gram
  rw [transport_rhs]
  unfold mv
  apply congrArg (total is)
  funext i
  apply congrArg (fun z => T j i * z)
  have h := transport_rhs is T rows X (fun a => X a i) k
  unfold rhs mv at *
  rw [show (fun a => X a i * total is (fun i => T k i * X a i)) =
      (fun a => total is (fun i => T k i * X a i) * X a i) by
        funext a; rw [Rat.mul_comm]]
  rw [h]
  apply congrArg (total is)
  funext l
  apply congrArg (fun z => T k l * z)
  apply congrArg (total rows)
  funext a
  rw [Rat.mul_comm]

theorem nonlinear_collision :
    (0:Nat)^2+5^2 = 3^2+4^2 ∧ (0:Nat)^4+5^4 ≠ 3^4+4^4 := by decide

theorem no_ledger_rebuilder :
    ¬ ∃ f : Nat → Nat → Nat, ∀ x y : Nat, f (x^2+y^2) 0 = x^4+y^4 := by
  rintro ⟨f, hf⟩
  have h := hf 0 5
  rw [nonlinear_collision.1, hf] at h
  exact nonlinear_collision.2 h.symm

/-- Per-axis converse after the variance constraint b*v >= d*a^2.
    v is the coordinate's variance scaled by p/R^2. -/
theorem directional_converse (a b d v : Rat) (hp : 0 < b+d)
    (h : d*a*a ≤ b*v) :
    b*d ≤ (b+d)*(b*(1-a)*(1-a)+b*v) := by
  have ht := Rat.mul_le_mul_of_nonneg_left
    ((Rat.add_le_add_left (c := b*(1-a)*(1-a))).mpr h) (Rat.le_of_lt hp)
  apply Rat.le_trans _ ht
  change b*d ≤ (b+d)*scaledLoss b d a
  rw [loss_gap]
  have hs := square_nonneg ((b+d)*a-b)
  grind

/-- Integer certificate for the two sides of the prompt threshold.
    Multiply squared risk and tolerance by K * 100 * 289 * L for K = 10000. -/
def within (blocks : Nat) : Prop :=
  4*289*blocks + 16*289 + 256*100*blocks ≤ 100*289*blocks

theorem three_blocks : ¬ within 2 ∧ within 3 := by
  unfold within
  decide

theorem exact_rank_obstruction {I : Type} (is : List I) (x y : I → Rat) :
    2*energy is x ≤ energy is (fun i => y i-x i) + energy is (fun i => y i+x i) := by
  unfold energy
  rw [← total_scale, ← total_add]
  apply total_mono
  intro i
  have h := square_nonneg (y i)
  have he : (y i-x i)*(y i-x i)+(y i+x i)*(y i+x i) =
      2*(x i*x i)+2*(y i*y i) := by grind
  rw [he]
  grind

/-- Strict separation in CT3.b(iii), in cleared squared units.
    x and y represent the two squared source budgets. -/
theorem source_separation (x y : Rat) (hx : 0 < x) (hy : 0 < y) :
    y < 4*x*y/(x+y) ↔ y < 3*x := by
  have ht : 0 < x+y := by grind
  have hd : 4*x*y/(x+y)*(x+y) = 4*x*y := Rat.div_mul_cancel (Rat.ne_of_gt ht)
  have he : 4*x*y-y*(x+y) = y*(3*x-y) := by grind
  have hf : (4*x*y/(x+y)-y)*(x+y) = y*(3*x-y) := by
    rw [show (4*x*y/(x+y)-y)*(x+y) =
        4*x*y/(x+y)*(x+y)-y*(x+y) by grind, hd, he]
  constructor
  · intro h
    have hp := Rat.mul_pos (show 0 < 4*x*y/(x+y)-y by grind) ht
    rw [hf] at hp
    by_cases hc : 0 ≤ y-3*x
    · have hn := Rat.mul_nonneg (Rat.le_of_lt hy) hc
      rw [show y*(y-3*x) = -(y*(3*x-y)) by grind] at hn
      grind
    · grind
  · intro h
    have hp := Rat.mul_pos hy (show 0 < 3*x-y by grind)
    rw [← hf] at hp
    by_cases hc : 0 ≤ y-4*x*y/(x+y)
    · have hn := Rat.mul_nonneg hc (Rat.le_of_lt ht)
      rw [show (y-4*x*y/(x+y))*(x+y) = -((4*x*y/(x+y)-y)*(x+y)) by grind] at hn
      grind
    · grind

theorem repeated_simplex {I J : Type} (is : List I) (js : List J) (x y : I → J → Rat)
    (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) (hy : ∀ i j, 0 ≤ y i j ∧ y i j ≤ 1)
    (sx : ∀ i, total js (x i) = 1) (sy : ∀ i, total js (y i) = 1) :
    total is (fun i => energy js (fun j => x i j - y i j)) ≤ 2 * (is.length : Rat) := by
  induction is with
  | nil => simp [total, Rat.mul_zero]
  | cons i is ih =>
    rw [total_cons, List.length_cons, show ((is.length+1 : Nat) : Rat) =
      (is.length:Rat)+1 by simp]
    have h := simplex_diameter js (x i) (y i) (hx i) (hy i) (sx i) (sy i)
    grind

#print axioms total_cons
#print axioms total_mono
#print axioms total_scale
#print axioms total_add
#print axioms total_swap
#print axioms square_nonneg
#print axioms ball_diameter
#print axioms antipodes_exact
#print axioms simplex_diameter
#print axioms simplex_sharp
#print axioms cut_diameter
#print axioms cover_dual
#print axioms loss_gap
#print axioms sharp_gain
#print axioms affine_threshold
#print axioms prompt_threshold
#print axioms chain_score
#print axioms vote_envelope
#print axioms ramp_attains
#print axioms source_only_failure
#print axioms triangle_cover
#print axioms cut_factors
#print axioms bypass
#print axioms cut_energy
#print axioms total_scale_right
#print axioms transport_rhs
#print axioms transport_gram
#print axioms nonlinear_collision
#print axioms no_ledger_rebuilder
#print axioms directional_converse
#print axioms three_blocks
#print axioms exact_rank_obstruction
#print axioms source_separation
#print axioms repeated_simplex

end Jubilee.D10
