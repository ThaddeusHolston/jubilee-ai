import Init

/-!
# Signed interval factorisation certificates
All indices start at zero. Scalars are arbitrary linearly ordered commutative
rings. In particular none of the lower bounds requires rational factors or
a restriction on their inner dimension. We use sums instead of square roots.
-/
set_option autoImplicit false
namespace Jubilee.V10.D03
open Lean.Grind Std
variable {α : Type} [CommRing α]

def S (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => 0
  | k+1 => S k f + f k

private theorem congS {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) :
    S n f = S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S, S, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem addS (n : Nat) (f g : Nat → α) :
    S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => simp only [S, Semiring.add_zero]
  | succ n ih => simp only [S, ih]; grind

private theorem scale (a : α) (n : Nat) (f : Nat → α) :
    S n (fun i => a * f i) = a * S n f := by
  induction n with
  | zero => simp only [S, Semiring.mul_zero]
  | succ n ih => simp only [S, ih]; grind

private theorem swapS (n m : Nat) (f : Nat → Nat → α) :
    S n (fun i => S m (f i)) = S m (fun j => S n (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [S]
    induction n with
    | zero => rfl
    | succ n ih => rw [S, ih, Semiring.add_zero]
  | succ m ih =>
    simp only [S]
    rw [addS, ih]

def dot (n : Nat) (x y : Nat → α) : α := S n fun i => x i * y i

def energy (n : Nat) (x : Nat → α) : α := S n fun i => (x i)^2

def project (n : Nat) (Y L : Nat → Nat → α) (w k : Nat) : α :=
  S n fun t => Y w t * L t k

/-- Row and interval families are stored as lists of vectors indexed by naturals.
    Only their indicated initial segments matter. -/
def Factors (n m d : Nat) (B L R : Nat → Nat → α) : Prop :=
  ∀ t, t < n → ∀ w, w < m → dot d (L t) (R w) = B t w

def Frame (n m : Nat) (p q : Nat → α) (Y : Nat → Nat → α) : Prop :=
  ∀ x : Nat → α, S m (fun w => q w * (dot n (Y w) x)^2) =
    S n (fun t => p t * (x t)^2)

def score (n m : Nat) (B Y : Nat → Nat → α) (q : Nat → α) : α :=
  S m fun w => q w * dot n (Y w) (fun t => B t w)

variable {n m d : Nat} {B Y L R : Nat → Nat → α} {p q : Nat → α}

theorem frame_energy (h : Frame n m p q Y) (L : Nat → Nat → α) (d : Nat) :
    S m (fun w => q w * energy d (project n Y L w)) =
    S n (fun t => p t * energy d (L t)) := by
  simp only [energy, ← scale]
  rw [swapS m d, swapS n d]
  exact congS fun k _ => h (fun t => L t k)

theorem score_identity (h : Factors n m d B L R) (Y : Nat → Nat → α) (q : Nat → α) :
    score n m B Y q = S m (fun w => q w * dot d (project n Y L w) (R w)) := by
  apply congS
  intro w hw
  apply congrArg (fun z => q w * z)
  unfold dot
  calc
    _ = S n (fun t => S d (fun k => (Y w t * L t k) * R w k)) := by
      apply congS
      intro t ht
      change Y w t * B t w = _
      rw [← h t ht w hw, dot, ← scale]
      exact congS fun k _ => by grind
    _ = _ := by
      rw [swapS n d]
      apply congS
      intro k _
      unfold project
      calc
        _ = S n (fun t => R w k * (Y w t * L t k)) := congS fun t _ => by grind
        _ = _ := by rw [scale]; grind

section Ordered
variable [LE α] [LT α] [IsLinearOrder α] [LawfulOrderLT α] [OrderedRing α]

private theorem monoS {f g : Nat → α} (h : ∀ i, i < n → f i ≤ g i) :
    S n f ≤ S n g := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    rw [S, S]
    grind

private theorem cap {A : α} {X : Nat → Nat → α}
    (hp : ∀ t, t < n → 0 ≤ p t) (hx : ∀ t, t < n → energy d (X t) ≤ A) :
    S n (fun t => p t * energy d (X t)) ≤ A * S n p := by
  rw [← scale]
  apply monoS
  intro t ht
  have h := OrderedRing.mul_le_mul_of_nonneg_left (hx t ht) (hp t ht)
  rw [show A * p t = p t * A by grind]
  exact h

private theorem young (x y : Nat → α) (a b : α) (d : Nat) :
    (2*a*b) * dot d x y ≤ a^2 * energy d x + b^2 * energy d y := by
  unfold dot energy
  rw [← scale, ← scale, ← scale, ← addS]
  apply monoS
  intro k _
  have h := OrderedRing.sq_nonneg (a := a*x k-b*y k)
  rw [show (a*x k-b*y k)^2 =
    (a^2*(x k)^2 + b^2*(y k)^2) - (2*a*b)*(x k*y k) by grind] at h
  grind

private theorem youngSum (X R : Nat → Nat → α) (a b : α) (d : Nat)
    (hq : ∀ w, w < m → 0 ≤ q w) :
    (2*a*b) * S m (fun w => q w * dot d (X w) (R w)) ≤
    a^2 * S m (fun w => q w * energy d (X w)) +
    b^2 * S m (fun w => q w * energy d (R w)) := by
  rw [← scale, ← scale, ← scale, ← addS]
  apply monoS
  intro w hw
  have h := OrderedRing.mul_le_mul_of_nonneg_left (young (X w) (R w) a b d) (hq w hw)
  rw [show q w * (2*a*b * dot d (X w) (R w)) =
      2*a*b * (q w * dot d (X w) (R w)) by grind,
      show q w * (a^2 * energy d (X w) + b^2 * energy d (R w)) =
      a^2 * (q w * energy d (X w)) + b^2 * (q w * energy d (R w)) by grind] at h
  exact h

/-- Weighted polar lower certificate. The two caps are squared norms. -/
theorem dual_bound {A C : α} (h : Factors n m d B L R) (f : Frame n m p q Y)
    (hp : ∀ t, t < n → 0 ≤ p t) (hq : ∀ w, w < m → 0 ≤ q w)
    (hl : ∀ t, t < n → energy d (L t) ≤ A)
    (hr : ∀ w, w < m → energy d (R w) ≤ C) (ha : 0 < A * S n p) :
    (score n m B Y q)^2 ≤ (A * S n p) * (C * S m q) := by
  let s := score n m B Y q
  let u := A * S n p
  have h₁ := youngSum (project n Y L) R s u d hq
  rw [← score_identity h Y q, frame_energy f L d] at h₁
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (cap hp hl)
    (OrderedRing.sq_nonneg (a := s))
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (cap hq hr)
    (OrderedRing.sq_nonneg (a := u))
  have h₄ : (2*s*u) * s ≤ s^2 * u + u^2 * (C * S m q) := by
    change (2*s*u) * s ≤ _ at h₁
    change _ ≤ s^2 * u at h₂
    grind
  rw [show (2*s*u) * s = s^2*u + u*s^2 by grind,
    show u^2 * (C * S m q) = u * (u * (C * S m q)) by grind] at h₄
  change s^2 ≤ u * (C * S m q)
  by_cases good : s^2 ≤ u * (C * S m q)
  · exact good
  have hbad : u * (C * S m q) < s^2 := by grind
  have contra := OrderedRing.mul_lt_mul_of_pos_left hbad ha
  change u * (u * (C * S m q)) < u * s^2 at contra
  grind

end Ordered

def unitWeight (_ : Nat) : α := 1

private theorem ones (r : Nat) (f : Nat → α) :
    S r (fun i => unitWeight i * f i) = S r f := by
  simp only [unitWeight, Semiring.one_mul]

def synth (n : Nat) (U V : Nat → Nat → α) (w t : Nat) : α :=
  S n fun k => V w k * U k t

theorem synth_dot (n : Nat) (U V : Nat → Nat → α) (w : Nat) (x : Nat → α) :
    dot n (synth n U V w) x = dot n (V w) (fun k => dot n (U k) x) := by
  unfold dot synth
  calc
    _ = S n (fun t => S n (fun k => V w k * (U k t * x t))) := by
      apply congS
      intro t _
      change (S n fun k => V w k * U k t) * x t = _
      rw [show (S n fun k => V w k * U k t) * x t =
        x t * (S n fun k => V w k * U k t) by grind, ← scale]
      exact congS fun k _ => by grind
    _ = _ := by
      rw [swapS n n]
      apply congS
      intro k _
      exact scale (V w k) n (fun t => U k t * x t)

variable {U V : Nat → Nat → α} {σ : Nat → α}

theorem synth_frame (hu : Frame n n unitWeight unitWeight U)
    (hv : Frame n m unitWeight unitWeight V) :
    Frame n m unitWeight unitWeight (synth n U V) := by
  intro x
  simp only [synth_dot]
  rw [hv, hu]

/-- Evaluate the trace score from orthogonal modes, without a matrix norm API. -/
theorem mode_score
    (hmode : ∀ k, k < n → ∀ w, w < m →
      dot n (U k) (fun t => B t w) = σ k * V w k)
    (hn : ∀ k, k < n → S m (fun w => (V w k)^2) = 1) :
    score n m B (synth n U V) unitWeight = S n σ := by
  unfold score
  rw [ones]
  calc
    _ = S m (fun w => S n fun k => σ k * (V w k)^2) := by
      apply congS
      intro w hw
      rw [synth_dot, dot]
      apply congS
      intro k hk
      change V w k * dot n (U k) (fun t => B t w) = _
      rw [hmode k hk w hw]
      grind
    _ = _ := by
      rw [swapS m n]
      apply congS
      intro k hk
      rw [scale, hn k hk]
      grind

section Ordered
variable [LE α] [LT α] [IsLinearOrder α] [LawfulOrderLT α] [OrderedRing α]

/-- With interval incidence B, n=T, m=T(T+1)/2 and the sine modes in the
    paper, this is the squared cosecant lower bound. The analytic mode
    identities are explicit inputs to this algebraic theorem. -/
theorem spectral_obstruction {A C : α} (h : Factors n m d B L R)
    (hu : Frame n n unitWeight unitWeight U) (hv : Frame n m unitWeight unitWeight V)
    (hmode : ∀ k, k < n → ∀ w, w < m →
      dot n (U k) (fun t => B t w) = σ k * V w k)
    (hn : ∀ k, k < n → S m (fun w => (V w k)^2) = 1)
    (hl : ∀ t, t < n → energy d (L t) ≤ A)
    (hr : ∀ w, w < m → energy d (R w) ≤ C) (ha : 0 < A * S n unitWeight) :
    (S n σ)^2 ≤ (A * S n unitWeight) * (C * S m unitWeight) := by
  rw [← mode_score hmode hn]
  exact dual_bound h (synth_frame hu hv) (fun _ _ => OrderedRing.zero_le_one)
    (fun _ _ => OrderedRing.zero_le_one) hl hr ha

end Ordered

/-- A join column minus the terminal anchor is a suffix. Taking the
    difference of two such equations produces the interval constraint. -/
theorem suffix_difference (x y z : Nat → α) (i j t d : Nat) (hij : i < j)
    (hy : dot d x y = if i ≤ t then 1 else 0)
    (hz : dot d x z = if j ≤ t then 1 else 0) :
    dot d x (fun k => y k - z k) = if i ≤ t ∧ t < j then 1 else 0 := by
  have e : dot d x (fun k => y k - z k) + dot d x z = dot d x y := by
    unfold dot
    rw [← addS]
    exact congS fun _ _ => by grind
  split <;> split at hy <;> split at hz <;> grind

/-- Entrywise Sherman-Morrison identity for the precision downdate.
    v=K1, s=1'K1, H v=1 and HK=I. No inverse oracle is used. -/
theorem downdate_inverse (h k v : Nat → α) (b c s e z : α)
    (he : dot n h k = e) (hv : dot n h v = 1)
    (hk : S n k = z) (hs : S n v = s) (hc : c * (1-b*s) = b) :
    dot n (fun i => h i - b) (fun i => k i + c*z*v i) = e := by
  have key : dot n (fun i => h i - b) (fun i => k i + c*z*v i) =
      dot n h k + (c*z) * dot n h v + (-b) * S n k + (-b*c*z) * S n v := by
    unfold dot
    rw [← scale, ← scale, ← scale, ← addS, ← addS, ← addS]
    exact congS fun _ _ => by grind
  rw [key, he, hv, hk, hs]
  grind

theorem downdate_cost (x : Nat → α) (H : Nat → Nat → α) (b : α) (n : Nat) :
    S n (fun i => x i * dot n (fun j => H i j - b) x) =
    S n (fun i => x i * dot n (H i) x) - b * (S n x)^2 := by
  have row (i : Nat) : dot n (fun j => H i j - b) x + b * S n x = dot n (H i) x := by
    unfold dot
    rw [← scale, ← addS]
    exact congS fun _ _ => by grind
  have eq : S n (fun i => x i * dot n (fun j => H i j - b) x) +
      (b * S n x) * S n x = S n (fun i => x i * dot n (H i) x) := by
    rw [← scale, ← addS]
    apply congS
    intro i _
    rw [← row i]
    grind
  grind

def two {β : Type} (x y : β) : Nat → β
  | 0 => x
  | _ => y

def three {β : Type} (x y z : β) : Nat → β
  | 0 => x
  | 1 => y
  | _ => z

def four {β : Type} (x y z w : β) : Nat → β
  | 0 => x
  | 1 => y
  | 2 => z
  | _ => w

def B₂ : Nat → Nat → α := two (three 1 0 1) (three 0 1 1)
def Y₂ : Nat → Nat → α := three (two 2 (-1)) (two (-1) 2) (two 1 1)

theorem frame_two : Frame 2 3 (two 9 9) (three 1 1 4) (Y₂ (α := α)) := by
  intro x
  simp only [S, dot, two, three, Y₂]
  grind

/-- The columns with positive dual mass are middle, left two, right two, full. -/
def B₃ : Nat → Nat → α :=
  three (four 0 1 0 1) (four 1 1 1 1) (four 0 0 1 1)
def Y₃ : Nat → Nat → α :=
  four (three (-2) 5 (-2)) (three 2 3 (-2)) (three (-2) 3 2) (three 2 1 2)

theorem frame_three : Frame 3 4 (three 48 84 48) (four 1 3 3 5) (Y₃ (α := α)) := by
  intro x
  simp only [S, dot, three, four, Y₃]
  grind

section Ordered
variable [LE α] [LT α] [IsLinearOrder α] [LawfulOrderLT α] [OrderedRing α]

omit [CommRing α] [LT α] [IsLinearOrder α] [LawfulOrderLT α] [OrderedRing α] in
private theorem replaceLE {a b x y : α} (h : a ≤ b) (e : a = x) (f : b = y) : x ≤ y := by
  rw [← e, ← f]
  exact h

theorem lower_two {A C : α} (h : Factors 2 3 d B₂ L R)
    (hl : ∀ t, t < 2 → energy d (L t) ≤ A)
    (hr : ∀ w, w < 3 → energy d (R w) ≤ C) (ha : 0 < A) :
    4 ≤ 3 * (A*C) := by
  have hp : ∀ t, t < 2 → 0 ≤ two (9:α) 9 t := by
    intro t ht
    cases t <;> simp only [two] <;> grind
  have hq : ∀ w, w < 3 → 0 ≤ three (1:α) 1 4 w := by
    intro w hw
    match w with
    | 0 | 1 | _+2 => simp only [three]; grind
  have h0 : 0 < A * S 2 (two 9 9) := by
    apply OrderedRing.mul_pos ha
    simp only [S, two]
    grind
  have e := dual_bound h frame_two hp hq hl hr h0
  simp only [score, S, dot, two, three, B₂, Y₂] at e
  have k : (144:α) ≤ 108*(A*C) := by
    exact replaceLE e (by grind) (by grind)
  grind

theorem lower_three {A C : α} (h : Factors 3 4 d B₃ L R)
    (hl : ∀ t, t < 3 → energy d (L t) ≤ A)
    (hr : ∀ w, w < 4 → energy d (R w) ≤ C) (ha : 0 < A) :
    5 ≤ 3 * (A*C) := by
  have hp : ∀ t, t < 3 → 0 ≤ three (48:α) 84 48 t := by
    intro t ht
    match t with
    | 0 | 1 | _+2 => simp only [three]; grind
  have hq : ∀ w, w < 4 → 0 ≤ four (1:α) 3 3 5 w := by
    intro w hw
    match w with
    | 0 | 1 | 2 | _+3 => simp only [four]; grind
  have h0 : 0 < A * S 3 (three 48 84 48) := by
    apply OrderedRing.mul_pos ha
    simp only [S, three]
    grind
  have e := dual_bound h frame_three hp hq hl hr h0
  simp only [score, S, dot, three, four, B₃, Y₃] at e
  have k : (3600:α) ≤ 2160*(A*C) := by
    exact replaceLE e (by grind) (by grind)
  grind
end Ordered

def L₂ : Nat → Nat → Int := two (three 1 1 0) (three 0 1 1)
def R₂ (w i : Nat) : Int := project 2 Y₂ L₂ w i

theorem attain_two :
    (∀ t, t < 2 → energy 3 (L₂ t) = 2) ∧
    (∀ w, w < 3 → energy 3 (R₂ w) = 6) ∧
    (∀ t, t < 2 → ∀ w, w < 3 → dot 3 (L₂ t) (R₂ w) = 3 * B₂ t w) ∧
    (3 * (2*6) = 4 * 3^2 : Prop) := by decide

def L₃ (t i : Nat) : Int :=
  if (three [0,1,2,3] [0,1,4,5] [0,4,6,7] t).contains i then 1 else 0

def weights₃ (w : Nat) : Nat → Int :=
  if w < 4 then Y₃ w else if w = 4 then three 4 (-2) 0 else three 0 (-2) 4

def R₃ (w i : Nat) : Int := project 3 weights₃ L₃ w i
def all₃ (t w : Nat) : Int :=
  if w < 4 then B₃ t w else if w = 4 then three 1 0 0 t else three 0 0 1 t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem attain_three :
    (∀ t, t < 3 → energy 8 (L₃ t) = 4) ∧
    (∀ w, w < 6 → energy 8 (R₃ w) ≤ 60) ∧
    (∀ t, t < 3 → ∀ w, w < 6 → dot 8 (L₃ t) (R₃ w) = 12 * all₃ t w) ∧
    (3 * (4*60) = 5 * 12^2 : Prop) := by decide

/-- Mere polarity of the updates does not halve squared sensitivity.
    Columns of 16R at T=4, first and last, are given explicitly. -/
theorem cancellation_countermodel :
    let x := four (16:Int) 8 6 5
    let y := four (0:Int) 0 0 16
    energy 4 (fun i => x i-y i) > energy 4 x := by decide

/-! ## Interval covariance as an inverse second difference

Here N=T+1 counts endpoints. u is one-based with Dirichlet boundary
values u 0 = u N = 0. The response on an interval is a prefix difference.
-/
def diff (u : Nat → α) (i : Nat) : α := u (i+1) - u i

def response (u : Nat → α) (i j : Nat) : α :=
  S j (fun r => u (r+1)) - S i (fun r => u (r+1))

def intervalGram (N t : Nat) (u : Nat → α) : α :=
  S t fun i => S N (response u i) - S t (response u i)

private theorem subS (n : Nat) (f g : Nat → α) :
    S n (fun i => f i - g i) = S n f - S n g := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih => simp only [S, ih]; grind

private theorem telescope (u : Nat → α) (t : Nat) :
    S t (diff u) = u t - u 0 := by
  induction t with
  | zero => simp only [S]; grind
  | succ t ih =>
    rw [S, ih]
    unfold diff
    grind

private theorem constantS (n : Nat) (x : α) :
    S n (fun _ => x) = (S n unitWeight) * x := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih =>
    rw [S, S, ih]
    unfold unitWeight
    grind

variable {N : Nat} {u : Nat → α} {a : α}

/-- Discrete integration of the Dirichlet eigen-equation on any interval. -/
theorem interval_flux
    (he : ∀ i, i+1 < N → a * u (i+1) = 2*u (i+1) - u i - u (i+2))
    (i j : Nat) (hi : i ≤ N-1) (hj : j ≤ N-1) :
    a * response u i j = diff u i - diff u j := by
  have prefixEq (k : Nat) (hk : k ≤ N-1) :
      a * S k (fun r => u (r+1)) = diff u 0 - diff u k := by
    induction k with
    | zero => simp only [S]; grind
    | succ k ih =>
      have e := he k (by omega)
      have ih' := ih (by omega)
      rw [S]
      unfold diff at *
      grind
  have x := prefixEq i hi
  have y := prefixEq j hj
  unfold response
  grind

private theorem fluxSum
    (he : ∀ i, i+1 < N → a * u (i+1) = 2*u (i+1) - u i - u (i+2))
    (t k : Nat) (ht : t < N) (hk : k ≤ N) :
    a * S t (fun i => S k (response u i)) =
    S k unitWeight * (u t-u 0) - S t unitWeight * (u k-u 0) := by
  rw [← scale]
  calc
    _ = S t (fun i => S k unitWeight * diff u i - (u k-u 0)) := by
      apply congS
      intro i hi
      rw [← scale]
      calc
        _ = S k (fun j => diff u i - diff u j) :=
          congS fun j hj => interval_flux he i j (by omega) (by omega)
        _ = _ := by rw [subS, constantS, telescope]
    _ = _ := by rw [subS, scale, telescope, constantS]

/-- BBᵀ u = (N/a) u in division-free form. -/
theorem green_mode (h0 : u 0 = 0) (hN : u N = 0)
    (he : ∀ i, i+1 < N → a * u (i+1) = 2*u (i+1) - u i - u (i+2))
    (t : Nat) (ht : t < N) :
    a * intervalGram N t u = S N unitWeight * u t := by
  have x := fluxSum he t N ht (by omega)
  have y := fluxSum he t t ht (by omega)
  rw [h0,hN] at x
  rw [h0] at y
  unfold intervalGram
  rw [subS]
  grind

/-! ## All orders of the Toeplitz square-root identity -/
attribute [local instance] Semiring.natCast

def coef (f : Nat → α) (n : Nat) : α :=
  S (n+1) fun i => f i * f (n-i)

private theorem shiftS (f : Nat → α) (n : Nat) :
    S (n+1) f = f 0 + S n (fun i => f (i+1)) := by
  induction n with
  | zero => simp only [S]; grind
  | succ n ih =>
    rw [S, ih]
    simp only [S]
    grind

theorem convolution_step (f : Nat → α)
    (hf : ∀ i : Nat, 2*((i:α)+1)*f (i+1) = (2*(i:α)+1)*f i) (n : Nat) :
    2*((n:α)+1) * coef f (n+1) = 2*((n:α)+1) * coef f n := by
  let g := fun i : Nat => 2*(i:α)*f i*f (n+1-i)
  let h := fun i : Nat => 2*((n+1-i:Nat):α)*f (n+1-i)*f i
  have hg : g 0 = 0 := by unfold g; rw [Semiring.natCast_zero]; grind
  have hh : h (n+1) = 0 := by
    unfold h
    rw [Nat.sub_self, Semiring.natCast_zero]
    grind
  calc
    _ = S (n+2) g + S (n+2) h := by
      unfold coef
      rw [← scale, ← addS]
      apply congS
      intro i hi
      have e : ((n+1-i:Nat):α) + (i:α) = (n:α)+1 := by
        rw [← Semiring.natCast_add, Nat.sub_add_cancel (by omega), Semiring.natCast_succ]
      unfold g h
      grind
    _ = S (n+1) (fun i => g (i+1) + h i) := by
      rw [shiftS g, show S (n+2) h = S (n+1) h + h (n+1) from rfl, hg, hh, addS]
      grind
    _ = _ := by
      unfold coef
      rw [← scale]
      apply congS
      intro i hi
      have e : ((n-i:Nat):α) + (i:α) = (n:α) := by
        rw [← Semiring.natCast_add, Nat.sub_add_cancel (by omega)]
      have x := hf i
      have y := hf (n-i)
      unfold g h
      rw [Nat.succ_sub_succ_eq_sub, show n+1-i = n-i+1 by omega,
        Semiring.natCast_succ, Semiring.natCast_succ]
      grind

variable [LE α] [LT α] [IsLinearOrder α] [LawfulOrderLT α] [OrderedRing α]

theorem sqrt_factorisation_all (f : Nat → α) (f0 : f 0 = 1)
    (hf : ∀ i : Nat, 2*((i:α)+1)*f (i+1) = (2*(i:α)+1)*f i) (n : Nat) :
    coef f n = 1 := by
  induction n with
  | zero => simp only [coef, S, Nat.sub_zero, f0]; grind
  | succ n ih =>
    have e := convolution_step f hf n
    rw [ih] at e
    have hp : (0:α) < (n:α)+1 := by
      clear ih e
      induction n with
      | zero => rw [Semiring.natCast_zero]; grind
      | succ n ih => rw [Semiring.natCast_succ]; grind
    have hp' := OrderedRing.mul_pos (show (0:α) < 2 by grind) hp
    by_cases h : coef f (n+1) < 1
    · have := OrderedRing.mul_lt_mul_of_pos_left h hp'
      grind
    by_cases h' : 1 < coef f (n+1)
    · have := OrderedRing.mul_lt_mul_of_pos_left h' hp'
      grind
    grind

#print axioms frame_energy
#print axioms score_identity
#print axioms dual_bound
#print axioms synth_dot
#print axioms synth_frame
#print axioms mode_score
#print axioms spectral_obstruction
#print axioms suffix_difference
#print axioms downdate_inverse
#print axioms downdate_cost
#print axioms frame_two
#print axioms frame_three
#print axioms lower_two
#print axioms lower_three
#print axioms attain_two
#print axioms attain_three
#print axioms cancellation_countermodel
#print axioms interval_flux
#print axioms green_mode
#print axioms convolution_step
#print axioms sqrt_factorisation_all

end Jubilee.V10.D03
