import Init

/-!
# V5-M26 (Claude 13/21) — Paired-ReLU exact feature-level plasticity and the
# long-horizon Stiefel drift law

Init only. Exact `Rat` arithmetic. No Mathlib, no placeholder proofs, no
custom axiom declarations, no compiler-trusted evaluation, no implementation
overrides. Every `#print axioms` line at the end reports at most `propext`,
`Classical.choice` and `Quot.sound`.

Stage-1 inheritance. The Claude scout (V5-C05) proved exact Gram/Stiefel
conservation for products of orthogonal factors (`gram_invariant`,
`stiefel_conservation`) and recorded two obstructions:

* O1: an orthogonal trunk with ReLU and bias still loses units (κ = 1 is a
  weight-level guarantee only);
* O4: κ = 1 is exact only in exact arithmetic.

This file closes the paired-activation half of O1 and the inexact half of O4.
None of the theorems below appears in v1.0–v4.0 or in the Stage-1 seeds.

* Part A. Paired ReLU φ(a) = (relu a, relu (-a)):
  exact recovery `relu a - relu (-a) = a`, exact energy `relu² a + relu² (-a) = a²`,
  dead set `{0}` (a point) against the plain dead set `{a ≤ 0}` (a half-line).
  Through any isometric trunk the paired feature map conserves squared norm
  and has an exact decoder, so it is injective. On a full-dimensional
  half-space dataset an orthogonal Cayley trunk with plain ReLU and bias has a
  dead unit that SGD freezes for every horizon and every loss; the paired unit
  on the same data, weights and bias stays live and moves. Sharpness: paired
  ReLU does not exclude τ-dormancy for τ > 0 (explicit witness).
* Part B. Drift law. A frame with squared-norm distortion `e` followed by any
  step with distortion `ε` has distortion `(1+e)(1+ε) - 1`, for rectangular
  frames `K → D`. Hence `e_T ≤ (1+e_0)(1+ε)^T - 1`, attained exactly by a
  rectangular 3×2 Stiefel witness. Polar re-orthonormalisation every `N` steps
  is safe for every admissible run if and only if
  `(1+δ)(1+ε)^(N-1) ≤ 1+τ`, with the closed-form sandwich
  `⌊τ/((1+τ)ε)⌋ ≤ M* ≤ ⌊τ/ε⌋` on the largest safe drift length
  `M* = N* - 1`.

The per-step float distortion `ε` is a hypothesis. It is not derived from
IEEE-754 semantics here; `verify.py` measures it.
-/

namespace V5M26

/-! ## Part A.1 Scalar paired ReLU -/

/-- ReLU on exact rationals. -/
def relu (a : Rat) : Rat := if 0 < a then a else 0

/-- ReLU subgradient selector, convention `step 0 = 0`. -/
def step (a : Rat) : Rat := if 0 < a then 1 else 0

theorem relu_nonneg (a : Rat) : 0 ≤ relu a := by
  unfold relu; split <;> grind

/-- Plain ReLU is dead exactly on the closed half-line `a ≤ 0`. -/
theorem plain_dead_iff (a : Rat) : relu a = 0 ↔ a ≤ 0 := by
  unfold relu; split <;> grind

/-- On its dead half-line a plain unit passes no gradient either. -/
theorem plain_slope_dead (a : Rat) (h : a ≤ 0) : relu a = 0 ∧ step a = 0 := by
  unfold relu step; constructor <;> (split <;> grind)

/-- Exact feature recovery: the pair difference is the pre-activation. -/
theorem pair_recover (a : Rat) : relu a - relu (-a) = a := by
  unfold relu; split <;> split <;> grind

/-- The pair sum is `|a|`. -/
theorem pair_abs (a : Rat) : relu a + relu (-a) = (if 0 ≤ a then a else -a) := by
  unfold relu; split <;> split <;> split <;> grind

/-- At most one channel of a pair is active. -/
theorem pair_exclusive (a : Rat) : relu a * relu (-a) = 0 := by
  unfold relu; split <;> split <;> grind

/-- Exact energy: the pair carries the full square of the pre-activation. -/
theorem pair_energy (a : Rat) : relu a * relu a + relu (-a) * relu (-a) = a * a := by
  unfold relu; split <;> split <;> grind

/-- The paired dead set is the single point `0`. -/
theorem pair_dead_iff (a : Rat) : (relu a = 0 ∧ relu (-a) = 0) ↔ a = 0 := by
  unfold relu; split <;> split <;> grind

/-- Every pair is live whenever `a ≠ 0`. -/
theorem pair_live (a : Rat) (h : a ≠ 0) : 0 < relu a + relu (-a) := by
  unfold relu; split <;> split <;> grind

/-- Exactly one channel passes gradient whenever `a ≠ 0`. -/
theorem pair_slope_live (a : Rat) (h : a ≠ 0) : step a + step (-a) = 1 := by
  unfold step; split <;> split <;> grind

/-- Back-propagated signal into the pre-activation of a plain unit. -/
def plainSignal (a δ : Rat) : Rat := step a * δ

/-- Paired unit: `δp` is the upstream signal into `relu a`, `δm` into `relu (-a)`. -/
def pairSignal (a δp δm : Rat) : Rat := step a * δp - step (-a) * δm

theorem plain_signal_dead (a δ : Rat) (h : a ≤ 0) : plainSignal a δ = 0 := by
  unfold plainSignal step; split <;> grind

/-- A paired unit routes the gradient of the live channel, on both sides of 0. -/
theorem pair_signal_routes (a δp δm : Rat) :
    (0 < a → pairSignal a δp δm = δp) ∧ (a < 0 → pairSignal a δp δm = -δm) := by
  unfold pairSignal step
  constructor <;> intro h <;> (split <;> split <;> grind)

/-! ## Part A.2 Vector level: exact decoder, energy conservation, injectivity -/

def pairMap (l : List Rat) : List (Rat × Rat) := l.map (fun a => (relu a, relu (-a)))

def decode (p : List (Rat × Rat)) : List Rat := p.map (fun q => q.1 - q.2)

theorem decode_pairMap (l : List Rat) : decode (pairMap l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [pairMap, decode, List.map_cons, pair_recover, List.cons.injEq, true_and] at ih ⊢
    exact ih

theorem pairMap_injective {l l' : List Rat} (h : pairMap l = pairMap l') : l = l' := by
  have := congrArg decode h
  rwa [decode_pairMap, decode_pairMap] at this

def sumsq : List Rat → Rat
  | [] => 0
  | a :: t => a * a + sumsq t

def pairSq : List (Rat × Rat) → Rat
  | [] => 0
  | p :: t => p.1 * p.1 + p.2 * p.2 + pairSq t

theorem pair_energy_list (l : List Rat) : pairSq (pairMap l) = sumsq l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [pairMap, List.map_cons, pairSq, sumsq] at ih ⊢
    have := pair_energy a
    grind

/-- An isometric trunk (`‖W x‖² = q x`) with a left inverse `Wt` (its
    transpose): square orthogonal or rectangular Stiefel. -/
structure IsoTrunk (V : Type) where
  q : V → Rat
  W : V → List Rat
  Wt : List Rat → V
  iso : ∀ x, sumsq (W x) = q x
  left : ∀ x, Wt (W x) = x

/-- Feature-level energy conservation: `‖φ(W x)‖² = ‖x‖²`. -/
theorem feature_energy {V : Type} (T : IsoTrunk V) (x : V) :
    pairSq (pairMap (T.W x)) = T.q x := by
  rw [pair_energy_list, T.iso]

/-- Exact linear decoder of the paired features: `Wᵀ (φ⁺ - φ⁻) = x`. -/
theorem feature_decoder {V : Type} (T : IsoTrunk V) (x : V) :
    T.Wt (decode (pairMap (T.W x))) = x := by
  rw [decode_pairMap, T.left]

/-- The paired feature map of an isometric trunk is injective. -/
theorem feature_injective {V : Type} (T : IsoTrunk V) {x y : V}
    (h : pairMap (T.W x) = pairMap (T.W y)) : x = y :=
  calc x = T.Wt (decode (pairMap (T.W x))) := (feature_decoder T x).symm
    _ = T.Wt (decode (pairMap (T.W y))) := by rw [h]
    _ = y := feature_decoder T y

theorem pairSq_zero (l : List (Rat × Rat)) (h : ∀ p ∈ l, p = (0, 0)) : pairSq l = 0 := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    have hp := h p (by simp)
    have ht := ih (fun p' hp' => h p' (by simp [hp']))
    subst hp
    simp only [pairSq]
    grind

/-- No silent input: if every paired feature of `x` is zero, then `‖x‖² = 0`. -/
theorem feature_no_collapse {V : Type} (T : IsoTrunk V) (x : V)
    (h : ∀ p ∈ pairMap (T.W x), p = (0, 0)) : T.q x = 0 := by
  rw [← feature_energy T x]
  exact pairSq_zero _ h

/-! ## Part A.3 Dataset-level dead units -/

/-- A plain unit is dead on a dataset when its output is zero on every sample. -/
def DeadPlain {V : Type} (pre : V → Rat) (S : List V) : Prop := ∀ x ∈ S, relu (pre x) = 0

/-- A pair is dead on a dataset when both of its channels are zero on every sample. -/
def DeadPair {V : Type} (pre : V → Rat) (S : List V) : Prop :=
  ∀ x ∈ S, relu (pre x) = 0 ∧ relu (-(pre x)) = 0

/-- Plain death is a half-space condition on the data. -/
theorem deadPlain_iff {V : Type} (pre : V → Rat) (S : List V) :
    DeadPlain pre S ↔ ∀ x ∈ S, pre x ≤ 0 :=
  ⟨fun h x hx => (plain_dead_iff _).1 (h x hx), fun h x hx => (plain_dead_iff _).2 (h x hx)⟩

/-- Paired death is a hyperplane condition on the data. -/
theorem deadPair_iff {V : Type} (pre : V → Rat) (S : List V) :
    DeadPair pre S ↔ ∀ x ∈ S, pre x = 0 :=
  ⟨fun h x hx => (pair_dead_iff _).1 (h x hx), fun h x hx => (pair_dead_iff _).2 (h x hx)⟩

/-- Two samples with different pre-activations keep a pair alive. -/
theorem pair_not_dead_of_two {V : Type} {pre : V → Rat} {S : List V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hne : pre x ≠ pre y) : ¬ DeadPair pre S := by
  intro hd
  have a := (pair_dead_iff (pre x)).1 (hd x hx)
  have b := (pair_dead_iff (pre y)).1 (hd y hy)
  exact hne (by rw [a, b])

/-! ## Part A.4 Concrete Cayley trunk on ℚ²: contrast and countermodels -/

structure V2 where
  x : Rat
  y : Rat

def q2 (v : V2) : Rat := v.x * v.x + v.y * v.y

/-- `Q = (I - A)⁻¹ (I + A)` with `A = [[0, -1/2], [1/2, 0]]`. -/
def rot (v : V2) : List Rat := [3/5 * v.x - 4/5 * v.y, 4/5 * v.x + 3/5 * v.y]

def rotT : List Rat → V2
  | [a, b] => ⟨3/5 * a + 4/5 * b, -(4/5) * a + 3/5 * b⟩
  | _ => ⟨0, 0⟩

/-- `Q` solves the Cayley equation `(I - A) Q = I + A`, entry by entry. -/
theorem cayley_equation :
    ((1 : Rat) * (3/5) + 1/2 * (4/5) = 1 ∧ (1 : Rat) * (-(4/5)) + 1/2 * (3/5) = -(1/2)) ∧
    (-(1/2) * (3/5 : Rat) + 1 * (4/5) = 1/2 ∧ -(1/2) * (-(4/5) : Rat) + 1 * (3/5) = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- The Cayley rotation is an isometric trunk with exact transpose inverse. -/
def cayTrunk : IsoTrunk V2 where
  q := q2
  W := rot
  Wt := rotT
  iso := by intro v; simp only [sumsq, rot, q2]; grind
  left := by intro v; cases v; simp only [rot, rotT, V2.mk.injEq]; constructor <;> grind

/-- Affinely spanning probe set: `0`, `e₁`, `e₂`. -/
def probe3 : List V2 := [⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩]

def det2 (p q r : V2) : Rat := (q.x - p.x) * (r.y - p.y) - (r.x - p.x) * (q.y - p.y)

theorem mem_probe3 {v : V2} (h : v ∈ probe3) : v = ⟨0, 0⟩ ∨ v = ⟨1, 0⟩ ∨ v = ⟨0, 1⟩ := by
  simpa [probe3] using h

/-- Countermodel: orthogonal Cayley trunk, plain ReLU, biases `(-1, -2)`.
    The data lie in a full-dimensional half-space (affinely independent
    probes, unbounded region) and **both** units are dead: 100% dead units. -/
theorem plain_full_death :
    det2 ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ = 1 ∧
    (∀ t : Rat, 0 ≤ t → 3/5 * (-t) - 4/5 * 0 ≤ (1 : Rat) ∧ q2 ⟨-t, 0⟩ = t * t) ∧
    DeadPlain (fun v => 3/5 * v.x - 4/5 * v.y - 1) probe3 ∧
    DeadPlain (fun v => 4/5 * v.x + 3/5 * v.y - 2) probe3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [det2]; grind
  · intro t ht; simp only [q2]; constructor <;> grind
  · intro v hv
    rcases mem_probe3 hv with rfl | rfl | rfl <;> (apply (plain_dead_iff _).2; dsimp only; grind)
  · intro v hv
    rcases mem_probe3 hv with rfl | rfl | rfl <;> (apply (plain_dead_iff _).2; dsimp only; grind)

/-- Positive control: same trunk, same data, paired ReLU, **every** bias:
    0% dead pairs. -/
theorem paired_zero_dead_every_bias (b1 b2 : Rat) :
    ¬ DeadPair (fun v => 3/5 * v.x - 4/5 * v.y + b1) probe3 ∧
    ¬ DeadPair (fun v => 4/5 * v.x + 3/5 * v.y + b2) probe3 := by
  constructor
  · exact pair_not_dead_of_two (x := ⟨0, 0⟩) (y := ⟨1, 0⟩) (by simp [probe3]) (by simp [probe3])
      (by dsimp only; grind)
  · exact pair_not_dead_of_two (x := ⟨0, 0⟩) (y := ⟨1, 0⟩) (by simp [probe3]) (by simp [probe3])
      (by dsimp only; grind)

/-- Plain ReLU without bias already collapses a nonzero input onto `0`
    (not injective); paired features keep its full energy `2`. -/
theorem plain_collapse_witness :
    rot ⟨-7/5, 1/5⟩ = [-1, -1] ∧ (rot ⟨-7/5, 1/5⟩).map relu = (rot ⟨0, 0⟩).map relu ∧
    q2 ⟨-7/5, 1/5⟩ = 2 ∧ pairSq (pairMap (rot ⟨-7/5, 1/5⟩)) = 2 := by
  have h1 : rot ⟨-7/5, 1/5⟩ = [-1, -1] := by
    simp only [rot, List.cons.injEq, and_true]; constructor <;> grind
  have h0 : rot ⟨0, 0⟩ = [0, 0] := by
    simp only [rot, List.cons.injEq, and_true]; constructor <;> grind
  have r1 : relu (-1) = 0 := (plain_dead_iff _).2 (by grind)
  have r0 : relu 0 = 0 := (plain_dead_iff _).2 (by grind)
  have hq : q2 ⟨-7/5, 1/5⟩ = 2 := by simp only [q2]; grind
  refine ⟨h1, ?_, hq, ?_⟩
  · rw [h1, h0]; simp only [List.map_cons, List.map_nil, r1, r0]
  · have := feature_energy cayTrunk ⟨-7/5, 1/5⟩
    simp only [cayTrunk] at this
    rw [this, hq]

/-- Sharpness: paired ReLU does not exclude τ-dormancy for τ > 0. The input
    `(403/500, 74/125)` drives the Cayley trunk to pre-activations
    `(1/100, 1)`; pair 1 is live but its score `1/100` is below
    `τ = 1/40` times the layer mean `101/200`. -/
theorem tau_dormancy_not_excluded :
    rot ⟨403/500, 74/125⟩ = [1/100, 1] ∧
    relu (1/100) + relu (-(1/100)) = 1/100 ∧ relu 1 + relu (-1) = 1 ∧
    0 < relu (1/100) + relu (-(1/100)) ∧
    relu (1/100) + relu (-(1/100)) < 1/40 * ((1/100 + 1) / 2) := by
  have a : relu (1/100) = 1/100 := by unfold relu; grind
  have b : relu (-(1/100)) = 0 := (plain_dead_iff _).2 (by grind)
  have c : relu 1 = 1 := by unfold relu; grind
  have d : relu (-1) = 0 := (plain_dead_iff _).2 (by grind)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [rot, List.cons.injEq, and_true]; constructor <;> grind
  · rw [a, b]; grind
  · rw [c, d]; grind
  · rw [a, b]; grind
  · rw [a, b]; grind

/-! ## Part A.5 Gradient dynamics: plain death is permanent, paired units move -/

structure Unit2 where
  w1 : Rat
  w2 : Rat
  c : Rat

def preU (u : Unit2) (v : V2) : Rat := u.w1 * v.x + u.w2 * v.y + u.c

/-- One SGD step of a plain unit on sample `s.1` with any upstream signal `s.2`. -/
def sgdPlain (η : Rat) (u : Unit2) (s : V2 × Rat) : Unit2 :=
  let g := plainSignal (preU u s.1) s.2
  ⟨u.w1 - η * g * s.1.x, u.w2 - η * g * s.1.y, u.c - η * g⟩

/-- One SGD step of a paired unit with channel signals `(δp, δm)`. -/
def sgdPair (η : Rat) (u : Unit2) (s : V2 × Rat × Rat) : Unit2 :=
  let g := pairSignal (preU u s.1) s.2.1 s.2.2
  ⟨u.w1 - η * g * s.1.x, u.w2 - η * g * s.1.y, u.c - η * g⟩

/-- Permanent plain death: for every learning rate, every stream of samples
    in the dead half-space and every upstream signal (any loss), the plain
    unit's weights and bias never change, at every horizon. -/
theorem plain_frozen_forever (η : Rat) (u : Unit2) (stream : List (V2 × Rat))
    (h : ∀ s ∈ stream, preU u s.1 ≤ 0) : stream.foldl (sgdPlain η) u = u := by
  induction stream with
  | nil => rfl
  | cons s t ih =>
    have hs : sgdPlain η u s = u := by
      have g0 := plain_signal_dead (preU u s.1) s.2 (h s (by simp))
      cases u
      simp only [sgdPlain, g0, Unit2.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> grind
    rw [List.foldl_cons, hs]
    exact ih (fun s' hs' => h s' (by simp [hs']))

/-- A paired unit in the same region (`pre < 0`) still moves its bias under any
    nonzero signal on its negative channel. -/
theorem paired_bias_moves (η : Rat) (u : Unit2) (v : V2) (δp δm : Rat)
    (ha : preU u v < 0) (hη : η ≠ 0) (hm : δm ≠ 0) : (sgdPair η u (v, δp, δm)).c ≠ u.c := by
  have r := (pair_signal_routes (preU u v) δp δm).2 ha
  simp only [sgdPair, r]
  intro h
  have z : η * δm = 0 := by grind
  rcases Rat.mul_eq_zero.1 z with h1 | h1
  · exact hη h1
  · exact hm h1

/-- Realizability witness for Part A: row 1 of the Cayley trunk with bias
    `-1`. The plain unit is frozen for every horizon on every signal stream
    over the probe set; the paired unit moves its bias from `-1` to `-9/10` in
    one step. -/
theorem plasticity_witness (δs : List Rat) :
    (probe3.zip δs).foldl (sgdPlain (1/10)) ⟨3/5, -(4/5), -1⟩ = ⟨3/5, -(4/5), -1⟩ ∧
    (sgdPair (1/10) ⟨3/5, -(4/5), -1⟩ (⟨0, 0⟩, 0, 1)).c = -(9/10) ∧
    preU ⟨3/5, -(4/5), -1⟩ ⟨0, 0⟩ = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply plain_frozen_forever
    intro s hs
    obtain ⟨v, d⟩ := s
    have hv := (List.of_mem_zip hs).1
    rcases mem_probe3 hv with rfl | rfl | rfl <;> (simp only [preU]; grind)
  · have r := (pair_signal_routes (preU ⟨3/5, -(4/5), -1⟩ ⟨0, 0⟩) 0 1).2
      (by simp only [preU]; grind)
    simp only [sgdPair, r]; grind
  · simp only [preU]; grind

/-! ## Part B. Long-horizon Stiefel drift law -/

def rpow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => rpow x n * x

def natR : Nat → Rat
  | 0 => 0
  | n + 1 => natR n + 1

theorem mle {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have := Rat.mul_nonneg hc (show 0 ≤ b - a by grind)
  grind

theorem natR_nonneg (n : Nat) : 0 ≤ natR n := by
  induction n with
  | zero => simp only [natR]; grind
  | succ n ih => simp only [natR]; grind

theorem rpow_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ rpow x n := by
  induction n with
  | zero => simp only [rpow]; grind
  | succ n ih => simp only [rpow]; exact Rat.mul_nonneg ih hx

theorem rpow_ge_one {x : Rat} (hx : 1 ≤ x) (n : Nat) : 1 ≤ rpow x n := by
  induction n with
  | zero => simp only [rpow]; grind
  | succ n ih =>
    have := mle hx (show 0 ≤ rpow x n by grind)
    simp only [rpow]; grind

theorem rpow_mono {x : Rat} (hx : 1 ≤ x) {m n : Nat} (h : m ≤ n) : rpow x m ≤ rpow x n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; grind
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · have i := ih (by omega)
      have g := rpow_ge_one hx n
      have := mle hx (show 0 ≤ rpow x n by grind)
      simp only [rpow]; grind
    · have : m = n + 1 := by omega
      subst this; grind

theorem rpow_one (n : Nat) : rpow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rpow, ih]; grind

/-! ### B.1 Distortion of a rectangular frame `K → D` -/

section Drift
variable {K D : Type}

/-- `W` has squared-norm distortion `e`: every singular value `σ` of `W`
    satisfies `1/(1+e) ≤ σ² ≤ 1+e`. `e = 0` is the Stiefel condition. -/
def Distort (qK : K → Rat) (qD : D → Rat) (W : K → D) (e : Rat) : Prop :=
  ∀ v, qK v ≤ (1 + e) * qD (W v) ∧ qD (W v) ≤ (1 + e) * qK v

theorem isometry_distort_zero (qK : K → Rat) (qD : D → Rat) (W : K → D)
    (h : ∀ v, qD (W v) = qK v) : Distort qK qD W 0 := by
  intro v; have := h v; constructor <;> grind

/-- One step of the drift recursion: distortions compose multiplicatively. -/
theorem distort_step {qK : K → Rat} {qD : D → Rat} {W : K → D} {Q : D → D} {e ε : Rat}
    (hW : Distort qK qD W e) (hQ : Distort qD qD Q ε) (he : 0 ≤ 1 + e) (hε : 0 ≤ 1 + ε) :
    Distort qK qD (fun v => Q (W v)) ((1 + e) * (1 + ε) - 1) := by
  intro v
  obtain ⟨w1, w2⟩ := hW v
  obtain ⟨q1, q2⟩ := hQ (W v)
  have a1 := mle q1 he
  have a2 := mle w2 hε
  dsimp only
  constructor <;> grind

def applyAll : List (D → D) → D → D
  | [] => fun x => x
  | Q :: Qs => fun x => applyAll Qs (Q x)

/-- Horizon law: after `T` steps of distortion `ε` a frame of distortion `e`
    has distortion `(1+e)(1+ε)^T - 1`, for rectangular frames. -/
theorem drift_horizon {qK : K → Rat} {qD : D → Rat} {ε : Rat} (hε : 0 ≤ ε) (Qs : List (D → D))
    (hQ : ∀ Q ∈ Qs, Distort qD qD Q ε) :
    ∀ (W : K → D) (e : Rat), Distort qK qD W e → 0 ≤ 1 + e →
      Distort qK qD (fun v => applyAll Qs (W v)) ((1 + e) * rpow (1 + ε) Qs.length - 1) := by
  induction Qs with
  | nil =>
    intro W e hW _ v
    simp only [applyAll, List.length_nil, rpow]
    have := hW v
    constructor <;> grind
  | cons Q Qs ih =>
    intro W e hW he
    have hstep := distort_step hW (hQ Q (by simp)) he (by grind)
    have hne : 0 ≤ 1 + ((1 + e) * (1 + ε) - 1) := by
      have := Rat.mul_nonneg he (show 0 ≤ 1 + ε by grind)
      grind
    have ih' := ih (fun Q' hQ' => hQ Q' (by simp [hQ'])) (fun v => Q (W v))
      ((1 + e) * (1 + ε) - 1) hstep hne
    intro v
    have := ih' v
    simp only [applyAll, List.length_cons, rpow] at this ⊢
    constructor <;> grind

/-- Stiefel drift law: an exact Stiefel frame driven by `T` steps of
    distortion `ε` has distortion at most `(1+ε)^T - 1`. -/
theorem stiefel_drift_law {qK : K → Rat} {qD : D → Rat} (S : K → D) (hS : ∀ v, qD (S v) = qK v)
    {ε : Rat} (hε : 0 ≤ ε) (Qs : List (D → D)) (hQ : ∀ Q ∈ Qs, Distort qD qD Q ε) :
    Distort qK qD (fun v => applyAll Qs (S v)) (rpow (1 + ε) Qs.length - 1) := by
  have h := drift_horizon (qK := qK) hε Qs hQ S 0 (isometry_distort_zero qK qD S hS) (by grind)
  intro v
  have := h v
  constructor <;> grind

end Drift

/-! ### B.2 The scalar recursion and its closed-form sandwich -/

/-- `e_{T+1} ≤ (1 + e_T)(1 + ε) - 1` for all `T` gives
    `e_T ≤ (1 + e_0)(1 + ε)^T - 1` for all `T`. -/
theorem drift_recursion (e : Nat → Rat) (ε : Rat) (hε : 0 ≤ 1 + ε)
    (h : ∀ T, e (T + 1) ≤ (1 + e T) * (1 + ε) - 1) :
    ∀ T, e T ≤ (1 + e 0) * rpow (1 + ε) T - 1 := by
  intro T
  induction T with
  | zero => simp only [rpow]; grind
  | succ n ih =>
    have m := mle (show 1 + e n ≤ (1 + e 0) * rpow (1 + ε) n by grind) hε
    have := h n
    simp only [rpow]; grind

/-- Bernoulli lower bound: `(1+ε)^T ≥ 1 + Tε`. -/
theorem bernoulli {ε : Rat} (hε : 0 ≤ ε) (T : Nat) : 1 + natR T * ε ≤ rpow (1 + ε) T := by
  induction T with
  | zero => simp only [natR, rpow]; grind
  | succ n ih =>
    have m := mle ih (show 0 ≤ 1 + ε by grind)
    have q := Rat.mul_nonneg (natR_nonneg n) (Rat.mul_nonneg hε hε)
    simp only [natR, rpow]; grind

/-- Product upper bound: `(1+ε)^T (1 - Tε) ≤ 1` for every `T` (no smallness needed). -/
theorem rpow_upper {ε : Rat} (hε : 0 ≤ ε) (T : Nat) : rpow (1 + ε) T * (1 - natR T * ε) ≤ 1 := by
  induction T with
  | zero => simp only [natR, rpow]; grind
  | succ n ih =>
    have p := rpow_nonneg (show 0 ≤ 1 + ε by grind) n
    have q : (1 + ε) * (1 - (natR n + 1) * ε) ≤ 1 - natR n * ε := by
      have := Rat.mul_nonneg (natR_nonneg n) (Rat.mul_nonneg hε hε)
      have := Rat.mul_nonneg hε hε
      grind
    have m := mle q p
    simp only [natR, rpow]; grind

/-- Sufficient drift length: `M ε (1+τ) ≤ τ` forces `(1+ε)^M ≤ 1 + τ`. -/
theorem period_sufficient {ε τ : Rat} (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (M : Nat)
    (hM : natR M * ε * (1 + τ) ≤ τ) : rpow (1 + ε) M ≤ 1 + τ := by
  have u := rpow_upper hε M
  have p := rpow_nonneg (show 0 ≤ 1 + ε by grind) M
  have m := mle u (show 0 ≤ 1 + τ by grind)
  have k : 1 ≤ (1 - natR M * ε) * (1 + τ) := by grind
  have m2 := mle k p
  grind

/-- Necessary drift length: `M ε > τ` forces `(1+ε)^M > 1 + τ`. -/
theorem period_necessary {ε τ : Rat} (hε : 0 ≤ ε) (M : Nat) (hM : τ < natR M * ε) :
    1 + τ < rpow (1 + ε) M := by
  have := bernoulli hε M
  grind

/-! ### B.3 Polar re-orthonormalisation schedule: exact period -/

/-- Steps since the last polar re-orthonormalisation, period `N`. -/
def phase (N : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => if phase N t + 1 = N then 0 else phase N t + 1

theorem phase_succ_of_ne {N t : Nat} (h : phase N (t + 1) ≠ 0) :
    phase N (t + 1) = phase N t + 1 := by
  by_cases c : phase N t + 1 = N <;> simp [phase, c] at h ⊢

theorem phase_lt {N : Nat} (hN : 0 < N) : ∀ t, phase N t < N := by
  intro t
  induction t with
  | zero => simp only [phase]; omega
  | succ t ih => simp only [phase]; split <;> omega

theorem phase_id {N : Nat} : ∀ t, t < N → phase N t = t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    simp only [phase]
    rw [ih (by omega)]
    split <;> omega

/-- Admissible runs: start within `δ`, polar resets to within `δ`, and
    between resets every Cayley step obeys the drift recursion. -/
def ReorthRun (N : Nat) (δ ε : Rat) (e : Nat → Rat) : Prop :=
  e 0 ≤ δ ∧ (∀ t, phase N (t + 1) = 0 → e (t + 1) ≤ δ) ∧
  (∀ t, phase N (t + 1) ≠ 0 → e (t + 1) ≤ (1 + e t) * (1 + ε) - 1)

/-- Envelope of every admissible run, at every horizon. -/
theorem reorth_envelope {N : Nat} {δ ε : Rat} (hε : 0 ≤ 1 + ε) {e : Nat → Rat}
    (h : ReorthRun N δ ε e) : ∀ t, e t ≤ (1 + δ) * rpow (1 + ε) (phase N t) - 1 := by
  obtain ⟨h0, hr, hs⟩ := h
  intro t
  induction t with
  | zero => simp only [phase, rpow]; grind
  | succ t ih =>
    by_cases c : phase N (t + 1) = 0
    · rw [c]; have := hr t c; simp only [rpow]; grind
    · rw [phase_succ_of_ne c]
      have m := mle (show 1 + e t ≤ (1 + δ) * rpow (1 + ε) (phase N t) by grind) hε
      have := hs t c
      simp only [rpow]; grind

/-- The run that meets the recursion with equality. -/
def worstRun (N : Nat) (δ ε : Rat) (t : Nat) : Rat := (1 + δ) * rpow (1 + ε) (phase N t) - 1

theorem worstRun_is_run (N : Nat) (δ ε : Rat) : ReorthRun N δ ε (worstRun N δ ε) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [worstRun, phase, rpow]; grind
  · intro t c; simp only [worstRun]; rw [c]; simp only [rpow]; grind
  · intro t c; simp only [worstRun]; rw [phase_succ_of_ne c]; simp only [rpow]; grind

/-- Exact period law: polar re-orthonormalisation every `N` steps keeps every
    admissible run within `τ` at every horizon **iff**
    `(1+δ)(1+ε)^(N-1) ≤ 1+τ`. The bound is attained by `worstRun`. -/
theorem reorth_exact_period {N : Nat} (hN : 0 < N) {δ ε τ : Rat} (hε : 0 ≤ ε) (hδ : 0 ≤ 1 + δ) :
    (∀ e, ReorthRun N δ ε e → ∀ t, e t ≤ τ) ↔ (1 + δ) * rpow (1 + ε) (N - 1) ≤ 1 + τ := by
  constructor
  · intro H
    have := H _ (worstRun_is_run N δ ε) (N - 1)
    simp only [worstRun] at this
    rw [phase_id (N - 1) (by omega)] at this
    grind
  · intro H e he t
    have env := reorth_envelope (show 0 ≤ 1 + ε by grind) he t
    have lt := phase_lt hN t
    have mono := rpow_mono (show 1 ≤ 1 + ε by grind) (show phase N t ≤ N - 1 by omega)
    have m := mle mono hδ
    grind

/-- Closed-form period, sufficient side (exact resets, `δ = 0`). -/
theorem reorth_period_closed_form {N : Nat} (hN : 0 < N) {ε τ : Rat} (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hM : natR (N - 1) * ε * (1 + τ) ≤ τ) : ∀ e, ReorthRun N 0 ε e → ∀ t, e t ≤ τ := by
  have s := period_sufficient hε hτ (N - 1) hM
  exact (reorth_exact_period hN hε (by grind)).2 (by grind)

/-- Closed-form period, necessary side: if `(N-1) ε > τ` some admissible run
    leaves the tolerance. -/
theorem reorth_period_too_long {N : Nat} (hN : 0 < N) {ε τ : Rat} (hε : 0 ≤ ε)
    (hM : τ < natR (N - 1) * ε) : ¬ (∀ e, ReorthRun N 0 ε e → ∀ t, e t ≤ τ) := by
  intro H
  have := (reorth_exact_period hN hε (by grind)).1 H
  have := period_necessary hε (N - 1) hM
  grind

/-! ### B.4 Realizability: rectangular 3×2 Stiefel witnesses -/

structure V3 where
  x : Rat
  y : Rat
  z : Rat

def q3 (v : V3) : Rat := v.x * v.x + v.y * v.y + v.z * v.z

/-- Rectangular 3×2 Stiefel frame with columns `(3/5, 4/5, 0)` and `(0, 0, 1)`. -/
def frame (v : V2) : V3 := ⟨3/5 * v.x, 4/5 * v.x, v.y⟩

theorem frame_stiefel (v : V2) : q3 (frame v) = q2 v := by
  simp only [q3, frame, q2]; grind

/-- `Wᵀ W = I₂` entrywise for `frame`. -/
theorem frame_gram :
    (3/5 : Rat) * (3/5) + 4/5 * (4/5) + 0 * 0 = 1 ∧ (3/5 : Rat) * 0 + 4/5 * 0 + 0 * 1 = 0 ∧
    (0 : Rat) * 0 + 0 * 0 + 1 * 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Exact Cayley step on ℚ³ (the 2×2 rotation on the first two axes). -/
def cay3 (v : V3) : V3 := ⟨3/5 * v.x - 4/5 * v.y, 4/5 * v.x + 3/5 * v.y, v.z⟩

/-- Uniform scaling step: the extremal per-step distortion. -/
def scale (a : Rat) (v : V3) : V3 := ⟨a * v.x, a * v.y, a * v.z⟩

theorem sq_nonneg' (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem q3_nonneg (v : V3) : 0 ≤ q3 v := by
  have := sq_nonneg' v.x; have := sq_nonneg' v.y; have := sq_nonneg' v.z
  simp only [q3]; grind

theorem q3_scale (a : Rat) (v : V3) : q3 (scale a v) = a * a * q3 v := by
  simp only [q3, scale]; grind

theorem cay3_distort : Distort q3 q3 cay3 0 :=
  isometry_distort_zero q3 q3 cay3 (by intro v; simp only [q3, cay3]; grind)

theorem scale_distort (a : Rat) (ha : 1 ≤ a) : Distort q3 q3 (scale a) (a * a - 1) := by
  intro v
  have hq := q3_nonneg v
  have aa : 1 ≤ a * a := by have := mle ha (show 0 ≤ a by grind); grind
  have a4 : 1 ≤ a * a * (a * a) := by have := mle aa (show 0 ≤ a * a by grind); grind
  have m := mle a4 hq
  rw [q3_scale]
  constructor <;> grind

theorem applyAll_scale (a : Rat) (T : Nat) :
    ∀ w : V3, applyAll (List.replicate T (scale a)) w = scale (rpow a T) w := by
  induction T with
  | zero => intro w; cases w; simp only [List.replicate, applyAll, scale, rpow, V3.mk.injEq]; grind
  | succ n ih =>
    intro w
    simp only [List.replicate_succ, applyAll]
    rw [ih]
    cases w
    simp only [scale, rpow, V3.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The drift law is attained: `T` scaling steps of distortion `ε = a² - 1`
    take the Stiefel frame to squared norm exactly `(1+ε)^T ‖v‖²`. -/
theorem drift_law_attained (a : Rat) (T : Nat) (v : V2) :
    q3 (applyAll (List.replicate T (scale a)) (frame v)) = rpow (a * a) T * q2 v := by
  rw [applyAll_scale, q3_scale, frame_stiefel]
  have h : ∀ n : Nat, rpow a n * rpow a n = rpow (a * a) n := by
    intro n
    induction n with
    | zero => simp only [rpow]; grind
    | succ n ih => simp only [rpow]; rw [← ih]; grind
  rw [h]

/-- Polar decomposition witness: the drifted frame is `S ∘ (c I)` with
    `c = a^T`, so its polar factor is the exact Stiefel frame `S` and
    re-orthonormalisation restores distortion `0` exactly. -/
theorem polar_restores (a : Rat) (ha : 1 ≤ a) (T : Nat) (v : V2) :
    applyAll (List.replicate T (scale a)) (frame v) = frame ⟨rpow a T * v.x, rpow a T * v.y⟩ ∧
    scale (rpow a T)⁻¹ (applyAll (List.replicate T (scale a)) (frame v)) = frame v := by
  have c1 : 1 ≤ rpow a T := rpow_ge_one ha T
  have c0 : rpow a T ≠ 0 := by grind
  rw [applyAll_scale]
  constructor
  · simp only [scale, frame, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind
  · simp only [scale, frame, V3.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Joint realizability of every Part B hypothesis on a non-degenerate
    rectangular instance: an exact 3×2 Stiefel frame, an exact Cayley step
    (`ε = 0`, zero drift forever), a strictly distorting step
    (`ε = 201/10000`), the horizon law for every `T`, and its attainment. -/
theorem drift_realizability (T : Nat) :
    (∀ v, q3 (frame v) = q2 v) ∧
    Distort q2 q3 (fun v => applyAll (List.replicate T cay3) (frame v)) 0 ∧
    Distort q3 q3 (scale (101/100)) (201/10000) ∧
    Distort q2 q3 (fun v => applyAll (List.replicate T (scale (101/100))) (frame v))
      (rpow (1 + 201/10000) T - 1) ∧
    q3 (applyAll (List.replicate T (scale (101/100))) (frame ⟨1, 0⟩)) = rpow (1 + 201/10000) T := by
  have hs := scale_distort (101/100) (by grind)
  have e : (101/100 : Rat) * (101/100) - 1 = 201/10000 := by grind
  rw [e] at hs
  refine ⟨frame_stiefel, ?_, hs, ?_, ?_⟩
  · have h := stiefel_drift_law frame frame_stiefel (show (0 : Rat) ≤ 0 by grind)
      (List.replicate T cay3) (fun Q hQ => by rw [List.eq_of_mem_replicate hQ]; exact cay3_distort)
    rw [List.length_replicate] at h
    have r : (1 : Rat) + 0 = 1 := by grind
    rw [r, rpow_one] at h
    intro v; have := h v; constructor <;> grind
  · have h := stiefel_drift_law frame frame_stiefel (show (0 : Rat) ≤ 201/10000 by grind)
      (List.replicate T (scale (101/100))) (fun Q hQ => by rw [List.eq_of_mem_replicate hQ]; exact hs)
    rw [List.length_replicate] at h
    exact h
  · rw [drift_law_attained]
    have r : (101/100 : Rat) * (101/100) = 1 + 201/10000 := by grind
    rw [r]; simp only [q2]; grind

/-- Exact period witness: `ε = 201/10000`, `τ = 1/10`, exact polar (`δ = 0`).
    The largest safe drift length is `M* = 4`: period `N = 5` is safe for
    every admissible run, period `N = 6` is not. The closed-form sandwich
    `⌊τ/((1+τ)ε)⌋ = 4 ≤ M* ≤ ⌊τ/ε⌋ = 4` is tight here. -/
theorem exact_period_witness :
    rpow (1 + 201/10000) 4 ≤ 1 + 1/10 ∧ 1 + 1/10 < rpow (1 + 201/10000) 5 ∧
    (∀ e, ReorthRun 5 0 (201/10000) e → ∀ t, e t ≤ 1/10) ∧
    ¬ (∀ e, ReorthRun 6 0 (201/10000) e → ∀ t, e t ≤ 1/10) ∧
    natR 4 * (201/10000) * (1 + 1/10) ≤ 1/10 ∧ 1/10 < natR 5 * (201/10000) := by
  have p4 : rpow (1 + 201/10000) 4 ≤ 1 + 1/10 := by simp only [rpow]; grind
  have p5 : 1 + 1/10 < rpow (1 + 201/10000) 5 := by simp only [rpow]; grind
  refine ⟨p4, p5, ?_, ?_, ?_, ?_⟩
  · exact (reorth_exact_period (N := 5) (by omega) (by grind) (by grind)).2
      (show (1 + 0) * rpow (1 + 201/10000) 4 ≤ 1 + 1/10 by grind)
  · intro H
    have := (reorth_exact_period (N := 6) (by omega) (show (0 : Rat) ≤ 201/10000 by grind)
      (show (0 : Rat) ≤ 1 + 0 by grind)).1 H
    have q : (1 + 0) * rpow (1 + 201/10000) 5 ≤ 1 + 1/10 := this
    grind
  · simp only [natR]; grind
  · simp only [natR]; grind

end V5M26

#print axioms V5M26.pair_recover
#print axioms V5M26.pair_energy
#print axioms V5M26.pair_dead_iff
#print axioms V5M26.pair_live
#print axioms V5M26.pair_slope_live
#print axioms V5M26.pair_signal_routes
#print axioms V5M26.decode_pairMap
#print axioms V5M26.pairMap_injective
#print axioms V5M26.pair_energy_list
#print axioms V5M26.feature_energy
#print axioms V5M26.feature_decoder
#print axioms V5M26.feature_injective
#print axioms V5M26.feature_no_collapse
#print axioms V5M26.deadPlain_iff
#print axioms V5M26.deadPair_iff
#print axioms V5M26.pair_not_dead_of_two
#print axioms V5M26.cayley_equation
#print axioms V5M26.plain_full_death
#print axioms V5M26.paired_zero_dead_every_bias
#print axioms V5M26.plain_collapse_witness
#print axioms V5M26.tau_dormancy_not_excluded
#print axioms V5M26.plain_frozen_forever
#print axioms V5M26.paired_bias_moves
#print axioms V5M26.plasticity_witness
#print axioms V5M26.distort_step
#print axioms V5M26.drift_horizon
#print axioms V5M26.stiefel_drift_law
#print axioms V5M26.drift_recursion
#print axioms V5M26.bernoulli
#print axioms V5M26.rpow_upper
#print axioms V5M26.period_sufficient
#print axioms V5M26.period_necessary
#print axioms V5M26.reorth_envelope
#print axioms V5M26.worstRun_is_run
#print axioms V5M26.reorth_exact_period
#print axioms V5M26.reorth_period_closed_form
#print axioms V5M26.reorth_period_too_long
#print axioms V5M26.scale_distort
#print axioms V5M26.drift_law_attained
#print axioms V5M26.polar_restores
#print axioms V5M26.drift_realizability
#print axioms V5M26.exact_period_witness
