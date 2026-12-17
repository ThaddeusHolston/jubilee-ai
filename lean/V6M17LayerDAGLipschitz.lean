import Mathlib

/-!
# V6-M17 (Claude 09/18, Wall 3) -- Layer-Ordered Non-Linear Lipschitz Propagation Bracket

Lean 4.36.0 + Mathlib, `-DwarningAsError=true`, `autoImplicit false`, zero `sorry`/`admit`,
zero custom axioms, zero `native_decide`, zero `implemented_by`.

Stage-1 (V6-C03, V6-A03) proved the Wall-3 cascade algebra on an *additive* register
(`stream = h0 + sum delta`).  V6-C03 dossier sec. 4.2 flagged the open problem this miner closes:
a deposit injected at layer `l` passes through later frozen blocks **non-linearly**, so the
additive theory does not transfer.  Here the residual stream obeys

    h (n+1) = h n + f n (h n) + D n (h n)          (pre-norm residual block + in-pass deposit)

with arbitrary non-linear residual branches `f n`.  Results:

* `lipschitz_propagation_bracket` -- exact two-sided bracket `loE <= |hot - cold| <= upE` for any
  two trajectories, with trajectory-local Lipschitz constants.  `upE` is literally the engine's
  `neurogenesis.radii` tube recurrence `(1 + n*l) r + b`.
* `upper_attained`, `lower_attained`, `step_bracket_attained` -- both envelope ends are attained
  (Upper == Lower over the admissible class), by scalar blocks `f = +L x` and `f = -L x`.
* `propagation_drift` -- the hot-cold gap stays within `upE - sum delta` of the injected deposits.
* `gate_stable`, `gate_threshold_sharp` -- a downstream gate with Lipschitz reader `G` keeps its
  decision iff `G * U < margin` (exact iff over the admissible class).
* `cascade_upper`, `cascade_fired_eq`, `cascade_lower`, `cascade_survives` -- gated in-pass cascades
  (skills fire inside one forward pass and deposit into later layers): with certified margins, the
  hot run (writer `j` live) and the cold run (`j` excised) fire identical sets of all other skills,
  the gap is bracketed by the single-spike envelopes, and the pheromone provably survives every
  later layer when residual branches are strict contractions.
* `prefix_exact_any_blocks`, `silent_writer_exact` -- `Hot == Cold` exactly (any blocks, no
  Lipschitz) before the writer's layer, and everywhere if the writer stays silent.
* `margin_strictness_necessary`, `unit_block_annihilates`, `norm_survives_readout_erased` --
  countermodels: margin equality breaks the bracket; an `L = 1` block erases a deposit; norm
  survival does not imply survival along a fixed readout direction.
* RMSNorm (`rms k e x = x / sqrt(k |x|^2 + e)`, `k = 1/d`):  with `e = 0` a mid-layer deposit is
  erased by downstream normalization **iff** `h + D` is a positive multiple of `h`
  (`pheromone_survives_iff_eps0`); with `e > 0` RMSNorm is injective so every nonzero deposit
  survives (`pheromone_survives_eps_pos`), and `e = 0` RMSNorm is not Lipschitz at all
  (`rms_eps0_not_lipschitz`).
* `inpass_hops_le_layers` -- an in-pass chain of `n` hops needs `n + 1` distinct injection layers.

Scope: statements are about real-arithmetic residual dynamics.  Floating-point rounding, the
actual Lipschitz constants of Qwen2.5-7B blocks, and any live model behaviour are NOT claimed.
-/

set_option autoImplicit false

noncomputable section

namespace JubileeV6.M17

open Finset
open scoped BigOperators

/-! ## 0. Lipschitz vocabulary and the one-block bracket -/

section Basic

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- `f` is `L`-Lipschitz, with an explicit real constant. -/
def Lip (L : ℝ) (f : E → F) : Prop := ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖

/-- Constants compose: a pre-norm branch `F (N x)` has constant `Lip F * Lip N`. -/
theorem Lip.comp {L M : ℝ} {f : E → F} {g : F → G} (hf : Lip L f) (hg : Lip M g)
    (hM : 0 ≤ M) : Lip (M * L) (g ∘ f) := by
  intro x y
  calc ‖g (f x) - g (f y)‖ ≤ M * ‖f x - f y‖ := hg _ _
    _ ≤ M * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hf x y) hM
    _ = M * L * ‖x - y‖ := by ring

theorem upper_step (u v w : E) {L : ℝ} (hv : ‖v‖ ≤ L * ‖u‖) :
    ‖u + v + w‖ ≤ (1 + L) * ‖u‖ + ‖w‖ := by
  have r1 := norm_add_le (u + v) w
  have r2 := norm_add_le u v
  nlinarith

theorem lower_step (u v w : E) {L : ℝ} (hv : ‖v‖ ≤ L * ‖u‖) :
    (1 - L) * ‖u‖ - ‖w‖ ≤ ‖u + v + w‖ ∧ ‖w‖ - (1 + L) * ‖u‖ ≤ ‖u + v + w‖ := by
  have r1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have r2 : ‖u‖ ≤ ‖u + v‖ + ‖v‖ := by
    have := norm_sub_le (u + v) v
    rwa [add_sub_cancel_right] at this
  have r3 : ‖u + v‖ ≤ ‖u + v + w‖ + ‖w‖ := by
    have := norm_sub_le (u + v + w) w
    rwa [add_sub_cancel_right] at this
  have r4 : ‖w‖ ≤ ‖u + v + w‖ + ‖u + v‖ := by
    have := norm_sub_le (u + v + w) (u + v)
    rwa [add_sub_cancel_left] at this
  constructor <;> nlinarith

/-- One residual block expands a gap by at most `1 + L`. -/
theorem step_upper {L : ℝ} {f : E → E} (x y : E) (hf : ‖f x - f y‖ ≤ L * ‖x - y‖) :
    ‖(x + f x) - (y + f y)‖ ≤ (1 + L) * ‖x - y‖ := by
  have e : (x + f x) - (y + f y) = (x - y) + (f x - f y) + 0 := by abel
  rw [e]
  have := upper_step (x - y) (f x - f y) (0 : E) hf
  rw [norm_zero, add_zero ((1 + L) * ‖x - y‖)] at this
  exact this

/-- One residual block contracts a gap by at most `1 - L`. -/
theorem step_lower {L : ℝ} {f : E → E} (x y : E) (hf : ‖f x - f y‖ ≤ L * ‖x - y‖) :
    (1 - L) * ‖x - y‖ ≤ ‖(x + f x) - (y + f y)‖ := by
  have e : (x + f x) - (y + f y) = (x - y) + (f x - f y) + 0 := by abel
  rw [e]
  have := (lower_step (x - y) (f x - f y) (0 : E) hf).1
  rw [norm_zero, sub_zero] at this
  exact this

theorem sub3 (a b c a' b' c' : E) :
    (a + b + c) - (a' + b' + c') = (a - a') + (b - b') + (c - c') := by abel

end Basic

theorem lip_scalar (c : ℝ) : Lip |c| (fun x : ℝ => c * x) := by
  intro x y
  show ‖c * x - c * y‖ ≤ |c| * ‖x - y‖
  exact le_of_eq (by rw [← mul_sub, norm_mul, Real.norm_eq_abs c])

/-- **Sharpness of the one-block bracket.** `f = +L x` attains `1 + L`, `f = -L x` attains `1 - L`. -/
theorem step_bracket_attained (L x y : ℝ) (hL : 0 ≤ L) (hL1 : L ≤ 1) :
    ‖(x + L * x) - (y + L * y)‖ = (1 + L) * ‖x - y‖ ∧
    ‖(x + (-L) * x) - (y + (-L) * y)‖ = (1 - L) * ‖x - y‖ := by
  constructor
  · rw [show (x + L * x) - (y + L * y) = (1 + L) * (x - y) by ring, norm_mul,
      Real.norm_of_nonneg (by linarith)]
  · rw [show (x + (-L) * x) - (y + (-L) * y) = (1 - L) * (x - y) by ring, norm_mul,
      Real.norm_of_nonneg (by linarith)]

/-- **Contraction threshold is sharp.** The `1`-Lipschitz residual branch `f = -x` erases any
gap in one layer, so survival guarantees need `L < 1`. -/
theorem unit_block_annihilates (x y : ℝ) :
    Lip |(-1 : ℝ)| (fun z : ℝ => (-1) * z) ∧ (x + (-1) * x) - (y + (-1) * y) = 0 :=
  ⟨lip_scalar (-1), by ring⟩

/-! ## 1. Propagation envelopes (exactly the engine's `radii` recurrence) -/

/-- Upper envelope: `U 0 = u0`, `U (n+1) = (1 + L n) * U n + delta n`. -/
def upE (L δ : ℕ → ℝ) (u0 : ℝ) : ℕ → ℝ
  | 0 => u0
  | n + 1 => (1 + L n) * upE L δ u0 n + δ n

/-- Lower envelope. -/
def loE (L δ : ℕ → ℝ) (u0 : ℝ) : ℕ → ℝ
  | 0 => u0
  | n + 1 => max 0 (max ((1 - L n) * loE L δ u0 n - δ n) (δ n - (1 + L n) * upE L δ u0 n))

theorem upE_zero (L δ : ℕ → ℝ) (u0 : ℝ) : upE L δ u0 0 = u0 := rfl
theorem upE_succ (L δ : ℕ → ℝ) (u0 : ℝ) (n : ℕ) :
    upE L δ u0 (n + 1) = (1 + L n) * upE L δ u0 n + δ n := rfl
theorem loE_zero (L δ : ℕ → ℝ) (u0 : ℝ) : loE L δ u0 0 = u0 := rfl
theorem loE_succ (L δ : ℕ → ℝ) (u0 : ℝ) (n : ℕ) :
    loE L δ u0 (n + 1) =
      max 0 (max ((1 - L n) * loE L δ u0 n - δ n) (δ n - (1 + L n) * upE L δ u0 n)) := rfl

theorem upE_nonneg {L δ : ℕ → ℝ} {u0 : ℝ} (hL : ∀ n, 0 ≤ L n) (hδ : ∀ n, 0 ≤ δ n)
    (hu : 0 ≤ u0) : ∀ n, 0 ≤ upE L δ u0 n
  | 0 => hu
  | n + 1 => by
      rw [upE_succ]
      have h0 := upE_nonneg hL hδ hu n
      have h1 : 0 ≤ 1 + L n := by linarith [hL n]
      nlinarith [mul_nonneg h1 h0, hδ n]

theorem loE_nonneg (L δ : ℕ → ℝ) {u0 : ℝ} (hu : 0 ≤ u0) : ∀ n, 0 ≤ loE L δ u0 n
  | 0 => hu
  | n + 1 => by rw [loE_succ]; exact le_max_left _ _

section Traj

variable {E : Type*} [NormedAddCommGroup E]

/-- `x` is a residual trajectory with branches `f` and injected deposits `a`. -/
def IsTraj (f : ℕ → E → E) (a : ℕ → E) (x : ℕ → E) : Prop :=
  ∀ n, x (n + 1) = x n + f n (x n) + a n

theorem traj_diff {f : ℕ → E → E} {a b x y : ℕ → E} (hx : IsTraj f a x) (hy : IsTraj f b y)
    (n : ℕ) : x (n + 1) - y (n + 1) = (x n - y n) + (f n (x n) - f n (y n)) + (a n - b n) := by
  rw [hx n, hy n]; abel

/-- **Upper propagation bound** (trajectory-local Lipschitz constants suffice). -/
theorem propagation_upper {f : ℕ → E → E} {L δ : ℕ → ℝ} {u0 : ℝ} {a b x y : ℕ → E}
    (hL : ∀ n, 0 ≤ L n) (hx : IsTraj f a x) (hy : IsTraj f b y)
    (hloc : ∀ n, ‖f n (x n) - f n (y n)‖ ≤ L n * ‖x n - y n‖)
    (hδ : ∀ n, ‖a n - b n‖ ≤ δ n) (hu0 : ‖x 0 - y 0‖ ≤ u0) :
    ∀ n, ‖x n - y n‖ ≤ upE L δ u0 n := by
  intro n
  induction n with
  | zero => rw [upE_zero]; exact hu0
  | succ n ih =>
    rw [traj_diff hx hy n, upE_succ]
    have s := upper_step (x n - y n) (f n (x n) - f n (y n)) (a n - b n) (hloc n)
    have h4 : 0 ≤ 1 + L n := by linarith [hL n]
    have h5 := mul_le_mul_of_nonneg_left ih h4
    have h6 := hδ n
    linarith

/-- **Lower propagation bound** (needs `L n <= 1`; exact deposit gaps). -/
theorem propagation_lower {f : ℕ → E → E} {L δ : ℕ → ℝ} {u0 : ℝ} {a b x y : ℕ → E}
    (hL : ∀ n, 0 ≤ L n) (hL1 : ∀ n, L n ≤ 1) (hx : IsTraj f a x) (hy : IsTraj f b y)
    (hloc : ∀ n, ‖f n (x n) - f n (y n)‖ ≤ L n * ‖x n - y n‖)
    (hδ : ∀ n, δ n = ‖a n - b n‖) (hu0 : u0 = ‖x 0 - y 0‖) :
    ∀ n, loE L δ u0 n ≤ ‖x n - y n‖ := by
  have hup := propagation_upper hL hx hy hloc (fun n => (hδ n).ge) hu0.ge
  intro n
  induction n with
  | zero => rw [loE_zero, hu0]
  | succ n ih =>
    rw [traj_diff hx hy n, loE_succ, hδ n]
    obtain ⟨s1, s2⟩ := lower_step (x n - y n) (f n (x n) - f n (y n)) (a n - b n) (hloc n)
    have hU := hup n
    have h1 : 0 ≤ 1 - L n := by linarith [hL1 n]
    have h2 : 0 ≤ 1 + L n := by linarith [hL n]
    have m1 := mul_le_mul_of_nonneg_left ih h1
    have m2 := mul_le_mul_of_nonneg_left hU h2
    refine max_le (norm_nonneg _) (max_le ?_ ?_) <;> linarith

/-- **Theorem (Lipschitz propagation bracket).** -/
theorem lipschitz_propagation_bracket {f : ℕ → E → E} {L δ : ℕ → ℝ} {u0 : ℝ}
    {a b x y : ℕ → E} (hL : ∀ n, 0 ≤ L n) (hL1 : ∀ n, L n ≤ 1)
    (hx : IsTraj f a x) (hy : IsTraj f b y)
    (hloc : ∀ n, ‖f n (x n) - f n (y n)‖ ≤ L n * ‖x n - y n‖)
    (hδ : ∀ n, δ n = ‖a n - b n‖) (hu0 : u0 = ‖x 0 - y 0‖) :
    ∀ n, loE L δ u0 n ≤ ‖x n - y n‖ ∧ ‖x n - y n‖ ≤ upE L δ u0 n :=
  fun n => ⟨propagation_lower hL hL1 hx hy hloc hδ hu0 n,
    propagation_upper hL hx hy hloc (fun m => (hδ m).ge) hu0.ge n⟩

/-- **Drift bound.** The gap stays within `upE - (u0 + sum delta)` of the injected deposits. -/
theorem propagation_drift {f : ℕ → E → E} {L δ : ℕ → ℝ} {u0 : ℝ} {a b x y : ℕ → E}
    (hL : ∀ n, 0 ≤ L n) (hx : IsTraj f a x) (hy : IsTraj f b y)
    (hloc : ∀ n, ‖f n (x n) - f n (y n)‖ ≤ L n * ‖x n - y n‖)
    (hδ : ∀ n, ‖a n - b n‖ ≤ δ n) (hu0 : ‖x 0 - y 0‖ ≤ u0) :
    ∀ n, ‖(x n - y n) - ((x 0 - y 0) + ∑ i ∈ range n, (a i - b i))‖ ≤
      upE L δ u0 n - (u0 + ∑ i ∈ range n, δ i) := by
  intro n
  induction n with
  | zero => simp [upE_zero]
  | succ n ih =>
    have e : (x (n + 1) - y (n + 1)) - ((x 0 - y 0) + ∑ i ∈ range (n + 1), (a i - b i)) =
        ((x n - y n) - ((x 0 - y 0) + ∑ i ∈ range n, (a i - b i))) +
          (f n (x n) - f n (y n)) := by
      rw [traj_diff hx hy n, sum_range_succ]; abel
    rw [e, upE_succ, sum_range_succ]
    have h1 := norm_add_le ((x n - y n) - ((x 0 - y 0) + ∑ i ∈ range n, (a i - b i)))
      (f n (x n) - f n (y n))
    have h2 := hloc n
    have h3 := propagation_upper hL hx hy hloc hδ hu0 n
    have h4 := mul_le_mul_of_nonneg_left h3 (hL n)
    linarith

end Traj
/-! ## 2. Both envelope ends are attained (Upper == Lower) -/

/-- **Upper end attained** by scalar blocks `f n z = L n * z`. -/
theorem upper_attained {L δ : ℕ → ℝ} {u0 : ℝ} {a b x y : ℕ → ℝ}
    (hL : ∀ n, 0 ≤ L n) (hδ0 : ∀ n, 0 ≤ δ n) (hu00 : 0 ≤ u0)
    (hx : ∀ n, x (n + 1) = x n + L n * x n + a n)
    (hy : ∀ n, y (n + 1) = y n + L n * y n + b n)
    (hδ : ∀ n, a n - b n = δ n) (hu0 : x 0 - y 0 = u0) :
    ∀ n, ‖x n - y n‖ = upE L δ u0 n := by
  have key : ∀ n, x n - y n = upE L δ u0 n := by
    intro n
    induction n with
    | zero => rw [upE_zero]; exact hu0
    | succ n ih =>
      rw [hx n, hy n, upE_succ, ← ih, ← hδ n]; ring
  intro n
  rw [key n, Real.norm_of_nonneg (upE_nonneg hL hδ0 hu00 n)]

/-- **Lower end attained** by scalar blocks `f n z = -L n * z` for a single mid-layer spike. -/
theorem lower_attained {L δ : ℕ → ℝ} {m : ℕ} {a b x y : ℕ → ℝ}
    (hL : ∀ n, 0 ≤ L n) (hL1 : ∀ n, L n ≤ 1)
    (hx : ∀ n, x (n + 1) = x n + (-L n) * x n + a n)
    (hy : ∀ n, y (n + 1) = y n + (-L n) * y n + b n)
    (hδ : ∀ n, a n - b n = δ n) (hδm : 0 ≤ δ m) (hspike : ∀ n, n ≠ m → δ n = 0)
    (h00 : x 0 = y 0) :
    ∀ n, ‖x n - y n‖ = loE L δ 0 n := by
  have hδnn : ∀ n, 0 ≤ δ n := by
    intro n
    by_cases h : n = m
    · rw [h]; exact hδm
    · rw [hspike n h]
  have hd : ∀ n, x (n + 1) - y (n + 1) = (1 - L n) * (x n - y n) + δ n := by
    intro n; rw [hx n, hy n, ← hδ n]; ring
  have pre : ∀ n, n ≤ m → x n - y n = 0 ∧ upE L δ 0 n = 0 := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by rw [h00, sub_self], rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hz : δ n = 0 := hspike n (by omega)
      exact ⟨by rw [hd n, i1, hz]; ring, by rw [upE_succ, i2, hz]; ring⟩
  have key : ∀ n, x n - y n = loE L δ 0 n := by
    intro n
    induction n with
    | zero => rw [loE_zero, h00, sub_self]
    | succ n ih =>
      rw [hd n, loE_succ, ← ih]
      by_cases hn : n = m
      · obtain ⟨i1, i2⟩ := pre n hn.le
        rw [i1, i2]
        have hm' : 0 ≤ δ n := hδnn n
        rw [mul_zero, mul_zero, zero_add, zero_sub, sub_zero,
          max_eq_right (neg_le_self hm'), max_eq_right hm']
      · rw [hspike n hn]
        have hlo : 0 ≤ x n - y n := by rw [ih]; exact loE_nonneg L δ le_rfl n
        have hA : 0 ≤ (1 - L n) * (x n - y n) := mul_nonneg (by linarith [hL1 n]) hlo
        have hB : 0 - (1 + L n) * upE L δ 0 n ≤ (1 - L n) * (x n - y n) - 0 := by
          have := upE_nonneg hL hδnn le_rfl n
          nlinarith [hL n]
        rw [max_eq_left hB, sub_zero, max_eq_right hA, add_zero]
  intro n
  rw [key n, Real.norm_of_nonneg (loE_nonneg L δ le_rfl n)]

/-! ## 3. Gate stability and its sharp threshold -/

section Gate

variable {E : Type*} [NormedAddCommGroup E]

/-- **Gate stability.** If the reader moves by at most `G * U` and the cold margin exceeds it,
the gate decision is unchanged. -/
theorem gate_stable {G U θ : ℝ} {g : E → ℝ} {x y : E} (hg : ‖g x - g y‖ ≤ G * ‖x - y‖)
    (hG : 0 ≤ G) (hxy : ‖x - y‖ ≤ U) (hm : G * U < |g y - θ|) :
    (θ ≤ g x ↔ θ ≤ g y) := by
  rw [Real.norm_eq_abs] at hg
  have h1 : |g x - g y| < |g y - θ| :=
    lt_of_le_of_lt (hg.trans (mul_le_mul_of_nonneg_left hxy hG)) hm
  have h2 := le_abs_self (g x - g y)
  have h3 := neg_abs_le (g x - g y)
  rcases le_or_gt θ (g y) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h1
    constructor <;> intro _ <;> linarith
  · rw [abs_of_neg (sub_neg.mpr h)] at h1
    constructor <;> intro _ <;> linarith

end Gate

/-- **Sharp threshold (exact iff).** Every admissible configuration keeps its decision
iff `G * U < margin`. -/
theorem gate_threshold_sharp (G U μ : ℝ) (hG : 0 < G) (hU : 0 ≤ U) (hμ : 0 < μ) :
    (∀ (g : ℝ → ℝ) (x y θ : ℝ), Lip G g → ‖x - y‖ ≤ U → |g y - θ| = μ →
        (θ ≤ g x ↔ θ ≤ g y)) ↔ G * U < μ := by
  constructor
  · intro h
    by_contra hc0
    have hc := not_lt.mp hc0
    have hlip : Lip G (fun z : ℝ => G * z) := fun x y =>
      le_of_eq (by
        show ‖G * x - G * y‖ = G * ‖x - y‖
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg hG.le])
    have hxy : ‖U - 0‖ ≤ U := le_of_eq (by rw [sub_zero, Real.norm_of_nonneg hU])
    have hm : |(fun z : ℝ => G * z) 0 - μ| = μ := by
      show |G * 0 - μ| = μ
      rw [mul_zero, zero_sub, abs_neg, abs_of_pos hμ]
    have key := h (fun z => G * z) U 0 μ hlip hxy hm
    have h2 : μ ≤ G * 0 := key.mp hc
    linarith
  · intro hlt g x y θ hg hxy hm
    exact gate_stable (hg x y) hG.le hxy (by rw [hm]; exact hlt)

/-! ## 4. Gated in-pass cascades: hot (writer live) vs cold (writer excised) -/

/-- A layer-ordered skill bank: skill `k` sits at layer `lvl k`, reads `g k`, fires iff
`θ k <= g k h`, and deposits `w k` into the next layer. -/
structure Bank (K : ℕ) (E : Type*) where
  lvl : Fin K → ℕ
  g : Fin K → E → ℝ
  θ : Fin K → ℝ
  w : Fin K → E

section Cascade

variable {E : Type*} [NormedAddCommGroup E] {K : ℕ}

/-- Skills of `S` that fire at layer `n` on stream `h`. -/
def fired (B : Bank K E) (S : Finset (Fin K)) (n : ℕ) (h : E) : Finset (Fin K) :=
  S.filter (fun k => B.lvl k = n ∧ B.θ k ≤ B.g k h)

/-- In-pass deposit at layer `n`. -/
def dep (B : Bank K E) (S : Finset (Fin K)) (n : ℕ) (h : E) : E :=
  ∑ k ∈ fired B S n h, B.w k

/-- The in-pass cascade: residual blocks plus gated deposits, layer by layer. -/
def crun (f : ℕ → E → E) (B : Bank K E) (S : Finset (Fin K)) (h0 : E) : ℕ → E
  | 0 => h0
  | n + 1 => crun f B S h0 n + f n (crun f B S h0 n) + dep B S n (crun f B S h0 n)

/-- Single-writer spike: `|w j|` at the writer's layer, `0` elsewhere. -/
def spike (B : Bank K E) (j : Fin K) (n : ℕ) : ℝ := if n = B.lvl j then ‖B.w j‖ else 0

theorem crun_zero (f : ℕ → E → E) (B : Bank K E) (S : Finset (Fin K)) (h0 : E) :
    crun f B S h0 0 = h0 := rfl

theorem crun_succ (f : ℕ → E → E) (B : Bank K E) (S : Finset (Fin K)) (h0 : E) (n : ℕ) :
    crun f B S h0 (n + 1) =
      crun f B S h0 n + f n (crun f B S h0 n) + dep B S n (crun f B S h0 n) := rfl

omit [NormedAddCommGroup E] in
theorem mem_fired (B : Bank K E) (S : Finset (Fin K)) (n : ℕ) (h : E) (k : Fin K) :
    k ∈ fired B S n h ↔ k ∈ S ∧ B.lvl k = n ∧ B.θ k ≤ B.g k h := Finset.mem_filter

theorem dep_eq_ite_sum (B : Bank K E) (S : Finset (Fin K)) (n : ℕ) (h : E) :
    dep B S n h = ∑ k ∈ S, if B.lvl k = n ∧ B.θ k ≤ B.g k h then B.w k else 0 := by
  unfold dep fired; rw [Finset.sum_filter]

omit [NormedAddCommGroup E] in
theorem fired_erase_eq (B : Bank K E) (S : Finset (Fin K)) (j : Fin K) (n : ℕ) (x y : E)
    (hdec : ∀ k ∈ S, k ≠ j → B.lvl k = n → (B.θ k ≤ B.g k x ↔ B.θ k ≤ B.g k y)) :
    (fired B S n x).erase j = fired B (S.erase j) n y := by
  ext k
  simp only [Finset.mem_erase, mem_fired]
  constructor
  · rintro ⟨hkj, hkS, hl, hθ⟩
    exact ⟨⟨hkj, hkS⟩, hl, (hdec k hkS hkj hl).1 hθ⟩
  · rintro ⟨⟨hkj, hkS⟩, hl, hθ⟩
    exact ⟨hkj, hkS, hl, (hdec k hkS hkj hl).2 hθ⟩

theorem dep_sub (B : Bank K E) (S : Finset (Fin K)) (j : Fin K) (n : ℕ) (x y : E)
    (hdec : ∀ k ∈ S, k ≠ j → B.lvl k = n → (B.θ k ≤ B.g k x ↔ B.θ k ≤ B.g k y)) :
    dep B S n x - dep B (S.erase j) n y = if j ∈ fired B S n x then B.w j else 0 := by
  unfold dep
  rw [← fired_erase_eq B S j n x y hdec]
  split_ifs with hj
  · rw [← Finset.sum_erase_add _ _ hj]; abel
  · rw [Finset.erase_eq_self.mpr hj, sub_self]

theorem dep_of_not_fired (B : Bank K E) (S : Finset (Fin K)) (j : Fin K) (n : ℕ) (x : E)
    (hj : j ∉ fired B S n x) : dep B S n x = dep B (S.erase j) n x := by
  unfold dep
  rw [← fired_erase_eq B S j n x x (fun _ _ _ _ => Iff.rfl), Finset.erase_eq_self.mpr hj]

theorem spike_nonneg (B : Bank K E) (j : Fin K) (n : ℕ) : 0 ≤ spike B j n := by
  unfold spike
  split_ifs
  · exact norm_nonneg _
  · exact le_refl 0

theorem upE_spike_zero (L : ℕ → ℝ) (B : Bank K E) (j : Fin K) :
    ∀ n, n ≤ B.lvl j → upE L (spike B j) 0 n = 0
  | 0, _ => rfl
  | n + 1, hn => by
      rw [upE_succ, upE_spike_zero L B j n (by omega)]
      simp [spike, show n ≠ B.lvl j by omega]

/-- **Prefix exactness, any non-linear blocks.** Up to the writer's layer, hot == cold. -/
theorem prefix_exact_any_blocks (f : ℕ → E → E) (B : Bank K E) (S : Finset (Fin K))
    (j : Fin K) (h0 : E) : ∀ n, n ≤ B.lvl j → crun f B S h0 n = crun f B (S.erase j) h0 n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [crun_succ, crun_succ, ih (by omega)]
    have hj : j ∉ fired B S n (crun f B (S.erase j) h0 n) := by
      intro hm
      have := ((mem_fired B S n _ j).mp hm).2.1
      omega
    rw [dep_of_not_fired B S j n _ hj]

/-- **Silent-writer excision is exact (any blocks).** If `j`'s gate is closed when its layer is
reached, the hot and cold runs coincide at every layer (`DelSHA == 0`). -/
theorem silent_writer_exact (f : ℕ → E → E) (B : Bank K E) (S : Finset (Fin K)) (j : Fin K)
    (h0 : E) (hsil : B.g j (crun f B (S.erase j) h0 (B.lvl j)) < B.θ j) :
    ∀ n, crun f B S h0 n = crun f B (S.erase j) h0 n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [crun_succ, crun_succ, ih]
    have hj : j ∉ fired B S n (crun f B (S.erase j) h0 n) := by
      intro hm
      obtain ⟨_, hl, hθ⟩ := (mem_fired B S n _ j).mp hm
      rw [← hl] at hθ
      linarith
    rw [dep_of_not_fired B S j n _ hj]
/-- Decisions of every other skill agree whenever the gap is inside the envelope. -/
theorem decide_agree (f : ℕ → E → E) (L : ℕ → ℝ) (B : Bank K E) (G : Fin K → ℝ)
    (hG : ∀ k, 0 ≤ G k) (S : Finset (Fin K)) (j : Fin K) (h0 : E)
    (hg : ∀ k x, ‖x - crun f B (S.erase j) h0 (B.lvl k)‖ ≤ upE L (spike B j) 0 (B.lvl k) →
        ‖B.g k x - B.g k (crun f B (S.erase j) h0 (B.lvl k))‖ ≤
          G k * ‖x - crun f B (S.erase j) h0 (B.lvl k)‖)
    (hcert : ∀ k ∈ S, k ≠ j → B.lvl j < B.lvl k →
        G k * upE L (spike B j) 0 (B.lvl k) <
          |B.g k (crun f B (S.erase j) h0 (B.lvl k)) - B.θ k|)
    (n : ℕ) (hn : ‖crun f B S h0 n - crun f B (S.erase j) h0 n‖ ≤ upE L (spike B j) 0 n) :
    ∀ k ∈ S, k ≠ j → B.lvl k = n →
      (B.θ k ≤ B.g k (crun f B S h0 n) ↔ B.θ k ≤ B.g k (crun f B (S.erase j) h0 n)) := by
  intro k hk hkj hl
  rw [← hl] at hn ⊢
  by_cases hlt : B.lvl j < B.lvl k
  · exact gate_stable (hg k _ hn) (hG k) hn (hcert k hk hkj hlt)
  · have hz : upE L (spike B j) 0 (B.lvl k) = 0 := upE_spike_zero L B j _ (by omega)
    rw [hz, norm_le_zero_iff, sub_eq_zero] at hn
    rw [hn]

/-- **Theorem (cascade propagation bracket, upper).** With tube-local Lipschitz blocks and readers
(checkable on the cold run alone) and strict certified margins for every downstream skill, the
hot/cold gap never leaves the single-spike envelope. -/
theorem cascade_upper (f : ℕ → E → E) (L : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n) (B : Bank K E)
    (G : Fin K → ℝ) (hG : ∀ k, 0 ≤ G k) (S : Finset (Fin K)) (j : Fin K) (h0 : E)
    (hf : ∀ n x, ‖x - crun f B (S.erase j) h0 n‖ ≤ upE L (spike B j) 0 n →
        ‖f n x - f n (crun f B (S.erase j) h0 n)‖ ≤ L n * ‖x - crun f B (S.erase j) h0 n‖)
    (hg : ∀ k x, ‖x - crun f B (S.erase j) h0 (B.lvl k)‖ ≤ upE L (spike B j) 0 (B.lvl k) →
        ‖B.g k x - B.g k (crun f B (S.erase j) h0 (B.lvl k))‖ ≤
          G k * ‖x - crun f B (S.erase j) h0 (B.lvl k)‖)
    (hcert : ∀ k ∈ S, k ≠ j → B.lvl j < B.lvl k →
        G k * upE L (spike B j) 0 (B.lvl k) <
          |B.g k (crun f B (S.erase j) h0 (B.lvl k)) - B.θ k|) :
    ∀ n, ‖crun f B S h0 n - crun f B (S.erase j) h0 n‖ ≤ upE L (spike B j) 0 n := by
  intro n
  induction n with
  | zero => simp [crun_zero, upE_zero]
  | succ n ih =>
    have hdec := decide_agree f L B G hG S j h0 hg hcert n ih
    rw [crun_succ, crun_succ, upE_succ, sub3, dep_sub B S j n _ _ hdec]
    have s := upper_step (crun f B S h0 n - crun f B (S.erase j) h0 n)
      (f n (crun f B S h0 n) - f n (crun f B (S.erase j) h0 n))
      (if j ∈ fired B S n (crun f B S h0 n) then B.w j else 0) (hf n _ ih)
    have hw : ‖(if j ∈ fired B S n (crun f B S h0 n) then B.w j else (0 : E))‖ ≤
        spike B j n := by
      split_ifs with hj
      · have hl : B.lvl j = n := ((mem_fired B S n _ j).mp hj).2.1
        simp [spike, hl]
      · rw [norm_zero]; exact spike_nonneg B j n
    have h4 : 0 ≤ 1 + L n := by linarith [hL n]
    have h5 := mul_le_mul_of_nonneg_left ih h4
    linarith

/-- **Corollary (identical firing).** Under the certificate, every skill other than `j` fires in the
hot run iff it fires in the cold run, at every layer. -/
theorem cascade_fired_eq (f : ℕ → E → E) (L : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n) (B : Bank K E)
    (G : Fin K → ℝ) (hG : ∀ k, 0 ≤ G k) (S : Finset (Fin K)) (j : Fin K) (h0 : E)
    (hf : ∀ n x, ‖x - crun f B (S.erase j) h0 n‖ ≤ upE L (spike B j) 0 n →
        ‖f n x - f n (crun f B (S.erase j) h0 n)‖ ≤ L n * ‖x - crun f B (S.erase j) h0 n‖)
    (hg : ∀ k x, ‖x - crun f B (S.erase j) h0 (B.lvl k)‖ ≤ upE L (spike B j) 0 (B.lvl k) →
        ‖B.g k x - B.g k (crun f B (S.erase j) h0 (B.lvl k))‖ ≤
          G k * ‖x - crun f B (S.erase j) h0 (B.lvl k)‖)
    (hcert : ∀ k ∈ S, k ≠ j → B.lvl j < B.lvl k →
        G k * upE L (spike B j) 0 (B.lvl k) <
          |B.g k (crun f B (S.erase j) h0 (B.lvl k)) - B.θ k|) (n : ℕ) :
    (fired B S n (crun f B S h0 n)).erase j = fired B (S.erase j) n (crun f B (S.erase j) h0 n) :=
  fired_erase_eq B S j n _ _ (decide_agree f L B G hG S j h0 hg hcert n
    (cascade_upper f L hL B G hG S j h0 hf hg hcert n))

/-- **Theorem (cascade propagation bracket, lower).** If the writer fires, the hot/cold gap is at
least the single-spike lower envelope. -/
theorem cascade_lower (f : ℕ → E → E) (L : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n) (hL1 : ∀ n, L n ≤ 1)
    (B : Bank K E) (G : Fin K → ℝ) (hG : ∀ k, 0 ≤ G k) (S : Finset (Fin K)) (j : Fin K) (h0 : E)
    (hf : ∀ n x, ‖x - crun f B (S.erase j) h0 n‖ ≤ upE L (spike B j) 0 n →
        ‖f n x - f n (crun f B (S.erase j) h0 n)‖ ≤ L n * ‖x - crun f B (S.erase j) h0 n‖)
    (hg : ∀ k x, ‖x - crun f B (S.erase j) h0 (B.lvl k)‖ ≤ upE L (spike B j) 0 (B.lvl k) →
        ‖B.g k x - B.g k (crun f B (S.erase j) h0 (B.lvl k))‖ ≤
          G k * ‖x - crun f B (S.erase j) h0 (B.lvl k)‖)
    (hcert : ∀ k ∈ S, k ≠ j → B.lvl j < B.lvl k →
        G k * upE L (spike B j) 0 (B.lvl k) <
          |B.g k (crun f B (S.erase j) h0 (B.lvl k)) - B.θ k|)
    (hj : j ∈ S) (hfire : B.θ j ≤ B.g j (crun f B (S.erase j) h0 (B.lvl j))) :
    ∀ n, loE L (spike B j) 0 n ≤ ‖crun f B S h0 n - crun f B (S.erase j) h0 n‖ := by
  have hup := cascade_upper f L hL B G hG S j h0 hf hg hcert
  have hδ : ∀ n, spike B j n =
      ‖dep B S n (crun f B S h0 n) - dep B (S.erase j) n (crun f B (S.erase j) h0 n)‖ := by
    intro n
    rw [dep_sub B S j n _ _ (decide_agree f L B G hG S j h0 hg hcert n (hup n))]
    by_cases hn : n = B.lvl j
    · have heq : crun f B S h0 n = crun f B (S.erase j) h0 n := by
        have := hup n
        rw [upE_spike_zero L B j n hn.le, norm_le_zero_iff, sub_eq_zero] at this
        exact this
      have hmem : j ∈ fired B S n (crun f B S h0 n) := by
        rw [mem_fired, heq, hn]
        exact ⟨hj, rfl, hfire⟩
      simp only [hmem, ↓reduceIte]
      simp [spike, hn]
    · have hmem : j ∉ fired B S n (crun f B S h0 n) := by
        intro hm
        exact hn ((mem_fired B S n _ j).mp hm).2.1.symm
      simp only [hmem, ↓reduceIte, norm_zero]
      simp [spike, hn]
  exact propagation_lower (f := f) (L := L) (δ := spike B j) (u0 := 0)
    (a := fun n => dep B S n (crun f B S h0 n))
    (b := fun n => dep B (S.erase j) n (crun f B (S.erase j) h0 n))
    hL hL1 (fun _ => rfl) (fun _ => rfl) (fun n => hf n _ (hup n)) hδ (by simp [crun_zero])

/-- The single-spike lower envelope is strictly positive after the writer's layer when every
residual branch is a strict contraction. -/
theorem loE_spike_pos (L : ℕ → ℝ) (hL1 : ∀ n, L n < 1) (B : Bank K E) (j : Fin K)
    (hw : B.w j ≠ 0) : ∀ n, B.lvl j < n → 0 < loE L (spike B j) 0 n := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro hn
    rw [loE_succ]
    by_cases he : n = B.lvl j
    · have hu := upE_spike_zero L B j n he.le
      have hs : spike B j n = ‖B.w j‖ := by simp [spike, he]
      have hp : 0 < ‖B.w j‖ := norm_pos_iff.mpr hw
      have h1 : 0 < spike B j n - (1 + L n) * upE L (spike B j) 0 n := by
        rw [hu, hs]; linarith
      exact lt_of_lt_of_le h1 (le_trans (le_max_right _ _) (le_max_right _ _))
    · have hlt : B.lvl j < n := by omega
      have hs : spike B j n = 0 := by simp [spike, he]
      have h1 : 0 < (1 - L n) * loE L (spike B j) 0 n - spike B j n := by
        rw [hs, sub_zero]; exact mul_pos (by linarith [hL1 n]) (ih hlt)
      exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (le_max_right _ _))

/-- **Theorem (in-pass pheromone survival).** A firing writer with a nonzero deposit is visible at
every later layer whenever all residual branches are strict contractions and margins are
certified.  (`unit_block_annihilates` shows `L < 1` cannot be relaxed to `L <= 1`.) -/
theorem cascade_survives (f : ℕ → E → E) (L : ℕ → ℝ) (hL : ∀ n, 0 ≤ L n) (hLlt : ∀ n, L n < 1)
    (B : Bank K E) (G : Fin K → ℝ) (hG : ∀ k, 0 ≤ G k) (S : Finset (Fin K)) (j : Fin K) (h0 : E)
    (hf : ∀ n x, ‖x - crun f B (S.erase j) h0 n‖ ≤ upE L (spike B j) 0 n →
        ‖f n x - f n (crun f B (S.erase j) h0 n)‖ ≤ L n * ‖x - crun f B (S.erase j) h0 n‖)
    (hg : ∀ k x, ‖x - crun f B (S.erase j) h0 (B.lvl k)‖ ≤ upE L (spike B j) 0 (B.lvl k) →
        ‖B.g k x - B.g k (crun f B (S.erase j) h0 (B.lvl k))‖ ≤
          G k * ‖x - crun f B (S.erase j) h0 (B.lvl k)‖)
    (hcert : ∀ k ∈ S, k ≠ j → B.lvl j < B.lvl k →
        G k * upE L (spike B j) 0 (B.lvl k) <
          |B.g k (crun f B (S.erase j) h0 (B.lvl k)) - B.θ k|)
    (hj : j ∈ S) (hfire : B.θ j ≤ B.g j (crun f B (S.erase j) h0 (B.lvl j))) (hw : B.w j ≠ 0) :
    ∀ n, B.lvl j < n → crun f B S h0 n ≠ crun f B (S.erase j) h0 n := by
  intro n hn heq
  have h1 := cascade_lower f L hL (fun m => (hLlt m).le) B G hG S j h0 hf hg hcert hj hfire n
  have h2 := loE_spike_pos L hLlt B j hw n hn
  rw [heq, sub_self, norm_zero] at h1
  linarith

end Cascade
/-! ### Countermodel: margin strictness is necessary -/

/-- Writer `0` (layer 0, always open, deposits `1`); reader `1` (layer 1, identity reader, threshold
`1`, deposits `1`).  Zero residual branches. -/
def cmBank : Bank 2 ℝ where
  lvl := ![0, 1]
  g := ![fun _ => 0, fun x => x]
  θ := ![0, 1]
  w := ![1, 1]

def zeroBlock : ℕ → ℝ → ℝ := fun _ _ => 0

theorem cm_admissible :
    (∀ n, Lip (0 : ℝ) (zeroBlock n)) ∧ Lip (1 : ℝ) (cmBank.g 1) ∧ Lip (0 : ℝ) (cmBank.g 0) :=
  ⟨fun _ _ _ => by simp [zeroBlock], fun _ _ => by simp [cmBank], fun _ _ => by simp [cmBank]⟩

theorem cm_erase : (univ : Finset (Fin 2)).erase 0 = {1} := by decide

theorem cm_hot1 : crun zeroBlock cmBank univ 0 1 = 1 := by
  show crun zeroBlock cmBank univ 0 (0 + 1) = 1
  rw [crun_succ, crun_zero, dep_eq_ite_sum, Fin.sum_univ_two]
  norm_num [cmBank, zeroBlock]

theorem cm_hot2 : crun zeroBlock cmBank univ 0 2 = 2 := by
  show crun zeroBlock cmBank univ 0 (1 + 1) = 2
  rw [crun_succ, cm_hot1, dep_eq_ite_sum, Fin.sum_univ_two]
  norm_num [cmBank, zeroBlock]

theorem cm_cold1 : crun zeroBlock cmBank (univ.erase 0) 0 1 = 0 := by
  show crun zeroBlock cmBank (univ.erase 0) 0 (0 + 1) = 0
  rw [crun_succ, crun_zero, dep_eq_ite_sum, cm_erase, sum_singleton]
  norm_num [cmBank, zeroBlock]

theorem cm_cold2 : crun zeroBlock cmBank (univ.erase 0) 0 2 = 0 := by
  show crun zeroBlock cmBank (univ.erase 0) 0 (1 + 1) = 0
  rw [crun_succ, cm_cold1, dep_eq_ite_sum, cm_erase, sum_singleton]
  norm_num [cmBank, zeroBlock]

theorem cm_up1 : upE (fun _ => (0 : ℝ)) (spike cmBank 0) 0 1 = 1 := by
  show upE (fun _ => (0 : ℝ)) (spike cmBank 0) 0 (0 + 1) = 1
  rw [upE_succ, upE_zero]
  norm_num [spike, cmBank]

theorem cm_up2 : upE (fun _ => (0 : ℝ)) (spike cmBank 0) 0 2 = 1 := by
  show upE (fun _ => (0 : ℝ)) (spike cmBank 0) 0 (1 + 1) = 1
  rw [upE_succ, cm_up1]
  norm_num [spike, cmBank]

/-- **Countermodel.** All hypotheses of `cascade_upper` hold except that reader `1` has margin
EQUAL to `G * U` (not strict).  Its gate flips, and the gap `2` exceeds the envelope `1`. -/
theorem margin_strictness_necessary :
    (1 : ℝ) * upE (fun _ => (0 : ℝ)) (spike cmBank 0) 0 1 =
        |cmBank.g 1 (crun zeroBlock cmBank (univ.erase 0) 0 1) - cmBank.θ 1| ∧
    upE (fun _ => (0 : ℝ)) (spike cmBank 0) 0 2 <
        ‖crun zeroBlock cmBank univ 0 2 - crun zeroBlock cmBank (univ.erase 0) 0 2‖ := by
  rw [cm_up1, cm_cold1, cm_up2, cm_hot2, cm_cold2]
  norm_num [cmBank, Real.norm_eq_abs]

/-! ### Countermodel: norm survival does not imply readout survival -/

/-- A `1/2`-Lipschitz (sup-norm) residual branch that rotates mass between coordinates. -/
def rot (p : ℝ × ℝ) : ℝ × ℝ := (-(p.1) / 2, p.1 / 2)

def readout (p : ℝ × ℝ) : ℝ := p.1 - p.2

theorem rot_lip : Lip (1 / 2 : ℝ) rot := by
  intro p q
  have hfst : |p.1 - q.1| ≤ ‖p - q‖ := by
    have := norm_fst_le (p - q)
    rwa [Prod.fst_sub, Real.norm_eq_abs] at this
  have h2 := abs_le.mp hfst
  rw [norm_prod_le_iff]
  simp only [rot, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h2.1, h2.2]

/-- **Countermodel.** The lower envelope `(1 - 1/2) * 1` certifies the gap survives in norm, yet a
fixed readout direction that saw the deposit before the block sees exactly nothing after it. -/
theorem norm_survives_readout_erased :
    (1 - 1 / 2 : ℝ) * ‖((1, 0) : ℝ × ℝ) - (0, 0)‖ ≤
        ‖(((1, 0) : ℝ × ℝ) + rot (1, 0)) - (((0, 0) : ℝ × ℝ) + rot (0, 0))‖ ∧
    (((1, 0) : ℝ × ℝ) + rot (1, 0)) - (((0, 0) : ℝ × ℝ) + rot (0, 0)) ≠ 0 ∧
    readout ((1, 0) : ℝ × ℝ) ≠ readout ((0, 0) : ℝ × ℝ) ∧
    readout (((1, 0) : ℝ × ℝ) + rot (1, 0)) = readout (((0, 0) : ℝ × ℝ) + rot (0, 0)) := by
  refine ⟨step_lower _ _ (rot_lip _ _), ?_, ?_, ?_⟩ <;> norm_num [rot, readout]

/-! ## 5. Downstream RMSNorm: when does a mid-layer pheromone survive normalization? -/

section RMS

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- RMSNorm without gain: `x / sqrt(k |x|^2 + e)` (`k = 1/d` gives the transformer convention).
A nonzero gain `gamma` is an injective linear post-map and does not change any statement below. -/
def rms (κ ε : ℝ) (x : V) : V := (Real.sqrt (κ * ‖x‖ ^ 2 + ε))⁻¹ • x

/-- With `e = 0`, RMSNorm is invariant under positive rescaling. -/
theorem rms_scale_invariant (κ : ℝ) {c : ℝ} (hc : 0 < c) (x : V) :
    rms κ 0 (c • x) = rms κ 0 x := by
  unfold rms
  have hA : Real.sqrt (κ * ‖c • x‖ ^ 2 + 0) = c * Real.sqrt (κ * ‖x‖ ^ 2 + 0) := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, add_zero, add_zero,
      show κ * (c * ‖x‖) ^ 2 = c ^ 2 * (κ * ‖x‖ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [hA, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- **Exact collapse law (`e = 0`).** Two nonzero streams normalize identically iff one is a
positive multiple of the other. -/
theorem rms_eps0_eq_iff {κ : ℝ} (hκ : 0 < κ) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    rms κ 0 x = rms κ 0 y ↔ ∃ c : ℝ, 0 < c ∧ y = c • x := by
  constructor
  · intro h
    have sx : 0 < Real.sqrt (κ * ‖x‖ ^ 2 + 0) := Real.sqrt_pos.mpr (by
      rw [add_zero]; exact mul_pos hκ (pow_pos (norm_pos_iff.mpr hx) 2))
    have sy : 0 < Real.sqrt (κ * ‖y‖ ^ 2 + 0) := Real.sqrt_pos.mpr (by
      rw [add_zero]; exact mul_pos hκ (pow_pos (norm_pos_iff.mpr hy) 2))
    refine ⟨Real.sqrt (κ * ‖y‖ ^ 2 + 0) * (Real.sqrt (κ * ‖x‖ ^ 2 + 0))⁻¹,
      mul_pos sy (inv_pos.mpr sx), ?_⟩
    unfold rms at h
    rw [mul_smul, h, smul_inv_smul₀ sy.ne']
  · rintro ⟨c, hc, rfl⟩
    exact (rms_scale_invariant κ hc x).symm

/-- **Injectivity (`e > 0`).** -/
theorem rms_injective {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) {x y : V}
    (h : rms κ ε x = rms κ ε y) : x = y := by
  unfold rms at h
  have ax : 0 < κ * ‖x‖ ^ 2 + ε := add_pos_of_nonneg_of_pos (mul_nonneg hκ (sq_nonneg _)) hε
  have ay : 0 < κ * ‖y‖ ^ 2 + ε := add_pos_of_nonneg_of_pos (mul_nonneg hκ (sq_nonneg _)) hε
  have px : 0 < Real.sqrt (κ * ‖x‖ ^ 2 + ε) := Real.sqrt_pos.mpr ax
  have py : 0 < Real.sqrt (κ * ‖y‖ ^ 2 + ε) := Real.sqrt_pos.mpr ay
  have qx := Real.sq_sqrt ax.le
  have qy := Real.sq_sqrt ay.le
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_of_nonneg px.le,
    Real.norm_of_nonneg py.le, inv_mul_eq_div, inv_mul_eq_div,
    div_eq_div_iff px.ne' py.ne'] at hn
  have e2 : ‖x‖ ^ 2 * (κ * ‖y‖ ^ 2 + ε) = ‖y‖ ^ 2 * (κ * ‖x‖ ^ 2 + ε) := by
    rw [← qx, ← qy]
    have := congrArg (fun t => t ^ 2) hn
    simp only [mul_pow] at this
    exact this
  have e3 : ε * ‖x‖ ^ 2 = ε * ‖y‖ ^ 2 := by linear_combination e2
  have e4 : ‖x‖ ^ 2 = ‖y‖ ^ 2 := mul_left_cancel₀ hε.ne' e3
  have e5 : ‖x‖ = ‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x), e4, Real.sqrt_sq (norm_nonneg y)]
  have e6 : Real.sqrt (κ * ‖x‖ ^ 2 + ε) = Real.sqrt (κ * ‖y‖ ^ 2 + ε) := by rw [e5]
  rw [e6] at h
  calc x = Real.sqrt (κ * ‖y‖ ^ 2 + ε) • (Real.sqrt (κ * ‖y‖ ^ 2 + ε))⁻¹ • x :=
        (smul_inv_smul₀ py.ne' x).symm
    _ = Real.sqrt (κ * ‖y‖ ^ 2 + ε) • (Real.sqrt (κ * ‖y‖ ^ 2 + ε))⁻¹ • y := by rw [h]
    _ = y := smul_inv_smul₀ py.ne' y

/-- **Erasure.** A deposit along the residual direction (`D = t h`, `t > -1`) is invisible
after an `e = 0` RMSNorm. -/
theorem collinear_pheromone_erased (κ : ℝ) (h : V) {t : ℝ} (ht : -1 < t) :
    rms κ 0 (h + t • h) = rms κ 0 h := by
  have e : h + t • h = (1 + t) • h := by rw [add_smul, one_smul]
  rw [e]
  exact rms_scale_invariant κ (by linarith) h

/-- **Characterization (`e = 0`).** A mid-layer deposit `D` survives a downstream RMSNorm iff
`h + D` is NOT a positive multiple of `h`. -/
theorem pheromone_survives_iff_eps0 {κ : ℝ} (hκ : 0 < κ) {h Δ : V} (hh : h ≠ 0)
    (hhd : h + Δ ≠ 0) :
    rms κ 0 (h + Δ) ≠ rms κ 0 h ↔ ¬ ∃ c : ℝ, 0 < c ∧ h + Δ = c • h := by
  rw [ne_eq, eq_comm (a := rms κ 0 (h + Δ)), rms_eps0_eq_iff hκ hh hhd]

/-- **Characterization (`e > 0`).** Every nonzero deposit survives a downstream RMSNorm. -/
theorem pheromone_survives_eps_pos {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (h : V) {Δ : V}
    (hΔ : Δ ≠ 0) : rms κ ε (h + Δ) ≠ rms κ ε h := by
  intro he
  have h1 : h + Δ = h + 0 := by rw [add_zero]; exact rms_injective hκ hε he
  exact hΔ (add_left_cancel h1)

end RMS

theorem rms1d_pos {t : ℝ} (ht : 0 < t) : rms 1 0 t = 1 := by
  unfold rms
  rw [one_mul, add_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq ht.le, smul_eq_mul,
    inv_mul_cancel₀ ht.ne']

theorem rms1d_neg {t : ℝ} (ht : t < 0) : rms 1 0 t = -1 := by
  unfold rms
  rw [one_mul, add_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_of_neg ht,
    smul_eq_mul, inv_neg, neg_mul, inv_mul_cancel₀ ht.ne]

/-- **Countermodel.** With `e = 0`, RMSNorm has no Lipschitz constant at all, so no propagation
bracket can pass through it; `e > 0` is necessary. -/
theorem rms_eps0_not_lipschitz (L : ℝ) : ¬ Lip L (rms (V := ℝ) 1 0) := by
  intro hL
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (2 * (|L| + 1)) := ⟨_, rfl⟩
  have hpos : 0 < |L| + 1 := by positivity
  have hne : |L| + 1 ≠ 0 := hpos.ne'
  have tpos : 0 < t := by rw [ht]; positivity
  have h1 : 2 * t * (|L| + 1) = 1 := by rw [ht]; field_simp
  have key := hL t (-t)
  rw [rms1d_pos tpos, rms1d_neg (by linarith), Real.norm_eq_abs, Real.norm_eq_abs,
    sub_neg_eq_add, sub_neg_eq_add, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1),
    abs_of_pos (by linarith : 0 < t + t)] at key
  nlinarith [le_abs_self L]

/-- **Witness (1-D, `e = 0`).** Only the sign survives: `+5` on top of `1` is erased, `-2` flips. -/
theorem rms1d_witness :
    rms (1 : ℝ) 0 (6 : ℝ) = rms 1 0 (1 : ℝ) ∧ rms (1 : ℝ) 0 ((1 : ℝ) + (-2)) ≠ rms 1 0 (1 : ℝ) := by
  refine ⟨by rw [rms1d_pos (by norm_num : (0 : ℝ) < 6), rms1d_pos one_pos], ?_⟩
  rw [show (1 : ℝ) + (-2) = -1 by norm_num, rms1d_neg (by norm_num : (-1 : ℝ) < 0),
    rms1d_pos one_pos]
  norm_num

/-- **Witness (2-D, `e = 0`).** An orthogonal deposit survives normalization. -/
theorem pheromone_orthogonal_survives :
    rms (1 : ℝ) 0 (((1, 0) : ℝ × ℝ) + (0, 1)) ≠ rms 1 0 ((1, 0) : ℝ × ℝ) := by
  rw [pheromone_survives_iff_eps0 (h := ((1, 0) : ℝ × ℝ)) (Δ := ((0, 1) : ℝ × ℝ)) one_pos
    (by simp) (by simp)]
  rintro ⟨c, _, hc⟩
  have := congrArg Prod.snd hc
  simp at this

/-! ## 6. Layer-ordered hop bound -/

/-- **In-pass hop bound.** A chain of `n` hops inside one forward pass visits `n + 1` strictly
increasing layers drawn from the injection-layer set `I`, so `n + 1 <= |I|`. -/
theorem inpass_hops_le_layers {n : ℕ} (I : Finset ℕ) (c : Fin (n + 1) → ℕ) (hc : StrictMono c)
    (hI : ∀ i, c i ∈ I) : n + 1 ≤ I.card := by
  have h1 : (univ.image c).card = n + 1 := by
    rw [card_image_of_injective _ hc.injective, card_univ, Fintype.card_fin]
  have h2 : univ.image c ⊆ I := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact hI i
  calc n + 1 = (univ.image c).card := h1.symm
    _ ≤ I.card := card_le_card h2

/-- **Witness (bound attained).** Three injection layers `{2, 5, 9}` carry a 2-hop chain. -/
theorem inpass_hops_attained :
    StrictMono (![2, 5, 9] : Fin 3 → ℕ) ∧
      (∀ i, (![2, 5, 9] : Fin 3 → ℕ) i ∈ ({2, 5, 9} : Finset ℕ)) ∧
      ({2, 5, 9} : Finset ℕ).card = 2 + 1 := by
  refine ⟨?_, by decide, by decide⟩
  rw [Fin.strictMono_iff_lt_succ]
  decide

end JubileeV6.M17

end

#print axioms JubileeV6.M17.Lip.comp
#print axioms JubileeV6.M17.step_upper
#print axioms JubileeV6.M17.step_lower
#print axioms JubileeV6.M17.step_bracket_attained
#print axioms JubileeV6.M17.unit_block_annihilates
#print axioms JubileeV6.M17.propagation_upper
#print axioms JubileeV6.M17.propagation_lower
#print axioms JubileeV6.M17.lipschitz_propagation_bracket
#print axioms JubileeV6.M17.propagation_drift
#print axioms JubileeV6.M17.upper_attained
#print axioms JubileeV6.M17.lower_attained
#print axioms JubileeV6.M17.gate_stable
#print axioms JubileeV6.M17.gate_threshold_sharp
#print axioms JubileeV6.M17.prefix_exact_any_blocks
#print axioms JubileeV6.M17.silent_writer_exact
#print axioms JubileeV6.M17.cascade_upper
#print axioms JubileeV6.M17.cascade_fired_eq
#print axioms JubileeV6.M17.cascade_lower
#print axioms JubileeV6.M17.loE_spike_pos
#print axioms JubileeV6.M17.cascade_survives
#print axioms JubileeV6.M17.cm_admissible
#print axioms JubileeV6.M17.margin_strictness_necessary
#print axioms JubileeV6.M17.rot_lip
#print axioms JubileeV6.M17.norm_survives_readout_erased
#print axioms JubileeV6.M17.rms_scale_invariant
#print axioms JubileeV6.M17.rms_eps0_eq_iff
#print axioms JubileeV6.M17.rms_injective
#print axioms JubileeV6.M17.collinear_pheromone_erased
#print axioms JubileeV6.M17.pheromone_survives_iff_eps0
#print axioms JubileeV6.M17.pheromone_survives_eps_pos
#print axioms JubileeV6.M17.rms_eps0_not_lipschitz
#print axioms JubileeV6.M17.rms1d_witness
#print axioms JubileeV6.M17.pheromone_orthogonal_survives
#print axioms JubileeV6.M17.inpass_hops_le_layers
#print axioms JubileeV6.M17.inpass_hops_attained