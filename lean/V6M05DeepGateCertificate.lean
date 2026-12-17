import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# V6-M05 (Wall 1) — Deep NeuroGenesis Replay-Free Gate-Closure Certificate

Stage-1 (A01 `off_gate`, C01 `excise_closed_unit_zero_drift`) proved: *if* a unit's gate is
closed **along the replayed trajectory**, excising it causes zero collateral drift. Checking that
hypothesis for a perturbed input requires a full replay. This module removes the replay:

* `gate_closed_on_ball` — one cold reference evaluation plus Lipschitz constants certifies the
  gate closed on the whole upstream ball `dist x x₀ ≤ ρ`, via the margin
  `σ(Φ x₀) + G·K·ρ < τ` (gate opens iff `τ ≤ σ`).
* `margin_iff` — the margin is **exact**: it holds iff every `K`-Lipschitz upstream map and
  `G`-Lipschitz score with reference score `s₀` keeps the gate closed on the ball. Hence at
  equality `s₀ + G·K·ρ = τ` there is a countermodel (`boundary_opens`).
* `run_lip`, `residual_step_lip`, `tube_eq_prod` — the deep constant is the product of
  per-layer constants, matching the engine's `radii` drift tube `(1 + n·l)·r + b` with `b = 0`.
* `deep_gate_certificate` — certificate ⇒ zero collateral drift at **every** layer for **every**
  input in the ball, with no replay.
* `bank_certificate`, `certified_cut_order_free` — many certified units excised at once;
  any excision order (in particular all `k!` permutations) gives the identical stream.
* `inner_score_lip`, `inner_score_lip_attained` — a linear gate row `w` has exact constant `‖w‖`.
* `equality_countermodel`, `strict_certificate_witness` — concrete depth-2 instance: at equality
  the gate opens at the ball boundary with drift `1`; with strict margin the ball is drift-free
  while the same unit still fires outside the ball (non-degenerate).
-/

set_option autoImplicit false

namespace V6M05

open scoped BigOperators RealInnerProductSpace

noncomputable section

/-! ## Lipschitz calculus (plain real constants) -/

/-- `K`-Lipschitz with a real constant. -/
def Lip {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] (K : ℝ) (f : α → β) : Prop :=
  ∀ x y, dist (f x) (f y) ≤ K * dist x y

/-- Composition multiplies constants. -/
theorem lip_comp {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {K M : ℝ} {f : α → β} {g : β → γ}
    (hf : Lip K f) (hg : Lip M g) (hM : 0 ≤ M) : Lip (M * K) (g ∘ f) := by
  intro x y
  show dist (g (f x)) (g (f y)) ≤ M * K * dist x y
  calc dist (g (f x)) (g (f y)) ≤ M * dist (f x) (f y) := hg _ _
    _ ≤ M * (K * dist x y) := mul_le_mul_of_nonneg_left (hf x y) hM
    _ = M * K * dist x y := by ring

/-- Affine real maps `y ↦ a + c·y`, `c ≥ 0`, are exactly `c`-Lipschitz. -/
theorem affine_lip (a c : ℝ) (hc : 0 ≤ c) : Lip c (fun y : ℝ => a + c * y) := by
  intro x y
  show dist (a + c * x) (a + c * y) ≤ c * dist x y
  rw [Real.dist_eq, Real.dist_eq, show a + c * x - (a + c * y) = c * (x - y) by ring,
    abs_mul, abs_of_nonneg hc]

/-- Residual block `h ↦ h + f h` with an `l`-Lipschitz branch is `(1 + l)`-Lipschitz
(the engine's per-sublayer factor `1 + n·l`). -/
theorem residual_step_lip {V : Type*} [SeminormedAddCommGroup V] {l : ℝ} {f : V → V}
    (hf : Lip l f) : Lip (1 + l) (fun h => h + f h) := by
  intro x y
  show dist (x + f x) (y + f y) ≤ (1 + l) * dist x y
  have e : (x + f x) - (y + f y) = (x - y) + (f x - f y) := by abel
  have hfx : ‖f x - f y‖ ≤ l * ‖x - y‖ := by
    have := hf x y
    rwa [dist_eq_norm, dist_eq_norm] at this
  calc dist (x + f x) (y + f y) = ‖(x - y) + (f x - f y)‖ := by rw [dist_eq_norm, e]
    _ ≤ ‖x - y‖ + ‖f x - f y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + l * ‖x - y‖ := by linarith
    _ = (1 + l) * dist x y := by rw [dist_eq_norm]; ring

/-- A linear gate row `σ h = ⟪w, h⟫` is `‖w‖`-Lipschitz. -/
theorem inner_score_lip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : E) :
    Lip ‖w‖ (fun h : E => ⟪w, h⟫) := by
  intro x y
  show dist ⟪w, x⟫ ⟪w, y⟫ ≤ ‖w‖ * dist x y
  rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]
  exact abs_real_inner_le_norm w (x - y)

/-- The constant `‖w‖` is attained (displacement along `w`), so it cannot be lowered. -/
theorem inner_score_lip_attained {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) : dist ⟪w, w⟫ ⟪w, (0 : E)⟫ = ‖w‖ * dist w 0 := by
  rw [Real.dist_eq, inner_zero_right, sub_zero, real_inner_self_eq_norm_sq, dist_zero_right,
    abs_of_nonneg (by positivity)]
  ring

/-! ## Single-gate margin certificate and its exact converse -/

/-- **M05-1 (Replay-free ball closure).** One reference evaluation `σ(Φ x₀)` and the constants
`K, G` certify the gate closed (`σ < τ`) for every input within `ρ` of `x₀`. -/
theorem gate_closed_on_ball {α V : Type*} [PseudoMetricSpace α] [PseudoMetricSpace V]
    (Φ : α → V) (σ : V → ℝ) (K G ρ τ : ℝ) (x₀ : α)
    (hΦ : Lip K Φ) (hσ : Lip G σ) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (cert : σ (Φ x₀) + G * K * ρ < τ) :
    ∀ x, dist x x₀ ≤ ρ → σ (Φ x) < τ := by
  intro x hx
  have h1 : σ (Φ x) - σ (Φ x₀) ≤ G * dist (Φ x) (Φ x₀) := by
    have := hσ (Φ x) (Φ x₀)
    rw [Real.dist_eq] at this
    exact le_trans (le_abs_self _) this
  have h2 : dist (Φ x) (Φ x₀) ≤ K * ρ :=
    le_trans (hΦ x x₀) (mul_le_mul_of_nonneg_left hx hK)
  have h3 : G * dist (Φ x) (Φ x₀) ≤ G * (K * ρ) := mul_le_mul_of_nonneg_left h2 hG
  have e : G * (K * ρ) = G * K * ρ := by ring
  linarith

/-- **M05-2 (Exactness: certificate ⇔ worst-case closure).** Over all `K`-Lipschitz upstream
maps and `G`-Lipschitz scores with reference score `s₀`, the gate stays closed on the closed
`ρ`-ball **iff** `s₀ + G·K·ρ < τ`. No smaller margin is sound. -/
theorem margin_iff (s₀ G K ρ τ : ℝ) (hG : 0 ≤ G) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) :
    (∀ Φ σ : ℝ → ℝ, Lip K Φ → Lip G σ → σ (Φ 0) = s₀ →
        ∀ x : ℝ, dist x 0 ≤ ρ → σ (Φ x) < τ) ↔
      s₀ + G * K * ρ < τ := by
  constructor
  · intro h
    have hΦ : Lip K (fun x : ℝ => 0 + K * x) := affine_lip 0 K hK
    have hσ : Lip G (fun y : ℝ => s₀ + G * y) := affine_lip s₀ G hG
    have hb : dist ρ (0 : ℝ) ≤ ρ := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ]
    have := h (fun x => 0 + K * x) (fun y => s₀ + G * y) hΦ hσ (by simp) ρ hb
    have e : s₀ + G * (0 + K * ρ) = s₀ + G * K * ρ := by ring
    rw [← e]
    exact this
  · intro cert Φ σ hΦ hσ h0 x hx
    exact gate_closed_on_ball Φ σ K G ρ τ 0 hΦ hσ hG hK (by rw [h0]; exact cert) x hx

/-- **M05-2′ (Countermodel at equality).** If `τ ≤ s₀ + G·K·ρ` (in particular at equality) the
affine instance opens the gate at the ball boundary `x = ρ`. -/
theorem boundary_opens (s₀ G K ρ τ : ℝ) (hρ : 0 ≤ ρ) (hle : τ ≤ s₀ + G * K * ρ) :
    dist ρ (0 : ℝ) ≤ ρ ∧ (fun y : ℝ => s₀ + G * y) ((fun x : ℝ => K * x) 0) = s₀ ∧
      τ ≤ (fun y : ℝ => s₀ + G * y) ((fun x : ℝ => K * x) ρ) := by
  refine ⟨by rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ], by simp, ?_⟩
  show τ ≤ s₀ + G * (K * ρ)
  have e : G * (K * ρ) = G * K * ρ := by ring
  rw [e]
  exact hle

/-! ## Deep residual stream with data-dependent gated units -/

/-- A deep NeuroGenesis unit: reads and writes at `layer`; gate opens iff `tau ≤ score h`. -/
structure GateUnit (V : Type*) where
  layer : ℕ
  score : V → ℝ
  tau : ℝ
  write : V → V

/-- The unit's residual write: exactly `0` while its gate is closed. -/
def GateUnit.delta {V : Type*} [Zero V] (u : GateUnit V) (h : V) : V :=
  if u.tau ≤ u.score h then u.write h else 0

/-- Sum of the bank's writes at layer `l`. -/
def side {V : Type*} [AddCommGroup V] (bank : List (GateUnit V)) (l : ℕ) (h : V) : V :=
  (bank.map (fun u => if u.layer = l then u.delta h else 0)).sum

/-- One deep layer: frozen block `F k` plus the bank's side channel. -/
def step {V : Type*} [AddCommGroup V] (F : ℕ → V → V) (bank : List (GateUnit V)) (k : ℕ)
    (h : V) : V :=
  F k h + side bank k h

/-- Residual stream after `n` layers. -/
def run {V : Type*} [AddCommGroup V] (F : ℕ → V → V) (bank : List (GateUnit V)) : ℕ → V → V
  | 0, h => h
  | n + 1, h => step F bank n (run F bank n h)

lemma side_cons {V : Type*} [AddCommGroup V] (a : GateUnit V) (bank : List (GateUnit V))
    (l : ℕ) (h : V) :
    side (a :: bank) l h = (if a.layer = l then a.delta h else 0) + side bank l h := by
  simp [side]

/-- Excision with a single closure fact at the unit's own layer (the data-dependent-gate form of
the Stage-1 trajectory lemma; restated here only as infrastructure for M05-3/M05-4). -/
lemma excise_of_closed {V : Type*} [AddCommGroup V] (F : ℕ → V → V) (a : GateUnit V)
    (bank : List (GateUnit V)) (h : V) (hc : a.delta (run F bank a.layer h) = 0) :
    ∀ n, run F (a :: bank) n h = run F bank n h
  | 0 => rfl
  | n + 1 => by
    have ih := excise_of_closed F a bank h hc n
    show step F (a :: bank) n (run F (a :: bank) n h) = step F bank n (run F bank n h)
    rw [ih]
    unfold step
    rw [side_cons]
    by_cases hl : a.layer = n
    · subst hl
      simp [hc]
    · simp [hl]

/-- **Deep constant.** If every layer is `L k`-Lipschitz then `n` layers are
`∏_{k<n} L k`-Lipschitz. -/
theorem run_lip {V : Type*} [SeminormedAddCommGroup V] (F : ℕ → V → V)
    (bank : List (GateUnit V)) (L : ℕ → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hstep : ∀ k, Lip (L k) (step F bank k)) :
    ∀ n, Lip (∏ k ∈ Finset.range n, L k) (run F bank n)
  | 0 => by
    intro x y
    simp [run]
  | n + 1 => by
    intro x y
    rw [Finset.prod_range_succ]
    have ih := run_lip F bank L hL hstep n x y
    calc dist (run F bank (n + 1) x) (run F bank (n + 1) y)
        = dist (step F bank n (run F bank n x)) (step F bank n (run F bank n y)) := rfl
      _ ≤ L n * dist (run F bank n x) (run F bank n y) := hstep n _ _
      _ ≤ L n * ((∏ k ∈ Finset.range n, L k) * dist x y) :=
          mul_le_mul_of_nonneg_left ih (hL n)
      _ = (∏ k ∈ Finset.range n, L k) * L n * dist x y := by ring

/-- Engine drift tube `r_{k+1} = c_k · r_k` (the `radii` recurrence with `b = 0`). -/
def tube (c : ℕ → ℝ) (r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | n + 1 => c n * tube c r₀ n

/-- **Production bridge.** The `b = 0` drift tube is exactly `r₀ · ∏ c_k`, so the deep margin
`G · ∏ L_k · ρ` equals `G · radii(ρ)[ℓ]`. -/
theorem tube_eq_prod (c : ℕ → ℝ) (r₀ : ℝ) :
    ∀ n, tube c r₀ n = r₀ * ∏ k ∈ Finset.range n, c k
  | 0 => by simp [tube]
  | n + 1 => by
    rw [Finset.prod_range_succ]
    show c n * tube c r₀ n = _
    rw [tube_eq_prod c r₀ n]
    ring

/-- **M05-3 (Deep replay-free certificate ⇒ zero collateral drift).** One cold forward of the
bank-without-`a` at the reference `x₀` and the margin
`σ_a(run x₀) + G · ∏_{k<ℓ} L_k · ρ < τ_a` give identical residual streams, at every layer, with
and without unit `a`, for every input in the ball — no replay of perturbed inputs. -/
theorem deep_gate_certificate {V : Type*} [SeminormedAddCommGroup V]
    (F : ℕ → V → V) (a : GateUnit V) (bank : List (GateUnit V))
    (L : ℕ → ℝ) (hL : ∀ k, 0 ≤ L k) (hstep : ∀ k, Lip (L k) (step F bank k))
    (G ρ : ℝ) (hG : 0 ≤ G) (hσ : Lip G a.score) (x₀ : V)
    (cert : a.score (run F bank a.layer x₀) +
        G * (∏ k ∈ Finset.range a.layer, L k) * ρ < a.tau) :
    ∀ x, dist x x₀ ≤ ρ → ∀ n, run F (a :: bank) n x = run F bank n x := by
  intro x hx n
  apply excise_of_closed
  have hclosed := gate_closed_on_ball (run F bank a.layer) a.score _ G ρ a.tau x₀
    (run_lip F bank L hL hstep a.layer) hσ hG (Finset.prod_nonneg fun k _ => hL k) cert x hx
  have hn : ¬ a.tau ≤ a.score (run F bank a.layer x) := not_le.mpr hclosed
  unfold GateUnit.delta
  simp [hn]

/-- **M05-4 (Bank certificate).** Every unit of `cut` certified against the cold stream of the
kept bank `rest` ⇒ excising all of `cut` at once is drift-free on the ball. -/
theorem bank_certificate {V : Type*} [SeminormedAddCommGroup V]
    (F : ℕ → V → V) (rest : List (GateUnit V)) (L : ℕ → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hstep : ∀ k, Lip (L k) (step F rest k)) (G : GateUnit V → ℝ) (ρ : ℝ) (x₀ : V)
    (cut : List (GateUnit V))
    (hcert : ∀ u ∈ cut, 0 ≤ G u ∧ Lip (G u) u.score ∧
      u.score (run F rest u.layer x₀) + G u * (∏ k ∈ Finset.range u.layer, L k) * ρ < u.tau) :
    ∀ x, dist x x₀ ≤ ρ → ∀ n, run F (cut ++ rest) n x = run F rest n x := by
  intro x hx
  induction cut with
  | nil => intro n; rfl
  | cons u cut ih =>
    have ih' := ih (fun v hv => hcert v (by simp [hv]))
    obtain ⟨hG, hσ, hc⟩ := hcert u (by simp)
    have hopen := gate_closed_on_ball (run F rest u.layer) u.score _ (G u) ρ u.tau x₀
      (run_lip F rest L hL hstep u.layer) hσ hG (Finset.prod_nonneg fun k _ => hL k) hc x hx
    have hclosed : u.delta (run F (cut ++ rest) u.layer x) = 0 := by
      have hn : ¬ u.tau ≤ u.score (run F rest u.layer x) := not_le.mpr hopen
      rw [ih' u.layer]
      unfold GateUnit.delta
      simp [hn]
    intro n
    show run F (u :: (cut ++ rest)) n x = run F rest n x
    rw [excise_of_closed F u (cut ++ rest) x hclosed n, ih' n]

/-- **M05-5 (`k!` order freedom).** Any reordering of a certified cut yields the identical
stream on the ball. -/
theorem certified_cut_order_free {V : Type*} [SeminormedAddCommGroup V]
    (F : ℕ → V → V) (rest : List (GateUnit V)) (L : ℕ → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hstep : ∀ k, Lip (L k) (step F rest k)) (G : GateUnit V → ℝ) (ρ : ℝ) (x₀ : V)
    (cut cut' : List (GateUnit V)) (hp : cut.Perm cut')
    (hcert : ∀ u ∈ cut, 0 ≤ G u ∧ Lip (G u) u.score ∧
      u.score (run F rest u.layer x₀) + G u * (∏ k ∈ Finset.range u.layer, L k) * ρ < u.tau) :
    ∀ x, dist x x₀ ≤ ρ → ∀ n, run F (cut' ++ rest) n x = run F (cut ++ rest) n x := by
  intro x hx n
  rw [bank_certificate F rest L hL hstep G ρ x₀ cut'
      (fun u hu => hcert u (hp.mem_iff.mpr hu)) x hx n,
    bank_certificate F rest L hL hstep G ρ x₀ cut hcert x hx n]

/-! ## Concrete depth-2 witnesses (`ℝ`, `L = (3/2, 2, 1, …)`, `G = 2`, `ρ = 1/2`) -/

/-- Per-layer constants: `L₀ = 3/2`, `L₁ = 2`, identity afterwards. -/
def Lw (k : ℕ) : ℝ := if k = 0 then 3 / 2 else if k = 1 then 2 else 1

/-- Frozen linear trunk `F k h = L_k · h` (attains its constant). -/
def Fw (k : ℕ) (h : ℝ) : ℝ := Lw k * h

/-- Unit at depth 2, score `1 + 2h` (`G = 2`), constant write `1`, threshold `τ`. -/
def unitW (τ : ℝ) : GateUnit ℝ := ⟨2, fun h => 1 + 2 * h, τ, fun _ => 1⟩

lemma Lw_nonneg (k : ℕ) : 0 ≤ Lw k := by
  unfold Lw
  split_ifs <;> norm_num

lemma Fw_step_lip (k : ℕ) : Lip (Lw k) (step Fw [] k) := by
  intro x y
  have := affine_lip 0 (Lw k) (Lw_nonneg k) x y
  simpa [step, side, Fw] using this

lemma prodW : (∏ k ∈ Finset.range 2, Lw k) = 3 := by
  norm_num [Finset.prod_range_succ, Lw]

/-- **M05-6 (Tight countermodel at equality, deep).** With `τ = 4` the certificate value is
exactly `1 + 2·3·(1/2) = 4 = τ`; the boundary input `x = 1/2` opens the depth-2 gate and the
bank with the unit drifts by `1` from the bank without it. -/
theorem equality_countermodel :
    (unitW 4).score (run Fw [] 2 0) + 2 * (∏ k ∈ Finset.range 2, Lw k) * (1 / 2) = 4 ∧
    dist (1 / 2 : ℝ) 0 ≤ 1 / 2 ∧
    (unitW 4).tau ≤ (unitW 4).score (run Fw [] 2 (1 / 2)) ∧
    run Fw [unitW 4] 3 (1 / 2) = 5 / 2 ∧ run Fw [] 3 (1 / 2) = 3 / 2 ∧
    run Fw [unitW 4] 3 (1 / 2) ≠ run Fw [] 3 (1 / 2) := by
  have h1 : run Fw [unitW 4] 3 (1 / 2) = 5 / 2 := by
    norm_num [run, step, side, GateUnit.delta, unitW, Fw, Lw]
  have h2 : run Fw [] 3 (1 / 2) = 3 / 2 := by
    norm_num [run, step, side, Fw, Lw]
  refine ⟨?_, ?_, ?_, h1, h2, ?_⟩
  · rw [prodW]
    norm_num [run, step, side, unitW, Fw, Lw]
  · rw [Real.dist_eq]
    norm_num
  · norm_num [run, step, side, unitW, Fw, Lw]
  · rw [h1, h2]
    norm_num

/-- **M05-7 (Strict-margin realizability, non-degenerate).** With `τ = 5` the certificate
`4 < 5` holds, so every input within `1/2` of `0` has zero drift at every layer; yet the same
unit is live: at `x = 1` it fires and the stream moves from `3` to `4`. -/
theorem strict_certificate_witness :
    (∀ x : ℝ, dist x 0 ≤ 1 / 2 → ∀ n, run Fw [unitW 5] n x = run Fw [] n x) ∧
    run Fw [unitW 5] 3 1 = 4 ∧ run Fw [] 3 1 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · have hσ : Lip 2 (unitW 5).score := affine_lip 1 2 (by norm_num)
    have cert : (unitW 5).score (run Fw [] (unitW 5).layer 0) +
        2 * (∏ k ∈ Finset.range (unitW 5).layer, Lw k) * (1 / 2) < (unitW 5).tau := by
      show (unitW 5).score (run Fw [] 2 0) + 2 * (∏ k ∈ Finset.range 2, Lw k) * (1 / 2) < 5
      rw [prodW]
      norm_num [run, step, side, unitW, Fw, Lw]
    exact deep_gate_certificate Fw (unitW 5) [] Lw Lw_nonneg Fw_step_lip 2 (1 / 2)
      (by norm_num) hσ 0 cert
  · norm_num [run, step, side, GateUnit.delta, unitW, Fw, Lw]
  · norm_num [run, step, side, Fw, Lw]

end

end V6M05

#print axioms V6M05.lip_comp
#print axioms V6M05.affine_lip
#print axioms V6M05.residual_step_lip
#print axioms V6M05.inner_score_lip
#print axioms V6M05.inner_score_lip_attained
#print axioms V6M05.gate_closed_on_ball
#print axioms V6M05.margin_iff
#print axioms V6M05.boundary_opens
#print axioms V6M05.excise_of_closed
#print axioms V6M05.run_lip
#print axioms V6M05.tube_eq_prod
#print axioms V6M05.deep_gate_certificate
#print axioms V6M05.bank_certificate
#print axioms V6M05.certified_cut_order_free
#print axioms V6M05.equality_countermodel
#print axioms V6M05.strict_certificate_witness
