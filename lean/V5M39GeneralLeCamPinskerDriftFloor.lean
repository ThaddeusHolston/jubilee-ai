import Mathlib

/-!
# V5-M39 — General-`n` Le Cam / Pinsker silent-drift floor and bitemporal retention lower bound

Jubilee AI v5.0 (*Operation Complete Horizon*), Stage-2 miner V5-M39, Pillar 7 (Claude).

Upgrades the Stage-1 C07 scout results:

* C07 `p3b_window2_le_cam_floor` is the exact `n = 2`, `ε = 1/8` instance (16 tests by `decide`).
  Here: for **every** finite alphabet, **every** pair of full-support laws, **every** window `n`
  and **every** deterministic test `T` on `n`-windows,
  `falseAlarm + miss ≥ 1 − √(n · KL(p‖q) / 2)` (Le Cam two-point bound + finite Pinsker
  inequality proved from scratch + exact KL tensorization `KL(pⁿ‖qⁿ) = n·KL(p‖q)`).
  For the Bernoulli drift `1/2 → 1/2 + ε` (`0 < ε ≤ 1/4`) every test with false alarm `≤ a`
  and miss `≤ b`, `a + b < 1`, needs `n ≥ 3(1 − a − b)² / (4 ε²)`; at `(a, b) = (1/20, 1/10)`
  this is `n ≥ 867 / (1600 ε²)`.
* Matching upper bound: an explicit threshold test (`cnt ≥ n(1/2 + ε/2)`) has false alarm and
  miss `≤ 1/(n ε²)` (exact second moment of the window count + Chebyshev), so at
  `(α, β) = (0.05, 0.10)` the optimal window satisfies `867/(1600 ε²) ≤ n* ≤ ⌈20/ε²⌉`:
  `n* = Θ(1/ε²)` is proved in Lean, both sides.
* C07 `p3a_supersession_retention_lower_bound` *assumes* the store answers `vs[k]?`. Here the
  answer is *derived* from excision semantics: arbitrary excision patterns over the revocable
  suffix of a chain on top of a permanent (non-revocable) committed base. We prove: the answers
  determine every genuine active chain (so every excision-correct store is injective on them),
  a tight state-count bound `Vʳ ≤ |O|` (attained), necessity of the genuine-overwrite
  hypothesis, soundness of compaction at commitment (ancestors of a committed version may be
  dropped, non-injectively), and failure of every latest-only compaction before commitment.

No proof holes, no custom axioms, no compiler-trusted decision procedures, no compiled-code
overrides; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound` (or none).
-/

open Finset

namespace JubileeV5.M39

noncomputable section

/-! ## Part A. Finite Le Cam, finite Pinsker, tensorized KL -/

section Finite

variable {Ω : Type*} [Fintype Ω]

/-- False-alarm mass: probability under the no-drift law `p` that the test `T` raises an alarm. -/
def falseAlarm (p : Ω → ℝ) (T : Ω → Bool) : ℝ := ∑ ω, if T ω then p ω else 0

/-- Miss mass: probability under the drifted law `q` that the test `T` stays silent. -/
def miss (q : Ω → ℝ) (T : Ω → Bool) : ℝ := ∑ ω, if T ω then 0 else q ω

/-- `ℓ¹` distance (twice the total-variation distance). -/
def l1 (p q : Ω → ℝ) : ℝ := ∑ ω, |p ω - q ω|

/-- Kullback–Leibler divergence of finite full-support laws (natural log). -/
def kl (p q : Ω → ℝ) : ℝ := ∑ ω, p ω * Real.log (p ω / q ω)

theorem min_eq_half_sub_abs (x y : ℝ) : min x y = (x + y - |x - y|) / 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- **Le Cam two-point bound.** Every test errs (false alarm + miss) at least `1 − TV`. -/
theorem le_cam_two_point (p q : Ω → ℝ) (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    (T : Ω → Bool) : 1 - l1 p q / 2 ≤ falseAlarm p T + miss q T := by
  have key : ∀ ω ∈ (univ : Finset Ω), (p ω + q ω - |p ω - q ω|) / 2 ≤
      (if T ω then p ω else 0) + (if T ω then 0 else q ω) := by
    intro ω _
    rw [← min_eq_half_sub_abs]
    cases T ω <;> simp
  have hsum := Finset.sum_le_sum key
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp1, hq1,
    Finset.sum_add_distrib] at hsum
  unfold falseAlarm miss l1
  linarith

/-! ### The scalar Pinsker inequality `3(x−1)² ≤ (4+2x)(x log x − x + 1)` -/

/-- `k(x) = (x + 1) log x − 2 (x − 1)`; `k' = log x + 1/x − 1 ≥ 0`. -/
def kFun (x : ℝ) : ℝ := (x + 1) * Real.log x - 2 * (x - 1)

/-- `h(x) = (4 + 2x)(x log x − x + 1) − 3 (x − 1)²`; `h' = 4 k`. -/
def hFun (x : ℝ) : ℝ := (4 + 2 * x) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2

theorem kFun_one : kFun 1 = 0 := by simp [kFun]

theorem hFun_one : hFun 1 = 0 := by simp [hFun]

theorem hasDerivAt_kFun {x : ℝ} (hx : 0 < x) :
    HasDerivAt kFun (Real.log x + 1 / x - 1) x := by
  have h1 := ((hasDerivAt_id' x).add_const 1).mul (Real.hasDerivAt_log hx.ne')
  have h2 := ((hasDerivAt_id' x).sub_const 1).const_mul (2 : ℝ)
  have h3 := h1.sub h2
  exact h3.congr_deriv (by field_simp; ring)

theorem kFun_monotoneOn : MonotoneOn kFun (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro x hx
    exact (hasDerivAt_kFun hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hasDerivAt_kFun hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_kFun hx).deriv]
    have h := Real.one_sub_inv_le_log_of_pos hx
    rw [one_div]
    linarith

theorem hasDerivAt_hFun {x : ℝ} (hx : 0 < x) : HasDerivAt hFun (4 * kFun x) x := by
  have hA := ((Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id' x)).add_const 1
  have hB := ((hasDerivAt_id' x).const_mul (2 : ℝ)).const_add 4
  have hC := (((hasDerivAt_id' x).sub_const 1).pow 2).const_mul (3 : ℝ)
  have hD := (hB.mul hA).sub hC
  exact hD.congr_deriv (by simp only [Pi.sub_apply, kFun]; push_cast; ring)

theorem hFun_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ hFun x := by
  rcases le_total 1 x with h | h
  · have hmono : MonotoneOn hFun (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · intro y hy
        exact (hasDerivAt_hFun (lt_of_lt_of_le one_pos hy)).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        exact (hasDerivAt_hFun (lt_trans one_pos hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hasDerivAt_hFun (lt_trans one_pos hy)).deriv]
        have hk : kFun 1 ≤ kFun y :=
          kFun_monotoneOn (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (lt_trans one_pos hy)) hy.le
        rw [kFun_one] at hk
        linarith
    have h1 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
    rw [hFun_one] at h1
    exact h1
  · have hanti : AntitoneOn hFun (Set.Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      · intro y hy
        exact (hasDerivAt_hFun hy.1).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        exact (hasDerivAt_hFun hy.1).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        rw [(hasDerivAt_hFun hy.1).deriv]
        have hk : kFun y ≤ kFun 1 := kFun_monotoneOn hy.1 (Set.mem_Ioi.2 one_pos) hy.2.le
        rw [kFun_one] at hk
        linarith
    have h1 := hanti (Set.mem_Ioc.2 ⟨hx, h⟩) (Set.mem_Ioc.2 ⟨one_pos, le_rfl⟩) h
    rw [hFun_one] at h1
    exact h1

/-- **Scalar Pinsker inequality** for the likelihood ratio `x > 0`. -/
theorem pinsker_scalar {x : ℝ} (hx : 0 < x) :
    3 * (x - 1) ^ 2 ≤ (4 + 2 * x) * (x * Real.log x - x + 1) := by
  have h := hFun_nonneg hx
  unfold hFun at h
  linarith

/-- Termwise form used in the weighted Cauchy–Schwarz step. -/
theorem pinsker_term {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| ^ 2 / (b * (4 + 2 * (a / b)) / 3) ≤ a * Real.log (a / b) - a + b := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 < x ∧ a = b * x :=
    ⟨a / b, div_pos ha hb, by field_simp⟩
  rw [mul_div_cancel_left₀ x hb.ne']
  have hs := pinsker_scalar hx
  have hden : 0 < b * (4 + 2 * x) / 3 := div_pos (mul_pos hb (by linarith)) (by norm_num)
  rw [div_le_iff₀ hden, sq_abs]
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ b ^ 2 / 3)
  linear_combination hm

/-- **Finite Pinsker inequality** `‖p − q‖₁² ≤ 2 KL(p‖q)` for full-support laws. -/
theorem pinsker (p q : Ω → ℝ) (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1) : l1 p q ^ 2 ≤ 2 * kl p q := by
  let w : Ω → ℝ := fun ω => q ω * (4 + 2 * (p ω / q ω)) / 3
  have hwpos : ∀ ω ∈ (univ : Finset Ω), 0 < w ω := fun ω _ =>
    div_pos (mul_pos (hq ω) (by linarith [div_pos (hp ω) (hq ω)])) (by norm_num)
  have hwsum : ∑ ω, w ω = 2 := by
    have hw : ∀ ω ∈ (univ : Finset Ω), w ω = (4 * q ω + 2 * p ω) / 3 := fun ω _ => by
      simp only [w]
      field_simp [(hq ω).ne']
    rw [Finset.sum_congr rfl hw, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hp1, hq1]
    norm_num
  have hcs := Finset.sq_sum_div_le_sum_sq_div (univ : Finset Ω) (fun ω => |p ω - q ω|) hwpos
  have hterm : ∑ ω, |p ω - q ω| ^ 2 / w ω ≤
      ∑ ω, (p ω * Real.log (p ω / q ω) - p ω + q ω) :=
    Finset.sum_le_sum (fun ω _ => pinsker_term (hp ω) (hq ω))
  have hkl : ∑ ω, (p ω * Real.log (p ω / q ω) - p ω + q ω) = kl p q := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1]
    unfold kl
    ring
  rw [hwsum] at hcs
  unfold l1
  linarith

/-- **Le Cam + Pinsker.** `falseAlarm + miss ≥ 1 − √(KL/2)` for every test. -/
theorem le_cam_pinsker (p q : Ω → ℝ) (hp : ∀ ω, 0 < p ω) (hq : ∀ ω, 0 < q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1) (T : Ω → Bool) :
    1 - Real.sqrt (kl p q / 2) ≤ falseAlarm p T + miss q T := by
  have h1 := le_cam_two_point p q hp1 hq1 T
  have h2 := pinsker p q hp hq hp1 hq1
  have h3 : l1 p q / 2 ≤ Real.sqrt (kl p q / 2) :=
    Real.le_sqrt_of_sq_le (by linear_combination h2 / 4)
  linarith

/-- False alarm and miss of the same law partition its mass. -/
theorem falseAlarm_add_miss (q : Ω → ℝ) (T : Ω → Bool) :
    falseAlarm q T + miss q T = ∑ ω, q ω := by
  unfold falseAlarm miss
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  cases T ω <;> simp

end Finite

/-! ### Windows of `n` i.i.d. observations -/

section Window

variable {α : Type*} [Fintype α]

/-- The i.i.d. law of an `n`-window. -/
def iid (p : α → ℝ) (n : ℕ) : (Fin n → α) → ℝ := fun ω => ∏ i, p (ω i)

omit [Fintype α] in
theorem iid_pos {p : α → ℝ} (hp : ∀ a, 0 < p a) (n : ℕ) (ω : Fin n → α) : 0 < iid p n ω :=
  Finset.prod_pos (fun i _ => hp (ω i))

theorem sum_iid {p : α → ℝ} (hp1 : ∑ a, p a = 1) (n : ℕ) : ∑ ω, iid p n ω = 1 := by
  unfold iid
  rw [← Fintype.sum_pow, hp1, one_pow]

/-- One-coordinate marginal of the i.i.d. window law. -/
theorem sum_iid_mul (p : α → ℝ) (hp1 : ∑ a, p a = 1) (n : ℕ) (i : Fin n) (g : α → ℝ) :
    ∑ ω : Fin n → α, iid p n ω * g (ω i) = ∑ a, p a * g a := by
  classical
  let F : Fin n → α → ℝ := fun j a => if j = i then p a * g a else p a
  have hF : ∀ ω : Fin n → α, iid p n ω * g (ω i) = ∏ j, F j (ω j) := by
    intro ω
    have : ∀ j, F j (ω j) = p (ω j) * (if j = i then g (ω j) else 1) := by
      intro j
      by_cases h : j = i <;> simp [F, h]
    rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_mul_distrib,
      Finset.prod_ite_eq' univ i (fun j => g (ω j))]
    simp [iid]
  rw [Finset.sum_congr rfl (fun ω _ => hF ω), ← Fintype.prod_sum]
  have hcol : ∀ j, ∑ a, F j a = if j = i then ∑ a, p a * g a else 1 := by
    intro j
    by_cases h : j = i <;> simp [F, h, hp1]
  rw [Finset.prod_congr rfl (fun j _ => hcol j), Finset.prod_ite_eq' univ i]
  simp

/-- **KL tensorization.** `KL(pⁿ ‖ qⁿ) = n · KL(p ‖ q)`. -/
theorem kl_iid {p q : α → ℝ} (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (hp1 : ∑ a, p a = 1) (n : ℕ) : kl (iid p n) (iid q n) = n * kl p q := by
  unfold kl
  have hlog : ∀ ω : Fin n → α,
      Real.log (iid p n ω / iid q n ω) = ∑ i, Real.log (p (ω i) / q (ω i)) := by
    intro ω
    unfold iid
    rw [← Finset.prod_div_distrib, Real.log_prod]
    intro i _
    exact (div_pos (hp _) (hq _)).ne'
  simp_rw [hlog, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [show (∑ i : Fin n, ∑ ω : Fin n → α, iid p n ω * Real.log (p (ω i) / q (ω i))) =
      ∑ _i : Fin n, ∑ a, p a * Real.log (p a / q a) from
    Finset.sum_congr rfl (fun i _ => sum_iid_mul p hp1 n i (fun a => Real.log (p a / q a)))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

/-- **General-`n` Le Cam / Pinsker silent-drift floor.** For every window length `n` and every
deterministic test `T` on `n`-windows, `falseAlarm + miss ≥ 1 − √(n · KL(p‖q) / 2)`. -/
theorem window_floor {p q : α → ℝ} (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) (n : ℕ) (T : (Fin n → α) → Bool) :
    1 - Real.sqrt (n * kl p q / 2) ≤ falseAlarm (iid p n) T + miss (iid q n) T := by
  have h := le_cam_pinsker (iid p n) (iid q n) (iid_pos hp n) (iid_pos hq n)
    (sum_iid hp1 n) (sum_iid hq1 n) T
  rwa [kl_iid hp hq hp1] at h

/-- **Sample-complexity floor.** A window-`n` test with false alarm `≤ a`, miss `≤ b`,
`a + b < 1`, forces `2 (1 − a − b)² ≤ n · KL(p‖q)`. -/
theorem window_sample_complexity {p q : α → ℝ} (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) (n : ℕ) (T : (Fin n → α) → Bool)
    (a b : ℝ) (hfa : falseAlarm (iid p n) T ≤ a) (hmiss : miss (iid q n) T ≤ b)
    (hab : a + b < 1) : 2 * (1 - (a + b)) ^ 2 ≤ n * kl p q := by
  have h := window_floor hp hq hp1 hq1 n T
  have hs : 1 - (a + b) ≤ Real.sqrt (n * kl p q / 2) := by linarith
  have hsq := (Real.le_sqrt' (by linarith)).mp hs
  linarith

end Window

/-! ### Bernoulli silent drift `1/2 → 1/2 + ε` -/

/-- Bernoulli law on `Bool` with mean `m`. -/
def bern (m : ℝ) : Bool → ℝ := fun b => if b then m else 1 - m

theorem bern_pos {m : ℝ} (h0 : 0 < m) (h1 : m < 1) (b : Bool) : 0 < bern m b := by
  cases b <;> simp [bern] <;> linarith

theorem bern_sum (m : ℝ) : ∑ b, bern m b = 1 := by
  rw [Fintype.sum_bool]
  simp only [bern, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Per-sample KL of the drift: `KL(Bern(1/2) ‖ Bern(1/2+ε)) ≤ 2ε² / (1 − 4ε²)`. -/
theorem kl_bern_half_le (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 1 / 2) :
    kl (bern (1 / 2)) (bern (1 / 2 + ε)) ≤ 2 * ε ^ 2 / (1 - 4 * ε ^ 2) := by
  unfold kl
  rw [Fintype.sum_bool]
  simp only [bern, ↓reduceIte, Bool.false_eq_true]
  have e1 : (1 / 2 + ε : ℝ) ≠ 0 := by positivity
  have e2 : (1 - (1 / 2 + ε) : ℝ) ≠ 0 := by intro h; linarith
  have hden : 0 < 1 - 4 * ε ^ 2 := by nlinarith
  have hA : 0 < (1 / 2 : ℝ) / (1 / 2 + ε) := by positivity
  have hB : 0 < (1 - 1 / 2 : ℝ) / (1 - (1 / 2 + ε)) := div_pos (by norm_num) (by linarith)
  have hsum : (1 / 2 : ℝ) * Real.log ((1 / 2) / (1 / 2 + ε)) +
      (1 - 1 / 2) * Real.log ((1 - 1 / 2) / (1 - (1 / 2 + ε))) =
      (1 / 2) * Real.log ((1 / 2) / (1 / 2 + ε) * ((1 - 1 / 2) / (1 - (1 / 2 + ε)))) := by
    rw [Real.log_mul hA.ne' hB.ne']
    ring
  rw [hsum]
  have hle := Real.log_le_sub_one_of_pos (mul_pos hA hB)
  have e3 : (1 + 2 * ε : ℝ) ≠ 0 := by positivity
  have e4 : (1 - 2 * ε : ℝ) ≠ 0 := by intro h; linarith
  have f1 : (1 / 2 : ℝ) / (1 / 2 + ε) = 1 / (1 + 2 * ε) := by
    rw [div_eq_div_iff e1 e3]; ring
  have f2 : (1 - 1 / 2 : ℝ) / (1 - (1 / 2 + ε)) = 1 / (1 - 2 * ε) := by
    rw [div_eq_div_iff e2 e4]; ring
  have hprod : (1 / 2 : ℝ) / (1 / 2 + ε) * ((1 - 1 / 2) / (1 - (1 / 2 + ε))) - 1 =
      4 * ε ^ 2 / (1 - 4 * ε ^ 2) := by
    rw [f1, f2, div_mul_div_comm, one_mul, div_sub_one (mul_ne_zero e3 e4),
      div_eq_div_iff (mul_ne_zero e3 e4) hden.ne']
    ring
  rw [hprod] at hle
  have hr : 2 * ε ^ 2 / (1 - 4 * ε ^ 2) = (1 / 2) * (4 * ε ^ 2 / (1 - 4 * ε ^ 2)) := by ring
  rw [hr]
  linarith

/-- For `ε ≤ 1/4`: per-sample KL `≤ 8ε²/3`. -/
theorem kl_bern_half_le_quad (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) :
    kl (bern (1 / 2)) (bern (1 / 2 + ε)) ≤ 8 * ε ^ 2 / 3 := by
  have h := kl_bern_half_le ε h0 (by linarith)
  have hden : 0 < 1 - 4 * ε ^ 2 := by nlinarith
  have h2 : 2 * ε ^ 2 / (1 - 4 * ε ^ 2) ≤ 8 * ε ^ 2 / 3 := by
    rw [div_le_iff₀ hden]
    have hsq : ε ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg ε) (by linarith : (0 : ℝ) ≤ 1 - 16 * ε ^ 2)]
  linarith

/-- **Bernoulli drift sample-complexity floor** `n* ≥ 3(1 − a − b)² / (4ε²)`. -/
theorem bern_drift_window_lower_bound (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 4) (n : ℕ)
    (T : (Fin n → Bool) → Bool) (a b : ℝ)
    (hfa : falseAlarm (iid (bern (1 / 2)) n) T ≤ a)
    (hmiss : miss (iid (bern (1 / 2 + ε)) n) T ≤ b) (hab : a + b < 1) :
    3 * (1 - (a + b)) ^ 2 / (4 * ε ^ 2) ≤ n := by
  have hp : ∀ x, 0 < bern (1 / 2) x := bern_pos (by norm_num) (by norm_num)
  have hq : ∀ x, 0 < bern (1 / 2 + ε) x := bern_pos (by linarith) (by linarith)
  have h := window_sample_complexity hp hq (bern_sum _) (bern_sum _) n T a b hfa hmiss hab
  have hk := kl_bern_half_le_quad ε h0.le h1
  have hn : (n : ℝ) * kl (bern (1 / 2)) (bern (1 / 2 + ε)) ≤ n * (8 * ε ^ 2 / 3) :=
    mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg n)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Instance `(α, β) = (0.05, 0.10)`: `n* ≥ 867 / (1600 ε²) ≈ 0.5419 / ε²`. -/
theorem bern_drift_alpha05_beta10 (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 4) (n : ℕ)
    (T : (Fin n → Bool) → Bool)
    (hfa : falseAlarm (iid (bern (1 / 2)) n) T ≤ 1 / 20)
    (hmiss : miss (iid (bern (1 / 2 + ε)) n) T ≤ 1 / 10) :
    867 / (1600 * ε ^ 2) ≤ n := by
  have h := bern_drift_window_lower_bound ε h0 h1 n T (1 / 20) (1 / 10) hfa hmiss (by norm_num)
  have he : 3 * (1 - (1 / 20 + 1 / 10 : ℝ)) ^ 2 / (4 * ε ^ 2) = 867 / (1600 * ε ^ 2) := by
    field_simp
    ring
  linarith

/-- At `ε = 1/8` no window `n ≤ 34` reaches `(α, β) = (0.05, 0.10)` (floor `34.68`). -/
theorem bern_eps8_no_window_le_34 (n : ℕ) (hn : n ≤ 34) (T : (Fin n → Bool) → Bool) :
    ¬ (falseAlarm (iid (bern (1 / 2)) n) T ≤ 1 / 20 ∧
      miss (iid (bern (1 / 2 + 1 / 8)) n) T ≤ 1 / 10) := by
  rintro ⟨hfa, hmiss⟩
  have h := bern_drift_alpha05_beta10 (1 / 8) (by norm_num) (by norm_num) n T hfa hmiss
  have hn' : (n : ℝ) ≤ 34 := by exact_mod_cast hn
  norm_num at h
  linarith

/-! ### Matching upper bound: an explicit threshold test (Chebyshev) -/

/-- Number of ones in a window. -/
def cnt {n : ℕ} (ω : Fin n → Bool) : ℝ := ∑ i, if ω i then (1 : ℝ) else 0

/-- Threshold alarm: raise iff the window holds at least `c` ones. -/
def thrTest (n : ℕ) (c : ℝ) : (Fin n → Bool) → Bool := fun ω => decide (c ≤ cnt ω)

/-- Centred indicator `1[b] − m`. -/
def dev (m : ℝ) (b : Bool) : ℝ := (if b then (1 : ℝ) else 0) - m

theorem iid_nonneg {α : Type*} {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (n : ℕ) (ω : Fin n → α) :
    0 ≤ iid p n ω :=
  Finset.prod_nonneg (fun i _ => hp (ω i))

theorem bern_nonneg {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1) (b : Bool) : 0 ≤ bern m b := by
  cases b <;> simp [bern] <;> linarith

/-- Two-coordinate marginal of the i.i.d. window law (independence of distinct coordinates). -/
theorem sum_iid_mul_two (p : Bool → ℝ) (hp1 : ∑ a, p a = 1) (n : ℕ) (i j : Fin n) (hij : i ≠ j)
    (f g : Bool → ℝ) :
    ∑ ω : Fin n → Bool, iid p n ω * (f (ω i) * g (ω j)) =
      (∑ a, p a * f a) * (∑ a, p a * g a) := by
  classical
  let F : Fin n → Bool → ℝ := fun k a =>
    p a * ((if k = i then f a else 1) * (if k = j then g a else 1))
  have hF : ∀ ω : Fin n → Bool, iid p n ω * (f (ω i) * g (ω j)) = ∏ k, F k (ω k) := by
    intro ω
    simp only [F]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' univ i (fun k => f (ω k)), Finset.prod_ite_eq' univ j (fun k => g (ω k))]
    simp [iid]
  rw [Finset.sum_congr rfl (fun ω _ => hF ω), ← Fintype.prod_sum]
  have hcol : ∀ k, ∑ a, F k a =
      (if k = i then ∑ a, p a * f a else 1) * (if k = j then ∑ a, p a * g a else 1) := by
    intro k
    by_cases hi : k = i
    · subst hi
      simp [F, hij]
    · by_cases hj : k = j
      · subst hj
        simp [F, hi]
      · simp only [F, hi, hj, ↓reduceIte, mul_one]
        exact hp1
  rw [Finset.prod_congr rfl (fun k _ => hcol k), Finset.prod_mul_distrib,
    Finset.prod_ite_eq' univ i, Finset.prod_ite_eq' univ j]
  simp

theorem cnt_sub (n : ℕ) (m : ℝ) (ω : Fin n → Bool) : cnt ω - n * m = ∑ i, dev m (ω i) := by
  unfold cnt dev
  rw [Finset.sum_sub_distrib]
  simp

/-- **Second moment of the window count:** `E[(cnt − n m)²] = n m (1 − m)`. -/
theorem second_moment (m : ℝ) (n : ℕ) :
    ∑ ω : Fin n → Bool, iid (bern m) n ω * (cnt ω - n * m) ^ 2 = n * (m * (1 - m)) := by
  classical
  have hp1 := bern_sum m
  have hmean : ∑ a, bern m a * dev m a = 0 := by
    rw [Fintype.sum_bool]
    simp only [bern, dev, ↓reduceIte, Bool.false_eq_true]
    ring
  have hsq : ∑ a, bern m a * (dev m a * dev m a) = m * (1 - m) := by
    rw [Fintype.sum_bool]
    simp only [bern, dev, ↓reduceIte, Bool.false_eq_true]
    ring
  have hexp : ∀ ω : Fin n → Bool, iid (bern m) n ω * (cnt ω - n * m) ^ 2 =
      ∑ i, ∑ j, iid (bern m) n ω * (dev m (ω i) * dev m (ω j)) := by
    intro ω
    rw [cnt_sub, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
  have hij : ∀ i j : Fin n,
      ∑ ω : Fin n → Bool, iid (bern m) n ω * (dev m (ω i) * dev m (ω j)) =
        if i = j then m * (1 - m) else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [ite_eq_left_of_eq_true _ _ (eq_self i), ← hsq]
      exact sum_iid_mul (bern m) hp1 n i (fun a => dev m a * dev m a)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), sum_iid_mul_two (bern m) hp1 n i j h, hmean, zero_mul]
  rw [Finset.sum_congr rfl (fun ω _ => hexp ω)]
  calc ∑ ω : Fin n → Bool, ∑ i, ∑ j, iid (bern m) n ω * (dev m (ω i) * dev m (ω j))
      = ∑ i, ∑ j, ∑ ω : Fin n → Bool, iid (bern m) n ω * (dev m (ω i) * dev m (ω j)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i : Fin n, ∑ j : Fin n, (if i = j then m * (1 - m) else 0) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hij i j))
    _ = n * (m * (1 - m)) := by simp

/-- **Chebyshev, false-alarm side.** -/
theorem chebyshev_falseAlarm (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (n : ℕ) (c : ℝ)
    (hc : n * m < c) :
    falseAlarm (iid (bern m) n) (thrTest n c) ≤ n * (m * (1 - m)) / (c - n * m) ^ 2 := by
  have hd : 0 < c - n * m := by linarith
  have hpos : 0 < (c - n * m) ^ 2 := by positivity
  rw [← second_moment m n, Finset.sum_div]
  unfold falseAlarm
  refine Finset.sum_le_sum (fun ω _ => ?_)
  have hiid := iid_nonneg (bern_nonneg hm0 hm1) n ω
  by_cases h : c ≤ cnt ω
  · have hT : thrTest n c ω = true := by simp [thrTest, h]
    simp only [hT, ↓reduceIte]
    rw [mul_div_assoc]
    refine le_mul_of_one_le_right hiid ?_
    rw [one_le_div hpos]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ cnt ω + c - 2 * (n * m))]
  · have hT : thrTest n c ω = false := by simp [thrTest, h]
    simp only [hT, Bool.false_eq_true, ↓reduceIte]
    exact div_nonneg (mul_nonneg hiid (sq_nonneg _)) hpos.le

/-- **Chebyshev, miss side.** -/
theorem chebyshev_miss (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (n : ℕ) (c : ℝ) (hc : c < n * m) :
    miss (iid (bern m) n) (thrTest n c) ≤ n * (m * (1 - m)) / (n * m - c) ^ 2 := by
  have hd : 0 < n * m - c := by linarith
  have hpos : 0 < (n * m - c) ^ 2 := by positivity
  rw [← second_moment m n, Finset.sum_div]
  unfold miss
  refine Finset.sum_le_sum (fun ω _ => ?_)
  have hiid := iid_nonneg (bern_nonneg hm0 hm1) n ω
  by_cases h : c ≤ cnt ω
  · have hT : thrTest n c ω = true := by simp [thrTest, h]
    simp only [hT, ↓reduceIte]
    exact div_nonneg (mul_nonneg hiid (sq_nonneg _)) hpos.le
  · have hT : thrTest n c ω = false := by simp [thrTest, h]
    simp only [hT, Bool.false_eq_true, ↓reduceIte]
    rw [mul_div_assoc]
    refine le_mul_of_one_le_right hiid ?_
    rw [one_le_div hpos]
    have h' : cnt ω < c := lt_of_not_ge h
    nlinarith [mul_nonneg (sub_nonneg.2 h'.le) (by linarith : (0 : ℝ) ≤ 2 * (n * m) - cnt ω - c)]

/-- **Matching upper bound.** The threshold test `cnt ≥ n (1/2 + ε/2)` has false alarm and miss
both `≤ 1 / (n ε²)`. -/
theorem bern_drift_upper (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) (n : ℕ) (hn : 0 < n) :
    falseAlarm (iid (bern (1 / 2)) n) (thrTest n (n * (1 / 2 + ε / 2))) ≤ 1 / (n * ε ^ 2) ∧
    miss (iid (bern (1 / 2 + ε)) n) (thrTest n (n * (1 / 2 + ε / 2))) ≤ 1 / (n * ε ^ 2) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : (n : ℝ) * ε ^ 2 ≠ 0 := by positivity
  have hne2 : (n : ℝ) * ε / 2 ≠ 0 := by positivity
  constructor
  · have h := chebyshev_falseAlarm (1 / 2) (by norm_num) (by norm_num) n (n * (1 / 2 + ε / 2))
      (by nlinarith [mul_pos hnr h0])
    have hd : (n : ℝ) * (1 / 2 + ε / 2) - n * (1 / 2) = n * ε / 2 := by ring
    rw [hd] at h
    have he : (n : ℝ) * (1 / 2 * (1 - 1 / 2)) / (n * ε / 2) ^ 2 = 1 / (n * ε ^ 2) := by
      rw [div_eq_div_iff (pow_ne_zero 2 hne2) hne]
      ring
    linarith
  · have h := chebyshev_miss (1 / 2 + ε) (by linarith) (by linarith) n (n * (1 / 2 + ε / 2))
      (by nlinarith [mul_pos hnr h0])
    have hd : (n : ℝ) * (1 / 2 + ε) - n * (1 / 2 + ε / 2) = n * ε / 2 := by ring
    rw [hd] at h
    have hle : (n : ℝ) * ((1 / 2 + ε) * (1 - (1 / 2 + ε))) / (n * ε / 2) ^ 2 ≤
        1 / (n * ε ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((n : ℝ) * ε ^ 2)]
    linarith

/-- **Θ(1/ε²) bracket at `(α, β) = (0.05, 0.10)`.** No window below `867/(1600 ε²)` works, and
every window with `n ε² ≥ 20` works (with the explicit threshold test). -/
theorem bern_drift_window_bracket (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 4) :
    (∀ (n : ℕ) (T : (Fin n → Bool) → Bool), falseAlarm (iid (bern (1 / 2)) n) T ≤ 1 / 20 →
        miss (iid (bern (1 / 2 + ε)) n) T ≤ 1 / 10 → 867 / (1600 * ε ^ 2) ≤ n) ∧
    (∀ n : ℕ, 20 ≤ n * ε ^ 2 →
        falseAlarm (iid (bern (1 / 2)) n) (thrTest n (n * (1 / 2 + ε / 2))) ≤ 1 / 20 ∧
        miss (iid (bern (1 / 2 + ε)) n) (thrTest n (n * (1 / 2 + ε / 2))) ≤ 1 / 10) := by
  refine ⟨fun n T hfa hmiss => bern_drift_alpha05_beta10 ε h0 h1 n T hfa hmiss, fun n hn20 => ?_⟩
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      norm_num at hn20
    · exact h
  obtain ⟨hfa, hmiss⟩ := bern_drift_upper ε h0 (by linarith) n hnpos
  have hb : 1 / ((n : ℝ) * ε ^ 2) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hn20
  exact ⟨le_trans hfa hb, by linarith⟩

/-! ### Realizability witnesses (no vacuous hypotheses) -/

/-- The all-ones (AND) alarm on an `n`-window. -/
def allOnes (n : ℕ) : (Fin n → Bool) → Bool := fun ω => decide (∀ i, ω i = true)

theorem falseAlarm_allOnes (p : Bool → ℝ) (n : ℕ) :
    falseAlarm (iid p n) (allOnes n) = p true ^ n := by
  have hterm : ∀ ω : Fin n → Bool, (if allOnes n ω then iid p n ω else 0) =
      ∏ i, (if ω i then p (ω i) else 0) := by
    intro ω
    by_cases h : ∀ i, ω i = true
    · simp [allOnes, iid, h]
    · rw [not_forall] at h
      obtain ⟨i, hi⟩ := h
      have hz : ∏ j, (if ω j then p (ω j) else 0) = 0 :=
        Finset.prod_eq_zero (mem_univ i) (by simp [hi])
      have ha : allOnes n ω = false := by
        simp only [allOnes, decide_eq_false_iff_not]
        exact fun hall => hi (hall i)
      rw [hz, ha]
      rfl
  unfold falseAlarm
  rw [Finset.sum_congr rfl (fun ω _ => hterm ω)]
  rw [show (∑ ω : Fin n → Bool, ∏ i, (if ω i then p (ω i) else 0)) =
      (∑ b : Bool, (if b then p b else 0)) ^ n from
    (Fintype.sum_pow (fun b : Bool => if b then p b else 0) n).symm]
  rw [Fintype.sum_bool]
  simp

theorem miss_allOnes (q : Bool → ℝ) (hq1 : ∑ b, q b = 1) (n : ℕ) :
    miss (iid q n) (allOnes n) = 1 - q true ^ n := by
  have h := falseAlarm_add_miss (iid q n) (allOnes n)
  rw [falseAlarm_allOnes, sum_iid hq1] at h
  linarith

/-- **Concrete nontrivial witness (Le Cam floor).** At `ε = 1/8`, `n = 2`: all hypotheses of
`window_floor` hold, the AND test has false alarm `1/4`, miss `39/64`, total `55/64` (the exact
C07 optimum), the general floor is strictly positive and lies below `55/64`. -/
theorem witness_window_floor_eps8_n2 :
    (∀ x, 0 < bern (1 / 2) x) ∧ (∀ x, 0 < bern (1 / 2 + 1 / 8) x) ∧
    falseAlarm (iid (bern (1 / 2)) 2) (allOnes 2) = 1 / 4 ∧
    miss (iid (bern (1 / 2 + 1 / 8)) 2) (allOnes 2) = 39 / 64 ∧
    0 < 1 - Real.sqrt ((2 : ℕ) * kl (bern (1 / 2)) (bern (1 / 2 + 1 / 8)) / 2) ∧
    1 - Real.sqrt ((2 : ℕ) * kl (bern (1 / 2)) (bern (1 / 2 + 1 / 8)) / 2) ≤ 55 / 64 := by
  have hp : ∀ x, 0 < bern (1 / 2) x := bern_pos (by norm_num) (by norm_num)
  have hq : ∀ x, 0 < bern (1 / 2 + 1 / 8) x := bern_pos (by norm_num) (by norm_num)
  have hfa : falseAlarm (iid (bern (1 / 2)) 2) (allOnes 2) = 1 / 4 := by
    rw [falseAlarm_allOnes]; simp [bern]; norm_num
  have hmiss : miss (iid (bern (1 / 2 + 1 / 8)) 2) (allOnes 2) = 39 / 64 := by
    rw [miss_allOnes _ (bern_sum _)]; simp [bern]; norm_num
  have hk := kl_bern_half_le_quad (1 / 8) (by norm_num) (by norm_num)
  have hfloor := window_floor hp hq (bern_sum _) (bern_sum _) 2 (allOnes 2)
  refine ⟨hp, hq, hfa, hmiss, ?_, ?_⟩
  · have hlt : ((2 : ℕ) : ℝ) * kl (bern (1 / 2)) (bern (1 / 2 + 1 / 8)) / 2 < 1 := by
      push_cast
      nlinarith
    have hs : Real.sqrt (((2 : ℕ) : ℝ) * kl (bern (1 / 2)) (bern (1 / 2 + 1 / 8)) / 2) < 1 :=
      (Real.sqrt_lt' one_pos).mpr (by linarith)
    linarith
  · rw [hfa, hmiss] at hfloor
    linarith

/-- **Concrete witness (sample-complexity hypotheses jointly satisfiable).** The AND test at
`n = 2`, `ε = 1/8` meets `falseAlarm ≤ 1/4`, `miss ≤ 39/64` with `1/4 + 39/64 < 1`, and the
conclusion `3 (9/64)² / (4 (1/8)²) ≤ 2` of `bern_drift_window_lower_bound` is consistent. -/
theorem witness_sample_complexity_hypotheses :
    falseAlarm (iid (bern (1 / 2)) 2) (allOnes 2) ≤ 1 / 4 ∧
    miss (iid (bern (1 / 2 + 1 / 8)) 2) (allOnes 2) ≤ 39 / 64 ∧
    (1 / 4 + 39 / 64 : ℝ) < 1 ∧
    3 * (1 - (1 / 4 + 39 / 64 : ℝ)) ^ 2 / (4 * (1 / 8) ^ 2) ≤ ((2 : ℕ) : ℝ) := by
  obtain ⟨_, _, hfa, hmiss, _, _⟩ := witness_window_floor_eps8_n2
  refine ⟨hfa.le, hmiss.le, by norm_num, by norm_num⟩

/-- **Concrete witness (the `(0.05, 0.10)` hypotheses are satisfiable).** At `ε = 1/8`,
the threshold test on `n = 1280` windows meets false alarm `≤ 1/20` and miss `≤ 1/10`, and the
Lean floor `867 / (1600 ε²) = 34.68 ≤ 1280` is consistent. -/
theorem witness_alpha05_beta10_achieved :
    falseAlarm (iid (bern (1 / 2)) 1280) (thrTest 1280 ((1280 : ℕ) * (1 / 2 + (1 / 8) / 2))) ≤
      1 / 20 ∧
    miss (iid (bern (1 / 2 + 1 / 8)) 1280) (thrTest 1280 ((1280 : ℕ) * (1 / 2 + (1 / 8) / 2))) ≤
      1 / 10 ∧
    867 / (1600 * (1 / 8 : ℝ) ^ 2) ≤ ((1280 : ℕ) : ℝ) := by
  obtain ⟨hfa, hmiss⟩ := bern_drift_upper (1 / 8) (by norm_num) (by norm_num) 1280 (by norm_num)
  have hb : (1 : ℝ) / ((1280 : ℕ) * (1 / 8) ^ 2) = 1 / 20 := by norm_num
  rw [hb] at hfa hmiss
  exact ⟨hfa, by linarith, by norm_num⟩

end

/-! ## Part B. Bitemporal retention lower bound -/

/-- Answer of an active supersession chain. `b` is the permanent (non-revocable) committed
value, `r` the revocable versions (oldest first) layered on top, and `E i = true` means the
revocable version at position `i` has been excised. The answer is the newest surviving
revocable version, else `b`. -/
def ans : Option ℕ → List ℕ → (ℕ → Bool) → Option ℕ
  | b, [], _ => b
  | b, v :: vs, E => ans (if E 0 then b else some v) vs (fun i => E (i + 1))

theorem ans_excise_all (b : Option ℕ) (r : List ℕ) : ans b r (fun _ => true) = b := by
  induction r generalizing b with
  | nil => rfl
  | cons v vs ih => simp [ans, ih]

/-- Excising every revocable version except position `k` reveals exactly `r[k]?` (else `b`). -/
theorem ans_keep_only (b : Option ℕ) (r : List ℕ) (k : ℕ) :
    ans b r (fun i => i != k) = (r[k]?).elim b some := by
  induction r generalizing b k with
  | nil => simp [ans]
  | cons v vs ih =>
    cases k with
    | zero =>
      simp only [ans]
      simp [ans_excise_all]
    | succ k =>
      simp only [ans]
      simp [ih]

/-- Genuine active chain: every revocable version is a real overwrite of the committed value. -/
def Genuine (b : Option ℕ) (r : List ℕ) : Prop := ∀ v ∈ r, b ≠ some v

/-- **The excision answers determine every genuine active chain.** -/
theorem answers_determine_chain (b b' : Option ℕ) (r r' : List ℕ) (hg : Genuine b r)
    (hg' : Genuine b' r') (h : ∀ E, ans b r E = ans b' r' E) : b = b' ∧ r = r' := by
  have hb : b = b' := by
    have := h (fun _ => true)
    rwa [ans_excise_all, ans_excise_all] at this
  subst hb
  refine ⟨rfl, List.ext_getElem? (fun k => ?_)⟩
  have hk := h (fun i => i != k)
  rw [ans_keep_only, ans_keep_only] at hk
  cases h1 : r[k]? with
  | none =>
    cases h2 : r'[k]? with
    | none => rfl
    | some w =>
      rw [h1, h2] at hk
      exact absurd hk (hg' w (List.mem_of_getElem? h2))
  | some v =>
    cases h2 : r'[k]? with
    | none =>
      rw [h1, h2] at hk
      exact absurd hk.symm (hg v (List.mem_of_getElem? h1))
    | some w =>
      rw [h1, h2] at hk
      simpa using hk

/-- **Retention lower bound.** Every excision-correct store is injective on genuine active
chains: no overwritten revocable ancestor can be compressed away. -/
theorem retention_lower_bound {O : Type*} (enc : Option ℕ × List ℕ → O)
    (q : O → (ℕ → Bool) → Option ℕ) (hc : ∀ s E, q (enc s) E = ans s.1 s.2 E)
    (s t : Option ℕ × List ℕ) (hs : Genuine s.1 s.2) (ht : Genuine t.1 t.2)
    (h : enc s = enc t) : s = t := by
  have hans : ∀ E, ans s.1 s.2 E = ans t.1 t.2 E := fun E => by rw [← hc, ← hc, h]
  obtain ⟨h1, h2⟩ := answers_determine_chain _ _ _ _ hs ht hans
  exact Prod.ext h1 h2

/-- Chains of `r` revocable versions with values in `{1, …, V}` on committed base `0`. -/
def chainOf {r V : ℕ} (f : Fin r → Fin V) : List ℕ := List.ofFn (fun i => (f i).val + 1)

theorem chainOf_genuine {r V : ℕ} (f : Fin r → Fin V) : Genuine (some 0) (chainOf f) := by
  intro v hv h
  simp only [chainOf, List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  simp at h

/-- **Tight state-count bound.** A store answering every excision query on all `Vʳ` chains needs
at least `Vʳ` states (`r · log₂ V` bits). -/
theorem retention_state_count {O : Type*} [Fintype O] (r V : ℕ) (enc : (Fin r → Fin V) → O)
    (q : O → (ℕ → Bool) → Option ℕ)
    (hc : ∀ f E, q (enc f) E = ans (some 0) (chainOf f) E) : V ^ r ≤ Fintype.card O := by
  have hinj : Function.Injective enc := by
    intro f g h
    have hans : ∀ E, ans (some 0) (chainOf f) E = ans (some 0) (chainOf g) E :=
      fun E => by rw [← hc, ← hc, h]
    obtain ⟨_, h2⟩ := answers_determine_chain _ _ _ _ (chainOf_genuine f) (chainOf_genuine g) hans
    have h3 := List.ofFn_injective h2
    funext i
    have h4 := congrFun h3 i
    exact Fin.ext (by simpa using h4)
  have := Fintype.card_le_of_injective enc hinj
  simpa [Fintype.card_fun, Fintype.card_fin] using this

/-- **The count is attained** by the identity store, so `Vʳ` is exact. -/
theorem retention_state_count_attained (r V : ℕ) :
    ∃ (enc : (Fin r → Fin V) → (Fin r → Fin V)) (q : (Fin r → Fin V) → (ℕ → Bool) → Option ℕ),
      (∀ f E, q (enc f) E = ans (some 0) (chainOf f) E) ∧
      Fintype.card (Fin r → Fin V) = V ^ r :=
  ⟨id, fun f E => ans (some 0) (chainOf f) E, fun _ _ => rfl, by simp⟩

/-- **Necessity of the genuine-overwrite hypothesis.** A no-op overwrite (`0` over committed `0`)
is answer-indistinguishable from the empty chain, so a store may merge them. -/
theorem noop_overwrite_mergeable :
    ¬ Genuine (some 0) [0] ∧ (∀ E, ans (some 0) [0] E = ans (some 0) [] E) ∧
      ((some 0, [0]) : Option ℕ × List ℕ) ≠ (some 0, []) := by
  refine ⟨fun h => h 0 (by simp) rfl, fun E => ?_, by simp⟩
  simp only [ans]
  cases E 0 <;> rfl

/-- Excision patterns that never touch the first `k` (committed) positions. -/
def shiftIn (k : ℕ) (E : ℕ → Bool) : ℕ → Bool := fun i => if i < k then false else E (i - k)

/-- Permanent commitment of the oldest `k` revocable versions: fold them into the base and drop
them (this forgets all overwritten ancestors of the committed version). -/
def commit (k : ℕ) (b : Option ℕ) (r : List ℕ) : Option ℕ × List ℕ :=
  (ans b (r.take k) (fun _ => false), r.drop k)

/-- **Compaction at commitment is sound** for every excision of the still-revocable suffix. -/
theorem commit_sound (k : ℕ) (b : Option ℕ) (r : List ℕ) (E : ℕ → Bool) :
    ans b r (shiftIn k E) = ans (commit k b r).1 (commit k b r).2 E := by
  induction k generalizing b r with
  | zero =>
    have hE : shiftIn 0 E = E := by
      funext i
      simp [shiftIn]
    simp [commit, hE, ans]
  | succ k ih =>
    cases r with
    | nil => simp [commit, ans]
    | cons v vs =>
      have hE : (fun i => shiftIn (k + 1) E (i + 1)) = shiftIn k E := by
        funext i
        simp only [shiftIn]
        by_cases h : i < k
        · simp [h]
        · have h' : ¬ i + 1 < k + 1 := by omega
          simp [h, h']
      have h0 : shiftIn (k + 1) E 0 = false := by simp [shiftIn]
      simp only [ans, h0, hE, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp [commit, ans]

/-- **Compaction after commitment is non-injective on histories, yet exact.** -/
theorem commit_forgets_ancestors :
    commit 2 none [1, 2] = commit 2 none [3, 2] ∧ ([1, 2] : List ℕ) ≠ [3, 2] ∧
      commit 2 none [1, 2] = (some 2, []) := by
  decide

/-- Keep only the newest revocable version (compress overwritten ancestors before commitment). -/
def latestOnly (s : Option ℕ × List ℕ) : Option ℕ × Option ℕ := (s.1, s.2.getLast?)

/-- **Latest-only compaction before commitment is never excision-correct.** -/
theorem latestOnly_not_excision_correct :
    ¬ ∃ q : Option ℕ × Option ℕ → (ℕ → Bool) → Option ℕ,
      ∀ s E, q (latestOnly s) E = ans s.1 s.2 E := by
  rintro ⟨q, hq⟩
  have hg : ∀ r : List ℕ, Genuine none r := fun r v _ h => by cases h
  have h := retention_lower_bound latestOnly q hq (none, [1, 2]) (none, [3, 2])
    (hg _) (hg _) (by decide)
  simp at h

/-- **Concrete bitemporal replay witness.** Chain `10 → 20 → 30` with nothing committed:
excision answers; commit the oldest version and the answers on the revocable suffix agree. -/
theorem witness_bitemporal_replay :
    ans none [10, 20, 30] (fun _ => false) = some 30 ∧
    ans none [10, 20, 30] (fun i => i == 2) = some 20 ∧
    ans none [10, 20, 30] (fun i => i == 1 || i == 2) = some 10 ∧
    ans none [10, 20, 30] (fun i => i == 1) = some 30 ∧
    ans none [10, 20, 30] (fun _ => true) = none ∧
    commit 1 none [10, 20, 30] = (some 10, [20, 30]) ∧
    ans (some 10) [20, 30] (fun i => i == 1) = some 20 ∧
    ans none [10, 20, 30] (shiftIn 1 (fun i => i == 1)) = some 20 ∧
    Genuine none [10, 20, 30] ∧ Genuine (some 10) [20, 30] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, (fun v _ h => by cases h), ?_⟩
  intro v hv h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  simp only [Option.some.injEq] at h
  omega

/-- **Retention witness (hypotheses jointly satisfiable, conclusion nontrivial).** -/
theorem witness_retention_store :
    ∃ (enc : Option ℕ × List ℕ → Option ℕ × List ℕ) (q : Option ℕ × List ℕ → (ℕ → Bool) → Option ℕ),
      (∀ s E, q (enc s) E = ans s.1 s.2 E) ∧ Genuine none [1, 2] ∧ Genuine none [3, 2] ∧
      enc (none, [1, 2]) ≠ enc (none, [3, 2]) ∧
      latestOnly (none, [1, 2]) = latestOnly (none, [3, 2]) ∧
      ans none [1, 2] (fun i => i == 1) = some 1 ∧ ans none [3, 2] (fun i => i == 1) = some 3 :=
  ⟨id, fun s E => ans s.1 s.2 E, fun _ _ => rfl, (fun _ _ h => by cases h),
    (fun _ _ h => by cases h), by decide, by decide, by decide, by decide⟩

end JubileeV5.M39
