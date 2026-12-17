import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# V8-M15 (Pillar O3): two-phase Chernoff-Wald achievability, exact ratio -> 1,
# and the Burnashev capacity-gap boundary

Self-contained Mathlib module; standard axioms only (see `#print axioms` below).

* **Part A (lower envelope).** The constant-1 change-of-measure converse
  `((1 - a) log((m-1)/a) - h2 a) / D <= B` for any tilt certificate
  (optimal Donsker-Varadhan tilt plus a sharp Fano step), and the obstruction
  that zero per-probe divergence certifies nothing.
* **Part B (probe channel).** Binary symmetric probe channel `BSC(e)`,
  `q = 1 - e`, lattice step `L = log(q/e)`, `D* = (q - e) L = d(q || e)`,
  ratio `r = e/q`, confirm threshold `N = ceil(log(K/a)/L)`, exact lattice.
* **Part C (confirm phase).** The singleton confirm walk on a wrong leader,
  as an explicit finite-horizon recursion; acceptance within any horizon is at
  most `r^(N-k)` (Ville / gambler's-ruin harmonic certificate).
* **Part D (two-phase policy with restart).** An explicit finite-horizon
  Markov recursion for the whole policy: a search macro-step of expected cost
  `S` that returns the true hypothesis with probability `g > 0`, then the
  singleton confirm walk, restarting the search on reject. Foster-Lyapunov
  certificates prove, for EVERY horizon `n`,
  `cost_n <= N/(q-e) + kc` (constant 1 in front of `N`) and
  `falseAccept_n <= (1-g) r^N / (g (1-r))`. With `N` tuned to
  `K = (m-1)/(g(1-r))` this gives false acceptance `<= a/(m-1)` and
  `E[probes] <= log((m-1)/a)/D* + overhead`, overhead independent of `a`.
* **Part E (limit).** For fixed `m >= 2` every quantity squeezed between the
  converse and the achievability bound has ratio `-> 1` against
  `log((m-1)/a)/D*` as `a -> 0+`.
* **Part F (boundary).** Zero-overshoot lattice witnesses (`m = 2, 3, 5`),
  a concrete evaluated run of the two-phase recursion, and the strict
  capacity gap `0 < C < D*` on `BSC(1/4)`: in the regime
  `log m ~ log(1/a)` the Burnashev law exceeds the constant-1 law by the
  factor `(D*/C + 1)/2 > 1`.

Scope (zero overclaim).
* The truncated costs `cost_n` increase to the expected stopping time by
  monotone convergence (standard, not formalised here); every bound below is
  proved uniformly in `n`, hence also for the supremum.
* The search phase is abstracted as a macro-step `(S, g)`. Uniform guessing
  (`S = 0`, `g = 1/m`) is a valid instance; bisection search only improves
  the `a`-independent overhead and is measured on CPU, not proved.
* Burnashev's converse (identification costs `log m / C`) is cited, not
  proved; Lean proves only that `C < D*` strictly, so the two laws differ.
-/

open Real Filter Topology

noncomputable section
namespace V8M15
set_option autoImplicit false

/-! ## Part A. Constant-1 converse -/

/-- Bernoulli relative entropy `d(p || q)` in nats. -/
def bkl (p q : ℝ) : ℝ := p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))

/-- Odds threshold `(m - 1) / a`. -/
def odds (m : ℕ) (α : ℝ) : ℝ := ((m : ℝ) - 1) / α

/-- One-parameter change-of-measure certificate, for every tilt `t >= 1`:
`p = P_j(decide j)`, `q = P_b(decide j)`, `D` the per-probe KL bound and `B` the
worst-case expected number of probes. -/
def TiltCert (D B p q : ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → log t * p ≤ D * B + log (1 + (t - 1) * q)

/-- Sharp Fano step: `d(p || q) >= p log(1/q) - h2(p)`. -/
theorem bkl_fano {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    p * log q⁻¹ - binEntropy p ≤ bkl p q := by
  have h1 : log (p / q) = log p - log q := log_div hp0.ne' hq0.ne'
  have h2 : log ((1 - p) / (1 - q)) = log (1 - p) - log (1 - q) :=
    log_div (by linarith) (by linarith)
  have h3 : log (1 - q) < 0 := log_neg (by linarith) (by linarith)
  have h4 : 0 < 1 - p := by linarith
  have h5 := mul_neg_of_pos_of_neg h4 h3
  unfold bkl binEntropy
  rw [h1, h2]
  simp only [log_inv]
  nlinarith

/-- Optimal tilt: at `t* = (a/r)((1-r)/(1-a))` the certificate equals `d(a || r)`. -/
theorem tilt_optimum {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    log (a / r * ((1 - r) / (1 - a))) * a
      - log (1 + (a / r * ((1 - r) / (1 - a)) - 1) * r) = bkl a r := by
  have hA : 0 < 1 - a := by linarith
  have hR : 0 < 1 - r := by linarith
  have hr' : r ≠ 0 := hr0.ne'
  have hA' : 1 - a ≠ 0 := hA.ne'
  have e1 : 1 + (a / r * ((1 - r) / (1 - a)) - 1) * r = (1 - r) / (1 - a) := by
    field_simp
    ring
  have e2 : log (a / r * ((1 - r) / (1 - a))) = log (a / r) + log ((1 - r) / (1 - a)) :=
    log_mul (div_pos ha0 hr0).ne' (div_pos hR hA).ne'
  have e3 : log ((1 - a) / (1 - r)) = - log ((1 - r) / (1 - a)) := by
    rw [← log_inv, inv_div]
  rw [e1, e2]
  unfold bkl
  rw [e3]
  ring

/-- Core converse: a tilt certificate with `p >= 1 - a`, `q <= a/(m-1)` pays the
full constant-1 information cost. -/
theorem cert_divergence {m : ℕ} (hm : 2 ≤ m) {α D B p q : ℝ}
    (ha : 0 < α) (ha2 : α < 1/2)
    (hp : 1 - α ≤ p) (hq0 : 0 ≤ q) (hq : q ≤ α / ((m : ℝ) - 1))
    (cert : TiltCert D B p q) :
    (1 - α) * log (odds m α) - binEntropy α ≤ D * B := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = α / ((m : ℝ) - 1) := ⟨_, rfl⟩
  rw [← hr] at hq
  have hr0 : 0 < r := by rw [hr]; exact div_pos ha hm1
  have hrle : r ≤ α := by rw [hr]; exact div_le_self ha.le (by linarith)
  have ha0 : 0 < 1 - α := by linarith
  have ha1 : 1 - α < 1 := by linarith
  have hr1 : r < 1 := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 - α) / r * ((1 - r) / (1 - (1 - α))) := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by
    rw [ht, show 1 - (1 - α) = α by ring, div_mul_div_comm,
      le_div_iff₀ (mul_pos hr0 ha)]
    nlinarith
  have hlogt : 0 ≤ log t := log_nonneg ht1
  have c := cert t ht1
  have c1 : log t * (1 - α) ≤ log t * p := mul_le_mul_of_nonneg_left hp hlogt
  have hmono : (t - 1) * q ≤ (t - 1) * r := mul_le_mul_of_nonneg_left hq (by linarith)
  have hpos : 0 < 1 + (t - 1) * q := by nlinarith
  have c2 : log (1 + (t - 1) * q) ≤ log (1 + (t - 1) * r) := log_le_log hpos (by linarith)
  have key := tilt_optimum ha0 ha1 hr0 hr1
  rw [← ht] at key
  have fano := bkl_fano ha0 ha1 hr0 hr1
  have hinv : r⁻¹ = odds m α := by rw [hr, inv_div]; rfl
  rw [hinv, binEntropy_one_sub] at fano
  linarith

/-- **Converse (constant 1).** Worst-case expected probes of any `a`-accurate
`m`-way policy with per-probe KL at most `D`. -/
theorem chernoff_converse_const_one {m : ℕ} (hm : 2 ≤ m) {α D B p q : ℝ}
    (ha : 0 < α) (ha2 : α < 1/2) (hD : 0 < D)
    (hp : 1 - α ≤ p) (hq0 : 0 ≤ q) (hq : q ≤ α / ((m : ℝ) - 1))
    (cert : TiltCert D B p q) :
    ((1 - α) * log (odds m α) - binEntropy α) / D ≤ B := by
  rw [div_le_iff₀ hD]
  have h := cert_divergence hm ha ha2 hp hq0 hq cert
  linarith

/-- **Obstruction (necessity of `D* > 0`).** With zero per-probe divergence no
finite budget certifies `a <= 1/4`, for any `m >= 2`. -/
theorem zero_divergence_obstruction {m : ℕ} (hm : 2 ≤ m) {α B p q : ℝ}
    (ha : 0 < α) (ha4 : α ≤ 1/4)
    (hp : 1 - α ≤ p) (hq0 : 0 ≤ q) (hq : q ≤ α / ((m : ℝ) - 1)) :
    ¬ TiltCert 0 B p q := by
  intro cert
  have h := cert_divergence hm ha (by linarith) hp hq0 hq cert
  simp only [zero_mul] at h
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h4 : 4 ≤ odds m α := by
    unfold odds
    rw [le_div_iff₀ ha]
    linarith
  have hl : log 4 ≤ log (odds m α) := log_le_log (by norm_num) h4
  have h44 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have hH := binEntropy_le_log_two (p := α)
  have h2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have k1 : (1 - α) * (2 * log 2) ≤ (1 - α) * log (odds m α) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-! ## Part B. Binary symmetric probe channel -/

/-- Binary symmetric probe channel with crossover `e < 1/2`. -/
structure Chan where
  e : ℝ
  pos : 0 < e
  half : e < 1/2

namespace Chan

variable (C : Chan)

/-- Probability of a correct probe answer. -/
def q : ℝ := 1 - C.e

/-- Drift of the confirm walk, `q - e`. -/
def gap : ℝ := C.q - C.e

/-- One lattice step of the leader log-likelihood ratio. -/
def L : ℝ := log (C.q / C.e)

/-- Per-probe divergence `D* = (q - e) log(q/e)`. -/
def D : ℝ := C.gap * C.L

/-- Likelihood ratio `r = e/q < 1`. -/
def r : ℝ := C.e / C.q

/-- Confirmation threshold in lattice steps. -/
def thr (K α : ℝ) : ℕ := ⌈log (K / α) / C.L⌉₊

/-- Shannon capacity of the channel, in nats. -/
def cap : ℝ := log 2 - binEntropy C.e

theorem q_pos : 0 < C.q := by
  unfold q
  linarith [C.half]

theorem gap_pos : 0 < C.gap := by
  unfold gap q
  linarith [C.half]

theorem sum_one : C.e + C.q = 1 := by
  unfold q
  ring

theorem L_pos : 0 < C.L := by
  unfold L
  apply log_pos
  rw [one_lt_div C.pos]
  have h := C.gap_pos
  unfold gap at h
  linarith

theorem D_pos : 0 < C.D := mul_pos C.gap_pos C.L_pos

theorem r_pos : 0 < C.r := div_pos C.pos C.q_pos

theorem r_lt_one : C.r < 1 := by
  unfold r
  rw [div_lt_one C.q_pos]
  have h := C.gap_pos
  unfold gap at h
  linarith

theorem r_eq_inv : C.r = (C.q / C.e)⁻¹ := by
  unfold r
  rw [inv_div]

/-- `D*` is exactly the Bernoulli divergence of the two answer laws. -/
theorem D_eq_bkl : C.D = bkl C.q C.e := by
  have h : 1 - C.q = C.e := by
    unfold q
    ring
  have h2 : 1 - C.e = C.q := rfl
  have h3 : log (C.e / C.q) = - log (C.q / C.e) := by
    rw [← log_inv, inv_div]
  unfold D gap bkl L
  rw [h, h2, h3]
  ring

/-- Harmonic identity of `k -> r^k` under the walk: `q r^(t+2) + e r^t = r^(t+1)`. -/
theorem geo_step (t : ℕ) : C.q * C.r ^ (t + 2) + C.e * C.r ^ t = C.r ^ (t + 1) := by
  have hq : C.q ≠ 0 := C.q_pos.ne'
  have key : C.q * C.r ^ 2 + C.e = C.r := by
    unfold r
    field_simp
    unfold q
    ring
  calc C.q * C.r ^ (t + 2) + C.e * C.r ^ t = C.r ^ t * (C.q * C.r ^ 2 + C.e) := by ring
    _ = C.r ^ t * C.r := by rw [key]
    _ = C.r ^ (t + 1) := by ring

/-- Wald (linear) identity of the walk: `q (x-1)/g + e (x+1)/g = x/g - 1`. -/
theorem lin_step (x : ℝ) :
    C.q * ((x - 1) / C.gap) + C.e * ((x + 1) / C.gap) = x / C.gap - 1 := by
  have hg : C.gap ≠ 0 := C.gap_pos.ne'
  field_simp
  unfold gap q
  ring

theorem thr_covers (K α : ℝ) : log (K / α) ≤ (C.thr K α : ℝ) * C.L := by
  have h := Nat.le_ceil (log (K / α) / C.L)
  rw [div_le_iff₀ C.L_pos] at h
  unfold thr
  exact h

/-- Per-step false acceptance budget: `r^N <= a/K` at the tuned threshold. -/
theorem false_accept (K α : ℝ) (hK : 0 < K) (ha : 0 < α) :
    C.r ^ (C.thr K α) ≤ α / K := by
  have hc := C.thr_covers K α
  have e1 : log (C.r ^ (C.thr K α)) = - ((C.thr K α : ℝ) * C.L) := by
    rw [log_pow, C.r_eq_inv, log_inv]
    unfold L
    ring
  have e2 : log (α / K) = - log (K / α) := by
    rw [← log_inv, inv_div]
  have hpos : 0 < C.r ^ (C.thr K α) := pow_pos C.r_pos _
  rw [← log_le_log_iff hpos (div_pos ha hK), e1, e2]
  linarith

/-- Confirm-walk mean `N/(q-e)` is within one lattice step of the constant-1 rate. -/
theorem confirm_mean_upper (K α : ℝ) (hx : 0 ≤ log (K / α)) :
    (C.thr K α : ℝ) / C.gap ≤ log (K / α) / C.D + 1 / C.gap := by
  have hx' : 0 ≤ log (K / α) / C.L := div_nonneg hx C.L_pos.le
  have hN : (C.thr K α : ℝ) < log (K / α) / C.L + 1 := by
    unfold thr
    exact Nat.ceil_lt_add_one hx'
  have e : log (K / α) / C.D + 1 / C.gap = (log (K / α) / C.L + 1) / C.gap := by
    unfold D
    rw [add_div, div_div, mul_comm C.L]
  rw [e]
  exact div_le_div_of_nonneg_right hN.le C.gap_pos.le

/-- Exact lattice: when `K/a = (q/e)^n` the threshold is `n`, the false acceptance
is exactly `a/K` and the confirm mean equals `log(K/a)/D*` (zero overshoot). -/
theorem exact_lattice {K α : ℝ} (n : ℕ) (h : K / α = (C.q / C.e) ^ n) :
    C.thr K α = n ∧ C.r ^ n = α / K ∧ (n : ℝ) / C.gap = log (K / α) / C.D := by
  have hl : log (K / α) = n * C.L := by
    rw [h, log_pow]
    rfl
  have hL := C.L_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold thr
    rw [hl, mul_div_assoc, div_self hL.ne', mul_one]
    exact Nat.ceil_natCast n
  · rw [C.r_eq_inv, inv_pow, ← h, inv_div]
  · rw [hl]
    unfold D
    rw [mul_div_mul_right _ _ hL.ne']

end Chan

/-! ## Part C. Confirm phase on a wrong leader -/

/-- `prevVal f 0 = 0` (absorbing reject), `prevVal f (j+1) = f j`. -/
def prevVal (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => f j

/-- Probability that the singleton confirm walk on a WRONG leader, started at
margin `k`, reaches the accept level `N` within `n` probes (up with prob `e`,
down with prob `q`, absorbing reject below `0`, no restart). -/
def Chan.wrongAcc (C : Chan) (N : ℕ) : ℕ → ℕ → ℝ
  | 0, k => if N ≤ k then 1 else 0
  | n + 1, k => if N ≤ k then 1 else
      C.e * Chan.wrongAcc C N n (k + 1) + C.q * prevVal (Chan.wrongAcc C N n) k

/-- Ville / gambler's-ruin bound, uniform in the horizon: `r^(N-k)`. -/
theorem Chan.wrongAcc_le (C : Chan) (N : ℕ) : ∀ n k, C.wrongAcc N n k ≤ C.r ^ (N - k) := by
  intro n
  induction n with
  | zero =>
    intro k
    simp only [Chan.wrongAcc]
    split_ifs with h
    · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    · exact pow_nonneg C.r_pos.le _
  | succ n ih =>
    intro k
    simp only [Chan.wrongAcc]
    split_ifs with h
    · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    · obtain ⟨t, ht⟩ : ∃ t, N - k = t + 1 := ⟨N - k - 1, by omega⟩
      have h1 : N - (k + 1) = t := by omega
      have hup := ih (k + 1)
      rw [h1] at hup
      have hdown : prevVal (C.wrongAcc N n) k ≤ C.r ^ (t + 2) := by
        cases k with
        | zero =>
          simp only [prevVal]
          exact pow_nonneg C.r_pos.le _
        | succ j =>
          simp only [prevVal]
          have h2 : N - j = t + 2 := by omega
          have h3 := ih j
          rwa [h2] at h3
      rw [ht, ← C.geo_step t]
      have m1 := mul_le_mul_of_nonneg_left hup C.pos.le
      have m2 := mul_le_mul_of_nonneg_left hdown C.q_pos.le
      linarith

/-! ## Part D. Two-phase policy with restart -/

/-- Policy states: the search macro-step, or the confirm walk at margin `k` on a
correct (`true`) or wrong (`false`) leader. -/
inductive St where
  | search : St
  | conf : Bool → ℕ → St

/-- A two-phase policy: channel, confirm threshold `N`, expected search cost `S`,
probability `g` that the search returns the true hypothesis. -/
structure Pol where
  C : Chan
  N : ℕ
  S : ℝ
  g : ℝ

/-- Restart-adjusted constant `lam = (S + 1/(q-e)) / (g (1 - r))`. -/
def lam (C : Chan) (S g : ℝ) : ℝ := (S + 1 / C.gap) / (g * (1 - C.r))

/-- Overhead constant of the policy beyond `N/(q-e)`; independent of `a`. -/
def kc (C : Chan) (S g : ℝ) : ℝ := lam C S g + 1 / C.gap

namespace Pol

/-- Admissible policy parameters. -/
structure Good (P : Pol) : Prop where
  g_pos : 0 < P.g
  g_le : P.g ≤ 1
  S_nonneg : 0 ≤ P.S
  N_pos : 1 ≤ P.N

/-- Probability that a confirm probe moves the leader margin up. -/
def up (P : Pol) : Bool → ℝ
  | true => P.C.q
  | false => P.C.e

/-- Down move; from margin `0` it is a reject, which restarts the search. -/
def down (b : Bool) : ℕ → St
  | 0 => St.search
  | k + 1 => St.conf b k

/-- Expected probes within horizon `n` (truncated expected cost). -/
def cost (P : Pol) : ℕ → St → ℝ
  | 0, _ => 0
  | n + 1, St.search =>
      P.S + P.g * cost P n (St.conf true 0) + (1 - P.g) * cost P n (St.conf false 0)
  | n + 1, St.conf b k =>
      if P.N ≤ k then 0 else
        1 + P.up b * cost P n (St.conf b (k + 1)) + (1 - P.up b) * cost P n (down b k)

/-- Terminal payoff of the false-acceptance event. -/
def bad : Bool → ℝ
  | true => 0
  | false => 1

/-- Probability of a false acceptance within horizon `n`. -/
def err (P : Pol) : ℕ → St → ℝ
  | 0, St.search => 0
  | 0, St.conf b k => if P.N ≤ k then bad b else 0
  | n + 1, St.search =>
      P.g * err P n (St.conf true 0) + (1 - P.g) * err P n (St.conf false 0)
  | n + 1, St.conf b k =>
      if P.N ≤ k then bad b else
        P.up b * err P n (St.conf b (k + 1)) + (1 - P.up b) * err P n (down b k)

theorem up_mem (P : Pol) (b : Bool) : 0 ≤ P.up b ∧ P.up b ≤ 1 := by
  cases b with
  | true =>
    refine ⟨P.C.q_pos.le, ?_⟩
    show P.C.q ≤ 1
    unfold Chan.q
    linarith [P.C.pos]
  | false =>
    refine ⟨P.C.pos.le, ?_⟩
    show P.C.e ≤ 1
    linarith [P.C.half]

/-- Foster-Lyapunov comparison for the truncated cost. -/
theorem cost_le_of_cert (P : Pol) (hP : P.Good) (V : St → ℝ) (h0 : ∀ s, 0 ≤ V s)
    (hS : P.S + P.g * V (St.conf true 0) + (1 - P.g) * V (St.conf false 0) ≤ V St.search)
    (hC : ∀ b k, k < P.N →
      1 + P.up b * V (St.conf b (k + 1)) + (1 - P.up b) * V (down b k) ≤ V (St.conf b k)) :
    ∀ n s, P.cost n s ≤ V s := by
  intro n
  induction n with
  | zero =>
    intro s
    simp only [cost]
    exact h0 s
  | succ n ih =>
    intro s
    cases s with
    | search =>
      simp only [cost]
      have h1 := mul_le_mul_of_nonneg_left (ih (St.conf true 0)) hP.g_pos.le
      have h2 := mul_le_mul_of_nonneg_left (ih (St.conf false 0)) (sub_nonneg.mpr hP.g_le)
      linarith
    | conf b k =>
      simp only [cost]
      split_ifs with hk
      · exact h0 _
      · obtain ⟨hu0, hu1⟩ := P.up_mem b
        have h1 := mul_le_mul_of_nonneg_left (ih (St.conf b (k + 1))) hu0
        have h2 := mul_le_mul_of_nonneg_left (ih (down b k)) (sub_nonneg.mpr hu1)
        have h3 := hC b k (by omega)
        linarith

/-- Supermartingale comparison for the truncated false-acceptance probability. -/
theorem err_le_of_cert (P : Pol) (hP : P.Good) (W : St → ℝ) (h0 : ∀ s, 0 ≤ W s)
    (hT : ∀ b k, P.N ≤ k → bad b ≤ W (St.conf b k))
    (hS : P.g * W (St.conf true 0) + (1 - P.g) * W (St.conf false 0) ≤ W St.search)
    (hC : ∀ b k, k < P.N →
      P.up b * W (St.conf b (k + 1)) + (1 - P.up b) * W (down b k) ≤ W (St.conf b k)) :
    ∀ n s, P.err n s ≤ W s := by
  intro n
  induction n with
  | zero =>
    intro s
    cases s with
    | search =>
      simp only [err]
      exact h0 _
    | conf b k =>
      simp only [err]
      split_ifs with hk
      · exact hT b k hk
      · exact h0 _
  | succ n ih =>
    intro s
    cases s with
    | search =>
      simp only [err]
      have h1 := mul_le_mul_of_nonneg_left (ih (St.conf true 0)) hP.g_pos.le
      have h2 := mul_le_mul_of_nonneg_left (ih (St.conf false 0)) (sub_nonneg.mpr hP.g_le)
      linarith
    | conf b k =>
      simp only [err]
      split_ifs with hk
      · exact hT b k hk
      · obtain ⟨hu0, hu1⟩ := P.up_mem b
        have h1 := mul_le_mul_of_nonneg_left (ih (St.conf b (k + 1))) hu0
        have h2 := mul_le_mul_of_nonneg_left (ih (down b k)) (sub_nonneg.mpr hu1)
        have h3 := hC b k (by omega)
        linarith

/-! ### Cost certificate -/

/-- Certified expected total cost from the search state. -/
def Atot (P : Pol) : ℝ := (P.N : ℝ) / P.C.gap + kc P.C P.S P.g

/-- Lyapunov certificate for the expected number of probes. -/
def Vc (P : Pol) : St → ℝ
  | St.search => P.Atot
  | St.conf true k =>
      if P.N ≤ k then 0 else ((P.N : ℝ) - k) / P.C.gap + lam P.C P.S P.g * P.C.r ^ (k + 1)
  | St.conf false k => if P.N ≤ k then 0 else P.Atot + ((k : ℝ) + 1) / P.C.gap

theorem one_sub_r_pos (C : Chan) : 0 < 1 - C.r := by linarith [C.r_lt_one]

theorem lam_nonneg (P : Pol) (hP : P.Good) : 0 ≤ lam P.C P.S P.g := by
  unfold lam
  have h1 := div_nonneg zero_le_one P.C.gap_pos.le
  exact div_nonneg (by linarith [hP.S_nonneg])
    (mul_nonneg hP.g_pos.le (one_sub_r_pos P.C).le)

theorem lam_mul (P : Pol) (hP : P.Good) :
    P.g * lam P.C P.S P.g * (1 - P.C.r) = P.S + 1 / P.C.gap := by
  have hY : P.g * (1 - P.C.r) ≠ 0 := (mul_pos hP.g_pos (one_sub_r_pos P.C)).ne'
  unfold lam
  calc P.g * ((P.S + 1 / P.C.gap) / (P.g * (1 - P.C.r))) * (1 - P.C.r)
      = (P.S + 1 / P.C.gap) / (P.g * (1 - P.C.r)) * (P.g * (1 - P.C.r)) := by ring
    _ = P.S + 1 / P.C.gap := div_mul_cancel₀ _ hY

theorem Atot_nonneg (P : Pol) (hP : P.Good) : 0 ≤ P.Atot := by
  unfold Atot kc
  have h1 := div_nonneg (Nat.cast_nonneg P.N) P.C.gap_pos.le
  have h2 := div_nonneg zero_le_one P.C.gap_pos.le
  have h3 := P.lam_nonneg hP
  linarith

theorem Vt_le (P : Pol) (hP : P.Good) (k : ℕ) (hk : k ≤ P.N) :
    P.Vc (St.conf true k) ≤
      ((P.N : ℝ) - k) / P.C.gap + lam P.C P.S P.g * P.C.r ^ (k + 1) := by
  simp only [Vc]
  split_ifs with h
  · have h1 : (0 : ℝ) ≤ (P.N : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk)
    have h2 := div_nonneg h1 P.C.gap_pos.le
    have h3 := mul_nonneg (P.lam_nonneg hP) (pow_nonneg P.C.r_pos.le (k + 1))
    linarith
  · exact le_rfl

theorem Vf_le (P : Pol) (hP : P.Good) (k : ℕ) :
    P.Vc (St.conf false k) ≤ P.Atot + ((k : ℝ) + 1) / P.C.gap := by
  simp only [Vc]
  split_ifs with h
  · have h1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have h2 := div_nonneg h1 P.C.gap_pos.le
    have h3 := P.Atot_nonneg hP
    linarith
  · exact le_rfl

theorem Vdown_true (P : Pol) (k : ℕ) (hk : k < P.N) :
    P.Vc (down true k) = ((P.N : ℝ) - k + 1) / P.C.gap + lam P.C P.S P.g * P.C.r ^ k := by
  cases k with
  | zero =>
    simp only [down, Vc, Atot, kc]
    push_cast
    ring
  | succ j =>
    simp only [down, Vc]
    rw [ite_eq_right (by omega)]
    push_cast
    ring

theorem Vdown_false (P : Pol) (k : ℕ) (hk : k < P.N) :
    P.Vc (down false k) = P.Atot + (k : ℝ) / P.C.gap := by
  cases k with
  | zero =>
    simp only [down, Vc]
    push_cast
    ring
  | succ j =>
    simp only [down, Vc]
    rw [ite_eq_right (by omega)]
    push_cast
    ring

theorem Vc_nonneg (P : Pol) (hP : P.Good) (s : St) : 0 ≤ P.Vc s := by
  cases s with
  | search => exact P.Atot_nonneg hP
  | conf b k =>
    cases b with
    | true =>
      simp only [Vc]
      split_ifs with h
      · exact le_rfl
      · have h1 : (0 : ℝ) ≤ (P.N : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast (by omega : k ≤ P.N))
        have h2 := div_nonneg h1 P.C.gap_pos.le
        have h3 := mul_nonneg (P.lam_nonneg hP) (pow_nonneg P.C.r_pos.le (k + 1))
        linarith
    | false =>
      simp only [Vc]
      split_ifs with h
      · exact le_rfl
      · have h1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
        have h2 := div_nonneg h1 P.C.gap_pos.le
        have h3 := P.Atot_nonneg hP
        linarith

theorem Vc_search (P : Pol) (hP : P.Good) :
    P.S + P.g * P.Vc (St.conf true 0) + (1 - P.g) * P.Vc (St.conf false 0) ≤ P.Vc St.search := by
  have hN : ¬ P.N ≤ 0 := by
    have := hP.N_pos
    omega
  simp only [Vc, ite_eq_right hN, Atot, kc]
  push_cast
  have hl := P.lam_mul hP
  have hpos : 0 ≤ P.g / P.C.gap := div_nonneg hP.g_pos.le P.C.gap_pos.le
  linear_combination (-1 : ℝ) * hl + 2 * hpos

theorem Vc_step (P : Pol) (hP : P.Good) (b : Bool) (k : ℕ) (hk : k < P.N) :
    1 + P.up b * P.Vc (St.conf b (k + 1)) + (1 - P.up b) * P.Vc (down b k)
      ≤ P.Vc (St.conf b k) := by
  cases b with
  | true =>
    have hup : P.up true = P.C.q := rfl
    have h1q : 1 - P.C.q = P.C.e := by
      unfold Chan.q
      ring
    rw [hup, h1q, P.Vdown_true k hk]
    have hb := P.Vt_le hP (k + 1) hk
    have hcur : P.Vc (St.conf true k) =
        ((P.N : ℝ) - k) / P.C.gap + lam P.C P.S P.g * P.C.r ^ (k + 1) := by
      simp only [Vc]
      rw [ite_eq_right (by omega)]
    rw [hcur]
    have hm := mul_le_mul_of_nonneg_left hb P.C.q_pos.le
    have hl := P.C.lin_step ((P.N : ℝ) - k)
    have hg := P.C.geo_step k
    push_cast at hm
    linear_combination hm + hl + lam P.C P.S P.g * hg
  | false =>
    have hup : P.up false = P.C.e := rfl
    have h1e : 1 - P.C.e = P.C.q := rfl
    rw [hup, h1e, P.Vdown_false k hk]
    have hb := P.Vf_le hP (k + 1)
    have hcur : P.Vc (St.conf false k) = P.Atot + ((k : ℝ) + 1) / P.C.gap := by
      simp only [Vc]
      rw [ite_eq_right (by omega)]
    rw [hcur]
    have hm := mul_le_mul_of_nonneg_left hb P.C.pos.le
    have hl := P.C.lin_step ((k : ℝ) + 1)
    have hs := P.C.sum_one
    push_cast at hm
    linear_combination hm + hl + P.Atot * hs

/-- **Two-phase expected probes, constant 1 in front of `N`.** Uniformly in the
horizon, the expected number of probes of the restarted two-phase policy is at
most `N/(q-e) + kc`, where `kc` does not depend on `N` (hence not on `a`). -/
theorem two_phase_mean_le (P : Pol) (hP : P.Good) (n : ℕ) :
    P.cost n St.search ≤ (P.N : ℝ) / P.C.gap + kc P.C P.S P.g :=
  P.cost_le_of_cert hP P.Vc (P.Vc_nonneg hP) (P.Vc_search hP) (P.Vc_step hP) n St.search

/-! ### False-acceptance certificate -/

/-- Certified false-acceptance probability from the search state. -/
def Bv (P : Pol) : ℝ := (1 - P.g) * P.C.r ^ P.N / (P.g * (1 - P.C.r))

/-- Supermartingale certificate for false acceptance. -/
def Wc (P : Pol) : St → ℝ
  | St.search => P.Bv
  | St.conf true k => if P.N ≤ k then 0 else P.Bv * P.C.r ^ (k + 1)
  | St.conf false k => if P.N ≤ k then 1 else P.Bv + P.C.r ^ (P.N - k)

theorem Bv_nonneg (P : Pol) (hP : P.Good) : 0 ≤ P.Bv := by
  unfold Bv
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hP.g_le) (pow_nonneg P.C.r_pos.le _))
    (mul_nonneg hP.g_pos.le (one_sub_r_pos P.C).le)

theorem Bv_mul (P : Pol) (hP : P.Good) :
    P.g * P.Bv * (1 - P.C.r) = (1 - P.g) * P.C.r ^ P.N := by
  have hY : P.g * (1 - P.C.r) ≠ 0 := (mul_pos hP.g_pos (one_sub_r_pos P.C)).ne'
  unfold Bv
  calc P.g * ((1 - P.g) * P.C.r ^ P.N / (P.g * (1 - P.C.r))) * (1 - P.C.r)
      = (1 - P.g) * P.C.r ^ P.N / (P.g * (1 - P.C.r)) * (P.g * (1 - P.C.r)) := by ring
    _ = (1 - P.g) * P.C.r ^ P.N := div_mul_cancel₀ _ hY

theorem Wc_nonneg (P : Pol) (hP : P.Good) (s : St) : 0 ≤ P.Wc s := by
  have hB := P.Bv_nonneg hP
  have hr := P.C.r_pos.le
  cases s with
  | search => exact hB
  | conf b k =>
    cases b with
    | true =>
      simp only [Wc]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg hB (pow_nonneg hr _)
    | false =>
      simp only [Wc]
      split_ifs
      · exact zero_le_one
      · exact add_nonneg hB (pow_nonneg hr _)

theorem Wc_term (P : Pol) (b : Bool) (k : ℕ) (hk : P.N ≤ k) : bad b ≤ P.Wc (St.conf b k) := by
  cases b with
  | true =>
    simp only [Wc, ite_eq_left hk, bad]
    exact le_rfl
  | false =>
    simp only [Wc, ite_eq_left hk, bad]
    exact le_rfl

theorem Wc_search (P : Pol) (hP : P.Good) :
    P.g * P.Wc (St.conf true 0) + (1 - P.g) * P.Wc (St.conf false 0) ≤ P.Wc St.search := by
  have hN : ¬ P.N ≤ 0 := by
    have := hP.N_pos
    omega
  simp only [Wc, ite_eq_right hN, Nat.sub_zero]
  have hB := P.Bv_mul hP
  linear_combination (-1 : ℝ) * hB

theorem Wc_step (P : Pol) (hP : P.Good) (b : Bool) (k : ℕ) (hk : k < P.N) :
    P.up b * P.Wc (St.conf b (k + 1)) + (1 - P.up b) * P.Wc (down b k) ≤ P.Wc (St.conf b k) := by
  have hB0 := P.Bv_nonneg hP
  have hr := P.C.r_pos.le
  cases b with
  | true =>
    have hup : P.up true = P.C.q := rfl
    have h1q : 1 - P.C.q = P.C.e := by
      unfold Chan.q
      ring
    rw [hup, h1q]
    have hW1 : P.Wc (St.conf true (k + 1)) ≤ P.Bv * P.C.r ^ (k + 2) := by
      simp only [Wc]
      split_ifs
      · exact mul_nonneg hB0 (pow_nonneg hr _)
      · exact le_rfl
    have hW2 : P.Wc (down true k) = P.Bv * P.C.r ^ k := by
      cases k with
      | zero =>
        simp only [down, Wc]
        ring
      | succ j =>
        simp only [down, Wc]
        rw [ite_eq_right (by omega)]
    have hcur : P.Wc (St.conf true k) = P.Bv * P.C.r ^ (k + 1) := by
      simp only [Wc]
      rw [ite_eq_right (by omega)]
    rw [hW2, hcur]
    have hm := mul_le_mul_of_nonneg_left hW1 P.C.q_pos.le
    have hg := P.C.geo_step k
    linear_combination hm + P.Bv * hg
  | false =>
    have hup : P.up false = P.C.e := rfl
    have h1e : 1 - P.C.e = P.C.q := rfl
    rw [hup, h1e]
    obtain ⟨t, ht⟩ : ∃ t, P.N - k = t + 1 := ⟨P.N - k - 1, by omega⟩
    have hW1 : P.Wc (St.conf false (k + 1)) ≤ P.Bv + P.C.r ^ t := by
      simp only [Wc]
      split_ifs with h
      · have ht0 : t = 0 := by omega
        rw [ht0, pow_zero]
        linarith
      · have h1 : P.N - (k + 1) = t := by omega
        rw [h1]
    have hW2 : P.Wc (down false k) ≤ P.Bv + P.C.r ^ (t + 2) := by
      cases k with
      | zero =>
        simp only [down, Wc]
        linarith [pow_nonneg hr (t + 2)]
      | succ j =>
        simp only [down, Wc]
        rw [ite_eq_right (by omega)]
        have h2 : P.N - j = t + 2 := by omega
        rw [h2]
    have hcur : P.Wc (St.conf false k) = P.Bv + P.C.r ^ (t + 1) := by
      simp only [Wc]
      rw [ite_eq_right (by omega), ht]
    rw [hcur]
    have hm1 := mul_le_mul_of_nonneg_left hW1 P.C.pos.le
    have hm2 := mul_le_mul_of_nonneg_left hW2 P.C.q_pos.le
    have hs := P.C.sum_one
    have hg := P.C.geo_step t
    linear_combination hm1 + hm2 + P.Bv * hs + hg

/-- **Whole-policy false acceptance.** Uniformly in the horizon, including every
restart, the probability of accepting a wrong hypothesis is at most
`(1-g) r^N / (g (1-r))`. -/
theorem two_phase_false_accept_le (P : Pol) (hP : P.Good) (n : ℕ) :
    P.err n St.search ≤ P.Bv :=
  P.err_le_of_cert hP P.Wc (P.Wc_nonneg hP) (P.Wc_term) (P.Wc_search hP) (P.Wc_step hP)
    n St.search

end Pol

/-! ### Tuned threshold -/

/-- Restart inflation `R = 1/(g(1-r)) >= 1`. -/
def Rf (C : Chan) (g : ℝ) : ℝ := 1 / (g * (1 - C.r))

/-- The two-phase policy with threshold tuned to `K = (m-1) R`. -/
def tuned (C : Chan) (m : ℕ) (α S g : ℝ) : Pol :=
  { C := C, N := C.thr (((m : ℝ) - 1) * Rf C g) α, S := S, g := g }

/-- The `a`-independent overhead `log R / D* + 1/(q-e) + kc`. -/
def overhead (C : Chan) (S g : ℝ) : ℝ := log (Rf C g) / C.D + 1 / C.gap + kc C S g

theorem Rf_ge_one (C : Chan) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 1 ≤ Rf C g := by
  have h1 := Pol.one_sub_r_pos C
  have h2 : 1 - C.r ≤ 1 := by linarith [C.r_pos]
  have hp : 0 < g * (1 - C.r) := mul_pos hg h1
  rw [Rf, le_div_iff₀ hp]
  nlinarith [mul_le_mul hg1 h2 h1.le zero_le_one]

theorem tuned_good (C : Chan) {m : ℕ} (hm : 2 ≤ m) {α S g : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hS : 0 ≤ S) (hg : 0 < g) (hg1 : g ≤ 1) : (tuned C m α S g).Good := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hR := Rf_ge_one C hg hg1
  have hK : 1 ≤ ((m : ℝ) - 1) * Rf C g := by nlinarith
  refine ⟨hg, hg1, hS, ?_⟩
  have hlt : 1 < ((m : ℝ) - 1) * Rf C g / α := by
    rw [one_lt_div ha]
    linarith
  show 1 ≤ C.thr (((m : ℝ) - 1) * Rf C g) α
  unfold Chan.thr
  exact Nat.ceil_pos.mpr (div_pos (log_pos hlt) C.L_pos)

/-- **Confirm-phase and whole-policy false acceptance `<= a/(m-1)`.** At the tuned
threshold: (i) one confirm attempt on a wrong leader accepts with probability at
most `a/(m-1)` within any horizon; (ii) the whole restarted two-phase policy
accepts a wrong hypothesis with probability at most `a/(m-1)` within any horizon. -/
theorem confirm_phase_false_accept_bound (C : Chan) {m : ℕ} (hm : 2 ≤ m) {α S g : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hS : 0 ≤ S) (hg : 0 < g) (hg1 : g ≤ 1) (n : ℕ) :
    C.wrongAcc (tuned C m α S g).N n 0 ≤ α / ((m : ℝ) - 1) ∧
      (tuned C m α S g).err n St.search ≤ α / ((m : ℝ) - 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hR := Rf_ge_one C hg hg1
  have hR0 : 0 < Rf C g := by linarith
  have hK : 0 < ((m : ℝ) - 1) * Rf C g := mul_pos hm1 hR0
  have hfa := C.false_accept (((m : ℝ) - 1) * Rf C g) α hK ha
  have hNdef : (tuned C m α S g).N = C.thr (((m : ℝ) - 1) * Rf C g) α := rfl
  have hshrink : α / (((m : ℝ) - 1) * Rf C g) ≤ α / ((m : ℝ) - 1) :=
    div_le_div_of_nonneg_left ha.le hm1 (le_mul_of_one_le_right hm1.le hR)
  have hq0 : 0 ≤ α / ((m : ℝ) - 1) := div_nonneg ha.le hm1.le
  constructor
  · have h1 := C.wrongAcc_le (tuned C m α S g).N n 0
    rw [Nat.sub_zero, hNdef] at h1
    rw [hNdef]
    linarith
  · have hgood := tuned_good C hm ha ha1 hS hg hg1
    have h1 := (tuned C m α S g).two_phase_false_accept_le hgood n
    have hBv : (tuned C m α S g).Bv =
        (1 - g) * Rf C g * C.r ^ (C.thr (((m : ℝ) - 1) * Rf C g) α) := by
      simp only [Pol.Bv, tuned, Rf]
      ring
    rw [hBv] at h1
    have hc : 0 ≤ (1 - g) * Rf C g := mul_nonneg (by linarith) hR0.le
    have h2 := mul_le_mul_of_nonneg_left hfa hc
    have h3 : (1 - g) * Rf C g * (α / (((m : ℝ) - 1) * Rf C g)) = (1 - g) * (α / ((m : ℝ) - 1)) := by
      field_simp
    have h4 : (1 - g) * (α / ((m : ℝ) - 1)) ≤ α / ((m : ℝ) - 1) :=
      mul_le_of_le_one_left hq0 (by linarith)
    linarith

/-- **Expected probes `<= log((m-1)/a)/D* + O(1)` with constant exactly 1.** For the
tuned restarted two-phase policy, uniformly in the horizon. -/
theorem confirm_mean_upper_exact_const_one (C : Chan) {m : ℕ} (hm : 2 ≤ m) {α S g : ℝ}
    (ha : 0 < α) (ha1 : α < 1) (hS : 0 ≤ S) (hg : 0 < g) (hg1 : g ≤ 1) (n : ℕ) :
    (tuned C m α S g).cost n St.search ≤ log (((m : ℝ) - 1) / α) / C.D + overhead C S g := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hR := Rf_ge_one C hg hg1
  have hR0 : 0 < Rf C g := by linarith
  have hgood := tuned_good C hm ha ha1 hS hg hg1
  have h1 := (tuned C m α S g).two_phase_mean_le hgood n
  have hsplit : ((m : ℝ) - 1) * Rf C g / α = ((m : ℝ) - 1) / α * Rf C g := by ring
  have hlog : log (((m : ℝ) - 1) * Rf C g / α) = log (((m : ℝ) - 1) / α) + log (Rf C g) := by
    rw [hsplit, log_mul (div_pos hm1 ha).ne' hR0.ne']
  have hx : 0 ≤ log (((m : ℝ) - 1) * Rf C g / α) := by
    rw [hlog]
    have h5 : 1 ≤ ((m : ℝ) - 1) / α := by
      rw [le_div_iff₀ ha]
      linarith
    have := log_nonneg h5
    have := log_nonneg hR
    linarith
  have h2 := C.confirm_mean_upper (((m : ℝ) - 1) * Rf C g) α hx
  rw [hlog, add_div] at h2
  have e1 : (tuned C m α S g).C = C := rfl
  have e2 : (tuned C m α S g).S = S := rfl
  have e3 : (tuned C m α S g).g = g := rfl
  have e4 : (tuned C m α S g).N = C.thr (((m : ℝ) - 1) * Rf C g) α := rfl
  rw [e1, e2, e3, e4] at h1
  unfold overhead
  linarith

/-! ## Part E. Exact asymptotic ratio -> 1 -/

/-- Constant-1 reference law `log((m-1)/a)/D*`. -/
def refRate (C : Chan) (m : ℕ) (α : ℝ) : ℝ := log (odds m α) / C.D

/-- Converse lower envelope `((1-a) log((m-1)/a) - h2 a)/D*`. -/
def lowerRate (C : Chan) (m : ℕ) (α : ℝ) : ℝ :=
  ((1 - α) * log (odds m α) - binEntropy α) / C.D

theorem log_odds_tendsto {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun α => log (odds m α)) (𝓝[>] 0) atTop := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h1 : Tendsto (fun α : ℝ => log ((m : ℝ) - 1) + -log α) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  unfold odds
  rw [log_div hm1.ne' hα.ne']
  ring

/-- The achievability envelope has ratio `-> 1` for any fixed overhead `c`. -/
theorem upper_ratio_tendsto_one (C : Chan) {m : ℕ} (hm : 2 ≤ m) (c : ℝ) :
    Tendsto (fun α => (refRate C m α + c) / refRate C m α) (𝓝[>] 0) (𝓝 1) := by
  have hl := log_odds_tendsto hm
  have hD := C.D_pos
  have h : Tendsto (fun α => 1 + c * C.D / log (odds m α)) (𝓝[>] 0) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hl)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with α hα
  have hne : log (odds m α) / C.D ≠ 0 := (div_pos hα hD).ne'
  unfold refRate
  rw [add_div, div_self hne, div_div_eq_mul_div]

/-- The converse envelope has ratio `-> 1`. -/
theorem lower_ratio_tendsto_one (C : Chan) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun α => lowerRate C m α / refRate C m α) (𝓝[>] 0) (𝓝 1) := by
  have hl := log_odds_tendsto hm
  have hD := C.D_pos
  have h0 : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hH : Tendsto (fun α => binEntropy α) (𝓝[>] 0) (𝓝 0) := by
    have h := (binEntropy_continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [binEntropy_zero] at h
  have h : Tendsto (fun α => (1 - α) - binEntropy α / log (odds m α)) (𝓝[>] 0)
      (𝓝 ((1 - 0) - 0)) :=
    (tendsto_const_nhds.sub h0).sub (hH.div_atTop hl)
  rw [sub_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with α hα
  have hne : log (odds m α) ≠ 0 := hα.ne'
  unfold lowerRate refRate
  field_simp

/-- **Exact asymptotic minimax ratio -> 1 (fixed `m`).** Any quantity `T` squeezed,
for small `a`, between the constant-1 converse (`chernoff_converse_const_one`,
which bounds every certified `a`-accurate policy, hence the minimax value) and an
achievability bound `refRate + c` (`confirm_mean_upper_exact_const_one`, with
`c = overhead C S g` independent of `a`) satisfies `T a / (log((m-1)/a)/D*) -> 1`
as `a -> 0+`. With fixed `m`, `log m = o(log 1/a)` holds automatically. -/
theorem minimax_ratio_tendsto_one (C : Chan) {m : ℕ} (hm : 2 ≤ m) (c : ℝ) (T : ℝ → ℝ)
    (hT : ∀ᶠ α in 𝓝[>] 0, lowerRate C m α ≤ T α ∧ T α ≤ refRate C m α + c) :
    Tendsto (fun α => T α / refRate C m α) (𝓝[>] 0) (𝓝 1) := by
  have hl := log_odds_tendsto hm
  have hpos : ∀ᶠ α in 𝓝[>] 0, 0 < refRate C m α := by
    filter_upwards [hl.eventually_gt_atTop 0] with α hα
    exact div_pos hα C.D_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lower_ratio_tendsto_one C hm) (upper_ratio_tendsto_one C hm c) ?_ ?_
  · filter_upwards [hT, hpos] with α h hp
    exact div_le_div_of_nonneg_right h.1 hp.le
  · filter_upwards [hT, hpos] with α h hp
    exact div_le_div_of_nonneg_right h.2 hp.le

/-- The converse, restated against `lowerRate` for the channel's own `D*`. -/
theorem converse_lower_rate (C : Chan) {m : ℕ} (hm : 2 ≤ m) {α B p q : ℝ}
    (ha : 0 < α) (ha2 : α < 1/2) (hp : 1 - α ≤ p) (hq0 : 0 ≤ q)
    (hq : q ≤ α / ((m : ℝ) - 1)) (cert : TiltCert C.D B p q) :
    lowerRate C m α ≤ B :=
  chernoff_converse_const_one hm ha ha2 C.D_pos hp hq0 hq cert

/-! ## Part F. Witnesses and the Burnashev boundary -/

/-- BSC(1/4). -/
def quarter : Chan := ⟨1/4, by norm_num, by norm_num⟩

/-- BSC(1/3). -/
def third : Chan := ⟨1/3, by norm_num, by norm_num⟩

theorem quarter_ratio : quarter.q / quarter.e = 3 := by
  show (1 - 1/4 : ℝ) / (1/4) = 3
  norm_num

theorem third_ratio : third.q / third.e = 2 := by
  show (1 - 1/3 : ℝ) / (1/3) = 2
  norm_num

/-- **Zero-overshoot lattice witnesses** for `m = 2, 3, 5` with `K = m - 1`:
threshold, false acceptance exactly `a/(m-1)`, and confirm mean exactly
`log((m-1)/a)/D*` (4, 15 and 8 probes). -/
theorem zero_overshoot_lattice_witnesses :
    (quarter.thr 1 (1/9) = 2 ∧ quarter.r ^ 2 = (1/9) / 1 ∧
      ((2 : ℕ) : ℝ) / quarter.gap = log (1 / (1/9)) / quarter.D ∧
      ((2 : ℕ) : ℝ) / quarter.gap = 4) ∧
    (third.thr 2 (1/16) = 5 ∧ third.r ^ 5 = (1/16) / 2 ∧
      ((5 : ℕ) : ℝ) / third.gap = log (2 / (1/16)) / third.D ∧
      ((5 : ℕ) : ℝ) / third.gap = 15) ∧
    (quarter.thr 4 (4/81) = 4 ∧ quarter.r ^ 4 = (4/81) / 4 ∧
      ((4 : ℕ) : ℝ) / quarter.gap = log (4 / (4/81)) / quarter.D ∧
      ((4 : ℕ) : ℝ) / quarter.gap = 8) := by
  have h2 := quarter.exact_lattice 2 (K := 1) (α := 1/9) (by rw [quarter_ratio]; norm_num)
  have h3 := third.exact_lattice 5 (K := 2) (α := 1/16) (by rw [third_ratio]; norm_num)
  have h5 := quarter.exact_lattice 4 (K := 4) (α := 4/81) (by rw [quarter_ratio]; norm_num)
  refine ⟨⟨h2.1, h2.2.1, h2.2.2, ?_⟩, ⟨h3.1, h3.2.1, h3.2.2, ?_⟩, ⟨h5.1, h5.2.1, h5.2.2, ?_⟩⟩
  · show ((2 : ℕ) : ℝ) / ((1 - 1/4) - 1/4) = 4
    norm_num
  · show ((5 : ℕ) : ℝ) / ((1 - 1/3) - 1/3) = 15
    norm_num
  · show ((4 : ℕ) : ℝ) / ((1 - 1/4) - 1/4) = 8
    norm_num

/-- Concrete two-phase instance: BSC(1/4), threshold 2, uniform-guess search for
`m = 2` (`S = 0`, `g = 1/2`). -/
def toy : Pol := { C := quarter, N := 2, S := 0, g := 1/2 }

theorem toy_good : toy.Good := ⟨by norm_num [toy], by norm_num [toy], by norm_num [toy], by
  show 1 ≤ 2
  norm_num⟩

/-- **Realizability witness for the two-phase recursion**: exact values after three
steps (expected probes `3/2`, false acceptance `1/32`) and the certified
false-acceptance cap `1/6`, which the run respects. -/
theorem two_phase_toy_witness :
    toy.cost 3 St.search = 3/2 ∧ toy.err 3 St.search = 1/32 ∧ toy.Bv = 1/6 ∧
      toy.err 3 St.search ≤ toy.Bv := by
  have hc : toy.cost 3 St.search = 3/2 := by
    simp [Pol.cost, Pol.up, Pol.down, toy, quarter, Chan.q]
    norm_num
  have he : toy.err 3 St.search = 1/32 := by
    simp [Pol.err, Pol.up, Pol.down, Pol.bad, toy, quarter, Chan.q]
    norm_num
  have hb : toy.Bv = 1/6 := by
    simp [Pol.Bv, toy, quarter, Chan.r, Chan.q]
    norm_num
  refine ⟨hc, he, hb, ?_⟩
  rw [he, hb]
  norm_num

theorem quarter_cap : quarter.cap = 3/4 * log 3 - log 2 := by
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have h43 : log ((4 : ℝ) / 3) = log 4 - log 3 := log_div (by norm_num) (by norm_num)
  show log 2 - binEntropy (1/4) = _
  unfold binEntropy
  rw [show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num, show (1 - (1 : ℝ) / 4)⁻¹ = 4 / 3 by norm_num,
    h43, h4]
  ring

theorem quarter_D : quarter.D = 1/2 * log 3 := by
  show ((1 - 1/4) - 1/4) * log ((1 - 1/4) / (1/4)) = (1/2 : ℝ) * log 3
  norm_num

/-- **Burnashev regime escape boundary (obstruction).** On BSC(1/4) the Shannon
capacity is strictly between `0` and `D*`. Consequently, in the regime
`log m = log(1/a) = x`, the Burnashev law `log m / C + log(1/a)/D*` (Burnashev's
converse: cited, not proved here) exceeds the constant-1 law `log(m/a)/D*`
by the factor `(D*/C + 1)/2 > 1`, for every `x > 0`. Constant 1 therefore
requires `log m = o(log 1/a)`. -/
theorem burnashev_capacity_gap_obstruction :
    0 < quarter.cap ∧ quarter.cap < quarter.D ∧
      ∀ x : ℝ, 0 < x → 1 < (x / quarter.cap + x / quarter.D) / (2 * x / quarter.D) := by
  have hcap : 0 < quarter.cap ∧ quarter.cap < quarter.D := by
    rw [quarter_cap, quarter_D]
    have l27 : log (27 : ℝ) = 3 * log 3 := by
      rw [show (27 : ℝ) = 3 ^ 3 by norm_num, log_pow]
      norm_num
    have l16 : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
      norm_num
    have a : log (16 : ℝ) < log 27 := log_lt_log (by norm_num) (by norm_num)
    have b : log (3 : ℝ) < log 16 := log_lt_log (by norm_num) (by norm_num)
    constructor <;> linarith
  refine ⟨hcap.1, hcap.2, ?_⟩
  intro x hx
  have hc := hcap.1
  have hd : 0 < quarter.D := by linarith [hcap.2]
  have hlt : x / quarter.D < x / quarter.cap := by
    rw [div_lt_div_iff₀ hd hc]
    exact mul_lt_mul_of_pos_left hcap.2 hx
  rw [one_lt_div (by positivity)]
  have e : 2 * x / quarter.D = x / quarter.D + x / quarter.D := by ring
  linarith

end V8M15

#print axioms V8M15.chernoff_converse_const_one
#print axioms V8M15.zero_divergence_obstruction
#print axioms V8M15.Chan.wrongAcc_le
#print axioms V8M15.Pol.two_phase_mean_le
#print axioms V8M15.Pol.two_phase_false_accept_le
#print axioms V8M15.confirm_phase_false_accept_bound
#print axioms V8M15.confirm_mean_upper_exact_const_one
#print axioms V8M15.minimax_ratio_tendsto_one
#print axioms V8M15.zero_overshoot_lattice_witnesses
#print axioms V8M15.two_phase_toy_witness
#print axioms V8M15.burnashev_capacity_gap_obstruction
