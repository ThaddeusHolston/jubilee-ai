import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

/-!
# V5-M10 — In-layer nonlinear cross-curvature & third-order remainder trust-region controller

Lean 4.36.0 + Mathlib. Escape-hatch free: no proof holes, no custom axioms, no native code
evaluation, no implementation overrides (checked by `#print axioms` in the report);
compiled with `-DwarningAsError=true`.

Scope. The analytic input is the THIRD-ORDER TAYLOR ENVELOPE, stated pointwise as
`|rem ℓ θ₀ g B d| ≤ R(d)`, where `rem` is the exact remainder of the second-order model
`⟨g,d⟩ + ½ dᵀBd`. The intended instance is `R(d) = (L3/6)‖d‖³` (Lagrange form of Taylor's theorem
under a third-derivative bound `L3` on the segment), but the theorems hold for ANY envelope value,
and they only ask for it at the `1 + K + K(K-1)/2` probe points that the controller uses. Deriving
`R` from network weights (interval Taylor arithmetic) is done in `verify.py`, not here.

Upgrade over Stage-1. V5-C02 `trust_region_strict_descent` assumed a one-sided upper quadratic
model with a known `B`, and its dossier recorded (limitation 1-2) that measured mixed differences
"do not bound [the Gram] without a third-derivative bound" and miss "genuine 3-way effects".
This file closes that gap:

* Part A (pairwise mixed-difference certificate). With probes only (`ℓ` at `θ₀`, `θ₀+Δₖ`,
  `θ₀+Δⱼ+Δₖ`), the composed step's loss change equals the measured second-order prediction
  `pred2` up to an EXACT remainder identity, hence up to the envelope
  `env = R_S + ½ Σ_{j≠k} R_{jk} + |K-2| Σₖ Rₖ`. `pred2 + env < 0` certifies strict descent;
  `pred2 - env > 0` certifies strict ascent. `g` and `B` never need to be known.
* Part B (ray). Exact step-size trichotomy for the pessimistic cubic, the certified set is an
  interval, the root exists in closed form, and the vector Taylor envelope on a ray turns into
  the two-sided cubic sandwich.
* Part C (gate crossing). A ReLU-gated two-unit layer whose second-order model is EXACT on the
  smooth side: the naive Newton step increases the loss; the sharp envelope constant is `32/9`.
* Part D (witnesses). Cross-Hessian `H₁₂ = 23` ray with exact trichotomy at `t = 1/2` and a naive
  second-order false accept; a 3-adapter nonlinear witness where every hypothesis of Part A is
  discharged by a global `L3 = 48` sup-norm envelope and the certificate fires; an equality case
  showing the leading envelope coefficient cannot be lowered; and a proof that pairwise probes are
  blind to the triple term.

Nothing here measures Qwen2.5-7B. All live-GPU quantities stay `[UNMEASURED - ABSTAIN]`.
-/

set_option autoImplicit false

noncomputable section

namespace JubileeV5.M10

open scoped BigOperators

/-! ## Part 0 — Model, remainder, probes -/

section Model

variable {p : ℕ}

/-- Euclidean pairing on `Fin p → ℝ`. -/
def dot (u v : Fin p → ℝ) : ℝ := ∑ i, u i * v i

/-- Matrix-vector product `B v`. -/
def mv (B : Fin p → Fin p → ℝ) (v : Fin p → ℝ) : Fin p → ℝ := fun i => ∑ j, B i j * v j

/-- Bilinear curvature form `uᵀ B v`. -/
def bil (B : Fin p → Fin p → ℝ) (u v : Fin p → ℝ) : ℝ := dot u (mv B v)

/-- Vector addition. -/
def addv (u v : Fin p → ℝ) : Fin p → ℝ := fun i => u i + v i

/-- Scalar multiple `t • u`. -/
def svec (t : ℝ) (u : Fin p → ℝ) : Fin p → ℝ := fun i => t * u i

/-- Composed adapter step `Σ_{k ∈ S} Δₖ`. -/
def vsum (S : Finset ℕ) (Δ : ℕ → Fin p → ℝ) : Fin p → ℝ := fun i => ∑ k ∈ S, Δ k i

/-- Second-order Taylor-model increment `⟨g,d⟩ + ½ dᵀ B d`. -/
def qm (g : Fin p → ℝ) (B : Fin p → Fin p → ℝ) (d : Fin p → ℝ) : ℝ := dot g d + bil B d d / 2

/-- Exact third-order remainder of the second-order model at `θ₀` in direction `d`. -/
def rem (ℓ : (Fin p → ℝ) → ℝ) (θ0 g : Fin p → ℝ) (B : Fin p → Fin p → ℝ) (d : Fin p → ℝ) : ℝ :=
  ℓ (addv θ0 d) - ℓ θ0 - qm g B d

/-- Measured loss change of the step `d` (one forward pass). -/
def chg (ℓ : (Fin p → ℝ) → ℝ) (θ0 d : Fin p → ℝ) : ℝ := ℓ (addv θ0 d) - ℓ θ0

/-- Measured pairwise mixed second difference
`ℓ(θ₀+u+v) - ℓ(θ₀+u) - ℓ(θ₀+v) + ℓ(θ₀)`. -/
def mixd (ℓ : (Fin p → ℝ) → ℝ) (θ0 u v : Fin p → ℝ) : ℝ :=
  ℓ (addv θ0 (addv u v)) - ℓ (addv θ0 u) - ℓ (addv θ0 v) + ℓ θ0

/-- Off-diagonal indicator `[j ≠ k]`. -/
def od (j k : ℕ) : ℝ := if j = k then 0 else 1

/-- Measured second-order prediction of the composed step, from `1 + K + K(K-1)/2` probes:
`Σₖ chg(Δₖ) + ½ Σ_{j≠k} mixd(Δⱼ, Δₖ)`. -/
def pred2 (ℓ : (Fin p → ℝ) → ℝ) (θ0 : Fin p → ℝ) (S : Finset ℕ) (Δ : ℕ → Fin p → ℝ) : ℝ :=
  ∑ k ∈ S, chg ℓ θ0 (Δ k) + (∑ j ∈ S, ∑ k ∈ S, od j k * mixd ℓ θ0 (Δ j) (Δ k)) / 2

/-- Third-order envelope of the pairwise certificate. -/
def env (S : Finset ℕ) (Rd : ℝ) (R1 : ℕ → ℝ) (R2 : ℕ → ℕ → ℝ) : ℝ :=
  Rd + (∑ j ∈ S, ∑ k ∈ S, od j k * R2 j k) / 2 + |(S.card : ℝ) - 2| * ∑ k ∈ S, R1 k

private theorem dot_addv (g u v : Fin p → ℝ) : dot g (addv u v) = dot g u + dot g v := by
  simp only [dot, addv, mul_add, Finset.sum_add_distrib]

private theorem bil_addv (B : Fin p → Fin p → ℝ) (u v : Fin p → ℝ) :
    bil B (addv u v) (addv u v) = bil B u u + bil B u v + bil B v u + bil B v v := by
  simp only [bil, dot, mv, addv, mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- **A0 (Polarization of the second-order model).** The mixed second difference of the
quadratic model is the symmetrized cross-curvature `(uᵀBv + vᵀBu)/2` (no symmetry of `B` assumed). -/
theorem qm_polarization (g : Fin p → ℝ) (B : Fin p → Fin p → ℝ) (u v : Fin p → ℝ) :
    qm g B (addv u v) - qm g B u - qm g B v = (bil B u v + bil B v u) / 2 := by
  simp only [qm, dot_addv, bil_addv]
  ring

private theorem chg_eq (ℓ : (Fin p → ℝ) → ℝ) (θ0 g : Fin p → ℝ) (B : Fin p → Fin p → ℝ)
    (d : Fin p → ℝ) : chg ℓ θ0 d = rem ℓ θ0 g B d + qm g B d := by
  simp only [chg, rem]
  ring

private theorem mixd_eq (ℓ : (Fin p → ℝ) → ℝ) (θ0 g : Fin p → ℝ) (B : Fin p → Fin p → ℝ)
    (u v : Fin p → ℝ) :
    mixd ℓ θ0 u v = rem ℓ θ0 g B (addv u v) - rem ℓ θ0 g B u - rem ℓ θ0 g B v
      + (bil B u v + bil B v u) / 2 := by
  have h := qm_polarization g B u v
  simp only [mixd, rem]
  linarith

/-- **A1 (Mixed differences estimate the cross-curvature to third order).**
For any envelope values at the three probe points, the measured mixed difference is within
`R_{uv} + R_u + R_v` of the symmetrized cross-curvature. With `R = (L3/6)‖·‖³` this is
`O(‖Δ‖³)` against a Gram entry of size `O(‖Δ‖²)`. -/
theorem mixed_difference_gram_bound (ℓ : (Fin p → ℝ) → ℝ) (θ0 g : Fin p → ℝ)
    (B : Fin p → Fin p → ℝ) (u v : Fin p → ℝ) (Ruv Ru Rv : ℝ)
    (huv : |rem ℓ θ0 g B (addv u v)| ≤ Ruv) (hu : |rem ℓ θ0 g B u| ≤ Ru)
    (hv : |rem ℓ θ0 g B v| ≤ Rv) :
    |mixd ℓ θ0 u v - (bil B u v + bil B v u) / 2| ≤ Ruv + Ru + Rv := by
  rw [mixd_eq ℓ θ0 g B u v]
  obtain ⟨a1, a2⟩ := abs_le.mp huv
  obtain ⟨b1, b2⟩ := abs_le.mp hu
  obtain ⟨c1, c2⟩ := abs_le.mp hv
  rw [abs_le]
  constructor <;> linarith

private theorem dot_vsum (g : Fin p → ℝ) (S : Finset ℕ) (Δ : ℕ → Fin p → ℝ) :
    dot g (vsum S Δ) = ∑ k ∈ S, dot g (Δ k) := by
  unfold dot vsum
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem dot_vsum_left (S : Finset ℕ) (Δ : ℕ → Fin p → ℝ) (w : Fin p → ℝ) :
    dot (vsum S Δ) w = ∑ k ∈ S, dot (Δ k) w := by
  unfold dot vsum
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

private theorem mv_vsum (B : Fin p → Fin p → ℝ) (S : Finset ℕ) (Δ : ℕ → Fin p → ℝ) :
    mv B (vsum S Δ) = vsum S (fun k => mv B (Δ k)) := by
  funext i
  unfold mv vsum
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem bil_vsum (B : Fin p → Fin p → ℝ) (S : Finset ℕ) (Δ : ℕ → Fin p → ℝ) :
    bil B (vsum S Δ) (vsum S Δ) = ∑ j ∈ S, ∑ k ∈ S, bil B (Δ j) (Δ k) := by
  unfold bil
  rw [mv_vsum, dot_vsum_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [dot_vsum]

private theorem sum_half (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ S, f k / 2 = (∑ k ∈ S, f k) / 2 := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem od_split (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ S, ∑ k ∈ S, f j k = ∑ k ∈ S, f k k + ∑ j ∈ S, ∑ k ∈ S, od j k * f j k := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have h : ∀ k, f j k = (if j = k then f j k else 0) + od j k * f j k := by
    intro k
    unfold od
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_add_distrib, Finset.sum_ite_eq,
    ite_eq_left hj]

private theorem od_swap (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ S, ∑ k ∈ S, od j k * f k j = ∑ j ∈ S, ∑ k ∈ S, od j k * f j k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  unfold od
  by_cases h : j = k
  · subst h
    rfl
  · simp [h, Ne.symm h]

private theorem od_const_left (S : Finset ℕ) (r : ℕ → ℝ) :
    ∑ j ∈ S, ∑ k ∈ S, od j k * r j = ((S.card : ℝ) - 1) * ∑ j ∈ S, r j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h : ∀ k, od j k * r j = r j - (if j = k then r j else 0) := by
    intro k
    unfold od
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_ite_eq, ite_eq_left hj, nsmul_eq_mul]
  ring

private theorem od_const_right (S : Finset ℕ) (r : ℕ → ℝ) :
    ∑ j ∈ S, ∑ k ∈ S, od j k * r k = ((S.card : ℝ) - 1) * ∑ j ∈ S, r j := by
  rw [od_swap S (fun j _ => r j)]
  exact od_const_left S r

/-- **A2 (Exact pairwise error identity).** For ANY loss and ANY second-order model `(g, B)`,
the measured second-order prediction misses the composed step's loss change by exactly
`rem(Σ Δ) - ½ Σ_{j≠k} rem(Δⱼ+Δₖ) + (K-2) Σₖ rem(Δₖ)`: only third-order remainders survive. -/
theorem pairwise_error_identity (ℓ : (Fin p → ℝ) → ℝ) (θ0 g : Fin p → ℝ)
    (B : Fin p → Fin p → ℝ) (S : Finset ℕ) (Δ : ℕ → Fin p → ℝ) :
    chg ℓ θ0 (vsum S Δ) - pred2 ℓ θ0 S Δ =
      rem ℓ θ0 g B (vsum S Δ)
        - (∑ j ∈ S, ∑ k ∈ S, od j k * rem ℓ θ0 g B (addv (Δ j) (Δ k))) / 2
        + ((S.card : ℝ) - 2) * ∑ k ∈ S, rem ℓ θ0 g B (Δ k) := by
  have h1 : chg ℓ θ0 (vsum S Δ) = rem ℓ θ0 g B (vsum S Δ) + qm g B (vsum S Δ) :=
    chg_eq ℓ θ0 g B _
  have h2 : qm g B (vsum S Δ) = ∑ k ∈ S, qm g B (Δ k)
      + (∑ j ∈ S, ∑ k ∈ S, od j k * bil B (Δ j) (Δ k)) / 2 := by
    unfold qm
    rw [dot_vsum, bil_vsum, od_split S (fun j k => bil B (Δ j) (Δ k)),
      Finset.sum_add_distrib, sum_half]
    ring
  have h3 : pred2 ℓ θ0 S Δ = ∑ k ∈ S, rem ℓ θ0 g B (Δ k) + ∑ k ∈ S, qm g B (Δ k)
      + ((∑ j ∈ S, ∑ k ∈ S, od j k * rem ℓ θ0 g B (addv (Δ j) (Δ k)))
        - (∑ j ∈ S, ∑ k ∈ S, od j k * rem ℓ θ0 g B (Δ j))
        - (∑ j ∈ S, ∑ k ∈ S, od j k * rem ℓ θ0 g B (Δ k))
        + (∑ j ∈ S, ∑ k ∈ S, od j k * ((bil B (Δ j) (Δ k) + bil B (Δ k) (Δ j)) / 2))) / 2 := by
    unfold pred2
    simp only [chg_eq ℓ θ0 g B, mixd_eq ℓ θ0 g B, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  have h4 : ∑ j ∈ S, ∑ k ∈ S, od j k * rem ℓ θ0 g B (Δ j)
      = ((S.card : ℝ) - 1) * ∑ k ∈ S, rem ℓ θ0 g B (Δ k) :=
    od_const_left S (fun j => rem ℓ θ0 g B (Δ j))
  have h5 : ∑ j ∈ S, ∑ k ∈ S, od j k * rem ℓ θ0 g B (Δ k)
      = ((S.card : ℝ) - 1) * ∑ k ∈ S, rem ℓ θ0 g B (Δ k) :=
    od_const_right S (fun j => rem ℓ θ0 g B (Δ j))
  have h6 : ∑ j ∈ S, ∑ k ∈ S, od j k * ((bil B (Δ j) (Δ k) + bil B (Δ k) (Δ j)) / 2)
      = ∑ j ∈ S, ∑ k ∈ S, od j k * bil B (Δ j) (Δ k) := by
    have hsw := od_swap S (fun j k => bil B (Δ j) (Δ k))
    have e : ∀ j k, od j k * ((bil B (Δ j) (Δ k) + bil B (Δ k) (Δ j)) / 2)
        = (od j k * bil B (Δ j) (Δ k) + od j k * bil B (Δ k) (Δ j)) / 2 := by
      intro j k
      ring
    calc ∑ j ∈ S, ∑ k ∈ S, od j k * ((bil B (Δ j) (Δ k) + bil B (Δ k) (Δ j)) / 2)
        = ∑ j ∈ S, ∑ k ∈ S, (od j k * bil B (Δ j) (Δ k) + od j k * bil B (Δ k) (Δ j)) / 2 := by
          simp only [e]
      _ = (∑ j ∈ S, ∑ k ∈ S, od j k * bil B (Δ j) (Δ k)
            + ∑ j ∈ S, ∑ k ∈ S, od j k * bil B (Δ k) (Δ j)) / 2 := by
          simp only [sum_half, Finset.sum_add_distrib]
      _ = ∑ j ∈ S, ∑ k ∈ S, od j k * bil B (Δ j) (Δ k) := by
          rw [hsw]
          ring
  linear_combination h1 + h2 - h3 + h4 / 2 + h5 / 2 - h6 / 2

/-- **A3 (Pairwise third-order bound).** With envelope values at the composed point, the
singletons and the off-diagonal pairs, the measured prediction is within `env`. -/
theorem pairwise_third_order_bound (ℓ : (Fin p → ℝ) → ℝ) (θ0 g : Fin p → ℝ)
    (B : Fin p → Fin p → ℝ) (S : Finset ℕ) (Δ : ℕ → Fin p → ℝ) (Rd : ℝ) (R1 : ℕ → ℝ)
    (R2 : ℕ → ℕ → ℝ)
    (hd : |rem ℓ θ0 g B (vsum S Δ)| ≤ Rd)
    (h1 : ∀ k ∈ S, |rem ℓ θ0 g B (Δ k)| ≤ R1 k)
    (h2 : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → |rem ℓ θ0 g B (addv (Δ j) (Δ k))| ≤ R2 j k) :
    |chg ℓ θ0 (vsum S Δ) - pred2 ℓ θ0 S Δ| ≤ env S Rd R1 R2 := by
  rw [pairwise_error_identity ℓ θ0 g B S Δ]
  have hb : |∑ j ∈ S, ∑ k ∈ S, od j k * rem ℓ θ0 g B (addv (Δ j) (Δ k))|
      ≤ ∑ j ∈ S, ∑ k ∈ S, od j k * R2 j k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    unfold od
    split_ifs with hjk
    · simp
    · rw [one_mul, one_mul]
      exact h2 j hj k hk hjk
  have hA : |∑ k ∈ S, rem ℓ θ0 g B (Δ k)| ≤ ∑ k ∈ S, R1 k :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)
  have hc : |((S.card : ℝ) - 2) * ∑ k ∈ S, rem ℓ θ0 g B (Δ k)|
      ≤ |(S.card : ℝ) - 2| * ∑ k ∈ S, R1 k := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  obtain ⟨hd1, hd2⟩ := abs_le.mp hd
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  unfold env
  rw [abs_le]
  constructor <;> linarith

/-- **A4 (Certified nonlinear strict descent from pairwise probes).** `pred2 + env < 0`
implies the composed step strictly decreases the true loss. -/
theorem pairwise_certified_descent (ℓ : (Fin p → ℝ) → ℝ) (θ0 g : Fin p → ℝ)
    (B : Fin p → Fin p → ℝ) (S : Finset ℕ) (Δ : ℕ → Fin p → ℝ) (Rd : ℝ) (R1 : ℕ → ℝ)
    (R2 : ℕ → ℕ → ℝ)
    (hd : |rem ℓ θ0 g B (vsum S Δ)| ≤ Rd)
    (h1 : ∀ k ∈ S, |rem ℓ θ0 g B (Δ k)| ≤ R1 k)
    (h2 : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → |rem ℓ θ0 g B (addv (Δ j) (Δ k))| ≤ R2 j k)
    (hcert : pred2 ℓ θ0 S Δ + env S Rd R1 R2 < 0) :
    ℓ (addv θ0 (vsum S Δ)) < ℓ θ0 := by
  have h := (abs_le.mp (pairwise_third_order_bound ℓ θ0 g B S Δ Rd R1 R2 hd h1 h2)).2
  unfold chg at h
  linarith

/-- **A5 (Certified rejection).** `pred2 - env > 0` implies the composed step strictly
increases the true loss, so the controller may reject without a replay. -/
theorem pairwise_certified_ascent (ℓ : (Fin p → ℝ) → ℝ) (θ0 g : Fin p → ℝ)
    (B : Fin p → Fin p → ℝ) (S : Finset ℕ) (Δ : ℕ → Fin p → ℝ) (Rd : ℝ) (R1 : ℕ → ℝ)
    (R2 : ℕ → ℕ → ℝ)
    (hd : |rem ℓ θ0 g B (vsum S Δ)| ≤ Rd)
    (h1 : ∀ k ∈ S, |rem ℓ θ0 g B (Δ k)| ≤ R1 k)
    (h2 : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → |rem ℓ θ0 g B (addv (Δ j) (Δ k))| ≤ R2 j k)
    (hrej : 0 < pred2 ℓ θ0 S Δ - env S Rd R1 R2) :
    ℓ θ0 < ℓ (addv θ0 (vsum S Δ)) := by
  have h := (abs_le.mp (pairwise_third_order_bound ℓ θ0 g B S Δ Rd R1 R2 hd h1 h2)).1
  unfold chg at h
  linarith

end Model

/-! ## Part B — Ray step-size controller -/

section Ray

variable {p : ℕ}

/-- Pessimistic cubic along a ray: relief `a`, curvature `c`, envelope `κ = L3‖u‖³`. -/
def upperCubic (a c κ t : ℝ) : ℝ := -a * t + c / 2 * t ^ 2 + κ / 6 * t ^ 3

/-- Optimistic cubic along a ray. -/
def lowerCubic (a c κ t : ℝ) : ℝ := -a * t + c / 2 * t ^ 2 - κ / 6 * t ^ 3

/-- Reduced quadratic: `upperCubic a c κ t = t * rayQ a c κ t`. -/
def rayQ (a c κ t : ℝ) : ℝ := κ / 6 * t ^ 2 + c / 2 * t - a

/-- **B0 (Second-order model on a ray).** -/
theorem qm_ray (g u : Fin p → ℝ) (B : Fin p → Fin p → ℝ) (t : ℝ) :
    qm g B (svec t u) = t * dot g u + t ^ 2 * bil B u u / 2 := by
  have e1 : dot g (svec t u) = t * dot g u := by
    unfold dot svec
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have e2 : bil B (svec t u) (svec t u) = t ^ 2 * bil B u u := by
    unfold bil dot mv svec
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold qm
  rw [e1, e2]

/-- **B1 (The certified step set is an interval).** With positive relief and a nonnegative
envelope, if step `t` is certified (`rayQ ≤ 0`) then every smaller positive step is strictly
certified. -/
theorem ray_certified_interval (a c κ s t : ℝ) (ha : 0 < a) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hst : s < t) (ht : rayQ a c κ t ≤ 0) : rayQ a c κ s < 0 := by
  have key : t * rayQ a c κ s = s * rayQ a c κ t - (t - s) * a + κ / 6 * (t * s) * (s - t) := by
    unfold rayQ
    ring
  have h1 : s * rayQ a c κ t ≤ 0 := by nlinarith
  have h2 : 0 < (t - s) * a := mul_pos (by linarith) ha
  have h3 : κ / 6 * (t * s) * (s - t) ≤ 0 := by
    have hk6 : 0 ≤ κ / 6 * (t * s) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have h4 : t * rayQ a c κ s < 0 := by linarith
  by_contra hc
  have hc' := not_lt.mp hc
  have : 0 ≤ t * rayQ a c κ s := mul_nonneg (by linarith) hc'
  linarith

/-- **B2 (Exact ray step-size trichotomy).** If `τ > 0` is a root of `rayQ`, then for every
`t > 0` the pessimistic cubic is negative, zero, or positive exactly when `t < τ`, `t = τ`,
`t > τ`. -/
theorem ray_trichotomy (a c κ τ t : ℝ) (ha : 0 < a) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hroot : rayQ a c κ τ = 0) (ht : 0 < t) :
    (upperCubic a c κ t < 0 ↔ t < τ) ∧ (upperCubic a c κ t = 0 ↔ t = τ) ∧
      (0 < upperCubic a c κ t ↔ τ < t) := by
  unfold rayQ at hroot
  have hX : 0 < κ / 6 * τ + c / 2 := by
    by_contra h
    have h' := not_lt.mp h
    have : τ * (κ / 6 * τ + c / 2) ≤ 0 := by nlinarith
    nlinarith
  have hw : 0 < κ / 6 * (t + τ) + c / 2 := by nlinarith
  have hP : 0 < t * (κ / 6 * (t + τ) + c / 2) := mul_pos ht hw
  have hfac : upperCubic a c κ t = t * (κ / 6 * (t + τ) + c / 2) * (t - τ) := by
    unfold upperCubic
    linear_combination t * hroot
  rw [hfac]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc
    have := mul_nonneg hP.le (sub_nonneg.mpr (not_lt.mp hc))
    linarith
  · have := mul_pos hP (sub_pos.mpr h)
    linarith
  · rcases mul_eq_zero.mp h with h0 | h0
    · linarith
    · linarith
  · rw [h, sub_self, mul_zero]
  · by_contra hc
    have := mul_nonneg hP.le (sub_nonneg.mpr (not_lt.mp hc))
    linarith
  · exact mul_pos hP (sub_pos.mpr h)

/-- **B3 (Closed-form certified radius).** For `a > 0`, `κ > 0` the root
`τ = (√(9c² + 24κa) - 3c) / (2κ)` is positive and solves `rayQ = 0`, for every sign of `c`. -/
theorem ray_root_exists (a c κ : ℝ) (ha : 0 < a) (hκ : 0 < κ) :
    ∃ τ : ℝ, 0 < τ ∧ rayQ a c κ τ = 0 := by
  have hD : 0 ≤ 9 * c ^ 2 + 24 * κ * a := by nlinarith [sq_nonneg c, mul_pos hκ ha]
  obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 9 * c ^ 2 + 24 * κ * a :=
    ⟨Real.sqrt (9 * c ^ 2 + 24 * κ * a), Real.sqrt_nonneg _, Real.sq_sqrt hD⟩
  have hgt : 3 * c < s := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith [mul_pos hκ ha, mul_nonneg hs0 (sub_nonneg.mpr hc')]
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  refine ⟨(s - 3 * c) / (2 * κ), div_pos (by linarith) (by linarith), ?_⟩
  have key : rayQ a c κ ((s - 3 * c) / (2 * κ)) = (s ^ 2 - (9 * c ^ 2 + 24 * κ * a)) / (24 * κ) := by
    unfold rayQ
    field_simp
    ring
  rw [key, hs2, sub_self, zero_div]

/-- **B4 (Two-sided third-order ray certificate).** If the Taylor envelope holds at the step
`t u` with constant `κ` (`κ = L3 ‖u‖³` for the `L3/6 ‖d‖³` envelope), the true loss change is
sandwiched between the optimistic and pessimistic cubics in the relief `-⟨g,u⟩` and the
curvature `uᵀBu`. -/
theorem ray_third_order_certificate (ℓ : (Fin p → ℝ) → ℝ) (θ0 g u : Fin p → ℝ)
    (B : Fin p → Fin p → ℝ) (t κ : ℝ)
    (henv : |rem ℓ θ0 g B (svec t u)| ≤ κ / 6 * t ^ 3) :
    lowerCubic (-dot g u) (bil B u u) κ t ≤ chg ℓ θ0 (svec t u) ∧
      chg ℓ θ0 (svec t u) ≤ upperCubic (-dot g u) (bil B u u) κ t := by
  have hq := qm_ray g u B t
  have hc := chg_eq ℓ θ0 g B (svec t u)
  obtain ⟨h1, h2⟩ := abs_le.mp henv
  unfold lowerCubic upperCubic
  constructor <;> nlinarith

/-- **B5 (Certified ray step).** Envelope at `t` plus `0 < t < τ` (root of `rayQ`) gives
strict descent; this is the controller's analytic acceptance rule. -/
theorem ray_certified_step (ℓ : (Fin p → ℝ) → ℝ) (θ0 g u : Fin p → ℝ)
    (B : Fin p → Fin p → ℝ) (t κ τ : ℝ) (ha : 0 < -dot g u) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hroot : rayQ (-dot g u) (bil B u u) κ τ = 0) (ht : 0 < t) (htτ : t < τ)
    (henv : |rem ℓ θ0 g B (svec t u)| ≤ κ / 6 * t ^ 3) :
    ℓ (addv θ0 (svec t u)) < ℓ θ0 := by
  have h1 := (ray_third_order_certificate ℓ θ0 g u B t κ henv).2
  have h2 := ((ray_trichotomy _ _ κ τ t ha hκ hτ hroot ht).1).mpr htτ
  unfold chg at h1
  linarith

end Ray

/-! ## Part C — Gate-crossing (ReLU kink) countermodel -/

section Kink

/-- ReLU gate. -/
def relu (x : ℝ) : ℝ := max x 0

/-- Two-unit layer: identity unit `h₁ = w` with target `2`, ReLU unit `h₂ = relu(w - 1)`
with penalty weight `4`. -/
def kinkLoss (w : ℝ) : ℝ := (w - 2) ^ 2 / 2 + 4 * relu (w - 1)

/-- Second-order Taylor model at `w₀ = 0` (`g = -2`, `H = 1`). -/
def kinkModel (t : ℝ) : ℝ := -2 * t + t ^ 2 / 2

/-- **C1 (The second-order model is exact on the smooth side).** Every derivative of every
order at `w₀ = 0` is seen exactly; any locally estimated third-order constant is `0`. -/
theorem relu_kink_local_model_exact (t : ℝ) (ht : t ≤ 1) :
    kinkLoss t - kinkLoss 0 = kinkModel t := by
  unfold kinkLoss kinkModel relu
  rw [max_eq_right (by linarith : t - 1 ≤ 0), max_eq_right (by norm_num : (0 : ℝ) - 1 ≤ 0)]
  ring

/-- **C2 (Naive Newton step crosses the gate and fails).** The exact minimizer `t = 2` of the
locally exact model predicts `-2`, but the true loss rises by `+2`. -/
theorem relu_kink_naive_newton_false_accept :
    kinkModel 2 = -2 ∧ (∀ t : ℝ, kinkModel 2 ≤ kinkModel t) ∧ kinkLoss 2 - kinkLoss 0 = 2 := by
  refine ⟨by norm_num [kinkModel], fun t => ?_, ?_⟩
  · unfold kinkModel
    nlinarith [sq_nonneg (t - 2)]
  · unfold kinkLoss relu
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2 - 1), max_eq_right (by norm_num : (0 : ℝ) - 1 ≤ 0)]
    norm_num

private theorem kink_rem (t : ℝ) : kinkLoss t - kinkLoss 0 - kinkModel t = 4 * relu (t - 1) := by
  unfold kinkLoss kinkModel relu
  rw [max_eq_right (by norm_num : (0 : ℝ) - 1 ≤ 0)]
  ring

/-- **C3 (Sharp global envelope across the gate).** `L3 = 32/9` is a valid third-order
envelope for every `t ≥ 0`, and every `L3 < 32/9` fails at `t = 3/2`. -/
theorem relu_kink_sharp_envelope :
    (∀ t : ℝ, 0 ≤ t → |kinkLoss t - kinkLoss 0 - kinkModel t| ≤ (32 / 9) / 6 * t ^ 3) ∧
    (∀ L : ℝ, L < 32 / 9 →
      L / 6 * (3 / 2) ^ 3 < |kinkLoss (3 / 2) - kinkLoss 0 - kinkModel (3 / 2)|) := by
  refine ⟨fun t ht => ?_, fun L hL => ?_⟩
  · rw [kink_rem]
    have hr : 0 ≤ relu (t - 1) := le_max_right _ _
    rw [abs_of_nonneg (by linarith)]
    rcases le_or_gt t 1 with h | h
    · rw [show relu (t - 1) = 0 from max_eq_right (by linarith)]
      have : 0 ≤ t ^ 3 := pow_nonneg ht 3
      nlinarith
    · rw [show relu (t - 1) = t - 1 from max_eq_left (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg (2 * t - 3)) (by linarith : (0 : ℝ) ≤ t + 3)]
  · rw [kink_rem]
    have h12 : relu ((3 : ℝ) / 2 - 1) = 1 / 2 := by
      unfold relu
      rw [max_eq_left (by norm_num)]
      norm_num
    rw [h12, abs_of_pos (by norm_num)]
    nlinarith

/-- **C4 (Third-order controller on the kink).** With the sharp envelope `κ = 32/9`, the true
change is below the pessimistic cubic for every `t ≥ 0`; the naive step `t = 2` is NOT certified
(pessimistic `> 0`) and NOT rejected (optimistic `< 0`): it is sent to replay, where it truly
increases the loss. The unit step `t = 1` is certified and truly decreases the loss. -/
theorem relu_kink_certificate_decision :
    (∀ t : ℝ, 0 ≤ t → kinkLoss t - kinkLoss 0 ≤ upperCubic 2 1 (32 / 9) t) ∧
    0 < upperCubic 2 1 (32 / 9) 2 ∧ lowerCubic 2 1 (32 / 9) 2 < 0 ∧
    kinkLoss 0 < kinkLoss 2 ∧
    upperCubic 2 1 (32 / 9) 1 < 0 ∧ kinkLoss 1 < kinkLoss 0 := by
  refine ⟨fun t ht => ?_, by norm_num [upperCubic], by norm_num [lowerCubic], ?_,
    by norm_num [upperCubic], ?_⟩
  · have h := (abs_le.mp (relu_kink_sharp_envelope.1 t ht)).2
    unfold kinkModel at h
    unfold upperCubic
    linarith
  · have h := relu_kink_naive_newton_false_accept.2.2
    linarith
  · have h := relu_kink_local_model_exact 1 le_rfl
    unfold kinkModel at h
    linarith

end Kink

/-! ## Part D — Witnesses: `H₁₂ = 23` ray, 3-adapter certificate, equality case, blindness -/

section Witness

/-- Gradient of the 2-D witness: relief `12` per coordinate. -/
def g2 : Fin 2 → ℝ := fun _ => -12

/-- Hessian with self-curvature `9` and adversarial cross-curvature `H₁₂ = 23`. -/
def B2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 9 else 23

/-- Nonlinear 2-D loss: exact quadratic part plus a cubic `32 x² y`. -/
def ell23 (v : Fin 2 → ℝ) : ℝ := dot g2 v + bil B2 v v / 2 + 32 * (v 0 ^ 2 * v 1)

/-- Origin of `ℝ²`. -/
def zero2 : Fin 2 → ℝ := fun _ => 0

/-- Composed direction `(1, 1)` (both adapters). -/
def one2 : Fin 2 → ℝ := fun _ => 1

/-- Single adapter direction `e_i`. -/
def ax2 (i : Fin 2) : Fin 2 → ℝ := fun j => if j = i then 1 else 0

private theorem addv_zero2 (d : Fin 2 → ℝ) : addv zero2 d = d := by
  funext i
  simp [addv, zero2]

private theorem ell23_zero : ell23 zero2 = 0 := by
  simp [ell23, zero2, dot, bil, mv]

private theorem ell23_ray (t : ℝ) : chg ell23 zero2 (svec t one2) = upperCubic 24 64 192 t := by
  unfold chg
  rw [addv_zero2, ell23_zero]
  simp [ell23, dot, bil, mv, g2, B2, svec, one2, Fin.sum_univ_two, upperCubic]
  ring

/-- **D1 (Cross-Hessian `H₁₂ = 23` adversarial ray).** Each adapter alone strictly helps at the
unit step, both together strictly hurt; along the joint ray the true loss change equals the
pessimistic cubic with `κ = L3 = 192`, so the exact trichotomy holds at `τ = 1/2`; and the naive
second-order model accepts `t = 5/8` although the true loss rises there. -/
theorem h12_23_adversarial_ray :
    B2 0 1 = 23 ∧ B2 1 0 = 23 ∧ rayQ 24 64 192 (1 / 2) = 0 ∧
    (∀ t : ℝ, 0 < t →
      (ell23 (addv zero2 (svec t one2)) < ell23 zero2 ↔ t < 1 / 2) ∧
      (ell23 (addv zero2 (svec t one2)) = ell23 zero2 ↔ t = 1 / 2) ∧
      (ell23 zero2 < ell23 (addv zero2 (svec t one2)) ↔ 1 / 2 < t)) ∧
    ell23 (addv zero2 (ax2 0)) < ell23 zero2 ∧ ell23 (addv zero2 (ax2 1)) < ell23 zero2 ∧
    ell23 zero2 < ell23 (addv zero2 one2) ∧
    qm g2 B2 (svec (5 / 8) one2) < 0 ∧
    ell23 zero2 < ell23 (addv zero2 (svec (5 / 8) one2)) := by
  have hroot : rayQ 24 64 192 (1 / 2) = 0 := by norm_num [rayQ]
  refine ⟨by simp [B2], by simp [B2], hroot, fun t ht => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ :=
      ray_trichotomy 24 64 192 (1 / 2) t (by norm_num) (by norm_num) (by norm_num) hroot ht
    have hr := ell23_ray t
    unfold chg at hr
    refine ⟨⟨fun h => h1.mp (by linarith), fun h => by linarith [h1.mpr h]⟩,
      ⟨fun h => h2.mp (by linarith), fun h => by linarith [h2.mpr h]⟩,
      ⟨fun h => h3.mp (by linarith), fun h => by linarith [h3.mpr h]⟩⟩
  · rw [addv_zero2, ell23_zero]
    simp [ell23, dot, bil, mv, g2, B2, ax2, Fin.sum_univ_two]
    norm_num
  · rw [addv_zero2, ell23_zero]
    simp [ell23, dot, bil, mv, g2, B2, ax2, Fin.sum_univ_two]
    norm_num
  · rw [addv_zero2, ell23_zero]
    simp [ell23, dot, bil, mv, g2, B2, one2, Fin.sum_univ_two]
    norm_num
  · simp [qm, dot, bil, mv, g2, B2, svec, one2, Fin.sum_univ_two]
    norm_num
  · have hr := ell23_ray (5 / 8)
    unfold chg at hr
    have : 0 < upperCubic 24 64 192 (5 / 8) := by norm_num [upperCubic]
    linarith

/-- **D2 (Global sup-norm envelope of the `H₁₂ = 23` witness).** `L3 = 192`:
`|rem(d)| ≤ (192/6) ‖d‖∞³` for every `d`. -/
theorem h12_23_global_envelope (d : Fin 2 → ℝ) :
    |rem ell23 zero2 g2 B2 d| ≤ 192 / 6 * max |d 0| |d 1| ^ 3 := by
  have hr : rem ell23 zero2 g2 B2 d = 32 * (d 0 ^ 2 * d 1) := by
    unfold rem
    rw [addv_zero2, ell23_zero]
    unfold ell23 qm
    ring
  rw [hr, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  have h0 : |d 0| ≤ max |d 0| |d 1| := le_max_left _ _
  have h1 : |d 1| ≤ max |d 0| |d 1| := le_max_right _ _
  have hp : |d 0| ^ 2 * |d 1| ≤ max |d 0| |d 1| ^ 2 * max |d 0| |d 1| := by gcongr
  have e : max |d 0| |d 1| ^ 3 = max |d 0| |d 1| ^ 2 * max |d 0| |d 1| := by ring
  rw [e]
  linarith

/-- Gradient of the 3-D witness. -/
def g3 : Fin 3 → ℝ := fun _ => -12

/-- 3-D Hessian: self-curvature `9`, cross-curvature `H₁₂ = 23`, other pairs `0`. -/
def B3 : Fin 3 → Fin 3 → ℝ := fun i j =>
  if i = j then 9 else if i.val + j.val = 1 then 23 else 0

/-- Nonlinear 3-D loss with a genuine three-way term `κ xyz` invisible to every pairwise probe. -/
def ell3 (κ : ℝ) (v : Fin 3 → ℝ) : ℝ := dot g3 v + bil B3 v v / 2 + κ * (v 0 * v 1 * v 2)

/-- Origin of `ℝ³`. -/
def zero3 : Fin 3 → ℝ := fun _ => 0

/-- Adapter `k` with scale `t`: `t eₖ`. -/
def ax3 (t : ℝ) (k : ℕ) : Fin 3 → ℝ := fun i => if i.val = k then t else 0

/-- The three-adapter team. -/
def S3 : Finset ℕ := {0, 1, 2}

/-- Sup norm on `ℝ³`. -/
def ninf3 (d : Fin 3 → ℝ) : ℝ := max |d 0| (max |d 1| |d 2|)

private theorem addv_zero3 (d : Fin 3 → ℝ) : addv zero3 d = d := by
  funext i
  simp [addv, zero3]

private theorem ell3_zero (κ : ℝ) : ell3 κ zero3 = 0 := by
  simp [ell3, zero3, dot, bil, mv]

/-- **D3 (Exact remainder of the 3-D witness).** -/
theorem ell3_rem (κ : ℝ) (d : Fin 3 → ℝ) :
    rem (ell3 κ) zero3 g3 B3 d = κ * (d 0 * d 1 * d 2) := by
  unfold rem
  rw [addv_zero3, ell3_zero]
  unfold ell3 qm
  ring

/-- **D4 (Global sup-norm envelope, `L3 = 6|κ|`).** -/
theorem ell3_global_envelope (κ : ℝ) (d : Fin 3 → ℝ) :
    |rem (ell3 κ) zero3 g3 B3 d| ≤ |κ| * ninf3 d ^ 3 := by
  rw [ell3_rem, abs_mul, abs_mul, abs_mul]
  have h0 : |d 0| ≤ ninf3 d := le_max_left _ _
  have h1 : |d 1| ≤ ninf3 d := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : |d 2| ≤ ninf3 d := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn : 0 ≤ ninf3 d := le_trans (abs_nonneg _) h0
  have hp : |d 0| * |d 1| * |d 2| ≤ ninf3 d * ninf3 d * ninf3 d :=
    mul_le_mul (mul_le_mul h0 h1 (abs_nonneg _) hn) h2 (abs_nonneg _) (mul_nonneg hn hn)
  have e : ninf3 d ^ 3 = ninf3 d * ninf3 d * ninf3 d := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hp (abs_nonneg κ)

private theorem ax3_rem_zero (κ t : ℝ) (k : ℕ) (hk : k ∈ S3) :
    rem (ell3 κ) zero3 g3 B3 (ax3 t k) = 0 := by
  rw [ell3_rem]
  simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> simp [ax3]

private theorem pair_rem_zero (κ t : ℝ) (j k : ℕ) (hj : j ∈ S3) (hk : k ∈ S3) :
    rem (ell3 κ) zero3 g3 B3 (addv (ax3 t j) (ax3 t k)) = 0 := by
  rw [ell3_rem]
  simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hj hk
  rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> simp [ax3, addv]

private theorem vsum_ax3 (t : ℝ) : vsum S3 (ax3 t) = fun _ => t := by
  funext i
  fin_cases i <;> simp [vsum, S3, ax3]

private theorem chg_ell3 (κ t : ℝ) :
    chg (ell3 κ) zero3 (vsum S3 (ax3 t)) = -36 * t + 73 / 2 * t ^ 2 + κ * t ^ 3 := by
  unfold chg
  rw [vsum_ax3, addv_zero3, ell3_zero]
  simp [ell3, dot, bil, mv, g3, B3, Fin.sum_univ_three]
  ring

private theorem pred2_ell3 (κ t : ℝ) :
    pred2 (ell3 κ) zero3 S3 (ax3 t) = chg (ell3 κ) zero3 (vsum S3 (ax3 t)) - κ * t ^ 3 := by
  have h := pairwise_error_identity (ell3 κ) zero3 g3 B3 S3 (ax3 t)
  have hs : ∑ k ∈ S3, rem (ell3 κ) zero3 g3 B3 (ax3 t k) = 0 :=
    Finset.sum_eq_zero (fun k hk => ax3_rem_zero κ t k hk)
  have hp : ∑ j ∈ S3, ∑ k ∈ S3, od j k * rem (ell3 κ) zero3 g3 B3 (addv (ax3 t j) (ax3 t k)) = 0 :=
    Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (fun k hk => by
      rw [pair_rem_zero κ t j k hj hk, mul_zero]))
  have hd : rem (ell3 κ) zero3 g3 B3 (vsum S3 (ax3 t)) = κ * t ^ 3 := by
    rw [ell3_rem, vsum_ax3]
    ring
  rw [hs, hp, hd] at h
  linarith

private theorem env_witness :
    env S3 (|(8 : ℝ)| * ninf3 (vsum S3 (ax3 (1 / 2))) ^ 3)
      (fun k => |(8 : ℝ)| * ninf3 (ax3 (1 / 2) k) ^ 3)
      (fun j k => |(8 : ℝ)| * ninf3 (addv (ax3 (1 / 2) j) (ax3 (1 / 2) k)) ^ 3) = 7 := by
  rw [vsum_ax3]
  simp [env, S3, od, ninf3, ax3, addv]
  norm_num

/-- **D5 (Non-vacuity of Part A on a nonlinear loss).** Three adapters with relief `6` each,
cross-curvature `H₁₂ = 23`, and a genuine three-way cubic term (`rem = 1 ≠ 0` at the composed
step). Every hypothesis of `pairwise_certified_descent` is discharged by the global `L3 = 48`
sup-norm envelope; the measured prediction is `-71/8`, the envelope is `7`, the certificate
`-71/8 + 7 < 0` fires, and the true loss strictly decreases. -/
theorem gram_certificate_realizability_witness :
    (|rem (ell3 8) zero3 g3 B3 (vsum S3 (ax3 (1 / 2)))|
        ≤ |(8 : ℝ)| * ninf3 (vsum S3 (ax3 (1 / 2))) ^ 3) ∧
    (∀ k ∈ S3, |rem (ell3 8) zero3 g3 B3 (ax3 (1 / 2) k)|
        ≤ |(8 : ℝ)| * ninf3 (ax3 (1 / 2) k) ^ 3) ∧
    (∀ j ∈ S3, ∀ k ∈ S3, j ≠ k →
      |rem (ell3 8) zero3 g3 B3 (addv (ax3 (1 / 2) j) (ax3 (1 / 2) k))|
        ≤ |(8 : ℝ)| * ninf3 (addv (ax3 (1 / 2) j) (ax3 (1 / 2) k)) ^ 3) ∧
    B3 0 1 = 23 ∧
    rem (ell3 8) zero3 g3 B3 (vsum S3 (ax3 (1 / 2))) = 1 ∧
    pred2 (ell3 8) zero3 S3 (ax3 (1 / 2)) = -71 / 8 ∧
    env S3 (|(8 : ℝ)| * ninf3 (vsum S3 (ax3 (1 / 2))) ^ 3)
      (fun k => |(8 : ℝ)| * ninf3 (ax3 (1 / 2) k) ^ 3)
      (fun j k => |(8 : ℝ)| * ninf3 (addv (ax3 (1 / 2) j) (ax3 (1 / 2) k)) ^ 3) = 7 ∧
    ell3 8 (addv zero3 (vsum S3 (ax3 (1 / 2)))) < ell3 8 zero3 := by
  have hd := ell3_global_envelope 8 (vsum S3 (ax3 (1 / 2)))
  have h1 : ∀ k ∈ S3, |rem (ell3 8) zero3 g3 B3 (ax3 (1 / 2) k)|
      ≤ |(8 : ℝ)| * ninf3 (ax3 (1 / 2) k) ^ 3 := fun k _ => ell3_global_envelope 8 _
  have h2 : ∀ j ∈ S3, ∀ k ∈ S3, j ≠ k →
      |rem (ell3 8) zero3 g3 B3 (addv (ax3 (1 / 2) j) (ax3 (1 / 2) k))|
        ≤ |(8 : ℝ)| * ninf3 (addv (ax3 (1 / 2) j) (ax3 (1 / 2) k)) ^ 3 :=
    fun j _ k _ _ => ell3_global_envelope 8 _
  have hp : pred2 (ell3 8) zero3 S3 (ax3 (1 / 2)) = -71 / 8 := by
    rw [pred2_ell3, chg_ell3]
    norm_num
  refine ⟨hd, h1, h2, by simp [B3], ?_, hp, env_witness, ?_⟩
  · rw [ell3_rem, vsum_ax3]
    norm_num
  · apply pairwise_certified_descent (ell3 8) zero3 g3 B3 S3 (ax3 (1 / 2)) _ _ _ hd h1 h2
    rw [hp, env_witness]
    norm_num

/-- **D6 (Equality case: the leading envelope coefficient cannot be lowered).** For `κ = 71`,
`t = 1/2`, the exact remainders are valid envelope values (`71/8` at the composed step, `0` at
every singleton and pair), the true change is exactly `0` (no descent), and `pred2 + env = 0`.
Hence for every `λ < 1`, the shrunken certificate `pred2 + λ · R_S < 0` would accept a step that
does not decrease the loss. -/
theorem gram_certificate_sharp_equality :
    ell3 71 (addv zero3 (vsum S3 (ax3 (1 / 2)))) = ell3 71 zero3 ∧
    rem (ell3 71) zero3 g3 B3 (vsum S3 (ax3 (1 / 2))) = 71 / 8 ∧
    (∀ k ∈ S3, rem (ell3 71) zero3 g3 B3 (ax3 (1 / 2) k) = 0) ∧
    (∀ j ∈ S3, ∀ k ∈ S3, rem (ell3 71) zero3 g3 B3 (addv (ax3 (1 / 2) j) (ax3 (1 / 2) k)) = 0) ∧
    pred2 (ell3 71) zero3 S3 (ax3 (1 / 2)) + env S3 (71 / 8) (fun _ => 0) (fun _ _ => 0) = 0 ∧
    (∀ lam : ℝ, lam < 1 → pred2 (ell3 71) zero3 S3 (ax3 (1 / 2)) + lam * (71 / 8) < 0) := by
  have hc := chg_ell3 71 (1 / 2)
  have hp := pred2_ell3 71 (1 / 2)
  have hc0 : chg (ell3 71) zero3 (vsum S3 (ax3 (1 / 2))) = 0 := by
    rw [hc]
    norm_num
  have hp' : pred2 (ell3 71) zero3 S3 (ax3 (1 / 2)) = -71 / 8 := by
    rw [hp, hc0]
    norm_num
  refine ⟨?_, ?_, fun k hk => ax3_rem_zero 71 (1 / 2) k hk,
    fun j hj k hk => pair_rem_zero 71 (1 / 2) j k hj hk, ?_, fun lam hlam => ?_⟩
  · unfold chg at hc0
    linarith
  · rw [ell3_rem, vsum_ax3]
    norm_num
  · rw [hp']
    simp [env]
    norm_num
  · rw [hp']
    linarith

/-- **D7 (Pairwise probes are blind to the triple term).** For every `κ` and `t`, all singleton
and pairwise probes of `ell3 κ` coincide with those of `ell3 0` (identical `pred2`), while the
composed step differs by exactly `κ t³`. A certificate built from pairwise data alone therefore
needs the composed-point envelope `R_S`. -/
theorem pairwise_probes_blind_to_triple_term (κ t : ℝ) :
    pred2 (ell3 κ) zero3 S3 (ax3 t) = pred2 (ell3 0) zero3 S3 (ax3 t) ∧
    chg (ell3 κ) zero3 (vsum S3 (ax3 t)) = chg (ell3 0) zero3 (vsum S3 (ax3 t)) + κ * t ^ 3 := by
  rw [pred2_ell3, pred2_ell3, chg_ell3, chg_ell3]
  constructor <;> ring

/-- **D8 (Pairwise-only controller false-accepts).** At `κ = 72`, `t = 1/2` the measured
second-order prediction is `-71/8 < 0` while the true loss strictly increases. -/
theorem pairwise_only_false_accept :
    pred2 (ell3 72) zero3 S3 (ax3 (1 / 2)) < 0 ∧
    ell3 72 zero3 < ell3 72 (addv zero3 (vsum S3 (ax3 (1 / 2)))) := by
  have hc := chg_ell3 72 (1 / 2)
  have hp := pred2_ell3 72 (1 / 2)
  rw [hc] at hp
  constructor
  · rw [hp]
    norm_num
  · unfold chg at hc
    norm_num at hc
    linarith

end Witness

end JubileeV5.M10
