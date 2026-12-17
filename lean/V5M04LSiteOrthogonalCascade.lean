import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# V5-M04 — Arbitrary L-Site Orthogonal Robe Cascade Depth Separation & Exact Pull-Off

Stage-2 miner V5-M04 (Claude), Pillar 1. Self-contained: it imports no Jubilee or Stage-1 module and
restates none of their theorems. It generalizes the 2-site witness of V5-C01
(`witness_two_site_separation`) to every depth `L = n + 2 ≥ 2`.

## Model (width 2 at every site)
* site states `V = Fin 2 → ℝ`; robes are Householder reflections `H u x = x - (2⟨u,x⟩/⟨u,u⟩) u`;
* frozen layer 0 (after site 0): mirror layer `M y = (ReLU y₀, ReLU (-y₀))`;
* frozen deep layers `1 … L-2`: `D h = ReLU(h₀ + h₁) · (1, -1)` (one ReLU neuron that writes into
  the kernel of the next reader);
* frozen readout (after site `L-1`): `R h = h₀ + h₁`;
* an `L`-site cascade with adapters `A : ℕ → V → V` is
  `R ∘ A (L-1) ∘ D ∘ A (L-2) ∘ ⋯ ∘ D ∘ A 1 ∘ M ∘ A 0` (`cascade n A`, `n = L - 2` deep layers);
  omitting site `j` means `A j = id`.

## Results
* **Every omission fails** (`omit_any_site`, `every_word_cascade_omitting_a_site_fails`): on the
  contrast class `{(t e₁, -t e₁) : t ≠ 0}` the output gap is exactly `0` whenever ANY single site is
  omitted. The barrier at site 0 is aliasing (holds for arbitrary adapters elsewhere); at site 1 it
  is the parity/invariance barrier (holds for every odd site-0 adapter — all Householder words, all
  linear maps — and arbitrary adapters at sites ≥ 2); at every site `j ≥ 2` it is a dead junction:
  the whole cascade is constant on ALL inputs, for arbitrary adapters at every other site.
* **Full cascade separates the whole class** (`full_closed_form`, `full_separates`,
  `separates_contrast_class`): with axes `u₀ = (1,-1)`, `u₁ = e₀`, `u_k = e₁ (k ≥ 2)` the output is
  `-t` (L = 2) or `2^(L-2) · ReLU(-t)` (L ≥ 3), so the pair `(t e₁, -t e₁)` maps to
  `(-t, t)` resp. `(2^(L-2) ReLU(-t), 2^(L-2) ReLU(t))`.
* **Exact pull-off and Gram preservation** (`H_invol`, `H_gram`, `word_pull_off`, `word_gram`,
  `pull_off_reverse_order`, `pull_off_exact`, `robes_gram`): pulling robes off in reverse order
  restores, at every stage, exactly the colder cascade; pulling everything restores the frozen
  trunk (`Hot == Cold`, zero backbone edits); every robe preserves the local Gram form exactly.
* **Sharpness / matching bounds.**
  `universal_barrier_forces_constant_junction`: an omission barrier that defeats ALL upstream
  adapters forces the robe-free junction to be constant — so the dead-junction mechanism used for
  sites ≥ 2 is the only one available for that strongest form of necessity.
  `escape_requires_nonodd`, `escape_closed_form`, `escape_separates`, `esc_leaves_odd_class`:
  the site-1 barrier is exact for the odd class and a concrete non-odd, non-isometric site-0
  adapter breaks it at every depth.
* **Realizability** (`realizable_every_depth`, `witness_L3`): every hypothesis is instantiated on a
  non-degenerate instance at every depth, with explicit numerical values at `L = 3`.

Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); see the audit at the end.
-/

set_option autoImplicit false

namespace V5M04

noncomputable section

/-! ## 1. Vectors, robes, frozen layers -/

/-- Site state space (width 2 at every site). -/
abbrev V := Fin 2 → ℝ

/-- Euclidean form on `V`. -/
def dot (u v : V) : ℝ := u 0 * v 0 + u 1 * v 1

/-- Householder robe `H u x = x - (2⟨u,x⟩/⟨u,u⟩) u`. -/
def H (u x : V) : V := fun k => x k - (2 * dot u x / dot u u) * u k

/-- ReLU. -/
def relu (z : ℝ) : ℝ := max 0 z

/-- Constructor for `V`. -/
def mk (p q : ℝ) : V := fun k => if k = 0 then p else q

/-- Sum functional (the reader of every deep layer and of the readout). -/
def sumF (h : V) : ℝ := h 0 + h 1

/-- Frozen layer 0: mirror pair of ReLUs reading coordinate 0. -/
def M (y : V) : V := mk (relu (y 0)) (relu (-(y 0)))

/-- Frozen deep layer: one ReLU neuron reading `h₀ + h₁`, writing along `(1, -1)`. -/
def D (h : V) : V := mk (relu (sumF h)) (-(relu (sumF h)))

/-- Frozen readout. -/
def R (h : V) : ℝ := sumF h

/-- Coordinate swap (the symmetry that layer 0 attaches to the input parity). -/
def flip2 (h : V) : V := mk (h 1) (h 0)

/-- Odd maps. Every Householder word and every linear map is odd. -/
def OddMap (f : V → V) : Prop := ∀ y, f (-y) = -(f y)

/-- Suffix of a cascade starting at site `k` with `m` deep layers still to come. -/
def tail : ℕ → ℕ → (ℕ → V → V) → V → ℝ
  | 0, k, A, h => R (A k h)
  | m + 1, k, A, h => tail m (k + 1) A (D (A k h))

/-- `L`-site cascade, `L = n + 2`: sites `0, …, n + 1`, one adapter per site. -/
def cascade (n : ℕ) (A : ℕ → V → V) (x : V) : ℝ := tail n 1 A (M (A 0 x))

/-- Frozen trunk: every site omitted. -/
def trunk (n : ℕ) (x : V) : ℝ := cascade n (fun _ => id) x

/-- Reflection words (several robes stacked at one site, applied left to right). -/
def word : List V → V → V
  | [], x => x
  | u :: ws, x => word ws (H u x)

/-- Contrast generator `t e₁`. -/
def xin (t : ℝ) : V := mk 0 t

/-- Robe axes. -/
def u0 : V := mk 1 (-1)
def e0 : V := mk 1 0
def e1 : V := mk 0 1

/-- The designated full `L`-site Householder cascade (any depth). -/
def robes : ℕ → V → V := fun k => if k = 0 then H u0 else if k = 1 then H e0 else H e1

/-- Non-odd, non-isometric site-0 adapter used for the sharpness countermodel. -/
def esc (y : V) : V := mk (relu (y 1)) (y 1)

/-- Escape cascade: `esc` at site 0, site 1 omitted, designated robes at sites `≥ 2`. -/
def escA : ℕ → V → V := fun k => if k = 0 then esc else if k = 1 then id else robes k

/-- Contrast class: parity pairs on the layer-0 kernel hyperplane `{x₀ = 0}`. -/
def Contrast (x x' : V) : Prop := x 0 = 0 ∧ x ≠ 0 ∧ x' = -x

/-! ## 2. Elementary computations -/

@[simp] lemma mk_zero (p q : ℝ) : mk p q 0 = p := by simp [mk]
@[simp] lemma mk_one (p q : ℝ) : mk p q 1 = q := by simp [mk]

private lemma relu_pos {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_right ht
private lemma relu_neg {t : ℝ} (ht : t ≤ 0) : relu t = 0 := max_eq_left ht
private lemma relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_left 0 t
private lemma relu_zero : relu 0 = 0 := max_self 0

private lemma relu_sub (z : ℝ) : relu z - relu (-z) = z := by
  rcases le_total 0 z with h | h
  · rw [relu_pos h, relu_neg (by linarith)]; ring
  · rw [relu_neg h, relu_pos (by linarith)]; ring

private lemma mk_eta (h : V) : mk (h 0) (h 1) = h := by
  funext k; fin_cases k <;> simp [mk]

private lemma mk_zero_neg_zero : mk 0 (-0) = (0 : V) := by
  funext k; fin_cases k <;> simp [mk]

private lemma neg_xin (t : ℝ) : -(xin t) = xin (-t) := by
  funext k; fin_cases k <;> simp [xin, mk]

private lemma H_u0_xin (t : ℝ) : H u0 (xin t) = mk t 0 := by
  funext k; fin_cases k <;> simp [H, dot, u0, xin, mk] <;> ring

private lemma H_e0_mk (p q : ℝ) : H e0 (mk p q) = mk (-p) q := by
  funext k; fin_cases k <;> simp [H, dot, e0, mk]
  ring

private lemma H_e1_mk (p q : ℝ) : H e1 (mk p q) = mk p (-q) := by
  funext k; fin_cases k <;> simp [H, dot, e1, mk]
  ring

private lemma M_mk (p q : ℝ) : M (mk p q) = mk (relu p) (relu (-p)) := by
  simp only [M, mk_zero]

private lemma D_mk (p q : ℝ) : D (mk p q) = mk (relu (p + q)) (-(relu (p + q))) := by
  simp only [D, sumF, mk_zero, mk_one]

private lemma R_mk (p q : ℝ) : R (mk p q) = p + q := by
  simp only [R, sumF, mk_zero, mk_one]

private lemma sumF_D (h : V) : sumF (D h) = 0 := by
  simp only [sumF, D, mk_zero, mk_one]; ring

private lemma sumF_flip (h : V) : sumF (flip2 h) = sumF h := by
  simp only [sumF, flip2, mk_zero, mk_one]; ring

private lemma D_flip (h : V) : D (flip2 h) = D h := by
  simp only [D, sumF_flip]

private lemma R_flip (h : V) : R (flip2 h) = R h := by
  simp only [R, sumF_flip]

private lemma M_neg (y : V) : M (-y) = flip2 (M y) := by
  simp only [M, flip2, mk_zero, mk_one, Pi.neg_apply, neg_neg]

private lemma robes_zero : robes 0 = H u0 := by simp [robes]
private lemma robes_one : robes 1 = H e0 := by simp [robes]
private lemma robes_ge2 : ∀ k, 2 ≤ k → robes k = H e1 := by
  intro k hk
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  simp [robes, h0, h1]

private lemma escA_zero : escA 0 = esc := by simp [escA]
private lemma escA_one : escA 1 = id := by simp [escA]
private lemma escA_ge2 : ∀ k, 2 ≤ k → escA k = H e1 := by
  intro k hk
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  simp only [escA, h0, h1, ↓reduceIte]
  exact robes_ge2 k hk

/-! ## 3. Robes: involution, local Gram preservation, odd class -/

/-- A Householder robe negates its own axis coordinate. -/
theorem dot_H (u x : V) (hu : dot u u ≠ 0) : dot u (H u x) = -dot u x := by
  have hc : (2 * dot u x / dot u u) * dot u u = 2 * dot u x := by field_simp
  have e : dot u (H u x) = dot u x - (2 * dot u x / dot u u) * dot u u := by
    simp only [dot, H]; ring
  rw [e, hc]; ring

/-- Every robe with nonzero axis is an involution (single-robe pull-off). -/
theorem H_invol (u x : V) (hu : dot u u ≠ 0) : H u (H u x) = x := by
  have h := dot_H u x hu
  funext k
  show H u x k - (2 * dot u (H u x) / dot u u) * u k = x k
  rw [h]; simp only [H]; ring

/-- Every robe with nonzero axis preserves the Gram form exactly. -/
theorem H_gram (u x y : V) (hu : dot u u ≠ 0) : dot (H u x) (H u y) = dot x y := by
  have hc : (2 * dot u y / dot u u) * dot u u = 2 * dot u y := by field_simp
  have e : dot (H u x) (H u y) = dot x y - (2 * dot u x / dot u u) * dot u y
      - (2 * dot u y / dot u u) * dot u x
      + (2 * dot u x / dot u u) * ((2 * dot u y / dot u u) * dot u u) := by
    simp only [dot, H]; ring
  rw [e, hc]; ring

/-- Every Householder robe is odd (any axis, including the degenerate one). -/
private lemma H_odd (u : V) : OddMap (H u) := by
  intro x
  funext k
  simp only [H, dot, Pi.neg_apply]
  ring

lemma word_append (l₁ l₂ : List V) (x : V) : word (l₁ ++ l₂) x = word l₂ (word l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons u ws ih => simp only [List.cons_append, word, ih]

/-- The odd class contains every Householder word and every linear map on `V`. -/
theorem odd_class_contains : (∀ ws : List V, OddMap (word ws)) ∧ (∀ L : V →ₗ[ℝ] V, OddMap L) := by
  refine ⟨?_, fun L y => map_neg L y⟩
  intro ws
  induction ws with
  | nil => intro y; rfl
  | cons u ws ih => intro y; simp only [word]; rw [H_odd u y, ih]

/-- **Exact reverse-order pull-off of a reflection word.** -/
theorem word_pull_off (ws : List V) (hws : ∀ u ∈ ws, dot u u ≠ 0) (x : V) :
    word ws.reverse (word ws x) = x := by
  induction ws generalizing x with
  | nil => rfl
  | cons u ws ih =>
    have hu : dot u u ≠ 0 := hws u (List.mem_cons_self ..)
    have hrest : ∀ v ∈ ws, dot v v ≠ 0 := fun v hv => hws v (List.mem_cons_of_mem u hv)
    simp only [List.reverse_cons, word_append, word]
    rw [ih hrest]
    exact H_invol u x hu

/-- **Exact Gram preservation by a reflection word.** -/
theorem word_gram (ws : List V) (hws : ∀ u ∈ ws, dot u u ≠ 0) (x y : V) :
    dot (word ws x) (word ws y) = dot x y := by
  induction ws generalizing x y with
  | nil => rfl
  | cons u ws ih =>
    have hu : dot u u ≠ 0 := hws u (List.mem_cons_self ..)
    have hrest : ∀ v ∈ ws, dot v v ≠ 0 := fun v hv => hws v (List.mem_cons_of_mem u hv)
    simp only [word]
    rw [ih hrest, H_gram u x y hu]

/-! ## 4. The three barriers -/

/-- Dead junction: two frozen deep layers (or a deep layer and the readout) with no robe between
them are constant. -/
theorem deep_junctions_constant : (∀ h : V, D (D h) = 0) ∧ (∀ h : V, R (D h) = 0) := by
  refine ⟨fun h => ?_, fun h => sumF_D h⟩
  show mk (relu (sumF (D h))) (-(relu (sumF (D h)))) = 0
  rw [sumF_D, relu_zero, mk_zero_neg_zero]

private lemma tail_dead (m k : ℕ) (A : ℕ → V → V) (hA : A k = id) (p q : V) :
    tail m k A (D p) = tail m k A (D q) := by
  cases m with
  | zero => simp only [tail, hA, id_eq, deep_junctions_constant.2]
  | succ m => simp only [tail, hA, id_eq, deep_junctions_constant.1]

private lemma tail_omit (m : ℕ) : ∀ (k j : ℕ) (A : ℕ → V → V), k < j → j ≤ k + m → A j = id →
    ∀ p q : V, tail m k A p = tail m k A q := by
  induction m with
  | zero => intro k j A h1 h2; exact absurd h1 (by omega)
  | succ m ih =>
    intro k j A h1 h2 hA p q
    simp only [tail]
    rcases Nat.lt_or_ge (k + 1) j with h | h
    · exact ih (k + 1) j A h (by omega) hA _ _
    · have hj : j = k + 1 := by omega
      subst hj
      exact tail_dead m (k + 1) A hA _ _

/-- **Barrier at sites `j ≥ 2` (dead junction).** Omitting any site `j ≥ 2` makes the whole
cascade constant on all inputs, for arbitrary adapters (not only robes) at every other site. -/
theorem omit_deep (n : ℕ) (A : ℕ → V → V) (j : ℕ) (hj2 : 2 ≤ j) (hjn : j ≤ n + 1)
    (hA : A j = id) (x x' : V) : cascade n A x = cascade n A x' :=
  tail_omit n 1 j A (by omega) (by omega) hA _ _

/-- **Barrier at site 0 (aliasing).** Omitting site 0 aliases every pair on the hyperplane
`{x₀ = 0}`, for arbitrary adapters at every other site. -/
theorem omit_site0 (n : ℕ) (A : ℕ → V → V) (h0 : A 0 = id) (x x' : V) (hx : x 0 = 0)
    (hx' : x' 0 = 0) : cascade n A x = cascade n A x' := by
  have hM : M x = M x' := by simp only [M, hx, hx']
  simp only [cascade, h0, id_eq, hM]

private lemma tail_flip (m k : ℕ) (A : ℕ → V → V) (hA : A k = id) (h : V) :
    tail m k A (flip2 h) = tail m k A h := by
  cases m with
  | zero => simp only [tail, hA, id_eq, R_flip]
  | succ m => simp only [tail, hA, id_eq, D_flip]

/-- **Barrier at site 1 (parity / invariance).** If site 1 is omitted and the site-0 adapter is
odd, the cascade is even — for EVERY input and arbitrary adapters at sites `≥ 2`. -/
theorem omit_site1 (n : ℕ) (A : ℕ → V → V) (h1 : A 1 = id) (h0 : OddMap (A 0)) (x : V) :
    cascade n A x = cascade n A (-x) := by
  simp only [cascade]
  rw [h0 x, M_neg, tail_flip n 1 A h1]

/-- **Every omission fails (odd site-0 class).** For every depth `L = n + 2`, every omitted site
`j ≤ L - 1`, every odd site-0 adapter and arbitrary adapters at all other sites, the contrast pair
`(t e₁, -t e₁)` is not separated (gap exactly `0`). -/
theorem omit_any_site (n : ℕ) (A : ℕ → V → V) (j : ℕ) (hj : j ≤ n + 1) (hAj : A j = id)
    (hodd : OddMap (A 0)) (t : ℝ) : cascade n A (xin t) = cascade n A (-(xin t)) := by
  rcases Nat.lt_or_ge j 2 with h | h
  · interval_cases j
    · exact omit_site0 n A hAj _ _ (by simp [xin]) (by simp [xin])
    · exact omit_site1 n A hAj hodd _
  · exact omit_deep n A j h hj hAj _ _

/-- **Every Householder cascade omitting any single site fails.** Arbitrary reflection words
(any axes, any lengths) at every site; the omitted site carries the empty word. -/
theorem every_word_cascade_omitting_a_site_fails (n : ℕ) (W : ℕ → List V) (j : ℕ)
    (hj : j ≤ n + 1) (hW : W j = []) (t : ℝ) :
    cascade n (fun k => word (W k)) (xin t) = cascade n (fun k => word (W k)) (-(xin t)) := by
  refine omit_any_site n _ j hj ?_ (odd_class_contains.1 (W 0)) t
  funext y
  show word (W j) y = y
  rw [hW]; rfl

/-! ## 5. The full L-site cascade separates the whole contrast class -/

private lemma tail_D (A : ℕ → V → V) (hA : ∀ k, 2 ≤ k → A k = H e1) :
    ∀ (m k : ℕ), 2 ≤ k → ∀ h : V, tail m k A (D h) = 2 ^ (m + 1) * relu (sumF h) := by
  intro m
  induction m with
  | zero =>
    intro k hk h
    simp only [tail, hA k hk]
    show R (H e1 (mk (relu (sumF h)) (-(relu (sumF h))))) = _
    rw [H_e1_mk, R_mk]; ring
  | succ m ih =>
    intro k hk h
    simp only [tail, hA k hk]
    show tail m (k + 1) A (D (H e1 (mk (relu (sumF h)) (-(relu (sumF h)))))) = _
    rw [H_e1_mk, ih (k + 1) (by omega)]
    have hs : sumF (mk (relu (sumF h)) (- -relu (sumF h))) = 2 * relu (sumF h) := by
      simp only [sumF, mk_zero, mk_one, neg_neg]; ring
    rw [hs, relu_pos (by linarith [relu_nonneg (sumF h)])]
    ring

/-- **Closed form, L = 2.** -/
theorem full_L2 (t : ℝ) : cascade 0 robes (xin t) = -t := by
  have hr := relu_sub t
  simp only [cascade, tail, robes_zero, robes_one, H_u0_xin, M_mk, H_e0_mk, R_mk]
  linarith

/-- **Closed form, L ≥ 3.** `cascade (L-2) robes (t e₁) = 2^(L-2) · ReLU(-t)`. -/
theorem full_deep_closed (m : ℕ) (t : ℝ) :
    cascade (m + 1) robes (xin t) = 2 ^ (m + 1) * relu (-t) := by
  have key : sumF (H e0 (M (H u0 (xin t)))) = -t := by
    rw [H_u0_xin, M_mk, H_e0_mk]
    simp only [sumF, mk_zero, mk_one]
    linarith [relu_sub t]
  simp only [cascade, tail, robes_zero, robes_one]
  rw [tail_D robes robes_ge2 m _ (by norm_num), key]

/-- **Closed form at every depth `L = n + 2`.** -/
theorem full_closed_form (n : ℕ) (t : ℝ) :
    cascade n robes (xin t) = if n = 0 then -t else 2 ^ n * relu (-t) := by
  cases n with
  | zero => simp only [↓reduceIte]; exact full_L2 t
  | succ m => simp only [Nat.add_one_ne_zero, ↓reduceIte]; exact full_deep_closed m t

private lemma sep_pos (n : ℕ) (s : ℝ) (hs : 0 < s) :
    cascade n robes (xin s) ≠ cascade n robes (xin (-s)) := by
  cases n with
  | zero =>
    rw [full_L2, full_L2]
    intro e; linarith
  | succ m =>
    rw [full_deep_closed, full_deep_closed, neg_neg, relu_neg (by linarith : -s ≤ 0),
      relu_pos hs.le]
    have : 0 < 2 ^ (m + 1) * s := by positivity
    intro e; linarith

/-- **Depth separation at every L.** The full L-site Householder cascade separates every pair
`(t e₁, -t e₁)`, `t ≠ 0`. -/
theorem full_separates (n : ℕ) (t : ℝ) (ht : t ≠ 0) :
    cascade n robes (xin t) ≠ cascade n robes (-(xin t)) := by
  rw [neg_xin]
  rcases lt_or_gt_of_ne ht with h | h
  · have hsep := sep_pos n (-t) (by linarith)
    rw [neg_neg] at hsep
    exact fun e => hsep e.symm
  · exact sep_pos n t h

/-- The full cascade separates every pair of the contrast class. -/
theorem separates_contrast_class (n : ℕ) (x x' : V) (hc : Contrast x x') :
    cascade n robes x ≠ cascade n robes x' := by
  obtain ⟨h0, hne, rfl⟩ := hc
  have hx : x = xin (x 1) := by
    rw [← mk_eta x, h0]; rfl
  have ht : x 1 ≠ 0 := by
    intro h1
    apply hne
    rw [hx, h1]
    funext k; fin_cases k <;> simp [xin, mk]
  rw [hx]
  exact full_separates n (x 1) ht

/-! ## 6. Exact pull-off (Hot == Cold) and local Gram preservation -/

/-- **Reverse-order pull-off, every stage.** Pulling off the robe words of every site `k ≥ j`
(by applying the reversed word) gives exactly the colder cascade that only has robes at `k < j`. -/
theorem pull_off_reverse_order (n j : ℕ) (W : ℕ → List V) (hW : ∀ k, ∀ u ∈ W k, dot u u ≠ 0)
    (x : V) :
    cascade n (fun k => if j ≤ k then word (W k).reverse ∘ word (W k) else word (W k)) x =
      cascade n (fun k => if j ≤ k then id else word (W k)) x := by
  have hfun : (fun k => if j ≤ k then word (W k).reverse ∘ word (W k) else word (W k)) =
      (fun k => if j ≤ k then (id : V → V) else word (W k)) := by
    funext k y
    by_cases hk : j ≤ k
    · simp only [hk, ↓reduceIte]
      exact word_pull_off (W k) (hW k) y
    · simp only [hk, ↓reduceIte]
  rw [hfun]

/-- **Hot == Cold.** Pulling every robe off restores the frozen trunk exactly. -/
theorem pull_off_exact (n : ℕ) (W : ℕ → List V) (hW : ∀ k, ∀ u ∈ W k, dot u u ≠ 0) (x : V) :
    cascade n (fun k => word (W k).reverse ∘ word (W k)) x = trunk n x := by
  have hfun : (fun k => word (W k).reverse ∘ word (W k)) = (fun _ => (id : V → V)) := by
    funext k y
    exact word_pull_off (W k) (hW k) y
  rw [hfun]; rfl

/-- **Pulling off any single site revokes the separation.** -/
theorem pull_off_one_site_revokes (n : ℕ) (W : ℕ → List V) (hW : ∀ k, ∀ u ∈ W k, dot u u ≠ 0)
    (j : ℕ) (hj : j ≤ n + 1) (t : ℝ) :
    cascade n (fun k => if k = j then word (W k).reverse ∘ word (W k) else word (W k)) (xin t) =
      cascade n (fun k => if k = j then word (W k).reverse ∘ word (W k) else word (W k))
        (-(xin t)) := by
  apply omit_any_site n _ j hj
  · funext y
    simp only [eq_self, ↓reduceIte, Function.comp_apply, id_eq]
    exact word_pull_off (W j) (hW j) y
  · by_cases h : (0 : ℕ) = j
    · subst h
      intro y
      simp only [eq_self, ↓reduceIte, Function.comp_apply]
      rw [word_pull_off (W 0) (hW 0), word_pull_off (W 0) (hW 0)]
    · intro y
      simp only [h, ↓reduceIte]
      exact odd_class_contains.1 (W 0) y

private lemma axes_nonzero : dot u0 u0 = 2 ∧ dot e0 e0 = 1 ∧ dot e1 e1 = 1 := by
  refine ⟨by norm_num [dot, u0], by norm_num [dot, e0], by norm_num [dot, e1]⟩

/-- Every designated robe is a genuine reflection: an involution preserving the local Gram form. -/
theorem robes_gram : (∀ k (h h' : V), dot (robes k h) (robes k h') = dot h h') ∧
    (∀ k (h : V), robes k (robes k h) = h) := by
  obtain ⟨a, b, c⟩ := axes_nonzero
  have ha : dot u0 u0 ≠ 0 := by rw [a]; norm_num
  have hb : dot e0 e0 ≠ 0 := by rw [b]; norm_num
  have hc : dot e1 e1 ≠ 0 := by rw [c]; norm_num
  constructor
  · intro k h h'
    by_cases k0 : k = 0
    · subst k0; rw [robes_zero]; exact H_gram _ _ _ ha
    · by_cases k1 : k = 1
      · subst k1; rw [robes_one]; exact H_gram _ _ _ hb
      · rw [robes_ge2 k (by omega)]; exact H_gram _ _ _ hc
  · intro k h
    by_cases k0 : k = 0
    · subst k0; rw [robes_zero]; exact H_invol _ _ ha
    · by_cases k1 : k = 1
      · subst k1; rw [robes_one]; exact H_invol _ _ hb
      · rw [robes_ge2 k (by omega)]; exact H_invol _ _ hc

/-! ## 7. Sharpness and matching bounds -/

/-- **Matching bound for the dead-junction barrier.** If omitting a site defeats EVERY adapter at
the preceding site on some distinguishable pair, then the robe-free junction is constant. Hence
"every cascade omitting site `j` fails, whatever the other adapters" forces a constant junction —
the mechanism used at sites `j ≥ 2`. -/
theorem universal_barrier_forces_constant_junction {S T Z : Type*} (N1 : S → T) (N2 : T → Z)
    (p q : S) (hpq : p ≠ q) (hall : ∀ A : S → S, N2 (N1 (A p)) = N2 (N1 (A q))) :
    ∀ s s' : S, N2 (N1 s) = N2 (N1 s') := by
  classical
  intro s s'
  have h := hall (fun z => if z = p then s else s')
  simpa [hpq.symm] using h

/-- Consequence: for `L ≥ 3` the robe-free trunk is constant (the price of universal deep-site
necessity), whereas at `L = 2` it is the non-constant mirror trunk `|x₀|`. -/
theorem trunk_profile (m : ℕ) (x x' : V) :
    trunk (m + 1) x = trunk (m + 1) x' ∧ trunk 0 x = relu (x 0) + relu (-(x 0)) := by
  refine ⟨omit_deep (m + 1) (fun _ => id) (m + 2) (by omega) (by omega) rfl x x', ?_⟩
  simp only [trunk, cascade, tail, id_eq, M, R_mk]

/-- The parity barrier is exactly an odd-class barrier: a site-0 adapter that separates with
site 1 omitted cannot be odd (so it is no Householder word, no orthogonal or linear map). -/
theorem escape_requires_nonodd (n : ℕ) (A : ℕ → V → V) (h1 : A 1 = id) (x : V)
    (hsep : cascade n A x ≠ cascade n A (-x)) : ¬ OddMap (A 0) :=
  fun hodd => hsep (omit_site1 n A h1 hodd x)

/-- The escape adapter leaves the odd class and is not an isometry. -/
theorem esc_leaves_odd_class :
    ¬ OddMap esc ∧ dot (esc (xin 1)) (esc (xin 1)) ≠ dot (xin 1) (xin 1) := by
  constructor
  · intro h
    have h0 := congrFun (h (xin 1)) 0
    simp [esc, xin, mk, relu] at h0
  · simp [esc, xin, mk, dot, relu]

/-- **Escape closed form at every depth.** With the non-odd adapter `esc` at site 0 and site 1
omitted, `cascade n escA (t e₁) = 2^n · ReLU(t)`. -/
theorem escape_closed_form (n : ℕ) (t : ℝ) : cascade n escA (xin t) = 2 ^ n * relu t := by
  have hrr : relu (relu t) = relu t := relu_pos (relu_nonneg t)
  have hrn : relu (-(relu t)) = 0 := relu_neg (by linarith [relu_nonneg t])
  have key : sumF (M (esc (xin t))) = relu t := by
    simp only [esc, xin, mk_one, M_mk, sumF, mk_zero, hrr, hrn]; ring
  cases n with
  | zero =>
    simp only [cascade, tail, escA_zero, escA_one, id_eq, R]
    rw [key]; ring
  | succ m =>
    simp only [cascade, tail, escA_zero, escA_one, id_eq]
    rw [tail_D escA escA_ge2 m _ (by norm_num), key, hrr]

/-- **Sharpness of the parity barrier.** The non-odd adapter separates the whole contrast class
at every depth even though site 1 is omitted. -/
theorem escape_separates (n : ℕ) (t : ℝ) (ht : t ≠ 0) :
    cascade n escA (xin t) ≠ cascade n escA (-(xin t)) := by
  rw [neg_xin, escape_closed_form, escape_closed_form]
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rcases lt_or_gt_of_ne ht with h | h
  · rw [relu_neg h.le, relu_pos (by linarith : (0 : ℝ) ≤ -t)]
    intro e
    have : (2 : ℝ) ^ n * (-t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  · rw [relu_pos h.le, relu_neg (by linarith : -t ≤ 0)]
    intro e
    have : (2 : ℝ) ^ n * t = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith

/-- H2 width budget: every deep-layer output lies on the ray `ℝ≥0 · (1, -1)`; robes add no
neurons and cannot raise this rank-1 ceiling. -/
theorem deep_layer_ray (h : V) : ∃ c : ℝ, 0 ≤ c ∧ D h = mk c (-c) :=
  ⟨relu (sumF h), relu_nonneg _, rfl⟩

/-! ## 8. Realizability (anti-vacuity) -/

/-- **Joint realizability at every depth `L = n + 2`.** One explicit frozen trunk and one explicit
Householder cascade (nonzero axes) satisfy all claims simultaneously: full separation of the whole
contrast class, failure of every single-site omission (gap exactly 0), exact local Gram
preservation, exact single-robe pull-off, and Hot == Cold after full pull-off. -/
theorem realizable_every_depth (n : ℕ) :
    (∀ t : ℝ, t ≠ 0 → cascade n robes (xin t) ≠ cascade n robes (-(xin t))) ∧
    (∀ j, j ≤ n + 1 → ∀ t : ℝ,
      cascade n (fun k => if k = j then id else robes k) (xin t) =
        cascade n (fun k => if k = j then id else robes k) (-(xin t))) ∧
    (∀ k (h h' : V), dot (robes k h) (robes k h') = dot h h') ∧
    (∀ k (h : V), robes k (robes k h) = h) ∧
    (∀ x : V, cascade n (fun k => robes k ∘ robes k) x = trunk n x) := by
  refine ⟨full_separates n, ?_, robes_gram.1, robes_gram.2, ?_⟩
  · intro j hj t
    apply omit_any_site n _ j hj (by simp only [eq_self, ↓reduceIte])
    by_cases h : (0 : ℕ) = j
    · subst h; simp only [eq_self, ↓reduceIte]; intro y; rfl
    · simp only [h, ↓reduceIte, robes_zero]; exact (odd_class_contains.1 [u0])
  · intro x
    have hfun : (fun k => robes k ∘ robes k) = (fun _ => (id : V → V)) := by
      funext k y; exact robes_gram.2 k y
    rw [hfun]; rfl

/-- **Concrete witness, L = 3.** Full cascade: `t e₁ ↦ 0`, `-t e₁ ↦ 2` at `t = 1`; each of the
three single-site omissions gives gap `0`; the robe axes are nonzero; the robe-free trunk is
constant; the non-odd escape separates with site 1 omitted (`1 ↦ 2`, `-1 ↦ 0`). -/
theorem witness_L3 :
    cascade 1 robes (xin 1) = 0 ∧ cascade 1 robes (-(xin 1)) = 2 ∧
    cascade 1 (fun k => if k = 0 then id else robes k) (xin 1) =
      cascade 1 (fun k => if k = 0 then id else robes k) (-(xin 1)) ∧
    cascade 1 (fun k => if k = 1 then id else robes k) (xin 1) =
      cascade 1 (fun k => if k = 1 then id else robes k) (-(xin 1)) ∧
    cascade 1 (fun k => if k = 2 then id else robes k) (xin 1) =
      cascade 1 (fun k => if k = 2 then id else robes k) (-(xin 1)) ∧
    dot u0 u0 = 2 ∧ dot e0 e0 = 1 ∧ dot e1 e1 = 1 ∧
    cascade 1 escA (xin 1) = 2 ∧ cascade 1 escA (-(xin 1)) = 0 := by
  obtain ⟨_, homit, _, _, _⟩ := realizable_every_depth 1
  have r1 : relu (-1 : ℝ) = 0 := relu_neg (by norm_num)
  have r2 : relu (1 : ℝ) = 1 := relu_pos (by norm_num)
  refine ⟨?_, ?_, homit 0 (by norm_num) 1, homit 1 (by norm_num) 1, homit 2 (by norm_num) 1,
    axes_nonzero.1, axes_nonzero.2.1, axes_nonzero.2.2, ?_, ?_⟩
  · rw [full_deep_closed, r1]; ring
  · rw [neg_xin, full_deep_closed, neg_neg, r2]; ring
  · rw [escape_closed_form, r2]; ring
  · rw [neg_xin, escape_closed_form, r1]; ring

end

end V5M04

/-! ## Axiom audit -/
#print axioms V5M04.omit_any_site
#print axioms V5M04.every_word_cascade_omitting_a_site_fails
#print axioms V5M04.full_closed_form
#print axioms V5M04.full_separates
#print axioms V5M04.separates_contrast_class
#print axioms V5M04.pull_off_reverse_order
#print axioms V5M04.pull_off_exact
#print axioms V5M04.pull_off_one_site_revokes
#print axioms V5M04.robes_gram
#print axioms V5M04.universal_barrier_forces_constant_junction
#print axioms V5M04.escape_separates
#print axioms V5M04.realizable_every_depth
#print axioms V5M04.witness_L3
