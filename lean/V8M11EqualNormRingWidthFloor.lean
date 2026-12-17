import Mathlib

/-!
# V8-M11 — Pillar O2: ring width floor `2·w ≥ m`, exact width-3 lattice 12-ring witness,
and geometry dependence of the minimal width

Backend: Mathlib, Lean 4.36.0. Self-contained (no project imports). Discipline: no proof escape
hatches, no custom declarations of new logical principles; `#print axioms` at the end of the file
lists only `propext`, `Classical.choice`, `Quot.sound`.

Setting (identical to V7-M03, restated here so the module stands alone). Points
`p 0, …, p (2m-1)` of `ℝ²` lie in strictly convex counter-clockwise cyclic position
(`StrictConvexRing`). Labels alternate: even indices are `+`, odd indices are `−`; a scorer `s`
predicts `+` iff `0 < s` (so a score of exactly `0` counts as `−`). A depth-2 column is
`x ↦ Σ_{r < w} head r · relu (unit r x) + bias` with real signed heads.

Main results.

* `ring_width_floor` — **for every strictly convex alternating `2m`-ring (`m ≥ 2`) and every
  depth-2 ReLU column that classifies all `2m` points correctly, `m ≤ 2 · width`.**
  Equal norms are *not* needed. Proof idea (made fully discrete): walk the boundary polygon;
  every hinge line crosses it on at most two edges; between crossings the column is one affine
  map; an affine map cannot alternate in sign on four points in convex order; a charging argument
  gives `#edges ≤ 2 · #(unit, edge) crossings ≤ 4 · width`.
* `equal_norm_ring_width_lower_bound` — the requested equal-norm statement, as a corollary.
* `ring12_width3_exact_separation` — on the V7-M03 lattice 12-ring (`m = 6`, all norms 5) an
  explicit width-3 column has signed margin `≥ 2` on all 12 points, and every separating column
  has width `≥ 3`: the exact minimum is 3 (V7-M03 had width 4).
* `hexagon_width2_vs_width3_separation` — two strictly convex *equal-norm* hexagons (`m = 3`)
  taken from the same radius-5 lattice circle have exact minimal widths `2` and `3`.
* `no_closed_form_in_m` — consequently no function of `m` alone gives the minimal width, even
  restricted to equal-norm rings on one circle.
* `depth1_affine_still_capped` — the V7-M03 depth-1 ceiling (`≤ m + 1` of `2m`) is re-proved
  here and instantiated on the 12-ring (`7/12`, attained) and on both hexagons.
* Countermodel `convexity_needed_for_width_floor` — without strict convexity the width floor
  fails: on a zig-zag ring a width-1 column separates all `2m` points for every `m`.
* `bank_perm_invariant`, `bank_hot_eq_cold` — `k!` order invariance and exact Hot == Cold
  excision for additively pooled hidden units.

Scope boundaries (stated, not overclaimed): the floor `2w ≥ m` is attained with equality at
`m = 6` (lattice 12-ring) and is not attained on the second hexagon; nothing is claimed here about
the exact minimum for other `m`. All statements are for the planar port with the strict
`0 < score` positive rule.
-/

set_option autoImplicit false

noncomputable section

namespace V8M11

open Finset

/-! ## 1. Planar orientation and strictly convex rings -/

/-- Signed doubled area of the triangle `a b c`; positive iff `a b c` is counter-clockwise. -/
def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

theorem orient_cycle (a b c : ℝ × ℝ) : orient a b c = orient b c a := by
  unfold orient; ring

theorem orient_cycle' (a b c : ℝ × ℝ) : orient a b c = orient c a b := by
  unfold orient; ring

theorem orient_self_left (a c : ℝ × ℝ) : orient a a c = 0 := by
  unfold orient; ring

theorem orient_self_right (a b : ℝ × ℝ) : orient a b b = 0 := by
  unfold orient; ring

/-- The point `(1 - s) • a + s • b` of the segment `[a, b]`. -/
def lerp (a b : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  ((1 - s) * a.1 + s * b.1, (1 - s) * a.2 + s * b.2)

theorem lerp_zero (a b : ℝ × ℝ) : lerp a b 0 = a := by
  unfold lerp; ext <;> simp

theorem lerp_one (a b : ℝ × ℝ) : lerp a b 1 = b := by
  unfold lerp; ext <;> simp

theorem orient_lerp_left (a b c d : ℝ × ℝ) (s : ℝ) :
    orient (lerp a b s) c d = (1 - s) * orient a c d + s * orient b c d := by
  unfold orient lerp; ring

theorem orient_lerp_right (a b c d : ℝ × ℝ) (t : ℝ) :
    orient a b (lerp c d t) = (1 - t) * orient a b c + t * orient a b d := by
  unfold orient lerp; ring

/-- `p 0, …, p (n-1)` lie in strictly convex position, in counter-clockwise cyclic order. -/
def StrictConvexRing (p : ℕ → ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ i j k : ℕ, i < j → j < k → k < n → 0 < orient (p i) (p j) (p k)

/-- Cyclic indexing of a ring with `n` vertices. -/
def cyc (p : ℕ → ℝ × ℝ) (n i : ℕ) : ℝ × ℝ := p (i % n)

theorem cyc_add_self (p : ℕ → ℝ × ℝ) (n i : ℕ) : cyc p n (i + n) = cyc p n i := by
  simp [cyc]

theorem mod_two_cases {x n : ℕ} (hx : x < 2 * n) :
    (x < n ∧ x % n = x) ∨ (n ≤ x ∧ x % n = x - n) := by
  rcases lt_or_ge x n with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

/-- **Rotation invariance.** Reading a strictly convex ring from any starting vertex gives a
strictly convex ring. -/
theorem rot_convex {p : ℕ → ℝ × ℝ} {n : ℕ} (hp : StrictConvexRing p n) (a : ℕ) :
    StrictConvexRing (fun d => cyc p n (a + d)) n := by
  intro i j k hij hjk hk
  have hn : 0 < n := by omega
  have hr : a % n < n := Nat.mod_lt _ hn
  have e : ∀ d, cyc p n (a + d) = p ((a % n + d) % n) := fun d => by
    simp only [cyc, Nat.mod_add_mod]
  simp only [e]
  rcases mod_two_cases (show a % n + i < 2 * n by omega) with ⟨hi, ei⟩ | ⟨hi, ei⟩ <;>
  rcases mod_two_cases (show a % n + j < 2 * n by omega) with ⟨hj, ej⟩ | ⟨hj, ej⟩ <;>
  rcases mod_two_cases (show a % n + k < 2 * n by omega) with ⟨hk', ek⟩ | ⟨hk', ek⟩ <;>
  rw [ei, ej, ek] <;>
  first
    | exact hp _ _ _ (by omega) (by omega) (by omega)
    | (rw [orient_cycle']; exact hp _ _ _ (by omega) (by omega) (by omega))
    | (rw [orient_cycle]; exact hp _ _ _ (by omega) (by omega) (by omega))

/-! ## 2. Affine scorers and the four-point obstruction -/

/-- A depth-1 (affine) scorer on the 2-D port. -/
structure Affine2 where
  w1 : ℝ
  w2 : ℝ
  c : ℝ

namespace Affine2

def eval (f : Affine2) (x : ℝ × ℝ) : ℝ := f.w1 * x.1 + f.w2 * x.2 + f.c

theorem eval_lerp (f : Affine2) (a b : ℝ × ℝ) (s : ℝ) :
    f.eval (lerp a b s) = (1 - s) * f.eval a + s * f.eval b := by
  unfold eval lerp; ring

end Affine2

/-- `det [x, y, 1, f] = 0` expanded along the `f` column. -/
theorem four_point_identity (f : Affine2) (a b c d : ℝ × ℝ) :
    orient b c d * f.eval a - orient a c d * f.eval b + orient a b d * f.eval c
      - orient a b c * f.eval d = 0 := by
  unfold orient Affine2.eval; ring

/-- **Four-point obstruction.** No affine map changes sign three times along four points in
strictly convex counter-clockwise order. -/
theorem no_alt_points (f : Affine2) {a b c d : ℝ × ℝ}
    (habc : 0 < orient a b c) (habd : 0 < orient a b d) (hacd : 0 < orient a c d)
    (hbcd : 0 < orient b c d)
    (h1 : ¬ (0 < f.eval a ↔ 0 < f.eval b)) (h2 : ¬ (0 < f.eval b ↔ 0 < f.eval c))
    (h3 : ¬ (0 < f.eval c ↔ 0 < f.eval d)) : False := by
  have e := four_point_identity f a b c d
  by_cases ha : 0 < f.eval a
  · have hb : f.eval b ≤ 0 := by
      by_contra hb; exact h1 ⟨fun _ => not_le.mp hb, fun _ => ha⟩
    have hc : 0 < f.eval c := by
      by_contra hc; exact h2 ⟨fun h => absurd h (not_lt.mpr hb), fun h => absurd h hc⟩
    have hd : f.eval d ≤ 0 := by
      by_contra hd; exact h3 ⟨fun _ => not_le.mp hd, fun _ => hc⟩
    nlinarith [mul_pos hbcd ha, mul_pos habd hc, mul_nonneg hacd.le (neg_nonneg.mpr hb),
      mul_nonneg habc.le (neg_nonneg.mpr hd)]
  · have ha' : f.eval a ≤ 0 := not_lt.mp ha
    have hb : 0 < f.eval b := by
      by_contra hb; exact h1 ⟨fun h => absurd h ha, fun h => absurd h hb⟩
    have hc : f.eval c ≤ 0 := by
      by_contra hc; exact h2 ⟨fun _ => not_le.mp hc, fun _ => hb⟩
    have hd : 0 < f.eval d := by
      by_contra hd; exact h3 ⟨fun h => absurd h (not_lt.mpr hc), fun h => absurd h hd⟩
    nlinarith [mul_pos hacd hb, mul_pos habc hd, mul_nonneg hbcd.le (neg_nonneg.mpr ha'),
      mul_nonneg habd.le (neg_nonneg.mpr hc)]

theorem no_alt_ring {p : ℕ → ℝ × ℝ} {n : ℕ} (hp : StrictConvexRing p n) (f : Affine2)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hln : l < n)
    (h1 : ¬ (0 < f.eval (p i) ↔ 0 < f.eval (p j))) (h2 : ¬ (0 < f.eval (p j) ↔ 0 < f.eval (p k)))
    (h3 : ¬ (0 < f.eval (p k) ↔ 0 < f.eval (p l))) : False :=
  no_alt_points f (hp i j k hij hjk (by omega)) (hp i j l hij (by omega) hln)
    (hp i k l (by omega) hkl hln) (hp j k l hjk hkl hln) h1 h2 h3

/-! ## 3. Counting correct points; the depth-1 ceiling -/

/-- `hit s i = 1` iff the score `s` classifies index `i` correctly. -/
def hit (s : ℝ) (i : ℕ) : ℕ :=
  if i % 2 = 0 then (if 0 < s then 1 else 0) else (if 0 < s then 0 else 1)

/-- Number of correctly classified points among indices `0 … n-1`. -/
def correctCount (score : ℕ → ℝ) (n : ℕ) : ℕ := ∑ i ∈ range n, hit (score i) i

theorem hit_le_one (s : ℝ) (i : ℕ) : hit s i ≤ 1 := by
  unfold hit; split_ifs <;> omega

theorem hit_iff {s : ℝ} {i : ℕ} (h : hit s i = 1) : (0 < s ↔ i % 2 = 0) := by
  unfold hit at h
  by_cases hi : i % 2 = 0 <;> by_cases hs : 0 < s <;> simp_all

theorem full_pair {s t : ℝ} {j : ℕ} (h : hit s (2 * j) + hit t (2 * j + 1) = 2) :
    0 < s ∧ t ≤ 0 := by
  have e1 : (2 * j) % 2 = 0 := by omega
  have e2 : ¬ ((2 * j + 1) % 2 = 0) := by omega
  unfold hit at h
  simp only [e1, e2, ↓reduceIte] at h
  by_cases h1 : 0 < s
  · by_cases h2 : 0 < t
    · simp [h1, h2] at h
    · exact ⟨h1, not_lt.mp h2⟩
  · by_cases h2 : 0 < t <;> simp [h1, h2] at h

theorem sum_range_two_mul (g : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (2 * m), g i = ∑ j ∈ range m, (g (2 * j) + g (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

theorem pair_count (g : ℕ → ℕ) (m : ℕ) (hle : ∀ j, g j ≤ 2)
    (hone : ∀ j₁ j₂, j₁ < j₂ → j₂ < m → g j₁ = 2 → g j₂ = 2 → False) :
    ∑ j ∈ range m, g j ≤ m + 1 := by
  by_cases h : ∃ j₀, j₀ < m ∧ g j₀ = 2
  · obtain ⟨j₀, hj₀, hg⟩ := h
    calc ∑ j ∈ range m, g j ≤ ∑ j ∈ range m, (1 + if j = j₀ then 1 else 0) := by
          apply sum_le_sum
          intro j hj
          rw [mem_range] at hj
          by_cases hjj : j = j₀
          · subst hjj; have := hle j; split_ifs <;> omega
          · have hne : g j ≠ 2 := by
              intro h2
              rcases Nat.lt_or_gt_of_ne hjj with hlt | hgt
              · exact hone j j₀ hlt hj₀ h2 hg
              · exact hone j₀ j hgt hj hg h2
            have := hle j
            simp only [hjj, ↓reduceIte]; omega
      _ = m + 1 := by simp [sum_add_distrib, hj₀]
  · push Not at h
    calc ∑ j ∈ range m, g j ≤ ∑ _j ∈ range m, 1 := by
          apply sum_le_sum
          intro j hj
          have := hle j
          have := h j (mem_range.mp hj)
          omega
      _ = m := by simp
      _ ≤ m + 1 := by omega

/-- **Depth-1 ceiling.** Every affine scorer is correct on at most `m + 1` of the `2m` points of a
strictly convex alternating ring. -/
theorem affine_ceiling (m : ℕ) (p : ℕ → ℝ × ℝ) (hp : StrictConvexRing p (2 * m))
    (f : Affine2) : correctCount (fun i => f.eval (p i)) (2 * m) ≤ m + 1 := by
  unfold correctCount
  rw [sum_range_two_mul (fun i => hit (f.eval (p i)) i)]
  apply pair_count
  · intro j
    have := hit_le_one (f.eval (p (2 * j))) (2 * j)
    have := hit_le_one (f.eval (p (2 * j + 1))) (2 * j + 1)
    omega
  · intro j₁ j₂ h12 h2m g1 g2
    obtain ⟨a1, b1⟩ := full_pair g1
    obtain ⟨a2, b2⟩ := full_pair g2
    exact no_alt_ring hp f (by omega : 2 * j₁ < 2 * j₁ + 1) (by omega : 2 * j₁ + 1 < 2 * j₂)
      (by omega : 2 * j₂ < 2 * j₂ + 1) (by omega : 2 * j₂ + 1 < 2 * m)
      (fun h => absurd (h.mp a1) (not_lt.mpr b1)) (fun h => absurd (h.mpr a2) (not_lt.mpr b1))
      (fun h => absurd (h.mp a2) (not_lt.mpr b2))

/-! ## 4. Depth-2 columns, activation patterns and frozen affine pieces -/

def relu (z : ℝ) : ℝ := max z 0

theorem relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_right _ _

theorem le_relu (z : ℝ) : z ≤ relu z := le_max_left _ _

theorem relu_of_nonneg {z : ℝ} (h : 0 ≤ z) : relu z = z := max_eq_left h

theorem relu_of_nonpos {z : ℝ} (h : z ≤ 0) : relu z = 0 := max_eq_right h

theorem relu_cases (z : ℝ) : (0 ≤ z ∧ relu z = z) ∨ (z ≤ 0 ∧ relu z = 0) := by
  rcases le_total 0 z with h | h
  · exact Or.inl ⟨h, relu_of_nonneg h⟩
  · exact Or.inr ⟨h, relu_of_nonpos h⟩

/-- A depth-2 column: `width` hidden units (affine pre-activations), ReLU, signed linear head. -/
structure Depth2Column where
  width : ℕ
  unit : ℕ → Affine2
  head : ℕ → ℝ
  bias : ℝ

namespace Depth2Column

def eval (N : Depth2Column) (x : ℝ × ℝ) : ℝ :=
  (∑ r ∈ range N.width, N.head r * relu ((N.unit r).eval x)) + N.bias

end Depth2Column

/-- `N` classifies all `n` points of the alternating ring `p` correctly. -/
def Separates (N : Depth2Column) (p : ℕ → ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ q, q < n → hit (N.eval (p q)) q = 1

/-- The activation pattern read at `y` is (weakly) valid at `x`. -/
def Compat (N : Depth2Column) (y x : ℝ × ℝ) : Prop :=
  ∀ r, r < N.width →
    (0 < (N.unit r).eval y → 0 ≤ (N.unit r).eval x) ∧
    (¬ 0 < (N.unit r).eval y → (N.unit r).eval x ≤ 0)

theorem compat_of_iff (N : Depth2Column) {y x : ℝ × ℝ}
    (h : ∀ r, r < N.width → (0 < (N.unit r).eval y ↔ 0 < (N.unit r).eval x)) :
    Compat N y x :=
  fun r hr => ⟨fun hy => ((h r hr).mp hy).le,
    fun hy => not_lt.mp (fun hx => hy ((h r hr).mpr hx))⟩

theorem compat_self (N : Depth2Column) (y : ℝ × ℝ) : Compat N y y :=
  compat_of_iff N (fun _ _ => Iff.rfl)

theorem compat_transfer (N : Depth2Column) {y y' x : ℝ × ℝ} (hc : Compat N y x)
    (h : ∀ r, r < N.width → (0 < (N.unit r).eval y ↔ 0 < (N.unit r).eval y')) :
    Compat N y' x :=
  fun r hr => ⟨fun hy => (hc r hr).1 ((h r hr).mpr hy),
    fun hy => (hc r hr).2 (fun h' => hy ((h r hr).mp h'))⟩

open Classical in
/-- The affine map that the column equals wherever the activation pattern of `y` is valid. -/
def frozenAt (N : Depth2Column) (y : ℝ × ℝ) : Affine2 :=
  ⟨∑ r ∈ range N.width, (if 0 < (N.unit r).eval y then N.head r * (N.unit r).w1 else 0),
   ∑ r ∈ range N.width, (if 0 < (N.unit r).eval y then N.head r * (N.unit r).w2 else 0),
   (∑ r ∈ range N.width, (if 0 < (N.unit r).eval y then N.head r * (N.unit r).c else 0))
     + N.bias⟩

theorem eval_frozen (N : Depth2Column) {y x : ℝ × ℝ} (h : Compat N y x) :
    N.eval x = (frozenAt N y).eval x := by
  unfold Depth2Column.eval frozenAt Affine2.eval
  simp only [sum_mul]
  rw [show ∀ (u v w b : ℝ), u + v + (w + b) = (u + v + w) + b from fun _ _ _ _ => by ring,
    ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro r hr
  obtain ⟨h1, h2⟩ := h r (mem_range.mp hr)
  by_cases h0 : 0 < (N.unit r).eval y
  · have hx := h1 h0
    unfold Affine2.eval at h0 hx
    simp only [h0, ↓reduceIte]
    rw [relu, max_eq_left hx]
    ring
  · have hx := h2 h0
    unfold Affine2.eval at h0 hx
    simp only [h0, ↓reduceIte]
    rw [relu, max_eq_right hx]
    ring

/-! ## 5. The width floor `2·w ≥ m` on every strictly convex ring -/

/-- No unit switches activity between `P` and `Q`. -/
def Same (N : Depth2Column) (P Q : ℝ × ℝ) : Prop :=
  ∀ r, r < N.width → (0 < (N.unit r).eval P ↔ 0 < (N.unit r).eval Q)

/-- On the segment `[P, Q]` a point carrying the pattern of `P` already has the opposite
predicted label to `P`. -/
def EdgeA (N : Depth2Column) (P Q : ℝ × ℝ) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ Compat N P (lerp P Q s) ∧
    ¬ (0 < N.eval (lerp P Q s) ↔ 0 < N.eval P)

/-- On the segment `[P, Q]` a point carrying the pattern of `Q` still has the opposite predicted
label to `Q`. -/
def EdgeB (N : Depth2Column) (P Q : ℝ × ℝ) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ Compat N Q (lerp P Q s) ∧
    ¬ (0 < N.eval (lerp P Q s) ↔ 0 < N.eval Q)

open Classical in
/-- `0/1` indicator of a proposition. -/
def ind (P : Prop) : ℕ := if P then 1 else 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]

theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  unfold ind; split_ifs <;> omega

theorem crossing (zP zQ : ℝ) (h : ¬ (0 < zP ↔ 0 < zQ)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) * zP + t * zQ = 0 := by
  have hne : zP - zQ ≠ 0 := by
    intro h0
    have e : zP = zQ := by linarith
    exact h (by rw [e])
  refine ⟨zP / (zP - zQ), ?_, ?_, ?_⟩
  · by_cases hp : 0 < zP
    · have hq : zQ ≤ 0 := not_lt.mp (fun hq => h ⟨fun _ => hq, fun _ => hp⟩)
      exact div_nonneg hp.le (by linarith)
    · have hq : 0 < zQ := by
        by_contra hq; exact h ⟨fun h' => absurd h' hp, fun h' => absurd h' hq⟩
      exact div_nonneg_of_nonpos (not_lt.mp hp) (by linarith)
  · by_cases hp : 0 < zP
    · have hq : zQ ≤ 0 := not_lt.mp (fun hq => h ⟨fun _ => hq, fun _ => hp⟩)
      rw [div_le_one (by linarith)]; linarith
    · have hq : 0 < zQ := by
        by_contra hq; exact h ⟨fun h' => absurd h' hp, fun h' => absurd h' hq⟩
      rw [div_le_one_of_neg (by linarith)]; linarith
  · field_simp
    ring

theorem comb_same (a b t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : 0 < a ↔ 0 < b) :
    (0 < a → 0 ≤ (1 - t) * a + t * b) ∧ (¬ 0 < a → (1 - t) * a + t * b ≤ 0) := by
  constructor
  · intro ha
    have hb := h.mp ha
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ha.le, mul_nonneg ht0 hb.le]
  · intro ha
    have ha' : a ≤ 0 := not_lt.mp ha
    have hb' : b ≤ 0 := not_lt.mp (fun hb => ha (h.mpr hb))
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (neg_nonneg.mpr ha'),
      mul_nonneg ht0 (neg_nonneg.mpr hb')]

/-- **One crossing.** If exactly one unit switches along an edge whose end labels differ, the
label change happens on the side of one of the two endpoint patterns. -/
theorem edge_one_switch (N : Depth2Column) {P Q : ℝ × ℝ}
    (hlab : ¬ (0 < N.eval P ↔ 0 < N.eval Q)) (r : ℕ)
    (hsw : ¬ (0 < (N.unit r).eval P ↔ 0 < (N.unit r).eval Q))
    (hoth : ∀ r', r' < N.width → r' ≠ r →
      (0 < (N.unit r').eval P ↔ 0 < (N.unit r').eval Q)) :
    EdgeA N P Q ∨ EdgeB N P Q := by
  obtain ⟨t, ht0, ht1, hz⟩ := crossing _ _ hsw
  have hcP : Compat N P (lerp P Q t) := by
    intro r' hr'
    rw [Affine2.eval_lerp]
    by_cases hrr : r' = r
    · subst hrr; rw [hz]; exact ⟨fun _ => le_refl 0, fun _ => le_refl 0⟩
    · exact comb_same _ _ t ht0 ht1 (hoth r' hr' hrr)
  have hcQ : Compat N Q (lerp P Q t) := by
    intro r' hr'
    rw [Affine2.eval_lerp]
    by_cases hrr : r' = r
    · subst hrr; rw [hz]; exact ⟨fun _ => le_refl 0, fun _ => le_refl 0⟩
    · have hc := comb_same _ _ t ht0 ht1 (hoth r' hr' hrr)
      exact ⟨fun hq => hc.1 ((hoth r' hr' hrr).mpr hq),
        fun hq => hc.2 (fun hp => hq ((hoth r' hr' hrr).mp hp))⟩
  by_cases hx : (0 < N.eval (lerp P Q t) ↔ 0 < N.eval P)
  · exact Or.inr ⟨t, ht0, ht1, hcQ, fun h => hlab (hx.symm.trans h)⟩
  · exact Or.inl ⟨t, ht0, ht1, hcP, hx⟩

/-- **Window lemma.** An affine map cannot change sign three times along
`X ∈ [v a, v (a+1))`, `v (a+1)`, `v (a+2)`, `Y ∈ (v (a+2), v (a+3)]`. -/
theorem window_false {p : ℕ → ℝ × ℝ} {n : ℕ} (hp : StrictConvexRing p n) (hn : 4 ≤ n)
    (a : ℕ) (f : Affine2) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (h1 : ¬ (0 < f.eval (lerp (cyc p n a) (cyc p n (a + 1)) s) ↔
      0 < f.eval (cyc p n (a + 1))))
    (h2 : ¬ (0 < f.eval (cyc p n (a + 1)) ↔ 0 < f.eval (cyc p n (a + 2))))
    (h3 : ¬ (0 < f.eval (cyc p n (a + 2)) ↔
      0 < f.eval (lerp (cyc p n (a + 2)) (cyc p n (a + 3)) t))) : False := by
  have hu := rot_convex hp a
  have o012 : 0 < orient (cyc p n a) (cyc p n (a + 1)) (cyc p n (a + 2)) :=
    hu 0 1 2 (by norm_num) (by norm_num) (by omega)
  have o013 : 0 < orient (cyc p n a) (cyc p n (a + 1)) (cyc p n (a + 3)) :=
    hu 0 1 3 (by norm_num) (by norm_num) (by omega)
  have o023 : 0 < orient (cyc p n a) (cyc p n (a + 2)) (cyc p n (a + 3)) :=
    hu 0 2 3 (by norm_num) (by norm_num) (by omega)
  have o123 : 0 < orient (cyc p n (a + 1)) (cyc p n (a + 2)) (cyc p n (a + 3)) :=
    hu 1 2 3 (by norm_num) (by norm_num) (by omega)
  have hs' : 0 < 1 - s := by linarith
  have hA : 0 < orient (lerp (cyc p n a) (cyc p n (a + 1)) s) (cyc p n (a + 1))
      (cyc p n (a + 2)) := by
    rw [orient_lerp_left, orient_self_left]
    have := mul_pos hs' o012
    linarith
  have hB : 0 < orient (lerp (cyc p n a) (cyc p n (a + 1)) s) (cyc p n (a + 1))
      (lerp (cyc p n (a + 2)) (cyc p n (a + 3)) t) := by
    simp only [orient_lerp_left, orient_lerp_right, orient_self_left]
    have h1' : 0 < (1 - t) * orient (cyc p n a) (cyc p n (a + 1)) (cyc p n (a + 2))
        + t * orient (cyc p n a) (cyc p n (a + 1)) (cyc p n (a + 3)) := by
      have := mul_pos ht0 o013
      have := mul_nonneg (sub_nonneg.mpr ht1) o012.le
      linarith
    have := mul_pos hs' h1'
    linarith
  have hC : 0 < orient (lerp (cyc p n a) (cyc p n (a + 1)) s) (cyc p n (a + 2))
      (lerp (cyc p n (a + 2)) (cyc p n (a + 3)) t) := by
    simp only [orient_lerp_left, orient_lerp_right, orient_self_right]
    have := mul_pos hs' (mul_pos ht0 o023)
    have := mul_nonneg hs0 (mul_pos ht0 o123).le
    linarith
  have hD : 0 < orient (cyc p n (a + 1)) (cyc p n (a + 2))
      (lerp (cyc p n (a + 2)) (cyc p n (a + 3)) t) := by
    rw [orient_lerp_right, orient_self_right]
    have := mul_pos ht0 o123
    linarith
  exact no_alt_points f hA hB hC hD h1 h2 h3

/-- Labels alternate cyclically on an even ring. -/
theorem ring_label {p : ℕ → ℝ × ℝ} {m : ℕ} (N : Depth2Column) (hsep : Separates N p (2 * m))
    (hm : 0 < m) (i : ℕ) : (0 < N.eval (cyc p (2 * m) i) ↔ i % 2 = 0) := by
  have hlt : i % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
  have h := hit_iff (hsep _ hlt)
  rw [Nat.mod_mod_of_dvd i (dvd_mul_right 2 m)] at h
  exact h

theorem ring_alt {p : ℕ → ℝ × ℝ} {m : ℕ} (N : Depth2Column) (hsep : Separates N p (2 * m))
    (hm : 0 < m) (i : ℕ) :
    ¬ (0 < N.eval (cyc p (2 * m) i) ↔ 0 < N.eval (cyc p (2 * m) (i + 1))) := by
  rw [ring_label N hsep hm i, ring_label N hsep hm (i + 1)]
  intro h
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h0
  · have := h.mp h0; omega
  · have h1 : (i + 1) % 2 = 0 := by omega
    have := h.mpr h1; omega

/-- **Core window.** A quiet middle edge cannot sit between a left edge that is quiet or whose
label change lies on the `v (a+1)` side, and a right edge that is quiet or whose label change lies
on the `v (a+2)` side. -/
theorem core_window {p : ℕ → ℝ × ℝ} {n : ℕ} (hp : StrictConvexRing p n) (hn : 4 ≤ n)
    (N : Depth2Column) (halt : ∀ i, ¬ (0 < N.eval (cyc p n i) ↔ 0 < N.eval (cyc p n (i + 1))))
    (a : ℕ) (hmid : Same N (cyc p n (a + 1)) (cyc p n (a + 2)))
    (hL : Same N (cyc p n a) (cyc p n (a + 1)) ∨ EdgeB N (cyc p n a) (cyc p n (a + 1)))
    (hR : Same N (cyc p n (a + 2)) (cyc p n (a + 3)) ∨
      EdgeA N (cyc p n (a + 2)) (cyc p n (a + 3))) : False := by
  obtain ⟨s, hs0, hs1, hcX, hX⟩ : ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧
      Compat N (cyc p n (a + 1)) (lerp (cyc p n a) (cyc p n (a + 1)) s) ∧
      ¬ (0 < N.eval (lerp (cyc p n a) (cyc p n (a + 1)) s) ↔
        0 < N.eval (cyc p n (a + 1))) := by
    rcases hL with hS | ⟨s, hs0, hs1, hc, hx⟩
    · refine ⟨0, le_refl 0, one_pos, ?_, ?_⟩
      · rw [lerp_zero]; exact compat_of_iff N (fun r hr => (hS r hr).symm)
      · rw [lerp_zero]; exact halt a
    · refine ⟨s, hs0, lt_of_le_of_ne hs1 ?_, hc, hx⟩
      rintro rfl
      rw [lerp_one] at hx
      exact hx Iff.rfl
  obtain ⟨t, ht0, ht1, hcY, hY⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      Compat N (cyc p n (a + 2)) (lerp (cyc p n (a + 2)) (cyc p n (a + 3)) t) ∧
      ¬ (0 < N.eval (cyc p n (a + 2)) ↔
        0 < N.eval (lerp (cyc p n (a + 2)) (cyc p n (a + 3)) t)) := by
    rcases hR with hS | ⟨t, ht0, ht1, hc, hy⟩
    · refine ⟨1, one_pos, le_refl 1, ?_, ?_⟩
      · rw [lerp_one]; exact compat_of_iff N hS
      · rw [lerp_one]; exact halt (a + 2)
    · refine ⟨t, lt_of_le_of_ne ht0 ?_, ht1, hc, fun h => hy h.symm⟩
      rintro rfl
      rw [lerp_zero] at hy
      exact hy Iff.rfl
  have eX := eval_frozen N hcX
  have e1 := eval_frozen N (compat_self N (cyc p n (a + 1)))
  have e2 := eval_frozen N (compat_of_iff N hmid)
  have eY := eval_frozen N (compat_transfer N hcY (fun r hr => (hmid r hr).symm))
  have hM : ¬ (0 < N.eval (cyc p n (a + 1)) ↔ 0 < N.eval (cyc p n (a + 2))) := halt (a + 1)
  rw [eX, e1] at hX
  rw [e1, e2] at hM
  rw [e2, eY] at hY
  exact window_false hp hn a _ hs0 hs1 ht0 ht1 hX hM hY

/-- Edge `e` of the ring is quiet: no unit switches between vertices `e` and `e + 1`. -/
def Quiet (N : Depth2Column) (p : ℕ → ℝ × ℝ) (n e : ℕ) : Prop :=
  Same N (cyc p n e) (cyc p n (e + 1))

def EA (N : Depth2Column) (p : ℕ → ℝ × ℝ) (n e : ℕ) : Prop :=
  EdgeA N (cyc p n e) (cyc p n (e + 1))

def EB (N : Depth2Column) (p : ℕ → ℝ × ℝ) (n e : ℕ) : Prop :=
  EdgeB N (cyc p n e) (cyc p n (e + 1))

/-- Number of hidden units whose hinge is crossed by edge `e`. -/
def kSw (N : Depth2Column) (p : ℕ → ℝ × ℝ) (n e : ℕ) : ℕ :=
  ∑ r ∈ range N.width,
    ind (¬ (0 < (N.unit r).eval (cyc p n e) ↔ 0 < (N.unit r).eval (cyc p n (e + 1))))

theorem quiet_periodic (N : Depth2Column) (p : ℕ → ℝ × ℝ) (n e : ℕ) :
    Quiet N p n (e + n) = Quiet N p n e := by
  unfold Quiet
  rw [show e + n + 1 = e + 1 + n by omega, cyc_add_self, cyc_add_self]

theorem ea_periodic (N : Depth2Column) (p : ℕ → ℝ × ℝ) (n e : ℕ) :
    EA N p n (e + n) = EA N p n e := by
  unfold EA
  rw [show e + n + 1 = e + 1 + n by omega, cyc_add_self, cyc_add_self]

theorem eb_periodic (N : Depth2Column) (p : ℕ → ℝ × ℝ) (n e : ℕ) :
    EB N p n (e + n) = EB N p n e := by
  unfold EB
  rw [show e + n + 1 = e + 1 + n by omega, cyc_add_self, cyc_add_self]

/-- **Local charging inequality.** A quiet edge is paid for by a crossing edge next to it. -/
theorem edge_charge {p : ℕ → ℝ × ℝ} {n : ℕ} (hp : StrictConvexRing p n) (hn : 4 ≤ n)
    (N : Depth2Column) (halt : ∀ i, ¬ (0 < N.eval (cyc p n i) ↔ 0 < N.eval (cyc p n (i + 1))))
    (a : ℕ) :
    ind (Quiet N p n (a + 1)) ≤
      ind (¬ Quiet N p n a ∧ ¬ EB N p n a) + ind (¬ Quiet N p n (a + 2) ∧ ¬ EA N p n (a + 2)) := by
  by_cases hq : Quiet N p n (a + 1)
  · by_cases hl : ¬ Quiet N p n a ∧ ¬ EB N p n a
    · rw [ind_pos hl]; have := ind_le_one (Quiet N p n (a + 1)); omega
    · by_cases hr : ¬ Quiet N p n (a + 2) ∧ ¬ EA N p n (a + 2)
      · rw [ind_pos hr]; have := ind_le_one (Quiet N p n (a + 1)); omega
      · exfalso
        have hL : Quiet N p n a ∨ EB N p n a := by tauto
        have hR : Quiet N p n (a + 2) ∨ EA N p n (a + 2) := by tauto
        exact core_window hp hn N halt a hq hL hR
  · rw [ind_neg hq]; omega

theorem sum_two_le_card {w : ℕ} (P : ℕ → Prop) {r r' : ℕ} (hr : r < w) (hr' : r' < w)
    (hne : r ≠ r') (h1 : P r) (h2 : P r') : 2 ≤ ∑ x ∈ range w, ind (P x) := by
  calc 2 = ∑ x ∈ ({r, r'} : Finset ℕ), ind (P x) := by
        rw [sum_pair hne, ind_pos h1, ind_pos h2]
    _ ≤ ∑ x ∈ range w, ind (P x) := by
        apply sum_le_sum_of_subset
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_range.mpr hr
        · exact mem_range.mpr hr'

theorem one_le_sum {w : ℕ} (P : ℕ → Prop) {r : ℕ} (hr : r < w) (h : P r) :
    1 ≤ ∑ x ∈ range w, ind (P x) := by
  calc 1 = ind (P r) := (ind_pos h).symm
    _ ≤ ∑ x ∈ range w, ind (P x) :=
        single_le_sum (f := fun x => ind (P x)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hr)

/-- **Per-edge budget.** A crossing edge with `k` hinge crossings pays at most `k` for its two
sides, and a crossing edge has `k ≥ 1`. -/
theorem edge_budget (N : Depth2Column) (p : ℕ → ℝ × ℝ) (n : ℕ)
    (halt : ∀ i, ¬ (0 < N.eval (cyc p n i) ↔ 0 < N.eval (cyc p n (i + 1)))) (e : ℕ) :
    ind (¬ Quiet N p n e ∧ ¬ EB N p n e) + ind (¬ Quiet N p n e ∧ ¬ EA N p n e)
        ≤ kSw N p n e ∧
      ind (¬ Quiet N p n e) ≤ kSw N p n e := by
  by_cases hq : Quiet N p n e
  · rw [ind_neg (fun h => h.1 hq), ind_neg (fun h => h.1 hq), ind_neg (not_not.mpr hq)]
    omega
  · have hex : ∃ r, r < N.width ∧
        ¬ (0 < (N.unit r).eval (cyc p n e) ↔ 0 < (N.unit r).eval (cyc p n (e + 1))) := by
      by_contra hall
      exact hq (fun r hr => Classical.byContradiction (fun hc => hall ⟨r, hr, hc⟩))
    obtain ⟨r, hr, hsw'⟩ := hex
    have hk1 : 1 ≤ kSw N p n e := one_le_sum _ hr hsw'
    refine ⟨?_, by have := ind_le_one (¬ Quiet N p n e); omega⟩
    by_cases hoth : ∃ r', r' < N.width ∧ r' ≠ r ∧
        ¬ (0 < (N.unit r').eval (cyc p n e) ↔ 0 < (N.unit r').eval (cyc p n (e + 1)))
    · obtain ⟨r', hr', hne, hsw2⟩ := hoth
      have hk2 : 2 ≤ kSw N p n e := sum_two_le_card _ hr hr' (Ne.symm hne) hsw' hsw2
      have := ind_le_one (¬ Quiet N p n e ∧ ¬ EB N p n e)
      have := ind_le_one (¬ Quiet N p n e ∧ ¬ EA N p n e)
      omega
    · have hoth' : ∀ r', r' < N.width → r' ≠ r →
          (0 < (N.unit r').eval (cyc p n e) ↔ 0 < (N.unit r').eval (cyc p n (e + 1))) := by
        intro r' hr' hne
        exact Classical.byContradiction (fun hc => hoth ⟨r', hr', hne, hc⟩)
      rcases edge_one_switch N (halt e) r hsw' hoth' with hA | hB
      · have h0 : ind (¬ Quiet N p n e ∧ ¬ EA N p n e) = 0 := ind_neg (fun h => h.2 hA)
        have := ind_le_one (¬ Quiet N p n e ∧ ¬ EB N p n e)
        omega
      · have h0 : ind (¬ Quiet N p n e ∧ ¬ EB N p n e) = 0 := ind_neg (fun h => h.2 hB)
        have := ind_le_one (¬ Quiet N p n e ∧ ¬ EA N p n e)
        omega

/-- Three sign changes of one affine map on a strictly convex ring, one of them across the
closing edge `n-1 → 0`, are impossible. -/
theorem three_changes_false {u : ℕ → ℝ × ℝ} {n : ℕ} (hu : StrictConvexRing u n) (z : Affine2)
    {D2 D3 : ℕ} (h23 : D2 + 1 ≤ D3) (h3 : D3 + 1 ≤ n - 1)
    (w : ¬ (0 < z.eval (u (n - 1)) ↔ 0 < z.eval (u 0)))
    (c2 : ¬ (0 < z.eval (u D2) ↔ 0 < z.eval (u (D2 + 1))))
    (c3 : ¬ (0 < z.eval (u D3) ↔ 0 < z.eval (u (D3 + 1)))) : False := by
  by_cases A : (0 < z.eval (u D2) ↔ 0 < z.eval (u 0))
  · by_cases B : (0 < z.eval (u D3) ↔ 0 < z.eval (u 0))
    · have hlt : D2 + 1 < D3 := by
        rcases Nat.lt_or_ge (D2 + 1) D3 with h | h
        · exact h
        · exfalso
          have hD : D3 = D2 + 1 := by omega
          subst hD
          exact c2 (A.trans B.symm)
      have hmid : ¬ (0 < z.eval (u (D2 + 1)) ↔ 0 < z.eval (u D3)) :=
        fun h => c2 (A.trans (B.symm.trans h.symm))
      exact no_alt_ring hu z (show D2 < D2 + 1 by omega) hlt (show D3 < D3 + 1 by omega)
        (by omega) c2 hmid c3
    · have hlt : D3 + 1 < n - 1 := by
        rcases Nat.lt_or_ge (D3 + 1) (n - 1) with h | h
        · exact h
        · exfalso
          have hD : n - 1 = D3 + 1 := by omega
          rw [hD] at w
          have h1 : ¬ (0 < z.eval (u D3) ↔ 0 < z.eval (u 0)) := B
          by_cases h0 : 0 < z.eval (u 0)
          · have hD3 : ¬ 0 < z.eval (u D3) := fun h => h1 ⟨fun _ => h0, fun _ => h⟩
            have hD31 : 0 < z.eval (u (D3 + 1)) := Classical.byContradiction (fun h => c3 ⟨fun ha => absurd ha hD3, fun hb => absurd hb h⟩)
            exact w ⟨fun _ => h0, fun _ => hD31⟩
          · have hD3 : 0 < z.eval (u D3) := Classical.byContradiction (fun h => h1 ⟨fun ha => absurd ha h, fun hb => absurd hb h0⟩)
            have hD31 : ¬ 0 < z.eval (u (D3 + 1)) := fun h => c3 ⟨fun _ => h, fun _ => hD3⟩
            exact w ⟨fun ha => absurd ha hD31, fun hb => absurd hb h0⟩
      have h21_eq_0 : ¬ (0 < z.eval (u (D2 + 1)) ↔ 0 < z.eval (u 0)) :=
        fun h => c2 (A.trans h.symm)
      have h31_eq_0 : 0 < z.eval (u (D3 + 1)) ↔ 0 < z.eval (u 0) := by
        by_cases h0 : 0 < z.eval (u 0)
        · have hD3 : ¬ 0 < z.eval (u D3) := fun h => B ⟨fun _ => h0, fun _ => h⟩
          have hD31 : 0 < z.eval (u (D3 + 1)) := Classical.byContradiction (fun h => c3 ⟨fun ha => absurd ha hD3, fun hb => absurd hb h⟩)
          exact ⟨fun _ => h0, fun _ => hD31⟩
        · have hD3 : 0 < z.eval (u D3) := Classical.byContradiction (fun h => B ⟨fun ha => absurd ha h, fun hb => absurd hb h0⟩)
          have hD31 : ¬ 0 < z.eval (u (D3 + 1)) := fun h => c3 ⟨fun _ => h, fun _ => hD3⟩
          exact ⟨fun ha => absurd ha hD31, fun hb => absurd hb h0⟩
      have hm1 : ¬ (0 < z.eval (u (D2 + 1)) ↔ 0 < z.eval (u (D3 + 1))) :=
        fun h => h21_eq_0 (h.trans h31_eq_0)
      have hm2 : ¬ (0 < z.eval (u (D3 + 1)) ↔ 0 < z.eval (u (n - 1))) :=
        fun h => w (h.symm.trans h31_eq_0)
      exact no_alt_ring hu z (show D2 < D2 + 1 by omega) (show D2 + 1 < D3 + 1 by omega) hlt
        (by omega) c2 hm1 hm2
  · have h0 : 0 < D2 := by
      rcases Nat.eq_zero_or_pos D2 with h | h
      · exfalso; subst h; exact A Iff.rfl
      · exact h
    have h0D2 : ¬ (0 < z.eval (u 0) ↔ 0 < z.eval (u D2)) := fun h => A h.symm
    have hD21_eq_0 : 0 < z.eval (u (D2 + 1)) ↔ 0 < z.eval (u 0) := by
      by_cases h0z : 0 < z.eval (u 0)
      · have hD2 : ¬ 0 < z.eval (u D2) := fun h => A ⟨fun _ => h0z, fun _ => h⟩
        have hD21 : 0 < z.eval (u (D2 + 1)) := Classical.byContradiction (fun h => c2 ⟨fun ha => absurd ha hD2, fun hb => absurd hb h⟩)
        exact ⟨fun _ => h0z, fun _ => hD21⟩
      · have hD2 : 0 < z.eval (u D2) := Classical.byContradiction (fun h => A ⟨fun ha => absurd ha h, fun hb => absurd hb h0z⟩)
        have hD21 : ¬ 0 < z.eval (u (D2 + 1)) := fun h => c2 ⟨fun _ => h, fun _ => hD2⟩
        exact ⟨fun ha => absurd ha hD21, fun hb => absurd hb h0z⟩
    have hD21_nm1 : ¬ (0 < z.eval (u (D2 + 1)) ↔ 0 < z.eval (u (n - 1))) :=
      fun h => w (h.symm.trans hD21_eq_0)
    exact no_alt_ring hu z h0 (show D2 < D2 + 1 by omega) (show D2 + 1 < n - 1 by omega)
      (by omega) h0D2 c2 hD21_nm1

/-- **One hinge, at most two crossing edges.** A single unit switches activity on at most two
edges of a strictly convex ring (its hinge line meets the convex boundary at most twice). -/
theorem unit_three_switch_false {p : ℕ → ℝ × ℝ} {n : ℕ} (hp : StrictConvexRing p n)
    (z : Affine2) {e1 e2 e3 : ℕ} (h12 : e1 < e2) (h23 : e2 < e3) (h3 : e3 < n)
    (s1 : ¬ (0 < z.eval (cyc p n e1) ↔ 0 < z.eval (cyc p n (e1 + 1))))
    (s2 : ¬ (0 < z.eval (cyc p n e2) ↔ 0 < z.eval (cyc p n (e2 + 1))))
    (s3 : ¬ (0 < z.eval (cyc p n e3) ↔ 0 < z.eval (cyc p n (e3 + 1)))) : False := by
  have hu := rot_convex hp (e1 + 1)
  have q0 : cyc p n (e1 + 1 + 0) = cyc p n (e1 + 1) := rfl
  have qn : cyc p n (e1 + 1 + (n - 1)) = cyc p n e1 := by
    rw [show e1 + 1 + (n - 1) = e1 + n by omega, cyc_add_self]
  have q2 : cyc p n (e1 + 1 + (e2 - e1 - 1)) = cyc p n e2 := by
    rw [show e1 + 1 + (e2 - e1 - 1) = e2 by omega]
  have q2' : cyc p n (e1 + 1 + (e2 - e1 - 1 + 1)) = cyc p n (e2 + 1) := by
    rw [show e1 + 1 + (e2 - e1 - 1 + 1) = e2 + 1 by omega]
  have q3 : cyc p n (e1 + 1 + (e3 - e1 - 1)) = cyc p n e3 := by
    rw [show e1 + 1 + (e3 - e1 - 1) = e3 by omega]
  have q3' : cyc p n (e1 + 1 + (e3 - e1 - 1 + 1)) = cyc p n (e3 + 1) := by
    rw [show e1 + 1 + (e3 - e1 - 1 + 1) = e3 + 1 by omega]
  refine three_changes_false hu z (D2 := e2 - e1 - 1) (D3 := e3 - e1 - 1) (by omega) (by omega)
    ?_ ?_ ?_
  · simp only [qn, q0]; exact s1
  · simp only [q2, q2']; exact s2
  · simp only [q3, q3']; exact s3

theorem no_three {C : ℕ → Prop}
    (key : ∀ x y z, x < y → y < z → C x → C y → C z → False)
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : C a) (hb : C b) (hc : C c) :
    False := by
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hbc with h3 | h3
  all_goals first
    | exact key a b c (by omega) (by omega) ha hb hc
    | exact key a c b (by omega) (by omega) ha hc hb
    | exact key b a c (by omega) (by omega) hb ha hc
    | exact key b c a (by omega) (by omega) hb hc ha
    | exact key c a b (by omega) (by omega) hc ha hb
    | exact key c b a (by omega) (by omega) hc hb ha

theorem sum_ind_le_two (P : ℕ → Prop) (n : ℕ)
    (h : ∀ a b c, a < b → b < c → c < n → P a → P b → P c → False) :
    ∑ e ∈ range n, ind (P e) ≤ 2 := by
  classical
  have hc : ∑ e ∈ range n, ind (P e) = ((range n).filter P).card := by
    rw [card_filter]
    rfl
  rw [hc]
  by_contra h3
  push Not at h3
  rw [two_lt_card] at h3
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := h3
  simp only [mem_filter, mem_range] at ha hb hc'
  exact no_three (C := fun t => t < n ∧ P t)
    (fun x y z hxy hyz cx cy cz => h x y z hxy hyz cz.1 cx.2 cy.2 cz.2) hab hac hbc ha hb hc'

theorem sum_shift (h : ℕ → ℕ) (n : ℕ) (hper : ∀ e, h (e + n) = h e) :
    ∑ e ∈ range n, h (e + 1) = ∑ e ∈ range n, h e := by
  cases n with
  | zero => simp
  | succ k =>
    rw [sum_range_succ, sum_range_succ' h]
    have h0 := hper 0
    rw [zero_add] at h0
    rw [h0]

/-- **Width floor (general strictly convex rings).** For every `m ≥ 2`, every strictly convex
alternating `2m`-ring and every depth-2 ReLU column that classifies all `2m` points correctly,
`m ≤ 2 · width`. No equal-norm hypothesis is needed. -/
theorem ring_width_floor (m : ℕ) (hm : 2 ≤ m) (p : ℕ → ℝ × ℝ)
    (hp : StrictConvexRing p (2 * m)) (N : Depth2Column) (hsep : Separates N p (2 * m)) :
    m ≤ 2 * N.width := by
  have hn : 4 ≤ 2 * m := by omega
  have halt := ring_alt N hsep (by omega)
  -- per-unit: at most two crossing edges
  have hk : ∑ e ∈ range (2 * m), kSw N p (2 * m) e ≤ 2 * N.width := by
    unfold kSw
    rw [sum_comm]
    calc ∑ r ∈ range N.width, ∑ e ∈ range (2 * m),
          ind (¬ (0 < (N.unit r).eval (cyc p (2 * m) e) ↔
            0 < (N.unit r).eval (cyc p (2 * m) (e + 1))))
        ≤ ∑ _r ∈ range N.width, 2 := by
          apply sum_le_sum
          intro r _
          exact sum_ind_le_two _ _ (fun a b c hab hbc hc pa pb pc =>
            unit_three_switch_false hp (N.unit r) hab hbc hc pa pb pc)
      _ = 2 * N.width := by simp [mul_comm]
  -- quiet edges, shifted by one
  have hQ : ∑ e ∈ range (2 * m), ind (Quiet N p (2 * m) e)
      = ∑ e ∈ range (2 * m), ind (Quiet N p (2 * m) (e + 1)) :=
    (sum_shift (fun e => ind (Quiet N p (2 * m) e)) _
      (fun e => by simp only [quiet_periodic])).symm
  have hAshift : ∑ e ∈ range (2 * m), ind (¬ Quiet N p (2 * m) (e + 2) ∧ ¬ EA N p (2 * m) (e + 2))
      = ∑ e ∈ range (2 * m), ind (¬ Quiet N p (2 * m) e ∧ ¬ EA N p (2 * m) e) := by
    have s1 := sum_shift (fun e => ind (¬ Quiet N p (2 * m) (e + 1) ∧ ¬ EA N p (2 * m) (e + 1)))
      (2 * m) (fun e => by
        simp only [show e + 2 * m + 1 = e + 1 + 2 * m by omega, quiet_periodic, ea_periodic])
    have s2 := sum_shift (fun e => ind (¬ Quiet N p (2 * m) e ∧ ¬ EA N p (2 * m) e))
      (2 * m) (fun e => by simp only [quiet_periodic, ea_periodic])
    exact s1.trans s2
  have hcharge : ∑ e ∈ range (2 * m), ind (Quiet N p (2 * m) (e + 1)) ≤
      ∑ e ∈ range (2 * m), ind (¬ Quiet N p (2 * m) e ∧ ¬ EB N p (2 * m) e) +
      ∑ e ∈ range (2 * m), ind (¬ Quiet N p (2 * m) (e + 2) ∧ ¬ EA N p (2 * m) (e + 2)) := by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun a _ => edge_charge hp hn N halt a)
  have hbud : ∑ e ∈ range (2 * m), (ind (¬ Quiet N p (2 * m) e ∧ ¬ EB N p (2 * m) e) +
      ind (¬ Quiet N p (2 * m) e ∧ ¬ EA N p (2 * m) e)) ≤
      ∑ e ∈ range (2 * m), kSw N p (2 * m) e :=
    sum_le_sum (fun e _ => (edge_budget N p (2 * m) halt e).1)
  have hbud2 : ∑ e ∈ range (2 * m), ind (¬ Quiet N p (2 * m) e) ≤
      ∑ e ∈ range (2 * m), kSw N p (2 * m) e :=
    sum_le_sum (fun e _ => (edge_budget N p (2 * m) halt e).2)
  have htot : 2 * m = ∑ e ∈ range (2 * m), ind (Quiet N p (2 * m) e) +
      ∑ e ∈ range (2 * m), ind (¬ Quiet N p (2 * m) e) := by
    rw [← sum_add_distrib]
    calc 2 * m = ∑ _e ∈ range (2 * m), 1 := by simp
      _ = _ := by
        apply sum_congr rfl
        intro e _
        by_cases h : Quiet N p (2 * m) e
        · rw [ind_pos h, ind_neg (not_not.mpr h)]
        · rw [ind_neg h, ind_pos h]
  rw [sum_add_distrib] at hbud
  omega

/-- **Equal-norm width floor (requested form).** On every equal-norm strictly convex
alternating `2m`-ring, every separating depth-2 column has `2 · width ≥ m`. The equal-norm
hypothesis is recorded for the requested statement; `ring_width_floor` shows it is not needed. -/
theorem equal_norm_ring_width_lower_bound (m : ℕ) (hm : 2 ≤ m) (p : ℕ → ℝ × ℝ)
    (hp : StrictConvexRing p (2 * m)) (R : ℝ)
    (_hR : ∀ i, i < 2 * m → (p i).1 ^ 2 + (p i).2 ^ 2 = R)
    (N : Depth2Column) (hsep : Separates N p (2 * m)) : m ≤ 2 * N.width :=
  ring_width_floor m hm p hp N hsep

/-! ## 6. The V7-M03 lattice 12-ring: exact minimal width 3 -/

/-- The 12 lattice points of `x² + y² = 25`, counter-clockwise from `(5, 0)`. -/
def ring12Z : List (ℤ × ℤ) :=
  [(5, 0), (4, 3), (3, 4), (0, 5), (-3, 4), (-4, 3), (-5, 0), (-4, -3), (-3, -4), (0, -5),
    (3, -4), (4, -3)]

def orientZ (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def ring12 (i : ℕ) : ℝ × ℝ :=
  (((ring12Z.getD i (0, 0)).1 : ℤ), ((ring12Z.getD i (0, 0)).2 : ℤ))

theorem ring12Z_ccw : ∀ k, k < 12 → ∀ j, j < k → ∀ i, i < j →
    0 < orientZ (ring12Z.getD i (0, 0)) (ring12Z.getD j (0, 0)) (ring12Z.getD k (0, 0)) := by
  decide

theorem ring12_convex : StrictConvexRing ring12 12 := by
  intro i j k hij hjk hk
  have h := ring12Z_ccw k hk j hjk i hij
  have e : orient (ring12 i) (ring12 j) (ring12 k)
      = ((orientZ (ring12Z.getD i (0, 0)) (ring12Z.getD j (0, 0)) (ring12Z.getD k (0, 0)) : ℤ)
          : ℝ) := by
    simp only [orient, orientZ, ring12]; push_cast; ring
  rw [e]; exact_mod_cast h

theorem ring12_norm : ∀ i, i < 12 → (ring12 i).1 ^ 2 + (ring12 i).2 ^ 2 = 25 := by
  have hz : ∀ i, i < 12 → (ring12Z.getD i (0, 0)).1 ^ 2 + (ring12Z.getD i (0, 0)).2 ^ 2 = 25 := by
    decide
  intro i hi
  have := hz i hi
  simp only [ring12]
  exact_mod_cast this

/-- The width-3 column `relu(7x + 11y) + relu(-13x + y) + relu(6x - 12y) - 63`. -/
def ring12W3 : Depth2Column where
  width := 3
  unit := fun r => [(⟨7, 11, 0⟩ : Affine2), ⟨-13, 1, 0⟩, ⟨6, -12, 0⟩].getD r ⟨0, 0, 0⟩
  head := fun _ => 1
  bias := -63

def ring12W3Vals : List ℝ := [2, -2, 2, -3, 3, -3, 2, -2, 2, -3, 3, -3]

theorem ring12W3_eval : ∀ q, q < 12 → ring12W3.eval (ring12 q) = ring12W3Vals.getD q 0 := by
  intro q hq
  interval_cases q <;>
    norm_num [ring12W3, Depth2Column.eval, Finset.sum_range_succ, relu, ring12, ring12Z,
      ring12W3Vals, Affine2.eval, max_def]

/-- Signed label `+1` on even indices, `-1` on odd indices. -/
def sgn (q : ℕ) : ℝ := if q % 2 = 0 then 1 else -1

/-- **Exact width-3 separation of the lattice 12-ring.** The ring is strictly convex with all
norms `5`; the explicit width-3 column has signed margin `≥ 2` on all 12 points and classifies
them all; every separating depth-2 column has width `≥ 3`, so the minimum is exactly 3. -/
theorem ring12_width3_exact_separation :
    StrictConvexRing ring12 12 ∧
    (∀ i, i < 12 → (ring12 i).1 ^ 2 + (ring12 i).2 ^ 2 = 25) ∧
    ring12W3.width = 3 ∧
    (∀ q, q < 12 → 2 ≤ sgn q * ring12W3.eval (ring12 q)) ∧
    Separates ring12W3 ring12 12 ∧
    (∀ N : Depth2Column, Separates N ring12 12 → 3 ≤ N.width) := by
  refine ⟨ring12_convex, ring12_norm, rfl, fun q hq => ?_, fun q hq => ?_, fun N hN => ?_⟩
  · rw [ring12W3_eval q hq]
    interval_cases q <;> norm_num [ring12W3Vals, sgn]
  · rw [ring12W3_eval q hq]
    interval_cases q <;> norm_num [ring12W3Vals, hit]
  · have := ring_width_floor 6 (by norm_num) ring12 ring12_convex N hN
    omega

/-! ## 7. Two equal-norm hexagons with exact minimal widths 2 and 3 -/

/-- Half of the lattice circle: `(5,0), (4,3), (3,4), (0,5), (-3,4), (-4,3)`. -/
def hexHalf (i : ℕ) : ℝ × ℝ := ring12 i

/-- Every other lattice point: `(5,0), (3,4), (-3,4), (-5,0), (-3,-4), (3,-4)`. -/
def hexEven (i : ℕ) : ℝ × ℝ := ring12 (2 * i)

theorem hexHalf_convex : StrictConvexRing hexHalf 6 := fun i j k hij hjk hk =>
  ring12_convex i j k hij hjk (by omega)

theorem hexEven_convex : StrictConvexRing hexEven 6 := fun i j k hij hjk hk =>
  ring12_convex (2 * i) (2 * j) (2 * k) (by omega) (by omega) (by omega)

theorem hexHalf_norm : ∀ i, i < 6 → (hexHalf i).1 ^ 2 + (hexHalf i).2 ^ 2 = 25 :=
  fun i hi => ring12_norm i (by omega)

theorem hexEven_norm : ∀ i, i < 6 → (hexEven i).1 ^ 2 + (hexEven i).2 ^ 2 = 25 :=
  fun i hi => ring12_norm (2 * i) (by omega)

/-- Width-2 column on `hexHalf`: `relu(8x) + relu(-4x + 8y - 4) - 38`. -/
def hexHalfW2 : Depth2Column where
  width := 2
  unit := fun r => [(⟨8, 0, 0⟩ : Affine2), ⟨-4, 8, -4⟩].getD r ⟨0, 0, 0⟩
  head := fun _ => 1
  bias := -38

def hexHalfW2Vals : List ℝ := [2, -2, 2, -2, 2, -2]

theorem hexHalfW2_eval : ∀ q, q < 6 → hexHalfW2.eval (hexHalf q) = hexHalfW2Vals.getD q 0 := by
  intro q hq
  interval_cases q <;>
    norm_num [hexHalfW2, Depth2Column.eval, Finset.sum_range_succ, relu, hexHalf, ring12,
      ring12Z, hexHalfW2Vals, Affine2.eval, max_def]

/-- Width-3 column on `hexEven` (three vertex cuts):
`relu(2x - 6) + relu(-x + 2y - 5) + relu(-x - 2y - 5) - 2`. -/
def hexEvenW3 : Depth2Column where
  width := 3
  unit := fun r => [(⟨2, 0, -6⟩ : Affine2), ⟨-1, 2, -5⟩, ⟨-1, -2, -5⟩].getD r ⟨0, 0, 0⟩
  head := fun _ => 1
  bias := -2

def hexEvenW3Vals : List ℝ := [2, -2, 4, -2, 4, -2]

theorem hexEvenW3_eval : ∀ q, q < 6 → hexEvenW3.eval (hexEven q) = hexEvenW3Vals.getD q 0 := by
  intro q hq
  interval_cases q <;>
    norm_num [hexEvenW3, Depth2Column.eval, Finset.sum_range_succ, relu, hexEven, ring12,
      ring12Z, hexEvenW3Vals, Affine2.eval, max_def]

/-- Absorb a head weight into its unit: `a · relu(z) = ± relu(u)`. -/
theorem head_normal (a : ℝ) (z : Affine2) :
    ∃ (s : ℝ) (u : Affine2), (s = 1 ∨ s = -1) ∧ ∀ x, a * relu (z.eval x) = s * relu (u.eval x) := by
  rcases le_total 0 a with ha | ha
  · refine ⟨1, ⟨a * z.w1, a * z.w2, a * z.c⟩, Or.inl rfl, fun x => ?_⟩
    have e : (⟨a * z.w1, a * z.w2, a * z.c⟩ : Affine2).eval x = a * z.eval x := by
      simp only [Affine2.eval]; ring
    have m : max (a * z.eval x) 0 = a * max (z.eval x) 0 := by
      rw [mul_max_of_nonneg _ _ ha, mul_zero]
    rw [e, relu, relu, m, one_mul]
  · refine ⟨-1, ⟨-a * z.w1, -a * z.w2, -a * z.c⟩, Or.inr rfl, fun x => ?_⟩
    have e : (⟨-a * z.w1, -a * z.w2, -a * z.c⟩ : Affine2).eval x = -a * z.eval x := by
      simp only [Affine2.eval]; ring
    have m : max (-a * z.eval x) 0 = -a * max (z.eval x) 0 := by
      rw [mul_max_of_nonneg _ _ (neg_nonneg.mpr ha), mul_zero]
    rw [e, relu, relu, m]
    ring

private theorem hexEven_core_pp (x1 x2 x3 y1 y2 y3 b : ℝ)
    (h0 : 0 < 1 * relu (5 * x1 + x3) + 1 * relu (5 * y1 + y3) + b)
    (h1 : 1 * relu (3 * x1 + 4 * x2 + x3) + 1 * relu (3 * y1 + 4 * y2 + y3) + b ≤ 0)
    (h2 : 0 < 1 * relu (-3 * x1 + 4 * x2 + x3) + 1 * relu (-3 * y1 + 4 * y2 + y3) + b)
    (h3 : 1 * relu (-5 * x1 + x3) + 1 * relu (-5 * y1 + y3) + b ≤ 0)
    (h4 : 0 < 1 * relu (-3 * x1 - 4 * x2 + x3) + 1 * relu (-3 * y1 - 4 * y2 + y3) + b)
    (h5 : 1 * relu (3 * x1 - 4 * x2 + x3) + 1 * relu (3 * y1 - 4 * y2 + y3) + b ≤ 0) :
    False := by
  rcases relu_cases (5 * x1 + x3) with ⟨a0, e0⟩ | ⟨a0, e0⟩ <;>
  rcases relu_cases (5 * y1 + y3) with ⟨b0, f0⟩ | ⟨b0, f0⟩ <;>
  rcases relu_cases (-3 * x1 + 4 * x2 + x3) with ⟨a2, e2⟩ | ⟨a2, e2⟩ <;>
  rcases relu_cases (-3 * y1 + 4 * y2 + y3) with ⟨b2, f2⟩ | ⟨b2, f2⟩ <;>
  rcases relu_cases (-3 * x1 - 4 * x2 + x3) with ⟨a4, e4⟩ | ⟨a4, e4⟩ <;>
  rcases relu_cases (-3 * y1 - 4 * y2 + y3) with ⟨b4, f4⟩ | ⟨b4, f4⟩ <;>
  linarith [le_relu (3 * x1 + 4 * x2 + x3), relu_nonneg (3 * x1 + 4 * x2 + x3),
    le_relu (3 * y1 + 4 * y2 + y3), relu_nonneg (3 * y1 + 4 * y2 + y3),
    le_relu (-5 * x1 + x3), relu_nonneg (-5 * x1 + x3),
    le_relu (-5 * y1 + y3), relu_nonneg (-5 * y1 + y3),
    le_relu (3 * x1 - 4 * x2 + x3), relu_nonneg (3 * x1 - 4 * x2 + x3),
    le_relu (3 * y1 - 4 * y2 + y3), relu_nonneg (3 * y1 - 4 * y2 + y3)]

private theorem hexEven_core_pn (x1 x2 x3 y1 y2 y3 b : ℝ)
    (h0 : 0 < 1 * relu (5 * x1 + x3) + (-1) * relu (5 * y1 + y3) + b)
    (h1 : 1 * relu (3 * x1 + 4 * x2 + x3) + (-1) * relu (3 * y1 + 4 * y2 + y3) + b ≤ 0)
    (h2 : 0 < 1 * relu (-3 * x1 + 4 * x2 + x3) + (-1) * relu (-3 * y1 + 4 * y2 + y3) + b)
    (h3 : 1 * relu (-5 * x1 + x3) + (-1) * relu (-5 * y1 + y3) + b ≤ 0)
    (h4 : 0 < 1 * relu (-3 * x1 - 4 * x2 + x3) + (-1) * relu (-3 * y1 - 4 * y2 + y3) + b)
    (h5 : 1 * relu (3 * x1 - 4 * x2 + x3) + (-1) * relu (3 * y1 - 4 * y2 + y3) + b ≤ 0) :
    False := by
  rcases relu_cases (5 * x1 + x3) with ⟨a0, e0⟩ | ⟨a0, e0⟩ <;>
  rcases relu_cases (-3 * x1 + 4 * x2 + x3) with ⟨a2, e2⟩ | ⟨a2, e2⟩ <;>
  rcases relu_cases (-3 * x1 - 4 * x2 + x3) with ⟨a4, e4⟩ | ⟨a4, e4⟩ <;>
  rcases relu_cases (3 * y1 + 4 * y2 + y3) with ⟨b1, f1⟩ | ⟨b1, f1⟩ <;>
  rcases relu_cases (-5 * y1 + y3) with ⟨b3, f3⟩ | ⟨b3, f3⟩ <;>
  rcases relu_cases (3 * y1 - 4 * y2 + y3) with ⟨b5, f5⟩ | ⟨b5, f5⟩ <;>
  linarith [le_relu (3 * x1 + 4 * x2 + x3), relu_nonneg (3 * x1 + 4 * x2 + x3),
    le_relu (-5 * x1 + x3), relu_nonneg (-5 * x1 + x3),
    le_relu (3 * x1 - 4 * x2 + x3), relu_nonneg (3 * x1 - 4 * x2 + x3),
    le_relu (5 * y1 + y3), relu_nonneg (5 * y1 + y3),
    le_relu (-3 * y1 + 4 * y2 + y3), relu_nonneg (-3 * y1 + 4 * y2 + y3),
    le_relu (-3 * y1 - 4 * y2 + y3), relu_nonneg (-3 * y1 - 4 * y2 + y3)]

private theorem hexEven_core_nn (x1 x2 x3 y1 y2 y3 b : ℝ)
    (h0 : 0 < (-1) * relu (5 * x1 + x3) + (-1) * relu (5 * y1 + y3) + b)
    (h1 : (-1) * relu (3 * x1 + 4 * x2 + x3) + (-1) * relu (3 * y1 + 4 * y2 + y3) + b ≤ 0)
    (h2 : 0 < (-1) * relu (-3 * x1 + 4 * x2 + x3) + (-1) * relu (-3 * y1 + 4 * y2 + y3) + b)
    (h3 : (-1) * relu (-5 * x1 + x3) + (-1) * relu (-5 * y1 + y3) + b ≤ 0)
    (h4 : 0 < (-1) * relu (-3 * x1 - 4 * x2 + x3) + (-1) * relu (-3 * y1 - 4 * y2 + y3) + b)
    (h5 : (-1) * relu (3 * x1 - 4 * x2 + x3) + (-1) * relu (3 * y1 - 4 * y2 + y3) + b ≤ 0) :
    False := by
  rcases relu_cases (3 * x1 + 4 * x2 + x3) with ⟨a1, e1⟩ | ⟨a1, e1⟩ <;>
  rcases relu_cases (3 * y1 + 4 * y2 + y3) with ⟨b1, f1⟩ | ⟨b1, f1⟩ <;>
  rcases relu_cases (-5 * x1 + x3) with ⟨a3, e3⟩ | ⟨a3, e3⟩ <;>
  rcases relu_cases (-5 * y1 + y3) with ⟨b3, f3⟩ | ⟨b3, f3⟩ <;>
  rcases relu_cases (3 * x1 - 4 * x2 + x3) with ⟨a5, e5⟩ | ⟨a5, e5⟩ <;>
  rcases relu_cases (3 * y1 - 4 * y2 + y3) with ⟨b5, f5⟩ | ⟨b5, f5⟩ <;>
  linarith [le_relu (5 * x1 + x3), relu_nonneg (5 * x1 + x3),
    le_relu (5 * y1 + y3), relu_nonneg (5 * y1 + y3),
    le_relu (-3 * x1 + 4 * x2 + x3), relu_nonneg (-3 * x1 + 4 * x2 + x3),
    le_relu (-3 * y1 + 4 * y2 + y3), relu_nonneg (-3 * y1 + 4 * y2 + y3),
    le_relu (-3 * x1 - 4 * x2 + x3), relu_nonneg (-3 * x1 - 4 * x2 + x3),
    le_relu (-3 * y1 - 4 * y2 + y3), relu_nonneg (-3 * y1 - 4 * y2 + y3)]

/-- Arithmetic core of the width-2 obstruction on `hexEven`: after absorbing head magnitudes, the
six sign conditions are infeasible in each of the four head-sign cases. -/
theorem hexEven_core (x1 x2 x3 y1 y2 y3 b s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h0 : 0 < s * relu (5 * x1 + x3) + t * relu (5 * y1 + y3) + b)
    (h1 : s * relu (3 * x1 + 4 * x2 + x3) + t * relu (3 * y1 + 4 * y2 + y3) + b ≤ 0)
    (h2 : 0 < s * relu (-3 * x1 + 4 * x2 + x3) + t * relu (-3 * y1 + 4 * y2 + y3) + b)
    (h3 : s * relu (-5 * x1 + x3) + t * relu (-5 * y1 + y3) + b ≤ 0)
    (h4 : 0 < s * relu (-3 * x1 - 4 * x2 + x3) + t * relu (-3 * y1 - 4 * y2 + y3) + b)
    (h5 : s * relu (3 * x1 - 4 * x2 + x3) + t * relu (3 * y1 - 4 * y2 + y3) + b ≤ 0) :
    False := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact hexEven_core_pp x1 x2 x3 y1 y2 y3 b h0 h1 h2 h3 h4 h5
  · exact hexEven_core_pn x1 x2 x3 y1 y2 y3 b h0 h1 h2 h3 h4 h5
  · exact hexEven_core_pn y1 y2 y3 x1 x2 x3 b (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact hexEven_core_nn x1 x2 x3 y1 y2 y3 b h0 h1 h2 h3 h4 h5

theorem hexEven_eval_points (f : Affine2) :
    f.eval (hexEven 0) = 5 * f.w1 + f.c ∧
    f.eval (hexEven 1) = 3 * f.w1 + 4 * f.w2 + f.c ∧
    f.eval (hexEven 2) = -3 * f.w1 + 4 * f.w2 + f.c ∧
    f.eval (hexEven 3) = -5 * f.w1 + f.c ∧
    f.eval (hexEven 4) = -3 * f.w1 - 4 * f.w2 + f.c ∧
    f.eval (hexEven 5) = 3 * f.w1 - 4 * f.w2 + f.c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [hexEven, ring12, ring12Z, Affine2.eval] <;> ring

/-- **Width-2 obstruction on the equal-norm hexagon `hexEven`.** -/
theorem hexEven_width2_fails (N : Depth2Column) (hw : N.width = 2) :
    ¬ Separates N hexEven 6 := by
  intro hsep
  obtain ⟨s, u, hs, hu⟩ := head_normal (N.head 0) (N.unit 0)
  obtain ⟨t, v, ht, hv⟩ := head_normal (N.head 1) (N.unit 1)
  have hev : ∀ x, N.eval x = s * relu (u.eval x) + t * relu (v.eval x) + N.bias := by
    intro x
    simp only [Depth2Column.eval, hw, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hu, hv]
  have P : ∀ q, q < 6 → (0 < s * relu (u.eval (hexEven q)) + t * relu (v.eval (hexEven q))
      + N.bias ↔ q % 2 = 0) := by
    intro q hq
    rw [← hev]
    exact hit_iff (hsep q hq)
  have g0 := (P 0 (by norm_num)).mpr (by norm_num)
  have g1 := not_lt.mp (fun h => absurd ((P 1 (by norm_num)).mp h) (by norm_num))
  have g2 := (P 2 (by norm_num)).mpr (by norm_num)
  have g3 := not_lt.mp (fun h => absurd ((P 3 (by norm_num)).mp h) (by norm_num))
  have g4 := (P 4 (by norm_num)).mpr (by norm_num)
  have g5 := not_lt.mp (fun h => absurd ((P 5 (by norm_num)).mp h) (by norm_num))
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hexEven_eval_points u
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hexEven_eval_points v
  rw [e0, f0] at g0
  rw [e1, f1] at g1
  rw [e2, f2] at g2
  rw [e3, f3] at g3
  rw [e4, f4] at g4
  rw [e5, f5] at g5
  exact hexEven_core u.w1 u.w2 u.c v.w1 v.w2 v.c N.bias s t hs ht g0 g1 g2 g3 g4 g5

/-- `k` is the exact minimal width of a separating depth-2 column on the ring `p`. -/
def MinWidth (p : ℕ → ℝ × ℝ) (n k : ℕ) : Prop :=
  (∃ N : Depth2Column, N.width = k ∧ Separates N p n) ∧
    ∀ N : Depth2Column, Separates N p n → k ≤ N.width

theorem minWidth_unique {p : ℕ → ℝ × ℝ} {n k k' : ℕ} (h : MinWidth p n k)
    (h' : MinWidth p n k') : k = k' := by
  obtain ⟨⟨N, hN, hs⟩, hmin⟩ := h
  obtain ⟨⟨N', hN', hs'⟩, hmin'⟩ := h'
  have := hmin N' hs'
  have := hmin' N hs
  omega

theorem hexHalf_minWidth : MinWidth hexHalf 6 2 := by
  refine ⟨⟨hexHalfW2, rfl, fun q hq => ?_⟩, fun N hN => ?_⟩
  · rw [hexHalfW2_eval q hq]
    interval_cases q <;> norm_num [hexHalfW2Vals, hit]
  · have := ring_width_floor 3 (by norm_num) hexHalf hexHalf_convex N hN
    omega

theorem hexEven_minWidth : MinWidth hexEven 6 3 := by
  refine ⟨⟨hexEvenW3, rfl, fun q hq => ?_⟩, fun N hN => ?_⟩
  · rw [hexEvenW3_eval q hq]
    interval_cases q <;> norm_num [hexEvenW3Vals, hit]
  · have hf := ring_width_floor 3 (by norm_num) hexEven hexEven_convex N hN
    by_contra hlt
    have hw : N.width = 2 := by omega
    exact hexEven_width2_fails N hw hN

/-- **Two equal-norm hexagons, exact minimal widths 2 and 3.** Both are strictly convex with
all six points on `x² + y² = 25` (both are sub-panels of the lattice 12-ring), and `m = 3` for
both; yet their exact minimal separating widths are `2` and `3`. -/
theorem hexagon_width2_vs_width3_separation :
    StrictConvexRing hexHalf 6 ∧ StrictConvexRing hexEven 6 ∧
    (∀ i, i < 6 → (hexHalf i).1 ^ 2 + (hexHalf i).2 ^ 2 = 25) ∧
    (∀ i, i < 6 → (hexEven i).1 ^ 2 + (hexEven i).2 ^ 2 = 25) ∧
    MinWidth hexHalf 6 2 ∧ MinWidth hexEven 6 3 ∧
    (∀ q, q < 6 → 2 ≤ sgn q * hexHalfW2.eval (hexHalf q)) ∧
    (∀ q, q < 6 → 2 ≤ sgn q * hexEvenW3.eval (hexEven q)) := by
  refine ⟨hexHalf_convex, hexEven_convex, hexHalf_norm, hexEven_norm, hexHalf_minWidth,
    hexEven_minWidth, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hexHalfW2_eval q hq]
    interval_cases q <;> norm_num [hexHalfW2Vals, sgn]
  · rw [hexEvenW3_eval q hq]
    interval_cases q <;> norm_num [hexEvenW3Vals, sgn]

/-- **No closed form in `m`.** No function of `m` alone equals the exact minimal width of every
strictly convex alternating `2m`-ring — not even among equal-norm rings on one circle. -/
theorem no_closed_form_in_m :
    ¬ ∃ F : ℕ → ℕ, ∀ (m : ℕ) (p : ℕ → ℝ × ℝ), 2 ≤ m → StrictConvexRing p (2 * m) →
      (∀ i, i < 2 * m → (p i).1 ^ 2 + (p i).2 ^ 2 = 25) → MinWidth p (2 * m) (F m) := by
  rintro ⟨F, hF⟩
  have h2 := minWidth_unique (hF 3 hexHalf (by norm_num) hexHalf_convex hexHalf_norm)
    hexHalf_minWidth
  have h3 := minWidth_unique (hF 3 hexEven (by norm_num) hexEven_convex hexEven_norm)
    hexEven_minWidth
  omega

/-- **Sharpness of the floor.** `2 · width ≥ m` holds with equality on the lattice 12-ring. -/
theorem width_floor_sharp_at_ring12 :
    MinWidth ring12 12 3 ∧ 6 = 2 * 3 := by
  obtain ⟨-, -, -, -, hsep, hmin⟩ := ring12_width3_exact_separation
  exact ⟨⟨⟨ring12W3, rfl, hsep⟩, hmin⟩, rfl⟩

/-! ## 8. The depth-1 ceiling still binds -/

/-- The vertex-cut affine scorer `2x - 9` on the 12-ring. -/
def ring12Cut : Affine2 := ⟨2, 0, -9⟩

theorem ring12Cut_count : correctCount (fun i => ring12Cut.eval (ring12 i)) 12 = 7 := by
  norm_num [correctCount, Finset.sum_range_succ, hit, ring12, ring12Z, ring12Cut, Affine2.eval]

/-- **Depth-1 is still capped.** On every strictly convex alternating `2m`-ring an affine scorer
is correct on at most `m + 1 < 2m` points; on the 12-ring the cap `7` is attained by `2x - 9`,
and on both hexagons the cap is `4 < 6`. Depth (not width at depth 1) is what the separations of
§§6–7 need. -/
theorem depth1_affine_still_capped :
    (∀ (m : ℕ) (p : ℕ → ℝ × ℝ), 2 ≤ m → StrictConvexRing p (2 * m) → ∀ f : Affine2,
      correctCount (fun i => f.eval (p i)) (2 * m) ≤ m + 1 ∧ m + 1 < 2 * m) ∧
    (∀ f : Affine2, correctCount (fun i => f.eval (ring12 i)) 12 ≤ 7) ∧
    correctCount (fun i => ring12Cut.eval (ring12 i)) 12 = 7 ∧
    (∀ f : Affine2, correctCount (fun i => f.eval (hexHalf i)) 6 ≤ 4) ∧
    (∀ f : Affine2, correctCount (fun i => f.eval (hexEven i)) 6 ≤ 4) := by
  refine ⟨fun m p hm hp f => ⟨affine_ceiling m p hp f, by omega⟩,
    fun f => affine_ceiling 6 ring12 ring12_convex f, ring12Cut_count,
    fun f => affine_ceiling 3 hexHalf hexHalf_convex f,
    fun f => affine_ceiling 3 hexEven hexEven_convex f⟩

/-! ## 9. Countermodel: strict convexity is necessary for the width floor -/

/-- A zig-zag (non-convex) alternating ring. -/
def zigzag (i : ℕ) : ℝ × ℝ := ((i : ℝ), if i % 2 = 0 then 1 else -1)

/-- The width-1 column `2 · relu(y) - 1`. -/
def zigColumn : Depth2Column where
  width := 1
  unit := fun _ => ⟨0, 1, 0⟩
  head := fun _ => 2
  bias := -1

/-- **Countermodel.** For every `m ≥ 3` the zig-zag ring is not strictly convex, a width-1 column
separates all `2m` points, and the floor `m ≤ 2 · width` fails. -/
theorem convexity_needed_for_width_floor (m : ℕ) (hm : 3 ≤ m) :
    ¬ StrictConvexRing zigzag (2 * m) ∧ zigColumn.width = 1 ∧
    Separates zigColumn zigzag (2 * m) ∧ ¬ (m ≤ 2 * zigColumn.width) := by
  refine ⟨fun h => ?_, rfl, fun q _ => ?_, by simp [zigColumn]; omega⟩
  · have := h 1 2 3 (by norm_num) (by norm_num) (by omega)
    norm_num [orient, zigzag] at this
  · by_cases hq : q % 2 = 0
    · simp [zigColumn, Depth2Column.eval, zigzag, hq, hit, relu, Affine2.eval]
    · have h1 : 0 ≤ (1 : ℝ) := by norm_num
      simp [zigColumn, Depth2Column.eval, zigzag, hq, hit, relu, Affine2.eval]

/-! ## 10. Additive pooling: `k!` order invariance and Hot == Cold excision -/

/-- A served bank of hidden units `(pre-activation, head weight)`, pooled additively. -/
def bankEval (B : List (Affine2 × ℝ)) (bias : ℝ) (x : ℝ × ℝ) : ℝ :=
  (B.map (fun u => u.2 * relu (u.1.eval x))).sum + bias

/-- **`k!` order invariance.** Any reordering of the bank serves the same output. -/
theorem bank_perm_invariant {B₁ B₂ : List (Affine2 × ℝ)} (h : B₁.Perm B₂) (bias : ℝ)
    (x : ℝ × ℝ) : bankEval B₁ bias x = bankEval B₂ bias x := by
  unfold bankEval; rw [(h.map _).sum_eq]

/-- **Hot == Cold.** Subtracting a unit's contribution from the live bank equals the bank that
never contained it. -/
theorem bank_hot_eq_cold (u v : List (Affine2 × ℝ)) (c : Affine2 × ℝ) (bias : ℝ) (x : ℝ × ℝ) :
    bankEval (u ++ c :: v) bias x - c.2 * relu (c.1.eval x) = bankEval (u ++ v) bias x := by
  unfold bankEval; simp [List.map_append, List.sum_append, List.sum_cons]; ring

end V8M11

end

#print axioms V8M11.no_alt_points
#print axioms V8M11.rot_convex
#print axioms V8M11.affine_ceiling
#print axioms V8M11.edge_one_switch
#print axioms V8M11.window_false
#print axioms V8M11.core_window
#print axioms V8M11.unit_three_switch_false
#print axioms V8M11.ring_width_floor
#print axioms V8M11.equal_norm_ring_width_lower_bound
#print axioms V8M11.ring12_width3_exact_separation
#print axioms V8M11.hexEven_width2_fails
#print axioms V8M11.hexagon_width2_vs_width3_separation
#print axioms V8M11.no_closed_form_in_m
#print axioms V8M11.width_floor_sharp_at_ring12
#print axioms V8M11.depth1_affine_still_capped
#print axioms V8M11.convexity_needed_for_width_floor
#print axioms V8M11.bank_perm_invariant
#print axioms V8M11.bank_hot_eq_cold
