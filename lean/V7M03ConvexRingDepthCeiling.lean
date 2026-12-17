import Mathlib

/-!
# V7-M03 — Wall W1: convex-position 2m-ring affine ceiling and depth-2 width-m separation

Backend: Mathlib, Lean 4.36.0. Discipline: no proof escape hatches and no custom axioms;
`#print axioms` at the end of the file lists only the standard Lean axioms.

Setting. `p 0, …, p (2m-1)` are points of `ℝ²` in *strictly convex cyclic position*
(`StrictConvexRing`: every index-increasing triple is a strictly counter-clockwise triangle).
Labels alternate: even indices are `+`, odd indices are `−`. A scorer `s` predicts `+` iff `0 < s`.

Results (all for every `m ≥ 2` and every strictly convex ring):

* `convex_ring_affine_ceiling_exact` — every depth-1 affine scorer is correct on at most `m + 1`
  of the `2m` points, i.e. accuracy `≤ 1/2 + 1/(2m)`, and this is attained (Upper = Lower).
  The proof is a single polynomial identity (`four_point_identity`): an affine map cannot show the
  sign pattern `+ − + −` on four points in convex cyclic order.
* `robe_head_ceiling` — the same ceiling binds every V6-M01 conjugate-robe reader
  (weighted RMSNorm, then any frozen linear robe `G` such as `Γ H_u Γ⁻¹`, then a linear head)
  on every equal-norm ring.
* `depth2_width_m_ring_exact_margin` — a depth-2 column (one hidden ReLU layer of width `m` and a
  linear head) scores exactly `+1` on every positive and `−1` on every negative point; the
  GroupSort-2 and Paired-ReLU columns with the same weights compute the same function.
* `depth2_width_lower_bound` — any depth-2 ReLU column that classifies all `2m` points correctly
  has width `≥ 2` and `⌊(2m-1)/3⌋ ≤ 2 · width`.
* `width_m_minus_one_claim_refuted` — obstruction to the stronger claim "width `< m − 1` fails":
  on the strictly convex 12-ring (`m = 6`) an explicit width-4 column separates all 12 points with
  margin `≥ 1`.
* `convexity_hypothesis_necessary` — without strict convexity the ceiling is false: on a zig-zag
  ring an affine scorer is correct on all `2m` points.
* `ring12_concrete_witness`, `circle_ring_witness` — non-vacuity witnesses (a lattice 12-ring and
  an equal-norm rational-circle ring for every `m`).
* `bank_perm_invariant`, `bank_hot_eq_cold` — `k!` order invariance and exact Hot == Cold excision
  of hidden units served through an additive pool.
-/

set_option autoImplicit false

noncomputable section

namespace V7M03

open Finset

/-! ## 1. Strictly convex cyclic rings -/

/-- Signed doubled area of the triangle `a b c`; positive iff `a b c` is counter-clockwise. -/
def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

theorem orient_cycle (a b c : ℝ × ℝ) : orient a b c = orient b c a := by
  unfold orient; ring

theorem orient_swap (a b c : ℝ × ℝ) : orient a c b = -orient a b c := by
  unfold orient; ring

theorem orient_left_eq (a b : ℝ × ℝ) : orient a b a = 0 := by
  unfold orient; ring

theorem orient_right_eq (a b : ℝ × ℝ) : orient a b b = 0 := by
  unfold orient; ring

/-- `p 0, …, p (n-1)` lie in strictly convex position, in counter-clockwise cyclic order. -/
def StrictConvexRing (p : ℕ → ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ i j k : ℕ, i < j → j < k → k < n → 0 < orient (p i) (p j) (p k)

/-! ## 2. Depth-1 scorers and the four-point identity -/

/-- A depth-1 (affine) scorer on the 2-D port. -/
structure Affine2 where
  w1 : ℝ
  w2 : ℝ
  c : ℝ

namespace Affine2

def eval (f : Affine2) (x : ℝ × ℝ) : ℝ := f.w1 * x.1 + f.w2 * x.2 + f.c

def smul (r : ℝ) (f : Affine2) : Affine2 := ⟨r * f.w1, r * f.w2, r * f.c⟩

theorem eval_smul (r : ℝ) (f : Affine2) (x : ℝ × ℝ) : (f.smul r).eval x = r * f.eval x := by
  unfold eval smul; ring

end Affine2

/-- The 4×4 determinant `det [x, y, 1, f]` vanishes because the `f` column is affine in the others;
expanding along that column gives this identity. -/
theorem four_point_identity (f : Affine2) (a b c d : ℝ × ℝ) :
    orient b c d * f.eval a - orient a c d * f.eval b + orient a b d * f.eval c
      - orient a b c * f.eval d = 0 := by
  unfold orient Affine2.eval; ring

/-- No affine scorer shows `+ − + −` on four points in convex cyclic order. -/
theorem no_alt_pnpn {p : ℕ → ℝ × ℝ} {n : ℕ} (hp : StrictConvexRing p n) (f : Affine2)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hln : l < n)
    (hi : 0 < f.eval (p i)) (hj : f.eval (p j) ≤ 0) (hk : 0 < f.eval (p k))
    (hl : f.eval (p l) ≤ 0) : False := by
  have o1 := hp j k l hjk hkl hln
  have o2 := hp i k l (hij.trans hjk) hkl hln
  have o3 := hp i j l hij (hjk.trans hkl) hln
  have o4 := hp i j k hij hjk (hkl.trans hln)
  have e := four_point_identity f (p i) (p j) (p k) (p l)
  nlinarith [mul_pos o1 hi, mul_pos o3 hk, mul_nonneg o2.le (neg_nonneg.mpr hj),
    mul_nonneg o4.le (neg_nonneg.mpr hl)]

/-- No affine scorer shows `− + − +` on four points in convex cyclic order. -/
theorem no_alt_npnp {p : ℕ → ℝ × ℝ} {n : ℕ} (hp : StrictConvexRing p n) (f : Affine2)
    {i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hln : l < n)
    (hi : f.eval (p i) ≤ 0) (hj : 0 < f.eval (p j)) (hk : f.eval (p k) ≤ 0)
    (hl : 0 < f.eval (p l)) : False := by
  have o1 := hp j k l hjk hkl hln
  have o2 := hp i k l (hij.trans hjk) hkl hln
  have o3 := hp i j l hij (hjk.trans hkl) hln
  have o4 := hp i j k hij hjk (hkl.trans hln)
  have e := four_point_identity f (p i) (p j) (p k) (p l)
  nlinarith [mul_pos o2 hj, mul_pos o4 hl, mul_nonneg o1.le (neg_nonneg.mpr hi),
    mul_nonneg o3.le (neg_nonneg.mpr hk)]

/-! ## 3. Counting correct points -/

/-- `hit s i = 1` iff the score `s` classifies index `i` correctly
(even indices are `+`, odd indices are `−`, prediction `+` iff `0 < s`). -/
def hit (s : ℝ) (i : ℕ) : ℕ :=
  if i % 2 = 0 then (if 0 < s then 1 else 0) else (if 0 < s then 0 else 1)

/-- Number of correctly classified points among indices `0 … n-1`. -/
def correctCount (score : ℕ → ℝ) (n : ℕ) : ℕ := ∑ i ∈ range n, hit (score i) i

theorem hit_le_one (s : ℝ) (i : ℕ) : hit s i ≤ 1 := by
  unfold hit; split_ifs <;> omega

theorem hit_congr {s t : ℝ} (h : 0 < s ↔ 0 < t) (i : ℕ) : hit s i = hit t i := by
  unfold hit; simp only [h]

theorem hit_one_even {s : ℝ} {i : ℕ} (hi : i % 2 = 0) (h : hit s i = 1) : 0 < s := by
  by_contra hs
  unfold hit at h
  simp [hi, hs] at h

theorem hit_one_odd {s : ℝ} {i : ℕ} (hi : i % 2 ≠ 0) (h : hit s i = 1) : s ≤ 0 := by
  by_contra hs
  have hs' : 0 < s := not_le.mp hs
  unfold hit at h
  simp [hi, hs'] at h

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

theorem count_pairs (score : ℕ → ℝ) (m : ℕ) :
    correctCount score (2 * m) =
      ∑ j ∈ range m, (hit (score (2 * j)) (2 * j) + hit (score (2 * j + 1)) (2 * j + 1)) :=
  sum_range_two_mul (fun i => hit (score i) i) m

/-- Pair counting: if at most one pair is fully correct, at most `m + 1` points are correct. -/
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

/-! ## 4. The affine ceiling (upper bound) -/

/-- **Upper bound.** Every affine scorer is correct on at most `m + 1` of the `2m` points. -/
theorem affine_ceiling (m : ℕ) (p : ℕ → ℝ × ℝ) (hp : StrictConvexRing p (2 * m))
    (f : Affine2) : correctCount (fun i => f.eval (p i)) (2 * m) ≤ m + 1 := by
  rw [count_pairs]
  apply pair_count
  · intro j
    have := hit_le_one (f.eval (p (2 * j))) (2 * j)
    have := hit_le_one (f.eval (p (2 * j + 1))) (2 * j + 1)
    omega
  · intro j₁ j₂ h12 h2m g1 g2
    obtain ⟨a1, b1⟩ := full_pair g1
    obtain ⟨a2, b2⟩ := full_pair g2
    exact no_alt_pnpn hp f (by omega : 2 * j₁ < 2 * j₁ + 1) (by omega : 2 * j₁ + 1 < 2 * j₂)
      (by omega : 2 * j₂ < 2 * j₂ + 1) (by omega : 2 * j₂ + 1 < 2 * m) a1 b1 a2 b2

/-! ## 5. Vertex cuts (attainment, and the hidden units of the depth-2 column) -/

/-- The affine map `x ↦ -orient a b x` (the chord through `a` and `b`). -/
def chord (a b : ℝ × ℝ) : Affine2 :=
  ⟨b.2 - a.2, -(b.1 - a.1), (b.1 - a.1) * a.2 - (b.2 - a.2) * a.1⟩

theorem chord_eval (a b x : ℝ × ℝ) : (chord a b).eval x = -orient a b x := by
  unfold chord Affine2.eval orient; ring

/-- The chord through the two neighbours of vertex `2i`; it cuts vertex `2i` off the ring. -/
def vertexCut (p : ℕ → ℝ × ℝ) (m i : ℕ) : Affine2 :=
  if i = 0 then chord (p (2 * m - 1)) (p 1) else chord (p (2 * i - 1)) (p (2 * i + 1))

theorem vertexCut_zero (p : ℕ → ℝ × ℝ) (m : ℕ) :
    vertexCut p m 0 = chord (p (2 * m - 1)) (p 1) := by
  simp [vertexCut]

theorem vertexCut_ne (p : ℕ → ℝ × ℝ) (m : ℕ) {i : ℕ} (h : i ≠ 0) :
    vertexCut p m i = chord (p (2 * i - 1)) (p (2 * i + 1)) := by
  simp [vertexCut, h]

theorem vertexCut_pos {p : ℕ → ℝ × ℝ} {m : ℕ} (hp : StrictConvexRing p (2 * m)) (hm : 2 ≤ m)
    {i : ℕ} (hi : i < m) : 0 < (vertexCut p m i).eval (p (2 * i)) := by
  by_cases h0 : i = 0
  · subst h0
    rw [vertexCut_zero, chord_eval, Nat.mul_zero]
    have key : orient (p (2 * m - 1)) (p 1) (p 0) = -orient (p 0) (p 1) (p (2 * m - 1)) := by
      unfold orient; ring
    have := hp 0 1 (2 * m - 1) (by omega) (by omega) (by omega)
    rw [key]; linarith
  · rw [vertexCut_ne p m h0, chord_eval]
    have key : orient (p (2 * i - 1)) (p (2 * i + 1)) (p (2 * i))
        = -orient (p (2 * i - 1)) (p (2 * i)) (p (2 * i + 1)) := orient_swap _ _ _
    have := hp (2 * i - 1) (2 * i) (2 * i + 1) (by omega) (by omega) (by omega)
    rw [key]; linarith

theorem vertexCut_nonpos {p : ℕ → ℝ × ℝ} {m : ℕ} (hp : StrictConvexRing p (2 * m)) (hm : 2 ≤ m)
    {i q : ℕ} (hi : i < m) (hq : q < 2 * m) (hne : q ≠ 2 * i) :
    (vertexCut p m i).eval (p q) ≤ 0 := by
  by_cases h0 : i = 0
  · subst h0
    rw [vertexCut_zero, chord_eval]
    rcases (show q = 1 ∨ q = 2 * m - 1 ∨ (1 < q ∧ q < 2 * m - 1) by omega) with h | h | h
    · subst h; rw [orient_right_eq]; norm_num
    · subst h; rw [orient_left_eq]; norm_num
    · have key : orient (p (2 * m - 1)) (p 1) (p q) = orient (p 1) (p q) (p (2 * m - 1)) :=
        orient_cycle _ _ _
      have := hp 1 q (2 * m - 1) h.1 h.2 (by omega)
      rw [key]; linarith
  · rw [vertexCut_ne p m h0, chord_eval]
    rcases (show q = 2 * i - 1 ∨ q = 2 * i + 1 ∨ q < 2 * i - 1 ∨ 2 * i + 1 < q by omega)
      with h | h | h | h
    · subst h; rw [orient_left_eq]; norm_num
    · subst h; rw [orient_right_eq]; norm_num
    · have key : orient (p (2 * i - 1)) (p (2 * i + 1)) (p q)
          = orient (p q) (p (2 * i - 1)) (p (2 * i + 1)) := by unfold orient; ring
      have := hp q (2 * i - 1) (2 * i + 1) h (by omega) (by omega)
      rw [key]; linarith
    · have := hp (2 * i - 1) (2 * i + 1) q (by omega) h hq
      linarith

/-- **Lower bound (attainment).** Cutting off vertex `0` is correct on exactly `m + 1` points. -/
theorem affine_attains (m : ℕ) (hm : 2 ≤ m) (p : ℕ → ℝ × ℝ) (hp : StrictConvexRing p (2 * m)) :
    correctCount (fun i => (vertexCut p m 0).eval (p i)) (2 * m) = m + 1 := by
  rw [count_pairs]
  calc ∑ j ∈ range m, _ = ∑ j ∈ range m, (1 + if j = 0 then 1 else 0) := by
        apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        have e1 : (2 * j) % 2 = 0 := by omega
        have e2 : ¬ ((2 * j + 1) % 2 = 0) := by omega
        have hodd : ¬ 0 < (vertexCut p m 0).eval (p (2 * j + 1)) :=
          not_lt.mpr (vertexCut_nonpos hp hm (by omega) (by omega) (by omega))
        by_cases hj0 : j = 0
        · subst hj0
          have hpos := vertexCut_pos hp hm (by omega : 0 < m)
          simp only [Nat.mul_zero, Nat.zero_add] at hpos hodd
          simp [hit, hpos, hodd]
        · have hev : ¬ 0 < (vertexCut p m 0).eval (p (2 * j)) :=
            not_lt.mpr (vertexCut_nonpos hp hm (by omega) (by omega) (by omega))
          simp [hit, e1, hev, hodd, hj0]
    _ = m + 1 := by simp [sum_add_distrib, show 0 < m by omega]

/-- **Exact affine ceiling (Upper = Lower).** For every `m ≥ 2` and every strictly convex
alternating `2m`-ring, the best depth-1 affine accuracy is exactly `1/2 + 1/(2m) < 1`. -/
theorem convex_ring_affine_ceiling_exact (m : ℕ) (hm : 2 ≤ m) (p : ℕ → ℝ × ℝ)
    (hp : StrictConvexRing p (2 * m)) :
    (∀ f : Affine2, correctCount (fun i => f.eval (p i)) (2 * m) ≤ m + 1) ∧
    (∃ f : Affine2, correctCount (fun i => f.eval (p i)) (2 * m) = m + 1) ∧
    (∀ f : Affine2, (correctCount (fun i => f.eval (p i)) (2 * m) : ℝ) / (2 * m)
        ≤ 1 / 2 + 1 / (2 * m)) ∧
    (∃ f : Affine2, (correctCount (fun i => f.eval (p i)) (2 * m) : ℝ) / (2 * m)
        = 1 / 2 + 1 / (2 * m)) ∧
    (1 / 2 + 1 / (2 * (m : ℝ)) < 1) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < 2 * m := by linarith
  have key : (1 / 2 + 1 / (2 * (m : ℝ))) = ((m : ℝ) + 1) / (2 * m) := by
    field_simp
  refine ⟨affine_ceiling m p hp, ⟨vertexCut p m 0, affine_attains m hm p hp⟩, fun f => ?_,
    ⟨vertexCut p m 0, ?_⟩, ?_⟩
  · rw [key]
    have h := affine_ceiling m p hp f
    have h' : (correctCount (fun i => f.eval (p i)) (2 * m) : ℝ) ≤ (m : ℝ) + 1 := by
      exact_mod_cast h
    exact div_le_div_of_nonneg_right h' hpos.le
  · rw [affine_attains m hm p hp, key]; push_cast; ring
  · rw [key, div_lt_one hpos]; linarith

/-! ## 6. V6-M01 conjugate-robe readers are depth-1 on equal-norm rings -/

/-- RMS of a 2-vector with stabiliser `ε` (V6-M01 `rms`, `d = 2`). -/
def rms2 (ε : ℝ) (x : ℝ × ℝ) : ℝ := Real.sqrt ((x.1 ^ 2 + x.2 ^ 2) / 2 + ε)

/-- Weighted RMSNorm on the 2-D port: `x ↦ γ ⊙ x / rms(x)` (V6-M01 `wrms`). -/
def wrms2 (γ : ℝ × ℝ) (ε : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (γ.1 * x.1 / rms2 ε x, γ.2 * x.2 / rms2 ε x)

/-- A conjugate-robe reader: weighted RMSNorm, then a frozen linear robe `G`
(for example the V6-M01 conjugate Householder robe `Γ H_u Γ⁻¹`), then a linear head `w`
and a bias `c`. -/
def robeHead (G : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (w : ℝ × ℝ →ₗ[ℝ] ℝ) (γ : ℝ × ℝ) (ε c : ℝ)
    (x : ℝ × ℝ) : ℝ :=
  w (G (wrms2 γ ε x)) + c

/-- The affine scorer that a robe reader equals on the sphere `rms = ρ`. -/
def robeAffine (G : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (w : ℝ × ℝ →ₗ[ℝ] ℝ) (γ : ℝ × ℝ) (ρ c : ℝ) : Affine2 :=
  ⟨w (G (γ.1 / ρ, 0)), w (G (0, γ.2 / ρ)), c⟩

theorem robeHead_eq_affine (G : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (w : ℝ × ℝ →ₗ[ℝ] ℝ) (γ : ℝ × ℝ)
    (ε c : ℝ) (x : ℝ × ℝ) {ρ : ℝ} (hρ : rms2 ε x = ρ) :
    robeHead G w γ ε c x = (robeAffine G w γ ρ c).eval x := by
  have hx : wrms2 γ ε x = x.1 • ((γ.1 / ρ, 0) : ℝ × ℝ) + x.2 • ((0, γ.2 / ρ) : ℝ × ℝ) := by
    ext <;> simp [wrms2, hρ] <;> ring
  unfold robeHead robeAffine Affine2.eval
  rw [hx]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- **Robe readers are capped too.** On every strictly convex ring whose points have equal norm,
every V6-M01 conjugate-robe reader is correct on at most `m + 1` of the `2m` points. -/
theorem robe_head_ceiling (m : ℕ) (p : ℕ → ℝ × ℝ) (hp : StrictConvexRing p (2 * m)) (R : ℝ)
    (hR : ∀ i, i < 2 * m → (p i).1 ^ 2 + (p i).2 ^ 2 = R)
    (G : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (w : ℝ × ℝ →ₗ[ℝ] ℝ) (γ : ℝ × ℝ) (ε c : ℝ) :
    correctCount (fun i => robeHead G w γ ε c (p i)) (2 * m) ≤ m + 1 := by
  have h : correctCount (fun i => robeHead G w γ ε c (p i)) (2 * m)
      = correctCount (fun i => (robeAffine G w γ (Real.sqrt (R / 2 + ε)) c).eval (p i))
          (2 * m) := by
    unfold correctCount
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [robeHead_eq_affine G w γ ε c (p i) (by unfold rms2; rw [hR i (mem_range.mp hi)])]
  rw [h]
  exact affine_ceiling m p hp _

/-! ## 7. Depth-2 revocable micro-columns -/

def relu (z : ℝ) : ℝ := max z 0

theorem relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_right _ _

/-- A depth-2 column: `width` hidden units (affine pre-activations), ReLU, then a linear head. -/
structure Depth2Column where
  width : ℕ
  unit : ℕ → Affine2
  head : ℕ → ℝ
  bias : ℝ

namespace Depth2Column

def eval (N : Depth2Column) (x : ℝ × ℝ) : ℝ :=
  (∑ r ∈ range N.width, N.head r * relu ((N.unit r).eval x)) + N.bias

/-- GroupSort-2 on a pair, as `(lo, hi)` (engine `groupsort2`). -/
def groupSort2 (a b : ℝ) : ℝ × ℝ := (min a b, max a b)

/-- Paired-ReLU `(relu z, relu (-z))` (engine `paired_relu`). -/
def pairedRelu (z : ℝ) : ℝ × ℝ := (max z 0, max (-z) 0)

/-- The same column with GroupSort-2 on the channel pairs `(z_r, 0)`, reading the `hi` channel. -/
def evalGroupSort (N : Depth2Column) (x : ℝ × ℝ) : ℝ :=
  (∑ r ∈ range N.width, N.head r * (groupSort2 ((N.unit r).eval x) 0).2) + N.bias

/-- The same column with Paired-ReLU channels and head weights `(head r, negHead r)`. -/
def evalPaired (N : Depth2Column) (negHead : ℕ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (∑ r ∈ range N.width, (N.head r * (pairedRelu ((N.unit r).eval x)).1
      + negHead r * (pairedRelu ((N.unit r).eval x)).2)) + N.bias

theorem evalGroupSort_eq (N : Depth2Column) (x : ℝ × ℝ) : N.evalGroupSort x = N.eval x := rfl

theorem evalPaired_eq (N : Depth2Column) (x : ℝ × ℝ) : N.evalPaired (fun _ => 0) x = N.eval x := by
  simp [evalPaired, eval, pairedRelu, relu]

end Depth2Column

/-- The width-`m` vertex-cut column: unit `i` fires exactly at vertex `2i`, with value `1`. -/
def ringColumn (p : ℕ → ℝ × ℝ) (m : ℕ) : Depth2Column where
  width := m
  unit := fun i => (vertexCut p m i).smul (1 / (vertexCut p m i).eval (p (2 * i)))
  head := fun _ => 2
  bias := -1

theorem ringColumn_unit {p : ℕ → ℝ × ℝ} {m : ℕ} (hp : StrictConvexRing p (2 * m)) (hm : 2 ≤ m)
    {i q : ℕ} (hi : i < m) (hq : q < 2 * m) :
    relu (((ringColumn p m).unit i).eval (p q)) = if q = 2 * i then 1 else 0 := by
  have hv := vertexCut_pos hp hm hi
  simp only [ringColumn, Affine2.eval_smul]
  split_ifs with h
  · subst h
    rw [one_div, inv_mul_cancel₀ hv.ne']
    unfold relu; norm_num
  · have hn := vertexCut_nonpos hp hm hi hq h
    have hle : 1 / (vertexCut p m i).eval (p (2 * i)) * (vertexCut p m i).eval (p q) ≤ 0 := by
      nlinarith [mul_nonneg (div_pos one_pos hv).le (neg_nonneg.mpr hn)]
    unfold relu; exact max_eq_right hle

theorem ringColumn_eval {p : ℕ → ℝ × ℝ} {m : ℕ} (hp : StrictConvexRing p (2 * m)) (hm : 2 ≤ m)
    {q : ℕ} (hq : q < 2 * m) :
    (ringColumn p m).eval (p q) = if q % 2 = 0 then 1 else -1 := by
  unfold Depth2Column.eval
  have hsum : ∑ r ∈ range (ringColumn p m).width,
      (ringColumn p m).head r * relu (((ringColumn p m).unit r).eval (p q))
      = ∑ r ∈ range m, (2 : ℝ) * (if q = 2 * r then 1 else 0) := by
    apply sum_congr rfl
    intro r hr
    rw [ringColumn_unit hp hm (mem_range.mp hr) hq]
    rfl
  rw [hsum]
  have hb : (ringColumn p m).bias = -1 := rfl
  rw [hb]
  split_ifs with hpar
  · obtain ⟨i0, rfl⟩ : ∃ i0, q = 2 * i0 := ⟨q / 2, by omega⟩
    rw [sum_eq_single i0]
    · norm_num
    · intro b _ hb'
      have : 2 * i0 ≠ 2 * b := by omega
      simp [this]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [sum_eq_zero]
    · norm_num
    · intro i _
      have : q ≠ 2 * i := by omega
      simp [this]

theorem hit_of_label (q : ℕ) : hit (if q % 2 = 0 then 1 else -1) q = 1 := by
  unfold hit; split_ifs <;> norm_num at *

/-- **Depth-2 separation with exact margin.** For every `m ≥ 2` and every strictly convex
alternating `2m`-ring, a depth-2 column of width `m` outputs exactly `+1` on every positive and
`−1` on every negative point (margin `1`, accuracy `2m / 2m`). The GroupSort-2 and Paired-ReLU
columns with the same weights compute the same outputs. -/
theorem depth2_width_m_ring_exact_margin (m : ℕ) (hm : 2 ≤ m) (p : ℕ → ℝ × ℝ)
    (hp : StrictConvexRing p (2 * m)) :
    ∃ N : Depth2Column, N.width = m ∧
      (∀ q, q < 2 * m → N.eval (p q) = if q % 2 = 0 then 1 else -1) ∧
      (∀ q, q < 2 * m → N.evalGroupSort (p q) = N.eval (p q) ∧
        N.evalPaired (fun _ => 0) (p q) = N.eval (p q)) ∧
      correctCount (fun q => N.eval (p q)) (2 * m) = 2 * m := by
  refine ⟨ringColumn p m, rfl, fun q hq => ringColumn_eval hp hm hq,
    fun q _ => ⟨Depth2Column.evalGroupSort_eq _ _, Depth2Column.evalPaired_eq _ _⟩, ?_⟩
  unfold correctCount
  rw [sum_congr rfl (g := fun _ => 1)]
  · simp
  · intro q hq
    dsimp only
    rw [ringColumn_eval hp hm (mem_range.mp hq), hit_of_label]

/-! ## 8. Width lower bounds -/

theorem relu_threshold (a b t : ℝ) (h1 : ¬ (0 < a ∧ 0 < b)) (h2 : ¬ (a < 0 ∧ b ≤ 0)) :
    (0 < a * relu t + b ↔ 0 < a * t + b) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [relu, max_eq_right ht, mul_zero, zero_add]
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have hb : 0 < b := by
        by_contra hb; exact h2 ⟨ha, not_lt.mp hb⟩
      constructor <;> intro _ <;> nlinarith
    · subst ha; simp
    · have hb : b ≤ 0 := by
        by_contra hb; exact h1 ⟨ha, not_le.mp hb⟩
      constructor <;> intro h <;> nlinarith
  · rw [relu, max_eq_left ht.le]

/-- A column of width at most one is sign-equivalent to an affine scorer. -/
theorem narrow_column_is_affine (N : Depth2Column) (hw : N.width ≤ 1) :
    ∃ g : Affine2, ∀ x, (0 < N.eval x ↔ 0 < g.eval x) := by
  rcases (show N.width = 0 ∨ N.width = 1 by omega) with h0 | h1
  · refine ⟨⟨0, 0, N.bias⟩, fun x => ?_⟩
    simp [Depth2Column.eval, h0, Affine2.eval]
  · have he : ∀ x, N.eval x = N.head 0 * relu ((N.unit 0).eval x) + N.bias := by
      intro x; simp [Depth2Column.eval, h1]
    by_cases hA : 0 < N.head 0 ∧ 0 < N.bias
    · refine ⟨⟨0, 0, 1⟩, fun x => ?_⟩
      have hg : (⟨0, 0, 1⟩ : Affine2).eval x = 1 := by simp [Affine2.eval]
      rw [he, hg]
      have h0 := mul_nonneg hA.1.le (relu_nonneg ((N.unit 0).eval x))
      constructor <;> intro _ <;> linarith [hA.2]
    by_cases hB : N.head 0 < 0 ∧ N.bias ≤ 0
    · refine ⟨⟨0, 0, 0⟩, fun x => ?_⟩
      have hg : (⟨0, 0, 0⟩ : Affine2).eval x = 0 := by simp [Affine2.eval]
      rw [he, hg]
      have h0 := mul_nonneg (neg_nonneg.mpr hB.1.le) (relu_nonneg ((N.unit 0).eval x))
      constructor <;> intro h <;> linarith [hB.2]
    · refine ⟨⟨N.head 0 * (N.unit 0).w1, N.head 0 * (N.unit 0).w2,
        N.head 0 * (N.unit 0).c + N.bias⟩, fun x => ?_⟩
      have hg : (⟨N.head 0 * (N.unit 0).w1, N.head 0 * (N.unit 0).w2,
          N.head 0 * (N.unit 0).c + N.bias⟩ : Affine2).eval x
          = N.head 0 * (N.unit 0).eval x + N.bias := by
        simp only [Affine2.eval]; ring
      rw [he, relu_threshold _ _ _ hA hB, hg]

/-- **Width-1 obstruction.** A column of width `≤ 1` is capped at the affine ceiling `m + 1`,
so it fails on every strictly convex alternating ring with `m ≥ 2`. -/
theorem width_one_fails (m : ℕ) (hm : 2 ≤ m) (p : ℕ → ℝ × ℝ) (hp : StrictConvexRing p (2 * m))
    (N : Depth2Column) (hw : N.width ≤ 1) :
    correctCount (fun q => N.eval (p q)) (2 * m) ≤ m + 1 ∧ m + 1 < 2 * m := by
  obtain ⟨g, hg⟩ := narrow_column_is_affine N hw
  refine ⟨?_, by omega⟩
  have : correctCount (fun q => N.eval (p q)) (2 * m)
      = correctCount (fun q => g.eval (p q)) (2 * m) := by
    unfold correctCount
    apply sum_congr rfl
    intro q _
    exact hit_congr (hg (p q)) q
  rw [this]
  exact affine_ceiling m p hp g

/-- The affine map that a column equals wherever its activation pattern equals that at `q₀`. -/
def Depth2Column.frozenAffine (N : Depth2Column) (p : ℕ → ℝ × ℝ) (q₀ : ℕ) : Affine2 :=
  ⟨∑ r ∈ range N.width, (if 0 < (N.unit r).eval (p q₀) then N.head r * (N.unit r).w1 else 0),
   ∑ r ∈ range N.width, (if 0 < (N.unit r).eval (p q₀) then N.head r * (N.unit r).w2 else 0),
   (∑ r ∈ range N.width, (if 0 < (N.unit r).eval (p q₀) then N.head r * (N.unit r).c else 0))
     + N.bias⟩

theorem frozenAffine_eval (N : Depth2Column) (p : ℕ → ℝ × ℝ) (q₀ q : ℕ)
    (hsame : ∀ r, r < N.width → (0 < (N.unit r).eval (p q) ↔ 0 < (N.unit r).eval (p q₀))) :
    N.eval (p q) = (N.frozenAffine p q₀).eval (p q) := by
  unfold Depth2Column.eval Depth2Column.frozenAffine Affine2.eval
  simp only [sum_mul]
  rw [show ∀ (u v w b : ℝ), u + v + (w + b) = (u + v + w) + b from fun _ _ _ _ => by ring,
    ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro r hr
  have hs := hsame r (mem_range.mp hr)
  by_cases h0 : 0 < (N.unit r).eval (p q₀)
  · have hq : 0 < (N.unit r).eval (p q) := hs.mpr h0
    unfold Affine2.eval at h0 hq
    simp only [h0, ↓reduceIte]
    rw [relu, max_eq_left hq.le]
    ring
  · have hq : (N.unit r).eval (p q) ≤ 0 := not_lt.mp (fun h => h0 (hs.mp h))
    unfold Affine2.eval at h0 hq
    simp only [h0, ↓reduceIte]
    rw [relu, max_eq_right hq]
    ring

/-- In every window of four consecutive vertices some hidden unit changes activity,
if the column classifies the window correctly. -/
theorem window_has_change {p : ℕ → ℝ × ℝ} {n : ℕ} (hp : StrictConvexRing p n) (N : Depth2Column)
    (hall : ∀ q, q < n → hit (N.eval (p q)) q = 1) {t : ℕ} (ht : 3 * t + 3 < n) :
    ∃ r, r < N.width ∧ ∃ e, e < 3 ∧
      ¬ (0 < (N.unit r).eval (p (3 * t + e)) ↔ 0 < (N.unit r).eval (p (3 * t + e + 1))) := by
  by_contra hno
  push Not at hno
  have h01 : ∀ r, r < N.width →
      (0 < (N.unit r).eval (p (3 * t)) ↔ 0 < (N.unit r).eval (p (3 * t + 1))) :=
    fun r hr => hno r hr 0 (by norm_num)
  have h12 : ∀ r, r < N.width →
      (0 < (N.unit r).eval (p (3 * t + 1)) ↔ 0 < (N.unit r).eval (p (3 * t + 2))) :=
    fun r hr => hno r hr 1 (by norm_num)
  have h23 : ∀ r, r < N.width →
      (0 < (N.unit r).eval (p (3 * t + 2)) ↔ 0 < (N.unit r).eval (p (3 * t + 3))) :=
    fun r hr => hno r hr 2 (by norm_num)
  have e0 := frozenAffine_eval N p (3 * t) (3 * t) (fun _ _ => Iff.rfl)
  have e1 := frozenAffine_eval N p (3 * t) (3 * t + 1) (fun r hr => (h01 r hr).symm)
  have e2 := frozenAffine_eval N p (3 * t) (3 * t + 2)
    (fun r hr => ((h01 r hr).trans (h12 r hr)).symm)
  have e3 := frozenAffine_eval N p (3 * t) (3 * t + 3)
    (fun r hr => (((h01 r hr).trans (h12 r hr)).trans (h23 r hr)).symm)
  have a0 := hall (3 * t) (by omega)
  have a1 := hall (3 * t + 1) (by omega)
  have a2 := hall (3 * t + 2) (by omega)
  have a3 := hall (3 * t + 3) (by omega)
  rw [e0] at a0; rw [e1] at a1; rw [e2] at a2; rw [e3] at a3
  by_cases hpar : (3 * t) % 2 = 0
  · exact no_alt_pnpn hp _ (by omega : 3 * t < 3 * t + 1) (by omega : 3 * t + 1 < 3 * t + 2)
      (by omega : 3 * t + 2 < 3 * t + 3) ht
      (hit_one_even hpar a0) (hit_one_odd (by omega) a1)
      (hit_one_even (by omega) a2) (hit_one_odd (by omega) a3)
  · exact no_alt_npnp hp _ (by omega : 3 * t < 3 * t + 1) (by omega : 3 * t + 1 < 3 * t + 2)
      (by omega : 3 * t + 2 < 3 * t + 3) ht
      (hit_one_odd hpar a0) (hit_one_even (by omega) a1)
      (hit_one_odd (by omega) a2) (hit_one_even (by omega) a3)

/-- "Unit `z` changes activity inside window `t`." -/
def ChangesIn (p : ℕ → ℝ × ℝ) (z : Affine2) (t : ℕ) : Prop :=
  ∃ e, e < 3 ∧ ¬ (0 < z.eval (p (3 * t + e)) ↔ 0 < z.eval (p (3 * t + e + 1)))

/-- One hidden unit changes activity in at most two windows: three changes would give an
alternating 4-point pattern of a single affine map. -/
theorem unit_three_windows_false {p : ℕ → ℝ × ℝ} {n : ℕ} (hp : StrictConvexRing p n)
    (z : Affine2) {t₁ t₂ t₃ : ℕ} (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h3 : 3 * t₃ + 3 < n)
    (c1 : ChangesIn p z t₁) (c2 : ChangesIn p z t₂) (c3 : ChangesIn p z t₃) : False := by
  obtain ⟨e1, he1, d1⟩ := c1
  obtain ⟨e2, he2, d2⟩ := c2
  obtain ⟨e3, he3, d3⟩ := c3
  by_cases A : 0 < z.eval (p (3 * t₁ + e1))
  · have B1 : ¬ 0 < z.eval (p (3 * t₁ + e1 + 1)) := fun h => d1 ⟨fun _ => h, fun _ => A⟩
    obtain ⟨k, hk1, hk2, hkA⟩ : ∃ k, 3 * t₂ + e2 ≤ k ∧ k ≤ 3 * t₂ + e2 + 1 ∧ 0 < z.eval (p k) := by
      by_cases h : 0 < z.eval (p (3 * t₂ + e2))
      · exact ⟨_, le_refl _, by omega, h⟩
      · refine ⟨3 * t₂ + e2 + 1, by omega, le_refl _, ?_⟩
        by_contra h'
        exact d2 ⟨fun h0 => absurd h0 h, fun h1 => absurd h1 h'⟩
    obtain ⟨l, hl1, hl2, hlB⟩ :
        ∃ l, 3 * t₃ + e3 ≤ l ∧ l ≤ 3 * t₃ + e3 + 1 ∧ ¬ 0 < z.eval (p l) := by
      by_cases h : 0 < z.eval (p (3 * t₃ + e3))
      · refine ⟨3 * t₃ + e3 + 1, by omega, le_refl _, ?_⟩
        intro h'
        exact d3 ⟨fun _ => h', fun _ => h⟩
      · exact ⟨_, le_refl _, by omega, h⟩
    have hjk : 3 * t₁ + e1 + 1 < k := by
      rcases Nat.lt_or_ge (3 * t₁ + e1 + 1) k with h | h
      · exact h
      · have hk : k = 3 * t₁ + e1 + 1 := by omega
        subst hk; exact absurd hkA B1
    have hkl : k < l := by
      rcases Nat.lt_or_ge k l with h | h
      · exact h
      · have hk : l = k := by omega
        subst hk; exact absurd hkA hlB
    exact no_alt_pnpn hp z (by omega : 3 * t₁ + e1 < 3 * t₁ + e1 + 1) hjk hkl (by omega)
      A (not_lt.mp B1) hkA (not_lt.mp hlB)
  · have B1 : 0 < z.eval (p (3 * t₁ + e1 + 1)) := by
      by_contra h
      exact d1 ⟨fun h0 => absurd h0 A, fun h1 => absurd h1 h⟩
    obtain ⟨k, hk1, hk2, hkA⟩ :
        ∃ k, 3 * t₂ + e2 ≤ k ∧ k ≤ 3 * t₂ + e2 + 1 ∧ ¬ 0 < z.eval (p k) := by
      by_cases h : 0 < z.eval (p (3 * t₂ + e2))
      · refine ⟨3 * t₂ + e2 + 1, by omega, le_refl _, ?_⟩
        intro h'
        exact d2 ⟨fun _ => h', fun _ => h⟩
      · exact ⟨_, le_refl _, by omega, h⟩
    obtain ⟨l, hl1, hl2, hlB⟩ : ∃ l, 3 * t₃ + e3 ≤ l ∧ l ≤ 3 * t₃ + e3 + 1 ∧ 0 < z.eval (p l) := by
      by_cases h : 0 < z.eval (p (3 * t₃ + e3))
      · exact ⟨_, le_refl _, by omega, h⟩
      · refine ⟨3 * t₃ + e3 + 1, by omega, le_refl _, ?_⟩
        by_contra h'
        exact d3 ⟨fun h0 => absurd h0 h, fun h1 => absurd h1 h'⟩
    have hjk : 3 * t₁ + e1 + 1 < k := by
      rcases Nat.lt_or_ge (3 * t₁ + e1 + 1) k with h | h
      · exact h
      · have hk : k = 3 * t₁ + e1 + 1 := by omega
        subst hk; exact absurd B1 hkA
    have hkl : k < l := by
      rcases Nat.lt_or_ge k l with h | h
      · exact h
      · have hk : l = k := by omega
        subst hk; exact absurd hlB hkA
    exact no_alt_npnp hp z (by omega : 3 * t₁ + e1 < 3 * t₁ + e1 + 1) hjk hkl (by omega)
      (not_lt.mp A) B1 (not_lt.mp hkA) hlB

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

/-- **Width lower bound (proved).** Any depth-2 ReLU column that classifies all `2m` points of a
strictly convex alternating ring correctly has width `≥ 2` and `⌊(2m-1)/3⌋ ≤ 2 · width`. -/
theorem depth2_width_lower_bound (m : ℕ) (hm : 2 ≤ m) (p : ℕ → ℝ × ℝ)
    (hp : StrictConvexRing p (2 * m)) (N : Depth2Column)
    (hall : ∀ q, q < 2 * m → hit (N.eval (p q)) q = 1) :
    2 ≤ N.width ∧ (2 * m - 1) / 3 ≤ 2 * N.width := by
  classical
  have hcount : correctCount (fun q => N.eval (p q)) (2 * m) = 2 * m := by
    unfold correctCount
    rw [sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro q hq; exact hall q (mem_range.mp hq)
  refine ⟨?_, ?_⟩
  · by_contra hw
    have := (width_one_fails m hm p hp N (by omega)).1
    omega
  · set W := (2 * m - 1) / 3 with hW
    let S : ℕ → Finset ℕ := fun r => (range W).filter (fun t => ChangesIn p (N.unit r) t)
    have hS : ∀ r, (S r).card ≤ 2 := by
      intro r
      by_contra hc
      push Not at hc
      rw [Finset.two_lt_card] at hc
      obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := hc
      simp only [S, mem_filter, mem_range] at ha hb hc'
      exact no_three (C := fun t => t < W ∧ ChangesIn p (N.unit r) t)
        (fun x y z hxy hyz cx cy cz =>
          unit_three_windows_false hp (N.unit r) hxy hyz (by omega) cx.2 cy.2 cz.2)
        hab hac hbc ha hb hc'
    have hsub : range W ⊆ (range N.width).biUnion S := by
      intro t ht
      have htW := mem_range.mp ht
      obtain ⟨r, hr, e, he, hd⟩ := window_has_change hp N hall (show 3 * t + 3 < 2 * m by omega)
      rw [mem_biUnion]
      exact ⟨r, mem_range.mpr hr, mem_filter.mpr ⟨ht, e, he, hd⟩⟩
    calc W = (range W).card := (card_range W).symm
      _ ≤ ((range N.width).biUnion S).card := card_le_card hsub
      _ ≤ ∑ r ∈ range N.width, (S r).card := card_biUnion_le
      _ ≤ ∑ _r ∈ range N.width, 2 := sum_le_sum (fun r _ => hS r)
      _ = 2 * N.width := by simp [mul_comm]

/-! ## 9. Additive pooling: `k!` order invariance and Hot == Cold excision -/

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

theorem list_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem column_as_bank (N : Depth2Column) (x : ℝ × ℝ) :
    N.eval x = bankEval ((List.range N.width).map (fun r => (N.unit r, N.head r))) N.bias x := by
  unfold Depth2Column.eval bankEval
  rw [List.map_map]
  congr 1

/-! ## 10. Witnesses and countermodels -/

/-- Rational parametrisation of the unit circle. -/
def circ (t : ℝ) : ℝ × ℝ := ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))

/-- The equal-norm ring `circ 0, circ 1, circ 2, …` on the unit circle. -/
def circleRing (i : ℕ) : ℝ × ℝ := circ (i : ℝ)

theorem orient_circ (a b c : ℝ) :
    orient (circ a) (circ b) (circ c)
      = 4 * (b - a) * (c - a) * (c - b) / ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) := by
  have ha : (1 + a ^ 2) ≠ 0 := by positivity
  have hb : (1 + b ^ 2) ≠ 0 := by positivity
  have hc : (1 + c ^ 2) ≠ 0 := by positivity
  unfold orient circ
  field_simp
  ring

theorem circ_norm (t : ℝ) : (circ t).1 ^ 2 + (circ t).2 ^ 2 = 1 := by
  have : (1 + t ^ 2) ≠ 0 := by positivity
  unfold circ
  field_simp
  ring

theorem circleRing_convex (n : ℕ) : StrictConvexRing circleRing n := by
  intro i j k hij hjk _
  unfold circleRing
  rw [orient_circ]
  have h1 : (i : ℝ) < j := by exact_mod_cast hij
  have h2 : (j : ℝ) < k := by exact_mod_cast hjk
  apply div_pos
  · have := mul_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr (h1.trans h2))) (sub_pos.mpr h2)
    linarith
  · positivity

/-- **Witness family (every `m`).** The rational-circle ring is strictly convex and equal-norm;
on it the affine ceiling is exactly `m + 1`, every conjugate-robe reader is capped at `m + 1`, and a
width-`m` depth-2 column separates all `2m` points with exact margin `1`. -/
theorem circle_ring_witness (m : ℕ) (hm : 2 ≤ m) :
    StrictConvexRing circleRing (2 * m) ∧
    (∀ i, (circleRing i).1 ^ 2 + (circleRing i).2 ^ 2 = 1) ∧
    (∀ f : Affine2, correctCount (fun i => f.eval (circleRing i)) (2 * m) ≤ m + 1) ∧
    (∃ f : Affine2, correctCount (fun i => f.eval (circleRing i)) (2 * m) = m + 1) ∧
    (∀ (G : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (w : ℝ × ℝ →ₗ[ℝ] ℝ) (γ : ℝ × ℝ) (ε c : ℝ),
      correctCount (fun i => robeHead G w γ ε c (circleRing i)) (2 * m) ≤ m + 1) ∧
    (∃ N : Depth2Column, N.width = m ∧
      ∀ q, q < 2 * m → N.eval (circleRing q) = if q % 2 = 0 then 1 else -1) := by
  have hp := circleRing_convex (2 * m)
  obtain ⟨hup, hlo, -⟩ := convex_ring_affine_ceiling_exact m hm circleRing hp
  obtain ⟨N, hN, hev, -⟩ := depth2_width_m_ring_exact_margin m hm circleRing hp
  exact ⟨hp, fun i => circ_norm _, hup, hlo,
    fun G w γ ε c => robe_head_ceiling m circleRing hp 1 (fun i _ => circ_norm _) G w γ ε c,
    ⟨N, hN, hev⟩⟩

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

/-- The width-4 column on the 12-ring (`m = 6`, so `4 < m - 1 = 5`). -/
def ring12W4 : Depth2Column where
  width := 4
  unit := fun r => [(⟨0, -1, 3⟩ : Affine2), ⟨-1, 0, 0⟩, ⟨0, -1, -3⟩, ⟨-3, -5, 30⟩].getD r ⟨0, 0, 0⟩
  head := fun r => [(10 : ℝ), 12, 12, -2].getD r 0
  bias := 5

def ring12W4Vals : List ℝ := [5, -1, 3, -5, 3, -1, 5, -1, 5, -1, 5, -1]

theorem ring12W4_eval : ∀ q, q < 12 → ring12W4.eval (ring12 q) = ring12W4Vals.getD q 0 := by
  intro q hq
  interval_cases q <;>
    norm_num [ring12W4, Depth2Column.eval, Finset.sum_range_succ, relu, ring12, ring12Z,
      ring12W4Vals, Affine2.eval, max_def]

/-- **Obstruction to the claim "width `< m - 1` fails".** On the strictly convex 12-ring
(`m = 6`) an explicit depth-2 ReLU column of width `4 < m - 1 = 5` separates all 12 points with
margin `≥ 1`. The proved bound `⌊(2m-1)/3⌋ ≤ 2 · width` (here: `width ≥ 2`) is what survives. -/
theorem width_m_minus_one_claim_refuted :
    StrictConvexRing ring12 (2 * 6) ∧
    ∃ N : Depth2Column, N.width = 4 ∧ N.width < 6 - 1 ∧
      (∀ q, q < 12 → 1 ≤ (if q % 2 = 0 then (1 : ℝ) else -1) * N.eval (ring12 q)) ∧
      (∀ q, q < 12 → hit (N.eval (ring12 q)) q = 1) := by
  refine ⟨ring12_convex, ring12W4, rfl, by decide, fun q hq => ?_, fun q hq => ?_⟩
  · rw [ring12W4_eval q hq]
    interval_cases q <;> norm_num [ring12W4Vals]
  · rw [ring12W4_eval q hq]
    interval_cases q <;> norm_num [ring12W4Vals, hit]

/-- The vertex-cut affine scorer `2x - 9` on the 12-ring. -/
def ring12Cut : Affine2 := ⟨2, 0, -9⟩

theorem ring12Cut_count : correctCount (fun i => ring12Cut.eval (ring12 i)) 12 = 7 := by
  norm_num [correctCount, Finset.sum_range_succ, hit, ring12, ring12Z, ring12Cut, Affine2.eval]

/-- **Concrete witness (`m = 6`).** The lattice 12-ring is strictly convex with all norms `5`.
Every affine scorer and every conjugate-robe reader is correct on at most 7/12 points, `2x - 9`
attains 7/12, a width-6 depth-2 column scores exactly `±1`, and a width-4 one has margin `≥ 1`. -/
theorem ring12_concrete_witness :
    StrictConvexRing ring12 12 ∧
    (∀ i, i < 12 → (ring12 i).1 ^ 2 + (ring12 i).2 ^ 2 = 25) ∧
    (∀ f : Affine2, correctCount (fun i => f.eval (ring12 i)) 12 ≤ 7) ∧
    correctCount (fun i => ring12Cut.eval (ring12 i)) 12 = 7 ∧
    (∀ (G : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (w : ℝ × ℝ →ₗ[ℝ] ℝ) (γ : ℝ × ℝ) (ε c : ℝ),
      correctCount (fun i => robeHead G w γ ε c (ring12 i)) 12 ≤ 7) ∧
    (∃ N : Depth2Column, N.width = 6 ∧
      ∀ q, q < 12 → N.eval (ring12 q) = if q % 2 = 0 then 1 else -1) ∧
    (∃ N : Depth2Column, N.width = 4 ∧
      ∀ q, q < 12 → 1 ≤ (if q % 2 = 0 then (1 : ℝ) else -1) * N.eval (ring12 q)) := by
  have hp : StrictConvexRing ring12 (2 * 6) := ring12_convex
  obtain ⟨N, hN, hev, -⟩ := depth2_width_m_ring_exact_margin 6 (by norm_num) ring12 hp
  obtain ⟨-, N4, hN4, -, hm4, -⟩ := width_m_minus_one_claim_refuted
  exact ⟨ring12_convex, ring12_norm, fun f => affine_ceiling 6 ring12 hp f, ring12Cut_count,
    fun G w γ ε c => robe_head_ceiling 6 ring12 hp 25 ring12_norm G w γ ε c,
    ⟨N, hN, hev⟩, ⟨N4, hN4, hm4⟩⟩

/-- A zig-zag (non-convex) alternating ring. -/
def zigzag (i : ℕ) : ℝ × ℝ := ((i : ℝ), if i % 2 = 0 then 1 else -1)

/-- The affine scorer `y`. -/
def yScorer : Affine2 := ⟨0, 1, 0⟩

/-- **Countermodel: strict convexity is necessary.** On the zig-zag ring the affine scorer `y`
is correct on all `2m` points, beating `m + 1`; the ring is not strictly convex. -/
theorem convexity_hypothesis_necessary (m : ℕ) (hm : 2 ≤ m) :
    ¬ StrictConvexRing zigzag (2 * m) ∧
    correctCount (fun i => yScorer.eval (zigzag i)) (2 * m) = 2 * m ∧ m + 1 < 2 * m := by
  refine ⟨fun h => ?_, ?_, by omega⟩
  · have := h 1 2 3 (by norm_num) (by norm_num) (by omega)
    norm_num [orient, zigzag] at this
  · unfold correctCount
    rw [sum_congr rfl (g := fun _ => 1)]
    · simp
    · intro i _
      by_cases hi : i % 2 = 0
      · simp [hit, hi, yScorer, Affine2.eval, zigzag]
      · simp [hit, hi, yScorer, Affine2.eval, zigzag]

end V7M03

end

#print axioms V7M03.four_point_identity
#print axioms V7M03.affine_ceiling
#print axioms V7M03.affine_attains
#print axioms V7M03.convex_ring_affine_ceiling_exact
#print axioms V7M03.robe_head_ceiling
#print axioms V7M03.depth2_width_m_ring_exact_margin
#print axioms V7M03.width_one_fails
#print axioms V7M03.depth2_width_lower_bound
#print axioms V7M03.width_m_minus_one_claim_refuted
#print axioms V7M03.ring12_concrete_witness
#print axioms V7M03.circle_ring_witness
#print axioms V7M03.convexity_hypothesis_necessary
#print axioms V7M03.bank_perm_invariant
#print axioms V7M03.bank_hot_eq_cold
