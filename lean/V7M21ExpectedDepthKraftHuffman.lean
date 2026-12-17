/-
V7-M21 (Stage-2 miner, Wall W4): prior-weighted expected active probe depth minimax,
the Kraft / Shannon / threshold-realizer sandwich.

Setting. An `m`-way overlapping cluster of candidates `i : ι` carries a prior `pr`.
An adaptive binary probe tree `T` routes a candidate with probe signature `sig i` to a
leaf after `T.pathLen (sig i)` probes. The prior-weighted expected active depth is

  `expDepth pr T sig = ∑ i, pr i * T.pathLen (sig i)`.

Results (all kernel-checked, standard axioms only):
* `kraft_inequality_probe_tree`: an identifying tree satisfies `∑ 2^(-depth i) ≤ 1`.
* `shannon_entropy_expected_depth_lower`: `H₂(pr) ≤ expDepth pr T sig` for EVERY
  identifying tree (Gibbs inequality on top of Kraft).
* `kraft_realizer` / `kraft_iff_threshold_realizable`: conversely every length profile
  obeying Kraft is realised EXACTLY by a pruned bisection tree of threshold probes
  `t ≤ code i` on an aligned (canonical) code assignment.
* `threshold_tree_expected_depth_upper`: the Shannon lengths `⌈log₂ (1/pr i)⌉` give a
  threshold tree with `expDepth < H₂(pr) + 1`.
* `dyadic_upper_eq_lower`: for dyadic priors the realizer attains `expDepth = H₂(pr)`.
* Obstructions: identification cannot be dropped (`entropy_bound_needs_identification`),
  and the `+1` slack cannot be dropped (`plus_one_slack_necessary`: a skewed two-way
  prior has `H₂ ≤ 12/1024` while every identifying tree pays `expDepth ≥ 1`).

Relation to the v6.0.0 baseline and the Stage-1 scouts: the scouts proved the
worst-case minimax `clog2 m` (`identify_card`, `minimax_exact`); this module is the
prior-weighted (average-case) refinement and does not re-prove the worst case.
-/
import Mathlib

set_option autoImplicit false

namespace V7M21

open Finset

/-! ## A. Adaptive binary probe trees -/

/-- An adaptive binary probe tree over probes `P`, emitting a candidate label in `ι`. -/
inductive ProbeTree (P : Type) (ι : Type) where
  | leaf (out : Option ι)
  | node (p : P) (no yes : ProbeTree P ι)

namespace ProbeTree

variable {P ι : Type}

/-- Run the tree on a response function. -/
def eval : ProbeTree P ι → (P → Bool) → Option ι
  | .leaf o, _ => o
  | .node p no yes, r => if r p then yes.eval r else no.eval r

/-- Number of probes spent on the root-to-leaf path followed by response `r`. -/
def pathLen : ProbeTree P ι → (P → Bool) → ℕ
  | .leaf _, _ => 0
  | .node p no yes, r => (if r p then yes.pathLen r else no.pathLen r) + 1

end ProbeTree

/-- Threshold probe on a version code: probe `t` asks "is the code at least `t`?". -/
def thr (c : ℕ) : ℕ → Bool := fun t => decide (t ≤ c)

/-! ## B. Kraft weights and the Kraft inequality -/

/-- Kraft weight `2^(-n)`. -/
noncomputable def kw (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

theorem kw_pos (n : ℕ) : 0 < kw n := by unfold kw; positivity

theorem kw_zero : kw 0 = 1 := by simp [kw]

theorem kw_succ (n : ℕ) : kw (n + 1) = kw n / 2 := by
  unfold kw; rw [pow_succ, mul_inv]; ring

theorem log_kw (n : ℕ) : Real.log (kw n) = -((n : ℝ) * Real.log 2) := by
  unfold kw; rw [Real.log_inv, Real.log_pow]

/-- **[KRAFT]** For every finite set `s` of candidates identified by `T`, the Kraft sum
of their path lengths is at most one. -/
theorem kraft_inequality_probe_tree {P ι : Type} [DecidableEq ι] (T : ProbeTree P ι)
    (sig : ι → P → Bool) :
    ∀ s : Finset ι, (∀ i ∈ s, T.eval (sig i) = some i) →
      ∑ i ∈ s, kw (T.pathLen (sig i)) ≤ 1 := by
  induction T with
  | leaf o =>
    intro s h
    cases o with
    | none =>
      rcases s.eq_empty_or_nonempty with hs | ⟨i, hi⟩
      · simp [hs]
      · have := h i hi
        simp [ProbeTree.eval] at this
    | some k =>
      have hs : s ⊆ {k} := by
        intro i hi
        have := h i hi
        simp only [ProbeTree.eval, Option.some.injEq] at this
        simp [this]
      calc ∑ i ∈ s, kw ((ProbeTree.leaf (some k) : ProbeTree P ι).pathLen (sig i))
          ≤ ∑ i ∈ ({k} : Finset ι),
              kw ((ProbeTree.leaf (some k) : ProbeTree P ι).pathLen (sig i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (kw_pos _).le)
        _ = 1 := by simp [ProbeTree.pathLen, kw_zero]
  | node p no yes ihn ihy =>
    intro s h
    have hy : ∀ i ∈ s.filter (fun i => sig i p = true), yes.eval (sig i) = some i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have := h i hi.1
      simpa [ProbeTree.eval, hi.2] using this
    have hn : ∀ i ∈ s.filter (fun i => ¬ sig i p = true), no.eval (sig i) = some i := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have := h i hi.1
      simpa [ProbeTree.eval, hi.2] using this
    have ey : ∑ i ∈ s.filter (fun i => sig i p = true),
          kw ((ProbeTree.node p no yes).pathLen (sig i))
        = (∑ i ∈ s.filter (fun i => sig i p = true), kw (yes.pathLen (sig i))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_filter] at hi
      simp [ProbeTree.pathLen, hi.2, kw_succ]
    have en : ∑ i ∈ s.filter (fun i => ¬ sig i p = true),
          kw ((ProbeTree.node p no yes).pathLen (sig i))
        = (∑ i ∈ s.filter (fun i => ¬ sig i p = true), kw (no.pathLen (sig i))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_filter] at hi
      simp [ProbeTree.pathLen, hi.2, kw_succ]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => sig i p = true), ey, en]
    have a := ihy _ hy
    have b := ihn _ hn
    linarith

/-- **[HOT == COLD, Kraft side]** Excising candidates never breaks Kraft: the tree that
identified the full cluster still satisfies Kraft on every surviving sub-cluster. -/
theorem kraft_excise {P ι : Type} [Fintype ι] [DecidableEq ι] (T : ProbeTree P ι)
    (sig : ι → P → Bool) (hT : ∀ i, T.eval (sig i) = some i) (keep : Finset ι) :
    ∑ i ∈ keep, kw (T.pathLen (sig i)) ≤ 1 :=
  kraft_inequality_probe_tree T sig keep (fun i _ => hT i)

/-! ## C. Entropy, expected depth, and the Shannon lower bound -/

section Entropy

variable {ι : Type} [Fintype ι]

/-- Shannon entropy in nats (`0 * log 0 = 0` by Mathlib's convention `log 0 = 0`). -/
noncomputable def entropy (pr : ι → ℝ) : ℝ := ∑ i, -(pr i * Real.log (pr i))

/-- Shannon entropy in bits. -/
noncomputable def entropyBits (pr : ι → ℝ) : ℝ := entropy pr / Real.log 2

/-- Prior-weighted expected active probe depth. -/
noncomputable def expDepth {P : Type} (pr : ι → ℝ) (T : ProbeTree P ι)
    (sig : ι → P → Bool) : ℝ :=
  ∑ i, pr i * (T.pathLen (sig i) : ℝ)

/-- Pointwise Gibbs step: `-p log p ≤ p·n·log 2 + (2^(-n) - p)` for `p ≥ 0`. -/
theorem gibbs_term (p : ℝ) (hp : 0 ≤ p) (n : ℕ) :
    -(p * Real.log p) ≤ p * ((n : ℝ) * Real.log 2) + (kw n - p) := by
  rcases hp.eq_or_lt with h | h
  · subst h
    simp only [zero_mul, neg_zero, sub_zero, zero_add]
    exact (kw_pos n).le
  · have hq := kw_pos n
    have hl := Real.log_le_sub_one_of_pos (div_pos hq h)
    rw [Real.log_div hq.ne' h.ne', log_kw] at hl
    have hm := mul_le_mul_of_nonneg_left hl h.le
    have e1 : p * (kw n / p - 1) = kw n - p := by field_simp
    have e2 : p * (-((n : ℝ) * Real.log 2) - Real.log p)
        = -(p * ((n : ℝ) * Real.log 2)) - p * Real.log p := by ring
    rw [e1, e2] at hm
    linarith

/-- **[GIBBS + KRAFT]** If the lengths `ℓ` obey Kraft, the prior's entropy (nats) is at
most `log 2` times the prior-weighted length. -/
theorem gibbs_kraft (pr : ι → ℝ) (ℓ : ι → ℕ) (h0 : ∀ i, 0 ≤ pr i) (h1 : ∑ i, pr i = 1)
    (hk : ∑ i, kw (ℓ i) ≤ 1) :
    entropy pr ≤ Real.log 2 * ∑ i, pr i * (ℓ i : ℝ) := by
  have hs : ∑ i, -(pr i * Real.log (pr i))
      ≤ ∑ i, (pr i * ((ℓ i : ℝ) * Real.log 2) + (kw (ℓ i) - pr i)) :=
    Finset.sum_le_sum (fun i _ => gibbs_term _ (h0 i) _)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1] at hs
  have e : ∑ i, pr i * ((ℓ i : ℝ) * Real.log 2) = Real.log 2 * ∑ i, pr i * (ℓ i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  unfold entropy
  linarith

/-- **[LOWER BOUND]** Shannon: every identifying probe tree has prior-weighted expected
depth at least the entropy (bits) of the prior. -/
theorem shannon_entropy_expected_depth_lower [DecidableEq ι] {P : Type}
    (pr : ι → ℝ) (h0 : ∀ i, 0 ≤ pr i) (h1 : ∑ i, pr i = 1)
    (T : ProbeTree P ι) (sig : ι → P → Bool) (hT : ∀ i, T.eval (sig i) = some i) :
    entropyBits pr ≤ expDepth pr T sig := by
  have hk := kraft_inequality_probe_tree T sig Finset.univ (fun i _ => hT i)
  have hg := gibbs_kraft pr (fun i => T.pathLen (sig i)) h0 h1 hk
  unfold entropyBits expDepth
  rw [div_le_iff₀ (Real.log_pos one_lt_two), mul_comm]
  exact hg

/-- Entropy in bits as the prior-weighted self-information. -/
theorem entropyBits_eq (pr : ι → ℝ) :
    entropyBits pr = ∑ i, pr i * Real.logb 2 (pr i)⁻¹ := by
  unfold entropyBits entropy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Real.logb, Real.log_inv]
  ring

/-- Dyadic priors: the entropy in bits is exactly the Kraft-weighted length. -/
theorem dyadic_entropyBits (ℓ : ι → ℕ) :
    entropyBits (fun i => kw (ℓ i)) = ∑ i, kw (ℓ i) * (ℓ i : ℝ) := by
  unfold entropyBits entropy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [log_kw, div_eq_iff (Real.log_pos one_lt_two).ne']
  ring

/-- **[k! ORDER INVARIANCE]** Relabelling the cluster by any permutation leaves the
entropy unchanged. -/
theorem entropy_perm (σ : Equiv.Perm ι) (pr : ι → ℝ) : entropy (pr ∘ σ) = entropy pr :=
  Equiv.sum_comp σ (fun i => -(pr i * Real.log (pr i)))

/-- **[k! ORDER INVARIANCE]** ... and leaves the expected active depth unchanged. -/
theorem expDepth_perm {P : Type} (σ : Equiv.Perm ι) (pr : ι → ℝ) (T : ProbeTree P ι)
    (sig : ι → P → Bool) : expDepth (pr ∘ σ) T (sig ∘ σ) = expDepth pr T sig :=
  Equiv.sum_comp σ (fun i => pr i * (T.pathLen (sig i) : ℝ))

end Entropy

/-! ## D. Canonical aligned codes and the pruned bisection (threshold) realizer -/

section Realizer

variable {m : ℕ}

/-- Strict lexicographic order on `(length, index)`. -/
def before (ℓ : Fin m → ℕ) (j i : Fin m) : Prop := ℓ j < ℓ i ∨ (ℓ j = ℓ i ∧ j < i)

instance before.dec (ℓ : Fin m → ℕ) : DecidableRel (before ℓ) := fun j i =>
  inferInstanceAs (Decidable (ℓ j < ℓ i ∨ (ℓ j = ℓ i ∧ j < i)))

theorem before_irrefl (ℓ : Fin m → ℕ) (i : Fin m) : ¬ before ℓ i i := by
  unfold before; simp

theorem before_trans {ℓ : Fin m → ℕ} {a b c : Fin m} (h1 : before ℓ a b)
    (h2 : before ℓ b c) : before ℓ a c := by
  unfold before at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, lt_trans h1' h2'⟩

theorem before_total {ℓ : Fin m → ℕ} {i j : Fin m} (h : i ≠ j) :
    before ℓ i j ∨ before ℓ j i := by
  unfold before
  rcases lt_trichotomy (ℓ i) (ℓ j) with h1 | h1 | h1
  · left; left; exact h1
  · rcases lt_or_gt_of_ne h with h2 | h2
    · left; right; exact ⟨h1, h2⟩
    · right; right; exact ⟨h1.symm, h2⟩
  · right; left; exact h1

theorem before_le {ℓ : Fin m → ℕ} {j i : Fin m} (h : before ℓ j i) : ℓ j ≤ ℓ i := by
  unfold before at h
  rcases h with h | ⟨h, _⟩ <;> omega

/-- Block length `2^(D - ℓ i)` of candidate `i` inside the code space `[0, 2^D)`. -/
def blen (D : ℕ) (ℓ : Fin m → ℕ) (i : Fin m) : ℕ := 2 ^ (D - ℓ i)

theorem blen_pos (D : ℕ) (ℓ : Fin m → ℕ) (i : Fin m) : 0 < blen D ℓ i := by
  unfold blen; positivity

/-- Canonical code: the total block length of all lexicographically earlier candidates. -/
def code (D : ℕ) (ℓ : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j => before ℓ j i), blen D ℓ j

/-- Alignment: the code of `i` is a multiple of its own block length. -/
theorem code_dvd (D : ℕ) (ℓ : Fin m → ℕ) (i : Fin m) : blen D ℓ i ∣ code D ℓ i := by
  unfold code
  apply Finset.dvd_sum
  intro j hj
  rw [Finset.mem_filter] at hj
  have := before_le hj.2
  unfold blen
  exact Nat.pow_dvd_pow 2 (by omega)

/-- Earlier candidates' blocks end before later candidates' blocks start. -/
theorem code_step (D : ℕ) (ℓ : Fin m → ℕ) {j i : Fin m} (h : before ℓ j i) :
    code D ℓ j + blen D ℓ j ≤ code D ℓ i := by
  unfold code
  have hsub : insert j (Finset.univ.filter (fun k => before ℓ k j))
      ⊆ Finset.univ.filter (fun k => before ℓ k i) := by
    intro k hk
    rw [Finset.mem_insert, Finset.mem_filter] at hk
    rw [Finset.mem_filter]
    rcases hk with rfl | hk
    · exact ⟨Finset.mem_univ _, h⟩
    · exact ⟨Finset.mem_univ _, before_trans hk.2 h⟩
  have hnot : j ∉ Finset.univ.filter (fun k => before ℓ k j) := by
    rw [Finset.mem_filter]; exact fun hh => before_irrefl ℓ j hh.2
  calc (∑ k ∈ Finset.univ.filter (fun k => before ℓ k j), blen D ℓ k) + blen D ℓ j
      = ∑ k ∈ insert j (Finset.univ.filter (fun k => before ℓ k j)), blen D ℓ k := by
        rw [Finset.sum_insert hnot, add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

/-- Every block fits inside the total Kraft budget. -/
theorem code_fit (D : ℕ) (ℓ : Fin m → ℕ) (i : Fin m) :
    code D ℓ i + blen D ℓ i ≤ ∑ j, blen D ℓ j := by
  unfold code
  have hnot : i ∉ Finset.univ.filter (fun k => before ℓ k i) := by
    rw [Finset.mem_filter]; exact fun hh => before_irrefl ℓ i hh.2
  calc (∑ k ∈ Finset.univ.filter (fun k => before ℓ k i), blen D ℓ k) + blen D ℓ i
      = ∑ k ∈ insert i (Finset.univ.filter (fun k => before ℓ k i)), blen D ℓ k := by
        rw [Finset.sum_insert hnot, add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Blocks are pairwise disjoint: a code point lies in at most one block. -/
theorem block_unique (D : ℕ) (ℓ : Fin m → ℕ) {i j : Fin m} {c : ℕ}
    (hi : code D ℓ i ≤ c ∧ c < code D ℓ i + blen D ℓ i)
    (hj : code D ℓ j ≤ c ∧ c < code D ℓ j + blen D ℓ j) : i = j := by
  by_contra hne
  rcases before_total hne with h | h
  · have := code_step D ℓ h; omega
  · have := code_step D ℓ h; omega

theorem aligned_eq {a b k : ℕ} (ha : 2 ^ k ∣ a) (hb : 2 ^ k ∣ b) (h1 : a ≤ b)
    (h2 : b < a + 2 ^ k) : a = b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rcases Nat.lt_trichotomy x y with hxy | rfl | hxy
  · exfalso
    have : 2 ^ k * (x + 1) ≤ 2 ^ k * y := Nat.mul_le_mul_left _ hxy
    rw [mul_add, mul_one] at this
    omega
  · rfl
  · exfalso
    have : 2 ^ k * (y + 1) ≤ 2 ^ k * x := Nat.mul_le_mul_left _ hxy
    rw [mul_add, mul_one] at this
    omega

/-- Block lookup: the candidate whose block is exactly `[lo, lo + 2^k)`, if any. -/
def blk (D : ℕ) (ℓ : Fin m → ℕ) (k lo : ℕ) : Option (Fin m) :=
  (List.finRange m).find? (fun i => code D ℓ i == lo && D - ℓ i == k)

theorem blk_spec {D : ℕ} {ℓ : Fin m → ℕ} {k lo : ℕ} {j : Fin m}
    (h : blk D ℓ k lo = some j) : code D ℓ j = lo ∧ D - ℓ j = k := by
  have := List.find?_some h
  simpa using this

theorem blk_of {D : ℕ} {ℓ : Fin m → ℕ} {k lo : ℕ} {i : Fin m}
    (h1 : code D ℓ i = lo) (h2 : D - ℓ i = k) : blk D ℓ k lo = some i := by
  cases hb : blk D ℓ k lo with
  | none =>
    exfalso
    unfold blk at hb
    rw [List.find?_eq_none] at hb
    have := hb i (List.mem_finRange i)
    simp [h1, h2] at this
  | some j =>
    obtain ⟨c1, c2⟩ := blk_spec hb
    have hpi := blen_pos D ℓ i
    have hpj := blen_pos D ℓ j
    exact congrArg some
      (block_unique D ℓ (c := lo) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)

/-- The pruned bisection tree: bisect the aligned interval `[lo, lo + 2^k)` with the
threshold probe `lo + 2^(k-1)` until it is exactly some candidate's block. -/
def pruned (D : ℕ) (ℓ : Fin m → ℕ) : ℕ → ℕ → ProbeTree ℕ (Fin m)
  | 0, lo => .leaf (blk D ℓ 0 lo)
  | k + 1, lo =>
    match blk D ℓ (k + 1) lo with
    | some i => .leaf (some i)
    | none => .node (lo + 2 ^ k) (pruned D ℓ k lo) (pruned D ℓ k (lo + 2 ^ k))

/-- Invariant of the pruned tree: from an aligned interval containing the code of `i`,
it identifies `i` after exactly `k - (D - ℓ i)` threshold probes. -/
theorem pruned_spec (D : ℕ) (ℓ : Fin m → ℕ) (i : Fin m) :
    ∀ k lo, lo ≤ code D ℓ i → code D ℓ i < lo + 2 ^ k → 2 ^ k ∣ lo → D - ℓ i ≤ k →
      (pruned D ℓ k lo).eval (thr (code D ℓ i)) = some i ∧
      (pruned D ℓ k lo).pathLen (thr (code D ℓ i)) = k - (D - ℓ i) := by
  intro k
  induction k with
  | zero =>
    intro lo h1 h2 _ h4
    rw [pow_zero] at h2
    have he : D - ℓ i = 0 := by omega
    have hl : code D ℓ i = lo := by omega
    have hb : blk D ℓ 0 lo = some i := blk_of hl he
    refine ⟨?_, ?_⟩
    · simp [pruned, hb, ProbeTree.eval]
    · simp [pruned, ProbeTree.pathLen]
  | succ k ih =>
    intro lo h1 h2 h3 h4
    cases hb : blk D ℓ (k + 1) lo with
    | some j =>
      obtain ⟨c1, c2⟩ := blk_spec hb
      have hpi := blen_pos D ℓ i
      have hj2 : code D ℓ i < code D ℓ j + blen D ℓ j := by
        unfold blen; rw [c1, c2]; exact h2
      have hji : j = i :=
        block_unique D ℓ (c := code D ℓ i) ⟨by omega, hj2⟩ ⟨le_refl _, by omega⟩
      subst hji
      refine ⟨?_, ?_⟩
      · simp [pruned, hb, ProbeTree.eval]
      · simp [pruned, hb, ProbeTree.pathLen]
        omega
    | none =>
      have hne : D - ℓ i ≠ k + 1 := by
        intro he
        have hd : 2 ^ (k + 1) ∣ code D ℓ i := by
          have := code_dvd D ℓ i
          unfold blen at this
          rw [he] at this
          exact this
        have hal : lo = code D ℓ i := aligned_eq h3 hd h1 h2
        rw [blk_of hal.symm he] at hb
        cases hb
      have h4' : D - ℓ i ≤ k := by omega
      have hk2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      have hdk : 2 ^ k ∣ lo := dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) h3
      by_cases ht : lo + 2 ^ k ≤ code D ℓ i
      · obtain ⟨e1, e2⟩ := ih (lo + 2 ^ k) ht (by omega) (dvd_add hdk dvd_rfl) h4'
        refine ⟨?_, ?_⟩
        · simp [pruned, hb, ProbeTree.eval, thr, ht, e1]
        · simp [pruned, hb, ProbeTree.pathLen, thr, ht, e2]
          omega
      · obtain ⟨e1, e2⟩ := ih lo h1 (by omega) hdk h4'
        refine ⟨?_, ?_⟩
        · simp [pruned, hb, ProbeTree.eval, thr, ht, e1]
        · simp [pruned, hb, ProbeTree.pathLen, thr, ht, e2]
          omega

/-- **[KRAFT CONVERSE, exact realizer]** Any length profile obeying the integer Kraft
budget is realised exactly by the pruned threshold tree on the canonical codes. -/
theorem kraft_realizer (D : ℕ) (ℓ : Fin m → ℕ) (hD : ∀ i, ℓ i ≤ D)
    (hK : ∑ i, blen D ℓ i ≤ 2 ^ D) (i : Fin m) :
    (pruned D ℓ D 0).eval (thr (code D ℓ i)) = some i ∧
    (pruned D ℓ D 0).pathLen (thr (code D ℓ i)) = ℓ i := by
  have hf := code_fit D ℓ i
  have hp := blen_pos D ℓ i
  obtain ⟨e1, e2⟩ :=
    pruned_spec D ℓ i D 0 (Nat.zero_le _) (by omega) (dvd_zero _) (Nat.sub_le _ _)
  refine ⟨e1, ?_⟩
  rw [e2]
  have := hD i
  omega

/-- Real Kraft sum `≤ 1` gives the integer Kraft budget at any common depth `D`. -/
theorem kraft_nat_of_real (D : ℕ) (ℓ : Fin m → ℕ) (hD : ∀ i, ℓ i ≤ D)
    (hK : ∑ i, kw (ℓ i) ≤ 1) : ∑ i, blen D ℓ i ≤ 2 ^ D := by
  have e : ∀ i, ((blen D ℓ i : ℕ) : ℝ) = (2 : ℝ) ^ D * kw (ℓ i) := by
    intro i
    unfold blen kw
    push_cast
    have hs : (2 : ℝ) ^ D = (2 : ℝ) ^ (D - ℓ i) * (2 : ℝ) ^ (ℓ i) := by
      rw [← pow_add, Nat.sub_add_cancel (hD i)]
    rw [hs, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hr : ((∑ i, blen D ℓ i : ℕ) : ℝ) ≤ ((2 ^ D : ℕ) : ℝ) := by
    push_cast
    simp_rw [e]
    rw [← Finset.mul_sum]
    calc (2 : ℝ) ^ D * ∑ i, kw (ℓ i) ≤ (2 : ℝ) ^ D * 1 := by gcongr
      _ = (2 : ℝ) ^ D := mul_one _
  exact_mod_cast hr

/-- **[UPPER == LOWER at the level of length profiles]** A length profile is realisable
by an identifying threshold tree iff it obeys the Kraft inequality. -/
theorem kraft_iff_threshold_realizable (ℓ : Fin m → ℕ) :
    (∃ (T : ProbeTree ℕ (Fin m)) (c : Fin m → ℕ),
        ∀ i, T.eval (thr (c i)) = some i ∧ T.pathLen (thr (c i)) = ℓ i) ↔
      ∑ i, kw (ℓ i) ≤ 1 := by
  constructor
  · rintro ⟨T, c, hT⟩
    have := kraft_inequality_probe_tree T (fun i => thr (c i)) Finset.univ
      (fun i _ => (hT i).1)
    simpa [(fun i => (hT i).2)] using this
  · intro hK
    refine ⟨pruned (Finset.univ.sup ℓ) ℓ (Finset.univ.sup ℓ) 0,
      code (Finset.univ.sup ℓ) ℓ, fun i => ?_⟩
    have hD : ∀ j, ℓ j ≤ Finset.univ.sup ℓ := fun j => Finset.le_sup (Finset.mem_univ j)
    exact kraft_realizer _ ℓ hD (kraft_nat_of_real _ ℓ hD hK) i

/-! ## E. Shannon lengths and the `H + 1` threshold upper bound -/

/-- Shannon code length `⌈log₂ (1 / pr i)⌉`. -/
noncomputable def shLen (pr : Fin m → ℝ) (i : Fin m) : ℕ := ⌈Real.logb 2 (pr i)⁻¹⌉₊

theorem kw_shLen_le {p : ℝ} (hp : 0 < p) : kw ⌈Real.logb 2 p⁻¹⌉₊ ≤ p := by
  have h1 : Real.logb 2 p⁻¹ ≤ (⌈Real.logb 2 p⁻¹⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : p⁻¹ ≤ (2 : ℝ) ^ ⌈Real.logb 2 p⁻¹⌉₊ := by
    rw [← Real.rpow_natCast]
    calc p⁻¹ = (2 : ℝ) ^ (Real.logb 2 p⁻¹) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hp)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  unfold kw
  calc ((2 : ℝ) ^ ⌈Real.logb 2 p⁻¹⌉₊)⁻¹ ≤ (p⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hp) h2
    _ = p := inv_inv p

theorem shLen_lt {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (⌈Real.logb 2 p⁻¹⌉₊ : ℝ) < Real.logb 2 p⁻¹ + 1 :=
  Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two ((one_le_inv₀ hp).mpr hp1))

/-- **[UPPER BOUND]** Constructive threshold realizer: for every full-support prior there
is an identifying threshold-probe tree with `expDepth < H₂ + 1`. -/
theorem threshold_tree_expected_depth_upper (pr : Fin m → ℝ) (hpos : ∀ i, 0 < pr i)
    (h1 : ∑ i, pr i = 1) :
    ∃ (T : ProbeTree ℕ (Fin m)) (c : Fin m → ℕ),
      (∀ i, T.eval (thr (c i)) = some i) ∧
      expDepth pr T (fun i => thr (c i)) < entropyBits pr + 1 := by
  have hle1 : ∀ i, pr i ≤ 1 := fun i => by
    have := Finset.single_le_sum (fun j _ => (hpos j).le) (Finset.mem_univ i)
    rw [h1] at this
    exact this
  have hKr : ∑ i, kw (shLen pr i) ≤ 1 :=
    calc ∑ i, kw (shLen pr i) ≤ ∑ i, pr i :=
          Finset.sum_le_sum (fun i _ => kw_shLen_le (hpos i))
      _ = 1 := h1
  obtain ⟨T, c, hT⟩ := (kraft_iff_threshold_realizable (shLen pr)).mpr hKr
  refine ⟨T, c, fun i => (hT i).1, ?_⟩
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty] at h1; norm_num at h1
    · exact h
  unfold expDepth
  rw [entropyBits_eq]
  calc ∑ i, pr i * ((T.pathLen (thr (c i)) : ℕ) : ℝ)
      < ∑ i, pr i * (Real.logb 2 (pr i)⁻¹ + 1) := by
        refine Finset.sum_lt_sum_of_nonempty hne (fun i _ => ?_)
        rw [(hT i).2]
        exact mul_lt_mul_of_pos_left (shLen_lt (hpos i) (hle1 i)) (hpos i)
    _ = ∑ i, pr i * Real.logb 2 (pr i)⁻¹ + 1 := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, h1]

/-- **[MINIMAX SANDWICH]** Lower bound for every identifying tree, matched by a
threshold realizer within one probe. -/
theorem expected_depth_minimax_sandwich (pr : Fin m → ℝ) (hpos : ∀ i, 0 < pr i)
    (h1 : ∑ i, pr i = 1) :
    (∀ (P : Type) (T : ProbeTree P (Fin m)) (sig : Fin m → P → Bool),
        (∀ i, T.eval (sig i) = some i) → entropyBits pr ≤ expDepth pr T sig) ∧
    (∃ (T : ProbeTree ℕ (Fin m)) (c : Fin m → ℕ),
        (∀ i, T.eval (thr (c i)) = some i) ∧
        entropyBits pr ≤ expDepth pr T (fun i => thr (c i)) ∧
        expDepth pr T (fun i => thr (c i)) < entropyBits pr + 1) := by
  refine ⟨fun P T sig hT =>
    shannon_entropy_expected_depth_lower pr (fun i => (hpos i).le) h1 T sig hT, ?_⟩
  obtain ⟨T, c, hT, hu⟩ := threshold_tree_expected_depth_upper pr hpos h1
  exact ⟨T, c, hT,
    shannon_entropy_expected_depth_lower pr (fun i => (hpos i).le) h1 T _ hT, hu⟩

/-- **[UPPER == LOWER, dyadic priors]** For a dyadic prior `pr i = 2^(-ℓ i)` the threshold
realizer attains the Shannon bound with equality. -/
theorem dyadic_upper_eq_lower (ℓ : Fin m → ℕ) (h1 : ∑ i, kw (ℓ i) = 1) :
    ∃ (T : ProbeTree ℕ (Fin m)) (c : Fin m → ℕ),
      (∀ i, T.eval (thr (c i)) = some i) ∧
      expDepth (fun i => kw (ℓ i)) T (fun i => thr (c i)) =
        entropyBits (fun i => kw (ℓ i)) := by
  obtain ⟨T, c, hT⟩ := (kraft_iff_threshold_realizable ℓ).mpr h1.le
  refine ⟨T, c, fun i => (hT i).1, ?_⟩
  rw [dyadic_entropyBits]
  unfold expDepth
  exact Finset.sum_congr rfl (fun i _ => by rw [(hT i).2])

end Realizer

/-! ## F. Obstructions / countermodels -/

/-- Two distinct identified responses force a probe on every path. -/
theorem pathLen_pos_of_two {P ι : Type} (T : ProbeTree P ι) (r0 r1 : P → Bool) (a b : ι)
    (hab : a ≠ b) (h0 : T.eval r0 = some a) (h1 : T.eval r1 = some b) (r : P → Bool) :
    1 ≤ T.pathLen r := by
  cases T with
  | leaf o =>
    simp only [ProbeTree.eval] at h0 h1
    rw [h0] at h1
    exact absurd (Option.some.inj h1) hab
  | node p no yes =>
    simp [ProbeTree.pathLen]

/-- Uniform two-way prior. -/
noncomputable def unif2 : Fin 2 → ℝ := fun _ => 1 / 2

theorem entropyBits_unif2 : entropyBits unif2 = 1 := by
  unfold entropyBits entropy unif2
  rw [Fin.sum_univ_two, one_div, Real.log_inv,
    div_eq_iff (Real.log_pos one_lt_two).ne']
  ring

/-- **[COUNTERMODEL: identification is necessary]** The zero-probe tree that always
answers `0` does not identify the cluster; it breaks both Kraft (`Kraft sum = 2`) and
the Shannon bound (`expDepth = 0 < 1 = H₂`). -/
theorem entropy_bound_needs_identification :
    let T : ProbeTree ℕ (Fin 2) := .leaf (some 0)
    let sig : Fin 2 → ℕ → Bool := fun i => thr i
    ¬ (∀ i, T.eval (sig i) = some i) ∧
    ∑ i, kw (T.pathLen (sig i)) = 2 ∧
    expDepth unif2 T sig < entropyBits unif2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := h 1
    simp [ProbeTree.eval] at this
  · simp [ProbeTree.pathLen, kw_zero]
  · rw [entropyBits_unif2]
    simp [expDepth, ProbeTree.pathLen]

/-- **[COUNTERMODEL: separability is necessary]** Two candidates with identical probe
signatures are identified by no tree of any depth. -/
theorem twins_obstruction {P : Type} (s : P → Bool) (T : ProbeTree P (Fin 2)) :
    ¬ ∀ i : Fin 2, T.eval ((fun (_ : Fin 2) => s) i) = some i := by
  intro h
  have a := h 0
  have b := h 1
  simp only at a b
  rw [a] at b
  exact absurd (Option.some.inj b) (by decide)

/-- Skewed two-way prior `(1 - 2^(-n), 2^(-n))`. -/
noncomputable def skew (n : ℕ) : Fin 2 → ℝ := ![1 - kw n, kw n]

theorem neg_mul_log_le_one_sub {p : ℝ} (hp : 0 < p) : -(p * Real.log p) ≤ 1 - p := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hm := mul_le_mul_of_nonneg_left h hp.le
  have e : p * (p⁻¹ - 1) = 1 - p := by field_simp
  rw [e] at hm
  linarith

/-- Entropy of the skewed prior is at most `(n + 2) · 2^(-n)` bits. -/
theorem entropyBits_skew_le (n : ℕ) (hn : 1 ≤ n) :
    entropyBits (skew n) ≤ ((n : ℝ) + 2) * kw n := by
  have hq := kw_pos n
  have hq1 : kw n ≤ 1 / 2 := by
    have : kw n ≤ kw 1 := by
      unfold kw
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
    simpa [kw] using this
  have hL : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hLp : 0 < Real.log 2 := Real.log_pos one_lt_two
  have t0 := neg_mul_log_le_one_sub (show 0 < 1 - kw n by linarith)
  have t1 : -(kw n * Real.log (kw n)) = kw n * ((n : ℝ) * Real.log 2) := by
    rw [log_kw]; ring
  unfold entropyBits entropy skew
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_le_iff₀ hLp, t1]
  have : kw n ≤ 2 * kw n * Real.log 2 := by nlinarith
  nlinarith

/-- **[COUNTERMODEL: the `+1` slack is necessary]** For the prior
`(1 - 2^(-10), 2^(-10))` the entropy is at most `12/1024` bits, yet every identifying
tree (threshold or not) pays expected depth at least `1`. Hence no realizer can achieve
`expDepth ≤ H₂ + c` for a uniform constant `c < 1 - 12/1024`. -/
theorem plus_one_slack_necessary :
    entropyBits (skew 10) ≤ 12 / 1024 ∧
    ∀ (P : Type) (T : ProbeTree P (Fin 2)) (sig : Fin 2 → P → Bool),
      (∀ i, T.eval (sig i) = some i) → 1 ≤ expDepth (skew 10) T sig := by
  refine ⟨?_, ?_⟩
  · have := entropyBits_skew_le 10 (by norm_num)
    have e : ((10 : ℕ) : ℝ) + 2 = 12 := by norm_num
    rw [e] at this
    have k : kw 10 = 1 / 1024 := by unfold kw; norm_num
    rw [k] at this
    linarith
  · intro P T sig hT
    have p0 := pathLen_pos_of_two T (sig 0) (sig 1) 0 1 (by decide) (hT 0) (hT 1) (sig 0)
    have p1 := pathLen_pos_of_two T (sig 0) (sig 1) 0 1 (by decide) (hT 0) (hT 1) (sig 1)
    have hq := kw_pos 10
    have hq1 : kw 10 ≤ 1 := by unfold kw; norm_num
    unfold expDepth skew
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have c0 : (1 : ℝ) ≤ (T.pathLen (sig 0) : ℝ) := by exact_mod_cast p0
    have c1 : (1 : ℝ) ≤ (T.pathLen (sig 1) : ℝ) := by exact_mod_cast p1
    nlinarith

/-! ## G. Concrete realizability witnesses -/

namespace Witness

/-- Dyadic profile `(1, 2, 3, 3)`: prior `(1/2, 1/4, 1/8, 1/8)`. -/
def ℓ4 : Fin 4 → ℕ := ![1, 2, 3, 3]

/-- **[WITNESS 1, structural]** The pruned threshold tree on canonical codes
`(0, 4, 6, 7)` identifies all four candidates at depths exactly `(1, 2, 3, 3)`. -/
theorem dyadic4_realized :
    (List.finRange 4).map (code 3 ℓ4) = [0, 4, 6, 7] ∧
    ∀ i : Fin 4, (pruned 3 ℓ4 3 0).eval (thr (code 3 ℓ4 i)) = some i ∧
      (pruned 3 ℓ4 3 0).pathLen (thr (code 3 ℓ4 i)) = ℓ4 i := by
  decide

/-- **[WITNESS 1, quantitative]** On the dyadic prior the realizer is optimal:
`expDepth = H₂ = 7/4`. -/
theorem dyadic4_exact :
    expDepth (fun i => kw (ℓ4 i)) (pruned 3 ℓ4 3 0) (fun i => thr (code 3 ℓ4 i)) = 7 / 4 ∧
    entropyBits (fun i => kw (ℓ4 i)) = 7 / 4 := by
  have hp : ∀ i : Fin 4, ((pruned 3 ℓ4 3 0).pathLen (thr (code 3 ℓ4 i)) : ℝ) = ℓ4 i :=
    fun i => by rw [(dyadic4_realized.2 i).2]
  refine ⟨?_, ?_⟩
  · unfold expDepth
    simp only [hp]
    rw [Fin.sum_univ_four]
    simp [ℓ4, kw]
    norm_num
  · rw [dyadic_entropyBits, Fin.sum_univ_four]
    simp [ℓ4, kw]
    norm_num

/-- Uniform five-way cluster: Shannon lengths are all `⌈log₂ 5⌉ = 3`. -/
def ℓ5 : Fin 5 → ℕ := fun _ => 3

noncomputable def unif5 : Fin 5 → ℝ := fun _ => 1 / 5

/-- **[WITNESS 2, structural]** Non-dyadic five-way cluster: codes `(0, 1, 2, 3, 4)`
inside `[0, 8)` and every candidate identified after exactly 3 threshold probes. -/
theorem uniform5_realized :
    (List.finRange 5).map (code 3 ℓ5) = [0, 1, 2, 3, 4] ∧
    ∀ i : Fin 5, (pruned 3 ℓ5 3 0).eval (thr (code 3 ℓ5 i)) = some i ∧
      (pruned 3 ℓ5 3 0).pathLen (thr (code 3 ℓ5 i)) = 3 := by
  decide

theorem shLen_unif5 (i : Fin 5) : shLen unif5 i = 3 := by
  unfold shLen unif5
  rw [Nat.ceil_eq_iff (by norm_num)]
  have h5 : (1 / 5 : ℝ)⁻¹ = 5 := by norm_num
  rw [h5]
  refine ⟨?_, ?_⟩
  · rw [show (((3 - 1 : ℕ)) : ℝ) = 2 by norm_num,
      Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  · rw [show ((3 : ℕ) : ℝ) = 3 by norm_num,
      Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num

/-- **[WITNESS 2, quantitative sandwich]** For the uniform five-way prior the
realised tree has `expDepth = 3`, strictly inside `[H₂, H₂ + 1) = [log₂ 5, log₂ 5 + 1)`,
and `H₂ = log₂ 5` is not an integer, so equality is impossible here. -/
theorem uniform5_sandwich :
    expDepth unif5 (pruned 3 ℓ5 3 0) (fun i => thr (code 3 ℓ5 i)) = 3 ∧
    entropyBits unif5 = Real.logb 2 5 ∧
    2 < Real.logb 2 5 ∧ Real.logb 2 5 < 3 := by
  have hp : ∀ i : Fin 5, ((pruned 3 ℓ5 3 0).pathLen (thr (code 3 ℓ5 i)) : ℝ) = 3 :=
    fun i => by rw [(uniform5_realized.2 i).2]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold expDepth
    simp only [hp]
    simp [unif5]
  · rw [entropyBits_eq]
    simp [unif5]
  · rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num

end Witness

end V7M21

#print axioms V7M21.kraft_inequality_probe_tree
#print axioms V7M21.shannon_entropy_expected_depth_lower
#print axioms V7M21.threshold_tree_expected_depth_upper
#print axioms V7M21.expected_depth_minimax_sandwich
#print axioms V7M21.kraft_realizer
#print axioms V7M21.kraft_iff_threshold_realizable
#print axioms V7M21.dyadic_upper_eq_lower
#print axioms V7M21.kraft_excise
#print axioms V7M21.entropy_perm
#print axioms V7M21.expDepth_perm
#print axioms V7M21.entropy_bound_needs_identification
#print axioms V7M21.twins_obstruction
#print axioms V7M21.plus_one_slack_necessary
#print axioms V7M21.Witness.dyadic4_realized
#print axioms V7M21.Witness.dyadic4_exact
#print axioms V7M21.Witness.uniform5_realized
#print axioms V7M21.Witness.uniform5_sandwich
