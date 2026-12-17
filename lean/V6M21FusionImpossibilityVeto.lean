/-!
# V6-M21 — Wall 4: Impossibility of Rank-Only Fusion & Pareto-Exact Dense-Band Veto

Jubilee AI v6.0 · Operation Final Horizon · Stage-2 miner V6-M21 (Claude, Wall 4).
Pure `Init` (no Mathlib). `set_option autoImplicit false`. No proof holes, no
user-declared axioms, no kernel-bypassing evaluation, no compiler overrides.

Stage-1 (`V6-C04.rrf_rank_hijack`, `V6-A04.exact_veto`/`worst_ranks`) refuted ONE rank
rule (RRF, two leading candidates). This module proves the general law and its sharp
converses:

* **Part A — ordinal (rank-only) rules.** A rule is *ordinal* iff its output is invariant
  whenever both score channels keep the same weak order. Every rule that factors through
  the two rank vectors is ordinal (`rankRule_ordinal`), hence RRF for EVERY smoothing `K`
  (`rrfRule_ordinal`). Every ordinal rule is blind to ANY strictly increasing lexical
  transform — Okapi TF saturation included (`ordinal_saturation_blind`).
* **Part B — the impossibility.** For `γ ≥ 0`, an ordinal rule is zero-hijack (`Safe γ`)
  IFF it only ever returns a dense top (`ordinal_safe_iff_denseTop`): safe rank-only fusion
  IS dense-only fusion. Consequently no ordinal rule is both `Safe γ` and `LexRecall γ`
  when `γ > 0`, `n ≥ 2` (`rank_only_impossible`), and for EVERY lexical vector with a unique
  top (any saturation) there is an order-identical twin pair forcing hijack-or-misroute
  (`rank_only_hijack_or_misroute`). Sharp converses: at `γ = 0` the veto itself is ordinal,
  safe and recalling (`gamma_zero_veto_ordinal_safe_recall`); dropping either property makes
  the remaining one achievable by an ordinal rule (`denseOnly_*`, `lexOnly_*`).
* **Part C — Dense-Band Agreement Veto, Pareto-exact.** Zero hijack (`veto_safe`), per-instance
  Pareto dominance (`veto_pareto`), zero misrouting (`veto_zero_misroute`), liveness
  (`veto_live`), the exact `γ`-frontier `[Δ_g, min_{l_j > l_g} Δ_j)` (`veto_frontier`), the
  perfect-band existence law (`perfect_band_iff`), canonical least band `γ* = Δ_g`
  (`least_band`), exact hijack threshold (`hijack_threshold`), dense-side-sponge necessity
  (`dense_side_sponge_unfixable`), non-ordinality for `γ > 0` (`veto_not_ordinal`).
* **Part D — production bridge.** `k!` relabelling invariance (`veto_relabel`), `Hot == Cold`
  / `DelSHA == 0` (`veto_dead_irrelevant`, `hot_eq_cold`), concrete `decide` witnesses that
  are replayed bit-for-bit by `verify.py`.

Scores are integers: `verify.py` maps the engine's FP16-cosine / BM25 floats onto a fixed
`2^-20` grid (a monotone quantisation); every statement is about the integer model.
-/

set_option autoImplicit false

namespace V6M21

/-! ## Part 0 — generic first maximiser -/

section Best

variable {α : Type}

/-- First maximiser of `s` among the `ok`-members of a list (ties go to the EARLIER element).
This is the exact selection kernel of `verify.py` (`best`). -/
def best (ok : α → Bool) (s : α → Int) : List α → Option α
  | [] => none
  | x :: xs =>
    match best ok s xs with
    | none => if ok x then some x else none
    | some y => if (ok x && decide (s y ≤ s x)) then some x else some y

theorem best_mem_ok (ok : α → Bool) (s : α → Int) :
    ∀ (xs : List α) (x : α), best ok s xs = some x → x ∈ xs ∧ ok x = true
  | [], x, h => by simp [best] at h
  | z :: zs, x, h => by
    cases hb : best ok s zs with
    | none =>
      simp only [best, hb] at h
      split at h
      · rename_i hz
        cases h
        exact ⟨by simp, hz⟩
      · cases h
    | some y =>
      have ihy := best_mem_ok ok s zs y hb
      simp only [best, hb] at h
      split at h
      · rename_i hz
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
        exact ⟨by simp, hz.1⟩
      · cases h
        exact ⟨List.mem_cons_of_mem _ ihy.1, ihy.2⟩

theorem best_eq_none (ok : α → Bool) (s : α → Int) :
    ∀ (xs : List α), best ok s xs = none ↔ ∀ y ∈ xs, ok y = false
  | [] => by simp [best]
  | z :: zs => by
    cases hb : best ok s zs with
    | none =>
      have h1 := (best_eq_none ok s zs).mp hb
      simp only [best, hb]
      constructor
      · intro h y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · cases hz : ok y
          · rfl
          · rw [hz] at h
            simp at h
        · exact h1 y hy'
      · intro h
        rw [h z (by simp)]
        simp
    | some w =>
      have hm := best_mem_ok ok s zs w hb
      simp only [best, hb]
      constructor
      · intro h
        split at h <;> cases h
      · intro h
        have h2 := h w (List.mem_cons_of_mem _ hm.1)
        rw [hm.2] at h2
        cases h2

theorem best_max (ok : α → Bool) (s : α → Int) :
    ∀ (xs : List α) (x : α), best ok s xs = some x → ∀ y ∈ xs, ok y = true → s y ≤ s x
  | [], x, h => by simp [best] at h
  | z :: zs, x, h => by
    intro y hy hoy
    cases hb : best ok s zs with
    | none =>
      have hall := (best_eq_none ok s zs).mp hb
      simp only [best, hb] at h
      split at h
      · cases h
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Int.le_refl _
        · rw [hall y hy'] at hoy
          cases hoy
      · cases h
    | some w =>
      have ihw := best_max ok s zs w hb
      simp only [best, hb] at h
      split at h
      · rename_i hz
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Int.le_refl _
        · exact Int.le_trans (ihw y hy' hoy) hz.2
      · rename_i hz
        cases h
        rcases List.mem_cons.mp hy with rfl | hy'
        · simp only [hoy, Bool.true_and, decide_eq_true_eq] at hz
          omega
        · exact ihw y hy' hoy

/-- Congruence: `best` only reads `ok` and the score comparisons BETWEEN `ok`-members. -/
theorem best_congr (ok ok' : α → Bool) (s s' : α → Int) :
    ∀ (xs : List α), (∀ x ∈ xs, ok x = ok' x) →
      (∀ x ∈ xs, ∀ y ∈ xs, ok x = true → ok y = true → (s y ≤ s x ↔ s' y ≤ s' x)) →
      best ok s xs = best ok' s' xs
  | [], _, _ => rfl
  | z :: zs, hok, hs => by
    have ih := best_congr ok ok' s s' zs (fun x hx => hok x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy => hs x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have hz := hok z (by simp)
    simp only [best]
    rw [← ih, ← hz]
    cases hb : best ok s zs with
    | none => rfl
    | some w =>
      have hm := best_mem_ok ok s zs w hb
      cases hoz : ok z
      · rfl
      · have hc := hs z (by simp) w (List.mem_cons_of_mem _ hm.1) hoz hm.2
        simp only [Bool.true_and]
        by_cases hle : s w ≤ s z
        · have hle' := hc.mp hle
          simp [hle, hle']
        · have hle' : ¬ s' w ≤ s' z := fun e => hle (hc.mpr e)
          simp [hle, hle']

/-- Exact characterisation when scores are injective on `ok`-members. -/
theorem best_eq_some_iff (ok : α → Bool) (s : α → Int) (xs : List α) (g : α)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, ok x = true → ok y = true → s x = s y → x = y) :
    best ok s xs = some g ↔
      g ∈ xs ∧ ok g = true ∧ ∀ y ∈ xs, ok y = true → y ≠ g → s y < s g := by
  constructor
  · intro h
    have hm := best_mem_ok ok s xs g h
    have hx := best_max ok s xs g h
    refine ⟨hm.1, hm.2, fun y hy hoy hne => ?_⟩
    have hle := hx y hy hoy
    have hneq : s y ≠ s g := fun e => hne (hinj y hy g hm.1 hoy hm.2 e)
    omega
  · intro ⟨hg, hog, hlt⟩
    cases hb : best ok s xs with
    | none =>
      have h0 := (best_eq_none ok s xs).mp hb g hg
      rw [hog] at h0
      cases h0
    | some x =>
      have hm := best_mem_ok ok s xs x hb
      have hx := best_max ok s xs x hb g hg hog
      by_cases hxg : x = g
      · rw [hxg]
      · have h1 := hlt x hm.1 hm.2 hxg
        omega

/-- If `t` is the strict unique maximiser among `ok`-members, `best` returns `t`. -/
theorem best_of_strict_max (ok : α → Bool) (s : α → Int) (xs : List α) (t : α)
    (ht : t ∈ xs) (hot : ok t = true) (hmax : ∀ y ∈ xs, ok y = true → y ≠ t → s y < s t) :
    best ok s xs = some t := by
  cases hb : best ok s xs with
  | none =>
    have h0 := (best_eq_none ok s xs).mp hb t ht
    rw [hot] at h0
    cases h0
  | some x =>
    have hm := best_mem_ok ok s xs x hb
    have hx := best_max ok s xs x hb t ht hot
    by_cases hxt : x = t
    · rw [hxt]
    · have h1 := hmax x hm.1 hm.2 hxt
      omega

end Best

/-! ## Part A — Ordinal (rank-only) fusion rules -/

section Ordinal

variable {n : Nat}

/-- Two score vectors induce the SAME weak order. -/
def OrdEq (c c' : Fin n → Int) : Prop := ∀ i j, c i ≤ c j ↔ c' i ≤ c' j

/-- A fusion rule reads the dense vector `c` and the lexical vector `l`. -/
abbrev Rule (n : Nat) := (Fin n → Int) → (Fin n → Int) → Option (Fin n)

/-- **Rank-only (ordinal) rule**: its output is a function of the two weak orders only. -/
def Ordinal (R : Rule n) : Prop :=
  ∀ c l c' l', OrdEq c c' → OrdEq l l' → R c l = R c' l'

/-- Dense-agreement band: `c i ≥ max c − γ`. -/
def InBand (γ : Int) (c : Fin n → Int) (i : Fin n) : Prop := ∀ j, c j - γ ≤ c i

/-- Dense top (`c i = max c`). -/
def DenseTop (c : Fin n → Int) (i : Fin n) : Prop := ∀ j, c j ≤ c i

/-- Zero hijack: the rule never returns a candidate outside the dense band. -/
def Safe (γ : Int) (R : Rule n) : Prop := ∀ c l i, R c l = some i → InBand γ c i

/-- Lexical recall: if the unique lexical top lies inside the dense band it is returned. -/
def LexRecall (γ : Int) (R : Rule n) : Prop :=
  ∀ c l t, (∀ j, j ≠ t → l j < l t) → InBand γ c t → R c l = some t

theorem ordEq_refl (c : Fin n → Int) : OrdEq c c := fun _ _ => Iff.rfl

theorem ordEq_symm {c c' : Fin n → Int} (h : OrdEq c c') : OrdEq c' c :=
  fun i j => (h i j).symm

/-- Every strictly increasing reparametrisation preserves the weak order. -/
theorem ordEq_strictMono (φ : Int → Int) (hφ : ∀ a b, a < b → φ a < φ b)
    (c : Fin n → Int) : OrdEq c (fun i => φ (c i)) := by
  intro i j
  show c i ≤ c j ↔ φ (c i) ≤ φ (c j)
  constructor
  · intro h
    rcases Int.lt_or_eq_of_le h with h1 | h1
    · exact Int.le_of_lt (hφ _ _ h1)
    · rw [h1]
      exact Int.le_refl _
  · intro h
    apply Classical.byContradiction
    intro hn
    have h2 := hφ (c j) (c i) (Int.not_le.mp hn)
    omega

/-- Positive scaling preserves the weak order. -/
theorem ordEq_scale (k : Int) (hk : 0 < k) (c : Fin n → Int) :
    OrdEq c (fun i => k * c i) :=
  ordEq_strictMono (fun x => k * x) (fun _ _ h => Int.mul_lt_mul_of_pos_left h hk) c

/-- **Saturation blindness.** No strictly increasing lexical transform — Okapi
`tf(k1+1)/(tf+K)`, log-TF, any IDF rescaling — can change ANY ordinal rule's output. -/
theorem ordinal_saturation_blind (R : Rule n) (hR : Ordinal R) (φ : Int → Int)
    (hφ : ∀ a b, a < b → φ a < φ b) (c l : Fin n → Int) :
    R c (fun i => φ (l i)) = R c l :=
  (hR c l c (fun i => φ (l i)) (ordEq_refl c) (ordEq_strictMono φ hφ l)).symm

/-- Competition rank (0-based): number of candidates strictly above `i`. -/
def rk (c : Fin n → Int) (i : Fin n) : Nat :=
  (List.finRange n).countP (fun j => decide (c i < c j))

theorem rk_congr {c c' : Fin n → Int} (h : OrdEq c c') : rk c = rk c' := by
  funext i
  unfold rk
  apply List.countP_congr
  intro j _
  simp only [decide_eq_true_eq]
  rw [← Int.not_le, ← Int.not_le, h j i]

/-- A rule that factors through the two rank vectors. -/
def rankRule (G : (Fin n → Nat) → (Fin n → Nat) → Option (Fin n)) : Rule n :=
  fun c l => G (rk c) (rk l)

/-- Every rank-factoring rule is ordinal (RRF, Borda, CombMIN/MAX on ranks, Condorcet…). -/
theorem rankRule_ordinal (G : (Fin n → Nat) → (Fin n → Nat) → Option (Fin n)) :
    Ordinal (rankRule G) := by
  intro c l c' l' hc hl
  simp only [rankRule, rk_congr hc, rk_congr hl]

/-- `∏_{r<m, r≠a} (K + r + 1)`: with `D = ∏_{r<m}(K+r+1)` this is `D / (K + a + 1)`. -/
def prodExcept (K m a : Nat) : Nat :=
  ((List.range m).filter (fun r => r != a)).foldl (fun acc r => acc * (K + r + 1)) 1

/-- `D · RRF_K` with 1-based ranks `a+1`, `b+1`: exact integer, no division. -/
def rrfScore (K m a b : Nat) : Int := (prodExcept K m a : Int) + (prodExcept K m b : Int)

/-- Reciprocal-rank fusion with smoothing `K` (ties → lower index, as in `verify.py`). -/
def rrfRule (K : Nat) : Rule n :=
  rankRule (fun a b => best (fun _ => true) (fun i => rrfScore K n (a i) (b i)) (List.finRange n))

/-- RRF is ordinal for EVERY smoothing constant `K`. -/
theorem rrfRule_ordinal (K : Nat) : Ordinal (rrfRule (n := n) K) := rankRule_ordinal _

/-- Dense-only rule: first dense top. -/
def denseOnly : Rule n := fun c _ => best (fun _ => true) c (List.finRange n)

/-- Lexical-only rule: first lexical top. -/
def lexOnly : Rule n := fun _ l => best (fun _ => true) l (List.finRange n)

theorem denseOnly_ordinal : Ordinal (denseOnly (n := n)) := by
  intro c l c' l' hc _
  exact best_congr _ _ c c' _ (fun _ _ => rfl) (fun x _ y _ _ _ => hc y x)

theorem lexOnly_ordinal : Ordinal (lexOnly (n := n)) := by
  intro c l c' l' _ hl
  exact best_congr _ _ l l' _ (fun _ _ => rfl) (fun x _ y _ _ _ => hl y x)

end Ordinal

/-! ## Part B — The impossibility of rank-only fusion (sharp) -/

section Impossibility

variable {n : Nat}

theorem denseTop_inBand (γ : Int) (hγ : 0 ≤ γ) (c : Fin n → Int) (i : Fin n)
    (h : DenseTop c i) : InBand γ c i := fun j => by
  have := h j
  omega

/-- **Main law (exact characterisation).** For every band `γ ≥ 0`, a rank-only rule is
zero-hijack IFF it only ever returns a dense top. Safe rank-only fusion IS dense-only fusion:
the lexical channel may at most break exact dense ties. (Proof: the `(γ+1)`-scaled twin of
any instance has the same ranks, and pushes every non-top candidate out of the band.) -/
theorem ordinal_safe_iff_denseTop (R : Rule n) (hR : Ordinal R) (γ : Int) (hγ : 0 ≤ γ) :
    Safe γ R ↔ ∀ c l i, R c l = some i → DenseTop c i := by
  constructor
  · intro hS c l i hi j
    apply Classical.byContradiction
    intro hn
    have hlt : c i + 1 ≤ c j := by
      have := Int.not_le.mp hn
      omega
    have htwin : R (fun k => (γ + 1) * c k) l = some i := by
      rw [← hR c l (fun k => (γ + 1) * c k) l (ordEq_scale (γ + 1) (by omega) c)
        (ordEq_refl l)]
      exact hi
    have hb : (γ + 1) * c j - γ ≤ (γ + 1) * c i := hS _ _ _ htwin j
    have hm : (γ + 1) * (c i + 1) ≤ (γ + 1) * c j :=
      Int.mul_le_mul_of_nonneg_left hlt (by omega)
    rw [Int.mul_add, Int.mul_one] at hm
    omega
  · intro hD c l i hi
    exact denseTop_inBand γ hγ c i (hD c l i hi)

/-- Twin instance, inside the band: `a` dense top at `0`, `t` at `-γ` (band edge). -/
def twinIn (γ : Int) (t a : Fin n) (i : Fin n) : Int :=
  if i = t then -γ else if i = a then 0 else -2 * γ - 2

/-- Twin instance, outside the band: `t` one unit below the edge. Same weak order. -/
def twinOut (γ : Int) (t a : Fin n) (i : Fin n) : Int :=
  if i = t then -γ - 1 else if i = a then 0 else -2 * γ - 2

theorem twin_ordEq (γ : Int) (hγ : 0 < γ) (t a : Fin n) :
    OrdEq (twinIn γ t a) (twinOut γ t a) := by
  intro i j
  unfold twinIn twinOut
  by_cases hi : i = t <;> by_cases hj : j = t <;> by_cases hia : i = a <;>
    by_cases hja : j = a <;> simp only [hi, hj, hia, hja, ite_true, ite_false] <;> omega

theorem twinIn_band (γ : Int) (hγ : 0 < γ) (t a : Fin n) (hta : t ≠ a) :
    InBand γ (twinIn γ t a) t := by
  intro j
  unfold twinIn
  by_cases hj : j = t <;> by_cases hja : j = a <;>
    simp only [hj, hja, hta, ite_true, ite_false] <;> omega

theorem twinOut_not_band (γ : Int) (t a : Fin n) (hta : t ≠ a) :
    ¬ InBand γ (twinOut γ t a) t := by
  intro h
  have h1 := h a
  have hat : a ≠ t := fun e => hta e.symm
  unfold twinOut at h1
  simp only [hat, hta, ite_true, ite_false] at h1
  omega

/-- A second index distinct from `t` (exists for `n ≥ 2`). -/
def other (hn : 2 ≤ n) (t : Fin n) : Fin n :=
  if t.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem other_ne (hn : 2 ≤ n) (t : Fin n) : t ≠ other hn t := by
  intro h
  unfold other at h
  split at h
  · rename_i h0
    have := congrArg Fin.val h
    simp at this
    omega
  · rename_i h0
    have := congrArg Fin.val h
    simp at this
    omega

/-- **Hijack-or-misroute, for EVERY lexical vector.** Whatever the lexical scores (raw TF,
capped TF, Okapi-saturated, any IDF), for every rank-only rule `R` and every target `t` there
are two instances with IDENTICAL lexical scores and IDENTICAL dense order, `t` inside the band in
the first and outside it in the second, on which `R` answers identically. So either `R`
misroutes the in-band `t`, or it returns the out-of-band `t` (hijack). -/
theorem rank_only_hijack_or_misroute (hn : 2 ≤ n) (γ : Int) (hγ : 0 < γ) (R : Rule n)
    (hR : Ordinal R) (l : Fin n → Int) (t : Fin n) :
    OrdEq (twinIn γ t (other hn t)) (twinOut γ t (other hn t)) ∧
      InBand γ (twinIn γ t (other hn t)) t ∧ ¬ InBand γ (twinOut γ t (other hn t)) t ∧
      R (twinIn γ t (other hn t)) l = R (twinOut γ t (other hn t)) l ∧
      (R (twinIn γ t (other hn t)) l ≠ some t ∨ R (twinOut γ t (other hn t)) l = some t) := by
  have hoe := twin_ordEq γ hγ t (other hn t)
  have heq := hR _ l _ l hoe (ordEq_refl l)
  refine ⟨hoe, twinIn_band γ hγ t _ (other_ne hn t), twinOut_not_band γ t _ (other_ne hn t),
    heq, ?_⟩
  by_cases h : R (twinIn γ t (other hn t)) l = some t
  · exact Or.inr (heq ▸ h)
  · exact Or.inl h

/-- **Impossibility of rank-only fusion.** For `n ≥ 2` candidates and any band `γ > 0`, NO
rank-only rule (RRF with any `K`, Borda, CombMNZ-on-ranks, Condorcet, any monotone or
non-monotone rank function) is simultaneously zero-hijack and lexically recalling. -/
theorem rank_only_impossible (hn : 2 ≤ n) (γ : Int) (hγ : 0 < γ) (R : Rule n)
    (hR : Ordinal R) : ¬ (Safe γ R ∧ LexRecall γ R) := by
  intro ⟨hS, hL⟩
  let t : Fin n := ⟨0, by omega⟩
  let l : Fin n → Int := fun i => if i = t then 1 else 0
  have hl : ∀ j, j ≠ t → l j < l t := by
    intro j hj
    show (if j = t then (1 : Int) else 0) < (if t = t then 1 else 0)
    simp only [hj, ite_true, ite_false]
    omega
  obtain ⟨_, hin, hout, heq, _⟩ := rank_only_hijack_or_misroute hn γ hγ R hR l t
  have hrec := hL _ l t hl hin
  rw [heq] at hrec
  exact hout (hS _ _ _ hrec)

/-- Corollary: RRF is hijackable-or-blind for EVERY smoothing `K`, independent of TF
saturation (generalises `V6-C04.rrf_rank_hijack`). -/
theorem rrf_impossible (hn : 2 ≤ n) (γ : Int) (hγ : 0 < γ) (K : Nat) :
    ¬ (Safe γ (rrfRule (n := n) K) ∧ LexRecall γ (rrfRule (n := n) K)) :=
  rank_only_impossible hn γ hγ _ (rrfRule_ordinal K)

/-- Necessity of `LexRecall` in the impossibility: dense-only fusion is ordinal AND safe. -/
theorem denseOnly_safe (γ : Int) (hγ : 0 ≤ γ) : Safe γ (denseOnly (n := n)) := by
  intro c l i hi
  apply denseTop_inBand γ hγ c i
  intro j
  exact best_max _ c _ i hi j (List.mem_finRange j) rfl

/-- Necessity of `Safe` in the impossibility: lexical-only fusion is ordinal AND recalling. -/
theorem lexOnly_recall (γ : Int) : LexRecall γ (lexOnly (n := n)) := by
  intro c l t ht _
  exact best_of_strict_max _ l _ t (List.mem_finRange t) rfl
    (fun y _ _ hy => ht y hy)

theorem denseOnly_not_recall (hn : 2 ≤ n) (γ : Int) (hγ : 0 < γ) :
    ¬ LexRecall γ (denseOnly (n := n)) := fun h =>
  rank_only_impossible hn γ hγ _ denseOnly_ordinal ⟨denseOnly_safe γ (by omega), h⟩

theorem lexOnly_not_safe (hn : 2 ≤ n) (γ : Int) (hγ : 0 < γ) :
    ¬ Safe γ (lexOnly (n := n)) := fun h =>
  rank_only_impossible hn γ hγ _ lexOnly_ordinal ⟨h, lexOnly_recall γ⟩

end Impossibility

/-! ## Part C — Dense-Band Agreement Veto: Pareto-exact, zero hijack, zero misrouting -/

section Veto

variable {n : Nat}

/-- Executable band test over the LIVE candidates (`al` = alive mask after excision). -/
def bandB (γ : Int) (al : Fin n → Bool) (c : Fin n → Int) (i : Fin n) : Bool :=
  al i && (List.finRange n).all (fun j => !al j || decide (c j - γ ≤ c i))

/-- Band membership among live candidates. -/
def InBandL (γ : Int) (al : Fin n → Bool) (c : Fin n → Int) (i : Fin n) : Prop :=
  al i = true ∧ ∀ j, al j = true → c j - γ ≤ c i

theorem bandB_iff (γ : Int) (al : Fin n → Bool) (c : Fin n → Int) (i : Fin n) :
    bandB γ al c i = true ↔ InBandL γ al c i := by
  unfold bandB InBandL
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun j hj => ?_⟩
    rcases h2 j (List.mem_finRange j) with h | h
    · rw [hj] at h
      cases h
    · exact h
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun j _ => ?_⟩
    cases hj : al j
    · exact Or.inl rfl
    · exact Or.inr (h2 j hj)

/-- **Dense-Band Agreement Veto**: lexical first-maximiser among live candidates whose dense
score is within `γ` of the live dense maximum. -/
def veto (γ : Int) (al : Fin n → Bool) (c l : Fin n → Int) : Option (Fin n) :=
  best (bandB γ al c) l (List.finRange n)

def allAlive : Fin n → Bool := fun _ => true

/-- The veto as a fusion rule on a full (un-excised) candidate set. -/
def vetoRule (γ : Int) : Rule n := fun c l => veto γ allAlive c l

theorem inBandL_all (γ : Int) (c : Fin n → Int) (i : Fin n) :
    InBandL γ allAlive c i ↔ InBand γ c i :=
  ⟨fun h j => h.2 j rfl, fun h => ⟨rfl, fun j _ => h j⟩⟩

/-- **Zero hijack.** Whatever is returned lies in the dense band. -/
theorem veto_safe (γ : Int) (al : Fin n → Bool) (c l : Fin n → Int) (i : Fin n)
    (h : veto γ al c l = some i) : InBandL γ al c i :=
  (bandB_iff γ al c i).mp (best_mem_ok _ _ _ i h).2

/-- A live sponge more than `γ` below a live dense competitor is NEVER returned, for ANY
lexical score (term-stuffing of arbitrary magnitude, saturated or not). -/
theorem veto_no_hijack (γ : Int) (al : Fin n → Bool) (c l : Fin n → Int) (s a : Fin n)
    (ha : al a = true) (hs : c s < c a - γ) : veto γ al c l ≠ some s := by
  intro h
  have := (veto_safe γ al c l s h).2 a ha
  omega

/-- Lexical maximality inside the band. -/
theorem veto_lex_max (γ : Int) (al : Fin n → Bool) (c l : Fin n → Int) (i : Fin n)
    (h : veto γ al c l = some i) (j : Fin n) (hj : InBandL γ al c j) : l j ≤ l i :=
  best_max _ _ _ i h j (List.mem_finRange j) ((bandB_iff γ al c j).mpr hj)

/-- **Per-instance Pareto dominance.** Any candidate lexically better than the veto's pick is
outside the band: strictly more lexical utility can ONLY be bought with a hijack. -/
theorem veto_pareto (γ : Int) (al : Fin n → Bool) (c l : Fin n → Int) (i : Fin n)
    (h : veto γ al c l = some i) (j : Fin n) (hlt : l i < l j) : ¬ InBandL γ al c j := by
  intro hj
  have := veto_lex_max γ al c l i h j hj
  omega

/-- **Zero misrouting.** If the gold record is in the band and lexically beats every OTHER
in-band record, the veto returns it — however many out-of-band sponges outscore it lexically. -/
theorem veto_zero_misroute (γ : Int) (al : Fin n → Bool) (c l : Fin n → Int) (g : Fin n)
    (hg : InBandL γ al c g) (hmax : ∀ j, InBandL γ al c j → j ≠ g → l j < l g) :
    veto γ al c l = some g :=
  best_of_strict_max _ _ _ g (List.mem_finRange g) ((bandB_iff γ al c g).mpr hg)
    (fun y _ hy hne => hmax y ((bandB_iff γ al c y).mp hy) hne)

/-- **Liveness.** For `γ ≥ 0` the veto never answers `none` while any record is live. -/
theorem veto_live (γ : Int) (hγ : 0 ≤ γ) (al : Fin n → Bool) (c l : Fin n → Int)
    (i0 : Fin n) (h0 : al i0 = true) : ∃ d, veto γ al c l = some d := by
  cases ha : best al c (List.finRange n) with
  | none =>
    have := (best_eq_none al c _).mp ha i0 (List.mem_finRange i0)
    rw [h0] at this
    cases this
  | some a =>
    have hma := best_mem_ok al c _ a ha
    have hmx := best_max al c _ a ha
    have hb : InBandL γ al c a := ⟨hma.2, fun j hj => by
      have := hmx j (List.mem_finRange j) hj
      omega⟩
    cases hv : veto γ al c l with
    | none =>
      have := (best_eq_none _ l _).mp hv a (List.mem_finRange a)
      rw [(bandB_iff γ al c a).mpr hb] at this
      cases this
    | some d => exact ⟨d, rfl⟩

/-- With a live dense top `a`, band membership is the gap test `Δ_j = c a − c j ≤ γ`. -/
theorem inBandL_iff_gap (γ : Int) (al : Fin n → Bool) (c : Fin n → Int) (a : Fin n)
    (ha : al a = true) (htop : ∀ j, al j = true → c j ≤ c a) (j : Fin n) :
    InBandL γ al c j ↔ al j = true ∧ c a - c j ≤ γ := by
  constructor
  · intro ⟨h1, h2⟩
    have := h2 a ha
    exact ⟨h1, by omega⟩
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun k hk => ?_⟩
    have := htop k hk
    omega

/-- Band monotonicity in `γ` (hijack exposure and recall both grow with `γ`). -/
theorem band_mono (γ γ' : Int) (hγ : γ ≤ γ') (al : Fin n → Bool) (c : Fin n → Int)
    (j : Fin n) (h : InBandL γ al c j) : InBandL γ' al c j :=
  ⟨h.1, fun k hk => by
    have := h.2 k hk
    omega⟩

/-- **Exact Pareto frontier in `γ`.** With unique lexical keys and a live dense top `a`, the
veto returns the gold `g` EXACTLY for `γ ∈ [Δ_g, min_{live j, l_j > l_g} Δ_j)`, where
`Δ_j = c a − c j`. Below the interval the gold is vetoed (misroute); at or above its right end
a lexically stronger record enters the band (hijack). -/
theorem veto_frontier (γ : Int) (al : Fin n → Bool) (c l : Fin n → Int) (a g : Fin n)
    (ha : al a = true) (htop : ∀ j, al j = true → c j ≤ c a)
    (hinj : ∀ i j, l i = l j → i = j) :
    veto γ al c l = some g ↔
      (al g = true ∧ c a - c g ≤ γ) ∧ ∀ j, al j = true → l g < l j → γ < c a - c j := by
  constructor
  · intro h
    have hg := (inBandL_iff_gap γ al c a ha htop g).mp (veto_safe γ al c l g h)
    refine ⟨hg, fun j hj hlt => ?_⟩
    apply Classical.byContradiction
    intro hn
    have hjb := (inBandL_iff_gap γ al c a ha htop j).mpr ⟨hj, by omega⟩
    have := veto_lex_max γ al c l g h j hjb
    omega
  · intro ⟨hg, hj⟩
    apply veto_zero_misroute γ al c l g ((inBandL_iff_gap γ al c a ha htop g).mpr hg)
    intro j hjb hne
    have hjg := (inBandL_iff_gap γ al c a ha htop j).mp hjb
    have hneq : l j ≠ l g := fun e => hne (hinj j g e)
    by_cases hlt : l g < l j
    · have := hj j hjg.1 hlt
      omega
    · omega

/-- **Perfect-band existence law.** Some `γ` gives zero hijack AND zero misrouting for gold
`g` IFF every live record that is lexically stronger than `g` is STRICTLY dense-weaker. -/
theorem perfect_band_iff (al : Fin n → Bool) (c l : Fin n → Int) (a g : Fin n)
    (ha : al a = true) (htop : ∀ j, al j = true → c j ≤ c a)
    (hinj : ∀ i j, l i = l j → i = j) :
    (∃ γ, veto γ al c l = some g) ↔ al g = true ∧ ∀ j, al j = true → l g < l j → c j < c g := by
  constructor
  · intro ⟨γ, h⟩
    have hf := (veto_frontier γ al c l a g ha htop hinj).mp h
    refine ⟨hf.1.1, fun j hj hlt => ?_⟩
    have := hf.2 j hj hlt
    have := hf.1.2
    omega
  · intro ⟨hg, hj⟩
    refine ⟨c a - c g, (veto_frontier _ al c l a g ha htop hinj).mpr
      ⟨⟨hg, Int.le_refl _⟩, fun j hjl hlt => ?_⟩⟩
    have := hj j hjl hlt
    omega

/-- **Canonical least band.** `γ* = Δ_g = c a − c g` is the smallest working band, and it works
whenever ANY band works (minimum hijack exposure at full recall of `g`). -/
theorem least_band (γ : Int) (al : Fin n → Bool) (c l : Fin n → Int) (a g : Fin n)
    (ha : al a = true) (htop : ∀ j, al j = true → c j ≤ c a)
    (hinj : ∀ i j, l i = l j → i = j) (h : veto γ al c l = some g) :
    c a - c g ≤ γ ∧ veto (c a - c g) al c l = some g := by
  have hf := (veto_frontier γ al c l a g ha htop hinj).mp h
  refine ⟨hf.1.2, (veto_frontier _ al c l a g ha htop hinj).mpr
    ⟨⟨hf.1.1, Int.le_refl _⟩, fun j hj hlt => ?_⟩⟩
  have := hf.2 j hj hlt
  have := hf.1.2
  omega

/-- **Exact hijack threshold.** A live sponge `s` that is the strict lexical top is returned
IFF `γ ≥ Δ_s`. -/
theorem hijack_threshold (γ : Int) (al : Fin n → Bool) (c l : Fin n → Int) (a s : Fin n)
    (ha : al a = true) (htop : ∀ j, al j = true → c j ≤ c a) (hs : al s = true)
    (hlex : ∀ j, al j = true → j ≠ s → l j < l s) :
    veto γ al c l = some s ↔ c a - c s ≤ γ := by
  constructor
  · intro h
    exact ((inBandL_iff_gap γ al c a ha htop s).mp (veto_safe γ al c l s h)).2
  · intro h
    exact veto_zero_misroute γ al c l s ((inBandL_iff_gap γ al c a ha htop s).mpr ⟨hs, h⟩)
      (fun j hj hne => hlex j hj.1 hne)

/-- Misroute below the frontier: if `γ < Δ_g` the gold is vetoed. -/
theorem misroute_below (γ : Int) (al : Fin n → Bool) (c l : Fin n → Int) (a g : Fin n)
    (ha : al a = true) (hγ : γ < c a - c g) : veto γ al c l ≠ some g := by
  intro h
  have := (veto_safe γ al c l g h).2 a ha
  omega

/-- **Necessity (honest limit).** A dense-side sponge — lexically stronger AND at least as
dense-close as the gold — defeats the veto for EVERY `γ` (needs a document-side detector). -/
theorem dense_side_sponge_unfixable (al : Fin n → Bool) (c l : Fin n → Int) (g s : Fin n)
    (hs : al s = true) (hlex : l g < l s) (hcos : c g ≤ c s) (γ : Int) :
    veto γ al c l ≠ some g := by
  intro h
  have hg := veto_safe γ al c l g h
  have hsb : InBandL γ al c s := ⟨hs, fun j hj => by
    have := hg.2 j hj
    omega⟩
  have := veto_lex_max γ al c l g h s hsb
  omega

theorem vetoRule_safe (γ : Int) : Safe γ (vetoRule (n := n) γ) := fun c l i h =>
  (inBandL_all γ c i).mp (veto_safe γ allAlive c l i h)

theorem vetoRule_recall (γ : Int) : LexRecall γ (vetoRule (n := n) γ) := by
  intro c l t ht hb
  exact veto_zero_misroute γ allAlive c l t ((inBandL_all γ c t).mpr hb)
    (fun j _ hne => ht j hne)

/-- **Sharp converse at `γ = 0`.** The zero-width veto IS ordinal, safe and recalling, so the
strict hypothesis `γ > 0` in `rank_only_impossible` cannot be dropped. -/
theorem gamma_zero_veto_ordinal_safe_recall :
    Ordinal (vetoRule (n := n) 0) ∧ Safe 0 (vetoRule (n := n) 0) ∧
      LexRecall 0 (vetoRule (n := n) 0) := by
  refine ⟨?_, vetoRule_safe 0, vetoRule_recall 0⟩
  intro c l c' l' hc hl
  apply best_congr
  · intro x _
    apply Bool.eq_iff_iff.mpr
    rw [bandB_iff, bandB_iff, inBandL_all, inBandL_all]
    constructor
    · intro h j
      have := (hc j x).mp (by have := h j; omega)
      omega
    · intro h j
      have := (hc j x).mpr (by have := h j; omega)
      omega
  · intro x _ y _ _ _
    exact hl y x

/-- **The veto must read magnitudes.** For `γ > 0`, `n ≥ 2` the veto is NOT rank-only. -/
theorem veto_not_ordinal (hn : 2 ≤ n) (γ : Int) (hγ : 0 < γ) :
    ¬ Ordinal (vetoRule (n := n) γ) := fun h =>
  rank_only_impossible hn γ hγ _ h ⟨vetoRule_safe γ, vetoRule_recall γ⟩

end Veto

/-! ## Part D — Production bridge: `k!` relabelling invariance and `Hot == Cold` -/

section Bridge

variable {n : Nat}

theorem inBandL_relabel (γ : Int) (al : Fin n → Bool) (c : Fin n → Int) (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (k : Fin n) :
    InBandL γ (fun i => al (σ i)) (fun i => c (σ i)) k ↔ InBandL γ al c (σ k) := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun j hj => ?_⟩
    have := h2 (τ j) (by simp only [hστ]; exact hj)
    simp only [hστ] at this
    exact this
  · intro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => h2 (σ j) hj⟩

/-- **`k!` order invariance.** Relabelling (re-enrolling in ANY of the `k!` orders) commutes
with the veto: `veto (x ∘ σ) = (veto x).map σ⁻¹`, given unique lexical keys. -/
theorem veto_relabel (γ : Int) (al : Fin n → Bool) (c l : Fin n → Int) (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (hinj : ∀ i j, l i = l j → i = j) :
    veto γ (fun i => al (σ i)) (fun i => c (σ i)) (fun i => l (σ i)) =
      (veto γ al c l).map τ := by
  have hband : ∀ k, bandB γ (fun i => al (σ i)) (fun i => c (σ i)) k = bandB γ al c (σ k) := by
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [bandB_iff, bandB_iff]
    exact inBandL_relabel γ al c σ τ hστ k
  cases hv : veto γ al c l with
  | none =>
    simp only [Option.map_none]
    apply (best_eq_none _ _ _).mpr
    intro y _
    rw [hband y]
    exact (best_eq_none _ _ _).mp hv (σ y) (List.mem_finRange _)
  | some g =>
    simp only [Option.map_some]
    have hspec := (best_eq_some_iff _ l _ g (fun x _ y _ _ _ e => hinj x y e)).mp hv
    apply (best_eq_some_iff _ _ _ (τ g) (fun x _ y _ _ _ e => by
      have := hinj _ _ e
      rw [← hτσ x, ← hτσ y, this])).mpr
    refine ⟨List.mem_finRange _, by rw [hband, hστ]; exact hspec.2.1, ?_⟩
    intro y _ hy hne
    rw [hband] at hy
    have hne' : σ y ≠ g := fun e => hne (by rw [← e, hτσ])
    have := hspec.2.2 (σ y) (List.mem_finRange _) hy hne'
    simp only [hστ]
    exact this

/-- **`Hot == Cold` core (`DelSHA == 0`).** The veto reads NOTHING from dead (excised) slots:
any junk left there — even a sponge with unbounded lexical score — leaves no trace. -/
theorem veto_dead_irrelevant (γ : Int) (al : Fin n → Bool) (c c' l l' : Fin n → Int)
    (hc : ∀ i, al i = true → c i = c' i) (hl : ∀ i, al i = true → l i = l' i) :
    veto γ al c l = veto γ al c' l' := by
  apply best_congr
  · intro x _
    apply Bool.eq_iff_iff.mpr
    rw [bandB_iff, bandB_iff]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => ?_⟩
      rw [← hc j hj, ← hc x h1]
      exact h2 j hj
    · intro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => ?_⟩
      rw [hc j hj, hc x h1]
      exact h2 j hj
  · intro x _ y _ hx hy
    have hx' := ((bandB_iff γ al c x).mp hx).1
    have hy' := ((bandB_iff γ al c y).mp hy).1
    rw [hl x hx', hl y hy']

/-- Hot excision of record `x`: kill its slot. -/
def excise (al : Fin n → Bool) (x : Fin n) : Fin n → Bool := fun i => al i && !decide (i = x)

theorem excise_dead (al : Fin n → Bool) (x : Fin n) : excise al x x = false := by
  simp [excise]

/-- **`Hot == Cold`.** Hot-excising `x` and then vetoing equals vetoing a COLD rebuild of the
survivors enrolled in ANY order `σ` with ANY junk in dead slots. -/
theorem hot_eq_cold (γ : Int) (al : Fin n → Bool) (x : Fin n) (c l : Fin n → Int)
    (σ τ : Fin n → Fin n) (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i)
    (hinj : ∀ i j, l i = l j → i = j) (cC lC : Fin n → Int)
    (hc : ∀ i, excise al x (σ i) = true → cC i = c (σ i))
    (hl : ∀ i, excise al x (σ i) = true → lC i = l (σ i)) :
    veto γ (fun i => excise al x (σ i)) cC lC = (veto γ (excise al x) c l).map τ := by
  rw [veto_dead_irrelevant γ (fun i => excise al x (σ i)) cC (fun i => c (σ i)) lC
    (fun i => l (σ i)) hc hl]
  exact veto_relabel γ (excise al x) c l σ τ hστ hτσ hinj

end Bridge

/-! ## Part B′ — Saturation cannot rescue a rank rule that ever overrides the dense top -/

section Saturation

variable {n : Nat}

/-- **Any-saturation hijack.** If a rank-only rule EVER returns a record that is not a dense
top, then for EVERY band `γ ≥ 0` and EVERY strictly increasing lexical transform `φ` (raw TF,
Okapi saturation, log-TF, IDF rescaling) the `(γ+1)`-scaled twin with lexical scores `φ ∘ l`
is a hijack: the same record is returned and it lies outside the band. -/
theorem ordinal_override_hijack_any_saturation (R : Rule n) (hR : Ordinal R)
    (c l : Fin n → Int) (i a : Fin n) (hi : R c l = some i) (hai : c i < c a)
    (γ : Int) (hγ : 0 ≤ γ) (φ : Int → Int) (hφ : ∀ x y, x < y → φ x < φ y) :
    R (fun k => (γ + 1) * c k) (fun k => φ (l k)) = some i ∧
      ¬ InBand γ (fun k => (γ + 1) * c k) i := by
  refine ⟨?_, ?_⟩
  · rw [← hR c l _ _ (ordEq_scale (γ + 1) (by omega) c) (ordEq_strictMono φ hφ l)]
    exact hi
  · intro hb
    have h1 := hb a
    have hm : (γ + 1) * (c i + 1) ≤ (γ + 1) * c a :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_add, Int.mul_one] at hm
    simp only at h1
    omega

end Saturation

/-! ## Part E — Concrete non-degenerate witnesses (replayed bit-for-bit by `verify.py`) -/

section Witnesses

/-- W06-A42 fixture, `n = 3`: gold (dense #1), term-stuffed sponge (lexical #1, dense #2),
filler (lexical #2, dense #3). Cosines ×1000. -/
def c3 : Fin 3 → Int := fun i => match i.val with | 0 => 920 | 1 => 310 | _ => 200
def l3 : Fin 3 → Int := fun i => match i.val with | 0 => 40 | 1 => 1000 | _ => 500

/-- Exact integer `D · RRF_60` values (`D = 61·62·63`): sponge 7749 > gold 7688 > filler 7625. -/
theorem w_rrf_scores :
    rrfScore 60 3 0 1 = 7749 ∧ rrfScore 60 3 2 0 = 7688 ∧ rrfScore 60 3 1 2 = 7625 := by
  decide

theorem w_ranks : rk c3 = (fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 2) ∧
    rk l3 = (fun i => match i.val with | 0 => 2 | 1 => 0 | _ => 1) := by
  constructor <;> funext i <;> revert i <;> decide

/-- **RRF (`K = 60`) is hijacked**: returns the sponge, which is 610 below the dense top. -/
theorem w_rrf_hijacks : rrfRule 60 c3 l3 = some ⟨1, by decide⟩ ∧
    ¬ InBand 50 c3 ⟨1, by decide⟩ := by
  refine ⟨by decide, ?_⟩
  unfold InBand
  decide

/-- Lexical-first fusion is hijacked too; dense-only fusion is safe but blind. -/
theorem w_lex_dense : lexOnly c3 l3 = some ⟨1, by decide⟩ ∧
    denseOnly c3 l3 = some ⟨0, by decide⟩ := by decide

/-- **Veto kills the sponge** (`γ = 50`): gold returned. -/
theorem w_veto_gold : vetoRule 50 c3 l3 = some ⟨0, by decide⟩ := by decide

/-- **Twin pair** (`γ = 50`, target = sponge): identical ranks and lexical scores; RRF answers
the SAME on both (correct on the in-band twin, hijack on the out-of-band twin) while the veto
— which reads magnitudes — separates them. -/
theorem w_twin :
    rrfRule 60 (twinIn 50 (⟨1, by decide⟩ : Fin 3) ⟨0, by decide⟩) l3 = some ⟨1, by decide⟩ ∧
      rrfRule 60 (twinOut 50 (⟨1, by decide⟩ : Fin 3) ⟨0, by decide⟩) l3 = some ⟨1, by decide⟩ ∧
      vetoRule 50 (twinIn 50 (⟨1, by decide⟩ : Fin 3) ⟨0, by decide⟩) l3 = some ⟨1, by decide⟩ ∧
      vetoRule 50 (twinOut 50 (⟨1, by decide⟩ : Fin 3) ⟨0, by decide⟩) l3 =
        some ⟨0, by decide⟩ := by
  decide

/-- Frontier fixture, `n = 4`: gold (920, 40), lexically stronger neighbour (900, 60),
sponge (310, 1000), filler (200, 500). `Δ = (0, 20, 610, 720)`. -/
def c4 : Fin 4 → Int := fun i => match i.val with | 0 => 920 | 1 => 900 | 2 => 310 | _ => 200
def l4 : Fin 4 → Int := fun i => match i.val with | 0 => 40 | 1 => 60 | 2 => 1000 | _ => 500

theorem w_frontier_points :
    vetoRule 0 c4 l4 = some ⟨0, by decide⟩ ∧ vetoRule 19 c4 l4 = some ⟨0, by decide⟩ ∧
      vetoRule 20 c4 l4 = some ⟨1, by decide⟩ ∧ vetoRule 609 c4 l4 = some ⟨1, by decide⟩ ∧
      vetoRule 610 c4 l4 = some ⟨2, by decide⟩ ∧ vetoRule (-1) c4 l4 = none := by
  decide

theorem c4_top : ∀ j, allAlive j = true → c4 j ≤ c4 ⟨0, by decide⟩ := by decide
theorem l4_inj : ∀ i j, l4 i = l4 j → i = j := by decide

/-- **Exact frontier instance**: the gold is returned EXACTLY for `γ ∈ [0, 20)`. -/
theorem w_frontier_exact (γ : Int) :
    vetoRule γ c4 l4 = some ⟨0, by decide⟩ ↔ 0 ≤ γ ∧ γ < 20 := by
  unfold vetoRule
  rw [veto_frontier γ allAlive c4 l4 ⟨0, by decide⟩ ⟨0, by decide⟩ rfl c4_top l4_inj]
  constructor
  · intro ⟨⟨_, h1⟩, h2⟩
    have h3 := h2 ⟨1, by decide⟩ rfl (by decide)
    simp only [c4] at h1 h3
    omega
  · intro ⟨h1, h2⟩
    refine ⟨⟨rfl, by simp only [c4]; omega⟩, ?_⟩
    intro ⟨j, hj⟩ _ hlt
    match j, hj, hlt with
    | 0, _, hlt => simp [l4] at hlt
    | 1, _, _ => simp only [c4]; omega
    | 2, _, _ => simp only [c4]; omega
    | 3, _, _ => simp only [c4]; omega

/-- **Exact hijack threshold instance**: the sponge is returned EXACTLY for `γ ≥ 610`. -/
theorem w_hijack_exact (γ : Int) : vetoRule γ c4 l4 = some ⟨2, by decide⟩ ↔ 610 ≤ γ := by
  unfold vetoRule
  rw [hijack_threshold γ allAlive c4 l4 ⟨0, by decide⟩ ⟨2, by decide⟩ rfl c4_top rfl
    (by decide)]
  simp only [c4]
  omega

/-- Dense-side sponge fixture: sponge at 925 > gold 920 — no band rescues the gold. -/
def cD : Fin 3 → Int := fun i => match i.val with | 0 => 920 | 1 => 925 | _ => 200

theorem w_dense_side (γ : Int) : vetoRule γ cD l3 ≠ some ⟨0, by decide⟩ :=
  dense_side_sponge_unfixable allAlive cD l3 ⟨0, by decide⟩ ⟨1, by decide⟩ rfl (by decide)
    (by decide) γ

/-- `k!` witness: reversed enrolment order (`Fin.rev`). -/
theorem w_relabel :
    vetoRule 25 (fun i => c4 (Fin.rev i)) (fun i => l4 (Fin.rev i)) = some ⟨2, by decide⟩ ∧
      vetoRule 25 c4 l4 = some ⟨1, by decide⟩ := by
  decide

/-- `Hot == Cold` witness: hot-excise the neighbour (slot 1) at `γ = 25` → gold; the cold
rebuild is reversed and its dead slot holds junk (`cos 999`, `lex 10⁶`). -/
def cCold : Fin 4 → Int := fun i => if i.val = 2 then 999 else c4 (Fin.rev i)
def lCold : Fin 4 → Int := fun i => if i.val = 2 then 1000000 else l4 (Fin.rev i)

theorem w_hot_cold :
    veto 25 (excise allAlive ⟨1, by decide⟩) c4 l4 = some ⟨0, by decide⟩ ∧
      veto 25 (fun i => excise allAlive ⟨1, by decide⟩ (Fin.rev i)) cCold lCold =
        some ⟨3, by decide⟩ := by
  decide

theorem w_hot_cold_general :
    veto 25 (fun i => excise allAlive ⟨1, by decide⟩ (Fin.rev i)) cCold lCold =
      (veto 25 (excise allAlive ⟨1, by decide⟩) c4 l4).map Fin.rev :=
  hot_eq_cold 25 allAlive ⟨1, by decide⟩ c4 l4 Fin.rev Fin.rev Fin.rev_rev Fin.rev_rev l4_inj
    cCold lCold (by decide) (by decide)

/-- Saturation instance: Okapi-like strict transform `x ↦ 3x + 7` leaves RRF hijacked. -/
theorem w_saturation : rrfRule 60 (fun k => 51 * c3 k) (fun k => 3 * l3 k + 7) =
    some ⟨1, by decide⟩ := by decide

end Witnesses

end V6M21

#print axioms V6M21.best_congr
#print axioms V6M21.best_eq_some_iff
#print axioms V6M21.ordEq_strictMono
#print axioms V6M21.ordinal_saturation_blind
#print axioms V6M21.rk_congr
#print axioms V6M21.rankRule_ordinal
#print axioms V6M21.rrfRule_ordinal
#print axioms V6M21.ordinal_safe_iff_denseTop
#print axioms V6M21.twin_ordEq
#print axioms V6M21.rank_only_hijack_or_misroute
#print axioms V6M21.rank_only_impossible
#print axioms V6M21.rrf_impossible
#print axioms V6M21.denseOnly_safe
#print axioms V6M21.lexOnly_recall
#print axioms V6M21.denseOnly_not_recall
#print axioms V6M21.lexOnly_not_safe
#print axioms V6M21.ordinal_override_hijack_any_saturation
#print axioms V6M21.bandB_iff
#print axioms V6M21.veto_safe
#print axioms V6M21.veto_no_hijack
#print axioms V6M21.veto_pareto
#print axioms V6M21.veto_zero_misroute
#print axioms V6M21.veto_live
#print axioms V6M21.veto_frontier
#print axioms V6M21.perfect_band_iff
#print axioms V6M21.least_band
#print axioms V6M21.hijack_threshold
#print axioms V6M21.misroute_below
#print axioms V6M21.dense_side_sponge_unfixable
#print axioms V6M21.gamma_zero_veto_ordinal_safe_recall
#print axioms V6M21.veto_not_ordinal
#print axioms V6M21.veto_relabel
#print axioms V6M21.veto_dead_irrelevant
#print axioms V6M21.hot_eq_cold
#print axioms V6M21.w_rrf_scores
#print axioms V6M21.w_rrf_hijacks
#print axioms V6M21.w_veto_gold
#print axioms V6M21.w_twin
#print axioms V6M21.w_frontier_points
#print axioms V6M21.w_frontier_exact
#print axioms V6M21.w_hijack_exact
#print axioms V6M21.w_dense_side
#print axioms V6M21.w_hot_cold_general
#print axioms V6M21.w_relabel
#print axioms V6M21.w_hot_cold
#print axioms V6M21.w_saturation
