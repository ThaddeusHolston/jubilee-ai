import Mathlib

/-!
# V6-M35 (Claude 18/18, Wall 6) — Two-Sided Sharing Frontier, Linear Slope Lower Bound
# and the e-LOND population zero-regression gate

Jubilee AI v6.0, Stage-2 miner V6-M35. Mathlib backend, Lean 4.36.0.
No proof holes, no custom axioms, no compiler-trusted evaluation, no implementation overrides.

Relation to the two Wall-6 Stage-1 scouts (read, not imported, nothing re-proved unchanged):

* `W6.dictionary_exact` (V6-A06) counts a *one-matrix* integer descriptor book
  (`C^(d*r) <= n`). Part A here is the **two-sided stacked-rank** counting law for
  `k` independent `b`-bit `r x r` cores behind *arbitrary* full-column-rank `U`, `V`
  (`U S_t V^T`): an exact encoder exists **iff** `2^(k*r^2*b) <= n`, with the
  rank-deficient collapse countermodel (`n = 1` suffices when `U = 0`).
* `W6.sublinear` (V6-A06) *assumes* a `a + b*sqrt n` memory budget. Part B proves the
  converse for independent cores: memory has a **linear slope lower bound** `r^2*b` bits
  per core, so no `a + c*sqrt k` budget can ever hold.
* `JubileeV6.C06.one_sided_no_3x` / `two_sided_45x` (V6-C06) are a one-sided ceiling and
  a single numeric witness. Part C gives the **two-sided frontier**: exact ratio law
  `k = S*m  =>  ratio = S*m/(1+m*r)`, the strict ceiling `S/r`, approachability of every
  rate below the ceiling, and the `O(#concepts)` deduplication upper bound (exact
  reconstruction with a table of `c = #distinct concepts` cores), permutation invariant.
* `W6.zero_shot` (V6-A06) is the *positive* direction (unit descriptors identify a shared
  book). Part D is the **impossibility** for independent cores: every zero-shot predictor
  is correct on exactly a `1/|Core|` fraction of families, so it fails somewhere as soon as
  `|Core| >= 2`; the pointer-transfer countermodel shows independence is necessary.
* `JubileeV6.C06.odometer` (V6-C06) is the MDL gate on the gate set only. Part E proves the
  **e-LOND FDR <= alpha** law for every *sound* online rejection rule (exact e-LOND and the
  engine's `min(1, .)`-capped / budget-truncated e-process are both instances), under
  arbitrary dependence and with *random* (adaptively generated) null sets, on any finite
  probability space; the bound is attained, and the summability hypothesis is necessary.
  Part F composes it with the MDL odometer: a conjunctive evidence gate inherits
  `accepted + DL_final <= DL_0` and gate-set zero regression for every evidence stream,
  and a countermodel shows gate-set zero regression does not imply population zero
  regression (so the e-LOND leg is necessary).
-/

set_option autoImplicit false

namespace JubileeV6.M35

open Finset

noncomputable section

/-! ## Part A. Two-sided stacked-rank counting law -/

/-- A `b`-bit `r x r` core (one skill's `S_t`). -/
abbrev Core (r b : ℕ) := Fin r → Fin r → Fin (2 ^ b)

/-- Exact rational lift of a core. -/
def lift {r b : ℕ} (S : Core r b) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => ((S i j : ℕ) : ℚ)

/-- The two-sided adapter `U S V^T` of shape `d x d'`. -/
def adapter {d d' r b : ℕ} (U : Matrix (Fin d) (Fin r) ℚ) (V : Matrix (Fin d') (Fin r) ℚ)
    (S : Core r b) : Matrix (Fin d) (Fin d') ℚ :=
  U * lift S * V.transpose

theorem card_core (r b : ℕ) : Fintype.card (Core r b) = 2 ^ (r * r * b) := by
  simp only [Core, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

theorem card_cores (k r b : ℕ) : Fintype.card (Fin k → Core r b) = 2 ^ (k * (r * r) * b) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_core, ← pow_mul]
  congr 1
  ring

theorem lift_injective {r b : ℕ} : Function.Injective (lift (r := r) (b := b)) := by
  intro S T h
  funext i j
  have h1 := congrArg (fun M : Matrix (Fin r) (Fin r) ℚ => M i j) h
  simp only [lift, Matrix.of_apply] at h1
  exact Fin.ext (by exact_mod_cast h1)

/-- Left inverses of `U` and `V` recover the core exactly: `L (U S V^T) R^T = S`. -/
theorem recover {d d' r b : ℕ} {U : Matrix (Fin d) (Fin r) ℚ} {V : Matrix (Fin d') (Fin r) ℚ}
    {L : Matrix (Fin r) (Fin d) ℚ} {R : Matrix (Fin r) (Fin d') ℚ}
    (hL : L * U = 1) (hR : R * V = 1) (S : Core r b) :
    L * adapter U V S * R.transpose = lift S := by
  have hV : V.transpose * R.transpose = 1 := by
    rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
  unfold adapter
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one, ← Matrix.mul_assoc, hL,
    Matrix.one_mul]

theorem adapter_injective {d d' r b : ℕ} {U : Matrix (Fin d) (Fin r) ℚ}
    {V : Matrix (Fin d') (Fin r) ℚ} {L : Matrix (Fin r) (Fin d) ℚ}
    {R : Matrix (Fin r) (Fin d') ℚ} (hL : L * U = 1) (hR : R * V = 1) :
    Function.Injective (adapter (b := b) U V) := by
  intro S T h
  apply lift_injective
  rw [← recover hL hR S, ← recover hL hR T, h]

/-- **Stacked-rank counting law (exact, `Upper == Lower`).** With full-column-rank shared
factors (`L U = 1`, `R V = 1`), an encoder of `k` independent `b`-bit `r x r` cores into
`n` codewords whose decoder reproduces every adapter `U S_t V^T` exactly exists **iff**
`2^(k r^2 b) <= n`, i.e. iff the store has at least `k * r^2 * b` bits. -/
theorem stacked_rank_exact {k d d' r b n : ℕ} (U : Matrix (Fin d) (Fin r) ℚ)
    (V : Matrix (Fin d') (Fin r) ℚ) (L : Matrix (Fin r) (Fin d) ℚ)
    (R : Matrix (Fin r) (Fin d') ℚ) (hL : L * U = 1) (hR : R * V = 1) :
    (∃ (enc : (Fin k → Core r b) → Fin n) (dec : Fin n → Fin k → Matrix (Fin d) (Fin d') ℚ),
        ∀ S t, dec (enc S) t = adapter U V (S t)) ↔ 2 ^ (k * (r * r) * b) ≤ n := by
  constructor
  · rintro ⟨enc, dec, ok⟩
    have inj : Function.Injective enc := by
      intro S T h
      funext t
      apply adapter_injective hL hR
      rw [← ok S t, ← ok T t, h]
    have hc := Fintype.card_le_of_injective enc inj
    rwa [card_cores, Fintype.card_fin] at hc
  · intro room
    have h : Fintype.card (Fin k → Core r b) ≤ Fintype.card (Fin n) := by
      rw [card_cores, Fintype.card_fin]
      exact room
    obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le h
    classical
    refine ⟨enc, fun c => if p : ∃ S, enc S = c then fun t => adapter U V (p.choose t)
      else fun _ => 0, ?_⟩
    intro S t
    have p : ∃ T, enc T = enc S := ⟨S, rfl⟩
    simp only [dite_eq_left p, enc.injective p.choose_spec]

/-- **Necessity countermodel (full rank is needed).** If `U = 0` a single codeword
reproduces every adapter, for every `k`, `r`, `b`. -/
theorem rank_deficient_collapse {k d d' r b : ℕ} (V : Matrix (Fin d') (Fin r) ℚ) :
    ∃ (enc : (Fin k → Core r b) → Fin 1) (dec : Fin 1 → Fin k → Matrix (Fin d) (Fin d') ℚ),
      ∀ S t, dec (enc S) t = adapter (0 : Matrix (Fin d) (Fin r) ℚ) V (S t) :=
  ⟨fun _ => 0, fun _ _ => 0, fun S t => by simp [adapter]⟩

/-- ...and one codeword is strictly below the full-rank floor as soon as `k, r, b > 0`. -/
theorem collapse_beats_floor (k r b : ℕ) (hk : 0 < k) (hr : 0 < r) (hb : 0 < b) :
    1 < 2 ^ (k * (r * r) * b) :=
  Nat.one_lt_two_pow (by positivity)

/-- A tall (non-square) full-column-rank factor and its left inverse. -/
def Utall : Matrix (Fin 3) (Fin 2) ℚ := !![1, 0; 0, 1; 1, 1]
def Ltall : Matrix (Fin 2) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0]

theorem tall_left_inverse : Ltall * Utall = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Ltall, Utall, Matrix.mul_apply, Fin.sum_univ_three]

/-- **Realizability witness.** Three 1-bit `2 x 2` cores behind a tall `3 x 2` factor:
4096 codewords suffice, 4095 do not (12 bits exactly). -/
theorem stacked_witness :
    (∃ (enc : (Fin 3 → Core 2 1) → Fin 4096) (dec : Fin 4096 → Fin 3 → Matrix (Fin 3) (Fin 2) ℚ),
        ∀ S t, dec (enc S) t = adapter Utall 1 (S t)) ∧
    ¬ (∃ (enc : (Fin 3 → Core 2 1) → Fin 4095) (dec : Fin 4095 → Fin 3 → Matrix (Fin 3) (Fin 2) ℚ),
        ∀ S t, dec (enc S) t = adapter Utall 1 (S t)) := by
  constructor
  · exact (stacked_rank_exact (k := 3) (n := 4096) Utall 1 Ltall 1 tall_left_inverse
      (Matrix.one_mul 1)).2 (by norm_num)
  · rw [stacked_rank_exact (k := 3) (n := 4095) Utall 1 Ltall 1 tall_left_inverse
      (Matrix.one_mul 1)]
    norm_num

/-! ## Part B. Linear slope lower bound (memory is not sublinear) -/

theorem bits_of_codewords {m n : ℕ} (h : 2 ^ m ≤ n) : m ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by norm_num) h

/-- `2^m` codewords are exactly `m` bits (the converse side of `bits_of_codewords`). -/
theorem bits_exact (m : ℕ) : Nat.log 2 (2 ^ m) = m :=
  Nat.log_pow (by norm_num) m

/-- **Linear slope kills every square-root budget.** If memory grows with slope at least
`s > 0` bits per item, then no budget `a + c * sqrt k` holds for all `k`. -/
theorem linear_slope_no_sublinear (mem : ℕ → ℕ) (s : ℕ) (hs : 0 < s)
    (lower : ∀ k, k * s ≤ mem k) : ¬ ∃ a c : ℕ, ∀ k, mem k ≤ a + c * Nat.sqrt k := by
  rintro ⟨a, c, up⟩
  have h1 := lower ((a + c + 1) ^ 2)
  have h2 := up ((a + c + 1) ^ 2)
  rw [Nat.sqrt_eq'] at h2
  have h3 : (a + c + 1) ^ 2 ≤ (a + c + 1) ^ 2 * s := Nat.le_mul_of_pos_right _ hs
  have h4 : a + c * (a + c + 1) < (a + c + 1) ^ 2 := by
    nlinarith [Nat.zero_le (a * a), Nat.zero_le (a * c)]
  linarith

/-- **Independent cores have linear memory.** Any family of exact stores for `k`
independent cores (`2^(k r^2 b) <= n_k` codewords, forced by `stacked_rank_exact`) has
bit size with slope `r^2 b`, so it admits no `a + c * sqrt k` budget. -/
theorem independent_memory_linear (r b : ℕ) (hr : 0 < r) (hb : 0 < b) (n : ℕ → ℕ)
    (exact : ∀ k, 2 ^ (k * (r * r) * b) ≤ n k) :
    ¬ ∃ a c : ℕ, ∀ k, Nat.log 2 (n k) ≤ a + c * Nat.sqrt k := by
  refine linear_slope_no_sublinear (fun k => Nat.log 2 (n k)) (r * r * b) (by positivity) ?_
  intro k
  have h := bits_of_codewords (exact k)
  calc k * (r * r * b) = k * (r * r) * b := by ring
    _ ≤ Nat.log 2 (n k) := h

/-- Witness: at `r = 16`, `b = 16` the slope is 4096 bits per independent core, and the
square-root budget `10 + 2 sqrt k` is already violated at `k = 1`. -/
theorem slope_witness : (1 * (16 * 16) * 16 : ℕ) = 4096 ∧ 10 + 2 * Nat.sqrt 1 < 1 * 4096 := by
  refine ⟨by norm_num, ?_⟩
  rw [Nat.sqrt_one]
  norm_num

/-! ## Part C. Two-sided sharing frontier and the `O(#concepts)` deduplication bound -/

/-- **Strict ceiling.** Separate storage `k r S` vs two-sided `r S + k r^2` (`S = d + d'`):
the ratio is strictly below `S / r` for every `k`. -/
theorem two_sided_ceiling (k r S : ℕ) (hr : 0 < r) (hS : 0 < S) :
    k * r * S * r < S * (r * S + k * (r * r)) := by
  have hpos : 0 < S * (r * S) := by positivity
  have e : S * (r * S + k * (r * r)) = k * r * S * r + S * (r * S) := by ring
  rw [e]
  exact Nat.lt_add_of_pos_right hpos

/-- **Exact ratio law.** At `k = S m` skills the ratio is exactly `S m / (1 + m r)`. -/
theorem two_sided_ratio_exact (m r S : ℕ) :
    (S * m) * r * S * (1 + m * r) = S * m * (r * S + (S * m) * (r * r)) := by
  ring

/-- **The ceiling is approached.** Every integer rate `q` with `q r < S` is strictly beaten
at `k = S (q + 1)`: `q * two_sided < separate`. -/
theorem two_sided_approach (q r S : ℕ) (hr : 0 < r) (hS : 0 < S) (h : q * r + 1 ≤ S) :
    q * (r * S + S * (q + 1) * (r * r)) < S * (q + 1) * r * S := by
  have key : q + q * (q + 1) * r < (q + 1) * S := by
    nlinarith [Nat.mul_le_mul_left (q + 1) h]
  have hrS : 0 < r * S := by positivity
  calc q * (r * S + S * (q + 1) * (r * r)) = (q + q * (q + 1) * r) * (r * S) := by ring
    _ < (q + 1) * S * (r * S) := mul_lt_mul_of_pos_right key hrS
    _ = S * (q + 1) * r * S := by ring

/-- Witness: `d = d' = 4096`, `r = 16`. Ceiling 512x; at `k = 50` the ratio lies in
`[45, 46)`; at `k = 8192 * 64` it exceeds 504x. -/
theorem frontier_witness :
    45 * (16 * 8192 + 50 * (16 * 16)) ≤ 50 * 16 * 8192 ∧
    50 * 16 * 8192 < 46 * (16 * 8192 + 50 * (16 * 16)) ∧
    504 * (16 * 8192 + (8192 * 64) * (16 * 16)) < (8192 * 64) * 16 * 8192 := by
  norm_num

/-- Number of distinct concepts (distinct cores) used by `k` skills. -/
def concepts {k : ℕ} {α : Type} [DecidableEq α] (f : Fin k → α) : ℕ :=
  (Finset.univ.image f).card

/-- **Deduplication upper bound (achievability).** A table of `concepts f` cores and one
pointer per skill reconstruct every skill exactly. -/
theorem dedup_exact {k : ℕ} {α : Type} [DecidableEq α] (f : Fin k → α) :
    ∃ (table : Fin (concepts f) → α) (idx : Fin k → Fin (concepts f)),
      ∀ t, table (idx t) = f t := by
  unfold concepts
  let s := Finset.univ.image f
  let e := s.equivFin
  refine ⟨fun i => (e.symm i).1,
    fun t => e ⟨f t, Finset.mem_image_of_mem f (Finset.mem_univ t)⟩, ?_⟩
  intro t
  simp

theorem concepts_le {k : ℕ} {α : Type} [DecidableEq α] (f : Fin k → α) : concepts f ≤ k := by
  unfold concepts
  simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := f)

/-- **`k!` order invariance.** Relabelling the skills never changes the concept count. -/
theorem concepts_perm {k : ℕ} {α : Type} [DecidableEq α] (f : Fin k → α)
    (σ : Equiv.Perm (Fin k)) : concepts (f ∘ σ) = concepts f := by
  unfold concepts
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨a, h⟩
    exact ⟨σ a, h⟩
  · rintro ⟨a, h⟩
    exact ⟨σ.symm a, by simp [h]⟩

/-- Bit cost of the deduplicated two-sided store: shared factors, `c` cores, `k` pointers
of `p` bits each. Linear in `k` with slope `p` (not `r^2 b`). -/
def dedupBits (d d' r b c k p : ℕ) : ℕ := (d + d') * r * b + c * (r * r) * b + k * p

/-- **Frontier sandwich.** The core table alone needs the stacked-rank floor `c r^2 b` when
the `c` concepts are independent (Part A with `k := c`), and the deduplicated store costs
at most that floor plus shared factors and pointers; with `c <= k` it never exceeds the
undeduplicated two-sided store with the same pointers. -/
theorem dedup_sandwich (d d' r b c k p : ℕ) (hc : c ≤ k) :
    c * (r * r) * b ≤ dedupBits d d' r b c k p ∧
      dedupBits d d' r b c k p ≤ dedupBits d d' r b k k p := by
  unfold dedupBits
  constructor
  · omega
  · have : c * (r * r) * b ≤ k * (r * r) * b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    omega

/-- Witness: 50 skills over 10 concepts, `d = d' = 4096`, `r = b = 16`, 4-bit pointers:
the deduplicated store is more than 49x below separate LoRA storage. -/
theorem dedup_witness :
    49 * dedupBits 4096 4096 16 16 10 50 4 < 50 * ((4096 + 4096) * 16) * 16 := by
  norm_num [dedupBits]

/-! ## Part D. Zero-shot impossibility for independent cores -/

/-- **Exact zero-shot success rate.** For any predictor of an unseen item from the seen
ones, the number of (seen, unseen) families on which it is right, times `|β|`, equals
the number of all families: success rate exactly `1 / |β|`. -/
theorem zero_shot_exact_rate {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (pred : α → β) :
    Fintype.card {p : α × β // pred p.1 = p.2} * Fintype.card β = Fintype.card (α × β) := by
  have e : {p : α × β // pred p.1 = p.2} ≃ α :=
    { toFun := fun p => p.1.1
      invFun := fun a => ⟨(a, pred a), rfl⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only at h
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]

/-- **Zero-shot impossibility.** If the unseen alphabet has two values, every predictor is
wrong on some family. -/
theorem zero_shot_impossible {α β : Type} [Nonempty α] (pred : α → β)
    (two : ∃ x y : β, x ≠ y) : ∃ p : α × β, pred p.1 ≠ p.2 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨x, y, hxy⟩ := two
  by_cases h : pred a = x
  · exact ⟨(a, y), by rw [h]; exact hxy⟩
  · exact ⟨(a, x), h⟩

/-- Specialisation to cores: an unseen independent `b`-bit `r x r` core can never be
predicted zero-shot from any number of seen cores (`r, b > 0`). -/
theorem zero_shot_core_impossible (m r b : ℕ) (hr : 0 < r) (hb : 0 < b)
    (pred : (Fin m → Core r b) → Core r b) :
    ∃ p : (Fin m → Core r b) × Core r b, pred p.1 ≠ p.2 := by
  refine zero_shot_impossible pred ?_
  have h1 : 1 < Fintype.card (Core r b) := by
    rw [card_core]
    exact Nat.one_lt_two_pow (by positivity)
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card h1
  exact ⟨x, y, hxy⟩

/-- **Necessity countermodel (independence is needed).** If the unseen skill reuses a seen
concept (a pointer, `log2 c` bits), zero-shot transfer is exact on every such family. -/
theorem pointer_transfer {m : ℕ} {β : Type} (i : Fin m) (seen : Fin m → β) (u : β)
    (reuse : u = seen i) : (fun s : Fin m → β => s i) seen = u := by
  simp [reuse]

/-- Witness: one seen and one unseen 1-bit `1 x 1` core. Of the 4 families, a predictor is
right on exactly 2. -/
theorem zero_shot_witness (pred : (Fin 1 → Core 1 1) → Core 1 1) :
    Fintype.card {p : (Fin 1 → Core 1 1) × Core 1 1 // pred p.1 = p.2} = 2 := by
  have h := zero_shot_exact_rate pred
  rw [Fintype.card_prod, card_cores, card_core] at h
  norm_num at h
  omega

/-! ## Part E. e-LOND: FDR <= alpha for every sound online rule -/

/-- Online discovery count of a rule `rule t D` (decision at step `t` given the number `D`
of discoveries before `t`). The rule sees only the past: it is causal by construction. -/
def disc (rule : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => disc rule t + if rule t (disc rule t) then 1 else 0

/-- Rejection indicator at step `t`. -/
def ind (rule : ℕ → ℕ → Bool) (t : ℕ) : ℝ := if rule t (disc rule t) then 1 else 0

theorem disc_zero (rule : ℕ → ℕ → Bool) : disc rule 0 = 0 := rfl

theorem disc_succ (rule : ℕ → ℕ → Bool) (t : ℕ) :
    disc rule (t + 1) = disc rule t + if rule t (disc rule t) then 1 else 0 := rfl

/-- Soundness of a rule against e-values `e` at level `alpha` with weights `gamma`:
rejecting at `t` with `D` prior discoveries forces `alpha gamma_t (D+1) e_t >= 1`. -/
def Sound (alpha : ℝ) (gamma e : ℕ → ℝ) (rule : ℕ → ℕ → Bool) : Prop :=
  ∀ t D, rule t D = true → 1 ≤ alpha * gamma t * ((D : ℝ) + 1) * e t

/-- The exact e-LOND rule: reject iff `e_t >= 1 / (alpha gamma_t (D+1))`. -/
def elondRule (alpha : ℝ) (gamma e : ℕ → ℝ) (t D : ℕ) : Bool :=
  decide (1 ≤ alpha * gamma t * ((D : ℝ) + 1) * e t)

/-- The engine's capped rule: `alpha_t = min(1, .)` means reject iff `e_t >= 1` **and**
`e_t >= 1/(alpha gamma_t (D+1))`. -/
def cappedRule (alpha : ℝ) (gamma e : ℕ → ℝ) (t D : ℕ) : Bool :=
  decide (1 ≤ e t ∧ 1 ≤ alpha * gamma t * ((D : ℝ) + 1) * e t)

theorem elond_sound (alpha : ℝ) (gamma e : ℕ → ℝ) : Sound alpha gamma e (elondRule alpha gamma e) :=
  fun t D h => by simpa [elondRule] using h

theorem capped_sound (alpha : ℝ) (gamma e : ℕ → ℝ) :
    Sound alpha gamma e (cappedRule alpha gamma e) :=
  fun t D h => by
    simp only [cappedRule, decide_eq_true_eq] at h
    exact h.2

/-- Any rule that additionally requires an extra stop condition (futility stop, budget
exhaustion, wall-clock) stays sound. -/
theorem sound_and (alpha : ℝ) (gamma e : ℕ → ℝ) (rule : ℕ → ℕ → Bool) (extra : ℕ → ℕ → Bool)
    (h : Sound alpha gamma e rule) : Sound alpha gamma e (fun t D => extra t D && rule t D) :=
  fun t D hr => h t D (by simp only [Bool.and_eq_true] at hr; exact hr.2)

theorem disc_mono (rule : ℕ → ℕ → Bool) {t s : ℕ} (h : t ≤ s) : disc rule t ≤ disc rule s := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (by rw [disc]; exact Nat.le_add_right _ _)

/-- False discovery proportion at horizon `N` with null flags `H`. -/
def fdp (rule : ℕ → ℕ → Bool) (H : ℕ → Bool) (N : ℕ) : ℝ :=
  (∑ t ∈ (range N).filter (fun t => H t = true), ind rule t) / max (disc rule N : ℝ) 1

theorem fdp_all (rule : ℕ → ℕ → Bool) (N : ℕ) :
    fdp rule (fun _ => true) N = (∑ t ∈ range N, ind rule t) / max (disc rule N : ℝ) 1 := by
  unfold fdp
  rw [Finset.filter_true_of_mem (fun _ _ => rfl)]

/-- **Key pointwise inequality.** A rejection at `t < N` costs at most `alpha gamma_t e_t`
of FDP, whatever happens later. -/
theorem ind_div_le {alpha : ℝ} {gamma e : ℕ → ℝ} {rule : ℕ → ℕ → Bool}
    (hs : Sound alpha gamma e rule) (hα : 0 ≤ alpha) {t N : ℕ} (hγ : 0 ≤ gamma t)
    (he : 0 ≤ e t) (ht : t < N) :
    ind rule t / max (disc rule N : ℝ) 1 ≤ alpha * gamma t * e t := by
  unfold ind
  split_ifs with hr
  · have h2 : disc rule (t + 1) = disc rule t + 1 := by
      rw [disc_succ, ite_eq_left hr]
    have h1 : disc rule t + 1 ≤ disc rule N := by
      rw [← h2]
      exact disc_mono rule ht
    have hD : (disc rule t : ℝ) + 1 ≤ max (disc rule N : ℝ) 1 :=
      le_trans (by exact_mod_cast h1) (le_max_left _ _)
    have hpos : (0 : ℝ) < max (disc rule N : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [div_le_iff₀ hpos]
    calc (1 : ℝ) ≤ alpha * gamma t * ((disc rule t : ℝ) + 1) * e t := hs t _ hr
      _ = alpha * gamma t * e t * ((disc rule t : ℝ) + 1) := by ring
      _ ≤ alpha * gamma t * e t * max (disc rule N : ℝ) 1 :=
          mul_le_mul_of_nonneg_left hD (mul_nonneg (mul_nonneg hα hγ) he)
  · rw [zero_div]
    exact mul_nonneg (mul_nonneg hα hγ) he

/-- **Pointwise FDP bound (every realization).** -/
theorem fdp_le {alpha : ℝ} {gamma e : ℕ → ℝ} {rule : ℕ → ℕ → Bool}
    (hs : Sound alpha gamma e rule) (hα : 0 ≤ alpha) (hγ : ∀ t, 0 ≤ gamma t)
    (he : ∀ t, 0 ≤ e t) (H : ℕ → Bool) (N : ℕ) :
    fdp rule H N ≤ ∑ t ∈ range N, alpha * gamma t * (if H t = true then e t else 0) := by
  unfold fdp
  rw [Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro t ht
  rw [Finset.mem_range] at ht
  split_ifs with hH
  · exact ind_div_le hs hα (hγ t) (he t) ht
  · simp

/-- False discovery rate on a finite probability space `(Ω, P)`; e-values `e ω`, rule
`rule ω` and the (possibly random, adaptively generated) null flags `H ω` all depend on
the outcome. -/
def fdr {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (rule : Ω → ℕ → ℕ → Bool) (H : Ω → ℕ → Bool)
    (N : ℕ) : ℝ :=
  ∑ ω, P ω * fdp (rule ω) (H ω) N

/-- **e-LOND FDR control (sharp, arbitrary dependence, random nulls).** If every rule is
sound for its realization, `sum_{t<N} gamma_t <= 1`, and each null-restricted e-value has
mean at most one (`E[e_t 1{t null}] <= 1`), then `FDR <= alpha`. No independence between
e-values, and no fixed null set, is assumed. -/
theorem elond_fdr_le {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (alpha : ℝ) (gamma : ℕ → ℝ)
    (e : Ω → ℕ → ℝ) (rule : Ω → ℕ → ℕ → Bool) (H : Ω → ℕ → Bool) (N : ℕ)
    (hP : ∀ ω, 0 ≤ P ω) (hα : 0 ≤ alpha) (hγ : ∀ t, 0 ≤ gamma t)
    (hsum : ∑ t ∈ range N, gamma t ≤ 1) (he : ∀ ω t, 0 ≤ e ω t)
    (hs : ∀ ω, Sound alpha gamma (e ω) (rule ω))
    (hnull : ∀ t, ∑ ω, P ω * (if H ω t = true then e ω t else 0) ≤ 1) :
    fdr P rule H N ≤ alpha := by
  unfold fdr
  calc ∑ ω, P ω * fdp (rule ω) (H ω) N
      ≤ ∑ ω, P ω * ∑ t ∈ range N, alpha * gamma t * (if H ω t = true then e ω t else 0) := by
        apply Finset.sum_le_sum
        intro ω _
        exact mul_le_mul_of_nonneg_left (fdp_le (hs ω) hα hγ (he ω) (H ω) N) (hP ω)
    _ = ∑ t ∈ range N, alpha * gamma t *
          ∑ ω, P ω * (if H ω t = true then e ω t else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro ω _
        ring
    _ ≤ ∑ t ∈ range N, alpha * gamma t * 1 := by
        apply Finset.sum_le_sum
        intro t _
        exact mul_le_mul_of_nonneg_left (hnull t) (mul_nonneg hα (hγ t))
    _ = alpha * ∑ t ∈ range N, gamma t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
    _ ≤ alpha * 1 := mul_le_mul_of_nonneg_left hsum hα
    _ = alpha := mul_one alpha

/-- **Population zero-regression gate.** Reading null `t` as "candidate `t` regresses on
the population", the expected fraction of accepted candidates that regress is at most
`alpha`, for the exact e-LOND rule and for the engine's capped rule alike. -/
theorem population_zero_regression_gate {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (alpha : ℝ)
    (gamma : ℕ → ℝ) (e : Ω → ℕ → ℝ) (regresses : Ω → ℕ → Bool) (N : ℕ)
    (hP : ∀ ω, 0 ≤ P ω) (hα : 0 ≤ alpha) (hγ : ∀ t, 0 ≤ gamma t)
    (hsum : ∑ t ∈ range N, gamma t ≤ 1) (he : ∀ ω t, 0 ≤ e ω t)
    (hnull : ∀ t, ∑ ω, P ω * (if regresses ω t = true then e ω t else 0) ≤ 1) :
    fdr P (fun ω => elondRule alpha gamma (e ω)) regresses N ≤ alpha ∧
      fdr P (fun ω => cappedRule alpha gamma (e ω)) regresses N ≤ alpha :=
  ⟨elond_fdr_le P alpha gamma e _ regresses N hP hα hγ hsum he
      (fun ω => elond_sound alpha gamma (e ω)) hnull,
    elond_fdr_le P alpha gamma e _ regresses N hP hα hγ hsum he
      (fun ω => capped_sound alpha gamma (e ω)) hnull⟩

/-- Attaining world for the sharpness witness. -/
def Psharp : Bool → ℝ := fun ω => if ω then 1 / 4 else 3 / 4
def esharp : Bool → ℕ → ℝ := fun ω _ => if ω then 4 else 0
def gsharp : ℕ → ℝ := fun t => if t = 0 then 1 else 0
/-- The exact e-LOND rule at `alpha = 1/4` in each world. -/
def Rsharp (ω : Bool) : ℕ → ℕ → Bool := elondRule (1 / 4) gsharp (esharp ω)

theorem fdp_sharp (a : Bool) : fdp (Rsharp a) (fun _ => true) 1 = if a = true then 1 else 0 := by
  have h0 : Rsharp a 0 0 = a := by
    cases a <;> norm_num [Rsharp, elondRule, gsharp, esharp]
  simp only [fdp_all, Finset.sum_range_one, ind, disc_succ, disc_zero, h0]
  cases a <;> norm_num

/-- **Sharpness (`Upper == Lower`).** One null test, `gamma_0 = 1`, an e-value worth `4`
with probability `1/4`: the e-LOND gate at `alpha = 1/4` has FDR exactly `1/4`, and all
hypotheses of `elond_fdr_le` hold (null mean exactly `1`, `sum gamma = 1`). -/
theorem elond_sharp :
    fdr Psharp Rsharp (fun _ _ => true) 1 = 1 / 4 ∧
      (∑ ω, Psharp ω * (if (fun _ _ => true : Bool → ℕ → Bool) ω 0 = true then esharp ω 0
        else 0)) = 1 ∧ ∑ t ∈ range 1, gsharp t = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fdr, Fintype.sum_bool, fdp_sharp, fdp_sharp]
    norm_num [Psharp]
  · rw [Fintype.sum_bool]
    norm_num [Psharp, esharp]
  · simp [gsharp]

/-- Countermodel world: two independent fair coins. -/
def Pcoin : Bool × Bool → ℝ := fun _ => 1 / 4
def ecoin : Bool × Bool → ℕ → ℝ := fun ω t =>
  if t = 0 then (if ω.1 then 2 else 0) else (if ω.2 then 2 else 0)
/-- Constant weights `gamma_t = 1` (not summable to `<= 1`) at `alpha = 1/2`. -/
def Rcoin (ω : Bool × Bool) : ℕ → ℕ → Bool := elondRule (1 / 2) (fun _ => 1) (ecoin ω)

theorem fdp_coin (a b : Bool) :
    fdp (Rcoin (a, b)) (fun _ => true) 2 = if a = true ∨ b = true then 1 else 0 := by
  have h0 : Rcoin (a, b) 0 0 = a := by
    cases a <;> norm_num [Rcoin, elondRule, ecoin]
  have h1 : ∀ D : ℕ, Rcoin (a, b) 1 D = b := by
    intro D
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    cases b
    · apply decide_eq_false
      show ¬ ((1 : ℝ) ≤ 1 / 2 * 1 * ((D : ℝ) + 1) * ecoin (a, false) 1)
      simp [ecoin]
    · apply decide_eq_true
      show (1 : ℝ) ≤ 1 / 2 * 1 * ((D : ℝ) + 1) * ecoin (a, true) 1
      norm_num [ecoin]
      nlinarith
  simp only [fdp_all, Finset.sum_range_succ, Finset.sum_range_zero, ind, disc_succ, disc_zero,
    h0, h1]
  cases a <;> cases b <;> norm_num

/-- **Necessity countermodel (summability is needed).** With constant weights
`gamma_t = 1` (so `sum gamma = 2 > 1`), two valid null e-values (mean exactly `1`) and
`alpha = 1/2`, the rule has FDR `3/4 > 1/2`. -/
theorem constant_level_breaks :
    fdr Pcoin Rcoin (fun _ _ => true) 2 = 3 / 4 ∧
      (∀ t, t < 2 → ∑ ω, Pcoin ω * ecoin ω t = 1) ∧ (1 / 2 : ℝ) < 3 / 4 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [fdr, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
      fdp_coin, fdp_coin, fdp_coin, fdp_coin]
    norm_num [Pcoin]
  · intro t ht
    interval_cases t <;> simp [Pcoin, ecoin, Fintype.sum_prod_type] <;> norm_num

/-! ## Part F. Composite gate: MDL odometer with an evidence leg -/

/-- A consolidated library: description length and per-task loss. -/
structure Lib where
  dl : ℕ
  loss : ℕ → ℕ

/-- Composite gate: evidence leg (e-LOND discovery) **and** strict MDL drop **and** no
regression on the first `T` gate-set tasks. -/
def egate (T : ℕ) (ev : Bool) (cur cand : Lib) : Bool :=
  ev && decide (cand.dl < cur.dl) && decide (∀ i, i < T → cand.loss i ≤ cur.loss i)

theorem egate_spec (T : ℕ) (ev : Bool) (s p : Lib) :
    egate T ev s p = true ↔ ev = true ∧ p.dl < s.dl ∧ ∀ i, i < T → p.loss i ≤ s.loss i := by
  simp [egate, and_assoc]

/-- Run the composite gate over a proposal stream; `ev i` is the evidence for proposal `i`. -/
def runE (T : ℕ) (ev : ℕ → Bool) : ℕ → Lib → List Lib → Lib × ℕ
  | _, s, [] => (s, 0)
  | i, s, p :: ps =>
    if egate T (ev i) s p then ((runE T ev (i + 1) p ps).1, (runE T ev (i + 1) p ps).2 + 1)
    else runE T ev (i + 1) s ps

/-- **Odometer for every evidence stream.** Accepted + final DL <= initial DL. -/
theorem odometer_e (T : ℕ) (ev : ℕ → Bool) :
    ∀ (ps : List Lib) (i : ℕ) (s : Lib),
      (runE T ev i s ps).2 + (runE T ev i s ps).1.dl ≤ s.dl := by
  intro ps
  induction ps with
  | nil => intro i s; simp [runE]
  | cons p ps ih =>
    intro i s
    by_cases hg : egate T (ev i) s p = true
    · have hdl := ((egate_spec T _ s p).1 hg).2.1
      have h1 := ih (i + 1) p
      simp only [runE, hg, ↓reduceIte]
      omega
    · simp only [runE, hg]
      exact ih (i + 1) s

/-- **Gate-set zero regression for every evidence stream.** -/
theorem no_regression_e (T : ℕ) (ev : ℕ → Bool) :
    ∀ (ps : List Lib) (i : ℕ) (s : Lib) (j : ℕ), j < T →
      (runE T ev i s ps).1.loss j ≤ s.loss j := by
  intro ps
  induction ps with
  | nil => intro i s j _; simp [runE]
  | cons p ps ih =>
    intro i s j hj
    by_cases hg : egate T (ev i) s p = true
    · have hl := ((egate_spec T _ s p).1 hg).2.2 j hj
      simp only [runE, hg, ↓reduceIte]
      exact le_trans (ih (i + 1) p j hj) hl
    · simp only [runE, hg]
      exact ih (i + 1) s j hj

/-- Number of evidence certificates issued along a stream, starting at index `i`. -/
def evCount (ev : ℕ → Bool) : ℕ → List Lib → ℕ
  | _, [] => 0
  | i, _ :: ps => (if ev i then 1 else 0) + evCount ev (i + 1) ps

/-- **Accepted count is bounded by evidence.** The composite gate never accepts more
proposals than the evidence leg (e-LOND discoveries) certifies. -/
theorem accepted_le_evidence (T : ℕ) (ev : ℕ → Bool) :
    ∀ (ps : List Lib) (i : ℕ) (s : Lib), (runE T ev i s ps).2 ≤ evCount ev i ps := by
  intro ps
  induction ps with
  | nil => intro i s; simp [runE, evCount]
  | cons p ps ih =>
    intro i s
    cases hge : egate T (ev i) s p
    · have h1 := ih (i + 1) s
      rw [runE, evCount, hge, ite_eq_right Bool.false_ne_true]
      split_ifs <;> omega
    · have hev := ((egate_spec T _ s p).1 hge).1
      have h1 := ih (i + 1) p
      rw [runE, evCount, hge, ite_eq_left rfl, hev, ite_eq_left rfl]
      show (runE T ev (i + 1) p ps).2 + 1 ≤ 1 + evCount ev (i + 1) ps
      omega

/-- **Countermodel (gate-set zero regression is not population zero regression).** With
evidence switched off (`ev = true`), the gate accepts a compression that keeps the
gate-set task 0 at loss 1 but raises out-of-gate task 1 from 1 to 9. -/
theorem gateset_not_population :
    (runE 1 (fun _ => true) 0 ⟨2, fun _ => 1⟩ [⟨1, fun i => if i = 0 then 1 else 9⟩]).2 = 1 ∧
      (runE 1 (fun _ => true) 0 ⟨2, fun _ => 1⟩
        [⟨1, fun i => if i = 0 then 1 else 9⟩]).1.loss 1 = 9 := by
  decide

/-- **Composite witness.** The evidence leg refuses an admissible compression at index 0
(no discovery), then accepts the next one: accepted 1, final DL 1, odometer `1 + 1 <= 3`. -/
theorem egate_witness :
    (runE 2 (fun i => decide (i ≠ 0)) 0 ⟨3, fun _ => 4⟩ [⟨2, fun _ => 4⟩, ⟨1, fun _ => 3⟩]).2 = 1 ∧
      (runE 2 (fun i => decide (i ≠ 0)) 0 ⟨3, fun _ => 4⟩
        [⟨2, fun _ => 4⟩, ⟨1, fun _ => 3⟩]).1.dl = 1 := by
  decide

end

end JubileeV6.M35

#print axioms JubileeV6.M35.card_core
#print axioms JubileeV6.M35.card_cores
#print axioms JubileeV6.M35.lift_injective
#print axioms JubileeV6.M35.recover
#print axioms JubileeV6.M35.adapter_injective
#print axioms JubileeV6.M35.stacked_rank_exact
#print axioms JubileeV6.M35.rank_deficient_collapse
#print axioms JubileeV6.M35.collapse_beats_floor
#print axioms JubileeV6.M35.tall_left_inverse
#print axioms JubileeV6.M35.stacked_witness
#print axioms JubileeV6.M35.bits_of_codewords
#print axioms JubileeV6.M35.bits_exact
#print axioms JubileeV6.M35.linear_slope_no_sublinear
#print axioms JubileeV6.M35.independent_memory_linear
#print axioms JubileeV6.M35.slope_witness
#print axioms JubileeV6.M35.two_sided_ceiling
#print axioms JubileeV6.M35.two_sided_ratio_exact
#print axioms JubileeV6.M35.two_sided_approach
#print axioms JubileeV6.M35.frontier_witness
#print axioms JubileeV6.M35.dedup_exact
#print axioms JubileeV6.M35.concepts_le
#print axioms JubileeV6.M35.concepts_perm
#print axioms JubileeV6.M35.dedup_sandwich
#print axioms JubileeV6.M35.dedup_witness
#print axioms JubileeV6.M35.zero_shot_exact_rate
#print axioms JubileeV6.M35.zero_shot_impossible
#print axioms JubileeV6.M35.zero_shot_core_impossible
#print axioms JubileeV6.M35.pointer_transfer
#print axioms JubileeV6.M35.zero_shot_witness
#print axioms JubileeV6.M35.elond_sound
#print axioms JubileeV6.M35.capped_sound
#print axioms JubileeV6.M35.sound_and
#print axioms JubileeV6.M35.disc_zero
#print axioms JubileeV6.M35.disc_succ
#print axioms JubileeV6.M35.disc_mono
#print axioms JubileeV6.M35.fdp_all
#print axioms JubileeV6.M35.ind_div_le
#print axioms JubileeV6.M35.fdp_le
#print axioms JubileeV6.M35.elond_fdr_le
#print axioms JubileeV6.M35.population_zero_regression_gate
#print axioms JubileeV6.M35.fdp_sharp
#print axioms JubileeV6.M35.elond_sharp
#print axioms JubileeV6.M35.fdp_coin
#print axioms JubileeV6.M35.constant_level_breaks
#print axioms JubileeV6.M35.egate_spec
#print axioms JubileeV6.M35.odometer_e
#print axioms JubileeV6.M35.no_regression_e
#print axioms JubileeV6.M35.accepted_le_evidence
#print axioms JubileeV6.M35.gateset_not_population
#print axioms JubileeV6.M35.egate_witness