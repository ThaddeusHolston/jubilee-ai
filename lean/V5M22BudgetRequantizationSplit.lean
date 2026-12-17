import Mathlib

/-!
# V5-M22 — Lossy Re-Quantization Semigroup, Optimal Integer Split (B_rev + B_cons = B) & Loss Transfer

Jubilee AI v5.0 · Operation Complete Horizon · Stage-2 Miner V5-M22 (Claude, queue slot 12/21),
Pillar 4. Lean 4.36.0 + Mathlib. No proof holes, no added axioms, no compiler-trusted evaluation
(`native_decide` / `implemented_by` are not used). The axiom audit at the end prints the axioms of
every headline theorem.

This file builds on Stage-1 scout V5-C04 (`scout_seed.lean`) and closes the four items that scout
left to M22, plus the loss-transfer item, all on the dyadic task taxonomy:

* §1 `dd`, `dd_le_iff`, `dd_ultra` — the dyadic taxonomy as an ultrametric on all of `ℕ`
  (no depth bound; defined by `Nat.find`, a different construction from V5-C04's `tree`).
* §2 `fold_commutes`  — `fold (Q e T) = Q (e+1) T`;
  `requant_semigroup` — `fold^[i] ∘ fold^[j] = fold^[i+j]` on states and `= Q (e+i+j)`;
  `stream_exact`      — any interleaving of arrivals and compactions ends in
                         `Q (e₀ + #compactions) (set of arrivals)` (schedule-free).
* §3 `fold_certificate_exact` — after a fold the two-sided certificate is `e+1`, and NO decoder
  of the folded state certifies `e` (exactly one level lost), also inside a finite taxonomy.
* §4 `split_tax_le_one_byte` — separate zones cost at most one byte more than a joint code, at
  the level of state counts; `split_tax_bits_exact` — exact characterization of when the tax is 1;
  `split_tax_real` — the real-ceiling form; `tax_sharp` — the byte is really paid.
* §5 `optimal_split_exact`, `optimal_split_set` — the exact minimax split `B_rev + B_cons = B`
  given the revocable count (and so given `ρ`): `B_rev* = r*` and the full set of optimal splits
  is the integer interval `[r*, B − c*]`; `split_moves_with_rho` — `r*` is monotone in `ρ`.
* §6 `loss_transfer`, `certified_loss_at_optimal_split` — under an ultrametric-Lipschitz loss
  `|ℓ x − ℓ y| ≤ λ g(d(x,y))`, retained loss ≤ `λ g(ε*)`; `loss_transfer_tight` — equality.
* §7 `m22_realizability_witness` — one concrete, non-degenerate instance satisfying every
  hypothesis at once (16-record universe, depth-4 taxonomy, B = 3 bytes, λ = 3).

Anti-duplication: V5-C04 proves `exact_set_code`, `epsStar_exact`, `zone1_exact_law`,
`consolidate_perm`; this file proves none of those again. It uses their state-count criterion
`V N K ≤ S` (here `Vol N K ≤ 256^B`, `Vol` = V5-C04's `V_eq_sum_choose` right-hand side) as the
definition of feasibility and adds the dynamics (fold, stream), the byte arithmetic (tax), the
allocation (split) and the loss transfer.
-/

set_option autoImplicit false

namespace V5M22

open Finset

/-! ## §1 The dyadic task taxonomy as an ultrametric on `ℕ` -/

theorem lt_two_pow' : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    rw [pow_succ]
    have := lt_two_pow' n
    omega

/-- Dyadic blocks are nested: agreeing at level `e` implies agreeing at every level `e + k`. -/
theorem block_add (x y e k : ℕ) (h : x / 2 ^ e = y / 2 ^ e) :
    x / 2 ^ (e + k) = y / 2 ^ (e + k) := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

theorem block_mono {x y e f : ℕ} (hef : e ≤ f) (h : x / 2 ^ e = y / 2 ^ e) :
    x / 2 ^ f = y / 2 ^ f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hef
  exact block_add x y e k h

theorem block_exists (x y : ℕ) : ∃ e, x / 2 ^ e = y / 2 ^ e := by
  refine ⟨x + y, ?_⟩
  have hx : x < 2 ^ (x + y) :=
    lt_of_lt_of_le (lt_two_pow' x) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hy : y < 2 ^ (x + y) :=
    lt_of_lt_of_le (lt_two_pow' y) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]

/-- Dyadic (lowest-common-ancestor) distance on task descriptors `x y : ℕ`. -/
def dd (x y : ℕ) : ℕ := Nat.find (block_exists x y)

/-- Balls of `dd` are exactly the dyadic blocks. -/
theorem dd_le_iff (x y e : ℕ) : dd x y ≤ e ↔ x / 2 ^ e = y / 2 ^ e := by
  unfold dd
  rw [Nat.find_le_iff]
  exact ⟨fun ⟨_, hm, h⟩ => block_mono hm h, fun h => ⟨e, le_rfl, h⟩⟩

theorem dd_comm (x y : ℕ) : dd x y = dd y x :=
  le_antisymm ((dd_le_iff x y _).2 ((dd_le_iff y x _).1 le_rfl).symm)
    ((dd_le_iff y x _).2 ((dd_le_iff x y _).1 le_rfl).symm)

theorem dd_eq_zero_iff (x y : ℕ) : dd x y = 0 ↔ x = y := by
  rw [← Nat.le_zero, dd_le_iff]
  simp

@[simp] theorem dd_self (x : ℕ) : dd x x = 0 := (dd_eq_zero_iff x x).2 rfl

/-- The strong (ultrametric) triangle inequality. -/
theorem dd_ultra (x y z : ℕ) : dd x z ≤ max (dd x y) (dd y z) := by
  rw [dd_le_iff]
  exact ((dd_le_iff x y _).1 (le_max_left _ _)).trans ((dd_le_iff y z _).1 (le_max_right _ _))

/-! ## §2 Re-quantization: the fold semigroup and schedule-free streaming -/

/-- Consolidated Zone-2 state at scale `e`: the set of hit dyadic cells (the bitmap of V5-C04). -/
def Q (e : ℕ) (T : Finset ℕ) : Finset ℕ := T.image (fun x => x / 2 ^ e)

/-- Coarsen a stored state by `j` levels (OR-fold `2^j` adjacent cells). -/
def coarsen (j : ℕ) (s : Finset ℕ) : Finset ℕ := s.image (fun c => c / 2 ^ j)

/-- One lossy re-quantization step: OR adjacent cell pairs, `ε → ε + 1`. -/
def fold (s : Finset ℕ) : Finset ℕ := s.image (fun c => c / 2)

theorem div_pow_div (c a b : ℕ) : c / 2 ^ a / 2 ^ b = c / 2 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, pow_add]

theorem coarsen_Q (j e : ℕ) (T : Finset ℕ) : coarsen j (Q e T) = Q (e + j) T := by
  unfold coarsen Q
  rw [image_image]
  congr 1
  funext x
  exact div_pow_div x e j

theorem coarsen_coarsen (i j : ℕ) (s : Finset ℕ) :
    coarsen i (coarsen j s) = coarsen (j + i) s := by
  unfold coarsen
  rw [image_image]
  congr 1
  funext x
  exact div_pow_div x j i

theorem coarsen_zero (s : Finset ℕ) : coarsen 0 s = s := by
  unfold coarsen
  simp

theorem fold_eq_coarsen_one (s : Finset ℕ) : fold s = coarsen 1 s := by
  unfold fold coarsen
  simp

/-- **Re-quantization commutes with consolidation:** `fold_e(Q_e(T)) = Q_(e+1)(T)`. -/
theorem fold_commutes (e : ℕ) (T : Finset ℕ) : fold (Q e T) = Q (e + 1) T := by
  rw [fold_eq_coarsen_one, coarsen_Q]

theorem fold_iterate (j : ℕ) (s : Finset ℕ) : fold^[j] s = coarsen j s := by
  induction j with
  | zero => simp [coarsen_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, fold_eq_coarsen_one, coarsen_coarsen]

/-- **Semigroup law.** Folding `j` then `i` times equals folding `i + j` times, and both equal
direct consolidation at scale `e + j + i`. -/
theorem requant_semigroup (e i j : ℕ) (T : Finset ℕ) :
    fold^[i] (fold^[j] (Q e T)) = fold^[i + j] (Q e T) ∧
    fold^[i] (fold^[j] (Q e T)) = Q (e + j + i) T := by
  refine ⟨(Function.iterate_add_apply fold i j _).symm, ?_⟩
  rw [fold_iterate, fold_iterate, coarsen_Q, coarsen_Q]

/-- Stream events: a task arrival, or a lossy compaction (one fold). -/
inductive Ev where
  | arrive (x : ℕ)
  | compact

/-- One streaming step on the state `(current scale, stored cells)`. -/
def step (st : ℕ × Finset ℕ) : Ev → ℕ × Finset ℕ
  | .arrive x => (st.1, insert (x / 2 ^ st.1) st.2)
  | .compact => (st.1 + 1, fold st.2)

def arrivals : List Ev → Finset ℕ
  | [] => ∅
  | .arrive x :: l => insert x (arrivals l)
  | .compact :: l => arrivals l

def nCompact : List Ev → ℕ
  | [] => 0
  | .arrive _ :: l => nCompact l
  | .compact :: l => nCompact l + 1

theorem run_invariant : ∀ (evs : List Ev) (e : ℕ) (A : Finset ℕ),
    evs.foldl step (e, Q e A) =
      (e + nCompact evs, Q (e + nCompact evs) (A ∪ arrivals evs))
  | [], e, A => by simp [nCompact, arrivals]
  | .arrive x :: l, e, A => by
    rw [List.foldl_cons]
    have h : step (e, Q e A) (.arrive x) = (e, Q e (insert x A)) := by
      simp only [step, Q, image_insert]
    rw [h, run_invariant l e (insert x A)]
    simp only [nCompact, arrivals, insert_union, union_insert]
  | .compact :: l, e, A => by
    rw [List.foldl_cons]
    have h : step (e, Q e A) .compact = (e + 1, Q (e + 1) A) := by
      simp only [step, fold_commutes]
    rw [h, run_invariant l (e + 1) A]
    simp only [nCompact, arrivals]
    rw [show e + 1 + nCompact l = e + (nCompact l + 1) by omega]

/-- **Multi-stage compaction is exact and schedule-free.** Whatever the interleaving of arrivals
and compactions, the final state is the direct consolidation of all arrivals at scale
`e₀ + #compactions`. -/
theorem stream_exact (e0 : ℕ) (evs : List Ev) :
    evs.foldl step (e0, ∅) = (e0 + nCompact evs, Q (e0 + nCompact evs) (arrivals evs)) := by
  have h := run_invariant evs e0 ∅
  have h0 : Q e0 ∅ = ∅ := image_empty _
  rw [h0, empty_union] at h
  exact h

theorem stream_schedule_free (e0 : ℕ) (evs evs' : List Ev)
    (ha : arrivals evs = arrivals evs') (hc : nCompact evs = nCompact evs') :
    evs.foldl step (e0, ∅) = evs'.foldl step (e0, ∅) := by
  rw [stream_exact, stream_exact, ha, hc]

/-! ## §3 Certificates: exactly one level is lost per fold -/

/-- Decode stored cells at scale `e` to canonical representatives (left-most leaf). -/
def dec (e : ℕ) (s : Finset ℕ) : Finset ℕ := s.image (fun c => c * 2 ^ e)

/-- Two-sided Hausdorff distortion `≤ e` (nothing forgotten, nothing hallucinated). -/
def HausLe (e : ℕ) (A B : Finset ℕ) : Prop :=
  (∀ a ∈ A, ∃ b ∈ B, dd a b ≤ e) ∧ (∀ b ∈ B, ∃ a ∈ A, dd a b ≤ e)

/-- The canonical router: the stored skill serving task `x` at scale `e`. -/
def srv (e x : ℕ) : ℕ := x / 2 ^ e * 2 ^ e

theorem dd_srv (e x : ℕ) : dd x (srv e x) ≤ e := by
  rw [dd_le_iff, srv, Nat.mul_div_cancel _ (Nat.two_pow_pos e)]

theorem dec_Q (e : ℕ) (T : Finset ℕ) : dec e (Q e T) = T.image (srv e) := by
  unfold dec Q
  rw [image_image]
  rfl

theorem cert_Q (e : ℕ) (T : Finset ℕ) : HausLe e T (dec e (Q e T)) := by
  rw [dec_Q]
  refine ⟨fun a ha => ⟨srv e a, mem_image_of_mem _ ha, dd_srv e a⟩, fun b hb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
  exact ⟨a, ha, dd_srv e a⟩

/-- After a fold, the stored state still carries a two-sided certificate, at level `e + 1`. -/
theorem fold_certificate (e : ℕ) (T : Finset ℕ) :
    HausLe (e + 1) T (dec (e + 1) (fold (Q e T))) := by
  rw [fold_commutes]
  exact cert_Q _ _

/-- Every streamed state is certified at its own scale. -/
theorem stream_certified (e0 : ℕ) (evs : List Ev) :
    HausLe (e0 + nCompact evs) (arrivals evs)
      (dec (e0 + nCompact evs) (evs.foldl step (e0, ∅)).2) := by
  rw [stream_exact]
  exact cert_Q _ _

/-- A fold merges the two sibling cells `0` and `1` of scale `e`. -/
theorem fold_merges_siblings (e : ℕ) : fold (Q e {0}) = fold (Q e {2 ^ e}) := by
  simp [fold, Q, Nat.div_self (Nat.two_pow_pos e)]

/-- **Lower bound:** no decoder of the folded state certifies level `e` on both siblings. -/
theorem fold_no_level_e_certificate (e : ℕ) (D : Finset ℕ → Finset ℕ) :
    ¬ (HausLe e {0} (D (fold (Q e {0}))) ∧ HausLe e {2 ^ e} (D (fold (Q e {2 ^ e})))) := by
  rintro ⟨h1, h2⟩
  rw [← fold_merges_siblings] at h2
  obtain ⟨b, hb, hb0⟩ := h1.1 0 (mem_singleton_self 0)
  obtain ⟨a, ha, hab⟩ := h2.2 b hb
  rw [mem_singleton] at ha
  subst ha
  have h : dd 0 (2 ^ e) ≤ e :=
    (dd_ultra 0 b (2 ^ e)).trans (max_le hb0 (by rw [dd_comm]; exact hab))
  rw [dd_le_iff, Nat.zero_div, Nat.div_self (Nat.two_pow_pos e)] at h
  exact absurd h (by norm_num)

/-- **Exact one-level certificate degradation.** Before a fold the state certifies `e`; after it,
it certifies `e + 1`; and no decoder whatsoever can recover level `e` from the folded state. -/
theorem fold_certificate_exact (e : ℕ) :
    (∀ T : Finset ℕ, HausLe e T (dec e (Q e T))) ∧
    (∀ T : Finset ℕ, HausLe (e + 1) T (dec (e + 1) (fold (Q e T)))) ∧
    ¬ ∃ D : Finset ℕ → Finset ℕ, ∀ T : Finset ℕ, HausLe e T (D (fold (Q e T))) :=
  ⟨cert_Q e, fold_certificate e, fun ⟨D, hD⟩ => fold_no_level_e_certificate e D ⟨hD _, hD _⟩⟩

/-- The same lower bound inside a finite depth-`L` taxonomy (`L ≥ e + 1`): the counter-witnesses
are genuine leaves, so the degradation is not an artefact of an unbounded universe. -/
theorem fold_certificate_exact_on_taxonomy (L e : ℕ) (hL : e + 1 ≤ L) :
    ¬ ∃ D : Finset ℕ → Finset ℕ, ∀ T : Finset ℕ, T ⊆ range (2 ^ L) →
      HausLe e T (D (fold (Q e T))) := by
  rintro ⟨D, hD⟩
  have h0 : ({0} : Finset ℕ) ⊆ range (2 ^ L) := by
    simp [Nat.two_pow_pos L]
  have h1 : ({2 ^ e} : Finset ℕ) ⊆ range (2 ^ L) := by
    simp only [singleton_subset_iff, mem_range]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact fold_no_level_e_certificate e D ⟨hD _ h0, hD _ h1⟩

/-! ## §4 The separate-zone tax is at most one byte -/

theorem lt_256_pow (V : ℕ) : V < 256 ^ V :=
  lt_of_lt_of_le (lt_two_pow' V) (Nat.pow_le_pow_left (by norm_num) V)

theorem bytes_exists (V : ℕ) : ∃ B, V ≤ 256 ^ B := ⟨V, (lt_256_pow V).le⟩

/-- Least number of bytes whose `256^B` states can index `V` states. -/
def bytesFor (V : ℕ) : ℕ := Nat.find (bytes_exists V)

theorem bytesFor_le_iff (V B : ℕ) : bytesFor V ≤ B ↔ V ≤ 256 ^ B := by
  unfold bytesFor
  rw [Nat.find_le_iff]
  exact ⟨fun ⟨_, hm, h⟩ => h.trans (Nat.pow_le_pow_right (by norm_num) hm),
    fun h => ⟨B, le_rfl, h⟩⟩

theorem bytesFor_spec (V : ℕ) : V ≤ 256 ^ bytesFor V := (bytesFor_le_iff V _).1 le_rfl

theorem lt_of_lt_bytesFor {V B : ℕ} (h : B < bytesFor V) : 256 ^ B < V := by
  by_contra hc
  exact absurd ((bytesFor_le_iff V B).2 (not_lt.1 hc)) (not_le.2 h)

theorem bytesFor_mono {V W : ℕ} (h : V ≤ W) : bytesFor V ≤ bytesFor W :=
  (bytesFor_le_iff _ _).2 (h.trans (bytesFor_spec W))

theorem bytesFor_eq_succ_iff (V B : ℕ) :
    bytesFor V = B + 1 ↔ 256 ^ B < V ∧ V ≤ 256 ^ (B + 1) := by
  constructor
  · intro h
    refine ⟨lt_of_lt_bytesFor (by omega), ?_⟩
    rw [← h]
    exact bytesFor_spec V
  · rintro ⟨hlo, hhi⟩
    have h1 : bytesFor V ≤ B + 1 := (bytesFor_le_iff V _).2 hhi
    have h2 : ¬ bytesFor V ≤ B := fun h => absurd ((bytesFor_le_iff V B).1 h) (not_le.2 hlo)
    omega

/-- A joint code never needs more bytes than two separate zones. -/
theorem joint_le_separate (V1 V2 : ℕ) : bytesFor (V1 * V2) ≤ bytesFor V1 + bytesFor V2 := by
  rw [bytesFor_le_iff, pow_add]
  exact Nat.mul_le_mul (bytesFor_spec V1) (bytesFor_spec V2)

/-- **Separate-zone tax ≤ 1 byte (state-count form).** Storing Zone 1 (`V1` states) and Zone 2
(`V2` states) in separately byte-aligned regions costs at most one byte more than the optimal
joint code of `V1 · V2` states. -/
theorem split_tax_le_one_byte (V1 V2 : ℕ) (h1 : 0 < V1) (h2 : 0 < V2) :
    bytesFor V1 + bytesFor V2 ≤ bytesFor (V1 * V2) + 1 := by
  have hJ : V1 * V2 ≤ 256 ^ bytesFor (V1 * V2) := bytesFor_spec _
  by_contra hc
  rcases Nat.eq_zero_or_pos (bytesFor V1) with hz | hp1
  · have hlt := lt_of_lt_bytesFor (show bytesFor (V1 * V2) < bytesFor V2 by omega)
    have hle : V2 ≤ V1 * V2 := Nat.le_mul_of_pos_left V2 h1
    exact absurd (lt_of_lt_of_le hlt (hle.trans hJ)) (lt_irrefl _)
  rcases Nat.eq_zero_or_pos (bytesFor V2) with hz | hp2
  · have hlt := lt_of_lt_bytesFor (show bytesFor (V1 * V2) < bytesFor V1 by omega)
    have hle : V1 ≤ V1 * V2 := Nat.le_mul_of_pos_right V1 h2
    exact absurd (lt_of_lt_of_le hlt (hle.trans hJ)) (lt_irrefl _)
  have ha := lt_of_lt_bytesFor (show bytesFor V1 - 1 < bytesFor V1 by omega)
  have hb := lt_of_lt_bytesFor (show bytesFor V2 - 1 < bytesFor V2 by omega)
  have hprod : 256 ^ (bytesFor V1 - 1) * 256 ^ (bytesFor V2 - 1) < V1 * V2 :=
    mul_lt_mul'' ha hb (Nat.zero_le _) (Nat.zero_le _)
  have hJle : bytesFor (V1 * V2) ≤ (bytesFor V1 - 1) + (bytesFor V2 - 1) := by omega
  have hpow : 256 ^ bytesFor (V1 * V2) ≤ 256 ^ ((bytesFor V1 - 1) + (bytesFor V2 - 1)) :=
    Nat.pow_le_pow_right (by norm_num) hJle
  rw [pow_add] at hpow
  exact absurd (lt_of_le_of_lt hJ (lt_of_le_of_lt hpow hprod)) (lt_irrefl _)

/-- Bit form: `⌈a/8⌉ + ⌈b/8⌉ ≤ ⌈(a+b)/8⌉ + 1` and `⌈(a+b)/8⌉ ≤ ⌈a/8⌉ + ⌈b/8⌉`. -/
theorem split_tax_bits (a b : ℕ) :
    (a + b + 7) / 8 ≤ (a + 7) / 8 + (b + 7) / 8 ∧
    (a + 7) / 8 + (b + 7) / 8 ≤ (a + b + 7) / 8 + 1 := by
  constructor <;> omega

/-- **Exact characterization of the tax (bit form).** The extra byte is paid iff both zones end
mid-byte and their two partial bytes fit into one. -/
theorem split_tax_bits_exact (a b : ℕ) :
    (a + 7) / 8 + (b + 7) / 8 = (a + b + 7) / 8 + 1 ↔
      (0 < a % 8 ∧ 0 < b % 8 ∧ a % 8 + b % 8 ≤ 8) := by
  omega

/-- Real form, for real-valued code lengths `a b` (bits). -/
theorem split_tax_real (a b : ℝ) : ⌈a / 8⌉ + ⌈b / 8⌉ ≤ ⌈(a + b) / 8⌉ + 1 := by
  rw [add_div]
  exact Int.ceil_add_ceil_le _ _

/-- **Sharpness:** the byte is really paid (`V1 = V2 = 257`: 2 + 2 bytes separately, 3 jointly). -/
theorem tax_sharp : bytesFor 257 + bytesFor 257 = bytesFor (257 * 257) + 1 := by
  have h1 : bytesFor 257 = 1 + 1 := (bytesFor_eq_succ_iff 257 1).2 ⟨by norm_num, by norm_num⟩
  have h2 : bytesFor (257 * 257) = 2 + 1 :=
    (bytesFor_eq_succ_iff _ 2).2 ⟨by norm_num, by norm_num⟩
  rw [h1, h2]

/-! ## §5 The exact minimax split `B_rev + B_cons = B` -/

/-- `Vol N K = ∑_{j ≤ K} C(N, j)`: the exact state count of V5-C04 (`V_eq_sum_choose`). -/
def Vol (N K : ℕ) : ℕ := ∑ j ∈ range (K + 1), N.choose j

theorem Vol_mono_K {N K K' : ℕ} (h : K ≤ K') : Vol N K ≤ Vol N K' :=
  sum_le_sum_of_subset (range_mono (by omega))

theorem Vol_mono_N {N N' : ℕ} (K : ℕ) (h : N ≤ N') : Vol N K ≤ Vol N' K :=
  sum_le_sum fun j _ => Nat.choose_le_choose j h

theorem Vol_saturates {N K : ℕ} (h : N ≤ K) : Vol N K = 2 ^ N := by
  rw [Vol, ← Nat.sum_range_choose N]
  symm
  apply sum_subset (range_mono (by omega))
  intro j _ hnot
  apply Nat.choose_eq_zero_of_lt
  simp only [mem_range, not_lt] at hnot
  omega

/-- Zone-2 admissibility of scale `e` with `Kc` consolidated tasks and `b` bytes on the depth-`L`
taxonomy; `e = L + 1` is the refusal sentinel (`b = 0` cannot even store the trivial scale). -/
def Ok (L Kc b e : ℕ) : Prop := e = L + 1 ∨ (e ≤ L ∧ Vol (2 ^ (L - e)) Kc ≤ 256 ^ b)

instance (L Kc b : ℕ) : DecidablePred (Ok L Kc b) := fun e => by
  unfold Ok
  infer_instance

theorem ok_top (L Kc b : ℕ) : Ok L Kc b (L + 1) := Or.inl rfl

/-- `ε*(b)`: exact minimax Zone-2 distortion with `b` bytes (V5-C04 `epsStar_exact`, `S = 256^b`). -/
def epsC (L Kc b : ℕ) : ℕ := Nat.find (⟨L + 1, ok_top L Kc b⟩ : ∃ e, Ok L Kc b e)

theorem ok_mono_b {L Kc b b' e : ℕ} (h : b ≤ b') (ho : Ok L Kc b e) : Ok L Kc b' e := by
  rcases ho with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem ok_mono_K {L Kc Kc' b e : ℕ} (h : Kc ≤ Kc') (ho : Ok L Kc' b e) : Ok L Kc b e := by
  rcases ho with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, (Vol_mono_K h).trans h2⟩

/-- More Zone-2 bytes never hurt. -/
theorem epsC_antitone {L Kc b b' : ℕ} (h : b ≤ b') : epsC L Kc b' ≤ epsC L Kc b := by
  unfold epsC
  exact Nat.find_min' _ (ok_mono_b h (Nat.find_spec _))

/-- More consolidated tasks never help. -/
theorem epsC_mono_K {L Kc Kc' b : ℕ} (h : Kc ≤ Kc') : epsC L Kc b ≤ epsC L Kc' b := by
  unfold epsC
  exact Nat.find_min' _ (ok_mono_K h (Nat.find_spec _))

/-- Exact Zone-1 byte need for `k` live revocable records from a universe of `U`
(V5-C04 `zone1_exact_law` with `S = 256^B_rev`). -/
def rStar (U k : ℕ) : ℕ := bytesFor (Vol U k)

/-- `⌈ρ K⌉` revocable tasks for `ρ = p / q`. -/
def kRev (p q K : ℕ) : ℕ := (p * K + q - 1) / q

/-- A split giving `b1` bytes to Zone 1 is feasible iff `b1 ≤ B` and Zone 1 is exact. -/
def SplitOK (U k B b1 : ℕ) : Prop := b1 ≤ B ∧ Vol U k ≤ 256 ^ b1

/-- Minimax-optimal split: feasible, and no feasible split has smaller Zone-2 distortion. -/
def IsOptSplit (U k L Kc B b1 : ℕ) : Prop :=
  SplitOK U k B b1 ∧ ∀ b1', SplitOK U k B b1' → epsC L Kc (B - b1) ≤ epsC L Kc (B - b1')

theorem split_feasible_iff (U k B : ℕ) : (∃ b1, SplitOK U k B b1) ↔ rStar U k ≤ B := by
  constructor
  · rintro ⟨b1, hb, h⟩
    exact ((bytesFor_le_iff _ _).2 h).trans hb
  · intro h
    exact ⟨rStar U k, h, bytesFor_spec _⟩

/-- **Exact minimax split.** Given the live revocable count `k` (hence given `ρ`), with
`r* = rStar U k ≤ B`: giving Zone 1 exactly `r*` bytes is feasible, every smaller Zone-1
allocation breaks exactness, and `(r*, B − r*)` attains the minimax Zone-2 distortion. -/
theorem optimal_split_exact (U k L Kc B : ℕ) (hB : rStar U k ≤ B) :
    SplitOK U k B (rStar U k) ∧
    (∀ b1, b1 < rStar U k → ¬ Vol U k ≤ 256 ^ b1) ∧
    IsOptSplit U k L Kc B (rStar U k) ∧
    rStar U k + (B - rStar U k) = B := by
  have hfeas : SplitOK U k B (rStar U k) := ⟨hB, bytesFor_spec _⟩
  refine ⟨hfeas, fun b1 hb1 h => ?_, ⟨hfeas, fun b1' hb1' => ?_⟩, by omega⟩
  · exact absurd ((bytesFor_le_iff _ _).2 h) (not_le.2 hb1)
  · have hr : rStar U k ≤ b1' := (bytesFor_le_iff _ _).2 hb1'.2
    exact epsC_antitone (by omega)

/-- Least Zone-2 allocation reaching the optimal distortion. -/
def cMin (L Kc B r : ℕ) : ℕ :=
  Nat.find (⟨B - r, le_rfl⟩ : ∃ b2, epsC L Kc b2 ≤ epsC L Kc (B - r))

/-- **The full set of optimal splits** is the integer interval `r* ≤ B_rev ≤ B − c*`.
In particular the optimum is unique iff `r* + c* = B`. -/
theorem optimal_split_set (U k L Kc B b1 : ℕ) (hB : rStar U k ≤ B) :
    IsOptSplit U k L Kc B b1 ↔ rStar U k ≤ b1 ∧ b1 + cMin L Kc B (rStar U k) ≤ B := by
  constructor
  · rintro ⟨⟨hb, hv⟩, hopt⟩
    have hr : rStar U k ≤ b1 := (bytesFor_le_iff _ _).2 hv
    have hle := hopt (rStar U k) ⟨hB, bytesFor_spec _⟩
    have hc : cMin L Kc B (rStar U k) ≤ B - b1 := Nat.find_min' _ hle
    exact ⟨hr, by omega⟩
  · rintro ⟨hr, hc⟩
    have hv : Vol U k ≤ 256 ^ b1 := (bytesFor_le_iff _ _).1 hr
    refine ⟨⟨by omega, hv⟩, fun b1' hb1' => ?_⟩
    have hspec : epsC L Kc (cMin L Kc B (rStar U k)) ≤ epsC L Kc (B - rStar U k) :=
      Nat.find_spec (⟨B - rStar U k, le_rfl⟩ : ∃ b2, epsC L Kc b2 ≤ epsC L Kc (B - rStar U k))
    have hr' : rStar U k ≤ b1' := (bytesFor_le_iff _ _).2 hb1'.2
    calc epsC L Kc (B - b1) ≤ epsC L Kc (cMin L Kc B (rStar U k)) := epsC_antitone (by omega)
      _ ≤ epsC L Kc (B - rStar U k) := hspec
      _ ≤ epsC L Kc (B - b1') := epsC_antitone (by omega)

theorem rStar_mono {U k k' : ℕ} (h : k ≤ k') : rStar U k ≤ rStar U k' :=
  bytesFor_mono (Vol_mono_K h)

theorem kRev_mono {p p' q K : ℕ} (h : p ≤ p') : kRev p q K ≤ kRev p' q K :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul h le_rfl) q) 1)

/-- **The split moves with `ρ`.** As the revocable fraction `ρ = p/q` grows, the optimal Zone-1
allocation `B_rev* = r*` can only grow, so `B_cons* = B − B_rev*` can only shrink. -/
theorem split_moves_with_rho (U p p' q K B : ℕ) (h : p ≤ p') :
    rStar U (kRev p q K) ≤ rStar U (kRev p' q K) ∧
    B - rStar U (kRev p' q K) ≤ B - rStar U (kRev p q K) := by
  have := rStar_mono (U := U) (kRev_mono (q := q) (K := K) h)
  exact ⟨this, by omega⟩

/-! ## §6 Loss transfer under an ultrametric-Lipschitz loss -/

/-- `|ℓ x − ℓ y| ≤ λ · g (d(x, y))`. -/
def UltraLip (ℓ : ℕ → ℚ) (lam : ℚ) (g : ℕ → ℚ) : Prop := ∀ x y, |ℓ x - ℓ y| ≤ lam * g (dd x y)

theorem lip_at {ℓ : ℕ → ℚ} {lam : ℚ} {g : ℕ → ℚ} (hl : 0 ≤ lam) (hg : Monotone g)
    (hL : UltraLip ℓ lam g) {x y e : ℕ} (hxy : dd x y ≤ e) : |ℓ x - ℓ y| ≤ lam * g e :=
  (hL x y).trans (mul_le_mul_of_nonneg_left (hg hxy) hl)

/-- **Loss transfer.** At scale `e`, every task is served by a stored skill whose loss differs by
at most `λ g(e)`, and every stored skill is that close to some real task (two-sided). -/
theorem loss_transfer {ℓ : ℕ → ℚ} {lam : ℚ} {g : ℕ → ℚ} (hl : 0 ≤ lam) (hg : Monotone g)
    (hL : UltraLip ℓ lam g) (e : ℕ) (T : Finset ℕ) :
    (∀ x ∈ T, srv e x ∈ dec e (Q e T) ∧ |ℓ x - ℓ (srv e x)| ≤ lam * g e) ∧
    (∀ r ∈ dec e (Q e T), ∃ x ∈ T, |ℓ x - ℓ r| ≤ lam * g e) := by
  refine ⟨fun x hx => ⟨?_, lip_at hl hg hL (dd_srv e x)⟩, fun r hr => ?_⟩
  · rw [dec_Q]
    exact mem_image_of_mem _ hx
  · obtain ⟨x, hx, hxr⟩ := (cert_Q e T).2 r hr
    exact ⟨x, hx, lip_at hl hg hL hxr⟩

/-- **Certified loss at the optimal split.** With the minimax split of §5, retained loss is
`≤ λ g(ε*)` with `ε* = epsC L Kc (B − r*)`, and no feasible split certifies a smaller bound. -/
theorem certified_loss_at_optimal_split {ℓ : ℕ → ℚ} {lam : ℚ} {g : ℕ → ℚ} (hl : 0 ≤ lam)
    (hg : Monotone g) (hL : UltraLip ℓ lam g) (U k L Kc B : ℕ) (hB : rStar U k ≤ B)
    (T : Finset ℕ) :
    (∀ x ∈ T, |ℓ x - ℓ (srv (epsC L Kc (B - rStar U k)) x)| ≤
        lam * g (epsC L Kc (B - rStar U k))) ∧
    (∀ b1, SplitOK U k B b1 →
        lam * g (epsC L Kc (B - rStar U k)) ≤ lam * g (epsC L Kc (B - b1))) := by
  refine ⟨fun x hx => ((loss_transfer hl hg hL _ T).1 x hx).2, fun b1 hb1 => ?_⟩
  exact mul_le_mul_of_nonneg_left (hg ((optimal_split_exact U k L Kc B hB).2.2.1.2 b1 hb1)) hl

/-- Witness loss: `ℓ(x) = 3 · (x mod 2)`, `λ = 3`, `g = id`. -/
def ellW (x : ℕ) : ℚ := 3 * ((x % 2 : ℕ) : ℚ)

def gId (e : ℕ) : ℚ := e

theorem gId_mono : Monotone gId := fun a b h => by
  unfold gId
  exact_mod_cast h

theorem ellW_lip : UltraLip ellW 3 gId := by
  intro x y
  unfold ellW gId
  by_cases hxy : x = y
  · subst hxy
    simp
  · have h1 : 1 ≤ dd x y := Nat.one_le_iff_ne_zero.2 fun h => hxy ((dd_eq_zero_iff x y).1 h)
    have h1' : (1 : ℚ) ≤ (dd x y : ℚ) := by exact_mod_cast h1
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
      simp [hx, hy] <;> linarith

/-- **Tightness.** At `ε* = 1` the bound `λ g(ε*)` is attained, by every skill the state stores. -/
theorem loss_transfer_tight :
    dec 1 (Q 1 {1}) = {0} ∧ ∀ r ∈ dec 1 (Q 1 {1}), |ellW 1 - ellW r| = 3 * gId 1 := by
  have h : dec 1 (Q 1 {1}) = {0} := by simp [dec, Q]
  refine ⟨h, fun r hr => ?_⟩
  rw [h, mem_singleton] at hr
  subst hr
  norm_num [ellW, gId]

/-! ## §7 Concrete non-degenerate realizability witness -/

theorem Vol_16_2 : Vol 16 2 = 137 := by decide

theorem Vol_16_3 : Vol 16 3 = 697 := by decide

theorem rStar_16_2 : rStar 16 2 = 1 := by
  have := (bytesFor_eq_succ_iff (Vol 16 2) 0).2 ⟨by rw [Vol_16_2]; norm_num, by rw [Vol_16_2]; norm_num⟩
  exact this

theorem rStar_16_3 : rStar 16 3 = 2 := by
  have := (bytesFor_eq_succ_iff (Vol 16 3) 1).2 ⟨by rw [Vol_16_3]; norm_num, by rw [Vol_16_3]; norm_num⟩
  exact this

theorem epsC_4_16_2 : epsC 4 16 2 = 0 := by
  unfold epsC
  rw [Nat.find_eq_zero]
  refine Or.inr ⟨by norm_num, ?_⟩
  rw [Vol_saturates (by norm_num)]
  norm_num

theorem epsC_4_16_1 : epsC 4 16 1 = 1 := by
  unfold epsC
  rw [Nat.find_eq_iff]
  refine ⟨Or.inr ⟨by norm_num, ?_⟩, fun n hn => ?_⟩
  · rw [Vol_saturates (by norm_num)]
    norm_num
  · have hn0 : n = 0 := by omega
    subst hn0
    rintro (h | ⟨-, h⟩)
    · norm_num at h
    · rw [Vol_saturates (by norm_num)] at h
      norm_num at h

/-- **Realizability witness (anti-vacuity).** One instance meets every hypothesis at once:
universe of 16 revocable record ids, a depth-4 taxonomy with 16 consolidated tasks, total budget
`B = 3` bytes, loss `ℓ(x) = 3·(x mod 2)` with `λ = 3`, `g = id`.
* Zone 1 with 2 live revocations needs exactly `r* = 1` byte; the unique optimal split is
  `(B_rev, B_cons) = (1, 2)` with `ε* = 0`; the other feasible split `(2, 1)` only gets `ε = 1`.
* A third revocation moves the split to `(2, 1)` and `ε*` to 1.
* Re-quantization of a 3-task state commutes with consolidation.
* The separate-zone tax of one byte is actually paid for `V1 = V2 = 257`.
* The loss is ultrametric-Lipschitz and the transfer bound `λ g(1) = 3` is attained. -/
theorem m22_realizability_witness :
    rStar 16 2 = 1 ∧
    epsC 4 16 (3 - rStar 16 2) = 0 ∧ epsC 4 16 (3 - 2) = 1 ∧
    IsOptSplit 16 2 4 16 3 1 ∧ ¬ IsOptSplit 16 2 4 16 3 2 ∧ SplitOK 16 2 3 2 ∧
    rStar 16 3 = 2 ∧ epsC 4 16 (3 - rStar 16 3) = 1 ∧
    fold (Q 0 {1, 2, 5}) = Q 1 {1, 2, 5} ∧ Q 1 {1, 2, 5} = {0, 1, 2} ∧
    bytesFor 257 + bytesFor 257 = bytesFor (257 * 257) + 1 ∧
    UltraLip ellW 3 gId ∧ |ellW 1 - ellW (srv 1 1)| = 3 * gId 1 := by
  have hopt1 : IsOptSplit 16 2 4 16 3 1 := by
    refine ⟨⟨by norm_num, by rw [Vol_16_2]; norm_num⟩, fun b1' _ => ?_⟩
    rw [show 3 - 1 = 2 by rfl, epsC_4_16_2]
    exact Nat.zero_le _
  have hfeas2 : SplitOK 16 2 3 2 := ⟨by norm_num, by rw [Vol_16_2]; norm_num⟩
  refine ⟨rStar_16_2, ?_, epsC_4_16_1, hopt1, ?_, hfeas2, rStar_16_3, ?_, fold_commutes 0 _,
    by decide, tax_sharp, ellW_lip, ?_⟩
  · rw [rStar_16_2]
    exact epsC_4_16_2
  · rintro ⟨-, hopt⟩
    have h := hopt 1 hopt1.1
    rw [show 3 - 2 = 1 by rfl, show 3 - 1 = 2 by rfl, epsC_4_16_1, epsC_4_16_2] at h
    exact absurd h (by norm_num)
  · rw [rStar_16_3]
    exact epsC_4_16_1
  · have h := (loss_transfer_tight).2 (srv 1 1) (by rw [(loss_transfer_tight).1]; decide)
    exact h

end V5M22

/-! ## Axiom audit -/
#print axioms V5M22.fold_commutes
#print axioms V5M22.requant_semigroup
#print axioms V5M22.stream_exact
#print axioms V5M22.fold_certificate_exact
#print axioms V5M22.fold_certificate_exact_on_taxonomy
#print axioms V5M22.split_tax_le_one_byte
#print axioms V5M22.split_tax_bits_exact
#print axioms V5M22.split_tax_real
#print axioms V5M22.optimal_split_exact
#print axioms V5M22.optimal_split_set
#print axioms V5M22.split_moves_with_rho
#print axioms V5M22.certified_loss_at_optimal_split
#print axioms V5M22.loss_transfer_tight
#print axioms V5M22.m22_realizability_witness
