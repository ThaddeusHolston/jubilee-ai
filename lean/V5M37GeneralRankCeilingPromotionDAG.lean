import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# V5-M37 — General-`d` real robe-stack rank ceiling & promotion-DAG revocation closure iff

Jubilee AI v5.0 (*Operation Complete Horizon*), Stage-2 miner V5-M37 (Claude, Pillar 7).

## Part I — robe-stack rank ceiling (any width `d`, any depth `L`, over `ℝ`)

`robeStack [(W₁,R₁), …, (W_L,R_L)] = W₁ R₁ W₂ R₂ ⋯ W_L R_L`.

* `robeStack_rank_le_of_mem` / `robeStack_rank_le_min` — `rank (∏ W_l R_l) ≤ min_l rank W_l`
  for **every** sequence of square real matrices (orthogonality of the robes is *not* needed for
  the upper bound; `orthogonal_robe_stack_rank_ceiling` is the spec-shaped restatement).
  Generalises V5-C07's `p1b_deep_stack_rank_ceiling` (exact `2 × 2` integer witness) to
  arbitrary width `n` (any `Fintype`, in particular `Fin d`).
* `robe_capacity_needs_width_in_every_layer` — rank `> r` of the composite forces rank `> r`
  in every frozen layer (no capacity gain without width growth).
* `orthogonal_robe_preserves_rank` — one layer: `rank (W R) = rank W` exactly for orthogonal `R`.
* `rank_ceiling_attained` — sharpness for every `d`, every `r ≤ d`, every depth `L + 1`:
  an explicit stack with orthogonal robes and rank-`r` layers has composite rank exactly `r`.
* `m37_rank_realizability_witness` — width `3`, depth `2`, non-identity permutation robes:
  one orthogonal robe attains the ceiling (`2`), another collapses strictly below it (`1 < 2`).
  So the ceiling is attained but is **not** an equality for all orthogonal robes.

## Part II — promotion DAG with shared public coins (exact iff)

Nodes are processed in topological (index) order; node `j` computes
`f j c (x j) (values of earlier nodes)` from the shared public coin `c`, its own revocable
input `x j` and its DAG parents. Erasure replaces masked inputs by an absence symbol `z`.
*Cold* = replay on erased inputs with the **same** coin. *Hot-repaired* = after erasure, nodes in
`R` are rebuilt (recomputed from already-repaired parents), all others keep their hot value.

* `repair_eq_cold_iff` — pathwise exact iff: repaired = cold on `[0,n)` ⟺ every non-rebuilt node
  already has hot = cold (no DAG hypothesis needed).
* `unaffected_stable` — a node with no erased ancestor-or-self is automatically hot = cold.
* `promotion_dag_hot_eq_cold_iff` — **headline (pathwise)**: Hot == Cold ⟺ every *affected*
  node is rebuilt or has hot = cold.
* `promotion_dag_revocation_closure_iff` — **headline (all inputs)**: Hot == Cold for every input
  ⟺ every affected, non-rebuilt node is constant on erased fibres (`FiberConst`).
* `rebuild_all_affected_suffices`, `direct_debit_iff` — the two extreme repair policies.
* `m37_dag_realizability_witness` — 4-node chain fixture `b = (0,0,0,1)`: all hypotheses jointly
  satisfied; direct debit leaks at node 0; rebuilding only the erased node leaks at node 1;
  rebuilding `{0,1,2}` is exact while node 3 is affected, *not* rebuilt and fibre-constant.

Lean 4.36.0 + Mathlib, `-DwarningAsError=true`. No proof holes, no custom axioms,
no compiled-code trust.
-/

namespace JubileeV5.M37

open Matrix

/-! ## Part I: general-`d` robe-stack rank ceiling -/

section RankCeiling

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Deep robed composite `W₁ R₁ W₂ R₂ ⋯ W_L R_L` (head pair applied last). -/
noncomputable def robeStack : List (Matrix n n ℝ × Matrix n n ℝ) → Matrix n n ℝ
  | [] => 1
  | p :: ps => p.1 * p.2 * robeStack ps

/-- **Ceiling (per layer).** For every sequence of frozen weights `W_l` and robes `R_l` (any real
square matrices), the composite rank is at most the rank of every frozen layer. -/
theorem robeStack_rank_le_of_mem (L : List (Matrix n n ℝ × Matrix n n ℝ))
    (p : Matrix n n ℝ × Matrix n n ℝ) (hp : p ∈ L) : (robeStack L).rank ≤ p.1.rank := by
  induction L with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst h
      calc (robeStack (p :: qs)).rank = (p.1 * (p.2 * robeStack qs)).rank := by
              rw [robeStack, Matrix.mul_assoc]
        _ ≤ p.1.rank := rank_mul_le_left _ _
    · calc (robeStack (q :: qs)).rank = (q.1 * q.2 * robeStack qs).rank := by rw [robeStack]
        _ ≤ (robeStack qs).rank := rank_mul_le_right _ _
        _ ≤ p.1.rank := ih h

/-- **Ceiling (min form).** `rank (∏_l W_l R_l) ≤ min (d, min_l rank W_l)`. -/
theorem robeStack_rank_le_min (L : List (Matrix n n ℝ × Matrix n n ℝ)) :
    (robeStack L).rank ≤ (L.map fun p => p.1.rank).foldr min (Fintype.card n) := by
  induction L with
  | nil => exact rank_le_card_width _
  | cons q qs ih =>
    rw [List.map_cons, List.foldr_cons]
    refine le_min (robeStack_rank_le_of_mem _ q List.mem_cons_self) ?_
    calc (robeStack (q :: qs)).rank = (q.1 * q.2 * robeStack qs).rank := by rw [robeStack]
      _ ≤ (robeStack qs).rank := rank_mul_le_right _ _
      _ ≤ _ := ih

/-- **Spec form.** Orthogonal robes (`Rᵀ R = 1`) over frozen weights: the composite rank never
exceeds `min_l rank W_l`. The orthogonality hypothesis is recorded but not needed. -/
theorem orthogonal_robe_stack_rank_ceiling (L : List (Matrix n n ℝ × Matrix n n ℝ))
    (_horth : ∀ p ∈ L, p.2ᵀ * p.2 = 1) :
    (robeStack L).rank ≤ (L.map fun p => p.1.rank).foldr min (Fintype.card n) :=
  robeStack_rank_le_min L

/-- **No capacity without width.** If the composite separates more than `r` dimensions, then
every frozen layer already has rank greater than `r`. -/
theorem robe_capacity_needs_width_in_every_layer (L : List (Matrix n n ℝ × Matrix n n ℝ))
    (r : ℕ) (h : r < (robeStack L).rank) : ∀ p ∈ L, r < p.1.rank :=
  fun p hp => lt_of_lt_of_le h (robeStack_rank_le_of_mem L p hp)

/-- **One-layer exactness.** An orthogonal robe neither raises nor lowers the rank of `W`. -/
theorem orthogonal_robe_preserves_rank (W R : Matrix n n ℝ) (hR : Rᵀ * R = 1) :
    (W * R).rank = W.rank :=
  rank_mul_eq_left_of_isUnit_det R W (isUnit_det_of_left_inverse hR)

end RankCeiling

section Sharpness

/-- Rank-`r` coordinate projection of width `d`. -/
noncomputable def proj (d r : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  diagonal fun i => if (i : ℕ) < r then 1 else 0

theorem proj_rank (d r : ℕ) (hr : r ≤ d) : (proj d r).rank = r := by
  have hcard := Fintype.card_fin_lt_of_le hr
  rw [proj, rank_diagonal]
  convert hcard using 1
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
    by_cases h : (i : ℕ) < r <;> simp [h])

theorem proj_mul_self (d r : ℕ) : proj d r * proj d r = proj d r := by
  unfold proj
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : (i : ℕ) < r <;> simp [h]

theorem robeStack_replicate_proj (d r L : ℕ) :
    robeStack (List.replicate (L + 1) (proj d r, (1 : Matrix (Fin d) (Fin d) ℝ))) = proj d r := by
  induction L with
  | zero => simp [robeStack]
  | succ k ih =>
    rw [List.replicate_succ, robeStack, ih]
    simp [proj_mul_self]

/-- **Sharpness for every width, rank and depth.** For all `d`, `r ≤ d`, `L`, there is a depth
`L + 1` stack whose robes are orthogonal and whose frozen layers all have rank `r`, with composite
rank exactly `r = min_l rank W_l`: the ceiling cannot be lowered. -/
theorem rank_ceiling_attained (d r L : ℕ) (hr : r ≤ d) :
    ∃ Ls : List (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ),
      Ls.length = L + 1 ∧ (∀ p ∈ Ls, p.2ᵀ * p.2 = 1 ∧ p.1.rank = r) ∧
      (robeStack Ls).rank = r := by
  refine ⟨List.replicate (L + 1) (proj d r, 1), List.length_replicate, ?_, ?_⟩
  · intro p hp
    rw [List.eq_of_mem_replicate hp]
    exact ⟨by simp, proj_rank d r hr⟩
  · rw [robeStack_replicate_proj, proj_rank d r hr]

/-- Rank-2 frozen layer of width 3. -/
noncomputable def W3 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
/-- Orthogonal robe: swap coordinates 1 and 2 (moves the kernel into the image). -/
noncomputable def S12 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
/-- Orthogonal robe: swap coordinates 0 and 1 (preserves the image of `W3`). -/
noncomputable def S01 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
/-- Rank-1 matrix unit. -/
noncomputable def E00 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

theorem W3_eq_proj : W3 = proj 3 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W3, proj]

theorem E00_eq_proj : E00 = proj 3 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E00, proj]

theorem S12_orthogonal : S12ᵀ * S12 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S12, Matrix.mul_apply, Fin.sum_univ_succ]

theorem S01_orthogonal : S01ᵀ * S01 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S01, Matrix.mul_apply, Fin.sum_univ_succ]

theorem collapse_stack : robeStack [(W3, S12), (W3, S12)] = E00 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [robeStack, W3, S12, E00, Matrix.mul_apply, Fin.sum_univ_succ]

theorem attain_stack : robeStack [(W3, S01), (W3, S01)] = W3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [robeStack, W3, S01, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **Concrete non-degenerate witness (width 3, depth 2).** Both robes are non-identity orthogonal
permutation matrices and the frozen layer has rank `2`. With `S01` the composite attains the
ceiling (`rank = 2`); with `S12` it collapses strictly below it (`rank = 1 < 2`). -/
theorem m37_rank_realizability_witness :
    S12ᵀ * S12 = 1 ∧ S01ᵀ * S01 = 1 ∧ S12 ≠ 1 ∧ S01 ≠ 1 ∧ W3.rank = 2 ∧
    (robeStack [(W3, S01), (W3, S01)]).rank = 2 ∧
    (robeStack [(W3, S12), (W3, S12)]).rank = 1 ∧
    (robeStack [(W3, S12), (W3, S12)]).rank < W3.rank := by
  have hW : W3.rank = 2 := by rw [W3_eq_proj]; exact proj_rank 3 2 (by norm_num)
  have hE : E00.rank = 1 := by rw [E00_eq_proj]; exact proj_rank 3 1 (by norm_num)
  have h12 : S12 ≠ 1 := by
    intro h
    have := congrFun (congrFun h 1) 1
    simp [S12] at this
  have h01 : S01 ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [S01] at this
  refine ⟨S12_orthogonal, S01_orthogonal, h12, h01, hW, ?_, ?_, ?_⟩
  · rw [attain_stack, hW]
  · rw [collapse_stack, hE]
  · rw [collapse_stack, hE, hW]; norm_num

end Sharpness

/-! ## Part II: promotion DAG with shared public coins -/

section PromotionDAG

variable {C α β : Type}

/-- Topological sweep: after `k` steps, indices `< k` hold node values, the rest hold `dflt`;
step `k` sees exactly the values of nodes `0 … k-1`. -/
def sweep (dflt : β) (step : ℕ → (ℕ → β) → β) : ℕ → ℕ → β
  | 0 => fun _ => dflt
  | k + 1 => fun i => if i = k then step k (sweep dflt step k) else sweep dflt step k i

/-- Value of node `j`. -/
def node (dflt : β) (step : ℕ → (ℕ → β) → β) (j : ℕ) : β := sweep dflt step (j + 1) j

theorem sweep_eq (dflt : β) (step : ℕ → (ℕ → β) → β) :
    ∀ k i, sweep dflt step k i = if i < k then node dflt step i else dflt
  | 0, i => by simp [sweep]
  | k + 1, i => by
    by_cases h : i = k
    · subst h
      simp [sweep, node]
    · have hk : i < k + 1 ↔ i < k := by omega
      simp only [sweep, h, ite_false]
      rw [sweep_eq dflt step k i]
      exact if_congr hk.symm rfl rfl

theorem node_eq (dflt : β) (step : ℕ → (ℕ → β) → β) (j : ℕ) :
    node dflt step j = step j (fun i => if i < j then node dflt step i else dflt) := by
  have hs : sweep dflt step j = fun i => if i < j then node dflt step i else dflt :=
    funext (sweep_eq dflt step j)
  show sweep dflt step (j + 1) j = _
  simp [sweep, hs]

/-- Erase the masked revocable inputs (replace them by the absence symbol `z`). -/
def erase (z : α) (m : ℕ → Bool) (x : ℕ → α) : ℕ → α := fun i => if m i then z else x i

/-- Promotion run: node `j` applies rule `f j` to the shared public coin `c`, its own revocable
input and the earlier node values. -/
def runP (dflt : β) (f : ℕ → C → α → (ℕ → β) → β) (c : C) (x : ℕ → α) : ℕ → β :=
  node dflt fun k v => f k c (x k) v

/-- Post-erasure repair: nodes in `R` are rebuilt from the erased inputs and the already-repaired
parents (same coin); every other node keeps its hot value. -/
def repairP (dflt : β) (f : ℕ → C → α → (ℕ → β) → β) (c : C) (x' : ℕ → α) (hot : ℕ → β)
    (R : ℕ → Bool) : ℕ → β :=
  node dflt fun k v => if R k then f k c (x' k) v else hot k

theorem runP_eq (dflt : β) (f : ℕ → C → α → (ℕ → β) → β) (c : C) (x : ℕ → α) (j : ℕ) :
    runP dflt f c x j = f j c (x j) (fun i => if i < j then runP dflt f c x i else dflt) := by
  unfold runP
  exact node_eq _ _ _

theorem repairP_eq (dflt : β) (f : ℕ → C → α → (ℕ → β) → β) (c : C) (x' : ℕ → α)
    (hot : ℕ → β) (R : ℕ → Bool) (j : ℕ) :
    repairP dflt f c x' hot R j =
      if R j then f j c (x' j) (fun i => if i < j then repairP dflt f c x' hot R i else dflt)
      else hot j := by
  unfold repairP
  exact node_eq _ _ _

/-- **Exact pathwise iff (no DAG hypothesis).** After erasing mask `m` with shared coin `c`, the
repaired state equals the cold replay on `[0, n)` iff every non-rebuilt node there already has
hot value = cold value. -/
theorem repair_eq_cold_iff (dflt : β) (f : ℕ → C → α → (ℕ → β) → β) (c : C) (x : ℕ → α)
    (z : α) (m R : ℕ → Bool) (n : ℕ) :
    (∀ j < n, repairP dflt f c (erase z m x) (runP dflt f c x) R j =
        runP dflt f c (erase z m x) j) ↔
      (∀ j < n, R j = false → runP dflt f c x j = runP dflt f c (erase z m x) j) := by
  constructor
  · intro h j hj hR
    have hj' := h j hj
    rw [repairP_eq, hR] at hj'
    simpa using hj'
  · intro h j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rw [repairP_eq]
      cases hR : R j
      · simpa using h j hj hR
      · rw [ite_eq_left_of_eq_true _ _ (eq_self true), runP_eq dflt f c (erase z m x) j]
        congr 1
        funext i
        by_cases hi : i < j
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hi), ite_eq_left_of_eq_true _ _ (eq_true hi)]
          exact ih i hi (by omega)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hi), ite_eq_right_of_eq_false _ _ (eq_false hi)]

/-- Locality: rule `f j` reads only the values of its DAG parents (which precede `j`). -/
def Local (par : ℕ → ℕ → Prop) (f : ℕ → C → α → (ℕ → β) → β) : Prop :=
  ∀ j c a (v w : ℕ → β), (∀ i, i < j → par i j → v i = w i) → f j c a v = f j c a w

/-- A node is affected by the erasure iff it is erased or descends (along DAG edges) from an
erased node. -/
inductive Affected (par : ℕ → ℕ → Prop) (m : ℕ → Bool) : ℕ → Prop
  | erased {j : ℕ} : m j = true → Affected par m j
  | child {i j : ℕ} : i < j → par i j → Affected par m i → Affected par m j

/-- Unaffected nodes are automatically hot = cold (they read no erased provenance). -/
theorem unaffected_stable (dflt : β) (par : ℕ → ℕ → Prop) (f : ℕ → C → α → (ℕ → β) → β)
    (hloc : Local par f) (c : C) (x : ℕ → α) (z : α) (m : ℕ → Bool) :
    ∀ j, ¬ Affected par m j → runP dflt f c x j = runP dflt f c (erase z m x) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro ha
    have hm : m j = false := by
      cases hmj : m j
      · rfl
      · exact absurd (Affected.erased hmj) ha
    rw [runP_eq dflt f c x j, runP_eq dflt f c (erase z m x) j]
    have hx : erase z m x j = x j := by simp [erase, hm]
    rw [hx]
    apply hloc
    intro i hi hp
    rw [ite_eq_left_of_eq_true _ _ (eq_true hi), ite_eq_left_of_eq_true _ _ (eq_true hi)]
    exact ih i hi (fun hai => ha (Affected.child hi hp hai))

/-- **Headline (pathwise).** On a finite promotion DAG with a shared public coin, the repaired
state equals the cold replay on `[0, n)` iff every affected node is either rebuilt or already has
hot = cold. -/
theorem promotion_dag_hot_eq_cold_iff (dflt : β) (par : ℕ → ℕ → Prop)
    (f : ℕ → C → α → (ℕ → β) → β) (hloc : Local par f) (c : C) (x : ℕ → α) (z : α)
    (m R : ℕ → Bool) (n : ℕ) :
    (∀ j < n, repairP dflt f c (erase z m x) (runP dflt f c x) R j =
        runP dflt f c (erase z m x) j) ↔
      (∀ j < n, Affected par m j → R j = false →
        runP dflt f c x j = runP dflt f c (erase z m x) j) := by
  rw [repair_eq_cold_iff]
  constructor
  · intro h j hj _ hR
    exact h j hj hR
  · intro h j hj hR
    by_cases ha : Affected par m j
    · exact h j hj ha hR
    · exact unaffected_stable dflt par f hloc c x z m j ha

/-- `g` is constant on the erased fibres: inputs that agree off the mask give the same value. -/
def FiberConst (m : ℕ → Bool) (g : (ℕ → α) → β) : Prop :=
  ∀ x y : ℕ → α, (∀ i, m i = false → x i = y i) → g x = g y

theorem fiberConst_iff (z : α) (m : ℕ → Bool) (g : (ℕ → α) → β) :
    FiberConst m g ↔ ∀ x, g x = g (erase z m x) := by
  constructor
  · intro h x
    apply h
    intro i hi
    simp [erase, hi]
  · intro h x y hxy
    have he : erase z m x = erase z m y := by
      funext i
      cases hi : m i
      · simp [erase, hi, hxy i hi]
      · simp [erase, hi]
    rw [h x, h y, he]

/-- **Headline (all inputs).** Hot == Cold holds for every revocable input iff every affected node
that is not rebuilt is constant on the erased fibres. -/
theorem promotion_dag_revocation_closure_iff (dflt : β) (par : ℕ → ℕ → Prop)
    (f : ℕ → C → α → (ℕ → β) → β) (hloc : Local par f) (c : C) (z : α)
    (m R : ℕ → Bool) (n : ℕ) :
    (∀ x : ℕ → α, ∀ j < n, repairP dflt f c (erase z m x) (runP dflt f c x) R j =
        runP dflt f c (erase z m x) j) ↔
      (∀ j < n, Affected par m j → R j = false → FiberConst m fun x => runP dflt f c x j) := by
  constructor
  · intro h j hj ha hR
    rw [fiberConst_iff z]
    intro x
    exact (promotion_dag_hot_eq_cold_iff dflt par f hloc c x z m R n).mp (h x) j hj ha hR
  · intro h x
    apply (promotion_dag_hot_eq_cold_iff dflt par f hloc c x z m R n).mpr
    intro j hj ha hR
    exact (fiberConst_iff z m _).mp (h j hj ha hR) x

/-- Rebuilding every affected descendant always suffices. -/
theorem rebuild_all_affected_suffices (dflt : β) (par : ℕ → ℕ → Prop)
    (f : ℕ → C → α → (ℕ → β) → β) (hloc : Local par f) (c : C) (x : ℕ → α) (z : α)
    (m R : ℕ → Bool) (hR : ∀ j, Affected par m j → R j = true) (n : ℕ) :
    ∀ j < n, repairP dflt f c (erase z m x) (runP dflt f c x) R j =
      runP dflt f c (erase z m x) j := by
  apply (promotion_dag_hot_eq_cold_iff dflt par f hloc c x z m R n).mpr
  intro j _ ha hRj
  rw [hR j ha] at hRj
  exact absurd hRj (by decide)

/-- Direct debit (no rebuild): Hot == Cold iff every affected node already agrees. -/
theorem direct_debit_iff (dflt : β) (par : ℕ → ℕ → Prop) (f : ℕ → C → α → (ℕ → β) → β)
    (hloc : Local par f) (c : C) (x : ℕ → α) (z : α) (m : ℕ → Bool) (n : ℕ) :
    (∀ j < n, repairP dflt f c (erase z m x) (runP dflt f c x) (fun _ => false) j =
        runP dflt f c (erase z m x) j) ↔
      (∀ j < n, Affected par m j → runP dflt f c x j = runP dflt f c (erase z m x) j) := by
  rw [promotion_dag_hot_eq_cold_iff dflt par f hloc c x z m _ n]
  constructor
  · intro h j hj ha
    exact h j hj ha rfl
  · intro h j hj ha _
    exact h j hj ha

end PromotionDAG

/-! ### Concrete realizability fixture: 4-node chain `0 → 1 → 2 → 3`, `b = (0,0,0,1)` -/

section Fixture

/-- Chain DAG edges `j → j + 1`. -/
def chainPar (i j : ℕ) : Prop := i + 1 = j

/-- Public eligibility bias `b = (0, 0, 0, 1)`. -/
def bias (j : ℕ) : ℕ := if j = 3 then 1 else 0

/-- Sticky promotion bit: promote iff `b_j + x_j + coin_j + parent bit ≥ 1`; the shared public
coin enters at node `2`. -/
def promoteRule (j : ℕ) (c : ℕ) (a : ℕ) (v : ℕ → ℕ) : ℕ :=
  if 1 ≤ bias j + a + (if j = 2 then c else 0) + (if 0 < j then v (j - 1) else 0) then 1 else 0

theorem promoteRule_local : Local chainPar promoteRule := by
  intro j c a v w h
  unfold promoteRule
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp
  · rw [h (j - 1) (by omega) (by unfold chainPar; omega)]

/-- Secret revocable input: only node 0 carries a secret bit. -/
def xLeak : ℕ → ℕ := fun i => if i = 0 then 1 else 0
/-- Erase node 0's input. -/
def mask0 : ℕ → Bool := fun i => decide (i = 0)
/-- Rebuild nodes `0, 1, 2`; keep node `3` sticky. -/
def rebuild012 : ℕ → Bool := fun i => decide (i < 3)

theorem chain_all_affected : ∀ j, Affected chainPar mask0 j
  | 0 => Affected.erased (by decide)
  | j + 1 => Affected.child (by omega) rfl (chain_all_affected j)

theorem node3_always_promoted (c : ℕ) (x : ℕ → ℕ) : runP 0 promoteRule c x 3 = 1 := by
  rw [runP_eq]
  unfold promoteRule bias
  rw [ite_eq_left_of_eq_true _ _ (eq_self 3)]
  exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))

/-- **Realizability witness for Part II.** All hypotheses are jointly satisfied on a
non-degenerate instance, and every branch of the iff is exercised:
* locality holds and all four nodes are affected;
* hot bits `(1,1,1,1)`, cold bits `(0,0,0,1)` (secret recovered from node 0 without repair);
* direct debit (no rebuild) leaks at node 0;
* rebuilding only the erased node leaks at its descendant, node 1;
* rebuilding `{0,1,2}` is exact on all four nodes, while node 3 is affected, **not** rebuilt and
  constant on the erased fibres (the always-eligible public node is not suppressed). -/
theorem m37_dag_realizability_witness :
    Local chainPar promoteRule ∧
    (∀ j, Affected chainPar mask0 j) ∧
    (runP 0 promoteRule 0 xLeak 0 = 1 ∧ runP 0 promoteRule 0 xLeak 1 = 1 ∧
      runP 0 promoteRule 0 xLeak 2 = 1 ∧ runP 0 promoteRule 0 xLeak 3 = 1) ∧
    (runP 0 promoteRule 0 (erase 0 mask0 xLeak) 0 = 0 ∧
      runP 0 promoteRule 0 (erase 0 mask0 xLeak) 1 = 0 ∧
      runP 0 promoteRule 0 (erase 0 mask0 xLeak) 2 = 0 ∧
      runP 0 promoteRule 0 (erase 0 mask0 xLeak) 3 = 1) ∧
    repairP 0 promoteRule 0 (erase 0 mask0 xLeak) (runP 0 promoteRule 0 xLeak)
        (fun _ => false) 0 ≠ runP 0 promoteRule 0 (erase 0 mask0 xLeak) 0 ∧
    repairP 0 promoteRule 0 (erase 0 mask0 xLeak) (runP 0 promoteRule 0 xLeak) mask0 1 ≠
        runP 0 promoteRule 0 (erase 0 mask0 xLeak) 1 ∧
    (∀ j < 4, repairP 0 promoteRule 0 (erase 0 mask0 xLeak) (runP 0 promoteRule 0 xLeak)
        rebuild012 j = runP 0 promoteRule 0 (erase 0 mask0 xLeak) j) ∧
    rebuild012 3 = false ∧
    FiberConst mask0 (fun x => runP 0 promoteRule 0 x 3) := by
  refine ⟨promoteRule_local, chain_all_affected, by decide, by decide, by decide, by decide,
    by decide, rfl, ?_⟩
  intro x y _
  dsimp only
  rw [node3_always_promoted, node3_always_promoted]

/-- The fixture also satisfies the all-inputs headline with `R = {0,1,2}`, derived from the
general theorem (not by evaluation). -/
theorem m37_fixture_all_inputs_exact (x : ℕ → ℕ) :
    ∀ j < 4, repairP 0 promoteRule 0 (erase 0 mask0 x) (runP 0 promoteRule 0 x) rebuild012 j =
      runP 0 promoteRule 0 (erase 0 mask0 x) j := by
  apply (promotion_dag_revocation_closure_iff 0 chainPar promoteRule promoteRule_local 0 0
    mask0 rebuild012 4).mpr ?_ x
  intro j hj _ hR
  have h3 : j = 3 := by
    simp only [rebuild012, decide_eq_false_iff_not] at hR
    omega
  subst h3
  intro y y' _
  dsimp only
  rw [node3_always_promoted, node3_always_promoted]

end Fixture

end JubileeV5.M37
