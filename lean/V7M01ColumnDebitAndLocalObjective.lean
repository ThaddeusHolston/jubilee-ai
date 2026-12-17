/-
  V7M01ColumnDebitAndLocalObjective.lean
  Jubilee AI v7.0 (Operation Open-World Cognition), Stage-2 Miner V7-M01, Wall W1.
  Column debit via `Action.debit_iff` and tenant-local objective necessity.

  Backend: pure `Init` Lean 4.36.0 (zero Mathlib, zero `Std`), standalone, compiled with
  `-DwarningAsError=true`. 0 sorry, 0 admit, 0 custom axiom, 0 native_decide,
  0 implemented_by, 0 unsafe, 0 partial.

  Synthesis of the two Stage-1 scouts for W1 (V7-C01 Part C and V7-A01 W1C):

  Section 1  `Action` and `Action.debit_iff`, restated field for field from
             `JubileeCrossProof.Action` (JubileeCrossProofVerified.lean) so this file is
             self-contained. Everything below is a corollary of this one criterion:
             an undo works for EVERY suffix iff it inverts the block AND the block commutes
             with every suffix.
  Section 2  Column debit on the additive serving bank (abelian case of `debit_iff`):
             hot subtraction of one column == cold rebuild, and k! enrollment invariance.
  Section 3  Multi-tenant training on disjoint parameter blocks `ι → P`. Ports are read-only
             by construction: the frozen port is a parameter closed over by the step function
             and is never part of the mutable state. Two hypotheses on a step family:
               `WritesOwn` (disjoint params: tenant i's step writes only block i)
               `ReadsOwn`  (tenant-local objective: block i's new value depends only on block i)
             Results: `tenant_local_iff_lift` (exact characterization), pairwise commutation,
             `tenant_local_undo_exact` (O(1) undo of one step for every suffix, via debit_iff),
             `disjoint_local_schedule_hot_eq_cold` (O(1) full-tenant excision == cold retrain
             without that tenant, for EVERY interleaved schedule), `train_perm` (k! invariance).
  Section 4  Obstructions. `entangled_no_undo_countermodel`: shared bilinear objective, every
             step invertible, yet no undo of any cost exists (via the necessity half of
             debit_iff). `shared_loss_entanglement_witness` + `read_only_ports_insufficient`:
             disjoint params + read-only port + coupled quadratic joint objective gives
             Hot != Cold and order dependence, so `ReadsOwn` cannot be dropped.
  Section 5  Concrete nontrivial witnesses (3 tenants, 8-step interleaved schedule, all 3!
             orders, numeric column bank).

  Scope: abstract algebraic contracts over exact integers / arbitrary types. Not a verified
  extraction of Python, NumPy or CUDA code; floating-point training is covered only by the
  separate CPU verifier.
-/

set_option autoImplicit false

namespace V7M01

/-! ## Section 1. Action and the debit criterion -/

/-- Field-for-field copy of `JubileeCrossProof.Action`: a monoid `M` of update blocks acting
    on states `X` (`run s (join a b) = run (run s a) b`). -/
structure Action (M X : Type) where
  one   : M
  join  : M → M → M
  run   : X → M → X
  left  : ∀ a, join one a = a
  right : ∀ a, join a one = a
  assoc : ∀ a b c, join (join a b) c = join a (join b c)
  idle  : ∀ s, run s one = s
  seq   : ∀ s a b, run s (join a b) = run (run s a) b

namespace Action

/-- `JubileeCrossProof.Action.debit_iff`, same statement and same proof: an `undo` erases block
    `a` beneath every suffix `b` iff it inverts `a` and `a` commutes with every suffix. -/
theorem debit_iff {M X : Type} (A : Action M X) (a : M) (undo : X → X) :
    (∀ s b, undo (A.run (A.run s a) b) = A.run s b) ↔
    (∀ s, undo (A.run s a) = s) ∧
    (∀ s b, A.run (A.run s a) b = A.run (A.run s b) a) := by
  constructor
  · intro h
    have last (s : X) : undo (A.run s a) = s := by
      simpa only [A.idle] using h s A.one
    refine ⟨last, fun s b => ?_⟩
    have h' := h s (A.join b a)
    rw [A.seq, A.seq, last] at h'
    exact h'
  · rintro ⟨last, commute⟩ s b
    rw [commute, last]

end Action

/-! ## Section 2. Column debit on the additive serving bank -/

/-- The serving accumulator: integer logits acted on by additive column contributions. -/
def colAction : Action Int Int where
  one   := 0
  join  := fun a b => a + b
  run   := fun s a => s + a
  left  := fun a => Int.zero_add a
  right := fun a => Int.add_zero a
  assoc := fun a b c => Int.add_assoc a b c
  idle  := fun s => Int.add_zero s
  seq   := fun s a b => (Int.add_assoc s a b).symm

/-- Column debit (corollary of `debit_iff`): subtracting a column's own contribution `c`
    erases it exactly beneath every later accumulation `b`. -/
theorem column_debit_exact (c : Int) : ∀ s b : Int, (s + c + b) - c = s + b :=
  (Action.debit_iff colAction c (fun z => z - c)).mpr
    ⟨fun s => by show s + c - c = s; omega,
     fun s b => by show s + c + b = s + b + c; omega⟩

/-- Pooled contribution of a list of gated columns at one frozen port value `t`
    (a closed gate is a column returning `0`). -/
def bankSum {T : Type} (t : T) : List (T → Int) → Int
  | []      => 0
  | c :: cs => c t + bankSum t cs

theorem bankSum_append {T : Type} (t : T) (u v : List (T → Int)) :
    bankSum t (u ++ v) = bankSum t u + bankSum t v := by
  induction u with
  | nil => simp [bankSum]
  | cons c cs ih => simp only [List.cons_append, bankSum, ih]; omega

/-- Served logit: frozen trunk logit plus pooled live columns; the trace is computed from `x`
    alone (trunk bit-frozen, never fed back). -/
def serve {X T : Type} (trace : X → T) (trunk : T → Int) (bank : List (T → Int)) (x : X) :
    Int :=
  trunk (trace x) + bankSum (trace x) bank

/-- O(1) column excision: hot subtraction of column `c` equals the cold rebuild of the bank
    without `c`, at every input, wherever `c` sits in the bank. -/
theorem column_hot_eq_cold {X T : Type} (trace : X → T) (trunk : T → Int)
    (u v : List (T → Int)) (c : T → Int) (x : X) :
    serve trace trunk (u ++ c :: v) x - c (trace x) = serve trace trunk (u ++ v) x := by
  have h := column_debit_exact (c (trace x)) (trunk (trace x) + bankSum (trace x) u)
    (bankSum (trace x) v)
  simp only [serve, bankSum_append, bankSum]
  omega

/-- k! enrollment-order invariance of the column bank. -/
theorem bankSum_perm {T : Type} (t : T) {l₁ l₂ : List (T → Int)} (h : List.Perm l₁ l₂) :
    bankSum t l₁ = bankSum t l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [bankSum, ih]
  | swap x y l => simp only [bankSum]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Section 3. Interleaved multi-tenant training on disjoint parameter blocks -/

/-- Run an interleaved schedule (a word of tenant ids) through a step family. -/
def train {ι S : Type} (step : ι → S → S) : S → List ι → S
  | s, []     => s
  | s, i :: w => train step (step i s) w

theorem train_append {ι S : Type} (step : ι → S → S) (u v : List ι) (s : S) :
    train step s (u ++ v) = train step (train step s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons i u ih => exact ih (step i s)

/-- Free-monoid action of schedules (history logs) on training states. -/
def wordAction {ι S : Type} (step : ι → S → S) : Action (List ι) S where
  one   := []
  join  := fun u v => u ++ v
  run   := train step
  left  := fun _ => rfl
  right := List.append_nil
  assoc := List.append_assoc
  idle  := fun _ => rfl
  seq   := fun s a b => train_append step a b s

/-- Overwrite exactly one parameter block. -/
def setAt {ι P : Type} [DecidableEq ι] (s : ι → P) (i : ι) (v : P) : ι → P :=
  fun j => if j = i then v else s j

/-- Disjoint parameters: tenant `i`'s step writes only block `i`. -/
def WritesOwn {ι P : Type} (step : ι → (ι → P) → (ι → P)) : Prop :=
  ∀ i s j, j ≠ i → step i s j = s j

/-- Tenant-local objective: the new value of block `i` depends only on the old block `i`
    (and on read-only ports closed over by `step`), never on another tenant's live block. -/
def ReadsOwn {ι P : Type} (step : ι → (ι → P) → (ι → P)) : Prop :=
  ∀ i (s s' : ι → P), s i = s' i → step i s i = step i s' i

/-- Lift per-tenant block updates `g i : P → P` to a step family. -/
def liftLocal {ι P : Type} [DecidableEq ι] (g : ι → P → P) : ι → (ι → P) → (ι → P) :=
  fun i s => setAt s i (g i (s i))

theorem liftLocal_writesOwn {ι P : Type} [DecidableEq ι] (g : ι → P → P) :
    WritesOwn (liftLocal g) := by
  intro i s j hj
  simp [liftLocal, setAt, hj]

theorem liftLocal_readsOwn {ι P : Type} [DecidableEq ι] (g : ι → P → P) :
    ReadsOwn (liftLocal g) := by
  intro i s s' h
  simp [liftLocal, setAt, h]

/-- Exact characterization: disjoint params + tenant-local objective hold iff the step family
    is a lift of per-block updates (read off at constant states). -/
theorem tenant_local_iff_lift {ι P : Type} [DecidableEq ι] (step : ι → (ι → P) → (ι → P)) :
    (WritesOwn step ∧ ReadsOwn step) ↔
      step = liftLocal (fun i p => step i (fun _ => p) i) := by
  constructor
  · rintro ⟨hw, hr⟩
    funext i s j
    by_cases hj : j = i
    · subst hj
      have e : liftLocal (fun i p => step i (fun _ => p) i) j s j = step j (fun _ => s j) j := by
        simp [liftLocal, setAt]
      rw [e]
      exact hr j s (fun _ => s j) rfl
    · have e : liftLocal (fun i p => step i (fun _ => p) i) i s j = s j := by
        simp [liftLocal, setAt, hj]
      rw [e]
      exact hw i s j hj
  · intro h
    rw [h]
    exact ⟨liftLocal_writesOwn _, liftLocal_readsOwn _⟩

/-- Tenant-local steps on disjoint blocks commute pairwise. -/
theorem local_steps_commute {ι P : Type} [DecidableEq ι] (step : ι → (ι → P) → (ι → P))
    (hw : WritesOwn step) (hr : ReadsOwn step) (i j : ι) (s : ι → P) :
    step i (step j s) = step j (step i s) := by
  by_cases hij : i = j
  · subst hij; rfl
  · funext m
    by_cases hmi : m = i
    · subst hmi
      rw [hw j (step m s) m hij]
      exact hr m (step j s) s (hw j s m hij)
    · by_cases hmj : m = j
      · subst hmj
        rw [hw i (step m s) m hmi]
        exact (hr m (step i s) s (hw i s m hmi)).symm
      · rw [hw i (step j s) m hmi, hw j (step i s) m hmj, hw j s m hmj, hw i s m hmi]

/-- One tenant step slides past an entire later schedule. -/
theorem train_step_comm {ι P : Type} [DecidableEq ι] (step : ι → (ι → P) → (ι → P))
    (hw : WritesOwn step) (hr : ReadsOwn step) (k : ι) (w : List ι) (s : ι → P) :
    train step (step k s) w = step k (train step s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih =>
    show train step (step i (step k s)) w = step k (train step (step i s) w)
    rw [local_steps_commute step hw hr i k s]
    exact ih (step i s)

/-- O(1) tenant-local undo: invert block `k` in place, touch nothing else. -/
def localUndo {ι P : Type} [DecidableEq ι] (k : ι) (ginv : P → P) (s : ι → P) : ι → P :=
  setAt s k (ginv (s k))

/-- V7-M01 KEY 1 (corollary of `debit_iff`, sufficiency half): with disjoint params, read-only
    ports and a tenant-local objective, the O(1) in-place inverse of tenant `k`'s step erases
    that step exactly beneath EVERY later interleaved suffix. -/
theorem tenant_local_undo_exact {ι P : Type} [DecidableEq ι] (step : ι → (ι → P) → (ι → P))
    (hw : WritesOwn step) (hr : ReadsOwn step) (k : ι) (ginv : P → P)
    (hg : ∀ s, ginv (step k s k) = s k) :
    ∀ (s : ι → P) (w : List ι), localUndo k ginv (train step (step k s) w) = train step s w :=
  (Action.debit_iff (wordAction step) [k] (localUndo k ginv)).mpr
    ⟨fun s => by
        show localUndo k ginv (step k s) = s
        funext j
        by_cases hj : j = k
        · subst hj
          simp [localUndo, setAt, hg]
        · simp [localUndo, setAt, hj, hw k s j hj],
     fun s w => by
        show train step (step k s) w = step k (train step s w)
        exact train_step_comm step hw hr k w s⟩

/-- Keep only tenant `j`'s steps of a schedule. -/
def keepTenant {ι : Type} [DecidableEq ι] (j : ι) : List ι → List ι
  | []     => []
  | i :: w => if i = j then i :: keepTenant j w else keepTenant j w

/-- Delete every step of tenant `k` from a schedule (the cold-retrain schedule). -/
def dropTenant {ι : Type} [DecidableEq ι] (k : ι) : List ι → List ι
  | []     => []
  | i :: w => if i = k then dropTenant k w else i :: dropTenant k w

/-- O(1) hot excision of tenant `k`: overwrite its single block with its initial value. -/
def exciseHot {ι P : Type} [DecidableEq ι] (init : ι → P) (k : ι) (trained : ι → P) :
    ι → P :=
  setAt trained k (init k)

/-- Hot excision touches exactly one block (zero blast radius on other tenants). -/
theorem exciseHot_off_block {ι P : Type} [DecidableEq ι] (init trained : ι → P) (k j : ι)
    (h : j ≠ k) : exciseHot init k trained j = trained j := by
  simp [exciseHot, setAt, h]

theorem keep_coord_congr {ι P : Type} [DecidableEq ι] (step : ι → (ι → P) → (ι → P))
    (hr : ReadsOwn step) (j : ι) :
    ∀ (w : List ι) (s s' : ι → P), s j = s' j →
      train step s (keepTenant j w) j = train step s' (keepTenant j w) j := by
  intro w
  induction w with
  | nil => intro s s' h; exact h
  | cons i w ih =>
    intro s s' h
    by_cases hij : i = j
    · subst hij
      have e : keepTenant i (i :: w) = i :: keepTenant i w := by simp [keepTenant]
      rw [e]
      exact ih (step i s) (step i s') (hr i s s' h)
    · have e : keepTenant j (i :: w) = keepTenant j w := by simp [keepTenant, hij]
      rw [e]
      exact ih s s' h

/-- Block `j` after any interleaved schedule equals block `j` after tenant `j`'s steps alone. -/
theorem train_coord_keep {ι P : Type} [DecidableEq ι] (step : ι → (ι → P) → (ι → P))
    (hw : WritesOwn step) (hr : ReadsOwn step) (j : ι) :
    ∀ (w : List ι) (s : ι → P), train step s w j = train step s (keepTenant j w) j := by
  intro w
  induction w with
  | nil => intro s; rfl
  | cons i w ih =>
    intro s
    by_cases hij : i = j
    · subst hij
      have e : keepTenant i (i :: w) = i :: keepTenant i w := by simp [keepTenant]
      rw [e]
      exact ih (step i s)
    · have e : keepTenant j (i :: w) = keepTenant j w := by simp [keepTenant, hij]
      rw [e]
      show train step (step i s) w j = train step s (keepTenant j w) j
      rw [ih (step i s)]
      exact keep_coord_congr step hr j w (step i s) s (hw i s j (fun h => hij h.symm))

/-- A schedule with tenant `k` deleted never moves block `k`. -/
theorem drop_coord_fixed {ι P : Type} [DecidableEq ι] (step : ι → (ι → P) → (ι → P))
    (hw : WritesOwn step) (k : ι) :
    ∀ (w : List ι) (s : ι → P), train step s (dropTenant k w) k = s k := by
  intro w
  induction w with
  | nil => intro s; rfl
  | cons i w ih =>
    intro s
    by_cases hik : i = k
    · have e : dropTenant k (i :: w) = dropTenant k w := by simp [dropTenant, hik]
      rw [e]
      exact ih s
    · have e : dropTenant k (i :: w) = i :: dropTenant k w := by simp [dropTenant, hik]
      rw [e]
      show train step (step i s) (dropTenant k w) k = s k
      rw [ih (step i s)]
      exact hw i s k (fun h => hik h.symm)

theorem keep_drop {ι : Type} [DecidableEq ι] (j k : ι) (hjk : j ≠ k) :
    ∀ w : List ι, keepTenant j (dropTenant k w) = keepTenant j w := by
  intro w
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases hik : i = k
    · subst hik
      have hij : ¬ i = j := fun h => hjk h.symm
      simp [dropTenant, keepTenant, hij, ih]
    · by_cases hij : i = j
      · subst hij
        simp [dropTenant, keepTenant, hik, ih]
      · simp [dropTenant, keepTenant, hik, hij, ih]

/-- V7-M01 KEY 4 (Hot == Cold, full tenant): disjoint params + read-only ports + tenant-local
    objective imply that O(1) hot excision of tenant `k` from the state trained on ANY
    interleaved schedule `w` is bit-identical to cold retraining on `w` with every `k`-step
    deleted. No inverse map, no replay, no assumption on the schedule. -/
theorem disjoint_local_schedule_hot_eq_cold {ι P : Type} [DecidableEq ι]
    (step : ι → (ι → P) → (ι → P)) (hw : WritesOwn step) (hr : ReadsOwn step)
    (s : ι → P) (w : List ι) (k : ι) :
    exciseHot s k (train step s w) = train step s (dropTenant k w) := by
  funext j
  by_cases hjk : j = k
  · subst hjk
    have e : exciseHot s j (train step s w) j = s j := by simp [exciseHot, setAt]
    rw [e]
    exact (drop_coord_fixed step hw j w s).symm
  · rw [exciseHot_off_block s (train step s w) k j hjk,
        train_coord_keep step hw hr j w s,
        train_coord_keep step hw hr j (dropTenant k w) s,
        keep_drop j k hjk w]

/-- k! invariance: under the same hypotheses, ANY reordering of the schedule (in particular all
    k! enrollment orders of k tenants) yields the identical trained state. -/
theorem train_perm {ι P : Type} [DecidableEq ι] (step : ι → (ι → P) → (ι → P))
    (hw : WritesOwn step) (hr : ReadsOwn step) {w₁ w₂ : List ι} (h : List.Perm w₁ w₂)
    (s : ι → P) : train step s w₁ = train step s w₂ := by
  induction h generalizing s with
  | nil => rfl
  | cons x _ ih => exact ih (step x s)
  | swap x y l =>
    show train step (step x (step y s)) l = train step (step y (step x s)) l
    rw [local_steps_commute step hw hr x y s]
  | trans _ _ ih₁ ih₂ => exact (ih₁ s).trans (ih₂ s)

/-! ## Section 4. Obstructions: coupled joint objectives -/

/-- All-ones initial state. -/
def ones : Nat → Int := fun _ => 1

/-- Shared BILINEAR objective `L = -(a * b)` (tenant A owns block 0, B owns block 1),
    exact gradient step with learning rate 1. Each tenant writes only its own block. -/
def bilinStep : Nat → (Nat → Int) → (Nat → Int) := fun i s =>
  if i = 0 then setAt s 0 (s 0 + s 1)
  else if i = 1 then setAt s 1 (s 1 + s 0)
  else s

/-- Exact inverse of each bilinear step. -/
def bilinInv : Nat → (Nat → Int) → (Nat → Int) := fun i s =>
  if i = 0 then setAt s 0 (s 0 - s 1)
  else if i = 1 then setAt s 1 (s 1 - s 0)
  else s

theorem bilinStep_writesOwn : WritesOwn bilinStep := by
  intro i s j hj
  unfold bilinStep
  by_cases h0 : i = 0
  · subst h0; simp [setAt, hj]
  · by_cases h1 : i = 1
    · subst h1; simp [setAt, hj]
    · simp [h0, h1]

/-- Every entangled step is invertible: the obstruction below is NOT information loss. -/
theorem bilin_each_step_invertible (i : Nat) (s : Nat → Int) :
    bilinInv i (bilinStep i s) = s := by
  funext j
  by_cases h0 : i = 0
  · subst h0
    by_cases hj : j = 0
    · subst hj; simp [bilinInv, bilinStep, setAt]
    · simp [bilinInv, bilinStep, setAt, hj]
  · by_cases h1 : i = 1
    · subst h1
      by_cases hj : j = 1
      · subst hj; simp [bilinInv, bilinStep, setAt]
      · simp [bilinInv, bilinStep, setAt, hj]
    · simp [bilinInv, bilinStep, h0, h1]

/-- V7-M01 KEY 2 (corollary of `debit_iff`, necessity half): under a shared bilinear objective,
    even with disjoint params and invertible steps, NO undo operator of any cost erases tenant
    A's step beneath every suffix: such an undo would force A's step to commute with B's. -/
theorem entangled_no_undo_countermodel :
    WritesOwn bilinStep ∧
    ¬ ∃ undo : (Nat → Int) → (Nat → Int),
        ∀ (s : Nat → Int) (w : List Nat),
          undo (train bilinStep (bilinStep 0 s) w) = train bilinStep s w := by
  refine ⟨bilinStep_writesOwn, ?_⟩
  rintro ⟨undo, h⟩
  have hc := ((Action.debit_iff (wordAction bilinStep) [0] undo).mp h).2 ones [1]
  exact absurd (congrFun hc 0) (by decide)

/-- Shared QUADRATIC objective `L(a, b) = (t - a * b)^2 / 2` over tenant A (block 0) and
    tenant B (block 1); exact gradient step, learning rate 1. The target `t` is the read-only
    lateral port: a parameter, never part of the mutable state. Each tenant writes only its
    own block, but its gradient reads the other tenant's LIVE block through the joint loss. -/
def jointStep (t : Int) : Nat → (Nat → Int) → (Nat → Int) := fun i s =>
  if i = 0 then setAt s 0 (s 0 + s 1 * (t - s 0 * s 1))
  else if i = 1 then setAt s 1 (s 1 + s 0 * (t - s 0 * s 1))
  else s

theorem jointStep_writesOwn (t : Int) : WritesOwn (jointStep t) := by
  intro i s j hj
  unfold jointStep
  by_cases h0 : i = 0
  · subst h0; simp [setAt, hj]
  · by_cases h1 : i = 1
    · subst h1; simp [setAt, hj]
    · simp [h0, h1]

/-- V7-M01 KEY 3 (shared-loss entanglement witness): disjoint params (`WritesOwn`) and a
    read-only port `t = 2`, but a coupled joint objective (`¬ ReadsOwn`). On schedule [A, B]
    from (1, 1): hot excision of A leaves B at 1, cold retraining on [B] puts B at 2
    (Hot != Cold), and the two enrollment orders disagree on A's block (2 vs 1). -/
theorem shared_loss_entanglement_witness :
    WritesOwn (jointStep 2) ∧ ¬ ReadsOwn (jointStep 2) ∧
    train (jointStep 2) ones [0, 1] 0 = 2 ∧
    train (jointStep 2) ones [0, 1] 1 = 1 ∧
    exciseHot ones 0 (train (jointStep 2) ones [0, 1]) 1 = 1 ∧
    dropTenant 0 [0, 1] = [1] ∧
    train (jointStep 2) ones (dropTenant 0 [0, 1]) 1 = 2 ∧
    train (jointStep 2) ones [1, 0] 0 = 1 := by
  refine ⟨jointStep_writesOwn 2, ?_, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  intro h
  have e := h 1 ones (setAt ones 0 2) (by decide)
  exact absurd e (by decide)

/-- Necessity of the tenant-local objective: disjoint params plus read-only ports ALONE do not
    imply Hot == Cold. (`ReadsOwn` cannot be dropped from
    `disjoint_local_schedule_hot_eq_cold`.) -/
theorem read_only_ports_insufficient :
    ¬ ∀ (step : Nat → (Nat → Int) → (Nat → Int)), WritesOwn step →
        ∀ (s : Nat → Int) (w : List Nat) (k : Nat),
          exciseHot s k (train step s w) = train step s (dropTenant k w) := by
  intro h
  have e := congrFun (h (jointStep 2) (jointStep_writesOwn 2) ones [0, 1] 0) 1
  exact absurd e (by decide)

/-- k! invariance also fails under the coupled objective. -/
theorem shared_loss_order_dependence :
    ¬ ∀ (step : Nat → (Nat → Int) → (Nat → Int)), WritesOwn step →
        ∀ (s : Nat → Int) (w₁ w₂ : List Nat), List.Perm w₁ w₂ →
          train step s w₁ = train step s w₂ := by
  intro h
  have e := congrFun (h (jointStep 2) (jointStep_writesOwn 2) ones [0, 1] [1, 0]
    (List.Perm.swap 1 0 [])) 0
  exact absurd e (by decide)

/-! ## Section 5. Concrete nontrivial witnesses -/

/-- Three tenant-local updates driven by the read-only port `t`:
    tenant 0: gradient step on (p - t)^2 / 2 with rate 2 (reflection about t, invertible);
    tenant 1: gradient step on the linear loss -t * p (translation by t);
    tenant 2: gradient step on the linear loss p (translation by -1). -/
def locUpd (t : Int) : Nat → Int → Int
  | 0, p => 2 * t - p
  | 1, p => p + t
  | 2, p => p - 1
  | _, p => p

/-- The 3-tenant step family at port value `t = 5`. -/
def S5 : Nat → (Nat → Int) → (Nat → Int) := liftLocal (locUpd 5)

/-- Initial blocks 1, 2, 3, ... -/
def ramp : Nat → Int := fun i => (i : Int) + 1

/-- An 8-step interleaved schedule with every tenant stepping more than once. -/
def sched : List Nat := [0, 1, 2, 1, 0, 1, 2, 0]

/-- Witness 1 (non-vacuity of KEY 4): the trained blocks are (9, 17, 1); deleting tenant 1's
    three steps gives the cold schedule [0, 2, 0, 2, 0] with blocks (9, 2, 1); O(1) hot
    excision agrees with the cold retrain on every live block. -/
theorem local_three_tenant_witness :
    train S5 ramp sched 0 = 9 ∧ train S5 ramp sched 1 = 17 ∧ train S5 ramp sched 2 = 1 ∧
    dropTenant 1 sched = [0, 2, 0, 2, 0] ∧
    train S5 ramp (dropTenant 1 sched) 0 = 9 ∧
    train S5 ramp (dropTenant 1 sched) 1 = 2 ∧
    train S5 ramp (dropTenant 1 sched) 2 = 1 ∧
    (∀ j, j < 3 → exciseHot ramp 1 (train S5 ramp sched) j =
                   train S5 ramp (dropTenant 1 sched) j) := by
  decide

/-- KEY 4 instantiated on the witness family: Hot == Cold as functions, every schedule. -/
theorem S5_hot_eq_cold (s : Nat → Int) (w : List Nat) (k : Nat) :
    exciseHot s k (train S5 s w) = train S5 s (dropTenant k w) :=
  disjoint_local_schedule_hot_eq_cold S5 (liftLocal_writesOwn _) (liftLocal_readsOwn _) s w k

/-- KEY 1 instantiated: subtracting `t = 5` from block 1 undoes one tenant-1 step beneath
    every suffix. -/
theorem S5_tenant1_undo (s : Nat → Int) (w : List Nat) :
    localUndo 1 (fun p => p - 5) (train S5 (S5 1 s) w) = train S5 s w :=
  tenant_local_undo_exact S5 (liftLocal_writesOwn _) (liftLocal_readsOwn _) 1 (fun p => p - 5)
    (by intro s; simp [S5, liftLocal, setAt, locUpd]) s w

/-- Witness 2 (non-vacuity of KEY 1): undo after a suffix that contains further steps of the
    SAME tenant and of both others, checked on all three blocks. -/
theorem local_undo_witness :
    (∀ j, j < 3 → localUndo 1 (fun p => p - 5) (train S5 (S5 1 ramp) sched) j =
                   train S5 ramp sched j) ∧
    train S5 (S5 1 ramp) sched 1 = 22 := by
  decide

/-- Witness 3 (k! = 6): all six enrollment orders of the three tenants give blocks (9, 7, 2). -/
theorem k_factorial_witness :
    (∀ j, j < 3 → train S5 ramp [0, 2, 1] j = train S5 ramp [0, 1, 2] j) ∧
    (∀ j, j < 3 → train S5 ramp [1, 0, 2] j = train S5 ramp [0, 1, 2] j) ∧
    (∀ j, j < 3 → train S5 ramp [1, 2, 0] j = train S5 ramp [0, 1, 2] j) ∧
    (∀ j, j < 3 → train S5 ramp [2, 0, 1] j = train S5 ramp [0, 1, 2] j) ∧
    (∀ j, j < 3 → train S5 ramp [2, 1, 0] j = train S5 ramp [0, 1, 2] j) ∧
    train S5 ramp [0, 1, 2] 0 = 9 ∧ train S5 ramp [0, 1, 2] 1 = 7 ∧
    train S5 ramp [0, 1, 2] 2 = 2 := by
  decide

/-- Witness 4 (column bank): trunk 10t plus three gated columns at t = 3 and t = -1; hot
    subtraction of the middle (gated) column equals the cold rebuild. -/
def colA : Int → Int := fun t => 3 * t
def colGated : Int → Int := fun t => if 0 < t then 2 * t - 1 else 0
def colC : Int → Int := fun t => 1 - t

theorem column_bank_witness :
    serve id (fun t => 10 * t) [colA, colGated, colC] 3 = 42 ∧
    serve id (fun t => 10 * t) [colA, colGated, colC] 3 - colGated 3 =
      serve id (fun t => 10 * t) [colA, colC] 3 ∧
    serve id (fun t => 10 * t) [colA, colGated, colC] (-1) =
      serve id (fun t => 10 * t) [colA, colC] (-1) ∧
    serve id (fun t => 10 * t) [colC, colA, colGated] 3 =
      serve id (fun t => 10 * t) [colA, colGated, colC] 3 := by
  decide

end V7M01

#print axioms V7M01.Action.debit_iff
#print axioms V7M01.column_debit_exact
#print axioms V7M01.column_hot_eq_cold
#print axioms V7M01.bankSum_perm
#print axioms V7M01.tenant_local_iff_lift
#print axioms V7M01.local_steps_commute
#print axioms V7M01.tenant_local_undo_exact
#print axioms V7M01.disjoint_local_schedule_hot_eq_cold
#print axioms V7M01.train_perm
#print axioms V7M01.bilin_each_step_invertible
#print axioms V7M01.entangled_no_undo_countermodel
#print axioms V7M01.shared_loss_entanglement_witness
#print axioms V7M01.read_only_ports_insufficient
#print axioms V7M01.shared_loss_order_dependence
#print axioms V7M01.local_three_tenant_witness
#print axioms V7M01.S5_hot_eq_cold
#print axioms V7M01.S5_tenant1_undo
#print axioms V7M01.local_undo_witness
#print axioms V7M01.k_factorial_witness
#print axioms V7M01.column_bank_witness
