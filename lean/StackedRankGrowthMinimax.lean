import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/- [PROVED-LEAN] V3-A04. Exact observations over a field. V may itself be a
reachable subspace. All masks use the same codomain (pad outputs if necessary). -/
set_option autoImplicit false
noncomputable section
namespace StackedRank
open Module LinearMap Submodule
open scoped Classical
variable {K V Y D M : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D]

abbrev Rows (A : V →ₗ[K] Y) := A.ker.dualAnnihilator
abbrev rk (A : V →ₗ[K] Y) := finrank K A.range
abbrev stack (A : M → V →ₗ[K] Y) := LinearMap.pi A

theorem rows_dual (A : V →ₗ[K] Y) : Rows A = A.dualMap.range :=
  (LinearMap.range_dualMap_eq_dualAnnihilator_ker A).symm

theorem stacked_rows [Finite M] (A : M → V →ₗ[K] Y) :
    Rows (stack A) = ⨆ s, Rows (A s) := by
  unfold Rows stack
  rw [ker_pi, Subspace.dualAnnihilator_iInf_eq]

theorem table_exact {X C R : Type} [Nonempty X] [Finite X] [Finite C] (out : X → M → R) :
    (∃ (enc : X → C) (dec : C → M → R), ∀ x m, dec (enc x) m = out x m) ↔
    Nat.card (Set.range out) ≤ Nat.card C := by
  let h : Function.Surjective (Set.rangeFactorization out) := Set.rangeFactorization_surjective
  constructor
  · rintro ⟨enc,dec,ok⟩
    apply Nat.card_le_card_of_injective (fun u => enc (Function.surjInv h u))
    intro u v he
    have hu : ∀ w, out (Function.surjInv h w) = w.val :=
      fun w => congrArg Subtype.val (Function.surjInv_eq h w)
    apply Subtype.ext
    rw [← hu u, ← hu v]
    funext m
    rw [← ok, ← ok, show enc (Function.surjInv h u) = enc (Function.surjInv h v) from he]
  · intro hc
    let := Fintype.ofFinite (Set.range out)
    let := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    refine ⟨fun x => f (Set.rangeFactorization out x), fun c => (Function.invFun f c).val, ?_⟩
    intro x m
    dsimp only
    rw [Function.leftInverse_invFun f.injective]
    rfl

section Dimension
variable [FiniteDimensional K V]

theorem rows_rank (A : V →ₗ[K] Y) : finrank K (Rows A) = rk A := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq A.ker
  have g := A.finrank_range_add_finrank_ker
  unfold Rows rk
  omega

theorem stacked_rank (A : M → V →ₗ[K] Y) :
    rk (stack A) = finrank K V - finrank K ↥(⨅ s, (A s).ker) := by
  rw [← ker_pi]
  exact Nat.eq_sub_of_add_eq (stack A).finrank_range_add_finrank_ker

theorem alphabet_lower [Finite K] {C : Type} [Finite C] (A : V →ₗ[K] Y)
    (enc : V → C) (ok : ∀ x y, enc x = enc y → A x = A y) :
    Nat.card K ^ rk A ≤ Nat.card C := by
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have h : ∀ u, A (g u) = u.val := fun u =>
    congrArg Subtype.val (DFunLike.congr_fun hg u)
  rw [← Module.natCard_eq_pow_finrank (K := K) (V := A.range)]
  apply Nat.card_le_card_of_injective (fun u => enc (g u))
  intro u v e
  exact Subtype.ext ((h u).symm.trans ((ok _ _ e).trans (h v)))

theorem masked_lower [Finite K] {C : Type} [Finite C] (A : M → V →ₗ[K] Y)
    (enc : V → C) (dec : C → M → Y) (h : ∀ x s, dec (enc x) s = A s x) :
    Nat.card K ^ rk (stack A) ≤ Nat.card C := by
  refine alphabet_lower (stack A) enc ?_
  intro x y eq
  funext s
  exact (h x s).symm.trans ((congrArg (fun c => dec c s) eq).trans (h y s))

theorem fixed_bits (n k : ℕ) : Nat.clog 2 n ≤ k ↔ n ≤ 2 ^ k :=
  Nat.clog_le_iff_le_pow (by decide)

theorem fixed_lanes [Finite K] (r k : ℕ) :
    Nat.card K ^ r ≤ Nat.card K ^ k ↔ r ≤ k := by
  let := Fintype.ofFinite K
  apply Nat.pow_le_pow_iff_right
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

theorem stacked_iff [Finite K] {C : Type} [Finite C] (A : M → V →ₗ[K] Y) :
    (∃ (enc : V → C) (dec : C → M → Y), ∀ x s, dec (enc x) s = A s x) ↔
    Nat.card K ^ rk (stack A) ≤ Nat.card C := by
  have : Finite V := Module.finite_of_finite K
  change (∃ (enc : V → C) (dec : C → M → Y), ∀ x s, dec (enc x) s = stack A x s) ↔ _
  rw [table_exact]
  change Nat.card (stack A).range ≤ _ ↔ _
  rw [Module.natCard_eq_pow_finrank (K := K) (V := (stack A).range)]

theorem bit_budget [Finite K] (A : M → V →ₗ[K] Y) (k : ℕ) :
    (∃ (enc : V → Fin k → Fin 2) (dec : (Fin k → Fin 2) → M → Y),
      ∀ x s, dec (enc x) s = A s x) ↔ Nat.clog 2 (Nat.card K ^ rk (stack A)) ≤ k := by
  rw [stacked_iff, Nat.card_fun, Nat.card_fin, Nat.card_fin, fixed_bits]

end Dimension

section Pivots
variable {d : ℕ} (e : Basis (Fin d) K V) (B : V →ₗ[K] Y)

def col (j : Fin d) : B.range := B.rangeRestrict (e j)
def Pivot (j : Fin d) : Prop :=
  col e B j ∉ span K (col e B '' Set.Iio j)
abbrev Piv := {j // Pivot e B j}

theorem pivots_free :
    LinearIndependent K (fun i : Piv e B => col e B i.val) := by
  rw [linearIndependent_iff']
  intro s g hz i hi
  by_contra hn
  let t := s.filter (fun j => g j ≠ 0)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  let m := t.max' ht
  have hm : m ∈ t := t.max'_mem ht
  have hsum : ∑ j ∈ t, g j • col e B j.val = 0 := by
    refine Eq.trans (Finset.sum_filter_of_ne ?_) hz
    intro j _ h
    exact fun z => h (by rw [z, zero_smul])
  rw [← Finset.add_sum_erase _ _ hm] at hsum
  apply m.property
  apply (Submodule.smul_mem_iff _ (Finset.mem_filter.mp hm).2).mp
  rw [eq_neg_of_add_eq_zero_left hsum]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro j hj
  obtain ⟨hne,htj⟩ := Finset.mem_erase.mp hj
  apply Submodule.smul_mem
  apply subset_span
  exact ⟨j.val, show j < m from lt_of_le_of_ne (Finset.le_max' t j htj) hne, rfl⟩

theorem earlier_span (j : Fin d) : col e B j ∈
    span K ((fun i : Piv e B => col e B i.val) '' {i | i.val ≤ j}) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : Pivot e B j
    · exact subset_span ⟨⟨j,hj⟩, show j ≤ j from le_rfl, rfl⟩
    unfold Pivot at hj
    refine (show span K (col e B '' Set.Iio j) ≤ _ from ?_) (not_not.mp hj)
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact span_mono (Set.image_mono (fun k hk => show k.val ≤ j from le_trans (show k.val ≤ i from hk) (show i ≤ j from le_of_lt hi))) (ih i hi)

def pivotBasis : Basis (Piv e B) K B.range :=
  Basis.mk (pivots_free e B) (by
    have h : span K (Set.range (col e B)) = ⊤ := by
      have h' := congrArg (Submodule.map B.rangeRestrict) e.span_eq
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, range_rangeRestrict] at h'
      exact h'
    rw [← h]
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact span_mono (Set.image_subset_range _ _) (earlier_span e B j))

def features : V →ₗ[K] (Piv e B → K) :=
  (pivotBasis e B).equivFun.toLinearMap.comp B.rangeRestrict

theorem rref_rows : Rows (features e B) = Rows B := by
  unfold Rows features
  rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _), ker_rangeRestrict]

theorem pivot_count : Nat.card (Piv e B) = rk B :=
  (finrank_eq_nat_card_basis (pivotBasis e B)).symm

theorem pivot_identity (i j : Piv e B) :
    features e B (e i.val) j = if i = j then 1 else 0 := by
  have h : pivotBasis e B i = col e B i.val := Basis.mk_apply _ _ _
  change (pivotBasis e B).equivFun (col e B i.val) j = _
  rw [← h, Basis.equivFun_self]

theorem before_pivot (i : Piv e B) (j : Fin d) (hj : j < i.val) :
    features e B (e j) i = 0 := by
  let f := (LinearMap.proj i : (Piv e B → K) →ₗ[K] K).comp
    (pivotBasis e B).equivFun.toLinearMap
  change col e B j ∈ f.ker
  suffices span K ((fun k : Piv e B => col e B k.val) '' {k | k.val ≤ j}) ≤ f.ker from
    this (earlier_span e B j)
  apply span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  have hne : k ≠ i := by
    rintro rfl
    exact (not_le_of_gt hj) hk
  change features e B (e k.val) i = 0
  rw [pivot_identity, ite_eq_right hne]

def restore : (Piv e B → K) →ₗ[K] Y :=
  B.range.subtype.comp (pivotBasis e B).equivFun.symm.toLinearMap

theorem decode (x : V) : restore e B (features e B x) = B x := by
  change ((pivotBasis e B).equivFun.symm
    ((pivotBasis e B).equivFun (B.rangeRestrict x))).val = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem decode_mask (A : M → V →ₗ[K] Y) (x : V) (s : M) :
    restore e (stack A) (features e (stack A) x) s = A s x := by
  rw [decode]
  rfl

theorem exact_alphabet [Finite K] :
    Nat.card (Piv e B → K) = Nat.card K ^ rk B := by
  rw [Nat.card_fun, pivot_count]

end Pivots

section Deletion
variable {d : ℕ} (e : Basis (Fin d) K V) (B C : V →ₗ[K] Y)

def pivotLift : B.range →ₗ[K] V :=
  (pivotBasis e B).constr K (fun i => e i.val)

theorem pivot_section : B.rangeRestrict.comp (pivotLift e B) = LinearMap.id := by
  apply (pivotBasis e B).ext
  intro i
  rw [comp_apply, pivotLift, Basis.constr_basis, id_apply]
  exact (show pivotBasis e B i = col e B i.val from Basis.mk_apply _ _ _).symm

def representative : (Piv e B → K) →ₗ[K] V :=
  (pivotLift e B).comp (pivotBasis e B).equivFun.symm.toLinearMap

theorem represents (x : V) : B (representative e B (features e B x)) = B x := by
  change B (pivotLift e B ((pivotBasis e B).equivFun.symm
    ((pivotBasis e B).equivFun (B.rangeRestrict x)))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg Subtype.val (DFunLike.congr_fun (pivot_section e B) (B.rangeRestrict x))

def project : (Piv e B → K) →ₗ[K] (Piv e C → K) :=
  (features e C).comp (representative e B)

theorem projection_cold (h : B.ker ≤ C.ker) (x : V) :
    project e B C (features e B x) = features e C x := by
  let y := representative e B (features e B x)
  have hy : y - x ∈ B.ker := by rw [mem_ker, map_sub, represents, sub_self]
  have he : C y = C x := sub_eq_zero.mp ((map_sub C y x).symm.trans (mem_ker.mp (h hy)))
  exact congrArg (pivotBasis e C).equivFun (show C.rangeRestrict y = C.rangeRestrict x
    from Subtype.ext he)

inductive Chain (start : V →ₗ[K] Y) : (V →ₗ[K] Y) → Type where
  | nil : Chain start start
  | step {mid last : V →ₗ[K] Y} : Chain start mid → mid.ker ≤ last.ker → Chain start last

def hot {start : V →ₗ[K] Y} : {last : V →ₗ[K] Y} → Chain start last →
    (Piv e start → K) → (Piv e last → K)
  | _, .nil, z => z
  | _, .step t _, z => project e _ _ (hot t z)

theorem hot_cold (t : Chain B C) (x : V) : hot e t (features e B x) = features e C x := by
  induction t with
  | nil => rfl
  | step t h ih => rw [hot, ih, projection_cold _ _ _ h]

theorem path_bytes (t u : Chain B C) (x : V) (write : (Piv e C → K) → List UInt8) :
    write (hot e t (features e B x)) = write (hot e u (features e B x)) := by
  rw [hot_cold, hot_cold]

def masked (A : M → V →ₗ[K] Y) (S : Set M) :=
  stack (fun s => if s ∈ S then A s else 0)

theorem restrict_masks (A : M → V →ₗ[K] Y) {S T : Set M} (h : T ⊆ S) :
    (masked A S).ker ≤ (masked A T).ker := by
  intro x hx
  rw [mem_ker] at hx ⊢
  funext s
  by_cases hs : s ∈ T
  · simpa [masked, stack, hs, h hs] using congrFun hx s
  · simp [masked, stack, hs]

end Deletion

abbrev Space (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Subspace K (Dual K V)

def gap (W : Space K V) (A : V →ₗ[K] Y) :=
  finrank K ↥(W ⊔ Rows A) - finrank K W

section Extension
variable [FiniteDimensional K V]

def observe (W : Space K V) :=
  (finBasis K (V ⧸ W.dualCoannihilator)).equivFun.toLinearMap.comp W.dualCoannihilator.mkQ

theorem observation_ker (W : Space K V) : (observe W).ker = W.dualCoannihilator := by
  refine Eq.trans (b := W.dualCoannihilator.mkQ.ker) ?_ W.dualCoannihilator.ker_mkQ
  ext x
  rw [mem_ker, mem_ker]
  exact (finBasis K (V ⧸ W.dualCoannihilator)).equivFun.map_eq_zero_iff

theorem observation_width (W : Space K V) :
    finrank K (V ⧸ W.dualCoannihilator) = finrank K W := by
  exact Nat.add_right_cancel (W.dualCoannihilator.finrank_quotient_add_finrank.trans
    (Subspace.finrank_add_finrank_dualCoannihilator_eq W).symm)

theorem observation_rows (W : Space K V) : Rows (observe W) = W := by
  unfold Rows
  rw [observation_ker, Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem extend_rows (W : Space K V) (A : V →ₗ[K] Y) :
    ∃ P : Space K V, W ⊓ P = ⊥ ∧ W ⊔ P = W ⊔ Rows A ∧ finrank K P = gap W A := by
  obtain ⟨Q,h⟩ := W.exists_isCompl
  let P := Q ⊓ (W ⊔ Rows A)
  have hd : W ⊓ P = ⊥ := by unfold P; rw [← inf_assoc, h.inf_eq_bot, bot_inf_eq]
  have hs : W ⊔ P = W ⊔ Rows A := by
    unfold P
    rw [← sup_inf_assoc_of_le Q le_sup_left, h.sup_eq_top, top_inf_eq]
  refine ⟨P,hd,hs,?_⟩
  have f := finrank_sup_add_finrank_inf_eq W P
  rw [hd, hs, finrank_bot, Nat.add_zero] at f
  unfold gap
  omega

omit [FiniteDimensional K V] in
theorem factor (Z : V →ₗ[K] D) (A : V →ₗ[K] Y) (h : Rows A ≤ Rows Z) :
    ∃ dec : D → Y, ∀ x, dec (Z x) = A x := by
  have hk : Z.ker ≤ A.ker := Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp h
  refine ⟨fun z => if hz : ∃ x, Z x = z then A hz.choose else 0, fun x => ?_⟩
  have hx : ∃ y, Z y = Z x := ⟨x,rfl⟩
  dsimp only
  rw [dite_eq_left hx]
  have he : hx.choose - x ∈ Z.ker := by rw [mem_ker, map_sub, hx.choose_spec, sub_self]
  simpa [mem_ker, sub_eq_zero, map_sub] using hk he

theorem supplement (Z : V →ₗ[K] D) (A : V →ₗ[K] Y) :
    ∃ (n : ℕ) (Q : V →ₗ[K] (Fin n → K)) (dec : D × (Fin n → K) → Y),
    n = gap (Rows Z) A ∧ (∀ x, dec (Z x, Q x) = A x) ∧
    Rows Z ⊓ Rows Q = ⊥ ∧ Rows Z ⊔ Rows Q = Rows Z ⊔ Rows A := by
  obtain ⟨P,hd,hs,hp⟩ := extend_rows (Rows Z) A
  have h : Rows A ≤ Rows (Z.prod (observe P)) := by
    unfold Rows
    rw [ker_prod, Subspace.dualAnnihilator_inf_eq, observation_ker,
      Subspace.dualCoannihilator_dualAnnihilator_eq]
    exact le_sup_right.trans hs.ge
  obtain ⟨dec,hdec⟩ := factor _ _ h
  refine ⟨_,observe P,dec,(observation_width P).trans hp,hdec,?_⟩
  rw [observation_rows]
  exact ⟨hd,hs⟩

theorem conditional_price (Z : V →ₗ[K] D) (A : V →ₗ[K] Y) :
    gap (Rows Z) A = rk (Z.prod A) - rk Z := by
  rw [← rows_rank, ← rows_rank Z]
  unfold gap Rows
  rw [ker_prod, Subspace.dualAnnihilator_inf_eq]

theorem conditional_lower [Finite K] {C : Type} [Finite C]
    (Z : V →ₗ[K] D) (A : V →ₗ[K] Y) (enc : V → C) (dec : D → C → Y)
    (ok : ∀ x, dec (Z x) (enc x) = A x) :
    Nat.card K ^ gap (Rows Z) A ≤ Nat.card C := by
  have : Finite Z.range := Module.finite_of_finite K
  have h := alphabet_lower (Z.prod A) (fun x => (Z.rangeRestrict x, enc x)) (by
    intro x y eq
    have e : Z x = Z y := congrArg (fun v => v.1.val) eq
    exact Prod.ext e ((ok x).symm.trans ((congrArg (fun v => dec v.1.val v.2) eq).trans (ok y))))
  rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := K) (V := Z.range)] at h
  have hl : rk Z ≤ rk (Z.prod A) := by
    rw [← rows_rank, ← rows_rank]
    apply finrank_mono
    unfold Rows
    rw [ker_prod, Subspace.dualAnnihilator_inf_eq]
    exact le_sup_left
  rw [conditional_price]
  apply Nat.le_of_mul_le_mul_left (c := Nat.card K ^ rk Z)
  · rw [← pow_add, Nat.add_sub_of_le hl]
    exact h
  · exact pow_pos Nat.card_pos _

end Extension

/- Each internal node reads one field symbol. Its children and leaf values
are unrestricted. The initial tree may depend on the cache and mask. -/
inductive Tree (K V Y : Type) [Field K] [AddCommGroup V] [Module K V] : ℕ → Type where
  | leaf {t : ℕ} (y : Y) : Tree K V Y t
  | ask {t : ℕ} (f : Dual K V) (next : K → Tree K V Y t) : Tree K V Y (t+1)

def run {t : ℕ} (x : V) : Tree K V Y t → Y
  | .leaf y => y
  | .ask f next => run x (next (f x))

def trace {t : ℕ} (x : V) : Tree K V Y t → List K
  | .leaf _ => []
  | .ask f next => f x :: trace x (next (f x))

omit [AddCommGroup Y] [Module K Y] in
theorem read_vector {n t : ℕ} (h : n ≤ t) (q : Fin n → Dual K V) (g : (Fin n → K) → Y) :
    ∃ T : Tree K V Y t, ∀ x, run x T = g (fun i => q i x) := by
  induction n generalizing t with
  | zero =>
    refine ⟨.leaf (g 0), fun x => congrArg g ?_⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      have hg := fun a : K => ih (t := t) (by omega) (fun i => q i.succ)
        (fun v => g (Fin.cons a v))
      refine ⟨.ask (q 0) (fun a => (hg a).choose), fun x => ?_⟩
      rw [run, (hg _).choose_spec]
      exact congrArg g (Fin.cons_self_tail (fun i => q i x))

variable [FiniteDimensional K V]

theorem scalar_rank (f : Dual K V) : finrank K (Rows f) ≤ 1 := by
  rw [rows_rank]
  exact (Submodule.finrank_le f.range).trans_eq (finrank_self K)

theorem one_probe (W : Space K V) (f : Dual K V) :
    finrank K W.dualCoannihilator ≤ finrank K (W ⊔ Rows f).dualCoannihilator + 1 := by
  have a := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  have b := Subspace.finrank_add_finrank_dualCoannihilator_eq (W ⊔ Rows f)
  have c := finrank_sup_add_finrank_inf_eq W (Rows f)
  have e := scalar_rank f
  omega

omit [AddCommGroup Y] [Module K Y] in
theorem zero_path {t : ℕ} (T : Tree K V Y t) (W : Space K V) :
    ∃ L : Subspace K V, L ≤ W.dualCoannihilator ∧
    finrank K W.dualCoannihilator ≤ finrank K L + t ∧ ∀ x ∈ L, trace x T = trace 0 T ∧ run x T = run 0 T := by
  induction T generalizing W with
  | leaf y => exact ⟨_, le_rfl, Nat.le_add_right _ _, fun _ _ => ⟨rfl,rfl⟩⟩
  | ask f next ih =>
    obtain ⟨L,hL,hd,he⟩ := ih 0 (W ⊔ Rows f)
    have hh := one_probe W f
    unfold Rows at hL
    rw [dualCoannihilator_sup_eq, Subspace.dualAnnihilator_dualCoannihilator_eq] at hL
    refine ⟨L, hL.trans inf_le_left, by omega, fun x hx => ?_⟩
    have hfx : f x = 0 := mem_ker.mp (hL hx).2
    rw [trace, trace, run, run, hfx, map_zero]
    exact ⟨congrArg (List.cons (0 : K)) (he x hx).1, (he x hx).2⟩

theorem adaptive_pair {t : ℕ} (W : Space K V) (A : V →ₗ[K] Y)
    (short : t < gap W A) (T : Tree K V Y t) :
    ∃ x, observe W x = observe W 0 ∧ trace x T = trace 0 T ∧ run x T = run 0 T ∧ A x ≠ A 0 := by
  obtain ⟨L,hL,hd,he⟩ := zero_path T W
  have hn : ¬ L ≤ A.ker := by
    intro h
    have hl : L ≤ (W ⊔ Rows A).dualCoannihilator := by
      unfold Rows
      rw [dualCoannihilator_sup_eq, Subspace.dualAnnihilator_dualCoannihilator_eq]
      exact le_inf hL h
    have a := finrank_mono hl
    have b := Subspace.finrank_add_finrank_dualCoannihilator_eq (W ⊔ Rows A)
    have c := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    unfold gap at short
    omega
  by_contra h
  apply hn
  intro x hx
  rw [mem_ker]
  by_contra ne
  apply h
  refine ⟨x,?_,(he x hx).1,(he x hx).2,by rwa [map_zero]⟩
  rw [map_zero, ← mem_ker, observation_ker]
  exact hL hx

def feasible (W : Space K V) (A : V →ₗ[K] Y) (t : ℕ) : Prop :=
  ∃ plan : (Fin (finrank K (V ⧸ W.dualCoannihilator)) → K) → Tree K V Y t,
    ∀ x, run x (plan (observe W x)) = A x

theorem adaptive_exact (W : Space K V) (A : V →ₗ[K] Y) (t : ℕ) :
    feasible W A t ↔ gap W A ≤ t := by
  constructor
  · rintro ⟨plan,ok⟩
    by_contra! h
    obtain ⟨x,hx,_,hr,ne⟩ := adaptive_pair W A h (plan (observe W 0))
    exact ne (by rw [← ok, ← ok 0, hx, hr])
  · intro h
    obtain ⟨n,Q,g,hn,hg,_⟩ := supplement (observe W) A
    rw [observation_rows] at hn
    have q := fun z => read_vector (hn.le.trans h)
      (fun i => (LinearMap.proj i).comp Q) (fun v => g (z,v))
    exact ⟨fun z => (q z).choose, fun x => ((q _).choose_spec x).trans (hg x)⟩

theorem arbitrary_cache (Z : V →ₗ[K] D) (A : V →ₗ[K] Y) (t : ℕ) :
    (∃ plan : D → Tree K V Y t, ∀ x, run x (plan (Z x)) = A x) ↔
    gap (Rows Z) A ≤ t := by
  rw [← adaptive_exact]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨f,hf⟩ := factor (observe (Rows Z)) Z (observation_rows _).ge
    exact ⟨fun v => p (f v), fun x => by dsimp only; rw [hf,h]⟩
  · rintro ⟨p,h⟩
    obtain ⟨f,hf⟩ := factor Z (observe (Rows Z)) (observation_rows _).le
    exact ⟨fun v => p (f v), fun x => by dsimp only; rw [hf,h]⟩

section Global
variable [Fintype M] (A : M → V →ₗ[K] Y)

def worst (W : Space K V) : ℕ := Finset.univ.sup (fun s => gap W (A s))

def Wins (b t : ℕ) : Prop :=
  ∃ W : Space K V, finrank K W ≤ b ∧ ∀ s, feasible W (A s) t

theorem wins_iff (b t : ℕ) :
    Wins A b t ↔ ∃ W : Space K V, finrank K W ≤ b ∧ worst A W ≤ t := by
  simp only [Wins, worst, adaptive_exact, Finset.sup_le_iff, Finset.mem_univ, true_implies]

omit [Fintype M] in
theorem cache_model (b t : ℕ) : Wins A b t ↔
    ∃ (k : ℕ) (Z : V →ₗ[K] (Fin k → K)), k ≤ b ∧
      ∀ s, ∃ plan : (Fin k → K) → Tree K V Y t, ∀ x, run x (plan (Z x)) = A s x := by
  constructor
  · rintro ⟨W,h,ok⟩
    exact ⟨_,observe W,(observation_width W).le.trans h,ok⟩
  · rintro ⟨k,Z,h,ok⟩
    refine ⟨Rows Z,?_,fun s => (adaptive_exact _ _ _).mpr ((arbitrary_cache Z _ t).mp (ok s))⟩
    rw [rows_rank]
    exact (Submodule.finrank_le Z.range).trans ((finrank_fin_fun K).le.trans h)

theorem playable (b : ℕ) : ∃ t, Wins A b t :=
  ⟨worst A ⊥, (wins_iff A _ _).mpr ⟨⊥, by simp, le_rfl⟩⟩

def tStar (b : ℕ) := Nat.find (playable A b)

theorem minimax (b : ℕ) :
    IsLeast {t | Wins A b t} (tStar A b) ∧
    IsLeast {c | ∃ W : Space K V, finrank K W ≤ b ∧ worst A W = c} (tStar A b) := by
  have ht : Wins A b (tStar A b) := Nat.find_spec (playable A b)
  have hm : ∀ t, Wins A b t → tStar A b ≤ t := fun _ h => Nat.find_min' (playable A b) h
  have hw : ∀ W : Space K V, finrank K W ≤ b → tStar A b ≤ worst A W :=
    fun W h => hm _ ((wins_iff A _ _).mpr ⟨W,h,le_rfl⟩)
  obtain ⟨W,h,h'⟩ := (wins_iff A _ _).mp ht
  refine ⟨⟨ht,fun t h₁ => hm t h₁⟩, ⟨W,h,le_antisymm h' (hw W h)⟩, ?_⟩
  rintro _ ⟨U,hu,rfl⟩
  exact hw U hu

theorem no_cache :
    tStar A 0 = Finset.univ.sup (fun s => rk (A s)) := by
  obtain ⟨W,hW,hw⟩ := (minimax A 0).2.1
  have h : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
  rw [← hw, h]
  unfold worst
  congr 1
  funext s
  unfold gap
  rw [bot_sup_eq, finrank_bot, Nat.sub_zero, rows_rank]

theorem no_replay (b : ℕ) : tStar A b = 0 ↔ rk (stack A) ≤ b := by
  rw [← rows_rank, stacked_rows]
  constructor
  · intro eq
    obtain ⟨W,hW,hw⟩ := (minimax A b).2.1
    rw [eq, worst, Finset.sup_eq_zero] at hw
    refine (finrank_mono (show (⨆ s, Rows (A s)) ≤ W from ?_)).trans hW
    apply iSup_le
    intro s
    have h : W = W ⊔ Rows (A s) :=
      eq_of_le_of_finrank_le le_sup_left (Nat.sub_eq_zero_iff_le.mp (hw s (Finset.mem_univ _)))
    exact le_sup_right.trans h.ge
  · intro hb
    apply Nat.eq_zero_of_le_zero
    apply (minimax A b).1.2
    apply (wins_iff A b 0).mpr
    refine ⟨_,hb,Finset.sup_le_iff.mpr ?_⟩
    intro s _
    unfold gap
    rw [sup_eq_left.mpr (le_iSup (fun i => Rows (A i)) s), Nat.sub_self]

end Global

section Sums
variable (K : Type) [Field K] {n : ℕ}

def sums (S : Finset (Fin n)) : Dual K (Fin n → K) :=
  ∑ i ∈ S, (LinearMap.proj i : Dual K (Fin n → K))

theorem singleton_stack (n : ℕ) : rk (stack (sums K (n := n))) = n := by
  have h : Function.Injective (stack (sums K (n := n))) := by
    intro x y eq
    funext i
    simpa [stack, sums] using congrFun eq {i}
  have z := (stack (sums K (n := n))).finrank_range_add_finrank_ker
  rw [ker_eq_bot.mpr h, finrank_bot, Nat.add_zero, finrank_fin_fun] at z
  exact z

theorem live_rank (n : ℕ) [NeZero n] : rk (sums K (Finset.univ : Finset (Fin n))) = 1 := by
  have h : Function.Surjective (sums K (Finset.univ : Finset (Fin n))) := by
    intro y
    refine ⟨Pi.single (0 : Fin n) y, ?_⟩
    simp [sums, LinearMap.sum_apply, Pi.single_apply]
  unfold rk
  rw [range_eq_top.mpr h, finrank_top, finrank_self]

theorem summand_cut (n : ℕ) [NeZero n] :
    rk (sums K (Finset.univ : Finset (Fin n))) = 1 ∧
    rk (stack (sums K (n := n))) = n := ⟨live_rank K n, singleton_stack K n⟩

theorem survivor_cost (n b : ℕ) :
    tStar (sums K (n := n)) b = if n ≤ b then 0 else 1 := by
  have h := no_replay (sums K (n := n)) b
  rw [singleton_stack] at h
  split
  · exact h.mpr ‹_›
  · have hn : tStar (sums K (n := n)) b ≠ 0 := mt h.mp ‹_›
    have hu : tStar (sums K (n := n)) b ≤ 1 := by
      apply (minimax _ b).1.2
      apply (wins_iff _ _ _).mpr
      refine ⟨⊥,by simp,Finset.sup_le_iff.mpr ?_⟩
      intro s _
      unfold gap
      rw [bot_sup_eq, finrank_bot, Nat.sub_zero]
      exact scalar_rank (sums K s)
    omega

theorem two_table : (List.range 3).map (tStar (sums K (n := 2))) = [1,1,0] := by
  change [tStar (sums K (n := 2)) 0, tStar (sums K (n := 2)) 1,
    tStar (sums K (n := 2)) 2] = _
  simp [survivor_cost]

theorem three_table : (List.range 4).map (tStar (sums K (n := 3))) = [1,1,1,0] := by
  change [tStar (sums K (n := 3)) 0, tStar (sums K (n := 3)) 1,
    tStar (sums K (n := 3)) 2, tStar (sums K (n := 3)) 3] = _
  simp [survivor_cost]

end Sums
end StackedRank

#print axioms StackedRank.rows_dual
#print axioms StackedRank.stacked_rows
#print axioms StackedRank.table_exact
#print axioms StackedRank.rows_rank
#print axioms StackedRank.stacked_rank
#print axioms StackedRank.alphabet_lower
#print axioms StackedRank.masked_lower
#print axioms StackedRank.fixed_bits
#print axioms StackedRank.fixed_lanes
#print axioms StackedRank.stacked_iff
#print axioms StackedRank.bit_budget
#print axioms StackedRank.pivots_free
#print axioms StackedRank.earlier_span
#print axioms StackedRank.rref_rows
#print axioms StackedRank.pivot_count
#print axioms StackedRank.pivot_identity
#print axioms StackedRank.before_pivot
#print axioms StackedRank.decode
#print axioms StackedRank.decode_mask
#print axioms StackedRank.exact_alphabet
#print axioms StackedRank.pivot_section
#print axioms StackedRank.represents
#print axioms StackedRank.projection_cold
#print axioms StackedRank.hot_cold
#print axioms StackedRank.path_bytes
#print axioms StackedRank.restrict_masks
#print axioms StackedRank.observation_ker
#print axioms StackedRank.observation_width
#print axioms StackedRank.observation_rows
#print axioms StackedRank.extend_rows
#print axioms StackedRank.factor
#print axioms StackedRank.supplement
#print axioms StackedRank.conditional_price
#print axioms StackedRank.conditional_lower
#print axioms StackedRank.read_vector
#print axioms StackedRank.scalar_rank
#print axioms StackedRank.one_probe
#print axioms StackedRank.zero_path
#print axioms StackedRank.adaptive_pair
#print axioms StackedRank.adaptive_exact
#print axioms StackedRank.arbitrary_cache
#print axioms StackedRank.wins_iff
#print axioms StackedRank.cache_model
#print axioms StackedRank.playable
#print axioms StackedRank.minimax
#print axioms StackedRank.no_cache
#print axioms StackedRank.no_replay
#print axioms StackedRank.singleton_stack
#print axioms StackedRank.live_rank
#print axioms StackedRank.summand_cut
#print axioms StackedRank.survivor_cost
#print axioms StackedRank.two_table
#print axioms StackedRank.three_table
