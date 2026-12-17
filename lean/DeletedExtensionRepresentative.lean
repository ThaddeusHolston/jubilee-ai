import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

open Module Submodule
open scoped BigOperators
noncomputable section
namespace M09

/- Each element of A is a named prefix. An injection into Nat implements the
   entire frozen comparator, including the canonical tie break. Q contains
   just legal queries. No order is imposed on the queries. -/
variable {A Q K : Type} [Fintype A] [Field K]
open scoped Classical

def before (rank : A → ℕ) (ok : A → Bool) (a : A) : Finset A :=
  Finset.univ.filter fun b => rank b < rank a ∧ ok b = true

def wins (rank : A → ℕ) (ok : A → Bool) (M : ℕ) (a : A) : Prop :=
  ok a = true ∧ (before rank ok a).card < M

def essential (rank : A → ℕ) (ok : Q → A → Bool) (M : ℕ) : Finset A :=
  Finset.univ.filter fun a => ∃ q, wins rank (ok q) M a

def answer (l : List A) (ok : A → Bool) (M : ℕ) := (l.filter ok).take M

theorem answer_iff {l : List A} {rank : A → ℕ}
    (sorted : l.Pairwise fun a b => rank a < rank b) (full : ∀ a, a ∈ l)
    (ok : A → Bool) (M : ℕ) (a : A) : a ∈ answer l ok M ↔ wins rank ok M a := by
  by_cases h : ok a = true
  · have ha := List.mem_filter.mpr ⟨full a, h⟩
    have hs := sorted.filter ok
    obtain ⟨u, v, e⟩ := List.mem_iff_append.mp ha
    rw [e, List.pairwise_append, List.pairwise_cons] at hs
    have lt (b) (hb : b ∈ u) := hs.2.2 b hb a (by simp)
    have ex : before rank ok a = u.toFinset := by
      ext b
      simp only [before, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨hb, hv⟩
        have hm := List.mem_filter.mpr ⟨full b, hv⟩
        rw [e, List.mem_append, List.mem_cons] at hm
        rcases hm with hu | rfl | ht
        · exact hu
        · exact absurd hb (lt_irrefl _)
        · exact absurd hb (not_lt_of_ge (hs.2.1.1 b ht).le)
      · intro hu
        exact ⟨lt b hu, (List.mem_filter.mp (show b ∈ l.filter ok by
          rw [e]; exact List.mem_append_left _ hu)).2⟩
    have nd : u.Nodup := hs.1.imp fun h eq => (ne_of_lt h) (congrArg rank eq)
    have na : a ∉ u := fun ha' => (lt_irrefl _) (lt a ha')
    unfold answer wins
    rw [List.mem_take_iff_idxOf_lt ha, e, List.idxOf_append_of_notMem na, ex,
        List.toFinset_card_of_nodup nd]
    simp [h]
  · simp [wins, h]
    exact fun hm => h (List.mem_filter.mp (List.mem_of_mem_take hm)).2

omit [Fintype A] in
private theorem retain_take (l : List A) (keep : A → Bool) (M : ℕ)
    (h : ∀ x ∈ l.take M, keep x = true) : (l.filter keep).take M = l.take M := by
  induction l generalizing M with
  | nil => simp
  | cons x xs ih =>
    cases M with
    | zero => simp
    | succ k =>
      have hx := h x (by simp)
      simp only [List.filter_cons, hx, ↓reduceIte, List.take_succ_cons]
      exact congrArg (x :: ·) (ih k fun b hb => h b (by simp [hb]))

/-- Full lists and restricted lists produce the same ordered answers for
    every query exactly when the restricted family contains the envelope. -/
theorem deleted_extension_representative {l : List A} {rank : A → ℕ}
    (sorted : l.Pairwise fun a b => rank a < rank b) (full : ∀ a, a ∈ l)
    (ok : Q → A → Bool) (M : ℕ) (R : Finset A) :
    (∀ q, answer (l.filter fun a => decide (a ∈ R)) (ok q) M = answer l (ok q) M) ↔
      essential rank ok M ⊆ R := by
  constructor
  · intro eq a ha
    obtain ⟨_, q, w⟩ := Finset.mem_filter.mp ha
    have h := (answer_iff sorted full (ok q) M a).mpr w
    rw [← eq q] at h
    exact of_decide_eq_true (List.mem_filter.mp
      (List.mem_filter.mp (List.mem_of_mem_take h)).1).2
  · intro h q
    unfold answer
    rw [List.filter_filter, show (fun a => ok q a && decide (a ∈ R)) =
        (fun a => decide (a ∈ R) && ok q a) from funext fun _ => Bool.and_comm _ _,
        ← List.filter_filter]
    apply retain_take
    intro a ha
    exact decide_eq_true (h (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, q, (answer_iff sorted full (ok q) M a).mp ha⟩))

/- Scalar response columns are functions of a prefix. We work in their
   span. A nonzero diagonal and zeros at all earlier rows force rank. -/
def space {I : Type} (v : I → A → K) := span K (Set.range v)

theorem triangular_bound {I : Type} [Fintype I] (rank : A → ℕ)
    (inj : Function.Injective rank) (S : Finset A) (v : I → A → K)
    (sep : ∀ a ∈ S, ∃ f ∈ space v, f a ≠ 0 ∧ ∀ b, rank b < rank a → f b = 0) :
    S.card ≤ Fintype.card I := by
  choose f hf diag off using (fun a : S => sep a.val a.property)
  have li : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c eq a
    by_contra hn
    let T := Finset.univ.filter fun i => c i ≠ 0
    obtain ⟨i, hi, low⟩ := T.exists_min_image (fun x => rank x.val)
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
    have ev := congrFun eq i.val
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at ev
    · exact (mul_ne_zero (Finset.mem_filter.mp hi).2 (diag i)) ev
    · intro j hj hji
      by_cases z : c j = 0
      · simp [z]
      have lt := lt_of_le_of_ne (low j (Finset.mem_filter.mpr ⟨hj,z⟩))
        (fun h => hji (Subtype.ext (inj h.symm)))
      simp [off j i.val lt]
  have sub : span K (Set.range f) ≤ span K (Set.range v) :=
    span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hf i)
  have bound := (Submodule.finrank_mono sub).trans (finrank_range_le_card (R := K) v)
  rwa [finrank_span_eq_card li, Fintype.card_coe] at bound

/- p = n+1, M = m+1. Coordinate 0 is one. Coordinate 1 tags the team.
   Every shift can reuse all monomials with a padding factor. -/
abbrev Index (n d m : ℕ) :=
  Sym (Fin (n+2)) d ⊕ (Fin m × Sym (Fin (n+1)) d)

variable {n d m b : ℕ}

theorem index_card (n d m : ℕ) :
    Fintype.card (Index n d m) =
      (n+1+d).choose d + m * (n+d).choose d := by
  rw [Fintype.card_sum, Fintype.card_prod, Sym.card_sym_eq_choose,
      Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  rw [show n+2+d-1 = n+1+d by omega, show n+1+d-1 = n+d by omega]

def mon {I : Type} (z : I → A → K) (s : Sym I d) : A → K :=
  ((s : Multiset I).map z).prod

def shifted (z : Fin (n+2) → A → K) : Index n d m → A → K
  | .inl s => mon z s
  | .inr (j, t) => z 1 ^ (j.val+1) * mon z (Sym.e2.symm t).val

omit [Fintype A] in
theorem reuse (z : Fin (n+2) → A → K) (one : z 0 = 1)
    (k : ℕ) (hk : k ≤ m) (s : Sym (Fin (n+2)) d) :
    ∃ i : Index n d m, shifted z i = z 1 ^ k * mon z s := by
  induction k generalizing s with
  | zero => exact ⟨.inl s, by simp [shifted]⟩
  | succ k ih =>
    by_cases h : (0 : Fin (n+2)) ∈ s
    · cases d with
      | zero =>
        have he : s.val = 0 := Multiset.card_eq_zero.mp s.property
        change (0 : Fin (n+2)) ∈ s.val at h
        rw [he] at h
        exact False.elim ((Multiset.notMem_zero _) h)
      | succ d =>
        obtain ⟨i, e⟩ := ih (by omega) (Sym.cons 1 (s.erase 0 h))
        refine ⟨i, e.trans ?_⟩
        have old : mon z s = mon z (s.erase 0 h) := by
          conv => lhs; rw [← Sym.cons_erase h]
          simp only [mon, Sym.coe_cons, Multiset.map_cons, Multiset.prod_cons, one, one_mul]
        rw [old, pow_succ, mul_assoc]
        simp [mon, Sym.coe_cons]
    · refine ⟨.inr (⟨k,hk⟩, Sym.e2 ⟨s,h⟩), ?_⟩
      simp [shifted]

section Algebra
omit [Fintype A]
private theorem mult_span {I : Type} {v : I → A → K} {g f : A → K}
    {W : Submodule K (A → K)} (h : f ∈ space v) (base : ∀ i, v i * g ∈ W) :
    f * g ∈ W := by
  induction h using span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact base i
  | zero => simp
  | add x y _ _ ih jh => rw [add_mul]; exact W.add_mem ih jh
  | smul a x _ ih => rw [smul_mul_assoc]; exact W.smul_mem a ih

private theorem homogeneous {T : Type} (z : Fin (n+2) → A → K) (one : z 0 = 1)
    (C : T → A → K) (aff : ∀ t, C t ∈ space z)
    (D : Finset T) (hd : D.card ≤ d) :
    (∏ t ∈ D, C t) ∈ space (mon (d := d) z) := by
  induction d generalizing D with
  | zero =>
    have e : D = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [e, Finset.prod_empty]
    exact subset_span ⟨Sym.nil, by simp [mon, Sym.nil]⟩
  | succ d ih =>
    have step (x y : A → K) (hx : x ∈ space z) (hy : y ∈ space (mon (d := d) z)) :
        x * y ∈ space (mon (d := d+1) z) := by
      apply mult_span hx
      intro i
      rw [mul_comm]
      apply mult_span hy
      intro s
      exact subset_span ⟨Sym.cons i s, by simp [mon, Sym.coe_cons, mul_comm]⟩
    induction D using Finset.induction_on with
    | empty =>
      have hz : (1 : A → K) ∈ space z := subset_span ⟨0, one⟩
      simpa using step 1 _ hz (ih ∅ (by simp))
    | @insert t D ht _ =>
      rw [Finset.card_insert_of_notMem ht] at hd
      rw [Finset.prod_insert ht]
      exact step _ _ (aff t) (ih D (by omega))

def kill (tag : A → K) (E : Finset A) : A → K :=
  ∏ x ∈ E, (tag - (fun _ => tag x))

theorem kill_span (z : Fin (n+2) → A → K) (one : z 0 = 1)
    (s : Sym (Fin (n+2)) d) (E : Finset A) (k : ℕ) (h : k + E.card ≤ m) :
    z 1 ^ k * mon z s * kill (z 1) E ∈ space (shifted (d := d) (m := m) z) := by
  induction E using Finset.induction_on generalizing k with
  | empty =>
    simp only [kill, Finset.prod_empty, mul_one]
    exact subset_span (reuse z one k (by simpa using h) s)
  | @insert x E hx ih =>
    rw [Finset.card_insert_of_notMem hx] at h
    have eq : z 1 ^ k * mon z s * kill (z 1) (insert x E) =
        z 1 ^ (k+1) * mon z s * kill (z 1) E -
        z 1 x • (z 1 ^ k * mon z s * kill (z 1) E) := by
      unfold kill
      rw [Finset.prod_insert hx]
      ext a
      simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [eq]
    exact Submodule.sub_mem _ (ih (k+1) (by omega))
      (Submodule.smul_mem _ _ (ih k (by omega)))

def grid (B : Fin b → A → K) (z : Fin (n+2) → A → K)
    (i : Fin b × Index n d m) : A → K := B i.1 * shifted z i.2

theorem product_span {T : Type} (B : Fin b → A → K) (z : Fin (n+2) → A → K)
    (one : z 0 = 1) (C : T → A → K) (aff : ∀ t, C t ∈ space z)
    (D : Finset T) (hd : D.card ≤ d) (E : Finset A) (he : E.card ≤ m)
    (f : A → K) (hf : f ∈ space B) :
    f * ((∏ t ∈ D, C t) * kill (z 1) E) ∈ space (grid (d := d) (m := m) B z) := by
  have hz : (∏ t ∈ D, C t) * kill (z 1) E ∈ space (shifted (d := d) (m := m) z) := by
    apply mult_span (homogeneous z one C aff D hd)
    intro s
    simpa using kill_span z one s E 0 (by simpa using he)
  apply mult_span hf
  intro i
  rw [mul_comm]
  apply mult_span hz
  intro j
  exact subset_span ⟨(i,j), mul_comm _ _⟩
end Algebra

theorem separate {T : Type} (rank : A → ℕ)
    (ok : Q → A → Bool) (B : Fin b → A → K) (z : Fin (n+2) → A → K)
    (one : z 0 = 1) (tag : Function.Injective (z 1))
    (C : T → A → K) (aff : ∀ t, C t ∈ space z)
    (model : ∀ q a, ok q a = true → ∃ D : Finset T, D.card ≤ d ∧
      ∃ f ∈ space B, f a ≠ 0 ∧ (∀ t ∈ D, C t a ≠ 0) ∧
        ∀ x, f x ≠ 0 → (∀ t ∈ D, C t x ≠ 0) → ok q x = true) :
    ∀ a ∈ essential rank ok (m+1), ∃ f ∈ space (grid (d := d) (m := m) B z),
        f a ≠ 0 ∧ ∀ x, rank x < rank a → f x = 0 := by
  intro a ha
  obtain ⟨_, q, live, low⟩ := Finset.mem_filter.mp ha
  obtain ⟨D, hd, f, hf, fa, ca, sound⟩ := model q a live
  let E := before rank (ok q) a
  refine ⟨_, product_span B z one C aff D hd E (Nat.le_of_lt_succ low) f hf, ?_, ?_⟩
  · simp only [Pi.mul_apply, Finset.prod_apply, kill, Pi.sub_apply]
    refine mul_ne_zero fa (mul_ne_zero (Finset.prod_ne_zero_iff.mpr ca)
      (Finset.prod_ne_zero_iff.mpr ?_))
    intro i hi
    exact sub_ne_zero.mpr (fun h => (ne_of_lt (Finset.mem_filter.mp hi).2.1)
      (congrArg rank (tag h).symm))
  · intro x hx
    simp only [Pi.mul_apply, Finset.prod_apply, kill, Pi.sub_apply]
    by_contra h
    have hh := mul_ne_zero_iff.mp h
    have gg := mul_ne_zero_iff.mp hh.2
    have mem : x ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hx, sound x hh.1 (Finset.prod_ne_zero_iff.mp gg.1)⟩
    exact Finset.prod_ne_zero_iff.mp gg.2 x mem (sub_self _)

/-- A feature channel of dimension b, d affine exclusions, and at most
    m earlier live names. The upper bound counts actual essential names. -/
theorem envelope_bound {T : Type} (rank : A → ℕ) (inj : Function.Injective rank)
    (ok : Q → A → Bool) (B : Fin b → A → K) (z : Fin (n+2) → A → K)
    (one : z 0 = 1) (tag : Function.Injective (z 1))
    (C : T → A → K) (aff : ∀ t, C t ∈ space z)
    (model : ∀ q a, ok q a = true → ∃ D : Finset T, D.card ≤ d ∧
      ∃ f ∈ space B, f a ≠ 0 ∧ (∀ t ∈ D, C t a ≠ 0) ∧
        ∀ x, f x ≠ 0 → (∀ t ∈ D, C t x ≠ 0) → ok q x = true) :
    (essential rank ok (m+1)).card ≤ b * ((n+1+d).choose d + m * (n+d).choose d) := by
  suffices h : (essential rank ok (m+1)).card ≤ Fintype.card (Fin b × Index n d m) by
    rwa [Fintype.card_prod, Fintype.card_fin, index_card] at h
  apply triangular_bound rank inj _ (grid B z)
  exact separate rank ok B z one tag C aff model

/-- A replayable certificate: each omitted original row is an explicit
    linear combination of earlier retained originals, on every coordinate.
    For the compressed polynomial grid the separation premise is 'separate'. -/
theorem certified_index {I : Type} {l : List A} {rank : A → ℕ}
    (sorted : l.Pairwise fun a b => rank a < rank b) (full : ∀ a, a ∈ l)
    (ok : Q → A → Bool) (M : ℕ) (R : Finset A) (v : I → A → K)
    (sep : ∀ a ∈ essential rank ok M, ∃ f ∈ space v,
      f a ≠ 0 ∧ ∀ x, rank x < rank a → f x = 0)
    (cert : ∀ a ∉ R, ∃ c : A → K, ∀ i,
      v i a = ∑ x ∈ R.filter (fun x => rank x < rank a), c x * v i x) :
    ∀ q, answer (l.filter fun a => decide (a ∈ R)) (ok q) M = answer l (ok q) M := by
  apply (deleted_extension_representative sorted full ok M R).mpr
  intro a ha
  by_contra hn
  obtain ⟨c,hc⟩ := cert a hn
  obtain ⟨f,hf,nz,off⟩ := sep a ha
  let U := R.filter (fun x => rank x < rank a)
  have transfer (g : A → K) (hg : g ∈ space v) :
      g a = ∑ x ∈ U, c x * g x := by
    induction hg using span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hc i
    | zero => simp
    | add x y _ _ ih jh =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih, jh]
    | smul k x _ ih =>
      simp only [Pi.smul_apply, smul_eq_mul, ih, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  apply nz
  rw [transfer f hf]
  exact Finset.sum_eq_zero fun x hx => by rw [off x (Finset.mem_filter.mp hx).2, mul_zero]

section Realization
open Polynomial
variable {T : Type}

def rootsOf (supp : A → Finset T) (code : T → K) (a : A) :=
  ∏ t ∈ supp a, (X - C (code t))

def coordinates (n : ℕ) (supp : A → Finset T) (code : T → K)
    (i : Fin (n+2)) (a : A) : K :=
  if i.val = 0 then 1 else (rootsOf supp code a).coeff (i.val - 1)

def exclude (supp : A → Finset T) (code : T → K) (t : T) (a : A) : K :=
  (rootsOf supp code a).eval (code t)

omit [Fintype A] in
theorem exclusion_correct (supp : A → Finset T) (code : T → K)
    (hi : Function.Injective code) (t : T) (a : A) :
    exclude supp code t a ≠ 0 ↔ t ∉ supp a := by
  simp only [exclude, rootsOf, eval_prod, eval_sub, eval_X, eval_C,
    Finset.prod_ne_zero_iff, sub_ne_zero, ne_eq, hi.eq_iff]
  exact ⟨fun h ht => h t ht rfl, fun h j hj e => h (e ▸ hj)⟩

omit [Fintype A] in
theorem exclusion_affine (supp : A → Finset T) (code : T → K)
    (size : ∀ a, (supp a).card = n+1) (t : T) :
    exclude supp code t ∈ space (coordinates n supp code) := by
  let z := coordinates n supp code
  have e : exclude supp code t =
      (∑ i : Fin (n+1), code t ^ i.val • z i.succ) + code t ^ (n+1) • z 0 := by
    funext a
    have deg : (rootsOf supp code a).natDegree = n+1 :=
      (natDegree_finsetProd_X_sub_C_eq_card _ _).trans (size a)
    have top : (rootsOf supp code a).coeff (n+1) = 1 := by
      rw [← deg, coeff_natDegree]
      exact monic_prod_X_sub_C code (supp a)
    unfold exclude
    rw [eval_eq_sum_range, deg, Finset.sum_range_succ, top, ← Fin.sum_univ_eq_sum_range]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    simp [z, coordinates, mul_comm]
  rw [e]
  apply Submodule.add_mem
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i.succ,rfl⟩)
  · exact Submodule.smul_mem _ _ (subset_span ⟨0,rfl⟩)

variable {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]

def channel (v : A → V) (i : Fin (finrank K V)) (a : A) : K :=
  (Module.finBasis K V).repr (v a) i

omit [Fintype A] in
theorem channel_linear (v : A → V) (f : V →ₗ[K] K) :
    (fun a => f (v a)) ∈ space (channel (K := K) v) := by
  let B := Module.finBasis K V
  have e : (fun a => f (v a)) = ∑ i, f (B i) • channel (K := K) v i := by
    funext a
    have hh := congrArg f (B.sum_repr (v a))
    rw [map_sum] at hh
    simp only [map_smul, smul_eq_mul] at hh
    rw [← hh, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩)

/-- Probes may be the scalar output coordinates of wedge by an arbitrary
    extension. The support labels must separate the constant coefficients.
    The field may be enlarged before supplying these data. -/
theorem exterior_bound {J : Type} (rank : A → ℕ) (inj : Function.Injective rank)
    (ok : Q → A → Bool) (supp : A → Finset T) (code : T → K)
    (hi : Function.Injective code) (size : ∀ a, (supp a).card = n+1)
    (unique : Function.Injective fun a => (rootsOf supp code a).coeff 0)
    (blade : A → ⋀[K]^(n+1) V)
    (probe : Q → J → (⋀[K]^(n+1) V) →ₗ[K] K)
    (dead : Q → Finset T) (budget : ∀ q, (dead q).card ≤ d)
    (spec : ∀ q a, ok q a = true ↔
      (∃ j, probe q j (blade a) ≠ 0) ∧ ∀ t ∈ dead q, t ∉ supp a) :
    (essential rank ok (m+1)).card ≤ (finrank K V).choose (n+1) *
      ((n+1+d).choose d + m * (n+d).choose d) := by
  rw [← exteriorPower.finrank_eq K V (n+1)]
  refine envelope_bound rank inj ok (channel (K := K) blade) (coordinates n supp code)
    rfl ?_ (exclude supp code) (exclusion_affine supp code size) ?_
  · intro x y h
    apply unique
    simpa [coordinates] using h
  · intro q a ha
    obtain ⟨⟨j,hj⟩, alive⟩ := (spec q a).mp ha
    refine ⟨dead q, budget q, _, channel_linear blade (probe q j), hj,
      fun t ht => (exclusion_correct supp code hi t a).mpr (alive t ht), ?_⟩
    exact fun x hx cx => (spec q x).mpr ⟨⟨j,hx⟩,
      fun t ht => (exclusion_correct supp code hi t x).mp (cx t ht)⟩
end Realization

/- Lower construction. Group = coordinate (n+1)-plane, pool = n+d
   shared IDs per group. A pure team uses n+1 pool IDs. An extra team
   uses n pool IDs and one private-to-group ID indexed by Fin (m+1).
   The complementary coordinate extension tests group equality. -/
namespace Lower
variable {r : ℕ}
abbrev Pool (n d : ℕ) := Fin (n+d)
abbrev Group (r n : ℕ) := ↥(Set.powersetCard (Fin r) (n+1))
abbrev Pure (n d : ℕ) := ↥(Set.powersetCard (Pool n d) (n+1))
abbrev Part (n d : ℕ) := ↥(Set.powersetCard (Pool n d) n)
abbrev Team (r n d m : ℕ) := Group r n × (Pure n d ⊕ (Part n d × Fin (m+1)))

def shared (x : Team r n d m) : Finset (Pool n d) :=
  match x.2 with
  | .inl s => s.val
  | .inr (s,_) => s.val

def deleted (x : Team r n d m) := (shared x)ᶜ

theorem legal_deletion (x : Team r n d m) : (deleted x).card ≤ d := by
  rw [deleted, Finset.card_compl, Fintype.card_fin]
  rcases x with ⟨_,s | ⟨s,_⟩⟩
  · change n + d - s.val.card ≤ d
    have h : s.val.card = n+1 := s.property
    omega
  · change n + d - s.val.card ≤ d
    have h : s.val.card = n := s.property
    omega

def test (x y : Team r n d m) : Bool :=
  decide (y.1 = x.1 ∧ shared y ⊆ shared x)

theorem realized (x y : Team r n d m) :
    test x y = true ↔ y.1 = x.1 ∧ Disjoint (shared y) (deleted x) := by
  simp [test, deleted, Finset.disjoint_left, Finset.subset_iff]

/-- The group test is the complementary minor, evaluated on normalized
    coordinate blades. Scaling a blade by a nonzero determinant is immaterial. -/
theorem coordinate_test (F : Type) [Field F] (x y : Team r n d m) :
    let B := (Pi.basisFun F (Fin r)).exteriorPower (n+1)
    test x y = true ↔ B.repr (B y.1) x.1 ≠ 0 ∧ Disjoint (shared y) (deleted x) := by
  dsimp only
  rw [realized, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : y.1 = x.1 <;> simp [h]

def pos (x : Team r n d m) := (Fintype.equivFin (Team r n d m) x).val

def order (x : Team r n d m) :=
  match x.2 with
  | .inl _ => pos x
  | .inr _ => Fintype.card (Team r n d m) + pos x

theorem order_injective : Function.Injective (order (r := r) (n := n) (d := d) (m := m)) := by
  have lt (x : Team r n d m) : pos x < Fintype.card (Team r n d m) :=
    (Fintype.equivFin _ x).isLt
  intro x y h
  apply (Fintype.equivFin _).injective
  apply Fin.ext
  change pos x = pos y
  have lx := lt x
  have ly := lt y
  unfold order at h
  split at h <;> split at h
  · exact h
  · exact False.elim ((Nat.not_le_of_lt lx) (h.symm ▸ Nat.le_add_right _ (pos y)))
  · exact False.elim ((Nat.not_le_of_lt ly) (h ▸ Nat.le_add_right _ (pos x)))
  · exact Nat.add_left_cancel h

theorem forced (x : Team r n d m) : wins order (test x) (m+1) x := by
  refine ⟨by simp [test], ?_⟩
  rcases x with ⟨g, s | ⟨s,j⟩⟩
  · let a : Team r n d m := (g,.inl s)
    have e : before order (test a) a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨h, t | ⟨t,k⟩⟩ hy
      · obtain ⟨lt, live⟩ := (Finset.mem_filter.mp hy).2
        obtain ⟨hg, sub⟩ := of_decide_eq_true live
        change h = g at hg
        change t.val ⊆ s.val at sub
        have he : t = s := Subtype.ext (Finset.eq_of_subset_of_card_le sub
          (le_of_eq (Eq.trans (show s.val.card = n+1 from s.property)
            (show t.val.card = n+1 from t.property).symm)))
        subst h; subst t
        exact (lt_irrefl _) lt
      · have lt := (Finset.mem_filter.mp hy).2.1
        have lim : pos a < Fintype.card (Team r n d m) := (Fintype.equivFin _ a).isLt
        change Fintype.card (Team r n d m) + pos (h,.inr (t,k)) < pos a at lt
        omega
    change (before order (test a) a).card < m+1
    rw [e, Finset.card_empty]
    omega
  · let a : Team r n d m := (g,.inr (s,j))
    let siblings := Finset.univ.image (fun k : Fin (m+1) =>
      ((g,.inr (s,k)) : Team r n d m))
    have sub : before order (test a) a ⊆ siblings := by
      rintro ⟨h,t⟩ hy
      obtain ⟨hg,inc⟩ := of_decide_eq_true (Finset.mem_filter.mp hy).2.2
      change h = g at hg
      subst h
      rcases t with t | ⟨t,k⟩
      · change t.val ⊆ s.val at inc
        have hc := Finset.card_le_card inc
        have ht : t.val.card = n+1 := t.property
        have hs : s.val.card = n := s.property
        omega
      · change t.val ⊆ s.val at inc
        have he : t = s := Subtype.ext (Finset.eq_of_subset_of_card_le inc
          (le_of_eq (Eq.trans (show s.val.card = n from s.property)
            (show t.val.card = n from t.property).symm)))
        subst t
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have strict : before order (test a) a ⊂ siblings := by
      refine (Finset.ssubset_iff_of_subset sub).mpr ⟨a, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      · exact fun h => (lt_irrefl _) (Finset.mem_filter.mp h).2.1
    have cap : siblings.card ≤ m+1 :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    exact lt_of_lt_of_le (Finset.card_lt_card strict) cap

theorem team_count (r n d m : ℕ) :
    Fintype.card (Team r n d m) = r.choose (n+1) *
      ((n+1+d).choose d + m * (n+d).choose d) := by
  have cnt (u v : ℕ) : Fintype.card ↥(Set.powersetCard (Fin u) v) = u.choose v := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  unfold Group Pure Part Pool
  rw [cnt, cnt, cnt, ← Nat.choose_symm_add, ← Nat.choose_symm_add,
    show n+1+d = (n+d)+1 by omega, Nat.choose_succ_succ]
  ring

/-- Already the diagonal queries force the full bound. -/
theorem matching_lower (r n d m : ℕ) :
    (essential order (test (r := r) (n := n) (d := d) (m := m)) (m+1)).card =
      r.choose (n+1) * ((n+1+d).choose d + m * (n+d).choose d) := by
  have e : essential order (test (r := r) (n := n) (d := d) (m := m)) (m+1) =
      Finset.univ := Finset.eq_univ_of_forall
        fun x => by
          simp only [essential, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x, forced x⟩
  rw [e, Finset.card_univ, team_count]
end Lower
end M09
#print axioms M09.deleted_extension_representative
#print axioms M09.certified_index
#print axioms M09.exterior_bound
#print axioms M09.Lower.coordinate_test
#print axioms M09.Lower.matching_lower
