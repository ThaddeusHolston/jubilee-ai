import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
V5-M09. A deterministic join for localized real frames.
A frame lists the images of unit directions. The parameter set need not be finite,
and the two ranks need not agree. No maximizer is assumed for either supremum.
-/
namespace Jubilee.V5.M09

open Finset
noncomputable section

section Geometry
variable {A : ℕ} {X Y E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Energy (U : X → Fin A → E) : Prop :=
  ∀ x, ∑ a, ‖U x a‖ ^ 2 ≤ (1 : ℝ)

def peak (U : X → Fin A → E) (a : Fin A) : ℝ :=
  sSup (Set.range fun x => ‖U x a‖)

def atoms (η : ℝ) (U : X → Fin A → E) : Finset (Fin A) :=
  univ.filter fun a => η ≤ peak U a

def mu (U : X → Fin A → E) (V : Y → Fin A → E) : ℝ :=
  sSup (Set.range fun p : X × Y => |∑ a, inner ℝ (U p.1 a) (V p.2 a)|)

omit [InnerProductSpace ℝ E] in
theorem block_le_peak {U : X → Fin A → E} (hU : Energy U) (x : X) (a : Fin A) :
    ‖U x a‖ ≤ peak U a := by
  refine le_csSup ?_ (Set.mem_range_self (f := fun y => ‖U y a‖) x)
  refine ⟨1, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h : ‖U y a‖ ^ 2 ≤ (1 : ℝ) :=
    (single_le_sum (f := fun b => ‖U y b‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ a)).trans (hU y)
  nlinarith

/-- The squared product at a separated block can be charged to the two energies. -/
theorem block_charge (u v : E) {η : ℝ} (hs : ‖u‖ ≤ η ∨ ‖v‖ ≤ η) :
    (inner ℝ u v) ^ 2 ≤ η ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  rw [sq_abs, mul_pow] at h
  refine h.trans ?_
  rcases hs with h₁ | h₂
  · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _) (sq_nonneg _)
  · rw [mul_comm (‖u‖ ^ 2)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
      (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (sq_nonneg _)

variable [Nonempty X] [Nonempty Y] {U : X → Fin A → E} {V : Y → Fin A → E}
  {η τ : ℝ}

/-- Uniform bound before taking the supremum, including the nonattained case. -/
theorem disjoint_energy_bound (hU : Energy U) (hV : Energy V)
    (hd : Disjoint (atoms η U) (atoms η V)) :
    mu U V ≤ Real.sqrt ((A : ℝ) * η ^ 2 * 2) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨x,y⟩, rfl⟩
  let c := fun a => inner ℝ (U x a) (V y a)
  have hs : ∀ a, c a ^ 2 ≤ η ^ 2 * (‖U x a‖ ^ 2 + ‖V y a‖ ^ 2) := by
    intro a
    apply block_charge
    by_cases hu : η ≤ peak U a
    · have hv : ¬ η ≤ peak V a := fun hv =>
        disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ a, hu⟩)
          (mem_filter.mpr ⟨mem_univ a, hv⟩)
      exact Or.inr ((block_le_peak hV y a).trans (le_of_not_ge hv))
    · exact Or.inl ((block_le_peak hU x a).trans (le_of_not_ge hu))
  have hsum : ∑ a, c a ^ 2 ≤ η ^ 2 * 2 := by
    refine (sum_le_sum (s := univ) fun a _ => hs a).trans ?_
    rw [← mul_sum, sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (by linarith [hU x, hV y]) (sq_nonneg _)
  change |∑ a, c a| ≤ _
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, mul_assoc]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin A => (1 : ℝ)) c
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

theorem disjoint_strict (hA : 0 < A) (hη : 0 < η) (hU : Energy U) (hV : Energy V)
    (hd : Disjoint (atoms η U) (atoms η V)) :
    mu U V < 2 * η * Real.sqrt A := by
  refine (disjoint_energy_bound hU hV hd).trans_lt ?_
  apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hp : 0 < (A : ℝ) * η ^ 2 := by positivity
  nlinarith

theorem strong_meets (hA : 0 < A) (hη : 0 < η) (hU : Energy U) (hV : Energy V)
    (hτ : 2 * η * Real.sqrt A ≤ τ) (hs : τ ≤ mu U V) :
    ∃ a, a ∈ atoms η U ∧ a ∈ atoms η V := by
  by_contra h
  have hd : Disjoint (atoms η U) (atoms η V) :=
    disjoint_left.mpr fun _ ha hb => h ⟨_, ha, hb⟩
  exact (disjoint_strict hA hη hU hV hd).not_ge (hτ.trans hs)

end Geometry
end

/-! Count unordered raw hits and distinct verifications separately. -/
abbrev Pair := ℕ × ℕ

def upper (P : Finset ℕ) : Finset Pair :=
  P.offDiag.filter fun e => e.1 < e.2

theorem upper_count (P : Finset ℕ) :
    2 * (upper P).card = P.card * (P.card - 1) := by
  let lo := P.offDiag.filter fun e => ¬ e.1 < e.2
  have flip : (upper P).card = lo.card := by
    refine card_bij (fun e _ => e.swap) ?_ ?_ ?_
    · rintro ⟨i,j⟩ h
      simp only [upper, lo, mem_filter, mem_offDiag, Prod.swap_prod_mk] at *
      exact ⟨⟨h.1.2.1, h.1.1, Ne.symm h.1.2.2⟩, not_lt.mpr h.2.le⟩
    · exact fun _ _ _ _ h => Prod.swap_injective h
    · rintro ⟨i,j⟩ h
      simp only [lo, mem_filter, mem_offDiag] at h
      exact ⟨(j,i), mem_filter.mpr ⟨mem_offDiag.mpr ⟨h.1.2.1, h.1.1, Ne.symm h.1.2.2⟩,
        lt_of_le_of_ne (not_lt.mp h.2) (Ne.symm h.1.2.2)⟩, rfl⟩
  have split : (upper P).card + lo.card = P.offDiag.card :=
    card_filter_add_card_filter_not (fun e : Pair => e.1 < e.2)
  rw [← flip, offDiag_card] at split
  rw [two_mul, split, Nat.mul_sub, Nat.mul_one]

section Work
variable {A : ℕ} (L : Finset ℕ) (S : ℕ → Finset (Fin A))

def posting (a : Fin A) := L.filter fun i => a ∈ S i

def candidates : Finset Pair := univ.biUnion fun a => upper (posting L S a)

def visits : ℕ := ∑ a, (upper (posting L S a)).card

theorem incidence :
    ∑ a, (posting L S a).card = ∑ i ∈ L, (S i).card := by
  simp only [posting, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  simp

theorem candidate_spec (i j : ℕ) :
    (i,j) ∈ candidates L S ↔
    i ∈ L ∧ j ∈ L ∧ i < j ∧ ∃ a, a ∈ S i ∧ a ∈ S j := by
  simp only [candidates, mem_biUnion, mem_univ, true_and, upper, mem_filter, mem_offDiag,
    posting]
  constructor
  · rintro ⟨a, ⟨⟨hi,ha⟩,⟨hj,hb⟩,_⟩,hlt⟩
    exact ⟨hi,hj,hlt,a,ha,hb⟩
  · rintro ⟨hi,hj,hlt,a,ha,hb⟩
    exact ⟨a,⟨⟨hi,ha⟩,⟨hj,hb⟩,hlt.ne⟩,hlt⟩

theorem posting_budget (s B : ℕ) (hs : ∀ i ∈ L, (S i).card ≤ s)
    (hb : ∀ a, (posting L S a).card ≤ B) :
    (candidates L S).card ≤ visits L S ∧
    2 * visits L S ≤ L.card * s * (B - 1) := by
  refine ⟨card_biUnion_le, ?_⟩
  have hsum : ∑ i ∈ L, (S i).card ≤ L.card * s := by
    simpa only [smul_eq_mul] using sum_le_card_nsmul L (fun i => (S i).card) s hs
  unfold visits
  rw [mul_sum]
  calc
    _ ≤ ∑ a, (posting L S a).card * (B - 1) := by
      refine sum_le_sum fun a _ => ?_
      rw [upper_count]
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hb a) 1)
    _ ≤ _ := by rw [← sum_mul, incidence]; exact Nat.mul_le_mul_right _ hsum

theorem logarithmic_budget (s c : ℕ) (hs : ∀ i ∈ L, (S i).card ≤ s)
    (hb : ∀ a, (posting L S a).card ≤ c * L.card.log2 + 1) :
    2 * (candidates L S).card ≤ L.card * s * (c * L.card.log2) := by
  obtain ⟨h₁,h₂⟩ := posting_budget L S _ _ hs hb
  exact (Nat.mul_le_mul_left 2 h₁).trans (by simpa using h₂)

/-- One ubiquitous atom already forces all unordered verifications. -/
theorem hub_saturation (a : Fin A) (ha : ∀ i ∈ L, a ∈ S i) :
    candidates L S = upper L ∧ 2 * (candidates L S).card = L.card * (L.card - 1) := by
  have h : candidates L S = upper L := by
    ext ⟨i,j⟩
    rw [candidate_spec]
    simp only [upper, mem_filter, mem_offDiag]
    constructor
    · rintro ⟨hi,hj,hij,_⟩
      exact ⟨⟨hi,hj,hij.ne⟩,hij⟩
    · rintro ⟨⟨hi,hj,_⟩,hij⟩
      exact ⟨hi,hj,hij,a,ha i hi,ha j hj⟩
  exact ⟨h, by rw [h, upper_count]⟩

end Work

/-! IDs are immutable signature versions. Byte zero is absence.
The dense specification has no access to atoms or to the join. -/
structure Cache (A : ℕ) where
  live : Finset ℕ
  lists : Fin A → Finset ℕ
  byte : ℕ → ℕ → UInt8

abbrev Edit := ℕ × Bool

def updateLive (L : Finset ℕ) (e : Edit) : Finset ℕ :=
  if e.2 then insert e.1 L else L.erase e.1

section History
variable {A : ℕ} (S : ℕ → Finset (Fin A)) (F : ℕ → ℕ → UInt8)

def Covered : Prop :=
  ∀ i j, i < j → F i j ≠ 0 → ∃ a, a ∈ S i ∧ a ∈ S j

def cold (L : Finset ℕ) : Cache A where
  live := L
  lists := posting L S
  byte i j := if i ∈ L ∧ j ∈ L ∧ i < j then F i j else 0

def touch (G : Cache A) (e : Edit) : Cache A where
  live := updateLive G.live e
  lists a := if a ∈ S e.1 then updateLive (G.lists a) e else G.lists a
  byte i j :=
    if i = e.1 ∨ j = e.1 then
      if e.2 = true ∧ i < j ∧ (if i = e.1 then j else i) ∈ (S e.1).biUnion G.lists
      then F i j else 0
    else G.byte i j

theorem join_byte (hc : Covered S F) (L : Finset ℕ) (i j : ℕ) :
    (if (i,j) ∈ candidates L S then F i j else 0) = (cold S F L).byte i j := by
  simp only [candidate_spec, cold]
  split_ifs <;> grind [Covered]

theorem touch_exact (hc : Covered S F) (L : Finset ℕ) (e : Edit) :
    touch S F (cold S F L) e = cold S F (updateLive L e) := by
  rcases e with ⟨k,b⟩
  have hl : (fun a => if a ∈ S k then updateLive (posting L S a) (k,b)
        else posting L S a) = posting (updateLive L (k,b)) S := by
    funext a
    ext i
    cases b <;> simp [updateLive, posting] <;> split_ifs <;> simp <;> grind
  have he : (touch S F (cold S F L) (k,b)).byte =
      (cold S F (updateLive L (k,b))).byte := by
    funext i j
    have nb : ∀ v, v ∈ (S k).biUnion (posting L S) ↔
        v ∈ L ∧ ∃ a, a ∈ S k ∧ a ∈ S v := by
      intro v
      simp only [mem_biUnion, posting, mem_filter]
      grind
    have hh := hc i j
    simp only [touch, cold, nb]
    cases b <;> simp [updateLive] <;> split_ifs <;> grind
  change Cache.mk _ _ (touch S F (cold S F L) (k,b)).byte = _
  rw [he]
  exact congrArg (fun p => Cache.mk (updateLive L (k,b)) p
    (cold S F (updateLive L (k,b))).byte) hl

/-- Every prefix is allowed. An arbitrary deterministic encoder sees exactly the same
IDs, per-atom posting sets and UInt8 cells as a fresh exhaustive rebuild. -/
theorem history_exact (hc : Covered S F) (ops : List Edit) (L : Finset ℕ) :
    ops.foldl (touch S F) (cold S F L) = cold S F (ops.foldl updateLive L) := by
  induction ops generalizing L with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, List.foldl_cons, touch_exact S F hc]
    exact ih _

theorem byte_parity (hc : Covered S F) (ops : List Edit)
    (emit : Cache A → List UInt8) :
    emit (ops.foldl (touch S F) (cold S F ∅)) =
      emit (cold S F (ops.foldl updateLive ∅)) :=
  congrArg emit (history_exact S F hc ops ∅)

end History

section Composition
variable {A : ℕ} {X E : Type} [Nonempty X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (U : ℕ → X → Fin A → E) {η τ : ℝ}

/-- Any nonzero byte may refine strong coherence by a fixed pair-local test. -/
theorem frame_coverage (F : ℕ → ℕ → UInt8) (hA : 0 < A) (hη : 0 < η)
    (hU : ∀ i, Energy (U i)) (hτ : 2 * η * Real.sqrt A ≤ τ)
    (hf : ∀ i j, i < j → F i j ≠ 0 → τ ≤ mu (U i) (U j)) :
    Covered (fun i => atoms η (U i)) F := by
  intro i j hij h
  exact strong_meets hA hη (hU i) (hU j) hτ (hf i j hij h)

theorem census_equivalence (L : Finset ℕ) (hA : 0 < A) (hη : 0 < η)
    (hU : ∀ i ∈ L, Energy (U i)) (hτ : 2 * η * Real.sqrt A ≤ τ) :
    (candidates L (fun i => atoms η (U i))).filter
        (fun e => τ ≤ mu (U e.1) (U e.2)) =
      (upper L).filter (fun e => τ ≤ mu (U e.1) (U e.2)) := by
  ext ⟨i,j⟩
  rw [mem_filter, candidate_spec, mem_filter]
  simp only [upper, mem_filter, mem_offDiag]
  constructor
  · rintro ⟨⟨hi,hj,hij,_⟩,hs⟩
    exact ⟨⟨⟨hi,hj,hij.ne⟩,hij⟩,hs⟩
  · rintro ⟨⟨⟨hi,hj,_⟩,hij⟩,hs⟩
    exact ⟨⟨hi,hj,hij,strong_meets hA hη (hU i hi) (hU j hj) hτ hs⟩,hs⟩

end Composition

/-! Global TIES-style election on one retained coordinate, with no sign ties. -/
def elected (ds : List ℤ) (u v : ℤ) : Bool :=
  decide ((0 < ds.sum ∧ 0 < u ∧ 0 < v) ∨ (ds.sum < 0 ∧ u < 0 ∧ v < 0))

theorem single_excision_flip (u v w : ℤ) (hu : 0 < u) (hv : 0 < v) (hw : u + v < -w) :
    elected [u,v,w] u v = false ∧ elected [u,v] u v = true := by
  constructor
  · apply decide_eq_false
    simp only [List.sum_cons, List.sum_nil]
    omega
  · apply decide_eq_true
    simp only [List.sum_cons, List.sum_nil]
    omega

theorem election_witness :
    elected [2,3,-6] 2 3 = false ∧ elected [2,3] 2 3 = true :=
  single_excision_flip 2 3 (-6) (by decide) (by decide) (by decide)

/-! The fixed-point specialization uses oriented rank-one rays. Dot products and
energies may be computed on the unnormalized integer lifts. -/
theorem exact_threshold (d n : ℝ) (hn : 0 < n) :
    4 / 5 ≤ |d / Real.sqrt n| ↔ 16 * n ≤ 25 * d ^ 2 := by
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hn), le_div_iff₀ (Real.sqrt_pos.mpr hn)]
  have hp : 0 ≤ 4 / 5 * Real.sqrt n := by positivity
  rw [← sq_le_sq₀ hp (abs_nonneg _), sq_abs, mul_pow, Real.sq_sqrt hn.le]
  constructor <;> intro h <;> linarith

theorem exact_atom (z n a : ℝ) (hn : 0 < n) (ha : 0 < a) :
    (2/5) / Real.sqrt a ≤ |z / Real.sqrt n| ↔ 4 * n ≤ 25 * a * z ^ 2 := by
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hn),
    div_le_div_iff₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hn)]
  have hp : 0 ≤ 2 / 5 * Real.sqrt n := by positivity
  have hq : 0 ≤ |z| * Real.sqrt a := by positivity
  rw [← sq_le_sq₀ hp hq, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hn.le, Real.sq_sqrt ha.le]
  constructor <;> intro h <;> linarith

/-- Squared mismatch plus two unit-gate penalties, after expanding unit norms. -/
noncomputable def loss (d a b : ℝ) : ℝ :=
  5/4 * ((1-a)^2 + (1-b)^2) + a^2 + b^2 - 2*a*b*d

theorem signed_safety (d : ℝ) :
    loss d 1 0 < loss d 0 0 ∧ loss d 0 1 < loss d 0 0 ∧
    (loss d 0 0 < loss d 1 1 ↔ d < -1/4) ∧
    (4/5 ≤ d → loss d 1 1 < loss d 0 0) ∧
    (d ≤ -4/5 → loss d 0 0 < loss d 1 1) := by
  unfold loss
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · constructor <;> intro h <;> linarith
  constructor <;> intro h <;> linarith

/-! One bank simultaneously realizes geometric, work and history hypotheses. -/
noncomputable section
def toy (i : ℕ) (_ : Unit) (a : Fin 4) : ℝ :=
  if a = 0 then (if i = 0 then 1 else if i = 1 then -1 else if i = 2 then 0 else 3/5)
  else if a = 1 then (if i ≤ 1 then 0 else if i = 2 then 1 else 4/5)
  else 0

def toyS (i : ℕ) : Finset (Fin 4) :=
  if i ≤ 1 then {0} else if i = 2 then {1} else {0,1}

def toyDot (i j : ℕ) : ℝ := ∑ a, toy i () a * toy j () a

def toyF (i j : ℕ) : UInt8 :=
  if 4/5 ≤ |toyDot i j| then (if 0 < toyDot i j then 1 else 2) else 0

def bank : Finset ℕ := {0,1,2,3}

def traceOps : List Edit :=
  [(3,true),(0,true),(1,true),(2,true),(1,false),(1,false),(1,true),(0,true)]

theorem toy_energy (i : ℕ) : Energy (toy i) := by
  intro x
  simp only [Fin.sum_univ_succ]
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ 2 < i := by omega
  rcases h with rfl | rfl | rfl | h
  · norm_num [toy, Real.norm_eq_abs]
  · norm_num [toy, Real.norm_eq_abs]
  · norm_num [toy, Real.norm_eq_abs]
  · norm_num [toy, Real.norm_eq_abs, show i ≠ 0 by omega,
      show i ≠ 1 by omega, show i ≠ 2 by omega, show ¬ i ≤ 1 by omega]

theorem toy_support (i : ℕ) : atoms (1/5) (toy i) = toyS i := by
  ext a
  have hp : peak (toy i) a = |toy i () a| := by
    unfold peak
    change sSup (Set.range fun _ : Unit => ‖toy i () a‖) = _
    rw [Set.range_const, csSup_singleton, Real.norm_eq_abs]
  simp only [atoms, mem_filter, mem_univ, true_and, hp]
  unfold toy toyS
  split_ifs <;> norm_num <;> grind

theorem toy_mu (i j : ℕ) : mu (toy i) (toy j) = |toyDot i j| := by
  unfold mu
  change sSup (Set.range fun _ : Unit × Unit =>
    |∑ a, inner ℝ (toy i () a) (toy j () a)|) = _
  simp only [Set.range_const, csSup_singleton, Real.inner_apply, toyDot]

theorem toy_covered : Covered toyS toyF := by
  rw [show toyS = fun i => atoms (1/5) (toy i) from funext fun i => (toy_support i).symm]
  apply frame_coverage toy toyF (τ := 4/5) (by decide) (by norm_num) toy_energy
  · norm_num [show Real.sqrt 4 = 2 by
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  · intro i j _ h
    rw [toy_mu]
    by_contra hh
    simp [toyF, hh] at h

theorem joint_witness :
    (∀ i, Energy (toy i) ∧ atoms (1/5) (toy i) = toyS i) ∧
    2 * (1/5 : ℝ) * Real.sqrt 4 = 4/5 ∧
    (∀ i ∈ bank, (toyS i).card ≤ 2) ∧
    (∀ a, (posting bank toyS a).card ≤ 3) ∧
    visits bank toyS = 4 ∧ (candidates bank toyS).card = 4 ∧
    Disjoint (toyS 0) (toyS 2) ∧ mu (toy 0) (toy 2) = 0 ∧
    (0,3) ∈ candidates bank toyS ∧ mu (toy 0) (toy 3) = 3/5 ∧
    mu (toy 2) (toy 3) = 4/5 ∧ Covered toyS toyF ∧
    traceOps.foldl (touch toyS toyF) (cold toyS toyF ∅) = cold toyS toyF bank ∧
    (cold toyS toyF bank).byte 0 1 = 2 ∧ (cold toyS toyF bank).byte 2 3 = 1 ∧
    (cold toyS toyF bank).byte 0 3 = 0 := by
  refine ⟨fun i => ⟨toy_energy i, toy_support i⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, toy_covered, ?_, ?_, ?_, ?_⟩
  · norm_num [show Real.sqrt 4 = 2 by
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  · intro i _
    unfold toyS
    split_ifs <;> decide
  · intro a
    fin_cases a <;> decide
  · decide
  · decide
  · exact disjoint_left.mpr (by simp [toyS])
  · norm_num [toy_mu, toyDot, toy, Fin.sum_univ_succ, abs_of_nonneg]
  · decide
  · norm_num [toy_mu, toyDot, toy, Fin.sum_univ_succ]
  · norm_num [toy_mu, toyDot, toy, Fin.sum_univ_succ]
  · rw [history_exact toyS toyF toy_covered, show traceOps.foldl updateLive ∅ = bank by decide]
  · norm_num [cold, bank, toyF, toyDot, toy, Fin.sum_univ_succ]
  · norm_num [cold, bank, toyF, toyDot, toy, Fin.sum_univ_succ]
  · norm_num [cold, bank, toyF, toyDot, toy, Fin.sum_univ_succ]

end
end Jubilee.V5.M09

#print axioms Jubilee.V5.M09.block_le_peak
#print axioms Jubilee.V5.M09.block_charge
#print axioms Jubilee.V5.M09.disjoint_energy_bound
#print axioms Jubilee.V5.M09.disjoint_strict
#print axioms Jubilee.V5.M09.strong_meets
#print axioms Jubilee.V5.M09.upper_count
#print axioms Jubilee.V5.M09.incidence
#print axioms Jubilee.V5.M09.candidate_spec
#print axioms Jubilee.V5.M09.posting_budget
#print axioms Jubilee.V5.M09.logarithmic_budget
#print axioms Jubilee.V5.M09.hub_saturation
#print axioms Jubilee.V5.M09.join_byte
#print axioms Jubilee.V5.M09.touch_exact
#print axioms Jubilee.V5.M09.history_exact
#print axioms Jubilee.V5.M09.byte_parity
#print axioms Jubilee.V5.M09.frame_coverage
#print axioms Jubilee.V5.M09.census_equivalence
#print axioms Jubilee.V5.M09.single_excision_flip
#print axioms Jubilee.V5.M09.election_witness
#print axioms Jubilee.V5.M09.exact_threshold
#print axioms Jubilee.V5.M09.exact_atom
#print axioms Jubilee.V5.M09.signed_safety
#print axioms Jubilee.V5.M09.toy_energy
#print axioms Jubilee.V5.M09.toy_support
#print axioms Jubilee.V5.M09.toy_mu
#print axioms Jubilee.V5.M09.toy_covered
#print axioms Jubilee.V5.M09.joint_witness
