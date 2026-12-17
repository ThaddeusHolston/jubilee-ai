import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open Finset
open scoped symmDiff
namespace M40

/- Reduced proper fractions, including 0/1. The last endpoint is stored separately. -/
def row (d : ℕ) : Finset ℚ :=
  ((range d).filter d.Coprime).image (fun a : ℕ => (a : ℚ) / d)

def farey (k : ℕ) : Finset ℚ := insert 1 ((range (k+1)).biUnion row)
def countF (k : ℕ) : ℕ := (∑ d ∈ range (k+1), d.totient) + 1
def capacity (b : ℕ) : ℕ := 2 ^ (8*b)
def mean (xs : List Bool) : ℚ := (xs.count true : ℚ) / xs.length

private theorem row_spec {q : ℚ} {d : ℕ} (h : q ∈ row d) :
    q < 1 ∧ q.den = d := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨h1,h2⟩ := mem_filter.mp ha
  have lt := mem_range.mp h1
  have pos : 0 < d := by omega
  constructor
  · exact (div_lt_one (by exact_mod_cast pos : 0 < (d : ℚ))).2 (by exact_mod_cast lt)
  · have t := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (d : ℤ))
      (by exact_mod_cast pos) (by simpa using h2.symm)
    simpa using t

theorem farey_card (k : ℕ) : #(farey k) = countF k := by
  have sep : (↑(range (k+1)) : Set ℕ).PairwiseDisjoint row := by
    intro d _ e _ ne
    exact disjoint_left.mpr fun _ hd he => ne ((row_spec hd).2.symm.trans (row_spec he).2)
  have last : (1 : ℚ) ∉ (range (k+1)).biUnion row := by
    intro h
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp h
    exact (lt_irrefl _) (row_spec hd).1
  unfold farey countF
  rw [card_insert_of_notMem last, card_biUnion sep]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  unfold row
  rw [card_image_of_injOn, Nat.totient_eq_card_coprime]
  intro a ha c _ eq
  have hd := mem_range.mp (mem_filter.mp ha).1
  have dn : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  exact_mod_cast (div_left_inj₀ dn).mp eq

private theorem den_le {xs : List Bool} (hp : 0 < xs.length) :
    (mean xs).den ≤ xs.length := by
  apply Nat.le_of_dvd hp
  apply Int.natCast_dvd_natCast.mp
  simpa [mean, Rat.divInt_eq_div] using Rat.den_dvd (xs.count true) xs.length

theorem mean_mem {xs : List Bool} {k : ℕ} (hp : 0 < xs.length) (hk : xs.length ≤ k) :
    mean xs ∈ farey k := by
  let q := mean xs
  have pos : (0 : ℚ) < xs.length := by exact_mod_cast hp
  have hn : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) pos.le
  have hle : q ≤ 1 := (div_le_one pos).2 (by exact_mod_cast List.count_le_length)
  rcases hle.eq_or_lt with eq|lt
  · exact mem_insert.mpr (.inl eq)
  have hpq : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have nq : 0 ≤ q.num := Rat.num_nonneg.mpr hn
  have lt' : (q.num : ℚ) / q.den < 1 := by rwa [Rat.num_div_den]
  have num : q.num < (q.den : ℤ) := by exact_mod_cast (div_lt_one hpq).mp lt'
  refine mem_insert.mpr (.inr (mem_biUnion.mpr ⟨q.den,
    mem_range.mpr (Nat.lt_succ_of_le ((den_le hp).trans hk)), ?_⟩))
  refine mem_image.mpr ⟨q.num.natAbs, mem_filter.mpr
    ⟨mem_range.mpr (by omega),q.reduced.symm⟩, ?_⟩
  have cast : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, show (q.num.natAbs : ℤ) = q.num by omega]
  rw [cast, Rat.num_div_den]

def runs (a z : ℕ) := List.replicate a true ++ List.replicate z false

theorem mean_runs (a z : ℕ) : mean (runs a z) = (a : ℚ) / (a+z : ℕ) := by
  simp [mean, runs, List.count_replicate]

theorem farey_realized {k : ℕ} (hk : 0 < k) {q : ℚ} (h : q ∈ farey k) :
    ∃ xs : List Bool, 0 < xs.length ∧ xs.length ≤ k ∧ mean xs = q := by
  rcases mem_insert.mp h with rfl | mem
  · exact ⟨[true], by simp, hk, by simp [mean]⟩
  obtain ⟨d,hd,hr⟩ := mem_biUnion.mp mem
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  have ha' := mem_range.mp (mem_filter.mp ha).1
  have hd' := mem_range.mp hd
  refine ⟨runs a (d-a), ?_, ?_, ?_⟩
  · simp only [runs, List.length_append, List.length_replicate]; omega
  · simp only [runs, List.length_append, List.length_replicate]; omega
  · rw [mean_runs, Nat.add_sub_of_le ha'.le]

def Exact (b k : ℕ) : Prop :=
  ∃ (enc : List Bool → Fin (capacity b)) (read : Fin (capacity b) → ℚ),
    ∀ xs, 0 < xs.length → xs.length ≤ k → read (enc xs) = mean xs

theorem exact_iff_farey (b k : ℕ) (hk : 0 < k) : Exact b k ↔ countF k ≤ capacity b := by
  classical
  rw [← farey_card, ← Fintype.card_coe, ← Fintype.card_fin (capacity b)]
  constructor
  · rintro ⟨enc,read,good⟩
    have ex (q : ↥(farey k)) := farey_realized hk q.property
    let f := fun q => enc (ex q).choose
    have lookup (q) : read (f q) = (q : ↥(farey k)).val := by
      obtain ⟨p,h,e⟩ := (ex q).choose_spec
      exact (good _ p h).trans e
    apply Fintype.card_le_of_injective f
    intro q r h
    exact Subtype.ext ((lookup q).symm.trans ((congrArg read h).trans (lookup r)))
  · intro h
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h
    let one : ↥(farey k) := ⟨1, mem_insert_self ..⟩
    let _inst : Nonempty ↥(farey k) := ⟨one⟩
    let canon (xs : List Bool) : ↥(farey k) :=
      if hmem : mean xs ∈ farey k then ⟨mean xs,hmem⟩ else one
    refine ⟨fun xs => g (canon xs), fun i => (Function.invFun g i).val, ?_⟩
    intro xs hp hl
    dsimp only
    rw [Function.leftInverse_invFun g.injective (canon xs)]
    simp [canon, mean_mem hp hl]

theorem countF_strict : StrictMono countF := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold countF
  rw [sum_range_succ _ (n+1)]
  have h : 0 < (n+1).totient := Nat.totient_pos.mpr (Nat.succ_pos n)
  exact Nat.succ_lt_succ (Nat.lt_add_of_pos_right h)

private theorem beyond (b : ℕ) : ∃ n, capacity b < countF n :=
  ⟨capacity b + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (countF_strict.id_le _)⟩

noncomputable def kStar (b : ℕ) := Nat.find (beyond b)

theorem threshold (b k : ℕ) : kStar b ≤ k ↔ capacity b < countF k := by
  constructor
  · intro h
    exact (Nat.find_spec (beyond b)).trans_le (countF_strict.monotone h)
  · exact Nat.find_min' (beyond b)

theorem exact_cutoff (b k : ℕ) (hk : 0 < k) : Exact b k ↔ k < kStar b := by
  rw [exact_iff_farey b k hk, ← not_le (a := kStar b), threshold, not_lt]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem farey_boundary : countF 28 = 243 ∧ countF 29 = 271 := by decide +kernel

theorem one_byte_cutoff : kStar 1 = 29 ∧ Exact 1 28 ∧ ¬ Exact 1 29 := by
  have lo : ¬ kStar 1 ≤ 28 := by rw [threshold, farey_boundary.1]; decide
  have hi : kStar 1 ≤ 29 := by rw [threshold, farey_boundary.2]; decide
  rw [exact_cutoff _ _ (by decide), exact_cutoff _ _ (by decide)]
  omega

/- A time-homogeneous streaming refinement. At the last depth only genuinely
   new fractions are needed for this lower bound. -/
abbrev Pair := (Σ _ : ℕ, ℕ)
def choices (k d : ℕ) : Finset ℕ :=
  if d = k then (range d).filter d.Coprime else range (d+1)
def pool (k : ℕ) : Finset Pair := (Icc 1 k).sigma (fun d => choices k d)
def sample (p : Pair) := runs p.2 (p.1 - p.2)

private theorem sample_spec {k : ℕ} {p : Pair} (h : p ∈ pool k) :
    0 < p.1 ∧ p.1 ≤ k ∧ (sample p).length = p.1 ∧ (sample p).count true = p.2 ∧
    (p.1 = k → (mean (sample p)).den = k) := by
  obtain ⟨hd,ha⟩ := mem_sigma.mp h
  obtain ⟨lo,up⟩ := mem_Icc.mp hd
  have le : p.2 ≤ p.1 := by
    change p.2 ∈ choices k p.1 at ha
    unfold choices at ha
    split at ha
    · exact (mem_range.mp (mem_filter.mp ha).1).le
    · exact Nat.le_of_lt_succ (mem_range.mp ha)
  have len : (sample p).length = p.1 := by simp [sample, runs, Nat.add_sub_of_le le]
  have cnt : (sample p).count true = p.2 := by simp [sample, runs, List.count_replicate]
  refine ⟨lo,up,len,cnt,fun e => ?_⟩
  change p.2 ∈ choices k p.1 at ha
  rw [choices, ite_eq_left e] at ha
  rw [mean,len,cnt,← e]
  exact (row_spec (q := (p.2 : ℚ) / p.1) (d := p.1) (mem_image.mpr ⟨p.2,ha,rfl⟩)).2

private theorem response (xs : List Bool) :
    mean (xs ++ [true]) - mean (xs ++ [false]) = ((xs.length : ℚ) + 1)⁻¹ := by
  simp [mean, ← sub_div]

theorem online_floor {k n : ℕ} (s : Fin n) (u : Fin n → Bool → Fin n) (read : Fin n → ℚ)
    (good : ∀ xs, 0 < xs.length → xs.length ≤ k → read (xs.foldl u s) = mean xs) :
    (∑ d ∈ Icc 1 k, #(choices k d)) ≤ n := by
  have bound : #(pool k) ≤ #(univ : Finset (Fin n)) := by
    apply card_le_card_of_injOn (fun p => (sample p).foldl u s) (fun _ _ => mem_univ _)
    intro p hp q hq state
    dsimp only at state
    obtain ⟨pp,pk,pl,pc,pe⟩ := sample_spec hp
    obtain ⟨qp,qk,ql,qc,qe⟩ := sample_spec hq
    have same : mean (sample p) = mean (sample q) :=
      (good _ (by omega) (by omega)).symm.trans
        ((congrArg read state).trans (good _ (by omega) (by omega)))
    have len : p.1 = q.1 := by
      by_cases ep : p.1 = k
      · have d := den_le (xs := sample q) (by omega)
        rw [← same, pe ep] at d
        omega
      by_cases eq : q.1 = k
      · have d := den_le (xs := sample p) (by omega)
        rw [same, qe eq] at d
        omega
      have next (v : Bool) : mean (sample p ++ [v]) = mean (sample q ++ [v]) := by
        rw [← good _ (by simp) (by simp [pl]; omega), ← good _ (by simp) (by simp [ql]; omega),
          List.foldl_concat, List.foldl_concat, state]
      have diff := response (sample p)
      rw [next, next, response, ql, pl] at diff
      exact_mod_cast (add_right_cancel (inv_injective diff)).symm
    rw [mean, mean, pl, ql, pc, qc, len] at same
    have numer : p.2 = q.2 := by
      exact_mod_cast (div_left_inj₀ (by exact_mod_cast qp.ne' : (q.1 : ℚ) ≠ 0)).mp same
    exact Sigma.ext len (heq_of_eq numer)
  simpa only [pool, card_sigma, card_univ, Fintype.card_fin] using bound

theorem online_byte22 (s : Fin 256) (u : Fin 256 → Bool → Fin 256) (read : Fin 256 → ℚ) :
    ¬ (∀ xs, 0 < xs.length → xs.length ≤ 22 → read (xs.foldl u s) = mean xs) := by
  have h : (∑ d ∈ Icc 1 22, #(choices 22 d)) = 262 := by decide +kernel
  intro good
  have bad := online_floor s u read good
  rw [h] at bad
  exact (by decide : ¬ 262 ≤ 256) bad

/- A word is its set of one positions. Symmetric difference is bitwise XOR. -/
abbrev Word (k : ℕ) := Finset (Fin k)
def dist {k : ℕ} (x y : Word k) : ℕ := #(x ∆ y)
def volume (k r : ℕ) := ∑ i ∈ range (r+1), k.choose i
def floorLoss (k b : ℕ) := ∑ r ∈ range k, (2^k - capacity b * volume k r : ℕ)
def total {k : ℕ} (f : Word k → Word k) := ∑ x, dist x (f x)

theorem mask_volume (k r : ℕ) :
    #{x : Word k | #x ≤ r} = volume k r := by
  let s := univ.filter fun x : Word k => #x ≤ r
  have maps : Set.MapsTo (fun x : Word k => #x) (s : Set (Word k)) (↑(range (r+1))) :=
    by
      intro x hx
      change x ∈ univ.filter (fun y : Word k => #y ≤ r) at hx
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
  rw [show #{x : Word k | #x ≤ r} = #s from rfl, card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro i hi
  have hir := Nat.le_of_lt_succ (mem_range.mp hi)
  have e : s.filter (fun x => #x = i) = powersetCard i (univ : Word k) := by
    ext x
    simp only [s, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    omega
  rw [e, card_powersetCard, card_univ, Fintype.card_fin]

theorem ball_volume {k : ℕ} (y : Word k) (r : ℕ) :
    #{x : Word k | dist x y ≤ r} = volume k r := by
  rw [← mask_volume]
  refine card_bij (fun x _ => x ∆ y) (fun x h => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp h).2⟩) ?_ ?_
  · intro x _ z _ h
    simpa using congrArg (fun t : Word k => t ∆ y) h
  · intro t ht
    refine ⟨t ∆ y, mem_filter.mpr ⟨mem_univ _, ?_⟩, symmDiff_symmDiff_cancel_right y t⟩
    simpa [dist] using (mem_filter.mp ht).2

theorem byte_ball_bound {k b : ℕ} (enc : Word k → Fin (capacity b))
    (dec : Fin (capacity b) → Word k) (r : ℕ) :
    #{x | dist x (dec (enc x)) ≤ r} ≤ min (2^k) (capacity b * volume k r) := by
  refine le_min ?_ ?_
  · simpa [Word] using (card_le_univ (univ.filter fun x => dist x (dec (enc x)) ≤ r))
  let balls (i) := univ.filter fun x => dist x (dec i) ≤ r
  have sub : (univ.filter fun x => dist x (dec (enc x)) ≤ r) ⊆ univ.biUnion balls :=
    fun x hx => mem_biUnion.mpr ⟨enc x, mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans_eq ?_
  simp [balls, ball_volume]

theorem layer_sum {k : ℕ} (f : Word k → Word k) :
    total f = ∑ r ∈ range k, #{x | r < dist x (f x)} := by
  unfold total
  have e (x : Word k) : dist x (f x) =
      ∑ r ∈ range k, if r < dist x (f x) then (1 : ℕ) else 0 := by
    have h : dist x (f x) ≤ k := by simpa [dist] using card_le_univ (x ∆ f x)
    have same : (range k).filter (· < dist x (f x)) = range (dist x (f x)) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [sum_boole, same, card_range, Nat.cast_id]
  calc
    _ = ∑ x, ∑ r ∈ range k, if r < dist x (f x) then (1 : ℕ) else 0 :=
      sum_congr rfl fun x _ => e x
    _ = _ := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id]

theorem byte_loss_bound {k b : ℕ} (enc : Word k → Fin (capacity b))
    (dec : Fin (capacity b) → Word k) : floorLoss k b ≤ total (dec ∘ enc) := by
  rw [layer_sum]
  refine sum_le_sum fun r _ => ?_
  have bound := (byte_ball_bound enc dec r).trans (min_le_right _ _)
  have split := card_filter_add_card_filter_not (s := univ) (fun x => dist x (dec (enc x)) ≤ r)
  simp only [not_le, card_univ, Word, Fintype.card_finset, Fintype.card_fin] at split
  simp only [Function.comp_apply, Word]
  exact Nat.sub_le_iff_le_add'.mpr (split.symm.trans_le (Nat.add_le_add_right bound _))

theorem byte12_floor : floorLoss 12 1 = 4608 := by decide +kernel

/- Four check bits. Column i has the binary expansion of i+1, least significant bit first. -/
abbrev V := Fin 4 → ZMod 2
def bits (n : ℕ) : V := fun j => if n.testBit j.val then 1 else 0
def col (i : Fin 12) := bits (i.val+1)
def syn (x : Word 12) : V := ∑ i ∈ x, col i

private theorem twice (v : V) : v + v = 0 := by
  funext i
  exact (show ∀ x : ZMod 2, x+x = 0 by decide) (v i)

theorem syn_diff (x y : Word 12) : syn (x ∆ y) = syn x + syn y := by
  have split (s t : Word 12) : syn (s \ t) + syn (s ∩ t) = syn s := by
    have h := sum_sdiff (f := col) (inter_subset_left (s₁ := s) (s₂ := t))
    rw [sdiff_inter_self_left] at h
    exact h
  have disj : Disjoint (x \ y) (y \ x) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp h).2 (mem_sdiff.mp g).1
  calc
    _ = syn (x \ y) + syn (y \ x) := by rw [Finset.symmDiff_def]; exact sum_union disj
    _ = syn (x \ y) + syn (y \ x) + (syn (x ∩ y) + syn (x ∩ y)) := by rw [twice, add_zero]
    _ = _ := by rw [add_add_add_comm, split, inter_comm, split]

private theorem bits_bij : Function.Bijective (fun i : Fin 16 => bits i.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · have check : ∀ i j : Fin 16, (∀ a, bits i.val a = bits j.val a) → i = j := by
      decide +kernel
    exact fun i j h => check i j (congrFun h)
  · simp [V, ZMod.card]

noncomputable def labels : Fin 16 ≃ V := Equiv.ofBijective _ bits_bij

def leader (i : Fin 16) : Word 12 :=
  if i.val = 0 then ∅
  else if h : i.val ≤ 12 then {⟨i.val-1, by omega⟩}
  else {11, ⟨i.val-13, by omega⟩}

def cost (n : ℕ) := if n = 0 then 0 else if n ≤ 12 then 1 else 2

theorem leader_table (i : Fin 16) :
    syn (leader i) = labels i ∧ #(leader i) = cost i.val := by
  change syn (leader i) = bits i.val ∧ _
  have all : ∀ j : Fin 16, (∀ a, syn (leader j) a = bits j.val a) ∧
      #(leader j) = cost j.val := by decide +kernel
  exact ⟨funext (all i).1, (all i).2⟩

abbrev Code := {c : Word 12 // syn c = 0}

theorem min_distance (c d : Code) (hne : c ≠ d) : 3 ≤ dist c.val d.val := by
  let t := c.val ∆ d.val
  have z : syn t = 0 := by unfold t; rw [syn_diff, c.property, d.property, add_zero]
  change 3 ≤ #t
  by_contra h
  have ht : #t = 0 ∨ #t = 1 ∨ #t = 2 := by omega
  rcases ht with zero | one | two
  · exact hne (Subtype.ext (Finset.symmDiff_eq_empty.mp (card_eq_zero.mp zero)))
  · obtain ⟨i,hi⟩ := card_eq_one.mp one
    have nz : col i ≠ 0 := by
      intro e
      have a := labels.injective (a₁ := ⟨i.val+1, by omega⟩) (a₂ := 0)
        (show col i = bits 0 from e.trans (by funext j; fin_cases j <;> rfl))
      have b := congrArg Fin.val a
      simp at b
    exact nz (by simpa [hi, syn] using z)
  · obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp two
    have sum : col i + col j = 0 := by simpa [eq, syn, ne] using z
    have same : col i = col j := add_right_cancel (sum.trans (twice (col j)).symm)
    have e := labels.injective (a₁ := ⟨i.val+1, by omega⟩) (a₂ := ⟨j.val+1, by omega⟩) same
    exact ne (Fin.ext (Nat.succ.inj (congrArg Fin.val e)))

theorem distance_three_attained : ∃ c d : Code, dist c.val d.val = 3 := by
  have h : syn {0,1,2} = 0 := by
    funext j
    exact (show ∀ i, syn {0,1,2} i = 0 by decide +kernel) j
  exact ⟨⟨{0,1,2},h⟩, ⟨∅,by simp [syn]⟩, by change dist ({0,1,2} : Word 12) ∅ = 3; decide +kernel⟩

noncomputable def index (x : Word 12) : Fin 16 := labels.symm (syn x)

noncomputable def correct (x : Word 12) : Code :=
  ⟨x ∆ leader (index x), by
    rw [syn_diff, (leader_table _).1, index, Equiv.apply_symm_apply, twice]⟩

theorem correction_cost (x : Word 12) :
    dist x (correct x).val = cost (index x).val := by
  unfold dist correct
  rw [symmDiff_symmDiff_cancel_left, (leader_table _).2]

private theorem cost_lower (t : Word 12) : cost (index t).val ≤ #t := by
  by_cases h : 2 ≤ #t
  · unfold cost
    split_ifs <;> omega
  have small : #t = 0 ∨ #t = 1 := by omega
  rcases small with zero | one
  · have e : index t = 0 := by
      apply labels.injective
      rw [index, Equiv.apply_symm_apply, card_eq_zero.mp zero, ← (leader_table 0).1]
      rfl
    rw [e]
    exact Nat.zero_le _
  · obtain ⟨i,rfl⟩ := card_eq_one.mp one
    let j : Fin 16 := ⟨i.val+1,by omega⟩
    have e : index {i} = j := by
      apply labels.injective
      rw [index, Equiv.apply_symm_apply, syn, sum_singleton]
      rfl
    rw [e, one]
    simp only [cost, j]
    split_ifs <;> omega

theorem nearest (x : Word 12) (c : Code) : dist x (correct x).val ≤ dist x c.val := by
  have h := cost_lower (x ∆ c.val)
  rw [index, syn_diff, c.property, add_zero] at h
  rw [correction_cost]
  exact h

noncomputable def scatter (p : Code × Fin 16) : Word 12 := p.1.val ∆ leader p.2

theorem scatter_index (p : Code × Fin 16) : index (scatter p) = p.2 := by
  rw [index, scatter, syn_diff, p.1.property, zero_add, (leader_table _).1,
    Equiv.symm_apply_apply]

noncomputable def cosets : (Code × Fin 16) ≃ Word 12 where
  toFun := scatter
  invFun x := (correct x, index x)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change scatter p ∆ leader (index (scatter p)) = p.1.val
      rw [scatter_index, scatter, symmDiff_symmDiff_cancel_right]
    · exact scatter_index p
  right_inv x := symmDiff_symmDiff_cancel_right (leader (index x)) x

theorem code_size : Fintype.card Code = 256 := by
  have h := Fintype.card_congr cosets
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_fin] at h
  omega

noncomputable def slots : Code ≃ Fin (capacity 1) := Fintype.equivFinOfCardEq code_size
noncomputable def encode12 (x : Word 12) := slots (correct x)
noncomputable def decode12 (i : Fin (capacity 1)) := (slots.symm i).val
noncomputable def codec := decode12 ∘ encode12

theorem codec_correct (x : Word 12) : codec x = (correct x).val := by
  simp [codec, decode12, encode12]

theorem covering_exact :
    (∀ x, dist x (codec x) ≤ 2) ∧ ∃ x : Word 12, ∀ c : Code, 2 ≤ dist x c.val := by
  constructor
  · intro x
    rw [codec_correct, correction_cost]
    unfold cost
    split_ifs <;> decide
  · let p : Code × Fin 16 := (⟨∅, by simp [syn]⟩, 13)
    refine ⟨scatter p, fun c => ?_⟩
    have h := nearest (scatter p) c
    rw [correction_cost, scatter_index] at h
    exact h

theorem cost_distribution (f : ℕ → ℕ) :
    ∑ x, f (dist x (codec x)) = 256 * ∑ i ∈ range 16, f (cost i) := by
  rw [← cosets.sum_comp (fun x => f (dist x (codec x))), Fintype.sum_prod_type]
  have e (c : Code) (i : Fin 16) :
      dist (cosets (c,i)) (codec (cosets (c,i))) = cost i.val := by
    rw [codec_correct, correction_cost]
    exact congrArg (fun j : Fin 16 => cost j.val) (scatter_index (c,i))
  simp_rw [e]
  rw [sum_const, card_univ, code_size, smul_eq_mul, ← Fin.sum_univ_eq_sum_range
    (fun n => f (cost n)) 16]

noncomputable def bucket (d : ℕ) := #{x | dist x (codec x) = d}

theorem histogram : bucket 0 = 256 ∧ bucket 1 = 3072 ∧ bucket 2 = 768 := by
  have eq (d : ℕ) : bucket d = 256 * ∑ i ∈ range 16, if cost i = d then (1 : ℕ) else 0 := by
    simpa only [bucket, sum_boole, Nat.cast_id] using
      cost_distribution (fun a => if a = d then 1 else 0)
  rw [eq, eq, eq]
  decide +kernel

theorem byte12_optimal :
    total codec = 4608 ∧ (total codec : ℚ) / 4096 = 9/8 ∧
    ∀ (e : Word 12 → Fin (capacity 1)) (d : Fin (capacity 1) → Word 12),
      total codec ≤ total (d ∘ e) := by
  have t : total codec = 4608 := (cost_distribution id).trans (by decide +kernel)
  refine ⟨t, by rw [t]; norm_num, fun e d => ?_⟩
  rw [t, ← byte12_floor]
  exact byte_loss_bound e d

/- Associativity and idempotence alone give block repetition invariance.
   Commutativity upgrades this to complete invariance under equal supports. -/
section Bands
variable {S : Type} (m : S → S → S)
  (ha : ∀ a b c, m (m a b) c = m a (m b c)) (hi : ∀ a, m a a = a)
include ha hi

private theorem fold_twice (s : S) (block : List S) :
    block.foldl m (block.foldl m s) = block.foldl m s := by
  let _inst : Std.Associative m := ⟨ha⟩
  cases block with
  | nil => rfl
  | cons x xs =>
    simp only [List.foldl_cons, List.foldl_assoc]
    rw [hi]

theorem block_blind (s : S) (pre block post : List S) (n : ℕ) :
    (pre ++ (List.replicate (n+1) block).flatten ++ post).foldl m s =
    (pre ++ block ++ post).foldl m s := by
  have h (a : S) : (List.replicate (n+1) block).flatten.foldl m a = block.foldl m a := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.foldl_append, ih, fold_twice m ha hi]
  rw [List.foldl_append, List.foldl_append, h, List.foldl_append, List.foldl_append]

omit ha in
private theorem absorb_runs (v : S) (n : ℕ) :
    (List.replicate n v).foldl m v = v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, hi, ih]

theorem support_blind (hc : ∀ a b, m a b = m b a) (s : S) (xs ys : List S)
    (same : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.foldl m s = ys.foldl m s := by
  let _inst : Std.Associative m := ⟨ha⟩
  have absorb (a b : S) (l : List S) (hb : b ∈ l) : m (l.foldl m a) b = l.foldl m a := by
    induction l generalizing a with
    | nil => simp at hb
    | cons x l ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hb with rfl | mem
      · rw [hc, ← List.foldl_assoc (op := m), hc _ (m a _), ha, hi]
      · exact ih _ mem
  have join (l r : List S) (sub : ∀ a, a ∈ r → a ∈ l) :
      m (l.foldl m s) (r.foldl m s) = l.foldl m s := by
    rw [← List.foldl_assoc (op := m)]
    have first : m (l.foldl m s) s = l.foldl m s := by rw [hc, ← List.foldl_assoc (op := m), hi]
    rw [first]
    induction r with
    | nil => rfl
    | cons x r ih =>
      rw [List.foldl_cons, absorb _ _ _ (sub x (by simp))]
      exact ih fun a h => sub a (List.mem_cons_of_mem _ h)
  exact (join xs ys fun a => (same a).mpr).symm.trans
    ((hc _ _).trans (join ys xs fun a => (same a).mp))

def summary (m : S → S → S) (t f : S) (a z : ℕ) :=
  ((List.replicate a t) ++ List.replicate (z+1) f).foldl m t

theorem run_collapse (t f : S) (a z : ℕ) : summary m t f a z = m t f := by
  let _inst : Std.Associative m := ⟨ha⟩
  unfold summary
  rw [List.foldl_append, absorb_runs m hi, List.replicate_succ, List.foldl_cons,
    List.foldl_assoc, absorb_runs m hi]

theorem frequency_gap (t f : S) (read : S → ℚ) (n : ℕ) :
    let p := read (summary m t f n 0)
    let q := read (summary m t f 0 n)
    p = q ∧ (n : ℚ) / (n+2) ≤
      |mean (runs (n+1) 1) - p| + |q - mean (runs 1 (n+1))| := by
  dsimp only
  rw [run_collapse m ha hi, run_collapse m ha hi]
  refine ⟨rfl, ?_⟩
  apply le_trans _ (abs_sub_le _ _ _)
  apply le_trans _ (le_abs_self _)
  rw [mean_runs, mean_runs, Nat.add_comm 1 (n+1), ← sub_div]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, add_assoc, one_add_one_eq_two]
  exact le_rfl

end Bands

theorem merge_witness :
    (∀ a b c : Bool, ((a || b) || c) = (a || (b || c))) ∧
    (∀ a : Bool, (a || a) = a) ∧ (∀ a b : Bool, (a || b) = (b || a)) ∧
    summary (· || ·) true false 7 0 = summary (· || ·) true false 0 7 ∧
    mean (runs 8 1) - mean (runs 1 8) = 7/9 ∧
    (true || false) ≠ (false || false) := by decide +kernel

theorem noncommutative_limit :
    ∃ m : Bool → Bool → Bool, (∀ a b c, m (m a b) c = m a (m b c)) ∧
      (∀ a, m a a = a) ∧ (∀ a, a ∈ [false,true] ↔ a ∈ [false,true,false]) ∧
      [false,true].foldl m false ≠ [false,true,false].foldl m false :=
  ⟨fun _ y => y, by decide⟩

/- Kernel dependency receipt for every theorem, including private proofs. -/
#print axioms row_spec
#print axioms farey_card
#print axioms den_le
#print axioms mean_mem
#print axioms mean_runs
#print axioms farey_realized
#print axioms exact_iff_farey
#print axioms countF_strict
#print axioms beyond
#print axioms threshold
#print axioms exact_cutoff
#print axioms farey_boundary
#print axioms one_byte_cutoff
#print axioms sample_spec
#print axioms response
#print axioms online_floor
#print axioms online_byte22
#print axioms mask_volume
#print axioms ball_volume
#print axioms byte_ball_bound
#print axioms layer_sum
#print axioms byte_loss_bound
#print axioms byte12_floor
#print axioms twice
#print axioms syn_diff
#print axioms bits_bij
#print axioms leader_table
#print axioms min_distance
#print axioms distance_three_attained
#print axioms correction_cost
#print axioms cost_lower
#print axioms nearest
#print axioms scatter_index
#print axioms code_size
#print axioms codec_correct
#print axioms covering_exact
#print axioms cost_distribution
#print axioms histogram
#print axioms byte12_optimal
#print axioms fold_twice
#print axioms block_blind
#print axioms absorb_runs
#print axioms support_blind
#print axioms run_collapse
#print axioms frequency_gap
#print axioms merge_witness
#print axioms noncommutative_limit

end M40
