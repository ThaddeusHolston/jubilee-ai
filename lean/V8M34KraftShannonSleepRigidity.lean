import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jubilee V8-M34. Variable-length sleep on a finite service alphabet

A symbol denotes a distinguishable service under fixed public side information.
The law has full support. Lengths charge all varying decoder-visible information.
An empty prefix word is allowed for one externally framed symbol. A stream code
instead needs unique decodability. A fixed common header can be added separately.

The distortion model has deterministic encoding and decoding and a pointwise
radius constraint. The ball cap counts source indices, including multiplicities.
There is no claim about an average distortion budget or an uncharged codebook.
-/

set_option autoImplicit false
noncomputable section
namespace Jubilee.V8M34
open Finset InformationTheory

variable {X M : Type*}

def mass (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

theorem mass_pos (n : ℕ) : 0 < mass n := by
  unfold mass
  positivity

theorem mass_injective : Function.Injective mass := by
  intro n m h
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective (inv_injective h)

def Kraft [Fintype X] (l : X → ℕ) : Prop := ∑ i, mass (l i) ≤ 1

def bits [Fintype X] (p : X → ℝ) (l : X → ℕ) : ℝ := ∑ i, p i * l i

def entropy [Fintype X] (p : X → ℝ) : ℝ := ∑ i, p i * Real.logb 2 (p i)⁻¹

def dyad (l : X → ℕ) (i : X) : ℝ := mass (l i)

def shannon (p : X → ℝ) (i : X) : ℕ := ⌈Real.logb 2 (p i)⁻¹⌉₊

def gap (x a : ℝ) : ℝ := x * (a / x - 1 - Real.log (a / x))

theorem gap_rigid {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    0 ≤ gap x a ∧ (gap x a = 0 ↔ a = x) := by
  have ht := Real.log_le_sub_one_of_pos (div_pos ha hx)
  refine ⟨mul_nonneg hx.le (sub_nonneg.mpr ht), ?_, ?_⟩
  · intro h
    by_contra hne
    have hratio : a / x ≠ 1 := mt (div_eq_one_iff_eq hx.ne').mp hne
    exact (mul_pos hx (sub_pos.mpr (Real.log_lt_sub_one_of_pos (div_pos ha hx) hratio))).ne' h
  · rintro rfl
    simp [gap, div_self hx.ne']

/-- Scaling the Kraft weights by 1/b also handles a many-to-one encoder. -/
private theorem symbol_balance {x b : ℝ} (hx : 0 < x) (hb : 0 < b) (n : ℕ) :
    x * n * Real.log 2 - x * Real.logb 2 x⁻¹ * Real.log 2 + x * Real.log b =
      gap x (mass n / b) + (x - mass n / b) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [gap, Real.log_div (div_pos (mass_pos n) hb).ne' hx.ne',
    Real.log_div (mass_pos n).ne' hb.ne', Real.logb, Real.log_inv,
    mass, Real.log_inv, Real.log_pow]
  field_simp
  ring

section Source
variable [Fintype X] {p : X → ℝ} {l : X → ℕ}

/-- No Kraft assumption is needed for the identity, even at arbitrary positive scale. -/
theorem scaled_balance (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (l : X → ℕ) {b : ℝ} (hb : 0 < b) :
    (bits p l - entropy p + Real.logb 2 b) * Real.log 2 =
      (∑ i, gap (p i) (mass (l i) / b)) + (1 - ∑ i, mass (l i) / b) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Finset.sum_congr (s₁ := univ) rfl (fun i _ => symbol_balance (hp i) hb (l i))
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, hn, one_mul] at h
  rw [add_mul, sub_mul, show Real.logb 2 b * Real.log 2 = Real.log b from
    div_mul_cancel₀ _ h2.ne']
  exact h

theorem kraft_gibbs_identity_exact (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (l : X → ℕ) :
    (bits p l - entropy p) * Real.log 2 =
      (∑ i, p i * (mass (l i) / p i - 1 - Real.log (mass (l i) / p i))) +
        (1 - ∑ i, mass (l i)) := by
  simpa [Real.logb, gap] using scaled_balance hp hn l (b := 1) zero_lt_one

/-- Every source must receive exactly its probability in scaled mass at equality. -/
theorem scaled_entropy_rigid (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {b : ℝ} (hb : 0 < b) (hk : ∑ i, mass (l i) / b ≤ 1) :
    entropy p - Real.logb 2 b ≤ bits p l ∧
    (entropy p - Real.logb 2 b = bits p l ↔ ∀ i, mass (l i) / b = p i) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have g (i : X) := gap_rigid (hp i) (div_pos (mass_pos (l i)) hb)
  have ge := Finset.sum_nonneg (s := univ) (fun i _ => (g i).1)
  have eq := scaled_balance hp hn l hb
  have z := Finset.sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => (g i).1)
  refine ⟨?_, ?_, ?_⟩
  · have h := nonneg_of_mul_nonneg_left (eq.symm ▸ add_nonneg ge (sub_nonneg.mpr hk) :
        0 ≤ (bits p l - entropy p + Real.logb 2 b) * Real.log 2) h2
    linarith
  · intro e i
    rw [← e, sub_right_comm, sub_self, zero_sub, neg_add_cancel, zero_mul] at eq
    exact (g i).2.mp (z.mp (by linarith) i (mem_univ _))
  · intro he
    have full := (Finset.sum_congr (s₁ := univ) rfl (fun i _ => he i)).trans hn
    rw [z.mpr (fun i _ => (g i).2.mpr (he i)), full, sub_self, add_zero] at eq
    have h := (mul_eq_zero.mp eq).resolve_right h2.ne'
    linarith

theorem entropy_lower_rigid (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) (hk : Kraft l) :
    entropy p ≤ bits p l ∧ (entropy p = bits p l ↔ ∀ i, mass (l i) = p i) := by
  simpa [Real.logb] using scaled_entropy_rigid (l := l) hp hn (b := 1) zero_lt_one
    (by simpa only [div_one] using (show ∑ i, mass (l i) ≤ 1 from hk))

/-- Even a tie with the complete dyadic book fixes every length, with no length cap. -/
theorem dyadic_lengths_unique (l : X → ℕ) (full : ∑ i, mass (l i) = 1) :
    entropy (dyad l) = bits (dyad l) l ∧
    ∀ k, Kraft k → bits (dyad l) k ≤ bits (dyad l) l → k = l := by
  have hp : ∀ i, 0 < dyad l i := fun i => mass_pos (l i)
  have tight := (entropy_lower_rigid (l := l) hp full full.le).2.mpr (fun _ => rfl)
  refine ⟨tight, ?_⟩
  intro k hk he
  have h := entropy_lower_rigid hp full hk
  rw [← tight] at he
  exact funext (fun i => mass_injective (h.2.mp (le_antisymm h.1 he) i))

omit [Fintype X] in
theorem shannon_mass_le (hp : ∀ i, 0 < p i) (i : X) : mass (shannon p i) ≤ p i := by
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr (hp i))).mp
    (Nat.le_ceil (Real.logb 2 (p i)⁻¹))
  rw [Real.rpow_natCast] at h
  simpa only [one_div, inv_inv, mass, shannon] using one_div_le_one_div_of_le (inv_pos.mpr (hp i)) h

theorem shannon_upper_lt_h_plus_1 (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) :
    Kraft (shannon p) ∧ bits p (shannon p) < entropy p + 1 := by
  refine ⟨(sum_le_sum (s := univ) (fun i _ => shannon_mass_le hp i)).trans hn.le, ?_⟩
  have ne : (univ : Finset X).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e, sum_empty] at hn
    exact zero_ne_one hn
  have hi (i : X) : p i * shannon p i < p i * Real.logb 2 (p i)⁻¹ + p i := by
    have small := (single_le_sum (f := p) (fun j _ => (hp j).le) (mem_univ i)).trans hn.le
    have nn := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ((one_le_inv₀ (hp i)).mpr small)
    simpa only [shannon, mul_add, mul_one] using mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one nn) (hp i)
  have h := sum_lt_sum_of_nonempty ne (fun i _ => hi i)
  rw [sum_add_distrib, hn] at h
  exact h
end Source

/-! ## Word-level necessity and sufficiency -/

/-- Index-sensitive prefix property. Distinct services cannot use the same word. -/
def PrefixBook (w : X → List Bool) : Prop := ∀ i j, w i <+: w j → i = j

theorem PrefixBook.injective {w : X → List Bool} (h : PrefixBook w) : Function.Injective w := by
  intro i j e
  apply h i j
  rw [e]

theorem PrefixBook.range_free {w : X → List Bool} (h : PrefixBook w) :
    IsPrefixFree (Set.range w) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ he
  exact congrArg w (h i j he)

section Binary
variable [Fintype X] {w : X → List Bool}

private theorem word_sum (hi : Function.Injective w) :
    (∑ i, mass (w i).length) =
      ∑ u ∈ univ.image w, (1 / (Fintype.card Bool : ℝ)) ^ u.length := by
  rw [sum_image hi.injOn]
  simp [mass, one_div, inv_pow]

/-- McMillan for a labelled binary stream code. Set-level decoding alone
would forget repeated labels, so injectivity is explicit. -/
theorem kraft_mcmillan (hi : Function.Injective w)
    (hu : IsUniquelyDecodable (Set.range w)) : Kraft (fun i => (w i).length) := by
  unfold Kraft
  rw [word_sum hi]
  have h : IsUniquelyDecodable (↑(univ.image w) : Set (List Bool)) := by simpa using hu
  exact h.finsetSum_one_div_card_pow_length_le_one

theorem prefix_kraft (h : PrefixBook w) : Kraft (fun i => (w i).length) := by
  unfold Kraft
  rw [word_sum h.injective]
  have hf : IsPrefixFree (↑(univ.image w) : Set (List Bool)) := by simpa using h.range_free
  exact hf.finsetSum_one_div_card_pow_length_le_one

theorem stream_entropy_floor {p : X → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (hi : Function.Injective w) (hu : IsUniquelyDecodable (Set.range w)) :
    entropy p ≤ bits p (fun i => (w i).length) :=
  (entropy_lower_rigid hp hn (kraft_mcmillan hi hu)).1
/-- Plug in the anchored service separation proof from the fixed-width model.
A below-entropy stream table must misread a service for every decoder, even
when duplicate word assignments were allowed in the initial table. -/
theorem anchored_service_converse {S : Type*} {p : X → ℝ}
    (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (service : X → S) (separates : Function.Injective service)
    (hu : IsUniquelyDecodable (Set.range w))
    (cheap : bits p (fun i => (w i).length) < entropy p) (readback : List Bool → S) :
    ∃ i, readback (w i) ≠ service i := by
  by_contra! good
  have hi : Function.Injective w := by
    intro i j e
    apply separates
    rw [← good i, e, good j]
  exact cheap.not_ge (stream_entropy_floor hp hn hi hu)

end Binary

private def level (n : ℕ) : Finset (List Bool) :=
  (univ : Finset (Fin n → Bool)).image List.ofFn

private theorem level_card (n : ℕ) : (level n).card = 2 ^ n := by
  rw [level, card_image_of_injective _ List.ofFn_injective, card_univ, Fintype.card_pi_const]
  simp

private theorem mem_level (u : List Bool) (n : ℕ) : u ∈ level n ↔ u.length = n := by
  constructor
  · intro h
    obtain ⟨f, _, rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  · rintro rfl
    exact mem_image.mpr ⟨u.get, mem_univ _, List.ofFn_get u⟩

/-- The old words can exclude at most the sum of their extension counts. -/
private theorem fresh_word (s : Finset X) (l : X → ℕ) (w : X → List Bool) (n : ℕ)
    (len : ∀ i ∈ s, (w i).length = l i) (top : ∀ i ∈ s, l i ≤ n)
    (room : ∑ i ∈ s, mass (l i) < 1) :
    ∃ u : List Bool, u.length = n ∧ ∀ i ∈ s, ¬ w i <+: u := by
  let ext := fun i => (level (n - l i)).image (fun v => w i ++ v)
  have cap : (s.biUnion ext).card ≤ ∑ i ∈ s, 2 ^ (n - l i) := by
    apply card_biUnion_le.trans
    exact sum_le_sum (fun i _ => card_image_le.trans_eq (level_card _))
  have space : (∑ i ∈ s, 2 ^ (n - l i) : ℕ) < 2 ^ n := by
    have eq : (∑ i ∈ s, (2 : ℝ) ^ (n - l i)) = (∑ i ∈ s, mass (l i)) * 2 ^ n := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [pow_sub₀ _ (by norm_num) (top i hi), mass, mul_comm]
    have lt : (∑ i ∈ s, (2 : ℝ) ^ (n - l i)) < 2 ^ n := by
      rw [eq]
      exact (mul_lt_mul_of_pos_right room (by positivity : 0 < (2 : ℝ) ^ n)).trans_eq (one_mul _)
    exact_mod_cast lt
  have diff : ¬ level n ⊆ s.biUnion ext := by
    intro h
    exact (cap.trans_lt space).not_ge ((level_card n).symm.trans_le (card_le_card h))
  obtain ⟨u, hu, fresh⟩ := Finset.not_subset.mp diff
  have size := (mem_level u n).mp hu
  refine ⟨u, size, ?_⟩
  rintro i hi ⟨v, rfl⟩
  apply fresh
  apply mem_biUnion.mpr
  refine ⟨i, hi, mem_image.mpr ⟨v, (mem_level v _).mpr ?_, rfl⟩⟩
  rw [List.length_append, len i hi] at size
  omega

private theorem realize_on (l : X → ℕ) (s : Finset X) (h : ∑ i ∈ s, mass (l i) ≤ 1) :
    ∃ w : X → List Bool, (∀ i ∈ s, (w i).length = l i) ∧
      ∀ i ∈ s, ∀ j ∈ s, w i <+: w j → i = j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => [], by simp⟩
    obtain ⟨a, ha, top⟩ := s.exists_max_image l ne
    have room : ∑ i ∈ s.erase a, mass (l i) < 1 := by
      have eq := sum_erase_add _ (fun i => mass (l i)) ha
      linarith [mass_pos (l a)]
    obtain ⟨w, len, free⟩ := ih _ (erase_ssubset ha) room.le
    obtain ⟨u, hu, fresh⟩ := fresh_word _ l w (l a) len
      (fun i hi => top i (mem_of_mem_erase hi)) room
    refine ⟨fun i => if i = a then u else w i, ?_, ?_⟩
    · intro i hi
      by_cases e : i = a
      · subst i
        simpa using hu
      · simpa [e] using len i (mem_erase.mpr ⟨e, hi⟩)
    · intro i hi j hj he
      by_cases ei : i = a
      · subst i
        by_cases ej : j = a
        · exact ej.symm
        simp [ej] at he
        have hj' := mem_erase.mpr ⟨ej, hj⟩
        have e := he.eq_of_length_le (by rw [hu, len j hj']; exact top j hj)
        exact (fresh j hj' ⟨[], by simp [e]⟩).elim
      simp [ei] at he
      have hi' := mem_erase.mpr ⟨ei, hi⟩
      by_cases ej : j = a
      · simp [ej] at he
        exact (fresh i hi' he).elim
      simp [ej] at he
      exact free i hi' j (mem_erase.mpr ⟨ej, hj⟩) he

/-- Exact length feasibility for framed binary prefix books. -/
theorem kraft_iff_prefix [Fintype X] (l : X → ℕ) :
    Kraft l ↔ ∃ w : X → List Bool, PrefixBook w ∧ ∀ i, (w i).length = l i := by
  constructor
  · intro h
    obtain ⟨w, len, free⟩ := realize_on l univ h
    exact ⟨w, fun i j => free i (mem_univ _) j (mem_univ _), fun i => len i (mem_univ _)⟩
  · rintro ⟨w, free, len⟩
    exact (funext len : (fun i => (w i).length) = l) ▸ prefix_kraft free

theorem shannon_prefix_exists [Fintype X] {p : X → ℝ}
    (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) :
    ∃ w : X → List Bool, PrefixBook w ∧ (∀ i, (w i).length = shannon p i) ∧
      bits p (fun i => (w i).length) < entropy p + 1 := by
  obtain ⟨hk, hlt⟩ := shannon_upper_lt_h_plus_1 hp hn
  obtain ⟨w, hw, len⟩ := (kraft_iff_prefix _).mp hk
  exact ⟨w, hw, len, by rwa [show (fun i => (w i).length) = shannon p from funext len]⟩

/-! ## Worst-case distortion -/

section Distortion
variable [Fintype X] [Fintype M] {p : X → ℝ} {l : M → ℕ} {B : ℕ}
open scoped Classical

/-- A message can be charged once per preimage after dividing its mass by B. -/
theorem fiber_kraft (enc : X → M) (hb : 0 < B) (hk : Kraft l)
    (cap : ∀ m, (univ.filter (fun i => enc i = m)).card ≤ B) :
    ∑ i, mass (l (enc i)) / (B : ℝ) ≤ 1 := by
  have pos : (0 : ℝ) < B := by exact_mod_cast hb
  rw [← Finset.sum_fiberwise' univ enc (fun m => mass (l m) / (B : ℝ))]
  apply le_trans _ hk
  apply sum_le_sum
  intro m _
  rw [sum_const, nsmul_eq_mul]
  have upper : ((univ.filter (fun i => enc i = m)).card : ℝ) ≤ B := by exact_mod_cast cap m
  calc
    _ ≤ (B : ℝ) * (mass (l m) / B) :=
      mul_le_mul_of_nonneg_right upper (div_pos (mass_pos _) pos).le
    _ = mass (l m) := by field_simp

theorem bounded_fiber_entropy_rigid (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (enc : X → M) (hb : 0 < B) (hk : Kraft l)
    (cap : ∀ m, (univ.filter (fun i => enc i = m)).card ≤ B) :
    entropy p - Real.logb 2 B ≤ bits p (l ∘ enc) ∧
    (entropy p - Real.logb 2 B = bits p (l ∘ enc) ↔
      ∀ i, mass (l (enc i)) / (B : ℝ) = p i) :=
  scaled_entropy_rigid hp hn (by exact_mod_cast hb) (fiber_kraft enc hb hk cap)

variable {Y : Type*} [PseudoMetricSpace Y] {ρ : ℝ}

/-- Count indices in a closed reconstruction ball. Locations need not be distinct. -/
def covered (x : X → Y) (ρ : ℝ) (y : Y) : Finset X :=
  univ.filter (fun i => dist (x i) y ≤ ρ)

omit [Fintype M] in
theorem metric_fiber_cap (x : X → Y) (enc : X → M) (dec : M → Y)
    (ok : ∀ i, dist (x i) (dec (enc i)) ≤ ρ)
    (balls : ∀ m, (covered x ρ (dec m)).card ≤ B) (m : M) :
    (univ.filter (fun i => enc i = m)).card ≤ B := by
  apply le_trans _ (balls m)
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, by rw [← (mem_filter.mp hi).2]; exact ok i⟩

/-- A cap only at decoder outputs suffices. The encoder may merge source points. -/
theorem metric_separation_rate_distortion_floor (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (x : X → Y) (enc : X → M) (dec : M → Y) (hb : 0 < B) (hk : Kraft l)
    (ok : ∀ i, dist (x i) (dec (enc i)) ≤ ρ)
    (balls : ∀ m, (covered x ρ (dec m)).card ≤ B) :
    entropy p - Real.logb 2 B ≤ bits p (l ∘ enc) :=
  (bounded_fiber_entropy_rigid hp hn enc hb hk (metric_fiber_cap x enc dec ok balls)).1

omit [Fintype M] in
theorem separated_ball_cap (x : X → Y)
    (sep : ∀ i j, i ≠ j → 2 * ρ < dist (x i) (x j)) (y : Y) :
    (covered x ρ y).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra ne
  have h₁ : dist (x i) y ≤ ρ := (mem_filter.mp hi).2
  have h₂ : dist (x j) y ≤ ρ := (mem_filter.mp hj).2
  linarith [sep i j ne, dist_triangle_right (x i) (x j) y]

theorem strict_separation_entropy_floor (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    (x : X → Y) (enc : X → M) (dec : M → Y) (hk : Kraft l)
    (ok : ∀ i, dist (x i) (dec (enc i)) ≤ ρ)
    (sep : ∀ i j, i ≠ j → 2 * ρ < dist (x i) (x j)) :
    entropy p ≤ bits p (l ∘ enc) := by
  simpa [Real.logb] using metric_separation_rate_distortion_floor hp hn x enc dec
    (B := 1) (by decide) hk ok (fun m => separated_ball_cap x sep (dec m))

end Distortion

/-- Both words of a two-symbol Kraft book cost at least one bit. -/
theorem binary_minimum {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {l : Fin 2 → ℕ} (hk : Kraft l) : 1 ≤ bits p l := by
  have h : mass (l 0) + mass (l 1) ≤ 1 := by simpa [Kraft, Fin.sum_univ_two] using hk
  have lower (i : Fin 2) : 1 ≤ l i := by
    by_contra! hi
    have e : mass (l i) = 1 := by rw [show l i = 0 by omega]; simp [mass]
    fin_cases i <;> simp at e <;> linarith [mass_pos (l 0), mass_pos (l 1)]
  rw [← hn]
  apply sum_le_sum
  intro i _
  exact le_mul_of_one_le_right (hp i).le (by exact_mod_cast lower i)

/-- No smaller universal additive constant works, even optimizing over all
lengths for positive two-symbol sources. The endpoint is used only as a limit. -/
theorem one_bit_redundancy_sharp {c : ℝ} (hc : c < 1) :
    ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      ∀ l, Kraft l → entropy p + c < bits p l := by
  let H := fun t : ℝ => entropy (![t, 1 - t] : Fin 2 → ℝ)
  have cont : Continuous H := by
    have formula : H = fun t : ℝ =>
        -(t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2 := by
      funext t
      simp [H, entropy, Fin.sum_univ_two, Real.logb]
      ring
    rw [formula]
    exact (Real.continuous_mul_log.add (Real.continuous_mul_log.comp
      (continuous_const.sub continuous_id))).neg.div_const _
  obtain ⟨δ, hδ, close⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := 0))
    (1 - c) (by linarith)
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hδ (by norm_num : (0 : ℝ) < 1))
  have near := close (x := t) (by simpa [Real.dist_eq, abs_of_pos ht] using (lt_min_iff.mp ht').1)
  have zero : H 0 = 0 := by simp [H, entropy, Fin.sum_univ_two, Real.logb]
  rw [Real.dist_eq, zero, sub_zero, abs_lt] at near
  have hp : ∀ i, 0 < (![t, 1 - t] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · exact ht
    · exact sub_pos.mpr (lt_min_iff.mp ht').2
  have hn : ∑ i, (![t, 1 - t] : Fin 2 → ℝ) i = 1 := by simp [Fin.sum_univ_two]
  refine ⟨_, hp, hn, fun l hk => lt_of_lt_of_le ?_ (binary_minimum hp hn hk)⟩
  change H t + c < 1
  linarith [near.2]

/-! ## Exact witnesses and obstructions -/

def threeWords : Fin 3 → List Bool := ![[false], [true, false], [true, true]]

def fourWords : Fin 4 → List Bool :=
  ![[false], [true, false], [true, true, false], [true, true, true]]

theorem three_service_witness :
    PrefixBook threeWords ∧ (∀ i, (threeWords i).length = ![1, 2, 2] i) ∧
    entropy (dyad (![1, 2, 2] : Fin 3 → ℕ)) = 3 / 2 ∧
    bits (dyad (![1, 2, 2] : Fin 3 → ℕ)) ![1, 2, 2] = 3 / 2 := by
  refine ⟨by unfold PrefixBook threeWords; decide, by decide, ?_⟩
  rw [(dyadic_lengths_unique ![1, 2, 2] (by norm_num [Fin.sum_univ_succ, mass])).1]
  norm_num [bits, dyad, mass, Fin.sum_univ_succ]

theorem four_service_witness :
    PrefixBook fourWords ∧ (∀ i, (fourWords i).length = ![1, 2, 3, 3] i) ∧
    entropy (dyad (![1, 2, 3, 3] : Fin 4 → ℕ)) = 7 / 4 ∧
    bits (dyad (![1, 2, 3, 3] : Fin 4 → ℕ)) ![1, 2, 3, 3] = 7 / 4 := by
  refine ⟨by unfold PrefixBook fourWords; decide, by decide, ?_⟩
  rw [(dyadic_lengths_unique ![1, 2, 3, 3] (by norm_num [Fin.sum_univ_succ, mass])).1]
  norm_num [bits, dyad, mass, Fin.sum_univ_succ]

/-- Shortening 10 to 1 would beat entropy. No prefix assignment has these lengths. -/
theorem kraft_violation_countermodel :
    let p := dyad (![1, 2, 2] : Fin 3 → ℕ)
    let l := (![1, 1, 2] : Fin 3 → ℕ)
    (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧ (∑ i, mass (l i)) = 5 / 4 ∧
    ¬ Kraft l ∧ bits p l = 5 / 4 ∧ bits p l < entropy p ∧
    ¬ ∃ w : Fin 3 → List Bool, PrefixBook w ∧ ∀ i, (w i).length = l i := by
  dsimp only
  rw [← kraft_iff_prefix, three_service_witness.2.2.1]
  refine ⟨fun i => mass_pos _, ?_⟩
  norm_num [bits, Kraft, dyad, mass, Fin.sum_univ_succ]

def sites : Fin 4 → ℝ := ![0, 2, 6, 8]
def pairIndex : Fin 4 → Fin 2 := ![0, 0, 1, 1]
def centers : Fin 2 → ℝ := ![1, 7]

/-- The cap holds even if the reproduction alphabet includes the entire real line. -/
theorem two_per_ball (y : ℝ) : (covered sites 1 y).card ≤ 2 := by
  by_cases h : y ≤ 4
  · have sub : covered sites 1 y ⊆ ({0, 1} : Finset (Fin 4)) := by
      intro i hi
      have hd : dist (sites i) y ≤ 1 := (mem_filter.mp hi).2
      fin_cases i <;> norm_num [sites, Real.dist_eq, abs_le] at hd ⊢ <;> linarith
    exact (card_le_card sub).trans (by decide)
  · have sub : covered sites 1 y ⊆ ({2, 3} : Finset (Fin 4)) := by
      intro i hi
      have hd : dist (sites i) y ≤ 1 := (mem_filter.mp hi).2
      fin_cases i <;> norm_num [sites, Real.dist_eq, abs_le] at hd ⊢ <;> linarith
    exact (card_le_card sub).trans (by decide)

/-- Uniform pairs attain the one-bit discount with a real metric and closed balls.
The non-strict separation hypothesis would give the wrong lossless conclusion. -/
theorem metric_sharpness_witness :
    let p := fun _ : Fin 4 => (1 / 4 : ℝ)
    let l := fun _ : Fin 2 => 1
    (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧ Kraft l ∧
    (∀ i, dist (sites i) (centers (pairIndex i)) ≤ 1) ∧
    (∀ y, (covered sites 1 y).card ≤ 2) ∧
    (∀ i j, i ≠ j → 2 ≤ dist (sites i) (sites j)) ∧
    entropy p = 2 ∧ bits p (l ∘ pairIndex) = 1 ∧
    entropy p - Real.logb 2 2 = bits p (l ∘ pairIndex) ∧ bits p (l ∘ pairIndex) < entropy p := by
  intro p l
  have hp : ∀ i, 0 < p i := by intro i; norm_num [p]
  have hn : ∑ i, p i = 1 := by norm_num [p, Fin.sum_univ_succ]
  have hk : Kraft l := by norm_num [Kraft, l, mass, Fin.sum_univ_succ]
  have ok : ∀ i, dist (sites i) (centers (pairIndex i)) ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [sites, centers, pairIndex, Real.dist_eq]
  have sep : ∀ i j, i ≠ j → 2 ≤ dist (sites i) (sites j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [sites, Real.dist_eq]
  have tight := (bounded_fiber_entropy_rigid hp hn pairIndex (B := 2) (by decide) hk
    (metric_fiber_cap sites pairIndex centers ok (fun m => two_per_ball (centers m)))).2.mpr
      (by intro i; norm_num [l, mass, p])
  norm_num only [Nat.cast_ofNat] at tight
  have cost : bits p (l ∘ pairIndex) = 1 := by norm_num [bits, p, l, Fin.sum_univ_succ]
  have log₂ : Real.logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  refine ⟨hp, hn, hk, ok, two_per_ball, sep, ?_, cost, tight, ?_⟩ <;> linarith

end Jubilee.V8M34
end

#print axioms Jubilee.V8M34.mass_pos
#print axioms Jubilee.V8M34.mass_injective
#print axioms Jubilee.V8M34.gap_rigid
#print axioms Jubilee.V8M34.symbol_balance
#print axioms Jubilee.V8M34.scaled_balance
#print axioms Jubilee.V8M34.kraft_gibbs_identity_exact
#print axioms Jubilee.V8M34.scaled_entropy_rigid
#print axioms Jubilee.V8M34.entropy_lower_rigid
#print axioms Jubilee.V8M34.dyadic_lengths_unique
#print axioms Jubilee.V8M34.shannon_mass_le
#print axioms Jubilee.V8M34.shannon_upper_lt_h_plus_1
#print axioms Jubilee.V8M34.PrefixBook.injective
#print axioms Jubilee.V8M34.PrefixBook.range_free
#print axioms Jubilee.V8M34.word_sum
#print axioms Jubilee.V8M34.kraft_mcmillan
#print axioms Jubilee.V8M34.prefix_kraft
#print axioms Jubilee.V8M34.stream_entropy_floor
#print axioms Jubilee.V8M34.anchored_service_converse
#print axioms Jubilee.V8M34.level_card
#print axioms Jubilee.V8M34.mem_level
#print axioms Jubilee.V8M34.fresh_word
#print axioms Jubilee.V8M34.realize_on
#print axioms Jubilee.V8M34.kraft_iff_prefix
#print axioms Jubilee.V8M34.shannon_prefix_exists
#print axioms Jubilee.V8M34.fiber_kraft
#print axioms Jubilee.V8M34.bounded_fiber_entropy_rigid
#print axioms Jubilee.V8M34.metric_fiber_cap
#print axioms Jubilee.V8M34.metric_separation_rate_distortion_floor
#print axioms Jubilee.V8M34.separated_ball_cap
#print axioms Jubilee.V8M34.strict_separation_entropy_floor
#print axioms Jubilee.V8M34.binary_minimum
#print axioms Jubilee.V8M34.one_bit_redundancy_sharp
#print axioms Jubilee.V8M34.three_service_witness
#print axioms Jubilee.V8M34.four_service_witness
#print axioms Jubilee.V8M34.kraft_violation_countermodel
#print axioms Jubilee.V8M34.two_per_ball
#print axioms Jubilee.V8M34.metric_sharpness_witness
