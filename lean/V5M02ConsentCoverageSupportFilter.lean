import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! V5-M02. Fixed public coverage graph, partition quotas, and support restriction. -/
namespace JubileeV5.M02

open Finset
noncomputable section

variable {D J Q C : Type} [DecidableEq D]

/- One edge per unresolved recipient/concept pair. Counts include duplicates across
   distinct donors, but the objective pays at most once per pair. -/
def unitHit (n : ℕ) : ℝ := if 0 < n then 1 else 0

def mass (qs : Finset Q) (w : Q → ℕ) (edge : Q → Finset D)
    (f : ℕ → ℝ) (s : Finset D) : ℝ :=
  ∑ q ∈ qs, (w q : ℝ) * f (edge q ∩ s).card

abbrev cover (qs : Finset Q) (w : Q → ℕ) (edge : Q → Finset D) :=
  mass qs w edge unitHit

def tau [DecidableEq C] (own need : J → Finset C)
    (w : (Σ _ : J, C) → ℕ) (edge : (Σ _ : J, C) → Finset D)
    (s : Finset D) (j : J) : ℝ :=
  ∑ c ∈ need j \ own j, (w ⟨j,c⟩ : ℝ) * unitHit (edge ⟨j,c⟩ ∩ s).card

theorem total_transfer [DecidableEq C] (js : Finset J) (own need : J → Finset C)
    (w : (Σ _ : J, C) → ℕ) (edge : (Σ _ : J, C) → Finset D) (s : Finset D) :
    ∑ j ∈ js, tau own need w edge s j =
      cover (js.sigma (fun j => need j \ own j)) w edge s := by
  unfold cover mass
  rw [sum_sigma]
  rfl

theorem coverage_mono (qs : Finset Q) (w : Q → ℕ) (edge : Q → Finset D)
    {s t : Finset D} (h : s ⊆ t) : cover qs w edge s ≤ cover qs w edge t := by
  apply sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hle := card_le_card (inter_subset_inter (Subset.refl (edge q)) h)
  unfold unitHit
  split_ifs <;> norm_num1; omega

theorem coverage_submodular (qs : Finset Q) (w : Q → ℕ) (edge : Q → Finset D)
    (s t : Finset D) :
    cover qs w edge (s ∪ t) + cover qs w edge (s ∩ t) ≤
      cover qs w edge s + cover qs w edge t := by
  unfold cover mass
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hu : (edge q ∩ (s ∪ t)).Nonempty ↔
      (edge q ∩ s).Nonempty ∨ (edge q ∩ t).Nonempty := by
    simp only [Finset.Nonempty, mem_inter, mem_union]
    grind
  have hi : (edge q ∩ (s ∩ t)).Nonempty →
      (edge q ∩ s).Nonempty ∧ (edge q ∩ t).Nonempty := by
    simp only [Finset.Nonempty, mem_inter]
    grind
  simp only [unitHit, card_pos]
  split_ifs <;> norm_num1 <;> grind

theorem revocation_tax (qs : Finset Q) (w : Q → ℕ) (edge : Q → Finset D)
    (s r : Finset D) :
    cover qs w edge (s ∪ r) = cover qs w edge s +
      ∑ q ∈ qs, if (edge q ∩ s).card = 0 then
        (w q : ℝ) * unitHit (edge q ∩ r).card else 0 := by
  unfold cover mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  have hu : (edge q ∩ (s ∪ r)).Nonempty ↔
      (edge q ∩ s).Nonempty ∨ (edge q ∩ r).Nonempty := by
    simp only [Finset.Nonempty, mem_inter, mem_union]
    grind
  rw [← card_pos, ← card_pos, ← card_pos] at hu
  unfold unitHit
  split_ifs <;> first | ring1 | omega

/- A fixed-price top-k certificate, separately in every tenant. -/
def Top (owner : D → J) (price : D → ℝ) (s : Finset D) : Prop :=
  ∀ d ∈ s, ∀ b, b ∉ s → owner d = owner b → price b ≤ price d

def Fits [DecidableEq J] (owner : D → J) (cap : J → ℕ) (s : Finset D) : Prop :=
  ∀ j, (s.filter (fun d => owner d = j)).card ≤ cap j

def Full [DecidableEq J] (owner : D → J) (cap : J → ℕ) (s : Finset D) : Prop :=
  ∀ j, (s.filter (fun d => owner d = j)).card = cap j

theorem block_bound (p : D → ℝ) (hp : ∀ d, 0 ≤ p d) {s t : Finset D}
    (size : t.card ≤ s.card)
    (top : ∀ d ∈ s \ t, ∀ b ∈ t \ s, p b ≤ p d) :
    ∑ b ∈ t, p b ≤ ∑ d ∈ s, p d := by
  have hd : (t \ s).card ≤ (s \ t).card := by
    have a := card_sdiff_add_card_inter s t
    have b := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at b
    omega
  have h : ∑ b ∈ t \ s, p b ≤ ∑ d ∈ s \ t, p d := by
    by_cases ne : (t \ s).Nonempty
    · obtain ⟨b, hb, high⟩ := exists_max_image _ p ne
      exact (sum_le_card_nsmul _ p _ high).trans
        ((nsmul_le_nsmul_left (hp b) hd).trans
          (card_nsmul_le_sum _ p _ (fun d hx => top d hx b hb)))
    · rw [not_nonempty_iff_eq_empty.mp ne, sum_empty]
      exact sum_nonneg (fun d _ => hp d)
  have a := sum_sdiff (f := p) (inter_subset_left (s₁ := s) (s₂ := t))
  have b := sum_sdiff (f := p) (inter_subset_right (s₁ := s) (s₂ := t))
  have e₁ : s \ (s ∩ t) = s \ t := by ext; simp
  have e₂ : t \ (s ∩ t) = t \ s := by ext; simp
  rw [e₁] at a
  rw [e₂] at b
  exact b.symm.le.trans ((add_le_add_left h _).trans a.le)

theorem partition_bound [DecidableEq J] [Fintype J] {owner : D → J} {cap : J → ℕ}
    {p : D → ℝ} (hp : ∀ d, 0 ≤ p d) {s t : Finset D}
    (hs : Full owner cap s) (ht : Fits owner cap t) (top : Top owner p s) :
    ∑ b ∈ t, p b ≤ ∑ d ∈ s, p d := by
  rw [← sum_fiberwise t owner, ← sum_fiberwise s owner]
  apply sum_le_sum
  intro j _
  apply block_bound p hp ((ht j).trans (hs j).ge)
  intro d hd b hb
  simp only [mem_sdiff, mem_filter] at hd hb
  exact top d hd.1.1 b (fun h => hb.2 ⟨h,hb.1.2⟩) (hd.1.2.trans hb.1.2.symm)

/- The exchange prices are moments of exp(-x), with the first copy indexed 0. -/
def a (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, x ^ n * Real.exp (-x)

theorem a_zero : a 0 = 1 - Real.exp (-1) := by
  simp only [a, pow_zero, one_mul, intervalIntegral.integral_comp_neg Real.exp,
    neg_zero, integral_exp, Real.exp_zero]

theorem a_nonneg (n : ℕ) : 0 ≤ a n := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx
  exact mul_nonneg (pow_nonneg hx.1 _) (Real.exp_pos _).le

theorem a_decreases : Antitone a := by
  apply antitone_nat_of_succ_le
  intro n
  unfold a
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (by fun_prop : Continuous (fun x : ℝ => x ^ (n+1) * Real.exp (-x))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun x : ℝ => x ^ n * Real.exp (-x))).intervalIntegrable _ _
  · intro x hx
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx.1 hx.2 (Nat.le_succ n))
      (Real.exp_pos _).le

theorem a_rec (n : ℕ) : (↑(n+1 : ℕ) : ℝ) * a n = Real.exp (-1) + a (n+1) := by
  have hu : ∀ x ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-x)) x := by
    intro x _
    simpa using ((hasDerivAt_id' x).neg.exp)
  have hv : ∀ x ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun y => y ^ (n+1)) ((↑(n+1 : ℕ) : ℝ) * x ^ n) x := by
    intro x _
    simpa using hasDerivAt_pow (n+1) x
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [one_pow, mul_one, zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero,
    neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at h
  unfold a
  rw [← intervalIntegral.integral_const_mul]
  convert h using 2
  · funext x; ring
  · apply intervalIntegral.integral_congr
    intro x _
    ring

section Prices
variable (qs : Finset Q) (w : Q → ℕ) (edge : Q → Finset D)

def bid (s : Finset D) (d : D) : ℝ :=
  ∑ q ∈ qs, if d ∈ edge q then (w q : ℝ) * a (edge q ∩ s).card else 0

def price (s : Finset D) (d : D) : ℝ := bid qs w edge (s.erase d) d

def potential : Finset D → ℝ := mass qs w edge (fun n => ∑ i ∈ range n, a i)

theorem bid_nonneg (s : Finset D) (d : D) : 0 ≤ bid qs w edge s d := by
  apply sum_nonneg
  intro q _
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (a_nonneg _)
  · exact le_rfl

theorem bid_anti {s t : Finset D} (h : s ⊆ t) (d : D) :
    bid qs w edge t d ≤ bid qs w edge s d := by
  apply sum_le_sum
  intro q _
  split
  · exact mul_le_mul_of_nonneg_left
      (a_decreases (card_le_card (inter_subset_inter (Subset.refl _) h))) (Nat.cast_nonneg _)
  · exact le_rfl

theorem potential_insert (s : Finset D) {d : D} (hd : d ∉ s) :
    potential qs w edge (insert d s) = potential qs w edge s + bid qs w edge s d := by
  unfold potential mass bid
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  dsimp only
  by_cases he : d ∈ edge q
  · rw [inter_insert_of_mem he, card_insert_of_notMem (by simp [hd]),
      sum_range_succ, mul_add, ite_eq_left he]
  · rw [inter_insert_of_notMem he, ite_eq_right he, add_zero]

theorem exchange_rises {s : Finset D} {d b : D} (hd : d ∈ s) (hb : b ∉ s)
    (better : price qs w edge s d < price qs w edge s b) :
    potential qs w edge s < potential qs w edge (insert b (s.erase d)) := by
  have old := potential_insert qs w edge (s.erase d) (notMem_erase d s)
  rw [insert_erase hd] at old
  unfold price at better
  rw [erase_eq_of_notMem hb] at better
  rw [old, potential_insert qs w edge _ (fun h => hb (mem_of_mem_erase h))]
  exact add_lt_add_right (better.trans_le (bid_anti qs w edge (erase_subset _ _) b)) _

theorem exchange_full [DecidableEq J] {owner : D → J} {cap : J → ℕ}
    {s : Finset D} (hs : Full owner cap s) {d b : D} (hd : d ∈ s) (hb : b ∉ s)
    (same : owner d = owner b) : Full owner cap (insert b (s.erase d)) := by
  intro j
  rw [filter_insert, filter_erase, ← hs j]
  by_cases hj : owner b = j
  · rw [ite_eq_left hj, card_insert_of_notMem (by simp [hb])]
    have hm : d ∈ s.filter (fun x => owner x = j) := mem_filter.mpr ⟨hd, same.trans hj⟩
    rw [card_erase_add_one hm]
  · rw [ite_eq_right hj, erase_eq_of_notMem (by simp [same, hj])]

/-- Strict price improvements descend a natural number even at zero-gain ties
    of the original coverage objective. -/
def remaining [Fintype D] (s : Finset D) : ℕ :=
  (univ.filter (fun t : Finset D => potential qs w edge s < potential qs w edge t)).card

theorem exchange_terminates [Fintype D] {s : Finset D} {d b : D} (hd : d ∈ s)
    (hb : b ∉ s) (better : price qs w edge s d < price qs w edge s b) :
    remaining qs w edge (insert b (s.erase d)) < remaining qs w edge s := by
  have rise := exchange_rises qs w edge hd hb better
  apply card_lt_card
  constructor
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _,rise.trans (mem_filter.mp ht).2⟩
  · intro sub
    have bad := sub (mem_filter.mpr ⟨mem_univ _,rise⟩)
    exact lt_irrefl _ (mem_filter.mp bad).2

theorem endpoint_exists [DecidableEq J] [Fintype D] {owner : D → J} {cap : J → ℕ}
    {start : Finset D} (h : Full owner cap start) :
    ∃ s, Full owner cap s ∧ Top owner (price qs w edge s) s := by
  classical
  let family := (univ : Finset (Finset D)).filter (Full owner cap)
  obtain ⟨s,hs,hmax⟩ := exists_max_image family (potential qs w edge)
    ⟨start, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have hf := (mem_filter.mp hs).2
  refine ⟨s,hf,?_⟩
  intro d hd b hb same
  apply le_of_not_gt
  intro hlt
  exact (exchange_rises qs w edge hd hb hlt).not_ge
    (hmax _ (mem_filter.mpr ⟨mem_univ _,exchange_full hf hd hb same⟩))

theorem bids_sum (s t : Finset D) :
    ∑ d ∈ t, bid qs w edge s d =
      ∑ q ∈ qs, (w q : ℝ) * ((edge q ∩ t).card * a (edge q ∩ s).card) := by
  unfold bid
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, inter_comm t]
  ring

theorem prices_sum (s : Finset D) :
    ∑ d ∈ s, price qs w edge s d =
      ∑ q ∈ qs, (w q : ℝ) * ((edge q ∩ s).card * a ((edge q ∩ s).card - 1)) := by
  unfold price bid
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_ite_mem]
  have h : ∀ d ∈ s ∩ edge q, (edge q ∩ s.erase d).card = (edge q ∩ s).card - 1 := by
    intro d hd
    rw [inter_erase, card_erase_of_mem (by rw [inter_comm]; exact hd)]
  rw [sum_congr rfl (fun d hd => congrArg (fun n => (w q : ℝ) * a n) (h d hd)),
    sum_const, nsmul_eq_mul, inter_comm s]
  ring

theorem single_charge (n m : ℕ) :
    (1 - Real.exp (-1)) * unitHit m + (n : ℝ) * a (n-1) ≤
      unitHit n + (m : ℝ) * a n := by
  cases n with
  | zero =>
    simp only [unitHit, lt_self_iff_false, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero,
      zero_add, ← a_zero]
    split
    · rw [mul_one]
      exact le_mul_of_one_le_left (a_nonneg 0) (show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega))
    · simp_all
  | succ n =>
    rw [Nat.succ_sub_one, a_rec, unitHit, unitHit, ite_eq_left (Nat.succ_pos _)]
    have h := a_decreases (Nat.zero_le (n+1))
    rw [a_zero] at h
    split
    · have hle := le_mul_of_one_le_left (a_nonneg (n+1))
        (show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega))
      linarith
    · have he : m = 0 := by omega
      rw [he, Nat.cast_zero]
      linarith

/-- Per-tenant greedy exchange certificate against every under-budget competitor. -/
theorem greedy_ratio [DecidableEq J] [Fintype J] {owner : D → J} {cap : J → ℕ}
    {s t : Finset D} (hs : Full owner cap s) (ht : Fits owner cap t)
    (stop : Top owner (price qs w edge s) s) :
    (1 - 1 / Real.exp 1) * cover qs w edge t ≤ cover qs w edge s := by
  have ledger := partition_bound (fun d => bid_nonneg qs w edge (s.erase d) d) hs ht stop
  have h : ∑ d ∈ t, bid qs w edge s d ≤ ∑ d ∈ s, price qs w edge s d :=
    (sum_le_sum (s := t) (fun d _ => bid_anti qs w edge (erase_subset d s) d)).trans ledger
  rw [bids_sum, prices_sum] at h
  rw [one_div, ← Real.exp_neg]
  refine le_of_add_le_add_right (le_trans ?_ (add_le_add_right h (cover qs w edge s)))
  unfold cover mass
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [mul_left_comm (1 - Real.exp (-1)), ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (single_charge _ _) (Nat.cast_nonneg _)

/-- Disjoint donor groups mean each query has at most one donor. -/
def weight (d : D) : ℝ := ∑ q ∈ qs, if d ∈ edge q then (w q : ℝ) else 0

theorem disjoint_linear (unique : ∀ q ∈ qs, (edge q).card ≤ 1) (s : Finset D) :
    cover qs w edge s = ∑ d ∈ s, weight qs w edge d := by
  unfold weight
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, inter_comm s]
  have hc := (card_le_card (inter_subset_left (s₁ := edge q) (s₂ := s))).trans (unique q hq)
  rcases (show (edge q ∩ s).card = 0 ∨ (edge q ∩ s).card = 1 by omega) with h | h <;>
    simp [unitHit,h]

theorem disjoint_exact [DecidableEq J] [Fintype J] {owner : D → J} {cap : J → ℕ}
    (unique : ∀ q ∈ qs, (edge q).card ≤ 1) {s t : Finset D}
    (hs : Full owner cap s) (ht : Fits owner cap t) (top : Top owner (weight qs w edge) s) :
    cover qs w edge t ≤ cover qs w edge s := by
  rw [disjoint_linear qs w edge unique, disjoint_linear qs w edge unique]
  apply partition_bound _ hs ht top
  intro d
  apply sum_nonneg
  intro q _
  split <;> positivity

end Prices

/- The support builder sees only public training labels. Scores stay fixed.
   The empty candidate set has no winner and is counted as abstention. -/
def support (publicTrain : List ℕ) : Finset ℕ := publicTrain.toFinset

abbrev Wins (pool : Finset ℕ) (score : ℕ → ℤ) (y : ℕ) : Prop :=
  y ∈ pool ∧ ∀ z ∈ pool, score z < score y ∨ (score z = score y ∧ y ≤ z)

theorem winner_unique {pool : Finset ℕ} {score : ℕ → ℤ} {x y : ℕ}
    (hx : Wins pool score x) (hy : Wins pool score y) : x = y := by
  have h := hx.2 y hy.1
  have k := hy.2 x hx.1
  omega

theorem winner_exists {pool : Finset ℕ} (hne : pool.Nonempty) (score : ℕ → ℤ) :
    ∃ y, Wins pool score y := by
  obtain ⟨b,hb,high⟩ := exists_max_image pool score hne
  let tied := pool.filter (fun i => score i = score b)
  have hn : tied.Nonempty := ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
  have hm := mem_filter.mp (min'_mem tied hn)
  refine ⟨tied.min' hn, hm.1, ?_⟩
  intro z hz
  rw [hm.2]
  rcases (high z hz).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, min'_le _ z (mem_filter.mpr ⟨hz,h⟩)⟩

theorem preserve {pool : Finset ℕ} {score : ℕ → ℤ} {y : ℕ} {train : List ℕ}
    (hit : Wins pool score y) (present : y ∈ support train) :
    Wins (pool ∩ support train) score y :=
  ⟨mem_inter.mpr ⟨hit.1,present⟩,fun z hz => hit.2 z (mem_inter.mp hz).1⟩

structure Event where
  pool : Finset ℕ
  score : ℕ → ℤ
  train : List ℕ
  truth : ℕ
  wt : ℕ

def missed (e : Event) : ℕ := if e.truth ∈ support e.train then 0 else e.wt
def raw (e : Event) : ℕ := if Wins e.pool e.score e.truth then e.wt else 0
def gated (e : Event) : ℕ :=
  if Wins (e.pool ∩ support e.train) e.score e.truth then e.wt else 0
def lost (e : Event) : ℕ := raw e - gated e
def slack (e : Event) : ℕ :=
  if e.truth ∉ support e.train ∧ ¬ Wins e.pool e.score e.truth then e.wt else 0

theorem loss_identity (e : Event) : lost e + slack e = missed e := by
  have h := @preserve e.pool e.score e.truth e.train
  have k : Wins (e.pool ∩ support e.train) e.score e.truth → e.truth ∈ support e.train :=
    fun g => (mem_inter.mp g.1).2
  unfold lost raw gated slack missed
  split_ifs <;> first | omega | tauto

theorem panel_bound (panel : Finset Q) (ev : Q → Event) :
    (∑ i ∈ panel, raw (ev i)) ≤ (∑ i ∈ panel, gated (ev i)) + (∑ i ∈ panel, missed (ev i)) ∧
    (∑ i ∈ panel, lost (ev i)) ≤ (∑ i ∈ panel, missed (ev i)) ∧
    ((∑ i ∈ panel, lost (ev i)) < (∑ i ∈ panel, missed (ev i)) ↔
      0 < ∑ i ∈ panel, slack (ev i)) := by
  have e : (∑ i ∈ panel, lost (ev i)) + (∑ i ∈ panel, slack (ev i)) =
      ∑ i ∈ panel, missed (ev i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => loss_identity _)
  refine ⟨?_, by omega, by omega⟩
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := loss_identity (ev i)
  unfold lost at h
  omega

def rescued (e : Event) : ℕ := gated e - raw e

theorem net_accounting (panel : Finset Q) (ev : Q → Event) :
    (∑ i ∈ panel, raw (ev i)) + (∑ i ∈ panel, (slack (ev i) + rescued (ev i))) =
      (∑ i ∈ panel, gated (ev i)) + (∑ i ∈ panel, missed (ev i)) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := loss_identity (ev i)
  unfold lost at h
  unfold rescued
  omega

theorem strict_iff (panel : Finset Q) (ev : Q → Event) :
    (∑ i ∈ panel, raw (ev i)) < (∑ i ∈ panel, gated (ev i)) + (∑ i ∈ panel, missed (ev i)) ↔
      0 < ∑ i ∈ panel, (slack (ev i) + rescued (ev i)) := by
  rw [← net_accounting]
  omega

/- Two active quotas, one duplicated concept and one alternative.
   With ascending IDs, naive feasible greedy selects 0 then 2. -/
def tenant (i : Fin 4) : Bool := decide (2 ≤ i.val)
def target : Finset (Fin 4) := {1,2}
def naive : Finset (Fin 4) := {0,2}
def graph (q : Bool) : Finset (Fin 4) := if q then {1} else {0,2}
def separate (q : Bool) : Finset (Fin 4) := if q then {1} else {2}
def panelQ : Finset Bool := {true,false}
def tieRow : Event := ⟨{0,1,2,3}, fun _ => 8, [0,1,2], 0, 3⟩
def missRow : Event := ⟨{0,1,2,3}, fun i => if i = 3 then 9 else 8, [0,1,2], 3, 1⟩

theorem jointly_realized :
    Full tenant (fun _ => 1) target ∧ Fits tenant (fun _ => 1) naive ∧
    Top tenant (price panelQ (fun _ => 1) graph target) target ∧
    cover panelQ (fun _ => 1) graph naive = 1 ∧
    cover panelQ (fun _ => 1) graph target = 2 ∧
    (∀ q ∈ panelQ, (separate q).card ≤ 1) ∧
    Top tenant (weight panelQ (fun _ => 1) separate) target ∧
    Wins tieRow.pool tieRow.score tieRow.truth ∧ tieRow.truth ∈ support tieRow.train ∧
    raw tieRow = 3 ∧ gated tieRow = 3 ∧ raw missRow = 1 ∧ gated missRow = 0 ∧
    lost missRow = missed missRow ∧ missed missRow = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j; cases j <;> decide
  · intro j; cases j <;> decide
  · intro d hd b hb same
    have ha := a_decreases (show 0 ≤ (1:ℕ) by decide)
    have hn := a_nonneg 0
    fin_cases d <;> fin_cases b <;>
      simp_all [target,tenant,price,bid,panelQ,graph]
  · norm_num [cover,mass,naive,graph,panelQ,unitHit]; decide
  · norm_num [cover,mass,target,graph,panelQ,unitHit]
    exact_mod_cast (by decide : (panelQ.filter (fun x => (graph x ∩ target).Nonempty)).card = 2)
  · intro q _; cases q <;> decide
  · intro d hd b hb same
    fin_cases d <;> fin_cases b <;>
      norm_num [target,tenant,weight,panelQ,separate] at * <;> decide
  · decide

theorem ordinary_failure :
    (∀ i : Fin 4, cover panelQ (fun _ => 1) graph {i} ≤
      cover panelQ (fun _ => 1) graph {0}) ∧
    (∀ i : Fin 4, tenant i = true → cover panelQ (fun _ => 1) graph {0,i} ≤
      cover panelQ (fun _ => 1) graph naive) ∧
    cover panelQ (fun _ => 1) graph naive <
      (1 - 1 / Real.exp 1) * cover panelQ (fun _ => 1) graph target := by
  refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [cover,mass,graph,panelQ,unitHit] <;> decide
  · intro i hi
    fin_cases i <;> norm_num [tenant,cover,mass,graph,panelQ,naive,unitHit] at *; decide
  · rw [jointly_realized.2.2.2.1, jointly_realized.2.2.2.2.1]
    have he : 2 < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)]
    have hi : 1 / Real.exp 1 < (1:ℝ) / 2 := one_div_lt_one_div_of_lt (by norm_num) he
    linarith

end
end JubileeV5.M02

#print axioms JubileeV5.M02.total_transfer
#print axioms JubileeV5.M02.coverage_mono
#print axioms JubileeV5.M02.coverage_submodular
#print axioms JubileeV5.M02.revocation_tax
#print axioms JubileeV5.M02.block_bound
#print axioms JubileeV5.M02.partition_bound
#print axioms JubileeV5.M02.a_zero
#print axioms JubileeV5.M02.a_nonneg
#print axioms JubileeV5.M02.a_decreases
#print axioms JubileeV5.M02.a_rec
#print axioms JubileeV5.M02.bid_nonneg
#print axioms JubileeV5.M02.bid_anti
#print axioms JubileeV5.M02.potential_insert
#print axioms JubileeV5.M02.exchange_rises
#print axioms JubileeV5.M02.exchange_full
#print axioms JubileeV5.M02.exchange_terminates
#print axioms JubileeV5.M02.endpoint_exists
#print axioms JubileeV5.M02.bids_sum
#print axioms JubileeV5.M02.prices_sum
#print axioms JubileeV5.M02.single_charge
#print axioms JubileeV5.M02.greedy_ratio
#print axioms JubileeV5.M02.disjoint_linear
#print axioms JubileeV5.M02.disjoint_exact
#print axioms JubileeV5.M02.winner_unique
#print axioms JubileeV5.M02.winner_exists
#print axioms JubileeV5.M02.preserve
#print axioms JubileeV5.M02.loss_identity
#print axioms JubileeV5.M02.panel_bound
#print axioms JubileeV5.M02.net_accounting
#print axioms JubileeV5.M02.strict_iff
#print axioms JubileeV5.M02.jointly_realized
#print axioms JubileeV5.M02.ordinary_failure
