import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open Finset Filter Topology
noncomputable section
namespace Jubilee
set_option maxHeartbeats 1600000
set_option linter.style.longLine false


section Passive
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

def dot (p f : Fin n → K) : K := ∑ i, p i * f i
def box (f : Fin n → K) := ∀ i, 0 ≤ f i ∧ f i ≤ 1
def dual (p q : Fin n → K) (r l : K) := l*r - ∑ i, max (l*p i-q i) 0

theorem weakDual (p q g : Fin n → K) {r l : K} (hl : 0 ≤ l)
    (hg : box g) (hr : r ≤ dot p g) : dual p q r l ≤ dot q g := by
  have h : l * dot p g - dot q g ≤ ∑ i, max (l*p i-q i) 0 := by
    unfold dot
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc, ← sub_mul]
    rcases le_total (l*p i-q i) 0 with a | a
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg a (hg i).1) (le_max_right _ _)
    · exact le_trans (mul_le_of_le_one_right a (hg i).2) (le_max_left _ _)
  unfold dual
  linarith [mul_le_mul_of_nonneg_left hr hl]

private theorem cutExists (s p : Fin n → K) {r : K}
    (hp : ∀ i, 0 ≤ p i) (hr : 0 < r) (ht : r ≤ ∑ i, p i) :
    ∃ j, (∑ i, if s i < s j then p i else 0) < r ∧
         r ≤ ∑ i, if s i ≤ s j then p i else 0 := by
  let A := univ.filter fun j => r ≤ ∑ i, if s i ≤ s j then p i else 0
  have hn : (univ : Finset (Fin n)).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at ht
    exact (not_lt_of_ge ht) hr
  obtain ⟨k, _, hk⟩ := exists_max_image univ s hn
  have hA : k ∈ A := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    convert ht using 1
    exact sum_congr rfl fun i hi => ite_eq_left (hk i hi)
  obtain ⟨j, hj, hmin⟩ := exists_min_image A s ⟨k,hA⟩
  refine ⟨j, ?_, (mem_filter.mp hj).2⟩
  by_contra! hb
  let B := univ.filter fun i => s i < s j
  have hB : B.Nonempty := by
    by_contra he
    change r ≤ ∑ i, if s i < s j then p i else 0 at hb
    rw [← sum_filter, show univ.filter (fun i => s i < s j) = ∅ from
      not_nonempty_iff_eq_empty.mp he, sum_empty] at hb
    exact (not_lt_of_ge hb) hr
  obtain ⟨a, ha, ham⟩ := exists_max_image B s hB
  apply (not_le_of_gt (mem_filter.mp ha).2)
  apply hmin a
  refine mem_filter.mpr ⟨mem_univ _, hb.trans (sum_le_sum ?_)⟩
  intro i hi
  by_cases h : s i < s j
  · rw [ite_eq_left h, ite_eq_left (ham i (mem_filter.mpr ⟨hi,h⟩))]
  · rw [ite_eq_right h]
    split
    · exact hp i
    · exact le_rfl

theorem passiveExact (p q : Fin n → K) (r : K) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hr : 0 ≤ r) (ht : r ≤ ∑ i, p i) :
    ∃ (f : Fin n → K) (l : K), box f ∧ 0 ≤ l ∧ dot p f = r ∧
      dot q f = dual p q r l ∧ ∀ g, box g → r ≤ dot p g → dot q f ≤ dot q g := by
  suffices h : ∃ (f : Fin n → K) (l : K), box f ∧ 0 ≤ l ∧ dot p f = r ∧
        ∀ i, (l*p i-q i)*f i = max (l*p i-q i) 0 by
    obtain ⟨f,l,hf,hl,he,hc⟩ := h
    have hd : dot q f = dual p q r l := by
      unfold dual
      rw [← he]
      unfold dot
      rw [mul_sum]
      suffices z : (∑ i, l * (p i * f i)) - (∑ i, q i * f i) = ∑ i, max (l*p i-q i) 0 by linarith
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [← hc, sub_mul, mul_assoc]
    exact ⟨f,l,hf,hl,he,hd,fun g hg hgr => hd.le.trans (weakDual p q g hl hg hgr)⟩
  rcases hr.eq_or_lt with h | h
  · refine ⟨fun _ => 0, 0, fun i => ⟨le_rfl,zero_le_one⟩,le_rfl,by simp [dot,h.symm],?_⟩
    intro i
    simp [max_eq_right (neg_nonpos.mpr (hq i))]
  let s := fun i => q i / p i
  obtain ⟨j,ha,hb⟩ := cutExists s p hp h ht
  let l := s j
  let a := ∑ i, if s i < l then p i else 0
  let b := ∑ i, if s i ≤ l then p i else 0
  change a < r at ha
  change r ≤ b at hb
  let u := (r-a)/(b-a)
  have hab : 0 < b-a := sub_pos.mpr (ha.trans_le hb)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha.le) hab.le
  have hv : u ≤ 1 := (div_le_one hab).mpr (by linarith)
  let f := fun i => if p i = 0 then (0:K) else if s i < l then 1 else if s i ≤ l then u else 0
  refine ⟨f,l,?_,div_nonneg (hq j) (hp j),?_,?_⟩
  · intro i
    unfold f
    split_ifs <;> simp [hu,hv]
  · calc
      dot p f = (1-u)*a + u*b := by
        unfold dot a b
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        by_cases hz : p i = 0
        · simp [hz]
        by_cases hx : s i < l
        · simp [f,hz,hx,hx.le]; ring
        simp [f,hz,hx]
        split <;> ring
      _ = r := by
        have hu' : u*(b-a) = r-a := div_mul_cancel₀ _ hab.ne'
        linarith
  · intro i
    by_cases hz : p i = 0
    · simp [f,hz,max_eq_right (neg_nonpos.mpr (hq i))]
    have hi := lt_of_le_of_ne (hp i) (Ne.symm hz)
    rcases lt_trichotomy (s i) l with hx | hx | hx
    · have hh := (div_lt_iff₀ hi).mp hx
      simp [f,hz,hx,max_eq_left (sub_nonneg.mpr hh.le)]
    · have hh := (div_eq_iff hi.ne').mp hx
      rw [hh,sub_self,zero_mul,max_self]
    · have hh := (lt_div_iff₀ hi).mp hx
      simp [f,hz,hx.not_gt,hx.not_ge,max_eq_right (sub_nonpos.mpr hh.le)]

theorem passiveWitness :
    let p : Fin 2 → ℚ := ![3/4,1/4]
    let q : Fin 2 → ℚ := ![1/4,3/4]
    let f : Fin 2 → ℚ := ![1,3/5]
    box f ∧ dot p f = 9/10 ∧ dot q f = 7/10 ∧ dual p q (9/10) 3 = 7/10 ∧
    (∀ g, box g → 9/10 ≤ dot p g → 7/10 ≤ dot q g) ∧
    dot q (fun _ => 1) = 1 ∧ dot p (fun _ => 1) = 1 ∧
    (∀ g, (∀ i, g i = 0 ∨ g i = 1) → 9/10 ≤ dot p g → dot q g = 1) := by
  intro p q f
  have hd : dual p q (9/10) 3 = 7/10 := by norm_num [dual,p,q,Fin.sum_univ_two,max_def]
  refine ⟨?_,?_,?_,hd,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [f]
  · norm_num [dot,p,f,Fin.sum_univ_two]
  · norm_num [dot,q,f,Fin.sum_univ_two]
  · intro g hg hr
    exact hd.ge.trans (weakDual p q g (by norm_num : (0:ℚ) ≤ 3) hg hr)
  · norm_num [dot,q,Fin.sum_univ_two]
  · norm_num [dot,p,Fin.sum_univ_two]
  · intro g hg hr
    rcases hg 0 with h0 | h0 <;> rcases hg 1 with h1 | h1 <;>
      norm_num [dot,p,q,Fin.sum_univ_two,h0,h1] at hr
    norm_num [dot,q,Fin.sum_univ_two,h0,h1]
end Passive


section Fixed
def w (p q : ℝ) (n k : ℕ) := p^k*q^(n-k)*(n.choose k : ℝ)
def maj (n k : ℕ) : ℝ := if k < n-k then 0 else if n-k < k then 1 else 1/2
def miss (p q : ℝ) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), w p q n k * (1-f k)
def falsePos (p q : ℝ) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), w q p n k * f k
def risk (p q : ℝ) (n : ℕ) :=
  (∑ k ∈ range (n+1), min (w p q n k) (w q p n k)) / 2

theorem binomialLaw {p q : ℝ} (hs : p+q = 1) (n : ℕ) :
    ∑ k ∈ range (n+1), w p q n k = 1 := by
  simp only [w, ← add_pow, hs, one_pow]

private theorem below {p q : ℝ} (hq : 0 ≤ q) (hp : q ≤ p) {n k : ℕ}
    (h : k ≤ n-k) : w p q n k ≤ w q p n k := by
  unfold w
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd,pow_add,pow_add]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hp d)
    (mul_nonneg (pow_nonneg (hq.trans hp) k) (pow_nonneg hq k))
  linarith

private theorem reflectW (p q : ℝ) {n k : ℕ} (hk : k ≤ n) :
    w p q n (n-k) = w q p n k := by
  unfold w
  rw [Nat.choose_symm hk, Nat.sub_sub_self hk, mul_comm (p ^ _)]

private theorem balance (p q : ℝ) (n : ℕ) :
    miss p q n (maj n) = falsePos p q n (maj n) := by
  unfold miss falsePos
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [Nat.add_sub_cancel, reflectW p q h]
  unfold maj
  rw [Nat.sub_sub_self h]
  rcases lt_trichotomy k (n-k) with a|a|a
  · simp [a,a.not_gt]
  · rw [← a]; norm_num
  · simp [a,a.not_gt]

theorem majorityMinimax {p q : ℝ} (hq : 0 ≤ q) (hp : q < p) (n : ℕ) :
    miss p q n (maj n) = risk p q n ∧ falsePos p q n (maj n) = risk p q n ∧
    ∀ f, (∀ k ≤ n, 0 ≤ f k ∧ f k ≤ 1) →
      risk p q n ≤ max (miss p q n f) (falsePos p q n f) := by
  have h1 : miss p q n (maj n) + falsePos p q n (maj n) = 2 * risk p q n := by
    unfold miss falsePos risk
    rw [← sum_add_distrib, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply sum_congr rfl
    intro k hk
    have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    unfold maj
    rcases lt_trichotomy k (n-k) with a|a|a
    · simp [a,min_eq_left (below hq hp.le a.le)]
    · have he : w p q n k = w q p n k := by
        conv => lhs; arg 4; rw [a]
        exact reflectW p q h
      rw [he,min_self,ite_eq_right (by omega),ite_eq_right (by omega)]; ring
    · have he := below hq hp.le (show n-k ≤ n-(n-k) by omega)
      rw [reflectW p q h, reflectW q p h] at he
      simp [a,a.not_gt,min_eq_right he]
  have hb := balance p q n
  refine ⟨by linarith,by linarith,?_⟩
  intro f hf
  have hh : 2 * risk p q n ≤ miss p q n f + falsePos p q n f := by
    unfold risk miss falsePos
    rw [← sum_add_distrib, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply sum_le_sum
    intro k hk
    obtain ⟨ha,hb'⟩ := hf k (Nat.le_of_lt_succ (mem_range.mp hk))
    generalize w p q n k = x
    generalize w q p n k = y
    linarith [mul_le_mul_of_nonneg_right (min_le_left x y) (sub_nonneg.mpr hb'),
      mul_le_mul_of_nonneg_right (min_le_right x y) ha]
  linarith [le_max_left (miss p q n f) (falsePos p q n f),
    le_max_right (miss p q n f) (falsePos p q n f)]

private theorem centralCoeff (n : ℕ) :
    (2:ℝ)^n ≤ (n+1:ℝ)*n.choose (n/2) := by
  have h := sum_le_card_nsmul (range (n+1)) (fun i => n.choose i)
    (n.choose (n/2)) (fun i _ => Nat.choose_le_middle i n)
  rw [Nat.sum_range_choose,card_range,smul_eq_mul] at h
  exact_mod_cast h

private theorem centerPower {p q : ℝ} (hq : 0 ≤ q) (hp : q < p) (n : ℕ) :
    √(q/p) * (√(p*q))^n ≤ p^(n/2)*q^(n-n/2) := by
  have hp' := hq.trans_lt hp
  let a := n/2
  change _ ≤ p^a * q^(n-a)
  have hs : (√(p*q))^(2*a) = p^a*q^a := by
    rw [pow_mul,Real.sq_sqrt (by positivity),mul_pow]
  rcases show n = 2*a ∨ n = 2*a+1 by unfold a; omega with h|h
  · rw [show n-a = a by omega, show (√(p*q))^n = p^a*q^a by rw [h]; exact hs]
    exact mul_le_of_le_one_left (by positivity)
      ((Real.sqrt_le_left (by norm_num)).mpr (by rw [one_pow]; exact (div_le_one hp').mpr hp.le))
  · have hr : √(q/p)*√(p*q) = q := by
      rw [← Real.sqrt_mul (by positivity),show q/p*(p*q) = q^2 by field_simp, Real.sqrt_sq hq]
    rw [show n-a = a+1 by omega,show (√(p*q))^n = p^a*q^a*√(p*q) by rw [h,pow_succ,hs],
        pow_succ]
    apply le_of_eq
    calc
      _ = p^a*q^a*(√(q/p)*√(p*q)) := by ring
      _ = _ := by rw [hr]; ring

theorem chernoffBounds {p q : ℝ} (hq : 0 ≤ q) (hp : q < p) (n : ℕ) :
    √(q/p) * (2*√(p*q))^n / (2*((n:ℝ)+1)) ≤ risk p q n ∧
    risk p q n ≤ (2*√(p*q))^n / 2 := by
  have hp' := hq.trans_lt hp
  unfold risk
  constructor
  · let a := n/2
    have h : a ≤ n-a := by unfold a; omega
    have hx := single_le_sum (s := range (n+1))
      (f := fun k => min (w p q n k) (w q p n k))
      (fun k _ => le_min (by unfold w; positivity) (by unfold w; positivity))
      (show a ∈ range (n+1) by rw [mem_range]; omega)
    rw [min_eq_left (below hq hp.le h)] at hx
    apply le_trans _ (div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    have hc := mul_le_mul (centerPower hq hp n) (centralCoeff n)
      (by positivity) (by positivity)
    unfold w a
    linarith
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      _ ≤ ∑ k ∈ range (n+1), (n.choose k:ℝ)*(√(p*q))^n := by
        apply sum_le_sum
        intro k hk
        have h := Nat.le_of_lt_succ (mem_range.mp hk)
        have he : w p q n k * w q p n k = ((n.choose k:ℝ)*(√(p*q))^n)^2 := by
          rw [mul_pow,← pow_mul, Nat.mul_comm n 2,pow_mul,Real.sq_sqrt (by positivity),mul_pow]
          unfold w
          conv => rhs; rw [show p^n = p^k*p^(n-k) by rw [← pow_add,Nat.add_sub_of_le h], show q^n = q^k*q^(n-k) by rw [← pow_add,Nat.add_sub_of_le h]]
          ring
        have h₁ : 0 ≤ w p q n k := by unfold w; positivity
        have h₂ : 0 ≤ w q p n k := by unfold w; positivity
        have h₃ : 0 ≤ (n.choose k:ℝ)*(√(p*q))^n := by positivity
        rcases le_total (w p q n k) (w q p n k) with h'|h'
        · rw [min_eq_left h']; nlinarith [mul_le_mul_of_nonneg_left h' h₁]
        · rw [min_eq_right h']; nlinarith [mul_le_mul_of_nonneg_right h' h₂]
      _ = _ := by rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
        Nat.cast_ofNat,mul_pow]
end Fixed


theorem chernoffExponent {p q : ℝ} (hq : 0 < q) (hp : q < p) :
    Tendsto (fun n : ℕ => -Real.log (risk p q n) / (n:ℝ)) atTop
      (𝓝 (-Real.log (2*√(p*q)))) := by
  let B := 2*√(p*q)
  let d := √(q/p)
  have h := hq.trans hp
  have hb : 0 < B := by unfold B; positivity
  have hd : 0 < d := by unfold d; positivity
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) / (n:ℝ)) atTop (𝓝 0) := by
    have ha := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_atTop_add_const_right atTop 1 hn)
    have hc : Tendsto (fun n : ℕ => (1:ℝ) + 1/(n:ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hn)
    apply Tendsto.congr' _ (show Tendsto _ _ (𝓝 (0:ℝ)) from by simpa only [zero_mul] using ha.mul hc)
    filter_upwards [eventually_gt_atTop 0] with n hn'
    simp only [Function.comp_apply,id]
    field_simp
  have lo : Tendsto (fun n : ℕ => -Real.log B + Real.log 2/(n:ℝ)) atTop (𝓝 (-Real.log B)) := by
    simpa using (tendsto_const_nhds (x := -Real.log B)).add
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop hn)
  have hi := (lo.add h₁).sub ((tendsto_const_nhds (x := Real.log d)).div_atTop hn)
  rw [add_zero,sub_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop 0] with n hn'
    obtain ⟨a,b⟩ := chernoffBounds hq.le hp n
    have hr : 0 < risk p q n := lt_of_lt_of_le (by positivity) a
    have hb' := Real.log_le_log hr (show risk p q n ≤ B^n/2 from b)
    rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at hb'
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn'
    have a : d*B^n/(2*((n:ℝ)+1)) ≤ risk p q n := (chernoffBounds hq.le hp n).1
    have ha := Real.log_le_log (by positivity) a
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul hd.ne' (by positivity),
      Real.log_pow,Real.log_mul (x := 2) (y := (n:ℝ)+1) (by norm_num) (by positivity)] at ha
    field_simp
    linarith


section Walk
-- [DERIVED-ANALYTIC] Coordinates are votes for the true sign minus votes against it.
-- Pay L or R on absorption, B on truncation, and C at each probe.
def walk (p q : ℝ) (m : ℕ) (L R B C : ℝ) : ℕ → ℤ → ℝ
  | 0, z => if z = -(m:ℤ) then L else if z = m then R else B
  | t+1, z => if z = -(m:ℤ) then L else if z = m then R else C +
    p * walk p q m L R B C t (z+1) + q * walk p q m L R B C t (z-1)

def alive (p q : ℝ) (m : ℕ) := walk p q m 0 0 1 0
def inside (m : ℕ) (z : ℤ) := -(m:ℤ) ≤ z ∧ z ≤ m

theorem noOvershoot {m : ℕ} {z : ℤ} (hz : inside m z) (hl : z ≠ -(m:ℤ)) (hr : z ≠ m) :
    inside m (z+1) ∧ inside m (z-1) := by unfold inside at *; omega

private theorem aliveStep (p q : ℝ) (m t : ℕ) (z : ℤ) :
    alive p q m (t+1) z =
    if z = -(m:ℤ) then 0 else if z = m then 0 else
      p * alive p q m t (z+1) + q * alive p q m t (z-1) := by
  simp [alive,walk]

private theorem aliveBox {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (m t : ℕ) (z : ℤ) : 0 ≤ alive p q m t z ∧ alive p q m t z ≤ 1 := by
  induction t generalizing z with
  | zero => simp only [alive,walk]; split_ifs <;> norm_num
  | succ t ih =>
    rw [aliveStep]
    split_ifs
    · norm_num
    · norm_num
    obtain ⟨a,b⟩ := ih (z+1)
    obtain ⟨c,d⟩ := ih (z-1)
    constructor
    · positivity
    · nlinarith

private theorem runBound {p q M : ℝ} {m n : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hs : p+q=1) (hM : 0 ≤ M)
    (h : ∀ z, inside m z → alive p q m n z ≤ M)
    (t : ℕ) (z : ℤ) (hz : inside m z) :
    alive p q m (n+t) z ≤ M ∧
    (m ≤ z+(t:ℤ) → alive p q m (n+t) z ≤ (1-p^t)*M) := by
  have h0 (i : ℕ) : 0 ≤ (1-p^i)*M :=
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hp.le (by linarith))) hM
  have boundary (i : ℕ) (y : ℤ) (hy : y = -(m:ℤ) ∨ y = m) :
      alive p q m i y = 0 := by
    cases i <;> rcases hy with h'|h' <;> simp [alive,walk,h']
  induction t generalizing z with
  | zero =>
    refine ⟨h z hz,fun ht => ?_⟩
    rw [Nat.add_zero,boundary n z (.inr (by unfold inside at hz; omega))]
    exact h0 0
  | succ t ih =>
    by_cases e : z = -(m:ℤ) ∨ z = m
    · rw [boundary _ _ e]
      exact ⟨hM,fun _ => h0 _⟩
    push Not at e
    obtain ⟨a,b⟩ := noOvershoot hz e.1 e.2
    obtain ⟨u,v⟩ := ih (z+1) a
    have w := (ih (z-1) b).1
    rw [Nat.add_succ,aliveStep,ite_eq_right e.1,ite_eq_right e.2]
    constructor
    · nlinarith [congrArg (fun x => x*M) hs]
    · intro hx
      rw [pow_succ]
      have pp := mul_le_mul_of_nonneg_left (v (by omega)) hp.le
      have qq := mul_le_mul_of_nonneg_left w hq.le
      linarith [show (p+q)*M = M by rw [hs,one_mul]]

theorem geometricTail {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (m k n : ℕ) (hn : k*(2*m) ≤ n) (z : ℤ) (hz : inside m z) :
    alive p q m n z ≤ (1-p^(2*m))^k := by
  have h₀ : 0 ≤ 1-p^(2*m) := sub_nonneg.mpr (pow_le_one₀ hp.le (by linarith))
  induction k generalizing n z with
  | zero => rw [pow_zero]; exact (aliveBox hp hq hs m n z).2
  | succ k ih =>
    rw [Nat.succ_mul] at hn
    have h := runBound (m := m) hp hq hs (pow_nonneg h₀ k)
      (ih (n-2*m) (by omega)) (2*m) z hz
    rw [Nat.sub_add_cancel (by omega : 2*m ≤ n)] at h
    rw [pow_succ']
    exact h.2 (by unfold inside at hz; omega)

theorem absorption {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (m : ℕ) (z : ℤ) (hz : inside m z) :
    Tendsto (fun n => alive p q m n z) atTop (𝓝 0) := by
  have h₀ : 0 ≤ 1-p^(2*m) := sub_nonneg.mpr (pow_le_one₀ hp.le (by linarith))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one h₀
    (show 1-p^(2*m) < 1 from sub_lt_self 1 (by positivity))
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨k*(2*m),fun n hn => ?_⟩
  have hk' := hk k le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (pow_nonneg h₀ _)] at hk'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (aliveBox hp hq hs m n z).1]
  exact (geometricTail hp hq hs m k n hn z hz).trans_lt hk'

theorem dirichletLimit {p q L R C : ℝ} (B : ℝ) {m : ℕ} (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (F : ℤ → ℝ) (hl : F (-(m:ℤ)) = L) (hr : F m = R)
    (step : ∀ z, F z = C + p*F (z+1) + q*F (z-1)) :
    Tendsto (fun t => walk p q m L R B C t 0) atTop (𝓝 (F 0)) := by
  obtain ⟨a,_,ha⟩ := exists_max_image (Icc (-(m:ℤ)) m) (fun i => |B-F i|)
    ⟨0,mem_Icc.mpr (by omega)⟩
  have bound (n : ℕ) (z : ℤ) (hz : inside m z) :
      |walk p q m L R B C n z - F z| ≤ |B-F a| * alive p q m n z := by
    induction n generalizing z with
    | zero =>
      by_cases h : z = -(m:ℤ)
      · simp [h,alive,walk,hl]
      by_cases j : z = m
      · rw [show alive p q m 0 z = 0 by simp [alive,walk,j],walk,ite_eq_right h,ite_eq_left j,j,hr]; simp
      simpa [alive,walk,h,j] using ha z (mem_Icc.mpr hz)
    | succ n ih =>
      rw [walk, aliveStep]
      split
      next h => rw [h,hl]; simp
      next h =>
        split
        next j => rw [j,hr]; simp
        next j =>
          obtain ⟨h₁,h₂⟩ := noOvershoot hz h j
          have u := abs_le.mp (ih (z+1) h₁)
          have v := abs_le.mp (ih (z-1) h₂)
          rw [step z]
          apply abs_le.mpr
          constructor
          · linarith [mul_le_mul_of_nonneg_left u.1 hp.le, mul_le_mul_of_nonneg_left v.1 hq.le]
          · linarith [mul_le_mul_of_nonneg_left u.2 hp.le, mul_le_mul_of_nonneg_left v.2 hq.le]
  have h : inside m 0 := by unfold inside; omega
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => bound n 0 h)
    (by simpa using (absorption hp hq hs m 0 h).const_mul |B-F a|)

def delta (p q : ℝ) (m : ℕ) := 1/(1+(p/q)^m)
def meanN (p q : ℝ) (m : ℕ) := (m:ℝ)*(1-2*delta p q m)/(p-q)

theorem waldAttains {p q : ℝ} (hq : 0 < q) (hp : q < p) (hs : p+q=1)
    {m : ℕ} (hm : 0 < m) :
    Tendsto (fun t => walk p q m 1 0 (1/2) 0 t 0) atTop (𝓝 (delta p q m)) ∧
    Tendsto (fun t => walk p q m 0 0 0 1 t 0) atTop (𝓝 (meanN p q m)) := by
  have hp' := hq.trans hp
  let x := p/q
  have hx : 1 < x := (one_lt_div hq).mpr hp
  have hx0 : 0 < x := by linarith
  let R := x^m
  have hR : 1 < R := one_lt_pow₀ hx hm.ne'
  have hD : 0 < R^2-1 := by nlinarith
  have hd := sub_pos.mpr hp
  let F := fun z : ℤ => (R*x^(-z)-1)/(R^2-1)
  have hl : F (-↑m) = 1 := by
    unfold F
    rw [neg_neg,zpow_natCast,show x^m = R from rfl,← sq,div_self hD.ne']
  have hr : F m = 0 := by
    unfold F
    rw [zpow_neg,zpow_natCast,show x^m = R from rfl,mul_inv_cancel₀ (by linarith),sub_self,zero_div]
  have hf : F 0 = delta p q m := by
    change (R*x^(-(0:ℤ))-1)/(R^2-1) = 1/(1+R)
    rw [neg_zero,zpow_zero,mul_one]
    have hh : 0 < 1+R := by linarith
    field_simp
    ring
  have step (z : ℤ) : F z = 0 + p*F (z+1) + q*F (z-1) := by
    have ha : p*x⁻¹ = q := by unfold x; field_simp
    have hb : q*x = p := by unfold x; field_simp
    have e : p*x⁻¹ + q*x = 1 := by rw [ha,hb,add_comm,hs]
    unfold F
    rw [show -(z+1) = -z + -1 by omega,show -(z-1) = -z+1 by omega,
        zpow_add₀ hx0.ne',zpow_add₀ hx0.ne',zpow_neg_one,zpow_one]
    rw [zero_add,← mul_div_assoc,← mul_div_assoc,← add_div]
    congr 1
    linarith [show R*x^(-z)*(p*x⁻¹ + q*x) = R*x^(-z) by rw [e,mul_one]]
  constructor
  · rw [← hf]
    exact dirichletLimit (1/2) hp' hq hs F hl hr step
  · let G := fun z : ℤ => ((m:ℝ)*(1-2*F z)-z)/(p-q)
    have gl : G (-↑m) = 0 := by unfold G; rw [hl]; push_cast; ring
    have gr : G m = 0 := by unfold G; rw [hr]; push_cast; ring
    have gf : G 0 = meanN p q m := by simp [G,meanN,hf]
    rw [← gf]
    apply dirichletLimit 0 hp' hq hs G gl gr
    intro z
    unfold G
    push_cast
    rw [step z]
    field_simp
    linarith [show (m:ℝ)*(p+q) = m by rw [hs,mul_one],
      show (z:ℝ)*(p+q) = z by rw [hs,mul_one]]

theorem pairedValues : delta (3/4) (1/4) 2 = 1/10 ∧ meanN (3/4) (1/4) 2 = 16/5 ∧
    delta (7/8) (1/8) 2 = 1/50 ∧ meanN (7/8) (1/8) 2 = 64/25 := by
  norm_num [delta,meanN]
end Walk


section Information
-- A finite experiment after simulation. mix uses a hypothesis-blind coin.
inductive Test where
  | yes
  | no
  | mix (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) (a b : Test)
  | draw (a b : Test)

def value (p q L R C : ℝ) : Test → ℝ
  | .yes => L
  | .no => R
  | .mix u _ _ a b => u*value p q L R C a + (1-u)*value p q L R C b
  | .draw a b => C + p*value p q L R C a + q*value p q L R C b

def acc (p q : ℝ) := value p q 1 0 0
def probes (p q : ℝ) := value p q 0 0 1
def rate (p q : ℝ) := (p-q)*Real.log (p/q)
def info (p q : ℝ) := value p q 0 0 (rate p q)

theorem chainRule (p q : ℝ) (T : Test) : info p q T = rate p q * probes p q T := by
  unfold info probes
  induction T with
  | yes | no => simp [value]
  | mix u hu hv a b i j => rw [value,value,i,j]; ring
  | draw a b i j => rw [value,value,i,j]; ring

def credit (a b x y u v : ℝ) :=
  x*((1+Real.log a)*u + (1+Real.log b)*(1-u)) - y*(a*v+b*(1-v))

private theorem tangent {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    x*(1+Real.log a) - y*a ≤ x*Real.log (x/y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hy ha) hx)
  rw [Real.log_div (by positivity) hx.ne',Real.log_mul hy.ne' ha.ne'] at h
  rw [Real.log_div hx.ne' hy.ne']
  have h' := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x (y*a/x), mul_div_cancel₀ _ hx.ne'] at h'
  linarith

private theorem klStep {p q x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (hx : 0 < x) (hy : 0 < y) :
    (x*p)*Real.log ((x*p)/(y*q)) + (x*q)*Real.log ((x*q)/(y*p)) =
    x*Real.log (x/y) + x*rate p q := by
  unfold rate
  rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_div hx.ne' hy.ne',Real.log_div hp.ne' hq.ne',
    Real.log_mul hx.ne' hp.ne',Real.log_mul hy.ne' hq.ne',
    Real.log_mul hx.ne' hq.ne',Real.log_mul hy.ne' hp.ne']
  linarith [show x*(p+q)*(Real.log x-Real.log y) = x*(Real.log x-Real.log y) by rw [hs,mul_one]]

theorem decisionDPI {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hs : p+q=1) (T : Test)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    credit a b x y (acc p q T) (acc q p T) ≤ x*Real.log (x/y) + x*info p q T := by
  unfold acc info
  induction T generalizing x y with
  | yes => simpa [value,credit] using tangent ha hx hy
  | no => simpa [value,credit] using tangent hb hx hy
  | mix u hu hv t s it is' =>
    have h := mul_le_mul_of_nonneg_left (it hx hy) hu
    have g := mul_le_mul_of_nonneg_left (is' hx hy) (sub_nonneg.mpr hv)
    simp only [value,credit] at h g ⊢
    linarith only [h,g]
  | draw t s it is' =>
    have h := it (mul_pos hx hp) (mul_pos hy hq)
    have g := is' (mul_pos hx hq) (mul_pos hy hp)
    have e := klStep hp hq hs hx hy
    have r : x*(p+q)*(1+Real.log b)-y*(p+q)*b = x*(1+Real.log b)-y*b := by rw [hs]; ring
    simp only [value,credit] at h g ⊢
    linarith only [h,g,e,r]


-- A coin multiplying both likelihoods factors out of its branch contribution.
def transcript (p q : ℝ) : Test → ℝ → ℝ → ℝ
  | .yes, x, y | .no, x, y => x*Real.log (x/y)
  | .mix u _ _ a b, x, y => u*transcript p q a x y + (1-u)*transcript p q b x y
  | .draw a b, x, y => transcript p q a (x*p) (y*q) + transcript p q b (x*q) (y*p)

theorem transcriptChain {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (T : Test) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    transcript p q T x y = x*Real.log (x/y) + x*info p q T := by
  unfold info
  induction T generalizing x y with
  | yes | no => simp [transcript,value]
  | mix u hu hv a b i j => rw [transcript,value,i hx hy,j hx hy]; ring
  | draw a b i j =>
    rw [transcript,value,i (mul_pos hx hp) (mul_pos hy hq),j (mul_pos hx hq) (mul_pos hy hp)]
    linarith only [klStep hp hq hs hx hy]

theorem transcriptDPI {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hs : p+q=1) (T : Test) :
    credit a b 1 1 (acc p q T) (acc q p T) ≤ transcript p q T 1 1 ∧
    transcript p q T 1 1 = rate p q * probes p q T := by
  rw [transcriptChain hp hq hs T zero_lt_one zero_lt_one]
  exact ⟨decisionDPI ha hb hp hq hs T zero_lt_one zero_lt_one,by simp [chainRule]⟩

def bitKL (u v : ℝ) := u * Real.log (u/v) + (1-u)*Real.log ((1-u)/(1-v))

theorem bitMonotone {R u v : ℝ} (hR : 1 < R)
    (hu : 1-1/(1+R) ≤ u) (hv : v ≤ 1/(1+R)) :
    (1-2*(1/(1+R)))*Real.log R ≤ credit R R⁻¹ 1 1 u v := by
  have hR' : 0 < R := by linarith
  have hi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR.le
  have he : credit R R⁻¹ 1 1 (1-1/(1+R)) (1/(1+R)) = (1-2*(1/(1+R)))*Real.log R := by
    unfold credit
    rw [Real.log_inv]
    field_simp
    ring
  rw [← he]
  unfold credit
  rw [Real.log_inv]
  linarith [mul_le_mul_of_nonneg_left hu (Real.log_nonneg hR.le),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ R-R⁻¹ by linarith)]

theorem bitKLMinimum {R u v : ℝ} (hR : 1 < R)
    (hu : 1-1/(1+R) ≤ u) (hv : v ≤ 1/(1+R))
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    (1-2*(1/(1+R)))*Real.log R ≤ bitKL u v := by
  have hr : 0 < R := by linarith
  apply (bitMonotone hR hu hv).trans
  unfold credit bitKL
  linarith [tangent hr hu0 hv0,tangent (inv_pos.mpr hr) (sub_pos.mpr hu1) (sub_pos.mpr hv1)]

-- Finite restrictions may even be inconsistent. Requiring only their four limits
-- enlarges the comparison class.
def Limits (p q : ℝ) (T : ℕ → Test) (u v t s : ℝ) :=
  Tendsto (fun n => acc p q (T n)) atTop (𝓝 u) ∧
  Tendsto (fun n => acc q p (T n)) atTop (𝓝 v) ∧
  Tendsto (fun n => probes p q (T n)) atTop (𝓝 t) ∧
  Tendsto (fun n => probes q p (T n)) atTop (𝓝 s)

theorem limitDPI {a b p q u v t s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hs : p+q=1) {T : ℕ → Test}
    (h : Limits p q T u v t s) :
    credit a b 1 1 u v ≤ rate p q * t := by
  have lhs : Tendsto (fun n => credit a b 1 1 (acc p q (T n)) (acc q p (T n)))
      atTop (𝓝 (credit a b 1 1 u v)) := by
    unfold credit
    exact ((h.1.const_mul _).add ((tendsto_const_nhds.sub h.1).const_mul _)).const_mul _
      |>.sub (((h.2.1.const_mul _).add ((tendsto_const_nhds.sub h.2.1).const_mul _)).const_mul _)
  apply le_of_tendsto_of_tendsto lhs (h.2.2.1.const_mul _)
  apply Eventually.of_forall
  intro n
  have ht := transcriptDPI ha hb hp hq hs (T n)
  exact ht.1.trans ht.2.le


theorem bitDPI {p q u v t s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hs : p+q=1) {T : ℕ → Test}
    (h : Limits p q T u v t s) (hu : 0 < u) (hv : 0 < v) (hu' : u < 1) (hv' : v < 1) :
    bitKL u v ≤ rate p q * t := by
  have hd := limitDPI (div_pos hu hv) (div_pos (sub_pos.mpr hu') (sub_pos.mpr hv')) hp hq hs h
  have he : credit (u/v) ((1-u)/(1-v)) 1 1 u v = bitKL u v := by
    unfold credit bitKL
    rw [div_mul_cancel₀ _ hv.ne',div_mul_cancel₀ _ (sub_pos.mpr hv').ne']
    ring
  rwa [he] at hd

theorem waldLower {p q u v t s : ℝ} (hq : 0 < q) (hp : q < p) (hs : p+q=1)
    {m : ℕ} (hm : 0 < m) {T : ℕ → Test} (h : Limits p q T u v t s)
    (hu : 1-u ≤ delta p q m) (hv : v ≤ delta p q m) :
    meanN p q m ≤ max t s := by
  have hr := (one_lt_div hq).mpr hp
  have hR := one_lt_pow₀ hr hm.ne'
  have h₀ : 0 < (p/q)^m := by linarith
  have h₁ := (bitMonotone hR (show 1-1/(1+(p/q)^m) ≤ u by unfold delta at hu; linarith) hv).trans
    (limitDPI h₀ (inv_pos.mpr h₀) (hq.trans hp) hq hs h)
  rw [Real.log_pow] at h₁
  unfold rate at h₁
  apply le_trans _ (le_max_left _ _)
  unfold meanN delta
  apply (div_le_iff₀ (sub_pos.mpr hp)).mpr
  apply le_of_mul_le_mul_right _ (Real.log_pos hr)
  linarith
end Information


section Match
def sprt (m : ℕ) : ℕ → ℤ → Test
  | 0,z => if z = -(m:ℤ) then .no else if z = m then .yes else
      .mix (1/2) (by norm_num) (by norm_num) .yes .no
  | n+1,z => if z = -(m:ℤ) then .no else if z = m then .yes else
      .draw (sprt m n (z+1)) (sprt m n (z-1))

private theorem reflectTest (p q L R C : ℝ) {m : ℕ} (hm : 0 < m) (n : ℕ) (z : ℤ) :
    value p q R L C (sprt m n z) = walk p q m L R ((L+R)/2) C n z ∧
    value q p L R C (sprt m n z) = walk p q m L R ((L+R)/2) C n (-z) := by
  induction n generalizing z with
  | zero =>
    simp only [sprt,walk,neg_inj,show -z = (m:ℤ) ↔ z = -(m:ℤ) by omega]
    split_ifs <;> simp [value] <;> first | omega | (constructor <;> ring)
  | succ n ih =>
    simp only [sprt,walk,neg_inj,show -z = (m:ℤ) ↔ z = -(m:ℤ) by omega]
    by_cases h : z = -(m:ℤ)
    · have j : z ≠ (m:ℤ) := by omega
      rw [ite_eq_left h,ite_eq_left h,ite_eq_right j,ite_eq_left h]; exact ⟨rfl,rfl⟩
    by_cases j : z = (m:ℤ)
    · rw [ite_eq_right h,ite_eq_left j,ite_eq_right h,ite_eq_left j,ite_eq_left j]; exact ⟨rfl,rfl⟩
    simp only [h,j,↓reduceIte,value,(ih _).1,(ih _).2,show -(z+1) = -z-1 by omega,
      show -(z-1) = -z+1 by omega]
    exact ⟨trivial,by ring⟩

private theorem flipAcc {p q : ℝ} (hs : p+q=1) (T : Test) :
    acc p q T = 1 - value p q 0 1 0 T := by
  unfold acc
  induction T with
  | yes | no => simp [value]
  | mix u hu hv a b i j => rw [value,value,i,j]; ring
  | draw a b i j => rw [value,value,i,j]; linarith

theorem waldMinimax {p q : ℝ} (hq : 0 < q) (hp : q < p) (hs : p+q=1)
    {m : ℕ} (hm : 0 < m) :
    Limits p q (fun n => sprt m n 0) (1-delta p q m) (delta p q m)
        (meanN p q m) (meanN p q m) ∧
    ∀ (T : ℕ → Test) (u v t s : ℝ), Limits p q T u v t s →
      1-u ≤ delta p q m → v ≤ delta p q m → meanN p q m ≤ max t s := by
  refine ⟨?_,fun _ _ _ _ _ h hu hv => waldLower hq hp hs hm h hu hv⟩
  obtain ⟨he,ht⟩ := waldAttains hq hp hs hm
  have ha (n : ℕ) := reflectTest p q 1 0 0 hm n 0
  have hb (n : ℕ) := reflectTest p q 0 0 1 hm n 0
  unfold Limits
  refine ⟨?_,?_,?_,?_⟩
  · simp only [flipAcc hs,(ha _).1,add_zero]
    exact tendsto_const_nhds.sub he
  · simp only [acc,(ha _).2,neg_zero,add_zero]; exact he
  · simp only [probes,(hb _).1,add_zero,zero_div]; exact ht
  · simp only [probes,(hb _).2,neg_zero,add_zero,zero_div]; exact ht
end Match


section Simulation
def depth : Test → ℕ
  | .yes | .no => 0
  | .mix _ _ _ a b => max (depth a) (depth b)
  | .draw a b => max (depth a) (depth b) + 1

def combine (n : ℕ) (f g : ℕ → ℝ) (k : ℕ) :=
  ((k:ℝ)*f (k-1) + ((n+1-k:ℕ):ℝ)*g k)/((n:ℝ)+1)

private theorem combineLaw (p q : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    falsePos q p (n+1) (combine n f g) = p * falsePos q p n f + q * falsePos q p n g := by
  unfold falsePos combine
  simp only [add_div,mul_add,sum_add_distrib]
  congr 1
  · rw [sum_range_succ',mul_sum]
    simp only [Nat.cast_zero,zero_mul,zero_div,mul_zero,add_zero]
    apply sum_congr rfl
    intro k _
    have hc : ((n:ℝ)+1) * n.choose k = ((n+1).choose (k+1):ℝ) * (k+1:ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    unfold w
    rw [Nat.succ_sub_succ, Nat.add_sub_cancel,pow_succ,Nat.cast_add_one]
    field_simp
    linarith only [congrArg (fun x => p^k*p*q^(n-k)*f k*x) hc]
  · rw [sum_range_succ,mul_sum]
    simp only [Nat.sub_self,Nat.cast_zero,zero_mul,zero_div,mul_zero,add_zero]
    apply sum_congr rfl
    intro k hk
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    have hc : (n.choose k:ℝ) * ((n:ℝ)+1) = ((n+1).choose k:ℝ) * (↑(n+1-k:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n k
    unfold w
    rw [Nat.succ_sub hk',pow_succ]
    rw [Nat.succ_sub hk'] at hc
    field_simp
    linarith only [congrArg (fun x => p^k*q^(n-k)*q*g k*x) hc]

theorem compress (T : Test) (n : ℕ) (hd : depth T ≤ n) :
    ∃ f : ℕ → ℝ, (∀ k ≤ n, 0 ≤ f k ∧ f k ≤ 1) ∧
      ∀ p q : ℝ, p+q=1 → acc p q T = falsePos q p n f := by
  induction T generalizing n with
  | yes =>
    refine ⟨fun _ => 1,fun _ _ => ⟨zero_le_one,le_rfl⟩,?_⟩
    intro p q hs
    simp [acc,value,falsePos,binomialLaw hs]
  | no =>
    exact ⟨fun _ => 0,fun _ _ => ⟨le_rfl,zero_le_one⟩,fun p q _ => by simp [acc,value,falsePos]⟩
  | mix u hu hv A B i j =>
    obtain ⟨ha,hb⟩ := max_le_iff.mp hd
    obtain ⟨f,hf,ef⟩ := i n ha
    obtain ⟨g,hg,eg⟩ := j n hb
    refine ⟨fun k => u*f k + (1-u)*g k,?_,?_⟩
    · intro k hk
      obtain ⟨a,b⟩ := hf k hk
      obtain ⟨c,d⟩ := hg k hk
      have e := sub_nonneg.mpr hv
      exact ⟨by positivity,by nlinarith⟩
    · intro p q hs
      change u*acc p q A + (1-u)*acc p q B = _
      rw [ef p q hs,eg p q hs]
      unfold falsePos
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun k _ => by ring)
  | draw A B i j =>
    cases n with
    | zero => simp [depth] at hd
    | succ n =>
      obtain ⟨ha,hb⟩ := max_le_iff.mp (Nat.le_of_succ_le_succ hd)
      obtain ⟨f,hf,ef⟩ := i n ha
      obtain ⟨g,hg,eg⟩ := j n hb
      refine ⟨combine n f g,?_,?_⟩
      · intro k hk
        obtain ⟨a,b⟩ := hf (k-1) (by omega)
        by_cases h : k ≤ n
        · obtain ⟨c,d⟩ := hg k h
          unfold combine
          refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
          rw [Nat.cast_sub hk,Nat.cast_add_one]
          nlinarith [show (k:ℝ) ≤ (n:ℝ)+1 by exact_mod_cast hk]
        · have e : k = n+1 := by omega
          simp [combine,e]
          rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]
          exact hf n le_rfl
      · intro p q hs
        change 0 + p*acc p q A + q*acc p q B = _
        rw [zero_add,ef p q hs,eg p q hs,combineLaw]

theorem fixedAdaptive {p q : ℝ} (hq : 0 ≤ q) (hp : q < p) (hs : p+q=1)
    (n : ℕ) (T : Test) (hd : depth T ≤ n) :
    risk p q n ≤ max (1-acc p q T) (acc q p T) := by
  obtain ⟨f,hf,he⟩ := compress T n hd
  have h : miss p q n f = 1 - falsePos q p n f := by
    simp only [miss,falsePos,mul_sub,mul_one,sum_sub_distrib,binomialLaw hs]
  rw [he p q hs,he q p (by linarith),← h]
  exact (majorityMinimax hq hp n).2.2 f hf
end Simulation


section Garbling
variable {I : Type}

private theorem finiteMixer (n : ℕ) (f : I → Test) (hd : ∀ i, depth (f i) ≤ n)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset I) (h : 0 < ∑ i ∈ s, w i) :
    ∃ T, depth T ≤ n ∧ ∀ p q L R C, (∑ i ∈ s, w i)*value p q L R C T =
      ∑ i ∈ s, w i*value p q L R C (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    let b := ∑ j ∈ s, w j
    have hb : 0 ≤ b := sum_nonneg (fun j _ => hw j)
    rcases hb.eq_or_lt with e | e
    · refine ⟨f i,hd i,?_⟩
      intro p q L R C
      have hz : ∑ j ∈ s, w j*value p q L R C (f j) = 0 := by
        apply sum_eq_zero
        intro j hj
        have hwj := single_le_sum (f := w) (fun k _ => hw k) hj
        have : w j = 0 := le_antisymm (hwj.trans e.ge) (hw j)
        rw [this,zero_mul]
      rw [sum_insert hi,sum_insert hi,hz,show ∑ j ∈ s, w j = 0 from e.symm,add_zero,add_zero]
    obtain ⟨t,ht,he⟩ := ih e
    have hu := div_nonneg (hw i) h.le
    have hv : w i / (w i + b) ≤ 1 := (div_le_one h).mpr (le_add_of_nonneg_right hb)
    refine ⟨.mix _ hu hv (f i) t,max_le (hd i) ht,?_⟩
    intro p q L R C
    rw [sum_insert hi,sum_insert hi,← he,value]
    generalize value p q L R C (f i) = x
    generalize value p q L R C t = y
    field_simp
    ring

theorem simulateProbe [Fintype I] (n : ℕ) (f : I → Test) (hd : ∀ i, depth (f i) ≤ n)
    (u v : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (su : ∑ i, u i = 1) (sv : ∑ i, v i = 1) :
    ∃ T, depth T ≤ n+1 ∧ ∀ p q L R C, value p q L R C T =
      C + ∑ i, (p*u i + q*v i)*value p q L R C (f i) := by
  obtain ⟨a,ha,ea⟩ := finiteMixer n f hd u hu univ (by rw [su]; norm_num)
  obtain ⟨b,hb,eb⟩ := finiteMixer n f hd v hv univ (by rw [sv]; norm_num)
  refine ⟨.draw a b,Nat.succ_le_succ (max_le ha hb),?_⟩
  intro p q L R C
  specialize ea p q L R C
  specialize eb p q L R C
  rw [su,one_mul] at ea
  rw [sv,one_mul] at eb
  rw [value,ea,eb,add_assoc,mul_sum,mul_sum,← sum_add_distrib]
  exact congrArg (C + ·) (sum_congr rfl fun i _ => by ring)
end Garbling


section Policy
-- Finite rational policy trees. Zero-pad different alphabets to O.
variable {A O : Type} [Fintype O]
inductive Plan (A O : Type) where
  | stop (live : Bool)
  | ask (a : A) (next : O → Plan A O)

def within : ℕ → Plan A O → Prop
  | _, .stop _ => True
  | 0, .ask _ _ => False
  | n+1, .ask _ next => ∀ i, within n (next i)

def pay (p : A → O → ℚ) (c : A → ℚ) (yes no : ℚ) : Plan A O → ℚ
  | .stop live => if live then yes else no
  | .ask a next => c a + ∑ i, p a i * pay p c yes no (next i)

variable (P Q : A → O → ℚ) (c : A → ℚ) (a b θ : ℚ)
def lossP (T : Plan A O) := pay P (fun _ => 0) 0 1 T
def lossQ (T : Plan A O) := pay Q (fun _ => 0) 1 0 T
def costP (T : Plan A O) := pay P c 0 0 T
def score (x y : ℚ) (T : Plan A O) :=
  x * (a * lossP P T + θ * costP P c T) + y * (b * lossQ Q T + (1-θ) * costP Q c T)

def Bellman (V : ℕ → ℚ → ℚ → ℚ) :=
  (∀ n x y, V n x y ≤ x*a ∧ V n x y ≤ y*b) ∧
  (∀ n x y i, V (n+1) x y ≤ (x*θ+y*(1-θ))*c i +
    ∑ j, V n (x * P i j) (y * Q i j))

theorem treePricing {V : ℕ → ℚ → ℚ → ℚ} (hv : Bellman P Q c a b θ V)
    (n : ℕ) (T : Plan A O) (h : within n T) (x y : ℚ) :
    V n x y ≤ score P Q c a b θ x y T := by
  induction T generalizing n x y with
  | stop live =>
    cases live
    · simpa [score,lossP,lossQ,costP,pay] using (hv.1 n x y).1
    · simpa [score,lossP,lossQ,costP,pay] using (hv.1 n x y).2
  | ask i next ih =>
    cases n with
    | zero => exact False.elim h
    | succ n =>
      apply (hv.2 n x y i).trans
      refine le_trans (add_le_add le_rfl (sum_le_sum (fun j _ => ih j n (h j) _ _))) ?_
      apply le_of_eq
      simp only [score,lossP,lossQ,costP,pay,zero_add,mul_add,mul_sum,sum_add_distrib]
      simp only [mul_comm,mul_left_comm,mul_assoc]
      ring

structure Mix (A O : Type) (h : ℕ) where
  n : ℕ
  policy : Fin n → Plan A O
  valid : ∀ i, within h (policy i)
  weight : Fin n → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  unit : ∑ i, weight i = 1

variable {h : ℕ}
def avg (M : Mix A O h) (f : Plan A O → ℚ) := ∑ i, M.weight i * f (M.policy i)
def feasible (d e : ℚ) (M : Mix A O h) :=
  avg M (lossP P) ≤ d ∧ avg M (lossQ Q) ≤ e
def worst (M : Mix A O h) := max (avg M (costP P c)) (avg M (costP Q c))

theorem policyCertificate {V : ℕ → ℚ → ℚ → ℚ} (hv : Bellman P Q c a b θ V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (d e : ℚ) (M : Mix A O h) (hm : feasible P Q d e M)
    (tight : worst P Q c M = V h 1 1 - a*d - b*e) :
    feasible P Q d e M ∧ ∀ N : Mix A O h, feasible P Q d e N →
      worst P Q c M ≤ worst P Q c N := by
  refine ⟨hm,?_⟩
  intro N hn
  have hh : V h 1 1 ≤ avg N (score P Q c a b θ 1 1) := by
    calc
      _ = ∑ i, N.weight i * V h 1 1 := by rw [← sum_mul,N.unit,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (treePricing P Q c a b θ hv h _ (N.valid i) 1 1) (N.nonneg i)
  have he : avg N (score P Q c a b θ 1 1) =
      a*avg N (lossP P) + θ*avg N (costP P c) +
      (b*avg N (lossQ Q) + (1-θ)*avg N (costP Q c)) := by
    unfold avg score
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he] at hh
  have h1 : avg N (costP P c) ≤ worst P Q c N := le_max_left _ _
  have h2 : avg N (costP Q c) ≤ worst P Q c N := le_max_right _ _
  rw [tight]
  linarith [mul_le_mul_of_nonneg_left hn.1 ha,mul_le_mul_of_nonneg_left hn.2 hb,
    mul_le_mul_of_nonneg_left h1 hθ,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ')]
end Policy

#print axioms weakDual
#print axioms passiveExact
#print axioms passiveWitness
#print axioms binomialLaw
#print axioms majorityMinimax
#print axioms chernoffBounds
#print axioms chernoffExponent
#print axioms noOvershoot
#print axioms geometricTail
#print axioms absorption
#print axioms dirichletLimit
#print axioms waldAttains
#print axioms pairedValues
#print axioms chainRule
#print axioms decisionDPI
#print axioms transcriptChain
#print axioms transcriptDPI
#print axioms bitMonotone
#print axioms bitKLMinimum
#print axioms limitDPI
#print axioms bitDPI
#print axioms waldLower
#print axioms waldMinimax
#print axioms compress
#print axioms fixedAdaptive
#print axioms simulateProbe
#print axioms treePricing
#print axioms policyCertificate
end Jubilee
