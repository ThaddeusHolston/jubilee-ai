-- SPDX-License-Identifier: Apache-2.0
import Init

namespace JubileeChordD01

abbrev Pair := Int × Int

def inner : List Pair → Int
  | [] => 0
  | (x,y)::xs => x*y + inner xs

theorem abs_inner (xs : List Pair)
    (bounded : ∀ z ∈ xs, z.1.natAbs ≤ 32767 ∧ z.2.natAbs ≤ 32767) :
    (inner xs).natAbs ≤ xs.length * 1073676289 := by
  induction xs with
  | nil => simp [inner]
  | cons z xs ih =>
    obtain ⟨a,b⟩ := bounded z (by simp)
    have t := ih (fun u h => bounded u (by simp [h]))
    have m : (z.1*z.2).natAbs ≤ 1073676289 := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul a b
    have r := Int.natAbs_add_le (z.1*z.2) (inner xs)
    simp only [inner, List.length_cons]
    omega

theorem dot64 (xs : List Pair) (len : xs.length ≤ 65536)
    (bounded : ∀ z ∈ xs, z.1.natAbs ≤ 32767 ∧ z.2.natAbs ≤ 32767) :
    (BitVec.ofInt 64 (inner xs)).toInt = inner xs := by
  have r := abs_inner xs bounded
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

theorem square_nonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have g : 0 ≤ -x := by omega
    have z := Int.mul_nonneg g g
    grind

-- A form of Cauchy-Schwarz valid over integers without dividing by a norm.
theorem gram2 (b e d : Int)
    (h : ∀ u v : Int, 0 ≤ b*u*u + 2*e*u*v + d*v*v) : e*e ≤ b*d := by
  have hb := h 1 0
  have hd := h 0 1
  simp at hb hd
  by_cases pos : 0 < b
  · have w := h (-e) b
    have eq : b*(-e)*(-e) + 2*e*(-e)*b + d*b*b = b*(b*d-e*e) := by grind
    rw [eq] at w
    have t := Int.le_of_mul_le_mul_left (a:=b) (b:=0) (c:=b*d-e*e) (by simpa using w) pos
    omega
  · have z : b = 0 := by omega
    subst b
    by_cases zero : e = 0
    · simp [zero]
    · have ee := square_nonnegative e
      have nz : e*e ≠ 0 := by simp [zero]
      have w := h (-(d+1)*e) 1
      have eq : 0*(-(d+1)*e)*(-(d+1)*e) + 2*e*(-(d+1)*e)*1 + d*1*1 =
          d - 2*((d+1)*(e*e)) := by grind
      rw [eq] at w
      have bad := Int.mul_le_mul_of_nonneg_left (a:=1) (b:=e*e) (c:=d+1) (by omega) (by omega)
      omega

def PSD (C Q X A p s : Int) : Prop := ∀ u v w : Int,
    0 ≤ C*u*u + Q*v*v + X*w*w + 2*A*u*v + 2*p*u*w + 2*s*v*w

theorem psd_zero : PSD 0 0 0 0 0 0 := by intro u v w; simp

theorem psd_step {C Q X A p s : Int} (h : PSD C Q X A p s) (c q x : Int) :
    PSD (C+c*c) (Q+q*q) (X+x*x) (A+c*q) (p+c*x) (s+q*x) := by
  intro u v w
  have g := Int.add_nonneg (h u v w) (square_nonnegative (c*u + q*v + x*w))
  grind

theorem chord_gram {C Q X A p s R : Int} (cp : 0 < C)
    (h : PSD C Q X A p s) (big : X ≤ R) :
    (C*s-A*p)*(C*s-A*p) ≤ (C*Q-A*A)*(C*R-p*p) := by
  apply gram2
  intro v w
  have g := h (-(A*v+p*w)) (C*v) (C*w)
  have eq : C*(-(A*v+p*w))*(-(A*v+p*w)) + Q*(C*v)*(C*v) + X*(C*w)*(C*w)
      + 2*A*(-(A*v+p*w))*(C*v) + 2*p*(-(A*v+p*w))*(C*w) + 2*s*(C*v)*(C*w)
      = C*((C*Q-A*A)*v*v + 2*(C*s-A*p)*v*w + (C*X-p*p)*w*w) := by grind
  rw [eq] at g
  have ge := Int.le_of_mul_le_mul_left (a:=C) (b:=0)
    (c:=(C*Q-A*A)*v*v + 2*(C*s-A*p)*v*w + (C*X-p*p)*w*w) (by simpa using g) cp
  have more := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_left big (Int.le_of_lt cp)) (square_nonnegative w)
  grind

theorem chord_floor {C Q X A p s R root : Int} (cp : 0 < C)
    (h : PSD C Q X A p s) (big : X ≤ R) (nonneg : 0 ≤ root)
    (cut : (C*Q-A*A)*(C*R-p*p) < (root+1)*(root+1)) :
    s ≤ (A*p + root) / C := by
  have g := chord_gram cp h big
  apply (Int.le_ediv_iff_mul_le cp).mpr
  rw [Int.mul_comm s C]
  by_cases good : C*s-A*p ≤ root
  · omega
  · have bad := Int.mul_self_le_mul_self (a:=root+1) (b:=C*s-A*p) (by omega) (by omega)
    omega

def precedes (x y : Int × Nat) : Bool :=
  decide (x.1 > y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2))

theorem prune_ties (s u tau : Int) (i m j : Nat)
    (score : s ≤ u) (least : m ≤ i)
    (cut : u < tau ∨ (u = tau ∧ j ≤ m)) :
    precedes (tau,j) (s,i) = true := by
  simp [precedes]
  omega

def canonical (xs : List (Int × Nat)) := xs.mergeSort precedes

theorem hot_cold (xs ys : List (Int × Nat)) (live : (Int × Nat) → Bool)
    (permuted : (xs.filter live).Perm ys) (k : Nat) :
    (canonical (xs.filter live)).take k = (canonical ys).take k := by
  have tr : ∀ a b c, precedes a b = true → precedes b c = true → precedes a c = true := by
    simp [precedes]; intros; omega
  have tot : ∀ a b, (precedes a b || precedes b a) = true := by
    simp [precedes]; intros; omega
  have perm := (List.mergeSort_perm (xs.filter live) precedes).trans
    (permuted.trans (List.mergeSort_perm ys precedes).symm)
  have eq := List.Perm.eq_of_pairwise (le:=fun a b => precedes a b = true)
    (by intro a b _ _ hab hba; simp [precedes] at hab hba; exact Prod.ext (by omega) (by omega))
    (List.pairwise_mergeSort tr tot _) (List.pairwise_mergeSort tr tot _) perm
  exact congrArg (List.take k) eq

theorem sticky (denied more : Nat → Prop) (i : Nat) (gone : denied i) :
    ¬ (¬ (denied i ∨ more i)) := fun permitted => permitted (.inl gone)

-- The integer endpoint certificate can also be used independently of isqrt.
-- k is the first forbidden score, e the nearer endpoint of the projection range.
theorem interval_cut {C Q X A p s R e k : Int} (cp : 0 < C)
    (h : PSD C Q X A p s) (big : X ≤ R) (b : 0 ≤ C*Q-A*A)
    (up : 0 ≤ C*k-A*e) (side : 0 ≤ (Q*e-A*k)*(p-e))
    (separate : (C*Q-A*A)*(C*R-e*e) < (C*k-A*e)*(C*k-A*e)) :
    s < k := by
  have g := chord_gram cp h big
  by_cases win : s < k
  · exact win
  have v := Int.mul_nonneg up (show 0 ≤ s-k by omega)
  have w := Int.mul_nonneg (show 0 ≤ 2*C by omega) (Int.add_nonneg v side)
  have y := Int.mul_nonneg b (square_nonnegative (p-e))
  have z := square_nonnegative (C*(s-k)-A*(p-e))
  have eq : (C*s-A*p)*(C*s-A*p) - (C*Q-A*A)*(C*R-p*p) =
      (C*k-A*e)*(C*k-A*e) - (C*Q-A*A)*(C*R-e*e)
      + 2*C*((C*k-A*e)*(s-k)+(Q*e-A*k)*(p-e))
      + (C*Q-A*A)*((p-e)*(p-e))
      + (C*(s-k)-A*(p-e))*(C*(s-k)-A*(p-e)) := by grind
  omega

-- Disjoint-block CHORD summation soundness: summing valid per-block integer upper
-- bounds yields a valid upper bound on the full inner product.
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

theorem block_chord_sum :
    ∀ (scores bounds : List Int),
      scores.length = bounds.length →
      (∀ i (h1 : i < scores.length) (h2 : i < bounds.length), scores[i]'h1 ≤ bounds[i]'h2) →
      sumInt scores ≤ sumInt bounds
  | [], [], _, _ => by simp [sumInt]
  | s :: ss, u :: us, hlen, hle => by
    have h0 : s ≤ u := hle 0 (by simp) (by simp)
    have hrest : sumInt ss ≤ sumInt us :=
      block_chord_sum ss us (by simpa using hlen) (fun i h1 h2 =>
        hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    simp only [sumInt]
    omega
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

-- Prefix-tail exact integer Cauchy-Schwarz soundness:
-- splitting q @ x = head + tail where tail satisfies PSD and X_tail <= R_tail.
theorem prefix_tail_bound {head tail Q X R root : Int}
    (h : PSD 1 Q X 0 0 tail) (big : X ≤ R) (nonneg : 0 ≤ root)
    (cut : Q * R < (root + 1) * (root + 1)) :
    head + tail ≤ head + root := by
  have g := chord_gram (cp := by decide) h big
  simp at g
  by_cases ok : tail ≤ root
  · omega
  · have bad := Int.mul_self_le_mul_self (a := root + 1) (b := tail) (by omega) (by omega)
    omega

-- Coordinate-box upper bound soundness for a single coordinate and summed head prefix.
theorem box_coord_bound (q x lo hi : Int) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    q * x ≤ max (q * lo) (q * hi) := by
  by_cases hq : 0 ≤ q
  · have h1 := Int.mul_le_mul_of_nonneg_left hhi hq
    exact Int.le_trans h1 (Int.le_max_right _ _)
  · have hq' : 0 ≤ -q := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left hlo hq'
    have h2 : q * x ≤ q * lo := by grind
    exact Int.le_trans h2 (Int.le_max_left _ _)

theorem box_head_bound :
    ∀ (qs xs los his : List Int),
      qs.length = xs.length →
      xs.length = los.length →
      los.length = his.length →
      (∀ i (hx : i < xs.length) (hlo : i < los.length) (hhi : i < his.length),
        los[i]'hlo ≤ xs[i]'hx ∧ xs[i]'hx ≤ his[i]'hhi) →
      inner (qs.zip xs) ≤
        sumInt ((qs.zip los).zipWith (fun ql h => max (ql.1 * ql.2) (ql.1 * h)) his)
  | [], [], [], [], _, _, _, _ => by simp [inner, sumInt]
  | q :: qs, x :: xs, lo :: los, hi :: his, h1, h2, h3, hbounds => by
    obtain ⟨hb1, hb2⟩ := hbounds 0 (by simp) (by simp) (by simp)
    have hcoord := box_coord_bound q x lo hi hb1 hb2
    have hrest := box_head_bound qs xs los his (by simpa using h1) (by simpa using h2)
      (by simpa using h3) (fun i hx hlo hhi =>
        hbounds (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hlo) (Nat.succ_lt_succ hhi))
    simp only [List.zip_cons_cons, inner, List.zipWith_cons_cons, sumInt]
    omega
  | [], _ :: _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3, _ => by simp at h3

-- Shift-adaptive hi8 exact integer decomposition upper bound soundness:
-- For q = sq * qH + rQ and x = sx * xH + rX with non-negative shifts sx, sq,
-- inner (q, x) <= (sx * sq) * (qH . xH) + sx * b1 + b2.
theorem hi8_shift_bound
    {sx sq qH_xH rQ_xH q_rX b1 b2 : Int}
    (hsx : 0 ≤ sx) (hb1 : rQ_xH ≤ b1) (hb2 : q_rX ≤ b2) :
    (sx * sq) * qH_xH + sx * rQ_xH + q_rX ≤ (sx * sq) * qH_xH + sx * b1 + b2 := by
  have hm := Int.mul_le_mul_of_nonneg_left hb1 hsx
  omega

#print axioms interval_cut
#print axioms dot64
#print axioms psd_zero
#print axioms psd_step
#print axioms chord_gram
#print axioms chord_floor
#print axioms prune_ties
#print axioms hot_cold
#print axioms sticky
#print axioms block_chord_sum
#print axioms prefix_tail_bound
#print axioms box_coord_bound
#print axioms box_head_bound
#print axioms hi8_shift_bound

end JubileeChordD01
