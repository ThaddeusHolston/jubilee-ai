-- SPDX-License-Identifier: Apache-2.0
import Init

namespace JubileeGhostRankD02

def rank (z : Int) (xs : List Int) : Nat :=
  1 + (xs.filter fun x => decide (z ≤ x)).length

theorem rank_perm {xs ys : List Int} (z : Int) (p : xs.Perm ys) :
    rank z xs = rank z ys := by
  unfold rank
  rw [(p.filter _).length_eq]

theorem canonical_survivors {a b x y : List Nat} (live : Nat → Bool)
    (p : (a.filter live).Perm b) (hx : x.Perm (a.filter live)) (hy : y.Perm b)
    (sx : x.Pairwise (· ≤ ·)) (sy : y.Pairwise (· ≤ ·)) : x = y := by
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ u v => Nat.le_antisymm u v)
    sx sy ((hx.trans p).trans hy.symm)

theorem sticky {dead dead' : Nat → Prop} (mono : ∀ i, dead i → dead' i)
    {i : Nat} (h : dead i) : ¬ (¬ dead' i) := fun f => f (mono i h)

theorem guard_veto (s b : Int) (h : s ≤ b) : s - b ≤ 0 := by omega

theorem isolated_no_transfer {z : Nat → Int} {live sub : Nat → Prop} {owner : Nat}
    (isolated : ∀ j, live j → j ≠ owner → z j ≤ 0)
    (subset : ∀ j, sub j → live j) (gone : ¬ sub owner) :
    ¬ ∃ j, sub j ∧ 0 < z j := by
  rintro ⟨j, hj, hz⟩
  have hne : j ≠ owner := by
    intro e
    exact gone (e ▸ hj)
  exact (Int.not_lt.mpr (isolated j (subset j hj) hne)) hz

theorem exact_signed (x : Int) (lo : -(2^47) ≤ x) (hi : x ≤ 2^47) :
    (BitVec.ofInt 64 x).toInt = x := by
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · omega
  · omega

def singleton (score : Nat → Int) (live : Nat → Prop) (c : Nat) :=
  live c ∧ ∀ b, live b → score b = score c → b = c

theorem singleton_persists {score : Nat → Int} {live sub : Nat → Prop} {c : Nat}
    (h : singleton score live c) (incl : ∀ b, sub b → live b) (hc : sub c) :
    singleton score sub c :=
  ⟨hc, fun b hb e => h.2 b (incl b hb) e⟩

-- Qualifying witnesses below range over the original singleton columns.
theorem unique_break {score : Nat → Int} {row i j : Nat} {z w : Int}
    (witness : ∃ c, c ≠ row ∧ w ≤ score c) (zw : z ≤ w)
    (lostI : ∀ c, c ≠ row → c ≠ i → score c < z)
    (lostJ : ∀ c, c ≠ row → c ≠ j → score c < z) : i = j := by
  obtain ⟨c, h, hw⟩ := witness
  have eqi : c = i := by
    by_cases he : c = i
    · exact he
    · have := lostI c h he
      omega
  have eqj : c = j := by
    by_cases he : c = j
    · exact he
    · have := lostJ c h he
      omega
  exact eqi.symm.trans eqj

-- Winners use distinct target labels 0..d-1 for the final d successful deletions.
def charges (w : List Nat) : Nat → Nat
  | 0 => 0
  | d+1 => charges w d + w.count d

def tri : Nat → Nat
  | 0 => 0
  | d+1 => tri d + (d+1)

theorem charges_cons (a : Nat) (w : List Nat) (d : Nat) :
    charges (a::w) d = charges w d + (if a < d then 1 else 0) := by
  induction d with
  | zero => simp [charges]
  | succ d ih =>
    simp only [charges, ih, List.count_cons, beq_iff_eq]
    split <;> split <;> split <;> omega

theorem one_charge (w : List Nat) (d : Nat) : charges w d ≤ w.length := by
  induction w with
  | nil =>
    induction d with
    | zero => simp [charges]
    | succ d ih =>
      rw [charges, List.count_nil, Nat.add_zero]
      exact ih
  | cons a w ih =>
    rw [charges_cons, List.length_cons]
    split <;> omega

theorem demand (w : List Nat) (d : Nat)
    (h : ∀ i, i < d → i+1 ≤ w.count i) : tri d ≤ charges w d := by
  induction d with
  | zero => simp [tri, charges]
  | succ d ih =>
    rw [tri, charges]
    exact Nat.add_le_add (ih fun i p => h i (by omega)) (h d (by omega))

theorem tri_twice (d : Nat) : 2 * tri d = d*d + d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [tri, Nat.left_distrib, ih]
    have e : (d+1)*(d+1) = d*d + d + (d+1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    rw [e]
    omega

-- k+d successes sorted by full score. Each of the last d cases has at most
-- k-1 preceding blockers left after deleting its column. The k+d-1 earlier
-- rows can each name at most one winner. Padding tags are outside [0,d).
theorem ghost_budget (k d : Nat) (w : List Nat)
    (length : w.length ≤ k+d-1)
    (passed : ∀ i, i < d → 1 + (k+i - w.count i) ≤ k) :
    d*d + d ≤ 2*(k+d-1) := by
  have h : ∀ i, i < d → i+1 ≤ w.count i := by
    intro i hi
    have := passed i hi
    omega
  have t := Nat.le_trans (demand w d h) (Nat.le_trans (one_charge w d) length)
  rw [← tri_twice]
  exact Nat.mul_le_mul_left 2 t

theorem exact_counterexample : rank 3 [0,0] = 1 ∧ rank 3 [3,0] = 2 := by decide

#print axioms rank_perm
#print axioms canonical_survivors
#print axioms sticky
#print axioms guard_veto
#print axioms isolated_no_transfer
#print axioms exact_signed
#print axioms singleton_persists
#print axioms unique_break
#print axioms ghost_budget
#print axioms exact_counterexample

end JubileeGhostRankD02
