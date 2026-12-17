import Init

/- V4-M20. Common-denominator mass units and integer prices.
A Bin groups outside responses with the same cost to the nearest surprise.
Ship records the mass sent into the surprise set and its minimum bill.
Unmoved mass stays in its row. A more expensive routing can only hurt. -/
namespace M20

structure Bin where
  cap : Nat
  price : Nat

def capacity : List Bin → Nat
  | [] => 0
  | b :: bs => b.cap + capacity bs

def sortedFrom (low : Nat) : List Bin → Prop
  | [] => True
  | b :: bs => low ≤ b.price ∧ sortedFrom b.price bs

inductive Ship : List Bin → Nat → Nat → Prop where
  | empty : Ship [] 0 0
  | send {b : Bin} {bs : List Bin} {x m c : Nat}
      (limit : x ≤ b.cap) (tail : Ship bs m c) :
      Ship (b :: bs) (x + m) (b.price * x + c)

theorem stay (bs : List Bin) : Ship bs 0 0 := by
  induction bs with
  | nil => exact .empty
  | cons b bs ih =>
    simpa only [Nat.mul_zero, Nat.zero_add] using
      (Ship.send (b := b) (Nat.zero_le _) ih)

theorem floor_cost {bs : List Bin} {m c l : Nat} (s : Ship bs m c)
    (h : sortedFrom l bs) : l * m ≤ c := by
  induction s generalizing l with
  | empty => exact Nat.le_refl _
  | @send b bs x m c _ tail ih =>
    obtain ⟨le, so⟩ := h
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right x le)
      (Nat.le_trans (Nat.mul_le_mul_right m le) (ih so))

-- Discrete supporting line through the constructed coupling at requested mass k.
def Support (bs : List Bin) (k c d : Nat) : Prop :=
  Ship bs k c ∧ ∀ m w, Ship bs m w → d*m + c ≤ w + d*k

theorem greedy_support (bs : List Bin) (l k : Nat) (so : sortedFrom l bs)
    (fits : k ≤ capacity bs) : ∃ c d, l ≤ d ∧ Support bs k c d := by
  induction bs generalizing l k with
  | nil =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero fits
    subst k
    refine ⟨0, l, Nat.le_refl _, .empty, ?_⟩
    intro m w s
    cases s
    simp
  | cons b bs ih =>
    obtain ⟨lo, rest⟩ := so
    by_cases first : k ≤ b.cap
    · refine ⟨b.price*k, b.price, lo, ?_, ?_⟩
      · simpa only [Nat.add_zero] using (Ship.send (b := b) first (stay bs))
      · intro m w s
        have f := floor_cost s (l := b.price) ⟨Nat.le_refl _, rest⟩
        exact Nat.add_le_add_right f _
    · rw [capacity] at fits
      obtain ⟨cost, d, hd, plan, dual⟩ := ih b.price (k - b.cap) rest (by omega)
      have split : b.cap + (k - b.cap) = k := by omega
      refine ⟨b.price*b.cap + cost, d, Nat.le_trans lo hd, ?_, ?_⟩
      · rw [← split]
        exact .send (Nat.le_refl _) plan
      · intro m w s
        cases s with
        | @send _ _ x r u hx sub =>
          have h := dual r u sub
          have gap := Nat.mul_le_mul_right (b.cap-x) hd
          rw [Nat.mul_sub, Nat.mul_sub] at gap
          have dx := Nat.mul_le_mul_left d hx
          have px := Nat.mul_le_mul_left b.price hx
          have idk := congrArg (fun t => d*t) split
          rw [Nat.mul_add] at idk
          rw [Nat.mul_add]
          omega

theorem minimum_bill {bs : List Bin} {k c d m w : Nat}
    (cert : Support bs k c d) (s : Ship bs m w) (more : k ≤ m) : c ≤ w := by
  have h := cert.2 m w s
  have t := Nat.mul_le_mul_left d more
  omega

-- Low and increment share a denominator den. base counts initial surprises.
def pay (n e low inc : Nat) := n*low + e*inc

theorem exact_stake {bs : List Bin} {k c d budget : Nat}
    (cert : Support bs k c d) (afford : c ≤ budget) (endBin : budget < c+d)
    (base low inc den : Nat) :
    (∀ m w, Ship bs m w → w ≤ budget →
      pay (base + capacity bs) (base+m) low inc ≤ (base + capacity bs)*den) ↔
    pay (base + capacity bs) (base+k) low inc ≤ (base + capacity bs)*den := by
  constructor
  · intro all
    exact all k c cert.1 afford
  · intro atK m w s cheap
    have h := cert.2 m w s
    have upper : m ≤ k := by
      apply Nat.le_of_not_lt
      intro bad
      have r := Nat.mul_le_mul_left d (show k+1 ≤ m by omega)
      rw [Nat.mul_succ] at r
      omega
    exact Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right inc (Nat.add_le_add_left upper base)) _) atK

-- If k = j+1 is the first unsafe inflow on this grid, c is the least
-- budget at which ANY coupling breaks the conditional expectation bound.
theorem first_violation {bs : List Bin} {j c d : Nat}
    (cert : Support bs (j+1) c d) (base low inc den budget : Nat)
    (safe : pay (base + capacity bs) (base+j) low inc ≤ (base + capacity bs)*den)
    (bad : (base + capacity bs)*den < pay (base + capacity bs) (base+(j+1)) low inc) :
    (∃ m w, Ship bs m w ∧ w ≤ budget ∧
      (base + capacity bs)*den < pay (base + capacity bs) (base+m) low inc) ↔
    c ≤ budget := by
  constructor
  · rintro ⟨m, w, s, hb, hi⟩
    have more : j+1 ≤ m := by
      apply Nat.le_of_not_lt
      intro no
      have h := Nat.mul_le_mul_right inc (Nat.add_le_add_left (show m ≤ j by omega) base)
      unfold pay at safe hi
      omega
    exact Nat.le_trans (minimum_bill cert s more) hb
  · intro hc
    exact ⟨j+1, c, cert.1, hc, bad⟩


-- Distances 1,3,5 to a singleton on the line. There are s additional
-- nominal surprise units. The stake pays 1/2 off the event and 3/2 on it.
def line (s : Nat) : List Bin := [⟨2*s, 1⟩, ⟨3*s, 3⟩, ⟨2*s, 5⟩]

theorem split_atom (s x : Nat) (hx : x ≤ 3*s) :
    Support (line s) (2*s+x) (2*s+3*x) 3 := by
  constructor
  · have p := Ship.send (b := ⟨2*s, 1⟩) (Nat.le_refl (2*s))
      (Ship.send (b := ⟨3*s, 3⟩) hx (stay [⟨2*s, 5⟩]))
    simpa [line] using p
  · intro m w p
    cases p with
    | send h1 p =>
      cases p with
      | send _ p =>
        cases p with
        | send _ p =>
          cases p
          simp only [Nat.add_zero, Nat.one_mul] at *
          omega

theorem line_boundary (s B : Nat) (hs : 0 < s) :
    Support (line s) (3*s) (5*s) 3 ∧
    ((∃ m w, Ship (line s) m w ∧ w ≤ B ∧ 16*s < pay (8*s) (s+m) 1 2) ↔
      5*s+3 ≤ B) := by
  have n : s + capacity (line s) = 8*s := by simp [line, capacity]; omega
  have edge := split_atom s s (by omega)
  rw [show 2*s+s = 3*s by omega, show 2*s+3*s = 5*s by omega] at edge
  refine ⟨edge, ?_⟩
  have next := split_atom s (s+1) (by omega)
  rw [show 2*s+(s+1) = 3*s+1 by omega, show 2*s+3*(s+1) = 5*s+3 by omega] at next
  have h := first_violation next s 1 2 2 B
    (by rw [n]; unfold pay; omega) (by rw [n]; unfold pay; omega)
  rw [n, show 8*s*2 = 16*s by omega] at h
  exact h



-- With equal sample sizes per cell, matching row AND column margins
-- force exactly the checkerboard form. The diagonal may be the high one.
theorem pooled_fiber (p a b c d : Nat)
    (r0 : a+b = 2*p) (r1 : c+d = 2*p)
    (c0 : a+c = 2*p) (_c1 : b+d = 2*p) (high : p ≤ a) :
    ∃ k, k ≤ p ∧ a = p+k ∧ b = p-k ∧ c = p-k ∧ d = p+k := by
  exact ⟨a-p, by omega, by omega, by omega, by omega, by omega⟩

theorem binary_support (n k : Nat) (h : k ≤ n) : Support [⟨n,1⟩] k k 1 := by
  constructor
  · simpa only [Nat.one_mul, Nat.add_zero] using
      (Ship.send (b := ⟨n,1⟩) h .empty)
  · intro m w s
    have a := floor_cost s (l := 1) ⟨Nat.le_refl _, trivial⟩
    omega

-- For the original 16/31 and 16 bet, the first violating cost is one
-- unit on EVERY 32*s grid. Thus there is no positive universal slack.
theorem scout_first_unit (s B : Nat) (hs : 0 < s) :
    (∃ m w, Ship [⟨31*s,1⟩] m w ∧ w ≤ B ∧
      32*s*31 < pay (32*s) (s+m) 16 480) ↔ 1 ≤ B := by
  have cert := binary_support (31*s) (0+1) (by omega)
  have n : s + capacity [⟨31*s,1⟩] = 32*s := by simp [capacity]; omega
  have t := first_violation cert s 16 480 31 B
    (by rw [n]; unfold pay; omega) (by rw [n]; unfold pay; omega)
  rw [n] at t
  exact t

-- Holding off-event payout 8/15 fixed, at radius 1/32 the largest
-- admissible increment (in fifteenths) is 112, hence high payout 8.
theorem repaired (inc : Nat) :
    (∀ m w, Ship [⟨31,1⟩] m w → w ≤ 1 → pay 32 (1+m) 8 inc ≤ 32*15) ↔
      inc ≤ 112 := by
  have h := exact_stake (binary_support 31 1 (by decide)) (budget := 1)
    (by decide) (by decide) 1 8 inc 15
  change (∀ m w, Ship [⟨31,1⟩] m w → w ≤ 1 → pay 32 (1+m) 8 inc ≤ 32*15) ↔
    pay 32 2 8 inc ≤ 32*15 at h
  rw [h]
  unfold pay
  omega


/- Finite stopping argument in common mass and wealth units. Child weights
are sums of leaf weights, so history-dependent branching is allowed. -/
inductive Tree where
  | leaf (mass wealth : Nat)
  | fork (wealth : Nat) (l r : Tree)

namespace Tree

def weight : Tree → Nat
  | leaf n _ => n
  | fork _ l r => weight l + weight r

def wealth : Tree → Nat
  | leaf _ w | fork w _ _ => w

def fair : Tree → Prop
  | leaf _ _ => True
  | fork w l r => fair l ∧ fair r ∧
      l.weight*l.wealth + r.weight*r.wealth ≤ (l.weight + r.weight)*w

def crossed (a : Nat) : Tree → Nat
  | leaf n w => if a ≤ w then n else 0
  | fork w l r => if a ≤ w then l.weight + r.weight else crossed a l + crossed a r

theorem stop_bound (a : Nat) (t : Tree) (h : t.fair) :
    t.crossed a * a ≤ t.weight * t.wealth := by
  induction t with
  | leaf n w =>
    rw [crossed, weight, wealth]
    split
    · exact Nat.mul_le_mul_left _ (by assumption)
    · simp
  | fork w l r il ir =>
    obtain ⟨hl, hr, cost⟩ := h
    rw [crossed, weight, wealth]
    split
    · exact Nat.mul_le_mul_left _ (by assumption)
    · rw [Nat.add_mul]
      exact Nat.le_trans (Nat.add_le_add (il hl) (ir hr)) cost

-- The first bit is fair. The second bit is read even on the zero-wealth
-- branch. Its pooled marginal is fair too. The selected mask here is 0.
def two (n k : Nat) :=
  fork 1 (fork 2 (leaf (n+k) 4) (leaf (n-k) 0))
         (fork 0 (leaf (n-k) 0) (leaf (n+k) 0))

-- n+k and n-k are mismatch counts out of 2n. Each row and each fixed
-- mask pool to 2n out of 4n. Diagonal and off-diagonal policies disagree.
theorem checkerboard (n k : Nat) (pos : 0 < k) (ok : k ≤ n) :
    (n+k)+(n-k) = 2*n ∧ (n-k)+(n+k) = 2*n ∧
    (n-k)+(n-k) < 2*n ∧ 2*n < (n+k)+(n+k) ∧
    (two n k).weight = 4*n ∧ (two n k).crossed 4 = n+k ∧
    (two n k).weight < (two n k).crossed 4 * 4 ∧
    ¬ (two n k).fair := by
  have mass : (two n k).weight = 4*n := by simp only [two, weight]; omega
  have hits : (two n k).crossed 4 = n+k := by simp [two, crossed]
  refine ⟨by omega, by omega, by omega, by omega, mass, hits, by omega, ?_⟩
  intro h
  have b := stop_bound 4 _ h
  change (two n k).crossed 4 * 4 ≤ (two n k).weight * 1 at b
  omega

-- Per history, send just one unit of mass across a unit-cost binary edge.
-- For every positive D this costs strictly less than 1/D after normalization.
theorem zero_infimum (D : Nat) (positive : 0 < D) :
    ∃ n, 0 < n ∧ D < 2*n ∧ Ship [⟨n, 1⟩] 1 1 ∧
      (two n 0).fair ∧ (two n 0).crossed 4 * 4 = (two n 0).weight ∧
      (two n 1).weight < (two n 1).crossed 4 * 4 := by
  refine ⟨D, positive, by omega, ?_, ?_, ?_, ?_⟩
  · exact Ship.send (b := ⟨D, 1⟩) (x := 1) positive .empty
  · simp [two, fair, weight, wealth]; omega
  · simp [two, crossed, weight]; omega
  · simp [two, crossed, weight]; omega

theorem tiny_witness : (two 2 1).weight = 8 ∧ (two 2 1).crossed 4 = 3 ∧
    (two 2 1).weight < 4 * (two 2 1).crossed 4 := by decide

end Tree

namespace Scout

-- At depth n the index m counts matches. A fresh denominator-b draw
-- has a mismatch symbols and b-a match symbols. Absorption counts all suffixes.
def layer (a b bar n left : Nat) (next : List Nat) : List Nat :=
  (List.range (n+1)).map fun m =>
    if bar * 31^m ≤ 16^n then b^left
    else if 4096 * 16^n ≤ 31^m then 0
    else a * next[m]?.getD 0 + (b-a) * next[m+1]?.getD 0

def table (a b bar n : Nat) : Nat → List Nat
  | 0 => layer a b bar n 0 []
  | k+1 => layer a b bar n (k+1) (table a b bar (n+1) k)

def hits (a b t h : Nat) := ((table a b (40*t*(t+1)) 0 h)[0]?).getD 0

def survive (a b h : Nat) :=
  let z := b^h
  (z - hits a b 1 h) * (z - hits a b 2 h) * (z - hits a b 3 h) * (z - hits a b 4 h)

theorem six :
    80 * hits 1 16 1 5 ≤ 16^5 ∧ hits 1 16 1 6 = 222841 ∧ 16^6 < 80 * hits 1 16 1 6 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem lifetime :
    19 * (16^18)^4 ≤ 20 * survive 1 16 18 ∧ 20 * survive 1 16 19 < 19 * (16^19)^4 := by
  decide +kernel

-- 1/32 mismatch under each pooled mask, 1/16 under the diagonal policy.
-- Counts are out of 32. The same true known is used in every cell.
theorem mask_selection :
    2+0 = (1:Nat)+1 ∧ 0+2 = (1:Nat)+1 ∧ 2+2 > (1:Nat)+1 ∧
    Ship [⟨31,1⟩] 1 1 ∧ pay 32 1 16 480 = 32*31 ∧
    32*31 < pay 32 2 16 480 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
  exact Ship.send (b := ⟨31,1⟩) (x := 1) (by decide) .empty

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

-- Exact sign checks for q on the billionth grid. No floating arithmetic.
theorem ticket_bracket :
    80 * hits 47281168 1000000000 1 128 < 1000000000^128 ∧
    1000000000^128 < 80 * hits 47281169 1000000000 1 128 := by
  decide +kernel

theorem stream_bracket :
    19 * (1000000000^128)^4 < 20 * survive 60672289 1000000000 128 ∧
    20 * survive 60672290 1000000000 128 < 19 * (1000000000^128)^4 := by
  decide +kernel

end Scout

end M20

#print axioms M20.stay
#print axioms M20.floor_cost
#print axioms M20.greedy_support
#print axioms M20.minimum_bill
#print axioms M20.exact_stake
#print axioms M20.first_violation
#print axioms M20.split_atom
#print axioms M20.line_boundary
#print axioms M20.pooled_fiber
#print axioms M20.binary_support
#print axioms M20.scout_first_unit
#print axioms M20.repaired
#print axioms M20.Tree.stop_bound
#print axioms M20.Tree.checkerboard
#print axioms M20.Tree.zero_infimum
#print axioms M20.Tree.tiny_witness
#print axioms M20.Scout.six
#print axioms M20.Scout.lifetime
#print axioms M20.Scout.mask_selection
#print axioms M20.Scout.ticket_bracket
#print axioms M20.Scout.stream_bracket
