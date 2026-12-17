import Init

/-!
# V10-D01 • Local exact sharing and deadline obstructions

One integer coordinate. Tree shapes and addresses are public. A block has
one total and one signed contrast per fork. The proofs below count actual
changed cells. The scheduling lemmas are deterministic. Probability, bit
models, and the continuous-time optimization are developed in REPORT.md.
-/
set_option autoImplicit false
namespace Jubilee.V10.D01

inductive Data where
  | leaf (x : Int)
  | fork (l r : Data)

inductive Body where
  | tip
  | split (c : Int) (l r : Body)

def total : Data → Int
  | .leaf x => x
  | .fork l r => total l + total r

def pack : Data → Body
  | .leaf _ => .tip
  | .fork l r => .split (total l - total r) (pack l) (pack r)

def lookup : Data → List Bool → Option Int
  | .leaf x, [] => some x
  | .fork l _, false :: p => lookup l p
  | .fork _ r, true :: p => lookup r p
  | _, _ => none

def readAt : Body → Int → List Bool → Option Int
  | .tip, a, [] => some a
  | .split c l _, a, false :: p => readAt l ((a+c)/2) p
  | .split c _ r, a, true :: p => readAt r ((a-c)/2) p
  | _, _, _ => none

theorem local_inverse (a b : Int) :
    (a+b+(a-b))/2 = a ∧ (a+b-(a-b))/2 = b := by constructor <;> omega

theorem exact_read (t : Data) (p : List Bool) :
    readAt (pack t) (total t) p = lookup t p := by
  induction t generalizing p with
  | leaf x => cases p <;> rfl
  | fork l r il ir =>
    cases p with
    | nil => rfl
    | cons d p =>
      cases d
      · simp only [pack, total, readAt, lookup, (local_inverse (total l) (total r)).1]
        exact il p
      · simp only [pack, total, readAt, lookup, (local_inverse (total l) (total r)).2]
        exact ir p

def diff (x y : Int) : Nat := if x = y then 0 else 1

def distance : Body → Body → Nat
  | .split a l r, .split b u v => diff a b + distance l u + distance r v
  | _, _ => 0

theorem distance_self (x : Body) : distance x x = 0 := by
  induction x with
  | tip => rfl
  | split c l r il ir => simp [distance, diff, il, ir]

inductive Edit : Nat → Data → Data → Prop where
  | one {x y : Int} (ne : x ≠ y) : Edit 0 (.leaf x) (.leaf y)
  | goL {k : Nat} {l u : Data} (r : Data) (e : Edit k l u) :
      Edit (k+1) (.fork l r) (.fork u r)
  | goR {k : Nat} {r v : Data} (l : Data) (e : Edit k r v) :
      Edit (k+1) (.fork l r) (.fork l v)

theorem changed_contrasts {k : Nat} {t u : Data} (h : Edit k t u) :
    total t ≠ total u ∧ distance (pack t) (pack u) = k := by
  induction h with
  | one ne => exact ⟨ne, rfl⟩
  | @goL k l u r _ ih =>
    have hc : total l - total r ≠ total u - total r := by omega
    simp only [total, pack, distance, diff, ite_eq_right hc, distance_self, ih.2]
    constructor <;> omega
  | @goR k r v l _ ih =>
    have hc : total l - total r ≠ total l - total v := by omega
    simp only [total, pack, distance, diff, ite_eq_right hc, distance_self, ih.2]
    constructor <;> omega

theorem exact_block_writes {k : Nat} {t u : Data} (h : Edit k t u) :
    diff (total t) (total u) + distance (pack t) (pack u) = k+1 := by
  obtain ⟨hne, hd⟩ := changed_contrasts h
  rw [diff, ite_eq_right hne, hd, Nat.add_comm]

theorem survivor_invariant (t u : Data) (p : List Bool)
    (hp : lookup t p = lookup u p) :
    readAt (pack t) (total t) p = readAt (pack u) (total u) p := by
  rw [exact_read, exact_read, hp]

/-- Sum of the scaled residuals on any sublist, with external scale and total. -/
theorem scaled_sum (n s : Int) (xs : List Int) :
    (xs.map (fun x => n*x-s)).sum = n*xs.sum - (xs.length : Int)*s := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
      Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.mul_add]
    omega

/-- The omitted group can have any size. In particular one missing contrast
    is free, and dropping several leaves still exposes their aggregate. -/
theorem omitted_aggregate (gone live : List Int) (n s : Int)
    (hn : n = (gone.length : Int) + (live.length : Int))
    (hs : s = gone.sum + live.sum) :
    n*gone.sum = (gone.length : Int)*s - (live.map (fun x => n*x-s)).sum := by
  have key : n*gone.sum + n*live.sum =
      (gone.length : Int)*s + (live.length : Int)*s := by
    rw [← Int.mul_add, ← Int.add_mul, ← hs, ← hn]
  rw [scaled_sum]
  omega

/-- The anchor can be financed by one omitted last-level cell per group.
    'above' covers the rest of the original budget, possibly zero. -/
theorem anchor_budget (b groups leaf anchor above kept : Nat)
    (pay : anchor ≤ groups*leaf) (slack : kept ≤ above) :
    anchor + groups*(b*leaf) + kept ≤ groups*((b+1)*leaf) + above := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  omega

theorem planetary_budget :
    32768*(16+4) + 8*(4*32768) ≤ 16*(4*32768) ∧
    32768*(16+22) ≤ 2^21 ∧ 16384*(16+21) ≤ 2^20 := by decide

/-- The count in a fixed hierarchy when all b child records are materialized. -/
def eager (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => eager b k + b

theorem eager_count (b k : Nat) : eager b k = b*k := by
  induction k with
  | zero => simp [eager]
  | succ k ih => rw [eager, ih, Nat.mul_succ]

theorem planetary_instant :
    2^30 < 1500000000 ∧ 1500000000 ≤ 2^31 ∧ eager 2 31 = 62 ∧
    3^19 < 1500000000 ∧ 1500000000 ≤ 3^20 ∧ eager 3 20 = 60 := by decide

/- Every feasible natural branching and height pays at least sixty.
    The finite check concerns only b<60, j<30. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem planetary_optimal (b j : Nat) (hb : 2 ≤ b) (hh : 1500000000 ≤ b^j) :
    60 ≤ b*j := by
  have hp : j ≠ 0 := by
    intro he
    rw [he, Nat.pow_zero] at hh
    omega
  by_cases big : 60 ≤ b*j
  · exact big
  have bj : b ≤ b*j := by simpa using Nat.mul_le_mul_left b (show 1 ≤ j by omega)
  have two : 2*j ≤ b*j := Nat.mul_le_mul_right j hb
  have finite : ∀ a : Fin 60, ∀ t : Fin 30,
      a.val*t.val < 60 → a.val^t.val < 1500000000 := by decide +kernel
  have bad := finite ⟨b, by omega⟩ ⟨j, by omega⟩ (by change b*j < 60; omega)
  change b^j < 1500000000 at bad
  omega

/-! ## Sparse record lower bounds -/

/-- A local erasure must touch every coordinate where the old and cold
    representations disagree. Rewriting a coordinate twice cannot help. -/
def mismatch : List Nat → List Nat → Nat
  | x::xs, y::ys => (if x = y then 0 else 1) + mismatch xs ys
  | _, _ => 0

inductive Write : List Nat → List Nat → Prop where
  | front (a b : Nat) (xs : List Nat) : Write (a::xs) (b::xs)
  | later {xs ys : List Nat} (z : Nat) (h : Write xs ys) : Write (z::xs) (z::ys)

inductive Run : Nat → List Nat → List Nat → Prop where
  | stop (xs : List Nat) : Run 0 xs xs
  | step {n : Nat} {a b c : List Nat} (h : Write a b) (t : Run n b c) :
      Run (n+1) a c

theorem mismatch_self (a : List Nat) : mismatch a a = 0 := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [mismatch, ih]

theorem one_change {a b : List Nat} (h : Write a b) (c : List Nat) :
    mismatch a c ≤ mismatch b c + 1 := by
  induction h generalizing c with
  | front x y xs =>
    cases c with
    | nil => simp [mismatch]
    | cons z zs =>
      simp only [mismatch]
      split <;> split <;> omega
  | later z _ ih =>
    cases c with
    | nil => simp [mismatch]
    | cons w ws =>
      have k := ih ws
      simp only [mismatch]
      omega

theorem rewrite_converse {a b : List Nat} {n : Nat} (h : Run n a b) :
    mismatch a b ≤ n := by
  induction h with
  | stop xs => simp [mismatch_self]
  | @step n a b c h _ ih =>
    exact Nat.le_trans (one_change h c) (Nat.add_le_add_right ih 1)

/-- A one-cell edit in the first edge of an injective square forces the
    opposite edit to use that very same cell. Values need no algebra. -/
def onlyAt {I A : Type} (a b : I → A) (i : I) : Prop :=
  a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j

theorem opposite_edge {I A : Type} [DecidableEq I] {a b c d : I → A} {i j k l : I}
    (ab : onlyAt a b i) (bc : onlyAt b c j) (cd : onlyAt c d k)
    (da : onlyAt d a l) (ac : a ≠ c) (bd : b ≠ d) : i = k := by
  by_cases eq : i = k
  · exact eq
  exfalso
  by_cases ij : i = j
  · subst j
    have il : i = l := by
      by_cases u : i = l
      · exact u
      apply False.elim
      apply ac
      funext t
      by_cases e : t = i
      · subst t
        exact ((cd.2 i eq).trans (da.2 i u)).symm
      · exact (ab.2 t e).trans (bc.2 t e)
    subst l
    exact cd.1 ((bc.2 k (Ne.symm eq)).symm.trans
      ((ab.2 k (Ne.symm eq)).symm.trans (da.2 k (Ne.symm eq)).symm))
  · have il : i = l := by
      by_cases u : i = l
      · exact u
      exact False.elim (ab.1 (((bc.2 i ij).trans
        ((cd.2 i eq).trans (da.2 i u))).symm))
    subst l
    apply bd
    funext t
    by_cases e : t = i
    · subst t
      exact (bc.2 i ij).trans (cd.2 i eq)
    · exact ((da.2 t e).trans (ab.2 t e)).symm

theorem xor_decode (x y : Bool) : xor (xor x y) y = x := by
  cases x <;> cases y <;> decide

theorem xor_either_endpoint (x y : Bool) :
    xor (!x) y ≠ xor x y ∧ xor x (!y) ≠ xor x y := by
  cases x <;> cases y <;> decide

/-! ## Coupled refreshes -/

/-- Indicator for a child refreshing on its own. -/
def orphan (p c : Bool) : Nat := if c && !p then 1 else 0

def flag (x : Bool) : Nat := if x then 1 else 0

theorem edge_union (p c : Bool) :
    flag (p || c) = flag p + orphan p c := by
  cases p <;> cases c <;> decide

theorem separate_penalty (b np nc nx lp lc : Nat) (hp : lp ≤ np)
    (hc : lc ≤ nc) (hb : 1 ≤ b) (h : lp < np ∨ lc < nc ∨ 0 < nx) :
    b*(lp+lc)+1 ≤ b*(np+nc)+nx := by
  rcases h with h|h|h
  · have k := Nat.mul_le_mul_left b (show lp+lc+1 ≤ np+nc by omega)
    rw [Nat.mul_succ] at k
    omega
  · have k := Nat.mul_le_mul_left b (show lp+lc+1 ≤ np+nc by omega)
    rw [Nat.mul_succ] at k
    omega
  · have k := Nat.mul_le_mul_left b (show lp+lc ≤ np+nc by omega)
    omega

/-- On A B B A, two parent times cannot contain the lone B time.
    The inequalities allow arbitrary jitter and any common time unit. -/
theorem deadline_conflict (a u v d lag p q s : Nat)
    (left : a+lag < v) (right : u+lag < d)
    (first : p ≤ a+lag) (last : d ≤ q)
    (early : s ≤ u+lag) (late : v ≤ s) : s ≠ p ∧ s ≠ q := by constructor <;> omega

theorem abba_witness :
    (118 : Nat) ≤ 120 ∧ 120 ≤ 22+100 ∧
    (0 : Nat)+100 < 118 ∧ (22 : Nat)+100 < 140 ∧
    (22 : Nat) ≤ 100 ∧ (140 : Nat) ≤ 118+100 ∧
    2*(2+2+1)+1 = (11 : Nat) := by decide

/-- At the first deadline, a second branch is either left dirty or
    refreshed. One continuation forces an orphan, the other an extra batch. -/
theorem fork_dilemma (serve : Bool) (b : Nat) (hb : 1 ≤ b) :
    1 ≤ (if serve then 0 else 1) + (if serve then b else 0) := by
  cases serve <;> simp [hb]

/-- Slot inclusion gives a feasible physical deadline. Time is in ticks. -/
theorem grid_forward (start time finish width m : Nat)
    (h : start ≤ time) (h' : finish ≤ start+m*width) :
    finish ≤ time+m*width := by omega

/-- Rounding a shorter-latency service upward to a boundary is safe. -/
theorem grid_round (start time flush width k : Nat) (h : time ≤ start+width)
    (h' : flush ≤ time+k*width) :
    flush ≤ start+(k+1)*width := by
  rw [Nat.succ_mul]
  omega

/-- Cross-multiplied sandwich, after clearing a common denominator. -/
theorem grid_error (m w d : Nat) (hi : (m+1)*d ≤ (m+2)*w) :
    (m+1)*(d-w) ≤ w := by
  rw [Nat.mul_sub]
  rw [show m+2 = (m+1)+1 by rfl, Nat.succ_mul (m+1) w] at hi
  omega

/-- Finite minimum with a distinguished feasible action. -/
def bestCost (a : Nat) : List Nat → Nat
  | [] => a
  | v::vs => min v (bestCost a vs)

theorem bellman_min (a : Nat) (vs : List Nat) (w : Nat) :
    w ≤ bestCost a vs ↔ w ≤ a ∧ ∀ v ∈ vs, w ≤ v := by
  induction vs with
  | nil => simp [bestCost]
  | cons x xs ih =>
    simp only [bestCost, Nat.le_min, ih, List.forall_mem_cons]
    exact ⟨fun ⟨t,u,r⟩ => ⟨u,t,r⟩, fun ⟨u,t,r⟩ => ⟨t,u,r⟩⟩


/-- No sortedness or uniqueness assumption on refresh lists is needed. -/
def covers (ts : List Nat) (t : Nat) : Prop :=
  ∃ s ∈ ts, t ≤ s ∧ s ≤ t+100

def absent (s : Nat) : List Nat → Bool
  | [] => true
  | a::as => if s = a then false else absent s as

theorem absent_iff (s : Nat) (p : List Nat) : absent s p = true ↔ s ∉ p := by
  induction p with
  | nil => simp [absent]
  | cons a as ih =>
    by_cases h : s = a
    · simp [absent, h]
    · simp [absent, h, ih]

def outside (ts p : List Nat) : Nat :=
  (ts.filter (fun s => absent s p)).length

def work2 (p a b : List Nat) : Nat :=
  2*(p.length+a.length+b.length) + outside a p + outside b p

def feasibleABBA (p a b : List Nat) : Prop :=
  covers p 0 ∧ covers p 22 ∧ covers p 118 ∧ covers p 140 ∧
  covers a 0 ∧ covers a 140 ∧ covers b 22 ∧ covers b 118

theorem two_required {ts : List Nat} (f : covers ts 0) (l : covers ts 140) :
    2 ≤ ts.length := by
  obtain ⟨s, hs, _, us⟩ := f
  obtain ⟨t, ht, lt, _⟩ := l
  cases ts with
  | nil => simp at hs
  | cons x xs =>
    cases xs with
    | nil => simp at hs ht; omega
    | cons => simp

theorem middle_uncovered {p : List Nat} {u : Nat}
    (f : covers p 0) (l : covers p 140) (len : p.length = 2)
    (lo : 118 ≤ u) (hi : u ≤ 122) : u ∉ p := by
  obtain ⟨s, hs, _, us⟩ := f
  obtain ⟨t, ht, lt, _⟩ := l
  cases p with
  | nil => simp at len
  | cons x xs =>
    cases xs with
    | nil => simp at len
    | cons y ys =>
      have e : ys = [] := by simpa using len
      subst ys
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ht ⊢
      rcases hs with h|h <;> rcases ht with g|g <;> omega

theorem abba_lower (p a b : List Nat) (h : feasibleABBA p a b) :
    11 ≤ work2 p a b := by
  obtain ⟨f, _, _, l, af, al, bf, bl⟩ := h
  have hp := two_required f l
  have ha := two_required af al
  unfold work2
  cases b with
  | nil =>
    obtain ⟨s,hs,_⟩ := bf
    exact False.elim (List.not_mem_nil hs)
  | cons x xs =>
    cases xs with
    | cons y ys => simp only [List.length_cons]; omega
    | nil =>
      by_cases len : p.length = 2
      · obtain ⟨r,hr,_,ur⟩ := bf
        obtain ⟨s,hs,ls,_⟩ := bl
        simp only [List.mem_singleton] at hr hs
        subst r
        subst s
        have e := middle_uncovered (u := x) f l len ls ur
        have ho : outside [x] p = 1 := by
          unfold outside
          rw [List.filter_cons, (absent_iff x p).mpr e]
          rfl
        simp only [List.length_cons, List.length_nil, ho]
        omega
      · simp only [List.length_cons, List.length_nil]
        omega

theorem abba_attained :
    feasibleABBA [100,140] [100,140] [120] ∧
    work2 [100,140] [100,140] [120] = 11 := by
  exact ⟨⟨⟨100,.head _,by decide,by decide⟩, ⟨100,.head _,by decide,by decide⟩,
    ⟨140,.tail _ (.head _),by decide,by decide⟩, ⟨140,.tail _ (.head _),by decide,by decide⟩,
    ⟨100,.head _,by decide,by decide⟩, ⟨140,.tail _ (.head _),by decide,by decide⟩,
    ⟨120,.head _,by decide,by decide⟩, ⟨120,.head _,by decide,by decide⟩⟩,
    by decide⟩

/-- Telescoping is insensitive to the ages of intermediate references. -/
def unfoldPath (a : Int) : List Int → Int
  | [] => a
  | x::xs => unfoldPath (a+(x-a)) xs

theorem mixed_ages (a : Int) (xs : List Int) (leaf : Int) :
    unfoldPath a (xs ++ [leaf]) = leaf := by
  induction xs generalizing a with
  | nil => simp [unfoldPath]; omega
  | cons x xs ih =>
    simp only [List.cons_append, unfoldPath]
    exact ih _

/-- In the dyadic XOR construction a jump from height t to r uses
    rank r+1 steps on the low spine, or t-r+1 on a paired high rank. -/
def hops (t r : Nat) := if 2*r < t then r+1 else t-r+1

inductive Descent : Nat → Nat → Prop where
  | done (t : Nat) : Descent t 0
  | next {t r n : Nat} (smaller : r < t) (tail : Descent r n) :
      Descent t (hops t r + n)

theorem xor_depth {t n : Nat} (h : Descent t n) : n ≤ 2*t := by
  induction h with
  | done => omega
  | next _ _ ih => unfold hops; split <;> omega

theorem write_lift {a b : List Nat} {n : Nat} (z : Nat) (h : Run n a b) :
    Run n (z::a) (z::b) := by
  induction h with
  | stop => exact .stop _
  | step w _ ih => exact .step (.later z w) ih

/-- Every differing address can be changed once, with no price for reads. -/
theorem rewrite_attained (a b : List Nat) (h : a.length = b.length) :
    Run (mismatch a b) a b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .stop _
    | cons => exact False.elim (Nat.noConfusion h)
  | cons x xs ih =>
    cases b with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons y ys =>
      have t := write_lift y (ih ys (Nat.succ.inj h))
      by_cases eq : x = y
      · subst x
        rw [mismatch, ite_eq_left (Eq.refl y), Nat.zero_add]
        exact t
      · have s := Run.step (Write.front x y xs) t
        simp only [mismatch, ite_eq_right eq, Nat.add_comm 1]
        exact s

theorem power_strict {a b : Nat} (h : a < b) : 2^a < 2^b := by
  induction b with
  | zero => omega
  | succ k ih =>
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    by_cases e : a = k
    · subst a
      omega
    · have h' := ih (by omega)
      omega

/-- Cardinality core of the conditional leakage bound on a fixed support.
    A singleton output alphabet is allowed for a deterministic deletion. -/
theorem fixed_support_price (w r secrets : Nat)
    (cap : 2^secrets ≤ (2^w)^r) : secrets ≤ w*r := by
  rw [← Nat.pow_mul] at cap
  apply Nat.le_of_not_gt
  intro h
  have a := power_strict h
  omega

end Jubilee.V10.D01

#print axioms Jubilee.V10.D01.local_inverse
#print axioms Jubilee.V10.D01.exact_read
#print axioms Jubilee.V10.D01.distance_self
#print axioms Jubilee.V10.D01.changed_contrasts
#print axioms Jubilee.V10.D01.exact_block_writes
#print axioms Jubilee.V10.D01.survivor_invariant
#print axioms Jubilee.V10.D01.scaled_sum
#print axioms Jubilee.V10.D01.omitted_aggregate
#print axioms Jubilee.V10.D01.anchor_budget
#print axioms Jubilee.V10.D01.planetary_budget
#print axioms Jubilee.V10.D01.eager_count
#print axioms Jubilee.V10.D01.planetary_instant
#print axioms Jubilee.V10.D01.planetary_optimal
#print axioms Jubilee.V10.D01.mismatch_self
#print axioms Jubilee.V10.D01.one_change
#print axioms Jubilee.V10.D01.rewrite_converse
#print axioms Jubilee.V10.D01.opposite_edge
#print axioms Jubilee.V10.D01.xor_decode
#print axioms Jubilee.V10.D01.xor_either_endpoint
#print axioms Jubilee.V10.D01.edge_union
#print axioms Jubilee.V10.D01.separate_penalty
#print axioms Jubilee.V10.D01.deadline_conflict
#print axioms Jubilee.V10.D01.abba_witness
#print axioms Jubilee.V10.D01.fork_dilemma
#print axioms Jubilee.V10.D01.grid_forward
#print axioms Jubilee.V10.D01.grid_round
#print axioms Jubilee.V10.D01.grid_error
#print axioms Jubilee.V10.D01.bellman_min
#print axioms Jubilee.V10.D01.absent_iff
#print axioms Jubilee.V10.D01.two_required
#print axioms Jubilee.V10.D01.middle_uncovered
#print axioms Jubilee.V10.D01.abba_lower
#print axioms Jubilee.V10.D01.abba_attained
#print axioms Jubilee.V10.D01.mixed_ages
#print axioms Jubilee.V10.D01.xor_depth
#print axioms Jubilee.V10.D01.write_lift
#print axioms Jubilee.V10.D01.rewrite_attained
#print axioms Jubilee.V10.D01.power_strict
#print axioms Jubilee.V10.D01.fixed_support_price
