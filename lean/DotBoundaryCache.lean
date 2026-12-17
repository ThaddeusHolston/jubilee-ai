import Init

/- V4-M32. A leaf consumes an incoming bit and emits one bit.
   Words are lists of digits 0 and 1. Only the specification carries words. -/
namespace M32

abbrev Word := List Nat
abbrev Weights := Bool → Bool → Int
structure Cell where
  cost : Int
  word : Word
deriving DecidableEq

def Before (x y : Cell) : Prop :=
  x.cost < y.cost ∨ (x.cost = y.cost ∧ x.word ≤ y.word)

instance (x y : Cell) : Decidable (Before x y) := by unfold Before; infer_instance

private theorem reflB (a : Cell) : Before a a :=
  .inr ⟨rfl, List.le_refl _⟩

private theorem transB {a b c : Cell} (x : Before a b) (y : Before b c) :
    Before a c := by
  rcases x with x | ⟨x, u⟩ <;> rcases y with y | ⟨y, v⟩
  · left; omega
  · left; omega
  · left; omega
  · exact .inr ⟨x.trans y, List.le_trans u v⟩

private theorem antisymmB {a b : Cell} (x : Before a b) (y : Before b a) : a = b := by
  rcases x with x | ⟨x, u⟩ <;> rcases y with y | ⟨y, v⟩
  · omega
  · omega
  · omega
  · have h := List.le_antisymm u v
    cases a; cases b; simp_all

private theorem totalB (a b : Cell) : Before a b ∨ Before b a := by
  by_cases h : a.cost = b.cost
  · rcases List.le_total a.word b.word with u | u
    · exact .inl (.inr ⟨h, u⟩)
    · exact .inr (.inr ⟨h.symm, u⟩)
  · unfold Before
    omega

/-- A different prefix of the same length decides the entire tie. -/
theorem prefix_rule (a b u v : Word) (len : a.length = b.length) :
    a ++ u ≤ b ++ v ↔ (if a = b then u ≤ v else a ≤ b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp
    | cons => simp at len
  | cons x a ih =>
    cases b with
    | nil => simp at len
    | cons y b =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.cons_append, List.cons_le_cons_iff, List.cons.injEq]
      by_cases h : x = y
      · subst y; simp [ih b len]
      · simp [h]

def cat (x y : Cell) : Cell := ⟨x.cost + y.cost, x.word ++ y.word⟩

private theorem cat_assoc (a b c : Cell) : cat (cat a b) c = cat a (cat b c) := by
  simp [cat, Int.add_assoc, List.append_assoc]

private theorem monoCat {a b u v : Cell} (len : a.word.length = b.word.length)
    (x : Before a b) (y : Before u v) : Before (cat a u) (cat b v) := by
  simp only [Before, cat]
  rcases x with x | ⟨x, s⟩ <;> rcases y with y | ⟨y, t⟩
  · left; omega
  · left; omega
  · left; omega
  · refine .inr ⟨by omega, (prefix_rule _ _ _ _ len).mpr ?_⟩
    split <;> assumption

abbrev Table := Bool → Bool → Cell
def Good (a : Table) (n : Nat) : Prop :=
  ∀ i j, (a i j).word.length = n ∧ (a i j).word.getLast? = some j.toNat

def single (w : Weights) : Table := fun i j => ⟨w i j, [j.toNat]⟩

def win (a b : Cell) : Bool := if Before a b then false else true
def best (f : Bool → Cell) := f (win (f false) (f true))

private theorem best_le (f : Bool → Cell) (k : Bool) : Before (best f) (f k) := by
  unfold best win
  split
  · rename_i h; cases k; exact reflB _; exact h
  · rename_i h; cases k; exact (totalB _ _).resolve_left h; exact reflB _

def pair (a b : Table) (i j k : Bool) := cat (a i k) (b k j)
def mul (a b : Table) : Table := fun i j => best (pair a b i j)

private theorem unpack (a b : Table) (i j : Bool) :
    ∃ k, mul a b i j = cat (a i k) (b k j) :=
  ⟨win (pair a b i j false) (pair a b i j true), rfl⟩

private theorem bound (a b : Table) (i j k : Bool) :
    Before (mul a b i j) (cat (a i k) (b k j)) := best_le (pair a b i j) k

theorem mul_good {a b : Table} {m n : Nat} (ha : Good a m) (hb : Good b n) :
    Good (mul a b) (m+n) := by
  intro i j
  obtain ⟨k, eq⟩ := unpack a b i j
  rw [eq]
  simp [cat, (ha i k).1, (hb k j).1, List.getLast?_append, (hb k j).2, Option.or]

/-- Equality includes the canonical word for each pair of boundaries. -/
theorem mul_assoc {a b : Table} (c : Table) {m n : Nat} (ha : Good a m) (hb : Good b n) :
    mul (mul a b) c = mul a (mul b c) := by
  funext i j
  apply antisymmB
  · obtain ⟨k, e⟩ := unpack a (mul b c) i j
    obtain ⟨l, f⟩ := unpack b c k j
    rw [e, f, ← cat_assoc]
    apply transB (bound _ _ i j l)
    apply monoCat _ (bound _ _ i l k) (reflB _)
    simp [cat, (mul_good ha hb i l).1, (ha i k).1, (hb k l).1]
  · obtain ⟨l, e⟩ := unpack (mul a b) c i j
    obtain ⟨k, f⟩ := unpack a b i l
    rw [e, f, cat_assoc]
    exact transB (bound _ _ i j k) (monoCat rfl (reflB _) (bound _ _ k j l))

inductive Chain where
  | tip (w : Weights)
  | fork (l r : Chain)

def size : Chain → Nat
  | .tip _ => 1
  | .fork l r => size l + size r

def solve : Chain → Table
  | .tip w => single w
  | .fork l r => mul (solve l) (solve r)

theorem solve_good (t : Chain) : Good (solve t) (size t) := by
  induction t with
  | tip w => intro i j; exact ⟨rfl, rfl⟩
  | fork l r a b => exact mul_good a b

/-- Feasibility uses arbitrary seams, without a minimizing operation. -/
def Feasible : Chain → Bool → Bool → Cell → Prop
  | .tip w, i, j, z => z = single w i j
  | .fork l r, i, j, z => ∃ k x y,
      Feasible l i k x ∧ Feasible r k j y ∧ z = cat x y

private theorem feasible_len {t : Chain} {i j : Bool} {z : Cell}
    (h : Feasible t i j z) : z.word.length = size t := by
  induction t generalizing i j z with
  | tip w => rw [Feasible] at h; rw [h]; rfl
  | fork l r a b =>
    obtain ⟨_, _, _, u, v, eq⟩ := h
    simp [eq, cat, size, a u, b v]

theorem optimal (t : Chain) (i j : Bool) :
    Feasible t i j (solve t i j) ∧
    ∀ z, Feasible t i j z → Before (solve t i j) z := by
  induction t generalizing i j with
  | tip w =>
    refine ⟨rfl, ?_⟩
    intro z h
    rw [Feasible] at h
    rw [h]; exact reflB _
  | fork l r a b =>
    rw [solve]
    constructor
    · obtain ⟨k, eq⟩ := unpack (solve l) (solve r) i j
      exact ⟨k, _, _, (a i k).1, (b k j).1, eq⟩
    · intro z h
      obtain ⟨k, x, y, u, v, eq⟩ := h
      rw [eq]
      exact transB (bound _ _ i j k)
        (monoCat ((solve_good l i k).1.trans (feasible_len u).symm)
          ((a i k).2 x u) ((b k j).2 y v))

theorem free_end (t : Chain) (i : Bool) :
    (∃ j, Feasible t i j (best (solve t i))) ∧
    ∀ j z, Feasible t i j z → Before (best (solve t i)) z :=
  ⟨⟨_, (optimal t i _).1⟩, fun j z h => transB (best_le _ j) ((optimal t i j).2 z h)⟩

/- Four cost lanes, four head digits, two order bits. A fork stores four
   additional seam bits for optional traceback. -/
structure Summary where
  cost : Weights
  head : Bool → Bool → Nat
  dir : Bool → Bool

def orderBit (u v : Word) : Bool := if u ≤ v then false else true

def pack (a : Table) : Summary :=
  ⟨fun i j => (a i j).cost, fun i j => (a i j).word.headD 0,
    fun i => orderBit (a i false).word (a i true).word⟩

def lower (x y : Int) (tie : Bool) : Bool := if x = y then tie else decide (y < x)
def close (a : Summary) (i : Bool) : Bool :=
  lower (a.cost i false) (a.cost i true) (a.dir i)

private theorem win_eq (x y : Cell) :
    win x y = lower x.cost y.cost (orderBit x.word y.word) := by
  unfold win lower Before orderBit
  by_cases h : x.cost = y.cost
  · simp [h]
  · by_cases e : y.cost < x.cost
    · simp [h, e, show ¬x.cost < y.cost by omega]
    · simp [h, e, show x.cost < y.cost by omega]

theorem finish_eq (a : Table) (i : Bool) : a i (close (pack a) i) = best (a i) := by
  rw [best, win_eq]; rfl

def seam (a b : Summary) (i j : Bool) : Bool :=
  lower (a.cost i false + b.cost false j) (a.cost i true + b.cost true j) (a.dir i)

private theorem distinct {a : Table} {n : Nat} (ha : Good a n) (i : Bool) :
    (a i false).word ≠ (a i true).word := by
  intro e
  have h := (ha i false).2
  rw [e, (ha i true).2] at h
  contradiction

/-- A tie at a seam needs only the left row's order bit. -/
theorem seam_eq {a : Table} {n : Nat} (ha : Good a n) (b : Table) (i j : Bool) :
    mul a b i j = cat (a i (seam (pack a) (pack b) i j))
                      (b (seam (pack a) (pack b) i j) j) := by
  have h := prefix_rule _ _ (b false j).word (b true j).word
    ((ha i false).1.trans (ha i true).1.symm)
  rw [ite_eq_right (distinct ha i)] at h
  rw [mul, best, win_eq]
  simp only [pair, cat, orderBit, h, seam, pack]

def nextDir (a b : Summary) (i : Bool) : Bool :=
  match seam a b i false, seam a b i true with
  | false, false => b.dir false
  | true, true => b.dir true
  | false, true => a.dir i
  | true, false => !(a.dir i)

private theorem reverseBit {u v : Word} (ne : u ≠ v) :
    orderBit v u = !(orderBit u v) := by
  unfold orderBit
  by_cases h : u ≤ v
  · have e : ¬v ≤ u := fun g => ne (List.le_antisymm h g)
    simp [h, e]
  · simp [h, (List.le_total _ _).resolve_left h]

private theorem dir_eq {a : Table} {n : Nat} (ha : Good a n) (b : Table) (i : Bool) :
    (pack (mul a b)).dir i = nextDir (pack a) (pack b) i := by
  change orderBit (mul a b i false).word (mul a b i true).word = _
  rw [seam_eq ha, seam_eq ha]
  unfold nextDir
  cases s : seam (pack a) (pack b) i false <;>
    cases t : seam (pack a) (pack b) i true
  · simp [cat, orderBit, prefix_rule _ _ _ _ rfl, pack]
  · have e := prefix_rule _ _ (b false false).word (b true true).word
      ((ha i false).1.trans (ha i true).1.symm)
    simp [cat, orderBit, pack, e, distinct ha i]
  · have e := prefix_rule _ _ (b true false).word (b false true).word
      ((ha i true).1.trans (ha i false).1.symm)
    have h := reverseBit (distinct ha i)
    simp [cat, orderBit, pack, e, (distinct ha i).symm] at h ⊢
    exact h
  · simp [cat, orderBit, prefix_rule _ _ _ _ rfl, pack]

def combine (a b : Summary) : Summary :=
  ⟨fun i j => let k := seam a b i j; a.cost i k + b.cost k j,
   fun i j => a.head i (seam a b i j), nextDir a b⟩

private theorem firstCat (x y : Cell) (j : Bool) (h : x.word.getLast? = some j.toNat) :
    (cat x y).word.headD 0 = x.word.headD 0 := by
  cases e : x.word with
  | nil => simp [e] at h
  | cons => simp [cat, e]

/-- Closed, fixed-size composition on the image of exact boundary tables. -/
theorem compressed {a : Table} {n : Nat} (ha : Good a n) (b : Table) :
    combine (pack a) (pack b) = pack (mul a b) := by
  have val : (pack (mul a b)).cost = (combine (pack a) (pack b)).cost := by
    funext i j
    change (mul a b i j).cost = _
    rw [seam_eq ha]; rfl
  have hd : (pack (mul a b)).head = (combine (pack a) (pack b)).head := by
    funext i j
    change (mul a b i j).word.headD 0 = _
    rw [seam_eq ha]
    exact firstCat _ _ _ (ha i _).2
  have dr : (pack (mul a b)).dir = (combine (pack a) (pack b)).dir :=
    funext (dir_eq ha b)
  have ext : ∀ x y : Summary, x.cost = y.cost → x.head = y.head → x.dir = y.dir → x = y := by
    intro x y
    cases x; cases y
    simp
    exact fun e f g => ⟨e,f,g⟩
  exact ext _ _ val.symm hd.symm dr.symm

theorem compressed_assoc {a b : Table} (c : Table) {m n : Nat}
    (ha : Good a m) (hb : Good b n) :
    combine (combine (pack a) (pack b)) (pack c) =
      combine (pack a) (combine (pack b) (pack c)) := by
  rw [compressed ha, compressed (mul_good ha hb), compressed hb, compressed ha,
    mul_assoc c ha hb]

inductive Store where
  | leaf (s : Summary)
  | branch (s : Summary) (split : Bool → Bool → Bool) (l r : Store)

def top : Store → Summary
  | .leaf s => s
  | .branch s _ _ _ => s

def link (l r : Store) : Store :=
  .branch (combine (top l) (top r)) (seam (top l) (top r)) l r

def build : Chain → Store
  | .tip w => .leaf (pack (single w))
  | .fork l r => link (build l) (build r)

def decode : Store → Bool → Bool → Word
  | .leaf _, _, j => [j.toNat]
  | .branch _ split l r, i, j =>
    let k := split i j
    decode l i k ++ decode r k j

theorem top_eq (t : Chain) : top (build t) = pack (solve t) := by
  induction t with
  | tip => rfl
  | fork l r a b =>
    change combine (top (build l)) (top (build r)) = pack (mul (solve l) (solve r))
    rw [a, b, compressed (solve_good l)]

theorem reconstruct (t : Chain) (i j : Bool) :
    decode (build t) i j = (solve t i j).word := by
  induction t generalizing i j with
  | tip => rfl
  | fork l r a b =>
    simp only [build, link, decode, a, b, top_eq, solve]
    rw [seam_eq (solve_good l)]; rfl

def query (s : Summary) (i : Bool) := s.head i (close s i)

theorem first_exact (t : Chain) (i : Bool) :
    query (top (build t)) i = (best (solve t i)).word.headD 0 := by
  rw [query, top_eq, ← finish_eq]; rfl

/-- A Boolean address follows one child at each fork. -/
def replace : Chain → List Bool → Weights → Chain
  | .tip _, _, w => .tip w
  | .fork l r, [], _ => .fork l r
  | .fork l r, false :: p, w => .fork (replace l p w) r
  | .fork l r, true :: p, w => .fork l (replace r p w)

def refresh : Store → List Bool → Weights → Store × Nat
  | .leaf _, _, w => (.leaf (pack (single w)), 1)
  | .branch s k l r, [], _ => (.branch s k l r, 0)
  | .branch _ _ l r, false :: p, w =>
    let (x, n) := refresh l p w
    (link x r, n+1)
  | .branch _ _ l r, true :: p, w =>
    let (x, n) := refresh r p w
    (link l x, n+1)

def Perfect : Chain → Nat → Prop
  | .tip _, h => h = 0
  | .fork _ _, 0 => False
  | .fork l r, h+1 => Perfect l h ∧ Perfect r h

theorem width {t : Chain} {h : Nat} (ok : Perfect t h) : size t = 2^h := by
  induction t generalizing h with
  | tip w => rw [Perfect] at ok; rw [ok]; rfl
  | fork l r a b =>
    cases h with
    | zero => exact False.elim ok
    | succ h =>
      rw [Perfect] at ok
      rw [size, a ok.1, b ok.2, Nat.pow_succ]; omega

/-- The entire refreshed tree equals a cold rebuild. Charge one record per write. -/
theorem hot_eq_cold (t : Chain) (h : Nat) (ok : Perfect t h)
    (p : List Bool) (len : p.length = h) (w : Weights) :
    refresh (build t) p w = (build (replace t p w), h+1) ∧ Perfect (replace t p w) h := by
  induction t generalizing h p with
  | tip a =>
    rw [Perfect] at ok
    subst h
    exact ⟨rfl, rfl⟩
  | fork l r a b =>
    cases h with
    | zero => exact False.elim ok
    | succ h =>
      rw [Perfect] at ok
      cases p with
      | nil => simp at len
      | cons d p =>
        have n := Nat.succ.inj len
        cases d
        · obtain ⟨eq, pr⟩ := a h ok.1 p n
          exact ⟨by simp only [build, replace, link, refresh, eq], pr, ok.2⟩
        · obtain ⟨eq, pr⟩ := b h ok.2 p n
          exact ⟨by simp only [build, replace, link, refresh, eq], ok.1, pr⟩

/- Change a single field from +1 to -1. Every internal wall has weight 2. -/
def pin (b : Bool) : Weights := fun _ j => if j = b then 0 else 1
def wall : Weights := fun i j => if i = j then 0 else 2

def shock (b : Bool) : Nat → Chain
  | 0 => .tip (pin b)
  | n+1 => .fork (shock b n) (.tip wall)

private theorem snoc (n k : Nat) :
    List.replicate n k ++ [k] = List.replicate (n+1) k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, ih, List.replicate_succ (n := n+1)]

private theorem zeroRoute (b i : Bool) (n : Nat) :
    Feasible (shock b n) i b ⟨0, List.replicate (n+1) b.toNat⟩ := by
  induction n with
  | zero => simp [shock, Feasible, single, pin]
  | succ n ih =>
    refine ⟨b, _, single wall b b, ih, rfl, ?_⟩
    simp [cat, single, wall, snoc]

private theorem rigid (b i j : Bool) (n : Nat) (z : Cell)
    (hz : Feasible (shock b n) i j z) :
    0 ≤ z.cost ∧ (z.cost = 0 → j = b ∧ z.word = List.replicate (n+1) b.toNat) := by
  induction n generalizing j z with
  | zero =>
    rw [shock, Feasible] at hz
    by_cases e : j = b <;> simp [hz, single, pin, e]
  | succ n ih =>
    obtain ⟨k, x, y, hx, hy, eq⟩ := hz
    rw [Feasible] at hy
    obtain ⟨nonneg, force⟩ := ih _ _ hx
    subst z
    subst y
    simp only [cat, single, wall]
    by_cases e : k = j
    · rw [ite_eq_left e, Int.add_zero]
      refine ⟨nonneg, fun h => ?_⟩
      obtain ⟨kb, word⟩ := force h
      rw [← e, kb, word, snoc]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right e]
      exact ⟨by omega, fun h => False.elim (by omega)⟩

theorem global_flip (b i : Bool) (n : Nat) :
    best (solve (shock b n) i) = ⟨0, List.replicate (n+1) b.toNat⟩ := by
  obtain ⟨⟨j, hz⟩, optimality⟩ := free_end (shock b n) i
  have low := optimality _ _ (zeroRoute b i n)
  obtain ⟨nn, eq⟩ := rigid _ _ _ _ _ hz
  let z := best (solve (shock b n) i)
  have h : z.cost = 0 := by
    change Before z _ at low
    change 0 ≤ z.cost at nn
    simp only [Before] at low
    omega
  have hword : z.word = _ := (eq h).2
  exact (show z = _ from by rw [← h, ← hword])

/-- Explicit writes at an arbitrary location, allowing redundant writes. -/
inductive Writes : Word → Word → Nat → Prop where
  | done (x : Word) : Writes x x 0
  | step (u v z : Word) (a b : Bool) (t : Nat)
      (tail : Writes (u ++ b.toNat :: v) z t) :
      Writes (u ++ a.toNat :: v) z (t+1)

private theorem write_bound {x y : Word} {k : Nat} (h : Writes x y k) :
    x.sum ≤ y.sum + k := by
  induction h with
  | done => simp
  | step u v z a b t _ ih =>
    cases a <;> cases b <;> simp [List.sum_append] at ih ⊢ <;> omega

private theorem units (n : Nat) (b : Bool) :
    (List.replicate n b.toNat).sum = if b then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih]; cases b <;> simp <;> omega

theorem output_lower (i : Bool) (n k : Nat)
    (h : Writes (best (solve (shock true n) i)).word
                (best (solve (shock false n) i)).word k) : n+1 ≤ k := by
  rw [global_flip, global_flip] at h
  have lim := write_bound h
  simp only [units] at lim
  simpa using lim


/- A known hot endpoint need not have balanced depth. -/
def front (h : Int) : Weights := fun _ j => if j then max h 0 - h else max h 0
def suffixCost (t : Chain) (j : Bool) := (best (solve t j)).cost

private theorem splitFirst (t : Chain) (w : Weights) (i : Bool) :
    best (solve (.fork (.tip w) t) i) =
      best (fun k => cat (single w i k) (best (solve t k))) := by
  let a := single w
  let b := solve t
  let f := fun k => cat (a i k) (best (b k))
  change best (mul a b i) = best f
  apply antisymmB
  · let k := win (f false) (f true)
    let j := win (b k false) (b k true)
    exact transB (best_le _ j) (bound a b i j k)
  · let j := win (mul a b i false) (mul a b i true)
    change Before (best f) (mul a b i j)
    obtain ⟨k, e⟩ := unpack a b i j
    rw [e]
    exact transB (best_le f k) (monoCat rfl (reflB _) (best_le (b k) j))

/-- Strict threshold, even if the suffix itself has ties. -/
theorem front_threshold (h : Int) (t : Chain) (i : Bool) :
    query (top (build (.fork (.tip (front h)) t))) i =
      (decide (suffixCost t true - suffixCost t false < h)).toNat := by
  rw [first_exact, splitFirst]
  let f := fun k => cat (single (front h) i k) (best (solve t k))
  have tie : (f false).word ≤ (f true).word :=
    List.cons_le_cons_iff.mpr (.inl (by decide))
  change (f (win (f false) (f true))).word.headD 0 = _
  by_cases e : suffixCost t true - suffixCost t false < h
  · have hlt : (f true).cost < (f false).cost := by
      simp only [suffixCost, f, cat, single, front, ↓reduceIte, Bool.false_eq_true] at e ⊢
      omega
    have no : ¬ Before (f false) (f true) := by unfold Before; omega
    rw [win, ite_eq_right no, decide_eq_true e]; rfl
  · have le : (f false).cost ≤ (f true).cost := by
      simp only [suffixCost, f, cat, single, front, ↓reduceIte, Bool.false_eq_true] at e ⊢
      omega
    have yes : Before (f false) (f true) := by
      rcases Int.lt_or_eq_of_le le with lt | eq
      · exact .inl lt
      · exact .inr ⟨eq, tie⟩
    rw [win, ite_eq_left yes, decide_eq_false e]; rfl

theorem front_refresh (h h' : Int) (t : Chain) :
    refresh (build (.fork (.tip (front h)) t)) [false] (front h') =
      (build (.fork (.tip (front h')) t), 2) := rfl

end M32

#print axioms M32.prefix_rule
#print axioms M32.mul_good
#print axioms M32.mul_assoc
#print axioms M32.solve_good
#print axioms M32.optimal
#print axioms M32.free_end
#print axioms M32.finish_eq
#print axioms M32.seam_eq
#print axioms M32.compressed
#print axioms M32.compressed_assoc
#print axioms M32.top_eq
#print axioms M32.reconstruct
#print axioms M32.first_exact
#print axioms M32.width
#print axioms M32.hot_eq_cold
#print axioms M32.global_flip
#print axioms M32.output_lower
#print axioms M32.front_threshold
#print axioms M32.front_refresh
