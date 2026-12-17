import Init

/- V4-M35. Closed, structured, two-fence reduction IR. No foreign code. -/
namespace M35
set_option exponentiation.threshold 512
set_option maxHeartbeats 800000

def M : Nat := (2^24 - 1) * 2^253
def cap : Nat := 65536 * M
abbrev B : Nat := 2^23

structure Word where
  sign : Bool
  exp : Fin 256
  frac : Fin B

structure Acc where
  z : Int
  nan : Bool
  pos : Bool
  neg : Bool
  ordinary : Bool
  deriving DecidableEq

def zero : Acc := ⟨0,false,false,false,false⟩

def atom (w : Word) : Acc :=
  if w.exp.val = 255 then
    ⟨0, decide (w.frac.val ≠ 0), !w.sign, w.sign, true⟩
  else
    let a := if w.exp.val = 0 then w.frac.val else (B + w.frac.val) * 2^(w.exp.val-1)
    ⟨if w.sign then -(a : Int) else a, false,false,false,
      !(w.sign && decide (w.exp.val = 0) && decide (w.frac.val = 0))⟩

theorem atom_bound (w : Word) : (atom w).z.natAbs ≤ M := by
  unfold atom
  split
  · exact Nat.zero_le _
  · rename_i h
    have e := w.exp.isLt
    have f := w.frac.isLt
    dsimp only
    have a : (if w.exp.val = 0 then w.frac.val else
        (B + w.frac.val) * 2^(w.exp.val-1)) ≤ M := by
      split
      · exact Nat.le_trans (Nat.le_of_lt f) (by decide : B ≤ M)
      · exact Nat.mul_le_mul (show B + w.frac.val ≤ 2^24-1 by unfold B at *; omega)
          (Nat.pow_le_pow_right (by decide) (show w.exp.val - 1 ≤ 253 by omega))
    split <;> simpa only [Int.natAbs_neg, Int.natAbs_natCast] using a

def plus (x y : Acc) : Acc :=
  ⟨x.z+y.z, x.nan || y.nan, x.pos || y.pos, x.neg || y.neg, x.ordinary || y.ordinary⟩

theorem plus_assoc (x y z : Acc) : plus (plus x y) z = plus x (plus y z) := by
  simp [plus, Int.add_assoc, Bool.or_assoc]

theorem plus_comm (x y : Acc) : plus x y = plus y x := by
  simp [plus, Int.add_comm, Bool.or_comm]

theorem zero_plus (x : Acc) : plus zero x = x := by simp [zero,plus]

/-- d low Euclidean digits, then a signed high word. -/
def ripple (r : Int) : Nat → Int → Int → Int → Int
  | 0, x, y, c => x + y + c
  | d+1, x, y, c =>
    let t := x%r + y%r + c
    t%r + r * ripple r d (x/r) (y/r) (t/r)

theorem ripple_exact (r : Int) (d : Nat) (x y c : Int) :
    ripple r d x y c = x+y+c := by
  induction d generalizing x y c with
  | zero => rfl
  | succ d ih =>
    simp only [ripple, ih, Int.mul_add]
    calc
      _ = ((x%r + y%r + c)%r + r*((x%r + y%r + c)/r)) + (r*(x/r) + r*(y/r)) := by
        ac_rfl
      _ = (x%r + r*(x/r)) + (y%r + r*(y/r)) + c := by
        rw [Int.emod_add_mul_ediv]
        ac_rfl
      _ = _ := by rw [Int.emod_add_mul_ediv, Int.emod_add_mul_ediv]

theorem carry_bit {r a b c : Int} (hr : 1 < r) (ha : 0 ≤ a ∧ a < r)
    (hb : 0 ≤ b ∧ b < r) (hc : 0 ≤ c ∧ c ≤ 1) :
    0 ≤ (a+b+c)/r ∧ (a+b+c)/r ≤ 1 := by
  have p : 0 < r := by omega
  constructor
  · exact Int.ediv_nonneg (by omega) (by omega)
  · have h : (a+b+c)/r < 2 := (Int.ediv_lt_iff_lt_mul p).2 (by omega)
    omega

def join (x y : Acc) : Acc := { plus x y with z := ripple (2^48) 6 x.z y.z 0 }

theorem join_exact (x y : Acc) : join x y = plus x y := by
  simp [join, ripple_exact, plus]

def serial (f : Nat → Word) : List Nat → Acc
  | [] => zero
  | i::is => plus (atom (f i)) (serial f is)

theorem serial_append (f : Nat → Word) (xs ys : List Nat) :
    serial f (xs ++ ys) = plus (serial f xs) (serial f ys) := by
  induction xs with
  | nil => simp [serial, zero_plus]
  | cons x xs ih => simp only [List.cons_append,serial,ih,plus_assoc]

theorem serial_perm (f : Nat → Word) {xs ys : List Nat} (h : xs.Perm ys) :
    serial f xs = serial f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [serial, ih]
  | swap x y xs =>
    simp only [serial]
    rw [← plus_assoc,plus_comm (atom (f y)) (atom (f x)),plus_assoc]
  | trans _ _ a b => exact a.trans b

theorem serial_bound (f : Nat → Word) (xs : List Nat) :
    (serial f xs).z.natAbs ≤ xs.length * M := by
  induction xs with
  | nil => simp [serial,zero]
  | cons i xs ih =>
    rw [serial,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length * M)]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (atom_bound _) ih)

inductive Tree where
  | skip
  | leaf (i : Nat)
  | fork (l r : Tree)

def Tree.ids : Tree → List Nat
  | .skip => []
  | .leaf i => [i]
  | .fork l r => l.ids ++ r.ids

def Tree.eval (f : Nat → Word) : Tree → Acc
  | .skip => zero
  | .leaf i => atom (f i)
  | .fork l r => join (l.eval f) (r.eval f)

theorem tree_exact (f : Nat → Word) (t : Tree) : t.eval f = serial f t.ids := by
  induction t with
  | skip => rfl
  | leaf i => simp only [Tree.eval,Tree.ids,serial,plus_comm (atom (f i)) zero,zero_plus]
  | fork l r a b => rw [Tree.eval,join_exact,a,b,Tree.ids,serial_append]

def chain : List Nat → Tree
  | [] => .skip
  | x::xs => .fork (.leaf x) (chain xs)

theorem chain_ids (xs : List Nat) : (chain xs).ids = xs := by
  induction xs <;> simp [chain,Tree.ids, *]

/- Canonical observations. An all-minus-zero summary has no ordinary operand. -/
inductive State where
  | mz | pos | neg | nan | num (z : Int)
  deriving DecidableEq

def observe (a : Acc) : State :=
  if a.nan || (a.pos && a.neg) then .nan
  else if a.pos then .pos else if a.neg then .neg
  else if a.ordinary then .num a.z else .mz

def Fits (m : Nat) : State → Prop
  | .num z => z.natAbs ≤ m
  | _ => True

theorem fits_observe {a : Acc} {m : Nat} (h : a.z.natAbs ≤ m) : Fits m (observe a) := by
  unfold observe
  split <;> try trivial
  split <;> try trivial
  split <;> try trivial
  split <;> first | exact h | trivial

def put (m : Nat) : State → Nat
  | .mz => 0
  | .pos => 2*m+2
  | .neg => 2*m+3
  | .nan => 2*m+4
  | .num z => if z < 0 then (z + 2*(m:Int) + 2).toNat else z.toNat+1

def get (m u : Nat) : State :=
  if u = 0 then .mz
  else if u ≤ m+1 then .num ((u:Int)-1)
  else if u ≤ 2*m+1 then .num ((u:Int)-2*m-2)
  else if u = 2*m+2 then .pos
  else if u = 2*m+3 then .neg else .nan

theorem wire_inverse (m : Nat) (s : State) (h : Fits m s) :
    get m (put m s) = s ∧ put m s ≤ 2*m+4 := by
  cases s with
  | num z =>
    change z.natAbs ≤ m at h
    simp only [put,get]
    split <;> constructor <;> (repeat' first | omega | split | (congr 1; omega))
  | mz => exact ⟨rfl, Nat.zero_le _⟩
  | pos | neg | nan =>
    simp only [put]
    constructor
    · unfold get
      repeat' first | rfl | contradiction | omega | split
    · omega

def rne (z : Int) : Nat :=
  let a := z.natAbs
  let s := min (a.log2 - 23) 253
  let d := 2^s
  let q := a/d
  let t := 2*(a%d)
  let v := if d < t ∨ (d = t ∧ q%2 = 1) then q+1 else q
  (if z < 0 then 2^31 else 0) + min (255*B) (s*B + v)

def finish : State → Nat
  | .mz => 2^31
  | .pos => 255*B
  | .neg => 2^31+255*B
  | .nan => 255*B+2^22
  | .num z => rne z

/- One affine repeat, then one mask. Only integers are checked in Valid.
   Expansion is operational semantics, never a premise of Valid. -/
structure Plan where
  start : Nat
  size : Nat
  stride : Nat
  copies : Nat
  last : Nat
  active : Nat

def Plan.Valid (p : Plan) (n : Nat) : Prop :=
  p.start = 0 ∧ 0 < p.size ∧ p.stride = p.size ∧ p.active < p.size ∧
  p.last = p.copies*p.size ∧ p.last+p.active = n

def repeats (s w d : Nat) : Nat → List Nat
  | 0 => []
  | q+1 => repeats s w d q ++ List.range' (s+q*d) w

def Plan.expand (p : Plan) : List Nat :=
  repeats p.start p.size p.stride p.copies ++ List.range' p.last p.active

theorem repeats_cover (s w q : Nat) : repeats s w w q = List.range' s (q*w) := by
  induction q with
  | zero => simp [repeats]
  | succ q ih => rw [repeats,ih,List.range'_append_1,Nat.succ_mul]

theorem plan_exact {p : Plan} {n : Nat} (v : p.Valid n) : p.expand = List.range n := by
  obtain ⟨a,_,d,_,e,f⟩ := v
  rw [Plan.expand,d,a,repeats_cover,List.range_eq_range',← f,e]
  simpa only [Nat.zero_add] using
    (List.range'_append_1 (s:=0) (m:=p.copies*p.size) (n:=p.active))

def tiled (n w : Nat) : Plan := ⟨0,w,w,n/w,n/w*w,n%w⟩

theorem tiled_valid (n w : Nat) (hw : 0 < w) : (tiled n w).Valid n :=
  ⟨rfl,hw,rfl,Nat.mod_lt _ hw,rfl,Nat.div_add_mod' n w⟩

abbrev Byte := Fin 8 → Bool
abbrev Mem := Nat → Byte
def bytes (w : Nat) := (294*w+7)/8

/-- One store synthesizes the entire byte, zeroing all tail padding. -/
def packed (w : Nat) (u : Nat → Nat) : Mem := fun b k =>
  let p := 8*b+k.val
  if p < 294*w then (u (p/294)).testBit (p%294) else false

def blast (src old : Mem) : List Nat → Mem
  | [] => old
  | b::bs => fun j => if j = b then src b else blast src old bs j

theorem blast_at (src old : Mem) (bs : List Nat) (j : Nat) :
    blast src old bs j = if j ∈ bs then src j else old j := by
  induction bs with
  | nil => simp [blast]
  | cons b bs ih =>
    by_cases e : j = b
    · simp [blast,e]
    · simp [blast,e,ih]

/-- Exact criterion for reusing an old buffer, including straddling bytes. -/
theorem patch_iff (src old : Mem) (bs : List Nat) (n : Nat) :
    (∀ j < n, blast src old bs j = src j) ↔
    ∀ j < n, old j ≠ src j → j ∈ bs := by
  constructor
  · intro h j hj ne
    have e := h j hj
    rw [blast_at] at e
    by_cases a : j ∈ bs
    · exact a
    · simp [a,ne] at e
  · intro h j hj
    rw [blast_at]
    split
    · rfl
    · rename_i a
      by_cases b : old j = src j
      · exact b
      · exact False.elim (a (h j hj b))

def readN : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => (if f 0 then 1 else 0) + 2 * readN n (fun i => f (i+1))

theorem readN_exact (n x : Nat) (f : Nat → Bool) (bound : x < 2^n)
    (h : ∀ i < n, f i = x.testBit i) : readN n f = x := by
  induction n generalizing x f with
  | zero => simp only [Nat.pow_zero] at bound; rw [readN]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at bound
    have tail : ∀ i < n, f (i+1) = (x/2).testBit i := by
      intro i hi
      rw [h (i+1) (by omega), Nat.testBit_succ]
    rw [readN, ih (x/2) _ (by omega) tail,h 0 (by omega),Nat.testBit_zero]
    split <;> simp_all only [decide_eq_true_eq] <;> omega

def atBit (m : Mem) (p : Nat) := m (p/8) ⟨p%8,Nat.mod_lt _ (by decide)⟩
def extract (m : Mem) (j : Nat) := readN 294 (fun i => atBit m (294*j+i))

theorem unpack_dense {w j : Nat} (hj : j < w) (u : Nat → Nat)
    (h : u j < 2^294) (m : Mem) (ok : ∀ b < bytes w, m b = packed w u b) :
    extract m j = u j := by
  apply readN_exact _ _ _ h
  intro i hi
  unfold atBit
  rw [ok _ (by unfold bytes; omega)]
  simp only [packed,Nat.div_add_mod]
  rw [ite_eq_left (by omega),show (294*j+i)/294 = j by omega,
      show (294*j+i)%294 = i by omega]

structure Image where
  rows : Plan
  stores : Plan
  ready : Bool
  publish : Bool

def ValidGraph (k w : Nat) (g : Image) : Prop :=
  g.rows.Valid k ∧ g.stores.Valid (bytes w) ∧ g.ready = true ∧ g.publish = true

structure Run where
  tree : Nat → Tree
  early : List Nat
  middle : List Nat
  late : List Nat
  stale : Mem
  initial : Mem

/-- Phase projections. Early stores can see stale roots. Late stores miss the read.
    Permutations only relate to the actual image, even when its offsets are wrong. -/
def LegalSchedule (w : Nat) (g : Image) (r : Run) : Prop :=
  (∀ j < w, (r.tree j).ids.Perm g.rows.expand) ∧
  (r.early ++ r.middle ++ r.late).Perm g.stores.expand ∧
  (g.ready = true → r.early = []) ∧ (g.publish = true → r.late = [])

def canonical (g : Image) (m : Mem) : Run :=
  ⟨fun _ => chain g.rows.expand,[],g.stores.expand,[],m,m⟩

theorem graph_inhabited (k w rowSize byteSize : Nat) (hr : 0 < rowSize)
    (hb : 0 < byteSize) (m : Mem) :
    ∃ g r, ValidGraph k w g ∧ LegalSchedule w g r := by
  let g : Image := ⟨tiled k rowSize,tiled (bytes w) byteSize,true,true⟩
  refine ⟨g,canonical g m,⟨tiled_valid _ _ hr,tiled_valid _ _ hb,rfl,rfl⟩,?_⟩
  simp [LegalSchedule,canonical,chain_ids]

theorem exact_ownership {k w : Nat} {g : Image} {r : Run}
    (v : ValidGraph k w g) (l : LegalSchedule w g r) :
    (∀ j < w, (r.tree j).ids.Perm (List.range k)) ∧
    r.middle.Perm (List.range (bytes w)) ∧ r.early = [] ∧ r.late = [] := by
  obtain ⟨a,b,c,d⟩ := v
  obtain ⟨p,q,h,t⟩ := l
  have e := h c
  have f := t d
  rw [plan_exact a] at p
  rw [plan_exact b,e,f,List.nil_append,List.append_nil] at q
  exact ⟨p,q,e,f⟩

abbrev Input := Nat → Nat → Word
def codes (x : Input) (r : Run) (j : Nat) := put cap (observe ((r.tree j).eval (x j)))
def visible (w : Nat) (x : Input) (r : Run) : Mem :=
  blast (packed w (codes x r)) (blast r.stale r.initial r.early) r.middle
def finalBits (w : Nat) (x : Input) (r : Run) (j : Nat) :=
  finish (get cap (extract (visible w x r) j))
def kulischBits (k : Nat) (x : Input) (j : Nat) :=
  finish (observe (serial (x j) (List.range k)))

theorem all_bytes {k w : Nat} {g : Image} {r : Run} (x : Input)
    (v : ValidGraph k w g) (l : LegalSchedule w g r) :
    ∀ b < bytes w, visible w x r b = packed w (codes x r) b := by
  intro b hb
  have p := (exact_ownership v l).2.1
  have mem := p.mem_iff.mpr (List.mem_range.mpr hb)
  rw [visible,blast_at,ite_eq_left mem]

theorem checked_tile_graph {k w : Nat} {g : Image} (v : ValidGraph k w g)
    (hk : k ≤ 65536) (x : Input) :
    ∀ r, LegalSchedule w g r → ∀ j < w, finalBits w x r j = kulischBits k x j := by
  intro r l j hj
  have p := (exact_ownership v l).1 j hj
  have ev := (tree_exact (x j) (r.tree j)).trans (serial_perm (x j) p)
  have z := serial_bound (x j) (List.range k)
  rw [List.length_range] at z
  have h : Fits cap (observe (serial (x j) (List.range k))) :=
    fits_observe (Nat.le_trans z (Nat.mul_le_mul_right _ hk))
  obtain ⟨inv,lim⟩ := wire_inverse _ _ h
  have e : codes x r j = put cap (observe (serial (x j) (List.range k))) := by
    rw [codes,ev]
  have small : codes x r j < 2^294 := by
    rw [e]
    exact Nat.lt_of_le_of_lt lim (by decide : 2*cap+4 < 2^294)
  rw [finalBits,unpack_dense hj _ small _ (all_bytes x v l),e,inv,kulischBits]

theorem shared_boundary (j : Nat) (hj : 0 < j) :
    (294*j-1)/8 = (294*j)/8 ↔ j%4 ≠ 0 := by
  let q := j/4
  have h : j = 4*q ∨ j = 4*q+1 ∨ j = 4*q+2 ∨ j = 4*q+3 := by unfold q; omega
  rcases h with h|h|h|h <;> rw [h] <;> omega

theorem packing_cost (w : Nat) :
    bytes w + w/4 = 37*w ∧ 8*bytes w - 294*w = 2*(w%4) := by
  unfold bytes
  omega

def blank : Mem := fun _ _ => false
def plusZero : Input := fun _ _ => ⟨false,0,0⟩

/-- Even with the exact same row and store multisets, dropping either edge
    permits an all-zero old wire (= minus zero) on a plus-zero input. -/
theorem missing_fence (a b : Bool) (h : a = false ∨ b = false) :
    ∃ g r, g.rows.Valid 1 ∧ g.stores.Valid (bytes 1) ∧ g.ready = a ∧
      g.publish = b ∧ LegalSchedule 1 g r ∧
      finalBits 1 plusZero r 0 ≠ kulischBits 1 plusZero 0 := by
  let g : Image := ⟨tiled 1 1,tiled (bytes 1) 1,a,b⟩
  let r : Run := ⟨fun _ => chain g.rows.expand,
    if a then [] else g.stores.expand, [], if a then g.stores.expand else [], blank,blank⟩
  refine ⟨g,r,tiled_valid _ _ (by decide),tiled_valid _ _ (by decide),rfl,rfl,?_,?_⟩
  · cases a <;> cases b <;> simp_all [LegalSchedule,g,r,chain_ids]
  · have mem : visible 1 plusZero r = blank := by
      funext j
      change blast blank blank r.early j = blank j
      rw [blast_at]
      split <;> rfl
    have read : extract blank 0 = 0 := by
      apply readN_exact _ _ _ (by decide)
      intro i _
      exact (Nat.testBit_lt_two_pow (Nat.pow_pos (by decide))).symm
    rw [finalBits,mem,read]
    decide

/-- Sharp alphabet threshold for the specified cyclic interval and four tags. -/
theorem cap_iff (k : Nat) : 2*(k*M)+5 ≤ 2^294 ↔ k ≤ 65536 := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro gt
    have bad : 2^294 < 2*(65537*M)+5 := by decide
    have le := Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right M (show 65537 ≤ k from gt))) 5
    exact Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le bad le)
  · intro hk
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right M hk)) 5) (by decide : 2*(65536*M)+5 ≤ 2^294)

theorem lazy_limit (k : Nat) :
    k*2^47 ≤ 2^63 ↔ k ≤ 65536 := by
  rw [show 2^63 = 65536*2^47 by decide]
  exact Nat.mul_le_mul_right_iff (by decide)

theorem minimum_digit_reached :
    (atom ⟨false,25,0⟩).z = 2^47 ∧
    ((atom ⟨false,25,0⟩).z + 2^47) % (2^48) - 2^47 = -(2^47) := by decide

/- Each independent record passes or fails its local obligation. Fixing any
   untrusted advice gives a decision tree, with arbitrary adaptive probes. -/
inductive Audit where
  | halt (ok : Bool)
  | ask (i : Nat) (yes no : Audit)

abbrev Table := Nat → Bool
def clean : Table := fun _ => true
def flip (j : Nat) : Table := fun i => decide (i ≠ j)

def Audit.eval (f : Table) : Audit → Bool
  | .halt ok => ok
  | .ask i y n => if f i then y.eval f else n.eval f

def Audit.path (f : Table) : Audit → List Nat
  | .halt _ => []
  | .ask i y n => i :: (if f i then y.path f else n.path f)

theorem invisible_flip (t : Audit) (j : Nat) (miss : j ∉ t.path clean) :
    t.eval (flip j) = t.eval clean := by
  induction t with
  | halt _ => rfl
  | ask i y n hy _ =>
    simp [Audit.path,clean] at miss
    have hij : i ≠ j := Ne.symm miss.1
    have ih := hy miss.2
    simp only [Audit.eval, show flip j i = true by simp [flip,hij],
      show clean i = true from rfl, ite_true, ih]

theorem flat_lower (n : Nat) (t : Audit) (ok : t.eval clean = true)
    (sound : ∀ j < n, t.eval (flip j) = false) :
    n ≤ (t.path clean).length := by
  have cover : List.range n ⊆ t.path clean := by
    intro j hj
    by_cases h : j ∈ t.path clean
    · exact h
    · have u := invisible_flip t j h
      rw [sound j (List.mem_range.mp hj),ok] at u
      contradiction
  simpa using (List.nodup_range (n:=n)).length_le_of_subset cover

def scan : Nat → Audit
  | 0 => .halt true
  | n+1 => .ask n (scan n) (.halt false)

theorem scan_exact (n : Nat) (f : Table) :
    (scan n).eval f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [scan,Audit.eval]
  | succ n ih =>
    cases e : f n with
    | false =>
      have ne : ¬ (∀ i < n+1, f i = true) := fun h => by
        have he := h n (by omega)
        rw [e] at he
        contradiction
      simp [scan,Audit.eval,e,ne]
    | true =>
      simp only [scan,Audit.eval,e,ite_true,ih]
      constructor
      · intro h i hi
        by_cases hin : i = n
        · exact hin.symm ▸ e
        · exact h i (by omega)
      · exact fun h i hi => h i (by omega)

theorem flat_minimax (n : Nat) :
    (∀ t : Audit, t.eval clean = true → (∀ j < n, t.eval (flip j) = false) →
      n ≤ (t.path clean).length) ∧
    ((scan n).eval clean = true ∧ (∀ j < n, (scan n).eval (flip j) = false) ∧
      ((scan n).path clean).length = n) := by
  refine ⟨flat_lower n, (scan_exact n _).mpr (fun _ _ => rfl), ?_, ?_⟩
  · intro j hj
    cases e : (scan n).eval (flip j) with
    | false => rfl
    | true =>
      have u := (scan_exact n _).mp e j hj
      simp [flip] at u
  · induction n with
    | zero => rfl
    | succ n ih =>
      simp only [scan,Audit.path,show clean n = true from rfl,ite_true,List.length_cons,ih]

/-- All dynamic nodes of an accepted lane fit the signed six-bit high limb.
    The auxiliary result keeps the radix symbolic. -/
inductive Below : Tree → Tree → Prop where
  | here (t) : Below t t
  | left {s l} (r) : Below s l → Below s (.fork l r)
  | right {s r} (l) : Below s r → Below s (.fork l r)

theorem below_length {s t : Tree} (h : Below s t) : s.ids.length ≤ t.ids.length := by
  induction h with
  | here => exact Nat.le_refl _
  | left _ _ ih | right _ _ ih => rw [Tree.ids,List.length_append]; omega

theorem top_bound (z : Int) (m : Nat) (p : 0 < m) (h : z.natAbs < 32*m) :
    -32 ≤ z / (m:Int) ∧ z / (m:Int) < 32 := by
  have pos : 0 < (m:Int) := by omega
  rw [Int.le_ediv_iff_mul_le pos,Int.ediv_lt_iff_lt_mul pos,Int.neg_mul]
  omega

theorem all_nodes_fit {k w j : Nat} {g : Image} {r : Run} (v : ValidGraph k w g)
    (hk : k ≤ 65536) (l : LegalSchedule w g r) (hj : j < w)
    (x : Input) {s : Tree} (sub : Below s (r.tree j)) :
    let z := (s.eval (x j)).z
    z.natAbs ≤ cap ∧ -32 ≤ z / ((2^288 : Nat) : Int) ∧ z / ((2^288 : Nat) : Int) < 32 := by
  have le := below_length sub
  rw [((exact_ownership v l).1 j hj).length_eq,List.length_range] at le
  have bound := Nat.le_trans (serial_bound (x j) s.ids)
    (Nat.mul_le_mul_right M (Nat.le_trans le hk))
  rw [tree_exact]
  exact ⟨bound,top_bound _ _ (by decide)
    (Nat.lt_of_le_of_lt bound (by decide : cap < 32*2^288))⟩

/-- A whole-byte store cannot select a missing neighbor contribution by
    picking a different last writer, even when the two bit masks are disjoint. -/
theorem partial_stores_fail (a b full : Byte) (i j : Fin 8)
    (lo : a i = full i) (hi : b j = full j) (nzL : b i ≠ a i) (nzR : a j ≠ b j) :
    ∀ last : Byte, last = a ∨ last = b → last ≠ full := by
  intro last h eq
  rcases h with rfl | rfl
  · exact nzR ((congrFun eq j).trans hi.symm)
  · exact nzL ((congrFun eq i).trans lo.symm)

#print axioms atom_bound
#print axioms plus_assoc
#print axioms plus_comm
#print axioms zero_plus
#print axioms ripple_exact
#print axioms carry_bit
#print axioms join_exact
#print axioms serial_append
#print axioms serial_perm
#print axioms serial_bound
#print axioms tree_exact
#print axioms chain_ids
#print axioms fits_observe
#print axioms wire_inverse
#print axioms repeats_cover
#print axioms plan_exact
#print axioms tiled_valid
#print axioms blast_at
#print axioms patch_iff
#print axioms readN_exact
#print axioms unpack_dense
#print axioms graph_inhabited
#print axioms exact_ownership
#print axioms all_bytes
#print axioms checked_tile_graph
#print axioms shared_boundary
#print axioms packing_cost
#print axioms missing_fence
#print axioms cap_iff
#print axioms lazy_limit
#print axioms minimum_digit_reached
#print axioms invisible_flip
#print axioms flat_lower
#print axioms scan_exact
#print axioms flat_minimax
#print axioms below_length
#print axioms top_bound
#print axioms all_nodes_fit
#print axioms partial_stores_fail
end M35
