import Init

/- V4-M40. Unsigned words, an ordered fork, and an unordered sum inside it.
   Naturals denote decoded registers. The word instructions truncate exactly
   as BitVec does. All claims about direct arithmetic include range proofs. -/
namespace M40

def P : Nat := 65521
theorem positive : 0 < P := by decide
theorem fits : P < 2^16 := by decide

def plus (w x y : Nat) := (BitVec.ofNat w x + BitVec.ofNat w y).toNat
def times (w x y : Nat) := (BitVec.ofNat w x * BitVec.ofNat w y).toNat
def minus (x y : Nat) := (BitVec.ofNat 16 x - BitVec.ofNat 16 y).toNat

theorem plus_ok {w x y : Nat} (h : x + y < 2^w) : plus w x y = x + y := by
  simp only [plus, BitVec.toNat_add, BitVec.toNat_ofNat, ← Nat.add_mod, Nat.mod_eq_of_lt h]

theorem times_ok {w x y : Nat} (h : x * y < 2^w) : times w x y = x * y := by
  simp only [times, BitVec.toNat_mul, BitVec.toNat_ofNat, ← Nat.mul_mod, Nat.mod_eq_of_lt h]

theorem minus_ok {x y : Nat} (h : y ≤ x) (hx : x < 2^16) : minus x y = x - y := by
  have hy := Nat.lt_of_le_of_lt h hx
  unfold minus
  rw [BitVec.toNat_sub_of_le]
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · simpa only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

def add16 (x y : Nat) : Nat :=
  let gap := minus P y
  if gap ≤ x then minus x gap else plus 16 x y

theorem add16_ok {x y : Nat} (hx : x < P) (hy : y < P) :
    add16 x y = (x+y) % P := by
  have hp := fits
  unfold add16
  rw [minus_ok (Nat.le_of_lt hy) hp]
  dsimp only
  split
  · rename_i g
    rw [minus_ok g (Nat.lt_trans hx hp), Nat.mod_eq_sub_mod (show x+y ≥ P by omega),
      Nat.mod_eq_of_lt (show x+y-P < P by omega)]
    omega
  · rw [plus_ok (show x+y < 2^16 from Nat.lt_trans (by omega : x+y < P) hp),
      Nat.mod_eq_of_lt (show x+y < P by omega)]

def mulSteps : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, x, y =>
    let t := mulSteps k x (y/2)
    add16 (add16 t t) (if y%2 = 0 then 0 else x)

theorem mulSteps_ok (k x y : Nat) (hx : x < P) (hy : y < 2^k) :
    mulSteps k x y = x*y % P := by
  induction k generalizing y with
  | zero =>
    have e : y = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)
    simp [e, mulSteps]
  | succ k ih =>
    rw [Nat.pow_succ] at hy
    have sub := ih (y/2) (by omega)
    have ht := Nat.mod_lt (x*(y/2)) positive
    have hb : (if y%2 = 0 then 0 else x) < P := by split <;> first | exact hx | exact positive
    have bit : (if y%2 = 0 then 0 else x) = x*(y%2) := by
      split
      · rename_i e; simp [e]
      · rw [show y%2 = 1 by omega, Nat.mul_one]
    dsimp only [mulSteps]
    rw [sub, add16_ok ht ht, add16_ok (Nat.mod_lt _ positive) hb, bit]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
    rw [← Nat.left_distrib, ← Nat.left_distrib, show y/2 + y/2 + y%2 = y by omega]

def mul16 := mulSteps 16
theorem mul16_ok {x y : Nat} (hx : x < P) (hy : y < P) :
    mul16 x y = x*y % P :=
  mulSteps_ok 16 x y hx (Nat.lt_trans hy fits)

inductive Job where
  | square | triple | tap | count
  deriving DecidableEq

inductive Plan where
  | one (j : Job)
  | join (l r : Plan)

def jobs : Plan → List Job
  | .one j => [j]
  | .join l r => jobs l ++ jobs r

def Legal (s : Plan) := (jobs s).Perm [.square, .triple, .tap, .count]

def run (op : Nat → Nat → Nat) (f : Job → Nat) : Plan → Nat
  | .one j => f j
  | .join l r => op (run op f l) (run op f r)

def total (f : Job → Nat) (s : Plan) := ((jobs s).map f).sum

theorem plan_sum {s : Plan} (h : Legal s) (f : Job → Nat) :
    total f s = f .square + (f .triple + (f .tap + f .count)) := by
  simpa only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero] using (List.Perm.map f h).sum_nat

theorem reduce_wide (s : Plan) (f : Job → Nat) (w : Nat) (h : total f s < 2^w) :
    run (plus w) f s = total f s := by
  induction s with
  | one j => simp [run, total, jobs]
  | join l r il ir =>
    have splitSum : total f (.join l r) = total f l + total f r := by
      simp only [total, jobs, List.map_append, List.sum_append]
    rw [splitSum] at h ⊢
    rw [run, il (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h),
        ir (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h), plus_ok h]

theorem reduce_short (s : Plan) (f : Job → Nat) :
    run add16 (fun j => f j % P) s = total f s % P := by
  induction s with
  | one j => simp [run, total, jobs]
  | join l r il ir =>
    rw [run, il, ir, add16_ok (Nat.mod_lt _ positive) (Nat.mod_lt _ positive), ← Nat.add_mod]
    simp only [total, jobs, List.map_append, List.sum_append]

-- The last writes store payload plus one, reserving zero for absence.
structure Bank where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq

structure State where
  first : Nat
  n : Nat
  regs : Bank
  z : Nat
  deriving DecidableEq

structure Cell where
  seen : Nat
  found : Nat
  tap : Nat
  st : State
  deriving DecidableEq

def Bank.ok (r : Bank) := r.a ≤ 256 ∧ r.b ≤ 256 ∧ r.c ≤ 256 ∧ r.d ≤ 256
def Valid (x : State) := x.first ≤ 1024 ∧ x.n ≤ 32768 ∧ x.regs.ok ∧ x.z < P

def pick (r : Bank) (i : Nat) :=
  if i = 0 then r.a else if i = 1 then r.b else if i = 2 then r.c else r.d

def last (l r : Nat) := if r = 0 then l else r
def merge (l r : Bank) : Bank :=
  ⟨last l.a r.a, last l.b r.b, last l.c r.c, last l.d r.d⟩

def pay (w : Nat) := if w = 0 then 0 else (w-1)%256+1

theorem pay_le (w : Nat) : pay w ≤ 256 := by
  unfold pay
  split <;> omega

def lookup (l : State) (p : Nat) := if p = 0 then 0 else pick l.regs ((p-1)%4)
theorem lookup_le {l : State} (hl : Valid l) (p : Nat) : lookup l p ≤ 256 := by
  obtain ⟨a,b,c,d⟩ := hl.2.2.1
  unfold lookup pick
  repeat' first | split | assumption | exact Nat.zero_le _

def emit (l r : State) (p u t n z : Nat) : Cell :=
  ⟨if p = 0 then 0 else l.n, u, t, ⟨l.first, n, merge l.regs r.regs, z⟩⟩

def tag (l : State) (p u : Nat) :=
  if p = 0 then 0 else ((l.z + p) * (1 + u)) % P

def terms (x y t n : Nat) : Job → Nat
  | .square => x*x
  | .triple => 3*y
  | .tap => t
  | .count => n

def fork (l r : State) : Cell :=
  let p := pay r.first
  let u := lookup l p
  let t := tag l p u
  let n := l.n+r.n
  emit l r p u t n ((l.z*l.z + (3*r.z + (t+n))) % P)

def leafWith (w z : Nat) : State :=
  let k := (w-1)/256
  let v := pay w
  ⟨w, if w = 0 then 0 else 1,
    ⟨if k = 0 then v else 0, if k = 1 then v else 0, if k = 2 then v else 0,
      if k = 3 then v else 0⟩, z⟩

def tip (w : Nat) := leafWith w (w*w%P)

theorem tag_lt (l : State) (p u : Nat) : tag l p u < P := by
  unfold tag
  split
  · exact positive
  · exact Nat.mod_lt _ positive

def narrow (s : Plan) (l r : State) : Cell :=
  let p := pay r.first
  let u := lookup l p
  let t := if p = 0 then 0 else mul16 (add16 l.z p) (plus 16 1 u)
  let n := plus 16 l.n r.n
  let f : Job → Nat
    | .square => mul16 l.z l.z
    | .triple => mul16 3 r.z
    | .tap => t
    | .count => n
  emit l r p u t n (run add16 f s)

def direct (w : Nat) (s : Plan) (l r : State) : Cell :=
  let p := pay r.first
  let u := lookup l p
  let t := if p = 0 then 0 else times w (plus w l.z p) (plus w 1 u) % P
  let n := plus w l.n r.n
  let f : Job → Nat
    | .square => times w l.z l.z
    | .triple => times w 3 r.z
    | .tap => t
    | .count => n
  emit l r p u t n (run (plus w) f s % P)

theorem narrow_refines {s : Plan} {l r : State} (hs : Legal s)
    (hl : Valid l) (hr : Valid r) (hn : l.n + r.n ≤ 32768) : narrow s l r = fork l r := by
  let p := pay r.first
  let u := lookup l p
  let t := tag l p u
  let n := l.n + r.n
  have hp : p < P := Nat.lt_of_le_of_lt (pay_le _) (by decide)
  have hu : 1+u < P := Nat.lt_of_le_of_lt (Nat.add_le_add_left (lookup_le hl p) 1) (by decide)
  have hc : n < P := Nat.lt_of_le_of_lt hn (by decide)
  have ht : (if p = 0 then 0 else mul16 (add16 l.z p) (plus 16 1 u)) = t := by
    unfold t tag
    rw [plus_ok (Nat.lt_trans hu fits), add16_ok hl.2.2.2 hp,
        mul16_ok (Nat.mod_lt _ positive) hu, Nat.mod_mul_mod]
  let f := terms l.z r.z t n
  have eq : (fun j : Job => match j with
      | .square => mul16 l.z l.z
      | .triple => mul16 3 r.z
      | .tap => t
      | .count => n) = (fun j => f j % P) := by
    funext j
    cases j
    · exact mul16_ok hl.2.2.2 hl.2.2.2
    · exact mul16_ok (by decide) hr.2.2.2
    · exact (Nat.mod_eq_of_lt (tag_lt _ _ _)).symm
    · exact (Nat.mod_eq_of_lt hc).symm
  dsimp only [narrow]
  rw [plus_ok (Nat.lt_trans hc fits), ht, eq, reduce_short, plan_sum hs]
  rfl

theorem wide_limit {w : Nat} (hw : 32 ≤ w) : 4293165248 < 2^w :=
  Nat.lt_of_lt_of_le (by decide : 4293165248 < 2^32) (Nat.pow_le_pow_right (by decide) hw)

theorem cap_z {x : State} (h : Valid x) : x.z ≤ 65520 := Nat.le_of_lt_succ h.2.2.2

theorem direct_refines {s : Plan} {l r : State} {w : Nat} (hw : 32 ≤ w) (hs : Legal s)
    (hl : Valid l) (hr : Valid r) (hn : l.n + r.n ≤ 32768) : direct w s l r = fork l r := by
  let p := pay r.first
  let u := lookup l p
  let t := tag l p u
  let n := l.n+r.n
  have lim := wide_limit hw
  have cap (a b : Nat) (h : a ≤ b) (k : b ≤ 4293165248) := Nat.lt_of_le_of_lt h
    (Nat.lt_of_le_of_lt k lim)
  have hp : l.z+p ≤ 65776 := Nat.add_le_add (cap_z hl) (pay_le r.first)
  have hu : 1+u ≤ 257 := Nat.add_le_add_left (lookup_le hl p) 1
  have ht : (if p = 0 then 0 else times w (plus w l.z p) (plus w 1 u) % P) = t := by
    rw [plus_ok (cap _ _ hp (by decide)), plus_ok (cap _ _ hu (by decide)),
      times_ok (cap _ _ (Nat.mul_le_mul hp hu) (by decide))]
    rfl
  have sq := Nat.mul_le_mul (cap_z hl) (cap_z hl)
  have tr := Nat.mul_le_mul_left 3 (cap_z hr)
  have tk : t ≤ 65520 := Nat.le_of_lt_succ (tag_lt l p u)
  let f := terms l.z r.z t n
  have safe : total f s < 2^w := by
    rw [plan_sum hs]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add sq
      (Nat.add_le_add tr (Nat.add_le_add tk hn))) lim
  have eq : (fun j : Job => match j with
      | .square => times w l.z l.z
      | .triple => times w 3 r.z
      | .tap => t
      | .count => n) = f := by
    funext j
    cases j
    · exact times_ok (cap _ _ sq (by decide))
    · exact times_ok (cap _ _ tr (by decide))
    · rfl
    · rfl
  dsimp only [direct]
  rw [plus_ok (cap _ _ hn (by decide)), ht, eq, reduce_wide s f w safe, plan_sum hs]
  rfl

inductive Engine where
  | short
  | wide (w : Nat) (ok : 32 ≤ w)

def execute (e : Engine) : Plan → State → State → Cell :=
  match e with
  | .short => narrow
  | .wide w _ => direct w

theorem refines (e : Engine) {s : Plan} (hs : Legal s) {l r : State}
    (hl : Valid l) (hr : Valid r) (hn : l.n+r.n ≤ 32768) :
    execute e s l r = fork l r := by
  cases e with
  | short => exact narrow_refines hs hl hr hn
  | wide _ h => exact direct_refines h hs hl hr hn

-- Little-endian bytes. Decode is a left inverse on 16-bit words.
def pack : List Nat → List (BitVec 8)
  | [] => []
  | x :: xs => BitVec.ofNat 8 x :: BitVec.ofNat 8 (x/256) :: pack xs

def unpack : List (BitVec 8) → List Nat
  | a :: b :: xs => (a.toNat + 256*b.toNat) :: unpack xs
  | _ => []

theorem roundtrip (xs : List Nat) (h : ∀ x ∈ xs, x < 65536) : unpack (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    have e : a/256 < 256 := by omega
    rw [pack, unpack, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show 2^8 = 256 by decide, Nat.mod_eq_of_lt e, Nat.mod_add_div,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

def words (s : State) := [s.first,s.n,s.regs.a,s.regs.b,s.regs.c,s.regs.d,s.z]
def cellWords (c : Cell) := c.seen :: c.found :: c.tap :: words c.st
def wire (c : Cell) := pack (cellWords c)

theorem state_fits {s : State} (h : Valid s) : ∀ x ∈ words s, x < 65536 := by
  obtain ⟨f,n,⟨a,b,c,d⟩,z⟩ := h
  have hz := Nat.lt_trans z fits
  simp only [words, List.mem_cons, List.not_mem_nil, or_false]
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem words_inj {x y : State} (h : words x = words y) : x = y := by
  rcases x with ⟨_,_,⟨_,_,_,_⟩,_⟩
  rcases y with ⟨_,_,⟨_,_,_,_⟩,_⟩
  simp only [words, List.cons.injEq, and_true] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

theorem state_inj {x y : State} (hx : Valid x) (hy : Valid y)
    (h : pack (words x) = pack (words y)) : x = y := by
  apply words_inj
  simpa only [roundtrip _ (state_fits hx), roundtrip _ (state_fits hy)] using congrArg unpack h

theorem last_ok {x y : Nat} (hx : x ≤ 256) (hy : y ≤ 256) : last x y ≤ 256 := by
  unfold last
  split <;> assumption

theorem fork_ok {l r : State} (hl : Valid l) (hr : Valid r) (hn : l.n+r.n ≤ 32768) :
    Valid (fork l r).st := by
  obtain ⟨a,b,c,d⟩ := hl.2.2.1
  obtain ⟨i,j,k,m⟩ := hr.2.2.1
  exact ⟨hl.1, hn, ⟨last_ok a i,last_ok b j,last_ok c k,last_ok d m⟩, Nat.mod_lt _ positive⟩

theorem cell_fits {l r : State} (hl : Valid l) (hr : Valid r) (hn : l.n+r.n ≤ 32768) :
    ∀ x ∈ cellWords (fork l r), x < 65536 := by
  intro x hx
  simp only [cellWords, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | h
  · change (if pay r.first = 0 then 0 else l.n) < 65536
    split
    · decide
    · exact Nat.lt_of_le_of_lt hl.2.1 (by decide)
  · exact Nat.lt_of_le_of_lt (lookup_le hl _) (by decide)
  · exact Nat.lt_trans (tag_lt _ _ _) fits
  · exact state_fits (fork_ok hl hr hn) _ h

theorem wire_inj {x y : Cell} (hx : ∀ i ∈ cellWords x, i < 65536)
    (hy : ∀ i ∈ cellWords y, i < 65536) (h : wire x = wire y) : x = y := by
  have e := congrArg unpack h
  rw [wire, wire, roundtrip _ hx, roundtrip _ hy] at e
  cases x
  cases y
  simp only [cellWords, List.cons.injEq] at e
  obtain ⟨rfl,rfl,rfl,q⟩ := e
  rw [words_inj q]

theorem canonical_parent (a b : Engine) {s t : Plan} (hs : Legal s) (ht : Legal t)
    {l r x y : State} (hl : Valid l) (hr : Valid r) (hx : Valid x) (hy : Valid y)
    (hn : l.n+r.n ≤ 32768) (left : pack (words l) = pack (words x))
    (right : pack (words r) = pack (words y)) :
    wire (execute a s l r) = wire (execute b t x y) := by
  obtain rfl := state_inj hl hx left
  obtain rfl := state_inj hr hy right
  rw [refines a hs hl hr hn, refines b ht hl hr hn]

-- Reachability and the one-register lower bounds (unreduced vs residue).
def extreme := (fork (tip 103) (tip 421)).st
theorem attained : extreme.z = 65520 ∧ (fork (tip 0) (tip 0)).st.z = 0 := by decide

theorem direct_width (w : Nat) : extreme.z * extreme.z < 2^w ↔ 32 ≤ w := by
  rw [attained.1]
  constructor
  · intro h
    by_cases e : 32 ≤ w
    · exact e
    · have low := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 31 from Nat.le_of_lt_succ (Nat.lt_of_not_ge e))
      exact False.elim ((by decide : ¬65520*65520 < 2^31) (Nat.lt_of_lt_of_le h low))
  · intro h
    exact Nat.lt_of_le_of_lt (by decide : 65520*65520 ≤ 4293165248) (wide_limit h)

theorem residue_width (w : Nat) : extreme.z < 2^w ↔ 16 ≤ w := by
  rw [attained.1]
  constructor
  · intro h
    by_cases e : 16 ≤ w
    · exact e
    · have low := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 15 from Nat.le_of_lt_succ (Nat.lt_of_not_ge e))
      exact False.elim ((by decide : ¬65520 < 2^15) (Nat.lt_of_lt_of_le h low))
  · intro h
    exact Nat.lt_of_lt_of_le (by decide : 65520 < 2^16) (Nat.pow_le_pow_right (by decide) h)

theorem wrap_changes_residue :
    times 31 extreme.z extreme.z % P ≠ extreme.z*extreme.z % P := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem units : ∀ i : Fin 257, Nat.Coprime P (i.val+1) := by decide

-- Directional contextual equivalence. The peer can be any bounded half.
def Half (x : State) := Valid x ∧ x.n ≤ 16384
def RPort (x : State) : Nat × Nat × Bank × Nat := (pay x.first, x.n, x.regs, x.z)

theorem add_cancel {x y c : Nat} (h : (x+c)%P = (y+c)%P) : x%P = y%P := by
  obtain ⟨i,j,e⟩ := Nat.mod_eq_mod_iff.mp h
  apply Nat.mod_eq_mod_iff.mpr
  exact ⟨i,j,by rw [Nat.add_right_comm x c, Nat.add_right_comm y c] at e
                exact Nat.add_right_cancel e⟩

theorem scale_le {x y k : Nat} (hx : x < P) (hk : Nat.Coprime P k)
    (h : (x*k)%P = (y*k)%P) : x ≤ y := by
  have d := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)
  rw [← Nat.sub_mul] at d
  exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_dvd_of_lt (hk.dvd_of_dvd_mul_right d)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx))

theorem scale_cancel {x y k : Nat} (hx : x < P) (hy : y < P) (hk : Nat.Coprime P k)
    (h : (x*k)%P = (y*k)%P) : x = y :=
  Nat.le_antisymm (scale_le hx hk h) (scale_le hy hk h.symm)

theorem congr_right (l : State) {x y : State} (h : RPort x = RPort y) :
    fork l x = fork l y := by
  simp only [RPort, Prod.mk.injEq] at h
  obtain ⟨a,b,c,d⟩ := h
  simp only [fork, emit, a,b,c,d]

theorem half_sum {x y : State} (hx : Half x) (hy : Half y) : x.n + y.n ≤ 32768 :=
  Nat.add_le_add hx.2 hy.2

theorem probe0 : Half (tip 0) := by
  unfold Half Valid Bank.ok
  decide

theorem probe1 : Half (tip 1) := by
  unfold Half Valid Bank.ok
  decide

theorem fork_inj {l r x y : State} (hl : Half l) (hr : Half r) (hx : Half x) (hy : Half y)
    (h : wire (fork l r) = wire (fork x y)) : fork l r = fork x y :=
  wire_inj (cell_fits hl.1 hr.1 (half_sum hl hr)) (cell_fits hx.1 hy.1 (half_sum hx hy)) h

theorem zero_merge (r : Bank) : merge (tip 0).regs r = r := by
  have e (a : Nat) : last 0 a = a := by unfold last; split <;> simp_all
  change Bank.mk (last 0 r.a) (last 0 r.b) (last 0 r.c) (last 0 r.d) = r
  rw [e,e,e,e]

theorem zero_tag (r : State) : (fork (tip 0) r).tap = pay r.first := by
  have z (i : Nat) : pick (tip 0).regs i = 0 := by
    unfold pick
    repeat' first | split | rfl
  change tag (tip 0) (pay r.first) (lookup (tip 0) (pay r.first)) = pay r.first
  have hp : pay r.first < P := Nat.lt_of_le_of_lt (pay_le _) (by decide)
  simp only [tag, lookup, z, ite_self, show (tip 0).z = 0 by decide,
    Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mod_eq_of_lt hp]
  split <;> simp_all

theorem right_separates {x y : State} (hx : Half x) (hy : Half y)
    (eq : fork (tip 0) x = fork (tip 0) y) : RPort x = RPort y := by
  have p := congrArg Cell.tap eq
  rw [zero_tag, zero_tag] at p
  have n : 0 + x.n = 0 + y.n := congrArg (fun q => q.st.n) eq
  have b : merge (tip 0).regs x.regs = merge (tip 0).regs y.regs :=
    congrArg (fun q => q.st.regs) eq
  rw [zero_merge, zero_merge] at b
  have a : (0 + (3*x.z + ((fork (tip 0) x).tap + (0+x.n)))) % P =
      (0 + (3*y.z + ((fork (tip 0) y).tap + (0+y.n)))) % P :=
    congrArg (fun q => q.st.z) eq
  rw [eq, n, Nat.zero_add, Nat.zero_add (3*y.z + _), Nat.mul_comm 3 x.z,
    Nat.mul_comm 3 y.z] at a
  have e := scale_cancel hx.1.2.2.2 hy.1.2.2.2 (by decide : Nat.Coprime P 3) (add_cancel a)
  rw [Nat.zero_add, Nat.zero_add] at n
  unfold RPort
  rw [p,n,b,e]

theorem left_separates {x y : State} (hx : Half x) (hy : Half y)
    (eq : fork x (tip 0) = fork y (tip 0)) (test : fork x (tip 1) = fork y (tip 1)) :
    x = y := by
  have f : x.first = y.first := congrArg (fun q => q.st.first) eq
  have n : x.n = y.n := congrArg (fun q => q.st.n) eq
  have b : x.regs = y.regs := congrArg (fun q => q.st.regs) eq
  have a : ((x.z+1)*(1+x.regs.a))%P = ((y.z+1)*(1+y.regs.a))%P :=
    congrArg Cell.tap test
  rw [← b, Nat.add_comm 1 x.regs.a, Nat.add_mul, Nat.add_mul y.z, Nat.one_mul] at a
  have k : Nat.Coprime P (x.regs.a+1) := units ⟨x.regs.a, Nat.lt_succ_of_le hx.1.2.2.1.1⟩
  have e := scale_cancel hx.1.2.2.2 hy.1.2.2.2 k (add_cancel a)
  cases x
  cases y
  simp only [State.mk.injEq]
  exact ⟨f,n,b,e⟩

theorem right_iff {x y : State} (hx : Half x) (hy : Half y) :
    (∀ l, Half l → wire (fork l x) = wire (fork l y)) ↔ RPort x = RPort y := by
  constructor
  · intro h
    exact right_separates hx hy (fork_inj probe0 hx probe0 hy (h _ probe0))
  · intro h l _
    rw [congr_right l h]

theorem left_iff {x y : State} (hx : Half x) (hy : Half y) :
    (∀ r, Half r → wire (fork x r) = wire (fork y r)) ↔ x = y := by
  constructor
  · intro h
    exact left_separates hx hy (fork_inj hx probe0 hy probe0 (h _ probe0))
      (fork_inj hx probe1 hy probe1 (h _ probe1))
  · intro h r _
    rw [h]

def four (a b c d : Nat) :=
  (fork (fork (tip a) (tip b)).st (fork (tip c) (tip d)).st).st

theorem strict_saving :
    let x := four 1 2 1 257
    let y := four 257 411 1 257
    x ≠ y ∧ RPort x = RPort y ∧ x.z = 5158 ∧ wire (fork x (tip 0)) ≠ wire (fork y (tip 0)) := by
  decide

-- Completely independent backend and plan choices at the two executions.
theorem contextual_bridge (a b : Engine) {s t : Plan} (hs : Legal s) (ht : Legal t)
    {l r x y : State} (hl : Half l) (hr : Half r) (hx : Half x) (hy : Half y)
    (h : l = x) (k : RPort r = RPort y) :
    wire (execute a s l r) = wire (execute b t x y) := by
  rw [refines a hs hl.1 hr.1 (half_sum hl hr), refines b ht hx.1 hy.1 (half_sum hx hy),
    h, congr_right x k]

theorem full_record_parent (a b : Engine) {s t : Plan} (hs : Legal s) (ht : Legal t)
    {l r x y : Cell} (ok : ∀ c ∈ [l,r,x,y], ∀ w ∈ cellWords c, w < 65536)
    (hl : Half l.st) (hr : Half r.st) (left : wire l = wire x) (right : wire r = wire y) :
    wire (execute a s l.st r.st) = wire (execute b t x.st y.st) := by
  obtain rfl := wire_inj (ok l (by simp)) (ok x (by simp)) left
  obtain rfl := wire_inj (ok r (by simp)) (ok y (by simp)) right
  exact contextual_bridge a b hs ht hl hr hl hr rfl rfl

-- Fix the physical slots. Raw is a source tree, Cache also holds every tap.
inductive Raw : Nat → Type where
  | slot (w : Fin 1025) : Raw 0
  | pair {h : Nat} (l r : Raw h) : Raw (h+1)

inductive Address : Nat → Type where
  | here : Address 0
  | left {h : Nat} (i : Address h) : Address (h+1)
  | right {h : Nat} (i : Address h) : Address (h+1)

inductive Cache : Nat → Type where
  | base (w : Fin 1025) (v : State) : Cache 0
  | node {h : Nat} (l r : Cache h) (c : Cell) : Cache (h+1)

variable {h : Nat}

def root : Cache h → State
  | .base _ v => v
  | .node _ _ c => c.st

def setSlot {h : Nat} (w : Fin 1025) : Address h → Raw h → Raw h
  | .here, .slot _ => .slot w
  | .left i, .pair l r => .pair (setSlot w i l) r
  | .right i, .pair l r => .pair l (setSlot w i r)

def cold {h : Nat} : Raw h → Cache h
  | .slot w => .base w (tip w.val)
  | .pair l r =>
    let x := cold l
    let y := cold r
    .node x y (fork (root x) (root y))

theorem tip_ok (w : Fin 1025) : Valid (tip w.val) ∧ (tip w.val).n ≤ 1 := by
  have hv := pay_le w.val
  have e (q : Prop) [Decidable q] : (if q then pay w.val else 0) ≤ 256 := by
    split <;> first | exact hv | decide
  have n : (tip w.val).n ≤ 1 := by
    change (if w.val = 0 then 0 else 1) ≤ 1
    split <;> decide
  exact ⟨⟨Nat.le_of_lt_succ w.isLt, Nat.le_trans n (by decide), ⟨e _,e _,e _,e _⟩,
    Nat.mod_lt _ positive⟩, n⟩

theorem cold_ok (x : Raw h) (cap : 2^h ≤ 32768) :
    Valid (root (cold x)) ∧ (root (cold x)).n ≤ 2^h := by
  induction x with
  | slot w => exact tip_ok w
  | pair l r il ir =>
    rw [Nat.pow_succ, Nat.mul_two] at cap ⊢
    obtain ⟨a,b⟩ := il (Nat.le_trans (Nat.le_add_right _ _) cap)
    obtain ⟨c,d⟩ := ir (Nat.le_trans (Nat.le_add_left _ _) cap)
    have sum := Nat.add_le_add b d
    exact ⟨fork_ok a c (Nat.le_trans sum cap), sum⟩

structure Choice where
  engine : Engine
  order : Plan
  legal : Legal order

def combine (q : Choice) (x y : Cache h) :=
  Cache.node x y (execute q.engine q.order (root x) (root y))

theorem combine_ok (q : Choice) (l r : Raw h) (cap : 2^(h+1) ≤ 32768) :
    combine q (cold l) (cold r) = cold (.pair l r) := by
  rw [Nat.pow_succ, Nat.mul_two] at cap
  obtain ⟨a,b⟩ := cold_ok l (Nat.le_trans (Nat.le_add_right _ _) cap)
  obtain ⟨c,d⟩ := cold_ok r (Nat.le_trans (Nat.le_add_left _ _) cap)
  unfold combine
  rw [refines q.engine q.legal a c (Nat.le_trans (Nat.add_le_add b d) cap)]
  rfl

def hotTip (w : Fin 1025) : State :=
  leafWith w.val (mul16 w.val w.val)

def hot {h : Nat} (choices : Nat → Choice) (w : Fin 1025) : Address h → Cache h → Cache h
  | .here, .base _ _ => .base w (hotTip w)
  | @Address.left k i, .node x y _ => combine (choices k) (hot choices w i x) y
  | @Address.right k i, .node x y _ => combine (choices k) x (hot choices w i y)

theorem hot_cold (cap : 2^h ≤ 32768) (choices : Nat → Choice) (w : Fin 1025)
    (i : Address h) (x : Raw h) : hot choices w i (cold x) = cold (setSlot w i x) := by
  induction i with
  | here =>
    cases x
    have b : w.val < P := Nat.lt_trans w.isLt (by decide)
    simp only [cold, hot, hotTip, mul16_ok b b, setSlot]
    rfl
  | left i ih =>
    cases x
    have sub := cap
    rw [Nat.pow_succ, Nat.mul_two] at sub
    simp only [hot, cold, setSlot, ih (Nat.le_trans (Nat.le_add_right _ _) sub)]
    exact combine_ok _ _ _ cap
  | right i ih =>
    cases x
    have sub := cap
    rw [Nat.pow_succ, Nat.mul_two] at sub
    simp only [hot, cold, setSlot, ih (Nat.le_trans (Nat.le_add_left _ _) sub)]
    exact combine_ok _ _ _ cap

-- A pinned immutable version denotes one raw image. An atomic compare and
-- exchange publishes the private result only at that same, never-reused epoch.
def publish {α : Type} (expected : Nat) (cur : Nat × α) (candidate : α) : Nat × α :=
  if cur.1 = expected then (cur.1 + 1,candidate) else cur

theorem epoch_refines (cap : 2^h ≤ 32768) (choices : Nat → Choice)
    (history : Nat → Raw h) (pin live : Nat) (i : Address h) (w : Fin 1025) :
    publish pin (live, cold (history live)) (hot choices w i (cold (history pin))) =
      if live = pin then (live+1, cold (setSlot w i (history live)))
      else (live, cold (history live)) := by
  unfold publish
  by_cases e : live = pin
  · subst pin
    simp only [ite_true, hot_cold cap]
  · simp only [e, ite_false]

def decideTap (c : Cell) : Bool := decide (c.st.z ≤ c.tap)
theorem decision_refines (e : Engine) {s : Plan} (hs : Legal s) {l r : State}
    (hl : Half l) (hr : Half r) :
    decideTap (execute e s l r) = true ↔ (fork l r).st.z ≤ (fork l r).tap := by
  rw [refines e hs hl.1 hr.1 (half_sum hl hr)]
  simp [decideTap]

-- A write to an unrelated physical cell cannot vary either sampled operand.
def recycle (pool : Nat → State) (k : Nat) (v : State) (i : Nat) :=
  if i = k then v else pool i

theorem unrelated_slot (pool : Nat → State) (k i j : Nat) (v : State)
    (a : Engine) (s : Plan) (hi : i ≠ k) (hj : j ≠ k) :
    wire (execute a s (recycle pool k v i) (recycle pool k v j)) =
    wire (execute a s (pool i) (pool j)) := by
  simp only [recycle, hi, hj, ite_false]

-- Even one masked slot changes the snapshot. Reading the old child
-- beside a new parent can produce an impossible cache.
def snapshot2 (x y : Nat) := pack (words (tip x)) ++ wire (fork (tip x) (tip y))

theorem torn_cut :
    let mixed := pack (words (tip 1)) ++ wire (fork (tip 0) (tip 2))
    mixed ≠ snapshot2 1 2 ∧ mixed ≠ snapshot2 0 2 := by decide

-- Instantiate both sides of the contextual tests independently. These are
-- iff statements about bytes from the actual word programs.
theorem right_machine_iff (a b : Engine) {s t : Plan} (hs : Legal s) (ht : Legal t)
    {x y : State} (hx : Half x) (hy : Half y) :
    (∀ l, Half l → wire (execute a s l x) = wire (execute b t l y)) ↔ RPort x = RPort y := by
  rw [← right_iff hx hy]
  constructor <;> intro h l hl <;> specialize h l hl
  · rwa [refines a hs hl.1 hx.1 (half_sum hl hx), refines b ht hl.1 hy.1 (half_sum hl hy)] at h
  · rwa [refines a hs hl.1 hx.1 (half_sum hl hx), refines b ht hl.1 hy.1 (half_sum hl hy)]

theorem left_machine_iff (a b : Engine) {s t : Plan} (hs : Legal s) (ht : Legal t)
    {x y : State} (hx : Half x) (hy : Half y) :
    (∀ r, Half r → wire (execute a s x r) = wire (execute b t y r)) ↔ x = y := by
  rw [← left_iff hx hy]
  constructor <;> intro h r hr <;> specialize h r hr
  · rwa [refines a hs hx.1 hr.1 (half_sum hx hr), refines b ht hy.1 hr.1 (half_sum hy hr)] at h
  · rwa [refines a hs hx.1 hr.1 (half_sum hx hr), refines b ht hy.1 hr.1 (half_sum hy hr)]

def balanced : Plan :=
  .join (.join (.one .square) (.one .triple)) (.join (.one .tap) (.one .count))

theorem balanced_legal : Legal balanced := List.Perm.refl _

theorem killer_root :
    let l := (fork (tip 0) (tip 782)).st
    l.z = 65520 ∧ extreme.z = 65520 ∧ (fork l extreme).st.z = 103 ∧
    (fork (fork (tip 1) (tip 782)).st extreme).st.z ≠ 103 := by decide

#check M40.refines
#check M40.left_machine_iff
#check M40.right_machine_iff
#check M40.hot_cold
#check M40.epoch_refines
#print axioms M40.contextual_bridge
#print axioms M40.hot_cold
#print axioms M40.left_machine_iff
#print axioms M40.right_machine_iff

end M40
