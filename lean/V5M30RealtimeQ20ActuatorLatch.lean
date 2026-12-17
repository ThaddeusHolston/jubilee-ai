import Init

/- V5-M30. Values on the data bus are signed 64-bit integers.
   The final strobe, complete snapshot and trusted sensor are interface events. -/
namespace M30

abbrev Term := Int64 × Int64
abbrev Row := List Term
abbrev Axis := Fin 8
abbrev Frame := Axis → Row

def validTerm (p : Term) : Bool :=
  decide (-2097152 ≤ p.1.toInt ∧ p.1.toInt ≤ 2097152 ∧
          -4096 ≤ p.2.toInt ∧ p.2.toInt ≤ 4096)

def validRow (r : Row) := decide (r.length = 8) && r.all validTerm
def valid (w : Frame) := (List.ofFn w).all validRow
def prod (p : Term) := p.1.toInt * p.2.toInt
def dot (r : Row) := (r.map prod).sum
def mac (r : Row) (s : Int64 := 0) :=
  r.foldl (fun a p => a + p.1 * p.2) s

theorem product_exact (p : Term) (h : validTerm p = true) :
    (prod p).natAbs ≤ 8589934592 ∧ (p.1 * p.2).toInt = prod p := by
  simp only [validTerm, decide_eq_true_eq] at h
  have hm : (prod p).natAbs ≤ 8589934592 := by
    unfold prod
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (show p.1.toInt.natAbs ≤ 2097152 by omega)
      (show p.2.toInt.natAbs ≤ 4096 by omega)
  refine ⟨hm, ?_⟩
  have e : p.1 * p.2 = Int64.ofInt (prod p) := by
    simp only [prod, Int64.ofInt_mul, Int64.ofInt_toInt]
  rw [e]
  apply Int64.toInt_ofInt_of_le <;> omega

theorem sum_bound (r : Row) (h : r.all validTerm = true) :
    (dot r).natAbs ≤ r.length * 8589934592 := by
  induction r with
  | nil => decide
  | cons p r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have e := (product_exact p h.1).1
    have f := ih h.2
    change (prod p + dot r).natAbs ≤ (r.length + 1) * 8589934592
    exact Nat.le_trans (Int.natAbs_add_le _ _) (by omega)

theorem mac_ring (r : Row) (s : Int64) :
    mac r s = Int64.ofInt (s.toInt + dot r) := by
  induction r generalizing s with
  | nil => simp [mac, dot]
  | cons p r ih =>
    change mac r (s + p.1 * p.2) = Int64.ofInt (s.toInt + (prod p + dot r))
    rw [ih]
    simp only [prod, Int64.ofInt_add, Int64.ofInt_mul, Int64.ofInt_toInt, Int64.add_assoc]

theorem mac_exact (r : Row) (h : r.all validTerm = true) (n : r.length ≤ 8) :
    (mac r).toInt = dot r ∧ (dot r).natAbs ≤ 68719476736 := by
  have b := sum_bound r h
  refine ⟨?_, by omega⟩
  rw [mac_ring, Int64.toInt_zero, Int.zero_add]
  apply Int64.toInt_ofInt_of_le <;> omega

theorem every_prefix (w : Frame) (ok : valid w = true) (i : Axis) (k : Nat) :
    (w i).length = 8 ∧
    (mac ((w i).take k)).toInt = dot ((w i).take k) ∧
    (dot ((w i).take k)).natAbs ≤ min k 8 * 8589934592 := by
  have a := List.all_eq_true.mp ok (w i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq] at a
  have t : ((w i).take k).all validTerm = true := List.all_eq_true.mpr
    (fun p hp => List.all_eq_true.mp a.2 p (List.mem_of_mem_take hp))
  have l : ((w i).take k).length = min k 8 := by rw [List.length_take, a.1]
  exact ⟨a.1, (mac_exact _ t (by omega)).1, l ▸ sum_bound _ t⟩

/- Independent specification. A half-unit cell is closed at both ends
   for an even output, open at both ends for an odd output. -/
def Cell (z u : Int) : Prop :=
  (z - 33554432*u).natAbs ≤ 16777216 ∧
  ((z - 33554432*u).natAbs = 16777216 → u % 2 = 0)

def reference (z : Int) :=
  let q := z / 33554432
  let r := z % 33554432
  if 16777216 < r ∨ (r = 16777216 ∧ q % 2 = 1) then q+1 else q

theorem reference_cell (z : Int) : Cell z (reference z) := by
  unfold Cell reference
  dsimp only
  split <;> omega

theorem unique_round (z u : Int) : Cell z u ↔ u = reference z := by
  have h := reference_cell z
  constructor
  · intro hu
    unfold Cell at *
    omega
  · rintro rfl
    exact h

def roundedMag (m : Int) :=
  let q := m / 33554432
  let r := m % 33554432
  q + if r > 16777216 ∨ (r = 16777216 ∧ q % 2 = 1) then 1 else 0

theorem sign_restore (z : Int) :
    (if z < 0 then -roundedMag (-z) else roundedMag z) = reference z := by
  apply (unique_round _ _).mp
  unfold Cell roundedMag
  dsimp only
  split <;> split <;> omega

def mag64 (a : Int64) :=
  let q := a / 33554432
  let r := a % 33554432
  q + (if r > 16777216 ∨ (r = 16777216 ∧ q % 2 = 1) then 1 else 0)

def round64 (a : Int64) := if a < 0 then -mag64 (-a) else mag64 a

theorem mag_refines (a : Int64) (ha : 0 ≤ a.toInt) (hb : a.toInt ≤ 68719476736) :
    (mag64 a).toInt = roundedMag a.toInt ∧ 0 ≤ (mag64 a).toInt ∧ (mag64 a).toInt ≤ 2048 := by
  have d : (33554432 : Int64).toInt = 33554432 := by decide
  have e : (16777216 : Int64).toInt = 16777216 := by decide
  have two : (2 : Int64).toInt = 2 := by decide
  have q : (a / 33554432).toInt = a.toInt / 33554432 := by
    rw [Int64.toInt_div, d, Int.tdiv_eq_ediv_of_nonneg ha]
    apply Int.bmod_eq_of_le <;> omega
  have r : (a % 33554432).toInt = a.toInt % 33554432 := by
    rw [Int64.toInt_mod, d, Int.tmod_eq_emod_of_nonneg ha]
  have t : (a / 33554432 % 2).toInt = a.toInt / 33554432 % 2 := by
    rw [Int64.toInt_mod, q, two, Int.tmod_eq_emod_of_nonneg (by omega)]
  have p : (a % 33554432 > 16777216 ∨
      (a % 33554432 = 16777216 ∧ a / 33554432 % 2 = 1)) ↔
      (a.toInt % 33554432 > 16777216 ∨
      (a.toInt % 33554432 = 16777216 ∧ a.toInt / 33554432 % 2 = 1)) := by
    simp only [gt_iff_lt, Int64.lt_iff_toInt_lt, ← Int64.toInt_inj, r, t, e, Int64.toInt_one]
  unfold mag64 roundedMag
  dsimp only
  simp only [p]
  split
  · rw [Int64.toInt_add, q, Int64.toInt_one, Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  · rw [Int64.toInt_add, q, Int64.toInt_zero, Int.bmod_eq_of_le (by omega) (by omega)]
    omega

theorem signed_round (a : Int64) (h : a.toInt.natAbs ≤ 68719476736) :
    (round64 a).toInt = reference a.toInt ∧ (round64 a).toInt.natAbs ≤ 2048 := by
  rw [← sign_restore]
  unfold round64
  simp only [Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  split
  · have v : (-a).toInt = -a.toInt := by
      rw [Int64.toInt_neg, Int.bmod_eq_of_le (by omega) (by omega)]
    have b := mag_refines (-a) (by omega) (by omega)
    rw [v] at b
    rw [Int64.toInt_neg, Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  · have b := mag_refines a (by omega) (by omega)
    omega

def proposal (r : Row) := (round64 (mac r)).toInt
theorem row_refines (w : Frame) (ok : valid w = true) (i : Axis) :
    proposal (w i) = reference (dot (w i)) ∧ (proposal (w i)).natAbs ≤ 2048 := by
  have a := List.all_eq_true.mp ok (w i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq] at a
  have b := mac_exact _ a.2 (by omega)
  have h := signed_round (mac (w i)) (by rw [b.1]; exact b.2)
  rw [b.1] at h
  exact h

/- Robust chart in M49 and charged command in S05, at the interface only. -/
def shield (y p : Int) :=
  max (max (-164) (-((640 + max (-640) (y-2))/6)))
    (min (min 164 ((640 - min 640 (y+2))/6)) p)

def brake (y : Int) :=
  if y ≥ 4 then -(max 1 ((y-1)/4)) else if y ≤ -4 then max 1 ((-y-1)/4) else 0

def cap (y : Int) := min 164 (max 0 (638-y) / 6)
def sat (y p : Int) := if p < 0 then -min (-p) (cap (-y)) else min p (cap y)
def mag (u : Int) := max u (-u)
def stop (y : Int) :=
  let a := mag y
  let k := if a < 4 then 0 else max 1 ((a-1)/4)
  if y < 0 then k else -k
def cost (u : Int) := 6 * mag u

theorem saturates (y p : Int) :
    sat y p = shield y p ∧ -cap (-y) ≤ sat y p ∧ sat y p ≤ cap y := by
  unfold sat shield cap
  split <;> omega

theorem independent_brake (y : Int) (h : -642 ≤ y ∧ y ≤ 642) :
    stop y = brake y ∧ -cap (-y) ≤ stop y ∧ stop y ≤ cap y ∧ mag (stop y) ≤ 160 := by
  unfold stop brake cap mag
  dsimp only
  split <;> split <;> split <;> try split
  all_goals omega

structure Signal where
  pulse : Nat
  born : Nat
  issue : Nat
  view : Nat
  published : Bool
  done : Nat
  deriving DecidableEq

/- Only a publication that could still win this slot needs the no-alias premise.
   The issue/view ordinals are ghost data. Hardware sees their low bytes. -/
def window (s : Signal) : Prop :=
  s.published = true → s.born = s.pulse → s.done ≤ 76000 →
    s.issue ≤ s.view ∧ s.view ≤ s.issue + 255

def current (s : Signal) : Bool := decide (s.published = true ∧ s.born = s.pulse ∧
    s.done ≤ 76000 ∧ s.issue = s.view)
def gate (s : Signal) : Bool := decide (s.published = true ∧ s.born = s.pulse ∧
    s.done ≤ 76000 ∧ s.issue % 256 = s.view % 256)

theorem gate_exact (s : Signal) (h : window s) : gate s = current s := by
  unfold window at h
  unfold gate current
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d⟩
    have v := h a b c
    exact ⟨a,b,c,by omega⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,c,by rw [d]⟩

structure Out where
  drive : Bool
  cmd : Int
  debit : Int
  deriving DecidableEq

def fallback (y : Int) : Out := ⟨false, stop y, 0⟩
def latch (s : Signal) (w : Frame) (i : Axis) (y b : Int) : Out :=
  if gate s && valid w then
    let u := sat y (proposal (w i))
    if cost u ≤ b then ⟨true, u, cost u⟩ else fallback y
  else fallback y

def ideal (s : Signal) (w : Frame) (i : Axis) (y b : Int) : Out :=
  let c := shield y (reference (dot (w i)))
  if current s = true ∧ valid w = true ∧ cost c ≤ b then ⟨true, c, cost c⟩
  else ⟨false, brake y, 0⟩

theorem refines (s : Signal) (w : Frame) (i : Axis) (y b : Int)
    (h : window s) (r : -642 ≤ y ∧ y ≤ 642) :
    latch s w i y b = ideal s w i y b := by
  unfold latch ideal fallback
  rw [gate_exact s h, (independent_brake y r).1]
  cases current s <;> cases v : valid w <;> simp
  rw [(row_refines w v i).1, (saturates _ _).1]

theorem reject (s : Signal) (w : Frame) (i : Axis) (y b : Int)
    (h : window s)
    (bad : s.issue ≠ s.view ∨ s.born ≠ s.pulse ∨ s.published = false ∨
      76000 < s.done ∨ valid w = false) :
    latch s w i y b = fallback y := by
  have x : ¬ (current s = true ∧ valid w = true) := by
    simp only [current, decide_eq_true_eq]
    grind
  simp only [latch, gate_exact s h, Bool.and_eq_true, ite_eq_right x]

theorem watchdog (s t : Signal) (w : Frame) (i : Axis) (y b u v : Int)
    (on : (latch s w i u v).drive = true)
    (next : s.pulse < t.pulse) (same : t.born = s.born) :
    latch t w i y b = fallback y := by
  have a : s.born = s.pulse := by
    apply Decidable.byContradiction
    intro hn
    simp [latch, gate, hn, fallback] at on
  have z : t.born ≠ t.pulse := by omega
  simp [latch, gate, z]

/- Safety of the selected channel includes every integer gain from zero to six.
   Only current feedback, a viable starting position and a funded bank are used. -/
theorem selected_safe (s : Signal) (w : Frame) (i : Axis) (q y g b : Int)
    (hq : -640 ≤ q ∧ q ≤ 640) (hy : q-2 ≤ y ∧ y ≤ q+2)
    (hg : 0 ≤ g ∧ g ≤ 6) (hb : 0 ≤ b) :
    let a := latch s w i y b
    mag a.cmd ≤ 164 ∧ mag (q + g*a.cmd) ≤ 640 ∧
    0 ≤ a.debit ∧ a.debit ≤ b ∧ a.debit ≤ 984 := by
  have safe (u : Int) (lo : -cap (-y) ≤ u) (hi : u ≤ cap y) :
      mag u ≤ 164 ∧ mag (q + g*u) ≤ 640 ∧ 0 ≤ cost u ∧ cost u ≤ 984 := by
    unfold mag cost cap at *
    unfold mag
    by_cases pos : 0 ≤ u
    · have a := Int.mul_le_mul_of_nonneg_right hg.2 pos
      have z := Int.mul_nonneg hg.1 pos
      omega
    · have a := Int.mul_le_mul_of_nonneg_right hg.2 (show 0 ≤ -u by omega)
      have z := Int.mul_nonneg hg.1 (show 0 ≤ -u by omega)
      rw [Int.mul_neg] at a z
      omega
  have f := (independent_brake y (by omega)).2
  have j := safe _ f.1 f.2.1
  have c := (saturates y (proposal (w i))).2
  have k := safe _ c.1 c.2
  dsimp only [latch, fallback]
  split
  · split
    · exact ⟨k.1, k.2.1, k.2.2.1, by assumption, k.2.2.2⟩
    · exact ⟨j.1, j.2.1, by change (0 : Int) ≤ 0; decide, hb, by change (0 : Int) ≤ 984; decide⟩
  · exact ⟨j.1, j.2.1, by change (0 : Int) ≤ 0; decide, hb, by change (0 : Int) ≤ 984; decide⟩


/- Basic blocks of the three freestanding A64 leaf objects. Offsets and
   lengths are in instruction words. Rank pays for every successor choice.
   Walk allows a prefix ending even inside a block. -/
structure Block where
  pc : Nat
  len : Nat
  rank : Nat
  targets : List Nat
  deriving DecidableEq

def cert (xs : List Block) (limit : Nat) : Bool :=
  xs.all fun a => decide (0 < a.len ∧ a.len ≤ a.rank ∧ a.rank ≤ limit) &&
    a.targets.all fun pc =>
      xs.any (fun b => decide (b.pc = pc)) &&
      xs.all (fun b => decide (b.pc = pc → a.len + b.rank ≤ a.rank))

inductive Walk (xs : List Block) : Block → Nat → Prop where
  | last {a n} (mem : a ∈ xs) (used : n ≤ a.len) : Walk xs a n
  | step {a b n} (mem : a ∈ xs) (edge : b.pc ∈ a.targets)
      (tail : Walk xs b n) : Walk xs a (a.len+n)

theorem path_bound {xs : List Block} {limit : Nat} {a : Block} {n : Nat}
    (ok : cert xs limit = true) (p : Walk xs a n) :
    a ∈ xs ∧ n ≤ a.rank ∧ a.rank ≤ limit := by
  unfold cert at ok
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  induction p with
  | last mem used =>
    have h := (ok _ mem).1
    exact ⟨mem, Nat.le_trans used h.2.1, h.2.2⟩
  | step mem edge _ ih =>
    have h := ok _ mem
    have k := (h.2 _ edge).2 _ ih.1 rfl
    exact ⟨mem, Nat.le_trans (Nat.add_le_add_left ih.2.1 _) k, h.1.2.2⟩

def brakeCode : List Block :=
  [⟨0, 89, 89, []⟩]
def workerCode : List Block :=
  [⟨0, 201, 583, [201, 235]⟩,
   ⟨201, 22, 382, [223, 237]⟩,
   ⟨223, 12, 357, [252]⟩,
   ⟨235, 2, 10, [673]⟩,
   ⟨237, 15, 360, [252]⟩,
   ⟨252, 32, 345, [284, 296]⟩,
   ⟨284, 12, 310, [311]⟩,
   ⟨296, 15, 313, [311]⟩,
   ⟨311, 32, 298, [343, 355]⟩,
   ⟨343, 12, 263, [370]⟩,
   ⟨355, 15, 266, [370]⟩,
   ⟨370, 32, 251, [402, 414]⟩,
   ⟨402, 12, 216, [429]⟩,
   ⟨414, 15, 219, [429]⟩,
   ⟨429, 32, 204, [461, 473]⟩,
   ⟨461, 12, 169, [488]⟩,
   ⟨473, 15, 172, [488]⟩,
   ⟨488, 31, 157, [519, 531]⟩,
   ⟨519, 12, 123, [546]⟩,
   ⟨531, 15, 126, [546]⟩,
   ⟨546, 32, 111, [578, 590]⟩,
   ⟨578, 12, 76, [605]⟩,
   ⟨590, 15, 79, [605]⟩,
   ⟨605, 34, 64, [639, 651]⟩,
   ⟨639, 12, 27, [666]⟩,
   ⟨651, 15, 30, [666]⟩,
   ⟨666, 7, 15, [673]⟩,
   ⟨673, 8, 8, []⟩]
def commitCode : List Block :=
  [⟨0, 3, 95, [3, 95]⟩,
   ⟨3, 3, 92, [6, 95]⟩,
   ⟨6, 3, 89, [9, 95]⟩,
   ⟨9, 6, 86, [15, 95]⟩,
   ⟨15, 80, 80, []⟩,
   ⟨95, 17, 17, []⟩]

theorem code_certificates :
    cert brakeCode 89 = true ∧ cert workerCode 583 = true ∧ cert commitCode 95 = true := by
  decide +kernel

def Runs (xs : List Block) (n : Nat) : Prop := ∃ a, a.pc = 0 ∧ Walk xs a n

/- Cycle contract for a 100 MHz minimum clock. All times measured from
   sensor-ready. The independent lane strobes at 76000 even on a worker stall.
   The overhead fields include work outside the counted leaf functions. -/
structure Timing where
  feedback : Nat
  snapshot : Nat
  output : Nat
  nb : Nat
  np : Nat
  nc : Nat
  cpi : Nat
  deriving DecidableEq

def Rated (t : Timing) : Prop :=
  t.feedback ≤ 10000 ∧ t.snapshot ≤ 30000 ∧ t.output ≤ 12000 ∧
  t.nb ≤ 89 ∧ t.np ≤ 583 ∧ t.nc ≤ 95 ∧ t.cpi ≤ 64

def feedbackEnd (t : Timing) := t.feedback + t.nb*t.cpi
def workerEnd (t : Timing) := t.snapshot + t.np*t.cpi
def finish (t : Timing) := max 76000 (feedbackEnd t) + t.nc*t.cpi + t.output

theorem cycle_envelope (t : Timing) (r : Rated t) :
    t.nb + t.np + t.nc ≤ 767 ∧ feedbackEnd t ≤ 15696 ∧ workerEnd t ≤ 67312 ∧
    finish t ≤ 94080 ∧ finish t < 100000 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := r
  have x := Nat.mul_le_mul d g
  have y := Nat.mul_le_mul e g
  have z := Nat.mul_le_mul f g
  unfold feedbackEnd workerEnd finish
  unfold feedbackEnd
  omega


theorem object_wcet (t : Timing)
    (fb : t.feedback ≤ 10000) (snap : t.snapshot ≤ 30000)
    (io : t.output ≤ 12000) (clk : t.cpi ≤ 64)
    (b : Runs brakeCode t.nb) (p : Runs workerCode t.np) (c : Runs commitCode t.nc) :
    Rated t ∧ t.nb + t.np + t.nc ≤ 767 ∧ finish t ≤ 94080 := by
  obtain ⟨_,_,u⟩ := b
  obtain ⟨_,_,v⟩ := p
  obtain ⟨_,_,w⟩ := c
  obtain ⟨x,y,z⟩ := code_certificates
  have l := (path_bound x u).2
  have m := (path_bound y v).2
  have n := (path_bound z w).2
  have r : Rated t := ⟨fb,snap,io,Nat.le_trans l.1 l.2,
    Nat.le_trans m.1 m.2,Nat.le_trans n.1 n.2,clk⟩
  have d := cycle_envelope t r
  exact ⟨r,d.1,d.2.2.2.1⟩

theorem cutoff_sharp (t : Timing) (h : feedbackEnd t ≤ 76000) :
    finish t < 100000 ↔ t.nc*t.cpi + t.output < 24000 := by
  unfold finish
  omega

theorem timed_refinement (s : Signal) (t : Timing) (w : Frame) (i : Axis)
    (q y g b : Int) (r : Rated t) (h : window s)
    (hq : -640 ≤ q ∧ q ≤ 640) (hy : q-2 ≤ y ∧ y ≤ q+2)
    (hg : 0 ≤ g ∧ g ≤ 6) (hb : 0 ≤ b) :
    let a := latch s w i y b
    finish t < 100000 ∧ a = ideal s w i y b ∧ mag (q+g*a.cmd) ≤ 640 ∧
    (s.done ≤ workerEnd t → s.done ≤ 76000) ∧
    (s.done > 76000 → a = fallback y) ∧
    (a.drive = true → s.issue = s.view ∧ s.born = s.pulse ∧ s.published = true) := by
  have time := cycle_envelope t r
  have step := selected_safe s w i q y g b hq hy hg hb
  refine ⟨time.2.2.2.2, refines _ _ _ _ _ h (by omega), step.2.1,
    fun d => Nat.le_trans d (Nat.le_trans time.2.2.1 (by decide)), ?_, ?_⟩
  · intro d
    exact reject _ _ _ _ _ h (.inr (.inr (.inr (.inl d))))
  · intro on
    apply Decidable.byContradiction
    intro bad
    have z := reject s w i y b h (by grind)
    rw [z] at on
    contradiction

def pair (x : Int) : Term := (Int64.ofInt x, 4096)
def demo : Frame := fun i =>
  if i.val = 0 then ([-28672,2097152,-2097152,1,-1,4096,-4096,0] : List Int).map pair
  else List.replicate 8 (pair 2097152)
def live : Signal := ⟨41,41,511,511,true,67312⟩
def budget : Timing := ⟨10000,30000,12000,89,583,95,64⟩


/- These are syntactic path witnesses. No data-dependent feasibility is needed. -/
theorem maximal_paths :
    Runs brakeCode budget.nb ∧ Runs workerCode budget.np ∧ Runs commitCode budget.nc := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨⟨0,89,89,[]⟩, rfl, ?_⟩
    exact Walk.last (by decide +kernel) (by decide)
  · refine ⟨⟨0,201,583,[201,235]⟩, rfl, ?_⟩
    refine Walk.step (b := ⟨201,22,382,[223,237]⟩) (n := 382) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨237,15,360,[252]⟩) (n := 360) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨252,32,345,[284,296]⟩) (n := 345) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨296,15,313,[311]⟩) (n := 313) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨311,32,298,[343,355]⟩) (n := 298) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨355,15,266,[370]⟩) (n := 266) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨370,32,251,[402,414]⟩) (n := 251) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨414,15,219,[429]⟩) (n := 219) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨429,32,204,[461,473]⟩) (n := 204) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨473,15,172,[488]⟩) (n := 172) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨488,31,157,[519,531]⟩) (n := 157) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨531,15,126,[546]⟩) (n := 126) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨546,32,111,[578,590]⟩) (n := 111) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨590,15,79,[605]⟩) (n := 79) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨605,34,64,[639,651]⟩) (n := 64) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨651,15,30,[666]⟩) (n := 30) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨666,7,15,[673]⟩) (n := 15) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨673,8,8,[]⟩) (n := 8) (by decide +kernel) (by decide) ?_
    exact Walk.last (by decide +kernel) (by decide)
  · refine ⟨⟨0,3,95,[3,95]⟩, rfl, ?_⟩
    refine Walk.step (b := ⟨3,3,92,[6,95]⟩) (n := 92) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨6,3,89,[9,95]⟩) (n := 89) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨9,6,86,[15,95]⟩) (n := 86) (by decide +kernel) (by decide) ?_
    refine Walk.step (b := ⟨15,80,80,[]⟩) (n := 80) (by decide +kernel) (by decide) ?_
    exact Walk.last (by decide +kernel) (by decide)

theorem realizable :
    Rated budget ∧ window live ∧ valid demo = true ∧
    live.done = workerEnd budget ∧ feedbackEnd budget = 15696 ∧ finish budget = 94080 ∧
    (-640 : Int) ≤ 100 ∧ (100 : Int) ≤ 640 ∧ (100 : Int)-2 ≤ 100 ∧ (100 : Int) ≤ 100+2 ∧
    (0 : Int) ≤ 6 ∧ (6 : Int) ≤ 6 ∧ (0 : Int) ≤ 24 ∧
    dot (demo 0) = -117440512 ∧ proposal (demo 0) = -4 ∧
    latch live demo 0 100 24 = ⟨true,-4,24⟩ ∧
    ideal live demo 0 100 24 = ⟨true,-4,24⟩ ∧
    dot (demo 1) = 68719476736 ∧ proposal (demo 1) = 2048 ∧
    latch live demo 1 (-640) 984 = ⟨true,164,984⟩ ∧
    latch live demo 0 100 23 = ⟨false,-24,0⟩ ∧
    latch {live with pulse := 42} demo 0 76 24 = ⟨false,-18,0⟩ ∧
    latch {live with view := 512} demo 0 100 24 = ⟨false,-24,0⟩ ∧
    latch {live with published := false} demo 0 100 24 = ⟨false,-24,0⟩ ∧
    latch {live with done := 76001} demo 0 100 24 = ⟨false,-24,0⟩ := by
  unfold Rated window
  decide +kernel

theorem width_sharp :
    (∀ w : Frame, valid w = true → ∀ i : Axis, ∀ k : Nat,
      -(2^37) ≤ dot ((w i).take k) ∧ dot ((w i).take k) < 2^37) ∧
    valid demo = true ∧ ¬ (dot (demo 1) < 2^36) := by
  constructor
  · intro w h i k
    have b := (every_prefix w h i k).2.2
    omega
  · decide +kernel

theorem alias_boundary :
    let s := {live with view := 767}
    ¬window s ∧ gate s = true ∧ current s = false ∧
    latch s demo 0 100 24 = ⟨true,-4,24⟩ ∧ ideal s demo 0 100 24 = ⟨false,-24,0⟩ := by
  dsimp only
  unfold window
  decide +kernel

theorem hold_boundary :
    let u := (latch live demo 1 0 984).cmd
    let q := 6*u
    let a := latch {live with pulse := 42, published := false} demo 1 q 348
    q = 636 ∧ q+6*u = 1272 ∧ a = ⟨false,-158,0⟩ ∧ q+6*a.cmd = -312 := by
  decide +kernel

end M30

#print axioms M30.product_exact
#print axioms M30.sum_bound
#print axioms M30.mac_ring
#print axioms M30.mac_exact
#print axioms M30.every_prefix
#print axioms M30.reference_cell
#print axioms M30.unique_round
#print axioms M30.sign_restore
#print axioms M30.mag_refines
#print axioms M30.signed_round
#print axioms M30.row_refines
#print axioms M30.saturates
#print axioms M30.independent_brake
#print axioms M30.gate_exact
#print axioms M30.refines
#print axioms M30.reject
#print axioms M30.watchdog
#print axioms M30.selected_safe
#print axioms M30.path_bound
#print axioms M30.code_certificates
#print axioms M30.cycle_envelope
#print axioms M30.object_wcet
#print axioms M30.cutoff_sharp
#print axioms M30.timed_refinement
#print axioms M30.maximal_paths
#print axioms M30.realizable
#print axioms M30.width_sharp
#print axioms M30.alias_boundary
#print axioms M30.hold_boundary
