import Init

/- Ordered fixed-point Householder words. The first list entry acts first.
   Vectors are observed on [0,n). Arithmetic in the checker is mathematical
   integer arithmetic. Only an accepted trace may be narrowed. -/
set_option autoImplicit false
namespace Jubilee.V5.M06

abbrev Vec := Nat → Int
def mag (x : Int) : Int := x.natAbs

/-- Floor division even for negative numerators, with one nearest-even decision. -/
def rne (p d : Int) : Int :=
  let q := p / d
  let t := 2 * (p % d)
  if t > d ∨ (t = d ∧ q % 2 = 1) then q + 1 else q

theorem rne_spec (p d : Int) (hd : 0 < d) :
    mag (2 * (d * rne p d - p)) ≤ d ∧
    (mag (2 * (d * rne p d - p)) = d → rne p d % 2 = 0) := by
  have := Int.emod_nonneg p (show d ≠ 0 by omega)
  have := Int.emod_lt_of_pos p hd
  have := Int.mul_ediv_add_emod p d
  unfold rne mag
  dsimp only
  split
  · rw [Int.mul_add, Int.mul_one]
    omega
  · omega

def dot : Nat → Vec → Vec → Int
  | 0, _, _ => 0
  | k+1, x, y => dot k x y + x k * y k

def diff (a : Int) (x : Vec) (b : Int) (y : Vec) : Vec :=
  fun i => a * x i - b * y i

def raw (n : Nat) (u x : Vec) : Vec :=
  diff (dot n u u) x (2 * dot n u x) u

def basis (s : Int) (j : Nat) : Vec := fun i => if i = j then s else 0

theorem dot_swap (n : Nat) (x y : Vec) : dot n x y = dot n y x := by
  induction n with
  | zero => rfl
  | succ k ih => rw [dot, dot, ih, Int.mul_comm (x k)]

theorem dot_diff (n : Nat) (a b : Int) (x u y : Vec) :
    dot n (diff a x b u) y = a * dot n x y - b * dot n u y := by
  induction n with
  | zero => simp [dot]
  | succ k ih =>
    simp only [dot, ih, diff]
    grind

theorem basis_dot (n j : Nat) (s : Int) (x : Vec) :
    dot n (basis s j) x = if j < n then s * x j else 0 := by
  induction n with
  | zero => simp [dot]
  | succ k ih =>
    rw [dot, ih]
    by_cases h : k = j
    · subst k
      simp [basis]
    · simp only [basis, h, ↓reduceIte, Int.zero_mul, Int.add_zero]
      split <;> split <;> first | rfl | omega

/-- Materialize row i as A e_i, A = D I - 2 u uᵀ. -/
def dense (n : Nat) (u x : Vec) : Vec :=
  fun i => dot n (raw n u (basis 1 i)) x

theorem dense_is_raw (n i : Nat) (u x : Vec) (hi : i < n) :
    dense n u x i = raw n u x i := by
  unfold dense raw
  rw [dot_diff, dot_swap n u (basis 1 i), basis_dot, basis_dot]
  simp only [hi, ↓reduceIte, diff]
  grind

/-- Denominator-cleared bilinear cancellation, with no unit-normal premise. -/
theorem raw_pair (n : Nat) (u x y : Vec) :
    dot n (raw n u x) (raw n u y) = dot n u u * dot n u u * dot n x y := by
  unfold raw
  rw [dot_diff, dot_swap n x, dot_diff, dot_swap n u (diff _ _ _ _), dot_diff,
      dot_swap n y x, dot_swap n y u]
  grind

structure Format where
  n : Nat
  bytes : Nat
  peak : Nat

def lim (f : Format) : Int := 2 ^ (8 * f.bytes - 1)
def fits (f : Format) (z : Int) : Bool := decide (-lim f ≤ z ∧ z < lim f)
def lane (f : Format) (z : Int) : Bool := fits f z && decide (mag z ≤ f.peak)
def every (n : Nat) (test : Nat → Bool) : Bool := (List.range n).all test

theorem every_iff (n : Nat) (test : Nat → Bool) :
    every n test = true ↔ ∀ i, i < n → test i = true := by
  simp only [every, List.all_eq_true, List.mem_range]

def pin (f : Format) (x : Vec) : Bool :=
  decide (0 < f.bytes) && every f.n (fun i => lane f (x i))

/-- The two reductions use increasing indices. Check products AND inclusive prefixes. -/
def reductions (f : Format) (u x : Vec) : Bool :=
  every f.n fun i =>
    fits f (u i) && fits f (u i * u i) && fits f (u i * x i) &&
    fits f (dot (i+1) u u) && fits f (dot (i+1) u x)

def finish (n : Nat) (d : Int) (z : Vec) : Vec :=
  fun i => if i < n then rne (z i) d else 0

def update (f : Format) (u x : Vec) := finish f.n (dot f.n u u) (raw f.n u x)

def safe (f : Format) (u x : Vec) : Bool :=
  let d := dot f.n u u
  let t := 2 * dot f.n u x
  let z := raw f.n u x
  pin f x && reductions f u x && decide (0 < d) && fits f t &&
    (every f.n fun i =>
      fits f (d * x i) && fits f (t * u i) && fits f (z i) &&
      fits f (z i / d) && fits f (z i % d) && fits f (2 * (z i % d))) &&
    pin f (update f u x)

def step (f : Format) (u x : Vec) : Option Vec :=
  if safe f u x then some (update f u x) else none

/-- Same admissibility contract. Dense intermediates are reference integers. -/
def matrixStep (f : Format) (u x : Vec) : Option Vec :=
  if safe f u x then some (finish f.n (dot f.n u u) (dense f.n u x)) else none

theorem accepted_iff (f : Format) (u x y : Vec) :
    step f u x = some y ↔ safe f u x = true ∧ y = update f u x := by
  unfold step
  split
  · rename_i h
    simp only [Option.some.injEq, h, true_and]
    exact eq_comm
  · rename_i h
    simp [h]

theorem accepted_facts {f : Format} {u x y : Vec} (h : step f u x = some y) :
    0 < dot f.n u u ∧ reductions f u x = true ∧
    ∀ i, i < f.n → mag (y i) ≤ f.peak ∧
      mag (2 * (dot f.n u u * y i - raw f.n u x i)) ≤ dot f.n u u := by
  obtain ⟨g, rfl⟩ := (accepted_iff _ _ _ _).mp h
  simp only [safe, Bool.and_eq_true, decide_eq_true_eq] at g
  have hd := g.1.1.1.2
  refine ⟨hd, g.1.1.1.1.2, ?_⟩
  intro i hi
  have hp := g.2
  simp only [pin, Bool.and_eq_true, every_iff, lane, decide_eq_true_eq] at hp
  refine ⟨(hp.2 i hi).2, ?_⟩
  simp only [update, finish, hi, ↓reduceIte]
  exact (rne_spec _ _ hd).1

/-- An out-of-range dot prefix cannot be hidden by later cancellation. -/
theorem prefix_reject (f : Format) (u x : Vec) (i : Nat) (hi : i < f.n)
    (bad : dot (i+1) u x < -lim f ∨ lim f ≤ dot (i+1) u x) :
    step f u x = none := by
  cases h : step f u x with
  | none => rfl
  | some y =>
    have red := (accepted_facts h).2.1
    have p := (every_iff _ _).mp red i hi
    simp only [Bool.and_eq_true, fits, decide_eq_true_eq] at p
    omega

theorem step_refines_matrix (f : Format) (u x : Vec) :
    step f u x = matrixStep f u x := by
  unfold step matrixStep
  split
  · apply congrArg some
    funext i
    unfold update finish
    split
    · rw [dense_is_raw _ _ _ _ (by assumption)]
    · rfl
  · rfl

structure Event where
  owner : Nat
  axis : Vec

abbrev Word := List Event
abbrev Kernel := Vec → Vec → Option Vec

def run (k : Kernel) : Word → Vec → Option Vec
  | [], x => some x
  | e :: w, x => (k e.axis x).bind (run k w)

def scan (f : Format) (drop : Nat → Bool) : Word → Vec → Option Vec
  | [], x => some x
  | e :: w, x =>
    if drop e.owner then scan f drop w x
    else (step f e.axis x).bind (scan f drop w)

def kept (drop : Nat → Bool) (w : Word) := w.filter fun e => !(drop e.owner)

theorem scan_eq_run (f : Format) (drop : Nat → Bool) (w : Word) (x : Vec) :
    scan f drop w x = run (step f) (kept drop w) x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    cases h : drop e.owner <;>
      simp only [scan, h, kept, List.filter, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, run]
    · exact congrArg (Option.bind (step f e.axis x)) (funext ih)
    · exact ih x

def hot (f : Format) (drop : Nat → Bool) (w : Word) (x : Vec) :=
  if pin f x then scan f drop w x else none

def cold (f : Format) (w : Word) (x : Vec) :=
  if pin f x then run (matrixStep f) w x else none

theorem replay (f : Format) (drop : Nat → Bool) (w : Word) (x : Vec) :
    hot f drop w x = cold f (kept drop w) x := by
  have eq : step f = matrixStep f := funext fun u => funext (step_refines_matrix f u)
  unfold hot cold
  rw [scan_eq_run, eq]

/-- One status octet, then little-endian two's complement coordinates on success. -/
def octets : Nat → Int → List UInt8
  | 0, _ => []
  | k+1, z => (z % 256).toNat.toUInt8 :: octets k (z / 256)

def wire (f : Format) : Option Vec → List UInt8
  | none => [0]
  | some x => 1 :: (List.range f.n).flatMap (fun i => octets f.bytes (x i))

theorem byte_replay (f : Format) (drop : Nat → Bool) (w : Word) (x : Vec) :
    wire f (hot f drop w x) = wire f (cold f (kept drop w) x) :=
  congrArg (wire f) (replay f drop w x)

/- Work at four times the integer Gram scale to retain the quarter-unit term. -/
theorem mag_mul (a b : Int) : mag (a * b) = mag a * mag b := by
  simp [mag, Int.natAbs_mul]

theorem mag_add (a b : Int) : mag (a + b) ≤ mag a + mag b := by
  have := Int.natAbs_add_le a b
  unfold mag
  omega

theorem mag_sub (a b : Int) : mag (a - b) ≤ mag a + mag b := by
  have := Int.natAbs_add_le a (-b)
  unfold mag
  rw [Int.sub_eq_add_neg]
  omega

/-- A local, data-dependent estimate from the two *rounded* outputs. -/
theorem cell_bound (d a b p q : Int) (hd : 0 < d)
    (hp : mag (2 * (d*a - p)) ≤ d) (hq : mag (2 * (d*b - q)) ≤ d) :
    mag (4 * (d*d*(a*b) - p*q)) ≤ d*d*(2*(mag a + mag b) + 1) := by
  let e := 2 * (d*a - p)
  let r := 2 * (d*b - q)
  have he : mag e ≤ d := hp
  have hr : mag r ≤ d := hq
  have md : mag d = d := by unfold mag; omega
  have cross (x t : Int) (ht : mag t ≤ d) :
      mag (d*x*t) ≤ d*mag x*d := by
    rw [mag_mul, mag_mul, md]
    exact Int.mul_le_mul_of_nonneg_left ht
      (Int.mul_nonneg (by omega) (by unfold mag; omega))
  have last : mag (e*r) ≤ d*d := by
    rw [mag_mul]
    exact Int.mul_le_mul he hr (by unfold mag; omega) (by omega)
  have identity : 4 * (d*d*(a*b) - p*q) = 2*(d*a*r + d*b*e) - e*r := by
    unfold e r
    grind
  rw [identity]
  have h := mag_sub (2*(d*a*r + d*b*e)) (e*r)
  rw [mag_mul 2, show mag 2 = 2 by decide] at h
  have := mag_add (d*a*r) (d*b*e)
  have := cross a r hr
  have := cross b e he
  rw [show d*d*(2*(mag a + mag b) + 1) = 2*(d*mag a*d + d*mag b*d) + d*d by grind]
  omega

theorem sum_cells (n : Nat) (d c : Int) (a b p q : Vec)
    (h : ∀ i, i < n → mag (4 * (d*d*(a i*b i) - p i*q i)) ≤ d*d*c) :
    mag (4 * (d*d*dot n a b - dot n p q)) ≤ d*d*(n*c) := by
  induction n with
  | zero => simp [dot, mag]
  | succ k ih =>
    have tail := ih (fun i hi => h i (by omega))
    have head := h k (by omega)
    rw [dot, dot, Int.natCast_succ,
      show 4 * (d*d*(dot k a b + a k*b k) - (dot k p q + p k*q k)) =
        4*(d*d*dot k a b - dot k p q) + 4*(d*d*(a k*b k) - p k*q k) by grind,
      show d*d*((↑k+1)*c) = d*d*(↑k*c) + d*d*c by grind]
    exact Int.le_trans (mag_add _ _) (Int.add_le_add tail head)

def cost (f : Format) : Int := f.n * (4*(f.peak : Int) + 1)

theorem step_gram {f : Format} {u x y a b : Vec}
    (ha : step f u x = some a) (hb : step f u y = some b) :
    mag (4 * (dot f.n a b - dot f.n x y)) ≤ cost f := by
  obtain ⟨hd, _, fa⟩ := accepted_facts ha
  have fb := (accepted_facts hb).2.2
  let d := dot f.n u u
  have ds : 0 < d*d := Int.mul_pos hd hd
  have h := sum_cells f.n d (4*(f.peak : Int) + 1) a b (raw f.n u x) (raw f.n u y)
    (fun i hi => by
      obtain ⟨pa, ea⟩ := fa i hi
      obtain ⟨pb, eb⟩ := fb i hi
      exact Int.le_trans (cell_bound d _ _ _ _ hd ea eb)
        (Int.mul_le_mul_of_nonneg_left (by omega) (by omega)))
  rw [raw_pair, show 4 * (d*d*dot f.n a b - dot f.n u u * dot f.n u u * dot f.n x y)
      = d*d*(4*(dot f.n a b - dot f.n x y)) by unfold d; grind,
      mag_mul, show mag (d*d) = d*d by unfold mag; omega] at h
  exact Int.le_of_mul_le_mul_left h ds

theorem word_gram {f : Format} (w : Word) {x y a b : Vec}
    (ha : run (step f) w x = some a) (hb : run (step f) w y = some b) :
    mag (4 * (dot f.n a b - dot f.n x y)) ≤ w.length * cost f := by
  induction w generalizing x y with
  | nil =>
    simp only [run, Option.some.injEq] at ha hb
    subst a b
    simp [mag]
  | cons e w ih =>
    rw [run] at ha hb
    cases hx : step f e.axis x with
    | none => simp [hx] at ha
    | some s =>
      cases hy : step f e.axis y with
      | none => simp [hy] at hb
      | some t =>
        rw [hx] at ha
        rw [hy] at hb
        have h := ih (x:=s) (y:=t) ha hb
        have k := step_gram hx hy
        rw [List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul,
          show 4 * (dot f.n a b - dot f.n x y) =
            4 * (dot f.n a b - dot f.n s t) + 4 * (dot f.n s t - dot f.n x y) by omega]
        exact Int.le_trans (mag_add _ _) (Int.add_le_add h k)

/-- Scaled basis probes define the rounded matrix, column by column. -/
def probes (f : Format) (drop : Nat → Bool) (w : Word) (s : Int) (c : Nat → Vec) : Prop :=
  ∀ i, i < f.n → hot f drop w (basis s i) = some (c i)

def defect (n : Nat) (s : Int) (c : Nat → Vec) (i j : Nat) : Int :=
  dot n (c i) (c j) - if i = j then s*s else 0

theorem entry_gram {f : Format} {drop : Nat → Bool} {w : Word} {s : Int} {c : Nat → Vec}
    (hc : probes f drop w s c) (i j : Nat) (hi : i < f.n) (hj : j < f.n) :
    4 * mag (defect f.n s c i j) ≤ (kept drop w).length * cost f := by
  have live (t : Nat) (ht : t < f.n) :
      run (step f) (kept drop w) (basis s t) = some (c t) := by
    have h := hc t ht
    unfold hot at h
    rw [scan_eq_run] at h
    split at h
    · exact h
    · contradiction
  have h := word_gram _ (live i hi) (live j hj)
  rw [basis_dot, ite_eq_left hi, mag_mul, show mag 4 = 4 by decide] at h
  unfold defect
  by_cases he : i = j
  · simpa only [basis, he, ↓reduceIte] using h
  · simpa only [basis, he, ↓reduceIte, Int.mul_zero] using h

def rowSum (a : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => rowSum a k + mag (a k)

def rowMax (a : Nat → Nat → Int) (n : Nat) : Nat → Int
  | 0 => 0
  | k+1 => max (rowMax a n k) (rowSum (a k) n)

theorem row_bound (a : Nat → Int) (n : Nat) (b : Int)
    (h : ∀ i, i < n → 4 * mag (a i) ≤ b) :
    4 * rowSum a n ≤ n*b := by
  induction n with
  | zero => simp [rowSum]
  | succ k ih =>
    have := ih (fun i hi => h i (by omega))
    have := h k (by omega)
    rw [rowSum, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- Four times the induced infinity norm of CᵀC - S²I, before division by S². -/
theorem rounded_gram {f : Format} {drop : Nat → Bool} {w : Word} {c : Nat → Vec}
    (frac : Nat) (hc : probes f drop w (2^frac) c) :
    4 * rowMax (defect f.n (2^frac) c) f.n f.n ≤
      f.n * ((kept drop w).length * cost f) := by
  let b : Int := (kept drop w).length * cost f
  have hb : 0 ≤ b := by
    unfold b cost
    exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have bound (k : Nat) (hk : k ≤ f.n) :
      4 * rowMax (defect f.n (2^frac) c) f.n k ≤ f.n*b := by
    induction k with
    | zero =>
      rw [rowMax, Int.mul_zero]
      exact Int.mul_nonneg (by omega) hb
    | succ k ih =>
      have ht := ih (by omega)
      have hr := row_bound (defect f.n (2^frac) c k) f.n b
        (fun j hj => entry_gram hc k j (by omega) hj)
      rw [rowMax]
      omega
  exact bound f.n (Nat.le_refl _)

namespace Example
def fmt : Format := ⟨3, 2, 1100⟩
def triple (x y z : Int) : Vec := fun i => if i = 0 then x else if i = 1 then y else z
def tape : Word :=
  [⟨7, triple 1 2 0⟩, ⟨9, triple 1 (-1) 2⟩, ⟨4, triple 2 1 (-1)⟩, ⟨7, triple 1 0 2⟩]
def cut (i : Nat) := decide (i = 9)
def sample (i : Nat) := hot fmt cut tape (basis (2^10) i)
def cols (i : Nat) : Vec := (sample i).getD (fun _ => 0)

theorem live_probes : probes fmt cut tape (2^10) cols := by
  have h : every 3 (fun i => (sample i).isSome) = true := by decide
  intro i hi
  have e := (every_iff _ _).mp h i hi
  change sample i = some ((sample i).getD (fun _ => 0))
  cases eq : sample i with
  | none => simp [eq] at e
  | some v => rfl

theorem joint_witness :
    probes fmt cut tape (2^10) cols ∧
    wire fmt (sample 0) = [1,96,0,69,252,158,254] ∧
    wire fmt (cold fmt (kept cut tape) (basis (2^10) 0)) = wire fmt (sample 0) ∧
    wire fmt (hot fmt (fun _ => false) tape (basis (2^10) 0)) ≠ wire fmt (sample 0) ∧
    defect 3 (2^10) cols 0 1 = -245 ∧
    rowMax (defect 3 (2^10) cols) 3 3 = 2647 ∧
    4 * rowMax (defect 3 (2^10) cols) 3 3 ≤ 3 * ((kept cut tape).length * cost fmt) := by
  refine ⟨live_probes, ?_, (byte_replay fmt cut tape _).symm, ?_, ?_, ?_,
    rounded_gram 10 live_probes⟩ <;> decide

/-- Distinct accepted anchors coalesce. Even a one-letter reversal cannot repair both. -/
theorem collision :
    let u := triple 1 4 0
    let x := triple 1 1 0
    let y := triple 0 1 0
    wire fmt (some x) ≠ wire fmt (some y) ∧
    wire fmt (step fmt u x) = [1,0,0,255,255,0,0] ∧
    wire fmt (step fmt u y) = [1,0,0,255,255,0,0] ∧
    wire fmt ((step fmt u x).bind (step fmt u)) = wire fmt (some y) := by
  decide

theorem signed_ties :
    let f : Format := ⟨4, 1, 100⟩
    let u : Vec := fun _ => 1
    wire f (step f u (basis 1 0)) = [1,0,0,0,0] ∧
    wire f (step f u (basis 3 0)) = [1,2,254,254,254] := by
  decide

/-- When every rounded coordinate vanishes, the quarter-unit term can be exact. -/
theorem quarter_attained :
    let f : Format := ⟨4, 1, 100⟩
    let u : Vec := fun _ => 1
    let x := basis 1 0
    let y := update f u x
    step f u x = some y ∧ rowSum y f.n = 0 ∧
    4 * mag (dot f.n y y - dot f.n x x) = (f.n : Int) := by
  dsimp only
  exact ⟨rfl, by decide, by decide⟩

theorem cancelled_overflow :
    let f : Format := ⟨4, 1, 100⟩
    let u : Vec := fun _ => 1
    let x : Vec := fun i => if i < 2 then 64 else -64
    pin f x = true ∧ dot 2 u x = 128 ∧ dot 4 u x = 0 ∧
    step f u x = none ∧
    wire f (hot f (fun _ => true) [⟨3,u⟩] x) = [1,64,64,192,192] := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  exact prefix_reject _ _ _ 1 (by decide) (by decide)

end Example
#print axioms rne_spec
#print axioms dot_swap
#print axioms dot_diff
#print axioms basis_dot
#print axioms dense_is_raw
#print axioms raw_pair
#print axioms every_iff
#print axioms accepted_iff
#print axioms accepted_facts
#print axioms prefix_reject
#print axioms step_refines_matrix
#print axioms scan_eq_run
#print axioms replay
#print axioms byte_replay
#print axioms mag_mul
#print axioms mag_add
#print axioms mag_sub
#print axioms cell_bound
#print axioms sum_cells
#print axioms step_gram
#print axioms word_gram
#print axioms entry_gram
#print axioms row_bound
#print axioms rounded_gram
#print axioms Example.live_probes
#print axioms Example.joint_witness
#print axioms Example.collision
#print axioms Example.signed_ties
#print axioms Example.quarter_attained
#print axioms Example.cancelled_overflow
end Jubilee.V5.M06
