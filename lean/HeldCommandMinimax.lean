import Init

/- V4-M07. All safety statements concern integer samples. -/
namespace M07

/-- An affine upper barrier only needs its two endpoints. -/
theorem prefix_bound {n j a s : Int} (start : 0 ≤ s) (stop : n*a ≤ s)
    (lo : 0 ≤ j) (hi : j ≤ n) : j*a ≤ s := by
  by_cases p : 0 ≤ a
  · have := Int.mul_le_mul_of_nonneg_right hi p
    omega
  · have := Int.mul_nonpos_of_nonneg_of_nonpos lo (show a ≤ 0 by omega)
    omega

def band (r x : Int) : Prop := -r ≤ x ∧ x ≤ r

def Wins (H : Nat) (B E D y u : Int) : Prop :=
  ∀ (x : Int) (j : Nat) (w : Int), band B x → band E (y-x) → j ≤ H →
    band ((j : Int)*D) w → band B (x + (j : Int)*u + w)

def Viable (H : Nat) (B E D M : Int) : Prop :=
  ∀ y : Int, (∃ x, band B x ∧ band E (y-x)) → ∃ u, band M u ∧ Wins H B E D y u

/-- The largest action allowed by the right wall and the cap +D. -/
def grid (H : Nat) (B E D y : Int) : Int :=
  min D ((B - (H : Int)*D - min B (y+E)) / (H : Int))

theorem grid_certified {H : Nat} {B E D M : Int} (hH : 0 < H) (hD : 0 ≤ D)
    (room : E + (H : Int)*D + (H : Int)/2 ≤ B) (power : D ≤ M) (y : Int) :
    band M (grid H B E D y) ∧ Wins H B E D y (grid H B E D y) := by
  let n : Int := H
  let t := B - n*D - min B (y+E)
  have hn : 0 < n := by unfold n; omega
  change E + n*D + n/2 ≤ B at room
  have lower : -D ≤ t/n := by
    rw [Int.le_ediv_iff_mul_le hn, Int.neg_mul, Int.mul_comm D n]
    unfold t
    omega
  have q := Int.mul_ediv_add_emod t n
  have r0 := Int.emod_nonneg t (show n ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos t hn
  change band M (min D (t/n)) ∧ Wins H B E D y (min D (t/n))
  constructor
  · unfold band
    omega
  intro x j w sx sy hj sw
  unfold band at *
  have hjn : (j : Int) ≤ n := by unfold n; omega
  have leq : n * (min D (t/n) + D) ≤ B-x := by
    have c := Int.mul_le_mul_of_nonneg_left (show min D (t/n) ≤ t/n by omega)
      (show 0 ≤ n by omega)
    rw [Int.mul_add]
    have tx : t ≤ B - n*D - x := by unfold t; omega
    omega
  have geq : n * (D - min D (t/n)) ≤ B+x := by
    rw [Int.min_def]
    split
    · simp only [Int.sub_self, Int.mul_zero]
      omega
    · rw [Int.mul_sub]
      have tx : B - n*D - (x + 2*E) ≤ t := by unfold t; omega
      omega
  have a := prefix_bound (by omega) leq (by omega) hjn
  have b := prefix_bound (by omega) geq (by omega) hjn
  rw [Int.mul_add] at a
  rw [Int.mul_sub] at b
  omega

/-- A full sensor interval forces the held center into the shrunken band. -/
theorem center_forced {H : Nat} {B E D y u : Int} (hE : 0 ≤ E)
    (hd : 0 ≤ (H : Int)*D) (fits : band (B-E) y) (w : Wins H B E D y u) :
    band (B-E-(H : Int)*D) (y + (H : Int)*u) := by
  unfold Wins at w
  unfold band at *
  have l := w (y-E) H (-((H : Int)*D)) (by omega) (by omega) (by omega) (by omega)
  have r := w (y+E) H ((H : Int)*D) (by omega) (by omega) (by omega) (by omega)
  omega

/-- Both nearest grid points are priced, including odd horizons. -/
theorem half_cell {n u s : Int} (hn : 0 < n) (h : band s (n/2 + n*u)) : n/2 ≤ s := by
  unfold band at h
  by_cases p : 0 ≤ u
  · have := Int.mul_nonneg (show 0 ≤ n by omega) p
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) (show 0 ≤ n by omega)
    rw [Int.mul_neg, Int.mul_one] at this
    omega

theorem hold_grid_iff (H : Nat) (B E D M : Int) (hH : 0 < H)
    (hD : 1 ≤ D) (hE : 0 ≤ E ∧ E ≤ B) :
    Viable H B E D M ↔ E + (H : Int)*D + (H : Int)/2 ≤ B ∧ D ≤ M := by
  constructor
  · intro game
    have hn : 0 < (H : Int) := by omega
    have hd := Int.mul_le_mul_of_nonneg_left hD (show 0 ≤ (H : Int) by omega)
    rw [Int.mul_one] at hd
    obtain ⟨a, _, ha⟩ := game 0 ⟨0, by unfold band; omega, by unfold band; omega⟩
    have base := center_forced hE.1 (by omega) (by unfold band; omega) ha
    unfold band at base
    let k := (H : Int)/2
    have fit : band (B-E) k := by unfold band k; omega
    obtain ⟨b, _, hb⟩ := game k ⟨k, by unfold band at *; omega, by unfold band; omega⟩
    have gap := half_cell hn (center_forced hE.1 (by omega) fit hb)
    obtain ⟨c, cm, hc⟩ := game B ⟨B, by unfold band; omega, by unfold band; omega⟩
    unfold Wins at hc
    unfold band at cm hc
    have wall := hc B H ((H : Int)*D) (by omega) (by omega) (by omega) (by omega)
    have motor : c ≤ -D := by
      apply Int.le_of_mul_le_mul_left _ hn
      rw [Int.mul_neg]
      omega
    omega
  · rintro ⟨room, power⟩ y _
    exact ⟨_, grid_certified hH (by omega) room power y⟩

def deadline (B E D : Int) := (2*(B-E)+1)/(2*D+1)

theorem deadline_iff (H : Nat) (B E D M : Int) (hH : 0 < H)
    (hD : 1 ≤ D) (hE : 0 ≤ E ∧ E ≤ B) :
    Viable H B E D M ↔ (H : Int) ≤ deadline B E D ∧ D ≤ M := by
  rw [hold_grid_iff H B E D M hH hD hE]
  unfold deadline
  rw [Int.le_ediv_iff_mul_le (by omega : 0 < 2*D+1), Int.mul_add, Int.mul_one,
      ← Int.mul_assoc, Int.mul_comm (H : Int) 2, Int.mul_assoc]
  omega

theorem zero_noise (H : Nat) (B E M : Int) (hm : 0 ≤ M) : Viable H B E 0 M := by
  intro y _
  refine ⟨0, by unfold band; omega, ?_⟩
  intro x j w sx _ _ sw
  simp only [Int.mul_zero] at sw ⊢
  unfold band at *
  omega

namespace Coupled
variable {C W Y : Type}

/-- One compatible old state and one inequality. The extremizer is repeatable. -/
structure Row (C W : Type) where
  slack : Nat
  step : C → W → Int
  peak : C → W
  dominates : ∀ c w, step c w ≤ step c (peak c)

def rate (r : Row C W) (c : C) := r.step c (r.peak c)

def load (r : Row C W) (c : C) (w : Nat → W) : Nat → Int
  | 0 => 0
  | j+1 => load r c w j + r.step c (w j)

def Robust (rs : List (Row C W)) (c : C) (H : Nat) : Prop :=
  ∀ w : Nat → W, ∀ j ≤ H, ∀ r ∈ rs, load r c w j ≤ (r.slack : Int)

theorem load_le (r : Row C W) (c : C) (w : Nat → W) (j : Nat) :
    load r c w j ≤ (j : Int)*rate r c := by
  induction j with
  | zero => simp [load]
  | succ j ih =>
    have a : r.step c (w j) ≤ rate r c := r.dominates c _
    rw [load, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem load_peak (r : Row C W) (c : C) (j : Nat) :
    load r c (fun _ => r.peak c) j = (j : Int)*rate r c := by
  induction j with
  | zero => simp [load]
  | succ j ih =>
    rw [load, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    rfl

theorem endpoint_iff (rs : List (Row C W)) (c : C) (H : Nat) :
    Robust rs c H ↔ ∀ r ∈ rs, (H : Int)*rate r c ≤ (r.slack : Int) := by
  constructor
  · intro h r hr
    have := h (fun _ => r.peak c) H (by omega) r hr
    rwa [load_peak] at this
  · intro h w j hj r hr
    have stop := h r hr
    have := prefix_bound (by omega) stop (by omega : 0 ≤ (j : Int)) (by omega)
    exact Int.le_trans (load_le r c w j) this

/-- Compute the number of safe periods, truncated only at the caller's cap. -/
def life (cap : Nat) (r : Row C W) (c : C) : Nat :=
  if 0 < rate r c then min cap (((r.slack : Int)/rate r c).toNat) else cap

theorem life_iff {H cap : Nat} (hc : H ≤ cap) (r : Row C W) (c : C) :
    H ≤ life cap r c ↔ (H : Int)*rate r c ≤ (r.slack : Int) := by
  unfold life
  split
  next p =>
    have nz := Int.ediv_nonneg (show 0 ≤ (r.slack : Int) by omega) (Int.le_of_lt p)
    rw [← Int.le_ediv_iff_mul_le p]
    omega
  next p =>
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (H : Int) by omega)
      (show rate r c ≤ 0 by omega)
    omega

def least {A : Type} (cap : Nat) (f : A → Nat) : List A → Nat
  | [] => cap
  | a :: l => min (f a) (least cap f l)

def most {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | a :: l => max (f a) (most f l)

theorem least_iff {A : Type} {H cap : Nat} (hc : H ≤ cap) (f : A → Nat) (l : List A) :
    H ≤ least cap f l ↔ ∀ a ∈ l, H ≤ f a := by
  induction l with
  | nil => simp [least, hc]
  | cons a l ih => simp [least, Nat.le_min, ih]

theorem most_iff {A : Type} {H : Nat} (hp : 0 < H) (f : A → Nat) (l : List A) :
    H ≤ most f l ↔ ∃ a ∈ l, H ≤ f a := by
  induction l with
  | nil => simp [most, Nat.ne_of_gt hp]
  | cons a l ih =>
    rw [most, show H ≤ max (f a) (most f l) ↔ H ≤ f a ∨ H ≤ most f l by omega, ih]
    simp

def duration (cap : Nat) (rs : List (Row C W)) (c : C) :=
  least cap (fun r => life cap r c) rs

def ceiling (cap : Nat) (ys : List Y) (codes : List C) (rows : Y → List (Row C W)) :=
  least cap (fun y => most (duration cap (rows y)) codes) ys

def Viable (H : Nat) (ys : List Y) (codes : List C) (rows : Y → List (Row C W)) : Prop :=
  ∀ y ∈ ys, ∃ c ∈ codes, Robust (rows y) c H

theorem duration_iff {H cap : Nat} (hc : H ≤ cap) (rs : List (Row C W)) (c : C) :
    H ≤ duration cap rs c ↔ Robust rs c H := by
  unfold duration
  rw [least_iff hc, endpoint_iff]
  simp only [life_iff hc]

/-- The min over readings and max over joint codes is exact at every positive H. -/
theorem coupled_minimax {H cap : Nat} (hp : 0 < H) (hc : H ≤ cap)
    (ys : List Y) (codes : List C) (rows : Y → List (Row C W)) :
    Viable H ys codes rows ↔ H ≤ ceiling cap ys codes rows := by
  unfold Viable ceiling
  rw [least_iff hc]
  simp only [most_iff hp, duration_iff hc]

def select (H : Nat) (rs : List (Row C W)) (codes : List C) : Option C :=
  codes.find? (fun c => decide (H ≤ duration H rs c))

theorem select_sound {H : Nat} {rs : List (Row C W)} {codes : List C} {c : C}
    (ok : select H rs codes = some c) : c ∈ codes ∧ Robust rs c H := by
  unfold select at ok
  have t := List.find?_some ok
  exact ⟨List.mem_of_find?_eq_some ok, (duration_iff (Nat.le_refl H) rs c).mp
    (of_decide_eq_true t)⟩

theorem select_complete (H : Nat) (rs : List (Row C W)) (codes : List C) :
    select H rs codes = none ↔ ∀ c ∈ codes, ¬ Robust rs c H := by
  unfold select
  rw [List.find?_eq_none]
  simp only [decide_eq_true_eq, duration_iff (Nat.le_refl H)]

theorem rejects_iff (rs : List (Row C W)) (c : C) (H : Nat) :
    ¬ Robust rs c H ↔ ∃ r ∈ rs, (r.slack : Int) < (H : Int)*rate r c := by
  rw [endpoint_iff]
  simp only [Classical.not_forall, exists_prop, Int.not_le]

/-- One shared reading, possibly a different compatible state and face for each code. -/
theorem sharp_loss {H cap : Nat} (hp : 0 < H) (hc : H ≤ cap)
    (ys : List Y) (codes : List C) (rows : Y → List (Row C W)) :
    ceiling cap ys codes rows < H ↔
      ∃ y ∈ ys, ∀ c ∈ codes, ∃ r ∈ rows y,
        (r.slack : Int) < load r c (fun _ => r.peak c) H := by
  rw [← Nat.not_le, ← coupled_minimax hp hc]
  unfold Viable
  simp only [Classical.not_forall, exists_prop, not_exists, not_and, rejects_iff, load_peak]

/-- Any positive integral drift consumes at least one tick of slack per step. -/
theorem saturation {cap : Nat} {ys : List Y} {codes : List C} {rows : Y → List (Row C W)}
    (hp : 0 < cap) (bound : ∀ y ∈ ys, ∀ r ∈ rows y, r.slack < cap)
    (ok : cap ≤ ceiling cap ys codes rows) :
    ∀ y ∈ ys, ∃ c ∈ codes, ∀ H, Robust (rows y) c H := by
  intro y hy
  obtain ⟨c, hc, safe⟩ := (coupled_minimax hp (Nat.le_refl cap) ys codes rows).mpr ok y hy
  refine ⟨c, hc, fun H => (endpoint_iff _ _ _).mpr ?_⟩
  intro r hr
  have lim := bound y hy r hr
  have endpt := (endpoint_iff _ _ _).mp safe r hr
  have sign : rate r c ≤ 0 := by
    apply Classical.byContradiction
    intro pos
    have z := Int.mul_le_mul_of_nonneg_left (show 1 ≤ rate r c by omega)
      (show 0 ≤ (cap : Int) by omega)
    rw [Int.mul_one] at z
    omega
  have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (H : Int) by omega) sign
  omega

section Sensor
variable {I : Type}

/-- Integer box sensing, with independent radii across coordinates. -/
def Near (e y x : I → Int) := ∀ i, band (e i) (y i - x i)

def Narrow (e : I → Int) (xs : List (I → Int)) :=
  ∀ x ∈ xs, ∀ z ∈ xs, ∀ i, x i - z i ≤ 2 * e i

def common (e : I → Int) (xs : List (I → Int)) : I → Int :=
  fun i => ((xs.map (fun x => x i)).max?).getD 0 - e i

theorem joint_reading (e : I → Int) (xs : List (I → Int)) :
    Narrow e xs ↔ ∃ y, ∀ x ∈ xs, Near e y x := by
  constructor
  · intro small
    refine ⟨common e xs, ?_⟩
    intro x hx i
    have mem : x i ∈ xs.map (fun v => v i) := List.mem_map_of_mem hx
    unfold common band
    cases h : (xs.map (fun v => v i)).max? with
    | none =>
      rw [List.max?_eq_none_iff.mp h] at mem
      simp at mem
    | some m =>
      obtain ⟨present, bound⟩ := List.max?_eq_some_iff.mp h
      obtain ⟨v, hv, eq⟩ := List.mem_map.mp present
      have a := small v hv x hx i
      have b := bound _ mem
      simp only [Option.getD_some]
      omega
  · rintro ⟨y, hy⟩ x hx z hz i
    have a := hy x hx i
    have b := hy z hz i
    unfold band at *
    omega

def BoxGame (H : Nat) (e : I → Int) (xs : List (I → Int)) (codes : List C)
    (faces : (I → Int) → List (Row C W)) : Prop :=
  ∀ y, (∃ x ∈ xs, Near e y x) →
    ∃ c ∈ codes, ∀ x ∈ xs, Near e y x → Robust (faces x) c H

/-- A list of nearby states defeats the alphabet iff some observation is lost.
    One rejecting state per code suffices. No enumeration of the reading space occurs here. -/
theorem box_obstruction (H : Nat) (e : I → Int) (xs : List (I → Int)) (codes : List C)
    (faces : (I → Int) → List (Row C W)) :
    ¬ BoxGame H e xs codes faces ↔
      ∃ s : List (I → Int), s ≠ [] ∧ (∀ x ∈ s, x ∈ xs) ∧ Narrow e s ∧
        ∀ c ∈ codes, ∃ x ∈ s, ∃ r ∈ faces x, (r.slack : Int) < (H : Int)*rate r c := by
  classical
  constructor
  · intro bad
    unfold BoxGame at bad
    obtain ⟨y, hy⟩ := Classical.not_forall.mp bad
    obtain ⟨⟨z, hz, zn⟩, no⟩ := Classical.not_imp.mp hy
    let s := xs.filter (fun x => decide (Near e y x))
    have mem (x) : x ∈ s ↔ x ∈ xs ∧ Near e y x := by simp [s]
    have zmem := (mem z).mpr ⟨hz, zn⟩
    refine ⟨s, ?_, fun x hx => ((mem x).mp hx).1, (joint_reading e s).mpr
      ⟨y, fun x hx => ((mem x).mp hx).2⟩, ?_⟩
    · intro empty
      rw [empty] at zmem
      simp at zmem
    intro c hc
    have miss : ¬ ∀ x ∈ xs, Near e y x → Robust (faces x) c H :=
      fun ok => no ⟨c, hc, ok⟩
    obtain ⟨x, hx⟩ := Classical.not_forall.mp miss
    obtain ⟨inxs, h⟩ := Classical.not_imp.mp hx
    obtain ⟨near, fail⟩ := Classical.not_imp.mp h
    exact ⟨x, (mem x).mpr ⟨inxs, near⟩, (rejects_iff _ _ _).mp fail⟩
  · rintro ⟨s, nonempty, sub, small, bad⟩ game
    obtain ⟨y, hy⟩ := (joint_reading e s).mp small
    have existsMem : ∃ x, x ∈ s := by
      cases s with
      | nil => contradiction
      | cons a l => exact ⟨a, by simp⟩
    obtain ⟨a, ha⟩ := existsMem
    obtain ⟨c, hc, ok⟩ := game y ⟨a, sub a ha, hy a ha⟩
    obtain ⟨x, hx, fail⟩ := bad c hc
    exact (rejects_iff _ _ _).mpr fail (ok x (sub x hx) (hy x hx))

end Sensor
end Coupled

/- In the first H ticks of reserve above the disturbance and sensing cost,
   every vector of the inner action cube is individually forced. -/
section Cube
variable {I : Type}

def CubeGame (H : Nat) (B E D : Int) (A : (I → Int) → Prop) : Prop :=
  ∀ y : I → Int, (∃ x : I → Int, ∀ i, band B (x i) ∧ band E (y i - x i)) →
    ∃ u, A u ∧ ∀ i, Wins H B E D (y i) (u i)

theorem pin_axis {H : Nat} {B E D t u : Int} (hH : 0 < H) (he : 0 ≤ E)
    (hd : 0 ≤ (H : Int)*D) (thin : B < E + (H : Int)*D + (H : Int))
    (fit : band (B-E) (-((H : Int)*t))) (ok : Wins H B E D (-((H : Int)*t)) u) :
    u = t := by
  have pin := center_forced he hd fit ok
  unfold band at pin
  by_cases h : u < t
  · have := Int.mul_le_mul_of_nonneg_left (show u+1 ≤ t by omega)
      (show 0 ≤ (H : Int) by omega)
    rw [Int.mul_add, Int.mul_one] at this
    omega
  · by_cases h' : t < u
    · have := Int.mul_le_mul_of_nonneg_left (show t+1 ≤ u by omega)
        (show 0 ≤ (H : Int) by omega)
      rw [Int.mul_add, Int.mul_one] at this
      omega
    · omega

/-- In this whole band, viability is exactly inclusion of the full inner cube.
    Extra power outside cannot replace any of its codes. -/
theorem cube_rigidity (H : Nat) (B E D : Int) (A : (I → Int) → Prop)
    (hH : 0 < H) (he : 0 ≤ E) (hd : 0 ≤ D)
    (room : E + (H : Int)*D + (H : Int)/2 ≤ B)
    (thin : B < E + (H : Int)*D + (H : Int)) :
    CubeGame H B E D A ↔ ∀ t : I → Int, (∀ i, band D (t i)) → A t := by
  constructor
  · intro game t ht
    have n : 0 ≤ (H : Int) := by omega
    let y : I → Int := fun i => -((H : Int)*t i)
    have fit (i : I) : band (B-E) (y i) := by
      have a := Int.mul_le_mul_of_nonneg_left (ht i).1 n
      have b := Int.mul_le_mul_of_nonneg_left (ht i).2 n
      rw [Int.mul_neg] at a
      unfold band y
      omega
    have sensed (i : I) : band B (y i) ∧ band E (y i - y i) := by
      have := fit i
      unfold band at *
      omega
    obtain ⟨u, hu, win⟩ := game y ⟨y, sensed⟩
    have pin : u = t := funext (fun i =>
      pin_axis hH he (Int.mul_nonneg n hd) thin (fit i) (win i))
    rwa [← pin]
  · intro cover y _
    have cert (i : I) := grid_certified hH hd room (Int.le_refl D) (y i)
    exact ⟨fun i => grid H B E D (y i), cover _ (fun i => (cert i).1),
      fun i => (cert i).2⟩

end Cube

namespace Packing
variable {I : Type}

/-- Test only full sensor intervals. At either wall a truncated interval is
    contained in the corresponding last full interval. -/
theorem cover_iff (H : Nat) (B E D L : Int) (A : (I → Int) → Prop)
    (he : 0 ≤ E ∧ E ≤ B) (hd : 0 ≤ D) (hl : L = B-E-(H : Int)*D) :
    CubeGame H B E D A ↔ ∀ z : I → Int, (∀ i, band (B-E) (z i)) →
      ∃ u, A u ∧ ∀ i, band L ((H : Int)*u i - z i) := by
  constructor
  · intro game z hz
    have admissible (i : I) : band B (-z i) ∧ band E (-z i - -z i) := by
      have := hz i
      unfold band at *
      omega
    obtain ⟨u, hu, win⟩ := game (fun i => -z i) ⟨_, admissible⟩
    refine ⟨u, hu, fun i => ?_⟩
    have zi := hz i
    have a := center_forced he.1 (Int.mul_nonneg (by omega) hd)
      (by unfold band at *; omega) (win i)
    unfold band at *
    omega
  · intro cover y _
    let z (i : I) := max (-(B-E)) (min (B-E) (-y i))
    obtain ⟨u, hu, hit⟩ := cover z (by intro i; unfold z band; omega)
    refine ⟨u, hu, ?_⟩
    intro i x j w sx sy hj sw
    have a := hit i
    unfold z at a
    unfold band at *
    have r : (H : Int)*(u i+D) ≤ B-x := by rw [Int.mul_add]; omega
    have l : (H : Int)*(D-u i) ≤ B+x := by rw [Int.mul_sub]; omega
    have up := prefix_bound (by omega) r (by omega : 0 ≤ (j : Int)) (by omega)
    have dn := prefix_bound (by omega) l (by omega : 0 ≤ (j : Int)) (by omega)
    rw [Int.mul_add] at up
    rw [Int.mul_sub] at dn
    omega

def node (D k i : Int) := min D (-D+i*k)

/-- k is the largest integral spacing whose neighboring blocks leave no hole. -/
theorem cover_axis {h D L k z : Int} {n : Nat} (hp : 0 < h) (hk : 0 < k)
    (step : h*k ≤ 2*L+1) (reach : 2*D ≤ (n : Int)*k)
    (hz : band (h*D+L) z) :
    ∃ i : Fin (n+1), band L (h*node D k i.val - z) := by
  let a := z + h*D + L
  let t := h*k
  have ht : 0 < t := Int.mul_pos hp hk
  unfold band at hz
  have ha : 0 ≤ a := by unfold a; omega
  let q := a/t
  have hq : 0 ≤ q := Int.ediv_nonneg ha (by omega)
  have rem : 0 ≤ a - t*q ∧ a - t*q < t := by
    have r := Int.mul_ediv_add_emod a t
    have r0 := Int.emod_nonneg a (by omega : t ≠ 0)
    have r1 := Int.emod_lt_of_pos a ht
    unfold q
    omega
  have fit : band L (h*(-D+q*k)-z) := by
    have eq : h*(q*k) = t*q := by rw [Int.mul_comm q k, ← Int.mul_assoc]
    rw [Int.mul_add, Int.mul_neg, eq]
    change t ≤ 2*L+1 at step
    unfold a at rem
    unfold band
    omega
  by_cases clip : D ≤ -D+q*k
  · refine ⟨⟨n, by omega⟩, ?_⟩
    have last : node D k (n : Int) = D := by unfold node; omega
    change band L (h*node D k (n : Int) - z)
    rw [last]
    have cap := Int.mul_le_mul_of_nonneg_left clip (show 0 ≤ h by omega)
    unfold band at *
    omega
  · have bound : q < (n : Int) := by
      by_cases b : (n : Int) ≤ q
      · have := Int.mul_le_mul_of_nonneg_right b (show 0 ≤ k by omega)
        omega
      · omega
    refine ⟨⟨q.toNat, by omega⟩, ?_⟩
    have eq : node D k (q.toNat : Int) = -D+q*k := by
      rw [Int.toNat_of_nonneg hq]
      unfold node
      omega
    change band L (h*node D k (q.toNat : Int) - z)
    rwa [eq]

def productCode (I : Type) (D k : Int) (n : Nat) (u : I → Int) :=
  ∃ t : I → Fin (n+1), u = fun i => node D k (t i).val

theorem product_upper {H n : Nat} {B E D L k : Int} (hp : 0 < H) (he : 0 ≤ E ∧ E ≤ B)
    (hd : 0 ≤ D) (hl : L = B-E-(H : Int)*D) (hk : 0 < k)
    (step : (H : Int)*k ≤ 2*L+1) (reach : 2*D ≤ (n : Int)*k) :
    CubeGame H B E D (productCode I D k n) := by
  rw [cover_iff H B E D L _ he hd hl]
  intro z hz
  have hit (i : I) := cover_axis (z := z i) (by omega) hk step reach
    (by have := hz i; unfold band at *; omega)
  obtain ⟨t, ht⟩ := Classical.skolem.mp hit
  exact ⟨_, ⟨t, rfl⟩, ht⟩

/-- The leftmost target forces u ≤ -D. Each next target starts a disjoint block. -/
def target (h D L k i : Int) :=
  if i = 0 then -(h*D+L) else h*(-D+(i-1)*k)+L+1

theorem target_fits {h D L k : Int} {n : Nat} (hp : 0 < h) (hl : 0 ≤ L)
    (hk : 0 < k) (tight : ((n : Int)-1)*k < 2*D) (hd : 0 ≤ D) (i : Fin (n+1)) :
    band (h*D+L) (target h D L k i.val) := by
  have pos := Int.mul_nonneg (show 0 ≤ h by omega) hd
  unfold target band
  split
  · omega
  · have lo := Int.mul_nonneg (show 0 ≤ (i.val : Int)-1 by omega) (show 0 ≤ k by omega)
    have hi := Int.mul_le_mul_of_nonneg_right
      (show (i.val : Int)-1 ≤ (n : Int)-1 by omega) (show 0 ≤ k by omega)
    have a := Int.mul_le_mul_of_nonneg_left
      (show -D ≤ -D+((i.val : Int)-1)*k by omega) (show 0 ≤ h by omega)
    have b := Int.mul_le_mul_of_nonneg_left
      (show -D+1+((i.val : Int)-1)*k ≤ D by omega) (show 0 ≤ h by omega)
    rw [Int.mul_neg] at a
    rw [show -D+1+((i.val : Int)-1)*k = -D+((i.val : Int)-1)*k+1 by omega,
        Int.mul_add h _ 1, Int.mul_one] at b
    omega

theorem separated {h D L k u i j : Int} (hp : 0 < h) (hk : 0 < k)
    (gap : 2*L+1 < h*(k+1)) (hi : 0 ≤ i) (lt : i < j)
    (a : band L (h*u - target h D L k i)) (b : band L (h*u - target h D L k j)) :
    False := by
  have lo : -D+1+(j-1)*k ≤ u := by
    unfold band target at b
    rw [ite_eq_right (by omega : j ≠ 0)] at b
    have less : -D+(j-1)*k < u := by
      by_cases bad : u ≤ -D+(j-1)*k
      · have := Int.mul_le_mul_of_nonneg_left bad (show 0 ≤ h by omega)
        omega
      · omega
    omega
  have up : u ≤ -D+i*k := by
    unfold band target at a
    split at a
    · subst i
      rw [Int.zero_mul, Int.add_zero]
      apply Int.le_of_mul_le_mul_left _ hp
      rw [Int.mul_neg]
      omega
    · by_cases large : -D+i*k+1 ≤ u
      · have bad := Int.mul_le_mul_of_nonneg_left large (show 0 ≤ h by omega)
        have eq : h*(-D+i*k+1) = h*(-D+(i-1)*k) + h*(k+1) := by
          rw [← Int.mul_add, Int.sub_mul, Int.one_mul]
          congr 1
          omega
        rw [eq] at bad
        omega
      · omega
  have := Int.mul_le_mul_of_nonneg_right (show i ≤ j-1 by omega) (show 0 ≤ k by omega)
  omega

/-- Every winning alphabet admits an injection from all product indices. -/
theorem product_lower {H n : Nat} {B E D L k : Int} {A : (I → Int) → Prop}
    (hp : 0 < H) (he : 0 ≤ E ∧ E ≤ B) (hd : 0 ≤ D)
    (hl : L = B-E-(H : Int)*D) (hL : 0 ≤ L) (hk : 0 < k)
    (gap : 2*L+1 < (H : Int)*(k+1)) (tight : ((n : Int)-1)*k < 2*D)
    (win : CubeGame H B E D A) :
    ∃ f : (I → Fin (n+1)) → {u // A u}, ∀ s t, f s = f t → s = t := by
  rw [cover_iff H B E D L _ he hd hl] at win
  let z (s : I → Fin (n+1)) (i : I) := target H D L k (s i).val
  have fit (s : I → Fin (n+1)) (i : I) : band (B-E) (z s i) := by
    rw [show B-E = (H : Int)*D+L by omega]
    exact target_fits (by omega) hL hk tight hd (s i)
  have hits (s : I → Fin (n+1)) :
      ∃ u : {v // A v}, ∀ i, band L ((H : Int)*u.val i-z s i) := by
    obtain ⟨u, hu, ok⟩ := win _ (fit s)
    exact ⟨⟨u,hu⟩, ok⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp hits
  refine ⟨f, ?_⟩
  intro s t same
  funext i
  have a := hf s i
  have b := hf t i
  rw [same] at a
  unfold z at a b
  apply Fin.ext
  by_cases l : (s i).val < (t i).val
  · exact False.elim (separated (by omega) hk gap (by omega) (by omega) a b)
  by_cases r : (t i).val < (s i).val
  · exact False.elim (separated (by omega) hk gap (by omega) (by omega) b a)
  omega

end Packing

/- A pentagon with a single missing lattice corner. Both action and noise
   coordinates are integers. A legal joint command is zero or on the outer ring. -/
namespace Pentagon

def inside (a b : Int) := band 6 a ∧ band 6 b ∧ a+b ≤ 11
def consistent (p q a b : Int) := inside a b ∧ band 1 (p-a) ∧ band 1 (q-b)
def boundary (p q : Int) := ∃ a b, consistent p q a b ∧
  (a = -6 ∨ a = 6 ∨ b = -6 ∨ b = 6 ∨ a+b = 11)

def outer (u v : Int) := u = -2 ∨ u = 2 ∨ v = -2 ∨ v = 2
def alphabet (u v : Int) := band 2 u ∧ band 2 v ∧ (outer u v ∨ (u = 0 ∧ v = 0))
def good (H p q u v : Int) :=
  ∀ a b j w z : Int, consistent p q a b → 0 ≤ j → j ≤ H →
    band (2*j) w → band (2*j) z → inside (a+j*u+w) (b+j*v+z)

def roundAxis (p : Int) := max (-2) (min 2 (-((p+1)/2)))

theorem round_axis {p a : Int} (ha : band 6 a) (hp : band 1 (p-a)) :
    band 2 (a + 2*roundAxis p) ∧ (a + 2*roundAxis p = 2 → a = 6) := by
  unfold band roundAxis at *
  omega

theorem full_two (p q : Int) : band 2 (roundAxis p) ∧ band 2 (roundAxis q) ∧
    good 2 p q (roundAxis p) (roundAxis q) := by
  refine ⟨by unfold band roundAxis; omega, by unfold band roundAxis; omega, ?_⟩
  intro a b j w z h hj hk hw hz
  obtain ⟨⟨ha, hb, hab⟩, hp, hq⟩ := h
  have ax := round_axis ha hp
  have bx := round_axis hb hq
  unfold inside
  unfold band at *
  have steps : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases steps with rfl | rfl | rfl <;> omega

/-- Even the complete uncertainty fibre wins whenever it meets any proper face. -/
theorem boundary_two {p q : Int} (edge : boundary p q) :
    alphabet (roundAxis p) (roundAxis q) ∧ good 2 p q (roundAxis p) (roundAxis q) := by
  obtain ⟨u, v, ok⟩ := full_two p q
  refine ⟨⟨u, v, Or.inl ?_⟩, ok⟩
  obtain ⟨a, b, ⟨⟨ha,hb,_⟩, hp,hq⟩, onwall⟩ := edge
  unfold outer roundAxis
  unfold band at *
  omega

theorem all_one (p q : Int) : ∃ u v, alphabet u v ∧ good 1 p q u v := by
  by_cases o : outer (roundAxis p) (roundAxis q)
  · obtain ⟨u, v, ok⟩ := full_two p q
    refine ⟨_, _, ⟨u, v, Or.inl o⟩, ?_⟩
    intro a b j w z h hj hk
    exact ok a b j w z h hj (by omega)
  · refine ⟨0, 0, by unfold alphabet band outer; omega, ?_⟩
    intro a b j w z h hj hk hw hz
    unfold consistent inside at h
    unfold outer roundAxis at o
    unfold inside
    unfold band at *
    omega

/-- Two opposite states with opposite extreme disturbances force a missing code. -/
theorem interior_forces {u v : Int} (ok : good 2 2 0 u v) : u = -1 ∧ v = 0 := by
  have l := ok 1 (-1) 2 (-4) (-4) (by unfold consistent inside band; decide)
    (by decide) (by decide) (by unfold band; decide) (by unfold band; decide)
  have h := ok 3 1 2 4 4 (by unfold consistent inside band; decide)
    (by decide) (by decide) (by unfold band; decide) (by unfold band; decide)
  unfold inside band at l h
  omega

theorem interior_lost : ¬ boundary 2 0 ∧ (∃ a b, consistent 2 0 a b) ∧
    ∀ u v, alphabet u v → ¬ good 2 2 0 u v := by
  refine ⟨?_, ⟨2, 0, by unfold consistent inside band; decide⟩, ?_⟩
  · rintro ⟨a, b, h, edge⟩
    unfold consistent inside band at h
    omega
  · intro u v h ok
    have := interior_forces ok
    unfold alphabet outer band at h
    omega

theorem ring_iff (H : Int) (hp : 1 ≤ H) :
    (∀ p q, (∃ a b, consistent p q a b) → ∃ u v, alphabet u v ∧ good H p q u v) ↔ H = 1 := by
  constructor
  · intro g
    obtain ⟨u, v, mem, win⟩ := g 2 0 interior_lost.2.1
    by_cases h : 2 ≤ H
    · exfalso
      apply interior_lost.2.2 u v mem
      intro a b j w z hx hj hk
      exact win a b j w z hx hj (by omega)
    · omega
  · rintro rfl p q _
    exact all_one p q

end Pentagon

end M07

#print axioms M07.prefix_bound
#print axioms M07.grid_certified
#print axioms M07.center_forced
#print axioms M07.half_cell
#print axioms M07.hold_grid_iff
#print axioms M07.deadline_iff
#print axioms M07.zero_noise
#print axioms M07.Coupled.load_le
#print axioms M07.Coupled.load_peak
#print axioms M07.Coupled.endpoint_iff
#print axioms M07.Coupled.life_iff
#print axioms M07.Coupled.least_iff
#print axioms M07.Coupled.most_iff
#print axioms M07.Coupled.duration_iff
#print axioms M07.Coupled.coupled_minimax
#print axioms M07.Coupled.select_sound
#print axioms M07.Coupled.select_complete
#print axioms M07.Coupled.rejects_iff
#print axioms M07.Coupled.sharp_loss
#print axioms M07.Coupled.saturation
#print axioms M07.Coupled.joint_reading
#print axioms M07.Coupled.box_obstruction
#print axioms M07.pin_axis
#print axioms M07.cube_rigidity
#print axioms M07.Packing.cover_iff
#print axioms M07.Packing.cover_axis
#print axioms M07.Packing.product_upper
#print axioms M07.Packing.target_fits
#print axioms M07.Packing.separated
#print axioms M07.Packing.product_lower
#print axioms M07.Pentagon.round_axis
#print axioms M07.Pentagon.full_two
#print axioms M07.Pentagon.boundary_two
#print axioms M07.Pentagon.all_one
#print axioms M07.Pentagon.interior_forces
#print axioms M07.Pentagon.interior_lost
#print axioms M07.Pentagon.ring_iff
