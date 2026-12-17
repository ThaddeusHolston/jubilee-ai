import Init

/-!
V6-M14. All coordinates are signed grid ticks. Each Axis is a distinct
read after subtracting its fixed centre. Errors form an integer product
box. A box gate uses total width excess with cutoff zero. An ellipsoid
uses positive diagonal weights and a closed squared-energy cutoff.
-/
set_option autoImplicit false
namespace Jubilee.V6.M14

inductive Shape where
  | box | ell
  deriving DecidableEq

structure Axis where
  d : Int
  err : Nat
  extra : Nat  -- weight minus one
  width : Nat

abbrev Row := List Axis
def near (a : Axis) := a.d.natAbs - a.err
def far (a : Axis) := a.d.natAbs + a.err
def mid (a : Axis) := a.d.natAbs
def cost (k : Shape) (a : Axis) (r : Nat) : Nat :=
  match k with
  | .box => r - a.width
  | .ell => (a.extra + 1) * (r * r)

def score (k : Shape) (f : Axis → Nat) : Row → Nat
  | [] => 0
  | a :: l => cost k a (f a) + score k f l

/-- An independently chosen signed observation per occurrence. -/
def Possible (k : Shape) : Row → Nat → Prop
  | [], s => s = 0
  | a :: l, s => ∃ z : Int, ∃ t : Nat, (z - a.d).natAbs ≤ a.err ∧
      Possible k l t ∧ s = cost k a z.natAbs + t

theorem axis_exact (a : Axis) (r : Nat) :
    (∃ z : Int, (z - a.d).natAbs ≤ a.err ∧ z.natAbs = r) ↔
      near a ≤ r ∧ r ≤ far a := by
  unfold near far
  constructor
  · rintro ⟨z, hz, rfl⟩
    omega
  · intro h
    by_cases p : 0 ≤ a.d
    · exact ⟨r, by omega, by omega⟩
    · exact ⟨-(r : Int), by omega, by omega⟩

theorem cost_mono (k : Shape) (a : Axis) {u v : Nat} (h : u ≤ v) :
    cost k a u ≤ cost k a v := by
  cases k with
  | box => exact Nat.sub_le_sub_right h _
  | ell => exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)

theorem bounds (k : Shape) (l : Row) {s : Nat} (h : Possible k l s) :
    score k near l ≤ s ∧ s ≤ score k far l := by
  induction l generalizing s with
  | nil => simp [Possible] at h; simp [h, score]
  | cons a l ih =>
    obtain ⟨z, t, hz, ht, rfl⟩ := h
    obtain ⟨hl, hu⟩ := (axis_exact a z.natAbs).mp ⟨z, hz, rfl⟩
    exact ⟨Nat.add_le_add (cost_mono k a hl) (ih ht).1,
           Nat.add_le_add (cost_mono k a hu) (ih ht).2⟩

theorem realize (k : Shape) (l : Row) (f : Axis → Nat)
    (h : ∀ a, near a ≤ f a ∧ f a ≤ far a) : Possible k l (score k f l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨z, hz, he⟩ := (axis_exact a (f a)).mpr (h a)
    exact ⟨z, _, hz, ih, by rw [he, score]⟩

theorem endpoints (k : Shape) (l : Row) :
    Possible k l (score k near l) ∧ Possible k l (score k mid l) ∧
    Possible k l (score k far l) := by
  exact ⟨realize _ _ _ (by intro a; unfold near far; omega),
    realize _ _ _ (by intro a; unfold near mid far; omega),
    realize _ _ _ (by intro a; unfold near far; omega)⟩

def AlwaysOn (k : Shape) (l : Row) (t : Nat) :=
  ∀ s, Possible k l s → s ≤ t
def AlwaysOff (k : Shape) (l : Row) (t : Nat) :=
  ∀ s, Possible k l s → t < s

theorem robust_on_iff (k : Shape) (l : Row) (t : Nat) :
    AlwaysOn k l t ↔ score k far l ≤ t :=
  ⟨fun h => h _ (endpoints k l).2.2,
   fun h _ hs => Nat.le_trans (bounds k l hs).2 h⟩

theorem robust_off_iff (k : Shape) (l : Row) (t : Nat) :
    AlwaysOff k l t ↔ t < score k near l :=
  ⟨fun h => h _ (endpoints k l).1,
   fun h _ hs => Nat.lt_of_lt_of_le h (bounds k l hs).1⟩

theorem both_answers_iff (k : Shape) (l : Row) (t : Nat) :
    ((∃ s, Possible k l s ∧ s ≤ t) ∧ (∃ s, Possible k l s ∧ t < s)) ↔
    score k near l ≤ t ∧ t < score k far l := by
  constructor
  · rintro ⟨⟨s, hs, hs'⟩, ⟨q, hq, hq'⟩⟩
    exact ⟨Nat.le_trans (bounds k l hs).1 hs', Nat.lt_of_lt_of_le hq' (bounds k l hq).2⟩
  · intro h
    exact ⟨⟨_, (endpoints k l).1, h.1⟩, ⟨_, (endpoints k l).2.2, h.2⟩⟩

def stableBit (k : Shape) (l : Row) (t : Nat) : Prop :=
  ∀ s, Possible k l s → (s ≤ t ↔ score k mid l ≤ t)

theorem observation_equivalence (k : Shape) (l : Row) (t : Nat) :
    stableBit k l t ↔ score k far l ≤ t ∨ t < score k near l := by
  rw [← robust_on_iff, ← robust_off_iff]
  constructor
  · intro h
    by_cases hm : score k mid l ≤ t
    · exact Or.inl (fun s hs => (h s hs).mpr hm)
    · exact Or.inr (fun s hs => Nat.lt_of_not_le (fun h' => hm ((h s hs).mp h')))
  · intro h s hs
    have h0 := (endpoints k l).2.1
    rcases h with on | off
    · exact iff_of_true (on _ hs) (on _ h0)
    · exact iff_of_false (Nat.not_le_of_lt (off _ hs)) (Nat.not_le_of_lt (off _ h0))

theorem box_gate_iff_robust_threshold (l : Row) :
    (AlwaysOn .box l 0 ↔ ∀ a ∈ l, a.d.natAbs + a.err ≤ a.width) ∧
    (AlwaysOff .box l 0 ↔ ∃ a ∈ l, a.width + a.err < a.d.natAbs) := by
  rw [robust_on_iff, robust_off_iff]
  induction l with
  | nil => simp [score]
  | cons a l ih =>
    have ex : (∃ b ∈ a :: l, b.width + b.err < b.d.natAbs) ↔
        a.width + a.err < a.d.natAbs ∨ ∃ b ∈ l, b.width + b.err < b.d.natAbs := by
      simp
    simp only [score, cost, far, near, List.forall_mem_cons, ex]
    rw [← ih.1, ← ih.2]
    omega

/-- The least threshold fitting the whole positive calibration list. -/
def need (k : Shape) : List Row → Nat
  | [] => 0
  | l :: ls => max (score k far l) (need k ls)

def Fits (k : Shape) (pos neg : List Row) (t : Nat) :=
  (∀ l ∈ pos, AlwaysOn k l t) ∧ (∀ l ∈ neg, AlwaysOff k l t)

theorem feasible_interval (k : Shape) (pos neg : List Row) (t : Nat) :
    Fits k pos neg t ↔ need k pos ≤ t ∧ ∀ l ∈ neg, t < score k near l := by
  simp only [Fits, robust_on_iff, robust_off_iff]
  suffices (∀ l ∈ pos, score k far l ≤ t) ↔ need k pos ≤ t by rw [this]
  induction pos with
  | nil => simp [need]
  | cons a l ih => simp only [List.forall_mem_cons, need, ih, Nat.max_le]

theorem ellipsoid_fit_iff (pos neg : List Row) :
    (∃ t, Fits .ell pos neg t) ↔ ∀ l ∈ neg, need .ell pos < score .ell near l := by
  constructor
  · rintro ⟨t, ht⟩ l hl
    obtain ⟨hp, hn⟩ := (feasible_interval _ _ _ _).mp ht
    exact Nat.lt_of_le_of_lt hp (hn l hl)
  · intro h
    exact ⟨_, (feasible_interval _ _ _ _).mpr ⟨Nat.le_refl _, h⟩⟩

/-- A bounded ignored energy b can be added for compact full-dimensional
    semantics. The minimum universal scale is B+1. Use wide arithmetic. -/
theorem compact_scale_iff (S B : Nat) :
    (∀ q t b : Nat, b ≤ B → (S*q + b ≤ S*t + B ↔ q ≤ t)) ↔ B < S := by
  constructor
  · intro h
    have hn := h 1 0 0 (Nat.zero_le _)
    simpa using hn
  · intro h q t b hb
    constructor
    · intro he
      apply Nat.le_of_not_gt
      intro hn
      have hu := Nat.mul_le_mul_left S (show t+1 ≤ q by omega)
      rw [Nat.mul_succ] at hu
      omega
    · intro he
      exact Nat.add_le_add (Nat.mul_le_mul_left _ he) hb

/-- The runtime enforces these per-axis caps before NumPy narrowing. -/
theorem kernel_score_cap (k : Shape) (l : Row) (n : Nat)
    (hl : l.length ≤ n)
    (h : ∀ a ∈ l, far a ≤ 2097152 ∧ a.extra < 256) :
    score k far l ≤ n * (256 * (2097152 * 2097152)) := by
  induction l generalizing n with
  | nil => simp [score]
  | cons a l ih =>
    obtain ⟨hf, hw⟩ := h a (by simp)
    have hc : cost k a (far a) ≤ 256 * (2097152 * 2097152) := by
      cases k with
      | box => simp only [cost]; omega
      | ell => exact Nat.mul_le_mul (show a.extra + 1 ≤ 256 by omega) (Nat.mul_le_mul hf hf)
    cases n with
    | zero => simp at hl
    | succ n =>
      rw [Nat.succ_mul, Nat.add_comm, score]
      exact Nat.add_le_add hc (ih n (by simpa using hl) (fun b hb => h b (by simp [hb])))

def good : Row := [⟨-3,1,1,4⟩, ⟨1,2,2,3⟩]
def bad : Row := [⟨7,1,1,4⟩, ⟨-2,2,2,3⟩]
def touch : Row := [⟨5,1,1,4⟩, ⟨-5,2,2,3⟩]

theorem calibration_witness :
    score .ell near good = 8 ∧ score .ell mid good = 21 ∧ score .ell far good = 59 ∧
    score .ell near bad = 72 ∧ score .ell near touch = 59 ∧
    Fits .ell [good] [bad] 59 ∧ ¬ Fits .ell [good] [bad] 58 ∧
    ¬ Fits .ell [good] [bad] 72 ∧ ¬ ∃ t, Fits .ell [good] [touch] t := by
  rw [ellipsoid_fit_iff]
  simp only [feasible_interval, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  decide

theorem box_witness :
    AlwaysOn .box good 0 ∧ AlwaysOff .box bad 0 ∧ ¬ stableBit .box touch 0 ∧
    ¬ stableBit .ell good 58 ∧ stableBit .ell good 59 := by
  simp only [robust_on_iff, robust_off_iff, observation_equivalence]
  decide

theorem cap_witness :
    score .ell far (List.replicate 64 ⟨-2097152,0,255,0⟩) = 2^56 ∧
    2^56 < (2^63 : Nat) ∧ 4*60 + 0 ≤ 4*59 + 4 ∧
    ¬ (5*60 + 0 ≤ 5*59 + 4) := by decide

/- When can one shape replace the other on the *same* noisy input?
   Joint retains correlation between box excess and ellipsoid energy. -/
def Joint : Row → Nat → Nat → Prop
  | [], b, q => b = 0 ∧ q = 0
  | a :: l, b, q => ∃ z : Int, ∃ u v : Nat, (z-a.d).natAbs ≤ a.err ∧ Joint l u v ∧
      b = cost .box a z.natAbs + u ∧ q = cost .ell a z.natAbs + v

def corner (a : Axis) := min (far a) a.width
def escape (a : Axis) := max (near a) (a.width+1)
def jump (a : Axis) := cost .ell a (escape a) - cost .ell a (near a)

theorem joint_realize (l : Row) (f : Axis → Nat)
    (h : ∀ a ∈ l, near a ≤ f a ∧ f a ≤ far a) :
    Joint l (score .box f l) (score .ell f l) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨z, hz, he⟩ := (axis_exact a _).mpr (h a (by simp))
    exact ⟨z, _, _, hz, ih (fun b hb => h b (by simp [hb])),
      by rw [he, score], by rw [he, score]⟩

theorem corner_attained (l : Row) (h : ∀ a ∈ l, near a ≤ a.width) :
    Joint l 0 (score .ell corner l) := by
  have e : score .box corner l = 0 := by
    clear h
    induction l with
    | nil => rfl
    | cons a l ih => simp only [score, cost, corner, ih]; omega
  rw [← e]
  apply joint_realize
  intro a ha
  have h1 := h a ha
  unfold corner
  unfold near far at *
  omega

theorem joint_bounds (l : Row) {b q : Nat} (h : Joint l b q) :
    score .ell near l ≤ q ∧
    (b = 0 → (∀ a ∈ l, near a ≤ a.width) ∧ q ≤ score .ell corner l) ∧
    (0 < b → ∃ a ∈ l, a.width < far a ∧ score .ell near l + jump a ≤ q) := by
  induction l generalizing b q with
  | nil => simp [Joint] at h; simp [h, score]
  | cons a l ih =>
    obtain ⟨z,u,v,hz,hv,rfl,rfl⟩ := h
    obtain ⟨lo,hi⟩ := (axis_exact a _).mp ⟨z,hz,rfl⟩
    obtain ⟨base,inside,outside⟩ := ih hv
    have ca := cost_mono .ell a lo
    simp only [score, show cost .box a z.natAbs = z.natAbs - a.width from rfl]
    refine ⟨Nat.add_le_add ca base, ?_, ?_⟩
    · intro he
      obtain ⟨w,e⟩ := inside (by omega)
      rw [List.forall_mem_cons]
      exact ⟨⟨by omega, w⟩, Nat.add_le_add (cost_mono .ell a (by unfold corner; omega)) e⟩
    · intro hb
      by_cases h1 : a.width < z.natAbs
      · have c := cost_mono .ell a (show escape a ≤ z.natAbs by unfold escape; omega)
        exact ⟨a, by simp, by omega, by unfold jump; omega⟩
      · obtain ⟨j,hj,hf,he⟩ := outside (by omega)
        exact ⟨j, by simp [hj], hf, by omega⟩

theorem escape_attained (l : Row) (a : Axis) (ha : a ∈ l) (h : a.width < far a) :
    ∃ b, 0 < b ∧ Joint l b (score .ell near l + jump a) := by
  induction l with
  | nil => simp at ha
  | cons j l ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · have hr : near a ≤ escape a ∧ escape a ≤ far a := by
        unfold escape near far at *
        omega
      obtain ⟨z,hz,he⟩ := (axis_exact _ _).mpr hr
      have hc := cost_mono .ell a hr.1
      refine ⟨cost .box a (escape a) + score .box near l, ?_, z, _, _, hz,
        joint_realize l near (by intro x _; unfold near far; omega), ?_, ?_⟩
      · simp only [cost, escape]; omega
      · rw [he]
      · rw [he, score]; unfold jump; omega
    · obtain ⟨b,hb,hv⟩ := ih hm
      obtain ⟨z,hz,he⟩ := (axis_exact j (near j)).mpr (by unfold near far; omega)
      refine ⟨cost .box j (near j) + b, by omega, z, _, _, hz, hv, ?_, ?_⟩
      · rw [he]
      · rw [he, score]; omega

def Same (l : Row) (t : Nat) := ∀ b q, Joint l b q → (b = 0 ↔ q ≤ t)

theorem box_ellipsoid_iff (l : Row) (t : Nat) :
    Same l t ↔
      ((∀ a ∈ l, near a ≤ a.width) → score .ell corner l ≤ t) ∧
      (∀ a ∈ l, a.width < far a → t < score .ell near l + jump a) := by
  constructor
  · intro h
    refine ⟨fun ok => (h _ _ (corner_attained l ok)).mp rfl, ?_⟩
    intro a ha hx
    obtain ⟨b,hb,hj⟩ := escape_attained l a ha hx
    exact Nat.lt_of_not_le (fun hq => (Nat.ne_of_gt hb) ((h _ _ hj).mpr hq))
  · rintro ⟨inner,outer⟩ b q hj
    obtain ⟨_,on,off⟩ := joint_bounds l hj
    constructor
    · intro h
      exact Nat.le_trans (on h).2 (inner (on h).1)
    · intro h
      by_cases hb : b = 0
      · exact hb
      · obtain ⟨a,ha,hf,he⟩ := off (by omega)
        have := outer a ha hf
        omega

def square (w : Nat) : Row := [⟨0,w+1,0,w⟩, ⟨0,w+1,0,w⟩]

theorem shape_witness : Same (square 2) 8 ∧ ¬ Same (square 2) 7 ∧
    ¬ Same (square 2) 9 ∧ ¬ ∃ t, Same (square 3) t := by
  simp only [box_ellipsoid_iff, square, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, and_self, near, far, score, corner, cost,
    jump, escape, Int.natAbs_zero]
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨t,h,g⟩
  have lo : 18 ≤ t := h (by decide)
  have hi : t < 16 := g (by decide)
  omega

/- Exact single-round words for n / 4096 in [1/16, 1/8).
   Biased exponent 123. Adding the rounded significand to exponent
   field 122 absorbs a carry into the next binade automatically. -/
def rneDiv (m step : Nat) : Nat :=
  let q := m / step
  let twice := 2 * (m % step)
  if step < twice ∨ (step = twice ∧ q % 2 = 1) then q+1 else q

def word (p n : Nat) : Nat :=
  let u := 2^(p-1)
  122*u + rneDiv (n*u) 256

def bf (n : Nat) := word 8 n
def fp (n : Nat) := word 24 n

theorem bf_tie_formula (n : Nat) :
    bf n = 0x3D00 + n/2 + (if n % 4 = 3 then 1 else 0) := by
  change 122*128 + rneDiv (n*128) 256 = _
  unfold rneDiv
  dsimp only
  split <;> split <;> omega

theorem bf_adjacent_iff (n : Nat) :
    bf n = bf (n+1) ↔ n % 4 = 0 ∨ n % 4 = 3 := by
  rw [bf_tie_formula, bf_tie_formula]
  split <;> split <;> omega

theorem fp_formula (n : Nat) : fp n = 0x3D000000 + n * 32768 := by
  change 122*8388608 + rneDiv (n*8388608) 256 = _
  unfold rneDiv
  dsimp only
  split <;> omega

theorem fp_recovers_ticks (n : Nat) : (fp n - 0x3D000000) / 32768 = n := by
  rw [fp_formula]
  omega

/-- A nonzero-radius gate distinguishing n from n+1 at an inclusive boundary. -/
def edgeGate (n x : Nat) : Bool :=
  decide (score .ell mid [⟨(x : Int) - ((n : Int) - 1),0,1,1⟩] ≤ 2)

theorem exact_edge (n : Nat) :
    edgeGate n n = true ∧ edgeGate n (n+1) = false := by
  unfold edgeGate
  rw [show (n : Int) - ((n : Int) - 1) = 1 by omega,
      show ((n+1 : Nat) : Int) - ((n : Int) - 1) = 2 by omega]
  decide

theorem bf_classifier_iff (n : Nat) :
    (∃ f : Nat → Bool, f (bf n) = edgeGate n n ∧ f (bf (n+1)) = edgeGate n (n+1)) ↔
      n % 4 = 1 ∨ n % 4 = 2 := by
  rw [(exact_edge n).1, (exact_edge n).2]
  constructor
  · rintro ⟨f, ha, hb⟩
    have ne : bf n ≠ bf (n+1) := by
      intro e
      rw [e, hb] at ha
      contradiction
    have := bf_adjacent_iff n
    omega
  · intro h
    have ne : bf (n+1) ≠ bf n := fun e => by
      have := (bf_adjacent_iff n).mp e.symm
      omega
    exact ⟨fun x => decide (x = bf n), by simp, by simp [ne]⟩

def fpRoute (n x : Nat) := edgeGate n ((x - 0x3D000000) / 32768)

theorem fp_separates (n : Nat) :
    fpRoute n (fp n) = true ∧ fpRoute n (fp (n+1)) = false := by
  unfold fpRoute
  rw [fp_recovers_ticks, fp_recovers_ticks]
  exact exact_edge n

theorem word_witness :
    bf 256 = 0x3D80 ∧ bf 257 = 0x3D80 ∧ bf 258 = 0x3D81 ∧ bf 259 = 0x3D82 ∧
    bf 511 = 0x3E00 ∧ fp 256 = 0x3D800000 ∧ fp 257 = 0x3D808000 ∧
    edgeGate 256 256 = true ∧ edgeGate 256 257 = false ∧
    fpRoute 256 (fp 256) = true ∧ fpRoute 256 (fp 257) = false ∧
    ¬ ∃ f : Nat → Bool, f (bf 256) = edgeGate 256 256 ∧
      f (bf (256+1)) = edgeGate 256 (256+1) := by
  rw [bf_classifier_iff]
  decide

/- Clock-free synchronous residual semantics. Pending IDs are the
   complement of the fired set. A deterministic writer receives the whole
   firing list. Integer addition is one instance of this abstraction. -/
abbrev State (α : Type) := α × List Nat
abbrev Write (α : Type) := α → List Nat → α

structure Test where
  k : Shape
  l : Row
  t : Nat

abbrev Bank (α : Type) := α → Nat → Test
variable {α : Type}

def vote (r : Test) : Bool := decide (score r.k mid r.l ≤ r.t)
def Robust (r : Test) := score r.k far r.l ≤ r.t ∨ r.t < score r.k near r.l

def step (w : Write α) (s : State α) (p : Nat → Bool) : State α :=
  let hits := s.2.filter p
  if hits = [] then s else (w s.1 hits, s.2.filter fun i => !(p i))

def advance (b : Bank α) (w : Write α) (s : State α) : State α :=
  step w s (fun i => vote (b s.1 i))

def run (b : Bank α) (w : Write α) (s : State α) : Nat → State α
  | 0 => s
  | t+1 => advance b w (run b w s t)

/-- Even the missed gates must have stable decisions. Measurements may
    vary in time and may be chosen adaptively. Only active reads count. -/
def observed (b : Bank α) (w : Write α) (s : State α)
    (z : Nat → Nat → Nat) : Nat → State α
  | 0 => s
  | t+1 =>
    let y := observed b w s z t
    step w y (fun i => decide (z t i ≤ (b y.1 i).t))

def Certified (b : Bank α) (w : Write α) (s : State α) :=
  ∀ t, ∀ i ∈ (run b w s t).2, Robust (b (run b w s t).1 i)

def Admissible (b : Bank α) (w : Write α) (s : State α) (z : Nat → Nat → Nat) :=
  ∀ t, ∀ i ∈ (run b w s t).2,
    let r := b (run b w s t).1 i
    Possible r.k r.l (z t i)

theorem step_local (w : Write α) (s : State α) {p q : Nat → Bool}
    (h : ∀ i ∈ s.2, p i = q i) : step w s p = step w s q := by
  have hf : s.2.filter p = s.2.filter q := List.filter_congr h
  have hn : (s.2.filter fun i => !(p i)) = s.2.filter fun i => !(q i) :=
    List.filter_congr (fun i hi => congrArg Bool.not (h i hi))
  simp only [step, hf, hn]

theorem trace_refinement {b : Bank α} {w : Write α} {s : State α}
    {z : Nat → Nat → Nat} (hc : Certified b w s) (hz : Admissible b w s z) (n : Nat) :
    observed b w s z n = run b w s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [observed, ih, run, advance]
    apply step_local
    intro i hi
    let r := b (run b w s n).1 i
    have he := (observation_equivalence r.k r.l r.t).mpr (hc n i hi) _ (hz n i hi)
    change decide (z n i ≤ r.t) = decide (score r.k mid r.l ≤ r.t)
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using he)

/-- Latches expose the decision even for cancelling or zero writes. -/
theorem pending_iff (w : Write α) (s : State α) (p : Nat → Bool) {i : Nat}
    (hi : i ∈ s.2) : i ∉ (step w s p).2 ↔ p i = true := by
  by_cases h : s.2.filter p = []
  · have hn := List.filter_eq_nil_iff.mp h i hi
    simp [step, h, hi, hn]
  · simp [step, h, hi]

/-- Sharp converse for independent per-read errors on the nominal path.
    One adversarial sample suffices to distinguish two state histories. -/
theorem certificate_iff (b : Bank α) (w : Write α) (s : State α) :
    Certified b w s ↔ ∀ z, Admissible b w s z →
      ∀ n, observed b w s z n = run b w s n := by
  refine ⟨fun hc _ hz n => trace_refinement hc hz n, ?_⟩
  intro h t i hi
  let row := fun u j => b (run b w s u).1 j
  let r := row t i
  apply (observation_equivalence r.k r.l r.t).mp
  intro v hv
  let z := fun u j => if u = t ∧ j = i then v else score (row u j).k mid (row u j).l
  have hz : Admissible b w s z := by
    intro u j _
    change Possible (row u j).k (row u j).l (z u j)
    unfold z
    split
    next he => obtain ⟨rfl, rfl⟩ := he; exact hv
    next => exact (endpoints _ _).2.1
  have eq := h z hz (t+1)
  rw [observed, h z hz t, run, advance] at eq
  have on := congrArg (fun y : State α => i ∉ y.2) eq
  rw [pending_iff _ _ _ hi, pending_iff _ _ _ hi] at on
  simpa [vote, z, r, row] using Iff.of_eq on

theorem step_progress (w : Write α) (s : State α) (p : Nat → Bool) :
    step w s p = s ∨ (step w s p).2.length < s.2.length := by
  by_cases h : s.2.filter p = []
  · left; simp [step, h]
  · right
    simp only [step, h, ite_false]
    apply List.length_filter_lt_length_iff_exists.mpr
    cases he : s.2.filter p with
    | nil => contradiction
    | cons i is =>
      have hi : i ∈ s.2.filter p := by simp [he]
      obtain ⟨hm, hp⟩ := List.mem_filter.mp hi
      exact ⟨i, hm, by simp [hp]⟩

theorem run_shift (b : Bank α) (w : Write α) (s : State α) (t : Nat) :
    run b w s (t+1) = run b w (advance b w s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih, ← run]

/-- The bound uses only remaining latches, also at an arbitrary checkpoint. -/
theorem remaining_bound (b : Bank α) (w : Write α) (s : State α) (n k : Nat)
    (hn : s.2.length ≤ n) : run b w s (n+k) = run b w s n := by
  induction n generalizing s with
  | zero =>
    have he : s.2 = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [Nat.zero_add]
    induction k with
    | zero => rfl
    | succ k ih =>
      change advance b w (run b w s k) = s
      rw [ih]
      simp [run, advance, step, he]
  | succ n ih =>
    rw [Nat.succ_add, run_shift, run_shift b w s n]
    rcases step_progress w s (fun i => vote (b s.1 i)) with fixed | less
    · change advance b w s = s at fixed
      rw [fixed]
      have same (t : Nat) : run b w s t = s := by
        induction t with
        | zero => rfl
        | succ t e => rw [run, e, fixed]
      rw [same, same]
    · exact ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le less hn))

theorem noisy_settles {b : Bank α} {w : Write α} {s : State α}
    {z : Nat → Nat → Nat} (hc : Certified b w s) (hz : Admissible b w s z)
    (n k : Nat) (hn : s.2.length ≤ n) :
    observed b w s z (n+k) = observed b w s z n := by
  rw [trace_refinement hc hz, trace_refinement hc hz, remaining_bound b w s n k hn]

/- One actual register. Positive radius, error one, centres spaced three,
   deposit three. Both gate shapes realize the lower bound at every size. -/
def link (k : Shape) : Bank Nat := fun x i =>
  ⟨k, [⟨(x : Int) - 3 * (i : Int),1,1,1⟩], match k with | .box => 0 | .ell => 2⟩

def deposit : Write Nat := fun x ids => x + 3 * ids.length
def start (m : Nat) : State Nat := (0, List.range' 0 m)

theorem link_lattice (k : Shape) (t i : Nat) :
    Robust (link k (3*t) i) ∧ vote (link k (3*t) i) = decide (i = t) := by
  let a : Axis := ⟨((3*t : Nat) : Int) - 3 * (i : Int),1,1,1⟩
  by_cases e : i = t
  · subst i
    cases k <;> simp [Robust, link, vote, score, mid, far, near, cost]
  · have h : 2 ≤ near a := by simp only [near, a]; omega
    have hm : 2 ≤ mid a := by simp only [mid, a]; omega
    have off (f : Axis → Nat) (hh : 2 ≤ f a) :
        (link k (3*t) i).t < score k f [a] := by
      have hl := cost_mono k a hh
      simp only [score, Nat.add_zero]
      apply Nat.lt_of_lt_of_le _ hl
      cases k <;> simp [link, cost, a]
    refine ⟨Or.inr (off near h), ?_⟩
    change decide (score k mid [a] ≤ (link k (3*t) i).t) = decide (i = t)
    simp [e, Nat.not_le_of_lt (off mid hm)]

theorem link_advance (k : Shape) (t n : Nat) :
    advance (link k) deposit (3*t, List.range' t (n+1)) =
      (3*(t+1), List.range' (t+1) n) := by
  let tail := List.range' (t+1) n
  let p := fun i => vote (link k (3*t) i)
  have hit : p t = true := by simp [p, (link_lattice k t t).2]
  have miss (i : Nat) (hi : i ∈ tail) : p i = false := by
    have lt := (List.mem_range'_1.mp hi).1
    simp [p, (link_lattice k t i).2, show i ≠ t by omega]
  have no : tail.filter p = [] := List.filter_eq_nil_iff.mpr
    (fun i hi => by simp [miss i hi])
  have all : (tail.filter fun i => !(p i)) = tail := List.filter_eq_self.mpr
    (fun i hi => by simp [miss i hi])
  change step deposit (3*t, t :: tail) p = (3*(t+1), tail)
  simp [step, List.filter, hit, no, all, deposit, Nat.mul_succ]

theorem chain_front (k : Shape) (m t : Nat) (h : t ≤ m) :
    run (link k) deposit (start m) t = (3*t, List.range' t (m-t)) := by
  induction t with
  | zero => simp [run, start]
  | succ t ih =>
    rw [run, ih (by omega), show m-t = (m-(t+1))+1 by omega, link_advance]

theorem chain_certified (k : Shape) (m : Nat) : Certified (link k) deposit (start m) := by
  intro t i hi
  by_cases h : t ≤ m
  · rw [chain_front k m t h]
    exact (link_lattice k t i).1
  · have len : (start m).2.length ≤ m := by simp [start]
    rw [show t = m+(t-m) by omega, remaining_bound _ _ _ _ _ len,
        chain_front k m m (Nat.le_refl _)] at hi
    simp at hi

def Universal (m H : Nat) : Prop :=
  ∀ (β : Type) (b : Bank β) (w : Write β) (s : State β), s.2.Nodup →
    s.2.length = m → Certified b w s → ∀ k, run b w s (H+k) = run b w s H

theorem tight_settling_iff (m H : Nat) : Universal m H ↔ m ≤ H := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro lt
    have e := h Nat (link .ell) deposit (start m) (List.nodup_range' 1 (by decide))
      (by simp [start]) (chain_certified .ell m) 1
    rw [chain_front _ _ _ lt, chain_front _ _ H (by omega)] at e
    have := congrArg Prod.fst e
    simp only at this
    omega
  · intro h β b w s _ len _ k
    exact remaining_bound b w s H k (by omega)

theorem chain_witness :
    run (link .ell) deposit (start 5) 4 = (12,[4]) ∧
    run (link .ell) deposit (start 5) 5 = (15,[]) ∧
    run (link .box) deposit (start 5) 5 = (15,[]) ∧
    run (link .box) deposit (start 5) 6 = (15,[]) := by decide

/-- Without certification a single pending skill can wake up after an
    empty round. This is an observed run, not a static gate iteration. -/
def flicker : Bank Nat := fun _ _ => ⟨.ell, good, 58⟩
def varying : Nat → Nat → Nat := fun t _ => if t = 0 then 59 else 8

theorem unstable_countermodel :
    (∀ t, Possible .ell good (varying t 0)) ∧ ¬ Robust (flicker 0 0) ∧
    observed flicker deposit (start 1) varying 1 = (0,[0]) ∧
    observed flicker deposit (start 1) varying 2 = (3,[]) ∧
    run flicker deposit (start 1) 1 = (3,[]) := by
  refine ⟨?_, by unfold Robust; decide, by decide⟩
  intro t
  unfold varying
  split
  · exact (endpoints .ell good).2.2
  · exact (endpoints .ell good).1

#print axioms axis_exact
#print axioms cost_mono
#print axioms bounds
#print axioms realize
#print axioms endpoints
#print axioms robust_on_iff
#print axioms robust_off_iff
#print axioms both_answers_iff
#print axioms observation_equivalence
#print axioms box_gate_iff_robust_threshold
#print axioms feasible_interval
#print axioms ellipsoid_fit_iff
#print axioms compact_scale_iff
#print axioms kernel_score_cap
#print axioms calibration_witness
#print axioms box_witness
#print axioms cap_witness
#print axioms joint_realize
#print axioms corner_attained
#print axioms joint_bounds
#print axioms escape_attained
#print axioms box_ellipsoid_iff
#print axioms shape_witness
#print axioms bf_tie_formula
#print axioms bf_adjacent_iff
#print axioms fp_formula
#print axioms fp_recovers_ticks
#print axioms exact_edge
#print axioms bf_classifier_iff
#print axioms fp_separates
#print axioms word_witness
#print axioms step_local
#print axioms trace_refinement
#print axioms pending_iff
#print axioms certificate_iff
#print axioms step_progress
#print axioms run_shift
#print axioms remaining_bound
#print axioms noisy_settles
#print axioms link_lattice
#print axioms link_advance
#print axioms chain_front
#print axioms chain_certified
#print axioms tight_settling_iff
#print axioms chain_witness
#print axioms unstable_countermodel

end Jubilee.V6.M14
