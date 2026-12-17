import Init

/- Integer coordinates: one tick = least positive subnormal / d.
   The magnitude index concatenates exponent and fraction. For the proof only,
   extend the same ordered grid past exp=254. Index 255*B is the virtual 2^128.
   No special encoding is ever returned by finish. -/
namespace Jubilee.M42

structure Grid where
  f : Nat
  d : Nat
  hf : 0 < f
  hd : 0 < d

def binary32 (extra : Nat) : Grid := ⟨23, extra+1, by decide, Nat.succ_pos _⟩
def bf16 (extra : Nat) : Grid := ⟨7, extra+1, by decide, Nat.succ_pos _⟩

namespace Grid
variable (g : Grid)

def B := 2^g.f
def band (i : Nat) := i/g.B - 1
def stride (s : Nat) := 2^s * g.d
def tick (i : Nat) := (i - g.band i * g.B) * g.stride (g.band i)
def ulp (i : Nat) := g.stride (g.band i)

theorem base_pos : 0 < g.B := Nat.pow_pos (by decide)
theorem base_even : g.B % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.pow_one 2 ▸ Nat.pow_dvd_pow 2 g.hf : 2 ∣ g.B)

theorem stride_pos (s : Nat) : 0 < g.stride s :=
  Nat.mul_pos (Nat.pow_pos (by decide)) g.hd

theorem index_band (s q : Nat) (lo : s = 0 ∨ g.B ≤ q) (hi : q < 2*g.B) :
    g.band (s*g.B+q) = s := by
  have up : (s*g.B+q)/g.B < s+2 := by
    rw [Nat.div_lt_iff_lt_mul g.base_pos, Nat.add_mul]
    omega
  unfold band
  rcases lo with h | h
  · omega
  · have low : s+1 ≤ (s*g.B+q)/g.B := by
      rw [Nat.le_div_iff_mul_le g.base_pos, Nat.succ_mul]
      omega
    omega

theorem index_tick (s q : Nat) (lo : s = 0 ∨ g.B ≤ q) (hi : q < 2*g.B) :
    g.tick (s*g.B+q) = q*g.stride s := by
  unfold tick
  rw [g.index_band s q lo hi, Nat.add_sub_cancel_left]

theorem decode_fields (e m : Nat) (hm : m < g.B) :
    g.tick (e*g.B+m) =
      if e = 0 then m*g.d else (g.B+m)*g.stride (e-1) := by
  cases e with
  | zero =>
    rw [g.index_tick 0 m (.inl rfl) (by omega)]
    simp [stride]
  | succ e =>
    rw [Nat.succ_mul, Nat.add_assoc, g.index_tick e (g.B+m) (.inr (by omega)) (by omega)]
    simp

theorem carry_tick (s : Nat) :
    g.tick (s*g.B+2*g.B) = 2*g.B*g.stride s ∧
    g.band (s*g.B+2*g.B) = s+1 := by
  have h := g.base_pos
  rw [show s*g.B+2*g.B = (s+1)*g.B+g.B by rw [Nat.succ_mul s]; omega]
  rw [g.index_tick (s+1) g.B (.inr (by omega)) (by omega),
      g.index_band (s+1) g.B (.inr (by omega)) (by omega)]
  unfold stride
  rw [Nat.pow_succ]
  constructor
  · ac_rfl
  · rfl

theorem next_tick (s q : Nat) (lo : s = 0 ∨ g.B ≤ q) (hi : q < 2*g.B) :
    g.tick (s*g.B+q+1) = (q+1)*g.stride s := by
  rw [Nat.add_assoc]
  by_cases c : q+1 = 2*g.B
  · rw [c]
    exact (g.carry_tick s).1
  exact g.index_tick s (q+1) (by omega) (by omega)

theorem adjacent (i : Nat) : g.tick (i+1) = g.tick i + g.ulp i := by
  let s := g.band i
  let q := i - s*g.B
  have h : s*g.B ≤ i := Nat.le_trans
    (Nat.mul_le_mul_right g.B (show s ≤ i/g.B from Nat.sub_le _ _))
    ((Nat.le_div_iff_mul_le g.base_pos).mp (Nat.le_refl _))
  have eqn : i = s*g.B+q := by unfold q; omega
  have hi : q < 2*g.B := by
    have hu : i/g.B < s+2 := by unfold s band; omega
    rw [Nat.div_lt_iff_lt_mul g.base_pos, Nat.add_mul] at hu
    omega
  have lo : s = 0 ∨ g.B ≤ q := by
    by_cases z : s = 0
    · exact .inl z
    have hl : s+1 ≤ i/g.B := by unfold s band at *; omega
    rw [Nat.le_div_iff_mul_le g.base_pos, Nat.succ_mul] at hl
    omega
  rw [eqn, g.next_tick s q lo hi, g.index_tick s q lo hi, Nat.succ_mul]
  unfold ulp
  rw [g.index_band s q lo hi]

theorem ordered {i j : Nat} (h : i < j) : g.tick i < g.tick j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [g.adjacent]
    have pos : 0 < g.ulp j := g.stride_pos _
    by_cases eq : i = j
    · rw [eq]; omega
    have := ih (by omega)
    omega

-- The binade is computed on the magnitude BEFORE rounding.
def shift (a : Nat) := (a/g.d).log2 - g.f
def step (a : Nat) := g.stride (g.shift a)
def lower (a : Nat) := g.shift a * g.B + a/g.step a

theorem quotient_window (a : Nat) :
    (g.shift a = 0 ∨ g.B ≤ a/g.step a) ∧ a/g.step a < 2*g.B := by
  have hp : 0 < g.step a := g.stride_pos _
  constructor
  · by_cases z : g.shift a = 0
    · exact .inl z
    right
    have nz : a/g.d ≠ 0 := by
      intro e
      apply z
      simp [shift, e]
    rw [Nat.le_div_iff_mul_le hp, step, stride, B, ← Nat.mul_assoc, ← Nat.pow_add,
        ← Nat.le_div_iff_mul_le g.hd, ← Nat.le_log2 nz]
    unfold shift at *
    omega
  · rw [Nat.div_lt_iff_lt_mul hp, step, stride, B, ← Nat.mul_assoc, Nat.mul_comm 2,
        ← Nat.pow_succ, ← Nat.pow_add, ← Nat.div_lt_iff_lt_mul g.hd]
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by unfold shift; omega))

theorem located (a : Nat) :
    g.tick (g.lower a) + a%g.step a = a ∧
    g.tick (g.lower a+1) = g.tick (g.lower a) + g.step a ∧
    g.ulp (g.lower a) = g.step a := by
  obtain ⟨lo,hi⟩ := g.quotient_window a
  unfold lower ulp
  rw [g.index_tick _ _ lo hi, g.next_tick _ _ lo hi, g.index_band _ _ lo hi, Nat.succ_mul]
  change a/g.step a * g.step a + a%g.step a = a ∧ _ ∧ _
  rw [Nat.mul_comm (a/g.step a), Nat.div_add_mod]
  exact ⟨rfl, rfl, rfl⟩

theorem low_parity (a : Nat) : g.lower a % 2 = (a/g.step a) % 2 := by
  unfold lower
  rw [Nat.add_mod, Nat.mul_mod, g.base_even]
  simp

-- Integer division and remainder only. Carry is automatic in the packed index.
def pick (a : Nat) : Nat :=
  if g.step a < 2*(a%g.step a) ∨
      (g.step a = 2*(a%g.step a) ∧ (a/g.step a)%2 = 1)
  then g.lower a+1 else g.lower a

theorem floor_bounds (a : Nat) :
    g.tick (g.lower a) ≤ a ∧ a < g.tick (g.lower a+1) := by
  obtain ⟨h,k,_⟩ := g.located a
  have := Nat.mod_lt a (show 0 < g.step a from g.stride_pos _)
  omega

theorem midpoint_cut (a i : Nat) :
    i < g.pick a ↔
    g.tick i + g.tick (i+1) < 2*a ∨
    (g.tick i + g.tick (i+1) = 2*a ∧ i%2 = 1) := by
  have hl := g.floor_bounds a
  have hs := g.ordered (show i < i+1 by omega)
  by_cases he : i = g.lower a
  · subst i
    obtain ⟨h,k,_⟩ := g.located a
    rw [g.low_parity]
    unfold pick
    split <;> omega
  rcases Nat.lt_or_gt_of_ne he with lt | gt
  · have bound : g.tick (i+1) ≤ g.tick (g.lower a) := by
      by_cases e : i+1 = g.lower a
      · rw [e]; exact Nat.le_refl _
      exact Nat.le_of_lt (g.ordered (by omega))
    unfold pick
    split <;> omega
  · have bound : g.tick (g.lower a+1) ≤ g.tick i := by
      by_cases e : g.lower a+1 = i
      · rw [e]; exact Nat.le_refl _
      exact Nat.le_of_lt (g.ordered (by omega))
    unfold pick
    split <;> omega

/-- Global nearest-even Voronoi inequalities against EVERY other index. -/
theorem nearest_even (a j : Nat) :
    (j < g.pick a → g.tick j + g.tick (g.pick a) < 2*a ∨
      (g.tick j + g.tick (g.pick a) = 2*a ∧ g.pick a%2 = 0)) ∧
    (g.pick a < j → 2*a < g.tick (g.pick a) + g.tick j ∨
      (2*a = g.tick (g.pick a) + g.tick j ∧ g.pick a%2 = 0)) := by
  constructor
  · intro h
    have prev := (g.midpoint_cut a (g.pick a-1)).mp (by omega)
    rw [show g.pick a-1+1 = g.pick a by omega] at prev
    by_cases e : j = g.pick a-1
    · rw [e]; omega
    have lt := g.ordered (show j < g.pick a-1 by omega)
    omega
  · intro h
    have next := mt (g.midpoint_cut a (g.pick a)).mpr (Nat.lt_irrefl _)
    by_cases e : j = g.pick a+1
    · rw [e]; omega
    have lt := g.ordered (show g.pick a+1 < j by omega)
    omega

theorem grid_exact (i : Nat) : g.pick (g.tick i) = i := by
  have hn := g.nearest_even (g.tick i) i
  by_cases eq : g.pick (g.tick i) = i
  · exact eq
  rcases Nat.lt_or_gt_of_ne eq with h | h
  · have := g.ordered h
    omega
  · have := g.ordered h
    omega

theorem overflow_cut (a : Nat) :
    255*g.B ≤ g.pick a ↔ (4*g.B-1)*g.stride 253 ≤ 2*a := by
  have pos := g.base_pos
  have odd := g.base_even
  let k := 253*g.B+(2*g.B-1)
  have hk : k+1 = 255*g.B := by unfold k; omega
  have hodd : k%2 = 1 := by unfold k; omega
  have hc := g.midpoint_cut a k
  have eqn : g.tick k + g.tick (k+1) = (4*g.B-1)*g.stride 253 := by
    have lo : 253 = 0 ∨ g.B ≤ 2*g.B-1 := .inr (by omega)
    have hi : 2*g.B-1 < 2*g.B := by omega
    unfold k
    rw [g.index_tick _ _ lo hi, g.next_tick _ _ lo hi, ← Nat.add_mul]
    congr 1
    omega
  rw [eqn] at hc
  omega

theorem output_radius (a : Nat) :
    2*g.tick (g.pick a) ≤ 2*a + g.ulp (g.pick a) ∧
    2*a ≤ 2*g.tick (g.pick a) + g.ulp (g.pick a) := by
  obtain ⟨eqn,next,unit⟩ := g.located a
  have hmod := Nat.mod_lt a (show 0 < g.step a from g.stride_pos _)
  have hu : g.ulp (g.lower a) ≤ g.ulp (g.lower a+1) := by
    unfold ulp stride
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.le_succ _)) _
  unfold pick
  split <;> omega

structure Word where
  negative : Bool
  mag : Nat
  deriving DecidableEq, Repr

def value (w : Word) : Int :=
  if w.negative then -(g.tick w.mag : Int) else (g.tick w.mag : Int)

def finish (x : Int) : Option Word :=
  if g.pick x.natAbs < 255*g.B then
    some ⟨decide (x < 0), g.pick x.natAbs⟩
  else none

theorem finite_fields (e m : Nat) (he : e < 255) (hm : m < g.B) :
    let i := e*g.B+m
    i/g.B = e ∧ i%g.B = m ∧
    g.finish (g.tick i) = some ⟨false,i⟩ := by
  have bot : e ≤ (e*g.B+m)/g.B :=
    (Nat.le_div_iff_mul_le g.base_pos).mpr (by omega)
  have top : (e*g.B+m)/g.B < e+1 := by
    rw [Nat.div_lt_iff_lt_mul g.base_pos, Nat.succ_mul]
    omega
  have div : (e*g.B+m)/g.B = e := by omega
  have fit := (Nat.div_lt_iff_lt_mul g.base_pos).mp (show (e*g.B+m)/g.B < 255 by omega)
  refine ⟨div, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  · simp [finish, g.grid_exact, fit]

theorem rejected_iff (x : Int) :
    g.finish x = none ↔ (4*g.B-1)*g.stride 253 ≤ 2*x.natAbs := by
  rw [← g.overflow_cut]
  simp [finish]

theorem signed_enclosure (x : Int) (w : Word) (ok : g.finish x = some w) :
    w.mag < 255*g.B ∧ w.mag = g.pick x.natAbs ∧
    w.negative = decide (x < 0) ∧
    2*g.value w - (g.ulp w.mag : Int) ≤ 2*x ∧
    2*x ≤ 2*g.value w + (g.ulp w.mag : Int) := by
  unfold finish at ok
  split at ok
  · rename_i h
    cases ok
    refine ⟨h,rfl,rfl,?_⟩
    have hr := g.output_radius x.natAbs
    simp only [value, decide_eq_true_eq]
    split <;> omega
  · contradiction

-- One full OUTPUT ulp in each direction. The internal bound is twice as tight.
def left (w : Word) := g.value w - (g.ulp w.mag : Int)
def right (w : Word) := g.value w + (g.ulp w.mag : Int)

theorem wide_contains (x : Int) (w : Word) (ok : g.finish x = some w) :
    g.left w < x ∧ x < g.right w := by
  have h := g.signed_enclosure x w ok
  have p : 0 < g.ulp w.mag := g.stride_pos _
  unfold left right
  omega

theorem threshold_sound (x c : Int) (w : Word) (ok : g.finish x = some w) :
    (c ≤ g.left w → c < x) ∧ (g.right w ≤ c → x < c) := by
  have := g.wide_contains x w ok
  omega

-- An exact fallback resolves undecided comparisons of finite inputs.
def against (x c : Int) : Option Bool := do
  let w ← g.finish x
  if g.right w ≤ c then return true
  if c ≤ g.left w then return false
  return decide (x < c)

theorem exact_fallback (x c : Int) :
    g.against x c = (g.finish x).map (fun _ => decide (x < c)) := by
  cases h : g.finish x with
  | none => simp [against, h]
  | some w =>
    have b := g.wide_contains x w h
    by_cases r : g.right w ≤ c
    · simp [against, h, r, show x < c by omega]
    by_cases l : c ≤ g.left w
    · simp [against, h, r, show ¬ x < c by omega]
    simp [against, h, r, l]

def accepts (x y : Int) : Bool :=
  match g.finish x, g.finish y with
  | some u, some v => decide (g.right u ≤ g.left v)
  | _, _ => false

theorem no_false_accept (x y : Int) (pass : g.accepts x y = true) : x < y := by
  unfold accepts at pass
  split at pass
  · rename_i u v hx hy
    have hu := g.wide_contains x u hx
    have hv := g.wide_contains y v hy
    have h : g.right u ≤ g.left v := of_decide_eq_true pass
    omega
  · contradiction

-- Per-operation narrowing for additive traces. Radius is in half-ticks.
def trace (x : Int) : List Int → Option (Int × Nat)
  | [] => some (x, 0)
  | z::zs => do
    let w ← g.finish (x+z)
    let (y,b) ← trace (g.value w) zs
    return (y, g.ulp w.mag + b)

theorem trace_enclosure (zs : List Int) (x y : Int) (b : Nat)
    (ok : g.trace x zs = some (y,b)) :
    2*y - (b : Int) ≤ 2*(x+zs.sum) ∧ 2*(x+zs.sum) ≤ 2*y + (b : Int) := by
  induction zs generalizing x b with
  | nil =>
    simp [trace] at ok
    simp [ok.1, ← ok.2]
  | cons z zs ih =>
    cases hw : g.finish (x+z) with
    | none => simp [trace, hw] at ok
    | some w =>
      have hw' := g.signed_enclosure _ _ hw
      cases ht : g.trace (g.value w) zs with
      | none => simp [trace, hw, ht] at ok
      | some r =>
        obtain ⟨v,k⟩ := r
        simp [trace, hw, ht] at ok
        have tail := ih (g.value w) k (by rw [← ok.1]; exact ht)
        rw [List.sum_cons]
        omega

theorem trace_sound (zs : List Int) (x y c : Int) (b : Nat)
    (ok : g.trace x zs = some (y,b)) (pass : 2*y + (b : Int) < 2*c) :
    x + zs.sum < c := by
  have := g.trace_enclosure zs x y b ok
  omega

-- Positive midpoint carried from the smaller stride, negative mirror,
-- underflow to negative zero, and a strict accepted comparison.
theorem crossing_witness :
    let g := bf16 1
    g.finish 511 = some ⟨false,256⟩ ∧ g.finish 499 = some ⟨false,250⟩ ∧
    g.ulp 255 = 2 ∧ g.ulp 256 = 4 ∧
    g.accepts 499 511 = true ∧ g.accepts (-511) (-499) = true ∧
    g.finish (-1) = some ⟨true,0⟩ ∧ g.finish 255 = some ⟨false,128⟩ ∧
    g.accepts 511 512 = false ∧ g.value ⟨false,256⟩ > 511 := by
  decide

set_option exponentiation.threshold 300 in
theorem binary32_witness :
    let g := binary32 1
    g.finish 16777215 = some ⟨false,8388608⟩ ∧
    g.finish 33554431 = some ⟨false,16777216⟩ ∧
    g.accepts 33554431 33554446 = true ∧
    g.finish ((2:Int)^278) = none ∧ g.accepts 0 ((2:Int)^278) = false := by
  decide

theorem joint_witness :
    let g := bf16 1
    g.trace 512 [2,2,-8] = some (504,10) ∧
    2*(504:Int)+10 < 2*512 ∧
    g.against 511 512 = some true ∧ g.against 512 512 = some false ∧
    g.against 499 511 = some true ∧ g.against 511 499 = some false ∧
    g.finish (-511) = some ⟨true,256⟩ ∧ g.finish (-499) = some ⟨true,250⟩ := by
  decide

theorem accumulating_ties (n : Nat) :
    (bf16 1).trace 512 (List.replicate n 2) = some (512,4*n) ∧
    2*((512 : Int) + (List.replicate n (2 : Int)).sum) = 2*512 + ↑(4*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have tie : (bf16 1).finish 514 = some ⟨false,256⟩ := by decide
    have val : (bf16 1).value ⟨false,256⟩ = 512 := by decide
    have u : (bf16 1).ulp 256 = 4 := by decide
    rw [List.replicate_succ, List.sum_cons]
    constructor
    · simp [trace, tie, val, ih.1, u, Nat.mul_succ, Nat.add_comm]
    · omega
end Grid

-- Exact accumulator alternative. Failure returns the prior state and stops.
def commit (l h x z : Int) : Int × Bool :=
  if l ≤ x+z ∧ x+z ≤ h then (x+z,true) else (x,false)

theorem checked_step (l h x z : Int) (hx : l ≤ x ∧ x ≤ h) :
    (commit l h x z = (x+z,true) ↔ l ≤ x+z ∧ x+z ≤ h) ∧
    (commit l h x z = (x,false) ↔ x+z < l ∨ h < x+z) ∧
    l ≤ (commit l h x z).1 ∧ (commit l h x z).1 ≤ h := by
  unfold commit
  split <;> simp_all <;> omega

def checked (l h x : Int) : List Int → Option Int
  | [] => some x
  | z::zs => if (commit l h x z).2 then checked l h (x+z) zs else none

def inRange (l h x : Int) : List Int → Prop
  | [] => True
  | z::zs => (l ≤ x+z ∧ x+z ≤ h) ∧ inRange l h (x+z) zs

theorem exact_prefixes (l h x y : Int) (zs : List Int) :
    checked l h x zs = some y ↔ inRange l h x zs ∧ y = x + zs.sum := by
  induction zs generalizing x with
  | nil => simp [checked, inRange, eq_comm]
  | cons z zs ih =>
    by_cases ok : l ≤ x+z ∧ x+z ≤ h
    · simp [checked, commit, ok, inRange, ih, Int.add_assoc]
    · simp [checked, commit, ok, inRange]

theorem cancellation_witness :
    checked (-512) 511 0 [256,1,-256] = some 1 ∧
    commit (-512) 511 511 1 = (511,false) ∧
    checked (-512) 511 0 [511,1,-511] = none ∧
    commit (-512) 511 (-512) (-1) = (-512,false) := by
  decide

end Jubilee.M42
