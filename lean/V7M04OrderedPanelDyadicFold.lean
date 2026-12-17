import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# V7-M04 • Alternating panels and fixed-point residual folds

Depth counts scalar blocks with paired hinges and an affine skip. An affine
readout is free. Zero predicts positive. We use the W1 scout sign potential,
pulling it back through *each* block, and attain the product bound by folding
the input into a shorter panel. The same arithmetic runs over ℝ and ℤ.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace V7M04

/-! ## A downstream flip budget pulls back through an arbitrary paired block -/
noncomputable section
def bit (x : ℝ) : Bool := decide (0 ≤ x)
def flip (a b : Bool) : ℕ := if a = b then 0 else 1
def Budget (f : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ v : ℝ → ℕ, (∀ x, v x ≤ k) ∧
    ∀ x y, x ≤ y → v x + flip (bit (f x)) (bit (f y)) ≤ v y

private theorem triangle (a b c : Bool) : flip a c ≤ flip a b + flip b c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem linearBudget (a b : ℝ) : Budget (fun x => a*x+b) 1 := by
  rcases le_total 0 a with h | h
  · refine ⟨fun x => (bit (a*x+b)).toNat, fun x => by dsimp only; cases bit (a*x+b) <;> decide, ?_⟩
    intro x y hxy
    have m := mul_le_mul_of_nonneg_left hxy h
    by_cases u : 0 ≤ a*x+b
    · have w : 0 ≤ a*y+b := by linarith
      simp [flip, bit, u, w]
    · by_cases w : 0 ≤ a*y+b <;> simp [flip, bit, u, w]
  · refine ⟨fun x => (!(bit (a*x+b))).toNat, fun x => by dsimp only; cases bit (a*x+b) <;> decide, ?_⟩
    intro x y hxy
    have m := mul_le_mul_of_nonpos_left hxy h
    by_cases u : 0 ≤ a*y+b
    · have w : 0 ≤ a*x+b := by linarith
      simp [flip, bit, u, w]
    · by_cases w : 0 ≤ a*x+b <;> simp [flip, bit, u, w]

private theorem affine_pull {g : ℝ → ℝ} {k : ℕ} (hg : Budget g k) (a b : ℝ) :
    Budget (fun x => g (a*x+b)) k := by
  obtain ⟨v,hv,mv⟩ := hg
  rcases le_total 0 a with h|h
  · exact ⟨fun x => v (a*x+b), fun _ => hv _, fun _ _ xy =>
      mv _ _ (add_le_add_left (mul_le_mul_of_nonneg_left xy h) _)⟩
  refine ⟨fun x => k - v (a*x+b), fun _ => Nat.sub_le _ _, ?_⟩
  intro x y xy
  have le : a*y+b ≤ a*x+b := by linarith [mul_le_mul_of_nonpos_left xy h]
  have u := mv _ _ le
  have e : ∀ p q, flip p q = flip q p := by
    intro p q
    cases p <;> cases q <;> decide
  rw [e] at u
  have := hv (a*x+b)
  dsimp only
  omega

private theorem joinBudget {f g h : ℝ → ℝ} {k l : ℕ} (t : ℝ)
    (a : Budget f k) (b : Budget g l)
    (left : ∀ x, x ≤ t → h x = f x) (right : ∀ x, t ≤ x → h x = g x) :
    Budget h (k + l) := by
  obtain ⟨u,hu,mu⟩ := a
  obtain ⟨v,hv,mv⟩ := b
  refine ⟨fun x => if x ≤ t then u x else u t + v x - v t, ?_, ?_⟩
  · intro x
    have := hu x
    have := hu t
    have := hv x
    dsimp only
    split <;> omega
  intro x y xy
  dsimp only
  by_cases yt : y ≤ t
  · have xt := xy.trans yt
    rw [ite_eq_left xt, ite_eq_left yt, left x xt, left y yt]
    exact mu x y xy
  have ty := le_of_not_ge yt
  rw [ite_eq_right yt, right y ty]
  by_cases xt : x ≤ t
  · rw [ite_eq_left xt, left x xt]
    have ht : f t = g t := (left t le_rfl).symm.trans (right t le_rfl)
    have p := mu x t xt
    rw [ht] at p
    have q := mv t y ty
    have r := triangle (bit (f x)) (bit (g t)) (bit (g y))
    omega
  · have tx := le_of_not_ge xt
    rw [ite_eq_right xt, right x tx]
    have := mv t x tx
    have := mv x y xy
    omega

abbrev Knot := ℝ × ℝ
def ramps : List Knot → ℝ → ℝ
  | [], _ => 0
  | p :: ps, x => p.2 * max (x-p.1) 0 + ramps ps x
def shallow (a b : ℝ) (ps : List Knot) (x : ℝ) := a*x + b + ramps ps x

private theorem flat (ps : List Knot) (x : ℝ) (h : ∀ p ∈ ps, x ≤ p.1) :
    ramps ps x = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have e := max_eq_right (sub_nonpos.mpr (h p (by simp)))
    rw [ramps, e, ih (fun q hq => h q (by simp [hq])), mul_zero, add_zero]

private theorem sorted_pull {g : ℝ → ℝ} {k : ℕ} (hg : Budget g k)
    (ps : List Knot) (a b : ℝ) (hs : ps.Pairwise (fun p q => p.1 ≤ q.1)) :
    Budget (fun x => g (shallow a b ps x)) ((ps.length + 1) * k) := by
  induction ps generalizing a b with
  | nil => simpa [shallow, ramps] using affine_pull hg a b
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := List.pairwise_cons.mp hs
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ k]
    apply joinBudget p.1 (affine_pull hg a b) (ih (a+p.2) (b-p.2*p.1) ht)
    · intro x hx
      have hz : ramps (p::ps) x = 0 := by
        apply flat
        intro q hq
        rcases List.mem_cons.mp hq with rfl|h
        · exact hx
        · exact hx.trans (hp q h)
      simp [shallow, hz]
    · intro x hx
      unfold shallow
      rw [ramps, max_eq_left (sub_nonneg.mpr hx)]
      congr 1
      ring

theorem ramps_perm {ps qs : List Knot} (h : ps.Perm qs) (x : ℝ) :
    ramps ps x = ramps qs x := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp only [ramps, ih]
  | swap p q ps => simp only [ramps, add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem hinge_pull {g : ℝ → ℝ} {k : ℕ} (hg : Budget g k) (a b : ℝ) (ps : List Knot) :
    Budget (fun x => g (shallow a b ps x)) ((ps.length+1)*k) := by
  let cmp := fun p q : Knot => decide (p.1 ≤ q.1)
  have tr : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    simp only [cmp, decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have tot : ∀ a b, (cmp a b || cmp b a) = true := by
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have so := List.pairwise_mergeSort tr tot ps
  simp only [cmp, decide_eq_true_eq] at so
  have perm := List.mergeSort_perm ps cmp
  have e : shallow a b (ps.mergeSort cmp) = shallow a b ps := by
    funext x
    exact congrArg (fun s => a*x+b+s) (ramps_perm perm x)
  have h := sorted_pull hg (ps.mergeSort cmp) a b so
  rwa [e, perm.length_eq] at h

abbrev PairUnit := ℝ × ℝ × ℝ
def pairSum : List PairUnit → ℝ → ℝ
  | [], _ => 0
  | (t,l,r) :: tail, x =>
      l * max (t-x) 0 + r * max (x-t) 0 + pairSum tail x

theorem normalize_pairs (us : List PairUnit) (a b : ℝ) :
    ∃ (c d : ℝ) (ps : List Knot), ps.length = us.length ∧
      (fun x => a*x + b + pairSum us x) = shallow c d ps := by
  induction us generalizing a b with
  | nil => exact ⟨a,b,[],rfl,rfl⟩
  | cons u us ih =>
    obtain ⟨t,l,r⟩ := u
    obtain ⟨c,d,ps,len,eq⟩ := ih (a-l) (b+l*t)
    refine ⟨c,d,(t,l+r)::ps, by simp [len], ?_⟩
    funext x
    have e := congrFun eq x
    have h : max (t-x) 0 = max (x-t) 0 + (t-x) := by
      rcases le_total x t with ht | ht
      · rw [max_eq_left (sub_nonneg.mpr ht), max_eq_right (sub_nonpos.mpr ht), zero_add]
      · rw [max_eq_right (sub_nonpos.mpr ht), max_eq_left (sub_nonneg.mpr ht)]
        ring
    dsimp only [shallow] at e
    dsimp only [shallow, pairSum, ramps]
    rw [h]
    calc
      _ = ((a-l)*x+(b+l*t)+pairSum us x) + (l+r)*max (x-t) 0 := by ring
      _ = _ := by rw [e]; ring

/-- Widths are in evaluation order, each entry bounds its number of paired units. -/
inductive Fits : List ℕ → (ℝ → ℝ) → Prop
  | reader (a b : ℝ) : Fits [] (fun x => a*x+b)
  | block {ws : List ℕ} {g : ℝ → ℝ} {w : ℕ} (a b : ℝ) (us : List PairUnit)
      (hw : us.length ≤ w) (tail : Fits ws g) :
      Fits (w::ws) (fun x => g (a*x+b+pairSum us x))

def pieces : List ℕ → ℕ
  | [] => 1
  | w::ws => (w+1)*pieces ws

theorem network_budget {ws : List ℕ} {f : ℝ → ℝ} (hf : Fits ws f) :
    Budget f (pieces ws) := by
  induction hf with
  | reader a b => exact linearBudget a b
  | @block ws g w a b us hw _ ih =>
    obtain ⟨c,d,ps,len,e⟩ := normalize_pairs us a b
    have h := hinge_pull ih c d ps
    rw [← e, len] at h
    obtain ⟨v,bv,mv⟩ := h
    exact ⟨v,fun x => (bv x).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hw)),mv⟩

/- Each pair is labelled (-,+). The telescoping charge accounts for
   transitions between pairs as well as transitions inside them. -/
end
def reward (x y : Bool) := (!x).toNat + y.toNat
def hits (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => hits p n + reward (p (2*n)) (p (2*n+1))

private theorem charge (a b c : Bool) :
    2 * reward b c + a.toNat ≤ 2 + c.toNat + flip a b + flip b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem alternating_bound (p : ℕ → Bool) (v : ℕ → ℕ)
    (hv : ∀ i j, i ≤ j → v i + flip (p i) (p j) ≤ v j) (n : ℕ) :
    2 * hits p n ≤ 2*n + v (2*n-1) + (p (2*n-1)).toNat := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    have h := hv (2*n-1) (2*n) (by omega)
    have k := hv (2*n) (2*n+1) (by omega)
    have l := charge (p (2*n-1)) (p (2*n)) (p (2*n+1))
    rw [hits, show 2*(n+1)-1 = 2*n+1 by omega]
    omega

theorem perfect_limit (p : ℕ → Bool) (n : ℕ) : hits p n ≤ 2*n := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    have h : reward (p (2*n)) (p (2*n+1)) ≤ 2 := by
      cases p (2*n) <;> cases p (2*n+1) <;> decide
    rw [hits]
    omega

/-- The bound is uniform on nondecreasing charts, even with repeated coordinates. -/
def cap (n : ℕ) (ws : List ℕ) := min (2*n) (n + (pieces ws + 1)/2)

theorem ordered_panel_upper {ws : List ℕ} {f : ℝ → ℝ} (hf : Fits ws f)
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) :
    hits (fun i => bit (f (t i))) n ≤ cap n ws := by
  obtain ⟨v,b,m⟩ := network_budget hf
  let p := fun i => bit (f (t i))
  have h := alternating_bound p (fun i => v (t i)) (fun i j ij => m _ _ (ht ij)) n
  have u := b (t (2*n-1))
  have z : (p (2*n-1)).toNat ≤ 1 := by cases p (2*n-1) <;> decide
  change hits p n ≤ cap n ws
  exact le_min (perfect_limit p n) (by omega)

/-! ## A residual fold over any linearly ordered commutative ring

The recursive subtraction shifts the remaining knots by one pitch and
reverses their coefficients. No hinge reads a running sum.
-/
section Arithmetic
variable {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

def fold (s : R) : ℕ → R → R
  | 0, x => x
  | w+1, x => x - 2 * max (x-s) 0 - (fold s w (x-s) - (x-s))

theorem fold_left {s x : R} (hs : 0 ≤ s) (w : ℕ) (hx : x ≤ s) : fold s w x = x := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    rw [fold, max_eq_right (sub_nonpos.mpr hx), ih ((sub_nonpos.mpr hx).trans hs)]
    ring

theorem fold_right {s x : R} (w : ℕ) (hx : s ≤ x) :
    fold s (w+1) x = s - fold s w (x-s) := by
  rw [fold, max_eq_left (sub_nonneg.mpr hx)]
  ring

def cascade (S : R) : List ℕ → R → R
  | [], x => x
  | w::ws, x => cascade S ws (fold ((pieces ws : R)*S) w x)

def readFold (S : R) (ws : List ℕ) (x : R) := 2 * cascade S ws x - S

def phase (S : R) (i : ℕ) (u : R) : R := if i%2 = 0 then u else S-u

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem phase_twice (S : R) (i : ℕ) (u : R) : phase S i (phase S i u) = u := by
  unfold phase
  split <;> ring

omit [IsStrictOrderedRing R] in
private theorem phase_add (S : R) (i j : ℕ) (u : R) :
    phase S i (phase S j u) = phase S (i+j) u := by
  unfold phase
  split_ifs <;> first | omega | ring

/-- Unit-slope segments, including both endpoints, and both exterior rays. -/
structure Wave (S : R) (m : ℕ) (g : R → R) : Prop where
  left : ∀ x, x ≤ 0 → g x = x
  cell : ∀ i : ℕ, i < m → ∀ u, 0 ≤ u → u ≤ S → g (i*S+u) = phase S i u
  right : ∀ u, 0 ≤ u → g (m*S+u) = phase S m (-u)

/-- Reverse the coordinate and choose the output orientation that starts at zero. -/
private theorem wave_mirror {S : R} {m : ℕ} {g : R → R} (hg : Wave S m g) :
    Wave S m (fun x => phase S m (g (m*S-x))) := by
  constructor
  · intro x hx
    rw [sub_eq_add_neg, hg.right _ (neg_nonneg.mpr hx), phase_twice, neg_neg]
  · intro i hi u hu hS
    let j := m-i-1
    have eq : m = j+i+1 := by omega
    have cast : (m : R) = j+i+1 := by
      exact_mod_cast eq
    rw [show (m : R)*S-(i*S+u) = j*S+(S-u) by rw [cast]; ring,
      hg.cell j (by omega) _ (sub_nonneg.mpr hS) (sub_le_self _ hu), phase_add]
    unfold phase
    split_ifs <;> first | omega | ring
  · intro u hu
    rw [show (m : R)*S-(m*S+u) = -u by ring, hg.left _ (neg_nonpos.mpr hu)]

/-- Add one block by adjoining a forward interval to a mirrored shorter fold. -/
theorem wave_fold {S : R} (hS : 0 ≤ S) {m : ℕ} {g : R → R} (hg : Wave S m g) (w : ℕ) :
    Wave S ((w+1)*m) (fun x => g (fold (m*S) w x)) := by
  have hm : 0 ≤ (m : R)*S := mul_nonneg (Nat.cast_nonneg m) hS
  induction w generalizing g with
  | zero =>
    rw [Nat.zero_add, one_mul]
    exact hg
  | succ w ih =>
    have h := ih (wave_mirror hg)
    rw [Nat.succ_mul, Nat.add_comm]
    constructor
    · intro x hx
      rw [fold_left hm _ (hx.trans hm), hg.left x hx]
    · intro i hi u hu hU
      by_cases him : i < m
      · have b : (i : R)*S+u ≤ m*S := by
          have c : (i : R)+1 ≤ m := by exact_mod_cast him
          linarith [mul_le_mul_of_nonneg_right c hS]
        rw [fold_left hm _ b, hg.cell i him u hu hU]
      let j := i-m
      have ij : i = m+j := by omega
      have dx : (i : R)*S+u-(m : R)*S = j*S+u := by
        rw [ij, Nat.cast_add]
        ring
      have b : (m : R)*S ≤ i*S+u := by
        have c := mul_le_mul_of_nonneg_right (Nat.cast_le (α := R) |>.mpr (le_of_not_gt him)) hS
        exact c.trans (le_add_of_nonneg_right hu)
      have r := congrArg (phase S m) (h.cell j (by omega) u hu hU)
      rw [phase_twice, phase_add, ← ij] at r
      rw [fold_right w b, dx]
      exact r
    · intro u hu
      let k := (w+1)*m
      have dx : ((m+k : ℕ) : R)*S+u-m*S = k*S+u := by rw [Nat.cast_add]; ring
      have b : (m : R)*S ≤ ((m+k : ℕ) : R)*S+u := by
        rw [← sub_nonneg, dx]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hS) hu
      have r := congrArg (phase S m) (h.right u hu)
      rw [phase_twice, phase_add] at r
      rw [fold_right w b, dx]
      exact r

theorem cascade_wave {S : R} (hS : 0 ≤ S) (ws : List ℕ) :
    Wave S (pieces ws) (cascade S ws) := by
  induction ws with
  | nil =>
    constructor
    · intros; rfl
    · intro i hi u _ _
      have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      simp [this, cascade, phase]
    · intro u _
      simp [pieces, phase, cascade]
  | cons w ws ih => exact wave_fold hS ih w

def label (i : ℕ) : R := if i%2 = 0 then -1 else 1

theorem grid_margin {S : R} (hS : 0 ≤ S) (ws : List ℕ) (i : ℕ) (hi : i ≤ pieces ws) :
    readFold S ws (i*S) = label i * S := by
  have h := cascade_wave hS ws
  have e : cascade S ws (i*S) = phase S i 0 := by
    rcases hi.eq_or_lt with e|lt
    · subst i
      simpa only [add_zero, neg_zero] using h.right 0 le_rfl
    · simpa only [add_zero] using h.cell i lt 0 le_rfl hS
  rw [readFold, e]
  unfold phase label
  split <;> ring
end Arithmetic

/-! ## Realization by paired units and matching hit counts -/
noncomputable section
def teeth (s : ℝ) : ℕ → List Knot
  | 0 => []
  | w+1 => (s,-2) :: (teeth s w).map (fun p => (p.1+s,-p.2))

theorem teeth_length (s : ℝ) (w : ℕ) : (teeth s w).length = w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [teeth, ih]

private theorem shift_ramps (ps : List Knot) (s x : ℝ) :
    ramps (ps.map (fun p => (p.1+s,-p.2))) x = -ramps ps (x-s) := by
  induction ps with
  | nil => simp [ramps]
  | cons p ps ih =>
    simp only [List.map_cons, ramps, ih, show x-(p.1+s) = x-s-p.1 by ring]
    ring

theorem fold_as_ramps (s x : ℝ) (w : ℕ) : fold s w x = x + ramps (teeth s w) x := by
  induction w generalizing x with
  | zero => simp [fold, teeth, ramps]
  | succ w ih =>
    rw [fold, teeth, ramps, shift_ramps, ih]
    ring

def rightPairs (ps : List Knot) : List PairUnit := ps.map fun p => (p.1,0,p.2)
private theorem right_eval (ps : List Knot) (x : ℝ) :
    pairSum (rightPairs ps) x = ramps ps x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change 0 * max (p.1-x) 0 + p.2 * max (x-p.1) 0 + pairSum (rightPairs ps) x = _
    rw [zero_mul, zero_add, ih, ramps]

theorem fold_fits (S : ℝ) (ws : List ℕ) : Fits ws (readFold S ws) := by
  induction ws with
  | nil =>
    change Fits [] (fun x => 2*x-S)
    simp only [sub_eq_add_neg]
    exact Fits.reader 2 (-S)
  | cons w ws ih =>
    let s := (pieces ws : ℝ)*S
    have h := Fits.block (w := w) 1 0 (rightPairs (teeth s w))
      (by simp [rightPairs, teeth_length]) ih
    simp only [one_mul, add_zero, right_eval, ← fold_as_ramps] at h
    exact h

def panel (f : ℝ → ℝ) (i : ℕ) := bit (f i)

theorem exact_site (ws : List ℕ) (i : ℕ) (hi : i ≤ pieces ws) :
    readFold (1 : ℝ) ws i = label i := by
  simpa using grid_margin (R := ℝ) zero_le_one ws i hi

private theorem tail_bit (ws : List ℕ) (i : ℕ) (hi : pieces ws ≤ i) :
    panel (readFold 1 ws) i = decide (pieces ws % 2 ≠ 0) := by
  have h : (pieces ws : ℝ) ≤ i := Nat.cast_le.mpr hi
  have e := (cascade_wave (R := ℝ) zero_le_one ws).right _ (sub_nonneg.mpr h)
  rw [mul_one, add_sub_cancel] at e
  unfold panel bit readFold
  rw [e, phase]
  split
  · rename_i he
    simp [he]
    linarith
  · rename_i he
    simp [he]
    linarith

theorem fold_hits (ws : List ℕ) (n : ℕ) : hits (panel (readFold 1 ws)) n = cap n ws := by
  induction n with
  | zero => simp [hits,cap]
  | succ n ih =>
    rw [hits, ih]
    by_cases h : 2*n < pieces ws
    · have a : panel (readFold 1 ws) (2*n) = false := by
        rw [panel, exact_site ws _ h.le]
        simp [label, bit]
      have b : panel (readFold 1 ws) (2*n+1) = true := by
        rw [panel, exact_site ws _ h, label, ite_eq_right (by omega)]
        simp [bit]
      rw [a,b,show reward false true = 2 by rfl]
      unfold cap
      omega
    · rw [tail_bit ws _ (by omega), tail_bit ws _ (by omega),
        show ∀ b, reward b b = 1 by intro b; cases b <;> rfl]
      unfold cap
      omega

/-- For every architecture the same concrete network attains the uniform
    ordered bound on all integer panels, including panels past saturation. -/
theorem ordered_panel_capacity_exact (ws : List ℕ) (n : ℕ) :
    (∀ (f : ℝ → ℝ), Fits ws f → ∀ t : ℕ → ℝ, Monotone t →
      hits (fun i => bit (f (t i))) n ≤ cap n ws) ∧
    Fits ws (readFold 1 ws) ∧ hits (panel (readFold 1 ws)) n = cap n ws :=
  ⟨fun _ hf t ht => ordered_panel_upper hf t ht n, fold_fits 1 ws, fold_hits ws n⟩

theorem perfect_iff (ws : List ℕ) (n : ℕ) :
    (∃ f, Fits ws f ∧ hits (panel f) n = 2*n) ↔ 2*n ≤ pieces ws + 1 := by
  constructor
  · rintro ⟨f,hf,eq⟩
    have b := ordered_panel_upper hf (fun i => i) (fun _ _ h => Nat.cast_le.mpr h) n
    change hits (panel f) n ≤ cap n ws at b
    unfold cap at b
    omega
  · intro h
    refine ⟨_,fold_fits 1 ws,?_⟩
    rw [fold_hits,cap]
    omega

theorem single_minimum (w : ℕ) :
    (∃ f, Fits [w] f ∧ hits (panel f) 50 = 100) ↔ 98 ≤ w := by
  rw [show 100 = 2*50 by rfl, perfect_iff]
  simp only [pieces, mul_one]
  omega

theorem two_block_minimum (a b : ℕ)
    (h : ∃ f, Fits [a,b] f ∧ hits (panel f) 50 = 100) : 18 ≤ a+b := by
  have hp := (perfect_iff [a,b] 50).mp h
  simp only [pieces, mul_one] at hp
  by_contra! lt
  have q : (a+b+2)^2 ≤ 19^2 := Nat.pow_le_pow_left (by omega) _
  nlinarith [sq_nonneg ((a : ℤ)-(b : ℤ))]

theorem shallow_witness : Fits [18] (readFold 1 [18]) ∧
    hits (panel (readFold 1 [18])) 50 = 60 :=
  ⟨fold_fits _ _, (fold_hits _ _).trans (by decide)⟩

theorem panel100_depth_separation_witness :
    (∀ f, Fits [18] f → hits (panel f) 50 ≤ 60) ∧
    (∃ f, Fits [18] f ∧ hits (panel f) 50 = 60) ∧
    Fits [9,9] (readFold 1 [9,9]) ∧
    hits (panel (readFold 1 [9,9])) 50 = 100 ∧
    (∀ i : ℕ, i < 100 → readFold (1 : ℝ) [9,9] i = label i) := by
  refine ⟨?_, ⟨_,shallow_witness⟩, fold_fits _ _, (fold_hits _ _).trans (by decide), ?_⟩
  · intro f hf
    exact ordered_panel_upper hf (fun i => i) (fun _ _ h => Nat.cast_le.mpr h) 50
  · intro i hi
    exact exact_site _ i hi.le

theorem width_obstruction :
    Fits [20] (readFold 1 [20]) ∧ hits (panel (readFold 1 [20])) 50 = 61 ∧
    Fits [98] (readFold 1 [98]) ∧ hits (panel (readFold 1 [98])) 50 = 100 :=
  ⟨fold_fits _ _, (fold_hits _ _).trans (by decide), fold_fits _ _,
    (fold_hits _ _).trans (by decide)⟩

theorem order_obstruction :
    let t := fun i : ℕ => ((i%2 : ℕ) : ℝ)
    ¬ Monotone t ∧ hits (fun i => bit (2*t i - 1)) 50 = 100 := by
  intro t
  constructor
  · intro h
    have bad := h (show 1 ≤ 2 by decide)
    change ((1 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) at bad
    simp at bad
    linarith
  · suffices ∀ n, hits (fun i => bit (2*t i - 1)) n = 2*n from this 50
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hits,ih,show t (2*n) = 0 by simp [t],
        show t (2*n+1) = 1 by simp only [t,show (2*n+1)%2 = 1 by omega,Nat.cast_one]]
      have a : bit (2*0-1) = false := by simp [bit]
      have b : bit (2*1-1) = true := by simp [bit]
      rw [a,b,show reward false true = 2 by rfl]
      omega
end

/-! ## Sharp robustness with independent chart, inter-block and logit errors -/
section Perturbation
variable {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem cross_pitch {s x y : R} (hs : 0 ≤ s) (w : ℕ)
    (ih : ∀ a b, |fold s w a - fold s w b| ≤ |a-b|) (hx : x ≤ s) (hy : s ≤ y) :
    |fold s (w+1) x - fold s (w+1) y| ≤ |x-y| := by
  have h := ih (y-s) 0
  rw [fold_left hs w hs, sub_zero, sub_zero, abs_of_nonneg (sub_nonneg.mpr hy)] at h
  rw [fold_left hs _ hx, fold_right _ hy, abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
  obtain ⟨lo,hi⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor <;> linarith

theorem fold_nonexpansive {s : R} (hs : 0 ≤ s) (w : ℕ) (x y : R) :
    |fold s w x - fold s w y| ≤ |x-y| := by
  induction w generalizing x y with
  | zero => exact le_rfl
  | succ w ih =>
    rcases le_total x s with hx|hx <;> rcases le_total y s with hy|hy
    · rw [fold_left hs _ hx, fold_left hs _ hy]
    · exact cross_pitch hs w ih hx hy
    · rw [abs_sub_comm, abs_sub_comm x y]
      exact cross_pitch hs w ih hy hx
    · rw [fold_right _ hx, fold_right _ hy, sub_sub_sub_cancel_left]
      simpa only [sub_sub_sub_cancel_right, abs_sub_comm y x] using ih (y-s) (x-s)

/-- S is one chart unit. All three additive errors are in the same tick units.
    d is at the chart, h follows the first fold and e follows the readout. -/
def noisy (S x h e : R) := 2 * fold S 9 (fold (10*S) 9 x + h) - S + e

omit [IsStrictOrderedRing R] in
theorem clean_eq (S x : R) : noisy S x 0 0 = readFold S [9,9] x := by
  simp only [noisy, add_zero, readFold, cascade, pieces, mul_one, Nat.cast_one, one_mul]
  norm_num

theorem noisy_margin {S : R} (hS : 0 ≤ S) (i : ℕ) (hi : i < 100) (d h e : R) :
    S - 2*(|d|+|h|) - |e| ≤ label i * noisy S (i*S+d) h e := by
  let x := (i : R)*S
  let a := fold (10*S) 9 (x+d)
  let b := fold (10*S) 9 x
  have h10 : 0 ≤ 10*S := by linarith
  have u : |a-b| ≤ |d| := by
    simpa only [add_sub_cancel_left] using fold_nonexpansive h10 9 (x+d) x
  have v : |fold S 9 (a+h) - fold S 9 (b+0)| ≤ |d|+|h| := by
    refine (fold_nonexpansive hS 9 _ _).trans ?_
    rw [add_zero, show a+h-b = (a-b)+h by ring]
    exact (abs_add_le _ _).trans (add_le_add_left u _)
  have c : noisy S x 0 0 = label i * S := (clean_eq S x).trans (grid_margin hS [9,9] i hi.le)
  change S - 2*(|d|+|h|) - |e| ≤ label i * (2 * fold S 9 (a+h) - S + e)
  change 2 * fold S 9 (b+0) - S + 0 = label i * S at c
  obtain ⟨lo,up⟩ := abs_le.mp v
  unfold label at c ⊢
  split at c <;> rename_i hp <;> simp only [hp, ↓reduceIte] <;>
    linarith only [lo,up,c,le_abs_self e, neg_le_abs e]

/-- Center 1 realizes the minimum, even for errors wider than a cell. -/
theorem worst_attained {S r t : R} (hS : 0 ≤ S) (hr : 0 ≤ r) (ht : 0 ≤ t) (q : R) :
    label 1 * noisy S ((1 : ℕ)*S + -r) (-t) (-q) = S - 2*(r+t) - q := by
  have h10 : 0 ≤ 10*S := by linarith
  simp only [label, Nat.cast_one, one_mul, noisy]
  rw [fold_left h10 9 (by linarith), fold_left hS 9 (by linarith)]
  norm_num
  ring

def Robust (S r t q : R) : Prop :=
  ∀ i : ℕ, i < 100 → ∀ d h e : R, |d| ≤ r → |h| ≤ t → |e| ≤ q →
    0 < label i * noisy S (i*S+d) h e

/-- Closed, independent, adversarial error intervals and strict signed success.
    Specializing to integers avoids any density hypothesis on the tick grid. -/
theorem quantized_fold_robust_iff {S r t q : R} (hS : 0 < S) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hq : 0 ≤ q) : Robust S r t q ↔ 2*(r+t)+q < S := by
  constructor
  · intro h
    have h' := h 1 (by decide) (-r) (-t) (-q) (by rw [abs_neg, abs_of_nonneg hr])
      (by rw [abs_neg, abs_of_nonneg ht]) (by rw [abs_neg, abs_of_nonneg hq])
    rw [worst_attained hS.le hr ht] at h'
    linarith
  · intro b i hi d h e hd hh he
    exact lt_of_lt_of_le (by linarith) (noisy_margin hS.le i hi d h e)

theorem dyadic_robust_iff (p : ℕ) {r t q : ℤ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hq : 0 ≤ q) :
    Robust (2^p) r t q ↔ 2*(r+t)+q < 2^p :=
  quantized_fold_robust_iff (by positivity) hr ht hq

theorem q12_witness : Robust (4096 : ℤ) 960 64 2047 ∧
    ¬ Robust (4096 : ℤ) 960 64 2048 := by
  rw [quantized_fold_robust_iff (by decide) (by decide) (by decide) (by decide),
    quantized_fold_robust_iff (by decide) (by decide) (by decide) (by decide)]
  decide

theorem half_step_obstruction :
    noisy (4096 : ℤ) 2048 0 0 = 0 ∧ noisy (4096 : ℤ) 2049 0 0 = 2 ∧
    ¬ Robust (4096 : ℤ) 2048 0 0 := by
  rw [quantized_fold_robust_iff (by decide) (by decide) (by decide) (by decide)]
  decide +kernel
end Perturbation

/-! ## Checked integer sums and carrier bounds -/

/-- Signed residual terms before the skip is added. -/
def terms (s : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | w+1, x => (-2*max (x-s) 0) :: (terms s w (x-s)).map Neg.neg

def mass (xs : List ℤ) := (xs.map abs).sum

private theorem negate_terms (xs : List ℤ) :
    (xs.map Neg.neg).sum = -xs.sum ∧ mass (xs.map Neg.neg) = mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass, List.map_cons, List.sum_cons, abs_neg] at *
    constructor <;> omega

theorem int_residual (s x : ℤ) (w : ℕ) :
    (terms s w x).length = w ∧ x + (terms s w x).sum = fold s w x := by
  induction w generalizing x with
  | zero => simp [fold, terms]
  | succ w ih =>
    obtain ⟨l,r⟩ := ih (x-s)
    rw [terms, List.length_cons, List.length_map, l, List.sum_cons,
      (negate_terms _).1, fold]
    exact ⟨rfl, by omega⟩

private theorem mass_cons (x : ℤ) (xs : List ℤ) : mass (x::xs) = |x| + mass xs := rfl

private theorem mass_step (s x : ℤ) (w : ℕ) :
    mass (terms s (w+1) x) = 2*max (x-s) 0 + mass (terms s w (x-s)) := by
  rw [terms,mass_cons,(negate_terms _).2, abs_of_nonpos (by omega : -2*max (x-s) 0 ≤ 0)]
  omega

theorem residual_bound {s x : ℤ} (hs : 0 ≤ s) (w : ℕ) (hx : x ≤ (w+1 : ℤ)*s) :
    mass (terms s w x) ≤ (w : ℤ)*(w+1)*s := by
  induction w generalizing x with
  | zero => simp [terms, mass]
  | succ w ih =>
    rw [mass_step]
    rw [Nat.cast_succ] at hx ⊢
    have b : x-s ≤ (w+1 : ℤ)*s := by linarith
    have k : max (x-s) 0 ≤ (w+1 : ℤ)*s :=
      max_le b (mul_nonneg (by omega) hs)
    linarith [ih b]

theorem fold_range {s x : ℤ} (hs : 0 ≤ s) (w : ℕ) (h0 : 0 ≤ x) (hx : x ≤ (w+1 : ℤ)*s) :
    0 ≤ fold s w x ∧ fold s w x ≤ s := by
  induction w generalizing x with
  | zero => simpa [fold] using And.intro h0 hx
  | succ w ih =>
    rcases le_total x s with h|h
    · rw [fold_left hs _ h]
      exact ⟨h0,h⟩
    rw [Nat.cast_succ] at hx
    obtain ⟨lo,hi⟩ := ih (sub_nonneg.mpr h) (by linarith)
    rw [fold_right _ h]
    omega

/-- Any permutation, any prefix, including an optional skip among the terms. -/
theorem prefix_bound {xs a b : List ℤ} (hp : xs.Perm (a ++ b)) : |a.sum| ≤ mass xs := by
  have aux (ys : List ℤ) : |ys.sum| ≤ mass ys := by
    induction ys with
    | nil => simp [mass]
    | cons y ys ih =>
      rw [List.sum_cons, mass_cons]
      exact (abs_add_le _ _).trans (by omega)
  have h := aux a
  have k := (abs_nonneg _).trans (aux b)
  unfold mass at *
  rw [(hp.map abs).sum_eq, List.map_append, List.sum_append]
  omega

theorem nine_bound {s x : ℤ} (hs : 0 ≤ s) (h0 : 0 ≤ x) (hx : x ≤ 10*s) :
    mass (x :: terms s 9 x) ≤ 100*s ∧ 0 ≤ fold s 9 x ∧ fold s 9 x ≤ s := by
  have b := residual_bound hs 9 (x := x) (by norm_num; exact hx)
  norm_num at b
  rw [mass_cons, abs_of_nonneg h0]
  exact ⟨by omega, fold_range hs 9 h0 (by norm_num; exact hx)⟩

theorem q12_accumulators (x : ℤ) (h0 : 0 ≤ x) (hx : x ≤ 409600) :
    let z := fold 40960 9 x
    mass (x :: terms 40960 9 x) ≤ 4096000 ∧ 0 ≤ z ∧ z ≤ 40960 ∧
    mass (z :: terms 4096 9 z) ≤ 409600 ∧ |noisy 4096 x 0 0| ≤ 4096 ∧
    (4096000 : ℤ) < 2^24 := by
  intro z
  obtain ⟨a,b,c⟩ := nine_bound (s := 40960) (by decide) h0 hx
  obtain ⟨d,e,f⟩ := nine_bound (s := 4096) (by decide) b c
  refine ⟨a,b,c,d,?_,by decide⟩
  rw [noisy,add_zero,add_zero]
  change |2*fold 4096 9 (fold 40960 9 x)-4096| ≤ 4096
  exact abs_le.mpr (by omega)

theorem cast_fold (s x : ℤ) (w : ℕ) :
    ((fold s w x : ℤ) : ℝ) = fold (s : ℝ) w x := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    simp only [fold, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_max,
      Int.cast_zero, ih]

theorem cast_noisy (S x h e : ℤ) :
    ((noisy S x h e : ℤ) : ℝ) = noisy (S : ℝ) x h e := by
  simp only [noisy, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, cast_fold]

set_option maxRecDepth 4096 in
/-- Transfer an externally certified projection error and a nearest-tick
    conversion into the integer serving result. The FP projection is a premise. -/
theorem projection_envelope {S x h e : ℤ} (hS : 0 < S) (i : ℕ) (hi : i < 100)
    (p r : ℝ) (hp : |p-i*(S : ℝ)| ≤ r) (hx : |(x : ℝ)-p| ≤ 1/2)
    (hb : 2*(r+1/2+|(h : ℝ)|)+|(e : ℝ)| < S) :
    0 < (label i : ℝ) * ((noisy S x h e : ℤ) : ℝ) := by
  have h0 : (0 : ℝ) ≤ S := by exact_mod_cast hS.le
  have b := noisy_margin h0 i hi ((x : ℝ)-i*S) h e
  rw [add_sub_cancel] at b
  rw [cast_noisy]
  have c := abs_sub_le (x : ℝ) p ((i : ℝ)*(S : ℝ))
  have good : 0 < (S : ℝ) - 2*(|(x : ℝ)-(i : ℝ)*(S : ℝ)|+|(h : ℝ)|) - |(e : ℝ)| := by
    linarith only [hp,hx,hb,c]
  have cert := good.trans_le b
  exact cert

/-! ## Signed nearest-even conversion of an exact rational tick coordinate -/

/-- Use Euclidean quotient and remainder, also for negative coordinates.
    The caller supplies a positive denominator, typically a power of two. -/
def rneTick (z D : ℤ) : ℤ :=
  let a := z / D
  let b := z % D
  if b < D-b ∨ (b = D-b ∧ a % 2 = 0) then a else a+1

theorem rne_integer_error (z : ℤ) {D : ℤ} (hd : 0 < D) :
    2 * |D * rneTick z D - z| ≤ D ∧ (2*(z % D) = D → rneTick z D % 2 = 0) := by
  have lo := Int.emod_nonneg z hd.ne'
  have hi := Int.emod_lt_of_pos z hd
  have eq := Int.emod_add_mul_ediv z D
  unfold rneTick
  dsimp only
  split
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [mul_add, mul_one, abs_of_nonneg (by omega)]
    omega

theorem rne_half_tick (z : ℤ) {D : ℤ} (hd : 0 < D) :
    |(rneTick z D : ℝ) - (z : ℝ)/D| ≤ 1/2 := by
  have hp : (0 : ℝ) < D := by exact_mod_cast hd
  have h : (2 : ℝ) * |(D : ℝ)*rneTick z D - z| ≤ D := by
    exact_mod_cast (rne_integer_error z hd).1
  have eq : (D : ℝ)*rneTick z D - z = D * ((rneTick z D : ℝ) - (z : ℝ)/D) := by
    rw [mul_sub, mul_div_cancel₀ _ hp.ne']
  rw [eq, abs_mul, abs_of_pos hp] at h
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem rounded_projection {S z D h e : ℤ} (hS : 0 < S) (hd : 0 < D)
    (i : ℕ) (hi : i < 100) (r : ℝ) (hp : |(z : ℝ)/D-i*(S : ℝ)| ≤ r)
    (hb : 2*(r+1/2+|(h : ℝ)|)+|(e : ℝ)| < S) :
    0 < (label i : ℝ) * ((noisy S (rneTick z D) h e : ℤ) : ℝ) :=
  projection_envelope hS i hi _ r hp (rne_half_tick z hd) hb

theorem signed_rne_witness :
    rneTick (-5) 2 = -2 ∧ rneTick (-3) 2 = -2 ∧
    rneTick 3 2 = 2 ∧ rneTick 5 2 = 2 := by decide

/-! ## Exact pooling at a frozen coordinate -/
def pool {A : Type} (eval : A → ℤ) (xs : List A) : ℤ := (xs.map eval).sum

theorem order_invariant {A : Type} (eval : A → ℤ) {xs ys : List A} (p : xs.Perm ys) :
    pool eval xs = pool eval ys := (p.map eval).sum_eq

theorem hot_eq_cold {A : Type} (eval : A → ℤ) (cut : A → Bool) (base : ℤ)
    {xs ys : List A} (p : xs.Perm ys) :
    base + pool eval xs - pool eval (xs.filter cut) =
      base + pool eval (ys.filter (fun a => !(cut a))) := by
  rw [← order_invariant eval (p.filter (fun a => !(cut a)))]
  clear p
  unfold pool
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : cut x <;> simp [h] <;> omega


/- Dependency audit for every named theorem. -/
#print axioms triangle
#print axioms linearBudget
#print axioms affine_pull
#print axioms joinBudget
#print axioms flat
#print axioms sorted_pull
#print axioms ramps_perm
#print axioms hinge_pull
#print axioms normalize_pairs
#print axioms network_budget
#print axioms charge
#print axioms alternating_bound
#print axioms perfect_limit
#print axioms ordered_panel_upper
#print axioms fold_left
#print axioms fold_right
#print axioms phase_twice
#print axioms phase_add
#print axioms wave_mirror
#print axioms wave_fold
#print axioms cascade_wave
#print axioms grid_margin
#print axioms teeth_length
#print axioms shift_ramps
#print axioms fold_as_ramps
#print axioms right_eval
#print axioms fold_fits
#print axioms exact_site
#print axioms tail_bit
#print axioms fold_hits
#print axioms ordered_panel_capacity_exact
#print axioms perfect_iff
#print axioms single_minimum
#print axioms two_block_minimum
#print axioms shallow_witness
#print axioms panel100_depth_separation_witness
#print axioms width_obstruction
#print axioms order_obstruction
#print axioms cross_pitch
#print axioms fold_nonexpansive
#print axioms clean_eq
#print axioms noisy_margin
#print axioms worst_attained
#print axioms quantized_fold_robust_iff
#print axioms dyadic_robust_iff
#print axioms q12_witness
#print axioms half_step_obstruction
#print axioms negate_terms
#print axioms int_residual
#print axioms mass_cons
#print axioms mass_step
#print axioms residual_bound
#print axioms fold_range
#print axioms prefix_bound
#print axioms nine_bound
#print axioms q12_accumulators
#print axioms cast_fold
#print axioms cast_noisy
#print axioms projection_envelope
#print axioms rne_integer_error
#print axioms rne_half_tick
#print axioms rounded_projection
#print axioms signed_rne_witness
#print axioms order_invariant
#print axioms hot_eq_cold

end V7M04
