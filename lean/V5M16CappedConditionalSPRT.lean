import Init

/- V5-M16. Finite populations of potential replies AFTER candidate selection.
   Scores 0..6 represent log_4 evidence -3..3. Orient true toward the
   erroneous barrier: yes under H0, no under H1. No division at null prefixes. -/
set_option autoImplicit false
namespace Jubilee.M16

inductive Flow where
  | cap (weight : Nat)
  | ask (missing : Nat) (up down : Flow)

open Flow

def mass : Flow → Nat
  | cap w => w
  | ask m u d => m + mass u + mass d

def Within : Nat → Flow → Prop
  | _, cap _ => True
  | 0, ask .. => False
  | n+1, ask _ u d => Within n u ∧ Within n d

-- The law may vary with every past answer, selected key and chosen question.
-- Only answered attempts have odds. A failed attempt buys no evidence.
def Cal : Nat → Flow → Prop
  | _, cap _ => True
  | x, ask _ u d => 0 < x → x < 6 →
      4 * mass u ≤ mass d ∧ Cal (x+1) u ∧ Cal (x-1) d

inductive End where
  | upper | lower | timeout | missing
  deriving DecidableEq

open End
abbrev Pay := End → Nat → Nat

def hit (e : End) : Pay := fun k _ => if k = e then 1 else 0
def wealth : Pay := fun _ x => 4 ^ x
def zero : Pay := fun _ _ => 0

-- Sum over entire potential paths, with flag true for a missing next reply.
def paths : Flow → (List Bool → Bool → Nat) → Nat
  | cap w, f => w * f [] false
  | ask m u d, f => m * f [] true +
      paths u (fun l b => f (true :: l) b) + paths d (fun l b => f (false :: l) b)

-- Direct evaluator consumes only a prefix. Crossing on the last bit wins.
def run (p : Pay) (fee : Nat) (x : Nat) (l : List Bool) (failed : Bool) : Nat :=
  if x = 0 then p lower x else if 6 ≤ x then p upper x else
    match l with
    | [] => if failed then fee + p missing x else p timeout x
    | a :: tail => fee + run p fee (if a then x+1 else x-1) tail failed

-- Backward recursion on unnormalised masses. Divide by positive root mass.
def dp (p : Pay) (fee : Nat) (x : Nat) (t : Flow) : Nat :=
  if x = 0 then mass t * p lower x else if 6 ≤ x then mass t * p upper x else
    match t with
    | cap w => w * p timeout x
    | ask m u d => mass t * fee + m * p missing x + dp p fee (x+1) u + dp p fee (x-1) d

theorem paths_add_fee (t : Flow) (c : Nat) (f : List Bool → Bool → Nat) :
    paths t (fun l b => c + f l b) = mass t * c + paths t f := by
  induction t generalizing f with
  | cap w => simp [paths, mass, Nat.mul_add]
  | ask m u d iu id =>
    simp only [paths, mass, Nat.add_mul, Nat.mul_add, iu, id]
    ac_rfl

theorem paths_constant (t : Flow) (c : Nat) :
    paths t (fun _ _ => c) = mass t * c := by
  induction t with
  | cap w => rfl
  | ask m u d iu id => simp only [paths, iu, id, mass, Nat.add_mul]

theorem dp_is_path_sum (t : Flow) (p : Pay) (fee x : Nat) :
    dp p fee x t = paths t (run p fee x) := by
  induction t generalizing x with
  | cap w =>
    rw [paths, dp, run]
    by_cases lo : x = 0 <;> by_cases hi : 6 ≤ x <;> simp [mass, lo, hi]
  | ask m u d iu id =>
    by_cases lo : x = 0
    · have hr : run p fee x = fun _ _ => p lower x := by
        funext l b
        rw [run.eq_def, ite_eq_left lo]
      rw [hr, paths_constant, dp, ite_eq_left lo]
    by_cases hi : 6 ≤ x
    · have hr : run p fee x = fun _ _ => p upper x := by
        funext l b
        rw [run.eq_def, ite_eq_right lo, ite_eq_left hi]
      rw [hr, paths_constant, dp, ite_eq_right lo, ite_eq_left hi]
    rw [dp, ite_eq_right lo, ite_eq_right hi, paths]
    have step (a : Bool) (l : List Bool) (b : Bool) :
        run p fee x (a :: l) b =
          fee + run p fee (if a then x+1 else x-1) l b := by
      rw [run.eq_def, ite_eq_right lo, ite_eq_right hi]
    simp only [step, ↓reduceIte, Bool.false_eq_true, paths_add_fee, iu, id]
    rw [run.eq_def p fee x [], ite_eq_right lo, ite_eq_right hi]
    simp only [mass, Nat.add_mul, Nat.mul_add, ↓reduceIte]
    omega

def count (e : End) := dp (hit e) 0
def cost := dp zero 1

theorem at_cap (w x : Nat) (lo : 0 < x) (hi : x < 6) :
    count upper x (cap w) = 0 ∧ count lower x (cap w) = 0 ∧
    count timeout x (cap w) = w ∧ count missing x (cap w) = 0 ∧ cost x (cap w) = 0 := by
  simp [count, cost, dp, hit, zero, Nat.ne_of_gt lo, Nat.not_le.mpr hi]

theorem event_step (e : End) (m x : Nat) (u d : Flow) (lo : 0 < x) (hi : x < 6) :
    count e x (ask m u d) =
      m * hit e missing x + count e (x+1) u + count e (x-1) d := by
  unfold count
  rw [dp, ite_eq_right (Nat.ne_of_gt lo), ite_eq_right (Nat.not_le.mpr hi)]
  simp

theorem cost_step (m x : Nat) (u d : Flow) (lo : 0 < x) (hi : x < 6) :
    cost x (ask m u d) = mass (ask m u d) + cost (x+1) u + cost (x-1) d := by
  unfold cost
  rw [dp, ite_eq_right (Nat.ne_of_gt lo), ite_eq_right (Nat.not_le.mpr hi)]
  simp [zero]

theorem partition (t : Flow) (x : Nat) :
    count upper x t + count lower x t + count timeout x t + count missing x t = mass t := by
  induction t generalizing x with
  | cap w =>
    by_cases lo : x = 0 <;> by_cases hi : 6 ≤ x <;> simp [count, dp, lo, hi, hit, mass]
  | ask m u d iu id =>
    by_cases lo : x = 0
    · simp [count, dp, lo, hit]
    by_cases hi : 6 ≤ x
    · simp [count, dp, lo, hi, hit]
    have hu := iu (x+1)
    have hd := id (x-1)
    have l : 0 < x := by omega
    have h : x < 6 := by omega
    simp only [event_step _ _ _ _ _ l h, mass]
    simp [hit]
    omega

theorem cost_cap (n : Nat) (t : Flow) (x : Nat) (ht : Within n t) :
    cost x t ≤ n * mass t := by
  induction n generalizing t x with
  | zero =>
    cases t with
    | cap w => simp [cost, dp, zero]
    | ask m u d => contradiction
  | succ n ih =>
    cases t with
    | cap w => simp [cost, dp, zero]
    | ask m u d =>
      by_cases lo : x = 0
      · simp [cost, dp, lo, zero]
      by_cases hi : 6 ≤ x
      · simp [cost, dp, lo, hi, zero]
      have hu := ih u (x+1) ht.1
      have hd := ih d (x-1) ht.2
      rw [cost_step _ _ _ _ (by omega) (by omega), Nat.succ_mul]
      simp only [mass, Nat.mul_add]
      omega

theorem odds_step (y r m x : Nat) (lo : 0 < x) (odds : 4*y ≤ r) :
    m * 4^x + y * 4^(x+1) + r * 4^(x-1) ≤ (m+y+r) * 4^x := by
  have base : 4^x = 4^(x-1) * 4 := by
    rw [← Nat.pow_succ, show (x-1).succ = x by omega]
  rw [Nat.pow_succ, base]
  simp only [← Nat.mul_assoc, Nat.add_mul]
  have h := Nat.mul_le_mul_right (4^(x-1)) odds
  rw [Nat.mul_assoc 4 y] at h
  omega

theorem stopped_lr (t : Flow) (x : Nat) (ok : Cal x t) :
    dp wealth 0 x t ≤ mass t * 4^x := by
  induction t generalizing x with
  | cap w => simp [dp, wealth, mass]
  | ask m u d iu id =>
    by_cases lo : x = 0
    · simp [dp, lo, wealth]
    by_cases hi : 6 ≤ x
    · simp [dp, lo, hi, wealth]
    obtain ⟨odds, cu, cd⟩ := ok (by omega) (by omega)
    rw [dp, ite_eq_right lo, ite_eq_right hi]
    simp only [Nat.mul_zero, Nat.zero_add, mass]
    exact Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add_left (iu _ cu) _) (id _ cd))
      (odds_step _ _ _ _ (by omega) odds)

-- Unfinished interior scores have shifted wealth at least 4, not just 1.
theorem wealth_floor (t : Flow) (x : Nat) :
    mass t + 4095 * count upper x t +
      3 * (count timeout x t + count missing x t) ≤ dp wealth 0 x t := by
  induction t generalizing x with
  | cap w =>
    by_cases lo : x = 0
    · simp [count, dp, lo, hit, wealth, mass]
    by_cases hi : 6 ≤ x
    · have a := Nat.mul_le_mul_left w (Nat.pow_le_pow_right (by decide : 0 < 4) hi)
      simp [count, dp, lo, hi, hit, wealth, mass]
      omega
    have a := Nat.mul_le_mul_left w (Nat.pow_le_pow_right (by decide : 0 < 4)
      (show 1 ≤ x by omega))
    simp [count, dp, lo, hi, hit, wealth, mass]
    omega
  | ask m u d iu id =>
    by_cases lo : x = 0
    · simp [count, dp, lo, hit, wealth]
    by_cases hi : 6 ≤ x
    · have a := Nat.mul_le_mul_left (mass (ask m u d))
        (Nat.pow_le_pow_right (by decide : 0 < 4) hi)
      simp [count, dp, lo, hi, hit, wealth]
      omega
    have l : 0 < x := by omega
    have h : x < 6 := by omega
    have hu := iu (x+1)
    have hd := id (x-1)
    have a := Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 4) l)
    rw [dp.eq_def wealth, ite_eq_right lo, ite_eq_right hi]
    simp only [event_step _ _ _ _ _ l h, mass]
    simp [hit, wealth] at hu hd ⊢
    omega

theorem selected_wald (t : Flow) (ok : Cal 3 t) :
    1365 * count upper 3 t + count timeout 3 t + count missing 3 t ≤ 21 * mass t ∧
    65 * count upper 3 t ≤ mass t := by
  have up := stopped_lr t 3 ok
  have low := wealth_floor t 3
  omega

-- Exact upper envelope, in units of 1/5^n. The adversary may stop early.
def envelope : Nat → Nat → Nat
  | 0, x => if 6 ≤ x then 1 else 0
  | n+1, x => if x = 0 then 0 else if 6 ≤ x then 5^(n+1)
      else envelope n (x+1) + 4 * envelope n (x-1)

theorem envelope_top (n x : Nat) (hi : 6 ≤ x) : envelope n x = 5^n := by
  have lo : x ≠ 0 := by omega
  cases n <;> simp [envelope, hi, lo]

theorem envelope_range (n x : Nat) : envelope n x ≤ 5^n := by
  induction n generalizing x with
  | zero => simp [envelope]; split <;> omega
  | succ n ih =>
    have hu := ih (x+1)
    have hd := ih (x-1)
    rw [envelope, Nat.pow_succ]
    split
    · omega
    split <;> omega

theorem envelope_mono (n a b : Nat) (ab : a ≤ b) : envelope n a ≤ envelope n b := by
  induction n generalizing a b with
  | zero => simp only [envelope]; split <;> split <;> omega
  | succ n ih =>
    by_cases h : 6 ≤ b
    · rw [envelope_top _ _ h]
      exact envelope_range _ _
    by_cases l : a = 0
    · simp [envelope, l]
    have hb : b ≠ 0 := by omega
    have ha : ¬ 6 ≤ a := by omega
    simp only [envelope, ite_eq_right l, ite_eq_right h, ite_eq_right hb, ite_eq_right ha]
    exact Nat.add_le_add (ih _ _ (by omega)) (Nat.mul_le_mul_left 4 (ih _ _ (by omega)))

theorem mix_bound (y r a b : Nat) (odds : 4*y ≤ r) (mono : b ≤ a) :
    (y*a + r*b) * 5 ≤ (y+r) * (a + 4*b) := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le odds
  have h := Nat.mul_le_mul_left s mono
  rw [hs]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc 4 y, Nat.mul_left_comm y 4, Nat.mul_left_comm s 4]
  omega

theorem sharp_cap (n : Nat) (t : Flow) (x : Nat) (ht : Within n t) (ok : Cal x t) :
    count upper x t * 5^n ≤ mass t * envelope n x := by
  induction t generalizing n x with
  | cap w =>
    by_cases hi : 6 ≤ x
    · have lo : x ≠ 0 := by omega
      rw [envelope_top _ _ hi]
      simp [count, dp, hit, lo, hi, mass]
    by_cases lo : x = 0 <;> simp [count, dp, hit, lo, hi]
  | ask m u d iu id =>
    cases n with
    | zero => contradiction
    | succ n =>
      by_cases hi : 6 ≤ x
      · have lo : x ≠ 0 := by omega
        rw [envelope_top _ _ hi]
        simp [count, dp, hit, lo, hi]
      by_cases lo : x = 0
      · simp [count, dp, hit, lo]
      have l : 0 < x := by omega
      have h : x < 6 := by omega
      obtain ⟨odds, cu, cd⟩ := ok l h
      have both := Nat.add_le_add (iu n _ ht.1 cu) (id n _ ht.2 cd)
      have mix := mix_bound _ _ _ _ odds (envelope_mono n (x-1) (x+1) (by omega))
      rw [event_step _ _ _ _ _ l h, envelope, ite_eq_right lo, ite_eq_right hi]
      rw [show hit upper missing x = 0 from rfl, Nat.mul_zero, Nat.zero_add,
        Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul]
      exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right 5 both) mix)
        (Nat.mul_le_mul_right _ (by simp only [mass]; omega))

-- A concrete nondegenerate witness with mass w per unit at the root.
def fresh : Nat → Nat → Flow
  | 0, w => cap w
  | n+1, w => ask 0 (fresh n w) (fresh n (4*w))

theorem fresh_mass (n w : Nat) : mass (fresh n w) = w * 5^n := by
  induction n generalizing w with
  | zero => simp [fresh, mass]
  | succ n ih =>
    rw [fresh, mass, ih, ih, Nat.pow_succ, ← Nat.mul_assoc w, Nat.mul_assoc 4]
    omega

theorem fresh_valid (n w x : Nat) : Within n (fresh n w) ∧ Cal x (fresh n w) := by
  induction n generalizing w x with
  | zero => exact ⟨True.intro, True.intro⟩
  | succ n ih =>
    obtain ⟨tu, cu⟩ := ih w (x+1)
    obtain ⟨td, cd⟩ := ih (4*w) (x-1)
    refine ⟨⟨tu, td⟩, fun _ _ => ⟨?_, cu, cd⟩⟩
    rw [fresh_mass, fresh_mass, Nat.mul_assoc]
    exact Nat.le_refl _

theorem fresh_attains (n w x : Nat) : count upper x (fresh n w) = w * envelope n x := by
  induction n generalizing w x with
  | zero =>
    by_cases hi : 6 ≤ x
    · have lo : x ≠ 0 := by omega
      simp [fresh, count, dp, hit, mass, envelope, lo, hi]
    by_cases lo : x = 0 <;> simp [fresh, count, dp, hit, envelope, lo, hi]
  | succ n ih =>
    by_cases hi : 6 ≤ x
    · have lo : x ≠ 0 := by omega
      rw [envelope_top _ _ hi]
      unfold count
      rw [dp.eq_def, ite_eq_right lo, ite_eq_left hi, fresh_mass]
      simp [hit]
    by_cases lo : x = 0
    · simp [fresh, count, dp, hit, lo, envelope]
    rw [fresh, event_step _ _ _ _ _ (by omega) (by omega), ih, ih, envelope,
      ite_eq_right lo, ite_eq_right hi, Nat.mul_add, Nat.mul_comm 4 w, Nat.mul_assoc w]
    simp

theorem cap_nine (t : Flow) (ht : Within 9 t) (ok : Cal 3 t) :
    count upper 3 t * 1953125 ≤ mass t * 28453 := by
  have e : envelope 9 3 = 28453 := by decide
  have h := sharp_cap 9 t 3 ht ok
  rw [e] at h
  exact h

-- Cells can include prior contradictions, the candidate, and gate randomness.
-- A cell is a piece of the same population, not a new attempt on that query.
def pooled {S : Type} (gate : S → Bool) (law : S → Flow) (f : Flow → Nat)
    (cells : List S) : Nat :=
  ((cells.filter gate).map (fun s => f (law s))).sum

theorem post_selection {S : Type} (gate : S → Bool) (law : S → Flow) (cells : List S)
    (valid : ∀ s ∈ cells, gate s = true → Within 9 (law s) ∧ Cal 3 (law s)) :
    pooled gate law (count upper 3) cells * 1953125 ≤ pooled gate law mass cells * 28453 := by
  induction cells with
  | nil => simp [pooled]
  | cons a xs ih =>
    have tail := ih (fun s hs => valid s (List.mem_cons_of_mem _ hs))
    cases h : gate a with
    | false => simpa [pooled, h] using tail
    | true =>
      have v := valid a (by simp) h
      simp only [pooled, List.filter_cons, h, ↓reduceIte, List.map_cons, List.sum_cons,
        Nat.add_mul]
      exact Nat.add_le_add (cap_nine _ v.1 v.2) tail

-- True is a "no" for this orientation. Every non-route counts as a miss.
theorem positive_misses (t : Flow) (ht : Within 9 t) (ok : Cal 3 t) :
    (mass t - count lower 3 t) * 1953125 ≤ mass t * 28453 +
      (count timeout 3 t + count missing 3 t) * 1953125 := by
  have p : mass t - count lower 3 t =
      count upper 3 t + (count timeout 3 t + count missing 3 t) := by
    have q := partition t 3
    omega
  rw [p, Nat.add_mul]
  exact Nat.add_le_add_right (cap_nine t ht ok) _

-- Matched simple alternative, with true still meaning yes. This identifies
-- the product as an actual stopped likelihood ratio for the reference pair.
def alt : Nat → Nat → Flow
  | 0, w => cap w
  | n+1, w => ask 0 (alt n (4*w)) (alt n w)

theorem alt_mass (n w : Nat) : mass (alt n w) = w * 5^n := by
  induction n generalizing w with
  | zero => simp [alt, mass]
  | succ n ih =>
    rw [alt, mass, ih, ih, Nat.pow_succ, ← Nat.mul_assoc w, Nat.mul_assoc 4]
    omega

def tilt (p : Pay) : Pay := fun k x => 4^x * p k x

theorem stopped_change (p : Pay) (c n x u v : Nat) (balance : u * 4^x = c * v) :
    dp (tilt p) 0 x (fresh n u) = c * dp p 0 x (alt n v) := by
  induction n generalizing x u v with
  | zero =>
    have pay (k : End) : u * tilt p k x = c * (v * p k x) := by
      unfold tilt
      rw [← Nat.mul_assoc, balance, Nat.mul_assoc]
    simp only [fresh, alt, dp, mass]
    split
    · exact pay lower
    split
    · exact pay upper
    · exact pay timeout
  | succ n ih =>
    have pay (k : End) :
        mass (fresh (n+1) u) * tilt p k x = c * (mass (alt (n+1) v) * p k x) := by
      rw [fresh_mass, alt_mass, tilt, ← Nat.mul_assoc, Nat.mul_right_comm u,
        balance, Nat.mul_assoc c, Nat.mul_assoc c]
    rw [dp.eq_def, dp.eq_def p]
    by_cases lo : x = 0
    · rw [ite_eq_left lo, ite_eq_left lo, pay]
    by_cases hi : 6 ≤ x
    · rw [ite_eq_right lo, ite_eq_right lo, ite_eq_left hi, ite_eq_left hi, pay]
    have up : u * 4^(x+1) = c * (4*v) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, balance, Nat.mul_comm 4 v, Nat.mul_assoc]
    have down : 4*u * 4^(x-1) = c * v := by
      rw [Nat.mul_comm 4 u, Nat.mul_assoc, Nat.mul_comm 4, ← Nat.pow_succ,
        show (x-1).succ = x by omega, balance]
    simp only [ite_eq_right lo, ite_eq_right hi, fresh, alt, Nat.mul_zero, Nat.zero_mul,
      Nat.zero_add, Nat.mul_add, ih _ _ _ up, ih _ _ _ down]

theorem lr_identity (n : Nat) (p : Pay) :
    dp (tilt p) 0 3 (fresh n 1) = 64 * dp p 0 3 (alt n 1) :=
  stopped_change p 64 n 3 1 1 (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem realized_nine :
    let t := fresh 9 1
    Within 9 t ∧ Cal 3 t ∧ mass t = 1953125 ∧ count upper 3 t = 28453 ∧
    count lower 3 t = 1820992 ∧ count timeout 3 t = 103680 ∧
    count missing 3 t = 0 ∧ cost 3 t = 9066375 ∧ dp wealth 0 3 t = 125000000 := by
  refine ⟨(fresh_valid 9 1 3).1, (fresh_valid 9 1 3).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

-- Selected cells can have different continuation kernels and missing mass.
def varying := ask 125 (fresh 8 1) (ask 0 (fresh 7 4) (fresh 7 21))

theorem mixed_witness :
    let law := fun b : Bool => if b then fresh 9 1 else varying
    (∀ b, Within 9 (law b) ∧ Cal 3 (law b)) ∧
    pooled (fun _ => true) law mass [true, false] = 4297000 ∧
    count missing 3 varying = 125 ∧ 0 < count upper 3 varying ∧ 0 < count timeout 3 varying := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b
    cases b with
    | true => exact fresh_valid 9 1 3
    | false =>
      obtain ⟨tu, cu⟩ := fresh_valid 8 1 4
      obtain ⟨tl, cl⟩ := fresh_valid 7 4 3
      obtain ⟨tr, cr⟩ := fresh_valid 7 21 1
      exact ⟨⟨tu, tl, tr⟩, fun _ _ => ⟨by decide, cu, fun _ _ => ⟨by decide, cl, cr⟩⟩⟩
  all_goals decide +kernel

-- One latent bit drives every potential reply. Empty branches have zero mass.
def repeatBit (b : Bool) : Nat → Nat → Flow
  | 0, w => cap w
  | n+1, w => if b then ask 0 (repeatBit b n w) (cap 0)
      else ask 0 (cap 0) (repeatBit b n w)

def copied := ask 0 (repeatBit true 8 1) (repeatBit false 8 4)

theorem copied_marginals (i : Nat) (hi : i < 9) :
    paths copied (fun l _ => if l[i]? = some true then 1 else 0) = 1 := by
  have cases9 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases cases9 with h|h|h|h|h|h|h|h|h <;> subst i <;> decide

theorem copied_fails :
    Within 9 copied ∧ mass copied = 5 ∧
    4 * mass (repeatBit true 8 1) = mass (repeatBit false 8 4) ∧
    ¬ Cal 3 copied ∧ count upper 3 copied = 1 ∧ cost 3 copied = 15 ∧
    mass copied < 65 * count upper 3 copied ∧ mass copied * 64 < dp wealth 0 3 copied := by
  refine ⟨?_, by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  · simp [copied, repeatBit, Within]
  · intro h
    have bad := ((h (by decide) (by decide)).2.1 (by decide) (by decide)).1
    contradiction

end Jubilee.M16
