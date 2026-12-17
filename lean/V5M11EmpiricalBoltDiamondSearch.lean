import Init

/- V5-M11. Exact signed fixed-scale numerators. A summand is an unrolled
   adjoint path: negative output dual, Jacobian entries, then a patch entry.
   Scales must agree at addition sites and across competing scores. -/
namespace M11

structure Link where
  coeff : Int
  approx : Int
  quant : Nat
  noise : Int
  rounding : Nat
  deriving DecidableEq

def good (a : Link) : Bool :=
  decide ((a.coeff - a.approx).natAbs ≤ a.quant ∧ a.noise.natAbs ≤ a.rounding)

structure Trace where
  exactVal : Int
  seen : Int
  radius : Nat
  deriving DecidableEq

def advance (a : Link) (s : Trace) : Trace :=
  ⟨a.coeff * s.exactVal, a.approx * s.seen + a.noise,
    (a.approx.natAbs + a.quant) * s.radius + a.quant * s.seen.natAbs + a.rounding⟩

def enclosed (s : Trace) : Prop := (s.exactVal - s.seen).natAbs ≤ s.radius

theorem transport_step (a : Link) (s : Trace) (ha : good a = true) (hs : enclosed s) :
    enclosed (advance a s) := by
  simp only [good, decide_eq_true_eq] at ha
  have hc : a.coeff.natAbs ≤ a.approx.natAbs + a.quant := by
    have ht := Int.natAbs_add_le a.approx (a.coeff - a.approx)
    rw [show a.approx + (a.coeff - a.approx) = a.coeff by omega] at ht
    exact Nat.le_trans ht (Nat.add_le_add_left ha.1 _)
  have eq : a.coeff * s.exactVal - (a.approx * s.seen + a.noise) =
      a.coeff * (s.exactVal - s.seen) + (a.coeff - a.approx) * s.seen - a.noise := by
    rw [Int.mul_sub, Int.sub_mul]
    omega
  unfold enclosed at *
  simp only [advance, eq]
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  refine Nat.add_le_add (Nat.le_trans (Int.natAbs_add_le _ _) ?_) ha.2
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hc hs) (Nat.mul_le_mul_right _ ha.1)

abbrev Tape := List Link
abbrev Bolt := List Tape

def runTape : Tape → Trace
  | [] => ⟨1, 1, 0⟩
  | a :: t => advance a (runTape t)

theorem transport_interval (t : Tape) (h : t.all good = true) : enclosed (runTape t) := by
  induction t with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact transport_step a _ h.1 (ih h.2)

def total : Bolt → Trace
  | [] => ⟨0, 0, 0⟩
  | t :: ts =>
    let a := runTape t
    let b := total ts
    ⟨a.exactVal + b.exactVal, a.seen + b.seen, a.radius + b.radius⟩

def valid (b : Bolt) := b.all (fun t => t.all good)
def lo (b : Bolt) := (total b).seen - (total b).radius
def hi (b : Bolt) := (total b).seen + (total b).radius

theorem adjoint_interval (b : Bolt) (h : valid b = true) :
    lo b ≤ (total b).exactVal ∧ (total b).exactVal ≤ hi b := by
  have he : enclosed (total b) := by
    induction b with
    | nil => exact Nat.zero_le _
    | cons t ts ih =>
      simp only [valid, List.all_cons, Bool.and_eq_true] at h
      have ht := transport_interval t h.1
      have hr := ih h.2
      unfold enclosed at *
      simp only [total]
      rw [show (runTape t).exactVal + (total ts).exactVal -
        ((runTape t).seen + (total ts).seen) =
        ((runTape t).exactVal - (runTape t).seen) +
        ((total ts).exactVal - (total ts).seen) by omega]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ht hr)
  unfold lo hi
  unfold enclosed at he
  omega

theorem separated_order (a b : Bolt) (ha : valid a = true) (hb : valid b = true)
    (gap : hi b < lo a) : (total b).exactVal < (total a).exactVal := by
  have x := adjoint_interval a ha
  have y := adjoint_interval b hb
  omega

theorem top_block (keep rest : List Bolt)
    (hv : ∀ b ∈ keep ++ rest, valid b = true)
    (sep : ∀ a ∈ keep, ∀ b ∈ rest, hi b < lo a) :
    ∀ a ∈ keep, ∀ b ∈ rest, (total b).exactVal < (total a).exactVal := by
  intro a ha b hb
  exact separated_order a b (hv a (List.mem_append_left _ ha))
    (hv b (List.mem_append_right _ hb)) (sep a ha b hb)

/- A vertex can encode its time slot. W is the ordered structural walk
   language, independent of revocations. A diamond retains a vertex iff a
   surviving start-to-goal walk witnesses both cones at that vertex. -/
abbrev Team := List Nat
abbrev Mask := Nat → Bool
abbrev Rel := Nat → Nat → Bool

def meet (m k : Mask) : Mask := fun v => m v && k v
def induced (c : Rel) (m : Mask) : Rel := fun i j => m i && m j && c i j
def diamond (w : List Team) (m : Mask) : Mask :=
  fun i => w.any (fun t => t.all m && t.contains i)

theorem diamond_iff (w : List Team) (m : Mask) (i : Nat) :
    diamond w m i = true ↔ ∃ t ∈ w, t.all m = true ∧ i ∈ t := by
  simp [diamond]

theorem cone_sandwich (w : List Team) (m : Mask) (t : Team) (ht : t ∈ w) :
    t.all (diamond w m) = t.all m := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro h i hi
    obtain ⟨s, _, hs, his⟩ := (diamond_iff w m i).mp (h i hi)
    exact List.all_eq_true.mp hs i his
  · intro h i hi
    exact (diamond_iff w m i).mpr ⟨t, ht, List.all_eq_true.mpr h, hi⟩

-- Re-tighten both cones after deletion. Merely masking the old vertices is unsound.
theorem diamond_refresh (w : List Team) (m k : Mask) :
    diamond w (meet (diamond w m) k) = diamond w (meet m k) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  have both (t : Team) (p q : Mask) : t.all (meet p q) = (t.all p && t.all q) := by
    apply Bool.eq_iff_iff.mpr
    simp [meet, forall_and]
  rw [diamond_iff, diamond_iff]
  apply exists_congr
  intro t
  by_cases ht : t ∈ w
  · rw [both, both, cone_sandwich w m t ht]
  · simp [ht]

theorem conflict_diamond_excision (w : List Team) (c : Rel) (m k : Mask) :
    induced (induced (induced c (diamond w m)) k) (diamond w (meet (diamond w m) k)) =
      induced c (diamond w (meet m k)) := by
  rw [diamond_refresh]
  have sub (i : Nat) (hi : diamond w (meet m k) i = true) :
      diamond w m i = true ∧ k i = true := by
    obtain ⟨t, ht, h, hmem⟩ := (diamond_iff _ _ _).mp hi
    simp only [List.all_eq_true, meet, Bool.and_eq_true] at h
    exact ⟨(diamond_iff _ _ _).mpr ⟨t, ht, List.all_eq_true.mpr
      (fun j hj => (h j hj).1), hmem⟩, (h i hmem).2⟩
  funext i j
  by_cases a : diamond w (meet m k) i = true
  · by_cases b : diamond w (meet m k) j = true
    · simp [induced, a, b, (sub i a).1, (sub i a).2, (sub j b).1, (sub j b).2]
    · simp [induced, b]
  · simp [induced, a]

def coherent (c : Rel) (t : Team) : Bool :=
  decide t.Nodup && t.all (fun i => t.all (fun j => !(c i j)))

theorem coherent_induced (c : Rel) (m : Mask) (t : Team) (h : t.all m = true) :
    coherent (induced c m) t = coherent c t := by
  apply Bool.eq_iff_iff.mpr
  simp only [coherent, Bool.and_eq_true, List.all_eq_true, induced]
  have hx := List.all_eq_true.mp h
  constructor
  · rintro ⟨hd, hp⟩
    exact ⟨hd, fun i hi j hj => by simpa [hx i hi, hx j hj] using hp i hi j hj⟩
  · rintro ⟨hd, hp⟩
    exact ⟨hd, fun i hi j hj => by simpa [hx i hi, hx j hj] using hp i hi j hj⟩

structure Rules where
  start : Mask
  arc : Rel
  goal : Mask

def ends (g : Rules) (x : Nat) : Team → Bool
  | [] => g.goal x
  | y :: ys => g.arc x y && ends g y ys

def walk (g : Rules) : Team → Bool
  | [] => false
  | x :: xs => g.start x && ends g x xs

abbrev Forest := List (List Team)

def tails (v : List Nat) : List Team :=
  [[]] ++ v.map (fun y => [y]) ++ v.flatMap (fun y => v.map (fun z => [y,z]))

def branches (v : List Nat) : Forest :=
  v.map (fun x => (tails v).map (fun ys => x :: ys))

theorem branch_cover (v : List Nat) (t : Team) :
    t ∈ (branches v).flatten ↔
    1 ≤ t.length ∧ t.length ≤ 3 ∧ ∀ x ∈ t, x ∈ v := by
  have h : t ∈ (branches v).flatten ↔ ∃ x ∈ v, ∃ ys ∈ tails v, x :: ys = t := by
    rw [branches, ← List.flatMap_def]
    simp only [List.mem_flatMap, List.mem_map]
  rw [h]
  match t with
  | [] => simp
  | [a] => simp [tails]
  | [a,b] => simp [tails]
  | [a,b,c] => simp [tails]
  | a :: b :: c :: d :: ds => simp [tails]

def routes (v : List Nat) (g : Rules) := (branches v).flatten.filter (walk g)

def screen (g : Rules) (c : Rel) (m : Mask) (t : Team) :=
  walk g t && t.all m && coherent c t

def kernel (v : List Nat) (g : Rules) (c : Rel) (m : Mask) : Forest :=
  let d := diamond (routes v g) m
  (branches v).map (fun b => b.filter (screen g (induced c d) d))

def legal (v : List Nat) (g : Rules) (c : Rel) (m : Mask) (t : Team) : Prop :=
  (1 ≤ t.length ∧ t.length ≤ 3 ∧ ∀ x ∈ t, x ∈ v) ∧ screen g c m t = true

theorem kernel_exact (v : List Nat) (g : Rules) (c : Rel) (m : Mask) (t : Team) :
    t ∈ (kernel v g c m).flatten ↔ legal v g c m t := by
  let d := diamond (routes v g) m
  have mem : t ∈ (kernel v g c m).flatten ↔
      t ∈ (branches v).flatten ∧ screen g (induced c d) d t = true := by
    simp only [kernel, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, ht⟩
      exact ⟨⟨b, hb, (List.mem_filter.mp ht).1⟩, (List.mem_filter.mp ht).2⟩
    · rintro ⟨⟨b, hb, ht⟩, hs⟩
      exact ⟨_, ⟨b, hb, rfl⟩, List.mem_filter.mpr ⟨ht, hs⟩⟩
  rw [mem, legal, ← branch_cover]
  by_cases ht : t ∈ (branches v).flatten
  · by_cases hw : walk g t = true
    · have same : t.all d = t.all m :=
        cone_sandwich _ _ _ (List.mem_filter.mpr ⟨ht, hw⟩)
      by_cases hd : t.all d = true
      · rw [screen, screen, coherent_induced c d t hd, same]
      · simp [screen, ← same, hd]
    · simp [screen, hw]
  · simp [ht]

def hotKernel (v : List Nat) (g : Rules) (c : Rel) (m k : Mask) : Forest :=
  let w := routes v g
  let old := diamond w m
  let new := diamond w (meet old k)
  let hot := induced (induced (induced c old) k) new
  (branches v).map (fun b => b.filter (screen g hot new))

theorem ordered_hot_eq_cold (v : List Nat) (g : Rules) (c : Rel) (m k : Mask) :
    hotKernel v g c m k = kernel v g c (meet m k) := by
  unfold hotKernel kernel
  dsimp only
  rw [conflict_diamond_excision, diamond_refresh]

/- Branch on the first skill. Cheap caps may depend on the entire prefix.
   The right subtree supplies an incumbent. Equal bounds must be visited
   so an earlier team can win a tie. No numerical sentinel for abstention. -/
abbrev Score := Team → Int
abbrev Result := Option Team

def offer (f : Score) (x : Team) : Result → Result
  | none => some x
  | some y => if f x < f y then some y else some x

def brute (f : Score) (ts : List Team) := ts.foldr (offer f) none

def cut (u : Score) (f : Score) (b : List Team) : Result → Bool
  | none => false
  | some y => b.all (fun x => decide (u x < f y))

def search (u f : Score) : Forest → Result
  | [] => none
  | b :: bs =>
    let r := search u f bs
    if cut u f b r then r else b.foldr (offer f) r

def safe (u f : Score) (bs : Forest) := ∀ x ∈ bs.flatten, f x ≤ u x

theorem skip_exact (u f : Score) (b : List Team) (r : Result)
    (ok : ∀ x ∈ b, f x ≤ u x) (hc : cut u f b r = true) :
    b.foldr (offer f) r = r := by
  cases r with
  | none => simp [cut] at hc
  | some y =>
    induction b with
    | nil => rfl
    | cons x xs ih =>
      simp only [cut, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
      have lt := Int.lt_of_le_of_lt (ok x List.mem_cons_self) hc.1
      rw [List.foldr_cons, ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) hc.2]
      simp [offer, lt]

theorem search_eq_brute (u f : Score) (bs : Forest) (ok : safe u f bs) :
    search u f bs = brute f bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have rest : safe u f bs := fun a ha =>
      ok a (by rw [List.flatten_cons]; exact List.mem_append_right _ ha)
    have first : ∀ x ∈ b, f x ≤ u x := fun a ha =>
      ok a (by rw [List.flatten_cons]; exact List.mem_append_left _ ha)
    rw [search, List.flatten_cons, ih rest]
    unfold brute
    rw [List.foldr_append]
    split
    · rename_i hc
      exact (skip_exact u f b _ first hc).symm
    · rfl

def optimum (f : Score) (p : Team → Prop) : Result → Prop
  | none => ∀ x, ¬ p x
  | some y => p y ∧ ∀ x, p x → f x ≤ f y

theorem brute_optimum (f : Score) (ts : List Team) :
    optimum f (fun t => t ∈ ts) (brute f ts) := by
  induction ts with
  | nil => simp [brute, optimum]
  | cons a ts ih =>
    change optimum f _ (offer f a (brute f ts))
    cases h : brute f ts with
    | none =>
      rw [h] at ih
      simp only [optimum] at ih
      simp [offer, optimum, ih]
    | some y =>
      rw [h] at ih
      simp only [optimum] at ih
      simp only [offer]
      split
      · rename_i he
        exact ⟨List.mem_cons_of_mem _ ih.1, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Int.le_of_lt he
          · exact ih.2 x hx⟩
      · rename_i he
        exact ⟨List.mem_cons_self, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Int.le_refl _
          · exact Int.le_trans (ih.2 x hx) (Int.le_of_not_gt he)⟩

theorem best_coherent_three (v : List Nat) (g : Rules) (c : Rel) (m : Mask)
    (u f : Score) (ok : ∀ t, legal v g c m t → f t ≤ u t) :
    optimum f (legal v g c m) (search u f (kernel v g c m)) := by
  have hs : safe u f (kernel v g c m) :=
    fun x hx => ok x ((kernel_exact v g c m x).mp hx)
  rw [search_eq_brute u f _ hs]
  have eq : legal v g c m = (fun t => t ∈ (kernel v g c m).flatten) :=
    funext fun t => propext (kernel_exact v g c m t).symm
  rw [eq]
  exact brute_optimum _ _

-- A computable family of bounds. The omitted penalty may depend on all hidden states.
theorem penalty_search (v : List Nat) (g : Rules) (c : Rel) (m : Mask)
    (u : Score) (cost : Team → Nat) :
    optimum (fun t => u t - (cost t : Int)) (legal v g c m)
      (search u (fun t => u t - (cost t : Int)) (kernel v g c m)) := by
  apply best_coherent_three
  intro t _
  omega

/- One bank for the ranking, pruning, deletion and memoization witnesses. -/
def strong : Bolt := [[⟨1,1,0,1,1⟩, ⟨-8,-7,1,0,0⟩, ⟨-2,-2,0,0,0⟩]]
def weak : Bolt := [[⟨-7,-8,1,1,1⟩, ⟨-1,-1,0,0,0⟩]]

def bank := [0,1,2,3,4]
def net : Rules :=
  ⟨fun i => i < 3, fun i j =>
    (i < 3 && j == 3) || ((i == 1 || i == 2 || i == 3) && j == 4), fun i => i == 4⟩
def veto : Rel := fun i j => (i == 2 && j == 4) || (i == 4 && j == 2)
def live : Mask := fun _ => true
def eraseRelay : Mask := fun i => i != 3

def step (s : Int) (i : Nat) : Int :=
  match i with
  | 0 => 5
  | 1 => 2
  | 2 => 3
  | 3 => s + 1
  | _ => 16 - (s - 3) * (s - 3)

def reward (t : Team) := t.foldl step 0
def ceiling (t : Team) := if t.head? == some 0 then hi weak else hi strong
def arena : Forest := [[[0,3,4]], [[1,4],[1,3,4]], [], [], []]

theorem hidden_state_reversal :
    [0,3].getLast? = [1,3].getLast? ∧
    reward [1,3] < reward [0,3] ∧
    reward [0,3,4] = 7 ∧ reward [1,3,4] = 16 ∧
    search ceiling reward [[[0,3,4]], [[1,4]]] = some [1,4] ∧
    reward [1,4] < reward [1,3,4] ∧
    (¬ ∃ v : Nat → Int, v 3 = reward [0,3,4] ∧ v 3 = reward [1,3,4]) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨v, h, k⟩
  exact (by decide : reward [0,3,4] ≠ reward [1,3,4]) (h.symm.trans k)

theorem arena_computed : kernel bank net veto live = arena := by decide

theorem severed_computed :
    kernel bank net veto (meet live eraseRelay) = [[], [[1,4]], [], [], []] := by decide

theorem stale_mask_fails :
    meet (diamond (routes bank net) live) eraseRelay 0 = true ∧
    diamond (routes bank net) (meet live eraseRelay) 0 = false := by decide

theorem joint_realization :
    valid strong = true ∧ valid weak = true ∧
    total strong = ⟨16,15,3⟩ ∧ total weak = ⟨7,9,2⟩ ∧
    hi weak < lo strong ∧
    (total strong).exactVal = reward [1,3,4] ∧
    (total weak).exactVal = reward [0,3,4] ∧
    walk net [2,3,4] = true ∧ coherent veto [2,3,4] = false ∧
    (∀ t, legal bank net veto live t → reward t ≤ ceiling t) ∧
    cut ceiling reward [[0,3,4]] (search ceiling reward arena.tail) = true ∧
    search ceiling reward (kernel bank net veto live) = some [1,3,4] ∧
    search ceiling reward (hotKernel bank net veto live eraseRelay) = some [1,4] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, by decide, ?_, ?_⟩
  · intro t ht
    rw [← kernel_exact, arena_computed] at ht
    simp [arena] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  · rw [arena_computed]
    decide
  · rw [ordered_hot_eq_cold, severed_computed]
    decide

theorem boundary_tie_and_overlap_reversal :
    let a : Bolt := [[⟨3,4,1,0,0⟩]]
    let b : Bolt := [[⟨3,2,1,0,0⟩]]
    let z : Bolt := [[⟨4,2,2,0,0⟩]]
    valid a = true ∧ valid b = true ∧ valid z = true ∧
    hi b = lo a ∧ (total b).exactVal = (total a).exactVal ∧
    (total z).seen < (total a).seen ∧ (total a).exactVal < (total z).exactVal := by
  decide

end M11
