import Init

/-!
M16. A slot is a stable address. All candidates sample the same previous
snapshot. A clock of none retries until latched, some t admits just wave t.
All ticks share a fixed scale. No decoded float feeds a later vote.
-/
set_option autoImplicit false
namespace Jubilee.V6.M16

abbrev Vec := Nat → Int
abbrev Mask := Nat → Bool
abbrev Plan := Nat → Mask
structure Tap where
  axis : Nat
  center : Int
  weight : Nat

structure Skill where
  clock : Option Nat
  taps : List Tap
  radius : Nat
  delta : Vec
abbrev Bank := Nat → Skill

def enabled (a : Skill) (t : Nat) : Bool := a.clock.isNone || a.clock == some t
def cost (d : Tap → Nat) : List Tap → Nat
  | [] => 0
  | a :: r => a.weight * (d a * d a) + cost d r

def dist (x : Vec) (a : Tap) := (x a.axis - a.center).natAbs
def hit (a : Skill) (x : Vec) := decide (cost (dist x) a.taps ≤ a.radius)

def reduceZ (L : List Nat) (v : Nat → Int) :=
  L.foldr (fun i z => v i + z) 0

def view (F : Bank) (L : List Nat) (x : Vec) (s : Mask) : Vec :=
  fun j => x j + reduceZ L (fun i => if s i then (F i).delta j else 0)

def update (F : Bank) (t : Nat) (s : Mask) (y : Vec) (i : Nat) :=
  s i || (enabled (F i) t && hit (F i) y)

def run (F : Bank) (L : List Nat) (x : Vec) (p : Plan) : Nat → Mask
  | 0 => fun _ => false
  | t+1 =>
    let s := run F L x p t
    fun i => p t i && update F t s (view F L x s) i

def dense (live : Mask) : Plan := fun _ => live

def low (F : Bank) (L : List Nat) (x : Vec) (m : Mask) : Vec :=
  fun j => x j + reduceZ L (fun i => if m i then min 0 ((F i).delta j) else 0)
def high (F : Bank) (L : List Nat) (x : Vec) (m : Mask) : Vec :=
  fun j => x j + reduceZ L (fun i => if m i then max 0 ((F i).delta j) else 0)

def Sub (s m : Mask) := ∀ i, s i = true → m i = true

private theorem reduce_le {u v : Nat → Int} (L : List Nat)
    (h : ∀ i ∈ L, u i ≤ v i) : reduceZ L u ≤ reduceZ L v := by
  induction L with
  | nil => exact Int.le_refl _
  | cons i r ih =>
    exact Int.add_le_add (h i (by simp)) (ih (fun k hk => h k (by simp [hk])))

private theorem reduce_eq {u v : Nat → Int} (L : List Nat)
    (h : ∀ i ∈ L, u i = v i) : reduceZ L u = reduceZ L v :=
  Int.le_antisymm (reduce_le L fun i hi => Int.le_of_eq (h i hi))
    (reduce_le L fun i hi => Int.le_of_eq (h i hi).symm)

theorem enclosure (F : Bank) (L : List Nat) (x : Vec) {s m : Mask}
    (h : Sub s m) (j : Nat) :
    low F L x m j ≤ view F L x s j ∧ view F L x s j ≤ high F L x m j := by
  constructor <;> apply Int.add_le_add (Int.le_refl _) <;> apply reduce_le <;> intro i _
  all_goals
    specialize h i
    cases hs : s i <;> cases hm : m i <;> simp [hs, hm] at h ⊢ <;> omega

/-- Exact for all independent latch subsets. Endpoints may require different subsets. -/
theorem signed_guard_iff (F : Bank) (L : List Nat) (x : Vec) (m : Mask) (j : Nat)
    (a b : Int) :
    (a ≤ low F L x m j ∧ high F L x m j ≤ b) ↔
    ∀ s, Sub s m → a ≤ view F L x s j ∧ view F L x s j ≤ b := by
  constructor
  · rintro ⟨l,u⟩ s hs
    obtain ⟨p,q⟩ := enclosure F L x hs j
    exact ⟨Int.le_trans l p, Int.le_trans q u⟩
  · intro h
    let neg : Mask := fun i => m i && decide ((F i).delta j < 0)
    let pos : Mask := fun i => m i && decide (0 < (F i).delta j)
    have nl : view F L x neg j = low F L x m j := by
      apply congrArg (x j + ·)
      apply reduce_eq
      intro i _
      unfold neg
      cases hmi : m i <;> simp <;> split <;> omega
    have pu : view F L x pos j = high F L x m j := by
      apply congrArg (x j + ·)
      apply reduce_eq
      intro i _
      unfold pos
      cases hmi : m i <;> simp <;> split <;> omega
    rw [← nl, ← pu]
    exact ⟨(h neg (fun _ e => (Bool.and_eq_true _ _ |>.mp e).1)).1,
      (h pos (fun _ e => (Bool.and_eq_true _ _ |>.mp e).1)).2⟩

def gap (lo hi : Vec) (a : Tap) : Nat :=
  (max (lo a.axis - a.center) (a.center - hi a.axis)).toNat

private theorem cost_mono {u v : Tap → Nat} (ts : List Tap)
    (h : ∀ a ∈ ts, u a ≤ v a) : cost u ts ≤ cost v ts := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons a r ih =>
    have h1 := h a (by simp)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h1))
      (ih fun k hk => h k (by simp [hk]))

def possible (F : Bank) (L : List Nat) (x : Vec) (live : Mask) : Nat → Mask
  | 0 => fun _ => false
  | t+1 =>
    let m := possible F L x live t
    let d := gap (low F L x m) (high F L x m)
    fun i => live i && (m i || (enabled (F i) t && decide (cost d (F i).taps ≤ (F i).radius)))

theorem forward_sound (F : Bank) (L : List Nat) (x : Vec) (live base : Mask)
    (sub : Sub live base) (t : Nat) :
    Sub (run F L x (dense live) t) (possible F L x base t) := by
  induction t with
  | zero => exact fun _ e => e
  | succ t ih =>
    intro i h
    simp only [run, dense, update, hit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [possible, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨sub i h.1, ?_⟩
    rcases h.2 with old | ⟨op, yes⟩
    · exact Or.inl (ih i old)
    refine Or.inr ⟨op, Nat.le_trans (cost_mono _ ?_) yes⟩
    intro a _
    have hbox := enclosure F L x ih a.axis
    unfold gap dist
    omega

/-- A demand includes all observable writers and optionally explicit latch IDs. -/
def targets (F : Bank) (axes ids : List Nat) : Mask :=
  fun i => ids.contains i || axes.any (fun j => decide ((F i).delta j ≠ 0))

def reads (F : Bank) (k i : Nat) :=
  (F k).taps.any (fun a => decide ((F i).delta a.axis ≠ 0))

def pull (F : Bank) (L : List Nat) (t : Nat) (m q : Mask) : Mask :=
  fun i => q i || L.any (fun k => m k && q k && enabled (F k) t && reads F k i)

/-- r remaining waves. Carry the demand across the latch edge too. -/
def need (F : Bank) (L : List Nat) (x : Vec) (live q : Mask) : Nat → Nat → Mask
  | 0, _ => q
  | r+1, t => pull F L t (possible F L x live (t+1)) (need F L x live q r (t+1))

def compile (F : Bank) (L : List Nat) (x : Vec) (live q : Mask) (H : Nat) : Plan :=
  fun t i => possible F L x live (t+1) i && need F L x live q (H-(t+1)) (t+1) i

private theorem carry (F : Bank) (L : List Nat) (x : Vec) (live q : Mask) (r t : Nat) :
    Sub q (need F L x live q r t) := by
  induction r generalizing t with
  | zero => exact fun _ e => e
  | succ r ih =>
    intro i hi
    simp only [need, pull, ih (t+1) i hi, Bool.true_or]

def Agree (L : List Nat) (q s u : Mask) :=
  ∀ i ∈ L, q i = true → s i = u i

private theorem view_agree {F : Bank} {L : List Nat} {q s u : Mask} (x : Vec) (j : Nat)
    (h : Agree L q s u) (d : ∀ i ∈ L, (F i).delta j ≠ 0 → q i = true) :
    view F L x s j = view F L x u j := by
  apply congrArg (x j + ·)
  apply reduce_eq
  intro i hi
  by_cases e : (F i).delta j = 0
  · simp [e]
  · rw [h i hi (d i hi e)]

private theorem pull_correct {F : Bank} {L : List Nat} {t : Nat} {m q s u : Mask}
    (x : Vec) (h : Agree L (pull F L t m q) s u)
    (k : Nat) (hk : k ∈ L) (hm : m k = true) (hq : q k = true) :
    update F t s (view F L x s) k = update F t u (view F L x u) k := by
  have old := h k hk (by simp [pull, hq])
  unfold update
  rw [old]
  cases he : enabled (F k) t with
  | false => rfl
  | true =>
    have eq : ∀ a ∈ (F k).taps, dist (view F L x s) a = dist (view F L x u) a := by
      intro a ha
      unfold dist
      rw [view_agree x a.axis h (F := F) (by
        intro i _ nz
        apply Bool.or_eq_true _ _ |>.mpr
        right
        apply List.any_eq_true.mpr
        refine ⟨k, hk, ?_⟩
        have e : reads F k i = true :=
          List.any_eq_true.mpr ⟨a, ha, decide_eq_true nz⟩
        simp [hm, hq, he, e])]
    have c := Nat.le_antisymm (cost_mono _ fun a ha => Nat.le_of_eq (eq a ha))
      (cost_mono _ fun a ha => Nat.le_of_eq (eq a ha).symm)
    simp only [hit, c]

def restrictPlan (p : Plan) (keep : Mask) : Plan := fun t i => p t i && keep i

/-- Strong induction invariant. At every prefix the emitted latch vector on
    L is the exact restriction of the full vector to the time-indexed demand. -/
theorem mask_exact (F : Bank) (L : List Nat) (x : Vec) (live base q : Mask)
    (sub : Sub live base) (H n : Nat)
    (hn : n ≤ H) (i : Nat) (hi : i ∈ L) :
    run F L x (restrictPlan (compile F L x base q H) live) n i =
      (need F L x base q (H-n) n i && run F L x (dense live) n i) := by
  induction n generalizing i with
  | zero => simp [run]
  | succ t ih =>
    let m := possible F L x base (t+1)
    let d := need F L x base q (H-(t+1)) (t+1)
    have prev : Agree L (pull F L t m d) (run F L x (restrictPlan (compile F L x base q H) live) t)
        (run F L x (dense live) t) := by
      intro k hk hp
      rw [ih (by omega) k hk, show H-t = (H-(t+1))+1 by omega, need]
      exact congrArg (· && run F L x (dense live) t k) hp
    have incl := forward_sound F L x live base sub (t+1) i
    by_cases a : m i = true
    · by_cases b : d i = true
      · have h := pull_correct x prev i hi a b
        change ((m i && d i && live i) && _) = (d i && (live i && _))
        rw [a, b, h]
        simp
      · change ((m i && d i && live i) && _) = (d i && _)
        simp [b]
    · have e : run F L x (dense live) (t+1) i = false := by
        cases ec : run F L x (dense live) (t+1) i with
        | false => rfl
        | true => exact False.elim (a (incl ec))
      rw [e]
      change ((m i && d i && live i) && _) = _
      simp [a]

theorem superbank_refinement (F : Bank) (L : List Nat) (x : Vec)
    (live base : Mask) (sub : Sub live base) (axes ids : List Nat) (H n : Nat) (hn : n ≤ H) :
    let s := run F L x (restrictPlan (compile F L x base (targets F axes ids) H) live) n
    let u := run F L x (dense live) n
    (∀ j ∈ axes, view F L x s j = view F L x u j) ∧
    (∀ i ∈ ids, i ∈ L → s i = u i) := by
  intro s u
  have ag : Agree L (targets F axes ids) s u := by
    intro i hi e
    exact (mask_exact F L x live base _ sub H n hn i hi).trans
      (by rw [carry F L x base _ (H-n) n i e, Bool.true_and])
  constructor
  · intro j hj
    apply view_agree x j ag
    intro i _ nz
    exact (Bool.or_eq_true _ _).mpr (Or.inr (List.any_eq_true.mpr ⟨j,hj,decide_eq_true nz⟩))
  · intro i hi hL
    exact ag i hL (by simp [targets, hi])

private theorem own_plan (F : Bank) (L : List Nat) (x : Vec) (live q : Mask) (H : Nat) :
    restrictPlan (compile F L x live q H) live = compile F L x live q H := by
  funext t i
  cases h : live i <;> simp [restrictPlan, compile, possible, h]

theorem compiled_slice_refines_full_run (F : Bank) (L : List Nat) (x : Vec)
    (live : Mask) (axes ids : List Nat) (H n : Nat) (hn : n ≤ H) :
    let s := run F L x (compile F L x live (targets F axes ids) H) n
    let u := run F L x (dense live) n
    (∀ j ∈ axes, view F L x s j = view F L x u j) ∧
    (∀ i ∈ ids, i ∈ L → s i = u i) := by
  have h := superbank_refinement F L x live live (fun _ e => e) axes ids H n hn
  rw [own_plan] at h
  exact h

private theorem reduce_perm {L M : List Nat} (e : L.Perm M) (v : Nat → Int) :
    reduceZ L v = reduceZ M v :=
  e.foldr_eq' (f := fun i z => v i + z) (by intros; omega) 0

private theorem view_perm (F : Bank) {L M : List Nat} (e : L.Perm M) (x : Vec) (s : Mask) :
    view F L x s = view F M x s := by
  funext j
  exact congrArg (x j + ·) (reduce_perm e _)

private theorem run_perm (F : Bank) {L M : List Nat} (e : L.Perm M)
    (x : Vec) (p : Plan) (n : Nat) : run F L x p n = run F M x p n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, ih, view_perm F e]

private theorem possible_perm (F : Bank) {L M : List Nat} (e : L.Perm M)
    (x : Vec) (live : Mask) (n : Nat) :
    possible F L x live n = possible F M x live n := by
  have lo : ∀ m, low F L x m = low F M x m :=
    fun _ => funext fun j => congrArg (x j + ·) (reduce_perm e _)
  have hi : ∀ m, high F L x m = high F M x m :=
    fun _ => funext fun j => congrArg (x j + ·) (reduce_perm e _)
  induction n with
  | zero => rfl
  | succ n ih => simp only [possible, ih, lo, hi]

/-- Equivariance of the compiler itself, including the dead work masks. -/
theorem compiler_perm (F : Bank) {L M : List Nat} (e : L.Perm M)
    (x : Vec) (live q : Mask) (H : Nat) :
    compile F L x live q H = compile F M x live q H := by
  have eq : ∀ r t, need F L x live q r t = need F M x live q r t := by
    intro r
    induction r with
    | zero => intro t; rfl
    | succ r ih =>
      intro t
      funext i
      simp only [need, ih, possible_perm F e, pull]
      apply congrArg (_ || ·)
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, e.mem_iff]
  funext t i
  simp only [compile, eq, possible_perm F e]

def X : Int := 8388607
def cap : Nat := 4611686018427387903

def Safe (F : Bank) (L : List Nat) (x : Vec) :=
  (∀ j, -X ≤ low F L x (fun _ => true) j ∧ high F L x (fun _ => true) j ≤ X) ∧
  (∀ i, (F i).radius ≤ cap ∧ (F i).taps.length ≤ 64 ∧
    ∀ a ∈ (F i).taps, -X ≤ a.center ∧ a.center ≤ X ∧ a.weight ≤ 256)

private theorem coord_bound {F : Bank} {L : List Nat} {x : Vec} (ok : Safe F L x)
    (s : Mask) (j : Nat) : -X ≤ view F L x s j ∧ view F L x s j ≤ X :=
  (signed_guard_iff _ _ _ _ j _ _).mp (ok.1 j) s (fun _ _ => rfl)

private theorem cost_bound_aux (ts : List Tap) (y : Vec)
    (byy : ∀ j, -X ≤ y j ∧ y j ≤ X)
    (hb : ∀ a ∈ ts, -X ≤ a.center ∧ a.center ≤ X ∧ a.weight ≤ 256) :
    cost (dist y) ts ≤ ts.length * (256 * (16777214 * 16777214)) := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons a r ih =>
    obtain ⟨l,h,w⟩ := hb a (by simp)
    have v := byy a.axis
    have e : dist y a ≤ 16777214 := by
      unfold dist
      unfold X at *
      omega
    have b := Nat.mul_le_mul w (Nat.mul_le_mul e e)
    specialize ih (fun k hk => hb k (by simp [hk]))
    rw [cost, List.length_cons]
    omega

theorem score_bound {F : Bank} {L : List Nat} {x : Vec} (ok : Safe F L x)
    (s : Mask) (i : Nat) : cost (dist (view F L x s)) (F i).taps ≤ cap := by
  obtain ⟨_,n,w⟩ := ok.2 i
  have b := cost_bound_aux _ _ (coord_bound ok s) w
  unfold cap
  omega

abbrev Words := Nat → Int64

def view64 (F : Bank) (L : List Nat) (x : Vec) (s : Mask) : Words :=
  fun j => Int64.ofInt (x j) + L.foldr
    (fun i z => (if s i then Int64.ofInt ((F i).delta j) else 0) + z) 0

def cost64 (y : Words) : List Tap → Int64
  | [] => 0
  | a :: r =>
    let v := y a.axis - Int64.ofInt a.center
    Int64.ofInt a.weight * (v * v) + cost64 y r

def step64 (F : Bank) (t : Nat) (s : Mask) (y : Words) (i : Nat) : Bool :=
  s i || (enabled (F i) t && decide (cost64 y (F i).taps ≤ Int64.ofInt (F i).radius))

private theorem view64_mod (F : Bank) (L : List Nat) (x : Vec) (s : Mask) :
    view64 F L x s = fun j => Int64.ofInt (view F L x s j) := by
  funext j
  unfold view64 view reduceZ
  rw [Int64.ofInt_add]
  congr 1
  induction L with
  | nil => rfl
  | cons i r ih =>
    simp only [List.foldr_cons, Int64.ofInt_add, ih]
    cases s i <;> rfl

private theorem cost64_mod (y : Vec) (ts : List Tap) :
    cost64 (fun j => Int64.ofInt (y j)) ts = Int64.ofInt (cost (dist y) ts) := by
  induction ts with
  | nil => rfl
  | cons a r ih =>
    simp only [cost64, cost, dist, ih, Int.natCast_add, Int.natCast_mul,
      Int.natAbs_mul_self', Int64.ofInt_add, Int64.ofInt_mul, Int64.ofInt_sub]

private theorem lift_cap (n : Nat) (h : n ≤ cap) : (Int64.ofInt n).toInt = n := by
  unfold cap at h
  apply Int64.toInt_ofInt_of_le <;> omega

/-- Signed comparison after an actual Int64 scatter reduction, subtract,
    square, weight and accumulate. Both operands decode exactly. -/
theorem checked_kernel_equals_integer_wave {F : Bank} {L : List Nat} {x : Vec}
    (ok : Safe F L x) (s : Mask) (t i : Nat) :
    step64 F t s (view64 F L x s) i = update F t s (view F L x s) i ∧
    (cost64 (view64 F L x s) (F i).taps).toInt = cost (dist (view F L x s)) (F i).taps ∧
    ∀ j, (view64 F L x s j).toInt = view F L x s j := by
  have ce : (cost64 (view64 F L x s) (F i).taps).toInt =
      cost (dist (view F L x s)) (F i).taps := by
    rw [view64_mod, cost64_mod, lift_cap _ (score_bound ok s i)]
  refine ⟨?_, ce, ?_⟩
  · simp only [step64, update, hit, Int64.le_iff_toInt_le, ce, lift_cap _ (ok.2 i).1,
      Int.ofNat_le]
  · intro j
    rw [view64_mod]
    have h := coord_bound ok s j
    unfold X at h
    apply Int64.toInt_ofInt_of_le <;> omega

abbrev Rows (B : Nat) := Fin B → Mask

def unionRows {B : Nat} (s : Rows B) : Mask :=
  fun i => (List.finRange B).any (fun b => s b i)

private theorem lane_sub {B : Nat} (s : Rows B) (b : Fin B) : Sub (s b) (unionRows s) :=
  fun _ h => List.any_eq_true.mpr ⟨b, List.mem_finRange b, h⟩

private theorem filter_silent (L : List Nat) (v : Nat → Int) (m : Mask)
    (h : ∀ i, m i = false → v i = 0) :
    reduceZ (L.filter m) v = reduceZ L v := by
  induction L with
  | nil => rfl
  | cons i r ih =>
    cases e : m i with
    | false =>
      rw [List.filter_cons_of_neg (by simp [e]), ih]
      change _ = v i + reduceZ r v
      rw [h i e, Int.zero_add]
    | true =>
      rw [List.filter_cons_of_pos e]
      exact congrArg (v i + ·) ih

/-- Compact the shared column list once. Scatter only the lane's own bits. -/
def gather {B : Nat} (F : Bank) (L : List Nat) (x : Vec) (s : Rows B) (b : Fin B) :=
  view64 F (L.filter (unionRows s)) x (s b)

theorem gather_exact {B : Nat} (F : Bank) (L : List Nat) (x : Vec)
    (s : Rows B) (b : Fin B) : gather F L x s b = view64 F L x (s b) := by
  unfold gather
  rw [view64_mod, view64_mod]
  funext j
  apply congrArg Int64.ofInt
  apply congrArg (x j + ·)
  apply filter_silent
  intro i off
  cases e : s b i with
  | false => rfl
  | true => exact False.elim (by have := lane_sub s b i e; simp [off] at this)

def packed {B : Nat} (F : Bank) (L : List Nat) (x : Fin B → Vec)
    (p : Fin B → Plan) : Nat → Rows B
  | 0 => fun _ _ => false
  | t+1 =>
    let s := packed F L x p t
    let issue := unionRows (fun b => p b t)
    fun b i => issue i && p b t i && step64 F t (s b) (gather F L (x b) s b) i

/-- No batch-wide safety assumption. The lane under observation suffices. -/
theorem packed_lane {B : Nat} (F : Bank) (L : List Nat) (x : Fin B → Vec)
    (p : Fin B → Plan) (b : Fin B) (ok : Safe F L (x b)) (n : Nat) :
    packed F L x p n b = run F L (x b) (p b) n := by
  induction n with
  | zero => rfl
  | succ t ih =>
    funext i
    simp only [packed, gather_exact, ih, (checked_kernel_equals_integer_wave ok _ t i).1, run]
    cases h : p b t i with
    | false => simp
    | true =>
      have g := lane_sub (fun k => p k t) b i h
      simp [g]

structure Request where
  x : Vec
  live : Mask
  axes : List Nat
  ids : List Nat

def schedule (F : Bank) (L : List Nat) (a : Request) (H : Nat) :=
  compile F L a.x a.live (targets F a.axes a.ids) H

abbrev Packet := List Int64 × List Bool

def serve {B : Nat} (F : Bank) (L : List Nat) (a : Fin B → Request)
    (H n : Nat) (b : Fin B) : Packet :=
  let s := packed F L (fun k => (a k).x) (fun k => schedule F L (a k) H) n
  ((a b).axes.map (gather F L (a b).x s b), (a b).ids.map (s b))

def gold (F : Bank) (L : List Nat) (a : Request) (n : Nat) : Packet :=
  let u := run F L a.x (dense a.live) n
  (a.axes.map (fun j => Int64.ofInt (view F L a.x u j)), a.ids.map u)

theorem packet_exact {B : Nat} (F : Bank) (L : List Nat) (a : Fin B → Request)
    (H n : Nat) (hn : n ≤ H) (b : Fin B) (ok : Safe F L (a b).x)
    (valid : (a b).ids ⊆ L) :
    serve F L a H n b = gold F L (a b) n := by
  have h := compiled_slice_refines_full_run F L (a b).x (a b).live (a b).axes (a b).ids H n hn
  simp only [serve, gold, gather_exact, packed_lane F L (fun k => (a k).x) _ b ok, view64_mod, schedule]
  exact Prod.ext (List.map_congr_left fun j hj => congrArg Int64.ofInt (h.1 j hj))
    (List.map_congr_left fun i hi => h.2 i hi (valid hi))

private theorem safe_perm {F : Bank} {L M : List Nat} {x : Vec}
    (e : L.Perm M) (ok : Safe F L x) : Safe F M x := by
  refine ⟨fun j => ?_, ok.2⟩
  simp only [low, high, reduce_perm e.symm]
  exact ok.1 j

/-- Joint batch, order and intermediate-time law, including arbitrary
    heterogeneity, padding, other rows and any reordering of the K addresses. -/
theorem batch_perm {B C : Nat} (F : Bank) {L M : List Nat} (e : L.Perm M)
    (a : Fin B → Request) (c : Fin C → Request) (b : Fin B) (d : Fin C)
    (same : a b = c d) (H n : Nat) (hn : n ≤ H)
    (ok : Safe F L (a b).x) (valid : (a b).ids ⊆ L) :
    serve F L a H n b = serve F M c H n d := by
  have ok' : Safe F M (c d).x := by rw [← same]; exact safe_perm e ok
  have valid' : (c d).ids ⊆ M := by
    rw [← same]
    exact fun _ h => e.mem_iff.mp (valid h)
  rw [packet_exact F L a H n hn b ok valid, packet_exact F M c H n hn d ok' valid', same]
  simp only [gold, run_perm F e, view_perm F e]

theorem batch16_singleton_perm (F : Bank) {L M : List Nat} (e : L.Perm M)
    (a : Fin 16 → Request) (b : Fin 16) (H n : Nat) (hn : n ≤ H)
    (ok : Safe F L (a b).x) (valid : (a b).ids ⊆ L) :
    serve F L a H n b = serve F M (fun _ : Fin 1 => a b) H n 0 :=
  batch_perm F e a _ b 0 rfl H n hn ok valid

/-- Hot deletion reuses the pre-cut compiler output but no old gate bits.
    Cold evaluates all K slots with the same survivor mask. -/
theorem hot_eq_cold {B : Nat} (F : Bank) (L : List Nat) (a : Fin B → Request)
    (survive : Fin B → Mask) (b : Fin B) (sub : Sub (survive b) (a b).live)
    (H n : Nat) (hn : n ≤ H) (ok : Safe F L (a b).x) (valid : (a b).ids ⊆ L) :
    let s := packed F L (fun k => (a k).x)
      (fun k => restrictPlan (schedule F L (a k) H) (survive k)) n
    ((a b).axes.map (gather F L (a b).x s b), (a b).ids.map (s b)) =
      gold F L {a b with live := survive b} n := by
  have h := superbank_refinement F L (a b).x (survive b) (a b).live sub
    (a b).axes (a b).ids H n hn
  simp only [gold, gather_exact, packed_lane F L (fun k => (a k).x) _ b ok, view64_mod, schedule]
  exact Prod.ext (List.map_congr_left fun j hj => congrArg Int64.ofInt (h.1 j hj))
    (List.map_congr_left fun i hi => h.2 i hi (valid hi))

/- Executable regression bank shared with verify.py. Slots 0 and 1
   co-fire with opposite signs. Slot 4 is irrelevant, slot 5 unreachable. -/
def put (j : Nat) (v : Int) : Vec := fun k => if k = j then v else 0
def demo : Bank
  | 0 => ⟨none, [⟨0,2,2⟩], 2, put 1 5⟩
  | 1 => ⟨none, [⟨0,3,1⟩], 0, put 1 (-2)⟩
  | 2 => ⟨none, [⟨1,3,1⟩], 0, put 2 (-7)⟩
  | 3 => ⟨some 1, [⟨1,5,1⟩], 0, put 2 11⟩
  | 4 => ⟨none, [⟨0,3,1⟩], 0, put 3 9⟩
  | _ => ⟨none, [⟨1,6,1⟩], 0, put 2 13⟩

def order := [0,1,2,3,4,5]
def seed := put 0 3
def allOn : Mask := fun _ => true
def cut : Mask := fun i => decide (i ≠ 1)
def ask (m : Mask) : Request := ⟨seed,m,[2],[2,3]⟩
def tape := schedule demo order (ask allOn) 2
def read2 (p : Plan) := view demo order seed (run demo order seed p 2) 2

theorem demo_safe : Safe demo order seed := by
  constructor
  · intro j
    by_cases a : j = 0
    · subst j; decide
    by_cases b : j = 1
    · subst j; decide
    by_cases c : j = 2
    · subst j; decide
    by_cases d : j = 3
    · subst j; decide
    simp [low, high, order, reduceZ, seed, demo, put, X, a,b,c,d]
  · intro i
    unfold demo
    split <;> simp [X, cap]

set_option maxHeartbeats 2000000 in
theorem witness_diamond :
    order.filter (possible demo order seed allOn 1) = [0,1,4] ∧
    order.filter (possible demo order seed allOn 2) = [0,1,2,3,4] ∧
    order.filter (tape 0) = [0,1] ∧ order.filter (tape 1) = [2,3] ∧
    read2 tape = -7 ∧ read2 (restrictPlan tape cut) = 11 ∧
    read2 (schedule demo order (ask cut) 2) = 11 := by decide +kernel

/-- Removing one backward dependency changes which signed branch wins.
    Intersecting with the old fired set instead loses the new branch. -/
def oldFires := run demo order seed (dense allOn) 2

set_option maxHeartbeats 2000000 in
theorem counter_missing_edge_and_stale :
    read2 (dense allOn) = -7 ∧ read2 (restrictPlan tape cut) = 11 ∧
    read2 (dense cut) = 11 ∧ read2 (restrictPlan (restrictPlan tape cut) oldFires) = 0 ∧
    read2 (restrictPlan tape (fun i => decide (i ≠ 0))) = 0 := by decide +kernel

/- An old narrow plan cannot serve an addition. Even though the removed
    writer is re-enabled, its column is absent. -/
set_option maxHeartbeats 2000000 in
theorem counter_expansion :
    read2 (schedule demo order (ask cut) 2) = 11 ∧ read2 (dense allOn) = -7 := by
  decide +kernel

def mixed (b : Fin 16) := ask (if b.val % 2 = 0 then allOn else cut)

theorem witness_batch :
    serve demo order mixed 2 2 0 = ([-7],[true,false]) ∧
    serve demo order mixed 2 2 15 = ([11],[false,true]) ∧
    serve demo order mixed 2 2 15 =
      serve demo order.reverse (fun _ : Fin 1 => ask cut) 2 2 0 := by
  have valid : [2,3] ⊆ order := by
    intro i hi
    simp [order] at hi ⊢
    omega
  refine ⟨(packet_exact demo order mixed 2 2 (by decide) 0 demo_safe valid).trans ?_,
    (packet_exact demo order mixed 2 2 (by decide) 15 demo_safe valid).trans ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · exact batch16_singleton_perm demo (List.reverse_perm order).symm mixed 15 2 2
      (by decide) demo_safe valid

/-- Broadcasting the eligibility union corrupts lane 15. -/
theorem counter_row_broadcast :
    unionRows (fun b => (mixed b).live) 1 = true ∧ (mixed 15).live 1 = false ∧
    read2 (dense (unionRows (fun b => (mixed b).live))) = -7 ∧
    read2 (dense (mixed 15).live) = 11 := by decide +kernel

/-- Saturating after every writer contribution breaks the permutation law
    even when the eventual mathematical result fits the chosen cap. -/
def sat (z : Int) := min 7 (max (-7) z)
def serial (L : List Int) := L.foldl (fun z v => sat (z + v)) 0

theorem counter_clipping :
    ([5,5,-4] : List Int).Perm [5,-4,5] ∧
    serial [5,5,-4] = 3 ∧ serial [5,-4,5] = 6 := by
  exact ⟨List.Perm.cons _ (List.Perm.swap _ _ _), by decide, by decide⟩

theorem witness_signed_endpoints :
    low demo order seed allOn 1 = -2 ∧ high demo order seed allOn 1 = 5 ∧
    view demo order seed (fun i => i == 1) 1 = -2 ∧
    view demo order seed cut 1 = 5 ∧ view demo order seed allOn 1 = 3 := by decide

def worst (r : Int) := List.replicate 64 (Tap.mk 0 (-r) 256)
theorem witness_headroom :
    cost (dist (put 0 X)) (worst X) = 4611684918915825664 ∧
    cost (dist (put 0 X)) (worst X) ≤ cap ∧
    cost (dist (put 0 (X+1))) (worst (X+1)) = cap+1 := by decide +kernel

/-- Crossing the signed comparison frontier can accept a closed gate. -/
def over : Skill := ⟨none, [⟨0,0,2⟩], 0, put 1 1⟩
theorem counter_wrap :
    cost (dist (put 0 2147483648)) over.taps = 9223372036854775808 ∧
    hit over (put 0 2147483648) = false ∧
    step64 (fun _ => over) 0 (fun _ => false)
      (fun j => Int64.ofInt (put 0 2147483648 j)) 0 = true := by decide +kernel

/-- Checking only the two corners misses the actual interior gate. -/
theorem counter_corners :
    hit (demo 2) (low demo order seed (possible demo order seed allOn 1)) = false ∧
    hit (demo 2) (high demo order seed (possible demo order seed allOn 1)) = false ∧
    hit (demo 2) (view demo order seed (run demo order seed (dense allOn) 1)) = true ∧
    read2 (restrictPlan tape (fun i => decide (i ≠ 2))) = 0 := by decide +kernel

def inplace (L : List Nat) : Vec :=
  L.foldl (fun y i => if hit (demo i) y then (fun j => y j + (demo i).delta j) else y) seed

theorem counter_inplace :
    inplace [0,1,2] 2 = -7 ∧ inplace [2,1,0] 2 = 0 ∧
    view demo [0,1,2] seed (run demo [0,1,2] seed (dense allOn) 1) 2 = 0 := by decide

/-- Carry is necessary even if the old writer has no gate to evaluate now. -/
def once : Bank := fun _ => ⟨some 0, [⟨0,3,1⟩], 0, put 1 5⟩

theorem counter_no_carry :
    let p := compile once [0] seed allOn (targets once [1] []) 2
    view once [0] seed (run once [0] seed p 2) 1 = 5 ∧
    view once [0] seed (run once [0] seed (fun t i => p t i && enabled (once i) t) 2) 1 = 0 := by
  decide +kernel

#print axioms reduce_le
#print axioms reduce_eq
#print axioms enclosure
#print axioms signed_guard_iff
#print axioms cost_mono
#print axioms forward_sound
#print axioms carry
#print axioms view_agree
#print axioms pull_correct
#print axioms mask_exact
#print axioms superbank_refinement
#print axioms own_plan
#print axioms compiled_slice_refines_full_run
#print axioms reduce_perm
#print axioms view_perm
#print axioms run_perm
#print axioms possible_perm
#print axioms compiler_perm
#print axioms coord_bound
#print axioms cost_bound_aux
#print axioms score_bound
#print axioms view64_mod
#print axioms cost64_mod
#print axioms lift_cap
#print axioms checked_kernel_equals_integer_wave
#print axioms lane_sub
#print axioms filter_silent
#print axioms gather_exact
#print axioms packed_lane
#print axioms packet_exact
#print axioms safe_perm
#print axioms batch_perm
#print axioms batch16_singleton_perm
#print axioms hot_eq_cold
#print axioms demo_safe
#print axioms witness_diamond
#print axioms counter_missing_edge_and_stale
#print axioms counter_expansion
#print axioms witness_batch
#print axioms counter_row_broadcast
#print axioms counter_clipping
#print axioms witness_signed_endpoints
#print axioms witness_headroom
#print axioms counter_wrap
#print axioms counter_corners
#print axioms counter_inplace
#print axioms counter_no_carry

end Jubilee.V6.M16
