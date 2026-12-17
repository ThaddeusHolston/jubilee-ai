import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
V6-M28. Individual lifetime accounting for a common public controller.
A node first applies public erasures, then either reserves the entire vector or
returns one deterministic ABSTAIN. The data ledger can roll back independently.
The two laws indexed by t are an ordered neighbouring pair for slot t.
All probability spaces below have finite common, strictly positive support.
-/
set_option autoImplicit false
noncomputable section
namespace V6M28
open Finset

variable {T Y : Type}

structure Ledger (T : Type) where
  paid : T → ℕ
  dead : Finset T
  sealed : Bool

structure Quote (T : Type) where
  drop : Finset T
  ask : T → ℕ

variable [DecidableEq T] [Fintype T]

def price (s : Ledger T) (q : Quote T) (i : T) : ℕ :=
  if i ∈ s.dead ∪ q.drop then 0 else q.ask i

def Fits (B : T → ℕ) (s : Ledger T) (q : Quote T) : Prop :=
  s.sealed = false ∧ (∃ i, 0 < price s q i) ∧ ∀ i, s.paid i + price s q i ≤ B i

instance (B : T → ℕ) (s : Ledger T) (q : Quote T) : Decidable (Fits B s q) := by
  unfold Fits
  infer_instance

def commit (s : Ledger T) (q : Quote T) : Ledger T :=
  ⟨fun i => s.paid i + price s q i, s.dead ∪ q.drop, false⟩

def refuse (s : Ledger T) (q : Quote T) : Ledger T :=
  ⟨s.paid, s.dead ∪ q.drop, true⟩

def step (B : T → ℕ) (s : Ledger T) (q : Quote T) :=
  if Fits B s q then commit s q else refuse s q

/-- Exact veto including previously sealed and empty requests. -/
theorem abstain_iff (B : T → ℕ) (s : Ledger T) (q : Quote T) :
    (step B s q).sealed = true ↔
    s.sealed = true ∨ (∀ i, price s q i = 0) ∨ ∃ i, B i < s.paid i + price s q i := by
  simp [step, commit, refuse, Fits, apply_ite]

/-- Erasure is independent. Failure cannot charge even a single affordable peer. -/
theorem atomic_stop (B : T → ℕ) (s : Ledger T) (q : Quote T)
    (bad : ¬ Fits B s q) :
    (step B s q).paid = s.paid ∧ (step B s q).dead = s.dead ∪ q.drop ∧
    ∀ q', step B (step B s q) q' = refuse (refuse s q) q' := by
  rw [step, ite_eq_right bad]
  refine ⟨rfl, rfl, fun q' => ?_⟩
  simp [step, Fits, refuse]

/-- The vector check is necessary as well as sufficient for a feasible debit. -/
theorem reservation_iff (B : T → ℕ) (s : Ledger T) (q : Quote T)
    (openGate : s.sealed = false) (fresh : ∃ i, 0 < price s q i) :
    step B s q = commit s q ↔ ∀ i, (commit s q).paid i ≤ B i := by
  unfold step
  split
  · next h => exact iff_of_true rfl h.2.2
  · next h =>
    exact iff_of_false (fun e => Bool.noConfusion (congrArg Ledger.sealed e))
      (fun f => h ⟨openGate, fresh, f⟩)

/-- No release between deletions. The lifetime ledger does not forget old spend. -/
def eraseMany (s : Ledger T) (xs : List T) : Ledger T :=
  ⟨s.paid, s.dead ∪ xs.toFinset, s.sealed⟩

omit [Fintype T] in
theorem erasure_order (s : Ledger T) {xs ys : List T} (p : xs.Perm ys) :
    eraseMany s xs = eraseMany s ys ∧ (eraseMany s xs).paid = s.paid := by
  have e : xs.toFinset = ys.toFinset := by
    ext i
    simpa using (p.mem_iff (a := i))
  simp [eraseMany, e]

/-- A stale double check can authorize twice the allowance for one peer. -/
theorem stale_countermodel :
    let s : Ledger Bool := ⟨fun _ => 1, ∅, false⟩
    let B := fun i : Bool => if i then 2 else 7
    let q : Quote Bool := ⟨∅, fun i => if i then 1 else 2⟩
    Fits B s q ∧ ¬ Fits B (commit s q) q ∧
    (step B (commit s q) q).paid false = 3 ∧
    B true < s.paid true + 2 * price s q true ∧
    (step B (commit s q) ⟨{true}, q.ask⟩).paid false = 5 ∧
    (step B (commit s q) ⟨{true}, q.ask⟩).paid true = 2 := by
  decide

/-! A stopped transcript is a leaf. At a release, its sample space is the
dependent sum of the child spaces, indexed by the public output. A one-point
leaf also records the final ledger. Thus histories of unequal length need
neither an independent padding draw nor an omitted stop probability. -/
abbrev Kernel (Y : Type) := Bool → Y → ℝ

structure Trace (T : Type) where
  Ω : Type
  fin : Fintype Ω
  mass : T → Kernel Ω
  last : Ω → Ledger T

attribute [instance] Trace.fin

variable [Fintype Y]

def Valid (k : Kernel Y) : Prop :=
  (∀ b y, 0 < k b y) ∧ ∀ b, ∑ y, k b y = 1

def weight (a : ℝ) (k : Kernel Y) (b : Bool) (y : Y) : ℝ :=
  k (!b) y * (k b y / k (!b) y) ^ a

def moment (a : ℝ) (k : Kernel Y) (b : Bool) := ∑ y, weight a k b y

def renyi (a : ℝ) (k : Kernel Y) (b : Bool) := Real.log (moment a k b) / (a - 1)

abbrev leaf (s : Ledger T) : Trace T :=
  ⟨Unit, inferInstance, fun _ _ _ => 1, fun _ => s⟩

abbrev branch (k : T → Kernel Y) (z : Y → Trace T) : Trace T where
  Ω := Σ y, (z y).Ω
  fin := inferInstance
  mass i b w := k i b w.1 * (z w.1).mass i b w.2
  last w := (z w.1).last w.2

structure Policy (T Y : Type) where
  quote : Ledger T → List Y → Quote T
  law : Ledger T → List Y → T → Kernel Y

def run (B : T → ℕ) (π : Policy T Y) : ℕ → Ledger T → List Y → Trace T
  | 0, s, _ => leaf s
  | n+1, s, h =>
    let q := π.quote s h
    if Fits B s q then
      branch (π.law s h) (fun y => run B π n (commit s q) (y :: h))
    else leaf (refuse s q)

/-- Certification is only required where a draw actually occurs. A zero
price requires identical conditional laws at the same visible history. -/
structure Certified (B : T → ℕ) (π : Policy T Y) (a : ℝ) (r : T → ℝ) : Prop where
  unitCost : ∀ i, 1 ≤ r i
  valid : ∀ s h, Fits B s (π.quote s h) → ∀ i, Valid (π.law s h i)
  free : ∀ s h, Fits B s (π.quote s h) → ∀ i, price s (π.quote s h) i = 0 →
    ∀ b y, π.law s h i b y = π.law s h i (!b) y
  localCap : ∀ s h, Fits B s (π.quote s h) → ∀ i b,
    moment a (π.law s h i) b ≤ r i ^ price s (π.quote s h) i

variable {B : T → ℕ} {π : Policy T Y} {a : ℝ} {r : T → ℝ}

theorem stopped_leaf (n : ℕ) (s : Ledger T) (h : List Y)
    (bad : ¬ Fits B s (π.quote s h)) :
    run B π (n+1) s h = leaf (refuse s (π.quote s h)) := by
  simp only [run, ite_eq_right bad]

theorem released_node (n : ℕ) (s : Ledger T) (h : List Y)
    (ok : Fits B s (π.quote s h)) :
    run B π (n+1) s h =
      branch (π.law s h) (fun y => run B π n (commit s (π.quote s h)) (y :: h)) := by
  simp only [run, ite_eq_left ok]

theorem transcript_law (c : Certified B π a r) (i : T) (n : ℕ)
    (s : Ledger T) (h : List Y) : Valid ((run B π n s h).mass i) := by
  induction n generalizing s h with
  | zero => exact ⟨fun _ _ => one_pos, fun _ => by change (∑ _ : Unit, (1:ℝ)) = 1; simp⟩
  | succ n ih =>
    by_cases ok : Fits B s (π.quote s h)
    · rw [released_node n s h ok]
      have v := c.valid s h ok i
      constructor
      · rintro b ⟨y, z⟩
        exact mul_pos (v.1 b y) ((ih (commit s (π.quote s h)) (y::h)).1 b z)
      · intro b
        dsimp only [branch]
        rw [Fintype.sum_sigma]
        refine (sum_congr rfl fun y _ => ?_).trans (v.2 b)
        dsimp only
        rw [← mul_sum, (ih (commit s (π.quote s h)) (y::h)).2 b, mul_one]
    · rw [stopped_leaf n s h ok]
      exact ⟨fun _ _ => one_pos, fun _ => by change (∑ _ : Unit, (1:ℝ)) = 1; simp⟩

/-- Every leaf obeys the cap, monotone spending and sticky erasure.
A deleted slot keeps exactly its initial lifetime spend for every suffix. -/
theorem lifetime (B : T → ℕ) (π : Policy T Y) (i : T) (n : ℕ)
    (s : Ledger T) (h : List Y) (hs : s.paid i ≤ B i) :
    ∀ w, let f := (run B π n s h).last w
         s.paid i ≤ f.paid i ∧ f.paid i ≤ B i ∧
         (i ∈ s.dead → i ∈ f.dead ∧ f.paid i = s.paid i) := by
  induction n generalizing s h with
  | zero => simp [run, leaf, hs]
  | succ n ih =>
    by_cases ok : Fits B s (π.quote s h)
    · rw [released_node n s h ok]
      rintro ⟨y, w⟩
      have sub := ih (commit s (π.quote s h)) (y::h) (ok.2.2 i) w
      refine ⟨le_trans (Nat.le_add_right _ _) sub.1, sub.2.1, fun hd => ?_⟩
      have e := sub.2.2 (mem_union_left _ hd)
      exact ⟨e.1, e.2.trans (by simp [commit, price, hd])⟩
    · rw [stopped_leaf n s h ok]
      intro w
      exact ⟨le_rfl, hs, fun hd => ⟨mem_union_left _ hd, rfl⟩⟩

/-- The *entire* remaining law agrees, even if peers keep buying releases. -/
theorem erased_suffix (c : Certified B π a r) (i : T) (b : Bool) (n : ℕ)
    (s : Ledger T) (h : List Y) (hd : i ∈ s.dead) :
    ∀ w, (run B π n s h).mass i b w = (run B π n s h).mass i (!b) w := by
  induction n generalizing s h with
  | zero => intro w; rfl
  | succ n ih =>
    by_cases ok : Fits B s (π.quote s h)
    · rw [released_node n s h ok]
      rintro ⟨y, w⟩
      exact congrArg₂ (· * ·) (c.free s h ok i (by simp [price, hd]) b y)
        (ih (commit s (π.quote s h)) (y::h) (mem_union_left _ hd) w)
    · rw [stopped_leaf n s h ok]
      intro w; rfl

/-- Continuation payoff on final ledgers under the tilted measure. -/
def eval (a : ℝ) (i : T) (b : Bool) (f : Ledger T → ℝ) (z : Trace T) : ℝ :=
  ∑ w, weight a (z.mass i) b w * f (z.last w)

omit [Fintype T] [DecidableEq T] in
theorem eval_leaf (a : ℝ) (i : T) (b : Bool) (f : Ledger T → ℝ) (s : Ledger T) :
    eval a i b f (leaf s) = f s := by
  change (∑ _ : Unit, (1:ℝ) * (1 / (1:ℝ)) ^ a * f s) = f s
  simp

omit [Fintype T] [DecidableEq T] in
theorem disintegrate (a : ℝ) (i : T) (b : Bool) (f : Ledger T → ℝ)
    (k : T → Kernel Y) (z : Y → Trace T)
    (v : Valid (k i)) (vz : ∀ y, Valid ((z y).mass i)) :
    eval a i b f (branch k z) = ∑ y, weight a (k i) b y * eval a i b f (z y) := by
  unfold eval
  dsimp only [branch]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  unfold weight
  rw [mul_div_mul_comm, Real.mul_rpow (div_pos (v.1 _ _) (v.1 _ _)).le
    (div_pos ((vz y).1 _ _) ((vz y).1 _ _)).le]
  ring

/-- A strengthened cap: every path carries its own *unused* credit as a
multiplicative factor inside the expectation. No pathwise LR bound is assumed. -/
theorem residual_bound (c : Certified B π a r) (i : T) (b : Bool)
    (n : ℕ) (s : Ledger T) (h : List Y) :
    eval a i b (fun u => r i ^ (B i - u.paid i)) (run B π n s h) ≤ r i ^ (B i - s.paid i) := by
  induction n generalizing s h with
  | zero => rw [run, eval_leaf]
  | succ n ih =>
    by_cases ok : Fits B s (π.quote s h)
    · rw [released_node n s h ok]
      let u := commit s (π.quote s h)
      have v := c.valid s h ok i
      rw [disintegrate _ _ _ _ _ _ v (fun y => transcript_law c i n u (y::h))]
      calc
        _ ≤ ∑ y, weight a (π.law s h i) b y * r i ^ (B i - u.paid i) := by
          refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih u (y::h)) ?_
          exact mul_nonneg (v.1 _ _).le (Real.rpow_nonneg (div_pos (v.1 _ _) (v.1 _ _)).le _)
        _ = moment a (π.law s h i) b * r i ^ (B i - u.paid i) := (sum_mul _ _ _).symm
        _ ≤ r i ^ price s (π.quote s h) i * r i ^ (B i - u.paid i) :=
          mul_le_mul_of_nonneg_right (c.localCap s h ok i b)
            (pow_nonneg (zero_le_one.trans (c.unitCost i)) _)
        _ = _ := by
          rw [← pow_add]
          have fit := ok.2.2 i
          congr 1
          dsimp [u, commit]
          omega
    · rw [stopped_leaf n s h ok, eval_leaf]; exact le_rfl

theorem adaptive_cap (c : Certified B π a r) (i : T) (b : Bool)
    (n : ℕ) (s : Ledger T) (h : List Y) :
    moment a ((run B π n s h).mass i) b ≤ r i ^ (B i - s.paid i) := by
  refine le_trans ?_ (residual_bound c i b n s h)
  have v := transcript_law c i n s h
  refine sum_le_sum fun w _ => le_mul_of_one_le_right ?_ (one_le_pow₀ (c.unitCost i))
  exact mul_nonneg (v.1 _ _).le (Real.rpow_nonneg (div_pos (v.1 _ _) (v.1 _ _)).le _)

theorem individual_renyi (c : Certified B π a r) (ha : 1 < a) (i : T) (b : Bool)
    (n : ℕ) (s : Ledger T) (h : List Y) :
    renyi a ((run B π n s h).mass i) b ≤
      ((B i - s.paid i : ℕ) : ℝ) * Real.log (r i) / (a - 1) := by
  have v := transcript_law c i n s h
  have pos : 0 < moment a ((run B π n s h).mass i) b := by
    have ne : (univ : Finset (run B π n s h).Ω).Nonempty := by
      by_contra! empty
      have bad := v.2 b
      rw [empty, sum_empty] at bad
      exact zero_ne_one bad
    exact sum_pos (fun w _ => mul_pos (v.1 _ w)
      (Real.rpow_pos_of_pos (div_pos (v.1 _ w) (v.1 _ w)) _)) ne
  unfold renyi
  rw [← Real.log_pow]
  exact div_le_div_of_nonneg_right (Real.log_le_log pos (adaptive_cap c i b n s h))
    (sub_nonneg.mpr ha.le)

theorem deleted_zero (c : Certified B π a r) (i : T) (b : Bool) (n : ℕ)
    (s : Ledger T) (h : List Y) (hd : i ∈ s.dead) :
    moment a ((run B π n s h).mass i) b = 1 ∧
    renyi a ((run B π n s h).mass i) b = 0 := by
  have v := transcript_law c i n s h
  have e : moment a ((run B π n s h).mass i) b = 1 := by
    refine (sum_congr rfl fun w _ => ?_).trans (v.2 (!b))
    unfold weight
    rw [erased_suffix c i b n s h hd w, div_self (v.1 _ _).ne', Real.one_rpow, mul_one]
  exact ⟨e, by simp [renyi, e]⟩

/-! Sharpness and necessity. One paid bit has truth probability 4/5 and
second moment 13/4. A free bit ignores the protected slot. -/
def rr (b x : Bool) : ℝ := if x = b then 4/5 else 1/5

theorem rr_law : Valid rr ∧ (∀ b, moment 2 rr b = 13/4) ∧
    ∀ b (A : Finset Bool), ∑ y ∈ A, rr b y ≤ 4 * ∑ y ∈ A, rr (!b) y := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro b y; cases b <;> cases y <;> norm_num [rr]
  · intro b; cases b <;> norm_num [Fintype.sum_bool, rr]
  · intro b; cases b <;> norm_num [moment, weight, Real.rpow_two, Fintype.sum_bool, rr]
  · intro b A
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    cases b <;> cases y <;> norm_num [rr]

/-- Letting a zero-priced erased slot still influence one bit violates
the zero-moment-cost claim. Private stop decisions are even worse. -/
theorem false_free_countermodel :
    1 < moment 2 rr true ∧ rr true true ≠ rr false true ∧
    ∀ (E d : ℝ), d < 1 → E * 0 + d < 1 := by
  rw [rr_law.2.1]
  norm_num [rr]

def menu (_s : Ledger Bool) (h : List Bool) : Quote Bool :=
  ⟨if h = [true] then {false} else ∅, fun _ => 1⟩

def demo : Policy Bool Bool where
  quote := menu
  law s h i b := if price s (menu s h) i = 0 then rr true else rr b

def caps (i : Bool) : ℕ := if i then 2 else 1
def start : Ledger Bool := ⟨fun _ => 0, ∅, false⟩

theorem demo_cert : Certified caps demo 2 (fun _ => 13/4) := by
  refine ⟨fun _ => by norm_num, ?_, ?_, ?_⟩
  · intro s h _ i
    by_cases p : price s (menu s h) i = 0
    · exact ⟨fun b y => by simpa [demo, p] using rr_law.1.1 true y,
        fun b => by simpa [demo, p] using rr_law.1.2 true⟩
    · simpa [demo, p] using rr_law.1
  · intro s h _ i p b y
    change price s (menu s h) i = 0 at p
    simp [demo, p]
  · intro s h _ i b
    by_cases p : price s (menu s h) i = 0
    · norm_num [demo, p, moment, weight, Fintype.sum_bool, rr]
    · have e : price s (menu s h) i = 1 := by
        unfold price at p ⊢
        split <;> simp_all [menu]
      simpa [demo, e] using (rr_law.2.1 b).le

/-- Only the true first output buys a second bit. The false branch stops
on the peer's exhausted budget. The other branch deletes that peer. -/
theorem demo_shape :
    let s := commit start (menu start [])
    Fits caps start (menu start []) ∧ Fits caps s (menu s [true]) ∧
    ¬ Fits caps s (menu s [false]) ∧
    (step caps s (menu s [true])).paid false = 1 ∧
    (step caps s (menu s [true])).paid true = 2 ∧
    (step caps s (menu s [false])).paid true = 1 ∧
    (step caps s (menu s [false])).sealed = true := by decide

theorem demo_eval (i b : Bool) (f : Ledger Bool → ℝ) :
    let s := commit start (menu start [])
    eval 2 i b f (run caps demo 2 start []) =
      weight 2 rr b true * (moment 2 (demo.law s [true] i) b * f (commit s (menu s [true]))) +
      weight 2 rr b false * f (refuse s (menu s [false])) := by
  let s := commit start (demo.quote start [])
  have first : Fits caps start (demo.quote start []) := demo_shape.1
  have go : Fits caps s (demo.quote s [true]) := demo_shape.2.1
  have stop : ¬ Fits caps s (demo.quote s [false]) := demo_shape.2.2.1
  have root : demo.law start [] i = rr := by cases i <;> rfl
  dsimp only
  rw [released_node 1 start [] first,
    disintegrate _ _ _ _ _ _ (demo_cert.valid _ _ first i)
      (fun y => transcript_law demo_cert i 1 s [y]), Fintype.sum_bool,
    root, stopped_leaf 0 s [false] stop, eval_leaf, released_node 0 s [true] go,
    disintegrate _ _ _ _ _ _ (demo_cert.valid _ _ go i)
      (fun y => transcript_law demo_cert i 0 (commit s (demo.quote s [true])) [y, true])]
  simp only [run, eval_leaf, ← sum_mul, moment]
  rfl

theorem adaptive_witness :
    let z := run caps demo 2 start []
    moment 2 (z.mass false) true = (13:ℝ)/4 ∧
    moment 2 (z.mass false) false = (13:ℝ)/4 ∧
    moment 2 (z.mass true) true = 209/20 ∧
    moment 2 (z.mass true) false = 269/80 ∧
    eval 2 true true (fun u => ((13:ℝ)/4) ^ (2 - u.paid true)) z = ((13:ℝ)/4)^2 := by
  have m (i b : Bool) : moment 2 ((run caps demo 2 start []).mass i) b =
      eval 2 i b (fun _ => 1) (run caps demo 2 start []) := by simp [eval, moment]
  dsimp only
  simp only [m, demo_eval]
  norm_num [moment, weight, demo, price, start, menu, commit, refuse, rr,
    Fintype.sum_bool, Real.rpow_two]

/-- The saturated peer rules out *every* smaller multiplicative cap. -/
theorem tight_iff (R : ℝ) :
    (∀ b, moment 2 ((run caps demo 2 start []).mass false) b ≤ R) ↔ 13/4 ≤ R := by
  have h := adaptive_witness
  constructor
  · intro g; exact h.1.ge.trans (g true)
  · intro g b; cases b
    · exact h.2.1.le.trans g
    · exact h.1.le.trans g

/-! Uncapped independent releases. Majority is a threshold of the arithmetic
mean of the bits. A product affinity bounds BOTH error probabilities, with
ties counted against the member. No asymptotic probability oracle is needed. -/
abbrev Tape (n : ℕ) := Fin n → Bool

def batch (n : ℕ) (b : Bool) (x : Tape n) : ℝ := ∏ j, rr b (x j)

def votes {n : ℕ} (b : Bool) (x : Tape n) : ℕ := ∑ j, if x j = b then 1 else 0

def above (n : ℕ) : Finset (Tape n) := univ.filter fun x => votes false x < votes true x

theorem batch_law (n : ℕ) : Valid (batch n) := by
  constructor
  · exact fun b x => prod_pos fun j _ => rr_law.1.1 b (x j)
  · intro b
    unfold batch
    rw [← Fintype.sum_pow (rr b), rr_law.1.2, one_pow]

theorem batch_moment (n : ℕ) (b : Bool) :
    moment 2 (batch n) b = ((13:ℝ)/4)^n := by
  rw [← rr_law.2.1 b]
  unfold moment
  rw [Fintype.sum_pow]
  refine sum_congr rfl fun x _ => ?_
  simp only [weight, batch, Real.rpow_two, prod_mul_distrib, prod_pow, prod_div_distrib]

theorem vote_mass {n : ℕ} (b : Bool) (x : Tape n) :
    batch n b x = (4:ℝ) ^ votes b x * (1/5)^n := by
  have e (j : Fin n) : rr b (x j) = (4:ℝ) ^ (if x j = b then 1 else 0 : ℕ) * (1/5) := by
    unfold rr; split <;> norm_num
  simp only [batch, e, prod_mul_distrib, prod_pow_eq_pow_sum, prod_const,
    card_univ, Fintype.card_fin, votes]

theorem minority_bound {n : ℕ} (b : Bool) (x : Tape n) (h : votes b x ≤ votes (!b) x) :
    batch n b x ≤ ∏ _j : Fin n, (2:ℝ)/5 := by
  have le : batch n b x ≤ batch n (!b) x := by
    rw [vote_mass, vote_mass]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)
  have e : batch n b x * batch n (!b) x = (∏ _j : Fin n, (2:ℝ)/5)^2 := by
    unfold batch
    rw [← prod_mul_distrib, ← prod_pow]
    refine prod_congr rfl fun j _ => ?_
    cases b <;> cases h' : x j <;> norm_num [rr]
  have pos : 0 < ∏ _j : Fin n, (2:ℝ)/5 := prod_pos fun _ _ => by norm_num
  nlinarith only [pos, e, mul_le_mul_of_nonneg_left le ((batch_law n).1 b x).le]

theorem average_separation (n : ℕ) :
    1 - ((4:ℝ)/5)^n ≤ ∑ x ∈ above n, batch n true x ∧
    (∑ x ∈ above n, batch n false x) ≤ ((4:ℝ)/5)^n := by
  have bound (b : Bool) (A : Finset (Tape n)) (h : ∀ x ∈ A, votes b x ≤ votes (!b) x) :
      (∑ x ∈ A, batch n b x) ≤ ((4:ℝ)/5)^n := by
    calc
      _ ≤ ∑ _x ∈ A, ∏ _j : Fin n, (2:ℝ)/5 :=
        sum_le_sum fun x hx => minority_bound b x (h x hx)
      _ ≤ ∑ _x : Tape n, ∏ _j : Fin n, (2:ℝ)/5 :=
        sum_le_univ_sum_of_nonneg fun _ => (prod_pos fun _ _ => by norm_num).le
      _ = _ := by
        rw [← Fintype.sum_pow (fun _ : Bool => (2:ℝ)/5)]
        norm_num [Fintype.sum_bool]
  constructor
  · have t := sum_filter_add_sum_filter_not (univ : Finset (Tape n))
      (fun x => votes false x < votes true x) (batch n true)
    rw [(batch_law n).2 true] at t
    have m := bound true (univ.filter fun x => ¬ votes false x < votes true x)
      (fun x hx => le_of_not_gt (mem_filter.mp hx).2)
    unfold above
    linarith
  · exact bound false _ (fun x hx => (mem_filter.mp hx).2.le)

/-- Any fixed finite DP multiplier and delta below one fail on a finite
batch of individually pure ln(4)-DP releases, even if only the mean is read. -/
theorem uncapped_averaging {E d : ℝ} (he : 1 ≤ E) (hd : d < 1) :
    ∃ n : ℕ, 0 < n ∧ E * (∑ x ∈ above n, batch n false x) + d <
      ∑ x ∈ above n, batch n true x := by
  have ep : 0 < E + 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hd) ep)
    (show (4:ℝ)/5 < 1 by norm_num)
  have t := (lt_div_iff₀ ep).mp
    (lt_of_le_of_lt (pow_le_pow_of_le_one (show 0 ≤ (4:ℝ)/5 by norm_num)
      (by norm_num) (Nat.le_succ k)) hk)
  obtain ⟨lo, hi⟩ := average_separation (k+1)
  refine ⟨k+1, Nat.succ_pos _, ?_⟩
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hi
    (zero_le_one.trans he)) (le_refl d)) (lt_of_lt_of_le ?_ lo)
  change ((4:ℝ)/5)^(k+1) * (E + 1) < 1 - d at t
  linarith only [t]

def majorityMass (n : ℕ) (b : Bool) : ℝ := ∑ x ∈ above n, batch n b x

def Defeat (n : ℕ) (E d : ℝ) : Prop :=
  E * majorityMass n false + d < majorityMass n true

theorem failure_at (n : ℕ) (E d : ℝ) (he : 0 ≤ E)
    (gap : E * ((4:ℝ)/5)^n + d < 1 - ((4:ℝ)/5)^n) :
    Defeat n E d :=
  lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (average_separation n).2 he)
    (le_refl d)) (lt_of_lt_of_le gap (average_separation n).1)

theorem average_witness (n : ℕ) (hn : n = 9) :
    Defeat n 4 (1/4) ∧
    moment 2 (batch 2) true = 169/16 ∧ (13:ℝ)/4 < 169/16 := by
  have gap : (4:ℝ) * ((4:ℝ)/5)^n + 1/4 < 1 - ((4:ℝ)/5)^n := by rw [hn]; norm_num
  exact ⟨failure_at n 4 (1/4) (by norm_num) gap,
    by rw [batch_moment]; norm_num, by norm_num⟩

/-- Exact necessity of identical laws at zero cost at order two. This
also detects an incorrectly masked dependency after erasure. -/
theorem zero_iff_equal (k : Kernel Y) (v : Valid k) (b : Bool) :
    moment 2 k b ≤ 1 ↔ ∀ y, k b y = k (!b) y := by
  let d := fun y => (k b y - k (!b) y)^2 / k (!b) y
  have nn (y : Y) : 0 ≤ d y := div_nonneg (sq_nonneg _) (v.1 _ _).le
  have point (y : Y) : d y = weight 2 k b y - 2 * k b y + k (!b) y := by
    have hy := (v.1 (!b) y).ne'
    unfold d weight
    rw [Real.rpow_two]
    field_simp
    ring
  have identity : ∑ y, d y = moment 2 k b - 1 := by
    simp only [point, sum_add_distrib, sum_sub_distrib, ← mul_sum, v.2, moment]
    ring
  constructor
  · intro h y
    have z : ∑ y, d y = 0 := le_antisymm (identity.le.trans (sub_nonpos.mpr h))
      (sum_nonneg fun j _ => nn j)
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp z y (mem_univ y)
    have hy := (v.1 (!b) y).ne'
    simpa [d, hy, sub_eq_zero] using e
  · intro h
    have z : ∑ y, d y = 0 := sum_eq_zero (fun y _ => by simp [d, h y])
    exact sub_nonpos.mp (identity.symm.trans z).le

/-- Whole-transcript sharpness in log units for both orientations. -/
theorem log_sharp (b : Bool) :
    renyi 2 ((run caps demo 2 start []).mass false) b = Real.log ((13:ℝ)/4) := by
  have e : moment 2 ((run caps demo 2 start []).mass false) b = (13:ℝ)/4 := by
    cases b
    · exact adaptive_witness.2.1
    · exact adaptive_witness.1
  norm_num [renyi, e]

/-- Local sharp converse. No local moment bound is assumed here. For every
affordable node, the residual inequality at horizon one is EQUIVALENT to
the price test, even if a different path leaves unused budget. -/
theorem local_iff (s : Ledger T) (h : List Y) (i : T) (b : Bool)
    (ok : Fits B s (π.quote s h)) (v : Valid (π.law s h i)) (hr : 0 < r i) :
    eval a i b (fun u => r i ^ (B i - u.paid i)) (run B π 1 s h) ≤ r i ^ (B i - s.paid i) ↔
    moment a (π.law s h i) b ≤ r i ^ price s (π.quote s h) i := by
  let u := commit s (π.quote s h)
  have vl (y : Y) : Valid ((run B π 0 u (y::h)).mass i) :=
    ⟨fun _ _ => one_pos, fun _ => by change (∑ _ : Unit, (1:ℝ)) = 1; simp⟩
  have e : B i - s.paid i = price s (π.quote s h) i + (B i - u.paid i) := by
    have fit := ok.2.2 i
    dsimp [u, commit]
    omega
  rw [released_node 0 s h ok, disintegrate _ _ _ _ _ _ v vl, e, pow_add]
  simp only [run, eval_leaf, ← sum_mul]
  exact ⟨fun g => le_of_mul_le_mul_right g (pow_pos hr _),
    fun g => mul_le_mul_of_nonneg_right g (pow_pos hr _).le⟩

/-- The distinguishing event uses only the released mean. -/
theorem above_iff_mean {n : ℕ} (hn : 0 < n) (x : Tape n) :
    x ∈ above n ↔ (1:ℝ)/2 < (votes true x : ℝ)/n := by
  have total : votes false x + votes true x = n := by
    unfold votes
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, (1 : ℕ) := by
        refine sum_congr rfl fun j _ => ?_
        cases hx : x j <;> simp
      _ = n := by simp
  simp only [above, mem_filter, mem_univ, true_and]
  rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hn), one_mul]
  norm_cast
  omega

/-- An unpadded private presence mask can leak before any RR draw. -/
def stopMass (gone : Finset Bool) : ℝ :=
  let s : Ledger Bool := ⟨fun _ => 0, gone, false⟩
  if (step (fun i => if i then 1 else 0) s ⟨∅, fun _ => 1⟩).sealed then 1 else 0

theorem private_stop_countermodel (E d : ℝ) (hd : d < 1) :
    E * stopMass {false} + d < stopMass ∅ := by
  change E * 0 + d < 1
  simpa using hd

end V6M28
end

#print axioms V6M28.abstain_iff
#print axioms V6M28.atomic_stop
#print axioms V6M28.reservation_iff
#print axioms V6M28.erasure_order
#print axioms V6M28.stale_countermodel
#print axioms V6M28.stopped_leaf
#print axioms V6M28.released_node
#print axioms V6M28.transcript_law
#print axioms V6M28.lifetime
#print axioms V6M28.erased_suffix
#print axioms V6M28.eval_leaf
#print axioms V6M28.disintegrate
#print axioms V6M28.residual_bound
#print axioms V6M28.adaptive_cap
#print axioms V6M28.individual_renyi
#print axioms V6M28.deleted_zero
#print axioms V6M28.rr_law
#print axioms V6M28.false_free_countermodel
#print axioms V6M28.demo_cert
#print axioms V6M28.demo_shape
#print axioms V6M28.demo_eval
#print axioms V6M28.adaptive_witness
#print axioms V6M28.tight_iff
#print axioms V6M28.batch_law
#print axioms V6M28.batch_moment
#print axioms V6M28.vote_mass
#print axioms V6M28.minority_bound
#print axioms V6M28.average_separation
#print axioms V6M28.uncapped_averaging
#print axioms V6M28.failure_at
#print axioms V6M28.average_witness
#print axioms V6M28.zero_iff_equal
#print axioms V6M28.log_sharp
#print axioms V6M28.local_iff
#print axioms V6M28.above_iff_mean
#print axioms V6M28.private_stop_countermodel
