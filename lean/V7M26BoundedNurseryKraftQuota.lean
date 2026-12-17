import Init

/-!
# Bounded Zone-U nursery and lifetime false births

Histories are newest first. A decision at h sees h, never the next edge.
Node mass is w h / base^|h|. Risk is represented by all rational upper
bounds on the increasing first-passage cylinder approximations. Neither a
last observation nor a last funded ticket is required. The finite machine
below instantiates this calculus on shared fair bits.
-/

set_option autoImplicit false
namespace Jubilee.V7M26

abbrev Hist := List Bool
abbrev Rule := Hist → Bool
abbrev Capital := Hist → Nat

structure Law where
  base : Nat
  pos : 0 < base
  w : Hist → Nat
  root : w [] = 1
  split : ∀ h, w (false :: h) + w (true :: h) = base * w h

def fair : Law := ⟨2, by decide, fun _ => 1, rfl, fun _ => rfl⟩

def Super (P : Law) (X : Capital) : Prop :=
  ∀ h, X (false :: h) * P.w (false :: h) + X (true :: h) * P.w (true :: h)
    ≤ P.base * (X h * P.w h)

def closed (stop : Rule) : Rule
  | [] => stop []
  | x :: h => closed stop h || stop (x :: h)

/-- A logical stopped process. No discarded record is kept in Zone U. -/
def stopped (X : Capital) (stop : Rule) : Capital
  | [] => X []
  | x :: h => if closed stop h then stopped X stop h else X (x :: h)

theorem open_capital (X : Capital) (stop : Rule) (h : Hist) (ho : closed stop h = false) :
    stopped X stop h = X h := by
  cases h with
  | nil => rfl
  | cons x h =>
    simp only [closed, Bool.or_eq_false_iff] at ho
    simp [stopped, ho.1]

theorem freeze_after_eviction (X : Capital) (stop : Rule) (h future : Hist)
    (he : closed stop h = true) :
    closed stop (future ++ h) = true ∧ stopped X stop (future ++ h) = stopped X stop h := by
  induction future with
  | nil => exact ⟨he, rfl⟩
  | cons x xs ih => simp [closed, stopped, ih.1, ih.2]

theorem eviction_stopping_preserves_supermartingale {P : Law} {X : Capital}
    (hx : Super P X) (stop : Rule) : Super P (stopped X stop) := by
  intro h
  cases he : closed stop h with
  | false => simpa only [stopped, he, Bool.false_eq_true, ↓reduceIte,
      open_capital X stop h he] using hx h
  | true =>
    simp only [stopped, he, ↓reduceIte]
    rw [← Nat.mul_add, P.split, Nat.mul_left_comm]
    exact Nat.le_refl _

/-- First passage by depth n, in units of the terminal probability grid. -/
def hits (P : Law) (r : Rule) : Nat → Hist → Nat
  | 0, h => if r h then P.w h else 0
  | n+1, h => if r h then P.w h * P.base^(n+1)
    else hits P r n (false :: h) + hits P r n (true :: h)

def LifetimeLE (P : Law) (r : Rule) (a b : Nat) : Prop :=
  ∀ n, b * hits P r n [] ≤ a * P.base^n

theorem hits_now (P : Law) (r : Rule) (h : Hist) (hr : r h = true) (n : Nat) :
    hits P r n h = P.w h * P.base^n := by
  cases n <;> simp [hits, hr]

theorem grid_split (P : Law) (h : Hist) (n : Nat) :
    P.w (false :: h) * P.base^n + P.w (true :: h) * P.base^n =
      P.w h * P.base^(n+1) := by
  rw [← Nat.add_mul, P.split, Nat.pow_succ]
  ac_rfl

theorem hits_expand (P : Law) (r : Rule) (n : Nat) (h : Hist) :
    hits P r n (false :: h) + hits P r n (true :: h) ≤ hits P r (n+1) h ∧
    hits P r (n+1) h ≤ P.w h * P.base^(n+1) := by
  have cap : ∀ k s, hits P r k s ≤ P.w s * P.base^k := by
    intro k
    induction k with
    | zero => intro s; cases e : r s <;> simp [hits, e]
    | succ k ih =>
      intro s
      rw [hits]
      split
      · exact Nat.le_refl _
      · rw [← grid_split]
        exact Nat.add_le_add (ih _) (ih _)
  refine ⟨?_, cap _ _⟩
  rw [hits]
  split
  · rw [← grid_split]
    exact Nat.add_le_add (cap _ _) (cap _ _)
  · exact Nat.le_refl _

theorem hits_increasing (P : Law) (r : Rule) (n : Nat) (h : Hist) :
    hits P r n h * P.base ≤ hits P r (n+1) h := by
  induction n generalizing h with
  | zero =>
    cases hr : r h <;> simp [hits, hr]
  | succ n ih =>
    cases hr : r h with
    | true => rw [hits_now P r h hr, hits_now P r h hr, Nat.pow_succ _ (n+1), Nat.mul_assoc]; exact Nat.le_refl _
    | false =>
      rw [hits, ite_eq_right (by simp [hr]), Nat.add_mul]
      exact Nat.le_trans (Nat.add_le_add (ih _) (ih _)) (hits_expand P r _ _).1

/-- A report may be suppressed or delayed while supported. No marginal
    error bound is assumed. The local conditional inequality suffices. -/
theorem first_passage {P : Law} {X : Capital} (hx : Super P X)
    (r : Rule) (a t : Nat) (gate : ∀ h, r h = true → t ≤ a * X h)
    (n : Nat) (h : Hist) :
    t * hits P r n h ≤ a * (X h * P.w h) * P.base^n := by
  induction n generalizing h with
  | zero =>
    cases hr : r h with
    | false => simp [hits, hr]
    | true =>
      simp only [hits, hr, ↓reduceIte, Nat.pow_zero, Nat.mul_one, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (gate h hr)
  | succ n ih =>
    cases hr : r h with
    | true =>
      rw [hits_now P r h hr, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (gate h hr))
    | false =>
      rw [hits, ite_eq_right (by simp [hr]), Nat.mul_add]
      apply Nat.le_trans (Nat.add_le_add (ih _) (ih _))
      rw [← Nat.add_mul, ← Nat.mul_add]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a (hx h)))
      rw [Nat.pow_succ]
      exact Nat.le_of_eq (by ac_rfl)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total f n + total g n = total (fun i => f i + g i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ← ih]; omega

theorem total_mono {f g : Nat → Nat} (p : ∀ i, f i ≤ g i) (n : Nat) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (p n)

theorem term_le_total (f : Nat → Nat) {i m : Nat} (hi : i < m) : f i ≤ total f m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [total]
    by_cases e : i = m
    · subst i; omega
    · have := ih (by omega); omega

/-- A finite observation tree needs only finitely many witness indices,
    even when the reporting event is the actual countable union. -/
theorem finite_cover (P : Law) (r : Rule) (birth : Nat → Rule)
    (cover : ∀ h, r h = true → ∃ i, birth i h = true) (n : Nat) (h : Hist) :
    ∃ k, ∀ m, k ≤ m → hits P r n h ≤ total (fun i => hits P (birth i) n h) m := by
  induction n generalizing h with
  | zero =>
    cases hr : r h with
    | false => exact ⟨0, fun _ _ => by simp [hits, hr]⟩
    | true =>
      obtain ⟨i, hi⟩ := cover h hr
      refine ⟨i+1, fun m hm => Nat.le_trans ?_ (term_le_total _ (i := i) hm)⟩
      simp [hits, hr, hi]
  | succ n ih =>
    cases hr : r h with
    | true =>
      obtain ⟨i, hi⟩ := cover h hr
      refine ⟨i+1, fun m hm => Nat.le_trans ?_ (term_le_total _ (i := i) hm)⟩
      simp [hits, hr, hi]
    | false =>
      obtain ⟨u, hu⟩ := ih (false :: h)
      obtain ⟨v, hv⟩ := ih (true :: h)
      refine ⟨max u v, fun m hm => ?_⟩
      rw [hits, ite_eq_right (by simp [hr])]
      apply Nat.le_trans (Nat.add_le_add (hu m (by omega)) (hv m (by omega)))
      rw [total_add]
      exact total_mono (fun i => (hits_expand P (birth i) n h).1) _

/-! ## Lifetime tickets

None means 0, 10, 110, ... . A precommitted last ticket j receives
the residual word of j ones. Expiry or a memory limit never shortens a code.
-/

abbrev Plan := Option Nat

def funded (p : Plan) (i : Nat) : Bool :=
  match p with
  | none => true
  | some j => decide (i ≤ j)

def bits (p : Plan) (i : Nat) := if p = some i then i else i+1

def reserve (p : Plan) (n bound : Nat) := if funded p n then bound else 0

def Priced (p : Plan) (f : Nat → Nat) (bound : Nat) : Prop :=
  ∀ i, if funded p i then 2^bits p i * f i ≤ bound else f i = 0

theorem reserve_step {p : Plan} {f : Nat → Nat} {b : Nat} (hf : Priced p f b) (i : Nat) :
    2^(i+1) * f i + reserve p (i+1) b ≤ 2 * reserve p i b := by
  have hi := hf i
  cases p with
  | none => simp [funded, reserve, bits] at hi ⊢; omega
  | some j =>
    by_cases e : j = i
    · subst j
      simp [funded, reserve, bits, show ¬ i+1 ≤ i by omega] at hi ⊢
      rw [Nat.pow_succ, Nat.mul_right_comm]
      omega
    · by_cases lt : i < j
      · simp [funded, reserve, bits, e, Nat.le_of_lt lt, show i+1 ≤ j from lt] at hi ⊢
        omega
      · simp [funded, reserve, show ¬ i ≤ j by omega,
          show ¬ i+1 ≤ j by omega] at hi ⊢
        simp [hi]

theorem kraft_with_remainder {p : Plan} {f : Nat → Nat} {b : Nat}
    (hf : Priced p f b) (n : Nat) :
    2^n * total f n + reserve p n b ≤ 2^n * b := by
  induction n with
  | zero => cases p <;> simp [total, reserve, funded]
  | succ n ih =>
    have step := reserve_step hf n
    rw [total, Nat.mul_add]
    rw [Nat.pow_succ, Nat.mul_right_comm (2^n) 2, Nat.mul_right_comm (2^n) 2 b,
        Nat.mul_right_comm (2^n) 2 (f n)]
    rw [Nat.pow_succ, Nat.mul_right_comm] at step
    omega

theorem kraft_quota {p : Plan} {f : Nat → Nat} {b : Nat}
    (hf : Priced p f b) (n : Nat) : total f n ≤ b := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos n)
  exact Nat.le_trans (Nat.le_add_right _ _) (kraft_with_remainder hf n)

theorem total_scale (b : Nat) (f : Nat → Nat) (n : Nat) :
    b * total f n = total (fun i => b * f i) n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Nat.mul_add, ih, total]

/-- These are slot certificates for false reports only. An unused or
    non-null coordinate can use constant one and the empty report. -/
structure Certificate (P : Law) (p : Plan) (a b : Nat) (birth : Nat → Rule) where
  X : Nat → Capital
  halt : Nat → Rule
  valid : ∀ i, Super P (X i)
  initial : ∀ i, X i [] = 1
  gate : ∀ i h, birth i h = true →
    funded p i = true ∧ b * 2^bits p i ≤ a * stopped (X i) (halt i) h

variable {P : Law} {p : Plan} {a b : Nat} {birth : Nat → Rule}

theorem priced_passages (cert : Certificate P p a b birth) (n : Nat) :
    Priced p (fun i => b * hits P (birth i) n []) (a * P.base^n) := by
  intro i
  have hx := eviction_stopping_preserves_supermartingale (cert.valid i) (cert.halt i)
  split
  · have ht := first_passage hx (birth i) a (b * 2^bits p i)
      (fun h hr => (cert.gate i h hr).2) n []
    rw [stopped, cert.initial, P.root, Nat.one_mul, Nat.mul_one,
        Nat.mul_comm b, Nat.mul_assoc] at ht
    exact ht
  · rename_i hi
    have empty : ∀ k h, hits P (birth i) k h = 0 := by
      intro k
      induction k with
      | zero =>
        intro h
        exact ite_eq_right (fun hr => hi (cert.gate i h hr).1)
      | succ k ih =>
        intro h
        rw [hits, ite_eq_right (fun hr => hi (cert.gate i h hr).1), ih, ih]
    simp [empty]

theorem summed_lifetime_mass (cert : Certificate P p a b birth) (m n : Nat) :
    b * total (fun i => hits P (birth i) n []) m ≤ a * P.base^n := by
  rw [total_scale]
  exact kraft_quota (priced_passages cert n) m

theorem covered_birth_fwer (cert : Certificate P p a b birth) (r : Rule)
    (cover : ∀ h, r h = true → ∃ i, birth i h = true) : LifetimeLE P r a b := by
  intro n
  obtain ⟨m, hm⟩ := finite_cover P r birth cover n []
  exact Nat.le_trans (Nat.mul_le_mul_left b (hm m (Nat.le_refl _))) (summed_lifetime_mass cert m n)

noncomputable def anyBirth (r : Nat → Rule) : Rule := by
  classical
  exact fun h => decide (∃ i, r i h = true)

theorem countable_birth_fwer_le_alpha (cert : Certificate P p a b birth) :
    LifetimeLE P (anyBirth birth) a b := by
  apply covered_birth_fwer cert
  intro h hr
  simpa [anyBirth] using hr

/-! ## Finite machine

The root fixes the pricing plan before observation. limit is the id-space
ceiling (no wrap), top is the largest representable balance. D_serve is
external. A cell contains only its paid id and its current capital.
-/

structure Config where
  cap : Nat
  limit : Nat
  top : Nat
  plan : Plan
  num : Nat
  den : Nat
  room : 1 ≤ top
  level : 0 < num ∧ num < den

abbrev Cell := Nat × Nat

structure State where
  used : Nat
  zone : List Cell
  serve : List Nat
  deriving DecidableEq

def empty : State := ⟨0, [], []⟩

def Bounded (c : Config) (s : State) : Prop :=
  s.used ≤ c.limit ∧ s.zone.length ≤ c.cap ∧
    ∀ z ∈ s.zone, z.1 < s.used ∧ z.2 ≤ c.top

def read (i : Nat) : List Cell → Nat
  | [] => 0
  | z :: zs => if z.1 = i then z.2 else read i zs

def eraseId (i : Nat) (zs : List Cell) := zs.filter (fun z => decide (z.1 ≠ i))

/-- A skipped trial is flat. An unrepresentable win forfeits capital. -/
def wager (top w : Nat) (pick : Option Bool) (x : Bool) : Nat :=
  match pick with
  | none => w
  | some y => if x = y ∧ 2*w ≤ top then 2*w else 0

def scored (c : Config) (pick : Nat → Option Bool) (x : Bool) (zs : List Cell) :=
  zs.map (fun z => (z.1, wager c.top z.2 (pick z.1) x))

theorem wager_fair (top w : Nat) (pick : Option Bool) :
    wager top w pick false + wager top w pick true ≤ 2*w := by
  cases pick with
  | none => simp [wager]; omega
  | some y => cases y <;> simp [wager] <;> split <;> omega

theorem read_scored (c : Config) (pick : Nat → Option Bool) (x : Bool) (i : Nat)
    (zs : List Cell) :
    read i (scored c pick x zs) = wager c.top (read i zs) (pick i) x := by
  induction zs with
  | nil => cases pick i <;> simp [read, scored, wager]
  | cons z zs ih =>
    by_cases e : z.1 = i
    · simp [scored, read, e]
    · simp [scored, read, e] at ih ⊢
      exact ih

theorem read_erased (j i : Nat) (zs : List Cell) :
    read i (eraseId j zs) = if i = j then 0 else read i zs := by
  induction zs with
  | nil => simp [eraseId, read]
  | cons z zs ih =>
    simp only [eraseId, List.filter_cons, decide_eq_true_eq] at ih ⊢
    by_cases ej : z.1 = j <;> by_cases ei : z.1 = i <;>
      simp_all [read]

theorem read_unissued {c : Config} {s : State} (hs : Bounded c s) {i : Nat}
    (hi : s.used ≤ i) : read i s.zone = 0 := by
  suffices hz : ∀ zs : List Cell, (∀ z ∈ zs, z.1 < i) → read i zs = 0 from
    hz _ (fun z hm => Nat.lt_of_lt_of_le (hs.2.2 z hm).1 hi)
  intro zs
  induction zs with
  | nil => intro _; rfl
  | cons z zs ih =>
    intro hall
    have := hall z (by simp)
    rw [read, ite_eq_right (by omega)]
    exact ih fun y hy => hall y (by simp [hy])

inductive Cmd where
  | spawn
  | evict (id : Nat)
  | play (pick : Nat → Option Bool)
  | publish (id : Nat)

def available (c : Config) (s : State) :=
  decide (s.used < c.limit ∧ s.zone.length < c.cap) && funded c.plan s.used

def qualifies (c : Config) (s : State) (i : Nat) :=
  funded c.plan i && decide (i < s.used ∧ 0 < read i s.zone ∧
    c.den * 2^bits c.plan i ≤ c.num * read i s.zone)

def emission (c : Config) (s : State) : Cmd → Option Nat
  | .publish i => if qualifies c s i then some i else none
  | _ => none

def step (c : Config) (s : State) (cmd : Cmd) (x : Bool) : State :=
  match cmd with
  | .spawn => if available c s then ⟨s.used+1, (s.used,1) :: s.zone, s.serve⟩ else s
  | .evict i => { s with zone := eraseId i s.zone }
  | .play pick => { s with zone := scored c pick x s.zone }
  | .publish i => if qualifies c s i then ⟨s.used, eraseId i s.zone, i :: s.serve⟩ else s

theorem fresh_ticket (c : Config) (s : State) (cmd : Cmd) (x : Bool) :
    (step c s cmd x).used = s.used + (if available c s then
      match cmd with | .spawn => 1 | _ => 0 else 0) := by
  cases cmd <;> simp [step] <;> split <;> simp_all

theorem issuance_monotone (c : Config) (s : State) (cmd : Cmd) (x : Bool) :
    s.used ≤ (step c s cmd x).used := by
  rw [fresh_ticket]; exact Nat.le_add_right _ _

theorem publication_exact (c : Config) (s : State) (cmd : Cmd) (x : Bool) :
    (step c s cmd x).serve = (emission c s cmd).toList ++ s.serve := by
  cases cmd with
  | publish i => cases e : qualifies c s i <;> simp [step, emission, e]
  | spawn => cases e : available c s <;> simp [step, emission, e]
  | _ => rfl

theorem bounded_step {c : Config} {s : State} (hs : Bounded c s) (cmd : Cmd) (x : Bool) :
    Bounded c (step c s cmd x) := by
  obtain ⟨hu, hz, hall⟩ := hs
  have drop : ∀ (i : Nat) (out : List Nat), Bounded c ⟨s.used, eraseId i s.zone, out⟩ :=
    fun i _ => ⟨hu, Nat.le_trans (List.length_filter_le _ _) hz,
      fun z h => hall z (List.mem_filter.mp h).1⟩
  cases cmd with
  | spawn =>
    rw [step]
    split
    · rename_i ok
      simp [available] at ok
      refine ⟨ok.1.1, ok.1.2, ?_⟩
      intro z hm
      rcases List.mem_cons.mp hm with e | h
      · subst z; exact ⟨Nat.lt_succ_self _, c.room⟩
      · exact ⟨Nat.lt_succ_of_lt (hall z h).1, (hall z h).2⟩
    · exact ⟨hu, hz, hall⟩
  | evict i => exact drop _ _
  | publish i =>
    rw [step]
    split
    · exact drop _ _
    · exact ⟨hu, hz, hall⟩
  | play pick =>
    refine ⟨hu, by simpa [step, scored] using hz, ?_⟩
    intro z hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    refine ⟨(hall y hy).1, ?_⟩
    have h := (hall y hy).2
    change wager c.top y.2 (pick y.1) x ≤ c.top
    cases pick y.1 with
    | none => exact h
    | some b => rw [wager]; split <;> omega

abbrev Policy := Hist → Cmd

def run (c : Config) (policy : Policy) : Hist → State
  | [] => empty
  | x :: h => step c (run c policy h) (policy h) x

def receipt (c : Config) (policy : Policy) (h : Hist) :=
  emission c (run c policy h) (policy h)

def outputs (c : Config) (policy : Policy) : Hist → List Nat
  | [] => []
  | _ :: h => (receipt c policy h).toList ++ outputs c policy h

/-- Exact equality of the external serving list to successful publications
    only, including the empty-publication case, on every observation prefix. -/
theorem nursery_bounded_zone_u_zero_serve_bleed (c : Config) (policy : Policy) (h : Hist) :
    Bounded c (run c policy h) ∧ (run c policy h).serve = outputs c policy h := by
  induction h with
  | nil => simp [Bounded, run, empty, outputs]
  | cons x h ih =>
    rw [run]
    refine ⟨bounded_step ih.1 _ _, ?_⟩
    rw [publication_exact, ih.2]
    rfl

/-- Before issue the virtual account waits at one. A missing paid id is
    worth zero forever. Only the bounded live cells need to be stored. -/
def value (i : Nat) (s : State) := if s.used ≤ i then 1 else read i s.zone

theorem drop_value (s : State) (i j : Nat) (out : List Nat) :
    value i ⟨s.used, eraseId j s.zone, out⟩ ≤ value i s := by
  simp only [value, read_erased]
  split
  · exact Nat.le_refl _
  · split <;> omega

theorem local_super (c : Config) (s : State) (i : Nat) (cmd : Cmd) :
    value i (step c s cmd false) + value i (step c s cmd true) ≤ 2 * value i s := by
  cases cmd with
  | spawn =>
    simp only [step]
    split
    · simp only [value, read]
      by_cases h : s.used+1 ≤ i
      · simp [h, show s.used ≤ i by omega]
      · by_cases e : s.used = i
        · simp [e]
        · simp [h, e, show ¬ s.used ≤ i by omega]; omega
    · omega
  | play pick =>
    simp only [step, value, read_scored]
    split
    · decide
    · exact wager_fair _ _ _
  | evict j =>
    have he := drop_value s i j s.serve
    simp only [step]
    omega
  | publish j =>
    have he := drop_value s i j (j :: s.serve)
    simp only [step]
    split <;> omega

def account (c : Config) (policy : Policy) (i : Nat) : Capital := fun h => value i (run c policy h)

theorem account_super (c : Config) (policy : Policy) (i : Nat) :
    Super fair (account c policy i) := by
  intro h
  simpa only [fair, account, Nat.mul_one, run] using local_super c (run c policy h) i (policy h)

def eviction (c : Config) (policy : Policy) (i : Nat) : Rule := fun h =>
  match policy h with
  | .evict j => decide (i = j ∧ i < (run c policy h).used)
  | _ => false

theorem eviction_zero (c : Config) (policy : Policy) (i : Nat) (h : Hist) (x : Bool)
    (he : eviction c policy i h = true) : account c policy i (x :: h) = 0 := by
  unfold eviction at he
  cases e : policy h <;> simp [e] at he
  obtain ⟨rfl, hi⟩ := he
  simp [account, run, e, step, value, read_erased, Nat.not_le_of_lt hi]

theorem no_revival {X : Capital} (hx : Super fair X) (h : Hist) (x : Bool)
    (hz : X h = 0) : X (x :: h) = 0 := by
  have hh := hx h
  simp [fair, hz] at hh
  cases x <;> simp [hh]

theorem closed_child_zero (c : Config) (policy : Policy) (i : Nat) (h : Hist) (x : Bool)
    (he : closed (eviction c policy i) h = true) : account c policy i (x :: h) = 0 := by
  induction h generalizing x with
  | nil => exact eviction_zero c policy i [] x he
  | cons y h ih =>
    rw [closed, Bool.or_eq_true] at he
    rcases he with earlier | now
    · exact no_revival (account_super c policy i) _ x (ih y earlier)
    · exact eviction_zero c policy i _ x now

theorem stopped_dominates (c : Config) (policy : Policy) (i : Nat) (h : Hist) :
    account c policy i h ≤ stopped (account c policy i) (eviction c policy i) h := by
  cases h with
  | nil => exact Nat.le_refl _
  | cons x h =>
    rw [stopped]
    split
    · rename_i he
      rw [closed_child_zero c policy i h x he]
      exact Nat.zero_le _
    · exact Nat.le_refl _

def reports (c : Config) (policy : Policy) (i : Nat) : Rule := fun h =>
  decide (receipt c policy h = some i)

def machine_certificate (c : Config) (policy : Policy) :
    Certificate fair c.plan c.num c.den (reports c policy) where
  X := account c policy
  halt := eviction c policy
  valid := account_super c policy
  initial := fun _ => rfl
  gate := by
    intro i h hr
    simp [reports, receipt] at hr
    cases e : policy h <;> simp [e, emission] at hr
    obtain ⟨hq, rfl⟩ := hr
    simp [qualifies] at hq
    obtain ⟨hf, hi, _, hprice⟩ := hq
    refine ⟨hf, Nat.le_trans ?_ (Nat.mul_le_mul_left _ (stopped_dominates c policy _ h))⟩
    simpa [account, value, Nat.not_le_of_lt hi] using hprice

theorem bounded_nursery_fwer (c : Config) (policy : Policy) :
    LifetimeLE fair (fun h => (receipt c policy h).isSome) c.num c.den := by
  apply covered_birth_fwer (machine_certificate c policy)
  intro h hh
  cases e : receipt c policy h with
  | none => simp [e] at hh
  | some i => exact ⟨i, by simp [reports, e]⟩

/-! ## Sharpness for the infinite code

Ticket i bets on i+2 ones followed by a zero. These disjoint first
crossings occupy all but one continuation of the two-one cylinder at
each finite depth. The limit is specified by rational separation.
-/

def allIn (pick : Nat → Bool) : Capital
  | [] => 1
  | x :: h => if x = pick h.length then 2 * allIn pick h else 0

theorem allIn_super (pick : Nat → Bool) : Super fair (allIn pick) := by
  intro h
  cases e : pick h.length <;> simp [fair, allIn, e]

def target (i t : Nat) := decide (t < i+2)
def jackpot (i : Nat) : Rule := fun h =>
  decide (4 * 2^bits none i ≤ allIn (target i) h)

def never : Rule := fun _ => false

theorem no_stop (X : Capital) (h : Hist) : stopped X never h = X h := by
  apply open_capital
  induction h with
  | nil => rfl
  | cons x h ih => simp only [closed, ih, Bool.false_or]; rfl

def jackpot_cert : Certificate fair none 1 4 jackpot where
  X i := allIn (target i)
  halt _ := never
  initial _ := rfl
  valid i := allIn_super _
  gate i h hr := by
    refine ⟨rfl, ?_⟩
    rw [no_stop, Nat.one_mul]
    exact of_decide_eq_true hr

theorem on_path (i t : Nat) (ht : t ≤ i+2) :
    allIn (target i) (List.replicate t true) = 2^t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ, allIn, List.length_replicate, ih (by omega), Nat.pow_succ]
    simp [target, show t < i+2 from ht, Nat.mul_comm]

theorem tail_payment (i : Nat) :
    anyBirth jackpot (false :: List.replicate (i+2) true) = true := by
  simp only [anyBirth, decide_eq_true_eq]
  refine ⟨i, ?_⟩
  rw [jackpot, decide_eq_true_eq, allIn, List.length_replicate, on_path i _ (Nat.le_refl _)]
  simp [target, bits, Nat.pow_succ]
  omega

theorem tail_lower (n k : Nat) :
    2^n ≤ hits fair (anyBirth jackpot) n (List.replicate (k+2) true) + 1 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have he := (hits_expand fair (anyBirth jackpot) n (List.replicate (k+2) true)).1
    rw [hits_now _ _ _ (tail_payment k)] at he
    have more := ih (k+1)
    rw [List.replicate_succ] at more
    change 2^n ≤ hits fair (anyBirth jackpot) n (true :: List.replicate (k+2) true) + 1 at more
    change 1 * 2^n + _ ≤ _ at he
    rw [Nat.pow_succ]
    omega

theorem countable_lower (n : Nat) :
    2^n ≤ hits fair (anyBirth jackpot) (n+2) [] + 1 := by
  have h := tail_lower n 0
  change 2^n ≤ hits fair (anyBirth jackpot) n [true, true] + 1 at h
  have h1 := (hits_expand fair (anyBirth jackpot) n [true]).1
  have h2 := (hits_expand fair (anyBirth jackpot) (n+1) []).1
  change 2^n ≤ hits fair (anyBirth jackpot) (n+1+1) [] + 1
  omega

theorem power_gap (n : Nat) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem countable_upper_eq_lower (u v : Nat) :
    LifetimeLE fair (anyBirth jackpot) u v ↔ v ≤ 4*u := by
  constructor
  · intro level
    have h := level (v+2)
    change v * _ ≤ u * 2^(v+2) at h
    have lo := Nat.mul_le_mul_left v (countable_lower v)
    rw [Nat.mul_add, Nat.mul_one] at lo
    rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_comm u (2^2), show 2^2 = 4 by rfl] at h
    apply Nat.le_of_not_gt
    intro bad
    have bigger := Nat.mul_le_mul_right (2^v) (show 4*u+1 ≤ v by omega)
    rw [Nat.add_mul, Nat.one_mul] at bigger
    have := power_gap v
    omega
  · intro le n
    have h := countable_birth_fwer_le_alpha jackpot_cert n
    rw [Nat.one_mul] at h
    apply Nat.le_trans (Nat.mul_le_mul_right _ le)
    rw [Nat.mul_comm 4 u, Nat.mul_assoc]
    exact Nat.mul_le_mul_left u h

/-! ## Finite realizations and the cost of recycling a ticket -/

def four : Config := ⟨4, 8, 32, some 3, 1, 4, by decide, by decide⟩

def forecast (t i : Nat) : Option Bool :=
  if t < 2 then some true
  else if t < 2 + bits four.plan i then some (decide (i > t-2))
  else none

def winner : Hist → Nat
  | x :: y :: z :: _ => if !z then 0 else if !y then 1 else if !x then 2 else 3
  | _ => 0

def fourPolicy (h : Hist) : Cmd :=
  if h.length < 4 then .spawn
  else if h.length < 9 then .play (forecast (h.length-4))
  else .publish (winner h)

def fourEvent : Rule := fun h => (receipt four fourPolicy h).isSome

theorem capacity_four_witness :
    (run four fourPolicy [false,false,false,false]).zone = [(3,1),(2,1),(1,1),(0,1)] ∧
    (run four fourPolicy [false,false,false,false]).serve = [] ∧
    (run four fourPolicy [true,true,true,true,true,true,false,false,false,false]).serve = [3] ∧
    (run four fourPolicy [true,true,true,true,true,true,false,false,false,false]).zone =
      [(2,0),(1,0),(0,0)] := by decide

/-- All four disjoint cylinders are realized in a bounded nursery.
    The first four fair bits are ignored during launch. -/
theorem kraft_quota_tight_witness :
    LifetimeLE fair fourEvent 1 4 ∧ hits fair fourEvent 9 [] = 128 ∧
    4 * hits fair fourEvent 9 [] = 2^9 := by
  have count : hits fair fourEvent 9 [] = 128 := by decide
  exact ⟨bounded_nursery_fwer four fourPolicy, count, by rw [count]⟩

def early : Rule := fun h => decide (h = [true])
def up : Capital := allIn (fun _ => true)
def cross4 (X : Capital) : Rule := fun h => decide (4 ≤ X h)

theorem eviction_safety_witness :
    Super fair (stopped up early) ∧ stopped up early [false,true] = 2 ∧
    up [false,true] = 0 ∧ hits fair (cross4 up) 3 [] = 2 ∧
    hits fair (cross4 (stopped up early)) 3 [] = 0 := by
  exact ⟨eviction_stopping_preserves_supermartingale (allIn_super _) early, by decide⟩

def churn : Config := ⟨1, 4, 32, none, 1, 4, by decide, by decide⟩
def churnPolicy (h : Hist) : Cmd :=
  match h.length with
  | 0 | 1 | 5 => .spawn
  | 3 => .publish 0
  | 4 => .evict 0
  | 9 | 10 => .publish 1
  | _ => .play (fun _ => some true)

theorem fresh_retry_witness :
    (run churn churnPolicy (List.replicate 4 true)) = ⟨1, [(0,2)], []⟩ ∧
    (run churn churnPolicy (List.replicate 6 true)) = ⟨2, [(1,1)], []⟩ ∧
    (run churn churnPolicy (List.replicate 10 true)) = ⟨2, [(1,8)], []⟩ ∧
    (run churn churnPolicy (List.replicate 11 true)) = ⟨2, [(1,8)], []⟩ := by decide

/-- Two disjoint time windows, the same template and one physical slot.
    Individually each test is fair. Reissuing the terminal word costs 7/16. -/
def later : Capital
  | [] => 1
  | x :: h => if h.length < 2 then 1 else if x then 2 * later h else 0

theorem later_super : Super fair later := by
  intro h
  simp only [fair, later, Nat.mul_one]
  split
  · rename_i hh
    have eq : later h = 1 := by
      cases h with
      | nil => rfl
      | cons x xs => rw [later, ite_eq_left (by simp at hh; omega)]
    rw [eq]; decide
  · simp

def retry : Rule := fun h => cross4 up h || cross4 later h

theorem retry_obstruction :
    Super fair up ∧ Super fair later ∧
    hits fair (cross4 up) 4 [] = 4 ∧ hits fair (cross4 later) 4 [] = 4 ∧
    hits fair retry 4 [] = 7 ∧ ¬ LifetimeLE fair retry 1 4 := by
  refine ⟨allIn_super _, later_super, by decide, by decide, by decide, ?_⟩
  intro h
  exact absurd (h 4) (by decide)

theorem hindsight_obstruction :
    ¬ Super fair (fun h => max 1 (up h)) := by
  intro hx
  exact absurd (hx []) (by decide)


/-! ## Representation and replay invariants -/

def ids (s : State) := s.zone.map Prod.fst

theorem unique_live_step {c : Config} {s : State} (hs : Bounded c s)
    (hu : (ids s).Nodup) (cmd : Cmd) (x : Bool) : (ids (step c s cmd x)).Nodup := by
  have hd : ∀ j, ((eraseId j s.zone).map Prod.fst).Nodup := by
    intro j
    exact List.Nodup.sublist (List.filter_sublist.map _) hu
  cases cmd with
  | evict i => exact hd i
  | publish i =>
    rw [step]
    split
    · exact hd i
    · exact hu
  | spawn =>
    rw [step]
    split
    · apply List.nodup_cons.mpr
      refine ⟨?_, hu⟩
      intro bad
      obtain ⟨z, hz, he⟩ := List.mem_map.mp bad
      have := (hs.2.2 z hz).1
      omega
    · exact hu
  | play pick =>
    simp only [ids, step, scored, List.map_map]
    exact hu

theorem unique_live (c : Config) (policy : Policy) (h : Hist) :
    (ids (run c policy h)).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons x h ih =>
    exact unique_live_step (nursery_bounded_zone_u_zero_serve_bleed c policy h).1 ih _ _

/-- A fixed wager ticket. A missing outcome forfeits a wager, and has
    no effect on tickets that skipped the observation. -/
structure Trial where
  ordinal : Nat
  pick : Option Bool
  bit : Bool

def action (top : Nat) (cut : Nat → Bool) (t : Trial) (w : Nat) :=
  if cut t.ordinal && t.pick.isSome then 0 else wager top w t.pick t.bit

def replay (top : Nat) (cut : Nat → Bool) : List Trial → Nat
  | [] => 1
  | t :: ts => action top cut t (replay top cut ts)

def affected (cut : Nat → Bool) (ts : List Trial) :=
  ts.any (fun t => cut t.ordinal && t.pick.isSome)

theorem wager_zero (top : Nat) (p : Option Bool) (x : Bool) : wager top 0 p x = 0 := by
  cases p <;> simp [wager]

theorem hot_eq_cold (top : Nat) (cut : Nat → Bool) (ts : List Trial) :
    (if affected cut ts then 0 else replay top (fun _ => false) ts) = replay top cut ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [replay, replay, ← ih]
    have hc : affected cut (t :: ts) =
        ((cut t.ordinal && t.pick.isSome) || affected cut ts) := by
      simp only [affected, List.any_cons]
    rw [hc]
    cases e : cut t.ordinal && t.pick.isSome <;> cases f : affected cut ts <;>
      simp only [action, Bool.false_and, Bool.false_eq_true, ↓reduceIte, e, Bool.false_or,
        Bool.true_or, wager_zero]

theorem action_comm (top w : Nat) (cut : Nat → Bool) (t u : Trial) :
    action top cut t (action top cut u w) = action top cut u (action top cut t w) := by
  have form : ∀ v, (∀ z, action top cut v z = z) ∨
      (∀ z, action top cut v z = 0) ∨
      (∀ z, action top cut v z = if 2*z ≤ top then 2*z else 0) := by
    intro v
    cases hp : v.pick with
    | none => exact Or.inl (fun z => by simp [action, hp, wager])
    | some y =>
      by_cases e : cut v.ordinal = false ∧ v.bit = y
      · exact Or.inr (Or.inr (fun z => by simp [action, hp, wager, e.1, e.2]))
      · right; left; intro z
        cases hc : cut v.ordinal
        · have ne : v.bit ≠ y := fun eq => e ⟨hc, eq⟩
          simp [action, hp, wager, hc, ne]
        · simp [action, hp, hc]
  rcases form t with ht | ht | ht <;> rcases form u with hu | hu | hu <;>
    simp only [ht, hu] <;> simp

theorem wager_order_invariance (top : Nat) (cut : Nat → Bool) {ts us : List Trial}
    (perm : ts.Perm us) : replay top cut ts = replay top cut us := by
  induction perm with
  | nil => rfl
  | cons x _ ih => rw [replay, replay, ih]
  | swap => simp only [replay]; exact action_comm _ _ _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem replay_obstruction :
    let win : Trial := ⟨1, some true, true⟩
    let loss : Trial := ⟨2, some true, false⟩
    let eraseLoss := fun i => decide (i = 2)
    replay 8 (fun _ => false) [win, loss] = 0 ∧ replay 8 (fun _ => false) [win] = 2 ∧
    replay 8 eraseLoss [win, loss] = 0 := by decide

end Jubilee.V7M26

#print axioms Jubilee.V7M26.open_capital
#print axioms Jubilee.V7M26.freeze_after_eviction
#print axioms Jubilee.V7M26.eviction_stopping_preserves_supermartingale
#print axioms Jubilee.V7M26.hits_now
#print axioms Jubilee.V7M26.grid_split
#print axioms Jubilee.V7M26.hits_expand
#print axioms Jubilee.V7M26.hits_increasing
#print axioms Jubilee.V7M26.first_passage
#print axioms Jubilee.V7M26.total_add
#print axioms Jubilee.V7M26.total_mono
#print axioms Jubilee.V7M26.term_le_total
#print axioms Jubilee.V7M26.finite_cover
#print axioms Jubilee.V7M26.reserve_step
#print axioms Jubilee.V7M26.kraft_with_remainder
#print axioms Jubilee.V7M26.kraft_quota
#print axioms Jubilee.V7M26.total_scale
#print axioms Jubilee.V7M26.priced_passages
#print axioms Jubilee.V7M26.summed_lifetime_mass
#print axioms Jubilee.V7M26.covered_birth_fwer
#print axioms Jubilee.V7M26.countable_birth_fwer_le_alpha
#print axioms Jubilee.V7M26.wager_fair
#print axioms Jubilee.V7M26.read_scored
#print axioms Jubilee.V7M26.read_erased
#print axioms Jubilee.V7M26.read_unissued
#print axioms Jubilee.V7M26.fresh_ticket
#print axioms Jubilee.V7M26.issuance_monotone
#print axioms Jubilee.V7M26.publication_exact
#print axioms Jubilee.V7M26.bounded_step
#print axioms Jubilee.V7M26.nursery_bounded_zone_u_zero_serve_bleed
#print axioms Jubilee.V7M26.drop_value
#print axioms Jubilee.V7M26.local_super
#print axioms Jubilee.V7M26.account_super
#print axioms Jubilee.V7M26.eviction_zero
#print axioms Jubilee.V7M26.no_revival
#print axioms Jubilee.V7M26.closed_child_zero
#print axioms Jubilee.V7M26.stopped_dominates
#print axioms Jubilee.V7M26.bounded_nursery_fwer
#print axioms Jubilee.V7M26.allIn_super
#print axioms Jubilee.V7M26.no_stop
#print axioms Jubilee.V7M26.on_path
#print axioms Jubilee.V7M26.tail_payment
#print axioms Jubilee.V7M26.tail_lower
#print axioms Jubilee.V7M26.countable_lower
#print axioms Jubilee.V7M26.power_gap
#print axioms Jubilee.V7M26.countable_upper_eq_lower
#print axioms Jubilee.V7M26.capacity_four_witness
#print axioms Jubilee.V7M26.kraft_quota_tight_witness
#print axioms Jubilee.V7M26.eviction_safety_witness
#print axioms Jubilee.V7M26.fresh_retry_witness
#print axioms Jubilee.V7M26.later_super
#print axioms Jubilee.V7M26.retry_obstruction
#print axioms Jubilee.V7M26.hindsight_obstruction
#print axioms Jubilee.V7M26.unique_live_step
#print axioms Jubilee.V7M26.unique_live
#print axioms Jubilee.V7M26.wager_zero
#print axioms Jubilee.V7M26.hot_eq_cold
#print axioms Jubilee.V7M26.action_comm
#print axioms Jubilee.V7M26.wager_order_invariance
#print axioms Jubilee.V7M26.replay_obstruction
