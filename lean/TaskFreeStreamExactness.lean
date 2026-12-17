import Init

/- V3-A07. [PROVED-LEAN] All theorems below are about the definitions and
   hypotheses in this file. The runtime refinement is a separate obligation. -/
namespace TaskFree

structure Event where
  tick : Nat
  u : Int
  v : Int
  a : Int
  b : Int
  label : Option Nat
deriving DecidableEq

def sq (x : Int) := x.natAbs * x.natAbs
def dist (x y : Event) :=
  256 * (sq (x.u - y.u) + sq (x.v - y.v)) + sq (x.a - y.a) + sq (x.b - y.b)

-- Chronological order breaks ties.
def nearest (x : Event) : List Event → Option Event
  | [] => none
  | h :: t => match nearest x t with
    | none => some h
    | some b => if dist x h ≤ dist x b then some h else some b

theorem nearest_spec (x : Event) (xs : List Event) (a : Event)
    (h : nearest x xs = some a) :
    a ∈ xs ∧ ∀ b ∈ xs, dist x a ≤ dist x b := by
  induction xs generalizing a with
  | nil => simp [nearest] at h
  | cons y ys ih =>
    cases g : nearest x ys with
    | none =>
      have hz : ys = [] := by
        cases ys with
        | nil => rfl
        | cons w ws =>
          rw [nearest] at g
          split at g
          · contradiction
          · split at g <;> contradiction
      subst ys
      simp [nearest] at h
      subst a
      simp
    | some c =>
      obtain ⟨hc, hm⟩ := ih c g
      simp only [nearest, g] at h
      split at h
      · rename_i hy
        cases h
        refine ⟨by simp, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | ht
        · exact Nat.le_refl _
        · exact Nat.le_trans hy (hm b ht)
      · rename_i hy
        cases h
        refine ⟨List.mem_cons_of_mem _ hc, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | ht
        · omega
        · exact hm b ht

-- Reuse the old minimizer among persistent anchors. Any new competitors
-- must still be compared. Lexicographic costs below include the timestamp.
def beats (x a b : Event) : Prop :=
  dist x a < dist x b ∨ (dist x a = dist x b ∧ a.tick ≤ b.tick)

theorem reuse_winner (x a : Event) (old new : List Event)
    (stays : a ∈ new) (prev : ∀ b ∈ old, beats x a b)
    (extra : ∀ b ∈ new, b ∉ old → beats x a b) :
    a ∈ new ∧ ∀ b ∈ new, beats x a b := by
  refine ⟨stays, ?_⟩
  intro b hb
  by_cases h : b ∈ old
  · exact prev b h
  · exact extra b hb h

structure Meter where
  j : Nat := 0
  power : Nat := 0
deriving DecidableEq

def price (j : Nat) := 20*j*(j+1)
def bet (m : Meter) (novel : Bool) : Meter × Bool :=
  if !novel then (⟨m.j,0⟩,false)
  else if m.power = 0 then (⟨m.j+1,1⟩,false)
  else if price m.j ≤ m.power*16 then (⟨m.j,0⟩,true)
  else (⟨m.j,m.power*16⟩,false)

theorem price_crossing (m : Meter) :
    (bet m true).2 = true ↔ m.power ≠ 0 ∧ price m.j ≤ m.power*16 := by
  simp only [bet, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> rename_i hz
  · simp [hz]
  · split <;> rename_i hp <;> simp [hz, hp]

-- Conditional surprise probability p/d with 16 p ≤ d. Scale clears denominators.
theorem conditional_bet (p d w : Nat) (h : 16*p ≤ d) :
    p*(w*16) + (d-p)*0 ≤ d*w := by
  rw [Nat.mul_zero, Nat.add_zero, Nat.mul_comm w, ← Nat.mul_assoc, Nat.mul_comm p]
  exact Nat.mul_le_mul_right _ h

structure Policy where
  limit : Nat
  radius2 : Nat

structure Control where
  bank : List Event := []
  meter : Meter := {}
deriving DecidableEq

def update (p : Policy) (c : Control) (x : Event) : Control × Option Nat :=
  match nearest x c.bank with
  | none => (⟨[x],{}⟩, some x.tick)
  | some z =>
    if dist x z ≤ p.radius2 then
      (⟨c.bank,⟨c.meter.j,0⟩⟩, some z.tick)
    else
      let m := bet c.meter (decide (c.bank.length < p.limit))
      if m.2 then (⟨c.bank ++ [x],m.1⟩,some x.tick) else (⟨c.bank,m.1⟩,none)

structure State where
  ctrl : Control := {}
  posts : List (Nat × Event) := []
deriving DecidableEq

def ingest (p : Policy) (s : State) (e : Event) : State :=
  let r := update p s.ctrl e
  ⟨r.1, match r.2 with
    | none => s.posts
    | some i => s.posts ++ [(i,e)]⟩

theorem recurrence (p : Policy) (s : State) (e a : Event)
    (wins : nearest e s.ctrl.bank = some a) (near : dist e a ≤ p.radius2) :
    ingest p s e =
      ⟨⟨s.ctrl.bank,⟨s.ctrl.meter.j,0⟩⟩,s.posts ++ [(a.tick,e)]⟩ := by
  simp [ingest, update, wins, near]

theorem autonomous_birth (p : Policy) (s : State) (e a : Event)
    (wins : nearest e s.ctrl.bank = some a) (far : p.radius2 < dist e a)
    (room : s.ctrl.bank.length < p.limit) (active : s.ctrl.meter.power ≠ 0)
    (cross : price s.ctrl.meter.j ≤ s.ctrl.meter.power*16) :
    (ingest p s e).ctrl.bank = s.ctrl.bank ++ [e] ∧
    (ingest p s e).posts = s.posts ++ [(e.tick,e)] := by
  have h := (price_crossing s.ctrl.meter).mpr ⟨active,cross⟩
  simp [ingest, update, wins, Nat.not_le.mpr far, room, h]

-- Cached results are usable only at an equal input. The ghost states include
-- the full posting list, so the specification is independent of forest layout.
section Replay
variable {S E : Type} (step : S → E → S)
structure Cache (f : S → E → S) where
  read : S → E → Option S
  sound : ∀ s x t, read s x = some t → t = f s x

def replay (cache : Cache step) (keep : E → Bool) : S → List E → S
  | s, [] => s
  | s, e::es =>
    if keep e then
      replay cache keep ((cache.read s e).getD (step s e)) es
    else replay cache keep s es

theorem replay_spec (cache : Cache step) (keep : E → Bool) (s : S) (xs : List E) :
    replay step cache keep s xs = (xs.filter keep).foldl step s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases hx : keep x with
    | false => simp [replay, hx, ih]
    | true =>
      have hg : (cache.read s x).getD (step s x) = step s x := by
        cases g : cache.read s x with
        | none => rfl
        | some t => exact cache.sound s x t g
      simp [replay, hx, ih, hg]

theorem filtered_suffix (cache : Cache step) (keep : E → Bool)
    (s : S) (pre tail : List E) (unchanged : ∀ e ∈ pre, keep e = true) :
    replay step cache keep (pre.foldl step s) tail =
      ((pre ++ tail).filter keep).foldl step s := by
  rw [replay_spec, List.filter_append, List.filter_eq_self.mpr unchanged, List.foldl_append]
end Replay

def outside (lo hi : Nat) (x : Event) := decide (x.tick < lo ∨ hi < x.tick)

theorem window_hot_cold (p : Policy) (cache : Cache (ingest p))
    (pre tail : List Event) (lo hi : Nat) (earlier : ∀ x ∈ pre, x.tick < lo) :
    replay (ingest p) cache (outside lo hi) (pre.foldl (ingest p) {}) tail =
      ((pre ++ tail).filter (outside lo hi)).foldl (ingest p) {} :=
  filtered_suffix _ _ _ _ _ _ (fun x hx => decide_eq_true (Or.inl (earlier x hx)))

theorem event_hot_cold (p : Policy) (cache : Cache (ingest p))
    (pre tail : List Event) (t : Nat) (earlier : ∀ x ∈ pre, x.tick < t) :
    replay (ingest p) cache (fun e => decide (e.tick ≠ t)) (pre.foldl (ingest p) {}) tail =
      ((pre ++ tail).filter (fun e => decide (e.tick ≠ t))).foldl (ingest p) {} :=
  filtered_suffix _ _ _ _ _ _ (fun x hx => decide_eq_true (Nat.ne_of_lt (earlier x hx)))

def toy (i : Nat) (u : Int) : Event := ⟨i,u,0,0,0,none⟩
def history := [toy 0 0, toy 1 2000, toy 2 2000, toy 3 2000, toy 4 2000, toy 2000 0]
def simulate (xs : List Event) := xs.foldl (ingest ⟨16,256*710^2⟩) {}

theorem trigger_shift :
    (simulate history).ctrl.bank.map Event.tick = [0,3] ∧
    (simulate (history.filter (outside 3 3))).ctrl.bank.map Event.tick = [0,4] ∧
    (simulate (history.filter (outside 2 4))).ctrl.bank.map Event.tick = [0] ∧
    (simulate history).posts.map Prod.fst = [0,3,3,0] := by decide

/- [PROVED-LEAN] Discrete-time Ville inequality with no finite horizon.
Input W is in units of the crossing threshold (alpha times unit wealth).
Use a nonnegative expectation interface, e.g. extended nonnegative integrals.
The only probability limit law used is continuity from below on indicators.
No optional-stopping or maximal inequality is assumed. -/
section Ville
open Classical
variable {Ω R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]

noncomputable def part (A : Ω → Prop) (z : Ω → R) (w : Ω) : R :=
  if A w then z w else 0

noncomputable def ind (A : Ω → Prop) : Ω → R := part A (fun _ => 1)

structure Law (Ω R : Type) [LE R] [Add R] [OfNat R 0] [OfNat R 1] where
  E : (Ω → R) → R
  trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  refl : ∀ a : R, a ≤ a
  nonneg : ∀ a : R, 0 ≤ a
  zeroAdd : ∀ a : R, 0 + a = a
  addZero : ∀ a : R, a + 0 = a
  plus : ∀ a b c : R, b ≤ c → a+b ≤ a+c
  mono : ∀ f g : Ω → R, (∀ w, f w ≤ g w) → E f ≤ E g
  linear : ∀ f g : Ω → R, E (fun w => f w + g w) = E f + E g
  below : ∀ (A : Nat → Ω → Prop) (b : R),
    (∀ n w, A n w → A (n+1) w) → (∀ n, E (ind (A n)) ≤ b) →
    E (ind (fun w => ∃ n, A n w)) ≤ b

def hit (W : Nat → Ω → R) : Nat → Ω → Prop
  | 0, w => 1 ≤ W 0 w
  | n+1, w => hit W n w ∨ 1 ≤ W (n+1) w

-- F is the filtration. A threshold set is available at the observation time.
structure Super (L : Law Ω R) (W : Nat → Ω → R) : Prop where
  localLaw : ∃ F : Nat → (Ω → Prop) → Prop,
    (∀ n A, F n A → F (n+1) A) ∧
    (∀ n A, F n A → F n (fun w => ¬ A w)) ∧
    (∀ n A B, F n A → F n B → F n (fun w => A w ∨ B w)) ∧
    (∀ n, F n (fun w => 1 ≤ W n w)) ∧
    (∀ n A, F n A → L.E (part A (W (n+1))) ≤ L.E (part A (W n)))

variable (L : Law Ω R) (W : Nat → Ω → R)

noncomputable def saved (n : Nat) (w : Ω) : R :=
  ind (hit W n) w + part (fun v => ¬ hit W n v) (W n) w

theorem open_budget (sm : Super L W) (n : Nat) :
    L.E (part (fun w => ¬ hit W n w) (W (n+1))) ≤
    L.E (part (fun w => ¬ hit W n w) (W n)) := by
  obtain ⟨F, grow, neg, union, adapted, step⟩ := sm.localLaw
  apply step
  apply neg
  induction n with
  | zero => exact adapted 0
  | succ n ih => exact union _ _ _ (grow n _ ih) (adapted _)

theorem saved_step (sm : Super L W) (n : Nat) :
    L.E (saved W (n+1)) ≤ L.E (saved W n) := by
  have h : ∀ w, saved W (n+1) w ≤
      ind (hit W n) w + part (fun v => ¬ hit W n v) (W (n+1)) w := by
    intro w
    by_cases a : hit W n w
    · simp [saved, ind, part, hit, a, L.refl]
    · by_cases b : 1 ≤ W (n+1) w
      · simp [saved, ind, part, hit, a, b, L.zeroAdd, L.addZero]
      · simp [saved, ind, part, hit, a, b, L.refl]
  apply L.trans (L.mono _ _ h)
  unfold saved
  rw [L.linear, L.linear]
  exact L.plus _ _ _ (open_budget L W sm n)

theorem finite_ville (sm : Super L W) (alpha : R) (initial : L.E (W 0) ≤ alpha)
    (n : Nat) : L.E (ind (hit W n)) ≤ alpha := by
  have aux : L.E (saved W n) ≤ alpha := by
    induction n with
    | zero =>
      refine L.trans (L.mono _ _ ?_) initial
      intro w
      by_cases h : 1 ≤ W 0 w
      · simp [saved, ind, part, hit, h, L.addZero]
      · simp [saved, ind, part, hit, h, L.zeroAdd, L.refl]
    | succ n ih => exact L.trans (saved_step L W sm n) ih
  refine L.trans (L.mono _ _ ?_) aux
  intro w
  by_cases h : hit W n w
  · simp [saved, ind, part, h, L.addZero, L.refl]
  · simp [saved, ind, part, h, L.nonneg]

theorem anytime_false_birth (sm : Super L W) (alpha : R) (initial : L.E (W 0) ≤ alpha)
    (birth : Ω → Prop) (cover : ∀ w, birth w → ∃ n, 1 ≤ W n w) :
    L.E (ind birth) ≤ alpha := by
  have h := L.below (hit W) alpha (fun _ _ h => Or.inl h)
    (finite_ville L W sm alpha initial)
  refine L.trans (L.mono _ _ ?_) h
  intro w
  by_cases b : birth w
  · obtain ⟨n, hn⟩ := cover w b
    have hex : ∃ k, hit W k w := by
      refine ⟨n, ?_⟩
      cases n with
      | zero => exact hn
      | succ k => exact Or.inr hn
    simp [ind, part, b, hex, L.refl]
  · simp [ind, part, b, L.nonneg]
-- Pay one unit and stop at the first non-bootstrap birth. For an active
-- attempt j the unpaid capital in R is 1/(20*(j+1)) + power/price(j).
def paidWealth (capital : Meter → R) (s : State) : R :=
  if 1 < s.ctrl.bank.length then 1 else capital s.ctrl.meter

def path (p : Policy) (x : Nat → Ω → Event) : Nat → Ω → State
  | 0, _ => {}
  | n+1, w => ingest p (path p x n w) (x n w)

theorem controller_anytime (p : Policy) (x : Nat → Ω → Event) (capital : Meter → R)
    (alpha : R) (initial : L.E (fun _ => capital {}) ≤ alpha)
    (sm : Super L (fun n w => paidWealth capital (path p x n w))) :
    L.E (ind (fun w => ∃ n, 1 < (path p x n w).ctrl.bank.length)) ≤ alpha := by
  refine anytime_false_birth L _ sm alpha initial _ ?_
  rintro w ⟨n, hn⟩
  exact ⟨n, by simp [paidWealth, hn, L.refl]⟩
end Ville

/- [OBSTRUCTION] Two equiprobable atoms. Both marginal wealth means are one.
Threshold two is hit on the first atom at one, on the second at two. -/
def marginal (n : Nat) (w : Bool) : Nat :=
  if n = 0 then 1 else if (n == 1) == w then 2 else 0

theorem marginal_failure :
    (∀ n, marginal n false + marginal n true = 2) ∧
    (∀ w, ∃ t, 2 ≤ marginal t w) := by
  constructor
  · intro n
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n => rfl
  · intro w
    cases w
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩

/- [OBSTRUCTION] First observation is a bit. P0(1)=1/4, first blurred
alternative P1(1)=1/2. a,b are alarm counts on 0,1 out of d random seeds.
F=(3a+b)/(4d), M=(2d-a-b)/(2d). No assumptions on later actions. -/
theorem delay_frontier (a b d : Nat) (ha : a ≤ d) (hb : b ≤ d) :
    2*d ≤ (3*a+b) + (2*d-a-b) ∧
    4*d ≤ (3*a+b) + 3*(2*d-a-b) := by omega

theorem delay_endpoints (d k : Nat) (h : k ≤ d) :
    (2*d = (3*0+k) + (2*d-0-k)) ∧
    (4*d = (3*k+d) + 3*(2*d-k-d)) := by omega

theorem delay_obstruction (a b d : Nat) (hd : 0 < d) (_ha : a ≤ d) (_hb : b ≤ d) :
    ¬ (3*a+b = 0 ∧ 2*d-a-b = 0) := by omega

end TaskFree

#print axioms TaskFree.nearest_spec
#print axioms TaskFree.reuse_winner
#print axioms TaskFree.price_crossing
#print axioms TaskFree.conditional_bet
#print axioms TaskFree.recurrence
#print axioms TaskFree.autonomous_birth
#print axioms TaskFree.replay_spec
#print axioms TaskFree.filtered_suffix
#print axioms TaskFree.window_hot_cold
#print axioms TaskFree.event_hot_cold
#print axioms TaskFree.trigger_shift
#print axioms TaskFree.open_budget
#print axioms TaskFree.saved_step
#print axioms TaskFree.finite_ville
#print axioms TaskFree.anytime_false_birth
#print axioms TaskFree.controller_anytime
#print axioms TaskFree.marginal_failure
#print axioms TaskFree.delay_frontier
#print axioms TaskFree.delay_endpoints
#print axioms TaskFree.delay_obstruction
