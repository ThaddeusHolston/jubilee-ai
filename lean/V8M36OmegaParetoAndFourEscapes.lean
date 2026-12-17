import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Joint optimality and four escape routes

All seven coordinates are costs. The last is the required wall radius, so a
smaller value is better. A game fixes units, workload and the meaning of each
law. P is the population covered by the lower bounds. W is the universe being
audited. A natural tier is legitimate only for capabilities with a justified
total ranking. In particular, a mere change of identifier is no upgrade.
-/

namespace Jubilee.V8.M36

inductive Axis where
  | undo | distortion | routing | privacy | delay | wire | radius
  deriving DecidableEq

inductive Law where
  | hotEqCold | permInvariant | safetyDominant | anytimeValid
  | dpBounded | zeroWallBreach | exactWireNoDrift
  deriving DecidableEq

structure Frame where
  base : ℕ
  sensors : ℕ
  hardware : ℕ
  deriving DecidableEq

def Within (x j : Frame) : Prop :=
  x.base ≤ j.base ∧ x.sensors ≤ j.sensors ∧ x.hardware ≤ j.hardware

abbrev PerfVector (C : Type) := Axis → C

structure Game (α C : Type) where
  frame : α → Frame
  cost : α → PerfVector C
  check : α → Law → Prop

variable {α C : Type} {g : Game α C} {W P : α → Prop} {J X : α} {L : PerfVector C}

def OmegaInvariants (g : Game α C) (x : α) : Prop := ∀ k, g.check x k

def Eligible (g : Game α C) (W : α → Prop) (f : Frame) (x : α) : Prop :=
  W x ∧ g.frame x = f ∧ OmegaInvariants g x

/-- Even a downgrade must remain in scope when it uses no upgrade elsewhere. -/
def ComparisonClosed (g : Game α C) (W P : α → Prop) (j : α) : Prop :=
  ∀ x, W x → Within (g.frame x) (g.frame j) → P x

inductive Route where
  | base | sensors | hardware | invariant
  deriving DecidableEq

def Crosses (g : Game α C) (x j : α) : Route → Prop
  | .base => (g.frame j).base < (g.frame x).base
  | .sensors => (g.frame j).sensors < (g.frame x).sensors
  | .hardware => (g.frame j).hardware < (g.frame x).hardware
  | .invariant => ∃ k, ¬ g.check x k

def FourEscapes (g : Game α C) (x j : α) : Prop :=
  Crosses g x j .base ∨ Crosses g x j .sensors ∨
  Crosses g x j .hardware ∨ Crosses g x j .invariant

theorem no_escape_iff :
    ¬ FourEscapes g X J ↔ Within (g.frame X) (g.frame J) ∧ OmegaInvariants g X := by
  simp only [FourEscapes, Crosses, not_or, not_lt, not_exists, not_not,
    Within, OmegaInvariants, and_assoc]

theorem same_frame_within {x j : Frame} (h : x = j) : Within x j := by
  subst x
  exact ⟨le_rfl, le_rfl, le_rfl⟩

variable [LinearOrder C]

def StrictlyDominates (g : Game α C) (x j : α) : Prop :=
  (∀ i, g.cost x i ≤ g.cost j i) ∧ ∃ i, g.cost x i < g.cost j i

def ParetoOptimal (g : Game α C) (W : α → Prop) (f : Frame) (x : α) : Prop :=
  Eligible g W f x ∧ ∀ y, Eligible g W f y → ¬ StrictlyDominates g y x

/-- One common implementation, one class and seven lower bounds. -/
structure JointSharp (g : Game α C) (P : α → Prop) (j : α) (l : PerfVector C) : Prop where
  member : P j
  valid : OmegaInvariants g j
  attains : g.cost j = l
  lower : ∀ x, P x → OmegaInvariants g x → ∀ i, l i ≤ g.cost x i

theorem joint_minimum (s : JointSharp g P J L) (p : P X) (ok : OmegaInvariants g X)
    (i : Axis) : g.cost J i ≤ g.cost X i := by
  rw [s.attains]
  exact s.lower X p ok i

theorem grand_pareto_non_dominable (s : JointSharp g P J L)
    (p : P X) (ok : OmegaInvariants g X) :
    ¬ StrictlyDominates g X J ∧
    ((∀ i, g.cost X i ≤ g.cost J i) → g.cost X = g.cost J) := by
  have h := joint_minimum s p ok
  refine ⟨?_, fun back => funext fun i => le_antisymm (back i) (h i)⟩
  rintro ⟨_, i, hi⟩
  exact (h i).not_gt hi

/-- No condition at all on the other six costs. -/
theorem single_axis_forcing_law (s : JointSharp g P J L)
    (closed : ComparisonClosed g W P J) (w : W X) (frame : g.frame X = g.frame J)
    {i : Axis} (gain : g.cost X i < g.cost J i) : ∃ k, ¬ g.check X k := by
  apply Classical.byContradiction
  intro none
  have ok : OmegaInvariants g X := fun k => Classical.byContradiction fun hk => none ⟨k, hk⟩
  exact (joint_minimum s (closed X w (same_frame_within frame)) ok i).not_gt gain

/-- On P itself the forcing principle characterizes simultaneous optimality. -/
theorem forcing_iff_joint (p : P J) (ok : OmegaInvariants g J) :
    (∀ x, P x → ∀ i, g.cost x i < g.cost J i → ∃ k, ¬ g.check x k) ↔
      JointSharp g P J (g.cost J) := by
  constructor
  · intro force
    refine ⟨p, ok, rfl, ?_⟩
    intro x px vx i
    apply le_of_not_gt
    intro gain
    obtain ⟨k, hk⟩ := force x px i gain
    exact hk (vx k)
  · intro s x px i gain
    by_contra h
    have vx : OmegaInvariants g x := fun k => Classical.byContradiction fun hk => h ⟨k, hk⟩
    exact (joint_minimum s px vx i).not_gt gain

/-- Pareto efficiency by itself only yields a compensating loss. -/
theorem efficient_tradeoff {f : Frame} (eff : ParetoOptimal g W f J)
    (ex : Eligible g W f X) {i : Axis} (gain : g.cost X i < g.cost J i) :
    ∃ k, k ≠ i ∧ g.cost J k < g.cost X k := by
  by_contra h
  refine eff.2 X ex ⟨?_, i, gain⟩
  intro k
  by_cases e : k = i
  · subst k
    exact gain.le
  · exact le_of_not_gt fun worse => h ⟨k, e, worse⟩

theorem pareto_front_collapse (s : JointSharp g P J L) (closed : ComparisonClosed g W P J)
    (wj : W J) :
    ParetoOptimal g W (g.frame J) X ↔
      Eligible g W (g.frame J) X ∧ g.cost X = g.cost J := by
  have ej : Eligible g W (g.frame J) J := ⟨wj, rfl, s.valid⟩
  constructor
  · rintro ⟨ex, eff⟩
    have h := joint_minimum s (closed X ex.1 (same_frame_within ex.2.1)) ex.2.2
    exact ⟨ex, funext fun i => le_antisymm
      (le_of_not_gt fun lt => eff J ej ⟨h, i, lt⟩) (h i)⟩
  · rintro ⟨ex, eq⟩
    refine ⟨ex, ?_⟩
    intro y ey dom
    unfold StrictlyDominates at dom
    rw [eq] at dom
    exact (grand_pareto_non_dominable s (closed y ey.1
      (same_frame_within ey.2.1)) ey.2.2).1 dom

/-- Equality of the entire front as a set of vectors, including nonemptiness. -/
theorem front_vector_iff (s : JointSharp g P J L) (closed : ComparisonClosed g W P J)
    (wj : W J) (v : PerfVector C) :
    (∃ x, ParetoOptimal g W (g.frame J) x ∧ g.cost x = v) ↔ v = g.cost J := by
  constructor
  · rintro ⟨x, opt, rfl⟩
    exact ((pareto_front_collapse s closed wj).mp opt).2
  · rintro rfl
    exact ⟨J, (pareto_front_collapse s closed wj).mpr ⟨⟨wj, rfl, s.valid⟩, rfl⟩, rfl⟩

/-- The disjunction even applies to one gain accompanied by arbitrary losses. -/
theorem gain_requires_escape (s : JointSharp g P J L)
    (closed : ComparisonClosed g W P J) (w : W X)
    {i : Axis} (gain : g.cost X i < g.cost J i) : FourEscapes g X J := by
  by_contra h
  obtain ⟨budget, ok⟩ := no_escape_iff.mp h
  exact (joint_minimum s (closed X w budget) ok i).not_gt gain

theorem four_escapes (s : JointSharp g P J L) (closed : ComparisonClosed g W P J)
    (w : W X) (win : StrictlyDominates g X J) : FourEscapes g X J := by
  obtain ⟨i, hi⟩ := win.2
  exact gain_requires_escape s closed w hi

/-- Exact obstruction. Full closure suffices. A particular unclosed universe
can still be harmless if each omitted, valid, unupgraded system has a
worse coordinate or ties the entire vector. -/
theorem classification_iff_no_hidden_winner (s : JointSharp g P J L) :
    (∀ x, W x → StrictlyDominates g x J → FourEscapes g x J) ↔
    (∀ x, W x → ¬ P x → Within (g.frame x) (g.frame J) →
      OmegaInvariants g x → ¬ StrictlyDominates g x J) := by
  constructor
  · intro h x w _ budget ok win
    exact (no_escape_iff.mpr ⟨budget, ok⟩) (h x w win)
  · intro h x w win
    by_contra no
    obtain ⟨budget, ok⟩ := no_escape_iff.mp no
    exact h x w (fun p => (grand_pareto_non_dominable s p ok).1 win) budget ok win

/-- A strict gain on precisely one cost. -/
def OnlyGain (g : Game α C) (x j : α) (i : Axis) : Prop :=
  g.cost x i < g.cost j i ∧ ∀ k, k ≠ i → g.cost x k = g.cost j k

theorem only_gain_dominates {i : Axis} (h : OnlyGain g X J i) : StrictlyDominates g X J := by
  refine ⟨?_, i, h.1⟩
  intro k
  by_cases e : k = i
  · subst k
    exact h.1.le
  · exact (h.2 k e).le

/-! ## A finite-alphabet billing model

Routing must distinguish eight IDs (four after a free high bit). Wire
exactness means injectivity on the entire stated label alphabet. The six
other law flags are independent inputs. No machine-to-label reduction,
physics, privacy or trace semantics is inferred from them.
-/

namespace Billing

set_option exponentiation.threshold 300

def Fits (n b : ℕ) : Prop := ∃ e : Fin n → Fin (2^b), Function.Injective e

theorem fits_iff (n b : ℕ) : Fits n b ↔ n ≤ 2^b := by
  constructor
  · rintro ⟨e, he⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e he
  · exact fun h => ⟨Fin.castLE h, fun _ _ eq => Fin.ext (congrArg (@Fin.val (2^b)) eq)⟩

theorem exact_width {n b : ℕ} (small : 2^b < n) (large : n ≤ 2^(b+1)) (w : ℕ) :
    Fits n w ↔ b + 1 ≤ w := by
  rw [fits_iff]
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun hw => small.not_ge
      (h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hw))
  · exact fun h => large.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)

inductive Protocol where
  | uniform | equalSplit
  deriving DecidableEq

def magnitude : ℕ := (2^24 - 1) * 2^253

def labels (p : Protocol) : ℕ :=
  2 * ((if p = .uniform then 65536 else 32768) * magnitude) + 5

theorem uniform_width (w : ℕ) : Fits (labels .uniform) w ↔ 294 ≤ w :=
  exact_width (b := 293) (by decide) (by decide) w

theorem split_width (w : ℕ) : Fits (labels .equalSplit) w ↔ 293 ≤ w :=
  exact_width (b := 292) (by decide) (by decide) w

theorem uniform_collision (e : Fin (labels .uniform) → Fin (2^293)) :
    ∃ i j, i ≠ j ∧ e i = e j := by
  apply Fintype.exists_ne_map_eq_of_card_lt
  rw [Fintype.card_fin, Fintype.card_fin]
  decide

structure Plan where
  tier : Frame
  protocol : Protocol
  questions : ℕ
  bits : ℕ
  padding : ℕ
  revision : Bool
  passed : Law → Bool

def alternatives (s : ℕ) : ℕ := if 1 < s then 4 else 8

theorem routing_width (s w : ℕ) :
    Fits (alternatives s) w ↔ (if 1 < s then 2 else 3) ≤ w := by
  unfold alternatives
  split
  · exact exact_width (n := 4) (b := 1) (by decide) (by decide) w
  · exact exact_width (n := 8) (b := 2) (by decide) (by decide) w

/-- Residual target (1,1) against prediction (0,0) or (0,1).
The same four serial operations cost two ticks each or one on the faster tier.
Radius is billed in thousandths. -/
def bill (d : Plan) : PerfVector ℕ
  | .undo => 3 + d.padding
  | .distortion => 1^2 + (if 1 < d.tier.base then 0 else 1)^2
  | .routing => d.questions
  | .privacy => 5
  | .delay => 4 * (if 1 < d.tier.hardware then 1 else 2)
  | .wire => d.bits
  | .radius => 125

def game : Game Plan ℕ where
  frame := Plan.tier
  cost := bill
  check d k := if k = .exactWireNoDrift then Fits (labels d.protocol) d.bits
    else d.passed k = true

def reference : Plan := ⟨⟨1,1,1⟩, .uniform, 3, 294, 0, false, fun _ => true⟩

def routable (d : Plan) : Prop := Fits (alternatives d.tier.sensors) d.questions
def world (d : Plan) : Prop := d.protocol = .uniform ∧ routable d
def population (d : Plan) : Prop := world d ∧ Within d.tier reference.tier

theorem world_closed : ComparisonClosed game world population reference :=
  fun _ w h => ⟨w, h⟩

theorem reference_feasible : world reference :=
  ⟨rfl, (routing_width 1 3).mpr (by decide)⟩

theorem valid_iff (d : Plan) :
    OmegaInvariants game d ↔ Fits (labels d.protocol) d.bits ∧
      ∀ k, k ≠ .exactWireNoDrift → d.passed k = true := by
  constructor
  · intro ok
    refine ⟨by simpa [game] using ok .exactWireNoDrift, ?_⟩
    intro k hk
    simpa [game, hk] using ok k
  · rintro ⟨h, other⟩ k
    by_cases hk : k = .exactWireNoDrift
    · simpa [game, hk] using h
    · simpa [game, hk] using other k hk

theorem reference_sharp : JointSharp game population reference (bill reference) := by
  refine ⟨⟨reference_feasible, same_frame_within rfl⟩,
    (valid_iff _).mpr ⟨(uniform_width 294).mpr le_rfl, fun _ _ => rfl⟩, rfl, ?_⟩
  rintro d ⟨⟨protocol, canRoute⟩, hb, hs, hh⟩ ok i
  change d.tier.base ≤ 1 at hb
  change d.tier.sensors ≤ 1 at hs
  change d.tier.hardware ≤ 1 at hh
  have hq := (routing_width _ _).mp canRoute
  rw [ite_eq_right hs.not_gt] at hq
  have hw := ((valid_iff d).mp ok).1
  rw [protocol, uniform_width] at hw
  change bill reference i ≤ bill d i
  cases i with
  | undo => exact Nat.le_add_right 3 d.padding
  | distortion => simp [bill, reference, hb.not_gt]
  | routing => exact hq
  | privacy => exact le_rfl
  | delay => simp [bill, reference, hh.not_gt]
  | wire => exact hw
  | radius => exact le_rfl

/-- Distinct revisions can tie. Any positive padding moves off the front. -/
def padded (n : ℕ) : Plan := { reference with padding := n, revision := true }

theorem padding_front_iff (n : ℕ) :
    padded n ≠ reference ∧
    (ParetoOptimal game world reference.tier (padded n) ↔ n = 0) := by
  refine ⟨fun e => Bool.noConfusion (congrArg Plan.revision e), ?_⟩
  rw [show reference.tier = game.frame reference from rfl,
    pareto_front_collapse reference_sharp world_closed reference_feasible]
  constructor
  · intro h
    have eq : 3 + n = 3 := congrFun h.2 .undo
    exact Nat.add_left_cancel (show 3 + n = 3 + 0 from eq)
  · rintro rfl
    exact ⟨⟨reference_feasible, rfl, reference_sharp.valid⟩, by funext i; cases i <;> rfl⟩

def upgrade : Route → Plan
  | .base => { reference with tier := ⟨2,1,1⟩ }
  | .sensors => { reference with tier := ⟨1,2,1⟩, questions := 2 }
  | .hardware => { reference with tier := ⟨1,1,2⟩ }
  | .invariant => { reference with bits := 293 }

def saved : Route → Axis
  | .base => .distortion
  | .sensors => .routing
  | .hardware => .delay
  | .invariant => .wire

theorem upgrade_feasible (r : Route) : world (upgrade r) := by
  refine ⟨by cases r <;> rfl, (routing_width _ _).mpr ?_⟩
  cases r <;> decide

theorem upgrade_only_gain (r : Route) :
    OnlyGain game (upgrade r) reference (saved r) := by
  constructor
  · cases r <;> decide
  · intro k
    cases r <;> cases k <;> decide

theorem wire_drop_exactly (k : Law) :
    ¬ game.check (upgrade .invariant) k ↔ k = .exactWireNoDrift := by
  by_cases e : k = .exactWireNoDrift
  · subst k
    simp [game, upgrade, reference, uniform_width]
  · simp [game, upgrade, reference, e]

theorem upgrade_only_route (r t : Route) :
    Crosses game (upgrade r) reference t ↔ t = r := by
  cases t with
  | base | sensors | hardware => cases r <;> unfold Crosses <;> decide
  | invariant =>
    cases r with
    | base | sensors | hardware =>
      have ok : OmegaInvariants game reference := reference_sharp.valid
      constructor
      · rintro ⟨k, hk⟩
        exact (hk (ok k)).elim
      · intro e
        cases e
    | invariant => exact ⟨fun _ => rfl, fun _ => ⟨_, (wire_drop_exactly _).mpr rfl⟩⟩

/-- Each displayed competitor belongs to the same closed universe. The
route and the improved coordinate are both unique. -/
def Isolated (r : Route) : Prop :=
  world (upgrade r) ∧ StrictlyDominates game (upgrade r) reference ∧
  OnlyGain game (upgrade r) reference (saved r) ∧
  ∀ t, Crosses game (upgrade r) reference t ↔ t = r

theorem isolated_realization (r : Route) : Isolated r :=
  ⟨upgrade_feasible r, only_gain_dominates (upgrade_only_gain r),
    upgrade_only_gain r, upgrade_only_route r⟩

/-- The wire gain forces a failure even with nine units of extra undo work.
Here the premise of non-dominability alone would give no information. -/
theorem one_gain_with_loss :
    let x := { upgrade .invariant with padding := 9 }
    world x ∧ x.tier = reference.tier ∧ bill x .wire < bill reference .wire ∧
    bill reference .undo < bill x .undo ∧ ¬ StrictlyDominates game x reference ∧
    ∃ k, ¬ game.check x k := by
  intro x
  have w : world x := upgrade_feasible .invariant
  have gain : game.cost x .wire < game.cost reference .wire := by unfold x; decide
  have loss : game.cost reference .undo < game.cost x .undo := by unfold x; decide
  exact ⟨w, rfl, gain, loss, fun dom => loss.not_ge (dom.1 .undo),
    single_axis_forcing_law reference_sharp world_closed w rfl gain⟩

def splitPlan : Plan := { reference with protocol := .equalSplit, bits := 293 }

theorem split_valid : OmegaInvariants game splitPlan :=
  (valid_iff _).mpr ⟨(split_width 293).mpr le_rfl, fun _ _ => rfl⟩

theorem split_only_gain : OnlyGain game splitPlan reference .wire := by
  exact ⟨by decide, by intro k; cases k <;> decide⟩

end Billing

/-! Independent minima need not be simultaneously achievable. Two valid
plans at one tier trade one unit of undo work for one question. -/
namespace Trade

def game : Game Bool ℕ where
  frame _ := ⟨1,1,1⟩
  cost b i := match i with
    | .undo => if b then 4 else 3
    | .routing => if b then 2 else 3
    | _ => Billing.bill Billing.reference i
  check _ _ := True

def both (_ : Bool) : Prop := True

theorem both_efficient (x : Bool) : ParetoOptimal game both (game.frame false) x := by
  refine ⟨⟨trivial, rfl, fun _ => trivial⟩, ?_⟩
  rintro y _ ⟨le, i, lt⟩
  by_cases h : y = x
  · subst y
    exact (lt_irrefl _) lt
  · have a := le .undo
    have b := le .routing
    cases x <;> cases y <;> simp [game] at h a b

theorem separate_minima_countermodel :
    (∀ i, ∃ x, ∀ y, game.cost x i ≤ game.cost y i) ∧
    (¬ ∃ j l, JointSharp game both j l) ∧
    (∀ x, ParetoOptimal game both (game.frame false) x) ∧
    game.cost true .routing < game.cost false .routing ∧
    game.cost false .undo < game.cost true .undo := by
  refine ⟨?_, ?_, both_efficient, by decide, by decide⟩
  · intro i
    refine ⟨decide (i = .routing), ?_⟩
    intro y
    cases i <;> cases y <;> decide
  · rintro ⟨j, _, s⟩
    cases j with
    | false => exact (by decide : ¬ 3 ≤ 2) (joint_minimum s (X := true)
        trivial (fun _ => trivial) .routing)
    | true => exact (by decide : ¬ 4 ≤ 3) (joint_minimum s (X := false)
        trivial (fun _ => trivial) .undo)

end Trade

open Billing

/-- Universal conditional classification together with four independent
realizations in one certified model. Upgrades alone do not imply dominance. -/
theorem four_escapes_classification_and_witnesses (s : JointSharp g P J L)
    (closed : ComparisonClosed g W P J) :
    (∀ x, W x → StrictlyDominates g x J → FourEscapes g x J) ∧
    JointSharp game population reference (bill reference) ∧
    ComparisonClosed game world population reference ∧
    Isolated .base ∧ Isolated .sensors ∧ Isolated .hardware ∧ Isolated .invariant :=
  ⟨fun _ w win => four_escapes s closed w win, reference_sharp, world_closed,
    isolated_realization _, isolated_realization _, isolated_realization _, isolated_realization _⟩

/-- Dropping the protocol constraint from W defeats the universal implication.
Wire width is per state or per sender, never aggregate traffic. Exactness
here concerns the finite alphabet specified by that protocol. -/
theorem open_world_closure_necessary_countermodel :
    JointSharp game population reference (bill reference) ∧
    routable reference ∧ routable splitPlan ∧
    ¬ ComparisonClosed game routable population reference ∧
    ¬ population splitPlan ∧ splitPlan.tier = reference.tier ∧
    OmegaInvariants game splitPlan ∧
    bill reference .wire = 294 ∧ bill splitPlan .wire = 293 ∧
    OnlyGain game splitPlan reference .wire ∧ StrictlyDominates game splitPlan reference ∧
    ¬ FourEscapes game splitPlan reference ∧
    ¬ (∀ x, routable x → StrictlyDominates game x reference → FourEscapes game x reference) := by
  have outside : ¬ population splitPlan := fun h =>
    (by decide : Protocol.equalSplit ≠ .uniform) h.1.1
  have w : routable splitPlan := reference_feasible.2
  have budget : Within (game.frame splitPlan) (game.frame reference) := same_frame_within rfl
  have win := only_gain_dominates split_only_gain
  have none := no_escape_iff.mpr ⟨budget, split_valid⟩
  exact ⟨reference_sharp, reference_feasible.2, w, fun h => outside (h _ w budget),
    outside, rfl, split_valid, rfl, rfl, split_only_gain, win, none, fun h => none (h _ w win)⟩

end Jubilee.V8.M36

#print axioms Jubilee.V8.M36.no_escape_iff
#print axioms Jubilee.V8.M36.same_frame_within
#print axioms Jubilee.V8.M36.joint_minimum
#print axioms Jubilee.V8.M36.grand_pareto_non_dominable
#print axioms Jubilee.V8.M36.single_axis_forcing_law
#print axioms Jubilee.V8.M36.forcing_iff_joint
#print axioms Jubilee.V8.M36.efficient_tradeoff
#print axioms Jubilee.V8.M36.pareto_front_collapse
#print axioms Jubilee.V8.M36.front_vector_iff
#print axioms Jubilee.V8.M36.gain_requires_escape
#print axioms Jubilee.V8.M36.four_escapes
#print axioms Jubilee.V8.M36.classification_iff_no_hidden_winner
#print axioms Jubilee.V8.M36.only_gain_dominates
#print axioms Jubilee.V8.M36.Billing.fits_iff
#print axioms Jubilee.V8.M36.Billing.exact_width
#print axioms Jubilee.V8.M36.Billing.uniform_width
#print axioms Jubilee.V8.M36.Billing.split_width
#print axioms Jubilee.V8.M36.Billing.uniform_collision
#print axioms Jubilee.V8.M36.Billing.routing_width
#print axioms Jubilee.V8.M36.Billing.world_closed
#print axioms Jubilee.V8.M36.Billing.reference_feasible
#print axioms Jubilee.V8.M36.Billing.valid_iff
#print axioms Jubilee.V8.M36.Billing.reference_sharp
#print axioms Jubilee.V8.M36.Billing.padding_front_iff
#print axioms Jubilee.V8.M36.Billing.upgrade_feasible
#print axioms Jubilee.V8.M36.Billing.upgrade_only_gain
#print axioms Jubilee.V8.M36.Billing.wire_drop_exactly
#print axioms Jubilee.V8.M36.Billing.upgrade_only_route
#print axioms Jubilee.V8.M36.Billing.isolated_realization
#print axioms Jubilee.V8.M36.Billing.one_gain_with_loss
#print axioms Jubilee.V8.M36.Billing.split_valid
#print axioms Jubilee.V8.M36.Billing.split_only_gain
#print axioms Jubilee.V8.M36.Trade.both_efficient
#print axioms Jubilee.V8.M36.Trade.separate_minima_countermodel
#print axioms Jubilee.V8.M36.four_escapes_classification_and_witnesses
#print axioms Jubilee.V8.M36.open_world_closure_necessary_countermodel
