import Init

/-!
# V5-M27. Formal composition of the V4-M49 contact brake with the V4-M14
# non-refundable passivity tank, plus exact maximality of the robust barrier

Init only. Exact `Int` arithmetic. No Mathlib, no placeholder proofs, no custom
axioms, no compiler-trusted evaluation, no implementation overrides. Every
`#print axioms` line at the end reports at most `propext`, `Classical.choice`
and `Quot.sound`.

Provenance. The engine is read-only and a standalone file cannot import engine
modules, so Part 0 copies the V4-M49 (`JubileeHybridReturn.lean`) and V4-M14
(`RevocablePassivity.lean`) *definitions* character for character. No M49 or
M14 *theorem* is restated. Every theorem below has a new statement: it either
composes the two modules over a single trace with a learner, a tank and a cut,
or proves a converse (maximality) that neither module states.

* Part I.   Composed pulse: an arbitrary learner (any memory, any update rule,
            it sees the reading and the available balance) proposes; the exact
            M49 `shield` clips; the M14 `post` tank vetoes and debits
            `6 * |u|`; after the cut the exact M49 `shield y (brake y)` acts.
* Part II.  Trace theorems: `|q| <= 640` at every pulse, tank in `[0, cap]`,
            exact ledger `b + spent + spill = b0 + fills`, passivity
            `storeQ q + b + spill <= storeQ q0 + b0 + fills`, an explicit
            per-pulse envelope after the cut and `|q| <= 5` from `cut + 10`.
            No launch, dwell, calibration or drive hypothesis of M49 is used.
* Part III. Refund exclusion: closed zero-fill cycles cannot raise the balance;
            a refund-on-brake mutation pumps it (explicit countermodel).
* Part IV.  Maximality: the M49 interval `[left y, right y]` is exactly the set
            of robustly safe actions with `|u| <= 164`; every outside action
            fails for an explicit admissible state and gain; `shield` is the
            nearest robust action and fixes exactly the robust proposals.
* Part V.   General robust interval for `x' = x + g u + w`, `g in [g1, g2]`,
            `|w| <= D`, `|y - x| <= E`, wall `W`: exact iff, monotone under
            gain-interval shrinking, sound set-membership update, and the
            countermodel showing shrinking is unsound under gain switching.
            Instances: M49 (capped) and the V5-C05 scout plant P5.
* Part VI.  Realizability witnesses (non-vacuity) and composed sharpness of
            the 10-pulse deadline.
-/

namespace M27

/-! ## Part 0. Verbatim definitions (V4-M49 and V4-M14) -/

def absI (x : Int) := max x (-x)
def gain (g : Int) : Prop := g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 6
def sense (q y : Int) : Prop := q - 2 ≤ y ∧ y ≤ q + 2
def safe (q : Int) : Prop := -640 ≤ q ∧ q ≤ 640
def low (y : Int) := max (-640) (y-2)
def high (y : Int) := min 640 (y+2)
def left (y : Int) := max (-164) (-((640 + low y) / 6))
def right (y : Int) := min 164 ((640 - high y) / 6)
def shield (y p : Int) := max (left y) (min (right y) p)

def brake (y : Int) : Int :=
  if y ≥ 4 then -(max 1 ((y-1)/4))
  else if y ≤ -4 then max 1 ((-y-1)/4)
  else 0

/-- V4-M14 clipping tank. A negative debit is a fill. -/
def post (cap b q : Int) : Int := min cap (b - q)

/-! ## Part I. The composed pulse -/

/-- Chart storage above the radius-5 dead zone. -/
def storeQ (q : Int) := max 0 (absI q - 5)

/-- Conservative debit: the largest admissible gain times the command size. -/
def bill (u : Int) := 6 * absI u

/-- Any learner: step index, memory, reading, available balance. -/
abbrev Learner (M : Type) := Nat → M → Int → Int → Int × M

/-- Issued command and debit. Live only before the cut and only if paid. -/
def act (cut n : Nat) (y p B : Int) : Int × Int :=
  if n < cut ∧ bill (shield y p) ≤ B then (shield y p, bill (shield y p))
  else (shield y (brake y), 0)

structure St (M : Type) where
  q : Int
  b : Int
  m : M
  spent : Int
  spill : Int
  fills : Int

def pulse {M : Type} (cap : Int) (cut : Nat) (L : Learner M) (n : Nat)
    (en gn fn : Int) (s : St M) : St M :=
  let y := s.q + en
  let B := post cap s.b (-fn)
  let pm := L n s.m y B
  let a := act cut n y pm.1 B
  St.mk (s.q + gn * a.1) (post cap B a.2) pm.2 (s.spent + a.2)
    (s.spill + max 0 (s.b + fn - cap)) (s.fills + fn)

def run {M : Type} (cap : Int) (cut : Nat) (L : Learner M) (e g f : Nat → Int)
    (q0 b0 : Int) (m0 : M) : Nat → St M
  | 0 => St.mk q0 b0 m0 0 0 0
  | n+1 => pulse cap cut L n (e n) (g n) (f n) (run cap cut L e g f q0 b0 m0 n)

/-- Live branch: the exact M49 shield keeps the chart inside the wall for every
    admissible gain, and the chart storage rises by at most the bill. -/
theorem live_step (q y g p : Int) (hs : safe q) (hy : sense q y) (hg : gain g) :
    safe (q + g * shield y p) ∧ absI (shield y p) ≤ 164 ∧
    storeQ (q + g * shield y p) ≤ storeQ q + bill (shield y p) := by
  have h : safe (q + g * shield y p) ∧ absI (shield y p) ≤ 164 := by
    unfold shield left right high low absI safe sense at *
    rcases hg with rfl | rfl | rfl | rfl <;> omega
  refine ⟨h.1, h.2, ?_⟩
  generalize shield y p = u
  unfold storeQ bill absI
  rcases hg with rfl | rfl | rfl | rfl <;> omega

/-- Brake branch, in one composite statement: admissible, inside the wall,
    halving envelope, terminal lattice steps and no storage increase. -/
theorem brake_step (q y g : Int) (hs : safe q) (hy : sense q y) (hg : gain g) :
    safe (q + g * shield y (brake y)) ∧ absI (shield y (brake y)) ≤ 164 ∧
    2 * absI (q + g * shield y (brake y)) ≤ absI q + 6 ∧
    (absI q ≤ 8 → absI (q + g * shield y (brake y)) ≤ 6) ∧
    (absI q ≤ 6 → absI (q + g * shield y (brake y)) ≤ 5) ∧
    storeQ (q + g * shield y (brake y)) ≤ storeQ q := by
  have fix : shield y (brake y) = brake y := by
    unfold shield left right high low safe sense brake at *
    split <;> try split
    all_goals omega
  rw [fix]
  unfold storeQ absI brake safe sense at *
  split <;> try split
  all_goals rcases hg with rfl | rfl | rfl | rfl <;> omega

/-! ## Part II. Trace theorems for every learner -/

/-- The composed invariant: containment, tank range, exact ledger, passivity. -/
def Inv {M : Type} (cap q0 b0 : Int) (s : St M) : Prop :=
  safe s.q ∧ 0 ≤ s.b ∧ s.b ≤ cap ∧ 0 ≤ s.spent ∧ 0 ≤ s.spill ∧
  s.b + s.spent + s.spill = b0 + s.fills ∧
  storeQ s.q + s.b + s.spill ≤ storeQ q0 + b0 + s.fills

theorem pulse_inv {M : Type} (cap : Int) (cut : Nat) (L : Learner M) (n : Nat)
    (en gn fn q0 b0 : Int) (s : St M) (h : Inv cap q0 b0 s)
    (he : absI en ≤ 2) (hg : gain gn) (hf : 0 ≤ fn) :
    Inv cap q0 b0 (pulse cap cut L n en gn fn s) ∧
    absI (pulse cap cut L n en gn fn s).q ≤ 640 := by
  obtain ⟨hs, hb1, hb2, hsp, hspl, hled, hpas⟩ := h
  have hy : sense s.q (s.q + en) := by
    unfold absI at he
    unfold sense
    omega
  unfold pulse act
  dsimp only
  generalize L n s.m (s.q + en) (post cap s.b (-fn)) = pm
  split
  · rename_i hl
    have k := live_step s.q (s.q + en) gn pm.1 hs hy hg
    unfold safe at k hs
    unfold Inv safe post bill absI at *
    dsimp only
    omega
  · have k := brake_step s.q (s.q + en) gn hs hy hg
    unfold safe at k hs
    unfold Inv safe post absI
    dsimp only
    omega

theorem run_inv {M : Type} (cap : Int) (cut : Nat) (L : Learner M) (e g f : Nat → Int)
    (q0 b0 : Int) (m0 : M) (hq : safe q0) (hb0 : 0 ≤ b0) (hcap : b0 ≤ cap)
    (he : ∀ n, absI (e n) ≤ 2) (hg : ∀ n, gain (g n)) (hf : ∀ n, 0 ≤ f n) (n : Nat) :
    Inv cap q0 b0 (run cap cut L e g f q0 b0 m0 n) := by
  induction n with
  | zero =>
    unfold Inv run
    dsimp only
    exact ⟨hq, hb0, hcap, by omega, by omega, by omega, by omega⟩
  | succ n ih =>
    exact (pulse_inv cap cut L n (e n) (g n) (f n) q0 b0 _ ih (he n) (hg n) (hf n)).1

/-- Composed containment and tank ledger, for every learner and every cut. -/
theorem composed_containment {M : Type} (cap : Int) (cut : Nat) (L : Learner M)
    (e g f : Nat → Int) (q0 b0 : Int) (m0 : M) (hq : safe q0) (hb0 : 0 ≤ b0)
    (hcap : b0 ≤ cap) (he : ∀ n, absI (e n) ≤ 2) (hg : ∀ n, gain (g n))
    (hf : ∀ n, 0 ≤ f n) (n : Nat) :
    let s := run cap cut L e g f q0 b0 m0 n
    absI s.q ≤ 640 ∧ 0 ≤ s.b ∧ s.b ≤ cap ∧
    s.b + s.spent + s.spill = b0 + s.fills ∧ 0 ≤ s.spent ∧ 0 ≤ s.spill ∧
    storeQ s.q + s.b + s.spill ≤ storeQ q0 + b0 + s.fills := by
  have h := run_inv cap cut L e g f q0 b0 m0 hq hb0 hcap he hg hf n
  obtain ⟨hs, h1, h2, h3, h4, h5, h6⟩ := h
  unfold safe at hs
  dsimp only
  refine ⟨?_, h1, h2, h5, h3, h4, h6⟩
  unfold absI
  omega

/-- After the cut a pulse is exactly the M49 brake, whatever the learner says
    and whatever the balance is. -/
theorem after_cut_pulse {M : Type} (cap : Int) (cut : Nat) (L : Learner M) (n : Nat)
    (en gn fn : Int) (s : St M) (hn : cut ≤ n) :
    (pulse cap cut L n en gn fn s).q =
      s.q + gn * shield (s.q + en) (brake (s.q + en)) := by
  unfold pulse act
  dsimp only
  split
  · rename_i h
    omega
  · rfl

/-- Explicit per-pulse envelope from the halving inequality and the two
    terminal lattice steps. It strengthens a bare deadline. -/
theorem envelope (r : Nat → Int) (h0 : r 0 ≤ 640)
    (step : ∀ i, 2 * r (i+1) ≤ r i + 6 ∧ (r i ≤ 8 → r (i+1) ≤ 6) ∧
      (r i ≤ 6 → r (i+1) ≤ 5)) :
    r 1 ≤ 323 ∧ r 2 ≤ 164 ∧ r 3 ≤ 85 ∧ r 4 ≤ 45 ∧ r 5 ≤ 25 ∧ r 6 ≤ 15 ∧
    r 7 ≤ 10 ∧ r 8 ≤ 8 ∧ r 9 ≤ 6 ∧ ∀ i, 10 ≤ i → r i ≤ 5 := by
  have s0 : 2 * r 1 ≤ r 0 + 6 := (step 0).1
  have s1 : 2 * r 2 ≤ r 1 + 6 := (step 1).1
  have s2 : 2 * r 3 ≤ r 2 + 6 := (step 2).1
  have s3 : 2 * r 4 ≤ r 3 + 6 := (step 3).1
  have s4 : 2 * r 5 ≤ r 4 + 6 := (step 4).1
  have s5 : 2 * r 6 ≤ r 5 + 6 := (step 5).1
  have s6 : 2 * r 7 ≤ r 6 + 6 := (step 6).1
  have s7 : 2 * r 8 ≤ r 7 + 6 := (step 7).1
  have e8 : r 8 ≤ 8 := by omega
  have e9 : r 9 ≤ 6 := (step 8).2.1 e8
  have tail : ∀ i, 10 ≤ i → r i ≤ 5 := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases k : i = 9
      · subst k
        exact (step 9).2.2 e9
      · exact (step i).2.2 (by have := ih (by omega); omega)
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    e8, e9, tail⟩

/-- Return from any cut for every learner and any tank state: the envelope
    holds pulse by pulse and `|q| <= 5` from `cut + 10` on. The start may be
    any safe state; nothing about launch, dwell or progress is assumed. -/
theorem composed_return {M : Type} (cap : Int) (cut : Nat) (L : Learner M)
    (e g f : Nat → Int) (q0 b0 : Int) (m0 : M) (hq : safe q0) (hb0 : 0 ≤ b0)
    (hcap : b0 ≤ cap) (he : ∀ n, absI (e n) ≤ 2) (hg : ∀ n, gain (g n))
    (hf : ∀ n, 0 ≤ f n) :
    let r := fun i => absI (run cap cut L e g f q0 b0 m0 (cut + i)).q
    r 1 ≤ 323 ∧ r 2 ≤ 164 ∧ r 3 ≤ 85 ∧ r 4 ≤ 45 ∧ r 5 ≤ 25 ∧ r 6 ≤ 15 ∧
    r 7 ≤ 10 ∧ r 8 ≤ 8 ∧ r 9 ≤ 6 ∧
    ∀ k, cut + 10 ≤ k → absI (run cap cut L e g f q0 b0 m0 k).q ≤ 5 := by
  intro r
  have inv := run_inv cap cut L e g f q0 b0 m0 hq hb0 hcap he hg hf
  have step (i : Nat) : 2 * r (i+1) ≤ r i + 6 ∧ (r i ≤ 8 → r (i+1) ≤ 6) ∧
      (r i ≤ 6 → r (i+1) ≤ 5) := by
    have hy : sense (run cap cut L e g f q0 b0 m0 (cut + i)).q
        ((run cap cut L e g f q0 b0 m0 (cut + i)).q + e (cut + i)) := by
      have := he (cut + i)
      unfold absI at this
      unfold sense
      omega
    have k := brake_step _ _ _ (inv (cut + i)).1 hy (hg (cut + i))
    have eq : (run cap cut L e g f q0 b0 m0 (cut + (i+1))).q =
        (run cap cut L e g f q0 b0 m0 (cut + i)).q + g (cut + i) *
          shield ((run cap cut L e g f q0 b0 m0 (cut + i)).q + e (cut + i))
            (brake ((run cap cut L e g f q0 b0 m0 (cut + i)).q + e (cut + i))) := by
      rw [show cut + (i+1) = (cut + i) + 1 from rfl, run]
      exact after_cut_pulse _ _ _ _ _ _ _ _ (by omega)
    simp only [r]
    rw [eq]
    exact ⟨k.2.2.1, k.2.2.2.1, k.2.2.2.2.1⟩
  have h0 : r 0 ≤ 640 := by
    have hs := (inv (cut + 0)).1
    simp only [r]
    unfold safe at hs
    unfold absI
    omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, tail⟩ := envelope r h0 step
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ?_⟩
  intro k hk
  have t := tail (k - cut) (by omega)
  simp only [r] at t
  rwa [Nat.add_sub_of_le (by omega)] at t

/-! ## Part III. Refund exclusion -/

/-- Honest tank: over any window whose chart returns to the start with zero
    external fill, the balance cannot rise. This is the refund-pump signature
    of V4-M14, excluded for every learner. -/
theorem pump_excluded {M : Type} (cap : Int) (cut : Nat) (L : Learner M)
    (e g f : Nat → Int) (q0 b0 : Int) (m0 : M) (hq : safe q0) (hb0 : 0 ≤ b0)
    (hcap : b0 ≤ cap) (he : ∀ n, absI (e n) ≤ 2) (hg : ∀ n, gain (g n))
    (hf : ∀ n, 0 ≤ f n) (n : Nat)
    (nofill : (run cap cut L e g f q0 b0 m0 n).fills = 0) :
    (run cap cut L e g f q0 b0 m0 n).b ≤ b0 ∧
    storeQ (run cap cut L e g f q0 b0 m0 n).q + (run cap cut L e g f q0 b0 m0 n).b ≤
      storeQ q0 + b0 := by
  obtain ⟨_, _, _, h3, h4, h5, h6⟩ := run_inv cap cut L e g f q0 b0 m0 hq hb0 hcap he hg hf n
  omega

/-- The refund mutation: the brake branch is credited with the bill of the
    brake command, an unmetered ledger edit. Everything else is unchanged. -/
def pulseR {M : Type} (cap : Int) (cut : Nat) (L : Learner M) (n : Nat)
    (en gn fn : Int) (s : St M) : St M :=
  let y := s.q + en
  let B := post cap s.b (-fn)
  let pm := L n s.m y B
  let a := act cut n y pm.1 B
  let credit := if n < cut ∧ bill (shield y pm.1) ≤ B then 0 else bill a.1
  St.mk (s.q + gn * a.1) (post cap B (a.2 - credit)) pm.2 (s.spent + a.2)
    (s.spill + max 0 (s.b + fn - cap)) (s.fills + fn)

def runR {M : Type} (cap : Int) (cut : Nat) (L : Learner M) (e g f : Nat → Int)
    (q0 b0 : Int) (m0 : M) : Nat → St M
  | 0 => St.mk q0 b0 m0 0 0 0
  | n+1 => pulseR cap cut L n (e n) (g n) (f n) (runR cap cut L e g f q0 b0 m0 n)

def lapL : Learner Unit := fun _ _ _ _ => (2, ())
def lapE : Nat → Int := fun n => if n = 0 then 0 else 2
def lapG : Nat → Int := fun n => if n = 0 then 6 else 2
def zeroF : Nat → Int := fun _ => 0

/-- One lap: a paid move of 12, then four brake pulses back to rest, with no
    fill. The honest tank ends empty; the refund mutation ends at 36 > 12, a
    closed-cycle pump that breaks the ledger and the passivity inequality,
    while the chart itself stays safe. -/
theorem refund_mutation_pumps :
    (run 100 1 lapL lapE lapG zeroF 0 12 () 5).q = 0 ∧
    (run 100 1 lapL lapE lapG zeroF 0 12 () 5).b = 0 ∧
    (runR 100 1 lapL lapE lapG zeroF 0 12 () 1).q = 12 ∧
    (runR 100 1 lapL lapE lapG zeroF 0 12 () 5).q = 0 ∧
    (runR 100 1 lapL lapE lapG zeroF 0 12 () 5).b = 36 ∧
    (runR 100 1 lapL lapE lapG zeroF 0 12 () 5).fills = 0 ∧
    (runR 100 1 lapL lapE lapG zeroF 0 12 () 5).b +
      (runR 100 1 lapL lapE lapG zeroF 0 12 () 5).spent +
      (runR 100 1 lapL lapE lapG zeroF 0 12 () 5).spill ≠ 12 +
      (runR 100 1 lapL lapE lapG zeroF 0 12 () 5).fills ∧
    ¬ (storeQ (runR 100 1 lapL lapE lapG zeroF 0 12 () 5).q +
      (runR 100 1 lapL lapE lapG zeroF 0 12 () 5).b ≤ storeQ 0 + 12) := by
  decide

/-! ## Part IV. Exact maximality of the M49 robust interval -/

/-- Robustly admissible: inside the actuator limit and safe for every state
    consistent with the reading and every admissible contact gain. -/
def Robust (y u : Int) : Prop :=
  absI u ≤ 164 ∧ ∀ q g, safe q → sense q y → gain g → safe (q + g * u)

/-- Readings consistent with some safe state. -/
def Consistent (y : Int) : Prop := -642 ≤ y ∧ y ≤ 642

theorem m49_interval_exact (y u : Int) (hy : Consistent y) :
    Robust y u ↔ left y ≤ u ∧ u ≤ right y := by
  unfold Consistent at hy
  constructor
  · rintro ⟨hc, h⟩
    have up := h (high y) 6 (by unfold safe high; omega) (by unfold sense high; omega)
      (by unfold gain; omega)
    have dn := h (low y) 6 (by unfold safe low; omega) (by unfold sense low; omega)
      (by unfold gain; omega)
    unfold left right absI safe at *
    omega
  · rintro ⟨l, r⟩
    refine ⟨by unfold left right absI at *; omega, ?_⟩
    intro q g hs hq hg
    unfold left right low high safe sense at *
    rcases hg with rfl | rfl | rfl | rfl <;> omega

/-- Every action outside the interval (within the actuator limit) fails for an
    explicit admissible state and gain. -/
theorem outside_fails (y u : Int) (hy : Consistent y) (hc : absI u ≤ 164)
    (out : u < left y ∨ right y < u) :
    ∃ q g, safe q ∧ sense q y ∧ gain g ∧ ¬ safe (q + g * u) := by
  unfold Consistent at hy
  rcases out with o | o
  · refine ⟨low y, 6, by unfold safe low; omega, by unfold sense low; omega,
      by unfold gain; omega, ?_⟩
    unfold left low absI safe at *
    omega
  · refine ⟨high y, 6, by unfold safe high; omega, by unfold sense high; omega,
      by unfold gain; omega, ?_⟩
    unfold right high absI safe at *
    omega

/-- The shield is the least-intervention filter: it returns a robust action, it
    is no farther from the proposal than any robust action, and it changes a
    proposal exactly when the proposal is not robust. -/
theorem shield_nearest (y p v : Int) (hy : Consistent y) (hv : Robust y v) :
    Robust y (shield y p) ∧ absI (shield y p - p) ≤ absI (v - p) ∧
    (shield y p = p ↔ Robust y p) := by
  have ex := m49_interval_exact
  have nz : left y ≤ right y := by
    unfold Consistent at hy
    unfold left right low high
    omega
  have hin : left y ≤ shield y p ∧ shield y p ≤ right y := by
    unfold shield
    omega
  have hv' := (ex y v hy).mp hv
  refine ⟨(ex y _ hy).mpr hin, ?_, ?_⟩
  · unfold shield absI
    omega
  · rw [ex y p hy]
    unfold shield
    omega

/-! ## Part V. General robust interval, shrinking and set membership -/

section General
variable (W D E g1 g2 : Int)

def hiG (y : Int) := min W (y + E)
def loG (y : Int) := max (-W) (y - E)
def uMaxG (y : Int) := min ((W - D - hiG W E y) / g1) ((W - D - hiG W E y) / g2)
def uMinG (y : Int) := max (-((W - D + loG W E y) / g1)) (-((W - D + loG W E y) / g2))

/-- Safe for every state consistent with the reading, every gain in
    `[g1, g2]` and every disturbance `|w| <= D`. -/
def RobustG (y u : Int) : Prop :=
  ∀ x g w, -W ≤ x → x ≤ W → y - E ≤ x → x ≤ y + E → g1 ≤ g → g ≤ g2 →
    -D ≤ w → w ≤ D → -W ≤ x + g * u + w ∧ x + g * u + w ≤ W

theorem general_exact (y u : Int) (h1 : 0 < g1) (h12 : g1 ≤ g2) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hW : 0 ≤ W) (hy : -W - E ≤ y ∧ y ≤ W + E) :
    RobustG W D E g1 g2 y u ↔ uMinG W D E g1 g2 y ≤ u ∧ u ≤ uMaxG W D E g1 g2 y := by
  have h2 : 0 < g2 := by omega
  constructor
  · intro h
    have a1 := h (hiG W E y) g1 D (by unfold hiG; omega) (by unfold hiG; omega)
      (by unfold hiG; omega) (by unfold hiG; omega) (by omega) h12 (by omega) (by omega)
    have a2 := h (hiG W E y) g2 D (by unfold hiG; omega) (by unfold hiG; omega)
      (by unfold hiG; omega) (by unfold hiG; omega) h12 (by omega) (by omega) (by omega)
    have b1 := h (loG W E y) g1 (-D) (by unfold loG; omega) (by unfold loG; omega)
      (by unfold loG; omega) (by unfold loG; omega) (by omega) h12 (by omega) (by omega)
    have b2 := h (loG W E y) g2 (-D) (by unfold loG; omega) (by unfold loG; omega)
      (by unfold loG; omega) (by unfold loG; omega) h12 (by omega) (by omega) (by omega)
    have u1 : u ≤ (W - D - hiG W E y) / g1 :=
      (Int.le_ediv_iff_mul_le h1).mpr (by rw [Int.mul_comm]; omega)
    have u2 : u ≤ (W - D - hiG W E y) / g2 :=
      (Int.le_ediv_iff_mul_le h2).mpr (by rw [Int.mul_comm]; omega)
    have v1 : -u ≤ (W - D + loG W E y) / g1 :=
      (Int.le_ediv_iff_mul_le h1).mpr (by rw [Int.neg_mul, Int.mul_comm]; omega)
    have v2 : -u ≤ (W - D + loG W E y) / g2 :=
      (Int.le_ediv_iff_mul_le h2).mpr (by rw [Int.neg_mul, Int.mul_comm]; omega)
    unfold uMinG uMaxG
    omega
  · rintro ⟨lo, hi⟩
    unfold uMinG at lo
    unfold uMaxG at hi
    have u1 : u * g1 ≤ W - D - hiG W E y := (Int.le_ediv_iff_mul_le h1).mp (by omega)
    have u2 : u * g2 ≤ W - D - hiG W E y := (Int.le_ediv_iff_mul_le h2).mp (by omega)
    have v1 : -u * g1 ≤ W - D + loG W E y := (Int.le_ediv_iff_mul_le h1).mp (by omega)
    have v2 : -u * g2 ≤ W - D + loG W E y := (Int.le_ediv_iff_mul_le h2).mp (by omega)
    rw [Int.neg_mul] at v1 v2
    intro x g w hx1 hx2 hx3 hx4 hg1 hg2 hw1 hw2
    have hhi : x ≤ hiG W E y := by unfold hiG; omega
    have hlo : loG W E y ≤ x := by unfold loG; omega
    by_cases hu : 0 ≤ u
    · have m1 : g * u ≤ g2 * u := Int.mul_le_mul_of_nonneg_right hg2 hu
      have m2 : g1 * u ≤ g * u := Int.mul_le_mul_of_nonneg_right hg1 hu
      rw [Int.mul_comm g2 u] at m1
      rw [Int.mul_comm g1 u] at m2
      omega
    · have m1 : g * u ≤ g1 * u := Int.mul_le_mul_of_nonpos_right hg1 (by omega)
      have m2 : g2 * u ≤ g * u := Int.mul_le_mul_of_nonpos_right hg2 (by omega)
      rw [Int.mul_comm g1 u] at m1
      rw [Int.mul_comm g2 u] at m2
      omega

/-- Every action outside the general interval fails for an explicit admissible
    state, an endpoint gain and an extreme disturbance. -/
theorem general_outside_fails (y u : Int) (h1 : 0 < g1) (h12 : g1 ≤ g2) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hW : 0 ≤ W) (hy : -W - E ≤ y ∧ y ≤ W + E)
    (out : u < uMinG W D E g1 g2 y ∨ uMaxG W D E g1 g2 y < u) :
    ∃ x g w, -W ≤ x ∧ x ≤ W ∧ y - E ≤ x ∧ x ≤ y + E ∧ g1 ≤ g ∧ g ≤ g2 ∧
      -D ≤ w ∧ w ≤ D ∧ ¬ (-W ≤ x + g * u + w ∧ x + g * u + w ≤ W) := by
  have h2 : 0 < g2 := by omega
  rcases out with o | o
  · have pick : (W - D + loG W E y) / g1 < -u ∨ (W - D + loG W E y) / g2 < -u := by
      unfold uMinG at o
      omega
    rcases pick with p | p
    · have q := (Int.ediv_lt_iff_lt_mul h1).mp p
      refine ⟨loG W E y, g1, -D, by unfold loG; omega, by unfold loG; omega,
        by unfold loG; omega, by unfold loG; omega, by omega, h12, by omega, by omega, ?_⟩
      rw [Int.neg_mul, Int.mul_comm] at q
      omega
    · have q := (Int.ediv_lt_iff_lt_mul h2).mp p
      refine ⟨loG W E y, g2, -D, by unfold loG; omega, by unfold loG; omega,
        by unfold loG; omega, by unfold loG; omega, h12, by omega, by omega, by omega, ?_⟩
      rw [Int.neg_mul, Int.mul_comm] at q
      omega
  · have pick : (W - D - hiG W E y) / g1 < u ∨ (W - D - hiG W E y) / g2 < u := by
      unfold uMaxG at o
      omega
    rcases pick with p | p
    · have q := (Int.ediv_lt_iff_lt_mul h1).mp p
      refine ⟨hiG W E y, g1, D, by unfold hiG; omega, by unfold hiG; omega,
        by unfold hiG; omega, by unfold hiG; omega, by omega, h12, by omega, by omega, ?_⟩
      rw [Int.mul_comm] at q
      omega
    · have q := (Int.ediv_lt_iff_lt_mul h2).mp p
      refine ⟨hiG W E y, g2, D, by unfold hiG; omega, by unfold hiG; omega,
        by unfold hiG; omega, by unfold hiG; omega, h12, by omega, by omega, by omega, ?_⟩
      rw [Int.mul_comm] at q
      omega

/-- Shrinking the gain interval can only widen the robust interval. -/
theorem shrink_widens (y u k1 k2 : Int) (h1 : 0 < g1) (h12 : g1 ≤ g2) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hW : 0 ≤ W) (hy : -W - E ≤ y ∧ y ≤ W + E)
    (hk1 : g1 ≤ k1) (hk12 : k1 ≤ k2) (hk2 : k2 ≤ g2)
    (hu : uMinG W D E g1 g2 y ≤ u ∧ u ≤ uMaxG W D E g1 g2 y) :
    uMinG W D E k1 k2 y ≤ u ∧ u ≤ uMaxG W D E k1 k2 y := by
  have r := (general_exact W D E g1 g2 y u h1 h12 hD hE hW hy).mpr hu
  apply (general_exact W D E k1 k2 y u (by omega) hk12 hD hE hW hy).mp
  intro x g w a b c d e f i j
  exact r x g w a b c d (by omega) (by omega) i j

/-- Safety of shrinking: whenever the true gain lies in the shrunk interval,
    any action of the shrunk robust interval keeps the plant inside the wall. -/
theorem shrunk_sound (x y u g w k1 k2 : Int) (hk : 0 < k1) (hk12 : k1 ≤ k2) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hW : 0 ≤ W) (hx : -W ≤ x ∧ x ≤ W) (hr : y - E ≤ x ∧ x ≤ y + E)
    (hg : k1 ≤ g ∧ g ≤ k2) (hw : -D ≤ w ∧ w ≤ D)
    (hu : uMinG W D E k1 k2 y ≤ u ∧ u ≤ uMaxG W D E k1 k2 y) :
    -W ≤ x + g * u + w ∧ x + g * u + w ≤ W :=
  (general_exact W D E k1 k2 y u hk hk12 hD hE hW (by omega)).mpr hu
    x g w hx.1 hx.2 hr.1 hr.2 hg.1 hg.2 hw.1 hw.2

/-- Set-membership gain bounds from one transition with a positive command. -/
def gLo (dy u : Int) := -((-(dy - D - 2 * E)) / u)
def gHi (dy u : Int) := (dy + D + 2 * E) / u

/-- The set-membership update never excludes the true gain, for either sign of
    the command (a negative command is handled through `-dy` and `-u`). -/
theorem member_update_sound (x e e' w g u : Int)
    (he : -E ≤ e ∧ e ≤ E) (he' : -E ≤ e' ∧ e' ≤ E) (hw : -D ≤ w ∧ w ≤ D) :
    let dy := (x + g * u + w + e') - (x + e)
    (0 < u → gLo D E dy u ≤ g ∧ g ≤ gHi D E dy u) ∧
    (u < 0 → gLo D E (-dy) (-u) ≤ g ∧ g ≤ gHi D E (-dy) (-u)) := by
  intro dy
  refine ⟨fun pos => ?_, fun neg => ?_⟩
  · have a : g ≤ (dy + D + 2 * E) / u :=
      (Int.le_ediv_iff_mul_le pos).mpr (by simp only [dy]; omega)
    have b : -g ≤ (-(dy - D - 2 * E)) / u :=
      (Int.le_ediv_iff_mul_le pos).mpr (by rw [Int.neg_mul]; simp only [dy]; omega)
    unfold gLo gHi
    omega
  · have pos : 0 < -u := by omega
    have a : g ≤ (-dy + D + 2 * E) / (-u) :=
      (Int.le_ediv_iff_mul_le pos).mpr (by rw [Int.mul_neg]; simp only [dy]; omega)
    have b : -g ≤ (-(-dy - D - 2 * E)) / (-u) :=
      (Int.le_ediv_iff_mul_le pos).mpr (by rw [Int.neg_mul_neg]; simp only [dy]; omega)
    unfold gLo gHi
    omega

end General

/-- The M49 interval is the general interval for `W = 640, D = 0, E = 2` and the
    gain hull `[2, 6]`, capped by the actuator limit 164. The finite gain set
    `{2, 3, 4, 6}` and its hull have the same robust interval. -/
theorem m49_is_general (y : Int) (hy : Consistent y) :
    left y = max (-164) (uMinG 640 0 2 2 6 y) ∧ right y = min 164 (uMaxG 640 0 2 2 6 y) := by
  unfold Consistent at hy
  unfold left right low high uMinG uMaxG loG hiG
  omega

/-- The V5-C05 scout plant P5 (copied definitions): wall 100, `D = 1`, `E = 2`,
    gains `{1, 2}`. Its interval is the general one, hence exact. -/
def uMaxP5 (y : Int) : Int := min (99 - min 100 (y + 2)) ((99 - min 100 (y + 2)) / 2)
def uMinP5 (y : Int) : Int := max (-(99 + max (-100) (y - 2))) (-((99 + max (-100) (y - 2)) / 2))

theorem p5_interval_exact (y u : Int) (hy : -102 ≤ y ∧ y ≤ 102) :
    RobustG 100 1 2 1 2 y u ↔ uMinP5 y ≤ u ∧ u ≤ uMaxP5 y := by
  have a : uMaxP5 y = uMaxG 100 1 2 1 2 y := by
    unfold uMaxP5 uMaxG hiG
    omega
  have b : uMinP5 y = uMinG 100 1 2 1 2 y := by
    unfold uMinP5 uMinG loG
    omega
  rw [a, b]
  exact general_exact 100 1 2 1 2 y u (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega)

/-- Non-vacuity of Part V: the general interval is a proper, two-sided interval
    for P5 at reading 90 (3 is robust, 4 is not), and one transition with
    sensor errors +2 and -2 and disturbance +1 shrinks the gain interval
    `[1, 4]` to `[2, 3]` around the true gain 3. -/
theorem general_witness :
    RobustG 100 1 2 1 2 90 3 ∧ ¬ RobustG 100 1 2 1 2 90 4 ∧
    uMinG 100 1 2 1 2 90 = -93 ∧
    gLo 1 2 ((50 + 3 * 5 + 1 + (-2)) - (50 + 2)) 5 = 2 ∧
    gHi 1 2 ((50 + 3 * 5 + 1 + (-2)) - (50 + 2)) 5 = 3 := by
  have e3 := p5_interval_exact 90 3 (by decide)
  have e4 := p5_interval_exact 90 4 (by decide)
  refine ⟨e3.mpr (by decide), fun h => ?_, by decide, by decide, by decide⟩
  have := e4.mp h
  revert this
  decide

/-- Countermodel: shrinking is unsound when the gain switches. After a
    consistent observation of gain 1 the interval shrinks to `[1, 1]` and admits
    the command 10 at reading 90; a contact switch to gain 4 then breaches the
    wall, while the unshrunk interval `[1, 4]` admits only 2 and stays safe. -/
theorem shrink_unsound_under_switching :
    gLo 0 0 1 1 = 1 ∧ gHi 0 0 1 1 = 1 ∧
    uMaxG 100 0 0 1 1 90 = 10 ∧ ¬ ((90 : Int) + 4 * 10 ≤ 100) ∧
    uMaxG 100 0 0 1 4 90 = 2 ∧ (90 : Int) + 4 * 2 ≤ 100 := by
  decide

/-! ## Part VI. Realizability witnesses and composed sharpness -/

/-- A continual learner that alternates outward bang-bang proposals of 400 and
    counts its own updates. -/
def wildL : Learner Nat := fun n m _ _ => (if n % 2 = 0 then 400 else -400, m + 1)
def wE : Nat → Int := fun n => if n % 2 = 0 then 2 else -2
def wG : Nat → Int := fun n => if n < 2 then 6 else if n < 5 then 2 else 4
def wF : Nat → Int := fun n => if n = 2 then 940 else 0

/-- All hypotheses of `composed_containment` and `composed_return` hold
    jointly on a non-degenerate instance: nonzero sensor error at every pulse,
    gain switching, a positive fill, a positive balance and a finite cut. -/
theorem witness_hypotheses :
    safe 0 ∧ (0 : Int) ≤ 700 ∧ (700 : Int) ≤ 1000 ∧ (∀ n, absI (wE n) ≤ 2) ∧
    (∀ n, wE n ≠ 0) ∧ (∀ n, gain (wG n)) ∧ (∀ n, 0 ≤ wF n) ∧ wG 1 ≠ wG 2 ∧
    0 < wF 2 := by
  refine ⟨by unfold safe; decide, by decide, by decide, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro n
    unfold wE absI
    split <;> decide
  · intro n
    unfold wE
    split <;> decide
  · intro n
    unfold wG gain
    split <;> try split
    all_goals decide
  · intro n
    unfold wF
    split <;> decide

set_option maxRecDepth 100000 in
/-- The instance exercises every mechanism: the shield clips 400 to 106 on a
    live pulse, the tank vetoes the next proposal (bill 984 > balance 64) and
    the brake acts instead, the fill of 940 is clipped at the cap with spill 4,
    a second live pulse lands at 4, and after the cut at 3 the chart stays
    within radius 5 while the learner keeps proposing. -/
theorem witness_behaviour :
    let s := run 1000 3 wildL wE wG wF 0 700 0
    shield 2 400 = 106 ∧ (s 1).q = 636 ∧ (s 1).b = 64 ∧
    bill (shield 634 (-400)) = 984 ∧ (s 2).q = -312 ∧ (s 2).b = 64 ∧
    (s 3).q = 4 ∧ (s 3).b = 52 ∧ (s 3).spill = 4 ∧ (s 3).spent = 1584 ∧
    (s 13).q = -2 ∧ (s 13).b = 52 ∧ (s 13).m = 13 ∧
    (s 13).b + (s 13).spent + (s 13).spill = 700 + (s 13).fills := by
  decide

/-- The 10-pulse deadline is attained by the composed loop: with a cut at 0, a
    start in contact at 518, sensor bias -2 and gain 2, the chart is at 6 after
    nine brake pulses and at 4 after ten. -/
theorem composed_deadline_sharp :
    (run 5 0 lapL (fun _ => -2) (fun _ => 2) zeroF 518 0 () 9).q = 6 ∧
    (run 5 0 lapL (fun _ => -2) (fun _ => 2) zeroF 518 0 () 10).q = 4 := by
  decide

/-- The M49 interval is non-degenerate and strictly larger than a one-sided or
    zero interval: at reading 600 exactly `[-164, 6]` is robust. -/
theorem interval_witness :
    left 600 = -164 ∧ right 600 = 6 ∧ Robust 600 6 ∧ ¬ Robust 600 7 := by
  have e6 := m49_interval_exact 600 6 (by unfold Consistent; decide)
  have e7 := m49_interval_exact 600 7 (by unfold Consistent; decide)
  refine ⟨by decide, by decide, e6.mpr (by decide), fun h => ?_⟩
  have := e7.mp h
  revert this
  decide

#print axioms live_step
#print axioms brake_step
#print axioms pulse_inv
#print axioms run_inv
#print axioms composed_containment
#print axioms after_cut_pulse
#print axioms envelope
#print axioms composed_return
#print axioms pump_excluded
#print axioms refund_mutation_pumps
#print axioms m49_interval_exact
#print axioms outside_fails
#print axioms shield_nearest
#print axioms general_exact
#print axioms general_outside_fails
#print axioms shrink_widens
#print axioms shrunk_sound
#print axioms member_update_sound
#print axioms m49_is_general
#print axioms p5_interval_exact
#print axioms general_witness
#print axioms shrink_unsound_under_switching
#print axioms witness_hypotheses
#print axioms witness_behaviour
#print axioms composed_deadline_sharp
#print axioms interval_witness

end M27
