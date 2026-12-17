import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# V8-M24 • Public ExecWitness release boundary

All information quantities use natural logarithms. M is a membership bit, B the
existing view (header, mask, and optionally a prior public transcript), and A
the *joint* auxiliary field. A row of K may be arbitrary on an impossible (B,M).
In the gate model the public schedule fixes the header before sealing. Secret,
independent uniform pads are modelled by counting all salts, conditional on the
raw payload. The private tag function is a parameter. No property of SHA-256
is assumed except explicit pairwise separation where needed.
-/

namespace V8M24
open Finset
noncomputable section

def Law {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def bern (r : ℝ) (m : Bool) : ℝ := if m then r else 1 - r

theorem bern_law {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) : Law (bern r) := by
  refine ⟨?_, by simp [bern]⟩
  intro m
  cases m
  · exact sub_nonneg.mpr hi
  · exact lo

section Information
variable {B A : Type} [Fintype B] [Fintype A]

def mix {X : Type} (π : Bool → ℝ) (W : Bool → X → ℝ) (x : X) :=
  ∑ m, π m * W m x

def info (π : Bool → ℝ) (W : Bool → B → ℝ) :=
  ∑ m, ∑ b, π m * W m b * Real.log (W m b / mix π W b)

def joinView (W : Bool → B → ℝ) (K : B → Bool → A → ℝ) (m : Bool) (z : B × A) :=
  W m z.1 * K z.1 m z.2

def givenView (π : Bool → ℝ) (W : Bool → B → ℝ) (K : B → Bool → A → ℝ)
    (b : B) (a : A) := mix π (joinView W K) (b, a) / mix π W b

/-- D(K(b,m) || P(A | b)) is used only on supported inputs. -/
def rel (p q : A → ℝ) := ∑ a, p a * Real.log (p a / q a)

def condInfo (π : Bool → ℝ) (W : Bool → B → ℝ) (K : B → Bool → A → ℝ) :=
  ∑ m, ∑ b, π m * W m b * rel (K b m) (givenView π W K b)

/-- Conditional independence on support, without a full-support assumption. -/
def Factors (π : Bool → ℝ) (W : Bool → B → ℝ) (K : B → Bool → A → ℝ) : Prop :=
  ∀ m b, 0 < π m * W m b → ∀ a, K b m a = givenView π W K b a

private theorem strict_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    x - y < x * Real.log (x / y) := by
  rcases hx.eq_or_lt with he | h
  · rw [← he]
    simpa using hy
  have t := Real.log_lt_sub_one_of_pos (div_pos hy h)
    (fun e => hne ((div_eq_one_iff_eq h.ne').mp e).symm)
  rw [Real.log_div hy.ne' h.ne'] at t
  have u := mul_lt_mul_of_pos_left t h
  rw [mul_sub x (y / x), mul_div_cancel₀ _ h.ne', mul_one] at u
  rw [Real.log_div h.ne' hy.ne']
  linarith

/-- Gibbs inequality including unused output columns and its equality case. -/
theorem rel_sharp {p q : A → ℝ} (hp : Law p) (hq : Law q)
    (hs : ∀ a, 0 < p a → 0 < q a) :
    0 ≤ rel p q ∧ (rel p q = 0 ↔ ∀ a, p a = q a) := by
  let g (a : A) := p a * Real.log (p a / q a) - (p a - q a)
  have strict (a) (hne : p a ≠ q a) : 0 < g a := by
    have pos : 0 < q a := by
      rcases (hp.1 a).eq_or_lt with h | h
      · exact (hq.1 a).lt_of_ne (by rw [← h] at hne; exact hne)
      · exact hs a h
    exact sub_pos.mpr (strict_gap (hp.1 a) pos hne)
  have nn (a) : 0 ≤ g a := by
    by_cases h : p a = q a
    · simp [g, h]
    · exact (strict a h).le
  have eq : rel p q = ∑ a, g a := by
    simp only [g, rel, sum_sub_distrib, hp.2, hq.2, sub_self, sub_zero]
  rw [eq]
  refine ⟨sum_nonneg (fun a _ => nn a), ?_, ?_⟩
  · intro hz a
    have e := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp hz a (mem_univ a)
    exact by_contra fun h => (strict a h).ne' e
  · intro h
    exact sum_eq_zero fun i _ => by simp [g, h i]

variable {π : Bool → ℝ} {W : Bool → B → ℝ} {K : B → Bool → A → ℝ}

theorem join_law (hw : ∀ m, Law (W m)) (hk : ∀ b m, Law (K b m)) (m) :
    Law (joinView W K m) := by
  refine ⟨fun z => mul_nonneg ((hw m).1 z.1) ((hk z.1 m).1 z.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joinView, ← mul_sum, fun b => (hk b m).2, mul_one, (hw m).2]

theorem mix_dominates (hp : Law π) (hw : ∀ m, Law (W m)) (m b) :
    π m * W m b ≤ mix π W b :=
  single_le_sum (f := fun i => π i * W i b)
    (fun i _ => mul_nonneg (hp.1 i) ((hw i).1 b)) (mem_univ m)

theorem given_law (hp : Law π) (hw : ∀ m, Law (W m)) (hk : ∀ b m, Law (K b m))
    {b : B} (hb : 0 < mix π W b) : Law (givenView π W K b) := by
  refine ⟨fun a => div_nonneg (sum_nonneg fun m _ =>
    mul_nonneg (hp.1 m) ((join_law hw hk m).1 (b,a))) hb.le, ?_⟩
  unfold givenView
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  apply (div_eq_one_iff_eq hb.ne').mpr
  unfold mix
  rw [sum_comm]
  simp only [joinView, ← mul_sum, fun m => (hk b m).2, mul_one]

/-- A supported secret row cannot put weight on a null conditional column. -/
theorem given_support (hp : Law π) (hw : ∀ m, Law (W m)) (hk : ∀ b m, Law (K b m))
    {b : B} {m : Bool} (h : 0 < π m * W m b) {a : A} (ha : 0 < K b m a) :
    0 < givenView π W K b a := by
  apply div_pos _ (h.trans_le (mix_dominates hp hw m b))
  apply lt_of_lt_of_le _ (mix_dominates hp (join_law hw hk) m (b,a))
  simpa only [joinView, mul_assoc] using mul_pos h ha

private theorem supported_rel (hp : Law π) (hw : ∀ m, Law (W m))
    (hk : ∀ b m, Law (K b m)) (m b) :
    0 ≤ π m * W m b * rel (K b m) (givenView π W K b) ∧
    (π m * W m b * rel (K b m) (givenView π W K b) = 0 ↔
      0 < π m * W m b → ∀ a, K b m a = givenView π W K b a) := by
  rcases (mul_nonneg (hp.1 m) ((hw m).1 b)).eq_or_lt with he | h
  · simp [← he]
  have t := rel_sharp (hk b m) (given_law hp hw hk (h.trans_le (mix_dominates hp hw m b)))
    (fun _ ha => given_support hp hw hk h ha)
  exact ⟨mul_nonneg h.le t.1, by simp [mul_eq_zero, h.ne', h, t.2]⟩

theorem condInfo_nonneg (hp : Law π) (hw : ∀ m, Law (W m)) (hk : ∀ b m, Law (K b m)) :
    0 ≤ condInfo π W K :=
  sum_nonneg fun m _ => sum_nonneg fun b _ => (supported_rel hp hw hk m b).1

theorem condInfo_zero_iff (hp : Law π) (hw : ∀ m, Law (W m)) (hk : ∀ b m, Law (K b m)) :
    condInfo π W K = 0 ↔ Factors π W K := by
  constructor
  · intro h m b
    have e := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ =>
      (supported_rel hp hw hk i j).1)).mp h m (mem_univ m)
    exact (supported_rel hp hw hk m b).2.mp
      ((sum_eq_zero_iff_of_nonneg fun j _ => (supported_rel hp hw hk m j).1).mp e b (mem_univ b))
  · intro h
    exact sum_eq_zero fun m _ => sum_eq_zero fun b _ =>
      (supported_rel hp hw hk m b).2.mpr (h m b)

private theorem chain_cell (hp : Law π) (hw : ∀ m, Law (W m)) (hk : ∀ b m, Law (K b m))
    (m b a) :
    π m * joinView W K m (b,a) *
        Real.log (joinView W K m (b,a) / mix π (joinView W K) (b,a)) =
      π m * W m b * Real.log (W m b / mix π W b) * K b m a +
      π m * W m b * (K b m a * Real.log (K b m a / givenView π W K b a)) := by
  rcases (mul_nonneg (hp.1 m) ((hw m).1 b)).eq_or_lt with he | h
  · simp only [joinView, ← mul_assoc, ← he, zero_mul, add_zero]
  rcases ((hk b m).1 a).eq_or_lt with he | ha
  · simp [joinView, ← he]
  have w : 0 < W m b := ((hw m).1 b).lt_of_ne (fun e => by simp [← e] at h)
  have v := h.trans_le (mix_dominates hp hw m b)
  have j := lt_of_lt_of_le (mul_pos h ha)
    (show π m * W m b * K b m a ≤ mix π (joinView W K) (b,a) by
      rw [mul_assoc]; exact mix_dominates hp (join_law hw hk) m (b,a))
  have jw : 0 < joinView W K m (b,a) := mul_pos w ha
  rw [Real.log_div jw.ne' j.ne', Real.log_div w.ne' v.ne',
    Real.log_div ha.ne' (given_support hp hw hk h ha).ne', givenView, Real.log_div j.ne' v.ne']
  simp only [joinView, Real.log_mul w.ne' ha.ne']
  ring

theorem wire_chain_rule (hp : Law π) (hw : ∀ m, Law (W m)) (hk : ∀ b m, Law (K b m)) :
    info π (joinView W K) = info π W + condInfo π W K := by
  unfold info condInfo
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [chain_cell hp hw hk, sum_add_distrib, ← mul_sum, (hk b m).2, mul_one, rel]

/-- No incremental Shannon leakage iff A is independent of M conditional on B.
This does not require the original view B itself to hide M. -/
theorem wire_zero_increment_iff (hp : Law π) (hw : ∀ m, Law (W m))
    (hk : ∀ b m, Law (K b m)) :
    info π (joinView W K) = info π W ↔ Factors π W K := by
  rw [wire_chain_rule hp hw hk, add_eq_left, condInfo_zero_iff hp hw hk]

theorem common_info_zero (hp : Law π) (h : ∀ m b, W m b = W false b) : info π W = 0 := by
  have hm (b) : mix π W b = W false b := by
    unfold mix
    conv_lhs => enter [2, i]; rw [h i b]
    rw [← sum_mul, hp.2, one_mul]
  exact sum_eq_zero fun m _ => sum_eq_zero fun b _ => by rw [hm, h m b]; simp

omit [Fintype A] in
/-- Division-free criterion. Both sides vanish on impossible inputs. -/
theorem factors_cross_iff (hp : Law π) (hw : ∀ m, Law (W m)) :
    Factors π W K ↔ ∀ m b a,
      π m * W m b * K b m a * mix π W b =
      π m * W m b * mix π (joinView W K) (b,a) := by
  constructor
  · intro f m b a
    rcases (mul_nonneg (hp.1 m) ((hw m).1 b)).eq_or_lt with he | h
    · simp [← he]
    rw [mul_assoc, (eq_div_iff (h.trans_le (mix_dominates hp hw m b)).ne').mp (f m b h a)]
  · intro f m b h a
    apply (eq_div_iff (h.trans_le (mix_dominates hp hw m b)).ne').mpr
    exact mul_left_cancel₀ h.ne' (by rw [← mul_assoc]; exact f m b a)

/-- A release computed from the existing view alone costs no new information. -/
theorem postprocess_zero (hp : Law π) (hw : ∀ m, Law (W m))
    (q : B → A → ℝ) (hq : ∀ b, Law (q b)) :
    info π (joinView W (fun b _ => q b)) = info π W := by
  apply (wire_zero_increment_iff hp hw (fun b _ => hq b)).mpr
  apply (factors_cross_iff hp hw).mpr
  intro m b a
  simp only [mix, joinView, ← mul_assoc, ← sum_mul]
  ring

end Information

section Binary
variable {B : Type} [Fintype B]

def entropy (π : Bool → ℝ) := ∑ m, π m * Real.log (1 / π m)

theorem fair_entropy : entropy (bern (1/2)) = Real.log 2 := by
  norm_num [entropy, bern]
  ring

/-- Disjoint rows transfer the entire prior entropy, even at the endpoints. -/
theorem separated_info (π : Bool → ℝ) {W : Bool → B → ℝ} (hw : ∀ m, Law (W m))
    (sep : ∀ m b, 0 < W m b → W (!m) b = 0) :
    info π W = entropy π := by
  refine sum_congr rfl fun m _ => ?_
  have cell (b) : π m * W m b * Real.log (W m b / mix π W b) =
      π m * Real.log (1 / π m) * W m b := by
    rcases ((hw m).1 b).eq_or_lt with he | h
    · simp [← he]
    have hm : mix π W b = π m * W m b := by
      have t := sep m b h
      cases m <;> simp only [Bool.not_false, Bool.not_true] at t <;> simp [mix, t]
    rw [hm, mul_comm (π m) (W m b), div_mul_eq_div_div, div_self h.ne']
    ring
  simp only [cell, ← mul_sum, (hw m).2, mul_one]

def atom [DecidableEq B] (v b : B) : ℝ := if b = v then 1 else 0

theorem atom_law [DecidableEq B] (v : B) : Law (atom v) := by
  refine ⟨fun b => ?_, by simp [atom]⟩
  unfold atom
  split <;> norm_num

def flat (B : Type) [Fintype B] (_ : Bool) (_ : B) := 1 / (Fintype.card B : ℝ)

theorem flat_pos [Nonempty B] (m) (b : B) : 0 < flat B m b := by
  unfold flat
  positivity

theorem flat_law [Nonempty B] (m) : Law (flat B m) := by
  refine ⟨fun b => (flat_pos m b).le, ?_⟩
  simp [flat, Fintype.card_ne_zero]

theorem flat_zero {π : Bool → ℝ} (hp : Law π) : info π (flat B) = 0 :=
  common_info_zero hp fun _ _ => rfl

end Binary

section Hash
variable {G T : Type} [AddCommGroup G] [DecidableEq T]

/-- H takes the recovered pad first, then the proposed packed payload.
For the 256-bit XOR group subtraction and addition coincide. -/
def candidate (H : G → G → T) (d : Bool → G) (c : G) (m : Bool) :=
  H (c - d m) (d m)

omit [DecidableEq T] in
theorem honest_candidate (H : G → G → T) (d : Bool → G) (s : G) (m : Bool) :
    candidate H d (s + d m) m = H s (d m) := by simp [candidate]

/-- A published tag is an atom conditional on the mask and the guessed world. -/
def hashField (H : G → G → T) (d : Bool → G) (c : G) (m : Bool) :=
  atom (candidate H d c m)

/-- Evaluate both candidates. An ambiguous or invalid observation has no verdict. -/
def twoChecks (H : G → G → T) (d : Bool → G) (c : G) (tag : T) : Option Bool :=
  match decide (tag = candidate H d c false), decide (tag = candidate H d c true) with
  | true, false => some false
  | false, true => some true
  | _, _ => none

theorem twoChecks_exact (H : G → G → T) (d : Bool → G) (c : G) :
    (∀ m, twoChecks H d c (candidate H d c m) = some m) ↔
      candidate H d c false ≠ candidate H d c true := by
  constructor
  · intro h e
    have t := h false
    rw [e, h true] at t
    contradiction
  · intro h m
    cases m <;> simp [twoChecks, h, Ne.symm h]

omit [DecidableEq T] in
/-- Collision at even one mask precludes any universally correct decoder.
Uniform pads give that mask positive mass in both worlds. -/
theorem collision_obstruction (H : G → G → T) (d : Bool → G) (c : G)
    (hc : candidate H d c false = candidate H d c true) :
    ¬ ∃ f : G → T → Bool, ∀ m s, f (s + d m) (H s (d m)) = m := by
  rintro ⟨f, hf⟩
  have h (m) : f c (candidate H d c m) = m := by
    simpa only [candidate, sub_add_cancel] using hf m (c - d m)
  have t := h false
  rw [hc, h true] at t
  contradiction

variable [Fintype G] [Fintype T]

/-- At a fixed public header, just ONE unequal pair suffices for positive leakage.
Conversely collisions at every mask make this deterministic side field harmless. -/
theorem hash_zero_iff {π : Bool → ℝ} (hp : Law π) (pos : ∀ m, 0 < π m)
    (H : G → G → T) (d : Bool → G) :
    info π (joinView (flat G) (hashField H d)) = 0 ↔
      ∀ c, candidate H d c false = candidate H d c true := by
  constructor
  · intro hz c
    have f := (wire_zero_increment_iff hp flat_law
      (show ∀ c m, Law (hashField H d c m) from fun _ _ => atom_law _)).mp
        (hz.trans (flat_zero hp).symm)
    have e := (f false c (mul_pos (pos false) (flat_pos false c)) (candidate H d c false)).trans
      (f true c (mul_pos (pos true) (flat_pos true c)) (candidate H d c false)).symm
    by_contra h
    simp [hashField, atom, h] at e
  · intro h
    apply common_info_zero hp
    rintro (_ | _) ⟨c, a⟩
    · rfl
    · simp [joinView, flat, hashField, h c]

theorem one_mask_leaks {π : Bool → ℝ} (hp : Law π) (pos : ∀ m, 0 < π m)
    (H : G → G → T) (d : Bool → G) (c : G)
    (hne : candidate H d c false ≠ candidate H d c true) :
    0 < info π (joinView (flat G) (hashField H d)) := by
  have hk : ∀ b m, Law (hashField H d b m) := fun _ _ => atom_law _
  refine lt_of_le_of_ne ?_ (Ne.symm fun h => hne ((hash_zero_iff hp pos H d).mp h c))
  rw [wire_chain_rule hp flat_law hk, flat_zero hp, zero_add]
  exact condInfo_nonneg hp flat_law hk

/-- Exact two-candidate obstruction. Separation is local to these candidates
at equal masks, never a global injectivity hypothesis on the hash. -/
theorem published_hash_breaks_secrecy {π : Bool → ℝ} (hp : Law π) (pos : ∀ m, 0 < π m)
    (H : G → G → T) (d : Bool → G)
    (sep : ∀ c, candidate H d c false ≠ candidate H d c true) :
    (∀ m s, twoChecks H d (s + d m) (H s (d m)) = some m) ∧
    info π (flat G) = 0 ∧
    info π (joinView (flat G) (hashField H d)) = entropy π ∧
    0 < info π (joinView (flat G) (hashField H d)) := by
  refine ⟨?_, flat_zero hp, ?_, one_mask_leaks hp pos H d 0 (sep 0)⟩
  · intro m s
    simpa only [honest_candidate] using (twoChecks_exact H d (s + d m)).mpr (sep _) m
  · refine separated_info π (join_law flat_law (fun _ _ => atom_law _)) ?_
    rintro m ⟨c, a⟩ h
    have e : a = candidate H d c m := by
      by_contra hn
      simp [joinView, hashField, atom, hn] at h
    cases m <;> simp [joinView, hashField, atom, e, sep c, Ne.symm (sep c)]

omit [Fintype G] [Fintype T] in
/-- Any perfect classifier must agree with the two comparisons at every
realizable observation. Its behavior off that support is unconstrained. -/
theorem decoder_unique_on_support (H : G → G → T) (d : Bool → G)
    (sep : ∀ c, candidate H d c false ≠ candidate H d c true)
    (f : G → T → Option Bool) :
    (∀ m s, f (s + d m) (H s (d m)) = some m) ↔
    ∀ c m, f c (candidate H d c m) = twoChecks H d c (candidate H d c m) := by
  constructor
  · intro hf c m
    rw [(twoChecks_exact H d c).mpr (sep c) m]
    simpa only [sub_add_cancel, candidate] using hf m (c - d m)
  · intro hf m s
    have e := hf (s + d m) m
    rw [(twoChecks_exact H d _).mpr (sep _) m, honest_candidate] at e
    exact e

/-- Exact intermediate regime: every separated mask contributes the full
prior entropy weighted by its mass, and every collision contributes zero. -/
theorem hash_information_exact {π : Bool → ℝ} (hp : Law π)
    (H : G → G → T) (d : Bool → G) :
    info π (joinView (flat G) (hashField H d)) =
      (∑ c, if candidate H d c false = candidate H d c true then (0 : ℝ)
        else 1 / Fintype.card G) * entropy π := by
  let u := 1 / (Fintype.card G : ℝ)
  have hu : u ≠ 0 := (flat_pos false (0 : G)).ne'
  have scale (c : G) (a : T) :
      mix π (joinView (flat G) (hashField H d)) (c,a) = u * mix π (hashField H d c) a := by
    unfold mix
    rw [mul_sum]
    exact sum_congr rfl fun m _ => by simp only [joinView, flat, u]; ring
  have part (c : G) : info π (hashField H d c) =
      if candidate H d c false = candidate H d c true then 0 else entropy π := by
    split
    · rename_i e
      apply common_info_zero hp
      intro m a
      cases m <;> simp [hashField, e]
    · rename_i e
      apply separated_info π (fun _ => atom_law _)
      intro m a h
      have ha : a = candidate H d c m := by
        by_contra hn
        simp [atom, hn] at h
      cases m <;> simp [atom, ha, e, Ne.symm e]
  trans ∑ c, u * info π (hashField H d c)
  · unfold info
    simp only [Fintype.sum_prod_type, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun m _ => sum_congr rfl fun a _ => ?_
    rw [scale]
    simp only [joinView, flat, u, mul_div_mul_left _ _ hu]
    ring
  · rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [part]
    split <;> simp [u]

end Hash

section Gate

/-- uint8 opcode and uint32 sequence, interpreted in network byte order. -/
abbrev Header := Fin 256 × Fin (2^32)
abbrev Block := Fin 256 → ZMod 2
abbrev Wire := Header × Block

theorem wire_alphabet : Fintype.card Wire = 256^37 := by
  simp only [Wire, Header, Block, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    ZMod.card]
  norm_num

structure AuditFrame (G T : Type) where
  header : Header
  masked : G
  commitment : T

variable {G T : Type}

def publicRelease (expected : Header) (f : AuditFrame G T) : Option (Header × G) :=
  if f.header = expected then some (expected, f.masked) else none

theorem release_iff (h : Header) (f : AuditFrame G T) (w : Header × G) :
    publicRelease h f = some w ↔ f.header = h ∧ (h, f.masked) = w := by
  by_cases e : f.header = h <;> simp [publicRelease, e]

theorem audit_field_erased (h : Header) (f : AuditFrame G T) (tag : T) :
    publicRelease h { f with commitment := tag } = publicRelease h f := rfl

theorem reject_header (h : Header) (f : AuditFrame G T) (bad : f.header ≠ h) :
    publicRelease h f = none := by simp [publicRelease, bad]

variable [AddCommGroup G]

def sealFrame (h : Header) (H : G → G → T) (s d : G) : AuditFrame G T :=
  ⟨h, s + d, H s d⟩

/-- The private operation verifies recovered payload and tag. -/
def opens (H : G → G → T) (f : AuditFrame G T) (s expected : G) : Prop :=
  f.masked - s = expected ∧ H s (f.masked - s) = f.commitment

theorem private_opening (h : Header) (H : G → G → T) (s d x : G) :
    opens H (sealFrame h H s d) s x ↔ d = x := by
  simp [opens, sealFrame, add_comm s d]

theorem public_projection (h : Header) (H : G → G → T) (s d : G) :
    publicRelease h (sealFrame h H s d) = some (h, s + d) := by simp [publicRelease, sealFrame]

variable [Fintype G] [DecidableEq G]

theorem salt_fiber (h : Header) (H : G → G → T) (d c : G) :
    (univ.filter fun s => publicRelease h (sealFrame h H s d) = some (h,c)) = {c - d} := by
  ext s
  simp [public_projection, eq_sub_iff_add_eq]

/-- With the audit tag appended, the unique salt in a mask fiber either
survives or disappears. This derives the deterministic candidate kernel
directly from the sealed frame. -/
theorem tagged_fiber [DecidableEq T] (h : Header) (H : G → G → T) (d : Bool → G)
    (m : Bool) (c : G) (a : T) :
    ((univ.filter fun s => publicRelease h (sealFrame h H s (d m)) = some (h,c) ∧
      (sealFrame h H s (d m)).commitment = a).card : ℝ) = hashField H d c m a := by
  rw [← filter_filter, salt_fiber, filter_singleton]
  by_cases e : a = candidate H d c m
  · subst a
    simp [hashField, atom, candidate, sealFrame]
  · have ne : H (c - d m) (d m) ≠ a := Ne.symm e
    simp [hashField, atom, e, sealFrame, ne]

/-- D may depend arbitrarily on membership. The inner count draws a fresh
uniform salt independently, even after conditioning on the packed payload. -/
def gateLaw (h : Header) (H : G → G → T) (D : Bool → G → ℝ) (m : Bool) (w : Header × G) :=
  ∑ d, D m d * (((univ.filter fun s => publicRelease h (sealFrame h H s d) = some w).card : ℝ) /
    Fintype.card G)

theorem gate_row (h : Header) (H : G → G → T) {D : Bool → G → ℝ}
    (hd : ∀ m, Law (D m)) (m) (b : Header) (c : G) :
    gateLaw h H D m (b,c) = if h = b then flat G m c else 0 := by
  by_cases e : h = b
  · subst b
    simp only [gateLaw, salt_fiber, card_singleton, Nat.cast_one, ← sum_mul, (hd m).2,
      one_mul, ite_true, flat]
  · simp [gateLaw, public_projection, e]

theorem gate_law (h : Header) (H : G → G → T) {D : Bool → G → ℝ}
    (hd : ∀ m, Law (D m)) (m) : Law (gateLaw h H D m) := by
  constructor
  · rintro ⟨b, c⟩
    rw [gate_row h H hd]
    split
    · exact (flat_pos m c).le
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    rw [sum_eq_single h]
    · simpa only [gate_row h H hd, ite_true] using (flat_law (B := G) m).2
    · intro b _ hb
      simp [gate_row h H hd, Ne.symm hb]
    · simp

/-- The public gate reveals only the scheduled wire. The last equivalence
describes an extension of this gate by any *joint* auxiliary channel. -/
theorem public_release_gate_sound {π : Bool → ℝ} (hp : Law π)
    (h : Header) (H : G → G → T) {D : Bool → G → ℝ} (hd : ∀ m, Law (D m))
    {A : Type} [Fintype A] {K : Header × G → Bool → A → ℝ} (hk : ∀ b m, Law (K b m)) :
    (∀ s d, publicRelease h (sealFrame h H s d) = some (h, s + d)) ∧
    (∀ m, Law (gateLaw h H D m)) ∧ info π (gateLaw h H D) = 0 ∧
    (info π (joinView (gateLaw h H D) K) = 0 ↔ Factors π (gateLaw h H D) K) := by
  have hz : info π (gateLaw h H D) = 0 := by
    apply common_info_zero hp
    rintro m ⟨b,c⟩
    rw [gate_row h H hd, gate_row h H hd]
    rfl
  exact ⟨public_projection h H, gate_law h H hd, hz, by
    rw [← hz]
    exact wire_zero_increment_iff hp (gate_law h H hd) hk⟩

end Gate

section Witnesses

/-- The same reasoning covers any fixed number of frames. G is the whole
vector of pads, so its uniform law requires fresh independent coordinates. -/
theorem fresh_vector_zero (n : ℕ) {π : Bool → ℝ} (hp : Law π)
    {T : Type} (H : (Fin n → Block) → (Fin n → Block) → T)
    {D : Bool → (Fin n → Block) → ℝ} (hd : ∀ m, Law (D m)) (h : Header) :
    info π (gateLaw h H D) = 0 :=
  (public_release_gate_sound hp h H hd (K := fun _ _ => atom true)
    (fun _ _ => atom_law true)).2.2.1

def bitRaw (m : Bool) : Block := if m then fun _ => 1 else 0

/-- Two distinct packed values, public opcode 7, sequence 19, prior 1/3. -/
theorem witness_wire_37 (H : Block → Block → Block) :
    bitRaw false ≠ bitRaw true ∧
    info (bern (1/3)) (gateLaw (7,19) H (fun m => atom (bitRaw m))) = 0 := by
  constructor
  · intro he
    simpa [bitRaw] using congrFun he 0
  · exact (public_release_gate_sound (bern_law (by norm_num) (by norm_num)) (7,19) H
      (D := fun m => atom (bitRaw m)) (fun _ => atom_law _) (K := fun _ _ => atom false)
      (fun _ _ => atom_law _)).2.2.1

/-- A pair of opposed payloads, prior 4/5 and a uniform 512-bit pad vector. -/
theorem witness_two_fresh :
    info (bern (4/5)) (gateLaw (3,42) (fun s _ : Fin 2 → Block => s)
      (fun m => atom (fun i => bitRaw (if i = 0 then m else !m)))) = 0 :=
  fresh_vector_zero 2 (bern_law (by norm_num) (by norm_num)) _ (fun _ => atom_law _) _

/-- Repeated addition of the same pad exposes the difference exactly. -/
theorem reuse_obstruction (s : Block) (m : Bool) :
    (s + bitRaw m) - (s + bitRaw false) = bitRaw m ∧
    ((s + bitRaw m) - (s + bitRaw false) = 0 ↔ m = false) := by
  have e : (s + bitRaw m) - (s + bitRaw false) = bitRaw m := by
    rw [show bitRaw false = 0 from rfl, add_zero, add_sub_cancel_left]
  refine ⟨e, ?_⟩
  rw [e]
  cases m
  · simp [bitRaw]
  · have h : bitRaw true ≠ 0 := by
      intro he
      simpa [bitRaw] using congrFun he 0
    simp [h]

/-- An informative header is still informative when the side field only echoes it. -/
theorem header_obstruction :
    info (bern (1/2)) (joinView (fun m => atom m) (fun b _ => atom b)) = Real.log 2 := by
  rw [postprocess_zero (bern_law (by norm_num) (by norm_num)) atom_law atom atom_law,
    separated_info _ atom_law, fair_entropy]
  intro m b
  cases m <;> cases b <;> norm_num [atom]

abbrev Bit := ZMod 2
def toyRaw (m : Bool) : Bit := if m then 1 else 0
def padTag (s _ : Bit) := s
def toyView := joinView (flat Bit) (hashField padTag toyRaw)

theorem toy_separation (c : Bit) :
    candidate padTag toyRaw c false ≠ candidate padTag toyRaw c true := by
  simp [candidate, padTag, toyRaw]
  intro h
  have u := (sub_eq_iff_eq_add.mp h.symm)
  simp at u

/-- A single-world prior has zero information even with unequal rows.
Here the tag alone and mask alone are each uniform, but together recover M. -/
theorem degenerate_prior_and_side_field_witnesses :
    info (bern 1) toyView = 0 ∧ toyView false (0,0) ≠ toyView true (0,0) ∧
    info (bern (1/2)) (flat Bit) = 0 ∧ info (bern (1/2)) toyView = Real.log 2 ∧
    0 < info (bern (1/2)) toyView := by
  have hp : Law (bern (1/2)) := bern_law (by norm_num) (by norm_num)
  have t := published_hash_breaks_secrecy hp (by intro m; cases m <;> norm_num [bern])
    padTag toyRaw toy_separation
  refine ⟨?_, ?_, t.2.1, t.2.2.1.trans fair_entropy, t.2.2.2⟩
  · simp [info, mix, bern]
  · norm_num [toyView, joinView, flat, hashField, atom, candidate, padTag, toyRaw, Bit, ZMod.card]

/-- A deterministic tag computed solely from the mask collides everywhere.
Publishing it leaks nothing extra and no decoder separates both worlds. -/
theorem mask_tag_countermodel :
    info (bern (1/2)) (joinView (flat Bit) (hashField (· + ·) toyRaw)) = 0 ∧
    ¬ ∃ f : Bit → Bit → Bool, ∀ m s, f (s + toyRaw m) (s + toyRaw m) = m := by
  have hc (c : Bit) : candidate (· + ·) toyRaw c false = candidate (· + ·) toyRaw c true := by
    simp [candidate]
  exact ⟨(hash_zero_iff (bern_law (by norm_num) (by norm_num))
    (by intro m; cases m <;> norm_num [bern]) _ _).mpr hc,
    collision_obstruction (· + ·) toyRaw 0 (hc 0)⟩

/-- A tag that distinguishes only mask zero. Leakage can be strictly
positive even though perfect classification is impossible. -/
def sporadicTag (s d : Bit) := if s + d = 0 then d else 0

theorem intermediate_leak :
    0 < info (bern (1/2)) (joinView (flat Bit) (hashField sporadicTag toyRaw)) ∧
    ¬ ∃ f : Bit → Bit → Bool, ∀ m s, f (s + toyRaw m) (sporadicTag s (toyRaw m)) = m := by
  constructor
  · apply one_mask_leaks (bern_law (by norm_num) (by norm_num))
      (by intro m; cases m <;> norm_num [bern]) _ _ 0
    simp [candidate, sporadicTag, toyRaw]
    decide
  · apply collision_obstruction _ _ 1
    simp [candidate, sporadicTag]

end Witnesses

end
end V8M24

#print axioms V8M24.bern_law
#print axioms V8M24.rel_sharp
#print axioms V8M24.join_law
#print axioms V8M24.mix_dominates
#print axioms V8M24.given_law
#print axioms V8M24.given_support
#print axioms V8M24.condInfo_nonneg
#print axioms V8M24.condInfo_zero_iff
#print axioms V8M24.wire_chain_rule
#print axioms V8M24.wire_zero_increment_iff
#print axioms V8M24.common_info_zero
#print axioms V8M24.factors_cross_iff
#print axioms V8M24.postprocess_zero
#print axioms V8M24.fair_entropy
#print axioms V8M24.separated_info
#print axioms V8M24.atom_law
#print axioms V8M24.flat_pos
#print axioms V8M24.flat_law
#print axioms V8M24.flat_zero
#print axioms V8M24.honest_candidate
#print axioms V8M24.twoChecks_exact
#print axioms V8M24.collision_obstruction
#print axioms V8M24.hash_zero_iff
#print axioms V8M24.one_mask_leaks
#print axioms V8M24.published_hash_breaks_secrecy
#print axioms V8M24.decoder_unique_on_support
#print axioms V8M24.hash_information_exact
#print axioms V8M24.wire_alphabet
#print axioms V8M24.release_iff
#print axioms V8M24.audit_field_erased
#print axioms V8M24.reject_header
#print axioms V8M24.private_opening
#print axioms V8M24.public_projection
#print axioms V8M24.salt_fiber
#print axioms V8M24.tagged_fiber
#print axioms V8M24.gate_row
#print axioms V8M24.gate_law
#print axioms V8M24.public_release_gate_sound
#print axioms V8M24.fresh_vector_zero
#print axioms V8M24.witness_wire_37
#print axioms V8M24.witness_two_fresh
#print axioms V8M24.reuse_obstruction
#print axioms V8M24.header_obstruction
#print axioms V8M24.toy_separation
#print axioms V8M24.degenerate_prior_and_side_field_witnesses
#print axioms V8M24.mask_tag_countermodel
#print axioms V8M24.intermediate_leak
