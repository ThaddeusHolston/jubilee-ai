import Init

/-!
# V8-M25 — O5: Pure-Init Ramdas-Ruf finite e-process universal admissibility

Jubilee AI v8.0, Operation Omega Optimality, Stage-2 miner `V8-M25` (Pillar O5).
Backend: pure `Init` (no Mathlib), Lean 4.36.0, `autoImplicit false`, `-DwarningAsError=true`.
Zero escape hatches: every declaration is kernel-checked, and the axiom audit at the end of
the file lists only the three standard Lean axioms.

## Model (exact integer arithmetic, mass form)

* `ETree` is a finite binary filtration tree. A node carries unnormalised null weights
  `w0, w1 : Nat` for its two children; the null probability of a leaf is the product of the
  weights on its path divided by `tot` of the root. Leaves sit at any depth, so every
  stopping time (early stopping included) is a tree.
* A test is an `ETree` whose leaves carry the verdict `rej : Bool`.
* A process is an `ETree` whose nodes carry a *mass value* `F : Nat`, which is
  `K · M(node) · tot(node)` for a fixed scale `K` and the e-process value `M(node)`.
  In this form the null martingale condition is `w0 · F_l + w1 · F_r = F` (`Mart`), the
  supermartingale condition is `≤` (`Super`), and `E₀[M₀] ≤ 1` is `val ≤ K · tot`.
* With level `α = αn / αd` take `K = αn`; then `M ≥ 1/α` at a node is `αd · tot ≤ F`.
  `hit c q` is the null mass of the paths on which `q` first reaches threshold `c`.

## Results (all `[PROVED in Lean 4]`)

* `ville` — Ville's inequality in mass form: `c · hit c q ≤ val q` for every supermartingale.
* `eprocess_threshold_valid` — every supermartingale threshold rule with `E₀[M₀] ≤ 1` has level `≤ α`.
* `canonical_eprocess_exact` — for EVERY level-`α` test `t`, the canonical conditional
  e-process `canon αd t` (`M = P₀(reject | 𝓕)/α`) is an exact martingale with `E₀[M₀] ≤ 1`,
  it covers every rejecting path pathwise (null-weight paths included), and its crossing mass
  EQUALS the rejection mass: Upper == Lower.
* `universal_admissibility` — `t` is reproduced by the threshold rule of some valid
  supermartingale **iff** `t` has level `α` (the characterization is exact).
* `overlevel_not_dominated`, `overlevel_not_covered` — the over-level converse.
* `no_strict_improvement`, `dominating_eq`, `canonical_admissible` — maximal-martingale
  admissibility: no supermartingale with no larger start strictly improves a martingale.
* `exact_test_rigid` — an exact-size level-`α` test cannot be enlarged by any level-`α` test
  (finite, pure-`Init` form of saturated rigidity).
* Witnesses (`witness_two_flips_and_early_stop`) and countermodels
  (`countermodels_super_level_init`, `countermodel_positive_scale`,
  `countermodel_slack_enlargeable`) showing each hypothesis is needed.

## Scope boundary (stated, not claimed beyond)

Simple (point) null only; finite horizon; binary branching; integer weights; rational level
`αn / αd`; process mass values in `Nat` (any process with rational values is covered after
scaling by a common denominator, but real-valued processes are not formalized here). The
composite-null, infinite-horizon and continuous-time admissibility theorems of
Ramdas, Ruf, Larsson and Koolen are NOT proved here.
-/

set_option autoImplicit false

namespace Jubilee.V8.M25

/-- A finite binary filtration tree with integer null weights. `leaf rej F`: terminal node
with test verdict `rej` and process mass value `F`. `node F w0 w1 l r`: process mass value `F`,
children `l, r` with unnormalised null weights `w0, w1`. -/
inductive ETree where
  | leaf (rej : Bool) (F : Nat)
  | node (F w0 w1 : Nat) (l r : ETree)

namespace ETree

/-! ## Null mass, rejection mass, process value -/

/-- Null mass of a subtree (product weights, leaves have mass `1`). -/
def tot : ETree → Nat
  | leaf _ _ => 1
  | node _ w0 w1 l r => w0 * tot l + w1 * tot r

/-- Null mass of the rejecting leaves. -/
def rejm : ETree → Nat
  | leaf rej _ => if rej then 1 else 0
  | node _ w0 w1 l r => w0 * rejm l + w1 * rejm r

/-- Mass value of the process at the root. -/
def val : ETree → Nat
  | leaf _ F => F
  | node F _ _ _ _ => F

/-- Nonnegative null supermartingale (mass form). -/
def Super : ETree → Prop
  | leaf _ _ => True
  | node F w0 w1 l r => w0 * val l + w1 * val r ≤ F ∧ Super l ∧ Super r

/-- Nonnegative null martingale (mass form). -/
def Mart : ETree → Prop
  | leaf _ _ => True
  | node F w0 w1 l r => w0 * val l + w1 * val r = F ∧ Mart l ∧ Mart r

/-- Null mass of the paths on which the process first reaches threshold `c` (mass `c · tot`).
Once crossed, the whole subtree counts (first passage stops). -/
def hit (c : Nat) : ETree → Nat
  | leaf _ F => if c ≤ F then 1 else 0
  | node F w0 w1 l r =>
      if c * (w0 * tot l + w1 * tot r) ≤ F then w0 * tot l + w1 * tot r
      else w0 * hit c l + w1 * hit c r

/-- Terminal mass value (`E₀[M_terminal]` times mass and scale). -/
def TE : ETree → Nat
  | leaf _ F => F
  | node _ w0 w1 l r => w0 * TE l + w1 * TE r

/-- Same tree and the same null weights (labels may differ). -/
def Shape : ETree → ETree → Prop
  | leaf _ _, leaf _ _ => True
  | node _ w0 w1 l r, node _ v0 v1 l' r' => w0 = v0 ∧ w1 = v1 ∧ Shape l l' ∧ Shape r r'
  | _, _ => False

/-- **Pathwise covering.** `Covers c t q`: the process `q` lives on the tree of the test `t`
and on EVERY path of `t` that ends in rejection (null-weight paths included) `q` reaches the
threshold `c` at some node of that path. This is pointwise, not only in mass. -/
def Covers (c : Nat) : ETree → ETree → Prop
  | leaf rej _, leaf _ G => rej = true → c ≤ G
  | node _ w0 w1 l r, node G v0 v1 l' r' =>
      w0 = v0 ∧ w1 = v1 ∧ Shape l l' ∧ Shape r r' ∧
        (c * (v0 * tot l' + v1 * tot r') ≤ G ∨ (Covers c l l' ∧ Covers c r r'))
  | _, _ => False

/-- Test `u` rejects wherever test `t` rejects, on the same tree with the same weights. -/
def SubRej : ETree → ETree → Prop
  | leaf r1 _, leaf r2 _ => r1 = true → r2 = true
  | node _ w0 w1 l r, node _ v0 v1 l' r' => w0 = v0 ∧ w1 = v1 ∧ SubRej l l' ∧ SubRej r r'
  | _, _ => False

/-- Leafwise domination of terminal values on the same tree with the same weights. -/
def Dom : ETree → ETree → Prop
  | leaf _ F, leaf _ G => F ≤ G
  | node _ w0 w1 l r, node _ v0 v1 l' r' => w0 = v0 ∧ w1 = v1 ∧ Dom l l' ∧ Dom r r'
  | _, _ => False

/-- Leafwise domination with a strict gain on a leaf reached with positive weight. -/
def SDom : ETree → ETree → Prop
  | leaf _ F, leaf _ G => F < G
  | node _ w0 w1 l r, node _ v0 v1 l' r' =>
      w0 = v0 ∧ w1 = v1 ∧ ((0 < w0 ∧ SDom l l' ∧ Dom r r') ∨ (0 < w1 ∧ Dom l l' ∧ SDom r r'))
  | _, _ => False

/-- The canonical conditional e-process of a test. Leaf mass value `a` on rejection, `0`
otherwise; node mass value `a · rejm`. With `a = αd` and scale `K = αn` this is
`M = P₀(reject | 𝓕) / α`. -/
def canon (a : Nat) : ETree → ETree
  | leaf rej _ => leaf rej (if rej then a else 0)
  | node _ w0 w1 l r => node (a * (w0 * rejm l + w1 * rejm r)) w0 w1 (canon a l) (canon a r)

/-! ## Basic lemmas -/

theorem mul_lt_mul_left' (k a b : Nat) (hk : 0 < k) (h : a < b) : k * a < k * b := by
  have hle : k * (a + 1) ≤ k * b := Nat.mul_le_mul (Nat.le_refl k) h
  rw [Nat.mul_add, Nat.mul_one] at hle
  omega

theorem mart_super : ∀ t : ETree, Mart t → Super t
  | leaf _ _, _ => trivial
  | node _ _ _ l r, ⟨h, hl, hr⟩ => ⟨Nat.le_of_eq h, mart_super l hl, mart_super r hr⟩

theorem rejm_le_tot : ∀ t : ETree, rejm t ≤ tot t
  | leaf rej _ => by cases rej <;> simp [rejm, tot]
  | node _ w0 w1 l r => by
      simp only [rejm, tot]
      exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl _) (rejm_le_tot l))
        (Nat.mul_le_mul (Nat.le_refl _) (rejm_le_tot r))

theorem tot_shape : ∀ p q : ETree, Shape p q → tot q = tot p
  | leaf _ _, leaf _ _, _ => rfl
  | node _ w0 w1 l r, node _ v0 v1 l' r', ⟨h0, h1, hl, hr⟩ => by
      subst h0; subst h1
      simp only [tot, tot_shape l l' hl, tot_shape r r' hr]
  | leaf _ _, node _ _ _ _ _, h => h.elim
  | node _ _ _ _ _, leaf _ _, h => h.elim

theorem dom_shape : ∀ p q : ETree, Dom p q → Shape p q
  | leaf _ _, leaf _ _, _ => trivial
  | node _ _ _ l r, node _ _ _ l' r', ⟨h0, h1, hl, hr⟩ =>
      ⟨h0, h1, dom_shape l l' hl, dom_shape r r' hr⟩
  | leaf _ _, node _ _ _ _ _, h => h.elim
  | node _ _ _ _ _, leaf _ _, h => h.elim

theorem sdom_shape : ∀ p q : ETree, SDom p q → Shape p q
  | leaf _ _, leaf _ _, _ => trivial
  | node _ _ _ l r, node _ _ _ l' r', ⟨h0, h1, Or.inl ⟨_, sl, dr⟩⟩ =>
      ⟨h0, h1, sdom_shape l l' sl, dom_shape r r' dr⟩
  | node _ _ _ l r, node _ _ _ l' r', ⟨h0, h1, Or.inr ⟨_, dl, sr⟩⟩ =>
      ⟨h0, h1, dom_shape l l' dl, sdom_shape r r' sr⟩
  | leaf _ _, node _ _ _ _ _, h => h.elim
  | node _ _ _ _ _, leaf _ _, h => h.elim

theorem covers_shape (c : Nat) : ∀ t q : ETree, Covers c t q → Shape t q
  | leaf _ _, leaf _ _, _ => trivial
  | node _ _ _ _ _, node _ _ _ _ _, ⟨h0, h1, hl, hr, _⟩ => ⟨h0, h1, hl, hr⟩
  | leaf _ _, node _ _ _ _ _, h => h.elim
  | node _ _ _ _ _, leaf _ _, h => h.elim

/-! ## Ville's inequality (finite, mass form) and the upper bound -/

/-- **Ville (finite, mass form).** For a nonnegative null supermartingale, `c` times the null
mass of first passage to threshold `c` is at most the initial mass value. -/
theorem ville (c : Nat) : ∀ t : ETree, Super t → c * hit c t ≤ val t
  | leaf _ F, _ => by
      simp only [hit, val]
      split <;> omega
  | node F w0 w1 l r, ⟨hs, hl, hr⟩ => by
      simp only [hit, val]
      split
      · assumption
      · have a := ville c l hl
        have b := ville c r hr
        calc c * (w0 * hit c l + w1 * hit c r)
            = w0 * (c * hit c l) + w1 * (c * hit c r) := by
              rw [Nat.mul_add, Nat.mul_left_comm c w0, Nat.mul_left_comm c w1]
          _ ≤ w0 * val l + w1 * val r :=
              Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl _) a) (Nat.mul_le_mul (Nat.le_refl _) b)
          _ ≤ F := hs

/-- **Upper (threshold validity).** Every supermartingale threshold rule with `E₀[M₀] ≤ 1`
(`val ≤ K · tot`) at threshold `c` (`M ≥ c/K`) has null crossing mass at most `(K/c) · tot`. -/
theorem eprocess_threshold_valid (K c : Nat) (t : ETree) (hs : Super t)
    (h0 : val t ≤ K * tot t) : c * hit c t ≤ K * tot t :=
  Nat.le_trans (ville c t hs) h0

/-- Pathwise covering implies mass domination of the rejections by the crossings. -/
theorem covers_mass (c : Nat) : ∀ t q : ETree, Covers c t q → rejm t ≤ hit c q
  | leaf rej _, leaf _ G, h => by
      cases rej with
      | false => simp [rejm]
      | true =>
          have hc : c ≤ G := h rfl
          simp [rejm, hit, hc]
  | node _ w0 w1 l r, node G v0 v1 l' r', ⟨h0, h1, hl, hr, hc⟩ => by
      subst h0; subst h1
      simp only [rejm, hit]
      split
      · rw [tot_shape l l' hl, tot_shape r r' hr]
        exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl _) (rejm_le_tot l))
          (Nat.mul_le_mul (Nat.le_refl _) (rejm_le_tot r))
      · rename_i hn
        rcases hc with hx | ⟨cl, cr⟩
        · exact absurd hx hn
        · exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl _) (covers_mass c l l' cl))
            (Nat.mul_le_mul (Nat.le_refl _) (covers_mass c r r' cr))
  | leaf _ _, node _ _ _ _ _, h => h.elim
  | node _ _ _ _ _, leaf _ _, h => h.elim

/-! ## Martingale identities -/

theorem te_le_val : ∀ t : ETree, Super t → TE t ≤ val t
  | leaf _ _, _ => Nat.le_refl _
  | node F w0 w1 l r, ⟨hs, hl, hr⟩ => by
      simp only [TE, val]
      exact Nat.le_trans
        (Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl _) (te_le_val l hl))
          (Nat.mul_le_mul (Nat.le_refl _) (te_le_val r hr))) hs

theorem te_eq_val : ∀ t : ETree, Mart t → TE t = val t
  | leaf _ _, _ => rfl
  | node F w0 w1 l r, ⟨hs, hl, hr⟩ => by
      simp only [TE, val]
      rw [te_eq_val l hl, te_eq_val r hr]
      exact hs

/-! ## The canonical e-process -/

theorem tot_canon (a : Nat) : ∀ t : ETree, tot (canon a t) = tot t
  | leaf _ _ => rfl
  | node _ w0 w1 l r => by simp only [canon, tot, tot_canon a l, tot_canon a r]

theorem rejm_canon (a : Nat) : ∀ t : ETree, rejm (canon a t) = rejm t
  | leaf _ _ => rfl
  | node _ w0 w1 l r => by simp only [canon, rejm, rejm_canon a l, rejm_canon a r]

theorem val_canon (a : Nat) : ∀ t : ETree, val (canon a t) = a * rejm t
  | leaf rej _ => by cases rej <;> simp [canon, val, rejm]
  | node _ _ _ _ _ => rfl

theorem shape_canon (a : Nat) : ∀ t : ETree, Shape t (canon a t)
  | leaf _ _ => trivial
  | node _ _ _ l r => ⟨rfl, rfl, shape_canon a l, shape_canon a r⟩

theorem mart_canon (a : Nat) : ∀ t : ETree, Mart (canon a t)
  | leaf _ _ => trivial
  | node _ w0 w1 l r => by
      refine ⟨?_, mart_canon a l, mart_canon a r⟩
      rw [val_canon, val_canon, Nat.mul_add, Nat.mul_left_comm a w0, Nat.mul_left_comm a w1]

/-- The canonical e-process crosses `1/α` on EVERY rejecting path (at the latest at the
rejecting leaf), including paths of null weight zero. -/
theorem canon_covers (a : Nat) : ∀ t : ETree, Covers a t (canon a t)
  | leaf rej _ => by cases rej <;> simp [canon, Covers]
  | node _ _ _ l r =>
      ⟨rfl, rfl, shape_canon a l, shape_canon a r, Or.inr ⟨canon_covers a l, canon_covers a r⟩⟩

/-- **V8-M25 core (Upper == Lower).** For every level-`α` stopping test `t`
(`α = αn/αd`, `αd · rejm ≤ αn · tot`), its canonical conditional e-process is an exact null
martingale with `E₀[M₀] ≤ 1`, its crossing set covers every rejecting path, and its null
crossing mass EQUALS the rejection mass exactly. -/
theorem canonical_eprocess_exact (αn αd : Nat) (hd : 0 < αd) (t : ETree)
    (level : αd * rejm t ≤ αn * tot t) :
    Mart (canon αd t) ∧ val (canon αd t) ≤ αn * tot (canon αd t) ∧
      Covers αd t (canon αd t) ∧ rejm t ≤ hit αd (canon αd t) ∧
      hit αd (canon αd t) = rejm t := by
  have hm := mart_canon αd t
  have hv : val (canon αd t) ≤ αn * tot (canon αd t) := by
    rw [val_canon, tot_canon]; exact level
  have hc := canon_covers αd t
  have lo := covers_mass αd t (canon αd t) hc
  have up : αd * hit αd (canon αd t) ≤ αd * rejm t := by
    have v := ville αd (canon αd t) (mart_super _ hm)
    rw [val_canon] at v; exact v
  have up' : hit αd (canon αd t) ≤ rejm t := Nat.le_of_mul_le_mul_left up hd
  exact ⟨hm, hv, hc, lo, Nat.le_antisymm up' lo⟩

/-- **Universal admissibility (exact characterization).** A test is reproduced pathwise by
the threshold rule `M ≥ 1/α` of SOME valid e-process (a supermartingale with `E₀[M₀] ≤ 1`)
if and only if it has level `α`. -/
theorem universal_admissibility (αn αd : Nat) (t : ETree) :
    (∃ q : ETree, Super q ∧ val q ≤ αn * tot q ∧ Covers αd t q) ↔
      αd * rejm t ≤ αn * tot t := by
  constructor
  · intro ⟨q, hs, h0, hc⟩
    have m := covers_mass αd t q hc
    have e := tot_shape t q (covers_shape αd t q hc)
    have v := ville αd q hs
    have d : αd * rejm t ≤ αd * hit αd q := Nat.mul_le_mul (Nat.le_refl _) m
    rw [e] at h0
    omega
  · intro level
    refine ⟨canon αd t, mart_super _ (mart_canon αd t), ?_, canon_covers αd t⟩
    rw [val_canon, tot_canon]; exact level

/-- **Over-level converse (mass form).** A test whose rejection mass exceeds level `α` is not
dominated in mass by the crossings of ANY supermartingale whose start is at most
`αn · tot t` (for `q` on the tree of `t` this is `E₀[M₀] ≤ 1`). -/
theorem overlevel_not_dominated (αn αd : Nat) (t q : ETree) (hs : Super q)
    (h0 : val q ≤ αn * tot t) (over : αn * tot t < αd * rejm t) :
    ¬ rejm t ≤ hit αd q := by
  intro dom
  have v := ville αd q hs
  have d : αd * rejm t ≤ αd * hit αd q := Nat.mul_le_mul (Nat.le_refl _) dom
  omega

/-- **Over-level converse (pathwise form).** No valid e-process covers every rejecting path
of an over-level test. -/
theorem overlevel_not_covered (αn αd : Nat) (t : ETree) (over : αn * tot t < αd * rejm t) :
    ¬ ∃ q : ETree, Super q ∧ val q ≤ αn * tot q ∧ Covers αd t q := by
  intro h
  have := (universal_admissibility αn αd t).1 h
  omega

/-! ## Maximal-martingale admissibility -/

theorem te_mono : ∀ p q : ETree, Dom p q → TE p ≤ TE q
  | leaf _ _, leaf _ _, h => h
  | node _ w0 w1 l r, node _ v0 v1 l' r', ⟨h0, h1, hl, hr⟩ => by
      subst h0; subst h1
      exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl _) (te_mono l l' hl))
        (Nat.mul_le_mul (Nat.le_refl _) (te_mono r r' hr))
  | leaf _ _, node _ _ _ _ _, h => h.elim
  | node _ _ _ _ _, leaf _ _, h => h.elim

theorem te_strict : ∀ p q : ETree, SDom p q → TE p < TE q
  | leaf _ _, leaf _ _, h => h
  | node _ w0 w1 l r, node _ v0 v1 l' r', ⟨h0, h1, hc⟩ => by
      subst h0; subst h1
      simp only [TE]
      rcases hc with ⟨pw, sl, dr⟩ | ⟨pw, dl, sr⟩
      · have a := mul_lt_mul_left' w0 _ _ pw (te_strict l l' sl)
        have b := Nat.mul_le_mul (Nat.le_refl w1) (te_mono r r' dr)
        omega
      · have a := Nat.mul_le_mul (Nat.le_refl w0) (te_mono l l' dl)
        have b := mul_lt_mul_left' w1 _ _ pw (te_strict r r' sr)
        omega
  | leaf _ _, node _ _ _ _ _, h => h.elim
  | node _ _ _ _ _, leaf _ _, h => h.elim

/-- **No strict improvement.** A supermartingale `q` whose start does not exceed that of a
martingale `p` cannot dominate `p` leafwise with a strict gain on a positive-weight leaf. -/
theorem no_strict_improvement (p q : ETree) (hp : Mart p) (hq : Super q)
    (init : val q ≤ val p) (dom : SDom p q) : False := by
  have a := te_strict p q dom
  have b := te_le_val q hq
  have c := te_eq_val p hp
  omega

/-- Equality form: a dominating supermartingale with no larger start has EXACTLY the same
terminal expectation (Upper == Lower). -/
theorem dominating_eq (p q : ETree) (hp : Mart p) (hq : Super q)
    (init : val q ≤ val p) (dom : Dom p q) : TE q = TE p := by
  have a := te_mono p q dom
  have b := te_le_val q hq
  have c := te_eq_val p hp
  omega

/-- **Canonical admissibility.** For an exact-size test (`αd · rejm = αn · tot`, so the
canonical e-process has `E₀[M₀] = 1` exactly), no valid e-process (`E₀[M₀] ≤ 1`) on the same
tree strictly improves the canonical one, and any dominating one has the same terminal
expectation. -/
theorem canonical_admissible (αn αd : Nat) (t q : ETree)
    (exact : αd * rejm t = αn * tot t) (hq : Super q) (h0 : val q ≤ αn * tot q) :
    (Dom (canon αd t) q → TE q = TE (canon αd t)) ∧ ¬ SDom (canon αd t) q := by
  have hp := mart_canon αd t
  have init_of_shape : Shape (canon αd t) q → val q ≤ val (canon αd t) := by
    intro sh
    have e := tot_shape (canon αd t) q sh
    rw [e, tot_canon] at h0
    rw [val_canon, exact]; exact h0
  refine ⟨fun dom => dominating_eq _ q hp hq (init_of_shape (dom_shape _ _ dom)) dom, ?_⟩
  intro sdom
  exact no_strict_improvement _ q hp hq (init_of_shape (sdom_shape _ _ sdom)) sdom

/-! ## Exact-size tests are rigid (finite saturated rigidity) -/

theorem subrej_mono : ∀ t u : ETree, SubRej t u → rejm t ≤ rejm u ∧ tot u = tot t
  | leaf r1 _, leaf r2 _, h => by
      cases r1 with
      | false => exact ⟨by simp [rejm], rfl⟩
      | true =>
          have e : r2 = true := h rfl
          subst e
          exact ⟨Nat.le_refl _, rfl⟩
  | node _ w0 w1 l r, node _ v0 v1 l' r', ⟨h0, h1, hl, hr⟩ => by
      subst h0; subst h1
      have a := subrej_mono l l' hl
      have b := subrej_mono r r' hr
      refine ⟨?_, ?_⟩
      · simp only [rejm]
        exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_refl _) a.1)
          (Nat.mul_le_mul (Nat.le_refl _) b.1)
      · simp only [tot, a.2, b.2]
  | leaf _ _, node _ _ _ _ _, h => h.elim
  | node _ _ _ _ _, leaf _ _, h => h.elim

/-- **Exact-size rigidity.** If `t` has exact size `α` and `u` is a level-`α` test that rejects
wherever `t` does, then `u` has the same rejection mass: it can only add null-mass rejections. -/
theorem exact_test_rigid (αn αd : Nat) (hd : 0 < αd) (t u : ETree)
    (exact : αd * rejm t = αn * tot t) (sub : SubRej t u)
    (level : αd * rejm u ≤ αn * tot u) : rejm u = rejm t := by
  have m := subrej_mono t u sub
  rw [m.2, ← exact] at level
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left level hd) m.1

/-! ## Witnesses -/

/-- Fair coin, horizon 2, reject only on `(1,1)`: an exact level-`1/4` test. -/
def twoFlips : ETree :=
  node 0 1 1 (node 0 1 1 (leaf true 0) (leaf false 0)) (node 0 1 1 (leaf false 0) (leaf false 0))

/-- Biased null `1 : 3`, early stopping (reject at once on the first branch): `P₀ = 4/7`. -/
def earlyStop : ETree :=
  node 0 1 3 (leaf true 0) (node 0 1 1 (leaf true 0) (leaf false 0))

theorem witness_two_flips :
    tot twoFlips = 4 ∧ rejm twoFlips = 1 ∧ val (canon 4 twoFlips) = 1 * tot twoFlips ∧
      hit 4 (canon 4 twoFlips) = 1 := by decide

theorem witness_early_stop :
    tot earlyStop = 7 ∧ rejm earlyStop = 4 ∧ hit 7 (canon 7 earlyStop) = 4 ∧
      val (canon 7 earlyStop) = 4 * tot earlyStop := by decide

/-- **Witnesses (nontrivial, exact size).** Two flips of a fair coin at `α = 1/4` and an
early-stopping test under a biased null at `α = 4/7`: both are exact size, so the canonical
e-process has `E₀[M₀] = 1` exactly, it covers every rejecting path, its crossing mass equals
the rejection mass (`1` of `4`, `4` of `7`), and it is admissible. -/
theorem witness_two_flips_and_early_stop :
    (tot twoFlips = 4 ∧ rejm twoFlips = 1 ∧ val (canon 4 twoFlips) = 1 * tot twoFlips ∧
      Mart (canon 4 twoFlips) ∧ Covers 4 twoFlips (canon 4 twoFlips) ∧
      hit 4 (canon 4 twoFlips) = rejm twoFlips) ∧
    (tot earlyStop = 7 ∧ rejm earlyStop = 4 ∧ val (canon 7 earlyStop) = 4 * tot earlyStop ∧
      Mart (canon 7 earlyStop) ∧ Covers 7 earlyStop (canon 7 earlyStop) ∧
      hit 7 (canon 7 earlyStop) = rejm earlyStop) := by
  have a := canonical_eprocess_exact 1 4 (by decide) twoFlips (by decide)
  have b := canonical_eprocess_exact 4 7 (by decide) earlyStop (by decide)
  have wa := witness_two_flips
  have wb := witness_early_stop
  exact ⟨⟨wa.1, wa.2.1, wa.2.2.1, a.1, a.2.2.1, a.2.2.2.2⟩,
    ⟨wb.1, wb.2.1, wb.2.2.2, b.1, b.2.2.1, b.2.2.2.2⟩⟩

/-! ## Countermodels (each hypothesis is necessary) -/

/-- "Reject always" on one fair flip. -/
def rejectAll : ETree := node 0 1 1 (leaf true 0) (leaf true 0)

/-- A process that jumps from mass `1` to mass `2 + 2`: not a supermartingale. -/
def fakeCover : ETree := node 1 1 1 (leaf true 2) (leaf true 2)

/-- **Supermartingale hypothesis is necessary.** `fakeCover` has `E₀[M₀] ≤ 1` and covers every
rejecting path of the over-level test `rejectAll` at `α = 1/2`, and it violates Ville; the only
missing hypothesis of `overlevel_not_covered` is `Super`. -/
theorem countermodel_super_needed :
    ¬ Super fakeCover ∧ val fakeCover ≤ 1 * tot fakeCover ∧ Covers 2 rejectAll fakeCover ∧
      1 * tot rejectAll < 2 * rejm rejectAll ∧ val fakeCover < 2 * hit 2 fakeCover := by
  refine ⟨?_, by decide, ?_, by decide, by decide⟩
  · simp [Super, fakeCover, val]
  · exact ⟨rfl, rfl, trivial, trivial, Or.inr ⟨fun _ => Nat.le_refl 2, fun _ => Nat.le_refl 2⟩⟩

/-- **Level hypothesis is necessary.** "Reject always" at `α = 1/2` is reproduced by no valid
e-process. -/
theorem countermodel_level_needed :
    ¬ ∃ q : ETree, Super q ∧ val q ≤ 1 * tot q ∧ Covers 2 rejectAll q :=
  overlevel_not_covered 1 2 rejectAll (by decide)

/-- A supermartingale with start `8` (`E₀[M₀] = 2`) on the tree of `twoFlips`. -/
def bigStart : ETree :=
  node 8 1 1 (node 6 1 1 (leaf true 6) (leaf false 0)) (node 0 1 1 (leaf false 0) (leaf false 0))

/-- **Start hypothesis is necessary.** With a LARGER start, a supermartingale strictly dominates
the canonical martingale, so the `init` hypothesis of `no_strict_improvement` is needed. -/
theorem countermodel_init_needed :
    Mart (canon 4 twoFlips) ∧ Super bigStart ∧ SDom (canon 4 twoFlips) bigStart ∧
      val (canon 4 twoFlips) < val bigStart := by
  refine ⟨mart_canon 4 twoFlips, ?_, ?_, by decide⟩
  · simp [Super, bigStart, val]
  · simp [SDom, Dom, canon, twoFlips, bigStart, rejm]

/-- **Countermodels, bundled** (supermartingale, level, start). -/
theorem countermodels_super_level_init :
    (¬ Super fakeCover ∧ val fakeCover ≤ 1 * tot fakeCover ∧ Covers 2 rejectAll fakeCover ∧
      1 * tot rejectAll < 2 * rejm rejectAll) ∧
    (¬ ∃ q : ETree, Super q ∧ val q ≤ 1 * tot q ∧ Covers 2 rejectAll q) ∧
    (Mart (canon 4 twoFlips) ∧ Super bigStart ∧ SDom (canon 4 twoFlips) bigStart ∧
      val (canon 4 twoFlips) < val bigStart) := by
  have s := countermodel_super_needed
  exact ⟨⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1⟩, countermodel_level_needed, countermodel_init_needed⟩

/-- **Positive scale is necessary** for exactness: at `αd = 0` the threshold is `0`, every path
crosses, and crossing mass `4` exceeds rejection mass `1`. -/
theorem countermodel_positive_scale :
    hit 0 (canon 0 twoFlips) = 4 ∧ rejm twoFlips = 1 := by decide

/-- `twoFlips` with one more rejecting leaf. -/
def twoFlipsWide : ETree :=
  node 0 1 1 (node 0 1 1 (leaf true 0) (leaf true 0)) (node 0 1 1 (leaf false 0) (leaf false 0))

/-- **Exact size is necessary for rigidity.** At `α = 1/2` the test `twoFlips` has slack
(`2 · 1 < 1 · 4`) and is strictly enlarged by the level-`1/2` test `twoFlipsWide`. -/
theorem countermodel_slack_enlargeable :
    2 * rejm twoFlips < 1 * tot twoFlips ∧ SubRej twoFlips twoFlipsWide ∧
      2 * rejm twoFlipsWide ≤ 1 * tot twoFlipsWide ∧ rejm twoFlips < rejm twoFlipsWide := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  exact ⟨rfl, rfl, ⟨rfl, rfl, fun h => h, fun _ => rfl⟩, ⟨rfl, rfl, fun h => h, fun h => h⟩⟩

end ETree

end Jubilee.V8.M25

/-! Axiom audit (expected: at most `propext`, `Classical.choice`, `Quot.sound`). -/
#print axioms Jubilee.V8.M25.ETree.ville
#print axioms Jubilee.V8.M25.ETree.eprocess_threshold_valid
#print axioms Jubilee.V8.M25.ETree.covers_mass
#print axioms Jubilee.V8.M25.ETree.canon_covers
#print axioms Jubilee.V8.M25.ETree.canonical_eprocess_exact
#print axioms Jubilee.V8.M25.ETree.universal_admissibility
#print axioms Jubilee.V8.M25.ETree.overlevel_not_dominated
#print axioms Jubilee.V8.M25.ETree.overlevel_not_covered
#print axioms Jubilee.V8.M25.ETree.no_strict_improvement
#print axioms Jubilee.V8.M25.ETree.dominating_eq
#print axioms Jubilee.V8.M25.ETree.canonical_admissible
#print axioms Jubilee.V8.M25.ETree.exact_test_rigid
#print axioms Jubilee.V8.M25.ETree.witness_two_flips_and_early_stop
#print axioms Jubilee.V8.M25.ETree.countermodels_super_level_init
#print axioms Jubilee.V8.M25.ETree.countermodel_positive_scale
#print axioms Jubilee.V8.M25.ETree.countermodel_slack_enlargeable
