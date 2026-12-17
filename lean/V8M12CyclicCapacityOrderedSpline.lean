import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
noncomputable section
namespace V8M12
open Finset Filter Topology

/-!
Finite, strict separation at one frozen port. Width counts scalar hinges.
A signed branch evaluated at two endpoints gives a discrete crossing argument,
with no general-position assumption on the hidden hyperplanes. For the linear
certificates only, we move hidden ties off the panel by a small common offset.
-/
variable {m n w : ℕ}

def label (i : ℕ) : ℝ := if i % 2 = 0 then 1 else -1

def Alternates (n : ℕ) (s : ℕ → ℝ) : Prop := ∀ i, i < n → 0 < label i * s i

def Minimum (P : ℕ → Prop) (k : ℕ) : Prop := P k ∧ ∀ w, P w → k ≤ w

theorem minimum_unique {P : ℕ → Prop} {k l : ℕ} (h : Minimum P k) (g : Minimum P l) :
    k = l := le_antisymm (h.2 _ g.1) (g.2 _ h.1)

def active (t : ℝ) : Bool := decide (0 < t)

def pick (c u v : ℝ) : Bool := active (if 0 ≤ c then u else v)

def gate (t : Bool) (c : ℝ) : ℝ := if t then c else 0

theorem branch_sandwich (c u v : ℝ) :
    c * max u 0 ≤ gate (pick c u v) c * u ∧
    gate (pick c u v) c * v ≤ c * max v 0 := by
  by_cases hc : 0 ≤ c
  · by_cases hu : 0 < u
    · simp only [pick, active, gate, hc, ite_true, hu, decide_true, max_eq_left hu.le]
      exact ⟨le_rfl, mul_le_mul_of_nonneg_left (le_max_left _ _) hc⟩
    · simpa [pick, active, gate, hc, hu, max_eq_right (le_of_not_gt hu)] using
        mul_nonneg hc (le_max_right v 0)
  · have hc' := le_of_not_ge hc
    by_cases hv : 0 < v
    · simp only [pick, active, gate, ite_eq_right hc, hv, decide_true, ite_true, max_eq_left hv.le]
      exact ⟨mul_le_mul_of_nonpos_left (le_max_left _ _) hc', le_rfl⟩
    · simpa [pick, active, gate, hc, hv, max_eq_right (le_of_not_gt hv)] using
        mul_nonpos_of_nonpos_of_nonneg hc' (le_max_right u 0)

/-! ## Convex position and the discrete crossing count -/

abbrev Pt := ℝ × ℝ
abbrev Form := ℝ × ℝ × ℝ

def val (l : Form) (p : Pt) : ℝ := l.1 * p.1 + l.2.1 * p.2 + l.2.2
def area (a b c : Pt) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def StrictRing (p : ℕ → Pt) (n : ℕ) : Prop :=
  ∀ i j k, i < j → j < k → k < n → 0 < area (p i) (p j) (p k)

/-- Empty, full or one cyclic interval. Equivalently no alternating quadruple. -/
def IntervalMask (n : ℕ) (f : ℕ → Bool) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → l < n →
    f i ≠ f j → f k = f i → f l = f j → False

theorem affine_interval {p : ℕ → Pt} (hp : StrictRing p n) (a : Form) :
    IntervalMask n (fun i => active (val a (p i))) := by
  intro i j k l ij jk kl ln ne ki lj
  have A := hp j k l jk kl ln
  have B := hp i k l (ij.trans jk) kl ln
  have C := hp i j l ij (jk.trans kl) ln
  have D := hp i j k ij jk (kl.trans ln)
  have idn : area (p j) (p k) (p l) * val a (p i) -
      area (p i) (p k) (p l) * val a (p j) +
      area (p i) (p j) (p l) * val a (p k) -
      area (p i) (p j) (p k) * val a (p l) = 0 := by unfold area val; ring
  by_cases hi : 0 < val a (p i)
  · simp [active, hi] at ne ki
    simp [active, not_lt.mpr ne] at lj
    linarith only [idn, mul_pos A hi, mul_nonpos_of_nonneg_of_nonpos B.le ne,
      mul_pos C ki, mul_nonpos_of_nonneg_of_nonpos D.le lj]
  · simp [active, hi] at ne ki
    simp [active, ne] at lj
    linarith only [idn, mul_nonpos_of_nonneg_of_nonpos A.le (le_of_not_gt hi),
      mul_pos B ne, mul_nonpos_of_nonneg_of_nonpos C.le ki, mul_pos D lj]

def nextIdx (m i : ℕ) : ℕ := if i+1 < m then i+1 else 0

theorem directed_crossing_unique {f : ℕ → Bool} (h : IntervalMask m f)
    {i j : ℕ} (ij : i < j) (jm : j < m)
    (a : f i ≠ f (nextIdx m i)) (b : f j ≠ f (nextIdx m j)) (e : f i = f j) : False := by
  rw [nextIdx, ite_eq_left (show i+1 < m by omega)] at a
  have lt : i+1 < j := by
    by_contra! hn
    exact a (by rwa [show i+1 = j by omega])
  have d : f (nextIdx m j) = f (i+1) :=
    (Bool.eq_not_of_ne (Ne.symm b)).trans (by rw [← e, ← Bool.eq_not_of_ne (Ne.symm a)])
  unfold nextIdx at d
  split at d
  · exact h i (i+1) j (j+1) (by omega) lt (by omega) (by omega) a e.symm d
  · have z : 0 < i := by
      by_contra! hn
      have iz : i = 0 := by omega
      exact a ((congrArg f iz).trans d)
    exact h 0 i (i+1) j z (by omega) lt jm (by rw [d]; exact a.symm) d.symm e.symm

/-- Charge each edge to a changed coordinate and its outgoing bit. -/
theorem crossing_count (hm : 2 ≤ m) (f : ℕ → Fin w → Bool)
    (hf : ∀ j, IntervalMask m (fun i => f i j))
    (inj : ∀ i k, i < m → k < m → f i = f k → i = k) : m ≤ 2*w := by
  have ch (i : Fin m) : ∃ j, f i j ≠ f (nextIdx m i) j := by
    by_contra! h
    have hn : nextIdx m i < m := by unfold nextIdx; split <;> omega
    have he := inj i _ i.isLt hn (funext h)
    unfold nextIdx at he
    split at he <;> omega
  choose j hj using ch
  let g (i : Fin m) := (f i (j i), j i)
  have gi : Function.Injective g := by
    intro i k e
    have ej : j i = j k := congrArg Prod.snd e
    have eb : f i (j i) = f k (j k) := congrArg Prod.fst e
    have a := hj i
    rw [ej] at eb a
    rcases lt_trichotomy i.val k.val with lt | eq | gt
    · exact False.elim (directed_crossing_unique (hf _) lt k.isLt a (hj k) eb)
    · exact Fin.ext eq
    · exact False.elim (directed_crossing_unique (hf _) gt i.isLt (hj k) a eb.symm)
  simpa using Fintype.card_le_of_injective g gi

def score (L : Fin w → Form) (c : Fin w → ℝ) (b : ℝ) (p : Pt) : ℝ :=
  (∑ j, c j * max (val (L j) p) 0) + b

def Fits (p : ℕ → Pt) (n w : ℕ) : Prop :=
  ∃ (L : Fin w → Form) (c : Fin w → ℝ) (b : ℝ), Alternates n (fun i => score L c b (p i))

def branch (L : Fin w → Form) (c : Fin w → ℝ) (b : ℝ) (t : Fin w → Bool) : Form :=
  (∑ j, gate (t j) (c j) * (L j).1, ∑ j, gate (t j) (c j) * (L j).2.1,
    (∑ j, gate (t j) (c j) * (L j).2.2) + b)

theorem branch_eval (L : Fin w → Form) (c : Fin w → ℝ) (b : ℝ) (t : Fin w → Bool) (p : Pt) :
    val (branch L c b t) p = (∑ j, gate (t j) (c j) * val (L j) p) + b := by
  simp only [branch, val, Finset.sum_mul, mul_add, Finset.sum_add_distrib, mul_assoc, add_assoc]

theorem cyclic_crossing_capacity {p : ℕ → Pt} (hm : 2 ≤ m) (hp : StrictRing p (2*m))
    (h : Fits p (2*m) w) : m ≤ 2*w ∧ m+1 ≤ 2^w := by
  obtain ⟨L,c,b,hs⟩ := h
  let f (i : ℕ) (j : Fin w) := pick (c j) (val (L j) (p (2*i))) (val (L j) (p (2*i+1)))
  have good (i : ℕ) (hi : i < m) :
      0 < val (branch L c b (f i)) (p (2*i)) ∧ val (branch L c b (f i)) (p (2*i+1)) < 0 := by
    have a := hs (2*i) (by omega)
    have d := hs (2*i+1) (by omega)
    simp only [label, ite_eq_right (show (2*i+1)%2 ≠ 0 by omega),
      ite_eq_left (show (2*i)%2 = 0 by omega), one_mul, neg_one_mul, neg_pos, score] at a d
    rw [branch_eval, branch_eval]
    constructor
    · exact a.trans_le (add_le_add (sum_le_sum fun j _ => (branch_sandwich _ _ _).1) le_rfl)
    · exact lt_of_le_of_lt (add_le_add (sum_le_sum fun j _ => (branch_sandwich _ _ _).2) le_rfl) d
  have bad (i k : ℕ) (ik : i < k) (hk : k < m) (e : f i = f k) : False := by
    have u := good i (by omega)
    rw [e] at u
    have v := good k hk
    apply affine_interval hp (branch L c b (f k)) (2*i) (2*i+1) (2*k) (2*k+1)
      (by omega) (by omega) (by omega) (by omega) <;>
      simp [active, u.1, v.1, not_lt.mpr u.2.le, not_lt.mpr v.2.le]
  have inj (i k : ℕ) (hi : i < m) (hk : k < m) (e : f i = f k) : i = k := by
    rcases lt_trichotomy i k with a|a|a
    · exact False.elim (bad i k a hk e)
    · exact a
    · exact False.elim (bad k i a hi e.symm)
  constructor
  · apply crossing_count hm f _ inj
    intro j i k l r ik kl lr rm
    by_cases hc : 0 ≤ c j
    · simp only [f, pick, ite_eq_left hc]
      exact affine_interval hp (L j) (2*i) (2*k) (2*l) (2*r)
        (by omega) (by omega) (by omega) (by omega)
    · simp only [f, pick, ite_eq_right hc]
      exact affine_interval hp (L j) (2*i+1) (2*k+1) (2*l+1) (2*r+1)
        (by omega) (by omega) (by omega) (by omega)
  · have ne (i : Fin m) : f i ≠ (fun _ => false) := by
      intro eq
      have u := good i i.isLt
      rw [eq, branch_eval, branch_eval] at u
      simp [gate] at u
      exact u.1.not_ge u.2.le
    let g : Option (Fin m) → Fin w → Bool
      | none => fun _ => false
      | some i => f i
    have gi : Function.Injective g := by
      intro a d e
      cases a with
      | none =>
        cases d with
        | none => rfl
        | some i => exact False.elim (ne i e.symm)
      | some i =>
        cases d with
        | none => exact False.elim (ne i e)
        | some k => exact congrArg some (Fin.ext (inj i k i.isLt k.isLt e))
    simpa using Fintype.card_le_of_injective g gi

/-! ## A strict finite alternative with explicit normalized multipliers -/

section Alternative
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V]

def Dual (R : V → I → ℝ) : Prop :=
  ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∀ v, ∑ i, q i * R v i = 0

theorem strict_alternative (R : V → I → ℝ)
    (lin : ∀ (a b : ℝ) (v u : V) i, R (a • v + b • u) i = a * R v i + b * R u i) :
    (¬ ∃ v, ∀ i, 0 < R v i) ↔ Dual R := by
  classical
  constructor
  · intro no
    let S : Set (I → ℝ) := {z | ∃ v, ∀ i, 0 < z i + R v i}
    have op : IsOpen S := by
      have e : S = ⋃ v, ⋂ i, {z : I → ℝ | 0 < z i + R v i} := by
        ext z
        simp [S]
      rw [e]
      exact isOpen_iUnion fun v => isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const ((continuous_apply i).add continuous_const)
    have cv : Convex ℝ S := by
      rintro x ⟨v,hv⟩ y ⟨u,hu⟩ a b ha hb hab
      refine ⟨a • v + b • u, fun i => ?_⟩
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, lin]
      rcases ha.eq_or_lt with eq|lt
      · have b1 : b = 1 := by linarith
        simpa [← eq, b1] using hu i
      · linarith only [mul_pos lt (hv i), mul_nonneg hb (hu i).le]
    have nz : 0 ∉ S := by simpa [S] using no
    obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open cv op nz
    rw [map_zero] at hf
    have rz (i : I) : R 0 i = 0 := by simpa using lin 0 0 0 0 i
    have one : 0 < f 1 := hf 1 ⟨0, fun i => by simp [rz]⟩
    let e (i : I) : I → ℝ := Pi.single i 1
    have nn (i : I) : 0 ≤ f (e i) := by
      by_contra! h
      let t := f 1 / (-f (e i))
      have ht : 0 < t := div_pos one (neg_pos.mpr h)
      have eq : t * (-f (e i)) = f 1 := div_mul_cancel₀ _ (neg_pos.mpr h).ne'
      have mem : (1:I → ℝ) + t • e i ∈ S := by
        refine ⟨0, fun k => ?_⟩
        have he : 0 ≤ e i k := by simp [e, Pi.single_apply]; split <;> norm_num
        simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, rz]
        linarith [mul_nonneg ht.le he]
      have hpos := hf _ mem
      rw [map_add, map_smul, smul_eq_mul] at hpos
      linarith
    have kill (v : V) : f (R v) = 0 := by
      by_contra h
      let t := f 1 / f (R v)
      have mem : (1:I → ℝ) - t • R v ∈ S := by
        refine ⟨t • v + (0:ℝ) • v, fun i => ?_⟩
        simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, lin]
        ring_nf
        exact one_pos
      have hpos := hf _ mem
      rw [map_sub, map_smul, smul_eq_mul, show t * f (R v) = f 1 from div_mul_cancel₀ _ h] at hpos
      simp at hpos
    have decomp (z : I → ℝ) : ∑ i, f (e i) * z i = f z := by
      have hz : ∑ i, z i • e i = z := by
        ext k
        simp [Finset.sum_apply, e, Pi.single_apply]
      conv => rhs; rw [← hz, map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    refine ⟨fun i => (f 1)⁻¹ * f (e i), fun i => mul_nonneg (inv_nonneg.mpr one.le) (nn i), ?_, ?_⟩
    · have eq := decomp 1
      simp only [Pi.one_apply, mul_one] at eq
      rw [← mul_sum, eq, inv_mul_cancel₀ one.ne']
    · intro v
      simp only [mul_assoc, ← mul_sum, decomp, kill, mul_zero]
  · rintro ⟨q,nn,s,k⟩ ⟨v,hv⟩
    have pos : ∃ i, 0 < q i := by
      by_contra! h
      have z : ∑ i, q i = 0 := sum_eq_zero fun i _ => le_antisymm (h i) (nn i)
      linarith
    obtain ⟨i,hi⟩ := pos
    exact (k v).not_gt (sum_pos' (fun j _ => mul_nonneg (nn j) (hv j).le)
      ⟨i,mem_univ _,mul_pos hi (hv i)⟩)

end Alternative

abbrev Pattern (n w : ℕ) := Fin w → Bool × (Fin n → Bool)
abbrev Params (w : ℕ) := (Fin w → Form) × ℝ
abbrev Row (n w : ℕ) := (Fin w × Fin n) ⊕ Fin n

def signBit (b : Bool) : ℝ := if b then 1 else -1

def Cyclic (T : Pattern n w) : Prop :=
  ∀ j, IntervalMask n (fun i => if h : i < n then (T j).2 ⟨i,h⟩ else false)

def rows (p : ℕ → Pt) (T : Pattern n w) (v : Params w) : Row n w → ℝ
  | .inl (j,i) => signBit ((T j).2 i) * val (v.1 j) (p i)
  | .inr i => label i * ((∑ j, gate ((T j).2 i) (signBit (T j).1) * val (v.1 j) (p i)) + v.2)

theorem rows_linear (p : ℕ → Pt) (T : Pattern n w) (a b : ℝ) (v u : Params w) (i : Row n w) :
    rows p T (a • v + b • u) i = a * rows p T v i + b * rows p T u i := by
  have aux (j : Fin w) (x : Pt) : val ((a • v + b • u).1 j) x =
      a * val (v.1 j) x + b * val (u.1 j) x := by
    simp only [val, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rcases i with ⟨j,k⟩|k
  · simp only [rows, aux]; ring
  · simp only [rows, aux, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    simp only [mul_add, mul_sum, sum_add_distrib, mul_left_comm]; ring

def Primal (p : ℕ → Pt) (T : Pattern n w) : Prop := ∃ v, ∀ i, 0 < rows p T v i

theorem pattern_duality (p : ℕ → Pt) (T : Pattern n w) :
    ¬ Primal p T ↔ Dual (rows p T) := strict_alternative _ (rows_linear p T)

theorem primal_realizes {p : ℕ → Pt} {T : Pattern n w} (h : Primal p T) : Fits p n w := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v.1,fun j => signBit (T j).1,v.2,fun i hi => ?_⟩
  let k : Fin n := ⟨i,hi⟩
  have e (j : Fin w) : gate ((T j).2 k) (signBit (T j).1) * val (v.1 j) (p k) =
      signBit (T j).1 * max (val (v.1 j) (p k)) 0 := by
    have a := hv (.inl (j,k))
    cases b : (T j).2 k <;> simp [rows, signBit, b] at a
    · simp [gate, max_eq_right a.le]
    · simp [gate, max_eq_left a.le]
  have r := hv (.inr k)
  simp only [rows, e] at r
  exact r

/-- Absorb magnitudes. The zero head becomes a zero form before tie removal. -/
def shrink (l : Form) (c t : ℝ) : Form := (|c| * l.1, |c| * l.2.1, |c| * l.2.2 - t)

theorem shrink_val (l : Form) (c t : ℝ) (x : Pt) :
    val (shrink l c t) x = |c| * val l x - t := by unfold val shrink; ring

theorem absorb_head (c u : ℝ) :
    signBit (decide (0 ≤ c)) * max (|c| * u) 0 = c * max u 0 := by
  have hmax : |c| * max u 0 = max (|c| * u) 0 := by
    rw [mul_max_of_nonneg _ _ (abs_nonneg c), mul_zero]
  rw [← hmax, ← mul_assoc]
  by_cases h : 0 ≤ c
  · simp [signBit, h, abs_of_nonneg h]
  · simp [signBit, h, abs_of_neg (lt_of_not_ge h)]

theorem tie_free {p : ℕ → Pt} (h : Fits p n w) :
    ∃ (L : Fin w → Form) (s : Fin w → Bool) (b : ℝ),
      (∀ i : Fin n, ∀ j, val (L j) (p i) ≠ 0) ∧
      ∀ i : Fin n, 0 < label i * score L (fun j => signBit (s j)) b (p i) := by
  obtain ⟨A,c,b,hs⟩ := h
  let s (j : Fin w) := decide (0 ≤ c j)
  let L (t : ℝ) (j : Fin w) := shrink (A j) (c j) t
  let g (i : Fin n) (t : ℝ) := label i * score (L t) (fun j => signBit (s j)) b (p i)
  have good : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < g i t := by
    apply eventually_all.mpr
    intro i
    have hg : Continuous (g i) := by
      simp only [g, score, L, shrink_val]
      fun_prop
    have h0 : 0 < g i 0 := by
      simpa only [g, score, L, s, shrink_val, sub_zero, absorb_head] using hs i i.isLt
    exact hg.continuousAt.eventually (eventually_gt_nhds h0)
  have small : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i : Fin n, ∀ j, t < |c j| * val (A j) (p i) ∨
      |c j| * val (A j) (p i) ≤ 0 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    rcases lt_or_ge 0 (|c j| * val (A j) (p i)) with h|h
    · exact (eventually_lt_nhds h).mono fun _ ht => Or.inl ht
    · exact Eventually.of_forall fun _ => Or.inr h
  have ev := (good.and small).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,⟨ht,hd⟩,htp⟩ := (ev.and eventually_mem_nhdsWithin).exists
  refine ⟨L t,s,b,?_,ht⟩
  intro i j
  dsimp only [L]
  rw [shrink_val]
  change 0 < t at htp
  rcases hd i j with h|h <;> linarith

theorem fits_iff_cyclic_primal {p : ℕ → Pt} (hp : StrictRing p n) :
    Fits p n w ↔ ∃ T : Pattern n w, Cyclic T ∧ Primal p T := by
  constructor
  · intro h
    obtain ⟨L,s,b,hn,hg⟩ := tie_free h
    let T : Pattern n w := fun j => (s j, fun i => active (val (L j) (p i)))
    refine ⟨T,?_,(L,b),?_⟩
    · intro j i k l r ik kl lr rn
      simp only [dite_eq_left rn, dite_eq_left (show i < n by omega), dite_eq_left (show k < n by omega),
        dite_eq_left (show l < n by omega), T]
      exact affine_interval hp (L j) i k l r ik kl lr rn
    · rintro (⟨j,i⟩|i)
      · rcases (hn i j).lt_or_gt with a|a
        · simp [T, rows, signBit, active, not_lt.mpr a.le, a]
        · simp [T, rows, signBit, active, a]
      · have e (j : Fin w) : gate ((T j).2 i) (signBit (T j).1) * val (L j) (p i) =
            signBit (s j) * max (val (L j) (p i)) 0 := by
          rcases lt_or_ge 0 (val (L j) (p i)) with a|a
          · simp [T, gate, active, a, max_eq_left a.le]
          · simp [T, gate, active, not_lt.mpr a, max_eq_right a]
        simpa only [rows, e, score] using hg i
  · rintro ⟨_,_,h⟩
    exact primal_realizes h

theorem fits_pad {p : ℕ → Pt} (h : Fits p n w) : Fits p n (w+1) := by
  obtain ⟨L,c,b,h⟩ := h
  refine ⟨Fin.cons (0:Form) L,Fin.cons (0:ℝ) c,b,?_⟩
  simpa [Alternates, score, Fin.sum_univ_succ] using h

theorem fits_mono {p : ℕ → Pt} {k : ℕ} (h : Fits p n k) (le : k ≤ w) : Fits p n w := by
  induction le with
  | refl => exact h
  | step _ ih => exact fits_pad ih

/-- The preceding width suffices, including all head signs, off and full masks. -/
theorem cyclic_min_width_certificate_iff {p : ℕ → Pt} (hp : StrictRing p (2*m)) :
    Minimum (Fits p (2*m)) (w+1) ↔
    (∃ T : Pattern (2*m) (w+1), Cyclic T ∧ Primal p T) ∧
    (∀ T : Pattern (2*m) w, Cyclic T → Dual (rows p T)) := by
  constructor
  · rintro ⟨h,lo⟩
    refine ⟨(fits_iff_cyclic_primal hp).mp h,fun T _ => (pattern_duality p T).mp ?_⟩
    intro t
    exact Nat.not_succ_le_self w (lo w (primal_realizes t))
  · rintro ⟨h,d⟩
    refine ⟨(fits_iff_cyclic_primal hp).mpr h, fun k hk => ?_⟩
    by_contra! lt
    obtain ⟨T,ht,hp'⟩ := (fits_iff_cyclic_primal hp).mp (fits_mono hk (show k ≤ w by omega))
    exact (pattern_duality p T).mpr (d T ht) hp'

/-! ## Ordered points. A branch on each gap has the required slope sign. -/

abbrev Unit1 := ℝ × ℝ × ℝ

def pre (u : Unit1) (t : ℝ) := u.1 * t + u.2.1
def lineScore (U : Fin w → Unit1) (b r t : ℝ) :=
  (∑ j, (U j).2.2 * max (pre (U j) t) 0) + (r*t+b)

def Ordered (x : ℕ → ℝ) (n : ℕ) : Prop := ∀ i j, i < j → j < n → x i < x j

def LineFits (x : ℕ → ℝ) (n : ℕ) (r : ℝ) (w : ℕ) : Prop :=
  ∃ (U : Fin w → Unit1) (b : ℝ), Alternates n (fun i => lineScore U b r (x i))

def SkipFits (x : ℕ → ℝ) (n w : ℕ) : Prop := ∃ r, LineFits x n r w

def slope (U : Fin w → Unit1) (r : ℝ) (f : Fin w → Bool) :=
  (∑ j, gate (f j) ((U j).2.2 * (U j).1)) + r

def gapIndex (c : ℝ) (i : ℕ) := if 0 ≤ c then 2*((i+1)/2) else 2*(i/2)+1

def gapMask (x : ℕ → ℝ) (U : Fin w → Unit1) (i : ℕ) (j : Fin w) :=
  active (pre (U j) (x (gapIndex (U j).2.2 i)))

theorem branch_slope (U : Fin w → Unit1) (b r a d : ℝ)
    (ha : 0 < lineScore U b r a) (hd : lineScore U b r d < 0) :
    0 < slope U r (fun j => pick (U j).2.2 (pre (U j) a) (pre (U j) d)) * (a-d) := by
  let f (j : Fin w) := pick (U j).2.2 (pre (U j) a) (pre (U j) d)
  let B (t : ℝ) := (∑ j, gate (f j) (U j).2.2 * pre (U j) t) + (r*t+b)
  have pa : 0 < B a :=
    ha.trans_le (add_le_add (sum_le_sum fun j _ => (branch_sandwich _ _ _).1) le_rfl)
  have nd : B d < 0 :=
    lt_of_le_of_lt (add_le_add (sum_le_sum fun j _ => (branch_sandwich _ _ _).2) le_rfl) hd
  have eq : B a - B d = slope U r f * (a-d) := by
    unfold B slope
    rw [add_sub_add_comm, ← sum_sub_distrib, add_mul, sum_mul]
    congr 1
    · apply sum_congr rfl
      intro j _
      cases hj : f j <;> simp [gate, pre]
      ring
    · ring
  rw [← eq]
  exact sub_pos.mpr (nd.trans pa)

theorem gap_direction {x : ℕ → ℝ} (hx : Ordered x n) (U : Fin w → Unit1) (b r : ℝ)
    (hs : Alternates n (fun i => lineScore U b r (x i))) (i : ℕ) (hi : i+1 < n) :
    if i%2 = 0 then slope U r (gapMask x U i) < 0 else 0 < slope U r (gapMask x U i) := by
  have ha := hs i (by omega)
  have hd := hs (i+1) hi
  have lt := hx i (i+1) (by omega) hi
  split
  next e =>
    simp only [label, ite_eq_left e, ite_eq_right (show (i+1)%2 ≠ 0 by omega),
      one_mul, neg_one_mul, neg_pos] at ha hd
    have mask : gapMask x U i = fun j => pick (U j).2.2 (pre (U j) (x i)) (pre (U j) (x (i+1))) := by
      funext j
      unfold gapMask gapIndex pick
      simp only [show 2*((i+1)/2) = i by omega, show 2*(i/2)+1 = i+1 by omega]
      split <;> rfl
    rw [mask]
    exact neg_of_mul_pos_left (branch_slope U b r _ _ ha hd) (sub_nonpos.mpr lt.le)
  next e =>
    simp only [label, ite_eq_right e, ite_eq_left (show (i+1)%2 = 0 by omega),
      one_mul, neg_one_mul, neg_pos] at ha hd
    have mask : gapMask x U i = fun j => pick (U j).2.2 (pre (U j) (x (i+1))) (pre (U j) (x i)) := by
      funext j
      unfold gapMask gapIndex pick
      simp only [show 2*((i+1)/2) = i+1 by omega, show 2*(i/2)+1 = i by omega]
      split <;> rfl
    rw [mask]
    exact pos_of_mul_pos_left (branch_slope U b r _ _ hd ha) (sub_nonneg.mpr lt.le)

theorem gap_between {x : ℕ → ℝ} (hx : Ordered x n) (U : Fin w → Unit1)
    (j : Fin w) {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) (cn : c+1 < n)
    (e : gapMask x U a j = gapMask x U c j) : gapMask x U a j = gapMask x U b j := by
  let k := gapIndex (U j).2.2
  have mono : Monotone k := by
    intro i l il
    unfold k gapIndex
    split <;> omega
  have kn : k c < n := by unfold k gapIndex; split <;> omega
  have le (i l : ℕ) (il : i ≤ l) (ln : l < n) : x i ≤ x l :=
    il.eq_or_lt.elim (fun h => le_of_eq (congrArg x h)) fun h => (hx i l h ln).le
  have l := le _ _ (mono ab) ((mono bc).trans_lt kn)
  have r := le _ _ (mono bc) kn
  have between : (pre (U j) (x (k a)) ≤ pre (U j) (x (k b)) ∧
      pre (U j) (x (k b)) ≤ pre (U j) (x (k c))) ∨
      (pre (U j) (x (k c)) ≤ pre (U j) (x (k b)) ∧ pre (U j) (x (k b)) ≤ pre (U j) (x (k a))) := by
    rcases le_total 0 (U j).1 with h|h
    · exact Or.inl ⟨add_le_add_left (mul_le_mul_of_nonneg_left l h) _,
        add_le_add_left (mul_le_mul_of_nonneg_left r h) _⟩
    · exact Or.inr ⟨add_le_add_left (mul_le_mul_of_nonpos_left r h) _,
        add_le_add_left (mul_le_mul_of_nonpos_left l h) _⟩
  simp only [gapMask, active, decide_eq_decide] at e ⊢
  change 0 < pre (U j) (x (k a)) ↔ 0 < pre (U j) (x (k c)) at e
  rcases between with ⟨l',r'⟩|⟨l',r'⟩
  · exact ⟨fun h => h.trans_le l',fun h => e.mpr (h.trans_le r')⟩
  · exact ⟨fun h => (e.mp h).trans_le l',fun h => h.trans_le r'⟩

theorem ordered_width_lower {x : ℕ → ℝ} (hx : Ordered x n) {r : ℝ}
    (h : LineFits x n r w) : n-2 ≤ w := by
  obtain ⟨U,b,hs⟩ := h
  let f := gapMask x U
  have ch (i : Fin (n-2)) : ∃ j, f i j ≠ f (i+1) j := by
    by_contra! he
    have eq : gapMask x U i = gapMask x U (i+1) := funext he
    have a := gap_direction hx U b r hs i (by omega)
    have d := gap_direction hx U b r hs (i+1) (by omega)
    rw [eq] at a
    split at a <;> split at d <;> first | omega | linarith
  choose g hg using ch
  have diff (i k : Fin (n-2)) (lt : i.val < k.val) (eq : g i = g k) : False := by
    have a := hg i
    rw [eq] at a
    have d := hg k
    by_cases e : f i (g k) = f k (g k)
    · exact a (gap_between hx U _ (Nat.le_succ _) lt (by omega) e)
    · have z : f i (g k) = f (k+1) (g k) :=
        (Bool.eq_not_of_ne e).trans (Bool.eq_not_of_ne d.symm).symm
      exact e (gap_between hx U _ lt.le (Nat.le_succ _) (by omega) z)
  have gi : Function.Injective g := by
    intro i k e
    exact Fin.ext (le_antisymm (le_of_not_gt fun t => diff k i t e.symm)
      (le_of_not_gt fun t => diff i k t e))
  simpa using Fintype.card_le_of_injective g gi

theorem line_pad {x : ℕ → ℝ} {r : ℝ} (h : LineFits x n r w) : LineFits x n r (w+1) := by
  obtain ⟨U,b,h⟩ := h
  refine ⟨Fin.cons (0:Unit1) U,b,?_⟩
  simpa [Alternates, lineScore, Fin.sum_univ_succ] using h

theorem one_hinge_fails {x : ℕ → ℝ} (hx : Ordered x n) (hn : 3 ≤ n) :
    ¬ LineFits x n 0 1 := by
  rintro ⟨U,b,h⟩
  have a := gap_direction hx U b 0 h 0 (by omega)
  have d := gap_direction hx U b 0 h 1 (by omega)
  simp [slope, gate] at a d
  split_ifs at a d <;> linarith

private theorem two_bits_aux (a b : ℝ) (u v : ℕ → Bool)
    (hu : u 0 = u 2 → u 0 = u 1) (hv : v 0 = v 2 → v 0 = v 1)
    (ha : a ≤ 0)
    (p : gate (u 0) a + gate (v 0) b < 0)
    (q : 0 < gate (u 1) a + gate (v 1) b)
    (s : gate (u 2) a + gate (v 2) b < 0) : False := by
  have hb : 0 < b ∧ v 1 = true := by
    have neg : gate (u 1) a ≤ 0 := by unfold gate; split <;> linarith
    have pos : 0 < gate (v 1) b := by linarith
    cases e : v 1 <;> simp [gate, e] at pos
    exact ⟨pos,rfl⟩
  have h0 : u 0 = true := by
    by_contra e
    simp [gate, e] at p
    split at p <;> linarith [hb.1]
  have h2 : u 2 = true := by
    by_contra e
    simp [gate, e] at s
    split at s <;> linarith [hb.1]
  have h1 := hu (h0.trans h2.symm)
  simp only [gate, ← h1, h0, h2, hb.2, ite_true] at p q s
  by_cases t : v 0 = v 2
  · simp only [hv t, hb.2, ite_true] at p
    linarith
  · cases e : v 0
    · have f : v 2 = true := by rw [e] at t; exact (Bool.eq_not_of_ne (Ne.symm t)).trans rfl
      simp only [f, ite_true] at s
      linarith
    · simp only [e, ite_true] at p
      linarith

theorem two_hinges_fail {x : ℕ → ℝ} (hx : Ordered x n) (hn : 4 ≤ n) :
    ¬ LineFits x n 0 2 := by
  rintro ⟨U,b,h⟩
  have p := gap_direction hx U b 0 h 0 (by omega)
  have q := gap_direction hx U b 0 h 1 (by omega)
  have s := gap_direction hx U b 0 h 2 (by omega)
  simp [slope, Fin.sum_univ_succ] at p q s
  have mid (j : Fin 2) := gap_between hx U j (show 0 ≤ 1 by decide)
    (show 1 ≤ 2 by decide) (by omega)
  by_cases ha : (U 0).2.2 * (U 0).1 ≤ 0
  · exact two_bits_aux _ _ (fun i => gapMask x U i 0) (fun i => gapMask x U i 1)
      (mid 0) (mid 1) ha p q s
  · have hb : (U 1).2.2 * (U 1).1 ≤ 0 := by
      by_contra! e
      unfold gate at p
      split_ifs at p <;> linarith
    exact two_bits_aux _ _ (fun i => gapMask x U i 1) (fun i => gapMask x U i 0)
      (mid 1) (mid 0) hb (by rwa [add_comm]) (by rwa [add_comm]) (by rwa [add_comm])

/-! ## Attainment by a five-sample seed and successive right hinges -/

theorem extend_line {x : ℕ → ℝ} {r : ℝ} (hx : Ordered x (n+1)) (hn : 0 < n)
    (h : LineFits x n r w) : LineFits x (n+1) r (w+1) := by
  obtain ⟨U,b,hs⟩ := h
  let a := x (n-1)
  let c := (label n - lineScore U b r (x n)) / (x n - a)
  let W : Fin (w+1) → Unit1 := Fin.cons (1,-a,c) U
  have step (t : ℝ) : lineScore W b r t = c * max (t-a) 0 + lineScore U b r t := by
    simp [lineScore, W, pre, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]
  refine ⟨W,b, fun i hi => ?_⟩
  change 0 < label i * lineScore W b r (x i)
  rw [step]
  by_cases e : i = n
  · subst i
    have ha : a < x n := hx (n-1) n (by omega) (by omega)
    rw [max_eq_left (sub_nonneg.mpr ha.le), show c * (x n-a) = _ from
      div_mul_cancel₀ (label n - lineScore U b r (x n)) (sub_pos.mpr ha).ne', sub_add_cancel]
    unfold label
    split <;> norm_num
  · have le : x i ≤ a := by
      rcases lt_or_eq_of_le (show i ≤ n-1 by omega) with l|l
      · exact (hx _ _ l (by omega)).le
      · exact le_of_eq (congrArg x l)
    rw [max_eq_right (sub_nonpos.mpr le), mul_zero, zero_add]
    exact hs _ (by omega)

theorem ordered_prefix {x : ℕ → ℝ} (hx : Ordered x n) {k : ℕ} (h : k ≤ n) : Ordered x k :=
  fun i j ij jk => hx i j ij (jk.trans_le h)

theorem extend_many {x : ℕ → ℝ} {r : ℝ} {k : ℕ} (hx : Ordered x n)
    (hk : 0 < k) (le : k ≤ n) (h : LineFits x k r w) : LineFits x n r (w+(n-k)) := by
  induction n, le using Nat.le_induction with
  | base => simpa
  | succ n le ih =>
    rw [show w+(n+1-k) = w+(n-k)+1 by omega]
    exact extend_line hx (by omega) (ih (ordered_prefix hx (by omega)))

theorem ordered_skip_exact_width {x : ℕ → ℝ} (hx : Ordered x n) (hn : 2 ≤ n) :
    Minimum (SkipFits x n) (n-2) := by
  have d := sub_pos.mpr (hx 0 1 (by decide) (by omega))
  let r := (-2:ℝ)/(x 1-x 0)
  have seed : LineFits x 2 r 0 := by
    refine ⟨fun _ => 0, 1-r*x 0, fun i hi => ?_⟩
    have eq : r * (x 1 - x 0) = -2 := div_mul_cancel₀ _ d.ne'
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> norm_num [label, lineScore]
    linarith
  refine ⟨⟨r,?_⟩,?_⟩
  · simpa using extend_many hx (by decide) hn seed
  · rintro w ⟨s,h⟩
    exact ordered_width_lower hx h

theorem ordered_always_on_upper {x : ℕ → ℝ} (hx : Ordered x n) (hn : 1 ≤ n) :
    LineFits x n 0 (n-1) := by
  have seed : LineFits x 1 0 0 := by
    refine ⟨fun _ => 0,1, fun i hi => ?_⟩
    have : i = 0 := by omega
    simp [this, label, lineScore]
  simpa using extend_many hx (by decide) hn seed

/-- The left-facing third hinge supplies the initial slope. The later slope
is then the third slope minus the first. Both free endpoint values are positive. -/
theorem five_knot_seed {x : ℕ → ℝ} (hx : Ordered x 5) : LineFits x 5 0 3 := by
  have h0 := hx 0 1 (by decide) (by decide)
  have h1 := hx 1 2 (by decide) (by decide)
  have h2 := hx 2 3 (by decide) (by decide)
  have h3 := hx 3 4 (by decide) (by decide)
  let u := (2:ℝ)/(x 2-x 1)
  let v := (-2:ℝ)/(x 3-x 2)
  let s := v - 2/(x 1-x 0) - 2/(x 4-x 3)
  have eu : u * (x 2-x 1) = 2 := div_mul_cancel₀ _ (sub_pos.mpr h1).ne'
  have ev : v * (x 3-x 2) = -2 := div_mul_cancel₀ _ (sub_pos.mpr h2).ne'
  have vp : v < 0 := div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr h2)
  have p0 : 0 < 2/(x 1-x 0) := div_pos (by norm_num) (sub_pos.mpr h0)
  have p3 : 0 < 2/(x 4-x 3) := div_pos (by norm_num) (sub_pos.mpr h3)
  have a : s * (x 1-x 0) < -2 := by
    have ls : s < -2/(x 1-x 0) := by unfold s; rw [neg_div]; linarith
    exact (lt_div_iff₀ (sub_pos.mpr h0)).mp ls
  have d : 2 < (v-s) * (x 4-x 3) := by
    apply (div_lt_iff₀ (sub_pos.mpr h3)).mp
    unfold s
    linarith
  refine ⟨![(-1,x 3,-s),(1,-x 1,u-s),(1,-x 2,v-u)],-1+s*(x 3-x 1),fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> norm_num [label, lineScore, pre, Fin.sum_univ_succ,
    max_eq_left (show 0 ≤ -x 0 + x 3 by linarith),
    max_eq_left (show 0 ≤ -x 1 + x 3 by linarith),
    max_eq_left (show 0 ≤ -x 2 + x 3 by linarith),
    max_eq_right (show -x 4 + x 3 ≤ 0 by linarith),
    max_eq_right (show x 0 + -x 1 ≤ 0 by linarith),
    max_eq_right (show x 0 + -x 2 ≤ 0 by linarith),
    max_eq_right (show x 1 + -x 2 ≤ 0 by linarith),
    max_eq_left (show 0 ≤ x 2 + -x 1 by linarith),
    max_eq_left (show 0 ≤ x 3 + -x 1 by linarith),
    max_eq_left (show 0 ≤ x 3 + -x 2 by linarith),
    max_eq_left (show 0 ≤ x 4 + -x 1 by linarith),
    max_eq_left (show 0 ≤ x 4 + -x 2 by linarith)] <;> linarith only [eu,ev,a,d]

def orderedWidth (n : ℕ) : ℕ := if n ≤ 4 then n-1 else n-2

/-- Exact for every ordered finite panel of length at least three. -/
theorem ordered_relu_no_skip_exact_width {x : ℕ → ℝ} (hx : Ordered x n) (hn : 3 ≤ n) :
    Minimum (LineFits x n 0) (orderedWidth n) := by
  unfold orderedWidth
  split
  next h =>
    refine ⟨ordered_always_on_upper hx (by omega), fun w hw => ?_⟩
    have lo := ordered_width_lower hx hw
    by_contra! lt
    rcases (show w = 1 ∨ w = 2 by omega) with e|e
    · subst w
      exact one_hinge_fails hx hn hw
    · subst w
      exact two_hinges_fail hx (by omega) hw
  next h =>
    refine ⟨?_,fun _ hw => ordered_width_lower hx hw⟩
    have le : 5 ≤ n := by omega
    have seed := five_knot_seed (ordered_prefix hx le)
    rw [show n-2 = 3+(n-5) by omega]
    exact extend_many hx (by decide) le seed

theorem ordered_large_exact {x : ℕ → ℝ} (hx : Ordered x n) (hn : 5 ≤ n) :
    Minimum (LineFits x n 0) (n-2) := by
  simpa [orderedWidth, show ¬ n ≤ 4 by omega] using ordered_relu_no_skip_exact_width hx (by omega)

theorem skip_connection_reduces_width_witness :
    Minimum (LineFits (fun i => (i:ℝ)) 3 0) 2 ∧ Minimum (SkipFits (fun i => (i:ℝ)) 3) 1 ∧
    Minimum (LineFits (fun i => (i:ℝ)) 4 0) 3 ∧ Minimum (SkipFits (fun i => (i:ℝ)) 4) 2 := by
  have h (k : ℕ) : Ordered (fun i => (i:ℝ)) k := by intro i j ij _; exact Nat.cast_lt.mpr ij
  exact ⟨ordered_relu_no_skip_exact_width (h 3) (by decide), ordered_skip_exact_width (h 3) (by decide),
    ordered_relu_no_skip_exact_width (h 4) (by decide), ordered_skip_exact_width (h 4) (by decide)⟩

theorem three_point_obstruction :
    ¬ LineFits (fun i => (i:ℝ)) 3 0 (3-2) ∧
    Alternates 3 (fun i => lineScore ![(1,-1,4)] 1 (-2) (i:ℝ)) := by
  refine ⟨one_hinge_fails (by intro i j ij _; exact Nat.cast_lt.mpr ij) (by decide), fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> norm_num [label, lineScore, pre, max_def]

/-! ## Integer panels, checked in the kernel and transported to real networks -/

abbrev ZPt := ℤ × ℤ
abbrev ZUnit := ℤ × ℤ × ℤ × ℤ

def panel (P : List ZPt) (i : ℕ) : Pt :=
  (((P.getD i (0,0)).1:ℝ), ((P.getD i (0,0)).2:ℝ))

def areaZ (a b c : ZPt) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def scoreZ (U : Fin w → ZUnit) (b : ℤ) (x : ZPt) : ℤ :=
  (∑ j, (U j).2.2.2 * max ((U j).1 * x.1 + (U j).2.1 * x.2 + (U j).2.2.1) 0) + b

theorem lift_panel (P : List ZPt) (U : Fin w → ZUnit) (b : ℤ)
    (ho : ∀ k, k < n → ∀ j, j < k → ∀ i, i < j →
      0 < areaZ (P.getD i (0,0)) (P.getD j (0,0)) (P.getD k (0,0)))
    (hs : ∀ i, i < n → 0 < (if i%2 = 0 then (1:ℤ) else -1) * scoreZ U b (P.getD i (0,0))) :
    StrictRing (panel P) n ∧ Fits (panel P) n w := by
  constructor
  · intro i j k ij jk kn
    simp only [area, panel]
    have a := ho k kn j jk i ij
    unfold areaZ at a
    exact_mod_cast a
  · refine ⟨fun j => ((U j).1,(U j).2.1,(U j).2.2.1),fun j => (U j).2.2.2,b,fun i hi => ?_⟩
    have a := hs i hi
    simp only [scoreZ] at a
    simp only [panel, label, score, val]
    split <;> rename_i e <;> simp only [e, ↓reduceIte] at a <;> exact_mod_cast a

def skew6 : List ZPt := [(5,0),(4,3),(3,4),(-5,0),(3,-4),(4,-3)]
def oct8 : List ZPt := [(6,6),(0,10),(-6,12),(-10,10),(-12,6),(-10,0),(-6,-6),(0,-10)]
def lattice12 : List ZPt :=
  [(5,0),(4,3),(3,4),(0,5),(-3,4),(-4,3),(-5,0),(-4,-3),(-3,-4),(0,-5),(3,-4),(4,-3)]

def fork : Fin 2 → ZUnit := ![(20,36,5,1),(20,-36,5,1)]
def fan : Fin 3 → ZUnit := ![(1,0,0,1),(0,1,0,1),(-1,-1,0,1)]
def blades : Fin 3 → ZUnit := ![(4,3,0,-2),(-4,3,0,-2),(0,-6,0,-2)]

theorem skew_hexagon_exact_width :
    StrictRing (panel skew6) 6 ∧ Minimum (Fits (panel skew6) 6) 2 := by
  obtain ⟨hp,h⟩ := lift_panel (n := 6) skew6 fork (-200) (by decide) (by decide)
  refine ⟨hp,h,fun w hw => ?_⟩
  have a := (cyclic_crossing_capacity (m := 3) (by decide) hp hw).1
  omega

theorem octagon_exact_width :
    StrictRing (panel oct8) 8 ∧ Minimum (Fits (panel oct8) 8) 3 := by
  obtain ⟨hp,h⟩ := lift_panel (n := 8) oct8 fan (-11) (by decide) (by decide)
  refine ⟨hp,h,fun w hw => ?_⟩
  have a := (cyclic_crossing_capacity (m := 4) (by decide) hp hw).2
  by_contra! lt
  have b : 2^w ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

set_option maxHeartbeats 1200000 in
theorem lattice12_exact_width :
    StrictRing (panel lattice12) 12 ∧ Minimum (Fits (panel lattice12) 12) 3 := by
  obtain ⟨hp,h⟩ := lift_panel (n := 12) lattice12 blades 49 (by decide) (by decide)
  refine ⟨hp,h,fun w hw => ?_⟩
  have a := (cyclic_crossing_capacity (m := 6) (by decide) hp hw).1
  omega

theorem octagon_and_lattice12_exact_widths :
    Minimum (Fits (panel oct8) 8) 3 ∧ Minimum (Fits (panel lattice12) 12) 3 :=
  ⟨octagon_exact_width.2,lattice12_exact_width.2⟩

theorem nonconvex_countermodel :
    ∃ p : ℕ → Pt, ¬ StrictRing p 10 ∧ Fits p 10 1 := by
  let p (i : ℕ) : Pt := (i,label i)
  have h : Fits p 10 1 := by
    refine ⟨fun _ => (0,1,0),fun _ => 2,-1, fun i _ => ?_⟩
    simp only [p, score, val, label, Fin.sum_univ_succ]
    split <;> norm_num [max_def]
  refine ⟨p,fun hp => ?_,h⟩
  have a := (cyclic_crossing_capacity (m := 5) (by decide) hp h).1
  omega

/-! ## A search limit for each strictly convex instance -/

def chord (a b : Pt) : Form := (b.2-a.2, a.1-b.1, a.2*b.1-a.1*b.2)

theorem chord_eval (a b x : Pt) : val (chord a b) x = area a x b := by
  unfold val chord area
  ring

theorem isolate_even {p : ℕ → Pt} (hm : 2 ≤ m) (hp : StrictRing p (2*m)) (j : Fin m) :
    ∃ l, 0 < val l (p (2*j)) ∧ ∀ i, i < 2*m → i%2 ≠ 0 → val l (p i) ≤ 0 := by
  by_cases z : j.val = 0
  · let k := 2*m-1
    have lk : 1 < k := by unfold k; omega
    have kn : k < 2*m := by unfold k; omega
    refine ⟨chord (p k) (p 1),?_,?_⟩
    · rw [chord_eval,z,mul_zero,show area (p k) (p 0) (p 1) = area (p 0) (p 1) (p k) by
        unfold area; ring]
      exact hp _ _ _ (by decide) lk kn
    · intro i hi odd
      rw [chord_eval]
      rcases (show i = 1 ∨ i = k ∨ (1 < i ∧ i < k) by unfold k; omega) with e|e|⟨l,r⟩
      · rw [e]; simp [area, mul_comm]
      · rw [e]; simp [area]
      · rw [show area (p k) (p i) (p 1) = -area (p 1) (p i) (p k) by unfold area; ring]
        exact neg_nonpos.mpr (hp _ _ _ l r kn).le
  · let a := 2*j.val-1
    let b := 2*j.val+1
    have ab : a < b := by unfold a b; omega
    have bn : b < 2*m := by unfold b; omega
    refine ⟨chord (p a) (p b),?_,?_⟩
    · rw [chord_eval]
      exact hp _ _ _ (by unfold a; omega) (by unfold b; omega) bn
    · intro i hi odd
      rw [chord_eval]
      rcases (show i = a ∨ i = b ∨ i < a ∨ b < i by unfold a b; omega) with e|e|l|r
      · rw [e]; simp [area]
      · rw [e]; simp [area, mul_comm]
      · rw [show area (p a) (p i) (p b) = -area (p i) (p a) (p b) by unfold area; ring]
        exact neg_nonpos.mpr (hp _ _ _ l ab bn).le
      · rw [show area (p a) (p i) (p b) = -area (p a) (p b) (p i) by unfold area; ring]
        exact neg_nonpos.mpr (hp _ _ _ ab r hi).le

theorem cyclic_width_upper {p : ℕ → Pt} (hm : 2 ≤ m) (hp : StrictRing p (2*m)) :
    Fits p (2*m) m := by
  choose L hL using isolate_even hm hp
  let c (j : Fin m) := 2 / val (L j) (p (2*j))
  refine ⟨L,c,-1,fun i hi => ?_⟩
  by_cases e : i%2 = 0
  · let k : Fin m := ⟨i/2, by omega⟩
    have eq : i = 2*k.val := by dsimp [k]; omega
    have hv : 0 < val (L k) (p i) := by
      rw [eq]
      exact (hL k).1
    have bound : (2:ℝ) ≤ ∑ j, c j * max (val (L j) (p i)) 0 := by
      have one : c k * max (val (L k) (p i)) 0 = 2 := by
        rw [max_eq_left hv.le]
        unfold c
        rw [← eq, div_mul_cancel₀ _ hv.ne']
      rw [← one]
      exact single_le_sum (f := fun j => c j * max (val (L j) (p i)) 0)
        (fun j _ => mul_nonneg (div_nonneg (by norm_num) (hL j).1.le) (le_max_right _ _))
        (mem_univ k)
    simp only [label, ite_eq_left e, one_mul, score]
    linarith
  · have off (j : Fin m) : max (val (L j) (p i)) 0 = 0 := max_eq_right ((hL j).2 i hi e)
    simp [label, e, score, off]

theorem cyclic_search_complete {p : ℕ → Pt} (hm : 2 ≤ m) (hp : StrictRing p (2*m)) :
    ∃ k ≤ m, Minimum (Fits p (2*m)) k ∧ m ≤ 2*k ∧ m+1 ≤ 2^k := by
  classical
  have h : ∃ k, Fits p (2*m) k := ⟨m, cyclic_width_upper hm hp⟩
  have hit := Nat.find_spec h
  exact ⟨Nat.find h, Nat.find_min' h (cyclic_width_upper hm hp),
    ⟨hit,fun _ hw => Nat.find_min' h hw⟩,cyclic_crossing_capacity hm hp hit⟩

/-- The positive-iff-strict convention is equivalent at fixed width when
a freely adjustable output bias is available on this finite sample. -/
theorem threshold_shift (s : ℕ → ℝ) (k : ℕ) :
    (∃ b : ℝ, ∀ i, i < k → (0 < s i + b ↔ i%2 = 0)) ↔
      ∃ b : ℝ, Alternates k (fun i => s i + b) := by
  constructor
  · rintro ⟨b,h⟩
    have ev : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i : Fin k, d < s i + b ∨ s i + b ≤ 0 := by
      apply eventually_all.mpr
      intro i
      rcases lt_or_ge 0 (s i + b) with a|a
      · exact (eventually_lt_nhds a).mono fun _ hd => Or.inl hd
      · exact Eventually.of_forall fun _ => Or.inr a
    obtain ⟨d,hd,pos⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
      eventually_mem_nhdsWithin).exists
    change 0 < d at pos
    have off : ∀ i, i < k → i%2 ≠ 0 → s i + b ≤ 0 :=
      fun i hi e => le_of_not_gt (fun a => e ((h i hi).mp a))
    refine ⟨b-d,fun i hi => ?_⟩
    change 0 < label i * (s i + (b-d))
    rw [← add_sub_assoc]
    by_cases e : i%2 = 0
    · have a : d < s i + b ∨ s i + b ≤ 0 := hd ⟨i,hi⟩
      simp only [label, ite_eq_left e, one_mul]
      exact sub_pos.mpr (a.resolve_right ((h i hi).mpr e).not_ge)
    · simp only [label, ite_eq_right e, neg_one_mul, neg_pos]
      exact sub_neg.mpr ((off i hi e).trans_lt pos)
  · rintro ⟨b,h⟩
    refine ⟨b,fun i hi => ?_⟩
    have t := h i hi
    by_cases e : i%2 = 0
    · simpa [e, label] using t
    · simp only [e, label, ↓reduceIte, neg_one_mul, neg_pos] at t
      exact ⟨fun a => False.elim (a.not_ge t.le),fun a => False.elim (e a)⟩

/-- A weighted combination of certificate rows as one linear functional. -/
def rowSum (p : ℕ → Pt) (T : Pattern n w) (q : Row n w → ℝ) : Params w →ₗ[ℝ] ℝ where
  toFun v := ∑ i, q i * rows p T v i
  map_add' v u := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have h := rows_linear p T 1 1 v u i
    simp only [one_smul, one_mul] at h
    rw [h, mul_add]
  map_smul' a v := by
    simp only [RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    have h := rows_linear p T a 0 v v i
    simp only [zero_smul, add_zero, zero_mul] at h
    rw [h, mul_left_comm]

/-- Annihilation needs only one scalar equality per basis vector. Any
coordinate basis can be used, including the bias and the three columns per unit. -/
def BasisDual {d : ℕ} (B : Module.Basis (Fin d) ℝ (Params w))
    (p : ℕ → Pt) (T : Pattern n w) : Prop :=
  ∃ q : Row n w → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
    ∀ k : Fin d, ∑ i, q i * rows p T (B k) i = 0

theorem finite_dual_iff {d : ℕ} (B : Module.Basis (Fin d) ℝ (Params w))
    (p : ℕ → Pt) (T : Pattern n w) : Dual (rows p T) ↔ BasisDual B p T := by
  constructor
  · rintro ⟨q,nn,s,h⟩
    exact ⟨q,nn,s,fun k => h (B k)⟩
  · rintro ⟨q,nn,s,h⟩
    have eq : rowSum p T q = 0 := B.ext fun k => h k
    refine ⟨q,nn,s,fun v => ?_⟩
    change rowSum p T q v = 0
    rw [eq]
    rfl

theorem finite_certificate_iff {p : ℕ → Pt} (hp : StrictRing p (2*m)) :
    Minimum (Fits p (2*m)) (w+1) ↔
    (∃ T : Pattern (2*m) (w+1), Cyclic T ∧ Primal p T) ∧
    (∀ T : Pattern (2*m) w, Cyclic T → BasisDual (Module.finBasis ℝ (Params w)) p T) := by
  simp only [cyclic_min_width_certificate_iff hp, ← finite_dual_iff]

end V8M12

#print axioms V8M12.minimum_unique
#print axioms V8M12.branch_sandwich
#print axioms V8M12.affine_interval
#print axioms V8M12.directed_crossing_unique
#print axioms V8M12.crossing_count
#print axioms V8M12.branch_eval
#print axioms V8M12.cyclic_crossing_capacity
#print axioms V8M12.strict_alternative
#print axioms V8M12.rows_linear
#print axioms V8M12.pattern_duality
#print axioms V8M12.primal_realizes
#print axioms V8M12.shrink_val
#print axioms V8M12.absorb_head
#print axioms V8M12.tie_free
#print axioms V8M12.fits_iff_cyclic_primal
#print axioms V8M12.fits_pad
#print axioms V8M12.fits_mono
#print axioms V8M12.cyclic_min_width_certificate_iff
#print axioms V8M12.branch_slope
#print axioms V8M12.gap_direction
#print axioms V8M12.gap_between
#print axioms V8M12.ordered_width_lower
#print axioms V8M12.line_pad
#print axioms V8M12.one_hinge_fails
#print axioms V8M12.two_hinges_fail
#print axioms V8M12.extend_line
#print axioms V8M12.ordered_prefix
#print axioms V8M12.extend_many
#print axioms V8M12.ordered_skip_exact_width
#print axioms V8M12.ordered_always_on_upper
#print axioms V8M12.five_knot_seed
#print axioms V8M12.ordered_relu_no_skip_exact_width
#print axioms V8M12.ordered_large_exact
#print axioms V8M12.skip_connection_reduces_width_witness
#print axioms V8M12.three_point_obstruction
#print axioms V8M12.lift_panel
#print axioms V8M12.skew_hexagon_exact_width
#print axioms V8M12.octagon_exact_width
#print axioms V8M12.lattice12_exact_width
#print axioms V8M12.octagon_and_lattice12_exact_widths
#print axioms V8M12.nonconvex_countermodel
#print axioms V8M12.chord_eval
#print axioms V8M12.isolate_even
#print axioms V8M12.cyclic_width_upper
#print axioms V8M12.cyclic_search_complete
#print axioms V8M12.threshold_shift
#print axioms V8M12.finite_dual_iff
#print axioms V8M12.finite_certificate_iff
