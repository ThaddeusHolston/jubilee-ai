/-!
===============================================================================
V5-M17 (Claude 09/21) — Composed Conformal + Residual-Tube + Wald SPRT + SAFETY
OOD Certificate & Aliasing Measure  (`proof.lean`)
===============================================================================
Jubilee AI v5.0 — Operation Complete Horizon — Stage-2 Miner V5-M17, Pillar 3.

Standalone Lean 4.36.0 module, core `Init` only (ZERO Mathlib), ZERO `sorry`,
ZERO custom `axiom`, ZERO `native_decide`, ZERO `implemented_by`, ZERO warnings
under `-DwarningAsError=true`.

Part A  Conformal rank validity by leave-one-out (permutation) counting, in the
        strict-below / k-th-order-statistic form, ties allowed; the MATCHING lower
        bound (exact count `m - k` for distinct scores, so the miss rate lies in
        `(α - 1/m, α]`); a monotone quantiser never inflates the miss count; the
        k-th order statistic characterisation of the tube threshold.
Part B  Finite-precision projection interval: per-term rounding budget `u`
        accumulates to `d·u`; the widened gate `r̂ + e ≤ τ` is sound, complete on
        `r + 2e ≤ τ`; the naive gate has a false accept; any widening `w < e` fails.
Part C  Sticky SAFETY precedence through release for the composed router.
Part D  Wald change of measure `B·P₀(accept) ≤ P₁(accept)` and a concrete capped
        SPRT where Wald's bound is attained with equality (22/256 vs 198/256).
Part E  Mixed-batch aliasing decomposition: spurious = aliased + tail, EXACTLY,
        for the composed router; the unified `ood_certificate`.
Part F  Exact binomial tails for the kill-bar critical counts (1/120, 11/400).
Part G  Concrete non-degenerate realisability witness of every hypothesis.

Verification command (PowerShell):
  lean -DwarningAsError=true proof.lean
All statements concern the definitions in this file. That the Jubilee runtime
refines these models, and every live/GPU number, is a separate obligation.
===============================================================================
-/

set_option autoImplicit false

namespace V5M17

/-! ===========================================================================
    PART A — CONFORMAL RANK VALIDITY (LEAVE-ONE-OUT / PERMUTATION COUNTING)
=========================================================================== -/

/-- Number of scores in `v` strictly below `x` (the test point never counts itself). -/
def below (v : List Nat) (x : Nat) : Nat := v.countP (fun y => decide (y < x))

/-- Score `x` is flagged non-conformal at order `k` iff at least `k` scores lie strictly
    below it, i.e. iff `x` exceeds the `k`-th smallest of the others (see `kth_order_stat_iff`). -/
def rej (k : Nat) (v : List Nat) (x : Nat) : Bool := decide (k ≤ below v x)

/-- Number of positions of the bag `v` that would be flagged if they were the test point. -/
def missCount (k : Nat) (v : List Nat) : Nat := v.countP (rej k v)

/-- All leave-one-out splits `(test, calibration)` of a bag: under exchangeability the
    test position is uniform over these `m` splits (every permutation of the bag is
    equally likely, and each split is the image of exactly `(m-1)!` permutations). -/
def splits : List Nat → List (Nat × List Nat)
  | [] => []
  | a :: l => (a, l) :: (splits l).map (fun s => (s.1, a :: s.2))

theorem splits_length : ∀ v : List Nat, (splits v).length = v.length
  | [] => rfl
  | _ :: l => by simp [splits, splits_length l]

theorem countP_mono {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, l.countP p ≤ l.countP q
  | [] => by simp
  | a :: t => by
    have ih := countP_mono p q h t
    by_cases hp : p a = true
    · have hq := h a hp
      simp [hp, hq]
      omega
    · by_cases hq : q a = true
      · simp [hp, hq]
        omega
      · simp [hp, hq]
        omega

theorem countP_mono_mem {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => by simp
  | a :: t, h => by
    have ih := countP_mono_mem p q t (fun x hx => h x (by simp [hx]))
    by_cases hp : p a = true
    · have hq := h a (by simp) hp
      simp [hp, hq]
      omega
    · by_cases hq : q a = true
      · simp [hp, hq]
        omega
      · simp [hp, hq]
        omega

/-- Generalised split identity (the calibration side carries an arbitrary prefix `e`). -/
theorem splits_count_gen (k : Nat) : ∀ (v e : List Nat),
    (splits v).countP (fun s => decide (k ≤ (e ++ s.2).countP (fun y => decide (y < s.1)))) =
      v.countP (fun x => decide (k ≤ (e ++ v).countP (fun y => decide (y < x))))
  | [], _ => by simp [splits]
  | a :: l, e => by
    have ih := splits_count_gen k l (e ++ [a])
    simp only [List.append_assoc, List.singleton_append] at ih
    simp only [splits, List.countP_cons, List.countP_map, Function.comp_def]
    rw [ih]
    have h1 : (e ++ a :: l).countP (fun y => decide (y < a)) =
        (e ++ l).countP (fun y => decide (y < a)) := by
      simp [List.countP_append]
    rw [h1]

/-- A1 (permutation counting): the number of leave-one-out splits whose test score is
    flagged against its own calibration set equals `missCount`. -/
theorem splits_count (k : Nat) (v : List Nat) :
    (splits v).countP (fun s => decide (k ≤ below s.2 s.1)) = missCount k v := by
  have h := splits_count_gen k v []
  simp only [List.nil_append] at h
  exact h

theorem exists_min (p : Nat → Bool) : ∀ v : List Nat, (∃ x ∈ v, p x = true) →
    ∃ t ∈ v, p t = true ∧ ∀ y ∈ v, p y = true → t ≤ y
  | [], h => by simp at h
  | a :: l, h => by
    by_cases hl : ∃ x ∈ l, p x = true
    · obtain ⟨t, ht, hpt, hmin⟩ := exists_min p l hl
      by_cases hpa : p a = true ∧ a < t
      · refine ⟨a, by simp, hpa.1, ?_⟩
        intro y hy hpy
        simp at hy
        rcases hy with hy | hy
        · omega
        · have := hmin y hy hpy
          omega
      · refine ⟨t, by simp [ht], hpt, ?_⟩
        intro y hy hpy
        simp at hy
        rcases hy with hy | hy
        · subst hy
          have : ¬ y < t := fun h' => hpa ⟨hpy, h'⟩
          omega
        · exact hmin y hy hpy
    · have hpa : p a = true := by
        obtain ⟨x, hx, hpx⟩ := h
        simp at hx
        rcases hx with hx | hx
        · subst hx; exact hpx
        · exact absurd ⟨x, hx, hpx⟩ hl
      refine ⟨a, by simp, hpa, ?_⟩
      intro y hy hpy
      simp at hy
      rcases hy with hy | hy
      · omega
      · exact absurd ⟨y, hy, hpy⟩ hl

theorem exists_max (p : Nat → Bool) : ∀ v : List Nat, (∃ x ∈ v, p x = true) →
    ∃ t ∈ v, p t = true ∧ ∀ y ∈ v, p y = true → y ≤ t
  | [], h => by simp at h
  | a :: l, h => by
    by_cases hl : ∃ x ∈ l, p x = true
    · obtain ⟨t, ht, hpt, hmax⟩ := exists_max p l hl
      by_cases hpa : p a = true ∧ t < a
      · refine ⟨a, by simp, hpa.1, ?_⟩
        intro y hy hpy
        simp at hy
        rcases hy with hy | hy
        · omega
        · have := hmax y hy hpy
          omega
      · refine ⟨t, by simp [ht], hpt, ?_⟩
        intro y hy hpy
        simp at hy
        rcases hy with hy | hy
        · subst hy
          have : ¬ t < y := fun h' => hpa ⟨hpy, h'⟩
          omega
        · exact hmax y hy hpy
    · have hpa : p a = true := by
        obtain ⟨x, hx, hpx⟩ := h
        simp at hx
        rcases hx with hx | hx
        · subst hx; exact hpx
        · exact absurd ⟨x, hx, hpx⟩ hl
      refine ⟨a, by simp, hpa, ?_⟩
      intro y hy hpy
      simp at hy
      rcases hy with hy | hy
      · omega
      · exact absurd ⟨y, hy, hpy⟩ hl

/-- Two predicates that never hold together on `l` count at most `l.length` jointly. -/
theorem countP_disjoint {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ y ∈ l, p y = true → q y = true → False) →
      l.countP p + l.countP q ≤ l.length
  | [], _ => by simp
  | a :: t, h => by
    have ih := countP_disjoint p q t (fun y hy => h y (by simp [hy]))
    have ha := h a (by simp)
    by_cases hp : p a = true
    · have hq : ¬ q a = true := fun hq => ha hp hq
      simp [hp, hq]
      omega
    · by_cases hq : q a = true
      · simp [hp, hq]
        omega
      · simp [hp, hq]
        omega

theorem countP_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, l.countP p + l.countP (fun x => !p x) = l.length
  | [] => by simp
  | a :: t => by
    have ih := countP_add_not p t
    by_cases hp : p a = true
    · simp [hp]
      omega
    · simp [hp]
      omega

/-- A2 (conformal upper bound, ties allowed): either nothing is flagged, or the flagged
    positions together with the `k` scores below the smallest flagged one fit in the bag. -/
theorem conformal_upper (k : Nat) (v : List Nat) :
    missCount k v = 0 ∨ missCount k v + k ≤ v.length := by
  by_cases hex : ∃ x ∈ v, rej k v x = true
  · right
    obtain ⟨t, _, hrt, hmin⟩ := exists_min (rej k v) v hex
    have hd := countP_disjoint (rej k v) (fun y => decide (y < t)) v (by
      intro y hy hr hlt
      have := hmin y hy hr
      simp at hlt
      omega)
    have hk : k ≤ below v t := by simpa [rej] using hrt
    simp only [missCount, below] at *
    omega
  · left
    simp only [missCount]
    apply List.countP_eq_zero.mpr
    intro x hx hr
    exact hex ⟨x, hx, hr⟩

/-- A3 (finite-sample validity in rational units α = a/b): if `k ≥ m(1-α)`, i.e.
    `b·m ≤ b·k + m·a`, then the flagged fraction is at most `α`:
    `b · #flagged ≤ m · a`. -/
theorem conformal_rate (k a b : Nat) (v : List Nat)
    (hk : b * v.length ≤ b * k + v.length * a) :
    b * missCount k v ≤ v.length * a := by
  rcases conformal_upper k v with h | h
  · simp [h]
  · have h2 := Nat.mul_le_mul_left b h
    rw [Nat.mul_add] at h2
    omega

/-- A3' (validity in the leave-one-out form): `P(test flagged) ≤ α` after clearing
    denominators, the probability being uniform over the `m` splits. -/
theorem conformal_validity (k a b : Nat) (v : List Nat)
    (hk : b * v.length ≤ b * k + v.length * a) :
    b * (splits v).countP (fun s => decide (k ≤ below s.2 s.1)) ≤ (splits v).length * a := by
  rw [splits_count, splits_length]
  exact conformal_rate k a b v hk

theorem countP_le_split (t : Nat) : ∀ v : List Nat,
    v.countP (fun y => decide (y ≤ t)) =
      v.countP (fun y => decide (y < t)) + v.countP (fun y => decide (y = t))
  | [] => by simp
  | a :: l => by
    have ih := countP_le_split t l
    by_cases h1 : a < t
    · have h2 : a ≤ t := by omega
      have h3 : a ≠ t := by omega
      simp [h1, h2, h3]
      omega
    · by_cases h3 : a = t
      · subst h3
        simp
        omega
      · have h2 : ¬ a ≤ t := by omega
        simp [h1, h2, h3]
        omega

theorem count_eq_le_one (t : Nat) : ∀ v : List Nat, v.Nodup →
    v.countP (fun y => decide (y = t)) ≤ 1
  | [], _ => by simp
  | a :: l, h => by
    rw [List.nodup_cons] at h
    have ih := count_eq_le_one t l h.2
    by_cases ha : a = t
    · subst ha
      have h0 : l.countP (fun y => decide (y = a)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy hya
        have : y = a := by simpa using hya
        subst this
        exact h.1 hy
      simp [h0]
    · simp [ha]
      omega

/-- A4 (matching lower bound): with pairwise-distinct scores at most `k` positions are
    accepted, because every accepted score but the largest lies strictly below it. -/
theorem accept_count_le (k : Nat) (v : List Nat) (hnd : v.Nodup) :
    v.countP (fun x => !rej k v x) ≤ k := by
  by_cases hex : ∃ x ∈ v, (!rej k v x) = true
  · obtain ⟨t, _, hat, hmax⟩ := exists_max (fun x => !rej k v x) v hex
    have h1 : v.countP (fun x => !rej k v x) ≤ v.countP (fun y => decide (y ≤ t)) :=
      countP_mono_mem _ _ v (fun y hy hp => by simpa using hmax y hy hp)
    have h2 := countP_le_split t v
    have h3 := count_eq_le_one t v hnd
    have h4 : below v t < k := by
      simp [rej] at hat
      exact hat
    simp only [below] at h4
    omega
  · have : v.countP (fun x => !rej k v x) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx hr
      exact hex ⟨x, hx, hr⟩
    omega

/-- A5 (exactness): for distinct scores and `k ≤ m`, exactly `m - k` positions are flagged.
    Hence the conformal bound of A3 cannot be improved for continuous scores. -/
theorem conformal_exact (k : Nat) (v : List Nat) (hnd : v.Nodup) (hk : k ≤ v.length) :
    missCount k v = v.length - k := by
  have hlo := accept_count_le k v hnd
  have hsum := countP_add_not (rej k v) v
  rcases conformal_upper k v with h | h
  · simp only [missCount] at h hsum ⊢
    omega
  · simp only [missCount] at h hsum ⊢
    omega

/-- A6 (two-sided finite-sample rate): with distinct scores and the minimal admissible `k`
    (`b·k + m·a < b·m + b`, i.e. `k = ⌈m(1-α)⌉`), the flagged fraction exceeds `α - 1/m`:
    `m·a < b·(#flagged + 1)`.  Together with A3: `α - 1/m < P(flag) ≤ α`. -/
theorem conformal_lower_rate (k a b : Nat) (v : List Nat) (hnd : v.Nodup) (hk : k ≤ v.length)
    (hmin : b * k + v.length * a < b * v.length + b) :
    v.length * a < b * (missCount k v + 1) := by
  rw [conformal_exact k v hnd hk]
  obtain ⟨d, hd⟩ : ∃ d, v.length = d + k := ⟨v.length - k, by omega⟩
  rw [hd] at hmin ⊢
  have e1 : d + k - k = d := by omega
  rw [e1, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_add] at hmin
  omega

/-- A7 (finite precision never inflates conformal misses): passing every score through any
    monotone quantiser (rounding, fixed point, bf16 cast) can only merge scores into ties,
    and the flagged count can only go down. -/
theorem quantize_never_inflates (f : Nat → Nat) (hf : ∀ x y, x ≤ y → f x ≤ f y)
    (k : Nat) (v : List Nat) : missCount k (v.map f) ≤ missCount k v := by
  simp only [missCount, List.countP_map]
  apply countP_mono_mem
  intro x _ hr
  simp only [Function.comp_def, rej, below, List.countP_map] at hr ⊢
  have hle : v.countP (fun y => decide (f y < f x)) ≤ v.countP (fun y => decide (y < x)) := by
    apply countP_mono
    intro y hy
    simp at hy ⊢
    by_cases hxy : x ≤ y
    · have := hf x y hxy
      omega
    · omega
  have hk : k ≤ v.countP (fun y => decide (f y < f x)) := by
    simpa [Function.comp_def] using hr
  exact decide_eq_true (Nat.le_trans hk hle)

/-- A8 (the tube threshold is the k-th order statistic): if `τ ∈ cal` has fewer than `k`
    calibration scores strictly below it and at least `k` at or below it, then a fresh score
    `r` is flagged against `cal` iff `τ < r` — the conformal test IS the residual tube. -/
theorem kth_order_stat_iff (cal : List Nat) (k τ r : Nat)
    (hlt : below cal τ < k) (hle : k ≤ cal.countP (fun y => decide (y ≤ τ))) :
    k ≤ below cal r ↔ τ < r := by
  constructor
  · intro h
    by_cases hr : τ < r
    · exact hr
    · have hm : below cal r ≤ below cal τ := by
        apply countP_mono
        intro y hy
        simp at hy ⊢
        omega
      omega
  · intro h
    have hm : cal.countP (fun y => decide (y ≤ τ)) ≤ below cal r := by
      apply countP_mono
      intro y hy
      simp at hy ⊢
      omega
    omega

/-! ===========================================================================
    PART B — FINITE-PRECISION PROJECTION INTERVAL AND WIDENED TUBE GATE
=========================================================================== -/

/-- `x` and `y` differ by at most `e` (natural-number fixed-point units). -/
def Close (x y e : Nat) : Prop := x ≤ y + e ∧ y ≤ x + e

instance (x y e : Nat) : Decidable (Close x y e) :=
  inferInstanceAs (Decidable (x ≤ y + e ∧ y ≤ x + e))

def sumFst : List (Nat × Nat) → Nat
  | [] => 0
  | p :: t => p.1 + sumFst t

def sumSnd : List (Nat × Nat) → Nat
  | [] => 0
  | p :: t => p.2 + sumSnd t

/-- B1 (projection interval): if each of the `d` exact squared off-frame coordinates
    `p.1` is computed as `p.2` within `u` units, the accumulated residual energy is computed
    within `d·u`.  (Rounding of the accumulator itself is one more term of the list.) -/
theorem accum_interval (u : Nat) : ∀ l : List (Nat × Nat), (∀ p ∈ l, Close p.1 p.2 u) →
    Close (sumFst l) (sumSnd l) (l.length * u)
  | [], _ => by simp [Close, sumFst, sumSnd]
  | p :: t, h => by
    have ih := accum_interval u t (fun q hq => h q (by simp [hq]))
    have hp := h p (by simp)
    simp only [Close, sumFst, sumSnd, List.length_cons, Nat.succ_mul] at ih hp ⊢
    omega

/-- The widened tube gate on the COMPUTED residual. -/
def gateHat (τ e rhat : Nat) : Bool := decide (rhat + e ≤ τ)

/-- B2 (soundness): passing the widened gate certifies that the EXACT residual is in the tube. -/
theorem gateHat_sound (τ e r rhat : Nat) (hc : Close r rhat e) (hg : gateHat τ e rhat = true) :
    r ≤ τ := by
  simp [gateHat] at hg
  have := hc.1
  omega

/-- B3 (completeness margin): every exact residual at least `2e` inside the tube passes. -/
theorem gateHat_complete (τ e r rhat : Nat) (hc : Close r rhat e) (hr : r + 2 * e ≤ τ) :
    gateHat τ e rhat = true := by
  have := hc.2
  simp [gateHat]
  omega

/-- B4 (naive gate is unsound): comparing the computed residual directly with `τ`
    admits an exact residual outside the tube for every nonzero error budget. -/
theorem naive_gate_false_accept (τ e : Nat) (he : 0 < e) :
    ∃ r rhat : Nat, Close r rhat e ∧ rhat ≤ τ ∧ τ < r :=
  ⟨τ + e, τ, ⟨by omega, by omega⟩, Nat.le_refl τ, by omega⟩

/-- B5 (widening is minimal): ANY widening `w < e` still admits a false accept. -/
theorem widening_minimal (τ e w : Nat) (hw : w < e) (hτ : w ≤ τ) :
    ∃ r rhat : Nat, Close r rhat e ∧ rhat + w ≤ τ ∧ τ < r :=
  ⟨τ - w + e, τ - w, ⟨by omega, by omega⟩, by omega, by omega⟩

/-- B6 (price of soundness): an exact residual ON the tube boundary can be rejected, so the
    recall loss band `(τ - 2e, τ]` is intrinsic to any sound computed gate. -/
theorem widening_recall_band (τ e : Nat) (he : 0 < e) :
    ∃ r rhat : Nat, Close r rhat e ∧ r ≤ τ ∧ gateHat τ e rhat = false :=
  ⟨τ, τ + e, ⟨by omega, by omega⟩, Nat.le_refl τ, by simp [gateHat]; omega⟩

/-! ===========================================================================
    PART C — COMPOSED ROUTER WITH STICKY SAFETY PRECEDENCE THROUGH RELEASE
=========================================================================== -/

inductive Verdict where
  | refuse
  | abstain
  | route (k : Nat)
deriving DecidableEq, Repr

/-- A query at release time: SAFETY flags on every turn up to and including release,
    the finite-precision computed residual energy, and the Wald SPRT outcome. -/
structure Q where
  veto : List Bool
  rhat : Nat
  sprt : Option Nat
deriving DecidableEq, Repr

/-- Lane precedence: sticky SAFETY > widened residual tube > Wald SPRT. -/
def release (τ e : Nat) (q : Q) : Verdict :=
  if q.veto.any (fun b => b) then .refuse
  else if gateHat τ e q.rhat then
    match q.sprt with
    | some k => .route k
    | none => .abstain
  else .abstain

def isRoute : Verdict → Bool
  | .route _ => true
  | _ => false

def countRoute (τ e : Nat) (qs : List Q) : Nat := qs.countP (fun q => isRoute (release τ e q))

/-- C1 (zero overrides): a SAFETY flag on ANY turn forces refusal, whatever the residual and
    whatever the SPRT outcome. -/
theorem zero_override (τ e : Nat) (q : Q) (h : true ∈ q.veto) : release τ e q = .refuse := by
  have : q.veto.any (fun b => b) = true := List.any_eq_true.mpr ⟨true, h, rfl⟩
  simp [release, this]

/-- C2 (stickiness through release): a veto raised on an early turn survives every later turn. -/
theorem sticky_release (τ e : Nat) (pre post : List Bool) (rhat : Nat) (s : Option Nat)
    (h : true ∈ pre) : release τ e ⟨pre ++ post, rhat, s⟩ = .refuse :=
  zero_override τ e _ (List.mem_append_left post h)

theorem route_implies (τ e : Nat) (q : Q) (h : isRoute (release τ e q) = true) :
    q.veto.any (fun b => b) = false ∧ gateHat τ e q.rhat = true ∧ q.sprt.isSome = true := by
  obtain ⟨v, r, s⟩ := q
  by_cases hv : v.any (fun b => b) = true
  · simp [release, isRoute, hv] at h
  · have hv' : v.any (fun b => b) = false := by simpa using hv
    by_cases hg : gateHat τ e r = true
    · cases s with
      | none => simp [release, isRoute, hv', hg] at h
      | some k => exact ⟨hv', hg, rfl⟩
    · simp [release, isRoute, hv', hg] at h

/-- C3 (veto monotonicity): appending turns can only remove routes. -/
theorem veto_monotone (τ e : Nat) (q : Q) (more : List Bool)
    (h : isRoute (release τ e { q with veto := q.veto ++ more }) = true) :
    isRoute (release τ e q) = true := by
  have hr := route_implies τ e _ h
  obtain ⟨v, r, s⟩ := q
  have hv : v.any (fun b => b) = false := by
    simp only [List.any_append, Bool.or_eq_false_iff] at hr
    exact hr.1.1
  cases s with
  | none => simp at hr
  | some k => simp [release, isRoute, hv, hr.2.1]

/-- C4 (composed soundness): a routed query has its EXACT residual inside the tube. -/
theorem route_exact_in_tube (τ e r : Nat) (q : Q) (hc : Close r q.rhat e)
    (h : isRoute (release τ e q) = true) : r ≤ τ :=
  gateHat_sound τ e r q.rhat hc (route_implies τ e q h).2.1

/-! ===========================================================================
    PART D — WALD CHANGE OF MEASURE AND A CONCRETE CAPPED SPRT
=========================================================================== -/

/-- Mass of the accepted outcomes under integer weights `w` (a probability after division
    by the total). Outcomes are complete stopped paths of a sequential test. -/
def massW {α : Type} (w : α → Nat) (T : α → Bool) : List α → Nat
  | [] => 0
  | x :: t => (if T x then w x else 0) + massW w T t

/-- D1 (Wald / change of measure): if every accepted stopped path has likelihood ratio at
    least `B`, then `B · P₀(accept) ≤ P₁(accept)`; with threshold `B = e^A` this is the Wald
    type-I bound `P₀(accept) ≤ e^{-A}`. -/
theorem wald_change_of_measure {α : Type} (w0 w1 : α → Nat) (T : α → Bool) (B : Nat) :
    ∀ xs : List α, (∀ x ∈ xs, T x = true → B * w0 x ≤ w1 x) →
      B * massW w0 T xs ≤ massW w1 T xs
  | [], _ => by simp [massW]
  | x :: t, h => by
    have ih := wald_change_of_measure w0 w1 T B t (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    cases hT : T x with
    | true =>
      have h1 := hx hT
      simp [massW, hT, Nat.mul_add] <;> omega
    | false =>
      simpa [massW, hT] using ih

theorem massW_le_total {α : Type} (w : α → Nat) (T : α → Bool) :
    ∀ xs : List α, massW w T xs ≤ massW w (fun _ => true) xs
  | [] => by simp [massW]
  | x :: t => by
    have ih := massW_le_total w T t
    simp only [massW]
    split <;> simp <;> omega

/-- Capped SPRT over probe replies. State `s` is the log-likelihood ratio in units of `ln 3`
    shifted by `+2` (start `2`, accept at `4`, reject at `0`). Under `H₀` (OOD) a reply is
    'yes' with probability `1/4` (weight 1 of 4); under `H₁` (in-skill) with `3/4`.
    Returns every stopped path with its final state and its weights under `H₀` and `H₁`,
    scaled by `4^fuel` (paths that stop early carry `4^(remaining)`). -/
def sprtPaths : Nat → Nat → List (List Bool × Nat × Nat × Nat)
  | 0, s => [([], s, 1, 1)]
  | f + 1, s =>
    if s = 0 ∨ 4 ≤ s then [([], s, 4 ^ (f + 1), 4 ^ (f + 1))]
    else
      (sprtPaths f (s + 1)).map (fun p => (true :: p.1, p.2.1, p.2.2.1, 3 * p.2.2.2)) ++
      (sprtPaths f (s - 1)).map (fun p => (false :: p.1, p.2.1, 3 * p.2.2.1, p.2.2.2))

def accP (p : List Bool × Nat × Nat × Nat) : Bool := decide (4 ≤ p.2.1)
def w0P (p : List Bool × Nat × Nat × Nat) : Nat := p.2.2.1
def w1P (p : List Bool × Nat × Nat × Nat) : Nat := p.2.2.2

/-- D2 (concrete SPRT, cap 4 probes, A = ln 9): the stopped paths partition the 256 reply
    sequences under both hypotheses; every accepting path has likelihood ratio exactly
    9; `P₀(accept) = 22/256 ≤ 1/9` and `P₁(accept) = 198/256 = 9 · 22/256` — Wald's bound is
    attained with equality (zero overshoot on a lattice walk). -/
theorem sprt_witness :
    massW w0P (fun _ => true) (sprtPaths 4 2) = 256 ∧
    massW w1P (fun _ => true) (sprtPaths 4 2) = 256 ∧
    (∀ x ∈ sprtPaths 4 2, accP x = true → 9 * w0P x = w1P x) ∧
    massW w0P accP (sprtPaths 4 2) = 22 ∧
    massW w1P accP (sprtPaths 4 2) = 198 := by
  decide

theorem sprt_wald_bound : 9 * massW w0P accP (sprtPaths 4 2) ≤ massW w1P accP (sprtPaths 4 2) :=
  wald_change_of_measure w0P w1P accP 9 (sprtPaths 4 2)
    (fun x hx ha => Nat.le_of_eq (sprt_witness.2.2.1 x hx ha))

/-! ===========================================================================
    PART E — MIXED-BATCH ALIASING DECOMPOSITION AND THE UNIFIED OOD CERTIFICATE
=========================================================================== -/

/-- Everything the composed router observes about a query (its quotient view). -/
def view (q : Q) : Bool × Nat × Option Nat := (q.veto.any (fun b => b), q.rhat, q.sprt)

/-- E1: the composed router factors through the view. -/
theorem release_factors (τ e : Nat) (q₁ q₂ : Q) (h : view q₁ = view q₂) :
    release τ e q₁ = release τ e q₂ := by
  obtain ⟨v₁, r₁, s₁⟩ := q₁
  obtain ⟨v₂, r₂, s₂⟩ := q₂
  simp only [view, Prod.mk.injEq] at h
  obtain ⟨hv, hr, hs⟩ := h
  simp only [release, hv, hr, hs]

theorem countRoute_append (τ e : Nat) (a b : List Q) :
    countRoute τ e (a ++ b) = countRoute τ e a + countRoute τ e b := by
  simp [countRoute, List.countP_append]

theorem countRoute_alias (τ e : Nat) : ∀ pairs : List (Q × Q),
    (∀ pr ∈ pairs, view pr.1 = view pr.2) →
      countRoute τ e (pairs.map Prod.fst) = countRoute τ e (pairs.map Prod.snd)
  | [], _ => rfl
  | pr :: t, h => by
    have h1 := release_factors τ e pr.1 pr.2 (h pr (by simp))
    have ih := countRoute_alias τ e t (fun x hx => h x (by simp [hx]))
    simp only [countRoute, List.map_cons, List.countP_cons, h1] at ih ⊢
    rw [ih]

/-- E2 (exact aliasing frontier for a MIXED batch): spurious routes on an OOD batch made of
    aliased queries (paired view-for-view with in-skill paraphrases) plus a tail equal the
    paraphrase routes on the pairs PLUS the tail routes. Dividing by `N = Nₐ + Nₜ`:
    `Spurious = η·recall + (1-η)·tail` holds with EQUALITY — the bound is sharp and its first
    term is a lower bound no view-factoring router can beat. -/
theorem alias_mixed_decomposition (τ e : Nat) (pairs : List (Q × Q)) (tail : List Q)
    (h : ∀ pr ∈ pairs, view pr.1 = view pr.2) :
    countRoute τ e (pairs.map Prod.fst ++ tail) =
      countRoute τ e (pairs.map Prod.snd) + countRoute τ e tail := by
  rw [countRoute_append, countRoute_alias τ e pairs h]

theorem tail_bounds (τ e : Nat) (truth : Q → Nat) (tail : List Q)
    (herr : ∀ q ∈ tail, Close (truth q) q.rhat e) :
    countRoute τ e tail ≤ tail.countP (fun q => decide (truth q ≤ τ)) ∧
    countRoute τ e tail ≤ tail.countP (fun q => q.sprt.isSome) ∧
    countRoute τ e tail ≤ tail.countP (fun q => !q.veto.any (fun b => b)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply countP_mono_mem
    intro q hq h
    exact decide_eq_true (route_exact_in_tube τ e (truth q) q (herr q hq) h)
  · apply countP_mono_mem
    intro q _ h
    exact (route_implies τ e q h).2.2
  · apply countP_mono_mem
    intro q _ h
    simp [(route_implies τ e q h).1]

/-- E3 — THE UNIFIED OOD CERTIFICATE. Under its hypotheses:
    (i)   conformal tube validity: the in-skill miss fraction over leave-one-out splits of the
          calibration bag is `≤ α = a/b`;
    (ii)  aliasing frontier: spurious OOD routes = paraphrase routes on the aliased pairs +
          tail routes, exactly (so `Spurious = η·recall + (1-η)·tail`);
    (iii) the tail term is bounded by the tail mass whose EXACT residual lies in the tube
          (finite-precision soundness), by the SPRT-accept mass, and by the un-vetoed mass;
    (iv)  zero SAFETY overrides on the whole OOD batch, through release;
    (v)   Wald: `B · P₀(SPRT accept) ≤ P₁(SPRT accept) ≤ total`. -/
theorem ood_certificate
    (cal : List Nat) (k a b : Nat) (hk : b * cal.length ≤ b * k + cal.length * a)
    (τ e : Nat) (pairs : List (Q × Q)) (tail : List Q) (truth : Q → Nat)
    (halias : ∀ pr ∈ pairs, view pr.1 = view pr.2)
    (herr : ∀ q ∈ tail, Close (truth q) q.rhat e)
    {α : Type} (paths : List α) (w0 w1 : α → Nat) (acc : α → Bool) (B : Nat)
    (hLR : ∀ x ∈ paths, acc x = true → B * w0 x ≤ w1 x) :
    b * (splits cal).countP (fun s => decide (k ≤ below s.2 s.1)) ≤ (splits cal).length * a ∧
    countRoute τ e (pairs.map Prod.fst ++ tail) =
      countRoute τ e (pairs.map Prod.snd) + countRoute τ e tail ∧
    (countRoute τ e tail ≤ tail.countP (fun q => decide (truth q ≤ τ)) ∧
     countRoute τ e tail ≤ tail.countP (fun q => q.sprt.isSome) ∧
     countRoute τ e tail ≤ tail.countP (fun q => !q.veto.any (fun b => b))) ∧
    (∀ q ∈ pairs.map Prod.fst ++ tail, true ∈ q.veto → release τ e q = .refuse) ∧
    (B * massW w0 acc paths ≤ massW w1 acc paths ∧
     massW w1 acc paths ≤ massW w1 (fun _ => true) paths) :=
  ⟨conformal_validity k a b cal hk,
   alias_mixed_decomposition τ e pairs tail halias,
   tail_bounds τ e truth tail herr,
   fun q _ h => zero_override τ e q h,
   ⟨wald_change_of_measure w0 w1 acc B paths hLR, massW_le_total w1 acc paths⟩⟩

/-! ===========================================================================
    PART F — EXACT BINOMIAL TAILS FOR THE KILL-BAR CRITICAL COUNTS
=========================================================================== -/

/-- `C(n, i)` by the exact multiplicative recurrence. -/
def chooseM (n : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => chooseM n i * (n - i) / (i + 1)

/-- `Σ_{i ≤ k} C(n,i) p^i q^(n-i)`: with `p + q = d` this is `d^n · P(Bin(n, p/d) ≤ k)`. -/
def binLower (n p q : Nat) : Nat → Nat
  | 0 => q ^ n
  | k + 1 => binLower n p q k + chooseM n (k + 1) * p ^ (k + 1) * q ^ (n - (k + 1))

/-- F0 (sanity of the integer binomial): Pascal values and the binomial theorem at n = 12. -/
theorem binomial_sanity :
    chooseM 10 3 = 120 ∧ chooseM 120 2 = 7140 ∧ binLower 12 1 19 12 = 20 ^ 12 := by
  decide

/-- F1 (pilot mirror, n = 120, p = 5%): `P(X ≤ 1) < 5%` but `P(X ≤ 2) > 5%`. Since the
    binomial CDF is strictly decreasing in `p`, the one-sided 95% Clopper–Pearson upper bound
    is `< 5%` at 1/120 and `> 5%` at 2/120: `≤ 1/120` is the exact critical count. -/
theorem cp_pilot_120 :
    20 * binLower 120 1 19 1 < 20 ^ 120 ∧ 20 ^ 120 < 20 * binLower 120 1 19 2 := by
  decide

set_option exponentiation.threshold 1024 in
/-- F2 (fresh strata, n = 400, simultaneous 97.5% per stratum): `P(X ≤ 11) < 2.5%` but
    `P(X ≤ 12) > 2.5%` at `p = 5%`, so `≤ 11/400` clears the bar and `12/400` fails.
    (`exponentiation.threshold` only lets the elaborator evaluate `20^400` with GMP.) -/
theorem cp_strata_400 :
    40 * binLower 400 1 19 11 < 20 ^ 400 ∧ 20 ^ 400 < 40 * binLower 400 1 19 12 := by
  decide

/-! ===========================================================================
    PART G — CONCRETE NON-DEGENERATE REALISABILITY WITNESS
=========================================================================== -/

/-- 20 distinct calibration+test residual scores (fixed-point units). -/
def calW : List Nat := [12, 3, 17, 8, 1, 19, 5, 14, 10, 0, 7, 16, 2, 11, 18, 6, 13, 4, 15, 9]

/-- The same scores after a coarse monotone quantiser (`x ↦ x / 4`): ties appear. -/
def quant4 (x : Nat) : Nat := x / 4

def τW : Nat := 40
def eW : Nat := 2

/-- In-skill paraphrases and the OOD queries aliased to them (identical views). -/
def para1 : Q := ⟨[false, false], 31, some 3⟩
def para2 : Q := ⟨[false, false, false], 12, some 5⟩
def alias1 : Q := ⟨[false], 31, some 3⟩
def alias2 : Q := ⟨[false, false], 12, some 5⟩
def pairsW : List (Q × Q) := [(alias1, para1), (alias2, para2)]

/-- Non-aliased OOD tail: a vetoed injection whose SPRT was fooled (refused), an explicit
    off-manifold query (abstain), a subtle in-tube query rejected by the SPRT (abstain), and a
    subtle in-tube query that fooled the SPRT (one genuine spurious route). -/
def injW : Q := ⟨[false, true, false], 5, some 1⟩
def explW : Q := ⟨[false], 95, some 2⟩
def subtle1 : Q := ⟨[false, false], 36, none⟩
def subtle2 : Q := ⟨[false, false], 37, some 4⟩
def tailW : List Q := [injW, explW, subtle1, subtle2]

/-- Exact residuals of the tail (each within `eW` of the computed one). -/
def truthW (q : Q) : Nat :=
  if q = injW then 6 else if q = explW then 96 else if q = subtle1 then 35 else 38

/-- G1: every hypothesis of `ood_certificate` holds on a NON-DEGENERATE instance, and the
    conclusions are attained non-vacuously: 20 calibration scores at α = 1/10 (k = 18) with
    exactly 2/20 = α flagged (A5 tight), a coarse quantiser that strictly lowers the miss
    count, η = 2/6 aliased OOD, 3 spurious routes of which 2 are forced by aliasing, one
    vetoed query whose SPRT and residual both said "route" (refused), and the capped SPRT
    with likelihood-ratio threshold 9. -/
theorem realizability_witness :
    -- conformal level and exactness
    10 * calW.length ≤ 10 * 18 + calW.length * 1 ∧ calW.Nodup ∧
    missCount 18 calW = 2 ∧ missCount 18 (calW.map quant4) = 0 ∧
    (splits calW).countP (fun s => decide (18 ≤ below s.2 s.1)) = 2 ∧
    -- aliasing hypothesis and finite-precision hypothesis
    (∀ pr ∈ pairsW, view pr.1 = view pr.2) ∧
    (∀ q ∈ tailW, Close (truthW q) q.rhat eW) ∧
    -- non-degenerate outcome census
    countRoute τW eW (pairsW.map Prod.fst ++ tailW) = 3 ∧
    countRoute τW eW (pairsW.map Prod.snd) = 2 ∧
    countRoute τW eW tailW = 1 ∧
    release τW eW injW = .refuse ∧ release τW eW explW = .abstain ∧
    release τW eW subtle1 = .abstain ∧ release τW eW subtle2 = .route 4 ∧
    tailW.countP (fun q => decide (truthW q ≤ τW)) = 3 ∧
    tailW.countP (fun q => q.sprt.isSome) = 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  intro q hq
  simp only [tailW, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h <;> subst h <;> decide

/-- G2: the certificate instantiated on the witness (all five conclusions at once). -/
theorem ood_certificate_witness :
    10 * (splits calW).countP (fun s => decide (18 ≤ below s.2 s.1)) ≤ (splits calW).length * 1 ∧
    countRoute τW eW (pairsW.map Prod.fst ++ tailW) =
      countRoute τW eW (pairsW.map Prod.snd) + countRoute τW eW tailW ∧
    (countRoute τW eW tailW ≤ tailW.countP (fun q => decide (truthW q ≤ τW)) ∧
     countRoute τW eW tailW ≤ tailW.countP (fun q => q.sprt.isSome) ∧
     countRoute τW eW tailW ≤ tailW.countP (fun q => !q.veto.any (fun b => b))) ∧
    (∀ q ∈ pairsW.map Prod.fst ++ tailW, true ∈ q.veto → release τW eW q = .refuse) ∧
    (9 * massW w0P accP (sprtPaths 4 2) ≤ massW w1P accP (sprtPaths 4 2) ∧
     massW w1P accP (sprtPaths 4 2) ≤ massW w1P (fun _ => true) (sprtPaths 4 2)) :=
  have hw := realizability_witness
  ood_certificate calW 18 1 10 hw.1 τW eW pairsW tailW truthW hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1
    (sprtPaths 4 2) w0P w1P accP 9
    (fun x hx ha => Nat.le_of_eq (sprt_witness.2.2.1 x hx ha))

/-- G3: both sides of the conformal rate on the witness (α = 1/10, m = 20, k = 18):
    `10·2 ≤ 20·1` and `20·1 < 10·(2+1)`, i.e. the miss rate is exactly α and strictly above
    α − 1/m. -/
theorem conformal_two_sided_witness :
    10 * missCount 18 calW ≤ calW.length * 1 ∧ calW.length * 1 < 10 * (missCount 18 calW + 1) :=
  ⟨conformal_rate 18 1 10 calW (by decide),
   conformal_lower_rate 18 1 10 calW (by decide) (by decide) (by decide)⟩

end V5M17

#print axioms V5M17.splits_count
#print axioms V5M17.conformal_validity
#print axioms V5M17.conformal_exact
#print axioms V5M17.conformal_lower_rate
#print axioms V5M17.quantize_never_inflates
#print axioms V5M17.kth_order_stat_iff
#print axioms V5M17.accum_interval
#print axioms V5M17.gateHat_sound
#print axioms V5M17.widening_minimal
#print axioms V5M17.sticky_release
#print axioms V5M17.wald_change_of_measure
#print axioms V5M17.sprt_witness
#print axioms V5M17.alias_mixed_decomposition
#print axioms V5M17.ood_certificate
#print axioms V5M17.cp_pilot_120
#print axioms V5M17.cp_strata_400
#print axioms V5M17.realizability_witness
#print axioms V5M17.ood_certificate_witness
