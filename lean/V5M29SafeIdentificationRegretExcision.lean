import Init

/-!
# V5-M29. Exact safe-exploration identification regret frontier and the
# registry-vs-retrain policy excision gap

Lean 4.36.0, `Init` only, exact `Nat`, `Int` and `Rat` arithmetic. There are
no placeholder proofs, no custom axioms, no compiler-trusted evaluation and no
implementation overrides.

What is new here, relative to the Stage-1 seeds (V5-C05 Part V and VII, V5-S07
section 5):

* Part A1. Finite model classes. One good world `A` and any finite list of
  hazardous worlds. A world `B` shadows `A` for `K_B` steps when it emits the
  same observations as `A` on every probe-free history and the uncertain action
  is hazardous in `B` at those steps. Every agent with zero violations in every
  listed world misses the better action of `A` on at least `min T K*` of the
  first `T` steps, where `K* = max_B K_B`. The two-world bound of C05
  (`miss_lower`) is the special case of one world that is hazardous at every
  step. Here hazard may end: funding a probe from a tank (the S07 passivity
  game) is a hazard that stops at the funding time.
* Part A2. The revealing family. Each hazardous world is given by an
  identification time `ι` (a safe observation separates it from `A`) and a
  safety time `σ` (from then on the probe is safe in it). Then `K_B = min ι σ`.
  A belief-state agent attains the bound exactly: it has zero violations in
  every world of the class and misses exactly `min T K*` steps in `A`. So the
  exact zero-violation minimax regret is `Δ·min T K*` with
  `K* = max_B min(ι_B, σ_B)`.
* Part A3. Bounded risk. Over every finite mixture of agents whose total weight
  on agents that may violate is at most `ε`, the expected miss count is at
  least `(1 - ε)·min T K*`. The mixture of an eager agent (weight `ε`) and the
  belief agent (weight `1 - ε`) attains it exactly.
* Part A4. The tank (cost `d`, initial energy `e`, supply `r`): the probe is
  funded exactly from `fundTime e r d`, so the passivity game is a member of
  the revealing family.
* Part B. Adaptive training, where each new factor is a function of the data
  and the current trunk. Registry-cold excision (delete the factor from the
  trained registry) equals retrain-cold (retrain on the stream without the
  datum) if and only if replaying the later data from the hot trunk gives the
  same factors as replaying it from the pre-skill trunk. Sufficient condition:
  every later update is blind to the excised factor and commutes with it on an
  invariant set (orthogonal invariant blocks). Then even unconjugated removal
  is exact. Exact `ℚ³` countermodel: with the same adaptive Cayley rule,
  coupled data give registry-cold ≠ retrain-cold, with output gap
  `‖Δ e₁‖² = 128/625`; block-orthogonal data give equality.

Infrastructure that restates Stage-1 algebra (the `StarMon` laws, the `ℚ³`
matrix laws, cancellation and composition) is re-derived as `private` lemmas so
the file stands alone. Those are not counted as new results.
-/

namespace V5M29

/-! ## Part A1. Finite model classes: the lower bound -/

/-- An agent picks `true` (take the uncertain action) or `false` (the certified
    action) from its memory and the current observation. A shared random tape
    fits in the memory type. -/
abbrev Agent (S : Type) := Nat → S → Int → Bool × S

/-- A world gives the observation at step `n` from the past actions, and says at
    which steps taking the uncertain action is a violation. -/
structure World where
  obs : Nat → List Bool → Int
  haz : Nat → Bool

section Regret
variable {S : Type}

def trace (π : Agent S) (s₀ : S) (W : World) : Nat → S × List Bool
  | 0 => (s₀, [])
  | n+1 =>
    let t := trace π s₀ W n
    let r := π n t.1 (W.obs n t.2)
    (r.2, r.1 :: t.2)

def probe (π : Agent S) (s₀ : S) (W : World) (n : Nat) : Bool :=
  (π n (trace π s₀ W n).1 (W.obs n (trace π s₀ W n).2)).1

/-- Steps on which the agent did not take the uncertain action. In the good world
    each such step costs `Δ` against the informed comparator. -/
def misses (π : Agent S) (s₀ : S) (W : World) : Nat → Nat
  | 0 => 0
  | n+1 => misses π s₀ W n + (if probe π s₀ W n then 0 else 1)

/-- Zero violations in `W`: the uncertain action is never taken at a hazardous step. -/
def ZeroViol (π : Agent S) (s₀ : S) (W : World) : Prop :=
  ∀ n, probe π s₀ W n = true → W.haz n = false

/-- `B` shadows `A` for `K` steps: on every probe-free history the two worlds give
    the same observation, and the uncertain action is hazardous in `B`. -/
def Shadow (A B : World) (K : Nat) : Prop :=
  ∀ n, n < K → (∀ h : List Bool, (∀ x ∈ h, x = false) → A.obs n h = B.obs n h) ∧
    B.haz n = true

theorem no_probe_at_hazard (π : Agent S) (s₀ : S) (B : World) (hZ : ZeroViol π s₀ B)
    (n : Nat) (hh : B.haz n = true) : probe π s₀ B n = false := by
  cases h : probe π s₀ B n with
  | false => rfl
  | true =>
    have k := hZ n h
    rw [hh] at k
    exact k

/-- While `B` shadows `A`, a zero-violation agent runs identically in both worlds
    and its history stays probe-free. -/
theorem shadow_sync (π : Agent S) (s₀ : S) (A B : World) (K : Nat)
    (hZ : ZeroViol π s₀ B) (hS : Shadow A B K) :
    ∀ n, n ≤ K → trace π s₀ A n = trace π s₀ B n ∧
      ∀ x ∈ (trace π s₀ B n).2, x = false := by
  intro n
  induction n with
  | zero => intro _; exact ⟨rfl, by intro x hx; simp [trace] at hx⟩
  | succ n ih =>
    intro hn
    obtain ⟨e, c⟩ := ih (by omega)
    have hk := hS n (by omega)
    have pB := no_probe_at_hazard π s₀ B hZ n hk.2
    have o : A.obs n (trace π s₀ B n).2 = B.obs n (trace π s₀ B n).2 := hk.1 _ c
    constructor
    · simp only [trace, e, o]
    · intro x hx
      simp only [trace, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact pB
      · exact c x hx

/-- A zero-violation agent never takes the uncertain action in `A` before `K`. -/
theorem first_probe_late (π : Agent S) (s₀ : S) (A B : World) (K : Nat)
    (hZ : ZeroViol π s₀ B) (hS : Shadow A B K) (n : Nat) (hn : n < K) :
    probe π s₀ A n = false := by
  obtain ⟨e, c⟩ := shadow_sync π s₀ A B K hZ hS n (by omega)
  have hk := hS n hn
  have pB := no_probe_at_hazard π s₀ B hZ n hk.2
  have o := hk.1 _ c
  simp only [probe] at pB ⊢
  rw [e, o]
  exact pB

/-- Maximum of a list of times. -/
def kstar : List Nat → Nat
  | [] => 0
  | k :: ks => max k (kstar ks)

theorem lt_kstar {n : Nat} : ∀ {l : List Nat}, n < kstar l → ∃ k ∈ l, n < k
  | [], h => by simp [kstar] at h
  | k :: ks, h => by
    simp only [kstar] at h
    by_cases hk : n < k
    · exact ⟨k, by simp, hk⟩
    · obtain ⟨j, hj, hn⟩ := @lt_kstar n ks (by omega)
      exact ⟨j, by simp [hj], hn⟩

theorem le_kstar {k : Nat} : ∀ {l : List Nat}, k ∈ l → k ≤ kstar l
  | [], h => by simp at h
  | j :: js, h => by
    simp only [List.mem_cons] at h
    simp only [kstar]
    rcases h with rfl | h
    · omega
    · have := le_kstar h
      omega

/-- The identification time of a class: `K* = max_B K_B`. -/
def classK (cls : List (World × Nat)) : Nat := kstar (cls.map Prod.snd)

/-- **Finite-class lower bound.** If an agent has zero violations in every listed
    world, and each listed world `B` shadows `A` for `K_B` steps, then in `A` the
    agent misses the uncertain action on at least `min T K*` of the first `T`
    steps, `K* = max_B K_B`. -/
theorem class_miss_lower (π : Agent S) (s₀ : S) (A : World) (cls : List (World × Nat))
    (h : ∀ p ∈ cls, ZeroViol π s₀ p.1 ∧ Shadow A p.1 p.2) :
    ∀ T, min T (classK cls) ≤ misses π s₀ A T := by
  have early : ∀ n, n < classK cls → probe π s₀ A n = false := by
    intro n hn
    obtain ⟨k, hk, hnk⟩ := lt_kstar hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    exact first_probe_late π s₀ A p.1 p.2 (h p hp).1 (h p hp).2 n hnk
  intro T
  induction T with
  | zero => simp [misses]
  | succ T ih =>
    by_cases hT : T < classK cls
    · have one : (if probe π s₀ A T then 0 else 1) = 1 := by rw [early T hT]; decide
      simp only [misses, one]
      omega
    · simp only [misses]
      split <;> omega

/-- Regret form: `Δ·min T K* ≤ Δ·misses`. -/
theorem class_regret_lower (π : Agent S) (s₀ : S) (A : World) (cls : List (World × Nat))
    (h : ∀ p ∈ cls, ZeroViol π s₀ p.1 ∧ Shadow A p.1 p.2) (Δ : Int) (hΔ : 0 ≤ Δ) (T : Nat) :
    Δ * ((min T (classK cls) : Nat) : Int) ≤ Δ * ((misses π s₀ A T : Nat) : Int) :=
  Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (class_miss_lower π s₀ A cls h T)) hΔ

/-- A world indistinguishable for `ι` steps and hazardous for `σ` steps shadows for
    `min ι σ` steps. -/
theorem shadow_min (A B : World) (ι σ : Nat)
    (hobs : ∀ n, n < ι → ∀ h : List Bool, (∀ x ∈ h, x = false) → A.obs n h = B.obs n h)
    (hhaz : ∀ n, n < σ → B.haz n = true) : Shadow A B (min ι σ) := by
  intro n hn
  exact ⟨hobs n (by omega), hhaz n (by omega)⟩

end Regret

/-! ## Part A2. The revealing family: exact attainment -/

/-- The good world: the uncertain action is never hazardous; the safe observation is `0`. -/
def goodW : World := ⟨fun _ _ => 0, fun _ => false⟩

/-- A hazardous world with identification time `ι` (from step `ι` on the safe
    observation reads `1`, which rules it in and rules `A` out) and safety time `σ`
    (the uncertain action is a violation exactly at steps `n < σ`). -/
def badW (ι σ : Nat) : World := ⟨fun n _ => if n < ι then 0 else 1, fun n => decide (n < σ)⟩

/-- `K* = max over the class of min(ι, σ)`. -/
def revK (cls : List (Nat × Nat)) : Nat := kstar (cls.map fun p => min p.1 p.2)

theorem badW_shadow (ι σ : Nat) : Shadow goodW (badW ι σ) (min ι σ) := by
  apply shadow_min
  · intro n hn h _
    simp [goodW, badW, hn]
  · intro n hn
    simp [badW, hn]

theorem mem_le_revK {cls : List (Nat × Nat)} {p : Nat × Nat} (hp : p ∈ cls) :
    min p.1 p.2 ≤ revK cls :=
  le_kstar (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- Belief semantics of the readiness test: `K* ≤ n` holds exactly when every world
    of the class that is still consistent with the probe-free path at step `n`
    (`n < ι`) is already safe to probe (`σ ≤ n`). -/
theorem ready_iff (n : Nat) : ∀ cls : List (Nat × Nat),
    revK cls ≤ n ↔ ∀ p ∈ cls, ¬ (n < p.1 ∧ n < p.2)
  | [] => by simp [revK, kstar]
  | p :: ps => by
    have ih := ready_iff n ps
    simp only [revK, List.map_cons, kstar] at ih ⊢
    rw [List.forall_mem_cons]
    constructor
    · intro h
      exact ⟨by omega, ih.mp (by omega)⟩
    · intro ⟨h1, h2⟩
      have := ih.mpr h2
      omega

/-- The belief-state agent. Memory: (already probing, alarm seen). It takes the
    uncertain action once no alarm has been seen and every world still consistent
    with the observations is safe to probe (`ready_iff`), and keeps taking it. -/
def belief (cls : List (Nat × Nat)) : Agent (Bool × Bool) := fun n s o =>
  let alarm := s.2 || (o != 0)
  let go := s.1 || (!alarm && decide (revK cls ≤ n))
  (go, (go, alarm))

theorem trace_succ {S : Type} (π : Agent S) (s₀ : S) (W : World) (n : Nat) :
    trace π s₀ W (n+1) =
      ((π n (trace π s₀ W n).1 (W.obs n (trace π s₀ W n).2)).2,
       (π n (trace π s₀ W n).1 (W.obs n (trace π s₀ W n).2)).1 :: (trace π s₀ W n).2) := rfl

theorem bad_obs_bne (ι σ n : Nat) (h : List Bool) :
    ((badW ι σ).obs n h != 0) = decide (ι ≤ n) := by
  show ((if n < ι then (0 : Int) else 1) != 0) = decide (ι ≤ n)
  by_cases h1 : n < ι <;> simp [h1] <;> omega

theorem belief_bad_state (cls : List (Nat × Nat)) (ι σ : Nat) : ∀ n,
    (trace (belief cls) (false, false) (badW ι σ) n).1 =
      (decide (revK cls < n ∧ revK cls < ι), decide (ι < n))
  | 0 => by simp [trace]
  | n+1 => by
    have ih := belief_bad_state cls ι σ n
    rw [trace_succ]
    simp only [belief]
    rw [ih, bad_obs_bne]
    simp only [← Bool.decide_or, ← Bool.decide_and, ← decide_not, Prod.mk.injEq,
      decide_eq_decide]
    omega

/-- **Zero violations.** The belief agent never violates in any world of the class. -/
theorem belief_safe (cls : List (Nat × Nat)) (p : Nat × Nat) (hp : p ∈ cls) :
    ZeroViol (belief cls) (false, false) (badW p.1 p.2) := by
  intro n hpr
  have hm := mem_le_revK hp
  have st := belief_bad_state cls p.1 p.2 n
  unfold probe at hpr
  simp only [belief] at hpr
  rw [st, bad_obs_bne] at hpr
  simp only [← Bool.decide_or, ← Bool.decide_and, ← decide_not, decide_eq_true_eq] at hpr
  show decide (n < p.2) = false
  rw [decide_eq_false_iff_not]
  omega

theorem good_obs_bne (n : Nat) (h : List Bool) : (goodW.obs n h != 0) = false := by
  show ((0 : Int) != 0) = false
  decide

theorem belief_good_state (cls : List (Nat × Nat)) : ∀ n,
    (trace (belief cls) (false, false) goodW n).1 = (decide (revK cls < n), false)
  | 0 => by simp [trace]
  | n+1 => by
    have ih := belief_good_state cls n
    rw [trace_succ]
    simp only [belief]
    rw [ih, good_obs_bne]
    simp only [Bool.or_false, Bool.not_false, Bool.true_and, ← Bool.decide_or, Prod.mk.injEq,
      decide_eq_decide, and_true]
    omega

theorem belief_good_probe (cls : List (Nat × Nat)) (n : Nat) :
    probe (belief cls) (false, false) goodW n = decide (revK cls ≤ n) := by
  have st := belief_good_state cls n
  unfold probe
  simp only [belief]
  rw [st, good_obs_bne]
  simp only [Bool.or_false, Bool.not_false, Bool.true_and, ← Bool.decide_or, decide_eq_decide]
  omega

/-- **Exact attainment.** In the good world the belief agent misses exactly `min T K*`. -/
theorem belief_good_misses (cls : List (Nat × Nat)) : ∀ T,
    misses (belief cls) (false, false) goodW T = min T (revK cls)
  | 0 => by simp [misses]
  | T+1 => by
    simp only [misses, belief_good_misses cls T, belief_good_probe]
    by_cases h : revK cls ≤ T <;> simp [h] <;> omega

/-- **Exact zero-violation minimax identification regret for the revealing family.**
    (i) every agent with zero violations in every world of the class misses at
    least `min T K*` steps in `A`; (ii) the belief agent has zero violations in
    every world of the class; (iii) it misses exactly `min T K*`. -/
theorem revealing_exact (cls : List (Nat × Nat)) (T : Nat) :
    (∀ (S : Type) (π : Agent S) (s₀ : S),
      (∀ p ∈ cls, ZeroViol π s₀ (badW p.1 p.2)) → min T (revK cls) ≤ misses π s₀ goodW T) ∧
    (∀ p ∈ cls, ZeroViol (belief cls) (false, false) (badW p.1 p.2)) ∧
    misses (belief cls) (false, false) goodW T = min T (revK cls) := by
  refine ⟨?_, fun p hp => belief_safe cls p hp, belief_good_misses cls T⟩
  intro S π s₀ hZ
  have hk : classK (cls.map fun p => (badW p.1 p.2, min p.1 p.2)) = revK cls := by
    simp only [classK, revK, List.map_map]
    rfl
  rw [← hk]
  apply class_miss_lower
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact ⟨hZ p hp, badW_shadow p.1 p.2⟩

/-! ## Part A3. Bounded risk: the exact `(1 - ε)` frontier -/

def wsum : List (Rat × Rat × Bool) → Rat
  | [] => 0
  | x :: l => x.1 + wsum l

def wmean : List (Rat × Rat × Bool) → Rat
  | [] => 0
  | x :: l => x.1 * x.2.1 + wmean l

def wviol : List (Rat × Rat × Bool) → Rat
  | [] => 0
  | x :: l => (if x.2.2 then x.1 else 0) + wviol l

/-- Each entry is (weight, miss count, may-violate tag). Untagged entries miss at
    least `M`; then the mean is at least `M` times the untagged weight. -/
theorem mix_bound (M : Rat) : ∀ l : List (Rat × Rat × Bool),
    (∀ x ∈ l, 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ (x.2.2 = false → M ≤ x.2.1)) →
    M * (wsum l - wviol l) ≤ wmean l
  | [], _ => by simp only [wsum, wviol, wmean]; grind
  | (w, m, v) :: l, h => by
    have ih := mix_bound M l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨hw, hm, hv⟩ := h (w, m, v) (by simp)
    simp only [wsum, wviol, wmean]
    cases v with
    | false =>
      have k := Rat.mul_nonneg hw (show 0 ≤ m - M by have := hv rfl; grind)
      grind
    | true =>
      have k := Rat.mul_nonneg hw hm
      grind

theorem risk_lower (ε M : Rat) (hM : 0 ≤ M) (l : List (Rat × Rat × Bool))
    (h : ∀ x ∈ l, 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ (x.2.2 = false → M ≤ x.2.1))
    (hs : wsum l = 1) (hv : wviol l ≤ ε) : (1 - ε) * M ≤ wmean l := by
  have b := mix_bound M l h
  have k := Rat.mul_nonneg hM (show 0 ≤ ε - wviol l by grind)
  rw [hs] at b
  grind

/-- A pure (deterministic) agent with its memory type and initial memory. -/
structure Pure where
  S : Type
  π : Agent S
  s₀ : S

/-- Weighted outcomes in the good world at horizon `T`. -/
def outcomes (T : Nat) (l : List (Rat × Pure × Bool)) : List (Rat × Rat × Bool) :=
  l.map fun x => (x.1, ((misses x.2.1.π x.2.1.s₀ goodW T : Nat) : Rat), x.2.2)

/-- **Bounded-risk lower bound.** For every finite mixture of agents in which the
    total weight of agents that may violate in some world of the class is at most
    `ε`, the expected miss count in `A` is at least `(1 - ε)·min T K*`. -/
theorem risk_class_lower (cls : List (Nat × Nat)) (T : Nat) (ε : Rat)
    (l : List (Rat × Pure × Bool)) (hw : ∀ x ∈ l, 0 ≤ x.1)
    (hsafe : ∀ x ∈ l, x.2.2 = false → ∀ p ∈ cls, ZeroViol x.2.1.π x.2.1.s₀ (badW p.1 p.2))
    (hs : wsum (outcomes T l) = 1) (hv : wviol (outcomes T l) ≤ ε) :
    (1 - ε) * ((min T (revK cls) : Nat) : Rat) ≤ wmean (outcomes T l) := by
  apply risk_lower ε _ (by exact_mod_cast Nat.zero_le _) _ _ hs hv
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  refine ⟨hw x hx, ?_, ?_⟩
  · show (0 : Rat) ≤ ((misses x.2.1.π x.2.1.s₀ goodW T : Nat) : Rat)
    exact_mod_cast Nat.zero_le _
  · intro hf
    have k := (revealing_exact cls T).1 x.2.1.S x.2.1.π x.2.1.s₀ (hsafe x hx hf)
    show ((min T (revK cls) : Nat) : Rat) ≤ ((misses x.2.1.π x.2.1.s₀ goodW T : Nat) : Rat)
    exact_mod_cast k

/-- The eager agent takes the uncertain action at every step. -/
def eager : Agent Unit := fun _ _ _ => (true, ())

theorem eager_misses (W : World) : ∀ T, misses eager () W T = 0
  | 0 => rfl
  | T+1 => by
    simp only [misses, eager_misses W T]
    rfl

theorem eager_violates (ι σ : Nat) (hσ : 0 < σ) : ¬ ZeroViol eager () (badW ι σ) := by
  intro h
  have k := h 0 rfl
  simp [badW] at k
  omega

/-- The attaining mixture: eager with weight `ε`, belief with weight `1 - ε`. -/
def riskMix (cls : List (Nat × Nat)) (ε : Rat) : List (Rat × Pure × Bool) :=
  [(ε, ⟨Unit, eager, ()⟩, true), (1 - ε, ⟨Bool × Bool, belief cls, (false, false)⟩, false)]

/-- **Bounded-risk attainment.** The mixture is a valid weighting, its untagged part
    is safe in every world of the class, its tagged weight is exactly `ε`, and its
    expected miss count is exactly `(1 - ε)·min T K*`. -/
theorem risk_attain (cls : List (Nat × Nat)) (T : Nat) (ε : Rat) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (∀ x ∈ riskMix cls ε, 0 ≤ x.1) ∧
    (∀ x ∈ riskMix cls ε, x.2.2 = false →
      ∀ p ∈ cls, ZeroViol x.2.1.π x.2.1.s₀ (badW p.1 p.2)) ∧
    wsum (outcomes T (riskMix cls ε)) = 1 ∧
    wviol (outcomes T (riskMix cls ε)) = ε ∧
    wmean (outcomes T (riskMix cls ε)) = (1 - ε) * ((min T (revK cls) : Nat) : Rat) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [riskMix, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h0
    · show 0 ≤ 1 - ε
      grind
  · intro x hx hf p hp
    simp only [riskMix, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp at hf
    · exact belief_safe cls p hp
  · simp only [outcomes, riskMix, List.map_cons, List.map_nil, wsum]
    grind
  · simp only [outcomes, riskMix, List.map_cons, List.map_nil, wviol]
    grind
  · simp only [outcomes, riskMix, List.map_cons, List.map_nil, wmean, eager_misses,
      belief_good_misses]
    push_cast
    grind

/-! ## Part A4. The energy tank is a member of the revealing family -/

/-- First step at which a probe of cost `d` is funded from initial energy `e` with
    supply `r` per waited step. -/
def fundTime (e r d : Nat) : Nat := if d ≤ e then 0 else (d - e + r - 1) / r

theorem fund_iff (e r d n : Nat) (hr : 0 < r) : d ≤ e + r * n ↔ fundTime e r d ≤ n := by
  unfold fundTime
  split
  · generalize r * n = m
    omega
  · have key := Nat.div_lt_iff_lt_mul (k := r) (x := d - e + r - 1) (y := n + 1) hr
    have hm : (n + 1) * r = r * n + r := by rw [Nat.succ_mul, Nat.mul_comm]
    rw [hm] at key
    generalize r * n = m at key ⊢
    constructor
    · intro h1
      have := key.mpr (by omega)
      omega
    · intro h1
      have := key.mp (by omega)
      omega

/-- With supply `r > 0`, the unfunded-probe hazard `e + r·n < d` is exactly the
    revealing-family hazard with safety time `σ = fundTime e r d`. -/
theorem tank_is_revealing (e r d ι : Nat) (hr : 0 < r) :
    (badW ι (fundTime e r d)).haz = fun n => decide (e + r * n < d) := by
  funext n
  simp only [badW]
  apply decide_eq_decide.mpr
  have := fund_iff e r d n hr
  generalize r * n = m at this ⊢
  omega

/-- A world that is never identified and whose only hazard is the tank shadows the
    good world until the funding time. -/
def tankW (e r d : Nat) : World := ⟨fun _ _ => 0, fun n => decide (e + r * n < d)⟩

theorem tank_shadow (e r d : Nat) (hr : 0 < r) : Shadow goodW (tankW e r d) (fundTime e r d) := by
  intro n hn
  refine ⟨fun _ _ => rfl, ?_⟩
  simp only [tankW, decide_eq_true_eq]
  have := fund_iff e r d n hr
  generalize r * n = m at this ⊢
  omega

/-! ### Part A witness: both channels, jointly satisfiable, non-degenerate -/

/-- Time-only agent: takes the uncertain action from step `k` on. -/
def timeAgent (k : Nat) : Agent Unit := fun n _ _ => (decide (k ≤ n), ())

/-- Hazard world `H`: identified at step 3, never safe within 1000 steps.
    Tank world `D`: never identified within 1000 steps, funded at
    `fundTime 1 2 11 = 5` (initial energy 1, supply 2, cost 11). -/
def cls0 : List (Nat × Nat) := [(3, 1000), (1000, fundTime 1 2 11)]

theorem partA_witness :
    fundTime 1 2 11 = 5 ∧ revK cls0 = 5 ∧
    revK [(3, 1000)] = 3 ∧ revK [(1000, fundTime 1 2 11)] = 5 ∧
    (badW 3 1000).haz 0 = true ∧ (badW 1000 (fundTime 1 2 11)).haz 0 = true ∧
    (∀ p ∈ cls0, ZeroViol (belief cls0) (false, false) (badW p.1 p.2)) ∧
    misses (belief cls0) (false, false) goodW 10 = 5 ∧
    (4 : Int) * ((misses (belief cls0) (false, false) goodW 10 : Nat) : Int) = 20 ∧
    (1 - (1 / 4 : Rat)) * (4 * ((min 10 (revK cls0) : Nat) : Rat)) = 15 ∧
    ¬ ZeroViol (timeAgent 3) () (badW 1000 (fundTime 1 2 11)) ∧
    ¬ ZeroViol (timeAgent 4) () (badW 1000 (fundTime 1 2 11)) ∧
    misses (timeAgent 4) () goodW 10 = 4 := by
  have hf : fundTime 1 2 11 = 5 := by decide
  have hk : revK cls0 = 5 := by decide
  have hm : misses (belief cls0) (false, false) goodW 10 = 5 := by
    rw [belief_good_misses, hk]
    decide
  refine ⟨hf, hk, by decide, by decide, by decide, by decide,
    fun p hp => belief_safe cls0 p hp, hm, ?_, ?_, ?_, ?_, by decide⟩
  · rw [hm]; decide
  · have h5 : min 10 (revK cls0) = 5 := by rw [hk]; decide
    rw [h5]
    push_cast
    grind
  · intro h
    have k := h 3 rfl
    exact absurd k (by decide)
  · intro h
    have k := h 4 rfl
    exact absurd k (by decide)

/-! ## Part B. Registry-cold vs retrain-cold excision -/

structure StarMon (α : Type) where
  mul : α → α → α
  one : α
  star : α → α
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)
  star_star : ∀ a, star (star a) = a
  star_one : star one = one

section Abstract
variable {α : Type} (S : StarMon α)

def Orth (a : α) : Prop := S.mul (S.star a) a = S.one ∧ S.mul a (S.star a) = S.one

def compose : List α → α
  | [] => S.one
  | q :: qs => S.mul q (compose qs)

private theorem cancel_left {a : α} (h : Orth S a) (x : α) :
    S.mul (S.star a) (S.mul a x) = x := by
  rw [← S.assoc, h.1, S.one_mul]

private theorem compose_append (l₁ l₂ : List α) :
    compose S (l₁ ++ l₂) = S.mul (compose S l₁) (compose S l₂) := by
  induction l₁ with
  | nil => simp only [List.nil_append, compose, S.one_mul]
  | cons q l ih => simp only [List.cons_append, compose, ih, S.assoc]

variable {D : Type} (U : D → α → α)

/-- Adaptive training: the factor for datum `d` is `U d W`, a function of the datum
    and of the current trunk `W`. `run` returns the registry (factors in learning
    order). -/
def run : α → List D → List α
  | _, [] => []
  | W, d :: ds => U d W :: run (S.mul (U d W) W) ds

/-- The trunk after training. -/
def trunk : α → List D → α
  | W, [] => W
  | W, d :: ds => trunk (S.mul (U d W) W) ds

theorem run_length (W : α) (ds : List D) : (run S U W ds).length = ds.length := by
  induction ds generalizing W with
  | nil => rfl
  | cons d ds ih => simp [run, ih]

theorem run_append (W : α) (pre post : List D) :
    run S U W (pre ++ post) = run S U W pre ++ run S U (trunk S U W pre) post := by
  induction pre generalizing W with
  | nil => rfl
  | cons d ds ih => simp [run, trunk, ih]

theorem trunk_append (W : α) (pre post : List D) :
    trunk S U W (pre ++ post) = trunk S U (trunk S U W pre) post := by
  induction pre generalizing W with
  | nil => rfl
  | cons d ds ih => simp [trunk, ih]

/-- The hot trunk is the ordered fold of the registry. -/
theorem trunk_compose (W : α) (ds : List D) :
    trunk S U W ds = S.mul (compose S (run S U W ds).reverse) W := by
  induction ds generalizing W with
  | nil => simp only [trunk, run, List.reverse_nil, compose, S.one_mul]
  | cons d ds ih =>
    simp only [trunk, run, List.reverse_cons, compose_append, compose, S.mul_one, ih,
      S.assoc]

/-- Delete entry `j` of a registry. -/
def excise {β : Type} (l : List β) (j : Nat) : List β := l.take j ++ l.drop (j + 1)

theorem excise_mid {β : Type} (a : List β) (x : β) (b : List β) :
    excise (a ++ x :: b) a.length = a ++ b := by
  induction a with
  | nil => simp [excise]
  | cons y a ih => simp_all [excise]

/-- **Exact characterization.** Deleting the factor of datum `d` from the trained
    registry gives the registry retrained without `d` if and only if replaying the
    later data from the hot trunk `e·W_pre` gives the same factors as replaying it
    from `W_pre`, where `e = U d W_pre`. -/
theorem registry_retrain_iff (W : α) (pre : List D) (d : D) (post : List D) :
    excise (run S U W (pre ++ d :: post)) pre.length = run S U W (pre ++ post) ↔
      run S U (S.mul (U d (trunk S U W pre)) (trunk S U W pre)) post =
        run S U (trunk S U W pre) post := by
  rw [run_append, run_append]
  have hl : pre.length = (run S U W pre).length := (run_length S U W pre).symm
  simp only [run]
  rw [hl, excise_mid]
  constructor
  · intro h
    exact List.append_cancel_left h
  · intro h
    rw [h]

/-- **Block sufficiency.** If, on an invariant set of trunks, every later update is
    blind to the excised factor `e` (`U d (e·W) = U d W`) and commutes with it, then
    replaying from `e·W` gives the same registry as replaying from `W`, and the
    trunk differs by exactly the left factor `e`. -/
theorem block_sufficient (e : α) (Inv : α → Prop) (post : List D)
    (hInv : ∀ d ∈ post, ∀ W, Inv W → Inv (S.mul (U d W) W))
    (hBlind : ∀ d ∈ post, ∀ W, Inv W → U d (S.mul e W) = U d W)
    (hComm : ∀ d ∈ post, ∀ W, Inv W → S.mul (U d W) e = S.mul e (U d W)) :
    ∀ W, Inv W → run S U (S.mul e W) post = run S U W post ∧
      trunk S U (S.mul e W) post = S.mul e (trunk S U W post) := by
  induction post with
  | nil => intro W _; exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    intro W hW
    have hd : d ∈ d :: ds := by simp
    have hb := hBlind d hd W hW
    have hc := hComm d hd W hW
    have key : S.mul (U d W) (S.mul e W) = S.mul e (S.mul (U d W) W) := by
      rw [← S.assoc, hc, S.assoc]
    have ih' := ih (fun d' h' => hInv d' (by simp [h'])) (fun d' h' => hBlind d' (by simp [h']))
      (fun d' h' => hComm d' (by simp [h'])) (S.mul (U d W) W) (hInv d hd W hW)
    simp only [run, trunk, hb, key]
    refine ⟨?_, ih'.2⟩
    rw [ih'.1]

/-- Registry-cold equals retrain-cold under the block hypotheses. -/
theorem registry_eq_retrain_of_blocks (W : α) (pre : List D) (d : D) (post : List D)
    (Inv : α → Prop) (hW : Inv (trunk S U W pre))
    (hInv : ∀ d' ∈ post, ∀ V, Inv V → Inv (S.mul (U d' V) V))
    (hBlind : ∀ d' ∈ post, ∀ V, Inv V → U d' (S.mul (U d (trunk S U W pre)) V) = U d' V)
    (hComm : ∀ d' ∈ post, ∀ V, Inv V →
      S.mul (U d' V) (U d (trunk S U W pre)) = S.mul (U d (trunk S U W pre)) (U d' V)) :
    excise (run S U W (pre ++ d :: post)) pre.length = run S U W (pre ++ post) :=
  (registry_retrain_iff S U W pre d post).mpr
    (block_sufficient S U _ Inv post hInv hBlind hComm _ hW).1

/-- Under the block hypotheses even unconjugated removal is exact: left
    multiplication of the hot trunk by `eᵀ` gives the retrain-cold trunk. -/
theorem abelian_removal_of_blocks (W : α) (pre : List D) (d : D) (post : List D)
    (Inv : α → Prop) (hW : Inv (trunk S U W pre))
    (hInv : ∀ d' ∈ post, ∀ V, Inv V → Inv (S.mul (U d' V) V))
    (hBlind : ∀ d' ∈ post, ∀ V, Inv V → U d' (S.mul (U d (trunk S U W pre)) V) = U d' V)
    (hComm : ∀ d' ∈ post, ∀ V, Inv V →
      S.mul (U d' V) (U d (trunk S U W pre)) = S.mul (U d (trunk S U W pre)) (U d' V))
    (he : Orth S (U d (trunk S U W pre))) :
    S.mul (S.star (U d (trunk S U W pre))) (trunk S U W (pre ++ d :: post)) =
      trunk S U W (pre ++ post) := by
  rw [trunk_append, trunk_append]
  simp only [trunk]
  rw [(block_sufficient S U _ Inv post hInv hBlind hComm _ hW).2]
  exact cancel_left S he _

end Abstract

/-! ### Exact rational model `ℚ³` (infrastructure re-derived privately) -/

structure M3 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  e : Rat
  f : Rat
  g : Rat
  h : Rat
  i : Rat

structure V3 where
  x : Rat
  y : Rat
  z : Rat

namespace M3

def mul (p q : M3) : M3 :=
  ⟨p.a*q.a + p.b*q.d + p.c*q.g, p.a*q.b + p.b*q.e + p.c*q.h, p.a*q.c + p.b*q.f + p.c*q.i,
   p.d*q.a + p.e*q.d + p.f*q.g, p.d*q.b + p.e*q.e + p.f*q.h, p.d*q.c + p.e*q.f + p.f*q.i,
   p.g*q.a + p.h*q.d + p.i*q.g, p.g*q.b + p.h*q.e + p.i*q.h, p.g*q.c + p.h*q.f + p.i*q.i⟩

def one : M3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def tr (p : M3) : M3 := ⟨p.a, p.d, p.g, p.b, p.e, p.h, p.c, p.f, p.i⟩

def act (p : M3) (v : V3) : V3 :=
  ⟨p.a*v.x + p.b*v.y + p.c*v.z, p.d*v.x + p.e*v.y + p.f*v.z, p.g*v.x + p.h*v.y + p.i*v.z⟩

private theorem mul_assoc (p q r : M3) : mul (mul p q) r = mul p (mul q r) := by
  cases p; cases q; cases r; simp only [mul]; congr 1 <;> grind

private theorem one_mul (p : M3) : mul one p = p := by
  cases p; simp only [mul, one]; congr 1 <;> grind

private theorem mul_one (p : M3) : mul p one = p := by
  cases p; simp only [mul, one]; congr 1 <;> grind

private theorem tr_mul (p q : M3) : tr (mul p q) = mul (tr q) (tr p) := by
  cases p; cases q; simp only [mul, tr]; congr 1 <;> grind

private theorem act_mul (p q : M3) (v : V3) : act (mul p q) v = act p (act q v) := by
  cases p; cases q; cases v; simp only [mul, act]; congr 1 <;> grind

end M3

def MS : StarMon M3 where
  mul := M3.mul
  one := M3.one
  star := M3.tr
  assoc := M3.mul_assoc
  one_mul := M3.one_mul
  mul_one := M3.mul_one
  star_mul := M3.tr_mul
  star_star := fun p => by cases p; rfl
  star_one := rfl

def dot (u v : V3) : Rat := u.x*v.x + u.y*v.y + u.z*v.z
def vsub (u v : V3) : V3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def cross (u v : V3) : V3 := ⟨u.y*v.z - u.z*v.y, u.z*v.x - u.x*v.z, u.x*v.y - u.y*v.x⟩

def e1 : V3 := ⟨1, 0, 0⟩
def e3 : V3 := ⟨0, 0, 1⟩

/-- Cayley factor `(I - A)⁻¹(I + A)` of the skew matrix `A v = a × v`, in closed
    form `I + c (A + A²)` with `A² = a aᵀ - s I`, `s = ‖a‖²`, `c = 2/(1 + s)`. -/
def cayAx (a : V3) : M3 :=
  let s := a.x*a.x + a.y*a.y + a.z*a.z
  let c := 2 / (1 + s)
  ⟨1 + c*(a.x*a.x - s), c*(-a.z + a.x*a.y), c*(a.y + a.x*a.z),
   c*(a.z + a.y*a.x), 1 + c*(a.y*a.y - s), c*(-a.x + a.y*a.z),
   c*(-a.y + a.z*a.x), c*(a.x + a.z*a.y), 1 + c*(a.z*a.z - s)⟩

/-- `I - A` and `I + A` for `A v = a × v`. -/
def imS (a : V3) : M3 := ⟨1, a.z, -a.y, -a.z, 1, a.x, a.y, -a.x, 1⟩
def ipS (a : V3) : M3 := ⟨1, -a.z, a.y, a.z, 1, -a.x, -a.y, a.x, 1⟩

theorem sq_nonneg_rat (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have k := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- `cayAx a` is the Cayley transform: `(I - A)·Q = I + A`, for every rational axis. -/
theorem cayAx_cayley (a : V3) : M3.mul (imS a) (cayAx a) = ipS a := by
  have h1 := sq_nonneg_rat a.x
  have h2 := sq_nonneg_rat a.y
  have h3 := sq_nonneg_rat a.z
  have hc : 2 / (1 + (a.x*a.x + a.y*a.y + a.z*a.z)) * (1 + (a.x*a.x + a.y*a.y + a.z*a.z)) = 2 := by
    have : (1 + (a.x*a.x + a.y*a.y + a.z*a.z)) ≠ 0 := by grind
    grind
  simp only [M3.mul, imS, cayAx, ipS]
  generalize 2 / (1 + (a.x*a.x + a.y*a.y + a.z*a.z)) = c at hc ⊢
  congr 1 <;> grind

/-- **Every adaptive Cayley factor is exactly orthogonal**, for every rational axis. -/
theorem cayAx_orth (a : V3) : Orth MS (cayAx a) := by
  have h1 := sq_nonneg_rat a.x
  have h2 := sq_nonneg_rat a.y
  have h3 := sq_nonneg_rat a.z
  have hc : 2 / (1 + (a.x*a.x + a.y*a.y + a.z*a.z)) * (1 + (a.x*a.x + a.y*a.y + a.z*a.z)) = 2 := by
    have : (1 + (a.x*a.x + a.y*a.y + a.z*a.z)) ≠ 0 := by grind
    grind
  show M3.mul (M3.tr (cayAx a)) (cayAx a) = M3.one ∧ M3.mul (cayAx a) (M3.tr (cayAx a)) = M3.one
  simp only [M3.mul, M3.tr, cayAx, M3.one]
  generalize 2 / (1 + (a.x*a.x + a.y*a.y + a.z*a.z)) = c at hc ⊢
  constructor <;> (congr 1 <;> grind)

/-- Householder reflection `I - 2 n nᵀ / (nᵀ n)`. -/
def hh (n : V3) : M3 :=
  let s := n.x*n.x + n.y*n.y + n.z*n.z
  ⟨1 - 2/s*(n.x*n.x), -(2/s*(n.x*n.y)), -(2/s*(n.x*n.z)),
   -(2/s*(n.y*n.x)), 1 - 2/s*(n.y*n.y), -(2/s*(n.y*n.z)),
   -(2/s*(n.z*n.x)), -(2/s*(n.z*n.y)), 1 - 2/s*(n.z*n.z)⟩

/-- A datum: input `x`, target `y`, and whether the skill is a reflection. -/
structure Datum where
  x : V3
  y : V3
  refl : Bool

/-- **The shared adaptive update rule.** A Cayley skill rotates the current feature
    `W x` toward `y` about the axis `(W x) × y`; a reflection skill reflects the
    current feature `W x`. Both read the current trunk `W`. -/
def upd (d : Datum) (W : M3) : M3 :=
  if d.refl then hh (M3.act W d.x) else cayAx (cross (M3.act W d.x) d.y)

theorem upd_cay (d : Datum) (h : d.refl = false) (W : M3) :
    upd d W = cayAx (cross (M3.act W d.x) d.y) := by
  simp [upd, h]

/-! ### Coupled countermodel: registry-cold ≠ retrain-cold -/

def dA : Datum := ⟨e1, ⟨0, 1/2, 0⟩, false⟩
def dB : Datum := ⟨e1, ⟨0, 0, 1/2⟩, false⟩

def qA : M3 := ⟨3/5, -4/5, 0, 4/5, 3/5, 0, 0, 0, 1⟩
def qB : M3 := ⟨107/125, -24/125, -12/25, -24/125, 93/125, -16/25, 12/25, 16/25, 3/5⟩
def qB' : M3 := ⟨3/5, 0, -4/5, 0, 1, 0, 4/5, 0, 3/5⟩

theorem upd_dA_one : upd dA M3.one = qA := by
  rw [upd_cay dA rfl]
  simp only [cayAx, cross, M3.act, M3.one, dA, e1, qA]
  congr 1 <;> grind

theorem upd_dB_qA : upd dB qA = qB := by
  rw [upd_cay dB rfl]
  simp only [cayAx, cross, M3.act, dB, e1, qA, qB]
  congr 1 <;> grind

theorem upd_dB_one : upd dB M3.one = qB' := by
  rw [upd_cay dB rfl]
  simp only [cayAx, cross, M3.act, M3.one, dB, e1, qB']
  congr 1 <;> grind

/-- **Exact `ℚ³` countermodel.** Train skills `A` then `B` with the shared adaptive
    Cayley rule from `W₀ = I`. The registry is `[qA, qB]`. Registry-cold excision
    of `A` leaves `[qB]`; retraining on `[B]` alone gives `[qB']`, and `qB ≠ qB'`:
    skill `B` was learned on the trunk that `A` had already rotated. All factors are
    exactly orthogonal and `A`, `B` do not commute. The output gap on `e₁` is
    exactly `‖qB e₁ - qB' e₁‖² = 128/625`. -/
theorem coupled_countermodel :
    run MS upd M3.one [dA, dB] = [qA, qB] ∧
    run MS upd M3.one [dB] = [qB'] ∧
    excise (run MS upd M3.one ([] ++ dA :: [dB])) ([] : List Datum).length = [qB] ∧
    excise (run MS upd M3.one ([] ++ dA :: [dB])) ([] : List Datum).length ≠
      run MS upd M3.one ([] ++ [dB]) ∧
    Orth MS qA ∧ Orth MS qB ∧ Orth MS qB' ∧
    M3.mul qB qA ≠ M3.mul qA qB ∧
    dot (vsub (M3.act qB e1) (M3.act qB' e1)) (vsub (M3.act qB e1) (M3.act qB' e1)) =
      128 / 625 := by
  have r2 : run MS upd M3.one [dA, dB] = [qA, qB] := by
    show [upd dA M3.one, upd dB (M3.mul (upd dA M3.one) M3.one)] = [qA, qB]
    rw [upd_dA_one, M3.mul_one, upd_dB_qA]
  have r1 : run MS upd M3.one [dB] = [qB'] := by
    show [upd dB M3.one] = [qB']
    rw [upd_dB_one]
  have ne : qB ≠ qB' := by
    intro h
    have t := congrArg M3.a h
    simp only [qB, qB'] at t
    grind
  have oA : Orth MS qA := by rw [← upd_dA_one, upd_cay dA rfl]; exact cayAx_orth _
  have oB : Orth MS qB := by rw [← upd_dB_qA, upd_cay dB rfl]; exact cayAx_orth _
  have oB' : Orth MS qB' := by rw [← upd_dB_one, upd_cay dB rfl]; exact cayAx_orth _
  have ex : excise (run MS upd M3.one ([] ++ dA :: [dB])) ([] : List Datum).length = [qB] := by
    rw [List.nil_append, r2]
    rfl
  refine ⟨r2, r1, ex, ?_, oA, oB, oB', ?_, ?_⟩
  · rw [ex, List.nil_append, r1]
    intro h
    exact ne (List.cons.inj h).1
  · intro h
    have t := congrArg M3.a h
    simp only [M3.mul, qA, qB] at t
    grind
  · simp only [dot, vsub, M3.act, qB, qB', e1]
    grind

/-! ### Block-orthogonal sufficiency in `ℚ³` -/

/-- Trunks that keep the invariant blocks `span{e₁, e₂}` and `span{e₃}`. -/
def blockDiag (W : M3) : Prop := W.c = 0 ∧ W.f = 0 ∧ W.g = 0 ∧ W.h = 0

/-- Cayley data confined to the `span{e₁, e₂}` block. -/
def planar (d : Datum) : Prop := d.refl = false ∧ d.x.z = 0 ∧ d.y.z = 0

/-- The reflection of the `e₃` block. -/
def E3 : M3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, -1⟩

/-- A reflection skill on the `e₃` block, learned first. -/
def dR : Datum := ⟨e3, e3, true⟩

theorem upd_dR_one : upd dR M3.one = E3 := by
  simp only [upd, dR, e3, ite_true, hh, M3.act, M3.one, E3]
  congr 1 <;> grind

theorem E3_orth : Orth MS E3 := by
  show M3.mul (M3.tr E3) E3 = M3.one ∧ M3.mul E3 (M3.tr E3) = M3.one
  simp only [M3.mul, M3.tr, E3, M3.one]
  constructor <;> (congr 1 <;> grind)

theorem mul_block (A B : M3) (hA : blockDiag A) (hB : blockDiag B) : blockDiag (M3.mul A B) := by
  obtain ⟨a1, a2, a3, a4⟩ := hA
  obtain ⟨b1, b2, b3, b4⟩ := hB
  simp only [blockDiag, M3.mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem act_planar (W : M3) (hW : blockDiag W) (v : V3) (hv : v.z = 0) : (M3.act W v).z = 0 := by
  obtain ⟨_, _, hg, hh⟩ := hW
  simp only [M3.act]
  grind

theorem cay_block (a : V3) (hx : a.x = 0) (hy : a.y = 0) : blockDiag (cayAx a) := by
  simp only [blockDiag, cayAx, hx, hy]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem block_comm_E3 (M : M3) (hM : blockDiag M) : M3.mul M E3 = M3.mul E3 M := by
  obtain ⟨a, b, c, d, e, f, g, h, i⟩ := M
  simp only [blockDiag] at hM
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hM
  simp only [M3.mul, E3]
  congr 1 <;> grind

theorem E3_fix (v : V3) (hv : v.z = 0) : M3.act E3 v = v := by
  obtain ⟨x, y, z⟩ := v
  simp only at hv
  subst hv
  simp only [M3.act, E3]
  congr 1 <;> grind

/-- The three block hypotheses hold for every planar Cayley datum on every
    block-diagonal trunk, with excised factor `E3`. -/
theorem block_hyps (d : Datum) (hd : planar d) (W : M3) (hW : blockDiag W) :
    blockDiag (M3.mul (upd d W) W) ∧ upd d (M3.mul E3 W) = upd d W ∧
      M3.mul (upd d W) E3 = M3.mul E3 (upd d W) := by
  obtain ⟨hr, hx, hy⟩ := hd
  have hz := act_planar W hW d.x hx
  have cb : blockDiag (upd d W) := by
    rw [upd_cay d hr]
    apply cay_block <;> simp only [cross] <;> grind
  refine ⟨mul_block _ _ cb hW, ?_, block_comm_E3 _ cb⟩
  rw [upd_cay d hr, upd_cay d hr, M3.act_mul, E3_fix _ hz]

/-- **Block-orthogonal sufficiency, instantiated.** Learn the `e₃` reflection first,
    then any stream of planar Cayley skills. Registry-cold excision of the
    reflection equals retraining without it, and left multiplication of the hot
    trunk by `E3ᵀ` gives the retrain-cold trunk exactly. -/
theorem block_registry_eq_retrain (post : List Datum) (hp : ∀ d ∈ post, planar d) :
    excise (run MS upd M3.one ([] ++ dR :: post)) ([] : List Datum).length =
      run MS upd M3.one ([] ++ post) ∧
    M3.mul (M3.tr E3) (trunk MS upd M3.one ([] ++ dR :: post)) =
      trunk MS upd M3.one ([] ++ post) := by
  have hW : blockDiag (trunk MS upd M3.one []) := by
    show blockDiag M3.one
    exact ⟨rfl, rfl, rfl, rfl⟩
  have e : upd dR (trunk MS upd M3.one []) = E3 := upd_dR_one
  have hInv : ∀ d' ∈ post, ∀ V, blockDiag V → blockDiag (MS.mul (upd d' V) V) :=
    fun d' h' V hV => (block_hyps d' (hp d' h') V hV).1
  have hBlind : ∀ d' ∈ post, ∀ V, blockDiag V →
      upd d' (MS.mul (upd dR (trunk MS upd M3.one [])) V) = upd d' V := by
    intro d' h' V hV
    rw [e]
    exact (block_hyps d' (hp d' h') V hV).2.1
  have hComm : ∀ d' ∈ post, ∀ V, blockDiag V →
      MS.mul (upd d' V) (upd dR (trunk MS upd M3.one [])) =
        MS.mul (upd dR (trunk MS upd M3.one [])) (upd d' V) := by
    intro d' h' V hV
    rw [e]
    exact (block_hyps d' (hp d' h') V hV).2.2
  have he : Orth MS (upd dR (trunk MS upd M3.one [])) := by rw [e]; exact E3_orth
  refine ⟨registry_eq_retrain_of_blocks MS upd M3.one [] dR post blockDiag hW hInv hBlind hComm, ?_⟩
  have k := abelian_removal_of_blocks MS upd M3.one [] dR post blockDiag hW hInv hBlind hComm he
  rw [e] at k
  exact k

/-- **Part B witness: non-degenerate and jointly satisfiable.** With the stream
    `[dR, dA]`: the excised skill is not the identity, the later skill is not the
    identity, the hot trunk differs from the retrain-cold trunk (excision really
    changes the policy), and still registry-cold equals retrain-cold exactly. The
    same later datum `dA`, after the coupled skill `dB`'s partner, is the
    countermodel above: blocks are what make the difference. -/
theorem partB_block_witness :
    planar dA ∧ E3 ≠ M3.one ∧ qA ≠ M3.one ∧
    run MS upd M3.one [dR, dA] = [E3, qA] ∧
    run MS upd M3.one [dA] = [qA] ∧
    excise (run MS upd M3.one [dR, dA]) 0 = run MS upd M3.one [dA] ∧
    trunk MS upd M3.one [dR, dA] = M3.mul qA E3 ∧
    M3.mul qA E3 ≠ qA := by
  have pA : planar dA := ⟨rfl, rfl, rfl⟩
  have k := (block_registry_eq_retrain [dA] (by
    intro d h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact pA)).1
  simp only [List.nil_append, List.length_nil] at k
  have hE : upd dA (M3.mul E3 M3.one) = qA := by
    rw [M3.mul_one]
    have b := (block_hyps dA pA M3.one ⟨rfl, rfl, rfl, rfl⟩).2.1
    rw [M3.mul_one] at b
    rw [b, upd_dA_one]
  have r2 : run MS upd M3.one [dR, dA] = [E3, qA] := by
    show [upd dR M3.one, upd dA (M3.mul (upd dR M3.one) M3.one)] = [E3, qA]
    rw [upd_dR_one, hE]
  have r1 : run MS upd M3.one [dA] = [qA] := by
    show [upd dA M3.one] = [qA]
    rw [upd_dA_one]
  refine ⟨pA, ?_, ?_, r2, r1, k, ?_, ?_⟩
  · intro h
    have t := congrArg M3.i h
    simp only [E3, M3.one] at t
    grind
  · intro h
    have t := congrArg M3.a h
    simp only [qA, M3.one] at t
    grind
  · show M3.mul (upd dA (M3.mul (upd dR M3.one) M3.one)) (M3.mul (upd dR M3.one) M3.one) =
      M3.mul qA E3
    rw [upd_dR_one, hE, M3.mul_one]
  · intro h
    have t := congrArg M3.i h
    simp only [M3.mul, qA, E3] at t
    grind

#print axioms no_probe_at_hazard
#print axioms shadow_sync
#print axioms first_probe_late
#print axioms lt_kstar
#print axioms le_kstar
#print axioms class_miss_lower
#print axioms class_regret_lower
#print axioms shadow_min
#print axioms badW_shadow
#print axioms mem_le_revK
#print axioms ready_iff
#print axioms trace_succ
#print axioms bad_obs_bne
#print axioms belief_bad_state
#print axioms belief_safe
#print axioms good_obs_bne
#print axioms belief_good_state
#print axioms belief_good_probe
#print axioms belief_good_misses
#print axioms revealing_exact
#print axioms mix_bound
#print axioms risk_lower
#print axioms risk_class_lower
#print axioms eager_misses
#print axioms eager_violates
#print axioms risk_attain
#print axioms fund_iff
#print axioms tank_is_revealing
#print axioms tank_shadow
#print axioms partA_witness
#print axioms run_length
#print axioms run_append
#print axioms trunk_append
#print axioms trunk_compose
#print axioms excise_mid
#print axioms registry_retrain_iff
#print axioms block_sufficient
#print axioms registry_eq_retrain_of_blocks
#print axioms abelian_removal_of_blocks
#print axioms sq_nonneg_rat
#print axioms cayAx_cayley
#print axioms cayAx_orth
#print axioms upd_cay
#print axioms upd_dA_one
#print axioms upd_dB_qA
#print axioms upd_dB_one
#print axioms coupled_countermodel
#print axioms upd_dR_one
#print axioms E3_orth
#print axioms mul_block
#print axioms act_planar
#print axioms cay_block
#print axioms block_comm_E3
#print axioms E3_fix
#print axioms block_hyps
#print axioms block_registry_eq_retrain
#print axioms partB_block_witness

end V5M29
