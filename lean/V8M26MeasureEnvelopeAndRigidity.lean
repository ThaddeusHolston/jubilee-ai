import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# O5 • Pricing an observable rejection event

Time is ℕ and the null is one finite measure. Capital means an integral,
even when the initial σ-field carries information. A stopping test uses
R t = {τ ≤ t}. Only observability of each R t is needed. All simultaneous
statements fix the competing rule before discarding a null set.

The pointwise maximum repairs versions on null histories. The lower bound
uses bounded stopping budgets, without imposing a terminal date.
-/

set_option autoImplicit false

noncomputable section
namespace JubileeV8.M26

open MeasureTheory Filter

section Pricing
variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Filtration ℕ m} {α : ℝ} {R : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
  {A B : Set Ω} {t : ℕ}

def Observable (F : Filtration ℕ m) (R : ℕ → Set Ω) : Prop :=
  ∀ i, MeasurableSet[F i] (R i)

def payoff (α : ℝ) (A : Set Ω) : Ω → ℝ := A.indicator fun _ => 1 / α

def universalEnvelope (μ : Measure Ω) (F : Filtration ℕ m) (α : ℝ)
    (R : ℕ → Set Ω) (i : ℕ) (x : Ω) : ℝ :=
  max (payoff α (R i) x) (μ[payoff α (⋃ j, R j) | F i] x)

def crosses (α : ℝ) (X : ℕ → Ω → ℝ) : Set Ω := {x | ∃ i, 1 / α ≤ X i x}

theorem Observable.event (hR : Observable F R) : MeasurableSet (⋃ i, R i) :=
  MeasurableSet.iUnion fun i => F.le i _ (hR i)

theorem payoff_integral (μ : Measure Ω) [IsFiniteMeasure μ] (α : ℝ)
    (hA : MeasurableSet A) : (∫ x, payoff α A x ∂μ) = μ.real A / α := by
  unfold payoff
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul]
  ring

/-- Inclusion up to null sets suffices even when the filtration is incomplete. -/
theorem coverAt (ha : 0 < α) (hA : MeasurableSet A) (hB : MeasurableSet[F t] B)
    (hsub : B ≤ᵐ[μ] A) : payoff α B ≤ᵐ[μ] μ[payoff α A | F t] := by
  have iB : Integrable (payoff α B) μ := (integrable_const _).indicator (F.le t _ hB)
  have iA : Integrable (payoff α A) μ := (integrable_const _).indicator hA
  have hle : payoff α B ≤ᵐ[μ] payoff α A := by
    filter_upwards [hsub] with x hx
    by_cases h : x ∈ B
    · simp [payoff, h, hx h]
    · simp only [payoff, Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have hc := condExp_mono (m := F t) iB iA hle
  have sm : StronglyMeasurable[F t] (payoff α B) := stronglyMeasurable_const.indicator hB
  rwa [condExp_of_stronglyMeasurable (F.le t) sm iB] at hc

theorem envelope_version (ha : 0 < α) (hR : Observable F R) (i : ℕ) :
    universalEnvelope μ F α R i =ᵐ[μ] μ[payoff α (⋃ j, R j) | F i] := by
  have sub : R i ≤ᵐ[μ] (⋃ j, R j) := Eventually.of_forall fun _ hx => Set.subset_iUnion R i hx
  filter_upwards [coverAt (F := F) ha hR.event (hR i) sub] with x hx using max_eq_right hx

theorem envelope_martingale (ha : 0 < α) (hR : Observable F R) :
    Martingale (universalEnvelope μ F α R) F μ := by
  refine (martingale_condExp (payoff α (⋃ j, R j)) F μ).congr ?_
    (fun i => (envelope_version ha hR i).symm)
  intro i
  have h : Measurable[F i] (payoff α (R i)) := measurable_const.indicator (hR i)
  have g : Measurable[F i] (μ[payoff α (⋃ j, R j) | F i]) :=
    stronglyMeasurable_condExp.measurable
  exact (h.max g).stronglyMeasurable

omit [IsFiniteMeasure μ] in
theorem envelope_nonnegative (ha : 0 < α) (i : ℕ) (x : Ω) :
    0 ≤ universalEnvelope μ F α R i x :=
  le_max_of_le_left (Set.indicator_nonneg (fun _ _ => by positivity) _)

omit [IsFiniteMeasure μ] in
theorem envelope_covers {x : Ω} (hx : x ∈ R t) : 1 / α ≤ universalEnvelope μ F α R t x :=
  le_max_of_le_left (by simp [payoff, hx])

theorem envelope_cost (ha : 0 < α) (hR : Observable F R) (i : ℕ) :
    (∫ x, universalEnvelope μ F α R i x ∂μ) = μ.real (⋃ j, R j) / α := by
  rw [integral_congr_ae (envelope_version ha hR i), integral_condExp (F.le i)]
  exact payoff_integral μ α hR.event

/-- The construction covers every announced path, including zero-mass paths. -/
theorem coverAt_universal_envelope (ha : 0 < α) (hR : Observable F R)
    (level : μ.real (⋃ j, R j) ≤ α) :
    let M := universalEnvelope μ F α R
    Martingale M F μ ∧ (∀ i x, 0 ≤ M i x) ∧
    (∀ i x, x ∈ R i → 1 / α ≤ M i x) ∧
    (∀ i, M i =ᵐ[μ] μ[payoff α (⋃ j, R j) | F i]) ∧
    (∫ x, M 0 x ∂μ) = μ.real (⋃ j, R j) / α ∧ (∫ x, M 0 x ∂μ) ≤ 1 := by
  have hc := envelope_cost (μ := μ) ha hR 0
  exact ⟨envelope_martingale ha hR, envelope_nonnegative ha, fun _ _ => envelope_covers,
    envelope_version ha hR, hc, hc.le.trans ((div_le_iff₀ ha).mpr (by simpa using level))⟩

/-- A uniform capital bound at every bounded stopping time. Nonnegativity
is imposed almost surely at each date, with no pathwise boundedness assumption. -/
structure StopBudget (μ : Measure Ω) (F : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (b : ℝ) : Prop where
  adapted : StronglyAdapted F X
  integrable : ∀ i, Integrable (X i) μ
  nonneg : ∀ i, 0 ≤ᵐ[μ] X i
  bound : ∀ (τ : Ω → WithTop ℕ) (n : ℕ), IsStoppingTime F τ →
    (∀ x, τ x ≤ n) → (∫ x, stoppedValue X τ x ∂μ) ≤ b

theorem supermartingale_budget (hX : Supermartingale X F μ) (hn : ∀ i, 0 ≤ᵐ[μ] X i) :
    StopBudget μ F X (∫ x, X 0 x ∂μ) := by
  refine ⟨hX.stronglyAdapted, hX.integrable, hn, ?_⟩
  intro τ n hτ hb
  have h := hX.neg.expected_stoppedValue_mono (isStoppingTime_const F 0) hτ
    (fun _ => bot_le) hb
  rw [stoppedValue_const] at h
  change (∫ x, -(X 0 x) ∂μ) ≤ ∫ x, -(stoppedValue X τ x) ∂μ at h
  rwa [integral_neg, integral_neg, neg_le_neg_iff] at h

def crossedBy (α : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {x | ∃ i ≤ n, 1 / α ≤ X i x}

theorem crossedBy_observable (hX : StronglyAdapted F X) :
    Observable F (crossedBy α X) := by
  intro n
  have e : crossedBy α X n = ⋃ i, ⋃ (_ : i ≤ n), {x | 1 / α ≤ X i x} := by
    ext x
    simp [crossedBy]
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
    F.mono hi _ (measurableSet_le measurable_const (hX i).measurable)

variable {b : ℝ}

/-- A capped first hit pays at least the claim on the finite crossing event. -/
theorem StopBudget.finite_price (h : StopBudget μ F X b) (α : ℝ) (n : ℕ) :
    μ.real (crossedBy α X n) / α ≤ b := by
  let τ : Ω → WithTop ℕ := fun x => ↑(hittingBtwn X (Set.Ici (1 / α)) 0 n x)
  have ht : IsStoppingTime F τ :=
    h.adapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hb : ∀ x, τ x ≤ n := fun x => WithTop.coe_le_coe.mpr (hittingBtwn_le x)
  have hm : MeasurableSet (crossedBy α X n) := F.le n _ (crossedBy_observable h.adapted n)
  rw [← payoff_integral μ α hm]
  refine le_trans (integral_mono_ae ((integrable_const _).indicator hm)
    (integrable_stoppedValue ℕ ht h.integrable hb) ?_) (h.bound τ n ht hb)
  have hn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ X i x := ae_all_iff.mpr h.nonneg
  filter_upwards [hn] with x hx
  unfold payoff
  by_cases hc : x ∈ crossedBy α X n
  · rw [Set.indicator_of_mem hc]
    obtain ⟨i, hi, hix⟩ := hc
    exact stoppedValue_hittingBtwn_mem (u := X) (s := Set.Ici (1 / α)) (n := 0) (m := n)
      (ω := x) ⟨i, ⟨Nat.zero_le _, hi⟩, hix⟩
  · rw [Set.indicator_of_notMem hc]
    exact hx (τ x).untopA

/-- Continuity from below avoids any integrability assumption at infinity. -/
theorem StopBudget.anytime_price (h : StopBudget μ F X b) (ha : 0 < α) :
    μ.real (crosses α X) / α ≤ b := by
  have mono : Monotone (crossedBy α X) := by
    rintro i j hij x ⟨k, hk, hx⟩
    exact ⟨k, hk.trans hij, hx⟩
  have eq : (⋃ n, crossedBy α X n) = crosses α X := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨_, i, _, hx⟩
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨i, i, le_rfl, hx⟩
  have lim := tendsto_measure_iUnion_atTop (μ := μ) mono
  rw [eq] at lim
  exact (div_le_iff₀ ha).mpr (le_of_tendsto'
    ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp lim)
    (fun n => (div_le_iff₀ ha).mp (h.finite_price α n)))

theorem StopBudget.cover_price (h : StopBudget μ F X b) (ha : 0 < α)
    (dom : A ≤ᵐ[μ] crosses α X) : μ.real A / α ≤ b := by
  have le : μ.real A ≤ μ.real (crosses α X) :=
    (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mpr
      (measure_mono_ae dom)
  exact ((div_le_div_iff_of_pos_right ha).mpr le).trans (h.anytime_price ha)

omit [IsFiniteMeasure μ] in
theorem event_covered (μ : Measure Ω) (F : Filtration ℕ m) (α : ℝ) (R : ℕ → Set Ω) :
    (⋃ i, R i) ⊆ crosses α (universalEnvelope μ F α R) := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact ⟨i, envelope_covers hi⟩

def coverCosts (μ : Measure Ω) (F : Filtration ℕ m) (α : ℝ) (A : Set Ω) : Set ℝ :=
  {b | ∃ Y, StopBudget μ F Y b ∧ A ≤ᵐ[μ] crosses α Y}

theorem envelope_budget (ha : 0 < α) (hR : Observable F R) :
    StopBudget μ F (universalEnvelope μ F α R) (μ.real (⋃ i, R i) / α) := by
  rw [← envelope_cost (μ := μ) ha hR 0]
  exact supermartingale_budget (envelope_martingale ha hR).supermartingale
    (fun i => Eventually.of_forall (envelope_nonnegative ha i))

/-- The same minimum is attained in both classes. Competitors may hit at
any date, and coverage is required only almost everywhere. -/
theorem least_initial_capital_exact (ha : 0 < α) (hR : Observable F R) :
    IsLeast (coverCosts μ F α (⋃ i, R i)) (μ.real (⋃ i, R i) / α) ∧
    IsLeast {c : ℝ | ∃ Y, Supermartingale Y F μ ∧ (∀ i, 0 ≤ᵐ[μ] Y i) ∧
      (⋃ i, R i) ≤ᵐ[μ] crosses α Y ∧ (∫ x, Y 0 x ∂μ) = c} (μ.real (⋃ i, R i) / α) := by
  have sub : (⋃ i, R i) ≤ᵐ[μ] crosses α (universalEnvelope μ F α R) :=
    Eventually.of_forall fun _ hx => event_covered μ F α R hx
  constructor
  · refine ⟨⟨_, envelope_budget ha hR, sub⟩, ?_⟩
    rintro _ ⟨_, h, hd⟩
    exact h.cover_price ha hd
  · refine ⟨⟨_, (envelope_martingale ha hR).supermartingale,
      fun i => Eventually.of_forall (envelope_nonnegative ha i), sub, envelope_cost ha hR 0⟩, ?_⟩
    rintro _ ⟨_, h, hn, hd, rfl⟩
    exact (supermartingale_budget h hn).cover_price ha hd

theorem level_iff_affordable (ha : 0 < α) (hR : Observable F R) :
    μ.real (⋃ i, R i) ≤ α ↔ ∃ b ∈ coverCosts μ F α (⋃ i, R i), b ≤ 1 := by
  have low := (least_initial_capital_exact (μ := μ) ha hR).1
  constructor
  · intro h
    exact ⟨_, low.1, (div_le_iff₀ ha).mpr (by simpa using h)⟩
  · rintro ⟨_, hb, h⟩
    simpa using (div_le_iff₀ ha).mp ((low.2 hb).trans h)

/-! ## Exact event and earliest observable rejection -/

theorem saturated_event_eq (hA : MeasurableSet A) (dom : A ≤ᵐ[μ] B)
    (full : μ.real A = α) (valid : μ.real B ≤ α) : A =ᵐ[μ] B := by
  refine ae_eq_of_ae_subset_of_measure_ge dom ?_ hA.nullMeasurableSet (measure_ne_top μ _)
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp
    (valid.trans full.ge)

/-- Even with level slack the canonical price has no excess crossing mass. -/
theorem exact_crossing_event (ha : 0 < α) (hR : Observable F R) :
    (⋃ j, R j) =ᵐ[μ] crosses α (universalEnvelope μ F α R) := by
  have bound := (envelope_budget (μ := μ) ha hR).anytime_price ha
  exact saturated_event_eq hR.event (Eventually.of_forall fun _ hx => event_covered μ F α R hx)
    rfl ((div_le_div_iff_of_pos_right ha).mp bound)

/-- At date t, thresholding the price gives the largest observable
subevent of the terminal event in the measure algebra. -/
theorem observable_iff_covered_now (ha : 0 < α) (hR : Observable F R)
    (hB : MeasurableSet[F t] B) :
    B ≤ᵐ[μ] (⋃ j, R j) ↔ ∀ᵐ x ∂μ, x ∈ B → 1 / α ≤ universalEnvelope μ F α R t x := by
  constructor
  · intro sub
    filter_upwards [coverAt (F := F) ha hR.event hB sub] with x hx
    intro h
    exact le_max_of_le_right (by simpa [payoff, h] using hx)
  · intro h
    filter_upwards [h, exact_crossing_event (μ := μ) ha hR] with x hx he
    exact fun hb => he.mpr ⟨t, hx hb⟩

/-- A valid eventual enlargement of a saturated event is equal modulo
null sets. All of its observable alarms are covered on one common conull set. -/
theorem saturated_earliest_rigid (ha : 0 < α) (hR : Observable F R)
    {S : ℕ → Set Ω} (hS : Observable F S) (full : μ.real (⋃ i, R i) = α)
    (valid : μ.real (⋃ i, S i) ≤ α) (dom : (⋃ i, R i) ≤ᵐ[μ] (⋃ i, S i)) :
    (⋃ i, R i) =ᵐ[μ] (⋃ i, S i) ∧
    ∀ᵐ x ∂μ, ∀ i, x ∈ S i → 1 / α ≤ universalEnvelope μ F α R i x := by
  have eq := saturated_event_eq hR.event dom full valid
  refine ⟨eq, ae_all_iff.mpr fun i => (observable_iff_covered_now ha hR (hS i)).mp ?_⟩
  filter_upwards [eq] with _ he using fun hx => he.mpr (Set.subset_iUnion S i hx)

/-- The price path is unique among versions closed by the same payoff.
For a finite horizon this also follows from terminal wealth alone. -/
theorem terminal_price_unique (ha : 0 < α) (hR : Observable F R)
    (hX : Martingale X F μ) {N : ℕ} (hN : X N =ᵐ[μ] payoff α (⋃ i, R i)) :
    ∀ᵐ x ∂μ, ∀ i ≤ N, X i x = universalEnvelope μ F α R i x := by
  refine ae_all_iff.mpr fun i => ?_
  by_cases hi : i ≤ N
  · have eq : X i =ᵐ[μ] universalEnvelope μ F α R i :=
      (hX.condExp_ae_eq hi).symm.trans
        ((condExp_congr_ae hN).trans (envelope_version ha hR i).symm)
    filter_upwards [eq] with _ h using fun _ => h
  · exact Eventually.of_forall fun _ h => (hi h).elim

/-- Once the event is revealed, the price is exactly the payoff a.e. -/
theorem revealed_payoff (ha : 0 < α) (hR : Observable F R)
    (ht : MeasurableSet[F t] (⋃ i, R i)) :
    universalEnvelope μ F α R t =ᵐ[μ] payoff α (⋃ i, R i) := by
  have hi : Integrable (payoff α (⋃ i, R i)) μ := (integrable_const _).indicator hR.event
  have hs : StronglyMeasurable[F t] (payoff α (⋃ i, R i)) :=
    stronglyMeasurable_const.indicator ht
  exact (envelope_version ha hR t).trans
    (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (F.le t) hs hi))

/-- Equivalent rejection events give indistinguishable price processes. -/
theorem envelope_unique_ae (ha : 0 < α) (hR : Observable F R)
    {S : ℕ → Set Ω} (hS : Observable F S) (eq : (⋃ i, R i) =ᵐ[μ] (⋃ i, S i)) :
    ∀ᵐ x ∂μ, ∀ i, universalEnvelope μ F α R i x = universalEnvelope μ F α S i x := by
  have e : payoff α (⋃ i, R i) =ᵐ[μ] payoff α (⋃ i, S i) := by
    filter_upwards [eq] with x hx
    by_cases h : x ∈ ⋃ i, R i
    · simp [payoff, h, hx.mp h]
    · simp [payoff, h, mt hx.mpr h]
  exact ae_all_iff.mpr fun i => (envelope_version ha hR i).trans
    ((condExp_congr_ae e).trans (envelope_version ha hS i).symm)

/-- A no-more-expensive supermartingale dominating a martingale at a
given date agrees at that date. This compares wealth, not rejection events. -/
theorem wealth_rigidity {Y : ℕ → Ω → ℝ} (hX : Martingale X F μ)
    (hY : Supermartingale Y F μ) (cost : (∫ x, Y 0 x ∂μ) ≤ ∫ x, X 0 x ∂μ)
    (dom : X t ≤ᵐ[μ] Y t) : X t =ᵐ[μ] Y t := by
  have hy := hY.setIntegral_le (Nat.zero_le t) MeasurableSet.univ
  have hx := hX.setIntegral_eq (Nat.zero_le t) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at hx hy
  exact (integral_eq_iff_of_ae_le (hX.integrable t) (hY.integrable t) dom).mp
    (le_antisymm (integral_mono_ae (hX.integrable t) (hY.integrable t) dom)
      (hy.trans (cost.trans hx.le)))

/-- Mathlib stopping times, including the value ∞, give observable alarms. -/
theorem observable_stopping {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime F τ) :
    Observable F (fun i => {x | τ x ≤ i}) := fun i => hτ i

theorem stopping_event {τ : Ω → WithTop ℕ} :
    (⋃ i : ℕ, {x | τ x ≤ i}) = {x | τ x ≠ ⊤} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  cases τ x with
  | top => simp
  | coe n => exact ⟨fun _ => WithTop.coe_ne_top, fun _ => ⟨n, le_rfl⟩⟩

/-- First passage includes date zero and takes the value ∞ on no hit. -/
def firstHit (α : ℝ) (X : ℕ → Ω → ℝ) : Ω → WithTop ℕ :=
  hittingAfter X (Set.Ici (1 / α)) 0

theorem firstHit_le_of_cover {τ : Ω → WithTop ℕ} {x : Ω}
    (h : ∀ i : ℕ, τ x ≤ i → 1 / α ≤ X i x) : firstHit α X x ≤ τ x := by
  cases e : τ x with
  | top => exact le_top
  | coe i =>
    exact hittingAfter_le_of_mem (Nat.zero_le i) (h i e.le)

/-- A stopping-time interface, including the event of never stopping. -/
theorem stopping_time_envelope {τ : Ω → WithTop ℕ} (ha : 0 < α)
    (ht : IsStoppingTime F τ) (level : μ.real {x | τ x ≠ ⊤} ≤ α) :
    let M := universalEnvelope μ F α (fun i => {x | τ x ≤ i})
    Martingale M F μ ∧ (∀ i x, 0 ≤ M i x) ∧ IsStoppingTime F (firstHit α M) ∧
    firstHit α M ≤ τ ∧ (∫ x, M 0 x ∂μ) = μ.real {x | τ x ≠ ⊤} / α ∧
    (∫ x, M 0 x ∂μ) ≤ 1 := by
  have valid : μ.real (⋃ i : ℕ, {x | τ x ≤ i}) ≤ α := by rw [stopping_event]; exact level
  obtain ⟨hm, hn, hc, _, he, hb⟩ := coverAt_universal_envelope ha (observable_stopping ht) valid
  have he' := he.trans (congrArg (fun A => μ.real A / α) (stopping_event (τ := τ)))
  exact ⟨hm, hn, hm.stronglyAdapted.adapted.isStoppingTime_hittingAfter measurableSet_Ici,
    fun x => firstHit_le_of_cover fun i => hc i x, he', hb⟩

/-- Every valid competitor with a larger eventual event stops no earlier
than the canonical first passage, up to a null set depending on that competitor. -/
theorem saturated_firstHit_le {τ σ : Ω → WithTop ℕ} (ha : 0 < α)
    (ht : IsStoppingTime F τ) (hs : IsStoppingTime F σ)
    (full : μ.real {x | τ x ≠ ⊤} = α) (valid : μ.real {x | σ x ≠ ⊤} ≤ α)
    (dom : {x | τ x ≠ ⊤} ≤ᵐ[μ] {x | σ x ≠ ⊤}) :
    firstHit α (universalEnvelope μ F α (fun i => {x | τ x ≤ i})) ≤ᵐ[μ] σ := by
  have h := saturated_earliest_rigid (μ := μ) ha (observable_stopping ht)
    (observable_stopping hs) (by rw [stopping_event]; exact full)
    (by rw [stopping_event]; exact valid) (by rw [stopping_event, stopping_event]; exact dom)
  filter_upwards [h.2] with _ hx using firstHit_le_of_cover hx

end Pricing

/-! ## Two atoms, one revelation and a possibly delayed announcement -/

def coin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

def reveal : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq i := if i = 0 then ⊥ else inferInstance
  mono' := by
    intro i j hij
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' := by intro i; split <;> simp

def announce (d i : ℕ) : Set Bool := if i ≤ d then ∅ else {true}

def ticket (p α : ℝ) (i : ℕ) (x : Bool) : ℝ :=
  if i = 0 then p / α else if x then 1 / α else 0

theorem coin_probability {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) : IsProbabilityMeasure (coin p) := by
  constructor
  simp [coin, ← ENNReal.ofReal_add hp (sub_nonneg.mpr hu)]

theorem coin_true {p : ℝ} (hp : 0 ≤ p) : (coin p).real {true} = p := by
  simp [coin, Measure.real, Set.indicator, ENNReal.toReal_ofReal hp]

theorem announce_observable (d : ℕ) : Observable reveal (announce d) := by
  intro i
  by_cases h : i ≤ d
  · simp [announce, h]
  · have hi : i ≠ 0 := by omega
    have e : reveal i = (inferInstance : MeasurableSpace Bool) := by
      change (if i = 0 then ⊥ else _) = _
      simp [hi]
    rw [e]
    simp [announce, h]

theorem announce_event (d : ℕ) : (⋃ i, announce d i) = {true} := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i ≤ d <;> simp [announce, h] at hi
    exact hi
  · intro hx
    exact ⟨d + 1, by simpa [announce] using hx⟩

/-- A full path identity, including every date before the announcement. -/
theorem coin_envelope {p α : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (ha : 0 < α) (d : ℕ) :
    universalEnvelope (coin p) reveal α (announce d) = ticket p α := by
  let _ := coin_probability hp hu
  funext i x
  unfold universalEnvelope
  rw [announce_event]
  by_cases hi : i = 0
  · subst i
    have h0 : reveal 0 = ⊥ := rfl
    rw [h0, condExp_bot, payoff_integral _ _ (measurableSet_singleton true), coin_true hp]
    simp [ticket, announce, payoff, max_eq_right (div_nonneg hp ha.le)]
  · have e : reveal i = (inferInstance : MeasurableSpace Bool) := by
      change (if i = 0 then ⊥ else _) = _
      simp [hi]
    have sm : StronglyMeasurable (payoff α ({true} : Set Bool)) :=
      stronglyMeasurable_const.indicator (measurableSet_singleton true)
    have it : Integrable (payoff α {true}) (coin p) :=
      (integrable_const _).indicator (measurableSet_singleton true)
    rw [e, condExp_of_stronglyMeasurable le_rfl sm it]
    by_cases h : i ≤ d <;> cases x <;>
      simp [announce, h, payoff, ticket, hi, ha.le]

theorem ticket_crosses {p α : ℝ} (hu : p < 1) (ha : 0 < α) :
    crosses α (ticket p α) = {true} := by
  ext x
  constructor
  · rintro ⟨i, hx⟩
    by_cases hi : i = 0
    · exact ((not_le.mpr ((div_lt_div_iff_of_pos_right ha).mpr hu))
        (by simpa [ticket, hi] using hx)).elim
    · cases x
      · have h : 0 < 1 / α := by positivity
        exact (h.not_ge (by simpa [ticket, hi] using hx)).elim
      · rfl
  · intro hx
    have hx' : x = true := hx
    exact ⟨1, by simp [ticket, hx']⟩

theorem ticket_martingale {p α : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (ha : 0 < α) :
    Martingale (ticket p α) reveal (coin p) := by
  let _ := coin_probability hp hu
  rw [← coin_envelope hp hu ha 0]
  exact envelope_martingale ha (announce_observable 0)

/-- Fair coin. The minimum is one and the two terminal prices are 2 and 0. -/
theorem fair_half_witness :
    let M := universalEnvelope (coin (1/2)) reveal (1/2) (announce 0)
    Martingale M reveal (coin (1/2)) ∧ (∀ x, M 0 x = 1) ∧
    M 1 true = 2 ∧ M 1 false = 0 ∧ crosses (1/2) M = {true} ∧
    IsLeast (coverCosts (coin (1/2)) reveal (1/2) {true}) 1 := by
  have hp : (0 : ℝ) < 1/2 := by norm_num
  have hu : (1/2 : ℝ) < 1 := by norm_num
  let _ := coin_probability hp.le hu.le
  have low := (least_initial_capital_exact (μ := coin (1/2)) hp (announce_observable 0)).1
  rw [announce_event, coin_true hp.le, div_self hp.ne'] at low
  dsimp only
  rw [coin_envelope hp.le hu.le hp]
  exact ⟨ticket_martingale hp.le hu.le hp, by norm_num [ticket], by norm_num [ticket],
    by norm_num [ticket], ticket_crosses hu hp, low⟩

/-- The 1:3 coin is revealed at one but the original test waits until three.
The price crosses two dates earlier on a positive-mass atom. -/
theorem delayed_quarter_witness :
    let M := universalEnvelope (coin (1/4)) reveal (1/4) (announce 2)
    Martingale M reveal (coin (1/4)) ∧ (∀ x, M 0 x = 1) ∧
    announce 2 1 = ∅ ∧ announce 2 3 = {true} ∧ M 1 true = 4 ∧ M 1 false = 0 ∧
    (coin (1/4)).real (crossedBy (1/4) M 1) = 1/4 ∧
    IsLeast (coverCosts (coin (1/4)) reveal (1/4) {true}) 1 := by
  have hp : (0 : ℝ) < 1/4 := by norm_num
  have hu : (1/4 : ℝ) < 1 := by norm_num
  let _ := coin_probability hp.le hu.le
  have low := (least_initial_capital_exact (μ := coin (1/4)) hp (announce_observable 2)).1
  rw [announce_event, coin_true hp.le, div_self hp.ne'] at low
  dsimp only
  rw [coin_envelope hp.le hu.le hp]
  refine ⟨ticket_martingale hp.le hu.le hp, by norm_num [ticket], rfl, rfl,
    by norm_num [ticket], by norm_num [ticket], ?_, low⟩
  have e : crossedBy (1/4) (ticket (1/4) (1/4)) 1 = {true} := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [← ticket_crosses hu hp]
      rintro _ ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    · intro x hx
      have h : x = true := hx
      exact ⟨1, le_rfl, by simp [ticket, h]⟩
  rw [e, coin_true hp.le]

/-- Slack can be real even with a nonempty event. -/
theorem discount_witness :
    IsLeast (coverCosts (coin (1/4)) reveal (1/2) {true}) (1/2) ∧
    crosses (1/2) (ticket (1/4) (1/2)) = {true} := by
  have hp : (0 : ℝ) < 1/4 := by norm_num
  have hu : (1/4 : ℝ) < 1 := by norm_num
  have ha : (0 : ℝ) < 1/2 := by norm_num
  let _ := coin_probability hp.le hu.le
  have low := (least_initial_capital_exact (μ := coin (1/4)) ha (announce_observable 0)).1
  rw [announce_event, coin_true hp.le, show (1/4 : ℝ) / (1/2) = 1/2 by norm_num] at low
  exact ⟨low, ticket_crosses hu ha⟩

/-! ## Distinct orders on wealth and on threshold decisions -/

def WealthMaximal {Ω : Type*} {m : MeasurableSpace Ω}
    (μ : Measure Ω) (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) : Prop :=
  StopBudget μ F X 1 ∧ ∀ Y, StopBudget μ F Y 1 → (∀ i, X i ≤ᵐ[μ] Y i) →
    ∀ᵐ x ∂μ, ∀ i, X i x = Y i x

def ThresholdAdmissible {Ω : Type*} {m : MeasurableSpace Ω}
    (μ : Measure Ω) (F : Filtration ℕ m) (α : ℝ) (X : ℕ → Ω → ℝ) : Prop :=
  StopBudget μ F X 1 ∧ ∀ Y, StopBudget μ F Y 1 →
    crosses α X ≤ᵐ[μ] crosses α Y → crosses α X =ᵐ[μ] crosses α Y

theorem saturated_threshold_admissible {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration ℕ m} {R : ℕ → Set Ω} {α : ℝ}
    (ha : 0 < α) (hR : Observable F R) (full : μ.real (⋃ i, R i) = α) :
    ThresholdAdmissible μ F α (universalEnvelope μ F α R) := by
  have h := envelope_budget (μ := μ) ha hR
  rw [full, div_self ha.ne'] at h
  refine ⟨h, ?_⟩
  intro Y hY dom
  have sub : (⋃ i, R i) ≤ᵐ[μ] crosses α Y := by
    filter_upwards [dom] with x hx using fun hr => hx (event_covered μ F α R hr)
  have level : μ.real (crosses α Y) ≤ α := by
    simpa using (div_le_iff₀ ha).mp (hY.anytime_price ha)
  exact (exact_crossing_event ha hR).symm.trans (saturated_event_eq hR.event sub full level)

/-- Wealth domination at one fixed date already forces equality at that date. -/
theorem flat_date_rigid {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℕ m} {Y : ℕ → Ω → ℝ}
    (h : StopBudget μ F Y 1) (i : ℕ) (dom : (fun _ => (1 : ℝ)) ≤ᵐ[μ] Y i) :
    (fun _ => (1 : ℝ)) =ᵐ[μ] Y i := by
  have hy := h.bound _ i (isStoppingTime_const F i) (fun _ => le_rfl)
  rw [stoppedValue_const] at hy
  apply (integral_eq_iff_of_ae_le (integrable_const _) (h.integrable i) dom).mp
  exact le_antisymm (integral_mono_ae (integrable_const _) (h.integrable i) dom)
    (by simpa using hy)

def flat : ℕ → Bool → ℝ := fun _ _ => 1

theorem flat_maximal : WealthMaximal (coin (1/2)) reveal flat := by
  let _ := coin_probability (p := 1/2) (by norm_num) (by norm_num)
  have h : Martingale flat reveal (coin (1/2)) := martingale_const _ _ 1
  have hb := supermartingale_budget h.supermartingale
    (fun _ => Eventually.of_forall fun _ => zero_le_one)
  have hc : (∫ x, flat 0 x ∂coin (1/2)) = 1 := by simp only [flat, integral_const, probReal_univ, one_smul]
  rw [hc] at hb
  exact ⟨hb, fun _ hy hd => ae_all_iff.mpr fun i => flat_date_rigid hy i (hd i)⟩

theorem flat_misses : crosses (1/2) flat = ∅ := by
  ext x
  norm_num [crosses, flat]

theorem fair_ticket_admissible :
    ThresholdAdmissible (coin (1/2)) reveal (1/2) (ticket (1/2) (1/2)) := by
  have hp : (0 : ℝ) < 1/2 := by norm_num
  have hu : (1/2 : ℝ) < 1 := by norm_num
  let _ := coin_probability hp.le hu.le
  rw [← coin_envelope hp.le hu.le hp 0]
  exact saturated_threshold_admissible hp (announce_observable 0)
    (by rw [announce_event, coin_true hp.le])

/-- The constant vector spends the entire budget and is undominated in wealth.
The fair ticket still strictly improves rejection power for every alternative
with positive mass on true. Both tests start at one. -/
theorem wealth_maximal_not_threshold_admissible_countermodel :
    let P := coin (1/2)
    let Y := ticket (1/2) (1/2)
    WealthMaximal P reveal flat ∧ ¬ ThresholdAdmissible P reveal (1/2) flat ∧
    (∫ x, flat 0 x ∂P) = 1 ∧ (flat 1 true, flat 1 false) = (1, 1) ∧
    crosses (1/2) flat = ∅ ∧ Martingale Y reveal P ∧ ThresholdAdmissible P reveal (1/2) Y ∧
    (∀ x, Y 0 x = 1) ∧ (Y 1 true, Y 1 false) = (2, 0) ∧
    crosses (1/2) Y = {true} ∧ P.real (crosses (1/2) Y) = 1/2 ∧
    ∀ Q : Measure Bool, 0 < Q.real {true} →
      Q.real (crosses (1/2) flat) < Q.real (crosses (1/2) Y) := by
  have hp : (0 : ℝ) < 1/2 := by norm_num
  have hu : (1/2 : ℝ) < 1 := by norm_num
  let _ := coin_probability hp.le hu.le
  have hit := ticket_crosses hu hp
  have size : (coin (1/2)).real (crosses (1/2) (ticket (1/2) (1/2))) = 1/2 := by
    rw [hit, coin_true hp.le]
  refine ⟨flat_maximal, ?_, by simp only [flat, integral_const, probReal_univ, one_smul], rfl, flat_misses,
    ticket_martingale hp.le hu.le hp, fair_ticket_admissible, by norm_num [ticket],
    by norm_num [ticket], hit, size, ?_⟩
  · intro h
    have eq := measureReal_congr (h.2 _ fair_ticket_admissible.1 (by
      rw [flat_misses]
      exact Eventually.of_forall fun _ hx => hx.elim))
    rw [flat_misses, measureReal_empty, size] at eq
    exact hp.ne eq
  · intro Q hQ
    rw [flat_misses, hit, measureReal_empty]
    exact hQ

/-- Dropping saturation really can break rigidity. The observable empty
test has price zero while a valid enlargement has positive mass. -/
theorem saturation_needed :
    let P := coin (1/2)
    let R : ℕ → Set Bool := fun _ => ∅
    Observable reveal R ∧ Observable reveal (announce 0) ∧
    P.real (⋃ i, R i) < 1/2 ∧ P.real (⋃ i, announce 0 i) = 1/2 ∧
    (⋃ i, R i) ⊆ (⋃ i, announce 0 i) ∧ ¬ ((⋃ i, R i) =ᵐ[P] (⋃ i, announce 0 i)) := by
  have hp : (0 : ℝ) < 1/2 := by norm_num
  refine ⟨fun _ => by simp, announce_observable 0, by simp,
    by rw [announce_event, coin_true hp.le], by simp, ?_⟩
  intro h
  have e := measureReal_congr h
  rw [announce_event, coin_true hp.le] at e
  simp at e

end JubileeV8.M26

#print axioms JubileeV8.M26.Observable.event
#print axioms JubileeV8.M26.payoff_integral
#print axioms JubileeV8.M26.coverAt
#print axioms JubileeV8.M26.envelope_version
#print axioms JubileeV8.M26.envelope_martingale
#print axioms JubileeV8.M26.envelope_nonnegative
#print axioms JubileeV8.M26.envelope_covers
#print axioms JubileeV8.M26.envelope_cost
#print axioms JubileeV8.M26.coverAt_universal_envelope
#print axioms JubileeV8.M26.supermartingale_budget
#print axioms JubileeV8.M26.crossedBy_observable
#print axioms JubileeV8.M26.StopBudget.finite_price
#print axioms JubileeV8.M26.StopBudget.anytime_price
#print axioms JubileeV8.M26.StopBudget.cover_price
#print axioms JubileeV8.M26.event_covered
#print axioms JubileeV8.M26.envelope_budget
#print axioms JubileeV8.M26.least_initial_capital_exact
#print axioms JubileeV8.M26.level_iff_affordable
#print axioms JubileeV8.M26.saturated_event_eq
#print axioms JubileeV8.M26.exact_crossing_event
#print axioms JubileeV8.M26.observable_iff_covered_now
#print axioms JubileeV8.M26.saturated_earliest_rigid
#print axioms JubileeV8.M26.terminal_price_unique
#print axioms JubileeV8.M26.revealed_payoff
#print axioms JubileeV8.M26.envelope_unique_ae
#print axioms JubileeV8.M26.wealth_rigidity
#print axioms JubileeV8.M26.observable_stopping
#print axioms JubileeV8.M26.stopping_event
#print axioms JubileeV8.M26.firstHit_le_of_cover
#print axioms JubileeV8.M26.stopping_time_envelope
#print axioms JubileeV8.M26.saturated_firstHit_le
#print axioms JubileeV8.M26.coin_probability
#print axioms JubileeV8.M26.coin_true
#print axioms JubileeV8.M26.announce_observable
#print axioms JubileeV8.M26.announce_event
#print axioms JubileeV8.M26.coin_envelope
#print axioms JubileeV8.M26.ticket_crosses
#print axioms JubileeV8.M26.ticket_martingale
#print axioms JubileeV8.M26.fair_half_witness
#print axioms JubileeV8.M26.delayed_quarter_witness
#print axioms JubileeV8.M26.discount_witness
#print axioms JubileeV8.M26.saturated_threshold_admissible
#print axioms JubileeV8.M26.flat_date_rigid
#print axioms JubileeV8.M26.flat_maximal
#print axioms JubileeV8.M26.flat_misses
#print axioms JubileeV8.M26.fair_ticket_admissible
#print axioms JubileeV8.M26.wealth_maximal_not_threshold_admissible_countermodel
#print axioms JubileeV8.M26.saturation_needed
