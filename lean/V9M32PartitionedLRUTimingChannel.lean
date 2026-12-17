import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# V9-M32 — Partitioned GPU-LRU, Constant/Randomized Pacing DP Frontier & Speculative-Acceptance Cadence Leakage Ceiling

Domain F6 Stage-2 formal verification module unifying shared-GPU LRU / PCIe H2D timing channels
and speculative-decoding acceptance-length timing side-channels beyond the 37-byte salted hiding
`ExecWitness` wire (`V6-M29`).

Target Lean version: Lean 4.36.0 with targeted Mathlib imports only, compiled with
`-DwarningAsError=true`. Zero proof holes, zero custom axioms, zero kernel-bypassing evaluation.

## Contents

1. **Triple-Channel Transcript Model (`§1`):**
   Joint `(snapshot y, 37B wire c, timing/cadence observation t)` law `timedLaw`, event-level
   `(γ, δ)`-DP (`DPev`), and tie-aware Mann–Whitney AUROC (`auc`).
2. **Obstruction Countermodels (`§2`):**
   - `shared_lru_prime_probe_evicts`: shared capacity-bounded GPU LRU or global packed-bank flush
     lets a co-tenant evict a resident adapter and flip hit → miss.
   - `deterministic_timing_oracle_exact`: any hit ≠ miss deterministic timing separation decodes
     the secret bit with 1 bit/probe exactness.
   - `shared_lru_timing_breaks_hiding`: even with identical `(1, 0)`-DP snapshots and a perfectly
     hiding 37B wire, deterministic hit/miss timing breaks `(γ, δ)`-DP for every `γ` and `δ < 1`
     and achieves exact `AUROC = 1`.
   - `spec_decode_acceptance_auroc_exact` & `spec_cadence_stream_breaks_hiding`: exact 1-step
     speculative wire `AUROC = 1/2 + (α₀ - α₁)/2`, plus multi-token round-count stream separation
     yielding `AUROC = 1`.
3. **Partitioned GPU-LRU, Sharp Zero-Leak Iff & Causal Padding Floor (`§3`):**
   - `partitioned_lru_noninterference`, `partitioned_lru_vram_bounded`, `partitioned_lru_excise_erases`:
     per-tenant disjoint VRAM quotas eliminate cross-tenant evictions while preserving bounded VRAM
     and immediate erasure (`Hot == Cold`, `DelSHA == 0`).
   - `paced_timing_dp_iff_snapshot_dp`: under partitioned quotas + constant pacing (`L₀ = L₁`) and
     hiding 37B wire, full `(snapshot, wire, timing)` DP equals snapshot DP **iff**.
   - `zero_timing_leak_iff_equal_law`: zero timing leakage holds **iff** `L₀ = L₁` identically.
   - `causal_zero_leak_floor_exact` (`Upper == Lower`): any causal zero-leak timing law pays
     latency floor `T_pad ≥ max(T_hit, T_miss)` on every emitted slot (and in expectation), attained
     sharply by constant worst-case pacing.
   - `causal_pure_dp_forces_worst_case_floor` & `causal_early_release_delta_lower_bound`
     (Proverbs 30 walls): finite pure `(ε, 0)`-DP STILL forces support `≥ max(T_hit, T_miss)`;
     releasing a deterministic hit early with probability `q` forces `δ ≥ q`.
4. **Information-Theoretic Bucket Capacity Ceiling (`§4`):**
   - `mi_nonneg`, `mi_le_log_buckets`, `mi_bits_le_log2_buckets`: discrete mutual information
     through `|B|` observable timing/cadence buckets obeys `0 ≤ I(S; O) ≤ log |B|` (and
     `I_bits ≤ log₂ |B|`), collapsing to `0` for `|B| = 1` (`single_bucket_mi_zero`) and attained
     sharply by uniform bijective buckets (`uniform_bijection_mi_exact`).
   - `mi_eq_zero_iff_indep`: `I(S; O) = 0` **iff** the bucket law is identical for every positively
     weighted secret.
5. **Smooth Randomized Pacing Frontier & Speculative TV Ceiling (`§5`):**
   - `randomized_pacing_dp_compose`: multiplicative composition of `(γ_s, δ_s)` snapshot DP with
     pointwise `γ_t` timing ratio into `(γ_s * γ_t, δ_s)` full transcript DP.
   - `randomized_delay_exact_frontier` & `randomized_delay_ratio_sharp`: symmetric 2-point
     randomized delay achieves exact `γ_t = p / (1 - p)` (sharp), exact `AUROC = p = 1 - 1 / (1 + γ_t)`.
   - `causal_approx_dp_early_release`: 100% causal `(1, δ)`-DP early-release pacer saving expected
     latency `δ * (T_miss - T_hit)` at exact `AUROC = 1/2 + δ/2`.
   - `spec_drop_bounded_by_tv`, `spec_auroc_abs_bounded_by_tv`, `spec_auroc_le_lemma_c_ceiling`:
     Leviathan/Chen rejection-sampling TV bound and analytic Lemma-C+ ceiling
     `AUROC ≤ 1/2 + tanh(w_cert / 4) / 2 < 1`.
6. **Concrete Realizability Witnesses (`§6`):**
   Ten concrete witnesses (two per constructive fix theorem).
-/

set_option autoImplicit false

noncomputable section

namespace V9M32

open Finset

/-! ## §1 Triple-Channel Transcript Primitives -/

section TranscriptPrimitives

variable {α Y C T : Type*} [Fintype α] [Fintype Y] [Fintype C] [Fintype T]

/-- Event mass under a finite real-valued law. -/
def mass (P : α → ℝ) (E : α → Bool) : ℝ := ∑ a, if E a then P a else 0

/-- Event-level `(γ, δ)`-DP for one ordered pair of worlds (`γ = e^ε`). -/
def DPev (γ δ : ℝ) (P Q : α → ℝ) : Prop := ∀ E : α → Bool, mass P E ≤ γ * mass Q E + δ

/-- A probability distribution on a finite type. -/
def IsProb (P : α → ℝ) : Prop := (∀ a, 0 ≤ P a) ∧ ∑ a, P a = 1

/-- Tie-aware Mann–Whitney kernel: `1` if positive scores higher, `1/2` on tie, `0` otherwise. -/
def kern (x y : ℝ) : ℝ := if y < x then 1 else if x = y then 1 / 2 else 0

/-- Exact AUROC of scoring rule `s` distinguishing positives `~ P` from negatives `~ Q`. -/
def auc (P Q : α → ℝ) (s : α → ℝ) : ℝ := ∑ a, ∑ b, P a * Q b * kern (s a) (s b)

/-- Product transcript law: independent `(snapshot y, 37B wire c, timing/cadence observation t)`. -/
def timedLaw (P : Y → ℝ) (F : C → ℝ) (L : T → ℝ) : Y × C × T → ℝ :=
  fun x => P x.1 * F x.2.1 * L x.2.2

/-- Binary fast/slow (or accept/reject) distribution on `Fin 2`. -/
def specLaw (α : ℝ) : Fin 2 → ℝ := ![α, 1 - α]

/-- Analytic Lemma-C+ TV shift ceiling `tanh(w_cert / 4) = (e^(w_cert/2) - 1) / (e^(w_cert/2) + 1)`. -/
def lemmaCTVBound (wCert : ℝ) : ℝ :=
  (Real.exp (wCert / 2) - 1) / (Real.exp (wCert / 2) + 1)

theorem mass_nonneg {P : α → ℝ} (hP : ∀ a, 0 ≤ P a) (E : α → Bool) : 0 ≤ mass P E := by
  unfold mass
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · exact hP a
  · exact le_rfl

theorem mass_le_sum {P : α → ℝ} (hP : ∀ a, 0 ≤ P a) (E : α → Bool) : mass P E ≤ ∑ a, P a := by
  unfold mass
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs
  · exact le_rfl
  · exact hP a

theorem kern_add_swap (x y : ℝ) : kern x y + kern y x = 1 := by
  rcases lt_trichotomy x y with h | rfl | h
  · simp [kern, h, not_lt.mpr h.le, h.ne]
  · simp [kern]; norm_num
  · simp [kern, h, not_lt.mpr h.le, h.ne]

/-- Identical laws give exact `AUROC = 1/2` for every scoring rule. -/
theorem auc_self_half (J : α → ℝ) (s : α → ℝ) (hJ : ∑ a, J a = 1) : auc J J s = 1 / 2 := by
  have hswap : ∑ a, ∑ b, J a * J b * kern (s a) (s b) =
      ∑ a, ∑ b, J a * J b * kern (s b) (s a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hk : ∑ a, ∑ b, J a * J b * (kern (s a) (s b) + kern (s b) (s a)) = 1 := by
    simp only [kern_add_swap, mul_one, ← Finset.mul_sum, hJ]
  have h2 : auc J J s + auc J J s = 1 := by
    unfold auc
    nth_rewrite 2 [hswap]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    exact hk
  linarith

theorem timedLaw_sum_one {P : Y → ℝ} {F : C → ℝ} {L : T → ℝ}
    (hP : ∑ y, P y = 1) (hF : ∑ c, F c = 1) (hL : ∑ t, L t = 1) :
    ∑ x, timedLaw P F L x = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, timedLaw]
  have h1 : ∀ y : Y, ∑ c : C, ∑ t : T, P y * F c * L t = P y := by
    intro y
    calc ∑ c : C, ∑ t : T, P y * F c * L t
        = ∑ c : C, (P y * F c) * ∑ t : T, L t := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ c : C, P y * F c := by simp [hL]
      _ = P y * ∑ c : C, F c := by rw [← Finset.mul_sum]
      _ = P y := by rw [hF, mul_one]
  simp_rw [h1]
  exact hP

theorem timedLaw_mass (P : Y → ℝ) (F : C → ℝ) (L : T → ℝ) (E : Y × C × T → Bool) :
    mass (timedLaw P F L) E =
      ∑ c : C, ∑ t : T, F c * L t * mass P (fun y => E (y, c, t)) := by
  unfold mass timedLaw
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem timedLaw_mass_lat {P : Y → ℝ} {F : C → ℝ} (hP : ∑ y, P y = 1) (hF : ∑ c, F c = 1)
    (L : T → ℝ) (G : T → Bool) :
    mass (timedLaw P F L) (fun x => G x.2.2) = mass L G := by
  rw [timedLaw_mass]
  have h1 : ∀ t : T, mass P (fun _ => G t) = if G t then 1 else 0 := by
    intro t
    unfold mass
    by_cases ht : G t = true <;> simp [ht, hP]
  simp_rw [h1]
  rw [Finset.sum_comm]
  unfold mass
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : G t = true
  · simp [ht, ← Finset.sum_mul, hF]
  · simp [ht]

theorem timedLaw_marginal_snap {F : C → ℝ} {L : T → ℝ}
    (hF : ∑ c, F c = 1) (hL : ∑ t, L t = 1) (P : Y → ℝ) (E : Y → Bool) :
    mass (timedLaw P F L) (fun x => E x.1) = mass P E := by
  rw [timedLaw_mass]
  have h1 : ∀ c : C, ∑ t : T, F c * L t * mass P E = F c * mass P E := by
    intro c
    calc ∑ t : T, F c * L t * mass P E
        = (F c * mass P E) * ∑ t : T, L t := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
      _ = F c * mass P E := by rw [hL, mul_one]
  simp_rw [h1]
  rw [← Finset.sum_mul, hF, one_mul]

theorem dp_of_pointwise {γ δ : ℝ} {P Q : α → ℝ} (h : ∀ a, P a ≤ γ * Q a) (hδ : 0 ≤ δ) :
    DPev γ δ P Q := by
  intro E
  unfold mass
  rw [Finset.mul_sum]
  have hsum : ∑ a, (if E a then P a else 0) ≤ ∑ a, γ * (if E a then Q a else 0) :=
    Finset.sum_le_sum fun a _ => by
      split_ifs
      · exact h a
      · simp
  linarith

end TranscriptPrimitives

/-! ## §2 Obstructions: Shared GPU-LRU & Speculative-Acceptance Timing Oracles -/

section Obstructions

/-- Shared capacity-bounded GPU LRU cache (MRU at head; evicts oldest tail past `cap`). -/
def sharedLruLoad (cap : Nat) (st : List (Nat × Nat)) (tenant sid : Nat) : List (Nat × Nat) :=
  ((tenant, sid) :: st.filter (fun p => decide (p ≠ (tenant, sid)))).take cap

/-- Global packed-bank flush (models `clear_sgmv_packed_cache()` on `remove_skill`). -/
def sharedLruGlobalFlush (_st : List (Nat × Nat)) : List (Nat × Nat) := []

/-- Residency predicate for `(tenant, sid)` inside a shared LRU queue. -/
def sharedResident (tenant sid : Nat) (st : List (Nat × Nat)) : Bool :=
  decide ((tenant, sid) ∈ st)

/-- **[OBSTRUCTION 1A — Shared GPU-LRU Prime+Probe & Global Flush]**
In a shared GPU LRU of capacity `1`, Tenant `0`'s primed skill `(0, 10)` stays resident (`hit`)
when Tenant `1` is idle, but is evicted (`miss`) whenever Tenant `1` loads `(1, 99)` OR triggers
a global packed-bank flush. -/
theorem shared_lru_prime_probe_evicts :
    let primed := sharedLruLoad 1 [] 0 10
    sharedResident 0 10 primed = true ∧
    sharedResident 0 10 (sharedLruLoad 1 primed 1 99) = false ∧
    sharedResident 0 10 (sharedLruGlobalFlush primed) = false := by
  decide

/-- Deterministic observer decoder: "did the observed latency equal the hit latency?" -/
def decodeHit (hitLat obs : Nat) : Bool := decide (obs = hitLat)

/-- **[OBSTRUCTION 1B — Deterministic 1-Bit Timing Oracle]**
Whenever hit and miss service times differ and unpadded latency is observable, one probe decodes
the secret residency bit with exact 100% accuracy (1 bit/probe). -/
theorem deterministic_timing_oracle_exact (svc : Bool → Nat) (hne : svc true ≠ svc false) (s : Bool) :
    decodeHit (svc true) (svc s) = s := by
  cases s
  · exact decide_eq_false (fun h => hne h.symm)
  · exact decide_eq_true rfl

variable {Y C T : Type*} [Fintype Y] [Fintype C] [Fintype T]

/-- **[OBSTRUCTION 1C — Shared-LRU Timing Breaks Perfectly Hiding 37B Wire]**
Even when the snapshot law `P` is identical across worlds (`(1, 0)`-DP) AND the 37-byte salted
`ExecWitness` wire law `F` is perfectly hiding (`V6-M29`), deterministic hit/miss latency
separation (`tHit ≠ tMiss`) violates `(γ, δ)`-DP for EVERY `γ` and EVERY `δ < 1` and yields a
perfect `AUROC = 1` membership/eviction oracle. -/
theorem shared_lru_timing_breaks_hiding [DecidableEq T]
    {P : Y → ℝ} {F : C → ℝ} (hP : IsProb P) (hF : IsProb F)
    {tHit tMiss : T} (hne : tHit ≠ tMiss) {γ δ : ℝ} (hδ : δ < 1) :
    let L0 : T → ℝ := fun t => if t = tHit then 1 else 0
    let L1 : T → ℝ := fun t => if t = tMiss then 1 else 0
    ¬ DPev γ δ (timedLaw P F L0) (timedLaw P F L1) ∧
    auc (timedLaw P F L0) (timedLaw P F L1) (fun x => if x.2.2 = tHit then 1 else 0) = 1 := by
  intro L0 L1
  have hL0sum : ∑ t : T, L0 t = 1 := by simp [L0]
  have hL1sum : ∑ t : T, L1 t = 1 := by simp [L1]
  constructor
  · intro hdp
    have h1 := hdp (fun x => decide (x.2.2 = tHit))
    rw [timedLaw_mass_lat hP.2 hF.2 L0 (fun t => decide (t = tHit)),
        timedLaw_mass_lat hP.2 hF.2 L1 (fun t => decide (t = tHit))] at h1
    have m0 : mass L0 (fun t => decide (t = tHit)) = 1 := by simp [mass, L0]
    have m1 : mass L1 (fun t => decide (t = tHit)) = 0 := by
      unfold mass
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : t = tHit
      · subst ht; simp [L1, hne]
      · simp [ht]
    rw [m0, m1] at h1
    linarith
  · have hkey : ∀ a b : Y × C × T,
        timedLaw P F L0 a * timedLaw P F L1 b *
          kern (if a.2.2 = tHit then 1 else 0) (if b.2.2 = tHit then 1 else 0) =
        timedLaw P F L0 a * timedLaw P F L1 b := by
      intro a b
      by_cases ha : a.2.2 = tHit
      · by_cases hb : b.2.2 = tHit
        · have hb0 : L1 b.2.2 = 0 := by simp [L1, hb, hne]
          simp [timedLaw, hb0]
        · simp [ha, hb, kern]
      · have ha0 : L0 a.2.2 = 0 := by simp [L0, ha]
        simp [timedLaw, ha0]
    unfold auc
    simp_rw [hkey, ← Finset.mul_sum, timedLaw_sum_one hP.2 hF.2 hL1sum, mul_one]
    exact timedLaw_sum_one hP.2 hF.2 hL0sum

/-- **[OBSTRUCTION 2A — Speculative Decoding Exact 1-Step Acceptance AUROC (`Upper == Lower`)]**
Observing 1-step speculative draft acceptance when base-only accepts with probability `α0` and
hidden-skill target accepts with probability `α1` yields exact wire `AUROC = 1/2 + (α0 - α1)/2`. -/
theorem spec_decode_acceptance_auroc_exact (α0 α1 : ℝ) :
    auc (specLaw α0) (specLaw α1) ![1, 0] = 1 / 2 + (α0 - α1) / 2 := by
  unfold auc
  simp only [Fin.sum_univ_two, specLaw, Matrix.cons_val_zero, Matrix.cons_val_one, kern]
  norm_num
  ring

/-- Any non-zero speculative acceptance drop (`α1 < α0`) strictly breaks random guessing
(`AUROC > 1/2`); symmetrically, if `α0 < α1` the reversed score achieves `1/2 + (α1 - α0)/2 > 1/2`. -/
theorem spec_decode_auroc_gt_half {α0 α1 : ℝ} (hlt : α1 < α0) :
    1 / 2 < auc (specLaw α0) (specLaw α1) ![1, 0] := by
  rw [spec_decode_acceptance_auroc_exact]
  linarith

/-- Verification rounds to emit `nTok` tokens at mean acceptance length `accLen` (accepted + bonus). -/
def specSteps (accLen nTok : Nat) : Nat := (nTok + accLen - 1) / accLen

/-- Total unpaced speculative stream emission time (`rounds * stepMs`). -/
def specStreamTime (stepMs accLen nTok : Nat) : Nat := specSteps accLen nTok * stepMs

/-- **[OBSTRUCTION 2B — Multi-Token Speculative Cadence Breaks Hiding (`AUROC = 1`)]**
Whenever two acceptance lengths require distinct verification round counts for `nTok` tokens
(`stepMs > 0`), the unpaced speculative stream time separates the two worlds with `AUROC = 1`
and breaks `(γ, δ)`-DP for every `δ < 1`, even with perfectly hiding 37B wire and identical snapshots. -/
theorem spec_cadence_stream_breaks_hiding
    {P : Y → ℝ} {F : C → ℝ} (hP : IsProb P) (hF : IsProb F)
    {stepMs a0 a1 nTok B : Nat} (hStep : 0 < stepMs)
    (hDiff : specSteps a0 nTok ≠ specSteps a1 nTok)
    (hB0 : specStreamTime stepMs a0 nTok < B) (hB1 : specStreamTime stepMs a1 nTok < B)
    {γ δ : ℝ} (hδ : δ < 1) :
    let t0 : Fin B := ⟨specStreamTime stepMs a0 nTok, hB0⟩
    let t1 : Fin B := ⟨specStreamTime stepMs a1 nTok, hB1⟩
    let L0 : Fin B → ℝ := fun t => if t = t0 then 1 else 0
    let L1 : Fin B → ℝ := fun t => if t = t1 then 1 else 0
    ¬ DPev γ δ (timedLaw P F L0) (timedLaw P F L1) ∧
    auc (timedLaw P F L0) (timedLaw P F L1) (fun x => if x.2.2 = t0 then 1 else 0) = 1 := by
  intro t0 t1 L0 L1
  have hne : t0 ≠ t1 := by
    intro h
    have hv : specStreamTime stepMs a0 nTok = specStreamTime stepMs a1 nTok := congrArg Fin.val h
    unfold specStreamTime at hv
    exact hDiff (Nat.eq_of_mul_eq_mul_right hStep hv)
  exact shared_lru_timing_breaks_hiding hP hF hne hδ

end Obstructions

/-! ## §3 Partitioned GPU-LRU, Sharp Zero-Leak Iff & Causal Padding Floor -/

section PartitionedAndPaced

/-- Byte occupancy of a single tenant's local GPU-LRU queue (ordered oldest-first). -/
def listBytes (xs : List (Nat × Nat)) : Nat := (xs.map Prod.snd).sum

/-- Evict oldest entries from a tenant's OWN queue until `need` bytes fit within `quota`. -/
def evictOldest (quota need : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | e :: es => if listBytes (e :: es) + need ≤ quota then e :: es else evictOldest quota need es

/-- Remove all entries matching `sid` from a tenant's queue (`excise` purge). -/
def eraseSkill (sid : Nat) (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  xs.filter (fun p => decide (p.1 ≠ sid))

/-- Operations on a tenant-partitioned GPU-LRU bank (`load` or GDPR `excise`). -/
inductive PartOp where
  | load (tenant sid sz : Nat)
  | excise (tenant sid : Nat)
  deriving DecidableEq, Repr

def PartOp.tenant : PartOp → Nat
  | .load t _ _ => t
  | .excise t _ => t

/-- Single-step state transition of the tenant-partitioned GPU-LRU bank:
each tenant `u` owns an isolated queue and quota `quota u`; NO cross-tenant eviction and NO
global packed-bank flush occur. -/
def partStep (quota : Nat → Nat) (st : Nat → List (Nat × Nat)) (op : PartOp) :
    Nat → List (Nat × Nat) :=
  match op with
  | .load t sid sz =>
      fun u =>
        if u = t then
          if sz ≤ quota t then
            evictOldest (quota t) sz (eraseSkill sid (st t)) ++ [(sid, sz)]
          else
            st t
        else
          st u
  | .excise t sid =>
      fun u => if u = t then eraseSkill sid (st t) else st u

/-- Fold a trace of multi-tenant GPU-LRU operations. -/
def partRun (quota : Nat → Nat) (st : Nat → List (Nat × Nat)) :
    List PartOp → (Nat → List (Nat × Nat))
  | [] => st
  | op :: ops => partRun quota (partStep quota st op) ops

theorem listBytes_append (xs ys : List (Nat × Nat)) :
    listBytes (xs ++ ys) = listBytes xs + listBytes ys := by
  simp [listBytes, List.map_append, List.sum_append]

theorem listBytes_eraseSkill_le (sid : Nat) (xs : List (Nat × Nat)) :
    listBytes (eraseSkill sid xs) ≤ listBytes xs := by
  induction xs with
  | nil => simp [eraseSkill, listBytes]
  | cons e es ih =>
    unfold eraseSkill listBytes at ih ⊢
    by_cases h : e.1 ≠ sid
    · simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega

theorem listBytes_evictOldest_add_le (quota need : Nat) (hneed : need ≤ quota)
    (xs : List (Nat × Nat)) :
    listBytes (evictOldest quota need xs) + need ≤ quota := by
  induction xs with
  | nil => simp [evictOldest, listBytes, hneed]
  | cons e es ih =>
    unfold evictOldest
    split_ifs with h
    · exact h
    · exact ih

theorem partStep_vram_bounded (quota : Nat → Nat) (st : Nat → List (Nat × Nat)) (op : PartOp)
    (hInv : ∀ u, listBytes (st u) ≤ quota u) (u : Nat) :
    listBytes (partStep quota st op u) ≤ quota u := by
  cases op with
  | load t sid sz =>
    dsimp only [partStep]
    split_ifs with hu hsz
    · subst hu
      rw [listBytes_append]
      have h1 := listBytes_evictOldest_add_le (quota u) sz hsz (eraseSkill sid (st u))
      simpa [listBytes] using h1
    · subst hu; exact hInv u
    · exact hInv u
  | excise t sid =>
    dsimp only [partStep]
    split_ifs with hu
    · subst hu
      exact le_trans (listBytes_eraseSkill_le sid (st u)) (hInv u)
    · exact hInv u

/-- **[CONSTRUCTIVE FIX 1A — Partitioned GPU-LRU Bounded VRAM]**
Under per-tenant VRAM quotas `quota u`, every tenant's resident VRAM stays strictly `≤ quota u`
and cluster-wide VRAM across `Fin K` tenants stays `≤ ∑ u : Fin K, quota u.val` across any
interleaving of loads and excisions. -/
theorem partitioned_lru_vram_bounded (K : Nat) (quota : Nat → Nat)
    (st : Nat → List (Nat × Nat)) (ops : List PartOp)
    (hInv : ∀ u, listBytes (st u) ≤ quota u) :
    (∀ u, listBytes (partRun quota st ops u) ≤ quota u) ∧
    (∑ u : Fin K, listBytes (partRun quota st ops u.val)) ≤ ∑ u : Fin K, quota u.val := by
  have hAll : ∀ ops' st', (∀ u, listBytes (st' u) ≤ quota u) →
      ∀ u, listBytes (partRun quota st' ops' u) ≤ quota u := by
    intro ops'
    induction ops' with
    | nil => intro st' h u; exact h u
    | cons op tl ih =>
      intro st' h u
      exact ih (partStep quota st' op) (partStep_vram_bounded quota st' op h) u
  have hPer := hAll ops st hInv
  refine ⟨hPer, Finset.sum_le_sum fun u _ => hPer u.val⟩

/-- **[CONSTRUCTIVE FIX 1B — Partitioned GPU-LRU Cross-Tenant Non-Interference]**
Arbitrary loads, evictions, and GDPR excisions by co-tenants (`op.tenant ≠ v`) NEVER modify
tenant `v`'s resident cache state, hit/miss status, or local VRAM occupancy. -/
theorem partitioned_lru_noninterference (quota : Nat → Nat) (st : Nat → List (Nat × Nat))
    (ops : List PartOp) (v : Nat) (hOther : ∀ op ∈ ops, op.tenant ≠ v) :
    partRun quota st ops v = st v := by
  induction ops generalizing st with
  | nil => rfl
  | cons op tl ih =>
    have hop : op.tenant ≠ v := hOther op (by simp)
    have htl : ∀ o ∈ tl, o.tenant ≠ v := fun o ho => hOther o (by simp [ho])
    rw [partRun, ih (partStep quota st op) htl]
    cases op with
    | load t sid sz =>
      have hne : v ≠ t := fun h => hop h.symm
      simp [partStep, hne]
    | excise t sid =>
      have hne : v ≠ t := fun h => hop h.symm
      simp [partStep, hne]

/-- **[CONSTRUCTIVE FIX 1C — Immediate GPU VRAM Erasure (`Hot == Cold`)]**
Excising skill `sid` for tenant `t` immediately removes every resident copy of `sid` from tenant
`t`'s GPU-LRU queue. -/
theorem partitioned_lru_excise_erases (quota : Nat → Nat) (st : Nat → List (Nat × Nat))
    (t sid : Nat) :
    ∀ p ∈ partStep quota st (.excise t sid) t, p.1 ≠ sid := by
  intro p hp
  simp only [partStep, ↓reduceIte, eraseSkill, List.mem_filter, decide_eq_true_eq] at hp
  exact hp.2

variable {Y C T : Type*} [Fintype Y] [Fintype C] [Fintype T]

/-- **[CONSTRUCTIVE FIX 2A — Paced Transcript DP == Snapshot DP (`Upper == Lower`)]**
Under partitioned VRAM quotas + constant-time pacing (`L0 = L1 = L`) and a hiding 37-byte
`ExecWitness` wire (`F0 = F1 = F`), full `(snapshot, wire, timing)` transcript DP holds **iff**
snapshot DP holds, for EVERY `(γ, δ)` and EVERY pair of snapshot laws `(P, Q)`. -/
theorem paced_timing_dp_iff_snapshot_dp
    {F : C → ℝ} {L : T → ℝ} (hF : IsProb F) (hL : IsProb L)
    (γ δ : ℝ) (P Q : Y → ℝ) :
    DPev γ δ (timedLaw P F L) (timedLaw Q F L) ↔ DPev γ δ P Q := by
  constructor
  · intro h E
    have h1 := h (fun x => E x.1)
    rwa [timedLaw_marginal_snap hF.2 hL.2 P E, timedLaw_marginal_snap hF.2 hL.2 Q E] at h1
  · intro h E
    rw [timedLaw_mass, timedLaw_mass]
    have hsum :
        ∑ c : C, ∑ t : T, F c * L t * mass P (fun y => E (y, c, t)) ≤
        ∑ c : C, ∑ t : T, F c * L t * (γ * mass Q (fun y => E (y, c, t)) + δ) := by
      refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun t _ => ?_
      exact mul_le_mul_of_nonneg_left (h _) (mul_nonneg (hF.1 c) (hL.1 t))
    have hrhs :
        ∑ c : C, ∑ t : T, F c * L t * (γ * mass Q (fun y => E (y, c, t)) + δ) =
        γ * (∑ c : C, ∑ t : T, F c * L t * mass Q (fun y => E (y, c, t))) + δ := by
      calc ∑ c : C, ∑ t : T, F c * L t * (γ * mass Q (fun y => E (y, c, t)) + δ)
          = ∑ c : C, ∑ t : T,
              (γ * (F c * L t * mass Q (fun y => E (y, c, t))) + F c * L t * δ) := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
        _ = (∑ c : C, ∑ t : T, γ * (F c * L t * mass Q (fun y => E (y, c, t)))) +
            (∑ c : C, ∑ t : T, F c * L t * δ) := by
              simp_rw [Finset.sum_add_distrib]
        _ = γ * (∑ c : C, ∑ t : T, F c * L t * mass Q (fun y => E (y, c, t))) + δ := by
              congr 1
              · simp_rw [← Finset.mul_sum]
              · calc ∑ c : C, ∑ t : T, F c * L t * δ
                    = ∑ c : C, (F c * δ) * ∑ t : T, L t := by
                        refine Finset.sum_congr rfl fun c _ => ?_
                        rw [Finset.mul_sum]
                        exact Finset.sum_congr rfl fun t _ => by ring
                  _ = ∑ c : C, F c * δ := by simp [hL.2]
                  _ = (∑ c : C, F c) * δ := by rw [← Finset.sum_mul]
                  _ = δ := by rw [hF.2, one_mul]
    linarith

/-- **[SHARP CONVERSE / PROVERBS 30 ZERO-LEAK WALL]**
Zero timing leakage (`(1, 0)`-DP in both directions across all snapshot and frame laws) holds
**IFF** the two timing distributions are identically equal (`L0 = L1`). -/
theorem zero_timing_leak_iff_equal_law [Nonempty Y] [DecidableEq Y] [Nonempty C] [DecidableEq C]
    [DecidableEq T] (L0 L1 : T → ℝ) (hL0 : IsProb L0) :
    L0 = L1 ↔
      ∀ (P : Y → ℝ), IsProb P → ∀ (F : C → ℝ), IsProb F →
        DPev 1 0 (timedLaw P F L0) (timedLaw P F L1) ∧
        DPev 1 0 (timedLaw P F L1) (timedLaw P F L0) := by
  constructor
  · rintro rfl P _ F hF
    have h1 : DPev 1 0 (timedLaw P F L0) (timedLaw P F L0) :=
      (paced_timing_dp_iff_snapshot_dp hF hL0 1 0 P P).mpr (fun E => by simp)
    exact ⟨h1, h1⟩
  · intro h
    obtain ⟨y0⟩ := ‹Nonempty Y›
    obtain ⟨c0⟩ := ‹Nonempty C›
    let P : Y → ℝ := fun y => if y = y0 then 1 else 0
    let F : C → ℝ := fun c => if c = c0 then 1 else 0
    have hP : IsProb P := ⟨fun y => by dsimp [P]; split_ifs <;> norm_num, by simp [P]⟩
    have hF : IsProb F := ⟨fun c => by dsimp [F]; split_ifs <;> norm_num, by simp [F]⟩
    obtain ⟨h01, h10⟩ := h P hP F hF
    funext t
    have le1 : L0 t ≤ L1 t := by
      have hm := h01 (fun x => decide (x.2.2 = t))
      rw [timedLaw_mass_lat hP.2 hF.2 L0 (fun t' => decide (t' = t)),
          timedLaw_mass_lat hP.2 hF.2 L1 (fun t' => decide (t' = t))] at hm
      simpa [mass] using hm
    have le2 : L1 t ≤ L0 t := by
      have hm := h10 (fun x => decide (x.2.2 = t))
      rw [timedLaw_mass_lat hP.2 hF.2 L1 (fun t' => decide (t' = t)),
          timedLaw_mass_lat hP.2 hF.2 L0 (fun t' => decide (t' = t))] at hm
      simpa [mass] using hm
    exact le_antisymm le1 le2

/-- Under equal paced timing and equal snapshot/frame laws, every attacker has exact `AUROC = 1/2`. -/
theorem paced_timing_auc_half {P : Y → ℝ} {F : C → ℝ} {L : T → ℝ}
    (hP : ∑ y, P y = 1) (hF : ∑ c, F c = 1) (hL : ∑ t, L t = 1)
    (s : Y × C × T → ℝ) :
    auc (timedLaw P F L) (timedLaw P F L) s = 1 / 2 :=
  auc_self_half _ s (timedLaw_sum_one hP hF hL)

/-- Causality of a timing distribution: never emits a timestamp before service work completes. -/
def CausalLaw (svc : ℝ) (timeOf : T → ℝ) (L : T → ℝ) : Prop :=
  ∀ t, 0 < L t → svc ≤ timeOf t

/-- Expected latency of a finite timing law `L` with slot timestamps `timeOf`. -/
def expectedLatency (timeOf : T → ℝ) (L : T → ℝ) : ℝ := ∑ t, L t * timeOf t

/-- **[SHARP CAUSAL PADDING FLOOR (`Upper == Lower`)]**
Unifying deterministic worst-case padding with probabilistic timing laws:
(1) Lower bound: ANY equal-law (`L0 = L1`) timing distribution causal in both worlds (`svc0, svc1`)
    places 100% of its support at `timeOf t ≥ max svc0 svc1`, forcing expected latency
    `E[timeOf] ≥ max svc0 svc1`;
(2) Upper bound: whenever a slot `tPad` achieves `timeOf tPad = max svc0 svc1`, constant pacing
    at `tPad` is causal in both worlds, equal-law (`0`-bit leak), and attains `E[timeOf] = max svc0 svc1`. -/
theorem causal_zero_leak_floor_exact [DecidableEq T]
    (timeOf : T → ℝ) (svc0 svc1 : ℝ) :
    (∀ L : T → ℝ, IsProb L → CausalLaw svc0 timeOf L → CausalLaw svc1 timeOf L →
      (∀ t, 0 < L t → max svc0 svc1 ≤ timeOf t) ∧
      max svc0 svc1 ≤ expectedLatency timeOf L) ∧
    (∀ tPad : T, timeOf tPad = max svc0 svc1 →
      let Lpad : T → ℝ := fun t => if t = tPad then 1 else 0
      IsProb Lpad ∧ CausalLaw svc0 timeOf Lpad ∧ CausalLaw svc1 timeOf Lpad ∧
      expectedLatency timeOf Lpad = max svc0 svc1) := by
  constructor
  · intro L hL hC0 hC1
    have hSupp : ∀ t, 0 < L t → max svc0 svc1 ≤ timeOf t :=
      fun t ht => max_le (hC0 t ht) (hC1 t ht)
    refine ⟨hSupp, ?_⟩
    unfold expectedLatency
    calc max svc0 svc1
        = (∑ t : T, L t) * max svc0 svc1 := by rw [hL.2, one_mul]
      _ = ∑ t : T, L t * max svc0 svc1 := by rw [Finset.sum_mul]
      _ ≤ ∑ t : T, L t * timeOf t := by
            refine Finset.sum_le_sum fun t _ => ?_
            rcases eq_or_lt_of_le (hL.1 t) with h0 | hpos
            · rw [← h0]; simp
            · exact mul_le_mul_of_nonneg_left (hSupp t hpos) (le_of_lt hpos)
  · intro tPad htPad Lpad
    refine ⟨⟨fun t => by dsimp [Lpad]; split_ifs <;> norm_num, by simp [Lpad]⟩, ?_, ?_, ?_⟩
    · intro t ht
      have heq : t = tPad := by
        by_contra hne
        simp [Lpad, hne] at ht
      subst heq; rw [htPad]; exact le_max_left _ _
    · intro t ht
      have heq : t = tPad := by
        by_contra hne
        simp [Lpad, hne] at ht
      subst heq; rw [htPad]; exact le_max_right _ _
    · simp [expectedLatency, Lpad, htPad]

/-- **[PROVERBS 30 WALL — Pure `(ε, 0)`-DP STILL Forces Worst-Case Floor Under Deterministic Service]**
Even if zero leakage (`ε = 0`) is relaxed to ANY finite pure `(ε, 0)`-DP (`γ ≥ 0`, `δ = 0`),
mutual support equivalence forces every timestamp ever emitted in world `0` to obey
`max svc0 svc1 ≤ timeOf t` (and `E[timeOf] ≥ max svc0 svc1`). -/
theorem causal_pure_dp_forces_worst_case_floor [DecidableEq T]
    {timeOf : T → ℝ} {svc0 svc1 γ : ℝ} {L0 L1 : T → ℝ}
    (hL0 : IsProb L0) (hL1nn : ∀ t, 0 ≤ L1 t)
    (hC0 : CausalLaw svc0 timeOf L0) (hC1 : CausalLaw svc1 timeOf L1)
    (hDP : DPev γ 0 L0 L1) :
    (∀ t, 0 < L0 t → max svc0 svc1 ≤ timeOf t) ∧
    max svc0 svc1 ≤ expectedLatency timeOf L0 := by
  have hSupp : ∀ t, 0 < L0 t → max svc0 svc1 ≤ timeOf t := by
    intro t ht0
    have hm := hDP (fun t' => decide (t' = t))
    have hle : L0 t ≤ γ * L1 t := by simpa [mass] using hm
    have ht1 : 0 < L1 t := by
      by_contra hle0
      have hzero : L1 t = 0 := le_antisymm (not_lt.mp hle0) (hL1nn t)
      rw [hzero, mul_zero] at hle
      linarith
    exact max_le (hC0 t ht0) (hC1 t ht1)
  refine ⟨hSupp, ?_⟩
  unfold expectedLatency
  calc max svc0 svc1
      = (∑ t : T, L0 t) * max svc0 svc1 := by rw [hL0.2, one_mul]
    _ = ∑ t : T, L0 t * max svc0 svc1 := by rw [Finset.sum_mul]
    _ ≤ ∑ t : T, L0 t * timeOf t := by
          refine Finset.sum_le_sum fun t _ => ?_
          rcases eq_or_lt_of_le (hL0.1 t) with h0 | hpos
          · rw [← h0]; simp
          · exact mul_le_mul_of_nonneg_left (hSupp t hpos) (le_of_lt hpos)

/-- **[PROVERBS 30 CONVERSE — Early Release Forces Approximate-DP `δ ≥ Pr[early]`]**
If a causal pacer in world `0` releases early (`timeOf t < svc1`) with probability `q`, then ANY
`(γ, δ)`-DP bound against world `1` MUST pay additive failure mass `δ ≥ q`. -/
theorem causal_early_release_delta_lower_bound
    {timeOf : T → ℝ} {svc1 γ δ : ℝ} {L0 L1 : T → ℝ}
    (hL1nn : ∀ t, 0 ≤ L1 t) (hC1 : CausalLaw svc1 timeOf L1)
    (hDP : DPev γ δ L0 L1) :
    mass L0 (fun t => decide (timeOf t < svc1)) ≤ δ := by
  have h1 := hDP (fun t => decide (timeOf t < svc1))
  have hzero : mass L1 (fun t => decide (timeOf t < svc1)) = 0 := by
    unfold mass
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hlt : timeOf t < svc1
    · have h0 : L1 t = 0 := by
        by_contra hne
        have hpos : 0 < L1 t := lt_of_le_of_ne (hL1nn t) (Ne.symm hne)
        linarith [hC1 t hpos]
      simp [hlt, h0]
    · simp [hlt]
  rw [hzero, mul_zero, zero_add] at h1
  exact h1

end PartitionedAndPaced

/-! ## §4 Information-Theoretic Mutual Information Bucket Ceiling (`mi_le_log_buckets`) -/

section MutualInformation

variable {S B : Type*} [Fintype S] [Fintype B]

/-- Marginal bucket distribution `M(b) = ∑_s π(s) W(s, b)`. -/
def bucketMarginal (π : S → ℝ) (W : S → B → ℝ) (b : B) : ℝ :=
  ∑ s : S, π s * W s b

/-- Shannon entropy (in nats) `H(M) = - ∑_b M(b) log M(b)`. -/
def shannonEntropy (M : B → ℝ) : ℝ :=
  - ∑ b : B, M b * Real.log (M b)

/-- Conditional Shannon entropy (in nats) `H(O | S) = - ∑_s π(s) ∑_b W(s, b) log W(s, b)`. -/
def condEntropy (π : S → ℝ) (W : S → B → ℝ) : ℝ :=
  - ∑ s : S, π s * ∑ b : B, W s b * Real.log (W s b)

/-- Discrete mutual information (in nats) `I(S; O) = H(O) - H(O | S)`. -/
def mutualInfo (π : S → ℝ) (W : S → B → ℝ) : ℝ :=
  shannonEntropy (bucketMarginal π W) - condEntropy π W

/-- Discrete mutual information in bits `I_bits(S; O) = I(S; O) / log 2`. -/
def mutualInfoBits (π : S → ℝ) (W : S → B → ℝ) : ℝ :=
  mutualInfo π W / Real.log 2

theorem log_le_sub_one_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h
  linarith

theorem log_lt_sub_one_pos_ne {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) : Real.log x < x - 1 := by
  have hlog0 : Real.log x ≠ 0 := by
    intro h0
    have hexp : Real.exp (Real.log x) = Real.exp 0 := congrArg Real.exp h0
    rw [Real.exp_log hx, Real.exp_zero] at hexp
    exact hne hexp
  have h := Real.add_one_lt_exp hlog0
  rw [Real.exp_log hx] at h
  linarith

theorem bucketMarginal_isProb {π : S → ℝ} {W : S → B → ℝ}
    (hπ : IsProb π) (hW : ∀ s, IsProb (W s)) : IsProb (bucketMarginal π W) := by
  refine ⟨fun b => Finset.sum_nonneg fun s _ => mul_nonneg (hπ.1 s) ((hW s).1 b), ?_⟩
  unfold bucketMarginal
  rw [Finset.sum_comm]
  have h1 : ∀ s : S, ∑ b : B, π s * W s b = π s := fun s => by
    rw [← Finset.mul_sum, (hW s).2, mul_one]
  simp_rw [h1]
  exact hπ.2

/-- Nonnegativity of discrete Shannon entropy: `0 ≤ H(M)`. -/
theorem shannon_entropy_nonneg {M : B → ℝ} (hM : IsProb M) : 0 ≤ shannonEntropy M := by
  unfold shannonEntropy
  have hle : ∑ b : B, M b * Real.log (M b) ≤ 0 := by
    refine Finset.sum_nonpos fun b _ => ?_
    have hMb_le : M b ≤ 1 := by
      have hsingle : M b ≤ ∑ b' : B, M b' :=
        Finset.single_le_sum (fun b' _ => hM.1 b') (Finset.mem_univ b)
      linarith [hM.2]
    exact mul_nonpos_of_nonneg_of_nonpos (hM.1 b) (Real.log_nonpos (hM.1 b) hMb_le)
  linarith

/-- Nonnegativity of conditional Shannon entropy: `0 ≤ H(O | S)`. -/
theorem cond_entropy_nonneg {π : S → ℝ} {W : S → B → ℝ}
    (hπ : IsProb π) (hW : ∀ s, IsProb (W s)) : 0 ≤ condEntropy π W := by
  unfold condEntropy
  have hle : ∑ s : S, π s * ∑ b : B, W s b * Real.log (W s b) ≤ 0 := by
    refine Finset.sum_nonpos fun s _ => ?_
    have hs : 0 ≤ shannonEntropy (W s) := shannon_entropy_nonneg (hW s)
    unfold shannonEntropy at hs
    exact mul_nonpos_of_nonneg_of_nonpos (hπ.1 s) (by linarith)
  linarith

/-- Discrete Shannon entropy ceiling: `H(M) ≤ log |B|`. -/
theorem shannon_entropy_le_log_card [Nonempty B] {M : B → ℝ} (hM : IsProb M) :
    shannonEntropy M ≤ Real.log (Fintype.card B : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hcard_ne : (Fintype.card B : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hpt : ∀ b : B,
      -(M b * Real.log (M b)) - M b * Real.log (Fintype.card B : ℝ) ≤
      1 / (Fintype.card B : ℝ) - M b := by
    intro b
    rcases eq_or_lt_of_le (hM.1 b) with h0 | hpos
    · rw [← h0]; simp
    · have harg : 0 < 1 / ((Fintype.card B : ℝ) * M b) := by positivity
      have hlog := log_le_sub_one_pos harg
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have hlhs : M b * Real.log (1 / ((Fintype.card B : ℝ) * M b)) =
          -(M b * Real.log (M b)) - M b * Real.log (Fintype.card B : ℝ) := by
        rw [one_div, Real.log_inv, Real.log_mul hcard_ne (ne_of_gt hpos)]
        ring
      have hrhs : M b * (1 / ((Fintype.card B : ℝ) * M b) - 1) =
          1 / (Fintype.card B : ℝ) - M b := by
        have hMb_ne : M b ≠ 0 := ne_of_gt hpos
        have hcancel : M b * (1 / ((Fintype.card B : ℝ) * M b)) = 1 / (Fintype.card B : ℝ) := by
          rw [mul_one_div, mul_comm (Fintype.card B : ℝ) (M b),
              div_mul_eq_div_div, div_self hMb_ne]
        linarith [mul_sub (M b) (1 / ((Fintype.card B : ℝ) * M b)) 1]
      linarith
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hpt b
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, hM.2, one_mul] at hsum
  have hconst : ∑ _b : B, (1 : ℝ) / (Fintype.card B : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hcard_ne]
  rw [hconst, sub_self] at hsum
  unfold shannonEntropy
  linarith

/-- **[MAIN CAPACITY CEILING — `mi_le_log_buckets`]**
Any timing or speculative-cadence mechanism that quantizes observable latency into `|B|` buckets
leaks at most `log |B|` nats of mutual information: `I(S; O) ≤ log |B|`. -/
theorem mi_le_log_buckets [Nonempty B] {π : S → ℝ} {W : S → B → ℝ}
    (hπ : IsProb π) (hW : ∀ s, IsProb (W s)) :
    mutualInfo π W ≤ Real.log (Fintype.card B : ℝ) := by
  unfold mutualInfo
  have hH := shannon_entropy_le_log_card (bucketMarginal_isProb hπ hW)
  have hC := cond_entropy_nonneg hπ hW
  linarith

/-- Bit-scaled bucket capacity ceiling: `I_bits(S; O) ≤ log₂ |B|`. -/
theorem mi_bits_le_log2_buckets [Nonempty B] {π : S → ℝ} {W : S → B → ℝ}
    (hπ : IsProb π) (hW : ∀ s, IsProb (W s)) :
    mutualInfoBits π W ≤ Real.log (Fintype.card B : ℝ) / Real.log 2 := by
  unfold mutualInfoBits
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_le_div_of_nonneg_right (mi_le_log_buckets hπ hW) (le_of_lt hlog2)

/-- KL-deficit term `g(s, b) ≥ 0` summing to `mutualInfo π W`. -/
def miDeficit (π : S → ℝ) (W : S → B → ℝ) (s : S) (b : B) : ℝ :=
  π s * (W s b * Real.log (W s b) - W s b * Real.log (bucketMarginal π W b) -
    (W s b - bucketMarginal π W b))

theorem miDeficit_nonneg {π : S → ℝ} {W : S → B → ℝ}
    (hπ : IsProb π) (hW : ∀ s, IsProb (W s)) (s : S) (b : B) :
    0 ≤ miDeficit π W s b := by
  unfold miDeficit
  rcases eq_or_lt_of_le (hπ.1 s) with hπ0 | hπpos
  · rw [← hπ0]; simp
  · refine mul_nonneg (le_of_lt hπpos) ?_
    rcases eq_or_lt_of_le ((hW s).1 b) with hW0 | hWpos
    · rw [← hW0]
      have hMnn : 0 ≤ bucketMarginal π W b := (bucketMarginal_isProb hπ hW).1 b
      simp [hMnn]
    · have hMge : π s * W s b ≤ bucketMarginal π W b :=
        Finset.single_le_sum (fun s' _ => mul_nonneg (hπ.1 s') ((hW s').1 b)) (Finset.mem_univ s)
      have hMpos : 0 < bucketMarginal π W b := lt_of_lt_of_le (mul_pos hπpos hWpos) hMge
      have hratio : 0 < bucketMarginal π W b / W s b := div_pos hMpos hWpos
      have hlog := log_le_sub_one_pos hratio
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hWpos)
      rw [Real.log_div (ne_of_gt hMpos) (ne_of_gt hWpos),
          mul_sub, mul_sub, mul_div_cancel₀ _ (ne_of_gt hWpos), mul_one] at hmul
      linarith

theorem mutualInfo_eq_sum_deficit {π : S → ℝ} {W : S → B → ℝ}
    (hπ : IsProb π) (hW : ∀ s, IsProb (W s)) :
    mutualInfo π W = ∑ s : S, ∑ b : B, miDeficit π W s b := by
  have hsum_zero : ∑ s : S, ∑ b : B, π s * (W s b - bucketMarginal π W b) = 0 := by
    have h1 : ∀ s : S, ∑ b : B, π s * (W s b - bucketMarginal π W b) = 0 := fun s => by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
        (hW s).2, (bucketMarginal_isProb hπ hW).2, sub_self]
    simp_rw [h1, Finset.sum_const_zero]
  have hmarg : ∑ s : S, ∑ b : B, π s * (W s b * Real.log (bucketMarginal π W b)) =
      ∑ b : B, bucketMarginal π W b * Real.log (bucketMarginal π W b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold bucketMarginal
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hexp : ∑ s : S, ∑ b : B, miDeficit π W s b =
      (∑ s : S, ∑ b : B, π s * (W s b * Real.log (W s b))) -
      (∑ s : S, ∑ b : B, π s * (W s b * Real.log (bucketMarginal π W b))) -
      (∑ s : S, ∑ b : B, π s * (W s b - bucketMarginal π W b)) := by
    unfold miDeficit
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hexp, hsum_zero, sub_zero, hmarg]
  unfold mutualInfo shannonEntropy condEntropy
  have hcond : ∑ s : S, ∑ b : B, π s * (W s b * Real.log (W s b)) =
      ∑ s : S, π s * ∑ b : B, W s b * Real.log (W s b) := by
    refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
  rw [hcond]
  ring

/-- Nonnegativity of discrete mutual information (`Gibbs' inequality`): `0 ≤ I(S; O)`. -/
theorem mi_nonneg {π : S → ℝ} {W : S → B → ℝ}
    (hπ : IsProb π) (hW : ∀ s, IsProb (W s)) : 0 ≤ mutualInfo π W := by
  rw [mutualInfo_eq_sum_deficit hπ hW]
  exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun b _ => miDeficit_nonneg hπ hW s b

/-- **[SHARP INFORMATION-THEORETIC ZERO-LEAK IFF]**
`I(S; O) = 0` holds **IFF** the timing bucket law `W s` equals the marginal law for every secret
`s` with positive prior weight (`0 < π s`), bridging Shannon MI to `zero_timing_leak_iff_equal_law`. -/
theorem mi_eq_zero_iff_indep {π : S → ℝ} {W : S → B → ℝ}
    (hπ : IsProb π) (hW : ∀ s, IsProb (W s)) :
    mutualInfo π W = 0 ↔ ∀ s b, 0 < π s → W s b = bucketMarginal π W b := by
  rw [mutualInfo_eq_sum_deficit hπ hW]
  constructor
  · intro hzero s b hπpos
    have houter : ∀ s' ∈ (Finset.univ : Finset S), ∑ b' : B, miDeficit π W s' b' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s' _ =>
        Finset.sum_nonneg fun b' _ => miDeficit_nonneg hπ hW s' b').mp hzero
    have hinner : ∀ b' ∈ (Finset.univ : Finset B), miDeficit π W s b' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => miDeficit_nonneg hπ hW s b').mp
        (houter s (Finset.mem_univ s))
    have hdef0 : miDeficit π W s b = 0 := hinner b (Finset.mem_univ b)
    unfold miDeficit at hdef0
    have hfac : W s b * Real.log (W s b) - W s b * Real.log (bucketMarginal π W b) -
        (W s b - bucketMarginal π W b) = 0 :=
      (mul_eq_zero.mp hdef0).resolve_left (ne_of_gt hπpos)
    rcases eq_or_lt_of_le ((hW s).1 b) with hW0 | hWpos
    · rw [← hW0] at hfac ⊢
      linarith
    · have hMge : π s * W s b ≤ bucketMarginal π W b :=
        Finset.single_le_sum (fun s' _ => mul_nonneg (hπ.1 s') ((hW s').1 b)) (Finset.mem_univ s)
      have hMpos : 0 < bucketMarginal π W b := lt_of_lt_of_le (mul_pos hπpos hWpos) hMge
      by_contra hne
      have hr_ne : bucketMarginal π W b / W s b ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq (ne_of_gt hWpos)).mp h1).symm
      have hlt := log_lt_sub_one_pos_ne (div_pos hMpos hWpos) hr_ne
      have hmul := mul_lt_mul_of_pos_left hlt hWpos
      rw [Real.log_div (ne_of_gt hMpos) (ne_of_gt hWpos),
          mul_sub, mul_sub, mul_div_cancel₀ _ (ne_of_gt hWpos), mul_one] at hmul
      linarith
  · intro hindep
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun b _ => ?_
    unfold miDeficit
    rcases eq_or_lt_of_le (hπ.1 s) with hπ0 | hπpos
    · rw [← hπ0]; simp
    · rw [hindep s b hπpos]; ring

/-- Single-bucket constant pacing (`|B| = 1`) leaks strictly `0` nats (`0` bits) of MI. -/
theorem single_bucket_mi_zero [Nonempty B] (hCard : Fintype.card B = 1)
    {π : S → ℝ} {W : S → B → ℝ} (hπ : IsProb π) (hW : ∀ s, IsProb (W s)) :
    mutualInfo π W = 0 := by
  have hlo := mi_nonneg hπ hW
  have hhi := mi_le_log_buckets hπ hW
  rw [hCard] at hhi
  simp only [Nat.cast_one, Real.log_one] at hhi
  linarith

/-- **[SHARPNESS (`Upper == Lower`) OF `mi_le_log_buckets`]**
A uniform secret mapped bijectively onto `|B|` distinct observable timing buckets attains
`mutualInfo = log |B|` exactly. -/
theorem uniform_bijection_mi_exact [Nonempty B] [DecidableEq B] :
    let π : B → ℝ := fun _ => 1 / (Fintype.card B : ℝ)
    let W : B → B → ℝ := fun s b => if b = s then 1 else 0
    IsProb π ∧ (∀ s, IsProb (W s)) ∧ mutualInfo π W = Real.log (Fintype.card B : ℝ) := by
  intro π W
  have hcard_pos : (0 : ℝ) < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hcard_ne : (Fintype.card B : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hπ : IsProb π := by
    refine ⟨fun _ => by dsimp [π]; positivity, ?_⟩
    simp only [π, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
    exact div_self hcard_ne
  have hW : ∀ s, IsProb (W s) := fun s =>
    ⟨fun b => by dsimp [W]; split_ifs <;> norm_num, by simp [W]⟩
  refine ⟨hπ, hW, ?_⟩
  have hM : ∀ b : B, bucketMarginal π W b = 1 / (Fintype.card B : ℝ) := fun b => by
    unfold bucketMarginal
    simp [π, W]
  have hCond : condEntropy π W = 0 := by
    unfold condEntropy
    have h0 : ∀ s : B, ∑ b : B, W s b * Real.log (W s b) = 0 := fun s => by
      refine Finset.sum_eq_zero fun b _ => ?_
      dsimp [W]
      split_ifs <;> simp
    simp [h0]
  have hEnt : shannonEntropy (bucketMarginal π W) = Real.log (Fintype.card B : ℝ) := by
    unfold shannonEntropy
    simp_rw [hM, one_div, Real.log_inv]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hinv : (Fintype.card B : ℝ) * ((Fintype.card B : ℝ)⁻¹ * -Real.log (Fintype.card B : ℝ)) =
        -Real.log (Fintype.card B : ℝ) := by
      rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]
    rw [hinv, neg_neg]
  unfold mutualInfo
  rw [hEnt, hCond, sub_zero]

end MutualInformation

/-! ## §5 Smooth Randomized Pacing Frontier & Speculative TV Ceiling -/

section RandomizedFrontierAndSpecTV

variable {Y C T : Type*} [Fintype Y] [Fintype C] [Fintype T]

/-- **[RANDOMIZED PACING DP COMPOSITION]**
Pointwise timing likelihood ratio `γt` composes multiplicatively with `(γs, δs)`-DP snapshots
and hiding 37B frames into exact `(γs * γt, δs)`-DP on the full `(snapshot, wire, timing)`
transcript (without inflating `δs` by `γt`!). -/
theorem randomized_pacing_dp_compose
    {P Q : Y → ℝ} {F : C → ℝ} {L0 L1 : T → ℝ}
    (hQ : ∀ y, 0 ≤ Q y) (hF : IsProb F) (hL0 : IsProb L0)
    {γs δs γt : ℝ} (hγs : 0 ≤ γs)
    (hSnap : DPev γs δs P Q) (hLat : ∀ t, L0 t ≤ γt * L1 t) :
    DPev (γs * γt) δs (timedLaw P F L0) (timedLaw Q F L1) := by
  intro E
  rw [timedLaw_mass, timedLaw_mass]
  have h1 :
      ∑ c : C, ∑ t : T, F c * L0 t * mass P (fun y => E (y, c, t)) ≤
      ∑ c : C, ∑ t : T, F c * L0 t * (γs * mass Q (fun y => E (y, c, t)) + δs) := by
    refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun t _ => ?_
    exact mul_le_mul_of_nonneg_left (hSnap _) (mul_nonneg (hF.1 c) (hL0.1 t))
  have hsplit :
      ∑ c : C, ∑ t : T, F c * L0 t * (γs * mass Q (fun y => E (y, c, t)) + δs) =
      (∑ c : C, ∑ t : T, γs * (F c * L0 t * mass Q (fun y => E (y, c, t)))) + δs := by
    have hrew :
        ∑ c : C, ∑ t : T, F c * L0 t * (γs * mass Q (fun y => E (y, c, t)) + δs) =
        (∑ c : C, ∑ t : T, γs * (F c * L0 t * mass Q (fun y => E (y, c, t)))) +
        (∑ c : C, ∑ t : T, F c * L0 t * δs) := by
      calc ∑ c : C, ∑ t : T, F c * L0 t * (γs * mass Q (fun y => E (y, c, t)) + δs)
          = ∑ c : C, ∑ t : T,
              (γs * (F c * L0 t * mass Q (fun y => E (y, c, t))) + F c * L0 t * δs) := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
        _ = (∑ c : C, ∑ t : T, γs * (F c * L0 t * mass Q (fun y => E (y, c, t)))) +
            (∑ c : C, ∑ t : T, F c * L0 t * δs) := by
              simp_rw [Finset.sum_add_distrib]
    rw [hrew]
    congr 1
    calc ∑ c : C, ∑ t : T, F c * L0 t * δs
        = ∑ c : C, (F c * δs) * ∑ t : T, L0 t := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ c : C, F c * δs := by simp [hL0.2]
      _ = (∑ c : C, F c) * δs := by rw [← Finset.sum_mul]
      _ = δs := by rw [hF.2, one_mul]
  have h2 :
      ∑ c : C, ∑ t : T, γs * (F c * L0 t * mass Q (fun y => E (y, c, t))) ≤
      γs * γt * ∑ c : C, ∑ t : T, F c * L1 t * mass Q (fun y => E (y, c, t)) := by
    calc ∑ c : C, ∑ t : T, γs * (F c * L0 t * mass Q (fun y => E (y, c, t)))
        ≤ ∑ c : C, ∑ t : T, γs * γt * (F c * L1 t * mass Q (fun y => E (y, c, t))) := by
            refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun t _ => ?_
            have hMQ : 0 ≤ mass Q (fun y => E (y, c, t)) := mass_nonneg hQ _
            have hcoef : 0 ≤ γs * F c * mass Q (fun y => E (y, c, t)) :=
              mul_nonneg (mul_nonneg hγs (hF.1 c)) hMQ
            have hstep := mul_le_mul_of_nonneg_left (hLat t) hcoef
            linarith
      _ = γs * γt * ∑ c : C, ∑ t : T, F c * L1 t * mass Q (fun y => E (y, c, t)) := by
            simp_rw [← Finset.mul_sum]
  linarith

/-- **[SHARP RANDOMIZED PACING FRONTIER (`Upper == Lower`)]**
Symmetric 2-point randomized delay `specLaw p` vs `specLaw (1 - p)` (`1/2 ≤ p < 1`) attains
exact pointwise timing ratio `γt = p / (1 - p)`, exact wire `AUROC = p`, and hits the tight
generic `(ε, 0)`-DP AUROC ceiling `1 - 1 / (1 + γt) = p`. -/
theorem randomized_delay_exact_frontier (p : ℝ) (hp1 : 1 / 2 ≤ p) (hp2 : p < 1) :
    let γt := p / (1 - p)
    (∀ t : Fin 2, specLaw p t ≤ γt * specLaw (1 - p) t) ∧
    auc (specLaw p) (specLaw (1 - p)) ![1, 0] = p ∧
    1 - 1 / (1 + γt) = p := by
  intro γt
  have h1mp : 0 < 1 - p := by linarith
  have hne : 1 - p ≠ 0 := ne_of_gt h1mp
  refine ⟨?_, ?_, ?_⟩
  · intro t
    fin_cases t
    · simp only [specLaw, γt, Fin.zero_eta, Matrix.cons_val_zero]
      have hmul : p / (1 - p) * (1 - p) = p := div_mul_cancel₀ p hne
      linarith
    · simp only [specLaw, γt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hsub : 1 - (1 - p) = p := by ring
      rw [hsub, div_mul_eq_mul_div, le_div_iff₀ h1mp]
      nlinarith
  · rw [spec_decode_acceptance_auroc_exact]
    ring
  · have h1p : 1 + γt = 1 / (1 - p) := by
      dsimp only [γt]
      have : 1 + p / (1 - p) = ((1 - p) + p) / (1 - p) := by
        rw [add_div, div_self hne]
      rw [this]; ring
    rw [h1p, one_div_one_div]
    ring

/-- Sharpness converse of `randomized_delay_exact_frontier`: no ratio `γ < p / (1 - p)` satisfies
`(γ, 0)`-DP between `specLaw p` and `specLaw (1 - p)`. -/
theorem randomized_delay_ratio_sharp (p γ : ℝ) (hp2 : p < 1) (hγ : γ < p / (1 - p)) :
    ¬ DPev γ 0 (specLaw p) (specLaw (1 - p)) := by
  intro hdp
  have h1mp : 0 < 1 - p := by linarith
  have hm := hdp (fun t => decide (t = 0))
  have h0 : mass (specLaw p) (fun t => decide (t = 0)) = p := by
    simp [mass, specLaw]
  have h1 : mass (specLaw (1 - p)) (fun t => decide (t = 0)) = 1 - p := by
    simp [mass, specLaw]
  rw [h0, h1, add_zero] at hm
  have hmul : γ * (1 - p) < p := (lt_div_iff₀ h1mp).mp hγ
  linarith

/-- **[CAUSAL APPROXIMATE-DP EARLY-RELEASE PACER (`(1, δ)`-DP)]**
When world `0` (hit) has service time `tHit` and world `1` (miss) has `tMiss > tHit`, releasing a
hit early at `tHit` with probability `δ ∈ [0, 1]` and padding to `tMiss` otherwise (`L0 = specLaw δ`,
`L1 = specLaw 0`) is 100% causal in both worlds, satisfies symmetric `(1, δ)`-DP in both directions,
achieves exact `AUROC = 1/2 + δ/2`, and saves expected latency `δ * (tMiss - tHit)` below `tMiss`. -/
theorem causal_approx_dp_early_release (tHit tMiss δ : ℝ) (hOrd : tHit ≤ tMiss)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let timeOf : Fin 2 → ℝ := ![tHit, tMiss]
    let L0 : Fin 2 → ℝ := specLaw δ
    let L1 : Fin 2 → ℝ := specLaw 0
    IsProb L0 ∧
    IsProb L1 ∧
    CausalLaw tHit timeOf L0 ∧
    CausalLaw tMiss timeOf L1 ∧
    DPev 1 δ L0 L1 ∧
    DPev 1 δ L1 L0 ∧
    auc L0 L1 ![1, 0] = 1 / 2 + δ / 2 ∧
    expectedLatency timeOf L0 = tMiss - δ * (tMiss - tHit) := by
  intro timeOf L0 L1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t => ?_, ?_⟩
    · fin_cases t <;> simp [L0, specLaw] <;> linarith
    · simp [L0, specLaw, Fin.sum_univ_two]
  · refine ⟨fun t => ?_, ?_⟩
    · fin_cases t <;> norm_num [L1, specLaw]
    · simp [L1, specLaw, Fin.sum_univ_two]
  · intro t _
    fin_cases t <;> simp [timeOf, hOrd]
  · intro t ht
    fin_cases t
    · simp [L1, specLaw] at ht
    · simp [timeOf]
  · intro E
    unfold mass
    simp only [Fin.sum_univ_two, L0, L1, specLaw, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, one_mul]
    cases E 0 <;> cases E 1 <;> simp <;> linarith
  · intro E
    unfold mass
    simp only [Fin.sum_univ_two, L0, L1, specLaw, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, one_mul]
    cases E 0 <;> cases E 1 <;> simp <;> linarith
  · rw [spec_decode_acceptance_auroc_exact]
    ring
  · unfold expectedLatency
    simp only [Fin.sum_univ_two, L0, specLaw, timeOf, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **[SPECULATIVE TV-TO-ACCEPTANCE LEAKAGE CEILING]**
Under Leviathan/Chen rejection sampling (`α = 1 - TV(p_target, q_draft)`), if activating a hidden
Jubilee skill shifts the target distribution by at most `tvShift` (`tvTarget ≤ tvBase + tvShift`),
the 1-step speculative wire AUROC is strictly bounded by `1/2 + tvShift / 2`. -/
theorem spec_drop_bounded_by_tv (tvBase tvTarget tvShift : ℝ)
    (hTri : tvTarget ≤ tvBase + tvShift) :
    auc (specLaw (1 - tvBase)) (specLaw (1 - tvTarget)) ![1, 0] ≤ 1 / 2 + tvShift / 2 := by
  rw [spec_decode_acceptance_auroc_exact]
  linarith

/-- Two-sided speculative TV ceiling: whether the hidden skill lowers OR raises draft acceptance by
at most `tvShift`, `|AUROC - 1/2| ≤ tvShift / 2`. -/
theorem spec_auroc_abs_bounded_by_tv (tvBase tvTarget tvShift : ℝ)
    (hAbs : |tvTarget - tvBase| ≤ tvShift) :
    |auc (specLaw (1 - tvBase)) (specLaw (1 - tvTarget)) ![1, 0] - 1 / 2| ≤ tvShift / 2 := by
  rw [spec_decode_acceptance_auroc_exact]
  have hrew : 1 / 2 + (1 - tvBase - (1 - tvTarget)) / 2 - 1 / 2 = (tvTarget - tvBase) / 2 := by ring
  rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Analytic Lemma-C+ TV bound `tanh(w_cert / 4)` lies strictly in `[0, 1)` for `w_cert ≥ 0`. -/
theorem lemma_c_tv_bound_range {wCert : ℝ} (hw : 0 ≤ wCert) :
    0 ≤ lemmaCTVBound wCert ∧ lemmaCTVBound wCert < 1 := by
  unfold lemmaCTVBound
  have hexp_ge : 1 ≤ Real.exp (wCert / 2) := Real.one_le_exp (by linarith)
  have hden : 0 < Real.exp (wCert / 2) + 1 := by linarith
  refine ⟨div_nonneg (by linarith) (le_of_lt hden), ?_⟩
  rw [div_lt_one hden]
  linarith

/-- **[LEMMA-C+ ANALYTIC SPECULATIVE CEILING]**
Connecting Jubilee's certified logit-shift radius `wCert ≥ 0` (`TV ≤ tanh(wCert / 4)`) directly
to speculative wire leakage: `AUROC ≤ 1/2 + lemmaCTVBound wCert / 2 < 1`. -/
theorem spec_auroc_le_lemma_c_ceiling {tvBase tvTarget wCert : ℝ} (hw : 0 ≤ wCert)
    (hTri : tvTarget ≤ tvBase + lemmaCTVBound wCert) :
    auc (specLaw (1 - tvBase)) (specLaw (1 - tvTarget)) ![1, 0] ≤
      1 / 2 + lemmaCTVBound wCert / 2 ∧
    auc (specLaw (1 - tvBase)) (specLaw (1 - tvTarget)) ![1, 0] < 1 := by
  have hbd := spec_drop_bounded_by_tv tvBase tvTarget (lemmaCTVBound wCert) hTri
  have hlt1 := (lemma_c_tv_bound_range hw).2
  exact ⟨hbd, by linarith⟩

end RandomizedFrontierAndSpecTV

/-! ## §6 Concrete Nontrivial Realizability Witnesses (≥ 2 per Constructive Fix) -/

section Witnesses

def baseSnapP : Fin 2 → ℝ := ![3 / 4, 1 / 4]
def baseSnapQ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
def unifFrame : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem baseSnapP_prob : IsProb baseSnapP :=
  ⟨fun a => by fin_cases a <;> norm_num [baseSnapP], by norm_num [baseSnapP, Fin.sum_univ_two]⟩

theorem baseSnapQ_prob : IsProb baseSnapQ :=
  ⟨fun a => by fin_cases a <;> norm_num [baseSnapQ], by norm_num [baseSnapQ, Fin.sum_univ_two]⟩

theorem unifFrame_prob : IsProb unifFrame :=
  ⟨fun a => by fin_cases a <;> norm_num [unifFrame], by norm_num [unifFrame, Fin.sum_univ_two]⟩

/-- **[WITNESS 1A — Fix 1 (Partitioned GPU-LRU Non-Interference)]**
Tenant 0 loads `(10, 40)` under quota `100`. Tenant 1 loads `(99, 80)`, then `(100, 80)`
(evicting its own `99`!), then excises `100`. Tenant 0's cache stays strictly `[(10, 40)]` and
cluster VRAM across `2` tenants stays bounded `≤ 200`. -/
theorem witness_part_lru_isolation_1 :
    let quota : Nat → Nat := fun _ => 100
    let st0 : Nat → List (Nat × Nat) := partStep quota (fun _ => []) (.load 0 10 40)
    let opsOther : List PartOp := [.load 1 99 80, .load 1 100 80, .excise 1 100]
    partRun quota st0 opsOther 0 = [(10, 40)] ∧
    (∑ u : Fin 2, listBytes (partRun quota st0 opsOther u.val)) ≤ ∑ u : Fin 2, quota u.val := by
  intro quota st0 opsOther
  have hst0 : ∀ u, listBytes (st0 u) ≤ quota u :=
    partStep_vram_bounded quota (fun _ => []) (.load 0 10 40) (fun _ => by simp [listBytes])
  refine ⟨?_, (partitioned_lru_vram_bounded 2 quota st0 opsOther hst0).2⟩
  have hni : partRun quota st0 opsOther 0 = st0 0 :=
    partitioned_lru_noninterference quota st0 opsOther 0 (by
      intro op hop
      simp [opsOther] at hop
      rcases hop with rfl | rfl | rfl <;> decide)
  rw [hni]
  decide

/-- **[WITNESS 1B — Fix 1 (Partitioned GPU-LRU Excision Erasure)]**
Tenant 0 loads `(10, 40)` and `(11, 50)`, Tenant 1 loads `(20, 60)`, then Tenant 0 excises `10`:
skill `10` is strictly absent from Tenant 0 (`Hot == Cold`), `11` remains resident, and Tenant 1's
resident skill `(20, 60)` is completely untouched. -/
theorem witness_part_lru_excise_2 :
    let quota : Nat → Nat := fun _ => 100
    let st1 := partRun quota (fun _ => []) [.load 0 10 40, .load 0 11 50, .load 1 20 60]
    let st2 := partStep quota st1 (.excise 0 10)
    (∀ p ∈ st2 0, p.1 ≠ 10) ∧ st2 0 = [(11, 50)] ∧ st2 1 = [(20, 60)] := by
  intro quota st1 st2
  refine ⟨partitioned_lru_excise_erases quota st1 0 10, by decide, by decide⟩

/-- **[WITNESS 2A — Fix 2 (Constant-Time Pacing DP Equivalence & Causal Floor)]**
On `40 µs` hit vs `2700 µs` miss with `(3, 0)`-DP snapshots `(baseSnapP, baseSnapQ)` and uniform
37B wire `unifFrame`: unpaced LRU yields `AUROC = 1` and breaks `(100, 1/2)`-DP, whereas constant
pacing at `2700 µs` restores exact `AUROC = 1/2`, exact `(3, 0)`-DP (matching snapshot DP), and
hits the causal expected-latency floor `2700` sharply. -/
theorem witness_paced_lru_dp_and_floor_1 :
    let timeOf : Fin 2 → ℝ := ![40, 2700]
    let Lhit  : Fin 2 → ℝ := fun t => if t = 0 then 1 else 0
    let Lmiss : Fin 2 → ℝ := fun t => if t = 1 then 1 else 0
    ¬ DPev 100 (1 / 2) (timedLaw baseSnapP unifFrame Lhit) (timedLaw baseSnapP unifFrame Lmiss) ∧
    auc (timedLaw baseSnapP unifFrame Lhit) (timedLaw baseSnapP unifFrame Lmiss)
      (fun x => if x.2.2 = 0 then 1 else 0) = 1 ∧
    auc (timedLaw baseSnapP unifFrame Lmiss) (timedLaw baseSnapP unifFrame Lmiss)
      (fun x => if x.2.2 = 0 then 1 else 0) = 1 / 2 ∧
    DPev 3 0 (timedLaw baseSnapP unifFrame Lmiss) (timedLaw baseSnapQ unifFrame Lmiss) ∧
    expectedLatency timeOf Lmiss = 2700 := by
  intro timeOf Lhit Lmiss
  have hBreak := shared_lru_timing_breaks_hiding baseSnapP_prob unifFrame_prob
    (tHit := (0 : Fin 2)) (tMiss := 1) (by decide) (γ := 100) (δ := 1 / 2) (by norm_num)
  have hLm : IsProb Lmiss :=
    ⟨fun t => by dsimp [Lmiss]; split_ifs <;> norm_num, by simp [Lmiss]⟩
  have hSnap3 : DPev 3 0 baseSnapP baseSnapQ :=
    dp_of_pointwise (fun a => by fin_cases a <;> simp [baseSnapP, baseSnapQ] <;> norm_num) le_rfl
  have hFloor := (causal_zero_leak_floor_exact timeOf 40 2700).2 1
    (by simp [timeOf]; norm_num)
  refine ⟨hBreak.1, hBreak.2,
    paced_timing_auc_half baseSnapP_prob.2 unifFrame_prob.2 hLm.2 _,
    (paced_timing_dp_iff_snapshot_dp unifFrame_prob hLm 3 0 baseSnapP baseSnapQ).mpr hSnap3, ?_⟩
  have hmax : max (40 : ℝ) 2700 = 2700 := by norm_num
  simpa [Lmiss, hmax] using hFloor.2.2.2

/-- **[WITNESS 2B — Fix 2 (Speculative Cadence Stream Break vs Constant-Cadence Fix)]**
For a 12-token stream at `30 ms/step`: acceptance length `4` takes `3` steps (`90 ms`) vs length `1`
taking `12` steps (`360 ms`), breaking `(50, 1/2)`-DP with `AUROC = 1`; constant-cadence pacing
at `360 ms` restores exact `AUROC = 1/2` and `(1, 0)`-DP. -/
theorem witness_paced_spec_cadence_2 :
    specSteps 4 12 = 3 ∧ specSteps 1 12 = 12 ∧
    specStreamTime 30 4 12 = 90 ∧ specStreamTime 30 1 12 = 360 ∧
    (let t0 : Fin 400 := ⟨90, by decide⟩
     let t1 : Fin 400 := ⟨360, by decide⟩
     let L0 : Fin 400 → ℝ := fun t => if t = t0 then 1 else 0
     let L1 : Fin 400 → ℝ := fun t => if t = t1 then 1 else 0
     ¬ DPev 50 (1 / 2) (timedLaw baseSnapP unifFrame L0) (timedLaw baseSnapP unifFrame L1) ∧
     auc (timedLaw baseSnapP unifFrame L0) (timedLaw baseSnapP unifFrame L1)
       (fun x => if x.2.2 = t0 then 1 else 0) = 1 ∧
     auc (timedLaw baseSnapP unifFrame L1) (timedLaw baseSnapP unifFrame L1)
       (fun x => if x.2.2 = t0 then 1 else 0) = 1 / 2) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro t0 t1 L0 L1
  have hBreak := spec_cadence_stream_breaks_hiding baseSnapP_prob unifFrame_prob
    (stepMs := 30) (a0 := 4) (a1 := 1) (nTok := 12) (B := 400)
    (by decide) (by decide) (by decide) (by decide) (γ := 50) (δ := 1 / 2) (by norm_num)
  have hL1 : ∑ t : Fin 400, L1 t = 1 := by simp [L1]
  exact ⟨hBreak.1, hBreak.2, paced_timing_auc_half baseSnapP_prob.2 unifFrame_prob.2 hL1 _⟩

/-- **[WITNESS 3A — Fix 3 (Bucketed Timing MI Capacity: Single Bucket = 0 Bits)]**
Under `B = Fin 1` (single constant-time pacing bucket), mutual information vanishes identically
for every secret prior `π` and every channel `W`. -/
theorem witness_mi_single_bucket_zero_1 :
    let W : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
    mutualInfo baseSnapP W = 0 ∧ mutualInfoBits baseSnapP W = 0 := by
  intro W
  have hW : ∀ s : Fin 2, IsProb (W s) := fun _ =>
    ⟨fun _ => by norm_num [W], by simp [W]⟩
  have h0 : mutualInfo baseSnapP W = 0 :=
    single_bucket_mi_zero (B := Fin 1) (by simp) baseSnapP_prob hW
  exact ⟨h0, by simp [mutualInfoBits, h0]⟩

/-- **[WITNESS 3B — Fix 3 (Bucketed Timing MI Sharpness at `B = 2` and `B = 4`)]**
Uniform bijective timing buckets attain the `mi_le_log_buckets` ceiling sharply: `log 2` nats
(`1` bit) for `2` buckets and `log 4` nats (`2` bits) for `4` buckets. -/
theorem witness_mi_two_and_four_buckets_sharp_2 :
    mutualInfo (fun _ : Fin 2 => (1 : ℝ) / 2) (fun s b : Fin 2 => if b = s then 1 else 0) =
      Real.log 2 ∧
    mutualInfoBits (fun _ : Fin 2 => (1 : ℝ) / 2) (fun s b : Fin 2 => if b = s then 1 else 0) =
      1 ∧
    mutualInfo (fun _ : Fin 4 => (1 : ℝ) / 4) (fun s b : Fin 4 => if b = s then 1 else 0) =
      Real.log 4 := by
  have h2 := (uniform_bijection_mi_exact (B := Fin 2)).2.2
  have h4 := (uniform_bijection_mi_exact (B := Fin 4)).2.2
  have h2' : mutualInfo (fun _ : Fin 2 => (1 : ℝ) / 2)
      (fun s b : Fin 2 => if b = s then 1 else 0) = Real.log 2 := by
    simpa using h2
  have h4' : mutualInfo (fun _ : Fin 4 => (1 : ℝ) / 4)
      (fun s b : Fin 4 => if b = s then 1 else 0) = Real.log 4 := by
    simpa using h4
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  exact ⟨h2', by unfold mutualInfoBits; rw [h2', div_self hlog2_ne], h4'⟩

/-- **[WITNESS 4A — Fix 4 (Smooth Randomized Pacing Frontier at `p = 3/4`)]**
At `p = 3/4`, randomized pacing hits exact `γt = 3`, exact `AUROC = 3/4 = 1 - 1 / (1 + 3)`,
fails at `γ = 2` (sharp), and composes with `(3, 0)`-DP snapshots `(baseSnapP, baseSnapQ)` into
exact `(9, 0)`-DP on the full `(snapshot, wire, timing)` transcript. -/
theorem witness_randomized_frontier_p34_1 :
    let L0 := specLaw (3 / 4 : ℝ)
    let L1 := specLaw (1 / 4 : ℝ)
    auc L0 L1 ![1, 0] = 3 / 4 ∧
    ¬ DPev 2 0 L0 L1 ∧
    DPev 9 0 (timedLaw baseSnapP unifFrame L0) (timedLaw baseSnapQ unifFrame L1) := by
  intro L0 L1
  have hfr := randomized_delay_exact_frontier (3 / 4 : ℝ) (by norm_num) (by norm_num)
  have h14 : (1 - 3 / 4 : ℝ) = 1 / 4 := by norm_num
  have hγ : (3 / 4 : ℝ) / (1 - 3 / 4) = 3 := by norm_num
  have hSnap3 : DPev 3 0 baseSnapP baseSnapQ :=
    dp_of_pointwise (fun a => by fin_cases a <;> simp [baseSnapP, baseSnapQ] <;> norm_num) le_rfl
  have hL0prob : IsProb L0 :=
    ⟨fun t => by fin_cases t <;> norm_num [L0, specLaw], by norm_num [L0, specLaw, Fin.sum_univ_two]⟩
  refine ⟨by simpa [L0, L1, h14] using hfr.2.1, ?_, ?_⟩
  · have hsh := randomized_delay_ratio_sharp (3 / 4 : ℝ) 2 (by norm_num) (by norm_num)
    simpa [L0, L1, h14] using hsh
  · have hLat : ∀ t : Fin 2, L0 t ≤ 3 * L1 t := fun t => by
      have := hfr.1 t
      simpa [L0, L1, h14, hγ] using this
    have hcomp := randomized_pacing_dp_compose baseSnapQ_prob.1 unifFrame_prob hL0prob
      (γs := 3) (δs := 0) (γt := 3) (by norm_num) hSnap3 hLat
    norm_num at hcomp
    exact hcomp

/-- **[WITNESS 4B — Fix 4 (Frontier at `p = 2/3` & Causal `(1, 1/4)`-DP Early Release)]**
At `p = 2/3`, exact `γt = 2` and `AUROC = 2/3 = 1 - 1 / (1 + 2)`. Independently, the 100% causal
`(1, 1/4)`-DP early-release pacer on `(40 µs, 2700 µs)` achieves exact `AUROC = 5/8` and reduces
expected hit latency from `2700 µs` to `2035 µs` (saving `665 µs`). -/
theorem witness_randomized_frontier_p23_and_causal_delta_2 :
    auc (specLaw (2 / 3 : ℝ)) (specLaw (1 / 3 : ℝ)) ![1, 0] = 2 / 3 ∧
    (let timeOf : Fin 2 → ℝ := ![40, 2700]
     DPev 1 (1 / 4) (specLaw (1 / 4 : ℝ)) (specLaw 0) ∧
     auc (specLaw (1 / 4 : ℝ)) (specLaw 0) ![1, 0] = 5 / 8 ∧
     expectedLatency timeOf (specLaw (1 / 4 : ℝ)) = 2035) := by
  have hfr := randomized_delay_exact_frontier (2 / 3 : ℝ) (by norm_num) (by norm_num)
  have h13 : (1 - 2 / 3 : ℝ) = 1 / 3 := by norm_num
  refine ⟨by simpa [h13] using hfr.2.1, ?_⟩
  intro timeOf
  obtain ⟨_, _, _, _, hdp, _, hauc, hexp⟩ :=
    causal_approx_dp_early_release 40 2700 (1 / 4 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hdp, ?_, ?_⟩
  · linarith
  · simpa [timeOf] using by linarith

/-- **[WITNESS 5A — Fix 5 (Speculative Acceptance TV Ceiling — Tight Equality)]**
With base draft acceptance `α0 = 4/5` (`tvBase = 1/5`) and hidden-skill target acceptance `α1 = 1/2`
(`tvTarget = 1/2`, `tvShift = 3/10`), unpaced wire `AUROC = 13/20 = 0.65 > 1/2`, hitting the
`spec_drop_bounded_by_tv` ceiling `1/2 + (3/10)/2 = 13/20` tightly. -/
theorem witness_spec_tv_ceiling_tight_1 :
    auc (specLaw (4 / 5 : ℝ)) (specLaw (1 / 2 : ℝ)) ![1, 0] = 13 / 20 ∧
    (1 / 2 : ℝ) < auc (specLaw (4 / 5 : ℝ)) (specLaw (1 / 2 : ℝ)) ![1, 0] ∧
    auc (specLaw (1 - 1 / 5 : ℝ)) (specLaw (1 - 1 / 2 : ℝ)) ![1, 0] ≤ 1 / 2 + (3 / 10 : ℝ) / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [spec_decode_acceptance_auroc_exact]; norm_num
  · exact spec_decode_auroc_gt_half (by norm_num)
  · exact spec_drop_bounded_by_tv (1 / 5) (1 / 2) (3 / 10) (by norm_num)

/-- **[WITNESS 5B — Fix 5 (Small Certified Skill & Zero-Radius Lemma-C+ Collapse)]**
For a small certified shift (`tvBase = 1/10`, `tvTarget = 3/20`, `tvShift = 1/20`), wire AUROC is
bounded at `21/40 = 0.525`; at zero certified radius `wCert = 0`, `lemmaCTVBound 0 = 0` collapses
the speculative AUROC ceiling strictly to `≤ 1/2`. -/
theorem witness_spec_tv_small_skill_and_lemma_c_2 :
    auc (specLaw (1 - 1 / 10 : ℝ)) (specLaw (1 - 3 / 20 : ℝ)) ![1, 0] = 21 / 40 ∧
    |auc (specLaw (1 - 1 / 10 : ℝ)) (specLaw (1 - 3 / 20 : ℝ)) ![1, 0] - 1 / 2| ≤ (1 / 20 : ℝ) / 2 ∧
    lemmaCTVBound 0 = 0 ∧
    auc (specLaw (1 - 1 / 5 : ℝ)) (specLaw (1 - 1 / 5 : ℝ)) ![1, 0] ≤
      1 / 2 + lemmaCTVBound 0 / 2 := by
  have h0 : lemmaCTVBound 0 = 0 := by simp [lemmaCTVBound]
  refine ⟨?_, ?_, h0, ?_⟩
  · rw [spec_decode_acceptance_auroc_exact]; norm_num
  · exact spec_auroc_abs_bounded_by_tv (1 / 10) (3 / 20) (1 / 20) (by norm_num)
  · exact (spec_auroc_le_lemma_c_ceiling (tvBase := 1 / 5) (tvTarget := 1 / 5) (wCert := 0)
      le_rfl (by rw [h0]; norm_num)).1

end Witnesses

end V9M32

end

/-! ## Axiom Audit -/

#print axioms V9M32.shared_lru_prime_probe_evicts
#print axioms V9M32.deterministic_timing_oracle_exact
#print axioms V9M32.shared_lru_timing_breaks_hiding
#print axioms V9M32.spec_decode_acceptance_auroc_exact
#print axioms V9M32.spec_decode_auroc_gt_half
#print axioms V9M32.spec_cadence_stream_breaks_hiding
#print axioms V9M32.partitioned_lru_vram_bounded
#print axioms V9M32.partitioned_lru_noninterference
#print axioms V9M32.partitioned_lru_excise_erases
#print axioms V9M32.paced_timing_dp_iff_snapshot_dp
#print axioms V9M32.zero_timing_leak_iff_equal_law
#print axioms V9M32.paced_timing_auc_half
#print axioms V9M32.causal_zero_leak_floor_exact
#print axioms V9M32.causal_pure_dp_forces_worst_case_floor
#print axioms V9M32.causal_early_release_delta_lower_bound
#print axioms V9M32.shannon_entropy_nonneg
#print axioms V9M32.shannon_entropy_le_log_card
#print axioms V9M32.mi_nonneg
#print axioms V9M32.mi_le_log_buckets
#print axioms V9M32.mi_bits_le_log2_buckets
#print axioms V9M32.mi_eq_zero_iff_indep
#print axioms V9M32.single_bucket_mi_zero
#print axioms V9M32.uniform_bijection_mi_exact
#print axioms V9M32.randomized_pacing_dp_compose
#print axioms V9M32.randomized_delay_exact_frontier
#print axioms V9M32.randomized_delay_ratio_sharp
#print axioms V9M32.causal_approx_dp_early_release
#print axioms V9M32.spec_drop_bounded_by_tv
#print axioms V9M32.spec_auroc_abs_bounded_by_tv
#print axioms V9M32.lemma_c_tv_bound_range
#print axioms V9M32.spec_auroc_le_lemma_c_ceiling
#print axioms V9M32.witness_part_lru_isolation_1
#print axioms V9M32.witness_part_lru_excise_2
#print axioms V9M32.witness_paced_lru_dp_and_floor_1
#print axioms V9M32.witness_paced_spec_cadence_2
#print axioms V9M32.witness_mi_single_bucket_zero_1
#print axioms V9M32.witness_mi_two_and_four_buckets_sharp_2
#print axioms V9M32.witness_randomized_frontier_p34_1
#print axioms V9M32.witness_randomized_frontier_p23_and_causal_delta_2
#print axioms V9M32.witness_spec_tv_ceiling_tight_1
#print axioms V9M32.witness_spec_tv_small_skill_and_lemma_c_2
