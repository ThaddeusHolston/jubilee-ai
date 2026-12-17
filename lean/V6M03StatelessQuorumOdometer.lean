/-!
# V6-M03 — Stateless Quorum Graduation & Adaptive Hard-Stop RDP Odometer (Wall 1, Stage 2)

Pure `Init` (no Mathlib, no Jubilee import). Standard axioms only.

Builds on the Wall 1 Stage-1 scouts (`V6C01W1` Part B, `HorizonA01.no_pivotal_promotion`) and the
Wall 5 scout's skip-filter (`V6C05.filt`) without restating any of their lemmas:

* **Part A — Classification (main theorem).** For *every* graduation protocol
  (arbitrary state type, step function and epoch-stack view):
  exact `Hot == Cold` across **all** enroll/excise sequences (against cold replay in **every**
  order of the live deposits) **iff** the epoch stack is a stateless, permutation-invariant
  function of the live deposit multiset (`hotEqCold_iff_stateless`).
* **Part B — Ratchet dichotomy (sharp converse).** A monotone graduation ratchet with an arbitrary
  gate `g` is `Hot == Cold` **iff** `g` is false on every non-empty ledger, i.e. a revocable
  ratchet can never graduate (`ratchet_hotEqCold_iff_never_fires`). This strictly generalizes the
  single Stage-1 countermodels.
* **Part C — Exact κ-excision margin.** With per-tenant clip `C`, every epoch whose threshold is
  `θ` survives every excision of `≤ κ` tenants **iff** `θ + κ·C ≤ acc`
  (`kappa_margin_iff`), with the exact accounting identity for distinct full-clip tenants
  (`acc_exciseAll_exact`). Robust quorum `M + κ` is forced and attained.
* **Part D — Count floor vs. noise.** For any noise draw the count floor blocks every
  `(M−1)`-coalition; without the floor a single zero-marker tenant fires.
* **Part E — Adaptive hard-stop odometer.** Released costs are *exactly* the longest
  budget-feasible prefix of the request stream (`odoRun_exact`); outputs are
  releases followed only by `ABSTAIN` (no release after a refusal, unlike a skip filter);
  fully adaptive cost strategies never exceed the cap (`adaptive_spent_le_cap`);
  refunds on excision break the cap, and no stateless meter can count released cost.
* **Part F — Combined machine.** Ledger + stateless stack + hard-stop odometer: spend never exceeds
  the cap, the published stack is exactly the stateless stack of the live multiset while the
  odometer is open (so published `Hot == Cold` up to the halt), and the halt is absorbing.
-/

set_option autoImplicit false

namespace V6M03

/-! ## Part A — Protocol classification: `Hot == Cold` ⇔ stateless -/

/-- A deposit `(tenantId, clipped marker)`. -/
abbrev Deposit := Nat × Nat

/-- Ledger events. -/
inductive Event where
  | enroll (p : Deposit)
  | excise (t : Nat)
  deriving DecidableEq, Repr

/-- Exact excision of every deposit of tenant `t`. -/
def excise (t : Nat) : List Deposit → List Deposit
  | [] => []
  | p :: L => if p.1 = t then excise t L else p :: excise t L

/-- The ledger transition (enrolment appends, excision filters). -/
def ledgerStep (L : List Deposit) : Event → List Deposit
  | .enroll p => L ++ [p]
  | .excise t => excise t L

/-- Live deposits after a trace. -/
def live (τ : List Event) : List Deposit := τ.foldl ledgerStep []

/-- A graduation protocol: arbitrary private state, step, and published epoch stack. -/
structure Protocol where
  S : Type
  init : S
  step : S → Event → S
  view : S → List Nat

/-- Run a protocol on a trace. -/
def run (P : Protocol) (τ : List Event) : P.S := τ.foldl P.step P.init

/-- Cold world: enrol exactly the given deposits, never excise. -/
def coldTrace (σ : List Deposit) : List Event := σ.map Event.enroll

/-- Exact `Hot == Cold` against cold replay in *every* order of the live deposits. -/
def HotEqCold (P : Protocol) : Prop :=
  ∀ (τ : List Event) (σ : List Deposit), List.Perm σ (live τ) →
    P.view (run P τ) = P.view (run P (coldTrace σ))

/-- Permutation-invariant (multiset) functions. -/
def PermInv (f : List Deposit → List Nat) : Prop :=
  ∀ L₁ L₂ : List Deposit, List.Perm L₁ L₂ → f L₁ = f L₂

/-- The stack is a stateless function of the live deposit multiset. -/
def Stateless (P : Protocol) : Prop :=
  ∃ f : List Deposit → List Nat, PermInv f ∧ ∀ τ, P.view (run P τ) = f (live τ)

theorem foldl_coldTrace (σ L : List Deposit) :
    (coldTrace σ).foldl ledgerStep L = L ++ σ := by
  induction σ generalizing L with
  | nil => simp [coldTrace]
  | cons p σ ih =>
    show (coldTrace σ).foldl ledgerStep (L ++ [p]) = L ++ (p :: σ)
    rw [ih]
    simp

theorem live_coldTrace (σ : List Deposit) : live (coldTrace σ) = σ := by
  have h := foldl_coldTrace σ []
  simpa [live] using h

/-- **A1 (Main classification).** A graduation protocol is exactly `Hot == Cold` under all
enroll/excise sequences iff its epoch stack is a stateless function of the live deposit multiset. -/
theorem hotEqCold_iff_stateless (P : Protocol) : HotEqCold P ↔ Stateless P := by
  constructor
  · intro h
    refine ⟨fun L => P.view (run P (coldTrace L)), ?_, ?_⟩
    · intro L₁ L₂ hp
      exact h (coldTrace L₁) L₂ (by rw [live_coldTrace]; exact hp.symm)
    · intro τ
      exact h τ (live τ) (List.Perm.refl _)
  · intro ⟨f, hf, hv⟩ τ σ hp
    rw [hv τ, hv (coldTrace σ), live_coldTrace]
    exact hf _ _ hp.symm

/-- **A2 (`k!` order invariance).** A `Hot == Cold` protocol cannot see enrolment order. -/
theorem hotEqCold_order_invariant (P : Protocol) (h : HotEqCold P) {σ₁ σ₂ : List Deposit}
    (hp : List.Perm σ₁ σ₂) : P.view (run P (coldTrace σ₁)) = P.view (run P (coldTrace σ₂)) := by
  obtain ⟨f, hf, hv⟩ := (hotEqCold_iff_stateless P).1 h
  rw [hv, hv, live_coldTrace, live_coldTrace]
  exact hf _ _ hp

theorem live_append (τ τ' : List Event) : live (τ ++ τ') = τ'.foldl ledgerStep (live τ) := by
  simp [live, List.foldl_append]

theorem excise_of_fresh (t : Nat) : ∀ L : List Deposit, (∀ p ∈ L, p.1 ≠ t) → excise t L = L
  | [], _ => rfl
  | p :: L, h => by
    have hp : p.1 ≠ t := h p (by simp)
    have ih := excise_of_fresh t L (fun q hq => h q (by simp [hq]))
    simp [excise, hp, ih]

theorem excise_append (t : Nat) : ∀ L M : List Deposit, excise t (L ++ M) = excise t L ++ excise t M
  | [], M => rfl
  | p :: L, M => by
    by_cases hp : p.1 = t
    · simp [excise, hp, excise_append t L M]
    · simp [excise, hp, excise_append t L M]

/-- **A3 (Round trip, `DelSHA = 0`).** In a `Hot == Cold` protocol, enrolling a fresh tenant and
excising it — after *any* history — restores the published stack identically. -/
theorem hotEqCold_round_trip (P : Protocol) (h : HotEqCold P) (τ : List Event) (t m : Nat)
    (hfresh : ∀ p ∈ live τ, p.1 ≠ t) :
    P.view (run P (τ ++ [Event.enroll (t, m), Event.excise t])) = P.view (run P τ) := by
  obtain ⟨f, _, hv⟩ := (hotEqCold_iff_stateless P).1 h
  rw [hv, hv, live_append]
  show f (excise t (live τ ++ [(t, m)])) = f (live τ)
  rw [excise_append, excise_of_fresh t (live τ) hfresh]
  simp [excise]

/-- Accumulated (clipped) markers. -/
def acc : List Deposit → Nat
  | [] => 0
  | p :: L => p.2 + acc L

theorem acc_perm {L₁ L₂ : List Deposit} (h : List.Perm L₁ L₂) : acc L₁ = acc L₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [acc, ih]
  | swap x y l => simp [acc]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Multi-epoch stateless stack: genesis `g`, then every epoch digest whose threshold is met. -/
def stackOf (g : Nat) (E : List (Nat × Nat)) (a : Nat) : List Nat :=
  g :: (E.filter (fun e => decide (e.1 ≤ a))).map Prod.snd

/-- The stateless quorum graduation protocol (state = ledger only). -/
def gradP (g : Nat) (E : List (Nat × Nat)) : Protocol where
  S := List Deposit
  init := []
  step := ledgerStep
  view := fun L => stackOf g E (acc L)

/-- **A4 (Realizability).** The multi-epoch stateless quorum protocol is `Hot == Cold`. -/
theorem gradP_hotEqCold (g : Nat) (E : List (Nat × Nat)) : HotEqCold (gradP g E) := by
  apply (hotEqCold_iff_stateless _).2
  refine ⟨fun L => stackOf g E (acc L), ?_, fun τ => rfl⟩
  intro L₁ L₂ hp
  show stackOf g E (acc L₁) = stackOf g E (acc L₂)
  rw [acc_perm hp]

/-- **A5 (Stateless coins).** Any noisy trigger whose noise is itself a permutation-invariant
function of the live ledger (e.g. derived from a canonical multiset digest) stays `Hot == Cold`. -/
def noisyGradP (g θ : Nat) (e : Nat) (z : List Deposit → Int) : Protocol where
  S := List Deposit
  init := []
  step := ledgerStep
  view := fun L => if (θ : Int) ≤ (acc L : Int) + z L then [g, e] else [g]

theorem noisyGradP_hotEqCold (g θ e : Nat) (z : List Deposit → Int)
    (hz : ∀ L₁ L₂ : List Deposit, List.Perm L₁ L₂ → z L₁ = z L₂) :
    HotEqCold (noisyGradP g θ e z) := by
  apply (hotEqCold_iff_stateless _).2
  refine ⟨fun L => if (θ : Int) ≤ (acc L : Int) + z L then [g, e] else [g], ?_, fun τ => rfl⟩
  intro L₁ L₂ hp
  simp only [acc_perm hp, hz L₁ L₂ hp]

/-! ## Part B — Ratchet dichotomy -/

/-- Monotone ratchet with gate `g`: graduation is decided at enrolment and never revoked. -/
def ratchetP (g : List Deposit → Bool) (e₀ e₁ : Nat) : Protocol where
  S := Bool × List Deposit
  init := (false, [])
  step := fun s ev =>
    match ev with
    | .enroll p => (s.1 || g (s.2 ++ [p]), s.2 ++ [p])
    | .excise t => (s.1, excise t s.2)
  view := fun s => if s.1 then [e₀, e₁] else [e₀]

theorem ratchet_ledger (g : List Deposit → Bool) (e₀ e₁ : Nat) :
    ∀ (τ : List Event) (s : Bool × List Deposit),
      (τ.foldl (ratchetP g e₀ e₁).step s).2 = τ.foldl ledgerStep s.2
  | [], _ => rfl
  | ev :: τ, s => by
    cases ev with
    | enroll p => exact ratchet_ledger g e₀ e₁ τ _
    | excise t => exact ratchet_ledger g e₀ e₁ τ _

theorem ratchet_flag_mono (g : List Deposit → Bool) (e₀ e₁ : Nat) :
    ∀ (τ : List Event) (L : List Deposit),
      (τ.foldl (ratchetP g e₀ e₁).step (true, L)).1 = true
  | [], _ => rfl
  | ev :: τ, L => by
    cases ev with
    | enroll p => exact ratchet_flag_mono g e₀ e₁ τ _
    | excise t => exact ratchet_flag_mono g e₀ e₁ τ _

theorem ratchet_flag_stays_false (g : List Deposit → Bool) (e₀ e₁ : Nat)
    (hg : ∀ L : List Deposit, L ≠ [] → g L = false) :
    ∀ (τ : List Event) (L : List Deposit),
      (τ.foldl (ratchetP g e₀ e₁).step (false, L)).1 = false
  | [], _ => rfl
  | ev :: τ, L => by
    cases ev with
    | enroll p =>
      have hne : L ++ [p] ≠ [] := by simp
      show (τ.foldl (ratchetP g e₀ e₁).step (false || g (L ++ [p]), L ++ [p])).1 = false
      rw [hg _ hne]
      exact ratchet_flag_stays_false g e₀ e₁ hg τ _
    | excise t => exact ratchet_flag_stays_false g e₀ e₁ hg τ _

theorem mem_excise {t : Nat} {q : Deposit} : ∀ {L : List Deposit},
    q ∈ excise t L → q ∈ L ∧ q.1 ≠ t
  | [], h => by simp [excise] at h
  | p :: L, h => by
    by_cases hp : p.1 = t
    · simp only [excise, hp, ↓reduceIte] at h
      have := mem_excise h
      exact ⟨by simp [this.1], this.2⟩
    · simp only [excise, hp, ↓reduceIte, List.mem_cons] at h
      rcases h with h | h
      · subst h; exact ⟨by simp, hp⟩
      · have := mem_excise h
        exact ⟨by simp [this.1], this.2⟩

theorem mem_foldl_excise : ∀ (K : List Nat) (M : List Deposit) (q : Deposit),
    q ∈ (K.map Event.excise).foldl ledgerStep M → q ∈ M ∧ q.1 ∉ K
  | [], M, q, h => ⟨h, by simp⟩
  | t :: K, M, q, h => by
    have h1 := mem_foldl_excise K (excise t M) q h
    have h2 := mem_excise h1.1
    refine ⟨h2.1, ?_⟩
    simp only [List.mem_cons, not_or]
    exact ⟨h2.2, h1.2⟩

theorem excise_all_ids_empty (L : List Deposit) :
    ((L.map Prod.fst).map Event.excise).foldl ledgerStep L = [] := by
  generalize hR : ((L.map Prod.fst).map Event.excise).foldl ledgerStep L = R
  cases R with
  | nil => rfl
  | cons q _ =>
    have h := mem_foldl_excise (L.map Prod.fst) L q (by rw [hR]; simp)
    exact absurd (List.mem_map_of_mem (f := Prod.fst) h.1) h.2

/-- Enrol a ledger, then excise every tenant that appears in it. -/
def purgeTrace (L : List Deposit) : List Event :=
  coldTrace L ++ ((L.map Prod.fst).map Event.excise)

theorem live_purgeTrace (L : List Deposit) : live (purgeTrace L) = [] := by
  rw [purgeTrace, live_append, live_coldTrace]
  exact excise_all_ids_empty L

theorem ratchet_view_eq (g : List Deposit → Bool) (e₀ e₁ : Nat) (τ : List Event) :
    (ratchetP g e₀ e₁).view (run (ratchetP g e₀ e₁) τ) =
      if (run (ratchetP g e₀ e₁) τ).1 then [e₀, e₁] else [e₀] := rfl

/-- **B1 (Ratchet dichotomy, sharp).** A monotone graduation ratchet is exactly `Hot == Cold`
under all enroll/excise sequences **iff** its gate never fires on any non-empty ledger — i.e. a
revocable ratchet can never graduate anything. -/
theorem ratchet_hotEqCold_iff_never_fires (g : List Deposit → Bool) (e₀ e₁ : Nat) :
    HotEqCold (ratchetP g e₀ e₁) ↔ ∀ L : List Deposit, L ≠ [] → g L = false := by
  constructor
  · intro h L hL
    cases hgL : g L with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨L', p, rfl⟩ : ∃ L' p, L = L' ++ [p] :=
        ⟨L.dropLast, L.getLast hL, (List.dropLast_concat_getLast hL).symm⟩
      have hcold := h (purgeTrace (L' ++ [p])) [] (by rw [live_purgeTrace])
      have hsplit : run (ratchetP g e₀ e₁) (coldTrace (L' ++ [p])) =
          (ratchetP g e₀ e₁).step (run (ratchetP g e₀ e₁) (coldTrace L')) (Event.enroll p) := by
        simp [run, coldTrace, List.foldl_append]
      have hs2 : (run (ratchetP g e₀ e₁) (coldTrace L')).2 = L' := by
        show ((coldTrace L').foldl (ratchetP g e₀ e₁).step (false, [])).2 = L'
        rw [ratchet_ledger]
        simpa using foldl_coldTrace L' []
      have hflag : (run (ratchetP g e₀ e₁) (coldTrace (L' ++ [p]))).1 = true := by
        rw [hsplit]
        show ((run (ratchetP g e₀ e₁) (coldTrace L')).1 ||
          g ((run (ratchetP g e₀ e₁) (coldTrace L')).2 ++ [p])) = true
        rw [hs2, hgL]
        simp
      have hhot : (run (ratchetP g e₀ e₁) (purgeTrace (L' ++ [p]))).1 = true := by
        have hr : run (ratchetP g e₀ e₁) (purgeTrace (L' ++ [p])) =
            (((L' ++ [p]).map Prod.fst).map Event.excise).foldl (ratchetP g e₀ e₁).step
              (run (ratchetP g e₀ e₁) (coldTrace (L' ++ [p]))) := by
          simp only [run, purgeTrace, List.foldl_append]
        rw [hr]
        revert hflag
        generalize run (ratchetP g e₀ e₁) (coldTrace (L' ++ [p])) = r
        obtain ⟨b, M⟩ := r
        intro hb
        simp only at hb
        subst hb
        exact ratchet_flag_mono g e₀ e₁ _ M
      rw [ratchet_view_eq, ratchet_view_eq, hhot] at hcold
      have h0 : (run (ratchetP g e₀ e₁) (coldTrace [])).1 = false := rfl
      rw [h0] at hcold
      simp at hcold
  · intro hg τ σ _
    rw [ratchet_view_eq, ratchet_view_eq]
    have h1 : (run (ratchetP g e₀ e₁) τ).1 = false := ratchet_flag_stays_false g e₀ e₁ hg τ []
    have h2 : (run (ratchetP g e₀ e₁) (coldTrace σ)).1 = false :=
      ratchet_flag_stays_false g e₀ e₁ hg _ []
    rw [h1, h2]

/-- **B2 (Corollary: any non-trivial quorum ratchet breaks `Hot == Cold`).** If the ratchet's gate
fires on even one non-empty ledger, there is an enroll/excise trace whose hot stack differs from
cold replay. -/
theorem ratchet_nontrivial_breaks (g : List Deposit → Bool) (e₀ e₁ : Nat) (L : List Deposit)
    (hL : L ≠ []) (hg : g L = true) : ¬ HotEqCold (ratchetP g e₀ e₁) := by
  intro h
  have := (ratchet_hotEqCold_iff_never_fires g e₀ e₁).1 h L hL
  rw [hg] at this
  exact Bool.noConfusion this

/-! ## Part C — Exact κ-excision margin `θ + κ·C` -/

/-- Contribution of tenant `t` to the accumulator. -/
def contrib (t : Nat) : List Deposit → Nat
  | [] => 0
  | p :: L => (if p.1 = t then p.2 else 0) + contrib t L

/-- Per-tenant clip: no tenant contributes more than `C` in total. -/
def TenantClipped (C : Nat) (L : List Deposit) : Prop := ∀ t, contrib t L ≤ C

/-- Excise a list of tenants one after another. -/
def exciseAll : List Nat → List Deposit → List Deposit
  | [], L => L
  | t :: K, L => exciseAll K (excise t L)

/-- Sum of the contributions of the tenants in `K`. -/
def csum (L : List Deposit) : List Nat → Nat
  | [] => 0
  | t :: K => contrib t L + csum L K

theorem acc_split (t : Nat) : ∀ L : List Deposit, acc L = acc (excise t L) + contrib t L
  | [] => rfl
  | p :: L => by
    have ih := acc_split t L
    by_cases hp : p.1 = t
    · simp only [acc, excise, contrib, hp, ↓reduceIte]; omega
    · simp only [acc, excise, contrib, hp, ↓reduceIte]; omega

theorem contrib_excise_le (s t : Nat) : ∀ L : List Deposit, contrib s (excise t L) ≤ contrib s L
  | [] => Nat.le_refl _
  | p :: L => by
    have ih := contrib_excise_le s t L
    by_cases hp : p.1 = t
    · simp only [excise, contrib, hp, ↓reduceIte]; omega
    · simp only [excise, contrib, hp, ↓reduceIte]; omega

theorem contrib_excise_ne (s t : Nat) (hst : s ≠ t) :
    ∀ L : List Deposit, contrib s (excise t L) = contrib s L
  | [] => rfl
  | p :: L => by
    have ih := contrib_excise_ne s t hst L
    by_cases hp : p.1 = t
    · have hts : ¬ t = s := fun h => hst h.symm
      simp only [excise, contrib, hp, hts, ↓reduceIte]; omega
    · simp only [excise, contrib, hp, ↓reduceIte]; omega

theorem csum_excise_notin (t : Nat) (L : List Deposit) :
    ∀ K : List Nat, t ∉ K → csum (excise t L) K = csum L K
  | [], _ => rfl
  | s :: K, h => by
    have hst : s ≠ t := fun e => h (by simp [e])
    have hK : t ∉ K := fun e => h (by simp [e])
    simp only [csum, contrib_excise_ne s t hst, csum_excise_notin t L K hK]

/-- **C1 (κ-excision lower bound).** Excising any `|K|` tenants from a per-tenant-clipped ledger
moves the accumulator by at most `|K|·C`. -/
theorem acc_exciseAll_lower (C : Nat) :
    ∀ (K : List Nat) (L : List Deposit), TenantClipped C L →
      acc L ≤ acc (exciseAll K L) + K.length * C
  | [], L, _ => by simp [exciseAll]
  | t :: K, L, hcl => by
    have h1 := acc_split t L
    have h2 := hcl t
    have hcl' : TenantClipped C (excise t L) := fun s => Nat.le_trans (contrib_excise_le s t L) (hcl s)
    have h3 := acc_exciseAll_lower C K (excise t L) hcl'
    have h4 : (t :: K).length * C = K.length * C + C := by
      rw [List.length_cons, Nat.succ_mul]
    simp only [exciseAll]
    rw [h4]
    omega

/-- **C2 (Exact accounting identity).** For distinct tenants, the accumulator splits exactly into
the excised remainder plus the excised tenants' contributions. -/
theorem acc_exciseAll_exact :
    ∀ (K : List Nat) (L : List Deposit), K.Nodup → acc L = acc (exciseAll K L) + csum L K
  | [], L, _ => by simp [exciseAll, csum]
  | t :: K, L, hnd => by
    rw [List.nodup_cons] at hnd
    have h1 := acc_split t L
    have h3 := acc_exciseAll_exact K (excise t L) hnd.2
    have h4 := csum_excise_notin t L K hnd.1
    simp only [exciseAll, csum]
    omega

theorem csum_const (L : List Deposit) (C : Nat) :
    ∀ K : List Nat, (∀ t ∈ K, contrib t L = C) → csum L K = K.length * C
  | [], _ => by simp [csum]
  | t :: K, h => by
    have ht := h t (by simp)
    have ih := csum_const L C K (fun s hs => h s (by simp [hs]))
    simp only [csum, ht, ih, List.length_cons, Nat.succ_mul]
    omega

/-- **C3 (Margin sufficiency).** If `acc ≥ θ + κ·C`, every epoch with threshold `θ` survives the
excision of *any* `≤ κ` tenants (repeated or absent ids included). -/
theorem kappa_margin_robust (θ κ C : Nat) (L : List Deposit) (hcl : TenantClipped C L)
    (hm : θ + κ * C ≤ acc L) : ∀ K : List Nat, K.length ≤ κ → θ ≤ acc (exciseAll K L) := by
  intro K hK
  have h1 := acc_exciseAll_lower C K L hcl
  have h2 : K.length * C ≤ κ * C := Nat.mul_le_mul_right C hK
  omega

/-- **C4 (Margin necessity, sharp).** If `κ` distinct tenants sit at the full clip and
`acc < θ + κ·C`, excising exactly those tenants un-fires the epoch. -/
theorem kappa_margin_sharp (θ C : Nat) (L : List Deposit) (K : List Nat) (hnd : K.Nodup)
    (hfull : ∀ t ∈ K, contrib t L = C) (hbelow : acc L < θ + K.length * C) :
    acc (exciseAll K L) < θ := by
  have h1 := acc_exciseAll_exact K L hnd
  have h2 := csum_const L C K hfull
  omega

/-- **C5 (Exact κ-margin law, Upper == Lower).** For a per-tenant-clipped ledger that has `κ`
distinct full-clip tenants, an epoch of threshold `θ` survives every `≤ κ` excision **iff**
`θ + κ·C ≤ acc`. -/
theorem kappa_margin_iff (θ κ C : Nat) (L : List Deposit) (K₀ : List Nat)
    (hcl : TenantClipped C L) (hnd : K₀.Nodup) (hlen : K₀.length = κ)
    (hfull : ∀ t ∈ K₀, contrib t L = C) :
    (∀ K : List Nat, K.length ≤ κ → θ ≤ acc (exciseAll K L)) ↔ θ + κ * C ≤ acc L := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    have := kappa_margin_sharp θ C L K₀ hnd hfull (by rw [hlen]; exact hlt)
    have := h K₀ (Nat.le_of_eq hlen)
    omega
  · exact kappa_margin_robust θ κ C L hcl

/-- **C6 (Per-epoch robustness of the stateless stack).** In the multi-epoch stack, the epoch
`(θ, d)` remains present after every `≤ κ` excision whenever `θ + κ·C ≤ acc`. -/
theorem epoch_survives (g θ d κ C : Nat) (E : List (Nat × Nat)) (L : List Deposit)
    (hE : (θ, d) ∈ E) (hcl : TenantClipped C L) (hm : θ + κ * C ≤ acc L) :
    ∀ K : List Nat, K.length ≤ κ → d ∈ stackOf g E (acc (exciseAll K L)) := by
  intro K hK
  have hθ := kappa_margin_robust θ κ C L hcl hm K hK
  simp only [stackOf, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact Or.inr ⟨(θ, d), ⟨hE, hθ⟩, rfl⟩

/-- Sum of a list of naturals (per-tenant aggregated markers). -/
def lsum : List Nat → Nat
  | [] => 0
  | m :: L => m + lsum L

theorem lsum_le_length_mul (C : Nat) : ∀ L : List Nat, (∀ m ∈ L, m ≤ C) → lsum L ≤ L.length * C
  | [], _ => by simp [lsum]
  | m :: L, h => by
    have h1 := h m (by simp)
    have h2 := lsum_le_length_mul C L (fun x hx => h x (by simp [hx]))
    simp only [lsum, List.length_cons, Nat.succ_mul]
    omega

theorem lsum_replicate (C : Nat) : ∀ n : Nat, lsum (List.replicate n C) = n * C
  | 0 => by simp [lsum]
  | n + 1 => by
    simp only [List.replicate_succ, lsum, lsum_replicate C n, Nat.succ_mul]
    omega

/-- **C7 (Robust quorum lower bound).** With `θ = (M−1)·C + 1`, a κ-robust firing ledger of
per-tenant clipped markers has at least `M + κ` tenants. -/
theorem robust_quorum_forces (M κ C : Nat) (L : List Nat) (hcl : ∀ m ∈ L, m ≤ C)
    (hrob : (M - 1) * C + 1 + κ * C ≤ lsum L) : M + κ ≤ L.length := by
  have hs := lsum_le_length_mul C L hcl
  apply Nat.le_of_not_lt
  intro hlt
  have hle : L.length ≤ (M - 1) + κ := by omega
  have hm := Nat.mul_le_mul_right C hle
  rw [Nat.add_mul] at hm
  omega

/-- **C8 (Robust quorum attained, Upper == Lower with C7).** Exactly `M + κ` full-clip tenants
are κ-robust at `θ = (M−1)·C + 1`, for every `M ≥ 1`, `κ` and `C > 0`. -/
theorem robust_quorum_attained (M κ C : Nat) (hM : 1 ≤ M) (hC : 0 < C) :
    (∀ m ∈ List.replicate (M + κ) C, m ≤ C) ∧ (List.replicate (M + κ) C).length = M + κ ∧
      (M - 1) * C + 1 + κ * C ≤ lsum (List.replicate (M + κ) C) := by
  refine ⟨fun m hm => by rw [List.eq_of_mem_replicate hm]; exact Nat.le_refl _, by simp, ?_⟩
  rw [lsum_replicate]
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_assoc, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-! ## Part D — Count floor vs. noise -/

/-- Noisy trigger on aggregated markers with a count floor `M`. -/
def floorFires (θ M : Nat) (z : Int) (L : List Nat) : Bool :=
  decide ((θ : Int) ≤ (lsum L : Int) + z) && decide (M ≤ L.length)

/-- Noisy trigger with no count floor. -/
def bareFires (θ : Nat) (z : Int) (L : List Nat) : Bool := decide ((θ : Int) ≤ (lsum L : Int) + z)

/-- **D1 (Count floor blocks every `(M−1)`-coalition for every noise draw).** -/
theorem floor_blocks_any_noise (θ M : Nat) (z : Int) (L : List Nat)
    (h : floorFires θ M z L = true) : M ≤ L.length := by
  simp only [floorFires, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- **D2 (Floor necessity).** Without the floor, for every threshold there is a noise draw that
makes a single zero-marker tenant fire. -/
theorem bare_single_tenant_fires (θ : Nat) : bareFires θ (θ : Int) [0] = true := by
  simp [bareFires, lsum]

/-- **D3 (Floor costs no utility at the quorum).** With zero noise, `M` full-clip tenants fire the
floored trigger at `θ = (M−1)·C + 1`. -/
theorem floor_quorum_fires (M C : Nat) (hM : 1 ≤ M) (hC : 0 < C) :
    floorFires ((M - 1) * C + 1) M 0 (List.replicate M C) = true := by
  simp only [floorFires, Bool.and_eq_true, decide_eq_true_eq, List.length_replicate,
    Nat.le_refl, and_true, lsum_replicate]
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.succ_mul]
  omega

/-! ## Part E — Adaptive hard-stop RDP odometer (exact integer micro-units, one Rényi order) -/

/-- Odometer state. -/
structure Odo where
  spent : Nat
  halted : Bool
  deriving DecidableEq, Repr

/-- Odometer output. -/
inductive Out where
  | release (c : Nat)
  | abstain
  deriving DecidableEq, Repr

/-- One request of RDP cost `c`: release if it fits, otherwise halt forever. -/
def odoStep (cap : Nat) (o : Odo) (c : Nat) : Odo × Out :=
  if o.halted then (o, .abstain)
  else if o.spent + c ≤ cap then (⟨o.spent + c, false⟩, .release c)
  else (⟨o.spent, true⟩, .abstain)

/-- Run the odometer on a (non-adaptive) request stream. -/
def odoRun (cap : Nat) : Odo → List Nat → Odo × List Out
  | o, [] => (o, [])
  | o, c :: cs =>
    ((odoRun cap (odoStep cap o c).1 cs).1, (odoStep cap o c).2 :: (odoRun cap (odoStep cap o c).1 cs).2)

/-- Released costs of a transcript. -/
def relCosts : List Out → List Nat
  | [] => []
  | .release c :: os => c :: relCosts os
  | .abstain :: os => relCosts os

/-- Longest budget-feasible prefix of a cost stream. -/
def fitPrefix : Nat → List Nat → List Nat
  | _, [] => []
  | b, c :: cs => if c ≤ b then c :: fitPrefix (b - c) cs else []

/-- **E1 (Hard stop is absorbing).** A halted odometer abstains on every later request and never
moves. -/
theorem halted_absorbing (cap s : Nat) :
    ∀ cs : List Nat, odoRun cap ⟨s, true⟩ cs = (⟨s, true⟩, cs.map (fun _ => Out.abstain))
  | [] => rfl
  | c :: cs => by
    simp only [odoRun, odoStep, ↓reduceIte, halted_absorbing cap s cs, List.map_cons]

theorem map_abstain : ∀ cs : List Nat, cs.map (fun _ => Out.abstain) = List.replicate cs.length Out.abstain
  | [] => rfl
  | _ :: cs => by simp only [List.map_cons, List.length_cons, List.replicate_succ, map_abstain cs]

/-- **E2 (Exact operational characterization).** From an open odometer with spend `s ≤ cap`, the
transcript is exactly the longest feasible prefix released, followed only by `ABSTAIN`s, and the
final spend is `s` plus the released cost. -/
theorem odoRun_exact (cap : Nat) :
    ∀ (cs : List Nat) (s : Nat), s ≤ cap →
      (odoRun cap ⟨s, false⟩ cs).2 =
          (fitPrefix (cap - s) cs).map Out.release ++
            List.replicate (cs.length - (fitPrefix (cap - s) cs).length) Out.abstain ∧
        (odoRun cap ⟨s, false⟩ cs).1.spent = s + lsum (fitPrefix (cap - s) cs)
  | [], s, _ => by simp [odoRun, fitPrefix, lsum]
  | c :: cs, s, hs => by
    by_cases h : s + c ≤ cap
    · have hb : c ≤ cap - s := by omega
      have ih := odoRun_exact cap cs (s + c) h
      have he : cap - s - c = cap - (s + c) := by omega
      simp only [odoRun, odoStep, Bool.false_eq_true, ↓reduceIte, h, fitPrefix, hb, he,
        List.map_cons, List.length_cons, lsum, List.cons_append, Nat.add_sub_add_right]
      rw [ih.1, ih.2]
      exact ⟨rfl, by omega⟩
    · have hb : ¬ c ≤ cap - s := by omega
      have habs := halted_absorbing cap s cs
      simp only [odoRun, odoStep, Bool.false_eq_true, ↓reduceIte, h, fitPrefix, hb, habs,
        List.map_nil, List.nil_append, List.length_cons, List.length_nil, Nat.sub_zero, lsum,
        Nat.add_zero, and_true]
      rw [List.replicate_succ, map_abstain]

/-- **E3 (Upper == Lower for the hard stop).** The released prefix fits the budget, is a prefix of
the stream, and the very next request (if any) does not fit: it is the *longest* feasible prefix. -/
theorem fitPrefix_maximal : ∀ (b : Nat) (cs : List Nat),
    lsum (fitPrefix b cs) ≤ b ∧
      ∃ rest, cs = fitPrefix b cs ++ rest ∧ ∀ c r, rest = c :: r → b < lsum (fitPrefix b cs) + c
  | _, [] => ⟨by simp [fitPrefix, lsum], [], by simp [fitPrefix], fun _ _ h => by simp at h⟩
  | b, c :: cs => by
    by_cases hc : c ≤ b
    · obtain ⟨h1, rest, h2, h3⟩ := fitPrefix_maximal (b - c) cs
      refine ⟨?_, rest, ?_, ?_⟩
      · simp only [fitPrefix, hc, ↓reduceIte, lsum]; omega
      · simp only [fitPrefix, hc, ↓reduceIte, List.cons_append]; rw [← h2]
      · intro c' r hr
        have := h3 c' r hr
        simp only [fitPrefix, hc, ↓reduceIte, lsum]; omega
    · refine ⟨by simp [fitPrefix, hc, lsum], c :: cs, by simp [fitPrefix, hc], ?_⟩
      intro c' r hr
      simp only [List.cons.injEq] at hr
      simp only [fitPrefix, hc, ↓reduceIte, lsum]
      omega

/-- **E4 (Hard conservation & cap).** The final spend never exceeds the cap. -/
theorem odoRun_spent_le_cap (cap : Nat) (cs : List Nat) (s : Nat) (hs : s ≤ cap) :
    (odoRun cap ⟨s, false⟩ cs).1.spent ≤ cap := by
  rw [(odoRun_exact cap cs s hs).2]
  have := (fitPrefix_maximal (cap - s) cs).1
  omega

/-- Fully adaptive run: the cost of each request is chosen from the transcript so far. -/
def adaptRun (cap : Nat) (next : List Out → Nat) : Nat → Odo → List Out → Odo × List Out
  | 0, o, tr => (o, tr)
  | n + 1, o, tr => adaptRun cap next n (odoStep cap o (next tr)).1 (tr ++ [(odoStep cap o (next tr)).2])

theorem odoStep_spent_le (cap : Nat) (o : Odo) (c : Nat) (h : o.spent ≤ cap) :
    (odoStep cap o c).1.spent ≤ cap := by
  unfold odoStep
  split
  · exact h
  · split
    · simp only; assumption
    · exact h

theorem relCosts_append : ∀ a b : List Out, relCosts (a ++ b) = relCosts a ++ relCosts b
  | [], _ => rfl
  | .release c :: a, b => by simp [relCosts, relCosts_append a b]
  | .abstain :: a, b => by simp [relCosts, relCosts_append a b]

theorem lsum_append : ∀ a b : List Nat, lsum (a ++ b) = lsum a + lsum b
  | [], _ => by simp [lsum]
  | m :: a, b => by simp only [List.cons_append, lsum, lsum_append a b]; omega

theorem odoStep_conserve (cap : Nat) (o : Odo) (c : Nat) :
    (odoStep cap o c).1.spent = o.spent + lsum (relCosts [(odoStep cap o c).2]) := by
  unfold odoStep
  split
  · simp [relCosts, lsum]
  · split
    · simp [relCosts, lsum]
    · simp [relCosts, lsum]

/-- **E5 (Adaptive cap).** For *every* adaptive cost strategy and horizon, spend stays `≤ cap`. -/
theorem adaptive_spent_le_cap (cap : Nat) (next : List Out → Nat) :
    ∀ (n : Nat) (o : Odo) (tr : List Out), o.spent ≤ cap → (adaptRun cap next n o tr).1.spent ≤ cap
  | 0, _, _, h => h
  | n + 1, o, tr, h => adaptive_spent_le_cap cap next n _ _ (odoStep_spent_le cap o (next tr) h)

/-- **E6 (Adaptive conservation).** Final spend = initial spend + every cost released along the
adaptive transcript. -/
theorem adaptive_conservation (cap : Nat) (next : List Out → Nat) :
    ∀ (n : Nat) (o : Odo) (tr : List Out),
      (adaptRun cap next n o tr).1.spent + lsum (relCosts tr) =
        o.spent + lsum (relCosts (adaptRun cap next n o tr).2)
  | 0, _, _ => rfl
  | n + 1, o, tr => by
    have ih := adaptive_conservation cap next n (odoStep cap o (next tr)).1
      (tr ++ [(odoStep cap o (next tr)).2])
    have hc := odoStep_conserve cap o (next tr)
    simp only [adaptRun]
    rw [relCosts_append, lsum_append] at ih
    omega

/-- **E7 (Adaptive hard stop is absorbing).** -/
theorem adaptive_halted_absorbing (cap : Nat) (next : List Out → Nat) (s : Nat) :
    ∀ (n : Nat) (tr : List Out), (adaptRun cap next n ⟨s, true⟩ tr).1 = ⟨s, true⟩
  | 0, _ => rfl
  | n + 1, tr => by
    simp only [adaptRun, odoStep, ↓reduceIte]
    exact adaptive_halted_absorbing cap next s n _

/-- Skip-and-continue filter (the Wall 5 scout's style), restated only for the separation. -/
def skipRel : Nat → List Nat → List Nat
  | _, [] => []
  | b, c :: cs => if c ≤ b then c :: skipRel (b - c) cs else skipRel b cs

/-- **E8 (Separation from a skip filter).** On `[5, 3]` with cap `4` the skip filter releases
`[3]` (a non-prefix) while the hard stop releases nothing and halts. -/
theorem hardstop_vs_skip :
    skipRel 4 [5, 3] = [3] ∧ fitPrefix 4 [5, 3] = [] ∧
      odoRun 4 ⟨0, false⟩ [5, 3] = (⟨0, true⟩, [Out.abstain, Out.abstain]) := by
  decide

/-- Refunding meter: requests are attributed to tenants; excising a tenant refunds its spend. -/
inductive MEv where
  | req (t c : Nat)
  | del (t : Nat)
  deriving DecidableEq, Repr

/-- `(meter, attributed spends, cumulative released)`. -/
def refundStep (cap : Nat) (s : Nat × List (Nat × Nat) × Nat) : MEv → Nat × List (Nat × Nat) × Nat
  | .req t c => if s.1 + c ≤ cap then (s.1 + c, (t, c) :: s.2.1, s.2.2 + c) else s
  | .del t =>
    (s.1 - lsum ((s.2.1.filter (fun q => q.1 == t)).map Prod.snd),
      s.2.1.filter (fun q => q.1 != t), s.2.2)

/-- **E9 (Refund on excision breaks the cap).** With cap `4`, a refunding meter shows `4 ≤ cap`
while the cumulative released RDP cost is `8 > cap`. The odometer must not be `Hot == Cold`. -/
theorem refund_breaks_cap :
    ([MEv.req 1 4, MEv.del 1, MEv.req 2 4].foldl (refundStep 4) (0, [], 0)) = (4, [(2, 4)], 8) := by
  decide

/-- **E10 (No stateless meter counts released cost).** A meter that is a function of the live
ledger (and reads `0` on the empty ledger) under-counts a release attributed to an excised tenant. -/
theorem stateless_meter_undercounts (f : List Deposit → Nat) (hf : f [] = 0) (c : Nat)
    (hc : 0 < c) : f (live [Event.enroll (1, c), Event.excise 1]) < c := by
  have : live [Event.enroll (1, c), Event.excise 1] = [] := by
    simp [live, ledgerStep, excise]
  rw [this, hf]
  exact hc

/-! ## Part F — Combined machine: stateless stack + hard-stop odometer -/

/-- Machine state: ledger, odometer, last published stack. -/
structure MState where
  ledger : List Deposit
  odo : Odo
  pub : List Nat

/-- One event: update the ledger; if the stateless stack changed, request a release of cost `ρ`. -/
def machStep (cap ρ g : Nat) (E : List (Nat × Nat)) (s : MState) (ev : Event) : MState :=
  if stackOf g E (acc (ledgerStep s.ledger ev)) = s.pub then
    ⟨ledgerStep s.ledger ev, s.odo, s.pub⟩
  else
    match (odoStep cap s.odo ρ).2 with
    | .release _ => ⟨ledgerStep s.ledger ev, (odoStep cap s.odo ρ).1,
        stackOf g E (acc (ledgerStep s.ledger ev))⟩
    | .abstain => ⟨ledgerStep s.ledger ev, (odoStep cap s.odo ρ).1, s.pub⟩

/-- Initial machine. -/
def machInit (g : Nat) (E : List (Nat × Nat)) : MState := ⟨[], ⟨0, false⟩, stackOf g E 0⟩

/-- Run the machine. -/
def machRun (cap ρ g : Nat) (E : List (Nat × Nat)) (τ : List Event) : MState :=
  τ.foldl (machStep cap ρ g E) (machInit g E)

/-- What the outside world sees: the stack while open, `none` (ABSTAIN) after the hard stop. -/
def published (s : MState) : Option (List Nat) := if s.odo.halted then none else some s.pub

/-- Machine invariant. -/
def MInv (cap g : Nat) (E : List (Nat × Nat)) (s : MState) : Prop :=
  s.odo.spent ≤ cap ∧ (s.odo.halted = false → s.pub = stackOf g E (acc s.ledger))

theorem odoStep_abstain_halts (cap : Nat) (o : Odo) (c : Nat)
    (h : (odoStep cap o c).2 = .abstain) : (odoStep cap o c).1.halted = true ∨ o.halted = true := by
  unfold odoStep at h ⊢
  by_cases h1 : o.halted = true
  · exact Or.inr h1
  · by_cases h2 : o.spent + c ≤ cap
    · simp [h1, h2] at h
    · simp [h1, h2]

theorem odoStep_halted_mono (cap : Nat) (o : Odo) (c : Nat) (h : o.halted = true) :
    (odoStep cap o c).1.halted = true := by
  unfold odoStep; simp [h]

theorem machStep_inv (cap ρ g : Nat) (E : List (Nat × Nat)) (s : MState) (ev : Event)
    (h : MInv cap g E s) : MInv cap g E (machStep cap ρ g E s ev) := by
  obtain ⟨hsp, hfr⟩ := h
  unfold machStep
  split
  next hst => exact ⟨hsp, fun _ => hst.symm⟩
  next hst =>
    have hsp' := odoStep_spent_le cap s.odo ρ hsp
    cases hout : (odoStep cap s.odo ρ).2 with
    | release c => exact ⟨hsp', fun _ => rfl⟩
    | abstain =>
      refine ⟨hsp', fun hh => ?_⟩
      rcases odoStep_abstain_halts cap s.odo ρ hout with h1 | h1
      · rw [h1] at hh; exact absurd hh Bool.noConfusion
      · rw [odoStep_halted_mono cap s.odo ρ h1] at hh; exact absurd hh Bool.noConfusion

theorem machFold_inv (cap ρ g : Nat) (E : List (Nat × Nat)) :
    ∀ (τ : List Event) (s : MState), MInv cap g E s → MInv cap g E (τ.foldl (machStep cap ρ g E) s)
  | [], _, h => h
  | ev :: τ, s, h => machFold_inv cap ρ g E τ _ (machStep_inv cap ρ g E s ev h)

theorem machFold_ledger (cap ρ g : Nat) (E : List (Nat × Nat)) :
    ∀ (τ : List Event) (s : MState), (τ.foldl (machStep cap ρ g E) s).ledger = τ.foldl ledgerStep s.ledger
  | [], _ => rfl
  | ev :: τ, s => by
    simp only [List.foldl_cons]
    rw [machFold_ledger cap ρ g E τ]
    congr 1
    unfold machStep
    split
    · rfl
    · split <;> rfl

/-- **F1 (Machine ledger = live multiset).** -/
theorem mach_ledger (cap ρ g : Nat) (E : List (Nat × Nat)) (τ : List Event) :
    (machRun cap ρ g E τ).ledger = live τ := machFold_ledger cap ρ g E τ (machInit g E)

theorem machInit_inv (cap g : Nat) (E : List (Nat × Nat)) : MInv cap g E (machInit g E) :=
  ⟨Nat.zero_le _, fun _ => rfl⟩

/-- **F2 (Combined cap).** Along every enroll/excise trace, spend never exceeds the cap. -/
theorem mach_spent_le_cap (cap ρ g : Nat) (E : List (Nat × Nat)) (τ : List Event) :
    (machRun cap ρ g E τ).odo.spent ≤ cap :=
  (machFold_inv cap ρ g E τ _ (machInit_inv cap g E)).1

/-- **F3 (Freshness).** While the odometer is open, the published stack is exactly the stateless
stack of the live multiset. -/
theorem mach_fresh (cap ρ g : Nat) (E : List (Nat × Nat)) (τ : List Event)
    (h : (machRun cap ρ g E τ).odo.halted = false) :
    published (machRun cap ρ g E τ) = some (stackOf g E (acc (live τ))) := by
  have hinv := (machFold_inv cap ρ g E τ _ (machInit_inv cap g E)).2 h
  unfold published
  rw [h]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  rw [← mach_ledger cap ρ g E τ]
  exact hinv

/-- **F4 (Published `Hot == Cold` up to the hard stop).** Two traces with the same live multiset
(e.g. a hot world with enrol/excise churn and its cold replay in any order) publish the identical
stack whenever both odometers are still open. -/
theorem mach_published_hot_eq_cold (cap ρ g : Nat) (E : List (Nat × Nat)) (τ₁ τ₂ : List Event)
    (hp : List.Perm (live τ₁) (live τ₂))
    (h₁ : (machRun cap ρ g E τ₁).odo.halted = false) (h₂ : (machRun cap ρ g E τ₂).odo.halted = false) :
    published (machRun cap ρ g E τ₁) = published (machRun cap ρ g E τ₂) := by
  rw [mach_fresh cap ρ g E τ₁ h₁, mach_fresh cap ρ g E τ₂ h₂, acc_perm hp]

theorem machFold_halted_mono (cap ρ g : Nat) (E : List (Nat × Nat)) :
    ∀ (τ : List Event) (s : MState), s.odo.halted = true →
      (τ.foldl (machStep cap ρ g E) s).odo.halted = true
  | [], _, h => h
  | ev :: τ, s, h => by
    apply machFold_halted_mono cap ρ g E τ
    unfold machStep
    split
    · exact h
    · split <;> exact odoStep_halted_mono cap s.odo ρ h

/-- **F5 (Hard stop absorbing for the machine).** Once halted, every continuation publishes
`ABSTAIN` (`none`) — excisions still execute on the private ledger. -/
theorem mach_halt_absorbing (cap ρ g : Nat) (E : List (Nat × Nat)) (τ τ' : List Event)
    (h : (machRun cap ρ g E τ).odo.halted = true) :
    published (machRun cap ρ g E (τ ++ τ')) = none ∧
      (machRun cap ρ g E (τ ++ τ')).ledger = live (τ ++ τ') := by
  refine ⟨?_, mach_ledger cap ρ g E _⟩
  have h2 := machFold_halted_mono cap ρ g E τ' (machRun cap ρ g E τ) h
  have e : machRun cap ρ g E (τ ++ τ') = τ'.foldl (machStep cap ρ g E) (machRun cap ρ g E τ) := by
    simp [machRun, List.foldl_append]
  rw [e]
  unfold published
  rw [h2]
  rfl

/-! ## Realizability witnesses (non-degenerate, kernel-checked by `decide`) -/

/-- Two-epoch schedule: genesis `100`, epoch `(7, 201)`, epoch `(13, 202)`; clip `C = 3`. -/
def W_E : List (Nat × Nat) := [(7, 201), (13, 202)]

/-- Hot world: five tenants at full clip, churn (enrol 9, excise 2, re-enrol 2, excise 9). -/
def W_hot : List Event :=
  [.enroll (1, 3), .enroll (2, 3), .enroll (9, 2), .enroll (3, 3), .excise 2, .enroll (4, 3),
   .enroll (2, 3), .excise 9, .enroll (5, 3)]

/-- **W1 (Hot == Cold witness).** The churned hot world and two different cold orders publish the
identical two-epoch stack `[100, 201, 202]` (acc = 15). -/
theorem witness_hot_eq_cold :
    (gradP 100 W_E).view (run (gradP 100 W_E) W_hot) = [100, 201, 202] ∧
      (gradP 100 W_E).view (run (gradP 100 W_E) (coldTrace [(5, 3), (4, 3), (3, 3), (2, 3), (1, 3)]))
        = [100, 201, 202] ∧
      (gradP 100 W_E).view (run (gradP 100 W_E) (coldTrace [(1, 3), (2, 3), (3, 3), (4, 3), (5, 3)]))
        = [100, 201, 202] := by
  decide

/-- **W2 (Exact κ-margin witness, κ = 2, θ = 7, C = 3).** With five full-clip tenants
(`acc = 15 ≥ 7 + 6`) every pair excision keeps epoch `201`; with four (`acc = 12 < 13`) the pair
`{1, 2}` un-fires it (`12 − 6 = 6 < 7`). -/
theorem witness_kappa_margin :
    acc (exciseAll [1, 2] [(1, 3), (2, 3), (3, 3), (4, 3), (5, 3)]) = 9 ∧
      acc (exciseAll [4, 5] [(1, 3), (2, 3), (3, 3), (4, 3), (5, 3)]) = 9 ∧
      acc (exciseAll [1, 2] [(1, 3), (2, 3), (3, 3), (4, 3)]) = 6 ∧
      stackOf 100 W_E 9 = [100, 201] ∧ stackOf 100 W_E 6 = [100] := by
  decide

/-- **W3 (Ratchet countermodel instance).** The quorum ratchet `θ = 7` fires on three full-clip
tenants, so by B1 it is not `Hot == Cold`; the purge trace shows the stuck flag concretely. -/
theorem witness_ratchet :
    (run (ratchetP (fun L => decide (7 ≤ acc L)) 100 201) (purgeTrace [(1, 3), (2, 3), (3, 3)])).1
        = true ∧ live (purgeTrace [(1, 3), (2, 3), (3, 3)]) = [] := by
  decide

/-- **W4 (Combined machine witness).** cap `10`, cost `ρ = 4` per published change, epoch `(7, 201)`:
the third tenant publishes (spend 4), excising it publishes (spend 8), the next change cannot fit
(`8 + 4 > 10`) → hard stop: ABSTAIN forever with spend `8 ≤ 10`. -/
theorem witness_machine :
    let τ : List Event := [.enroll (1, 3), .enroll (2, 3), .enroll (3, 3), .excise 3, .enroll (4, 3)]
    (machRun 10 4 100 [(7, 201)] (τ.take 3)).odo.spent = 4 ∧
      published (machRun 10 4 100 [(7, 201)] (τ.take 3)) = some [100, 201] ∧
      (machRun 10 4 100 [(7, 201)] (τ.take 4)).odo.spent = 8 ∧
      published (machRun 10 4 100 [(7, 201)] (τ.take 4)) = some [100] ∧
      (machRun 10 4 100 [(7, 201)] τ).odo = ⟨8, true⟩ ∧
      published (machRun 10 4 100 [(7, 201)] τ) = none := by
  decide

/-- **W5 (Odometer prefix witness).** cap `93` (micro-units), costs `[36, 0, 36, 40, 1]`:
released `[36, 0, 36]`, then halt — the later cheap request `1` is *not* released. -/
theorem witness_odometer :
    fitPrefix 93 [36, 0, 36, 40, 1] = [36, 0, 36] ∧
      odoRun 93 ⟨0, false⟩ [36, 0, 36, 40, 1] =
        (⟨72, true⟩, [Out.release 36, Out.release 0, Out.release 36, Out.abstain, Out.abstain]) ∧
      skipRel 93 [36, 0, 36, 40, 1] = [36, 0, 36, 1] := by
  decide

end V6M03

#print axioms V6M03.foldl_coldTrace
#print axioms V6M03.live_coldTrace
#print axioms V6M03.hotEqCold_iff_stateless
#print axioms V6M03.hotEqCold_order_invariant
#print axioms V6M03.live_append
#print axioms V6M03.excise_of_fresh
#print axioms V6M03.excise_append
#print axioms V6M03.hotEqCold_round_trip
#print axioms V6M03.acc_perm
#print axioms V6M03.gradP_hotEqCold
#print axioms V6M03.noisyGradP_hotEqCold
#print axioms V6M03.ratchet_ledger
#print axioms V6M03.ratchet_flag_mono
#print axioms V6M03.ratchet_flag_stays_false
#print axioms V6M03.mem_excise
#print axioms V6M03.mem_foldl_excise
#print axioms V6M03.excise_all_ids_empty
#print axioms V6M03.live_purgeTrace
#print axioms V6M03.ratchet_view_eq
#print axioms V6M03.ratchet_hotEqCold_iff_never_fires
#print axioms V6M03.ratchet_nontrivial_breaks
#print axioms V6M03.acc_split
#print axioms V6M03.contrib_excise_le
#print axioms V6M03.contrib_excise_ne
#print axioms V6M03.csum_excise_notin
#print axioms V6M03.acc_exciseAll_lower
#print axioms V6M03.acc_exciseAll_exact
#print axioms V6M03.csum_const
#print axioms V6M03.kappa_margin_robust
#print axioms V6M03.kappa_margin_sharp
#print axioms V6M03.kappa_margin_iff
#print axioms V6M03.epoch_survives
#print axioms V6M03.lsum_le_length_mul
#print axioms V6M03.lsum_replicate
#print axioms V6M03.robust_quorum_forces
#print axioms V6M03.robust_quorum_attained
#print axioms V6M03.floor_blocks_any_noise
#print axioms V6M03.bare_single_tenant_fires
#print axioms V6M03.floor_quorum_fires
#print axioms V6M03.halted_absorbing
#print axioms V6M03.map_abstain
#print axioms V6M03.odoRun_exact
#print axioms V6M03.fitPrefix_maximal
#print axioms V6M03.odoRun_spent_le_cap
#print axioms V6M03.odoStep_spent_le
#print axioms V6M03.relCosts_append
#print axioms V6M03.lsum_append
#print axioms V6M03.odoStep_conserve
#print axioms V6M03.adaptive_spent_le_cap
#print axioms V6M03.adaptive_conservation
#print axioms V6M03.adaptive_halted_absorbing
#print axioms V6M03.hardstop_vs_skip
#print axioms V6M03.refund_breaks_cap
#print axioms V6M03.stateless_meter_undercounts
#print axioms V6M03.odoStep_abstain_halts
#print axioms V6M03.odoStep_halted_mono
#print axioms V6M03.machStep_inv
#print axioms V6M03.machFold_inv
#print axioms V6M03.machFold_ledger
#print axioms V6M03.mach_ledger
#print axioms V6M03.machInit_inv
#print axioms V6M03.mach_spent_le_cap
#print axioms V6M03.mach_fresh
#print axioms V6M03.mach_published_hot_eq_cold
#print axioms V6M03.machFold_halted_mono
#print axioms V6M03.mach_halt_absorbing
#print axioms V6M03.witness_hot_eq_cold
#print axioms V6M03.witness_kappa_margin
#print axioms V6M03.witness_ratchet
#print axioms V6M03.witness_machine
#print axioms V6M03.witness_odometer
