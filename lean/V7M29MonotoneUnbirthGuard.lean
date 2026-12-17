import Init

/-!
# V7-M29 (Claude 15/18) — Wall W5: Selective-Excision Birth-Manufacturing Countermodel
# and the Monotone Un-Birth Guard

Pure `Init` backend (no Mathlib), Lean 4.36.0, `autoImplicit false`.
No proof holes, no custom axioms, no compiler-trusted evaluation.

Null-noise model (exact, integer-weighted). An episode contributes `+1` bit of log-evidence
with null probability `1/3` and `-1` bit with null probability `2/3`, so the likelihood ratio
`2^(evidence)` has null mean `(1/3)·2 + (2/3)·(1/2) = 1`: pure noise, a fair e-process.
A length-`n` path has null weight `2^(#negative episodes)` out of the common denominator `3^n`.
A detector is level `α = 2^-k` when `2^k · nullMass ≤ 3^n`.

Main results.
* `ville_reach` — Ville's inequality, proved here for the null model, anytime form:
  the null mass of paths whose running evidence EVER reaches `k` bits is `≤ 3^n / 2^k`.
* `adaptive_excision_manufactures_birth_countermodel` — [OBSTRUCTION] the content-adaptive
  policy "excise every negative-evidence episode" turns pure null noise into births:
  at `n = 4`, `θ = 2` bits the false-birth mass jumps from `9/81` (valid, `≤ 1/4`) to `33/81`
  (invalid, `> 1/4`); at `θ = 1` bit it equals `1 - (2/3)^n` for every `n`, which breaks level
  `1/2` for every `n ≥ 2` and tends to one.
* `monotone_unbirth_guard_preserves_alpha` — the guarded status `born(l) && born(cold R l)`
  (excision may only lower net evidence / un-birth, never birth) keeps false-birth mass
  `≤ α` for EVERY revocation policy `R`, however content-adaptive, at every horizon.
* `guarded_projection_hot_eq_cold_unbirth` — the hot guarded projection (subtract stored
  provenance contributions) equals the cold guarded replay bit-for-bit, equals cold replay
  exactly on every originally-born skill (exact un-birth), never births, and is invariant
  under all `k!` episode orders.
* `guard_unique` — the guard is the ONLY status rule that both performs exact cold un-birth
  and never births; `guard_gap_iff` locates its disagreement with cold replay exactly on the
  manufactured-birth set.
-/

set_option autoImplicit false

namespace Jubilee.V7M29

/-! ## Part A — integer provenance ledger, hot and cold excision -/

theorem ifT {α : Type} {c : Prop} [d : Decidable c] {a b : α} (h : c) : ite c a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem ifF {α : Type} {c : Prop} [d : Decidable c] {a b : α} (h : ¬c) : ite c a b = b := by
  cases d with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

/-- One immutable provenance row: episode id and its integer log-evidence (bits). -/
structure Entry where
  id : Nat
  ev : Int
deriving DecidableEq, Repr

/-- Net evidence of a ledger. -/
def tot : List Entry → Int
  | [] => 0
  | e :: es => e.ev + tot es

/-- Stored contribution of the revoked rows. -/
def revokedTot (R : List Nat) : List Entry → Int
  | [] => 0
  | e :: es => (if e.id ∈ R then e.ev else 0) + revokedTot R es

def keepTot (R : List Nat) : List Entry → Int
  | [] => 0
  | e :: es => (if e.id ∈ R then 0 else e.ev) + keepTot R es

/-- Cold replay input: the ledger with revoked ids removed. -/
def cold (R : List Nat) : List Entry → List Entry
  | [] => []
  | e :: es => if e.id ∈ R then cold R es else e :: cold R es

/-- Hot update: subtract the exact stored contributions of the revoked rows. -/
def hotTot (R : List Nat) (l : List Entry) : Int := tot l - revokedTot R l

/-- Birth status at threshold `θ` bits. -/
def born (θ : Int) (l : List Entry) : Bool := decide (θ ≤ tot l)

def hotStatus (θ : Int) (R : List Nat) (l : List Entry) : Bool := decide (θ ≤ hotTot R l)

theorem split_tot (R : List Nat) (l : List Entry) :
    tot l = revokedTot R l + keepTot R l := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.id ∈ R
    · rw [tot, revokedTot, keepTot, ifT h, ifT h]; omega
    · rw [tot, revokedTot, keepTot, ifF h, ifF h]; omega

theorem keepTot_eq (R : List Nat) (l : List Entry) : keepTot R l = tot (cold R l) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.id ∈ R
    · rw [keepTot, cold, ifT h, ifT h]; omega
    · rw [keepTot, cold, ifF h, ifF h, tot]; omega

/-- Hot == Cold on the evidence ledger. -/
theorem hot_eq_cold (R : List Nat) (l : List Entry) : hotTot R l = tot (cold R l) := by
  have h1 := split_tot R l
  have h2 := keepTot_eq R l
  unfold hotTot; omega

theorem status_hot_eq_cold (θ : Int) (R : List Nat) (l : List Entry) :
    hotStatus θ R l = born θ (cold R l) := by
  unfold hotStatus born; rw [hot_eq_cold]

theorem tot_perm {l l' : List Entry} (h : l.Perm l') : tot l = tot l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [tot, tot]; omega
  | swap x y l => rw [tot, tot, tot, tot]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem keepTot_perm (R : List Nat) {l l' : List Entry} (h : l.Perm l') :
    keepTot R l = keepTot R l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [keepTot, keepTot]; omega
  | swap x y l => rw [keepTot, keepTot, keepTot, keepTot]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- `k!` order invariance of hot excision. -/
theorem hot_perm (R : List Nat) {l l' : List Entry} (h : l.Perm l') :
    hotTot R l = hotTot R l' := by
  rw [hot_eq_cold, hot_eq_cold, ← keepTot_eq, ← keepTot_eq]
  exact keepTot_perm R h

theorem revokedTot_nil (l : List Entry) : revokedTot [] l = 0 := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have hn : ¬ (e.id ∈ ([] : List Nat)) := fun hm => nomatch hm
    rw [revokedTot, ifF hn, ih]; rfl

theorem cold_nil (l : List Entry) : cold [] l = l := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have hn : ¬ (e.id ∈ ([] : List Nat)) := fun hm => nomatch hm
    rw [cold, ifF hn, ih]

/-! ## Part B — the Monotone Un-Birth Guard -/

/-- Guarded net evidence: excision may only LOWER the evidence of the original ledger. -/
def guardEv (R : List Nat) (l : List Entry) : Int := min (tot l) (tot (cold R l))

/-- Guarded (cold) status: born now AND still born after the cold replay. -/
def guardedBorn (θ : Int) (R : List Nat) (l : List Entry) : Bool :=
  born θ l && born θ (cold R l)

/-- Hot guarded projection: uses the hot subtraction instead of a replay. -/
def hotGuard (θ : Int) (R : List Nat) (l : List Entry) : Bool :=
  born θ l && hotStatus θ R l

theorem guardEv_le (R : List Nat) (l : List Entry) :
    guardEv R l ≤ tot l ∧ guardEv R l ≤ tot (cold R l) := by
  unfold guardEv; omega

/-- The guarded status is exactly a threshold test on the monotone guarded evidence. -/
theorem guardedBorn_eq_ev (θ : Int) (R : List Nat) (l : List Entry) :
    guardedBorn θ R l = decide (θ ≤ guardEv R l) := by
  unfold guardedBorn born guardEv
  by_cases h1 : θ ≤ tot l <;> by_cases h2 : θ ≤ tot (cold R l)
  · rw [decide_eq_true h1, decide_eq_true h2,
      decide_eq_true (show θ ≤ min (tot l) (tot (cold R l)) by omega)]; rfl
  · rw [decide_eq_true h1, decide_eq_false h2,
      decide_eq_false (show ¬ θ ≤ min (tot l) (tot (cold R l)) by omega)]; rfl
  · rw [decide_eq_false h1, decide_eq_true h2,
      decide_eq_false (show ¬ θ ≤ min (tot l) (tot (cold R l)) by omega)]; rfl
  · rw [decide_eq_false h1, decide_eq_false h2,
      decide_eq_false (show ¬ θ ≤ min (tot l) (tot (cold R l)) by omega)]; rfl

/-- The guard never retroactively births. -/
theorem guard_never_births (θ : Int) (R : List Nat) (l : List Entry)
    (h : guardedBorn θ R l = true) : born θ l = true := by
  unfold guardedBorn at h
  revert h
  generalize born θ l = a
  generalize born θ (cold R l) = b
  cases a <;> cases b <;> decide

/-- [OBSTRUCTION locus] The guard disagrees with plain cold replay exactly on manufactured
births: originally unborn, born after excision. -/
theorem guard_gap_iff (θ : Int) (R : List Nat) (l : List Entry) :
    guardedBorn θ R l ≠ born θ (cold R l) ↔
      (born θ l = false ∧ born θ (cold R l) = true) := by
  unfold guardedBorn
  generalize born θ l = a
  generalize born θ (cold R l) = b
  cases a <;> cases b <;> decide

/-- Uniqueness: any status rule that performs exact cold un-birth on born skills and never
births an unborn one IS the guard. -/
theorem guard_unique (θ : Int) (R : List Nat) (l : List Entry) (s : Bool)
    (hun : born θ l = true → s = born θ (cold R l))
    (hno : born θ l = false → s = false) :
    s = guardedBorn θ R l := by
  unfold guardedBorn
  cases hb : born θ l with
  | false => rw [hno hb]; rfl
  | true => rw [hun hb]; rfl

/-- Sequential guard over revocation batches (cumulative tombstones, running minimum). -/
def gseq (l : List Entry) (cur : List Nat) (acc : Int) : List (List Nat) → Int
  | [] => acc
  | R :: Rs => gseq l (cur ++ R) (min acc (tot (cold (cur ++ R) l))) Rs

/-- Monotone: no later batch can raise guarded evidence (un-birth is sticky). -/
theorem gseq_le (l : List Entry) (Rs : List (List Nat)) :
    ∀ (cur : List Nat) (acc : Int), gseq l cur acc Rs ≤ acc := by
  induction Rs with
  | nil => intro cur acc; exact Int.le_refl _
  | cons R Rs ih =>
    intro cur acc
    have h := ih (cur ++ R) (min acc (tot (cold (cur ++ R) l)))
    rw [gseq]; omega

theorem gseq_never_births (θ : Int) (l : List Entry) (Rs : List (List Nat))
    (h : θ ≤ gseq l [] (tot l) Rs) : born θ l = true := by
  have := gseq_le l Rs [] (tot l)
  unfold born; exact decide_eq_true (by omega)

/-! ## Part C — exact hot == cold guarded un-birth with provenance reversibility -/

/-- **Hot == Cold guarded un-birth.** (i) the hot guarded projection equals the cold guarded
replay; (ii) on every originally-born skill it equals the plain cold replay (exact un-birth);
(iii) it never births; (iv) it is invariant under every reordering (`k!`) of the episodes. -/
theorem guarded_projection_hot_eq_cold_unbirth (θ : Int) (R : List Nat) (l : List Entry) :
    hotGuard θ R l = guardedBorn θ R l ∧
    (born θ l = true → hotGuard θ R l = born θ (cold R l)) ∧
    (hotGuard θ R l = true → born θ l = true) ∧
    (∀ l' : List Entry, l.Perm l' → hotGuard θ R l' = hotGuard θ R l) := by
  have e : hotGuard θ R l = guardedBorn θ R l := by
    unfold hotGuard guardedBorn; rw [status_hot_eq_cold]
  refine ⟨e, ?_, ?_, ?_⟩
  · intro hb; rw [e]; unfold guardedBorn; rw [hb]; rfl
  · intro h; rw [e] at h; exact guard_never_births θ R l h
  · intro l' hp
    unfold hotGuard hotStatus born
    rw [tot_perm hp, hot_perm R hp]

/-- **Provenance reversibility.** Re-adding the stored contributions restores the original
evidence exactly; the empty revocation set is the identity on status and evidence. -/
theorem provenance_reversible (θ : Int) (R : List Nat) (l : List Entry) :
    hotTot R l + revokedTot R l = tot l ∧ hotGuard θ [] l = born θ l ∧
    guardEv [] l = tot l := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hotTot; omega
  · unfold hotGuard hotStatus hotTot born
    rw [revokedTot_nil, Int.sub_zero]
    cases decide (θ ≤ tot l) <;> rfl
  · unfold guardEv; rw [cold_nil]; omega

/-! ## Part D — exact null-noise model and Ville's inequality (anytime) -/

/-- Null mass of a predicate on length-`n` sign paths (`true` = `+1` bit, weight 1;
`false` = `-1` bit, weight 2), out of the common denominator `3^n`. -/
def nullMass : Nat → (List Bool → Bool) → Nat
  | 0, f => if f [] = true then 1 else 0
  | n + 1, f => nullMass n (fun p => f (true :: p)) + 2 * nullMass n (fun p => f (false :: p))

theorem nullMass_zero (f : List Bool → Bool) :
    nullMass 0 f = if f [] = true then 1 else 0 := rfl

theorem nullMass_succ (n : Nat) (f : List Bool → Bool) :
    nullMass (n + 1) f =
      nullMass n (fun p => f (true :: p)) + 2 * nullMass n (fun p => f (false :: p)) := rfl

theorem nullMass_mono : ∀ (n : Nat) (f g : List Bool → Bool),
    (∀ p, f p = true → g p = true) → nullMass n f ≤ nullMass n g
  | 0, f, g, h => by
    rw [nullMass_zero, nullMass_zero]
    by_cases hf : f [] = true
    · rw [ifT hf, ifT (h [] hf)]; exact Nat.le_refl _
    · rw [ifF hf]; exact Nat.zero_le _
  | n + 1, f, g, h => by
    have h1 := nullMass_mono n (fun p => f (true :: p)) (fun p => g (true :: p))
      (fun p hp => h _ hp)
    have h2 := nullMass_mono n (fun p => f (false :: p)) (fun p => g (false :: p))
      (fun p hp => h _ hp)
    rw [nullMass_succ, nullMass_succ]; omega

theorem nullMass_all : ∀ (n : Nat) (f : List Bool → Bool),
    (∀ p, f p = true) → nullMass n f = 3 ^ n
  | 0, f, h => by rw [nullMass_zero, ifT (h [])]
  | n + 1, f, h => by
    rw [nullMass_succ, nullMass_all n _ (fun p => h _), nullMass_all n _ (fun p => h _),
      Nat.pow_succ]
    omega

/-- Log-evidence of one episode. -/
def sgn (b : Bool) : Int := if b then 1 else -1

/-- The provenance ledger of a path, ids starting at `i`. -/
def ents : Nat → List Bool → List Entry
  | _, [] => []
  | i, b :: bs => ⟨i, sgn b⟩ :: ents (i + 1) bs

/-- Anytime alarm: the running evidence ever climbs `k` more bits. -/
def reach : Nat → List Bool → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, true :: bs => reach k bs
  | k + 1, false :: bs => reach (k + 2) bs

theorem reach_zero (p : List Bool) : reach 0 p = true := by
  cases p <;> rfl

theorem ville_arith (P A B T : Nat) (hA : P * A ≤ T) (hB : P * 2 ^ 2 * B ≤ T) :
    P * 2 * (A + 2 * B) ≤ T * 3 := by
  have e2 : (2 : Nat) ^ 2 = 4 := rfl
  rw [e2] at hB
  have e3 : P * 2 * (A + 2 * B) = 2 * (P * A) + 2 * (2 * (P * B)) := by
    rw [Nat.mul_add]; congr 1 <;> ac_rfl
  have e4 : P * 4 * B = 4 * (P * B) := by ac_rfl
  rw [e4] at hB
  rw [e3]; omega

/-- **Ville's inequality (anytime), exact.** Null mass of paths whose running evidence ever
gains `k` bits is at most `3^n / 2^k`. -/
theorem ville_reach : ∀ (n k : Nat), 2 ^ k * nullMass n (reach k) ≤ 3 ^ n
  | 0, 0 => by decide
  | 0, k + 1 => by
    have hr : reach (k + 1) [] = false := rfl
    have hz : nullMass 0 (reach (k + 1)) = 0 := by
      rw [nullMass_zero, ifF (by rw [hr]; decide)]
    rw [hz, Nat.mul_zero]; exact Nat.zero_le _
  | n + 1, 0 => by
    rw [nullMass_all (n + 1) (reach 0) reach_zero, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  | n + 1, k + 1 => by
    have hA := ville_reach n k
    have hB := ville_reach n (k + 2)
    have e1 : (fun p => reach (k + 1) (true :: p)) = reach k := funext fun _ => rfl
    have e2 : (fun p => reach (k + 1) (false :: p)) = reach (k + 2) := funext fun _ => rfl
    rw [nullMass_succ, e1, e2, Nat.pow_succ, Nat.pow_succ 3 n]
    rw [Nat.pow_add] at hB
    exact ville_arith _ _ _ _ hA hB

/-- Final-horizon birth implies the anytime alarm. -/
theorem tot_ents_reach : ∀ (p : List Bool) (i k : Nat),
    (k : Int) ≤ tot (ents i p) → reach k p = true
  | [], i, k, h => by
    cases k with
    | zero => rfl
    | succ k =>
      have ht : tot (ents i []) = 0 := rfl
      exfalso; omega
  | b :: bs, i, k, h => by
    cases k with
    | zero => exact reach_zero _
    | succ k =>
      have ht : tot (ents i (b :: bs)) = sgn b + tot (ents (i + 1) bs) := rfl
      cases b with
      | true =>
        have hs : sgn true = 1 := rfl
        exact tot_ents_reach bs (i + 1) k (by omega)
      | false =>
        have hs : sgn false = -1 := rfl
        exact tot_ents_reach bs (i + 1) (k + 2) (by omega)

/-- The honest (un-excised) ledger is a valid level-`2^-k` detector on pure noise. -/
theorem honest_alpha (n k : Nat) :
    2 ^ k * nullMass n (fun p => born (k : Int) (ents 0 p)) ≤ 3 ^ n := by
  have hm : nullMass n (fun p => born (k : Int) (ents 0 p)) ≤ nullMass n (reach k) :=
    nullMass_mono n _ _ (fun p hp => tot_ents_reach p 0 k (of_decide_eq_true hp))
  exact Nat.le_trans (Nat.mul_le_mul_left _ hm) (ville_reach n k)

/-- **Monotone Un-Birth Guard preserves α.** For EVERY revocation policy `R` — an arbitrary,
content-adaptive function of the whole null path — the guarded false-birth mass is at most
`α = 2^-k` at every horizon `n`. -/
theorem monotone_unbirth_guard_preserves_alpha (n k : Nat) (R : List Bool → List Nat) :
    2 ^ k * nullMass n (fun p => guardedBorn (k : Int) (R p) (ents 0 p)) ≤ 3 ^ n := by
  have hm : nullMass n (fun p => guardedBorn (k : Int) (R p) (ents 0 p))
      ≤ nullMass n (reach k) :=
    nullMass_mono n _ _ (fun p hp =>
      tot_ents_reach p 0 k (of_decide_eq_true (guard_never_births _ _ _ hp)))
  exact Nat.le_trans (Nat.mul_le_mul_left _ hm) (ville_reach n k)

/-- The hot guarded projection inherits the same `α` bound (via hot == cold). -/
theorem hot_guard_preserves_alpha (n k : Nat) (R : List Bool → List Nat) :
    2 ^ k * nullMass n (fun p => hotGuard (k : Int) (R p) (ents 0 p)) ≤ 3 ^ n := by
  have e : (fun p => hotGuard (k : Int) (R p) (ents 0 p))
      = (fun p => guardedBorn (k : Int) (R p) (ents 0 p)) :=
    funext fun p => (guarded_projection_hot_eq_cold_unbirth _ _ _).1
  rw [e]; exact monotone_unbirth_guard_preserves_alpha n k R

/-! ## Part E — content-adaptive excision manufactures births from pure noise -/

/-- The content-adaptive attack: revoke exactly the negative-evidence episodes. -/
def negIds : Nat → List Bool → List Nat
  | _, [] => []
  | i, b :: bs => if b then negIds (i + 1) bs else i :: negIds (i + 1) bs

def posCount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + posCount bs

theorem posCount_true (p : List Bool) : posCount (true :: p) = 1 + posCount p := rfl

theorem posCount_false (p : List Bool) : posCount (false :: p) = posCount p := by
  show 0 + posCount p = posCount p
  exact Nat.zero_add _

theorem ents_id_ge : ∀ (p : List Bool) (i : Nat) (e : Entry), e ∈ ents i p → i ≤ e.id
  | [], _, _, h => nomatch h
  | b :: bs, i, e, h => by
    cases h with
    | head => exact Nat.le_refl _
    | tail _ h' =>
      have := ents_id_ge bs (i + 1) e h'
      omega

theorem negIds_ge : ∀ (p : List Bool) (i j : Nat), j ∈ negIds i p → i ≤ j
  | [], _, _, h => nomatch h
  | b :: bs, i, j, h => by
    cases b with
    | true =>
      have := negIds_ge bs (i + 1) j h
      omega
    | false =>
      cases h with
      | head => exact Nat.le_refl _
      | tail _ h' =>
        have := negIds_ge bs (i + 1) j h'
        omega

theorem cold_skip (j : Nat) (R : List Nat) :
    ∀ l : List Entry, (∀ e ∈ l, e.id ≠ j) → cold (j :: R) l = cold R l
  | [], _ => rfl
  | e :: es, h => by
    have hj : e.id ≠ j := h e (List.Mem.head _)
    have ih := cold_skip j R es (fun x hx => h x (List.Mem.tail _ hx))
    by_cases hR : e.id ∈ R
    · have hjR : e.id ∈ j :: R := List.Mem.tail _ hR
      rw [cold, ifT hjR, cold, ifT hR, ih]
    · have hjR : ¬ (e.id ∈ j :: R) := by
        intro hm
        cases hm with
        | head => exact hj rfl
        | tail _ hm' => exact hR hm'
      rw [cold, ifF hjR, cold, ifF hR, ih]

/-- Excising the negative episodes leaves exactly the positive count as evidence. -/
theorem cold_negIds : ∀ (p : List Bool) (i : Nat),
    tot (cold (negIds i p) (ents i p)) = (posCount p : Int)
  | [], _ => rfl
  | b :: bs, i => by
    have ih := cold_negIds bs (i + 1)
    have hfar : ∀ e ∈ ents (i + 1) bs, e.id ≠ i := by
      intro e he
      have := ents_id_ge bs (i + 1) e he
      omega
    cases b with
    | true =>
      have hn : ¬ (i ∈ negIds (i + 1) bs) := by
        intro hm
        have := negIds_ge bs (i + 1) i hm
        omega
      show tot (cold (negIds (i + 1) bs) (⟨i, sgn true⟩ :: ents (i + 1) bs)) = _
      rw [cold, ifF hn, tot, ih, posCount_true]
      show (1 : Int) + (posCount bs : Int) = ((1 + posCount bs : Nat) : Int)
      omega
    | false =>
      have hm : i ∈ i :: negIds (i + 1) bs := List.Mem.head _
      show tot (cold (i :: negIds (i + 1) bs) (⟨i, sgn false⟩ :: ents (i + 1) bs)) = _
      rw [cold, ifT hm, cold_skip i _ _ hfar, ih, posCount_false]

theorem excised_born_iff (k : Nat) (p : List Bool) :
    born (k : Int) (cold (negIds 0 p) (ents 0 p)) = decide (k ≤ posCount p) := by
  unfold born
  rw [cold_negIds]
  by_cases h : k ≤ posCount p
  · rw [decide_eq_true h, decide_eq_true (show (k : Int) ≤ (posCount p : Int) by omega)]
  · rw [decide_eq_false h, decide_eq_false (show ¬ (k : Int) ≤ (posCount p : Int) by omega)]

/-- At one bit, the excised false-birth mass is exactly `3^n - 2^n`, i.e. `1 - (2/3)^n`. -/
theorem excised_mass_one_bit : ∀ n : Nat,
    nullMass n (fun p => decide (1 ≤ posCount p)) + 2 ^ n = 3 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := excised_mass_one_bit n
    have e1 : nullMass n (fun p => decide (1 ≤ posCount (true :: p))) = 3 ^ n :=
      nullMass_all n _ (fun p => decide_eq_true (by rw [posCount_true]; omega))
    have e2 : (fun p => decide (1 ≤ posCount (false :: p)))
        = (fun p => decide (1 ≤ posCount p)) :=
      funext fun p => by rw [posCount_false]
    rw [nullMass_succ, e1, e2, Nat.pow_succ, Nat.pow_succ]
    omega

theorem pow_gap : ∀ n : Nat, 2 * 2 ^ (n + 2) < 3 ^ (n + 2)
  | 0 => by decide
  | n + 1 => by
    have ih := pow_gap n
    show 2 * 2 ^ ((n + 2) + 1) < 3 ^ ((n + 2) + 1)
    rw [Nat.pow_succ 2 (n + 2), Nat.pow_succ 3 (n + 2)]
    omega

def attackPath : List Bool := [false, true, false, true, true]

/-- **[OBSTRUCTION / COUNTERMODEL] Content-adaptive excision manufactures births from pure
null noise.** (i) one null path: unborn at θ = 2, born after excising its negative episodes;
(ii) exact null masses at n = 4, θ = 2 bits (α = 1/4): honest 9/81 (valid), excised 33/81
(invalid), guarded 9/81; (iii) at θ = 1 bit the excised false-birth mass is `1 - (2/3)^n` for
every `n`, violating level 1/2 for every `n ≥ 2`. Hence the monotone guard hypothesis of
`monotone_unbirth_guard_preserves_alpha` cannot be dropped. -/
theorem adaptive_excision_manufactures_birth_countermodel :
    (born 2 (ents 0 attackPath) = false ∧
      born 2 (cold (negIds 0 attackPath) (ents 0 attackPath)) = true ∧
      guardedBorn 2 (negIds 0 attackPath) (ents 0 attackPath) = false) ∧
    (nullMass 4 (fun p => born 2 (ents 0 p)) = 9 ∧
      nullMass 4 (fun p => born 2 (cold (negIds 0 p) (ents 0 p))) = 33 ∧
      nullMass 4 (fun p => guardedBorn 2 (negIds 0 p) (ents 0 p)) = 9 ∧
      2 ^ 2 * 9 ≤ 3 ^ 4 ∧ ¬ (2 ^ 2 * 33 ≤ 3 ^ 4)) ∧
    (∀ n : Nat, nullMass n (fun p => born 1 (cold (negIds 0 p) (ents 0 p))) + 2 ^ n = 3 ^ n) ∧
    (∀ n : Nat, 2 ≤ n →
      ¬ (2 ^ 1 * nullMass n (fun p => born 1 (cold (negIds 0 p) (ents 0 p))) ≤ 3 ^ n)) := by
  have hfun : (fun p => born ((1 : Nat) : Int) (cold (negIds 0 p) (ents 0 p)))
      = (fun p => decide (1 ≤ posCount p)) :=
    funext fun p => excised_born_iff 1 p
  have hmass : ∀ n : Nat,
      nullMass n (fun p => born 1 (cold (negIds 0 p) (ents 0 p))) + 2 ^ n = 3 ^ n := by
    intro n
    have := excised_mass_one_bit n
    rw [← hfun] at this
    exact this
  refine ⟨by decide, by decide, hmass, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := hmass (m + 2)
  have h2 := pow_gap m
  rw [Nat.pow_one]
  omega

/-- [OBSTRUCTION] Unguarded excision is not monotone: it can raise net evidence. -/
theorem unguarded_not_monotone :
    tot (ents 0 attackPath) < tot (cold (negIds 0 attackPath) (ents 0 attackPath)) ∧
    guardEv (negIds 0 attackPath) (ents 0 attackPath) = tot (ents 0 attackPath) := by
  decide

/-! ## Part F — concrete nontrivial realizability witnesses -/

def demo : List Entry := [⟨1, 3⟩, ⟨2, 2⟩, ⟨3, 1⟩]

/-- [WITNESS 1] Genuine guarded un-birth with hot == cold at every step: born at θ = 4,
survives revoking episode 2, un-born after revoking 1 and 2, restored exactly by re-adding the
stored contributions; reversed arrival order gives identical results. -/
theorem unbirth_witness :
    born 4 demo = true ∧
    hotGuard 4 [2] demo = true ∧ guardedBorn 4 [2] demo = true ∧
    hotGuard 4 [1, 2] demo = false ∧ guardedBorn 4 [1, 2] demo = false ∧
    born 4 (cold [1, 2] demo) = false ∧
    hotTot [1, 2] demo = tot (cold [1, 2] demo) ∧
    hotTot [1, 2] demo + revokedTot [1, 2] demo = tot demo ∧
    hotGuard 4 [1, 2] demo.reverse = false ∧ hotGuard 4 [2] demo.reverse = true := by
  decide

def ledgerB : List Entry := [⟨1, -3⟩, ⟨2, 2⟩, ⟨3, -3⟩, ⟨4, 2⟩, ⟨5, 2⟩, ⟨6, 4⟩]

/-- [WITNESS 2] Sequential batches: a born skill (net 4 ≥ 4) whose cold replay would RISE
after excising its negative rows stays born only as the original, and a later un-birth
(excising the strongest row) is sticky — no subsequent batch revives it. -/
theorem sequential_witness :
    born 4 ledgerB = true ∧
    gseq ledgerB [] (tot ledgerB) [[1, 3]] = 4 ∧
    tot (cold [1, 3] ledgerB) = 10 ∧
    gseq ledgerB [] (tot ledgerB) [[1, 3], [6]] = 4 ∧
    gseq ledgerB [] (tot ledgerB) [[6]] = 0 ∧
    gseq ledgerB [] (tot ledgerB) [[6], [1, 3]] = 0 ∧
    tot (cold [6, 1, 3] ledgerB) = 6 := by
  decide

/-- [WITNESS 3] The Ville bound is non-vacuous and the guard bound is attained by the
honest ledger: at n = 3, k = 1 the anytime alarm has mass 11 (2·11 ≤ 27) and the guarded
excision attack has the same mass 7 as the honest final detector, while the unguarded
excision attack has mass 19 (2·19 > 27). -/
theorem ville_witness :
    nullMass 3 (reach 1) = 11 ∧ 2 ^ 1 * 11 ≤ 3 ^ 3 ∧
    nullMass 3 (fun p => born 1 (ents 0 p)) = 7 ∧
    nullMass 3 (fun p => guardedBorn 1 (negIds 0 p) (ents 0 p)) = 7 ∧
    nullMass 3 (fun p => born 1 (cold (negIds 0 p) (ents 0 p))) = 19 ∧ ¬ (2 ^ 1 * 19 ≤ 3 ^ 3) := by
  decide

end Jubilee.V7M29

#print axioms Jubilee.V7M29.hot_eq_cold
#print axioms Jubilee.V7M29.hot_perm
#print axioms Jubilee.V7M29.guardedBorn_eq_ev
#print axioms Jubilee.V7M29.guard_never_births
#print axioms Jubilee.V7M29.guard_gap_iff
#print axioms Jubilee.V7M29.guard_unique
#print axioms Jubilee.V7M29.gseq_le
#print axioms Jubilee.V7M29.gseq_never_births
#print axioms Jubilee.V7M29.guarded_projection_hot_eq_cold_unbirth
#print axioms Jubilee.V7M29.provenance_reversible
#print axioms Jubilee.V7M29.ville_reach
#print axioms Jubilee.V7M29.honest_alpha
#print axioms Jubilee.V7M29.monotone_unbirth_guard_preserves_alpha
#print axioms Jubilee.V7M29.hot_guard_preserves_alpha
#print axioms Jubilee.V7M29.cold_negIds
#print axioms Jubilee.V7M29.excised_mass_one_bit
#print axioms Jubilee.V7M29.adaptive_excision_manufactures_birth_countermodel
#print axioms Jubilee.V7M29.unguarded_not_monotone
#print axioms Jubilee.V7M29.unbirth_witness
#print axioms Jubilee.V7M29.sequential_witness
#print axioms Jubilee.V7M29.ville_witness