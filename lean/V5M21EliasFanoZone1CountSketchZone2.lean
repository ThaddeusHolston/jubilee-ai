import Mathlib

/-!
# V5-M21 — Succinct History-Independent Elias–Fano Zone-1 Vault & Deletable Count-Sketch Zone-2

Jubilee AI v5.0, Operation Complete Horizon, Stage-2 miner `V5-M21` (Pillar 4, Claude slot 11/21).
Lean 4.36.0 + Mathlib. No proof holes, no added axioms, no native (compiler-trusted) evaluation,
no compiler overrides.
Large numeric facts are checked by the kernel (`decide +kernel`, GMP-accelerated `Nat`
arithmetic) after rewriting `Nat.choose` to `descFactorial / factorial`; nothing over 64 bits is
handed to `omega`.

Map (all names are in namespace `V5M21`):

§1 Elias–Fano Zone-1 code
* `lowBits_spec`   — `l = lowBits U k` is exactly `⌈log₂ ⌈U/k⌉⌉`: `U ≤ k·2^x ↔ l ≤ x`.
* `unary_injective`, `unary_length` — the upper-bits unary code.
* `efSize_eq`      — the real code length is `efBits U k = k·l + k + ⌈U/2^l⌉`.
* `ef_size_le`     — **`efBits U k ≤ k·(⌈log₂(U/k)⌉ + 2)`**.
* `ef_injective`   — the code is uniquely decodable on sorted record lists (an exact code).
* `stream_canonical`, `stream_history_independent` — the streaming (insert/erase) Zone-1 list
  is always the canonical sort of the live set, so the EF image is a function of the live set:
  **Hot == Cold** for Zone 1.
§2 Capacity at the deployed budget (`U = 655,360,000`, `B_rev = 6,144` bytes = 49,152 bits)
* `ef_capacity_6144` — EF fits `k` live records **iff** `k ≤ 2,395` (exact EF capacity).
* `zone1_kstar_6144` — information-theoretic Zone-1 capacity `k* = 2,530`
  (`V(U,2530) ≤ 2^49152 < V(U,2531)`).
* `ef_overhead_1024`, `ef_overhead_2395` — EF is within `2k` bits of `log₂ V(U,k)`.
§3 Deletable count-sketch Zone 2 (`Sketch N K = Sym (Option (Fin N)) K`)
* `sketch_card`    — exact state count `C(N+K, K)`.
* `sketch_counts_injective` — a state is exactly its per-cell count vector (no slack, no aliasing).
* `sketch_hot_eq_cold`, `sketch_perm_invariant`, `sketch_delete_exact` — lawful histories with
  equal net counts give identical states; deletion is exact.
* `sIns_full_refuses` — at saturation the sketch refuses, never overwrites.
* `bitmap_not_deletable` — the `N`-bit bitmap admits no exact delete (sharpness).
* `sketch_price_64_10000` — concrete price: `2^554 < C(10064,64) ≤ 2^555` vs a 64-bit bitmap.
§4 Revocation trilemma and lawful logged demotion
* `revocation_trilemma`, `trilemma_6144` — no exact, refusal-free, demotion-free scheme stores
  every `(k*+1)`-record live set within `B_rev`.
* `gate_refuses`, `gate_admits`, `vrun_card_le` — fail-closed admission gate.
* `demote_frame`, `demote_comm`, `demote_perm` — demotion is logged, touches no other Zone-1
  record, and is order-invariant.
* `vault_hot_eq_cold` — with headroom, insert-then-delete of a revocable record is invisible in
  every field (Zone 1, Zone 2, log); `capacity_interference` shows the headroom hypothesis is
  necessary.
§5 Realizability witnesses (non-vacuity)
* `ef_witness`, `vault_witness`, `sketch_witness`, `m21_realizability`.
-/

namespace V5M21

open Finset

/-! ## §1 Elias–Fano Zone-1 code -/

/-- `⌈n / d⌉` (for `d ≥ 1`). -/
def ceilDiv (n d : ℕ) : ℕ := (n + d - 1) / d

theorem le_mul_ceilDiv {n d : ℕ} (hd : 0 < d) : n ≤ d * ceilDiv n d := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) hd
  omega

theorem ceilDiv_le_iff {n d m : ℕ} (hd : 0 < d) : ceilDiv n d ≤ m ↔ n ≤ d * m := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul_add_pred hd]
  omega

/-- Number of low bits per record: `lowBits U k = ⌈log₂ ⌈U/k⌉⌉ = ⌈log₂ (U/k)⌉`. -/
def lowBits (U k : ℕ) : ℕ := Nat.clog 2 (ceilDiv U k)

/-- **Characterisation of the low-bit width.** `lowBits U k` is the least `x` with `U ≤ k·2^x`. -/
theorem lowBits_spec {U k x : ℕ} (hk : 0 < k) : U ≤ k * 2 ^ x ↔ lowBits U k ≤ x := by
  rw [lowBits, Nat.clog_le_iff_le_pow (by norm_num), ceilDiv_le_iff hk]

theorem lowBits_eq {U k l : ℕ} (hk : 0 < k) (h1 : U ≤ k * 2 ^ (l + 1)) (h2 : ¬ U ≤ k * 2 ^ l) :
    lowBits U k = l + 1 := by
  have a := (lowBits_spec hk).1 h1
  have b : ¬ lowBits U k ≤ l := fun h => h2 ((lowBits_spec hk).2 h)
  omega

/-- Number of high buckets `⌈U / 2^l⌉`. -/
def buckets (U l : ℕ) : ℕ := ceilDiv U (2 ^ l)

/-- Exact bit length of the Elias–Fano image of `k` records from `[0, U)`. -/
def efBits (U k : ℕ) : ℕ := k * lowBits U k + k + buckets U (lowBits U k)

theorem buckets_le {U k : ℕ} (hk : 0 < k) : buckets U (lowBits U k) ≤ k := by
  have h := (lowBits_spec (U := U) hk).2 le_rfl
  unfold buckets
  rw [ceilDiv_le_iff (by positivity), mul_comm]
  exact h

/-- **Elias–Fano size bound.** `efBits U k ≤ k · (⌈log₂(U/k)⌉ + 2)`. -/
theorem ef_size_le {U k : ℕ} (hk : 0 < k) : efBits U k ≤ k * (lowBits U k + 2) := by
  have := buckets_le (U := U) hk
  unfold efBits
  nlinarith

/-- Unary code of a count vector: `c` ones then a zero, per bucket. -/
def unary : List ℕ → List Bool
  | [] => []
  | c :: cs => List.replicate c true ++ false :: unary cs

theorem unary_length (cs : List ℕ) : (unary cs).length = cs.sum + cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [unary, List.length_append, List.length_replicate,
      List.length_cons, ih, List.sum_cons]; omega

theorem rep_false_inj {a b : ℕ} {s t : List Bool}
    (h : List.replicate a true ++ false :: s = List.replicate b true ++ false :: t) :
    a = b ∧ s = t := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at h
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by rw [h1], h2⟩

theorem unary_injective : Function.Injective unary := by
  intro cs
  induction cs with
  | nil =>
    intro ds h
    cases ds with
    | nil => rfl
    | cons d ds => simp [unary] at h
  | cons c cs ih =>
    intro ds h
    cases ds with
    | nil => simp [unary] at h
    | cons d ds =>
      obtain ⟨h1, h2⟩ := rep_false_inj h
      rw [h1, ih h2]

/-- Low parts (each `< 2^l`, written in `l` bits). -/
def efLows (l : ℕ) (xs : List ℕ) : List ℕ := xs.map (· % 2 ^ l)
/-- High parts (bucket indices). -/
def efHighs (l : ℕ) (xs : List ℕ) : List ℕ := xs.map (· / 2 ^ l)
/-- Bucket occupancy counts. -/
def efCounts (H l : ℕ) (xs : List ℕ) : List ℕ := (List.range H).map (fun b => (efHighs l xs).count b)

/-- **Elias–Fano encoder** of a sorted record list over universe `[0, U)`:
(low parts, unary upper bitvector). -/
def efEncode (U : ℕ) (xs : List ℕ) : List ℕ × List Bool :=
  (efLows (lowBits U xs.length) xs,
    unary (efCounts (buckets U (lowBits U xs.length)) (lowBits U xs.length) xs))

/-- Bit length of an EF image: `l` bits per low part plus the upper bitvector. -/
def efSize (U : ℕ) (xs : List ℕ) : ℕ :=
  (efEncode U xs).1.length * lowBits U xs.length + (efEncode U xs).2.length

theorem efLows_lt (l : ℕ) (xs : List ℕ) : ∀ y ∈ efLows l xs, y < 2 ^ l := by
  intro y hy
  simp only [efLows, List.mem_map] at hy
  obtain ⟨x, -, rfl⟩ := hy
  exact Nat.mod_lt _ (by positivity)

theorem high_lt_buckets {U l x : ℕ} (hx : x < U) : x / 2 ^ l < buckets U l := by
  have h := le_mul_ceilDiv (n := U) (d := 2 ^ l) (by positivity)
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  unfold buckets
  rw [mul_comm]
  omega

theorem sum_indicator_zero (a H : ℕ) (ha : H ≤ a) :
    ((List.range H).map (fun b => if a = b then 1 else 0)).sum = 0 := by
  induction H with
  | zero => rfl
  | succ H ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs <;> omega

theorem sum_indicator_one (a H : ℕ) (ha : a < H) :
    ((List.range H).map (fun b => if a = b then 1 else 0)).sum = 1 := by
  induction H with
  | zero => omega
  | succ H ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases h : a = H
    · subst h
      rw [sum_indicator_zero a a le_rfl]
      simp
    · rw [ih (by omega)]
      split_ifs
      omega

theorem sum_counts {H : ℕ} (hs : List ℕ) (hH : ∀ h ∈ hs, h < H) :
    ((List.range H).map (fun b => hs.count b)).sum = hs.length := by
  induction hs with
  | nil => simp
  | cons a t ih =>
    have ht : ∀ h ∈ t, h < H := fun h hh => hH h (List.mem_cons_of_mem a hh)
    have e : (fun b => (a :: t).count b) = (fun b => t.count b + (if a = b then 1 else 0)) := by
      funext b
      rw [List.count_cons]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [e, List.sum_map_add, ih ht, sum_indicator_one a H (hH a List.mem_cons_self)]
    simp

/-- **Exact code length.** For records in `[0, U)` the EF image has exactly `efBits U k` bits. -/
theorem efSize_eq {U : ℕ} (xs : List ℕ) (hxU : ∀ x ∈ xs, x < U) :
    efSize U xs = efBits U xs.length := by
  unfold efSize efEncode efBits
  simp only [unary_length, efLows, efCounts, List.length_map, List.length_range]
  have hh : ∀ h ∈ efHighs (lowBits U xs.length) xs, h < buckets U (lowBits U xs.length) := by
    intro h hh
    simp only [efHighs, List.mem_map] at hh
    obtain ⟨x, hx, rfl⟩ := hh
    exact high_lt_buckets (hxU x hx)
  rw [sum_counts _ hh]
  simp [efHighs]
  ring

theorem eq_of_div_mod {d : ℕ} : ∀ {xs ys : List ℕ},
    xs.map (· / d) = ys.map (· / d) → xs.map (· % d) = ys.map (· % d) → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    have hx := Nat.div_add_mod x d
    have hy := Nat.div_add_mod y d
    rw [h1.1, h2.1] at hx
    rw [eq_of_div_mod h1.2 h2.2]
    exact congrArg (· :: ys) (hx.symm.trans hy)

/-- **Elias–Fano is an exact (uniquely decodable) code** on sorted record lists of equal length
over `[0, U)`. -/
theorem ef_injective {U : ℕ} {xs ys : List ℕ}
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) (hlen : xs.length = ys.length)
    (hxU : ∀ x ∈ xs, x < U) (hyU : ∀ y ∈ ys, y < U)
    (h : efEncode U xs = efEncode U ys) : xs = ys := by
  unfold efEncode at h
  rw [← hlen] at h
  set l := lowBits U xs.length with hl
  set H := buckets U l
  obtain ⟨hlow, hup⟩ := Prod.mk.inj h
  have hc := unary_injective hup
  unfold efCounts at hc
  rw [List.map_inj_left] at hc
  have hHx : ∀ h ∈ efHighs l xs, h < H := by
    intro h hh
    simp only [efHighs, List.mem_map] at hh
    obtain ⟨x, hx', rfl⟩ := hh
    exact high_lt_buckets (hxU x hx')
  have hHy : ∀ h ∈ efHighs l ys, h < H := by
    intro h hh
    simp only [efHighs, List.mem_map] at hh
    obtain ⟨x, hx', rfl⟩ := hh
    exact high_lt_buckets (hyU x hx')
  have hperm : List.Perm (efHighs l xs) (efHighs l ys) := by
    rw [List.perm_iff_count]
    intro b
    by_cases hb : b < H
    · exact hc b (List.mem_range.2 hb)
    · rw [List.count_eq_zero.2 (fun hm => hb (hHx b hm)),
        List.count_eq_zero.2 (fun hm => hb (hHy b hm))]
  have sx : (efHighs l xs).Pairwise (· ≤ ·) :=
    List.pairwise_map.2 (hx.imp fun hab => Nat.div_le_div_right hab)
  have sy : (efHighs l ys).Pairwise (· ≤ ·) :=
    List.pairwise_map.2 (hy.imp fun hab => Nat.div_le_div_right hab)
  have hhigh : efHighs l xs = efHighs l ys := hperm.eq_of_pairwise' sx sy
  exact eq_of_div_mod hhigh hlow

/-! ### Streaming maintenance is history-independent -/

/-- One streaming Zone-1 update on the sorted record list: `true` = insert, `false` = erase. -/
def streamStep (L : List ℕ) : Bool × ℕ → List ℕ
  | (true, a) => if a ∈ L then L else L.orderedInsert (· ≤ ·) a
  | (false, a) => L.erase a

/-- The live set denoted by a stream of updates. -/
def liveStep (S : Finset ℕ) : Bool × ℕ → Finset ℕ
  | (true, a) => insert a S
  | (false, a) => S.erase a

def stream (ops : List (Bool × ℕ)) : List ℕ := ops.foldl streamStep []
def live (ops : List (Bool × ℕ)) : Finset ℕ := ops.foldl liveStep ∅

theorem streamStep_inv (L : List ℕ) (op : Bool × ℕ) (hs : L.Pairwise (· ≤ ·)) (hn : L.Nodup) :
    (streamStep L op).Pairwise (· ≤ ·) ∧ (streamStep L op).Nodup ∧
      (streamStep L op).toFinset = liveStep L.toFinset op := by
  obtain ⟨b, a⟩ := op
  cases b with
  | true =>
    simp only [streamStep, liveStep]
    by_cases ha : a ∈ L
    · simp only [ha, ite_true]
      exact ⟨hs, hn, by rw [Finset.insert_eq_of_mem (List.mem_toFinset.2 ha)]⟩
    · simp only [ha, ite_false]
      have hp := List.perm_orderedInsert (· ≤ ·) a L
      refine ⟨hs.orderedInsert a L, hp.nodup_iff.2 (List.nodup_cons.2 ⟨ha, hn⟩), ?_⟩
      rw [List.toFinset_eq_of_perm _ _ hp, List.toFinset_cons]
  | false =>
    simp only [streamStep, liveStep]
    refine ⟨hs.sublist List.erase_sublist, hn.erase a, ?_⟩
    ext x
    simp only [List.mem_toFinset, Finset.mem_erase]
    rw [hn.mem_erase_iff]

theorem stream_inv (ops : List (Bool × ℕ)) :
    ∀ L : List ℕ, L.Pairwise (· ≤ ·) → L.Nodup →
      (ops.foldl streamStep L).Pairwise (· ≤ ·) ∧ (ops.foldl streamStep L).Nodup ∧
        (ops.foldl streamStep L).toFinset = ops.foldl liveStep L.toFinset := by
  induction ops with
  | nil => intro L hs hn; exact ⟨hs, hn, rfl⟩
  | cons op ops ih =>
    intro L hs hn
    obtain ⟨a, b, c⟩ := streamStep_inv L op hs hn
    have := ih _ a b
    simp only [List.foldl_cons]
    rw [← c]
    exact this

/-- **Streaming = canonical.** The incrementally maintained Zone-1 list is always the canonical
sorted list of the live set, whatever the order of inserts and deletions. -/
theorem stream_canonical (ops : List (Bool × ℕ)) :
    stream ops = (live ops).sort (· ≤ ·) := by
  obtain ⟨hs, hn, ht⟩ := stream_inv ops [] List.Pairwise.nil List.nodup_nil
  rw [List.toFinset_nil] at ht
  have hs' : ((live ops).sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hperm : List.Perm (stream ops) ((live ops).sort (· ≤ ·)) := by
    apply (List.perm_ext_iff_of_nodup hn (Finset.sort_nodup _ _)).2
    intro x
    rw [Finset.mem_sort, live, ← ht, List.mem_toFinset]
  exact hperm.eq_of_pairwise' hs hs'

/-- Zone-1 image of a live set: EF code of its canonical sort. -/
def z1Image (U : ℕ) (S : Finset ℕ) : List ℕ × List Bool := efEncode U (S.sort (· ≤ ·))

/-- **Hot == Cold for the streaming EF vault.** Two update histories with the same live set
produce bit-identical EF images (so `DelSHA = 0`). -/
theorem stream_history_independent (U : ℕ) (ops ops' : List (Bool × ℕ))
    (h : live ops = live ops') : efEncode U (stream ops) = efEncode U (stream ops') := by
  rw [stream_canonical, stream_canonical, h]

/-- Deletion form: insert-then-erase of a fresh record leaves the EF image of the
remaining history untouched. -/
theorem stream_delete_exact (U a : ℕ) (pre mid : List (Bool × ℕ))
    (hfresh : a ∉ live (pre ++ mid)) (hmid : ∀ op ∈ mid, op.2 ≠ a) :
    efEncode U (stream (pre ++ (true, a) :: mid ++ [(false, a)])) =
      efEncode U (stream (pre ++ mid)) := by
  apply stream_history_independent
  -- live sets agree
  have key : ∀ (m : List (Bool × ℕ)) (S : Finset ℕ), (∀ op ∈ m, op.2 ≠ a) → a ∉ m.foldl liveStep S →
      (m.foldl liveStep (insert a S)) = insert a (m.foldl liveStep S) := by
    intro m
    induction m with
    | nil => intro S _ _; rfl
    | cons op m ih =>
      intro S hm ha
      obtain ⟨b, c⟩ := op
      have hc : c ≠ a := hm (b, c) List.mem_cons_self
      have hm' : ∀ op ∈ m, op.2 ≠ a := fun op h => hm op (List.mem_cons_of_mem _ h)
      cases b with
      | true =>
        simp only [List.foldl_cons, liveStep] at ha ⊢
        rw [Finset.insert_comm]
        exact ih _ hm' ha
      | false =>
        simp only [List.foldl_cons, liveStep] at ha ⊢
        rw [Finset.erase_insert_of_ne hc.symm]
        exact ih _ hm' ha
  simp only [live, List.foldl_append, List.foldl_cons, List.foldl_nil, liveStep] at hfresh ⊢
  rw [key mid _ hmid hfresh, Finset.erase_insert hfresh]

/-! ## §2 Capacity at the deployed Zone-1 budget -/

/-- Information-theoretic Zone-1 state count: number of live sets of `≤ k` records from `U`. -/
def Vbin (U k : ℕ) : ℕ := ∑ j ∈ range (k + 1), U.choose j

theorem choose_mono_half {U j k : ℕ} (hjk : j ≤ k) (hk : k ≤ U / 2) : U.choose j ≤ U.choose k := by
  induction k with
  | zero => rw [Nat.le_zero.1 hjk]
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    · rw [show j = k + 1 by omega]

theorem Vbin_le {U k : ℕ} (hk : k ≤ U / 2) : Vbin U k ≤ (k + 1) * U.choose k := by
  unfold Vbin
  calc ∑ j ∈ range (k + 1), U.choose j ≤ ∑ _j ∈ range (k + 1), U.choose k :=
        Finset.sum_le_sum fun j hj => choose_mono_half (by simpa [Nat.lt_succ_iff] using hj) hk
    _ = (k + 1) * U.choose k := by simp

theorem choose_le_Vbin (U k : ℕ) : U.choose k ≤ Vbin U k :=
  Finset.single_le_sum (f := fun j => U.choose j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_self k))

/-- **Information-theoretic Zone-1 capacity at 6,144 bytes: `k* = 2,530`.**
`V(U,2530) ≤ 2^49152 < V(U,2531)` for `U = 655,360,000`. (Achievability of `V ≤ S` by an
enumerative code is Stage-1 `V5C04.zone1_exact_law`; it is not re-proved here.) -/
theorem zone1_kstar_6144 :
    Vbin 655360000 2530 ≤ 2 ^ 49152 ∧ 2 ^ 49152 < Vbin 655360000 2531 := by
  constructor
  · refine (Vbin_le (by norm_num)).trans ?_
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · refine lt_of_lt_of_le ?_ (choose_le_Vbin _ _)
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

theorem lowBits_6144_19 {k : ℕ} (h1 : 1250 ≤ k) (h2 : k ≤ 2499) : lowBits 655360000 k = 19 := by
  apply lowBits_eq (by omega)
  · have : (655360000 : ℕ) ≤ 1250 * 2 ^ 19 := by norm_num
    calc (655360000 : ℕ) ≤ 1250 * 2 ^ 19 := this
      _ ≤ k * 2 ^ (18 + 1) := Nat.mul_le_mul_right _ h1
  · intro h
    have : k * 2 ^ 18 ≤ 2499 * 2 ^ 18 := Nat.mul_le_mul_right _ h2
    norm_num at h this
    omega

theorem lowBits_6144_18 {k : ℕ} (h1 : 2500 ≤ k) (h2 : k ≤ 4999) : lowBits 655360000 k = 18 := by
  apply lowBits_eq (by omega)
  · have : (655360000 : ℕ) ≤ 2500 * 2 ^ 18 := by norm_num
    calc (655360000 : ℕ) ≤ 2500 * 2 ^ 18 := this
      _ ≤ k * 2 ^ (17 + 1) := Nat.mul_le_mul_right _ h1
  · intro h
    have : k * 2 ^ 17 ≤ 4999 * 2 ^ 17 := Nat.mul_le_mul_right _ h2
    norm_num at h this
    omega

/-- **Exact Elias–Fano capacity at `B_rev = 6,144` bytes.** For `k ≥ 1` live records from
`U = 655,360,000`, the EF image fits in 49,152 bits iff `k ≤ 2,395`. -/
theorem ef_capacity_6144 (k : ℕ) (hk : 1 ≤ k) : efBits 655360000 k ≤ 49152 ↔ k ≤ 2395 := by
  rcases Nat.lt_or_ge k 1250 with h1 | h1
  · -- small `k`: the low width is at most 30 bits
    have hl : lowBits 655360000 k ≤ 30 := by
      rw [← lowBits_spec (by omega)]
      calc (655360000 : ℕ) ≤ 1 * 2 ^ 30 := by norm_num
        _ ≤ k * 2 ^ 30 := Nat.mul_le_mul_right _ hk
    have hb := ef_size_le (U := 655360000) (k := k) (by omega)
    have : k * (lowBits 655360000 k + 2) ≤ k * 32 := Nat.mul_le_mul_left _ (by omega)
    constructor <;> intro _ <;> omega
  rcases Nat.lt_or_ge k 2500 with h2 | h2
  · have hl := lowBits_6144_19 h1 (by omega)
    have hb : buckets 655360000 19 = 1250 := by decide
    unfold efBits
    rw [hl, hb]
    omega
  rcases Nat.lt_or_ge k 5000 with h3 | h3
  · have hl := lowBits_6144_18 h2 (by omega)
    have hb : buckets 655360000 18 = 2500 := by decide
    unfold efBits
    rw [hl, hb]
    omega
  · constructor
    · intro h
      exfalso
      unfold efBits at h
      rcases Nat.lt_or_ge k 49153 with h4 | h4
      · have hl : 14 ≤ lowBits 655360000 k := by
          by_contra hc
          have h13 : lowBits 655360000 k ≤ 13 := by omega
          have := (lowBits_spec (U := 655360000) (k := k) (by omega)).2 h13
          have h' : k * 2 ^ 13 ≤ 49152 * 2 ^ 13 := Nat.mul_le_mul_right _ (by omega)
          norm_num at this h'
          omega
        have : k * 14 ≤ k * lowBits 655360000 k := Nat.mul_le_mul_left _ hl
        omega
      · omega
    · intro h; omega

theorem efBits_1024 : efBits 655360000 1024 = 22129 := by
  have hl : lowBits 655360000 1024 = 20 :=
    lowBits_eq (l := 19) (by norm_num) (by norm_num) (by norm_num)
  unfold efBits
  rw [hl]
  decide

theorem efBits_2395 : efBits 655360000 2395 = 49150 := by
  unfold efBits
  rw [lowBits_6144_19 (by norm_num) (by norm_num)]
  decide

/-- **EF overhead at k = 1,024 (the legacy 48-b/rec capacity point).** `2^(efBits − 2k) ≤ V(U,k)`,
i.e. `efBits ≤ log₂ V(U,k) + 2k`: EF spends 22,129 bits (21.61 b/rec) where the exact optimum
needs ⌈log₂ V⌉ = 21,222 bits; the legacy layout spends 49,152. -/
theorem ef_overhead_1024 : 2 ^ (efBits 655360000 1024 - 2 * 1024) ≤ Vbin 655360000 1024 := by
  rw [efBits_1024]
  refine le_trans ?_ (choose_le_Vbin _ _)
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- **EF overhead at its own capacity k = 2,395.** -/
theorem ef_overhead_2395 : 2 ^ (efBits 655360000 2395 - 2 * 2395) ≤ Vbin 655360000 2395 := by
  rw [efBits_2395]
  refine le_trans ?_ (choose_le_Vbin _ _)
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-! ## §3 Deletable count-sketch Zone 2 -/

/-- A count sketch with `K` token slots over `N` cells: each slot holds a cell (`some i`) or is
free (`none`). The per-cell count of cell `i` is the multiplicity of `some i`. -/
abbrev Sketch (N K : ℕ) := Sym (Option (Fin N)) K

/-- **Exact state count of the deletable Zone 2: `C(N+K, K)`.** -/
theorem sketch_card (N K : ℕ) : Fintype.card (Sketch N K) = (N + K).choose K := by
  rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]
  congr 1
  omega

/-- Per-cell count. -/
def cnt {N K : ℕ} (s : Sketch N K) (i : Fin N) : ℕ := (s : Multiset (Option (Fin N))).count (some i)

/-- **No aliasing.** A sketch state is determined by its count vector, so `C(N+K,K)` is also the
number of distinct count vectors with total `≤ K`: the bit-price of Zone-2 revocability is
exactly `⌈log₂ C(N+K,K)⌉`. -/
theorem sketch_counts_injective {N K : ℕ} :
    Function.Injective (fun s : Sketch N K => fun i => cnt s i) := by
  intro s t h
  have hc : ∀ i, (s : Multiset (Option (Fin N))).count (some i) =
      (t : Multiset (Option (Fin N))).count (some i) := fun i => congrFun h i
  apply Sym.coe_injective
  have hfilt : (s : Multiset (Option (Fin N))).filter (· ≠ none) =
      (t : Multiset (Option (Fin N))).filter (· ≠ none) := by
    ext a
    rw [Multiset.count_filter, Multiset.count_filter]
    cases a with
    | none => simp
    | some i => simp [hc i]
  have hcs : Multiset.card (s : Multiset (Option (Fin N))) = K := s.2
  have hct : Multiset.card (t : Multiset (Option (Fin N))) = K := t.2
  have es := Multiset.filter_add_not (· ≠ none) (s : Multiset (Option (Fin N)))
  have et := Multiset.filter_add_not (· ≠ none) (t : Multiset (Option (Fin N)))
  simp only [ne_eq, not_not] at es et
  rw [Multiset.filter_eq' (s : Multiset (Option (Fin N))) none] at es
  rw [Multiset.filter_eq' (t : Multiset (Option (Fin N))) none] at et
  have hnone : (s : Multiset (Option (Fin N))).count none =
      (t : Multiset (Option (Fin N))).count none := by
    have a1 := congrArg Multiset.card es
    have a2 := congrArg Multiset.card et
    rw [Multiset.card_add, Multiset.card_replicate] at a1 a2
    simp only [ne_eq] at hfilt
    rw [hfilt] at a1
    omega
  ext a
  cases a with
  | none => exact hnone
  | some i => exact hc i

/-- Insert a consolidated task into cell `i` (fail-closed: refused when no slot is free). -/
def sIns {N K : ℕ} (i : Fin N) (s : Sketch N K) : Sketch N K :=
  if h : none ∈ (s : Multiset (Option (Fin N))) then
    Sym.mk (some i ::ₘ (s : Multiset _).erase none) (by
      rw [Multiset.card_cons, Multiset.card_erase_add_one h]; exact s.2)
  else s

/-- Delete a consolidated task from cell `i` (frees one slot). -/
def sDel {N K : ℕ} (i : Fin N) (s : Sketch N K) : Sketch N K :=
  if h : some i ∈ (s : Multiset (Option (Fin N))) then
    Sym.mk (none ::ₘ (s : Multiset _).erase (some i)) (by
      rw [Multiset.card_cons, Multiset.card_erase_add_one h]; exact s.2)
  else s

/-- **Saturation is fail-closed.** With no free slot, an insert leaves the state untouched:
zero silent overwrites. -/
theorem sIns_full_refuses {N K : ℕ} (i : Fin N) (s : Sketch N K)
    (h : none ∉ (s : Multiset (Option (Fin N)))) : sIns i s = s := by
  simp [sIns, h]

theorem sIns_val {N K : ℕ} (i : Fin N) (s : Sketch N K)
    (h : none ∈ (s : Multiset (Option (Fin N)))) :
    ((sIns i s : Sketch N K) : Multiset (Option (Fin N))) =
      some i ::ₘ (s : Multiset (Option (Fin N))).erase none := by
  unfold sIns
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rfl

theorem sDel_val {N K : ℕ} (i : Fin N) (s : Sketch N K)
    (h : some i ∈ (s : Multiset (Option (Fin N)))) :
    ((sDel i s : Sketch N K) : Multiset (Option (Fin N))) =
      none ::ₘ (s : Multiset (Option (Fin N))).erase (some i) := by
  unfold sDel
  rw [dite_eq_left_of_eq_true (eq_true h)]
  rfl

theorem cnt_sIns_self {N K : ℕ} (i : Fin N) (s : Sketch N K)
    (h : none ∈ (s : Multiset (Option (Fin N)))) : cnt (sIns i s) i = cnt s i + 1 := by
  unfold cnt
  rw [sIns_val i s h, Multiset.count_cons_self, Multiset.count_erase_of_ne (by simp)]

theorem cnt_sIns_ne {N K : ℕ} (i j : Fin N) (s : Sketch N K)
    (h : none ∈ (s : Multiset (Option (Fin N)))) (hji : j ≠ i) : cnt (sIns i s) j = cnt s j := by
  unfold cnt
  rw [sIns_val i s h, Multiset.count_cons_of_ne (show some j ≠ some i by simpa using hji),
    Multiset.count_erase_of_ne (by simp)]

theorem cnt_sDel_self {N K : ℕ} (i : Fin N) (s : Sketch N K)
    (h : some i ∈ (s : Multiset (Option (Fin N)))) : cnt (sDel i s) i + 1 = cnt s i := by
  unfold cnt
  have h1 := Multiset.count_pos.2 h
  rw [sDel_val i s h, Multiset.count_cons_of_ne (by simp), Multiset.count_erase_self]
  omega

theorem cnt_sDel_ne {N K : ℕ} (i j : Fin N) (s : Sketch N K)
    (h : some i ∈ (s : Multiset (Option (Fin N)))) (hji : j ≠ i) : cnt (sDel i s) j = cnt s j := by
  unfold cnt
  rw [sDel_val i s h, Multiset.count_cons_of_ne (by simp),
    Multiset.count_erase_of_ne (show some j ≠ some i by simpa using hji)]

/-- **Exact delete.** Deleting what was just inserted restores the state bit-for-bit. -/
theorem sDel_sIns {N K : ℕ} (i : Fin N) (s : Sketch N K)
    (h : none ∈ (s : Multiset (Option (Fin N)))) : sDel i (sIns i s) = s := by
  apply sketch_counts_injective
  funext j
  have hm : some i ∈ ((sIns i s : Sketch N K) : Multiset (Option (Fin N))) := by
    rw [sIns_val i s h]
    exact Multiset.mem_cons.2 (Or.inl rfl)
  show cnt (sDel i (sIns i s)) j = cnt s j
  by_cases hji : j = i
  · subst hji
    have a := cnt_sDel_self j (sIns j s) hm
    have b := cnt_sIns_self j s h
    omega
  · rw [cnt_sDel_ne i j (sIns i s) hm hji, cnt_sIns_ne i j s h hji]

/-- Zone-2 operations. -/
inductive ZOp (N : ℕ) where
  | ins (i : Fin N)
  | del (i : Fin N)
  deriving DecidableEq

def zstep {N K : ℕ} (s : Sketch N K) : ZOp N → Sketch N K
  | .ins i => sIns i s
  | .del i => sDel i s

def zrun {N K : ℕ} (s : Sketch N K) (es : List (ZOp N)) : Sketch N K := es.foldl zstep s

/-- A history is lawful when every insert finds a free slot and every delete finds its cell
non-empty (the gate never fires and no phantom deletes occur). -/
def lawful {N K : ℕ} : Sketch N K → List (ZOp N) → Bool
  | _, [] => true
  | s, .ins i :: es => decide (none ∈ (s : Multiset (Option (Fin N)))) && lawful (sIns i s) es
  | s, .del i :: es => decide (some i ∈ (s : Multiset (Option (Fin N)))) && lawful (sDel i s) es

/-- Net count of cell `i` contributed by a history. -/
def net {N : ℕ} (i : Fin N) (es : List (ZOp N)) : ℤ :=
  (es.count (.ins i) : ℤ) - es.count (.del i)

theorem net_nil {N : ℕ} (i : Fin N) : net i [] = 0 := by simp [net]

theorem net_ins_self {N : ℕ} (i : Fin N) (es : List (ZOp N)) :
    net i (.ins i :: es) = net i es + 1 := by
  unfold net
  rw [List.count_cons_self, List.count_cons_of_ne (by simp)]
  push_cast
  ring

theorem net_ins_ne {N : ℕ} {i j : Fin N} (h : i ≠ j) (es : List (ZOp N)) :
    net i (.ins j :: es) = net i es := by
  unfold net
  rw [List.count_cons_of_ne (show ZOp.ins j ≠ ZOp.ins i from fun e => h (by cases e; rfl)),
    List.count_cons_of_ne (by simp)]

theorem net_del_self {N : ℕ} (i : Fin N) (es : List (ZOp N)) :
    net i (.del i :: es) = net i es - 1 := by
  unfold net
  rw [List.count_cons_of_ne (by simp), List.count_cons_self]
  push_cast
  ring

theorem net_del_ne {N : ℕ} {i j : Fin N} (h : i ≠ j) (es : List (ZOp N)) :
    net i (.del j :: es) = net i es := by
  unfold net
  rw [List.count_cons_of_ne (by simp),
    List.count_cons_of_ne (show ZOp.del j ≠ ZOp.del i from fun e => h (by cases e; rfl))]

theorem net_append {N : ℕ} (i : Fin N) (es fs : List (ZOp N)) :
    net i (es ++ fs) = net i es + net i fs := by
  unfold net
  simp only [List.count_append]
  push_cast
  ring

theorem cnt_zrun {N K : ℕ} (i : Fin N) :
    ∀ (es : List (ZOp N)) (s : Sketch N K), lawful s es = true →
      (cnt (zrun s es) i : ℤ) = cnt s i + net i es
  | [], s, _ => by simp [zrun, net]
  | .ins j :: es, s, h => by
    simp only [lawful, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := cnt_zrun i es (sIns j s) h.2
    have hz : zrun s (.ins j :: es) = zrun (sIns j s) es := rfl
    rw [hz, ih]
    by_cases hij : i = j
    · subst hij
      have e := cnt_sIns_self i s h.1
      rw [net_ins_self]
      omega
    · rw [net_ins_ne hij, cnt_sIns_ne j i s h.1 hij]
  | .del j :: es, s, h => by
    simp only [lawful, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := cnt_zrun i es (sDel j s) h.2
    have hz : zrun s (.del j :: es) = zrun (sDel j s) es := rfl
    rw [hz, ih]
    by_cases hij : i = j
    · subst hij
      have e := cnt_sDel_self i s h.1
      rw [net_del_self]
      omega
    · rw [net_del_ne hij, cnt_sDel_ne j i s h.1 hij]

/-- **Hot == Cold for the deletable Zone 2.** Two lawful histories from the same state with
the same net per-cell counts end in the identical sketch state (bit-identical under any fixed
serialisation, so `DelSHA = 0`). -/
theorem sketch_hot_eq_cold {N K : ℕ} (s : Sketch N K) (es fs : List (ZOp N))
    (he : lawful s es = true) (hf : lawful s fs = true) (hn : ∀ i, net i es = net i fs) :
    zrun s es = zrun s fs := by
  apply sketch_counts_injective
  funext i
  have a := cnt_zrun i es s he
  have b := cnt_zrun i fs s hf
  rw [hn i] at a
  show cnt (zrun s es) i = cnt (zrun s fs) i
  omega

/-- **Permutation invariance.** Any lawful reordering of a lawful history gives the same state. -/
theorem sketch_perm_invariant {N K : ℕ} (s : Sketch N K) (es fs : List (ZOp N)) (hp : List.Perm es fs)
    (he : lawful s es = true) (hf : lawful s fs = true) : zrun s es = zrun s fs :=
  sketch_hot_eq_cold s es fs he hf fun i => by unfold net; rw [hp.count_eq, hp.count_eq]

/-- **Exact consolidated deletion.** `pre ++ ins i :: mid ++ [del i]` and `pre ++ mid` end in the
same state whenever both are lawful. -/
theorem sketch_delete_exact {N K : ℕ} (s : Sketch N K) (i : Fin N) (pre mid : List (ZOp N))
    (h1 : lawful s (pre ++ ZOp.ins i :: mid ++ [ZOp.del i]) = true)
    (h2 : lawful s (pre ++ mid) = true) :
    zrun s (pre ++ ZOp.ins i :: mid ++ [ZOp.del i]) = zrun s (pre ++ mid) :=
  sketch_hot_eq_cold s _ _ h1 h2 fun j => by
    rw [net_append, net_append, net_append]
    by_cases hj : j = i
    · subst hj
      rw [net_ins_self, net_del_self, net_nil]
      ring
    · rw [net_ins_ne hj, net_del_ne hj, net_nil]
      ring

/-- **Sharpness: the bitmap Zone 2 is not deletable.** No delete map on cell bitmaps can both
keep the second copy (after two inserts into cell 0) and clear the cell (after one insert),
because the bitmap cannot tell the two histories apart. -/
theorem bitmap_not_deletable :
    ¬ ∃ del : Finset (Fin 1) → Finset (Fin 1),
      del (insert 0 (insert 0 ∅)) = insert 0 ∅ ∧ del (insert 0 ∅) = ∅ := by
  rintro ⟨del, h1, h2⟩
  rw [Finset.insert_idem] at h1
  rw [h1] at h2
  simp at h2

/-- **Concrete bit-price of Zone-2 revocability** at `N = 64` cells, `K = 10,000` tokens:
the deletable sketch needs exactly ⌈log₂ C(10064,64)⌉ = 555 bits (vs 64 for the non-deletable
bitmap and 64·14 = 896 for fixed-width counters). -/
theorem sketch_price_64_10000 :
    Fintype.card (Sketch 64 10000) = (10064).choose 64 ∧
      2 ^ 554 < (10064).choose 64 ∧ (10064).choose 64 ≤ 2 ^ 555 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sketch_card]
    exact Nat.choose_symm_of_eq_add (by norm_num)
  · rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  · rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

/-! ## §4 Revocation trilemma and lawful logged demotion -/

/-- **Revocation trilemma (counting form).** If `C(U, k+1) > 2^b`, no `b`-bit scheme can store
every live set of `k+1` revocable records exactly (Hot == Cold demands exact recovery of the live
set) without refusing or demoting some of them. -/
theorem revocation_trilemma {U b k : ℕ} (h : 2 ^ b < U.choose (k + 1)) :
    ¬ ∃ (enc : {S : Finset (Fin U) // S.card = k + 1} → Fin (2 ^ b))
        (dec : Fin (2 ^ b) → Finset (Fin U)), ∀ S, dec (enc S) = S.1 := by
  rintro ⟨enc, dec, hd⟩
  have hinj : Function.Injective enc := by
    intro S T hST
    apply Subtype.ext
    rw [← hd S, ← hd T, hST]
  have hc := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_finset_len, Fintype.card_fin, Fintype.card_fin] at hc
  omega

/-- The trilemma at the deployed budget: 2,531 live revocable records cannot be held exactly in
6,144 bytes by any scheme. -/
theorem trilemma_6144 :
    ¬ ∃ (enc : {S : Finset (Fin 655360000) // S.card = 2530 + 1} → Fin (2 ^ 49152))
        (dec : Fin (2 ^ 49152) → Finset (Fin 655360000)), ∀ S, dec (enc S) = S.1 := by
  apply revocation_trilemma
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- The vault: Zone 1 (exact, EF-encoded live revocable records), Zone 2 (tokens of consolidated
or demoted records, by cell), and the demotion log. -/
structure Vault where
  z1 : Finset ℕ
  z2 : Multiset ℕ
  log : Multiset ℕ
  deriving DecidableEq

inductive VEv where
  | ins (r : ℕ)
  | del (r : ℕ)
  | demote (r : ℕ)
  deriving DecidableEq

/-- One vault step with Zone-1 capacity `cap` and cell map `cell`. -/
def vstep (cap : ℕ) (cell : ℕ → ℕ) (s : Vault) : VEv → Vault
  | .ins r => if r ∈ s.z1 then s else if s.z1.card < cap then { s with z1 := insert r s.z1 } else s
  | .del r => { s with z1 := s.z1.erase r }
  | .demote r => if r ∈ s.z1 then ⟨s.z1.erase r, cell r ::ₘ s.z2, r ::ₘ s.log⟩ else s

def vrun (cap : ℕ) (cell : ℕ → ℕ) (s : Vault) (es : List VEv) : Vault := es.foldl (vstep cap cell) s

theorem vstep_card_le (cap : ℕ) (cell : ℕ → ℕ) (s : Vault) (e : VEv) (h : s.z1.card ≤ cap) :
    (vstep cap cell s e).z1.card ≤ cap := by
  cases e with
  | ins r =>
    simp only [vstep]
    split_ifs with h1 h2
    · exact h
    · rw [Finset.card_insert_of_notMem h1]; omega
    · exact h
  | del r => exact (Finset.card_erase_le).trans h
  | demote r =>
    simp only [vstep]
    split_ifs
    · exact (Finset.card_erase_le).trans h
    · exact h

/-- **The gate holds:** Zone 1 never exceeds its capacity. -/
theorem vrun_card_le (cap : ℕ) (cell : ℕ → ℕ) :
    ∀ (es : List VEv) (s : Vault), s.z1.card ≤ cap → (vrun cap cell s es).z1.card ≤ cap
  | [], _, h => h
  | e :: es, s, h => vrun_card_le cap cell es _ (vstep_card_le cap cell s e h)

/-- **Fail-closed refusal at `cap + 1`:** a fresh insert into a full Zone 1 changes nothing
(no silent overwrite, no eviction). -/
theorem gate_refuses (cap : ℕ) (cell : ℕ → ℕ) (s : Vault) (r : ℕ) (hfull : s.z1.card = cap)
    (hr : r ∉ s.z1) : vstep cap cell s (.ins r) = s := by
  simp [vstep, hr, hfull]

theorem gate_admits (cap : ℕ) (cell : ℕ → ℕ) (s : Vault) (r : ℕ) (hlt : s.z1.card < cap)
    (hr : r ∉ s.z1) : vstep cap cell s (.ins r) = { s with z1 := insert r s.z1 } := by
  simp [vstep, hr, hlt]

/-- **Demotion frame.** Demoting `r` removes exactly `r` from Zone 1 (every other record keeps its
membership, so the new Zone-1 image is the canonical EF code of `z1 \ {r}`), adds one token to
cell `r` in Zone 2 and appends `r` to the log. -/
theorem demote_frame (cap : ℕ) (cell : ℕ → ℕ) (s : Vault) (r : ℕ) (hr : r ∈ s.z1) (U : ℕ) :
    (vstep cap cell s (.demote r)).z1 = s.z1.erase r ∧
    (∀ x, x ≠ r → (x ∈ (vstep cap cell s (.demote r)).z1 ↔ x ∈ s.z1)) ∧
    z1Image U (vstep cap cell s (.demote r)).z1 = z1Image U (s.z1.erase r) ∧
    (vstep cap cell s (.demote r)).z2 = cell r ::ₘ s.z2 ∧
    (vstep cap cell s (.demote r)).log = r ::ₘ s.log := by
  have hv : vstep cap cell s (.demote r) = ⟨s.z1.erase r, cell r ::ₘ s.z2, r ::ₘ s.log⟩ := by
    simp [vstep, hr]
  rw [hv]
  refine ⟨rfl, fun x hx => ?_, rfl, rfl, rfl⟩
  simp [hx]

/-- **Demotions commute.** -/
theorem demote_comm (cap : ℕ) (cell : ℕ → ℕ) (s : Vault) (a b : ℕ) :
    vstep cap cell (vstep cap cell s (.demote b)) (.demote a) =
      vstep cap cell (vstep cap cell s (.demote a)) (.demote b) := by
  by_cases hab : a = b
  · subst hab; rfl
  have ha' : ∀ t : Finset ℕ, (a ∈ t.erase b ↔ a ∈ t) := fun t => by simp [hab]
  have hb' : ∀ t : Finset ℕ, (b ∈ t.erase a ↔ b ∈ t) := fun t => by simp [Ne.symm hab]
  by_cases ha : a ∈ s.z1 <;> by_cases hb : b ∈ s.z1
  all_goals simp only [vstep, ha, hb, ha', hb', ite_true, ite_false]
  congr 1
  · exact Finset.erase_right_comm
  · exact Multiset.cons_swap _ _ _
  · exact Multiset.cons_swap _ _ _

/-- **Order-invariant demotion.** Any permutation of a batch of demotions yields the same vault. -/
theorem demote_perm (cap : ℕ) (cell : ℕ → ℕ) {l₁ l₂ : List ℕ} (hp : List.Perm l₁ l₂) :
    ∀ s : Vault, vrun cap cell s (l₁.map VEv.demote) = vrun cap cell s (l₂.map VEv.demote) := by
  induction hp with
  | nil => intro s; rfl
  | cons x _ ih => intro s; exact ih _
  | swap x y l =>
    intro s
    simp only [vrun, List.map_cons, List.foldl_cons]
    rw [demote_comm]
  | trans _ _ ih1 ih2 => intro s; exact (ih1 s).trans (ih2 s)

/-- Number of insert events in a history. -/
def insCount : List VEv → ℕ
  | [] => 0
  | .ins _ :: es => insCount es + 1
  | _ :: es => insCount es

/-- Does an event mention record `r`? -/
def mentions (r : ℕ) : VEv → Bool
  | .ins x => x == r
  | .del x => x == r
  | .demote x => x == r

/-- **Hot == Cold for the gated vault (with headroom).** If a fresh revocable record `r` is
admitted, then any history `es` not mentioning `r` runs, and `r` is finally deleted, the whole
vault (Zone 1, Zone 2 and the demotion log) equals the vault that never saw `r` — provided the
hot run never reaches the gate (`card + 1 + #inserts ≤ cap`). -/
theorem vault_hot_eq_cold (cap : ℕ) (cell : ℕ → ℕ) (r : ℕ) :
    ∀ (es : List VEv) (s : Vault), r ∉ s.z1 → (∀ e ∈ es, mentions r e = false) →
      s.z1.card + 1 + insCount es ≤ cap →
      vrun cap cell { s with z1 := insert r s.z1 } es =
        { vrun cap cell s es with z1 := insert r (vrun cap cell s es).z1 } ∧
      r ∉ (vrun cap cell s es).z1
  | [], s, hr, _, _ => ⟨rfl, hr⟩
  | e :: es, s, hr, hm, hcap => by
    have hm' : ∀ e ∈ es, mentions r e = false := fun e he => hm e (List.mem_cons_of_mem _ he)
    have hme := hm e List.mem_cons_self
    cases e with
    | ins x =>
      have hx : x ≠ r := by simpa [mentions] using hme
      simp only [insCount] at hcap
      by_cases hxs : x ∈ s.z1
      · have h1 : vstep cap cell { s with z1 := insert r s.z1 } (.ins x) =
            { s with z1 := insert r s.z1 } := by
          simp [vstep, hxs]
        have h2 : vstep cap cell s (.ins x) = s := by simp [vstep, hxs]
        simp only [vrun, List.foldl_cons] at *
        rw [h1, h2]
        exact vault_hot_eq_cold cap cell r es s hr hm' (by omega)
      · have hc1 : (insert r s.z1).card < cap := by
          rw [Finset.card_insert_of_notMem hr]; omega
        have hc0 : s.z1.card < cap := by omega
        have h1 : vstep cap cell { s with z1 := insert r s.z1 } (.ins x) =
            { s with z1 := insert r (insert x s.z1) } := by
          have : x ∉ insert r s.z1 := by simp [hx, hxs]
          simp only [vstep, this, hc1, ite_true, ite_false]
          congr 1
          exact Finset.insert_comm _ _ _
        have h2 : vstep cap cell s (.ins x) = { s with z1 := insert x s.z1 } := by
          simp [vstep, hxs, hc0]
        simp only [vrun, List.foldl_cons] at *
        rw [h1, h2]
        have hr2 : r ∉ insert x s.z1 := by simp [Ne.symm hx, hr]
        have := vault_hot_eq_cold cap cell r es { s with z1 := insert x s.z1 } hr2 hm' (by
          simp only [Finset.card_insert_of_notMem hxs]; omega)
        exact this
    | del x =>
      have hx : x ≠ r := by simpa [mentions] using hme
      simp only [insCount] at hcap
      have h1 : vstep cap cell { s with z1 := insert r s.z1 } (.del x) =
          { s with z1 := insert r (s.z1.erase x) } := by
        simp only [vstep]
        congr 1
        exact Finset.erase_insert_of_ne (Ne.symm hx)
      simp only [vrun, List.foldl_cons] at *
      rw [h1]
      have hr2 : r ∉ s.z1.erase x := by simp [hr]
      exact vault_hot_eq_cold cap cell r es { s with z1 := s.z1.erase x } hr2 hm' (by
        have := Finset.card_erase_le (s := s.z1) (a := x); simp only; omega)
    | demote x =>
      have hx : x ≠ r := by simpa [mentions] using hme
      simp only [insCount] at hcap
      by_cases hxs : x ∈ s.z1
      · have hxs' : x ∈ insert r s.z1 := Finset.mem_insert_of_mem hxs
        have h1 : vstep cap cell { s with z1 := insert r s.z1 } (.demote x) =
            ⟨insert r (s.z1.erase x), cell x ::ₘ s.z2, x ::ₘ s.log⟩ := by
          simp only [vstep, hxs', ite_true]
          congr 1
          exact Finset.erase_insert_of_ne (Ne.symm hx)
        have h2 : vstep cap cell s (.demote x) = ⟨s.z1.erase x, cell x ::ₘ s.z2, x ::ₘ s.log⟩ := by
          simp [vstep, hxs]
        simp only [vrun, List.foldl_cons] at *
        rw [h1, h2]
        have hr2 : r ∉ s.z1.erase x := by simp [hr]
        exact vault_hot_eq_cold cap cell r es ⟨s.z1.erase x, cell x ::ₘ s.z2, x ::ₘ s.log⟩ hr2 hm'
          (by have := Finset.card_erase_le (s := s.z1) (a := x); simp only; omega)
      · have hxs' : x ∉ insert r s.z1 := by simp [hx, hxs]
        have h1 : vstep cap cell { s with z1 := insert r s.z1 } (.demote x) =
            { s with z1 := insert r s.z1 } := by simp [vstep, hxs']
        have h2 : vstep cap cell s (.demote x) = s := by simp [vstep, hxs]
        simp only [vrun, List.foldl_cons] at *
        rw [h1, h2]
        exact vault_hot_eq_cold cap cell r es s hr hm' hcap

/-- Corollary in event form: `ins r :: es ++ [del r]` versus `es`. -/
theorem vault_delete_exact (cap : ℕ) (cell : ℕ → ℕ) (r : ℕ) (es : List VEv) (s : Vault)
    (hr : r ∉ s.z1) (hm : ∀ e ∈ es, mentions r e = false)
    (hcap : s.z1.card + 1 + insCount es ≤ cap) :
    vrun cap cell s (VEv.ins r :: es ++ [VEv.del r]) = vrun cap cell s es := by
  have hadm : vstep cap cell s (.ins r) = { s with z1 := insert r s.z1 } :=
    gate_admits cap cell s r (by omega) hr
  obtain ⟨h1, h2⟩ := vault_hot_eq_cold cap cell r es s hr hm hcap
  simp only [vrun, List.foldl_cons, List.foldl_append, List.foldl_nil] at h1 ⊢
  rw [hadm, h1]
  simp only [vstep]
  simp only [vrun] at h2
  rw [Finset.erase_insert h2]

/-- **The headroom hypothesis is necessary (capacity interference).** With `cap = 1`, a revocable
record that is inserted and later deleted still leaves a trace: it made the gate refuse record 2.
This is the operational face of the trilemma at saturation. -/
theorem capacity_interference :
    vrun 1 id ⟨∅, 0, 0⟩ [.ins 1, .ins 2, .del 1] ≠ vrun 1 id ⟨∅, 0, 0⟩ [.ins 2] := by
  decide

/-! ## §5 Realizability witnesses -/

/-- EF on a concrete non-degenerate instance: 4 records from `[0,64)`, `l = 4` low bits,
4 buckets, 24 bits total = `k·(l+2)` (the size bound is attained). -/
theorem ef_witness :
    lowBits 64 4 = 4 ∧
    efEncode 64 [3, 17, 40, 63] =
      ([3, 1, 8, 15], [true, false, true, false, true, false, true, false]) ∧
    efBits 64 4 = 24 ∧ efBits 64 4 = 4 * (lowBits 64 4 + 2) ∧
    efEncode 64 [3, 17, 40, 63] ≠ efEncode 64 [3, 17, 40, 62] := by
  have hl : lowBits 64 4 = 4 := lowBits_eq (l := 3) (by norm_num) (by norm_num) (by norm_num)
  have hl' : lowBits 64 [3, 17, 40, 63].length = 4 := hl
  have hl'' : lowBits 64 [3, 17, 40, 62].length = 4 := hl
  refine ⟨hl, ?_, ?_, ?_, ?_⟩
  · unfold efEncode; rw [hl']; decide
  · unfold efBits; rw [hl]; decide
  · unfold efBits; rw [hl]; decide
  · unfold efEncode; rw [hl', hl'']; decide

/-- The gated vault on a concrete run with `cap = 2`: two admissions, a fail-closed refusal of
the third record (`cap + 1`), a logged demotion, re-admission, an exact delete. -/
theorem vault_witness :
    (vrun 2 (· % 4) ⟨∅, 0, 0⟩ [.ins 5, .ins 9]).z1 = {5, 9} ∧
    (vrun 2 (· % 4) ⟨{5, 9}, 0, 0⟩ [.ins 7]).z1 = {5, 9} ∧
    (vrun 2 (· % 4) ⟨∅, 0, 0⟩ [.ins 5, .ins 9, .ins 7, .demote 5, .ins 7, .del 9]).z1 = {7} ∧
    (vrun 2 (· % 4) ⟨∅, 0, 0⟩ [.ins 5, .ins 9, .ins 7, .demote 5, .ins 7, .del 9]).z2 = {1} ∧
    (vrun 2 (· % 4) ⟨∅, 0, 0⟩ [.ins 5, .ins 9, .ins 7, .demote 5, .ins 7, .del 9]).log = {5} := by
  decide

/-- The deletable sketch on a concrete lawful history (`N = 2`, `K = 3`). -/
theorem sketch_witness :
    lawful (Sym.replicate 3 none : Sketch 2 3) [.ins 0, .ins 0, .ins 1, .del 0] = true ∧
    lawful (Sym.replicate 3 none : Sketch 2 3) [.ins 1, .ins 0] = true ∧
    zrun (Sym.replicate 3 none : Sketch 2 3) [.ins 0, .ins 0, .ins 1, .del 0] =
      zrun (Sym.replicate 3 none : Sketch 2 3) [.ins 1, .ins 0] ∧
    cnt (zrun (Sym.replicate 3 none : Sketch 2 3) [.ins 0, .ins 0, .ins 1]) 0 = 2 ∧
    sIns 1 (zrun (Sym.replicate 3 none : Sketch 2 3) [.ins 0, .ins 0, .ins 1]) =
      zrun (Sym.replicate 3 none : Sketch 2 3) [.ins 0, .ins 0, .ins 1] := by
  decide

/-- **Joint realizability.** All hypotheses of the module are simultaneously satisfiable on a
non-degenerate instance: a deployed-size EF vault (`U = 655,360,000`, 6,144 bytes) with a
positive capacity strictly between the legacy layout (1,024) and the information-theoretic
ceiling (2,530), a lawful deletable sketch, and a vault run exercising admission, refusal,
demotion and deletion. -/
theorem m21_realizability :
    (efBits 655360000 2395 ≤ 49152 ∧ 49152 < efBits 655360000 2396) ∧
    (1024 < 2395 ∧ 2395 < 2530) ∧
    efBits 655360000 1024 = 22129 ∧
    (∃ es : List (ZOp 2), es ≠ [] ∧ lawful (Sym.replicate 3 none : Sketch 2 3) es = true) ∧
    (∃ es : List VEv, (vrun 2 (· % 4) ⟨∅, 0, 0⟩ es).z1 = {7} ∧
      (vrun 2 (· % 4) ⟨∅, 0, 0⟩ es).log = {5}) := by
  refine ⟨⟨(ef_capacity_6144 2395 (by norm_num)).2 le_rfl, ?_⟩, by norm_num, efBits_1024, ?_, ?_⟩
  · have := (ef_capacity_6144 2396 (by norm_num)).not.2 (by norm_num)
    omega
  · exact ⟨[.ins 0, .ins 0, .ins 1, .del 0], by simp, sketch_witness.1⟩
  · exact ⟨_, vault_witness.2.2.1, vault_witness.2.2.2.2⟩

end V5M21

/-! ## Axiom audit -/
#print axioms V5M21.ef_size_le
#print axioms V5M21.ef_injective
#print axioms V5M21.efSize_eq
#print axioms V5M21.stream_canonical
#print axioms V5M21.stream_history_independent
#print axioms V5M21.stream_delete_exact
#print axioms V5M21.ef_capacity_6144
#print axioms V5M21.zone1_kstar_6144
#print axioms V5M21.ef_overhead_1024
#print axioms V5M21.ef_overhead_2395
#print axioms V5M21.sketch_card
#print axioms V5M21.sketch_counts_injective
#print axioms V5M21.sketch_hot_eq_cold
#print axioms V5M21.sketch_perm_invariant
#print axioms V5M21.sketch_delete_exact
#print axioms V5M21.sIns_full_refuses
#print axioms V5M21.bitmap_not_deletable
#print axioms V5M21.sketch_price_64_10000
#print axioms V5M21.revocation_trilemma
#print axioms V5M21.trilemma_6144
#print axioms V5M21.gate_refuses
#print axioms V5M21.demote_frame
#print axioms V5M21.demote_perm
#print axioms V5M21.vault_hot_eq_cold
#print axioms V5M21.vault_delete_exact
#print axioms V5M21.capacity_interference
#print axioms V5M21.m21_realizability
