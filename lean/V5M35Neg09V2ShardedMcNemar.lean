/-
  V5-M35 (Claude 18/21) - NEG_09 v2: pseudo-replication-safe seed-sharded McNemar
  pooling and blinded discordance re-planning.  Jubilee AI v5.0, Pillar 6.

  Pure `Init`, Lean 4.36.0.  No `sorry`, no custom axioms, no `native_decide`,
  no `implemented_by`.  Concrete facts use `decide +kernel` on exact integers.

  Probability model (exact, finite).  Conditional on the discordance pattern, the
  NEG_09 null `P(10) = P(01)` makes every discordant pair's sign a fair coin.  The
  sample space of `n` discordant signs is `vecs n` (all `2^n` sign vectors, each of
  mass `2^-n`), and a test's exact size is (number of rejected vectors) / `2^n`.
  `true` = candidate-only success (an `n10` pair), `false` = baseline-only (`n01`).
-/
set_option autoImplicit false

namespace V5M35

/-! ## Part 0 - sign space, exact binomial rows -/

/-- All `2^n` sign vectors of length `n`. -/
def vecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (vecs n).map (List.cons true) ++ (vecs n).map (List.cons false)

/-- `n10` count of a sign vector. -/
def wins : List Bool → Nat
  | [] => 0
  | true :: v => wins v + 1
  | false :: v => wins v

def sumOver {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumOver f xs

theorem sumOver_append {α : Type} (f : α → Nat) (xs ys : List α) :
    sumOver f (xs ++ ys) = sumOver f xs + sumOver f ys := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih => simp [sumOver, ih, Nat.add_assoc]

theorem sumOver_map {α β : Type} (f : β → Nat) (g : α → β) (xs : List α) :
    sumOver f (xs.map g) = sumOver (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOver, ih]

theorem sumOver_congr {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x, x ∈ xs → f x = g x) : sumOver f xs = sumOver g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sumOver_le {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x, x ∈ xs → f x ≤ g x) : sumOver f xs ≤ sumOver g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumOver]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sumOver_zero {α : Type} (xs : List α) : sumOver (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOver, ih]

theorem wins_append (v w : List Bool) : wins (v ++ w) = wins v + wins w := by
  induction v with
  | nil => simp [wins]
  | cons b v ih =>
    cases b with
    | true => simp only [List.cons_append, wins, ih]; omega
    | false => simp only [List.cons_append, wins, ih]

theorem wins_le_of_mem : ∀ (n : Nat) (v : List Bool), v ∈ vecs n → wins v ≤ n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    simp [vecs] at hv
    subst hv
    simp [wins]
  | succ n ih =>
    intro v hv
    simp only [vecs, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · have := ih u hu
      simp only [wins]
      omega
    · have := ih u hu
      simp only [wins]
      omega

theorem card_vecs (n : Nat) : sumOver (fun _ => 1) (vecs n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vecs, sumOver_append, sumOver_map, ih, Nat.pow_succ]
    omega

/-- One Pascal step on a suffix: `[p+x1, x1+x2, ..., xn]`. -/
def stepAux : Nat → List Nat → List Nat
  | p, [] => [p]
  | p, x :: xs => (p + x) :: stepAux x xs

def stepP : List Nat → List Nat
  | [] => []
  | x :: xs => x :: stepAux x xs

/-- `P n = [C(n,0), ..., C(n,n)]`, built in `O(n^2)` additions. -/
def P : Nat → List Nat
  | 0 => [1]
  | n + 1 => stepP (P n)

/-- `wsum [a0, a1, ...] g = a0 * g 0 + a1 * g 1 + ...`. -/
def wsum : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | x :: xs, g => x * g 0 + wsum xs (fun k => g (k + 1))

theorem wsum_stepAux (xs : List Nat) : ∀ (p : Nat) (g : Nat → Nat),
    wsum (stepAux p xs) g = p * g 0 + wsum xs g + wsum xs (fun k => g (k + 1)) := by
  induction xs with
  | nil => intro p g; simp [stepAux, wsum]
  | cons x xs ih =>
    intro p g
    simp only [stepAux, wsum, ih, Nat.add_mul]
    omega

theorem wsum_stepP (l : List Nat) (g : Nat → Nat) :
    wsum (stepP l) g = wsum l (fun k => g (k + 1)) + wsum l g := by
  cases l with
  | nil => simp [stepP, wsum]
  | cons x xs =>
    simp only [stepP, wsum, wsum_stepAux]
    omega

theorem wsum_le (l : List Nat) : ∀ (g h : Nat → Nat), (∀ k, g k ≤ h k) →
    wsum l g ≤ wsum l h := by
  induction l with
  | nil => intro g h _; exact Nat.le_refl 0
  | cons x xs ih =>
    intro g h hgh
    simp only [wsum]
    exact Nat.add_le_add (Nat.mul_le_mul_left x (hgh 0)) (ih _ _ (fun k => hgh (k + 1)))

/-- **Exact law of the win count.** Summing any statistic of `wins` over the sign
    space equals the binomial-weighted sum over the Pascal row. -/
theorem sum_vecs (n : Nat) : ∀ g : Nat → Nat,
    sumOver (fun v => g (wins v)) (vecs n) = wsum (P n) g := by
  induction n with
  | zero => intro g; simp [vecs, sumOver, wins, P, wsum]
  | succ n ih =>
    intro g
    simp only [vecs, sumOver_append, sumOver_map, wins, P, wsum_stepP]
    rw [← ih (fun k => g (k + 1)), ← ih g]

/-- **Sign-flip symmetry** of the fair-coin sign space. -/
theorem sum_vecs_flip (n : Nat) : ∀ g : Nat → Nat,
    sumOver (fun v => g (wins v)) (vecs n) = sumOver (fun v => g (n - wins v)) (vecs n) := by
  induction n with
  | zero => intro g; simp [vecs, sumOver, wins]
  | succ n ih =>
    intro g
    simp only [vecs, sumOver_append, sumOver_map, wins]
    have h1 : sumOver (fun x => g (wins x + 1)) (vecs n) =
        sumOver (fun x => g (n - wins x + 1)) (vecs n) := ih (fun k => g (k + 1))
    have h2 := ih g
    have e1 : sumOver (fun x => g (n + 1 - (wins x + 1))) (vecs n) =
        sumOver (fun x => g (n - wins x)) (vecs n) := by
      apply sumOver_congr
      intro x _
      congr 1
      omega
    have e2 : sumOver (fun x => g (n + 1 - wins x)) (vecs n) =
        sumOver (fun x => g (n - wins x + 1)) (vecs n) := by
      apply sumOver_congr
      intro x hx
      have := wins_le_of_mem n x hx
      congr 1
      omega
    rw [e1, e2, h1, h2, Nat.add_comm]

/-- Upper tail `#{v : wins v >= c}` (binomial weights). -/
def upTail (n c : Nat) : Nat := wsum (P n) (fun w => if c ≤ w then 1 else 0)

/-- Lower tail `#{v : wins v <= L}`, the numerator of McNemar's exact p-value. -/
def lowTail (n L : Nat) : Nat := wsum (P n) (fun w => if w ≤ L then 1 else 0)

theorem upTail_sem (n c : Nat) :
    upTail n c = sumOver (fun v => if c ≤ wins v then 1 else 0) (vecs n) :=
  (sum_vecs n (fun w => if c ≤ w then 1 else 0)).symm

theorem upTail_le_lowTail (n c : Nat) : upTail n c ≤ lowTail n (n - c) := by
  have b : lowTail n (n - c) =
      sumOver (fun v => if n - wins v ≤ n - c then 1 else 0) (vecs n) :=
    (sum_vecs n (fun w => if w ≤ n - c then 1 else 0)).symm.trans
      (sum_vecs_flip n (fun w => if w ≤ n - c then 1 else 0))
  rw [upTail_sem, b]
  apply sumOver_le
  intro v _
  by_cases h : c ≤ wins v
  · have h' : n - wins v ≤ n - c := by omega
    simp [h, h']
  · simp [h]

theorem lowTail_mono (n L M : Nat) (h : L ≤ M) : lowTail n L ≤ lowTail n M := by
  unfold lowTail
  apply wsum_le
  intro k
  by_cases hk : k ≤ L
  · have hk' : k ≤ M := by omega
    simp [hk, hk']
  · simp [hk]

/-! ## Part 1 - the NEG_09 win gate and its exact size on a fresh sample -/

/-- The NEG_09 claim gate on `D = n10 + n01` discordant pairs with `n10 = W`, at
    two-sided level `alpha = num/den` (`num < den`): `n10 > n01` and McNemar's exact
    two-sided `p = 2 * P(Bin(D,1/2) <= n01) <= alpha`, cleared of denominators.
    (`min(1, p) <= alpha` is the same test when `alpha < 1`.) -/
def gate (num den D W : Nat) : Bool :=
  decide (D < 2 * W) && decide (2 * lowTail D (D - W) * den ≤ num * 2 ^ D)

theorem gate_mono (num den D W W' : Nat) (hw : W ≤ W') (hg : gate num den D W = true) :
    gate num den D W' = true := by
  simp only [gate, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
  refine ⟨by omega, ?_⟩
  have hm := lowTail_mono D (D - W') (D - W) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right den (Nat.mul_le_mul_left 2 hm)) hg.2

/-- Two kernel-checkable facts pin the gate to a threshold `W >= c` for all `W`. -/
theorem gate_threshold (num den D c : Nat) (hc : gate num den D c = true)
    (hprev : c = 0 ∨ gate num den D (c - 1) = false) :
    ∀ W, gate num den D W = decide (c ≤ W) := by
  intro W
  by_cases hW : c ≤ W
  · rw [gate_mono num den D c W hW hc]
    simp [hW]
  · have hWf : gate num den D W = false := by
      cases hprev with
      | inl h0 => omega
      | inr hp =>
        cases hgw : gate num den D W with
        | false => rfl
        | true =>
          have h := gate_mono num den D W (c - 1) (by omega) hgw
          rw [hp] at h
          cases h
    rw [hWf]
    simp [hW]

theorem exists_threshold (p : Nat → Bool) : ∀ n, ∃ c, c ≤ n ∧
    (∀ w, w < c → p w = false) ∧ (p c = true ∨ c = n) := by
  intro n
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, fun w hw => absurd hw (Nat.not_lt_zero w), Or.inr rfl⟩
  | succ n ih =>
    obtain ⟨c, hcn, hbelow, hcase⟩ := ih
    cases hpc : p c with
    | true => exact ⟨c, by omega, hbelow, Or.inl hpc⟩
    | false =>
      have hcn' : c = n := by
        cases hcase with
        | inl h => rw [hpc] at h; cases h
        | inr h => exact h
      refine ⟨n + 1, Nat.le_refl _, ?_, Or.inr rfl⟩
      intro w hw
      by_cases hwn : w < c
      · exact hbelow w hwn
      · have hwc : w = c := by omega
        rw [hwc]
        exact hpc

/-- Number of null sign vectors on which the NEG_09 gate rejects. -/
def rejFresh (num den D : Nat) : Nat :=
  sumOver (fun v => if gate num den D (wins v) then 1 else 0) (vecs D)

/-- **Exact level of the NEG_09 gate.** On `D` fresh discordant pairs, the claim
    gate rejects with probability `<= alpha/2` (directional half of two-sided
    `alpha`), for every `D` and every `alpha = num/den`. -/
theorem gate_size (num den D : Nat) : 2 * rejFresh num den D * den ≤ num * 2 ^ D := by
  obtain ⟨c, _, hbelow, hcase⟩ := exists_threshold (gate num den D) (D + 1)
  have hle : rejFresh num den D ≤ upTail D c := by
    rw [upTail_sem]
    apply sumOver_le
    intro v _
    cases hg : gate num den D (wins v) with
    | false => simp
    | true =>
      have hcw : c ≤ wins v := by
        apply Nat.le_of_not_lt
        intro hlt
        rw [hbelow _ hlt] at hg
        cases hg
      simp [hcw]
  cases hcase with
  | inl hgc =>
    have hb : 2 * lowTail D (D - c) * den ≤ num * 2 ^ D := by
      simp only [gate, Bool.and_eq_true, decide_eq_true_eq] at hgc
      exact hgc.2
    exact Nat.le_trans (Nat.mul_le_mul_right den
      (Nat.mul_le_mul_left 2 (Nat.le_trans hle (upTail_le_lowTail D c)))) hb
  | inr hcD =>
    have hz : upTail D c = 0 := by
      rw [upTail_sem]
      have : sumOver (fun v => if c ≤ wins v then 1 else 0) (vecs D) ≤
          sumOver (fun _ => 0) (vecs D) := by
        apply sumOver_le
        intro v hv
        have := wins_le_of_mem D v hv
        have hn : ¬ c ≤ wins v := by omega
        simp [hn]
      rw [sumOver_zero] at this
      omega
    have h0 : rejFresh num den D = 0 := by omega
    rw [h0]
    simp

theorem gate_count_eq_upTail (num den D c : Nat)
    (hg : ∀ W, gate num den D W = decide (c ≤ W)) : rejFresh num den D = upTail D c := by
  unfold rejFresh
  rw [upTail_sem]
  apply sumOver_congr
  intro v _
  rw [hg]
  by_cases h : c ≤ wins v <;> simp [h]

/-! ## Part 2 - seed sharding: pooled disjoint shards are exactly one fresh sample -/

/-- `cat L V`: every `v ∈ V` followed by every `w ∈ L` (product of sign spaces). -/
def cat (L : List (List Bool)) : List (List Bool) → List (List Bool)
  | [] => []
  | v :: vs => L.map (fun w => v ++ w) ++ cat L vs

/-- Joint sign space of disjoint seed shards with `ds[s]` discordant pairs each. -/
def shardVecs : List Nat → List (List Bool)
  | [] => [[]]
  | d :: ds => cat (shardVecs ds) (vecs d)

def total : List Nat → Nat
  | [] => 0
  | d :: ds => d + total ds

theorem sumOver_cat (f : List Bool → Nat) (L V : List (List Bool)) :
    sumOver f (cat L V) = sumOver (fun v => sumOver (fun w => f (v ++ w)) L) V := by
  induction V with
  | nil => rfl
  | cons v vs ih => simp only [cat, sumOver_append, sumOver_map, ih, sumOver]

/-- **Convolution law** (Vandermonde in sign-space form). -/
theorem conv (d : Nat) : ∀ (m : Nat) (g : Nat → Nat),
    sumOver (fun v => sumOver (fun w => g (wins v + wins w)) (vecs m)) (vecs d) =
      sumOver (fun u => g (wins u)) (vecs (d + m)) := by
  induction d with
  | zero =>
    intro m g
    simp [vecs, sumOver, wins]
  | succ d ih =>
    intro m g
    have e : (fun v => sumOver (fun w => g (wins v + 1 + wins w)) (vecs m)) =
        (fun v => sumOver (fun w => (fun k => g (k + 1)) (wins v + wins w)) (vecs m)) := by
      funext v
      apply sumOver_congr
      intro w _
      simp only []
      rw [Nat.add_right_comm]
    rw [show d + 1 + m = (d + m) + 1 by omega]
    simp only [vecs, sumOver_append, sumOver_map, wins]
    rw [e, ih m (fun k => g (k + 1)), ih m g]

/-- **Seed-shard exchangeability.** For any shard sizes, every statistic of the
    pooled win count has exactly the law it has on one fresh sample of
    `total ds` discordant pairs. -/
theorem shard_exchangeable (ds : List Nat) : ∀ g : Nat → Nat,
    sumOver (fun u => g (wins u)) (shardVecs ds) =
      sumOver (fun u => g (wins u)) (vecs (total ds)) := by
  induction ds with
  | nil => intro g; rfl
  | cons d ds ih =>
    intro g
    simp only [shardVecs, total, sumOver_cat, wins_append]
    have e : (fun v => sumOver (fun w => g (wins v + wins w)) (shardVecs ds)) =
        (fun v => sumOver (fun w => g (wins v + wins w)) (vecs (total ds))) := by
      funext v
      exact ih (fun k => g (wins v + k))
    rw [e]
    exact conv d (total ds) g

/-- Pooled NEG_09 rejections over the joint sign space of disjoint shards. -/
def rejSharded (num den : Nat) (ds : List Nat) : Nat :=
  sumOver (fun u => if gate num den (total ds) (wins u) then 1 else 0) (shardVecs ds)

/-- **Target (1), exact form.** Seed-sharded pooling has *exactly* the size of the
    single fresh-sample McNemar test on `total ds` pairs. -/
theorem sharded_pooled_exact (num den : Nat) (ds : List Nat) :
    rejSharded num den ds = rejFresh num den (total ds) ∧
      sumOver (fun _ => 1) (shardVecs ds) = 2 ^ total ds :=
  ⟨shard_exchangeable ds (fun k => if gate num den (total ds) k then 1 else 0),
   (shard_exchangeable ds (fun _ => 1)).trans (card_vecs (total ds))⟩

/-- **Target (1).** Seed-sharded pooled exact McNemar keeps size `<= alpha/2 <= alpha`. -/
theorem sharded_pooled_size_le (num den : Nat) (ds : List Nat) :
    2 * rejSharded num den ds * den ≤ num * sumOver (fun _ => 1) (shardVecs ds) := by
  rw [(sharded_pooled_exact num den ds).1, (sharded_pooled_exact num den ds).2]
  exact gate_size num den (total ds)
/-! ## Part 3 - NEG_09 v1 pooling of seeds that re-score the same items -/

/-- Fully persistent world: all `S` seeds return the same sign vector `v` on the
    same `D` reused discordant items, so NEG_09 v1 pools `n10 = S * wins v` out of
    `S * D` "pairs". -/
def dupRej (num den S D : Nat) : Nat :=
  sumOver (fun v => if gate num den (S * D) (S * wins v) then 1 else 0) (vecs D)

/-- Independent world: the `S` seeds' signs on the reused items are independent. -/
def indepRej (num den S D : Nat) : Nat :=
  sumOver (fun u => if gate num den (S * D) (wins u) then 1 else 0)
    (shardVecs (List.replicate S D))

/-- Type-I numerator of NEG_09 v1 pooling under the replicate-correlation null with
    seed-to-seed sign correlation `rho = ra/rb`: with probability `rho` every seed
    returns the same signs, otherwise the seeds are independent.  The common
    denominator is `rb * 2^(S*D)`. -/
def naiveNum (num den S D ra rb : Nat) : Nat :=
  ra * dupRej num den S D * 2 ^ (S * D - D) + (rb - ra) * indepRej num den S D

theorem total_replicate (S D : Nat) : total (List.replicate S D) = S * D := by
  induction S with
  | zero => simp [total]
  | succ S ih =>
    simp only [List.replicate_succ, total, ih, Nat.succ_mul]
    omega

theorem indep_exact (num den S D : Nat) :
    indepRej num den S D = rejFresh num den (S * D) := by
  have h := shard_exchangeable (List.replicate S D)
    (fun k => if gate num den (S * D) k then 1 else 0)
  rw [total_replicate] at h
  exact h

/-- Exact finite lower bound: `size >= rho * dupRej / 2^D`. -/
theorem naive_size_ge (num den S D ra rb : Nat) (hS : 1 ≤ S) :
    ra * dupRej num den S D * 2 ^ (S * D) ≤ naiveNum num den S D ra rb * 2 ^ D := by
  have hD : D ≤ S * D := by
    have := Nat.mul_le_mul_right D hS
    simpa using this
  have e : 2 ^ (S * D) = 2 ^ (S * D - D) * 2 ^ D := by
    rw [← Nat.pow_add]
    congr 1
    omega
  unfold naiveNum
  rw [e, Nat.add_mul, ← Nat.mul_assoc]
  exact Nat.le_add_right _ _

/-- **Target (2), general form.** If `rho * dupRej / 2^D > alpha`, NEG_09 v1 pooling
    has Type-I error strictly above `alpha` (not merely above `alpha/2`). -/
theorem naive_inflates (num den S D ra rb : Nat) (hS : 1 ≤ S)
    (h : num * rb * 2 ^ D < ra * dupRej num den S D * den) :
    num * (rb * 2 ^ (S * D)) < naiveNum num den S D ra rb * den := by
  have hge := naive_size_ge num den S D ra rb hS
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ D)
  calc num * (rb * 2 ^ (S * D)) * 2 ^ D = (num * rb * 2 ^ D) * 2 ^ (S * D) := by ac_rfl
    _ < (ra * dupRej num den S D * den) * 2 ^ (S * D) :=
        Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
    _ = (ra * dupRej num den S D * 2 ^ (S * D)) * den := by ac_rfl
    _ ≤ (naiveNum num den S D ra rb * 2 ^ D) * den := Nat.mul_le_mul_right den hge
    _ = naiveNum num den S D ra rb * den * 2 ^ D := by ac_rfl

theorem dup_eq_upTail (num den S D c k : Nat)
    (hg : ∀ W, gate num den (S * D) W = decide (c ≤ W))
    (hk : ∀ w, c ≤ S * w ↔ k ≤ w) : dupRej num den S D = upTail D k := by
  unfold dupRej
  rw [upTail_sem]
  apply sumOver_congr
  intro v _
  rw [hg]
  by_cases h : k ≤ wins v
  · have h' : c ≤ S * wins v := (hk (wins v)).2 h
    simp [h, h']
  · have h' : ¬ c ≤ S * wins v := fun h'' => h ((hk (wins v)).1 h'')
    simp [h, h']

/-! ## Part 4 - blinded discordance re-planning, and the unblinded boundary -/

/-- Two-stage design: stage 1 yields `D1` discordant pairs; a blinded plan (a
    function of the count `D1` only, never of the signs) fixes the total `plan D1`;
    NEG_09 is applied once to the `plan D1` pooled pairs. -/
def rejBlind (num den : Nat) (plan : Nat → Nat) (D1 : Nat) : Nat :=
  sumOver (fun v1 => sumOver (fun v2 =>
      if gate num den (plan D1) (wins v1 + wins v2) then 1 else 0)
    (vecs (plan D1 - D1))) (vecs D1)

/-- **Target (3), exact form.** Conditional on the stage-1 discordance count, the
    blinded re-planned test has exactly the size of the fixed-`D` exact McNemar
    test with `D = plan D1`. -/
theorem blinded_replan_exact (num den : Nat) (plan : Nat → Nat) (D1 : Nat)
    (hplan : D1 ≤ plan D1) :
    rejBlind num den plan D1 = rejFresh num den (plan D1) ∧
      sumOver (fun _ => sumOver (fun _ => 1) (vecs (plan D1 - D1))) (vecs D1) =
        2 ^ plan D1 := by
  have e : D1 + (plan D1 - D1) = plan D1 := by omega
  have h := conv D1 (plan D1 - D1) (fun k => if gate num den (plan D1) k then 1 else 0)
  have hc := conv D1 (plan D1 - D1) (fun _ => 1)
  rw [e] at h hc
  exact ⟨h, hc.trans (card_vecs (plan D1))⟩

/-- **Target (3).** Blinded re-planning keeps conditional size `<= alpha/2 <= alpha`
    for every stage-1 count, hence unconditionally. -/
theorem blinded_replan_size_le (num den : Nat) (plan : Nat → Nat) (D1 : Nat)
    (hplan : D1 ≤ plan D1) : 2 * rejBlind num den plan D1 * den ≤ num * 2 ^ plan D1 := by
  rw [(blinded_replan_exact num den plan D1 hplan).1]
  exact gate_size num den (plan D1)

theorem sum_vecs2 (a b : Nat) (F : Nat → Nat → Nat) :
    sumOver (fun v1 => sumOver (fun v2 => F (wins v1) (wins v2)) (vecs b)) (vecs a) =
      wsum (P a) (fun w1 => wsum (P b) (fun w2 => F w1 w2)) := by
  have e : (fun v1 => sumOver (fun v2 => F (wins v1) (wins v2)) (vecs b)) =
      (fun v1 => wsum (P b) (fun w2 => F (wins v1) w2)) := by
    funext v1
    exact sum_vecs b (fun w2 => F (wins v1) w2)
  rw [e]
  exact sum_vecs a (fun w1 => wsum (P b) (fun w2 => F w1 w2))

theorem sum_vecs3 (a b c : Nat) (F : Nat → Nat → Nat → Nat) :
    sumOver (fun v1 => sumOver (fun v2 => sumOver (fun v3 =>
        F (wins v1) (wins v2) (wins v3)) (vecs c)) (vecs b)) (vecs a) =
      wsum (P a) (fun w1 => wsum (P b) (fun w2 => wsum (P c) (fun w3 => F w1 w2 w3))) := by
  have e : (fun v1 => sumOver (fun v2 => sumOver (fun v3 =>
        F (wins v1) (wins v2) (wins v3)) (vecs c)) (vecs b)) =
      (fun v1 => wsum (P b) (fun w2 => wsum (P c) (fun w3 => F (wins v1) w2 w3))) := by
    funext v1
    exact sum_vecs2 b c (fun w2 w3 => F (wins v1) w2 w3)
  rw [e]
  exact sum_vecs a (fun w1 => wsum (P b) (fun w2 => wsum (P c) (fun w3 => F w1 w2 w3)))

/-- Unblinded two-look countermodel: read the signs after 8 discordant pairs and
    stop with a claim if NEG_09 already passes; otherwise add 4 and test all 12. -/
def peek2Rej : Nat :=
  sumOver (fun v1 => sumOver (fun v2 =>
      if gate 1 100 8 (wins v1) || gate 1 100 12 (wins v1 + wins v2) then 1 else 0)
    (vecs 4)) (vecs 8)

/-- Unblinded three-look countermodel: looks after 8, 15 and 26 discordant pairs. -/
def peek3Rej : Nat :=
  sumOver (fun v1 => sumOver (fun v2 => sumOver (fun v3 =>
      if gate 1 100 8 (wins v1) || gate 1 100 15 (wins v1 + wins v2) ||
          gate 1 100 26 (wins v1 + wins v2 + wins v3) then 1 else 0)
    (vecs 11)) (vecs 7)) (vecs 8)

/-! ## Part 5 - kernel-checked instances at alpha = 1/100 (two-sided) -/

theorem gate8 : ∀ W, gate 1 100 8 W = decide (8 ≤ W) :=
  gate_threshold 1 100 8 8 (by decide +kernel) (Or.inr (by decide +kernel))
theorem gate12 : ∀ W, gate 1 100 12 W = decide (11 ≤ W) :=
  gate_threshold 1 100 12 11 (by decide +kernel) (Or.inr (by decide +kernel))
theorem gate15 : ∀ W, gate 1 100 15 W = decide (13 ≤ W) :=
  gate_threshold 1 100 15 13 (by decide +kernel) (Or.inr (by decide +kernel))
theorem gate26 : ∀ W, gate 1 100 26 W = decide (20 ≤ W) :=
  gate_threshold 1 100 26 20 (by decide +kernel) (Or.inr (by decide +kernel))
theorem gate50 : ∀ W, gate 1 100 50 W = decide (35 ≤ W) :=
  gate_threshold 1 100 50 35 (by decide +kernel) (Or.inr (by decide +kernel))
theorem gate60 : ∀ W, gate 1 100 60 W = decide (41 ≤ W) :=
  gate_threshold 1 100 60 41 (by decide +kernel) (Or.inr (by decide +kernel))
theorem gate100 : ∀ W, gate 1 100 100 W = decide (64 ≤ W) :=
  gate_threshold 1 100 100 64 (by decide +kernel) (Or.inr (by decide +kernel))
theorem gate200 : ∀ W, gate 1 100 200 W = decide (119 ≤ W) :=
  gate_threshold 1 100 200 119 (by decide +kernel) (Or.inr (by decide +kernel))

theorem dup_S3 : dupRej 1 100 3 20 = upTail 20 14 :=
  dup_eq_upTail 1 100 3 20 41 14 gate60 (fun w => by omega)
theorem dup_S5 : dupRej 1 100 5 20 = upTail 20 13 :=
  dup_eq_upTail 1 100 5 20 64 13 gate100 (fun w => by omega)
theorem dup_S10 : dupRej 1 100 10 20 = upTail 20 12 :=
  dup_eq_upTail 1 100 10 20 119 12 gate200 (fun w => by omega)

/-- Exact Type-I numerators (denominator `rb * 2^(S*20)`) for `D = 20` reused items. -/
theorem naive_exact_cells (ra rb : Nat) :
    naiveNum 1 100 3 20 ra rb = ra * upTail 20 14 * 2 ^ 40 + (rb - ra) * upTail 60 41 ∧
    naiveNum 1 100 5 20 ra rb = ra * upTail 20 13 * 2 ^ 80 + (rb - ra) * upTail 100 64 ∧
    naiveNum 1 100 10 20 ra rb = ra * upTail 20 12 * 2 ^ 180 + (rb - ra) * upTail 200 119 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold naiveNum
    rw [dup_S3, indep_exact, gate_count_eq_upTail 1 100 (3 * 20) 41 gate60]
  · unfold naiveNum
    rw [dup_S5, indep_exact, gate_count_eq_upTail 1 100 (5 * 20) 64 gate100]
  · unfold naiveNum
    rw [dup_S10, indep_exact, gate_count_eq_upTail 1 100 (10 * 20) 119 gate200]

/-- **Target (2), all nine cells.** For `S ∈ {3,5,10}` and `rho ∈ {1/5,1/2,4/5}`,
    NEG_09 v1 pooling of `S` seeds over the same 20 discordant items has Type-I
    error strictly greater than the nominal two-sided `alpha = 1/100`. -/
theorem naive_inflation_nine_cells (S ra rb : Nat)
    (hS : S = 3 ∨ S = 5 ∨ S = 10)
    (hr : (ra = 1 ∧ rb = 5) ∨ (ra = 1 ∧ rb = 2) ∨ (ra = 4 ∧ rb = 5)) :
    1 * (rb * 2 ^ (S * 20)) < naiveNum 1 100 S 20 ra rb * 100 := by
  rcases hS with rfl | rfl | rfl
  · apply naive_inflates 1 100 3 20 ra rb (by decide)
    rw [dup_S3]
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · apply naive_inflates 1 100 5 20 ra rb (by decide)
    rw [dup_S5]
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · apply naive_inflates 1 100 10 20 ra rb (by decide)
    rw [dup_S10]
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

/-- **Sharpness of (3), two looks.** Reading the signs breaks the exact size
    guarantee: the realised size `24/4096 = 0.00586` exceeds `alpha/2`. -/
theorem unblinded_peek2_breaks_exact_size : 1 * 2 ^ 12 < 2 * peek2Rej * 100 := by
  have h : peek2Rej = wsum (P 8) (fun w1 => wsum (P 4) (fun w2 =>
      if gate 1 100 8 w1 || gate 1 100 12 (w1 + w2) then 1 else 0)) :=
    sum_vecs2 8 4 (fun a b => if gate 1 100 8 a || gate 1 100 12 (a + b) then 1 else 0)
  rw [h]
  simp only [gate8, gate12]
  decide +kernel

/-- **Sharpness of (3), three looks.** A sign-reading rule exceeds even the full
    two-sided `alpha = 1/100`. -/
theorem unblinded_peek3_exceeds_alpha : 1 * 2 ^ 26 < peek3Rej * 100 := by
  have h : peek3Rej = wsum (P 8) (fun w1 => wsum (P 7) (fun w2 => wsum (P 11) (fun w3 =>
      if gate 1 100 8 w1 || gate 1 100 15 (w1 + w2) || gate 1 100 26 (w1 + w2 + w3)
      then 1 else 0))) :=
    sum_vecs3 8 7 11 (fun a b c => if gate 1 100 8 a || gate 1 100 15 (a + b) ||
      gate 1 100 26 (a + b + c) then 1 else 0)
  rw [h]
  simp only [gate8, gate15, gate26]
  decide +kernel

/-- **Realizability witness.** All hypotheses are jointly satisfiable on
    non-degenerate instances at `alpha = 1/100`: (1) three disjoint shards with
    13, 17, 20 discordant pairs reject with positive probability and size
    `<= alpha/2`; (2) S = 3 reused seeds with `rho = 1/5` exceed `alpha`; (3) the
    blinded plan `D1 ↦ D1 + 20` at `D1 = 30` rejects with positive probability and
    size `<= alpha/2`; (4) the three-look sign-reading rule exceeds `alpha`. -/
theorem realizability_witness :
    (0 < rejSharded 1 100 [13, 17, 20] ∧
      2 * rejSharded 1 100 [13, 17, 20] * 100 ≤
        1 * sumOver (fun _ => 1) (shardVecs [13, 17, 20])) ∧
    (1 * (5 * 2 ^ (3 * 20)) < naiveNum 1 100 3 20 1 5 * 100) ∧
    (0 < rejBlind 1 100 (fun d => d + 20) 30 ∧
      2 * rejBlind 1 100 (fun d => d + 20) 30 * 100 ≤ 1 * 2 ^ 50) ∧
    (1 * 2 ^ 26 < peek3Rej * 100) := by
  refine ⟨⟨?_, sharded_pooled_size_le 1 100 [13, 17, 20]⟩,
    naive_inflation_nine_cells 3 1 5 (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩),
    ⟨?_, blinded_replan_size_le 1 100 (fun d => d + 20) 30 (by decide)⟩,
    unblinded_peek3_exceeds_alpha⟩
  · rw [(sharded_pooled_exact 1 100 [13, 17, 20]).1,
      gate_count_eq_upTail 1 100 (total [13, 17, 20]) 35 gate50]
    decide +kernel
  · rw [(blinded_replan_exact 1 100 (fun d => d + 20) 30 (by decide)).1,
      gate_count_eq_upTail 1 100 50 35 gate50]
    decide +kernel
end V5M35

/-! ## Axiom audit (expected: at most propext, Quot.sound, Classical.choice) -/

#print axioms V5M35.sum_vecs
#print axioms V5M35.sum_vecs_flip
#print axioms V5M35.upTail_le_lowTail
#print axioms V5M35.gate_threshold
#print axioms V5M35.gate_size
#print axioms V5M35.conv
#print axioms V5M35.shard_exchangeable
#print axioms V5M35.sharded_pooled_exact
#print axioms V5M35.sharded_pooled_size_le
#print axioms V5M35.naive_size_ge
#print axioms V5M35.naive_inflates
#print axioms V5M35.naive_exact_cells
#print axioms V5M35.naive_inflation_nine_cells
#print axioms V5M35.blinded_replan_exact
#print axioms V5M35.blinded_replan_size_le
#print axioms V5M35.unblinded_peek2_breaks_exact_size
#print axioms V5M35.unblinded_peek3_exceeds_alpha
#print axioms V5M35.realizability_witness
