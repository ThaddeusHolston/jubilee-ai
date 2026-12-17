import Std

/- [PROVED] Finite own-route calculus. Log densities are integer ticks supplied by a
   fixed compiler. Exchangeable finite laws are lists of equiprobable outcomes.
   No assertion about estimated densities being the true population densities. -/
set_option autoImplicit false
namespace OptimalOwnRouteBayes

def tailCount (xs : List Int) (x : Int) : Nat :=
  (xs.filter fun y => decide (x ≤ y)).length

def passes (xs : List Int) (t : Nat) (x : Int) : Bool := decide (tailCount xs x ≤ t)

theorem test_rank (cal : List Int) (x : Int) :
    tailCount (x :: cal) x = 1 + tailCount cal x := by
  simp [tailCount, Nat.add_comm]

private theorem filter_le {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] at h₁ ⊢ <;> omega

/-- The worst rank within a tie is used, so no distinctness assumption is needed. -/
theorem rank_count_le (xs : List Int) (t : Nat) :
    (xs.filter (passes xs t)).length ≤ t := by
  cases h : (xs.filter (passes xs t)).min? with
  | none =>
    have he : xs.filter (passes xs t) = [] := List.min?_eq_none_iff.mp h
    simp [he]
  | some z =>
    obtain ⟨hm, hmin⟩ := List.min?_eq_some_iff.mp h
    have hz : tailCount xs z ≤ t := of_decide_eq_true (List.mem_filter.mp hm).2
    refine Nat.le_trans (filter_le xs (passes xs t) (fun y => decide (z ≤ y)) ?_) hz
    exact fun y hy hp => decide_eq_true (hmin y (List.mem_filter.mpr ⟨hy, hp⟩))

abbrev Row := Nat → Int

/-- Sufficient exchangeability: a transitive family of coordinate permutations
    preserving the law, with a fixed distinguished test coordinate. -/
def Exchangeable (rows : List Row) (ix : List Nat) (test : Nat) : Prop :=
  test ∈ ix ∧ ix.Nodup ∧ ∀ j ∈ ix, ∃ σ : Nat → Nat,
    σ test = j ∧ (ix.map σ).Perm ix ∧ (rows.map fun r => r ∘ σ).Perm rows

def hit (ix : List Nat) (t : Nat) (i : Nat) (r : Row) : Bool :=
  passes (ix.map r) t (r i)

private theorem equal_hits {rows : List Row} {ix : List Nat} {test : Nat}
    (h : Exchangeable rows ix test) (t j : Nat) (hj : j ∈ ix) :
    (rows.filter (hit ix t j)).length = (rows.filter (hit ix t test)).length := by
  obtain ⟨σ, hs, hi, hr⟩ := h.2.2 j hj
  have he : (hit ix t test ∘ fun r : Row => r ∘ σ) = hit ix t j := by
    funext r
    have hp : (ix.map (r ∘ σ)).Perm (ix.map r) := by
      simpa only [List.map_map] using hi.map r
    have hc := (hp.filter (fun y => decide (r j ≤ y))).length_eq
    simp only [Function.comp_apply, hit, passes, tailCount, hs, hc]
    rfl
  have hh := (hr.filter (hit ix t test)).length_eq
  rwa [List.filter_map, he, List.length_map] at hh

private def countPairs {A B : Type} (f : A → B → Bool) (as : List A) (bs : List B) : Nat :=
  (as.map fun a => (bs.filter (f a)).length).sum

private theorem count_cons {A B : Type} (f : A → B → Bool) (as : List A)
    (b : B) (bs : List B) :
    countPairs f as (b::bs) = (as.filter (fun a => f a b)).length + countPairs f as bs := by
  induction as with
  | nil => simp [countPairs]
  | cons a as ih =>
    unfold countPairs at *
    cases hf : f a b <;> simp [hf] at * <;> omega

private theorem row_bound (ix : List Nat) (t : Nat) (rows : List Row) :
    countPairs (hit ix t) ix rows ≤ rows.length * t := by
  induction rows with
  | nil =>
    induction ix with
    | nil => simp [countPairs]
    | cons a ix ih =>
      have aux : ∀ l : List Nat, (l.map (fun _ => (0 : Nat))).sum = 0 := by
        intro l
        induction l <;> simp_all
      simp [countPairs, aux]
  | cons r rows ih =>
    have hh := rank_count_le (ix.map r) t
    rw [List.filter_map, List.length_map] at hh
    rw [count_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ t]
    exact Nat.add_le_add hh ih

/-- Discrete probability, after clearing denominators: P(test rank ≤ t) ≤ t / N. -/
theorem exchangeable_conformal_bound {rows : List Row} {ix : List Nat} {test : Nat}
    (h : Exchangeable rows ix test) (t : Nat) :
    ix.length * (rows.filter (hit ix t test)).length ≤ rows.length * t := by
  have hc : ∀ l : List Nat, (∀ i ∈ l, i ∈ ix) →
      countPairs (hit ix t) l rows = l.length * (rows.filter (hit ix t test)).length := by
    intro l
    induction l with
    | nil => simp [countPairs]
    | cons i l ih =>
      intro hs
      have h₁ := equal_hits h t i (hs i List.mem_cons_self)
      have h₂ := ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))
      unfold countPairs at *
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, h₁, h₂]
      omega
  rw [← hc ix (fun _ hi => hi)]
  exact row_bound ix t rows

/-- The exact finite-sample budget in rational units a/b, including the zero-power grid. -/
theorem rational_conformal_bound {rows : List Row} {ix : List Nat} {test : Nat}
    (h : Exchangeable rows ix test) (a b : Nat) (_hb : 0 < b) :
    ix.length * (rows.filter (hit ix (ix.length*a/b) test)).length ≤ rows.length * (ix.length*a/b) ∧
    (ix.length*a/b)*b ≤ ix.length*a :=
  ⟨exchangeable_conformal_bound h _, Nat.div_mul_le_self _ _⟩

structure Anchor where
  log0 : Nat → Int
  calibration : List Nat
  budget : Nat
  policy : List UInt8

structure Own where
  logK : Nat → Int
  payloadOK : Nat → Bool
  bytes : List UInt8

structure Slot where
  id : Nat
  evidence : Nat → Int
  cal : List Int
  budget : Nat
  payloadOK : Nat → Bool
  bytes : List UInt8

def compileSlot (w : Anchor) (id : Nat) (d : Own) : Slot :=
  let score := fun q => d.logK q - w.log0 q
  ⟨id, score, w.calibration.map score, w.budget, d.payloadOK, d.bytes⟩

def gate (s : Slot) (q : Nat) : Bool :=
  s.payloadOK q && decide (1 + tailCount s.cal (s.evidence q) ≤ s.budget)

theorem gate_rank (s : Slot) (q : Nat) :
    gate s q = (s.payloadOK q && passes (s.evidence q :: s.cal) s.budget (s.evidence q)) := by
  simp [gate, passes, test_rank]

theorem own_route_locality (w : Anchor) (d d' : Nat → Own) (i : Nat) (h : d i = d' i) :
    compileSlot w i (d i) = compileSlot w i (d' i) := by rw [h]

def leId (a b : Nat) : Bool := decide (a ≤ b)
def canonical (l : List Nat) : List Nat := l.mergeSort leId
private theorem ordered (l : List Nat) :
    (canonical l).Pairwise (fun a b => leId a b = true) := by
  apply List.pairwise_mergeSort
  · intro a b c; simp [leId]; omega
  · intro a b; simp [leId]; omega

def cold (w : Anchor) (d : Nat → Own) (ids : List Nat) : List Slot :=
  (canonical ids).map (fun i => compileSlot w i (d i))

def keep (erased : List Nat) (i : Nat) : Bool := decide (i ∉ erased)

def hot (bank : List Slot) (erased : List Nat) : List Slot :=
  bank.filter (fun s => keep erased s.id)

theorem hot_eq_cold (w : Anchor) (d : Nat → Own) (ids del rebuild : List Nat)
    (hp : (ids.filter (keep del)).Perm rebuild) :
    hot (cold w d ids) del = cold w d rebuild := by
  have he : (canonical ids).filter (keep del) = canonical rebuild := by
    apply List.Perm.eq_of_pairwise (le := fun a b => leId a b = true)
    · intro a b _ _; simp [leId]; omega
    · exact (ordered ids).sublist List.filter_sublist
    · exact ordered rebuild
    · exact ((List.mergeSort_perm ids leId).filter (keep del)).trans
        (hp.trans (List.mergeSort_perm rebuild leId).symm)
  unfold hot cold
  rw [List.filter_map]
  exact congrArg (List.map (fun i => compileSlot w i (d i))) he

theorem order_invariance (w : Anchor) (d : Nat → Own) (a b s t : List Nat)
    (hp : a.Perm b) (hd : s.Perm t) :
    hot (cold w d a) s = hot (cold w d b) t := by
  have he : keep s = keep t := by funext i; simp [keep, hd.mem_iff]
  rw [hot_eq_cold w d a s _ (hp.filter (keep s)), he,
      hot_eq_cold w d b t _ (List.Perm.refl _)]

theorem delSHA_zero {α : Type} (serializeHash : Anchor → List Slot → α)
    (w : Anchor) (d : Nat → Own) (ids del rebuild : List Nat)
    (hp : (ids.filter (keep del)).Perm rebuild) :
    serializeHash w (hot (cold w d ids) del) = serializeHash w (cold w d rebuild) :=
  congrArg (serializeHash w) (hot_eq_cold w d ids del rebuild hp)


/-- Any further gates, including payload contraction and identification, only shrink the event. -/
theorem ood_false_admission {rows : List Row} {ix : List Nat} {test : Nat}
    (h : Exchangeable rows (test :: ix) test) (t : Nat) (accept : Row → Bool)
    (requiresRank : ∀ r ∈ rows, accept r = true → 1 + tailCount (ix.map r) (r test) ≤ t) :
    (ix.length+1) * (rows.filter accept).length ≤ rows.length * t := by
  apply Nat.le_trans _ (exchangeable_conformal_bound h t)
  apply Nat.mul_le_mul_left
  apply filter_le
  intro r hr ha
  simpa only [hit, passes, List.map_cons, test_rank, decide_eq_true_eq] using requiresRank r hr ha

theorem hot_sequential (bank : List Slot) (a b : List Nat) :
    hot (hot bank a) b = hot bank (a ++ b) := by
  simp [hot, List.filter_filter, keep, Bool.and_comm]

/-- A cell is represented by a partial negative squared distance and any list
    of residual coordinate differences. Omitting the residual gives an upper bound. -/
def residualSq : List Int → Int
  | [] => 0
  | x :: xs => x*x + residualSq xs

theorem residual_upper (partialScore : Int) (xs : List Int) :
    partialScore - residualSq xs ≤ partialScore := by
  have h : 0 ≤ residualSq xs := by
    induction xs with
    | nil => exact Int.le_refl _
    | cons x xs ih =>
      apply Int.add_nonneg _ ih
      cases x with
      | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
      | negSucc n => exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  omega

structure Winner where
  score : Int
  id : Nat
  deriving DecidableEq, Repr

/-- ID zero is BASE. Revocable IDs start at one. BASE wins a zero tie. -/
def base : Winner := ⟨0, 0⟩

def improve (q : Nat) (best : Winner) (s : Slot) : Winner :=
  if gate s q && decide (best.score < s.evidence q ∨
       (best.score = s.evidence q ∧ s.id < best.id)) then
    ⟨s.evidence q, s.id⟩
  else best

def brute (q : Nat) (l : List Slot) (best : Winner) : Winner :=
  l.foldl (improve q) best

/-- A true maximum, including the canonical ID tie-break. -/
def dominates (b a : Winner) : Prop :=
  a.score < b.score ∨ (a.score = b.score ∧ b.id ≤ a.id)

private theorem improve_spec (q : Nat) (b : Winner) (s : Slot) :
    dominates (improve q b s) b ∧
    (gate s q = true → dominates (improve q b s) ⟨s.evidence q, s.id⟩) := by
  unfold improve dominates
  cases gate s q <;> simp
  split <;> simp_all <;> omega

theorem brute_max (q : Nat) (l : List Slot) (b : Winner) :
    dominates (brute q l b) b ∧
    (∀ s ∈ l, gate s q = true → dominates (brute q l b) ⟨s.evidence q, s.id⟩) ∧
    (brute q l b = b ∨ ∃ s ∈ l, gate s q = true ∧ brute q l b = ⟨s.evidence q, s.id⟩) := by
  induction l generalizing b with
  | nil => simp [brute, dominates]
  | cons s l ih =>
    change dominates (brute q l (improve q b s)) b ∧ _ ∧ _
    obtain ⟨h, hm, hw⟩ := ih (improve q b s)
    obtain ⟨h₁, h₂⟩ := improve_spec q b s
    refine ⟨?_, ?_, ?_⟩
    · unfold dominates at *; omega
    · intro a ha hg
      rcases List.mem_cons.mp ha with rfl | ha
      · have hd := h₂ hg
        change dominates (brute q l (improve q b a)) _
        unfold dominates at *; omega
      · exact hm a ha hg
    · rcases hw with hw | ⟨a, ha, hg, he⟩
      · have hw' : brute q (s::l) b = improve q b s := hw
        rw [hw']
        unfold improve
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          exact .inr ⟨s, List.mem_cons_self, hc.1, rfl⟩
        · exact .inl rfl
      · exact .inr ⟨a, List.mem_cons_of_mem _ ha, hg, he⟩

theorem brute_perm (q : Nat) (a b : List Slot) (hp : a.Perm b) (start : Winner) :
    brute q a start = brute q b start := by
  have aux : ∀ u v : List Slot, u.Perm v → dominates (brute q u start) (brute q v start) := by
    intro u v huv
    obtain ⟨h, he, _⟩ := brute_max q u start
    rcases (brute_max q v start).2.2 with hw | ⟨s, hs, hg, hw⟩
    · rw [hw]; exact h
    · rw [hw]; exact he s (huv.symm.subset hs) hg
  have h₁ := aux a b hp
  have h₂ := aux b a hp.symm
  unfold dominates at *
  cases ha : brute q a start <;> cases hb : brute q b start <;>
    simp only [ha, hb, Winner.mk.injEq] at * <;> omega

structure Node where
  slots : List Slot
  upper : Int

def sound (q : Nat) (n : Node) : Prop :=
  ∀ s ∈ n.slots, gate s q = true → s.evidence q ≤ n.upper

def bnb (q : Nat) : List Node → Winner → Winner
  | [], b => b
  | n :: ns, b =>
    if n.upper < b.score then bnb q ns b
    else bnb q ns (brute q n.slots b)

private theorem skip (q : Nat) (l : List Slot) (b : Winner)
    (h : ∀ s ∈ l, gate s q = true → s.evidence q < b.score) : brute q l b = b := by
  rcases (brute_max q l b).2.2 with he | ⟨s, hs, hg, he⟩
  · exact he
  · have hd := (brute_max q l b).1
    rw [he] at hd
    have hh := h s hs hg
    simp only [dominates] at hd
    omega

theorem bnb_argmax_eq_bruteforce_argmax (q : Nat) (nodes : List Node)
    (allSlots : List Slot) (start : Winner)
    (cover : (nodes.flatMap Node.slots).Perm allSlots)
    (valid : ∀ n ∈ nodes, sound q n) :
    bnb q nodes start = brute q allSlots start := by
  rw [← brute_perm q _ _ cover start]
  clear cover allSlots
  induction nodes generalizing start with
  | nil => rfl
  | cons n ns ih =>
    have hn := valid n List.mem_cons_self
    have ht := fun m hm => valid m (List.mem_cons_of_mem n hm)
    rw [bnb, List.flatMap_cons]
    have happ : ∀ a b, brute q (a ++ b) start = brute q b (brute q a start) := by
      intros; simp [brute]
    rw [happ]
    split
    · rename_i hlt
      rw [skip q n.slots start (fun s hs hg => Int.lt_of_le_of_lt (hn s hs hg) hlt)]
      exact ih start ht
    · exact ih _ ht

theorem routing_parity (w : Anchor) (d : Nat → Own) (ids del rebuild : List Nat)
    (hp : (ids.filter (keep del)).Perm rebuild) (q : Nat) :
    brute q (hot (cold w d ids) del) base = brute q (cold w d rebuild) base := by
  rw [hot_eq_cold w d ids del rebuild hp]

def demoW : Anchor := ⟨fun _ => 2, [0, 1, 2], 1, [42]⟩
def demoD (i : Nat) : Own :=
  ⟨fun q => if q = i+2 then 10 else 3, fun _ => true, [UInt8.ofNat i]⟩

private theorem sorted_eq (l r : List Nat) (hp : l.Perm r)
    (hs : r.Pairwise (fun a b => leId a b = true)) : canonical l = r := by
  refine List.Perm.eq_of_pairwise ?_ (ordered l) hs ((List.mergeSort_perm l leId).trans hp)
  intro a b _ _; simp [leId]; omega

theorem nonvacuous :
    brute 3 (cold demoW demoD [2,1]) base = ⟨8,1⟩ ∧
    brute 3 (hot (cold demoW demoD [2,1]) [1]) base = base ∧
    brute 4 (hot (cold demoW demoD [2,1]) [1]) base = ⟨8,2⟩ ∧
    bnb 3 [⟨cold demoW demoD [1],8⟩, ⟨cold demoW demoD [2],1⟩] base = ⟨8,1⟩ ∧
    ([4,2,1,0].filter (passes [4,2,1,0] 1)).length = 1 ∧
    ([4,4,1,0].filter (passes [4,4,1,0] 1)).length = 0 := by
  have h₁ := sorted_eq [2,1] [1,2] (.swap _ _ _) (by simp [leId])
  have h₂ := sorted_eq [1] [1] (.refl _) (by simp)
  have h₃ := sorted_eq [2] [2] (.refl _) (by simp)
  simp only [cold, h₁, h₂, h₃]
  decide

/- A finite NP certificate for integer masses and a nonnegative integer price.
   Randomized boundary weights are encoded with a common denominator. -/
def mass (l : List Nat) (p f : Nat → Int) : Int :=
  (l.map fun i => p i * f i).sum

theorem finite_np (l : List Nat) (p p₀ opt alt : Nat → Int) (c : Int) (hc : 0 ≤ c)
    (ranked : ∀ i ∈ l, (0 ≤ p i - c * p₀ i ∧ 0 ≤ opt i - alt i) ∨
      (p i - c * p₀ i ≤ 0 ∧ opt i - alt i ≤ 0))
    (size : mass l p₀ alt ≤ mass l p₀ opt) : mass l p alt ≤ mass l p opt := by
  have gap : 0 ≤ mass l p opt - mass l p alt - c * (mass l p₀ opt - mass l p₀ alt) := by
    clear size
    induction l with
    | nil => simp [mass]
    | cons i l ih =>
      have hi : 0 ≤ (p i - c * p₀ i) * (opt i - alt i) := by
        rcases ranked i List.mem_cons_self with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Int.mul_nonneg ha hb
        · exact Int.mul_nonneg_of_nonpos_of_nonpos ha hb
      have hs := ih (fun j hj => ranked j (List.mem_cons_of_mem _ hj))
      simp only [mass, List.map_cons, List.sum_cons, Int.sub_mul, Int.mul_sub,
        Int.mul_add, Int.mul_assoc] at hi hs ⊢
      omega
  have h := Int.mul_nonneg hc (Int.sub_nonneg.mpr size)
  omega

/-- A single order statistic implements the whole tie-safe rank gate. -/
theorem rank_cut_exact (cal : List Int) (t : Nat) (cut x : Int)
    (lo : (cal.filter (fun y => decide (cut < y))).length < t)
    (hi : t ≤ tailCount cal cut) :
    1 + tailCount cal x ≤ t ↔ cut < x := by
  constructor
  · intro hx
    apply Classical.byContradiction
    intro h
    have hb : tailCount cal cut ≤ tailCount cal x := by
      apply filter_le
      intro y _ hy
      simp at hy ⊢
      omega
    omega
  · intro hx
    have hb : tailCount cal x ≤ (cal.filter (fun y => decide (cut < y))).length := by
      apply filter_le
      intro y _ hy
      simp at hy ⊢
      omega
    omega

theorem prefix_node_sound (q : Nat) (n : Node) (res : Slot → List Int)
    (decomposition : ∀ s ∈ n.slots, s.evidence q = n.upper - residualSq (res s)) :
    sound q n := by
  intro s hs _
  rw [decomposition s hs]
  exact residual_upper _ _

/-- Finite counting version of the variation bound, equal total mass units. -/
theorem variation_floor (l : List Nat) (p₁ p₂ : Nat → Int) (f : Nat → Bool) (a : Int)
    (required : a ≤ ((l.filter f).map p₂).sum) :
    a - (l.map fun i => max (p₂ i - p₁ i) 0).sum ≤ ((l.filter f).map p₁).sum := by
  have h : ((l.filter f).map p₂).sum - ((l.filter f).map p₁).sum ≤
      (l.map fun i => max (p₂ i - p₁ i) 0).sum := by
    clear required
    induction l with
    | nil => simp
    | cons i l ih =>
      have h₁ := Int.le_max_left (p₂ i - p₁ i) 0
      have h₂ := Int.le_max_right (p₂ i - p₁ i) 0
      cases he : f i <;> simp [he] <;> omega
  omega

end OptimalOwnRouteBayes

#print axioms OptimalOwnRouteBayes.test_rank
#print axioms OptimalOwnRouteBayes.rank_count_le
#print axioms OptimalOwnRouteBayes.exchangeable_conformal_bound
#print axioms OptimalOwnRouteBayes.rational_conformal_bound
#print axioms OptimalOwnRouteBayes.gate_rank
#print axioms OptimalOwnRouteBayes.own_route_locality
#print axioms OptimalOwnRouteBayes.hot_eq_cold
#print axioms OptimalOwnRouteBayes.order_invariance
#print axioms OptimalOwnRouteBayes.delSHA_zero
#print axioms OptimalOwnRouteBayes.ood_false_admission
#print axioms OptimalOwnRouteBayes.hot_sequential
#print axioms OptimalOwnRouteBayes.residual_upper
#print axioms OptimalOwnRouteBayes.brute_max
#print axioms OptimalOwnRouteBayes.brute_perm
#print axioms OptimalOwnRouteBayes.bnb_argmax_eq_bruteforce_argmax
#print axioms OptimalOwnRouteBayes.routing_parity
#print axioms OptimalOwnRouteBayes.nonvacuous
#print axioms OptimalOwnRouteBayes.finite_np
#print axioms OptimalOwnRouteBayes.rank_cut_exact
#print axioms OptimalOwnRouteBayes.prefix_node_sound
#print axioms OptimalOwnRouteBayes.variation_floor
