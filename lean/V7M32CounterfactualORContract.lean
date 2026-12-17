import Init

/-!
# W6 • Read-only counterfactual diagnosis

A test retains a half-open interval of ranks. The worker compares two complete
masked traces at one pin and discloses one bit. The policy starts after an
observed positive incident. Bounds charge binary tests, including early stops.
-/

set_option autoImplicit false

namespace Jubilee.V7.M32

abbrev IDs := List Nat
abbrev Mask := Nat → Bool
abbrev Oracle := Nat → Nat → Bool
abbrev Bias := Nat → Int
abbrev Recipe := Nat → List Int → Int

def interval (lo hi : Nat) : Mask := fun i => decide (lo ≤ i ∧ i < hi)

def hit (xs : IDs) : Oracle := fun lo hi => xs.any (interval lo hi)

theorem hit_iff (xs : IDs) (a b : Nat) :
    hit xs a b = true ↔ ∃ i ∈ xs, a ≤ i ∧ i < b := by
  simp [hit, interval]

/- The recipe sees only earlier masked results, newest first. Each excised
   equation writes zero to scratch in BOTH runs. The offsets may have either
   sign, and a downstream equation may erase every visible upstream error. -/
def replay (f : Recipe) (bias : Bias) (keep : Mask) : List Int → IDs → List Int
  | _, [] => []
  | past, i :: rest =>
    let v := if keep i then f i past + bias i else 0
    v :: replay f bias keep (v :: past) rest

theorem replay_eq_iff (f : Recipe) (u v : Bias) (keep : Mask) (past : List Int) (ids : IDs) :
    replay f u keep past ids = replay f v keep past ids ↔
      ∀ i ∈ ids, keep i = true → u i = v i := by
  induction ids generalizing past with
  | nil => simp [replay]
  | cons i ids ih =>
    rw [replay, replay, List.cons.injEq, List.forall_mem_cons]
    cases keep i with
    | false => simp [ih]
    | true =>
      simp only [↓reduceIte, true_implies]
      constructor
      · rintro ⟨head, tail⟩
        have e : u i = v i := Int.add_left_cancel head
        rw [e] at tail
        exact ⟨e, (ih _).mp tail⟩
      · rintro ⟨e, tail⟩
        rw [e]
        exact ⟨rfl, (ih _).mpr tail⟩

structure Serve where
  H : Nat
  rev : Nat
  veto : Bool
  recipe : Recipe
  live : Bias
  ref : Bias

def trace (s : Serve) (keep : Mask) (bias : Bias) : List Int :=
  replay s.recipe bias keep [] (List.range s.H)

def maskedMismatch (s : Serve) (keep : Mask) : Bool :=
  decide (trace s keep s.live ≠ trace s keep s.ref)

theorem masked_mismatch_iff_retained_fault (s : Serve) (keep : Mask) :
    maskedMismatch s keep = true ↔
      ∃ i, i < s.H ∧ keep i = true ∧ s.live i ≠ s.ref i := by
  simp only [maskedMismatch, decide_eq_true_eq, Ne, trace, replay_eq_iff, List.mem_range]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h fun i hi hk => Classical.byContradiction fun he => hn ⟨i, hi, hk, he⟩
  · rintro ⟨i, hi, hk, ne⟩ eq
    exact ne (eq i hi hk)

def Faults (s : Serve) (xs : IDs) : Prop :=
  ∀ i, i ∈ xs ↔ i < s.H ∧ s.live i ≠ s.ref i

def bit (s : Serve) : Oracle := fun a b => maskedMismatch s (interval a b)

theorem bit_eq_hit {s : Serve} {xs : IDs} (h : Faults s xs) : bit s = hit xs := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [bit, masked_mismatch_iff_retained_fault, hit_iff]
  simp only [interval, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hab, he⟩
    exact ⟨i, (h i).mpr ⟨hi, he⟩, hab⟩
  · rintro ⟨i, hm, hab⟩
    obtain ⟨hi, he⟩ := (h i).mp hm
    exact ⟨i, hi, hab, he⟩

/-- One common recipe and reference can realize every in-range support. -/
def planted (H : Nat) (f : Recipe) (xs : IDs) : Serve :=
  ⟨H, 1, false, f, fun i => if i ∈ xs then 1 else 0, fun _ => 0⟩

theorem planted_faults (H : Nat) (f : Recipe) (xs : IDs) (h : ∀ i ∈ xs, i < H) :
    Faults (planted H f xs) xs := by
  intro i
  by_cases hi : i ∈ xs
  · simp [planted, hi, h i hi]
  · simp [planted, hi]

def exceptRanks (xs : IDs) : Mask := fun i => decide (i ∉ xs)

theorem excision_order_invariant (s : Serve) {xs ys : IDs} (p : xs.Perm ys) :
    (∀ bias, trace s (exceptRanks xs) bias = trace s (exceptRanks ys) bias) ∧
    maskedMismatch s (exceptRanks xs) = maskedMismatch s (exceptRanks ys) := by
  have e : exceptRanks xs = exceptRanks ys := by
    funext i
    simp only [exceptRanks, p.mem_iff]
  rw [e]
  exact ⟨fun _ => rfl, rfl⟩

/- The policy is just a finite binary tree. Labels may also stand for
   arbitrary binary questions in the converse, which never uses the OR law. -/
inductive Tree where
  | leaf (answer : IDs)
  | ask (lo hi : Nat) (yes no : Tree)

def eval (q : Oracle) : Tree → IDs
  | .leaf xs => xs
  | .ask a b l r => if q a b then eval q l else eval q r

def calls (q : Oracle) : Tree → Nat
  | .leaf _ => 0
  | .ask a b l r => (if q a b then calls q l else calls q r) + 1

def depth : Tree → Nat
  | .leaf _ => 0
  | .ask _ _ l r => max (depth l) (depth r) + 1

def Legal (H : Nat) : Tree → Prop
  | .leaf _ => True
  | .ask a b l r => a < b ∧ b ≤ H ∧ Legal H l ∧ Legal H r

theorem calls_le_depth (q : Oracle) (t : Tree) : calls q t ≤ depth t := by
  induction t with
  | leaf => exact Nat.le_refl _
  | ask _ _ _ _ il ir =>
    rw [calls, depth]
    split <;> omega

/-- Refusal is distinct from a negative test. No candidate update is available. -/
def virtualExcision (s : Serve) (pin a b : Nat) : Option Bool × Serve :=
  (if s.rev = pin ∧ s.veto = false ∧ a < b ∧ b ≤ s.H then some (bit s a b) else none, s)

theorem probe_readonly (s : Serve) (pin a b : Nat) :
    (virtualExcision s pin a b).2 = s := rfl

theorem probe_refused (s : Serve) (pin a b : Nat)
    (h : s.rev ≠ pin ∨ s.veto = true ∨ b ≤ a ∨ s.H < b) :
    virtualExcision s pin a b = (none, s) := by
  have hn : ¬ (s.rev = pin ∧ s.veto = false ∧ a < b ∧ b ≤ s.H) := by
    rintro ⟨hp, hv, ha, hb⟩
    rcases h with h | h | h | h
    · exact h hp
    · simp [h] at hv
    · exact Nat.not_lt.mpr h ha
    · exact Nat.not_lt.mpr hb h
  simp [virtualExcision, hn]

abbrev Result := (Option IDs × Nat) × Serve

def charged (z : Result) : Result := ((z.1.1, z.1.2 + 1), z.2)

/-- State is explicitly threaded through every branch. Charge completed tests only. -/
def diagnose (pin : Nat) : Tree → Serve → Result
  | .leaf xs, s =>
    if s.rev = pin ∧ s.veto = false then ((some xs, 0), s) else ((none, 0), s)
  | .ask a b l r, s =>
    let z := virtualExcision s pin a b
    match z.1 with
    | none => ((none, 0), z.2)
    | some true => charged (diagnose pin l z.2)
    | some false => charged (diagnose pin r z.2)

theorem virtual_excision_readonly_d_serve (pin : Nat) (t : Tree) (s : Serve) :
    (diagnose pin t s).2 = s := by
  induction t generalizing s with
  | leaf => rw [diagnose]; split <;> rfl
  | ask a b l r il ir =>
    simp only [diagnose, probe_readonly]
    split <;> simp only [charged, il, ir]

theorem diagnosis_refused (pin : Nat) (t : Tree) (s : Serve)
    (h : s.rev ≠ pin ∨ s.veto = true) : diagnose pin t s = ((none, 0), s) := by
  cases t with
  | leaf =>
    rw [diagnose]
    split
    · rename_i ok
      rcases h with he | he
      · exact absurd ok.1 he
      · simp [he] at ok
    · rfl
  | ask a b =>
    rw [diagnose, probe_refused s pin a b (h.imp_right Or.inl)]

theorem diagnosis_exact {s : Serve} {xs : IDs} (h : Faults s xs) (hv : s.veto = false)
    (t : Tree) (ok : Legal s.H t) :
    diagnose s.rev t s = ((some (eval (hit xs) t), calls (hit xs) t), s) := by
  induction t with
  | leaf => simp [diagnose, hv, eval, calls]
  | ask a b l r il ir =>
    obtain ⟨ha, hb, hl, hr⟩ := ok
    simp only [diagnose, virtualExcision, hv, ha, hb, and_self, ↓reduceIte,
      bit_eq_hit h, eval, calls]
    cases hit xs a b <;> simp [charged, il hl, ir hr]

/- Capacity at a prescribed call budget, even if the tree has deeper
   branches that the allowed worlds never visit. -/
def outputs : Nat → Tree → List IDs
  | _, .leaf xs => [xs]
  | 0, .ask .. => []
  | k+1, .ask _ _ l r => outputs k l ++ outputs k r

theorem outputs_capacity (k : Nat) (t : Tree) : (outputs k t).length ≤ 2^k := by
  induction t generalizing k with
  | leaf => simp only [outputs, List.length_singleton]; exact Nat.pow_pos (by decide)
  | ask _ _ l r il ir =>
    cases k with
    | zero => simp [outputs]
    | succ k =>
      rw [outputs, List.length_append, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (il k) (ir k)

theorem output_visible (k : Nat) (t : Tree) (q : Oracle) (hc : calls q t ≤ k) :
    eval q t ∈ outputs k t := by
  induction t generalizing k with
  | leaf => simp [eval, outputs]
  | ask a b l r il ir =>
    cases k with
    | zero => simp [calls] at hc
    | succ k =>
      rw [calls, Nat.succ_le_succ_iff] at hc
      rw [eval, outputs, List.mem_append]
      split at hc <;> rename_i he
      · rw [ite_eq_left he]
        exact .inl (il k hc)
      · rw [ite_eq_right he]
        exact .inr (ir k hc)

def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n-1).log2 + 1

theorem clog2_le_iff (n k : Nat) : clog2 n ≤ k ↔ n ≤ 2^k := by
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  unfold clog2
  split
  · omega
  · have := Nat.log2_lt (n := n-1) (k := k) (by omega)
    omega

def Solves (o : IDs → Oracle) (t : Tree) (k : Nat) (xs : IDs) : Prop :=
  eval (o xs) t = xs ∧ calls (o xs) t ≤ k

theorem binary_lower (o : IDs → Oracle) (t : Tree) (k : Nat) (ws : List IDs)
    (nd : ws.Nodup) (ok : ∀ xs ∈ ws, Solves o t k xs) : clog2 ws.length ≤ k := by
  apply (clog2_le_iff ..).mpr
  apply Nat.le_trans _ (outputs_capacity k t)
  apply nd.length_le_of_subset
  intro xs hx
  obtain ⟨e, c⟩ := ok xs hx
  exact e ▸ output_visible k t (o xs) c

def singles (n : Nat) : List IDs := (List.range n).map fun i => [i]

theorem single_lower (n : Nat) (o : IDs → Oracle) (t : Tree) (k : Nat)
    (ok : ∀ i, i < n → Solves o t k [i]) : clog2 n ≤ k := by
  have nd : (singles n).Nodup := by
    simpa [singles, List.Nodup, List.pairwise_map] using
      (List.nodup_range (n := n))
  have h := binary_lower o t k (singles n) nd (by
    intro xs hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ok i (List.mem_range.mp hi))
  simpa [singles] using h

/-- Append one column of the strict triangle, grouped by the larger rank. -/
def pairs : Nat → List IDs
  | 0 => []
  | n+1 => pairs n ++ (List.range n).map fun i => [i,n]

theorem pairs_spec (n : Nat) :
    (pairs n).Nodup ∧
    (∀ xs, xs ∈ pairs n ↔ ∃ i j, i < j ∧ j < n ∧ xs = [i,j]) ∧
    2 * (pairs n).length + n = n*n := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    obtain ⟨nd, mem, len⟩ := ih
    rw [pairs]
    refine ⟨List.nodup_append.mpr ⟨nd, ?_, ?_⟩, ?_, ?_⟩
    · simpa [List.Nodup, List.pairwise_map] using (List.nodup_range (n := n))
    · intro x hx y hy eq
      obtain ⟨i,j,_,hj,rfl⟩ := (mem x).mp hx
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
      simp only [List.cons.injEq] at eq
      omega
    · intro xs
      rw [List.mem_append, mem, List.mem_map]
      constructor
      · rintro (⟨i,j,hi,hj,rfl⟩ | ⟨i,hi,rfl⟩)
        · exact ⟨i,j,hi,by omega,rfl⟩
        · exact ⟨i,n,List.mem_range.mp hi,by omega,rfl⟩
      · rintro ⟨i,j,hi,hj,rfl⟩
        by_cases hjn : j = n
        · subst j
          exact .inr ⟨i,List.mem_range.mpr hi,rfl⟩
        · exact .inl ⟨i,j,hi,by omega,rfl⟩
    · rw [List.length_append, List.length_map, List.length_range,
        Nat.mul_succ n.succ n, Nat.succ_mul n n]
      omega

theorem pair_lower_200 (o : IDs → Oracle) (t : Tree) (k : Nat)
    (ok : ∀ i j, i < j → j < 200 → Solves o t k [i,j]) : 15 ≤ k := by
  obtain ⟨nd, mem, len⟩ := pairs_spec 200
  have h := binary_lower o t k (pairs 200) nd (by
    intro xs hx
    obtain ⟨i,j,hi,hj,rfl⟩ := (mem xs).mp hx
    exact ok i j hi hj)
  rw [show (pairs 200).length = 19900 by omega] at h
  exact Nat.le_trans (show 15 ≤ clog2 19900 by decide) h

/- Ordered splitting with a continuation. The probe always starts at 'base',
   even when a negative reply has already raised the search lower endpoint.
   Impossible cuts above 'stop' are folded away at compile time. -/
def seek (stop base : Nat) (next : Nat → Tree) : Nat → Nat → Tree
  | 0, lo => next lo
  | k+1, lo =>
    let mid := lo + 2^k
    if stop < mid then seek stop base next k lo
    else .ask base mid (seek stop base next k lo) (seek stop base next k mid)

theorem seek_legal (H stop base : Nat) (next : Nat → Tree) (k lo : Nat)
    (hs : stop ≤ H) (hb : base ≤ lo) (hn : ∀ x, Legal H (next x)) :
    Legal H (seek stop base next k lo) := by
  induction k generalizing lo with
  | zero => exact hn lo
  | succ k ih =>
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    rw [seek]
    split
    · exact ih lo hb
    · exact ⟨by omega, by omega, ih lo hb, ih _ (by omega)⟩

theorem seek_depth (stop base : Nat) (next : Nat → Tree) (k lo c : Nat)
    (hn : ∀ x, depth (next x) ≤ c) : depth (seek stop base next k lo) ≤ c+k := by
  induction k generalizing lo with
  | zero => exact hn lo
  | succ k ih =>
    rw [seek]
    split
    · exact Nat.le_succ_of_le (ih lo)
    · rw [depth]
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih _, ih _⟩)

theorem seek_exact (stop base : Nat) (next : Nat → Tree) (k lo x : Nat) (q : Oracle)
    (hs : x ≤ stop) (hr : lo ≤ x ∧ x < lo + 2^k)
    (law : ∀ b, b ≤ stop → (q base b = true ↔ x < b)) :
    eval q (seek stop base next k lo) = eval q (next x) := by
  induction k generalizing lo with
  | zero =>
    rw [Nat.pow_zero] at hr
    rw [seek, show lo = x by omega]
  | succ k ih =>
    rw [Nat.pow_succ] at hr
    rw [seek]
    split
    · exact ih _ (by omega)
    next hm =>
      simp only [eval, law _ (Nat.le_of_not_gt hm)]
      split <;> exact ih _ (by omega)

def single (H : Nat) : Tree := seek (H-1) 0 (fun x => .leaf [x]) (clog2 H) 0

theorem single_correct (H x : Nat) (hx : x < H) :
    eval (hit [x]) (single H) = [x] := by
  have h := (clog2_le_iff H (clog2 H)).mp (Nat.le_refl _)
  unfold single
  rw [seek_exact _ _ _ _ _ x _ (by omega) (by omega) (fun b _ => by simp [hit_iff])]
  rfl

theorem single_fault_clog2_exact (H : Nat) :
    Legal H (single H) ∧ depth (single H) = clog2 H ∧
    (∀ i, i < H → Solves hit (single H) (clog2 H) [i]) ∧
    ∀ o t k, (∀ i, i < H → Solves o t k [i]) → clog2 H ≤ k := by
  have up : depth (single H) ≤ clog2 H := by
    simpa [single] using seek_depth (H-1) 0 (fun x => .leaf [x]) (clog2 H) 0 0
      (fun _ => Nat.le_refl 0)
  have ok : ∀ i, i < H → Solves hit (single H) (depth (single H)) [i] :=
    fun i hi => ⟨single_correct H i hi, calls_le_depth ..⟩
  have eq := Nat.le_antisymm up (single_lower H hit (single H) _ ok)
  refine ⟨seek_legal _ _ _ _ _ _ (by omega) (Nat.le_refl _) (fun _ => trivial),
    eq, ?_, single_lower H⟩
  rw [← eq]
  exact ok

theorem single_budget_iff (H k : Nat) :
    (∃ t, Legal H t ∧ ∀ i, i < H → Solves hit t k [i]) ↔ H ≤ 2^k := by
  rw [← clog2_le_iff]
  constructor
  · rintro ⟨t, _, ok⟩
    exact single_lower H hit t k ok
  · intro hk
    obtain ⟨hl, _, hc, _⟩ := single_fault_clog2_exact H
    exact ⟨single H, hl, fun i hi => ⟨(hc i hi).1, Nat.le_trans (hc i hi).2 hk⟩⟩

/- For x < y ≤ H, y = H denotes the absence of a second fault. -/
def label (H x y : Nat) : IDs := if y < H then [x,y] else [x]

def Incident (H : Nat) (xs : IDs) : Prop :=
  (∃ x, x < H ∧ xs = [x]) ∨ ∃ x y, x < y ∧ y < H ∧ xs = [x,y]

theorem incident_iff (H : Nat) (xs : IDs) :
    Incident H xs ↔ ∃ x y, x < y ∧ y ≤ H ∧ xs = label H x y := by
  constructor
  · rintro (⟨x,hx,rfl⟩ | ⟨x,y,hx,hy,rfl⟩)
    · exact ⟨x,H,hx,Nat.le_refl _,by simp [label]⟩
    · exact ⟨x,y,hx,Nat.le_of_lt hy,by simp [label,hy]⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    unfold label
    split
    next h => exact .inr ⟨x,y,hx,h,rfl⟩
    next => exact .inl ⟨x, by omega,rfl⟩

theorem first_cut {H x y : Nat} (hx : x < y) (b : Nat) :
    hit (label H x y) 0 b = true ↔ x < b := by
  unfold label
  split <;> simp [hit, interval] <;> omega

theorem suffix_cut {H x y : Nat} (hx : x < y) (hy : y ≤ H) (b : Nat) (hb : b ≤ H) :
    hit (label H x y) (x+1) b = true ↔ y < b := by
  unfold label
  split <;> simp [hit, interval] <;> omega

def suffixTree (H j x : Nat) : Tree :=
  seek H (x+1) (fun y => .leaf (label H x y)) j (x+1)

def block (H a i j : Nat) : Tree := seek (H-1) 0 (suffixTree H j) i a

structure Covers (H a b k : Nat) (t : Tree) : Prop where
  legal : Legal H t
  bound : depth t ≤ k
  correct : ∀ x y, x < y → y ≤ H → a ≤ x → x < b →
    eval (hit (label H x y)) t = label H x y

theorem block_covers (H a b i j k : Nat)
    (fit : b ≤ a + 2^i) (room : H ≤ a + 2^j) (budget : j+i ≤ k) :
    Covers H a b k (block H a i j) := by
  constructor
  · unfold block
    apply seek_legal _ _ _ _ _ _ (by omega) (Nat.zero_le _)
    intro x
    unfold suffixTree
    exact seek_legal _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (fun _ => trivial)
  · unfold block
    apply Nat.le_trans (seek_depth _ _ _ _ _ j ?_) budget
    intro x
    simpa [suffixTree] using
      seek_depth H (x+1) (fun y => .leaf (label H x y)) j (x+1) 0 (fun _ => Nat.le_refl 0)
  · intro x y hx hy ha hb
    unfold block
    rw [seek_exact _ _ _ _ _ x _ (by omega) (by omega) (fun b _ => first_cut hx b)]
    unfold suffixTree
    rw [seek_exact _ _ _ _ _ y _ hy (by omega) (suffix_cut hx hy)]
    rfl

theorem join_covers {H a b c k : Nat} {l r : Tree} (hb : 0 < b) (hh : b ≤ H)
    (hl : Covers H a b k l) (hr : Covers H b c k r) :
    Covers H a c (k+1) (.ask 0 b l r) := by
  refine ⟨⟨hb,hh,hl.legal,hr.legal⟩, ?_, ?_⟩
  · rw [depth]
    exact Nat.succ_le_succ (Nat.max_le.mpr ⟨hl.bound,hr.bound⟩)
  · intro x y hx hy ha hc
    simp only [eval, first_cut hx]
    split
    · exact hl.correct x y hx hy ha (by omega)
    · exact hr.correct x y hx hy (by omega) hc

/-- Fixed schedule, independent of the worker and of the incident. -/
def compiledStage8 : Tree :=
  .ask 0 64 (block 200 0 6 8)
    (.ask 0 120
      (.ask 0 88
        (.ask 0 72 (block 200 64 3 8) (block 200 72 4 7))
        (block 200 88 5 7))
      (.ask 0 136 (block 200 120 4 7) (block 200 136 6 6)))

theorem stage8_cover : Covers 200 0 200 15 compiledStage8 := by
  unfold compiledStage8
  refine join_covers (by decide) (by decide) ?_ ?_
  · exact block_covers _ _ _ _ _ _ (by decide) (by decide) (by decide)
  refine join_covers (by decide) (by decide) ?_ ?_
  · refine join_covers (by decide) (by decide) ?_ ?_
    · refine join_covers (by decide) (by decide) ?_ ?_
      · exact block_covers _ _ _ _ _ _ (by decide) (by decide) (by decide)
      · exact block_covers _ _ _ _ _ _ (by decide) (by decide) (by decide)
    · exact block_covers _ _ _ _ _ _ (by decide) (by decide) (by decide)
  · refine join_covers (by decide) (by decide) ?_ ?_
    · exact block_covers _ _ _ _ _ _ (by decide) (by decide) (by decide)
    · exact block_covers _ _ _ _ _ _ (by decide) (by decide) (by decide)

theorem stage8_correct (xs : IDs) (h : Incident 200 xs) :
    Solves hit compiledStage8 15 xs := by
  obtain ⟨x,y,hx,hy,rfl⟩ := (incident_iff ..).mp h
  exact ⟨stage8_cover.correct x y hx hy (Nat.zero_le _) (by omega),
    Nat.le_trans (calls_le_depth ..) stage8_cover.bound⟩

theorem pair_witness :
    eval (hit [17,143]) compiledStage8 = [17,143] ∧
    calls (hit [17,143]) compiledStage8 = 15 := by decide

theorem sentinel_witness :
    eval (hit [199]) compiledStage8 = [199] ∧ calls (hit [199]) compiledStage8 = 9 ∧
    eval (hit [72,199]) compiledStage8 = [72,199] := by decide

/-- Exact structural depth, actual attained cost, and a converse even for
    competitors which are told in advance that there are exactly two faults. -/
theorem compiled_stage8_200_depth_15_exact :
    Legal 200 compiledStage8 ∧ depth compiledStage8 = 15 ∧
    (∀ xs, Incident 200 xs → Solves hit compiledStage8 15 xs) ∧
    calls (hit [17,143]) compiledStage8 = 15 ∧
    ∀ o t k, (∀ i j, i < j → j < 200 → Solves o t k [i,j]) → 15 ≤ k := by
  have lo := calls_le_depth (hit [17,143]) compiledStage8
  rw [pair_witness.2] at lo
  exact ⟨stage8_cover.legal, Nat.le_antisymm stage8_cover.bound lo,
    stage8_correct, pair_witness.2, pair_lower_200⟩

theorem stage8_on_snapshot {s : Serve} {xs : IDs} (size : s.H = 200)
    (h : Faults s xs) (hv : s.veto = false) (inc : Incident 200 xs) :
    ∃ k, k ≤ 15 ∧ diagnose s.rev compiledStage8 s = ((some xs, k), s) := by
  obtain ⟨answer, budget⟩ := stage8_correct xs inc
  refine ⟨_, budget, ?_⟩
  rw [diagnosis_exact h hv _ (size.symm ▸ stage8_cover.legal), answer]

theorem single_on_snapshot {s : Serve} {x : Nat}
    (h : Faults s [x]) (hv : s.veto = false) :
    ∃ k, k ≤ clog2 s.H ∧ diagnose s.rev (single s.H) s = ((some [x], k), s) := by
  obtain ⟨legal, _, ok, _⟩ := single_fault_clog2_exact s.H
  obtain ⟨answer, budget⟩ := ok x (((h x).mp (by simp)).1)
  refine ⟨_, budget, ?_⟩
  rw [diagnosis_exact h hv _ legal, answer]

/- A genuine trace with propagation and cancellation. -/
def chain : Recipe := fun i past => past.headD 0 + Int.ofNat (i+1)

/-- Unmasked archive at boundary i, before processing rank i. -/
def archive (u : Bias) : Nat → Int
  | 0 => 0
  | i+1 => archive u i + Int.ofNat (i+1) + u i

def carry (u : Bias) (a b i : Nat) : Int :=
  if a < i ∧ i ≤ b then archive u i - archive u a else 0

theorem carry_step (u : Bias) (a b i : Nat) :
    carry u a b (i+1) =
      if interval a b i then carry u a b i + Int.ofNat (i+1) + u i else 0 := by
  simp only [carry, interval, decide_eq_true_eq, archive]
  split <;> split <;> try omega
  split
  · omega
  · have e : i = a := by omega
    subst i
    omega

theorem replay_chain_from (u : Bias) (a b n lo : Nat) (past : List Int)
    (h : past.headD 0 = carry u a b lo) :
    replay chain u (interval a b) past (List.range' lo n) =
      (List.range' lo n).map (fun i => carry u a b (i+1)) := by
  induction n generalizing lo past with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, replay]
    simp only [chain, h, ← carry_step]
    exact congrArg (List.cons _) (ih (lo+1) _ rfl)

def hot (H : Nat) (u : Bias) (a b : Nat) : List Int :=
  (List.range H).map (fun i => carry u a b (i+1))

theorem hot_eq_cold (H : Nat) (u : Bias) (a b : Nat) :
    hot H u a b = replay chain u (interval a b) [] (List.range H) := by
  rw [hot, List.range_eq_range']
  exact (replay_chain_from u a b H 0 [] (by simp [carry])).symm

def cancelled : Serve :=
  ⟨4, 9, false, chain, fun i => if i = 1 then 7 else if i = 3 then -7 else 0, fun _ => 0⟩

theorem cancellation_obstruction :
    trace cancelled (interval 0 4) cancelled.live = [1,10,13,10] ∧
    trace cancelled (interval 0 4) cancelled.ref = [1,3,6,10] ∧
    (trace cancelled (interval 0 4) cancelled.live).getLast? =
      (trace cancelled (interval 0 4) cancelled.ref).getLast? ∧
    bit cancelled 0 4 = true ∧ bit cancelled 2 3 = false ∧ bit cancelled 3 4 = true := by
  decide

/-- This law is monotone, but both ranks have to survive together. -/
def joint : Oracle := fun a b => interval a b 17 && interval a b 143

theorem monotone_joint_obstruction :
    (∀ a b c d, c ≤ a → b ≤ d → joint a b = true → joint c d = true) ∧
    joint 0 200 = true ∧ joint 0 64 = false ∧ hit [17,143] 0 64 = true ∧
    eval joint compiledStage8 = [143] ∧ eval joint compiledStage8 ≠ [17,143] := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  simp only [joint, interval, Bool.and_eq_true, decide_eq_true_eq]
  intros
  omega

theorem positive_incident_needed (o : IDs → Oracle) (t : Tree) (k : Nat)
    (ok : ∀ xs ∈ [[],[0],[1],[2],[3]], Solves o t k xs) :
    clog2 4 = 2 ∧ 3 ≤ k := by
  exact ⟨by decide, Nat.le_trans (show 3 ≤ clog2 5 by decide)
    (binary_lower o t k [[],[0],[1],[2],[3]] (by decide) ok)⟩

end Jubilee.V7.M32

#print axioms Jubilee.V7.M32.hit_iff
#print axioms Jubilee.V7.M32.replay_eq_iff
#print axioms Jubilee.V7.M32.masked_mismatch_iff_retained_fault
#print axioms Jubilee.V7.M32.bit_eq_hit
#print axioms Jubilee.V7.M32.planted_faults
#print axioms Jubilee.V7.M32.excision_order_invariant
#print axioms Jubilee.V7.M32.calls_le_depth
#print axioms Jubilee.V7.M32.probe_readonly
#print axioms Jubilee.V7.M32.probe_refused
#print axioms Jubilee.V7.M32.virtual_excision_readonly_d_serve
#print axioms Jubilee.V7.M32.diagnosis_refused
#print axioms Jubilee.V7.M32.diagnosis_exact
#print axioms Jubilee.V7.M32.outputs_capacity
#print axioms Jubilee.V7.M32.output_visible
#print axioms Jubilee.V7.M32.clog2_le_iff
#print axioms Jubilee.V7.M32.binary_lower
#print axioms Jubilee.V7.M32.single_lower
#print axioms Jubilee.V7.M32.pairs_spec
#print axioms Jubilee.V7.M32.pair_lower_200
#print axioms Jubilee.V7.M32.seek_legal
#print axioms Jubilee.V7.M32.seek_depth
#print axioms Jubilee.V7.M32.seek_exact
#print axioms Jubilee.V7.M32.single_correct
#print axioms Jubilee.V7.M32.single_fault_clog2_exact
#print axioms Jubilee.V7.M32.single_budget_iff
#print axioms Jubilee.V7.M32.incident_iff
#print axioms Jubilee.V7.M32.first_cut
#print axioms Jubilee.V7.M32.suffix_cut
#print axioms Jubilee.V7.M32.block_covers
#print axioms Jubilee.V7.M32.join_covers
#print axioms Jubilee.V7.M32.stage8_cover
#print axioms Jubilee.V7.M32.stage8_correct
#print axioms Jubilee.V7.M32.pair_witness
#print axioms Jubilee.V7.M32.sentinel_witness
#print axioms Jubilee.V7.M32.compiled_stage8_200_depth_15_exact
#print axioms Jubilee.V7.M32.stage8_on_snapshot
#print axioms Jubilee.V7.M32.single_on_snapshot
#print axioms Jubilee.V7.M32.carry_step
#print axioms Jubilee.V7.M32.replay_chain_from
#print axioms Jubilee.V7.M32.hot_eq_cold
#print axioms Jubilee.V7.M32.cancellation_obstruction
#print axioms Jubilee.V7.M32.monotone_joint_obstruction
#print axioms Jubilee.V7.M32.positive_incident_needed
