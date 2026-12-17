import Init

/-!
# W6 · Finite OR experiments, suppressed interactions and noisy peeling

A world is a canonical list of faulty version IDs. Experiments retain a pool
and release one bit. Tree depth counts logical questions. Raw repeated calls
are accounted for separately. No observations besides the bit enter a branch.
-/

set_option autoImplicit false
namespace Jubilee.V7.M34

abbrev IDs := List Nat
abbrev Family := List IDs
abbrev Oracle := IDs → Bool

inductive Tree where
  | leaf (answer : IDs)
  | ask (pool : IDs) (yes no : Tree)

def run (o : Oracle) : Tree → IDs
  | .leaf x => x
  | .ask q l r => if o q then run o l else run o r

def depth : Tree → Nat
  | .leaf _ => 0
  | .ask _ l r => max (depth l) (depth r) + 1

def legal (menu : Family) : Tree → Prop
  | .leaf _ => True
  | .ask q l r => q ∈ menu ∧ legal menu l ∧ legal menu r

def hit (w : IDs) : Oracle := fun q => w.any (fun x => decide (x ∈ q))

theorem hit_iff (w q : IDs) : hit w q = true ↔ ∃ x ∈ w, x ∈ q := by
  simp [hit]

def solves (B : Family) (t : Tree) := ∀ w ∈ B, run (hit w) t = w

def cell (B : Family) (q : IDs) (b : Bool) :=
  B.filter fun w => hit w q == b

theorem cell_spec (B : Family) (q w : IDs) (b : Bool) :
    w ∈ cell B q b ↔ w ∈ B ∧ hit w q = b := by
  simp [cell]

theorem split_spec (B : Family) (q : IDs) (l r : Tree) :
    solves B (.ask q l r) ↔ solves (cell B q true) l ∧ solves (cell B q false) r := by
  constructor
  · intro h
    constructor <;> intro w hw <;> obtain ⟨hm,e⟩ := (cell_spec ..).mp hw <;>
      simpa only [run, e, Bool.false_eq_true, ↓reduceIte] using h w hm
  · rintro ⟨hl,hr⟩ w hw
    cases e : hit w q
    · exact (show run (hit w) (.ask q l r) = run (hit w) r by simp [run,e]).trans
        (hr w ((cell_spec ..).mpr ⟨hw,e⟩))
    · exact (show run (hit w) (.ask q l r) = run (hit w) l by simp [run,e]).trans
        (hl w ((cell_spec ..).mpr ⟨hw,e⟩))

/-- Empty and constant families require no experiment. Repeated rows are harmless. -/
def settled (B : Family) : Bool := B.all (fun w => w == B.headD [])

theorem settled_spec (B : Family) : settled B = true ↔ ∃ x, solves B (.leaf x) := by
  simp only [settled, List.all_eq_true, beq_iff_eq, solves, run]
  constructor
  · exact fun h => ⟨B.headD [],fun w hw => (h w hw).symm⟩
  · rintro ⟨x,h⟩ w hw
    cases B with
    | nil => contradiction
    | cons a as => exact (h w hw).symm.trans (h a List.mem_cons_self)

/-- Threshold form of min over questions, max over answers. Fuel decreases
even at a constant split, which cannot improve the first successful budget. -/
def bellman (menu : Family) : Nat → Family → Bool
  | 0, B => settled B
  | k+1, B => settled B || menu.any (fun q =>
      bellman menu k (cell B q true) && bellman menu k (cell B q false))

theorem or_bellman_iff_tree_exists (menu B : Family) (k : Nat) :
    bellman menu k B = true ↔ ∃ t, legal menu t ∧ depth t ≤ k ∧ solves B t := by
  induction k generalizing B with
  | zero =>
    rw [bellman,settled_spec]
    constructor
    · rintro ⟨x,h⟩
      exact ⟨.leaf x,trivial,Nat.le_refl _,h⟩
    · rintro ⟨t,_,hd,hs⟩
      cases t with
      | leaf x => exact ⟨x,hs⟩
      | ask => simp [depth] at hd
  | succ k ih =>
    simp only [bellman, Bool.or_eq_true, settled_spec, List.any_eq_true,
      Bool.and_eq_true, ih]
    constructor
    · rintro (⟨x,h⟩ | ⟨q,hq,⟨l,ll,dl,sl⟩,r,lr,dr,sr⟩)
      · exact ⟨.leaf x,trivial,Nat.zero_le _,h⟩
      · exact ⟨.ask q l r,⟨hq,ll,lr⟩,Nat.succ_le_succ (Nat.max_le.mpr ⟨dl,dr⟩),
          (split_spec ..).mpr ⟨sl,sr⟩⟩
    · rintro ⟨t,ht,hd,hs⟩
      cases t with
      | leaf x => exact .inl ⟨x,hs⟩
      | ask q l r =>
        obtain ⟨hq,ll,lr⟩ := ht
        obtain ⟨dl,dr⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ hd)
        obtain ⟨sl,sr⟩ := (split_spec ..).mp hs
        exact .inr ⟨q,hq,⟨l,ll,dl,sl⟩,r,lr,dr,sr⟩

theorem bellman_mono {menu B : Family} {k d : Nat} (le : k ≤ d)
    (ok : bellman menu k B = true) : bellman menu d B = true := by
  obtain ⟨t,l,h,s⟩ := (or_bellman_iff_tree_exists ..).mp ok
  exact (or_bellman_iff_tree_exists ..).mpr ⟨t,l,Nat.le_trans h le,s⟩

def optimum (menu B : Family) (k : Nat) : Prop :=
  (∃ t, legal menu t ∧ solves B t ∧ depth t = k) ∧
  ∀ t, legal menu t → solves B t → k ≤ depth t

/-- Adjacent decisions certify both attainment and the converse, including zero. -/
theorem exact_minimax (menu B : Family) (k : Nat) :
    optimum menu B k ↔ bellman menu k B = true ∧
      (k = 0 ∨ bellman menu (k-1) B = false) := by
  constructor
  · rintro ⟨⟨t,l,s,h⟩,low⟩
    refine ⟨(or_bellman_iff_tree_exists ..).mpr ⟨t,l,Nat.le_of_eq h,s⟩,?_⟩
    by_cases z : k = 0
    · exact .inl z
    right
    cases e : bellman menu (k-1) B with
    | false => rfl
    | true =>
      obtain ⟨u,lu,hu,su⟩ := (or_bellman_iff_tree_exists ..).mp e
      have := low u lu su
      omega
  · rintro ⟨yes,no⟩
    have low : ∀ t, legal menu t → solves B t → k ≤ depth t := by
      intro t l s
      by_cases small : depth t < k
      · have ok := (or_bellman_iff_tree_exists menu B (k-1)).mpr ⟨t,l,by omega,s⟩
        rcases no with z | bad
        · omega
        · rw [bad] at ok
          contradiction
      · omega
    obtain ⟨t,l,h,s⟩ := (or_bellman_iff_tree_exists ..).mp yes
    exact ⟨⟨t,l,s,Nat.le_antisymm h (low t l s)⟩,low⟩

theorem bellman_perm {menu menu' B B' : Family} (hm : menu.Perm menu')
    (hb : B.Perm B') (k : Nat) : bellman menu k B = bellman menu' k B' := by
  have eq : ∀ t, legal menu t ↔ legal menu' t := by
    intro t
    induction t with
    | leaf => exact Iff.rfl
    | ask q l r il ir => simp only [legal,hm.mem_iff,il,ir]
  apply Bool.eq_iff_iff.mpr
  simp only [or_bellman_iff_tree_exists,eq,solves,hb.mem_iff]

theorem four_singles_exact :
    optimum [[0,1],[0,2]] [[0],[1],[2],[3]] 2 := by
  rw [exact_minimax]
  decide

theorem four_pairs_exact :
    optimum [[0],[1],[2]] [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]] 3 := by
  rw [exact_minimax]
  decide

theorem blind_menu_obstruction (k : Nat) :
    bellman [[0,1]] k [[0],[1]] = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (false || ((bellman [[0,1]] k [[0],[1]] && bellman [[0,1]] k []) || false)) = false
    simp [ih]

/-! ## The lower game. A monotone AND admits a dual search. -/

def plainAnd (p : IDs) : Oracle := fun q => p.all (fun i => decide (i ∈ q))

def complement (H : Nat) (q : IDs) := (List.range H).filter fun i => decide (i ∉ q)

theorem complement_duality (H : Nat) (p q : IDs) (dom : p ⊆ List.range H) :
    plainAnd p (complement H q) = !hit p q := by
  apply Bool.eq_iff_iff.mpr
  simp [plainAnd,complement,hit]
  exact ⟨fun h i hi => (h i hi).2,fun h i hi => ⟨List.mem_range.mp (dom hi),h i hi⟩⟩

def dual (H : Nat) : Tree → Tree
  | .leaf x => .leaf x
  | .ask q l r => .ask (complement H q) (dual H r) (dual H l)

theorem plain_and_transfer (H : Nat) (p : IDs) (dom : p ⊆ List.range H) (t : Tree) :
    depth (dual H t) = depth t ∧ run (plainAnd p) (dual H t) = run (hit p) t := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | ask q l r il ir =>
    simp only [dual,depth,il.1,ir.1,Nat.max_comm (depth r) (depth l),run,il.2,ir.2,
      complement_duality H p q dom]
    cases hit p q <;> simp

/-- Generate each two-element world once, in increasing order within a row. -/
def pairs : Nat → Family
  | 0 => []
  | H+1 => pairs H ++ (List.range H).map (fun i => [i,H])

theorem pairs_spec (H : Nat) (p : IDs) :
    p ∈ pairs H ↔ ∃ i j, i < j ∧ j < H ∧ p = [i,j] := by
  induction H with
  | zero => simp [pairs]
  | succ H ih =>
    rw [pairs,List.mem_append,ih,List.mem_map]
    constructor
    · rintro (⟨i,j,h,e,rfl⟩|⟨i,h,rfl⟩)
      · exact ⟨i,j,h,by omega,rfl⟩
      · exact ⟨i,H,List.mem_range.mp h,Nat.lt_succ_self _,rfl⟩
    · rintro ⟨i,j,h,e,rfl⟩
      by_cases last : j = H
      · subst j
        exact .inr ⟨i,List.mem_range.mpr h,rfl⟩
      · exact .inl ⟨i,j,h,by omega,rfl⟩

theorem pairs_nodup (H : Nat) : (pairs H).Nodup := by
  induction H with
  | zero => exact .nil
  | succ H ih =>
    rw [pairs,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · simpa [List.Nodup,List.pairwise_map] using (List.nodup_range (n := H))
    · intro p hp q hq he
      obtain ⟨i,j,_,hj,rfl⟩ := (pairs_spec ..).mp hp
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
      simp only [List.cons.injEq] at he
      omega

theorem pairs_count (H : Nat) : 2 * (pairs H).length + H = H*H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    rw [pairs,List.length_append,List.length_map,List.length_range,
        Nat.mul_succ H.succ H,Nat.succ_mul H H]
    omega

def canon (H : Nat) (q : IDs) := (List.range H).filter (fun i => decide (i ∈ q))

theorem canon_pair {H : Nat} {p : IDs} (hp : p ∈ pairs H) : canon H p = p := by
  obtain ⟨i,j,hij,hj,rfl⟩ := (pairs_spec ..).mp hp
  have hne : i ≠ j := Nat.ne_of_lt hij
  have s : (canon H [i,j]).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine List.Perm.eq_of_pairwise (fun a b _ _ h k => by omega) s
    (by simp [hij]) ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
      (by simp [hne])).mpr ?_)
  intro a
  simp
  omega

/-- Failure at the isolated AND pair and at the full incident. Other
proper supersets suppress the interaction. Canonicalization removes aliases. -/
def interaction (H : Nat) (p : IDs) : Oracle := fun q =>
  plainAnd (List.range H) q || canon H q == p

theorem interaction_minimal {H : Nat} {p : IDs} (hp : p ∈ pairs H) :
    interaction H p (List.range H) = true ∧ interaction H p p = true ∧
      ∀ q, interaction H p q = true → p ⊆ q := by
  refine ⟨by simp [interaction,plainAnd],by simp [interaction,canon_pair hp],?_⟩
  intro q hitQ i hi
  have mem : i ∈ canon H p := (canon_pair hp).symm ▸ hi
  simp only [interaction,Bool.or_eq_true,beq_iff_eq] at hitQ
  rcases hitQ with full | e
  · exact of_decide_eq_true (List.all_eq_true.mp full i (List.mem_filter.mp mem).1)
  · have : i ∈ canon H q := by rw [e]; exact hi
    exact of_decide_eq_true (List.mem_filter.mp this).2

theorem interaction_nonmonotone {H : Nat} (large : 4 ≤ H) {p : IDs} (hp : p ∈ pairs H) :
    ∃ q, p ⊆ q ∧ q ⊆ List.range H ∧
      interaction H p p = true ∧ interaction H p q = false := by
  have len : p.length = 2 := by
    obtain ⟨_,_,_,_,rfl⟩ := (pairs_spec ..).mp hp
    rfl
  have fresh : ∃ z ∈ List.range H, z ∉ p := by
    apply Classical.byContradiction
    intro h
    have sub : List.range H ⊆ p := fun {z} hz => Classical.byContradiction
      (fun ne => h ⟨z,hz,ne⟩)
    have := List.nodup_range.length_le_of_subset sub
    rw [List.length_range] at this
    omega
  obtain ⟨z,hz,ne⟩ := fresh
  have sub : p ⊆ List.range H := by
    intro i hi
    rw [← canon_pair hp] at hi
    exact (List.mem_filter.mp hi).1
  refine ⟨z::p,fun {_} h => List.mem_cons_of_mem _ h,?_,(interaction_minimal hp).2.1,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · exact hz
    · exact sub h
  have small : plainAnd (List.range H) (z::p) ≠ true := by
    intro h
    have inc : List.range H ⊆ z::p :=
      fun {i} hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
    have := List.nodup_range.length_le_of_subset inc
    rw [List.length_range,List.length_cons] at this
    omega
  have diff : canon H (z::p) ≠ p := by
    intro e
    apply ne
    rw [← e]
    exact List.mem_filter.mpr ⟨hz,by simp⟩
  simp [interaction,small,diff]

/-- Follow the common answers. Each divergence can save just one world. -/
def spine (H : Nat) : Tree → Family
  | .leaf x => [x]
  | .ask q l r =>
    if plainAnd (List.range H) q then spine H l else canon H q :: spine H r

theorem spine_bound (H : Nat) (t : Tree) :
    (spine H t).length ≤ depth t + 1 ∧
      ∀ p, run (interaction H p) t = p → p ∈ spine H t := by
  induction t with
  | leaf => simp [run,spine,depth,eq_comm]
  | ask q l r il ir =>
    simp only [spine,depth]
    split
    next e =>
      refine ⟨by have := il.1; omega,fun p h => il.2 p ?_⟩
      simpa [run,interaction,e] using h
    next e =>
      refine ⟨by have := ir.1; rw [List.length_cons]; omega,?_⟩
      intro p h
      by_cases eq : canon H q = p
      · exact List.mem_cons.mpr (.inl eq.symm)
      · apply List.mem_cons_of_mem
        apply ir.2
        simpa [run,interaction,e,eq] using h

theorem and_blame_lower (H : Nat) (t : Tree)
    (ok : ∀ p ∈ pairs H, run (interaction H p) t = p) :
    (pairs H).length ≤ depth t + 1 := by
  have sub : pairs H ⊆ spine H t := fun {p} hp => (spine_bound H t).2 p (ok p hp)
  exact Nat.le_trans ((pairs_nodup H).length_le_of_subset sub) (spine_bound H t).1

theorem and_interaction_omega_h_lower (H : Nat) (large : 4 ≤ H) (t : Tree)
    (ok : ∀ p ∈ pairs H, run (interaction H p) t = p) :
    H ≤ depth t ∧ H*H ≤ 2*(depth t + 1) + H := by
  have := and_blame_lower H t ok
  have count := pairs_count H
  have sq := Nat.mul_le_mul_left H large
  omega

def linearSearch : Family → Tree
  | [] => .leaf []
  | [p] => .leaf p
  | p :: q :: rest => .ask p (.leaf p) (linearSearch (q::rest))

theorem linear_search_exact (H : Nat) (large : 4 ≤ H) (B : Family) (sub : B ⊆ pairs H) :
    depth (linearSearch B) = B.length - 1 ∧
      ∀ p ∈ B, run (interaction H p) (linearSearch B) = p := by
  induction B with
  | nil => simp [linearSearch,depth]
  | cons x xs ih =>
    have hx := sub (List.mem_cons_self (a := x))
    have short : x.length = 2 := by
      obtain ⟨_,_,_,_,rfl⟩ := (pairs_spec ..).mp hx
      rfl
    have small : plainAnd (List.range H) x ≠ true := by
      intro h
      have inc : List.range H ⊆ x :=
        fun {i} hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
      have := List.nodup_range.length_le_of_subset inc
      rw [List.length_range] at this
      omega
    cases xs with
    | nil => simp [linearSearch,depth,run]
    | cons y ys =>
      obtain ⟨hd,hs⟩ := ih (fun {_} h => sub (List.mem_cons_of_mem _ h))
      constructor
      · simp [linearSearch,depth,hd]
      · intro p hp
        rw [linearSearch,run]
        by_cases e : x = p
        · subst p
          simp [(interaction_minimal hx).2.1,run]
        · have hm := (List.mem_cons.mp hp).resolve_left (Ne.symm e)
          simpa [interaction,small,canon_pair hx,e] using hs p hm

theorem interaction_exact (H : Nat) (large : 4 ≤ H) :
    ∃ t, depth t = (pairs H).length - 1 ∧
      (∀ p ∈ pairs H, run (interaction H p) t = p) ∧
      ∀ u, (∀ p ∈ pairs H, run (interaction H p) u = p) → depth t ≤ depth u := by
  obtain ⟨hd,hs⟩ := linear_search_exact H large (pairs H) (fun {_} h => h)
  exact ⟨_,hd,hs,fun u hu => by rw [hd]; have := and_blame_lower H u hu; omega⟩

/-- Even revealing that ID 0 is one endpoint leaves a sharp linear game. -/
def anchored (H : Nat) := (List.range (H-1)).map (fun i => [0,i+1])

theorem anchored_exact (H : Nat) (large : 4 ≤ H) :
    ∃ t, depth t = H-2 ∧
      (∀ p ∈ anchored H, run (interaction H p) t = p) ∧
      ∀ u, (∀ p ∈ anchored H, run (interaction H p) u = p) → H-2 ≤ depth u := by
  have sub : anchored H ⊆ pairs H := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hi
    exact (pairs_spec ..).mpr ⟨0,i+1,by omega,by omega,rfl⟩
  have len : (anchored H).length = H-1 := by simp [anchored]
  have nd : (anchored H).Nodup := by
    simpa [anchored,List.Nodup,List.pairwise_map] using (List.nodup_range (n := H-1))
  obtain ⟨hd,hs⟩ := linear_search_exact H large (anchored H) sub
  refine ⟨_,by omega,hs,?_⟩
  intro u hu
  have cover : anchored H ⊆ spine H u :=
    fun {p} hp => (spine_bound H u).2 p (hu p hp)
  have := Nat.le_trans (nd.length_le_of_subset cover) (spine_bound H u).1
  omega

theorem suppressed_pair_witness :
    interaction 4 [0,2] [0,2] = true ∧ interaction 4 [0,2] [0,1,2] = false ∧
    interaction 4 [0,2] [0,1,2,3] = true ∧
    depth (linearSearch (pairs 4)) = 5 ∧
    run (interaction 4 [0,2]) (linearSearch (pairs 4)) = [0,2] := by decide

/-! ## A concrete clean policy to which the noise bound will apply.

Peel the first fault at or above the current base. Index H is a sentinel,
so even the empty world is covered when H < 2^k. The cut keeps the whole
prefix from the base, including portions previously certified negative. -/

def window (a m : Nat) := (List.range m).filter fun i => decide (a ≤ i)

theorem window_spec (w : IDs) (a m : Nat) :
    hit w (window a m) = true ↔ ∃ i ∈ w, i < m ∧ a ≤ i := by
  simp [hit_iff,window]

def locate (H a : Nat) (next : Nat → Tree) : Nat → Nat → Tree
  | 0, lo => next lo
  | k+1, lo =>
    let mid := lo + 2^k
    let l := locate H a next k lo
    if H < mid then l else .ask (window a mid) l (locate H a next k mid)

theorem locate_depth (H a : Nat) (next : Nat → Tree) (k lo b : Nat)
    (bound : ∀ i, depth (next i) ≤ b) : depth (locate H a next k lo) ≤ b+k := by
  induction k generalizing lo with
  | zero => exact bound lo
  | succ k ih =>
    rw [locate]
    split
    · exact Nat.le_succ_of_le (ih _)
    · exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih _,ih _⟩)

theorem locate_run (H a : Nat) (next : Nat → Tree) (o : Oracle) (k lo x : Nat)
    (dom : x ≤ H) (fit : lo ≤ x ∧ x < lo + 2^k)
    (cut : ∀ m, m ≤ H → (o (window a m) = true ↔ x < m)) :
    run o (locate H a next k lo) = run o (next x) := by
  induction k generalizing lo with
  | zero =>
    rw [Nat.pow_zero] at fit
    rw [locate,show lo = x by omega]
  | succ k ih =>
    rw [Nat.pow_succ] at fit
    rw [locate]
    split
    · exact ih _ (by omega)
    next e =>
      simp only [run,cut _ (Nat.le_of_not_gt e)]
      split <;> exact ih _ (by omega)

def peel (H k : Nat) : Nat → Nat → IDs → Tree
  | 0, _, acc => .leaf acc
  | d+1, a, acc =>
    locate H a (fun i => if i < H then peel H k d (i+1) (acc ++ [i])
                          else .leaf acc) k a

theorem peel_depth (H k d a : Nat) (acc : IDs) : depth (peel H k d a acc) ≤ d*k := by
  induction d generalizing a acc with
  | zero => simp [peel,depth]
  | succ d ih =>
    rw [peel,Nat.succ_mul]
    apply locate_depth
    intro i
    split
    · exact ih _ _
    · exact Nat.zero_le _

def InDomain (H : Nat) (w : IDs) := w.Pairwise (· < ·) ∧ ∀ i ∈ w, i < H

theorem peel_suffix (H k d a : Nat) (acc xs : IDs) (space : H < 2^k)
    (base : a ≤ H) (old : ∀ i ∈ acc, i < a) (rest : ∀ i ∈ xs, a ≤ i)
    (dom : InDomain H xs) (cap : xs.length ≤ d) :
    run (hit (acc ++ xs)) (peel H k d a acc) = acc ++ xs := by
  induction d generalizing a acc xs with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero cap)
    simp [e,peel,run]
  | succ d ih =>
    rw [peel]
    cases xs with
    | nil =>
      rw [locate_run _ _ _ _ _ _ H (Nat.le_refl _) ⟨base,by omega⟩ ?_]
      · simp [run]
      intro m hm
      rw [window_spec,List.append_nil]
      constructor
      · rintro ⟨i,hi,_,ha⟩
        have := old i hi
        omega
      · intro h
        omega
    | cons x xs =>
      obtain ⟨⟨lt,sorted⟩,hx,bounded⟩ : ((∀ i ∈ xs, x < i) ∧ xs.Pairwise (· < ·)) ∧
          x < H ∧ ∀ i ∈ xs, i < H := by
        simpa only [InDomain,List.pairwise_cons,List.forall_mem_cons] using dom
      have ax := rest x List.mem_cons_self
      have cut : ∀ m, m ≤ H → (hit (acc ++ x::xs) (window a m) = true ↔ x < m) := by
        intro m _
        rw [window_spec]
        constructor
        · rintro ⟨i,hi,hm,ha⟩
          rcases List.mem_append.mp hi with h|h
          · have := old i h
            omega
          · rcases List.mem_cons.mp h with rfl|h'
            · exact hm
            · exact Nat.lt_trans (lt i h') hm
        · exact fun h => ⟨x,List.mem_append_right _ List.mem_cons_self,h,ax⟩
      rw [locate_run _ _ _ _ _ _ x (Nat.le_of_lt hx) ⟨ax,by omega⟩ cut]
      simp only [hx,↓reduceIte]
      have prefixOk : ∀ i ∈ acc ++ [x], i < x+1 := by
        intro i hi
        rcases List.mem_append.mp hi with h|h
        · have := old i h
          omega
        · rw [List.mem_singleton.mp h]
          omega
      simpa using ih (x+1) (acc ++ [x]) xs hx prefixOk lt ⟨sorted,bounded⟩
        (by simpa using cap)

theorem peel_exact (H k d : Nat) (w : IDs) (space : H < 2^k)
    (dom : InDomain H w) (cap : w.length ≤ d) :
    run (hit w) (peel H k d 0 []) = w :=
  peel_suffix H k d 0 [] w space (Nat.zero_le _) (by simp)
    (fun _ _ => Nat.zero_le _) dom cap

theorem plain_and_upper (H k d : Nat) (w : IDs) (space : H < 2^k)
    (dom : InDomain H w) (cap : w.length ≤ d) :
    depth (dual H (peel H k d 0 [])) ≤ d*k ∧ run (plainAnd w) (dual H (peel H k d 0 [])) = w := by
  have sub : w ⊆ List.range H := fun {i} hi => List.mem_range.mpr (dom.2 i hi)
  obtain ⟨hd,hr⟩ := plain_and_transfer H w sub (peel H k d 0 [])
  rw [hd,hr]
  exact ⟨peel_depth ..,peel_exact H k d w space dom cap⟩

theorem peel_witness :
    run (hit [1,5]) (peel 6 3 2 0 []) = [1,5] ∧
    run (hit [4]) (peel 6 3 2 0 []) = [4] ∧
    run (hit []) (peel 6 3 2 0 []) = [] ∧
    run (plainAnd [1,5]) (dual 6 (peel 6 3 2 0 [])) = [1,5] := by decide

theorem wrong_model_obstruction :
    run (plainAnd [0,3]) (peel 4 3 2 0 []) = [3] ∧
    plainAnd [0,3] [0,1,2] = false ∧ plainAnd [0,3] [1,2,3] = false ∧
    run (interaction 4 [0,2]) (peel 4 3 2 0 []) ≠ [0,2] := by decide

/-! ## Exact finite-sample arithmetic

A raw call has a+b equally weighted tickets. At most a tickets invert the
truth, even conditional on the entire preceding raw error history. A batch
of 2r+1 calls is wrong iff at least r+1 inversions occur. The history is
newest first. The remaining threshold saturates at zero. -/

abbrev History := List Bool
abbrev Rate := History → Nat

/-- Mass of at least k errors in n trials at the constant endpoint a/(a+b). -/
def tailMass (a b : Nat) : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => b * tailMass a b n k + a * tailMass a b n (k-1)

theorem tail_antitone (a b n : Nat) {k j : Nat} (h : k ≤ j) :
    tailMass a b n j ≤ tailMass a b n k := by
  induction n generalizing j k with
  | zero => simp only [tailMass]; split <;> split <;> omega
  | succ n ih =>
    rw [tailMass,tailMass]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih h))
      (Nat.mul_le_mul_left _ (ih (Nat.sub_le_sub_right h 1)))

theorem tail_impossible (a b n k : Nat) (h : n < k) : tailMass a b n k = 0 := by
  induction n generalizing k with
  | zero => simp [tailMass,Nat.ne_of_gt h]
  | succ n ih => simp [tailMass,ih k (by omega),ih (k-1) (by omega)]

theorem tail_total (a b n : Nat) : tailMass a b n 0 = (a+b)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tailMass,Nat.zero_sub,ih,← Nat.add_mul,Nat.pow_succ]
    ac_rfl

/-- Bound each failing word by the weight at the threshold. -/
theorem tail_envelope (a b n k : Nat) (le : a ≤ b) :
    tailMass a b n k ≤ 2^n * (a^k * b^(n-k)) := by
  induction n generalizing k with
  | zero => cases k <;> simp [tailMass]
  | succ n ih =>
    rw [tailMass,Nat.pow_succ 2,Nat.mul_two,Nat.add_mul]
    have left : b * tailMass a b n k ≤ 2^n * (a^k * b^(n+1-k)) := by
      by_cases far : n < k
      · rw [tail_impossible _ _ _ _ far,Nat.mul_zero]
        exact Nat.zero_le _
      apply Nat.le_trans (Nat.mul_le_mul_left b (ih k))
      rw [show n+1-k = n-k+1 by omega,Nat.pow_succ]
      exact Nat.le_of_eq (by ac_rfl)
    apply Nat.add_le_add left
    cases k with
    | zero => exact Nat.le_trans (Nat.mul_le_mul_right _ le) left
    | succ k =>
      apply Nat.le_trans (Nat.mul_le_mul_left a (ih k))
      rw [Nat.succ_sub_succ,Nat.pow_succ a]
      exact Nat.le_of_eq (by ac_rfl)

theorem majority_exponential (a b r : Nat) (le : a ≤ b) :
    tailMass a b (2*r+1) (r+1) ≤ 2*a * (4*a*b)^r := by
  apply Nat.le_trans (tail_envelope _ _ _ _ le)
  rw [show 2*r+1-(r+1) = r by omega,Nat.pow_succ,Nat.pow_mul,Nat.pow_succ a,
    Nat.mul_pow,Nat.mul_pow]
  exact Nat.le_of_eq (by rw [show 2^2 = 4 by rfl]; ac_rfl)

/-- The envelope decays geometrically for every strictly better-than-fair cap. -/
theorem strict_contraction (a b : Nat) (h : a < b) : 4*a*b < (a+b)^2 := by
  have gain : 0 < (b-a)*(b-a) :=
    Nat.mul_pos (Nat.sub_pos_of_lt h) (Nat.sub_pos_of_lt h)
  have iden : (a+b)^2 = 4*a*b + (b-a)*(b-a) := by
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
    rw [hc,Nat.add_sub_cancel_left,Nat.pow_two]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm c a]
    omega
  omega

def vote (a b : Nat) (rate : Rate) (cont : Bool → History → Nat) :
    Nat → Nat → History → Nat
  | 0, k, hist => cont (k == 0) hist
  | n+1, k, hist =>
    (a+b-rate hist) * vote a b rate cont n k (false::hist) +
      rate hist * vote a b rate cont n (k-1) (true::hist)

/-- Moving tickets from a smaller to a larger continuation increases mass. -/
theorem mix_bound {a b f x y X Y : Nat} (cap : f ≤ a) (hx : x ≤ X)
    (hy : y ≤ Y) (ord : X ≤ Y) :
    (a+b-f)*x + f*y ≤ b*X + a*Y := by
  calc
    _ ≤ (a+b-f)*X + f*Y := Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)
    _ = b*X + ((a-f)*X + f*Y) := by
      rw [show a+b-f = b+(a-f) by omega,Nat.add_mul,Nat.add_assoc]
    _ ≤ b*X + ((a-f)*Y + f*Y) :=
      Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ ord) _) _
    _ = _ := by rw [← Nat.add_mul,Nat.sub_add_cancel cap]

/-- G pays for a correct branch. U is an additional allowance on a bad vote.
The continuation can use the entire raw history even after the vote. -/
theorem vote_bound (a b : Nat) (rate : Rate) (cap : ∀ h, rate h ≤ a)
    (cont : Bool → History → Nat) (G U : Nat)
    (ok : ∀ h, cont false h ≤ G) (bad : ∀ h, cont true h ≤ G + U)
    (n k : Nat) (hist : History) :
    vote a b rate cont n k hist ≤ (a+b)^n * G + tailMass a b n k * U := by
  induction n generalizing k hist with
  | zero =>
    cases k with
    | zero => simpa [vote,tailMass] using bad hist
    | succ k => simpa [vote,tailMass] using ok hist
  | succ n ih =>
    rw [vote]
    apply Nat.le_trans (mix_bound (b:=b) (cap hist) (ih k (false::hist))
      (ih (k-1) (true::hist))
      (Nat.add_le_add_left (Nat.mul_le_mul_right U (tail_antitone a b n (Nat.sub_le k 1))) _))
    rw [tailMass,Nat.pow_succ,Nat.add_mul (b * _),Nat.mul_add b,Nat.mul_add a,
      Nat.mul_add ((a+b)^n),Nat.add_mul]
    exact Nat.le_of_eq (by ac_rfl)

theorem vote_total (a b : Nat) (rate : Rate) (cap : ∀ h, rate h ≤ a)
    (n k : Nat) (hist : History) :
    vote a b rate (fun _ _ => 1) n k hist = (a+b)^n := by
  induction n generalizing k hist with
  | zero => rfl
  | succ n ih =>
    have e : rate hist ≤ a+b := Nat.le_trans (cap _) (Nat.le_add_right _ _)
    rw [vote,ih,ih,← Nat.add_mul,Nat.sub_add_cancel e,Nat.pow_succ,Nat.mul_comm]

theorem endpoint_exact (a b n k : Nat) (hist : History) :
    vote a b (fun _ => a) (fun wrong _ => if wrong then 1 else 0) n k hist =
      tailMass a b n k := by
  induction n generalizing k hist with
  | zero => simp [vote,tailMass]
  | succ n ih =>
    rw [vote,ih,ih,tailMass]
    simp

/-- Wrong-output mass. Each unused logical step is padded with a full
batch of tickets. Exhausting the budget before a leaf counts as failure. -/
def risk (a b r : Nat) (rate : Rate) (o : Oracle) (target : IDs) :
    Nat → Tree → History → Nat
  | k, .leaf x, _ => if x = target then 0 else ((a+b)^(2*r+1))^k
  | 0, .ask _ _ _, _ => 1
  | k+1, .ask q l u, hist =>
    vote a b rate (fun wrong h =>
      risk a b r rate o target k
        (if wrong then (if o q then u else l) else (if o q then l else u)) h)
      (2*r+1) (r+1) hist

theorem risk_total (a b r : Nat) (rate : Rate) (cap : ∀ h, rate h ≤ a)
    (o : Oracle) (target : IDs) (k : Nat) (t : Tree) (hist : History) :
    risk a b r rate o target k t hist ≤ ((a+b)^(2*r+1))^k := by
  induction k generalizing t hist with
  | zero =>
    cases t <;> simp [risk] <;> split <;> simp
  | succ k ih =>
    cases t with
    | leaf => simp [risk]; split <;> simp
    | ask q l u =>
      rw [risk]
      apply Nat.le_trans (vote_bound a b rate cap _ (((a+b)^(2*r+1))^k) 0
        (fun h => ih _ h) (fun h => ih _ h) _ _ hist)
      rw [Nat.mul_zero,Nat.add_zero,Nat.pow_succ _ k,Nat.mul_comm]
      exact Nat.le_refl _

/-- Probability of an entirely faithful path is at least (1 - E/M)^k.
This gives a sharper bound than charging k bad ballots separately. -/
theorem adaptive_majority_bound (a b r : Nat) (rate : Rate) (cap : ∀ h, rate h ≤ a)
    (o : Oracle) (target : IDs) (k : Nat) (t : Tree) (hist : History)
    (hd : depth t ≤ k) (clean : run o t = target) :
    let M := (a+b)^(2*r+1)
    let E := tailMass a b (2*r+1) (r+1)
    risk a b r rate o target k t hist + (M-E)^k ≤ M^k := by
  let M := (a+b)^(2*r+1)
  let E := tailMass a b (2*r+1) (r+1)
  have small : E ≤ M := by
    unfold E M
    rw [← tail_total]
    exact tail_antitone _ _ _ (Nat.zero_le _)
  change _ + (M-E)^k ≤ M^k
  induction k generalizing t hist with
  | zero =>
    cases t with
    | leaf x => simp [risk,show x = target from clean]
    | ask => simp [depth] at hd
  | succ k ih =>
    cases t with
    | leaf x =>
      rw [risk,ite_eq_left (show x = target from clean),Nat.zero_add]
      exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
    | ask q l u =>
      have hh : depth (if o q then l else u) ≤ k := by
        obtain ⟨hl,hu⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ hd)
        split <;> assumption
      have hc : run o (if o q then l else u) = target := by
        simpa only [run,apply_ite (run o)] using clean
      have pk : (M-E)^k ≤ M^k := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      rw [risk]
      apply Nat.le_trans (Nat.add_le_add_right
        (vote_bound a b rate cap _ (M^k - (M-E)^k) ((M-E)^k) ?_ ?_ _ _ hist) _)
      · change M * (M^k - (M-E)^k) + E * (M-E)^k + (M-E)^(k+1) ≤ M^(k+1)
        rw [Nat.pow_succ,Nat.mul_comm ((M-E)^k),Nat.add_assoc,← Nat.add_mul,
          Nat.add_sub_of_le small,← Nat.mul_add,Nat.sub_add_cancel pk,Nat.pow_succ,Nat.mul_comm]
        exact Nat.le_refl _
      · intro h
        exact Nat.le_sub_of_add_le (ih _ h hh hc)
      · intro h
        rw [Nat.sub_add_cancel pk]
        exact risk_total a b r rate cap o target k _ h

theorem union_envelope (M E k : Nat) (small : E ≤ M) :
    M^k - (M-E)^k ≤ k * E * M^(k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pk := Nat.pow_le_pow_left (Nat.sub_le M E) k
    have step : M * (k * E * M^(k-1)) = k * E * M^k := by
      cases k with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one,Nat.pow_succ]; ac_rfl
    have factor : M^(k+1) - (M-E)^(k+1) =
        M * (M^k - (M-E)^k) + E * (M-E)^k := by
      rw [Nat.pow_succ,Nat.mul_comm (M^k),Nat.pow_succ,Nat.mul_comm ((M-E)^k),
        Nat.sub_mul,Nat.mul_sub]
      have h₁ := Nat.mul_le_mul_left M pk
      have h₂ := Nat.mul_le_mul_right ((M-E)^k) small
      omega
    rw [factor,Nat.succ_sub_one,Nat.succ_mul,Nat.add_mul,← step]
    exact Nat.add_le_add (Nat.mul_le_mul_left M ih) (Nat.mul_le_mul_left E pk)

/-- Divide both bounds by M^(d*k) for the probability. Assumes no free
positive observation. The underlying raw rollout budget is (2*r+1)*d*k. -/
theorem flaky_oracle_majority_peel_bound (a b r H k d : Nat) (rate : Rate)
    (better : a < b) (cap : ∀ h, rate h ≤ a) (w : IDs)
    (space : H < 2^k) (dom : InDomain H w) (size : w.length ≤ d) :
    let M := (a+b)^(2*r+1)
    let E := tailMass a b (2*r+1) (r+1)
    let n := d*k
    let F := risk a b r rate (hit w) w n (peel H k d 0 []) []
    F + (M-E)^n ≤ M^n ∧ F ≤ n * E * M^(n-1) ∧ E ≤ 2*a*(4*a*b)^r := by
  have h := adaptive_majority_bound a b r rate cap (hit w) w (d*k) _ []
    (peel_depth H k d 0 []) (peel_exact H k d w space dom size)
  refine ⟨h,Nat.le_trans (Nat.le_sub_of_add_le h) (union_envelope _ _ _ ?_),
    majority_exponential _ _ _ (Nat.le_of_lt better)⟩
  rw [← tail_total]
  exact tail_antitone _ _ _ (Nat.zero_le _)

theorem noisy_attainment :
    tailMass 1 3 3 2 = 10 ∧
    risk 1 3 1 (fun _ => 1) (hit [1]) [1] 2 (peel 2 2 1 0 []) [] = 1180 ∧
    1180 + (64-10)^2 = 64^2 ∧ 1180 < 2*10*64 := by decide

/-- A common hidden flip has the correct marginal on each draw. After
the first flip the next conditional error probability is one. -/
def sticky (hist : History) : Nat :=
  match hist with
  | [] => 1
  | b :: _ => if b then 4 else 0

theorem marginal_only_obstruction :
    sticky [] = 1 ∧ sticky [true] > 1 ∧
    vote 1 3 sticky (fun wrong _ => if wrong then 1 else 0) 3 2 [] = 16 ∧
    tailMass 1 3 3 2 < 16 := by decide

/-! ## A strict gap above binary capacity, with unrestricted pools -/

def outputs : Tree → Family
  | .leaf x => [x]
  | .ask _ l u => outputs l ++ outputs u

theorem output_capacity (t : Tree) :
    (outputs t).length ≤ 2^depth t ∧ ∀ o, run o t ∈ outputs t := by
  induction t with
  | leaf => simp [outputs,depth,run]
  | ask q l u il iu =>
    constructor
    · rw [outputs,List.length_append,depth,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add
        (Nat.le_trans il.1 (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)))
        (Nat.le_trans iu.1 (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)))
    · intro o
      rw [outputs,List.mem_append,run]
      split
      · exact .inl (il.2 o)
      · exact .inr (iu.2 o)

theorem information_lower {B : Family} {t : Tree} (nd : B.Nodup) (s : solves B t) :
    B.length ≤ 2^depth t := by
  have sub : B ⊆ outputs t := by
    intro w hw
    rw [← s w hw]
    exact (output_capacity t).2 _
  exact Nat.le_trans (nd.length_le_of_subset sub) (output_capacity t).1

def pools : Nat → Family
  | 0 => [[]]
  | H+1 => pools H ++ (pools H).map (fun q => q ++ [H])

theorem canon_in_pools (H : Nat) (q : IDs) : canon H q ∈ pools H := by
  induction H with
  | zero => simp [canon,pools]
  | succ H ih =>
    rw [pools,List.mem_append]
    unfold canon at *
    rw [List.range_succ,List.filter_append]
    by_cases h : H ∈ q
    · exact .inr (List.mem_map.mpr ⟨_,ih,by simp [h]⟩)
    · exact .inl (by simpa [h] using ih)

theorem pair_cell_canonical (H : Nat) (q : IDs) (b : Bool) :
    cell (pairs H) (canon H q) b = cell (pairs H) q b := by
  unfold cell
  apply List.filter_congr
  intro p hp
  have sub : p ⊆ List.range H := by
    intro i hi
    rw [← canon_pair hp] at hi
    exact (List.mem_filter.mp hi).1
  have eq : hit p (canon H q) = hit p q := by
    apply Bool.eq_iff_iff.mpr
    rw [hit_iff,hit_iff]
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨i,hi,of_decide_eq_true (List.mem_filter.mp h).2⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨i,hi,List.mem_filter.mpr ⟨sub hi,by simp [h]⟩⟩
  rw [eq]

/-- All 64 pools leave more than 8 possibilities on some side. -/
theorem six_pairs_unbalanced (q : IDs) :
    8 < (cell (pairs 6) q true).length ∨ 8 < (cell (pairs 6) q false).length := by
  have audit : (pools 6).all (fun s => decide (8 < (cell (pairs 6) s true).length ∨
      8 < (cell (pairs 6) s false).length)) = true := by decide
  have h := of_decide_eq_true (List.all_eq_true.mp audit _ (canon_in_pools 6 q))
  simpa only [pair_cell_canonical] using h

def readFive : IDs → IDs → Tree
  | [], acc => .leaf (if acc.length = 1 then acc ++ [5] else acc)
  | i::is, acc => .ask [i] (readFive is (acc ++ [i])) (readFive is acc)

theorem six_pairs_gap :
    (pairs 6).length = 15 ∧ 15 ≤ 2^4 ∧
    (∃ t, depth t = 5 ∧ solves (pairs 6) t) ∧
    ∀ t, solves (pairs 6) t → 5 ≤ depth t := by
  refine ⟨by decide,by decide,⟨readFive [0,1,2,3,4] [],by decide,?_⟩,?_⟩
  · have test : (pairs 6).all (fun p => run (hit p) (readFive [0,1,2,3,4] []) == p) = true :=
      by decide
    exact fun p hp => beq_iff_eq.mp (List.all_eq_true.mp test p hp)
  intro t h
  cases t with
  | leaf x =>
    have count := information_lower (pairs_nodup 6) h
    exact False.elim ((by decide : ¬ (pairs 6).length ≤ 2^0) count)
  | ask q l u =>
    obtain ⟨hl,hu⟩ := (split_spec ..).mp h
    by_cases short : max (depth l) (depth u) ≤ 3
    · obtain ⟨dl,du⟩ := Nat.max_le.mp short
      have left := Nat.le_trans (information_lower ((pairs_nodup 6).filter _) hl)
        (Nat.pow_le_pow_right (by decide) dl)
      have right := Nat.le_trans (information_lower ((pairs_nodup 6).filter _) hu)
        (Nat.pow_le_pow_right (by decide) du)
      rcases six_pairs_unbalanced q with bad|bad
      · exact False.elim (Nat.not_lt_of_le left bad)
      · exact False.elim (Nat.not_lt_of_le right bad)
    · rw [depth]
      omega

end Jubilee.V7.M34

#print axioms Jubilee.V7.M34.hit_iff
#print axioms Jubilee.V7.M34.cell_spec
#print axioms Jubilee.V7.M34.split_spec
#print axioms Jubilee.V7.M34.settled_spec
#print axioms Jubilee.V7.M34.or_bellman_iff_tree_exists
#print axioms Jubilee.V7.M34.bellman_mono
#print axioms Jubilee.V7.M34.exact_minimax
#print axioms Jubilee.V7.M34.bellman_perm
#print axioms Jubilee.V7.M34.four_singles_exact
#print axioms Jubilee.V7.M34.four_pairs_exact
#print axioms Jubilee.V7.M34.blind_menu_obstruction
#print axioms Jubilee.V7.M34.complement_duality
#print axioms Jubilee.V7.M34.plain_and_transfer
#print axioms Jubilee.V7.M34.pairs_spec
#print axioms Jubilee.V7.M34.pairs_nodup
#print axioms Jubilee.V7.M34.pairs_count
#print axioms Jubilee.V7.M34.canon_pair
#print axioms Jubilee.V7.M34.interaction_minimal
#print axioms Jubilee.V7.M34.interaction_nonmonotone
#print axioms Jubilee.V7.M34.spine_bound
#print axioms Jubilee.V7.M34.and_blame_lower
#print axioms Jubilee.V7.M34.and_interaction_omega_h_lower
#print axioms Jubilee.V7.M34.linear_search_exact
#print axioms Jubilee.V7.M34.interaction_exact
#print axioms Jubilee.V7.M34.anchored_exact
#print axioms Jubilee.V7.M34.suppressed_pair_witness
#print axioms Jubilee.V7.M34.window_spec
#print axioms Jubilee.V7.M34.locate_depth
#print axioms Jubilee.V7.M34.locate_run
#print axioms Jubilee.V7.M34.peel_depth
#print axioms Jubilee.V7.M34.peel_suffix
#print axioms Jubilee.V7.M34.peel_exact
#print axioms Jubilee.V7.M34.plain_and_upper
#print axioms Jubilee.V7.M34.peel_witness
#print axioms Jubilee.V7.M34.wrong_model_obstruction
#print axioms Jubilee.V7.M34.tail_antitone
#print axioms Jubilee.V7.M34.tail_impossible
#print axioms Jubilee.V7.M34.tail_total
#print axioms Jubilee.V7.M34.tail_envelope
#print axioms Jubilee.V7.M34.majority_exponential
#print axioms Jubilee.V7.M34.strict_contraction
#print axioms Jubilee.V7.M34.mix_bound
#print axioms Jubilee.V7.M34.vote_bound
#print axioms Jubilee.V7.M34.vote_total
#print axioms Jubilee.V7.M34.endpoint_exact
#print axioms Jubilee.V7.M34.risk_total
#print axioms Jubilee.V7.M34.adaptive_majority_bound
#print axioms Jubilee.V7.M34.union_envelope
#print axioms Jubilee.V7.M34.flaky_oracle_majority_peel_bound
#print axioms Jubilee.V7.M34.noisy_attainment
#print axioms Jubilee.V7.M34.marginal_only_obstruction
#print axioms Jubilee.V7.M34.output_capacity
#print axioms Jubilee.V7.M34.information_lower
#print axioms Jubilee.V7.M34.canon_in_pools
#print axioms Jubilee.V7.M34.pair_cell_canonical
#print axioms Jubilee.V7.M34.six_pairs_unbalanced
#print axioms Jubilee.V7.M34.six_pairs_gap
