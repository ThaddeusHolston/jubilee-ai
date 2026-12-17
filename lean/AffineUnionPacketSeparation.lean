import Init

/- M44. Only the indicated algebraic laws are needed. In a field use +, *, -, 0, 1.
   Lists enumerate the field once. Supports are sets represented by duplicate-free
   lists. A received word is an arbitrary Boolean function on the square. -/
namespace M44

structure Plane (F : Type) where
  xs : List F
  unique : xs.Nodup
  full : ∀ x, x ∈ xs
  add : F → F → F
  mul : F → F → F
  sub : F → F → F
  zero : F
  one : F
  ne : one ≠ zero
  flat : ∀ x b, add (mul zero x) b = b
  diag : ∀ x, add (mul one x) zero = x
  cancel : ∀ a b c, add a b = add a c → b = c
  translate : ∀ a b c, sub (add a c) (add b c) = sub a b
  distrib : ∀ a x y, sub (mul a x) (mul a y) = mul a (sub x y)
  nz : ∀ x y, x ≠ y → sub x y ≠ zero
  regular : ∀ a b u, u ≠ zero → mul a u = mul b u → a = b

variable {F : Type} [DecidableEq F] (P : Plane F)
abbrev Key (F : Type) := F × F
abbrev Word (F : Type) := F × F → Bool
abbrev Team (F : Type) := List (Key F)

def ev (l : Key F) (x : F) := P.add (P.mul l.1 x) l.2
def cells := P.xs.flatMap fun x => P.xs.map (fun y => (x,y))
def code (A : Team F) : Word F := fun p => A.any fun l => decide (ev P l p.1 = p.2)
def diff (u v : Word F) := (cells P).filter (fun p => decide (u p ≠ v p))
def dist (u v : Word F) := (diff P u v).length
def Legal (h : Nat) (A : Team F) := A.Nodup ∧ A.length ≤ h
def Apart (A B : Team F) := (∃ l ∈ A, l ∉ B) ∨ (∃ l ∈ B, l ∉ A)

private theorem map_nd {α β : Type} {s : List α} (h : s.Nodup) (f : α → β)
    (inj : ∀ a b, f a = f b → a = b) : (s.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun t e => t (inj _ _ e)) h

omit [DecidableEq F] in
private theorem square_nd : (cells P).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact map_nd P.unique _ (fun _ _ e => (Prod.mk.inj e).2)
  · apply List.Pairwise.imp _ P.unique
    intro a b ab x hx y hy e
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact ab (Prod.mk.inj e).1

omit [DecidableEq F] in
private theorem diff_nd (u v : Word F) : (diff P u v).Nodup :=
  List.Nodup.sublist List.filter_sublist (square_nd P)

omit [DecidableEq F] in
private theorem in_diff {u v : Word F} {p : F × F} :
    p ∈ diff P u v ↔ u p ≠ v p := by
  have hp : p ∈ cells P :=
    List.mem_flatMap.mpr ⟨p.1, P.full _, List.mem_map.mpr ⟨p.2, P.full _, rfl⟩⟩
  simp [diff, hp]

private theorem on_graph {A : Team F} {p : F × F} :
    code P A p = true ↔ ∃ l ∈ A, ev P l p.1 = p.2 := by simp [code]

omit [DecidableEq F] in
theorem triangle (u w v : Word F) : dist P u v ≤ dist P u w + dist P w v := by
  have hs : diff P u v ⊆ diff P u w ++ diff P w v := by
    intro p hp
    rw [List.mem_append, in_diff, in_diff]
    have n := (in_diff P).mp hp
    by_cases e : u p = w p
    · exact Or.inr (fun f => n (e.trans f))
    · exact Or.inl e
  simpa only [List.length_append, dist] using (diff_nd P u v).length_le_of_subset hs

omit [DecidableEq F] in
theorem meet {a b : Key F} (n : a ≠ b) {x y : F}
    (hx : ev P a x = ev P b x) (hy : ev P a y = ev P b y) : x = y := by
  by_cases e : x = y
  · exact e
  exfalso
  have he : P.mul a.1 (P.sub x y) = P.mul b.1 (P.sub x y) := by
    have hs : P.sub (ev P a x) (ev P a y) = P.sub (ev P b x) (ev P b y) := by rw [hx,hy]
    unfold ev at hs
    rw [P.translate, P.translate, P.distrib, P.distrib] at hs
    exact hs
  have fst := P.regular _ _ _ (P.nz x y e) he
  unfold ev at hx
  rw [fst] at hx
  exact n (Prod.ext fst (P.cancel _ _ _ hx))

private def free (a : Key F) (B : Team F) :=
  P.xs.filter fun x => !(code P B (x, ev P a x))

private theorem free_mem {a : Key F} {B : Team F} {x : F} :
    x ∈ free P a B ↔ ∀ b ∈ B, ev P b x ≠ ev P a x := by
  simp [free, P.full, code]

private theorem free_size (a : Key F) (B : Team F) (n : a ∉ B) :
    P.xs.length ≤ (free P a B).length + B.length := by
  induction B with
  | nil =>
    have e : (free P a []).length = P.xs.length :=
      List.length_filter_eq_length_iff.mpr (by simp [code])
    omega
  | cons b B ih =>
    have hn : a ≠ b := fun e => n (by simp [e])
    have h := ih (fun ha => n (by simp [ha]))
    have nd : (free P a B).Nodup := List.Nodup.sublist List.filter_sublist P.unique
    by_cases ex : ∃ x, ev P a x = ev P b x
    · obtain ⟨x,hx⟩ := ex
      have hs : free P a B ⊆ x :: free P a (b :: B) := by
        intro y hy
        rw [List.mem_cons, free_mem]
        by_cases eq : ev P a y = ev P b y
        · exact Or.inl (meet P hn eq hx)
        · refine Or.inr ?_
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact Ne.symm eq
          · exact (free_mem P).mp hy c hc
      have le := nd.length_le_of_subset hs
      simp only [List.length_cons] at le ⊢
      omega
    · have hs : free P a B ⊆ free P a (b :: B) := by
        intro y hy
        apply (free_mem P).mpr
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact fun e => ex ⟨y,e.symm⟩
        · exact (free_mem P).mp hy c hc
      have le := nd.length_le_of_subset hs
      simp only [List.length_cons]
      omega

private def priv (a : Key F) (B : Team F) :=
  (free P a B).map fun x => (x, ev P a x)

private theorem priv_nd (a : Key F) (B : Team F) : (priv P a B).Nodup :=
  map_nd (List.Nodup.sublist List.filter_sublist P.unique) _ (fun _ _ e => (Prod.mk.inj e).1)

private theorem priv_mem {a : Key F} {A B : Team F} (ha : a ∈ A)
    {p : F × F} (hp : p ∈ priv P a B) : code P A p = true ∧ code P B p ≠ true := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  refine ⟨(on_graph P).mpr ⟨a,ha,rfl⟩, ?_⟩
  intro he
  obtain ⟨b,hb,e⟩ := (on_graph P).mp he
  exact (free_mem P).mp hx b hb e

private theorem one_side {h : Nat} {A B : Team F} (la : Legal h A) (lb : Legal h B)
    {a : Key F} (ha : a ∈ A) (na : a ∉ B) (hq : h < P.xs.length) :
    P.xs.length - h + 1 ≤ dist P (code P A) (code P B) := by
  have fac := free_size P a B na
  have sub : priv P a B ⊆ diff P (code P A) (code P B) := by
    intro p hp
    obtain ⟨yes,no⟩ := priv_mem P ha hp
    exact (in_diff P).mpr (fun eq => no (eq.symm.trans yes))
  have al := la.2
  have bl := lb.2
  by_cases ex : ∃ b ∈ B, b ∉ A
  · obtain ⟨b,hb,nb⟩ := ex
    have fbc := free_size P b A nb
    have nd : (priv P a B ++ priv P b A).Nodup := by
      apply List.pairwise_append.mpr
      refine ⟨priv_nd P _ _,priv_nd P _ _,?_⟩
      intro p hp z hz e
      subst z
      exact (priv_mem P ha hp).2 (priv_mem P hb hz).1
    have hs : priv P a B ++ priv P b A ⊆ diff P (code P A) (code P B) := by
      intro p hp
      rcases List.mem_append.mp hp with l | r
      · exact sub l
      · obtain ⟨yes,no⟩ := priv_mem P hb r
        exact (in_diff P).mpr (fun eq => no (eq.trans yes))
    have le := nd.length_le_of_subset hs
    simp only [List.length_append, priv, List.length_map] at le
    unfold dist
    omega
  · have nd : (a :: B).Nodup := List.nodup_cons.mpr ⟨na, lb.1⟩
    have hs : a :: B ⊆ A := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | t
      · exact ha
      · exact Classical.byContradiction (fun u => ex ⟨b,t,u⟩)
    have lt := nd.length_le_of_subset hs
    have le := (priv_nd P a B).length_le_of_subset sub
    simp only [priv, List.length_map] at le
    rw [List.length_cons] at lt
    unfold dist
    omega

theorem lower {h : Nat} {A B : Team F} (la : Legal h A) (lb : Legal h B)
    (ab : Apart A B) (hq : h < P.xs.length) :
    P.xs.length - h + 1 ≤ dist P (code P A) (code P B) := by
  rcases ab with ⟨a,ha,na⟩ | ⟨b,hb,nb⟩
  · exact one_side P la lb ha na hq
  · have hs : diff P (code P B) (code P A) ⊆ diff P (code P A) (code P B) :=
      fun _ t => (in_diff P).mpr (Ne.symm ((in_diff P).mp t))
    exact Nat.le_trans (one_side P lb la hb nb hq) ((diff_nd P _ _).length_le_of_subset hs)

/-- Any prefix of the disagreement coordinates gives a shortest-path split. -/
theorem split_word (u v : Word F) (k : Nat) (hk : k ≤ dist P u v) :
    ∃ w : Word F, dist P u w = k ∧ dist P w v = dist P u v - k := by
  let d := diff P u v
  let w : Word F := fun p => if p ∈ d.take k then v p else u p
  have left : diff P u w ⊆ d.take k := by
    intro p hp
    by_cases m : p ∈ d.take k
    · exact m
    · exact False.elim ((in_diff P).mp hp (by simp [w,m]))
  have right : diff P w v ⊆ d.drop k := by
    intro p hp
    have n := (in_diff P).mp hp
    have m : p ∉ d.take k := fun t => n (by simp [w,t])
    have t : p ∈ d := (in_diff P).mpr (by simpa [w,m] using n)
    have s : p ∈ d.take k ++ d.drop k := by simpa using t
    exact (List.mem_append.mp s).resolve_left m
  have l := (diff_nd P _ _).length_le_of_subset left
  have r := (diff_nd P _ _).length_le_of_subset right
  rw [List.length_take] at l
  rw [List.length_drop] at r
  have t := triangle P u w v
  refine ⟨w,?_⟩
  unfold d at l r
  unfold dist at hk t ⊢
  omega

/-- This constructs the two supports, including h = 1 (empty vs singleton). -/
theorem attain (h : Nat) (hp : 1 ≤ h) (hq : h < P.xs.length) :
    ∃ A B : Team F, Legal h A ∧ Legal h B ∧ Apart A B ∧
      dist P (code P A) (code P B) = P.xs.length - h + 1 := by
  let s := P.xs.take (h-1)
  let A : Team F := s.map fun b => (P.zero,b)
  let a : Key F := (P.one,P.zero)
  let B := a :: A
  have sn : s.Nodup := List.Nodup.sublist (List.take_sublist _ _) P.unique
  have an : A.Nodup := map_nd sn _ (fun _ _ e => (Prod.mk.inj e).2)
  have al : A.length = h-1 := by simp [A,s,Nat.min_eq_left (show h-1 ≤ P.xs.length by omega)]
  have na : a ∉ A := by
    intro e
    obtain ⟨b,_,eq⟩ := List.mem_map.mp e
    exact P.ne (Prod.mk.inj eq).1.symm
  have la : Legal h A := ⟨an,by omega⟩
  have lb : Legal h B := ⟨List.nodup_cons.mpr ⟨na,an⟩, by simp only [B,List.length_cons]; omega⟩
  have ab : Apart A B := Or.inr ⟨a,List.mem_cons_self,na⟩
  refine ⟨A,B,la,lb,ab,Nat.le_antisymm ?_ (lower P la lb ab hq)⟩
  have hs : diff P (code P A) (code P B) ⊆
      (P.xs.drop (h-1)).map (fun x => (x,x)) := by
    rintro ⟨x,y⟩ he
    have n := (in_diff P).mp he
    have ca : code P A (x,y) ≠ true := by
      intro yes
      obtain ⟨l,hl,t⟩ := (on_graph P).mp yes
      exact n (yes.trans ((on_graph P).mpr ⟨l,List.mem_cons_of_mem _ hl,t⟩).symm)
    have cb : code P B (x,y) = true := by
      cases hb : code P B (x,y) with
      | true => rfl
      | false =>
        cases ha : code P A (x,y) with
        | true => exact False.elim (ca ha)
        | false => exact False.elim (n (ha.trans hb.symm))
    obtain ⟨l,hl,t⟩ := (on_graph P).mp cb
    rcases List.mem_cons.mp hl with rfl | hm
    · have xy : x = y := (P.diag x).symm.trans t
      subst y
      have m : x ∉ s := by
        intro mx
        exact ca ((on_graph P).mpr ⟨(P.zero,x),List.mem_map.mpr ⟨x,mx,rfl⟩,P.flat x x⟩)
      have all : x ∈ s ++ P.xs.drop (h-1) := by simp [s,P.full]
      exact List.mem_map.mpr ⟨x,(List.mem_append.mp all).resolve_left m,rfl⟩
    · exact False.elim (ca ((on_graph P).mpr ⟨l,hm,t⟩))
  have le := (diff_nd P _ _).length_le_of_subset hs
  rw [List.length_map, List.length_drop] at le
  unfold dist
  omega

/-- Exact distance, unique correction through radius r, and a concrete alias at r+1.
    Both distances to the alias are specified, even for odd minimum distance. -/
theorem affine_union_distance (h : Nat) (hp : 1 ≤ h) (hq : h < P.xs.length) :
    let d := P.xs.length - h + 1
    let r := (P.xs.length - h) / 2
    (∀ A B, Legal h A → Legal h B → Apart A B → d ≤ dist P (code P A) (code P B)) ∧
    (∀ A B, Legal h A → Legal h B → Apart A B → ∀ w,
      dist P (code P A) w ≤ r → r < dist P w (code P B)) ∧
    ∃ A B w, Legal h A ∧ Legal h B ∧ Apart A B ∧
      dist P (code P A) (code P B) = d ∧
      dist P (code P A) w = r+1 ∧ dist P w (code P B) = d-(r+1) ∧
      dist P w (code P B) ≤ r+1 := by
  dsimp only
  refine ⟨fun _ _ la lb ab => lower P la lb ab hq, ?_, ?_⟩
  · intro A B la lb ab w hw
    have l := lower P la lb ab hq
    have t := triangle P (code P A) w (code P B)
    omega
  · obtain ⟨A,B,la,lb,ab,e⟩ := attain P h hp hq
    obtain ⟨w,l,r⟩ := split_word P (code P A) (code P B) ((P.xs.length-h)/2+1) (by omega)
    exact ⟨A,B,w,la,lb,ab,e,l,by omega,by omega⟩

/-- The extra payload can be identical. At least one support must then fail,
    even if the decoder may return none. -/
theorem alias_loss {Z : Type} (h : Nat) (hp : 1 ≤ h) (hq : h < P.xs.length)
    (route : Word F → Z → Option (Key F → Prop)) (z : Z) :
    let k := (P.xs.length - h) / 2 + 1
    ∃ A B w, Legal h A ∧ Legal h B ∧ Apart A B ∧
      dist P (code P A) w ≤ k ∧ dist P w (code P B) ≤ k ∧
      (route w z ≠ some (fun i => i ∈ A) ∨ route w z ≠ some (fun i => i ∈ B)) := by
  obtain ⟨A,B,w,la,lb,ab,_,l,_,r⟩ := (affine_union_distance P h hp hq).2.2
  refine ⟨A,B,w,la,lb,ab,Nat.le_of_eq l,r,?_⟩
  by_cases a : route w z = some (fun i => i ∈ A)
  · right
    intro b
    have eq := Option.some.inj (a.symm.trans b)
    rcases ab with ⟨i,t,n⟩ | ⟨i,t,n⟩
    · exact n (Eq.mp (congrFun eq i) t)
    · exact n (Eq.mpr (congrFun eq i) t)
  · exact Or.inl a

/- Uniform packet costs. Each owner and each peer in a slot may survive
   independently. Index the leakage by receiver first, sender second. -/
abbrev Bank := Nat → Nat → Nat
abbrev Phase := Nat → Bool
abbrev Plan := Nat → Nat

def RangeOK (b : Bank) := ∀ i j, b i j ≤ 1 ∨ b i j = 4
def gain (b : Bank) (s : Phase) (i j : Nat) : Int :=
  if s i = s j then 1 + (b i j : Int) else 1 - (b i j : Int)
def Safe (b : Bank) (S : List Nat) (s : Phase) (p : Plan) :=
  ∀ i ∈ S, ∀ U : List Nat, U.Nodup →
    (∀ j ∈ U, j ∈ S ∧ i ≠ j ∧ p i = p j) →
    (1 : Int) ≤ 2 + (U.map (gain b s i)).sum
def Compatible (b : Bank) (S : List Nat) (s : Phase) (p : Plan) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → p i = p j → b i j = 4 → s i = s j

private theorem nonnegative (f : Nat → Int) (U : List Nat)
    (h : ∀ j ∈ U, 0 ≤ f j) : 0 ≤ (U.map f).sum := by
  induction U with
  | nil => exact Int.le_refl _
  | cons j U ih =>
    rw [List.map_cons,List.sum_cons]
    have a := h j (by simp)
    have t := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    omega

theorem safe_iff {b : Bank} (ok : RangeOK b) (S : List Nat) (s : Phase) (p : Plan) :
    Safe b S s p ↔ Compatible b S s p := by
  constructor
  · intro h i hi j hj n e hit
    have l := h i hi [j] (by simp) (by simpa using And.intro hj (And.intro n e))
    by_cases same : s i = s j
    · exact same
    · simp [gain,same,hit] at l
  · intro h i hi U _ peers
    have non : 0 ≤ (U.map (gain b s i)).sum := by
      apply nonnegative
      intro j hj
      obtain ⟨mem,n,e⟩ := peers j hj
      unfold gain
      split
      · omega
      next neq =>
        rcases ok i j with small | hit
        · omega
        · exact False.elim (neq (h i hi j mem n e hit))
    omega

theorem robust_iff {b : Bank} (ok : RangeOK b) (S : List Nat) (p : Plan) :
    (∀ s, Safe b S s p) ↔
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i j = 4 → p i ≠ p j := by
  constructor
  · intro h i hi j hj n hit e
    let s : Phase := fun k => decide (i = k)
    have t := (safe_iff ok S s p).mp (h s) i hi j hj n e hit
    simp [s,n] at t
  · intro h s
    apply (safe_iff ok S s p).mpr
    intro i hi j hj n e hit
    exact False.elim (h i hi j hj n hit e)

def Fits (S : List Nat) (p : Plan) (k : Nat) := ∀ i ∈ S, p i < k
def mono : Plan := fun _ => 0
def bySign (s : Phase) : Plan := fun i => if s i then 1 else 0

/-- Exact test for a single slot. At most two suffice on every support. -/
theorem adaptive_slots {b : Bank} (ok : RangeOK b) (S : List Nat) (s : Phase) :
    ((∃ p, Fits S p 1 ∧ Safe b S s p) ↔ Compatible b S s mono) ∧
    (Fits S (bySign s) 2 ∧ Safe b S s (bySign s)) := by
  constructor
  · constructor
    · rintro ⟨p,f,h⟩ i hi j hj n _ hit
      have a := f i hi
      have c := f j hj
      exact (safe_iff ok S s p).mp h i hi j hj n (by omega) hit
    · intro h
      exact ⟨mono,fun _ _ => Nat.zero_lt_succ _,(safe_iff ok S s mono).mpr h⟩
  · constructor
    · intro i _
      unfold bySign
      split <;> decide
    · apply (safe_iff ok S s _).mpr
      intro i _ j _ _ e _
      unfold bySign at e
      cases a : s i <;> cases c : s j <;> first | rfl | simp [a,c] at e

/-- Even a support-dependent, sign-blind plan needs at least three slots on
    a directed triangle of strong interactions. No inference ambiguity is used. -/
theorem packet_separation {b : Bank} (ok : RangeOK b) (S : List Nat)
    {i j k : Nat} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (a : i ≠ j) (c : j ≠ k) (d : i ≠ k)
    (ij : b i j = 4) (jk : b j k = 4) (ik : b i k = 4) :
    (∀ s, ∃ p, Fits S p 2 ∧ Safe b S s p) ∧
    ¬ ∃ p, Fits S p 2 ∧ ∀ s, Safe b S s p := by
  refine ⟨fun s => ⟨bySign s,(adaptive_slots ok S s).2⟩,?_⟩
  rintro ⟨p,f,t⟩
  have h := (robust_iff ok S p).mp t
  have x := h i hi j hj a ij
  have y := h j hj k hk c jk
  have z := h i hi k hk d ik
  have u := f i hi
  have v := f j hj
  have w := f k hk
  omega

/-- Same homogeneous slope rule as the harness, with the concrete bank IDs
    0, 14 and 28. Three distinct even slopes meet at the origin. -/
def bus (i j : Nat) : Nat :=
  if i/7 = j/7 then 0 else if j/7 % 2 = 0 then 4 else 1

theorem concrete_gap :
    (∀ s, ∃ p, Fits [0,14,28] p 2 ∧ Safe bus [0,14,28] s p) ∧
    (¬ ∃ p, Fits [0,14,28] p 2 ∧ ∀ s, Safe bus [0,14,28] s p) ∧
    (∃ p, Fits [0,14,28] p 3 ∧ ∀ s, Safe bus [0,14,28] s p) := by
  have ok : RangeOK bus := by
    intro i j
    unfold bus
    split <;> try split
    all_goals decide
  have t := packet_separation ok [0,14,28] (i:=0) (j:=14) (k:=28)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine ⟨t.1,t.2,fun i => i/14,?_,(robust_iff ok _ _).mpr ?_⟩
  · intro i hi
    simp at hi
    rcases hi with rfl | rfl | rfl <;> decide
  · intro i hi j hj n _ e
    simp at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega

/-- Concrete instance for the binary dictionary used by the CPU run. -/
def plane7 : Plane (Fin 7) where
  xs := [0,1,2,3,4,5,6]
  unique := by decide
  full := by decide
  add := (· + ·)
  mul := (· * ·)
  sub := (· - ·)
  zero := 0
  one := 1
  ne := by decide
  flat := by decide
  diag := by decide
  cancel := by decide
  translate := by decide
  distrib := by decide
  nz := by decide
  regular := by decide

theorem seven_boundary :
    (∀ A B, Legal 3 A → Legal 3 B → Apart A B → 5 ≤ dist plane7 (code plane7 A) (code plane7 B)) ∧
    (∃ A B w, Legal 3 A ∧ Legal 3 B ∧ Apart A B ∧
      dist plane7 (code plane7 A) (code plane7 B) = 5 ∧
      dist plane7 (code plane7 A) w = 3 ∧ dist plane7 w (code plane7 B) = 2) := by
  have t := affine_union_distance plane7 3 (by decide) (by decide)
  obtain ⟨A,B,w,l,m,n,e,u,v,_⟩ := t.2.2
  exact ⟨t.1,A,B,w,l,m,n,e,u,v⟩

/-- Sign correlations are available to the strongest fixed scheduler. -/
theorem domain_iff {Z : Type} {b : Bank} (ok : RangeOK b) (S : List Nat)
    (s : Z → Phase) (p : Plan) :
    (∀ z, Safe b S (s z) p) ↔
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i j = 4 → (∃ z, s z i ≠ s z j) → p i ≠ p j := by
  constructor
  · rintro h i hi j hj n hit ⟨z,neq⟩ eq
    exact neq ((safe_iff ok _ _ _).mp (h z) i hi j hj n eq hit)
  · intro h z
    apply (safe_iff ok _ _ _).mpr
    intro i hi j hj n e hit
    exact Classical.byContradiction fun ne => h i hi j hj n hit ⟨z,ne⟩ e

def parity (z : Fin 16) : Phase := fun i =>
  let m := z.val &&& (8 + i%8)
  (m.testBit 0 != m.testBit 1) != (m.testBit 2 != m.testBit 3)

/-- Actual held-out triple. The three pair conflicts need not coexist
    for the sign-blind lower bound. The payload never changes a line's ID. -/
theorem public_gap :
    (∀ z, ∃ p, Fits [18,39,43] p 2 ∧ Safe bus [18,39,43] (parity z) p) ∧
    (¬ ∃ p, Fits [18,39,43] p 2 ∧ ∀ z, Safe bus [18,39,43] (parity z) p) ∧
    (∃ p, Fits [18,39,43] p 3 ∧ ∀ z, Safe bus [18,39,43] (parity z) p) := by
  have ok : RangeOK bus := by
    intro i j
    unfold bus
    split <;> try split
    all_goals decide
  refine ⟨fun z => ⟨bySign (parity z),(adaptive_slots ok _ _).2⟩,?_,?_⟩
  · rintro ⟨p,f,t⟩
    have h := (domain_iff ok _ parity p).mp t
    have x := h 39 (by decide) 18 (by decide) (by decide) (by decide) ⟨1,by decide⟩
    have y := h 39 (by decide) 43 (by decide) (by decide) (by decide) ⟨4,by decide⟩
    have w := h 18 (by decide) 43 (by decide) (by decide) (by decide) ⟨1,by decide⟩
    have a := f 18 (by decide)
    have c := f 39 (by decide)
    have d := f 43 (by decide)
    omega
  · refine ⟨fun i => if i = 18 then 0 else if i = 39 then 1 else 2,?_,?_⟩
    · intro i _
      dsimp only
      split <;> try split
      all_goals decide
    apply (domain_iff ok _ parity _).mpr
    intro i hi j hj n _ _
    simp at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> first | contradiction | decide

section Census
variable {T Q : Type} [DecidableEq T]

/-- xs contains the distinct targets with one common visible query.
    A delivered, feasible prediction earns one unit per matching row. -/
def hits (xs : List T) (ok : T → Bool) (guess : Option T) : Nat :=
  (xs.filter (fun t => decide (guess = some t) && ok t)).length

private theorem fiber (xs : List T) (nd : xs.Nodup) (ok : T → Bool) (g : Option T) :
    hits xs ok g ≤ (if xs.any ok then 1 else 0) ∧
    hits xs ok (xs.find? ok) = (if xs.any ok then 1 else 0) := by
  have bound : ∀ guess, hits xs ok guess ≤ 1 := by
    intro guess
    cases guess with
    | none =>
      unfold hits
      rw [List.filter_eq_nil_iff.mpr (by simp)]
      exact Nat.zero_le _
    | some t =>
      unfold hits
      apply List.Nodup.length_le_of_subset
        (List.Nodup.sublist List.filter_sublist nd) (l₂ := [t])
      intro y hy
      simp at hy
      exact List.mem_singleton.mpr hy.2.1.symm
  split
  next yes =>
    refine ⟨bound _, Nat.le_antisymm (bound _) ?_⟩
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr (List.any_eq_true.mp yes))
    have mem := List.mem_of_find?_eq_some ht
    have good := List.find?_some ht
    have hm : t ∈ xs.filter (fun u => decide (xs.find? ok = some u) && ok u) :=
      List.mem_filter.mpr ⟨mem,by simp [ht,good]⟩
    exact List.length_pos_of_mem hm
  next no =>
    have e : ∀ guess, hits xs ok guess = 0 := by
      intro guess
      unfold hits
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro t ht
      have n : ¬ok t = true := fun good => no (List.any_eq_true.mpr ⟨t,ht,good⟩)
      simp [n]
    exact ⟨Nat.le_of_eq (e _), e _⟩

/-- Sharp bound for the relaxed table of arbitrary observation-only choices.
    Its attaining lookup uses targets. Only an independently evaluated solver
    can establish that the same score is attainable within a serving budget. -/
theorem census_ceiling (qs : List Q) (gold : Q → List T) (nd : ∀ q, (gold q).Nodup)
    (ok : Q → T → Bool) (guess : Q → Option T) :
    let score := fun f : Q → Option T => (qs.map fun q => hits (gold q) (ok q) (f q)).sum
    let ceiling := (qs.map fun q => if (gold q).any (ok q) then 1 else 0).sum
    score guess ≤ ceiling ∧ score (fun q => (gold q).find? (ok q)) = ceiling := by
  induction qs with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons]
    have t := fiber (gold q) (nd q) (ok q) (guess q)
    exact ⟨Nat.add_le_add t.1 ih.1, by rw [t.2]; exact congrArg (Nat.add _) ih.2⟩

end Census

end M44
