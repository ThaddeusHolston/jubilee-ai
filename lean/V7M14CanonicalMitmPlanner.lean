import Init

/-!
Exact-depth synthesis over a frozen relation. Edges are (complete state, stable ID)
pairs, never links between skills. An index may generate edges on demand. The
backward iterator must list precisely the converse, including all preimages.
All ranks are ID lists in execution order, even in the backward table.
-/
set_option autoImplicit false
namespace Jubilee.V7.M14

abbrev Word := List Nat
abbrev Next (S : Type) := S → List (S × Nat)
abbrev Table (S : Type) := List (S × Word)
local instance : Min Word := minOfLe

structure Index (S : Type) where
  fwd : Next S
  bwd : Next S
  exactBack : ∀ x y i, (x,i) ∈ bwd y ↔ (y,i) ∈ fwd x

variable {S : Type}

def Walk (f : Next S) (x : S) : Word → S → Prop
  | [], y => x = y
  | i :: w, y => ∃ z, (z,i) ∈ f x ∧ Walk f z w y

theorem walk_append (f : Next S) (x y : S) (p q : Word) :
    Walk f x (p ++ q) y ↔ ∃ z, Walk f x p z ∧ Walk f z q y := by
  induction p generalizing x with
  | nil => simp [Walk]
  | cons i p ih =>
    simp only [List.cons_append, Walk, ih]
    constructor
    · rintro ⟨u,hu,z,hp,hq⟩
      exact ⟨z,⟨u,hu,hp⟩,hq⟩
    · rintro ⟨z,⟨u,hu,hp⟩,hq⟩
      exact ⟨u,hu,z,hp,hq⟩

theorem walk_converse (g : Index S) (x y : S) (w : Word) :
    Walk g.bwd y w.reverse x ↔ Walk g.fwd x w y := by
  induction w generalizing x y with
  | nil => simp [Walk, eq_comm]
  | cons i w ih =>
    simp only [List.reverse_cons, walk_append, ih, Walk, g.exactBack]
    simp [and_comm]

def Legal (f : Next S) (start : S) (goals : List S) (h : Nat) (w : Word) :=
  w.length = h ∧ ∃ t ∈ goals, Walk f start w t

def oriented (back : Bool) (p : Word) := if back then p.reverse else p
def extend (back : Bool) (p : Word) (i : Nat) := if back then i :: p else p ++ [i]

theorem extend_mono (back : Bool) {p q : Word} (e : p.length = q.length)
    (le : p ≤ q) (i : Nat) : extend back p i ≤ extend back q i := by
  cases back
  · exact (List.append_right_le_iff_of_length_eq [i] e).mpr le
  · exact List.cons_le_cons_iff.mpr (.inr ⟨rfl,le⟩)

theorem oriented_extend (back : Bool) (p : Word) (i : Nat) :
    oriented back (extend back p i) = oriented back p ++ [i] := by
  cases back <;> simp [oriented, extend]

def Reach (f : Next S) (back : Bool) (roots : List S) (n : Nat) (y : S) (p : Word) :=
  p.length = n ∧ ∃ x ∈ roots, Walk f x (oriented back p) y

theorem reach_zero (f : Next S) (b : Bool) (xs : List S) (y : S) (p : Word) :
    Reach f b xs 0 y p ↔ y ∈ xs ∧ p = [] := by
  cases p <;> simp [Reach, oriented, Walk]

theorem reach_succ (f : Next S) (b : Bool) (xs : List S) (n : Nat) (y : S) (w : Word) :
    Reach f b xs (n+1) y w ↔
      ∃ z p i, Reach f b xs n z p ∧ (y,i) ∈ f z ∧ extend b p i = w := by
  constructor
  · rintro ⟨hl,x,hx,h⟩
    have len : (oriented b w).length = n+1 := by cases b <;> simp [oriented, hl]
    obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp
      (show ((oriented b w).drop n).length = 1 by simp [len])
    let q := (oriented b w).take n
    have eq : q ++ [i] = oriented b w := by rw [← hi]; exact List.take_append_drop ..
    have lq : q.length = n := by simp [q, len]
    rw [← eq, walk_append] at h
    obtain ⟨z,hz,hy⟩ := h
    have last : (y,i) ∈ f z := by simpa [Walk] using hy
    refine ⟨z,oriented b q,i,⟨?_,x,hx,?_⟩,last,?_⟩
    · cases b <;> simp [oriented,lq]
    · cases b <;> simpa [oriented] using hz
    · cases b
      · exact eq
      · simpa [extend, oriented] using congrArg List.reverse eq
  · rintro ⟨z,p,i,⟨hl,x,hx,h⟩,hy,rfl⟩
    refine ⟨by cases b <;> simp [extend, hl],x,hx,?_⟩
    rw [oriented_extend, walk_append]
    exact ⟨z,h, y,hy,rfl⟩

/- One row per complete state. The default word in the implementation is
   unreachable for keys in the input projection, by best_at_spec. -/
section Ranked
variable [DecidableEq S]

def keys : List S → List S
  | [] => []
  | x :: xs =>
    let rest := keys xs
    if x ∈ rest then rest else x :: rest

theorem mem_keys (x : S) (xs : List S) : x ∈ keys xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [keys]
  | cons a xs ih =>
    simp only [keys, List.mem_cons]
    split <;> grind

theorem keys_nodup (xs : List S) : (keys xs).Nodup := by
  induction xs with
  | nil => simp [keys]
  | cons a xs ih =>
    simp only [keys]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem keys_bound (xs : List S) : (keys xs).length ≤ xs.length :=
  (keys_nodup xs).length_le_of_subset (fun {x} hx => (mem_keys x xs).mp hx)

def wordsAt (a : Table S) (x : S) : List Word :=
  (a.filter fun r => decide (r.1 = x)).map Prod.snd

def bestAt (a : Table S) (x : S) := (wordsAt a x).min?.getD []
def compact (a : Table S) : Table S :=
  (keys (a.map Prod.fst)).map fun x => (x,bestAt a x)

theorem mem_words_at (a : Table S) (x : S) (p : Word) :
    p ∈ wordsAt a x ↔ (x,p) ∈ a := by
  simp only [wordsAt, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨y,q⟩,⟨h,rfl⟩,rfl⟩
    exact h
  · intro h
    exact ⟨(x,p),⟨h,rfl⟩,rfl⟩

theorem best_at_spec (a : Table S) (x : S) (hx : x ∈ a.map Prod.fst) :
    (x,bestAt a x) ∈ a ∧ ∀ p, (x,p) ∈ a → bestAt a x ≤ p := by
  obtain ⟨⟨y,p⟩,hp,rfl⟩ := List.mem_map.mp hx
  have hit := (mem_words_at a y p).mpr hp
  cases hm : (wordsAt a y).min? with
  | none => simp [List.min?_eq_none_iff.mp hm] at hit
  | some m =>
    have spec := List.min?_eq_some_iff.mp hm
    have e : bestAt a y = m := by simp [bestAt,hm]
    change (y,bestAt a y) ∈ a ∧ ∀ q, (y,q) ∈ a → bestAt a y ≤ q
    rw [e]
    exact ⟨(mem_words_at ..).mp spec.1,fun q h => spec.2 q ((mem_words_at ..).mpr h)⟩

theorem compact_sound (a : Table S) : compact a ⊆ a := by
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  exact (best_at_spec a x ((mem_keys ..).mp hx)).1

theorem compact_dominates (a : Table S) (x : S) (p : Word) (h : (x,p) ∈ a) :
    ∃ q, (x,q) ∈ compact a ∧ q ≤ p := by
  have hx : x ∈ a.map Prod.fst := List.mem_map.mpr ⟨(x,p),h,rfl⟩
  exact ⟨_, List.mem_map.mpr ⟨x,(mem_keys ..).mpr hx,rfl⟩,(best_at_spec a x hx).2 p h⟩

theorem compact_keys (a : Table S) :
    (compact a).map Prod.fst = keys (a.map Prod.fst) := by simp [compact, Function.comp_def]

def expand (f : Next S) (b : Bool) (a : Table S) : Table S :=
  a.flatMap fun r => (f r.1).map fun e => (e.1,extend b r.2 e.2)

def front (f : Next S) (b : Bool) (xs : List S) : Nat → Table S
  | 0 => compact (xs.map fun x => (x,[]))
  | n+1 => compact (expand f b (front f b xs n))

omit [DecidableEq S] in
theorem mem_expand (f : Next S) (b : Bool) (a : Table S) (y : S) (w : Word) :
    (y,w) ∈ expand f b a ↔
      ∃ z p i, (z,p) ∈ a ∧ (y,i) ∈ f z ∧ extend b p i = w := by
  simp only [expand,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨z,p⟩,hp,⟨u,i⟩,hi,e⟩
    cases e
    exact ⟨z,p,i,hp,hi,rfl⟩
  · rintro ⟨z,p,i,hp,hi,rfl⟩
    exact ⟨(z,p),hp,(y,i),hi,rfl⟩

theorem front_unique (f : Next S) (b : Bool) (xs : List S) (n : Nat) :
    ((front f b xs n).map Prod.fst).Nodup := by
  cases n <;> rw [front, compact_keys] <;> exact keys_nodup _

theorem front_sound (f : Next S) (b : Bool) (xs : List S) (n : Nat) (y : S) (p : Word)
    (h : (y,p) ∈ front f b xs n) : Reach f b xs n y p := by
  induction n generalizing y p with
  | zero =>
    rw [front] at h
    obtain ⟨z,hz,e⟩ := List.mem_map.mp (compact_sound _ h)
    cases e
    exact (reach_zero ..).mpr ⟨hz,rfl⟩
  | succ n ih =>
    rw [front] at h
    obtain ⟨z,q,i,hq,he,rfl⟩ := (mem_expand ..).mp (compact_sound _ h)
    exact (reach_succ ..).mpr ⟨z,q,i,ih z q hq,he,rfl⟩

theorem front_dominates (f : Next S) (b : Bool) (xs : List S) (n : Nat) (y : S) (p : Word)
    (h : Reach f b xs n y p) : ∃ q, (y,q) ∈ front f b xs n ∧ q ≤ p := by
  induction n generalizing y p with
  | zero =>
    obtain ⟨hy,rfl⟩ := (reach_zero ..).mp h
    rw [front]
    exact compact_dominates _ _ _ (List.mem_map.mpr ⟨y,hy,rfl⟩)
  | succ n ih =>
    obtain ⟨z,q,i,hq,he,rfl⟩ := (reach_succ ..).mp h
    obtain ⟨r,hr,le⟩ := ih z q hq
    have len := (front_sound _ _ _ _ _ _ hr).1.trans hq.1.symm
    have ha := (mem_expand f b (front f b xs n) y (extend b r i)).mpr ⟨z,r,i,hr,he,rfl⟩
    obtain ⟨w,hw,hw'⟩ := compact_dominates _ _ _ ha
    exact ⟨w,hw,List.le_trans hw' (extend_mono b len le i)⟩
end Ranked

/- Splitting and joining. Goals can be an arbitrary finite terminal set. -/
theorem legal_split (g : Index S) (s : S) (ts : List S) (l r : Nat) (w : Word) :
    Legal g.fwd s ts (l+r) w ↔ ∃ m p q,
      Reach g.fwd false [s] l m p ∧ Reach g.bwd true ts r m q ∧ p ++ q = w := by
  simp only [Reach, oriented, Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
    exists_eq_left, walk_converse]
  constructor
  · rintro ⟨len,t,ht,h⟩
    have h' : Walk g.fwd s (w.take l ++ w.drop l) t := by simpa using h
    obtain ⟨m,hp,hq⟩ := (walk_append ..).mp h'
    exact ⟨m,w.take l,w.drop l,⟨by simp [len],hp⟩,⟨by simp [len],t,ht,hq⟩,
      List.take_append_drop ..⟩
  · rintro ⟨m,p,q,⟨lp,hp⟩,⟨lq,t,ht,hq⟩,rfl⟩
    exact ⟨by simp [lp,lq],t,ht,(walk_append ..).mpr ⟨m,hp,hq⟩⟩

section Meet
variable [DecidableEq S]

def joinWords (a c : Table S) : List Word :=
  a.flatMap fun e => (wordsAt c e.1).map fun q => e.2 ++ q

theorem mem_join (a c : Table S) (w : Word) :
    w ∈ joinWords a c ↔ ∃ m p q, (m,p) ∈ a ∧ (m,q) ∈ c ∧ p ++ q = w := by
  simp only [joinWords, List.mem_flatMap, List.mem_map, mem_words_at]
  constructor
  · rintro ⟨⟨m,p⟩,hp,q,hq,e⟩
    exact ⟨m,p,q,hp,hq,e⟩
  · rintro ⟨m,p,q,hp,hq,e⟩
    exact ⟨(m,p),hp,q,hq,e⟩

def candidates (g : Index S) (s : S) (ts : List S) (l r : Nat) :=
  joinWords (front g.fwd false [s] l) (front g.bwd true ts r)

def rankedMeet (g : Index S) (s : S) (ts : List S) (l r : Nat) :=
  (candidates g s ts l r).min?

theorem meet_sound (g : Index S) (s : S) (ts : List S) (l r : Nat) (w : Word)
    (h : w ∈ candidates g s ts l r) : Legal g.fwd s ts (l+r) w := by
  obtain ⟨m,p,q,hp,hq,e⟩ := (mem_join ..).mp h
  exact (legal_split ..).mpr ⟨m,p,q,front_sound _ _ _ _ _ _ hp,
    front_sound _ _ _ _ _ _ hq,e⟩

theorem meet_dominates (g : Index S) (s : S) (ts : List S) (l r : Nat) (w : Word)
    (h : Legal g.fwd s ts (l+r) w) : ∃ v ∈ candidates g s ts l r, v ≤ w := by
  obtain ⟨m,p,q,hp,hq,rfl⟩ := (legal_split ..).mp h
  obtain ⟨u,hu,up⟩ := front_dominates _ _ _ _ _ _ hp
  obtain ⟨v,hv,vq⟩ := front_dominates _ _ _ _ _ _ hq
  have eq := (front_sound _ _ _ _ _ _ hu).1.trans hp.1.symm
  refine ⟨u ++ v,(mem_join ..).mpr ⟨m,u,v,hu,hv,rfl⟩,?_⟩
  exact List.le_trans ((List.append_right_le_iff_of_length_eq v eq).mpr up)
    (List.append_left_le vq)

theorem ranked_meet_spec (g : Index S) (s : S) (ts : List S) (l r : Nat) (w : Word) :
    rankedMeet g s ts l r = some w ↔
      Legal g.fwd s ts (l+r) w ∧ ∀ v, Legal g.fwd s ts (l+r) v → w ≤ v := by
  rw [rankedMeet, List.min?_eq_some_iff]
  constructor
  · rintro ⟨hw,hmin⟩
    refine ⟨meet_sound _ _ _ _ _ _ hw,?_⟩
    intro v hv
    obtain ⟨u,hu,le⟩ := meet_dominates _ _ _ _ _ _ hv
    exact List.le_trans (hmin u hu) le
  · rintro ⟨hw,hmin⟩
    have lower : ∀ v ∈ candidates g s ts l r, w ≤ v :=
      fun v hv => hmin v (meet_sound _ _ _ _ _ _ hv)
    obtain ⟨v,hv,le⟩ := meet_dominates _ _ _ _ _ _ hw
    exact ⟨(List.le_antisymm le (lower v hv)) ▸ hv,lower⟩

theorem ranked_meet_miss (g : Index S) (s : S) (ts : List S) (l r : Nat) :
    rankedMeet g s ts l r = none ↔ ¬ ∃ w, Legal g.fwd s ts (l+r) w := by
  rw [rankedMeet,List.min?_eq_none_iff,List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro miss ⟨w,hw⟩
    obtain ⟨v,hv,_⟩ := meet_dominates _ _ _ _ _ _ hw
    exact miss v hv
  · exact fun h w hw => h ⟨w,meet_sound _ _ _ _ _ _ hw⟩

/-- Independent specification. Exhaust the forward language with no quotient. -/
def enumerate (f : Next S) (ts : List S) : Nat → S → List Word
  | 0, x => if x ∈ ts then [[]] else []
  | n+1, x => (f x).flatMap fun e => (enumerate f ts n e.1).map (e.2 :: ·)

def minLegal (f : Next S) (s : S) (ts : List S) (h : Nat) := (enumerate f ts h s).min?

theorem mem_enumerate (f : Next S) (ts : List S) (n : Nat) (x : S) (w : Word) :
    w ∈ enumerate f ts n x ↔ Legal f x ts n w := by
  induction n generalizing x w with
  | zero => cases w <;> by_cases hx : x ∈ ts <;> simp [enumerate,Legal,Walk,hx]
  | succ n ih =>
    simp only [enumerate, List.mem_flatMap, List.mem_map, ih]
    constructor
    · rintro ⟨⟨y,i⟩,he,p,⟨len,t,ht,h⟩,rfl⟩
      exact ⟨by simp [len],t,ht,y,he,h⟩
    · rintro ⟨len,t,ht,h⟩
      cases w with
      | nil => simp at len
      | cons i p =>
        obtain ⟨y,he,hp⟩ := h
        exact ⟨(y,i),he,p,⟨by simpa using len,t,ht,hp⟩,rfl⟩

theorem ranked_meet_eq_min_legal (g : Index S) (s : S) (ts : List S) (l r : Nat) :
    rankedMeet g s ts l r = minLegal g.fwd s ts (l+r) := by
  apply Option.ext
  intro w
  simp only [ranked_meet_spec,minLegal,List.min?_eq_some_iff,mem_enumerate]

theorem split_invariant (g : Index S) (s : S) (ts : List S) {l r a c : Nat}
    (e : l+r = a+c) : rankedMeet g s ts l r = rankedMeet g s ts a c := by
  rw [ranked_meet_eq_min_legal,ranked_meet_eq_min_legal,e]

def plan (g : Index S) (s : S) (ts : List S) (h : Nat) :=
  rankedMeet g s ts (h/2) ((h+1)/2)

theorem plan_spec (g : Index S) (s : S) (ts : List S) (h : Nat) :
    plan g s ts h = minLegal g.fwd s ts h := by
  rw [plan, ranked_meet_eq_min_legal, show h/2+(h+1)/2 = h by omega]

/-- An enrollment row has only a stable identity and semantic endpoints. -/
structure Fact (S : Type) where
  uid : Nat
  src : S
  dst : S
  deriving DecidableEq

def outgoing (bank : List (Fact S)) (x : S) : List (S × Nat) :=
  (bank.filter fun a => decide (a.src = x)).map fun a => (a.dst,a.uid)

def incoming (bank : List (Fact S)) (y : S) : List (S × Nat) :=
  (bank.filter fun a => decide (a.dst = y)).map fun a => (a.src,a.uid)

theorem outgoing_iff (bank : List (Fact S)) (x y : S) (i : Nat) :
    (y,i) ∈ outgoing bank x ↔ Fact.mk i x y ∈ bank := by
  simp only [outgoing,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨j,u,v⟩,⟨h,rfl⟩,rfl,rfl⟩
    exact h
  · intro h
    exact ⟨⟨i,x,y⟩,⟨h,rfl⟩,rfl,rfl⟩

def index (bank : List (Fact S)) : Index S where
  fwd := outgoing bank
  bwd := incoming bank
  exactBack x y i := by
    rw [outgoing_iff]
    simp only [incoming,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨j,u,v⟩,⟨h,rfl⟩,rfl,rfl⟩
      exact h
    · intro h
      exact ⟨⟨i,x,y⟩,⟨h,rfl⟩,rfl,rfl⟩

omit [DecidableEq S] in
theorem walk_congr {a c : Next S} (same : ∀ x y i, (y,i) ∈ a x ↔ (y,i) ∈ c x)
    (s t : S) (w : Word) : Walk a s w t ↔ Walk c s w t := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih => simp only [Walk, same, ih]

theorem meet_perm {a c : List (Fact S)} (perm : a.Perm c) (s : S) (ts : List S)
    (l r : Nat) : rankedMeet (index a) s ts l r = rankedMeet (index c) s ts l r := by
  have same : ∀ x y i, (y,i) ∈ (index a).fwd x ↔ (y,i) ∈ (index c).fwd x := by
    intro x y i
    simp only [index,outgoing_iff,perm.mem_iff]
  apply Option.ext
  intro w
  simp only [ranked_meet_spec, Legal, walk_congr same]

theorem mitm_plan_perm_invariant {a c : List (Fact S)} (perm : a.Perm c) (s : S)
    (ts : List S) (h : Nat) : plan (index a) s ts h = plan (index c) s ts h :=
  meet_perm perm s ts _ _

def cut (i : Nat) (bank : List (Fact S)) := bank.filter fun a => decide (a.uid ≠ i)

theorem hot_eq_cold (a c : List (Fact S)) (e : Fact S)
    (fresh : ∀ f ∈ a ++ c, f.uid ≠ e.uid) (s : S) (ts : List S) (h : Nat) :
    cut e.uid (a ++ e :: c) = a ++ c ∧
    plan (index (cut e.uid (a ++ e :: c))) s ts h = plan (index (a ++ c)) s ts h := by
  have eq : cut e.uid (a ++ e :: c) = a ++ c := by
    have keep : cut e.uid (a ++ c) = a ++ c :=
      List.filter_eq_self.mpr fun f hf => decide_eq_true (fresh f hf)
    simpa [cut,List.filter_append] using keep
  exact ⟨eq, by rw [eq]⟩
end Meet

/- Query-directed case. Each lookup in a frozen functional index returns
   exactly one optional value. The decision tree can query arbitrary keys
   adaptively. Cost includes the failed lookup on an early stop. -/
abbrev Lookup := Nat → Nat → Option Nat

def chase (f : Lookup) (x : Nat) : Word → Option Nat
  | [] => some x
  | i :: q => (f x i).bind fun y => chase f y q

inductive Machine where
  | done (outcome : Option Nat)
  | ask (x i : Nat) (next : Option Nat → Machine)

def result (f : Lookup) : Machine → Option Nat
  | .done a => a
  | .ask x i next => result f (next (f x i))

/-- One entry per probe, recording its source state. -/
def trace (f : Lookup) : Machine → List Nat
  | .done _ => []
  | .ask x i next => x :: trace f (next (f x i))

def directed (x : Nat) : Word → Machine
  | [] => .done (some x)
  | i :: q => .ask x i fun
      | none => .done none
      | some y => directed y q

def Solves (x : Nat) (q : Word) (a : Machine) := ∀ f, result f a = chase f x q

theorem directed_correct (x : Nat) (q : Word) : Solves x q (directed x q) := by
  intro f
  induction q generalizing x with
  | nil => rfl
  | cons i q ih =>
    rw [directed,result,chase]
    cases f x i with
    | none => rfl
    | some y => exact ih y

theorem directed_cost (x : Nat) (q : Word) (f : Lookup) :
    (trace f (directed x q)).length ≤ q.length ∧
    (chase f x q ≠ none → (trace f (directed x q)).length = q.length) := by
  induction q generalizing x with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | cons i q ih =>
    rw [directed,trace,List.length_cons,List.length_cons,chase]
    cases f x i with
    | none => exact ⟨Nat.succ_le_succ (Nat.zero_le _),fun h => absurd rfl h⟩
    | some y => exact ⟨Nat.succ_le_succ (ih y).1,fun h => congrArg Nat.succ ((ih y).2 h)⟩

def full : Lookup := fun x _ => some (x+1)
def missing (j : Nat) : Lookup := fun x i => if x = j then none else full x i

theorem chase_full (x : Nat) (q : Word) : chase full x q = some (x+q.length) := by
  induction q generalizing x with
  | nil => rfl
  | cons i q ih =>
    change chase full (x+1) q = _
    rw [ih,List.length_cons,Nat.add_right_comm,Nat.add_assoc]

theorem chase_missing (x j : Nat) (q : Word) (lo : x ≤ j) (hi : j < x+q.length) :
    chase (missing j) x q = none := by
  induction q generalizing x with
  | nil => simp at hi; omega
  | cons i q ih =>
    rw [chase]
    by_cases e : x = j
    · simp [missing,e]
    · rw [show missing j x i = some (x+1) by simp [missing,e,full]]
      rw [List.length_cons] at hi
      exact ih (x+1) (by omega) (by omega)

theorem unseen_probe (a : Machine) (j : Nat) (h : j ∉ trace full a) :
    result (missing j) a = result full a := by
  induction a with
  | done => rfl
  | ask x i next ih =>
    rw [trace,List.mem_cons,not_or] at h
    rw [result,result,show missing j x i = full x i by simp [missing,Ne.symm h.1]]
    exact ih _ h.2

theorem chain_lower (q : Word) (a : Machine) (ok : Solves 0 q a) :
    q.length ≤ (trace full a).length := by
  have sub : List.range q.length ⊆ trace full a := by
    intro j hj
    by_cases h : j ∈ trace full a
    · exact h
    · have bad := unseen_probe a j h
      rw [ok,ok,chase_full,chase_missing _ _ _ (Nat.zero_le j)
        (by simpa using List.mem_range.mp hj)] at bad
      contradiction
  simpa using List.nodup_range.length_le_of_subset sub

/-- Exact worst-case point-probe complexity for every given relation list. -/
theorem query_directed_chain_exact_h_probes (q : Word) :
    (Solves 0 q (directed 0 q) ∧
      (∀ f, (trace f (directed 0 q)).length ≤ q.length) ∧
      (trace full (directed 0 q)).length = q.length) ∧
    ∀ a, Solves 0 q a → q.length ≤ (trace full a).length := by
  exact ⟨⟨directed_correct _ _,fun f => (directed_cost _ _ f).1,
    (directed_cost _ _ _).2 (by simp [chase_full])⟩,chain_lower q⟩

/- Bounds count stored states at an exact depth, after compression. -/
theorem expand_bound (f : Next S) (b : Bool) (a : Table S) (d : Nat)
    (degree : ∀ x, (f x).length ≤ d) :
    (expand f b a).length ≤ a.length * d := by
  unfold expand
  induction a with
  | nil => simp
  | cons r a ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,Nat.add_comm _ d]
    exact Nat.add_le_add (degree _) ih

theorem compact_bound [DecidableEq S] (a : Table S) : (compact a).length ≤ a.length := by
  rw [← List.length_map (f := Prod.fst),compact_keys]
  simpa using keys_bound (a.map Prod.fst)

theorem frontier_upper [DecidableEq S] (f : Next S) (b : Bool) (xs : List S) (h d : Nat)
    (degree : ∀ x, (f x).length ≤ d) :
    (front f b xs h).length ≤ xs.length * d^h := by
  induction h with
  | zero =>
    rw [front]
    exact Nat.le_trans (compact_bound _) (by simp)
  | succ n ih =>
    rw [front,Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.le_trans (compact_bound _) (Nat.le_trans (expand_bound _ _ _ _ degree)
      (Nat.mul_le_mul_right _ ih))

def splitWidth [DecidableEq S] (g : Index S) (s t : S) (l r : Nat) :=
  (front g.fwd false [s] l).length + (front g.bwd true [t] r).length

theorem split_upper [DecidableEq S] (g : Index S) (s t : S) (l r d : Nat)
    (forward : ∀ x, (g.fwd x).length ≤ d) (backward : ∀ x, (g.bwd x).length ≤ d) :
    splitWidth g s t l r ≤ d^l + d^r := by
  simpa [splitWidth] using Nat.add_le_add (frontier_upper _ false [s] l d forward)
    (frontier_upper _ true [t] r d backward)

theorem balanced_minimax_exponent (l r : Nat) :
    max ((l+r)/2) ((l+r+1)/2) = (l+r+1)/2 ∧ (l+r+1)/2 ≤ max l r := by omega

theorem balanced_upper [DecidableEq S] (g : Index S) (s t : S) (h d : Nat)
    (hd : 0 < d) (f : ∀ x, (g.fwd x).length ≤ d) (b : ∀ x, (g.bwd x).length ≤ d) :
    splitWidth g s t (h/2) ((h+1)/2) ≤ 2*d^((h+1)/2) := by
  rw [Nat.two_mul]
  exact Nat.le_trans (split_upper _ _ _ _ _ _ f b)
    (Nat.add_le_add (Nat.pow_le_pow_right hd (by omega)) (Nat.le_refl _))

theorem keys_fixed [DecidableEq S] (xs : List S) (h : xs.Nodup) : keys xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    simp [keys,ih tail,fresh]

theorem front_step_keys [DecidableEq S] (f : Next S) (b : Bool) (xs : List S) (n : Nat) :
    (front f b xs (n+1)).map Prod.fst =
    keys (((front f b xs n).map Prod.fst).flatMap fun x => (f x).map Prod.fst) := by
  simp only [front,compact_keys,expand,List.map_flatMap,List.flatMap_map,List.map_map,
    Function.comp_def]

/- One index with two components. The first grows forward, the second
   grows backward. Every state encodes its whole branch. -/
abbrev Vertex := Bool × Word

def children (d : Nat) (x : Vertex) : List Vertex :=
  (List.range d).map fun i => (x.1,i :: x.2)

def down (d : Nat) (x : Vertex) : List (Vertex × Nat) :=
  (List.range d).map fun i => ((x.1,i :: x.2),i)

def up (d : Nat) (x : Vertex) : List (Vertex × Nat) :=
  match x.2 with
  | [] => []
  | i :: p => if i < d then [((x.1,p),i)] else []

def branches (d : Nat) (side : Bool) (x : Vertex) :=
  if x.1 = side then down d x else up d x

theorem down_iff (d i : Nat) (x y : Vertex) :
    (y,i) ∈ down d x ↔ i < d ∧ y = (x.1,i :: x.2) := by
  simp [down,eq_comm]

theorem up_iff (d i : Nat) (x y : Vertex) :
    (x,i) ∈ up d y ↔ (y,i) ∈ down d x := by
  rw [down_iff]
  obtain ⟨s,p⟩ := x
  obtain ⟨t,q⟩ := y
  cases q with
  | nil => simp [up]
  | cons j q =>
    by_cases h : j < d <;> simp [up,h] <;> grind

def twoTrees (d : Nat) : Index Vertex where
  fwd := branches d false
  bwd := branches d true
  exactBack x y i := by
    obtain ⟨s,p⟩ := x
    obtain ⟨t,q⟩ := y
    cases s <;> cases t <;> simp [branches,up_iff,down_iff]

theorem branches_degree (d : Nat) (side : Bool) (x : Vertex) :
    (branches d side x).length ≤ d := by
  unfold branches
  split
  · simp [down]
  · unfold up
    split
    · exact Nat.zero_le _
    · split <;> simp <;> omega

def layer (d : Nat) (b : Bool) : Nat → List Vertex
  | 0 => [(b,[])]
  | n+1 => (layer d b n).flatMap (children d)

theorem children_disjoint (d : Nat) (xs : List Vertex) (h : xs.Nodup) :
    (xs.flatMap (children d)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_,ih tail,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne e => ne (List.cons.inj (Prod.mk.inj e).2).1)
        List.nodup_range
    · intro a ha c hc e
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
      have eq : x = y := Prod.ext (Prod.mk.inj e).1 (List.cons.inj (Prod.mk.inj e).2).2
      exact fresh (eq.symm ▸ hy)

theorem layer_nodup (d : Nat) (b : Bool) (n : Nat) : (layer d b n).Nodup := by
  induction n with
  | zero => simp [layer]
  | succ n ih => exact children_disjoint _ _ ih

theorem layer_side (d : Nat) (b : Bool) (n : Nat) : ∀ x ∈ layer d b n, x.1 = b := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    intro x hx
    obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ih y hy

theorem layer_card (d : Nat) (b : Bool) (n : Nat) : (layer d b n).length = d^n := by
  have arity : ∀ xs : List Vertex, (xs.flatMap (children d)).length = xs.length * d := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp [children,Nat.add_comm]
  induction n with
  | zero => simp [layer]
  | succ n ih => rw [layer,arity,ih,Nat.pow_succ]

theorem tree_front_keys (d : Nat) (b : Bool) (n : Nat) :
    (front (branches d b) b [(b,[])] n).map Prod.fst = layer d b n := by
  induction n with
  | zero => simp [front,compact_keys,keys,layer]
  | succ n ih =>
    rw [front_step_keys,ih]
    have eq : ((layer d b n).flatMap fun x => (branches d b x).map Prod.fst) =
        layer d b (n+1) := by
      rw [layer,List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro x hx
      simp [branches,layer_side d b n x hx,down,children,Function.comp_def]
    rw [eq,keys_fixed _ (layer_nodup ..)]

/-- Attainment on actual compressed states, including zero depth and zero degree. -/
theorem open_goal_frontier_law_d_pow_h (d h : Nat) (b : Bool) :
    (front (branches d b) b [(b,[])] h).length = d^h := by
  rw [← List.length_map (f := Prod.fst),tree_front_keys,layer_card]

theorem split_attained (d l r : Nat) :
    splitWidth (twoTrees d) (false,[]) (true,[]) l r = d^l + d^r := by
  simp only [splitWidth,twoTrees,open_goal_frontier_law_d_pow_h]

/-- Even for binary branching the balanced width exceeds any constant
    times H*d on some horizon. -/
theorem no_linear_frontier (c : Nat) : ∃ h,
    c * h * 2 < splitWidth (twoTrees 2) (false,[]) (true,[]) (h/2) ((h+1)/2) := by
  let m := 8*c+1
  refine ⟨4*m,?_⟩
  rw [split_attained,show 4*m/2 = m+m by omega,Nat.pow_add]
  have lt : m < 2^m := Nat.lt_two_pow_self
  have step := Nat.mul_lt_mul_of_pos_right (show 8*c < 2^m by omega)
    (show m > 0 by omega)
  have le := Nat.mul_le_mul_left (2^m) (Nat.le_of_lt lt)
  have eq : c * (4*m) * 2 = 8*c*m := by
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, ← Nat.mul_assoc, Nat.mul_comm c 4, ← Nat.mul_assoc]
  rw [eq]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le step le) (Nat.le_add_right _ _)

theorem balanced_optimal (d l r : Nat) (hd : 0 < d) :
    d^((l+r)/2) + d^((l+r+1)/2) ≤ d^l + d^r := by
  have endpoint (n : Nat) : d^(n/2) + d^((n+1)/2) ≤ 1 + d^n := by
    have aux (a b : Nat) (ha : 0 < a) (hb : 0 < b) : a+b ≤ 1+a*b := by
      cases a with
      | zero => contradiction
      | succ a =>
        rw [Nat.succ_mul]
        have := Nat.mul_le_mul_left a hb
        rw [Nat.mul_one] at this
        omega
    have h := aux _ _ (Nat.pow_pos (n := n/2) hd) (Nat.pow_pos (n := (n+1)/2) hd)
    rwa [← Nat.pow_add,show n/2+(n+1)/2 = n by omega] at h
  induction l generalizing r with
  | zero => simpa using endpoint r
  | succ l ih =>
    cases r with
    | zero => simpa [Nat.add_comm 1] using endpoint (l+1)
    | succ r =>
      rw [show (l+1+(r+1))/2 = (l+r)/2+1 by omega,
        show (l+1+(r+1)+1)/2 = (l+r+1)/2+1 by omega,
        Nat.pow_succ, Nat.pow_succ d ((l+r+1)/2), Nat.pow_succ d l, Nat.pow_succ d r,
        ← Nat.add_mul,← Nat.add_mul]
      exact Nat.mul_le_mul_right d (ih r)

/- Concrete independent facts. There are two ways into 30, and two
   distinct terminals with the requested result type. -/
def diamond : List (Fact Nat) :=
  [⟨9,10,20⟩,⟨3,10,21⟩,⟨8,20,30⟩,⟨15,21,30⟩,⟨7,30,41⟩,⟨1,30,40⟩]

theorem witness_diamond :
    front (index diamond).fwd false [10] 2 = [(30,[3,15])] ∧
    front (index diamond).bwd true [41,40] 1 = [(30,[1])] ∧
    rankedMeet (index diamond) 10 [41,40] 2 1 = some [3,15,1] ∧
    plan (index diamond.reverse) 10 [40,41] 3 = some [3,15,1] := by decide

theorem witness_survivor :
    plan (index (cut 3 diamond)) 10 [41,40] 3 = some [9,8,1] ∧
    plan (index (cut 1 diamond)) 10 [41,40] 3 = some [3,15,7] ∧
    plan (index (cut 9 (cut 3 diamond))) 10 [41,40] 3 = none := by decide

theorem witness_chain_and_cut :
    trace full (directed 4 [7,3,7]) = [4,5,6] ∧
    result full (directed 4 [7,3,7]) = some 7 ∧
    trace (missing 5) (directed 4 [7,3,7]) = [4,5] ∧
    result (missing 5) (directed 4 [7,3,7]) = none := by decide

theorem counter_first_arrival :
    (enumerate (index diamond).fwd [41,40] 3 10).head? = some [9,8,7] ∧
    (enumerate (index diamond.reverse).fwd [41,40] 3 10).head? = some [3,15,1] ∧
    plan (index diamond) 10 [41,40] 3 = some [3,15,1] := by decide

theorem counter_coarse_meet :
    let g := index ([⟨2,10,21⟩,⟨4,22,30⟩] : List (Fact Nat))
    front g.fwd false [10] 1 = [(21,[2])] ∧ front g.bwd true [30] 1 = [(22,[4])] ∧
    21/10 = 22/10 ∧ (21 : Nat) ≠ 22 ∧ plan g 10 [30] 2 = none := by decide

theorem counter_merging :
    let f : Next Nat := fun _ => [(0,0),(1,1)]
    (∀ x, (f x).length = 2) ∧ (front f false [0] 2).length = 2 ∧
    (front f false [0] 2).length < 2^2 := by
  exact ⟨fun _ => rfl, by decide, by decide⟩

end Jubilee.V7.M14
