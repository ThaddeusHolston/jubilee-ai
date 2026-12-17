import Init

/- V4-M19. A block is a common input to both runs. The edit has
   already happened when a pair satisfies P. No alphabet enumeration
   is needed for the mathematical results. -/
namespace Healing

variable {S A O : Type}

def run (f : S → A → S) (x : S) (w : List A) := w.foldl f x

theorem run_append (f : S → A → S) (x : S) (u v : List A) :
    run f x (u ++ v) = run f (run f x u) v := List.foldl_append

def walk (f : S → A → S) (p : S × S) (w : List A) :=
  (run f p.1 w, run f p.2 w)

theorem walk_append (f : S → A → S) (p : S × S) (u v : List A) :
    walk f p (u ++ v) = walk f (walk f p u) v := by
  simp only [walk, run_append]

def Away (o : S → O) (p : S × S) := o p.1 ≠ o p.2

def Stable (f : S → A → S) (o : S → O) :=
  ∀ x y, o x = o y → ∀ a, o (f x a) = o (f y a)

-- K_d compares every sufficiently long suffix, including length d.
def K (f : S → A → S) (o : S → O) (d : Nat) (x y : S) :=
  ∀ w : List A, d ≤ w.length → o (run f x w) = o (run f y w)

def Heals (f : S → A → S) (o : S → O) (P : S × S → Prop) (d : Nat) :=
  ∀ p, P p → K f o d p.1 p.2

def Bounded (f : S → A → S) (o : S → O) (P : S × S → Prop) :=
  ∃ d, Heals f o P d

-- A path labeled w ending apart counts the initial vertex too.
def PathSize (f : S → A → S) (o : S → O) (P : S × S → Prop) (n : Nat) :=
  ∃ p w, P p ∧ Away o (walk f p w) ∧ n = w.length + 1

def Longest (f : S → A → S) (o : S → O) (P : S × S → Prop) (d : Nat) :=
  (d = 0 ∨ PathSize f o P d) ∧ ∀ n, PathSize f o P n → n ≤ d

-- A reachable closed walk of positive length, with its labels.
def Loop (f : S → A → S) (o : S → O) (p : S × S) :=
  ∃ u v : List A, v ≠ [] ∧ Away o (walk f p u) ∧
    walk f (walk f p u) v = walk f p u

def Cycle (f : S → A → S) (o : S → O) (P : S × S → Prop) :=
  ∃ p, P p ∧ Loop f o p

variable {f : S → A → S} {o : S → O} {P : S × S → Prop}

theorem stable_run (hs : Stable f o) (x y : S) (h : o x = o y) (w : List A) :
    o (run f x w) = o (run f y w) := by
  induction w generalizing x y with
  | nil => exact h
  | cons a w ih => exact ih _ _ (hs x y h a)

theorem apart_prefix (hs : Stable f o) (p : S × S) (u v : List A)
    (h : Away o (walk f p (u ++ v))) : Away o (walk f p u) := by
  rw [walk_append] at h
  exact fun e => h (stable_run hs _ _ e v)

def copies (v : List A) : Nat → List A
  | 0 => []
  | n + 1 => copies v n ++ v

theorem pump (q : S × S) (v : List A) (hv : v ≠ []) (e : walk f q v = q)
    (n : Nat) : walk f q (copies v n) = q ∧ n ≤ (copies v n).length := by
  induction n with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ n ih =>
    rw [copies, walk_append, ih.1, e, List.length_append]
    exact ⟨rfl, Nat.add_le_add ih.2 (List.length_pos_iff.mpr hv)⟩

theorem cycle_unbounded (hc : Cycle f o P) : ¬ Bounded f o P := by
  obtain ⟨p, hp, u, v, hv, ha, e⟩ := hc
  rintro ⟨d, hd⟩
  obtain ⟨he, hl⟩ := pump _ v hv e d
  have len : d ≤ (u ++ copies v d).length := by rw [List.length_append]; omega
  have bad : ¬ Away o (walk f p (u ++ copies v d)) :=
    fun h => h (hd p hp _ len)
  rw [walk_append, he] at bad
  exact bad ha

-- Erase the current pair. A later visit to it would itself close a loop.
theorem path_capacity (hs : Stable f o) (p : S × S) (w : List A)
    (pool : List (S × S)) (cover : ∀ u, Away o (walk f p u) → walk f p u ∈ pool)
    (acyc : ¬ Loop f o p) (last : Away o (walk f p w)) : w.length < pool.length := by
  classical
  induction w generalizing p pool with
  | nil => exact List.length_pos_of_mem (cover [] last)
  | cons a w ih =>
    let q := walk f p [a]
    have now : Away o (walk f p []) := apart_prefix hs p [] (a :: w) last
    have mem : p ∈ pool := cover [] now
    have rest : ∀ u, Away o (walk f q u) → walk f q u ∈ pool.erase p := by
      intro u hu
      have ne : walk f q u ≠ p := by
        intro e
        exact acyc ⟨[], a :: u, List.cons_ne_nil _ _, now, e⟩
      exact (List.mem_erase_of_ne ne).mpr (cover (a :: u) hu)
    have no : ¬ Loop f o q := by
      rintro ⟨u, v, hv, ha, he⟩
      exact acyc ⟨a :: u, v, hv, ha, he⟩
    have shorter := ih q (pool.erase p) rest no last
    rw [List.length_erase_of_mem mem] at shorter
    rw [List.length_cons]
    omega

theorem bounded_iff_no_cycle (hs : Stable f o)
    (states : List S) (allS : ∀ x, x ∈ states) :
    Bounded f o P ↔ ¬ Cycle f o P := by
  constructor
  · exact fun hb hc => cycle_unbounded hc hb
  · intro h
    let pool := states.flatMap (fun x => states.map (fun y => (x,y)))
    have allP : ∀ q : S × S, q ∈ pool := by
      intro q
      exact List.mem_flatMap.mpr
        ⟨q.1, allS _, List.mem_map.mpr ⟨q.2, allS _, rfl⟩⟩
    refine ⟨pool.length, ?_⟩
    intro p hp w hw
    apply Classical.byContradiction
    intro diff
    exact Nat.not_lt.mpr hw (path_capacity hs p w pool (fun _ _ => allP _)
      (fun loop => h ⟨p,hp,loop⟩) diff)

theorem exact_iff (f : S → A → S) (P : S × S → Prop)
    (states : List S) (allS : ∀ x, x ∈ states) :
    Bounded f id P ↔ ¬ Cycle f id P :=
  bounded_iff_no_cycle (fun _ _ h a => congrArg (fun x => f x a) h) states allS

theorem cutoff_iff (d : Nat) :
    Heals f o P d ↔ ∀ n, PathSize f o P n → n ≤ d := by
  constructor
  · rintro h _ ⟨p,w,hp,ha,rfl⟩
    have := Nat.lt_of_not_ge (show ¬ d ≤ w.length from fun e => ha (h p hp w e))
    omega
  · intro h p hp w hw
    apply Classical.byContradiction
    intro ha
    have := h (w.length + 1) ⟨p,w,hp,ha,rfl⟩
    omega

theorem exists_longest (hb : Bounded f o P) : ∃ d, Longest f o P d := by
  classical
  obtain ⟨k,hk⟩ := hb
  induction k with
  | zero => exact ⟨0, Or.inl rfl, (cutoff_iff 0).mp hk⟩
  | succ k ih =>
    by_cases e : Heals f o P k
    · exact ih e
    · have h := (cutoff_iff _).mp hk
      refine ⟨k+1, Or.inr ?_, h⟩
      apply Classical.byContradiction
      intro no
      apply e
      apply (cutoff_iff _).mpr
      intro n hn
      have le := h n hn
      have ne : n ≠ k + 1 := fun he => no (he ▸ hn)
      omega

theorem sharp_delay {d : Nat} (h : Longest f o P d) (b : Nat) :
    Heals f o P b ↔ d ≤ b := by
  rw [cutoff_iff]
  constructor
  · intro h'
    rcases h.1 with hd | hd
    · exact hd.symm ▸ Nat.zero_le _
    · exact h' d hd
  · exact fun le n hn => Nat.le_trans (h.2 n hn) le

theorem zero_delay (hs : Stable f o) :
    Longest f o P 0 ↔ ∀ p, P p → o p.1 = o p.2 := by
  constructor
  · intro h p hp
    exact (sharp_delay h 0).mpr (Nat.le_refl _) p hp [] (Nat.le_refl _)
  · intro h
    exact ⟨Or.inl rfl, (cutoff_iff _).mp
      (fun p hp w _ => stable_run hs _ _ (h p hp) w)⟩

theorem empty_starts (f : S → A → S) (o : S → O) :
    Longest f o (fun _ => False) 0 := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro _ ⟨_,_,hp,_⟩
  exact hp.elim

/- Each strict K_d to K_(d+1) merge permits dropping a representative.
   This counts classes of single states, independently of pair count. -/
def Represents (f : S → A → S) (o : S → O) (d : Nat) (rs : List S) :=
  ∀ x, ∃ y ∈ rs, K f o d x y

theorem merge_one {d : Nat} {rs : List S} (rep : Represents f o d rs)
    {x y : S} (late : K f o (d+1) x y) (early : ¬ K f o d x y) :
    ∃ ts, Represents f o (d+1) ts ∧ ts.length + 1 = rs.length := by
  classical
  obtain ⟨r,hr,xr⟩ := rep x
  obtain ⟨s,hs,ys⟩ := rep y
  have ne : s ≠ r := by
    rintro rfl
    exact early (fun w hw => (xr w hw).trans (ys w hw).symm)
  have rsame : K f o (d+1) r s := by
    intro w hw
    have h : d ≤ w.length := by omega
    exact (xr w h).symm.trans ((late w hw).trans (ys w h))
  refine ⟨rs.erase r, ?_, ?_⟩
  · intro z
    obtain ⟨t,ht,zt⟩ := rep z
    by_cases e : t = r
    · subst t
      exact ⟨s, (List.mem_erase_of_ne ne).mpr hs,
        fun w hw => (zt w (by omega)).trans (rsame w hw)⟩
    · exact ⟨t, (List.mem_erase_of_ne e).mpr ht, fun w hw => zt w (by omega)⟩
  · rw [List.length_erase_of_mem hr]
    have := List.length_pos_of_mem hr
    omega

theorem consume {rs : List S} (rep : Represents f o 0 rs)
    (x y : S) (w : List A) (late : K f o (w.length+1) x y)
    (early : o (run f x w) ≠ o (run f y w)) :
    ∃ ts, Represents f o (w.length+1) ts ∧ ts.length + (w.length+1) = rs.length := by
  induction w generalizing x y with
  | nil =>
    exact merge_one rep late (fun h => early (h [] (Nat.le_refl _)))
  | cons a w ih =>
    have step : K f o (w.length+1) (f x a) (f y a) := by
      intro u hu
      exact late (a :: u) (by simp only [List.length_cons]; omega)
    obtain ⟨us,hu,lu⟩ := ih _ _ step early
    obtain ⟨ts,ht,lt⟩ := merge_one hu late
      (fun h => early (h (a :: w) (Nat.le_refl _)))
    refine ⟨ts,ht,?_⟩
    rw [List.length_cons]
    omega

theorem linear_cap {d : Nat} (h : Longest f o P d)
    (rs : List S) (rep : Represents f o 0 rs) : d ≤ rs.length - 1 := by
  have upper := (sharp_delay h d).mpr (Nat.le_refl _)
  rcases h.1 with e | ⟨p,w,hp,ha,e⟩
  · omega
  · subst d
    obtain ⟨ts,ht,lt⟩ := consume rep p.1 p.2 w (upper p hp) ha
    obtain ⟨_,mem,_⟩ := ht p.1
    have := List.length_pos_of_mem mem
    omega

theorem exact_frontier (f : S → A → S) (P : S × S → Prop)
    (states : List S) (allS : ∀ x, x ∈ states) :
    (¬ Cycle f id P) ↔ ∃ d, Longest f id P d ∧ d ≤ states.length - 1 ∧
      ∀ b, Heals f id P b ↔ d ≤ b := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := exists_longest ((exact_iff f P states allS).mpr h)
    exact ⟨d,hd,linear_cap hd states (fun x => ⟨x,allS x,fun _ _ => rfl⟩),
      sharp_delay hd⟩
  · rintro ⟨d,_,_,hb⟩
    exact (exact_iff f P states allS).mp ⟨d,(hb d).mpr (Nat.le_refl _)⟩

-- Sharp for every state count n+1, even for one deletion pair.
def down {n : Nat} (x : Fin (n+1)) (_ : Unit) : Fin (n+1) :=
  ⟨x.val - 1, by omega⟩

theorem down_run {n : Nat} (x : Fin (n+1)) (w : List Unit) :
    (run down x w).val = x.val - w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change (run down (down x a) w).val = _
    rw [ih, List.length_cons]
    simp only [down]
    omega

theorem cap_attained (n : Nat) :
    Longest down id (fun p => p = (Fin.last n, (0 : Fin (n+1)))) n := by
  have upper : Heals down id (fun p => p = (Fin.last n, (0 : Fin (n+1)))) n := by
    intro p _ w hw
    apply Fin.ext
    simp only [id, down_run]
    omega
  refine ⟨?_, (cutoff_iff _).mp upper⟩
  cases n with
  | zero => exact Or.inl rfl
  | succ m =>
    refine Or.inr ⟨_, List.replicate m (), rfl, ?_, by rw [List.length_replicate]⟩
    intro e
    have he := congrArg Fin.val e
    simp only [walk, id, down_run, Fin.val_last, Fin.val_zero, List.length_replicate] at he
    omega

-- Stability can be recovered for any observation by taking all future reads.
def profile (f : S → A → S) (o : S → O) (x : S) (w : List A) := o (run f x w)

theorem profile_stable (f : S → A → S) (o : S → O) : Stable f (profile f o) := by
  intro x y h a
  funext w
  exact congrFun h (a :: w)

theorem profile_heals (f : S → A → S) (o : S → O) (P : S × S → Prop) (d : Nat) :
    Heals f (profile f o) P d ↔ Heals f o P d := by
  constructor
  · intro h p hp w hw
    exact congrFun (h p hp w hw) []
  · intro h p hp w hw
    funext u
    have e := h p hp (w ++ u) (by rw [List.length_append]; omega)
    rw [run_append, run_append] at e
    exact e

theorem query_frontier (f : S → A → S) (o : S → O) (P : S × S → Prop)
    (states : List S) (allS : ∀ x, x ∈ states)
    (rs : List S) (classes : ∀ x, ∃ y ∈ rs, profile f o x = profile f o y) :
    (¬ Cycle f (profile f o) P) ↔
      ∃ d, Longest f (profile f o) P d ∧ d ≤ rs.length - 1 ∧
        ∀ b, Heals f o P b ↔ d ≤ b := by
  have eq := bounded_iff_no_cycle (P := P) (profile_stable f o) states allS
  constructor
  · intro h
    obtain ⟨d,hd⟩ := exists_longest (eq.mpr h)
    have rep : Represents f (profile f o) 0 rs := by
      intro x
      obtain ⟨y,hy,he⟩ := classes x
      exact ⟨y,hy,fun w _ => stable_run (profile_stable f o) x y he w⟩
    exact ⟨d, hd, linear_cap hd rs rep,
      fun b => (profile_heals f o P b).symm.trans (sharp_delay hd b)⟩
  · rintro ⟨d,_,_,h⟩
    exact eq.mp ⟨d, (profile_heals f o P d).mpr ((h d).mpr (Nat.le_refl _))⟩

-- Local upper certificate and a single matching lower witness suffice.
def Ranking (f : S → A → S) (o : S → O) (P : S × S → Prop)
    (G : S × S → Prop) (r : S × S → Nat) (d : Nat) :=
  (∀ p, P p → Away o p → G p ∧ r p ≤ d) ∧
  (∀ p, G p → 0 < r p ∧ ∀ a, Away o (walk f p [a]) →
    G (walk f p [a]) ∧ r (walk f p [a]) < r p)

theorem check_rank (hs : Stable f o) {G : S × S → Prop} {r : S × S → Nat} {d : Nat}
    (cert : Ranking f o P G r d) (lower : d = 0 ∨ PathSize f o P d) :
    Longest f o P d := by
  have cost : ∀ (p : S × S) (w : List A), G p → Away o (walk f p w) →
      w.length < r p := by
    intro p w
    induction w generalizing p with
    | nil => exact fun g _ => (cert.2 p g).1
    | cons a w ih =>
      intro g far
      obtain ⟨g',lt⟩ := (cert.2 p g).2 a (apart_prefix hs p [a] w far)
      have shorter := ih _ g' far
      rw [List.length_cons]
      omega
  refine ⟨lower, ?_⟩
  rintro n ⟨p,w,hp,far,rfl⟩
  obtain ⟨g,le⟩ := cert.1 p hp (apart_prefix hs p [] w far)
  exact Nat.le_trans (cost p w g far) le

-- Minimality of the mixed-letter obstruction. Even arbitrary finite
-- per-letter deadlines collapse to one on a two-state domain.
def freeze (f : S → A → S) (a : A) (x : S) (_ : Unit) := f x a

theorem two_states (f : S → A → S) (P : S × S → Prop)
    (states : List S) (allS : ∀ x, x ∈ states) (small : states.length ≤ 2)
    (each : ∀ a, Bounded (freeze f a) id P) : Heals f id P 1 := by
  intro p hp w hw
  cases w with
  | nil => cases hw
  | cons a w =>
    obtain ⟨d,hd⟩ := exists_longest (each a)
    have cap := linear_cap hd states (fun x => ⟨x, allS x, fun _ _ => rfl⟩)
    have e : f p.1 a = f p.2 a :=
      (sharp_delay hd 1).mpr (by omega) p hp [()] (Nat.le_refl _)
    exact congrArg (fun x => run f x w) e

namespace Witness

-- 0 is a sink. Only the alternating letters preserve a difference
-- against 0 past two blocks. A live first block and its mask use a,b.
def mix (x : Fin 3) (b : Bool) : Fin 3 :=
  if b then (if x = 1 then 2 else 0) else (if x = 2 then 1 else 0)

def edit3 := (mix 2 false, mix 2 true)
def from3 (p : Fin 3 × Fin 3) := p = edit3

theorem mix_squares : ∀ (x : Fin 3) (a : Bool), mix (mix x a) a = 0 := by decide

theorem constant_heals (a : Bool) :
    Heals (freeze mix a) id (fun _ => True) 2 := by
  intro p _ w hw
  match w with
  | [] => cases hw
  | [_] => cases Nat.not_succ_le_self 1 hw
  | _ :: _ :: t =>
    change run (freeze mix a) (mix (mix p.1 a) a) t =
      run (freeze mix a) (mix (mix p.2 a) a) t
    rw [mix_squares, mix_squares]

theorem mixed_cycle : Cycle mix id from3 := by
  exact ⟨edit3,rfl,[],[true,false],by decide,by unfold Away; decide,rfl⟩

theorem mixed_unbounded : ¬ Bounded mix id from3 :=
  cycle_unbounded mixed_cycle

inductive Block where
  | wait | reveal | mask
  deriving DecidableEq

open Block
abbrev Port := Bool × Bool

-- The stored flag survives wait. A reveal block moves it to the visible bit.
def full (x : Port) : Block → Port
  | wait => (false, x.1 || x.2)
  | reveal => (x.2, false)
  | mask => (false, false)

def initial : Port := (false, true)
def editF := (full initial reveal, full initial mask)
def fromF (p : Port × Port) := p = editF
def pinned (x : Bool) (a : Block) := (full (x,false) a).1
def visible (p : Bool × Bool) := p = (editF.1.1, editF.2.1)

theorem pinned_reset (x : Bool) (a : Block) : pinned x a = false := by
  cases a <;> rfl

theorem pinned_one : Longest pinned id visible 1 := by
  have upper : Heals pinned id visible 1 := by
    intro p _ w hw
    cases w with
    | nil => cases hw
    | cons a w =>
      change run pinned (pinned p.1 a) w = run pinned (pinned p.2 a) w
      rw [pinned_reset,pinned_reset]
  exact ⟨Or.inr ⟨_,[],rfl,by unfold Away; decide,rfl⟩,(cutoff_iff 1).mp upper⟩

theorem flag_cycle : Cycle full id fromF := by
  exact ⟨editF,rfl,[wait],[wait],by decide,by unfold Away; decide,rfl⟩

theorem flag_unbounded : ¬ Bounded full id fromF :=
  cycle_unbounded flag_cycle

def hidden := walk full editF [wait]

theorem flag_reappears (n : Nat) :
    let q := walk full editF ([wait] ++ copies [wait] n)
    n + 1 ≤ ([wait] ++ copies [wait] n).length ∧
    q.1.1 = q.2.1 ∧ Away Prod.fst (walk full q [reveal]) := by
  obtain ⟨he,hl⟩ := pump (f := full) hidden [wait] (by decide) rfl n
  dsimp only
  rw [walk_append]
  change _ ∧ (walk full hidden _).1.1 = (walk full hidden _).2.1 ∧ _
  unfold hidden at he ⊢
  rw [he]
  refine ⟨?_, rfl, ?_⟩
  · rw [List.length_append, List.length_cons, List.length_nil]
    omega
  · unfold Away; decide

theorem flag_query_unbounded : ¬ Bounded full Prod.fst fromF := by
  rintro ⟨d,hd⟩
  obtain ⟨hl,_,ha⟩ := flag_reappears d
  rw [← walk_append] at ha
  exact ha (hd editF rfl _ (by rw [List.length_append]; omega))

-- An inert flag admits a genuine quotient.
def inert (x : Port) (_ : Block) : Port := (false,x.2)
def startI : Port × Port := ((true,true),(false,false))
def fromI (p : Port × Port) := p = startI

theorem inert_separation :
    ¬ Bounded inert id fromI ∧
    (∀ d, Heals inert Prod.fst fromI d ↔ 1 ≤ d) := by
  constructor
  · exact cycle_unbounded ⟨startI,rfl,[wait],[wait],by decide,by unfold Away; decide,rfl⟩
  · intro d
    constructor
    · intro h
      cases d with
      | zero => exact False.elim (Bool.noConfusion (show true = false from
          h startI rfl [] (Nat.le_refl _)))
      | succ => omega
    · intro hd p _ w hw
      cases w with
      | nil => simp only [List.length_nil] at hw; omega
      | cons a w =>
        exact stable_run (f := inert) (o := Prod.fst) (fun _ _ _ _ => rfl)
          (inert p.1 a) (inert p.2 a) rfl w

end Witness

end Healing
