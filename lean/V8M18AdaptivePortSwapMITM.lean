import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

/-!
# V8-M18. Adaptive search through coupled permutation ports

A layer is a simple union of d named perfect matchings. A read returns a single
opposite handle. Both orientations use the very same permutation. All costs are
actual calls, including repeats. The decision problem is exact-length existence.

The lower bound for mixed access even allows arbitrary addresses. Forward access
starts with only the start handle expandable. The terminal name can be compared
for free but cannot be used as a starting address. There are no free inverse
tables, precomputed summaries or other graph-dependent inputs.
-/

set_option autoImplicit false
namespace Jubilee.V8.M18

open Finset
variable {d H : ℕ} {V : Type}

/-- Non-root records of a full d-ary tree. -/
def S (d n : ℕ) : ℕ := ∑ k ∈ range n, d ^ (k+1)

theorem S_succ (d n : ℕ) : S d (n+1) = S d n + d ^ (n+1) :=
  sum_range_succ _ _

theorem S_branch (d n : ℕ) : S d (n+1) = d + d * S d n := by
  unfold S
  rw [sum_range_succ', mul_sum, add_comm]
  simp only [Nat.zero_add, pow_one, pow_succ' d (_ + 1)]

/-- One group per port. Its smaller cover has d raised to the nearer depth. -/
def bill (d H : ℕ) : ℕ :=
  ∑ k ∈ range H, d * d ^ min k (H - 1 - k)

theorem reversed_sum (d n : ℕ) :
    (∑ k ∈ range n, d * d ^ (n - 1 - k)) = S d n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [sum_range_succ', S_succ, ← ih, pow_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    apply congrArg (· + d * d ^ n)
    apply sum_congr rfl
    intro k _
    rw [show n - (k+1) = n - 1 - k by omega]

theorem bill_split (d a b : ℕ) (ab : a ≤ b + 1) (ba : b ≤ a + 1) :
    bill d (a+b) = S d a + S d b := by
  unfold bill
  rw [sum_range_add, ← reversed_sum d b]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [min_eq_left (by omega), pow_succ']
  · apply sum_congr rfl
    intro i hi
    rw [min_eq_right (by omega), show a + b - 1 - (a + i) = b - 1 - i by omega]

theorem balanced_bill (d H : ℕ) :
    bill d H = S d (H / 2) + S d ((H+1) / 2) := by
  simpa only [show H / 2 + (H+1) / 2 = H by omega] using
    bill_split d (H/2) ((H+1)/2) (by omega) (by omega)

theorem strict_exchange (hd : 1 < d) {a b : ℕ} (gap : b < a) :
    S d a + S d (b+1) < S d (a+1) + S d b := by
  rw [S_succ, S_succ]
  have : d ^ (b+1) < d ^ (a+1) := Nat.pow_lt_pow_right hd (Nat.succ_lt_succ gap)
  omega

/-! ## Oracle and exact path semantics -/

abbrev Graph (d H : ℕ) (V : Type) := Fin H → Fin d → Equiv.Perm V

def Simple (g : Graph d H V) : Prop :=
  ∀ i x, Function.Injective (fun p => g i p x)

/-- No duplicate incoming neighbors either. -/
theorem inverse_simple {g : Graph d H V} (hg : Simple g) (i : Fin H) (y : V) :
    Function.Injective (fun p => (g i p).symm y) := by
  intro p q h
  change (g i p).symm y = (g i q).symm y at h
  apply hg i ((g i p).symm y)
  change g i p ((g i p).symm y) = g i q ((g i p).symm y)
  rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]

structure Query (d H : ℕ) (V : Type) where
  back : Bool
  layer : Fin H
  port : Fin d
  addr : V

def step (g : Graph d H V) (back : Bool) (i : Fin H) (p : Fin d) : Equiv.Perm V :=
  if back then (g i p).symm else g i p

def oracle (g : Graph d H V) (q : Query d H V) : V :=
  step g q.back q.layer q.port q.addr

def Walk (g : Graph d H V) (back : Bool) : List (Fin H) → V → V → Prop
  | [], x, y => x = y
  | i :: is, x, y => ∃ p, Walk g back is (step g back i p x) y

def Reaches (g : Graph d H V) (s t : V) : Prop :=
  Walk g false (List.finRange H) s t

theorem walk_append (g : Graph d H V) (b : Bool) (l r : List (Fin H)) (x y : V) :
    Walk g b (l ++ r) x y ↔ ∃ z, Walk g b l x z ∧ Walk g b r z y := by
  induction l generalizing x with
  | nil => simp [Walk]
  | cons i l ih =>
    simp only [List.cons_append, Walk, ih]
    constructor
    · rintro ⟨p,z,h,k⟩
      exact ⟨z,⟨p,h⟩,k⟩
    · rintro ⟨z,⟨p,h⟩,k⟩
      exact ⟨p,z,h,k⟩

theorem walk_reverse (g : Graph d H V) (l : List (Fin H)) (x y : V) :
    Walk g true l.reverse y x ↔ Walk g false l x y := by
  induction l generalizing x with
  | nil => simp [Walk, eq_comm]
  | cons i l ih =>
    rw [List.reverse_cons, walk_append, Walk]
    constructor
    · rintro ⟨z,h,k⟩
      obtain ⟨p,hp⟩ := k
      change (g i p).symm z = x at hp
      subst x
      exact ⟨p, by simpa [step] using (ih z).mp h⟩
    · rintro ⟨p,h⟩
      refine ⟨g i p x, (ih _).mpr h, p, ?_⟩
      exact Equiv.symm_apply_apply (g i p) x

/-! ## Adaptive policies. Branches have the full returned handle as input. -/

inductive Tree (d H : ℕ) (V : Type) where
  | done (answer : Bool)
  | ask (q : Query d H V) (next : V → Tree d H V)

def result (g : Graph d H V) : Tree d H V → Bool
  | .done b => b
  | .ask q next => result g (next (oracle g q))

def trace (g : Graph d H V) : Tree d H V → List (Query d H V)
  | .done _ => []
  | .ask q next => q :: trace g (next (oracle g q))

def Correct (s t : V) (T : Tree d H V) : Prop :=
  ∀ g : Graph d H V, Simple g → (result g T = true ↔ Reaches g s t)

/-- The transcript may interleave directions, choose depths and repeat probes. -/
theorem replay (g w : Graph d H V) (T : Tree d H V)
    (same : ∀ q ∈ trace g T, oracle w q = oracle g q) :
    trace w T = trace g T ∧ result w T = result g T := by
  induction T with
  | done b => exact ⟨rfl,rfl⟩
  | ask q next ih =>
    have e := same q (by simp [trace])
    have h := ih (oracle g q) fun u hu => same u (by simp [trace, hu])
    simp only [trace, result, e, h.1, h.2, and_self]

/-- Handles persist. A known handle may even be reused at another layer. -/
def Legal (g : Graph d H V) (both : Bool) :
    Set V → List (Query d H V) → Prop
  | _, [] => True
  | K, q :: qs => (q.back = true → both = true) ∧ q.addr ∈ K ∧
      Legal g both (insert (oracle g q) K) qs

def Opaque (both : Bool) (s t : V) (T : Tree d H V) : Prop :=
  ∀ g : Graph d H V, Simple g →
    Legal g both (if both then {s,t} else {s}) (trace g T)

/-! ## A policy attaining the bill

The canonical schedule scans each level in port order. It retains duplicates,
so its length is exact even on merging inputs. A compacting implementation may
save calls there. The Boolean output compares full handles at the meet.
-/

def batch : List (Query d H V) → (List V → Tree d H V) → Tree d H V
  | [], k => k []
  | q :: qs, k => .ask q fun x => batch qs (fun xs => k (x :: xs))

theorem batch_run (g : Graph d H V) (qs : List (Query d H V))
    (k : List V → Tree d H V) :
    result g (batch qs k) = result g (k (qs.map (oracle g))) ∧
    trace g (batch qs k) = qs ++ trace g (k (qs.map (oracle g))) := by
  induction qs generalizing k with
  | nil => simp [batch]
  | cons q qs ih =>
    have h := ih (fun xs => k (oracle g q :: xs))
    simp only [batch, result, trace, List.map_cons, List.cons_append, h.1, h.2, and_self]

def requests (d : ℕ) (b : Bool) (i : Fin H) (xs : List V) : List (Query d H V) :=
  xs.flatMap fun x => (List.finRange d).map fun p => ⟨b,i,p,x⟩

theorem requests_length (b : Bool) (i : Fin H) (xs : List V) :
    (requests d b i xs).length = xs.length * d := by
  induction xs with
  | nil => simp [requests]
  | cons x xs ih =>
    unfold requests at *
    rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_finRange,
      List.length_cons, Nat.succ_mul, add_comm]

def front (g : Graph d H V) (b : Bool) : List (Fin H) → List V → List V
  | [], xs => xs
  | i :: is, xs => front g b is ((requests d b i xs).map (oracle g))

def expand (b : Bool) : List (Fin H) → List V → (List V → Tree d H V) → Tree d H V
  | [], xs, k => k xs
  | i :: is, xs, k => batch (requests d b i xs) fun ys => expand b is ys k

theorem front_spec (g : Graph d H V) (b : Bool) (l : List (Fin H)) (xs : List V) (y : V) :
    y ∈ front g b l xs ↔ ∃ x ∈ xs, Walk g b l x y := by
  induction l generalizing xs with
  | nil => simp [front, Walk]
  | cons i l ih =>
    rw [front, ih]
    constructor
    · rintro ⟨z,hz,hy⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
      exact ⟨x,hx,p,hy⟩
    · rintro ⟨x,hx,p,hp⟩
      exact ⟨step g b i p x, List.mem_map.mpr ⟨⟨b,i,p,x⟩,
        List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨p,List.mem_finRange p,rfl⟩⟩,rfl⟩,hp⟩

theorem expand_run (g : Graph d H V) (b : Bool) (l : List (Fin H)) (xs : List V)
    (k : List V → Tree d H V) :
    result g (expand b l xs k) = result g (k (front g b l xs)) ∧
    (trace g (expand b l xs k)).length =
      xs.length * S d l.length + (trace g (k (front g b l xs))).length := by
  induction l generalizing xs with
  | nil => simp [expand, front, S]
  | cons i l ih =>
    rw [expand, front]
    have hb := batch_run g (requests d b i xs) (fun ys => expand b l ys k)
    rw [hb.1, hb.2, List.length_append, (ih _).1, (ih _).2, List.length_map,
      requests_length, List.length_cons, S_branch]
    exact ⟨rfl, by ring⟩

theorem legal_batch (g : Graph d H V) (both : Bool) (K : Set V)
    (qs rest : List (Query d H V))
    (ok : ∀ q ∈ qs, (q.back = true → both = true) ∧ q.addr ∈ K)
    (next : ∀ J : Set V, K ⊆ J → (∀ y ∈ qs.map (oracle g), y ∈ J) → Legal g both J rest) :
    Legal g both K (qs ++ rest) := by
  induction qs generalizing K with
  | nil => exact next K (by rfl) (by simp)
  | cons q qs ih =>
    have h := ok q (by simp)
    refine ⟨h.1,h.2,ih (insert (oracle g q) K) ?_ ?_⟩
    · intro u hu
      have a := ok u (List.mem_cons_of_mem _ hu)
      exact ⟨a.1,Set.mem_insert_of_mem _ a.2⟩
    · intro J sub mem
      apply next J (fun _ hx => sub (Set.mem_insert_of_mem _ hx))
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact sub (Set.mem_insert _ _)
      · exact mem y hy

theorem expand_legal (g : Graph d H V) (b both : Bool) (l : List (Fin H))
    (xs : List V) (k : List V → Tree d H V) (K : Set V)
    (dir : b = true → both = true) (seed : ∀ x ∈ xs, x ∈ K)
    (next : ∀ ys J, K ⊆ J → Legal g both J (trace g (k ys))) :
    Legal g both K (trace g (expand b l xs k)) := by
  induction l generalizing xs K with
  | nil => exact next xs K (by rfl)
  | cons i l ih =>
    rw [expand, (batch_run _ _ _).2]
    apply legal_batch
    · intro q hq
      obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
      exact ⟨dir,seed _ hx⟩
    · intro J sub mem
      exact ih _ J mem fun ys M sub' => next ys M (sub.trans sub')

def plan [DecidableEq V] (s t : V) (l r : List (Fin H)) : Tree d H V :=
  expand false l [s] fun a => expand true r.reverse [t] fun b =>
    .done (a.any fun x => decide (x ∈ b))

theorem plan_exact [DecidableEq V] (g : Graph d H V) (s t : V) (l r : List (Fin H)) :
    (result g (plan s t l r) = true ↔ Walk g false (l ++ r) s t) ∧
    (trace g (plan s t l r)).length = S d l.length + S d r.length := by
  unfold plan
  constructor
  · rw [(expand_run _ _ _ _ _).1, (expand_run _ _ _ _ _).1, result, walk_append]
    simp only [List.any_eq_true, decide_eq_true_eq, front_spec, List.mem_singleton,
      exists_eq_left, walk_reverse]
  · rw [(expand_run _ _ _ _ _).2, (expand_run _ _ _ _ _).2]
    simp [trace]

theorem plan_opaque [DecidableEq V] (s t : V) (l r : List (Fin H)) :
    Opaque true s t (plan (d := d) s t l r) := by
  intro g _
  unfold plan
  apply expand_legal _ _ _ _ _ _ _ (by simp) (by simp)
  intro ys J sub
  apply expand_legal _ _ _ _ _ _ _ (by simp)
  · simpa using sub (show t ∈ ({s,t} : Set V) by simp)
  · exact fun _ _ _ => trivial

theorem forward_opaque [DecidableEq V] (s t : V) :
    Opaque false s t (plan (d := d) s t (List.finRange H) []) := by
  intro g _
  unfold plan
  apply expand_legal _ _ _ _ _ _ _ (by simp) (by simp)
  exact fun _ _ _ => trivial

/-! ## A finite simple hard family

A bit separates the two components. Coordinate i is translated only at layer i.
The swap acts on sources before the base permutation, hence its inverse acts
after the original inverse. This couples the two changed reverse records.
-/

abbrev Vertex (d H : ℕ) := Bool × (Fin H → Fin d)
abbrev Network (d H : ℕ) := Graph d H (Vertex d H)
abbrev Policy (d H : ℕ) := Tree d H (Vertex d H)
abbrev GroupKey (d H : ℕ) := Fin H × Fin d
abbrev Edge (d H : ℕ) := GroupKey d H × Vertex d H

variable [NeZero d]

def root (b : Bool) : Vertex d H := (b, fun _ => 0)

def shift (i : Fin H) (p : Fin d) (z : Vertex d H) : Vertex d H :=
  (z.1, fun j => if j = i then z.2 j + p else z.2 j)

def base : Network d H := fun i p =>
  { toFun := shift i p
    invFun := shift i (-p)
    left_inv := by
      intro z
      apply Prod.ext
      · rfl
      funext j
      by_cases e : j = i <;> simp [shift,e]
    right_inv := by
      intro z
      apply Prod.ext
      · rfl
      funext j
      by_cases e : j = i <;> simp [shift,e] }

theorem base_simple : Simple (base : Network d H) := by
  intro i z p q e
  have h := congrArg (fun x : Vertex d H => x.2 i) e
  simpa [base,shift] using h

theorem base_keeps_side (l : List (Fin H)) (x y : Vertex d H)
    (h : Walk base false l x y) : x.1 = y.1 := by
  induction l generalizing x with
  | nil => exact congrArg Prod.fst h
  | cons i l ih =>
    obtain ⟨p,hp⟩ := h
    exact ih (step base false i p x) hp

theorem base_miss : ¬ Reaches (base : Network d H) (root false) (root true) := by
  intro h
  exact Bool.false_ne_true (base_keeps_side _ _ _ h)

/-- Any desired digits on the listed coordinates can be reached. -/
theorem set_digits (l : List (Fin H)) (x y : Vertex d H) (side : x.1 = y.1)
    (off : ∀ j ∉ l, x.2 j = y.2 j) : Walk base false l x y := by
  induction l generalizing x with
  | nil => exact Prod.ext side (funext fun j => off j (by simp))
  | cons i l ih =>
    refine ⟨y.2 i - x.2 i, ih _ side ?_⟩
    intro j hj
    change (shift i (y.2 i - x.2 i) x).2 j = y.2 j
    by_cases e : j = i
    · simp [shift, e, add_comm]
    · simpa [shift, e] using off j (by simp [e,hj])

/-- Free choices at exactly the coordinates of a finite set. -/
def embed (b : Bool) (s : Finset (Fin H)) (u : ↥s → Fin d) : Vertex d H :=
  (b, fun j => if h : j ∈ s then u ⟨j,h⟩ else 0)

theorem embed_inj (b : Bool) (s : Finset (Fin H)) :
    Function.Injective (embed (d := d) b s) := by
  intro u v h
  funext j
  have e := congrArg (fun z : Vertex d H => z.2 j.val) h
  simpa [embed,j.property] using e

def switched (a : GroupKey d H) (x y : Vertex d H) : Network d H :=
  fun i p => if (i,p) = a then (Equiv.swap x y).trans (base i p) else base i p

theorem switch_simple (a : GroupKey d H) (x y : Vertex d H) (diff : x.1 ≠ y.1) :
    Simple (switched a x y) := by
  have cross : ∀ (i : Fin H) (p q : Fin d) (z : Vertex d H),
      base i p (Equiv.swap x y z) = base i q z → p = q := by
    intro i p q z eq
    have side := congrArg Prod.fst eq
    change (Equiv.swap x y z).1 = z.1 at side
    by_cases zx : z = x
    · subst z
      rw [Equiv.swap_apply_left] at side
      exact (diff side.symm).elim
    by_cases zy : z = y
    · subst z
      rw [Equiv.swap_apply_right] at side
      exact (diff side).elim
    rw [Equiv.swap_apply_of_ne_of_ne zx zy] at eq
    exact base_simple i z eq
  intro i z p q e
  simp only [switched] at e
  split at e <;> split at e
  · rename_i hp hq
    exact congrArg Prod.snd (hp.trans hq.symm)
  · exact cross i p q z e
  · exact (cross i q p z e.symm).symm
  · exact base_simple i z e

theorem unchanged_walk (a : GroupKey d H) (x y : Vertex d H) (l : List (Fin H))
    (off : a.1 ∉ l) (s t : Vertex d H) (h : Walk base false l s t) :
    Walk (switched a x y) false l s t := by
  induction l generalizing s with
  | nil => exact h
  | cons i l ih =>
    obtain ⟨p,hp⟩ := h
    have ne : (i,p) ≠ a := fun e => off (by rw [← e]; simp)
    refine ⟨p, ih (fun h' => off (List.mem_cons_of_mem _ h')) _ ?_⟩
    simpa [step,switched,ne] using hp

theorem switch_hit (i : Fin H) (p : Fin d) (l r : List (Fin H))
    (cut : List.finRange H = l ++ i :: r) (il : i ∉ l) (ir : i ∉ r)
    (u : ↥l.toFinset → Fin d) (v : ↥r.toFinset → Fin d) :
    Reaches (switched (i,p) (embed false l.toFinset u)
      ((base i p).symm (embed true r.toFinset v))) (root false) (root true) := by
  let x := embed false l.toFinset u
  let z := embed true r.toFinset v
  let y := (base i p).symm z
  have left : Walk base false l (root false) x := by
    apply set_digits
    · rfl
    intro j hj
    simp [x,root,embed,hj]
  have right : Walk base false r z (root true) := by
    apply set_digits
    · rfl
    intro j hj
    simp [z,root,embed,hj]
  unfold Reaches
  rw [cut,walk_append]
  refine ⟨x,unchanged_walk _ _ _ _ il _ _ left,p,?_⟩
  have e : step (switched (i,p) x y) false i p x = z := by
    simp [step,switched,y]
  rw [show step (switched (i,p) x ((base i p).symm z)) false i p x = z from e]
  exact unchanged_walk _ _ _ _ ir _ _ right

/-- Normalize a query to the base port and its base source, in either orientation. -/
def edgeOf (q : Query d H (Vertex d H)) : Edge d H :=
  ((q.layer,q.port), if q.back then oracle base q else q.addr)

theorem switch_local (a : GroupKey d H) (x y : Vertex d H)
    (q : Query d H (Vertex d H)) (mx : edgeOf q ≠ (a,x)) (my : edgeOf q ≠ (a,y)) :
    oracle (switched a x y) q = oracle base q := by
  obtain ⟨b,i,p,z⟩ := q
  by_cases ea : (i,p) = a
  · subst a
    cases b
    · simp only [edgeOf, Bool.false_eq_true, ↓reduceIte, ne_eq, Prod.mk.injEq, true_and] at mx my
      simp [oracle,step,switched,Equiv.swap_apply_of_ne_of_ne mx my]
    · simp only [edgeOf, oracle, step, ↓reduceIte, ne_eq, Prod.mk.injEq, true_and] at mx my
      simp [oracle,step,switched,Equiv.swap_apply_of_ne_of_ne mx my]
  · simp [oracle,step,switched,ea]

def seen (T : Policy d H) : Finset (Edge d H) :=
  ((trace base T).map edgeOf).toFinset

theorem cover_pair (T : Policy d H) (ok : Correct (root false) (root true) T)
    (a : GroupKey d H) (x y : Vertex d H) (diff : x.1 ≠ y.1)
    (hit : Reaches (switched a x y) (root false) (root true)) :
    (a,x) ∈ seen T ∨ (a,y) ∈ seen T := by
  by_contra! miss
  have eq := replay base (switched a x y) T fun q hq => by
    have e : edgeOf q ∈ seen T := List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)
    exact switch_local _ _ _ q (fun h => miss.1 (h ▸ e)) (fun h => miss.2 (h ▸ e))
  have yes := (ok _ (switch_simple _ _ _ diff)).mpr hit
  exact base_miss ((ok _ base_simple).mp (eq.2.symm.trans yes))

/-! ## Disjoint group charges -/

theorem forward_side (K : Set (Vertex d H)) (qs : List (Query d H (Vertex d H)))
    (start : ∀ x ∈ K, x.1 = false) (leg : Legal base false K qs) :
    ∀ q ∈ qs, (edgeOf q).2.1 = false := by
  induction qs generalizing K with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨dir,mem,rest⟩ := leg
    have b : q.back = false := Bool.eq_false_iff.mpr fun e => Bool.false_ne_true (dir e)
    have h := start _ mem
    have inv : ∀ x ∈ insert (oracle base q) K, x.1 = false := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · simpa [oracle,step,base,shift,b] using h
      · exact start x hx
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · simpa [edgeOf,b] using h
    · exact ih _ inv rest u hu

theorem no_right_read (T : Policy d H) (leg : Opaque false (root false) (root true) T)
    (e : Edge d H) (mem : e ∈ seen T) : e.2.1 = false := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  exact forward_side {root false} _ (by simp [root]) (leg _ base_simple) q hq

omit [NeZero d] in
theorem cut_at (i : Fin H) :
    ∃ l r, List.finRange H = l ++ i :: r ∧ l.length = i.val ∧
      r.length = H - 1 - i.val := by
  have hi : i.val < (List.finRange H).length := by simp
  refine ⟨(List.finRange H).take i.val, (List.finRange H).drop (i.val+1), ?_,
    List.length_take_of_le hi.le, ?_⟩
  · have e := (List.take_append_drop i.val (List.finRange H)).symm
    rw [List.drop_eq_getElem_cons hi, show (List.finRange H)[i.val] = i by
      rw [List.getElem_finRange]; rfl] at e
    exact e
  · rw [List.length_drop,List.length_finRange]
    omega

def groupReads (T : Policy d H) (a : GroupKey d H) : Finset (Edge d H) :=
  (seen T).filter (fun e => e.1 = a)

theorem count_side (T : Policy d H) (a : GroupKey d H) (s : Finset (Fin H))
    (f : (↥s → Fin d) → Vertex d H) (inj : Function.Injective f)
    (all : ∀ u, (a,f u) ∈ seen T) :
    d ^ s.card ≤ (groupReads T a).card := by
  let m := fun u => (a,f u)
  have im : Function.Injective m := fun _ _ e => inj (congrArg Prod.snd e)
  have sub : univ.image m ⊆ groupReads T a := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨all u,rfl⟩
  simpa [card_image_of_injective _ im, Fintype.card_fun] using card_le_card sub

/-- A single missing left edge forces every right edge of this group.
    Forward-only discovery rules out the second alternative entirely. -/
theorem group_lower (T : Policy d H) (ok : Correct (root false) (root true) T)
    (both : Bool) (lock : both = false → Opaque false (root false) (root true) T)
    (i : Fin H) (p : Fin d) :
    d ^ (if both then min i.val (H-1-i.val) else i.val) ≤ (groupReads T (i,p)).card := by
  obtain ⟨l,r,cut,ll,rr⟩ := cut_at i
  have nd := List.nodup_finRange H
  rw [cut,List.nodup_append,List.nodup_cons] at nd
  have il : i ∉ l := fun h => nd.2.2 i h i (by simp) rfl
  have ir := nd.2.1.1
  have lc := (List.toFinset_card_of_nodup nd.1).trans ll
  have rc := (List.toFinset_card_of_nodup nd.2.1.2).trans rr
  let L := embed (d := d) false l.toFinset
  let R := fun v => (base i p).symm (embed true r.toFinset v)
  have cov : ∀ u v, ((i,p),L u) ∈ seen T ∨ ((i,p),R v) ∈ seen T :=
    fun u v => cover_pair T ok _ _ _ Bool.false_ne_true (switch_hit i p l r cut il ir u v)
  by_cases left : ∀ u, ((i,p),L u) ∈ seen T
  · have h := count_side T (i,p) l.toFinset L (embed_inj _ _) left
    rw [lc] at h
    exact le_trans (Nat.pow_le_pow_right (NeZero.pos d) (by split <;> omega)) h
  · push Not at left
    obtain ⟨u,miss⟩ := left
    have right : ∀ v, ((i,p),R v) ∈ seen T := fun v => (cov u v).resolve_left miss
    cases both with
    | false =>
      have bad : true = false := no_right_read T (lock rfl) _ (right (fun _ => 0))
      contradiction
    | true =>
      have inj : Function.Injective R := (base i p).symm.injective.comp (embed_inj _ _)
      have h := count_side T (i,p) r.toFinset R inj right
      rw [rc] at h
      exact le_trans (Nat.pow_le_pow_right (NeZero.pos d) (min_le_right _ _)) h

theorem sum_groups (T : Policy d H) (ok : Correct (root false) (root true) T)
    (both : Bool) (lock : both = false → Opaque false (root false) (root true) T) :
    (∑ k ∈ range H, d * d ^ (if both then min k (H-1-k) else k)) ≤
      (trace base T).length := by
  let f := fun k : ℕ => d ^ (if both then min k (H-1-k) else k)
  have part : (∑ a, (groupReads T a).card) = (seen T).card := by
    simpa [groupReads] using sum_fiberwise (seen T) Prod.fst (fun _ => (1 : ℕ))
  calc
    _ = ∑ a : GroupKey d H, f a.1.val := by
      rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
      simp [f]
    _ ≤ ∑ a, (groupReads T a).card :=
      sum_le_sum fun a _ => group_lower T ok both lock a.1 a.2
    _ = (seen T).card := part
    _ ≤ (trace base T).length := by
      simpa [seen] using (List.toFinset_card_le (l := (trace base T).map edgeOf))

/-- Every correct deterministic policy pays this on the same negative input.
    Even guessed addresses in either direction are allowed for this lower bound. -/
theorem all_layers_switch_bill (T : Policy d H) (ok : Correct (root false) (root true) T) :
    bill d H ≤ (trace base T).length ∧
    bill d H = S d (H/2) + S d ((H+1)/2) :=
  ⟨sum_groups T ok true (by simp), balanced_bill _ _⟩

theorem forward_lower (T : Policy d H) (ok : Correct (root false) (root true) T)
    (leg : Opaque false (root false) (root true) T) :
    S d H ≤ (trace base T).length := by
  simpa [S,pow_succ'] using sum_groups T ok false (fun _ => leg)

/-! ## Minimax totals and the equality cases among splits -/

def atSplit [DecidableEq V] (s t : V) (a : ℕ) : Tree d H V :=
  plan s t ((List.finRange H).take a) ((List.finRange H).drop a)

omit [NeZero d] in
theorem split_run [DecidableEq V] (s t : V) (a : ℕ) (ha : a ≤ H) :
    Correct s t (atSplit (d := d) (H := H) s t a) ∧
    Opaque true s t (atSplit (d := d) (H := H) s t a) ∧
    ∀ g : Graph d H V, (trace g (atSplit s t a)).length = S d a + S d (H-a) := by
  refine ⟨?_,plan_opaque _ _ _ _,?_⟩
  · intro g _
    simpa only [List.take_append_drop,Reaches,atSplit] using
      (plan_exact g s t ((List.finRange H).take a) ((List.finRange H).drop a)).1
  · intro g
    simpa only [List.length_take,List.length_drop,List.length_finRange,min_eq_left ha,atSplit] using
      (plan_exact g s t ((List.finRange H).take a) ((List.finRange H).drop a)).2

omit [NeZero d] in
theorem canonical_mitm_matches_bill [DecidableEq V] (s t : V) :
    Correct s t (atSplit (d := d) (H := H) s t (H/2)) ∧
    Opaque true s t (atSplit (d := d) (H := H) s t (H/2)) ∧
    ∀ g : Graph d H V, (trace g (atSplit s t (H/2))).length = bill d H := by
  obtain ⟨ok,leg,cost⟩ := split_run (d := d) s t (H/2) (by omega : H/2 ≤ H)
  exact ⟨ok,leg,fun g => by rw [cost,balanced_bill,show H - H/2 = (H+1)/2 by omega]⟩

omit [NeZero d] in
theorem forward_run [DecidableEq V] (s t : V) :
    Correct s t (plan (d := d) s t (List.finRange H) []) ∧
    Opaque false s t (plan (d := d) s t (List.finRange H) []) ∧
    ∀ g : Graph d H V, (trace g (plan s t (List.finRange H) [])).length = S d H := by
  refine ⟨?_,forward_opaque _ _,?_⟩
  · intro g _
    simpa only [List.append_nil,Reaches] using (plan_exact g s t (List.finRange H) []).1
  · intro g
    simpa [S] using (plan_exact g s t (List.finRange H) []).2

/-- Uniform budgets on the finite hard universe. No initial graph-specific advice. -/
def budgets (d H : ℕ) [NeZero d] (both : Bool) : Set ℕ :=
  {n | ∃ T : Policy d H, Correct (root false) (root true) T ∧
    Opaque both (root false) (root true) T ∧
    ∀ g : Network d H, Simple g → (trace g T).length ≤ n}

theorem forward_only_exact_total (d H : ℕ) [NeZero d] :
    IsLeast (budgets d H false) (S d H) := by
  obtain ⟨ok,leg,cost⟩ := forward_run (d := d) (H := H)
    (root false : Vertex d H) (root true)
  constructor
  · exact ⟨_,ok,leg,fun g _ => (cost g).le⟩
  · rintro n ⟨T,h,l,c⟩
    exact (forward_lower T h l).trans (c _ base_simple)

theorem bidirectional_exact_total (d H : ℕ) [NeZero d] :
    IsLeast (budgets d H true) (S d (H/2) + S d ((H+1)/2)) := by
  rw [← balanced_bill]
  obtain ⟨ok,leg,cost⟩ := canonical_mitm_matches_bill (d := d) (H := H)
    (root false : Vertex d H) (root true)
  constructor
  · exact ⟨_,ok,leg,fun g _ => (cost g).le⟩
  · rintro n ⟨T,h,_,c⟩
    exact (all_layers_switch_bill T h).1.trans (c _ base_simple)

theorem split_floor (a b : ℕ) : bill d (a+b) ≤ S d a + S d b := by
  obtain ⟨ok,_,cost⟩ := split_run (d := d) (root false : Vertex d (a+b))
    (root true) a (show a ≤ a+b by omega)
  have h := (all_layers_switch_bill _ ok).1
  rwa [cost,Nat.add_sub_cancel_left] at h

/-- Uniqueness is about the unordered split lengths, not about policy syntax. -/
theorem optimal_split_iff (hd : 1 < d) (a b : ℕ) :
    bill d (a+b) = S d a + S d b ↔ a ≤ b+1 ∧ b ≤ a+1 := by
  refine ⟨fun eq => ?_,fun h => bill_split d a b h.1 h.2⟩
  constructor
  · by_contra! bad
    have h := split_floor (d := d) (a-1) (b+1)
    rw [show a-1+(b+1) = a+b by omega,eq] at h
    have e := strict_exchange hd (show b < a-1 by omega)
    rw [show a-1+1 = a by omega] at e
    exact (not_lt_of_ge h) e
  · by_contra! bad
    have h := split_floor (d := d) (b-1) (a+1)
    rw [show b-1+(a+1) = a+b by omega,eq,add_comm (S d a)] at h
    have e := strict_exchange hd (show a < b-1 by omega)
    rw [show b-1+1 = b by omega] at e
    exact (not_lt_of_ge h) e

theorem unary_ties (a b : ℕ) : bill 1 (a+b) = S 1 a + S 1 b ∧ S 1 (a+b) = a+b := by
  simp [bill,S]

/-! ## Realized instances and a policy that misses a switch -/

def bridge (i : Fin H) : Network d H :=
  switched (i,0) (root false) (root true)

theorem bridge_hit (i : Fin H) :
    Simple (bridge (d := d) i) ∧ Reaches (bridge (d := d) i) (root false) (root true) := by
  refine ⟨switch_simple _ _ _ Bool.false_ne_true,?_⟩
  obtain ⟨l,r,cut,_,_⟩ := cut_at i
  have nd := List.nodup_finRange H
  rw [cut,List.nodup_append,List.nodup_cons] at nd
  have il : i ∉ l := fun h => nd.2.2 i h i (by simp) rfl
  have ez : ∀ b s, embed (H := H) (d := d) b s (fun _ => 0) = root b := by
    intro b s
    simp [embed,root]
  have inv : (base i (0 : Fin d)).symm (root true) = root true := by
    simp [base,root,shift]
  simpa only [bridge,ez,inv] using
    switch_hit i (0 : Fin d) l r cut il nd.2.1.1 (fun _ => 0) (fun _ => 0)

def Realized (d H f m : ℕ) [NeZero d] : Prop :=
  IsLeast (budgets d H false) f ∧ IsLeast (budgets d H true) m ∧
  Simple (base : Network d H) ∧ ¬ Reaches (base : Network d H) (root false) (root true) ∧
  ∃ i : Fin H, Simple (bridge (d := d) i) ∧
    Reaches (bridge (d := d) i) (root false) (root true)

theorem binary_ports : Realized 2 5 62 20 := by
  exact ⟨by simpa only [show S 2 5 = 62 by decide] using forward_only_exact_total 2 5,
    by simpa only [show S 2 (5/2) + S 2 ((5+1)/2) = 20 by decide] using
      bidirectional_exact_total 2 5, base_simple,base_miss,2,bridge_hit _⟩

theorem ternary_ports : Realized 3 4 120 24 := by
  exact ⟨by simpa only [show S 3 4 = 120 by decide] using forward_only_exact_total 3 4,
    by simpa only [show S 3 (4/2) + S 3 ((4+1)/2) = 24 by decide] using
      bidirectional_exact_total 3 4, base_simple,base_miss,1,bridge_hit _⟩

theorem binary_ternary_port_witnesses :
    Realized 2 5 62 20 ∧ Realized 3 4 120 24 :=
  ⟨binary_ports, ternary_ports⟩

/-- This mixed policy checks only the two outer zero ports. -/
def skipMiddle : Policy 2 3 :=
  .ask ⟨false,0,0,root false⟩ fun x =>
    .ask ⟨true,2,0,root true⟩ fun y => .done (decide (x = y))

def middle : Network 2 3 := bridge 1

theorem missed_switch_countermodel :
    Simple (base : Network 2 3) ∧ Simple middle ∧
    ¬ Reaches (base : Network 2 3) (root false) (root true) ∧
    Reaches middle (root false) (root true) ∧
    trace middle skipMiddle = trace base skipMiddle ∧
    result middle skipMiddle = result base skipMiddle ∧
    ¬ Correct (root false) (root true) skipMiddle := by
  have hw := bridge_hit (d := 2) (1 : Fin 3)
  have same : ∀ q ∈ trace base skipMiddle, oracle middle q = oracle base q := by
    intro q hq
    simp only [skipMiddle, trace, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · apply switch_local <;> intro e <;>
        exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun t => t.1.1) e)
    · apply switch_local <;> intro e <;>
        exact (by decide : (2 : Fin 3) ≠ 1) (congrArg (fun t => t.1.1) e)
  have h := replay base middle skipMiddle same
  refine ⟨base_simple,hw.1,base_miss,hw.2,h.1,h.2,?_⟩
  intro ok
  exact base_miss ((ok _ base_simple).mp (h.2.symm.trans ((ok _ hw.1).mpr hw.2)))

/-- Charging only forward calls while supplying free inverse calls breaks that floor.
    Even charging both orientations already beats the forward-only budget. -/
theorem inverse_access_escape :
    ∃ T : Policy 2 5, Correct (root false) (root true) T ∧
      Opaque true (root false) (root true) T ∧
      (∀ g : Network 2 5, (trace g T).length < S 2 5) ∧
      ¬ Opaque false (root false) (root true) T := by
  obtain ⟨ok,leg,cost⟩ := canonical_mitm_matches_bill (d := 2) (H := 5)
    (root false : Vertex 2 5) (root true)
  have gap : bill 2 5 < S 2 5 := by decide
  exact ⟨_,ok,leg,fun g => (cost g).trans_lt gap,
    fun h => (not_lt_of_ge (forward_lower _ ok h)) ((cost base).trans_lt gap)⟩

/-! ## Kernel dependencies -/

#print axioms S_succ
#print axioms S_branch
#print axioms reversed_sum
#print axioms bill_split
#print axioms balanced_bill
#print axioms strict_exchange
#print axioms inverse_simple
#print axioms walk_append
#print axioms walk_reverse
#print axioms replay
#print axioms batch_run
#print axioms requests_length
#print axioms front_spec
#print axioms expand_run
#print axioms legal_batch
#print axioms expand_legal
#print axioms plan_exact
#print axioms plan_opaque
#print axioms forward_opaque
#print axioms base_simple
#print axioms base_keeps_side
#print axioms base_miss
#print axioms set_digits
#print axioms embed_inj
#print axioms switch_simple
#print axioms unchanged_walk
#print axioms switch_hit
#print axioms switch_local
#print axioms cover_pair
#print axioms forward_side
#print axioms no_right_read
#print axioms cut_at
#print axioms count_side
#print axioms group_lower
#print axioms sum_groups
#print axioms all_layers_switch_bill
#print axioms forward_lower
#print axioms split_run
#print axioms canonical_mitm_matches_bill
#print axioms forward_run
#print axioms forward_only_exact_total
#print axioms bidirectional_exact_total
#print axioms split_floor
#print axioms optimal_split_iff
#print axioms unary_ties
#print axioms bridge_hit
#print axioms binary_ports
#print axioms ternary_ports
#print axioms binary_ternary_port_witnesses
#print axioms missed_switch_countermodel
#print axioms inverse_access_escape

end Jubilee.V8.M18
