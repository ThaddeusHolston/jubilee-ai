import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/- [PROVED-LEAN] All names below are local to this file. The replay alphabet is
   a typed parent tuple, exact hit values and deterministic local results.
   The oracle section separately permits paid observation of an entire local map.
   The boundary game observes paths and prices, with free reuse after purchase. -/
namespace Replay
open Finset
variable {V A : Type} [DecidableEq V]

/-- The finite carrier is nodes together with any isolated extra demands.
    Every edge is internal. Rank is a supplied DAG certificate. -/
structure DAG (V : Type) where
  nodes : Finset V
  uses : V → V → Prop
  rank : V → ℕ
  edge : ∀ {v u}, uses v u → v ∈ nodes ∧ u ∈ nodes ∧ rank u < rank v

variable (g : DAG V) (R H : Finset V)
inductive Need : V → Prop
  | target {v} : v ∈ R → v ∉ H → Need v
  | parent {u v} : Need v → g.uses v u → u ∉ H → Need u

noncomputable def D : Finset V := by
  classical
  exact (g.nodes ∪ R).filter (Need g R H)

theorem mem_D (v : V) : v ∈ D g R H ↔ Need g R H v := by
  classical
  rw [D, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  cases h with
  | target hv _ => exact mem_union_right _ hv
  | parent _ e _ => exact mem_union_left _ (g.edge e).2.1

theorem misses {v : V} (h : v ∈ D g R H) : v ∉ H := by
  cases (mem_D g R H v).mp h with
  | target _ m => exact m
  | parent _ _ m => exact m

def Closed (B W : Finset V) : Prop :=
  ∀ v ∈ W, ∀ u, g.uses v u → u ∉ B → u ∈ W

def Plan (W : Finset V) : Prop :=
  (∀ v ∈ R, v ∉ H → v ∈ W) ∧ Closed g H W

theorem least_plan :
    Plan g R H (D g R H) ∧ ∀ W, Plan g R H W → D g R H ⊆ W := by
  refine ⟨⟨fun v hv m => (mem_D g R H v).mpr (.target hv m), ?_⟩, ?_⟩
  · exact fun v hv u e m => (mem_D g R H u).mpr (.parent ((mem_D g R H v).mp hv) e m)
  · intro W hp v hv
    rw [mem_D] at hv
    induction hv with
    | target a b => exact hp.1 _ a b
    | parent _ e m ih => exact hp.2 _ ih _ e m

def work (w : V → ℕ) (W : Finset V) := ∑ v ∈ W, w v
def bill (w : V → ℕ) (xs : List V) := (xs.map w).sum

theorem weighted_lower (w : V → ℕ) {W : Finset V} (hp : Plan g R H W) :
    work w (D g R H) ≤ work w W :=
  sum_le_sum_of_subset ((least_plan g R H).2 W hp)

/-- Before executing the head, B is precisely the initial hits and earlier outputs. -/
def Ordered : Finset V → List V → Prop
  | _, [] => True
  | B, v :: vs => (∀ u, g.uses v u → u ∈ B) ∧ Ordered (insert v B) vs

theorem topological (W : Finset V) (h : Closed g H W) :
    ∃ xs : List V, xs.Nodup ∧ xs.toFinset = W ∧ Ordered g H xs := by
  induction W using Finset.strongInductionOn generalizing H with
  | _ W ih =>
    by_cases hn : W.Nonempty
    · obtain ⟨v, hv, least⟩ := W.exists_min_image g.rank hn
      have ready : ∀ u, g.uses v u → u ∈ H := by
        intro u e
        by_contra m
        exact (Nat.not_le_of_gt (g.edge e).2.2) (least u (h v hv u e m))
      have rest : Closed g (insert v H) (W.erase v) := by
        intro t ht u e m
        simp only [mem_insert, not_or] at m
        exact mem_erase.mpr ⟨m.1, h t (mem_erase.mp ht).2 u e m.2⟩
      obtain ⟨ys, nd, eq, ok⟩ := ih _ (erase_ssubset hv) _ rest
      have out : v ∉ ys := fun a => notMem_erase v W (eq ▸ List.mem_toFinset.mpr a)
      exact ⟨v :: ys, List.nodup_cons.mpr ⟨out, nd⟩,
        by rw [List.toFinset_cons, eq, insert_erase hv], ready, ok⟩
    · exact ⟨[], by simp, by simp [not_nonempty_iff_eq_empty.mp hn], trivial⟩

theorem repeated_cost (w : V → ℕ) (xs : List V) :
    work w xs.toFinset ≤ bill w xs := by
  induction xs with
  | nil => simp [work, bill]
  | cons v vs ih =>
    simp only [work, bill, List.toFinset_cons, List.map_cons, List.sum_cons] at *
    by_cases h : v ∈ vs.toFinset
    · rw [insert_eq_of_mem h]; omega
    · rw [sum_insert h]; omega

theorem ordered_closed (xs : List V) (h : Ordered g H xs) : Closed g H xs.toFinset := by
  induction xs generalizing H with
  | nil => simp [Closed]
  | cons v vs ih =>
    rw [Ordered] at h
    intro t ht u e m
    rw [List.toFinset_cons, mem_insert] at ht ⊢
    rcases ht with rfl | ht
    · exact (m (h.1 u e)).elim
    · by_cases hu : u = v
      · exact Or.inl hu
      · exact Or.inr (ih _ h.2 t ht u e (by simp [hu, m]))

abbrev Op (G : DAG V) (X : Type) := (v : V) → ({u // G.uses v u} → X) → X

def cold (f : Op g A) (v : V) : A :=
  f v (fun u => cold f u.val)
termination_by g.rank v
decreasing_by exact (g.edge u.property).2.2

def run (f : Op g A) (s : V → A) : List V → (V → A)
  | [] => s
  | v :: vs => run f (Function.update s v (f v (fun u => s u.val))) vs

def Agrees (s t : V → A) (B : Finset V) := ∀ v ∈ B, s v = t v

theorem replay_exact (f q : Op g A) (s : V → A) (xs : List V)
    (ord : Ordered g H xs) (valid : Agrees s (cold g f) H)
    (same : ∀ v ∈ xs, q v = f v) :
    Agrees (run g q s xs) (cold g f) (H ∪ xs.toFinset) := by
  induction xs generalizing H s with
  | nil => simpa [run] using valid
  | cons v vs ih =>
    rw [Ordered] at ord
    have step : q v (fun u => s u.val) = cold g f v := by
      rw [same v (by simp), cold]
      exact congrArg (f v) (funext fun u => valid u.val (ord.1 _ u.property))
    rw [run, List.toFinset_cons, union_insert, ← insert_union]
    apply ih _ _ ord.2 _ (fun x hx => same x (List.mem_cons_of_mem _ hx))
    intro u hu
    by_cases e : u = v
    · subst u; simpa using step
    · rw [Function.update_of_ne e]
      exact valid u ((mem_insert.mp hu).resolve_left e)

/-- [PROVED-LEAN] Fixed circuit, exact initial hits, only listed inputs and operations.
    The second conjunct allows competitors to repeat work or evaluate superfluous nodes. -/
theorem min_legal_replay_work (w : V → ℕ) (f : Op g A) (s : V → A)
    (valid : Agrees s (cold g f) H) :
    (∃ xs : List V, xs.Nodup ∧ xs.toFinset = D g R H ∧ Ordered g H xs ∧
      Plan g R H xs.toFinset ∧ bill w xs = work w (D g R H) ∧
      Agrees (run g f s xs) (cold g f) R) ∧
    (∀ ys : List V, Ordered g H ys → R ⊆ H ∪ ys.toFinset →
      work w (D g R H) ≤ bill w ys) := by
  have hp := (least_plan g R H).1
  obtain ⟨xs, nd, eq, ord⟩ := topological g H _ hp.2
  refine ⟨⟨xs, nd, eq, ord, eq.symm ▸ hp, ?_, ?_⟩, ?_⟩
  · rw [← eq]; exact (List.sum_toFinset w nd).symm
  · intro v hv
    apply replay_exact g H f f s xs ord valid (fun _ _ => rfl)
    rw [eq, mem_union]
    exact or_iff_not_imp_left.mpr (hp.1 v hv)
  · intro ys ho hs
    exact le_trans (weighted_lower g R H w
      ⟨fun v hv m => (mem_union.mp (hs hv)).resolve_left m, ordered_closed g H ys ho⟩)
      (repeated_cost w ys)

def chain (i n : ℕ) : DAG ℕ where
  nodes := Icc i n
  uses v u := i ≤ u ∧ v = u + 1 ∧ v ≤ n
  rank := id
  edge := by intro v u h; simp only [mem_Icc, id]; omega

theorem chain_work (w : ℕ → ℕ) (i n : ℕ) (hits : Finset ℕ) :
    work w (D (chain i n) (Icc i n) hits) = ∑ k ∈ Icc i n \ hits, w k := by
  have eq : D (chain i n) (Icc i n) hits = Icc i n \ hits := by
    ext x
    rw [mem_sdiff]
    constructor
    · intro h
      refine ⟨?_, misses _ _ _ h⟩
      cases (mem_D _ _ _ x).mp h with
      | target hv _ => exact hv
      | parent _ e _ => exact ((chain i n).edge e).2.1
    · exact fun h => (mem_D _ _ _ x).mpr (.target h.1 h.2)
  rw [eq]; rfl

theorem uncached_suffix (w : ℕ → ℕ) (i n : ℕ) :
    work w (D (chain i n) (Icc i n) ∅) = ∑ k ∈ Icc i n, w k := by
  simp [chain_work]

theorem reset_suffix (w : ℕ → ℕ) (i r n : ℕ) (hr : r ≤ n + 1) :
    work w (D (chain i n) (Icc i n) (Icc r n)) = ∑ k ∈ Ico i r, w k := by
  have e : Icc i n \ Icc r n = Ico i r := by
    ext k; simp only [mem_sdiff, mem_Icc, mem_Ico]; omega
  rw [chain_work, e]

theorem reset_continuation {X T : Type} (step : X → T → X) (a b : X)
    (tail : List T) (h : a = b) : tail.foldl step a = tail.foldl step b :=
  congrArg (tail.foldl step) h

theorem final_only (w : ℕ → ℕ) (i n : ℕ) (hi : i ≤ n) :
    work w (D (chain i n) {n} ∅) = ∑ k ∈ Icc i n, w k := by
  have eq : D (chain i n) {n} ∅ = Icc i n := by
    ext x
    rw [mem_D]
    constructor
    · intro h
      cases h with
      | target hv _ => rw [mem_singleton.mp hv]; exact mem_Icc.mpr ⟨hi, le_rfl⟩
      | parent _ e _ => exact ((chain i n).edge e).2.1
    · intro hx
      obtain ⟨lo, up⟩ := mem_Icc.mp hx
      clear hx
      generalize he : n - x = d
      induction d generalizing x with
      | zero =>
        have : x = n := by omega
        subst x; exact .target (by simp) (by simp)
      | succ d ih =>
        exact .parent (ih (x+1) (by omega) (by omega) (by omega))
          ⟨lo, rfl, by omega⟩ (by simp)
  rw [eq]; rfl

/-- [PROVED-LEAN] If all later slots are stored and follow the same transitions,
    checking equality at the reset suffices to certify the whole suffix. -/
theorem reset_hits {X : Type} (old new : ℕ → X) (step : ℕ → X → X)
    (r n : ℕ) (base : old r = new r)
    (same : ∀ k, r ≤ k → k < n →
      old (k+1) = step k (old k) ∧ new (k+1) = step k (new k)) :
    Agrees old new (Icc r n) := by
  intro k hk
  obtain ⟨lo, hi⟩ := mem_Icc.mp hk
  clear hk
  induction k, lo using Nat.le_induction with
  | base => exact base
  | succ k h ih =>
    obtain ⟨a,b⟩ := same k h (by omega)
    rw [a, b, ih (by omega)]

/- [PROVED-LEAN] Common advice. A query at v returns its entire local function.
   A policy can choose queries adaptively and may return an arbitrary answer. -/
abbrev Answer (T : Finset V) (X : Type) := {v // v ∈ T} → X

inductive Policy (G : DAG V) (T : Finset V) (X : Type) where
  | done : Answer T X → Policy G T X
  | ask (v : V) (next : (({u // G.uses v u} → X) → X) → Policy G T X) : Policy G T X

variable {g R H}
def observe (f : Op g A) : Policy g R A → List V × Answer R A
  | .done a => ([], a)
  | .ask v next =>
    let z := observe f (next (f v))
    (v :: z.1, z.2)

def target (R : Finset V) (f : Op g A) : Answer R A := fun v => cold g f v.val

def Correct (Ω : Op g A → Prop) (p : Policy g R A) :=
  ∀ f, Ω f → (observe f p).2 = target R f

def Joint (R H : Finset V) (Ω : Op g A → Prop) :=
  ∃ f, Ω f ∧ ∀ j ∈ D g R H, ∃ b, Ω b ∧ (∀ v, v ≠ j → f v = b v) ∧ target R f ≠ target R b

omit [DecidableEq V] in
theorem blind (p : Policy g R A) (f b : Op g A) (j : V)
    (same : ∀ v, v ≠ j → f v = b v) (skip : j ∉ (observe f p).1) :
    (observe f p).2 = (observe b p).2 := by
  induction p with
  | done => rfl
  | ask v next ih =>
    simp only [observe, List.mem_cons, not_or] at skip
    simp only [observe, ← same v (Ne.symm skip.1)]
    exact ih _ skip.2

def acquire (R : Finset V) (s : V → A) (xs : List V) (q : Op g A) :
    List V → Policy g R A
  | [] => .done (fun v => run g q s xs v.val)
  | v :: vs => .ask v (fun a => acquire R s xs (Function.update q v a) vs)

theorem acquire_spec (R : Finset V) (s : V → A) (xs ys : List V) (q f : Op g A) :
    ∃ t : Op g A, observe f (acquire R s xs q ys) =
      (ys, fun v => run g t s xs v.val) ∧
      ∀ v, v ∈ ys ∨ q v = f v → t v = f v := by
  induction ys generalizing q with
  | nil => exact ⟨q, rfl, by simp⟩
  | cons u us ih =>
    obtain ⟨t, he, ht⟩ := ih (Function.update q u (f u))
    refine ⟨t, by simp only [acquire, observe, he], ?_⟩
    intro v h
    apply ht
    by_cases a : v = u
    · subst v; simp
    · rw [Function.update_of_ne a]; simpa [a] using h

/-- [PROVED-LEAN] Common cache is correct throughout Ω. The upper policy does
    not need joint hardness. The lower uses the same hard instance for all policies. -/
theorem oracle_bounds (R H : Finset V) (Ω : Op g A → Prop) (w : V → ℕ) (s : V → A)
    (valid : ∀ f, Ω f → Agrees s (cold g f) H) :
    (∃ p : Policy g R A, Correct Ω p ∧
      ∀ f, Ω f → bill w (observe f p).1 = work w (D g R H)) ∧
    (Joint R H Ω → ∃ f, Ω f ∧ ∀ p : Policy g R A, Correct Ω p →
      work w (D g R H) ≤ bill w (observe f p).1) := by
  constructor
  · obtain ⟨xs, nd, eq, ord⟩ := topological g H _ (least_plan g R H).1.2
    let q : Op g A := fun v _ => s v
    refine ⟨acquire R s xs q xs, ?_, ?_⟩
    · intro f hf
      obtain ⟨t, he, ht⟩ := acquire_spec R s xs xs q f
      rw [he]
      funext v
      apply replay_exact g H f t s xs ord (valid f hf) (fun u hu => ht u (.inl hu)) v.val
      rw [eq, mem_union]
      exact or_iff_not_imp_left.mpr ((least_plan g R H).1.1 _ v.property)
    · intro f _
      obtain ⟨_, he, _⟩ := acquire_spec R s xs xs q f
      rw [he, ← eq]; exact (List.sum_toFinset w nd).symm
  · rintro ⟨f, hf, hard⟩
    refine ⟨f, hf, ?_⟩
    intro p ok
    refine le_trans ?_ (repeated_cost w (observe f p).1)
    apply sum_le_sum_of_subset
    intro j hj
    obtain ⟨b, hb, same, diff⟩ := hard j hj
    rw [List.mem_toFinset]
    by_contra skip
    exact diff ((ok f hf).symm.trans ((blind p f b j same skip).trans (ok b hb)))

end Replay

namespace Boundary
open Finset
variable {N E : Type} [DecidableEq N] [Fintype E]

structure Network (N E : Type) where
  s : N
  t : N
  ne : s ≠ t
  a : E → N
  b : E → N
  cap : E → ℕ

variable (G : Network N E)
def flux (S : Finset N) (x y : N) (n : ℕ) : ℤ :=
  (if x ∈ S then (n : ℤ) else 0) - (if y ∈ S then (n : ℤ) else 0)

def net (f : E → ℕ) (S : Finset N) : ℤ := ∑ e, flux S (G.a e) (G.b e) (f e)

def Flow (f : E → ℕ) (k : ℕ) : Prop :=
  (∀ e, f e ≤ G.cap e) ∧ ∀ z, net G f {z} = flux {z} G.s G.t k

def Cut (S : Finset N) : Prop := G.s ∈ S ∧ G.t ∉ S
def price (S : Finset N) (e : E) := if G.a e ∈ S ∧ G.b e ∉ S then G.cap e else 0
def cost (S : Finset N) := ∑ e, price G S e
def Tight (f : E → ℕ) (S : Finset N) :=
  ∀ e, (G.a e ∈ S → G.b e ∉ S → f e = G.cap e) ∧
       (G.b e ∈ S → G.a e ∉ S → f e = 0)

theorem flux_sum (S : Finset N) (x y : N) (n : ℕ) :
    ∑ z ∈ S, flux {z} x y n = flux S x y n := by
  simp [flux, sum_sub_distrib]

variable {G} {f : E → ℕ} {k : ℕ} {S : Finset N}

theorem conservation (h : Flow G f k) (c : Cut G S) : net G f S = (k : ℤ) := by
  have he : ∑ z ∈ S, net G f {z} = ∑ z ∈ S, flux {z} G.s G.t k :=
    sum_congr rfl fun z _ => h.2 z
  unfold net at he
  rw [sum_comm] at he
  simp only [flux_sum] at he
  exact he.trans (by simp [flux, c.1, c.2])

theorem weak_duality (h : Flow G f k) (c : Cut G S) : k ≤ cost G S := by
  suffices hh : (k : ℤ) ≤ (cost G S : ℤ) by omega
  rw [← conservation h c, cost, Nat.cast_sum]
  apply sum_le_sum
  intro e _
  have := h.1 e
  by_cases a : G.a e ∈ S <;> by_cases b : G.b e ∈ S <;>
    simp [price, flux, a, b]; omega

theorem saturated_equality (h : Flow G f k) (c : Cut G S) (t : Tight G f S) :
    k = cost G S := by
  suffices hh : (k : ℤ) = (cost G S : ℤ) by omega
  rw [← conservation h c, cost, Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  by_cases a : G.a e ∈ S <;> by_cases b : G.b e ∈ S
  · simp [flux, price, a, b]
  · simp [flux, price, a, b, (t e).1 a b]
  · simp [flux, price, a, b, (t e).2 b a]
  · simp [flux, price, a, b]

theorem strong_certificate (h : Flow G f k) (c : Cut G S) (t : Tight G f S) :
    k = cost G S ∧ (∀ g j, Flow G g j → j ≤ k) ∧
    (∀ T, Cut G T → cost G S ≤ cost G T) := by
  have eq := saturated_equality h c t
  exact ⟨eq, fun _ _ hg => (weak_duality hg c).trans_eq eq.symm,
    fun _ hc => eq.symm.trans_le (weak_duality h hc)⟩

/-- [PROVED-LEAN] A witness for a unit transfer to x changes only arcs internal to S. -/
def Route (G : Network N E) (f : E → ℕ) (S : Finset N) (x : N) :=
  ∃ g, (∀ e, g e ≤ G.cap e) ∧
    (∀ z, net G g {z} = net G f {z} + flux {z} G.s x 1) ∧
    (∀ e, g e ≠ f e → G.a e ∈ S ∧ G.b e ∈ S)

theorem extend (all : ∀ x ∈ S, Route G f S x) {x y : N} (hx : x ∈ S) (hy : y ∉ S)
    (e : E) (d : ℕ) (hd : d ≤ G.cap e)
    (ends : (G.a e = x ∧ G.b e = y ∧ d = f e + 1) ∨
      (G.a e = y ∧ G.b e = x ∧ f e = d + 1)) :
    ∀ z ∈ insert y S, Route G f (insert y S) z := by
  classical
  intro z hz
  rcases mem_insert.mp hz with eqzy | old
  · subst z
    obtain ⟨g, bg, bal, supp⟩ := all x hx
    have ge : g e = f e := by
      by_contra ne
      obtain ⟨ha, hb⟩ := supp e ne
      rcases ends with p | p
      · exact hy (p.2.1 ▸ hb)
      · exact hy (p.1 ▸ ha)
    let q := Function.update g e d
    refine ⟨q, ?_, ?_, ?_⟩
    · intro i
      by_cases eq : i = e
      · subst i; simpa [q] using hd
      · simpa [q, eq] using bg i
    · intro z
      have same : ∑ i ∈ univ.erase e, flux {z} (G.a i) (G.b i) (q i) =
          ∑ i ∈ univ.erase e, flux {z} (G.a i) (G.b i) (g i) := by
        apply sum_congr rfl
        intro i hi
        rw [show q i = g i from Function.update_of_ne (mem_erase.mp hi).1 _ _]
      have h := bal z
      unfold net at h ⊢
      rw [← sum_erase_add _ _ (mem_univ e), ge] at h
      rw [← sum_erase_add _ _ (mem_univ e), same, show q e = d by simp [q]]
      have step : flux {z} (G.a e) (G.b e) d + flux {z} G.s x 1 =
          flux {z} (G.a e) (G.b e) (f e) + flux {z} G.s y 1 := by
        rcases ends with p | p <;> rw [p.1, p.2.1, p.2.2] <;>
          unfold flux <;> split_ifs <;> omega
      omega
    · intro i hi
      by_cases eq : i = e
      · subst i
        rcases ends with p | p <;> simp [p.1, p.2.1, hx]
      · have hh := supp i (by simpa [q, eq] using hi)
        exact ⟨mem_insert_of_mem hh.1, mem_insert_of_mem hh.2⟩
  · obtain ⟨g, bg, bal, supp⟩ := all z old
    exact ⟨g, bg, bal, fun e he => ⟨mem_insert_of_mem (supp e he).1,
      mem_insert_of_mem (supp e he).2⟩⟩

variable [Fintype N]

theorem maximal_tight (h : Flow G f k) (maximal : ∀ q, ¬ Flow G q (k+1)) :
    ∃ S, Cut G S ∧ Tight G f S := by
  classical
  let good (T : Finset N) := G.s ∈ T ∧ ∀ x ∈ T, Route G f T x
  have first : good {G.s} := by
    refine ⟨by simp, ?_⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨f, h.1, by simp [flux], fun _ hn => (hn rfl).elim⟩
  obtain ⟨S, hs, big⟩ := (univ.filter good).exists_max_image Finset.card
    ⟨_, mem_filter.mpr ⟨mem_univ _, first⟩⟩
  obtain ⟨src, routes⟩ := (mem_filter.mp hs).2
  have block : ∀ y ∉ S, ¬ (∀ z ∈ insert y S, Route G f (insert y S) z) := by
    intro y hy aug
    have le := big (insert y S) (mem_filter.mpr ⟨mem_univ _, mem_insert_of_mem src, aug⟩)
    rw [card_insert_of_notMem hy] at le
    omega
  refine ⟨S, ⟨src, ?_⟩, ?_⟩
  · intro ht
    obtain ⟨q, bq, eq, _⟩ := routes G.t ht
    apply maximal q
    refine ⟨bq, ?_⟩
    intro z
    rw [eq, h.2]
    unfold flux; split_ifs <;> omega
  · intro e
    constructor
    · intro ha hb
      have := h.1 e
      by_contra ne
      exact block _ hb (extend routes ha hb e (f e + 1) (by omega) (.inl ⟨rfl, rfl, rfl⟩))
    · intro hb ha
      have := h.1 e
      by_contra ne
      exact block _ ha (extend routes hb ha e (f e - 1) (by omega) (.inr ⟨rfl, rfl, by omega⟩))

theorem integral_max_flow (G : Network N E) :
    ∃ f k S, Flow G f k ∧ Cut G S ∧ Tight G f S ∧ k = cost G S := by
  classical
  have c : Cut G {G.s} := ⟨by simp, by simp [Ne.symm G.ne]⟩
  let P (k : ℕ) := ∃ f, Flow G f k
  have zero : P 0 := ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [net, flux]⟩
  let k := Nat.findGreatest P (cost G {G.s})
  obtain ⟨f, h⟩ : P k := Nat.findGreatest_spec (Nat.zero_le _) zero
  have maximal : ∀ q, ¬ Flow G q (k+1) := by
    intro q hq
    have le : k+1 ≤ k := Nat.le_findGreatest (weak_duality hq c) (show P (k+1) from ⟨q, hq⟩)
    omega
  obtain ⟨S, hc, ht⟩ := maximal_tight h maximal
  exact ⟨f, k, S, h, hc, ht, saturated_equality h hc ht⟩

section Split
variable {V : Type} [DecidableEq V] [Fintype V]
abbrev Node (V : Type) := Bool ⊕ (V × Bool)
abbrev Link (V : Type) := V ⊕ V ⊕ (V × V)
abbrev Arc (V : Type) := V ⊕ Link V
def source : Node V := .inl false
def sink : Node V := .inl true
def ip (v : V) : Node V := .inr (v, false)
def op (v : V) : Node V := .inr (v, true)

variable (g : Replay.DAG V) (I R : Finset V) (c : V → ℕ)
def start : Link V → Node V
  | .inl _ => source
  | .inr (.inl v) => op v
  | .inr (.inr (u,_)) => op u
def stop : Link V → Node V
  | .inl v => ip v
  | .inr (.inl _) => sink
  | .inr (.inr (_,v)) => ip v
def link : Link V → Prop
  | .inl v => v ∈ I
  | .inr (.inl v) => v ∈ R
  | .inr (.inr (u,v)) => g.uses v u

def big (c : V → ℕ) := (∑ v, c v) + 1
open scoped Classical in
noncomputable def splitNet : Network (Node V) (Arc V) where
  s := source
  t := sink
  ne := by simp [source, sink]
  a := Sum.elim ip start
  b := Sum.elim op stop
  cap := Sum.elim c (fun e => if link g I R e then big c else 0)

def sealedSide (S : Finset (Node V)) :=
  ∀ e, link g I R e → start e ∈ S → stop e ∈ S
def boundary (S : Finset (Node V)) : Finset V :=
  univ.filter fun v => ip v ∈ S ∧ op v ∉ S

/-- Reach the input of v without buying a prior vertex. A path of length zero counts. -/
inductive Reach (B : Finset V) : V → Prop
  | seed {v} : v ∈ I → Reach B v
  | step {v u} : Reach B u → u ∉ B → g.uses v u → Reach B v

def Intercept (B : Finset V) := ∀ v ∈ R, Reach g I B v → v ∈ B

theorem cheap_sealed {S : Finset (Node V)} (cheap : cost (splitNet g I R c) S < big c) :
    sealedSide g I R S := by
  intro e he hin
  by_contra hout
  have h : price (splitNet g I R c) S (.inr e) ≤ cost (splitNet g I R c) S :=
    single_le_sum (f := price (splitNet g I R c) S) (fun i _ => Nat.zero_le _) (mem_univ _)
  have eq : price (splitNet g I R c) S (.inr e) = big c := by
    simp [price, splitNet, he, hin, hout]
  rw [eq] at h
  exact (Nat.not_le_of_gt cheap) h

theorem boundary_cost {S : Finset (Node V)} (closed : sealedSide g I R S) :
    cost (splitNet g I R c) S = Replay.work c (boundary S) := by
  have zero : ∀ e, price (splitNet g I R c) S (.inr e) = 0 := by
    intro e
    by_cases he : link g I R e
    · by_cases ha : start e ∈ S
      · simp [price, splitNet, closed e he ha]
      · simp [price, splitNet, ha]
    · simp [price, splitNet, he]
  rw [cost, Fintype.sum_sum_type, Replay.work, boundary, sum_filter]
  simp only [zero, sum_const_zero, add_zero]
  rfl

theorem boundary_blocks {S : Finset (Node V)} (cut : Cut (splitNet g I R c) S)
    (closed : sealedSide g I R S) : Intercept g I R (boundary S) := by
  have reach : ∀ v, Reach g I (boundary S) v → ip v ∈ S := by
    intro v hv
    induction hv with
    | seed h => exact closed (.inl _) h cut.1
    | @step v u _ free e ih =>
      apply closed (.inr (.inr (u,v))) e
      change op u ∈ S
      by_contra no
      exact free (mem_filter.mpr ⟨mem_univ _, ih, no⟩)
  intro v hv path
  exact mem_filter.mpr ⟨mem_univ _, reach v path,
    fun h => cut.2 (closed (.inr (.inl v)) hv h)⟩

theorem separator_cut {B : Finset V} (ok : Intercept g I R B) :
    ∃ S, Cut (splitNet g I R c) S ∧ cost (splitNet g I R c) S ≤ Replay.work c B := by
  classical
  let pred : Node V → Prop := Sum.elim (fun b => b = false)
    (fun p => Reach g I B p.1 ∧ (p.2 = true → p.1 ∉ B))
  let S := univ.filter pred
  have hi (v : V) : ip v ∈ S ↔ Reach g I B v := by simp [S, pred, ip]
  have ho (v : V) : op v ∈ S ↔ Reach g I B v ∧ v ∉ B := by simp [S, pred, op]
  have cut : Cut (splitNet g I R c) S := by
    change source ∈ S ∧ sink ∉ S
    simp [S, pred, source, sink]
  have closed : sealedSide g I R S := by
    rintro (v | v | ⟨u,v⟩) e h
    · exact (hi v).mpr (.seed e)
    · have p := (ho v).mp h
      exact (p.2 (ok v e p.1)).elim
    · have p := (ho u).mp h
      exact (hi v).mpr (.step p.1 p.2 e)
  refine ⟨S, cut, ?_⟩
  rw [boundary_cost g I R c closed]
  apply sum_le_sum_of_subset
  intro v hv
  obtain ⟨_, a, b⟩ := mem_filter.mp hv
  by_contra no
  exact b ((ho v).mpr ⟨(hi v).mp a, no⟩)

theorem vertex_weak {f : Arc V → ℕ} {k : ℕ} {B : Finset V}
    (h : Flow (splitNet g I R c) f k) (ok : Intercept g I R B) :
    k ≤ Replay.work c B := by
  obtain ⟨_, cut, le⟩ := separator_cut g I R c ok
  exact le_trans (weak_duality h cut) le

/-- [PROVED-LEAN] Every dirty path is intercepted, endpoints purchasable.
    No fresh downstream evaluations are billed in this objective. -/
theorem vertex_strong :
    ∃ f k S B, Flow (splitNet g I R c) f k ∧ Cut (splitNet g I R c) S ∧
      Tight (splitNet g I R c) f S ∧ Intercept g I R B ∧ k = Replay.work c B ∧
      (∀ q j, Flow (splitNet g I R c) q j → j ≤ k) ∧
      (∀ T, Intercept g I R T → k ≤ Replay.work c T) := by
  obtain ⟨f,k,S,h,hc,ht,eq⟩ := integral_max_flow (splitNet g I R c)
  have small := vertex_weak g I R c h (B := univ) (fun v _ _ => mem_univ v)
  have cl := cheap_sealed g I R c (S := S) (by rw [← eq]; exact Nat.lt_succ_of_le small)
  exact ⟨f,k,S,boundary S,h,hc,ht,boundary_blocks g I R c hc cl,
    eq.trans (boundary_cost g I R c cl), (strong_certificate h hc ht).2.1,
    fun _ => vertex_weak g I R c h⟩

end Split

def pairDAG : Replay.DAG Bool where
  nodes := univ
  uses v u := v = true ∧ u = false
  rank b := if b then 1 else 0
  edge := by rintro v u ⟨rfl,rfl⟩; simp

theorem separation :
    Replay.work (fun _ => 1) (Replay.D pairDAG {true} ∅) = 2 ∧
    Intercept pairDAG {false} {true} {false} ∧
    Replay.work (fun _ => 1) ({false} : Finset Bool) = 1 ∧
    ∀ B, Intercept pairDAG {false} {true} B → 1 ≤ Replay.work (fun _ => 1) B := by
  have last : Replay.Need pairDAG {true} ∅ true := .target (by simp) (by simp)
  have eq : Replay.D pairDAG {true} ∅ = univ := by
    ext b
    rw [Replay.mem_D, iff_true_intro (mem_univ _), iff_true]
    cases b
    · exact .parent last ⟨rfl,rfl⟩ (by simp)
    · exact last
  refine ⟨by rw [eq, Replay.work, Fintype.sum_bool], ?_, by simp [Replay.work], ?_⟩
  · intro v hv p
    cases p with
    | seed h => exact h
    | step _ m e => exact (m (mem_singleton.mpr e.2)).elim
  · intro B hb
    have ne : B.Nonempty := by
      by_cases a : false ∈ B
      · exact ⟨_, a⟩
      · exact ⟨true, hb true (by simp) (.step (.seed (by simp : false ∈ ({false} : Finset Bool)))
          a ⟨rfl,rfl⟩)⟩
    simpa [Replay.work] using card_pos.mpr ne

end Boundary

#print axioms Replay.mem_D
#print axioms Replay.misses
#print axioms Replay.least_plan
#print axioms Replay.weighted_lower
#print axioms Replay.topological
#print axioms Replay.repeated_cost
#print axioms Replay.ordered_closed
#print axioms Replay.replay_exact
#print axioms Replay.min_legal_replay_work
#print axioms Replay.chain_work
#print axioms Replay.uncached_suffix
#print axioms Replay.reset_suffix
#print axioms Replay.reset_continuation
#print axioms Replay.final_only
#print axioms Replay.reset_hits
#print axioms Replay.blind
#print axioms Replay.acquire_spec
#print axioms Replay.oracle_bounds
#print axioms Boundary.flux_sum
#print axioms Boundary.conservation
#print axioms Boundary.weak_duality
#print axioms Boundary.saturated_equality
#print axioms Boundary.strong_certificate
#print axioms Boundary.extend
#print axioms Boundary.maximal_tight
#print axioms Boundary.integral_max_flow
#print axioms Boundary.cheap_sealed
#print axioms Boundary.boundary_cost
#print axioms Boundary.boundary_blocks
#print axioms Boundary.separator_cut
#print axioms Boundary.vertex_weak
#print axioms Boundary.vertex_strong
#print axioms Boundary.separation
