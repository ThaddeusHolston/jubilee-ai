import Init

/- V3-A06. The observation and the local packet compiler are fixed throughout a run.
   "Bits" below includes framing, tie order and all mutable serving parameters. -/
namespace VisionCIL

abbrev Bits := List UInt8
structure ExampleBlock where
  label : Nat
  group : Nat
  ownData : Bits

structure Slot where
  label : Nat
  group : Nat
  packet : Bits

abbrev Bank := List Slot
abbrev Compiler := ExampleBlock → Bits

def train (f : Compiler) (xs : List ExampleBlock) : Bank :=
  xs.map fun b => ⟨b.label, b.group, f b⟩

def excise (s : Nat → Bool) (b : Bank) := b.filter fun p => !(s p.label)

def cold (f : Compiler) (s : Nat → Bool) (xs : List ExampleBlock) :=
  train f (xs.filter fun b => !(s b.label))

theorem hot_cold (f : Compiler) (s : Nat → Bool) (xs : List ExampleBlock) :
    excise s (train f xs) = cold f s xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : s x.label <;> simp [excise, train, cold, h] at ih ⊢ <;> exact ih

def debit (b : Bank) (k : Nat) : Bank := excise (fun i => decide (i = k)) b

theorem sequential_erase (b : Bank) (ks : List Nat) :
    ks.foldl debit b = excise (fun k => ks.contains k) b := by
  induction ks generalizing b with
  | nil =>
    unfold excise
    simp only [List.foldl_nil]
    symm
    apply List.filter_eq_self.mpr
    intro p _
    rfl
  | cons k ks ih =>
    rw [List.foldl_cons, ih]
    simp [debit, excise, List.filter_filter, Bool.and_comm]

theorem logit_bytes {X : Type} (eval : Bank → X → Bits) (x : X)
    (f : Compiler) (xs : List ExampleBlock) (ks : List Nat) :
    eval (ks.foldl debit (train f xs)) x =
      eval (cold f (fun k => ks.contains k) xs) x := by
  rw [sequential_erase, hot_cold]

def localBank (b : Bank) (g : Nat) := b.filter (fun p => p.group == g)

structure Test (X : Type) where
  obs : X
  group : Nat
  label : Nat

variable {X : Type}
abbrev Router (X : Type) := Bank → X → Nat
abbrev Head (X : Type) := Bank → X → Nat

def routeOK (r : Router X) (b : Bank) (t : Test X) := r b t.obs == t.group

def within (h : Head X) (b : Bank) (t : Test X) :=
  h (localBank b t.group) t.obs == t.label

-- Disjoint output groups. Head has no access to other groups or the true label.
def hit (r : Router X) (h : Head X) (b : Bank) (t : Test X) :=
  let g := r b t.obs
  (g == t.group) && (h (localBank b g) t.obs == t.label)

theorem hit_factor (r : Router X) (h : Head X) (b : Bank) (t : Test X) :
    hit r h b t = (routeOK r b t && within h b t) := by
  cases q : (r b t.obs == t.group) with
  | false => simp [hit, routeOK, q]
  | true =>
    have e := eq_of_beq q
    simp [hit, routeOK, within, e]

theorem sealed_extension (b more : Bank) (g : Nat)
    (fresh : ∀ p ∈ more, p.group ≠ g) :
    localBank (b ++ more) g = localBank b g := by
  have empty : localBank more g = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    simp [fresh p hp]
  unfold localBank at *
  rw [List.filter_append, empty, List.append_nil]

theorem zero_bwt_sample (r : Router X) (h : Head X) (a b : Bank) (t : Test X)
    (same : localBank a t.group = localBank b t.group)
    (ra : routeOK r a t = true) (rb : routeOK r b t = true) :
    hit r h b t = hit r h a t := by
  simp [hit_factor, ra, rb, within, same]

theorem zero_bwt_panel (r : Router X) (h : Head X) (a b : Bank) (ts : List (Test X))
    (ok : ∀ t ∈ ts, localBank a t.group = localBank b t.group ∧
       routeOK r a t = true ∧ routeOK r b t = true) :
    ts.map (hit r h b) = ts.map (hit r h a) := by
  apply List.map_congr_left
  intro t ht
  exact zero_bwt_sample r h a b t (ok t ht).1 (ok t ht).2.1 (ok t ht).2.2

def routed (r : Router X) (b : Bank) (ts : List (Test X)) := ts.filter (routeOK r b)

theorem joint_hits (r : Router X) (h : Head X) (b : Bank) (ts : List (Test X)) :
    ts.filter (hit r h b) = (routed r b ts).filter (within h b) := by
  unfold routed
  rw [List.filter_filter]
  apply congrArg (fun p => ts.filter p)
  funext t
  rw [hit_factor, Bool.and_comm]

-- Exact fraction identity by cross multiplication. R = 0 handled separately.
theorem accuracy_product (r : Router X) (h : Head X) (b : Bank) (ts : List (Test X)) :
    (ts.filter (hit r h b)).length * (ts.length * (routed r b ts).length) =
    ((routed r b ts).length * ((routed r b ts).filter (within h b)).length) *
      ts.length := by
  rw [joint_hits]
  exact (Nat.mul_left_comm _ _ _).trans (by simp [Nat.mul_comm])

theorem error_split (r : Router X) (h : Head X) (b : Bank) (ts : List (Test X)) :
    ts.length - (ts.filter (hit r h b)).length =
      (ts.length - (routed r b ts).length) +
      ((routed r b ts).length - ((routed r b ts).filter (within h b)).length) := by
  have u : (routed r b ts).length ≤ ts.length := List.length_filter_le _ _
  have v := List.length_filter_le (within h b) (routed r b ts)
  rw [joint_hits]
  omega

theorem no_routes (r : Router X) (h : Head X) (b : Bank) (ts : List (Test X))
    (z : routed r b ts = []) : ts.filter (hit r h b) = [] := by
  rw [joint_hits, z]
  rfl

-- Finite observation bins (mass for group A, mass for B). Common A-acceptance
-- probability q/D on each bin. A rejection and B acceptance are both errors.
structure Bin where
  obsID : Nat
  a : Nat
  b : Nat

def overlap (xs : List Bin) : Nat := (xs.map fun p => min p.a p.b).sum

def misses (xs : List Bin) (d : Nat) (q : Bin → Nat) :=
  (xs.map fun p => p.a * (d - q p) + p.b * q p).sum

theorem wall_f1 (xs : List Bin) (d : Nat) (q : Bin → Nat)
    (ok : ∀ p, q p ≤ d) : overlap xs * d ≤ misses xs d q := by
  induction xs with
  | nil => simp [overlap, misses]
  | cons p xs ih =>
    have w : min p.a p.b * d ≤ p.a * (d - q p) + p.b * q p := by
      calc
        _ = min p.a p.b * (d - q p + q p) := by rw [Nat.sub_add_cancel (ok p)]
        _ ≤ _ := by
          rw [Nat.mul_add]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
            (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))
    simp only [overlap, misses, List.map_cons, List.sum_cons, Nat.add_mul] at ih ⊢
    exact Nat.add_le_add w ih

theorem cil_floor (r : Router X) (h : Head X) (b : Bank) (ts : List (Test X))
    (xs : List Bin) (q : Bin → Nat) (ok : ∀ p, q p ≤ 1)
    (accounted : misses xs 1 q ≤ ts.length - (routed r b ts).length) :
    overlap xs ≤ ts.length - (ts.filter (hit r h b)).length := by
  have f := wall_f1 xs 1 q ok
  rw [Nat.mul_one] at f
  rw [error_split]
  exact Nat.le_trans (Nat.le_trans f accounted) (Nat.le_add_right _ _)

theorem alias_pair (r : Router X) (h : Head X) (b : Bank) (u v : Test X)
    (aliasing : u.obs = v.obs) (conflict : u.group ≠ v.group) :
    hit r h b u = false ∨ hit r h b v = false := by
  by_cases ru : r b u.obs = u.group
  · right
    have rv : (r b v.obs == v.group) = false := by
      rw [← aliasing, ru]
      exact beq_eq_false_iff_ne.mpr conflict
    simp [hit, rv]
  · left
    have e := beq_eq_false_iff_ne.mpr ru
    simp [hit, e]

end VisionCIL
#print axioms VisionCIL.alias_pair
#print axioms VisionCIL.hot_cold
#print axioms VisionCIL.sequential_erase
#print axioms VisionCIL.logit_bytes
#print axioms VisionCIL.hit_factor
#print axioms VisionCIL.sealed_extension
#print axioms VisionCIL.zero_bwt_sample
#print axioms VisionCIL.zero_bwt_panel
#print axioms VisionCIL.joint_hits
#print axioms VisionCIL.accuracy_product
#print axioms VisionCIL.error_split
#print axioms VisionCIL.no_routes
#print axioms VisionCIL.wall_f1
#print axioms VisionCIL.cil_floor
