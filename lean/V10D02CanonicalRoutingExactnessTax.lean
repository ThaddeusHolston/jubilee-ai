import Init

/-!
V10-D02 | Exact routing with bounded read or write multiplicity
All lengths in the pruning section use unit centroid separation.
R is an ordered scalar ring. Directions are labels with squared unit chords.
No floating point operations or dimension-specific kissing constants are needed.
-/
namespace Jubilee.V10.D02

open Lean.Grind

section Polar
variable {R D : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- s is the square of the cap. a,b are radial fractions of that cap. -/
def apart (z : D → D → R) (s : R) (x y : R × D) : Prop :=
  1 ≤ s * ((x.1 - y.1)^2 + x.1 * y.1 * z x.2 y.2)

def packing (z : D → D → R) (s : R) (xs : List (R × D)) : Prop :=
  (∀ p ∈ xs, 0 ≤ p.1 ∧ p.1 ≤ 1) ∧ xs.Pairwise (apart z s)

def code (z : D → D → R) (s : R) (us : List D) : Prop :=
  us.Pairwise fun u v => 1 ≤ s * z u v

def bound (z : D → D → R) (s : R) (k : Nat) : Prop :=
  ∀ us, code z s us → us.length ≤ k

private theorem radialAux (a b : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1) (hb' : b ≤ 1) : (a-b)^2 + a*b ≤ 1 := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left ha' ha
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hb' hb
  rcases (Std.le_total : a ≤ b ∨ b ≤ a) with h | h
  · have h₃ := OrderedRing.mul_le_mul_of_nonneg_left h ha
    grind
  · have h₃ := OrderedRing.mul_le_mul_of_nonneg_left h hb
    grind

theorem radial_projection (a b s z : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (hs : s ≤ 1)
    (hstrict : s < 1 ∨ (0 < a ∧ 0 < b))
    (hsep : 1 ≤ s * ((a-b)^2 + a*b*z)) : 1 ≤ s*z := by
  have h₁ := radialAux a b ha hb ha' hb'
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hs
    (OrderedRing.sq_nonneg (a := a-b))
  by_cases h : 0 < a ∧ 0 < b
  · by_cases hz : s*z < 1
    · have h₃ := OrderedRing.mul_lt_mul_of_pos_left hz (OrderedRing.mul_pos h.1 h.2)
      grind
    · grind
  · have hz : a*b = 0 := by
      by_cases h₃ : a = 0
      · grind
      · have h₄ : b = 0 := by grind
        grind
    have h₄ : (a-b)^2 ≤ 1 := by grind
    rw [hz] at hsep
    have hs' := hstrict.resolve_right h
    by_cases hs₀ : 0 ≤ s
    · have h₅ := OrderedRing.mul_le_mul_of_nonneg_left h₄ hs₀
      grind
    · have h₅ := OrderedRing.mul_le_mul_of_nonneg_right (show s ≤ 0 by grind)
        (OrderedRing.sq_nonneg (a := a-b))
      grind

theorem below_half {z : D → D → R} {s : R} {xs : List (R × D)}
    (hz : ∀ u v, z u v ≤ 4) (hs : 0 ≤ s) (hh : 4*s < 1)
    (hp : packing z s xs) : xs.length ≤ 1 := by
  match xs with
  | [] | [_] => simp
  | x :: y :: ys =>
    obtain ⟨ha, ha'⟩ := hp.1 x (by simp)
    obtain ⟨hb, hb'⟩ := hp.1 y (by simp)
    have h := (List.pairwise_cons.mp hp.2).1 y (by simp)
    have h₁ := radial_projection x.1 y.1 s (z x.2 y.2) ha hb ha' hb'
      (by grind) (Or.inl (by grind)) h
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (hz x.2 y.2) hs
    grind

theorem packing_to_code {z : D → D → R} {s : R} {xs : List (R × D)}
    (hs : s ≤ 1) (pos : s < 1 ∨ ∀ p ∈ xs, 0 < p.1)
    (hp : packing z s xs) : code z s (xs.map Prod.snd) := by
  apply List.pairwise_map.mpr
  refine hp.2.imp_of_mem ?_
  intro a b ma mb h
  obtain ⟨ha, ha'⟩ := hp.1 a ma
  obtain ⟨hb, hb'⟩ := hp.1 b mb
  exact radial_projection _ _ _ _ ha hb ha' hb' hs
    (pos.imp_right fun h => ⟨h a ma, h b mb⟩) h

theorem code_on_sphere {z : D → D → R} {s : R} {us : List D}
    (hc : code z s us) : packing z s (us.map (fun u => ((1:R), u))) := by
  constructor
  · intro p mp
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp mp
    dsimp
    grind
  · apply List.pairwise_map.mpr
    refine hc.imp ?_
    intro a b h
    simp only [apart]
    grind

theorem exact_subunit {z : D → D → R} {s : R} (hs : s < 1) (k : Nat) :
    (∀ xs, packing z s xs → xs.length ≤ k) ↔ bound z s k := by
  constructor
  · intro h us hu
    simpa using h _ (code_on_sphere hu)
  · intro h xs hp
    simpa using h _ (packing_to_code (by grind) (Or.inl hs) hp)

private theorem splitLength {A : Type} (xs : List A) (f : A → Bool) :
    xs.length = (xs.filter f).length + (xs.filter (fun x => !(f x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hf : f x <;> simp [hf] <;> omega

theorem at_unit [DecidableLT R] {z : D → D → R} {xs : List (R × D)} {τ : Nat}
    (ht : bound z 1 τ) (hp : packing z 1 xs) : xs.length ≤ τ + 1 := by
  let pos := fun p : R × D => decide (0 < p.1)
  let ys := xs.filter pos
  let zs := xs.filter fun p => !(pos p)
  have hy : packing z 1 ys := ⟨fun p h => hp.1 p (List.mem_filter.mp h).1, hp.2.filter pos⟩
  have hy' : ∀ p ∈ ys, 0 < p.1 := by
    intro p h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  have hcnt : ys.length ≤ τ := by
    simpa using ht _ (packing_to_code (by grind) (Or.inr hy') hy)
  have hz : ∀ p ∈ zs, p.1 = 0 := by
    intro p h
    obtain ⟨hm, hn⟩ := List.mem_filter.mp h
    have h₁ := (hp.1 p hm).1
    have h₂ : ¬ 0 < p.1 := by simpa [pos] using hn
    grind
  have hzz : zs.Pairwise (apart z 1) := hp.2.filter _
  have one : zs.length ≤ 1 := by
    match zs with
    | [] | [_] => simp
    | x :: y :: ys' =>
      have hx := hz x (by simp)
      have hy₀ := hz y (by simp)
      have hxy := (List.pairwise_cons.mp hzz).1 y (by simp)
      unfold apart at hxy
      rw [hx, hy₀] at hxy
      grind
  rw [splitLength xs pos]
  exact Nat.add_le_add hcnt one

theorem add_origin {z : D → D → R} (d : D) {us : List D}
    (h : code z 1 us) :
    packing z 1 (((0:R), d) :: us.map (fun u => ((1:R), u))) := by
  have hp := code_on_sphere h
  constructor
  · intro p mp
    rcases List.mem_cons.mp mp with rfl | hm
    · dsimp
      grind
    · exact hp.1 p hm
  · refine List.pairwise_cons.mpr ⟨?_, hp.2⟩
    intro p mp
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp mp
    simp only [apart]
    grind

/-- A regular antipodal pair at r = 1/2. The scalar equation is 4s = 1. -/
theorem half_boundary {s : R} (hs : 4*s = 1) (z : D → D → R) (u v : D)
    (h : z u v = 4) : packing z s [((1:R), u), (1,v)] := by
  apply code_on_sphere (us := [u,v])
  simp only [code, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.Pairwise.nil, and_true]
  refine ⟨?_, fun _ hfalse => False.elim hfalse⟩
  intro w hw
  rw [hw, h, show s * 4 = 4 * s by grind, hs]
  exact Std.le_refl _

/-- Move the ball centre by t along the outward ray. The assigned centroid
is nearest because any competing distance w satisfies 1 ≤ t+w. -/
theorem outward_miss (a t w : R) (ht : 0 < t) (ht' : t ≤ a)
    (hsmall : t+t < 1) (htri : 1 ≤ t+w) :
    0 ≤ a-t ∧ t+(a-t) = a ∧ a-t < a+t ∧ t < w := by
  grind

/-- A kissing code gives one surviving bucket per direction, with strictly
positive member radius 1-t and shift t, at every cap r ≥ 1. -/
theorem kissing_zero_hits {z : D → D → R} {us : List D} {τ : Nat}
    (hc : code z 1 us) (hlen : us.length = τ) (r t : R) (hr : 1 ≤ r)
    (ht : 0 < t) (hsmall : t+t < 1) :
    ∃ xs : List (R × D), packing z 1 xs ∧ xs.length = τ ∧
      ∀ p ∈ xs, 0 < p.1-t ∧ p.1 ≤ t+(p.1-t) ∧ t+(p.1-t) ≤ r ∧ p.1-t < p.1+t ∧
        ∀ w, 1 ≤ t+w → t < w := by
  refine ⟨_, code_on_sphere hc, by simpa using hlen, ?_⟩
  intro p mp
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp mp
  dsimp
  grind

theorem origin_miss (r t : R) (ht : 0 < t) (ha : t+t < 1) (hr : t+t ≤ r) :
    0 ≤ t+0 ∧ t+0 ≤ r ∧ (0:R) < t ∧ ∀ w, 1 ≤ t+w → t < w := by
  grind

theorem work_square (x y : Nat) : 4*(x*y)+(x-y)*(x-y)+(y-x)*(y-x) = (x+y)*(x+y) := by
  by_cases h : x ≤ y
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd, Nat.sub_eq_zero_of_le (by omega : x ≤ x+d), Nat.add_sub_cancel_left]
    grind
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : y ≤ x)
    rw [hd, Nat.sub_eq_zero_of_le (by omega : y ≤ y+d), Nat.add_sub_cancel_left]
    grind

end Polar

section Routing
variable {R X A K : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- Read a single home and probe all expanded balls, or transpose those roles. -/
theorem dual_ball_router (d : X → X → R) (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (site : A → X) (home : X → A) (a ρ : R)
    (cover : ∀ x, d x (site (home x)) ≤ a) (c x : X) :
    (d c x ≤ ρ → d x (site (home c)) ≤ a+ρ ∧ d c (site (home x)) ≤ a+ρ) ∧
    (d x (site (home c)) ≤ a+ρ ∨ d c (site (home x)) ≤ a+ρ → d c x ≤ ρ+a+a) := by
  have h₁ := tri x c (site (home c))
  have h₂ := tri c x (site (home x))
  have h₃ := tri c (site (home c)) x
  have h₄ := tri c (site (home x)) x
  rw [sym x c] at h₁
  rw [sym (site (home c)) x] at h₃
  rw [sym (site (home x)) x] at h₄
  have hx := cover x
  have hc := cover c
  grind

/-- A bounded set of read addresses has a dual bounded replication interpretation.
The same separation certificate applies in both orientations. -/
theorem finite_address_obstruction (home : X → A) (reach : X → List A)
    (hit allow : X → X → Prop)
    (complete : ∀ x y, hit x y → home x ∈ reach y)
    (locality : ∀ x y, home x ∈ reach y → allow x y)
    (xs : List X) (q : X) (allHit : ∀ x ∈ xs, hit x q)
    (sep : xs.Pairwise fun x y => ∃ w, hit x w ∧ ¬ allow y w) :
    xs.length ≤ (reach q).length := by
  have nd : (xs.map home).Nodup := by
    apply List.pairwise_map.mpr
    refine sep.imp ?_
    intro x y hxy he
    obtain ⟨w, hw, hn⟩ := hxy
    apply hn
    apply locality
    rw [← he]
    exact complete _ _ hw
  have sub : xs.map home ⊆ reach q := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact complete _ _ (allHit x hx)
  simpa using nd.length_le_of_subset sub

/-- The set assigned to one address must have diameter at most L - ρ. -/
theorem fiber_diameter (d : X → X → R) (ρ L : R)
    (extend : ∀ x y, ∃ v, d y v ≤ ρ ∧ d x v = d x y + ρ)
    (E Q : X → Prop) (full : ∀ y v, E y → d y v ≤ ρ → Q v)
    (locality : ∀ x v, E x → Q v → d x v ≤ L) :
    ∀ x y, E x → E y → d x y ≤ L-ρ := by
  intro x y hx hy
  obtain ⟨v, hv, he⟩ := extend x y
  have hh := locality x v hx (full y v hy hv)
  rw [he] at hh
  grind

/-- If the cell itself has diameter D, erosion pays twice. -/
theorem eroded_diameter (d : X → X → R) (ρ D : R) (sym : ∀ x y, d x y = d y x)
    (extend : ∀ x y, ∃ v, d y v ≤ ρ ∧ d x v = d x y + ρ)
    (E Q : X → Prop) (full : ∀ y v, E y → d y v ≤ ρ → Q v)
    (diam : ∀ x y, Q x → Q y → d x y ≤ D) :
    ∀ x y, E x → E y → d x y ≤ D-ρ-ρ := by
  apply fiber_diameter d ρ (D-ρ) extend E Q full
  intro x v hx hv
  obtain ⟨u, hu, he⟩ := extend v x
  have hh := diam v u hv (full x u hx hu)
  rw [he, sym v x] at hh
  grind

private theorem powStep {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    0 ≤ x^n ∧ x^n ≤ y^n := by
  induction n with
  | zero =>
    rw [Semiring.pow_zero, Semiring.pow_zero]
    grind
  | succ n ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ]
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right ih.2 hx
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hxy (Std.le_trans ih.1 ih.2)
    exact ⟨OrderedRing.mul_nonneg ih.1 hx, Std.le_trans h₁ h₂⟩

def total (ids : List A) (w : A → R) : R :=
  ids.foldr (fun i s => w i + s) 0

/-- e and q are equal-volume ball radii. The geometric inputs for each
nonempty address are isodiametry and growth by a ball. -/
theorem expansion_charge (ids : List A) (e q : A → R) (a ρ : R) (n : Nat)
    (ha : 0 ≤ a) (hr : 0 ≤ ρ)
    (he : ∀ i ∈ ids, 0 ≤ e i) (iso : ∀ i ∈ ids, e i ≤ a)
    (growth : ∀ i ∈ ids, e i + ρ ≤ q i) :
    (a+ρ)^n * total ids (fun i => (e i)^n) ≤
      a^n * total ids (fun i => (q i)^n) := by
  induction ids with
  | nil =>
    simp only [total, List.foldr_nil]
    grind
  | cons i ids ih =>
    have step := ih (fun j h => he j (List.mem_cons_of_mem i h))
      (fun j h => iso j (List.mem_cons_of_mem i h))
      (fun j h => growth j (List.mem_cons_of_mem i h))
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (growth i (by simp)) ha
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (iso i (by simp)) hr
    have h₃ : (a+ρ)*e i ≤ a*q i := by grind
    have h₄ := (powStep (OrderedRing.mul_nonneg (show 0 ≤ a+ρ by grind)
      (he i (by simp))) h₃ n).2
    rw [CommSemiring.mul_pow, CommSemiring.mul_pow] at h₄
    simp only [total, List.foldr_cons] at step ⊢
    grind

/-- Finite-window dual budget. V is the normalized centre volume and
W the normalized integrated read or write budget including the boundary. -/
theorem exactness_tax (ids : List A) (e q : A → R) (a ρ V W : R) (n : Nat)
    (ha : 0 ≤ a) (hr : 0 ≤ ρ)
    (he : ∀ i ∈ ids, 0 ≤ e i) (iso : ∀ i ∈ ids, e i ≤ a)
    (growth : ∀ i ∈ ids, e i + ρ ≤ q i)
    (served : V ≤ total ids (fun i => (e i)^n))
    (budget : total ids (fun i => (q i)^n) ≤ W) :
    (a+ρ)^n * V ≤ a^n * W := by
  have x := expansion_charge ids e q a ρ n ha hr he iso growth
  have ha' : 0 ≤ a + ρ := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left served (powStep ha' (Std.le_refl _) n).1
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left budget (powStep ha (Std.le_refl _) n).1
  exact Std.le_trans h₁ (Std.le_trans x h₂)
end Routing

section Grid
variable {I : Type}

/-- Closed boxes for posting. The query uses the Euclidean quotient, even at
negative coordinates. h is the common side length. -/
def cell (h : Int) (x : I → Int) : I → Int := fun i => x i / h

def gap (c lo h : Int) : Int := max (lo-c) (max 0 (c-lo-h))

def norm2 (is : List I) (v : I → Int) : Int :=
  is.foldr (fun i z => (v i)^2 + z) 0

def dist2 (is : List I) (x c : I → Int) : Int := norm2 is (fun i => x i - c i)

def bill (is : List I) (h : Int) (c b : I → Int) : Int :=
  norm2 is (fun i => gap (c i) (h*b i) h)

private theorem gap_bounds (x c h : Int) (hh : 0 < h) :
    let g := gap c (h*(x/h)) h
    g^2 ≤ (x-c)^2 ∧ (x-c)^2 ≤ (g+h)^2 := by
  have he := Int.mul_ediv_add_emod x h
  have h₀ := Int.emod_nonneg x (by omega : h ≠ 0)
  have h₁ := Int.emod_lt_of_pos x hh
  let g := gap c (h*(x/h)) h
  have hu : 0 ≤ (g+h-(x-c))*(g+h+(x-c)) := by
    apply Int.mul_nonneg <;> unfold g gap <;> omega
  change g^2 ≤ (x-c)^2 ∧ (x-c)^2 ≤ (g+h)^2
  constructor
  · by_cases hx : c ≤ x
    · have hl : 0 ≤ (x-c-g)*(x-c+g) := by
        apply Int.mul_nonneg <;> unfold g gap <;> omega
      grind
    · have hl : 0 ≤ (c-x-g)*(c-x+g) := by
        apply Int.mul_nonneg <;> unfold g gap <;> omega
      grind
  · grind

theorem grid_complete (is : List I) (h : Int) (x c : I → Int) (hh : 0 < h) :
    bill is h c (cell h x) ≤ dist2 is x c := by
  induction is with
  | nil => exact Int.le_refl _
  | cons i is ih =>
    exact Int.add_le_add (gap_bounds (x i) (c i) h hh).1 ih

private theorem weighted (is : List I) (h p q : Int) (x c : I → Int)
    (hh : 0 < h) (hp : 0 < p) (hq : 0 < q) :
    (p*q) * dist2 is x c ≤ p*(p+q)*bill is h c (cell h x) +
      q*(p+q)*(is.length : Int)*h^2 := by
  induction is with
  | nil =>
    simp only [bill, dist2, norm2, List.foldr_nil, List.length_nil, Int.natCast_zero]
    grind
  | cons i is ih =>
    let g := gap (c i) (h*(x i/h)) h
    have hg : (x i-c i)^2 ≤ (g+h)^2 := (gap_bounds (x i) (c i) h hh).2
    have hw := Int.mul_le_mul_of_nonneg_left hg (Int.le_of_lt (Int.mul_pos hp hq))
    have hs : 0 ≤ (p*g-q*h)^2 := OrderedRing.sq_nonneg
    change p*q*((x i - c i)^2 + dist2 is x c) ≤
      p*(p+q)*(g^2 + bill is h c (cell h x)) +
      q*(p+q)*((is.length+1 : Nat) : Int)*h^2
    rw [show ((is.length+1 : Nat) : Int) = (is.length : Int)+1 by omega]
    grind

/-- ε = p/q. Every posted ID lies within (1+ε)ρ, with B = ρ². -/
theorem grid_locality (is : List I) (h p q B : Int) (x c : I → Int)
    (hh : 0 < h) (hp : 0 < p) (hq : 0 < q)
    (resolution : q^2*(is.length : Int)*h^2 ≤ p^2*B)
    (posted : bill is h c (cell h x) ≤ B) :
    q^2 * dist2 is x c ≤ (q+p)^2 * B := by
  have h₁ := Int.mul_le_mul_of_nonneg_left (weighted is h p q x c hh hp hq)
    (Int.le_of_lt hq)
  have h₂ := Int.mul_le_mul_of_nonneg_left resolution (by omega : 0 ≤ p+q)
  have h₃ := Int.mul_le_mul_of_nonneg_left posted
    (Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hp hq)) (by omega : 0 ≤ p+q))
  apply Int.le_of_mul_le_mul_left _ hp
  grind
end Grid

section Canonical
variable {K A : Type}

/-- Enumerate the ID universe once in fixed order. False rows are omitted
in the sparse encoding. -/
def row (ids : List K) (live : K → Bool) (post : K → A → Bool) (a : A) : List K :=
  (ids.filter live).filter (fun k => post k a)

theorem hot_eq_cold (ids : List K) (live keep : K → Bool) (post : K → A → Bool) (a : A) :
    (row ids live post a).filter keep =
      row ids (fun k => live k && keep k) post a := by
  simp only [row, List.filter_filter]
  apply List.filter_congr
  intro k _
  cases live k <;> cases keep k <;> cases post k a <;> rfl

theorem verify_exact (ids : List K) (live hit : K → Bool) (post : K → A → Bool) (a : A)
    (complete : ∀ k, hit k = true → post k a = true) :
    (row ids live post a).filter hit = (ids.filter live).filter hit := by
  unfold row
  rw [List.filter_filter]
  apply List.filter_congr
  intro k _
  cases hk : hit k with
  | false => simp
  | true => rw [complete k hk]; rfl

theorem grid_exact {I : Type} (ids : List K) (live hit : K → Bool)
    (is : List I) (h B : Int) (x : I → Int) (c : K → I → Int) (hh : 0 < h)
    (outer : ∀ k, hit k = true → dist2 is x (c k) ≤ B) :
    (row ids live (fun k b => decide (bill is h (c k) b ≤ B)) (cell h x)).filter hit =
      (ids.filter live).filter hit := by
  apply verify_exact
  intro k hk
  exact decide_eq_true (Int.le_trans (grid_complete is h x (c k) hh) (outer k hk))

theorem list_sandwich (ids : List K) (live hit near : K → Bool)
    (post : K → A → Bool) (a : A)
    (complete : ∀ k, hit k = true → post k a = true)
    (locality : ∀ k, post k a = true → near k = true) :
    ((ids.filter live).filter hit).length ≤ (row ids live post a).length ∧
    (row ids live post a).length ≤ ((ids.filter live).filter near).length := by
  constructor
  · rw [← verify_exact ids live hit post a complete]
    exact List.length_filter_le _ _
  · suffices ∀ xs : List K, (xs.filter fun k => post k a).length ≤
        (xs.filter near).length from this _
    intro xs
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      have hx := locality x
      cases hp : post x a <;> cases hn : near x <;> simp [hp,hn] <;> grind

/-- Singleton query cells on a finite universe attain the output lower
bound simultaneously at every query, without a space constraint. -/
theorem singleton_exact (ids : List K) (live : K → Bool) (hit : K → A → Bool) (x : A) :
    row ids live hit x = (ids.filter live).filter (fun k => hit k x) := rfl
end Canonical

section Amplification
variable {S K : Type}

def words (seeds : List S) : Nat → List (List S)
  | 0 => [[]]
  | n+1 => seeds.flatMap fun s => (words seeds n).map (fun w => s :: w)

private theorem flatSize {A B : Type} (l : List A) (f : A → List B) (n : Nat)
    (hf : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    have h₁ := hf a (by simp)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem word_count (seeds : List S) (j : Nat) : (words seeds j).length = seeds.length^j := by
  induction j with
  | zero => simp [words]
  | succ j ih =>
    rw [words, Nat.pow_succ, Nat.mul_comm]
    generalize seeds = ss at *
    suffices ∀ t : List S,
        (t.flatMap fun s => (words ss j).map fun w => s :: w).length =
          t.length * ss.length^j from this ss
    intro t
    induction t with
    | nil => simp
    | cons a l h =>
      simp only [List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons, Nat.succ_mul, ih, h]
      exact Nat.add_comm _ _

theorem word_membership (seeds : List S) (w : List S) (j : Nat) :
    w ∈ words seeds j ↔ w.length = j ∧ ∀ s ∈ w, s ∈ seeds := by
  induction j generalizing w with
  | zero => cases w <;> simp [words]
  | succ j ih =>
    cases w with
    | nil => simp [words, List.mem_flatMap]
    | cons s w =>
      simp [words, List.mem_flatMap, ih]
      grind

/-- Count all failed seed tuples with multiplicity over the fixed skills.
This upper bounds the number of distinct bad tuples even for dependent skills. -/
theorem iid_failure_budget (keys : List K) (seeds : List S) (bad : K → S → Bool)
    (j : Nat) (half : ∀ k ∈ keys, 2 * (seeds.filter (bad k)).length ≤ seeds.length)
    (budget : keys.length * keys.length ≤ 2^j) :
    keys.length * (keys.flatMap fun k => words (seeds.filter (bad k)) j).length ≤
      (words seeds j).length := by
  have h := flatSize keys (fun k => words (seeds.filter (bad k)) j)
    ((seeds.length / 2)^j) (by
      intro k hk
      rw [word_count]
      have hh := half k hk
      exact Nat.pow_le_pow_left (by omega) j)
  rw [word_count]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ budget)
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) j

theorem planetary_budget : (10^12 : Nat) * 10^12 ≤ 2^80 ∧ (2:Nat)^79 < 10^12 * 10^12 := by
  decide
end Amplification

section Coordinates
variable {R I D : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def energy (is : List I) (x : I → R) : R :=
  is.foldr (fun i t => (x i)^2 + t) 0

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
private theorem scaled_energy (is : List I) (x y : I → R) (a b : R) :
    energy is (fun i => a*x i - b*y i) =
      a*b*energy is (fun i => x i-y i) + (a-b)*(a*energy is x-b*energy is y) := by
  induction is with
  | nil => simp only [energy, List.foldr_nil]; grind
  | cons i is ih =>
    simp only [energy, List.foldr_cons] at ih ⊢
    rw [ih]
    grind

theorem unit_chord (is : List I) (x y : I → R)
    (hx : energy is x = 1) (hy : energy is y = 1) :
    energy is (fun i => x i-y i) ≤ 4 := by
  suffices h : energy is (fun i => x i-y i) ≤ 2*energy is x + 2*energy is y by
    rw [hx, hy] at h
    grind
  clear hx hy
  induction is with
  | nil => simp only [energy, List.foldr_nil]; grind
  | cons i is ih =>
    have h : 0 ≤ (x i + y i)^2 := OrderedRing.sq_nonneg
    simp only [energy, List.foldr_cons] at ih ⊢
    grind

theorem euclidean_packing (is : List I) (u : D → I → R) (unit : ∀ d, energy is (u d) = 1)
    (r : R) (xs : List (R × D))
    (rad : ∀ p ∈ xs, 0 ≤ p.1 ∧ p.1 ≤ 1)
    (sep : xs.Pairwise fun p q =>
      1 ≤ energy is (fun i => (r*p.1)*u p.2 i - (r*q.1)*u q.2 i)) :
    packing (fun d e => energy is (fun i => u d i-u e i)) (r^2) xs := by
  refine ⟨rad, sep.imp ?_⟩
  intro p q hp
  rw [scaled_energy, unit, unit] at hp
  unfold apart
  grind

theorem through_unit [DecidableLT R] {z : D → D → R} {s : R} {τ : Nat}
    {xs : List (R × D)} (hs : s ≤ 1) (hd : ∀ u v, 0 ≤ z u v)
    (ht : bound z 1 τ) (hp : packing z s xs) : xs.length ≤ τ + 1 := by
  by_cases he : s = 1
  · rw [he] at hp
    exact at_unit ht hp
  · have hc := packing_to_code hs (Or.inl (by grind)) hp
    have h : code z 1 (xs.map Prod.snd) := by
      refine hc.imp ?_
      intro a b hab
      exact Std.le_trans hab (OrderedRing.mul_le_mul_of_nonneg_right hs (hd a b))
    have h₁ := ht _ h
    rw [List.length_map] at h₁
    omega

/-- p+f=1. p is success for the chosen centre, f is failure.
u is the maximum interior volume fraction per cell. -/
theorem iid_necessary (p f u : R) (j : Nat) (budget : R)
    (split : p+f = 1) (success : p ≤ u) (hu : u ≤ 1) (risk : f^j ≤ budget) :
    (1-u)^j ≤ budget := by
  have h := powStep (x := 1-u) (y := f) (by grind) (by grind) j
  exact Std.le_trans h.2 risk

/-- A finite average bound produces a specific bad centre, chosen before
the seed is drawn. -/
theorem hard_center (xs : List I) (p : I → R) (u : R) (ne : xs ≠ [])
    (mean : total xs p ≤ total xs (fun _ => u)) :
    ∃ x ∈ xs, p x ≤ u := by
  by_cases h : ∃ x ∈ xs, p x ≤ u
  · exact h
  have worse : ∀ x ∈ xs, u < p x := by
    intro x hx
    have h₁ : ¬p x ≤ u := fun le => h ⟨x, hx, le⟩
    grind
  have aux : ∀ l : List I, (∀ x ∈ l, u < p x) →
      total l (fun _ => u) ≤ total l p := by
    intro l hl
    induction l with
    | nil => exact Std.le_refl _
    | cons x l ih =>
      have h₁ := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
      have h₂ := hl x (by simp)
      simp only [total, List.foldr_cons] at h₁ ⊢
      grind
  cases xs with
  | nil => contradiction
  | cons x l =>
    have h₁ := aux l (fun y hy => worse y (List.mem_cons_of_mem x hy))
    have h₂ := worse x (by simp)
    simp only [total, List.foldr_cons] at h₁ mean
    grind
end Coordinates

section Laminar

/-- Dyadic interval cell `[idx * 2^level, (idx + 1) * 2^level)` inside the laminar binary tree. -/
structure DyadicCell where
  level : Nat
  idx : Nat
  deriving DecidableEq, Repr

/-- Exact point-in-dyadic-cell membership: `u ∈ [c.idx * 2^c.level, (c.idx + 1) * 2^c.level)`. -/
def inDyadic (c : DyadicCell) (u : Nat) : Prop :=
  u / 2 ^ c.level = c.idx

/-- Any two dyadic cells are either nested (`c1 ⊆ c2` or `c2 ⊆ c1`) or disjoint:
    the dyadic tree is a genuine laminar set family. -/
theorem dyadic_laminar (c1 c2 : DyadicCell) :
    (∀ u, inDyadic c1 u → inDyadic c2 u) ∨
    (∀ u, inDyadic c2 u → inDyadic c1 u) ∨
    (∀ u, ¬ (inDyadic c1 u ∧ inDyadic c2 u)) := by
  by_cases hInt : ∃ u, inDyadic c1 u ∧ inDyadic c2 u
  · obtain ⟨u, h1, h2⟩ := hInt
    by_cases hle : c1.level ≤ c2.level
    · left
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      intro v hv
      unfold inDyadic at h1 h2 hv ⊢
      rw [hd, Nat.pow_add, ← Nat.div_div_eq_div_mul] at h2 ⊢
      rw [hv, ← h1, h2]
    · right; left
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show c2.level ≤ c1.level by omega)
      intro v hv
      unfold inDyadic at h1 h2 hv ⊢
      rw [hd, Nat.pow_add, ← Nat.div_div_eq_div_mul] at h1 ⊢
      rw [hv, ← h2, h1]
  · right; right
    intro u hu
    exact hInt ⟨u, hu⟩

/-- Constructive nested chain of `k + 1` dyadic cells from level `k` down to leaf level `0`
    containing query point `q`. For a laminar family on `n = 2^k` leaves, its length is `log₂(n) + 1`. -/
def dyadicChain : Nat → Nat → List DyadicCell
  | 0, q => [⟨0, q⟩]
  | k + 1, q => ⟨k + 1, q / 2 ^ (k + 1)⟩ :: dyadicChain k q

theorem dyadicChain_length (k q : Nat) :
    (dyadicChain k q).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dyadicChain, ih]

theorem dyadicChain_all_hit (k q : Nat) :
    ∀ c ∈ dyadicChain k q, inDyadic c q := by
  induction k with
  | zero =>
    intro c hc
    simp only [dyadicChain, List.mem_singleton] at hc
    subst hc
    simp [inDyadic]
  | succ k ih =>
    intro c hc
    simp only [dyadicChain, List.mem_cons] at hc
    rcases hc with rfl | hrest
    · rfl
    · exact ih c hrest

private theorem dyadicChain_mem_form (k q : Nat) :
    ∀ c ∈ dyadicChain k q, c.level ≤ k ∧ c.idx = q / 2 ^ c.level := by
  induction k with
  | zero =>
    intro c hc
    simp only [dyadicChain, List.mem_singleton] at hc
    subst hc
    simp
  | succ k ih =>
    intro c hc
    simp only [dyadicChain, List.mem_cons] at hc
    rcases hc with rfl | hrest
    · exact ⟨Nat.le_refl _, rfl⟩
    · obtain ⟨hl, hi⟩ := ih c hrest
      exact ⟨Nat.le_succ_of_le hl, hi⟩

/-- Explicit sibling-half separation witness between two nested dyadic cells at levels `j2 < j1`. -/
theorem dyadic_strict_sep (j1 j2 q : Nat) (hlt : j2 < j1) :
    ∃ w : Nat, inDyadic ⟨j1, q / 2 ^ j1⟩ w ∧ ¬ inDyadic ⟨j2, q / 2 ^ j2⟩ w := by
  have hSib : ∀ m : Nat, ∃ s : Nat, s / 2 = m / 2 ∧ s ≠ m := fun m => by
    by_cases hm : m % 2 = 0
    · exact ⟨m + 1, by omega, by omega⟩
    · exact ⟨m - 1, by omega, by omega⟩
  obtain ⟨s, hsDiv2, hsNe⟩ := hSib (q / 2 ^ j2)
  have hpowPos : 0 < 2 ^ j2 := Nat.two_pow_pos j2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j2 + 1 ≤ j1 by omega)
  refine ⟨s * 2 ^ j2, ?_, ?_⟩
  · have hStep : (s * 2 ^ j2) / 2 ^ (j2 + 1) = q / 2 ^ (j2 + 1) := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpowPos, hsDiv2]
      rw [← Nat.div_div_eq_div_mul]
    unfold inDyadic
    rw [hd, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hStep]
  · unfold inDyadic
    rw [Nat.mul_div_cancel _ hpowPos]
    exact hsNe

theorem dyadicChain_separated (k q : Nat) :
    (dyadicChain k q).Pairwise (fun c1 c2 => ∃ w : Nat, inDyadic c1 w ∧ ¬ inDyadic c2 w) := by
  induction k with
  | zero =>
    simp [dyadicChain]
  | succ k ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro c hc
    obtain ⟨hl, hi⟩ := dyadicChain_mem_form k q c hc
    have hsep := dyadic_strict_sep (k + 1) c.level q (Nat.lt_succ_of_le hl)
    rcases c with ⟨lvl, idx⟩
    dsimp only at hi
    subst hi
    exact hsep

/-- **Laminar Dyadic Lower Bound (`k + 1` reads at depth `k`):**
    Instantiates `finite_address_obstruction` directly on the constructive separated chain
    `dyadicChain k q` of the laminar dyadic family (never an externally supplied empty list). -/
theorem laminar_dyadic_lower_bound {A : Type}
    (home : DyadicCell → A) (reach : Nat → List A)
    (complete : ∀ c u, inDyadic c u → home c ∈ reach u)
    (locality : ∀ c u, home c ∈ reach u → inDyadic c u)
    (k q : Nat) :
    k + 1 ≤ (reach q).length := by
  let reachCell : DyadicCell → List A := fun c => reach (c.idx * 2 ^ c.level)
  let hitCell : DyadicCell → DyadicCell → Prop := fun c1 c2 => inDyadic c1 (c2.idx * 2 ^ c2.level)
  have hObs :=
    finite_address_obstruction (A := A) (X := DyadicCell)
      home reachCell hitCell hitCell
      (fun c1 c2 h => complete c1 (c2.idx * 2 ^ c2.level) h)
      (fun c1 c2 h => locality c1 (c2.idx * 2 ^ c2.level) h)
      (dyadicChain k q) ⟨0, q⟩
      (by
        intro c hc
        simpa [hitCell] using dyadicChain_all_hit k q c hc)
      (by
        refine (dyadicChain_separated k q).imp ?_
        intro c1 c2 ⟨w, hw1, hw2⟩
        exact ⟨⟨0, w⟩, by simpa [hitCell] using hw1, by simpa [hitCell] using hw2⟩)
  rw [dyadicChain_length] at hObs
  simpa [reachCell] using hObs

/-- **Logarithmic Laminar Converse (`log₂(n) + 1` reads & `n < 2^(|reach q|)`):**
    For EVERY `n ≥ 1`, any exact router covering the laminar dyadic family on `n` leaves
    must probe at least `Nat.log2 n + 1` addresses at query `q` (forcing `n < 2 ^ (reach q).length`). -/
theorem laminar_log2_converse {A : Type}
    (home : DyadicCell → A) (reach : Nat → List A)
    (complete : ∀ c u, inDyadic c u → home c ∈ reach u)
    (locality : ∀ c u, home c ∈ reach u → inDyadic c u)
    (n q : Nat) (hn : 1 ≤ n) :
    Nat.log2 n + 1 ≤ (reach q).length ∧ n < 2 ^ (reach q).length := by
  have hLen := laminar_dyadic_lower_bound home reach complete locality (Nat.log2 n) q
  have hNe : n ≠ 0 := by omega
  have hLtPow : n < 2 ^ (Nat.log2 n + 1) := by
    have hLogLt : Nat.log2 n < Nat.log2 n + 1 := Nat.lt_succ_self _
    exact (Nat.log2_lt hNe).mp hLogLt
  have hPowMono : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (reach q).length :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hLen
  exact ⟨hLen, Nat.lt_of_lt_of_le hLtPow hPowMono⟩

end Laminar

#print axioms radial_projection
#print axioms below_half
#print axioms packing_to_code
#print axioms code_on_sphere
#print axioms exact_subunit
#print axioms at_unit
#print axioms add_origin
#print axioms half_boundary
#print axioms outward_miss
#print axioms kissing_zero_hits
#print axioms origin_miss
#print axioms work_square
#print axioms dual_ball_router
#print axioms finite_address_obstruction
#print axioms fiber_diameter
#print axioms eroded_diameter
#print axioms expansion_charge
#print axioms exactness_tax
#print axioms grid_complete
#print axioms grid_locality
#print axioms hot_eq_cold
#print axioms verify_exact
#print axioms grid_exact
#print axioms list_sandwich
#print axioms singleton_exact
#print axioms word_count
#print axioms word_membership
#print axioms iid_failure_budget
#print axioms planetary_budget
#print axioms unit_chord
#print axioms euclidean_packing
#print axioms through_unit
#print axioms iid_necessary
#print axioms hard_center
#print axioms dyadic_laminar
#print axioms dyadicChain_length
#print axioms dyadicChain_all_hit
#print axioms dyadic_strict_sep
#print axioms dyadicChain_separated
#print axioms laminar_dyadic_lower_bound
#print axioms laminar_log2_converse

end Jubilee.V10.D02
