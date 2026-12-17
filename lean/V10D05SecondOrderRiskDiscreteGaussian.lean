import Init

/- V10-D05. Finite spectral and testing certificates over arbitrary ordered fields.
   All analytic inputs, including the Gaussian interval comparison and the
   resolvent limit, are separated from these algebraic implications. -/
namespace Jubilee.V10D05
open Lean.Grind Std
variable {R : Type} [Field R]

def total {ι : Type} (f : ι → R) : List ι → R
  | [] => 0
  | i :: is => f i + total f is

theorem total_linear {ι : Type} (f g : ι → R) (a b : R) (xs : List ι) :
    total (fun i => a * f i + b * g i) xs = a * total f xs + b * total g xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i is ih => simp only [total, ih]; grind

theorem sylvester_unique (d b x : R) (hd : d ≠ 0) :
    d * x = b ↔ x = b / d := by
  have hi := Field.mul_inv_cancel hd
  have hc : b / d * d = b := Field.div_mul_cancel hd
  constructor
  · intro e
    calc
      x = (d*x)*d⁻¹ := by grind
      _ = b / d := by rw [e, Field.div_eq_mul_inv]
  · intro e
    rw [e]
    grind

/-- Entrywise Sylvester solution in a diagonal basis, including repeated internal roots. -/
theorem sylvester_block {ι : Type} (d b x : ι → R) (hd : ∀ i, d i ≠ 0) :
    (∀ i, d i * x i = b i) ↔ x = (fun i => b i / d i) := by
  constructor
  · intro he
    funext i
    exact (sylvester_unique _ _ _ (hd i)).mp (he i)
  · intro he i
    exact (sylvester_unique _ _ _ (hd i)).mpr (congrFun he i)

/-- Finite probability weights, mixed moment zero. -/
theorem tangent_moment {ι : Type} (xs : List ι) (p x z : ι → R) (d : R)
    (h : total (fun i => p i * x i * z i) xs = 0) :
    total (fun i => p i * ((x i + z i) / d)^2) xs =
      (total (fun i => p i * (x i)^2) xs + total (fun i => p i * (z i)^2) xs) * (d⁻¹)^2 := by
  suffices aux : ∀ ys : List ι, total (fun i => p i * ((x i + z i) / d)^2) ys =
      (total (fun i => p i * (x i)^2) ys + 2 * total (fun i => p i * x i * z i) ys +
       total (fun i => p i * (z i)^2) ys) * (d⁻¹)^2 by
    rw [aux, h]
    grind
  intro ys
  induction ys with
  | nil => simp only [total]; grind
  | cons i is ih =>
    simp only [total, ih]
    rw [Field.div_eq_mul_inv]
    grind

def coeff {ι : Type} (xs : List ι) (d v : ι → R) : R :=
  total (fun i => v i * (d i)⁻¹^2) xs

theorem nonflat_risk {ι : Type} (xs : List ι) (d v w : ι → R) (n b : R) :
    coeff xs d (fun i => (n*v i + b*w i) * n⁻¹^2) =
      coeff xs d v * n⁻¹ + b * coeff xs d w * n⁻¹^2 := by
  by_cases hn : n = 0
  · subst n
    have hz : (0 : R)⁻¹ = 0 := Field.inv_zero
    unfold coeff
    induction xs with
    | nil => simp only [total]; grind
    | cons i is ih => simp only [total] at *; grind
  · have hc := Field.mul_inv_cancel hn
    unfold coeff
    induction xs with
    | nil => simp only [total]; grind
    | cons i is ih => simp only [total] at *; grind

theorem crossover_identity (a b n : R) (ha : a ≠ 0) :
    (a*n⁻¹ + b*n⁻¹^2) = a*n⁻¹ * (1 + (b/a)*n⁻¹) := by
  have hc := Field.mul_inv_cancel ha
  rw [Field.div_eq_mul_inv]
  grind

theorem quartic_graph (x y z t : R) :
    let l := t*x + t^2*y + t^3*z
    l^2 - (t^2*x^2 + 2*t^3*x*y + t^4*(2*x*z + y^2)) =
      t^5*(2*y*z + t*z^2) := by
  dsimp
  grind

theorem chordal_remainder (x : R) (h : 1+x ≠ 0) :
    x/(1+x) = x - x^2 + x^3/(1+x) := by
  have hc := Field.mul_inv_cancel h
  simp only [Field.div_eq_mul_inv]
  grind

theorem crossover_shift (a b h j k m c : R) (hm : m*b = a)
    (hc : a*c = m*j + m^2*k - h) (n : R) :
    b*(m*(n-c)) - n*a + (m*j + m^2*k - h) = 0 := by grind

theorem binary_shift (a : R) :
    a*(-18*a) + a^2*(-9) - (-9*a^2) = a*(-18*a) := by grind

theorem two_laws :
    let f := fun x : Rat => (1-x^2)/4
    let h := fun x : Rat => (x-3/8)*f x
    (0+3*(1/2:Rat))/4 = (3*(1/4:Rat)+3/4)/4 ∧
    (f 0 + 3*f (1/2))/4 = (3*f (1/4)+f (3/4))/4 ∧
    (h 0 + 3*h (1/2))/4 ≠ (3*h (1/4)+h (3/4))/4 := by decide +kernel

theorem nonflat_witness :
    let cost := fun x y : Rat => x/(1/2)^2 + y/(1/4)^2
    cost 1 0 = 4 ∧ cost 0 1 = 16 ∧ cost 1 1 = 20 ∧
    cost 1 1 / cost 1 0 ≠ cost 1 1 / cost 0 1 := by decide +kernel

theorem zero_gap :
    ¬ ∃ x : Rat, 0*x = 1 := by grind

theorem lattice_lr (x h : R) :
    x^2 - (x-h)^2 = 2*h*x - h^2 := by grind

theorem complete_square (x h a : R) :
    a*(x-h)^2 + (1-a)*x^2 = (x-a*h)^2 - a*(a-1)*h^2 := by grind


variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem free_iff (a b n : R) (hn : 0 < n) :
    a*n⁻¹ + b*n⁻¹^2 ≤ 2*(a*n⁻¹) ↔ b ≤ n*a := by
  have h : n ≠ 0 := by grind
  have hi := Field.mul_inv_cancel h
  have hp := OrderedRing.mul_pos hn hn
  have hh : (a*n⁻¹ + b*n⁻¹^2)*(n*n) = a*n + b := by grind
  have ht : (2*(a*n⁻¹))*(n*n) = 2*(n*a) := by grind
  constructor
  · intro hle
    have hx := OrderedRing.mul_le_mul_of_nonneg_right hle (show 0 ≤ n*n by grind)
    grind
  · intro hle
    by_cases hq : 2*(a*n⁻¹) < a*n⁻¹ + b*n⁻¹^2
    · have hx := OrderedRing.mul_lt_mul_of_pos_right hq hp
      grind
    · grind

/-- Sign of the real inverse-resolvent derivative, with J the inverse-gap integral. -/
theorem bbp_test (n beta j tau : R) (hn : 0 < n) (ht : n*tau = beta) :
    0 < 1 - tau^2*j ↔ beta^2*j < n^2 := by
  have hp := OrderedRing.mul_pos hn hn
  have he : (1 - tau^2*j)*(n*n) = n^2 - beta^2*j := by grind
  constructor
  · intro h
    have hx := OrderedRing.mul_pos h hp
    grind
  · intro h
    by_cases hc : 1 - tau^2*j ≤ 0
    · have hx := OrderedRing.mul_le_mul_of_nonneg_right hc (show 0 ≤ n*n by grind)
      grind
    · grind

theorem exterior_branch (g t : R) (hg : 0 < g) :
    (g + t^2/g - 2*t)*g = (g-t)^2 ∧ 2*t ≤ g + t^2/g := by
  have hc : t^2/g*g = t^2 := Field.div_mul_cancel (by grind)
  have he : (g + t^2/g - 2*t)*g = (g-t)^2 := by grind
  refine ⟨he, ?_⟩
  by_cases h : g + t^2/g < 2*t
  · have hx := OrderedRing.mul_lt_mul_of_pos_right h hg
    have hn : 0 ≤ (g-t)^2 := OrderedRing.sq_nonneg
    grind
  · grind

theorem residue_identity (t j : R) (h : 1-t^2*j ≠ 0) :
    (1-t^2*j) * (1 + t^2*j/(1-t^2*j)) = 1 := by
  have hc : (t^2*j)/(1-t^2*j)*(1-t^2*j) = t^2*j := Field.div_mul_cancel h
  grind

theorem scale_comparison (one pop b p r eta g : R)
    (h1 : one * eta^2 * g^2 = b^2*(p-r)) (hp : pop*g^2 = b^2*p) :
    (one*eta^2*p - pop*(p-r))*g^2 = 0 := by grind

theorem false_branch :
    let g := (1/2:Rat)
    g + 1/g > 2 ∧ 1 - 1/g^2 < 0 := by decide +kernel

theorem same_variance_edges (p : R) (hp : 4 < p) :
    4*p < p^2 := by
  have h := OrderedRing.mul_lt_mul_of_pos_right hp (show 0 < p by grind)
  grind

/-- Same width when reflected about cell zero. -/
def valley (w : Nat → R) (i : Nat) : Prop :=
  (i = 0 ∨ w i ≤ w (i-1)) ∧ w i ≤ w (i+1)

def peak (w : Nat → R) (i : Nat) : Prop :=
  w (i-1) ≤ w i ∧ w (i+1) ≤ w i

theorem find_valley (w : Nat → R) (n : Nat) (h : w n ≤ w (n+1)) :
    ∃ i, i ≤ n ∧ valley w i ∧ w i ≤ w n := by
  induction n with
  | zero => exact ⟨0, by decide, ⟨Or.inl rfl, h⟩, by grind⟩
  | succ n ih =>
    by_cases h' : w (n+1) ≤ w n
    · exact ⟨n+1, by omega, ⟨Or.inr h', h⟩, by grind⟩
    · obtain ⟨i, hi, hv, ha⟩ := ih (by grind)
      exact ⟨i, by omega, hv, by grind⟩

theorem find_peak (w : Nat → R) (k n : Nat)
    (h : w n < w (n+1)) (ht : w (n+1+k) < w (n+1)) :
    ∃ i, n < i ∧ peak w i ∧ w (n+1) ≤ w i := by
  induction k generalizing n with
  | zero => simp at ht; grind
  | succ k ih =>
    by_cases h' : w (n+2) ≤ w (n+1)
    · exact ⟨n+1, by omega, ⟨by simpa using (show w n ≤ w (n+1) by grind), h'⟩, by grind⟩
    · have he : n+1+(k+1) = (n+1)+1+k := by omega
      rw [he] at ht
      obtain ⟨i, hi, hv, ha⟩ := ih (n+1) (by grind) (by grind)
      exact ⟨i, by omega, hv, by grind⟩

/-- Discrete maximum principle for the Gaussian quantile cells.
    C i is the equal-width counterfactual curvature at the observed cell. -/
theorem widths_decrease (w C : Nat → R) (charge limit : R)
    (hv : ∀ i, valley w i → charge ≤ C i ∧ limit < w i)
    (hp : ∀ i, 0 < i → peak w i → C i ≤ charge)
    (hc : ∀ i j, i < j → w i < w j → C i < C j)
    (ht : ∀ n, limit < w (n+1) → ∃ k, w (n+1+k) < w (n+1)) :
    ∀ n, w (n+1) ≤ w n := by
  intro n
  by_cases hh : w n < w (n+1)
  · obtain ⟨i, hi, vi, wi⟩ := find_valley w n (by grind)
    obtain ⟨ci, li⟩ := hv i vi
    obtain ⟨k, hk⟩ := ht n (by grind)
    obtain ⟨j, hj, pj, wj⟩ := find_peak w k n hh hk
    have cj := hp j (by omega) pj
    have cl := hc i j (by omega) (by grind)
    grind
  · grind

/-- Balanced sums across the center. The next transfer is always downhill. -/
theorem balanced_exchange (w : Nat → R) (h : ∀ i, w (i+1) ≤ w i)
    (a b : Nat) (hab : a ≤ b) : w b ≤ w a := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a
            grind
  | succ b ih =>
    by_cases eq : a = b+1
    · rw [eq]; grind
    · have h1 := ih (by omega)
      have h2 := h b
      grind

theorem balanced_cut (w F : Nat → R) (h : ∀ i, w (i+1) ≤ w i)
    (hF : ∀ i, F (i+1) = F i + w (i+1))
    (a b : Nat) (hab : a ≤ b) :
    F a + F (b+1) ≤ F (a+1) + F b := by
  have hw := balanced_exchange w h (a+1) (b+1) (by omega)
  rw [hF b, hF a]
  grind

theorem cell_cap (s c : R) (hs : 0 < s) :
    1 ≤ c - c^3/(24*s^2) ↔ c^3 ≤ 24*s^2*(c-1) := by
  have h0 : (0:R) < 24 := by grind
  have h1 : 0 < s^2 := by have := OrderedRing.mul_pos hs hs; grind
  have h2 := OrderedRing.mul_pos h0 h1
  have he : c^3/(24*s^2)*(24*s^2) = c^3 := Field.div_mul_cancel (by grind)
  constructor
  · intro h
    have hx := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ 24*s^2 by grind)
    grind
  · intro h
    by_cases hh : c - c^3/(24*s^2) < 1
    · have hx := OrderedRing.mul_lt_mul_of_pos_right hh h2
      grind
    · grind

theorem slope_comparison (a b u v : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : u - v = a + b) :
    -(u-v) ≤ a-b ∧ a-b ≤ u-v := by grind

theorem interval_derivative (l c r bl bc br : R)
    (hl : 2*(bl-bc) ≤ c-l) (hr : 2*(br-bc) ≤ r-c) (hm : l < r) :
    0 < (r-l) - (bl+br-2*bc) := by grind

theorem product_budget {ι : Type} (xs : List ι) (u h : ι → R) (w : R)
    (hb : ∀ i, (u i)^2 ≤ w^2*(h i)^2) :
    total (fun i => (u i)^2) xs ≤ w^2 * total (fun i => (h i)^2) xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i is ih => simp only [total]; have hi := hb i; grind

theorem projected_tail (x y u v m e : R) (hx : u ≤ x+e) (hy : y-e ≤ v)
    (hd : x-y = m) : u-v ≤ m+2*e := by grind

theorem cap_bracket (bad : Nat → Prop) (cap : Nat) (hc : 0 < cap)
    (hi : ∀ s, cap ≤ s → ¬bad s) (lo : cap = 1 ∨ bad (cap-1)) :
    ∀ n, 0 < n → ((∀ s, n ≤ s → ¬bad s) ↔ cap ≤ n) := by
  intro n hn
  constructor
  · intro hall
    rcases lo with h | h
    · omega
    · by_cases hl : cap ≤ n
      · exact hl
      · exact False.elim (hall (cap-1) (by omega) h)
  · intro h s hs
    exact hi s (by omega)

#print axioms total_linear
#print axioms sylvester_unique
#print axioms sylvester_block
#print axioms tangent_moment
#print axioms nonflat_risk
#print axioms crossover_identity
#print axioms quartic_graph
#print axioms chordal_remainder
#print axioms crossover_shift
#print axioms binary_shift
#print axioms two_laws
#print axioms nonflat_witness
#print axioms zero_gap
#print axioms lattice_lr
#print axioms complete_square
#print axioms free_iff
#print axioms bbp_test
#print axioms exterior_branch
#print axioms residue_identity
#print axioms scale_comparison
#print axioms false_branch
#print axioms same_variance_edges
#print axioms find_valley
#print axioms find_peak
#print axioms widths_decrease
#print axioms balanced_exchange
#print axioms balanced_cut
#print axioms cell_cap
#print axioms slope_comparison
#print axioms interval_derivative
#print axioms product_budget
#print axioms projected_tail
#print axioms cap_bracket

end Jubilee.V10D05
