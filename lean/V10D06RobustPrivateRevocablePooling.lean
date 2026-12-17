import Init

/-!
V10-D06. Integral identities and order arguments for revocable pooling.
All squared rational statements can be read after clearing positive denominators.
The real Gaussian law, eigenvector existence and probability bounds are paper results.
-/
set_option autoImplicit false
namespace Jubilee.V10D06

/- Exact ledger, one coordinate at a time. The payload can include counts, means,
   integer cross products, and indicators of buckets. -/
def tally {ι : Type} (f : ι → Int) : List ι → Int
  | [] => 0
  | i :: s => f i + tally f s

theorem tally_append {ι : Type} (f : ι → Int) (s t : List ι) :
    tally f (s ++ t) = tally f s + tally f t := by
  induction s with
  | nil => simp [tally]
  | cons i s ih => simp [tally, ih, Int.add_assoc]

theorem tally_perm {ι : Type} (f : ι → Int) {s t : List ι} (p : s.Perm t) :
    tally f s = tally f t := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [tally, ih]
  | swap => simp only [tally]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem hot_cold {ι κ β : Type} (f : κ → ι → Int) (serialize : (κ → Int) → β)
    {s h b : List ι} (p : s.Perm (h ++ b)) :
    serialize (fun j => tally (f j) s - tally (f j) b) =
      serialize (fun j => tally (f j) h) := by
  apply congrArg serialize
  funext j
  rw [tally_perm (f j) p, tally_append]
  omega

/- The finite-sample resilience inequality. Count and moments are unnormalised. -/
def count (s : List Int) : Int := tally (fun _ => 1) s
def mass (s : List Int) : Int := tally id s
def energy (s : List Int) : Int := tally (fun x => x^2) s
def spread (s : List Int) : Int := count s * energy s - (mass s)^2

theorem count_nonneg (s : List Int) : 0 ≤ count s := by
  induction s with
  | nil => exact Int.le_refl 0
  | cons x s ih =>
    change 0 ≤ 1 + count s
    omega

theorem square_mul (x : Int) : x^2 = x*x := by
  simp [Int.pow_succ]

theorem twice (x : Int) : x*2 = x+x := by omega

macro "polynomial" : tactic =>
  `(tactic| (simp only [square_mul, twice, Int.sub_eq_add_neg, Int.neg_neg, Int.neg_mul,
      Int.mul_neg, Int.add_mul, Int.mul_add, Int.zero_mul, Int.mul_zero, Int.one_mul,
      Int.mul_one, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega))

theorem insert_identity (n q s x : Int) :
    n * ((1+n)*(x^2+q)-(x+s)^2) =
      (1+n)*(n*q-s^2)+(n*x-s)^2 := by polynomial

theorem spread_nonneg (xs : List Int) : 0 ≤ spread xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases xs with
    | nil =>
      change 0 ≤ (1+(0:Int))*(x^2+0)-(x+0)^2
      polynomial
    | cons y ys =>
      let zs := y :: ys
      have hn : 0 < count zs := by
        change 0 < 1 + count ys
        have := count_nonneg ys
        omega
      apply Int.le_of_mul_le_mul_left _ hn
      change count zs * 0 ≤ count zs *
        ((1+count zs)*(x^2+energy zs)-(x+mass zs)^2)
      rw [Int.mul_zero, insert_identity]
      exact Int.add_nonneg (Int.mul_nonneg (by omega) ih) (Int.sq_nonneg _)

theorem anova_identity (h b q t s u : Int) :
    h*b*((h+b)*(q+t)-(s+u)^2) =
      (b*s-h*u)^2+(h+b)*(b*(h*q-s^2)+h*(b*t-u^2)) := by polynomial

theorem resilience (s t : List Int) :
    (count t*mass s-count s*mass t)^2 ≤ count s*count t*spread (s++t) := by
  have nn := Int.mul_nonneg (Int.add_nonneg (count_nonneg s) (count_nonneg t))
    (Int.add_nonneg (Int.mul_nonneg (count_nonneg t) (spread_nonneg s))
      (Int.mul_nonneg (count_nonneg s) (spread_nonneg t)))
  unfold spread count mass energy at *
  rw [tally_append, tally_append, tally_append, anova_identity]
  omega

theorem two_point_equality (h b x y : Int) :
    (b*(h*x)-h*(b*y))^2 =
      h*b*((h+b)*(h*x^2+b*y^2)-(h*x+b*y)^2) := by polynomial

theorem zero_sum_spike (h b t : Int) :
    h*(b*t)+b*(-h*t) = 0 ∧
    h*(b*t)^2+b*(-h*t)^2 = (h+b)*(h*b*t^2) := by
  constructor <;> polynomial

/- Signed interval cost, joint channel and perturbation identities. -/
def distSq {ι : Type} (x y : ι → Int) (s : List ι) : Int :=
  tally (fun i => (x i - y i)^2) s

theorem signed_step (a b c d f : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c ≤ d+f) : (a-b)^2+c ≤ (a^2+d)+(b^2+f) := by
  have e : (a-b)^2 = a^2+b^2-2*(a*b) := by polynomial
  have nn := Int.mul_nonneg ha hb
  rw [e]
  omega

theorem signed_cost {ι : Type} (x y : ι → Int) (s : List ι)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    distSq x y s ≤ tally (fun i => (x i)^2) s + tally (fun i => (y i)^2) s := by
  unfold distSq
  induction s with
  | nil => exact Int.le_refl 0
  | cons i s ih =>
    exact signed_step (x i) (y i) _ _ _ (hx i) (hy i) ih

theorem joint_sensitivity (e a b c den cap : Int) (he : 0 ≤ e) (ht : e ≤ cap)
    (hf : a+b+c ≤ den) (hd : 0 ≤ den) :
    e*(a+b+c) ≤ cap*den := by
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hf he)
    (Int.mul_le_mul_of_nonneg_right ht hd)

theorem no_free_channel (budgetSq extra : Int) (he : 0 < extra) :
    ¬ budgetSq+extra ≤ budgetSq := by omega

theorem reused_noise (x y z : Int) : (x+y+z)-(y+z) = x := by omega

theorem noisy_mean_identity (n m y dn ds : Int) (hs : (n+dn)*y = n*m+ds) :
    (n+dn)*(y-m) = ds-dn*m := by
  rw [Int.mul_sub, hs, Int.add_mul]
  omega

theorem noisy_dyad_identity (n m v y dn ds dt : Int)
    (hs : (n+dn)*y = n*v+dt) :
    (n*m+ds)*y-n*m*v = ds*y+m*dt-dn*m*y := by
  have e := congrArg (fun z => m*z) hs
  calc
    _ = ds*y+m*((n+dn)*y)-m*(n*v)-dn*m*y := by polynomial
    _ = _ := by rw [e]; polynomial

/- Projection loss: rho is the lower bound on the overlap length.
   The scalar estimates are stated without division. -/
theorem plane_bound (lam r rho cap : Int) (hl : 0 ≤ lam) (hp : 0 ≤ rho)
    (hr : rho ≤ r) (ht : lam*(r*r) ≤ cap) : lam*(rho*rho) ≤ cap := by
  exact Int.le_trans
    (Int.mul_le_mul_of_nonneg_left (Int.mul_self_le_mul_self hp hr) hl) ht

theorem cross_bound (lam a r rho cap : Int) (ha : a ≤ lam)
    (hr : rho ≤ r) (ht : (lam-a)*r ≤ cap) :
    (lam-a)*rho ≤ cap := by
  exact Int.le_trans
    (Int.mul_le_mul_of_nonneg_left hr (Int.sub_nonneg_of_le ha)) ht

theorem transfer_gate (n lo lam a rho r z err : Int)
    (hlo : 0 ≤ lo) (hn : lo ≤ n) (hp : 0 ≤ rho) (hr : rho ≤ r)
    (hz : 0 ≤ z+err) (test : n*((lam-a)*r) ≤ z+err) :
    lo*((lam-a)*rho) ≤ z+err := by
  by_cases h : a ≤ lam
  · have nn := Int.sub_nonneg_of_le h
    have h1 := Int.mul_le_mul_of_nonneg_left hr nn
    exact Int.le_trans (Int.mul_le_mul hn h1 (Int.mul_nonneg nn hp) (by omega)) test
  · have h1 := Int.mul_le_mul_of_nonneg_right (show lam-a ≤ 0 by omega) hp
    have h2 := Int.mul_le_mul_of_nonneg_left h1 hlo
    rw [Int.zero_mul, Int.mul_zero] at h2
    omega

theorem certified_shift (h b d lam a scale cap : Int) (hb : 0 ≤ b)
    (hg : 0 ≤ scale) (res : h*d^2 ≤ b*lam) (gate : scale*(lam-a) ≤ cap) :
    scale*(h*d^2) ≤ b*(scale*a+cap) := by
  have hg' : scale*lam ≤ scale*a+cap := by
    rw [Int.mul_sub] at gate
    omega
  calc
    _ ≤ scale*(b*lam) := Int.mul_le_mul_of_nonneg_left res hg
    _ = b*(scale*lam) := by polynomial
    _ ≤ _ := Int.mul_le_mul_of_nonneg_left hg' hb

theorem noise_completeness (z a n upper err : Int) (hn : n ≤ upper) (ha : 0 ≤ a)
    (hc : z ≤ n*a+err) : z ≤ upper*a+err := by
  have := Int.mul_le_mul_of_nonneg_right hn ha
  omega

/- Scaled 2 by 2 dilation and its dual lower bound.
   In this section r^2+s^2=d^2, v=(r,s)/d and J=[[r,s],[s,-r]]/d. -/
theorem reflection_isometry (r s d x y : Int) (h : r^2+s^2 = d^2) :
    (r*x+s*y)^2+(s*x-r*y)^2 = d^2*(x^2+y^2) := by
  rw [← h]
  polynomial

theorem reflection_psd (r s d x y : Int) (h : r^2+s^2 = d^2) :
    0 ≤ (2*d)*(d*(x^2+y^2)+x*(r*x+s*y)+y*(s*x-r*y)) := by
  have e := reflection_isometry r s d x y h
  have idn :
      (2*d)*(d*(x^2+y^2)+x*(r*x+s*y)+y*(s*x-r*y)) =
      (d*x+(r*x+s*y))^2 + (d*y+(s*x-r*y))^2 := by
    calc
      _ = (d*x+(r*x+s*y))^2 + (d*y+(s*x-r*y))^2 +
          (d^2*(x^2+y^2)-((r*x+s*y)^2+(s*x-r*y)^2)) := by polynomial
      _ = _ := by rw [e]; omega
  rw [idn]
  exact Int.add_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)

theorem completion_column (lam a r s d c : Int) (h : (lam-a)*r = c*d) :
    a*d^2+(lam-a)*r*r = a*d^2+c*d*r ∧ (lam-a)*r*s = c*d*s := by
  rw [h]
  exact ⟨rfl, rfl⟩

theorem dual_square (r s d x y : Int) (h : r^2+s^2 = d^2) :
    (r*x+s*y)^2 ≤ d^2*(x^2+y^2) := by
  rw [← reflection_isometry r s d x y h]
  exact Int.le_add_of_nonneg_right (Int.sq_nonneg _)

theorem gap_lower (r s d t a x y : Int) (h : r^2+s^2 = d^2)
    (hd : 0 ≤ d) (ht : a ≤ t) (hg : r*x+s*y ≤ a*d) :
    ((t-a)*(d*d))^2 ≤ d^2*((t*r-d*x)^2+(t*s-d*y)^2) := by
  have hid : r*(t*r-d*x)+s*(t*s-d*y) = t*(r^2+s^2)-d*(r*x+s*y) := by polynomial
  have step : (t-a)*(d*d) ≤ r*(t*r-d*x)+s*(t*s-d*y) := by
    rw [hid, h]
    have hle := Int.mul_le_mul_of_nonneg_left hg hd
    have e : (t-a)*(d*d) = t*d^2-d*(a*d) := by polynomial
    rw [e]
    omega
  have nn := Int.mul_nonneg (Int.sub_nonneg_of_le ht) (Int.mul_nonneg hd hd)
  have sq := Int.mul_self_le_mul_self nn step
  have dd := dual_square r s d (t*r-d*x) (t*s-d*y) h
  apply Int.le_trans _ dd
  rw [square_mul, square_mul]
  exact sq

theorem gap_attained (r s d t a : Int) (h : r^2+s^2 = d^2) :
    (t*r-a*r)^2+(t*s-a*s)^2 = (t-a)^2*d^2 := by
  rw [← h]
  polynomial

def observed (rows : List Int) : Int × Int × Int × Int :=
  (count rows, mass rows, tally (fun _ => 0) rows, tally (fun x => x*0) rows)

theorem blind_collision (c : Int) :
    observed [c,c,c,-3*c] = observed [0,0,0,0] ∧
    spread [c,c,c,-3*c] = 48*c^2 ∧ mass [c,c,c] = 3*c := by
  simp only [observed, count, mass, spread, energy, tally, id_eq, Prod.mk.injEq]
  constructor
  · repeat' first | constructor | polynomial
  · rw [show -3*c = -(c+c+c) by omega]
    constructor
    · simp only [square_mul, Int.add_mul, Int.mul_add, Int.neg_mul,
        Int.mul_neg, Int.zero_mul, Int.mul_zero, Int.one_mul]
      omega
    · omega

theorem sign_lower (estimate d radius : Int) (p : d-estimate ≤ radius)
    (q : estimate-(-d) ≤ radius) : d ≤ radius := by omega

theorem block_gap (b : Int) (h : 2 ≤ b) : b < b^2 := by
  have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ b by omega)
  rw [square_mul]
  omega

theorem median_majority (g f radius dist : Int)
    (hc : g*(dist-2*radius) ≤ f*dist) :
    (g-f)*dist ≤ 2*g*radius := by
  have e : (g-f)*dist = g*(dist-2*radius)-f*dist+2*g*radius := by polynomial
  rw [e]
  omega

theorem half_ambiguity (b d : Int) :
    b*(d+d)+b*0 = b*d+b*d ∧ b*0+b*(d+d) = b*d+b*d := by
  constructor <;> polynomial

/- Rank-one plane leakage compared with a coherent cross column.
   Here a=45 and v=(3,4)/5. The two admissible spikes are 120 and 250. -/
def act (x y z p q : Int) : Int × Int := (x*p+y*q,y*p+z*q)

theorem column_twins :
    act 72 36 93 1 0 = act 72 36 18 1 0 ∧
    act 72 36 93 3 4 = (120*3,120*4) ∧
    act 72 36 18 2 1 = (90*2,90*1) ∧
    72*18 = (36:Int)^2 ∧
    act 90 120 160 3 4 = (250*3,250*4) ∧
    (act 90 120 160 1 0).1 = (act 90 0 0 1 0).1 ∧
    act 90 120 160 1 0 ≠ act 90 0 0 1 0 := by decide

theorem centered_test (u v a : Int) :
    (u-a)^2+v^2 ≤ a^2 ↔ u^2+v^2 ≤ 2*a*u := by
  have e : (u-a)^2+v^2 = u^2+v^2+a^2-2*a*u := by polynomial
  rw [e]
  constructor <;> intro h <;> omega

#print axioms tally_append
#print axioms tally_perm
#print axioms hot_cold
#print axioms count_nonneg
#print axioms square_mul
#print axioms twice
#print axioms insert_identity
#print axioms spread_nonneg
#print axioms anova_identity
#print axioms resilience
#print axioms two_point_equality
#print axioms zero_sum_spike
#print axioms signed_step
#print axioms signed_cost
#print axioms joint_sensitivity
#print axioms no_free_channel
#print axioms reused_noise
#print axioms noisy_mean_identity
#print axioms noisy_dyad_identity
#print axioms plane_bound
#print axioms cross_bound
#print axioms transfer_gate
#print axioms certified_shift
#print axioms noise_completeness
#print axioms reflection_isometry
#print axioms reflection_psd
#print axioms completion_column
#print axioms dual_square
#print axioms gap_lower
#print axioms gap_attained
#print axioms blind_collision
#print axioms sign_lower
#print axioms block_gap
#print axioms median_majority
#print axioms half_ambiguity
#print axioms column_twins
#print axioms centered_test

end Jubilee.V10D06
