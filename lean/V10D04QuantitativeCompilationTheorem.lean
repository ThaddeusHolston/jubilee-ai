import Init

/-!
V10-D04. Finite certificates for quantitative compilation.
Matrices are extended by zero outside the active rows when constructing witnesses.
All field computations here are over the rationals. See REPORT.md for the real
Gaussian experiments, their statistical converses and the correspondence.
-/
set_option autoImplicit false
namespace V10D04

abbrev Vec := Nat → Rat
abbrev Mat := Nat → Vec

/-- A factorization with k scalar channels. Unused channels may have zero factors. -/
inductive Channels : Nat → Mat → Prop where
  | empty : Channels 0 (fun _ _ => 0)
  | add {k : Nat} {A : Mat} (u v : Vec) (h : Channels k A) :
      Channels (k+1) (fun i j => u i * v j + A i j)

def eliminate (A : Mat) (c : Vec) : Mat :=
  fun i j => A (i+1) (j+1) - c i * A 0 (j+1)

theorem eliminate_bound {k : Nat} {A : Mat} (h : Channels k A) (c : Vec) :
    Channels k (eliminate A c) := by
  induction h with
  | empty =>
    have e : eliminate (fun _ _ => 0) c = (fun _ _ => 0) := by
      funext i j
      unfold eliminate
      grind
    rw [e]
    exact .empty
  | @add k A u v _ ih =>
    have e : eliminate (fun i j => u i * v j + A i j) c =
        (fun i j => (u (i+1) - c i * u 0) * v (j+1) + eliminate A c i j) := by
      funext i j
      unfold eliminate
      grind
    rw [e]
    exact .add (fun i => u (i+1) - c i * u 0) (fun j => v (j+1)) ih

/-- Cancel a factor with nonzero first entry, wherever it occurs in the list. -/
theorem pivot_drop {k : Nat} {A : Mat} (h : Channels k A) (hne : A 0 0 ≠ 0) :
    ∃ t c, k = t+1 ∧ Channels t (eliminate A c) := by
  induction h with
  | empty => exact False.elim (hne rfl)
  | @add k A u v h ih =>
    by_cases hu : u 0 = 0
    · have ha : A 0 0 ≠ 0 := by grind
      obtain ⟨t,c,ht,hc⟩ := ih ha
      refine ⟨t+1,c,by omega,?_⟩
      have e : eliminate (fun i j => u i * v j + A i j) c =
          (fun i j => u (i+1) * v (j+1) + eliminate A c i j) := by
        funext i j
        unfold eliminate
        grind
      rw [e]
      exact .add (fun i => u (i+1)) (fun j => v (j+1)) hc
    · let c : Vec := fun i => u (i+1) / u 0
      refine ⟨k,c,rfl,?_⟩
      have e : eliminate (fun i j => u i * v j + A i j) c = eliminate A c := by
        funext i j
        have hc : c i * u 0 = u (i+1) := Rat.div_mul_cancel hu
        unfold eliminate
        grind
      rw [e]
      exact eliminate_bound h c

def Triangle (n : Nat) (A : Mat) : Prop :=
  (∀ i, i < n → A i i ≠ 0) ∧ (∀ i j, i < j → j < n → A i j = 0)

theorem channel_floor {n k : Nat} {A : Mat} (h : Channels k A) (tri : Triangle n A) :
    n ≤ k := by
  induction n generalizing k A with
  | zero => omega
  | succ n ih =>
    obtain ⟨t,c,ht,hc⟩ := pivot_drop h (tri.1 0 (by omega))
    have rem : Triangle n (eliminate A c) := by
      constructor
      · intro i hi
        have d := tri.1 (i+1) (by omega)
        have z := tri.2 0 (i+1) (by omega) (by omega)
        unfold eliminate
        grind
      · intro i j hij hj
        have d := tri.2 (i+1) (j+1) (by omega) (by omega)
        have z := tri.2 0 (j+1) (by omega) (by omega)
        unfold eliminate
        grind
    have := ih hc rem
    omega

def rows (n : Nat) (A : Mat) : Mat := fun i j => if i < n then A i j else 0

theorem row_construction (n : Nat) (A : Mat) : Channels n (rows n A) := by
  induction n with
  | zero =>
    have e : rows 0 A = (fun _ _ => 0) := by funext i j; simp [rows]
    rw [e]
    exact .empty
  | succ n ih =>
    let u : Vec := fun i => if i = n then 1 else 0
    have e : rows (n+1) A = (fun i j => u i * A n j + rows n A i j) := by
      funext i j
      unfold rows u
      by_cases hi : i = n
      · subst i
        simp [Rat.add_zero]
      · by_cases hj : i < n
        · have hj' : i < n + 1 := by omega
          simp [hi,hj,hj',Rat.zero_add]
        · have hj' : ¬i < n + 1 := by omega
          simp [hi,hj,hj',Rat.zero_add]
    rw [e]
    exact .add u (A n) ih

def stripe (q : Nat) (a : Vec) : Mat :=
  fun i j => if j / q = i then a j else 0

theorem restrict_columns {k : Nat} {A : Mat} (h : Channels k A) (f : Nat → Nat) :
    Channels k (fun i j => A i (f j)) := by
  induction h with
  | empty => exact .empty
  | add u v _ ih => exact .add u (fun j => v (f j)) ih

theorem exact_stripe_rank (m q : Nat) (hq : 0 < q) (a : Vec)
    (ha : ∀ i, i < m → a (i*q) ≠ 0) :
    Channels m (rows m (stripe q a)) ∧
    ∀ k, Channels k (rows m (stripe q a)) → m ≤ k := by
  refine ⟨row_construction _ _, ?_⟩
  intro k hk
  apply channel_floor (restrict_columns hk (fun i => i*q))
  constructor
  · intro i hi
    simpa [rows, stripe, hi, Nat.mul_div_cancel _ hq] using ha i hi
  · intro i j hij hj
    have h : i < m := by omega
    have hji : j ≠ i := by omega
    simp [rows, stripe, h, Nat.mul_div_cancel _ hq, hji]

theorem stripe_support (m q i j : Nat) (a : Vec) (ha : a j ≠ 0) :
    rows m (stripe q a) i j ≠ 0 ↔ i < m ∧ j / q = i := by
  unfold rows stripe
  by_cases h : i < m
  · by_cases hj : j/q = i <;> simp [h,hj,ha]
  · simp [h]

/-- Every injection of initial intervals respects size. Swap the image of the
last input with the last target, then recurse on the remaining inputs. -/
theorem interval_floor (n m : Nat) (f : Nat → Nat)
    (hb : ∀ i, i < n → f i < m)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j) : n ≤ m := by
  induction n generalizing m f with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => have := hb n (by omega); omega
    | succ m =>
      let g := fun i => if f i = m then f n else f i
      have hne : ∀ i, i < n → f i ≠ f n := by
        intro i h e
        have := hi i n (by omega) (by omega) e
        omega
      have hbg : ∀ i, i < n → g i < m := by
        intro i h
        have := hb i (by omega)
        have := hb n (by omega)
        have := hne i h
        unfold g
        split <;> omega
      have hig : ∀ i j, i < n → j < n → g i = g j → i = j := by
        intro i j hai haj he
        apply hi i j (by omega) (by omega)
        have := hne i hai
        have := hne j haj
        unfold g at he
        split at he <;> split at he <;> omega
      have := ih m g hbg hig
      omega

theorem bit_floor (facts bits : Nat) (enc dec : Nat → Nat)
    (bound : ∀ x, x < 2^facts → enc x < 2^bits)
    (exactness : ∀ x, x < 2^facts → dec (enc x) = x) : facts ≤ bits := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply interval_floor _ _ enc bound
  intro i j hi hj hij
  rw [← exactness i hi, ← exactness j hj, hij]

/-- A public clock can pack m independent rows into slots with k lanes each. -/
def Packing (m slots k : Nat) : Prop :=
  ∃ slot lane : Nat → Nat,
    (∀ i, i < m → slot i < slots ∧ lane i < k) ∧
    (∀ i j, i < m → j < m → slot i = slot j → lane i = lane j → i = j)

theorem packing_iff (m slots k : Nat) (hk : 0 < k) :
    Packing m slots k ↔ m ≤ slots*k := by
  constructor
  · intro pack
    obtain ⟨s,l,hb,hi⟩ := pack
    apply interval_floor m (slots*k) (fun i => s i*k+l i)
    · intro i h
      obtain ⟨hs,hl⟩ := hb i h
      have ht := Nat.mul_le_mul_right k (show s i + 1 ≤ slots by omega)
      rw [Nat.add_mul, Nat.one_mul] at ht
      omega
    · intro i j a b e
      obtain ⟨_,li⟩ := hb i a
      obtain ⟨_,lj⟩ := hb j b
      have h : s i = s j := by
        by_cases p : s i < s j
        · have ht := Nat.mul_le_mul_right k (show s i + 1 ≤ s j by omega)
          rw [Nat.add_mul, Nat.one_mul] at ht
          omega
        by_cases p' : s j < s i
        · have ht := Nat.mul_le_mul_right k (show s j + 1 ≤ s i by omega)
          rw [Nat.add_mul, Nat.one_mul] at ht
          omega
        omega
      apply hi i j a b h
      rw [h] at e
      omega
  · intro h
    refine ⟨fun i => i/k, fun i => i%k, ?_, ?_⟩
    · intro i a
      exact ⟨(Nat.div_lt_iff_lt_mul hk).mpr (by omega), Nat.mod_lt _ hk⟩
    · intro i j _ _ hs hl
      have hi := Nat.div_add_mod i k
      have hj := Nat.div_add_mod j k
      change i/k = j/k at hs
      change i%k = j%k at hl
      rw [hs,hl] at hi
      omega

def degree : Nat → Nat
  | 0 => 1
  | t+1 => degree t + degree t

theorem degree_eq (t : Nat) : degree t = 2^t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [degree, ih, Nat.pow_succ, Nat.mul_two]

theorem serial_barrier (s t L : Nat) (hlt : t < s) (hL : 0 < L) :
    degree (t*L) < degree (s*L) := by
  rw [degree_eq, degree_eq]
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right hlt hL)

def Full (s r q L d t h k w : Nat) : Prop :=
  h ≤ t*L ∧ s*r*(q+1) ≤ d ∧ s*r*q ≤ w ∧ Packing (s*r) (t*L-h) k

theorem full_iff (s r q L d t h k w : Nat) (hk : 0 < k) :
    Full s r q L d t h k w ↔
      h ≤ t*L ∧ s*r*(q+1) ≤ d ∧ s*r*q ≤ w ∧ s*r ≤ (t*L-h)*k := by
  unfold Full
  rw [packing_iff _ _ _ hk]

/-- Risk identity for independent signs of energy A and calibrated variance V.
x is the normalized response gain and p the projection leverage. -/
def loss (A V p x : Rat) : Rat :=
  (1-p)*A + p*(A*(1-x)^2 + V*x^2)

theorem square_certificate (A V p x : Rat) :
    (A+V)*loss A V p x + p*A^2 =
    A*(A+V) + p*((A+V)*x-A)^2 := by
  unfold loss
  grind

theorem sq_pos (x : Rat) : 0 ≤ x^2 := by
  have e : x^2 = x*x := by grind
  rw [e]
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have h : 0 ≤ -x := by grind
    have e' : x*x = (-x)*(-x) := by grind
    rw [e']
    exact Rat.mul_nonneg h h

def bill (A V : Rat) : List (Rat × Rat) → Rat
  | [] => 0
  | (p,x)::tail => loss A V p x + bill A V tail

def mass : List (Rat × Rat) → Rat
  | [] => 0
  | (p,_)::tail => p + mass tail

def sizeQ : List (Rat × Rat) → Rat
  | [] => 0
  | _::tail => 1 + sizeQ tail

theorem risk_floor (A V B : Rat) (xs : List (Rat × Rat))
    (hp : ∀ z ∈ xs, 0 ≤ z.1) (hb : mass xs ≤ B) :
    sizeQ xs * A * (A+V) ≤ (A+V)*bill A V xs + B*A^2 := by
  have h : sizeQ xs * A * (A+V) ≤ (A+V)*bill A V xs + mass xs*A^2 := by
    clear hb
    induction xs with
    | nil => simp [sizeQ, bill, mass, Rat.zero_add]
    | cons z zs ih =>
      obtain ⟨p,x⟩ := z
      have ht := ih (by intro a ha; exact hp a (List.mem_cons_of_mem _ ha))
      have hn : 0 ≤ p := hp (p,x) (by simp)
      have hsq := Rat.mul_nonneg hn (sq_pos ((A+V)*x-A))
      have e := square_certificate A V p x
      simp only [sizeQ,bill,mass]
      grind
  have he := Rat.mul_le_mul_of_nonneg_right hb (sq_pos A)
  grind

theorem risk_attainment (A V : Rat) (xs : List (Rat × Rat))
    (hx : ∀ z ∈ xs, z.2*(A+V) = A) :
    (A+V)*bill A V xs + mass xs*A^2 = sizeQ xs * A * (A+V) := by
  induction xs with
  | nil => simp [sizeQ,bill,mass,Rat.zero_add]
  | cons z zs ih =>
    obtain ⟨p,x⟩ := z
    have ht := ih (by intro a ha; exact hx a (List.mem_cons_of_mem _ ha))
    have hn : x*(A+V) = A := hx (p,x) (by simp)
    have e := square_certificate A V p x
    simp only [sizeQ,bill,mass]
    grind

theorem optimal_gain (A V : Rat) (h : A+V ≠ 0) :
    (A/(A+V))*(A+V) = A := Rat.div_mul_cancel h

/-- Clearing the positive denominators gives a certificate using only integers.
a/b is the required fraction of explained energy, S/T the signal to noise scale. -/
def Useful (n cap a b S T : Nat) : Prop :=
  a*n*(S+T*n) ≤ b*min n cap*S

theorem joint_boundary (n cap a b S T : Nat) :
    Useful n cap a b S T ↔
    a*n*(S+T*n) ≤ b*n*S ∧ a*n*(S+T*n) ≤ b*cap*S := by
  unfold Useful
  by_cases h : n ≤ cap
  · rw [Nat.min_eq_left h]
    have he := Nat.mul_le_mul_right S (Nat.mul_le_mul_left b h)
    omega
  · have hl : cap ≤ n := by omega
    rw [Nat.min_eq_right hl]
    have he := Nat.mul_le_mul_right S (Nat.mul_le_mul_left b hl)
    omega

theorem signal_floor (n cap a b S T : Nat) (hn : 0 < n) :
    Useful n cap a b S T ↔
    a*(S+T*n) ≤ b*S ∧ a*n*(S+T*n) ≤ b*cap*S := by
  rw [joint_boundary]
  have e : a*n*(S+T*n) ≤ b*n*S ↔ a*(S+T*n) ≤ b*S := by
    rw [Nat.mul_right_comm a n, Nat.mul_right_comm b n]
    exact Nat.mul_le_mul_right_iff hn
  rw [e]

theorem phase_down (n m cap a b S T : Nat) (hn : 0 < n) (h : n ≤ m)
    (ok : Useful m cap a b S T) : Useful n cap a b S T := by
  rw [signal_floor _ _ _ _ _ _ hn]
  rw [signal_floor _ _ _ _ _ _ (by omega : 0 < m)] at ok
  have he : S+T*n ≤ S+T*m := by
    have := Nat.mul_le_mul_left T h
    omega
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left a he) ok.1,
    Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left a h) he) ok.2⟩

theorem budget_iff (n B a b S T : Nat) (h : a*n ≤ b*B) :
    a*n*(S+T*n) ≤ b*B*S ↔ a*n*(T*n) ≤ (b*B-a*n)*S := by
  rw [Nat.mul_add, Nat.sub_mul]
  have := Nat.mul_le_mul_right S h
  omega

theorem raw_threshold (n kappa budget : Nat) (hk : 0 < kappa) :
    n*kappa^2 ≤ budget^2 ↔ n ≤ budget^2 / kappa^2 := by
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos hk)).symm

theorem planetary_boundary :
    Useful (78*4*8) (305*4*8) 9999 10000 (50000^2) 100 ∧
    ¬ Useful (79*4*8) (305*4*8) 9999 10000 (50000^2) 100 := by
  unfold Useful
  decide

theorem same_time_opposite :
    Useful 1 4096 9999 10000 (50000^2) 100 ∧
    ¬ Useful 4096 4096 9999 10000 (50000^2) 100 := by
  unfold Useful
  decide

theorem approximation_escape :
    Useful 10 9 351 400 1000 1 ∧ 9 < 10 := by
  unfold Useful
  decide

/-- Search the finite transcript, using its length as a sentinel. -/
def visit (addr : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if addr t = i then t else visit addr i t

theorem visit_spec (addr : Nat → Nat) (i t : Nat) :
    (visit addr i t < t ∧ addr (visit addr i t) = i) ∨
    (∀ j, j < t → addr j ≠ i) := by
  induction t with
  | zero => right; intro j hj; omega
  | succ t ih =>
    rw [visit]
    split
    · left; exact ⟨by omega, by assumption⟩
    · cases ih with
      | inl yes => left; exact ⟨by omega, yes.2⟩
      | inr no =>
        right
        intro j hj
        by_cases h : j = t
        · subst j; assumption
        · exact no j (by omega)

/-- An adaptive deterministic transcript cannot tell two inputs apart if
they agree on all the cells actually inspected on the first input. -/
def flipCell (x : Nat → Bool) (i : Nat) : Nat → Bool :=
  fun j => if j = i then !(x j) else x j

theorem probe_floor {α : Type} (bits passes perPass : Nat)
    (output : (Nat → Bool) → α) (x : Nat → Bool) (addr : Nat → Nat)
    (sens : ∀ i, i < bits → output x ≠ output (flipCell x i))
    (stable : ∀ y, (∀ j, j < passes*perPass → y (addr j) = x (addr j)) →
      output x = output y) : bits ≤ passes*perPass := by
  let f := fun i => visit addr i (passes*perPass)
  have ok : ∀ i, i < bits → f i < passes*perPass ∧ addr (f i) = i := by
    intro i hi
    cases visit_spec addr i (passes*perPass) with
    | inl hit => exact hit
    | inr miss =>
      apply False.elim
      apply sens i hi
      apply stable
      intro j hj
      simp [flipCell, miss j hj]
  apply interval_floor bits _ f (fun i hi => (ok i hi).1)
  intro i j hi hj he
  rw [← (ok i hi).2, ← (ok j hj).2, he]

theorem rank_separation (m q : Nat) (hm : 1 < m) (hq : 0 < q)
    (a : Vec) (ha : ∀ i, i < m → a (i*q) ≠ 0) :
    Channels 1 (rows 1 (stripe q a)) ∧ ¬ Channels 1 (rows m (stripe q a)) := by
  refine ⟨row_construction _ _, ?_⟩
  intro c
  have := (exact_stripe_rank m q hq a ha).2 1 c
  omega

theorem no_scalar_cutoff :
    ¬ ∃ limit : Nat, (Useful 1 4096 9999 10000 (50000^2) 100 ↔ 128 ≤ limit) ∧
      (Useful 4096 4096 9999 10000 (50000^2) 100 ↔ 128 ≤ limit) := by
  intro h
  obtain ⟨_,lo,hi⟩ := h
  exact same_time_opposite.2 (hi.mpr (lo.mp same_time_opposite.1))

/-- A finite rational form of the sign-panel argument. Each vector is the
flattened projected image of a cell. Every choice of signs is tested. -/
def energy (x : Vec) : Nat → Rat
  | 0 => 0
  | n+1 => energy x n + x n * x n

def plusV (x y : Vec) : Vec := fun i => x i + y i
def minusV (x y : Vec) : Vec := fun i => x i - y i

theorem parallelogram (x y : Vec) (n : Nat) :
    energy (plusV x y) n + energy (minusV x y) n =
    2 * (energy x n + energy y n) := by
  induction n with
  | zero => simp [energy, Rat.zero_add]
  | succ n ih =>
    simp only [energy, plusV, minusV] at *
    grind

def SignedBound (n : Nat) (K : Rat) (z : Vec) : List Vec → Prop
  | [] => energy z n ≤ K
  | v::tail => SignedBound n K (plusV z v) tail ∧ SignedBound n K (minusV z v) tail

def charges (n : Nat) : List Vec → Rat
  | [] => 0
  | v::tail => energy v n + charges n tail

theorem sign_converse (n : Nat) (K : Rat) (z : Vec) (vs : List Vec)
    (h : SignedBound n K z vs) : energy z n + charges n vs ≤ K := by
  induction vs generalizing z with
  | nil => simpa [charges, Rat.add_zero] using (show energy z n ≤ K from h)
  | cons v vs ih =>
    rw [SignedBound] at h
    have hp := ih (plusV z v) h.1
    have hm := ih (minusV z v) h.2
    have he := parallelogram z v n
    rw [charges]
    grind

def zeroV : Vec := fun _ => 0

theorem zero_energy (n : Nat) : energy zeroV n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [energy, ih]; simp [zeroV, Rat.zero_add]

def panelCharge (n : Nat) : List (List Vec) → Rat
  | [] => 0
  | vs::tail => charges n vs + panelCharge n tail

def copies (K : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => K + copies K n

theorem panel_capacity (n : Nat) (K : Rat) (panels : List (List Vec))
    (h : ∀ p ∈ panels, SignedBound n K zeroV p) :
    panelCharge n panels ≤ copies K panels.length := by
  induction panels with
  | nil => exact Rat.le_refl
  | cons p ps ih =>
    have h1 := sign_converse n K zeroV p (h p (by simp))
    rw [zero_energy, Rat.zero_add] at h1
    have h2 := ih (by intro u hu; exact h u (List.mem_cons_of_mem _ hu))
    simp only [panelCharge,List.length_cons,copies]
    grind

theorem projected_risk_floor (A V K : Rat) (n : Nat) (panels : List (List Vec))
    (xs : List (Rat × Rat))
    (hp : ∀ z ∈ xs, 0 ≤ z.1) (hm : mass xs = panelCharge n panels)
    (hc : ∀ p ∈ panels, SignedBound n K zeroV p) :
    sizeQ xs * A * (A+V) ≤ (A+V)*bill A V xs + copies K panels.length*A^2 := by
  apply risk_floor _ _ _ _ hp
  rw [hm]
  exact panel_capacity n K panels hc

#print axioms eliminate_bound
#print axioms pivot_drop
#print axioms channel_floor
#print axioms row_construction
#print axioms restrict_columns
#print axioms exact_stripe_rank
#print axioms stripe_support
#print axioms interval_floor
#print axioms bit_floor
#print axioms packing_iff
#print axioms degree_eq
#print axioms serial_barrier
#print axioms full_iff
#print axioms square_certificate
#print axioms sq_pos
#print axioms risk_floor
#print axioms risk_attainment
#print axioms optimal_gain
#print axioms joint_boundary
#print axioms signal_floor
#print axioms phase_down
#print axioms budget_iff
#print axioms raw_threshold
#print axioms planetary_boundary
#print axioms same_time_opposite
#print axioms approximation_escape
#print axioms visit_spec
#print axioms probe_floor
#print axioms rank_separation
#print axioms no_scalar_cutoff
#print axioms parallelogram
#print axioms sign_converse
#print axioms zero_energy
#print axioms panel_capacity
#print axioms projected_risk_floor

end V10D04
