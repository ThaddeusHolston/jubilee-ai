import Init

/-!
Finite algebra for the post-deletion frontier. Indices are zero based.
Functions outside the leading n by n square are immaterial. Clearing denominators lets the
kernel check all dimensions without a floating point decision procedure.
-/
namespace V10D09

abbrev Mat := Nat → Nat → Int
abbrev Vec := Nat → Int

def total : Nat → Vec → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_zero {n : Nat} {f : Vec} (h : ∀ k, k < n → f k = 0) :
    total n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih (fun k hk => h k (by omega)), h n (by omega), Int.add_zero]

theorem total_at {n i : Nat} {f : Vec} (hi : i < n)
    (h : ∀ k, k < n → k ≠ i → f k = 0) : total n f = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases he : n = i
    · rw [total_zero (fun k hk => h k (by omega) (by omega)), Int.zero_add, he]
    · rw [h n (by omega) he, Int.add_zero]
      exact ih (by omega) (fun k hk => h k (by omega))

def Lower (n : Nat) (W : Mat) : Prop := ∀ i j, i < n → i < j → W i j = 0
def Regular (n : Nat) (W : Mat) : Prop := ∀ i, i < n → W i i ≠ 0
def Band (n b : Nat) (W : Mat) : Prop := ∀ i j, i < n → j + b < i → W i j = 0
def precision (n : Nat) (W : Mat) : Mat :=
  fun i j => total n fun k => W k i * W k j
def cov (n : Nat) (L : Mat) : Mat :=
  fun i j => total n fun k => L i k * L j k
def mul (n : Nat) (A B : Mat) : Mat :=
  fun i j => total n fun k => A i k * B k j

theorem cov_band {n b : Nat} {L : Mat} (hl : Lower n L) (hb : Band n b L) :
    Band n b (cov n L) := by
  intro i j hi hj
  apply total_zero
  intro k _
  change L i k * L j k = 0
  by_cases hk : k ≤ j
  · rw [hb i k hi (by omega), Int.zero_mul]
  · rw [hl j k (by omega) (by omega), Int.mul_zero]

theorem precision_band {n b : Nat} {W : Mat} (hl : Lower n W) (hb : Band n b W) :
    Band n b (precision n W) := by
  intro i j hi hj
  apply total_zero
  intro k hk
  change W k i * W k j = 0
  by_cases h : k < i
  · rw [hl k i hk h, Int.zero_mul]
  · rw [hb k j hk (by omega), Int.mul_zero]

theorem reverse_elimination {n b : Nat} {W : Mat} (hl : Lower n W)
    (hd : Regular n W) (hp : Band n b (precision n W)) : Band n b W := by
  have aux : ∀ r i j : Nat, n ≤ i + r → i < n → j + b < i → W i j = 0 := by
    intro r
    induction r with
    | zero => intros; omega
    | succ r ih =>
      intro i j hr hi hj
      have h : precision n W i j = W i i * W i j := by
        unfold precision
        apply total_at (f := fun k => W k i * W k j) hi
        intro k hk hki
        by_cases lt : k < i
        · rw [hl k i hk lt, Int.zero_mul]
        · rw [ih k j (by omega) hk (by omega), Int.mul_zero]
      rw [hp i j hi hj] at h
      exact (Int.mul_eq_zero.mp h.symm).resolve_left (hd i hi)
  exact fun i j hi hj => aux n i j (by omega) hi hj

def action (n : Nat) (W : Mat) (x : Vec) (t : Nat) :=
  total n (fun k => W t k * x k)
def pulse (i j : Nat) : Vec := fun k => if i ≤ k ∧ k < j then 1 else 0
def debt (n : Nat) (W : Mat) (x : Vec) (t : Nat) :=
  total t fun k => action n W x k * action n W x k

theorem debt_step (n : Nat) (W : Mat) (x : Vec) (t : Nat) :
    debt n W x (t+1) = debt n W x t ↔ action n W x t = 0 := by
  change debt n W x t + action n W x t * action n W x t = debt n W x t ↔ _
  constructor
  · intro h
    have e : action n W x t * action n W x t = 0 := by omega
    exact (Int.mul_eq_zero.mp e).elim id id
  · intro h
    rw [h, Int.mul_zero, Int.add_zero]

def Frozen (n b : Nat) (W : Mat) : Prop :=
  ∀ i j t, i < j → j+b ≤ t → t < n →
    debt n W (pulse i j) (t+1) = debt n W (pulse i j) t

theorem horizon_iff {n b : Nat} {W : Mat} : Frozen n b W ↔ Band n b W := by
  constructor
  · intro h t i ht hi
    have z := (debt_step ..).mp (h i (i+1) t (by omega) (by omega) ht)
    unfold action at z
    have single : total n (fun k => W t k * pulse i (i+1) k) =
        W t i * pulse i (i+1) i := by
      apply total_at (i := i) (by omega)
      intro k _ hk
      unfold pulse
      rw [ite_eq_right (by omega), Int.mul_zero]
    rw [single] at z
    simpa [pulse, Int.mul_one] using z
  · intro h i j t _ hj ht
    apply (debt_step ..).mpr
    apply total_zero
    intro k _
    change W t k * pulse i j k = 0
    unfold pulse
    split
    · rw [h t k ht (by omega), Int.zero_mul]
    · exact Int.mul_zero _

theorem precision_iff_frozen {n b : Nat} {W : Mat} (hl : Lower n W)
    (hd : Regular n W) : Band n b (precision n W) ↔ Frozen n b W := by
  rw [horizon_iff]
  exact ⟨reverse_elimination hl hd, precision_band hl⟩

theorem freeze_to_end {n b i j : Nat} {W : Mat} (hf : Frozen n b W)
    (hi : i < j) {s t : Nat} (hs : j+b ≤ s) (hst : s ≤ t) (ht : t ≤ n) :
    debt n W (pulse i j) t = debt n W (pulse i j) s := by
  induction t with
  | zero => have : s = 0 := by omega
            rw [this]
  | succ t ih =>
    by_cases h : s = t+1
    · rw [h]
    · rw [hf i j t hi (by omega) (by omega), ih (by omega) (by omega)]

def diff : Mat := fun i j => if i = j then 1 else if i = j+1 then -1 else 0
def scan : Mat := fun i j => if j ≤ i then 1 else 0

theorem cov_elimination {n b : Nat} {L : Mat} (hl : Lower n L)
    (hd : Regular n L) (hc : Band n b (cov n L)) : Band n b L := by
  intro i j hi hj
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have h : cov n L i j = L i j * L j j := by
      unfold cov
      apply total_at (f := fun k => L i k * L j k) (i := j) (by omega)
      intro k _ hkj
      by_cases lt : k < j
      · rw [ih k lt (by omega), Int.zero_mul]
      · rw [hl j k (by omega) (by omega), Int.mul_zero]
    rw [hc i j hi hj] at h
    exact (Int.mul_eq_zero.mp h.symm).resolve_right (hd j (by omega))

theorem cov_iff {n b : Nat} {L : Mat} (hl : Lower n L)
    (hd : Regular n L) : Band n b (cov n L) ↔ Band n b L :=
  ⟨cov_elimination hl hd, cov_band hl⟩

/-- Compression by constant blocks. The input contains a block label for each
tick. Every pair separated by more than one block is beyond the band. -/
def compress (n : Nat) (Q : Mat) (block : Nat → Nat) : Mat :=
  fun i j => total n fun t => total n fun s =>
    if block t = i ∧ block s = j then Q t s else 0

theorem compress_band {n b m : Nat} {Q : Mat} (hq : Band n b Q)
    (block : Nat → Nat)
    (sep : ∀ t s, t < n → s < n → block s + 1 < block t → s+b < t) :
    Band m 1 (compress n Q block) := by
  intro i j _ hj
  apply total_zero
  intro t ht
  apply total_zero
  intro s hs
  split
  · rename_i h
    exact hq t s ht (sep t s ht hs (by omega))
  · rfl

theorem block_sep {b t s i j : Nat} (h : j+1 < i)
    (ht : b*i ≤ t) (hs : s < b*(j+1)) : s+b < t := by
  have hh : b*(j+1+1) ≤ b*i := Nat.mul_le_mul_left b h
  rw [Nat.mul_add b (j+1) 1, Nat.mul_one] at hh
  omega

theorem scan_full_tail {n b : Nat} (h : b+1 < n) : ¬Frozen n b scan := by
  intro hf
  have hz := horizon_iff.mp hf (b+1) 0 h (by omega)
  simp [scan] at hz

theorem inv_pair_three : ∀ i j : Fin 3,
    mul 3 diff scan i j = (if i = j then 1 else 0) ∧
    mul 3 scan diff i j = (if i = j then 1 else 0) := by decide +kernel

theorem banded_cov_late :
    Band 3 1 (cov 3 diff) ∧ ¬Frozen 3 1 scan ∧
    debt 3 scan (pulse 0 1) 2 = 2 ∧ debt 3 scan (pulse 0 1) 3 = 3 := by
  refine ⟨cov_band ?_ ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro i j _ h
    unfold diff
    split <;> first | omega | split <;> first | omega | rfl
  · intro i j _ h
    unfold diff
    split <;> first | omega | split <;> first | omega | rfl
  · intro h
    have z := horizon_iff.mp h 2 0 (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : scan 2 0 ≠ 0) z

theorem dense_cov_short :
    Frozen 3 1 diff ∧ ¬Band 3 1 (cov 3 scan) := by
  constructor
  · rw [horizon_iff]
    intro i j _ h
    unfold diff
    split <;> first | omega | split <;> first | omega | rfl
  · intro h
    exact (by decide +kernel : cov 3 scan 2 0 ≠ 0) (h 2 0 (by decide +kernel) (by decide +kernel))

/- Weighted dual minorant, with a sum of squares as the exact remainder. -/
theorem total_add (n : Nat) (f g : Vec) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total, Int.add_zero]
  | succ n ih => rw [total, ih, total, total]; omega

theorem total_scale (n : Nat) (a : Int) (f : Vec) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => exact (Int.mul_zero a).symm
  | succ n ih => rw [total, ih, total, Int.mul_add]

theorem total_le {n : Nat} {f g : Vec} (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have c := h n (by omega)
    rw [total, total]
    omega

theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have a : 0 ≤ -x := by omega
    have b := Int.mul_nonneg a a
    rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at b

def inner (n : Nat) (x y : Vec) : Int := total n (fun k => x k * y k)

theorem minorant (n : Nat) (x y : Vec) :
    2 * inner n x y ≤ inner n x x + inner n y y := by
  unfold inner
  rw [← total_scale, ← total_add]
  apply total_le
  intro k _
  have h := sq_nonneg (x k - y k)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (y k) (x k)] at h
  omega

def avg (n : Nat) (d f : Vec) := total n (fun i => d i * f i)

theorem avg_le {n : Nat} {d f : Vec} {c : Int} (hd : ∀ i, i < n → 0 ≤ d i)
    (hf : ∀ i, i < n → f i ≤ c) : avg n d f ≤ c * total n d := by
  rw [← total_scale]
  apply total_le
  intro i hi
  have h := hd i hi
  have l := hf i hi
  have m := Int.mul_nonneg h (show 0 ≤ c - f i by omega)
  rw [Int.mul_sub, Int.mul_comm (d i) c] at m
  omega

/-- L rows are noise vectors. Y rows are test vectors after whitening.
The caller supplies equality of the weighted test and interval energies. -/
theorem dual_bound {n m : Nat} (L Y : Mat) (d p cost : Vec) (v c : Int)
    (hd : ∀ i, i < n → 0 ≤ d i)
    (hp : ∀ i, i < m → 0 ≤ p i)
    (hv : ∀ i, i < n → inner n (L i) (L i) ≤ v)
    (hc : ∀ i, i < m → cost i ≤ c)
    (balance : avg n d (fun i => inner n (Y i) (Y i)) = avg m p cost) :
    2 * avg n d (fun i => inner n (L i) (Y i)) - c * total m p ≤ v * total n d := by
  have a := avg_le hd hv
  have b := avg_le hp hc
  have c : 2 * avg n d (fun i => inner n (L i) (Y i)) ≤
      avg n d (fun i => inner n (L i) (L i)) + avg n d (fun i => inner n (Y i) (Y i)) := by
    unfold avg
    rw [← total_scale, ← total_add]
    apply total_le
    intro i hi
    have e := minorant n (L i) (Y i)
    have g := Int.mul_nonneg (hd i hi)
      (show 0 ≤ inner n (L i) (L i) + inner n (Y i) (Y i) - 2 * inner n (L i) (Y i) by omega)
    rw [Int.mul_sub, Int.mul_add, Int.mul_left_comm (d i) 2] at g
    dsimp only
    omega
  rw [balance] at c
  omega

/-- Nested active intervals in the tridiagonal dual. -/
theorem nested_step (s x y q : Int) :
    s * ((x + q + q + y) - y) = s * x + (s * q + s * q) := by
  rw [Int.add_sub_cancel, Int.mul_add, Int.mul_add]
  omega

theorem chain_relation (x y u a : Int) (h : 2*u = a+x+y) (hu : u*u = x*(a+x)) :
    (x-y)*(a+2*x+2*u) = a*a := by
  have r : x-y = a+2*x-2*u := by omega
  rw [r, Int.sub_mul, Int.mul_add, Int.mul_add (2*u), Int.mul_comm (2*u) (a+2*x)]
  have sq : 2*u*(2*u) = 4*(u*u) := by
    rw [Int.mul_assoc, Int.mul_left_comm u 2, ← Int.mul_assoc]
    rfl
  rw [sq, hu, Int.mul_add x, Int.add_mul a, Int.mul_add a, Int.mul_add (2*x),
      Int.mul_assoc 2 x a, Int.mul_comm x a, Int.mul_left_comm a 2,
      Int.mul_assoc 2 x (2*x), Int.mul_left_comm x 2]
  omega

theorem adjacent_drop (n : Nat) (a : Vec) :
    total n (fun k => a k - a (k+1)) = a 0 - a n := by
  induction n with
  | zero => unfold total; omega
  | succ n ih => rw [total, ih]; omega

theorem spike_budget (a z t budget : Int) (h : a + t*z = budget) (u : Int) (hu : u ≤ t)
    (hz : 0 ≤ z) : a + u*z ≤ budget := by
  have step := Int.mul_nonneg (show 0 ≤ t-u by omega) hz
  rw [Int.sub_mul] at step
  omega

theorem fixed_moment_grows (p x y : Int) (hp : 0 < p) (h : x < y) :
    p*x < p*y := by
  have step := Int.mul_pos hp (show 0 < y-x by omega)
  rw [Int.mul_sub] at step
  omega

end V10D09

#print axioms V10D09.total_zero
#print axioms V10D09.total_at
#print axioms V10D09.cov_band
#print axioms V10D09.precision_band
#print axioms V10D09.reverse_elimination
#print axioms V10D09.debt_step
#print axioms V10D09.horizon_iff
#print axioms V10D09.precision_iff_frozen
#print axioms V10D09.freeze_to_end
#print axioms V10D09.cov_elimination
#print axioms V10D09.cov_iff
#print axioms V10D09.compress_band
#print axioms V10D09.block_sep
#print axioms V10D09.scan_full_tail
#print axioms V10D09.inv_pair_three
#print axioms V10D09.banded_cov_late
#print axioms V10D09.dense_cov_short
#print axioms V10D09.total_add
#print axioms V10D09.total_scale
#print axioms V10D09.total_le
#print axioms V10D09.sq_nonneg
#print axioms V10D09.minorant
#print axioms V10D09.avg_le
#print axioms V10D09.dual_bound
#print axioms V10D09.nested_step
#print axioms V10D09.chain_relation
#print axioms V10D09.adjacent_drop
#print axioms V10D09.spike_budget
#print axioms V10D09.fixed_moment_grows
