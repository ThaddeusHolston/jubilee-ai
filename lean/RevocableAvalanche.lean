import Init

/- V4-M11. Sites are nonsinks. The missing entries in a row discharge
   to absorbing ports. Counts and packets are unbounded naturals. -/
namespace Avalanche

abbrev Vec (n : Nat) := Fin n → Nat
variable {n : Nat}

def zero : Vec n := fun _ => 0
def plus (a b : Vec n) : Vec n := fun i => a i + b i
def below (a b : Vec n) : Prop := ∀ i, a i ≤ b i
def tick (a : Vec n) (j : Fin n) : Vec n := fun i => a i + if i = j then 1 else 0
def total (f : Vec n) : Nat := ((List.finRange n).map f).sum

private theorem total_add (f g : Vec n) :
    total (fun i => f i + g i) = total f + total g := by
  unfold total
  induction List.finRange n with
  | nil => simp
  | cons j js ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem total_mono {f g : Vec n} (h : below f g) : total f ≤ total g := by
  unfold total
  induction List.finRange n with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h j) ih

private theorem spike (j : Fin n) (f : Vec n) (xs : List (Fin n)) (nd : xs.Nodup) :
    (xs.map (fun i => (if i = j then 1 else 0) * f i)).sum =
      if j ∈ xs then f j else 0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    by_cases e : i = j
    · subst i; simp [ih ht, hn]
    · simp [ih ht, e, Ne.symm e]

private theorem tick_weight (a f : Vec n) (j : Fin n) :
    total (fun i => tick a j i * f i) = total (fun i => a i * f i) + f j := by
  simp only [tick, Nat.add_mul, total_add]
  have h := spike j f _ (List.nodup_finRange n)
  rw [ite_eq_left (List.mem_finRange j)] at h
  exact congrArg (fun z => total (fun i => a i * f i) + z) h

private theorem tick_total (a : Vec n) (j : Fin n) : total (tick a j) = total a + 1 := by
  simpa using tick_weight a (fun _ => 1) j

structure Net (n : Nat) where
  d : Vec n
  edge : Fin n → Vec n
  pos : ∀ i, 0 < d i
  row : ∀ i, total (edge i) ≤ d i

variable (G : Net n)

def incoming (u : Vec n) : Vec n := fun i => total (fun j => u j * G.edge j i)
def Enabled (x u : Vec n) (i : Fin n) : Prop :=
  G.d i * (u i + 1) ≤ x i + incoming G u i
def Upper (x u : Vec n) : Prop := ∀ i, x i + incoming G u i < G.d i * (u i + 1)
def Funded (x u : Vec n) : Prop := ∀ i, G.d i * u i ≤ x i + incoming G u i
def pile (x u : Vec n) : Vec n := fun i => x i + incoming G u i - G.d i * u i

inductive Run (x a : Vec n) : Vec n → Nat → Prop where
  | start : Run x a a 0
  | step {u : Vec n} {t : Nat} (prev : Run x a u t) (i : Fin n)
      (ok : Enabled G x u i) : Run x a (tick u i) (t+1)

def Solves (x u : Vec n) : Prop := (∃ t, Run G x zero u t) ∧ Upper G x u

private theorem inc_tick (u : Vec n) (i j : Fin n) :
    incoming G (tick u j) i = incoming G u i + G.edge j i :=
  tick_weight u (fun k => G.edge k i) j

private theorem inc_add (u v : Vec n) (i : Fin n) :
    incoming G (plus u v) i = incoming G u i + incoming G v i := by
  simp only [incoming, plus, Nat.add_mul, total_add]

private theorem inc_mono {u v : Vec n} (h : below u v) (i : Fin n) :
    incoming G u i ≤ incoming G v i :=
  total_mono (fun j => Nat.mul_le_mul_right _ (h j))

private theorem inc_zero (i : Fin n) : incoming G zero i = 0 := by
  unfold incoming total zero
  induction List.finRange n with
  | nil => simp
  | cons j js ih => rw [List.map_cons, List.sum_cons, ih, Nat.zero_mul, Nat.zero_add]

theorem physical {x u : Vec n} {t : Nat} (r : Run G x zero u t) : Funded G x u := by
  induction r with
  | start => intro i; simp [zero]
  | @step u t _ j ok ih =>
    intro i
    rw [inc_tick, ← Nat.add_assoc]
    by_cases e : i = j
    · subst i; simp only [tick, ↓reduceIte]; exact Nat.le_trans ok (Nat.le_add_right _ _)
    · simpa [tick, e] using Nat.le_trans (ih i) (Nat.le_add_right _ (G.edge j i))

theorem run_length {x a u : Vec n} {t : Nat} (r : Run G x a u t) :
    total u = total a + t := by
  induction r with
  | start => rfl
  | step _ _ _ ih => rw [tick_total, ih, Nat.add_assoc]

/-- The comparison vector need only pass the upper thresholds.
    The starting counts can be a virtual prefix, with signed chip debt. -/
theorem least_action {x a u v : Vec n} {t : Nat}
    (r : Run G x a u t) (lo : below a v) (cap : Upper G x v) : below u v := by
  induction r with
  | start => exact lo
  | @step u t _ j ok ih =>
    intro i
    by_cases e : i = j
    · subst i
      have lt : u j < v j := by
        have h := inc_mono G ih j
        have b := cap j
        unfold Enabled at ok
        have p := ih j
        apply Nat.lt_of_le_of_ne p
        intro eq
        rw [eq] at ok
        omega
      simpa [tick] using Nat.succ_le_of_lt lt
    · simpa [tick, e] using ih i

private theorem bottom (v : Vec n) : below zero v := fun i => Nat.zero_le (v i)

private theorem antisym {u v : Vec n} (h : below u v) (k : below v u) : u = v :=
  funext (fun i => Nat.le_antisymm (h i) (k i))

private theorem least {x u v : Vec n} (h : Solves G x u) (b : Upper G x v) :
    below u v := by
  obtain ⟨t, r⟩ := h.1
  exact least_action G r (bottom v) b

theorem abelian {x u v : Vec n} (h : Solves G x u) (k : Solves G x v) :
    u = v ∧ pile G x u = pile G x v := by
  have eq := antisym (least G h k.2) (least G k h.2)
  exact ⟨eq, congrArg (pile G x) eq⟩

def weight (p x : Vec n) := total (fun i => x i * p i)
def Prices (p : Vec n) : Prop :=
  ∀ j, weight p (G.edge j) + 1 ≤ G.d j * p j

private theorem balance {x u : Vec n} {t : Nat} (r : Run G x zero u t)
    {p : Vec n} (cost : Prices G p) :
    weight p (fun i => x i + incoming G u i) + t ≤
      weight p x + weight p (fun i => G.d i * u i) := by
  induction r with
  | start =>
    simp only [inc_zero, Nat.add_zero, zero, Nat.mul_zero]
    exact Nat.le_add_right _ _
  | @step u t _ j _ ih =>
    have a : weight p (fun i => x i + incoming G (tick u j) i) =
        weight p (fun i => x i + incoming G u i) + weight p (G.edge j) := by
      simp only [weight, inc_tick, ← Nat.add_assoc, Nat.add_mul, total_add]
    have b (v : Vec n) : weight p (fun i => G.d i * v i) =
        total (fun i => v i * (G.d i * p i)) := by
      simp only [weight, Nat.mul_comm (G.d _) (v _), Nat.mul_assoc]
    rw [a, b, tick_weight, ← b]
    have h := cost j
    omega

theorem work_bound {x u : Vec n} {t : Nat} (r : Run G x zero u t)
    {p : Vec n} (cost : Prices G p) : weight p (pile G x u) + t ≤ weight p x := by
  have f := physical G r
  have eq : (fun i => x i + incoming G u i) =
      (fun i => pile G x u i + G.d i * u i) := funext fun i => (Nat.sub_add_cancel (f i)).symm
  have h := balance G r cost
  rw [eq] at h
  unfold weight at h ⊢
  simp only [Nat.add_mul, total_add] at h
  omega

def pick (x u : Vec n) : Option (Fin n) :=
  (List.finRange n).find? (fun i => decide (G.d i * (u i + 1) ≤ x i + incoming G u i))

def sweep (x a : Vec n) : Nat → Vec n
  | 0 => a
  | k+1 =>
    let u := sweep x a k
    match pick G x u with
    | none => u
    | some j => tick u j

private theorem stopped {x u : Vec n} (h : pick G x u = none) : Upper G x u := by
  intro i
  have bad := List.find?_eq_none.mp h i (List.mem_finRange i)
  simpa using bad

private theorem chosen {x u : Vec n} {j : Fin n} (h : pick G x u = some j) :
    Enabled G x u j := by
  unfold pick at h
  have test := List.find?_some h
  unfold Enabled
  exact of_decide_eq_true test

private theorem sweep_spec (x a : Vec n) (k : Nat) :
    ∃ t, t ≤ k ∧ Run G x a (sweep G x a k) t ∧ (t = k ∨ Upper G x (sweep G x a k)) := by
  induction k with
  | zero => exact ⟨0, Nat.le_refl _, .start, .inl rfl⟩
  | succ k ih =>
    obtain ⟨t, ht, r, stop⟩ := ih
    simp only [sweep]
    cases h : pick G x (sweep G x a k) with
    | none => exact ⟨t, by omega, r, .inr (stopped G h)⟩
    | some j =>
      have ok := chosen G h
      have eq := stop.resolve_right (fun cap => Nat.not_lt_of_ge ok (cap j))
      exact ⟨t+1, by omega, .step r j ok, .inl (by omega)⟩

private theorem bounded_sweep {x a : Vec n} {k : Nat}
    (bound : ∀ u t, Run G x a u t → t ≤ k) :
    (∃ t, Run G x a (sweep G x a k) t) ∧ Upper G x (sweep G x a k) := by
  obtain ⟨t, _, r, stop⟩ := sweep_spec G x a k
  refine ⟨⟨t, r⟩, ?_⟩
  rcases stop with eq | cap
  · intro i
    apply Nat.lt_of_not_ge
    intro ok
    have h := bound _ _ (.step r i ok)
    omega
  · exact cap

def cold (p x : Vec n) := sweep G x zero (weight p x)

theorem cold_solves {p : Vec n} (cost : Prices G p) (x : Vec n) :
    Solves G x (cold G p x) := by
  apply bounded_sweep
  intro u t r
  have h := work_bound G r cost
  omega

def full : Vec n := fun i => G.d i - 1
def Covers (q b : Vec n) : Prop := ∀ i, q i + incoming G b i ≤ G.d i * b i

/-- Checking all sites at maximum stable occupancy computes the least
    supersolution of the source inequality, including nonuniform sinks. -/
theorem full_iff (q b : Vec n) : Upper G (plus (full G) q) b ↔ Covers G q b := by
  have hp := G.pos
  unfold Upper Covers plus full
  constructor <;> intro h i <;> specialize h i <;> specialize hp i <;>
    simp only [Nat.mul_add, Nat.mul_one] at * <;> omega

private theorem cap_add {x q v b : Vec n} (hv : Upper G x v) (hb : Covers G q b) :
    Upper G (plus x q) (plus v b) := by
  intro i
  rw [inc_add]
  have a := hv i
  have e := hb i
  simp only [plus, Nat.mul_add] at a ⊢
  omega

theorem shock {x q u v b : Vec n}
    (old : Solves G (plus x q) u) (new : Solves G x v) (hb : Covers G q b) :
    below v u ∧ below u (plus v b) := by
  refine ⟨least G new ?_, least G old (cap_add G new.2 hb)⟩
  intro i
  have h := old.2 i
  unfold plus at h
  omega

private theorem zero_full : Solves G (full G) zero := by
  refine ⟨⟨0, .start⟩, ?_⟩
  intro i
  rw [inc_zero]
  have h := G.pos i
  simp only [full, zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
  omega

def Uniform (q b : Vec n) : Prop :=
  ∀ x u v, Solves G (plus x q) u → Solves G x v → below u (plus v b)

/-- A vector bounds every rollback iff it dominates the full response. Necessity
    is witnessed simultaneously in every coordinate on the full pile. -/
theorem sharp_envelope {q B : Vec n} (sat : Solves G (plus (full G) q) B) (b : Vec n) :
    (Uniform G q b ↔ below B b) ∧ (Covers G q B ∧ (Covers G q b → below B b)) := by
  have small : Uniform G q b → below B b := by
    intro h i
    simpa [plus, zero] using h _ _ _ sat (zero_full G) i
  have suf : Covers G q b → Uniform G q b :=
    fun hb _ _ _ ho hn => (shock G ho hn hb).2
  have dominates : below B b → Uniform G q b := by
    intro h x u v ho hn i
    have hi := (shock G ho hn ((full_iff G q B).mp sat.2)).2 i
    exact Nat.le_trans hi (Nat.add_le_add_left (h i) _)
  exact ⟨⟨small, dominates⟩, (full_iff G q B).mp sat.2, fun h => small (suf h)⟩

def floorVec (u b : Vec n) : Vec n := fun i => u i - b i
def repair (x u b : Vec n) := sweep G x (floorVec u b) (total b)

/-- Rolling back a clipped cover gives a physical chip pile. This is
    stronger than correctness for an arbitrary uniform upper bound. -/
theorem funded_floor {x q u b : Vec n} (old : Funded G (plus x q) u)
    (hb : Covers G q b) : Funded G x (floorVec u b) := by
  let lo := floorVec u b
  have le : below u (plus lo b) := by
    intro j
    simp only [plus, lo, floorVec]
    omega
  intro i
  have inc := inc_mono G le i
  rw [inc_add] at inc
  have a := old i
  unfold plus at a
  have h := hb i
  by_cases e : u i ≤ b i
  · simp [floorVec, Nat.sub_eq_zero_of_le e]
  · have eq : G.d i * u i = G.d i * lo i + G.d i * b i := by
      rw [← Nat.mul_add, show lo i + b i = u i from Nat.sub_add_cancel (by omega)]
    change G.d i * lo i ≤ x i + incoming G lo i
    omega

/-- Recover the new odometer from a short, possibly unfunded suffix.
    No legal prefix reaching the floor is assumed. -/
theorem repair_exact {x q u v b : Vec n}
    (old : Solves G (plus x q) u) (new : Solves G x v) (hb : Uniform G q b) :
    repair G x u b = v ∧
    ∃ t, Run G x (floorVec u b) v t ∧ t + total (floorVec u v) = total (fun i => min (u i) (b i)) := by
  have right := hb x u v old new
  have left : below v u := by
    apply least G new
    intro i
    have a := old.2 i
    unfold plus at a
    omega
  have lo : below (floorVec u b) v := by
    intro i
    have h := right i
    unfold plus at h
    unfold floorVec
    omega
  have budget : total u ≤ total (floorVec u b) + total b := by
    rw [← total_add]
    apply total_mono
    intro i
    simp only [floorVec]
    omega
  have cap : ∀ w t, Run G x (floorVec u b) w t → t ≤ total b := by
    intro w t r
    have z := total_mono (least_action G r lo new.2)
    have p := total_mono left
    rw [run_length G r] at z
    omega
  obtain ⟨⟨t, run⟩, st⟩ := bounded_sweep G cap
  have eq := antisym (least_action G run lo new.2) (least G new st)
  refine ⟨eq, t, eq ▸ run, ?_⟩
  rw [eq] at run
  have len := run_length G run
  have a : total u = total v + total (floorVec u v) := by
    rw [← total_add]
    exact congrArg total (funext (fun i => by
      have h := left i
      simp only [floorVec]
      omega))
  have c : total u = total (floorVec u b) + total (fun i => min (u i) (b i)) := by
    rw [← total_add]
    exact congrArg total (funext (fun i => by simp only [floorVec]; omega))
  omega

private theorem coord_total (w : Vec n) (i : Fin n) : w i ≤ total w := by
  have aux (xs : List (Fin n)) (h : i ∈ xs) : w i ≤ (xs.map w).sum := by
    induction xs with
    | nil => simp at h
    | cons j xs ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with e | mem
      · subst j; omega
      · have le := ih mem; omega
  exact aux _ (List.mem_finRange i)

private theorem raise_cap {x v b : Vec n} (hv : Upper G x v) (hb : Covers G zero b)
    (k : Nat) : Upper G x (fun i => v i + k * b i) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    have cap := cap_add G ih hb
    have e : plus x zero = x := by funext i; simp [plus, zero]
    rw [e] at cap
    simp only [Nat.succ_mul, ← Nat.add_assoc]
    exact cap

/-- A graph-only test for an untrusted candidate, even if no old cache is
    trusted. One positive script suffices, independent of the total mass. -/
theorem certificate_iff {p b : Vec n} (cost : Prices G p)
    (safe : Covers G zero b) (pos : ∀ i, 0 < b i) (x w : Vec n) :
    Solves G x w ↔ Upper G x w ∧ repair G x w b = w := by
  constructor
  · intro h
    have e : plus x zero = x := by funext i; simp [plus, zero]
    have old : Solves G (plus x zero) w := by rw [e]; exact h
    have hb : Uniform G zero b := fun _ _ _ ho hn => (shock G ho hn safe).2
    exact ⟨h.2, (repair_exact G old h hb).1⟩
  rintro ⟨st, eq⟩
  let v := cold G p x
  have hv : Solves G x v := cold_solves G cost x
  unfold repair at eq
  obtain ⟨t, _, r, _⟩ := sweep_spec G x (floorVec w b) (total b)
  rw [eq] at r
  have peel (k : Nat) (h : ∀ i, w i ≤ v i + k * b i) : below w v := by
    induction k with
    | zero => simpa [below] using h
    | succ k ih =>
      apply ih
      apply least_action G r _ (raise_cap G hv.2 safe k)
      intro i
      have a := h i
      rw [Nat.succ_mul] at a
      simp only [floorVec]
      omega
  have le : below w v := by
    apply peel (total w)
    intro i
    exact Nat.le_trans (coord_total w i)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (pos i)) (Nat.le_add_left _ _))
  rwa [antisym le (least G hv st)]

/-- Checked differences, including the zero case, determine the same
    endpoint as any cold legal stabilization. -/
theorem deletion_iff {p b x q u : Vec n} (cost : Prices G p)
    (safe : Covers G zero b) (pos : ∀ i, 0 < b i)
    (old : Solves G (plus x q) u) (r : Vec n) :
    r = floorVec u (cold G p x) ↔
    below r u ∧ Upper G x (floorVec u r) ∧
      repair G x (floorVec u r) b = floorVec u r := by
  have h := cold_solves G cost x
  have le : below (cold G p x) u := by
    apply least G h
    intro i
    have a := old.2 i
    unfold plus at a
    omega
  rw [← certificate_iff G cost safe pos]
  constructor
  · intro eq
    subst r
    refine ⟨fun i => Nat.sub_le _ _, ?_⟩
    have e : floorVec u (floorVec u (cold G p x)) = cold G p x := by
      funext i
      have a := le i
      simp only [floorVec]
      omega
    rw [e]
    exact h
  · rintro ⟨bound, ok⟩
    rw [← (abelian G ok h).1]
    funext i
    have a := bound i
    simp only [floorVec]
    omega

/- Two nonsinks, one edge in each direction and one exit per site. -/
def twin : Net 2 where
  d := fun _ => 2
  edge := fun i j => if i = j then 0 else 1
  pos := by intro i; decide
  row := by rw [Fin.forall_fin_two]; decide

def pair (a b : Nat) : Vec 2 := fun i => if i = 0 then a else b

theorem twin_prices : Prices twin (pair 1 1) := by
  unfold Prices
  rw [Fin.forall_fin_two]
  decide

theorem twin_script : Covers twin zero (pair 1 1) := by
  unfold Covers
  rw [Fin.forall_fin_two]
  decide

private theorem twin_eval (x y u : Vec 2)
    (a : cold twin (pair 1 1) x 0 = u 0) (b : cold twin (pair 1 1) x 1 = u 1)
    (c : pile twin x u 0 = y 0) (d : pile twin x u 1 = y 1) :
    Solves twin x u ∧ pile twin x u = y := by
  have e : cold twin (pair 1 1) x = u := funext (Fin.forall_fin_two.mpr ⟨a,b⟩)
  exact ⟨e ▸ cold_solves twin twin_prices x, funext (Fin.forall_fin_two.mpr ⟨c,d⟩)⟩

/-- With x=(1,1), removing one chip from the old input (2,1) makes
    zero rollback look feasible. It passes both endpoint inequalities. -/
theorem ghost :
    (Solves twin (pair 2 1) (pair 1 1) ∧ pile twin (pair 2 1) (pair 1 1) = pair 1 0) ∧
    (Solves twin (pair 1 1) zero ∧ pile twin (pair 1 1) zero = pair 1 1) ∧
    Funded twin (pair 1 1) (pair 1 1) ∧ Upper twin (pair 1 1) (pair 1 1) ∧
    pile twin (pair 1 1) (pair 1 1) = zero ∧ ¬Solves twin (pair 1 1) (pair 1 1) := by
  have cold0 : Solves twin (pair 1 1) zero ∧ pile twin (pair 1 1) zero = pair 1 1 :=
    twin_eval _ _ _ (by decide) (by decide) (by decide) (by decide)
  refine ⟨twin_eval _ _ _ (by decide) (by decide) (by decide) (by decide), cold0, ?_, ?_, ?_, ?_⟩
  · unfold Funded; rw [Fin.forall_fin_two]; decide
  · unfold Upper; rw [Fin.forall_fin_two]; decide
  · funext i; revert i; rw [Fin.forall_fin_two]; decide
  · intro h
    have eq := congrFun (abelian twin cold0.1 h).1 0
    exact (by decide : zero (n := 2) 0 ≠ pair 1 1 0) eq

/-- No decoder given just (old stable pile, removed packet) can
    always return the new stable pile, even on this fixed graph. -/
theorem pile_only_impossible :
    ¬∃ f : Vec 2 → Vec 2 → Vec 2, ∀ x q u v,
      Solves twin (plus x q) u → Solves twin x v →
      f (pile twin (plus x q) u) q = pile twin x v := by
  rintro ⟨f, h⟩
  have a : Solves twin (pair 1 0) zero ∧ pile twin (pair 1 0) zero = pair 1 0 :=
    twin_eval _ _ _ (by decide) (by decide) (by decide) (by decide)
  have b : Solves twin zero zero ∧ pile twin zero zero = zero :=
    twin_eval _ _ _ (by decide) (by decide) (by decide) (by decide)
  have A := ghost.1
  have B := ghost.2.1
  have ea : plus (pair 1 1) (pair 1 0) = pair 2 1 := by
    funext i; revert i; rw [Fin.forall_fin_two]; decide
  have eb : plus zero (pair 1 0) = pair 1 0 := by
    funext i; revert i; rw [Fin.forall_fin_two]; decide
  have s := h (pair 1 1) (pair 1 0) (pair 1 1) zero (ea.symm ▸ A.1) B.1
  have t := h zero (pair 1 0) zero zero (eb.symm ▸ a.1) b.1
  rw [ea, A.2, B.2] at s
  rw [eb, a.2, b.2, s] at t
  exact (by decide : pair 1 1 0 ≠ zero 0) (congrFun t 0)

def phase (x : Vec 2) := (x 0 + 2 * x 1) % 3

private theorem cross (u : Vec 2) :
    incoming twin u 0 = u 1 ∧ incoming twin u 1 = u 0 := by
  change u 0 * 0 + (u 1 * 1 + 0) = u 1 ∧ u 0 * 1 + (u 1 * 0 + 0) = u 0
  simp

/-- The two-port circuit is an exact ternary readout. The separate
    equalities expose both outlet counts, which the phase alone hides. -/
theorem phase_and_flux {x u : Vec 2} {t : Nat} (r : Run twin x zero u t) :
    let y := pile twin x u
    phase y = phase x ∧ y 0 + y 1 + t = x 0 + x 1 ∧
      y 0 + 2 * y 1 + 3 * u 1 = x 0 + 2 * x 1 := by
  have h := physical twin r
  have eq (i : Fin 2) : pile twin x u i + 2 * u i = x i + incoming twin u i :=
    Nat.sub_add_cancel (h i)
  have a := eq 0
  have b := eq 1
  rw [(cross u).1] at a
  rw [(cross u).2] at b
  have len := run_length twin r
  change u 0 + (u 1 + 0) = 0 + t at len
  unfold phase
  dsimp only
  omega

def sealedPair : Net 2 where
  d := fun _ => 1
  edge := twin.edge
  pos := by intro i; decide
  row := by rw [Fin.forall_fin_two]; decide

theorem sealed_failure : (¬∃ p, Prices sealedPair p) ∧
    (¬∃ u, Upper sealedPair (pair 1 0) u) := by
  constructor
  · rintro ⟨p,h⟩
    have a := h 0
    have b := h 1
    change 0 * p 0 + (1 * p 1 + 0) + 1 ≤ 1 * p 0 at a
    change 1 * p 0 + (0 * p 1 + 0) + 1 ≤ 1 * p 1 at b
    omega
  · rintro ⟨u,h⟩
    have a : 1 + incoming twin u 0 < 1 * (u 0 + 1) := h 0
    have b : 0 + incoming twin u 1 < 1 * (u 1 + 1) := h 1
    rw [(cross u).1] at a
    rw [(cross u).2] at b
    omega

end Avalanche

#print axioms Avalanche.physical
#print axioms Avalanche.run_length
#print axioms Avalanche.least_action
#print axioms Avalanche.abelian
#print axioms Avalanche.work_bound
#print axioms Avalanche.cold_solves
#print axioms Avalanche.full_iff
#print axioms Avalanche.shock
#print axioms Avalanche.sharp_envelope
#print axioms Avalanche.funded_floor
#print axioms Avalanche.repair_exact
#print axioms Avalanche.certificate_iff
#print axioms Avalanche.deletion_iff
#print axioms Avalanche.twin_prices
#print axioms Avalanche.twin_script
#print axioms Avalanche.ghost
#print axioms Avalanche.pile_only_impossible
#print axioms Avalanche.phase_and_flux
#print axioms Avalanche.sealed_failure
