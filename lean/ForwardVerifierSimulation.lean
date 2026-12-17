import Init

/- M17. Natural masses represent rational joint weights after common scaling.
   Lists are explicit finite panels. Repeated rows add mass. -/
namespace M17

variable {X O B M R A : Type}

/-- No support or finiteness restriction. A default is needed off the image. -/
theorem factors_iff [Nonempty B] (f : X → O) (b : X → B) :
    (∃ h : O → B, b = h ∘ f) ↔ ∀ x y, f x = f y → b x = b y := by
  classical
  constructor
  · rintro ⟨h, rfl⟩ x y e
    exact congrArg h e
  · intro H
    let h := fun o => if e : ∃ x, f x = o then b (Classical.choose e)
                        else Classical.choice (inferInstance : Nonempty B)
    refine ⟨h, ?_⟩
    funext x
    have e : ∃ y, f y = f x := ⟨x, rfl⟩
    simp only [Function.comp_apply, h, dite_eq_left e]
    exact H _ _ (Classical.choose_spec e).symm

/-- A message may be computed from restricted tape t. The decoder gets f for free. -/
theorem sketch_iff [Nonempty B] (f : X → O) (t : X → R) (b : X → B) (code : R → M) :
    (∃ d : O × M → B, ∀ x, d (f x, code (t x)) = b x) ↔
    ∀ x y, f x = f y → b x ≠ b y → code (t x) ≠ code (t y) := by
  have fac := factors_iff (fun x => (f x, code (t x))) b
  constructor
  · rintro ⟨d, h⟩ x y ef eb em
    apply eb
    rw [← h x, ← h y, ef, em]
  · intro separate
    have fiber : ∀ x y, (f x, code (t x)) = (f y, code (t y)) → b x = b y := by
      intro x y e
      by_cases hb : b x = b y
      · exact hb
      · exact (separate x y (congrArg Prod.fst e) hb (congrArg Prod.snd e)).elim
    obtain ⟨d, hd⟩ := fac.mpr fiber
    exact ⟨d, fun x => (congrFun hd x).symm⟩

/-- The common action must belong to the surviving list. -/
def Best (as : List A) (v : A → Nat) (a : A) : Prop :=
  a ∈ as ∧ ∀ b ∈ as, v b ≤ v a

def value (rs : List R) (g : R → Nat) : Nat :=
  (rs.map g).sum

theorem best_exists (as : List A) (ne : as ≠ []) (v : A → Nat) :
    ∃ a, Best as v a := by
  induction as with
  | nil => exact (ne rfl).elim
  | cons a t ih =>
    by_cases ht : t = []
    · subst t
      exact ⟨a, by simp [Best]⟩
    obtain ⟨b, mb, hb⟩ := ih ht
    by_cases h : v b ≤ v a
    · refine ⟨a, List.mem_cons_self, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with e | e
      · exact e ▸ Nat.le_refl _
      · exact Nat.le_trans (hb c e) h
    · refine ⟨b, List.mem_cons_of_mem _ mb, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with e | e
      · subst c
        omega
      · exact hb c e

theorem sum_order (rs : List R) (g h : R → Nat) (le : ∀ r ∈ rs, g r ≤ h r) :
    value rs g ≤ value rs h ∧
    (value rs g = value rs h ↔ ∀ r ∈ rs, g r = h r) := by
  induction rs with
  | nil => simp [value]
  | cons r t ih =>
    have hr := le r List.mem_cons_self
    obtain ⟨ht, eq⟩ := ih (fun i hi => le i (List.mem_cons_of_mem _ hi))
    change g r + value t g ≤ h r + value t h ∧
      (g r + value t g = h r + value t h ↔ _)
    rw [List.forall_mem_cons, ← eq]
    omega

def pooled (rs : List R) (w : R → A → Nat) (a : A) := value rs (fun r => w r a)
def fine (rs : List R) (w : R → A → Nat) (p : R → A) := value rs (fun r => w r (p r))

def Common (rs : List R) (w : R → A → Nat) (as : List A) : Prop :=
  ∃ a, a ∈ as ∧ ∀ r ∈ rs, Best as (w r) a

/-- Finite Bayes values. The hypotheses only certify maxima and allow arbitrary ties. -/
theorem bayes_iff (rs : List R) (w : R → A → Nat) (as : List A)
    (a : A) (p : R → A) (ha : Best as (pooled rs w) a)
    (hp : ∀ r ∈ rs, Best as (w r) (p r)) :
    pooled rs w a ≤ fine rs w p ∧
    (pooled rs w a = fine rs w p ↔ Common rs w as) := by
  obtain ⟨le, eq⟩ := sum_order rs (fun r => w r a) (fun r => w r (p r))
    (fun r h => (hp r h).2 a ha.1)
  refine ⟨le, ?_, ?_⟩
  · intro he
    refine ⟨a, ha.1, ?_⟩
    intro r hr
    refine ⟨ha.1, fun b hb => ?_⟩
    exact Nat.le_trans ((hp r hr).2 b hb) (Nat.le_of_eq (eq.mp he r hr).symm)
  · rintro ⟨b, mb, hb⟩
    have rev := (sum_order rs (fun r => w r (p r)) (fun r => w r b)
      (fun r hr => (hb r hr).2 _ (hp r hr).1)).1
    exact Nat.le_antisymm le (Nat.le_trans rev (ha.2 b mb))

/-- Both values are attained for any nonempty action list. -/
theorem bayes_attained (rs : List R) (w : R → A → Nat) (as : List A) (ne : as ≠ []) :
    ∃ a p, Best as (pooled rs w) a ∧ (∀ r, Best as (w r) (p r)) ∧
      pooled rs w a ≤ fine rs w p ∧ (pooled rs w a = fine rs w p ↔ Common rs w as) := by
  obtain ⟨a, ha⟩ := best_exists as ne (pooled rs w)
  have pick := fun r => best_exists as ne (w r)
  let p := fun r => Classical.choose (pick r)
  have hp : ∀ r, Best as (w r) (p r) := fun r => Classical.choose_spec (pick r)
  exact ⟨a, p, ha, hp, bayes_iff rs w as a p ha (fun r _ => hp r)⟩

/- Each row is a fine observation. obs names its coarser code cell.
   Live classes are removed by restricting columns, without changing any surviving mass. -/
def Conflict (w : R → A → Nat) (r s : R) : Prop :=
  ∃ a b, w r a < w r b ∧ w s b < w s a

def Stable (rs : List R) (w : R → A → Nat) (obs : R → O) : Prop :=
  ∀ as : List A, as ≠ [] → ∃ d : O → A, ∀ r ∈ rs, Best as (w r) (d (obs r))

/-- A pooled maximum cannot lose strictly anywhere in a cell without a reversal. -/
theorem pooled_wins (rs : List R) (w : R → A → Nat) (as : List A) (a : A)
    (ha : Best as (pooled rs w) a)
    (ok : ∀ r ∈ rs, ∀ s ∈ rs, ¬ Conflict w r s) :
    ∀ r ∈ rs, Best as (w r) a := by
  intro r hr
  refine ⟨ha.1, ?_⟩
  intro b hb
  by_cases h : w r b ≤ w r a
  · exact h
  have lt : w r a < w r b := Nat.lt_of_not_ge h
  have dom : ∀ s ∈ rs, w s a ≤ w s b := by
    intro s hs
    exact Nat.le_of_not_gt (fun rev => ok r hr s hs ⟨a, b, lt, rev⟩)
  obtain ⟨le, eq⟩ := sum_order rs (fun s => w s a) (fun s => w s b) dom
  exact (h (Nat.le_of_eq (eq.mp (Nat.le_antisymm le (ha.2 b hb)) r hr).symm)).elim

/-- Exact all-deletions test. Only two surviving actions are needed to witness failure. -/
theorem stable_iff (rs : List R) (w : R → A → Nat) (obs : R → O) :
    Stable rs w obs ↔ ∀ r ∈ rs, ∀ s ∈ rs, obs r = obs s → ¬ Conflict w r s := by
  classical
  constructor
  · rintro h r hr s hs e ⟨a, b, lt, gt⟩
    obtain ⟨d, hd⟩ := h [a, b] (by simp)
    have u := hd r hr
    have v := hd s hs
    rw [← e] at v
    have cases' : d (obs r) = a ∨ d (obs r) = b := by simpa using u.1
    rcases cases' with ea | eb
    · rw [ea] at u
      exact (Nat.not_le_of_lt lt) (u.2 b (by simp))
    · rw [eb] at v
      exact (Nat.not_le_of_lt gt) (v.2 a (by simp))
  · intro ok as ne
    let cell := fun o => rs.filter (fun r => decide (obs r = o))
    have mem : ∀ o r, r ∈ cell o ↔ r ∈ rs ∧ obs r = o := by simp [cell]
    let pick := fun o => best_exists as ne (pooled (cell o) w)
    let d := fun o => Classical.choose (pick o)
    refine ⟨d, fun r hr => ?_⟩
    apply pooled_wins (cell (obs r)) w as (d (obs r)) (Classical.choose_spec (pick (obs r)))
    · intro i hi j hj
      obtain ⟨i1, i2⟩ := (mem _ _).mp hi
      obtain ⟨j1, j2⟩ := (mem _ _).mp hj
      exact ok i i1 j j1 (i2.trans j2.symm)
    · exact (mem _ _).mpr ⟨hr, rfl⟩

/-- Tape-only encoders, with possibly shared tape symbols across baseline fibers. -/
theorem deletion_coloring (rs : List R) (w : R → A → Nat) (f : R → O)
    (t : R → X) (code : X → M) :
    Stable rs w (fun r => (f r, code (t r))) ↔
    ∀ r ∈ rs, ∀ s ∈ rs, f r = f s → Conflict w r s → code (t r) ≠ code (t s) := by
  rw [stable_iff]
  constructor
  · intro h r hr s hs e hc eq
    exact h r hr s hs (Prod.ext e eq) hc
  · intro h r hr s hs e hc
    exact h r hr s hs (congrArg Prod.fst e) hc (congrArg Prod.snd e)

/-- When the encoder sees the entire fine observation x, the least alphabet
    is the largest number of distinct scores on a single baseline fiber.
    The list bound avoids a finiteness assumption on the ambient types. -/
theorem adaptive_budget [Nonempty B] (f : X → O) (b : X → B) (m : Nat) :
    (∃ enc : X → Fin m, ∃ d : O → Fin m → B, ∀ x, d (f x) (enc x) = b x) ↔
    ∀ o : O, ∃ xs : List B, xs.length ≤ m ∧ ∀ x, f x = o → b x ∈ xs := by
  classical
  constructor
  · rintro ⟨enc, d, h⟩ o
    refine ⟨List.ofFn (d o), by simp, ?_⟩
    intro x ex
    exact List.mem_ofFn.mpr ⟨enc x, ex ▸ h x⟩
  · intro cover
    let xs := fun o => Classical.choose (cover o)
    have spec : ∀ o, (xs o).length ≤ m ∧ ∀ x, f x = o → b x ∈ xs o :=
      fun o => Classical.choose_spec (cover o)
    have lt : ∀ x, (xs (f x)).idxOf (b x) < (xs (f x)).length :=
      fun x => List.idxOf_lt_length_iff.mpr ((spec _).2 x rfl)
    let enc : X → Fin m := fun x =>
      ⟨(xs (f x)).idxOf (b x), Nat.lt_of_lt_of_le (lt x) (spec _).1⟩
    let d := fun o (i : Fin m) => if h : i.val < (xs o).length then (xs o)[i.val]
                                  else Classical.choice (inferInstance : Nonempty B)
    refine ⟨enc, d, fun x => ?_⟩
    simp only [d, enc, dite_eq_left (lt x)]
    exact List.getElem_idxOf (lt x)

/- Baseline names two distinct tape symbols. The score selects the endpoint.
   Even a binary score can require an injective embedding-blind encoder. -/
abbrev PairOf (T : Type) := {e : T × T // e.1 ≠ e.2}
def endpoint (x : PairOf R × Bool) := if x.2 then x.1.val.2 else x.1.val.1

theorem blind_binary_iff (code : R → M) :
    (∃ d : PairOf R × M → Bool, ∀ x : PairOf R × Bool,
      d (x.1, code (endpoint x)) = x.2) ↔
    ∀ u v, code u = code v → u = v := by
  rw [sketch_iff (fun x : PairOf R × Bool => x.1) endpoint Prod.snd code]
  constructor
  · intro h u v e
    by_cases ne : u = v
    · exact ne
    let p : PairOf R := ⟨(u, v), ne⟩
    exact (h (p, false) (p, true) rfl (show false ≠ true by decide) e).elim
  · rintro inj ⟨p, i⟩ ⟨q, j⟩ eq ne h
    change p = q at eq
    subst q
    have same := inj _ _ h
    have diff := p.property
    cases i <;> cases j <;> simp [endpoint] at ne same <;> grind

theorem three_symbols_needed (code : Fin 3 → Bool) :
    ¬ (∃ d : PairOf (Fin 3) × Bool → Bool, ∀ x : PairOf (Fin 3) × Bool,
      d (x.1, code (endpoint x)) = x.2) := by
  intro h
  have inj := (blind_binary_iff code).mp h
  have a := inj 0 1
  have b := inj 0 2
  have c := inj 1 2
  cases e : code 0 <;> cases f : code 1 <;> cases g : code 2 <;>
    simp [e, f, g] at a b c

/- The conflict graph can be arbitrary even in a single baseline cell.
   Edge j owns two columns. Nonendpoints tie in that block.
   All blocks contribute the same total to each row. -/
section Realization
variable {n : Nat} [DecidableEq R]

def block (edge : Fin n → R × R) (r : R) (a : Fin n × Bool) : Nat :=
  3 * a.1.val +
  if r = (edge a.1).1 then (if a.2 then 2 else 0)
  else if r = (edge a.1).2 then (if a.2 then 0 else 2)
  else 1

private theorem bounds (edge : Fin n → R × R) (r : R) (a : Fin n × Bool) :
    3 * a.1.val ≤ block edge r a ∧ block edge r a ≤ 3 * a.1.val + 2 := by
  unfold block
  split <;> split <;> first | omega | split <;> omega

theorem block_total (edge : Fin n → R × R) (r : R) (j : Fin n) :
    block edge r (j, false) + block edge r (j, true) = 6 * j.val + 2 := by
  simp only [block, Bool.false_eq_true, ite_false, ite_true]
  split <;> first | omega | split <;> omega

theorem graph_realization (edge : Fin n → R × R)
    (simple : ∀ j, (edge j).1 ≠ (edge j).2) (r s : R) :
    Conflict (block edge) r s ↔ ∃ j, edge j = (r, s) ∨ edge j = (s, r) := by
  constructor
  · rintro ⟨⟨i, u⟩, ⟨j, v⟩, h, k⟩
    have e : i = j := by
      have h1 := bounds edge r (i, u)
      have h2 := bounds edge r (j, v)
      have h3 := bounds edge s (i, u)
      have h4 := bounds edge s (j, v)
      apply Fin.ext
      simp only at h1 h2 h3 h4
      omega
    subst j
    refine ⟨i, ?_⟩
    cases u <;> cases v <;>
      simp only [block, Bool.false_eq_true, ite_false, ite_true] at h k <;>
      simp only [Prod.ext_iff] <;> grind
  · rintro ⟨i, e | e⟩
    · have ne := simple i
      rw [e] at ne
      refine ⟨(i, false), (i, true), ?_⟩
      simp [block, e, Ne.symm ne]
    · have ne := simple i
      rw [e] at ne
      refine ⟨(i, true), (i, false), ?_⟩
      simp [block, e, Ne.symm ne]

end Realization

/- First witness. Two ReLUs, one skip, one scalar output.
   The cosine against the z axis is recorded in units of 1/15. -/
abbrev Point := Int × Int × Int

def pt (i : Fin 4) : Point :=
  match i.val with
  | 0 => (-1, 0, 1)
  | 1 => (0, 1, 0)
  | 2 => (0, -1, 0)
  | _ => (1, 0, -1)

def pre (v : Point) (sign : Int) := 2 * v.1 + sign * v.2.1 + v.2.2
def emb (i : Fin 4) := (pt i).2.2 + max 0 (pre (pt i) 1) + max 0 (pre (pt i) (-1))
def gate (i : Fin 4) (sign : Int) : Int := if 0 < pre (pt i) sign then 1 else 0
def active (i : Fin 4) := gate i 1 + gate i (-1)

def pull (i : Fin 4) : Point :=
  (2 * active i, gate i 1 - gate i (-1), 1 + active i)

def normSq (g : Point) := g.1*g.1 + g.2.1*g.2.1 + g.2.2*g.2.2
def norm (i : Fin 4) := 1 + 2 * active i
def cosine15 (i : Fin 4) := 15 * (pull i).2.2 / norm i
def lookup15 (k : Int) : Int := if k = 0 then 15 else if k = 1 then 10 else 9

theorem two_gate_network : ∀ i : Fin 4,
    pre (pt i) 1 ≠ 0 ∧ pre (pt i) (-1) ≠ 0 ∧ emb i = 1 ∧
    0 ≤ active i ∧ active i ≤ 2 ∧ 0 < norm i ∧ normSq (pull i) = norm i * norm i ∧
    cosine15 i * norm i = 15 * (pull i).2.2 ∧ cosine15 i = lookup15 (active i) := by
  decide

theorem score_collision (h : Int → Int) :
    emb 0 = emb 1 ∧ cosine15 0 ≠ cosine15 1 ∧ ¬ (∀ i, h (emb i) = cosine15 i) := by
  refine ⟨by decide, by decide, ?_⟩
  intro H
  have e := (H 0).symm.trans ((congrArg h (show emb 0 = emb 1 by decide)).trans (H 1))
  exact (by decide : cosine15 0 ≠ cosine15 1) e

/-- Any rational affine fit would clear to this form with a nonzero scale. -/
theorem no_affine (a b c scale : Int) (nz : scale ≠ 0) :
    ¬ ∀ i, a + b * gate i 1 + c * gate i (-1) = scale * cosine15 i := by
  intro h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  change a + b * 0 + c * 0 = scale * 15 at h0
  change a + b * 1 + c * 0 = scale * 10 at h1
  change a + b * 0 + c * 1 = scale * 10 at h2
  change a + b * 1 + c * 1 = scale * 9 at h3
  omega

theorem one_gate_affine (g : Bool → Int) (x : Bool) :
    g x = g false + (g true - g false) * (if x then 1 else 0) := by
  cases x <;> simp <;> omega

theorem binary_insufficient (code : Fin 4 → Bool) (d : Int × Bool → Int) :
    ¬ (∀ i, d (emb i, code i) = cosine15 i) := by
  intro h
  have h0 : d (1, code 0) = 15 := h 0
  have h1 : d (1, code 1) = 10 := h 1
  have h3 : d (1, code 3) = 9 := h 3
  cases e : code 0 <;> cases f : code 1 <;> cases g : code 3 <;>
    simp only [e, f, g] at h0 h1 h3 <;> omega

/- Counts by activation count 0,1,2. The two inputs with one gate share one fine row.
   Labels are columns 0,1,2. No renormalization per row upon deletion. -/
abbrev C := Fin 3
def all3 : List C := [0, 1, 2]
def counts (k c : C) : Nat :=
  if c = 0 then 2 else if (k = 1) ↔ (c = 2) then 1 else 0
def same (_ : C) := ()
def oddBit (k : C) := decide (k = 1)
def subPick (k : C) : C := if k = 1 then 2 else 1

theorem unchanged_winner :
    Best all3 (pooled all3 counts) 0 ∧
    (∀ k : C, Best all3 (counts k) 0) ∧
    pooled all3 counts 0 = 6 ∧ fine all3 counts (fun _ => 0) = 6 ∧
    counts 0 1 ≠ counts 1 1 := by
  unfold Best
  decide

theorem deletion_gap :
    Best [1, 2] (pooled all3 counts) 1 ∧ (∀ k : C, Best [1, 2] (counts k) (subPick k)) ∧
    pooled all3 counts 1 = 2 ∧ fine all3 counts subPick = 3 ∧
    pooled [0, 1] counts 1 = 1 ∧ pooled [0, 1] counts 2 = 1 ∧
    fine [0, 1] counts subPick = 2 := by
  unfold Best
  decide

theorem exact_deletion_bit : ¬ Stable all3 counts same ∧ Stable all3 counts oddBit := by
  constructor
  · intro h
    exact (stable_iff _ _ _).mp h 0 (by decide) 1 (by decide) rfl
      ⟨2, 1, by decide, by decide⟩
  · apply (stable_iff _ _ _).mpr
    unfold Conflict
    decide

/-- A reversal hidden by a common winner needs a third label and distinct rows. -/
theorem minimal_hidden_reversal (w : R → A → Nat) (as : List A)
    (r s : R) (a b c : A) (ma : a ∈ as) (mb : b ∈ as)
    (u : Best as (w r) c) (v : Best as (w s) c)
    (lt : w r a < w r b) (gt : w s b < w s a) :
    r ≠ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hu := u.2 b mb
  have hv := v.2 a ma
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst_vars <;> omega

/- Matched evaluation. Each frozen output has a diagonal signed fold.
   Reverse forms two gradients. The forward bank compiles coefficients once. -/
def reverseDot (is : List X) (w t s : X → Int) :=
  (is.map fun i => (w i * s i) * (w i * t i)).sum

def compiled (w t : X → Int) (i : X) := w i * w i * t i
def forwardDot (is : List X) (u s : X → Int) :=
  (is.map fun i => u i * s i).sum

theorem weighted_simulation (is : List X) (w t s : X → Int) :
    reverseDot is w t s = forwardDot is (compiled w t) s := by
  unfold reverseDot forwardDot compiled
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  ac_rfl

theorem signed_norm (is : List X) (w s : X → Int)
    (unit : ∀ i ∈ is, s i * s i = 1) :
    reverseDot is w s s = (is.map fun i => w i * w i).sum := by
  rw [weighted_simulation]
  unfold forwardDot compiled
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [Int.mul_assoc (w i * w i), unit i hi, Int.mul_one]

def sign (b : Bool) : Int := if b then -1 else 1
def sig (x y z : Bool) (i : C) := if i = 0 then sign x else if i = 1 then sign y else sign z
def weights (j : Bool) := fun i : C => if i = 0 then (2 : Int) else if i = 1 then 1 else sign j
def refSign (j : Bool) := fun _ : C => sign j
def probe (j : Bool) := fun i : C => (if i = 0 then (4 : Int) else 1) * sign j
def score (j : Bool) (s : C → Int) := reverseDot all3 (weights j) (refSign j) s
def wins (a b : Int) := decide (a < b)

/-- Both reverse rows equal the supervised integer forward rows, for every trace. -/
theorem matched_panel : ∀ x y z j : Bool,
    let s := sig x y z
    reverseDot all3 (weights j) s s = 6 ∧
    reverseDot all3 (weights j) (refSign j) (refSign j) = 6 ∧
    score j s = forwardDot all3 (probe j) s ∧
    wins (score false s) (score true s) = x := by
  decide

def foldedLogits (x y z : Int) : Int × Int :=
  let common := 2 * (max x 0 + max (-x) 0) + (max y 0 + max (-y) 0)
  let tail := max z 0 + max (-z) 0
  (common + tail, common - tail + 4)

theorem folded_collision :
    foldedLogits 2 2 3 = (9, 7) ∧ foldedLogits (-2) 2 3 = (9, 7) ∧
    (score false (sig false false false), score true (sig false false false)) = (6, -6) ∧
    (score false (sig true false false), score true (sig true false false)) = (-2, 2) := by
  decide

/-- For x = (-2, 2, 3) the logit and unit-weight rules both miss. -/
theorem control_miss :
    let s := sig true false false
    wins (2 * 2 + 2 + 3) (2 * 2 + 2 - 3 + 4) = false ∧
    wins (forwardDot all3 (refSign false) s) (forwardDot all3 (refSign true) s) = false ∧
    wins (score false s) (score true s) = true := by
  decide

/-- Survivor-local compilation commutes with filtering a canonical ID list. -/
theorem survivor_bytes (ids : List X) (pack : X → B) (keep : X → Bool) :
    ((ids.map (fun i => (i, pack i))).filter (fun row => keep row.1)) =
      (ids.filter keep).map (fun i => (i, pack i)) := by
  induction ids with
  | nil => rfl
  | cons i t ih => cases h : keep i <;> simp [h, ih]

end M17

#print axioms M17.factors_iff
#print axioms M17.sketch_iff
#print axioms M17.best_exists
#print axioms M17.sum_order
#print axioms M17.bayes_iff
#print axioms M17.bayes_attained
#print axioms M17.pooled_wins
#print axioms M17.stable_iff
#print axioms M17.deletion_coloring
#print axioms M17.adaptive_budget
#print axioms M17.blind_binary_iff
#print axioms M17.three_symbols_needed
#print axioms M17.block_total
#print axioms M17.graph_realization
#print axioms M17.two_gate_network
#print axioms M17.score_collision
#print axioms M17.no_affine
#print axioms M17.one_gate_affine
#print axioms M17.binary_insufficient
#print axioms M17.unchanged_winner
#print axioms M17.deletion_gap
#print axioms M17.exact_deletion_bit
#print axioms M17.minimal_hidden_reversal
#print axioms M17.weighted_simulation
#print axioms M17.signed_norm
#print axioms M17.matched_panel
#print axioms M17.folded_collision
#print axioms M17.control_miss
#print axioms M17.survivor_bytes
