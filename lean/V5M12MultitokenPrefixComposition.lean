import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
V5-M12. A prefix certificate for a shadow KV decoder.
Blocks are in execution order. The only persisted writes are frozen writes
at the actual emitted token. The edited computation may read that whole cache.
-/
set_option autoImplicit false
noncomputable section
namespace Jubilee.V5.M12
open Finset Real

variable {V X : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable [NormedAddCommGroup X]

/-- One team at a block, including its residual projection. The list of
    writes may itself depend on the current edited state. -/
structure Block (X : Type) where
  core : X → X
  writes : X → List X
  project : X → X
  gain : ℝ
  cap : ℝ

def inject (b : Block X) (y : X) : X := ((b.writes y).map b.project).sum

def Fits (b : Block X) (H : ℕ) (δ ρ : ℝ) : Prop :=
  0 ≤ b.gain ∧ b.gain ≤ ρ ∧ b.cap ≤ δ ∧
  (∀ x y, ‖b.core y - b.core x‖ ≤ b.gain * ‖y - x‖) ∧
  (∀ y, (b.writes y).length ≤ H ∧ ∀ v ∈ b.writes y, ‖b.project v‖ ≤ b.cap)

/-- Charge only the realized number and post-projection radius of writes. -/
theorem projected_step (b : Block X) (H : ℕ) (δ ρ : ℝ) (hb : Fits b H δ ρ)
    (x y : X) :
    ‖b.core y + inject b y - b.core x‖ ≤
      b.gain * ‖y - x‖ + ((b.writes y).length : ℝ) * b.cap := by
  have bound (vs : List X) (hc : ∀ v ∈ vs, ‖b.project v‖ ≤ b.cap) :
      ‖(vs.map b.project).sum‖ ≤ (vs.length : ℝ) * b.cap := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h := ih (fun u hu => hc u (List.mem_cons_of_mem _ hu))
      linarith [norm_add_le (b.project v) (vs.map b.project).sum, hc v List.mem_cons_self]
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans
    (add_le_add (hb.2.2.2.1 x y) (bound _ (hb.2.2.2.2 y).2))

def plain : List (Block X) → X → X
  | [], x => x
  | b :: bs, x => plain bs (b.core x)

def edited : List (Block X) → X → X
  | [], y => y
  | b :: bs, y => edited bs (b.core y + inject b y)

def amp (bs : List (Block X)) : ℝ := (bs.map Block.gain).prod

/-- Each charge is transported through precisely the remaining blocks. -/
def cost : List (Block X) → X → ℝ
  | [], _ => 0
  | b :: bs, y => ((b.writes y).length : ℝ) * b.cap * amp bs +
      cost bs (b.core y + inject b y)

def geom (ρ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ρ * geom ρ n + 1

theorem suffix_sandwich (bs : List (Block X)) (H : ℕ) (δ ρ : ℝ)
    (hd : 0 ≤ δ) (hr : 0 ≤ ρ) (hf : ∀ b ∈ bs, Fits b H δ ρ) (x y : X) :
    0 ≤ amp bs ∧ ‖edited bs y - plain bs x‖ ≤ ‖y - x‖ * amp bs + cost bs y ∧
    ∀ r : ℝ, 0 ≤ r → r * amp bs + cost bs y ≤
      r * ρ ^ bs.length + H * δ * geom ρ bs.length := by
  induction bs generalizing x y with
  | nil => simp [amp, plain, edited, cost, geom]
  | cons b bs ih =>
    have hb := hf b List.mem_cons_self
    let z := b.core y + inject b y
    obtain ⟨ha, he, hu⟩ := ih (fun c hc => hf c (List.mem_cons_of_mem _ hc)) (b.core x) z
    have mult : amp (b :: bs) = b.gain * amp bs := by simp [amp]
    rw [mult, plain, edited, cost]
    refine ⟨mul_nonneg hb.1 ha, ?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_right (projected_step b H δ ρ hb x y) ha
      unfold z at he
      linarith
    · intro r hr0
      have hl : ((b.writes y).length : ℝ) ≤ H := by exact_mod_cast (hb.2.2.2.2 y).1
      have hc := (mul_le_mul_of_nonneg_left hb.2.2.1
        (Nat.cast_nonneg (α := ℝ) (b.writes y).length)).trans
        (mul_le_mul_of_nonneg_right hl hd)
      have h := mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hb.2.1 hr0) hc) ha
      have u := hu (r * ρ + H * δ) (by positivity)
      have g (n : ℕ) : ρ ^ n + geom ρ n = geom ρ (n + 1) := by
        induction n with
        | zero => simp [geom]
        | succ n h =>
          rw [pow_succ, show geom ρ (n + 2) = ρ * geom ρ (n + 1) + 1 from rfl]
          have h' : geom ρ (n + 1) = ρ * geom ρ n + 1 := rfl
          have u := congrArg (fun v : ℝ => ρ * v) h
          linarith
      rw [List.length_cons, pow_succ, ← g]
      unfold z at u
      linarith

/-! Lemma C++ on one nonempty union. The raw vector can also move outside
    the union. Such coordinates are discarded before serving. -/
def mass (s : Finset V) (z : V → ℝ) : ℝ := ∑ i ∈ s, exp (z i)
def prob (z : V → ℝ) (i : V) : ℝ := exp (z i) / mass univ z
def offset (s : Finset V) (z w : V → ℝ) : ℝ := log (mass s z / mass s w)
def lock (s : Finset V) (z w : V → ℝ) (i : V) : ℝ :=
  if i ∈ s then w i + offset s z w else z i

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem massPos (s : Finset V) (hs : s.Nonempty) (z : V → ℝ) :
    0 < mass s z := sum_pos (fun _ _ => exp_pos _) hs

omit [Nonempty V] in
theorem lock_balance (s : Finset V) (hs : s.Nonempty) (z w : V → ℝ) :
    mass s (lock s z w) = mass s z ∧ mass univ (lock s z w) = mass univ z ∧
    ∀ i ∉ s, prob (lock s z w) i = prob z i := by
  have h : mass s (lock s z w) = mass s z := by
    calc
      _ = mass s w * (mass s z / mass s w) := by
        unfold mass
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [lock, ite_eq_left hi, exp_add, offset, exp_log
          (div_pos (massPos s hs z) (massPos s hs w))]
        rfl
      _ = _ := mul_div_cancel₀ _ (massPos s hs w).ne'
  have other : mass sᶜ (lock s z w) = mass sᶜ z :=
    sum_congr rfl fun i hi => by rw [lock, ite_eq_right (mem_compl.mp hi)]
  have total : mass univ (lock s z w) = mass univ z := by
    unfold mass at *
    rw [← sum_add_sum_compl s, h, other, sum_add_sum_compl]
  refine ⟨h, total, fun i hi => ?_⟩
  rw [prob, prob, total, lock, ite_eq_right hi]

/- Normalization traps the common shift between negative extremes. This
    costs ONE oscillation even for an inside/outside pair. -/
omit [Nonempty V] in
theorem locked_oscillation (s : Finset V) (hs : s.Nonempty) (z w : V → ℝ)
    (a b : ℝ) (hw : ∀ i ∈ s, a ≤ w i - z i ∧ w i - z i ≤ b) :
    -b ≤ offset s z w ∧ offset s z w ≤ -a ∧
    ∀ i j, z i - z j - (b - a) ≤ lock s z w i - lock s z w j := by
  have bal := (lock_balance s hs z w).1
  have lo : -b ≤ offset s z w := by
    by_contra! h
    have bad : mass s (lock s z w) < mass s z := by
      refine sum_lt_sum_of_nonempty hs fun i hi => exp_lt_exp.mpr ?_
      rw [lock, ite_eq_left hi]
      linarith [(hw i hi).2]
    exact (ne_of_lt bad) bal
  have hi : offset s z w ≤ -a := by
    by_contra! h
    have bad : mass s z < mass s (lock s z w) := by
      refine sum_lt_sum_of_nonempty hs fun i hi' => exp_lt_exp.mpr ?_
      rw [lock, ite_eq_left hi']
      linarith [(hw i hi').1]
    exact (ne_of_lt bad) bal.symm
  refine ⟨lo, hi, fun i j => ?_⟩
  have box (k : V) : a + offset s z w ≤ lock s z w k - z k ∧
      lock s z w k - z k ≤ b + offset s z w := by
    unfold lock
    split
    · rename_i hk
      constructor <;> linarith [hw k hk]
    · constructor <;> linarith
  linarith [(box i).1, (box j).2]

omit [Nonempty V] in
theorem cast_gap (s : Finset V) (hs : s.Nonempty) (z w stored : V → ℝ)
    (a b ε : ℝ) (hw : ∀ i ∈ s, a ≤ w i - z i ∧ w i - z i ≤ b)
    (err : ∀ i, |stored i - lock s z w i| ≤ ε) (i j : V) :
    z i - z j - (b - a + 2 * ε) ≤ stored i - stored j := by
  linarith [(locked_oscillation s hs z w a b hw).2.2 i j,
    (abs_le.mp (err i)).1, (abs_le.mp (err j)).2]

/- Recover distance to the ideal vector without computing its real entries.
   a and b bracket all stored-minus-raw support offsets. -/
omit [Nonempty V] in
theorem audit_to_error (s : Finset V) (hs : s.Nonempty) (z w stored : V → ℝ)
    (a b τ : ℝ) (hout : ∀ i ∉ s, stored i = z i)
    (hbox : ∀ i ∈ s, a ≤ stored i - w i ∧ stored i - w i ≤ b)
    (hpart : |log (mass s z) - log (mass s stored)| ≤ τ) (i : V) :
    |stored i - lock s z w i| ≤ b - a + τ := by
  have h := locked_oscillation s hs w stored a b hbox
  have ha := h.1
  have hb := h.2.1
  rw [offset, log_div (massPos s hs w).ne' (massPos s hs stored).ne'] at ha hb
  rw [lock]
  split
  · rename_i hi
    rw [offset, log_div (massPos s hs z).ne' (massPos s hs w).ne']
    apply abs_le.mpr
    constructor <;> linarith [hbox i hi, abs_le.mp hpart]
  · rename_i hi
    rw [hout i hi, sub_self, abs_zero]
    linarith [abs_le.mp hpart]

/-! Rows are newest first. X may be a whole bundle of per-layer keys
    or values. The readout and the choice of blocks may read all rows. -/
abbrev KV (V X : Type) := List (V × X × X)

structure Decoder (V X : Type) where
  key : KV V X → V → X
  value : KV V X → V → X
  input : KV V X → X
  layers : KV V X → List (Block X)
  head : KV V X → X → V → ℝ
  support : KV V X → Finset V

variable (D : Decoder V X)
def push (k : KV V X) (i : V) : KV V X := (i, D.key k i, D.value k i) :: k
def base (k : KV V X) := D.head k (plain (D.layers k) (D.input k))
def raw (k : KV V X) := D.head k (edited (D.layers k) (D.input k))
def serve (k : KV V X) := lock (D.support k) (base D k) (raw D k)

def pick (z : V → ℝ) : V := (exists_max_image univ z univ_nonempty).choose
omit [DecidableEq V] in
private theorem maxPick (z : V → ℝ) (i : V) : z i ≤ z (pick z) :=
  (exists_max_image univ z univ_nonempty).choose_spec.2 i (mem_univ _)

/-- The score function sees the cache reached by its own earlier decisions. -/
def decode (f : KV V X → V → ℝ) : ℕ → KV V X → List V × KV V X
  | 0, k => ([], k)
  | n + 1, k =>
    let i := pick (f k)
    let tail := decode f n (push D k i)
    (i :: tail.1, tail.2)

omit [DecidableEq V] [NormedAddCommGroup X] in
theorem shadow_replay (f : KV V X → V → ℝ) (t : ℕ) (k : KV V X) :
    (decode D f t k).2 = (decode D f t k).1.foldl (push D) k ∧
    (decode D f t k).1.length = t := by
  induction t generalizing k with
  | zero => simp [decode]
  | succ t ih =>
    obtain ⟨eq, len⟩ := ih (push D k (pick (f k)))
    simp only [decode, List.foldl_cons, List.length_cons, eq, len, and_self]

/-- β measures a raw *spread* per hidden unit. For a coordinatewise
    Lipschitz constant W take β = 2W. No margin of the edit is assumed. -/
structure Budget where
  L : ℕ
  H : ℕ
  δ : ℝ
  ρ : ℝ
  β : ℝ
  m0 : ℝ
  hd : 0 ≤ δ
  hr : 0 ≤ ρ
  hb : 0 ≤ β
  strict : β * (H * δ * geom ρ L) < m0

structure Ready (p : Budget) (k : KV V X) : Prop where
  length : (D.layers k).length = p.L
  fit : ∀ b ∈ D.layers k, Fits b p.H p.δ p.ρ
  live : (D.support k).Nonempty
  readout : ∀ x y, ∃ a b : ℝ, b - a ≤ p.β * ‖y - x‖ ∧
    ∀ i ∈ D.support k, a ≤ D.head k y i - D.head k x i ∧ D.head k y i - D.head k x i ≤ b
  margin : ∀ j, j ≠ pick (base D k) → p.m0 ≤ base D k (pick (base D k)) - base D k j

def PathOK (p : Budget) : ℕ → KV V X → Prop
  | 0, _ => True
  | n + 1, k => Ready D p k ∧ PathOK p n (push D k (pick (base D k)))

theorem prefix_certificate (p : Budget) (k : KV V X) (ok : Ready D p k) :
    pick (serve D k) = pick (base D k) ∧
    ∀ j, j ≠ pick (base D k) →
      p.m0 - p.β * cost (D.layers k) (D.input k) ≤
        serve D k (pick (base D k)) - serve D k j ∧
      0 < serve D k (pick (base D k)) - serve D k j := by
  obtain ⟨_, he, hu⟩ := suffix_sandwich _ _ _ _ p.hd p.hr ok.fit (D.input k) (D.input k)
  simp only [sub_self, norm_zero, zero_mul, zero_add] at he
  have hc := hu 0 le_rfl
  rw [zero_mul, zero_add, ok.length, zero_mul, zero_add] at hc
  obtain ⟨a, b, hab, hw⟩ := ok.readout (plain (D.layers k) (D.input k))
    (edited (D.layers k) (D.input k))
  have bound := hab.trans (mul_le_mul_of_nonneg_left he p.hb)
  have strict := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc p.hb) p.strict
  have gaps (j : V) (hj : j ≠ pick (base D k)) :
      p.m0 - p.β * cost (D.layers k) (D.input k) ≤
        serve D k (pick (base D k)) - serve D k j ∧
      0 < serve D k (pick (base D k)) - serve D k j := by
    have h := (locked_oscillation _ ok.live (base D k) (raw D k) a b hw).2.2
      (pick (base D k)) j
    unfold serve
    constructor <;> linarith [ok.margin j hj]
  refine ⟨?_, gaps⟩
  by_contra ne
  exact (not_lt_of_ge (maxPick (serve D k) (pick (base D k)))) (sub_pos.mp (gaps _ ne).2)

/-- Equality includes the final cache. Only the unedited path is certified. -/
theorem sparse_greedy_KV (p : Budget) (t : ℕ) (k : KV V X) (ok : PathOK D p t k) :
    decode D (serve D) t k = decode D (base D) t k := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    rw [PathOK] at ok
    simp only [decode, (prefix_certificate D p k ok.1).1, ih _ ok.2]

def StoredOK (p : Budget) (f : KV V X → V → ℝ) (ε : ℝ) : ℕ → KV V X → Prop
  | 0, _ => True
  | n + 1, k =>
    (∀ i, |f k i - serve D k i| ≤ ε) ∧
    p.β * cost (D.layers k) (D.input k) + 2 * ε < p.m0 ∧
    StoredOK p f ε n (push D k (pick (base D k)))

/-- Cast error spends the slack of the actual suffix bill on the base path. -/
theorem stored_greedy_KV (p : Budget) (t : ℕ) (k : KV V X) (ok : PathOK D p t k)
    (f : KV V X → V → ℝ) (ε : ℝ) (err : StoredOK D p f ε t k) :
    decode D f t k = decode D (base D) t k := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih =>
    rw [PathOK] at ok
    rw [StoredOK] at err
    have eq : pick (f k) = pick (base D k) := by
      by_contra hn
      have gap := ((prefix_certificate D p k ok.1).2 _ hn).1
      linarith [err.2.1, (abs_le.mp (err.1 (pick (base D k)))).1,
        (abs_le.mp (err.1 (pick (f k)))).2, maxPick (f k) (pick (base D k))]
    simp only [decode, eq, ih _ ok.2 err.2.2]

/-! A second-step outside token, with arbitrary prefix-dependent unions. -/
def second (f : KV V X → V → ℝ) (k : KV V X) (o : V) : ℝ :=
  ∑ i, prob (f k) i * prob (f (push D k i)) o

omit [Nonempty V] in
theorem outside_shift (k : KV V X) (o : V) (s0 : (D.support k).Nonempty)
    (s1 : ∀ i, (D.support (push D k i)).Nonempty ∧ o ∉ D.support (push D k i)) (c : ℝ) :
    second D (serve D) k o - second D (base D) k o =
      ∑ i ∈ D.support k, (prob (serve D k) i - prob (base D k) i) *
        (prob (base D (push D k i)) o - c) := by
  have at1 (i : V) : prob (serve D (push D k i)) o = prob (base D (push D k i)) o :=
    (lock_balance _ (s1 i).1 _ _).2.2 o (s1 i).2
  obtain ⟨bal, tot, out⟩ := lock_balance _ s0 (base D k) (raw D k)
  have zero : ∑ i ∈ D.support k, (prob (serve D k) i - prob (base D k) i) = 0 := by
    rw [sum_sub_distrib]
    unfold prob serve
    rw [tot]
    unfold mass at bal
    simp only [div_eq_mul_inv, ← sum_mul, bal, sub_self]
  unfold second
  simp only [at1, ← sum_sub_distrib, ← sub_mul]
  rw [← sum_subset (subset_univ (D.support k))
    (f := fun i => (prob (serve D k) i - prob (base D k) i) * prob (base D (push D k i)) o)
    (fun i _ hi => by rw [serve, out i hi, sub_self, zero_mul])]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, zero, zero_mul, sub_zero]

omit [Nonempty V] in
theorem outside_radius (k : KV V X) (o : V) (s0 : (D.support k).Nonempty)
    (s1 : ∀ i, (D.support (push D k i)).Nonempty ∧ o ∉ D.support (push D k i))
    (lo hi : ℝ) (box : ∀ i ∈ D.support k, lo ≤ prob (base D (push D k i)) o ∧
      prob (base D (push D k i)) o ≤ hi) :
    |second D (serve D) k o - second D (base D) k o| ≤
      (∑ i ∈ D.support k, |prob (serve D k) i - prob (base D k) i|) * ((hi - lo) / 2) := by
  rw [outside_shift D k o s0 s1 ((lo + hi) / 2), sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi' => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith [box i hi']))
    (abs_nonneg _)

/-! A single decoder realizes a strict budget, nonzero projected edits,
    distinct greedy tokens, and strict outside marginal drift simultaneously. -/
namespace Example
abbrev Vec := ℝ × ℝ
abbrev Tok := Fin 3

def slab : Block Vec where
  core := id
  writes := fun _ => [(1/2, 1/2), (1/2, -1/2)]
  project := fun x => (x.1, 0)
  gain := 1
  cap := 1/2

def hot : KV Tok Vec → Bool
  | [] => false
  | (_, key, val) :: _ => decide (key.1 * val.2 = 2)

def logits (h : Bool) (x : Vec) (i : Tok) : ℝ :=
  if i = 0 then (if h then 0 else 8) + x.1
  else if i = 1 ∧ h then 9 else 0

def demo : Decoder Tok Vec where
  key := fun _ i => (if i = 0 then 1 else 0, 0)
  value := fun _ i => (0, if i = 0 then 2 else 1)
  input := fun _ => 0
  layers := fun _ => [slab, slab]
  head := fun k => logits (hot k)
  support := fun _ => {0, 1}

def limits : Budget where
  L := 2
  H := 2
  δ := 1/2
  ρ := 1
  β := 2
  m0 := 7
  hd := by norm_num
  hr := by norm_num
  hb := by norm_num
  strict := by norm_num [geom]

private theorem winner (k : KV Tok Vec) :
    pick (base demo k) = (if hot k then 1 else 0) := by
  have h := maxPick (base demo k) (if hot k then 1 else 0)
  generalize pick (base demo k) = i at h ⊢
  change logits (hot k) 0 _ ≤ logits (hot k) 0 i at h
  cases he : hot k <;> fin_cases i <;> norm_num [logits, he] at h <;> norm_num

theorem ready_every_cache (k : KV Tok Vec) : Ready demo limits k := by
  refine ⟨rfl, ?_, ⟨0, by simp [demo]⟩, ?_, ?_⟩
  · intro b h
    simp [demo] at h
    subst b
    refine ⟨by norm_num [slab], le_rfl, le_rfl, ?_, ?_⟩
    · intro x y
      simp [slab]
    · intro y
      norm_num [slab, limits, Real.norm_eq_abs]
  · intro x y
    refine ⟨-‖y - x‖, ‖y - x‖, by change _ ≤ 2 * _; linarith, ?_⟩
    intro i _
    have h : |y.1 - x.1| ≤ ‖y - x‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Real.norm_eq_abs]
      exact le_max_left _ _
    change -‖y - x‖ ≤ logits (hot k) y i - logits (hot k) x i ∧ _
    change _ ∧ logits (hot k) y i - logits (hot k) x i ≤ ‖y - x‖
    by_cases hi : i = 0
    · simpa [logits, hi] using abs_le.mp h
    · simp [logits, hi, norm_nonneg]
  · rw [winner]
    change ∀ j : Tok, j ≠ _ → (7 : ℝ) ≤ logits (hot k) 0 _ - logits (hot k) 0 j
    cases hot k <;> intro j hj <;> fin_cases j <;> norm_num [logits] at hj <;> norm_num [logits]

theorem two_token_realization :
    PathOK demo limits 2 [] ∧
    edited (demo.layers []) (demo.input []) = ((2, 0) : Vec) ∧
    cost (demo.layers []) (demo.input []) = 2 ∧
    decode demo (serve demo) 2 [] = decode demo (base demo) 2 [] ∧
    (decode demo (serve demo) 2 []).1 = [0, 1] ∧
    hot (push demo [] 0) = true ∧ hot (push demo [] 1) = false := by
  have ok : PathOK demo limits 2 [] := ⟨ready_every_cache _, ready_every_cache _, trivial⟩
  have eq := sparse_greedy_KV demo limits 2 [] ok
  have h0 : hot (push demo [] 0) = true := by norm_num [push, demo, hot]
  have h1 : hot (push demo [] 1) = false := by norm_num [push, demo, hot]
  refine ⟨ok, ?_, ?_, eq, ?_, h0, h1⟩
  · ext <;> norm_num [demo, edited, inject, slab]
  · norm_num [demo, cost, amp, slab]
  · rw [eq]
    have first : pick (base demo []) = 0 := by rw [winner]; rfl
    have next : pick (base demo (push demo [] 0)) = 1 := by rw [winner, h0]; rfl
    simp only [decode, first, next]

private theorem inc : prob (base demo []) 0 < prob (serve demo []) 0 := by
  let z := base demo []
  let w := raw demo []
  let s := demo.support []
  have hs : s.Nonempty := ⟨0, by simp [s, demo]⟩
  obtain ⟨bal, tot, _⟩ := lock_balance s hs z w
  have z0 : z 0 = 8 := by norm_num [z, base, demo, plain, slab, logits, hot]
  have z1 : z 1 = 0 := by norm_num [z, base, demo, plain, slab, logits, hot]
  have w0 : w 0 = 10 := by rw [show w 0 = logits false (edited (demo.layers []) (demo.input [])) 0 from rfl,
      two_token_realization.2.1]; norm_num [logits]
  have w1 : w 1 = 0 := by simp [w, raw, demo, logits, hot]
  change exp (z 0) / mass univ z < exp (lock s z w 0) / mass univ (lock s z w)
  rw [tot]
  apply (div_lt_div_iff_of_pos_right (massPos _ univ_nonempty z)).mpr
  rw [exp_lt_exp]
  have ss : s = {0, 1} := rfl
  rw [ss] at bal ⊢
  simp [mass, lock, z0, z1, w0, w1] at bal ⊢
  by_contra! h
  have hu : exp (10 + offset {0, 1} z w) ≤ exp 8 := exp_le_exp.mpr h
  have hv : exp (offset {0, 1} z w) < 1 := exp_lt_one_iff.mpr (by linarith)
  linarith

theorem strict_outside_drift :
    second demo (serve demo) [] 2 < second demo (base demo) [] 2 := by
  let r := fun i => prob (base demo (push demo [] i)) 2
  have less : r 0 < r 1 := by
    have h0 := two_token_realization.2.2.2.2.2.1
    have h1 := two_token_realization.2.2.2.2.2.2
    change prob (logits (hot (push demo [] 0)) 0) 2 < prob (logits (hot (push demo [] 1)) 0) 2
    rw [h0, h1]
    have e : exp 8 < exp 9 := exp_lt_exp.mpr (by norm_num)
    norm_num [prob, mass, Fin.sum_univ_succ, logits]
    rw [← one_div, ← one_div]
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  have shift := outside_shift demo [] 2 ⟨0, by simp [demo]⟩
    (fun _ => ⟨⟨0, by simp [demo]⟩, by simp [demo]⟩) (r 1)
  apply sub_neg.mp
  rw [shift]
  change (∑ i ∈ ({0,1} : Finset Tok), (prob (serve demo []) i - prob (base demo []) i) *
    (r i - r 1)) < 0
  simpa using mul_neg_of_pos_of_neg (sub_pos.mpr inc) (sub_neg.mpr less)

/-- A nonzero error on a single stored coordinate at every prefix. -/
def noisy (k : KV Tok Vec) (i : Tok) :=
  serve demo k i + if i = 0 then (1 : ℝ) / 8 else 0

theorem stored_realization (t : ℕ) (k : KV Tok Vec) :
    PathOK demo limits t k ∧ StoredOK demo limits noisy (1/8) t k ∧
    decode demo noisy t k = decode demo (base demo) t k := by
  have h : PathOK demo limits t k ∧ StoredOK demo limits noisy (1/8) t k := by
    induction t generalizing k with
    | zero => exact ⟨trivial, trivial⟩
    | succ t ih =>
      obtain ⟨hp, he⟩ := ih (push demo k (pick (base demo k)))
      refine ⟨⟨ready_every_cache _, hp⟩, ?_, ?_, he⟩
      · intro i
        unfold noisy
        split <;> norm_num
      · norm_num [demo, limits, cost, amp, slab]
  exact ⟨h.1, h.2, stored_greedy_KV demo limits t k h.1 noisy (1/8) h.2⟩



#print axioms projected_step
#print axioms suffix_sandwich
#print axioms massPos
#print axioms lock_balance
#print axioms locked_oscillation
#print axioms cast_gap
#print axioms audit_to_error
#print axioms maxPick
#print axioms shadow_replay
#print axioms prefix_certificate
#print axioms sparse_greedy_KV
#print axioms stored_greedy_KV
#print axioms outside_shift
#print axioms outside_radius
#print axioms winner
#print axioms ready_every_cache
#print axioms two_token_realization
#print axioms inc
#print axioms strict_outside_drift
#print axioms stored_realization
end Example
end Jubilee.V5.M12
