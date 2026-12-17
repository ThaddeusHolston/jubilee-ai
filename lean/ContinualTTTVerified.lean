import Init

/- [PROVED] Exact stream deletion. All complexity meters below are explicit
   abstract counts, not wall time. Lists in specifications are ghost inputs.
   The deletion client gets only the arguments of the corresponding hot function. -/
namespace ContinualTTT

section Interfaces
variable {X M : Type}

/-- [OBSTRUCTION] The query keeping just slot i is two intervals at most.
    Distinguishable singleton states force an injection at every fixed length. -/
theorem positions_recover (F : List X → M) (probe : M → Nat → Nat → M)
    (correct : ∀ (w : List X) (i : Nat) (hi : i < w.length),
      probe (F w) w.length i = F [w[i]])
    (sep : ∀ a b : X, F [a] = F [b] → a = b)
    (u v : List X) (len : u.length = v.length) (eq : F u = F v) : u = v := by
  apply List.ext_getElem len
  intro i hu hv
  apply sep
  rw [← correct u i hu, ← correct v i hv, eq, len]

def run (step : M → X → M) (s : M) (xs : List X) : M := xs.foldl step s

/-- [PROVED] On the reachable carrier (or any closed carrier), a position-free
    single-token inverse is exactly an end inverse plus commuting updates. -/
theorem receipt_iff (step undo : M → X → M) :
    (∀ s x tail, undo (run step (step s x) tail) x = run step s tail) ↔
    ((∀ s x, undo (step s x) x = s) ∧
     (∀ s x y, step (step s x) y = step (step s y) x)) := by
  constructor
  · intro h
    refine ⟨fun s x => h s x [], ?_⟩
    intro s x y
    exact (h (step (step s x) y) x []).symm.trans (h s x [y, x])
  · rintro ⟨inv, comm⟩ s x tail
    induction tail generalizing s with
    | nil => exact inv s x
    | cons y ys ih =>
      change undo (run step (step (step s x) y) ys) x = run step (step s y) ys
      rw [comm]
      exact ih _

end Interfaces

section Ledger
variable {X : Type}

def total (z : X → Int) : List X → Int
  | [] => 0
  | x :: xs => z x + total z xs

/-- [PROVED] Only the already authenticated, newly removed postings are read. -/
def debit (z : X → Int) (a : Int) : List X → Int × Nat
  | [] => (a, 0)
  | x :: xs =>
    let r := debit z (a - z x) xs
    (r.1, r.2 + 1)

theorem debit_spec (z : X → Int) (a : Int) (xs : List X) :
    debit z a xs = (a - total z xs, xs.length) := by
  induction xs generalizing a with
  | nil => simp [debit, total]
  | cons x xs ih =>
    simp only [debit, ih, total, List.length_cons, Prod.mk.injEq]
    exact ⟨by omega, trivial⟩

theorem partition_total (z : X → Int) (kill : X → Bool) (xs : List X) :
    total z xs = total z (xs.filter kill) + total z (xs.filter fun x => !(kill x)) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    cases h : kill x <;> simp [h, total] <;> omega

/-- [PROVED] Any mask, including a union of overlapping spans. The filter is
    the audit receipt contract, not an implementation of lookup. -/
theorem classI (z : X → Int) (kill : X → Bool) (xs receipts : List X)
    (cert : receipts = xs.filter kill) (prior : Int) :
    debit z (prior + total z xs) receipts =
      (prior + total z (xs.filter fun x => !(kill x)), receipts.length) := by
  rw [debit_spec, cert]
  have := partition_total z kill xs
  exact Prod.ext (by simp only; omega) rfl

def budget (z : X → Int) : List X → Nat
  | [] => 0
  | x :: xs => (z x).natAbs + budget z xs

theorem m4_mask (z : X → Int) (kill : X → Bool) (xs : List X) :
    (total z (xs.filter kill)).natAbs ≤ budget z xs := by
  induction xs with
  | nil => simp [total, budget]
  | cons x xs ih =>
    cases h : kill x
    · simp [h, budget]; omega
    · simp only [List.filter_cons, h, ↓reduceIte, total, budget]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

theorem budget_le (z : X → Int) (xs : List X) (b : Nat)
    (hb : ∀ x ∈ xs, (z x).natAbs ≤ b) : budget z xs ≤ xs.length * b := by
  induction xs with
  | nil => simp [budget]
  | cons x xs ih =>
    rw [budget, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => hb y (by simp [hy])) (hb x (by simp))

theorem of_safe (a : Int) (h : a.natAbs ≤ 9223372036854775807) :
    (Int64.ofInt a).toInt = a := by
  apply Int64.toInt_ofInt_of_le <;> omega

theorem m4_int64 (z : X → Int) (xs : List X) (keep : X → Bool) (prior : Int)
    (cap : prior.natAbs + budget z xs ≤ 9223372036854775807) :
    (Int64.ofInt prior + Int64.ofInt (total z (xs.filter keep))).toInt =
      prior + total z (xs.filter keep) := by
  rw [← Int64.ofInt_add]
  apply of_safe
  have := m4_mask z keep xs
  exact Nat.le_trans (Int.natAbs_add_le _ _) (by omega)

/-- [PROVED] This is the machine subtraction itself, for every intermediate mask. -/
theorem m4_debit64 (z : X → Int) (xs : List X) (kill : X → Bool) (prior : Int)
    (cap : prior.natAbs + budget z xs ≤ 9223372036854775807) :
    (Int64.ofInt (prior + total z xs) - Int64.ofInt (total z (xs.filter kill))).toInt =
      prior + total z (xs.filter fun x => !(kill x)) := by
  rw [← Int64.ofInt_sub]
  have h := partition_total z kill xs
  rw [show prior + total z xs - total z (xs.filter kill) =
        prior + total z (xs.filter fun x => !(kill x)) by omega, Int64.ofInt_add]
  exact m4_int64 z xs _ prior cap

theorem product_bound (a b : Int) (ha : a.natAbs ≤ 4096) (hb : b.natAbs ≤ 4096) :
    (a * b).natAbs ≤ 16777216 := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul ha hb

theorem million_bound (u v : X → Int) (xs : List X) (prior : Int)
    (hu : ∀ x ∈ xs, (u x).natAbs ≤ 4096) (hv : ∀ x ∈ xs, (v x).natAbs ≤ 4096)
    (len : xs.length ≤ 1000000) (hp : prior.natAbs ≤ 16777216) :
    prior.natAbs + budget (fun x => u x * v x) xs ≤ 16777232777216 := by
  have := budget_le (fun x => u x * v x) xs 16777216
    (fun x hx => product_bound _ _ (hu x hx) (hv x hx))
  omega

theorem million_int64 (u v : X → Int) (xs : List X) (kill : X → Bool) (prior : Int)
    (hu : ∀ x ∈ xs, (u x).natAbs ≤ 4096) (hv : ∀ x ∈ xs, (v x).natAbs ≤ 4096)
    (len : xs.length ≤ 1000000) (hp : prior.natAbs ≤ 16777216) :
    (Int64.ofInt (prior + total (fun x => u x * v x) xs) -
      Int64.ofInt (total (fun x => u x * v x) (xs.filter kill))).toInt =
      prior + total (fun x => u x * v x) (xs.filter fun x => !(kill x)) := by
  apply m4_debit64
  have := million_bound u v xs prior hu hv len hp
  omega

theorem tight_bits : 2^43 ≤ 16777232777216 ∧ 16777232777216 < (2^44 : Nat) := by decide
end Ledger
end ContinualTTT

namespace ContinualTTT

/-- [PROVED] Chronological product. No cancellation or commutation required. -/
structure ProductLaw (S : Type) where
  one : S
  mul : S → S → S
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  left : ∀ x, mul one x = x
  right : ∀ x, mul x one = x

inductive Tree (S : Type) where
  | gap
  | tip (i : Nat) (x : S)
  | bin (pivot : Nat) (cache : S) (l r : Tree S)
open Tree
variable {S : Type} (P : ProductLaw S)

def root : Tree S → S
  | gap => P.one
  | tip _ x => x
  | bin _ c _ _ => c

def word : Tree S → List (Nat × S)
  | gap => []
  | tip i x => [(i,x)]
  | bin _ _ l r => word l ++ word r

def cold : List (Nat × S) → S
  | [] => P.one
  | x :: xs => P.mul x.2 (cold xs)

theorem cold_append (u v : List (Nat × S)) :
    cold P (u ++ v) = P.mul (cold P u) (cold P v) := by
  induction u with
  | nil => simp [cold, P.left]
  | cons x xs ih => simp [cold, ih, P.assoc]

def link (m : Nat) (l r : Tree S) : Tree S := bin m (P.mul (root P l) (root P r)) l r

/-- [PROVED] h is the height allowance. A gap represents an erased interval. -/
inductive Good : Nat → Nat → Nat → Tree S → Prop where
  | empty {a b h} : Good a b h gap
  | leaf {i x} : Good i (i+1) 0 (tip i x)
  | join {a b h m l r} (ha : a < m) (hb : m < b)
      (gl : Good a m h l) (gr : Good m b h r) :
      Good a b (h+1) (link P m l r)

variable {a b h : Nat} {t : Tree S}

theorem root_correct (g : Good P a b h t) : root P t = cold P (word t) := by
  induction g with
  | empty => rfl
  | leaf => simp [root, word, cold, P.right]
  | join _ _ _ _ ih jh => unfold link; rw [root, word, cold_append, ih, jh]

theorem located (g : Good P a b h t) (p : Nat × S) (mem : p ∈ word t) :
    a ≤ p.1 ∧ p.1 < b := by
  induction g with
  | empty => simp [word] at mem
  | leaf => simp [word] at mem; subst p; simp
  | join ha hb _ _ ih jh =>
    simp only [link, word, List.mem_append] at mem
    rcases mem with ml | mr
    · have := ih ml; omega
    · have := jh mr; omega

abbrev Span := Nat × Nat
def survives (e : Span) (x : Nat × S) : Bool := decide (x.1 < e.1 ∨ e.2 ≤ x.1)

/-- [PROVED] Rebuild only on partial overlap. Each invocation charges one visit. -/
def cut (e : Span) (a b : Nat) (t : Tree S) : Tree S × Nat :=
  if b ≤ e.1 ∨ e.2 ≤ a then (t,1)
  else if e.1 ≤ a ∧ b ≤ e.2 then (gap,1)
  else match t with
    | bin m _ l r =>
      let u := cut e a m l
      let v := cut e m b r
      (link P m u.1 v.1, u.2 + v.2 + 1)
    | _ => (t,1)

theorem cut_semantics (g : Good P a b h t) (e : Span) :
    Good P a b h (cut P e a b t).1 ∧
    word (cut P e a b t).1 = (word t).filter (survives e) := by
  induction g with
  | empty =>
    rw [cut.eq_def]
    split
    · exact ⟨.empty, rfl⟩
    · split <;> exact ⟨.empty, rfl⟩
  | @leaf i x =>
    rw [cut.eq_def]
    split
    · exact ⟨.leaf, by simp [word, survives, show i < e.1 ∨ e.2 ≤ i by omega]⟩
    · split
      · exact ⟨.empty, by simp [word, survives, show ¬(i < e.1 ∨ e.2 ≤ i) by omega]⟩
      · omega
  | @join a b h m l r ha hb gl gr ih jh =>
    have g := Good.join ha hb gl gr
    rw [cut.eq_def]
    split
    · refine ⟨g, (List.filter_eq_self.mpr ?_).symm⟩
      intro p hp
      have := located P g p hp
      exact decide_eq_true (by omega)
    · split
      · refine ⟨.empty, (List.filter_eq_nil_iff.mpr ?_).symm⟩
        intro p hp
        have := located P g p hp
        simp only [survives, decide_eq_true_eq]
        omega
      · refine ⟨.join ha hb ih.1 jh.1, ?_⟩
        simp only [link, word, List.filter_append, ih.2, jh.2]

def toll (h a b p : Nat) := if a < p ∧ p < b then 2*h else 0

theorem split_toll (a b m p h : Nat) (ha : a < m) (hb : m < b) :
    toll h a m p + toll h m b p ≤ toll h a b p := by
  unfold toll
  split <;> split <;> split <;> omega

theorem partial_toll (a b h : Nat) (e : Span)
    (hn : ¬(b ≤ e.1 ∨ e.2 ≤ a)) (hf : ¬(e.1 ≤ a ∧ b ≤ e.2)) :
    toll h a b e.1 + toll h a b e.2 + 2 ≤
      toll (h+1) a b e.1 + toll (h+1) a b e.2 := by
  unfold toll
  split <;> split <;> omega

theorem cut_cost (g : Good P a b h t) (e : Span) :
    (cut P e a b t).2 ≤ 1 + toll h a b e.1 + toll h a b e.2 := by
  induction g with
  | empty => rw [cut.eq_def]; split <;> first | exact (show 1 ≤ _ by omega) | (split <;> simp <;> omega)
  | leaf => rw [cut.eq_def]; split <;> first | exact (show 1 ≤ _ by omega) | (split <;> simp <;> omega)
  | @join a b h m l r ha hb gl gr ih jh =>
    rw [cut.eq_def]
    split
    · simp only; omega
    · rename_i hn
      split
      · simp only; omega
      · rename_i hf
        have := partial_toll a b h e hn hf
        have h1 := split_toll a b m e.1 h ha hb
        have h2 := split_toll a b m e.2 h ha hb
        simp only [link]
        omega

def cuts (a b : Nat) (t : Tree S) : List Span → Tree S × Nat
  | [] => (t,0)
  | e :: es =>
    let u := cut P e a b t
    let v := cuts a b u.1 es
    (v.1, u.2 + v.2)

def live (es : List Span) (x : Nat × S) : Bool := es.all (fun e => survives e x)

theorem cuts_spec (g : Good P a b h t) (es : List Span) :
    Good P a b h (cuts P a b t es).1 ∧
    word (cuts P a b t es).1 = (word t).filter (live es) ∧
    (cuts P a b t es).2 ≤ es.length * (1 + 4*h) := by
  induction es generalizing t with
  | nil => exact ⟨g, (List.filter_eq_self.mpr (fun _ _ => rfl)).symm, by simp [cuts]⟩
  | cons e es ih =>
    obtain ⟨gu, wu⟩ := cut_semantics P g e
    obtain ⟨gv, wv, cv⟩ := ih gu
    refine ⟨gv, ?_, ?_⟩
    · simp only [cuts, wv, wu, List.filter_filter]
      apply List.filter_congr
      intro x _
      simp [live, Bool.and_comm]
    · have ct := cut_cost P g e
      have h1 : toll h a b e.1 ≤ 2*h := by unfold toll; split <;> omega
      have h2 : toll h a b e.2 ≤ 2*h := by unfold toll; split <;> omega
      simp only [cuts, List.length_cons]
      rw [Nat.succ_mul]
      omega

theorem classII (g : Good P a b h t) (es : List Span) :
    root P (cuts P a b t es).1 = cold P ((word t).filter (live es)) ∧
    (cuts P a b t es).2 ≤ es.length * (1 + 4*h) := by
  obtain ⟨gv,wv,cv⟩ := cuts_spec P g es
  exact ⟨(root_correct P gv).trans (congrArg (cold P) wv), cv⟩

end ContinualTTT

namespace ContinualTTT

def transitions (S : Type) : ProductLaw (S → S) where
  one := id
  mul f g s := g (f s)
  assoc _ _ _ := rfl
  left _ := rfl
  right _ := rfl

/-- [PROVED] Every stream has a semantic product, even with state feedback. -/
theorem action_cold {S : Type} (xs : List (Nat × (S → S))) (s : S) :
    cold (transitions S) xs s = xs.foldl (fun z x => x.2 z) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (x.2 s)

/-- [OBSTRUCTION] Scalar unit-target residual. For states 0,1 the surprise
    gate fires iff the input is set and the residual is nonzero. -/
def eta (m x : Bool) := (!m) && x
def adapt (x m : Bool) := m || eta m x

theorem coupled : eta false true ≠ eta true true ∧
    adapt true false ≠ adapt false false ∧ adapt true true = adapt false true := by decide

def replay (f : Nat → Bool) : Nat → Bool → Bool
  | 0, m => m
  | n+1, m => adapt (f n) (replay f n m)

def zeros : Nat → Bool := fun _ => false
def spike (j : Nat) : Nat → Bool := fun i => decide (i = j)

theorem factual (f : Nat → Bool) (n : Nat) : replay f n true = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replay, ih]; rfl

theorem blank (n : Nat) : replay zeros n false = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replay, ih]; rfl

theorem changed (j n : Nat) (h : j < n) : replay (spike j) n false = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [replay]
    by_cases he : j = n
    · subst j; cases replay (spike n) n false <;> simp [spike, adapt, eta]
    · rw [ih (by omega)]; rfl

/-- [DESIGN SPEC] A finite adaptive deterministic query algorithm. Its code and
    pre-query input are common to all suffixes. Each query reveals one bit. -/
inductive Algo where
  | stop (b : Bool)
  | ask (i : Nat) (no yes : Algo)
open Algo

def answer (f : Nat → Bool) : Algo → Bool
  | stop b => b
  | ask i no yes => if f i then answer f yes else answer f no

def trace (f : Nat → Bool) : Algo → List Nat
  | stop _ => []
  | ask i no yes => i :: (if f i then trace f yes else trace f no)

theorem blind (d : Algo) (j : Nat) (miss : j ∉ trace zeros d) :
    answer (spike j) d = answer zeros d := by
  induction d with
  | stop => rfl
  | ask i no yes ih _ =>
    have hn : j ≠ i ∧ j ∉ trace zeros no := by simpa [trace, zeros] using miss
    have hs : spike j i = false := by simp [spike, Ne.symm hn.1]
    rw [answer, answer, hs]
    exact ih hn.2

theorem suffix_floor (d : Algo) (n : Nat)
    (correct : ∀ f, answer f d = replay f n false) :
    n ≤ (trace zeros d).length := by
  have sub : List.range n ⊆ trace zeros d := by
    intro j hj
    by_cases q : j ∈ trace zeros d
    · exact q
    · have h := blind d j q
      rw [correct, correct, blank, changed j n (List.mem_range.mp hj)] at h
      contradiction
  simpa using List.nodup_range.length_le_of_subset sub

def scan : Nat → Algo
  | 0 => stop false
  | n+1 => ask n (scan n) (stop true)

theorem scan_spec (n : Nat) (f : Nat → Bool) :
    answer f (scan n) = replay f n false ∧ (trace f (scan n)).length ≤ n := by
  induction n with
  | zero => exact ⟨rfl, Nat.le_refl 0⟩
  | succ n ih =>
    rw [scan, answer, replay, trace]
    cases hf : f n <;> cases hr : replay f n false <;>
      simp [adapt, eta, answer, trace, ih.1, hr] <;> omega

/-- [PROVED] Same feedback, with one transition table as preprocessed advice. -/
def gates (f : Nat → Bool) (n : Nat) : List (Nat × (Bool → Bool)) :=
  (List.range n).map (fun i => (i, adapt (f i)))

theorem advice_escape (f : Nat → Bool) (n : Nat) (m : Bool) :
    cold (transitions Bool) (gates f n) m = replay f n m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show gates f (n+1) = gates f n ++ [(n, adapt (f n))] by
          simp [gates, List.range_succ], cold_append]
    exact congrArg (adapt (f n)) ih

/-- [PROVED] Worst-case optimum for the specified common-advice game. -/
theorem sharp_suffix (n : Nat) :
    (∀ f, replay f n true = true) ∧
    (∀ d, (∀ f, answer f d = replay f n false) → n ≤ (trace zeros d).length) ∧
    (∃ d, ∀ f, answer f d = replay f n false ∧ (trace f d).length ≤ n) :=
  ⟨fun f => factual f n, fun d => suffix_floor d n, scan n, scan_spec n⟩

/-- [PROVED] Noncommuting reset and adaptive insert, real cancellation,
    overlapping interval removal, and an actual signed machine subtraction. -/
def reset : Bool → Bool := fun _ => false
open Tree
def toy := link (transitions Bool) 2
    (link (transitions Bool) 1 (tip 0 (adapt true)) (tip 1 reset))
    (link (transitions Bool) 3 (tip 2 (adapt true)) (tip 3 (adapt false)))
def edits : List Span := [(2,3),(2,4)]
def postings : List (Nat × Int) := [(0,2),(1,-3),(2,4),(3,-1)]
def loss (x : Nat × Int) := !(live edits x)
def contribution (x : Nat × Int) := 2*x.2

theorem toy_good : Good (transitions Bool) 0 4 2 toy := by
  exact .join (by decide) (by decide) (.join (by decide) (by decide) .leaf .leaf)
    (.join (by decide) (by decide) .leaf .leaf)

theorem joint_witness :
    (adapt true (reset false) ≠ reset (adapt true false)) ∧
    (root (transitions Bool) toy false = true) ∧
    (root (transitions Bool) (cuts (transitions Bool) 0 4 toy edits).1 false = false) ∧
    (root (transitions Bool) (cuts (transitions Bool) 0 4 toy edits).1 =
      cold (transitions Bool) ((word toy).filter (live edits))) ∧
    ((cuts (transitions Bool) 0 4 toy edits).2 ≤ 18) ∧
    (debit contribution (total contribution postings) (postings.filter loss) = (-2,2)) ∧
    (total contribution (postings.filter fun x => !(loss x)) = -2) ∧
    ((Int64.ofInt (total contribution postings) -
      Int64.ofInt (total contribution (postings.filter loss))).toInt = -2) ∧
    (∀ d, (∀ f, answer f d = replay f 3 false) → 3 ≤ (trace zeros d).length) := by
  have t := classII _ toy_good edits
  refine ⟨by decide, rfl, rfl, t.1, t.2, ?_, ?_, ?_, fun d => suffix_floor d 3⟩
  · have k := classI contribution loss postings _ rfl 0
    rw [Int.zero_add, Int.zero_add] at k
    exact k
  · rfl
  · have k := million_int64 (fun _ : Nat × Int => 2) (fun x => x.2) postings loss 0
        (by intros; decide) (by
          intro x hx
          simp [postings] at hx
          rcases hx with h | h | h | h <;> subst x <;> decide)
        (by decide) (by decide)
    rw [Int.zero_add, Int.zero_add] at k
    exact k

end ContinualTTT

namespace ContinualTTT
open Tree
variable {S : Type} (P : ProductLaw S)

/-- [DESIGN SPEC] Perfect tree, padding with identities when needed. -/
def build (x : Nat → S) (a : Nat) : Nat → Tree S
  | 0 => tip a (x a)
  | h+1 => link P (a+2^h) (build x a h) (build x (a+2^h) h)

theorem build_good (x : Nat → S) (a h : Nat) :
    Good P a (a+2^h) h (build P x a h) := by
  induction h generalizing a with
  | zero => exact .leaf
  | succ h ih =>
    rw [build, Nat.pow_succ, show a + 2^h * 2 = a + 2^h + 2^h by omega]
    have := Nat.two_pow_pos h
    exact .join (by omega) (by omega) (ih _) (ih _)

theorem build_word (x : Nat → S) (a h : Nat) :
    word (build P x a h) = (List.range' a (2^h)).map (fun i => (i,x i)) := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    rw [build, link, word, ih, ih, ← List.map_append, List.range'_append_1,
        Nat.pow_succ, Nat.mul_two]

theorem million_tree (x : Nat → S) (es : List Span) :
    let result := cuts P 0 1048576 (build P x 0 20) es
    root P result.1 = cold P (((List.range' 0 (2^20)).map (fun i => (i,x i))).filter (live es)) ∧
    result.2 ≤ es.length * 81 := by
  have h := classII P (build_good P x 0 20) es
  rw [build_word] at h
  exact h

theorem mul64 (a b : Int) (ha : a.natAbs ≤ 4096) (hb : b.natAbs ≤ 4096) :
    (Int64.ofInt a * Int64.ofInt b).toInt = a * b := by
  rw [← Int64.ofInt_mul]
  exact of_safe _ (Nat.le_trans (product_bound a b ha hb) (by decide))

/-- [PROVED] At most one signed emission per age, zeros fill skipped ages.
    Digits are newest first, with gain numerator one or two. -/
def window : List Int → Int
  | [] => 0
  | u :: us => u * (2^us.length : Int) + window us

theorem window_bound (xs : List Int) (hx : ∀ x ∈ xs, x.natAbs ≤ 33554432) :
    (window xs).natAbs + 33554432 ≤ 33554432 * 2^xs.length := by
  induction xs with
  | nil => decide
  | cons u us ih =>
    have hu := hx u (by simp)
    have ht := ih fun x h => hx x (by simp [h])
    have hp : (u * (2^us.length : Int)).natAbs ≤ 33554432 * 2^us.length := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.mul_le_mul_right _ hu
    rw [window, List.length_cons, Nat.pow_succ]
    have := Int.natAbs_add_le (u * (2^us.length : Int)) (window us)
    omega

theorem window64 (xs : List Int) (hx : ∀ x ∈ xs, x.natAbs ≤ 33554432)
    (hlen : xs.length = 12) :
    (window xs).natAbs ≤ 137405399040 ∧
    (Int64.ofInt (window xs)).toInt = window xs := by
  have := window_bound xs hx
  rw [hlen] at this
  exact ⟨by omega, of_safe _ (by omega)⟩
end ContinualTTT

namespace ContinualTTT

/-- [PROVED] Scalar k=1, v=2. The surprise gate is half the integer below.
    At m=1 the residual is nonzero but even a set bit is ignored. A separate
    assignment token makes m=2 reachable, testing nonaffinity on the carrier. -/
def gain2 (m : Int) (x : Bool) : Int := if m = 0 ∧ x = true then 1 else 0
def nonlinear (m : Int) (x : Bool) : Int := m + gain2 m x * (2-m) / 2

theorem exact_delta (m : Int) (x : Bool) :
    2 * (nonlinear m x - m) = gain2 m x * (2-m) := by
  by_cases h : m = 0
  · subst m; cases x <;> decide
  · simp [nonlinear, gain2, h]

theorem no_affine_midpoint :
    gain2 0 true ≠ gain2 1 true ∧
    2 * nonlinear 1 true ≠ nonlinear 0 true + nonlinear 2 true := by decide

def asInt (b : Bool) : Int := if b then 1 else 0
def realSuffix (f : Nat → Bool) : Nat → Int → Int
  | 0, m => m
  | n+1, m => nonlinear (realSuffix f n m) (f n)

theorem suffix_bridge (f : Nat → Bool) (n : Nat) (m : Bool) :
    realSuffix f n (asInt m) = asInt (replay f n m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [realSuffix, ih, replay]
    cases replay f n m <;> cases f n <;> decide

theorem nonlinear_floor (d : Algo) (n : Nat)
    (correct : ∀ f, asInt (answer f d) = realSuffix f n 0) :
    (∀ f, realSuffix f n 1 = 1) ∧ n ≤ (trace zeros d).length := by
  constructor
  · intro f
    exact (suffix_bridge f n true).trans (congrArg asInt (factual f n))
  · apply suffix_floor d n
    intro f
    have he := (correct f).trans (suffix_bridge f n false)
    have inj : ∀ a b, asInt a = asInt b → a = b := by
      intro a b
      cases a <;> cases b <;> decide
    exact inj _ _ he

end ContinualTTT
