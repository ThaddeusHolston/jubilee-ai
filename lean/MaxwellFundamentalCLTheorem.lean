import Init

/-!
[DESIGN SPEC] Jubilee Problem 5. The integers below count least subnormal
units. For binary32 use f=23, for bfloat16 use f=7. Both have 8 exponent bits.
[PROVED] The results concern integer arithmetic and behavioral observations.
No assumptions on throughput, empirical frequencies, or GPU implementations.
-/

namespace Maxwell

/-- [DESIGN SPEC] Unsigned nearest quotient. At a tie, increment iff odd. -/
def near (x d : Nat) : Nat :=
  if d < 2*(x % d) ∨ (d = 2*(x % d) ∧ x/d % 2 = 1) then x/d + 1 else x/d

theorem near_bounds (x d : Nat) : x / d ≤ near x d ∧ near x d ≤ x / d + 1 := by
  unfold near
  split <;> omega

theorem near_mono {x y : Nat} (d : Nat) (h : x ≤ y) : near x d ≤ near y d := by
  have hx := near_bounds x d
  have hy := near_bounds y d
  have hm : x / d ≤ y / d := Nat.div_le_div_right h
  by_cases hq : x / d = y / d
  · have a := Nat.mod_add_div x d
    rw [hq] at a
    have b := Nat.mod_add_div y d
    have hr : x % d ≤ y % d := by omega
    unfold near
    rw [hq]
    split <;> split <;> omega
  · omega

/-- [DESIGN SPEC] RNE magnitude *bit pattern*, including the overflow bin.
    The hidden bit supplies one exponent increment, also at a binade carry. -/
def shift (f n : Nat) : Nat := min (n.log2 - f) 253

def mag (f n : Nat) : Nat :=
  min (255 * 2^f) (shift f n * 2^f + near n (2 ^ shift f n))

theorem shift_mono (f : Nat) {a b : Nat} (h : a ≤ b) : shift f a ≤ shift f b := by
  have hl : a.log2 ≤ b.log2 := by
    by_cases hz : a = 0
    · subst a
      exact Nat.zero_le _
    · exact (Nat.le_log2 (n := b) (by omega)).2 (Nat.le_trans (Nat.log2_self_le hz) h)
  unfold shift
  omega

theorem mag_mono (f : Nat) {a b : Nat} (h : a ≤ b) : mag f a ≤ mag f b := by
  have hs := shift_mono f h
  have hc : shift f a * 2^f + near a (2 ^ shift f a) ≤
      shift f b * 2^f + near b (2 ^ shift f b) := by
    by_cases he : shift f a = shift f b
    · rw [he]
      exact Nat.add_le_add_left (near_mono _ h) _
    have hb : b ≠ 0 := by
      intro hb
      have sab : a = b := by omega
      exact he (congrArg (shift f) sab)
    have ea : a.log2 + 1 ≤ (f+1) + shift f a := by unfold shift at *; omega
    have eb : f + shift f b ≤ b.log2 := by unfold shift at *; omega
    have ua := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := a))
      (Nat.pow_le_pow_right (n := 2) (by decide) ea)
    have lb := Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) eb)
      (Nat.log2_self_le hb)
    rw [Nat.pow_add, Nat.pow_succ] at ua
    rw [Nat.pow_add] at lb
    have qa := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).2 ua
    have qb := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).2 lb
    have ha := near_bounds a (2 ^ shift f a)
    have hb' := near_bounds b (2 ^ shift f b)
    have gap := Nat.mul_le_mul_right (2^f) (show shift f a + 1 ≤ shift f b by omega)
    rw [Nat.add_mul, Nat.one_mul] at gap
    omega
  unfold mag
  omega

/-- [DESIGN SPEC] Signed ordinal for comparison. Encode the sign bit separately. -/
def ordinal (f : Nat) (z : Int) : Int :=
  if z < 0 then -(mag f z.natAbs : Int) else (mag f z.natAbs : Int)

def rneBits (f : Nat) (allMinusZero : Bool) (z : Int) : Nat :=
  let c := ordinal f z
  c.natAbs + (if c < 0 ∨ (c = 0 ∧ allMinusZero = true) then 2^(f+8) else 0)

theorem ordinal_mono (f : Nat) {a b : Int} (h : a ≤ b) :
    ordinal f a ≤ ordinal f b := by
  unfold ordinal
  split <;> split
  · have h' := mag_mono f (a := b.natAbs) (b := a.natAbs) (by omega)
    omega
  · omega
  · omega
  · have h' := mag_mono f (a := a.natAbs) (b := b.natAbs) (by omega)
    omega

theorem interval_iff (f : Nat) (c r : Int) (hr : 0 ≤ r) :
    ordinal f (c-r) = ordinal f (c+r) ↔
    ∀ z : Int, c-r ≤ z → z ≤ c+r → ordinal f z = ordinal f c := by
  constructor
  · intro e z hl hu
    have h₁ := ordinal_mono f hl
    have h₂ := ordinal_mono f hu
    have h₃ := ordinal_mono f (a := c-r) (b := c) (by omega)
    have h₄ := ordinal_mono f (a := c) (b := c+r) (by omega)
    omega
  · intro h
    exact (h (c-r) (by omega) (by omega)).trans (h (c+r) (by omega) (by omega)).symm


def total (g : Int → Int) : List Int → Int
  | [] => 0
  | x::xs => g x + total g xs

theorem total_append (g : Int → Int) (xs ys : List Int) :
    total g (xs ++ ys) = total g xs + total g ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Int.add_assoc]

theorem total_perm (g : Int → Int) {xs ys : List Int} (h : xs.Perm ys) :
    total g xs = total g ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]
  | swap => simp only [total]; omega
  | trans _ _ i j => exact i.trans j

inductive Tree where
  | leaf : Int → Tree
  | join : Tree → Tree → Tree

def Tree.leaves : Tree → List Int
  | .leaf x => [x]
  | .join l r => l.leaves ++ r.leaves

def Tree.reduce (g : Int → Int) : Tree → Int
  | .leaf x => g x
  | .join l r => l.reduce g + r.reduce g

theorem tree_total (t : Tree) (g : Int → Int) : t.reduce g = total g t.leaves := by
  induction t with
  | leaf x => simp [Tree.reduce, Tree.leaves, total]
  | join l r i j => simp [Tree.reduce, Tree.leaves, total_append, i, j]

theorem any_tree (s t : Tree) (g : Int → Int) (h : s.leaves.Perm t.leaves) :
    s.reduce g = t.reduce g := by rw [tree_total, tree_total, total_perm g h]

/-- [DESIGN SPEC] Truncate toward zero in units of d (a power of two on wire). -/
def high (d x : Int) : Int := if x < 0 then -((-x)/d) else x/d

theorem high_error {d : Int} (hd : 0 < d) (x : Int) :
    -(d-1) ≤ x - d*high d x ∧ x - d*high d x ≤ d-1 := by
  have h (y : Int) : 0 ≤ y - d*(y/d) ∧ y - d*(y/d) < d := by
    rw [← Int.emod_def]
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hd⟩
  unfold high
  split
  · rw [Int.mul_neg]
    have a := h (-x)
    omega
  · have a := h x
    omega

def dirty (d : Int) (xs : List Int) : Bool :=
  xs.any fun x => decide (x ≠ d*high d x)

def radius (d : Int) (xs : List Int) : Int :=
  if dirty d xs then (xs.length : Int) * (d-1) else 0

theorem residual_bound {d : Int} (hd : 0 < d) (xs : List Int) :
    let c := d * total (high d) xs
    let r := radius d xs
    c-r ≤ total id xs ∧ total id xs ≤ c+r := by
  have coarse : -(↑xs.length * (d-1)) ≤ total id xs - d*total (high d) xs ∧
      total id xs - d*total (high d) xs ≤ ↑xs.length * (d-1) := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      have hx := high_error hd x
      simp only [total, id_eq, List.length_cons, Int.natCast_add, Int.natCast_one,
        Int.add_mul, Int.one_mul, Int.mul_add]
      omega
  dsimp only [radius]
  split
  · omega
  · rename_i hc
    have clean : total id xs = d * total (high d) xs := by
      clear coarse
      induction xs with
      | nil => simp [total]
      | cons x xs ih =>
        simp [dirty] at hc
        have he := ih (by simpa [dirty] using hc.2)
        simp only [total, id_eq, Int.mul_add, he]
        exact congrArg (fun y => y + d * total (high d) xs) hc.1
    omega

def exact_window_cert (f : Nat) (c r : Int) : Bool :=
  decide (ordinal f (c-r) = ordinal f (c+r))

/-- [PROVED] Equality of the actual output words, with common zero-sign metadata.
    The theorem is stronger than a hardware size bound. It holds at every length. -/
theorem mw_e5_exact_early_exit_soundness (f : Nat) (nz : Bool)
    {d : Int} (hd : 0 < d) (t : Tree)
    (ok : exact_window_cert f (d * t.reduce (high d)) (radius d t.leaves) = true) :
    rneBits f nz (d * t.reduce (high d)) = rneBits f nz (t.reduce id) := by
  rw [tree_total] at ok
  rw [tree_total, tree_total]
  have b := residual_bound hd t.leaves
  have hr : 0 ≤ radius d t.leaves := by dsimp only at b; omega
  have e := (interval_iff f _ _ hr).mp (of_decide_eq_true ok) _ b.1 b.2
  unfold rneBits
  rw [e]

def adaptive (f : Nat) (nz : Bool) (d : Int) (t : Tree) : Nat :=
  let c := d * t.reduce (high d)
  if exact_window_cert f c (radius d t.leaves) then rneBits f nz c
  else rneBits f nz (t.reduce id)

theorem adaptive_correct (f : Nat) (nz : Bool) {d : Int} (hd : 0 < d) (t : Tree) :
    adaptive f nz d t = rneBits f nz (t.reduce id) := by
  unfold adaptive
  dsimp only
  split
  · exact mw_e5_exact_early_exit_soundness f nz hd t (by assumption)
  · rfl

theorem adaptive_tree_invariant (f : Nat) (nz : Bool) {d e : Int}
    (hd : 0 < d) (he : 0 < e) (s t : Tree) (h : s.leaves.Perm t.leaves) :
    adaptive f nz d s = adaptive f nz e t := by
  rw [adaptive_correct _ _ hd, adaptive_correct _ _ he, any_tree _ _ id h]

/-- [PROVED] Exact two-sided worst digit bound for the balanced alphabet. -/
theorem mw_e5_wrap_free_65536_leaves (t : Tree) (g : Int → Int)
    (hk : t.leaves.length ≤ 65536)
    (h : ∀ x ∈ t.leaves, -140737488355328 ≤ g x ∧ g x < 140737488355328) :
    -9223372036854775808 ≤ t.reduce g ∧ t.reduce g ≤ 9223372036854775807 := by
  rw [tree_total]
  suffices hh : ∀ xs : List Int, (∀ x ∈ xs, -140737488355328 ≤ g x ∧ g x < 140737488355328) →
      -140737488355328 * (xs.length : Int) ≤ total g xs ∧
      total g xs ≤ 140737488355327 * (xs.length : Int) by
    have h' := hh _ h
    omega
  intro xs
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    intro hb
    have a := hb x (List.mem_cons_self ..)
    have b := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    simp only [total, List.length_cons, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
    omega


/-- [DESIGN SPEC] Signed balanced radix 2^48. No normalization inside the tree. -/
def carry (x : Int) := (x + 140737488355328) / 281474976710656
def digit (x : Int) := (x + 140737488355328) % 281474976710656 - 140737488355328

theorem digit_range (x : Int) :
    -140737488355328 ≤ digit x ∧ digit x < 140737488355328 := by unfold digit; omega

theorem split_digit (x : Int) : digit x + 281474976710656 * carry x = x := by
  unfold carry digit
  omega

def tail : Nat → Int → Int
  | 0, x => x
  | n+1, x => carry (tail n x)

theorem six_suffice (x : Int) (hx : -(2^277) < x ∧ x < 2^277) : tail 6 x = 0 := by
  simp only [tail, carry]
  omega

theorem two_suffice (x : Int) (hx : -(2^94) < x ∧ x < 2^94) : tail 2 x = 0 := by
  simp only [tail, carry]
  omega

theorem reduced_digit_safe (n : Nat) (t : Tree) (hk : t.leaves.length ≤ 65536) :
    -9223372036854775808 ≤ t.reduce (fun x => digit (tail n x)) ∧
    t.reduce (fun x => digit (tail n x)) ≤ 9223372036854775807 :=
  mw_e5_wrap_free_65536_leaves _ _ hk (fun _ _ => digit_range _)

def rebuild (t : Tree) : Nat → Int
  | 0 => 0
  | n+1 => rebuild t n + 281474976710656^n * t.reduce (fun x => digit (tail n x))

theorem carry_equation (t : Tree) (n : Nat) :
    t.reduce (fun x => digit (tail n x)) + 281474976710656 * t.reduce (tail (n+1)) =
    t.reduce (tail n) := by
  induction t with
  | leaf x => exact split_digit (tail n x)
  | join l r i j => simp only [Tree.reduce, Int.mul_add]; omega

theorem rebuild_exact (t : Tree) (n : Nat) :
    rebuild t n + 281474976710656^n * t.reduce (tail n) = t.reduce id := by
  induction n with
  | zero =>
    have e : tail 0 = id := by funext x; rfl
    simp [rebuild, e]
  | succ n ih =>
    rw [rebuild, Int.pow_succ, Int.mul_assoc, Int.add_assoc, ← Int.mul_add, carry_equation]
    exact ih

theorem six_limb_fallback (t : Tree) (hx : ∀ x ∈ t.leaves, -(2^277) < x ∧ x < 2^277) :
    rebuild t 6 = t.reduce id := by
  have z : t.reduce (tail 6) = 0 := by
    induction t with
    | leaf x => exact six_suffice x (hx x (by simp [Tree.leaves]))
    | join l r i j =>
      simp only [Tree.leaves, List.mem_append] at hx
      rw [Tree.reduce, i (fun x h => hx x (.inl h)), j (fun x h => hx x (.inr h)), Int.add_zero]
  simpa only [z, Int.mul_zero, Int.add_zero] using rebuild_exact t 6

theorem unbalanced_48_overflows :
    (65536 : Int) * (2^48 - 1) > 2^63 - 1 := by decide

/-- [OBSTRUCTION] Exact midpoint C = 2^94 + 2^70 in binary32 lattice units.
    Both tails have sticky=1, and even the sign and leading bits of C agree. -/
def mid : Int := 2^94 + 2^70

theorem midpoint_obstruction :
    high (2^48) 1 = high (2^48) (-1) ∧
    dirty (2^48) [2^94, 2^70, 1] = true ∧
    dirty (2^48) [2^94, 2^70, -1] = true ∧
    rneBits 23 false (mid - 1) = rneBits 23 false mid ∧
    rneBits 23 false (mid + 1) = rneBits 23 false mid + 1 ∧
    exact_window_cert 23 mid (3*(2^48 - 1)) = false := by decide

theorem nontrivial_early_exit :
    dirty (2^48) [2^94, 1] = true ∧
    exact_window_cert 23 (2^94) (2*(2^48-1)) = true := by decide


/-! [DESIGN SPEC] Algebraic part. H is reachable audit state, S the realized
survivor tables (including payloads), R the admissible executions at fixed input,
O the complete observable output at that query. Quantify pointwise over queries.
cold is a section on realized tables. An exact safety policy is used below. -/
section Behavior
variable {H S I R O : Type}

inductive Event (I : Type) where
  | enroll : I → Event I
  | excise : I → Event I
  | consolidate : Event I

structure Machine (H S I R O : Type) where
  live : H → S
  cold : S → H
  sectionLaw : ∀ s, live (cold s) = s
  present : S → I → Bool
  blocked : H → I → Bool
  step : H → Event I → H
  run : H → R → O
  ref : R
  veto : O → Bool
  required : S → Bool

variable (m : Machine H S I R O)

def advance (h : H) (es : List (Event I)) : H := es.foldl m.step h
def serve (h : H) : O := m.run h m.ref
def decode (s : S) : O := serve m (m.cold s)

def HotCold : Prop := ∀ a b, m.live a = m.live b → serve m a = serve m b

def Sticky : Prop :=
  (∀ h i, m.blocked (m.step h (.excise i)) i = true) ∧
  ∀ h i es, m.blocked h i = true →
    m.blocked (advance m h es) i = true ∧ m.present (m.live (advance m h es)) i = false

def OrderIndependent : Prop :=
  ∀ h (xs ys : List I), xs.Perm ys →
    serve m (advance m h (xs.map Event.enroll)) =
    serve m (advance m h (ys.map Event.enroll))

def Dominance : Prop := ∀ h, m.veto (serve m h) = m.required (m.live h)
def Parallel : Prop := ∀ h r r', m.run h r = m.run h r'

def AxiomsHold : Prop :=
  HotCold m ∧ Sticky m ∧ OrderIndependent m ∧ Dominance m ∧ Parallel m

def LocalRemoval : Prop :=
  (∀ h i, m.blocked (m.step h (.excise i)) i = true) ∧
  (∀ h i e, m.blocked h i = true → m.blocked (m.step h e) i = true) ∧
  ∀ h i, m.blocked h i = true → m.present (m.live h) i = false

theorem sticky_iff_local : Sticky m ↔ LocalRemoval m := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a, fun h i e hi => (b h i [e] hi).1, fun h i hi => (b h i [] hi).2⟩
  · rintro ⟨a,b,c⟩
    refine ⟨a, ?_⟩
    intro h i es hi
    induction es generalizing h with
    | nil => exact ⟨hi, c h i hi⟩
    | cons e es ih => exact ih (m.step h e) (b h i e hi)

/-- [PROVED] A fresh, excisable key and two equal live views suffice.
    Distinctness is derived from the replay policy, not assumed. -/
theorem necessity_two_world_non_injective (ha : HotCold m) (hb : Sticky m)
    (h : H) (i : I) (fresh : m.blocked h i = false)
    (empty : m.live (m.step h (.excise i)) = m.live h) :
    ∃ a b, a ≠ b ∧ m.live a = m.live b ∧ serve m a = serve m b := by
  refine ⟨m.step h (.excise i), h, ?_, empty, ha _ _ empty⟩
  intro he
  have hh := hb.1 h i
  rw [he, fresh] at hh
  contradiction

def Factors (d : S → O) : Prop := ∀ h r, m.run h r = d (m.live h)

def NormalForm : Prop :=
  LocalRemoval m ∧
  ∃ d : S → O, Factors m d ∧ (∀ d', Factors m d' → d' = d) ∧
    (∀ s, m.veto (d s) = m.required s) ∧
    (∀ h (xs ys : List I), xs.Perm ys →
      d (m.live (advance m h (xs.map Event.enroll))) =
      d (m.live (advance m h (ys.map Event.enroll))))

/-- [PROVED] Behavioral universal property. No internal representation is fixed.
    Order invariance is retained even when equal survivor tables for permutations
    are not postulated by the interface. -/
theorem fundamental_theorem_of_continual_learning : AxiomsHold m ↔ NormalForm m := by
  constructor
  · rintro ⟨hc, st, ord, dom, par⟩
    have hf : Factors m (decode m) := by
      intro h r
      exact (par h r m.ref).trans (hc h _ (m.sectionLaw _).symm)
    refine ⟨(sticky_iff_local m).mp st, decode m, hf, ?_, ?_, ?_⟩
    · intro d hd
      funext s
      have e := hd (m.cold s) m.ref
      rw [m.sectionLaw] at e
      exact e.symm
    · intro s
      have e := dom (m.cold s)
      rw [m.sectionLaw] at e
      exact e
    · intro h xs ys hp
      rw [← hf _ m.ref, ← hf _ m.ref]
      exact ord h xs ys hp
  · rintro ⟨localRule, d, hf, _, safe, order⟩
    refine ⟨?_, (sticky_iff_local m).mpr localRule, ?_, ?_, ?_⟩
    · intro a b eq
      unfold serve
      rw [hf, hf, eq]
    · intro h xs ys hp
      unfold serve
      rw [hf, hf]
      exact order h xs ys hp
    · intro h
      unfold serve
      rw [hf, safe]
    · intro h r r'
      rw [hf, hf]

/-- [PROVED] Every sufficient statistic built from the live table maps to
    the output classes. Equality of outputs is the coarsest sound relation. -/
theorem coarsest_observation {T : Type} (u : S → T) (v : T → O)
    (hu : Factors m (fun s => v (u s))) (s t : S) (e : u s = u t) :
    decode m s = decode m t := by
  unfold decode serve
  rw [hu, hu, m.sectionLaw, m.sectionLaw]
  exact congrArg v e

/-- [DESIGN SPEC] An arbitrary observation-level safety contract. The first
    relation includes every protected non-safety step. The remaining sets
    specify mandatory veto and mandatory release, e.g. on overlap and last exit.
    No outputs at unregulated states are prescribed. -/
structure SafetyRule (H : Type) where
  protectedStep : H → H → Prop
  mandatory : H → Prop
  release : H → Prop

def Complies (rule : SafetyRule H) (v : H → Bool) : Prop :=
  (∀ a b, rule.protectedStep a b → v a = true → v b = true) ∧
  (∀ a, rule.mandatory a → v a = true) ∧ (∀ a, rule.release a → v a = false)

/-- [PROVED] Version for the minimal safety law, without a prescribed veto
    value for every survivor set. -/
theorem fundamental_minimal (rule : SafetyRule H) :
    (HotCold m ∧ Sticky m ∧ OrderIndependent m ∧
      Complies rule (fun h => m.veto (serve m h)) ∧ Parallel m) ↔
    (LocalRemoval m ∧ ∃ d : S → O, Factors m d ∧ (∀ d', Factors m d' → d' = d) ∧
      Complies rule (fun h => m.veto (d (m.live h))) ∧
      ∀ h (xs ys : List I), xs.Perm ys →
        d (m.live (advance m h (xs.map Event.enroll))) =
        d (m.live (advance m h (ys.map Event.enroll)))) := by
  constructor
  · rintro ⟨hc, st, ord, safe, par⟩
    have hf : Factors m (decode m) := by
      intro h r
      exact (par h r m.ref).trans (hc h _ (m.sectionLaw _).symm)
    refine ⟨(sticky_iff_local m).mp st, decode m, hf, ?_, ?_, ?_⟩
    · intro d hd
      funext s
      have e := hd (m.cold s) m.ref
      rw [m.sectionLaw] at e
      exact e.symm
    · have e : (fun h => m.veto (serve m h)) =
          (fun h => m.veto (decode m (m.live h))) := by
        funext h
        exact congrArg m.veto (hf h m.ref)
      exact e ▸ safe
    · intro h xs ys hp
      rw [← hf _ m.ref, ← hf _ m.ref]
      exact ord h xs ys hp
  · rintro ⟨localRule, d, hf, _, safe, order⟩
    refine ⟨?_, (sticky_iff_local m).mpr localRule, ?_, ?_, ?_⟩
    · intro a b eq
      unfold serve
      rw [hf, hf, eq]
    · intro h xs ys hp
      unfold serve
      rw [hf, hf]
      exact order h xs ys hp
    · have e : (fun h => m.veto (serve m h)) = (fun h => m.veto (d (m.live h))) := by
        funext h
        exact congrArg m.veto (hf h m.ref)
      rw [e]
      exact safe
    · intro h r r'
      rw [hf, hf]

/-- [PROVED] A projection of the audit state that predicts every future
    observation must refine continuation equivalence. -/
def FutureEq (a b : H) : Prop :=
  ∀ es : List (Event I), serve m (advance m a es) = serve m (advance m b es)

theorem future_congruence (a b : H) (h : FutureEq m a b) (e : Event I) :
    FutureEq m (m.step a e) (m.step b e) := fun es => h (e::es)

theorem predictive_minimality {T : Type} (project : H → T)
    (next : T → Event I → T) (out : T → O)
    (step : ∀ a e, project (m.step a e) = next (project a) e)
    (observe : ∀ a, serve m a = out (project a))
    (a b : H) (he : project a = project b) : FutureEq m a b := by
  intro es
  induction es generalizing a b with
  | nil =>
    change serve m a = serve m b
    rw [observe, observe, he]
  | cons e es ih =>
    exact ih (m.step a e) (m.step b e) (by rw [step, step, he])

end Behavior

section Locality
variable {W D B Slot : Type}

/-- [DESIGN SPEC] Context is a list of other revocable records. w is fixed.
    This requirement observes the compiled slot, not just the served output. -/
def ZeroBlast (compile : W → D → List B → Slot) : Prop :=
  ∀ w d pre x post, compile w d (pre ++ x::post) = compile w d (pre ++ post)

theorem necessity_own_route_for_zero_blast (compile : W → D → List B → Slot) :
    ZeroBlast compile ↔ ∃ F : W → D → Slot, ∀ w d ctx, compile w d ctx = F w d := by
  constructor
  · intro hz
    refine ⟨fun w d => compile w d [], ?_⟩
    intro w d ctx
    induction ctx with
    | nil => rfl
    | cons x xs ih => exact (hz w d [] x xs).trans ih
  · rintro ⟨F,h⟩ w d pre x post
    rw [h,h]

/-- [PROVED] A Boolean cache alone cannot delete even a known active veto. -/
theorem necessity_safety_not_boolean_or :
    ¬ ∃ eraseOne : Bool → Bool, ∀ other : Bool, eraseOne (true || other) = other := by
  rintro ⟨e,h⟩
  have a : e true = false := h false
  have b : e true = true := h true
  rw [a] at b
  contradiction

/-- [PROVED] With anonymous valid single-decrement updates, different
    multiplicities require distinct states, regardless of hidden redundancy. -/
theorem anonymous_counts_injective {A : Type} (state : Nat → A) (pop : A → A)
    (out : A → Bool) (zero : out (state 0) = false)
    (pos : ∀ n, out (state (n+1)) = true) (step : ∀ n, pop (state (n+1)) = state n)
    (a b : Nat) (e : state a = state b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => have h := congrArg out e; rw [zero, pos] at h; contradiction
  | succ a ih =>
    cases b with
    | zero => have h := congrArg out e; rw [zero, pos] at h; contradiction
    | succ b =>
      have h := congrArg pop e
      rw [step, step] at h
      exact congrArg Nat.succ (ih b h)

theorem count_cancel (n : Nat) : n + 1 - 1 = n := by omega

end Locality


/-! [PROVED] A concrete countermodel to implementation uniqueness.
    Two content keys interact, two safety keys overlap, and consolidation
    toggles a private bit. Enrollment order is quantified over all lists. -/
namespace Example

inductive Key where | a | b | u | v
  deriving DecidableEq

structure Audit where
  seen : Key → Bool
  banned : Key → Bool
  phase : Bool

abbrev View := Key → Bool
def live (h : Audit) (k : Key) : Bool := h.seen k && !h.banned k
def cold (s : View) : Audit := ⟨s, fun _ => false, false⟩
def put (s : View) (k : Key) : View := fun i => s i || decide (k = i)

def step (h : Audit) : Event Key → Audit
  | .enroll k => {h with seen := put h.seen k}
  | .excise k => {h with banned := put h.banned k}
  | .consolidate => {h with phase := !h.phase}

def required (s : View) : Bool := s .u || s .v
def slotA (s : View) : Bool := s .a && s .b
def output (s : View) : Bool × Bool := (required s, !required s && slotA s)

def demo : Machine Audit View Key Nat (Bool × Bool) where
  live := live
  cold := cold
  sectionLaw := by intro s; funext i; simp [live, cold]
  present := fun s => s
  blocked := Audit.banned
  step := step
  run := fun h _ => output (live h)
  ref := 0
  veto := Prod.fst
  required := required

theorem commute_enroll (x y : Key) (h : Audit) :
    step (step h (.enroll x)) (.enroll y) = step (step h (.enroll y)) (.enroll x) := by
  have e : put (put h.seen x) y = put (put h.seen y) x := by
    funext i
    unfold put
    cases h.seen i <;> cases decide (x = i) <;> cases decide (y = i) <;> rfl
  simp only [step, e]

theorem perm_enroll (h : Audit) {xs ys : List Key} (p : xs.Perm ys) :
    advance demo h (xs.map Event.enroll) = advance demo h (ys.map Event.enroll) := by
  change (xs.map Event.enroll).foldl step h = (ys.map Event.enroll).foldl step h
  induction p generalizing h with
  | nil => rfl
  | cons x _ ih => exact ih (step h (.enroll x))
  | swap x y xs => simp only [List.map_cons, List.foldl_cons, commute_enroll x y]
  | trans _ _ i j => exact (i h).trans (j h)

theorem demo_local : LocalRemoval demo := by
  refine ⟨?_, ?_, ?_⟩
  · intro h i
    change put h.banned i i = true
    simp [put]
  · intro h i e hb
    change h.banned i = true at hb
    change (step h e).banned i = true
    cases e <;> simp [step, put, hb]
  · intro h i hb
    change h.banned i = true at hb
    change live h i = false
    simp [live, hb]

theorem demo_valid : AxiomsHold demo := by
  refine ⟨?_, (sticky_iff_local _).mpr demo_local, ?_, fun _ => rfl, fun _ _ _ => rfl⟩
  · intro x y h
    exact congrArg output h
  · intro h xs ys p
    rw [perm_enroll h p]

def empty : Audit := cold (fun _ => false)
def onlyA : Audit := step empty (.enroll .a)
def both : Audit := step onlyA (.enroll .b)
def alarm : Audit := step (step both (.enroll .u)) (.enroll .v)

theorem live_collision :
    ∃ a b, a ≠ b ∧ demo.live a = demo.live b ∧ serve demo a = serve demo b := by
  apply necessity_two_world_non_injective demo demo_valid.1 demo_valid.2.1 empty .a rfl
  funext k
  rfl

theorem no_inflationary_audit_order :
    ¬ ∃ le : Audit → Audit → Prop, (∀ x y, le x y → le y x → x = y) ∧
      ∀ h, le h (step h .consolidate) := by
  rintro ⟨le, anti, inc⟩
  have h := anti empty (step empty .consolidate) (inc _) (inc (step empty .consolidate))
  have e : false = true := congrArg Audit.phase h
  contradiction

theorem nonvacuity_witness :
    NormalForm demo ∧
    serve demo onlyA = (false,false) ∧ serve demo both = (false,true) ∧
    serve demo alarm = (true,false) ∧
    serve demo (step alarm (.excise .u)) = (true,false) ∧
    serve demo (step (step alarm (.excise .u)) (.excise .v)) = (false,true) ∧
    slotA (live both) ≠ slotA (live (step both (.excise .b))) ∧
    live (step (step onlyA (.excise .a)) (.enroll .a)) .a = false := by
  exact ⟨(fundamental_theorem_of_continual_learning demo).mp demo_valid, rfl, rfl, rfl,
    rfl, rfl, by decide, rfl⟩

end Example


/-! [PROVED] Tools for the uniform wire lower bound in the accompanying proof.
    plus and minus append the extreme finite values. Commutation follows from
    the common associative, commutative merge. -/
namespace Wire

def iter {A : Type} (f : A → A) : Nat → A → A
  | 0, a => a
  | n+1, a => f (iter f n a)

theorem iter_add {A : Type} (f : A → A) (n k : Nat) (a : A) :
    iter f (n+k) a = iter f k (iter f n a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, iter, iter, ih]

theorem translate_back {A : Type} (plus minus : A → A)
    (comm : ∀ x, minus (plus x) = plus (minus x)) (s : A)
    (stable : minus (plus s) = s) (n d : Nat) :
    iter minus d (iter plus (n+d) s) = iter plus n s := by
  have one (k : Nat) : minus (plus (iter plus k s)) = iter plus k s := by
    induction k with
    | zero => exact stable
    | succ k ih => rw [iter, comm (plus _), ih]
  have step (k : Nat) (x : A) : iter minus (k+1) x = iter minus k (minus x) := by
    rw [Nat.add_comm, iter_add]
    rfl
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [step, ← Nat.add_assoc]
    change iter minus d (minus (plus (iter plus (n+d) s))) = _
    rw [one, ih]

set_option exponentiation.threshold 512 in
theorem fixed_width_numbers :
    2^293 < 2 * ((2^24-1)*2^253) * 39307 ∧
    2 * ((2^24-1)*2^253) * 65536 + 5 ≤ 2^294 ∧
    2^277 < 2 * ((2^8-1)*2^253) * 39282 ∧
    2 * ((2^8-1)*2^253) * 65536 + 5 ≤ 2^278 ∧
    2^287 < 2 * ((2^24-1)*2^253) * 600 ∧
    2 * ((2^24-1)*2^253) * 1024 + 5 ≤ 2^288 ∧
    2^271 < 2 * ((2^8-1)*2^253) * 574 ∧
    2 * ((2^8-1)*2^253) * 1024 + 5 ≤ 2^272 := by decide

end Wire

/-! [PROVED] Necessity of cancellation when a fixed contribution is erased
    locally on every translated state. The converse uses an explicit choice
    of representatives only if one wants a total deletion function. -/
theorem translation_injective {A : Type} (add : A → A → A)
    (drop : A → A → A) (erase : ∀ a b, drop (add a b) b = a)
    (x y d : A) (eq : add x d = add y d) : x = y := by
  calc
    x = drop (add x d) d := (erase x d).symm
    _ = drop (add y d) d := congrArg (fun z => drop z d) eq
    _ = y := erase y d

/-! [PROVED] Connection to residual-only replay. -/

def Tree.mapInt (g : Int → Int) : Tree → Tree
  | .leaf x => .leaf (g x)
  | .join a b => .join (a.mapInt g) (b.mapInt g)

theorem rebuild_mapped (t : Tree) (g : Int → Int) (n : Nat)
    (fits : ∀ x ∈ t.leaves, tail n (g x) = 0) :
    rebuild (t.mapInt g) n = t.reduce g := by
  have z : (t.mapInt g).reduce (tail n) = 0 := by
    induction t with
    | leaf x => exact fits x (by simp [Tree.leaves])
    | join l r i j =>
      simp only [Tree.leaves, List.mem_append] at fits
      rw [Tree.mapInt, Tree.reduce, i (fun x h => fits x (.inl h)),
        j (fun x h => fits x (.inr h)), Int.add_zero]
  have e : (t.mapInt g).reduce id = t.reduce g := by
    clear z fits
    induction t with
    | leaf x => rfl
    | join l r i j => simp only [Tree.mapInt, Tree.reduce, i, j]
  simpa only [z, Int.mul_zero, Int.add_zero, e] using rebuild_exact (t.mapInt g) n

def residual (d x : Int) := x - d*high d x

theorem remainder_digits (x : Int) (s : Nat) (hs : s ≤ 230) :
    tail ((s+49)/48) (residual (2^s) x) = 0 := by
  let n := (s+49)/48
  have h := high_error (Int.pow_pos (by decide) : (0 : Int) < 2^s) x
  have p : s ≤ 48*n-2 := by unfold n; omega
  have lim := Nat.pow_le_pow_right (n := 2) (by decide) p
  have lim' : (2:Int)^s ≤ 2^(48*n-2) := by exact_mod_cast lim
  change tail n (residual (2^s) x) = 0
  unfold residual
  have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by unfold n; omega
  rcases hn with hn|hn|hn|hn|hn
  all_goals (rw [hn] at lim' ⊢; simp only [tail, carry]; omega)

theorem replay_exact (d : Int) (t : Tree) :
    d * t.reduce (high d) + t.reduce (residual d) = t.reduce id := by
  induction t with
  | leaf x => simp [Tree.reduce, residual]; omega
  | join l r i j => simp only [Tree.reduce, Int.mul_add]; omega

theorem packed_protocol (t : Tree) (f s n : Nat) (nz : Bool)
    (hs : s ≤ 230) (fits : ∀ x ∈ t.leaves, tail n (high (2^s) x) = 0) :
    let d : Int := 2^s
    let c := d * rebuild (t.mapInt (high d)) n
    let low := rebuild (t.mapInt (residual d)) ((s+49)/48)
    rneBits f nz (if exact_window_cert f c (radius d t.leaves) then c else c+low) =
      rneBits f nz (t.reduce id) := by
  dsimp only
  rw [rebuild_mapped _ _ _ fits, rebuild_mapped _ _ _ (fun x _ => remainder_digits x s hs)]
  split
  · exact mw_e5_exact_early_exit_soundness _ _ (Int.pow_pos (by decide)) _ (by assumption)
  · rw [replay_exact]

theorem top_fits (x : Int) (w s : Nat) (hw : w = 47 ∨ w = 94)
    (hx : -(2^(w+s)) < x ∧ x < 2^(w+s)) :
    tail (if w = 47 then 1 else 2) (high (2^s) x) = 0 := by
  have hd : (0:Int) < 2^s := Int.pow_pos (by decide)
  rw [Int.pow_add] at hx
  have hh : -(2^w) < high (2^s) x ∧ high (2^s) x < 2^w := by
    unfold high
    have hw' : (0:Int) < 2^w := Int.pow_pos (by decide)
    split
    · have hi := (Int.ediv_lt_iff_lt_mul hd).mpr (show -x < 2^w * 2^s by omega)
      have lo := Int.ediv_nonneg (show 0 ≤ -x by omega) (Int.le_of_lt hd)
      omega
    · have hi := (Int.ediv_lt_iff_lt_mul hd).mpr hx.2
      have lo := Int.ediv_nonneg (show 0 ≤ x by omega) (Int.le_of_lt hd)
      omega
  rcases hw with rfl | rfl
  · simp only [ite_true, tail, carry]
    omega
  · exact two_suffice _ hh

/-- [PROVED] Finite lattice pipeline, at either window width. h is a block
    upper bound on magnitude bit length, e.g. p + (maxBiasedExponent - 1).
    Size is only needed for the separate signed hardware range theorem. -/
theorem mw_e5_end_to_end (t : Tree) (f h w : Nat) (nz : Bool)
    (hw : w = 47 ∨ w = 94) (hh : h ≤ 277)
    (input : ∀ x ∈ t.leaves, -(2^h) < x ∧ x < 2^h) :
    let s := h-w
    let d : Int := 2^s
    let c := d * rebuild (t.mapInt (high d)) (if w = 47 then 1 else 2)
    let low := rebuild (t.mapInt (residual d)) ((s+49)/48)
    rneBits f nz (if exact_window_cert f c (radius d t.leaves) then c else c+low) =
      rneBits f nz (t.reduce id) := by
  refine packed_protocol t f (h-w) _ nz (by omega) ?_
  intro x hx
  apply top_fits x w (h-w) hw
  have lim : (2:Int)^h ≤ 2^(w+(h-w)) := by
    exact_mod_cast (Nat.pow_le_pow_right (n := 2) (i := h) (j := w+(h-w)) (by decide) (by omega))
  have hi := input x hx
  omega

#print axioms mw_e5_end_to_end
#print axioms packed_protocol
#print axioms mw_e5_exact_early_exit_soundness
#print axioms mw_e5_wrap_free_65536_leaves
#print axioms adaptive_tree_invariant
#print axioms six_limb_fallback
#print axioms midpoint_obstruction
#print axioms necessity_two_world_non_injective
#print axioms necessity_safety_not_boolean_or
#print axioms anonymous_counts_injective
#print axioms necessity_own_route_for_zero_blast
#print axioms fundamental_minimal
#print axioms predictive_minimality
#print axioms fundamental_theorem_of_continual_learning
#print axioms Example.nonvacuity_witness
#print axioms Example.no_inflationary_audit_order
#print axioms Wire.translate_back
#print axioms Wire.fixed_width_numbers

end Maxwell

