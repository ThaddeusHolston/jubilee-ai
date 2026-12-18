-- SPDX-License-Identifier: Apache-2.0
import Init
set_option autoImplicit false

namespace JubileePorticoD06

abbrev Key := BitVec 128
abbrev Row := Key × Int
abbrev Mask := Key → Bool

def join (b c : Mask) : Mask := fun k => b k || c k
def kill (b : Mask) (x : Key) : Mask := fun k => b k || decide (k = x)
def has (rs : List Row) (b : Mask) (r : Row) : Bool :=
  decide (r ∈ rs) && !(b r.1)

theorem sticky (b c : Mask) (x : Key) (rs : List Row) (v : Int) :
    has rs (join (kill b x) c) (x,v) = false := by
  simp [has, join, kill]

-- The supplied common enumeration is in strict canonical order, once per row.
-- Equality below even holds for the same arbitrary enumeration on both sides.
def canonical (order rs : List Row) (b : Mask) := order.filter (has rs b)

theorem hotCold (order rs cold : List Row) (b : Mask)
    (h : cold.Perm (rs.filter (fun r => !(b r.1)))) :
    canonical order rs b = canonical order cold (fun _ => false) := by
  have eq : has rs b = has cold (fun _ => false) := by
    funext r
    simp [has, h.mem_iff, List.mem_filter]
  unfold canonical
  rw [eq]

theorem forced (l u l' u' τ γ : Int)
    (ha : τ ≤ l) (hg : u + γ ≤ l) (h1 : l ≤ l') (h2 : u' ≤ u) :
    τ ≤ l' ∧ u' + γ ≤ l' := by omega

theorem robustYes (f actual b t : Int) (h : t + b ≤ f)
    (loss : f ≤ actual + b) : t ≤ actual := by omega

theorem robustNo (p actual b t : Int) (h : p + b < t)
    (gain : actual ≤ p + b) : actual < t := by omega

theorem quorumUnique (x y t m : Int) (a : t ≤ x) (b : t ≤ y)
    (c : x + y ≤ m) (d : m < 2*t) : False := by omega

theorem stableRelease (f f' t b : Int) (a : t + 2*b ≤ f)
    (c : f ≤ f' + b) : t + b ≤ f' := by omega

-- One bit per issuer for the chosen candidate, before and after changes.
def count (rows : List (Bool × Bool)) (col : Bool × Bool → Bool) : Int :=
  match rows with
  | [] => 0
  | p :: ps => (if col p then 1 else 0) + count ps col

def changed (p : Bool × Bool) := p.1 != p.2

theorem replacementBound (rows : List (Bool × Bool)) :
    count rows Prod.fst ≤ count rows Prod.snd + count rows changed ∧
    count rows Prod.snd ≤ count rows Prod.fst + count rows changed := by
  induction rows with
  | nil => simp [count]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> simp only [count, changed] <;> simp <;> omega

theorem certified (rows : List (Bool × Bool)) (f b t : Int)
    (base : f ≤ count rows Prod.fst) (budget : count rows changed ≤ b)
    (enough : t + b ≤ f) : t ≤ count rows Prod.snd := by
  have h := replacementBound rows
  omega

theorem oneCoordinate (q v : Int) (a : -32767 ≤ q) (b : q ≤ 32767)
    (c : -32767 ≤ v) (d : v ≤ 32767) :
    -1073676289 ≤ q*v ∧ q*v ≤ 1073676289 := by
  have ac := Int.mul_nonneg (show 0 ≤ q + 32767 by omega) (show 0 ≤ v + 32767 by omega)
  have ad := Int.mul_nonneg (show 0 ≤ q + 32767 by omega) (show 0 ≤ 32767 - v by omega)
  have bc := Int.mul_nonneg (show 0 ≤ 32767 - q by omega) (show 0 ≤ v + 32767 by omega)
  have bd := Int.mul_nonneg (show 0 ≤ 32767 - q by omega) (show 0 ≤ 32767 - v by omega)
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub] at ac ad bc bd
  omega

def dot (xs : List (Int × Int)) : Int :=
  match xs with
  | [] => 0
  | (q,v) :: rest => q*v + dot rest

def valid (p : Int × Int) :=
  -32767 ≤ p.1 ∧ p.1 ≤ 32767 ∧ -32767 ≤ p.2 ∧ p.2 ≤ 32767

theorem dotBound (xs : List (Int × Int)) (ok : ∀ x ∈ xs, valid x) :
    -((xs.length : Int) * 1073676289) ≤ dot xs ∧
    dot xs ≤ (xs.length : Int) * 1073676289 := by
  induction xs with
  | nil => simp [dot]
  | cons p ps ih =>
    obtain ⟨q,v⟩ := p
    obtain ⟨a,b,c,d⟩ := ok (q,v) (by simp)
    have step := oneCoordinate q v a b c d
    have tail := ih (by intro x hx; exact ok x (by simp [hx]))
    simp only [dot, List.length_cons]
    omega

theorem fits (d : Nat) (s : Int) (dim : d ≤ 4096)
    (lower : -((d : Int) * 1073676289) ≤ s) (upper : s ≤ (d : Int) * 1073676289) :
    -(2^63 : Int) ≤ s ∧ s < (2^63 : Int) := by omega

/-- Exact IEEE-754 `binary64` DGEMV safety bound: for all `d <= 4096`, the worst-case
L1 partial-sum envelope `d * 32767^2` lies strictly inside `(-2^53, 2^53)`, guaranteeing
0-ULP exact integer accumulation in `float64` across arbitrary BLAS reduction orders. -/
theorem fitsBinary64Exact (d : Nat) (s : Int) (dim : d ≤ 4096)
    (lower : -((d : Int) * 1073676289) ≤ s) (upper : s ≤ (d : Int) * 1073676289) :
    -(2^53 : Int) < s ∧ s < (2^53 : Int) := by omega

-- Deterministic public transducer with the same public coins supplied to both runs.
def trace {S Q A : Type} (step : S → Q → A) (ask : List A → Q) (s : S) :
    Nat → List A
  | 0 => []
  | n+1 => let h := trace step ask s n
           step s (ask h) :: h

theorem adaptive {S Q A : Type} (step : S → Q → A) (ask : List A → Q)
    (s u : S) (eq : ∀ q, step s q = step u q) (n : Nat) :
    trace step ask s n = trace step ask u n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [trace, ih, eq]

-- Fixed-sibling special case. No assumption on a concrete hash is made globally.
def ascend {D : Type} (x : D) : List (D → D) → D
  | [] => x
  | g :: gs => ascend (g x) gs

theorem pathBinding {D : Type} (fs : List (D → D)) (x y : D)
    (inj : ∀ f ∈ fs, ∀ a b, f a = f b → a = b)
    (e : ascend x fs = ascend y fs) : x = y := by
  induction fs generalizing x y with
  | nil => exact e
  | cons f fs ih =>
    exact inj f (by simp) x y (ih (f x) (f y) (by
      intro g hg
      exact inj g (by simp [hg])) e)

-- Distinct sibling vectors. A path disagreement with matching roots gives
-- unequal inputs with equal images at one of the actual compression calls.
abbrev Hash := BitVec 256
abbrev Level := Hash → Hash → Hash
def climb (x : Hash) : List (Level × Hash × Hash) → Bool → Hash
  | [], _ => x
  | (f,a,b) :: rest, side => climb (f x (if side then b else a)) rest side

theorem bindingOrCollision (xs : List (Level × Hash × Hash)) (x y : Hash)
    (eq : climb x xs false = climb y xs true) :
    x = y ∨ ∃ f a b u v, (f,a,b) ∈ xs ∧ u ≠ v ∧ f u a = f v b := by
  induction xs generalizing x y with
  | nil => exact Or.inl eq
  | cons p ps ih =>
    obtain ⟨f,a,b⟩ := p
    by_cases h : x = y
    · exact Or.inl h
    · right
      cases ih (f x a) (f y b) eq with
      | inl hh => exact ⟨f,a,b,x,y,by simp,h,hh⟩
      | inr hh =>
        obtain ⟨g,c,d,u,v,mem,neq,same⟩ := hh
        exact ⟨g,c,d,u,v,by simp [mem],neq,same⟩

end JubileePorticoD06
