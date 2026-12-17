import Init

/-!
# V8-M33 — O6: pure-Init sharp 294-bit uniform wire certificate and the exact
# worst-case bounded-distortion law `n ≤ k (2r + 1)`

Jubilee AI v8.0 (*Operation Omega Optimality*), Stage-2 miner `V8-M33`, Pillar O6.
Backend: pure `Init`, Lean 4.36.0. No Mathlib, no proof holes, no custom axioms, no
compiler-trusted evaluation, no implementation overrides. Every `decide` below is checked by
the kernel (big `Nat` literals use the kernel's GMP-accelerated `Nat` operations).

Synthesised from the two Stage-1 seeds of Wall 6 (`V8-C06` pure-Init Part B and `V8-A06`
Mathlib `wire_sandwich` / `wire_witnesses`); the Mathlib pigeonhole used by `V8-A06` is
replaced here by a self-contained `List.Nodup` length argument.

## Part 1 — width certificates
* `pigeon`, `collision`, `lossless_fails`: injections cannot shrink a finite type, so one
  code short forces a collision and every encoder/decoder pair mis-decodes some input.
* `WidthCert D U b` and `widthCert_sharp` (`Upper == Lower`): `D` separated states need at
  least `b` bits, and `b` bits carry all `U` code states one-to-one.
* `wire294_*`: the kernel-decided Binary32 instance. Every 293-bit uniform wire collides on
  the `D294` separated states, 294 bits embed all `U294` states, and the explicit reachable
  pair `1`, `2^293 + 1` collides under 293-bit truncation.

## Part 2 — worst-case bounded distortion
* `distortion_exact_iff`: `k` reconstruction points with worst-case error `≤ r` cover `n`
  consecutive inputs **iff** `n ≤ k (2r + 1)`; `r = 0` is lossless coding (`n ≤ k`).

## Scope (Proverbs 30 honesty, zero overclaim)
* `D294 = 72000 · M32` and `U294 = 2 · (65536 · M32) + 5` with `M32 = (2^24 - 1) · 2^253` are
  **imported constants** (the separated-state count and exact code space of the v7
  `Binary32WireMinimax` baseline). This module proves the counting/width law *for these
  numbers*; it does **not** re-prove that the Binary32 machine tests force `D294` pairwise
  separated states. That fact lives in the baseline and is out of scope here.
* "Uniform wire" means a fixed-width code `Fin D → Fin (2^w)`. Variable-length or
  side-information schemes are out of scope (side information is counted as wire bits).
* The distortion law is for inputs `0, …, n-1` on the integer line, absolute error, worst
  case over every input, reconstructions anywhere in `ℕ`. Average-case/entropy rates and
  other metrics are not claimed.
-/

set_option autoImplicit false
-- Kernel-decided 293/294-bit literals need exponents above the default elaborator threshold.
set_option exponentiation.threshold 512

namespace JubileeV8.M33

/-! ## Part 1 — pigeonhole, collision, lossless failure -/

/-- **Pigeonhole.** An injection `Fin n → Fin k` forces `n ≤ k`. -/
theorem pigeon {n k : Nat} (f : Fin n → Fin k) (h : ∀ x y, f x = f y → x = y) : n ≤ k := by
  have nd : ((List.finRange n).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp (fun {a b} ne he => ne (h a b he))
  have sub : (List.finRange n).map f ⊆ List.finRange k :=
    fun _ _ => List.mem_finRange _
  simpa using nd.length_le_of_subset sub

/-- **Collision.** Fewer codes than inputs force two distinct inputs onto one code. -/
theorem collision {n k : Nat} (hk : k < n) (f : Fin n → Fin k) : ∃ x y, x ≠ y ∧ f x = f y :=
  Classical.byContradiction fun hne =>
    Nat.lt_irrefl k (Nat.lt_of_lt_of_le hk (pigeon f fun x y e =>
      Classical.byContradiction fun hxy => hne ⟨x, y, hxy, e⟩))

/-- **Lossless recovery fails one code short.** Every encoder/decoder pair into fewer codes
than inputs mis-decodes some input. -/
theorem lossless_fails {n k : Nat} (hk : k < n) (enc : Fin n → Fin k) (dec : Fin k → Fin n) :
    ∃ x, dec (enc x) ≠ x := by
  obtain ⟨x, y, hxy, e⟩ := collision hk enc
  refine Classical.byContradiction fun hne => hxy ?_
  have hx : dec (enc x) = x := Classical.byContradiction fun h => hne ⟨x, h⟩
  have hy : dec (enc y) = y := Classical.byContradiction fun h => hne ⟨y, h⟩
  calc x = dec (enc x) := hx.symm
    _ = dec (enc y) := by rw [e]
    _ = y := hy

/-- **Lossless recovery succeeds at the threshold.** With `0 < n ≤ k` codes an exact
encoder/decoder pair exists, so `lossless_fails` is sharp. (`0 < n` is needed: for `n = 0`
and `k > 0` there is no decoder `Fin k → Fin 0` at all.) -/
theorem lossless_exact {n k : Nat} (hn : 0 < n) (hk : n ≤ k) :
    ∃ (enc : Fin n → Fin k) (dec : Fin k → Fin n), ∀ x, dec (enc x) = x := by
  refine ⟨Fin.castLE hk, fun c => ⟨min c.val (n - 1), by omega⟩, fun x => ?_⟩
  apply Fin.ext
  show min x.val (n - 1) = x.val
  have := x.isLt
  omega

/-! ## Part 1 — composable width certificates -/

/-- A width certificate: `D` states must be separated, an exact code with `U` states exists,
`2^(b-1) < D` (one bit fewer is too few) and `U ≤ 2^b` (`b` bits suffice). -/
structure WidthCert (D U b : Nat) : Prop where
  sep : 2 ^ (b - 1) < D
  fits : U ≤ 2 ^ b
  pos : 1 ≤ b

/-- **Width sharpness (`Upper == Lower`).** Every injective uniform wire for the `D`
separated states needs at least `b` bits, and `b` bits carry all `U` code states injectively. -/
theorem widthCert_sharp {D U b : Nat} (c : WidthCert D U b) :
    (∀ w (f : Fin D → Fin (2 ^ w)), (∀ x y, f x = f y → x = y) → b ≤ w) ∧
    (∃ g : Fin U → Fin (2 ^ b), ∀ x y, g x = g y → x = y) := by
  refine ⟨fun w f inj => ?_, ⟨fun x => Fin.castLE c.fits x, fun x y e => ?_⟩⟩
  · have hp := pigeon f inj
    refine Nat.le_of_not_lt fun hlt => ?_
    have hw := Nat.pow_le_pow_right (n := 2) (by decide) (show w ≤ b - 1 by omega)
    have hs := c.sep
    omega
  · have h : (Fin.castLE c.fits x).val = (Fin.castLE c.fits y).val := congrArg Fin.val e
    exact Fin.ext h

/-- **Width certificate, collision form.** Every `(b-1)`-bit uniform wire collides on the
separated states. -/
theorem widthCert_collides {D U b : Nat} (c : WidthCert D U b) (f : Fin D → Fin (2 ^ (b - 1))) :
    ∃ x y, x ≠ y ∧ f x = f y :=
  collision c.sep f

/-- **Converse / obstruction countermodel: the separation hypothesis is necessary.**
Drop `sep` (take a single state, `D = 1`): keeping `fits` and `pos` for `b = 294`, the
294-bit lower bound is false, because a `0`-bit wire is already injective. -/
theorem widthCert_sep_necessary :
    (294 ≤ 2 ^ 294 ∧ 1 ≤ 294) ∧ ¬ (2 ^ (294 - 1) < 1) ∧
    ¬ (∀ w (f : Fin 1 → Fin (2 ^ w)), (∀ x y, f x = f y → x = y) → 294 ≤ w) := by
  refine ⟨⟨by decide, by decide⟩, by decide, fun h => ?_⟩
  have := h 0 (fun _ => ⟨0, by decide⟩) (fun x y _ => Fin.ext (by have := x.isLt; have := y.isLt; omega))
  omega

/-! ## Part 1 — the kernel-decided 294-bit Binary32 uniform wire -/

/-- Lattice magnitude bound of `Binary32WireMinimax` (units of `2^-149`). Imported constant. -/
def M32 : Nat := (2 ^ 24 - 1) * 2 ^ 253
/-- Separated states forced by the Binary32 machine tests (imported count, see Scope). -/
def D294 : Nat := 72000 * M32
/-- Exact code space of the uniform 294-bit machine (`2 · cap 65536 + 5`). -/
def U294 : Nat := 2 * (65536 * M32) + 5

/-- **Witness 1 (294-bit numeric sandwich).** `2^293 < D294 < U294 ≤ 2^294`, decided by the
kernel. -/
theorem wire294_numeric_witness : 2 ^ 293 < D294 ∧ D294 < U294 ∧ U294 ≤ 2 ^ 294 := by
  decide

/-- **The 294-bit wire certificate.** -/
theorem wire294_cert : WidthCert D294 U294 294 := ⟨by decide, by decide, by decide⟩

/-- **Every 293-bit uniform wire collides** on the `D294` separated states. -/
theorem wire294_sharp_293_collides (f : Fin D294 → Fin (2 ^ 293)) : ∃ x y, x ≠ y ∧ f x = f y :=
  widthCert_collides wire294_cert f

/-- **294 bits embed all `U294` code states one-to-one.** -/
theorem wire294_sharp_294_embeds : ∃ g : Fin U294 → Fin (2 ^ 294), ∀ x y, g x = g y → x = y :=
  (widthCert_sharp wire294_cert).2

/-- **294 bits are necessary** for any injective uniform wire on the separated states. -/
theorem wire294_sharp_lower (w : Nat) (f : Fin D294 → Fin (2 ^ w))
    (inj : ∀ x y, f x = f y → x = y) : 294 ≤ w :=
  (widthCert_sharp wire294_cert).1 w f inj

/-- The separated states sit inside the 294-bit code space, so the same 294-bit wire is also
injective on the `D294` states: the bound `294` is attained, not merely approached. -/
theorem wire294_attained : ∃ g : Fin D294 → Fin (2 ^ 294), ∀ x y, g x = g y → x = y := by
  obtain ⟨g, hg⟩ := wire294_sharp_294_embeds
  refine ⟨fun x => g (Fin.castLE (Nat.le_of_lt wire294_numeric_witness.2.1) x), fun x y e => ?_⟩
  have h := congrArg Fin.val (hg _ _ e)
  exact Fin.ext h

/-- **294-bit sharpness (combined).** Lower bound `294`, attained at `294`, every `293`-bit
wire collides. -/
theorem wire294_sharp :
    (∀ w (f : Fin D294 → Fin (2 ^ w)), (∀ x y, f x = f y → x = y) → 294 ≤ w) ∧
    (∃ g : Fin U294 → Fin (2 ^ 294), ∀ x y, g x = g y → x = y) ∧
    (∀ f : Fin D294 → Fin (2 ^ 293), ∃ x y, x ≠ y ∧ f x = f y) :=
  ⟨wire294_sharp_lower, wire294_sharp_294_embeds, wire294_sharp_293_collides⟩

/-- The naive 293-bit truncation wire `x ↦ x mod 2^293`. -/
def trunc293 (x : Fin D294) : Fin (2 ^ 293) := ⟨x.val % 2 ^ 293, Nat.mod_lt _ (Nat.two_pow_pos 293)⟩

/-- The 294-bit truncation wire `x ↦ x mod 2^294` on the full code space. -/
def trunc294 (x : Fin U294) : Fin (2 ^ 294) := ⟨x.val % 2 ^ 294, Nat.mod_lt _ (Nat.two_pow_pos 294)⟩

/-- **Witness 2 (reachable 293-bit truncation collision).** The explicit separated states
`1` and `2^293 + 1` both lie below `D294`, are distinct, and the 293-bit truncation sends both
to `1`. -/
theorem reachable_293bit_truncation_pair :
    ∃ x y : Fin D294, x.val = 1 ∧ y.val = 2 ^ 293 + 1 ∧ x ≠ y ∧
      trunc293 x = trunc293 y ∧ (trunc293 x).val = 1 := by
  refine ⟨⟨1, by decide⟩, ⟨2 ^ 293 + 1, by decide⟩, rfl, rfl, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Fin.val h
    simp at this
  · apply Fin.ext
    show 1 % 2 ^ 293 = (2 ^ 293 + 1) % 2 ^ 293
    decide
  · show 1 % 2 ^ 293 = 1
    decide

/-- **A second reachable pair.** `0` and `2^293` both truncate to `0`. -/
theorem reachable_293bit_truncation_pair_zero :
    ∃ x y : Fin D294, x.val = 0 ∧ y.val = 2 ^ 293 ∧ x ≠ y ∧ trunc293 x = trunc293 y := by
  refine ⟨⟨0, by decide⟩, ⟨2 ^ 293, by decide⟩, rfl, rfl, ?_, ?_⟩
  · intro h
    have := congrArg Fin.val h
    simp at this
  · apply Fin.ext
    show 0 % 2 ^ 293 = 2 ^ 293 % 2 ^ 293
    decide

/-- **294-bit truncation is collision-free** on all `U294` states (it is the identity there). -/
theorem trunc294_injective (x y : Fin U294) (e : trunc294 x = trunc294 y) : x = y := by
  have hU : U294 ≤ 2 ^ 294 := wire294_numeric_witness.2.2
  have hx : x.val % 2 ^ 294 = x.val := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hU)
  have hy : y.val % 2 ^ 294 = y.val := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt hU)
  have h : x.val % 2 ^ 294 = y.val % 2 ^ 294 := congrArg Fin.val e
  exact Fin.ext (by rw [hx, hy] at h; exact h)

/-! ## Part 2 — exact worst-case bounded distortion `n ≤ k (2r + 1)` -/

/-- A `k`-word codebook with worst-case absolute error `≤ r` on inputs `0, …, n-1`. -/
def Codebook (n k r : Nat) : Prop :=
  ∃ (enc : Fin n → Fin k) (dec : Fin k → Nat),
    ∀ x : Fin n, x.val ≤ dec (enc x) + r ∧ dec (enc x) ≤ x.val + r

/-- Mixed-radix uniqueness: `m a + o = m b + p` with `o, p < m` forces `a = b` and `o = p`. -/
theorem mixed_radix_inj {m a b o p : Nat} (ho : o < m) (hp : p < m)
    (e : m * a + o = m * b + p) : a = b ∧ o = p := by
  have key : ∀ {a b o p : Nat}, o < m → m * a + o = m * b + p → ¬ a < b := by
    intro a b o p ho e hab
    have h := Nat.mul_le_mul (Nat.le_refl m) (show a + 1 ≤ b from hab)
    rw [Nat.mul_add, Nat.mul_one] at h
    generalize m * a = X at h e
    generalize m * b = Y at h e
    omega
  have h1 := key ho e
  have h2 := key hp e.symm
  have hab : a = b := by omega
  subst hab
  exact ⟨rfl, Nat.add_left_cancel e⟩

/-- **Distortion floor (lower bound).** A codebook of `k` reconstructions with error at most
`r` covers at most `k (2r + 1)` inputs. -/
theorem distortion_floor {n k r : Nat} (enc : Fin n → Fin k) (dec : Fin k → Nat)
    (ok : ∀ x : Fin n, x.val ≤ dec (enc x) + r ∧ dec (enc x) ≤ x.val + r) :
    n ≤ k * (2 * r + 1) := by
  have off : ∀ x : Fin n, x.val + r - dec (enc x) < 2 * r + 1 := by
    intro x
    have := ok x
    omega
  have bound : ∀ x : Fin n,
      (2 * r + 1) * (enc x).val + (x.val + r - dec (enc x)) < k * (2 * r + 1) := by
    intro x
    have h1 := Nat.mul_le_mul (Nat.le_refl (2 * r + 1))
      (show (enc x).val + 1 ≤ k from (enc x).isLt)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 * r + 1) k] at h1
    have h2 := off x
    generalize (2 * r + 1) * (enc x).val = X at h1 ⊢
    generalize k * (2 * r + 1) = Y at h1 ⊢
    omega
  refine pigeon (fun x => ⟨(2 * r + 1) * (enc x).val + (x.val + r - dec (enc x)), bound x⟩) ?_
  intro x y e
  have ev : (2 * r + 1) * (enc x).val + (x.val + r - dec (enc x)) =
      (2 * r + 1) * (enc y).val + (y.val + r - dec (enc y)) := congrArg Fin.val e
  obtain ⟨h1, h2⟩ := mixed_radix_inj (off x) (off y) ev
  have hxy : enc x = enc y := Fin.ext h1
  have ox := ok x
  have oy := ok y
  rw [hxy] at h2 ox
  apply Fin.ext
  omega

/-- The explicit runtime encoder `x ↦ ⌊x / (2r+1)⌋` (requires `n ≤ k (2r+1)`). -/
def blockEnc {n k r : Nat} (h : n ≤ k * (2 * r + 1)) (x : Fin n) : Fin k :=
  ⟨x.val / (2 * r + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 (Nat.lt_of_lt_of_le x.isLt h)⟩

/-- The explicit runtime decoder `c ↦ (2r+1) c + r` (centre of block `c`). -/
def blockDec (r : Nat) (k : Nat) (c : Fin k) : Nat := (2 * r + 1) * c.val + r

/-- **Distortion achievability (upper bound).** `n ≤ k (2r + 1)` makes the explicit block
codebook `blockEnc` / `blockDec` meet worst-case error `≤ r`. -/
theorem distortion_achievable {n k r : Nat} (h : n ≤ k * (2 * r + 1)) (x : Fin n) :
    x.val ≤ blockDec r k (blockEnc h x) + r ∧ blockDec r k (blockEnc h x) ≤ x.val + r := by
  have hm : 0 < 2 * r + 1 := by omega
  have dm := Nat.div_add_mod x.val (2 * r + 1)
  have ml := Nat.mod_lt x.val hm
  show x.val ≤ (2 * r + 1) * (x.val / (2 * r + 1)) + r + r ∧
    (2 * r + 1) * (x.val / (2 * r + 1)) + r ≤ x.val + r
  generalize (2 * r + 1) * (x.val / (2 * r + 1)) = X at dm ⊢
  generalize x.val % (2 * r + 1) = R at dm ml
  omega

/-- **`V8-M33` exact two-sided distortion law (`Upper == Lower`).** A `k`-word codebook with
worst-case error `≤ r` on `n` inputs exists **iff** `n ≤ k (2r + 1)`. -/
theorem distortion_exact_iff (n k r : Nat) : Codebook n k r ↔ n ≤ k * (2 * r + 1) :=
  ⟨fun ⟨enc, dec, ok⟩ => distortion_floor enc dec ok,
   fun h => ⟨blockEnc h, blockDec r k, distortion_achievable h⟩⟩

/-- **Lossless specialisation (`r = 0`).** Exact reconstruction of `n` inputs with `k`
codewords is possible iff `n ≤ k`. -/
theorem distortion_lossless_iff (n k : Nat) : Codebook n k 0 ↔ n ≤ k := by
  rw [distortion_exact_iff]
  omega

/-- **Obstruction (one input past capacity).** No `k`-word, radius-`r` codebook covers
`k (2r + 1) + 1` inputs, for every `k` and `r`: the law's boundary is tight. -/
theorem distortion_one_past_fails (k r : Nat) : ¬ Codebook (k * (2 * r + 1) + 1) k r := by
  rw [distortion_exact_iff]
  omega

/-- **Minimal codebook size.** `⌈n / (2r+1)⌉` codewords suffice, and one fewer does not. -/
theorem distortion_min_codewords (n r : Nat) :
    Codebook n ((n + 2 * r) / (2 * r + 1)) r ∧
    ∀ k, k < (n + 2 * r) / (2 * r + 1) → ¬ Codebook n k r := by
  have hm : 0 < 2 * r + 1 := by omega
  refine ⟨(distortion_exact_iff _ _ _).2 ?_, fun k hk hc => ?_⟩
  · have dm := Nat.div_add_mod (n + 2 * r) (2 * r + 1)
    have ml := Nat.mod_lt (n + 2 * r) hm
    rw [Nat.mul_comm]
    generalize (2 * r + 1) * ((n + 2 * r) / (2 * r + 1)) = X at dm ⊢
    generalize (n + 2 * r) % (2 * r + 1) = R at dm ml
    omega
  · have hle := (distortion_exact_iff _ _ _).1 hc
    have hlt : (n + 2 * r) / (2 * r + 1) < k + 1 := by
      apply (Nat.div_lt_iff_lt_mul hm).2
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega

/-- **Witness 3 (distortion, `n = 10`, `r = 1`).** Ten inputs at worst-case error `1` need
exactly four codewords: four suffice, three do not. -/
theorem distortion_witness_n10_r1 : Codebook 10 4 1 ∧ ¬ Codebook 10 3 1 :=
  ⟨(distortion_exact_iff 10 4 1).2 (by decide),
    fun hx => absurd ((distortion_exact_iff 10 3 1).1 hx) (by decide)⟩

/-- **Witness 4 (explicit table, kernel-checked).** The concrete codebook
`enc x = ⌊x/3⌋`, `dec c = 3c + 1` on `Fin 10 → Fin 4` meets error `≤ 1` on every input. -/
theorem distortion_witness_table :
    ∀ x : Fin 10, x.val ≤ (3 * (x.val / 3) + 1) + 1 ∧ 3 * (x.val / 3) + 1 ≤ x.val + 1 ∧
      x.val / 3 < 4 := by
  decide

/-- **Countermodel: the radius is necessary.** The same `n = 10, k = 4` that works at
`r = 1` is impossible at `r = 0` (lossless needs `10` codewords). -/
theorem distortion_radius_necessary : Codebook 10 4 1 ∧ ¬ Codebook 10 4 0 ∧ Codebook 10 10 0 :=
  ⟨distortion_witness_n10_r1.1,
   fun h => absurd ((distortion_lossless_iff 10 4).1 h) (by decide),
   (distortion_lossless_iff 10 10).2 (by decide)⟩

/-- **O6 capstone for `V8-M33`.** The 294-bit wire is sharp (every 293-bit wire collides,
294 bits embed `U294`, an explicit reachable truncation pair collides) and the bounded
distortion law is exact, with the `n = 10, r = 1` witness. -/
theorem m33_capstone :
    (∀ f : Fin D294 → Fin (2 ^ 293), ∃ x y, x ≠ y ∧ f x = f y) ∧
    (∃ g : Fin U294 → Fin (2 ^ 294), ∀ x y, g x = g y → x = y) ∧
    (∃ x y : Fin D294, x ≠ y ∧ trunc293 x = trunc293 y) ∧
    (∀ n k r, Codebook n k r ↔ n ≤ k * (2 * r + 1)) ∧
    (Codebook 10 4 1 ∧ ¬ Codebook 10 3 1) := by
  refine ⟨wire294_sharp_293_collides, wire294_sharp_294_embeds, ?_, distortion_exact_iff,
    distortion_witness_n10_r1⟩
  obtain ⟨x, y, _, _, hne, he, _⟩ := reachable_293bit_truncation_pair
  exact ⟨x, y, hne, he⟩

end JubileeV8.M33

#print axioms JubileeV8.M33.widthCert_sharp
#print axioms JubileeV8.M33.widthCert_sep_necessary
#print axioms JubileeV8.M33.wire294_sharp
#print axioms JubileeV8.M33.wire294_sharp_293_collides
#print axioms JubileeV8.M33.reachable_293bit_truncation_pair
#print axioms JubileeV8.M33.trunc294_injective
#print axioms JubileeV8.M33.distortion_exact_iff
#print axioms JubileeV8.M33.distortion_min_codewords
#print axioms JubileeV8.M33.distortion_witness_n10_r1
#print axioms JubileeV8.M33.distortion_radius_necessary
#print axioms JubileeV8.M33.m33_capstone
