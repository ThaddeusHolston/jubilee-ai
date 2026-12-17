import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-!
# V8-M23 (Wall O4) — exact 0-bit Shannon secrecy of the masked 37-byte wire and the sharp
# 256-bit salt-length floor

Self-contained: imports only Mathlib modules (targeted, not the whole library). Standard axioms
only.

## Model (every scope assumption is explicit)
* A world `ω : Ω` is drawn from an arbitrary real prior `π` (any table with `∑ π = 1`).
* The public wire is `(hdr ω, w ω + s)`: a header `hdr ω : H` (in production: 5 bytes, opcode
  and sequence number) and a payload `w ω : G` masked by a salt `s` drawn uniformly from the
  finite additive group `G` (in production: `Bits 256`, the 32-byte XOR mask), independently of
  `ω`. Membership is an arbitrary feature `f : Ω → Y` of the world.
* Mutual information is Shannon's, in nats, of a finite joint table (`mutualInfo`).

## Results
§1 `hiding_zero_mutual_info`: `I(Membership; Wire) = 0` exactly whenever the header is
   independent of membership; `hiding_zero_mutual_info_fixed_header` /
   `wire37_zero_mutual_info`: for a fixed public header this holds for EVERY prior.
§2 `unsalted_one_bit_leak`: a deterministic (unsalted, v5-style) commitment that separates a
   fair pair leaks exactly `log 2` nats (`unsalted_leak_bits`: exactly 1 bit); `salt_reuse_leaks`.
§3 `shannon_salt_floor_support` / `shannon_salt_floor`: openable + hiding (even only at the level
   of supports) forces `|M| ≤ |S|`; `salt_floor_equality_bijective` (uniqueness at the floor);
   `salt_floor_sharp` (attained by masking on every finite group);
   `salt_256_bits_necessary`, `salt_256_bits_attained`, `salt_256_bits_necessary_and_attained`
   (`IsLeast`: `2^256` salt states are exactly minimal for a 256-bit payload).
§4 Countermodels: `short_salt_not_hiding(_countermodel)`, `openable_necessary_countermodel`,
   `empty_salt_countermodel`, `header_leak_countermodel`, `salt_256_cannot_hide_full_wire`
   (a 256-bit salt can NOT perfectly hide all 296 bits of the 37-byte wire: the 5 header bytes
   must be public and membership-independent).

## Honest scope
These are information-theoretic statements about XOR / group masking with a fresh, secret,
uniform salt. They say nothing about hash-based commitments (SHA-256 is at best
computationally hiding) and nothing about any field published next to the wire.
-/

set_option autoImplicit false

noncomputable section

open Finset

namespace V8M23

/-! ## §0 Mutual information of a finite joint table -/

/-- Row marginal of a joint table. -/
def rowM {X O : Type*} [Fintype O] (p : X → O → ℝ) (x : X) : ℝ := ∑ o, p x o

/-- Column marginal of a joint table. -/
def colM {X O : Type*} [Fintype X] (p : X → O → ℝ) (o : O) : ℝ := ∑ x, p x o

/-- Shannon mutual information (nats) of a joint table. Lean's total `log` and `/` give
`0 · log 0 = 0`, so zero cells contribute nothing. -/
def mutualInfo {X O : Type*} [Fintype X] [Fintype O] (p : X → O → ℝ) : ℝ :=
  ∑ x, ∑ o, p x o * Real.log (p x o / (rowM p x * colM p o))

/-- Independence of a joint table: it equals the product of its marginals. -/
def Indep {X O : Type*} [Fintype X] [Fintype O] (p : X → O → ℝ) : Prop :=
  ∀ x o, p x o = rowM p x * colM p o

/-- Independent tables carry exactly zero nats. -/
theorem mutualInfo_eq_zero_of_indep {X O : Type*} [Fintype X] [Fintype O]
    (p : X → O → ℝ) (h : Indep p) : mutualInfo p = 0 := by
  unfold mutualInfo
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun o _ => ?_
  rw [← h x o]
  by_cases hp : p x o = 0
  · simp [hp]
  · rw [div_self hp, Real.log_one, mul_zero]

/-! ## §1 The masked wire carries exactly zero bits of membership -/

/-- Joint law of (membership `f ω`, public wire `(hdr ω, w ω + s)`), with `ω ∼ π` and the salt
`s` uniform on `G`, independent of `ω`. -/
def wireJoint {Ω Y H G : Type*} [Fintype Ω] [Fintype G] [DecidableEq Y] [DecidableEq H]
    [DecidableEq G] [AddCommGroup G] (π : Ω → ℝ) (hdr : Ω → H) (w : Ω → G) (f : Ω → Y)
    (y : Y) (o : H × G) : ℝ :=
  ∑ ω, ∑ s : G, if f ω = y ∧ hdr ω = o.1 ∧ w ω + s = o.2 then π ω / Fintype.card G else 0

/-- Joint law of (membership, header). -/
def hdrJoint {Ω Y H : Type*} [Fintype Ω] [DecidableEq Y] [DecidableEq H] (π : Ω → ℝ)
    (hdr : Ω → H) (f : Ω → Y) (y : Y) (h : H) : ℝ :=
  ∑ ω, if f ω = y ∧ hdr ω = h then π ω else 0

/-- The public header is independent of membership under `π`. -/
def HeaderIndep {Ω Y H : Type*} [Fintype Ω] [Fintype Y] [Fintype H] [DecidableEq Y]
    [DecidableEq H] (π : Ω → ℝ) (hdr : Ω → H) (f : Ω → Y) : Prop :=
  Indep (hdrJoint π hdr f)

/-- Exactly one salt sends a payload `a` to a given mask `c`. -/
theorem salt_sum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a c : G) (v : ℝ) :
    (∑ s : G, if a + s = c then v else 0) = v := by
  have hs : ∀ s : G, (a + s = c) ↔ (s = c - a) := fun s => by rw [eq_sub_iff_add_eq']
  simp only [hs]
  simp

/-- The uniform salt integrates out exactly: the wire law is the header law divided by `|G|`. -/
theorem wireJoint_eq {Ω Y H G : Type*} [Fintype Ω] [Fintype G] [DecidableEq Y] [DecidableEq H]
    [DecidableEq G] [AddCommGroup G] (π : Ω → ℝ) (hdr : Ω → H) (w : Ω → G) (f : Ω → Y)
    (y : Y) (o : H × G) :
    wireJoint π hdr w f y o = hdrJoint π hdr f y o.1 / Fintype.card G := by
  unfold wireJoint hdrJoint
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hy : f ω = y ∧ hdr ω = o.1
  · rw [ite_eq_left hy]
    have hc : ∀ s : G, (f ω = y ∧ hdr ω = o.1 ∧ w ω + s = o.2) ↔ (w ω + s = o.2) :=
      fun s => ⟨fun h => h.2.2, fun h => ⟨hy.1, hy.2, h⟩⟩
    simp_rw [hc]
    exact salt_sum (w ω) o.2 _
  · rw [ite_eq_right hy, zero_div]
    exact Finset.sum_eq_zero fun s _ => ite_eq_right fun h => hy ⟨h.1, h.2.1⟩

/-- Row marginal of the wire law equals the membership marginal. -/
theorem wireJoint_rowM {Ω Y H G : Type*} [Fintype Ω] [Fintype H] [Fintype G] [DecidableEq Y]
    [DecidableEq H] [DecidableEq G] [AddCommGroup G] (π : Ω → ℝ) (hdr : Ω → H) (w : Ω → G)
    (f : Ω → Y) (y : Y) :
    rowM (wireJoint π hdr w f) y = rowM (hdrJoint π hdr f) y := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold rowM
  simp_rw [wireJoint_eq]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Column marginal of the wire law: header marginal, spread uniformly over the masks. -/
theorem wireJoint_colM {Ω Y H G : Type*} [Fintype Ω] [Fintype Y] [Fintype G] [DecidableEq Y]
    [DecidableEq H] [DecidableEq G] [AddCommGroup G] (π : Ω → ℝ) (hdr : Ω → H) (w : Ω → G)
    (f : Ω → Y) (o : H × G) :
    colM (wireJoint π hdr w f) o = colM (hdrJoint π hdr f) o.1 / Fintype.card G := by
  unfold colM
  simp_rw [wireJoint_eq]
  rw [Finset.sum_div]

/-- **Exact 0-bit theorem.** If the public header is independent of membership, the masked
wire carries exactly `0` nats about membership, for every prior, every payload map and every
membership feature. -/
theorem hiding_zero_mutual_info {Ω Y H G : Type*} [Fintype Ω] [Fintype Y] [Fintype H]
    [Fintype G] [DecidableEq Y] [DecidableEq H] [DecidableEq G] [AddCommGroup G]
    (π : Ω → ℝ) (hdr : Ω → H) (w : Ω → G) (f : Ω → Y) (hH : HeaderIndep π hdr f) :
    mutualInfo (wireJoint π hdr w f) = 0 := by
  refine mutualInfo_eq_zero_of_indep _ ?_
  intro y o
  have hI : hdrJoint π hdr f y o.1 =
      rowM (hdrJoint π hdr f) y * colM (hdrJoint π hdr f) o.1 := hH y o.1
  rw [wireJoint_rowM, wireJoint_colM, wireJoint_eq, hI]
  ring

/-- A fixed public header is independent of membership under every prior. -/
theorem headerIndep_const {Ω Y H : Type*} [Fintype Ω] [Fintype Y] [Fintype H] [DecidableEq Y]
    [DecidableEq H] (π : Ω → ℝ) (hπ : ∑ ω, π ω = 1) (h0 : H) (f : Ω → Y) :
    HeaderIndep π (fun _ => h0) f := by
  have hrow : ∀ y, rowM (hdrJoint π (fun _ => h0) f) y = ∑ ω, if f ω = y then π ω else 0 := by
    intro y
    unfold rowM hdrJoint
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hy : f ω = y <;> simp [hy]
  have hcol : ∀ h, colM (hdrJoint π (fun _ => h0) f) h = if h0 = h then 1 else 0 := by
    intro h
    unfold colM hdrJoint
    rw [Finset.sum_comm]
    by_cases hh : h0 = h
    · simp [hh, hπ]
    · simp [hh]
  intro y h
  rw [hrow, hcol]
  unfold hdrJoint
  by_cases hh : h0 = h
  · simp [hh]
  · simp [hh]

/-- **Exact 0-bit theorem, fixed public header: every prior.** -/
theorem hiding_zero_mutual_info_fixed_header {Ω Y H G : Type*} [Fintype Ω] [Fintype Y]
    [Fintype H] [Fintype G] [DecidableEq Y] [DecidableEq H] [DecidableEq G] [AddCommGroup G]
    (π : Ω → ℝ) (hπ : ∑ ω, π ω = 1) (h0 : H) (w : Ω → G) (f : Ω → Y) :
    mutualInfo (wireJoint π (fun _ => h0) w f) = 0 :=
  hiding_zero_mutual_info π _ w f (headerIndep_const π hπ h0 f)

/-- Bit strings of length `n`. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits, ZMod.card]

/-- Production header: 5 public bytes (one-byte opcode, four-byte sequence number). -/
abbrev WireHeader := Bits 40

/-- Production masked field: 32 bytes. -/
abbrev WireMasked := Bits 256

/-- The wire has `2^40 · 2^256` states (header times masked field). -/
theorem wire37_card : Fintype.card (WireHeader × WireMasked) = 2 ^ 40 * 2 ^ 256 := by
  simp only [Fintype.card_prod, bits_card]

/-- `40 + 256` bits are exactly 37 bytes. -/
theorem wire37_is_37_bytes : (40 : ℕ) + 256 = 8 * 37 := by norm_num

/-- **Production 0-bit theorem.** For a fixed public header and a fresh uniform 256-bit salt,
the 37-byte wire carries exactly `0` nats of membership information, for every prior over
worlds and every 32-byte payload map. -/
theorem wire37_zero_mutual_info {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (hπ : ∑ ω, π ω = 1)
    (hdr0 : WireHeader) (payload : Ω → WireMasked) (member : Ω → Bool) :
    mutualInfo (wireJoint π (fun _ => hdr0) payload member) = 0 :=
  hiding_zero_mutual_info_fixed_header π hπ hdr0 payload member

/-! ## §2 Unsalted commitments leak exactly one bit -/

/-- Joint law of a fair membership bit and its deterministic (unsalted) commitment `v`. -/
def unsaltedJoint {C : Type*} [DecidableEq C] (v : Bool → C) (b : Bool) (c : C) : ℝ :=
  if v b = c then 1 / 2 else 0

/-- **Exact one-bit leak.** A deterministic commitment separating a fair pair carries exactly
`log 2` nats. -/
theorem unsalted_one_bit_leak {C : Type*} [Fintype C] [DecidableEq C] (v : Bool → C)
    (hv : v true ≠ v false) : mutualInfo (unsaltedJoint v) = Real.log 2 := by
  have hrow : ∀ b, rowM (unsaltedJoint v) b = 1 / 2 := by
    intro b
    simp [rowM, unsaltedJoint]
  have hcol : ∀ b, colM (unsaltedJoint v) (v b) = 1 / 2 := by
    intro b
    cases b <;> simp [colM, unsaltedJoint, hv, hv.symm]
  have hterm : ∀ b, (∑ c, unsaltedJoint v b c *
      Real.log (unsaltedJoint v b c / (rowM (unsaltedJoint v) b * colM (unsaltedJoint v) c))) =
      1 / 2 * Real.log 2 := by
    intro b
    rw [Finset.sum_eq_single (v b)]
    · rw [hrow, hcol]
      norm_num [unsaltedJoint]
    · intro c _ hc
      simp [unsaltedJoint, Ne.symm hc]
    · intro h
      exact absurd (Finset.mem_univ _) h
  unfold mutualInfo
  rw [Fintype.sum_bool, hterm, hterm]
  ring

/-- The unsalted leak is exactly one bit. -/
theorem unsalted_leak_bits {C : Type*} [Fintype C] [DecidableEq C] (v : Bool → C)
    (hv : v true ≠ v false) : mutualInfo (unsaltedJoint v) / Real.log 2 = 1 := by
  rw [unsalted_one_bit_leak v hv, div_self (Real.log_pos one_lt_two).ne']

/-- **Countermodel (fresh salt is necessary).** Re-using one fixed salt `s0` is a deterministic
commitment: on a separated fair pair it leaks exactly one bit. -/
theorem salt_reuse_leaks {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (s0 : G)
    (w : Bool → G) (hw : w true ≠ w false) :
    mutualInfo (unsaltedJoint fun b => w b + s0) = Real.log 2 :=
  unsalted_one_bit_leak _ fun h => hw (add_right_cancel h)

/-! ## §3 The Shannon salt-length converse and its sharpness -/

/-- The commitment can be opened: commitment and salt determine the payload. -/
def Openable {M S C : Type*} (com : M → S → C) : Prop := ∀ s, Function.Injective fun m => com m s

/-- Number of salts sending `m` to `c`; the uniform-salt law of the commitment is this / `|S|`. -/
def fiber {M S C : Type*} [Fintype S] [DecidableEq C] (com : M → S → C) (m : M) (c : C) : ℕ :=
  (Finset.univ.filter fun s => com m s = c).card

/-- Perfect (distributional) hiding under a uniform salt. -/
def PerfectlyHiding {M S C : Type*} [Fintype S] [DecidableEq C] (com : M → S → C) : Prop :=
  ∀ m m' c, fiber com m c = fiber com m' c

/-- Support-level hiding: all payloads reach the same commitments. Strictly weaker. -/
def SupportHiding {M S C : Type*} (com : M → S → C) : Prop :=
  ∀ m m' c, (∃ s, com m s = c) ↔ ∃ s, com m' s = c

theorem fiber_pos_iff {M S C : Type*} [Fintype S] [DecidableEq C] (com : M → S → C) (m : M)
    (c : C) : 0 < fiber com m c ↔ ∃ s, com m s = c := by
  unfold fiber
  rw [Finset.card_pos, Finset.filter_nonempty_iff]
  simp

theorem perfectlyHiding_supportHiding {M S C : Type*} [Fintype S] [DecidableEq C]
    {com : M → S → C} (h : PerfectlyHiding com) : SupportHiding com := by
  intro m m' c
  rw [← fiber_pos_iff, ← fiber_pos_iff, h m m' c]

/-- **Shannon converse (support form).** Openable and support-hiding force `|M| ≤ |S|`. -/
theorem shannon_salt_floor_support {M S C : Type*} [Fintype M] [Fintype S] [Nonempty S]
    (com : M → S → C) (hO : Openable com) (hH : SupportHiding com) :
    Fintype.card M ≤ Fintype.card S := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m0⟩⟩
  · simp
  · obtain ⟨s0⟩ := ‹Nonempty S›
    have hex : ∀ m, ∃ s, com m s = com m0 s0 := fun m => (hH m0 m _).mp ⟨s0, rfl⟩
    choose g hg using hex
    refine Fintype.card_le_of_injective g fun m m' h => ?_
    apply hO (g m)
    show com m (g m) = com m' (g m)
    rw [hg m, h, hg m']

/-- **Shannon salt-length floor.** Any openable, perfectly hiding commitment needs at least as
many salt states as payloads. -/
theorem shannon_salt_floor {M S C : Type*} [Fintype M] [Fintype S] [Nonempty S] [DecidableEq C]
    (com : M → S → C) (hO : Openable com) (hH : PerfectlyHiding com) :
    Fintype.card M ≤ Fintype.card S :=
  shannon_salt_floor_support com hO (perfectlyHiding_supportHiding hH)

/-- **Uniqueness at the floor.** When `|S| = |M|`, the salts opening any one commitment `c` to
the various payloads form a bijection `M ≃ S`: every salt is used, and exactly once. -/
theorem salt_floor_equality_bijective {M S C : Type*} [Fintype M] [Fintype S]
    (com : M → S → C) (hO : Openable com) (hcard : Fintype.card S = Fintype.card M) (c : C)
    (g : M → S) (hg : ∀ m, com m (g m) = c) : Function.Bijective g := by
  have hinj : Function.Injective g := fun m m' h => by
    apply hO (g m)
    show com m (g m) = com m' (g m)
    rw [hg m, h, hg m']
  exact (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, hcard.symm⟩

/-- **Countermodel family.** An openable commitment with too short a salt is not hiding. -/
theorem short_salt_not_hiding {M S C : Type*} [Fintype M] [Fintype S] [Nonempty S]
    [DecidableEq C] (com : M → S → C) (hshort : Fintype.card S < Fintype.card M)
    (hO : Openable com) : ¬ PerfectlyHiding com :=
  fun hH => absurd (shannon_salt_floor com hO hH) (not_le.mpr hshort)

/-- Masking on a finite additive group (XOR when the group is `Bits n`). -/
def maskCommit {G : Type*} [Add G] (m s : G) : G := m + s

theorem maskCommit_fiber {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (m c : G) :
    fiber (maskCommit (G := G)) m c = 1 := by
  unfold fiber
  rw [Finset.card_eq_one]
  refine ⟨c - m, ?_⟩
  ext s
  rw [Finset.mem_filter, Finset.mem_singleton, eq_sub_iff_add_eq']
  simp [maskCommit]

theorem maskCommit_openable {G : Type*} [AddCommGroup G] : Openable (maskCommit (G := G)) :=
  fun _ _ _ h => add_right_cancel h

theorem maskCommit_perfectlyHiding {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    PerfectlyHiding (maskCommit (G := G)) := fun m m' c => by
  rw [maskCommit_fiber, maskCommit_fiber]

/-- **Sharpness on every finite group.** Masking attains the floor `|S| = |M|`, and no
openable, perfectly hiding commitment does better. -/
theorem salt_floor_sharp (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (Openable (maskCommit (G := G)) ∧ PerfectlyHiding (maskCommit (G := G))) ∧
      ∀ (S C : Type) [Fintype S] [Nonempty S] [DecidableEq C] (com : G → S → C),
        Openable com → PerfectlyHiding com → Fintype.card G ≤ Fintype.card S :=
  ⟨⟨maskCommit_openable, maskCommit_perfectlyHiding⟩,
    fun _ _ _ _ _ com hO hH => shannon_salt_floor com hO hH⟩

/-- **Production converse.** Every openable, perfectly hiding commitment to a 256-bit payload
uses at least `2^256` salt states. -/
theorem salt_256_bits_necessary {S C : Type*} [Fintype S] [Nonempty S] [DecidableEq C]
    (com : Bits 256 → S → C) (hO : Openable com) (hH : PerfectlyHiding com) :
    2 ^ 256 ≤ Fintype.card S := by
  have h := shannon_salt_floor com hO hH
  rwa [bits_card] at h

/-- **Production achievability.** The 32-byte XOR salt is openable, perfectly hiding, and has
exactly `2^256` states. -/
theorem salt_256_bits_attained :
    Openable (maskCommit (G := WireMasked)) ∧ PerfectlyHiding (maskCommit (G := WireMasked)) ∧
      Fintype.card WireMasked = 2 ^ 256 :=
  ⟨maskCommit_openable, maskCommit_perfectlyHiding, bits_card 256⟩

/-- **`Upper == Lower`.** `2^256` is the least number of salt states of any openable, perfectly
hiding commitment to a 256-bit payload. -/
theorem salt_256_bits_necessary_and_attained :
    IsLeast {n : ℕ | ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (C : Type)
      (_ : DecidableEq C) (com : Bits 256 → S → C),
        Openable com ∧ PerfectlyHiding com ∧ Fintype.card S = n} (2 ^ 256) := by
  refine ⟨?_, ?_⟩
  · exact ⟨Bits 256, inferInstance, inferInstance, Bits 256, inferInstance, maskCommit,
      maskCommit_openable, maskCommit_perfectlyHiding, bits_card 256⟩
  · rintro n ⟨S, _, _, C, _, com, hO, hH, rfl⟩
    exact salt_256_bits_necessary com hO hH

/-! ## §4 Countermodels: each hypothesis is necessary -/

/-- A salt of `k` bits can not perfectly hide an `n`-bit payload with any openable scheme when
`k < n` (symbolic form; no large numeral is ever evaluated). -/
theorem short_salt_bits {S C : Type*} [Fintype S] [Nonempty S] [DecidableEq C] {k n : ℕ}
    (hkn : k < n) (hS : Fintype.card S = 2 ^ k) (com : Bits n → S → C) (hO : Openable com) :
    ¬ PerfectlyHiding com := by
  refine short_salt_not_hiding com ?_ hO
  rw [hS, bits_card]
  exact Nat.pow_lt_pow_right (by norm_num) hkn

/-- **Boundary of the 37-byte claim.** A 256-bit salt can not perfectly hide all `8 · 37 = 296`
bits of the wire with any openable scheme: the 5 header bytes must be public and
membership-independent, as `hiding_zero_mutual_info` assumes. -/
theorem salt_256_cannot_hide_full_wire {S C : Type*} [Fintype S] [Nonempty S] [DecidableEq C]
    (hS : Fintype.card S = 2 ^ 256) (com : Bits (8 * 37) → S → C) (hO : Openable com) :
    ¬ PerfectlyHiding com :=
  short_salt_bits (by norm_num) hS com hO

/-- A 1-bit salt on a 2-bit payload (`Fin 4`, addition mod 4). -/
def shortCom (m : Fin 4) (s : Bool) : Fin 4 := m + if s then 1 else 0

/-- **Concrete short-salt countermodel.** The 1-bit salt is openable, but commitment `0` is
reachable from payload `0` and unreachable from payload `2`. -/
theorem short_salt_not_hiding_countermodel :
    Openable shortCom ∧ fiber shortCom 0 0 = 1 ∧ fiber shortCom 2 0 = 0 ∧
      ¬ PerfectlyHiding shortCom := by
  refine ⟨fun _ _ _ h => add_right_cancel h, by decide, by decide, fun h => ?_⟩
  exact absurd (h 0 2 0) (by decide)

/-- **Countermodel (openability is necessary).** A constant commitment is perfectly hiding
with a single salt state, far below `2^256`, because it can not be opened. -/
theorem openable_necessary_countermodel :
    PerfectlyHiding (fun (_ : Bits 256) (_ : Unit) => ()) ∧
      Fintype.card Unit < Fintype.card (Bits 256) ∧
      ¬ Openable (fun (_ : Bits 256) (_ : Unit) => ()) := by
  refine ⟨fun _ _ _ => rfl, ?_, fun hO => ?_⟩
  · rw [bits_card]
    simp
  · have h := Fintype.card_le_of_injective _ (hO ())
    rw [bits_card] at h
    simp at h

/-- **Countermodel (a nonempty salt space is necessary).** With no salt states the openable
and hiding conditions hold vacuously, yet `0 < 2`. -/
theorem empty_salt_countermodel :
    Openable (fun (_ : Bool) (s : Empty) => (s.elim : Unit)) ∧
      PerfectlyHiding (fun (_ : Bool) (s : Empty) => (s.elim : Unit)) ∧
      Fintype.card Empty < Fintype.card Bool :=
  ⟨fun s => s.elim, fun _ _ _ => rfl, by simp⟩

/-- **Countermodel (header independence is necessary).** If the header carries the membership
bit, neither the header law nor the wire law is independent of membership. -/
theorem header_leak_countermodel :
    ¬ HeaderIndep (fun _ : Bool => (1 / 2 : ℝ)) id id ∧
      ¬ Indep (wireJoint (fun _ : Bool => (1 / 2 : ℝ)) id (fun _ => (0 : ZMod 2)) id) := by
  constructor
  · intro h
    have h1 := h true false
    simp [rowM, colM, hdrJoint] at h1
  · intro h
    have h1 := h true (false, 0)
    rw [wireJoint_rowM, wireJoint_colM, wireJoint_eq] at h1
    simp [rowM, colM, hdrJoint, ZMod.card] at h1

/-! ## §5 Concrete realizability witnesses -/

/-- **Witness 1.** A non-uniform prior `(1/2, 1/3, 1/6)` where the unmasked payload determines
membership; after masking with a uniform salt on `Fin 4`, the wire carries exactly `0` nats. -/
theorem witness_zero_mi_concrete :
    mutualInfo (wireJoint (![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℝ) (fun _ => (0 : WireHeader))
      (![0, 1, 3] : Fin 3 → Fin 4) (![true, false, true] : Fin 3 → Bool)) = 0 :=
  hiding_zero_mutual_info_fixed_header _ (by norm_num [Fin.sum_univ_three]) _ _ _

/-- **Witness 2.** A concrete unsalted commitment on `Fin 4` leaks exactly one bit. -/
theorem witness_unsalted_concrete :
    mutualInfo (unsaltedJoint fun b => if b then (1 : Fin 4) else 2) = Real.log 2 ∧
      mutualInfo (unsaltedJoint fun b => if b then (1 : Fin 4) else 2) / Real.log 2 = 1 :=
  ⟨unsalted_one_bit_leak _ (by decide), unsalted_leak_bits _ (by decide)⟩

/-- **Witness 3.** Same payloads, same fair prior: salted `0` nats, unsalted strictly positive. -/
theorem witness_salted_vs_unsalted :
    mutualInfo (wireJoint (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => ())
        (fun b => if b then (1 : Fin 4) else 2) id) = 0 ∧
      0 < mutualInfo (unsaltedJoint fun b => if b then (1 : Fin 4) else 2) := by
  refine ⟨hiding_zero_mutual_info_fixed_header _ (by norm_num [Fintype.sum_bool]) _ _ _, ?_⟩
  rw [unsalted_one_bit_leak (fun b => if b then (1 : Fin 4) else 2) (by decide)]
  exact Real.log_pos one_lt_two

/-- **Witness 4.** The floor is tight at 8 bits too: masking on `Bits 8` uses exactly `256`
salt states, and every openable perfectly hiding scheme on `Bits 8` needs at least `256`. -/
theorem witness_floor_tight_8bit :
    Openable (maskCommit (G := Bits 8)) ∧ PerfectlyHiding (maskCommit (G := Bits 8)) ∧
      Fintype.card (Bits 8) = 256 ∧
      ∀ (S C : Type) [Fintype S] [Nonempty S] [DecidableEq C] (com : Bits 8 → S → C),
        Openable com → PerfectlyHiding com → 256 ≤ Fintype.card S := by
  refine ⟨maskCommit_openable, maskCommit_perfectlyHiding, by simp, ?_⟩
  intro S C _ _ _ com hO hH
  have h := shannon_salt_floor com hO hH
  rw [bits_card] at h
  simpa using h

end V8M23

end

#print axioms V8M23.hiding_zero_mutual_info
#print axioms V8M23.hiding_zero_mutual_info_fixed_header
#print axioms V8M23.wire37_zero_mutual_info
#print axioms V8M23.wire37_card
#print axioms V8M23.unsalted_one_bit_leak
#print axioms V8M23.unsalted_leak_bits
#print axioms V8M23.salt_reuse_leaks
#print axioms V8M23.shannon_salt_floor_support
#print axioms V8M23.shannon_salt_floor
#print axioms V8M23.salt_floor_equality_bijective
#print axioms V8M23.salt_floor_sharp
#print axioms V8M23.salt_256_bits_necessary
#print axioms V8M23.salt_256_bits_attained
#print axioms V8M23.salt_256_bits_necessary_and_attained
#print axioms V8M23.salt_256_cannot_hide_full_wire
#print axioms V8M23.short_salt_not_hiding_countermodel
#print axioms V8M23.openable_necessary_countermodel
#print axioms V8M23.empty_salt_countermodel
#print axioms V8M23.header_leak_countermodel
#print axioms V8M23.witness_zero_mi_concrete
#print axioms V8M23.witness_unsalted_concrete
#print axioms V8M23.witness_salted_vs_unsalted
#print axioms V8M23.witness_floor_tight_8bit
