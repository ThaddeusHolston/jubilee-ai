/-
  V8-M05 (Claude, slot 03/18) -- Pillar O1
  Finite-monoid dynamic excision classification:
  commutative vs group-free (aperiodic) vs non-abelian group.

  Backend: pure Init (no imports). Standalone. Escape-hatch free: only the
  standard kernel axioms appear in the `#print axioms` report at the end.

  Model. A trace x_1 ... x_T over a monoid M is aggregated by the left fold
  `wprod`. Excising position e = point update of x_e to the identity, i.e. one
  step of the DYNAMIC WORD PROBLEM of M (point update + full product query).
  Eager tree maintenance (segment tree, O(log T) recomputed nodes for EVERY
  monoid) is an upper bound valid for all M; it is NOT the class boundary.
  The class boundary is algebraic and is decided here by finite equations:

    Comm     : x y = y x
    Aperiodic: x^k = x^(k+1)  (k = |M|; group-free)
    ZG       : x^(w+1) y = y x^(w+1)            (w = idempotent exponent)
    SG       : x^(w+1) y x^w = x^w y x^(w+1)

  PROVED here: Comm -> ZG, ZG -> SG, Aperiodic -> SG (generic, any carrier),
  the four-way separation on concrete tables (max chain, Z_2, flip-flop/reset,
  S_3), the exact prefix-Z_d -> S_3 excision reduction (d = 2 and d = 3), its
  converse (no decoder exists in ANY commutative monoid), commutative order
  invariance (k! permutations), the necessity of commutativity for count
  summaries, and O(1) amortized deletion-only max (pointer potential).

  CITED, NOT FORMALIZED (honest boundary), unit-cost RAM, log-size words:
  ZG -> O(1); SG -> O(log log T) upper bound, with a super-constant lower
  bound for SG \ ZG only CONDITIONAL (prefix-U_1 conjecture); not SG ->
  Theta(log T / log log T) via a reduction from a cyclic-group prefix problem
  [Frandsen-Miltersen-Skyum 1997; Amarilli-Jachiet-Paperman, ICALP 2021].
  No lower bound of any cost model is proved in this file. In particular
  NO Omega(log T) bound is claimed for max: max is commutative (ZG).
-/

namespace V8M05

/-! ## 1. Monoids, powers, products -/

structure Mon (A : Type) where
  mul : A -> A -> A
  one : A
  assoc : forall x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : forall x, mul one x = x
  mul_one : forall x, mul x one = x

variable {A : Type}

def powN (M : Mon A) (x : A) : Nat -> A
  | 0 => M.one
  | k + 1 => M.mul (powN M x k) x

def wprod (M : Mon A) (l : List A) : A := l.foldl M.mul M.one

theorem foldl_mul_eq (M : Mon A) (a : A) (l : List A) :
    l.foldl M.mul a = M.mul a (l.foldl M.mul M.one) := by
  induction l generalizing a with
  | nil => simp [List.foldl, M.mul_one]
  | cons b l ih =>
    simp only [List.foldl]
    rw [ih (M.mul a b), ih (M.mul M.one b), M.one_mul, M.assoc]

theorem wprod_nil (M : Mon A) : wprod M [] = M.one := rfl

theorem wprod_cons (M : Mon A) (a : A) (l : List A) :
    wprod M (a :: l) = M.mul a (wprod M l) := by
  unfold wprod
  simp only [List.foldl]
  rw [M.one_mul, foldl_mul_eq]

theorem wprod_append (M : Mon A) (l1 l2 : List A) :
    wprod M (l1 ++ l2) = M.mul (wprod M l1) (wprod M l2) := by
  unfold wprod
  rw [List.foldl_append, foldl_mul_eq]

/-- Excision = point update to the identity: an identity slot never changes the product. -/
theorem wprod_one_insert (M : Mon A) (l1 l2 : List A) :
    wprod M (l1 ++ M.one :: l2) = wprod M (l1 ++ l2) := by
  rw [wprod_append, wprod_cons, M.one_mul, wprod_append]

theorem powN_one (M : Mon A) (x : A) : powN M x 1 = x := by
  simp [powN, M.one_mul]

theorem powN_add (M : Mon A) (x : A) (a b : Nat) :
    powN M x (a + b) = M.mul (powN M x a) (powN M x b) := by
  induction b with
  | zero => simp [powN, M.mul_one]
  | succ b ih =>
    show M.mul (powN M x (a + b)) x = M.mul (powN M x a) (M.mul (powN M x b) x)
    rw [ih, M.assoc]

theorem powN_mul (M : Mon A) (x : A) (a b : Nat) :
    powN M x (a * b) = powN M (powN M x a) b := by
  induction b with
  | zero => simp [powN]
  | succ b ih =>
    rw [Nat.mul_succ, powN_add, ih]
    rfl

theorem powN_of_one (M : Mon A) (k : Nat) : powN M M.one k = M.one := by
  induction k with
  | zero => rfl
  | succ k ih => show M.mul (powN M M.one k) M.one = M.one; rw [ih, M.mul_one]

theorem idem_pow (M : Mon A) (e : A) (he : M.mul e e = e) (k : Nat) :
    powN M e (k + 1) = e := by
  induction k with
  | zero => exact powN_one M e
  | succ k ih => show M.mul (powN M e (k + 1)) e = e; rw [ih, he]

/-- If t^d = 1 then t^a = t^(a mod d). -/
theorem powN_mod (M : Mon A) (t : A) (d : Nat) (ht : powN M t d = M.one) (a : Nat) :
    powN M t a = powN M t (a % d) := by
  have h := Nat.div_add_mod a d
  calc powN M t a = powN M t (d * (a / d) + a % d) := by rw [h]
    _ = M.mul (powN M (powN M t d) (a / d)) (powN M t (a % d)) := by rw [powN_add, powN_mul]
    _ = powN M t (a % d) := by rw [ht, powN_of_one, M.one_mul]

/-! ## 2. Decidable equation classes (ZG / SG / aperiodic / commutative) -/

def Comm (M : Mon A) : Prop := forall x y, M.mul x y = M.mul y x

/-- Group-free (aperiodic) at exponent k: x^k = x^(k+1). For |M| = k this is the usual test. -/
def AperiodicAt (M : Mon A) (k : Nat) : Prop := forall x, powN M x k = powN M x (k + 1)

def IsGroup (M : Mon A) : Prop := forall x, exists y, M.mul x y = M.one /\ M.mul y x = M.one

/-- `w x` is an idempotent exponent of x. -/
def IdemW (M : Mon A) (w : A -> Nat) : Prop :=
  forall x, M.mul (powN M x (w x)) (powN M x (w x)) = powN M x (w x)

def ZGw (M : Mon A) (w : A -> Nat) : Prop :=
  forall x y, M.mul (powN M x (w x + 1)) y = M.mul y (powN M x (w x + 1))

def SGw (M : Mon A) (w : A -> Nat) : Prop :=
  forall x y, M.mul (M.mul (powN M x (w x + 1)) y) (powN M x (w x))
            = M.mul (M.mul (powN M x (w x)) y) (powN M x (w x + 1))

/-- Runtime omega: first k in 1..n with x^k idempotent (fallback n; never used on the
    witnesses below, where `IdemW` is checked by `decide`). -/
def omegaExp {n : Nat} (M : Mon (Fin n)) (x : Fin n) : Nat :=
  (((List.range n).map (fun k => k + 1)).find?
    (fun k => decide (M.mul (powN M x k) (powN M x k) = powN M x k))).getD n

instance decComm {n : Nat} (M : Mon (Fin n)) : Decidable (Comm M) := by
  unfold Comm; infer_instance
instance decAper {n : Nat} (M : Mon (Fin n)) (k : Nat) : Decidable (AperiodicAt M k) := by
  unfold AperiodicAt; infer_instance
instance decGroup {n : Nat} (M : Mon (Fin n)) : Decidable (IsGroup M) := by
  unfold IsGroup; infer_instance
instance decIdem {n : Nat} (M : Mon (Fin n)) (w : Fin n -> Nat) : Decidable (IdemW M w) := by
  unfold IdemW; infer_instance
instance decZG {n : Nat} (M : Mon (Fin n)) (w : Fin n -> Nat) : Decidable (ZGw M w) := by
  unfold ZGw; infer_instance
instance decSG {n : Nat} (M : Mon (Fin n)) (w : Fin n -> Nat) : Decidable (SGw M w) := by
  unfold SGw; infer_instance

/-- Generic: every commutative monoid satisfies ZG (any exponent function). -/
theorem comm_imp_zg (M : Mon A) (w : A -> Nat) (hc : Comm M) : ZGw M w :=
  fun _ y => hc _ y

/-- Generic: ZG implies SG whenever `w` gives idempotent exponents. -/
theorem zg_imp_sg (M : Mon A) (w : A -> Nat) (hi : IdemW M w) (hz : ZGw M w) : SGw M w := by
  intro x y
  have key1 : M.mul (powN M x (w x + 1)) (powN M x (w x)) = powN M x (w x + 1) := by
    rw [<- powN_add, Nat.add_right_comm]
    show M.mul (powN M x (w x + w x)) x = M.mul (powN M x (w x)) x
    rw [powN_add, hi x]
  have key2 : M.mul (powN M x (w x)) (powN M x (w x + 1)) = powN M x (w x + 1) := by
    rw [<- powN_add, <- Nat.add_assoc]
    show M.mul (powN M x (w x + w x)) x = M.mul (powN M x (w x)) x
    rw [powN_add, hi x]
  rw [hz x y, M.assoc, key1, M.assoc, <- hz x y, <- M.assoc, key2, hz x y]

theorem stable_from (M : Mon A) (x : A) (k : Nat)
    (h : powN M x k = powN M x (k + 1)) (j : Nat) :
    powN M x (k + j) = powN M x (k + j + 1) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    show M.mul (powN M x (k + j)) x = M.mul (powN M x (k + j + 1)) x
    rw [ih]

/-- Generic: every aperiodic (group-free) monoid satisfies SG. -/
theorem aperiodic_imp_sg (M : Mon A) (w : A -> Nat) (k : Nat) (hk : 1 <= k)
    (hap : AperiodicAt M k) (hi : IdemW M w) (hpos : forall x, 1 <= w x) : SGw M w := by
  intro x y
  have hstab : powN M x (w x + 1) = powN M x (w x) := by
    have hm : k <= w x * k := Nat.le_mul_of_pos_left k (hpos x)
    have he : powN M x (w x * k) = powN M x (w x) := by
      rw [powN_mul]
      obtain ⟨k', rfl⟩ : exists k', k = k' + 1 := Exists.intro (k - 1) (by omega)
      exact idem_pow M _ (hi x) k'
    have hs := stable_from M x k (hap x) (w x * k - k)
    rw [show k + (w x * k - k) = w x * k by omega] at hs
    calc powN M x (w x + 1) = M.mul (powN M x (w x)) x := rfl
      _ = M.mul (powN M x (w x * k)) x := by rw [he]
      _ = powN M x (w x * k + 1) := rfl
      _ = powN M x (w x * k) := hs.symm
      _ = powN M x (w x) := he
  rw [hstab]

/-! ## 3. Concrete finite monoids (tables) -/

def tableMul (n : Nat) (tbl : List (List Nat)) (h : 0 < n) (x y : Fin n) : Fin n :=
  Fin.mk (((tbl.getD x.val []).getD y.val 0) % n) (Nat.mod_lt _ h)

/-- S_3, elements = permutations of {0,1,2} in lexicographic order:
    0=(0,1,2) 1=(0,2,1) 2=(1,0,2) 3=(1,2,0) 4=(2,0,1) 5=(2,1,0);
    x*y = "apply x, then y". Independently recomputed by verify.py. -/
def s3Tbl : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5], [1, 0, 3, 2, 5, 4], [2, 4, 0, 5, 1, 3],
   [3, 5, 1, 4, 0, 2], [4, 2, 5, 0, 3, 1], [5, 3, 4, 1, 2, 0]]

def s3 : Mon (Fin 6) where
  mul := tableMul 6 s3Tbl (by decide)
  one := 0
  assoc := by decide
  one_mul := by decide
  mul_one := by decide

/-- Flip-flop / reset monoid U_2: 0 = identity, 1 = reset-to-0, 2 = reset-to-1;
    a later reset overrides: x * y = y unless y is the identity. -/
def ffMul (x y : Fin 3) : Fin 3 := if y = 0 then x else y

def flipflop : Mon (Fin 3) where
  mul := ffMul
  one := 0
  assoc := by decide
  one_mul := by decide
  mul_one := by decide

/-- Max on the chain 0 < 1 < 2 < 3 (bounded-universe max, identity 0). -/
def maxMul (x y : Fin 4) : Fin 4 := if x.val <= y.val then y else x

def maxChain4 : Mon (Fin 4) where
  mul := maxMul
  one := 0
  assoc := by decide
  one_mul := by decide
  mul_one := by decide

/-- Z_2 (parity): commutative but NOT group-free. -/
def z2 : Mon (Fin 2) where
  mul := fun x y => Fin.mk ((x.val + y.val) % 2) (Nat.mod_lt _ (by decide))
  one := 0
  assoc := by decide
  one_mul := by decide
  mul_one := by decide

/-- Max over all naturals (unbounded universe), identity 0. -/
def maxNat : Mon Nat where
  mul := Nat.max
  one := 0
  assoc := Nat.max_assoc
  one_mul := Nat.zero_max
  mul_one := Nat.max_zero

/-! ## 4. Runtime classifier (mirrors `classify_monoid` in verify.py) -/

inductive DynClass where
  | zgConst        -- ZG: O(1) per op [cited]
  | sgLogLog       -- SG \ ZG: O(log log T) upper; lower bound conditional [cited]
  | groupLogLogLog -- not SG: Theta(log T / log log T) [cited]
  deriving DecidableEq, Repr

def classify {n : Nat} (M : Mon (Fin n)) : DynClass :=
  if ZGw M (omegaExp M) then DynClass.zgConst
  else if SGw M (omegaExp M) then DynClass.sgLogLog
  else DynClass.groupLogLogLog

theorem classify_witnesses :
    classify maxChain4 = DynClass.zgConst /\ classify z2 = DynClass.zgConst /\
    classify flipflop = DynClass.sgLogLog /\ classify s3 = DynClass.groupLogLogLog := by
  decide

/-- The runtime omega is a genuine idempotent exponent (>= 1) on every witness:
    the decided ZG/SG checks are the real equations, not a vacuous fallback. -/
theorem omega_sound_witnesses :
    IdemW maxChain4 (omegaExp maxChain4) /\ IdemW z2 (omegaExp z2) /\
    IdemW flipflop (omegaExp flipflop) /\ IdemW s3 (omegaExp s3) /\
    (forall x : Fin 6, 1 <= omegaExp s3 x) /\ (forall x : Fin 3, 1 <= omegaExp flipflop x) := by
  decide

/-- Anti-vacuity: the generic implications fire on real tables (hypotheses satisfiable). -/
theorem generic_implications_instantiated :
    SGw flipflop (omegaExp flipflop) /\ SGw maxChain4 (omegaExp maxChain4) /\
    ZGw z2 (omegaExp z2) :=
  And.intro
    (aperiodic_imp_sg flipflop (omegaExp flipflop) 3 (by decide) (by decide) (by decide) (by decide))
    (And.intro
      (zg_imp_sg maxChain4 (omegaExp maxChain4) (by decide)
        (comm_imp_zg maxChain4 _ (by decide)))
      (comm_imp_zg z2 _ (by decide)))

/-! ## 5. Main separation theorem -/

theorem comm_vs_aperiodic_vs_group_separation :
    -- (a) max chain: commutative, group-free, ZG
    (Comm maxChain4 /\ AperiodicAt maxChain4 4 /\ ZGw maxChain4 (omegaExp maxChain4)) /\
    -- (b) Z_2: commutative, ZG, a group, NOT group-free  (Comm does not imply Aperiodic)
    (Comm z2 /\ ZGw z2 (omegaExp z2) /\ IsGroup z2 /\ Not (AperiodicAt z2 2)) /\
    -- (c) flip-flop: group-free, SG, NOT commutative, NOT ZG  (Aperiodic does not imply ZG)
    (AperiodicAt flipflop 3 /\ SGw flipflop (omegaExp flipflop) /\
      Not (Comm flipflop) /\ Not (ZGw flipflop (omegaExp flipflop))) /\
    -- (d) S_3: a group, NOT commutative, NOT group-free, NOT SG, NOT ZG
    (IsGroup s3 /\ Not (Comm s3) /\ Not (AperiodicAt s3 6) /\
      Not (SGw s3 (omegaExp s3)) /\ Not (ZGw s3 (omegaExp s3))) := by
  decide

/-! ## 6. Witnesses -/

theorem aperiodic_flipflop_witness :
    AperiodicAt flipflop 3 /\ (forall x : Fin 3, flipflop.mul x x = x) /\
    Not (IsGroup flipflop) /\ Not (Comm flipflop) /\
    SGw flipflop (omegaExp flipflop) /\ Not (ZGw flipflop (omegaExp flipflop)) /\
    -- reset semantics on every trace: the last reset wins, whatever came before
    (forall (w : List (Fin 3)) (r : Fin 3), Not (r = 0) -> wprod flipflop (w ++ [r]) = r) := by
  refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
    (And.intro (by decide) (And.intro (by decide) (And.intro (by decide) ?_)))))
  intro w r hr
  rw [wprod_append, wprod_cons, wprod_nil]
  revert hr
  generalize wprod flipflop w = a
  revert a r
  decide

theorem s3_nonabelian_group_witness :
    IsGroup s3 /\ s3.mul 2 3 = 5 /\ s3.mul 3 2 = 1 /\ Not (Comm s3) /\
    Not (AperiodicAt s3 6) /\ Not (SGw s3 (omegaExp s3)) /\
    -- orders used by the prefix reductions
    powN s3 2 2 = s3.one /\ powN s3 3 3 = s3.one /\
    -- the d conjugates t^p c t^(-p) are pairwise distinct (d = 2 and d = 3)
    s3.mul (s3.mul 2 3) 2 = 4 /\ Not (s3.mul (s3.mul 2 3) 2 = 3) /\
    s3.mul (s3.mul 3 2) 4 = 5 /\ s3.mul (s3.mul 4 2) 3 = 1 := by
  decide

/-! ## 7. Prefix-Z_d -> non-commutative group excision (exact reduction) -/

def sumL : List Nat -> Nat
  | [] => 0
  | a :: l => a + sumL l

/-- Group word: bit/digit a_i is stored as t^(a_i); one probe slot after the prefix
    holds c (probing) or the identity (resting, i.e. the slot is excised). -/
def probeWord (M : Mon A) (t c : A) (pre post : List Nat) : List A :=
  pre.map (powN M t) ++ c :: post.map (powN M t)

theorem wprod_map_pow (M : Mon A) (t : A) (l : List Nat) :
    wprod M (l.map (powN M t)) = powN M t (sumL l) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, wprod_cons, ih, sumL, powN_add]

theorem probe_product (M : Mon A) (t c : A) (pre post : List Nat) :
    wprod M (probeWord M t c pre post)
      = M.mul (M.mul (powN M t (sumL pre)) c) (powN M t (sumL post)) := by
  unfold probeWord
  rw [wprod_append, wprod_cons, wprod_map_pow, wprod_map_pow, M.assoc]

/-- Resting slot (excised to the identity): the same word answers the total query. -/
theorem probe_rest_total (M : Mon A) (t : A) (pre post : List Nat) :
    wprod M (probeWord M t M.one pre post) = powN M t (sumL pre + sumL post) := by
  rw [probe_product, M.mul_one, powN_add]

def decodePrefix (M : Mon A) [DecidableEq A] (t c : A) (d s : Nat) (P : A) : Nat :=
  ((List.range d).find?
    (fun p => decide (M.mul (M.mul (powN M t p) c) (powN M t ((s + d - p) % d)) = P))).getD 0

/-- Exact reduction. Given t with t^d = 1 and a finite decoding core (checked by `decide`
    on concrete groups), one prefix-Z_d query = set slot to c, read the product, set the
    slot back to the identity (an excision): 2 point updates + 1 product query, plus the
    running total mod d. Every prefix of every input is recovered exactly. -/
theorem prefix_zd_reduces_to_group_excision (M : Mon A) [DecidableEq A] (t c : A) (d : Nat)
    (hd : 0 < d) (ht : powN M t d = M.one)
    (hcore : forall p, p < d -> forall q, q < d ->
      decodePrefix M t c d ((p + q) % d) (M.mul (M.mul (powN M t p) c) (powN M t q)) = p) :
    forall pre post : List Nat,
      decodePrefix M t c d ((sumL pre + sumL post) % d) (wprod M (probeWord M t c pre post))
        = sumL pre % d := by
  intro pre post
  rw [probe_product, powN_mod M t d ht (sumL pre), powN_mod M t d ht (sumL post), Nat.add_mod]
  exact hcore _ (Nat.mod_lt _ hd) _ (Nat.mod_lt _ hd)

/-- Prefix parity (Z_2) through S_3 excision: t = transposition 2, c = 3-cycle 3. -/
theorem s3_prefix_parity (pre post : List Nat) :
    decodePrefix s3 2 3 2 ((sumL pre + sumL post) % 2) (wprod s3 (probeWord s3 2 3 pre post))
      = sumL pre % 2 :=
  prefix_zd_reduces_to_group_excision s3 2 3 2 (by decide) (by decide) (by decide) pre post

/-- Prefix-Z_3 through S_3 excision: t = 3-cycle 3, c = transposition 2. -/
theorem s3_prefix_z3 (pre post : List Nat) :
    decodePrefix s3 3 2 3 ((sumL pre + sumL post) % 3) (wprod s3 (probeWord s3 3 2 pre post))
      = sumL pre % 3 :=
  prefix_zd_reduces_to_group_excision s3 3 2 3 (by decide) (by decide) (by decide) pre post

/-! ## 8. Converses / obstructions -/

/-- In a commutative monoid the probe product depends only on the total. -/
theorem commutative_probe_blind (M : Mon A) (hc : Comm M) (t c : A) (a b : Nat) :
    M.mul (M.mul (powN M t a) c) (powN M t b) = M.mul c (powN M t (a + b)) := by
  rw [hc (powN M t a) c, M.assoc, <- powN_add]

/-- OBSTRUCTION (necessity of non-commutativity): for d >= 2, NO decoder of any cost
    recovers prefixes from (total, probe product) in a commutative monoid. -/
theorem commutative_no_prefix_decoder (M : Mon A) (hc : Comm M) (t c : A) (d : Nat)
    (hd : 2 <= d) :
    Not (exists dec : Nat -> A -> Nat, forall pre post : List Nat,
      dec ((sumL pre + sumL post) % d) (wprod M (probeWord M t c pre post)) = sumL pre % d) := by
  intro h
  obtain ⟨dec, hdec⟩ := h
  have h1 := hdec [1] [0]
  have h0 := hdec [0] [1]
  rw [probe_product, commutative_probe_blind M hc] at h1 h0
  simp only [sumL] at h1 h0
  rw [h0, Nat.mod_eq_of_lt (by omega : 1 < d)] at h1
  rw [Nat.zero_mod] at h1
  exact absurd h1 (by decide)

/-- Commutativity gives k! order invariance: every permutation of a trace has the same
    product (hence excision order and enrollment order are irrelevant). -/
theorem comm_order_invariance (M : Mon A) (hc : Comm M) {l1 l2 : List A}
    (hp : List.Perm l1 l2) : wprod M l1 = wprod M l2 := by
  have key : forall a, l1.foldl M.mul a = l2.foldl M.mul a := by
    induction hp with
    | nil => intro a; rfl
    | cons x _ ih => intro a; exact ih (M.mul a x)
    | swap x y l =>
      intro a
      show l.foldl M.mul (M.mul (M.mul a y) x) = l.foldl M.mul (M.mul (M.mul a x) y)
      rw [M.assoc, hc y x, <- M.assoc]
    | trans _ _ ih1 ih2 => intro a; exact (ih1 a).trans (ih2 a)
  exact key M.one

/-- OBSTRUCTION (necessity of commutativity for counter summaries): if two elements do
    not commute, no function of the letter counts computes the product. -/
theorem noncomm_count_obstruction (M : Mon A) [DecidableEq A] (x y : A)
    (h : Not (M.mul x y = M.mul y x)) :
    Not (exists F : (A -> Nat) -> A, forall w : List A, F (fun v => w.count v) = wprod M w) := by
  intro hF
  obtain ⟨F, hF⟩ := hF
  have hcnt : (fun v => [x, y].count v) = (fun v => [y, x].count v) := by
    funext v; simp [List.count_cons]; omega
  have e1 := hF [x, y]
  have e2 := hF [y, x]
  rw [hcnt, e2] at e1
  simp only [wprod, List.foldl, M.one_mul] at e1
  exact h e1.symm

theorem flipflop_count_obstruction :
    Not (exists F : (Fin 3 -> Nat) -> Fin 3,
      forall w : List (Fin 3), F (fun v => w.count v) = wprod flipflop w) :=
  noncomm_count_obstruction flipflop 1 2 (by decide)

theorem s3_count_obstruction :
    Not (exists F : (Fin 6 -> Nat) -> Fin 6,
      forall w : List (Fin 6), F (fun v => w.count v) = wprod s3 w) :=
  noncomm_count_obstruction s3 2 3 (by decide)

/-- OBSTRUCTION (max needs auxiliary state): no function of (aggregate, excised element)
    returns the max after excision: [5,5] and [5,3] collide. Max is commutative but not
    cancellative, so O(1) needs the pointer/counter state below, not the aggregate alone. -/
theorem max_aggregate_only_obstruction :
    Not (exists g : Nat -> Nat -> Nat, forall (pre : List Nat) (x : Nat) (post : List Nat),
      g (wprod maxNat (pre ++ x :: post)) x = wprod maxNat (pre ++ post)) := by
  intro h
  obtain ⟨g, hg⟩ := h
  have a := hg [] 5 [5]
  have b := hg [] 5 [3]
  have ea : wprod maxNat ([] ++ 5 :: [5]) = 5 := by decide
  have eb : wprod maxNat ([] ++ 5 :: [3]) = 5 := by decide
  have fa : wprod maxNat ([] ++ [5]) = 5 := by decide
  have fb : wprod maxNat ([] ++ [3]) = 3 := by decide
  rw [ea, fa] at a
  rw [eb, fb, a] at b
  exact absurd b (by decide)

/-! ## 9. Deletion-only max: O(1) amortized (pointer potential) -/

/-- Values are stored sorted descending (one-time preprocessing, outside the per-op bill);
    `al j` = position j still alive; `ptr` = first possibly-alive position. -/
def kill (al : Nat -> Bool) (i : Nat) : Nat -> Bool := fun j => if j = i then false else al j

def adv (al : Nat -> Bool) (T : Nat) : Nat -> Nat -> Nat
  | 0, p => p
  | f + 1, p => if p < T /\ al p = false then adv al T f (p + 1) else p

structure MaxState where
  al : Nat -> Bool
  ptr : Nat
  moves : Nat

def delStep (T : Nat) (s : MaxState) (i : Nat) : MaxState :=
  let al' := kill s.al i
  let p' := adv al' T T s.ptr
  { al := al', ptr := p', moves := s.moves + (p' - s.ptr) }

def runDel (T : Nat) (s : MaxState) (ds : List Nat) : MaxState := ds.foldl (delStep T) s

def initState : MaxState := { al := fun _ => true, ptr := 0, moves := 0 }

theorem adv_ge (al : Nat -> Bool) (T : Nat) (f p : Nat) : p <= adv al T f p := by
  induction f generalizing p with
  | zero => exact Nat.le_refl p
  | succ f ih =>
    simp only [adv]
    split
    . exact Nat.le_trans (Nat.le_succ p) (ih (p + 1))
    . exact Nat.le_refl p

theorem adv_le (al : Nat -> Bool) (T : Nat) (f p : Nat) (hp : p <= T) : adv al T f p <= T := by
  induction f generalizing p with
  | zero => exact hp
  | succ f ih =>
    simp only [adv]
    split
    . next h => exact ih (p + 1) h.1
    . exact hp

theorem adv_dead (al : Nat -> Bool) (T : Nat) (f p : Nat) :
    forall j, p <= j -> j < adv al T f p -> al j = false := by
  induction f generalizing p with
  | zero => intro j hj hlt; simp only [adv] at hlt; omega
  | succ f ih =>
    intro j hj hlt
    simp only [adv] at hlt
    split at hlt
    . next h =>
      cases Nat.eq_or_lt_of_le hj with
      | inl e => rw [<- e]; exact h.2
      | inr e => exact ih (p + 1) j e hlt
    . omega

theorem adv_stop (al : Nat -> Bool) (T : Nat) (f p : Nat) (hf : T <= p + f) :
    adv al T f p < T -> al (adv al T f p) = true := by
  induction f generalizing p with
  | zero => intro h; simp only [adv] at h; omega
  | succ f ih =>
    intro h
    by_cases c : p < T /\ al p = false
    . have e : adv al T (f + 1) p = adv al T f (p + 1) := by
        simp only [adv]; exact ite_eq_left_of_eq_true _ _ (eq_true c)
      rw [e] at h |-
      exact ih (p + 1) (by omega) h
    . have e : adv al T (f + 1) p = p := by
        simp only [adv]; exact ite_eq_right_of_eq_false _ _ (eq_false c)
      rw [e] at h |-
      cases hv : al p with
      | true => rfl
      | false => exact absurd (And.intro h hv) c

def Inv (T : Nat) (s : MaxState) : Prop :=
  s.ptr <= T /\ (forall j, j < s.ptr -> s.al j = false) /\
  (s.ptr < T -> s.al s.ptr = true) /\ s.moves = s.ptr

theorem delStep_inv (T : Nat) (s : MaxState) (i : Nat) (h : Inv T s) : Inv T (delStep T s i) := by
  obtain ⟨h1, h2, _, h4⟩ := h
  have hge := adv_ge (kill s.al i) T T s.ptr
  refine And.intro (adv_le _ T T s.ptr h1) (And.intro ?_ (And.intro ?_ ?_))
  . intro j hj
    by_cases hlt : j < s.ptr
    . show kill s.al i j = false
      unfold kill; split
      . rfl
      . exact h2 j hlt
    . exact adv_dead (kill s.al i) T T s.ptr j (by omega) hj
  . exact adv_stop (kill s.al i) T T s.ptr (by omega)
  . show s.moves + (adv (kill s.al i) T T s.ptr - s.ptr) = adv (kill s.al i) T T s.ptr
    omega

theorem runDel_inv (T : Nat) (ds : List Nat) : forall s, Inv T s -> Inv T (runDel T s ds) := by
  induction ds with
  | nil => intro s h; exact h
  | cons i ds ih => intro s h; exact ih (delStep T s i) (delStep_inv T s i h)

theorem runDel_sticky (T : Nat) (ds : List Nat) :
    forall s j, s.al j = false -> (runDel T s ds).al j = false := by
  induction ds with
  | nil => intro s j h; exact h
  | cons i ds ih =>
    intro s j h
    apply ih (delStep T s i) j
    show kill s.al i j = false
    unfold kill; split
    . rfl
    . exact h

theorem runDel_kills (T : Nat) (ds : List Nat) :
    forall s i, i ∈ ds -> (runDel T s ds).al i = false := by
  induction ds with
  | nil => intro s i h; cases h
  | cons k ds ih =>
    intro s i h
    cases List.mem_cons.mp h with
    | inl e =>
      rw [e]
      apply runDel_sticky T ds (delStep T s k) k
      show kill s.al k k = false
      simp [kill]
    | inr hm => exact ih (delStep T s k) i hm

/-- O(1) amortized deletion-only max. For ANY T and ANY deletion sequence: total pointer
    moves <= T (so |ds| deletions cost |ds| marks + <= T moves), every position before the
    pointer is dead, the pointer sits on an alive position (or at T = empty), and every
    excised position stays dead (sticky, no resurrection). With values sorted descending,
    the first alive position is the max, so the query is one lookup. -/
theorem max_commutative_deletion_witness (T : Nat) (ds : List Nat) :
    (runDel T initState ds).moves <= T /\
    (forall j, j < (runDel T initState ds).ptr -> (runDel T initState ds).al j = false) /\
    ((runDel T initState ds).ptr < T ->
      (runDel T initState ds).al (runDel T initState ds).ptr = true) /\
    (forall i, i ∈ ds -> (runDel T initState ds).al i = false) := by
  have h0 : Inv T initState := by
    refine And.intro (Nat.zero_le T) (And.intro ?_ (And.intro ?_ rfl))
    . intro j hj; exact absurd hj (Nat.not_lt_zero j)
    . intro _; rfl
  obtain ⟨h1, h2, h3, h4⟩ := runDel_inv T ds initState h0
  exact And.intro (h4 ▸ h1) (And.intro h2 (And.intro h3 (runDel_kills T ds initState)))

def maxAt (vals : List Nat) (s : MaxState) : Nat := vals.getD s.ptr 0

def coldMax (vals : List Nat) (dead : List Nat) : Nat :=
  ((List.range vals.length).filter (fun j => Not (j ∈ dead))).foldl
    (fun m j => Nat.max m (vals.getD j 0)) 0

/-- Concrete Hot == Cold witness: sorted values [9,7,7,4,2], delete positions 0,2,1. -/
theorem max_hot_eq_cold_witness :
    maxAt [9, 7, 7, 4, 2] (runDel 5 initState [0, 2, 1]) = 4 /\
    coldMax [9, 7, 7, 4, 2] [0, 2, 1] = 4 /\
    (runDel 5 initState [0, 2, 1]).moves = 3 /\
    maxAt [9, 7, 7, 4, 2] (runDel 5 initState [0, 2]) = 7 /\
    coldMax [9, 7, 7, 4, 2] [0, 2] = 7 := by
  decide

end V8M05

#print axioms V8M05.comm_vs_aperiodic_vs_group_separation
#print axioms V8M05.prefix_zd_reduces_to_group_excision
#print axioms V8M05.s3_nonabelian_group_witness
#print axioms V8M05.max_commutative_deletion_witness
#print axioms V8M05.aperiodic_flipflop_witness
#print axioms V8M05.s3_prefix_parity
#print axioms V8M05.s3_prefix_z3
#print axioms V8M05.commutative_no_prefix_decoder
#print axioms V8M05.noncomm_count_obstruction
#print axioms V8M05.max_aggregate_only_obstruction
#print axioms V8M05.comm_order_invariance
#print axioms V8M05.zg_imp_sg
#print axioms V8M05.aperiodic_imp_sg
#print axioms V8M05.classify_witnesses
#print axioms V8M05.max_hot_eq_cold_witness
