import Init

/-!
# V7-M31 / Wall 6 — 37-Byte ExecWitness FIRE-Frame Binding,
# Monotonic-Epoch DAG Acyclicity & Dual Openings

Pure `Init`, Lean 4.36.0, `-DwarningAsError=true`. No escape hatches and no custom axioms:
every proof is kernel-checked and depends only on the standard Lean axioms.

Synthesised from the two Stage-1 W6 scouts (C06: `canon`, append-only admission, chain
binding; A06: versioned edges, strict-epoch ranking, dual clear/masked frames).

## §1 Byte layer (the real 37-byte wire)
* `encClear`: v5 private clear frame `<IBqq` + 16-byte digest (little-endian), 37 bytes.
* `encMask`: v6 masked transport `>BI` header + (`>qq` ‖ digest16) XOR a 32-byte pad
  (big-endian), 37 bytes.
* `decClear_encClear`, `decMask_encMask`: strict-length decoders invert the encoders on
  every in-range wire; `encClear_inj`: a clear frame has exactly one opening.

## §2 ExecWitness chain
* `chainOk` / `verifyTrace` mirror `AnchoredV4ExecWitnessLog.verify_anchored_frames`
  (sequence continuity from 1, wire ranges, chain recomputation, pinned `(count, tip)`).
* `emit_accepted`: the honest emitter is always accepted (realizability).
* `chain_binding`: under the collision-resistance abstraction `InjW` (an assumption about
  SHA-256, NOT provable for it), one pinned `(count, tip)` admits exactly one frame list.
* `byteLink_inj`: hashing the 37 clear bytes yields `InjW` from injectivity on bytes.

## §3 FIRE-frame binding & versioned edges
* `accepted_trace_binds_deps` (key): every trace accepted against a pinned anchor yields
  the same canonical `deps(u)`, and `p ∈ deps(u)` iff some accepted FIRE frame names `p`.
* `bindRec_perm`: `k!` invariance — reordering fired frames never changes `deps(u)`.
* `accepted_iff_exact_version_edges` (key): decidable admission holds iff the id is
  fresh, every earlier epoch is smaller, and every FIRE frame names an in-domain version
  `(id, epoch)` that exists EXACTLY in the dictionary with a strictly smaller epoch.

## §4 Monotonic-epoch DAG acyclicity
* `monotonic_epoch_dag_acyclic` (key): any dictionary with unique ids whose every edge
  strictly decreases the creation epoch has no ancestry cycle (order-free, versions may
  be pre-allocated). `accepted_ledger_acyclic`: append-only accepted ledgers qualify.
* Obstruction `equal_epoch_cycle`: with `≤` instead of `<`, a 2-cycle is admitted.

## §5 Dual openings
* `dual_opening_refines`, `dual_trace_refines`, `dual_public_deps`: an accepted private
  opening makes the public clear frame and the masked frame decode to the same wire, and
  the deps read off the public clear stream equal the deps bound to the private trace.
* Obstructions: `pad_reuse_leaks` (one pad on two frames leaks the XOR of the plaintexts),
  `short_frame_rejected` (strict 37-byte length check).

## §6 Truncation countermodel
* `truncation_drops_dep_countermodel` (key): dropping the last FIRE frame of an honest
  trace yields a trace that a SELF-supplied anchor accepts, whose `deps` lose a parent and
  whose poison cone misses the derived skill; the PINNED anchor rejects it.
-/

set_option autoImplicit false

namespace Jubilee.V7.M31

/-! ## §1. Byte layer -/

def seqBytes : Nat := 4
def tagBytes : Nat := 1
def argBytes : Nat := 8
def digestBytes : Nat := 16

/-- Wire size of one ExecWitness frame: `<IBqq` (21 bytes) plus a 16-byte digest. -/
def frameBytes : Nat := seqBytes + tagBytes + argBytes + argBytes + digestBytes

theorem frameBytes_eq : frameBytes = 37 := rfl

/-- ExecWitness tag for "skill fired in this trace" (tag budget 0..15). -/
def TAG_FIRE : Nat := 9

/-- ExecWitness tag for "derived skill admitted to `D_audit`". -/
def TAG_DERIVE : Nat := 10

/-- One logical ExecWitness frame. `arg0`, `arg1` model the non-negative half of the
signed int64 range (version ids and epochs are non-negative). -/
structure Wire where
  seq    : Nat
  tag    : Nat
  arg0   : Nat
  arg1   : Nat
  digest : Nat
  deriving DecidableEq, Repr

/-- Wire-range check of `_valid_wire_ints` plus the 16-byte digest bound. -/
def wireOk (w : Wire) : Bool :=
  decide (1 ≤ w.seq) && decide (w.seq < 2 ^ 32) && decide (w.tag ≤ 15) &&
    decide (w.arg0 < 2 ^ 63) && decide (w.arg1 < 2 ^ 63) && decide (w.digest < 2 ^ 128)

/-- Little-endian encoding of `n` in `k` bytes. -/
def le : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => n % 256 :: le k (n / 256)

/-- Big-endian encoding of `n` in `k` bytes. -/
def be (k n : Nat) : List Nat := (le k n).reverse

/-- Little-endian decoding. -/
def decLE : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * decLE bs

theorem le_length : ∀ k n : Nat, (le k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [le, le_length k (n / 256)]

theorem be_length (k n : Nat) : (be k n).length = k := by
  simp [be, le_length]

theorem decLE_le : ∀ k n : Nat, n < 256 ^ k → decLE (le k n) = n
  | 0, n, h => by
    simp only [Nat.pow_zero] at h
    simp only [le, decLE]
    omega
  | k + 1, n, h => by
    have h' : n / 256 < 256 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rw [Nat.pow_succ] at h
      exact h
    simp only [le, decLE, decLE_le k (n / 256) h']
    exact Nat.mod_add_div n 256

/-- Consume exactly `k` raw bytes. -/
def takeRaw : Nat → List Nat → Option (List Nat × List Nat)
  | 0, bs => some ([], bs)
  | _ + 1, [] => none
  | k + 1, b :: bs => (takeRaw k bs).map (fun p => (b :: p.1, p.2))

theorem takeRaw_app : ∀ (l r : List Nat), takeRaw l.length (l ++ r) = some (l, r)
  | [], _ => rfl
  | b :: l, r => by simp [takeRaw, takeRaw_app l r]

def takeLE (k : Nat) (bs : List Nat) : Option (Nat × List Nat) :=
  (takeRaw k bs).map (fun p => (decLE p.1, p.2))

def takeBE (k : Nat) (bs : List Nat) : Option (Nat × List Nat) :=
  (takeRaw k bs).map (fun p => (decLE p.1.reverse, p.2))

theorem takeLE_enc (k n : Nat) (r : List Nat) (h : n < 256 ^ k) :
    takeLE k (le k n ++ r) = some (n, r) := by
  have e := takeRaw_app (le k n) r
  rw [le_length] at e
  simp [takeLE, e, decLE_le k n h]

theorem takeBE_enc (k n : Nat) (r : List Nat) (h : n < 256 ^ k) :
    takeBE k (be k n ++ r) = some (n, r) := by
  have e := takeRaw_app (be k n) r
  rw [be_length] at e
  unfold takeBE
  rw [e]
  simp [be, decLE_le k n h]

/-- Byte-wise XOR (truncating to the shorter list). -/
def xorB : List Nat → List Nat → List Nat
  | a :: as, p :: ps => (a ^^^ p) :: xorB as ps
  | _, _ => []

theorem xorB_length : ∀ (as ps : List Nat), as.length = ps.length →
    (xorB as ps).length = as.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: as, _ :: ps, h => by
    simp only [xorB, List.length_cons]
    rw [xorB_length as ps (by simpa using h)]

theorem xorB_xorB : ∀ (as ps : List Nat), as.length = ps.length →
    xorB (xorB as ps) ps = as
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, p :: ps, h => by
    simp only [xorB]
    rw [xorB_xorB as ps (by simpa using h), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- v5 private clear frame: `struct.pack("<IBqq", seq, tag, arg0, arg1) + digest16`. -/
def encClear (w : Wire) : List Nat :=
  le 4 w.seq ++ (le 1 w.tag ++ (le 8 w.arg0 ++ (le 8 w.arg1 ++ le 16 w.digest)))

/-- v6 masked transport: `pack(">BI", tag, seq) + XOR(pack(">qq", arg0, arg1) + digest16, pad)`.
The 16 digest bytes are the same raw bytes as in the clear frame (so `le 16`). -/
def encMask (pad : List Nat) (w : Wire) : List Nat :=
  be 1 w.tag ++ (be 4 w.seq ++ xorB (be 8 w.arg0 ++ (be 8 w.arg1 ++ le 16 w.digest)) pad)

/-- Strict-length clear decoder. -/
def decClear (bs : List Nat) : Option Wire :=
  if bs.length = 37 then
    (takeLE 4 bs).bind fun a =>
    (takeLE 1 a.2).bind fun b =>
    (takeLE 8 b.2).bind fun c =>
    (takeLE 8 c.2).bind fun d =>
    (takeLE 16 d.2).bind fun e =>
      if e.2 = [] then some ⟨a.1, b.1, c.1, d.1, e.1⟩ else none
  else none

/-- Strict-length masked decoder (explicit header + pad-length checks). -/
def decMask (pad : List Nat) (bs : List Nat) : Option Wire :=
  if bs.length = 37 ∧ pad.length = 32 then
    (takeBE 1 bs).bind fun t =>
    (takeBE 4 t.2).bind fun s =>
    (takeBE 8 (xorB s.2 pad)).bind fun c =>
    (takeBE 8 c.2).bind fun d =>
    (takeLE 16 d.2).bind fun e =>
      if e.2 = [] then some ⟨s.1, t.1, c.1, d.1, e.1⟩ else none
  else none

theorem encClear_length (w : Wire) : (encClear w).length = 37 := by
  simp [encClear, le_length]

theorem encMask_length (pad : List Nat) (w : Wire) (hp : pad.length = 32) :
    (encMask pad w).length = 37 := by
  have hx : (be 8 w.arg0 ++ (be 8 w.arg1 ++ le 16 w.digest)).length = pad.length := by
    simp [be_length, le_length, hp]
  simp only [encMask, List.length_append, be_length, le_length, xorB_length _ _ hx]

/-- In-range wires fit their byte widths. -/
theorem wire_bounds {w : Wire} (h : wireOk w = true) :
    w.seq < 256 ^ 4 ∧ w.tag < 256 ^ 1 ∧ w.arg0 < 256 ^ 8 ∧ w.arg1 < 256 ^ 8 ∧
      w.digest < 256 ^ 16 := by
  simp only [wireOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨Nat.lt_of_lt_of_le h1 (by decide), by omega, Nat.lt_of_lt_of_le h3 (by decide),
    Nat.lt_of_lt_of_le h4 (by decide), Nat.lt_of_lt_of_le h5 (by decide)⟩

/-- The clear decoder inverts the clear encoder. -/
theorem decClear_encClear {w : Wire} (h : wireOk w = true) :
    decClear (encClear w) = some w := by
  obtain ⟨hs, ht, h0, h1, hd⟩ := wire_bounds h
  have hd' := takeLE_enc 16 w.digest [] hd
  rw [List.append_nil] at hd'
  simp only [decClear, encClear_length, ite_true]
  simp only [encClear, takeLE_enc _ _ _ hs, takeLE_enc _ _ _ ht, takeLE_enc _ _ _ h0,
    takeLE_enc _ _ _ h1, hd', Option.bind_some, ite_true]

/-- The masked decoder inverts the masked encoder under the same 32-byte pad. -/
theorem decMask_encMask {w : Wire} (h : wireOk w = true) (pad : List Nat)
    (hp : pad.length = 32) : decMask pad (encMask pad w) = some w := by
  obtain ⟨hs, ht, h0, h1, hd⟩ := wire_bounds h
  have hd' := takeLE_enc 16 w.digest [] hd
  rw [List.append_nil] at hd'
  have hx : (be 8 w.arg0 ++ (be 8 w.arg1 ++ le 16 w.digest)).length = pad.length := by
    simp [be_length, le_length, hp]
  have hun := xorB_xorB _ _ hx
  simp only [decMask, encMask_length pad w hp, hp, and_self, ite_true]
  simp only [encMask, takeBE_enc _ _ _ ht, takeBE_enc _ _ _ hs, Option.bind_some, hun,
    takeBE_enc _ _ _ h0, takeBE_enc _ _ _ h1, hd', ite_true]

/-- A clear frame has exactly one in-range opening. -/
theorem encClear_inj {w w' : Wire} (h : wireOk w = true) (h' : wireOk w' = true)
    (e : encClear w = encClear w') : w = w' := by
  have a := decClear_encClear h
  rw [e, decClear_encClear h'] at a
  exact (Option.some.inj a).symm

/-- One shared pad on two frames leaks the XOR of the two plaintexts (no pad needed). -/
theorem xorB_cancel : ∀ (as bs ps : List Nat), as.length = ps.length → bs.length = ps.length →
    xorB (xorB as ps) (xorB bs ps) = xorB as bs
  | [], [], [], _, _ => rfl
  | [], _, _ :: _, h, _ => by simp at h
  | _ :: _, _, [], h, _ => by simp at h
  | _, [], _ :: _, _, h => by simp at h
  | _, _ :: _, [], _, h => by simp at h
  | a :: as, b :: bs, p :: ps, ha, hb => by
    simp only [xorB]
    rw [xorB_cancel as bs ps (by simpa using ha) (by simpa using hb)]
    congr 1
    rw [Nat.xor_assoc, ← Nat.xor_assoc p, Nat.xor_comm p b, Nat.xor_assoc, Nat.xor_self,
      Nat.xor_zero]

/-! ## §2. ExecWitness chain -/

/-- A logged frame: the wire plus its 32-byte chain hash (abstracted as `Nat`). -/
structure Frame where
  w     : Wire
  chain : Nat
  deriving DecidableEq, Repr

/-- Chain step `H(prev ‖ wire)`; abstract so that the binding assumption is explicit. -/
abbrev Link := Nat → Wire → Nat

/-- Collision-resistance abstraction on in-range wires (an ASSUMPTION for SHA-256). -/
def InjW (L : Link) : Prop :=
  ∀ c c' w w', wireOk w = true → wireOk w' = true → L c w = L c' w' → c = c' ∧ w = w'

def frameOk (L : Link) (cur i : Nat) (f : Frame) : Bool :=
  f.w.seq == i && wireOk f.w && f.chain == L cur f.w

/-- Recompute the chain from `cur`, expecting sequence numbers `i, i+1, …`. -/
def chainOk (L : Link) : Nat → Nat → List Frame → Option Nat
  | cur, _, [] => some cur
  | cur, i, f :: fs => if frameOk L cur i f then chainOk L f.chain (i + 1) fs else none

/-- `verify_anchored_frames`: count, sequence from 1, ranges, chain, pinned tip. -/
def verifyTrace (L : Link) (g anchorSeq anchorTip : Nat) (fs : List Frame) : Bool :=
  fs.length == anchorSeq && chainOk L g 1 fs == some anchorTip

/-- An event to be recorded (`record_transition`). -/
structure Ev where
  tag    : Nat
  arg0   : Nat
  arg1   : Nat
  digest : Nat
  deriving DecidableEq, Repr

def Ev.wire (e : Ev) (i : Nat) : Wire := ⟨i, e.tag, e.arg0, e.arg1, e.digest⟩

def evOk (e : Ev) : Bool :=
  decide (e.tag ≤ 15) && decide (e.arg0 < 2 ^ 63) && decide (e.arg1 < 2 ^ 63) &&
    decide (e.digest < 2 ^ 128)

/-- Honest emitter. -/
def emit (L : Link) : Nat → Nat → List Ev → List Frame
  | _, _, [] => []
  | cur, i, e :: es => ⟨e.wire i, L cur (e.wire i)⟩ :: emit L (L cur (e.wire i)) (i + 1) es

def emitTip (L : Link) : Nat → Nat → List Ev → Nat
  | cur, _, [] => cur
  | cur, i, e :: es => emitTip L (L cur (e.wire i)) (i + 1) es

theorem emit_length (L : Link) : ∀ (cur i : Nat) (es : List Ev), (emit L cur i es).length = es.length
  | _, _, [] => rfl
  | cur, i, _ :: es => by simp [emit, emit_length L _ (i + 1) es]

/-- **Realizability.** The honest emitter is accepted by the chain checker. -/
theorem emit_accepted (L : Link) :
    ∀ (es : List Ev) (cur i : Nat), (∀ e ∈ es, evOk e = true) → 1 ≤ i →
      i + es.length ≤ 2 ^ 32 → chainOk L cur i (emit L cur i es) = some (emitTip L cur i es)
  | [], _, _, _, _, _ => rfl
  | e :: es, cur, i, hok, hi, hlen => by
    have he := hok e (List.mem_cons_self ..)
    simp only [evOk, Bool.and_eq_true, decide_eq_true_eq] at he
    have hw : frameOk L cur i ⟨e.wire i, L cur (e.wire i)⟩ = true := by
      simp only [List.length_cons] at hlen
      have hi2 : i < 2 ^ 32 := by omega
      simp [frameOk, Ev.wire, wireOk, he.1.1.1, he.1.1.2, he.1.2, he.2, hi, hi2]
    simp only [emit, emitTip, chainOk, hw, ite_true]
    exact emit_accepted L es _ (i + 1) (fun x hx => hok x (List.mem_cons_of_mem _ hx))
      (by omega) (by simp only [List.length_cons] at hlen; omega)

/-- **Chain binding.** Under `InjW`, equal-length accepted frame lists that reach the same
tip from sequence `i` start from the same state and are identical. -/
theorem chain_binding {L : Link} (inj : InjW L) :
    ∀ (fs fs' : List Frame) (c c' i t : Nat), fs.length = fs'.length →
      chainOk L c i fs = some t → chainOk L c' i fs' = some t → c = c' ∧ fs = fs' := by
  intro fs
  induction fs with
  | nil =>
    intro fs' c c' i t hl h h'
    cases fs' with
    | nil =>
      simp only [chainOk, Option.some.injEq] at h h'
      exact ⟨h.trans h'.symm, rfl⟩
    | cons _ _ => simp at hl
  | cons f fs ih =>
    intro fs' c c' i t hl h h'
    cases fs' with
    | nil => simp at hl
    | cons f' fs' =>
      simp only [chainOk] at h h'
      cases hf : frameOk L c i f with
      | false => simp only [hf, Bool.false_eq_true, ↓reduceIte] at h; simp at h
      | true =>
        cases hf' : frameOk L c' i f' with
        | false => simp only [hf', Bool.false_eq_true, ↓reduceIte] at h'; simp at h'
        | true =>
          simp only [hf, ↓reduceIte] at h
          simp only [hf', ↓reduceIte] at h'
          obtain ⟨e1, e2⟩ := ih fs' f.chain f'.chain (i + 1) t (by simpa using hl) h h'
          simp only [frameOk, Bool.and_eq_true, beq_iff_eq] at hf hf'
          obtain ⟨ec, ew⟩ := inj c c' f.w f'.w hf.1.2 hf'.1.2 (hf.2.symm.trans (e1.trans hf'.2))
          refine ⟨ec, ?_⟩
          have hff : f = f' := by
            cases f
            cases f'
            simp only [Frame.mk.injEq]
            exact ⟨ew, e1⟩
          rw [hff, e2]

/-- Hashing the 37 clear bytes: `link(prev, w) = H(prev, encClear w)`. -/
def byteLink (H : Nat → List Nat → Nat) : Link := fun c w => H c (encClear w)

/-- **37-byte binding.** A hash that is jointly injective on (state, bytes) gives `InjW`. -/
theorem byteLink_inj {H : Nat → List Nat → Nat}
    (hH : ∀ c c' b b', H c b = H c' b' → c = c' ∧ b = b') : InjW (byteLink H) := by
  intro c c' w w' hw hw' e
  obtain ⟨ec, eb⟩ := hH c c' _ _ e
  exact ⟨ec, encClear_inj hw hw' eb⟩

/-! ## §3. FIRE-frame binding & versioned edges -/

/-- Version ids named by the FIRE-tag frames, in trace order. -/
def fireOf (ws : List Wire) : List Nat := (ws.filter (fun w => w.tag == TAG_FIRE)).map Wire.arg0

/-- Canonical dependency set over the id domain `[0, B)`: ascending, duplicate-free. -/
def canon (B : Nat) (xs : List Nat) : List Nat := (List.range B).filter (fun i => decide (i ∈ xs))

structure Rec where
  id    : Nat
  epoch : Nat
  deps  : List Nat
  deriving DecidableEq, Repr

abbrev Ledger := List Rec

/-- The derivation record bound to an accepted trace: `deps(u) = canon B (FIRE arg0s)`. -/
def bindRec (B u e : Nat) (fs : List Frame) : Rec := ⟨u, e, canon B (fireOf (fs.map Frame.w))⟩

theorem mem_canon (B : Nat) (xs : List Nat) (i : Nat) : i ∈ canon B xs ↔ i < B ∧ i ∈ xs := by
  simp [canon, List.mem_filter, List.mem_range]

theorem mem_fireOf (fs : List Frame) (p : Nat) :
    p ∈ fireOf (fs.map Frame.w) ↔ ∃ f ∈ fs, f.w.tag = TAG_FIRE ∧ f.w.arg0 = p := by
  simp only [fireOf, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨w, ⟨⟨f, hf, rfl⟩, ht⟩, rfl⟩
    exact ⟨f, hf, ht, rfl⟩
  · rintro ⟨f, hf, ht, rfl⟩
    exact ⟨f.w, ⟨⟨f, hf, rfl⟩, ht⟩, rfl⟩

theorem mem_deps (B u e : Nat) (fs : List Frame) (p : Nat) :
    p ∈ (bindRec B u e fs).deps ↔ p < B ∧ ∃ f ∈ fs, f.w.tag = TAG_FIRE ∧ f.w.arg0 = p := by
  simp only [bindRec, mem_canon, mem_fireOf]

theorem canon_perm (B : Nat) {xs ys : List Nat} (p : xs.Perm ys) : canon B xs = canon B ys := by
  simp only [canon, p.mem_iff]

/-- **`k!` invariance.** Any reordering of the fired frames binds the same record. -/
theorem bindRec_perm (B u e : Nat) {fs fs' : List Frame}
    (p : (fs.map Frame.w).Perm (fs'.map Frame.w)) : bindRec B u e fs = bindRec B u e fs' := by
  simp only [bindRec, fireOf]
  rw [canon_perm B ((p.filter _).map Wire.arg0)]

/-- **KEY (W6-A). Accepted ExecWitness traces bind `deps(u)`.** Two traces accepted against
the same pinned anchor `(n, tip)` bind the same record, and `p ∈ deps(u)` iff `p` is
in-domain and an accepted FIRE-tag frame names `p`. -/
theorem accepted_trace_binds_deps {L : Link} (inj : InjW L) (B u e g n tip : Nat)
    {fs fs' : List Frame} (h : verifyTrace L g n tip fs = true)
    (h' : verifyTrace L g n tip fs' = true) :
    bindRec B u e fs = bindRec B u e fs' ∧
      ∀ p, p ∈ (bindRec B u e fs).deps ↔ p < B ∧ ∃ f ∈ fs, f.w.tag = TAG_FIRE ∧ f.w.arg0 = p := by
  simp only [verifyTrace, Bool.and_eq_true, beq_iff_eq] at h h'
  have hl : fs.length = fs'.length := h.1.trans h'.1.symm
  obtain ⟨_, hfs⟩ := chain_binding inj fs fs' g g 1 tip hl h.2 h'.2
  exact ⟨by rw [hfs], mem_deps B u e fs⟩

/-- Ids in the ledger are all different from `u`. -/
def fresh (D : Ledger) (u : Nat) : Bool := D.all (fun q => q.id != u)

/-- A FIRE frame is an accepted version edge into a derivation at epoch `e`. -/
def edgeOk (D : Ledger) (B e : Nat) (w : Wire) : Bool :=
  decide (w.arg0 < B) && decide (w.arg1 < e) && D.any (fun q => q.id == w.arg0 && q.epoch == w.arg1)

def fireWires (fs : List Frame) : List Wire := (fs.map Frame.w).filter (fun w => w.tag == TAG_FIRE)

/-- Decidable admission of a derivation of `u` at epoch `e` from an accepted trace. -/
def acceptDerive (D : Ledger) (B u e : Nat) (fs : List Frame) : Bool :=
  fresh D u && D.all (fun q => decide (q.epoch < e)) && (fireWires fs).all (edgeOk D B e)

/-- **KEY (W6-A). Exact version edges.** Admission holds iff the id is fresh, all earlier
epochs are smaller, and every FIRE frame names an in-domain version that exists EXACTLY as
`(id, epoch) = (arg0, arg1)` in the dictionary with `epoch < e`. -/
theorem accepted_iff_exact_version_edges (D : Ledger) (B u e : Nat) (fs : List Frame) :
    acceptDerive D B u e fs = true ↔
      (∀ q ∈ D, q.id ≠ u) ∧ (∀ q ∈ D, q.epoch < e) ∧
        ∀ f ∈ fs, f.w.tag = TAG_FIRE →
          f.w.arg0 < B ∧ f.w.arg1 < e ∧ ∃ q ∈ D, q.id = f.w.arg0 ∧ q.epoch = f.w.arg1 := by
  simp only [acceptDerive, fresh, edgeOk, fireWires, Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq, decide_eq_true_eq, List.mem_filter, List.mem_map, beq_iff_eq,
    List.any_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun f hf ht => ?_⟩
    obtain ⟨⟨a, b⟩, q, hq, c, d⟩ := h3 f.w ⟨⟨f, hf, rfl⟩, ht⟩
    exact ⟨a, b, q, hq, c, d⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rintro w ⟨⟨f, hf, rfl⟩, ht⟩
    obtain ⟨a, b, q, hq, c, d⟩ := h3 f hf ht
    exact ⟨⟨a, b⟩, q, hq, c, d⟩

/-- Under admission the record's edges are EXACTLY the FIRE-named versions, each resolving
to a strictly older dictionary entry. -/
theorem accepted_edges_exact {D : Ledger} {B u e : Nat} {fs : List Frame}
    (h : acceptDerive D B u e fs = true) :
    (∀ p, p ∈ (bindRec B u e fs).deps ↔ ∃ f ∈ fs, f.w.tag = TAG_FIRE ∧ f.w.arg0 = p) ∧
      ∀ p ∈ (bindRec B u e fs).deps, ∃ q ∈ D, q.id = p ∧ q.epoch < e := by
  have H := (accepted_iff_exact_version_edges D B u e fs).mp h
  refine ⟨fun p => ?_, fun p hp => ?_⟩
  · rw [mem_deps]
    constructor
    · exact fun x => x.2
    · rintro ⟨f, hf, ht, rfl⟩
      exact ⟨(H.2.2 f hf ht).1, f, hf, ht, rfl⟩
  · obtain ⟨_, f, hf, ht, rfl⟩ := (mem_deps B u e fs p).mp hp
    obtain ⟨_, hlt, q, hq, hid, hep⟩ := H.2.2 f hf ht
    exact ⟨q, hq, hid, hep ▸ hlt⟩

/-- `k!` invariance of admission: reordering the trace never changes the verdict. -/
theorem acceptDerive_perm (D : Ledger) (B u e : Nat) {fs fs' : List Frame} (p : fs.Perm fs') :
    acceptDerive D B u e fs = acceptDerive D B u e fs' := by
  apply Bool.eq_iff_iff.mpr
  rw [accepted_iff_exact_version_edges, accepted_iff_exact_version_edges]
  simp only [p.mem_iff]

/-! ## §4. Monotonic-epoch DAG acyclicity -/

/-- Ancestry: transitive closure of recorded dependency edges. -/
inductive Anc (D : Ledger) : Rec → Rec → Prop
  | one {a b : Rec} : a ∈ D → b ∈ D → b.id ∈ a.deps → Anc D a b
  | trans {a b c : Rec} : Anc D a b → Anc D b c → Anc D a c

def IdsUnique (D : Ledger) : Prop := ∀ q ∈ D, ∀ q' ∈ D, q.id = q'.id → q = q'

/-- Every edge resolves to a dictionary version with a strictly smaller creation epoch. -/
def StrictEdges (D : Ledger) : Prop := ∀ r ∈ D, ∀ p ∈ r.deps, ∃ q ∈ D, q.id = p ∧ q.epoch < r.epoch

/-- The weakened guard (`≤`). -/
def WeakEdges (D : Ledger) : Prop := ∀ r ∈ D, ∀ p ∈ r.deps, ∃ q ∈ D, q.id = p ∧ q.epoch ≤ r.epoch

theorem anc_epoch_lt {D : Ledger} (hu : IdsUnique D) (hs : StrictEdges D) {a b : Rec}
    (h : Anc D a b) : b.epoch < a.epoch := by
  induction h with
  | one ha hb hab =>
    obtain ⟨q, hq, hid, hlt⟩ := hs _ ha _ hab
    rw [← hu q hq _ hb hid]
    exact hlt
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih2 ih1

/-- **KEY (W6-A). Monotonic-epoch DAG acyclicity.** A dictionary with unique version ids in
which every edge strictly decreases the creation epoch has no ancestry cycle, whatever the
order in which versions were allocated or admitted. -/
theorem monotonic_epoch_dag_acyclic {D : Ledger} (hu : IdsUnique D) (hs : StrictEdges D) :
    ∀ a, ¬ Anc D a a := fun _ hc => Nat.lt_irrefl _ (anc_epoch_lt hu hs hc)

/-- Append-only admission from accepted traces. -/
inductive Accepted (B : Nat) : Ledger → Prop
  | nil : Accepted B []
  | snoc {D : Ledger} {u e : Nat} {fs : List Frame} :
      Accepted B D → acceptDerive D B u e fs = true → Accepted B (D ++ [bindRec B u e fs])

theorem accepted_unique {B : Nat} {D : Ledger} (h : Accepted B D) : IdsUnique D := by
  induction h with
  | nil => intro q hq; simp at hq
  | @snoc D u e fs _ ha ih =>
    have H := (accepted_iff_exact_version_edges D B u e fs).mp ha
    intro q hq q' hq' hid
    rcases List.mem_append.mp hq with hq | hq <;> rcases List.mem_append.mp hq' with hq' | hq'
    · exact ih q hq q' hq' hid
    · rw [List.mem_singleton.mp hq'] at hid
      exact absurd hid (H.1 q hq)
    · rw [List.mem_singleton.mp hq] at hid
      exact absurd hid.symm (H.1 q' hq')
    · rw [List.mem_singleton.mp hq, List.mem_singleton.mp hq']

theorem accepted_strict {B : Nat} {D : Ledger} (h : Accepted B D) : StrictEdges D := by
  induction h with
  | nil => intro r hr; simp at hr
  | @snoc D u e fs _ ha ih =>
    intro r hr p hp
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨q, hq, hid, hlt⟩ := ih r hr p hp
      exact ⟨q, List.mem_append_left _ hq, hid, hlt⟩
    · rw [List.mem_singleton.mp hr] at hp ⊢
      obtain ⟨q, hq, hid, hlt⟩ := (accepted_edges_exact ha).2 p hp
      exact ⟨q, List.mem_append_left _ hq, hid, hlt⟩

/-- Every ledger built from accepted traces is a DAG. -/
theorem accepted_ledger_acyclic {B : Nat} {D : Ledger} (h : Accepted B D) : ∀ a, ¬ Anc D a a :=
  monotonic_epoch_dag_acyclic (accepted_unique h) (accepted_strict h)

/-- Creation epochs strictly increase along an accepted ledger. -/
theorem accepted_epochs_increase {B : Nat} {D : Ledger} (h : Accepted B D) :
    ∀ (L₁ L₂ : Ledger) (a b : Rec), D = L₁ ++ a :: L₂ → b ∈ L₂ → a.epoch < b.epoch := by
  induction h with
  | nil => intro L₁ L₂ a b hD _; simp at hD
  | @snoc D u e fs _ ha ih =>
    intro L₁ L₂ a b hD hb
    have H := (accepted_iff_exact_version_edges D B u e fs).mp ha
    rcases List.eq_nil_or_concat L₂ with h2 | ⟨L₃, x, h3⟩
    · rw [h2] at hb; simp at hb
    · rw [List.concat_eq_append] at h3
      rw [h3] at hD hb
      have hD' : D ++ [bindRec B u e fs] = (L₁ ++ a :: L₃) ++ [x] := by
        rw [hD]; simp
      obtain ⟨hD1, hx⟩ := List.append_inj' hD' rfl
      rcases List.mem_append.mp hb with hb | hb
      · exact ih L₁ L₃ a b hD1 hb
      · have hxb : b = x := List.mem_singleton.mp hb
        have hxr : x = bindRec B u e fs := (List.cons.inj hx).1.symm
        rw [hxb, hxr]
        exact H.2.1 a (by rw [hD1]; simp)

/-- Weak-epoch witnesses: two versions at the same epoch 5 reading each other. -/
def wc1 : Rec := ⟨1, 5, [2]⟩
def wc2 : Rec := ⟨2, 5, [1]⟩
def wcyc : Ledger := [wc1, wc2]

/-- **OBSTRUCTION. Strict epochs are necessary.** With the `≤` guard (equal epochs allowed)
and unique ids, a dictionary admits the 2-cycle `1 → 2 → 1`; the strict guard rejects it. -/
theorem equal_epoch_cycle :
    IdsUnique wcyc ∧ WeakEdges wcyc ∧ Anc wcyc wc1 wc1 ∧ ¬ StrictEdges wcyc := by
  have hu : IdsUnique wcyc := by unfold IdsUnique; decide
  have hc : Anc wcyc wc1 wc1 :=
    Anc.trans (Anc.one (b := wc2) (by decide) (by decide) (by decide))
      (Anc.one (by decide) (by decide) (by decide))
  exact ⟨hu, by unfold WeakEdges; decide, hc,
    fun hs => monotonic_epoch_dag_acyclic hu hs wc1 hc⟩

/-! ## §5. Dual openings -/

/-- A private `D_audit` entry: the opened frame, its pad, and both public 37-byte frames. -/
structure Entry where
  fr     : Frame
  pad    : List Nat
  clear  : List Nat
  masked : List Nat
  deriving DecidableEq, Repr

/-- Private opening check of one dual frame. -/
def openDual (x : Entry) : Bool :=
  wireOk x.fr.w && x.pad.length == 32 && x.clear == encClear x.fr.w &&
    x.masked == encMask x.pad x.fr.w

/-- Paired check: chain over the opened frames + every dual opening. -/
def verifyDual (L : Link) (g n tip : Nat) (xs : List Entry) : Bool :=
  verifyTrace L g n tip (xs.map Entry.fr) && xs.all openDual

/-- **Dual-frame refinement (one entry).** Both public frames are 37 bytes and decode to the
privately opened wire. -/
theorem dual_opening_refines {x : Entry} (h : openDual x = true) :
    decClear x.clear = some x.fr.w ∧ decMask x.pad x.masked = some x.fr.w ∧
      x.clear.length = 37 ∧ x.masked.length = 37 := by
  simp only [openDual, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hw, hp⟩, hc⟩, hm⟩ := h
  rw [hc, hm]
  exact ⟨decClear_encClear hw, decMask_encMask hw _ hp, encClear_length _,
    encMask_length _ _ hp⟩

/-- **Uniqueness.** The public clear frame determines the private opening. -/
theorem dual_opening_unique {x y : Entry} (hx : openDual x = true) (hy : openDual y = true)
    (e : x.clear = y.clear) : x.fr.w = y.fr.w := by
  have a := (dual_opening_refines hx).1
  rw [e, (dual_opening_refines hy).1] at a
  exact (Option.some.inj a).symm

theorem filterMap_of_all {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = some (g x)) → xs.filterMap f = xs.map g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filterMap_cons, h x (List.mem_cons_self ..),
      filterMap_of_all f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- **Dual-trace refinement.** An accepted paired trace makes the public clear stream and
the masked stream decode to exactly the privately opened wires, in order. -/
theorem dual_trace_refines {L : Link} {g n tip : Nat} {xs : List Entry}
    (h : verifyDual L g n tip xs = true) :
    xs.filterMap (fun x => decClear x.clear) = xs.map (fun x => x.fr.w) ∧
      xs.filterMap (fun x => decMask x.pad x.masked) = xs.map (fun x => x.fr.w) ∧
      verifyTrace L g n tip (xs.map Entry.fr) = true := by
  simp only [verifyDual, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨filterMap_of_all _ _ xs (fun x hx => (dual_opening_refines (h.2 x hx)).1),
    filterMap_of_all _ _ xs (fun x hx => (dual_opening_refines (h.2 x hx)).2.1), h.1⟩

/-- **Dual openings carry the deps.** The canonical deps read off the PUBLIC clear stream
equal the deps bound to the PRIVATE accepted trace. -/
theorem dual_public_deps {L : Link} {g n tip : Nat} {xs : List Entry}
    (h : verifyDual L g n tip xs = true) (B u e : Nat) :
    canon B (fireOf (xs.filterMap (fun x => decClear x.clear))) =
      (bindRec B u e (xs.map Entry.fr)).deps := by
  rw [(dual_trace_refines h).1]
  simp [bindRec, List.map_map, Function.comp_def]

/-- **Dual-trace binding.** Under `InjW`, two accepted paired traces with the same pinned
anchor open to the same frames and bind the same `deps(u)`. -/
theorem dual_trace_binds {L : Link} (inj : InjW L) {g n tip : Nat} {xs ys : List Entry}
    (hx : verifyDual L g n tip xs = true) (hy : verifyDual L g n tip ys = true) (B u e : Nat) :
    xs.map Entry.fr = ys.map Entry.fr ∧
      bindRec B u e (xs.map Entry.fr) = bindRec B u e (ys.map Entry.fr) := by
  have a := (dual_trace_refines hx).2.2
  have b := (dual_trace_refines hy).2.2
  simp only [verifyTrace, Bool.and_eq_true, beq_iff_eq] at a b
  obtain ⟨_, e⟩ := chain_binding inj _ _ g g 1 tip (a.1.trans b.1.symm) a.2 b.2
  exact ⟨e, by rw [e]⟩

/-- Witness wire and pad (sequence 1, FIRE of version 2 at epoch 2). -/
def w0 : Wire := ⟨1, 9, 2, 2, 0x0123456789ABCDEF0011223344556677⟩
def pad0 : List Nat := (List.range 32).map (fun i => (37 * i + 11) % 256)
def w1 : Wire := ⟨2, 9, 5, 4, 0x0123456789ABCDEF0011223344556677⟩

/-- **Witness.** Concrete 37-byte clear and masked frames decode back to the opening. The two
byte lists are exactly what Python's `struct.pack("<IBqq", …) + digest16` and
`struct.pack(">BI", …) + XOR(struct.pack(">qq", …) + digest16, pad)` produce. -/
theorem frame_codec_witness :
    (encClear w0).length = 37 ∧ (encMask pad0 w0).length = 37 ∧
      decClear (encClear w0) = some w0 ∧ decMask pad0 (encMask pad0 w0) = some w0 ∧
      encClear w0 ≠ encMask pad0 w0 ∧
      encClear w0 = [1, 0, 0, 0, 9, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 119, 102, 85,
        68, 51, 34, 17, 0, 239, 205, 171, 137, 103, 69, 35, 1] ∧
      encMask pad0 w0 = [9, 0, 0, 0, 1, 11, 48, 85, 122, 159, 196, 233, 12, 51, 88, 125, 162, 199,
        236, 17, 52, 44, 230, 240, 142, 220, 54, 40, 94, 108, 101, 102, 123, 112, 121, 66, 135] := by
  decide

/-- **OBSTRUCTION. Pad reuse leaks.** The XOR of two masked payloads under one pad equals
the XOR of the plaintext payloads (pad-free), exposing `arg0 ⊕ arg0'` etc. -/
theorem pad_reuse_leaks (pad : List Nat) (hp : pad.length = 32) (w w' : Wire) :
    xorB ((encMask pad w).drop 5) ((encMask pad w').drop 5) =
      xorB (be 8 w.arg0 ++ (be 8 w.arg1 ++ le 16 w.digest))
        (be 8 w'.arg0 ++ (be 8 w'.arg1 ++ le 16 w'.digest)) := by
  have d1 : (encMask pad w).drop 5 =
      xorB (be 8 w.arg0 ++ (be 8 w.arg1 ++ le 16 w.digest)) pad := by
    simp only [encMask]
    rw [← List.append_assoc]
    exact List.drop_left' (by simp [be_length])
  have d2 : (encMask pad w').drop 5 =
      xorB (be 8 w'.arg0 ++ (be 8 w'.arg1 ++ le 16 w'.digest)) pad := by
    simp only [encMask]
    rw [← List.append_assoc]
    exact List.drop_left' (by simp [be_length])
  rw [d1, d2]
  exact xorB_cancel _ _ _ (by simp [be_length, le_length, hp]) (by simp [be_length, le_length, hp])

/-- Concrete leak: the pad-free XOR exposes `arg0 ⊕ arg0' = 2 ⊕ 5 = 7` in the last byte
of the first big-endian field. -/
theorem pad_reuse_instance :
    ((xorB ((encMask pad0 w0).drop 5) ((encMask pad0 w1).drop 5)).take 8) =
      [0, 0, 0, 0, 0, 0, 0, 7] := by
  decide

/-- **OBSTRUCTION (length check).** A 36-byte frame never opens. -/
theorem short_frame_rejected :
    decClear (List.replicate 36 0) = none ∧ decMask pad0 (List.replicate 36 0) = none ∧
      decMask (List.replicate 31 0) (encMask pad0 w0) = none := by
  decide

/-! ## §6. Cone & the truncation countermodel -/

/-- Poison cone of roots `R` along recorded `deps`, in creation order. -/
def coneR (R : Nat → Bool) : Ledger → (Nat → Bool) → (Nat → Bool)
  | [], c => c
  | r :: rs, c =>
    coneR R rs (if R r.id || r.deps.any c then (fun j => j == r.id || c j) else c)

/-- Dropping frames never adds a dependency (prefix monotonicity of `deps`). -/
theorem truncation_shrinks_deps (B u e k : Nat) (fs : List Frame) :
    ∀ p ∈ (bindRec B u e (fs.take k)).deps, p ∈ (bindRec B u e fs).deps := by
  intro p hp
  obtain ⟨hB, f, hf, ht, hfp⟩ := (mem_deps B u e _ p).mp hp
  exact (mem_deps B u e fs p).mpr ⟨hB, f, List.mem_of_mem_take hf, ht, hfp⟩

/-- A toy chain step (deterministic, NOT collision resistant; used only for witnesses). -/
def toyLink : Link := fun c w =>
  (1000003 * c + 7 * w.seq + 131 * w.tag + 8191 * w.arg0 + 524287 * w.arg1 + w.digest) % 2 ^ 61

def fire (p ep : Nat) : Ev := ⟨TAG_FIRE, p, ep, 1000 + p⟩

/-- Genesis 0 ← 1 ← 2 (a chain of three versions). -/
def baseL : Ledger := [⟨0, 0, []⟩, ⟨1, 1, [0]⟩, ⟨2, 2, [1]⟩]

/-- Honest trace of derivation `u = 3` at epoch 3: fires versions 0, 1, 2. -/
def fullTr : List Frame := emit toyLink 17 1 [fire 0 0, fire 1 1, fire 2 2]

/-- The same trace with its last FIRE frame dropped. -/
def truncTr : List Frame := fullTr.take 2

def tipFull : Nat := emitTip toyLink 17 1 [fire 0 0, fire 1 1, fire 2 2]
def tipTrunc : Nat := emitTip toyLink 17 1 [fire 0 0, fire 1 1]

def root2 (i : Nat) : Bool := i == 2

/-- **KEY OBSTRUCTION. Trace truncation drops a dependency.** The truncated trace is
accepted by a SELF-supplied anchor `(2, tipTrunc)` and by version-edge admission, yet its
`deps` lose parent 2 and the poison cone of root 2 misses skill 3, which truly read 2.
The PINNED anchor `(3, tipFull)` rejects the truncation (T3), so the pin is necessary. -/
theorem truncation_drops_dep_countermodel :
    verifyTrace toyLink 17 3 tipFull fullTr = true ∧
      verifyTrace toyLink 17 2 tipTrunc truncTr = true ∧
      verifyTrace toyLink 17 3 tipFull truncTr = false ∧
      acceptDerive baseL 4 3 3 fullTr = true ∧ acceptDerive baseL 4 3 3 truncTr = true ∧
      (bindRec 4 3 3 fullTr).deps = [0, 1, 2] ∧ (bindRec 4 3 3 truncTr).deps = [0, 1] ∧
      coneR root2 (baseL ++ [bindRec 4 3 3 fullTr]) (fun _ => false) 3 = true ∧
      coneR root2 (baseL ++ [bindRec 4 3 3 truncTr]) (fun _ => false) 3 = false := by
  decide

/-! ## §7. Realizability witness: a diamond derivation built from accepted traces -/

/-- Genesis versions 0, 1 (no fires); 2 fires 1,0,1 (repeat); 3 fires 2,0,2 (out of order). -/
def trA : List Frame := emit toyLink 5 1 []
def trB : List Frame := emit toyLink 5 1 [⟨TAG_DERIVE, 1, 1, 7⟩]
def trC : List Frame := emit toyLink 5 1 [fire 1 1, fire 0 0, fire 1 1, ⟨TAG_DERIVE, 2, 2, 8⟩]
def trD : List Frame := emit toyLink 5 1 [fire 2 2, fire 0 0, fire 2 2]

def dL0 : Ledger := []
def dL1 : Ledger := dL0 ++ [bindRec 4 0 0 trA]
def dL2 : Ledger := dL1 ++ [bindRec 4 1 1 trB]
def dL3 : Ledger := dL2 ++ [bindRec 4 2 2 trC]
def dL4 : Ledger := dL3 ++ [bindRec 4 3 3 trD]

theorem diamond_accepted : Accepted 4 dL4 :=
  Accepted.snoc (Accepted.snoc (Accepted.snoc (Accepted.snoc Accepted.nil (by decide))
    (by decide)) (by decide)) (by decide)

/-- **Witness.** All four traces are accepted against their pinned anchors, the bound deps
are canonical (repeats collapse, order erased), ancestry `3 → 2 → 1` exists, and the
ledger is a DAG. -/
theorem diamond_trace_witness :
    verifyTrace toyLink 5 4 (emitTip toyLink 5 1 [fire 1 1, fire 0 0, fire 1 1,
        ⟨TAG_DERIVE, 2, 2, 8⟩]) trC = true ∧
      verifyTrace toyLink 5 3 (emitTip toyLink 5 1 [fire 2 2, fire 0 0, fire 2 2]) trD = true ∧
      dL4.map Rec.deps = [[], [], [0, 1], [0, 2]] ∧
      Anc dL4 ⟨3, 3, [0, 2]⟩ ⟨1, 1, []⟩ ∧ (∀ a, ¬ Anc dL4 a a) := by
  refine ⟨by decide, by decide, by decide, ?_, accepted_ledger_acyclic diamond_accepted⟩
  exact Anc.trans (b := ⟨2, 2, [0, 1]⟩) (Anc.one (by decide) (by decide) (by decide))
    (Anc.one (by decide) (by decide) (by decide))

/-- The 3! = 6 arrival orders of three FIRE events. -/
def orders3 (a b c : Ev) : List (List Ev) :=
  [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]

/-- **Witness (`k!`).** All 3! arrival orders of three FIRE frames bind the same record and
are all admitted, although the raw chain tips differ (the chain itself is order-sensitive). -/
theorem fire_order_witness :
    (orders3 (fire 2 2) (fire 0 0) (fire 1 1)).length = 6 ∧
      (∀ es ∈ orders3 (fire 2 2) (fire 0 0) (fire 1 1),
        bindRec 4 3 3 (emit toyLink 5 1 es) = ⟨3, 3, [0, 1, 2]⟩ ∧
          acceptDerive baseL 4 3 3 (emit toyLink 5 1 es) = true) ∧
      emitTip toyLink 5 1 [fire 2 2, fire 0 0, fire 1 1] ≠
        emitTip toyLink 5 1 [fire 0 0, fire 1 1, fire 2 2] := by
  decide

end Jubilee.V7.M31

#print axioms Jubilee.V7.M31.decClear_encClear
#print axioms Jubilee.V7.M31.decMask_encMask
#print axioms Jubilee.V7.M31.encClear_inj
#print axioms Jubilee.V7.M31.emit_accepted
#print axioms Jubilee.V7.M31.chain_binding
#print axioms Jubilee.V7.M31.byteLink_inj
#print axioms Jubilee.V7.M31.bindRec_perm
#print axioms Jubilee.V7.M31.accepted_trace_binds_deps
#print axioms Jubilee.V7.M31.accepted_iff_exact_version_edges
#print axioms Jubilee.V7.M31.accepted_edges_exact
#print axioms Jubilee.V7.M31.acceptDerive_perm
#print axioms Jubilee.V7.M31.monotonic_epoch_dag_acyclic
#print axioms Jubilee.V7.M31.accepted_ledger_acyclic
#print axioms Jubilee.V7.M31.accepted_epochs_increase
#print axioms Jubilee.V7.M31.equal_epoch_cycle
#print axioms Jubilee.V7.M31.dual_opening_refines
#print axioms Jubilee.V7.M31.dual_opening_unique
#print axioms Jubilee.V7.M31.dual_trace_refines
#print axioms Jubilee.V7.M31.dual_public_deps
#print axioms Jubilee.V7.M31.dual_trace_binds
#print axioms Jubilee.V7.M31.frame_codec_witness
#print axioms Jubilee.V7.M31.pad_reuse_leaks
#print axioms Jubilee.V7.M31.pad_reuse_instance
#print axioms Jubilee.V7.M31.short_frame_rejected
#print axioms Jubilee.V7.M31.truncation_shrinks_deps
#print axioms Jubilee.V7.M31.truncation_drops_dep_countermodel
#print axioms Jubilee.V7.M31.diamond_trace_witness
#print axioms Jubilee.V7.M31.fire_order_witness
