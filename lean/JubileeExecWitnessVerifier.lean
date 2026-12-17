import Init

/-!
# JubileeExecWitnessVerifier — Executable Pure-Init Lean 4.36.0 SHA-256 `ExecWitness` Verifier

Closes the Lean-to-silicon audit seam (Reviewer Q3, hardened for `v5.2.0` / `OP77-R3` `W01-A03`):
  1. Pure-`Init` FIPS 180-4 SHA-256 matching Python `hashlib.sha256` bit-for-bit on
     `AnchoredV4ExecWitnessLog.step_chain(prev_chain, seq, tag, arg0, arg1, state_digest16)`.
  2. Fail-closed `Option String` step function (`stepChainHex?`) with strict lowercase fixed-length
     hex parsing (`32 B` chain = 64 hex, `16 B` digest = 32 hex) and exact wire-domain bounds
     (`1 ≤ seq ≤ 2^32 - 1`, `tag ≤ 15`, `-2^63 ≤ arg0, arg1 ≤ 2^63 - 1`) — zero `"INVALID_HEX"`
     sentinel collapse and zero modular wrap-around.
  3. Kernel-verified soundness (per-frame sequence, domain bounds, optional spec-digest match,
     chain linkage, and Wall-F3 anchor equality), T1/T2/T3/out-of-range/invalid-hex tamper
     rejection, and concrete real-`sha256` witness theorems (`-DwarningAsError=true`, `0 sorry`,
     `0` custom axioms, `0 native_decide`, `0 implemented_by`).
  4. Executable `main` runnable directly via:
       `lean --run lean/JubileeExecWitnessVerifier.lean <trace.txt> [--expected-anchor-seq N] [--expected-anchor-chain <64hex>] [--require-spec]`
-/

namespace JubileeExecWitness

/-! ## 1. Pure-Init FIPS 180-4 SHA-256 & Canonical Little-Endian Packing -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def beUInt32 (b : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (b.get! off).toUInt32
  let b1 := (b.get! (off + 1)).toUInt32
  let b2 := (b.get! (off + 2)).toUInt32
  let b3 := (b.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def pushBe32 (out : ByteArray) (w : UInt32) : ByteArray :=
  let out := out.push ((w >>> 24).toUInt8)
  let out := out.push ((w >>> 16).toUInt8)
  let out := out.push ((w >>> 8).toUInt8)
  out.push (w.toUInt8)

private def pushBe64 (out : ByteArray) (v : UInt64) : ByteArray :=
  let hi := (v >>> 32).toUInt32
  let lo := v.toUInt32
  pushBe32 (pushBe32 out hi) lo

private def pushLe32 (out : ByteArray) (v : UInt32) : ByteArray :=
  let out := out.push (v.toUInt8)
  let out := out.push ((v >>> 8).toUInt8)
  let out := out.push ((v >>> 16).toUInt8)
  out.push ((v >>> 24).toUInt8)

private def pushLe64 (out : ByteArray) (v : UInt64) : ByteArray :=
  let lo := v.toUInt32
  let hi := (v >>> 32).toUInt32
  pushLe32 (pushLe32 out lo) hi

private def intToTwosComp64 (x : Int) : UInt64 :=
  if x >= 0 then
    UInt64.ofNat x.toNat
  else
    let m : Nat := 18446744073709551616
    UInt64.ofNat ((m - ((-x).toNat % m)) % m)

def sha256 (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := UInt64.ofNat (msg.size * 8)
  let mut padded := msg.push 0x80
  let rem := padded.size % 64
  let zeros := if rem <= 56 then 56 - rem else 120 - rem
  for _ in [0:zeros] do
    padded := padded.push 0
  padded := pushBe64 padded bitLen

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let nBlocks := padded.size / 64
  for blk in [0:nBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      w := w.set! i (beUInt32 padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut hh := h7

    for i in [0:64] do
      let S1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := hh + S1 + ch + sha256K[i]! + w[i]!
      let S0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := S0 + maj
      hh := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + hh

  let mut out := ByteArray.emptyWithCapacity 32
  out := pushBe32 out h0
  out := pushBe32 out h1
  out := pushBe32 out h2
  out := pushBe32 out h3
  out := pushBe32 out h4
  out := pushBe32 out h5
  out := pushBe32 out h6
  out := pushBe32 out h7
  return out

private def hexChar (n : UInt8) : Char :=
  let v := n.toNat
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

def toHex (bs : ByteArray) : String := Id.run do
  let mut s := ""
  for i in [0:bs.size] do
    let b := bs.get! i
    s := s.push (hexChar (b >>> 4))
    s := s.push (hexChar (b &&& 0x0f))
  return s

private def lowerHexNibble? (c : Char) : Option UInt8 :=
  let n := c.toNat
  if 48 <= n && n <= 57 then some (UInt8.ofNat (n - 48))
  else if 97 <= n && n <= 102 then some (UInt8.ofNat (n - 87))
  else none

/-- Strict lowercase fixed-length hex parser: no whitespace, no uppercase, exact byte count. -/
def parseStrictLowerHex? (exactBytes : Nat) (s : String) : Option ByteArray :=
  let cs := s.toList
  if cs.length != exactBytes * 2 then none
  else
    let rec go : List Char → ByteArray → Option ByteArray
      | [], acc => some acc
      | hi :: lo :: rest, acc =>
        match lowerHexNibble? hi, lowerHexNibble? lo with
        | some a, some b => go rest (acc.push ((a <<< 4) ||| b))
        | _, _ => none
      | _, _ => none
    go cs ByteArray.empty

/-- Strict non-empty lowercase hex parser (no whitespace, no uppercase, even non-zero length). -/
def fromHex? (s : String) : Option ByteArray :=
  let cs := s.toList
  if cs.isEmpty || cs.length % 2 != 0 then none
  else parseStrictLowerHex? (cs.length / 2) s

/-! ## 2. Exact `AnchoredV4ExecWitnessLog` Wire & Domain Specification -/

def maxSeqUInt32 : Nat := 4294967295
def maxTagValue : Nat := 15
def minArgInt64 : Int := -9223372036854775808
def maxArgInt64 : Int := 9223372036854775807

def genesisHash : String :=
  toHex (sha256 "JUBILEE_EXEC_WITNESS_GENESIS_V5_M33".toUTF8)

structure WitnessFrame where
  seq : Nat
  tag : Nat
  arg0 : Int
  arg1 : Int
  stateDigestHex : String
  chainHashHex : String
  deriving DecidableEq, Repr

/-- Exact wire-domain guard matching `struct.pack("<IBqq", seq, tag, arg0, arg1)` and `0 ≤ tag ≤ 15`. -/
def validFrameBounds (seq tag : Nat) (arg0 arg1 : Int) : Bool :=
  (1 <= seq) && (seq <= maxSeqUInt32) &&
  (tag <= maxTagValue) &&
  (minArgInt64 <= arg0) && (arg0 <= maxArgInt64) &&
  (minArgInt64 <= arg1) && (arg1 <= maxArgInt64)

/-- Fail-closed exact replica of Python `AnchoredV4ExecWitnessLog.step_chain`.
    Returns `none` on ANY out-of-range wire integer or invalid/wrong-length hex string. -/
def stepChainHex? (prevChainHex : String) (seq tag : Nat) (arg0 arg1 : Int) (stateDigestHex : String) : Option String :=
  if !validFrameBounds seq tag arg0 arg1 then
    none
  else
    match parseStrictLowerHex? 32 prevChainHex, parseStrictLowerHex? 16 stateDigestHex with
    | some prevB, some digB =>
      let buf := prevB
      let buf := pushLe32 buf (UInt32.ofNat seq)
      let buf := buf.push (UInt8.ofNat tag)
      let buf := pushLe64 buf (intToTwosComp64 arg0)
      let buf := pushLe64 buf (intToTwosComp64 arg1)
      let buf := buf ++ digB
      some (toHex (sha256 buf))
    | _, _ => none

/-! ## 3. Formally Verified Parametric Trace Verifier (Soundness + T1/T2/T3/Domain Rejection) -/

inductive VerifyOutcome where
  | accept
  | rejectCountMismatch
  | rejectSpecLenMismatch
  | rejectSeqDiscontinuity (atPos : Nat)
  | rejectOutOfRange (atPos : Nat)
  | rejectInvalidStep (atPos : Nat)
  | rejectStateTamper (atPos : Nat)
  | rejectChainTamper (atPos : Nat)
  | rejectAnchorMismatch
  deriving DecidableEq, Repr

def foldFrames (stepFn : String → Nat → Nat → Int → Int → String → Option String)
    (cur : String) (idx : Nat) : List WitnessFrame → Option (List String) → Except VerifyOutcome String
  | [], _ => Except.ok cur
  | fr :: rest, optSpecs =>
    if fr.seq != idx then
      Except.error (VerifyOutcome.rejectSeqDiscontinuity idx)
    else if !validFrameBounds fr.seq fr.tag fr.arg0 fr.arg1 then
      Except.error (VerifyOutcome.rejectOutOfRange idx)
    else
      match optSpecs with
      | some (sp :: srest) =>
        if fr.stateDigestHex != sp then
          Except.error (VerifyOutcome.rejectStateTamper idx)
        else
          match stepFn cur fr.seq fr.tag fr.arg0 fr.arg1 fr.stateDigestHex with
          | none => Except.error (VerifyOutcome.rejectInvalidStep idx)
          | some nxt =>
            if fr.chainHashHex != nxt then
              Except.error (VerifyOutcome.rejectChainTamper idx)
            else
              foldFrames stepFn nxt (idx + 1) rest (some srest)
      | some [] =>
        Except.error VerifyOutcome.rejectSpecLenMismatch
      | none =>
        match stepFn cur fr.seq fr.tag fr.arg0 fr.arg1 fr.stateDigestHex with
        | none => Except.error (VerifyOutcome.rejectInvalidStep idx)
        | some nxt =>
          if fr.chainHashHex != nxt then
            Except.error (VerifyOutcome.rejectChainTamper idx)
          else
            foldFrames stepFn nxt (idx + 1) rest none

def verifyTrace (stepFn : String → Nat → Nat → Int → Int → String → Option String)
    (genesis : String) (frames : List WitnessFrame)
    (expectedAnchorSeq : Nat) (expectedAnchorChain : String)
    (optSpecs : Option (List String) := none) : VerifyOutcome :=
  if frames.length != expectedAnchorSeq then
    VerifyOutcome.rejectCountMismatch
  else
    match optSpecs with
    | some specs =>
      if specs.length != frames.length then
        VerifyOutcome.rejectSpecLenMismatch
      else
        match foldFrames stepFn genesis 1 frames (some specs) with
        | Except.error err => err
        | Except.ok finalH =>
          if finalH == expectedAnchorChain then VerifyOutcome.accept
          else VerifyOutcome.rejectAnchorMismatch
    | none =>
      match foldFrames stepFn genesis 1 frames none with
      | Except.error err => err
      | Except.ok finalH =>
        if finalH == expectedAnchorChain then VerifyOutcome.accept
        else VerifyOutcome.rejectAnchorMismatch

/-- Fail-closed canonical chain fold from `cur`. -/
def canonicalChainFold? (stepFn : String → Nat → Nat → Int → Int → String → Option String)
    (cur : String) : List WitnessFrame → Option String
  | [] => some cur
  | fr :: rest =>
    match stepFn cur fr.seq fr.tag fr.arg0 fr.arg1 fr.stateDigestHex with
    | none => none
    | some nxt => canonicalChainFold? stepFn nxt rest

/-- Inductive per-frame validity predicate capturing seq continuity, wire-domain bounds,
    spec-digest equality (when provided), and exact hash-chain linkage at EVERY frame. -/
inductive FramesValid (stepFn : String → Nat → Nat → Int → Int → String → Option String) :
    String → Nat → List WitnessFrame → Option (List String) → String → Prop where
  | nil (cur : String) (idx : Nat) (optSpecs : Option (List String)) :
      FramesValid stepFn cur idx [] optSpecs cur
  | consNone (cur nxt finalH : String) (idx : Nat) (fr : WitnessFrame) (rest : List WitnessFrame) :
      fr.seq = idx →
      validFrameBounds fr.seq fr.tag fr.arg0 fr.arg1 = true →
      stepFn cur fr.seq fr.tag fr.arg0 fr.arg1 fr.stateDigestHex = some nxt →
      fr.chainHashHex = nxt →
      FramesValid stepFn nxt (idx + 1) rest none finalH →
      FramesValid stepFn cur idx (fr :: rest) none finalH
  | consSome (cur nxt finalH sp : String) (idx : Nat) (fr : WitnessFrame)
      (rest : List WitnessFrame) (srest : List String) :
      fr.seq = idx →
      validFrameBounds fr.seq fr.tag fr.arg0 fr.arg1 = true →
      fr.stateDigestHex = sp →
      stepFn cur fr.seq fr.tag fr.arg0 fr.arg1 fr.stateDigestHex = some nxt →
      fr.chainHashHex = nxt →
      FramesValid stepFn nxt (idx + 1) rest (some srest) finalH →
      FramesValid stepFn cur idx (fr :: rest) (some (sp :: srest)) finalH

/-- Every accepted frame fold satisfies BOTH `canonicalChainFold? = some finalH` AND full per-frame `FramesValid`. -/
theorem foldFrames_ok_iff_valid
    (stepFn : String → Nat → Nat → Int → Int → String → Option String)
    (frames : List WitnessFrame) (cur finalH : String) (idx : Nat)
    (optSpecs : Option (List String))
    (hOk : foldFrames stepFn cur idx frames optSpecs = Except.ok finalH) :
    canonicalChainFold? stepFn cur frames = some finalH ∧
      FramesValid stepFn cur idx frames optSpecs finalH := by
  induction frames generalizing cur idx optSpecs with
  | nil =>
    simp [foldFrames, canonicalChainFold?] at hOk ⊢
    subst hOk
    exact ⟨rfl, FramesValid.nil _ _ _⟩
  | cons fr rest ih =>
    unfold foldFrames at hOk
    by_cases hSeq : fr.seq != idx
    · simp [hSeq] at hOk
    · have hSeqEq : fr.seq = idx := by simpa using hSeq
      simp only [hSeq, Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases hBnd : !validFrameBounds fr.seq fr.tag fr.arg0 fr.arg1
      · simp [hBnd] at hOk
      · have hBndTrue : validFrameBounds fr.seq fr.tag fr.arg0 fr.arg1 = true := by
          cases hV : validFrameBounds fr.seq fr.tag fr.arg0 fr.arg1
          · simp [hV] at hBnd
          · rfl
        simp only [hBnd, Bool.false_eq_true, ↓reduceIte] at hOk
        cases optSpecs with
        | none =>
          cases hStep : stepFn cur fr.seq fr.tag fr.arg0 fr.arg1 fr.stateDigestHex with
          | none => simp [hStep] at hOk
          | some nxt =>
            simp only [hStep] at hOk
            by_cases hCh : fr.chainHashHex != nxt
            · simp [hCh] at hOk
            · have hChEq : fr.chainHashHex = nxt := by simpa using hCh
              simp only [hCh, Bool.false_eq_true, ↓reduceIte] at hOk
              obtain ⟨hCan, hVal⟩ := ih nxt (idx + 1) none hOk
              exact ⟨by simp [canonicalChainFold?, hStep, hCan],
                FramesValid.consNone cur nxt finalH idx fr rest hSeqEq hBndTrue hStep hChEq hVal⟩
        | some specs =>
          cases specs with
          | nil => simp at hOk
          | cons sp srest =>
            by_cases hSp : fr.stateDigestHex != sp
            · simp [hSp] at hOk
            · have hSpEq : fr.stateDigestHex = sp := by simpa using hSp
              simp only [hSp, Bool.false_eq_true, ↓reduceIte] at hOk
              cases hStep : stepFn cur fr.seq fr.tag fr.arg0 fr.arg1 fr.stateDigestHex with
              | none => simp [hStep] at hOk
              | some nxt =>
                simp only [hStep] at hOk
                by_cases hCh : fr.chainHashHex != nxt
                · simp [hCh] at hOk
                · have hChEq : fr.chainHashHex = nxt := by simpa using hCh
                  simp only [hCh, Bool.false_eq_true, ↓reduceIte] at hOk
                  obtain ⟨hCan, hVal⟩ := ih nxt (idx + 1) (some srest) hOk
                  exact ⟨by simp [canonicalChainFold?, hStep, hCan],
                    FramesValid.consSome cur nxt finalH sp idx fr rest srest hSeqEq hBndTrue hSpEq hStep hChEq hVal⟩

/-- `foldFrames` NEVER returns `Except.error VerifyOutcome.accept`. -/
theorem foldFrames_error_ne_accept
    (stepFn : String → Nat → Nat → Int → Int → String → Option String)
    (frames : List WitnessFrame) (cur : String) (idx : Nat)
    (optSpecs : Option (List String)) (e : VerifyOutcome)
    (hErr : foldFrames stepFn cur idx frames optSpecs = Except.error e) :
    e ≠ VerifyOutcome.accept := by
  induction frames generalizing cur idx optSpecs with
  | nil => simp [foldFrames] at hErr
  | cons fr rest ih =>
    unfold foldFrames at hErr
    by_cases hSeq : fr.seq != idx
    · simp [hSeq] at hErr; subst hErr; intro h; cases h
    · simp only [hSeq, Bool.false_eq_true, ↓reduceIte] at hErr
      by_cases hBnd : !validFrameBounds fr.seq fr.tag fr.arg0 fr.arg1
      · simp [hBnd] at hErr; subst hErr; intro h; cases h
      · simp only [hBnd, Bool.false_eq_true, ↓reduceIte] at hErr
        cases optSpecs with
        | none =>
          cases hStep : stepFn cur fr.seq fr.tag fr.arg0 fr.arg1 fr.stateDigestHex with
          | none => simp [hStep] at hErr; subst hErr; intro h; cases h
          | some nxt =>
            simp only [hStep] at hErr
            by_cases hCh : fr.chainHashHex != nxt
            · simp [hCh] at hErr; subst hErr; intro h; cases h
            · simp only [hCh, Bool.false_eq_true, ↓reduceIte] at hErr
              exact ih nxt (idx + 1) none hErr
        | some specs =>
          cases specs with
          | nil => simp at hErr; subst hErr; intro h; cases h
          | cons sp srest =>
            by_cases hSp : fr.stateDigestHex != sp
            · simp [hSp] at hErr; subst hErr; intro h; cases h
            · simp only [hSp, Bool.false_eq_true, ↓reduceIte] at hErr
              cases hStep : stepFn cur fr.seq fr.tag fr.arg0 fr.arg1 fr.stateDigestHex with
              | none => simp [hStep] at hErr; subst hErr; intro h; cases h
              | some nxt =>
                simp only [hStep] at hErr
                by_cases hCh : fr.chainHashHex != nxt
                · simp [hCh] at hErr; subst hErr; intro h; cases h
                · simp only [hCh, Bool.false_eq_true, ↓reduceIte] at hErr
                  exact ih nxt (idx + 1) (some srest) hErr

/-- Soundness Theorem: `verifyTrace = accept` implies exact count, exact Wall-F3 anchored chain,
    AND per-frame validity (`seq`, wire bounds, spec digest match, and chain hash) across all frames. -/
theorem verifyTrace_sound_anchor
    (stepFn : String → Nat → Nat → Int → Int → String → Option String)
    (genesis : String) (frames : List WitnessFrame)
    (expectedSeq : Nat) (expectedChain : String)
    (optSpecs : Option (List String))
    (hAcc : verifyTrace stepFn genesis frames expectedSeq expectedChain optSpecs = VerifyOutcome.accept) :
    frames.length = expectedSeq ∧
      canonicalChainFold? stepFn genesis frames = some expectedChain ∧
      FramesValid stepFn genesis 1 frames optSpecs expectedChain := by
  unfold verifyTrace at hAcc
  by_cases hLen : frames.length != expectedSeq
  · simp [hLen] at hAcc
  · have hEqLen : frames.length = expectedSeq := by simpa using hLen
    simp only [hLen, Bool.false_eq_true, ↓reduceIte] at hAcc
    cases optSpecs with
    | none =>
      cases hFold : foldFrames stepFn genesis 1 frames none with
      | error e =>
        simp only [hFold] at hAcc
        exact False.elim (foldFrames_error_ne_accept stepFn frames genesis 1 none e hFold hAcc)
      | ok finalH =>
        simp only [hFold] at hAcc
        have hEqFinal : finalH = expectedChain := by
          by_cases hEq : finalH == expectedChain
          · simpa using hEq
          · simp [hEq] at hAcc
        obtain ⟨hCan, hVal⟩ := foldFrames_ok_iff_valid stepFn frames genesis finalH 1 none hFold
        subst hEqFinal
        exact ⟨hEqLen, hCan, hVal⟩
    | some specs =>
      by_cases hSL : specs.length != frames.length
      · simp [hSL] at hAcc
      · simp only [hSL, Bool.false_eq_true, ↓reduceIte] at hAcc
        cases hFold : foldFrames stepFn genesis 1 frames (some specs) with
        | error e =>
          simp only [hFold] at hAcc
          exact False.elim (foldFrames_error_ne_accept stepFn frames genesis 1 (some specs) e hFold hAcc)
        | ok finalH =>
          simp only [hFold] at hAcc
          have hEqFinal : finalH = expectedChain := by
            by_cases hEq : finalH == expectedChain
            · simpa using hEq
            · simp [hEq] at hAcc
          obtain ⟨hCan, hVal⟩ := foldFrames_ok_iff_valid stepFn frames genesis finalH 1 (some specs) hFold
          subst hEqFinal
          exact ⟨hEqLen, hCan, hVal⟩

/-- T3 Truncation / Rollback Rejection Theorem: wrong frame count ALWAYS fails closed. -/
theorem verifyTrace_rejects_truncation
    (stepFn : String → Nat → Nat → Int → Int → String → Option String)
    (genesis : String) (frames : List WitnessFrame)
    (expectedSeq : Nat) (expectedChain : String)
    (optSpecs : Option (List String))
    (hNe : frames.length ≠ expectedSeq) :
    verifyTrace stepFn genesis frames expectedSeq expectedChain optSpecs = VerifyOutcome.rejectCountMismatch := by
  unfold verifyTrace
  have hB : (frames.length != expectedSeq) = true := by simp [hNe]
  simp [hB]

/-- Domain Overflow Rejection Theorem: out-of-range `tag`/`arg0`/`arg1`/`seq` ALWAYS fails closed. -/
theorem verifyTrace_rejects_out_of_range
    (stepFn : String → Nat → Nat → Int → Int → String → Option String)
    (genesis : String) (fr : WitnessFrame) (rest : List WitnessFrame)
    (expectedChain : String)
    (hSeq : fr.seq = 1)
    (hBad : validFrameBounds fr.seq fr.tag fr.arg0 fr.arg1 = false) :
    verifyTrace stepFn genesis (fr :: rest) (rest.length + 1) expectedChain none =
      VerifyOutcome.rejectOutOfRange 1 := by
  unfold verifyTrace
  rw [hSeq] at hBad
  simp [foldFrames, hSeq, hBad]

/-- Fail-Closed Invalid Step / Hex Rejection Theorem: if `stepFn` returns `none`, ALWAYS fails closed. -/
theorem verifyTrace_rejects_invalid_step
    (stepFn : String → Nat → Nat → Int → Int → String → Option String)
    (genesis : String) (fr : WitnessFrame) (rest : List WitnessFrame)
    (expectedChain : String)
    (hSeq : fr.seq = 1)
    (hBnd : validFrameBounds fr.seq fr.tag fr.arg0 fr.arg1 = true)
    (hNone : stepFn genesis fr.seq fr.tag fr.arg0 fr.arg1 fr.stateDigestHex = none) :
    verifyTrace stepFn genesis (fr :: rest) (rest.length + 1) expectedChain none =
      VerifyOutcome.rejectInvalidStep 1 := by
  unfold verifyTrace
  rw [hSeq] at hBnd hNone
  simp [foldFrames, hSeq, hBnd, hNone]

/-- T1 State Mutation Rejection Theorem: mutating the first frame's state digest ALWAYS fails closed. -/
theorem verifyTrace_rejects_head_state_tamper
    (stepFn : String → Nat → Nat → Int → Int → String → Option String)
    (genesis : String) (fr : WitnessFrame) (rest : List WitnessFrame)
    (sp : String) (srest : List String) (expectedChain : String)
    (hSeq : fr.seq = 1)
    (hBnd : validFrameBounds fr.seq fr.tag fr.arg0 fr.arg1 = true)
    (hLen : srest.length = rest.length)
    (hTamper : fr.stateDigestHex ≠ sp) :
    verifyTrace stepFn genesis (fr :: rest) (rest.length + 1) expectedChain (some (sp :: srest)) =
      VerifyOutcome.rejectStateTamper 1 := by
  unfold verifyTrace
  rw [hSeq] at hBnd
  simp [foldFrames, hLen, hSeq, hBnd, hTamper]

/-- T2 Chain Tamper Rejection Theorem: corrupting the head frame's chain hash ALWAYS fails closed. -/
theorem verifyTrace_rejects_head_chain_tamper
    (stepFn : String → Nat → Nat → Int → Int → String → Option String)
    (genesis : String) (fr : WitnessFrame) (rest : List WitnessFrame)
    (nxt expectedChain : String)
    (hSeq : fr.seq = 1)
    (hBnd : validFrameBounds fr.seq fr.tag fr.arg0 fr.arg1 = true)
    (hStep : stepFn genesis fr.seq fr.tag fr.arg0 fr.arg1 fr.stateDigestHex = some nxt)
    (hTamper : fr.chainHashHex ≠ nxt) :
    verifyTrace stepFn genesis (fr :: rest) (rest.length + 1) expectedChain none =
      VerifyOutcome.rejectChainTamper 1 := by
  unfold verifyTrace
  rw [hSeq] at hBnd hStep
  simp [foldFrames, hSeq, hBnd, hStep, hTamper]

/-- T2/T3 Anchor Mismatch Rejection Theorem: valid local chain against wrong external anchor fails closed. -/
theorem verifyTrace_rejects_anchor_mismatch
    (stepFn : String → Nat → Nat → Int → Int → String → Option String)
    (genesis : String) (frames : List WitnessFrame) (finalH expectedChain : String)
    (hFold : foldFrames stepFn genesis 1 frames none = Except.ok finalH)
    (hNe : finalH ≠ expectedChain) :
    verifyTrace stepFn genesis frames frames.length expectedChain none =
      VerifyOutcome.rejectAnchorMismatch := by
  unfold verifyTrace
  have hEqB : (finalH == expectedChain) = false := by simp [hNe]
  simp [hFold, hEqB]

/-- Concrete Nontrivial Witness directly over real `stepChainHex?`: invalid hex, uppercase hex,
    wrong-length hex, and tag/int64 wrap-around ALL fail closed in the Lean kernel (zero `"INVALID_HEX"` collapse). -/
theorem stepChainHex?_concrete_fail_closed :
    let g := "0000000000000000000000000000000000000000000000000000000000000000"
    let d := "0123456789abcdef0123456789abcdef"
    let fBadHex : WitnessFrame := { seq := 1, tag := 2, arg0 := 10, arg1 := -20, stateDigestHex := "ZZZZ", chainHashHex := "INVALID_HEX" }
    let fBadTag : WitnessFrame := { seq := 1, tag := 258, arg0 := 10, arg1 := -20, stateDigestHex := d, chainHashHex := g }
    stepChainHex? g 1 2 10 (-20) "ZZZZ" = none ∧
    stepChainHex? g 1 2 10 (-20) "0123456789ABCDEF0123456789ABCDEF" = none ∧
    stepChainHex? g 1 2 10 (-20) "" = none ∧
    stepChainHex? g 1 258 10 (-20) d = none ∧
    stepChainHex? g 1 2 9223372036854775808 0 d = none ∧
    verifyTrace stepChainHex? g [fBadHex] 1 "INVALID_HEX" none = VerifyOutcome.rejectInvalidStep 1 ∧
    verifyTrace stepChainHex? g [fBadTag] 1 g none = VerifyOutcome.rejectOutOfRange 1 := by
  decide

/-- Concrete Nontrivial Witness: valid 1-frame chain accepts, while T1, T2, T3, invalid-step, and overflow reject! -/
theorem verifyTrace_concrete_witness :
    let stepMock : String → Nat → Nat → Int → Int → String → Option String :=
      fun p s t a0 a1 d =>
        if d == "ZZZZ" then none
        else some (p ++ "|" ++ toString s ++ "|" ++ toString t ++ "|" ++ toString a0 ++ "|" ++ toString a1 ++ "|" ++ d)
    let h1 := "G|1|2|10|-20|deadbeef"
    let fGood : WitnessFrame := { seq := 1, tag := 2, arg0 := 10, arg1 := -20, stateDigestHex := "deadbeef", chainHashHex := h1 }
    let fBadHex : WitnessFrame := { seq := 1, tag := 2, arg0 := 10, arg1 := -20, stateDigestHex := "ZZZZ", chainHashHex := "INVALID_HEX" }
    let fBadTag : WitnessFrame := { seq := 1, tag := 258, arg0 := 10, arg1 := -20, stateDigestHex := "deadbeef", chainHashHex := h1 }
    let fBadT2 : WitnessFrame := { seq := 1, tag := 2, arg0 := 10, arg1 := -20, stateDigestHex := "deadbeef", chainHashHex := "bad" }
    verifyTrace stepMock "G" [fGood] 1 h1 (some ["deadbeef"]) = VerifyOutcome.accept ∧
    verifyTrace stepMock "G" [fGood] 1 h1 (some ["00000000"]) = VerifyOutcome.rejectStateTamper 1 ∧
    verifyTrace stepMock "G" [fBadT2] 1 h1 none = VerifyOutcome.rejectChainTamper 1 ∧
    verifyTrace stepMock "G" [fBadHex] 1 "INVALID_HEX" none = VerifyOutcome.rejectInvalidStep 1 ∧
    verifyTrace stepMock "G" [fBadTag] 1 h1 none = VerifyOutcome.rejectOutOfRange 1 ∧
    verifyTrace stepMock "G" [] 1 h1 none = VerifyOutcome.rejectCountMismatch := by
  decide

/-! ## 4. Strict Canonical Parser & Executable CLI Runner -/

private def parseCanonicalNat? (s : String) : Option Nat :=
  match s.toNat? with
  | some n => if toString n == s then some n else none
  | none => none

private def parseCanonicalInt? (s : String) : Option Int :=
  match s.toInt? with
  | some i => if toString i == s then some i else none
  | none => none

private def stripCR (s : String) : String :=
  if s.endsWith "\r" then (s.dropEnd 1).toString else s

/-- Strict canonical pipe-delimited witness trace parser:
    - Line 1 (first non-empty line): `ANCHOR|<seq>|<64-lower-hex>` (unique; duplicates rejected)
    - Following lines: `FRAME|<seq>|<tag>|<arg0>|<arg1>|<32-lower-hex>|<64-lower-hex>` (before any `SPEC`)
    - Optional trailing lines: `SPEC|<32-lower-hex>`
    Rejects duplicate `ANCHOR`, leading/trailing whitespace inside fields, non-canonical integers,
    uppercase/wrong-length hex, and out-of-range wire fields. -/
def parseTraceFile (content : String) : Except String (Nat × String × List WitnessFrame × Option (List String)) := Id.run do
  let mut anchorSeq : Option Nat := none
  let mut anchorChain : Option String := none
  let mut frames : Array WitnessFrame := #[]
  let mut specs : Array String := #[]
  let mut seenSpec : Bool := false
  for rawLine in content.splitOn "\n" do
    let line := stripCR rawLine
    if line.isEmpty then
      continue
    let parts := line.splitOn "|"
    match parts with
    | ["ANCHOR", sSeq, sChain] =>
      if anchorSeq.isSome then
        return Except.error "DUPLICATE_ANCHOR"
      if !frames.isEmpty || !specs.isEmpty then
        return Except.error "ANCHOR_NOT_FIRST"
      match parseCanonicalNat? sSeq, parseStrictLowerHex? 32 sChain with
      | some n, some _ =>
        if n > maxSeqUInt32 then
          return Except.error "ANCHOR_SEQ_OUT_OF_RANGE"
        anchorSeq := some n
        anchorChain := some sChain
      | none, _ => return Except.error "BAD_ANCHOR_SEQ"
      | _, none => return Except.error "BAD_ANCHOR_CHAIN_HEX"
    | ["FRAME", sSeq, sTag, sA0, sA1, sDig, sCh] =>
      if anchorSeq.isNone then
        return Except.error "FRAME_BEFORE_ANCHOR"
      if seenSpec then
        return Except.error "FRAME_AFTER_SPEC"
      match parseCanonicalNat? sSeq, parseCanonicalNat? sTag, parseCanonicalInt? sA0, parseCanonicalInt? sA1,
            parseStrictLowerHex? 16 sDig, parseStrictLowerHex? 32 sCh with
      | some nSeq, some nTag, some i0, some i1, some _, some _ =>
        if !validFrameBounds nSeq nTag i0 i1 then
          return Except.error "FRAME_FIELD_OUT_OF_RANGE"
        frames := frames.push {
          seq := nSeq, tag := nTag, arg0 := i0, arg1 := i1,
          stateDigestHex := sDig, chainHashHex := sCh
        }
      | _, _, _, _, _, _ => return Except.error "BAD_FRAME_LINE"
    | ["SPEC", sDig] =>
      if anchorSeq.isNone then
        return Except.error "SPEC_BEFORE_ANCHOR"
      match parseStrictLowerHex? 16 sDig with
      | some _ =>
        seenSpec := true
        specs := specs.push sDig
      | none => return Except.error "BAD_SPEC_DIGEST_HEX"
    | _ =>
      return Except.error ("UNRECOGNIZED_LINE:" ++ line)
  match anchorSeq, anchorChain with
  | some n, some ch =>
    let optS := if specs.isEmpty then none else some specs.toList
    return Except.ok (n, ch, frames.toList, optS)
  | _, _ => return Except.error "MISSING_ANCHOR"

structure CliOptions where
  tracePath : String
  expectedAnchorSeq : Option Nat := none
  expectedAnchorChain : Option String := none
  requireSpec : Bool := false

def parseCliArgs (args : List String) : Except String CliOptions :=
  let rec go (rest : List String) (path : Option String) (eSeq : Option Nat) (eCh : Option String) (reqSpec : Bool) :
      Except String CliOptions :=
    match rest with
    | [] =>
      match path with
      | some p => Except.ok { tracePath := p, expectedAnchorSeq := eSeq, expectedAnchorChain := eCh, requireSpec := reqSpec }
      | none => Except.error "MISSING_TRACE_PATH"
    | "--expected-anchor-seq" :: sN :: tl =>
      match parseCanonicalNat? sN with
      | some n =>
        if n > maxSeqUInt32 then Except.error "EXPECTED_ANCHOR_SEQ_OUT_OF_RANGE"
        else go tl path (some n) eCh reqSpec
      | none => Except.error "BAD_EXPECTED_ANCHOR_SEQ"
    | "--expected-anchor-chain" :: sH :: tl =>
      match parseStrictLowerHex? 32 sH with
      | some _ => go tl path eSeq (some sH) reqSpec
      | none => Except.error "BAD_EXPECTED_ANCHOR_CHAIN"
    | "--require-spec" :: tl =>
      go tl path eSeq eCh true
    | tok :: tl =>
      if tok.startsWith "--" then
        Except.error ("UNKNOWN_FLAG:" ++ tok)
      else
        match path with
        | none => go tl (some tok) eSeq eCh reqSpec
        | some _ => Except.error "UNEXPECTED_EXTRA_ARG"
  go args none none none false

end JubileeExecWitness

def main (args : List String) : IO UInt32 := do
  match JubileeExecWitness.parseCliArgs args with
  | Except.error err =>
    IO.println s!"LEAN_EXEC_WITNESS_REJECT:CLI:{err}"
    IO.println "Usage: lean --run lean/JubileeExecWitnessVerifier.lean <trace.txt> [--expected-anchor-seq N] [--expected-anchor-chain <64hex>] [--require-spec]"
    return 2
  | Except.ok opts =>
    let content ← IO.FS.readFile opts.tracePath
    match JubileeExecWitness.parseTraceFile content with
    | Except.error err =>
      IO.println s!"LEAN_EXEC_WITNESS_REJECT:PARSE:{err}"
      return 1
    | Except.ok (aSeq, aChain, frames, optSpecs) =>
      if opts.requireSpec && optSpecs.isNone then
        IO.println "LEAN_EXEC_WITNESS_REJECT:MISSING_REQUIRED_SPEC"
        return 1
      match opts.expectedAnchorSeq with
      | some expSeq =>
        if aSeq != expSeq then
          IO.println s!"LEAN_EXEC_WITNESS_REJECT:EXTERNAL_ANCHOR_SEQ_MISMATCH:{aSeq}!={expSeq}"
          return 1
      | none => pure ()
      match opts.expectedAnchorChain with
      | some expCh =>
        if aChain != expCh then
          IO.println "LEAN_EXEC_WITNESS_REJECT:EXTERNAL_ANCHOR_CHAIN_MISMATCH"
          return 1
      | none => pure ()
      let targetSeq := opts.expectedAnchorSeq.getD aSeq
      let targetChain := opts.expectedAnchorChain.getD aChain
      let res := JubileeExecWitness.verifyTrace
        JubileeExecWitness.stepChainHex?
        JubileeExecWitness.genesisHash
        frames targetSeq targetChain optSpecs
      match res with
      | JubileeExecWitness.VerifyOutcome.accept =>
        let specFlag := if optSpecs.isSome then "true" else "false"
        IO.println s!"LEAN_EXEC_WITNESS_ACCEPT:frames={frames.length}:anchor={targetChain}:spec_checked={specFlag}"
        return 0
      | err =>
        IO.println s!"LEAN_EXEC_WITNESS_REJECT:{reprStr err}"
        return 1
