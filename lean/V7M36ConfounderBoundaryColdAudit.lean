import Init

/-!
# Jubilee V7 M36 · The observation boundary for cold audits

All rows refer to one pinned revision and the same immutable ID dictionary.
Cold is the independent execution of the actual post-intervention recipe, with
its real inputs. An audit pool selects outputs, never inputs to the execution.
The policy sees one bit per pool. The evaluator alone has access to the rows.
-/

set_option autoImplicit false
namespace Jubilee.V7.M36

abbrev IDs := List Nat
abbrev Row := List UInt8
abbrev Image := Nat → Row
abbrev Packet := List (Nat × Row)

structure Audit where
  hot : Image
  cold : Image

/-- Extensional mismatch. A hidden cause with no output change is invisible here. -/
def stale (a : Audit) (i : Nat) : Bool := decide (a.hot i ≠ a.cold i)

def staleIDs (H : Nat) (a : Audit) : IDs := (List.range H).filter (stale a)

theorem staleIDs_spec (H : Nat) (a : Audit) (i : Nat) :
    i ∈ staleIDs H a ↔ i < H ∧ a.hot i ≠ a.cold i := by
  simp [staleIDs, stale]

theorem staleIDs_ordered (H : Nat) (a : Audit) :
    (staleIDs H a).Pairwise (· < ·) ∧ (staleIDs H a).Nodup :=
  ⟨List.pairwise_lt_range.filter _, List.nodup_range.filter _⟩

/-! ## What a logged policy can observe -/

/-- Version ID, recorded parents, factual bytes, staged post-cut bytes. -/
abbrev Ledger := List (Nat × IDs × Row × Row)

structure World where
  H : Nat
  fired : Nat → IDs
  before : Image
  audit : Audit

def logged (w : World) : Ledger :=
  (List.range w.H).map fun i => (i, w.fired i, w.before i, w.audit.hot i)

def changed (w : World) (i : Nat) : Bool := decide (w.before i ≠ w.audit.cold i)

def ExactOn (truth : World → Nat → Bool) (Q : Ledger → Nat → Bool) (w : World) :=
  ∀ i, i < w.H → Q (logged w) i = truth w i

/-- This covers changed-set attribution and stale-set detection separately. -/
theorem logged_view_indistinguishable (truth : World → Nat → Bool)
    {u v : World} (same : logged u = logged v) {i : Nat}
    (hu : i < u.H) (hv : i < v.H) (gap : truth u i ≠ truth v i)
    (Q : Ledger → Nat → Bool) :
    Q (logged u) = Q (logged v) ∧ ¬ (ExactOn truth Q u ∧ ExactOn truth Q v) := by
  refine ⟨congrArg Q same, ?_⟩
  rintro ⟨left, right⟩
  exact gap (((left i hu).symm.trans (congrArg (fun L => Q L i) same)).trans (right i hv))

/-- A fixed observational equivalence class cannot be separated by choosing Q later. -/
theorem logged_view_indistinguishable_all_policies (u v : World)
    (same : logged u = logged v)
    (hidden : ∃ i, i < u.H ∧ i < v.H ∧ stale u.audit i ≠ stale v.audit i) :
    ∀ Q : Ledger → Nat → Bool,
      Q (logged u) = Q (logged v) ∧
      ¬ (ExactOn (fun w => stale w.audit) Q u ∧ ExactOn (fun w => stale w.audit) Q v) := by
  obtain ⟨i, hi, hj, h⟩ := hidden
  exact logged_view_indistinguishable (fun w => stale w.audit) same hi hj h

/-! ## Lossless openings and finite digest observations -/

def packet (s : Image) (pool : IDs) : Packet := pool.map fun i => (i, s i)

def coldAudit (a : Audit) (pool : IDs) : Bool :=
  decide (packet a.hot pool ≠ packet a.cold pool)

theorem packet_eq_iff (a : Audit) (pool : IDs) :
    packet a.hot pool = packet a.cold pool ↔ ∀ i ∈ pool, a.hot i = a.cold i := by
  simp [packet, List.map_inj_left]

/-- Proved from packet equality, with no assumptions on the graph or a digest. -/
theorem cold_audit_complete (a : Audit) (pool : IDs) :
    coldAudit a pool = true ↔ ∃ i ∈ pool, a.hot i ≠ a.cold i := by
  simp [coldAudit, packet_eq_iff]

theorem cold_audit_or (a : Audit) (pool : IDs) :
    coldAudit a pool = pool.any (stale a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [cold_audit_complete, List.any_eq_true, stale, decide_eq_true_eq]

theorem cold_audit_perm (a : Audit) {s t : IDs} (p : s.Perm t) :
    coldAudit a s = coldAudit a t := by
  apply Bool.eq_iff_iff.mpr
  simp only [cold_audit_complete, p.mem_iff]

theorem full_screen (H : Nat) (a : Audit) :
    coldAudit a (List.range H) = true ↔ staleIDs H a ≠ [] := by
  simp [cold_audit_complete, staleIDs, List.filter_eq_nil_iff, stale]

abbrev Digest (width : Nat) := Fin width → Bool
abbrev Hash (width : Nat) := Packet → Digest width

variable {width : Nat}

/-- Hamming distance on two digest words. Instantiate width at 256 for SHA-256. -/
def DelSHA (hash : Hash width) (a : Audit) (pool : IDs) : Nat :=
  ((List.finRange width).filter fun j =>
    decide (hash (packet a.hot pool) j ≠ hash (packet a.cold pool) j)).length

theorem delsha_zero_iff (hash : Hash width) (a : Audit) (pool : IDs) :
    DelSHA hash a pool = 0 ↔ hash (packet a.hot pool) = hash (packet a.cold pool) := by
  simp only [DelSHA, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  constructor
  · intro h
    funext j
    exact Classical.byContradiction (h j (List.mem_finRange j))
  · intro h j _ hn
    exact hn (congrFun h j)

theorem delsha_sound (hash : Hash width) (a : Audit) (pool : IDs)
    (alarm : DelSHA hash a pool ≠ 0) : ∃ i ∈ pool, a.hot i ≠ a.cold i := by
  apply (cold_audit_complete ..).mp
  exact decide_eq_true fun e => alarm ((delsha_zero_iff ..).mpr (congrArg hash e))

/-- Only the two openings actually compared must be separated. -/
def Separated (hash : Hash width) (a : Audit) (pool : IDs) : Prop :=
  hash (packet a.hot pool) = hash (packet a.cold pool) →
    packet a.hot pool = packet a.cold pool

theorem cold_audit_complete_iff_delsha_nonzero (hash : Hash width) (a : Audit)
    (pool : IDs) (sep : Separated hash a pool) :
    (∃ i ∈ pool, a.hot i ≠ a.cold i) ↔ DelSHA hash a pool ≠ 0 := by
  refine ⟨fun bad zero => ?_, delsha_sound hash a pool⟩
  obtain ⟨i, hi, ne⟩ := bad
  exact ne ((packet_eq_iff ..).mp (sep ((delsha_zero_iff ..).mp zero)) i hi)

theorem row_delsha_iff (hash : Hash width) (a : Audit) (i : Nat)
    (sep : Separated hash a [i]) :
    stale a i = true ↔ DelSHA hash a [i] ≠ 0 := by
  simpa [stale] using cold_audit_complete_iff_delsha_nonzero hash a [i] sep

theorem separation_necessary (hash : Hash width) (a : Audit) (pool : IDs)
    (complete : coldAudit a pool = true → DelSHA hash a pool ≠ 0) :
    Separated hash a pool := by
  intro eq
  apply Classical.byContradiction
  intro ne
  exact complete (decide_eq_true ne) ((delsha_zero_iff ..).mpr eq)

/-- A nonzero distance suffices. At distance zero compare the actual openings. -/
def checked (hash : Hash width) (a : Audit) (pool : IDs) : Bool :=
  decide (DelSHA hash a pool ≠ 0) || coldAudit a pool

theorem checked_exact (hash : Hash width) (a : Audit) (pool : IDs) :
    checked hash a pool = coldAudit a pool := by
  apply Bool.eq_iff_iff.mpr
  simp only [checked, Bool.or_eq_true, decide_eq_true_eq, cold_audit_complete]
  exact ⟨fun h => h.elim (delsha_sound hash a pool) id, Or.inr⟩

/-! ## Minimal patch from the pinned cold image -/

def patch (a : Audit) (ids : IDs) : Image :=
  fun i => if i ∈ ids then a.cold i else a.hot i

theorem patch_perm (a : Audit) {s t : IDs} (p : s.Perm t) :
    patch a s = patch a t := by
  funext i
  simp only [patch, p.mem_iff]

theorem patch_exact_iff (H : Nat) (a : Audit) (ids : IDs) :
    (∀ i, i < H → patch a ids i = a.cold i) ↔ staleIDs H a ⊆ ids := by
  constructor
  · intro h i hi
    obtain ⟨bound, ne⟩ := (staleIDs_spec ..).mp hi
    by_cases m : i ∈ ids
    · exact m
    · exact (ne (by simpa [patch, m] using h i bound)).elim
  · intro sub i hi
    simp only [patch]
    split
    · rfl
    next hn =>
      exact Classical.byContradiction fun ne => hn (sub ((staleIDs_spec ..).mpr ⟨hi, ne⟩))

theorem minimum_patch (H : Nat) (a : Audit) :
    (∀ i, i < H → patch a (staleIDs H a) i = a.cold i) ∧
    ∀ ids, (∀ i, i < H → patch a ids i = a.cold i) → (staleIDs H a).length ≤ ids.length :=
  ⟨(patch_exact_iff ..).mpr (fun _ h => h), fun _ ok =>
    (staleIDs_ordered H a).2.length_le_of_subset ((patch_exact_iff ..).mp ok)⟩

theorem patched_delsha_zero (H : Nat) (hash : Hash width) (a : Audit) :
    DelSHA hash ⟨patch a (staleIDs H a), a.cold⟩ (List.range H) = 0 := by
  apply (delsha_zero_iff ..).mpr
  apply congrArg hash
  exact (packet_eq_iff ..).mpr fun i hi => (minimum_patch H a).1 i (List.mem_range.mp hi)

/-! ## Executable binary audit plans

Only the chosen continuation is needed by play. Depth and legal inspect both
branches, including unreachable transcripts. Queries use half-open intervals.
-/

abbrev Oracle := Nat → Nat → Bool

inductive Plan where
  | done (ids : IDs)
  | ask (lo hi : Nat) (next : Bool → Plan)

def play (q : Oracle) : Plan → IDs × Nat
  | .done ids => (ids, 0)
  | .ask lo hi next =>
    let rest := play q (next (q lo hi))
    (rest.1, rest.2 + 1)

def depth : Plan → Nat
  | .done _ => 0
  | .ask _ _ next => max (depth (next true)) (depth (next false)) + 1

def legal (H : Nat) : Plan → Prop
  | .done _ => True
  | .ask lo hi next => lo < hi ∧ hi ≤ H ∧ ∀ bit, legal H (next bit)

theorem spent_le_depth (q : Oracle) (t : Plan) : (play q t).2 ≤ depth t := by
  induction t with
  | done => exact Nat.le_refl _
  | ask lo hi next ih =>
    simp only [play, depth]
    apply Nat.succ_le_succ
    cases q lo hi
    · exact Nat.le_trans (ih false) (Nat.le_max_right ..)
    · exact Nat.le_trans (ih true) (Nat.le_max_left ..)

def clog2 (H : Nat) : Nat := if H ≤ 1 then 0 else (H-1).log2 + 1

theorem clog2_iff (H b : Nat) : clog2 H ≤ b ↔ H ≤ 2^b := by
  have pos : 0 < 2^b := Nat.pow_pos (by decide)
  unfold clog2
  split
  · omega
  · have h := Nat.log2_lt (n := H-1) (k := b) (by omega)
    omega

def interval (H lo hi : Nat) : IDs :=
  (List.range H).filter fun i => decide (lo ≤ i ∧ i < hi)

def oracle (H : Nat) (a : Audit) : Oracle :=
  fun lo hi => coldAudit a (interval H lo hi)

def hits (xs : IDs) : Oracle :=
  fun lo hi => xs.any fun i => decide (lo ≤ i ∧ i < hi)

theorem interval_or (H : Nat) (a : Audit) : oracle H a = hits (staleIDs H a) := by
  funext lo hi
  apply Bool.eq_iff_iff.mpr
  simp only [oracle, cold_audit_complete, interval, List.mem_filter, List.mem_range,
    decide_eq_true_eq, hits, List.any_eq_true, staleIDs_spec]
  constructor
  · rintro ⟨i, ⟨h, r⟩, ne⟩
    exact ⟨i, ⟨h, ne⟩, r⟩
  · rintro ⟨i, ⟨h, ne⟩, r⟩
    exact ⟨i, ⟨h, r⟩, ne⟩

/-- Search a dyadic window. A cut past the sentinel H needs no observation. -/
def seek (H base : Nat) (finish : Nat → Plan) : Nat → Nat → Plan
  | 0, left => finish left
  | b+1, left =>
    let mid := left + 2^b
    if H < mid then seek H base finish b left
    else .ask base mid fun yes => seek H base finish b (if yes then left else mid)

theorem seek_budget (H base : Nat) (finish : Nat → Plan) (b left d : Nat)
    (start : base ≤ left)
    (continuations : ∀ i, legal H (finish i) ∧ depth (finish i) ≤ d) :
    legal H (seek H base finish b left) ∧ depth (seek H base finish b left) ≤ d+b := by
  induction b generalizing left with
  | zero => exact continuations left
  | succ b ih =>
    have pos : 0 < 2^b := Nat.pow_pos (by decide)
    rw [seek]
    split
    · exact ⟨(ih left start).1, Nat.le_succ_of_le (ih left start).2⟩
    · have l := ih left start
      have r := ih (left + 2^b) (by omega)
      simp only [legal, depth, ↓reduceIte, Bool.false_eq_true]
      refine ⟨⟨by omega, by omega, ?_⟩, Nat.succ_le_succ (Nat.max_le.mpr ⟨l.2, r.2⟩)⟩
      intro bit
      cases bit
      · exact r.1
      · exact l.1

theorem seek_first (H base : Nat) (finish : Nat → Plan) (b left x : Nat) (q : Oracle)
    (bound : x ≤ H) (window : left ≤ x ∧ x < left + 2^b)
    (prefixBit : ∀ m, m ≤ H → (q base m = true ↔ x < m)) :
    (play q (seek H base finish b left)).1 = (play q (finish x)).1 := by
  induction b generalizing left with
  | zero =>
    rw [Nat.pow_zero] at window
    rw [seek, show left = x by omega]
  | succ b ih =>
    rw [Nat.pow_succ] at window
    rw [seek]
    split
    · exact ih left (by omega)
    next h =>
      simp only [play, prefixBit _ (Nat.le_of_not_gt h)]
      split <;> exact ih _ (by omega)

/-- No label access, mutation or terminal probe. H means the suffix is empty. -/
def scan (H b : Nat) : Nat → Nat → IDs → Plan
  | 0, _, found => .done found
  | fuel+1, base, found =>
    seek H base (fun i => if i < H then scan H b fuel (i+1) (found ++ [i])
                          else .done found) b base

theorem scan_budget (H b fuel base : Nat) (found : IDs) :
    legal H (scan H b fuel base found) ∧ depth (scan H b fuel base found) ≤ fuel*b := by
  induction fuel generalizing base found with
  | zero => simp [scan, legal, depth]
  | succ fuel ih =>
    rw [scan, Nat.succ_mul]
    apply seek_budget _ _ _ _ _ _ (Nat.le_refl _)
    intro i
    split
    · exact ih ..
    · exact ⟨True.intro, Nat.zero_le _⟩

/-- The unresolved suffix is strictly ordered and simulates all future queries. -/
structure Suffix (H base : Nat) (xs : IDs) (q : Oracle) : Prop where
  order : xs.Pairwise (· < ·)
  bounds : ∀ i ∈ xs, base ≤ i ∧ i < H
  answers : ∀ l r, base ≤ l → q l r = hits xs l r

theorem suffix_step {H base x : Nat} {xs : IDs} {q : Oracle}
    (s : Suffix H base (x :: xs) q) :
    (∀ m, q base m = true ↔ x < m) ∧ Suffix H (x+1) xs q := by
  obtain ⟨afterX, ord⟩ := List.pairwise_cons.mp s.order
  have lo := (s.bounds x (by simp)).1
  constructor
  · intro m
    rw [s.answers _ _ (Nat.le_refl _)]
    simp only [hits, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    constructor
    · rintro (⟨_, h⟩ | ⟨y, hy, _, h⟩)
      · exact h
      · exact Nat.lt_trans (afterX y hy) h
    · exact fun h => .inl ⟨lo, h⟩
  · refine ⟨ord, fun y hy => ⟨afterX y hy, (s.bounds y (.tail _ hy)).2⟩, ?_⟩
    intro l r hl
    rw [s.answers _ _ (by omega)]
    simp [hits, show ¬l ≤ x by omega]

theorem scan_correct (H b fuel base : Nat) (found xs : IDs) (q : Oracle)
    (s : Suffix H base xs q) (enough : xs.length ≤ fuel)
    (lo : base ≤ H) (fit : H ≤ base + 2^b)
    (room : xs = [] → fuel ≠ 0 → H < base + 2^b) :
    (play q (scan H b fuel base found)).1 = found ++ xs := by
  induction fuel generalizing base found xs with
  | zero =>
    have emp : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [emp, scan, play]
  | succ fuel ih =>
    rw [scan]
    cases xs with
    | nil =>
      rw [seek_first _ _ _ _ _ H q (Nat.le_refl _) ⟨lo, room rfl (by omega)⟩
        (fun m hm => by rw [s.answers base m (Nat.le_refl _)]; simp [hits, Nat.not_lt.mpr hm])]
      simp [play]
    | cons x xs =>
      have hx := s.bounds x (by simp)
      obtain ⟨bit, rest⟩ := suffix_step s
      rw [seek_first _ _ _ _ _ x q (by omega) (by omega) (fun m _ => bit m)]
      simp only [hx.2, ↓reduceIte]
      rw [ih (x+1) (found ++ [x]) xs rest (by simpa using enough) hx.2
        (by omega) (by omega)]
      simp

def localizer (H k : Nat) : Plan := scan H (clog2 H) k 0 []

theorem localizer_budget (H k : Nat) :
    legal H (localizer H k) ∧ depth (localizer H k) ≤ k * clog2 H :=
  scan_budget ..

/-- With a positive full screen, the cap may exceed the true cardinality. -/
theorem localize_up_to (H k : Nat) (a : Audit) (cap : (staleIDs H a).length ≤ k)
    (initial : k ≠ 0 → coldAudit a (List.range H) = true) :
    (play (oracle H a) (localizer H k)).1 = staleIDs H a := by
  have fit := (clog2_iff H (clog2 H)).mp (Nat.le_refl _)
  have s : Suffix H 0 (staleIDs H a) (oracle H a) :=
    ⟨(staleIDs_ordered ..).1, fun i hi => ⟨Nat.zero_le _, ((staleIDs_spec ..).mp hi).1⟩,
      fun l r _ => congrFun (congrFun (interval_or H a) l) r⟩
  exact scan_correct H (clog2 H) k 0 [] _ _ s cap (Nat.zero_le _) (by omega)
    (fun emp hk => ((full_screen H a).mp (initial hk) emp).elim)

/-- Exact k needs no screen, including k=0. Cost is actual binary rollouts. -/
theorem stale_localize_k_clog2_h (H k : Nat) (a : Audit)
    (count : (staleIDs H a).length = k) :
    let result := play (oracle H a) (localizer H k)
    result.1 = staleIDs H a ∧ result.2 ≤ k * clog2 H ∧
    (∀ i, i < H → patch a result.1 i = a.cold i) := by
  have ok := localize_up_to H k a (Nat.le_of_eq count) (fun hk =>
    (full_screen H a).mpr (fun emp => hk (by simpa [emp] using count.symm)))
  exact ⟨ok, Nat.le_trans (spent_le_depth ..) (localizer_budget H k).2,
    by rw [ok]; exact (minimum_patch H a).1⟩

/-- The hash-first implementation has the same IDs and the same path length. -/
theorem checked_play (hash : Hash width) (H : Nat) (a : Audit) (t : Plan) :
    play (fun l r => checked hash a (interval H l r)) t = play (oracle H a) t := by
  unfold oracle
  simp only [checked_exact]

/-! ## Sharpness of the binary observation model -/

def leaves : Plan → List IDs
  | .done ids => [ids]
  | .ask _ _ next => leaves (next true) ++ leaves (next false)

theorem leaf_capacity (t : Plan) :
    (leaves t).length ≤ 2 ^ depth t ∧ ∀ q, (play q t).1 ∈ leaves t := by
  induction t with
  | done => simp [leaves, depth, play]
  | ask l r next ih =>
    rw [leaves, List.length_append, depth, Nat.pow_succ, Nat.mul_two]
    constructor
    · exact Nat.add_le_add
        (Nat.le_trans (ih true).1 (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)))
        (Nat.le_trans (ih false).1 (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)))
    · intro q
      simp only [play, List.mem_append]
      cases q l r
      · exact .inr ((ih false).2 q)
      · exact .inl ((ih true).2 q)

theorem binary_lower (t : Plan) (states : List IDs) (distinct : states.Nodup)
    (realized : ∀ xs ∈ states, ∃ q, (play q t).1 = xs) :
    clog2 states.length ≤ depth t := by
  apply (clog2_iff ..).mpr
  apply Nat.le_trans _ (leaf_capacity t).1
  apply distinct.length_le_of_subset
  intro xs h
  obtain ⟨q, eq⟩ := realized xs h
  rw [← eq]
  exact (leaf_capacity t).2 q

def oneChange (i : Nat) : Audit :=
  ⟨fun _ => [0], fun j => if j = i then [1] else [0]⟩

theorem one_change_realized {i H : Nat} (bound : i < H) :
    staleIDs H (oneChange i) = [i] := by
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup (staleIDs_ordered ..).2 (by simp)).mpr
  intro j
  by_cases h : j = i
  · subst j
    simp [staleIDs_spec, oneChange, bound]
  · simp [staleIDs_spec, oneChange, h]

/-- Exact minimax depth on the one-stale family, even with adaptive cuts. -/
theorem single_stale_minimax (H : Nat) :
    depth (localizer H 1) = clog2 H ∧
    ∀ t, (∀ i, i < H → (play (oracle H (oneChange i)) t).1 = [i]) →
      clog2 H ≤ depth t := by
  have lower : ∀ t, (∀ i, i < H → (play (oracle H (oneChange i)) t).1 = [i]) →
      clog2 H ≤ depth t := by
    intro t ok
    have nd : ((List.range H).map fun i => [i]).Nodup := by
      simpa [List.Nodup, List.pairwise_map] using (List.nodup_range (n := H))
    have h := binary_lower t _ nd (by
      intro xs hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact ⟨_, ok i (List.mem_range.mp hi)⟩)
    simpa using h
  refine ⟨Nat.le_antisymm (by simpa using (localizer_budget H 1).2) (lower _ ?_), lower⟩
  intro i hi
  have e := one_change_realized hi
  exact (stale_localize_k_clog2_h H 1 (oneChange i) (by rw [e]; rfl)).1.trans e

theorem zero_cost_constant (t : Plan) (q s : Oracle) (free : (play q t).2 = 0) :
    (play s t).1 = (play q t).1 := by
  cases t with
  | done => rfl
  | ask => simp [play] at free

/-- Even with positivity, both singleton paths at H=2 exhaust the first bit.
No plan can also return the pair, even if allowed more time on the pair. -/
theorem unknown_count_obstruction (t : Plan) (q₀ q₁ q₂ : Oracle)
    (left : (play q₀ t).1 = [0]) (right : (play q₁ t).1 = [1])
    (c₀ : (play q₀ t).2 ≤ 1) (c₁ : (play q₁ t).2 ≤ 1) :
    (play q₂ t).1 ≠ [0,1] := by
  cases t with
  | done xs =>
    simp only [play] at left ⊢
    simp [left]
  | ask l r next =>
    simp only [play] at left right c₀ c₁ ⊢
    have z₀ := zero_cost_constant (next (q₀ l r)) q₀ (free := by omega)
    have z₁ := zero_cost_constant (next (q₁ l r)) q₁ (free := by omega)
    have diff : q₀ l r ≠ q₁ l r := by
      intro e
      have h := (z₀ q₁).trans left
      rw [e, right] at h
      contradiction
    have either : q₂ l r = q₀ l r ∨ q₂ l r = q₁ l r := by
      cases h : q₀ l r <;> cases g : q₁ l r <;> cases q₂ l r <;> simp_all
    rcases either with h | h
    · rw [h, z₀, left]
      decide
    · rw [h, z₁, right]
      decide

/-! ## Executed witnesses and controls -/

/-- Root 0 changes from 7 to 2. In the second world, slot 2 reads root 0
outside ExecWitness. Both factual values at slot 2 are 9. -/
def derive (hidden : Bool) (root : UInt8) : Image :=
  let y := if hidden then root + 2 else 9
  fun i => match i with
    | 0 => [root]
    | 1 => [root + 1]
    | 2 => [y]
    | 3 => [31]
    | 4 => [y + 1]
    | 5 => [y + 1, y]
    | _ => []

def witnessReads : Nat → IDs
  | 1 => [0]
  | 4 => [2]
  | 5 => [4,2]
  | _ => []

def experiment (hidden : Bool) : World :=
  ⟨6, witnessReads, derive hidden 7, ⟨derive false 2, derive hidden 2⟩⟩

theorem hidden_read_countermodel (Q : Ledger → Nat → Bool) :
    let u := experiment false
    let v := experiment true
    logged u = logged v ∧ v.fired 2 = [] ∧
    ¬ (ExactOn changed Q u ∧ ExactOn changed Q v) ∧
    ¬ (ExactOn (fun w => stale w.audit) Q u ∧ ExactOn (fun w => stale w.audit) Q v) := by
  have same : logged (experiment false) = logged (experiment true) := by decide
  exact ⟨same, rfl,
    (logged_view_indistinguishable changed same (i := 2) (by decide) (by decide)
      (by decide) Q).2,
    (logged_view_indistinguishable_all_policies _ _ same
      ⟨2, by decide, by decide, by decide⟩ Q).2⟩

theorem cascade_witness :
    let a := (experiment true).audit
    staleIDs 6 (experiment false).audit = [] ∧ staleIDs 6 a = [2,4,5] ∧
    coldAudit a [0,1,3] = false ∧ coldAudit a [1,4] = true ∧
    play (oracle 6 a) (localizer 6 3) = ([2,4,5], 6) ∧
    packet (patch a [5,2,4]) (List.range 6) = packet a.cold (List.range 6) ∧
    packet (patch a [2,4]) (List.range 6) ≠ packet a.cold (List.range 6) := by decide

/-- Two disjoint mismatches: byte order and absence versus a present zero. -/
def sparseExample : Audit :=
  ⟨fun i => if i = 1 then [3,8] else if i = 6 then [] else [11],
   fun i => if i = 1 then [8,3] else if i = 6 then [0] else [11]⟩

theorem sparse_witness :
    staleIDs 8 sparseExample = [1,6] ∧
    play (oracle 8 sparseExample) (localizer 8 2) = ([1,6], 6) ∧
    play (oracle 8 sparseExample) (localizer 8 4) = ([1,6], 7) ∧
    play (oracle 1 (oneChange 0)) (localizer 1 1) = ([0], 0) ∧
    play (oracle 0 sparseExample) (localizer 0 0) = ([], 0) := by decide

def flat : Hash 4 := fun _ _ => false

/-- Concrete finite-hash collision, plus a nonconstant separating test code. -/
def testCode : Hash 4 := fun p j => decide (p = [(1,[3,8])] ∧ j.val < 3)

theorem collision_countermodel :
    stale sparseExample 1 = true ∧ DelSHA flat sparseExample [1] = 0 ∧
    ¬ Separated flat sparseExample [1] ∧ checked flat sparseExample [1] = true ∧
    DelSHA testCode sparseExample [1] = 3 ∧ Separated testCode sparseExample [1] := by
  refine ⟨by decide, by decide, fun h => ?_, by decide, by decide, ?_⟩
  · exact absurd (h rfl) (by decide)
  · intro eq
    exact absurd (congrFun eq ⟨0, by decide⟩) (by decide)

theorem logged_replay_misses :
    let a := (experiment true).audit
    coldAudit ⟨a.hot, derive false 2⟩ (List.range 6) = false ∧
    coldAudit a (List.range 6) = true := by decide

end Jubilee.V7.M36

#print axioms Jubilee.V7.M36.staleIDs_spec
#print axioms Jubilee.V7.M36.staleIDs_ordered
#print axioms Jubilee.V7.M36.logged_view_indistinguishable
#print axioms Jubilee.V7.M36.logged_view_indistinguishable_all_policies
#print axioms Jubilee.V7.M36.packet_eq_iff
#print axioms Jubilee.V7.M36.cold_audit_complete
#print axioms Jubilee.V7.M36.cold_audit_or
#print axioms Jubilee.V7.M36.cold_audit_perm
#print axioms Jubilee.V7.M36.full_screen
#print axioms Jubilee.V7.M36.delsha_zero_iff
#print axioms Jubilee.V7.M36.delsha_sound
#print axioms Jubilee.V7.M36.cold_audit_complete_iff_delsha_nonzero
#print axioms Jubilee.V7.M36.row_delsha_iff
#print axioms Jubilee.V7.M36.separation_necessary
#print axioms Jubilee.V7.M36.checked_exact
#print axioms Jubilee.V7.M36.patch_perm
#print axioms Jubilee.V7.M36.patch_exact_iff
#print axioms Jubilee.V7.M36.minimum_patch
#print axioms Jubilee.V7.M36.patched_delsha_zero
#print axioms Jubilee.V7.M36.spent_le_depth
#print axioms Jubilee.V7.M36.clog2_iff
#print axioms Jubilee.V7.M36.interval_or
#print axioms Jubilee.V7.M36.seek_budget
#print axioms Jubilee.V7.M36.seek_first
#print axioms Jubilee.V7.M36.scan_budget
#print axioms Jubilee.V7.M36.suffix_step
#print axioms Jubilee.V7.M36.scan_correct
#print axioms Jubilee.V7.M36.localizer_budget
#print axioms Jubilee.V7.M36.localize_up_to
#print axioms Jubilee.V7.M36.stale_localize_k_clog2_h
#print axioms Jubilee.V7.M36.checked_play
#print axioms Jubilee.V7.M36.leaf_capacity
#print axioms Jubilee.V7.M36.binary_lower
#print axioms Jubilee.V7.M36.one_change_realized
#print axioms Jubilee.V7.M36.single_stale_minimax
#print axioms Jubilee.V7.M36.zero_cost_constant
#print axioms Jubilee.V7.M36.unknown_count_obstruction
#print axioms Jubilee.V7.M36.hidden_read_countermodel
#print axioms Jubilee.V7.M36.cascade_witness
#print axioms Jubilee.V7.M36.sparse_witness
#print axioms Jubilee.V7.M36.collision_countermodel
#print axioms Jubilee.V7.M36.logged_replay_misses
