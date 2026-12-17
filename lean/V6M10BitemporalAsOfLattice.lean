import Init

/-!
V6-M10, Wall 2. All submitted facts belong to a verified correction stream.
A key denotes one replaceable assertion. Both clocks are inclusive. Event ids
are immutable. The payload is a class index, never a source of trust.
-/
set_option autoImplicit false
namespace JubileeV6.M10

structure Row where
  tx : Int
  vt : Int
  eid : Int
  token : Nat
  deriving DecidableEq, Repr

structure Fact where
  key : String
  row : Row
  deriving DecidableEq, Repr

structure Pin where
  key : String
  valid : Int
  known : Int
  deriving DecidableEq, Repr

def visible (p : Pin) (e : Fact) : Bool :=
  decide (e.key = p.key ∧ e.row.vt ≤ p.valid ∧ e.row.tx ≤ p.known)

def window (p : Pin) (xs : List Fact) : List Row :=
  (xs.filter (visible p)).map Fact.row

/-- The final token comparison totalizes malformed histories only.
    The runtime rejects any conflicting binding of an event id. -/
def before (x y : Row) : Bool :=
  decide (x.tx < y.tx ∨ x.tx = y.tx ∧
    (x.vt < y.vt ∨ x.vt = y.vt ∧
    (x.eid < y.eid ∨ x.eid = y.eid ∧ x.token ≤ y.token)))

private theorem chain (x y z : Row) (h : before x y) (g : before y z) : before x z := by
  simp only [before, decide_eq_true_eq] at *
  omega

private theorem total (x y : Row) : before x y ∨ before y x := by
  simp only [before, decide_eq_true_eq]
  omega

private theorem unique (x y : Row) (h : before x y) (g : before y x) : x = y := by
  cases x
  cases y
  simp only [before, decide_eq_true_eq, Row.mk.injEq] at *
  omega

def best (cmp : Row → Row → Bool) : List Row → Option Row
  | [] => none
  | x :: xs =>
    match best cmp xs with
    | none => some x
    | some y => if cmp x y then some y else some x

def top (p : Pin) (xs : List Fact) := best before (window p xs)

def Covered (u v : Option Row) : Prop :=
  ∀ x, u = some x → ∃ y, v = some y ∧ before x y

private theorem best_spec (rs : List Row) :
    match best before rs with
    | none => ∀ x, x ∉ rs
    | some y => y ∈ rs ∧ ∀ x ∈ rs, before x y = true := by
  induction rs with
  | nil => simp [best]
  | cons a rest ih =>
    have aa : before a a = true := (total a a).elim id id
    rw [best]
    cases h : best before rest with
    | none =>
      rw [h] at ih
      simp [ih, aa]
    | some b =>
      rw [h] at ih
      change b ∈ rest ∧ ∀ x ∈ rest, before x b = true at ih
      by_cases hab : before a b = true
      · simp [hab, ih.1]
        exact ih.2
      · have ba := (total a b).resolve_left hab
        simp only [hab, List.mem_cons]
        refine ⟨Or.inl rfl, ?_⟩
        intro x hx
        rcases hx with rfl | hmem
        · exact aa
        · exact chain x b a (ih.2 x hmem) ba

private theorem covered_eq {u v : Option Row} (h : Covered u v) (g : Covered v u) : u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some y => obtain ⟨_,e,_⟩ := g y rfl; contradiction
  | some x =>
    obtain ⟨y,rfl,hxy⟩ := h x rfl
    obtain ⟨z,e,hyz⟩ := g y rfl
    cases e
    exact congrArg some (unique x y hxy hyz)

private theorem in_best {rs : List Row} {x : Row} (h : best before rs = some x) :
    x ∈ rs ∧ ∀ y ∈ rs, before y x = true := by
  have a := best_spec rs
  rw [h] at a
  exact a

private theorem bounded {rs : List Row} {x : Row} (h : x ∈ rs) :
    ∃ y, best before rs = some y ∧ before x y := by
  have a := best_spec rs
  cases e : best before rs with
  | none => rw [e] at a; exact False.elim (a x h)
  | some y => exact ⟨y, rfl, (in_best e).2 x h⟩

private theorem mono_best {xs ys : List Row} (sub : ∀ r ∈ xs, r ∈ ys) :
    Covered (best before xs) (best before ys) :=
  fun x hx => bounded (sub x (in_best hx).1)

theorem top_iff (p : Pin) (xs : List Fact) (r : Row) :
    top p xs = some r ↔ r ∈ window p xs ∧ ∀ y ∈ window p xs, before y r = true := by
  refine ⟨fun h => in_best h, ?_⟩
  rintro ⟨hr, hall⟩
  obtain ⟨y,hy,le⟩ := bounded hr
  exact hy.trans (congrArg some (unique y r (hall y (in_best hy).1) le))

def conflict (rs : List Row) (r : Row) : Bool :=
  rs.any fun x => decide (x.tx = r.tx ∧ x.vt = r.vt ∧ x.token ≠ r.token)

theorem conflict_iff (rs : List Row) (r : Row) :
    conflict rs r = true ↔ ∃ x ∈ rs, x.tx = r.tx ∧ x.vt = r.vt ∧ x.token ≠ r.token := by
  simp [conflict, List.any_eq_true]

inductive Anchor where
  | safety
  | verified (tx vt eid : Int) (target : Option Nat)
  | quorum (target : Nat)
  | prior
  deriving DecidableEq, Repr

def tier : Anchor → Nat
  | .safety => 4
  | .verified .. => 3
  | .quorum _ => 2
  | .prior => 1

def resolve (s : Bool) (q : Option Nat) (rs : List Row) : Anchor :=
  if s then .safety else
  match best before rs with
  | some r => .verified r.tx r.vt r.eid (if conflict rs r then none else some r.token)
  | none => match q with
    | some c => .quorum c
    | none => .prior

def read (p : Pin) (s : Bool) (q : Option Nat) (xs : List Fact) :=
  resolve s q (window p xs)

/-- Membership suffices even with duplicates and equal-version disagreement. -/
private theorem resolve_congr (s : Bool) (q : Option Nat) {xs ys : List Row}
    (h : ∀ r, r ∈ xs ↔ r ∈ ys) : resolve s q xs = resolve s q ys := by
  have he := covered_eq (mono_best fun r => (h r).mp) (mono_best fun r => (h r).mpr)
  have hc : conflict xs = conflict ys := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [conflict_iff, h]
  unfold resolve
  rw [he, hc]

private theorem read_congr (p : Pin) (s : Bool) (q : Option Nat) {xs ys : List Fact}
    (h : ∀ e, e ∈ xs ↔ e ∈ ys) : read p s q xs = read p s q ys := by
  apply resolve_congr
  intro r
  simp only [window, List.mem_map, List.mem_filter, h]

private theorem win_append (p : Pin) (xs ys : List Fact) :
    window p (xs ++ ys) = window p xs ++ window p ys := by
  simp [window]

theorem append_mono (p : Pin) (s : Bool) (q : Option Nat) (xs ys : List Fact) :
    Covered (top p xs) (top p (xs ++ ys)) ∧
    tier (read p s q xs) ≤ tier (read p s q (xs ++ ys)) := by
  unfold top read
  rw [win_append]
  have h : Covered (best before (window p xs)) (best before (window p xs ++ window p ys)) :=
    mono_best fun _ hx => List.mem_append.mpr (Or.inl hx)
  refine ⟨h, ?_⟩
  unfold resolve
  cases e : best before (window p xs) with
  | none =>
    cases best before (window p xs ++ window p ys) <;> cases s <;> cases q <;> simp [tier]
  | some r =>
    obtain ⟨_,hr,_⟩ := h r e
    rw [hr]
    cases s <;> exact Nat.le_refl _

theorem promotion_iff (p : Pin) (s : Bool) (q : Option Nat) (xs ys : List Fact) :
    tier (read p s q xs) < tier (read p s q (xs ++ ys)) ↔
    s = false ∧ top p xs = none ∧ top p (xs ++ ys) ≠ none := by
  unfold read resolve top
  cases s <;> cases best before (window p xs) <;>
    cases best before (window p (xs ++ ys)) <;> cases q <;> simp [tier]

/-- A batch preserves the *entire* anchor exactly when it cannot change
    the head stamp or its conflict status. The premise fixes a live incumbent. -/
theorem same_verified_iff (p : Pin) (q : Option Nat) (xs ys : List Fact) (r : Row)
    (hr : top p xs = some r) :
    (top p (xs ++ ys) = some r ∧ read p false q (xs ++ ys) = read p false q xs) ↔
    (∀ z ∈ window p ys, before z r = true) ∧
    (conflict (window p ys) r = true → conflict (window p xs) r = true) := by
  have old := (top_iff p xs r).mp hr
  have eq : top p (xs ++ ys) = some r ↔ ∀ z ∈ window p ys, before z r = true := by
    rw [top_iff, win_append]
    simp [old.1]
    exact ⟨fun h z hz => h z (Or.inr hz), fun h z hz => hz.elim (old.2 z) (h z)⟩
  have aux (ht : top p (xs ++ ys) = some r) :
      read p false q (xs ++ ys) = read p false q xs ↔
      (conflict (window p ys) r = true → conflict (window p xs) r = true) := by
    unfold read resolve
    unfold top at hr ht
    rw [ht, hr, win_append]
    have hh : conflict (window p xs ++ window p ys) r =
        (conflict (window p xs) r || conflict (window p ys) r) := List.any_append
    simp only [Bool.false_eq_true, ite_false, hh]
    cases conflict (window p xs) r <;> cases conflict (window p ys) r <;> simp
  exact ⟨fun h => ⟨eq.mp h.1, (aux h.1).mp h.2⟩,
    fun h => ⟨eq.mpr h.1, (aux (eq.mpr h.1)).mpr h.2⟩⟩

/-- Necessary as well as sufficient. One assertion at the old corner
    distinguishes any retreat of either cutoff or change of key. -/
theorem pins_iff (p u : Pin) :
    (∀ xs, Covered (top p xs) (top u xs)) ↔
    p.key = u.key ∧ p.valid ≤ u.valid ∧ p.known ≤ u.known := by
  constructor
  · intro h
    let e : Fact := ⟨p.key, p.known, p.valid, 7, 1⟩
    have old : top p [e] = some e.row := by simp [top, window, visible, e, best]
    obtain ⟨y,hy,_⟩ := h [e] _ old
    by_cases a : visible u e = true
    · simpa [visible, e] using a
    · simp [top, window, a, best] at hy
  · rintro ⟨hk,hv,ht⟩ xs
    apply mono_best
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hx,ha⟩ := List.mem_filter.mp he
    simp only [visible, decide_eq_true_eq] at ha
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hx, decide_eq_true
      ⟨ha.1.trans hk, Int.le_trans ha.2.1 hv, Int.le_trans ha.2.2 ht⟩⟩, rfl⟩

/-- A suffix is harmless to *every* history exactly when the pin sees none of it. -/
theorem historical_iff (p : Pin) (q : Option Nat) (ys : List Fact) :
    (∀ xs, read p false q (xs ++ ys) = read p false q xs) ↔
    ∀ e ∈ ys, e.key ≠ p.key ∨ p.valid < e.row.vt ∨ p.known < e.row.tx := by
  constructor
  · intro h e he
    by_cases a : visible p e = true
    · have hm : e.row ∈ window p ys := List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he,a⟩,rfl⟩
      obtain ⟨r,hb,_⟩ := bounded hm
      have no := h []
      rw [List.nil_append] at no
      have empty : window p [] = [] := rfl
      unfold read resolve at no
      rw [empty,hb] at no
      cases q <;> simp [best] at no
    · simp only [visible, decide_eq_true_eq] at a
      by_cases hk : e.key = p.key
      · exact Or.inr (by have := mt (fun h => And.intro hk h) a; omega)
      · exact Or.inl hk
  · intro h xs
    have empty : ys.filter (visible p) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he a
      simp only [visible, decide_eq_true_eq] at a
      rcases h e he with hk | hv | ht
      · exact hk a.1
      · omega
      · omega
    simp [read, window, empty]

/-- A genuine later correction displaces every older visible transaction
    even when its effective date and its event id both decrease. -/
theorem fresh_correction (p : Pin) (q : Option Nat) (xs : List Fact) (e : Fact)
    (vis : visible p e = true) (newer : ∀ x ∈ window p xs, x.tx < e.row.tx) :
    top p (xs ++ [e]) = some e.row ∧
    read p false q (xs ++ [e]) =
      .verified e.row.tx e.row.vt e.row.eid (some e.row.token) := by
  have hw : window p (xs ++ [e]) = window p xs ++ [e.row] := by
    rw [win_append]
    simp [window, vis]
  have ht : top p (xs ++ [e]) = some e.row := by
    rw [top_iff, hw]
    refine ⟨by simp, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · simp [before, newer x hm]
    · have eq := List.mem_singleton.mp hm
      subst x
      exact (total _ _).elim id id
  have clear : ¬conflict (window p (xs ++ [e])) e.row = true := by
    rw [conflict_iff, hw]
    rintro ⟨x,hx,heq,_,hne⟩
    rcases List.mem_append.mp hx with hm | hm
    · have := newer x hm
      omega
    · exact hne (congrArg Row.token (List.mem_singleton.mp hm))
  refine ⟨ht, ?_⟩
  unfold top at ht
  simp [read, resolve, ht, clear]

/- V5-M13 query bridge. Only an already surviving, query-local view is transposed.
   Native sticky ranges must still be applied to the original transaction axis. -/
def transpose (r : Row) : Row := ⟨r.vt, r.tx, r.eid, r.token⟩
def validFirst (a b : Row) : Bool :=
  decide (a.vt < b.vt ∨ a.vt = b.vt ∧
    (a.tx < b.tx ∨ a.tx = b.tx ∧
    (a.eid < b.eid ∨ a.eid = b.eid ∧ a.token ≤ b.token)))

theorem engine_bridge (rs : List Row) :
    best validFirst (rs.map transpose) = (best before rs).map transpose ∧
    ∀ r, conflict (rs.map transpose) (transpose r) = conflict rs r := by
  constructor
  · induction rs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, best, ih, best]
      cases best before xs with
      | none => rfl
      | some y =>
        have ht : validFirst (transpose x) (transpose y) = before x y := rfl
        simp only [Option.map_some, ht]
        split <;> rfl
  · intro r
    apply Bool.eq_iff_iff.mpr
    rw [conflict_iff, conflict_iff]
    constructor
    · rintro ⟨x,hx,a,b,c⟩
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact ⟨y,hy,b,a,c⟩
    · rintro ⟨x,hx,a,b,c⟩
      exact ⟨transpose x,List.mem_map.mpr ⟨x,hx,rfl⟩,b,a,c⟩

/-- Exact inversion boundary after both rows pass the two clock tests. -/
theorem backdate_iff (a b : Row) (h : a.tx < b.tx) :
    best before [a,b] = some b ∧
    (best validFirst [a,b] ≠ best before [a,b] ↔ b.vt < a.vt) := by
  have ne : a ≠ b := by intro e; rw [e] at h; omega
  have ab : before a b = true := by simp [before,h]
  simp only [best, ab, ite_true, true_and]
  by_cases v : validFirst a b = true
  · simp only [validFirst, decide_eq_true_eq] at v
    have hv : validFirst a b = true := decide_eq_true v
    simp [hv, show ¬ b.vt < a.vt by omega]
  · have hv : b.vt < a.vt := by
      simp only [validFirst, decide_eq_true_eq] at v
      omega
    simp [v, ne, hv]

/-- For arbitrary visible sets, the unadapted engine agrees exactly
    when the transaction-first winner also attains maximal valid time. -/
theorem native_agrees_iff (rs : List Row) (r : Row) (hr : best before rs = some r) :
    best validFirst rs = some r ↔ ∀ x ∈ rs, x.vt ≤ r.vt := by
  have inv (a : Row) : transpose (transpose a) = a := rfl
  have he := (engine_bridge (rs.map transpose)).1
  have hh : (rs.map transpose).map transpose = rs := by
    simp [List.map_map, Function.comp_def, inv]
  rw [hh] at he
  have hm : transpose r ∈ rs.map transpose := List.mem_map.mpr ⟨r,(in_best hr).1,rfl⟩
  obtain ⟨y,hy,hry⟩ := bounded hm
  rw [he, hy, Option.map_some, Option.some.injEq]
  constructor
  · intro ha x hx
    have le := (in_best hy).2 (transpose x) (List.mem_map.mpr ⟨_,hx,rfl⟩)
    rw [← ha]
    simp only [before, decide_eq_true_eq] at le
    simp only [transpose] at le ⊢
    omega
  · intro hv
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp (in_best hy).1
    have t := (in_best hr).2 x hx
    have v := hv x hx
    have le : before y (transpose r) = true := by
      rw [← ex]
      simp only [before, decide_eq_true_eq] at t ⊢
      simp only [transpose]
      omega
    rw [unique _ _ le hry, inv]

/- Hot replay keeps live facts plus sticky predicates only. Cold replay
   collects all writes and filters once by the complete deletion history. -/
inductive Op where
  | put (e : Fact)
  | erase (i : Int)
  | through (key : String) (cut : Int)
  deriving DecidableEq, Repr

def blocks (o : Op) (e : Fact) : Bool :=
  match o with
  | .put _ => false
  | .erase i => decide (e.row.eid = i)
  | .through k t => decide (e.key = k ∧ e.row.tx ≤ t)

def writes : Op → List Fact
  | .put e => [e]
  | _ => []

def killed (ops : List Op) (e : Fact) := ops.any fun o => blocks o e

def cold (ops : List Op) :=
  (ops.flatMap writes).filter fun e => !(killed ops e)

structure State where
  live : List Fact
  deny : Fact → Bool

def step (st : State) (o : Op) : State :=
  match o with
  | .put e => if st.deny e then st else { st with live := st.live ++ [e] }
  | .erase _ | .through .. =>
    ⟨st.live.filter (fun e => !(blocks o e)), fun e => st.deny e || blocks o e⟩

def hot (ops : List Op) := ops.foldl step ⟨[], fun _ => false⟩

private theorem refine_step (xs : List Op) (o : Op) :
    step ⟨cold xs, killed xs⟩ o = ⟨cold (xs ++ [o]), killed (xs ++ [o])⟩ := by
  cases o with
  | put e =>
    by_cases h : killed xs e = true
    · simp [step, h, cold, writes, show killed (xs ++ [.put e]) = killed xs by
        funext x; simp [killed, blocks]]
    · simp [step, h, cold, writes, show killed (xs ++ [.put e]) = killed xs by
        funext x; simp [killed, blocks]]
  | erase i | through k t =>
    simp [step, cold, writes, List.filter_filter, killed, funext_iff, Bool.and_comm]

private theorem refine_run (xs ys : List Op) :
    ys.foldl step ⟨cold xs, killed xs⟩ = ⟨cold (xs ++ ys), killed (xs ++ ys)⟩ := by
  induction ys generalizing xs with
  | nil => simp
  | cons o os ih =>
    rw [List.foldl_cons, refine_step, ih]
    simp

theorem hot_eq_cold (ops : List Op) :
    (hot ops).live = cold ops ∧ (hot ops).deny = killed ops ∧
    ∀ p s q, read p s q (hot ops).live = read p s q (cold ops) := by
  have h : hot ops = ⟨cold ops, killed ops⟩ := by
    have r := refine_run [] ops
    rw [List.nil_append] at r
    exact r
  rw [h]
  exact ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem survivor_iff (ops : List Op) (e : Fact) :
    e ∈ cold ops ↔ Op.put e ∈ ops ∧ ∀ o ∈ ops, blocks o e ≠ true := by
  have hw : e ∈ ops.flatMap writes ↔ Op.put e ∈ ops := by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨o,ho,h⟩
      cases o <;> simp_all [writes]
    · exact fun h => ⟨.put e,h,by simp [writes]⟩
  simp only [cold, List.mem_filter, hw, Bool.not_eq_true', killed, List.any_eq_false, ne_eq]

theorem permutation (xs ys : List Op) (h : xs.Perm ys) (p : Pin) (s : Bool) (q : Option Nat) :
    read p s q (hot xs).live = read p s q (hot ys).live := by
  rw [(hot_eq_cold xs).1, (hot_eq_cold ys).1]
  apply read_congr
  intro e
  simp only [survivor_iff, h.mem_iff]

/-- Removing a superseder equals omitting it from the start precisely
    when its id names no independent survivor. This is state equality
    by membership, including shadowed rows, before authority selection. -/
theorem rollback_iff (a b : List Op) (e : Fact) :
    (∀ x, x ∈ (hot (a ++ [.put e] ++ b ++ [.erase e.row.eid])).live ↔
      x ∈ cold (a ++ b)) ↔
    ∀ x ∈ cold (a ++ b), x.row.eid ≠ e.row.eid := by
  rw [(hot_eq_cold _).1]
  have he (x : Fact) :
      x ∈ cold (a ++ [.put e] ++ b ++ [.erase e.row.eid]) ↔
      x ∈ cold (a ++ b) ∧ x.row.eid ≠ e.row.eid := by
    simp only [survivor_iff, List.mem_append, List.mem_singleton, Op.put.injEq]
    constructor
    · rintro ⟨hw,hb⟩
      have ne : x.row.eid ≠ e.row.eid := by
        simpa [blocks] using hb (.erase e.row.eid) (Or.inr rfl)
      refine ⟨⟨?_, ?_⟩,ne⟩
      · rcases hw with ((ha | rfl) | hb') | hbad
        · exact Or.inl ha
        · exact False.elim (ne rfl)
        · exact Or.inr hb'
        · contradiction
      · intro o ho
        exact hb o (Or.inl (ho.imp_left Or.inl))
    · rintro ⟨⟨hw,hb⟩,ne⟩
      refine ⟨Or.inl (hw.imp_left Or.inl), ?_⟩
      intro o ho
      rcases ho with ((ha | rfl) | hb') | rfl
      · exact hb _ (Or.inl ha)
      · simp [blocks]
      · exact hb _ (Or.inr hb')
      · simp [blocks, ne]
  exact ⟨fun h x hx => ((he x).mp ((h x).mpr hx)).2,
    fun h x => (he x).trans ⟨And.left, fun hx => ⟨hx,h x hx⟩⟩⟩

theorem rollback_anchor (a b : List Op) (e : Fact) (p : Pin) (s : Bool) (q : Option Nat)
    (h : ∀ x ∈ cold (a ++ b), x.row.eid ≠ e.row.eid) :
    read p s q (hot (a ++ [.put e] ++ b ++ [.erase e.row.eid])).live =
      read p s q (cold (a ++ b)) :=
  read_congr p s q ((rollback_iff a b e).mpr h)

/-- The hot stream may already contain arbitrary id and range removals. -/
theorem append_stream (ops : List Op) (ys : List Fact) :
    (hot (ops ++ ys.map Op.put)).live =
      (hot ops).live ++ ys.filter (fun e => !(killed ops e)) := by
  have hk : killed (ops ++ ys.map Op.put) = killed ops := by
    funext e
    simp [killed, List.any_map, Function.comp_def, blocks]
  have hw : (ys.map Op.put).flatMap writes = ys := by
    clear hk
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [writes, ih]
  rw [(hot_eq_cold _).1, (hot_eq_cold ops).1]
  unfold cold
  rw [hk, List.flatMap_append, hw, List.filter_append]

/-- Exact universal law for simultaneous policy changes and arbitrary
    correction batches. A new veto masks all other conditions. -/
theorem lattice_iff (p : Pin) (s t : Bool) (q r : Option Nat) :
    (∀ (ops : List Op) (ys : List Fact), tier (read p s q (hot ops).live) ≤
      tier (read p t r (hot (ops ++ ys.map Op.put)).live)) ↔
    t = true ∨ (s = false ∧ (q ≠ none → r ≠ none)) := by
  constructor
  · intro h
    have emp := h [] []
    change tier (read p s q []) ≤ tier (read p t r []) at emp
    cases s <;> cases t <;> cases q <;> cases r <;>
      simp [read, resolve, tier, window, best] at emp ⊢
  · intro h ops ys
    rw [append_stream]
    refine Nat.le_trans (append_mono p s q (hot ops).live (ys.filter (fun e => !(killed ops e)))).2 ?_
    unfold read resolve
    cases s <;> cases t <;> cases q <;> cases r <;>
      simp at h <;> cases best before (window p ((hot ops).live ++ ys.filter (fun e => !(killed ops e)))) <;> simp [tier]

/- Shared fixtures. v=8,t=12 is a closed corner. The superseder at t=12
   is effective two ticks earlier and has both a lower id and a lower target. -/
def old : Fact := ⟨"hq", 10, 8, 41, 9⟩
def fix : Fact := ⟨"hq", 12, 6, 32, 2⟩
def tie : Fact := ⟨"hq", 12, 6, 31, 7⟩
def other : Fact := ⟨"x", 12, 8, 53, 8⟩
def next : Fact := ⟨"hq", 13, 4, 11, 3⟩
def here : Pin := ⟨"hq", 8, 12⟩
def past : Pin := ⟨"hq", 8, 11⟩

theorem authority_witness :
    read here false none [other,next] = .prior ∧
    read here false (some 4) [other,next] = .quorum 4 ∧
    read here false (some 4) [other,next,old] = .verified 10 8 41 (some 9) ∧
    read here false (some 4) [other,next,old,fix] = .verified 12 6 32 (some 2) ∧
    read here true (some 4) [other,next,old,fix] = .safety := by decide

theorem backdate_countermodel :
    best validFirst (window here [old,fix]) = some old.row ∧
    top here [old,fix] = some fix.row ∧
    top past [old,fix] = some old.row ∧
    top ⟨"hq",6,12⟩ [old,fix] = some fix.row ∧
    top ⟨"hq",5,12⟩ [old,fix] = none ∧
    best validFirst ((window here [old,fix]).map transpose) = some (transpose fix.row) ∧
    top ⟨"hq",8,13⟩ [old,fix,next] = some next.row := by decide

theorem tie_countermodel :
    top here [old,fix,tie] = top here [old,fix] ∧
    read here false (some 4) [old,fix,tie] = .verified 12 6 32 none ∧
    read here false (some 4) [old,fix] ≠ read here false (some 4) [old,fix,tie] ∧
    read here false (some 4) [old,fix,tie,next] = .verified 12 6 32 none ∧
    read ⟨"hq",8,13⟩ false (some 4) [old,fix,tie,next] = .verified 13 4 11 (some 3) := by
  decide

def history : List Op :=
  [.put old, .put fix, .put other, .put tie, .erase 31, .through "hq" 10]

theorem deletion_witness :
    read here false (some 4) (hot history).live = .verified 12 6 32 (some 2) ∧
    read here false (some 4) (hot history.reverse).live = .verified 12 6 32 (some 2) ∧
    read here false (some 4) (hot (history ++ [.erase 32,.put fix,.put old])).live =
      .quorum 4 ∧
    read here false (some 4) (hot [.put old,.put fix,.put other,.erase 32]).live =
      read here false (some 4) (cold [.put old,.put other]) ∧
    read here false (some 4) (cold [.put old,.put other]) = .verified 10 8 41 (some 9) := by
  decide

/-- Two equal current answers require different answers after the same
    excision. Even perfect knowledge of the winning anchor is insufficient. -/
theorem head_only_impossible :
    ¬ ∃ f : Anchor → Anchor, ∀ ops,
      f (read here false (some 4) (hot ops).live) =
        read here false (some 4) (hot (ops ++ [.erase 32])).live := by
  rintro ⟨f,h⟩
  have eq : read here false (some 4) (hot [.put old,.put fix]).live =
      read here false (some 4) (hot [.put other,.put fix]).live := by decide
  have he := congrArg f eq
  rw [h, h] at he
  exact (by decide : read here false (some 4) (hot ([.put old,.put fix] ++ [.erase 32])).live ≠
    read here false (some 4) (hot ([.put other,.put fix] ++ [.erase 32])).live) he

theorem boundary_countermodels :
    read here false (some 4) (hot [.put old,.put fix,.erase 32]).live ≠
      read here false (some 4) (cold [.put old,.put fix]) ∧
    read here false (some 4) (hot [.put old,.put fix,.through "hq" 12]).live = .quorum 4 ∧
    tier (read here false none [fix]) < tier (read here true none [old]) ∧
    tier (read here false none [other]) < tier (read here false (some 4) [other]) ∧
    top past [old,fix] ≠ top here [old,fix] := by decide

end JubileeV6.M10

#print axioms JubileeV6.M10.chain
#print axioms JubileeV6.M10.total
#print axioms JubileeV6.M10.unique
#print axioms JubileeV6.M10.best_spec
#print axioms JubileeV6.M10.covered_eq
#print axioms JubileeV6.M10.in_best
#print axioms JubileeV6.M10.bounded
#print axioms JubileeV6.M10.mono_best
#print axioms JubileeV6.M10.top_iff
#print axioms JubileeV6.M10.conflict_iff
#print axioms JubileeV6.M10.resolve_congr
#print axioms JubileeV6.M10.read_congr
#print axioms JubileeV6.M10.win_append
#print axioms JubileeV6.M10.append_mono
#print axioms JubileeV6.M10.promotion_iff
#print axioms JubileeV6.M10.same_verified_iff
#print axioms JubileeV6.M10.pins_iff
#print axioms JubileeV6.M10.historical_iff
#print axioms JubileeV6.M10.fresh_correction
#print axioms JubileeV6.M10.engine_bridge
#print axioms JubileeV6.M10.backdate_iff
#print axioms JubileeV6.M10.native_agrees_iff
#print axioms JubileeV6.M10.refine_step
#print axioms JubileeV6.M10.refine_run
#print axioms JubileeV6.M10.hot_eq_cold
#print axioms JubileeV6.M10.survivor_iff
#print axioms JubileeV6.M10.permutation
#print axioms JubileeV6.M10.rollback_iff
#print axioms JubileeV6.M10.rollback_anchor
#print axioms JubileeV6.M10.append_stream
#print axioms JubileeV6.M10.lattice_iff
#print axioms JubileeV6.M10.authority_witness
#print axioms JubileeV6.M10.backdate_countermodel
#print axioms JubileeV6.M10.tie_countermodel
#print axioms JubileeV6.M10.deletion_witness
#print axioms JubileeV6.M10.head_only_impossible
#print axioms JubileeV6.M10.boundary_countermodels
