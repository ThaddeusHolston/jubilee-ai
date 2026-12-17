import Init

/-!
V6-M24 · finite survivor snapshots and publication, optimal post-fold windows.
Natural numbers intern IDs, roles, terms, profiles and requests. All encodings,
rankings and digest routines are deterministic parameters of the live projection.
-/
set_option autoImplicit false
namespace V6M24

abbrev Bytes := List UInt8

structure Fact where
  role : Nat
  doc : Bytes
  answer : Bytes
  terms : List Nat
  fp16LE : Bytes
  deriving DecidableEq

abbrev Row := Nat × Fact
abbrev Catalog := Nat → Fact

def charge (f : Row → Nat) (xs : List Row) := (xs.map f).sum
def size (r : Row) := r.2.terms.length
def occurs (t : Nat) (r : Row) : Nat := if t ∈ r.2.terms then 1 else 0
def postings (t : Nat) (xs : List Row) :=
  (xs.filter (fun r => decide (t ∈ r.2.terms))).map (fun r => (r.1, r.2.terms.count t))

structure Index where
  rows : List Row
  total : Nat
  df : Nat → Nat

def build (xs : List Row) : Index := ⟨xs, charge size xs, fun t => charge (occurs t) xs⟩

/-- Only contributions of present rows are debited, including on repeated cuts. -/
def excise (k : Nat) (s : Index) : Index :=
  let lost := s.rows.filter (fun r => r.1 == k)
  ⟨s.rows.filter (fun r => r.1 != k), s.total - charge size lost,
    fun t => s.df t - charge (occurs t) lost⟩

theorem debit_exact (f : Row → Nat) (xs : List Row) (k : Nat) :
    charge f xs = charge f (xs.filter (fun r => r.1 != k)) +
      charge f (xs.filter (fun r => r.1 == k)) := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    unfold charge at *
    by_cases h : r.1 = k <;> simp [h] <;> omega

theorem hot_step (k : Nat) (xs : List Row) :
    excise k (build xs) = build (xs.filter (fun r => r.1 != k)) := by
  unfold excise build
  dsimp only
  congr 1
  · have := debit_exact size xs k
    omega
  · funext t
    have := debit_exact (occurs t) xs k
    omega

def ordered (ks : List Nat) := ks.mergeSort (fun x y => decide (x ≤ y))
def catalogRows (f : Catalog) (ks : List Nat) : List Row :=
  (ordered ks).map (fun k => (k, f k))
def cold (f : Catalog) (ks dead : List Nat) : Index :=
  build (catalogRows f (ks.filter (fun k => decide (k ∉ dead))))

def sweep : List Nat → Index → Index
  | [], s => s
  | k :: ks, s => sweep ks (excise k s)

theorem sorted_keys (ks : List Nat) : (ordered ks).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
    (by simp; omega) (by simp; omega) ks
  simpa [ordered] using h

theorem ordered_filter (ks js : List Nat) (p : Nat → Bool) (hp : ks.Perm js) :
    (ordered ks).filter p = ordered (js.filter p) := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm)
    ((sorted_keys ks).filter p) (sorted_keys _)
  exact (((List.mergeSort_perm ks _).trans hp).filter p).trans
    (List.mergeSort_perm _ _).symm

theorem sweep_rows (xs : List Row) (ds : List Nat) :
    sweep ds (build xs) = build (xs.filter (fun r => decide (r.1 ∉ ds))) := by
  induction ds generalizing xs with
  | nil => rw [sweep, List.filter_eq_self.mpr (by simp)]
  | cons k ds ih =>
    rw [sweep, hot_step, ih, List.filter_filter]
    apply congrArg build
    apply List.filter_congr
    intro r _
    by_cases h : r.1 = k <;> simp [h]

theorem hot_eq_cold (f : Catalog) (ks js ds : List Nat) (hp : ks.Perm js) :
    sweep ds (build (catalogRows f ks)) = cold f js ds := by
  rw [sweep_rows]
  unfold cold catalogRows
  rw [← ordered_filter ks js _ hp, List.filter_map]
  rfl

/-- History equivalence only needs agreement on IDs actually enrolled. -/
def SameCuts (ks a b : List Nat) : Prop := ∀ k ∈ ks, k ∈ a ↔ k ∈ b

theorem cold_iff (f : Catalog) (ks a b : List Nat) :
    cold f ks a = cold f ks b ↔ SameCuts ks a b := by
  constructor
  · intro h k hk
    have key (ds : List Nat) : k ∈ (cold f ks ds).rows.map Prod.fst ↔ k ∉ ds := by
      simp [cold, build, catalogRows, ordered, Function.comp_def, hk]
    have e := key a
    rw [h, key] at e
    by_cases ha : k ∈ a <;> by_cases hb : k ∈ b <;> simp_all
  · intro h
    unfold cold
    congr 2
    apply List.filter_congr
    intro k hk
    simp [h k hk]

/-- A separating one-byte query witnesses any effective deletion disagreement. -/
theorem bytes_iff (f : Catalog) (ks a b : List Nat) :
    (∀ read : Index → Bytes, read (cold f ks a) = read (cold f ks b)) ↔ SameCuts ks a b := by
  constructor
  · intro h k hk
    have e := h (fun s => if k ∈ s.rows.map Prod.fst then [1] else [0])
    by_cases ha : k ∈ a <;> by_cases hb : k ∈ b <;>
      simp [cold, build, catalogRows, ordered, Function.comp_def, hk, ha, hb] at e ⊢
  · intro h read
    rw [(cold_iff f ks a b).mpr h]

/- A read is a pure function of profile, request and the joint live index. -/
abbrev Read := Nat → Nat → Index → Bytes
abbrev Reply := Nat × Bytes

structure Pin where
  gen : Nat
  rev : Nat
  reply : Reply

structure World where
  live : Index
  profile : Nat
  gen : Nat
  rev : Nat
  next : Nat
  slot : Nat → Option Pin

inductive Cmd where
  | cut (k : Nat)
  | peer (k : Nat)
  | rotate (profile : Nat)
  | grab (q : Nat)
  | send (origin i : Nat)
  deriving DecidableEq

def initial (f : Catalog) (ks : List Nat) (profile : Nat) : World :=
  ⟨build (catalogRows f ks), profile, 0, 0, 1, fun _ => none⟩

def capture (read : Read) (m : World) (q : Nat) : Pin :=
  ⟨m.gen, m.rev, q, read m.profile q m.live⟩

/-- Publication observes a pending entry under both clocks at its linearization point. -/
def emit (owner : Nat) (m : World) (origin i : Nat) : Option Reply :=
  if origin = owner then
    match m.slot i with
    | none => none
    | some p => if p.gen = m.gen ∧ p.rev = m.rev then some p.reply else none
  else none

def step (read : Read) (owner : Nat) (m : World) : Cmd → World
  | .cut k => {m with live := excise k m.live, gen := m.gen + 1, rev := m.rev + 1}
  | .peer k => {m with live := excise k m.live, rev := m.rev + 1}
  | .rotate v => {m with profile := v, gen := m.gen + 1}
  | .grab q => {m with next := m.next + 1, slot := fun i => if i = m.next then some (capture read m q) else m.slot i}
  | .send o j => {m with slot := fun i => if o = owner ∧ i = j then none else m.slot i}

def run (read : Read) (owner : Nat) (m : World) (xs : List Cmd) :=
  xs.foldl (step read owner) m

def cuts (xs : List Cmd) := xs.filterMap fun
  | .cut k | .peer k => some k
  | _ => none

def Bound (read : Read) (m : World) (p : Pin) : Prop :=
  p.gen ≤ m.gen ∧ p.rev ≤ m.rev ∧
    (p.gen = m.gen → p.rev = m.rev → p.reply.2 = read m.profile p.reply.1 m.live)

def Valid (read : Read) (m : World) : Prop :=
  ∀ i p, m.slot i = some p → i < m.next ∧ Bound read m p

theorem step_valid (r : Read) (o : Nat) (m : World) (x : Cmd) (h : Valid r m) :
    Valid r (step r o m x) := by
  intro i p hs
  cases x with
  | grab q =>
    simp only [step] at hs ⊢
    split at hs
    · cases hs
      simp [Bound, capture, *]
    · have a := h i p hs
      exact ⟨Nat.lt_succ_of_lt a.1, a.2⟩
  | send a j =>
    simp only [step] at hs ⊢
    split at hs
    · contradiction
    · exact h i p hs
  | _ =>
    obtain ⟨hi, hg, hv, _⟩ := h i p hs
    simp only [step, Bound]
    exact ⟨hi, by omega, by omega, by intros; omega⟩

theorem trace_valid (r : Read) (o : Nat) (m : World) (xs : List Cmd) (h : Valid r m) :
    Valid r (run r o m xs) := by
  induction xs generalizing m with
  | nil => exact h
  | cons x xs ih => exact ih _ (step_valid r o m x h)

theorem trace_live (r : Read) (o : Nat) (m : World) (xs : List Cmd) :
    (run r o m xs).live = sweep (cuts xs) m.live := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    change (run r o (step r o m x) xs).live = _
    rw [ih]
    cases x <;> rfl

theorem emit_sound (r : Read) (o a i q : Nat) (b : Bytes) (m : World)
    (h : Valid r m) (he : emit o m a i = some (q, b)) :
    a = o ∧ b = r m.profile q m.live := by
  unfold emit at he
  split at he
  · rename_i ha
    split at he
    · contradiction
    · rename_i p hp
      split at he
      · rename_i ht
        have hb := (h i p hp).2.2.2 ht.1 ht.2
        rw [Option.some.inj he] at hb
        exact ⟨ha, hb⟩
      · contradiction
  · contradiction

def disrupts (o i : Nat) : Cmd → Bool
  | .grab _ => false
  | .send a j => decide (a = o ∧ i = j)
  | _ => true

/-- No existing pending pin can match a strict successor of either clock. -/
theorem old_slot_step (r : Read) (o i : Nat) (m : World) (x : Cmd)
    (h : Valid r m) (hi : i < m.next) :
    emit o (step r o m x) o i =
      if disrupts o i x then none else emit o m o i := by
  cases x with
  | grab q => simp [emit, step, disrupts, Nat.ne_of_lt hi] <;> rfl
  | send a j => by_cases e : a = o ∧ i = j <;> simp [emit, step, disrupts, e] <;> rfl
  | _ =>
    cases hs : m.slot i with
    | none => simp [emit, step, disrupts, hs]
    | some p =>
      obtain ⟨_, hg, hv, _⟩ := h i p hs
      have ge : p.gen ≠ m.gen + 1 := by omega
      have re : p.rev ≠ m.rev + 1 := by omega
      simp_all [emit, step, disrupts]

theorem old_slot_trace (r : Read) (o i : Nat) (m : World) (xs : List Cmd)
    (h : Valid r m) (hi : i < m.next) :
    emit o (run r o m xs) o i =
      if xs.any (disrupts o i) then none else emit o m o i := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    have hi' : i < (step r o m x).next := by cases x <;> simp [step] <;> omega
    change emit o (run r o (step r o m x) xs) o i = _
    rw [ih _ (step_valid r o m x h) hi', old_slot_step r o i m x h hi]
    cases hd : disrupts o i x <;> simp [hd]

/-- Exact liveness and exclusion, including foreign, used and ABA pins. -/
theorem publish_iff (r : Read) (o a q : Nat) (m : World) (xs : List Cmd)
    (h : Valid r m) (v : Reply) :
    emit o (run r o (step r o m (.grab q)) xs) a m.next = some v ↔
      a = o ∧ xs.any (disrupts o m.next) = false ∧ (q, r m.profile q m.live) = v := by
  by_cases e : a = o
  · subst a
    rw [old_slot_trace _ _ _ _ _ (step_valid r o m _ h) (by simp [step])]
    cases ha : xs.any (disrupts o m.next) <;> simp [emit, step, capture]
  · simp [emit, e]

theorem published_hot_eq_cold (r : Read) (f : Catalog) (ks js : List Nat)
    (v o a i q : Nat) (b : Bytes) (xs : List Cmd) (hp : ks.Perm js)
    (he : emit o (run r o (initial f ks v) xs) a i = some (q, b)) :
    b = r (run r o (initial f ks v) xs).profile q (cold f js (cuts xs)) := by
  have h := (emit_sound r o a i q b _ (trace_valid r o (initial f ks v) xs
    (by simp [Valid, initial])) he).2
  rw [trace_live] at h
  exact h.trans (congrArg (r _ q) (hot_eq_cold f ks js _ hp))

/-- Compare arbitrary successful publication cuts. Histories, owners, generations,
slot numbers, enrollment order and deletion multiplicities may all differ. -/
theorem published_live_bytes_confluent (r : Read) (f : Catalog) (ks js : List Nat)
    (v w o u a c i j q : Nat) (b d : Bytes) (xs ys : List Cmd) (hp : ks.Perm js)
    (hd : SameCuts ks (cuts xs) (cuts ys))
    (hv : (run r o (initial f ks v) xs).profile = (run r u (initial f js w) ys).profile)
    (hx : emit o (run r o (initial f ks v) xs) a i = some (q, b))
    (hy : emit u (run r u (initial f js w) ys) c j = some (q, d))
    (sha : Bytes → Bytes) : b = d ∧ sha b = sha d := by
  have h := published_hot_eq_cold r f ks ks v o a i q b xs (.refl _) hx
  rw [hv, (cold_iff f ks _ _).mpr hd] at h
  have e := h.trans (published_hot_eq_cold r f js ks w u c j q d ys hp.symm hy).symm
  exact ⟨e, congrArg sha e⟩

/- Four different rows, a repeated term, two surviving answers and two clocks. -/
def demo (k : Nat) : Fact :=
  ⟨100+k, [UInt8.ofNat (48+k)], [UInt8.ofNat (64+k)], [7,k,7],
    if k % 2 = 0 then [0,60,0,0] else [0,0,0,60]⟩

def probe : Read := fun v q s =>
  [UInt8.ofNat v, UInt8.ofNat s.total, UInt8.ofNat (s.df q)] ++
    s.rows.flatMap (fun r => [UInt8.ofNat r.2.role] ++ r.2.answer ++ r.2.fp16LE)

def testRun (xs : List Cmd) := run probe 8 (initial demo [4,1,3,2] 5) xs
def testPayload : Bytes := [5,6,2,102,66,0,60,0,0,104,68,0,60,0,0]

theorem demo_orders :
    ordered [4,1,3,2] = [1,2,3,4] ∧ ordered [2,3,4,1] = [1,2,3,4] := by
  constructor
  · unfold ordered
    rw [show [4,1,3,2] = [4,1] ++ [3,2] from rfl, List.mergeSort_append _ _ (by decide) (by decide)]
    simp
  · unfold ordered
    rw [show [2,3,4,1] = [2,3] ++ [4,1] from rfl, List.mergeSort_append _ _ (by decide) (by decide)]
    simp

theorem survivor_publication_witness :
    let x := testRun [.grab 7, .peer 1, .cut 3, .cut 1, .grab 7]
    let y := run probe 9 (initial demo [2,3,4,1] 5) [.cut 3, .cut 1, .grab 7]
    postings 7 x.live.rows = [(2,2),(4,2)] ∧ x.live.df 1 = 0 ∧
    emit 8 x 8 1 = none ∧ emit 8 x 8 2 = some (7, testPayload) ∧
    emit 9 y 9 1 = some (7, testPayload) ∧
    probe 5 7 (cold demo [4,2] []) = testPayload := by
  have h : ordered ([4,2].filter (fun k => decide (k ∉ ([] : List Nat)))) = [2,4] := by
    change ordered [4,2] = _
    simp [ordered]
  simp only [testRun, initial, cold, catalogRows, demo_orders.1, demo_orders.2, h]
  decide

theorem peer_countermodel :
    let m := testRun [.grab 7]
    let n := testRun [.grab 7, .peer 1]
    m.gen = n.gen ∧ m.rev < n.rev ∧ m.slot 1 = some (capture probe m 7) ∧
    probe 5 7 m.live ≠ probe 5 7 n.live ∧ emit 8 n 8 1 = none := by
  simp only [testRun, initial, catalogRows, demo_orders.1]
  refine ⟨rfl, by decide, rfl, by decide, rfl⟩

theorem aba_replay_witness :
    let m := testRun [.grab 7]
    let n := testRun [.grab 7, .rotate 6, .rotate 5]
    m.rev = n.rev ∧ probe m.profile 7 m.live = probe n.profile 7 n.live ∧
    emit 8 m 8 1 ≠ none ∧ emit 8 n 8 1 = none ∧ emit 8 m 9 1 = none ∧
    emit 8 (step probe 8 m (.send 8 1)) 8 1 = none := by
  simp only [testRun, initial, catalogRows, demo_orders.1]
  decide

theorem cache_and_role_countermodels :
    let s := cold demo [4,1,3,2] [1,3]
    let stale := {s with df := (cold demo [4,1,3,2] []).df}
    let rebound := cold (fun k => {demo k with role := 200+k}) [4,1,3,2] [1,3]
    stale.rows = s.rows ∧ probe 5 7 stale ≠ probe 5 7 s ∧
    rebound.rows.map Prod.fst = s.rows.map Prod.fst ∧ probe 5 7 rebound ≠ probe 5 7 s := by
  have h : ordered ([4,1,3,2].filter (fun k => decide (k ∉ [1,3]))) = [2,4] := by
    change ordered [4,2] = _
    simp [ordered]
  have e : [4,1,3,2].filter (fun k => decide (k ∉ ([] : List Nat))) = [4,1,3,2] := by decide
  simp only [cold, catalogRows, h, e, demo_orders.1]
  decide

/- The planner operates on post-fold indices. A window is [start, start+len).
   d = min(requested span, folded length), w = min(width, encoder-special).
   Count every position, even when two slices have identical token contents. -/
structure Window where
  start : Nat
  len : Nat
  deriving DecidableEq

def Fits (n w : Nat) (ws : List Window) : Prop :=
  ∀ x ∈ ws, 0 < x.len ∧ x.len ≤ w ∧ x.start + x.len ≤ n

def Covers (n d : Nat) (ws : List Window) : Prop :=
  ∀ p b : Nat, 0 < b → b ≤ d → p + b ≤ n →
    ∃ x ∈ ws, x.start ≤ p ∧ p + b ≤ x.start + x.len

def cost (ws : List Window) := (ws.map Window.len).sum
def stride (w d : Nat) := w + 1 - d
def need (n w d : Nat) := if n = 0 then 0 else (n - d) / stride w d + 1
def window (n w d j : Nat) : Window :=
  let a := j * stride w d
  ⟨a, min w (n - a)⟩
def plan (n w d : Nat) := (List.range (need n w d)).map (window n w d)

def slots (d : Nat) (x : Window) :=
  (List.range (x.len + 1 - d)).map (fun i => x.start + i)
def useful (d : Nat) (ws : List Window) :=
  (ws.filter (fun x => decide (d ≤ x.len))).length

/-- Arbitrary lists may duplicate or waste windows. Count only useful ones for overlap cost. -/
theorem accounting (n w d : Nat) (ws : List Window) (hd : 0 < d) (hf : Fits n w ws) :
    (ws.flatMap (slots d)).length ≤ useful d ws * stride w d ∧
    (ws.flatMap (slots d)).length + useful d ws * (d-1) ≤ cost ws := by
  induction ws with
  | nil => simp [cost, useful]
  | cons x xs ih =>
    have hw := (hf x (by simp)).2.1
    have hs := ih (fun y hy => hf y (by simp [hy]))
    unfold useful stride cost at *
    by_cases h : d ≤ x.len
    · simp only [List.flatMap_cons, List.length_append, List.filter_cons, h, decide_true,
        ite_true, List.length_cons, Nat.add_mul, Nat.one_mul, List.map_cons, List.sum_cons]
      rw [show (slots d x).length = x.len + 1 - d by simp [slots]]
      omega
    · simp only [List.flatMap_cons, List.length_append, List.filter_cons, h, decide_false,
        Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
      rw [show (slots d x).length = x.len + 1 - d by simp [slots]]
      omega

theorem start_count (n d : Nat) (ws : List Window) (hd : 0 < d) (hn : d ≤ n)
    (hc : Covers n d ws) : n - d + 1 ≤ (ws.flatMap (slots d)).length := by
  have hs : List.range (n - d + 1) ⊆ ws.flatMap (slots d) := by
    intro p hp
    rw [List.mem_range] at hp
    obtain ⟨x, hx, ha, hb⟩ := hc p d hd (Nat.le_refl _) (by omega)
    refine List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨p - x.start, ?_, ?_⟩⟩
    · rw [List.mem_range]
      omega
    · omega
  simpa using List.nodup_range.length_le_of_subset hs

theorem plan_lower (n w d : Nat) (ws : List Window) (hd : 0 < d) (hn : d ≤ n)
    (hf : Fits n w ws) (hc : Covers n d ws) :
    d ≤ w ∧ need n w d ≤ ws.length ∧ n-d+1 + need n w d * (d-1) ≤ cost ws := by
  obtain ⟨x, hx, _, he⟩ := hc 0 d hd (Nat.le_refl _) (by omega)
  have hw := (hf x hx).2.1
  have hcap := start_count n d ws hd hn hc
  obtain ⟨h₁, h₂⟩ := accounting n w d ws hd hf
  have hs : 0 < stride w d := by unfold stride; omega
  have hm : need n w d ≤ useful d ws := by
    unfold need
    rw [ite_eq_right (by omega)]
    exact (Nat.div_lt_iff_lt_mul hs).mpr (by omega)
  have hu : useful d ws ≤ ws.length := List.length_filter_le _ _
  have ht := Nat.mul_le_mul_right (d-1) hm
  omega

theorem plan_length (n w d : Nat) : (plan n w d).length = need n w d := by simp [plan]

theorem plan_covers (n w d : Nat) (hd : 0 < d) (hn : d ≤ n) (hw : d ≤ w) :
    Fits n w (plan n w d) ∧ Covers n d (plan n w d) := by
  have hs : 0 < stride w d := by unfold stride; omega
  have he : need n w d = (n-d) / stride w d + 1 := ite_eq_right (by omega)
  constructor
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range, he] at hj
    have hu := Nat.le_trans (Nat.mul_le_mul_right (stride w d) (Nat.le_of_lt_succ hj))
      (Nat.div_mul_le_self (n-d) (stride w d))
    simp only [window]
    omega
  · intro p b hb hb' hp
    let i := min p (n-d)
    let s := stride w d
    have hi : i ≤ n-d := Nat.min_le_right _ _
    have hlo := Nat.div_mul_le_self i s
    have hhi : i < (i/s+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul] at hhi
    refine ⟨window n w d (i/s), List.mem_map.mpr ⟨i/s, List.mem_range.mpr ?_, rfl⟩, ?_, ?_⟩
    · rw [he]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hi)
    · exact Nat.le_trans hlo (Nat.min_le_left _ _)
    · simp only [window]
      unfold i s stride at *
      omega

/-- Clipping the last END, instead of shifting a full-width window left, saves all slack. -/
theorem plan_cost (n w d : Nat) (hd : 0 < d) (hn : d ≤ n) (hw : d ≤ w) :
    cost (plan n w d) = n-d+1 + need n w d * (d-1) := by
  let s := stride w d
  let k := (n-d)/s
  have hs : 0 < s := by unfold s stride; omega
  have he : need n w d = k + 1 := ite_eq_right (by omega)
  have bound : k*s ≤ n-d := Nat.div_mul_le_self _ _
  have top : n-d < (k+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at top
  have eq : w = s + (d-1) := by unfold s stride; omega
  have full : (List.range k).map (Window.len ∘ window n w d) =
      (List.range k).map (fun _ => w) := by
    apply List.map_congr_left
    intro i hi
    have hu := Nat.mul_le_mul_right s (List.mem_range.mp hi)
    rw [Nat.succ_mul] at hu
    change min w (n-i*s) = w
    omega
  have last : (window n w d k).len = n-k*s := by
    change min w (n-k*s) = _
    omega
  have mul : k*w = k*s + k*(d-1) := by rw [eq, Nat.mul_add]
  unfold cost plan
  rw [he, List.range_succ, List.map_append, List.map_append, List.sum_append,
      List.map_map, full, List.map_const', List.sum_replicate_nat, List.length_range]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, last, Nat.succ_mul]
  omega

theorem joint_optimum (n w d special : Nat) (ws : List Window) (hd : 0 < d) (hn : d ≤ n)
    (hf : Fits n w ws) (hc : Covers n d ws) :
    (plan n w d).length ≤ ws.length ∧
    cost (plan n w d) + (plan n w d).length * special ≤ cost ws + ws.length * special := by
  obtain ⟨hw, hl, ht⟩ := plan_lower n w d ws hd hn hf hc
  rw [plan_length, plan_cost n w d hd hn hw]
  exact ⟨hl, Nat.add_le_add ht (Nat.mul_le_mul_right special hl)⟩

def allocate (n w l budget reserved : Nat) : Option (List Window) :=
  let d := min l n
  if d ≤ w ∧ reserved + need n w d ≤ budget then some (plan n w d) else none

def Feasible (n w l budget reserved : Nat) : Prop :=
  ∃ ws, Fits n w ws ∧ Covers n l ws ∧ reserved + ws.length ≤ budget

theorem allocation_spec (n w l budget reserved : Nat) (ws : List Window) (hl : 0 < l)
    (ha : allocate n w l budget reserved = some ws) :
    Fits n w ws ∧ Covers n l ws ∧ reserved + ws.length ≤ budget ∧
      ws.length = need n w (min l n) := by
  unfold allocate at ha
  dsimp only at ha
  split at ha
  · rename_i ok
    cases ha
    rw [plan_length]
    refine ⟨?_, ?_, ok.2, rfl⟩
    · by_cases e : n = 0
      · subst n
        simp [Fits, plan, need]
      · exact (plan_covers n w (min l n) (by omega) (by omega) ok.1).1
    · intro p b hb hbl hp
      exact (plan_covers n w (min l n) (by omega) (by omega) ok.1).2 p b hb (by omega) hp
  · contradiction

/-- Rejecting for insufficient width or slots is necessary for every sound planner. -/
theorem allocate_iff (n w l budget reserved : Nat) (hl : 0 < l) :
    (allocate n w l budget reserved).isSome = true ↔ Feasible n w l budget reserved := by
  constructor
  · intro h
    cases he : allocate n w l budget reserved with
    | none => simp [he] at h
    | some ws =>
      obtain ⟨a,b,c,_⟩ := allocation_spec n w l budget reserved ws hl he
      exact ⟨ws,a,b,c⟩
  · rintro ⟨ws,hf,hc,hb⟩
    by_cases e : n = 0
    · subst n
      have h : reserved ≤ budget := by omega
      simp [allocate, need, h]
    have hc' : Covers n (min l n) ws :=
      fun p b h h' => hc p b h (by omega)
    obtain ⟨hw,hm,_⟩ := plan_lower n w (min l n) ws (by omega) (by omega) hf hc'
    have h : reserved + need n w (min l n) ≤ budget := by omega
    simp [allocate, hw, h]

/-- The encoder contract here is one unit per folded token plus a fixed overhead. -/
theorem bounded_folded_scan_complete {Raw Token : Type} (fold : Raw → List Token) (raw : Raw)
    (width limit special l budget reserved : Nat) (hl : 0 < l) (ws : List Window)
    (ha : allocate (fold raw).length (min width (limit-special)) l budget reserved = some ws) :
    reserved + ws.length ≤ budget ∧
    (∀ x ∈ ws, x.len ≤ width ∧ x.len + special ≤ limit ∧
      (((fold raw).drop x.start).take x.len).length = x.len) ∧
    Covers (fold raw).length l ws := by
  obtain ⟨hf,hc,hb,_⟩ := allocation_spec _ _ _ _ _ _ hl ha
  refine ⟨hb, ?_, hc⟩
  intro x hx
  obtain ⟨hp,hw,hn⟩ := hf x hx
  rw [List.length_take, List.length_drop]
  omega

theorem planner_witness :
    allocate 17 7 4 6 2 = some [⟨0,7⟩,⟨4,7⟩,⟨8,7⟩,⟨12,5⟩] ∧
    cost (plan 17 7 4) = 26 ∧ allocate 19 7 4 6 2 = some (plan 19 7 4) ∧
    allocate 2 2 4 3 2 = some [⟨0,2⟩] ∧ allocate 0 0 4 2 2 = some [] := by decide

theorem planner_obstructions :
    ¬ Feasible 20 7 4 6 2 ∧ ¬ Feasible 17 7 4 5 2 ∧ ¬ Feasible 17 3 4 100 2 ∧
    ¬ Covers 17 4 [⟨0,7⟩,⟨5,7⟩,⟨9,7⟩,⟨12,5⟩] := by
  rw [← allocate_iff _ _ _ _ _ (by decide), ← allocate_iff _ _ _ _ _ (by decide),
      ← allocate_iff _ _ _ _ _ (by decide)]
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h
  have gap := h 4 4 (by decide) (by decide) (by decide)
  simp at gap

end V6M24

#print axioms V6M24.debit_exact
#print axioms V6M24.hot_step
#print axioms V6M24.sorted_keys
#print axioms V6M24.ordered_filter
#print axioms V6M24.sweep_rows
#print axioms V6M24.hot_eq_cold
#print axioms V6M24.cold_iff
#print axioms V6M24.bytes_iff
#print axioms V6M24.step_valid
#print axioms V6M24.trace_valid
#print axioms V6M24.trace_live
#print axioms V6M24.emit_sound
#print axioms V6M24.old_slot_step
#print axioms V6M24.old_slot_trace
#print axioms V6M24.publish_iff
#print axioms V6M24.published_hot_eq_cold
#print axioms V6M24.published_live_bytes_confluent
#print axioms V6M24.demo_orders
#print axioms V6M24.survivor_publication_witness
#print axioms V6M24.peer_countermodel
#print axioms V6M24.aba_replay_witness
#print axioms V6M24.cache_and_role_countermodels
#print axioms V6M24.accounting
#print axioms V6M24.start_count
#print axioms V6M24.plan_lower
#print axioms V6M24.plan_length
#print axioms V6M24.plan_covers
#print axioms V6M24.plan_cost
#print axioms V6M24.joint_optimum
#print axioms V6M24.allocation_spec
#print axioms V6M24.allocate_iff
#print axioms V6M24.bounded_folded_scan_complete
#print axioms V6M24.planner_witness
#print axioms V6M24.planner_obstructions
