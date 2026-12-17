import Init

/-! Jubilee v7, Wall 3. Exact reuse of provenance-bearing answers to typed
    relation chains. A handle names one immutable fact and has a fixed rank
    (smaller wins). The catalog includes suppressed alternatives. The base
    table, parser inputs and rank assignment are pinned across each cut. -/
set_option autoImplicit false
namespace Jubilee.V7.M18

abbrev Bank := List Nat
abbrev Key := Nat × Nat × Nat

structure World where
  key : Nat → Key
  dst : Nat → Nat
  safety : Nat → Bool
  base : Key → Option Nat

structure Query where
  scope : Nat
  start : Nat
  rels : List Nat
  deriving DecidableEq

structure Result where
  answer : Option Nat
  fired : List Nat
  blocked : Bool
  deriving DecidableEq

def pick (b : Bank) (p : Nat → Bool) := (b.filter p).min?

theorem pick_spec (b : Bank) (p : Nat → Bool) (i : Nat) :
    pick b p = some i ↔ (i ∈ b ∧ p i = true) ∧ ∀ j ∈ b, p j = true → i ≤ j := by
  simp [pick, List.min?_eq_some_iff]

/-- A surviving minimum remains minimal, even if other contenders disappear. -/
theorem pick_restrict {a b : Bank} (sub : b ⊆ a) (p : Nat → Bool)
    (keep : ∀ i, pick a p = some i → i ∈ b) : pick b p = pick a p := by
  cases h : pick a p with
  | none =>
    cases g : pick b p with
    | none => rfl
    | some j =>
      obtain ⟨⟨hj,hp⟩, _⟩ := (pick_spec ..).mp g
      have empty : a.filter p = [] := List.min?_eq_none_iff.mp h
      have mem := List.mem_filter.mpr (show j ∈ a ∧ p j = true from ⟨sub hj,hp⟩)
      simp [empty] at mem
  | some i =>
    obtain ⟨⟨_,hp⟩,least⟩ := (pick_spec ..).mp h
    exact (pick_spec ..).mpr ⟨⟨keep i h,hp⟩,fun j hj => least j (sub hj)⟩

def matchesKey (w : World) (k : Key) (i : Nat) := decide (w.key i = k)

-- Preserve the fired prefix on a later base miss. Frozen hops add no mutable handle.
def chase (w : World) (b : Bank) (scope : Nat) : List Nat → Nat → Result
  | [], x => ⟨some x, [], false⟩
  | r :: rs, x =>
    let k := (scope,x,r)
    match pick b (matchesKey w k) with
    | some i =>
      let tail := chase w b scope rs (w.dst i)
      { tail with fired := i :: tail.fired }
    | none =>
      match w.base k with
      | none => ⟨none, [], false⟩
      | some y => chase w b scope rs y

def run (w : World) (b : Bank) (q : Query) : Result :=
  match pick b w.safety with
  | some i => ⟨none,[i],true⟩
  | none => chase w b q.scope q.rels q.start

theorem chase_live (w : World) (b : Bank) (s : Nat) (rs : List Nat) (x : Nat) :
    (chase w b s rs x).fired ⊆ b := by
  induction rs generalizing x with
  | nil => simp [chase]
  | cons r rs ih =>
    simp only [chase]
    split
    · rename_i i hi
      exact List.cons_subset.mpr ⟨((pick_spec ..).mp hi).1.1, ih (w.dst i)⟩
    · split
      · exact List.nil_subset _
      · exact ih _

theorem fired_live (w : World) (b : Bank) (q : Query) :
    (run w b q).fired ⊆ b := by
  unfold run
  split
  · rename_i i hi
    exact List.cons_subset.mpr ⟨((pick_spec ..).mp hi).1.1,List.nil_subset _⟩
  · exact chase_live ..

theorem chase_restrict (w : World) {a b : Bank} (sub : b ⊆ a)
    (s : Nat) (rs : List Nat) (x : Nat) (keep : (chase w a s rs x).fired ⊆ b) :
    chase w b s rs x = chase w a s rs x := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    simp only [chase] at keep ⊢
    have eq := pick_restrict sub (matchesKey w (s,x,r)) (by
      intro i hi
      rw [hi] at keep
      exact (List.cons_subset.mp keep).1)
    rw [eq]
    cases h : pick a (matchesKey w (s,x,r)) with
    | some i =>
      rw [h] at keep
      simp only [ih (w.dst i) (List.cons_subset.mp keep).2]
    | none =>
      rw [h] at keep
      cases g : w.base (s,x,r) with
      | none => rfl
      | some y =>
        rw [g] at keep
        exact ih y keep

theorem run_restrict (w : World) {a b : Bank} (sub : b ⊆ a) (q : Query) :
    run w b q = run w a q ↔ (run w a q).fired ⊆ b := by
  constructor
  · intro h
    rw [← h]
    exact fired_live ..
  · intro keep
    unfold run at keep ⊢
    rw [pick_restrict sub w.safety (by
      intro i hi
      rw [hi] at keep
      exact (List.cons_subset.mp keep).1)]
    cases h : pick a w.safety with
    | some i => rfl
    | none =>
      rw [h] at keep
      exact chase_restrict w sub _ _ _ keep

theorem enrollment_perm (w : World) {a b : Bank} (p : a.Perm b) (q : Query) :
    run w a q = run w b q :=
  (run_restrict w (fun _ h => p.mem_iff.mp h) q).mpr
    (fun _ h => p.mem_iff.mpr (fired_live w b q h))

def excise (b cuts : Bank) := b.filter fun i => decide (i ∉ cuts)
def tainted (cuts : Bank) (r : Result) := r.fired.any fun i => decide (i ∈ cuts)

theorem survivor_iff (b cuts : Bank) (i : Nat) :
    i ∈ excise b cuts ↔ i ∈ b ∧ i ∉ cuts := by simp [excise]

theorem taint_iff (cuts : Bank) (r : Result) :
    tainted cuts r = true ↔ ∃ i ∈ r.fired, i ∈ cuts := by simp [tainted]

/-- Semantic necessity as well as sufficiency. The object includes provenance. -/
theorem taint_invalidation_exact (w : World) (b cuts : Bank) (q : Query) :
    run w (excise b cuts) q ≠ run w b q ↔ ∃ i ∈ (run w b q).fired, i ∈ cuts := by
  have sub : excise b cuts ⊆ b := fun _ h => ((survivor_iff ..).mp h).1
  rw [Ne, run_restrict w sub q]
  constructor
  · intro no
    apply Classical.byContradiction
    intro miss
    exact no (fun i hi => (survivor_iff ..).mpr
      ⟨fired_live w b q hi, fun h => miss ⟨i,hi,h⟩⟩)
  · rintro ⟨i,hi,hc⟩ keep
    exact ((survivor_iff ..).mp (keep hi)).2 hc

structure Row where
  query : Query
  data : Result
  deriving DecidableEq

abbrev Cache := List Row
def Sound (w : World) (b : Bank) (cs : Cache) :=
  ∀ e ∈ cs, e.data = run w b e.query

def fill (w : World) (b : Bank) (qs : List Query) : Cache :=
  qs.map fun q => ⟨q,run w b q⟩

def prune (cs : Cache) (cuts : Bank) : Cache :=
  cs.filter fun e => !(tainted cuts e.data)

theorem fill_sound (w : World) (b : Bank) (qs : List Query) :
    Sound w b (fill w b qs) := by
  intro e he
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem invalidated_iff {cs : Cache} {e : Row} (he : e ∈ cs) (cuts : Bank) :
    e ∉ prune cs cuts ↔ ∃ i ∈ e.data.fired, i ∈ cuts := by
  rw [← taint_iff]
  simp [prune,he]

theorem reusable_iff {w : World} {b : Bank} {cs : Cache} (ok : Sound w b cs)
    {e : Row} (he : e ∈ cs) (cuts : Bank) :
    e ∈ prune cs cuts ↔ e.data = run w (excise b cuts) e.query := by
  have eq := invalidated_iff he cuts
  rw [ok e he, ← taint_invalidation_exact] at eq
  rw [ok e he, eq_comm]
  exact Decidable.not_iff_not.mp eq

theorem prune_sound {w : World} {b : Bank} {cs : Cache} (ok : Sound w b cs) (cuts : Bank) :
    Sound w (excise b cuts) (prune cs cuts) := by
  intro e he
  exact (reusable_iff ok (List.mem_filter.mp he).1 cuts).mp he

/-- Tight upper and lower bound for unchanged row reuse, counting multiplicities.
    Any sound selection of original rows is a sublist of this particular filter. -/
theorem reuse_optimal {w : World} {b : Bank} {cs : Cache} (ok : Sound w b cs)
    (cuts : Bank) (n : Nat) :
    (∃ kept : Cache, kept.Sublist cs ∧ Sound w (excise b cuts) kept ∧ n ≤ kept.length) ↔
      n ≤ (prune cs cuts).length := by
  constructor
  · rintro ⟨kept,sub,valid,hn⟩
    have all : prune kept cuts = kept := by
      apply List.filter_eq_self.mpr
      intro e he
      exact (List.mem_filter.mp ((reusable_iff ok (sub.subset he) cuts).mpr (valid e he))).2
    have le : (prune kept cuts).length ≤ (prune cs cuts).length :=
      (sub.filter _).length_le
    rw [all] at le
    exact Nat.le_trans hn le
  · intro hn
    exact ⟨prune cs cuts,List.filter_sublist,prune_sound ok cuts,hn⟩

def serve (w : World) (b : Bank) (cs : Cache) (q : Query) : Result :=
  match cs.find? (fun e => decide (e.query = q)) with
  | some e => e.data
  | none => run w b q

theorem serve_exact {w : World} {b : Bank} {cs : Cache} (ok : Sound w b cs) (q : Query) :
    serve w b cs q = run w b q := by
  unfold serve
  split
  · rename_i e he
    have hit := List.find?_some he
    have same : e.query = q := of_decide_eq_true hit
    exact (ok e (List.mem_of_find?_eq_some he)).trans (congrArg (run w b) same)
  · rfl

theorem hot_eq_cold {w : World} {b : Bank} {cs : Cache} (ok : Sound w b cs)
    (cuts : Bank) (q : Query) :
    serve w (excise b cuts) (prune cs cuts) q = run w (excise b cuts) q :=
  serve_exact (prune_sound ok cuts) q

theorem snap_back {w : World} {a b : Bank} {i : Nat} {cs : Cache}
    (ok : Sound w (a ++ i :: b) cs) (fresh : i ∉ a ++ b) (q : Query) :
    serve w (excise (a ++ i :: b) [i]) (prune cs [i]) q = run w (a ++ b) q := by
  rw [hot_eq_cold ok]
  have no : excise (a ++ b) [i] = a ++ b := by
    apply List.filter_eq_self.mpr
    intro j hj
    have ne : j ≠ i := by intro h; subst j; exact fresh hj
    simp [ne]
  have same : excise (a ++ i :: b) [i] = excise (a ++ b) [i] := by
    simp [excise,List.filter_append]
  rw [same,no]

/-! Publication. The binding indexes one immutable environment (model, session,
    schema, policy, fact catalog and frozen base). The registry stores handles
    only. A new pin is needed for insertion or a change of environment. -/
structure Job where
  rev : Nat
  binding : Nat
  registry : Bank
  dead : Bank
  requests : List Query
  deriving DecidableEq

structure Image where
  job : Job
  cache : Cache
  kv : Option Nat
  deriving DecidableEq

abbrev Env := Nat → World
def live (j : Job) := excise j.registry j.dead
def retire (j : Job) (cuts : Bank) : Job :=
  { j with rev := j.rev + 1, dead := j.dead ++ cuts }

theorem live_retire (j : Job) (cuts : Bank) :
    live (retire j cuts) = excise (live j) cuts := by
  simp [live,retire,excise,List.filter_filter,not_or, Bool.and_comm]

theorem sticky_retirement (j : Job) (cuts replay : Bank) (i : Nat)
    (dead : i ∈ j.dead ∨ i ∈ cuts) :
    i ∉ live { retire j cuts with registry := replay } := by
  intro h
  exact ((survivor_iff ..).mp h).2 (List.mem_append.mpr dead)

def fresh (env : Env) (j : Job) : Image :=
  ⟨j,fill (env j.binding) (live j) j.requests,none⟩

def stage (env : Env) (src : Image) (cuts : Bank) : Image :=
  let j := retire src.job cuts
  let kept := prune src.cache cuts
  ⟨j,j.requests.map (fun q => ⟨q,serve (env j.binding) (live j) kept q⟩),none⟩

def Trusted (env : Env) (src : Image) :=
  Sound (env src.job.binding) (live src.job) src.cache

theorem stage_exact {env : Env} {src : Image} (ok : Trusted env src) (cuts : Bank) :
    stage env src cuts = fresh env (retire src.job cuts) := by
  have eq : ∀ q, serve (env (retire src.job cuts).binding) (live (retire src.job cuts))
      (prune src.cache cuts) q = run (env (retire src.job cuts).binding)
        (live (retire src.job cuts)) q := by
    intro q
    rw [live_retire]
    exact hot_eq_cold ok cuts q
  simp only [stage, fresh, fill, eq]

/-- Single abstract compare-and-swap with full replay validation. -/
def publish (env : Env) (now : Image) (pin : Job) (cuts : Bank) (candidate : Image) :
    Option Image :=
  if pin = now.job ∧ candidate = fresh env (retire now.job cuts) then some candidate else none

theorem publish_iff (env : Env) (now : Image) (pin : Job) (cuts : Bank)
    (candidate out : Image) :
    publish env now pin cuts candidate = some out ↔
      pin = now.job ∧ candidate = fresh env (retire now.job cuts) ∧ out = candidate := by
  unfold publish
  split <;> simp_all [eq_comm]

theorem publish_replan_eq_fresh {env : Env} {src : Image} (ok : Trusted env src)
    (now : Image) (cuts : Bank) :
    publish env now src.job cuts (stage env src cuts) =
      if src.job = now.job then some (fresh env (retire now.job cuts)) else none := by
  rw [stage_exact ok]
  by_cases h : src.job = now.job <;> simp [publish,h]

theorem atomic_observation (env : Env) (now : Image) (pin : Job) (cuts : Bank)
    (v : Image) :
    let seen := (publish env now pin cuts v).getD now
    seen = now ∨ (seen = fresh env (retire now.job cuts) ∧ seen.kv = none) := by
  unfold publish
  split
  · rename_i h
    exact Or.inr ⟨h.2,by simp [h.2,fresh]⟩
  · exact Or.inl rfl

theorem same_pin_loses {env : Env} {now v out : Image} {pin : Job} {cuts : Bank}
    (won : publish env now pin cuts v = some out) (more : Bank) (rival : Image) :
    publish env out pin more rival = none := by
  obtain ⟨rfl,h,rfl⟩ := (publish_iff ..).mp won
  have stale : now.job ≠ out.job := by
    intro eq
    have rev := congrArg Job.rev eq
    rw [h] at rev
    exact Nat.ne_of_lt (Nat.lt_succ_self _) rev
  simp [publish,stale]

/-! A finite evaluation panel. The parser returns only a start and relations
    in a scope, or abstains. Downstream error is evaluated on the oracle query
    with its frozen KB and rendering function, even when the parser failed. -/
structure Trial where
  goldPlan : Query
  parsed : Option Query
  target : Nat
  render : Option Nat → Option Nat

def predict (w : World) (b : Bank) (cs : Cache) (t : Trial) : Option Nat :=
  t.parsed.bind fun q => t.render (serve w b cs q).answer

def parseErr (t : Trial) := decide (t.parsed ≠ some t.goldPlan)
def groundErr (w : World) (b : Bank) (t : Trial) :=
  decide (t.render (run w b t.goldPlan).answer ≠ some t.target)
def endErr (w : World) (b : Bank) (cs : Cache) (t : Trial) :=
  decide (predict w b cs t ≠ some t.target)

theorem abstain_sound (w : World) (b : Bank) (cs : Cache) (t : Trial) (h : t.parsed = none) :
    predict w b cs t = none ∧ endErr w b cs t = true := by
  simp [endErr,predict,h]

theorem correct_parse_exact {w : World} {b : Bank} {cs : Cache} (ok : Sound w b cs)
    (t : Trial) (good : parseErr t = false) :
    endErr w b cs t = groundErr w b t := by
  have eq : t.parsed = some t.goldPlan := by simpa [parseErr] using good
  simp [endErr,groundErr,predict,eq,serve_exact ok]

/-- Exact partition of observed errors. A wrong parse can accidentally succeed. -/
theorem decomposition_error_partition {w : World} {b : Bank} {cs : Cache}
    (ok : Sound w b cs) (ts : List Trial) :
    ts.countP (endErr w b cs) =
      ts.countP (fun t => parseErr t && endErr w b cs t) +
      ts.countP (fun t => !parseErr t && groundErr w b t) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.countP_cons,ih]
    cases h : parseErr t with
    | true => simp only [Bool.not_true,Bool.false_and,Bool.true_and]; simp; omega
    | false =>
      rw [correct_parse_exact ok t h]
      simp
      omega

theorem decomposition_error_split {w : World} {b : Bank} {cs : Cache}
    (ok : Sound w b cs) (ts : List Trial) :
    ts.countP (endErr w b cs) ≤ ts.countP parseErr + ts.countP (groundErr w b) := by
  rw [decomposition_error_partition ok]
  apply Nat.add_le_add
  · exact List.countP_mono_left (by intro t _ h; exact (Bool.and_eq_true_iff.mp h).1)
  · exact List.countP_mono_left (by intro t _ h; exact (Bool.and_eq_true_iff.mp h).2)

/-! Blind receipt. A trusted manifest supplies labels separately from request
    tickets. Each observation carries raw bytes and per-hop attribution,
    including frozen hops. The four views are required fields, in a fixed order.
    Authentication of the collection process is external. -/
structure Ticket where
  qid : Nat
  pin : Nat
  cut : Nat
  deriving DecidableEq

structure Goal where
  ticket : Ticket
  target : Nat
  deriving DecidableEq

structure Sample where
  value : Option Nat
  hops : List (Option Nat)
  raw : List UInt8
  deriving DecidableEq

structure Quartet where
  pre : Sample
  edited : Sample
  repaired : Sample
  cold : Sample
  kvReset : Bool
  deriving DecidableEq

structure Evidence where
  ticket : Ticket
  first1 : Quartet
  first16 : Quartet
  second1 : Quartet
  second16 : Quartet
  deriving DecidableEq

def sampleOK (s : Sample) : Bool :=
  s.value.isSome && decide (s.hops.length = 3) && !s.raw.isEmpty

def checkPair (e : Evidence) : Bool :=
  let a := e.first1
  a.kvReset && sampleOK a.pre && sampleOK a.edited &&
    decide (a.edited.hops.head? = some (some e.ticket.cut)) &&
    decide (some e.ticket.cut ∉ a.cold.hops) &&
    decide (a.edited.value ≠ a.pre.value) && decide (a.edited.raw ≠ a.pre.raw) &&
    decide (a.repaired = a.cold) && decide (a.cold = a.pre) &&
    decide (e.first16 = a) && decide (e.second1 = a) && decide (e.second16 = a)

def Observed (s : Sample) : Prop :=
  (∃ y, s.value = some y) ∧ s.hops.length = 3 ∧ s.raw ≠ []

def Paired (e : Evidence) : Prop :=
  let a := e.first1
  a.kvReset = true ∧ Observed a.pre ∧ Observed a.edited ∧
    a.edited.hops.head? = some (some e.ticket.cut) ∧ some e.ticket.cut ∉ a.cold.hops ∧
    a.edited.value ≠ a.pre.value ∧ a.edited.raw ≠ a.pre.raw ∧
    a.repaired = a.cold ∧ a.cold = a.pre ∧
    e.first16 = a ∧ e.second1 = a ∧ e.second16 = a

theorem sample_iff (s : Sample) : sampleOK s = true ↔ Observed s := by
  cases h : s.value <;> simp [sampleOK,Observed,h]

theorem check_pair_iff (e : Evidence) : checkPair e = true ↔ Paired e := by
  simp only [checkPair, Paired, Bool.and_eq_true, decide_eq_true_eq, sample_iff,and_assoc]

-- Gold is consulted only after pairing, never used to construct the chase.
def hits (gs : List Goal) (rs : List Evidence) : Nat :=
  (gs.zip rs).countP fun x => decide (x.2.first1.edited.value = some x.1.target)

def accept (enrolled : List Nat) (gs : List Goal) (rs : List Evidence) : Bool :=
  !gs.isEmpty && decide ((gs.map (fun g => g.ticket.qid)).Nodup) &&
    gs.all (fun g => decide (g.ticket.qid ∉ enrolled)) &&
    decide (rs.map Evidence.ticket = gs.map Goal.ticket) &&
    rs.all checkPair && decide (9 * gs.length ≤ 10 * hits gs rs)

def CompletePairedReceipt (enrolled : List Nat) (gs : List Goal) (rs : List Evidence) :=
  gs ≠ [] ∧ (gs.map (fun g => g.ticket.qid)).Nodup ∧
  (∀ g ∈ gs, g.ticket.qid ∉ enrolled) ∧
  rs.map Evidence.ticket = gs.map Goal.ticket ∧
  (∀ e ∈ rs, Paired e) ∧ gs.length - gs.length / 10 ≤ hits gs rs

theorem threshold_exact (n h : Nat) : 9*n ≤ 10*h ↔ n - n/10 ≤ h := by omega

theorem accept_iff_complete_paired_receipt (enrolled : List Nat)
    (gs : List Goal) (rs : List Evidence) :
    accept enrolled gs rs = true ↔ CompletePairedReceipt enrolled gs rs := by
  simp [accept,CompletePairedReceipt,check_pair_iff,threshold_exact,and_assoc]

theorem paired_coverage {enrolled : List Nat} {gs : List Goal} {rs : List Evidence}
    (ok : accept enrolled gs rs = true) :
    rs.length = gs.length ∧ ∀ (i : Nat) (g : Goal), gs[i]? = some g →
      ∃ e, rs[i]? = some e ∧ e.ticket = g.ticket ∧ Paired e := by
  obtain ⟨_,_,_,align,valid,_⟩ := (accept_iff_complete_paired_receipt ..).mp ok
  refine ⟨by simpa using congrArg List.length align, ?_⟩
  intro i g hg
  have eq := congrArg (fun xs => xs[i]?) align
  simp only [List.getElem?_map,hg,Option.map_some] at eq
  cases hr : rs[i]? with
  | none => simp [hr] at eq
  | some e =>
    exact ⟨e,rfl,by simpa [hr] using eq,valid e (List.mem_of_getElem? hr)⟩

theorem missing_rejected (enrolled : List Nat) (gs : List Goal) (rs : List Evidence)
    (missing : rs.length < gs.length) : accept enrolled gs rs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact (Nat.ne_of_lt missing) (paired_coverage ok).1

/-! Executable nondegenerate cases. Handle 1 masks 10. Handle 4 is a
    different provenance for the same object. Handle 5 vetoes all answers. -/
def fixture : World where
  key i := match i with
    | 1 | 4 | 10 => (1,1,10)
    | 2 => (1,5,11)
    | 3 => (1,8,12)
    | _ => (0,0,0)
  dst i := match i with
    | 1 | 4 => 5
    | 2 => 8
    | 3 => 9
    | 10 => 2
    | _ => 0
  safety i := decide (i = 5)
  base k := match k with
    | (1,2,11) => some 3
    | (1,3,12) => some 4
    | (1,5,11) => some 6
    | (1,6,12) => some 7
    | _ => none

def chain : Query := ⟨1,1,[10,11,12]⟩
def side : Query := ⟨1,5,[11,12]⟩
def failed : Query := ⟨1,1,[10,11,77]⟩
def edits : Bank := [3,10,1,2]
def panel := [chain,side,failed]
def archive := fill fixture edits panel
def demoEnv : Env := fun _ => fixture
def srcImage : Image := ⟨⟨7,42,edits,[],panel⟩,archive,some 99⟩

theorem witness_ripple_snapback :
    run fixture edits chain = ⟨some 9,[1,2,3],false⟩ ∧
    run fixture edits failed = ⟨none,[1,2],false⟩ ∧
    prune archive [1] = [⟨side,⟨some 9,[2,3],false⟩⟩] ∧
    serve fixture (excise edits [1]) (prune archive [1]) chain = ⟨some 4,[10],false⟩ ∧
    run fixture (excise edits [2,3]) chain = ⟨some 7,[1],false⟩ := by decide

theorem witness_veto_and_retry :
    run fixture (5 :: edits) chain = ⟨none,[5],true⟩ ∧
    run fixture (excise (5 :: edits) [5]) chain = ⟨some 9,[1,2,3],false⟩ ∧
    stage demoEnv srcImage [1] = fresh demoEnv (retire srcImage.job [1]) ∧
    (stage demoEnv srcImage [1]).kv = none ∧
    publish demoEnv (stage demoEnv srcImage [2]) srcImage.job [1]
      (stage demoEnv srcImage [1]) = none := by decide

theorem counter_stale_cache :
    serve fixture (excise edits [1]) archive chain ≠ run fixture (excise edits [1]) chain ∧
    (run fixture edits chain).fired.getLast? = some 3 ∧
    (run fixture edits chain).answer ≠ (run fixture (excise edits [1]) chain).answer := by
  decide

theorem counter_answer_only :
    let b := 4 :: edits
    (run fixture b chain).answer = (run fixture (excise b [1]) chain).answer ∧
    (run fixture b chain).fired ≠ (run fixture (excise b [1]) chain).fired := by decide

theorem counter_insertion :
    (run fixture [10,2,3] chain).fired ⊆ edits ∧
    run fixture [10,2,3] chain ≠ run fixture edits chain := by
  constructor
  · exact List.cons_subset.mpr ⟨by decide,List.nil_subset _⟩
  · decide

def trials : List Trial :=
  [⟨chain,some chain,9,id⟩, ⟨chain,none,9,id⟩, ⟨chain,some chain,4,id⟩]

theorem witness_split_tight :
    trials.countP parseErr = 1 ∧ trials.countP (groundErr fixture edits) = 1 ∧
    trials.countP (endErr fixture edits archive) = 2 ∧
    predict fixture edits archive ⟨chain,some side,9,id⟩ = some 9 := by decide

def before : Sample := ⟨some 4,[some 10,none,none],[4,0]⟩
def changed : Sample := ⟨some 9,[some 1,some 2,some 3],[9,0]⟩
def paired : Quartet := ⟨before,changed,before,before,true⟩
def ticket : Ticket := ⟨70,42,1⟩
def receipt : Evidence := ⟨ticket,paired,paired,paired,paired⟩
def manifest : List Goal := [⟨ticket,9⟩]

theorem witness_complete_receipt :
    accept [10,20] manifest [receipt] = true ∧
    accept [70] manifest [receipt] = false ∧
    accept [] manifest [] = false ∧ accept [] manifest [receipt,receipt] = false := by decide

theorem counter_raw_mismatch :
    let damaged := { before with raw := [4,1] }
    let torn := { paired with repaired := damaged }
    damaged.value = before.value ∧ damaged.hops = before.hops ∧
    accept [] manifest [⟨ticket,torn,torn,torn,torn⟩] = false ∧
    accept [] manifest [{receipt with second16 := torn}] = false := by decide

end Jubilee.V7.M18

#print axioms Jubilee.V7.M18.pick_spec
#print axioms Jubilee.V7.M18.pick_restrict
#print axioms Jubilee.V7.M18.chase_live
#print axioms Jubilee.V7.M18.fired_live
#print axioms Jubilee.V7.M18.chase_restrict
#print axioms Jubilee.V7.M18.run_restrict
#print axioms Jubilee.V7.M18.enrollment_perm
#print axioms Jubilee.V7.M18.survivor_iff
#print axioms Jubilee.V7.M18.taint_iff
#print axioms Jubilee.V7.M18.taint_invalidation_exact
#print axioms Jubilee.V7.M18.fill_sound
#print axioms Jubilee.V7.M18.invalidated_iff
#print axioms Jubilee.V7.M18.reusable_iff
#print axioms Jubilee.V7.M18.prune_sound
#print axioms Jubilee.V7.M18.reuse_optimal
#print axioms Jubilee.V7.M18.serve_exact
#print axioms Jubilee.V7.M18.hot_eq_cold
#print axioms Jubilee.V7.M18.snap_back
#print axioms Jubilee.V7.M18.live_retire
#print axioms Jubilee.V7.M18.sticky_retirement
#print axioms Jubilee.V7.M18.stage_exact
#print axioms Jubilee.V7.M18.publish_iff
#print axioms Jubilee.V7.M18.publish_replan_eq_fresh
#print axioms Jubilee.V7.M18.atomic_observation
#print axioms Jubilee.V7.M18.same_pin_loses
#print axioms Jubilee.V7.M18.abstain_sound
#print axioms Jubilee.V7.M18.correct_parse_exact
#print axioms Jubilee.V7.M18.decomposition_error_partition
#print axioms Jubilee.V7.M18.decomposition_error_split
#print axioms Jubilee.V7.M18.sample_iff
#print axioms Jubilee.V7.M18.check_pair_iff
#print axioms Jubilee.V7.M18.threshold_exact
#print axioms Jubilee.V7.M18.accept_iff_complete_paired_receipt
#print axioms Jubilee.V7.M18.paired_coverage
#print axioms Jubilee.V7.M18.missing_rejected
#print axioms Jubilee.V7.M18.witness_ripple_snapback
#print axioms Jubilee.V7.M18.witness_veto_and_retry
#print axioms Jubilee.V7.M18.counter_stale_cache
#print axioms Jubilee.V7.M18.counter_answer_only
#print axioms Jubilee.V7.M18.counter_insertion
#print axioms Jubilee.V7.M18.witness_split_tight
#print axioms Jubilee.V7.M18.witness_complete_receipt
#print axioms Jubilee.V7.M18.counter_raw_mismatch
