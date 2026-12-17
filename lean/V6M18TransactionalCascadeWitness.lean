import Init

/-! V6-M18. A transaction over finite, level-scheduled integer waves.
    Semantic equality uses all rows. The transport code can even be constant.
    A revision indexes a single immutable image, including its invalidated KV.
    The executable seam checks dimensions, slot uniqueness and wire bounds. -/
set_option autoImplicit false
namespace Jubilee.V6.M18

abbrev Vec := List Int

structure Rule where
  slot : Nat
  level : Nat
  deps : List Nat
  axes : List Nat
  center : Vec
  radiusSq : Nat
  delta : Vec
  deriving DecidableEq

structure Job where
  rev : Nat
  model : Nat
  hook : Nat
  policy : Nat
  session : Nat
  plan : Nat
  cache : Nat
  dead : List Nat
  seed : Vec
  hops : Nat
  bank : List Rule
  deriving DecidableEq

-- Make short journals kernel-reducible without unfolding well-founded recursion.
def ordered : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | [a,b] => if a ≤ b then [a,b] else [b,a]
  | ids => ids.mergeSort (fun a b => decide (a ≤ b))

theorem ordered_spec (ids : List Nat) :
    ordered ids = ids.mergeSort (fun a b => decide (a ≤ b)) := by
  match ids with
  | [] => simp [ordered]
  | [_] => exact (List.mergeSort_singleton _).symm
  | [a,b] => simp [ordered, List.mergeSort_pair]
  | _ :: _ :: _ :: _ => rfl

theorem ordered_perm {xs ys : List Nat} (p : xs.Perm ys) : ordered xs = ordered ys := by
  rw [ordered_spec, ordered_spec]
  have pw (l : List Nat) : (l.mergeSort (fun a b => decide (a ≤ b))).Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (by simp; omega) (by simp; omega) l
  exact List.Perm.eq_of_pairwise (by simp; intros; omega) (pw xs) (pw ys)
    ((List.mergeSort_perm xs _).trans (p.trans (List.mergeSort_perm ys _).symm))

def enroll (j : Job) (catalog : Nat → Rule) (ids : List Nat) : Job :=
  { j with bank := (ordered ids).map catalog }

def alive (ds : List Nat) (r : Rule) : Bool :=
  !(r.slot :: r.deps).any (fun i => decide (i ∈ ds))

/-- The sorted tombstone journal keeps multiplicity, including repeated requests. -/
def retire (j : Job) (ds : List Nat) : Job :=
  let dead := ordered (j.dead ++ ds)
  { j with rev := j.rev+1, policy := j.policy+1, plan := j.plan+1,
           cache := j.cache+1, dead := dead, bank := j.bank.filter (alive dead) }

theorem survivor_iff (j : Job) (ds : List Nat) (r : Rule) :
    r ∈ (retire j ds).bank ↔
      r ∈ j.bank ∧ ∀ i ∈ r.slot :: r.deps, i ∉ j.dead ∧ i ∉ ds := by
  simp only [retire, List.mem_filter, alive, Bool.not_eq_true', Bool.eq_false_iff,
    ordered_spec, List.mem_mergeSort, List.mem_append]
  simp [not_or]

structure Row where
  rule : Rule
  reads : Vec
  energy : Nat
  fired : Bool
  deriving DecidableEq

def observe (r : Rule) (x : Vec) : Vec := r.axes.map fun i => x[i]?.getD 0

def score (r : Rule) (u : Vec) : Row :=
  let e := (List.zipWith (fun a b => (a-b).natAbs ^ 2) u r.center).sum
  ⟨r, u, e, decide (e ≤ r.radiusSq)⟩

def wave (j : Job) (t : Nat) := j.bank.filter fun r => decide (r.level = t)
def fresh (x : Vec) (r : Rule) := score r (observe r x)

structure Frame where
  seq : Nat
  tag : Nat
  arg0 : Nat
  arg1 : Nat
  rows : List Row
  post : Vec
  deriving DecidableEq

/-- A local, domain-separated tag, with the exact rows retained beside the wire. -/
def pack (t : Nat) (x : Vec) (rs : List Row) : Frame :=
  ⟨t+1, 13, t, rs.length, rs, rs.foldl
    (fun v a => if a.fired then List.zipWith (· + ·) v a.rule.delta else v) x⟩

abbrev Trail := List Frame × Vec

def next (j : Job) (t : Nat) (x : Vec) : Frame :=
  pack t x ((wave j t).map (fresh x))

def derive (j : Job) (t : Nat) (x : Vec) : Nat → Trail
  | 0 => ([], x)
  | n+1 =>
    let f := next j t x
    let rest := derive j (t+1) f.post n
    (f :: rest.1, rest.2)

def cold (j : Job) := derive j 0 j.seed j.hops

theorem derive_length (j : Job) (t : Nat) (x : Vec) (n : Nat) :
    (derive j t x n).1.length = n := by
  induction n generalizing t x with
  | zero => rfl
  | succ n ih => simp [derive, ih]

/-- Consume untrusted frames, advancing by the supplied post only after validation. -/
def replay (j : Job) (t : Nat) (x : Vec) : List Frame → Option Vec
  | [] => some x
  | f :: fs =>
    if f = next j t x then replay j (t+1) f.post fs else none

theorem replay_append (j : Job) (t : Nat) (x : Vec) (a b : List Frame) :
    replay j t x (a ++ b) =
      (replay j t x a).bind (fun u => replay j (t+a.length) u b) := by
  induction a generalizing t x with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.cons_append, replay, List.length_cons]
    split
    · rw [ih, show t+1+fs.length = t+(fs.length+1) by omega]
    · rfl

theorem replay_graph (j : Job) (t : Nat) (x z : Vec) (fs : List Frame) :
    replay j t x fs = some z ↔ (fs,z) = derive j t x fs.length := by
  induction fs generalizing t x with
  | nil => simp [replay, derive, eq_comm]
  | cons f fs ih =>
    by_cases e : f = next j t x
    · subst f
      simp [replay, ih, derive, Prod.ext_iff]
    · simp [replay, e, derive]

/-- Every splice has a unique validated checkpoint, even inside a silent run. -/
theorem splice_iff (j : Job) (t : Nat) (x z : Vec) (a b : List Frame) :
    replay j t x (a ++ b) = some z ↔
      (a = (derive j t x a.length).1 ∧
       replay j (t+a.length) (derive j t x a.length).2 b = some z) := by
  rw [replay_append]
  cases h : replay j t x a with
  | none =>
    have ne : a ≠ (derive j t x a.length).1 := by
      intro e
      have ok := (replay_graph j t x (derive j t x a.length).2 a).mpr
        (Prod.ext e rfl)
      rw [h] at ok
      contradiction
    simp [ne]
  | some u =>
    have eq := (replay_graph j t x u a).mp h
    rw [← eq]
    simp

structure Image where
  job : Job
  trail : Trail
  kv : Option Vec
  deriving DecidableEq

def rebuilt (j : Job) : Image := ⟨j, cold j, none⟩

def semantic (j : Job) (w : Image) : Bool :=
  decide (w.job = j ∧ w.kv = none ∧ w.trail.1.length = j.hops ∧
          replay j 0 j.seed w.trail.1 = some w.trail.2)

theorem semantic_iff (j : Job) (w : Image) : semantic j w = true ↔ w = rebuilt j := by
  rcases w with ⟨k, ⟨fs,z⟩, kv⟩
  simp only [semantic, decide_eq_true_eq, replay_graph]
  constructor
  · rintro ⟨rfl, rfl, len, eq⟩
    rw [len] at eq
    rw [eq]
    rfl
  · intro h
    simp only [rebuilt, Image.mk.injEq] at h
    obtain ⟨rfl, eq, rfl⟩ := h
    have len : fs.length = k.hops := by
      change (fs,z).1.length = _
      rw [eq, cold, derive_length]
    exact ⟨rfl, rfl, len, by rw [len]; exact eq⟩

theorem exec_witness_deterministic (j : Job) (v w : Image)
    (hv : semantic j v = true) (hw : semantic j w = true) :
    v = w ∧ ∀ code : Image → Nat, code v = code w := by
  have e := ((semantic_iff j v).mp hv).trans ((semantic_iff j w).mp hw).symm
  exact ⟨e, fun code => congrArg code e⟩

theorem enrollment_and_delete_perm (j : Job) (catalog : Nat → Rule)
    {ids more ds es : List Nat} (p : ids.Perm more) (q : ds.Perm es) :
    rebuilt (retire (enroll j catalog ids) ds) =
      rebuilt (retire (enroll j catalog more) es) := by
  simp only [enroll, retire, ordered_perm p, ordered_perm (q.append_left j.dead)]

/-! A plan claims exactly which retained slots to reuse from a pinned prefix.
    All other slots, including previous misses, are evaluated anew. -/
abbrev Cells := List Row

def archive (s : Image) (cut : Nat) : Cells :=
  (s.trail.1.take cut).flatMap Frame.rows

def Sound (cs : Cells) : Prop := ∀ a ∈ cs, a = score a.rule a.reads

theorem derive_sound (j : Job) (t : Nat) (x : Vec) (n : Nat) :
    ∀ f ∈ (derive j t x n).1, Sound f.rows := by
  induction n generalizing t x with
  | zero => simp [derive]
  | succ n ih =>
    intro f hf
    rcases List.mem_cons.mp hf with e | h
    · subst f
      intro a ha
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
      rfl
    · exact ih _ _ f h

theorem archive_sound {s : Image} (h : s.trail = cold s.job) (cut : Nat) :
    Sound (archive s cut) := by
  intro a ha
  unfold archive at ha
  rw [h] at ha
  obtain ⟨f, hf, hr⟩ := List.mem_flatMap.mp ha
  exact derive_sound s.job 0 s.job.seed s.job.hops f (List.mem_of_mem_take hf) a hr

def lookup (cs : Cells) (r : Rule) := cs.find? fun a => decide (a.rule = r)

def usable (cs : Cells) (x : Vec) (r : Rule) : Bool :=
  decide ((lookup cs r).map Row.reads = some (observe r x))

theorem usable_iff (cs : Cells) (x : Vec) (r : Rule) :
    usable cs x r = true ↔
      ∃ a, lookup cs r = some a ∧ a.rule = r ∧ a.reads = observe r x := by
  unfold usable
  cases h : lookup cs r with
  | none => simp
  | some a =>
    have hh := List.find?_some (p := fun b : Row => decide (b.rule = r)) h
    have e : a.rule = r := of_decide_eq_true hh
    simp [e]

def covered (cs : Cells) (mask : List Nat) (x : Vec) (rs : List Rule) : Bool :=
  rs.all fun r => if r.slot ∈ mask then usable cs x r else true

def fetch (cs : Cells) (mask : List Nat) (x : Vec) (r : Rule) : Row :=
  if r.slot ∈ mask then (lookup cs r).getD (fresh x r) else fresh x r

theorem cached_rows_exact {cs : Cells} (good : Sound cs) (mask : List Nat)
    (x : Vec) (rs : List Rule) (ok : covered cs mask x rs = true) :
    rs.map (fetch cs mask x) = rs.map (fresh x) := by
  apply List.map_congr_left
  intro r hr
  unfold fetch
  split
  next hit =>
    have u := List.all_eq_true.mp ok r hr
    simp only [hit, ite_true] at u
    obtain ⟨a, found, er, eu⟩ := (usable_iff cs x r).mp u
    rw [found]
    change a = fresh x r
    exact (good a (List.mem_of_find?_eq_some found)).trans (by rw [er, eu]; rfl)
  next => rfl

def hot (j : Job) (cs : Cells) (mask : List Nat) (t : Nat) (x : Vec) :
    Nat → Option Trail
  | 0 => some ([], x)
  | n+1 =>
    if covered cs mask x (wave j t) then
      let f := pack t x ((wave j t).map (fetch cs mask x))
      (hot j cs mask (t+1) f.post n).map (fun z => (f :: z.1, z.2))
    else none

/-- A spec on the independent cold trajectory, with no reference to hot output. -/
def fits (j : Job) (cs : Cells) (mask : List Nat) (t : Nat) (x : Vec) : Nat → Bool
  | 0 => true
  | n+1 => covered cs mask x (wave j t) &&
      fits j cs mask (t+1) (next j t x).post n

theorem hot_dichotomy (j : Job) {cs : Cells} (good : Sound cs) (mask : List Nat)
    (t : Nat) (x : Vec) (n : Nat) :
    hot j cs mask t x n = if fits j cs mask t x n then some (derive j t x n) else none := by
  induction n generalizing t x with
  | zero => rfl
  | succ n ih =>
    simp only [hot, fits]
    by_cases h : covered cs mask x (wave j t) = true
    · rw [ite_eq_left h, cached_rows_exact good mask x _ h, ih]
      simp only [h, Bool.true_and, next, derive]
      split <;> rfl
    · simp [h]

structure Plan where
  pin : Job
  target : Job
  cut : Nat
  reuse : List Nat
  deriving DecidableEq

def guardPlan (s : Image) (ds : List Nat) (p : Plan) : Bool :=
  decide (p.pin = s.job ∧ p.target = retire s.job ds ∧ p.cut ≤ s.job.hops ∧
    ∀ i ∈ p.reuse, ∃ r ∈ p.target.bank, r.slot = i ∧ r.level < p.cut)

def stage (s : Image) (ds : List Nat) (p : Plan) : Option Image :=
  if guardPlan s ds p then
    (hot p.target (archive s p.cut) p.reuse 0 p.target.seed p.target.hops).map
      fun tr => ⟨p.target, tr, none⟩
  else none

def validPlan (s : Image) (ds : List Nat) (p : Plan) : Bool :=
  guardPlan s ds p && fits p.target (archive s p.cut) p.reuse 0 p.target.seed p.target.hops

theorem stage_iff {s : Image} (hs : s.trail = cold s.job) (ds : List Nat)
    (p : Plan) (v : Image) :
    stage s ds p = some v ↔ validPlan s ds p = true ∧ v = rebuilt (retire s.job ds) := by
  unfold stage validPlan
  by_cases h : guardPlan s ds p = true
  · have e := (of_decide_eq_true h).2.1
    rw [ite_eq_left h, hot_dichotomy _ (archive_sound hs p.cut)]
    simp only [h, Bool.true_and]
    split
    next hit =>
      rw [hit, e]
      simp only [Option.map_some, Option.some.injEq, true_and, rebuilt, cold]
      exact eq_comm
    next miss => simp [miss]
  · simp [h]

theorem stale_diamond_rejected (s : Image) (ds : List Nat) (p : Plan)
    (bad : p.pin ≠ s.job ∨ p.target ≠ retire s.job ds ∨ s.job.hops < p.cut) :
    stage s ds p = none := by
  have no : guardPlan s ds p ≠ true := by
    intro h
    obtain ⟨a,b,c,_⟩ := of_decide_eq_true h
    rcases bad with h | h | h
    · exact h a
    · exact h b
    · omega
  simp [stage, no]

theorem stale_reads_rejected {s : Image} (hs : s.trail = cold s.job)
    (ds : List Nat) (p : Plan)
    (bad : fits p.target (archive s p.cut) p.reuse 0 p.target.seed p.target.hops = false) :
    stage s ds p = none := by
  cases e : stage s ds p with
  | none => rfl
  | some v =>
    have h := ((stage_iff hs ds p v).mp e).1
    simp [validPlan, bad] at h

def recompute (j : Job) (ds : List Nat) : Plan := ⟨j, retire j ds, 0, []⟩

theorem recompute_available {s : Image} (hs : s.trail = cold s.job) (ds : List Nat) :
    stage s ds (recompute s.job ds) = some (rebuilt (retire s.job ds)) := by
  have allFresh (j : Job) (cs : Cells) (t : Nat) (x : Vec) (n : Nat) :
      fits j cs [] t x n = true := by
    induction n generalizing t x with
    | zero => rfl
    | succ n ih => simp [fits, ih, covered, List.all_eq_true]
  rw [stage_iff hs]
  simp [validPlan, guardPlan, recompute, allFresh]

/-! A single compare-and-swap at the observable boundary. The request, current
    image and expected anchor come from the authority, never the staged writer.
    A Nat can encode the transport tuple. No injectivity hypothesis is needed. -/
abbrev Seal := Image → Nat

def commit (code : Seal) (now : Image) (pin : Job) (ds : List Nat)
    (v : Image) (anchor : Nat) : Option Image :=
  if pin = now.job ∧ semantic (retire now.job ds) v = true ∧ code v = anchor
  then some v else none

theorem commit_iff (code : Seal) (now : Image) (pin : Job) (ds : List Nat)
    (v : Image) (anchor : Nat) (out : Image) :
    commit code now pin ds v anchor = some out ↔
    pin = now.job ∧ v = rebuilt (retire now.job ds) ∧ code v = anchor ∧ out = v := by
  unfold commit
  split
  next h =>
    obtain ⟨e,f,g⟩ := h
    simp [e, (semantic_iff _ _).mp f, ← g, eq_comm]
  next h =>
    simp only [semantic_iff] at h
    constructor
    · intro impossible; contradiction
    · exact fun ⟨a,b,c,_⟩ => False.elim (h ⟨a,b,c⟩)

def publish (code : Seal) (now base : Image) (ds : List Nat)
    (p : Plan) (anchor : Nat) : Option Image :=
  (stage base ds p).bind fun v => commit code now base.job ds v anchor

/-- Safety even for corrupt source cells, with no trusted cache premise. -/
theorem published_repair_refines_cold {code : Seal} {now base : Image} {ds : List Nat}
    {p : Plan} {anchor : Nat} {out : Image}
    (h : publish code now base ds p anchor = some out) :
    base.job = now.job ∧ out = rebuilt (retire now.job ds) ∧ code out = anchor ∧
    out.job.rev = now.job.rev + 1 ∧ out.kv = none := by
  unfold publish at h
  cases e : stage base ds p with
  | none => simp [e] at h
  | some v =>
    rw [e] at h
    obtain ⟨pin,hv,ha,rfl⟩ := (commit_iff code now base.job ds v anchor out).mp h
    exact ⟨pin,hv,ha,by rw [hv]; rfl,by rw [hv]; rfl⟩

/-- The precise success region for a previously certified base. -/
theorem publish_iff (code : Seal) (now base : Image) (ds : List Nat)
    (p : Plan) (anchor : Nat) (out : Image) (hs : base.trail = cold base.job) :
    publish code now base ds p anchor = some out ↔
    validPlan base ds p = true ∧ base.job = now.job ∧
    out = rebuilt (retire now.job ds) ∧ code out = anchor := by
  constructor
  · intro h
    obtain ⟨a,b,c,_⟩ := published_repair_refines_cold h
    refine ⟨?_,a,b,c⟩
    unfold publish at h
    cases e : stage base ds p with
    | none => simp [e] at h
    | some v => exact ((stage_iff hs ds p v).mp e).1
  · rintro ⟨ok,pin,eq,tip⟩
    have e := (stage_iff hs ds p out).mpr ⟨ok,by rw [pin]; exact eq⟩
    unfold publish
    rw [e]
    exact (commit_iff _ _ _ _ out _ out).mpr ⟨pin,eq,tip,rfl⟩

theorem same_pin_loses {code : Seal} {now base : Image} {ds : List Nat}
    {p : Plan} {anchor : Nat} {out : Image}
    (win : publish code now base ds p anchor = some out) (es : List Nat)
    (q : Plan) (tip : Nat) : publish code out base es q tip = none := by
  obtain ⟨e,_,_,r,_⟩ := published_repair_refines_cold win
  cases h : publish code out base es q tip with
  | none => rfl
  | some v =>
    have ne := (published_repair_refines_cold h).1
    rw [ne] at e
    rw [e] at r
    omega

structure Attempt where
  base : Image
  ds : List Nat
  plan : Plan
  anchor : Nat

def swap (code : Seal) (now : Image) (a : Attempt) : Image :=
  (publish code now a.base a.ds a.plan a.anchor).getD now

theorem atomic_observation (code : Seal) (now : Image) (a : Attempt) :
    swap code now a = now ∨ swap code now a = rebuilt (retire now.job a.ds) := by
  unfold swap
  cases h : publish code now a.base a.ds a.plan a.anchor with
  | none => exact Or.inl rfl
  | some v => exact Or.inr (published_repair_refines_cold h).2.1

/-- The ideal history rebuilds after precisely the accepted requests. -/
def accepted (code : Seal) (now : Image) : List Attempt → List (List Nat)
  | [] => []
  | a :: tail =>
    match publish code now a.base a.ds a.plan a.anchor with
    | none => accepted code now tail
    | some v => a.ds :: accepted code v tail

theorem serial_refinement (code : Seal) (j : Job) (as : List Attempt) :
    as.foldl (swap code) (rebuilt j) =
      rebuilt ((accepted code (rebuilt j) as).foldl retire j) := by
  induction as generalizing j with
  | nil => rfl
  | cons a tail ih =>
    rw [List.foldl_cons, swap, accepted]
    cases h : publish code (rebuilt j) a.base a.ds a.plan a.anchor with
    | none => exact ih j
    | some v =>
      have e : v = rebuilt (retire j a.ds) := (published_repair_refines_cold h).2.1
      subst v
      exact ih (retire j a.ds)

theorem no_resurrection (j : Job) (history : List (List Nat)) (r : Rule)
    (h : r ∈ (history.foldl retire j).bank) :
    r ∈ j.bank ∧ ∀ ds ∈ history, ∀ i ∈ r.slot :: r.deps, i ∉ ds := by
  induction history generalizing j with
  | nil => exact ⟨h, by simp⟩
  | cons ds tail ih =>
    obtain ⟨first, rest⟩ := ih (retire j ds) h
    obtain ⟨orig, ok⟩ := (survivor_iff j ds r).mp first
    refine ⟨orig, ?_⟩
    intro es he i hi
    rcases List.mem_cons.mp he with e | e
    · subst es
      exact (ok i hi).2
    · exact rest es e i hi

/-! Concrete four-hop witnesses. Removing 1 also retires policy sibling 6.
    Wave 2 contains competing signed deposits and retained independent slot 4. -/
def bank : List Rule :=
  [⟨0,0,[], [0],   [2],   1,[0,2,0]⟩,
   ⟨1,1,[], [1],   [2],   0,[0,0,3]⟩,
   ⟨2,2,[], [1,2], [2,3], 1,[5,0,0]⟩,
   ⟨3,2,[], [1,2], [2,0], 1,[-2,0,0]⟩,
   ⟨4,2,[], [1],   [2],   0,[0,-1,0]⟩,
   ⟨5,3,[], [0],   [-1],  0,[0,0,4]⟩,
   ⟨6,1,[1],[0],   [1],   0,[0,0,1]⟩]

def origin : Job := ⟨7,42,3,9,11,2,6,[],[1,0,0],4,bank⟩
def baseImage := rebuilt origin
def target := retire origin [1]
def fixedImage := rebuilt target
def reusePlan : Plan := ⟨origin,target,3,[0,4]⟩
def weak : Seal := fun _ => 0
def partialTrace := fixedImage.trail.1.take 2
def remaining := fixedImage.trail.1.drop 2

theorem witness_splice :
    replay target 0 target.seed partialTrace = some [1,2,0] ∧
    replay target 2 [1,2,0] remaining = some [-1,1,4] ∧
    replay target 2 [1,2,4] remaining = none ∧
    semantic target fixedImage = true := by decide

theorem witness_publication :
    baseImage.trail.2 = [6,1,4] ∧ fixedImage.trail.2 = [-1,1,4] ∧
    target.bank.map Rule.slot = [0,2,3,4,5] ∧
    fixedImage.trail.1.map Frame.arg1 = [1,0,3,1] ∧
    validPlan baseImage [1] reusePlan = true ∧
    publish weak baseImage baseImage [1] reusePlan 0 = some fixedImage := by decide

/-- Reusing an old miss blindly loses the newly enabled branch and its child. -/
def blind (cs : Cells) (mask : List Nat) (j : Job) (t : Nat) (x : Vec) : Nat → Vec
  | 0 => x
  | n+1 => blind cs mask j (t+1) (pack t x ((wave j t).map (fetch cs mask x))).post n

def stale : Plan := { reusePlan with reuse := [0,3,4] }

theorem counter_stale_miss :
    guardPlan baseImage [1] stale = true ∧
    stage baseImage [1] stale = none ∧
    blind (archive baseImage 3) stale.reuse target 0 target.seed 4 = [1,1,0] ∧
    (cold target).2 ≠ [1,1,0] ∧
    stage baseImage [1] { reusePlan with cut := 2 } = none ∧
    stage baseImage [1,4] reusePlan = none := by decide

/-- Deleting the negative row and correcting its count leaves every post intact. -/
def omitMiss (f : Frame) : Frame :=
  let kept := f.rows.filter Row.fired
  { f with arg1 := kept.length, rows := kept }

def forged : Image :=
  ⟨target, (fixedImage.trail.1.map omitMiss, fixedImage.trail.2), none⟩

theorem counter_final_and_seal :
    forged.trail.1.map Frame.post = fixedImage.trail.1.map Frame.post ∧
    forged.trail.2 = fixedImage.trail.2 ∧ weak forged = weak fixedImage ∧
    commit weak baseImage origin [1] forged 0 = none ∧
    commit weak baseImage origin [1] fixedImage 1 = none ∧
    semantic target { fixedImage with trail := (partialTrace, [1,2,0]) } = false ∧
    semantic target { fixedImage with kv := some [9] } = false := by decide

def corrupt (f : Frame) : Frame :=
  { f with rows := f.rows.map fun a => if a.rule.slot = 4 then
      { a with fired := false } else a }
def poison : Image :=
  ⟨origin, (baseImage.trail.1.map corrupt, baseImage.trail.2), none⟩

theorem counter_untrusted_archive :
    validPlan poison [1] reusePlan = true ∧
    (stage poison [1] reusePlan).map (fun v => v.trail.2) = some [-1,2,4] ∧
    publish weak baseImage poison [1] reusePlan 0 = none := by decide

def rival := rebuilt (retire origin [4])
def torn : Image := { baseImage with job := target }
def aba := rebuilt { origin with rev := 8 }

theorem counter_race_and_tear :
    publish weak rival baseImage [1] reusePlan 0 = none ∧
    4 ∈ fixedImage.job.bank.map Rule.slot ∧ 4 ∉ (retire rival.job [1]).bank.map Rule.slot ∧
    aba.trail = baseImage.trail ∧ publish weak aba baseImage [1] reusePlan 0 = none ∧
    torn ≠ baseImage ∧ torn ≠ fixedImage ∧ semantic target torn = false := by decide

def first : Attempt := ⟨baseImage,[1],reusePlan,0⟩
def race : Attempt := ⟨baseImage,[4],recompute origin [4],0⟩
def retry : Attempt := ⟨fixedImage,[4],recompute target [4],0⟩

theorem witness_serial_retry :
    accepted weak baseImage [first,race,retry] = [[1],[4]] ∧
    ([first,race,retry].foldl (swap weak) baseImage).trail.2 = [-1,2,4] ∧
    (retire target [4]).dead = [1,4] ∧
    (retire origin [4,1]) = retire origin [1,4] := by decide

/-! Compact ExecWitness projection. The engine instantiates digest and link with
    byte functions. Keep the semantic sidecar even for a perfect chain check. -/
structure Header where
  seq : Nat
  tag : Nat
  wave : Nat
  count : Nat
  digest : Nat
  deriving DecidableEq
abbrev Digest := Job → Frame → Nat
abbrev Link := Nat → Header → Nat
abbrev Packet := List (Header × Nat) × Nat

def encode (d : Digest) (link : Link) (j : Job) (prev : Nat) : List Frame → Packet
  | [] => ([],prev)
  | f :: tail =>
    let h : Header := ⟨f.seq,f.tag,f.arg0,f.arg1,d j f⟩
    let tip := link prev h
    let rest := encode d link j tip tail
    ((h,tip) :: rest.1,rest.2)

def wire (d : Digest) (link : Link) (genesis : Nat) (v : Image) :=
  encode d link v.job genesis v.trail.1

def attest (j : Job) (d : Digest) (link : Link) (genesis : Nat)
    (v : Image) (w : Packet) (expected : Nat × Nat) : Bool :=
  semantic j v && decide (w = wire d link genesis v ∧ expected = (w.1.length,w.2))

theorem encode_length (d : Digest) (link : Link) (j : Job) (prev : Nat) (fs : List Frame) :
    (encode d link j prev fs).1.length = fs.length := by
  induction fs generalizing prev with
  | nil => rfl
  | cons f tail ih => simp [encode, ih]

theorem anchored_exec_iff (j : Job) (d : Digest) (link : Link) (g : Nat)
    (v : Image) (w : Packet) (expected : Nat × Nat) :
    attest j d link g v w expected = true ↔
      v = rebuilt j ∧ w = wire d link g (rebuilt j) ∧ expected = (j.hops,w.2) := by
  simp only [attest, Bool.and_eq_true, semantic_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hv,hw,he⟩
    subst v w
    refine ⟨rfl,rfl,?_⟩
    rw [he]
    simp only [wire, rebuilt, cold, encode_length, derive_length]
  · rintro ⟨hv,hw,he⟩
    subst v w
    refine ⟨rfl,rfl,?_⟩
    rw [he]
    simp only [wire, rebuilt, cold, encode_length, derive_length]

def flipEnergy (f : Frame) : Frame :=
  { f with rows := f.rows.map fun a => { a with energy := a.energy + 1 } }
def fakeScores : Image :=
  ⟨target, (fixedImage.trail.1.map flipEnergy, fixedImage.trail.2), none⟩
def flat : Digest := fun _ _ => 0
def chain : Link := fun n h => n + h.seq

theorem compact_collision :
    let w := wire flat chain 5 fixedImage
    w.2 = 15 ∧ wire flat chain 5 fakeScores = w ∧
    attest target flat chain 5 fixedImage w (4,15) = true ∧
    attest target flat chain 5 fakeScores w (4,15) = false ∧
    attest target flat chain 5 fixedImage w (4,14) = false := by decide

#print axioms ordered_spec
#print axioms ordered_perm
#print axioms survivor_iff
#print axioms derive_length
#print axioms replay_append
#print axioms replay_graph
#print axioms splice_iff
#print axioms semantic_iff
#print axioms exec_witness_deterministic
#print axioms enrollment_and_delete_perm
#print axioms derive_sound
#print axioms archive_sound
#print axioms usable_iff
#print axioms cached_rows_exact
#print axioms hot_dichotomy
#print axioms stage_iff
#print axioms stale_diamond_rejected
#print axioms stale_reads_rejected
#print axioms recompute_available
#print axioms commit_iff
#print axioms published_repair_refines_cold
#print axioms publish_iff
#print axioms same_pin_loses
#print axioms atomic_observation
#print axioms serial_refinement
#print axioms no_resurrection
#print axioms witness_splice
#print axioms witness_publication
#print axioms counter_stale_miss
#print axioms counter_final_and_seal
#print axioms counter_untrusted_archive
#print axioms counter_race_and_tear
#print axioms witness_serial_retry
#print axioms encode_length
#print axioms anchored_exec_iff
#print axioms compact_collision

end Jubilee.V6.M18
