import Init

/- V4-M42. All times are slots. Epochs in the proof are unbounded ghost
   ordinals. The final comparator sees only a finite residue. -/
namespace M42

/-- The checker must admit every equal pair and reject every different pair
    separated by at most b commits. All ancillary inputs can be identical. -/
def Resolves (b n : Nat) (tag : Nat → Nat) (gate : Nat → Nat → Bool) : Prop :=
  (∀ e, tag e < n) ∧
  ∀ i j, i ≤ j → j ≤ i + b → (gate (tag i) (tag j) = true ↔ i = j)

theorem no_alias {i j b n : Nat} (lo : i ≤ j) (hi : j ≤ i + b)
    (space : b < n) (eq : i % n = j % n) : i = j := by
  have hr := Nat.mod_lt i (show 0 < n by omega)
  have hh : (i % n + (j-i)) % n = i % n := by
    rw [Nat.mod_add_mod, Nat.add_sub_of_le lo, ← eq]
  by_cases small : i % n + (j-i) < n
  · rw [Nat.mod_eq_of_lt small] at hh
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt small),
        Nat.mod_eq_of_lt (by omega)] at hh
    omega

theorem tag_minimax (b n : Nat) :
    (∃ tag gate, Resolves b n tag gate) ↔ b < n := by
  constructor
  · rintro ⟨tag,gate,fit,exactly⟩
    have distinct : ((List.range (b+1)).map tag).Nodup := by
      apply List.pairwise_map.mpr
      apply List.pairwise_lt_range.imp_of_mem
      intro i j _ hj lt alias
      have yes := (exactly i i (by omega) (by omega)).mpr rfl
      have jlim := List.mem_range.mp hj
      have no := (exactly i j (by omega) (by omega)).mp
      rw [← alias] at no
      exact (Nat.ne_of_lt lt) (no yes)
    have sub : (List.range (b+1)).map tag ⊆ List.range n := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact List.mem_range.mpr (fit i)
    change b+1 ≤ n
    simpa using distinct.length_le_of_subset sub
  · intro space
    refine ⟨fun i => i % n, fun a b => decide (a = b),
      fun i => Nat.mod_lt i (by omega), ?_⟩
    intro i j lo hi
    simp only [decide_eq_true_eq]
    exact ⟨no_alias lo hi space, fun h => by rw [h]⟩

/-- Fixed tape, permanent identities. A short public slot may be reused.
    The tape order is the canonical order, independent of worker scheduling. -/
abbrev Row := Nat × Int
def keep (dead : List Nat) (xs : List Row) :=
  xs.filter (fun a => decide (a.1 ∉ dead))
def erase (k : Nat) (xs : List Row) := keep [k] xs
def score (xs : List Row) := (xs.map Prod.snd).sum

theorem hot_cold (k : Nat) (dead : List Nat) (xs : List Row) :
    erase k (keep dead xs) = keep (k :: dead) xs := by
  simp [erase, keep, List.filter_filter]

theorem hot_subtract (k : Nat) (xs : List Row) :
    score xs - score (xs.filter fun a => decide (a.1 = k)) = score (erase k xs) := by
  induction xs with
  | nil => simp [score, erase, keep]
  | cons a xs ih =>
    by_cases h : a.1 = k <;>
      simp [score, erase, keep, h] at ih ⊢ <;> omega

inductive Tree where
  | shard (rows : List Row)
  | join (a b : Tree)

def rows : Tree → List Row
  | .shard xs => xs
  | .join a b => rows a ++ rows b
def reduce : Tree → Int
  | .shard xs => score xs
  | .join a b => reduce a + reduce b

theorem shard_exact (tree : Tree) (xs : List Row) (owns : (rows tree).Perm xs) :
    reduce tree = score xs := by
  have flat : reduce tree = score (rows tree) := by
    clear owns
    induction tree with
    | shard xs => rfl
    | join a b ia ib => simp [reduce, rows, ia, ib, score, List.sum_append]
  rw [flat]
  generalize rows tree = ys at owns ⊢
  induction owns with
  | nil => rfl
  | cons x _ ih => simp [score] at ih ⊢; omega
  | swap x y l => simp [score]; omega
  | trans _ _ a b => exact a.trans b

/-- Every partial with at most 65535 signed-magnitude 15-bit leaves fits i32. -/
theorem partial_width (xs : List Row)
    (small : ∀ x ∈ xs, x.2.natAbs ≤ 32767) (size : xs.length ≤ 65535) :
    (score xs).natAbs ≤ 2147385345 := by
  have bound : (score xs).natAbs ≤ xs.length * 32767 := by
    clear size
    induction xs with
    | nil => simp [score]
    | cons x xs ih =>
      have a := small x (by simp)
      have b := ih (fun y hy => small y (by simp [hy]))
      have c := Int.natAbs_add_le x.2 (score xs)
      change (x.2 + score xs).natAbs ≤ (xs.length + 1) * 32767
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans c (by rw [Nat.add_comm (xs.length * 32767)]; exact Nat.add_le_add a b)
  exact Nat.le_trans bound (Nat.mul_le_mul_right 32767 size)

/-- Half-unit quantization, nearest with even ties, then saturation. -/
def halfEven (z : Int) := z / 2 + (if z % 4 = 3 then 1 else 0)
def drive (z : Int) := max (-3) (min 3 (halfEven z))

theorem half_even_exact (z : Int) :
    (2 * halfEven z - z).natAbs ≤ 1 ∧
    (z % 2 = 1 → halfEven z % 2 = 0) := by
  unfold halfEven
  split <;> omega

/-- Wire sign bit plus 15 magnitude bits, big endian. Both ingress zero
    codes have the same value. There is just one emitted zero. -/
def decode16 (hi lo : Nat) : Int :=
  let m : Int := ↑((hi % 128) * 256 + lo)
  if hi < 128 then m else -m
def pack16 (z : Int) : Nat × Nat :=
  (z.natAbs / 256 + (if z < 0 then 128 else 0), z.natAbs % 256)

theorem wire_roundtrip (z : Int) (fit : z.natAbs ≤ 32767) :
    (pack16 z).1 < 256 ∧ (pack16 z).2 < 256 ∧
    decode16 (pack16 z).1 (pack16 z).2 = z := by
  simp only [decode16, pack16]
  split <;> split <;> omega

theorem zero_canonical : decode16 128 0 = decode16 0 0 ∧
    pack16 (decode16 128 0) = (0,0) := by decide

/-- Position and speed are signed. Each driven slot changes speed by at
    most four. Braking removes one unit of speed before moving. -/
structure Plant where
  x : Int
  v : Int
  deriving DecidableEq

def move (p : Plant) (v : Int) : Plant := ⟨p.x + v, v⟩
def push (p : Plant) (a : Int) := move p (p.v + a)
def slow (v : Int) := if 0 ≤ v then max 0 (v-1) else min 0 (v+1)
def brake (p : Plant) := move p (slow p.v)
def stop : Nat → Nat
  | 0 => 0
  | v+1 => v + stop v
def need : Nat → Nat → Nat
  | 0, v => stop v
  | r+1, v => v + 4 + need r (v + 4)
def cost (p : Plant) (r : Nat) := p.x.natAbs + need r p.v.natAbs

theorem stop_mono {v w : Nat} (h : v ≤ w) : stop v ≤ stop w := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [stop]; omega

theorem speed_mono (r : Nat) {v w : Nat} (h : v ≤ w) :
    need r v ≤ need r w := by
  induction r generalizing v w with
  | zero => exact stop_mono h
  | succ r ih =>
    simp only [need]
    exact Nat.add_le_add (by omega) (ih (by omega))

theorem time_mono {r s : Nat} (h : r ≤ s) (v : Nat) :
    need r v ≤ need s v := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step s h ih =>
    rw [need]
    have a := speed_mono s (show v ≤ v + 4 by omega)
    omega

theorem brake_cost (p : Plant) : cost (brake p) 0 ≤ cost p 0 := by
  have mag : (slow p.v).natAbs = p.v.natAbs - 1 := by
    unfold slow
    split <;> omega
  have a := Int.natAbs_add_le p.x (slow p.v)
  simp only [cost, brake, move, need, mag]
  rw [mag] at a
  cases hv : p.v.natAbs with
  | zero => rw [hv] at a; simp only [Nat.zero_sub, stop]; omega
  | succ v => rw [hv] at a; simp only [Nat.add_sub_cancel, stop]; omega

theorem drive_cost (p : Plant) (a : Int) (r : Nat) (ok : a.natAbs ≤ 4) :
    cost (push p a) r ≤ cost p (r+1) := by
  have x := Int.natAbs_add_le p.x (p.v + a)
  have v := Int.natAbs_add_le p.v a
  have s := speed_mono r (show (p.v + a).natAbs ≤ p.v.natAbs + 4 by omega)
  simp only [cost, push, move, need]
  omega

/-- An arbitrary sequence of bounded accelerations, then arbitrary braking
    duration. This includes all prefixes of the worst-case open-loop tail. -/
def brakes : Nat → Plant → Plant
  | 0, p => p
  | n+1, p => brakes n (brake p)
def trip : List Int → Plant → Plant
  | [], p => p
  | a::xs, p => trip xs (push p a)

theorem tail_bound (p : Plant) (xs : List Int) (n : Nat)
    (ok : ∀ a ∈ xs, a.natAbs ≤ 4) :
    (brakes n (trip xs p)).x.natAbs ≤ cost p xs.length := by
  induction xs generalizing p with
  | nil =>
    change (brakes n p).x.natAbs ≤ cost p 0
    induction n generalizing p with
    | zero => simp [brakes, cost]
    | succ n ih => exact Nat.le_trans (ih (brake p)) (brake_cost p)
  | cons a xs ih =>
    exact Nat.le_trans (ih (push p a) (fun b hb => ok b (by simp [hb])))
      (drive_cost p a xs.length (ok a (by simp)))

theorem brake_attains (x v : Nat) :
    brakes v ⟨x,v⟩ = ⟨↑(x + stop v),0⟩ := by
  induction v generalizing x with
  | zero => simp [brakes, stop]
  | succ v ih =>
    have step : brake ⟨x,↑(v+1)⟩ = ⟨↑(x+v),v⟩ := by
      simp [brake, move, slow]; omega
    rw [brakes, step, ih, stop, Nat.add_assoc]

theorem tail_attains (r x v : Nat) :
    brakes (v + 4*r) (trip (List.replicate r 4) ⟨x,v⟩) =
      ⟨↑(x + need r v),0⟩ := by
  induction r generalizing x v with
  | zero => simpa [trip, need] using brake_attains x v
  | succ r ih =>
    have step : push ⟨x,v⟩ 4 = ⟨↑(x+(v+4)),↑(v+4)⟩ := by
      simp [push, move]
    rw [List.replicate_succ, trip, step, show v + 4*(r+1) = v+4+4*r by omega,
        ih, need, Nat.add_assoc]

/-- Exact for a magnitude box, up to r driven slots, then resident brake. -/
theorem tube_minimax (X V r wall : Nat) :
    (∀ (p : Plant) (xs : List Int) (n : Nat),
      p.x.natAbs ≤ X → p.v.natAbs ≤ V → xs.length ≤ r →
      (∀ a ∈ xs, a.natAbs ≤ 4) →
      (brakes n (trip xs p)).x.natAbs ≤ wall) ↔ X + need r V ≤ wall := by
  constructor
  · intro safe
    have hit := safe ⟨X,V⟩ (List.replicate r 4) (V + 4*r)
      (by simp) (by simp) (by simp) (by intro a ha; simp at ha; omega)
    rw [tail_attains] at hit
    exact hit
  · intro bound p xs n hx hv hr ok
    have a := tail_bound p xs n ok
    have b := speed_mono xs.length hv
    have c := time_mono hr V
    unfold cost at a
    omega

/-- Immutable semantic contents. The device sees the sealed command, born
    time, code and tag. Epoch and raw rows are specification witnesses. -/
structure Ticket where
  born : Nat
  epoch : Nat
  code : Nat
  tape : List Row

structure Held where
  req : Ticket
  expiry : Nat

structure Trace where
  horizon : Nat
  kill : Nat
  tags : Nat
  rate : Nat
  wall : Nat
  dead : Nat → List Nat
  code : Nat → Nat
  edge : Nat → Nat
  view : Nat → Nat
  plant : Nat → Plant
  reg : Nat → Held
  ready : Nat → Bool
  incoming : Nat → Ticket
  noise : Nat → Int

def value (tr : Trace) (a : Ticket) : Int :=
  drive (score (keep (tr.dead a.epoch) a.tape))

def IndependentOf (tr : Trace) (a : Ticket) (k : Nat) : Prop :=
  ∀ ys, erase k ys = erase k a.tape →
    value tr {a with tape := ys} = value tr a

theorem erased_irrelevant (tr : Trace) (a : Ticket) (k : Nat)
    (gone : k ∈ tr.dead a.epoch) : IndependentOf tr a k := by
  have factor (xs : List Row) :
      keep (tr.dead a.epoch) (erase k xs) = keep (tr.dead a.epoch) xs := by
    unfold erase keep
    rw [List.filter_filter]
    apply List.filter_congr
    intro r _
    by_cases h : r.1 = k
    · simp [h, gone]
    · simp [h]
  intro ys same
  have eq := congrArg (keep (tr.dead a.epoch)) same
  rw [factor, factor] at eq
  simp only [value, eq]

def expires (tr : Trace) (a : Ticket) := a.born + tr.horizon

/-- Final linearization point. A missing completion never mints a lease. -/
def admit (tr : Trace) (t : Nat) : Bool :=
  let a := tr.incoming t
  decide (tr.ready t = true ∧ a.born ≤ t ∧ t < expires tr a ∧
    a.code = tr.code (tr.view t) ∧ a.epoch % tr.tags = tr.view t % tr.tags ∧
    cost (tr.plant t) (expires tr a - t) ≤ tr.wall)

def Latched (tr : Trace) (a : Ticket) (t : Nat) :=
  a = tr.incoming t ∧ admit tr t = true

def clip (tr : Trace) (t start : Nat) (h : Held) : Held :=
  if start < tr.edge (t+1) then {h with expiry := min h.expiry (t + tr.kill)} else h

/-- edge t is before the slot, view t is the atomic gate, edge (t+1)
    includes cuts that won just after the gate but before this slot moves. -/
def output (tr : Trace) (t : Nat) : Held :=
  if admit tr t then
    clip tr t (tr.view t) ⟨tr.incoming t, expires tr (tr.incoming t)⟩
  else clip tr t (tr.edge t) (tr.reg t)

def advance (tr : Trace) (t : Nat) (h : Held) : Plant :=
  if t < h.expiry then push (tr.plant t) (value tr h.req + tr.noise t)
  else brake (tr.plant t)

structure ValidDeviceTrace (tr : Trace) : Prop where
  space : tr.rate * tr.horizon < tr.tags
  order : ∀ t, tr.edge t ≤ tr.view t ∧ tr.view t ≤ tr.edge (t+1)
  pace : ∀ t, tr.edge (t+1) ≤ tr.edge t + tr.rate
  permanent : ∀ i j, i ≤ j → ∀ k ∈ tr.dead i, k ∈ tr.dead j
  sample : ∀ t, tr.ready t = true →
    tr.edge (tr.incoming t).born ≤ (tr.incoming t).epoch ∧
    (tr.incoming t).epoch ≤ tr.view t ∧
    (tr.incoming t).epoch ≤ tr.edge ((tr.incoming t).born + 1) ∧
    (tr.incoming t).code = tr.code (tr.incoming t).epoch
  start : cost (tr.plant 0) 0 ≤ tr.wall
  empty : (tr.reg 0).expiry = 0 ∧ (tr.reg 0).req.born = 0
  dist : ∀ t, (tr.noise t).natAbs ≤ 1
  store : ∀ t, tr.reg (t+1) = output tr t
  step : ∀ t, tr.plant (t+1) = advance tr t (output tr t)

def CommittedCut (tr : Trace) (k t : Nat) : Prop :=
  k ∉ tr.dead (tr.edge t) ∧ k ∈ tr.dead (tr.edge (t+1))

def WithinTube (tr : Trace) (t : Nat) :=
  (tr.plant t).x.natAbs + stop (tr.plant t).v.natAbs ≤ tr.wall

variable {tr : Trace} {t s k : Nat} {a : Ticket}

theorem span (h : ValidDeviceTrace tr) {i j : Nat} (le : i ≤ j) :
    tr.edge i ≤ tr.edge j ∧ tr.edge j ≤ tr.edge i + tr.rate * (j-i) := by
  induction le with
  | refl => simp
  | @step j prev ih =>
    have o := h.order j
    have p := h.pace j
    have ij : i ≤ j := prev
    rw [Nat.succ_eq_add_one, show j+1 - i = j-i+1 by omega, Nat.mul_add, Nat.mul_one]
    omega

theorem stamp_exact (h : ValidDeviceTrace tr) (lat : Latched tr a s) :
    a.epoch = tr.view s := by
  obtain ⟨rfl,ok⟩ := lat
  simp only [admit, decide_eq_true_eq] at ok
  unfold expires at ok
  obtain ⟨lower,upper,_⟩ := h.sample s ok.1
  have b := (span h (show (tr.incoming s).born ≤ s+1 by omega)).2
  have window := Nat.mul_le_mul_left tr.rate
    (show s+1-(tr.incoming s).born ≤ tr.horizon by omega)
  have o := h.order s
  exact no_alias upper (by omega) h.space ok.2.2.2.2.1

theorem clip_facts (tr : Trace) (t start : Nat) (u : Held) :
    (clip tr t start u).req = u.req ∧ (clip tr t start u).expiry ≤ u.expiry ∧
    (start < tr.edge (t+1) → (clip tr t start u).expiry ≤ t + tr.kill) := by
  unfold clip
  split
  · exact ⟨rfl, Nat.min_le_left _ _, fun _ => Nat.min_le_right _ _⟩
  · exact ⟨rfl, Nat.le_refl _, by omega⟩

theorem output_cost (tr : Trace) (t : Nat)
    (old : cost (tr.plant t) ((tr.reg t).expiry - t) ≤ tr.wall) :
    cost (tr.plant t) ((output tr t).expiry - t) ≤ tr.wall := by
  unfold output
  split
  · rename_i yes
    simp only [admit, decide_eq_true_eq] at yes
    have le := (clip_facts tr t (tr.view t)
      ⟨tr.incoming t, expires tr (tr.incoming t)⟩).2.1
    exact Nat.le_trans (Nat.add_le_add_left
      (time_mono (Nat.sub_le_sub_right le t) _) _) yes.2.2.2.2.2
  · have le := (clip_facts tr t (tr.edge t) (tr.reg t)).2.1
    exact Nat.le_trans (Nat.add_le_add_left
      (time_mono (Nat.sub_le_sub_right le t) _) _) old

theorem invariant (h : ValidDeviceTrace tr) (s : Nat) :
    cost (tr.plant s) ((tr.reg s).expiry - s) ≤ tr.wall := by
  induction s with
  | zero => rw [h.empty.1]; exact h.start
  | succ t ih =>
    have good := output_cost tr t ih
    rw [h.store, h.step]
    unfold advance
    split
    · rename_i live
      have d := h.dist t
      have ok : (value tr (output tr t).req + tr.noise t).natAbs ≤ 4 := by
        unfold value drive
        omega
      rw [show (output tr t).expiry - t =
          (output tr t).expiry - (t+1) + 1 by omega] at good
      exact Nat.le_trans (drive_cost _ _ _ ok) good
    · rename_i off
      rw [show (output tr t).expiry - (t+1) = 0 by omega]
      rw [show (output tr t).expiry - t = 0 by omega] at good
      exact Nat.le_trans (brake_cost _) good

theorem within (h : ValidDeviceTrace tr) (s : Nat) : WithinTube tr s := by
  exact Nat.le_trans (Nat.add_le_add_left (time_mono (Nat.zero_le _) _) _)
    (invariant h s)

theorem latch_after_cut (h : ValidDeviceTrace tr) (c : CommittedCut tr k t)
    (lat : Latched tr a s) (lt : t < s) : IndependentOf tr a k ∧ WithinTube tr s := by
  have le := (span h (show t+1 ≤ s from lt)).1
  have o := h.order s
  have eq := stamp_exact h lat
  exact ⟨erased_irrelevant tr a k
    (h.permanent _ _ (by omega) k c.2), within h s⟩

theorem lease_origin (h : ValidDeviceTrace tr) (t : Nat) :
    (output tr t).req.born ≤ t ∧
    (output tr t).expiry ≤ expires tr (output tr t).req := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    unfold output
    split
    · rename_i yes
      simp only [admit, decide_eq_true_eq] at yes
      have f := clip_facts tr t (tr.view t) ⟨tr.incoming t, expires tr (tr.incoming t)⟩
      rw [f.1]
      exact ⟨yes.2.1, f.2.1⟩
    · have f := clip_facts tr t (tr.edge t) (tr.reg t)
      rw [f.1]
      refine ⟨?_, Nat.le_trans f.2.1 ?_⟩
      · cases t with
        | zero => exact Nat.le_of_eq h.empty.2
        | succ j => rw [h.store]; exact Nat.le_succ_of_le (ih j (by omega)).1
      · cases t with
        | zero => rw [h.empty.1]; exact Nat.zero_le _
        | succ j => rw [h.store]; exact (ih j (by omega)).2

/-- Every driven slot is inside the original sample lease, even on replay. -/
theorem no_overhold (h : ValidDeviceTrace tr) (t : Nat) (on : t < (output tr t).expiry) :
    (output tr t).req.born ≤ t ∧ t < (output tr t).req.born + tr.horizon :=
  ⟨(lease_origin h t).1, Nat.lt_of_lt_of_le on (lease_origin h t).2⟩

theorem current_or_carried (h : ValidDeviceTrace tr) (t : Nat) :
    ((output tr t).req.epoch = tr.view t ∧
      (tr.view t < tr.edge (t+1) → (output tr t).expiry ≤ t + tr.kill)) ∨
    ((output tr t).req = (tr.reg t).req ∧ (output tr t).expiry ≤ (tr.reg t).expiry ∧
      (tr.edge t < tr.edge (t+1) → (output tr t).expiry ≤ t + tr.kill)) := by
  unfold output
  split
  · rename_i ok
    have f := clip_facts tr t (tr.view t) ⟨tr.incoming t, expires tr (tr.incoming t)⟩
    rw [f.1]
    exact Or.inl ⟨stamp_exact h ⟨rfl,ok⟩, f.2.2⟩
  · exact Or.inr (clip_facts _ _ _ _)

/-- Covers a cut in the same tick as a latch. Repeated cuts never restart
    the kill timer. Staleness here is the absence of the key's tombstone. -/
theorem withdrawal (h : ValidDeviceTrace tr) (c : CommittedCut tr k t)
    (le : t ≤ s) (old : k ∉ tr.dead (output tr s).req.epoch) :
    (output tr s).req.born ≤ t ∧
    (output tr s).expiry ≤ min (expires tr (output tr s).req) (t + tr.kill) := by
  have changed : tr.edge t < tr.edge (t+1) := by
    apply Nat.lt_of_not_ge
    intro bad
    exact c.1 (h.permanent _ _ (by omega) k c.2)
  induction le with
  | refl =>
    have origin := lease_origin h t
    refine ⟨origin.1, Nat.le_min.mpr ⟨origin.2, ?_⟩⟩
    rcases current_or_carried h t with ⟨e,cap⟩ | ⟨_,_,cap⟩
    · apply cap
      apply Nat.lt_of_not_ge
      intro bad
      exact old (h.permanent _ _ (by omega) k c.2)
    · exact cap changed
  | @step s le ih =>
    rcases current_or_carried h (s+1) with ⟨e,_⟩ | ⟨same,shorter,_⟩
    · have spanLe := (span h (show t+1 ≤ s+1 from Nat.succ_le_succ le)).1
      have ord := h.order (s+1)
      rw [Nat.succ_eq_add_one] at old
      exact False.elim (old (h.permanent _ _ (by omega) k c.2))
    · rw [h.store] at same shorter
      rw [Nat.succ_eq_add_one, same] at old ⊢
      exact ⟨(ih old).1, Nat.le_trans shorter (ih old).2⟩

theorem retired_drive_window (h : ValidDeviceTrace tr) (c : CommittedCut tr k t)
    (le : t ≤ s) (old : k ∉ tr.dead (output tr s).req.epoch)
    (on : s < (output tr s).expiry) :
    s - t < min tr.kill (tr.horizon - (t - (output tr s).req.born)) := by
  have w := withdrawal h c le old
  unfold expires at w
  omega

theorem same_old (h : ValidDeviceTrace tr) (c : CommittedCut tr k t)
    (le : t ≤ s) (old : k ∉ tr.dead (output tr s).req.epoch) :
    (output tr s).req = (output tr t).req ∧ (output tr s).expiry ≤ (output tr t).expiry := by
  induction le with
  | refl => exact ⟨rfl,Nat.le_refl _⟩
  | @step j le ih =>
    rcases current_or_carried h (j+1) with ⟨e,_⟩ | ⟨same,shorter,_⟩
    · have spanLe := (span h (show t+1 ≤ j+1 from Nat.succ_le_succ le)).1
      have ord := h.order (j+1)
      rw [Nat.succ_eq_add_one] at old
      exact False.elim (old (h.permanent _ _ (by omega) k c.2))
    · rw [h.store] at same shorter
      rw [Nat.succ_eq_add_one, same] at old ⊢
      exact ⟨(ih old).1, Nat.le_trans shorter (ih old).2⟩

def relative (x : Int) (p : Plant) : Plant := ⟨p.x - x, p.v⟩

theorem one_relative (p : Plant) (x : Int) (a : Int) (r : Nat)
    (ok : a.natAbs ≤ 4) :
    cost (relative x (push p a)) r ≤ cost (relative x p) (r+1) := by
  have eq : relative x (push p a) = push (relative x p) a := by
    simp [relative, push, move]; omega
  rw [eq]
  exact drive_cost _ _ _ ok

theorem brake_relative (p : Plant) (x : Int) (r : Nat) :
    cost (relative x (brake p)) (r-1) ≤ cost (relative x p) r := by
  cases r with
  | zero =>
    have eq : relative x (brake p) = brake (relative x p) := by
      simp [relative, brake, move]; omega
    rw [eq]
    exact brake_cost _
  | succ r =>
    have eq : brake p = push p (slow p.v - p.v) := by
      simp only [brake, push, move, Plant.mk.injEq]; omega
    rw [eq]
    apply one_relative
    unfold slow
    split <;> omega

/-- Stop at any prefix before independent powered motion resumes.
    The difference is measured from the actual cut position. -/
theorem post_cut_motion (h : ValidDeviceTrace tr) (c : CommittedCut tr k t)
    (le : t ≤ s)
    (quiet : ∀ j, t ≤ j → j < s → j < (output tr j).expiry →
      k ∉ tr.dead (output tr j).req.epoch) :
    ((tr.plant s).x - (tr.plant t).x).natAbs + stop (tr.plant s).v.natAbs ≤
      need (min tr.kill (tr.horizon - (t - (output tr t).req.born))) (tr.plant t).v.natAbs := by
  let R := min tr.kill (tr.horizon - (t - (output tr t).req.born))
  have aux : cost (relative (tr.plant t).x (tr.plant s)) (R - (s-t)) ≤
      need R (tr.plant t).v.natAbs := by
    induction le with
    | refl => simp [cost, relative]
    | @step j le ih =>
      have prev := ih (fun i lo hi => quiet i lo (by omega))
      have tj : t ≤ j := le
      rw [Nat.succ_eq_add_one, h.step]
      unfold advance
      split
      · rename_i on
        have old := quiet j tj (by omega) on
        have live := retired_drive_window h c tj old on
        rw [(same_old h c tj old).1] at live
        have room : j - t < R := live
        have d := h.dist j
        have ok : (value tr (output tr j).req + tr.noise j).natAbs ≤ 4 := by
          unfold value drive
          omega
        rw [show R-(j-t) = R-(j+1-t)+1 by omega] at prev
        exact Nat.le_trans (one_relative _ _ _ _ ok) prev
      · rw [show R-(j+1-t) = R-(j-t)-1 by omega]
        exact Nat.le_trans (brake_relative _ _ _) prev
  exact Nat.le_trans (Nat.add_le_add_left (time_mono (Nat.zero_le _) _) _) aux

/-- Real progress and a tight cut, followed by a successful survivor latch. -/
def oldTicket : Ticket := ⟨0,0,9,[(7,6),(8,0)]⟩
def newTicket : Ticket := ⟨10,1,9,[(7,6),(8,0)]⟩
def path : Nat → Plant
  | 0 => ⟨0,0⟩
  | 1 => ⟨4,4⟩
  | 2 => ⟨12,8⟩
  | 3 => ⟨19,7⟩
  | 4 => ⟨25,6⟩
  | 5 => ⟨30,5⟩
  | 6 => ⟨34,4⟩
  | 7 => ⟨37,3⟩
  | 8 => ⟨39,2⟩
  | 9 => ⟨40,1⟩
  | _+10 => ⟨40,0⟩

def demo : Trace where
  horizon := 3
  kill := 2
  tags := 4
  rate := 1
  wall := 130
  dead e := if e = 0 then [] else [7]
  code _ := 9
  edge t := if t = 0 then 0 else 1
  view t := if t = 0 then 0 else 1
  plant := path
  reg t := if t = 0 then ⟨oldTicket,0⟩ else
    if t ≤ 10 then ⟨oldTicket,2⟩ else ⟨newTicket,13⟩
  incoming t := if t = 0 then oldTicket else newTicket
  ready t := decide (t = 0 ∨ t = 10)
  noise t := if t < 2 then 1 else 0

theorem demo_valid : ValidDeviceTrace demo := by
  constructor
  · decide
  · intro t; simp [demo]; split <;> decide
  · intro t; simp [demo]
  · intro i j le k mem
    simp only [demo] at mem ⊢
    split at mem
    · simp at mem
    · simpa [show j ≠ 0 by omega] using mem
  · intro t ready
    simp [demo] at ready
    rcases ready with rfl | rfl <;> decide
  · decide
  · decide
  · intro t; simp only [demo]; split <;> decide
  · intro t
    have eq : t = 0 ∨ (0 < t ∧ t < 10) ∨ t = 10 ∨ 10 < t := by omega
    rcases eq with rfl | ⟨lo,hi⟩ | rfl | lo
    · rfl
    · simp [demo, output, clip, admit, show t ≠ 0 by omega, show t ≠ 10 by omega,
          show t ≤ 10 by omega, show t+1 ≤ 10 by omega]
    · rfl
    · simp [demo, output, clip, admit, show t ≠ 0 by omega, show t ≠ 10 by omega,
          show ¬ t ≤ 10 by omega, show ¬ t+1 ≤ 10 by omega]
  · intro t
    rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;> try rfl
    simp [demo, advance, output, clip, admit, path, brake, move, push, slow, value,
      drive, halfEven, keep, score, newTicket]
    split <;> rfl

theorem sharp_run :
    ValidDeviceTrace demo ∧ CommittedCut demo 7 0 ∧
    Latched demo oldTicket 0 ∧ Latched demo newTicket 10 ∧
    value demo oldTicket = 3 ∧ value demo newTicket = 0 ∧
    (output demo 1).expiry = 2 ∧ (output demo 2).expiry = 2 ∧
    (demo.plant 10).x.natAbs = need 2 0 ∧ need 2 0 = 40 := by
  exact ⟨demo_valid, by unfold CommittedCut; decide, ⟨rfl,by decide⟩, ⟨rfl,by decide⟩,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms no_alias
#print axioms tag_minimax
#print axioms hot_cold
#print axioms hot_subtract
#print axioms shard_exact
#print axioms partial_width
#print axioms half_even_exact
#print axioms wire_roundtrip
#print axioms zero_canonical
#print axioms stop_mono
#print axioms speed_mono
#print axioms time_mono
#print axioms brake_cost
#print axioms drive_cost
#print axioms tail_bound
#print axioms brake_attains
#print axioms tail_attains
#print axioms tube_minimax
#print axioms erased_irrelevant
#print axioms span
#print axioms stamp_exact
#print axioms clip_facts
#print axioms output_cost
#print axioms invariant
#print axioms within
#print axioms latch_after_cut
#print axioms lease_origin
#print axioms no_overhold
#print axioms current_or_carried
#print axioms withdrawal
#print axioms retired_drive_window
#print axioms same_old
#print axioms one_relative
#print axioms brake_relative
#print axioms post_cut_motion
#print axioms demo_valid
#print axioms sharp_run

end M42
