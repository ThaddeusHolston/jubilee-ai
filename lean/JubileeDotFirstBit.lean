import Init

/- Binary path decisions. Sites 0 through n-1 store gates. Site n stores the pin.
   Colour is an adapter address, never an answer label. -/
namespace M46

structure Gate where
  live : Bool
  bias : Bool
  colour : Nat

def step (g : Gate) (v : Bool) : Bool := g.bias ^^ (g.live && v)

def solve : List Gate → Bool → Bool
  | [], p => p
  | g :: gs, p => step g (solve gs p)

def trail : List Gate → Bool → List Bool
  | [], p => [p]
  | g :: gs, p => step g (solve gs p) :: trail gs p

/-- Only adjacent constraints and the terminal pin are checked. -/
def check : List Gate → Bool → List Bool → Bool
  | [], p, [x] => x == p
  | g :: gs, p, x :: xs => (x == step g (xs.headD false)) && check gs p xs
  | _, _, _ => false

theorem trail_head (gs : List Gate) (p : Bool) :
    (trail gs p).headD false = solve gs p := by
  cases gs <;> rfl

theorem check_iff (gs : List Gate) (p : Bool) (xs : List Bool) :
    check gs p xs = true ↔ xs = trail gs p := by
  induction gs generalizing xs with
  | nil =>
    match xs with
    | [] => simp [check, trail]
    | [_] => simp [check, trail]
    | _ :: _ :: _ => simp [check, trail]
  | cons g gs ih =>
    cases xs with
    | nil => simp [check, trail]
    | cons x xs =>
      simp only [check, Bool.and_eq_true, beq_iff_eq, ih, trail, List.cons.injEq]
      constructor
      · rintro ⟨hx, rfl⟩
        rw [trail_head] at hx
        exact ⟨hx, rfl⟩
      · rintro ⟨rfl, rfl⟩
        rw [trail_head]
        exact ⟨rfl, rfl⟩

theorem verified_first (gs : List Gate) (p : Bool) (xs : List Bool)
    (ok : check gs p xs = true) : xs.headD false = solve gs p := by
  rw [(check_iff gs p xs).mp ok, trail_head]

/-- Reverse transmission of *violations*, with no target word as an input.
    The first result is the correction to the incoming word's head. -/
def revise : List Gate → Bool → List Bool → Bool × List Bool
  | [], p, z => (z.headD false ^^ p, [p])
  | g :: gs, p, z =>
    let tail := revise gs p z.tail
    let err := z.headD false ^^ step g (z.tail.headD false)
    let d := err ^^ (g.live && tail.1)
    (d, (z.headD false ^^ d) :: tail.2)

private theorem transport (g : Gate) (u v w : Bool) :
    ((u ^^ step g v) ^^ (g.live && (v ^^ w))) = (u ^^ step g w) := by
  cases g with
  | mk a b c => cases a <;> cases b <;> cases u <;> cases v <;> cases w <;> rfl

theorem revise_exact (gs : List Gate) (p : Bool) (z : List Bool) :
    revise gs p z = (z.headD false ^^ solve gs p, trail gs p) := by
  induction gs generalizing z with
  | nil => rfl
  | cons g gs ih =>
    simp only [revise, ih, transport, solve, trail]
    cases z.headD false <;> cases step g (solve gs p) <;> rfl

theorem revise_checked (gs : List Gate) (p : Bool) (z : List Bool) :
    check gs p (revise gs p z).2 = true ∧
    (revise gs p z).2.headD false = solve gs p := by
  rw [revise_exact]
  exact ⟨(check_iff _ _ _).mpr rfl, trail_head _ _⟩

/-- A fixed circuit can carry both possible terminal conditions. -/
def lanes : List Gate → Bool × Bool
  | [] => (false, true)
  | g :: gs =>
    let u := lanes gs
    (step g u.1, step g u.2)

def select (uv : Bool × Bool) (p : Bool) := ((!p && uv.1) || (p && uv.2))

theorem lanes_exact (gs : List Gate) (p : Bool) : select (lanes gs) p = solve gs p := by
  have both : lanes gs = (solve gs false, solve gs true) := by
    induction gs with
    | nil => rfl
    | cons g gs ih => simp only [lanes, ih, solve]
  rw [both]
  cases p <;> simp [select]

theorem no_strict_gain (gs : List Gate) (p : Bool) (xs : List Bool)
    (ok : check gs p xs = true) :
    xs.headD false = select (lanes gs) p ∧ xs.headD false = solve gs p := by
  rw [lanes_exact]
  exact ⟨verified_first _ _ _ ok, verified_first _ _ _ ok⟩

def sensitive : List Gate → Bool
  | [] => true
  | g :: gs => g.live && sensitive gs

/-- Exact derivative, including absorbing reset gates. -/
theorem pin_difference (gs : List Gate) (p q : Bool) :
    (solve gs p ^^ solve gs q) = (sensitive gs && (p ^^ q)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [solve, solve, sensitive]
    cases g with
    | mk a b c =>
      cases a <;> cases b <;> simp [step, ← ih]

theorem pin_iff (gs : List Gate) : solve gs false ≠ solve gs true ↔ sensitive gs = true := by
  have h := pin_difference gs false true
  cases e : solve gs false <;> cases f : solve gs true <;>
    cases k : sensitive gs <;> simp_all

def view (r : Nat) (gs : List Gate) (p : Bool) : List Gate × Option Bool :=
  (gs.take (r+1), if gs.length ≤ r then some p else none)

def localRead (v : List Gate × Option Bool) : Bool := solve v.1 (v.2.getD false)

def hit (u v : Bool) : Nat := if u = v then 1 else 0

theorem radius_pair (gs : List Gate) (r : Nat) (short : r < gs.length)
    (openPath : sensitive gs = true) (d : List Gate × Option Bool → Bool) :
    hit (d (view r gs false)) (solve gs false) +
    hit (d (view r gs true)) (solve gs true) = 1 := by
  have same : view r gs true = view r gs false := by
    simp [view, Nat.not_le.mpr short]
  rw [same]
  have opp := (pin_iff gs).mpr openPath
  cases d (view r gs false) <;> cases e : solve gs false <;>
    cases f : solve gs true <;> simp_all [hit]

theorem full_radius (gs : List Gate) (r : Nat) (enough : gs.length ≤ r) (p : Bool) :
    localRead (view r gs p) = solve gs p := by
  have h : gs.length ≤ r + 1 := by omega
  simp [view, localRead, enough, List.take_of_length_le h]

theorem radius_threshold (gs : List Gate) (r : Nat) (openPath : sensitive gs = true) :
    (∃ d : List Gate × Option Bool → Bool, ∀ p, d (view r gs p) = solve gs p) ↔
      gs.length ≤ r := by
  constructor
  · rintro ⟨d, hd⟩
    by_cases h : gs.length ≤ r
    · exact h
    have bad := radius_pair gs r (Nat.lt_of_not_le h) openPath d
    simp [hd, hit] at bad
  · intro h
    exact ⟨localRead, full_radius gs r h⟩

theorem solve_append (xs ys : List Gate) (p : Bool) :
    solve (xs ++ ys) p = solve xs (solve ys p) := by
  induction xs with
  | nil => rfl
  | cons g gs ih => simp [solve, ih]

theorem screened (gs : List Gate) (r : Nat) (p : Bool)
    (closed : sensitive (gs.take (r+1)) = false) :
    localRead (view r gs p) = solve gs p := by
  let pre := gs.take (r+1)
  have link : solve gs p = solve pre (solve (gs.drop (r+1)) p) := by
    unfold pre
    rw [← solve_append, List.take_append_drop]
  rw [link]
  have fixed : solve pre false = solve pre true := by
    by_cases h : solve pre false = solve pre true
    · exact h
    have absurd := (pin_iff pre).mp h
    rw [show sensitive pre = false from closed] at absurd
    contradiction
  change solve pre _ = solve pre _
  generalize (view r gs p).2.getD false = u
  generalize solve (gs.drop (r+1)) p = v
  cases u <;> cases v <;> simp [fixed]

/-- Exact effect of toggling a colour-indexed adapter, even on screened paths. -/
def edit (m : Nat → Bool) (g : Gate) : Gate := {g with bias := g.bias ^^ m g.colour}

def effect (m : Nat → Bool) : List Gate → Bool
  | [] => false
  | g :: gs => m g.colour ^^ (g.live && effect m gs)

theorem deletion_difference (gs : List Gate) (m : Nat → Bool) (p : Bool) :
    (solve gs p ^^ solve (gs.map (edit m)) p) = effect m gs := by
  induction gs with
  | nil => simp [solve, effect]
  | cons g gs ih =>
    rw [List.map_cons, solve, solve, effect, ← ih]
    cases g with
    | mk a b c =>
      simp only [step, edit]
      cases a <;> cases b <;> cases m c <;>
        cases solve gs p <;> cases solve (gs.map (edit m)) p <;> rfl

/- Adaptive probes. An exact transcript must read every transmitting coordinate.
   The last coordinate may be the pin. Public complement flags are free. -/
abbrev Bits := Nat → Bool

inductive Tree where
  | answer (v : Bool)
  | readAt (i : Nat) (lo hi : Tree)

def run (x : Bits) : Tree → List Nat × Bool
  | .answer v => ([], v)
  | .readAt i lo hi =>
    let t := if x i then run x hi else run x lo
    (i :: t.1, t.2)

def toggle (i : Nat) (x : Bits) : Bits := fun j => if j = i then !(x j) else x j

def parity (x : Bits) : List Nat → Bool
  | [] => false
  | i :: is => x i ^^ parity x is

theorem unseen (t : Tree) (x : Bits) (i : Nat) (h : i ∉ (run x t).1) :
    run (toggle i x) t = run x t := by
  induction t with
  | answer => rfl
  | readAt j lo hi hl hh =>
    cases e : x j <;> simp [run, e] at h
    · simp [run, toggle, Ne.symm h.1, e, show run (toggle i x) lo = _ from hl h.2]
    · simp [run, toggle, Ne.symm h.1, e, show run (toggle i x) hi = _ from hh h.2]

private theorem parity_away (ks : List Nat) (x : Bits) (i : Nat) (h : i ∉ ks) :
    parity (toggle i x) ks = parity x ks := by
  induction ks with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at h
    rw [parity, parity, ih h.2]
    simp [toggle, Ne.symm h.1]

theorem parity_flip (ks : List Nat) (nd : ks.Nodup) (x : Bits) (i : Nat) (h : i ∈ ks) :
    parity (toggle i x) ks = !(parity x ks) := by
  induction ks with
  | nil => simp at h
  | cons j js ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with eq | mem
    · subst j
      rw [parity, parity, parity_away js x i hj]
      simp only [toggle, ite_true]
      cases x i <;> cases parity x js <;> rfl
    · have ne : j ≠ i := by intro e; exact hj (e.symm ▸ mem)
      rw [parity, parity, ih ht mem]
      simp only [toggle, ite_eq_right ne]
      cases x j <;> cases parity x js <;> rfl

theorem all_probes (t : Tree) (ks : List Nat) (nd : ks.Nodup) (mask : Bool)
    (exactOnCube : ∀ x, (run x t).2 = (mask ^^ parity x ks)) (x : Bits) :
    ∀ i ∈ ks, i ∈ (run x t).1 := by
  intro i mem
  by_cases h : i ∈ (run x t).1
  · exact h
  have bad := exactOnCube (toggle i x)
  rw [unseen t x i h, exactOnCube, parity_flip ks nd x i mem] at bad
  cases mask <;> cases e : parity x ks <;> simp [e] at bad

/-- For compiled raw bits the known mask absorbs the XOR of adapter effects. -/
def path (x m : Bits) (i : Nat) : Gate := ⟨true, x i ^^ m i, i⟩

theorem cube_bridge (ks : List Nat) (x m : Bits) (tip : Nat) :
    solve (ks.map (path x m)) (x tip) = (parity m ks ^^ parity x (tip :: ks)) := by
  induction ks with
  | nil => simp [solve, parity]
  | cons i is ih =>
    rw [List.map_cons, solve, ih]
    simp only [parity, step, path, Bool.true_and]
    cases x i <;> cases m i <;> cases x tip <;>
      cases parity m is <;> cases parity x is <;> rfl

theorem path_probes (t : Tree) (ks : List Nat) (tip : Nat)
    (nd : (tip :: ks).Nodup) (m : Bits)
    (ok : ∀ x, (run x t).2 = solve (ks.map (path x m)) (x tip)) (x : Bits) :
    ∀ i ∈ tip :: ks, i ∈ (run x t).1 :=
  all_probes t _ nd (parity m ks) (fun y => (ok y).trans (cube_bridge ks y m tip)) x

/-- A concrete optimal query tree, with the known public offset in its state. -/
def sweep : List Nat → Bool → Tree
  | [], b => .answer b
  | i :: is, b => .readAt i (sweep is b) (sweep is (!b))

theorem sweep_exact (ks : List Nat) (x : Bits) (b : Bool) :
    run x (sweep ks b) = (ks, b ^^ parity x ks) := by
  induction ks generalizing b with
  | nil => simp [sweep, run, parity]
  | cons i is ih =>
    rw [sweep, run, ih, ih, parity]
    cases x i <;> cases b <;> cases parity x is <;> rfl

/-- If a transcript omits a required coordinate, the same leaf on its
    partner has complementary correctness. The coordinate may be chosen
    deterministically from the transcript itself. -/
theorem missed_pair (t : Tree) (ks : List Nat) (nd : ks.Nodup) (b : Bool)
    (x : Bits) (i : Nat) (mem : i ∈ ks) (miss : i ∉ (run x t).1) :
    run (toggle i x) t = run x t ∧
    hit (run x t).2 (b ^^ parity x ks) +
    hit (run (toggle i x) t).2 (b ^^ parity (toggle i x) ks) = 1 := by
  have same := unseen t x i miss
  refine ⟨same, ?_⟩
  rw [same, parity_flip ks nd x i mem]
  cases (run x t).2 <;> cases b <;> cases parity x ks <;> rfl

theorem path_query_upper (ks : List Nat) (x m : Bits) (tip : Nat) :
    run x (sweep (tip :: ks) (parity m ks)) =
      (tip :: ks, solve (ks.map (path x m)) (x tip)) := by
  rw [sweep_exact, cube_bridge]


/- Variable work on a finite uniform cube. Only closure under toggling a
   required bit is needed. Reads may be repeated, irrelevant or adaptive. -/
def missing (t : Tree) (ks : List Nat) (x : Bits) : Option Nat :=
  ks.find? (fun i => decide (i ∉ (run x t).1))

def partner (t : Tree) (ks : List Nat) (x : Bits) : Bits :=
  match missing t ks x with
  | none => x
  | some i => toggle i x

def ClosedCube (ks : List Nat) (xs : List Bits) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, ∀ i ∈ ks, toggle i x ∈ xs

private theorem miss_spec {t : Tree} {ks : List Nat} {x : Bits} {i : Nat}
    (h : missing t ks x = some i) : i ∈ ks ∧ i ∉ (run x t).1 :=
  by
    unfold missing at h
    have hm := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hm⟩

private theorem same_miss {t : Tree} {ks : List Nat} {x : Bits} {i : Nat}
    (h : missing t ks x = some i) : missing t ks (toggle i x) = some i := by
  unfold missing
  rw [unseen t x i (miss_spec h).2]
  exact h

theorem partner_twice (t : Tree) (ks : List Nat) (x : Bits) :
    partner t ks (partner t ks x) = x := by
  cases e : missing t ks x with
  | none => simp [partner, e]
  | some i =>
    simp only [partner, e, same_miss e]
    funext j
    by_cases h : j = i <;> simp [toggle, h]

theorem partner_perm (t : Tree) (ks : List Nat) (xs : List Bits) (hc : ClosedCube ks xs) :
    (xs.map (partner t ks)).Perm xs := by
  have stays : ∀ x ∈ xs, partner t ks x ∈ xs := by
    intro x hx
    unfold partner
    cases e : missing t ks x with
    | none => exact hx
    | some i => exact hc.2 x hx i (miss_spec e).1
  have inject : ∀ ys : List Bits, ys.Nodup → (ys.map (partner t ks)).Nodup := by
    intro ys nd
    induction ys with
    | nil => simp
    | cons x ys ih =>
      obtain ⟨nx, nt⟩ := List.nodup_cons.mp nd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih nt⟩
      intro bad
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp bad
      have yx := congrArg (partner t ks) eq
      rw [partner_twice, partner_twice] at yx
      exact nx (yx ▸ hy)
  apply (List.perm_ext_iff_of_nodup (inject xs hc.1) hc.1).mpr
  intro x
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact stays y hy
  · intro hx
    exact List.mem_map.mpr ⟨_, stays x hx, partner_twice t ks x⟩

def total (xs : List Bits) (f : Bits → Nat) : Nat := (xs.map f).sum

def hits (t : Tree) (ks : List Nat) (b : Bool) (x : Bits) : Nat :=
  hit (run x t).2 (b ^^ parity x ks)

def complete (t : Tree) (ks : List Nat) (x : Bits) : Nat :=
  if missing t ks x = none then 1 else 0

def errorFull (t : Tree) (ks : List Nat) (b : Bool) (x : Bits) : Nat :=
  complete t ks x - hits t ks b x

def probes (t : Tree) (x : Bits) : Nat := (run x t).1.length

private theorem total_perm (f : Bits → Nat) {xs ys : List Bits} (h : xs.Perm ys) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [total, List.map_cons, List.sum_cons] at *; omega
  | swap x y zs => simp only [total, List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem balance (t : Tree) (ks : List Nat) (nd : ks.Nodup) (b : Bool)
    (x : Bits) :
    hits t ks b x + errorFull t ks b x +
    (hits t ks b (partner t ks x) + errorFull t ks b (partner t ks x)) =
      1 + complete t ks x := by
  cases e : missing t ks x with
  | none =>
    simp only [partner, e, errorFull, complete, ite_true]
    unfold hits hit
    split <;> decide
  | some i =>
    obtain ⟨mem, miss⟩ := miss_spec e
    have h := (missed_pair t ks nd b x i mem miss).2
    simp [partner, errorFull, complete, e, same_miss e, hits, h]

/-- H correct, E incorrect on complete reads, F complete, N rows.
    The incomplete transcripts have *exactly* half accuracy. -/
theorem selective_identity (t : Tree) (ks : List Nat) (nd : ks.Nodup) (b : Bool)
    (xs : List Bits) (hc : ClosedCube ks xs) :
    2 * (total xs (hits t ks b) + total xs (errorFull t ks b)) =
      xs.length + total xs (complete t ks) := by
  have aux (ys : List Bits) :
      total ys (hits t ks b) + total ys (errorFull t ks b) +
      (total (ys.map (partner t ks)) (hits t ks b) +
       total (ys.map (partner t ks)) (errorFull t ks b)) =
      ys.length + total ys (complete t ks) := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      have hx := balance t ks nd b x
      simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  have h := aux xs
  rw [total_perm _ (partner_perm t ks xs hc), total_perm _ (partner_perm t ks xs hc)] at h
  omega

theorem read_cost (t : Tree) (ks : List Nat) (nd : ks.Nodup) (xs : List Bits) :
    ks.length * total xs (complete t ks) ≤ total xs (probes t) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have point : ks.length * complete t ks x ≤ probes t x := by
      unfold complete
      split
      · next h =>
        rw [Nat.mul_one]
        apply nd.length_le_of_subset
        intro i hi
        have h' : ¬ decide (i ∉ (run x t).1) = true := List.find?_eq_none.mp h i hi
        simpa using h'
      · simp
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    exact Nat.add_le_add point ih

/-- Sharp mean cost bound. The unit is one raw-bit probe, not a circuit gate. -/
theorem selective_budget (t : Tree) (ks : List Nat) (nd : ks.Nodup) (b : Bool)
    (xs : List Bits) (hc : ClosedCube ks xs) :
    ks.length * (2 * total xs (hits t ks b)) ≤
      ks.length * xs.length + total xs (probes t) := by
  have eq := selective_identity t ks nd b xs hc
  have ub : 2 * total xs (hits t ks b) ≤ xs.length + total xs (complete t ks) := by omega
  have h := Nat.mul_le_mul_left ks.length ub
  rw [Nat.mul_add] at h
  exact Nat.le_trans h (Nat.add_le_add_left (read_cost t ks nd xs) _)

theorem no_read_endpoint (i : Nat) (is : List Nat) (nd : (i :: is).Nodup) (b v : Bool)
    (xs : List Bits) (hc : ClosedCube (i :: is) xs) :
    2 * total xs (hits (.answer v) (i :: is) b) = xs.length ∧
      total xs (probes (.answer v)) = 0 := by
  have hz (ys : List Bits) :
      total ys (complete (.answer v) (i :: is)) = 0 ∧
      total ys (errorFull (.answer v) (i :: is) b) = 0 ∧
      total ys (probes (.answer v)) = 0 := by
    induction ys with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons y ys ih =>
      simp [total, complete, errorFull, missing, run, probes, List.find?] at ih ⊢
      exact ih
  obtain ⟨hf, he, hp⟩ := hz xs
  have eq := selective_identity (.answer v) _ nd b xs hc
  exact ⟨by omega, hp⟩

theorem sweep_endpoint (ks : List Nat) (b : Bool) (xs : List Bits) :
    total xs (hits (sweep ks b) ks b) = xs.length ∧
    total xs (probes (sweep ks b)) = ks.length * xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, hits, probes, List.map_cons, List.sum_cons, List.length_cons,
      sweep_exact, hit, ite_true, Nat.mul_succ] at ih ⊢
    constructor <;> omega


/- Learn the singleton tables solely from endpoints. A training colour
   pattern d,c,d cancels the two nuisance lookups, for all public bits. -/
def anchor (c d : Nat) (u v w : Bool) : List Gate :=
  [⟨true,u,d⟩, ⟨true,v,c⟩, ⟨true,w,d⟩]

theorem anchor_value (m : Bits) (c d : Nat) (u v w p : Bool) :
    solve ((anchor c d u v w).map (edit m)) p = ((u ^^ v ^^ w ^^ p) ^^ m c) := by
  simp only [anchor, List.map_cons, List.map_nil, edit, solve, step, Bool.true_and]
  simp only [Bool.xor_left_comm, Bool.xor_comm, Bool.xor_self,
    Bool.xor_false]

def Fits (learned plant : Bits) : Prop :=
  ∀ c, c < 4 → ∃ d, d < 4 ∧ d ≠ c ∧ ∃ u v w p,
    solve ((anchor c d u v w).map (edit learned)) p =
    solve ((anchor c d u v w).map (edit plant)) p

theorem identified (l m : Bits) (fit : Fits l m) (c : Nat) (hc : c < 4) : l c = m c := by
  obtain ⟨d, _, _, u, v, w, p, h⟩ := fit c hc
  rw [anchor_value, anchor_value] at h
  exact Bool.xor_right_inj.mp h

abbrev Bank := Nat → Bits

def project (bank : Bank) (ids : List Nat) (c : Nat) : Bool :=
  parity (fun j => bank j c) ids

theorem project_perm (l : Bank) {xs ys : List Nat} (p : xs.Perm ys) :
    project l xs = project l ys := by
  funext c
  unfold project
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [parity, parity, ih]
  | swap _ _ _ => simp only [parity]; exact Bool.xor_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def subtract (l : Bank) (ids : List Nat) (drop : Nat → Bool) : Bits :=
  fun c => project l ids c ^^ project l (ids.filter drop) c

theorem hot_eq_cold (l : Bank) (ids cold : List Nat) (drop : Nat → Bool)
    (order : (ids.filter (fun i => !(drop i))).Perm cold) :
    subtract l ids drop = project l cold := by
  rw [← project_perm l order]
  clear order
  funext c
  unfold subtract project
  induction ids with
  | nil => rfl
  | cons j js ih =>
    cases e : drop j
    · simp only [List.filter_cons, e, Bool.not_false, ite_true, Bool.false_eq_true,
        ite_false, parity, Bool.xor_assoc, ih]
    · simp only [List.filter_cons, e, Bool.not_true, ite_true, Bool.false_eq_true,
        ite_false, parity, Bool.xor_assoc]
      rw [Bool.xor_left_comm (l j c), ← Bool.xor_assoc (l j c) (l j c), Bool.xor_self, Bool.false_xor, ih]

theorem learned_path (l m : Bank) (ids : List Nat)
    (fit : ∀ j ∈ ids, Fits (l j) (m j)) (gs : List Gate)
    (valid : ∀ g ∈ gs, g.colour < 4) :
    gs.map (edit (project l ids)) = gs.map (edit (project m ids)) := by
  apply List.map_congr_left
  intro g hg
  have he : project l ids g.colour = project m ids g.colour := by
    unfold project
    induction ids with
    | nil => rfl
    | cons j js ih =>
      rw [parity, parity, identified _ _ (fit j (by simp)) _ (valid g hg)]
      rw [ih (fun k hk => fit k (List.mem_cons_of_mem j hk))]
  simp only [edit, he]

/-- An accepted certificate after excision determines the true survivor bit.
    Only the surviving adapters have to satisfy the training condition. -/
theorem trained_excision (l m : Bank) (ids cold : List Nat) (drop : Nat → Bool)
    (order : (ids.filter (fun i => !(drop i))).Perm cold)
    (fit : ∀ j ∈ cold, Fits (l j) (m j)) (gs : List Gate)
    (valid : ∀ g ∈ gs, g.colour < 4) (p : Bool) (xs : List Bool)
    (ok : check (gs.map (edit (subtract l ids drop))) p xs = true) :
    xs.headD false = solve (gs.map (edit (project m cold))) p ∧
    xs.headD false = select (lanes (gs.map (edit (project l cold)))) p := by
  rw [hot_eq_cold l ids cold drop order] at ok
  rw [← learned_path l m cold fit gs valid]
  exact (no_strict_gain _ _ _ ok).symm


/- A finite uniform random seed picks a deterministic query tree. -/
def wins (ts : List Tree) (ks : List Nat) (b : Bool) (x : Bits) : Nat :=
  (ts.map (fun t => hits t ks b x)).sum

def spent (ts : List Tree) (x : Bits) : Nat :=
  (ts.map (fun t => probes t x)).sum

private theorem total_add (xs : List Bits) (f g : Bits → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem ensemble_bound (ts : List Tree) (ks : List Nat) (nd : ks.Nodup) (b : Bool)
    (xs : List Bits) (hc : ClosedCube ks xs) :
    ks.length * (2 * total xs (wins ts ks b)) ≤
      ks.length * (ts.length * xs.length) + total xs (spent ts) := by
  induction ts with
  | nil =>
    have hz (ys : List Bits) : total ys (wins [] ks b) = 0 := by
      induction ys with
      | nil => rfl
      | cons y ys ih => simp [total, wins] at ih ⊢; exact ih
    rw [hz]
    simp
  | cons t ts ih =>
    have hh : wins (t :: ts) ks b = fun x => hits t ks b x + wins ts ks b x := rfl
    have hq : spent (t :: ts) = fun x => probes t x + spent ts x := rfl
    rw [hh, hq, total_add xs (hits t ks b) (wins ts ks b), total_add xs (probes t) (spent ts),
      List.length_cons, Nat.succ_mul ts.length, Nat.mul_add 2, Nat.mul_add, Nat.mul_add]
    have one := selective_budget t ks nd b xs hc
    omega

/-- At most s complete sweeps' worth of reads across s+2g seeds on each
    input forces at least one input with at most s+g correct seeds.
    The weaker total budget across the whole cube already suffices. -/
theorem minimax_upper (ts : List Tree) (ks : List Nat) (pos : 0 < ks.length)
    (nd : ks.Nodup) (b : Bool) (xs : List Bits) (hc : ClosedCube ks xs)
    (ne : xs ≠ []) (s g : Nat) (count : ts.length = s + 2*g)
    (cap : total xs (spent ts) ≤ ks.length * (s * xs.length)) :
    ∃ x ∈ xs, wins ts ks b x ≤ s + g := by
  have hu := ensemble_bound ts ks nd b xs hc
  have bound : 2 * total xs (wins ts ks b) ≤ (s + 2*g) * xs.length + s * xs.length := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add ks.length ((s + 2*g) * xs.length)]
    rw [count] at hu
    omega
  rw [Nat.add_mul, Nat.mul_assoc 2] at bound
  by_cases found : ∃ x ∈ xs, wins ts ks b x ≤ s + g
  · exact found
  have large : ∀ x ∈ xs, s+g+1 ≤ wins ts ks b x := by
    intro x hx
    exact Nat.lt_of_not_ge (fun h => found ⟨x, hx, h⟩)
  have lower (ys : List Bits) (sub : ys ⊆ xs) :
      (s+g+1)*ys.length ≤ total ys (wins ts ks b) := by
    induction ys with
    | nil => simp [total]
    | cons y ys ih =>
      have hy := large y (sub (by simp))
      have tail := ih (fun _ h => sub (List.mem_cons_of_mem y h))
      rw [List.length_cons, Nat.mul_succ]
      simp only [total, List.map_cons, List.sum_cons] at tail ⊢
      omega
  have lo := lower xs (fun _ h => h)
  rw [Nat.succ_mul, Nat.add_mul] at lo
  have nx : xs.length ≠ 0 := fun h => ne (List.length_eq_zero_iff.mp h)
  omega

def lottery (ks : List Nat) (b : Bool) : Nat → Nat → List Tree
  | 0, 0 => []
  | 0, g+1 => .answer false :: .answer true :: lottery ks b 0 g
  | s+1, g => sweep ks b :: lottery ks b s g

/-- Matching distribution, simultaneously optimal at every input. -/
theorem minimax_attained (ks : List Nat) (b : Bool) (s g : Nat) (x : Bits) :
    (lottery ks b s g).length = s + 2*g ∧
    wins (lottery ks b s g) ks b x = s + g ∧
    spent (lottery ks b s g) x = ks.length * s := by
  induction s with
  | zero =>
    induction g with
    | zero => simp [lottery, wins, spent]
    | succ g ih =>
      have pair : hits (.answer false) ks b x + hits (.answer true) ks b x = 1 := by
        simp only [hits, run]
        cases b ^^ parity x ks <;> rfl
      rw [lottery]
      simp only [wins, spent, List.map_cons, List.sum_cons, List.length_cons, probes, run,
        List.length_nil] at ih ⊢
      exact ⟨by omega, by omega, by omega⟩
  | succ s ih =>
    have done : hits (sweep ks b) ks b x = 1 := by simp [hits, sweep_exact, hit]
    have cost : probes (sweep ks b) x = ks.length := by simp [probes, sweep_exact]
    rw [lottery, Nat.mul_succ ks.length]
    simp only [wins, spent, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    exact ⟨by omega, by omega, by omega⟩

end M46

#print axioms M46.trail_head
#print axioms M46.check_iff
#print axioms M46.verified_first
#print axioms M46.revise_exact
#print axioms M46.revise_checked
#print axioms M46.lanes_exact
#print axioms M46.no_strict_gain
#print axioms M46.pin_difference
#print axioms M46.pin_iff
#print axioms M46.radius_pair
#print axioms M46.full_radius
#print axioms M46.radius_threshold
#print axioms M46.solve_append
#print axioms M46.screened
#print axioms M46.deletion_difference
#print axioms M46.unseen
#print axioms M46.parity_flip
#print axioms M46.all_probes
#print axioms M46.cube_bridge
#print axioms M46.path_probes
#print axioms M46.sweep_exact
#print axioms M46.missed_pair
#print axioms M46.path_query_upper
#print axioms M46.partner_twice
#print axioms M46.partner_perm
#print axioms M46.selective_identity
#print axioms M46.read_cost
#print axioms M46.selective_budget
#print axioms M46.no_read_endpoint
#print axioms M46.sweep_endpoint
#print axioms M46.anchor_value
#print axioms M46.identified
#print axioms M46.project_perm
#print axioms M46.hot_eq_cold
#print axioms M46.learned_path
#print axioms M46.trained_excision
#print axioms M46.ensemble_bound
#print axioms M46.minimax_upper
#print axioms M46.minimax_attained
