-- SPDX-License-Identifier: Apache-2.0
import Init
set_option autoImplicit false

namespace JubileeSpliceD05

abbrev Key := BitVec 256
abbrev Value := BitVec 256
abbrev Row := Key × Value
abbrev View := Key → Option Value

def ingest : List Row → View
  | [], _ => none
  | (k,v) :: xs, q => if k = q then some v else ingest xs q

theorem hit_mem (xs : List Row) (q : Key) (v : Value)
    (h : ingest xs q = some v) : (q,v) ∈ xs := by
  induction xs with
  | nil => simp [ingest] at h
  | cons x xs ih =>
    rcases x with ⟨k,w⟩
    by_cases e : k = q
    · subst k
      simp [ingest] at h
      simp [h]
    · simp [ingest, e] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem mem_hit (xs : List Row) (q : Key) (v : Value)
    (h : (q,v) ∈ xs) : ∃ w, ingest xs q = some w := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases x with ⟨k,w⟩
    by_cases e : k = q
    · exact ⟨w, by simp [ingest, e]⟩
    · apply (show (∃ w, ingest xs q = some w) → _ from fun z => by simpa [ingest,e] using z)
      apply ih
      rcases List.mem_cons.mp h with h | h
      · exact False.elim (e (congrArg Prod.fst h.symm))
      · exact h

def Functional (xs : List Row) : Prop :=
  ∀ k v w, (k,v) ∈ xs → (k,w) ∈ xs → v = w

def serve (dead : Key → Bool) (m : View) : View :=
  fun q => if dead q then none else m q

theorem sticky (dead next : Key → Bool) (m : View) (q : Key) (hd : dead q = true) :
    serve (fun k => dead k || next k) m q = none := by
  simp [serve, hd]

theorem hotCold (xs ys : List Row) (dead : Key → Bool) (f : Functional xs)
    (p : (xs.filter (fun x => !(dead x.1))).Perm ys) :
    serve dead (ingest xs) = ingest ys := by
  funext q
  cases hx : ingest xs q with
  | none =>
    cases hy : ingest ys q with
    | none => simp [serve, hx]
    | some b =>
      have h := (List.mem_filter.mp (p.mem_iff.mpr (hit_mem _ _ _ hy))).1
      obtain ⟨w,hw⟩ := mem_hit xs q b h
      simp [hx] at hw
  | some a =>
    have ha := hit_mem xs q a hx
    cases hd : dead q with
    | true =>
      cases hy : ingest ys q with
      | none => simp [serve,hd]
      | some b =>
        have h := (List.mem_filter.mp (p.mem_iff.mpr (hit_mem _ _ _ hy))).2
        simp [hd] at h
    | false =>
      have h : (q,a) ∈ ys := p.mem_iff.mp (List.mem_filter.mpr ⟨ha, by simp [hd]⟩)
      obtain ⟨w,hw⟩ := mem_hit ys q a h
      have he := f q a w ha (List.mem_filter.mp (p.mem_iff.mpr (hit_mem _ _ _ hw))).1
      simp [serve,hd,hx,hw,he]

inductive Tree where
  | empty
  | tip (k : Key) (v : Value)
  | fork (i : Nat) (l r : Tree)
  deriving Inhabited

def join (i : Nat) : Tree → Tree → Tree
  | .empty, r => r
  | l, .empty => l
  | l, r => .fork i l r

-- Denotational MSB-first canonical compression. Never enumerate 2^256 in production.
def build (m : View) (pre : Nat) : Nat → Tree
  | 0 => let k := BitVec.ofNat 256 pre
         match m k with
         | none => .empty
         | some v => .tip k v
  | n+1 => join (255-n) (build m (2*pre) n) (build m (2*pre+1) n)

theorem canonical (xs ys : List Row) (dead : Key → Bool) (f : Functional xs)
    (p : (xs.filter (fun x => !(dead x.1))).Perm ys) :
    build (serve dead (ingest xs)) 0 256 = build (ingest ys) 0 256 := by
  rw [hotCold xs ys dead f p]

structure Hash where
  zero : Value
  tip : Key → Value → Value
  fork : Nat → Value → Value → Value

def digest (h : Hash) : Tree → Value
  | .empty => h.zero
  | .tip k v => h.tip k v
  | .fork i l r => h.fork i (digest h l) (digest h r)

structure Step where
  index : Nat
  right : Bool
  sibling : Tree

def plug (s : Step) (t : Tree) : Tree :=
  if s.right then .fork s.index s.sibling t else .fork s.index t s.sibling

def foldPath (t : Tree) : List Step → Tree
  | [] => t
  | s :: rest => foldPath (plug s t) rest

def verifyPath (h : Hash) (v : Value) : List Step → Value
  | [] => v
  | s :: rest =>
    let sib := digest h s.sibling
    verifyPath h (if s.right then h.fork s.index sib v else h.fork s.index v sib) rest

theorem pathCorrect (h : Hash) (t : Tree) (ss : List Step) :
    verifyPath h (digest h t) ss = digest h (foldPath t ss) := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih =>
    simp only [verifyPath,foldPath,← ih,plug]
    split <;> rfl

def route (k : Key) (i : Nat) := k.getLsbD (255-i)
def erase (k : Key) : Tree → Tree
  | .empty => .empty
  | .tip j v => if j = k then .empty else .tip j v
  | .fork i l r => if route k i then join i l (erase k r) else join i (erase k l) r

def Valid (k : Key) (ss : List Step) : Prop :=
  ∀ s ∈ ss, route k s.index = s.right ∧ s.sibling ≠ .empty

theorem joinFull (i : Nat) (l r : Tree) (hl : l ≠ .empty) (hr : r ≠ .empty) :
    join i l r = .fork i l r := by
  cases l <;> cases r <;> simp_all [join]

theorem liftErase (k : Key) (t : Tree) (ss : List Step) (ok : Valid k ss)
    (ne : erase k t ≠ .empty) :
    erase k (foldPath t ss) = foldPath (erase k t) ss := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih =>
    have a := ok s (by simp)
    have b : Valid k ss := fun x hx => ok x (List.mem_cons_of_mem _ hx)
    have c : erase k (plug s t) = plug s (erase k t) := by
      simp only [plug]
      split
      · simp [erase, a.1, *, joinFull _ _ _ a.2 ne]
      · simp [erase, a.1, *, joinFull _ _ _ ne a.2]
    have d : erase k (plug s t) ≠ .empty := by rw [c]; unfold plug; split <;> simp
    rw [foldPath, foldPath, ih _ b d, c]

theorem deleteProof (h : Hash) (k : Key) (v : Value) (s : Step) (ss : List Step)
    (ok : Valid k (s :: ss)) :
    digest h (erase k (foldPath (.tip k v) (s :: ss))) =
      verifyPath h (digest h s.sibling) ss := by
  have a := ok s (by simp)
  have b : Valid k ss := fun x hx => ok x (List.mem_cons_of_mem _ hx)
  have c : erase k (plug s (.tip k v)) = s.sibling := by
    rcases s with ⟨i,r,sib⟩
    cases r <;> cases sib <;> simp_all [plug,erase,join]
  rw [foldPath, liftErase _ _ _ b (by rw [c]; exact a.2), c, pathCorrect]

theorem deleteSingleton (k : Key) (v : Value) : erase k (.tip k v) = .empty := by
  simp [erase]

theorem noReuseWhilePinned (birth retired pin safe : Int)
    (old : birth ≤ pin ∧ pin < retired) (lease : safe ≤ pin)
    (recycle : retired ≤ safe) : False := by omega

-- Split into 2^s subtrees of remaining depth d, then graft in the global bit domain.
def graft (m : View) (d : Nat) (pre : Nat) : Nat → Tree
  | 0 => build m pre d
  | s+1 => join (255-(d+s)) (graft m d (2*pre) s) (graft m d (2*pre+1) s)

theorem graftCanonical (m : View) (d pre s : Nat) :
    graft m d pre s = build m pre (d+s) := by
  induction s generalizing pre with
  | zero => rfl
  | succ s ih =>
    rw [graft, Nat.add_succ d s, build, ih, ih]

def lookup (q : Key) : Tree → Option Value
  | .empty => none
  | .tip k v => if k = q then some v else none
  | .fork i l r => if route q i then lookup q r else lookup q l

theorem terminalCorrect (q : Key) (ss : List Step) (ok : Valid q ss) (t : Tree) :
    lookup q (foldPath t ss) = lookup q t := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih =>
    have a := (ok s (by simp)).1
    have b : Valid q ss := fun x hx => ok x (List.mem_cons_of_mem _ hx)
    rw [foldPath, ih b]
    simp only [plug]
    split <;> simp_all [lookup]

theorem absent (q k : Key) (v : Value) (ss : List Step) (ok : Valid q ss)
    (ne : k ≠ q) : lookup q (foldPath (.tip k v) ss) = none := by
  rw [terminalCorrect _ _ ok]
  simp [lookup,ne]

end JubileeSpliceD05
