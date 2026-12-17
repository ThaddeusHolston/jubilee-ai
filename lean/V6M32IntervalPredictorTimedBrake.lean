import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! M32. Local right derivatives on closed slots. Every accepted command and
    every independent backup covers both walls, including the intervening arc. -/
set_option autoImplicit false
namespace Jubilee.V6M32
open Set
noncomputable section

structure Plant where
  ml : ℝ
  mh : ℝ
  cl : ℝ
  ch : ℝ
  D : ℝ
  U : ℝ
  V : ℝ
  R : ℝ
  W : ℝ
  h : ℝ
  eq : ℝ
  ev : ℝ
  ml_pos : 0 < ml
  masses : ml ≤ mh
  cl_nn : 0 ≤ cl
  drags : cl ≤ ch
  dt : 0 < h

structure Arc where
  q : ℝ → ℝ
  v : ℝ → ℝ
  a : ℝ → ℝ

structure Motion (h : ℝ) (x : Arc) : Prop where
  cq : ContinuousOn x.q (Icc 0 h)
  cv : ContinuousOn x.v (Icc 0 h)
  dq : ∀ t ∈ Ico 0 h, HasDerivWithinAt x.q (x.v t) (Ici t) t
  dv : ∀ t ∈ Ico 0 h, HasDerivWithinAt x.v (x.a t) (Ici t) t

def Arc.flip (x : Arc) : Arc := ⟨-x.q, -x.v, -x.a⟩

def Load (p : Plant) (u v a : ℝ) : Prop :=
  ∃ m ∈ Icc p.ml p.mh, ∃ c ∈ Icc p.cl p.ch, ∃ d : ℝ, |d| ≤ p.D ∧ m*a = u+d-c*v

structure Slot (p : Plant) (x : Arc) (u : ℝ)  : Prop extends Motion p.h x where
  load : ∀ t ∈ Ico 0 p.h, Load p u (x.v t) (x.a t)

variable {p : Plant} {x : Arc} {h Q V u t : ℝ}

theorem reflected (s : Slot p x u) : Slot p x.flip (-u) := by
  refine ⟨⟨s.cq.neg, s.cv.neg, fun i hi => (s.dq i hi).neg,
    fun i hi => (s.dv i hi).neg⟩, ?_⟩
  intro i hi
  obtain ⟨m,hm,c,hc,d,hd,e⟩ := s.load i hi
  refine ⟨m,hm,c,hc,-d, by rwa [abs_neg], ?_⟩
  change m * -x.a i = -u + -d - c * -x.v i
  linarith

/- The maximizing mass depends on the sign of total force, and the maximizing
   drag on the sign of velocity. No assumption on correlations over time. -/
def force (p : Plant) (u v : ℝ) := u+p.D+max (-p.cl*v) (-p.ch*v)
def top (p : Plant) (u v : ℝ) := max (force p u v / p.ml) (force p u v / p.mh)

theorem support_bound {v a : ℝ} (l : Load p u v a) : a ≤ top p u v := by
  obtain ⟨m,hm,c,hc,d,hd,e⟩ := l
  have cr : -c*v ≤ max (-p.cl*v) (-p.ch*v) := by
    rcases le_total 0 v with hv | hv
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_right (neg_le_neg hc.1) hv)
    · exact le_max_of_le_right (mul_le_mul_of_nonpos_right (neg_le_neg hc.2) hv)
  have b : m*a ≤ force p u v := by unfold force; linarith [(abs_le.mp hd).2]
  rcases le_total 0 a with ha | ha
  · apply le_max_of_le_left
    rw [le_div_iff₀ p.ml_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_right hm.1 ha).trans b
  · apply le_max_of_le_right
    rw [le_div_iff₀ (p.ml_pos.trans_le p.masses), mul_comm]
    exact (mul_le_mul_of_nonpos_right hm.2 ha).trans b

theorem support_attained (p : Plant) (u v : ℝ) (hd : 0 ≤ p.D) :
    Load p u v (top p u v) := by
  have chooseC : ∃ c ∈ Icc p.cl p.ch, force p u v = u+p.D-c*v := by
    unfold force
    rcases le_total (-p.cl*v) (-p.ch*v) with b | b
    · exact ⟨p.ch, ⟨p.drags,le_rfl⟩, by rw [max_eq_right b]; ring⟩
    · exact ⟨p.cl, ⟨le_rfl,p.drags⟩, by rw [max_eq_left b]; ring⟩
  obtain ⟨c,hc,e⟩ := chooseC
  unfold top
  rcases le_total (force p u v / p.ml) (force p u v / p.mh) with b | b
  · rw [max_eq_right b]
    exact ⟨p.mh, ⟨p.masses,le_rfl⟩, c,hc,p.D, (abs_of_nonneg hd).le,
      (mul_div_cancel₀ _ (p.ml_pos.trans_le p.masses).ne').trans e⟩
  · rw [max_eq_left b]
    exact ⟨p.ml, ⟨le_rfl,p.masses⟩, c,hc,p.D, (abs_of_nonneg hd).le,
      (mul_div_cancel₀ _ p.ml_pos.ne').trans e⟩

theorem top_anti (p : Plant) (u : ℝ) : Antitone (top p u) := by
  intro a b ab
  have f : force p u b ≤ force p u a := by
    apply add_le_add le_rfl
    exact max_le_max (mul_le_mul_of_nonpos_left ab (neg_nonpos.mpr p.cl_nn))
      (mul_le_mul_of_nonpos_left ab (neg_nonpos.mpr (p.cl_nn.trans p.drags)))
  exact max_le_max (div_le_div_of_nonneg_right f p.ml_pos.le)
    (div_le_div_of_nonneg_right f (p.ml_pos.le.trans p.masses))

/-- A positive constant shift plus strictly positive slope gives comparison
    for a decreasing vector field without a Lipschitz or smoothness premise. -/
theorem anti_compare {v a w b F : ℝ → ℝ} (dec : Antitone F)
    (cv : ContinuousOn v (Icc 0 h)) (cw : ContinuousOn w (Icc 0 h))
    (dv : ∀ i ∈ Ico 0 h, HasDerivWithinAt v (a i) (Ici i) i)
    (dw : ∀ i ∈ Ico 0 h, HasDerivWithinAt w (b i) (Ici i) i)
    (init : v 0 ≤ w 0) (lo : ∀ i ∈ Ico 0 h, a i ≤ F (v i))
    (hi : ∀ i ∈ Ico 0 h, F (w i) ≤ b i) (ht : t ∈ Icc 0 h) : v t ≤ w t := by
  by_contra! bad
  let e := (v t - w t)/(t+2)
  have he : 0 < e := div_pos (sub_pos.mpr bad) (by linarith [ht.1])
  let z := fun i => w i + (i+1)*e
  have dz (i : ℝ) (di : i ∈ Ico 0 h) : HasDerivWithinAt z (b i + e) (Ici i) i := by
    simpa only [one_mul] using!
      (dw i di).add (((hasDerivAt_id' i).add_const 1).mul_const e).hasDerivWithinAt
  have cz : ContinuousOn z (Icc 0 h) :=
    cw.add ((continuousOn_id.add continuousOn_const).mul continuousOn_const)
  have strict (i : ℝ) (di : i ∈ Ico 0 h) (contact : v i = z i) : a i < b i + e := by
    have cmp : w i ≤ v i := by
      rw [contact]
      exact le_add_of_nonneg_right (mul_nonneg (by linarith [di.1]) he.le)
    exact lt_add_of_le_of_pos ((lo i di).trans ((dec cmp).trans (hi i di))) he
  have bnd := image_le_of_deriv_right_lt_deriv_boundary' cv dv
    (show v 0 ≤ z 0 by unfold z; linarith) cz dz strict ht
  have eq : e*(t+2) = v t - w t := div_mul_cancel₀ _ (by linarith [ht.1])
  unfold z at bnd
  linarith

def bottomV (p : Plant) (u V : ℝ) := min V (V + top p u V * p.h)
def slope (p : Plant) (u V : ℝ) := top p u (bottomV p u V)
def parab (Q V A t : ℝ) := Q + V*t + A*t^2/2

theorem slot_supersolution (p : Plant) (u V : ℝ) (ht : t ∈ Icc 0 p.h) :
    top p u (V + slope p u V * t) ≤ slope p u V := by
  have ha : top p u V ≤ slope p u V := top_anti p u (min_le_left _ _)
  apply top_anti p u
  change bottomV p u V ≤ _
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha ht.1))
  rcases le_total 0 (top p u V) with b | b
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg b ht.1))
  · exact (min_le_right _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left ht.2 b))

theorem predictor_sound (s : Slot p x u) (q0 : x.q 0 ≤ Q) (v0 : x.v 0 ≤ V)
    (ht : t ∈ Icc 0 p.h) :
    x.q t ≤ parab Q V (slope p u V) t ∧ x.v t ≤ V + slope p u V * t := by
  let A := slope p u V
  let w := fun i => V + A*i
  have dw (i : ℝ) : HasDerivAt w A i := by
    simpa only [mul_one] using! ((hasDerivAt_id' i).const_mul A).const_add V
  have dq (i : ℝ) : HasDerivAt (parab Q V A) (w i) i := by
    unfold parab w
    convert (((hasDerivAt_id' i).const_mul V).const_add Q).add
      ((((hasDerivAt_id' i).pow 2).const_mul A).div_const 2) using 1
    ring
  have vel (i : ℝ) (hi : i ∈ Icc 0 p.h) : x.v i ≤ w i :=
    anti_compare (b := fun _ => A) (top_anti p u) s.cv
      (fun j _ => (dw j).continuousAt.continuousWithinAt)
      s.dv (fun j _ => (dw j).hasDerivWithinAt) (by simpa [w] using v0)
      (fun j hj => support_bound (s.load j hj))
      (fun _ hj => slot_supersolution p u V ⟨hj.1,hj.2.le⟩) hi
  exact ⟨image_le_of_deriv_right_le_deriv_boundary s.cq s.dq
    (show x.q 0 ≤ parab Q V A 0 by simpa [parab] using q0)
    (fun j _ => (dq j).continuousAt.continuousWithinAt)
    (fun j _ => (dq j).hasDerivWithinAt) (fun j hj => vel j ⟨hj.1,hj.2.le⟩) ht, vel t ht⟩

/- The reserve R bounds the residual after cancelling commanded force in
   d(q+v)/dt. These are checkable plant inequalities, independent of policy. -/
def errorAt (p : Plant) (n : ℕ) := p.eq+p.ev+n*(p.R*p.h)

structure Rated (p : Plant) (N : ℕ) : Prop where
  speed : ∀ u, |u| ≤ p.U → top p u p.V ≤ 0
  residual : ∀ u v a, |u| ≤ p.U → |v| ≤ p.V → Load p u v a → |v+a-u| ≤ p.R
  authority : p.R ≤ p.U
  uc : 0 ≤ p.U
  room : errorAt p N + (p.U+p.R)*p.h ≤ p.W

variable {N : ℕ}

theorem speed_bound (r : Rated p N) (s : Slot p x u) (hu : |u| ≤ p.U)
    (iv : |x.v 0| ≤ p.V) (ht : t ∈ Icc 0 p.h) : |x.v t| ≤ p.V := by
  have upper (y : Arc) (b : ℝ) (sy : Slot p y b) (hb : |b| ≤ p.U)
      (i : y.v 0 ≤ p.V) : y.v t ≤ p.V :=
    anti_compare (w := fun _ => p.V) (b := fun _ => 0) (top_anti p b) sy.cv
      continuousOn_const sy.dv (fun j _ => (hasDerivAt_const j p.V).hasDerivWithinAt)
      i (fun j hj => support_bound (sy.load j hj)) (fun _ _ => r.speed _ hb) ht
  have neg := upper _ _ (reflected s) (by rwa [abs_neg]) (neg_le.mpr (abs_le.mp iv).1)
  exact abs_le.mpr ⟨neg_le.mp neg,upper _ _ s hu (abs_le.mp iv).2⟩

def Arc.z (x : Arc) (t : ℝ) := x.q t + x.v t

theorem sliding_tube (r : Rated p N) (s : Slot p x u) (hu : |u| ≤ p.U)
    (iv : |x.v 0| ≤ p.V) (ht : t ∈ Icc 0 p.h) :
    |x.z t - (x.z 0 + u*t)| ≤ p.R*t := by
  have d (i : ℝ) (hi : i ∈ Ico 0 p.h) :
      HasDerivWithinAt (fun j => x.z j - u*j) (x.v i+x.a i-u) (Ici i) i := by
    simpa only [mul_one] using! ((s.dq i hi).add (s.dv i hi)).sub
      ((hasDerivAt_id' i).const_mul u).hasDerivWithinAt
  have rate (i : ℝ) (hi : i ∈ Ico 0 p.h) : ‖x.v i+x.a i-u‖ ≤ p.R := by
    rw [Real.norm_eq_abs]
    exact r.residual _ _ _ hu (speed_bound r s hu iv ⟨hi.1,hi.2.le⟩) (s.load i hi)
  have b := norm_image_sub_le_of_norm_deriv_right_le_segment
    ((s.cq.add s.cv).sub (continuousOn_const.mul continuousOn_id)) d rate t ht
  change ‖(x.z t-u*t)-(x.z 0-u*0)‖ ≤ p.R*(t-0) at b
  rw [Real.norm_eq_abs, mul_zero, sub_zero, sub_zero] at b
  rw [show x.z t - (x.z 0 + u*t) = x.z t - u*t - x.z 0 by ring]
  exact b

structure Face where
  q : ℝ
  v : ℝ

def Face.step (b : Face) (p : Plant) (u : ℝ) : Face :=
  ⟨parab b.q b.v (slope p u b.v) p.h, b.v + slope p u b.v * p.h⟩

structure Band where
  pos : Face
  neg : Face
  mid : ℝ
  rad : ℝ

def observe (p : Plant) (y z : ℝ) : Band :=
  ⟨⟨y+p.eq,z+p.ev⟩,⟨-y+p.eq,-z+p.ev⟩,y+z,p.eq+p.ev⟩

def Band.next (b : Band) (p : Plant) (u : ℝ) : Band :=
  ⟨b.pos.step p u,b.neg.step p (-u),b.mid + u*p.h,b.rad+p.R*p.h⟩

def Band.up (b : Band) (W : ℝ) := min W (min (b.pos.q+b.pos.v) (b.mid+b.rad))
def Band.dn (b : Band) (W : ℝ) := min W (min (b.neg.q+b.neg.v) (-b.mid+b.rad))

structure Contains (b : Band) (q v : ℝ) : Prop where
  qp : q ≤ b.pos.q
  vp : v ≤ b.pos.v
  qn : -q ≤ b.neg.q
  vn : -v ≤ b.neg.v
  z : |q+v-b.mid| ≤ b.rad

theorem propagate (r : Rated p N) (s : Slot p x u) (hu : |u| ≤ p.U)
    (iv : |x.v 0| ≤ p.V) {b : Band} (c : Contains b (x.q 0) (x.v 0)) :
    Contains (b.next p u) (x.q p.h) (x.v p.h) := by
  have en : p.h ∈ Icc 0 p.h := ⟨p.dt.le,le_rfl⟩
  have a := predictor_sound s c.qp c.vp en
  have d := predictor_sound (reflected s) c.qn c.vn en
  refine ⟨a.1,a.2,d.1,d.2,?_⟩
  have z := abs_le.mp (sliding_tube r s hu iv en)
  unfold Arc.z at z
  change |x.q p.h+x.v p.h-(b.mid+u*p.h)| ≤ b.rad+p.R*p.h
  rw [abs_le]
  constructor <;> linarith [abs_le.mp c.z]

structure Stream (p : Plant) where
  body : ℕ → Arc
  cmd : ℕ → ℝ
  y : ℕ → ℝ
  z : ℕ → ℝ
  slot : ∀ n, Slot p (body n) (cmd n)
  jq : ∀ n, (body (n+1)).q 0 = (body n).q p.h
  jv : ∀ n, (body (n+1)).v 0 = (body n).v p.h
  sense : ∀ n, |(body n).q 0-y n| ≤ p.eq ∧ |(body n).v 0-z n| ≤ p.ev
  iq : |(body 0).q 0| ≤ p.W
  iz : |(body 0).z 0| ≤ p.W
  iv : |(body 0).v 0| ≤ p.V

def predict (s : Stream p) (n : ℕ) : ℕ → Band
  | 0 => observe p (s.y n) (s.z n)
  | j+1 => (predict s n j).next p (s.cmd (n+j))

theorem forecast_radius (s : Stream p) (n j : ℕ) : (predict s n j).rad = errorAt p j := by
  induction j with
  | zero => simp [predict,observe,errorAt]
  | succ j ih =>
    rw [predict]
    change (predict s n j).rad + _ = _
    rw [ih]
    unfold errorAt
    push_cast
    ring

theorem queue_sound (s : Stream p) (r : Rated p N) (cap : ∀ i, |s.cmd i| ≤ p.U)
    (n j : ℕ) : Contains (predict s n j) ((s.body (n+j)).q 0) ((s.body (n+j)).v 0) ∧
      (predict s n j).rad = errorAt p j ∧ |(s.body (n+j)).v 0| ≤ p.V := by
  have sp (i : ℕ) : |(s.body i).v 0| ≤ p.V := by
    induction i with
    | zero => exact s.iv
    | succ i ih =>
      rw [s.jv]
      exact speed_bound r (s.slot i) (cap i) ih ⟨p.dt.le,le_rfl⟩
  refine ⟨?_,forecast_radius s n j,sp _⟩
  · induction j with
    | zero =>
      obtain ⟨a,b⟩ := s.sense n
      rw [predict,Nat.add_zero]
      have aq := abs_le.mp a
      have av := abs_le.mp b
      constructor <;> dsimp only [observe] <;> first | linarith | rw [abs_le]; constructor <;> linarith
    | succ j ih =>
      rw [predict, ← Nat.add_assoc, s.jq,s.jv]
      exact propagate r (s.slot _) (cap _) (sp _) ih


/-- The robust endpoint test for the rate inclusion is exact on a nonempty
    initial interval. An outward endpoint is physically exercised by a constant residual. -/
def Fits (p : Plant) (b : Band) (u : ℝ) : Prop :=
  b.up p.W + (u+p.R)*p.h ≤ p.W ∧ b.dn p.W + (-u+p.R)*p.h ≤ p.W

theorem fits_iff (p : Plant) (b : Band) (u : ℝ) (hr : 0 ≤ p.R)
    (ok : -b.dn p.W ≤ b.up p.W) :
    Fits p b u ↔ ∀ y ∈ Icc (-b.dn p.W) (b.up p.W), ∀ d : ℝ, |d| ≤ p.R →
      |y + (u+d)*p.h| ≤ p.W := by
  constructor
  · rintro ⟨hi,lo⟩ y ⟨l,k⟩ d hd
    rw [abs_le] at hd ⊢
    constructor <;> linarith [mul_le_mul_of_nonneg_right hd.1 p.dt.le,
      mul_le_mul_of_nonneg_right hd.2 p.dt.le]
  · intro all
    have hi := all _ ⟨ok,le_rfl⟩ p.R (abs_of_nonneg hr).le
    have lo := all _ ⟨le_rfl,ok⟩ (-p.R) (by rw [abs_neg,abs_of_nonneg hr])
    exact ⟨(abs_le.mp hi).2,by linarith [(abs_le.mp lo).1]⟩

def brake (p : Plant) (b : Band) := if 0 ≤ b.mid then -p.U else p.U

theorem backup_fits (r : Rated p N) {b : Band} (rad : b.rad = errorAt p N) :
    |brake p b| ≤ p.U ∧ Fits p b (brake p b) := by
  have fall := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr r.authority) p.dt.le
  have up := min_le_left p.W (min (b.pos.q+b.pos.v) (b.mid+b.rad))
  have dn := min_le_left p.W (min (b.neg.q+b.neg.v) (-b.mid+b.rad))
  have up' : b.up p.W ≤ b.mid+b.rad := (min_le_right _ _).trans (min_le_right _ _)
  have dn' : b.dn p.W ≤ -b.mid+b.rad := (min_le_right _ _).trans (min_le_right _ _)
  change b.up p.W ≤ p.W at up
  change b.dn p.W ≤ p.W at dn
  unfold brake
  split
  · exact ⟨by rw [abs_neg,abs_of_nonneg r.uc], by unfold Fits; constructor <;> linarith [r.room]⟩
  · exact ⟨(abs_of_nonneg r.uc).le, by unfold Fits; constructor <;> linarith [r.room]⟩

theorem certified_slot (r : Rated p N) (s : Slot p x u) (hu : |u| ≤ p.U)
    (iv : |x.v 0| ≤ p.V) (iq : |x.q 0| ≤ p.W) (iz : |x.z 0| ≤ p.W)
    {b : Band} (c : Contains b (x.q 0) (x.v 0)) (f : Fits p b u)
    (ht : t ∈ Icc 0 p.h) : |x.q t| ≤ p.W ∧ |x.z t| ≤ p.W := by
  have hi : x.z 0 ≤ b.up p.W := le_min (abs_le.mp iz).2 (le_min
    (add_le_add c.qp c.vp) (by unfold Arc.z; linarith [(abs_le.mp c.z).2]))
  have lo : -x.z 0 ≤ b.dn p.W := le_min (neg_le.mpr (abs_le.mp iz).1) (le_min
    (by unfold Arc.z; linarith [c.qn,c.vn]) (by unfold Arc.z; linarith [(abs_le.mp c.z).1]))
  have side (y a : ℝ) (iy : y ≤ p.W) (ey : y + a*p.h ≤ p.W)
      (i : ℝ) (di : i ∈ Icc 0 p.h) : y + a*i ≤ p.W := by
    rcases le_total 0 a with e | e
    · linarith [mul_le_mul_of_nonneg_left di.2 e]
    · linarith [mul_nonpos_of_nonpos_of_nonneg e di.1]
  have zs (i : ℝ) (di : i ∈ Icc 0 p.h) : |x.z i| ≤ p.W := by
    have d := abs_le.mp (sliding_tube r s hu iv di)
    have a := side (x.z 0) (u+p.R) (abs_le.mp iz).2 (by linarith [f.1]) i di
    have b' := side (-x.z 0) (-u+p.R) (neg_le.mpr (abs_le.mp iz).1)
      (by linarith [f.2]) i di
    rw [abs_le]
    constructor <;> linarith
  have pos (y : Arc) (m : Motion p.h y) (start : y.q 0 ≤ p.W)
      (bd : ∀ i ∈ Icc 0 p.h, y.q i + y.v i ≤ p.W) : y.q t ≤ p.W := by
    apply anti_compare (F := fun z => p.W-z) (w := fun _ => p.W) (b := fun _ => 0)
      (fun _ _ e => sub_le_sub_left e _) m.cq continuousOn_const m.dq
      (fun j _ => (hasDerivAt_const j _).hasDerivWithinAt) start _ (by intros; simp) ht
    intro i di
    linarith [bd i ⟨di.1,di.2.le⟩]
  have neg := pos _ (reflected s).toMotion (neg_le.mpr (abs_le.mp iq).1) (by
    intro i di
    change -x.q i + -x.v i ≤ p.W
    have a := (abs_le.mp (zs i di)).1
    unfold Arc.z at a
    linarith)
  exact ⟨abs_le.mpr ⟨neg_le.mp neg,pos x s.toMotion (abs_le.mp iq).2
    (fun i di => (abs_le.mp (zs i di)).2)⟩,zs t ht⟩

/- Grid two has a distinguished fresh state. M20 and the Python arena
   rotate the same 256 codes. A mismatch never authorizes learner work. -/
def align (b : ℕ) := (b+1)%256

theorem byte_alignment (l h : ℕ) (lh : l ≤ h) (high : h ≤ 127)
    (narrow : h ≤ l+1) :
    align 255 = 0 ∧ align (l+h) = 1+l+h ∧
    align (l+h) / 2 = h ∧ (align (l+h)-1)/2 = l := by
  unfold align
  omega

theorem byte_bijection (a b : Fin 256) : align a.val = align b.val ↔ a = b := by
  rw [Fin.ext_iff]
  unfold align
  omega

def rne (z : ℤ) :=
  let r := z%33554432
  let q := z/33554432
  if 16777216 < r ∨ (r = 16777216 ∧ q%2 = 1) then q+1 else q

def ticks (z : ℤ) := max (-164) (min 164 (rne z))
def scale (p : Plant) (z : ℤ) := (ticks z : ℝ)*p.U/164
def bill (z : ℤ) : ℕ := 6*(ticks z).natAbs

/-- Exact inverse cells of the saturated converter. Both saturated outputs
    own their half-integer boundary since the command cap is even. -/
theorem q20_cells (z w : ℤ) :
    ticks z = w ↔
      (w = -164 ∧ z ≤ -5486149632) ∨ (w = 164 ∧ 5486149632 ≤ z) ∨
      (-164 < w ∧ w < 164 ∧ (z-33554432*w).natAbs ≤ 16777216 ∧
       ((z-33554432*w).natAbs = 16777216 → w%2 = 0)) := by
  unfold ticks rne
  dsimp only
  split <;> omega

theorem scaled_cap (p : Plant) (z : ℤ) (hp : 0 ≤ p.U) : |scale p z| ≤ p.U := by
  have a : -164 ≤ ticks z ∧ ticks z ≤ 164 := by unfold ticks; omega
  have l : (-164:ℝ) ≤ (ticks z : ℝ) := by exact_mod_cast a.1
  have d : (ticks z : ℝ) ≤ 164 := by exact_mod_cast a.2
  unfold scale
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right l hp,mul_le_mul_of_nonneg_right d hp]

structure Frame where
  dot : ℤ
  full : ℕ
  low : ℕ
  pulse : ℕ
  stamp : ℕ
  cycles : ℕ
  arena : Fin 256
  published : Bool

structure Input where
  frame : Frame
  epoch : ℕ
  firstUnused : ℕ
  guardCode : Fin 256
  funds : ℕ

def Ready (n : ℕ) (i : Input) : Prop :=
  i.frame.published = true ∧ i.frame.full = i.epoch ∧ i.frame.low = i.epoch%256 ∧
  i.firstUnused ≤ n ∧ i.frame.pulse = n ∧ i.frame.stamp = n ∧ i.frame.cycles ≤ 76000 ∧
  align i.frame.arena.val = i.guardCode.val ∧ i.guardCode.val ≠ 0 ∧
  i.frame.dot.natAbs ≤ 68719476736 ∧ bill i.frame.dot ≤ i.funds

structure Packet where
  u : ℝ
  debit : ℕ
  live : Bool

def backup (p : Plant) (b : Band) : Packet := ⟨brake p b,0,false⟩

open scoped Classical in
def issue (p : Plant) (b : Band) (n : ℕ) (i : Input) : Packet :=
  if Ready n i ∧ Fits p b (scale p i.frame.dot) then
    ⟨scale p i.frame.dot, bill i.frame.dot, true⟩
  else backup p b

theorem issue_exact (p : Plant) (b : Band) (n : ℕ) (i : Input) :
    (issue p b n i).live = true ↔ Ready n i ∧ Fits p b (scale p i.frame.dot) := by
  unfold issue
  split <;> simp_all [backup]

theorem stale_brakes (p : Plant) (b : Band) (n : ℕ) (i : Input) (no : ¬Ready n i) :
    issue p b n i = backup p b := by
  simp [issue,no]

theorem issue_safe (r : Rated p N) {b : Band} (rad : b.rad = errorAt p N)
    (n : ℕ) (i : Input) :
    |(issue p b n i).u| ≤ p.U ∧ Fits p b (issue p b n i).u ∧
    (issue p b n i).debit ≤ i.funds := by
  unfold issue
  split
  · next yes =>
      refine ⟨scaled_cap _ _ r.uc,yes.2,?_⟩
      have H := yes.1
      unfold Ready at H
      exact H.2.2.2.2.2.2.2.2.2.2
  · exact ⟨(backup_fits r rad).1,(backup_fits r rad).2,Nat.zero_le _⟩

/-- Initial FIFO is checked from its original acquisition. The recurring
    branch has no authority over earlier slots, even on a generation change. -/
structure Closed (s : Stream p) (N : ℕ) (input : ℕ → Input) : Prop where
  boot : ∀ j < N, |s.cmd j| ≤ p.U ∧ Fits p (predict s 0 j) (s.cmd j)
  fifo : ∀ n, s.cmd (n+N) = (issue p (predict s n N) n (input n)).u

variable {s : Stream p} {input : ℕ → Input}

theorem closed_cap (r : Rated p N) (cl : Closed s N input) (i : ℕ) : |s.cmd i| ≤ p.U := by
  rcases lt_or_ge i N with e | e
  · exact (cl.boot i e).1
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' e
    rw [cl.fifo]
    exact (issue_safe r (forecast_radius s n N) n (input n)).1

theorem backup_invariant (r : Rated p N) (cl : Closed s N input) (j : ℕ)
    (ht : t ∈ Icc 0 p.h) : |(s.body j).q t| ≤ p.W ∧ |(s.body j).z t| ≤ p.W := by
  have cap := closed_cap r cl
  have cert (i : ℕ) : ∃ b, Contains b ((s.body i).q 0) ((s.body i).v 0) ∧ Fits p b (s.cmd i) := by
    rcases lt_or_ge i N with e | e
    · have a := (queue_sound s r cap 0 i).1
      rw [Nat.zero_add] at a
      exact ⟨_,a,(cl.boot i e).2⟩
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' e
      have a := queue_sound s r cap n N
      rw [cl.fifo]
      exact ⟨_,a.1,(issue_safe r a.2.1 n (input n)).2.1⟩
  induction j generalizing t with
  | zero =>
    obtain ⟨_,c,f⟩ := cert 0
    exact certified_slot r (s.slot 0) (cap 0) s.iv s.iq s.iz c f ht
  | succ j ih =>
    obtain ⟨_,c,f⟩ := cert (j+1)
    have pre := ih (t := p.h) ⟨p.dt.le,le_rfl⟩
    have v := (queue_sound s r cap j 1).2.2
    exact certified_slot r (s.slot _) (cap _) v (by rw [s.jq]; exact pre.1)
      (by rw [Arc.z,s.jq,s.jv]; exact pre.2) c f ht

/-- A fixed positive slot covers every nonnegative real time. The arbitrary
    input stream includes history-dependent learners, cuts, and total silence. -/
theorem q20_queue_refines_physical_box (r : Rated p N) (cl : Closed s N input)
    (time : ℝ) (ht : 0 ≤ time) :
    ∃ n : ℕ, ∃ t ∈ Ico 0 p.h, time = n*p.h+t ∧
      |(s.body n).q t| ≤ p.W ∧ |(s.body n).z t| ≤ p.W ∧ |(s.body n).v t| ≤ p.V := by
  let n := ⌊time/p.h⌋₊
  have le : (n:ℝ)*p.h ≤ time := (le_div_iff₀ p.dt).mp (Nat.floor_le (div_nonneg ht p.dt.le))
  have lt : time < ((n:ℝ)+1)*p.h := (div_lt_iff₀ p.dt).mp (Nat.lt_floor_add_one _)
  have h : time-n*p.h ∈ Ico 0 p.h := ⟨by linarith,by linarith⟩
  have ic : time-n*p.h ∈ Icc 0 p.h := ⟨h.1,h.2.le⟩
  have a := backup_invariant r cl n ic
  have cap := closed_cap r cl
  exact ⟨n,_,h,by ring,a.1,a.2,
    speed_bound r (s.slot n) (cap n) (queue_sound s r cap n 0).2.2 ic⟩

def spent (pay : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => spent pay n + pay n

theorem reserve_once (p : Plant) (b : ℕ → Band) (i : ℕ → Input)
    (initial : ℕ) (start : (i 0).funds = initial)
    (step : ∀ n, (i (n+1)).funds = (i n).funds - (issue p (b n) n (i n)).debit)
    (n : ℕ) : (i n).funds + spent (fun j => (issue p (b j) j (i j)).debit) n = initial := by
  induction n with
  | zero => simpa [spent] using start
  | succ n ih =>
    have cost : (issue p (b n) n (i n)).debit ≤ (i n).funds := by
      unfold issue
      split
      · next yes => exact yes.1.2.2.2.2.2.2.2.2.2.2
      · exact Nat.zero_le _
    rw [step,spent]
    omega

/-- A packet issued strictly before cut K can still actuate at K+N-1,
    and at no later slot. Charge remains in the issue ledger. -/
theorem cut_residence (K N j : ℕ) :
    (∃ i < K, j = i+N) ↔ N ≤ j ∧ j < K+N := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨j-N,by omega,by omega⟩

/- Known positive drag permits an exact reach oracle. The interval branch
   above never relies on a floating-point exponential for authorization. -/
def velocity (k A V t : ℝ) := A/k+(V-A/k)*Real.exp (-k*t)
def damp (k A Q V : ℝ) : Arc :=
  ⟨fun t => Q+(V+A*t-velocity k A V t)/k,velocity k A V,
    fun t => A-k*velocity k A V t⟩

variable {k A B : ℝ}

theorem damped_solution (hk : 0 < k) (A Q V h : ℝ) :
    Motion h (damp k A Q V) ∧ (damp k A Q V).q 0 = Q ∧ (damp k A Q V).v 0 = V := by
  have dv (i : ℝ) : HasDerivAt (velocity k A V) (A-k*velocity k A V i) i := by
    unfold velocity
    convert ((((hasDerivAt_id' i).const_mul (-k)).exp).const_mul (V-A/k)).const_add (A/k) using 1
    field_simp
    ring
  have dq (i : ℝ) : HasDerivAt (damp k A Q V).q (velocity k A V i) i := by
    change HasDerivAt (fun t => Q+(V+A*t-velocity k A V t)/k) _ i
    convert (((((hasDerivAt_id' i).const_mul A).const_add V).sub (dv i)).div_const k).const_add Q using 1
    field_simp
    ring
  refine ⟨⟨fun i _ => (dq i).continuousAt.continuousWithinAt,
    fun i _ => (dv i).continuousAt.continuousWithinAt,
    fun i _ => (dq i).hasDerivWithinAt, fun i _ => (dv i).hasDerivWithinAt⟩,?_⟩
  simp [damp,velocity]

theorem damped_reach (hk : 0 < k) (m : Motion h x) (iq : x.q 0 ≤ Q) (iv : x.v 0 ≤ V)
    (load : ∀ i ∈ Ico 0 h, x.a i ≤ A-k*x.v i) (ht : t ∈ Icc 0 h) :
    x.q t ≤ (damp k A Q V).q t ∧ x.v t ≤ velocity k A V t := by
  obtain ⟨d,q,v⟩ := damped_solution hk A Q V h
  have vel (i : ℝ) (hi : i ∈ Icc 0 h) : x.v i ≤ (damp k A Q V).v i :=
    anti_compare (F := fun z => A-k*z)
      (fun _ _ e => sub_le_sub_left (mul_le_mul_of_nonneg_left e hk.le) _)
      m.cv d.cv m.dv d.dv (iv.trans_eq v.symm) load (fun _ _ => le_rfl) hi
  exact ⟨image_le_of_deriv_right_le_deriv_boundary m.cq m.dq (iq.trans_eq q.symm) d.cq
    d.dq (fun i hi => vel i ⟨hi.1,hi.2.le⟩) ht,vel t ht⟩

def turn (k B V : ℝ) := Real.log (1+k*V/B)/k
def peak (k B Q V : ℝ) := Q+(V-B*turn k B V)/k

theorem timed_stop (hk : 0 < k) (hb : 0 < B) (hv : 0 ≤ V) (Q : ℝ) :
    0 ≤ turn k B V ∧ velocity k (-B) V (turn k B V) = 0 ∧
    (damp k (-B) Q V).q (turn k B V) = peak k B Q V ∧
    ∀ t, (damp k (-B) Q V).q t ≤ peak k B Q V := by
  have one : 1 ≤ 1+k*V/B := le_add_of_nonneg_right (by positivity)
  have e : Real.exp (k*turn k B V) = 1+k*V/B := by
    rw [turn,mul_div_cancel₀ _ hk.ne',Real.exp_log (by linarith)]
  have eq (i : ℝ) :
      k * velocity k (-B) V i = B * (Real.exp (k*turn k B V + -k*i) - 1) := by
    rw [Real.exp_add,e,velocity]
    field_simp
    ring
  have stop : velocity k (-B) V (turn k B V) = 0 := by
    have z := eq (turn k B V)
    rw [neg_mul,add_neg_cancel,Real.exp_zero] at z
    exact (mul_eq_zero.mp (by linarith : k * velocity k (-B) V (turn k B V) = 0)).resolve_left hk.ne'
  refine ⟨div_nonneg (Real.log_nonneg one) hk.le,stop,?_,?_⟩
  · simp [damp,peak,stop,sub_eq_add_neg]
  · intro i
    change Q+(V+ -B*i-velocity k (-B) V i)/k ≤ Q+(V-B*turn k B V)/k
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ hk.le
    apply le_of_mul_le_mul_left _ hk
    linarith only [eq i,mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (k*turn k B V + -k*i)) hb.le]

theorem damped_peak_iff_viable (hk : 0 < k) (hb : 0 < B) (hv : 0 ≤ V) (Q W : ℝ) :
    (∀ (y : Arc) (H : ℝ), Motion H y → y.q 0 ≤ Q → y.v 0 ≤ V →
      (∀ i ∈ Ico 0 H, y.a i ≤ -B-k*y.v i) → ∀ i ∈ Icc 0 H, y.q i ≤ W) ↔
    peak k B Q V ≤ W := by
  obtain ⟨nn,_,eq,bd⟩ := timed_stop hk hb hv Q
  constructor
  · intro safe
    obtain ⟨m,q,v⟩ := damped_solution hk (-B) Q V (turn k B V)
    rw [← eq]
    exact safe _ _ m q.le v.le (fun _ _ => le_rfl) _ ⟨nn,le_rfl⟩
  · intro ok y H m q v law i hi
    exact (damped_reach hk m q v law hi).1.trans ((bd i).trans ok)

/-- A held adverse force at the wall defeats passive on-miss handling even
    with drag. The same arc results from a blind positive queue after a cut. -/
theorem passive_countermodel :
    Motion 1 (damp 1 1 1 0) ∧ (damp 1 1 1 0).q 0 = 1 ∧
    (damp 1 1 1 0).v 0 = 0 ∧ 1 < (damp 1 1 1 0).q 1 := by
  obtain ⟨m,q,v⟩ := damped_solution (k := 1) (by norm_num) 1 1 0 1
  exact ⟨m,q,v,by norm_num [damp,velocity]; linarith [Real.exp_pos (-1)]⟩

theorem interior_countermodel :
    Motion 2 (damp 1 (-1) 0 1) ∧ (damp 1 (-1) 0 1).q 0 = 0 ∧
    (damp 1 (-1) 0 1).q 2 < 0 ∧ 0 < (damp 1 (-1) 0 1).q (Real.log 2) ∧
    Real.log 2 ∈ Ioo (0:ℝ) 2 := by
  obtain ⟨m,q,_⟩ := damped_solution (k := 1) (by norm_num) (-1) 0 1 2
  have k := (timed_stop (k := 1) (B := 1) (V := 1) (by norm_num) (by norm_num)
    (by norm_num) 0).2.2.1
  norm_num [peak,turn] at k
  have lt : Real.log 2 < 1 := by linarith [Real.log_lt_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) (by norm_num)]
  refine ⟨m,q,?_,by linarith,Real.log_pos (by norm_num),by linarith⟩
  norm_num [damp,velocity]
  linarith [Real.exp_pos (-2)]

/- Numerical chart. Actual mass and drag may vary independently even within
   a slot. At 1 ms per slot, 20 queued commands precede the new command. -/
def lab : Plant :=
  ⟨1,11/10,1,11/10,3/10,2,23/10,73/100,1,1/1000,1/1000,1/100,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem lab_rated : Rated lab 20 := by
  constructor
  · intro a ha
    norm_num [top,force,lab,abs_le] at ha ⊢
    constructor <;> linarith
  · intro a v b ha hv load
    obtain ⟨m,hm,c,hc,d,hd,e⟩ := load
    norm_num [lab,mem_Icc] at hm hc hd ha hv ⊢
    have dm : |1-m| ≤ 1/10 := by rw [abs_le]; constructor <;> linarith
    have dc : |m-c| ≤ 1/10 := by rw [abs_le]; constructor <;> linarith
    have eq : m*(v+b-a) = (1-m)*a+(m-c)*v+d := by linarith
    have z := mul_le_mul_of_nonneg_right hm.1 (abs_nonneg (v+b-a))
    rw [one_mul,← abs_of_pos (show 0 < m by linarith),← abs_mul,eq] at z
    apply z.trans
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) hd).trans
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul dm ha (abs_nonneg _) (by norm_num),
      mul_le_mul dc hv (abs_nonneg _) (by norm_num)]
  · norm_num [lab]
  · norm_num [lab]
  · norm_num [errorAt,lab]

def good (n : ℕ) : Input :=
  ⟨⟨536870912,257,1,n,n,76000,⟨2,by decide⟩,true⟩,257,n,⟨3,by decide⟩,96⟩

theorem bus_witness :
    Ready 42 (good 42) ∧ ticks 536870912 = 16 ∧ bill 536870912 = 96 ∧
    ticks (-83886080) = -2 ∧ ticks 117440512 = 4 ∧
    ticks 5486149631 = 163 ∧ ticks 5486149632 = 164 ∧
    align 255 = 0 ∧ align 254 = 255 ∧
    (∃ i < 7, 26 = i+20) ∧ ¬(∃ i < 7, 27 = i+20) := by
  rw [cut_residence,cut_residence]
  unfold Ready
  decide

theorem bus_countermodel (b : Band) :
    let i := good 42
    let old := {i with frame := {i.frame with full := 1}}
    let late := {i with frame := {i.frame with cycles := 76001}}
    old.frame.full%256 = i.epoch%256 ∧ issue lab b 42 old = backup lab b ∧
    issue lab b 42 late = backup lab b ∧
    issue lab b 43 i = backup lab b ∧
    issue lab b 42 {i with funds := 95} = backup lab b ∧
    issue lab b 42 {i with guardCode := ⟨2,by decide⟩} = backup lab b := by
  dsimp only
  refine ⟨by decide,stale_brakes _ _ _ _ ?_,stale_brakes _ _ _ _ ?_,
    stale_brakes _ _ _ _ ?_,stale_brakes _ _ _ _ ?_,stale_brakes _ _ _ _ ?_⟩ <;>
    unfold Ready <;> decide

theorem zero_room_countermodel :
    let b : Band := ⟨⟨1,0⟩,⟨1,0⟩,0,1⟩
    b.up lab.W = 1 ∧ b.dn lab.W = 1 ∧ ∀ u, ¬ Fits lab b u := by
  norm_num [Fits,Band.up,Band.dn,lab]
  intros
  linarith

/-- A moving trajectory with nonzero force and disturbance, a nonempty FIFO,
    and a successful actuator strobe every millisecond. Each slot has its own
    funded request. The no-refill theorem applies separately to finite fuel. -/
def seedV (n : ℕ) := Real.exp (-(n:ℝ)*lab.h)
def track (n : ℕ) := damp 1 0 (1/2-seedV n) (seedV n)

theorem track_init (n : ℕ) :
    (track n).q 0 = 1/2-seedV n ∧ (track n).v 0 = seedV n :=
  (damped_solution (k := 1) (by norm_num) 0 (1/2-seedV n) (seedV n) lab.h).2

theorem track_step (n : ℕ) :
    (track n).q lab.h = 1/2-seedV (n+1) ∧ (track n).v lab.h = seedV (n+1) := by
  have e : seedV (n+1) = seedV n * Real.exp (-lab.h) := by
    unfold seedV
    rw [← Real.exp_add,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  rw [e]
  simp [track,damp,velocity]

def moving : Stream lab where
  body := track
  cmd := fun _ => 8/41
  y := fun n => 1/2-seedV n
  z := seedV
  slot := by
    intro n
    refine ⟨(damped_solution (k := 1) (by norm_num) 0 _ _ _).1,?_⟩
    intro i _
    refine ⟨1,by norm_num [lab,mem_Icc],1,by norm_num [lab,mem_Icc],
      -8/41,by norm_num [lab],?_⟩
    simp only [track,damp]
    ring
  jq := fun n => (track_init _).1.trans (track_step n).1.symm
  jv := fun n => (track_init _).2.trans (track_step n).2.symm
  sense := by intro n; rw [(track_init n).1,(track_init n).2]; norm_num [lab]
  iq := by rw [(track_init 0).1]; norm_num [seedV,lab]
  iz := by rw [Arc.z,(track_init 0).1,(track_init 0).2]; norm_num [seedV,lab]
  iv := by rw [(track_init 0).2]; norm_num [seedV,lab]

theorem moving_fit (n j : ℕ) (hj : j ≤ 20) : Fits lab (predict moving n j) (8/41) := by
  have mid : (predict moving n j).mid = 1/2+j*((8/41)*lab.h) := by
    clear hj
    induction j with
    | zero =>
      rw [predict]
      change 1/2-seedV n+seedV n = _
      push_cast
      ring
    | succ j ih =>
      rw [predict]
      change (predict moving n j).mid + 8/41*lab.h = _
      rw [ih]
      push_cast
      ring
  have rad := forecast_radius moving n j
  have bound : (j : ℝ) ≤ 20 := by exact_mod_cast hj
  let b := predict moving n j
  have a : b.up lab.W ≤ b.mid+b.rad := (min_le_right _ _).trans (min_le_right _ _)
  have d : b.dn lab.W ≤ -b.mid+b.rad := (min_le_right _ _).trans (min_le_right _ _)
  change b.mid = _ at mid
  change b.rad = _ at rad
  change Fits lab b _
  rw [mid,rad] at a d
  unfold Fits
  norm_num [lab,errorAt] at a d ⊢
  constructor <;> linarith

theorem moving_closed : Closed moving 20 good := by
  have rd (n : ℕ) : Ready n (good n) := by
    simp [Ready,good,bill,ticks,rne,align]
  have sc (n : ℕ) : scale lab (good n).frame.dot = 8/41 := by
    norm_num [scale,good,lab,ticks,rne]
  constructor
  · intro j hj
    exact ⟨by change |(8:ℝ)/41| ≤ lab.U; norm_num [lab],moving_fit 0 j hj.le⟩
  · intro n
    rw [issue,ite_eq_left ⟨rd n,by rw [sc]; exact moving_fit n 20 le_rfl⟩]
    exact (sc n).symm

theorem forever_witness (time : ℝ) (ht : 0 ≤ time) :
    (moving.body 0).v 0 = 1 ∧ moving.cmd 20 = 8/41 ∧
    ∃ n : ℕ, ∃ t ∈ Ico 0 lab.h, time = n*lab.h+t ∧
      |(moving.body n).q t| ≤ lab.W ∧ |(moving.body n).z t| ≤ lab.W ∧
      |(moving.body n).v t| ≤ lab.V := by
  exact ⟨(track_init 0).2.trans (by norm_num [seedV]),rfl,
    q20_queue_refines_physical_box lab_rated moving_closed time ht⟩

/-- At rest on the wall a stale command of zero already loses in one lab
    slot. At this same observation the independent negative brake is feasible. -/
theorem stale_wall_witness :
    Slot lab (damp 1 (3/10) 1 0) 0 ∧
    1 < (damp 1 (3/10) 1 0).q lab.h ∧
    ¬ Fits lab (observe lab 1 0) 0 ∧ Fits lab (observe lab 1 0) (-2) := by
  refine ⟨⟨(damped_solution (k := 1) (by norm_num) _ _ _ _).1,?_⟩,?_,?_⟩
  · intro i _
    refine ⟨1,by norm_num [lab,mem_Icc],1,by norm_num [lab,mem_Icc],
      3/10,by norm_num [lab],?_⟩
    simp only [damp]
    ring
  · have e := Real.add_one_lt_exp (neg_ne_zero.mpr lab.dt.ne')
    simp only [damp,velocity,div_one,neg_one_mul]
    linarith
  · norm_num [Fits,Band.up,Band.dn,observe,lab]

theorem predictor_countermodel :
    top lab 0 (-1) = 7/5 ∧ top lab (-2) 1 = -27/11 ∧
    top lab (-2) 1 < top lab (-2) (1 + top lab (-2) 1*lab.h) ∧
    0 < slope lab (-2) 1 - top lab (-2) 1 := by
  norm_num [top,force,slope,bottomV,lab]

def purge (rows : List (ℕ × ℤ)) : List ℕ → List (ℕ × ℤ)
  | [] => rows
  | k::ks => purge (rows.filter (fun r => r.1 != k)) ks

theorem hot_cold (rows : List (ℕ × ℤ)) (cuts : List ℕ) :
    purge rows cuts = rows.filter (fun r => decide (r.1 ∉ cuts)) := by
  induction cuts generalizing rows with
  | nil => simp [purge]
  | cons k ks ih =>
    rw [purge,ih,List.filter_filter]
    congr 1
    funext r
    apply Bool.eq_iff_iff.mpr
    simp [and_comm]

theorem excision_order (rows : List (ℕ × ℤ)) (a b : List ℕ) (ab : a.Perm b) :
    purge rows a = purge rows b := by
  rw [hot_cold,hot_cold]
  congr 1
  funext r
  simp only [ab.mem_iff]

theorem survivor_witness :
    purge [(1,7),(2,-3),(3,8),(4,21)] [3,1,3] = [(2,-3),(4,21)] ∧
    purge [(1,7),(2,-3),(3,8),(4,21)] [1,3] = [(2,-3),(4,21)] ∧
    (96:ℕ)-96+96 = 96 ∧ (96:ℕ)-96+96+96 ≠ 96 := by decide

theorem after_cut (cl : Closed s N input) (K : ℕ)
    (off : ∀ n, K ≤ n → (input n).frame.published = false)
    (j : ℕ) (cleared : K+N ≤ j) :
    s.cmd j = brake p (predict s (j-N) N) ∧
    (issue p (predict s (j-N) N) (j-N) (input (j-N))).debit = 0 := by
  have no : ¬Ready (j-N) (input (j-N)) := by
    intro yes
    have a := yes.1
    rw [off _ (by omega)] at a
    contradiction
  have a : s.cmd j = (issue p (predict s (j-N) N) (j-N) (input (j-N))).u := by
    have eq := cl.fifo (j-N)
    rw [Nat.sub_add_cancel (show N ≤ j by omega)] at eq
    exact eq
  rw [a,stale_brakes _ _ _ _ no]
  exact ⟨rfl,rfl⟩

theorem wall_pulse_witness :
    issue lab (observe lab 1 0) 42 (good 42) = ⟨-2,0,false⟩ ∧
    issue lab (observe lab (-1) 0) 42 {good 42 with funds := 0} = ⟨2,0,false⟩ := by
  have no : ¬ Fits lab (observe lab 1 0) (scale lab (good 42).frame.dot) := by
    norm_num [Fits,Band.up,Band.dn,observe,scale,good,ticks,rne,lab]
  have nf : ¬ Ready 42 {good 42 with funds := 0} := by unfold Ready; decide
  rw [stale_brakes _ _ _ _ nf]
  rw [issue,ite_eq_right (fun h => no h.2)]
  norm_num [backup,brake,observe,lab]

/-- Exact positive-drag queue-to-brake composition. First hold a known
    outward load bound A for T, then switch to a guaranteed brake. -/
def queuedPeak (k A B Q V T : ℝ) :=
  peak k B ((damp k A Q V).q T) (velocity k A V T)

theorem damped_queue_iff (hk : 0 < k) (ha : 0 ≤ A) (hb : 0 < B) (hv : 0 ≤ V)
    {T : ℝ} (hT : 0 ≤ T) (Q W : ℝ) :
    (∀ y : Arc, Motion T y → y.q 0 ≤ Q → y.v 0 ≤ V →
      (∀ i ∈ Ico 0 T, y.a i ≤ A-k*y.v i) →
      (∀ i ∈ Icc 0 T, y.q i ≤ W) ∧
      (∀ (z : Arc) (H : ℝ), Motion H z → z.q 0 = y.q T → z.v 0 = y.v T →
        (∀ i ∈ Ico 0 H, z.a i ≤ -B-k*z.v i) → ∀ i ∈ Icc 0 H, z.q i ≤ W)) ↔
      queuedPeak k A B Q V T ≤ W := by
  have pos (i : ℝ) (hi : 0 ≤ i) : 0 ≤ velocity k A V i := by
    have a := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hi)
    unfold velocity
    linarith [mul_le_mul_of_nonneg_left a (div_nonneg ha hk.le),
      mul_nonneg hv (Real.exp_pos (-k*i)).le]
  obtain ⟨m,q,v⟩ := damped_solution hk A Q V T
  obtain ⟨nn,_,eq,_⟩ := timed_stop hk hb (pos T hT) ((damp k A Q V).q T)
  constructor
  · intro safe
    have tail := (safe _ m q.le v.le (fun _ _ => le_rfl)).2
    obtain ⟨f,b,c⟩ := damped_solution hk (-B) ((damp k A Q V).q T)
      (velocity k A V T) (turn k B (velocity k A V T))
    unfold queuedPeak
    rw [← eq]
    exact tail _ _ f b c (fun _ _ => le_rfl) _ ⟨nn,le_rfl⟩
  · intro ok y my qy vy law
    have endT := damped_reach hk my qy vy law (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)
    have tail := (damped_peak_iff_viable hk hb (pos T hT) ((damp k A Q V).q T) W).mpr ok
    constructor
    · intro i hi
      have back : -(damp k A Q V).q T ≤ -(damp k A Q V).q i := by
        apply image_le_of_deriv_right_le_deriv_boundary (a := i) (b := T)
          (f' := fun j => -(damp k A Q V).v j) (B := fun _ => -(damp k A Q V).q i)
          (B' := fun _ => 0) (m.cq.neg.mono (Icc_subset_Icc hi.1 le_rfl))
          (fun j hj => (m.dq j ⟨hi.1.trans hj.1,hj.2⟩).neg) le_rfl continuousOn_const
          (fun j _ => (hasDerivAt_const j _).hasDerivWithinAt) _ ⟨hi.2,le_rfl⟩
        exact fun j hj => neg_nonpos.mpr (pos j (hi.1.trans hj.1))
      obtain ⟨f,b,c⟩ := damped_solution hk (-B) ((damp k A Q V).q T)
        (velocity k A V T) 0
      have bd := tail _ _ f b.le c.le (fun _ _ => le_rfl) 0 ⟨le_rfl,le_rfl⟩
      rw [b] at bd
      exact (damped_reach hk my qy vy law hi).1.trans ((neg_le_neg_iff.mp back).trans bd)
    · intro z H mz qz vz l
      exact tail _ _ mz (qz.trans_le endT.1) (vz.trans_le endT.2) l

theorem delay_blind_countermodel :
    peak 1 1 0 1 < 1 ∧ (damp 1 1 0 1).q 1 = 1 ∧
    1 < queuedPeak 1 1 1 0 1 1 := by
  have lt := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) (by norm_num)
  have gt := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  norm_num [queuedPeak,damp,velocity,peak,turn]
  constructor <;> linarith

/-- The naive first-slope predictor really underestimates velocity on a
    realizable lab trajectory, even at a one millisecond horizon. -/
theorem frozen_slope_breach :
    let y := damp (10/11) (-17/11) 0 1
    Slot lab y (-2) ∧ y.v 0 = 1 ∧
    1 + top lab (-2) 1 * lab.h < y.v lab.h ∧
    y.v lab.h ≤ 1 + slope lab (-2) 1 * lab.h := by
  let y := damp (10/11) (-17/11) 0 1
  obtain ⟨m,q,v⟩ := damped_solution (k := 10/11) (by norm_num) (-17/11) 0 1 lab.h
  have s : Slot lab y (-2) := by
    refine ⟨m,?_⟩
    intro i _
    refine ⟨11/10,by norm_num [lab,mem_Icc],1,by norm_num [lab,mem_Icc],
      3/10,by norm_num [lab],?_⟩
    simp only [y,damp]
    ring
  refine ⟨s,v,?_,(predictor_sound s q.le v.le ⟨lab.dt.le,le_rfl⟩).2⟩
  have gt := Real.add_one_lt_exp (show (-1/1100:ℝ) ≠ 0 by norm_num)
  norm_num [top,force,damp,velocity,lab] at gt ⊢
  linarith

end

#print axioms damped_queue_iff
#print axioms delay_blind_countermodel
#print axioms frozen_slope_breach
#print axioms reflected
#print axioms support_bound
#print axioms support_attained
#print axioms top_anti
#print axioms anti_compare
#print axioms slot_supersolution
#print axioms predictor_sound
#print axioms speed_bound
#print axioms sliding_tube
#print axioms propagate
#print axioms queue_sound
#print axioms fits_iff
#print axioms backup_fits
#print axioms certified_slot
#print axioms byte_alignment
#print axioms byte_bijection
#print axioms q20_cells
#print axioms scaled_cap
#print axioms issue_exact
#print axioms stale_brakes
#print axioms issue_safe
#print axioms forecast_radius
#print axioms closed_cap
#print axioms backup_invariant
#print axioms q20_queue_refines_physical_box
#print axioms reserve_once
#print axioms cut_residence
#print axioms damped_solution
#print axioms damped_reach
#print axioms timed_stop
#print axioms damped_peak_iff_viable
#print axioms passive_countermodel
#print axioms interior_countermodel
#print axioms lab_rated
#print axioms bus_witness
#print axioms bus_countermodel
#print axioms zero_room_countermodel
#print axioms track_init
#print axioms track_step
#print axioms moving_fit
#print axioms moving_closed
#print axioms forever_witness
#print axioms stale_wall_witness
#print axioms predictor_countermodel
#print axioms hot_cold
#print axioms excision_order
#print axioms survivor_witness
#print axioms after_cut
#print axioms wall_pulse_witness
end Jubilee.V6M32
