/-! [PROVED] Standalone algebraic kernel. The model state may itself be a byte
stream, a tensor, or the entire decoder state. No regularity of the suffix is
required for the equality laws. See NeuroGenesisReal.lean for real derivatives. -/

set_option autoImplicit false

namespace NeuroGenesis

variable {X H Y : Type}

/-- [DESIGN SPEC] A precomputed gate, a residual update, and a frozen suffix. -/
def grown_eval (pre : X → H) (post : H → Y) (gate : X → Bool)
    (update : X → Int → H → H) (a : Int) (x : X) : Y :=
  post (if gate x then update x a (pre x) else pre x)

theorem grown_eval_eq_base_on_off_gate (pre : X → H) (post : H → Y)
    (gate : X → Bool) (update : X → Int → H → H) (a : Int) (x : X)
    (off : gate x = false) :
    grown_eval pre post gate update a x = post (pre x) := by
  simp [grown_eval, off]

theorem grown_eval_eq_base_at_init (pre : X → H) (post : H → Y)
    (gate : X → Bool) (update : X → Int → H → H)
    (zero : ∀ x h, update x 0 h = h) (x : X) :
    grown_eval pre post gate update 0 x = post (pre x) := by
  simp [grown_eval, zero]

def addFeature (feature : X → Int) (x : X) (a h : Int) : Int :=
  h + a * feature x

theorem addFeature_zero (feature : X → Int) (x : X) (h : Int) :
    addFeature feature x 0 h = h := by simp [addFeature]

/-- [PROVED] Arbitrary depth, arbitrary base sublayers, pointwise identity gates. -/
theorem stack_eq (steps : List (H → H × H)) (s : H)
    (same : ∀ step ∈ steps, ∀ h, (step h).1 = (step h).2) :
    steps.foldl (fun h f => (f h).1) s = steps.foldl (fun h f => (f h).2) s := by
  induction steps generalizing s with
  | nil => rfl
  | cons step tail ih =>
    simp only [List.foldl_cons]
    rw [same step (by simp) s]
    exact ih _ (fun f hf => same f (List.mem_cons_of_mem _ hf))

/-- [DESIGN SPEC] Squared output coordinate encoded by numerator and denominator.
    q = squared gain times squared coordinate, m = sum of squares, e = epsilon.
    Integer parameters suffice for the obstruction. -/
def rmsSq (d q m e : Nat) : Nat × Nat := (q * d, m + d * e)

def ratioEq (p q : Nat × Nat) : Prop := p.1 * q.2 = q.1 * p.2

/-- [PROVED] h = (1), zero-padded h' = (1,0), g = 1, epsilon = 1.
    The squared outputs are 1/2 and 2/3. -/
theorem rmsnorm_naive_width_expansion_drift :
    (rmsSq 1 1 1 1).2 > 0 ∧ (rmsSq 2 1 1 1).2 > 0 ∧
    ¬ ratioEq (rmsSq 1 1 1 1) (rmsSq 2 1 1 1) := by
  unfold ratioEq rmsSq
  decide

/-- [DESIGN SPEC] First jets over the integers, i.e. modulo t². -/
structure Jet where
  value : Int
  slope : Int

def mul (x y : Jet) : Jet :=
  ⟨x.value * y.value, x.slope * y.value + x.value * y.slope⟩

def residualJet (base target feature : Int) : Jet :=
  ⟨base - target, feature⟩

def squareLoss (base target feature : Int) : Jet :=
  let r := residualJet base target feature
  mul r r

theorem loss_slope (b y v : Int) :
    (squareLoss b y v).slope = v * (b - y) + (b - y) * v := rfl

theorem gradient_escape_at_zero :
    grown_eval (fun _ : Unit => 0) id (fun _ => true)
      (addFeature (fun _ => 1)) 0 () = 0 ∧
    (squareLoss 0 1 1).slope = -2 ∧ (squareLoss 0 1 1).slope ≠ 0 := by
  decide

theorem double_zero_blocks_first_order :
    (mul ⟨0, 1⟩ ⟨0, 1⟩).slope = 0 := by decide

/-- [PROVED] Feature collision, even for arbitrary nonlinear upper maps. -/
theorem collision_obstruction (cut : X → H) (label : X → Y) (x y : X)
    (same : cut x = cut y) (opposite : label x ≠ label y) (upper : H → Y) :
    ¬ (upper (cut x) = label x ∧ upper (cut y) = label y) := by
  intro both
  exact opposite (both.1.symm.trans ((congrArg upper same).trans both.2))

/-- [DESIGN SPEC] Opaque payloads, interpreted in a fixed enrollment order.
    No addition, associativity, invertibility or hash assumption on payloads. -/
structure UnitBytes where
  key : Nat
  payload : List UInt8

abbrev Bank := List UnitBytes

def excise (k : Nat) (b : Bank) : Bank := b.filter (fun u => u.key != k)

def hot (b : Bank) (ks : List Nat) : Bank := ks.foldl (fun s k => excise k s) b

def cold (b : Bank) (ks : List Nat) : Bank := b.filter (fun u => !(ks.contains u.key))

theorem hot_eq_cold (b : Bank) (ks : List Nat) : hot b ks = cold b ks := by
  induction ks generalizing b with
  | nil =>
    simp [hot, cold]
    exact (List.filter_eq_self.mpr (by simp)).symm
  | cons k ks ih =>
    change hot (excise k b) ks = _
    rw [ih]
    simp [excise, cold, List.filter_filter, Bool.not_or, Bool.and_comm]
    rfl

theorem cold_same_support (b : Bank) {xs ys : List Nat}
    (support : ∀ i, i ∈ xs ↔ i ∈ ys) : cold b xs = cold b ys := by
  unfold cold
  have eq : (fun u : UnitBytes => !(xs.contains u.key)) =
      (fun u : UnitBytes => !(ys.contains u.key)) := by
    funext u
    simp [support]
  rw [eq]

theorem excision_order_invariant (b : Bank) {xs ys : List Nat}
    (perm : xs.Perm ys) : hot b xs = hot b ys := by
  rw [hot_eq_cold, hot_eq_cold]
  exact cold_same_support b (fun _ => perm.mem_iff)

theorem excision_idempotent (b : Bank) (k : Nat) :
    hot b [k, k] = hot b [k] := by
  rw [hot_eq_cold, hot_eq_cold]
  exact cold_same_support b (by simp)

theorem excise_fresh_restores (b : Bank) (u : UnitBytes)
    (fresh : ∀ v ∈ b, v.key ≠ u.key) : excise u.key (b ++ [u]) = b := by
  unfold excise
  rw [List.filter_append]
  have keep : b.filter (fun v => v.key != u.key) = b := by
    exact List.filter_eq_self.mpr (fun v hv => by simp [fresh v hv])
  simp [keep]

theorem hot_eq_cold_bytes (serializeOrRun : Bank → List UInt8)
    (b : Bank) (ks : List Nat) :
    serializeOrRun (hot b ks) = serializeOrRun (cold b ks) :=
  congrArg serializeOrRun (hot_eq_cold b ks)

end NeuroGenesis

