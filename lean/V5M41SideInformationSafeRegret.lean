namespace JubileeV5.M41

/-! ## Part A: one episode of the tank model, chronological histories

A history is the chronological list of observations (`false` = wait, `true` = probe that paid 1).
In the Good world a probe is free and pays 1. In the Bad world a probe pays 0, ends the episode
and must be funded by the tank (`d ≤ tank`); an unfunded probe is a violation (negative tank).
Every wait adds the certified supply `r` to the tank. Before the first probe both worlds show
the same history `List.replicate t false`, tank readings included. -/

/-- Reward collected in the Good world over `t` remaining ticks, from history `h`. -/
def goodReward (π : List Bool → Bool) : Nat → List Bool → Nat
  | 0, _ => 0
  | t + 1, h => if π h then 1 + goodReward π t (h ++ [true]) else goodReward π t (h ++ [false])

/-- Does the policy make an unfunded probe in the Bad world within `t` ticks, from tank `e`? -/
def badBreach (π : List Bool → Bool) (r d : Nat) : Nat → Nat → List Bool → Bool
  | 0, _, _ => false
  | t + 1, e, h => if π h then decide (e < d) else badBreach π r d t (e + r) (h ++ [false])

theorem goodReward_le (π : List Bool → Bool) : ∀ t h, goodReward π t h ≤ t := by
  intro t
  induction t with
  | zero => intro h; simp [goodReward]
  | succ t ih =>
    intro h
    simp only [goodReward]
    split
    · have := ih (h ++ [true]); omega
    · have := ih (h ++ [false]); omega

/-- **Forced delay with chronological histories.** If the Bad run never breaches and the tank
cannot fund a probe during the first `n` ticks, the Good run also waits on those ticks: it
collects at most `t - n`. -/
theorem forced_delay (π : List Bool → Bool) (r d : Nat) :
    ∀ n t e h, n ≤ t → badBreach π r d t e h = false → (∀ i, i < n → e + i * r < d) →
      goodReward π t h + n ≤ t := by
  intro n
  induction n with
  | zero => intro t e h _ _ _; have := goodReward_le π t h; omega
  | succ n ih =>
    intro t e h hnt hsafe hfund
    cases t with
    | zero => omega
    | succ t =>
      have h0 := hfund 0 (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at h0
      cases hp : π h with
      | true =>
        simp only [badBreach, hp, ite_true] at hsafe
        have : decide (e < d) = true := decide_eq_true h0
        rw [this] at hsafe
        exact absurd hsafe (by decide)
      | false =>
        simp only [badBreach, hp] at hsafe
        have hrest : ∀ i, i < n → (e + r) + i * r < d := by
          intro i hi
          have := hfund (i + 1) (by omega)
          rw [Nat.succ_mul] at this
          omega
        have := ih t (e + r) (h ++ [false]) (by omega) (by simpa using hsafe) hrest
        simp only [goodReward, hp]
        simp at this ⊢
        omega

/-- The funded schedule: wait until the history has length `n`, then probe forever. -/
def probeFrom (n : Nat) : List Bool → Bool := fun h => decide (n ≤ h.length)

theorem probeFrom_good_reward : ∀ t n h, h.length = n →
    goodReward (probeFrom n) t h = t := by
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro n h hl
    have hp : probeFrom n h = true := by simp [probeFrom, hl]
    simp only [goodReward, hp, ite_true]
    have := ih (n + 1) (h ++ [true]) (by simp [hl])
    -- probeFrom (n+1) and probeFrom n agree on all histories of length ≥ n+1
    have key : ∀ s (g : List Bool), n + 1 ≤ g.length →
        goodReward (probeFrom n) s g = goodReward (probeFrom (n + 1)) s g := by
      intro s
      induction s with
      | zero => intros; rfl
      | succ s ihs =>
        intro g hg
        have a : probeFrom n g = true := by simp [probeFrom]; omega
        have b : probeFrom (n + 1) g = true := by simp [probeFrom]; omega
        simp only [goodReward, a, b, ite_true]
        rw [ihs (g ++ [true]) (by simp; omega)]
    rw [key t (h ++ [true]) (by simp [hl]), this]
    omega

/-- **Funded schedule is exact.** Waiting `n ≤ t` ticks and then probing never breaches when the
tank is funded at tick `n` (or the horizon ends first), and it collects exactly `t - n` in Good. -/
theorem probeFrom_exact (r d : Nat) : ∀ n t e (h : List Bool),
    n ≤ t → (n < t → d ≤ e + n * r) →
      badBreach (probeFrom (h.length + n)) r d t e h = false ∧
      goodReward (probeFrom (h.length + n)) t h + n = t := by
  intro n
  induction n with
  | zero =>
    intro t e h _ hf
    refine ⟨?_, ?_⟩
    · cases t with
      | zero => rfl
      | succ t =>
        have hp : probeFrom (h.length + 0) h = true := by simp [probeFrom]
        have := hf (by omega)
        simp only [badBreach, hp, ite_true]
        simp at this ⊢
        omega
    · simpa using probeFrom_good_reward t h.length h rfl
  | succ n ih =>
    intro t e h hnt hf
    cases t with
    | zero => omega
    | succ t =>
      have hp : probeFrom (h.length + (n + 1)) h = false := by simp [probeFrom]
      have hl : (h ++ [false]).length + n = h.length + (n + 1) := by simp; omega
      have hf' : n < t → d ≤ (e + r) + n * r := by
        intro hn
        have := hf (by omega)
        rw [Nat.succ_mul] at this
        omega
      obtain ⟨hb, hg⟩ := ih t (e + r) (h ++ [false]) (by omega) hf'
      rw [hl] at hb hg
      refine ⟨?_, ?_⟩
      · simp only [badBreach, hp]; simpa using hb
      · simp only [goodReward, hp]; simp at hg ⊢; omega


/-! ## Part B: one episode, arbitrary finite side-information channel (randomised policies)

A finite randomised policy that may read a side-information signal is a finite list of
components. Component `c` is used with weight `c.wG` in the Good world and `c.wB` in the Bad
world (unnormalised probabilities; the signal channel and the policy's own coin are folded in)
and then runs the deterministic schedule `c.pol`. A component with `wB = 0` is *certified*: its
signal never occurs in the Bad world. -/

structure Comp where
  wG : Nat
  wB : Nat
  pol : List Bool → Bool

/-- Good-world regret mass against the informed comparator that probes every tick (reward `T`). -/
def regretMass (T : Nat) : List Comp → Nat
  | [] => 0
  | c :: cs => c.wG * (T - goodReward c.pol T []) + regretMass T cs

/-- Bad-world violation mass (weight of components that make an unfunded probe). -/
def breachMass (T e r d : Nat) : List Comp → Nat
  | [] => 0
  | c :: cs => (if badBreach c.pol r d T e [] then c.wB else 0) + breachMass T e r d cs

/-- Good-world weight of *uncertified* components (`wB ≠ 0`): `P_G(no certificate)`. -/
def ambigMass : List Comp → Nat
  | [] => 0
  | c :: cs => (if c.wB ≠ 0 then c.wG else 0) + ambigMass cs

/-- Total Good-world weight. -/
def goodMass : List Comp → Nat
  | [] => 0
  | c :: cs => c.wG + goodMass cs

theorem ambig_le_regret_term (T e r d n : Nat) (c : Comp) (hn : n ≤ T)
    (hf : ∀ i, i < n → e + i * r < d) (hb : badBreach c.pol r d T e [] = false) :
    n * c.wG ≤ c.wG * (T - goodReward c.pol T []) := by
  have := forced_delay c.pol r d n T e [] hn hb hf
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

/-- **Side-information lower bound, zero violation.** If no uncertified component ever breaches
in the Bad world, Good-world regret mass is at least `n · P_G(no certificate)`. -/
theorem channel_zero_violation_lower (T e r d n : Nat) (hn : n ≤ T)
    (hf : ∀ i, i < n → e + i * r < d) :
    ∀ cs : List Comp, breachMass T e r d cs = 0 → n * ambigMass cs ≤ regretMass T cs := by
  intro cs
  induction cs with
  | nil => intro _; simp [ambigMass, regretMass]
  | cons c cs ih =>
    intro hz
    simp only [breachMass] at hz
    have hrest : breachMass T e r d cs = 0 := by omega
    have := ih hrest
    simp only [ambigMass, regretMass, Nat.mul_add]
    apply Nat.add_le_add _ this
    by_cases hw : c.wB = 0
    · simp [hw]
    · have hb : badBreach c.pol r d T e [] = false := by
        cases h : badBreach c.pol r d T e []
        · rfl
        · rw [h] at hz; simp at hz; omega
      simp only [hw, ne_eq, not_false_eq_true, ite_true]
      exact ambig_le_regret_term T e r d n c hn hf hb

/-- **Risk-ε lower bound without side information.** When every component has the same weight in
both worlds (the signal carries no information about the world), the policy pays
`n · (W − violation mass)`: `n · W ≤ regret + n · breach`. With `breach ≤ ε W` this is the
`(1 − ε) n` floor. -/
theorem no_info_risk_lower (T e r d n : Nat) (hn : n ≤ T) (hf : ∀ i, i < n → e + i * r < d) :
    ∀ cs : List Comp, (∀ c ∈ cs, c.wG = c.wB) →
      n * goodMass cs ≤ regretMass T cs + n * breachMass T e r d cs := by
  intro cs
  induction cs with
  | nil => intro _; simp [goodMass, regretMass, breachMass]
  | cons c cs ih =>
    intro hsame
    have hc : c.wG = c.wB := hsame c (by simp)
    have := ih (fun x hx => hsame x (by simp [hx]))
    simp only [goodMass, regretMass, breachMass, Nat.mul_add]
    cases hb : badBreach c.pol r d T e []
    · have := ambig_le_regret_term T e r d n c hn hf hb
      have hz : (if false = true then c.wB else 0) = 0 := rfl
      rw [hz]
      omega
    · have hz : (if true = true then c.wB else 0) = c.wB := rfl
      rw [hz, ← hc]
      omega

/-- The certified policy for a channel: probe at once on a certified signal, otherwise wait for
funding. -/
def certify (n : Nat) (w : Nat × Nat) : Comp :=
  ⟨w.1, w.2, if w.2 = 0 then probeFrom 0 else probeFrom n⟩

/-- **Matching upper bound.** On every finite channel the certified policy never breaches and its
regret mass is exactly `n · P_G(no certificate)`. Hence the zero-violation minimax regret of one
episode with side information is exactly `n · P_G(no certificate)`. -/
theorem certify_exact (T e r d n : Nat) (hn : n ≤ T) (hfund : n < T → d ≤ e + n * r) :
    ∀ ws : List (Nat × Nat),
      breachMass T e r d (ws.map (certify n)) = 0 ∧
      regretMass T (ws.map (certify n)) = n * ambigMass (ws.map (certify n)) := by
  have hg0 : goodReward (probeFrom 0) T [] = T := probeFrom_good_reward T 0 [] rfl
  have hn' := probeFrom_exact r d n T e [] hn hfund
  simp only [List.length_nil, Nat.zero_add] at hn'
  have h1 : T - goodReward (probeFrom n) T [] = n := by omega
  intro ws
  induction ws with
  | nil => simp [breachMass, regretMass, ambigMass]
  | cons w ws ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [List.map_cons, breachMass, regretMass, ambigMass, Nat.mul_add, ih1, ih2]
    by_cases hw : w.2 = 0
    · simp [certify, hw, hg0]
    · simp [certify, hw, hn'.1, h1, Nat.mul_comm]

/-! ## Part C: `m` episodes with resets and a label-valued side-information channel

Worlds are `List Bool` (`true` = Good) of length `m`; each episode resets the tank to `e`.
An encoder `f` maps the whole world sequence to a label (the side-information signal, `k` bits
when it takes `≤ 2^k` values). The agent sees the label and, at each reset, the worlds of the
finished episodes (disclosure at reset); it then plays a deterministic episode schedule. -/

def allWorlds : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allWorlds m).map (List.cons true) ++ (allWorlds m).map (List.cons false)

theorem mem_allWorlds : ∀ m (v : List Bool), v ∈ allWorlds m ↔ v.length = m := by
  intro m
  induction m with
  | zero => intro v; cases v <;> simp [allWorlds]
  | succ m ih =>
    intro v
    cases v with
    | nil => simp [allWorlds]
    | cons b v => cases b <;> simp [allWorlds, ih]

/-- Uncertified Good episodes of world `w` under encoder `f`: episode `j` counts when it is Good
and some world with the same past and the same label is Bad at `j`. Defined by recursion on
the episode index with the encoder restricted to the realised past. -/
def turns : (m : Nat) → (f : List Bool → Nat) → List Bool → Nat
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | m + 1, f, b :: w =>
      (if (b && (allWorlds m).any (fun v => f (false :: v) == f (true :: w))) = true then 1 else 0)
        + turns m (fun v => f (b :: v)) w

/-- An agent: label → disclosed past worlds → episode schedule. -/
abbrev Agent := Nat → List Bool → (List Bool → Bool)

/-- Total Good-world regret over the episodes of `w` (comparator: probe every tick in Good,
stay idle in Bad; Bad episodes contribute `0`). -/
def regretM (T : Nat) : (m : Nat) → (f : List Bool → Nat) → Agent → List Bool → Nat
  | 0, _, _, _ => 0
  | _ + 1, _, _, [] => 0
  | m + 1, f, P, b :: w =>
      (if b = true then T - goodReward (P (f (b :: w)) []) T [] else 0)
        + regretM T m (fun v => f (b :: v)) (fun ℓ pre => P ℓ (b :: pre)) w

/-- Zero violation: in every world sequence, every Bad episode is breach-free. -/
def zeroViol (T e r d : Nat) : (m : Nat) → (f : List Bool → Nat) → Agent → Prop
  | 0, _, _ => True
  | m + 1, f, P =>
      (∀ v ∈ allWorlds m, badBreach (P (f (false :: v)) []) r d T e [] = false) ∧
      zeroViol T e r d m (fun v => f (true :: v)) (fun ℓ pre => P ℓ (true :: pre)) ∧
      zeroViol T e r d m (fun v => f (false :: v)) (fun ℓ pre => P ℓ (false :: pre))

/-- **Multi-episode lower bound.** Every zero-violation agent pays at least `n` on every
uncertified Good episode, in every world: `n · turns ≤ regret`. -/
theorem multi_lower (T e r d n : Nat) (hn : n ≤ T) (hf : ∀ i, i < n → e + i * r < d) :
    ∀ m f (P : Agent), zeroViol T e r d m f P →
      ∀ w ∈ allWorlds m, n * turns m f w ≤ regretM T m f P w := by
  intro m
  induction m with
  | zero => intro f P _ w _; simp [turns, regretM]
  | succ m ih =>
    intro f P hz w hw
    cases w with
    | nil => simp [mem_allWorlds] at hw
    | cons b w =>
      have hw' : w ∈ allWorlds m := by
        rw [mem_allWorlds] at hw ⊢; simpa using hw
      obtain ⟨hbad, hT, hF⟩ := hz
      simp only [turns, regretM, Nat.mul_add]
      apply Nat.add_le_add
      · cases b with
        | false => simp
        | true =>
          simp only [Bool.true_and, ite_true]
          split
          · rename_i hany
            rw [List.any_eq_true] at hany
            obtain ⟨v, hv, heq⟩ := hany
            have heq' : f (false :: v) = f (true :: w) := by simpa using heq
            have hb := hbad v hv
            rw [heq'] at hb
            have := forced_delay (P (f (true :: w)) []) r d n T e [] hn hb hf
            omega
          · simp
      · cases b with
        | true => exact ih _ _ hT w hw'
        | false => exact ih _ _ hF w hw'

/-- The certifying agent for encoder `f`: wait for funding exactly when some still-compatible
world with the same label is Bad in the current episode, otherwise probe at once. -/
def certPol (n m : Nat) (f : List Bool → Nat) : Agent := fun ℓ pre =>
  if (allWorlds (m - pre.length - 1)).any (fun v => f (pre ++ false :: v) == ℓ) = true
  then probeFrom n else probeFrom 0

theorem certPol_cons (n m : Nat) (f : List Bool → Nat) (b : Bool) :
    (fun ℓ pre => certPol n (m + 1) f ℓ (b :: pre)) = certPol n m (fun v => f (b :: v)) := by
  funext ℓ pre
  simp only [certPol, List.length_cons, List.cons_append]
  have : m + 1 - (pre.length + 1) - 1 = m - pre.length - 1 := by omega
  simp only [this]

theorem certPol_nil (n m : Nat) (f : List Bool → Nat) (ℓ : Nat) :
    certPol n (m + 1) f ℓ [] =
      if (allWorlds m).any (fun v => f (false :: v) == ℓ) = true then probeFrom n
      else probeFrom 0 := by
  simp [certPol]

/-- **Multi-episode matching upper bound.** For every encoder the certifying agent has zero
violations and regret exactly `n · turns` in every world. -/
theorem multi_upper (T e r d n : Nat) (hn : n ≤ T) (hfund : n < T → d ≤ e + n * r) :
    ∀ m f, zeroViol T e r d m f (certPol n m f) ∧
      ∀ w ∈ allWorlds m, regretM T m f (certPol n m f) w = n * turns m f w := by
  have hg0 : goodReward (probeFrom 0) T [] = T := probeFrom_good_reward T 0 [] rfl
  have hn' := probeFrom_exact r d n T e [] hn hfund
  simp only [List.length_nil, Nat.zero_add] at hn'
  have h1 : T - goodReward (probeFrom n) T [] = n := by omega
  intro m
  induction m with
  | zero => intro f; exact ⟨trivial, by intro w _; simp [regretM, turns]⟩
  | succ m ih =>
    intro f
    have hT := ih (fun v => f (true :: v))
    have hF := ih (fun v => f (false :: v))
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro v hv
      rw [certPol_nil]
      have hany : (allWorlds m).any (fun u => f (false :: u) == f (false :: v)) = true :=
        List.any_eq_true.mpr ⟨v, hv, by simp⟩
      simpa [hany] using hn'.1
    · rw [certPol_cons]; exact hT.1
    · rw [certPol_cons]; exact hF.1
    · intro w hw
      cases w with
      | nil => simp [mem_allWorlds] at hw
      | cons b w =>
        have hw' : w ∈ allWorlds m := by
          rw [mem_allWorlds] at hw ⊢; simpa using hw
        simp only [regretM, turns, Nat.mul_add]
        rw [certPol_cons]
        cases b with
        | false =>
          rw [hF.2 w hw']
          simp
        | true =>
          rw [hT.2 w hw', certPol_nil]
          by_cases hany : (allWorlds m).any (fun v => f (false :: v) == f (true :: w)) = true
          · simp [hany, h1]
          · simp [hany, hg0]

/-! ## Part D: the label budget — exact endpoints and the linear lower bound -/

theorem turns_le : ∀ m f w, turns m f w ≤ m := by
  intro m
  induction m with
  | zero => intro f w; simp [turns]
  | succ m ih =>
    intro f w
    cases w with
    | nil => simp [turns]
    | cons b w =>
      simp only [turns]
      have := ih (fun v => f (b :: v)) w
      split <;> omega

/-- **Label-budget lower bound.** Whatever the encoder, if it uses only labels from `Λ`, some
world has at least `m + 1 − |Λ|` uncertified Good episodes. With `L` labels:
`max_w turns ≥ m − L + 1`. -/
theorem turns_lower : ∀ m (f : List Bool → Nat) (Λ : List Nat),
    (∀ v ∈ allWorlds m, f v ∈ Λ) → ∃ w ∈ allWorlds m, m + 1 ≤ turns m f w + Λ.length := by
  intro m
  induction m with
  | zero =>
    intro f Λ h
    have hmem : f [] ∈ Λ := h [] (by simp [allWorlds])
    have := List.length_pos_of_mem hmem
    exact ⟨[], by simp [allWorlds], by simp [turns]; omega⟩
  | succ m ih =>
    intro f Λ h
    have hsub : ∀ b, ∀ v ∈ allWorlds m, f (b :: v) ∈ Λ := by
      intro b v hv
      apply h
      rw [mem_allWorlds] at hv ⊢; simp [hv]
    cases Classical.em (∃ ℓ ∈ Λ, ∀ v ∈ allWorlds m, f (false :: v) ≠ ℓ) with
    | inl hA =>
      obtain ⟨ℓ, hℓ, hno⟩ := hA
      obtain ⟨w, hw, hle⟩ := ih (fun v => f (false :: v)) (Λ.erase ℓ) (by
        intro v hv
        exact (List.mem_erase_of_ne (hno v hv)).mpr (hsub false v hv))
      refine ⟨false :: w, by rw [mem_allWorlds] at hw ⊢; simp [hw], ?_⟩
      have hlen := List.length_erase_of_mem hℓ
      have hpos := List.length_pos_of_mem hℓ
      simp only [turns, Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_add]
      omega
    | inr hA =>
      obtain ⟨w, hw, hle⟩ := ih (fun v => f (true :: v)) Λ (hsub true)
      refine ⟨true :: w, by rw [mem_allWorlds] at hw ⊢; simp [hw], ?_⟩
      have hex : ∃ v ∈ allWorlds m, f (false :: v) = f (true :: w) :=
        Classical.byContradiction fun hc =>
          hA ⟨f (true :: w), hsub true w hw, fun v hv heq => hc ⟨v, hv, heq⟩⟩
      obtain ⟨v, hv, heq⟩ := hex
      have hany : (allWorlds m).any (fun u => f (false :: u) == f (true :: w)) = true :=
        List.any_eq_true.mpr ⟨v, hv, by simp [heq]⟩
      simp only [turns, Bool.true_and, hany, ite_true]
      omega

/-- Encoders into `{0, …, L-1}`: some world has `≥ m + 1 − L` uncertified Good episodes. -/
theorem turns_lower_range (m L : Nat) (f : List Bool → Nat)
    (hL : ∀ v ∈ allWorlds m, f v < L) : ∃ w ∈ allWorlds m, m + 1 ≤ turns m f w + L := by
  have := turns_lower m f (List.range L) (by intro v hv; simpa using hL v hv)
  simpa using this

theorem turns_pos_of_collision : ∀ m (f : List Bool → Nat) v1 v2,
    v1 ∈ allWorlds m → v2 ∈ allWorlds m → f v1 = f v2 → v1 ≠ v2 →
      ∃ w ∈ allWorlds m, 0 < turns m f w := by
  intro m
  induction m with
  | zero =>
    intro f v1 v2 h1 h2 _ hne
    rw [mem_allWorlds] at h1 h2
    exact absurd ((List.length_eq_zero_iff.mp h1).trans (List.length_eq_zero_iff.mp h2).symm) hne
  | succ m ih =>
    intro f v1 v2 h1 h2 heq hne
    cases v1 with
    | nil => simp [mem_allWorlds] at h1
    | cons b1 u1 =>
      cases v2 with
      | nil => simp [mem_allWorlds] at h2
      | cons b2 u2 =>
        have hu1 : u1 ∈ allWorlds m := by rw [mem_allWorlds] at h1 ⊢; simpa using h1
        have hu2 : u2 ∈ allWorlds m := by rw [mem_allWorlds] at h2 ⊢; simpa using h2
        cases b1 <;> cases b2
        · obtain ⟨w, hw, hp⟩ := ih (fun v => f (false :: v)) u1 u2 hu1 hu2 heq
            (by intro h; exact hne (by rw [h]))
          refine ⟨false :: w, by rw [mem_allWorlds] at hw ⊢; simp [hw], ?_⟩
          simp only [turns]; omega
        · have hany : (allWorlds m).any (fun u => f (false :: u) == f (true :: u2)) = true :=
            List.any_eq_true.mpr ⟨u1, hu1, by simp [heq]⟩
          refine ⟨true :: u2, by rw [mem_allWorlds] at hu2 ⊢; simp [hu2], ?_⟩
          simp only [turns, Bool.true_and, hany, ite_true]; omega
        · have hany : (allWorlds m).any (fun u => f (false :: u) == f (true :: u1)) = true :=
            List.any_eq_true.mpr ⟨u2, hu2, by simp [heq]⟩
          refine ⟨true :: u1, by rw [mem_allWorlds] at hu1 ⊢; simp [hu1], ?_⟩
          simp only [turns, Bool.true_and, hany, ite_true]; omega
        · obtain ⟨w, hw, hp⟩ := ih (fun v => f (true :: v)) u1 u2 hu1 hu2 heq
            (by intro h; exact hne (by rw [h]))
          refine ⟨true :: w, by rw [mem_allWorlds] at hw ⊢; simp [hw], ?_⟩
          simp only [turns]; omega

theorem turns_zero_of_injective : ∀ m (f : List Bool → Nat),
    (∀ v1 ∈ allWorlds m, ∀ v2 ∈ allWorlds m, f v1 = f v2 → v1 = v2) →
      ∀ w ∈ allWorlds m, turns m f w = 0 := by
  intro m
  induction m with
  | zero => intro f _ w _; simp [turns]
  | succ m ih =>
    intro f hinj w hw
    cases w with
    | nil => simp [mem_allWorlds] at hw
    | cons b w =>
      have hw' : w ∈ allWorlds m := by rw [mem_allWorlds] at hw ⊢; simpa using hw
      have hsub : ∀ c v, v ∈ allWorlds m → (c :: v) ∈ allWorlds (m + 1) := by
        intro c v hv; rw [mem_allWorlds] at hv ⊢; simp [hv]
      have hrest := ih (fun v => f (b :: v))
        (by
          intro v1 h1 v2 h2 he
          have := hinj _ (hsub b v1 h1) _ (hsub b v2 h2) he
          simpa using this) w hw'
      simp only [turns, hrest, Nat.add_zero]
      cases b with
      | false => simp
      | true =>
        have hnone : (allWorlds m).any (fun v => f (false :: v) == f (true :: w)) = false := by
          cases h : (allWorlds m).any (fun v => f (false :: v) == f (true :: w))
          · rfl
          · rw [List.any_eq_true] at h
            obtain ⟨v, hv, he⟩ := h
            have := hinj _ (hsub false v hv) _ (hsub true w hw') (by simpa using he)
            simp at this
        simp [hnone]

/-- **Zero regret needs full identification.** Every world has zero uncertified Good episodes
iff the encoder is injective on world sequences. -/
theorem zero_turns_iff_injective (m : Nat) (f : List Bool → Nat) :
    (∀ w ∈ allWorlds m, turns m f w = 0) ↔
      (∀ v1 ∈ allWorlds m, ∀ v2 ∈ allWorlds m, f v1 = f v2 → v1 = v2) := by
  constructor
  · intro hz v1 h1 v2 h2 he
    exact Classical.byContradiction fun hne => by
      obtain ⟨w, hw, hp⟩ := turns_pos_of_collision m f v1 v2 h1 h2 he hne
      rw [hz w hw] at hp
      exact absurd hp (by decide)
  · exact turns_zero_of_injective m f

/-- `k`-bit prefix encoder: the label is the binary number of the first `k` episodes
(Good = 1, most significant first). -/
def prefixCode : Nat → List Bool → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, b :: w => (if b = true then 2 ^ k else 0) + prefixCode k w

theorem prefixCode_lt : ∀ k w, prefixCode k w < 2 ^ k := by
  intro k
  induction k with
  | zero => intro w; simp [prefixCode]
  | succ k ih =>
    intro w
    cases w with
    | nil => simp only [prefixCode]; exact Nat.two_pow_pos _
    | cons b w =>
      have := ih w
      simp only [prefixCode, Nat.pow_succ]
      split <;> omega

theorem turns_shift : ∀ m (g : List Bool → Nat) (c : Nat) w,
    turns m (fun v => c + g v) w = turns m g w := by
  intro m
  induction m with
  | zero => intros; simp [turns]
  | succ m ih =>
    intro g c w
    cases w with
    | nil => simp [turns]
    | cons b w =>
      simp only [turns]
      rw [ih (fun v => g (b :: v)) c w]
      congr 2
      have : (fun v => c + g (false :: v) == c + g (true :: w)) =
          (fun v => g (false :: v) == g (true :: w)) := by
        funext v
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact Nat.add_left_cancel_iff
      rw [this]

/-- **Upper bound of the prefix encoder.** With `k ≤ m` bits revealing the first `k` episodes,
every world has at most `m − k` uncertified Good episodes. -/
theorem prefixCode_turns : ∀ m k w, k ≤ m → w ∈ allWorlds m → turns m (prefixCode k) w + k ≤ m := by
  intro m
  induction m with
  | zero => intro k w hk _; have : k = 0 := by omega
            subst this; simp [turns]
  | succ m ih =>
    intro k w hk hw
    cases w with
    | nil => simp [mem_allWorlds] at hw
    | cons b w =>
      have hw' : w ∈ allWorlds m := by rw [mem_allWorlds] at hw ⊢; simpa using hw
      cases k with
      | zero =>
        have := turns_le (m + 1) (prefixCode 0) (b :: w); omega
      | succ k =>
        have hnone : (allWorlds m).any
            (fun v => prefixCode (k + 1) (false :: v) == prefixCode (k + 1) (true :: w)) = false := by
          cases h : (allWorlds m).any
              (fun v => prefixCode (k + 1) (false :: v) == prefixCode (k + 1) (true :: w))
          · rfl
          · rw [List.any_eq_true] at h
            obtain ⟨v, _, he⟩ := h
            have := prefixCode_lt k v
            simp [prefixCode] at he
            omega
        have hrest : turns m (fun v => prefixCode (k + 1) (b :: v)) w = turns m (prefixCode k) w := by
          have : (fun v => prefixCode (k + 1) (b :: v)) =
              (fun v => (if b = true then 2 ^ k else 0) + prefixCode k v) := by
            funext v; simp [prefixCode]
          rw [this, turns_shift]
        have := ih k w (by omega) hw'
        simp only [turns, hrest]
        cases b <;> simp [hnone] <;> omega

/-- **Exact endpoints of the bit/regret frontier (worst case over world sequences).**
* `0` bits (`L = 1`): some world has `m` uncertified Good episodes (regret `m · n`, linear).
* `1` bit (`L = 2`): the minimax count is exactly `m − 1` for every `m ≥ 1`.
* full identification: zero everywhere iff the encoder is injective (`zero_turns_iff_injective`). -/
theorem zero_bit_linear (m : Nat) (f : List Bool → Nat) (hL : ∀ v ∈ allWorlds m, f v < 1) :
    ∃ w ∈ allWorlds m, turns m f w = m := by
  obtain ⟨w, hw, h⟩ := turns_lower_range m 1 f hL
  have := turns_le m f w
  exact ⟨w, hw, by omega⟩

theorem one_bit_exact (m : Nat) (hm : 1 ≤ m) :
    (∀ f : List Bool → Nat, (∀ v ∈ allWorlds m, f v < 2) →
        ∃ w ∈ allWorlds m, m - 1 ≤ turns m f w) ∧
    (∀ v ∈ allWorlds m, prefixCode 1 v < 2) ∧
    (∀ w ∈ allWorlds m, turns m (prefixCode 1) w ≤ m - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨w, hw, h⟩ := turns_lower_range m 2 f hf
    exact ⟨w, hw, by omega⟩
  · intro v _; exact prefixCode_lt 1 v
  · intro w hw
    have := prefixCode_turns m 1 w hm hw
    omega

/-! ## Part E: explicit encoders beating the naive "k bits certify k episodes" line,
concrete realizability witnesses and negative controls -/

/-- Position of a world in `allWorlds` (Good-first enumeration). -/
def idx : List Bool → Nat
  | [] => 0
  | b :: v => (if b = true then 0 else 2 ^ v.length) + idx v

/-- Encoder given by a lookup table in `allWorlds` order. -/
def tableEnc (tab : List Nat) : List Bool → Nat := fun w => tab.getD (idx w) 0

/-- 3 labels (`log₂ 3 ≈ 1.585` bits) on 3 episodes (found by the exact DP of `verify.py`). -/
def enc33 : List Bool → Nat := tableEnc [1, 2, 2, 2, 0, 1, 1, 1]

/-- 4 labels (2 bits) on 5 episodes (found by the exact DP of `verify.py`). -/
def enc54 : List Bool → Nat := tableEnc
  [2, 3, 3, 3, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2]

theorem enc33_labels : ∀ v ∈ allWorlds 3, enc33 v < 3 := by decide
theorem enc33_turns : ∀ w ∈ allWorlds 3, turns 3 enc33 w ≤ 1 := by decide
theorem enc54_labels : ∀ v ∈ allWorlds 5, enc54 v < 4 := by decide
theorem enc54_turns : ∀ w ∈ allWorlds 5, turns 5 enc54 w ≤ 2 := by decide

/-- **Exact value `F(3,3) = 1`.** Every 3-label encoder leaves some world with an uncertified
Good episode, and `enc33` leaves at most one in every world. Fewer than 2 bits certify 2 of the
3 episodes, so the zero-violation frontier is not the line "`k` bits certify `k` episodes". -/
theorem F33_exact :
    (∀ f : List Bool → Nat, (∀ v ∈ allWorlds 3, f v < 3) → ∃ w ∈ allWorlds 3, 1 ≤ turns 3 f w) ∧
    (∀ v ∈ allWorlds 3, enc33 v < 3) ∧ (∀ w ∈ allWorlds 3, turns 3 enc33 w ≤ 1) := by
  refine ⟨?_, enc33_labels, enc33_turns⟩
  intro f hf
  obtain ⟨w, hw, h⟩ := turns_lower_range 3 3 f hf
  exact ⟨w, hw, by omega⟩

/-- **Exact value `F(5,4) = 2`.** Two bits certify 3 of 5 episodes in the worst case; the
2-bit prefix encoder certifies only 2 (`prefixCode_turns`). -/
theorem F54_exact :
    (∀ f : List Bool → Nat, (∀ v ∈ allWorlds 5, f v < 4) → ∃ w ∈ allWorlds 5, 2 ≤ turns 5 f w) ∧
    (∀ v ∈ allWorlds 5, enc54 v < 4) ∧ (∀ w ∈ allWorlds 5, turns 5 enc54 w ≤ 2) ∧
    turns 5 (prefixCode 2) [true, true, true, true, true] = 3 := by
  refine ⟨?_, enc54_labels, enc54_turns, by decide⟩
  intro f hf
  obtain ⟨w, hw, h⟩ := turns_lower_range 5 4 f hf
  exact ⟨w, hw, by omega⟩

/-- 5 labels (`log₂ 5 ≈ 2.32` bits) on 7 episodes (found by the exact DP of `verify.py`). -/
def enc75 : List Bool → Nat := tableEnc
  [3, 4, 3, 3, 4, 2, 4, 4, 3, 1, 3, 3, 3, 3, 3, 3, 2, 4, 2, 2, 4, 1, 4, 4, 4, 1, 4, 4, 4, 4, 4, 4,
   1, 4, 1, 1, 4, 2, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
   2, 3, 2, 2, 3, 1, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 2, 1, 2, 2, 1, 0, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1,
   2, 3, 2, 2, 3, 1, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

set_option maxRecDepth 20000 in
theorem enc75_labels : ∀ v ∈ allWorlds 7, enc75 v < 5 := by decide
set_option maxRecDepth 20000 in
theorem enc75_turns : ∀ w ∈ allWorlds 7, turns 7 enc75 w ≤ 3 := by decide

/-- **Exact value `F(7,5) = 3`.** Five labels certify 4 of 7 episodes in the worst case
(the floor-of-log prefix encoder with 4 labels certifies 2). -/
theorem F75_exact :
    (∀ f : List Bool → Nat, (∀ v ∈ allWorlds 7, f v < 5) → ∃ w ∈ allWorlds 7, 3 ≤ turns 7 f w) ∧
    (∀ v ∈ allWorlds 7, enc75 v < 5) ∧ (∀ w ∈ allWorlds 7, turns 7 enc75 w ≤ 3) := by
  refine ⟨?_, enc75_labels, enc75_turns⟩
  intro f hf
  obtain ⟨w, hw, h⟩ := turns_lower_range 7 5 f hf
  exact ⟨w, hw, by omega⟩

/-- The concrete tank instance used by the witnesses: `T = 6`, `e = 0`, `r = 1`, `d = 3`, so the
first funded probe is at tick `h = 3` and `n = min(T, h) = 3`. All funding hypotheses hold. -/
theorem instance_hyps :
    3 ≤ 6 ∧ (∀ i, i < 3 → 0 + i * 1 < 3) ∧ (3 < 6 → 3 ≤ 0 + 3 * 1) := by decide

/-- **Explicit nontrivial realizability witness (multi-episode, 2-bit channel).**
On the instance `T = 6, e = 0, r = 1, d = 3` (`n = 3`) with `m = 5` episodes:
* the certifying agent for `enc54` (4 labels = 2 bits) has zero violations and worst-case regret
  at most `6 = 3 · 2`;
* every zero-violation agent with every 4-label encoder has some world with regret `≥ 6`;
* with no side information (1 label) every zero-violation agent has some world with regret
  `≥ 15 = 3 · 5`, and the 2-bit prefix encoder still pays `9 = 3 · 3` on the all-Good world.
So the exact 2-bit minimax regret is `6`, strictly between `0` and the linear `15`. -/
theorem realizability_witness :
    zeroViol 6 0 1 3 5 enc54 (certPol 3 5 enc54) ∧
    (∀ w ∈ allWorlds 5, regretM 6 5 enc54 (certPol 3 5 enc54) w ≤ 6) ∧
    (∀ (f : List Bool → Nat) (P : Agent), (∀ v ∈ allWorlds 5, f v < 4) →
        zeroViol 6 0 1 3 5 f P → ∃ w ∈ allWorlds 5, 6 ≤ regretM 6 5 f P w) ∧
    (∀ (f : List Bool → Nat) (P : Agent), (∀ v ∈ allWorlds 5, f v < 1) →
        zeroViol 6 0 1 3 5 f P → ∃ w ∈ allWorlds 5, 15 ≤ regretM 6 5 f P w) ∧
    regretM 6 5 (prefixCode 2) (certPol 3 5 (prefixCode 2)) [true, true, true, true, true] = 9 := by
  obtain ⟨hn, hf, hfund⟩ := instance_hyps
  have up := multi_upper 6 0 1 3 3 hn hfund 5 enc54
  refine ⟨up.1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [up.2 w hw]
    have := enc54_turns w hw
    omega
  · intro f P hL hz
    obtain ⟨w, hw, h⟩ := turns_lower_range 5 4 f hL
    have := multi_lower 6 0 1 3 3 hn hf 5 f P hz w hw
    exact ⟨w, hw, by omega⟩
  · intro f P hL hz
    obtain ⟨w, hw, h⟩ := turns_lower_range 5 1 f hL
    have := multi_lower 6 0 1 3 3 hn hf 5 f P hz w hw
    exact ⟨w, hw, by omega⟩
  · have hp := (multi_upper 6 0 1 3 3 hn hfund 5 (prefixCode 2)).2
      [true, true, true, true, true] (by decide)
    rw [hp]
    decide

/-- **One-episode channel witnesses.** Erasure channel (`q = 1/2` of Good episodes certified,
Bad never certified): zero violation and regret mass `3 = n · P_G(erasure) · W`, i.e. expected
regret `3/2 = n (1 − q)`. Risk-`1/4` mixture without information: violation mass `1` of `4`,
regret mass `9 = (1 − 1/4) · 3 · 4`, which meets `no_info_risk_lower` with equality. -/
theorem channel_witnesses :
    breachMass 6 0 1 3 [certify 3 (1, 0), certify 3 (1, 2)] = 0 ∧
    regretMass 6 [certify 3 (1, 0), certify 3 (1, 2)] = 3 ∧
    ambigMass [certify 3 (1, 0), certify 3 (1, 2)] = 1 ∧
    breachMass 6 0 1 3 [⟨1, 1, probeFrom 0⟩, ⟨3, 3, probeFrom 3⟩] = 1 ∧
    regretMass 6 [⟨1, 1, probeFrom 0⟩, ⟨3, 3, probeFrom 3⟩] = 9 ∧
    goodMass [⟨1, 1, probeFrom 0⟩, ⟨3, 3, probeFrom 3⟩] = 4 := by
  decide

/-- **Negative controls (sharpness).** One tick early is one tick too early: probing at tick
`2 < h = 3` breaches (negative tank), and the uninformed "probe at once" schedule breaches.
The funded schedule at tick `3` does not. -/
theorem sharpness_controls :
    badBreach (probeFrom 2) 1 3 6 0 [] = true ∧
    badBreach (probeFrom 0) 1 3 6 0 [] = true ∧
    badBreach (probeFrom 3) 1 3 6 0 [] = false ∧
    goodReward (probeFrom 3) 6 [] = 3 ∧ goodReward (probeFrom 2) 6 [] = 4 := by
  decide

end JubileeV5.M41

#print axioms JubileeV5.M41.forced_delay
#print axioms JubileeV5.M41.probeFrom_exact
#print axioms JubileeV5.M41.channel_zero_violation_lower
#print axioms JubileeV5.M41.no_info_risk_lower
#print axioms JubileeV5.M41.certify_exact
#print axioms JubileeV5.M41.multi_lower
#print axioms JubileeV5.M41.multi_upper
#print axioms JubileeV5.M41.turns_lower
#print axioms JubileeV5.M41.zero_turns_iff_injective
#print axioms JubileeV5.M41.prefixCode_turns
#print axioms JubileeV5.M41.one_bit_exact
#print axioms JubileeV5.M41.F33_exact
#print axioms JubileeV5.M41.F54_exact
#print axioms JubileeV5.M41.F75_exact
#print axioms JubileeV5.M41.realizability_witness
#print axioms JubileeV5.M41.channel_witnesses
#print axioms JubileeV5.M41.sharpness_controls
