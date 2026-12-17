/- [PROVED-LEAN] Indexed old prediction paths, independent of trainer or sample size. -/
namespace PillarFour
variable {H T X Z : Type}

def oldPath (f : H → T → X → Z) (h : H) (t : T) (x : X) := f h t x

theorem retained {R S : Type} (gateA gateF : H → T → X → R)
    (baseA baseF : H → X → S) (bankA bankF : H → R → S → Z)
    (h : H) (t : T) (x : X)
    (g : gateF h t x = gateA h t x)
    (b : baseF h x = baseA h x)
    (w : bankF h (gateA h t x) = bankA h (gateA h t x)) :
    bankF h (gateF h t x) (baseF h x) = bankA h (gateA h t x) (baseA h x) := by
  rw [g, b, w]

def score (f : H → T → X → Z) (correct : T → X → Z → Int)
    (h : H) (items : List (T × X)) : Int :=
  (items.map (fun p => correct p.1 p.2 (oldPath f h p.1 p.2))).sum

theorem zeroBWT (a b : H → T → X → Z) (correct : T → X → Z → Int)
    (h : H) (items : List (T × X))
    (stable : ∀ p ∈ items, b h p.1 p.2 = a h p.1 p.2) :
    score b correct h items - score a correct h items = 0 := by
  apply Int.sub_eq_zero.mpr
  unfold score
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [oldPath, stable p hp]

theorem zeroSquares (d : H → Int) (cells : List H) (stable : ∀ h ∈ cells, d h = 0) :
    (cells.map (fun h => d h * d h)).sum = 0 := by
  induction cells with
  | nil => rfl
  | cons h hs ih =>
    have hh := stable h (by simp)
    have rest := ih (fun i hi => stable i (by simp [hi]))
    simp [hh, rest]

#print axioms retained
#print axioms zeroBWT
#print axioms zeroSquares
end PillarFour