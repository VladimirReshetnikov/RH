import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMaximalCover

/-! # A common reference frame for each maximal index

Choosing the representative by index makes the reference identical for
all rows with that index. Both changes of frame have integral right factors. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open RationalDoubleCoset
open RationalProjectedEnergy (gramArray translatedArray)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reference (Y L mask : PTm 2) (N E C P U D b x i : PTm n) :=
  frameRow Y L mask N E C P U D b x (frameIndex Y L mask N E C P U D b x i)

ipra_subst reference [subst_frameRow,subst_frameIndex]

variable {Y L mask : PTm 2} {N E a C P U D R b x i j : PTm n}

theorem reference_eq (e : Γ ⊢[PRAAx] frameIndex Y L mask N E C P U D b x i ≐
    frameIndex Y L mask N E C P U D b x j) :
    Γ ⊢[PRAAx] reference Y L mask N E C P U D b x i ≐ reference Y L mask N E C P U D b x j := by
  unfold reference
  ipra_rw [e] using [subst_frameRow,subst_frameIndex]

theorem reference_factor (o : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (hf : Γ ⊢[PRAAx] le one (phi P))
    (s : Γ ⊢[PRAAx] shortPairs (gramArray (readRow Y)) (translatedArray (readRow Y) (patchProgram Y L))
      mask N P U b (classArgs E C P U D x))
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i (classArgs E C P U D x) ≐ zero)) :
    let r := reference Y L mask N E C P U D b x i
    Γ ⊢[PRAAx] classFrame Y L E a C U (two*phi P) D R x r ⋏
      classFactor Y L E a C U (two*phi P) D x i r ⋏ classFactor Y L E a C U (two*phi P) D x r i := by
  let G := gramArray (readRow Y)
  let Z := translatedArray (readRow Y) (patchProgram Y L)
  have bound := maximal_index G Z mask N P U b _ i hi ai
  ipra_rcases maximal_row G Z mask N P U b _ _ bound as ⟨hr,ar,eq⟩
  exact .andI (frame_table_at t hr ar) (.andI
    ((maximal_index_factor o t hf s hi ai hr ar).impE eq.eqSymm)
    ((maximal_index_factor o t hf s hr ar hi ai).impE eq))

#print axioms subst_reference
#print axioms reference_eq
#print axioms reference_factor

end LeanProofs.IPRA.Analysis.CyclotomicFrame
