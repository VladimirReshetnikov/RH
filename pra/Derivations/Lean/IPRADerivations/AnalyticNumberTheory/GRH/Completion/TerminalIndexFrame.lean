import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexModular

/-! Transfer the ratio of two frame volumes to any family having the
same square coordinate matrices in the two frames. Conjugate and
original coordinates need not agree. No inverse or rank is used. -/

set_option autoImplicit false
set_option maxHeartbeats 285000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open TerminalCorrectedGram (Data)
open TerminalIndexSplit (forward paired leftChange rightChange changed forward_of_stacks)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (compose refl assoc symm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem common_coordinates {F m A B P Q L R Z : PTm n}
    (base : Γ ⊢[PRAAx] forward F A B P L m)
    (twist : Γ ⊢[PRAAx] forward F A B Q R m)
    (vol : Γ ⊢[PRAAx] paired F Q P Z m) :
    Γ ⊢[PRAAx] paired F R L Z m := by
  unfold paired at vol ⊢
  unfold forward at base twist
  let X := action F A m
  let Y := action F B m
  let H := action F P m
  let V := action F Z m
  have l := TerminalIndexedMatrix.trans (compose (refl X m) vol) (symm (assoc X H V m))
  have r := TerminalIndexedMatrix.trans (compose (refl Y m) l)
    (symm (assoc Y (TerminalIndexedMatrix.mul X H m) V m))
  exact TerminalIndexedMatrix.trans twist
    (TerminalIndexedMatrix.trans r (compose (symm base) (refl V m)))

theorem frame (a : Data n) (P Q T U L R A b B c : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (vol : Γ ⊢[PRAAx] paired a.F (changed a T U).D (changed a P Q).D a.Z a.degree)
    (l : Γ ⊢[PRAAx] leftChange P a.left a.entryDegree a.rowCount a.columnCount A b)
    (r : Γ ⊢[PRAAx] rightChange Q a.right a.entryDegree a.rowCount a.columnCount B c)
    (x : Γ ⊢[PRAAx] leftChange T L a.entryDegree a.rowCount a.columnCount A b)
    (y : Γ ⊢[PRAAx] rightChange U R a.entryDegree a.rowCount a.columnCount B c) :
    Γ ⊢[PRAAx] paired a.F (changed a L R).D a.D a.Z a.degree :=
  common_coordinates (forward_of_stacks a _ _ _ _ _ _ _ _ hm l r)
    (forward_of_stacks a _ _ _ _ _ _ _ _ hm x y) vol

#print axioms common_coordinates
#print axioms frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
