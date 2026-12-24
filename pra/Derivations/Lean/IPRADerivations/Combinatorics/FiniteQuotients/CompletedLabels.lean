import IPRADerivations.Combinatorics.FiniteQuotients.TranslationLabelCompletion
import IPRADerivations.Core.LogicTactics

/-! # Recovering a label by completing a row -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.TranslationLabels

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (f : PTm 2) (g : PTm 3)
variable {N R x y i j o z : PTm n}

/-- The witness is the table entry at row z and column o, in that order. -/
theorem hasLabel_of_completed (h : Γ ⊢[PRAAx] realizes T f g N x y)
    (law : Γ ⊢[PRAAx] completion g R y)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R)
    (ho : Γ ⊢[PRAAx] lt o N) (hz : Γ ⊢[PRAAx] lt z N)
    (columnLabel : Γ ⊢[PRAAx] inst2 f o y ≐ j)
    (rowLabel : Γ ⊢[PRAAx] inst2 f z y ≐ inst3 g j i y) :
    Γ ⊢[PRAAx] hasLabel f N y i := by
  ipra_rcases realizes_at T f g h hz ho as ⟨bound,read⟩
  exact hasLabel_of_eq f bound (read.eqTrans
    ((congrInst3 g rowLabel columnLabel (.eqRefl y)).eqTrans (completion_at g law hj hi).andE₂))

#print axioms hasLabel_of_completed

end LeanProofs.IPRA.Combinatorics.TranslationLabels
