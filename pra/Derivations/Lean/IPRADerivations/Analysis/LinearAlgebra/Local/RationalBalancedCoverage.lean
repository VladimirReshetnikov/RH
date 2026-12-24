import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedTransition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitWord

/-! # A fixed finite list covers all balanced associates

An integral unit connecting two balanced columns preserves the norm.
The transition bound places that unit in a single box independent
of the common norm. Its index in the box recovers the second column. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (algMul regRep)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalColumnSearch (index count)
open RationalDeterminantFamily (boundedEntries)
open RationalMatrixAlgebra (matEq matEq_trans matMul_congr_right)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d X Y V W k H D C : PTm n}

theorem balanced_coverage (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (bx : Γ ⊢[PRAAx] balanced E d C X) (by' : Γ ⊢[PRAAx] balanced E d C Y)
    (inv : Γ ⊢[PRAAx] inversePair E e d V W)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X V) Y d one) :
    let U := transitionBound d D C
    let j := index V d U
    Γ ⊢[PRAAx] lt j (count d U) ⋏ matEq (algMul E d X (unitWord E e d U j)) Y d one := by
  have alg := field.andE₁.andE₁
  have same := (norm_congr E eq).eqSymm.eqTrans (norm_associate alg base ie ix inv)
  have bound := transition_height field base cap hd ix iy inv.andE₁ live bx by' same eq
  have word := word_of_inverse alg base ie inv bound
  exact .andI word.andE₁ (matEq_trans (matMul_congr_right (regRep E d X) d d one word.andE₂) eq)

#print axioms balanced_coverage

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
