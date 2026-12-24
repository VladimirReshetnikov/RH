import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedPair
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximationLimit

/-! # A finite bound on transitions between balanced generators

If XV = Y for two balanced columns of equal absolute norm and X
is nonzero, the height of the integral multiplier V is bounded
in terms of the dimension, basis and balance constant alone. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height subst_height)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (algMul)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalOrthogonalBasis (vecZero)
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT le_maxT_l le_maxT_r)
open RationalColumnHeight (height_pos)
open RationalColumnApproximation (height_limit)
open RationalColumnHeight (height_gauge)
open RationalIntegralBlocks (integer_regular)
open RationalLocalInversion (scaleMat_one)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D X Y Z V C : PTm n}

def transitionBound (d D C : PTm n) :=
  pw (succ ((factor d D + one) * (C * factor d D))) d

ipra_subst transitionBound [subst_factor]

theorem transition_height (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (hd : Γ ⊢[PRAAx] le one d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (iv : Γ ⊢[PRAAx] integerRect V d one)
    (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (bx : Γ ⊢[PRAAx] balanced E d C X) (by' : Γ ⊢[PRAAx] balanced E d C Y)
    (same : Γ ⊢[PRAAx] norm E d Y ≐ norm E d X)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X V) Y d one) :
    Γ ⊢[PRAAx] le (height V d) (transitionBound d D C) := by
  let m := maxT (height X d) (height Y d)
  let Q := succ ((factor d D + one) * (C * factor d D))
  have hx := matEq_trans eq (matEq_symm (scaleMat_one Y d one))
  have hm := le_trans (height_pos live) (le_maxT_l _ (height Y d))
  have hy : Γ ⊢[PRAAx] le (height Y d) (one*m) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (le_maxT_r _ _)
  refine le_congr (.eqRefl _) (show Γ ⊢[PRAAx] pw Q d * one * one ≐ transitionBound d D C from
    (Common.mul_one_right _).eqTrans (Common.mul_one_right _)) ?_
  refine height_limit (K := factor d D) (g := C * factor d D) (height_gauge Γ d)
    (integer_regular base ix) iy hx (le_refl one) hm (le_refl Q) hy iv
    (le_refl one) (le_refl one) ?_ (fun iz => pair_lower field base cap hd ix bx by' same iz)
  intro W iw
  exact le_trans (height_product field.andE₁ base cap ix iw) (mul_le_mul_left _ (le_maxT_l _ _))

#print axioms subst_transitionBound
#print axioms transition_height

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
