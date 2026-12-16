import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Recovering a scaled coordinate from a common image

Cancelling the invertible map F in F(Wδ) = F(−X) gives a relation
that can be evaluated by any coordinate map L. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matNeg matNeg_congr_matEq matAdd_congr_matEq matAdd_neg_cancel)
open RationalKernelProduct (cancel_left)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (algMul regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F W Z L X E u δ ε N b h : PTm n}

theorem coordinate_cofactor
    (nz : Γ ⊢[PRAAx] nonzero (determinant F b))
    (image : Γ ⊢[PRAAx] matEq (matMul F W b b h) Z b h)
    (coord : Γ ⊢[PRAAx] matEq (matMul L W h b h) (regRep E h u) h h)
    (action : Γ ⊢[PRAAx] matEq (matMul F X b b one) (matNeg (matMul Z δ b h one) b one) b one)
    (last : Γ ⊢[PRAAx] matEq (matMul L X h b one) (scaleMat (natCode N) ε h one) h one) :
    Γ ⊢[PRAAx] matEq (algMul E h u δ) (matNeg (scaleMat (natCode N) ε h one) h one) h one := by
  have pull : Γ ⊢[PRAAx] matEq (matMul W δ b h one) (matNeg X b one) b one := by
    refine cancel_left nz (matEq_trans (matEq_symm (matMul_assoc F W δ b b h one))
      (matEq_trans (matMul_congr_left δ b h one image) ?_))
    refine matEq_trans (matEq_eq_matNeg_of_matAdd_zero ?_) (matEq_symm (matMul_neg_right F X b b one))
    exact matEq_trans (matAdd_congr_matEq (matEq_refl _ b one) action) (matAdd_neg_cancel _ b one)
  refine matEq_trans (matMul_congr_left δ h h one (matEq_symm coord))
    (matEq_trans (matMul_assoc L W δ h b h one) (matEq_trans (matMul_congr_right L h b one pull) ?_))
  exact matEq_trans (matMul_neg_right L X h b one) (matNeg_congr_matEq last)

#print axioms coordinate_cofactor

end LeanProofs.IPRA.Analysis.RationalSelectedTests
