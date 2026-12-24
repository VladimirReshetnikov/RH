import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelProductResidue
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # The two multipliers of a presentation form a kernel pair

The quotient G of XY by m is e + mW, so G and −W give the
Bézout coefficients without a search. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matNeg zeroMat)
open RationalIntegralBlocks (integer_neg integer_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D m X Y G W : PTm n}

theorem presentation_pair (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] productResidue E e d m m X Y G W) :
    Γ ⊢[PRAAx] kernelPair E e d Y X G m (matNeg W d one) (zeroMat d one) (zeroMat d one) e := by
  unfold productResidue at h
  ipra_rcases h as ⟨ix,iy,ig,iw,xy,err⟩
  unfold kernelPair bezoutFour
  refine ipra_and [iy,ix,ig,hm,xy,integer_neg iw,integer_zero d one,integer_zero d one,
    ord.andE₂.andE₂.andE₁,?_]
  have c := ord.andE₁.andE₁
  ipra_alg_expr c with [err]
  linear_combination err

#print axioms presentation_pair

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
