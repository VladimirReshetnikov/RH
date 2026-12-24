import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelProductResidue

/-! # Decomposition in a two-generator presentation

For XY = m(e + mW) and YZ = mU, the coefficients U and (−W)Z
express Z in terms of the generators X and me. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalAlgebraQuotient (view scalar)
open RationalBlockTriangular (matAdd matNeg)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D m X Y G W Z U : PTm n}

theorem presentation_decomposition (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] productResidue E e d m m X Y G W)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d Y Z) (scaleMat (natCode m) U d one) d one) :
    Γ ⊢[PRAAx] matEq (matAdd (algMul E d X U)
      (algMul E d (scaleMat (natCode m) e d one) (algMul E d (matNeg W d one) Z)) d one)
      Z d one := by
  have c := ord.andE₁.andE₁
  unfold productResidue at h
  ipra_rcases h as ⟨_,_,_,_,xy,err⟩
  apply cancel_scale hm
  ipra_alg_expr c with [xy,err,eq]
  linear_combination view c Z * xy + scalar c (natCode m) * view c Z * err - view c X * eq

#print axioms presentation_decomposition

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
