import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelImageColumns

/-! # Transport the field condition through a scaled basis change

Under A R = S G with A and G invertible, a zero S forces R to be
zero, while a nonzero determinant of S forces that of R to be
nonzero. The regular representations use A = C G. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField_zero_or_nonzero_regRep)
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalPrimeValuation (nonzero nonzero_iff_of_rationalEq nonzero_multiply nonzero_right)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algNorm regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D G C F X : PTm n}

theorem transfer_field_test {A R S : PTm n}
    (pa : Γ ⊢[PRAAx] nonzero (determinant A d))
    (pg : Γ ⊢[PRAAx] nonzero (determinant G d))
    (eq : Γ ⊢[PRAAx] matEq (matMul A R d d d) (matMul S G d d d) d d)
    (test : Γ ⊢[PRAAx] matEq S (zeroMat d d) d d ⋎ nonzero (determinant S d)) :
    Γ ⊢[PRAAx] matEq R (zeroMat d d) d d ⋎ nonzero (determinant R d) := by
  ipra_cases test as [hz,hs] with [pa,pg,eq]
  · exact .orI₁ (cancel_left pa (ipra_chain matEq_trans [eq,matMul_congr_left G d d d hz,
      matMul_zero_left d d d G,matEq_symm (matMul_zero_right d d d A)]))
  · have right := (nonzero_iff_of_rationalEq (determinant_matMul S G d)).iffMpr
      (nonzero_multiply hs pg)
    have left := (nonzero_iff_of_rationalEq (determinant_congr_matEq _ _ d eq)).iffMpr right
    exact .orI₂ (nonzero_right ((nonzero_iff_of_rationalEq (determinant_matMul A R d)).iffMp left))

theorem over_field_at (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C)
    (eq : Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode C) G d d) (regRep F d X) d d d)
      (multiplied E G d (matMul G X d d one)) d d) :
    Γ ⊢[PRAAx] matEq (regRep F d X) (zeroMat d d) d d ⋎ nonzero (algNorm F d X) :=
  transfer_field_test (scale_positive ig pg hc) pg eq
    (isRatField_zero_or_nonzero_regRep ord.andE₁ (matMul G X d d one))

#print axioms transfer_field_test
#print axioms over_field_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
