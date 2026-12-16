import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralAdjugate

/-! # Integral inverses of special transformations

The level equation supplies an integral representative. Its adjugate
agrees with the computed inverse even for noncanonical input entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalAbsoluteProduct (abs_congr)
open RationalBorderMetric (nonzero_of_abs)
open RationalBorderScale (abs_natCode)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integer_add integer_identity)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_congr_matEq)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalResidualBlock (integer_of_matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {W U A M q : PTm n}

theorem special_nonzero (h : Γ ⊢[PRAAx] special W U A M q) :
    Γ ⊢[PRAAx] nonzero (determinant U q) :=
  nonzero_of_rationalEq (nonzero_of_abs (le_refl one) (abs_natCode one)) h.andE₂.andE₂.andE₁

theorem special_inverse_integral (h : Γ ⊢[PRAAx] special W U A M q) :
    Γ ⊢[PRAAx] integerMatrix (ratInv U q) q := by
  have eq := h.andE₂.andE₁
  have int := integer_add (integer_identity q) (integer_scale M h.andE₁)
  have nz := special_nonzero h
  have det := determinant_congr_matEq _ _ q (matEq_symm eq)
  have adj := RationalIntegralAdjugate.integral int (nonzero_of_rationalEq nz det)
  have unit := rationalEq_trans (rationalEq_symm (abs_integer _ (determinant_denominator_one _ q int)))
    (rationalEq_trans (abs_congr (rationalEq_trans det h.andE₂.andE₂.andE₁)) (abs_natCode one))
  refine integer_of_matEq (wellFormedRect_matMul _ _ q q q) ?_ adj
  exact matEq_trans (ratInv_congr_matEq eq nz)
    (matEq_symm (matEq_trans (scaleMat_congr_matEq unit (matEq_refl _ q q)) (scaleMat_one _ q q)))

#print axioms special_nonzero
#print axioms special_inverse_integral

end LeanProofs.IPRA.Analysis.RationalSplitColumn
