import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecodedImage
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransitionSpecial
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Recover an integral basis from a volume preserving transport

An integral matrix X carrying the pullback metric AᵀWA back to W
has integral inverse if W is nonsingular and |det A| = 1. The
argument does not require positivity or integrality of W or A. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq)
open RationalBorderMetric (nonzero_of_abs)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (multiply_one_left rationalEq_recode rationalEq_trans rationalEq_symm
  rationalEq_multiply_congr rationalEq_refl rationalEq_of_eq)
open RationalLiftChainExchange (metricGram_right_factor)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (isometry_volume)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalResidualBlock (integer_of_matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {W X A d : PTm n}

def unitVolume (A d : PTm n) := rationalEq (scalarAbs (determinant A d)) (natCode one)

theorem unit_factor (vol : Γ ⊢[PRAAx] unitVolume A d)
    (prod : Γ ⊢[PRAAx] unitVolume (matMul A X d d d) d) :
    Γ ⊢[PRAAx] unitVolume X d := by
  have eq := rationalEq_trans (abs_congr (determinant_matMul (Γ := Γ) A X d))
    (rationalEq_trans (abs_mul _ _) (rationalEq_multiply_congr vol (rationalEq_refl _)))
  have drop := rationalEq_trans (rationalEq_of_eq (multiply_one_left (Γ := Γ) (scalarAbs (determinant X d))))
    (rationalEq_recode _)
  exact rationalEq_trans (rationalEq_symm (rationalEq_trans eq drop)) prod

theorem integral_inverse_of_unit (ix : Γ ⊢[PRAAx] integerMatrix X d)
    (vol : Γ ⊢[PRAAx] unitVolume X d) :
    Γ ⊢[PRAAx] integerMatrix (ratInv X d) d := by
  have nz := nonzero_of_abs (le_refl one) vol
  have unit := rationalEq_trans (rationalEq_symm (abs_integer _ (determinant_denominator_one X d ix))) vol
  have eq := matEq_trans (scaleMat_congr_matEq unit (matEq_refl (ratInv X d) d d))
    (scaleMat_one _ d d)
  exact integer_of_matEq (wellFormedRect_matMul _ _ d d d) (matEq_symm eq)
    (RationalIntegralAdjugate.integral ix nz)

theorem basis_of_transport (nz : Γ ⊢[PRAAx] nonzero (determinant W d))
    (vol : Γ ⊢[PRAAx] unitVolume A d) (ix : Γ ⊢[PRAAx] integerMatrix X d)
    (gram : Γ ⊢[PRAAx] matEq (metricGram (metricGram W A d d) X d d) W d d) :
    Γ ⊢[PRAAx] basisLift (metricGram W A d d) W X d := by
  have iso := matEq_trans (metricGram_right_factor W A X d d d) gram
  have dx := unit_factor vol (isometry_volume nz iso)
  exact .andI (nonzero_of_abs (le_refl one) dx) (.andI ix (.andI (integral_inverse_of_unit ix dx) gram))

#print axioms unit_factor
#print axioms integral_inverse_of_unit
#print axioms basis_of_transport

end LeanProofs.IPRA.Analysis.RationalSplitColumn
