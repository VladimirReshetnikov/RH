import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeSquaredLength
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelDisplacement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelLengthScale

/-! # The integral increment contracts squared length at level greater than two -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 10600

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq rationalLE subst_rationalEq subst_rationalLE)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G U A M m X Y Z k T : PTm n}

open RationalArgmin (eq_le)
open RationalDivision (rationalEq_trans)
open RationalOrthogonalBasis (le_of_natCode_le)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right)
open private matEq_zeroMat_of_vecZero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

theorem contraction (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (h : Γ ⊢[PRAAx] levelIsometry G U A M m)
    (ix : Γ ⊢[PRAAx] integerRect X m one) :
    Γ ⊢[PRAAx] le (M*M*squaredLength G (matMul A X m m one) m) (num 4*squaredLength G X m) := by
  have len := squaredLength_eq sg pg ig ix
  have cap := difference_cap sg pg (eq_le (rationalEq_trans (preserved_length X h) len)) (eq_le len)
  have scale := scaled_length (displacement X h) (squaredLength_eq sg pg ig (integer_mul h.andE₁ ix))
  exact le_of_natCode_le (rationalLE_of_rationalEq_left scale cap)

theorem length_zero (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (ix : Γ ⊢[PRAAx] integerRect X m one)
    (e : Γ ⊢[PRAAx] le (squaredLength G X m) zero) :
    Γ ⊢[PRAAx] matEq X (zeroMat m one) m one := by
  have len := squaredLength_eq sg pg ig ix
  ipra_rcases integral_gap sg pg ig ix as nil | big with [e,len]
  · exact matEq_zeroMat_of_vecZero nil
  have pos := le_of_natCode_le (rationalLE_of_rationalEq_right len big)
  exact lt_irrefl zero _ (le_trans pos e)

#print axioms contraction
#print axioms length_zero

end LeanProofs.IPRA.Analysis.RationalLatticeBox
