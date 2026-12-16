import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedShort
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedInverse

/-! # Removing padding from an integral factorization via a shortness test -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra

open RationalArgmin (rationalLE subst_rationalLE)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm ratInv)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalOrthogonalBasis (colVec subst_colVec)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X Y Z A B J m r p T M i : PTm n}

theorem truncate_short (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (iz : Γ ⊢[PRAAx] integerRect Z m r)
    (small : Γ ⊢[PRAAx] lt (num 4*T) (M*M))
    (nz : Γ ⊢[PRAAx] nonzero (determinant Y r))
    (ha : Γ ⊢[PRAAx] tailShort G (matMul A (ratInv Y r) m r r) m r p T)
    (hb : Γ ⊢[PRAAx] tailShort G (matMul B (ratInv Y r) m r r) m r p T)
    (top : Γ ⊢[PRAAx] agreeTop Y J p r)
    (eq : Γ ⊢[PRAAx] matEq (matSub A B m r) (scaleMat (natCode M) (matMul Z Y m r r) m r) m r) :
    Γ ⊢[PRAAx] matEq (matSub A B m r) (matMul Z (scaleMat (natCode M) J r r) m r r) m r := by
  have tail := tail_zero sg pg ig iz small ha hb (inverse_difference nz eq)
  exact matEq_trans eq (matEq_trans
    (RationalLocalInversion.scaleMat_congr_matEq (RationalDivision.rationalEq_refl _) (truncate tail top))
    (matEq_symm (RationalLocalInversion.scaleMat_mul_left _ Z J m r r)))

#print axioms truncate_short

end LeanProofs.IPRA.Analysis.RationalSplitColumn
