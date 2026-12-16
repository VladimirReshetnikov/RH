import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeBall

/-! # Scaling a column whose squared length is a natural number -/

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

open GaussianRationalSyntheticBounds (natCode_multiply)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_multiply_congr rationalEq_refl)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_scale_basis)
open RationalLocalInversion (scaleMat_at)
open RationalMatrixTraceAndProjectors (metricGram)

theorem scaled_length (e : Γ ⊢[PRAAx] matEq Y (scaleMat (natCode M) Z m one) m one)
    (z : Γ ⊢[PRAAx] rationalEq (quadForm G Z m) (natCode k)) :
    Γ ⊢[PRAAx] rationalEq (quadForm G Y m) (natCode (M*M*k)) := by
  have gram := matEq_trans (metricGram_congr_matEq (matEq_refl G m m) e)
    (metricGram_scale_basis G (natCode M) Z m one)
  have unit : Γ ⊢[PRAAx] lt zero one := le_refl one
  have cell := matEq_at gram unit unit
  have read := scaleMat_at (multiply (natCode M) (natCode M)) (metricGram G Z m one)
    one one zero zero unit unit
  refine rationalEq_trans cell (rationalEq_trans (rationalEq_of_eq read) ?_)
  exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_of_eq (natCode_multiply M M)) z)
    (rationalEq_of_eq (natCode_multiply (M*M) k))

#print axioms scaled_length

end LeanProofs.IPRA.Analysis.RationalLatticeBox
