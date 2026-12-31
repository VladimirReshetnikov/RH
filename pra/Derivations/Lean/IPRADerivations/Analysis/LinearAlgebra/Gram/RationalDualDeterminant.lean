import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackVolume
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantTransfer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerAndFischer
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteTriangle

/-! # Determinant bounds from an integral multiple of the inverse

If G Y = C I with Y integral and C positive, then |det Y| is at least one.
So |det G| is bounded by C^m even when the entries of G have denominators.
For a positive metric this also bounds the squared determinant of any
rational factor whose squared norm is dominated by the metric. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open GaussianRationalL1 (le_abs scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_order)
open RationalAbsoluteProduct (abs_congr abs_mul abs_nonnegative)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalBorderMetric (nonzero_of_abs)
open RationalBorderScale (border border_abs)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDeterminantTransfer (absolute_weight)
open RationalDivision (multiply_zero_right rationalEq_of_eq rationalEq_symm rationalEq_trans
  rationalEq_multiply_congr rationalEq_multiply_one_right rationalEq_refl)
open RationalIntegralAdjugate (weight)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_left determinant_scaleMat)
open RationalLoewnerAndFischer (loewnerLe_determinant_le positive_determinant_of_positivePivots
  positivePivots_of_loewnerLe)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalMetricGraph (gram_square)
open RationalNonzero (nonzero_or_rationalEq_zero)
open RationalOrderLaws (rationalLE_of_rationalEq rationalLE_of_rationalEq_left
  rationalLE_of_rationalEq_right positive_nonneg)
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv)
open RationalPositiveDefiniteEquivalence (loewnerLe symmetric_scaleMat)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero nonzero_right nonzero_iff_of_rationalEq)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G Y T m C : PTm n}

theorem abs_det_le_of_integral_multiple (hc : Γ ⊢[PRAAx] le one C)
    (iy : Γ ⊢[PRAAx] integerMatrix Y m)
    (prod : Γ ⊢[PRAAx] matEq (matMul G Y m m m) (border C m) m m) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (determinant G m)) (natCode (pw C m)) := by
  have eq := rationalEq_trans (rationalEq_symm (determinant_matMul G Y m))
    (determinant_congr_matEq _ _ m prod)
  have size := rationalEq_trans (abs_congr eq) (border_abs C m)
  have w : Γ ⊢[PRAAx] le one (weight Y m) :=
    nonzero_right (nonzero_of_abs (pw_one_le hc m) size)
  have lower := rationalLE_of_rationalEq_right (rationalEq_symm (absolute_weight iy))
    (natCode_order _ _ w)
  exact rationalLE_of_rationalEq (rationalEq_multiply_one_right _)
    (rationalEq_trans (rationalEq_symm (abs_mul _ _)) size)
    (multiply_monotone _ _ _ (nonneg_num_of_rationalLE_zero (abs_nonnegative _)) lower)

theorem det_le_of_integral_inverse (hc : Γ ⊢[PRAAx] le one C)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (inv : Γ ⊢[PRAAx] integerMatrix (scaleMat (natCode C) (ratInv G m) m m) m) :
    Γ ⊢[PRAAx] rationalLE (determinant G m) (natCode (pw C m)) :=
  transitive (le_abs _) (abs_det_le_of_integral_multiple hc inv
    (matEq_trans (scaleMat_mul_left _ _ _ m m m)
      (scaleMat_congr_matEq (rationalEq_refl _) (ratInv_mul_right G m nz))))

theorem factor_nonzero {s : PTm n} (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m)
    (upper : Γ ⊢[PRAAx] loewnerLe G (scaleMat s (metricGram (identityMat m) T m m) m m) m) :
    Γ ⊢[PRAAx] nonzero (determinant T m) := by
  let D := metricGram (identityMat m) T m m
  have sym := symmetric_scaleMat (Γ := Γ) s D m
    (metricGram_symmetric _ T m m (RationalIdentityMetric.sym m))
  have pos := positivePivots_of_loewnerLe _ _ _ sg sym pg upper
  have nz := symmetric_positive_nonzero _ _ sym pos
  have nd := nonzero_right ((nonzero_iff_of_rationalEq (determinant_scaleMat s D m)).iffMp nz)
  exact nonzero_right ((nonzero_iff_of_rationalEq (gram_square T m)).iffMp nd)

theorem factor_square_le (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m)
    (dom : Γ ⊢[PRAAx] loewnerLe (metricGram (identityMat m) T m m) G m) :
    Γ ⊢[PRAAx] rationalLE (multiply (determinant T m) (determinant T m)) (determinant G m) := by
  ipra_cases (nonzero_or_rationalEq_zero (determinant T m)) as [nz,z] with [sg,pg,dom]
  · have pos := positivePivots_metricGram_of_leftInv (identityMat m) (ratInv T m) T m m
      (RationalIdentityMetric.sym m) (RationalIdentityMetric.pivots m) (ratInv_mul_left T m nz)
    exact rationalLE_of_rationalEq_left (gram_square T m)
      (loewnerLe_determinant_le _ _ _ (metricGram_symmetric _ _ _ _ (RationalIdentityMetric.sym m)) sg pos dom)
  · have e := rationalEq_trans (rationalEq_multiply_congr z z) (rationalEq_of_eq (multiply_zero_right _))
    exact rationalLE_of_rationalEq_left (rationalEq_symm e)
      (positive_nonneg (positive_determinant_of_positivePivots G m sg pg))

theorem factor_square_bound (hc : Γ ⊢[PRAAx] le one C)
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (inv : Γ ⊢[PRAAx] integerMatrix (scaleMat (natCode C) (ratInv G m) m m) m)
    (dom : Γ ⊢[PRAAx] loewnerLe (metricGram (identityMat m) T m m) G m) :
    Γ ⊢[PRAAx] rationalLE (multiply (determinant T m) (determinant T m)) (natCode (pw C m)) :=
  transitive (factor_square_le sg pg dom)
    (det_le_of_integral_inverse hc (symmetric_positive_nonzero G m sg pg) inv)

#print axioms abs_det_le_of_integral_multiple
#print axioms det_le_of_integral_inverse
#print axioms factor_nonzero
#print axioms factor_square_le
#print axioms factor_square_bound

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
