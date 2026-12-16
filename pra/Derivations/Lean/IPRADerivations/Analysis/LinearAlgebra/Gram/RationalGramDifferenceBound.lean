import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDifference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScaledGramOrder
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScaledIntegerDeterminant
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalFractions

/-! # The Gram determinant of a difference

For equal Gram matrices the parallelogram identity makes the remaining
summand a Gram matrix. The determinant comparison costs a factor of four
per column and leaves any supplied denominator unchanged. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGramDifference

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalBlockTriangular (matAdd)
open RationalDeterminantOrder (determinant_le_of_scaled_add)
open RationalDeterminantPrimeIntegral (power_natCode)
open RationalIntegerNormalization (normalize)
open RationalLocalInversion (determinant_scaleMat)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub metricGram metricGram_symmetric)
open RationalNaturalFractions (scale_fraction)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq_right)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem difference_le (G X Y b m : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (px : Γ ⊢[PRAAx] positivePivots (metricGram G X b m) m)
    (pd : Γ ⊢[PRAAx] positivePivots (metricGram G (matSub X Y b m) b m) m)
    (eq : Γ ⊢[PRAAx] matEq (metricGram G X b m) (metricGram G Y b m) m m) :
    Γ ⊢[PRAAx] rationalLE (determinant (metricGram G (matSub X Y b m) b m) m)
      (multiply (natCode (pw (num 4) m)) (determinant (metricGram G X b m) m)) := by
  have upper := determinant_le_of_scaled_add G (matAdd X Y b m) b _ _ m (natCode (num 4))
    sg pg (metricGram_symmetric _ _ _ _ sg) pd (metricGram_symmetric _ _ _ _ sg) px
    (parallelogram G X Y b m eq)
  exact rationalLE_congr (.eqRefl _) (multiply_congr (power_natCode _ _) (.eqRefl _))
    (rationalLE_of_rationalEq_right (determinant_scaleMat _ _ _) upper)

theorem difference_bound (G X Y b m A K : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (px : Γ ⊢[PRAAx] positivePivots (metricGram G X b m) m)
    (pd : Γ ⊢[PRAAx] positivePivots (metricGram G (matSub X Y b m) b m) m)
    (eq : Γ ⊢[PRAAx] matEq (metricGram G X b m) (metricGram G Y b m) m m)
    (hk : Γ ⊢[PRAAx] le one K)
    (cap : Γ ⊢[PRAAx] rationalLE (determinant (metricGram G X b m) m) (normalize (ZT.ofNat A) K)) :
    Γ ⊢[PRAAx] rationalLE (determinant (metricGram G (matSub X Y b m) b m) m)
      (normalize (ZT.ofNat (pw (num 4) m*A)) K) :=
  transitive (difference_le G X Y b m sg pg px pd eq)
    (rationalLE_congr (.eqRefl _) (scale_fraction _ _ _ hk).eqSymm
      (multiply_monotone _ _ _ (natCode_nonnegative _) cap))

#print axioms difference_le
#print axioms difference_bound

end LeanProofs.IPRA.Analysis.RationalGramDifference
