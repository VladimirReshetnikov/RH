import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMinorBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestFamilyBound

/-! # An upper bound from the exact absolute value of a test determinant -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (le_abs)
open RationalArgmin (rationalEq rationalLE eq_le transitive)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq)
open RationalIntegerNormalization (normalize)
open private clear_fraction from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestFamilyBound
open private cancel_positive_rationalLE positive_natCode_of_pos from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)} {U A P : PTm n}

theorem exact_test_cap (hd : Γ ⊢[PRAAx] le one P)
    (eq : Γ ⊢[PRAAx] rationalEq (multiply (natCode P) (scalarAbs U)) (natCode A)) :
    Γ ⊢[PRAAx] rationalLE U (normalize (ZT.ofNat A) P) := by
  exact transitive (le_abs U) (cancel_positive_rationalLE (positive_natCode_of_pos _ hd)
    (transitive (eq_le eq) (eq_le (rationalEq_of_eq (clear_fraction _ _ hd)))))

open RationalArgmin (rationalLE_congr)
open RationalBlockTriangular (zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix integer_det_square_at)
open RationalDivision (multiply_rationalEq_congr)
open RationalGramFactors (disc)
open RationalMatrixAlgebra (matEq matEq_trans determinant_congr_matEq)
open RationalMetricPairing (pairing)
open RationalResidualBlock (residual residual_pairing)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (values)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

/-- Keep the denominator of the test determinant even when it is not a square. -/
theorem residual_minor_at {H E X Y R b p q z : PTm n}
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (orth : Γ ⊢[PRAAx] matEq (values H E X b q p) (zeroMat q p) q p)
    (int : Γ ⊢[PRAAx] integerMatrix R q)
    (pair : Γ ⊢[PRAAx] matEq (pairing H E Y b q) R q q)
    (low : Γ ⊢[PRAAx] le z (magnitude (determinant R q)))
    (hp : Γ ⊢[PRAAx] le one P)
    (eq : Γ ⊢[PRAAx] rationalEq (multiply (natCode P) (scalarAbs (disc H E b q))) (natCode A)) :
    let D := disc H (residual H X Y b p q) b q
    Γ ⊢[PRAAx] le (pw z two*P*denominatorOf D) (magnitude D*A) := by
  have r := matEq_trans (residual_pairing H E X Y b p q orth) pair
  have det := determinant_congr_matEq _ _ q r
  have cs := rationalLE_congr (multiply_rationalEq_congr det det) (.eqRefl _)
    (RationalMetricPairing.cauchy_schwarz E (residual H X Y b p q) q hb sh ph)
  exact lower_of_product_at hp (transitive (integer_det_square_at R q int low) cs)
    (disc_nonnegative _ q hb sh ph) (exact_test_cap hp eq)

#print axioms exact_test_cap
#print axioms residual_minor_at

end LeanProofs.IPRA.Analysis.PairedDiscriminants
