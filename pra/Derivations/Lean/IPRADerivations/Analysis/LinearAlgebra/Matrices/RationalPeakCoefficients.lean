import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPeakRecovery
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwistedRowSums

/-! # Test column independence before applying the inverse metric

The samples and their recovery involve only the row action and
its right factor. The metric enters after this test, through a
single inverse identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open RationalArgmin (rationalLE)
open RationalColumnPeak (full_of_peaks peakTest)
open RationalFullRankSolver (fullColumns full_of_recovery)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalRealification (realify repeatRows)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y Z A G L P R U V m b s r d k z : PTm n} {S : PTm 2}

theorem full_with_inverse (hn : Γ ⊢[PRAAx] nonzero (determinant G b))
    (hf : Γ ⊢[PRAAx] fullColumns (matMul A L b d k) b k) :
    Γ ⊢[PRAAx] fullColumns (matMul (matMul (ratInv G b) A b b d) L b d k) b k := by
  refine full_of_recovery (A := G) hf (matEq_symm ?_)
  have e := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) G (ratInv G b) A b b b d))
    (matEq_trans (matMul_congr_left A b b d (ratInv_mul_right G b hn)) (matMul_id_left A b d))
  exact matEq_trans (matEq_symm (matMul_assoc G _ L b b d k)) (matMul_congr_left L b d k e)

theorem coefficients_full_of_peaks
    (hn : Γ ⊢[PRAAx] nonzero (determinant (realify X Y s s) (s*two)))
    (hz : Γ ⊢[PRAAx] fullColumns Z m k)
    (strict : Γ ⊢[PRAAx] neg (rationalLE U V))
    (test : Γ ⊢[PRAAx] peakTest Z (matMul (actRows (repeatRows S) P (s*two) r d z)
      L (s*two) d k) R m (s*two) k U V) :
    Γ ⊢[PRAAx] fullColumns (matMul (coefficients X Y P S s r d z) L (s*two) d k) (s*two) k :=
  full_with_inverse hn (full_of_peaks hz strict test)

#print axioms full_with_inverse
#print axioms coefficients_full_of_peaks

end LeanProofs.IPRA.Analysis.RationalRowProducts
