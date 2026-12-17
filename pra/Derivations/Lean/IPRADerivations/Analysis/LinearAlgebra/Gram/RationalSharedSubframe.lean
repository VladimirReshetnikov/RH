import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedFrameProducts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRestrictedMinor

/-! # Nonvanishing and exact size of the retained subframe

Shared isotropic columns allow the final shared columns to be put in
the retained subframe. The negative sign in the product does not
change the metric preserved by the last coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis

open_ipra
open PairedDiscriminants (magnitude)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matNeg zeroMat matNeg_congr_matEq matEq_vcatMat)
open RationalBorderScale (border)
open RationalBorderedColumns (subframe minorBlock subframe_magnitude nonzero_of_magnitude)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matNeg metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B X V p h d j k A C Y N G : PTm n}

theorem RationalMatrixTraceAndProjectors.gram_neg_columns (G V h m : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram G (matNeg V h m) h m) (metricGram G V h m) m m := by
  have left := matEq_trans (matMul_congr_left G m h h (transpose_matNeg (Γ := Γ) V h m))
    (matMul_neg_left _ G m h h)
  refine matEq_trans (matMul_congr_left _ _ _ _ left)
    (matEq_trans (matMul_neg_left _ _ m h m) ?_)
  exact matEq_trans (matNeg_congr_matEq (matMul_neg_right _ V m h m))
    (matEq_symm (matEq_eq_matNeg_of_matAdd_zero (RationalBlockTriangular.matAdd_neg_cancel _ m m)))

namespace RationalMetricGraph.Coordinates

theorem shared_minor (x : Coordinates n)
    (frame : Γ ⊢[PRAAx] x.frame F p h (j+k) d)
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (vcatMat A (identityMat k) j k k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (last : Γ ⊢[PRAAx] matEq (matMul B (vcatMat Y (identityMat h) (j+k) h h) d (j+k+h) h)
      (matMul F (vcatMat X V (j+k) h h) d (j+k+h) h) d h)
    (im : Γ ⊢[PRAAx] integerMatrix (x.products B N h (j+k) d) (j+k+h))
    (nz : Γ ⊢[PRAAx] nonzero (determinant G h))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G V h h) G h h) :
    let M := x.products B N h (j+k) d
    Γ ⊢[PRAAx] magnitude (determinant (subframe M j k h) (j+h)) ≐
      magnitude (determinant (minorBlock M j k h) j)*pw N h := by
  have sign := matEq_trans (matMul_neg_left (Γ := Γ) (border N h) V h h h)
    (matEq_symm (matMul_neg_right _ V h h h))
  have neg := matEq_trans (RationalMatrixTraceAndProjectors.gram_neg_columns G V h h) iso
  exact subframe_magnitude im nz neg (matEq_trans (x.shared_reduction N frame tail last)
    (matEq_vcatMat (matEq_refl _ _ _) sign))

theorem subframe_nonzero {M : PTm n} (hn : Γ ⊢[PRAAx] le one N)
    (lead : Γ ⊢[PRAAx] nonzero (determinant (minorBlock M j k h) j))
    (mag : Γ ⊢[PRAAx] magnitude (determinant (subframe M j k h) (j+h)) ≐
      magnitude (determinant (minorBlock M j k h) j)*pw N h) :
    let a := determinant (subframe M j k h) (j+h)
    Γ ⊢[PRAAx] nonzero a ⋏ quo (magnitude a) (pw N h) ≐ magnitude (determinant (minorBlock M j k h) j) :=
  .andI (nonzero_of_magnitude hn lead mag)
    (Division.quo_eq_mul (Common.pos_of_one_le (pw_one_le hn h)) (mag.eqTrans (mul_comm _ _)))

#print axioms shared_minor
#print axioms subframe_nonzero

end RationalMetricGraph.Coordinates
end LeanProofs.IPRA.Analysis
