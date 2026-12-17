import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderedIsometry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBorderRestriction

/-! # Exact determinant after restricting the initial coordinates

The initial minor is taken before the restriction of the bordered
matrix. The last columns only need to be known on the original form. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalBorderedColumns

open_ipra
open PairedDiscriminants (magnitude subst_magnitude)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderScale (border)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_identity integer_vcat integer_zero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M I Y G U N r j k h : PTm n}

theorem magnitude_restrict (im : Γ ⊢[PRAAx] integerMatrix M (r+h))
    (ii : Γ ⊢[PRAAx] integerRect I r j)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G h))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G U h h) G h h)
    (last : Γ ⊢[PRAAx] matEq (matMul M
      (vcatMat (matMul I Y r j h) (identityMat h) r h h) (r+h) (r+h) h)
      (vcatMat (zeroMat r h) (matMul (border N h) U h h h) r h h) (r+h) h) :
    Γ ⊢[PRAAx] magnitude (determinant (restrictForm M I r j h) (j+h)) ≐
      magnitude (determinant (metricGram (leading M r h) I r j) j)*pw N h := by
  refine (magnitude_of_isometry (integer_restrict im ii) nz iso (restrict_last last)).eqTrans ?_
  ipra_congr (magnitude (var 0) * var 1 : PTm 2) with [determinant_code_eq (restrict_leading M I r j h), .eqRefl (pw N h)]
    using [subst_magnitude, PTm.subst_mul]

def subframe (M j k h : PTm n) := restrictForm M (initial j k) (j+k) j h

def minorBlock (M j k h : PTm n) := leading (leading M (j+k) h) j k

theorem subframe_magnitude (im : Γ ⊢[PRAAx] integerMatrix M (j+k+h))
    (nz : Γ ⊢[PRAAx] nonzero (determinant G h))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G U h h) G h h)
    (last : Γ ⊢[PRAAx] matEq (matMul M
      (vcatMat (matMul (initial j k) Y (j+k) j h) (identityMat h) (j+k) h h) (j+k+h) (j+k+h) h)
      (vcatMat (zeroMat (j+k) h) (matMul (border N h) U h h h) (j+k) h h) (j+k+h) h) :
    Γ ⊢[PRAAx] magnitude (determinant (subframe M j k h) (j+h)) ≐
      magnitude (determinant (minorBlock M j k h) j)*pw N h := by
  have ii : Γ ⊢[PRAAx] integerRect (initial j k) (j+k) j := integer_vcat (integer_identity (Γ := Γ) j) (integer_zero k j)
  refine (magnitude_restrict im ii nz iso last).eqTrans ?_
  unfold minorBlock
  have eq := matEq_symm (leading_gram (Γ := Γ) (leading M (j+k) h) j k)
  ipra_congr (magnitude (var 0) * var 1 : PTm 2) with [determinant_code_eq eq, .eqRefl (pw N h)]
    using [subst_magnitude, PTm.subst_mul]

#print axioms magnitude_restrict
#print axioms subframe_magnitude

end LeanProofs.IPRA.Analysis.RationalBorderedColumns
