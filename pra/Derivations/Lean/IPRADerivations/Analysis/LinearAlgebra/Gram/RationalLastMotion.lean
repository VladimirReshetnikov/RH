import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastSummand
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairMotion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricTransport

/-! # The last coordinate and its inverse image

For a block metric, the last coordinate gives the scaled test.
An isometry of the full metric supplies the second test by inversion. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalRowIndependence (subst_transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat hcatMat subst_hcatMat)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricPairing (isometry_nonzero)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (forms)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h H N U p J b : PTm n}

theorem RationalMetricPairing.inverse_image (Y m : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant U b)) :
    Γ ⊢[PRAAx] matEq (matMul U (matMul (ratInv U b) Y b b m) b b m) Y b m :=
  matEq_trans (matEq_symm (matMul_assoc U _ Y b b b m))
    (matEq_trans (matMul_congr_left _ _ _ _ (ratInv_mul_right U _ nz)) (matMul_id_left _ _ _))

namespace RationalMetricGraph

def inverseLast (U p h : PTm n) :=
  matMul (ratInv U (p+h)) (inclusion p h) (p+h) (p+h) h

def movingTests (U p h : PTm n) :=
  hcatMat (inclusion p h) (inverseLast U p h) (p+h) h h

theorem inverse_last_image (nz : Γ ⊢[PRAAx] nonzero (determinant U (p+h))) :
    Γ ⊢[PRAAx] matEq (matMul U (inverseLast U p h) (p+h) (p+h) h) (inclusion p h) (p+h) h :=
  RationalMetricPairing.inverse_image _ _ nz

end RationalMetricGraph

open RationalMetricGraph

namespace PairedDiscriminants.TracePair

theorem last_motion (s : TracePair n) (dim : Γ ⊢[PRAAx] s.v*h ≐ p+h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H (p+h)))
    (iso : Γ ⊢[PRAAx] matEq (metricGram H U (p+h) (p+h)) H (p+h) (p+h))
    (metric : Γ ⊢[PRAAx] matEq H (blockDiagMat J (scaleMat (natCode N) (s.trace h) h h) p h)
      (p+h) (p+h))
    (columns : Γ ⊢[PRAAx] matEq s.Y (movingTests U p h) (p+h) (two*h)) :
    Γ ⊢[PRAAx] s.motion H h N U (inclusion p h) (inverseLast U p h) (reader p h) := by
  dsimp only [motion]
  ipra_rw [dim] using [subst_matEq, subst_matMul, subst_hcatMat, subst_metricGram, forms, subst_transpose]
  have row := matEq_trans (matMul_congr_right _ h (p+h) (p+h) metric)
    (last_forms J (scaleMat (natCode N) (s.trace h) h h) p h)
  exact .andI columns (.andI iso (.andI (inverse_last_image (isometry_nonzero nz iso))
    (.andI row (read_last p h))))

#print axioms last_motion

end PairedDiscriminants.TracePair

end LeanProofs.IPRA.Analysis
