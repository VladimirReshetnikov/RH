import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedLastIsometry
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricTransport

/-! # Read the last coefficient on a forward image

For a square change of metric the inverse exchanges the two forms.
Apply this to shared last columns given on the image of the frame
instead of its inverse image. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat)
open RationalBorderMetric (pairRows)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_id_basis)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing_isometry)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G J Y d : PTm n}

theorem RationalMetricPairing.inverse_isometry
    (nz : Γ ⊢[PRAAx] nonzero (determinant Y d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G Y d d) J d d) :
    Γ ⊢[PRAAx] matEq (metricGram J (ratInv Y d) d d) G d d :=
  matEq_trans (pairing_isometry G J Y (ratInv Y d) (ratInv Y d) d d d iso)
    (matEq_trans (metricGram_congr_matEq (matEq_refl G d d) (ratInv_mul_right Y d nz))
      (metricGram_id_basis G d))

namespace RationalMetricGraph.Coordinates

variable {F p r h s N T U V Z : PTm n}

theorem forward_last_isometry (x : Coordinates n)
    (width : Γ ⊢[PRAAx] r ≐ s*h) (fr : Γ ⊢[PRAAx] x.frame F p h r d)
    (row : Γ ⊢[PRAAx] matEq (matMul (pairingWeight T s h)
      (x.productRows N h r d) (r+h) (r+h) d) (pairRows J F d (r+h)) (r+h) d)
    (ny : Γ ⊢[PRAAx] nonzero (determinant Y d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram J Y d d) J d d)
    (last : Γ ⊢[PRAAx] matEq (matMul (matMul Y F d d (r+h))
      (vcatMat U (identityMat h) r h h) d (r+h) h) (matMul F (vcatMat V Z r h h) d (r+h) h) d h) :
    let C := scaleMat (natCode N) T h h
    Γ ⊢[PRAAx] matEq (metricGram C Z h h) C h h := by
  have map := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) (ratInv Y d) Y F d d d (r+h)))
    (matEq_trans (matMul_congr_left F _ _ _ (ratInv_mul_left Y d ny)) (matMul_id_left _ _ _))
  exact x.frame_last_isometry width fr row (RationalMetricPairing.inverse_isometry ny iso) map last

#print axioms RationalMetricPairing.inverse_isometry
#print axioms forward_last_isometry

end RationalMetricGraph.Coordinates
end LeanProofs.IPRA.Analysis
