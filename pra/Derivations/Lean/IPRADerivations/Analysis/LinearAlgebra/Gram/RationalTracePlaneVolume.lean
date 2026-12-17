import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePositiveAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceLifts

/-! # One volume condition for both source matrices

The extension of the positive block adds only identity diagonal blocks.
For a nonsingular ambient metric its unit volume suffices to turn both
integral changes of metric into integral basis changes.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalAbsoluteProduct (abs_congr)
open RationalBlockMatrices (determinant_blockDiag_id_right)
open RationalBlockTriangular (determinant_blockLowerTri_id_right)
open RationalBorderMetric (nonzero_of_abs)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_trans)
open RationalLatticeBox (rectKey)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSplitColumn (unitVolume basis_of_transport)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A N g t u h W X Y M d : PTm n}

namespace RationalIntegralPlane

theorem positive_volume (N : PTm n) (dim : Γ ⊢[PRAAx] u ≐ g+one+(t+t))
    (unit : Γ ⊢[PRAAx] unitVolume A (g*h)) :
    Γ ⊢[PRAAx] unitVolume (positiveAction A N g t h) (u*h) := by
  let B := correction A N (monus g one*h) (g*h) h
  have eq := rationalEq_trans
    (determinant_blockDiag_id_right (Γ := Γ)
      (RationalBlockTriangular.blockLowerTri A B (RationalMatrixAlgebra.identityMat h) (g*h) h)
      (g*h+h) (t*h+t*h)) (determinant_blockLowerTri_id_right A B (g*h) h)
  have width : Γ ⊢[PRAAx] u*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [dim]; ipra_ring
  ipra_rw [← width] at eq using [RationalArgmin.subst_rationalEq,subst_determinant]
  exact rationalEq_trans (abs_congr eq) unit

end RationalIntegralPlane

namespace PairedDiscriminants

def sourceForms (W A X Y M d : PTm n) :=
  let G := metricGram W A d d
  integerMatrix X d ⋏ integerMatrix Y d ⋏ rectKey X d d M ≐ rectKey Y d d M ⋏
    matEq (metricGram G X d d) W d d ⋏ matEq (metricGram G Y d d) W d d

theorem source_lifts (nz : Γ ⊢[PRAAx] nonzero (determinant W d))
    (unit : Γ ⊢[PRAAx] unitVolume A d) (ok : Γ ⊢[PRAAx] sourceForms W A X Y M d) :
    Γ ⊢[PRAAx] sourceLifts W A X Y M d := by
  dsimp only [sourceForms] at ok
  ipra_rcases ok as ⟨ix,iy,eq,gx,gy⟩
  exact .andI (basis_of_transport nz unit ix gx) (.andI (basis_of_transport nz unit iy gy) eq)

#print axioms RationalIntegralPlane.positive_volume
#print axioms source_lifts

end PairedDiscriminants

end LeanProofs.IPRA.Analysis
