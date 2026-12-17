import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHalfBorder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsotropicBorder

/-! # The determinant of a symmetric form with a repeated border

It suffices to compute one self-pairing and the mixed determinant.
No self-pairing assumption is required on the second family. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (blockDiagMat hcatMat)
open RationalBlockTriangular (zeroMat matAdd matAdd_congr_matEq matAdd_zero_right)
open RationalDivision (rationalEq_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalMetricPairing (pairing)
open RationalOrthogonalBasis (symmetric_congr_matEq)
open RationalPairedBlocks (isotropic_minor)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J C W P F B d j h N r M : PTm n}

theorem paired_border_square
    (sj : Γ ⊢[PRAAx] symmetric J d) (sc : Γ ⊢[PRAAx] symmetric C h)
    (first : Γ ⊢[PRAAx] matEq (matMul (hcatMat W P d (j+j) (h+h)) (firstHalf j h)
      d (j+j+(h+h)) (j+h)) F d (j+h))
    (second : Γ ⊢[PRAAx] matEq (matMul (hcatMat W P d (j+j) (h+h)) (secondHalf j h)
      d (j+j+(h+h)) (j+h)) B d (j+h))
    (self : Γ ⊢[PRAAx] matEq (matAdd (metricGram J F d (j+h)) (endBlock C j h) (j+h) (j+h))
      (zeroMat (j+h) (j+h)) (j+h) (j+h))
    (mix : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (pairing J F B d (j+h)) (j+h)))
      (natCode (pw N r*M))) :
    let H := bordered J (blockDiagMat C C h h) W P d (j+j) (h+h)
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant H (j+j+(h+h)))) (natCode (pw M two*pw N (r+r))) := by
  intro H
  let m := j+j+(h+h)
  let K := blockDiagMat C C h h
  have sk := symmetric_block C C h h sc sc
  have sym := symmetric_congr_matEq (border_gram J K W P d (j+j) (h+h))
    (metricGram_symmetric _ _ _ _ (symmetric_block J K d (h+h) sj sk))
  ipra_rcases signed_border (Γ := Γ) C j h as ⟨diag,off⟩
  have iso := matEq_trans (select_border first first diag) self
  have cross := matEq_trans (select_border (J := J) first second off) (matAdd_zero_right _ _ _)
  have minor := rationalEq_trans (abs_congr (determinant_congr_matEq _ _ _ cross)) mix
  ipra_rcases signed_halves (Γ := Γ) j h as ⟨xx,yy,xy⟩
  have size : Γ ⊢[PRAAx] j+h+(j+h) ≐ j+j+(h+h) := by ipra_ring
  exact isotropic_minor H (firstHalf j h) (secondHalf j h) m (j+h) N r M (r+r)
    sym size xx yy xy iso minor (by ipra_ring)

#print axioms paired_border_square

end LeanProofs.IPRA.Analysis.RationalBorderMetric
