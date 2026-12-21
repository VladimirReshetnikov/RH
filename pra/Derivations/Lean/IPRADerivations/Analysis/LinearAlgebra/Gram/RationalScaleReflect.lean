import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderPositive
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Removing a positive natural scale from a metric

Scaling twice gives the Gram matrix in the basis N I. Its inverse
basis transports positivity back to the original metric. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalGramPullback (metricGram_right_inverse)
open GaussianRationalSyntheticBounds (natCode)
open RationalBorderMetric (nonzero_of_abs)
open RationalBorderScale (border border_abs)
open RationalDivision (rationalEq_refl)
open RationalLiftChainExchange (metricGram_scale_basis metricGram_id_basis)
open RationalLocalInversion (scaleMat scaleMat_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv positivePivots_congr_matEq)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N T h : PTm n}

theorem positive_of_scale (hn : Γ ⊢[PRAAx] le one N) (st : Γ ⊢[PRAAx] symmetric T h)
    (pt : Γ ⊢[PRAAx] positivePivots (scaleMat (natCode N) T h h) h) :
    Γ ⊢[PRAAx] positivePivots T h := by
  let s := natCode N
  let B := border N h
  let X := ratInv B h
  have nz := nonzero_of_abs (pw_one_le hn h) (border_abs N h)
  have inv := ratInv_mul_right B h nz
  have sym := scale_symmetric s st
  have pos := positivePivots_metricGram_of_leftInv _ B X h h (scale_symmetric s sym)
    (scale_positive hn sym pt) inv
  have gram := matEq_trans (metricGram_scale_basis (Γ := Γ) T s (identityMat h) h h)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (metricGram_id_basis T h))
      (matEq_symm (scaleMat_scaleMat s s T h h)))
  exact positivePivots_congr_matEq (metricGram_right_inverse inv gram) pos

#print axioms positive_of_scale

end LeanProofs.IPRA.Analysis.RationalMetricGraph
