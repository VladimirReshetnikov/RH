import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageIntersection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricLeftInverse

/-! # Lower discriminant bound from the projected common lattice

Let X be the integral projection of the common columns W with the
same Gram matrix. If G X lands in M times the column lattice of P,
the lattice cut out by this condition in the saturated span of X
contains X. Its lower discriminant estimate transfers to W. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalCommonIndex

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalGramFactors (disc)
open RationalImageIntersection (basis recover)
open RationalIndependentColumns (metricLeft)
open RationalIntegralBlocks (integerRect)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H J W X Y L G P a b m p t M D u : PTm n}

theorem projected_left
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L W p b p) (identityMat p) p p)
    (gram : Γ ⊢[PRAAx] matEq (metricGram H W b p) (metricGram J X a p) p p) :
    Γ ⊢[PRAAx] matEq (matMul (metricLeft J X a p) X p a p) (identityMat p) p p := by
  have pos := positivePivots_metricGram_of_leftInv H L W b p sh ph inv
  have nz := symmetric_positive_nonzero _ p (metricGram_symmetric _ _ _ _ sh) pos
  have nx := nonzero_of_rationalEq nz (determinant_congr_matEq _ _ p (matEq_symm gram))
  exact matEq_trans (matMul_assoc _ _ X p p a p) (ratInv_mul_left _ p nx)

theorem projected_bound
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L W p b p) (identityMat p) p p)
    (gram : Γ ⊢[PRAAx] matEq (metricGram H W b p) (metricGram J X a p) p p)
    (hm : Γ ⊢[PRAAx] le one M) (ix : Γ ⊢[PRAAx] integerRect X a p)
    (iy : Γ ⊢[PRAAx] integerRect Y m p)
    (eq : Γ ⊢[PRAAx] matEq (matMul G X t a p) (scaleMat (natCode M) (matMul P Y t m p) t p) t p)
    (low : let B := basis X G P a t m p M
      Γ ⊢[PRAAx] le (D*denominatorOf (disc J B a p)) (u*magnitude (disc J B a p))) :
    Γ ⊢[PRAAx] le (D*denominatorOf (disc H W b p)) (u*magnitude (disc H W b p)) := by
  have lx := projected_left sh ph inv gram
  have h := recover lx hm ix iy (matMul_id_right X a p) eq
  have left := matEq_trans (matMul_assoc _ _ _ p a p p)
    (matEq_trans (matMul_congr_right _ p a p h.andE₂) lx)
  have nz := nonzero_det_of_left_inverse _ _ p left
  have g := matEq_trans gram (metricGram_congr_matEq (matEq_refl J a a) (matEq_symm h.andE₂))
  exact sublattice J H _ W _ a b p g h.andE₁ nz low

#print axioms projected_bound

end LeanProofs.IPRA.Analysis.RationalCommonIndex
