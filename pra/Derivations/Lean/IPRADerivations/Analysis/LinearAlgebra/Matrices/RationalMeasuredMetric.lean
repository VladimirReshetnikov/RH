import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # Extending a metric along a rational injection

Pull back the source metric along the computed left inverse. Its restriction
to the image recovers the source metric. For a square change of basis the
left inverse is itself injective, so positivity is preserved. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalFullRankSolver (fullColumns leftInverse subst_leftInverse left_inverse)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq
  metricGram_id_basis metricGram_scale_metric)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricGram_symmetric)
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G R A L m : PTm n}

def measuredMetric (G R L m : PTm n) := metricGram G (leftInverse R L m) m L

ipra_subst measuredMetric [subst_metricGram,subst_leftInverse]

theorem gram_of_left_inverse (G : PTm n)
    (inv : Γ ⊢[PRAAx] matEq (matMul A R m L m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (metricGram (metricGram G A m L) R L m) G m m :=
  matEq_trans (matEq_symm (metricGram_right_factor G A R m L m))
    (matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) inv) (metricGram_id_basis G m))

theorem measured_gram (G : PTm n) (rank : Γ ⊢[PRAAx] fullColumns R L m) :
    Γ ⊢[PRAAx] matEq (metricGram (measuredMetric G R L m) R L m) G m m :=
  gram_of_left_inverse G (left_inverse _ _ _ rank)

theorem measured_scaled (u G : PTm n) (rank : Γ ⊢[PRAAx] fullColumns R L m) :
    Γ ⊢[PRAAx] matEq (metricGram (measuredMetric (scaleMat u G m m) R L m) R L m)
      (scaleMat u G m m) m m :=
  measured_gram _ rank

theorem measured_scale_eq (u G R L m : PTm n) :
    Γ ⊢[PRAAx] matEq (measuredMetric (scaleMat u G m m) R L m)
      (scaleMat u (measuredMetric G R L m) L L) L L :=
  metricGram_scale_metric u G _ m L

theorem measured_symmetric (R L : PTm n) (sg : Γ ⊢[PRAAx] symmetric G m) :
    Γ ⊢[PRAAx] symmetric (measuredMetric G R L m) L :=
  metricGram_symmetric G _ m L sg

theorem measured_positive (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (rank : Γ ⊢[PRAAx] fullColumns R m m) :
    Γ ⊢[PRAAx] positivePivots (measuredMetric G R m m) m :=
  positivePivots_metricGram_of_leftInv G R _ m m sg pg
    (right_of_equal_width (.eqRefl m) (left_inverse _ _ _ rank))

#print axioms measured_gram
#print axioms measured_scaled
#print axioms measured_scale_eq
#print axioms measured_symmetric
#print axioms measured_positive

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
