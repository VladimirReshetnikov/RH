import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRestrictedMinor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSharedTails

/-! # Transport leading minors and image tests by rational matrix equality -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBorderedColumns (leading leading_gram minorBlock)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalLattice (matEq_subMat_zero)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTailSystem (necessary solve tailTest)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B F d j k h : PTm n}

namespace RationalBorderedColumns

theorem leading_congr (eq : Γ ⊢[PRAAx] matEq A B (j+k) (j+k)) :
    Γ ⊢[PRAAx] matEq (leading A j k) (leading B j k) j j :=
  matEq_trans (leading_gram A j k) (matEq_trans (metricGram_congr_matEq eq (matEq_refl _ _ _))
    (matEq_symm (leading_gram B j k)))

theorem minor_code (eq : Γ ⊢[PRAAx] matEq A B (j+k+h) (j+k+h)) :
    Γ ⊢[PRAAx] determinant (minorBlock A j k h) j ≐ determinant (minorBlock B j k h) j :=
  determinant_code_eq (leading_congr (leading_congr eq))

end RationalBorderedColumns

namespace RationalIntegralPlane

theorem shared_congr (eq : Γ ⊢[PRAAx] matEq A B d (j+k+h))
    (tests : Γ ⊢[PRAAx] sharedTests B F d j k h) :
    Γ ⊢[PRAAx] sharedTests A F d j k h := by
  have cols := matEq_subMat_zero (le_refl d) (le_add_right (j+k) h) eq
  have tail := tests.andE₁
  unfold tailTest at tail
  exact .andI (necessary (matEq_trans (solve tail) (matMul_congr_left _ _ _ _ (matEq_symm cols))))
    (necessary (matEq_trans (matMul_congr_left _ _ _ _ eq) (solve tests.andE₂)))

end RationalIntegralPlane

#print axioms RationalBorderedColumns.leading_congr
#print axioms RationalBorderedColumns.minor_code
#print axioms RationalIntegralPlane.shared_congr

end LeanProofs.IPRA.Analysis
