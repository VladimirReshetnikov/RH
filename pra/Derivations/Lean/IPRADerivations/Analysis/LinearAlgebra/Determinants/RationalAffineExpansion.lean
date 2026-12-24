import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalAffineWord
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedCommonDenominator

/-! # The determinant on an integral matrix line as a signed affine sum

Sum the rational identities with common denominator one. This
uses precisely the word count of the scalar determinant program. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count)
open AffineDifference (parameters terms total subst_parameters subst_total)
open RationalArithmetic (represents)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalScalarDeterminantGaussianEmbedding (determinant signedBody)
open RationalSignedCommonDenominator (sum_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem expansion (P Q d : PTm 1) (i y : PTm n)
    (hp : Γ ⊢[PRAAx] integerMatrix (inst1 P y) (inst1 d y))
    (hq : Γ ⊢[PRAAx] integerMatrix (inst1 Q y) (inst1 d y)) :
    Γ ⊢[PRAAx] represents
      (determinant (line (inst1 P y) (inst1 Q y) (inst1 d y) i) (inst1 d y))
      (total (coeff P d) (coeff Q d) (orientation d) (inst1 d y) (count (inst1 d y)) zero i y) one := by
  refine sum_represents signedBody (terms _ _ _) _ _ (parameters _ _ _ _) _ (le_refl one) ?_
  ipra_enter [_hr] with [hp,hq] using
    [subst_integerMatrix,subst_inst1,subst_pairT,subst_line,subst_parameters]
  exact word_term _ _ _ _ _ _ hp hq

#print axioms expansion

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
