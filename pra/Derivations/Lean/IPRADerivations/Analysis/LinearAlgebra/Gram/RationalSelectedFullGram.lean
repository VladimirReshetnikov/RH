import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalExactTestCap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestTransfer

/-! # A full selection keeps the exact denominator of the test determinant -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude residual_minor_at)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_multiply_congr rationalEq_refl rationalEq_trans)
open RationalExceptionalImage (selector minor certificate)
open RationalGramFactors (disc)
open RationalMatrixAlgebra
open RationalResidualBlock (residual)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {C H E R X b p q e z P A : PTm n}

theorem full_minor_at
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (orth : Γ ⊢[PRAAx] matEq (values H E C b e p) (zeroMat e p) e p)
    (full : Γ ⊢[PRAAx] e ≐ q)
    (data : Γ ⊢[PRAAx] certificate (values H E X b e q) R e q)
    (low : Γ ⊢[PRAAx] le z (magnitude (determinant (minor (values H E X b e q) R e q) q)))
    (hp : Γ ⊢[PRAAx] le one P)
    (eq : Γ ⊢[PRAAx] rationalEq (multiply (natCode P) (scalarAbs (disc H E b e))) (natCode A)) :
    let D := disc H (residual H C X b p q) b q
    Γ ⊢[PRAAx] le (pw z two*P*denominatorOf D) (magnitude D*A) := by
  unfold certificate at data
  ipra_rcases data as ⟨rk,ir,_,pair⟩
  let J := selector (values H E X b e q) e q
  have gram := abs_congr (full_gram H E b full (preserve rk))
  exact residual_minor_at hb sh ph (kills J q orth) ir
    (matEq_trans (evaluate H E J X b e q q) pair) low hp
    (rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) gram) eq)

#print axioms full_minor_at

end LeanProofs.IPRA.Analysis.RationalSelectedTests
