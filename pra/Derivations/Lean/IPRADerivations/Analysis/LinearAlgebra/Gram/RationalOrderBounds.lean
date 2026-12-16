import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPrimePower
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralBasisTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMovingPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderPositive

/-! # Trace basis estimates from a bounded dual frame

The trace metric may be supplied through an equality with a
tensor construction. Transfer the witness before applying the
diagonal, positivity and border calculations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalDeterminantOrder (dualWitness dual_congr dual_bounds diagLe)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerBasis integer_basis_trace)
open RationalMatrixAlgebra
open RationalMetricGraph (trace_border_positive trace_border_symmetric)
open RationalPositiveDefiniteInverse (ratInv)
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram basisTraceGram_symmetric)
open RationalSymmetricFactorization (positivePivots symmetric subst_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C h N F W q u : PTm n}

theorem order_bounds (g : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (traceEq : Γ ⊢[PRAAx] matEq F (basisTraceGram E C h) h h)
    (witness : Γ ⊢[PRAAx] dualWitness F W h q u) :
    let T := basisTraceGram E C h
    let H := bordered T N g h
    Γ ⊢[PRAAx] integerMatrix T h ⋏ positivePivots T h ⋏
      diagLe (ratInv T h) (identityMat h) h ⋏ symmetric H (g*h+h) ⋏ positivePivots H (g*h+h) := by
  intro T H
  have st := basisTraceGram_symmetric E a C h star
  have bounds := dual_bounds st (dual_congr traceEq witness)
  have size : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  have sym := trace_border_symmetric N g st
  ipra_rw [size] at sym using [subst_symmetric]
  exact .andI (integer_basis_trace star ic basis) (.andI bounds.andE₁
    (.andI bounds.andE₂ (.andI sym (trace_border_positive g hn st bounds.andE₁))))

#print axioms order_bounds

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
