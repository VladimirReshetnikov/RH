import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationRow
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerEvaluationBasis

/-! # Normalized evaluation rows for cyclotomic factors

The ordinary and signed-shift bases both use the row of powers of a
lifted root. Its first entry is one, so the same row works with the
standard unit column at every precision. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primitivePeriod teichmullerPower)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralBlocks (integral_of_integer integerBasis_at)
open RationalMatrixValuation (eqAt)
open RationalMetricGraph (evaluationRow evaluationRow_integer evaluation_unit cyclotomic_sum signed_orbit)
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E h w s b : PTm n}

theorem unitBasisEigenrow_of_evaluation (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (eig : Γ ⊢[PRAAx] basisEigenrow p k E h (evaluationRow w h)) :
    Γ ⊢[PRAAx] unitBasisEigenrow p k E (stdCol h zero) h (evaluationRow w h) :=
  .andI (integral_of_integer hp (RationalNegacyclic.integer_standard (i := zero) hh))
    (.andI (integral_of_integer hp (evaluationRow_integer w h))
      (.andI (eqAt hp (evaluation_unit w hh)) eig))

theorem cyclotomic_eigenrow (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (dim : Γ ⊢[PRAAx] h ≐ s*b) (hh : Γ ⊢[PRAAx] lt one h)
    (root : Γ ⊢[PRAAx] primitivePeriod p w (s*succ b)) :
    Γ ⊢[PRAAx] unitBasisEigenrow p k (RationalCyclotomic.basis h s) (stdCol h zero) h
      (evaluationRow (teichmullerPower p k w) h) :=
  unitBasisEigenrow_of_evaluation hp (le_of_lt hh)
    (basisEigenrow_of_root k hp (RationalCyclotomic.algebra (le_of_lt hh) hs dim).andE₁
      (RationalCyclotomic.basis_power hs dim) hh
      (integral_of_integer hp (integerBasis_at (RationalCyclotomic.integer_basis hs dim) hh))
      hs dim (cyclotomic_sum hs dim hh) root)

theorem binary_eigenrow (k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] lt one h)
    (root : Γ ⊢[PRAAx] primitivePeriod p w (h*two)) :
    Γ ⊢[PRAAx] unitBasisEigenrow p k (RationalNegacyclic.basis h) (stdCol h zero) h
      (evaluationRow (teichmullerPower p k w) h) :=
  unitBasisEigenrow_of_evaluation hp (le_of_lt hh)
    (basisEigenrow_of_root k hp (RationalNegacyclic.algebra (le_of_lt hh)).andE₁
      (RationalNegacyclic.basis_power h) hh
      (integral_of_integer hp (integerBasis_at (RationalNegacyclic.integer_basis h) hh))
      (le_of_lt hh) (Common.mul_one_right h).eqSymm (signed_orbit hh) root)

#print axioms unitBasisEigenrow_of_evaluation
#print axioms cyclotomic_eigenrow
#print axioms binary_eigenrow

end LeanProofs.IPRA.Analysis.RationalSplitColumn
