import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Integrality of trace pairings

Kronecker products preserve integrality at each prime. Consequently
an integral trace matrix and integral block form have an integral
pairing on arbitrary integral columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect integer_identity integer_mul)
open RationalKroneckerProduct (matKron subst_matKron integralRect_matKron)
open RationalMatrixAlgebra (subst_integralRect)
open RationalMetricPairing (pairing)
open RationalStarAlgebraTraceForm (traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalIntegralBlocks

theorem integer_kron {A B m k r s : PTm n} (ia : Γ ⊢[PRAAx] integerRect A m k)
    (ib : Γ ⊢[PRAAx] integerRect B r s) :
    Γ ⊢[PRAAx] integerRect (matKron A B m k r s) (m*r) (k*s) := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [ia,ib] using
    [rectTests,subst_matKron,subst_prime,subst_integralRect,subst_integerRect]
  exact integralRect_matKron _ _ _ _ _ _ _ hp (integral_of_integer hp ia) (integral_of_integer hp ib)

end RationalIntegralBlocks

namespace RationalMetricGraph

variable {T G X Y u h q : PTm n}

theorem integer_traceForm (it : Γ ⊢[PRAAx] integerMatrix T h)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h)) :
    Γ ⊢[PRAAx] integerMatrix (traceForm T G u h) (u*h) :=
  integer_mul (RationalIntegralBlocks.integer_kron (integer_identity u) it) ig

theorem integral_trace_pair (it : Γ ⊢[PRAAx] integerMatrix T h)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (ix : Γ ⊢[PRAAx] integerRect X (u*h) q) (iy : Γ ⊢[PRAAx] integerRect Y (u*h) q) :
    Γ ⊢[PRAAx] integerMatrix (pairing (traceForm T G u h) X Y (u*h) q) q :=
  integer_mul (integer_mul (integer_transpose ix) (integer_traceForm it ig)) iy

#print axioms integer_traceForm
#print axioms integral_trace_pair

end RationalMetricGraph

end LeanProofs.IPRA.Analysis
