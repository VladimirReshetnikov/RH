import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRamifiedScale

/-! # Local tests for a normalized sum with projected trace weights

The traces can be computed in a separate representation, for example
on inverse group elements. A single normalized expansion and one
nonzero factor then supply the projection and lift tests at every prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (reciprocal subst_reciprocal)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalIntegralProjection (traceWeights subst_traceWeights integerActions subst_integerActions
  traceWeights_integral)
open RationalLocalClearing (weightedSum subst_weightedSum)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalPrimeValuation (nonzero subst_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U D : PTm 2} {p P M c m k N y x : PTm n}

/-- The expansion of P in translations U with weights tr(M Dᵢ) / c. -/
def traceExpansion (U D : PTm 2) (P M c m k N y x : PTm n) :=
  matEq P (scaleMat (reciprocal c) (weightedSum U (traceWeights D M k N x) m N y) m m) m m

ipra_subst traceExpansion [subst_matEq,subst_scaleMat,subst_reciprocal,subst_weightedSum,
  subst_traceWeights]

theorem weightedProjection_trace (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] nonzero c)
    (idem : Γ ⊢[PRAAx] idempotent M k) (actions : Γ ⊢[PRAAx] integerActions D M k N x)
    (expansion : Γ ⊢[PRAAx] traceExpansion U D P M c m k N y x) :
    Γ ⊢[PRAAx] weightedProjection U p P (traceWeights D M k N x) c m N y :=
  weightedProjection_reciprocal hc (traceWeights_integral hp idem actions) expansion

theorem trace_tests (Z T s f : PTm n) (hc : Γ ⊢[PRAAx] nonzero c)
    (idem : Γ ⊢[PRAAx] idempotent M k) (actions : Γ ⊢[PRAAx] integerActions D M k N x)
    (expansion : Γ ⊢[PRAAx] traceExpansion U D P M c m k N y x) :
    Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      weightedProjection U (var 0) (Syn.shift P) (Syn.shift (traceWeights D M k N x))
        (Syn.shift c) (Syn.shift m) (Syn.shift N) (Syn.shift y) ⋏
      Fm.shift (ramifiedScale Z T c (scaleMat (reciprocal c) Z m s) m s f)) := by
  ipra_enter [hp] with [hc,idem,actions,expansion] using [subst_nonzero,subst_idempotent,
    subst_integerActions,subst_traceExpansion,subst_traceWeights]
  exact .andI (weightedProjection_trace hp hc idem actions expansion) (ramifiedScale_reciprocal _ _ _ _ _ hc)

#print axioms weightedProjection_trace
#print axioms trace_tests

end LeanProofs.IPRA.Analysis.RationalCyclicAction
