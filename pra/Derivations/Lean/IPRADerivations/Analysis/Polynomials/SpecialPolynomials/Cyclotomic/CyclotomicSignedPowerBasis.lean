import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalSignedPowerBasis
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceDerivative
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceKernelNumerator

/-! # Signed power-basis input to the cyclotomic trace program

The row constructor supplies the coefficient program used by the
original trace numerators for every signed input column. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan (readsColumn)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open RationalSignedPowerBasis (polynomial subst_polynomial coefficient_signed)
open TerminalVacuumCyclotomicEmbeddingTrace (coefficients subst_coefficients degree)
open TerminalVacuumCyclotomicEvaluation (coeffBody coefficient_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reads_signed (b : ZB) (P y : PTm n) :
    Γ ⊢[PRAAx] readsColumn coeffBody b (phi P)
      (pairT (coefficients (polynomial b (phi P) y) P) (degree P)) y := by
  unfold readsColumn
  ipra_enter [hi] using [degree,phi,subst_pairT,subst_coefficients,subst_polynomial]
  ipra_scope i sh Δ
  exact (coefficient_at _ _ i).eqTrans (coefficient_signed b (phi (sh P)) (sh y) i hi)

theorem reads_signed_closed (b : ZB) :
    let P : PTm 2 := var 0
    let y : PTm 2 := var 1
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
      (readsColumn coeffBody b (phi P)
        (pairT (coefficients (polynomial b (phi P) y) P) (degree P)) y) :=
  closeUniv 2 (reads_signed b _ _)

#print axioms reads_signed
#print axioms reads_signed_closed

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
