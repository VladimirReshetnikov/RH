import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSplitGenerator
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiNormSlots
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSplitTable

/-! # Selector data from a splitting of the cyclic generator -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Totient (phi)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (copies)
open RationalDoubleCoset (traceBasis)
open RationalIntegralBlocks (subst_integerRect)
open RationalMatrixAlgebra (subst_integralRect)
open RationalMetricGraph (TraceOrder)
open RationalMetricGraph.TraceOrder (RowGenerator SplitGenerator)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h M m E a C r : PTm n}
variable {A : TraceOrder n} {G : RowGenerator n}

theorem generator_selection (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred p ≐ h*M) (size : Γ ⊢[PRAAx] le m (phi M))
    (gen : SplitGenerator Γ p M A G) (dim : Γ ⊢[PRAAx] A.dim ≐ m)
    (b : Γ ⊢[PRAAx] traceBasis E a C (m*r)) (rt : Γ ⊢[PRAAx] inRegAlg E a (m*r) (copies G.T m r)) :
    Γ ⊢[PRAAx] selectionData p h M G.T m (splitTable G.F p h M m G.z) G.X E a C r := by
  have table := splitTable_spec hp hh level gen.rows
  have it := gen.integer
  have ix := gen.column
  ipra_rw [dim] at table using [subst_splitRows,subst_normalized,subst_splitTable]
  ipra_rw [dim] at it using [subst_integerRect]
  ipra_rw [dim] at ix using [subst_integralRect]
  exact ipra_and [hp,hh,level,size,it,ix,table.andE₁,table.andE₂,b,rt]

#print axioms generator_selection

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
