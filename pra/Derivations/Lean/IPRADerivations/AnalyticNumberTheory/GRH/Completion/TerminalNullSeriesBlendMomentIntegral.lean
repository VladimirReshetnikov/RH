import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendMomentSum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelIntegral

/-! Test integrality after applying the interpolation rule to each basis
vector. The weights themselves may have denominators divisible by the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open Primes (prime)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V}

theorem moment_integral (W V T Q : PTm 2) (A : PTm 3) (p r m t j : PTm 1)
    (hp : prime p ∈ theory M x)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      (inst3 (slotScalarMatrix V T) i j t ≐
        RationalFiniteFubini.row (TerminalJetChain.second Q A) i m t) ∈ theory M x)
    (terms : ∀ l : PTm 1, lt l m ∈ theory M x →
       integral p (multiply (inst2 Q l t)
         (RationalFiniteFubini.column (TerminalJetChain.first W A) l r t)) ∈ theory M x) :
    integral p (columnScalar (sampleMatrix W V T) r t j) ∈ theory M x :=
  RationalKernel.integral_of_weighted_columns W Q A p r m t hp
    (moment_sum W V T Q A r m t j data) terms

#print axioms moment_integral

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
