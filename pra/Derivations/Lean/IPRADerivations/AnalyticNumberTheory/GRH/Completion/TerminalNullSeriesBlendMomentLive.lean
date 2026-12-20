import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendMomentSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendMomentIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendReady

/-! A slot with a scalar expansion can be certified for aligned_powered
by checking replay and integrality only on its surviving moments. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open RationalDeterminantPrimeIntegral (integral)
open Primes (prime)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem moment_live (W V T Q : PTm 2) (A : PTm 3) (D I P b r m t j : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      (inst3 (slotScalarMatrix V T) i j t ≐
        RationalFiniteFubini.row (TerminalJetChain.second Q A) i m t) ∈ theory M x)
    (check : ∀ l : PTm 1, lt l m ∈ theory M x →
      neg (inst2 Q l t ≐ scalarZero) ∈ theory M x →
      neg (RationalFiniteFubini.column (TerminalJetChain.first W A) l r t ≐ scalarZero) ∈ theory M x →
      integral a.p (multiply (inst2 Q l t)
        (RationalFiniteFubini.column (TerminalJetChain.first W A) l r t)) ∈ theory M x ∧
        a.replaySlots D I (theory M x) P b)
    (nz : neg (columnScalar (sampleMatrix W V T) r t j ≐ scalarZero) ∈ theory M x) :
    integral a.p (columnScalar (sampleMatrix W V T) r t j) ∈ theory M x ∧
      a.replaySlots D I (theory M x) P b := by
  obtain ⟨k,hk,q,moment⟩ := moment_support W V T Q A r m t j data nz
  refine ⟨moment_integral W V T Q A _ _ _ _ _ hp data ?_,(check k hk q moment).2⟩
  intro l hl
  let c := RationalFiniteFubini.column (TerminalJetChain.first W A) l r t
  rcases moment_product_cases (M := M) (x := x) (inst2 Q l t) c with zero|live
  · exact of_derivation (ipra_uses [hp, zero]) (RationalMatrixAlgebra.integral_congr
      (.eqRefl _) Prf.hyp1.eqSymm (TerminalJetExponential.zero_integral _ Prf.hyp0))
  exact (check l hl live.1 live.2).1

#print axioms moment_live

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
