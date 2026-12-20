import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendScalar
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-! Check the sum of scalars only at keys supplied by actual rows.
Zero classes need no assumptions. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open RationalDeterminantPrimeIntegral (integral)
open Primes (prime)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V}

def mergedIntegral (Ω : Set (Fm PTm 1)) (p A T : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i T ∈ Ω → integral p (collectedScalar A T (recordKey (entry A i))) ∈ Ω

theorem collected_integral (p A T k : PTm 1)
    (hp : prime p ∈ theory M x) (hk : lt k (keyCount A T) ∈ theory M x)
    (h : mergedIntegral (theory M x) p A T) :
    integral p (powerScalar (entry (collectedTable A T) k)) ∈ theory M x := by
  have ok : integral p (collectedScalar A T k) ∈ theory M x := by
    rcases collected_scalar_cases (M := M) (x := x) A T k with zero|⟨_, i, hi, e⟩
    · exact of_derivation (ipra_uses [hp, zero]) (RationalMatrixAlgebra.integral_congr
        (.eqRefl p) Prf.hyp1.eqSymm (TerminalJetExponential.zero_integral _ Prf.hyp0))
    exact of_derivation (ipra_uses [e, h i hi]) (scalar_at_key p A T i k Prf.hyp0 Prf.hyp1)
  exact of_derivation (ipra_uses [hk, ok]) (RationalMatrixAlgebra.integral_congr (.eqRefl p)
    (collected_scalar_at A T k Prf.hyp0).eqSymm Prf.hyp1)

#print axioms collected_integral

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
