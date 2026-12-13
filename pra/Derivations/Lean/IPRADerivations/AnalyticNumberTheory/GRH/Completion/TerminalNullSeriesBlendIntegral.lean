import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendScalar

/-! Check the sum of scalars only at keys supplied by actual rows.
Zero classes need no assumptions. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open Primes (prime)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def mergedIntegral (Ω : Set (Fm PTm 1)) (p A T : PTm 1) : Prop :=
  ∀ i : PTm 1, lt i T ∈ Ω → integral p (collectedScalar A T (recordKey (entry A i))) ∈ Ω

theorem collected_integral (g : Generated M x) (p A T k : PTm 1)
    (hp : prime p ∈ theory M x) (hk : lt k (keyCount A T) ∈ theory M x)
    (h : mergedIntegral (theory M x) p A T) :
    integral p (powerScalar (entry (collectedTable A T) k)) ∈ theory M x := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ok : integral p (collectedScalar A T k) ∈ theory M x := by
    have split : (collectedScalar A T k ≐ scalarZero) ∈ theory M x ∨
        neg (collectedScalar A T k ≐ scalarZero) ∈ theory M x :=
      close (maximal M x) nil (eq_or_ne (collectedScalar A T k) scalarZero)
    rcases split with zero|nz
    · have ctx := prepend hp (prepend zero nil)
      exact close (maximal M x) ctx (integral_congr p (item ctx 1)
        (TerminalJetExponential.zero_integral _ (item ctx 0)))
    obtain ⟨i,hi,e⟩ := used_key g A T k nz
    have ctx := prepend e (prepend (h i hi) nil)
    exact close (maximal M x) ctx (scalar_at_key p A T i k (item ctx 0) (item ctx 1))
  have ctx := prepend hk (prepend ok nil)
  exact close (maximal M x) ctx (integral_congr p (collected_scalar_at A T k (item ctx 0)) (item ctx 1))

#print axioms collected_integral

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
