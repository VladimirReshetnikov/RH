import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendSums

/-! Apply a finite interpolation rule to samples of a scalar expansion.
Cross terms collect by expansion index before testing integrality. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at columnSumBody)
open GaussianRationalFubini (column_entry)
open RationalDeterminantPrimeIntegral (integralTerms integral_sum subst_integral)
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

theorem moment_sum (g : Generated M x) (W V T Q : PTm 2) (A : PTm 3) (r m t j : PTm 1)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      (inst3 (slotScalarMatrix V T) i j t ≐
        RationalFiniteFubini.row (TerminalJetChain.second Q A) i m t) ∈ theory M x) :
    (columnScalar (sampleMatrix W V T) r t j ≐
      columnFirst (TerminalJetChain.tensor W Q A) r m t) ∈ theory M x := by
  let K := TerminalJetChain.tensor W Q A
  have nil : Uses (theory M x) [] := by simp [Uses]
  have eq : (RationalFiniteFubini.column (TerminalJetChain.first W (slotScalarMatrix V T)) j r t ≐
      rowFirst K r m t) ∈ theory M x := by
    refine sample_sum_eq g _ _ _ _ _ ?_
    intro i hi
    have ctx := prepend (data i hi) nil
    apply close (maximal M x) ctx
    refine (column_entry _ _ _ _).eqTrans (Prf.eqTrans ?_
       ((row_sum_at _ _ _ _).eqTrans (TerminalJetChain.row_value W Q A i m t)).eqSymm)
    rw [TerminalJetChain.first_at]
    exact RationalAlgebra.multiply_congr (.eqRefl _) (item ctx 0)
  have ctx := prepend eq nil
  exact close (maximal M x) ctx ((column_moment W V T r t j).eqTrans
    ((item ctx 0).eqTrans (RationalFiniteFubini.fubini K r m t)))

#print axioms moment_sum

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
