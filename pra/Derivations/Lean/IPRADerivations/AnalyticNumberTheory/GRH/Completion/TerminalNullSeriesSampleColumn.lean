import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendMoment

/-! Pull a common inverse through the sum over samples. This lets
interpolation work on the original cells without any branching on
zero coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalArithmetic (multiply)
open TerminalJetExponential (coefficients)
open TerminalFillingKronecker (labelRange)
open GaussianRationalFubini (column_entry)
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

theorem column_ratio (g : Generated M x) (W V T : PTm 2) (K : PTm 3) (L t j z : PTm 1)
    (data : ∀ i : PTm 1, lt i L ∈ theory M x →
      (inst3 (slotScalarMatrix V T) i j t ≐ multiply (inst3 K i j t) z) ∈ theory M x) :
    (columnScalar (sampleMatrix W V T) L t j ≐
      multiply (RationalFiniteFubini.column (TerminalJetChain.first W K) j L t) z) ∈ theory M x := by
  let f := TerminalJetChain.first W (slotScalarMatrix V T)
  let u := pairT j t
  let A := GaussianRationalFubini.columnBody (TerminalJetChain.first W K)
  have nil : Uses (theory M x) [] := by simp [Uses]
  have eq : (RationalFiniteFubini.column f j L t ≐
      RationalSumLinearity.scaledSum A L z u) ∈ theory M x := by
    refine sample_sum_eq g _ _ _ _ _ ?_
    intro i hi
    have ctx := prepend (data i hi) nil
    apply close (maximal M x) ctx
    refine (column_entry f i j t).eqTrans (Prf.eqTrans ?_
      (RationalSumLinearity.scaled_term A i z u).eqSymm)
    unfold f
    rw [TerminalJetChain.first_at]
    refine (multiply_congr (.eqRefl _) (item ctx 0)).eqTrans
      ((multiply_associative _ _ _).eqSymm.eqTrans ((multiply_commutative _ _).eqTrans ?_))
    refine multiply_congr (.eqRefl _) (Prf.eqTrans ?_
      (column_entry (TerminalJetChain.first W K) i j t).eqSymm)
    rw [TerminalJetChain.first_at]
    exact .eqRefl _
  have ctx := prepend eq nil
  exact close (maximal M x) ctx ((column_moment W V T L t j).eqTrans
    ((item ctx 0).eqTrans ((RationalSumLinearity.sum_homogeneous A L z u).eqTrans
      (multiply_commutative _ _))))

#print axioms column_ratio

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
