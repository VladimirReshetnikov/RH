import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendSums

/-! The complete weighted sum is the unweighted power sum of the
flattened, rescaled records. Row lengths may vary. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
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

theorem flat_sum (g : Generated M x) (W Y V T : PTm 2) (p R D r H t : PTm 1)
    (data : ∀ i : PTm 1, lt i r ∈ theory M x →
      le (inst2 T i t) H ∈ theory M x ∧
      (inst2 Y i t ≐ powerSum p R D (inst2 V i t) (inst2 T i t)) ∈ theory M x) :
    (RationalFiniteSum.sum (blendBody W Y) r t ≐ powerSum p R D (flatRecords W V T r H t) (r*H)) ∈ theory M x := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  let f := sampleMatrix W V T
  let u := powerData p R D t
  have eq := close (maximal M x) nil (record_rectangle_sum f p R D r H t)
  have h : (RationalFiniteSum.sum (blendBody W Y) r t ≐
      RationalFiniteFubini.rowFirst (termMatrix f) r H u) ∈ theory M x := by
    refine sample_sum_eq g _ _ _ _ _ ?_
    intro i hi
    obtain ⟨ht,read⟩ := data i hi
    have ctx := prepend ht (prepend read nil)
    apply close (maximal M x) ctx
    rw [blend_body_at]
    exact (RationalAlgebra.multiply_congr (.eqRefl _) (item ctx 1)).eqTrans
      ((RationalFiniteFubini.row_sum_at _ _ _ _).eqTrans
        (padded_power_row W V T p R D H t i (item ctx 0))).eqSymm
  have ctx := prepend h (prepend eq nil)
  exact close (maximal M x) ctx ((item ctx 0).eqTrans (item ctx 1).eqSymm)

#print axioms flat_sum

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
