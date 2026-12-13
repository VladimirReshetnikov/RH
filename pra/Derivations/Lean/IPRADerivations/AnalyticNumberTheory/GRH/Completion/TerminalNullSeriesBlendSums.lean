import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendSlots

/-! Pass from a pointwise sample computation in a generated model
to the equality of the internal finite sums. -/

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

theorem sample_sum_eq (g : Generated M x) (W Y : PTm 2) (N t u : PTm 1)
    (read : ∀ i : PTm 1, lt i N ∈ theory M x →
      (inst2 W i t ≐ inst2 Y i u) ∈ theory M x) :
    (RationalFiniteSum.sum W N t ≐ RationalFiniteSum.sum Y N u) ∈ theory M x := by
  have eq : Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 W (var 0) (Syn.shift t) ≐ inst2 Y (var 0) (Syn.shift u)) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact read
  have ctx := prepend eq (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (TerminalJetChain.sum_eq _ _ _ _ _ (item ctx 0))

#print axioms sample_sum_eq

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
