import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendSlots

/-! Equality at the sample terms gives equality of the internal finite sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

namespace FamilyNetwork
variable {M : PRAModel} {x : M.V}

theorem sample_sum_eq (W Y : PTm 2) (N t u : PTm 1)
    (read : ∀ i : PTm 1, lt i N ∈ theory M x →
      (inst2 W i t ≐ inst2 Y i u) ∈ theory M x) :
    (RationalFiniteSum.sum W N t ≐ RationalFiniteSum.sum Y N u) ∈ theory M x :=
  Blend.sum_in_model W Y N t u read

#print axioms sample_sum_eq

end FamilyNetwork

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
