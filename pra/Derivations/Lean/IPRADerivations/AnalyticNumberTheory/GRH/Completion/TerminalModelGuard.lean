import IPRADerivations.Foundations.MaximalContexts.Model
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCalibratedSamples

/-! The truth set at a given element of a countable arithmetic model is maximal. The ordinary cofinal guard belongs to the fragment preserved by negative translation. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelGuard

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.NegativeTranslation (Retained)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
export LeanProofs.IPRA.Foundations.GeneratedModels
  (theory maximal)

theorem retained (r : Request) (t : PTm 1) : Retained (r.cofinalGuard t) := by
  refine .and (.and (.qf (le_QF _ _)) (.and (.and (.qf (le_QF _ _))
    (.all (.imp (.qf (le_QF _ _)) (.imp (.qf (lt_QF _ _)) (.qf ?_)))))
    (.qf ⟨trivial,trivial⟩))) (.qf (le_QF _ _))
  exact ⟨trivial,trivial⟩

#print axioms retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelGuard
