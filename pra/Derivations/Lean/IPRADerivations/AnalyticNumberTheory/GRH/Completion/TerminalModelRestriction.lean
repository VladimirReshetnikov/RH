import IPRADerivations.Foundations.GeneratedModels.Restriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelHull
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelNumerals

/-! The ordinary cofinal guard is universal and descends to the term model. The near estimate is quantifier-free and transfers back to the ambient model. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelHull

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (Restricts)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)

export LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (reflect)

variable (M : PRAModel) (x : M.V)

theorem guard (r : Request) (t : PTm 1) (h : M.tm.Holds (r.cofinalGuard t) ![x]) :
    (hull M x).tm.Holds (r.cofinalGuard t) ![point M x] :=
  (TerminalModelGuard.universal r t (@Restricts M x)
    (@Restricts.qf M x) (@Restricts.and M x) (@Restricts.all M x)).at_point h

#print axioms guard
#print axioms reflect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelHull
