import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrincipalSourceFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedCountedMarginGoal

/-!
# The closed judgment from the named inputs of the report side

`RetainedCharacterPerronGRHEndpoint.grh_of_reports_with_computed_principal` turns one uniform
derivation of four report goals into `[] ⊢ RiemannIPRA.GRH`. `CompletionPointwise` opened the
bounded scans of those goals. Two further reductions replaced the pointwise contracts by statements
about the polynomials that the reports are computed from:

* `PrincipalSourceFloor.principal_goals_of_source_floor`: the principal contract follows from
  `SourceNodeFloor`, the floor `|P(z)| ≥ 3/2^(m+2)` on the stored source polynomial of the principal
  character at every listed chart sample of an active left column outside the paid regions;
* `RetainedCountedMarginGoal.slot_goal_of_source_cap`: the retained contract follows from
  `RetainedRootGuard`, which says that no selected root of the counted reference polynomial of a
  retained character lies within `2^(-(γ-1))` of the chart coordinate of an unresolved vertex, and
  `RetainedSourceCircleCap`, a bound for the scheduled Taylor table of that character on the circle
  of the vertex chart.

`grh_of_frontier` composes the two: the closed judgment follows from these three statements at the
two cutoffs `N` and `2N` of the divisor context. All six are properties of explicit primitive
recursive programs at free object variables (the degree, the cutoff, the divisor and the indices of
the node or vertex), with no reference to a prime remainder or to a lattice.

None of the six is proved here. The two source floors and the two root guards are the quantitative
form of the absence of zeros of the Dirichlet L-functions to the right of the critical line, at the
resolution of the reports: this is the content of the hypothesis itself. The two circle caps are
upper bounds on a half-plane of absolute convergence.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CompletionFrontier

open_ipra
open CompletionInput (divisor divisorContext)
open PrincipalSourceFloor (SourceNodeFloor principal_goals_of_source_floor)
open RetainedCharacterPerronGRHEndpoint (reportCutoff)
open RetainedCountedMarginGoal
  (RetainedRootGuard RetainedSourceCircleCap grh_of_retained_guards_and_caps)

/-- **The closed judgment from the six inputs of the report side.** The source floor of the
principal character, the root guard of the retained characters and the circle cap of their Taylor
tables, each at the cutoffs `N` and `2N`, give `[] ⊢ RiemannIPRA.GRH`. -/
theorem grh_of_frontier
    (floorN : SourceNodeFloor divisorContext reportCutoff reportCutoff divisor)
    (floor2N : SourceNodeFloor divisorContext reportCutoff (two*reportCutoff) divisor)
    (guardN : RetainedRootGuard divisorContext reportCutoff reportCutoff divisor)
    (capN : RetainedSourceCircleCap divisorContext reportCutoff reportCutoff divisor)
    (guard2N : RetainedRootGuard divisorContext reportCutoff (two*reportCutoff) divisor)
    (cap2N : RetainedSourceCircleCap divisorContext reportCutoff (two*reportCutoff) divisor) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_retained_guards_and_caps (principal_goals_of_source_floor floorN floor2N).1
    (principal_goals_of_source_floor floorN floor2N).2 guardN capN guard2N cap2N

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CompletionFrontier
