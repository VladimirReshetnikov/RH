import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RetainedSourceClearanceGoal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CompletionFrontier

/-!
# The closed judgment from four floors

`CompletionFrontier.grh_of_floors_and_guards` derives `[] ⊢ RiemannIPRA.GRH` from four named
inputs: the source floor `PrincipalSourceFloor.SourceNodeFloor` of the principal character and the
root guard `RetainedCountedMarginGoal.RetainedRootGuard` of the retained characters, each at the
cutoffs `N` and `2N` of the divisor context. The first is a lower bound on the values of a stored
polynomial; the second is a statement about the positions of the roots of a returned split.

`RetainedSourceClearanceGoal.root_guard_of_source_floor` derives the root guard from
`RetainedSourceFloor`, a lower bound on the values of the stored Taylor table of the retained
character. `grh_of_four_floors` composes the two: the closed judgment follows from

* `SourceNodeFloor` at `N` and at `2N`: `|P(z)| ≥ 3/2^(m+2)` for the stored source polynomial of
  the principal function at every listed chart sample near an active left column, outside the
  paid regions;
* `RetainedSourceFloor` at `N` and at `2N`: `|T(z)| ≥ 1/(4D)` for the stored Taylor table of
  every retained character at every rational point of the disk of chart radius `2^{-(γ-1)}` about
  every unresolved vertex.

All four are floors on values of explicit primitive recursive programs at free object variables.
The two kinds differ in the set of points: the principal floor is at the nodes of a finite mesh
(a bounded quantifier), the retained floor at all canonical Gaussian rationals of a disk (an
unbounded quantifier). The thresholds, and the sense in which the retained floor is comparable
to the contract it yields, are discussed in `RetainedSourceClearanceGoal`.

None of the four is proved.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSourceClearanceFrontier

open_ipra
open CompletionInput (divisor divisorContext)
open PrincipalSourceFloor (SourceNodeFloor)
open RetainedCharacterPerronGRHEndpoint (reportCutoff)
open RetainedSourceClearanceGoal (RetainedSourceFloor root_guards_of_source_floors)

/-- **The closed judgment from four floors.** The source floor of the principal character and the
source floor of the retained characters, each at the cutoffs `N` and `2N`, give
`[] ⊢ RiemannIPRA.GRH`. -/
theorem grh_of_four_floors
    (floorN : SourceNodeFloor divisorContext reportCutoff reportCutoff divisor)
    (floor2N : SourceNodeFloor divisorContext reportCutoff (two*reportCutoff) divisor)
    (retainedN : RetainedSourceFloor divisorContext reportCutoff reportCutoff divisor)
    (retained2N : RetainedSourceFloor divisorContext reportCutoff (two*reportCutoff) divisor) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  CompletionFrontier.grh_of_floors_and_guards floorN floor2N
    (root_guards_of_source_floors retainedN retained2N).1
    (root_guards_of_source_floors retainedN retained2N).2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSourceClearanceFrontier
