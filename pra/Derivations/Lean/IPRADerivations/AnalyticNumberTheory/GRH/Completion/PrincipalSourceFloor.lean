import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrincipalSourceFloorEligible

/-!
# The principal pointwise contract from a floor on the source polynomial

`CompletionPointwise.PrincipalNodeGoal Γ N y q` asks for the node test `computedPowerNode` at
every node `(i, j, k)` of the principal report scan. This module reduces it to one statement
about the stored source polynomial, `SourceNodeFloor Γ N y q`:

  at every node of the scan that lies outside the thirteen paid regions,
  `|P(z)| ≥ 3/2^(m+2)`.

Here `J = reportJT q y`, `L = reportLT N`, `P = source q J (reportSplitStage q J L + 1)` is the
stored source polynomial of the principal function at the report stage, `m = meshExponent q J L`,
and `z = chartPoint (vertexCenter J S H j) u` is the chart point of the sample `u`, entry `k` of
the signed chart list, in the chart of row `j`. A node of the scan is a left column `i < 2S` at or
after the first active column, a row `j ≤ 2HS`, and a listed sample `u` in the unit disk within
the distance `(M+B)/(BM)` of the vertex query of column `i` (`M` the clearance mesh,
`B = 2^(separationPrecision L)`). The paid regions are the thirteen guards
`PrincipalSourceFloorNode.paidGuards` of the node test, listed in that module.

Proved:

* `principal_node_of_source_floor`: `SourceNodeFloor Γ N y q`, with `1 ≤ q` and `100 ≤ N` in `Γ`,
  gives `PrincipalNodeGoal Γ N y q`;
* `principal_report_of_source_floor`: the same hypotheses give `computedPowerReport q N y`;
* `principal_goals_of_source_floor`: in the divisor context of the final receiver, the source
  floor at the cutoffs `N` and `2N` gives both principal pointwise contracts;
* `grh_of_source_floor_and_retained`: these two source floors and the two retained vertex
  contracts give the closed judgment.

Not proved: `SourceNodeFloor` itself, at either cutoff. It is the only principal input left: an
explicit named hypothesis of every theorem here. The retained contracts `RetainedVertexGoal`
remain hypotheses of `grh_of_source_floor_and_retained`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalSourceFloor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CompletionInput (divisor divisorContext divisor_pos cutoff_ge)
open CompletionPointwise (PrincipalNodeGoal RetainedVertexGoal principalNodeContext
  principalNodeTest principal_of_nodes grh_of_pointwise_reports)
open CountedDiskPrincipalAllModuliRealReport (computedPowerReport)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianRationalSquareGrid (grid)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT)
open PrincipalSourceFloorEligible (eligible_at_node)
open PrincipalSourceFloorNode (paidGuards sourceFloorAt node_of_source_floor)
open RetainedCharacterPerronGRHEndpoint (reportCutoff)
open RightGridVertexMargin (liftGrid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The context of a node of the principal scan outside the paid regions: the thirteen guards of
the node test, at the terms the node test reads, in front of the node context. -/
def sourceNodeContext (Γ : List (Fm PTm n)) (N y q : PTm n) : List (Fm PTm (n+3)) :=
  let J := reportJT q y
  let L := reportLT N
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let S := denominatorT q' L' H' (resolutionT q' L' H')
  let s (v : PTm (n+2)) := Syn.shift v
  let M := mesh q' J' (succ (reportSplitStage q' J' L')) (clearanceDenominator q' J' L')
  let u := entry (grid one (s M)) (var 0)
  paidGuards (s q') (s J') (s L') (s S) (s H') (s (var 0)) u ++ principalNodeContext Γ N y q

/-- **The source floor.** For the stored source polynomial `P` of the principal function at the
report stage `reportSplitStage q J L + 1` and `m = meshExponent q J L`:

  `|P(z)| ≥ 3/2^(m+2)`

at the chart point `z` of every listed chart sample `u` (index `var 0`) of row `var 1` that lies
in the unit disk within the distance `(M+B)/(BM)` of the vertex query of a left column
`var 2 < 2S` at or after the first active column, and outside the thirteen paid regions
(`PrincipalSourceFloorNode.paidGuards`). The column, the row and the list index are free object
variables; `q`, `N`, `y` are arbitrary terms over the context `Γ`. -/
def SourceNodeFloor (Γ : List (Fm PTm n)) (N y q : PTm n) : Prop :=
  sourceNodeContext Γ N y q ⊢[PRAAx] principalNodeTest sourceFloorAt N y q

/-- **Principal contract from the source floor.** -/
theorem principal_node_of_source_floor (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le (num 100) N) (floor : SourceNodeFloor Γ N y q) :
    PrincipalNodeGoal Γ N y q := by
  have e := eligible_at_node (Γ := Γ) N y q hq hN
  exact node_of_source_floor _ _ _ _ _ _ _ _ e floor

/-- The source floor closes the principal report scan. -/
theorem principal_report_of_source_floor (N y q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hN : Γ ⊢[PRAAx] le (num 100) N) (floor : SourceNodeFloor Γ N y q) :
    Γ ⊢[PRAAx] computedPowerReport q N y :=
  principal_of_nodes N y q (principal_node_of_source_floor N y q hq hN floor)

/-- **Both cutoffs.** In the divisor context of the final receiver, the source floor at the
cutoffs `N` and `2N`, on the scale of `N`, gives both principal pointwise contracts. The side
conditions `1 ≤ q` and `100 ≤ N` hold in that context. -/
theorem principal_goals_of_source_floor
    (sN : SourceNodeFloor divisorContext reportCutoff reportCutoff divisor)
    (s2N : SourceNodeFloor divisorContext reportCutoff (two*reportCutoff) divisor) :
    PrincipalNodeGoal divisorContext reportCutoff reportCutoff divisor ∧
      PrincipalNodeGoal divisorContext reportCutoff (two*reportCutoff) divisor :=
  ⟨principal_node_of_source_floor _ _ _ divisor_pos cutoff_ge sN,
    principal_node_of_source_floor _ _ _ divisor_pos cutoff_ge s2N⟩

/-- **Conditional assembly.** The source floor at the two cutoffs and the retained vertex contract
at the two cutoffs suffice for the closed object judgment. -/
theorem grh_of_source_floor_and_retained
    (sN : SourceNodeFloor divisorContext reportCutoff reportCutoff divisor)
    (s2N : SourceNodeFloor divisorContext reportCutoff (two*reportCutoff) divisor)
    (rN : RetainedVertexGoal divisorContext reportCutoff reportCutoff divisor)
    (r2N : RetainedVertexGoal divisorContext reportCutoff (two*reportCutoff) divisor) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_pointwise_reports (principal_goals_of_source_floor sN s2N).1
    (principal_goals_of_source_floor sN s2N).2 rN r2N

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalSourceFloor
