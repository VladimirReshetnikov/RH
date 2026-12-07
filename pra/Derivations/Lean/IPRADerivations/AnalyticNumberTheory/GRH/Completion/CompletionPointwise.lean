import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CompletionInput

/-!
# The two producer contracts in pointwise form

The four local goals of `CompletionInput` are bounded scans written with object quantifiers. This
module opens the scans: it states, with the grid indices as free object variables, the one
derivation that a retained vertex needs (`RetainedVertexGoal`, `RetainedSlotGoal`) and the one
derivation that a principal node needs (`PrincipalNodeGoal`), and proves that these give the
scans (`retained_of_vertices`, `retained_of_slots`, `principal_of_nodes`) and hence, at the two
cutoffs, the closed judgment (`grh_of_pointwise_reports`).

Nothing here is an estimate: the pointwise goals are hypotheses. They are the exact statements,
with their guards, that the analytic part of the argument has to derive.

* Retained vertex `(i, j)` (`i = var 1` the column, `j = var 0` the row): in the original active
  range, strictly left of the first column covered by the all-character collar, and outside the
  disk at one, the low-ordinate strip and the seven-modulus band, the least stored squared norm of
  the retained characters is at least `1/D²`.
* Principal node `(i, j, k)` (`i = var 2`, `j = var 1`, `k = var 0` the index in the signed chart
  list): at a listed chart sample in the unit disk near the vertex query, left of the Euler line,
  the node test `computedPowerNode` holds.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CompletionPointwise

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CompletionInput (divisor divisorContext PrincipalAtBase PrincipalAtDouble RetainedAtBase
  RetainedAtDouble grh_of_local_reports)
open CountedDiskPrincipalAllModuliRealReport (computedPowerNode computedPowerReport)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalRawReport (NodeTest reportTest vertexTest)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexQuery)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSquareGrid (grid)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (vertexSamples)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize)
open RetainedCharacterPerronGRHEndpoint (reportCutoff)
open RetainedReportLeftFrontier (firstCovered)
open RetainedReportVertexMinimum (minimumAt minimum_floor_iff)
open RetainedStrictLeftReport (remainingOutsideWideOrdinate)
open RightGridVertexMargin (liftGrid)

variable {n : ℕ}

/-! ### Retained vertices -/

/-- The three outside-region guards of a retained vertex: outside the disk at one, outside the
low-ordinate strip around real part one, and outside the common band of the seven small moduli. -/
def retainedOutside {k : ℕ} (Q J S H i j : PTm k) : Fm PTm k :=
  (RetainedLocalAxisReport.outside Q J S i j ⋏ RetainedLowOrdinateReport.outside Q J S i j) ⋏
    SmallOrdinateBandDispatch.outsideWide Q S H j

/-- The hypotheses of a retained vertex `(var 1, var 0)` over the context `Γ`: the outside-region
guards, the column before the first covered column, the column at or after the first active
column, and the row and column inside the original grid. -/
def retainedVertexContext (Γ : List (Fm PTm n)) (N y q : PTm n) : List (Fm PTm (n+2)) :=
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let up := @liftGrid n
  retainedOutside (up q) (up J) (up S) (up H) (var 1) (var 0) ::
    lt (var 1) (firstCovered (up q) (up J) (up S)) ::
    le (up (firstT q L H D)) (var 1) ::
    lt (var 0) (up (succ (two*H*S))) ::
    lt (var 1) (up (succ (num 4*S))) :: (Γ.map Fm.shift).map Fm.shift

/-- The floor on the least retained squared norm at the vertex `(var 1, var 0)`. -/
def retainedVertexFloor (N y q : PTm n) : Fm PTm (n+2) :=
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let up := @liftGrid n
  minimumAt (up q) (up J) (up D) (up S) (up H) (var 1) (var 0)

/-- **Retained contract, per vertex.** -/
def RetainedVertexGoal (Γ : List (Fm PTm n)) (N y q : PTm n) : Prop :=
  retainedVertexContext Γ N y q ⊢[PRAAx] retainedVertexFloor N y q

/-- The per-vertex contract closes the retained scan. -/
theorem retained_of_vertices {Γ : List (Fm PTm n)} (N y q : PTm n)
    (h : RetainedVertexGoal Γ N y q) : Γ ⊢[PRAAx] remainingOutsideWideOrdinate N y q :=
  .allI (.allI (.impI (.impI (.impI (.impI (.impI h))))))

/-- The retained scan gives the per-vertex contract, so the two are equivalent. -/
theorem vertices_of_retained {Γ : List (Fm PTm n)} (N y q : PTm n)
    (h : Γ ⊢[PRAAx] remainingOutsideWideOrdinate N y q) : RetainedVertexGoal Γ N y q := by
  have column := h.allOpen.allOpen.wk.impE Prf.hyp0
  have row := column.wk.impE Prf.hyp0
  have first := row.wk.impE Prf.hyp0
  have frontier := first.wk.impE Prf.hyp0
  exact frontier.wk.impE Prf.hyp0

/-- The stored squared norm of the retained slot `var 0` at the vertex `(var 2, var 1)` is at
least `1/D²`. -/
def retainedSlotFloor (N y q : PTm n) : Fm PTm (n+3) :=
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S := denominatorT q L H D
  let up := @liftGrid n
  rationalLE (Syn.shift (normalize (ZT.ofNat one) (up D*up D)))
    (entry (Syn.shift (vertexSamples (up q) (up J) (samplingPrecisionT (up D)) (up S) (up H) (var 1) (var 0)))
      (succ (var 0)))

/-- **Retained contract, per character slot.** The slot index `var 0` ranges over the retained
ordinals `r < count q`; ordinal `r` reads slot `r + 1` of the stored array. -/
def RetainedSlotGoal (Γ : List (Fm PTm n)) (N y q : PTm n) : Prop :=
  (lt (var 0) (Syn.shift (count (liftGrid q))) :: (retainedVertexContext Γ N y q).map Fm.shift)
    ⊢[PRAAx] retainedSlotFloor N y q

/-- The per-slot contract gives the per-vertex contract: the computed minimum is one of the slots. -/
theorem vertices_of_slots {Γ : List (Fm PTm n)} (N y q : PTm n)
    (h : RetainedSlotGoal Γ N y q) : RetainedVertexGoal Γ N y q :=
  (minimum_floor_iff _ _ _).andE₂.impE (.allI (.impI h))

/-- The per-slot contract closes the retained scan. -/
theorem retained_of_slots {Γ : List (Fm PTm n)} (N y q : PTm n)
    (h : RetainedSlotGoal Γ N y q) : Γ ⊢[PRAAx] remainingOutsideWideOrdinate N y q :=
  retained_of_vertices N y q (vertices_of_slots N y q h)

/-! ### Principal nodes -/

/-- The hypotheses of a vertex `(var 1, var 0)` of the principal scan over `Γ`: left of the Euler
line, at or after the first active column, and inside the original grid. -/
def principalVertexContext (Γ : List (Fm PTm n)) (N y q : PTm n) : List (Fm PTm (n+2)) :=
  let J := reportJT q y
  let L := reportLT N
  let H := J+num 8
  let D := resolutionT q L H
  let S₀ := denominatorT q L H D
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let S := denominatorT q' L' H' (resolutionT q' L' H')
  lt (var 1) (two*S) :: le (liftGrid (firstT q L H D)) (var 1) ::
    lt (var 0) (liftGrid (succ (two*H*S₀))) ::
    lt (var 1) (liftGrid (succ (num 4*S₀))) :: (Γ.map Fm.shift).map Fm.shift

/-- The hypotheses of a node of the principal scan: the sample `u`, entry `var 0` of the signed
chart list, lies in the unit disk and within the prescribed distance of the vertex query. -/
def principalNodeContext (Γ : List (Fm PTm n)) (N y q : PTm n) : List (Fm PTm (n+3)) :=
  let J := reportJT q y
  let L := reportLT N
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let S := denominatorT q' L' H' (resolutionT q' L' H')
  let s (v : PTm (n+2)) := Syn.shift v
  let M := mesh q' J' (succ (reportSplitStage q' J' L')) (clearanceDenominator q' J' L')
  let B := unit (separationPrecision L')
  let xs := grid one (s M)
  let u := entry xs (var 0)
  distanceBounded (s (vertexQuery S (var 1))) u (s M+s B) (s B*s M) :: bounded u one one ::
    lt (var 0) (length xs) :: (principalVertexContext Γ N y q).map Fm.shift

/-- A node test at the node `(var 2, var 1, var 0)`. -/
def principalNodeTest (test : NodeTest (n+3)) (N y q : PTm n) : Fm PTm (n+3) :=
  let J := reportJT q y
  let L := reportLT N
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let S := denominatorT q' L' H' (resolutionT q' L' H')
  let s (v : PTm (n+2)) := Syn.shift v
  let M := mesh q' J' (succ (reportSplitStage q' J' L')) (clearanceDenominator q' J' L')
  let xs := grid one (s M)
  let u := entry xs (var 0)
  test (s q') (s J') (s L') (s S) (s H') (s (var 0)) u

/-- A node test derived at every node closes its report scan. -/
theorem report_of_nodes {Γ : List (Fm PTm n)} (test : NodeTest (n+3)) (N y q : PTm n)
    (h : principalNodeContext Γ N y q ⊢[PRAAx] principalNodeTest test N y q) :
    Γ ⊢[PRAAx] reportTest test q N y :=
  .allI (.allI (.impI (.impI (.impI (.impI (.allI (.impI (.impI (.impI h)))))))))

/-- **Principal contract, per node.** -/
def PrincipalNodeGoal (Γ : List (Fm PTm n)) (N y q : PTm n) : Prop :=
  principalNodeContext Γ N y q ⊢[PRAAx] principalNodeTest computedPowerNode N y q

/-- The per-node contract closes the principal scan. -/
theorem principal_of_nodes {Γ : List (Fm PTm n)} (N y q : PTm n)
    (h : PrincipalNodeGoal Γ N y q) : Γ ⊢[PRAAx] computedPowerReport q N y :=
  report_of_nodes computedPowerNode N y q h

/-! ### Assembly at the two cutoffs -/

/-- **Conditional assembly, pointwise.** The per-node principal contract and the per-vertex
retained contract, at the cutoffs `N` and `2N` on the scale of `N`, in the divisor context,
suffice for the closed object judgment. -/
theorem grh_of_pointwise_reports
    (pN : PrincipalNodeGoal divisorContext reportCutoff reportCutoff divisor)
    (p2N : PrincipalNodeGoal divisorContext reportCutoff (two*reportCutoff) divisor)
    (rN : RetainedVertexGoal divisorContext reportCutoff reportCutoff divisor)
    (r2N : RetainedVertexGoal divisorContext reportCutoff (two*reportCutoff) divisor) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_local_reports (principal_of_nodes _ _ _ pN) (principal_of_nodes _ _ _ p2N)
    (retained_of_vertices _ _ _ rN) (retained_of_vertices _ _ _ r2N)

/-- The same assembly with the retained contract stated per character slot. -/
theorem grh_of_pointwise_slot_reports
    (pN : PrincipalNodeGoal divisorContext reportCutoff reportCutoff divisor)
    (p2N : PrincipalNodeGoal divisorContext reportCutoff (two*reportCutoff) divisor)
    (rN : RetainedSlotGoal divisorContext reportCutoff reportCutoff divisor)
    (r2N : RetainedSlotGoal divisorContext reportCutoff (two*reportCutoff) divisor) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.GRH :=
  grh_of_pointwise_reports pN p2N (vertices_of_slots _ _ _ rN) (vertices_of_slots _ _ _ r2N)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CompletionPointwise
