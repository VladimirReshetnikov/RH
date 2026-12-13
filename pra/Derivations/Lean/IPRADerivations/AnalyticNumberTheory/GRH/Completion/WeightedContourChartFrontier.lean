import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartConstants

/-!
# The open part of the unit chart contour route, as one proposition

The chain `WeightedContourChartRH` → `…ChartUnit` → `…ChartCaps` → `…ChartBase` → `…ChartMesh` →
`…ChartRootCaps` → `…ChartClock` → `…ChartConstants` discharges 24 of the 42 hypotheses of
`WeightedContourRH.rh_of_reference_contour` (and the two bounds `hK`, `hκ` introduced on the way)
and fixes the corresponding parameters. What is left is stated here as one proposition:

* `ChartFrontier`: there are parameters `Ru k Rt T Pw d Ld M e₂ ε D δ K κ e₃` (functions of the
  cutoff) for which 17 of the 18 remaining formulas are derivable in the context of a crossed root
  to the right of the cut, at both cutoffs (the eighteenth, `rightT`, follows from `none`);
* `rh_of_chart_frontier : ChartFrontier → [] ⊢ RiemannIPRA.RH`.

`ChartFrontier` is a statement of existence: the parameters need not be given by a uniform
construction, only shown to exist (as Lean terms), and so is `[] ⊢ RiemannIPRA.RH` (a derivation
exists). `ChartFrontier` is **not proved**: its conjuncts include the agreement of a polynomial
window with the finite reference model `Ψ` at the contour nodes, which is the analytic content of
the Riemann hypothesis on this route.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartFrontier

open_ipra
open LeanProofs.IPRA.Analysis
open scoped Fm

section Contour
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalL1 (rawDen)
open GaussianCoefficientNameBounds (unit)
open RetainedHorizontalContourGeometry (point centered rowCount)
open RetainedInteriorRootSquare (strictInterior)
open RetainedRectangleRootSelection (crossingBit crossingCount)
open RetainedPoleStripGeometry (cap)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open ContourCountRoots (capped)
open ContourJoinTwoLists (leftOn widthOn heightOn)
open WeightedContourCrossedRight (unitCrossed crossed_of_count_zero)
open RHEndpointUnit (cutoff unitContext)
open RHEndpoint (cutoff_ge)
open RHRootGuardExclusion (RootExclusion rh_of_root_exclusion)
open RHContourCount (count_ne_of_entry)
open RHContour (IsCutoff AtCutoffs unitJ unitRoot mesh)
open RHContourListsCut (marked_cut_rectangle)
open RHContourListsMarked (unitMarkS unitMarkL unitMarkU)
open WeightedContourTables (chartPoint chartOne weightTable polyTable)
open WeightedContourSides (chartAgreeH chartAgreeV)
open WeightedContourContradiction (reference_contour_contradiction)
open WeightedContourChartRH (rh_of_chart_contour)
open WeightedContourChartUnit (rh_of_unit_chart_contour)
open GaussianRationalL1 (raw_den_positive)
open WeightedContourChartCaps (rh_of_capped_chart_contour constantRadius residueRadius)
open FinitePolePilotChain (diskCap)
open WeightedContourRH (chartOrigin)
open WeightedContourChartBase (chartF baseRadius rh_of_based_chart_contour)
open QuarticTaylorCoefficientProgram (anchor)
open WeightedContourChartMesh (chartN poleMesh chartG rh_of_meshed_chart_contour)
open WeightedContourChartRootCaps (listCap listDen chartH chartQ rh_of_root_capped_chart_contour)
open WeightedContourChartClock (rh_of_clocked_chart_contour)
open WeightedContourChartConstants (constSize rh_of_sized_chart_contour)
open WeightedContourChartBase (chartF)
open WeightedContourChartMesh (chartG)
open WeightedContourChartRootCaps (chartH chartQ)

/-- The mesh `A` of the window: the joint mesh of the two lists with the mesh factor `chartG`. -/
abbrev frontierMesh (Ru Rt K T : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y

/-- **The open part of the unit chart contour route.** There are parameters (functions of the
cutoff `y`, terms over the variable `t` and the root index `i`) such that the 17 formulas below are
derivable in the context `unitRootContext y` of a crossed root to the right of the cut, at both
cutoffs `y = n`, `y = 2n`. The conjuncts are, in order, `live`, `same`, `none`, `rightU`, `hP`, `capP`, `hhalf`, `room`, `pay`, `payQ`, `hD`, `bottom`, `top`, `right`, `left`, `perimeter`, `budget`: the first list `Ru` has an
entry equal to the root (`live`, `same`); the second list `Rt` has no entry in the cut rectangle
(`none`); no entry of `Ru` that the marked cut rectangle crosses has real part exactly `2`
(`rightU`, in the form `WeightedContourCrossedRight.unitCrossed`; the same condition for `Rt` is
derived from `none` by `WeightedContourCrossedRight.crossed_of_count_zero`); the window table
`Pw` of length `d + 1` has the disk cap `M` on `|z| ≤ 2·Ld` (`hP`, `capP`), the disk contains the
window (`hhalf`, `room`), the payments `pay`, `payQ`, `perimeter`, `budget` hold, `1 ≤ D`
(`hD`), and `Pw` agrees within `ε/D` with the finite reference model `Ψ` at the nodes of the four
sides (`bottom`, `top`, `right`, `left`: the `L`-function input). -/
def ChartFrontier : Prop :=
  ∃ (Ru k Rt T Pw d Ld M e₂ ε D δ K κ e₃ : PTm 1 → PTm 2),
    (AtCutoffs fun y => lt (k y) (length (Ru y))) ∧
    (AtCutoffs fun y => entry (Ru y) (k y) ≐ unitRoot y) ∧
    (AtCutoffs fun y =>
        crossingCount (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (Rt y) ≐
          zero) ∧
    (AtCutoffs fun y => unitCrossed Ru Rt Ru y) ∧
    (AtCutoffs fun y => length (Pw y) ≐ succ (d y)) ∧
    (AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one) ∧
    (AtCutoffs fun y => le two (Ld y*(frontierMesh Ru Rt K T y*unitMarkS Ru Rt y))) ∧
    (AtCutoffs fun y =>
        le ((baseRadius (frontierMesh Ru Rt K T y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (unitJ y))+(widthOn (frontierMesh Ru Rt K T y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
          heightOn (frontierMesh Ru Rt K T y) (unitMarkU Ru Rt y))) (Ld y*(frontierMesh Ru Rt K T y*unitMarkS Ru Rt y))) ∧
    (AtCutoffs fun y => le
        ((heightOn (frontierMesh Ru Rt K T y) (unitMarkU Ru Rt y)*
          (widthOn (frontierMesh Ru Rt K T y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*
            (num 16*(M y*((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))))))*T y)
        (e₂ y*((frontierMesh Ru Rt K T y*unitMarkS Ru Rt y)*
          ((Ld y*(frontierMesh Ru Rt K T y*unitMarkS Ru Rt y))*(Ld y*(frontierMesh Ru Rt K T y*unitMarkS Ru Rt y)))))) ∧
    (AtCutoffs fun y => le
        ((heightOn (frontierMesh Ru Rt K T y) (unitMarkU Ru Rt y)*
          (widthOn (frontierMesh Ru Rt K T y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*(num 16*(one*((constSize κ) y+(constSize K) y)*(two*Ld y)+constantRadius (unitJ y) ((constSize K) y) ((constSize κ) y)))))*T y)
        (e₃ y*((frontierMesh Ru Rt K T y*unitMarkS Ru Rt y)*
          ((Ld y*(frontierMesh Ru Rt K T y*unitMarkS Ru Rt y))*(Ld y*(frontierMesh Ru Rt K T y*unitMarkS Ru Rt y)))))) ∧
    (AtCutoffs fun y => le one (D y)) ∧
    (AtCutoffs fun y =>
        chartAgreeH (unitJ y) (frontierMesh Ru Rt K T y*unitMarkS Ru Rt y) (frontierMesh Ru Rt K T y*unitMarkU Ru Rt y)
          (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
          (leftOn (frontierMesh Ru Rt K T y) (unitMarkL Ru Rt y)) zero
          (widthOn (frontierMesh Ru Rt K T y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y)) ∧
    (AtCutoffs fun y =>
        chartAgreeH (unitJ y) (frontierMesh Ru Rt K T y*unitMarkS Ru Rt y) (frontierMesh Ru Rt K T y*unitMarkU Ru Rt y)
          (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
          (leftOn (frontierMesh Ru Rt K T y) (unitMarkL Ru Rt y))
          (zero+heightOn (frontierMesh Ru Rt K T y) (unitMarkU Ru Rt y))
          (widthOn (frontierMesh Ru Rt K T y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y)) ∧
    (AtCutoffs fun y =>
        chartAgreeV (unitJ y) (frontierMesh Ru Rt K T y*unitMarkS Ru Rt y) (frontierMesh Ru Rt K T y*unitMarkU Ru Rt y)
          (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
          (leftOn (frontierMesh Ru Rt K T y) (unitMarkL Ru Rt y)+
            widthOn (frontierMesh Ru Rt K T y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y))
          (heightOn (frontierMesh Ru Rt K T y) (unitMarkU Ru Rt y)) (ε y) (D y)) ∧
    (AtCutoffs fun y =>
        chartAgreeV (unitJ y) (frontierMesh Ru Rt K T y*unitMarkS Ru Rt y) (frontierMesh Ru Rt K T y*unitMarkU Ru Rt y)
          (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
          (leftOn (frontierMesh Ru Rt K T y) (unitMarkL Ru Rt y))
          (heightOn (frontierMesh Ru Rt K T y) (unitMarkU Ru Rt y)) (ε y) (D y)) ∧
    (AtCutoffs fun y =>
        le (((((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))*ε y)*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
          two*unitMarkU Ru Rt y)))*T y) (δ y*(D y*unitMarkS Ru Rt y))) ∧
    (AtCutoffs fun y =>
        lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+(e₂ y+e₃ y+one)) (num 6*T y))

/-- **`RiemannIPRA.RH` from the open part of the unit chart contour route.** -/
theorem rh_of_chart_frontier (h : ChartFrontier) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  obtain ⟨Ru, k, Rt, T, Pw, d, Ld, M, e₂, ε, D, δ, K, κ, e₃, live, same, none, rightU, hP, capP, hhalf, room, pay, payQ, hD, bottom, top, right, left, perimeter, budget⟩ := h
  exact rh_of_sized_chart_contour Ru k Rt T Pw d Ld M e₂ ε D δ K κ e₃
    live same none rightU (fun y hy => crossed_of_count_zero _ _ _ _ _ (none y hy)) hP capP hhalf room pay payQ hD bottom top right left perimeter budget

end Contour

#print axioms rh_of_chart_frontier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartFrontier
