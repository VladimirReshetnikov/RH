import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartPayments
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAppend
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListsAppend
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourExclusion

/-!
# The unit chart frontier with the principal root list as the first part of `Ru`

`RHContour` (section "The model row at this point") says what the first list `Ru` of the contour
test has to be on the `L`-function side: the concatenation of the split root lists of all
untwisted characters of the level, one of which is the root list `unitRoots y` of the principal
split. This module fixes that shape:

  `Ru y = principalJoin Rv y = append (unitRoots y) (Rv y)`,   `k y = var 0`,

with an arbitrary remainder `Rv`. The root of the context is the entry `var 0` of `unitRoots y`
(`RHContourExclusion.theRoot`), so `live` and `same` hold
(`RHContourExclusion.root_live`, `RHContourAppend.entry_append_left`). The right-side condition is
only asked of crossed entries (`WeightedContourCrossedRight.unitCrossed`); for the principal part
it is **proved** (`WeightedContourCrossedRight.unit_principal_crossed`, from the exact right-edge
separation of the Taylor product), and the condition for the concatenation follows from the one
for `Rv` (`WeightedContourCrossedRight.unit_principal_join_crossed`).
Since the model `Ψ` reads `Ru` only through the root sum `Σ_u 1/(z − r)`, the position of the
principal part inside the concatenation does not matter.

* `principalJoin Rv y = append (unitRoots y) (Rv y)`;
* `ChartFrontierPrincipal`: `ChartFrontierPaid` at `Ru = principalJoin Rv`, `k = var 0`, without
  `live`, `same`, and with `rightU` replaced by `rightV : unitCrossed (principalJoin Rv) Rt Rv y`
  (13 conjuncts);
* `paid_of_principal : ChartFrontierPrincipal → ChartFrontierPaid`;
* `rh_of_chart_frontier_principal : ChartFrontierPrincipal → [] ⊢ RiemannIPRA.RH`.

`ChartFrontierPrincipal` is a statement of existence and is **not proved**. No condition on the
principal root list's position relative to `Re s = 2` remains.
`RiemannIPRA.RH` is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartPrincipal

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
open WeightedContourCrossedRight (unitCrossed unit_principal_join_crossed)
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

open WeightedContourChartFrontier (frontierMesh ChartFrontier rh_of_chart_frontier)
open WeightedContourChartPayments (payR payX₂ payX₃ perR perX ChartFrontierPaid rh_of_chart_frontier_paid)
open RHContourExclusion (root_live)
open RHContourAppend (entry_append_left)
open RHContourListsAppend (off_right_append)
open LeanProofs.IPRA.Foundations.SequenceComposition (append)
open RHContour (unitRoots)

/-- The first list with the principal root list in front: `append (unitRoots y) (Rv y)`. -/
abbrev principalJoin (Rv : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 := append (unitRoots y) (Rv y)

/-- **The unit chart frontier with the principal root list in front.** `ChartFrontierPaid` at
`Ru = principalJoin Rv`, `k = var 0`. The conjuncts are, in order, `none`, `rightV`,
`rightT`, `hP`, `capP`, `hhalf`, `room`, `hD`, `bottom`, `top`, `right`, `left`, `budget`. -/
def ChartFrontierPrincipal : Prop :=
  ∃ (Rv Rt T Pw d Ld M ε D K κ : PTm 1 → PTm 2),
    (AtCutoffs fun y =>
        crossingCount (unitJ y) (unitMarkS (principalJoin Rv) Rt y) (unitMarkL (principalJoin Rv) Rt y) (unitMarkU (principalJoin Rv) Rt y) (Rt y) ≐
          zero) ∧
    (AtCutoffs fun y => unitCrossed (principalJoin Rv) Rt Rv y) ∧
    (AtCutoffs fun y => unitCrossed (principalJoin Rv) Rt Rt y) ∧
    (AtCutoffs fun y => length (Pw y) ≐ succ (d y)) ∧
    (AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one) ∧
    (AtCutoffs fun y => le two (Ld y*(frontierMesh (principalJoin Rv) Rt K T y*unitMarkS (principalJoin Rv) Rt y))) ∧
    (AtCutoffs fun y =>
        le ((baseRadius (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkS (principalJoin Rv) Rt y) (unitMarkU (principalJoin Rv) Rt y) (unitJ y))+(widthOn (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkS (principalJoin Rv) Rt y) (unitMarkL (principalJoin Rv) Rt y)+
          heightOn (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkU (principalJoin Rv) Rt y))) (Ld y*(frontierMesh (principalJoin Rv) Rt K T y*unitMarkS (principalJoin Rv) Rt y))) ∧
    (AtCutoffs fun y => le one (D y)) ∧
    (AtCutoffs fun y =>
        chartAgreeH (unitJ y) (frontierMesh (principalJoin Rv) Rt K T y*unitMarkS (principalJoin Rv) Rt y) (frontierMesh (principalJoin Rv) Rt K T y*unitMarkU (principalJoin Rv) Rt y)
          (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) ((principalJoin Rv) y) (Rt y) (Pw y)
          (leftOn (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkL (principalJoin Rv) Rt y)) zero
          (widthOn (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkS (principalJoin Rv) Rt y) (unitMarkL (principalJoin Rv) Rt y)) (ε y) (D y)) ∧
    (AtCutoffs fun y =>
        chartAgreeH (unitJ y) (frontierMesh (principalJoin Rv) Rt K T y*unitMarkS (principalJoin Rv) Rt y) (frontierMesh (principalJoin Rv) Rt K T y*unitMarkU (principalJoin Rv) Rt y)
          (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) ((principalJoin Rv) y) (Rt y) (Pw y)
          (leftOn (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkL (principalJoin Rv) Rt y))
          (zero+heightOn (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkU (principalJoin Rv) Rt y))
          (widthOn (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkS (principalJoin Rv) Rt y) (unitMarkL (principalJoin Rv) Rt y)) (ε y) (D y)) ∧
    (AtCutoffs fun y =>
        chartAgreeV (unitJ y) (frontierMesh (principalJoin Rv) Rt K T y*unitMarkS (principalJoin Rv) Rt y) (frontierMesh (principalJoin Rv) Rt K T y*unitMarkU (principalJoin Rv) Rt y)
          (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) ((principalJoin Rv) y) (Rt y) (Pw y) zero
          (leftOn (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkL (principalJoin Rv) Rt y)+
            widthOn (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkS (principalJoin Rv) Rt y) (unitMarkL (principalJoin Rv) Rt y))
          (heightOn (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkU (principalJoin Rv) Rt y)) (ε y) (D y)) ∧
    (AtCutoffs fun y =>
        chartAgreeV (unitJ y) (frontierMesh (principalJoin Rv) Rt K T y*unitMarkS (principalJoin Rv) Rt y) (frontierMesh (principalJoin Rv) Rt K T y*unitMarkU (principalJoin Rv) Rt y)
          (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) ((principalJoin Rv) y) (Rt y) (Pw y) zero
          (leftOn (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkL (principalJoin Rv) Rt y))
          (heightOn (frontierMesh (principalJoin Rv) Rt K T y) (unitMarkU (principalJoin Rv) Rt y)) (ε y) (D y)) ∧
    (AtCutoffs fun y =>
        lt (num 5*length ((principalJoin Rv) y)+num 5*length (Rt y)+succ (quo (perX (principalJoin Rv) Rt T Ld ε y) (perR (principalJoin Rv) Rt D y))+
          (succ (quo (payX₂ (principalJoin Rv) Rt K T Ld M y) (payR (principalJoin Rv) Rt K T Ld y))+
            succ (quo (payX₃ (principalJoin Rv) Rt K T Ld κ y) (payR (principalJoin Rv) Rt K T Ld y))+one)) (num 6*T y))

/-- `ChartFrontierPaid` from `ChartFrontierPrincipal`: the root of the context is the entry
`var 0` of the principal part. -/
theorem paid_of_principal (h : ChartFrontierPrincipal) : ChartFrontierPaid := by
  obtain ⟨Rv, Rt, T, Pw, d, Ld, M, ε, D, K, κ, none, rightV, rightT, hP, capP, hhalf, room,
    hD, bottom, top, right, left, budget⟩ := h
  exact ⟨principalJoin Rv, fun _ => var 0, Rt, T, Pw, d, Ld, M, ε, D, K, κ,
    fun y _ => (entry_append_left _ (Rv y) _ _ (root_live unitContext cutoff y one) (.eqRefl _)).andE₁,
    fun y _ => (entry_append_left _ (Rv y) _ _ (root_live unitContext cutoff y one) (.eqRefl _)).andE₂,
    none, fun y hy => unit_principal_join_crossed Rv Rt y (rightV y hy), rightT, hP, capP, hhalf,
    room, hD, bottom, top, right, left, budget⟩

/-- **`RiemannIPRA.RH` from the unit chart frontier with the principal root list in front.** -/
theorem rh_of_chart_frontier_principal (h : ChartFrontierPrincipal) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_chart_frontier_paid (paid_of_principal h)

end Contour

#print axioms paid_of_principal
#print axioms rh_of_chart_frontier_principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartPrincipal
