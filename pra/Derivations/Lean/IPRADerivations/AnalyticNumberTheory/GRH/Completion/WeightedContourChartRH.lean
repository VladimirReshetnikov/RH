import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourCrossedRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartHalf

/-!
# `rh_of_reference_contour` with the chart points fixed: `r0 = chartOrigin`, `β = 1/2`

`WeightedContourRH.rh_of_reference_contour` derives `[] ⊢[PRAAx] RiemannIPRA.RH` from a list of
hypotheses at both cutoffs. Three of them are positions of explicit chart points relative to the
marked cut rectangle: `av0` (`s = 0`), `av1` (`s = 1`) and `miss` (the exterior pole `s = β`).
With the chart origin `r0 y = chartOrigin (unitJ y)` and the pole `rb y = half (unitJ y)`
(`β = 1/2`, the abscissa of Landau's lemma for RH), all three are theorems:
`WeightedContourChartPositions.chart_av0`, `chart_av1` and `WeightedContourChartHalf.chart_miss_half`.

* `rh_of_chart_contour`: `[] ⊢[PRAAx] RiemannIPRA.RH` from the remaining hypotheses of
  `rh_of_reference_contour`, with `r0` and `rb` substituted and `av0`, `av1`, `miss` removed. It
  is built on `WeightedContourCrossedRight.rh_of_reference_contour_crossed`, so `rightU`, `rightT`
  only ask the crossed entries of `Ru`, `Rt` to be off `Re s = 2` (`unitCrossed`).

Nothing else is discharged: the list and count hypotheses (`live`, `same`, `none`, `rightU`,
`rightT`, `capsU`, `capsT`), the window table and weight (`hP`, `hLd`, `capP`, `hc`, `hhalf`,
`room`, `hf`, `capW`, `capQ`), the exterior pole at `β = 1/2` (`hFG`, `hG`, `hHb`, `hQb`, `hDc`,
`hres`, `hNb`, `hMb`), the node agreement (`bottom`, `top`, `right`, `left`: the `L`-function
input) and the payments (`hN`, `hM`, `hm`, `hp`, `pay`, `payQ`, `perimeter`, `budget`) remain
hypotheses, and `RiemannIPRA.RH` is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalL1 (rawDen)
open GaussianCoefficientNameBounds (unit)
open FinitePolePilotChain (diskCap)
open RetainedHorizontalContourGeometry (point centered rowCount)
open RetainedInteriorRootSquare (strictInterior)
open RetainedRectangleRootSelection (crossingBit crossingCount)
open RetainedPoleStripGeometry (cap)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open ContourCountRoots (capped)
open ContourJoinTwoLists (leftOn widthOn heightOn)
open WeightedContourCrossedRight (unitCrossed rh_of_reference_contour_crossed)
open RHEndpointUnit (cutoff unitContext)
open RHEndpoint (cutoff_ge)
open RHRootGuardExclusion (RootExclusion rh_of_root_exclusion)
open RHContourCount (count_ne_of_entry)
open RHContour (IsCutoff AtCutoffs unitJ unitRoot mesh)
open RHContourListsCut (marked_cut_rectangle)
open RHContourListsMarked (unitMarkS unitMarkL unitMarkU)
open WeightedContourTables (chartPoint chartOne weightTable polyTable)
open WeightedContourNode (residue)
open WeightedContourSides (chartAgreeH chartAgreeV)
open WeightedContourContradiction (reference_contour_contradiction)
open WeightedContourRH (chartOrigin rh_of_reference_contour)
open WeightedContourChartPositions (chart_av0 chart_av1)
open WeightedContourChartHalf (chart_miss_half)
open scoped Fm

/-- **`RiemannIPRA.RH` from the reference contour with `r0 = chartOrigin`, `β = 1/2`.** The
hypotheses of `WeightedContourRH.rh_of_reference_contour` with the chart origin
`r0 y = chartOrigin (unitJ y)` and the exterior pole `rb y = half (unitJ y)`; the positions `av0`,
`av1`, `miss` are supplied by `chart_av0`, `chart_av1`, `chart_miss_half`. -/
theorem rh_of_chart_contour
    (Ru k Rt F H Q N t z T Pw d Ld M Kb e₂ ε D δ : PTm 1 → PTm 2)
    (K κ f G Mw M₃ e₃ Hb Qb Nb Bc Dc : PTm 1 → PTm 2)
    (hF : AtCutoffs fun y => le one (F y)) (hT : AtCutoffs fun y => le one (T y))
    (live : AtCutoffs fun y => lt (k y) (length (Ru y)))
    (same : AtCutoffs fun y => entry (Ru y) (k y) ≐ unitRoot y)
    (none : AtCutoffs fun y =>
      crossingCount (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (Rt y) ≐
        zero)
    (rightU : AtCutoffs fun y => unitCrossed Ru Rt Ru y)
    (rightT : AtCutoffs fun y => unitCrossed Ru Rt Rt y)
    (capsU : AtCutoffs fun y =>
      capped (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (Ru y) (H y) (Q y))
    (capsT : AtCutoffs fun y =>
      capped (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (Rt y) (H y) (Q y))
    (hN : AtCutoffs fun y =>
      le (minDegree (H y) (Q y) (perimeterBound (succ (succ (unitJ y)))) one (T y)) (N y))
    (hM : AtCutoffs fun y =>
      le (minMesh (N y) (perimeterBound (succ (succ (unitJ y)))) one (T y)) (F y))
    (hm : AtCutoffs fun y => le (num 36*T y) (F y))
    (hp : AtCutoffs fun y => le (num 30*T y) (unit (t y)))
    (hP : AtCutoffs fun y => length (Pw y) ≐ succ (d y))
    (hLd : AtCutoffs fun y => le one (Ld y))
    (capP : AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one)
    (hc : AtCutoffs fun y =>
      bounded (centered (unitJ y) (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (mesh F Ru Rt y*unitMarkS Ru Rt y) zero (mesh F Ru Rt y*unitMarkU Ru Rt y)) (Kb y)
        (mesh F Ru Rt y*unitMarkS Ru Rt y))
    (hhalf : AtCutoffs fun y => le two (Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y)))
    (room : AtCutoffs fun y =>
      le (Kb y+(widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y))) (Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y)))
    (hf : AtCutoffs fun y => qmul (f y) (reciprocal (f y)) ≐ qone)
    (capW : AtCutoffs fun y => diskCap (weightTable (f y) (chartOrigin (unitJ y))) (two*Ld y) one (Mw y) one)
    (capQ : AtCutoffs fun y =>
      diskCap (polyTable (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) (f y) (chartOrigin (unitJ y))) (two*Ld y) one (M₃ y) one)
    (pay : AtCutoffs fun y => le
      ((heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*
          (num 16*(M y*Mw y))))*T y)
      (e₂ y*((mesh F Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))))))
    (payQ : AtCutoffs fun y => le
      ((heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*(num 16*M₃ y)))*T y)
      (e₃ y*((mesh F Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh F Ru Rt y*unitMarkS Ru Rt y))))))
    (hFG : AtCutoffs fun y => F y ≐ G y*rawDen (WeightedContourChartHalf.half (unitJ y)))
    (hG : AtCutoffs fun y => le one (G y))
    (hHb : AtCutoffs fun y =>
      le (cap (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (WeightedContourChartHalf.half (unitJ y))) (Hb y))
    (hQb : AtCutoffs fun y => le (unitMarkS Ru Rt y*rawDen (WeightedContourChartHalf.half (unitJ y))) (Qb y))
    (hDc : AtCutoffs fun y => le one (Dc y))
    (hres : AtCutoffs fun y => bounded (residue (K y) (WeightedContourChartHalf.half (unitJ y)) (f y) (chartOrigin (unitJ y))) (Bc y) (Dc y))
    (hNb : AtCutoffs fun y =>
      le (minDegree (Hb y) (Qb y) (perimeterBound (succ (succ (unitJ y)))) (Bc y) (T y)) (Nb y))
    (hMb : AtCutoffs fun y =>
      le (minMesh (Nb y) (perimeterBound (succ (succ (unitJ y)))) (Bc y) (T y)) (G y))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) (f y) (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y)) zero
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) (f y) (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (zero+heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y))
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) (f y) (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y)+
          widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) (f y) (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le (((Mw y*ε y)*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        two*unitMarkU Ru Rt y)))*T y) (δ y*(D y*unitMarkS Ru Rt y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+(e₂ y+e₃ y+one)) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_reference_contour_crossed Ru k Rt F H Q N t z T Pw d Ld M Kb e₂ ε D δ K (fun y => WeightedContourChartHalf.half (unitJ y)) κ f (fun y => chartOrigin (unitJ y)) G Mw M₃ e₃ Hb Qb Nb Bc Dc
    hF hT live same none rightU rightT capsU capsT hN hM hm hp hP hLd capP hc hhalf room hf capW capQ pay payQ (chart_av0 Ru Rt) (chart_av1 Ru Rt) (chart_miss_half Ru Rt) hFG hG hHb hQb hDc hres hNb hMb hD bottom top right left perimeter budget

#print axioms rh_of_chart_contour

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartRH
