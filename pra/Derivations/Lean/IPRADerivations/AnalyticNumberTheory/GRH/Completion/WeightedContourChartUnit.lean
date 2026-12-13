import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartRH

/-!
# The chart contour test in the unit context: `f = 1` and the exterior pole parameters

`WeightedContourChartRH.rh_of_chart_contour` (the reference contour test with `r0 = chartOrigin`,
`β = 1/2`) still takes the weight `f` and the parameters `Hb`, `Qb`, `Nb` of the exterior pole as
free functions, with hypotheses that only say they are large enough. In the unit context the
weight of the reference model is `φ(q) = φ(1) = 1` (`ReferenceModelAlgebra.weight f s = f·s(s − 1)`
after `PrimeError.lean`, where `G_q` is divided by `φ q`), and the three exterior pole parameters
can be taken equal to their lower bounds.

* `unit_hf`: `qone·(1/qone) ≐ qone`, the hypothesis `hf` at `f = 1`.
* `rh_of_unit_chart_contour`: `[] ⊢[PRAAx] RiemannIPRA.RH` from the hypotheses of
  `rh_of_chart_contour` with `f = qone`, `Hb = cap J S' U' rb`, `Qb = S'·rawDen rb`,
  `Nb = minDegree Hb Qb (perimeterBound (J + 2)) Bc T` (`rb = half J`), so that `hf`, `hHb`, `hQb`,
  `hNb` are dropped.

All other hypotheses of `rh_of_chart_contour` remain, in particular the node agreement (the
`L`-function input) and the payments; `RiemannIPRA.RH` is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartUnit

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
open WeightedContourCrossedRight (unitCrossed)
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
open WeightedContourRH (chartOrigin)
open WeightedContourChartRH (rh_of_chart_contour)
open scoped Fm

/-- The hypothesis `hf` of the reference contour test at the weight `f = 1`. -/
theorem unit_hf {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] qmul (qone : PTm n) (reciprocal qone) ≐ qone := by
  ipra_gauss_eq

/-- **`RiemannIPRA.RH` from the chart contour test in the unit context.** The hypotheses of
`WeightedContourChartRH.rh_of_chart_contour` with the weight `f = qone` and the exterior pole
parameters `Hb`, `Qb`, `Nb` equal to their lower bounds; `hf`, `hHb`, `hQb`, `hNb` are dropped. -/
theorem rh_of_unit_chart_contour
    (Ru k Rt F H Q N t z T Pw d Ld M Kb e₂ ε D δ : PTm 1 → PTm 2)
    (K κ G Mw M₃ e₃ Bc Dc : PTm 1 → PTm 2)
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
    (capW : AtCutoffs fun y => diskCap (weightTable qone (chartOrigin (unitJ y))) (two*Ld y) one (Mw y) one)
    (capQ : AtCutoffs fun y =>
      diskCap (polyTable (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y))) (two*Ld y) one (M₃ y) one)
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
    (hDc : AtCutoffs fun y => le one (Dc y))
    (hres : AtCutoffs fun y => bounded (residue (K y) (WeightedContourChartHalf.half (unitJ y)) qone (chartOrigin (unitJ y))) (Bc y) (Dc y))
    (hMb : AtCutoffs fun y =>
      le (minMesh (minDegree (cap (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (WeightedContourChartHalf.half (unitJ y))) (unitMarkS Ru Rt y*rawDen (WeightedContourChartHalf.half (unitJ y))) (perimeterBound (succ (succ (unitJ y)))) (Bc y) (T y)) (perimeterBound (succ (succ (unitJ y)))) (Bc y) (T y)) (G y))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y)) zero
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (zero+heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y))
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y)+
          widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le (((Mw y*ε y)*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        two*unitMarkU Ru Rt y)))*T y) (δ y*(D y*unitMarkS Ru Rt y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+(e₂ y+e₃ y+one)) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_chart_contour Ru k Rt F H Q N t z T Pw d Ld M Kb e₂ ε D δ K κ (fun _ => qone) G Mw M₃ e₃ (fun y => cap (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (WeightedContourChartHalf.half (unitJ y))) (fun y => unitMarkS Ru Rt y*rawDen (WeightedContourChartHalf.half (unitJ y))) (fun y => minDegree (cap (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (WeightedContourChartHalf.half (unitJ y))) (unitMarkS Ru Rt y*rawDen (WeightedContourChartHalf.half (unitJ y))) (perimeterBound (succ (succ (unitJ y)))) (Bc y) (T y)) Bc Dc
    hF hT live same none rightU rightT capsU capsT hN hM hm hp hP hLd capP hc hhalf room (fun _ _ => unit_hf) capW capQ pay payQ hFG hG (fun _ _ => le_refl _) (fun _ _ => le_refl _) hDc hres (fun _ _ => le_refl _) hMb hD bottom top right left perimeter budget

#print axioms unit_hf
#print axioms rh_of_unit_chart_contour

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartUnit
