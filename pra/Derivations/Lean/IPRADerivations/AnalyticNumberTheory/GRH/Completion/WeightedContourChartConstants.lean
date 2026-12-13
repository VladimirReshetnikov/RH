import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartClock

/-!
# The bounds of the two model constants of the unit chart contour test

`WeightedContourChartClock.rh_of_clocked_chart_contour` keeps the radii `AK`, `Aκ` of the two
constants `K`, `κ` of the reference model as parameters, with the hypotheses
`hK : |K| ≤ AK` and `hκ : |κ| ≤ Aκ`. Every Gaussian rational code has such a bound:

* `sizeBound q`: the natural numerator of `max(1, ‖q‖₁)` (`GaussianRationalL1.baseBound`);
* `code_bounded`: `|q| ≤ sizeBound q`, from `GaussianRationalL1.initial_bounded` (radius
  `sizeBound q / E` with `1 ≤ E`) and `bounded_radius_mono_den`. Unconditional.
* `rh_of_sized_chart_contour`: `rh_of_clocked_chart_contour` with `AK = sizeBound K`,
  `Aκ = sizeBound κ`, and `hK`, `hκ` removed.

The remaining hypotheses are unchanged; `RiemannIPRA.RH` is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartConstants

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalIntegerNormalization (positivePart)
open RationalArgmin (denominator_positive)
open GaussianRationalL1 (baseBound initial_bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- An integer radius of a Gaussian rational code. -/
def sizeBound (q : PTm n) : PTm n := positivePart (numeratorOf (baseBound q))

/-- **Every code is bounded by its size.** -/
theorem code_bounded (q : PTm n) : Γ ⊢[PRAAx] bounded q (sizeBound q) one :=
  bounded_radius_mono_den (le_refl one) (denominator_positive _) (initial_bounded q)

#print axioms code_bounded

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
open WeightedContourCrossedRight (unitCrossed)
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

/-- The size of a constant of the model at each cutoff. -/
abbrev constSize (K : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 := sizeBound (K y)

/-- **`RiemannIPRA.RH` from the unit chart contour test with the radii of the constants fixed.**
The hypotheses of `WeightedContourChartClock.rh_of_clocked_chart_contour` with `AK = sizeBound K`
and `Aκ = sizeBound κ`; `hK`, `hκ` are `code_bounded`. -/
theorem rh_of_sized_chart_contour
    (Ru k Rt T Pw d Ld M e₂ ε D δ : PTm 1 → PTm 2)
    (K κ e₃ : PTm 1 → PTm 2)
    (live : AtCutoffs fun y => lt (k y) (length (Ru y)))
    (same : AtCutoffs fun y => entry (Ru y) (k y) ≐ unitRoot y)
    (none : AtCutoffs fun y =>
      crossingCount (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (Rt y) ≐
        zero)
    (rightU : AtCutoffs fun y => unitCrossed Ru Rt Ru y)
    (rightT : AtCutoffs fun y => unitCrossed Ru Rt Rt y)
    (hP : AtCutoffs fun y => length (Pw y) ≐ succ (d y))
    (capP : AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one)
    (hhalf : AtCutoffs fun y => le two (Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkS Ru Rt y)))
    (room : AtCutoffs fun y =>
      le ((baseRadius (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (unitJ y))+(widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkU Ru Rt y))) (Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkS Ru Rt y)))
    (pay : AtCutoffs fun y => le
      ((heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*
          (num 16*(M y*((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))))))*T y)
      (e₂ y*((mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkS Ru Rt y))))))
    (payQ : AtCutoffs fun y => le
      ((heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*(num 16*(one*((constSize κ) y+(constSize K) y)*(two*Ld y)+constantRadius (unitJ y) ((constSize K) y) ((constSize κ) y)))))*T y)
      (e₃ y*((mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkS Ru Rt y))))))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkL Ru Rt y)) zero
        (widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkL Ru Rt y))
        (zero+heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkU Ru Rt y))
        (widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkL Ru Rt y)+
          widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) (constSize K) T)) Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le (((((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))*ε y)*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        two*unitMarkU Ru Rt y)))*T y) (δ y*(D y*unitMarkS Ru Rt y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+(e₂ y+e₃ y+one)) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_clocked_chart_contour Ru k Rt T Pw d Ld M e₂ ε D δ K κ e₃ (constSize K) (constSize κ)
    live same none rightU rightT hP capP hhalf room (fun _ _ => code_bounded _) (fun _ _ => code_bounded _) pay payQ hD bottom top right left perimeter budget

end Contour

#print axioms rh_of_sized_chart_contour

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartConstants
