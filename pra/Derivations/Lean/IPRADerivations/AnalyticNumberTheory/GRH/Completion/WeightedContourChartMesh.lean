import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartBase

/-!
# The mesh of the unit chart contour test fixed

`WeightedContourChartBase.rh_of_based_chart_contour` keeps the mesh factor `G` and the degree `N`
of the root list as parameters, constrained by five hypotheses: `hN` (`minDegree … ≤ N`), `hM`
(`minMesh N … ≤ F`), `hm` (`36·T ≤ F`), `hG` (`1 ≤ G`) and `hMb` (`minMesh` of the exterior pole
`≤ G`), where `F = G·rawDen rb`. All five are lower bounds, so they are met by the sums:

* `chartN H Q T y = minDegree (H y) (Q y) (perimeterBound (J+2)) 1 (T y)`;
* `chartG Ru Rt H Q AK T y = (poleMesh + (36·T + minMesh (chartN …) …)) + 1`, with `poleMesh` the
  `minMesh` of `hMb`.

Enlarging `G` multiplies the mesh `A` of the window; the remaining hypotheses (`room`, `pay`,
`payQ`, `hhalf`, the node agreement) are stated in terms of `A` and are not discharged here.

* `rh_of_meshed_chart_contour`: `rh_of_based_chart_contour` with `N = chartN`, `G = chartG`, and
  `hN`, `hM`, `hm`, `hG`, `hMb` removed.

The remaining hypotheses are unchanged; `RiemannIPRA.RH` is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartMesh

open_ipra
open LeanProofs.IPRA.Analysis
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `1 ≤ a + 1`. -/
theorem one_le_succ (a : PTm n) : Γ ⊢[PRAAx] le one (succ a) := by
  ipra_le sl (zero_le a)

/-- `a ≤ (a + (b + c)) + 1`. -/
theorem le_succ_first (a b c : PTm n) : Γ ⊢[PRAAx] le a (succ (a+(b+c))) := by
  ipra_le sl (zero_le b) + sl (zero_le c) + 1

/-- `b ≤ (a + (b + c)) + 1`. -/
theorem le_succ_second (a b c : PTm n) : Γ ⊢[PRAAx] le b (succ (a+(b+c))) := by
  ipra_le sl (zero_le a) + sl (zero_le c) + 1

/-- `c ≤ (a + (b + c)) + 1`. -/
theorem le_succ_third (a b c : PTm n) : Γ ⊢[PRAAx] le c (succ (a+(b+c))) := by
  ipra_le sl (zero_le a) + sl (zero_le b) + 1

/-- `x ≤ a·r` from `x ≤ a` and `1 ≤ r`. -/
theorem le_mul_of_le (x a r : PTm n) (h : Γ ⊢[PRAAx] le x a) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] le x (a*r) := by
  ipra_le sl h + sl (zero_le a) * sl hr

#print axioms le_mul_of_le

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

/-- The degree of the root list: the least `N` allowed by `hN`. -/
abbrev chartN (H Q T : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  minDegree (H y) (Q y) (perimeterBound (succ (succ (unitJ y)))) one (T y)

/-- The mesh required by the exterior pole `rb = half J` (the left side of `hMb`). -/
abbrev poleMesh (Ru Rt AK T : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  minMesh (minDegree (cap (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y)
      (WeightedContourChartHalf.half (unitJ y)))
    (unitMarkS Ru Rt y*rawDen (WeightedContourChartHalf.half (unitJ y)))
    (perimeterBound (succ (succ (unitJ y)))) (residueRadius (unitJ y) (AK y)) (T y))
    (perimeterBound (succ (succ (unitJ y)))) (residueRadius (unitJ y) (AK y)) (T y)

/-- The mesh factor: the sum of the three lower bounds `hMb`, `hm`, `hM`, plus one. -/
abbrev chartG (Ru Rt H Q AK T : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  succ (poleMesh Ru Rt AK T y + (num 36*T y +
    minMesh (chartN H Q T y) (perimeterBound (succ (succ (unitJ y)))) one (T y)))

/-- **`RiemannIPRA.RH` from the unit chart contour test with the mesh fixed.** The hypotheses of
`WeightedContourChartBase.rh_of_based_chart_contour` with `N = chartN` and `G = chartG`; `hN`,
`hM`, `hm`, `hG`, `hMb` hold by construction (`rawDen ≥ 1`). -/
theorem rh_of_meshed_chart_contour
    (Ru k Rt H Q t z T Pw d Ld M e₂ ε D δ : PTm 1 → PTm 2)
    (K κ e₃ AK Aκ : PTm 1 → PTm 2)
    (hT : AtCutoffs fun y => le one (T y))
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
    (hp : AtCutoffs fun y => le (num 30*T y) (unit (t y)))
    (hP : AtCutoffs fun y => length (Pw y) ≐ succ (d y))
    (hLd : AtCutoffs fun y => le one (Ld y))
    (capP : AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one)
    (hhalf : AtCutoffs fun y => le two (Ld y*(mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkS Ru Rt y)))
    (room : AtCutoffs fun y =>
      le ((baseRadius (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (unitJ y))+(widthOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        heightOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkU Ru Rt y))) (Ld y*(mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkS Ru Rt y)))
    (hK : AtCutoffs fun y => bounded (K y) (AK y) one)
    (hκ : AtCutoffs fun y => bounded (κ y) (Aκ y) one)
    (pay : AtCutoffs fun y => le
      ((heightOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*
          (num 16*(M y*((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))))))*T y)
      (e₂ y*((mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkS Ru Rt y))))))
    (payQ : AtCutoffs fun y => le
      ((heightOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*(num 16*(one*(Aκ y+AK y)*(two*Ld y)+constantRadius (unitJ y) (AK y) (Aκ y)))))*T y)
      (e₃ y*((mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkS Ru Rt y))))))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkL Ru Rt y)) zero
        (widthOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkL Ru Rt y))
        (zero+heightOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkU Ru Rt y))
        (widthOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkL Ru Rt y)+
          widthOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh (chartF (chartG Ru Rt H Q AK T)) Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le (((((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))*ε y)*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        two*unitMarkU Ru Rt y)))*T y) (δ y*(D y*unitMarkS Ru Rt y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+(e₂ y+e₃ y+one)) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_based_chart_contour Ru k Rt H Q (chartN H Q T) t z T Pw d Ld M e₂ ε D δ K κ (chartG Ru Rt H Q AK T) e₃ AK Aκ
    hT live same none rightU rightT capsU capsT (fun _ _ => le_refl _) (fun _ _ => le_mul_of_le _ _ _ (le_succ_third _ _ _) (raw_den_positive _)) (fun _ _ => le_mul_of_le _ _ _ (le_succ_second _ _ _) (raw_den_positive _)) hp hP hLd capP hhalf room hK hκ pay payQ (fun _ _ => one_le_succ _) (fun _ _ => le_succ_first _ _ _) hD bottom top right left perimeter budget

end Contour

#print axioms rh_of_meshed_chart_contour

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartMesh
