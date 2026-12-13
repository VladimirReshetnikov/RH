import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartRootCaps
import IPRADerivations.Foundations.DyadicGain

/-!
# The clock of the unit chart contour test

Three parameters of `WeightedContourChartRootCaps.rh_of_root_capped_chart_contour` are settled
here:

* `t` occurs only in `hp : 30·T ≤ 2^t`; with `t = 30·T` this is `c ≤ 2^c`
  (`DyadicGain.amplitude_absorb`);
* `z` occurs in no hypothesis; it is set to `0`;
* `hT : 1 ≤ T` follows from `budget` (`… + 1 < 6·T`): `one_le_of_budget`;
* `hLd : 1 ≤ Ld` follows from `hhalf` (`2 ≤ Ld·A·S`): `one_le_of_half`.

* `rh_of_clocked_chart_contour`: `rh_of_root_capped_chart_contour` with `t = 30·T`, `z = 0`, and
  `hT`, `hp`, `hLd` removed.

The remaining hypotheses are unchanged; `RiemannIPRA.RH` is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartClock

open_ipra
open LeanProofs.IPRA.Analysis
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `1 ≤ T` from `X < 6·T`. -/
theorem one_le_of_budget (X T : PTm n) (h : Γ ⊢[PRAAx] lt X (num 6*T)) :
    Γ ⊢[PRAAx] le one T :=
  (lt_or_le zero T).orE Prf.hyp0
    (not_succ_le_self zero _ (by ipra_le 6 * sl Prf.hyp0 + sl h.wk + sl (zero_le X)))

/-- `1 ≤ Ld` from `2 ≤ Ld·P`. -/
theorem one_le_of_half (Ld P : PTm n) (h : Γ ⊢[PRAAx] le two (Ld*P)) : Γ ⊢[PRAAx] le one Ld :=
  (lt_or_le zero Ld).orE Prf.hyp0
    (not_succ_le_self zero _ (by ipra_le sl Prf.hyp0 * sl (zero_le P) + sl h.wk + 1))

#print axioms one_le_of_budget
#print axioms one_le_of_half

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

/-- **`RiemannIPRA.RH` from the unit chart contour test with the clock fixed.** The hypotheses of
`WeightedContourChartRootCaps.rh_of_root_capped_chart_contour` with `t = 30·T` and `z = 0`; `hp`
is `c ≤ 2^c`, `hT` follows from `budget` and `hLd` from `hhalf`. -/
theorem rh_of_clocked_chart_contour
    (Ru k Rt T Pw d Ld M e₂ ε D δ : PTm 1 → PTm 2)
    (K κ e₃ AK Aκ : PTm 1 → PTm 2)
    (live : AtCutoffs fun y => lt (k y) (length (Ru y)))
    (same : AtCutoffs fun y => entry (Ru y) (k y) ≐ unitRoot y)
    (none : AtCutoffs fun y =>
      crossingCount (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (Rt y) ≐
        zero)
    (rightU : AtCutoffs fun y => unitCrossed Ru Rt Ru y)
    (rightT : AtCutoffs fun y => unitCrossed Ru Rt Rt y)
    (hP : AtCutoffs fun y => length (Pw y) ≐ succ (d y))
    (capP : AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one)
    (hhalf : AtCutoffs fun y => le two (Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y)))
    (room : AtCutoffs fun y =>
      le ((baseRadius (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (unitJ y))+(widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkU Ru Rt y))) (Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y)))
    (hK : AtCutoffs fun y => bounded (K y) (AK y) one)
    (hκ : AtCutoffs fun y => bounded (κ y) (Aκ y) one)
    (pay : AtCutoffs fun y => le
      ((heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*
          (num 16*(M y*((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))))))*T y)
      (e₂ y*((mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y))))))
    (payQ : AtCutoffs fun y => le
      ((heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkU Ru Rt y)*
        (widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*(num 16*(one*(Aκ y+AK y)*(two*Ld y)+constantRadius (unitJ y) (AK y) (Aκ y)))))*T y)
      (e₃ y*((mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y)*
        ((Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y))*(Ld y*(mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y))))))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkL Ru Rt y)) zero
        (widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkL Ru Rt y))
        (zero+heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkU Ru Rt y))
        (widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkL Ru Rt y)+
          widthOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkS Ru Rt y) (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y*unitMarkU Ru Rt y)
        (K y) (WeightedContourChartHalf.half (unitJ y)) (κ y) qone (chartOrigin (unitJ y)) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh (chartF (chartG Ru Rt (chartH Ru Rt) (chartQ Ru Rt) AK T)) Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le (((((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))*ε y)*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        two*unitMarkU Ru Rt y)))*T y) (δ y*(D y*unitMarkS Ru Rt y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+(e₂ y+e₃ y+one)) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_root_capped_chart_contour Ru k Rt (fun y => num 30*T y) (fun _ => zero) T Pw d Ld M e₂ ε D δ K κ e₃ AK Aκ
    (fun y hy => one_le_of_budget _ _ (budget y hy)) live same none rightU rightT (fun _ _ => LeanProofs.IPRA.Foundations.DyadicGain.amplitude_absorb _) hP (fun y hy => one_le_of_half _ _ (hhalf y hy)) capP hhalf room hK hκ pay payQ hD bottom top right left perimeter budget

end Contour

#print axioms rh_of_clocked_chart_contour

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartClock
