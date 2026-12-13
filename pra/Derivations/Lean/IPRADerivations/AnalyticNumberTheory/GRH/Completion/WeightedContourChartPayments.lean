import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartFrontier

/-!
# The unit chart frontier with the three payment quotients fixed

`WeightedContourChartFrontier.ChartFrontier` quantifies over three bookkeeping quantities
`e₂`, `e₃`, `δ` that occur only in four conjuncts: each of `pay`, `payQ`, `perimeter` has the form
`X ≤ e·R` with `R` a product of the marks, and `budget` adds `δ + e₂ + e₃` to the left side of
`… < 6·T`. Here they are fixed as ceiling quotients `e := succ (X / R)` (`quo` of `Core/Division`):

* `le_succ_quo_mul`: `1 ≤ R → X ≤ succ (X / R)·R`;
* `one_le_right_of_half`, `one_le_right_of_one`: positivity of the right factor of a product;
* `payR`, `payX₂`, `payX₃`, `perR`, `perX`: the two sides of the three payments;
* `ChartFrontierPaid`: `ChartFrontier` without `e₂ e₃ δ` and without `pay`, `payQ`, `perimeter`,
  with the three quotients written into `budget` (15 conjuncts);
* `chart_frontier_of_paid : ChartFrontierPaid → ChartFrontier` and
  `rh_of_chart_frontier_paid : ChartFrontierPaid → [] ⊢ RiemannIPRA.RH`.

The positivity of `R` comes from `hhalf` (`2 ≤ Ld·(A·S)`) and `hD` (`1 ≤ D`). Since
`succ (X / R)` exceeds the least admissible `e` by at most one, `ChartFrontierPaid` asks for at
most `3` more units of room in `budget` than `ChartFrontier` does. Like `ChartFrontier`, it is a
statement of existence and it is **not proved**; `RiemannIPRA.RH` is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartPayments

open_ipra
open LeanProofs.IPRA.Analysis
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The ceiling quotient pays: `1 ≤ R → X ≤ succ (X / R)·R`. -/
theorem le_succ_quo_mul (X R : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le X (succ (quo X R)*R) :=
  le_congr (.eqRefl _) (mul_comm _ _)
    (le_of_lt (Division.lt_mul_succ_quo (x := X) (Common.pos_of_one_le hR)))

/-- `1 ≤ P` from `2 ≤ Ld·P`. -/
theorem one_le_right_of_half (Ld P : PTm n) (h : Γ ⊢[PRAAx] le two (Ld*P)) :
    Γ ⊢[PRAAx] le one P :=
  (lt_or_le zero P).orE Prf.hyp0
    (not_succ_le_self zero _ (by ipra_le sl Prf.hyp0 * sl (zero_le Ld) + sl h.wk + 1))

/-- `1 ≤ P` from `1 ≤ A·P`. -/
theorem one_le_right_of_one (A P : PTm n) (h : Γ ⊢[PRAAx] le one (A*P)) :
    Γ ⊢[PRAAx] le one P :=
  (lt_or_le zero P).orE Prf.hyp0
    (not_succ_le_self zero _ (by ipra_le sl Prf.hyp0 * sl (zero_le A) + sl h.wk))

#print axioms le_succ_quo_mul
#print axioms one_le_right_of_half
#print axioms one_le_right_of_one

/-- `1 ≤ P` from `2 ≤ P`. -/
theorem one_le_of_two {P : PTm n} (h : Γ ⊢[PRAAx] le two P) : Γ ⊢[PRAAx] le one P :=
  le_trans Common.one_le_two h

#print axioms one_le_of_two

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
open WeightedContourChartConstants (constSize rh_of_sized_chart_contour)
open WeightedContourChartBase (chartF)
open WeightedContourChartMesh (chartG)
open WeightedContourChartRootCaps (chartH chartQ)

open WeightedContourChartFrontier (frontierMesh ChartFrontier rh_of_chart_frontier)

/-- The right side factor of `pay` and `payQ`: `(A·S)·(Ld·A·S)²`. -/
abbrev payR (Ru Rt K T Ld : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  (frontierMesh Ru Rt K T y*unitMarkS Ru Rt y)*((Ld y*(frontierMesh Ru Rt K T y*unitMarkS Ru Rt y))*(Ld y*(frontierMesh Ru Rt K T y*unitMarkS Ru Rt y)))

/-- The left side of `pay`. -/
abbrev payX₂ (Ru Rt K T Ld M : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  (heightOn (frontierMesh Ru Rt K T y) (unitMarkU Ru Rt y)*
    (widthOn (frontierMesh Ru Rt K T y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*
      (num 16*(M y*((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))))))*T y

/-- The left side of `payQ`. -/
abbrev payX₃ (Ru Rt K T Ld κ : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  (heightOn (frontierMesh Ru Rt K T y) (unitMarkU Ru Rt y)*
    (widthOn (frontierMesh Ru Rt K T y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)*(num 16*(one*((constSize κ) y+(constSize K) y)*(two*Ld y)+constantRadius (unitJ y) ((constSize K) y) ((constSize κ) y)))))*T y

/-- The right side factor of `perimeter`: `D·S`. -/
abbrev perR (Ru Rt D : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 := D y*unitMarkS Ru Rt y

/-- The left side of `perimeter`. -/
abbrev perX (Ru Rt T Ld ε : PTm 1 → PTm 2) (y : PTm 1) : PTm 2 :=
  ((((one*(two*Ld y)+one*succ (anchor (unitJ y)))*(one*(two*Ld y)+(succ (anchor (unitJ y))+one)))*ε y)*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
    two*unitMarkU Ru Rt y)))*T y

/-- **The unit chart frontier with the payment quotients fixed.** `ChartFrontier` with
`e₂ := succ (payX₂ / payR)`, `e₃ := succ (payX₃ / payR)`, `δ := succ (perX / perR)`; the conjuncts
are, in order, `live`, `same`, `none`, `rightU`, `rightT`, `hP`, `capP`, `hhalf`, `room`, `hD`,
`bottom`, `top`, `right`, `left`, `budget`. -/
def ChartFrontierPaid : Prop :=
  ∃ (Ru k Rt T Pw d Ld M ε D K κ : PTm 1 → PTm 2),
    (AtCutoffs fun y => lt (k y) (length (Ru y))) ∧
    (AtCutoffs fun y => entry (Ru y) (k y) ≐ unitRoot y) ∧
    (AtCutoffs fun y =>
        crossingCount (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (Rt y) ≐
          zero) ∧
    (AtCutoffs fun y => unitCrossed Ru Rt Ru y) ∧
    (AtCutoffs fun y => unitCrossed Ru Rt Rt y) ∧
    (AtCutoffs fun y => length (Pw y) ≐ succ (d y)) ∧
    (AtCutoffs fun y => diskCap (Pw y) (two*Ld y) one (M y) one) ∧
    (AtCutoffs fun y => le two (Ld y*(frontierMesh Ru Rt K T y*unitMarkS Ru Rt y))) ∧
    (AtCutoffs fun y =>
        le ((baseRadius (frontierMesh Ru Rt K T y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (unitJ y))+(widthOn (frontierMesh Ru Rt K T y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
          heightOn (frontierMesh Ru Rt K T y) (unitMarkU Ru Rt y))) (Ld y*(frontierMesh Ru Rt K T y*unitMarkS Ru Rt y))) ∧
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
        lt (num 5*length (Ru y)+num 5*length (Rt y)+succ (quo (perX Ru Rt T Ld ε y) (perR Ru Rt D y))+
          (succ (quo (payX₂ Ru Rt K T Ld M y) (payR Ru Rt K T Ld y))+
            succ (quo (payX₃ Ru Rt K T Ld κ y) (payR Ru Rt K T Ld y))+one)) (num 6*T y))

/-- `ChartFrontier` from `ChartFrontierPaid`: the three payments hold for the ceiling quotients. -/
theorem chart_frontier_of_paid (h : ChartFrontierPaid) : ChartFrontier := by
  obtain ⟨Ru, k, Rt, T, Pw, d, Ld, M, ε, D, K, κ, live, same, none, rightU, rightT, hP, capP, hhalf,
    room, hD, bottom, top, right, left, budget⟩ := h
  have hAS : AtCutoffs fun y => le one (frontierMesh Ru Rt K T y*unitMarkS Ru Rt y) :=
    fun y hy => one_le_right_of_half _ _ (hhalf y hy)
  have hR : AtCutoffs fun y => le one (payR Ru Rt K T Ld y) := fun y hy =>
    Common.one_le_mul _ _ (hAS y hy) (Common.one_le_mul _ _ (one_le_of_two (hhalf y hy)) (one_le_of_two (hhalf y hy)))
  have hRp : AtCutoffs fun y => le one (perR Ru Rt D y) := fun y hy =>
    Common.one_le_mul _ _ (hD y hy) (one_le_right_of_one _ _ (hAS y hy))
  exact ⟨Ru, k, Rt, T, Pw, d, Ld, M, fun y => succ (quo (payX₂ Ru Rt K T Ld M y) (payR Ru Rt K T Ld y)),
    ε, D, fun y => succ (quo (perX Ru Rt T Ld ε y) (perR Ru Rt D y)), K, κ,
    fun y => succ (quo (payX₃ Ru Rt K T Ld κ y) (payR Ru Rt K T Ld y)),
    live, same, none, rightU, rightT, hP, capP, hhalf, room,
    fun y hy => le_succ_quo_mul _ _ (hR y hy), fun y hy => le_succ_quo_mul _ _ (hR y hy), hD,
    bottom, top, right, left, fun y hy => le_succ_quo_mul _ _ (hRp y hy), budget⟩

/-- **`RiemannIPRA.RH` from the unit chart frontier with the payment quotients fixed.** -/
theorem rh_of_chart_frontier_paid (h : ChartFrontierPaid) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_chart_frontier (chart_frontier_of_paid h)

end Contour

#print axioms chart_frontier_of_paid
#print axioms rh_of_chart_frontier_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartPayments
