import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourContradiction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourListsMarked

/-!
# `RiemannIPRA.RH` from a window that agrees with the reference model on the marked cut rectangle

`RHContourListsMarked.rh_of_contour_marked` derives `[] ⊢ RiemannIPRA.RH` from a window table `Pw`
that agrees with the model row `Σ_u 1/(z − r) − Σ_t 1/(z − r)` at the nodes of the contour of the
marked cut rectangle. Here the node agreement is with the reference model

  `Ψ(s) = K/(s − β) − (G(s)/s − κ)/(s − 1)`,   `G(s) = ((Σ_t − Σ_u) − 1)/f`,

in the chart `s = z − r0` (`WeightedContourNode.chartModel`, `WeightedContourSides.chartAgreeH`,
`chartAgreeV`), the transform that the continuation delivers. The contradiction in the context of
a crossed root is `WeightedContourContradiction.reference_contour_contradiction`; the geometry of
the marked rectangle, the root strictly inside and `offSides` for the two lists are those of
`RHContourListsCut.marked_cut_rectangle`.

* `chartOrigin J = centered J 0 1 0 0`: the chart coordinate `−anchor J` of the point `s = 0` in
  the chart of `centered`; `chart_point_centered`: with `r0 = chartOrigin J`, the point
  `z − r0` of a node `z = centered J x S tpos tneg` is the point
  `RetainedHorizontalContourGeometry.point x S tpos tneg = x/S + i·(tpos − tneg)/S` of the plane.
* `rh_of_reference_contour`: `[] ⊢ RiemannIPRA.RH`.

## Hypotheses of `rh_of_reference_contour` (all explicit arguments, each at both cutoffs; nothing
here is proved)

With `S'`, `L'`, `U'` the marks of the marked cut rectangle (`unitMarkS`, `unitMarkL`,
`unitMarkU`) and `A = jointMesh F Ru Rt`:

* those of `rh_of_contour_marked` that concern the lists and the count: `1 ≤ F`, `1 ≤ T`, `live`,
  `same`, `none`, `rightU`, `rightT`, `capsU`, `capsT`, and the costs `hN`, `hM`, `hm`, `hp`;
* the window table `Pw`: `hP`, `hLd`, `capP`, the base point `hc`, `hhalf`, `room`;
* the weight: `hf : f·(1/f) ≐ 1`, the caps `capW` of `weightTable f r0` and `capQ` of
  `polyTable K rb κ f r0` on `|w| ≤ 2·Ld`, and the payments `pay` (with the cap `M·Mw`), `payQ`;
* the positions `av0`, `av1`, `miss` of the chart points `r0` (`s = 0`), `r0 + 1` (`s = 1`) and
  `rb` (`s = β`) relative to the marked rectangle: the first two outside the closed rectangle or
  strictly inside, the third outside. They are statements about three explicit Gaussian rationals
  and the search terms of the marks, and they are not derived here. For `r0 = chartOrigin J`
  they are derived from `RHContourListsCut.marked_cut_left` (`1/2 < L'/S' < 1/2 + 1/(16 T)`) in
  `WeightedContourChartPositions` (`chart_av0`, `chart_av1`: `s = 0` left of the rectangle,
  `s = 1` strictly inside), and `miss` for `rb = half J` (`β = 1/2`) in `WeightedContourChartHalf`
  (`chart_miss_half`); `WeightedContourChartRH.rh_of_chart_contour` is this theorem with them
  removed;
* the exterior pole: `hFG : F = G · rawDen rb`, `1 ≤ G`, the caps `hHb`, `hQb`, the bound `hres`
  of the residue `f·K·β(β − 1)` with `1 ≤ Dc`, and the costs `hNb`, `hMb`;
* the node agreement `bottom`, `top`, `right`, `left` of `Pw` with `Ψ` in the chart, within `ε/D`,
  with `1 ≤ D` (the input from the `L`-function side);
* `perimeter : (Mw·ε) · 2 ((2S' − L') + 2U') · T ≤ δ · D · S'` and
  `budget : 5 · length Ru + 5 · length Rt + δ + (e₂ + e₃ + 1) < 6 T`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourRH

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
open SideMarksOffSides (offRight)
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
open scoped Fm

/-! ### The chart of `centered` -/

section Chart

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The chart coordinate `−anchor J` of the point `s = 0` in the chart of `centered`. -/
def chartOrigin (J : PTm n) : PTm n := centered J zero one zero zero

ipra_subst chartOrigin

/-- With `r0 = chartOrigin J`, the point of the plane at a node of the contour is
`x/S + i·(tpos − tneg)/S`. -/
theorem chart_point_centered (J x S tpos tneg : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] chartPoint (chartOrigin J) (centered J x S tpos tneg) ≐ point x S tpos tneg := by
  ipra_gauss_eq with [hS] using [chartPoint, chartOrigin, centered, point]

end Chart

/-! ### The marked cut rectangle -/

/-- **`RiemannIPRA.RH` from a window that agrees with the reference model on the marked cut
rectangle.** At both cutoffs, in the context of a crossed root to the right of the cut: a list `Ru`
one entry of which is the root, a list `Rt` with no entry in the closed marked rectangle, no entry
of either list with real part `2`, and a window table `Pw` that agrees with the reference model
`Ψ` (in the chart `s = z − r0`) at the nodes of the contour of the marked rectangle. -/
theorem rh_of_reference_contour
    (Ru k Rt F H Q N t z T Pw d Ld M Kb e₂ ε D δ : PTm 1 → PTm 2)
    (K rb κ f r0 G Mw M₃ e₃ Hb Qb Nb Bc Dc : PTm 1 → PTm 2)
    (hF : AtCutoffs fun y => le one (F y)) (hT : AtCutoffs fun y => le one (T y))
    (live : AtCutoffs fun y => lt (k y) (length (Ru y)))
    (same : AtCutoffs fun y => entry (Ru y) (k y) ≐ unitRoot y)
    (none : AtCutoffs fun y =>
      crossingCount (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (Rt y) ≐
        zero)
    (rightU : AtCutoffs fun y => offRight (unitJ y) (Ru y))
    (rightT : AtCutoffs fun y => offRight (unitJ y) (Rt y))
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
    (capW : AtCutoffs fun y => diskCap (weightTable (f y) (r0 y)) (two*Ld y) one (Mw y) one)
    (capQ : AtCutoffs fun y =>
      diskCap (polyTable (K y) (rb y) (κ y) (f y) (r0 y)) (two*Ld y) one (M₃ y) one)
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
    (av0 : AtCutoffs fun y =>
      (crossingBit (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (r0 y) ≐
          zero) ⋎
        strictInterior (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (r0 y))
    (av1 : AtCutoffs fun y =>
      (crossingBit (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y)
          (chartOne (r0 y)) ≐ zero) ⋎
        strictInterior (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y)
          (chartOne (r0 y)))
    (miss : AtCutoffs fun y =>
      crossingBit (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y) (rb y) ≐
        zero)
    (hFG : AtCutoffs fun y => F y ≐ G y*rawDen (rb y))
    (hG : AtCutoffs fun y => le one (G y))
    (hHb : AtCutoffs fun y =>
      le (cap (unitJ y) (unitMarkS Ru Rt y) (unitMarkU Ru Rt y) (rb y)) (Hb y))
    (hQb : AtCutoffs fun y => le (unitMarkS Ru Rt y*rawDen (rb y)) (Qb y))
    (hDc : AtCutoffs fun y => le one (Dc y))
    (hres : AtCutoffs fun y => bounded (residue (K y) (rb y) (f y) (r0 y)) (Bc y) (Dc y))
    (hNb : AtCutoffs fun y =>
      le (minDegree (Hb y) (Qb y) (perimeterBound (succ (succ (unitJ y)))) (Bc y) (T y)) (Nb y))
    (hMb : AtCutoffs fun y =>
      le (minMesh (Nb y) (perimeterBound (succ (succ (unitJ y)))) (Bc y) (T y)) (G y))
    (hD : AtCutoffs fun y => le one (D y))
    (bottom : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (rb y) (κ y) (f y) (r0 y) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y)) zero
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (top : AtCutoffs fun y =>
      chartAgreeH (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (rb y) (κ y) (f y) (r0 y) (Ru y) (Rt y) (Pw y)
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (zero+heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y))
        (widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)) (ε y) (D y))
    (right : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (rb y) (κ y) (f y) (r0 y) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y)+
          widthOn (mesh F Ru Rt y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (left : AtCutoffs fun y =>
      chartAgreeV (unitJ y) (mesh F Ru Rt y*unitMarkS Ru Rt y) (mesh F Ru Rt y*unitMarkU Ru Rt y)
        (K y) (rb y) (κ y) (f y) (r0 y) (Ru y) (Rt y) (Pw y) zero
        (leftOn (mesh F Ru Rt y) (unitMarkL Ru Rt y))
        (heightOn (mesh F Ru Rt y) (unitMarkU Ru Rt y)) (ε y) (D y))
    (perimeter : AtCutoffs fun y =>
      le (((Mw y*ε y)*(two*(rowCount (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)+
        two*unitMarkU Ru Rt y)))*T y) (δ y*(D y*unitMarkS Ru Rt y)))
    (budget : AtCutoffs fun y =>
      lt (num 5*length (Ru y)+num 5*length (Rt y)+δ y+(e₂ y+e₃ y+one)) (num 6*T y)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  have excl : ∀ y, IsCutoff y → RootExclusion unitContext cutoff y one := fun y hy =>
    have m := marked_cut_rectangle cutoff y one (Ru y) (Rt y) cutoff_ge (le_refl one)
      (rightU y hy) (rightT y hy)
    reference_contour_contradiction (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y)
      (unitMarkU Ru Rt y) (succ (succ (unitJ y))) (Ru y) (Rt y) (F y) (H y) (Q y) (N y) (t y)
      (z y) (T y) (Pw y) (d y) (Ld y) (M y) (Kb y) (e₂ y) (ε y) (D y) (δ y) (K y) (rb y) (κ y)
      (f y) (r0 y) (G y) (Mw y) (M₃ y) (e₃ y) (Hb y) (Qb y) (Nb y) (Bc y) (Dc y) Fm.bot
      m.andE₁ m.andE₂.andE₁ m.andE₂.andE₂.andE₁ (hF y hy) (hT y hy)
      m.andE₂.andE₂.andE₂.andE₂.andE₁ m.andE₂.andE₂.andE₂.andE₂.andE₂ (capsU y hy) (capsT y hy)
      (hN y hy) (hM y hy) (hm y hy) (hp y hy)
      (count_ne_of_entry (unitJ y) (unitMarkS Ru Rt y) (unitMarkL Ru Rt y) (unitMarkU Ru Rt y)
        (Ru y) (Rt y) (k y) (unitRoot y) (live y hy) (same y hy) m.andE₂.andE₂.andE₂.andE₁
        (none y hy))
      (hP y hy) (hLd y hy) (capP y hy) (hc y hy) (hhalf y hy) (room y hy) (hf y hy) (capW y hy)
      (capQ y hy) (pay y hy) (payQ y hy) (av0 y hy) (av1 y hy) (miss y hy) (hFG y hy) (hG y hy)
      (hHb y hy) (hQb y hy) (hDc y hy) (hres y hy) (hNb y hy) (hMb y hy) (hD y hy) (bottom y hy)
      (top y hy) (right y hy) (left y hy) (perimeter y hy) (budget y hy)
  rh_of_root_exclusion (excl _ (Or.inl rfl)) (excl _ (Or.inr rfl))

#print axioms chart_point_centered
#print axioms rh_of_reference_contour

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourRH
