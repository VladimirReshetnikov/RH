import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourSides
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourModelBound

/-!
# The pole contradiction for the reference model: a window that agrees with `Ψ` at the nodes

`ContourJoinAgreement.contour_pole_contradiction_pointwise` asks that a window table `Pw` agree at
the nodes of the contour with the model row `Σ_u 1/(z − r) − Σ_t 1/(z − r)`. The transform of the
reference proof is not that row but

  `Ψ(s) = K/(s − β) − (G(s)/s − κ)/(s − 1)`,   `G(s) = ((Σ_t − Σ_u) − 1)/f`

(`ReferenceModelAlgebra`, after `PrimeError.lean` lines 451–507 and `Landau.lean` lines 221–247 of
the reference proof), in the chart `s = z − r0` (`WeightedContourNode.chartModel`). This module
derives the contradiction from the agreement of `Pw` with `Ψ` at the nodes.

By `ReferenceModelAlgebra.weighted_model_poles`, in the chart
(`WeightedContourNode.chart_weighted_model`),

  `f·s(s − 1)·Ψ(s) = (Σ_u − Σ_t) + [1 + fκ·s + fK·(s + β − 1)] + fK·β(β − 1)/(s − β)`.

So the model row agrees, within the bound of the weight times the error of `Pw`, with the row of

  `weightTable(z)·Pw(z) − polyTable(z) − residue/(z − rb)`

(`WeightedContourRows.windowH`, `windowV`). Its rectangle sum is small: the two tables are
polynomial (`ContourJoinWindow.table_rectangle_bounded`, with the cap `M·Mw` of the product), and
the pole `rb` is outside the rectangle (`WeightedContourExterior.exterior_pole_small`). The count
of the two root lists (`ContourJoinTwoLists.rectangle_two_list_count`) concludes.

* `reference_contour_upper` bounds the two-list model by `(δ + (e₂ + e₃ + 1))/T` without
  any crossing counts or root-list hypotheses.

* `reference_contour_contradiction`: every formula is derivable from

  - the hypotheses of `ContourJoinTwoLists.rectangle_two_list_count` for the two lists and
    `differ : crossingCount Ru ≠ crossingCount Rt`, as in `contour_pole_contradiction_pointwise`;
  - the window table: its length, `1 ≤ Ld`, the cap `M` on `|w| ≤ 2·Ld`, the bound `Kb/(A·S)` of
    the base point, `2 ≤ Ld·A·S`, `Kb + W + H ≤ Ld·A·S`;
  - the weight: `f·(1/f) ≐ 1`, the cap `Mw` of `weightTable f r0` and the cap `M₃` of
    `polyTable K rb κ f r0` on `|w| ≤ 2·Ld` (`WeightedContourTables.weight_table_cap`,
    `poly_table_cap` produce them), and the two payments `H·W·16·(M·Mw)·T ≤ e₂·(A·S·(Ld·A·S)²)`,
    `H·W·16·M₃·T ≤ e₃·(A·S·(Ld·A·S)²)`;
  - the positions of the chart points of `s = 0`, `s = 1`, `s = β`: `r0` and `r0 + 1` are outside
    the closed rectangle or strictly inside, `rb` is outside (crossing bit zero);
  - the exterior pole: `F = G · rawDen rb` with `1 ≤ G`, the caps `cap J S U rb ≤ Hb`,
    `S · rawDen rb ≤ Qb`, the bound `|residue| ≤ Bc/Dc`, and the costs
    `minDegree Hb Qb (perimeterBound Rheight) Bc T ≤ Nb`,
    `minMesh Nb (perimeterBound Rheight) Bc T ≤ G`;
  - `bottom`, `top`, `right`, `left`: `|Ψ(z) − Pw(z)| ≤ ε/D` at every node of the four sides
    (`WeightedContourSides.chartAgreeH`, `chartAgreeV`: the input from the `L`-function side),
    with `1 ≤ D`;
  - the perimeter payment with the weight: `(Mw·ε)·2((2S − L) + 2U)·T ≤ δ·D·S`;
  - the budget `5·length Ru + 5·length Rt + δ + (e₂ + e₃ + 1) < 6·T`.

Here `A = jointMesh F Ru Rt`, `W = widthOn A S L`, `H = heightOn A U`.

Nothing in this list is proved here. In particular the module does not prove that a window table
agrees with `Ψ` at the nodes, that the two counts differ, or that the lists satisfy `offSides` and
`capped`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourContradiction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalL1 (rawDen)
open GaussianCoefficientNameBounds (unit)
open FinitePolePilotChain (diskCap)
open RetainedHorizontalContourGeometry (centered rowCount)
open RetainedInteriorRootSquare (strictInterior)
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedRectangleRootSelection (crossingBit crossingCount)
open RetainedPoleStripGeometry (cap)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open ContourCountRoots (offSides capped)
open ContourWindowWeighted (weighted_cap)
open ContourJoinTwoLists (jointMesh leftOn widthOn heightOn refinement_ge)
open ContourCountAgreement (rectangle_agreement)
open ContourJoinTwoLists (counts_differ_absurd rectangle_two_list_count)
open GaussianRationalDistanceOrder (distance_symmetric norm_from_distance_same distance_radius_mono)
open RHContourModelBound (model)
open ContourJoinWindow (table_rectangle_bounded)
open ContourJoinPoleTest (joint_mesh_positive modelH modelV modelDatum)
open ContourJoinAgreement (perimeter_payment)
open WeightedContourTables (chartOne weightTable weight_table_length polyTable poly_table_length)
open WeightedContourNode (residue windowTable window_table_length)
open WeightedContourExterior (exterior_pole_small)
open WeightedContourRows (windowH windowV windowDatum window_rectangle_bounded)
open WeightedContourSides (chartAgreeH chartAgreeV bottom_agreement top_agreement right_agreement
  left_agreement)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The upper estimate for the actual two-list sum, before using
any crossing counts. The window and agreement errors are separate. -/
theorem reference_contour_upper
    (J S L U Rheight Ru Rt F T Pw d Ld M Kb e₂ ε D δ : PTm n)
    (K rb κ f r0 G Mw M₃ e₃ Hb Qb Nb Bc Dc : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d) (hLd : Γ ⊢[PRAAx] le one Ld)
    (capP : Γ ⊢[PRAAx] diskCap Pw (two*Ld) one M one)
    (hc : Γ ⊢[PRAAx] bounded (centered J (leftOn (jointMesh F Ru Rt) L) (jointMesh F Ru Rt*S) zero
      (jointMesh F Ru Rt*U)) Kb (jointMesh F Ru Rt*S))
    (hhalf : Γ ⊢[PRAAx] le two (Ld*(jointMesh F Ru Rt*S)))
    (room : Γ ⊢[PRAAx] le (Kb+(widthOn (jointMesh F Ru Rt) S L+heightOn (jointMesh F Ru Rt) U))
      (Ld*(jointMesh F Ru Rt*S)))
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (capW : Γ ⊢[PRAAx] diskCap (weightTable f r0) (two*Ld) one Mw one)
    (capQ : Γ ⊢[PRAAx] diskCap (polyTable K rb κ f r0) (two*Ld) one M₃ one)
    (pay : Γ ⊢[PRAAx] le
      ((heightOn (jointMesh F Ru Rt) U*(widthOn (jointMesh F Ru Rt) S L*(num 16*(M*Mw))))*T)
      (e₂*((jointMesh F Ru Rt*S)*((Ld*(jointMesh F Ru Rt*S))*(Ld*(jointMesh F Ru Rt*S))))))
    (payQ : Γ ⊢[PRAAx] le
      ((heightOn (jointMesh F Ru Rt) U*(widthOn (jointMesh F Ru Rt) S L*(num 16*M₃)))*T)
      (e₃*((jointMesh F Ru Rt*S)*((Ld*(jointMesh F Ru Rt*S))*(Ld*(jointMesh F Ru Rt*S))))))
    (av0 : Γ ⊢[PRAAx] (crossingBit J S L U r0 ≐ zero) ⋎ strictInterior J S L U r0)
    (av1 : Γ ⊢[PRAAx] (crossingBit J S L U (chartOne r0) ≐ zero) ⋎
      strictInterior J S L U (chartOne r0))
    (miss : Γ ⊢[PRAAx] crossingBit J S L U rb ≐ zero)
    (hFG : Γ ⊢[PRAAx] F ≐ G*rawDen rb) (hG : Γ ⊢[PRAAx] le one G)
    (hHb : Γ ⊢[PRAAx] le (cap J S U rb) Hb) (hQb : Γ ⊢[PRAAx] le (S*rawDen rb) Qb)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) Bc Dc)
    (hNb : Γ ⊢[PRAAx] le (minDegree Hb Qb (perimeterBound Rheight) Bc T) Nb)
    (hMb : Γ ⊢[PRAAx] le (minMesh Nb (perimeterBound Rheight) Bc T) G)
    (hD : Γ ⊢[PRAAx] le one D)
    (bottom : Γ ⊢[PRAAx] chartAgreeH J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) K rb κ f r0
      Ru Rt Pw (leftOn (jointMesh F Ru Rt) L) zero (widthOn (jointMesh F Ru Rt) S L) ε D)
    (top : Γ ⊢[PRAAx] chartAgreeH J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) K rb κ f r0
      Ru Rt Pw (leftOn (jointMesh F Ru Rt) L) (zero+heightOn (jointMesh F Ru Rt) U)
      (widthOn (jointMesh F Ru Rt) S L) ε D)
    (right : Γ ⊢[PRAAx] chartAgreeV J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) K rb κ f r0
      Ru Rt Pw zero (leftOn (jointMesh F Ru Rt) L+widthOn (jointMesh F Ru Rt) S L)
      (heightOn (jointMesh F Ru Rt) U) ε D)
    (left : Γ ⊢[PRAAx] chartAgreeV J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) K rb κ f r0
      Ru Rt Pw zero (leftOn (jointMesh F Ru Rt) L) (heightOn (jointMesh F Ru Rt) U) ε D)
    (perimeter : Γ ⊢[PRAAx] le (((Mw*ε)*(two*(rowCount S L+two*U)))*T) (δ*(D*S))) :
    Γ ⊢[PRAAx] bounded (model J S L U Ru Rt F) (δ+(e₂+e₃+one)) T :=
  let A := jointMesh F Ru Rt
  let hA := joint_mesh_positive (Γ := Γ) F Ru Rt hF
  let hAS : Γ ⊢[PRAAx] le one (A*S) := positive_product _ _ hA hS
  let hcu := common_denominator_positive (Γ := Γ) Ru
  let hct := common_denominator_positive (Γ := Γ) Rt
  let hD' := positive_product _ _ hD hAS
  let near := rectangle_agreement modelH modelV windowH windowV (leftOn A L) zero
    (modelDatum J S U Ru Rt A) (windowDatum Pw d K rb κ f r0 J (A*S) (A*U))
    (widthOn A S L) (heightOn A U) (Mw*ε) (D*(A*S)) hD'
    (bottom_agreement J S L U Ru Rt A Pw d K rb κ f r0 Ld Kb Mw ε D hS hA hL hD
      hP hf av0 av1 miss capW hc room bottom)
    (top_agreement J S L U Ru Rt A Pw d K rb κ f r0 Ld Kb Mw ε D hS hA hL hD
      hP hf av0 av1 miss capW hc room top)
    (right_agreement J S L U Ru Rt A Pw d K rb κ f r0 Ld Kb Mw ε D hS hA hL hD
      hP hf av0 av1 miss capW hc room right)
    (left_agreement J S L U Ru Rt A Pw d K rb κ f r0 Ld Kb Mw ε D hS hA hL hD
      hP hf av0 av1 miss capW hc room left)
  norm_from_distance_same hT
    (distance_radius_mono _ _ _ _ δ T hD' hT (perimeter_payment A S L U (Mw*ε) D δ T hL perimeter) near)
    (window_rectangle_bounded Pw d K rb κ f r0 J (A*S) (A*U)
      (leftOn A L) (widthOn A S L) (heightOn A U) e₂ e₃ T hT
      (table_rectangle_bounded (windowTable Pw d f r0) (d+(one+one)) Ld (M*Mw) J
        (leftOn A L) (A*S) (A*U) Kb (widthOn A S L) (heightOn A U) e₂ T
        (window_table_length Pw d f r0) hLd
        (weighted_cap Pw d (weightTable f r0) (one+one) Ld M Mw hP (weight_table_length f r0)
          capP capW)
        hAS hT hc hhalf room pay)
      (table_rectangle_bounded (polyTable K rb κ f r0) one Ld M₃ J
        (leftOn A L) (A*S) (A*U) Kb (widthOn A S L) (heightOn A U) e₃ T
        (poly_table_length K rb κ f r0) hLd capQ hAS hT hc hhalf room payQ)
      (exterior_pole_small Hb Qb Nb J S L U Rheight rb
        (G*commonDenominator Rt*commonDenominator Ru) (residue K rb f r0) Bc Dc T A
        hS (positive_product _ _ (positive_product _ _ hG hct) hcu) hL hU hHb hQb hDc hres hT hNb
        (le_trans hMb (le_trans (refinement_ge G _ hct) (refinement_ge _ _ hcu))) miss
        ((congrMul (congrMul hFG (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring))))

/-- **The pole contradiction for the reference model.** Two lists of roots with different numbers
of entries inside the rectangle, and a polynomial window table `Pw` with `|Ψ(z) − Pw(z)| ≤ ε/D` at
the nodes of the contour, `Ψ` the reference model in the chart, are contradictory when the errors
are below `6`. -/
theorem reference_contour_contradiction
    (J S L U Rheight Ru Rt F H Q N t z T Pw d Ld M Kb e₂ ε D δ : PTm n)
    (K rb κ f r0 G Mw M₃ e₃ Hb Qb Nb Bc Dc : PTm n) (φ : Fm PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (offU : Γ ⊢[PRAAx] offSides J S L U Ru) (offT : Γ ⊢[PRAAx] offSides J S L U Rt)
    (capsU : Γ ⊢[PRAAx] capped J S U Ru H Q) (capsT : Γ ⊢[PRAAx] capped J S U Rt H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t))
    (differ : Γ ⊢[PRAAx] neg (crossingCount J S L U Ru ≐ crossingCount J S L U Rt))
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d) (hLd : Γ ⊢[PRAAx] le one Ld)
    (capP : Γ ⊢[PRAAx] diskCap Pw (two*Ld) one M one)
    (hc : Γ ⊢[PRAAx] bounded (centered J (leftOn (jointMesh F Ru Rt) L) (jointMesh F Ru Rt*S) zero
      (jointMesh F Ru Rt*U)) Kb (jointMesh F Ru Rt*S))
    (hhalf : Γ ⊢[PRAAx] le two (Ld*(jointMesh F Ru Rt*S)))
    (room : Γ ⊢[PRAAx] le (Kb+(widthOn (jointMesh F Ru Rt) S L+heightOn (jointMesh F Ru Rt) U))
      (Ld*(jointMesh F Ru Rt*S)))
    (hf : Γ ⊢[PRAAx] qmul f (reciprocal f) ≐ qone)
    (capW : Γ ⊢[PRAAx] diskCap (weightTable f r0) (two*Ld) one Mw one)
    (capQ : Γ ⊢[PRAAx] diskCap (polyTable K rb κ f r0) (two*Ld) one M₃ one)
    (pay : Γ ⊢[PRAAx] le
      ((heightOn (jointMesh F Ru Rt) U*(widthOn (jointMesh F Ru Rt) S L*(num 16*(M*Mw))))*T)
      (e₂*((jointMesh F Ru Rt*S)*((Ld*(jointMesh F Ru Rt*S))*(Ld*(jointMesh F Ru Rt*S))))))
    (payQ : Γ ⊢[PRAAx] le
      ((heightOn (jointMesh F Ru Rt) U*(widthOn (jointMesh F Ru Rt) S L*(num 16*M₃)))*T)
      (e₃*((jointMesh F Ru Rt*S)*((Ld*(jointMesh F Ru Rt*S))*(Ld*(jointMesh F Ru Rt*S))))))
    (av0 : Γ ⊢[PRAAx] (crossingBit J S L U r0 ≐ zero) ⋎ strictInterior J S L U r0)
    (av1 : Γ ⊢[PRAAx] (crossingBit J S L U (chartOne r0) ≐ zero) ⋎
      strictInterior J S L U (chartOne r0))
    (miss : Γ ⊢[PRAAx] crossingBit J S L U rb ≐ zero)
    (hFG : Γ ⊢[PRAAx] F ≐ G*rawDen rb) (hG : Γ ⊢[PRAAx] le one G)
    (hHb : Γ ⊢[PRAAx] le (cap J S U rb) Hb) (hQb : Γ ⊢[PRAAx] le (S*rawDen rb) Qb)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) Bc Dc)
    (hNb : Γ ⊢[PRAAx] le (minDegree Hb Qb (perimeterBound Rheight) Bc T) Nb)
    (hMb : Γ ⊢[PRAAx] le (minMesh Nb (perimeterBound Rheight) Bc T) G)
    (hD : Γ ⊢[PRAAx] le one D)
    (bottom : Γ ⊢[PRAAx] chartAgreeH J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) K rb κ f r0
      Ru Rt Pw (leftOn (jointMesh F Ru Rt) L) zero (widthOn (jointMesh F Ru Rt) S L) ε D)
    (top : Γ ⊢[PRAAx] chartAgreeH J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) K rb κ f r0
      Ru Rt Pw (leftOn (jointMesh F Ru Rt) L) (zero+heightOn (jointMesh F Ru Rt) U)
      (widthOn (jointMesh F Ru Rt) S L) ε D)
    (right : Γ ⊢[PRAAx] chartAgreeV J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) K rb κ f r0
      Ru Rt Pw zero (leftOn (jointMesh F Ru Rt) L+widthOn (jointMesh F Ru Rt) S L)
      (heightOn (jointMesh F Ru Rt) U) ε D)
    (left : Γ ⊢[PRAAx] chartAgreeV J (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) K rb κ f r0
      Ru Rt Pw zero (leftOn (jointMesh F Ru Rt) L) (heightOn (jointMesh F Ru Rt) U) ε D)
    (perimeter : Γ ⊢[PRAAx] le (((Mw*ε)*(two*(rowCount S L+two*U)))*T) (δ*(D*S)))
    (budget : Γ ⊢[PRAAx] lt (num 5*length Ru+num 5*length Rt+δ+(e₂+e₃+one)) (num 6*T)) :
    Γ ⊢[PRAAx] φ :=
  let near := rectangle_two_list_count J S L U Rheight Ru Rt F H Q N t z T hS hL hU hF hT
    offU offT capsU capsT hN hM hm hp
  let small := reference_contour_upper J S L U Rheight Ru Rt F T Pw d Ld M Kb e₂ ε D δ
    K rb κ f r0 G Mw M₃ e₃ Hb Qb Nb Bc Dc hS hL hU hF hT hP hLd capP hc hhalf room hf
    capW capQ pay payQ av0 av1 miss hFG hG hHb hQb hDc hres hNb hMb hD bottom top right left perimeter
  counts_differ_absurd _ _ t z _ T φ hT differ
    (norm_from_distance_same hT (distance_symmetric _ _ _ _ hT near) small)
    (lt_congr (by ipra_ring) (.eqRefl _) budget)

#print axioms reference_contour_upper
#print axioms reference_contour_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourContradiction
