import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinTwoLists

/-!
# The pole contradiction for two lists of roots and an arbitrary window row

The model row is the difference row `Σ_i 1/(z − Ru_i) − Σ_i 1/(z − Rt_i)` of two lists of roots on
their joint mesh (`ContourJoinTwoLists`); the window row `(f', g')` with datum `u'` is arbitrary
and is sampled on the same rectangle.

* `target_bounded` (abstract form): if the rectangle sum of a model row is within `e₁/T` of
  `target`, the rectangle sum of a window row has norm at most `e₂/T`, the two rows agree within
  `ε/D` at every node of the four sides and `ε · 2(w + h)/D ≤ δ/T`, then `|target| ≤ (e₁+δ+e₂)/T`.
* `two_list_contradiction`: if the two lists have different numbers of entries inside the
  rectangle (`crossingCount`), a window row with rectangle sum of norm at most `e₂/T` agrees with
  the model row within `ε/D` at every node, `ε · 2(w + h)/D ≤ δ/T` and

    `5·length Ru + 5·length Rt + δ + e₂ < 6·T`,

  then every formula is derivable.

Hypotheses of `two_list_contradiction` (all explicit arguments; none is proved here): those of
`ContourJoinTwoLists.rectangle_two_list_count` (`offSides`, `capped` and the costs for both lists),
`crossingCount Ru ≠ crossingCount Rt`, the bound of the window rectangle sum, the four agreement
formulas `ContourCountAgreement.nodesAgree`, the perimeter payment and the budget inequality.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinContradiction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono distance_triangle_same
  norm_from_distance_same)
open GaussianRationalNaturalScale (natScale)
open GaussianCoefficientNameBounds (unit)
open RetainedRectangleSubdivision (rectangle)
open RetainedInteriorWeightedPole (horizontalF verticalF)
open RetainedRectangleRootSelection (crossingCount)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open CharacterMachinFullTurnName (fullTurnName)
open ContourCountRows (listF)
open ContourCountRoots (offSides capped)
open ContourCountAgreement (nodesAgree rectangle_agreement)
open ContourJoinDifference (differenceF)
open ContourJoinTwoLists (jointMesh leftOn widthOn heightOn datumOn rectangle_two_list_count
  counts_differ_absurd)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A model row whose rectangle sum is within `e₁/T` of `target`, and a window row with rectangle
sum of norm at most `e₂/T` that agrees with the model at the nodes: then `|target| ≤ (e₁+δ+e₂)/T`. -/
theorem target_bounded (f g f' g' : PR 3) (x y u u' w h target e₁ e₂ ε D δ T : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hD : Γ ⊢[PRAAx] le one D)
    (model : Γ ⊢[PRAAx] distanceBounded (rectangle f g x y u w h) target e₁ T)
    (window : Γ ⊢[PRAAx] bounded (rectangle f' g' x y u' w h) e₂ T)
    (bottom : Γ ⊢[PRAAx] nodesAgree f f' x y u u' w ε D)
    (top : Γ ⊢[PRAAx] nodesAgree f f' x (y+h) u u' w ε D)
    (right : Γ ⊢[PRAAx] nodesAgree g g' y (x+w) u u' h ε D)
    (left : Γ ⊢[PRAAx] nodesAgree g g' y x u u' h ε D)
    (perimeter : Γ ⊢[PRAAx] le ((ε*(two*(w+h)))*T) (δ*D)) :
    Γ ⊢[PRAAx] bounded target (e₁+δ+e₂) T := by
  have agree := distance_radius_mono _ _ _ _ _ _ hD hT perimeter
    (rectangle_agreement f g f' g' x y u u' w h ε D hD bottom top right left)
  have d₁ := distance_symmetric _ _ _ _ hT model
  have d₂ := distance_triangle_same _ _ _ _ _ _ hT d₁ agree
  exact norm_from_distance_same hT d₂ window

/-- **The pole contradiction for two lists of roots.** The difference row of the two lists winds
`crossingCount Ru − crossingCount Rt ≠ 0` times; a window row with a small rectangle sum that
agrees with it at the nodes of the contour is impossible when the errors are below `6`. -/
theorem two_list_contradiction (J S L U Rheight Ru Rt F H Q N t z T : PTm n) (f' g' : PR 3)
    (u' e₂ ε D δ : PTm n) (φ : Fm PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (offU : Γ ⊢[PRAAx] offSides J S L U Ru) (offT : Γ ⊢[PRAAx] offSides J S L U Rt)
    (capsU : Γ ⊢[PRAAx] capped J S U Ru H Q) (capsT : Γ ⊢[PRAAx] capped J S U Rt H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t))
    (differ : Γ ⊢[PRAAx] neg (crossingCount J S L U Ru ≐ crossingCount J S L U Rt))
    (hD : Γ ⊢[PRAAx] le one D)
    (window : Γ ⊢[PRAAx] bounded
      (rectangle f' g' (leftOn (jointMesh F Ru Rt) L) zero u' (widthOn (jointMesh F Ru Rt) S L)
        (heightOn (jointMesh F Ru Rt) U)) e₂ T)
    (bottom : Γ ⊢[PRAAx] nodesAgree (differenceF (listF horizontalF) (listF horizontalF)) f'
      (leftOn (jointMesh F Ru Rt) L) zero
      (pairT (datumOn J S U Ru (jointMesh F Ru Rt)) (datumOn J S U Rt (jointMesh F Ru Rt))) u'
      (widthOn (jointMesh F Ru Rt) S L) ε D)
    (top : Γ ⊢[PRAAx] nodesAgree (differenceF (listF horizontalF) (listF horizontalF)) f'
      (leftOn (jointMesh F Ru Rt) L) (zero+heightOn (jointMesh F Ru Rt) U)
      (pairT (datumOn J S U Ru (jointMesh F Ru Rt)) (datumOn J S U Rt (jointMesh F Ru Rt))) u'
      (widthOn (jointMesh F Ru Rt) S L) ε D)
    (right : Γ ⊢[PRAAx] nodesAgree (differenceF (listF verticalF) (listF verticalF)) g' zero
      (leftOn (jointMesh F Ru Rt) L+widthOn (jointMesh F Ru Rt) S L)
      (pairT (datumOn J S U Ru (jointMesh F Ru Rt)) (datumOn J S U Rt (jointMesh F Ru Rt))) u'
      (heightOn (jointMesh F Ru Rt) U) ε D)
    (left : Γ ⊢[PRAAx] nodesAgree (differenceF (listF verticalF) (listF verticalF)) g' zero
      (leftOn (jointMesh F Ru Rt) L)
      (pairT (datumOn J S U Ru (jointMesh F Ru Rt)) (datumOn J S U Rt (jointMesh F Ru Rt))) u'
      (heightOn (jointMesh F Ru Rt) U) ε D)
    (perimeter : Γ ⊢[PRAAx] le
      ((ε*(two*(widthOn (jointMesh F Ru Rt) S L+heightOn (jointMesh F Ru Rt) U)))*T) (δ*D))
    (budget : Γ ⊢[PRAAx] lt (num 5*length Ru+num 5*length Rt+δ+e₂) (num 6*T)) :
    Γ ⊢[PRAAx] φ := by
  have model := rectangle_two_list_count J S L U Rheight Ru Rt F H Q N t z T hS hL hU hF hT offU offT
    capsU capsT hN hM hm hp
  have b := target_bounded (differenceF (listF horizontalF) (listF horizontalF))
    (differenceF (listF verticalF) (listF verticalF)) f' g' (leftOn (jointMesh F Ru Rt) L) zero
    (pairT (datumOn J S U Ru (jointMesh F Ru Rt)) (datumOn J S U Rt (jointMesh F Ru Rt))) u'
    (widthOn (jointMesh F Ru Rt) S L) (heightOn (jointMesh F Ru Rt) U) _ _ e₂ ε D δ T hT hD model window
    bottom top right left perimeter
  exact counts_differ_absurd (crossingCount J S L U Ru) (crossingCount J S L U Rt) t z _ T φ hT differ b
    budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinContradiction
