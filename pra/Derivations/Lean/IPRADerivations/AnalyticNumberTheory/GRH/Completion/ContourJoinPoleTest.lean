import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinContradiction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinWindow

/-!
# The pole contradiction in contour form: two root lists against a polynomial window

The count side and the window side of the contour pole test are joined on one mesh.

*Model.* `Ru` (untwisted) and `Rt` (twisted) are two lists of Gaussian rationals, sampled on the
joint mesh `A = jointMesh F Ru Rt` (`ContourJoinTwoLists`). The model rows `modelH`, `modelV` with
the datum `modelDatum J S U Ru Rt A` sample, with the mesh weights of the pole rows,

  `Σ_i 1/(z − Ru_i) − Σ_i 1/(z − Rt_i)`      at the nodes `z = centered J x (A·S) j (A·U)`

of the rectangle with real part between `L/S` and `2` and imaginary part between `−U/S` and `U/S`
(first abscissa index `A·L`, ordinate index `0`, `widthOn A S L` cells wide, `heightOn A U` cells
high). Its rectangle sum is within `(5·length Ru + 5·length Rt)/T` of
`(crossingCount Ru − crossingCount Rt) · fullTurn`.

*Window.* `Pw` is a coefficient table of length `d+1` (a polynomial germ in the coordinate of
`centered`) with `|Pw| ≤ M` on the disk `|w| ≤ 2·Ld`. The window rows `tableH`, `tableV` with the
datum `tableDatum Pw J 0 (A·S) (A·U)` sample `(1/(A·S))·Pw(z)` and `(i/(A·S))·Pw(z)` at the same
nodes (`ContourJoinWindow`); the rectangle sum is at most `H·W·16·M / (A·S·(Ld·A·S)²)`.

* `joint_mesh_positive`: `1 ≤ jointMesh F Ru Rt` for `1 ≤ F`.
* `contour_pole_contradiction`: every formula is derivable from
  - the hypotheses of `ContourJoinTwoLists.rectangle_two_list_count` for the two lists
    (`1 ≤ S`, `L ≤ 2S`, `U ≤ S·Rheight`, `1 ≤ F`, `1 ≤ T`, `offSides` and `capped` for both lists,
    and the four cost inequalities);
  - `differ`: `crossingCount Ru ≠ crossingCount Rt`;
  - the window: the length of `Pw`, `1 ≤ Ld`, the disk cap, the bound `K/(A·S)` of the base point
    `centered J (A·L) (A·S) 0 (A·U)`, `2 ≤ Ld·A·S`, `K + W + H ≤ Ld·A·S` (the rectangle lies in the
    disk `|z| ≤ Ld`), and the payment `H·W·16·M·T ≤ e₂·(A·S·(Ld·A·S)²)`;
  - `bottom`, `top`, `right`, `left`: the window rows agree with the model rows within `ε/D` at
    every node of the four sides (`ContourCountAgreement.nodesAgree`; this is the input from the
    `L`-function side), with `1 ≤ D` and the perimeter payment `ε·2(W + H)·T ≤ δ·D`;
  - the budget `5·length Ru + 5·length Rt + δ + e₂ < 6·T`.

Nothing in this list is proved here. In particular the module does not prove that a window germ
agrees with the model at the nodes, that the two counts differ, or that the lists satisfy
`offSides` and `capped`. The samples compared in the agreement formulas include the mesh weight
`1/(A·S)` of the side.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinPoleTest

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianCoefficientNameBounds (unit)
open FinitePolePilotChain (diskCap)
open RetainedHorizontalContourGeometry (centered)
open RetainedInteriorWeightedPole (horizontalF verticalF)
open RetainedInteriorCommonMesh (common_denominator_positive)
open RetainedRectangleRootSelection (crossingCount)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open ContourCountRows (listF)
open ContourCountRoots (offSides capped)
open ContourCountAgreement (nodesAgree)
open ContourJoinDifference (differenceF)
open ContourJoinTwoLists (jointMesh leftOn widthOn heightOn datumOn)
open ContourJoinContradiction (two_list_contradiction)
open ContourJoinWindow (tableH tableV tableDatum table_rectangle_bounded)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The joint mesh is positive. -/
theorem joint_mesh_positive (F Ru Rt : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] le one (jointMesh F Ru Rt) :=
  positive_product _ _ (positive_product _ _ hF (common_denominator_positive Rt))
    (common_denominator_positive Ru)

/-- The model rows: the difference of the rows of the two lists of poles. -/
abbrev modelH : PR 3 := differenceF (listF horizontalF) (listF horizontalF)
abbrev modelV : PR 3 := differenceF (listF verticalF) (listF verticalF)

/-- The datum of the model rows on the mesh `A`. -/
abbrev modelDatum (J S U Ru Rt A : PTm n) : PTm n := pairT (datumOn J S U Ru A) (datumOn J S U Rt A)

/-- **The pole contradiction in contour form.** Two lists of roots with different numbers of
entries inside the rectangle, and a polynomial window germ that agrees with
`Σ_u 1/(z − r) − Σ_t 1/(z − r)` at the nodes of the contour, are contradictory when the errors are
below `6`. -/
theorem contour_pole_contradiction (J S L U Rheight Ru Rt F H Q N t z T Pw d Ld M K e₂ ε D δ : PTm n)
    (φ : Fm PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hT : Γ ⊢[PRAAx] le one T)
    (offU : Γ ⊢[PRAAx] offSides J S L U Ru) (offT : Γ ⊢[PRAAx] offSides J S L U Rt)
    (capsU : Γ ⊢[PRAAx] capped J S U Ru H Q) (capsT : Γ ⊢[PRAAx] capped J S U Rt H Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) one T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) one T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*T) F) (hp : Γ ⊢[PRAAx] le (num 30*T) (unit t))
    (differ : Γ ⊢[PRAAx] neg (crossingCount J S L U Ru ≐ crossingCount J S L U Rt))
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d) (hLd : Γ ⊢[PRAAx] le one Ld)
    (cap : Γ ⊢[PRAAx] diskCap Pw (two*Ld) one M one)
    (hc : Γ ⊢[PRAAx] bounded (centered J (leftOn (jointMesh F Ru Rt) L) (jointMesh F Ru Rt*S) zero
      (jointMesh F Ru Rt*U)) K (jointMesh F Ru Rt*S))
    (hhalf : Γ ⊢[PRAAx] le two (Ld*(jointMesh F Ru Rt*S)))
    (room : Γ ⊢[PRAAx] le (K+(widthOn (jointMesh F Ru Rt) S L+heightOn (jointMesh F Ru Rt) U))
      (Ld*(jointMesh F Ru Rt*S)))
    (pay : Γ ⊢[PRAAx] le
      ((heightOn (jointMesh F Ru Rt) U*(widthOn (jointMesh F Ru Rt) S L*(num 16*M)))*T)
      (e₂*((jointMesh F Ru Rt*S)*((Ld*(jointMesh F Ru Rt*S))*(Ld*(jointMesh F Ru Rt*S))))))
    (hD : Γ ⊢[PRAAx] le one D)
    (bottom : Γ ⊢[PRAAx] nodesAgree modelH tableH (leftOn (jointMesh F Ru Rt) L) zero
      (modelDatum J S U Ru Rt (jointMesh F Ru Rt))
      (tableDatum Pw J zero (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U))
      (widthOn (jointMesh F Ru Rt) S L) ε D)
    (top : Γ ⊢[PRAAx] nodesAgree modelH tableH (leftOn (jointMesh F Ru Rt) L)
      (zero+heightOn (jointMesh F Ru Rt) U) (modelDatum J S U Ru Rt (jointMesh F Ru Rt))
      (tableDatum Pw J zero (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U))
      (widthOn (jointMesh F Ru Rt) S L) ε D)
    (right : Γ ⊢[PRAAx] nodesAgree modelV tableV zero
      (leftOn (jointMesh F Ru Rt) L+widthOn (jointMesh F Ru Rt) S L)
      (modelDatum J S U Ru Rt (jointMesh F Ru Rt))
      (tableDatum Pw J zero (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U))
      (heightOn (jointMesh F Ru Rt) U) ε D)
    (left : Γ ⊢[PRAAx] nodesAgree modelV tableV zero (leftOn (jointMesh F Ru Rt) L)
      (modelDatum J S U Ru Rt (jointMesh F Ru Rt))
      (tableDatum Pw J zero (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U))
      (heightOn (jointMesh F Ru Rt) U) ε D)
    (perimeter : Γ ⊢[PRAAx] le
      ((ε*(two*(widthOn (jointMesh F Ru Rt) S L+heightOn (jointMesh F Ru Rt) U)))*T) (δ*D))
    (budget : Γ ⊢[PRAAx] lt (num 5*length Ru+num 5*length Rt+δ+e₂) (num 6*T)) :
    Γ ⊢[PRAAx] φ := by
  have hAS : Γ ⊢[PRAAx] le one (jointMesh F Ru Rt*S) :=
    positive_product _ _ (joint_mesh_positive F Ru Rt hF) hS
  have window := table_rectangle_bounded Pw d Ld M J (leftOn (jointMesh F Ru Rt) L)
    (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U) K (widthOn (jointMesh F Ru Rt) S L)
    (heightOn (jointMesh F Ru Rt) U) e₂ T hP hLd cap hAS hT hc hhalf room pay
  exact two_list_contradiction J S L U Rheight Ru Rt F H Q N t z T tableH tableV
    (tableDatum Pw J zero (jointMesh F Ru Rt*S) (jointMesh F Ru Rt*U)) e₂ ε D δ φ hS hL hU hF hT
    offU offT capsU capsT hN hM hm hp differ hD window bottom top right left perimeter budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinPoleTest
