import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourJoinTwoLists
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-!
# The contour sum of one exterior pole with an arbitrary residue

The rectangle is the one of `ContourCountRoots`: real part between `L/S` and `2`, imaginary part
between `−U/S` and `U/S`, in the chart anchored at `J`. `r` is a Gaussian rational in the chart
coordinate with crossing bit zero (it lies outside the closed rectangle; for the point `β` of the
reference model, to the left of the left side), and `c` is a Gaussian rational with `|c| ≤ B/D`.
The pole rows `RetainedInteriorWeightedPole.horizontalF`, `verticalF` with the datum
`data J (A·S) (A·U) r c` sample `c/(z − r)` with the mesh weights at the nodes
`z = centered J x (A·S) j (A·U)`.

* `exterior_pole_small`: on a mesh `A = G · rawDen r`, the rectangle sum of `c/(z − r)` (first
  abscissa index `A·L`, ordinate index `0`, `rowCount (A·S) (A·L)` cells wide, `2·A·U` cells high)
  has norm at most `1/T`. This is `RetainedExteriorRootFold.exterior_box_tolerance` with the
  residue `c` (the residue enters only through its bound `B` in the two costs), transported to a
  mesh given by its value and stated as a bound of the norm.

Hypotheses (all explicit arguments; none is proved here): `1 ≤ S`, `1 ≤ G`, `L ≤ 2S`,
`U ≤ S · Rheight`, `1 ≤ D`, `1 ≤ T`, the bound `|c| ≤ B/D`, the caps `cap J S U r ≤ H` and
`S · rawDen r ≤ Q`, the costs `minDegree H Q (perimeterBound Rheight) B T ≤ N` and
`minMesh N (perimeterBound Rheight) B T ≤ G`, the crossing bit zero, and `A = G · rawDen r`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourExterior

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalL1 (rawDen)
open MetricTactics (bounded_of_distance_zero)
open RetainedRectangleSubdivision (rectangle rectangle_congr)
open RetainedInteriorWeightedPole (horizontalF verticalF data)
open RetainedExteriorRootFold (exterior_box_tolerance)
open RetainedRectangleRootSelection (crossingBit)
open RetainedPoleStripGeometry (cap)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open ContourJoinTwoLists (leftOn widthOn heightOn)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The contour sum of an exterior pole with residue `c`** on a mesh `A = G · rawDen r`. -/
theorem exterior_pole_small (H Q N J S L U Rheight r G c B D T A : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hG : Γ ⊢[PRAAx] le one G)
    (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hH : Γ ⊢[PRAAx] le (cap J S U r) H) (hQ : Γ ⊢[PRAAx] le (S*rawDen r) Q)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D) (hT : Γ ⊢[PRAAx] le one T)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) B T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) B T) G)
    (miss : Γ ⊢[PRAAx] crossingBit J S L U r ≐ zero)
    (hA : Γ ⊢[PRAAx] A ≐ G*rawDen r) :
    Γ ⊢[PRAAx] bounded (rectangle horizontalF verticalF (leftOn A L) zero
      (data J (A*S) (A*U) r c) (widthOn A S L) (heightOn A U)) one T := by
  have eS : Γ ⊢[PRAAx] G*(S*rawDen r) ≐ A*S :=
    ((congrMul hA (.eqRefl S)).eqTrans (by ipra_ring)).eqSymm
  have eL : Γ ⊢[PRAAx] G*(L*rawDen r) ≐ A*L :=
    ((congrMul hA (.eqRefl L)).eqTrans (by ipra_ring)).eqSymm
  have eU : Γ ⊢[PRAAx] G*(U*rawDen r) ≐ A*U :=
    ((congrMul hA (.eqRefl U)).eqTrans (by ipra_ring)).eqSymm
  have e := rectangle_congr (Γ := Γ) horizontalF verticalF eL (.eqRefl zero)
    (Common.congrPairT (Common.congrPairT (.eqRefl J) eS)
      (Common.congrPairT eU (.eqRefl (pairT r c))))
    (congrMonus (congrMul (.eqRefl two) eS) eL) (congrMul (.eqRefl two) eU)
  exact bounded_of_distance_zero hT (distance_congr e (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (exterior_box_tolerance H Q N J S L U Rheight r G c B D T hS hG hL hU hH hQ hD hc hT hN hM
      miss))

#print axioms exterior_pole_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourExterior
