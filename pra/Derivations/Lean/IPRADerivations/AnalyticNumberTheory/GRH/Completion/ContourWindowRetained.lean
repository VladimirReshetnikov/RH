import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourWindowSmall
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourWindowNodes
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorPoleRectangleGeometry

/-!
# The polynomial contour sum on the mesh of the retained pole rows

The retained pole rows (`RetainedInteriorWeightedPole.horizontalF`, `verticalF`) sample at the
nodes `centered J x S j U` with the steps `point 1 S 0 0 = 1/S` and `contourStep S = i/S`. By
`ContourWindowNodes.centered_node` these are the nodes of the mesh

    c = centered J l S 0 U,   p = point 1 S 0 0,   q = contourStep S.

This module discharges the hypotheses of `ContourWindowSmall.polynomial_rectangle_small` on the
two steps for this mesh (`S ≥ 1`):

* `horizontal_step_canonical`, `vertical_step_canonical`, `horizontal_step_bounded`,
  `vertical_step_bounded`: both steps are canonical and of modulus at most `1/S`;
* `retained_rectangle_small`: for a table `P` of length `d+1` with `|P| ≤ M` on `|w| ≤ 2L`
  (`L ≥ 1`), a base point `|centered J l S 0 U| ≤ K/S`, `2 ≤ L·S` and `K + W + H ≤ L·S`,

      |rectangle horizontalF verticalF 0 0 (meshData P c p q) W H| ≤ H·W·16·M / (S·(L·S)²),

  where the rows are those of `ContourWindowMesh` and sample `(1/S)·P(z)` and `(i/S)·P(z)` at the
  nodes `z = centered J (l+a) S b U`.

Not proved here: the table `P` is evaluated in the coordinate of `centered`; a table given in
another chart has to be carried over by `ContourWindowNodes.node_affine`. The cap of `P`, the
bound `K` of the base point and the two order relations are hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowRetained

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (oneCode)
open GaussianRationalHorner (canonical ofGaussian ofGaussian_canonical qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalReciprocal (bound_congr)
open FinitePolePilotChain (diskCap)
open RetainedHorizontalContourGeometry (point centered)
open RetainedRightContourRootSum (contourStep)
open RetainedExteriorPoleRectangleGeometry (horizontal_displacement vertical_displacement
  horizontal_distance vertical_distance)
open RetainedRectangleSubdivision (rectangle)
open ContourWindowMesh (meshData horizontalF verticalF)
open ContourWindowSmall (polynomial_rectangle_small)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem horizontal_step_canonical (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] canonical (point one S zero zero) :=
  ofGaussian_canonical _ _ hS

theorem vertical_step_canonical (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] canonical (contourStep S) :=
  ofGaussian_canonical _ _ hS

theorem horizontal_step_value (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] point one S zero zero ≐ ofGaussian oneCode S := by
  ipra_gauss_eq with [hS] using [point]

theorem horizontal_step_bounded (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (point one S zero zero) one S :=
  bound_congr ((horizontal_displacement zero S zero zero hS).eqTrans (horizontal_step_value S hS).eqSymm)
    (.eqRefl _) (.eqRefl _) (horizontal_distance zero S zero zero hS)

theorem vertical_step_bounded (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (contourStep S) one S :=
  bound_congr (vertical_displacement zero S zero zero hS) (.eqRefl _) (.eqRefl _)
    (vertical_distance zero S zero zero hS)

/-- **The polynomial contour sum on the mesh of the retained pole rows.** -/
theorem retained_rectangle_small (P d L M J l S U K W H : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ d) (hL : Γ ⊢[PRAAx] le one L)
    (cap : Γ ⊢[PRAAx] diskCap P (two*L) one M one) (hS : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] bounded (centered J l S zero U) K S)
    (hhalf : Γ ⊢[PRAAx] le two (L*S))
    (room : Γ ⊢[PRAAx] le (K+(W+H)) (L*S)) :
    Γ ⊢[PRAAx] distanceBounded
      (rectangle horizontalF verticalF zero zero
        (meshData P (centered J l S zero U) (point one S zero zero) (contourStep S)) W H) qzero
      (H*(W*(num 16*M))) (S*((L*S)*(L*S))) :=
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (polynomial_rectangle_small P d L M (centered J l S zero U) (point one S zero zero) (contourStep S)
      K one S zero zero W H hP hL cap (horizontal_step_canonical S hS) (vertical_step_canonical S hS) hS
      hc (horizontal_step_bounded S hS) (vertical_step_bounded S hS)
      (le_congr (by ipra_ring) (.eqRefl _) hhalf) (le_congr (by ipra_ring) (.eqRefl _) room))

#print axioms retained_rectangle_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowRetained
