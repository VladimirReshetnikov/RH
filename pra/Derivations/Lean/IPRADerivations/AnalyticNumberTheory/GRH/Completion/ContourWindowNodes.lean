import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourWindowMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourGeometry

/-!
# Two readings of the nodes of a parallelogram mesh

The nodes of `ContourWindowMesh` are `node c p q a b = c + a·p + b·q`.

* `node_affine`: an affine image of a mesh is a mesh,
  `t + s·node c p q a b = node (t + s·c) (s·p) (s·q) a b`. A chart `v = t + s·z` therefore carries
  the mesh `c`, `p`, `q` to the mesh `t + s·c`, `s·p`, `s·q`.
* `centered_node`: the nodes of the retained pole rows
  (`RetainedInteriorWeightedPole.horizontalF`, `verticalF`, which sample at
  `centered J x S j U = (x - S·anchor J)/S + i·(j - U)/S` with the steps `point 1 S 0 0 = 1/S` and
  `contourStep S = i/S`) are the nodes of the mesh with base point `centered J l S 0 U` and these
  two steps: `centered J (l+a) S b U = node (centered J l S 0 U) (point 1 S 0 0) (contourStep S) a b`
  for `S ≥ 1`.

Not proved here: no rectangle sum is compared in this module; `S ≥ 1` is a hypothesis of
`centered_node`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowNodes

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul)
open RetainedHorizontalContourGeometry (point centered)
open RetainedRightContourRootSum (contourStep)
open ContourWindowMesh (node)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- An affine image of a mesh is a mesh. -/
theorem node_affine (t s c p q a b : PTm n) :
    Γ ⊢[PRAAx] qadd t (qmul s (node c p q a b)) ≐ node (qadd t (qmul s c)) (qmul s p) (qmul s q) a b := by
  unfold node
  ipra_gauss_eq

/-- The nodes of the retained pole rows are the nodes of a mesh. -/
theorem centered_node (J l S U a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] centered J (l+a) S b U ≐
      node (centered J l S zero U) (point one S zero zero) (contourStep S) a b := by
  unfold node
  ipra_gauss_eq with [hS] using [centered, point, contourStep, ComplexPhase.numerator]

#print axioms node_affine
#print axioms centered_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourWindowNodes
