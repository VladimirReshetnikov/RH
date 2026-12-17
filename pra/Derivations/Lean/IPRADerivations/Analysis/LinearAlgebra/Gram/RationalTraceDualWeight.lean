import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphModel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintWeight

/-! # Move a weight from the constraint rows to the dual rows

Transposing the weight on the dual side preserves the hyperbolic
pairing. In particular both presentations induce the same metric,
while the second keeps the original constraints in the graph.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub_congr_matEq)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dualWeighted (x : Coordinates n) (T t h d : PTm n) : Coordinates n :=
  let r := t*h
  let W := blockMetric T t h
  {x with dual := matMul (transpose W r r) x.dual r r d}

theorem transfer_defect (x y : Coordinates n) (W r d : PTm n) :
    let left (z : Coordinates n) := {z with constraint := matMul W z.constraint r r d}
    let right (z : Coordinates n) := {z with dual := matMul (transpose W r r) z.dual r r d}
    Γ ⊢[PRAAx] matEq ((left x).defect (left y) d r) ((right x).defect (right y) d r) d d := by
  intro left right
  refine matAdd_congr_matEq ?_ (matEq_symm ?_)
  · exact matEq_trans (matMul_congr_left y.dual d r d (transpose_matMul W x.constraint r r d))
      (matMul_assoc _ _ _ d r r d)
  have adj := matEq_trans (transpose_matMul (Γ := Γ) (transpose W r r) x.dual r r d)
    (matMul_congr_right _ d r r (transpose_transpose W r r))
  exact matEq_trans (matMul_congr_left y.constraint d r d adj) (matMul_assoc _ _ _ d r r d)

theorem dual_gram (x : Coordinates n) {J C T t h p d G : PTm n} :
    let r := t*h
    let b := p+h+(r+r)
    let M := model J C p h r
    let y := x.weighted T t h d
    let z := x.dualWeighted T t h d
    (Γ ⊢[PRAAx] matEq (metricGram M (y.chart p h d r) b d) G d d) →
    (Γ ⊢[PRAAx] matEq (metricGram M (z.chart p h d r) b d) G d d) := by
  intro r b M y z gram
  have defect := x.transfer_defect (Γ := Γ) x (blockMetric T t h) r d
  refine matEq_trans (z.model_gram J C p h d r) ?_
  exact matEq_trans (matSub_congr_matEq (matEq_refl _ d d) (matEq_symm defect))
    (matEq_trans (matEq_symm (y.model_gram J C p h d r)) gram)

#print axioms transfer_defect
#print axioms dual_gram

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
