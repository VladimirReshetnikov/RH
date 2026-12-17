import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphRelation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedListRows

/-! # Transport of the frame row equation along an isometry

When X sends B to F, the metric rows of B are the rows of F
composed with X. The same multiplier therefore works on both
sets of product rows. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockTriangular (matMul_vcat_left matEq_vcatMat matNeg_congr_matEq)
open RationalBorderMetric (pairRows)
open RationalBorderScale (border)
open RationalLocalExceptional (matMul_neg_left)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing_isometry_rect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J X B F d r h N L : PTm n}

theorem RationalBorderMetric.transport_rows {m : PTm n}
    (iso : Γ ⊢[PRAAx] matEq (metricGram J X d d) J d d)
    (map : Γ ⊢[PRAAx] matEq (matMul X B d d m) F d m) :
    Γ ⊢[PRAAx] matEq (matMul (pairRows J F d m) X m d d) (pairRows J B d m) m d := by
  have pair := pairing_isometry_rect J J X B (identityMat d) d d m d iso
  have rows := matMul_congr_left J m d d (transpose_congr_matEq map)
  have same := matEq_trans (matMul_congr_right _ _ _ _ (matMul_id_right X d d))
    (matMul_congr_left X _ _ _ rows)
  exact matEq_trans (matEq_symm (matEq_trans pair same)) (matMul_id_right _ m d)

namespace RationalMetricGraph.Coordinates

theorem product_rows_compose (x : Coordinates n) (X N p h d r : PTm n) :
    let y := x.compose X p h d r
    Γ ⊢[PRAAx] matEq (matMul (x.productRows N h r d) X (r+h) d d)
      (y.productRows N h r d) (r+h) d := by
  let A := matMul (border N h) x.negPart h h d
  have bot := matEq_trans (matMul_neg_left (Γ := Γ) A X h d d)
    (matNeg_congr_matEq (matMul_assoc (border N h) x.negPart X h h d d))
  exact matEq_trans (matMul_neg_left _ X (r+h) d d)
    (matNeg_congr_matEq (matEq_trans (matMul_vcat_left _ _ X r h d d)
      (matEq_vcatMat (matEq_refl _ _ _) bot)))

theorem frame_row_transport (x : Coordinates n) (p : PTm n)
    (iso : Γ ⊢[PRAAx] matEq (metricGram J X d d) J d d)
    (map : Γ ⊢[PRAAx] matEq (matMul X B d d (r+h)) F d (r+h))
    (rows : Γ ⊢[PRAAx] matEq (matMul L (x.productRows N h r d) (r+h) (r+h) d)
      (pairRows J F d (r+h)) (r+h) d) :
    let y := x.compose X p h d r
    Γ ⊢[PRAAx] matEq (matMul L (y.productRows N h r d) (r+h) (r+h) d)
      (pairRows J B d (r+h)) (r+h) d :=
  matEq_trans (matMul_congr_right L _ _ _ (matEq_symm (x.product_rows_compose X N p h d r)))
    (matEq_trans (matEq_symm (matMul_assoc _ _ X (r+h) (r+h) d d))
      (matEq_trans (matMul_congr_left X _ _ _ rows) (RationalBorderMetric.transport_rows iso map)))

#print axioms RationalBorderMetric.transport_rows
#print axioms product_rows_compose
#print axioms frame_row_transport

end RationalMetricGraph.Coordinates
end LeanProofs.IPRA.Analysis
