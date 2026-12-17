import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDirectPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSignedHalves
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBorderRestriction

/-! # Restrict a weighted form by keeping the first and last summands

Only the left factor needs to respect the splitting. The form to
which the weight is applied may have arbitrary off-diagonal blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalBorderedColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (blockDiagMat hcatMat)
open RationalBlockPartitions (upper block_rows)
open RationalBlockTriangular (zeroMat matEq_hcatMat matMul_zero_right matMul_zero_left)
open RationalBorderMetric (initial_transpose)
open RationalImageIntersection (transpose_directSum directSum_product)
open RationalLocalLattice (matMul_hcat_right matMul_hcat_blockDiag)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B W j k h : PTm n}

theorem initial_weight
    (split : Γ ⊢[PRAAx] matEq W (blockDiagMat A B j k) (j+k) (j+k)) :
    let U := transpose (initial j k) (j+k) j
    Γ ⊢[PRAAx] matEq (matMul U W j (j+k) (j+k)) (matMul A U j j (j+k)) j (j+k) := by
  intro U
  have tr := initial_transpose (Γ := Γ) j k
  have front := matEq_trans (matMul_congr_left W j (j+k) (j+k) tr)
    (matEq_trans (matMul_congr_right (upper j k) _ _ _ split)
      (matMul_hcat_blockDiag _ _ A B j j k))
  have back := matEq_trans (matMul_congr_right A j j (j+k) tr)
    (matMul_hcat_right A _ _ j j j k)
  exact matEq_trans front (matEq_trans
    (matEq_hcatMat (matMul_id_left A j j) (matMul_zero_left j k k B))
    (matEq_symm (matEq_trans back
      (matEq_hcatMat (matMul_id_right A j j) (matMul_zero_right j j k A)))))

theorem extend_weight (C h : PTm n)
    (split : Γ ⊢[PRAAx] matEq W (blockDiagMat A B j k) (j+k) (j+k)) :
    let q := j+k+h
    let S := transpose (extend (initial j k) (j+k) j h) q (j+h)
    Γ ⊢[PRAAx] matEq (matMul S (blockDiagMat W C (j+k) h) (j+h) q q)
      (matMul (blockDiagMat A C j h) S (j+h) (j+h) q) (j+h) q := by
  intro q S
  let U := transpose (initial j k) (j+k) j
  have unit := RationalBlockTriangular.transpose_identityMat (Γ := Γ) h
  have left := matEq_trans (matMul_congr_left C h h h unit) (matMul_id_left C h h)
  have right := matEq_trans (matMul_congr_right C h h h unit) (matMul_id_right C h h)
  have tr := transpose_directSum (Γ := Γ) (initial j k) (identityMat h) (j+k) h j h
  have front := matEq_trans (matMul_congr_left _ (j+h) q q tr)
    (matEq_trans (matMul_congr_right _ _ _ _ (block_rows W C (j+k) h))
      (directSum_product (initial_weight split) left))
  have back := matEq_trans (matMul_congr_right (blockDiagMat A C j h) _ _ _ tr)
    (matEq_trans (matMul_congr_left _ _ _ _ (block_rows A C j h))
      (directSum_product (matEq_refl (matMul A U j j (j+k)) j (j+k)) right))
  exact matEq_trans front (matEq_symm back)

theorem restrict_weight (C M h : PTm n)
    (split : Γ ⊢[PRAAx] matEq W (blockDiagMat A B j k) (j+k) (j+k)) :
    let q := j+k+h
    let S := extend (initial j k) (j+k) j h
    Γ ⊢[PRAAx] matEq (metricGram (matMul (blockDiagMat W C (j+k) h) M q q q) S q (j+h))
      (matMul (blockDiagMat A C j h) (metricGram M S q (j+h)) (j+h) (j+h) (j+h))
      (j+h) (j+h) := by
  intro q S
  let T := transpose S q (j+h)
  let D := blockDiagMat A C j h
  have rows := matEq_trans (matEq_symm (matMul_assoc T _ M (j+h) q q q))
    (matEq_trans (matMul_congr_left M _ _ _ (extend_weight C h split))
      (matMul_assoc D T M (j+h) (j+h) q q))
  exact matEq_trans (matMul_congr_left S _ _ _ rows) (matMul_assoc D _ S (j+h) (j+h) q (j+h))

#print axioms initial_weight
#print axioms extend_weight
#print axioms restrict_weight

end LeanProofs.IPRA.Analysis.RationalBorderedColumns
