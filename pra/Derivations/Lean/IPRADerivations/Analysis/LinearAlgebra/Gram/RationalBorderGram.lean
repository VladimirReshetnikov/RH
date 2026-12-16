import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing

/-! # The Gram matrix after adding a block of graph coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (blockDiagMat hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matAdd matEq_hcatMat matEq_vcatMat matAdd_congr_matEq
  matMul_zero_left matMul_zero_right transpose_identityMat transpose_zeroMat)
open RationalBorderPairing (pairing_rows hcat_zero)
open RationalBlockPartitions (interchange block_rows)
open RationalLocalLattice (matMul_hcat_right)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem tail_gram (C p q : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram C (hcatMat (zeroMat q p) (identityMat q) q p q) q (p+q))
      (blockDiagMat (zeroMat p p) C p q) (p+q) (p+q) := by
  let V := hcatMat (zeroMat q p) (identityMat q) q p q
  have z := matEq_trans (matMul_congr_left C p q q (transpose_zeroMat (Γ := Γ) q p))
    (matMul_zero_left p q q C)
  have id := matEq_trans (matMul_congr_left C q q q (transpose_identityMat (Γ := Γ) q))
    (matMul_id_left C q q)
  refine matEq_trans (pairing_rows C _ _ V q p q (p+q))
    (matEq_trans (matEq_vcatMat ?_ ?_) (matEq_symm (block_rows _ C p q)))
  · exact matEq_trans (matMul_congr_left V p q (p+q) z)
      (matEq_trans (matMul_zero_left p q _ V) (matEq_symm (hcat_zero p p q)))
  exact matEq_trans (matMul_congr_left V q q (p+q) id)
    (matEq_trans (matMul_hcat_right C _ _ q q p q)
      (matEq_hcatMat (matMul_zero_right q q p C) (matMul_id_right C q q)))

theorem border_gram (J C W P b p q : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (blockDiagMat J C b q)
      (hcatMat (lift W b p q) (graph P b q) (b+q) p q) (b+q) (p+q))
      (matAdd (metricGram J (hcatMat W P b p q) b (p+q))
        (blockDiagMat (zeroMat p p) C p q) (p+q) (p+q)) (p+q) (p+q) := by
  have rows := interchange (Γ := Γ) W P (zeroMat q p) (identityMat q) b q p q
  have adj := matMul_congr_left (blockDiagMat J C b q) (p+q) (b+q) (b+q)
    (transpose_congr_matEq rows)
  refine matEq_trans (matMul_congr_left _ (p+q) (b+q) (p+q) adj) ?_
  refine matEq_trans (matMul_congr_right _ (p+q) (b+q) (p+q) rows) ?_
  exact matEq_trans (cross_vcat J C _ _ _ _ b q _ _)
    (matAdd_congr_matEq (matEq_refl _ _ _) (tail_gram C p q))

#print axioms border_gram

end LeanProofs.IPRA.Analysis.RationalBorderMetric
