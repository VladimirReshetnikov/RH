import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm

/-! # Applying a repeated metric to two stacked row families -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open RationalBlockMatrices (blockDiagMat vcatMat subst_vcatMat subst_subMat)
open RationalBlockPartitions (block_rows)
open RationalBlockSchur (blk matEq_vcat_hcat_subMat)
open RationalBlockTriangular (matEq_hcatMat matEq_vcatMat matMul_blockDiag_vcat subst_zeroMat)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric blk_blockMetric_diag blk_blockMetric_off)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem two_metric_diag (T h : PTm n) :
    Γ ⊢[PRAAx] matEq (blockMetric T two h) (blockDiagMat T T h h) (h+h) (h+h) := by
  have lo : Γ ⊢[PRAAx] lt zero two := Common.one_le_two
  have hi : Γ ⊢[PRAAx] lt one two := le_refl two
  have ne : Γ ⊢[PRAAx] neg (zero ≐ one) := Common.ne_of_lt (le_refl one)
  have xx := blk_blockMetric_diag T two h zero zero lo lo (.eqRefl _)
  have xy := blk_blockMetric_off T two h zero one lo hi ne
  have yx := blk_blockMetric_off T two h one zero hi lo (Order.ne_symm ne)
  have yy := blk_blockMetric_diag T two h one one hi hi (.eqRefl _)
  unfold blk at xx xy yx yy
  ipra_rw [zero_mul h] at xx using [subst_matEq,subst_subMat,subst_blockMetric]
  ipra_rw [zero_mul h,one_mul h] at xy using [subst_matEq,subst_subMat,subst_blockMetric,subst_zeroMat]
  ipra_rw [zero_mul h,one_mul h] at yx using [subst_matEq,subst_subMat,subst_blockMetric,subst_zeroMat]
  ipra_rw [one_mul h] at yy using [subst_matEq,subst_subMat,subst_blockMetric]
  exact matEq_trans (matEq_vcat_hcat_subMat _ h h) (matEq_trans
    (matEq_vcatMat (matEq_hcatMat xx xy) (matEq_hcatMat yx yy)) (matEq_symm (block_rows T T h h)))

theorem two_metric (T X Y h b : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blockMetric T two h) (vcatMat X Y h h b) (two*h) (two*h) b)
      (vcatMat (matMul T X h h b) (matMul T Y h h b) h h b) (two*h) b := by
  have dim : Γ ⊢[PRAAx] two*h ≐ h+h := by ipra_ring
  ipra_rw [dim] using [subst_matEq,subst_matMul,subst_blockMetric,subst_vcatMat]
  exact matEq_trans (matMul_congr_left _ (h+h) (h+h) b (two_metric_diag T h))
    (matMul_blockDiag_vcat T T X Y h h b)

#print axioms two_metric_diag
#print axioms two_metric

end LeanProofs.IPRA.Analysis.RationalSelectedTests
