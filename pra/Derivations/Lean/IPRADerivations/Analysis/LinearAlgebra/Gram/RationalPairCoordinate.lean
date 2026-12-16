import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAlgebraDeterminant

/-! # Recovering an algebra coordinate from the second block of a product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_at isBlockAlgMat_matMul)
open RationalBlockMatrices (hcatMat subst_hcatMat subst_subMat)
open RationalBlockSchur (blk)
open RationalLocalDefect (matEq_subMat matEq_subMat_hcat_right)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg regRep algCoords inRegAlg_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a h v Y L Z W : PTm n}

theorem pair_coordinate (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a v two h Y)
    (hl : Γ ⊢[PRAAx] isBlockAlgMat E a one v h L)
    (columns : Γ ⊢[PRAAx] matEq Y (hcatMat Z W (v*h) h h) (v*h) (two*h)) :
    Γ ⊢[PRAAx] matEq (matMul L W h (v*h) h)
      (regRep E h (algCoords (matMul L W h (v*h) h) a h)) h h := by
  have block := isBlockAlgMat_at (isBlockAlgMat_matMul alg hl hy)
    (Order.lt_succ_of_le (le_refl zero)) (Order.lt_succ_of_le (le_refl one))
  refine inRegAlg_congr_matEq ?_ block
  have dim : Γ ⊢[PRAAx] two*h ≐ h+h := by ipra_ring
  ipra_rw [dim] at columns using [subst_matEq,subst_hcatMat]
  unfold blk
  ipra_rw [dim,zero_mul h,one_mul h] using [subst_matEq,subst_subMat,subst_matMul]
  have split := matEq_trans (matMul_congr_right L h (v*h) (h+h) columns)
    (matMul_hcat_right L Z W h (v*h) h h)
  have rows := le_congr (zero_add h).eqSymm (.eqRefl h) (le_refl (Γ := Γ) h)
  exact matEq_trans (matEq_subMat rows (le_refl (h+h)) split) (matEq_subMat_hcat_right _ _ h h h)

#print axioms pair_coordinate

end LeanProofs.IPRA.Analysis.RationalSelectedTests
