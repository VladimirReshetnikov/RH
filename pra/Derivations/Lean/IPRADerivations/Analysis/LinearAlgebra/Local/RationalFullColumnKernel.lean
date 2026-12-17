import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Vanishing of the kernel and disjointness of two column blocks -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (top bot)
open RationalBlockTriangular (matNeg zeroMat matMul_zero_right matMul_hcat_vcat matAdd_neg_cancel
  matAdd_congr_matEq)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selected_factorization right_of_equal_width)
open RationalLocalExceptional (matMul_neg_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y b m k w : PTm n}

private theorem full_inverse {L J S r : PTm n}
    (width : Γ ⊢[PRAAx] r ≐ m)
    (sel : Γ ⊢[PRAAx] matEq (matMul A J b m r) S b r)
    (inv : Γ ⊢[PRAAx] matEq (matMul L S r b r) (identityMat r) r r) :
    Γ ⊢[PRAAx] matEq (matMul (matMul J L m r b) A m b m) (identityMat m) m m := by
  have eq := matEq_trans (matMul_assoc L A J r b m r)
    (matEq_trans (matMul_congr_right L r b r sel) inv)
  exact matEq_trans (matMul_assoc J L A m r b m) (right_of_equal_width width.eqSymm eq)

theorem full_kernel (full : Γ ⊢[PRAAx] rank A b m ≐ m)
    (ker : Γ ⊢[PRAAx] matEq (matMul A X b m w) (zeroMat b w) b w) :
    Γ ⊢[PRAAx] matEq X (zeroMat m w) m w := by
  have sel := selected_factorization (Γ := Γ) (identityMat b) A b m (sym b) (pivots b)
  have inv := full_inverse full sel.andE₁ sel.andE₂.andE₂
  exact matEq_trans (matEq_symm (matMul_id_left X m w))
    (matEq_trans (matMul_congr_left X m m w (matEq_symm inv))
      (matEq_trans (matMul_assoc _ A X m b m w) (matEq_trans
        (matMul_congr_right _ m b w ker) (matMul_zero_right _ _ _ _))))

theorem disjoint_columns (full : Γ ⊢[PRAAx] rank (hcatMat A B b m k) b (m+k) ≐ m+k)
    (same : Γ ⊢[PRAAx] matEq (matMul A X b m w) (matMul B Y b k w) b w) :
    Γ ⊢[PRAAx] matEq X (zeroMat m w) m w ⋏ matEq Y (zeroMat k w) k w := by
  have vx := full_kernel full (matEq_trans (matMul_hcat_vcat A B X (matNeg Y k w) b m k w)
    (matEq_trans (matAdd_congr_matEq same (matMul_neg_right B Y b k w)) (matAdd_neg_cancel _ b w)))
  have vy := full_kernel full (matEq_trans (matMul_hcat_vcat A B (matNeg X m w) Y b m k w)
    (matEq_trans (matAdd_congr_matEq (matMul_neg_right A X b m w) (matEq_symm same))
      (matEq_trans (RationalBlockTriangular.matAdd_comm _ _ b w) (matAdd_neg_cancel _ b w))))
  exact .andI (matEq_trans (matEq_symm (top _ _ m k w))
    (matEq_trans (matMul_congr_right _ m (m+k) w vx) (matMul_zero_right _ _ _ _)))
    (matEq_trans (matEq_symm (bot _ _ m k w))
      (matEq_trans (matMul_congr_right _ k (m+k) w vy) (matMul_zero_right _ _ _ _)))

#print axioms full_kernel
#print axioms disjoint_columns

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
