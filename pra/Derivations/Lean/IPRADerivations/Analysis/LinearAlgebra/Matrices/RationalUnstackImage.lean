import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStackedKernel

/-! # Reading both images of a vertical stack -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (top bot)
open RationalBlockTriangular (matMul_vcat_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y Z p q d m : PTm n}

theorem unstack_image (eq : Γ ⊢[PRAAx] matEq (matMul (vcatMat A B p q d) X (p+q) d m)
    (vcatMat Y Z p q m) (p+q) m) :
    Γ ⊢[PRAAx] matEq (matMul A X p d m) Y p m ⋏ matEq (matMul B X q d m) Z q m := by
  have rows := matEq_trans (matEq_symm (matMul_vcat_left A B X p q d m)) eq
  exact .andI (matEq_trans (matEq_symm (top _ _ p q m))
    (matEq_trans (matMul_congr_right _ p (p+q) m rows) (top Y Z p q m)))
    (matEq_trans (matEq_symm (bot _ _ p q m))
      (matEq_trans (matMul_congr_right _ q (p+q) m rows) (bot Y Z p q m)))

#print axioms unstack_image

end LeanProofs.IPRA.Analysis.RationalBlockRank
