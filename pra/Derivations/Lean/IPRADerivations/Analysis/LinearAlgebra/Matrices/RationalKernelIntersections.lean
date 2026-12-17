import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStackedKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelComplement

/-! # Restrict agreement to a subspace and intersect two kernels -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockRank (unstack_zero)
open RationalBlockTriangular (zeroMat)
open RationalKernelComplement (fixes_kernel)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B T X e a d w : PTm n}

theorem on_kernel (ok : Γ ⊢[PRAAx] agrees A B T e a d)
    (ker : Γ ⊢[PRAAx] matEq (matMul T X a d w) (zeroMat a w) a w) :
    Γ ⊢[PRAAx] matEq (matMul A X e d w) (matMul B X e d w) e w := by
  have fixed := fixes_kernel (inverse T a d) ker
  have fix (U : PTm n) := matEq_trans (matMul_assoc U (kernel T a d) X e d d w)
    (matMul_congr_right U e d w fixed)
  exact matEq_trans (matEq_symm (fix A)) (matEq_trans (matMul_congr_left X e d w ok) (fix B))

theorem common_zero (ok : Γ ⊢[PRAAx] agrees A B T e a d)
    (ker : Γ ⊢[PRAAx] matEq (matMul (vcatMat T A a e d) X (a+e) d w)
      (zeroMat (a+e) w) (a+e) w) :
    Γ ⊢[PRAAx] matEq (matMul B X e d w) (zeroMat e w) e w := by
  have split := unstack_zero ker
  exact matEq_trans (matEq_symm (on_kernel ok split.andE₁)) split.andE₂

#print axioms common_zero

end LeanProofs.IPRA.Analysis.RationalInnerInverse
