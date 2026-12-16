import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # The kernel of a vertical stack is the intersection of the kernels -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (top bot)
open RationalBlockTriangular (zeroMat matMul_vcat_left matEq_vcatMat matMul_zero_right)
open RationalBorderPairing (vcat_zero)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X m e b k : PTm n}

theorem stack_zero (ha : Γ ⊢[PRAAx] matEq (matMul A X m b k) (zeroMat m k) m k)
    (hb : Γ ⊢[PRAAx] matEq (matMul B X e b k) (zeroMat e k) e k) :
    Γ ⊢[PRAAx] matEq (matMul (vcatMat A B m e b) X (m+e) b k)
      (zeroMat (m+e) k) (m+e) k :=
  matEq_trans (matMul_vcat_left A B X m e b k)
    (matEq_trans (matEq_vcatMat ha hb) (vcat_zero m e k))

theorem unstack_zero (h : Γ ⊢[PRAAx] matEq (matMul (vcatMat A B m e b) X (m+e) b k)
    (zeroMat (m+e) k) (m+e) k) :
    Γ ⊢[PRAAx] matEq (matMul A X m b k) (zeroMat m k) m k ⋏
      matEq (matMul B X e b k) (zeroMat e k) e k := by
  have parts := matEq_trans (matEq_symm (matMul_vcat_left A B X m e b k)) h
  exact .andI (matEq_trans (matEq_symm (top _ _ m e k))
      (matEq_trans (matMul_congr_right _ m (m+e) k parts) (matMul_zero_right m (m+e) k _)))
    (matEq_trans (matEq_symm (bot _ _ m e k))
      (matEq_trans (matMul_congr_right _ e (m+e) k parts) (matMul_zero_right e (m+e) k _)))

#print axioms stack_zero
#print axioms unstack_zero

end LeanProofs.IPRA.Analysis.RationalBlockRank
