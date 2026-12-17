import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJointCorrection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Read the two components in a restricted joint matrix

A joint matrix has the form [S A, C ker D]. Restricting its domain
to the kernel of its composite with F gives columns W = S L + C Z
with F W = 0 and D Z = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open RationalBlockPartitions (upper lower split_rows)
open RationalBlockTriangular (matAdd zeroMat matAdd_congr_matEq matMul_hcat_vcat matMul_zero_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem joint_kernel (S A C D F d r m b e t : PTm n) :
    let k := m+b
    let U := jointColumns (matMul S A d r m) C D d m b e
    let K := kernel (matMul F U t d k) t k
    let W := matMul U K d k k
    let L := matMul A (matMul (upper m b) K m k k) r m k
    let Z := matMul (kernel D e b) (matMul (lower m b) K b k k) b b k
    Γ ⊢[PRAAx] matEq (matMul F W t d k) (zeroMat t k) t k ⋏
      matEq (matMul D Z e b k) (zeroMat e k) e k ⋏
      matEq W (matAdd (matMul S L d r k) (matMul C Z d b k) d k) d k := by
  intro k U K W L Z
  let X := matMul (upper m b) K m k k
  let Y := matMul (lower m b) K b k k
  refine .andI (matEq_trans (matEq_symm (matMul_assoc F U K t d k k)) (kernel_zero _ _ _)) (.andI ?_ ?_)
  · exact matEq_trans (matEq_symm (matMul_assoc D (kernel D e b) Y e b b k))
      (matEq_trans (matMul_congr_left Y e b k (kernel_zero D e b)) (matMul_zero_left e b k Y))
  exact matEq_trans (matMul_congr_right U d k k (split_rows K m b k))
    (matEq_trans (matMul_hcat_vcat _ _ X Y d m b k)
      (matAdd_congr_matEq (matMul_assoc S A X d r m k) (matMul_assoc C _ Y d b b k)))

#print axioms joint_kernel

end LeanProofs.IPRA.Analysis.RationalInnerInverse
