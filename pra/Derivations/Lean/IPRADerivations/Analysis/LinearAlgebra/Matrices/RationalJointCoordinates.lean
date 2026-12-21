import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # Recover a matrix from two systems of linear coordinates

If H Q + X T is the identity, the pair of images under Q and T
determines every column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalMatrixDistributivity (matMul_add_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H Q X T d s m A B N : PTm n}

theorem joint_reconstruction (A N : PTm n)
    (split : Γ ⊢[PRAAx] matEq (matAdd (matMul H Q d s d) (matMul X T d m d) d d) (identityMat d) d d) :
    Γ ⊢[PRAAx] matEq A (matAdd (matMul H (matMul Q A s d N) d s N)
      (matMul X (matMul T A m d N) d m N) d N) d N := by
  refine matEq_trans (matEq_symm (matMul_id_left A d N))
    (matEq_trans (matMul_congr_left A d d N (matEq_symm split)) ?_)
  exact matEq_trans (matMul_add_left _ _ A d d N)
    (matAdd_congr_matEq (matMul_assoc H Q A d s d N) (matMul_assoc X T A d m d N))

theorem joint_injective
    (split : Γ ⊢[PRAAx] matEq (matAdd (matMul H Q d s d) (matMul X T d m d) d d) (identityMat d) d d)
    (u : Γ ⊢[PRAAx] matEq (matMul Q A s d N) (matMul Q B s d N) s N)
    (v : Γ ⊢[PRAAx] matEq (matMul T A m d N) (matMul T B m d N) m N) :
    Γ ⊢[PRAAx] matEq A B d N :=
  matEq_trans (joint_reconstruction A N split)
    (matEq_trans (matAdd_congr_matEq (matMul_congr_right H d s N u) (matMul_congr_right X d m N v))
      (matEq_symm (joint_reconstruction B N split)))

#print axioms joint_injective

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
