import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDecomposition

/-! # Transport and stability of finitely generated rational images

The generator matrix B can be dependent and the auxiliary matrices
can be rectangular. Factorizations are computed using an inner inverse. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_left matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B A E U V d w b k m : PTm n}

theorem image_right (X k : PTm n) (h : Γ ⊢[PRAAx] inImage B A d w b) :
    Γ ⊢[PRAAx] inImage B (matMul A X d b k) d w k :=
  of_factor (matEq_trans (matMul_congr_left X d b k h) (matMul_assoc _ _ _ _ _ _ _))

theorem image_apply (map : Γ ⊢[PRAAx] inImage E (matMul U B m d w) m k w)
    (h : Γ ⊢[PRAAx] inImage B A d w b) :
    Γ ⊢[PRAAx] inImage E (matMul U A m d b) m k b := by
  have eq := matEq_trans (matMul_congr_right U m d b h)
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
  exact of_factor (matEq_trans eq (image_right _ _ map))

theorem image_zero (z : Γ ⊢[PRAAx] matEq (matMul U B m d w) (zeroMat m w) m w)
    (h : Γ ⊢[PRAAx] inImage B A d w b) :
    Γ ⊢[PRAAx] matEq (matMul U A m d b) (zeroMat m b) m b :=
  matEq_trans (matMul_congr_right U m d b h)
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ m w b z) (matMul_zero_left _ _ _ _)))

theorem stable_complement (h : Γ ⊢[PRAAx] inImage B (matMul U B d d w) d w w) :
    Γ ⊢[PRAAx] inImage B (matMul (matSub (identityMat d) U d d) B d d w) d w w := by
  let X := coordinates B (matMul U B d d w) d w w
  apply of_factor (W := matSub (identityMat w) X w w)
  exact matEq_trans (matMul_sub_left _ _ B d d w)
    (matEq_trans (matSub_congr_matEq (matEq_trans (matMul_id_left B d w)
      (matEq_symm (matMul_id_right B d w))) h) (matEq_symm (matMul_sub_right B _ X d w w)))

#print axioms image_right
#print axioms image_apply
#print axioms image_zero
#print axioms stable_complement

end LeanProofs.IPRA.Analysis.RationalInnerInverse
