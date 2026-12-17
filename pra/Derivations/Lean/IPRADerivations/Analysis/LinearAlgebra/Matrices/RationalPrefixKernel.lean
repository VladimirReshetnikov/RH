import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagOccurrence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelComplement

/-! # Independence of two column prefixes

Test the joint prefix [A, −B] by its kernel projection. If the
projection is zero, a common family can only have zero coordinates
on both sides. The converse test works with any spanning projection. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockMatrices (vcatMat subMat subst_hcatMat subst_subMat)
open RationalBlockPartitions (top bot)
open RationalBlockTriangular (zeroMat matMul_zero_left matMul_zero_right subst_matNeg subst_zeroMat)
open RationalInnerInverse (inverse kernel kernel_zero subst_kernel)
open RationalKernelComplement (fixes_kernel)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matSub_self)
open RationalMetricPairing (matEq_of_matSub_zero)
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect
open private product from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailSystem

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y d w m P : PTm n}

def independent (A B d w : PTm n) :=
  matEq (kernel (system B A d w w) d (w+w)) (zeroMat (w+w) (w+w)) (w+w) (w+w)

ipra_subst independent [subst_matEq,subst_kernel,system,subst_hcatMat,subst_matNeg,subst_subMat,subst_zeroMat]

theorem joint_product (A B X Y d w m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (system B A d w w) (vcatMat X Y w w m) d (w+w) m)
      (matSub (matMul A X d w m) (matMul B Y d w m) d m) d m :=
  matEq_trans (product B A X Y d w m w) (matSub_congr_matEq (matEq_refl _ _ _)
    (matMul_congr_left Y _ _ _ (matEq_subMat_zero_id B d w)))

theorem common_of_kernel (ker : Γ ⊢[PRAAx] matEq (matMul (system B A d w w) P d (w+w) m)
    (zeroMat d m) d m) :
    let X := subMat P zero zero w m
    let Y := subMat P w zero w m
    Γ ⊢[PRAAx] matEq (matMul A X d w m) (matMul B Y d w m) d m := by
  intro X Y
  have split := matMul_congr_right (system B A d w w) d (w+w) m (matEq_vcat_subMat (Γ := Γ) P w w m)
  exact matEq_of_matSub_zero (matEq_trans (matEq_symm (joint_product A B X Y d w m))
    (matEq_trans (matEq_symm split) ker))

theorem zero_of_independent (sep : Γ ⊢[PRAAx] independent A B d w)
    (eq : Γ ⊢[PRAAx] matEq (matMul A X d w m) (matMul B Y d w m) d m) :
    Γ ⊢[PRAAx] matEq X (zeroMat w m) w m ⋏ matEq Y (zeroMat w m) w m := by
  let T := system B A d w w
  let Z := vcatMat X Y w w m
  have ker := matEq_trans (joint_product A B X Y d w m)
    (matEq_trans (matSub_congr_matEq eq (matEq_refl _ _ _)) (matSub_self _ d m))
  have nil := matEq_trans (matEq_symm (fixes_kernel (inverse T d (w+w)) ker))
    (matEq_trans (matMul_congr_left Z _ _ _ sep) (matMul_zero_left _ _ _ _))
  have row (R : PTm n) := matEq_trans (matMul_congr_right R w (w+w) m nil) (matMul_zero_right _ _ _ _)
  exact .andI (matEq_trans (matEq_symm (top X Y w w m)) (row _))
    (matEq_trans (matEq_symm (bot X Y w w m)) (row _))

theorem independent_of_kernel
    (nil : Γ ⊢[PRAAx] matEq P (zeroMat (w+w) (w+w)) (w+w) (w+w))
    (fix : let K := kernel (system B A d w w) d (w+w)
           Γ ⊢[PRAAx] matEq (matMul P K (w+w) (w+w) (w+w)) K (w+w) (w+w)) :
    Γ ⊢[PRAAx] independent A B d w :=
  matEq_trans (matEq_symm fix)
    (matEq_trans (matMul_congr_left _ _ _ _ nil) (matMul_zero_left _ _ _ _))

#print axioms joint_product
#print axioms common_of_kernel
#print axioms zero_of_independent
#print axioms independent_of_kernel

end LeanProofs.IPRA.Analysis.RationalTailSystem
