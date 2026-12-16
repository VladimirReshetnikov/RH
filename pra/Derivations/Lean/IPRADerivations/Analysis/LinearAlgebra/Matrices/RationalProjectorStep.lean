import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Extending the action of an operator by an invariant block

The operator I + (T − I) P fixes every column killed by P.
On adding a block Z L with T Z = Z W, the corresponding change
therefore factors on the right as I + Z (W − I) L. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_assoc matAdd_congr_matEq
  matAdd_zero_right matMul_zero_right zeroMat)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_left matMul_sub_right
  matSub_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {T P P' Z L W m h : PTm n}

def onImage (T P m : PTm n) :=
  matAdd (identityMat m) (matMul (matSub T (identityMat m) m m) P m m m) m m

ipra_subst onImage [subst_matAdd,subst_matMul,subst_matSub,subst_identityMat]

theorem onImage_kernel (T : PTm n)
    (ker : Γ ⊢[PRAAx] matEq (matMul P Z m m h) (zeroMat m h) m h) :
    Γ ⊢[PRAAx] matEq (matMul (onImage T P m) Z m m h) Z m h := by
  let D := matSub T (identityMat m) m m
  have vanish := matEq_trans (matMul_assoc D P Z m m m h)
    (matEq_trans (matMul_congr_right D m m h ker) (matMul_zero_right m m h D))
  exact matEq_trans (matMul_add_left _ _ Z m m h)
    (matEq_trans (matAdd_congr_matEq (matMul_id_left Z m h) vanish) (matAdd_zero_right Z m h))

theorem onImage_step
    (upd : Γ ⊢[PRAAx] matEq P' (matAdd P (matMul Z L m h m) m m) m m)
    (ker : Γ ⊢[PRAAx] matEq (matMul P Z m m h) (zeroMat m h) m h)
    (act : Γ ⊢[PRAAx] matEq (matMul T Z m m h) (matMul Z W m h h) m h) :
    Γ ⊢[PRAAx] matEq (onImage T P' m) (matMul (onImage T P m)
      (matAdd (identityMat m) (matMul (matMul Z (matSub W (identityMat h) h h) m h h) L m h m) m m)
      m m m) m m := by
  let D := matSub T (identityMat m) m m
  let E := matSub W (identityMat h) h h
  let F := onImage T P m
  have shift : Γ ⊢[PRAAx] matEq (matMul D Z m m h) (matMul Z E m h h) m h :=
    matEq_trans (matMul_sub_left _ _ Z m m h)
      (matEq_trans (matSub_congr_matEq act (matEq_trans (matMul_id_left Z m h)
        (matEq_symm (matMul_id_right Z m h)))) (matEq_symm (matMul_sub_right Z W _ m h h)))
  have fixed := matEq_trans (matEq_symm (matMul_assoc F Z E m m h h))
    (matMul_congr_left E m h h (onImage_kernel T ker))
  have extra := matEq_trans (matEq_symm (matMul_assoc F _ L m m h m))
    (matEq_trans (matMul_congr_left L m h m (matEq_trans fixed (matEq_symm shift)))
      (matMul_assoc D Z L m m h m))
  have split := matEq_trans (matMul_congr_right D m m m upd) (matMul_add_right D P _ m m m)
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ m m) split)
    (matEq_trans (matEq_symm (matAdd_assoc _ _ _ m m)) (matEq_symm ?_))
  exact matEq_trans (matMul_add_right F _ _ m m m)
    (matAdd_congr_matEq (matMul_id_right F m m) extra)

#print axioms onImage_kernel
#print axioms onImage_step

end LeanProofs.IPRA.Analysis.RationalBlockRank
