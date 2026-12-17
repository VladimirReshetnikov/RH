import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDecomposition

/-! # Recover a row correction from agreement on a kernel -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open RationalBlockTriangular (zeroMat matAdd matAdd_comm matAdd_congr_matEq matAdd_zero_left
  matAdd_zero_right matMul_zero_right)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left matSub_self matSub_congr_matEq
  matAdd_sub_cancel subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B Q K d k m : PTm n}

def agrees (A B Q d k m : PTm n) :=
  let R := kernel Q k m
  matEq (matMul A R d m m) (matMul B R d m m) d m

def adjustment (A B Q d k m : PTm n) := correction (matSub A B d m) Q d k m

ipra_subst agrees [subst_matMul,subst_kernel,subst_matEq]
ipra_subst adjustment [subst_correction,subst_matSub]

theorem decompose (A Q d k m : PTm n) :
    Γ ⊢[PRAAx] matEq A (matAdd (matMul A (kernel Q k m) d m m)
      (matMul (correction A Q d k m) Q d k m) d m) d m :=
  matEq_trans (matEq_symm (matAdd_sub_cancel _ _ d m))
    (matAdd_congr_matEq (matEq_symm (restrict_kernel A Q d k m)) (matEq_refl _ _ _))

theorem factor_zero
    (z : Γ ⊢[PRAAx] matEq (matMul A (kernel Q k m) d m m) (zeroMat d m) d m) :
    Γ ⊢[PRAAx] matEq A (matMul (correction A Q d k m) Q d k m) d m :=
  matEq_trans (decompose A Q d k m) (matEq_trans (matAdd_congr_matEq z (matEq_refl _ _ _))
    (matAdd_zero_left _ d m))

theorem agreement_of_adjustment
    (h : Γ ⊢[PRAAx] matEq A (matAdd B (matMul K Q d k m) d m) d m) :
    Γ ⊢[PRAAx] agrees A B Q d k m := by
  let R := kernel Q k m
  have gone := matEq_trans (matMul_assoc (Γ := Γ) K Q R d k m m)
    (matEq_trans (matMul_congr_right K d k m (kernel_zero Q k m)) (matMul_zero_right d k m K))
  exact matEq_trans (matMul_congr_left R d m m h)
    (matEq_trans (matMul_add_left B _ R d m m)
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) gone) (matAdd_zero_right _ _ _)))

theorem adjust (h : Γ ⊢[PRAAx] agrees A B Q d k m) :
    Γ ⊢[PRAAx] matEq A (matAdd B (matMul (adjustment A B Q d k m) Q d k m) d m) d m := by
  have z := matEq_trans (matMul_sub_left A B (kernel Q k m) d m m)
    (matEq_trans (matSub_congr_matEq h (matEq_refl _ _ _)) (matSub_self _ d m))
  exact matEq_trans (matEq_symm (matAdd_sub_cancel A B d m))
    (matEq_trans (matAdd_comm _ B d m) (matAdd_congr_matEq (matEq_refl _ _ _) (factor_zero z)))

#print axioms agreement_of_adjustment
#print axioms adjust

end LeanProofs.IPRA.Analysis.RationalInnerInverse
