import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPrefix

/-! # Every product of differences satisfies all the orbit equations -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_self
  matAdd_sub_cancel matMul_sub_left matMul_sub_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

theorem extend_product (T m i j : PTm n)
    (e : Γ ⊢[PRAAx] centralizes (entry T j) T m j)
    (period : Γ ⊢[PRAAx] matEq (power (entry T j) m i) (identityMat m) m m)
    (ih : Γ ⊢[PRAAx] joint T m i j (product T m j) m) :
    Γ ⊢[PRAAx] joint T m i (succ j) (product T m (succ j)) m := by
  have last := new_constraint e period
  unfold joint
  ipra_enter [ha] with [ih,last] using [subst_joint,subst_killed,subst_entry,subst_product]
  ipra_cases (Order.lt_succ_cases ha) as [lt,eq] with [ih,last]
  · exact old_constraint (joint_at ih lt)
  · ipra_rw [eq] using [subst_killed,subst_entry]
    exact last

theorem product_joint (T m i f : PTm n)
    (h : Γ ⊢[PRAAx] commuting T m f) (per : Γ ⊢[PRAAx] periodic T m i f) :
    Γ ⊢[PRAAx] joint T m i f (product T m f) m := by
  ipra_binduct_upto f using [subst_joint,subst_product]
  · unfold joint
    ipra_enter [ha] using [subst_killed,subst_entry,subst_product]
    exact lt_irrefl _ _ (lt_of_lt_of_le ha (zero_le _))
  · ipra_step [ih,hj] with [h,per] using [subst_commuting,subst_periodic,subst_joint,subst_product]
    exact extend_product _ _ _ _ (commuting_at h hj) (periodic_at per hj) ih

theorem joint_image (T m i f X Y k : PTm n)
    (h : Γ ⊢[PRAAx] commuting T m f) (per : Γ ⊢[PRAAx] periodic T m i f)
    (eq : Γ ⊢[PRAAx] matEq (matMul (product T m f) X m m k) Y m k) :
    Γ ⊢[PRAAx] joint T m i f Y k := by
  have all := product_joint T m i f h per
  unfold joint
  ipra_enter [ha] with [eq,all] using
    [subst_matEq,subst_matMul,subst_product,subst_joint,subst_killed,subst_entry]
  ipra_scope a sh Δ shifting [m,k,X]
  have row := joint_at all ha
  refine matEq_trans (matMul_congr_right _ m' m' k' (matEq_symm eq)) ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ _ X' m' m' m' k'))
    (matEq_trans (matMul_congr_left X' m' m' k' row) (matMul_zero_left _ _ _ _))

#print axioms joint_image

end LeanProofs.IPRA.Analysis.RationalCyclicAction
