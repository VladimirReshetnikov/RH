import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # Telescoping an orbit sum

If the generator has period dividing i, its i-term orbit sum
annihilates every difference. The converse will use a second sum. -/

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

theorem geometric_step (T m i : PTm n)
    (ih : Γ ⊢[PRAAx] matEq (matAdd (matMul (difference T m) (orbitSum T m i) m m m)
      (power T m i) m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul (difference T m) (orbitSum T m (succ i)) m m m)
      (power T m (succ i)) m m) (identityMat m) m m := by
  let D := difference T m
  let P := power T m i
  let S := orbitSum T m i
  ipra_rw [orbit_succ,power_succ] using [subst_matEq,subst_matAdd,subst_matMul]
  refine matEq_trans (matAdd_congr_matEq (matMul_add_right D S P m m m) (matEq_refl _ _ _)) ?_
  refine matEq_trans (matAdd_assoc _ _ _ m m) (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) ?_) ih)
  exact matEq_trans (matAdd_congr_matEq (diff_apply T P m m) (matEq_refl _ _ _))
    (matAdd_sub_cancel _ _ m m)

theorem geometric (T m i : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul (difference T m) (orbitSum T m i) m m m)
      (power T m i) m m) (identityMat m) m m := by
  ipra_binduct i using
    [subst_matEq,subst_matAdd,subst_matMul,subst_orbitSum,subst_difference,subst_power,subst_identityMat]
  · ipra_rw [orbit_zero,power_zero] using [subst_matEq,subst_matAdd,subst_matMul]
    exact matEq_trans (matAdd_congr_matEq (matMul_zero_right _ _ _ _) (matEq_refl _ _ _))
      (matAdd_zero_left _ _ _)
  · ipra_step [ih]
    exact geometric_step _ _ _ ih

theorem cancel_summand (A B m k : PTm n)
    (e : Γ ⊢[PRAAx] matEq (matAdd A B m k) B m k) :
    Γ ⊢[PRAAx] matEq A (zeroMat m k) m k := by
  refine matEq_trans (matEq_symm (matAdd_zero_right A m k)) ?_
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm (matAdd_neg_cancel B m k))) ?_
  exact matEq_trans (matEq_symm (matAdd_assoc _ _ _ m k))
    (matEq_trans (matAdd_congr_matEq e (matEq_refl _ _ _)) (matAdd_neg_cancel _ m k))

theorem annihilate (T m i : PTm n)
    (period : Γ ⊢[PRAAx] matEq (power T m i) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (orbitSum T m i) (difference T m) m m m) (zeroMat m m) m m := by
  have e : Γ ⊢[PRAAx] commutes T T m := matEq_refl _ _ _
  refine matEq_trans (commute_difference (flip (commute_sum i e))) ?_
  exact cancel_summand _ _ m m (matEq_trans (geometric T m i) (matEq_symm period))

theorem image_killed (T m i X k : PTm n)
    (period : Γ ⊢[PRAAx] matEq (power T m i) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul (orbitSum T m i) (matMul (difference T m) X m m k) m m k)
      (zeroMat m k) m k :=
  matEq_trans (matEq_symm (matMul_assoc _ _ _ m m m k))
    (matEq_trans (matMul_congr_left X m m k (annihilate T m i period)) (matMul_zero_left m m k X))

#print axioms geometric
#print axioms image_killed

end LeanProofs.IPRA.Analysis.RationalCyclicAction
