import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedDifference
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent

/-! # The coefficient at index zero and the complementary weighted sum -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open RationalBlockTriangular (matAdd_congr_matEq matAdd_zero_left matAdd_zero_right)
open RationalGaussianEmbedding (scalarOne scalarZero subst_scalarOne subst_scalarZero)
open RationalGreedySubspaceSelection (matSum_zero matSum_succ subst_matSum)
open RationalLocalInversion (scaleMat_one subst_scaleMat)
open RationalLocalTiltingDescent (matSub_sub_cancel)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open RationalNaturalScaling (scale_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m w y P : PTm n} {c U : PTm 2}

def delta : PTm 2 := condVal (isEq (var 0) zero) scalarOne scalarZero

theorem delta_at (i w : PTm n) :
    Γ ⊢[PRAAx] inst2 delta i w ≐ condVal (isEq i zero) scalarOne scalarZero := by
  ipra_eval [delta]

theorem delta_succ (i w : PTm n) : Γ ⊢[PRAAx] inst2 delta (succ i) w ≐ scalarZero :=
  (delta_at _ _).eqTrans (condVal_zero (isEq_of_ne (.impI (succ_ne_zero Prf.hyp0))))

theorem weighted_delta_succ (U : PTm 2) (i w y m : PTm n) :
    Γ ⊢[PRAAx] matEq (weighted delta U (succ i) w y m) (inst2 U zero y) m m := by
  unfold weighted
  ipra_binduct_upto i using [subst_matEq,subst_matSum,subst_data,subst_inst2]
  · refine matEq_trans (matSum_succ _ _ _ _) ?_
    refine matEq_trans (matAdd_congr_matEq (matSum_zero _ _ _) (matEq_refl _ _ _))
      (matEq_trans (matAdd_zero_left _ _ _) ?_)
    ipra_rw [weighted_at delta U _ _ _ _,delta_at _ _,condVal_one (isEq_self zero)]
      using [subst_matEq,subst_scaleMat]
    exact scaleMat_one _ _ _
  · ipra_step [ih,_hi] using [subst_matEq,subst_matSum,subst_data,subst_inst2]
    refine matEq_trans (matSum_succ _ _ _ _)
      (matEq_trans (matAdd_congr_matEq ih ?_) (matAdd_zero_right _ _ _))
    ipra_rw [weighted_at delta U _ _ _ _,delta_succ _ _] using [subst_matEq,subst_scaleMat]
    exact scale_zero _ _ _

theorem weighted_delta (U : PTm 2) (w y m : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] matEq (weighted delta U N w y m) (inst2 U zero y) m m := by
  ipra_rw [Common.pos_of_one_le hN] using [subst_matEq,subst_weighted]
  exact weighted_delta_succ U _ _ _ _

theorem weighted_complement (hN : Γ ⊢[PRAAx] le one N)
    (origin : Γ ⊢[PRAAx] matEq (inst2 U zero y) (identityMat m) m m)
    (h : Γ ⊢[PRAAx] matEq (matSub (identityMat m) P m m) (weighted c U N w y m) m m) :
    Γ ⊢[PRAAx] matEq P (weighted (difference delta c) U N w y m) m m := by
  refine matEq_symm (matEq_trans (weighted_difference _ _ _ _ _ _ _) ?_)
  exact matEq_trans (matSub_congr_matEq (matEq_trans (weighted_delta U w y m hN) origin)
    (matEq_symm h)) (matSub_sub_cancel _ _ _ _)

#print axioms weighted_delta
#print axioms weighted_complement

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
