import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum
import IPRADerivations.Core.InductTactics

/-! # Linearity of a weighted matrix sum in the coefficients -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open RationalDivision (subtract subst_subtract)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq
  matAdd_zero_left matAdd_zero_right matAdd_neg_cancel)
open RationalDivision (rationalEq_of_eq rationalEq_recode rationalEq_trans add_subtract_cancel)
open RationalGreedySubspaceSelection (matSum_zero matSum_succ subst_matSum)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalNaturalScaling (scalar_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem add_pairs (A B C D m k : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd A B m k) (matAdd C D m k) m k)
      (matAdd (matAdd A C m k) (matAdd B D m k) m k) m k := by
  refine matEq_trans (matAdd_assoc _ _ _ _ _) (matEq_trans ?_ (matEq_symm (matAdd_assoc _ _ _ _ _)))
  refine matAdd_congr_matEq (matEq_refl _ _ _) ?_
  exact matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _))
    (matEq_trans (matAdd_congr_matEq (matAdd_comm _ _ _ _) (matEq_refl _ _ _))
      (matAdd_assoc _ _ _ _ _))

theorem sub_of_sum {A B C m k : PTm n} (h : Γ ⊢[PRAAx] matEq (matAdd A B m k) C m k) :
    Γ ⊢[PRAAx] matEq A (matSub C B m k) m k := by
  refine matEq_symm (matEq_trans (matAdd_congr_matEq (matEq_symm h) (matEq_refl _ _ _)) ?_)
  exact matEq_trans (matAdd_assoc _ _ _ _ _)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_neg_cancel _ _ _))
      (matAdd_zero_right _ _ _))

def difference (c e : PTm 2) : PTm 2 := subtract c e

theorem difference_at (c e : PTm 2) (i w : PTm n) :
    Γ ⊢[PRAAx] inst2 (difference c e) i w ≐ subtract (inst2 c i w) (inst2 e i w) := by
  simp only [inst2,difference,subst_subtract]
  exact .eqRefl _

theorem weighted_difference_add (c e U : PTm 2) (N w y m : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (weighted (difference c e) U N w y m)
      (weighted e U N w y m) m m) (weighted c U N w y m) m m := by
  unfold weighted
  ipra_binduct_upto N using [subst_matEq,subst_matAdd,subst_matSum,subst_data]
  · exact matEq_trans (matAdd_congr_matEq (matSum_zero _ _ _) (matSum_zero _ _ _))
      (matEq_trans (matAdd_zero_left _ _ _) (matEq_symm (matSum_zero _ _ _)))
  · ipra_step [ih,_hi] using [subst_matEq,subst_matAdd,subst_matSum,subst_data]
    refine matEq_trans (matAdd_congr_matEq (matSum_succ _ _ _ _) (matSum_succ _ _ _ _))
      (matEq_trans (add_pairs _ _ _ _ _ _) (matEq_trans ?_ (matEq_symm (matSum_succ _ _ _ _))))
    refine matAdd_congr_matEq ih ?_
    ipra_rw [weighted_at (difference c e) U _ _ _ _,weighted_at e U _ _ _ _,weighted_at c U _ _ _ _,
      difference_at c e _ _] using [subst_matEq,subst_matAdd,RationalLocalInversion.subst_scaleMat]
    exact matEq_trans (scalar_add _ _ _ _ _) (scaleMat_congr_matEq
      (rationalEq_trans (rationalEq_of_eq (add_subtract_cancel _ _)) (rationalEq_recode _))
      (matEq_refl _ _ _))

theorem weighted_difference (c e U : PTm 2) (N w y m : PTm n) :
    Γ ⊢[PRAAx] matEq (weighted (difference c e) U N w y m)
      (matSub (weighted c U N w y m) (weighted e U N w y m) m m) m m :=
  sub_of_sum (weighted_difference_add c e U N w y m)

#print axioms add_pairs
#print axioms weighted_difference

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
