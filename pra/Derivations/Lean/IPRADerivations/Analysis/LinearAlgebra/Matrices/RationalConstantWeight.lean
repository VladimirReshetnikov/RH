import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum

/-! # Pulling a constant rational weight out of a matrix sum

Weights need only agree as rationals. Their codes may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (matAdd_congr_matEq matMul_zero_right)
open RationalDivision (rationalEq_refl)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ)
open RationalLocalExceptional (scaleMat_add)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_eq_mul_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm 2} {N w a i : PTm n}

def constantWeights (c : PTm 2) (N w a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ rationalEq (inst2 c (var 0) (Syn.shift w)) (Syn.shift a))

ipra_subst constantWeights [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_inst2]

theorem constantWeights_at (h : Γ ⊢[PRAAx] constantWeights c N w a) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (inst2 c i w) a := by
  ipra_elim h at i with [hi] using [constantWeights,subst_rationalEq,subst_inst2]

theorem weighted_constant (F : PTm 2) (x m : PTm n) (h : Γ ⊢[PRAAx] constantWeights c N w a) :
    Γ ⊢[PRAAx] matEq (weighted c F N w x m) (scaleMat a (matSum F N x m) m m) m m := by
  ipra_binduct_upto N using [subst_matEq,subst_weighted,subst_scaleMat,subst_matSum]
  · refine matEq_trans (matSum_zero _ _ _) (matEq_symm ?_)
    exact ipra_chain matEq_trans [scaleMat_congr_matEq (rationalEq_refl _) (matSum_zero _ _ _),
      scaleMat_eq_mul_left _ _ _ _, matMul_zero_right _ _ _ _]
  · ipra_step [ih,hi] with [h] using [subst_matEq,subst_weighted,subst_scaleMat,subst_matSum,
      subst_constantWeights]
    refine matEq_trans (matSum_succ _ _ _ _) (matEq_symm ?_)
    refine matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (matSum_succ _ _ _ _)) ?_
    refine matEq_trans (scaleMat_add _ _ _ _ _) (matAdd_congr_matEq (matEq_symm ih) (matEq_symm ?_))
    exact matEq_trans (matEq_of_eq (weighted_at c F _ _ _ _))
      (scaleMat_congr_matEq (constantWeights_at h hi) (matEq_refl _ _ _))

#print axioms constantWeights_at
#print axioms weighted_constant

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
