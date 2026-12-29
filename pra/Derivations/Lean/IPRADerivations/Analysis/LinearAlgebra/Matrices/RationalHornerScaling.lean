import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity
import IPRADerivations.Foundations.BoundedInduction

/-! # Scaling the coefficients of a matrix polynomial

Multiplying all coefficients by the same rational scales every
partial Horner value by that rational. The scale may be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open RationalArithmetic (multiply)
open RationalBlockTriangular (matAdd_congr_matEq subst_matAdd)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (scaleMat_add)
open RationalMatrixScaling (scaleMat subst_scaleMat scalarMat subst_scalarMat
  scaleMat_eq_mul_left scaleMat_scaleMat scaleMat_congr_matEq scaleMat_mul_right)
open RationalSumLinearity (scaledBody scaled_term)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i d : PTm n}

theorem scaleMat_scalarMat (c t m : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat c (scalarMat t m) m m) (scalarMat (multiply c t) m) m m := by
  have e (s : PTm n) : Γ ⊢[PRAAx] matEq (scaleMat s (identityMat m) m m) (scalarMat s m) m m :=
    matEq_trans (scaleMat_eq_mul_left s (identityMat m) m m) (matMul_id_right _ _ _)
  exact ipra_chain matEq_trans with matEq_symm [← scaleMat_congr_matEq (rationalEq_refl c) (e t),
    scaleMat_scaleMat c t (identityMat m) m m,e (multiply c t)]

theorem scalarHorner_scaled (F : PTm 2) (A m y c : PTm n) (hi : Γ ⊢[PRAAx] le i (succ d)) :
    Γ ⊢[PRAAx] matEq (scalarHorner (scaledBody F) A m d (pairT c y) i)
      (scaleMat c (scalarHorner F A m d y i) m m) m m := by
  ipra_binduct_upto i using [subst_matEq,subst_scaleMat,subst_scalarHorner,subst_pairT]
  · ipra_mat_expr [scalarHorner_zero (scaledBody F) A m d (pairT c y),scalarHorner_zero F A m d y]
  ipra_step [ih,hj] with [hi] using [subst_matEq,subst_scaleMat,subst_scalarHorner,subst_pairT]
  ipra_scope j sh Δ shifting [A,m,y,c]
  have hjd := Order.le_of_lt_succ (lt_of_lt_of_le hj hi)
  have coeff : Δ ⊢[PRAAx] inst2 (scaledBody F) j (pairT c' y') ≐ multiply c' (inst2 F j y') :=
    scaled_term F j c' y'
  ipra_rw [scalarHorner_succ (scaledBody F) A' m' (pairT c' y') hjd,
    scalarHorner_succ F A' m' y' hjd,coeff] using [subst_matEq,subst_scaleMat,subst_matAdd,subst_scalarMat]
  refine matEq_trans (matAdd_congr_matEq ?_ ?_) (matEq_symm (scaleMat_add _ _ _ _ _))
  · exact matEq_symm (scaleMat_scalarMat _ _ _)
  exact matEq_trans (matMul_congr_left A' m' m' m' ih) (scaleMat_mul_right _ _ _ _ _ _)

#print axioms scaleMat_scalarMat
#print axioms scalarHorner_scaled

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
