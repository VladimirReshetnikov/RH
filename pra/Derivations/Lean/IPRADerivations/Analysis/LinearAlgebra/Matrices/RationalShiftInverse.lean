import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # A right inverse from a shifted idempotent

If RS = I + cM and M² = M, then RS acts by 1 + c on the image of M.
Multiplying S on the right by I − (c/(1 + c))M gives a right inverse
of R whenever 1 + c is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalArithmetic (add)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalDivision (divide subst_divide multiply_divide_cancel positive positive_nonzero
  rationalEq_of_eq rationalEq_recode rationalEq_refl rationalEq_trans)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_one scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_scaleMat)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_right matSub_eq_of_add)
open RationalNaturalScaling (scalar_add)
open RationalOrderLaws (positive_nonneg positive_of_le_pos rationalLE_of_add_nonneg)
open RationalPrimeValuation (nonzero)
open RationalRepresentationOrder (scalar_one_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R S c M d : PTm n}

def shiftInverse (S c M d : PTm n) :=
  matMul S (matSub (identityMat d) (scaleMat (divide c (add scalarOne c)) M d d) d d) d d d

ipra_subst shiftInverse [subst_matMul, subst_matSub, subst_identityMat, subst_scaleMat,
  subst_divide, RationalArithmetic.subst_add, subst_scalarOne]

theorem shift_inverse_of_nonzero (nz : Γ ⊢[PRAAx] nonzero (add scalarOne c))
    (hM : Γ ⊢[PRAAx] idempotent M d)
    (rs : Γ ⊢[PRAAx] matEq (matMul R S d d d)
      (matAdd (identityMat d) (scaleMat c M d d) d d) d d) :
    Γ ⊢[PRAAx] matEq (matMul R (shiftInverse S c M d) d d d) (identityMat d) d d := by
  let K := matAdd (identityMat d) (scaleMat c M d d) d d
  let t := add scalarOne c
  let q := divide c t
  have image : Γ ⊢[PRAAx] matEq (matMul K M d d d) (scaleMat t M d d) d d := by
    refine matEq_trans ?_ (matEq_trans (matAdd_congr_matEq (matEq_symm (scaleMat_one M d d))
      (matEq_refl (scaleMat c M d d) d d)) (scalar_add scalarOne c M d d))
    dsimp only [K]
    unfold idempotent at hM
    ipra_mat_expr [hM]
  have cancel := rationalEq_trans (rationalEq_of_eq (multiply_divide_cancel c t nz)) (rationalEq_recode c)
  unfold shiftInverse
  refine matEq_trans (matMul_replace_left _ d rs) (matEq_trans (matMul_sub_right _ _ _ _ _ _) ?_)
  refine matSub_eq_of_add (matMul_id_right K d d) ?_
  exact ipra_chain matEq_trans [scaleMat_mul_left q K M d d d,
    scaleMat_congr_matEq (rationalEq_refl q) image, scaleMat_scaleMat q t M d d,
    scaleMat_congr_matEq cancel (matEq_refl M d d)]

theorem shift_inverse (hc : Γ ⊢[PRAAx] positive c) (hM : Γ ⊢[PRAAx] idempotent M d)
    (rs : Γ ⊢[PRAAx] matEq (matMul R S d d d)
      (matAdd (identityMat d) (scaleMat c M d d) d d) d d) :
    Γ ⊢[PRAAx] matEq (matMul R (shiftInverse S c M d) d d d) (identityMat d) d d :=
  shift_inverse_of_nonzero (positive_nonzero (positive_of_le_pos scalar_one_positive
    (rationalLE_of_add_nonneg (positive_nonneg hc) (rationalEq_refl _)))) hM rs

#print axioms shift_inverse_of_nonzero
#print axioms shift_inverse

end LeanProofs.IPRA.Analysis.RationalCyclicAction
