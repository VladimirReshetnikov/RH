import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelDifference

/-! # Spanning both halves of a real decomposition

If A squares to minus the identity and anticommutes with C, then
A(I+C)A = C−I. A factorization of I+C through J therefore gives
a factorization of 2I through the joined columns J and AJ. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (matAdd matNeg matMul_hcat_vcat matAdd_comm matAdd_congr_matEq
  matNeg_congr_matEq matAdd_neg_cancel)
open RationalBorderScale (border)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open RationalMetricPairing (matSub_common_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C J R h f : PTm n}

theorem real_conjugate
    (sq : Γ ⊢[PRAAx] matEq (matMul A A h h h) (matNeg (identityMat h) h h) h h)
    (swap : Γ ⊢[PRAAx] matEq (matMul C A h h h) (matNeg (matMul A C h h h) h h) h h) :
    Γ ⊢[PRAAx] matEq (matMul A (matMul (matAdd (identityMat h) C h h) A h h h) h h h)
      (matSub C (identityMat h) h h) h h := by
  let I := identityMat h
  have neg := matEq_trans (matEq_symm (matMul_assoc A A C h h h h))
    (matEq_trans (matMul_congr_left C h h h sq) (matEq_trans (matMul_neg_left I C h h h)
      (matNeg_congr_matEq (matMul_id_left C h h))))
  have aca := matEq_trans (matMul_congr_right A h h h swap)
    (matEq_trans (matMul_neg_right _ _ h h h) (matEq_trans (matNeg_congr_matEq neg)
      (matEq_symm (matEq_eq_matNeg_of_matAdd_zero (matAdd_neg_cancel C h h)))))
  have sum := matEq_trans (matMul_add_left (Γ := Γ) I C A h h h)
    (matAdd_congr_matEq (matMul_id_left A h h) (matEq_refl _ h h))
  exact matEq_trans (matMul_congr_right A h h h sum) (matEq_trans (matMul_add_right A _ _ h h h)
    (matEq_trans (matAdd_congr_matEq sq aca) (matAdd_comm _ _ h h)))

theorem real_span
    (sq : Γ ⊢[PRAAx] matEq (matMul A A h h h) (matNeg (identityMat h) h h) h h)
    (swap : Γ ⊢[PRAAx] matEq (matMul C A h h h) (matNeg (matMul A C h h h) h h) h h)
    (span : Γ ⊢[PRAAx] matEq (matMul J R h f h) (matAdd (identityMat h) C h h) h h) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat J (matMul A J h h f) h f f)
      (vcatMat R (matNeg (matMul R A f h h) f h) f f h) h (f+f) h) (border two h) h h := by
  let I := identityMat h
  have mid := matEq_trans (matEq_symm (matMul_assoc J R A h f h h)) (matMul_congr_left A h h h span)
  have corr := matEq_trans (matMul_assoc A J _ h h f h)
    (matEq_trans (matMul_congr_right A h h h mid) (real_conjugate sq swap))
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ h f f h) ?_
  refine matEq_trans (matAdd_congr_matEq span (matMul_neg_right _ _ h f h)) ?_
  refine matEq_trans (matSub_congr_matEq (matAdd_comm I C h h) corr) ?_
  refine matEq_trans (matSub_common_left C I (matNeg I h h) h h) ?_
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ h h)
    (matEq_symm (matEq_eq_matNeg_of_matAdd_zero (matAdd_neg_cancel I h h))))
    (matEq_symm (double_matrix I h h))

#print axioms real_conjugate
#print axioms real_span

end LeanProofs.IPRA.Analysis.RationalCoupled
