import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerMatrix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing

/-! # Cancel a common denominator in a rectangular action -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep regRep_congr_matEq regRep_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E F W V d h m X Y Z A B C a : PTm n}

theorem divide_action (hm : Γ ⊢[PRAAx] le one m) (l : Γ ⊢[PRAAx] intertwines E F W d h m X)
    (hx : Γ ⊢[PRAAx] matEq (matMul W X d h one) (scaleMat (natCode m) A d one) d one) :
    Γ ⊢[PRAAx] matEq (matMul (regRep E d A) W d d h) (matMul W (regRep F h X) d h h) d h := by
  have reg := matEq_trans (regRep_congr_matEq (E := E) hx) (regRep_scale (natCode m) E d A)
  apply cancel_scale hm
  exact ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_right (natCode m) (regRep E d A) W d d h),
    matMul_congr_left W d d h (matEq_symm reg),l]

theorem divide_action_matrix (hm : Γ ⊢[PRAAx] le one m) (l : Γ ⊢[PRAAx] intertwines E F W d h m X)
    (eq : Γ ⊢[PRAAx] matEq W (scaleMat (natCode m) V d h) d h) :
    Γ ⊢[PRAAx] matEq (matMul (regRep E d (matMul V X d h one)) V d d h)
      (matMul V (regRep F h X) d h h) d h := by
  have hx := matEq_trans (matMul_congr_left X d h one eq)
    (scaleMat_mul_right (natCode m) V X d h one)
  let R := regRep E d (matMul V X d h one)
  apply cancel_scale hm
  exact ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_left (natCode m) R V d d h),
    matMul_congr_right R d d h (matEq_symm eq),divide_action hm l hx,
    matMul_congr_left (regRep F h X) d h h eq,
    scaleMat_mul_right (natCode m) V (regRep F h X) d h h]

theorem divide_action_unit (eq : Γ ⊢[PRAAx] matEq W (scaleMat (natCode m) V d h) d h)
    (hm : Γ ⊢[PRAAx] le one m) (hx : Γ ⊢[PRAAx] matEq (matMul W X d h one) (scaleMat (natCode m) A d one) d one) :
    Γ ⊢[PRAAx] matEq (matMul V X d h one) A d one := by
  apply cancel_scale hm
  exact ipra_chain matEq_trans [matEq_symm (scaleMat_mul_right (natCode m) V X d h one),
    matMul_congr_left X d h one (matEq_symm eq),hx]

#print axioms divide_action
#print axioms divide_action_matrix
#print axioms divide_action_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
