import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerDivision

/-! # Transport a scaled product using the action at its first factor -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalDivision (rationalEq_refl)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_congr_matEq scaleMat_comm)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E F W V d h m X Y Z A B C a : PTm n}

theorem divide_product (hm : Γ ⊢[PRAAx] le one m) (l : Γ ⊢[PRAAx] intertwines E F W d h m X)
    (hx : Γ ⊢[PRAAx] matEq (matMul W X d h one) (scaleMat (natCode m) A d one) d one)
    (hy : Γ ⊢[PRAAx] matEq (matMul W Y d h one) (scaleMat (natCode m) B d one) d one)
    (hz : Γ ⊢[PRAAx] matEq (matMul W Z d h one) (scaleMat (natCode m) C d one) d one)
    (prod : Γ ⊢[PRAAx] matEq (algMul F h X Y) (scaleMat a Z h one) h one) :
    Γ ⊢[PRAAx] matEq (algMul E d A B) (scaleMat a C d one) d one := by
  let R := regRep E d A
  let T := regRep F h X
  have link := divide_action hm l hx
  apply cancel_scale hm
  exact ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_left (natCode m) R B d d one),
    matMul_congr_right R d d one (matEq_symm hy),matEq_symm (matMul_assoc R W Y d d h one),
    matMul_congr_left Y d h one link,matMul_assoc W T Y d h h one,
    matMul_congr_right W d h one prod,scaleMat_mul_left a W Z d h one,
    scaleMat_congr_matEq (rationalEq_refl _) hz,scaleMat_comm a (natCode m) C d one]

#print axioms divide_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
