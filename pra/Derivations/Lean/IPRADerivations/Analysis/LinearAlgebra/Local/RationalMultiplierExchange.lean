import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMultiplierScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalFactorTransfer

/-! # Transporting a scaled relation through a common multiplier

If UX = bY and UZ = bW then the relations TX = mZ and TY = mW
agree after multiplication by U and b respectively. Cancel the
factor on the desired side. No positivity assumption on m is needed. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalDivision (rationalEq_refl)
open RationalKernelProduct (cancel_left)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm matMul_congr_right)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_congr_matEq scaleMat_comm)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg regRep algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d U T X Y Z W b m : PTm n}

private theorem swap_scale (m : PTm n)
    (k : Γ ⊢[PRAAx] matEq (algMul E d U Z) (scaleMat (natCode b) W d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d U (scaleMat (natCode m) Z d one))
      (scaleMat (natCode b) (scaleMat (natCode m) W d one) d one) d one :=
  ipra_chain matEq_trans [scaleMat_mul_left (natCode m) (regRep E d U) Z d d one,
    scaleMat_congr_matEq (rationalEq_refl _) k, scaleMat_comm (natCode m) (natCode b) W d one]

theorem exchange (comm : Γ ⊢[PRAAx] isCommRatAlg E e d) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] matEq (algMul E d U X) (scaleMat (natCode b) Y d one) d one)
    (k : Γ ⊢[PRAAx] matEq (algMul E d U Z) (scaleMat (natCode b) W d one) d one)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d T X) (scaleMat (natCode m) Z d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d T Y) (scaleMat (natCode m) W d one) d one := by
  apply cancel_scale hb
  exact ipra_chain matEq_trans [matEq_symm (scale_product T comm h),
    matMul_congr_right (regRep E d U) d d one eq, swap_scale m k]

theorem exchange_reflect (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (nu : Γ ⊢[PRAAx] le one (norm E d U))
    (h : Γ ⊢[PRAAx] matEq (algMul E d U X) (scaleMat (natCode b) Y d one) d one)
    (k : Γ ⊢[PRAAx] matEq (algMul E d U Z) (scaleMat (natCode b) W d one) d one)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d T Y) (scaleMat (natCode m) W d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d T X) (scaleMat (natCode m) Z d one) d one := by
  apply cancel_left nu
  exact ipra_chain matEq_trans [scale_product T comm h,
    scaleMat_congr_matEq (rationalEq_refl (natCode b)) eq, matEq_symm (swap_scale m k)]

#print axioms exchange
#print axioms exchange_reflect

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
