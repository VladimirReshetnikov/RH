import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelLink

/-! # Prescribing one endpoint of a multiplication congruence

Given SX = mY, multiply both columns by P. If we know a factorization
XP = Z or YP = W, we can use that particular integral column in the
result, regardless of its encoding. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matMul_congr_right)
open RationalDivision (rationalEq_refl)
open RationalMatrixScaling (scaleMat_congr_matEq)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d S m X Y P Z W : PTm n}

theorem link_first (c : Γ ⊢[PRAAx] isCommRatAlg E e d) (base : Γ ⊢[PRAAx] integerBasis E d)
    (h : Γ ⊢[PRAAx] kernelLink E d S m X Y) (ip : Γ ⊢[PRAAx] integerRect P d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (eq : Γ ⊢[PRAAx] matEq (algMul E d X P) Z d one) :
    Γ ⊢[PRAAx] kernelLink E d S m Z (algMul E d Y P) := by
  have k := link_mul c base h ip
  exact ipra_and [iz,k.andE₂.andE₁,matEq_trans
    (matMul_congr_right (regRep E d S) d d one (matEq_symm eq)) k.andE₂.andE₂]

theorem link_second (c : Γ ⊢[PRAAx] isCommRatAlg E e d) (base : Γ ⊢[PRAAx] integerBasis E d)
    (h : Γ ⊢[PRAAx] kernelLink E d S m X Y) (ip : Γ ⊢[PRAAx] integerRect P d one)
    (iw : Γ ⊢[PRAAx] integerRect W d one) (eq : Γ ⊢[PRAAx] matEq (algMul E d Y P) W d one) :
    Γ ⊢[PRAAx] kernelLink E d S m (algMul E d X P) W := by
  have k := link_mul c base h ip
  exact ipra_and [k.andE₁,iw,matEq_trans k.andE₂.andE₂
    (scaleMat_congr_matEq (rationalEq_refl (natCode m)) eq)]

#print axioms link_first
#print axioms link_second

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
