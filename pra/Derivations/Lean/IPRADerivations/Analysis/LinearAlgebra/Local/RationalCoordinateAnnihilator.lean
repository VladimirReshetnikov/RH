import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealKernelTest

/-! # From a null vector in ideal coordinates to a multiplication congruence

If multiplication by X has columns AB in the ambient basis and BZ = pY,
then ZX = p(AY). The quotient belongs to A even when p divides its index. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem code_zero_of_product)
open RationalCoupled (algMul_comm)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A X Z p Y : PTm n}

theorem coordinate_annihilator (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem A d X) (hp : Γ ⊢[PRAAx] le one p)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq (matMul (idealCoordinates E A d X) Z d d one)
      (scaleMat (natCode p) Y d one) d one) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d Z p) d X := by
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have f := fullIdeal_factor ord a ix mx
  have i := integer_mul a.andE₁ iy
  have m := code_zero_of_product a.andE₁ a.andE₂.andE₁ hd i iy (matEq_refl _ _ _)
  refine kernel_member ord a iz hp ix mx i m ?_
  exact ipra_chain matEq_trans [algMul_comm ord.andE₁.andE₁ Z X,
    matEq_symm (matMul_replace_left Z one f.andE₂),
    matMul_congr_right A d d one eq,
    scaleMat_mul_left (natCode p) A Y d d one]

#print axioms coordinate_annihilator

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
