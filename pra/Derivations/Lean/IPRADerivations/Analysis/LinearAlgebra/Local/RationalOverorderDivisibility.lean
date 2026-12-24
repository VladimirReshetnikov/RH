import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeChainScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelTest

/-! # Reflecting divisibility in a full lattice basis

If GT = mY and Y belongs to the lattice of G, the integral
coordinates of Y in that basis give the quotient of T by m. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBorderScale (border)
open RationalCosetCode (latticeMem product_of_code_zero cancel_chain_scale)
open RationalDivision (rationalEq_refl)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matEq_trans matMul)
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D G m T Y : PTm n}

theorem over_divisible (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hm : Γ ⊢[PRAAx] le one m) (it : Γ ⊢[PRAAx] integerRect T d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (my : Γ ⊢[PRAAx] latticeMem G d Y)
    (eq : Γ ⊢[PRAAx] matEq (matMul G T d d one) (scaleMat (natCode m) Y d one) d one) :
    Γ ⊢[PRAAx] latticeMem (border m d) d T := by
  have f := product_of_code_zero ig pg iy my
  have a := order_ideal ord
  refine member_of_scale a.andE₁ a.andE₂.andE₁ hm ord.andE₂.andE₂.andE₂.andE₂
    it f.andE₁ (order_member ord f.andE₁) ?_
  exact cancel_chain_scale pg (matEq_trans eq
    (scaleMat_congr_matEq (rationalEq_refl (natCode m)) f.andE₂))

#print axioms over_divisible

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
