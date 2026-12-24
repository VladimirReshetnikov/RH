import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealKernelTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClosure
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMultiplierScale

/-! # Multiplication preserves the kernel of an ideal congruence

If TX = mY with X and Y in the ideal, then T(UX) = m(UY)
with UX and UY still in the ideal for every integral U. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T m X U : PTm n}

theorem kernel_left (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m)
    (iu : Γ ⊢[PRAAx] integerRect U d one) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d X) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d (algMul E d U X) := by
  ipra_rcases kernel_image ord a it hm ix mx as ⟨hx,iy,hy,eq⟩
  have base := ord.andE₂.andE₁
  exact kernel_member ord a it hm (integer_product base iu ix) (ideal_left ord a iu ix hx)
    (integer_product base iu iy) (ideal_left ord a iu iy hy) (scale_product U ord.andE₁.andE₁ eq)

#print axioms kernel_left

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
