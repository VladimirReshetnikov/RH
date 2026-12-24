import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelVolume
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelDegree

/-! # Product of the indices of complementary kernels

The second index is taken in the first kernel. Cancelling the original
volume gives an identity independent of the chosen full ideal. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T S R m H I J L : PTm n}

theorem kernel_volume (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] weight A d * kernelDegree E A d T m ≐ weight (idealKernel E A d T m) d :=
  (subideal_index (kernel_full ord a it hm) a (kernel_data ord a it hm).andE₂.andE₂).andE₂

theorem paired_degrees (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L) :
    Γ ⊢[PRAAx] kernelDegree E A d T m * kernelDegree E (idealKernel E A d T m) d S m ≐ pw m d := by
  have it := pair.andE₁
  have hm := pair.andE₂.andE₂.andE₂.andE₁
  have k := kernel_full ord a it hm
  apply Common.mul_cancel_eq (Common.pos_of_one_le a.andE₂.andE₁)
  exact ipra_chain [← mul_assoc _ _ _,congrMul (kernel_volume ord a it hm) (.eqRefl _),
    kernel_volume ord k pair.andE₂.andE₁ hm,paired_volume ord a (kernelPair_swap ord.andE₁.andE₁ pair)]

#print axioms kernel_volume
#print axioms paired_degrees

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
