import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPermutation

/-! # Choose either endpoint of a multiplication step

The class of the kernel in the target gives the source. Starting
from the source, apply the complementary operation instead. The
same homothety test certifies the resulting edge in either case. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D T S R m H I J L i j : PTm n}

theorem kernel_source (ord : Γ ⊢[PRAAx] orderData E e d D)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (hj : Γ ⊢[PRAAx] classBit E e d D j ≐ one) :
    let i := kernelAddress E e d D T m j
    let K := idealKernel E (classBasis d D j) d T m
    Γ ⊢[PRAAx] (classBit E e d D i ≐ one) ⋏
      (kernelAddress E e d D S m i ≐ j) ⋏
      (homothetyBit E e d D K (classBasis d D i) ≐ one) := by
  have h := kernel_address ord pair.andE₁ pair.andE₂.andE₂.andE₂.andE₁ hj
  exact ipra_and [h.andE₂.andE₁,(kernel_permutation ord pair hj).andE₂.andE₂,h.andE₂.andE₂]

theorem kernel_target (ord : Γ ⊢[PRAAx] orderData E e d D)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (hi : Γ ⊢[PRAAx] classBit E e d D i ≐ one) :
    let j := kernelAddress E e d D S m i
    let K := idealKernel E (classBasis d D j) d T m
    Γ ⊢[PRAAx] (classBit E e d D j ≐ one) ⋏
      (kernelAddress E e d D T m j ≐ i) ⋏
      (homothetyBit E e d D K (classBasis d D i) ≐ one) := by
  intro j K
  have h := (kernel_permutation ord (kernelPair_swap ord.andE₁.andE₁ pair) hi).andE₂
  refine .andI h.andE₁ (.andI h.andE₂ ?_)
  have k := kernel_full ord (class_entry ord h.andE₁).andE₂.andE₁ pair.andE₁ pair.andE₂.andE₂.andE₂.andE₁
  exact equivalent_of_classIndex ord k (class_entry ord hi).andE₂.andE₁
    (h.andE₂.eqTrans (classBit_spec hi).andE₂.eqSymm)

#print axioms kernel_source
#print axioms kernel_target

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
