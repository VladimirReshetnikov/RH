import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelAddress
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPairSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelClass

/-! # Complementary congruences permute the accepted class addresses

After each restriction the search may replace its result by a
different representative. The kernel class is insensitive to this
choice, so applying the paired test recovers the initial address. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D T S R m H I J L i j : PTm n}

theorem kernel_undo (ord : Γ ⊢[PRAAx] orderData E e d D)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (hj : Γ ⊢[PRAAx] classBit E e d D j ≐ one) :
    Γ ⊢[PRAAx] kernelAddress E e d D T m (kernelAddress E e d D S m j) ≐ j := by
  unfold kernelPair at pair
  ipra_rcases pair as ⟨it,is',ir,hm,eq,bez⟩
  have a := (class_entry ord hj).andE₂.andE₁
  exact ipra_chain [kernel_address_eq ord it hm is' hj, paired_class ord a it is' ir hm eq bez,
    (classBit_spec hj).andE₂]

theorem kernel_permutation (ord : Γ ⊢[PRAAx] orderData E e d D)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (hj : Γ ⊢[PRAAx] classBit E e d D j ≐ one) :
    let i := kernelAddress E e d D T m j
    Γ ⊢[PRAAx] lt i (classLimit d D) ⋏ (classBit E e d D i ≐ one) ⋏
      (kernelAddress E e d D S m i ≐ j) := by
  have h := kernel_address ord pair.andE₁ pair.andE₂.andE₂.andE₂.andE₁ hj
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (kernel_undo ord (kernelPair_swap ord.andE₁.andE₁ pair) hj))

theorem kernel_injective (ord : Γ ⊢[PRAAx] orderData E e d D)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (hi : Γ ⊢[PRAAx] classBit E e d D i ≐ one) (hj : Γ ⊢[PRAAx] classBit E e d D j ≐ one)
    (h : Γ ⊢[PRAAx] kernelAddress E e d D T m i ≐ kernelAddress E e d D T m j) :
    Γ ⊢[PRAAx] i ≐ j := by
  have step : Γ ⊢[PRAAx] kernelAddress E e d D S m (kernelAddress E e d D T m i) ≐ j := by
    ipra_rw [h] using [subst_kernelAddress]
    exact (kernel_permutation ord pair hj).andE₂.andE₂
  exact (kernel_permutation ord pair hi).andE₂.andE₂.eqSymm.eqTrans step

#print axioms kernel_undo
#print axioms kernel_permutation
#print axioms kernel_injective

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
