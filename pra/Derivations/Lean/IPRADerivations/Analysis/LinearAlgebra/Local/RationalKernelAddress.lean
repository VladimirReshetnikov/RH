import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelDegree
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClassList

/-! # The class address induced by a multiplication congruence

At a target address j, take the kernel in the represented ideal.
The canonical address of that kernel is the source block of the
row map. It is again an accepted address. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D T S R m H I J L i j : PTm n}

def kernelAddress (E e d D T m j : PTm n) :=
  classIndex E e d D (idealKernel E (classBasis d D j) d T m)

ipra_subst kernelAddress {k} [subst_classIndex,subst_idealKernel,subst_classBasis]

theorem kernel_address (ord : Γ ⊢[PRAAx] orderData E e d D)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (hj : Γ ⊢[PRAAx] classBit E e d D j ≐ one) :
    let i := kernelAddress E e d D T m j
    let K := idealKernel E (classBasis d D j) d T m
    Γ ⊢[PRAAx] lt i (classLimit d D) ⋏ (classBit E e d D i ≐ one) ⋏
      (homothetyBit E e d D K (classBasis d D i) ≐ one) :=
  class_list ord (kernel_full ord (class_entry ord hj).andE₂.andE₁ it hm)

theorem kernel_address_eq (ord : Γ ⊢[PRAAx] orderData E e d D)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (is' : Γ ⊢[PRAAx] integerRect S d one)
    (hj : Γ ⊢[PRAAx] classBit E e d D j ≐ one) :
    let K := idealKernel E (classBasis d D j) d S m
    let i := kernelAddress E e d D S m j
    Γ ⊢[PRAAx] kernelAddress E e d D T m i ≐ classIndex E e d D (idealKernel E K d T m) := by
  have k := kernel_full ord (class_entry ord hj).andE₂.andE₁ is' hm
  have h := (classIndex_spec ord k).andE₂
  exact (kernel_class ord (fullIdeal_of_entry h.andE₁) k it hm (classIndex_fixed ord k)).andE₁

#print axioms subst_kernelAddress
#print axioms kernel_address
#print axioms kernel_address_eq

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
