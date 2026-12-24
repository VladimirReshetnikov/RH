import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPermutation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationPair

/-! # Inverses of active ideal classes

Applying the complementary kernel to the principal class gives an
active address that multiplication by the original class sends back. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalMatrixAlgebra (identityMat)

variable {M : PRAModel} {x : M.V} {E e d D k i : PTm 1}

theorem ClassPresentations.inverse (c : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x) (hi : (classBit E e d D i ≐ one) ∈ theory M x) :
    ∃ j, (classBit E e d D j ≐ one) ∈ theory M x ∧
      (classTimes E e d D k i j ≐ classIndex E e d D (identityMat d)) ∈ theory M x := by
  obtain ⟨_,_,r⟩ := (c.read hi).residue
  have pair := ipra_fact [ord,hk := c.modulus.positive,r] =>
    kernelPair_swap ord.andE₁.andE₁ (presentation_pair ord hk r)
  have unit := ipra_fact [ord] => (class_list ord (order_ideal ord)).andE₂.andE₁
  have step := ipra_fact [ord,pair,unit] => (kernel_permutation ord pair unit).andE₂
  obtain ⟨hj,eq⟩ := mem_and_iff.mp step
  exact ⟨_,hj,eq⟩

#print axioms ClassPresentations.inverse

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
