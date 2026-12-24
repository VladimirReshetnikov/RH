import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassPresentationKernel

/-! # Presenting a paired kernel at its own index

The order has a presentation at the kernel index w. The paired
restriction preserves precision w, and the kernel contains w times
the unit, so the identity homothety restores the modulus w. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (latticeMem)
open RationalIntegralAdjugate (weight)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {E e d D T S R m H I J L : PTm 1}

theorem paired_presentation (ord : orderData E e d D ∈ theory M x)
    (pair : kernelPair E e d T S R m H I J L ∈ theory M x) :
    let A := idealKernel E (identityMat d) d T m
    let w := weight A d
    latticeMem A d (scaleMat (natCode w) e d one) ∈ theory M x ∧
      ∃ X Y, IdealPresentation M x E e d A w w X Y := by
  have o := ipra_fact [ord] => order_ideal ord
  have a := ipra_fact [ord,o,pair] =>
    kernel_full ord o pair.andE₁ pair.andE₂.andE₂.andE₂.andE₁
  have hw := ipra_fact [a] => a.andE₂.andE₁
  have mem := ipra_fact [ord,a] => ideal_denominator ord a (dvd_refl _)
  obtain ⟨_,_,h⟩ := (order_presentation ord hw).kernel ord o pair hw
  exact ⟨mem,h.transfer ord a a hw mem (ipra_fact [ord,a] => equivalent_refl ord a)⟩

#print axioms paired_presentation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
