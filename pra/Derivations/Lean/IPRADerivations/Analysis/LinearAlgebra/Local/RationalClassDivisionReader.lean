import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPermutation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationPair

/-! # Computing division by an active class

Multiplication applies the kernel for the second presentation column.
Applying its complementary kernel gives the quotient directly. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)

/-- Solve a · u = b for u. -/
def classDivide {n : ℕ} (E e d D k a b : PTm n) :=
  kernelAddress E e d D (presentationX E e d (classBasis d D a) k) k b

ipra_subst classDivide [subst_kernelAddress,subst_presentationX,subst_classBasis]

variable {M : PRAModel} {x : M.V} {E e d D k a b : PTm 1}

theorem ClassPresentations.divide_spec (c : ClassPresentations M x E e d D k)
    (ord : orderData E e d D ∈ theory M x)
    (ha : (classBit E e d D a ≐ one) ∈ theory M x)
    (hb : (classBit E e d D b ≐ one) ∈ theory M x) :
    let u := classDivide E e d D k a b
    (classBit E e d D u ≐ one) ∈ theory M x ∧
      (classTimes E e d D k a u ≐ b) ∈ theory M x := by
  obtain ⟨_,_,r⟩ := (c.read ha).residue
  have pair := ipra_fact [ord,hk := c.modulus.positive,r] =>
    kernelPair_swap ord.andE₁.andE₁ (presentation_pair ord hk r)
  have step := ipra_fact [ord,pair,hb] => (kernel_permutation ord pair hb).andE₂
  exact mem_and_iff.mp step

#print axioms subst_classDivide
#print axioms ClassPresentations.divide_spec

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
