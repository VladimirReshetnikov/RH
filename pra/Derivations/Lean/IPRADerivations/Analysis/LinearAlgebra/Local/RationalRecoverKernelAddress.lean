import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassHomomorphism
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPermutation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationPair

/-! # Recovering a class address from a kernel and its reference

At a fixed reference address the first column of its presentation
defines a kernel permutation. Equality of the resulting classes
recovers the input address even when the references have different
codes representing the same address. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def referenceKernel (p : OrderProgram) (k i j : PTm 1) :=
  idealKernel p.E (classBasis p.d p.D i) p.d
    (presentationX p.E p.e p.d (classBasis p.d p.D j) k) k

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {k i i' j j' : PTm 1}

theorem ClassPresentations.reference_full (c : ClassPresentations M x p.E p.e p.d p.D k)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hi : p.Active M x i) (hj : p.Active M x j) :
    fullIdeal p.E (referenceKernel p k i j) p.d ∈ theory M x := by
  ipra_derive [ord,hi,ix := (c.read hj).integral.1,hk := c.modulus.positive]
  exact kernel_full ord (class_entry ord hi).andE₂.andE₁ ix hk

theorem ClassPresentations.reference_injective (c : ClassPresentations M x p.E p.e p.d p.D k)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hi : p.Active M x i) (hi' : p.Active M x i') (hj : p.Active M x j)
    (eq : (classIndex p.E p.e p.d p.D (referenceKernel p k i j) ≐
      classIndex p.E p.e p.d p.D (referenceKernel p k i' j)) ∈ theory M x) :
    (i ≐ i') ∈ theory M x := by
  obtain ⟨_,_,res⟩ := (c.read hj).residue
  ipra_derive [ord,hi,hi',hk := c.modulus.positive,res,eq]
  have pair := kernelPair_swap ord.andE₁.andE₁ (presentation_pair ord hk res)
  exact kernel_injective ord pair hi hi' eq

theorem ClassPresentations.reference_recover (c : ClassPresentations M x p.E p.e p.d p.D k)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hi : p.Active M x i) (hi' : p.Active M x i') (hj : p.Active M x j)
    (same : (j ≐ j') ∈ theory M x)
    (eq : (classIndex p.E p.e p.d p.D (referenceKernel p k i j) ≐
      classIndex p.E p.e p.d p.D (referenceKernel p k i' j')) ∈ theory M x) :
    (i ≐ i') ∈ theory M x := by
  refine c.reference_injective (p := p) ord hi hi' hj ?_
  ipra_derive [same,eq]
  refine eq.eqTrans ?_
  unfold referenceKernel
  ipra_rw [same] using [subst_classIndex,subst_idealKernel,subst_presentationX,subst_classBasis]

#print axioms ClassPresentations.reference_full
#print axioms ClassPresentations.reference_injective
#print axioms ClassPresentations.reference_recover

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
