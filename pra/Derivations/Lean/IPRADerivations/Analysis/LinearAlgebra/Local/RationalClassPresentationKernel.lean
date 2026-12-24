import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassPresentation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelAddress

/-! # Search succeeds on the unit and is preserved by every paired kernel -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixAlgebra (identityMat)

structure ClassPresentations (M : PRAModel) (x : M.V) (E e d D k : PTm 1) : Prop where
  modulus : ClassModulus M x E e d D k
  read : ∀ {j}, (classBit E e d D j ≐ one) ∈ theory M x →
    let A := classBasis d D j
    IdealPresentation M x E e d A k k (presentationX E e d A k) (presentationY E e d A k)

variable {M : PRAModel} {x : M.V} {E e d D k j T S R p H I J L : PTm 1}

theorem presentation_principal (ord : orderData E e d D ∈ theory M x)
    (c : ClassModulus M x E e d D k) :
    presentationFound E e d (classBasis d D (classIndex E e d D (identityMat d))) k ∈ theory M x :=
  (order_presentation ord c.positive).canonical ord (ipra_fact [ord] => order_ideal ord) c

theorem presentation_step (ord : orderData E e d D ∈ theory M x)
    (c : ClassModulus M x E e d D k) (pair : kernelPair E e d T S R p H I J L ∈ theory M x)
    (on : (classBit E e d D j ≐ one) ∈ theory M x) (found : presentationFound E e d (classBasis d D j) k ∈ theory M x) :
    presentationFound E e d (classBasis d D (kernelAddress E e d D T p j)) k ∈ theory M x := by
  have a := ipra_fact [ord,on] => (class_entry ord on).andE₂.andE₁
  have h := class_presentation ord c on found
  obtain ⟨_,_,w⟩ := h.kernel ord a pair c.positive
  have full := ipra_fact [ord,a,pair] => kernel_full ord a pair.andE₁ pair.andE₂.andE₂.andE₂.andE₁
  exact w.canonical ord full c

#print axioms presentation_principal
#print axioms presentation_step

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
