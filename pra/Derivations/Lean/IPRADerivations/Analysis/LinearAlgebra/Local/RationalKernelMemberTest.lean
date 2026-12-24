import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryIdealProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealPresentation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationPair

/-! # Testing an ideal kernel with a presentation

For a presentation of B with first member X, a column Z in the
X-kernel on A satisfies VZ ∈ kA for every V ∈ B. To put a member
of A in the kernel it suffices to test XZ ∈ kA. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {E e d D A B k X Y V Z W : PTm 1}

theorem IdealPresentation.kernel_quotient (h : IdealPresentation M x E e d B k k X Y)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (z : InIdeal M x (idealKernel E A d X k) d Z) (y : InIdeal M x B d V) :
    ∃ W, InIdeal M x A d W ∧
      matEq (algMul E d V Z) (scaleMat (natCode k) W d one) d one ∈ theory M x := by
  obtain ⟨_,_,res⟩ := h.residue
  obtain ⟨_,link⟩ := h.test y.integral y.member
  have pair := ipra_fact [ord,hk := h.positive,res] =>
    kernelPair_swap ord.andE₁.andE₁ (presentation_pair ord hk res)
  have hit := ipra_fact [ord,a,pair,link,iz := z.integral,mz := z.member] =>
    paired_kernel_quotient ord a pair link iz mz
  obtain ⟨iw,t⟩ := mem_and_iff.mp hit
  obtain ⟨mw,eq⟩ := mem_and_iff.mp t
  exact ⟨_,⟨iw,mw⟩,eq⟩

theorem IdealPresentation.kernel_of_product (h : IdealPresentation M x E e d B k k X Y)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (z : InIdeal M x A d Z) (w : InIdeal M x A d W)
    (eq : matEq (algMul E d X Z) (scaleMat (natCode k) W d one) d one ∈ theory M x) :
    InIdeal M x (idealKernel E A d X k) d Z := by
  refine ⟨z.integral,?_⟩
  ipra_derive [ord,a,ix := h.integral.1,hk := h.positive,iz := z.integral,mz := z.member,
    iw := w.integral,mw := w.member,eq]
  exact kernel_member ord a ix hk iz mz iw mw eq

#print axioms IdealPresentation.kernel_quotient
#print axioms IdealPresentation.kernel_of_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
