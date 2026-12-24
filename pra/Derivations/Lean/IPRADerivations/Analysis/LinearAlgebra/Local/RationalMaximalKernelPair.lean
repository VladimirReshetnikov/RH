import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelPair
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderMaximalAt

/-! # Pairing prime kernels under a local maximality hypothesis

Apply maximality to the kernel A itself. Some S in A satisfies
TS outside pA. Membership of S gives TS = pR on the order, and
the choice of S forces R outside A. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {E e d D p T : PTm 1}

theorem PrimeKernel.quotient_out (k : PrimeKernel M x E d p T)
    (ord : orderData E e d D ∈ theory M x) (hp : le one p ∈ theory M x)
    (h : MaximalAt M x E d p) :
    ∃ S R, integerRect S d one ∈ theory M x ∧ integerRect R d one ∈ theory M x ∧
      latticeMem (idealKernel E (identityMat d) d T p) d S ∈ theory M x ∧
      matEq (algMul E d T S) (scaleMat (natCode p) R d one) d one ∈ theory M x ∧
      latticeMem (idealKernel E (identityMat d) d T p) d R ∉ theory M x := by
  have a := ipra_fact [ord,it := k.integral,hp] => kernel_full ord (order_ideal ord) it hp
  obtain ⟨S,is',ms,off⟩ := h.witness ord hp a k.integral k.nonzero
  have im := ipra_fact [ord,it := k.integral,hp,is',ms] =>
    kernel_image ord (order_ideal ord) it hp is' ms
  simp only [mem_and_iff] at im
  obtain ⟨_,ir,_,ts⟩ := im
  refine ⟨S,_,is',ir,ms,ts,?_⟩
  intro mr
  apply off
  ipra_derive [ord,a,hp,it := k.integral,is',ir,mr,ts]
  exact member_of_scale a.andE₁ a.andE₂.andE₁ hp ord.andE₂.andE₂.andE₂.andE₂
    (integer_product ord.andE₂.andE₁ it is') ir mr ts

theorem PrimeKernel.paired (k : PrimeKernel M x E d p T)
    (ord : orderData E e d D ∈ theory M x) (hp : le one p ∈ theory M x)
    (h : MaximalAt M x E d p) :
    ∃ B C H I J L, kernelPair E e d T B C p H I J L ∈ theory M x := by
  obtain ⟨_,_,is',ir,_,ts,out⟩ := k.quotient_out ord hp h
  obtain ⟨_,_,_,_,_,pair⟩ := k.pair ord hp is' ir ts out
  exact ⟨_,_,_,_,_,_,pair⟩

#print axioms PrimeKernel.quotient_out
#print axioms PrimeKernel.paired

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
