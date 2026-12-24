import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalSeed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalKernelPair

/-! # Computing a partner seed and its quotient

Choose S from the basis of the prime kernel A. Failure of the
second kernel test means that the quotient TS/p lies outside A. -/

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
open RationalMatrixAlgebra (subst_identityMat)

section
variable {n : ℕ}

def kernelSeed (E d T p : PTm n) :=
  outsideMember E (idealKernel E (identityMat d) d T p) d T p

def seedValue (E d T p : PTm n) :=
  kernelValue E (identityMat d) d T p (kernelSeed E d T p)

ipra_subst kernelSeed [subst_outsideMember,subst_idealKernel,subst_identityMat]
ipra_subst seedValue [subst_kernelValue,subst_kernelSeed,subst_identityMat]

end

variable {M : PRAModel} {x : M.V} {E e d D p T : PTm 1}

theorem PrimeKernel.seed (k : PrimeKernel M x E d p T)
    (ord : orderData E e d D ∈ theory M x) (hp : le one p ∈ theory M x)
    (h : MaximalAt M x E d p) :
    let S := kernelSeed E d T p
    let R := seedValue E d T p
    integerRect S d one ∈ theory M x ∧ integerRect R d one ∈ theory M x ∧
      matEq (algMul E d T S) (scaleMat (natCode p) R d one) d one ∈ theory M x ∧
      latticeMem (idealKernel E (identityMat d) d T p) d R ∉ theory M x := by
  have a := ipra_fact [ord,it := k.integral,hp] => kernel_full ord (order_ideal ord) it hp
  obtain ⟨is',ms,off⟩ := h.outside ord hp a k.integral k.nonzero
  have im := ipra_fact [ord,it := k.integral,hp,is',ms] =>
    kernel_image ord (order_ideal ord) it hp is' ms
  simp only [mem_and_iff] at im
  obtain ⟨_,ir,_,ts⟩ := im
  refine ⟨is',ir,ts,?_⟩
  intro mr
  apply off
  ipra_derive [ord,a,it := k.integral,hp,is',ms,ir,mr,ts]
  exact kernel_member ord a it hp is' ms ir mr ts

#print axioms subst_kernelSeed
#print axioms subst_seedValue
#print axioms PrimeKernel.seed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
