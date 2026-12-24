import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdempotentSplit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelPowers
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelComplement

/-! # Splitting the unit at an element outside a prime kernel

Choose an idempotent power Z of R modulo p. It is still outside
the kernel. The product of Z and its complement W is a multiple
of p, so cancellation puts W in the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat)
open RationalBlockTriangular (matAdd matAdd_comm)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

def splitPower {n : ℕ} (E e d R p : PTm n) :=
  powerValue E e d R (splitExponent E e d R p)

ipra_subst splitPower [subst_powerValue,subst_splitExponent]

variable {M : PRAModel} {x : M.V} {E e d D p T R : PTm 1}

theorem PrimeKernel.split (k : PrimeKernel M x E d p T)
    (ord : orderData E e d D ∈ theory M x) (hp : le one p ∈ theory M x)
    (ir : integerRect R d one ∈ theory M x)
    (out : latticeMem (idealKernel E (identityMat d) d T p) d R ∉ theory M x) :
    let Z := splitPower E e d R p
    let W := matSub e Z d one
    ∃ P F, integerRect Z d one ∈ theory M x ∧ integerRect W d one ∈ theory M x ∧
      integerRect P d one ∈ theory M x ∧ integerRect F d one ∈ theory M x ∧
      matEq Z (algMul E d R P) d one ∈ theory M x ∧
      matEq (matAdd Z W d one) e d one ∈ theory M x ∧
      matEq (algMul E d Z W) (scaleMat (natCode p) F d one) d one ∈ theory M x ∧
      latticeMem (idealKernel E (identityMat d) d T p) d Z ∉ theory M x ∧
      latticeMem (idealKernel E (identityMat d) d T p) d W ∈ theory M x := by
  have s := ipra_fact [ord,ir,hp] => idempotent_split ord.andE₁.andE₁.andE₁
    ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ ir hp
  simp only [mem_and_iff] at s
  obtain ⟨_,_,iz,iw,ip,_,iF,rp,_,zw⟩ := s
  have nz := k.power_out ord hp ir out (splitExponent E e d R p)
  refine ⟨_,_,iz,iw,ip,iF,?_,?_,zw,nz,k.cancel _ _ iz iw nz ?_⟩
  · ipra_derive [rp]
    exact matEq_symm rp
  · ipra_derive []
    exact matEq_trans (matAdd_comm _ _ d one) (matAdd_sub_cancel _ _ d one)
  · ipra_derive [ord,hp,it := k.integral,iz,iw,iF,zw]
    exact kernel_complement ord hp it iz iw iF zw

#print axioms subst_splitPower
#print axioms PrimeKernel.split

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
