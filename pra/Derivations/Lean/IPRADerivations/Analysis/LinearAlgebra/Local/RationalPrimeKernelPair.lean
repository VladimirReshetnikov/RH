import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelSplit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPatchedPair

/-! # A partner for a prime kernel from one quotient outside it

A single product TS = pR with R outside the kernel suffices.
The complement W supplied by the split lies in the kernel,
so its image supplies the remaining quotient TW = pG. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalMatrixAlgebra (identityMat matEq)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

def patchedPartner {n : ℕ} (E e d p S R : PTm n) :=
  let Z := splitPower E e d R p
  matAdd (algMul E d Z S) (matSub e Z d one) d one

ipra_subst patchedPartner [subst_splitPower,subst_matAdd,subst_algMul,subst_matSub]

variable {M : PRAModel} {x : M.V} {E e d D p T R S : PTm 1}

theorem PrimeKernel.pair (k : PrimeKernel M x E d p T)
    (ord : orderData E e d D ∈ theory M x) (hp : le one p ∈ theory M x)
    (is' : integerRect S d one ∈ theory M x) (ir : integerRect R d one ∈ theory M x)
    (ts : matEq (algMul E d T S) (scaleMat (natCode p) R d one) d one ∈ theory M x)
    (out : latticeMem (idealKernel E (identityMat d) d T p) d R ∉ theory M x) :
    ∃ C H I J L, kernelPair E e d T (patchedPartner E e d p S R) C p H I J L ∈ theory M x := by
  obtain ⟨P,F,iz,iw,ip,iF,rp,split,zw,_,mw⟩ := k.split ord hp ir out
  have image := ipra_fact [ord,it := k.integral,hp,iw,mw] =>
    kernel_image ord (order_ideal ord) it hp iw mw
  simp only [mem_and_iff] at image
  obtain ⟨_,ig,_,tw⟩ := image
  have pair := ipra_fact [ord,hp,it := k.integral,is',ir,iz,iw,ip,iF,ig,ts,rp,split,zw,tw] =>
    patched_pair ord hp it is' ir iz iw ip iF ig ts rp split zw tw
  exact ⟨_,_,_,_,_,pair⟩

#print axioms subst_patchedPartner
#print axioms PrimeKernel.pair

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
