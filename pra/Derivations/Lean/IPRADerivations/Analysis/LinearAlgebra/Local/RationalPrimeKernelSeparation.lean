import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComaximalKernels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelSplit

/-! # Separating two prime kernels at the same modulus

Split the unit using X in the second kernel and outside the first.
The multiple Z of X stays in the second kernel and its complement W
lies in the first. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBlockTriangular (matAdd_comm)
open RationalCosetCode (latticeMem latticeMem_congr)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat matEq_symm matEq_trans)

theorem separates_symm {k : ℕ} {Γ : List (Fm PTm k)} {E e d T m S n U V R W : PTm k}
    (sep : Γ ⊢[PRAAx] separates E e d T m S n U V R W) :
    Γ ⊢[PRAAx] separates E e d S n T m V U W R := by
  unfold separates at sep ⊢
  ipra_rcases sep as ⟨iu,iv,ir,iw,split,tu,sv⟩
  exact ipra_and [iv,iu,iw,ir,matEq_trans (matAdd_comm V U d one) split,sv,tu]

theorem PrimeKernel.separate {M : PRAModel} {x : M.V} {E e d D p T V X : PTm 1}
    (kT : PrimeKernel M x E d p T) (kV : PrimeKernel M x E d p V)
    (ord : orderData E e d D ∈ theory M x) (hp : le one p ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x)
    (hit : latticeMem (idealKernel E (identityMat d) d V p) d X ∈ theory M x)
    (out : latticeMem (idealKernel E (identityMat d) d T p) d X ∉ theory M x) :
    ∃ U W F G, separates E e d T p V p U W F G ∈ theory M x := by
  let Z := splitPower E e d X p
  let W := RationalMatrixTraceAndProjectors.matSub e Z d one
  obtain ⟨P,_,iz,iw,ip,_,xp,split,_,_,mw⟩ := kT.split ord hp ix out
  refine ⟨W,Z,kernelValue E (identityMat d) d T p W,kernelValue E (identityMat d) d V p Z,?_⟩
  ipra_derive [ord,hp,it := kT.integral,iv := kV.integral,ix,hit,iz,iw,ip,xp,split,mw]
  have a := order_ideal ord
  have b := kernel_full ord a iv hp
  have base := ord.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have prod := ideal_product ord.andE₁.andE₁ base b.andE₁ b.andE₂.andE₁ hd b.andE₂.andE₂ ix hit ip
  have mz := latticeMem_congr b.andE₁ b.andE₂.andE₁ hd (integer_product base ix ip) iz
    (matEq_symm xp) prod
  ipra_rcases kernel_image ord a it hp iw mw as ⟨_,if',_,tw⟩
  ipra_rcases kernel_image ord a iv hp iz mz as ⟨_,ig,_,vz⟩
  unfold separates
  exact ipra_and [iw,iz,if',ig,matEq_trans (matAdd_comm W Z d one) split,tw,vz]

#print axioms separates_symm
#print axioms PrimeKernel.separate

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
