import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelRepresentative
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalKernelPair

/-! # Replacing a multiplier by one with a larger kernel

If the second kernel contains the first, the second multiplier
annihilates the partner of the first. The corresponding Bézout
relation gives the required multiple in the residue algebra. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat)
open RationalCoupled (algMul_comm)
open RationalLatticeBox (rectKey)
open RationalMatrixAlgebra (matEq_trans)
open RationalStarAlgebraTraceForm (algMul)

def KernelLE (M : PRAModel) (x : M.V) (E d p T V : PTm 1) : Prop :=
  ∀ X, integerRect X d one ∈ theory M x →
    latticeMem (idealKernel E (identityMat d) d T p) d X ∈ theory M x →
    latticeMem (idealKernel E (identityMat d) d V p) d X ∈ theory M x

variable {M : PRAModel} {x : M.V} {E e d D p T V : PTm 1}

theorem KernelLE.multiple (inc : KernelLE M x E d p T V)
    (ord : orderData E e d D ∈ theory M x)
    (paired : ∃ B C H I J L, kernelPair E e d T B C p H I J L ∈ theory M x) (iv : integerRect V d one ∈ theory M x) :
    ∃ U, integerRect U d one ∈ theory M x ∧
      (rectKey V d one p ≐ rectKey (algMul E d T U) d one p) ∈ theory M x := by
  obtain ⟨S,R,H,I,J,L,pair⟩ := paired
  have is' := ipra_fact [pair] => pair.andE₂.andE₁
  have ms : latticeMem (idealKernel E (identityMat d) d T p) d S ∈ theory M x := by
    ipra_derive [ord,pair]
    unfold kernelPair at pair
    ipra_rcases pair as ⟨it,iS,ir,hp,st,_⟩
    exact kernel_member ord (order_ideal ord) it hp iS (order_member ord iS)
      ir (order_member ord ir) (matEq_trans (algMul_comm ord.andE₁.andE₁ T S) st)
  have im := ipra_fact [ord,pair,iv,is',hit := inc S is' ms] =>
    kernel_image ord (order_ideal ord) iv pair.andE₂.andE₂.andE₂.andE₁ is' hit
  simp only [mem_and_iff] at im
  obtain ⟨_,iF,_,vs⟩ := im
  have ok := ipra_fact [ord,pair,iv,iF,vs] => partner_residue ord pair iv iF vs
  exact ⟨_,mem_and_iff.mp ok⟩

theorem PrimeKernel.replace (k : PrimeKernel M x E d p T)
    (ord : orderData E e d D ∈ theory M x) (hp : le one p ∈ theory M x)
    (h : MaximalAt M x E d p) (iv : integerRect V d one ∈ theory M x)
    (inc : KernelLE M x E d p T V) :
    ∃ U, integerRect U d one ∈ theory M x ∧
      (rectKey V d one p ≐ rectKey (algMul E d T U) d one p) ∈ theory M x :=
  inc.multiple ord (k.paired ord hp h) iv

#print axioms KernelLE.multiple
#print axioms PrimeKernel.replace

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
