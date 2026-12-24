import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealPresentation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealMemberResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProductResidueTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelResidues
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeSublevel

/-! # Changing either column of an ideal presentation modulo the square -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalLatticeBox (rectKey rectKey_reduced)
open RationalMatrixAlgebra (identityMat)

variable {M : PRAModel} {x : M.V} {E e d D A m X Y : PTm 1} {P Q : PTm 1}

theorem IdealPresentation.of_residue (h : IdealPresentation M x E e d A m m X Y)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (mem : latticeMem A d (scaleMat (natCode m) e d one) ∈ theory M x)
    (ip : integerRect P d one ∈ theory M x) (iq : integerRect Q d one ∈ theory M x)
    (f : (rectKey P d one (m*m) ≐ rectKey X d one (m*m)) ∈ theory M x)
    (g : (rectKey Q d one (m*m) ≐ rectKey Y d one (m*m)) ∈ theory M x) :
    IdealPresentation M x E e d A m m P Q := by
  have hm := h.positive
  have sq := ipra_fact [hm] => Common.one_le_mul m m hm hm
  obtain ⟨ix,iy⟩ := h.integral
  refine ⟨hm,?_,?_,?_⟩
  · obtain ⟨_,_,r⟩ := h.residue
    have eq := ipra_fact [ord,hm,sq,ix,iy,ip,iq,f,g,r] =>
      (product_key_congr ord sq ix iy ip iq f g).eqTrans (product_residue_key ord hm r)
    have t := ipra_fact [ord,hm,ip,iq,eq] => product_residue_test ord hm ip iq eq
    exact ⟨_,_,t⟩
  · ipra_derive [ord,a,hm,mem,ix,mx := h.member,ip,sq,f]
    exact member_of_residue ord a hm mem ix mx ip (rectKey_reduced sq hm (.eqRefl _) f)
  · intro Z iz mz
    obtain ⟨_,t⟩ := h.test iz mz
    have inc := kernelLE_of_residue ord hm iy iq
      (ipra_fact [sq,hm,g] => rectKey_reduced sq hm (.eqRefl _) g)
    have hit := inc Z iz (ipra_fact [ord,iy,hm,iz,t] =>
      kernel_member ord (order_ideal ord) iy hm iz (order_member ord iz) t.andE₂.andE₁
        (order_member ord t.andE₂.andE₁) t.andE₂.andE₂)
    refine ⟨kernelValue E (identityMat d) d Q m Z,?_⟩
    ipra_derive [ord,iq,hm,iz,hit]
    have r := (kernel_image ord (order_ideal ord) iq hm iz hit).andE₂
    exact ipra_and [iz,r.andE₁,r.andE₂.andE₂]

#print axioms IdealPresentation.of_residue

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
