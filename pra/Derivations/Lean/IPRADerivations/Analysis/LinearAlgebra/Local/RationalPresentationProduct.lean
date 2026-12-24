import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBinaryIdealProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationDecomposition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealPresentation

/-! # One kernel computes the product of a presented ideal and a full ideal -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalCosetCode (latticeMem)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integer_neg)

variable {M : PRAModel} {x : M.V} {E e d D A B C X Y : PTm 1} {m : PTm 1}

theorem IdealPresentation.product (h : IdealPresentation M x E e d A m m X Y)
    (ord : orderData E e d D ∈ theory M x) (b : fullIdeal E B d ∈ theory M x)
    (mem : latticeMem A d (scaleMat (natCode m) e d one) ∈ theory M x) :
    IdealProduct M x E d A B (idealKernel E B d Y m) := by
  have hm := h.positive
  obtain ⟨ix,iy⟩ := h.integral
  refine ⟨ipra_fact [ord,b,iy,hm] => kernel_full ord b iy hm,?_,?_⟩
  · intro U V u v
    obtain ⟨_,link⟩ := h.test u.integral u.member
    refine ⟨ipra_fact [ord,iu := u.integral,iv := v.integral] =>
      integer_product ord.andE₂.andE₁ iu iv,?_⟩
    ipra_derive [ord,b,iy,hm,link,iv := v.integral,mv := v.member]
    exact kernel_multiple ord b iy hm link.andE₁ link.andE₂.andE₁ link.andE₂.andE₂ iv mv
  · intro Z z
    have f := ipra_fact [ord,b,iy,hm,iz := z.integral,mz := z.member] =>
      kernel_image ord b iy hm iz mz
    obtain ⟨mz,t⟩ := mem_and_iff.mp f
    obtain ⟨iu,t⟩ := mem_and_iff.mp t
    obtain ⟨mu,eq⟩ := mem_and_iff.mp t
    obtain ⟨_,W,r⟩ := h.residue
    have bz : InIdeal M x B d Z := ⟨z.integral,mz⟩
    have ineg := ipra_fact [r] => integer_neg r.andE₂.andE₂.andE₂.andE₁
    have ie := ipra_fact [ord] => integer_scale m ord.andE₂.andE₂.andE₁
    exact ⟨X,_,_,_,⟨ix,h.member⟩,⟨iu,mu⟩,⟨ie,mem⟩,bz.left ord b ineg,
      ipra_fact [ord,hm,r,eq] => presentation_decomposition ord hm r eq⟩

#print axioms IdealPresentation.product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
