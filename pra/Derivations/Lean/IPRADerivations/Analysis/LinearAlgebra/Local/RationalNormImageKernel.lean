import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormPresentation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormImageTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationProduct

/-! # Transporting an ideal product by one kernel in the target order -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_and_iff)
open RationalCosetCode (latticeMem)
open RationalImageTransport (integer_scale)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {A B J L X Y Z U m t s : PTm 1}

theorem NormImage.kernel (g : NormImage M x p q ν B J)
    (h : RelativeNorm M x p q ν n) (a : IdealPresentation M x p.E p.e p.d A m m X Y)
    (mem : latticeMem A p.d (scaleMat (natCode m) p.e p.d one) ∈ theory M x) :
    NormImage M x p q ν (idealKernel p.E B p.d Y m)
      (idealKernel q.E J q.d (inst2 ν Y (var 0)) (pw m n)) := by
  have ord := h.source
  have base := h.target
  have b := g.source
  have j := g.full
  have prod := a.product ord b mem
  have iy := a.integral.2
  have iβ := h.integral iy
  have hm := a.positive
  have pos := ipra_fact [hm] => pw_one_le hm n
  refine ⟨prod.full,ipra_fact [base,j,iβ,pos] => kernel_full base j iβ pos,?_,?_⟩
  · intro Z z
    have f := ipra_fact [ord,b,iy,hm,iz := z.integral,mz := z.member] =>
      kernel_image ord b iy hm iz mz
    obtain ⟨mz,t⟩ := mem_and_iff.mp f
    obtain ⟨iu,t⟩ := mem_and_iff.mp t
    obtain ⟨mu,eq⟩ := mem_and_iff.mp t
    have z' := g.image ⟨z.integral,mz⟩
    have u' := g.image ⟨iu,mu⟩
    have link := h.link hm iy z.integral iu eq
    refine ⟨z'.integral,?_⟩
    ipra_derive [base,j,iβ,pos,iz := z'.integral,mz' := z'.member,iu' := u'.integral,
      mu' := u'.member,link]
    exact kernel_member base j iβ pos iz mz' iu' mu' link
  · intro L t s l it is' test Z z
    have f := ipra_fact [base,j,iβ,pos,iz := z.integral,mz := z.member] =>
      kernel_image base j iβ pos iz mz
    obtain ⟨mz,t'⟩ := mem_and_iff.mp f
    obtain ⟨iu,t'⟩ := mem_and_iff.mp t'
    obtain ⟨mu,bz⟩ := mem_and_iff.mp t'
    obtain ⟨_,_,_,ip,iq,_,_,ab,split⟩ := h.split a
    have im := ipra_fact [ord] => integer_scale m ord.andE₂.andE₂.andE₁
    obtain ⟨_,w₁,f₁⟩ := g.transfer_factor h prod l it is' test ⟨a.integral.1,a.member⟩ ⟨iu,mu⟩
    obtain ⟨_,w₂,f₂⟩ := g.transfer_factor h prod l it is' test ⟨im,mem⟩ ⟨z.integral,mz⟩
    refine ⟨_,(w₁.left base l ip).add base l (w₂.left base l iq),?_⟩
    ipra_derive [base,pos,ab,bz,split,unit := h.scale_unit hm,f₁,f₂]
    exact combine_transfer base.andE₁.andE₁ pos ab bz split unit f₁ f₂

#print axioms NormImage.kernel

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
