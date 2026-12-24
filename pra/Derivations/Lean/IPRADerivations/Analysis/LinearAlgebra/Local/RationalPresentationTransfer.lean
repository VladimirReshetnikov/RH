import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealPresentation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyDivision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyPreimage

/-! # Transporting a presentation to a representative containing the scaled unit -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalCosetCode (latticeMem)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalCosetCode (sameLattice)
open RationalCoupled (algMul_comm)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalMatrixAlgebra (matEq_trans)

variable {M : PRAModel} {x : M.V} {E e d D A m k X Y : PTm 1} {B b u U V : PTm 1}

theorem IdealPresentation.transport (h : IdealPresentation M x E e d A m k X Y)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x) (z : fullIdeal E B d ∈ theory M x)
    (hk : le one k ∈ theory M x) (mem : latticeMem B d (scaleMat (natCode k) e d one) ∈ theory M x)
    (hb : le one b ∈ theory M x)
    (span : sameLattice (multiplied E B d u) (scaleMat (natCode b) A d d) d U V ∈ theory M x) :
    ∃ P Q, IdealPresentation M x E e d B k k P Q := by
  have base := ipra_fact [ord,a,z,mem,span] =>
    move_member ord a z (integer_scale k ord.andE₂.andE₂.andE₁) mem span
  obtain ⟨i₀,t⟩ := mem_and_iff.mp base
  obtain ⟨m₀,eq₀⟩ := mem_and_iff.mp t
  obtain ⟨Q,div⟩ := h.test i₀ m₀
  have back := ipra_fact [ord,a,z,ix := h.integral.1,mx := h.member,span] =>
    preimage_member ord a z ix mx span
  obtain ⟨ip,t⟩ := mem_and_iff.mp back
  obtain ⟨mp,eq⟩ := mem_and_iff.mp t
  refine ⟨moveMember B A d U X,Q,hk,?_,mp,?_⟩
  · obtain ⟨G,W,r⟩ := h.residue
    refine ⟨G,W,?_⟩
    ipra_derive [ord,hb,hm := h.positive,eq₀,div,eq,ip,r]
    have c := ord.andE₁.andE₁
    unfold productResidue at r ⊢
    ipra_rcases r as ⟨_,_,ig,iw,xy,err⟩
    have yx := matEq_trans (algMul_comm c Y X) xy
    exact ipra_and [ip,div.andE₂.andE₁,ig,iw,
      matEq_trans (algMul_comm c _ _) (homothety_division c hb hm eq₀ div.andE₂.andE₂ eq yx),err]
  · intro Z iz mz
    have f := ipra_fact [ord,a,z,iz,mz,span] => move_member ord a z iz mz span
    obtain ⟨iz',t⟩ := mem_and_iff.mp f
    obtain ⟨mz',eq'⟩ := mem_and_iff.mp t
    obtain ⟨W,r⟩ := h.test iz' mz'
    refine ⟨W,?_⟩
    ipra_derive [ord,hb,hm := h.positive,eq₀,div,eq',r,iz]
    exact ipra_and [iz,r.andE₂.andE₁,
      homothety_division ord.andE₁.andE₁ hb hm eq₀ div.andE₂.andE₂ eq' r.andE₂.andE₂]

theorem IdealPresentation.transfer (h : IdealPresentation M x E e d A m k X Y)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x) (z : fullIdeal E B d ∈ theory M x)
    (hk : le one k ∈ theory M x) (mem : latticeMem B d (scaleMat (natCode k) e d one) ∈ theory M x)
    (hit : (homothetyBit E e d D A B ≐ one) ∈ theory M x) :
    ∃ P Q, IdealPresentation M x E e d B k k P Q := by
  have span := ipra_fact [ord,a,z,hit] =>
    (homothetyBit_spec ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
      a.andE₁ a.andE₂.andE₁ z.andE₁ z.andE₂.andE₁ hit).andE₂.andE₂.andE₂
  exact h.transport (b := weight B d) ord a z hk mem (ipra_fact [z] => z.andE₂.andE₁) span

#print axioms IdealPresentation.transport
#print axioms IdealPresentation.transfer

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
