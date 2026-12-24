import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationWeight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationPair
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComplementaryDegrees

/-! # Complementary index and multiplicative weights from a presentation -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (latticeMem)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalIntegralAdjugate (weight)
open RationalMatrixAlgebra (identityMat)

variable {M : PRAModel} {x : M.V} {E e d D A m X Y : PTm 1} {B : PTm 1}

theorem IdealPresentation.index (h : IdealPresentation M x E e d A m m X Y)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (mem : latticeMem A d (scaleMat (natCode m) e d one) ∈ theory M x) :
    (weight A d * kernelDegree E (identityMat d) d X m ≐ pw m d) ∈ theory M x := by
  obtain ⟨_,_,r⟩ := h.residue
  ipra_derive [ord,wt := presentation_weight ord a mem h,hm := h.positive,r]
  have o := order_ideal ord
  exact (congrMul wt (.eqRefl _)).eqTrans (complementary_degrees ord o o (presentation_pair ord hm r))

theorem IdealPresentation.weight_product (h : IdealPresentation M x E e d A m m X Y)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (b : fullIdeal E B d ∈ theory M x)
    (mem : latticeMem A d (scaleMat (natCode m) e d one) ∈ theory M x) :
    (weight A d * weight B d ≐ weight (idealKernel E B d Y m) d) ∈ theory M x := by
  obtain ⟨_,_,r⟩ := h.residue
  ipra_derive [ord,b,wt := presentation_weight ord a mem h,hm := h.positive,r]
  have eq := wt.eqTrans (kernel_degree_uniform ord (order_ideal ord) b (presentation_pair ord hm r))
  exact ipra_chain [mul_comm _ _,congrMul (.eqRefl _) eq,kernel_volume ord b r.andE₂.andE₁ hm]

#print axioms IdealPresentation.index
#print axioms IdealPresentation.weight_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
