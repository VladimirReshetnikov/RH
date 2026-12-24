import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealProductClass
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelDegree
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationProduct

/-! # The weight of a presented ideal is its kernel degree on the order -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (latticeMem mutual_columns_weight weight_id)
open RationalIntegralAdjugate (weight)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algCoords_regRep)

variable {M : PRAModel} {x : M.V} {E e d D A m X Y : PTm 1}

theorem presentation_weight (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x)
    (mem : latticeMem A d (scaleMat (natCode m) e d one) ∈ theory M x)
    (h : IdealPresentation M x E e d A m m X Y) :
    (weight A d ≐ kernelDegree E (identityMat d) d Y m) ∈ theory M x := by
  have o := ipra_fact [ord] => order_ideal ord
  have g := h.product ord o mem
  have unit : InIdeal M x (identityMat d) d e :=
    ⟨ipra_fact [ord] => ord.andE₂.andE₂.andE₁,ipra_fact [ord] => (order_unit ord).andE₁⟩
  have ak := columns_of_members ord g.full (B := A)
    (fun z => (g.swap ord).into ord a (fun u v => v.left ord a u.integral) z)
  have ka := columns_of_members ord a (B := idealKernel E (identityMat d) d Y m) fun {Z} z =>
    (g.mul z unit).congr ord g.full z.integral
      (ipra_fact [ord] => algCoords_regRep E e d Z ord.andE₁.andE₁.andE₁)
  ipra_derive [ord,a,o,k := g.full,ak,ka,iy := h.integral.2,hm := h.positive]
  exact ipra_chain [mutual_columns_weight a.andE₁ a.andE₂.andE₁ k.andE₁ k.andE₂.andE₁ ak ka,
    ← kernel_volume ord o iy hm,congrMul (weight_id d) (.eqRefl _),one_mul _]

#print axioms presentation_weight

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
