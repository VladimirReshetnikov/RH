import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortPreimage

/-! # A small field norm from a short transformed image -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalGaugeMinimum (competitor short_image)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {M : PRAModel} {x : M.V} {E e F d m C v w H : PTm 1}

/-- The determinant cancels. The resulting norm bound is uniform in F
as long as the transported basis operators have the same bound. -/
theorem CoordinateAction.short_element (a : CoordinateAction M x E F d d C)
    (alg : isCommRatAlg E e d ∈ theory M x) (base : integerBasis E d ∈ theory M x)
    (iF : integerRect F d d ∈ theory M x) (nz : le one (weight F d) ∈ theory M x)
    (hd : le one d ∈ theory M x) :
    let u := competitor F d
    integerRect u d one ∈ theory M x ∧ neg (vecZero u d) ∈ theory M x ∧
      le (norm E d u) (shortBound d C) ∈ theory M x := by
  have s := ipra_fact [iF,nz,hd] => short_image iF nz hd
  obtain ⟨iu,rest⟩ := mem_and_iff.mp s
  obtain ⟨live,tail⟩ := mem_and_iff.mp rest
  refine ⟨iu,live,?_⟩
  ipra_derive [nz,cap := a.norm_bound alg base iF iu,tail]
  exact Common.mul_cancel_le nz (le_trans cap
    (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left _ tail.andE₂)))

#print axioms CoordinateAction.short_element

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
