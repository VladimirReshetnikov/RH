import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageHeightProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortIndex

/-! # A norm estimate from the height of a transformed column -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalColumnHeight (entries_height)
open RationalCosetCode (weight_mul)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect integer_regular integer_mul)
open RationalSpectralBound (weight_bound)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {M : PRAModel} {x : M.V} {E e F d m C v w H : PTm 1}

/-- In a square system the determinant of the coordinate matrix
multiplies the field norm. The same determinant will occur in the
short image estimate. -/
theorem CoordinateAction.norm_bound (a : CoordinateAction M x E F d d C)
    (alg : isCommRatAlg E e d ∈ theory M x) (base : integerBasis E d ∈ theory M x)
    (iF : integerRect F d d ∈ theory M x) (iv : integerRect v d one ∈ theory M x) :
    le (weight F d * norm E d v) (shortBound d C * pw (imageHeight F d d v) d) ∈ theory M x := by
  have cap := a.columns alg (v := v) (H := imageHeight F d d v) (by
    ipra_derive []
    exact entries_height _ _)
  ipra_derive [base,iF,iv,cap]
  have reg := integer_regular base iv
  have h := weight_bound (integer_mul iF reg) cap
  refine le_congr (weight_mul iF reg).eqSymm ?_ h
  exact (congrAp2 powF (.eqRefl _) ((mul_assoc _ _ _).eqSymm.eqTrans
    (mul_assoc _ _ _).eqSymm)).eqTrans (pw_mul_bases _ _ _)

#print axioms CoordinateAction.norm_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
