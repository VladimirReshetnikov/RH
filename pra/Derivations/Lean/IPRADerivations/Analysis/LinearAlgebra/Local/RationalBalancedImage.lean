import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedAdjugate
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAssociateAdjugate
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageHeightScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitColumn

/-! # A balanced associate gives a unit with bounded transformed height -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalColumnHeight (height)
open RationalIntegralBlocks (integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {F m C v u w J : PTm 1}

/-- This factor is independent of the chosen rows and of the norm
of the column to be balanced. -/
def imageCost (p : OrderProgram) (m C J : PTm 1) :=
  p.d * m * C * (transitionBound p.d p.D J * height p.e p.d)

theorem CoordinateAction.balanced_image (a : CoordinateAction M x p.E F p.d m C)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (iF : integerRect F m p.d ∈ theory M x)
    (iv : integerRect v p.d one ∈ theory M x) (pair : inversePair p.E p.e p.d u w ∈ theory M x)
    (ib : integerRect (algMul p.E p.d v u) p.d one ∈ theory M x)
    (live : neg (vecZero (algMul p.E p.d v u) p.d) ∈ theory M x)
    (small : balanced p.E p.d J (algMul p.E p.d v u) ∈ theory M x) :
    le (imageHeight F m p.d w) (imageCost p m C J * imageHeight F m p.d v) ∈ theory M x := by
  have field := (mem_and_iff.mp ord).1
  have alg := (mem_and_iff.mp field).1
  have base := (mem_and_iff.mp (mem_and_iff.mp ord).2).1
  have adj := ipra_fact [ord,field,base,ib,live,small] => balanced_adjugate field base
    ord.andE₂.andE₂.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ ord.andE₂.andE₂.andE₁ ib live small
  obtain ⟨iy,bound⟩ := mem_and_iff.mp adj
  have prod := a.product alg base iF iv iy
  ipra_derive [field,base,iv,ib,iF,live,iy,pair,bound,prod]
  have eq := associate_adjugate field base pair ib live
  refine imageHeight_cancel (J := transitionBound p.d p.D J * height p.e p.d)
    iF (integer_product base iv iy) pair.andE₂.andE₁ eq (norm_nonzero field live) ?_
  exact le_trans prod (mul_le_mul_left _ (le_congr (.eqRefl _) (by ipra_ring) bound))

#print axioms CoordinateAction.balanced_image

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
