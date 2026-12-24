import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRowSliceBound
import IPRADerivations.Foundations.GeneratedModels.MaximumAttained

/-! # Covering the rows of a matrix by evaluation coordinates -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory maximum_attained)
open LeanProofs.IPRA.IntOrder (zabs_congr)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianL1 (norm1)
open RationalBlockMatrices (subMat)
open RationalColumnBudget (weight)
open RationalColumnHeight (height weight_at)
open RationalMatrixAlgebra (matEq matMul)
open RationalRowEvaluation (evaluate slice_value)

/-- Each row used in reconstruction occurs as one of the two
coordinates of an evaluation. Repetitions are allowed. -/
def PlaceRows.covers (g : PlaceRows) (M : PRAModel) (x : M.V) (n q A m d : PTm 1) : Prop :=
  ∀ r, lt r m ∈ theory M x →
    ∃ i j, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧
      (matEq (subMat A r zero one d) (g.real i j) one d ∈ theory M x ∨
        matEq (subMat A r zero one d) (g.imag i j) one d ∈ theory M x)

variable {M : PRAModel} {x : M.V} {n q A m d : PTm 1}

theorem PlaceRows.attained (g : PlaceRows) (v : PTm 1)
    (cover : g.covers M x n q A m d) (pos : le one m ∈ theory M x) :
    ∃ i j, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧
      le (height (matMul A v m d one) m) (norm1 (evaluate (g.real i j) (g.imag i j) d v)) ∈ theory M x := by
  obtain ⟨r,hr,hit⟩ := maximum_attained weight (matMul A v m d one) pos
  obtain ⟨i,j,hi,hj,row⟩ := cover r hr
  refine ⟨i,j,hi,hj,?_⟩
  rcases row with e | e
  · ipra_derive [hr,hit,e]
    have a := hit.eqSymm.eqTrans ((weight_at _ _).eqTrans (slice_value v hr e))
    exact le_congr (a.eqTrans (zabs_congr (eval_re_code _ _)).eqSymm).eqSymm (.eqRefl _)
      (le_add_right _ _)
  · ipra_derive [hr,hit,e]
    have a := hit.eqSymm.eqTrans ((weight_at _ _).eqTrans (slice_value v hr e))
    exact le_congr (a.eqTrans (zabs_congr (eval_im_code _ _)).eqSymm).eqSymm (.eqRefl _)
      (le_add_left _ _)

#print axioms PlaceRows.attained

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
