import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEvaluationMatrix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceStack
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnitTest

/-! # The computed evaluation matrix reads back every row -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianPolynomialDeterminantTerms (cell)
open RationalBlockMatrices (subMat subMat_at)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matEq cell_congr matEq_of_cells)

variable {M : PRAModel} {x : M.V} {A d a U n q : PTm 1}

theorem slice_of_codes (h : ∀ k, (cell A a k ≐ cell U zero k) ∈ theory M x) :
    matEq (subMat A a zero one d) U one d ∈ theory M x := by
  apply matEq_of_cells
  intro i j hi hj
  ipra_derive [hi,hj,eq := h j]
  have e := Order.eq_zero_of_lt_one hi
  apply rationalEq_of_eq
  refine (subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ?_
  exact (cell_congr (.eqRefl _) ((congrAdd (.eqRefl a) e).eqTrans (add_zero _))
    (zero_add _)).eqTrans (eq.eqTrans (cell_congr (.eqRefl _) e.eqSymm (.eqRefl _)))

theorem PlaceRows.matrix_stacked (g : PlaceRows) (dim : (d ≐ two*(n*q)) ∈ theory M x) :
    g.stacked M x n q (g.matrix d q) d := by
  intro i j hi hj
  constructor
  · exact slice_of_codes fun k => ipra_fact [dim,hi,hj] => g.matrix_real k dim hi hj
  · exact slice_of_codes fun k => ipra_fact [dim,hi,hj] => g.matrix_imag k dim hi hj

#print axioms slice_of_codes
#print axioms PlaceRows.matrix_stacked

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
