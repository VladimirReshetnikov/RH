import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowPosition
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTailScaleSlice
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageHeightProduct

/-! # Reading a weighted evaluation from its assigned row -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.IntOrder (zabs)
open GaussianPolynomialDeterminantTerms (cell)
open RationalColumnBudget (scalar)
open RationalColumnHeight (cell_le)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul)
open RationalRowEvaluation (value)
open RationalTailScale (matrix head_slice tail_slice)

variable {M : PRAModel} {x : M.V} {G d a b s U t k v : PTm 1}

theorem RowPosition.read (p : RowPosition M x G d a b s U t k)
    (dim : (d ≐ a+b) ∈ theory M x) (ig : integerRect G d d ∈ theory M x)
    (iv : integerRect v d one ∈ theory M x) :
    (scalar (cell (matMul (matrix G a b s) v d d one) k zero) ≐ t * zabs (value U d v)) ∈
      theory M x := by
  cases p with
  | head hi row => exact ipra_fact [dim,ig,iv,hi,row] => head_slice s dim ig iv hi row
  | tail hj row => exact ipra_fact [dim,ig,iv,hj,row] => tail_slice s dim ig iv hj row

theorem RowPosition.bound (p : RowPosition M x G d a b s U t k)
    (dim : (d ≐ a+b) ∈ theory M x) (ig : integerRect G d d ∈ theory M x)
    (iv : integerRect v d one ∈ theory M x) :
    le (t * zabs (value U d v)) (imageHeight (matrix G a b s) d d v) ∈ theory M x := by
  ipra_derive [hk := p.index dim,eq := p.read dim ig iv]
  exact le_congr eq (.eqRefl _) (cell_le _ hk)

#print axioms RowPosition.read
#print axioms RowPosition.bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
