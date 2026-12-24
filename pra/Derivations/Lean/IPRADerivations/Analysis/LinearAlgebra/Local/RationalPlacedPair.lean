import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacedEntry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceWeights

/-! # Reading a pair of coordinates at a common weight -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1950000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.IntOrder (zabs_congr)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianPolynomialDeterminantTerms (cell)
open RationalColumnBudget (scalar)
open RationalColumnHeight (cell_le)
open GaussianL1 (norm1)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul)
open RationalRowEvaluation (evaluate)
open RationalTailScale (matrix)

/-- The two coordinates of a place occur at a common weight. -/
structure PlacedPair (M : PRAModel) (x : M.V) (g : PlaceRows)
    (G d a b s i j t k l : PTm 1) : Prop where
  real : RowPosition M x G d a b s (g.real i j) t k
  imag : RowPosition M x G d a b s (g.imag i j) t l

variable {M : PRAModel} {x : M.V} {g : PlaceRows}
variable {G d a b s i j t k l v : PTm 1}

theorem PlacedPair.read (p : PlacedPair M x g G d a b s i j t k l)
    (dim : (d ≐ a+b) ∈ theory M x) (ig : integerRect G d d ∈ theory M x)
    (iv : integerRect v d one ∈ theory M x) :
    let Y := matMul (matrix G a b s) v d d one
    (t * norm1 (evaluate (g.real i j) (g.imag i j) d v) ≐
      scalar (cell Y k zero) + scalar (cell Y l zero)) ∈ theory M x := by
  ipra_derive [re := p.real.read dim ig iv,im := p.imag.read dim ig iv]
  refine (mul_add _ _ _).eqTrans (congrAdd ?_ ?_)
  · exact (congrMul (.eqRefl _) (zabs_congr (eval_re_code _ _))).eqTrans re.eqSymm
  · exact (congrMul (.eqRefl _) (zabs_congr (eval_im_code _ _))).eqTrans im.eqSymm

theorem PlacedPair.weighs (p : PlacedPair M x g G d a b s i j t k l)
    (dim : (d ≐ a+b) ∈ theory M x) (ig : integerRect G d d ∈ theory M x) :
    g.weighs M x (matrix G a b s) d t i j := by
  intro v iv
  ipra_derive [eq := p.read dim ig iv,hk := p.real.index dim,hl := p.imag.index dim]
  let Y := matMul (matrix G a b s) v d d one
  unfold imageHeight
  exact le_congr eq.eqSymm (by ipra_ring) (Common.add_le_add (cell_le Y hk) (cell_le Y hl))

#print axioms PlacedPair.read
#print axioms PlacedPair.weighs

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
