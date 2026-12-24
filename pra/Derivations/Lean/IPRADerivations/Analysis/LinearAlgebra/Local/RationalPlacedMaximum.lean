import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacedPair

/-! # An evaluation containing a maximal coordinate -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalColumnBudget (weight)
open RationalColumnHeight (weight_at)
open GaussianL1 (norm1)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul)
open RationalRowEvaluation (evaluate)
open RationalTailScale (matrix)

variable {M : PRAModel} {x : M.V} {g : PlaceRows}
variable {G d a b s i j t k l v : PTm 1}

theorem PlacedPair.maximum {r : PTm 1} (p : PlacedPair M x g G d a b s i j t k l)
    (dim : (d ≐ a+b) ∈ theory M x) (ig : integerRect G d d ∈ theory M x)
    (iv : integerRect v d one ∈ theory M x)
    (which : (r ≐ k) ∈ theory M x ∨ (r ≐ l) ∈ theory M x)
    (hit : (inst2 weight r (matMul (matrix G a b s) v d d one) ≐
      imageHeight (matrix G a b s) d d v) ∈ theory M x) :
    le (imageHeight (matrix G a b s) d d v)
      (t * norm1 (evaluate (g.real i j) (g.imag i j) d v)) ∈ theory M x := by
  have eq := p.read dim ig iv
  rcases which with e | e
  · ipra_derive [e,hit,eq]
    have h := hit.eqSymm.eqTrans ((congrInst2 weight e (.eqRefl _)).eqTrans (weight_at _ _))
    exact le_congr h.eqSymm eq.eqSymm (le_add_right _ _)
  · ipra_derive [e,hit,eq]
    have h := hit.eqSymm.eqTrans ((congrInst2 weight e (.eqRefl _)).eqTrans (weight_at _ _))
    exact le_congr h.eqSymm eq.eqSymm (le_add_left _ _)

#print axioms PlacedPair.maximum

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
