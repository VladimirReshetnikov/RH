import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRowSliceBound
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Positions and weights for a two-block arrangement of rows -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBlockMatrices (subMat)
open RationalMatrixAlgebra (matEq)

/-- The row of G used to evaluate U, together with its weight. An
index in the second block is given relative to the block boundary. -/
inductive RowPosition (M : PRAModel) (x : M.V) (G d a b s U : PTm 1) : PTm 1 → PTm 1 → Prop
  | head {i} (hi : lt i a ∈ theory M x)
      (slice : matEq (subMat G i zero one d) U one d ∈ theory M x) :
      RowPosition M x G d a b s U one i
  | tail {j} (hj : lt j b ∈ theory M x)
      (slice : matEq (subMat G (a+j) zero one d) U one d ∈ theory M x) :
      RowPosition M x G d a b s U s (a+j)

variable {M : PRAModel} {x : M.V} {G d a b s U t k v : PTm 1}

theorem RowPosition.index (p : RowPosition M x G d a b s U t k)
    (dim : (d ≐ a+b) ∈ theory M x) : lt k d ∈ theory M x := by
  cases p with
  | head hi _ => exact ipra_fact [dim,hi] => lt_congr (.eqRefl _) dim.eqSymm (Order.lt_add_right b hi)
  | tail hj _ => exact ipra_fact [dim,hj] => lt_congr (.eqRefl _) dim.eqSymm (Order.add_lt_add_left a hj)

theorem RowPosition.bounds (p : RowPosition M x G d a b s U t k) (hs : le one s ∈ theory M x) :
    le one t ∈ theory M x ∧ le t s ∈ theory M x := by
  cases p with
  | head => exact ⟨by ipra_derive []; exact le_refl one,hs⟩
  | tail => exact ⟨hs,by ipra_derive []; exact le_refl s⟩

#print axioms RowPosition.index
#print axioms RowPosition.bounds

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
