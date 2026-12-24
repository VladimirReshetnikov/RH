import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacedMaximum
import IPRADerivations.Foundations.GeneratedModels.MaximumAttained

/-! # A two-way assignment of rows certifies the height comparisons -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory maximum_attained)
open RationalColumnBudget (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul)
open RationalTailScale (matrix)

/-- Every place has a pair of rows. Conversely, every row is used by
some pair. Neither direction requires a unique choice of indices. -/
structure PlaceLayout (M : PRAModel) (x : M.V) (g : PlaceRows) (n q G d a b s : PTm 1) : Prop where
  places : ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
    ∃ t k l, PlacedPair M x g G d a b s i j t k l
  rows : ∀ r, lt r d ∈ theory M x →
    ∃ i j t k l, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧
      PlacedPair M x g G d a b s i j t k l ∧ ((r ≐ k) ∈ theory M x ∨ (r ≐ l) ∈ theory M x)

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {n q G d a b s : PTm 1}

theorem PlaceLayout.weighted (u : PlaceLayout M x g n q G d a b s)
    (dim : (d ≐ a+b) ∈ theory M x) (ig : integerRect G d d ∈ theory M x)
    (hd : le one d ∈ theory M x) (hs : le one s ∈ theory M x) :
    WeightedPlaces M x g n q (matrix G a b s) d s := by
  constructor
  · intro i j hi hj
    obtain ⟨t,k,l,p⟩ := u.places i j hi hj
    exact PlaceRows.weighs.forget (p.weighs dim ig) (p.real.bounds hs).1
  · intro v iv
    obtain ⟨r,hr,hit⟩ := maximum_attained weight (matMul (matrix G a b s) v d d one) hd
    obtain ⟨i,j,t,k,l,hi,hj,p,which⟩ := u.rows r hr
    exact ⟨i,j,t,hi,hj,(p.real.bounds hs).2,p.weighs dim ig,p.maximum dim ig iv which hit⟩

#print axioms PlaceLayout.weighted

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
