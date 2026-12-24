import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceStack
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalExchangedSlice
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairPosition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacedPair

/-! # Moving the two coordinates of one place together -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1950000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalElementaryMatrices (swapIdx)
open RationalPairExchange (read_slice stack)

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {n q G d s b t i j k l : PTm 1}

/-- A transposition moves both coordinates at once. Only the first
output pair can have a weight different from s. -/
theorem PlaceRows.stacked.placed (h : g.stacked M x n q G d)
    (dim : (d ≐ two*(n*q)) ∈ theory M x) (s : PTm 1)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (hb : lt b (n*q) ∈ theory M x) (hit : (swapIdx zero t b ≐ i*q+j) ∈ theory M x) :
    ∃ w u v, PlacedPair M x g (stack G d t) d two (two*pred (n*q)) s i j w u v ∧
      (u ≐ b*two+zero) ∈ theory M x ∧ (v ≐ b*two+one) ∈ theory M x ∧
      ((b ≐ zero) ∈ theory M x ∨ w = s) := by
  obtain ⟨re,im⟩ := h i j hi hj
  have hu := ipra_fact [dim,hb,hit,re] => read_slice dim hb Common.one_le_two hit re
  have hv := ipra_fact [dim,hb,hit,im] => read_slice dim hb (le_refl two) hit im
  obtain ⟨w,u,v,a,b',eu,ev,weight⟩ := RowPosition.pair s hb hu hv
  exact ⟨w,u,v,⟨a,b'⟩,eu,ev,weight⟩

#print axioms PlaceRows.stacked.placed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
