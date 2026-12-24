import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackedPair
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairLocation

/-! # Locating each place in the rearranged matrix -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalPairExchange (stack)

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {n q G d s b t i j k l : PTm 1}

/-- Every place still occurs. Only the chosen place (i,j) can
occur in the unscaled pair of rows. -/
theorem PlaceRows.stacked.for_place (h : g.stacked M x n q G d)
    (dim : (d ≐ two*(n*q)) ∈ theory M x) (s : PTm 1)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (hk : lt k n ∈ theory M x) (hl : lt l q ∈ theory M x) :
    ∃ w u v, PlacedPair M x g (stack G d (i*q+j)) d two (two*pred (n*q)) s k l w u v ∧
      (((k ≐ i) ∈ theory M x ∧ (l ≐ j) ∈ theory M x) ∨ w = s) := by
  obtain ⟨b,hb,hit,first⟩ := RationalPairExchange.locate hi hj hk hl
  obtain ⟨w,u,v,p,_,_,alt⟩ := h.placed dim s hk hl hb hit
  exact ⟨w,u,v,p,alt.imp first id⟩

#print axioms PlaceRows.stacked.for_place

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
