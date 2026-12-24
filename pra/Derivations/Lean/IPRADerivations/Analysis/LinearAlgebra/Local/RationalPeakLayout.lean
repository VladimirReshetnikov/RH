import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceLayout
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakMatrix

/-! # Putting a chosen place first in the evaluation matrix -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalEmbeddedLength (entries)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalTailScale (dimension)

/-- Stack the two coordinates of the selected place first. Every other
place must occur entirely in the block with weight X^r. -/
structure PeakLayout (M : PRAModel) (x : M.V) (g : PlaceRows)
    (n q G d r X L i j : PTm 1) : Prop where
  integral : integerRect G d d ∈ theory M x
  nonzero : le one (weight G d) ∈ theory M x
  cap : entries G d d L ∈ theory M x
  layout : PlaceLayout M x g n q G d two (two * pred r) (pw X r)
  other : ∀ k l, lt k n ∈ theory M x → lt l q ∈ theory M x →
    ((k ≐ i) ∈ theory M x ∧ (l ≐ j) ∈ theory M x) ∨
      ∃ u v, PlacedPair M x g G d two (two * pred r) (pw X r) k l (pw X r) u v

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows}
variable {n q G d r X L i j Q R J B v : PTm 1}

theorem PeakLayout.weighted (h : PeakLayout M x g n q G d r X L i j)
    (dim : (d ≐ two*r) ∈ theory M x) (hr : le one r ∈ theory M x)
    (hd : le one d ∈ theory M x) (hx : le one X ∈ theory M x) :
    WeightedPlaces M x g n q (peakMatrix G X r) d (pw X r) :=
  h.layout.weighted (ipra_fact [dim,hr] => dimension dim hr) h.integral hd
    (ipra_fact [hx] => pw_one_le hx r)

#print axioms PeakLayout.weighted

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
