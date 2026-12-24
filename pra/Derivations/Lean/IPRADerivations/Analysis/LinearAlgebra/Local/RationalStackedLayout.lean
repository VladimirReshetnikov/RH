import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackedPlaces
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackedRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakLayout
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPermutedWeight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedRows

/-! # A peak layout by exchanging two pairs of rows -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalEmbeddedLength (entries)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalPermutationMatrix (select_integer select_entries select_weight)
open RationalPairExchange (stack)

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {n q G d s b t i j k l : PTm 1}
variable {X L : PTm 1}

/-- A single stack suffices for every choice of distinguished place. -/
theorem PlaceRows.stacked.peak_layout (h : g.stacked M x n q G d)
    (dim : (d ≐ two*(n*q)) ∈ theory M x)
    (ig : integerRect G d d ∈ theory M x) (nz : le one (weight G d) ∈ theory M x)
    (cap : entries G d d L ∈ theory M x) (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    PeakLayout M x g n q (stack G d (i*q+j)) d (n*q) X L i j := by
  have ht := ipra_fact [hi,hj] => Order.mul_add_lt_mul hi hj
  have hq := ipra_fact [hj] => le_trans (Common.one_le_succ _) hj
  have p := ipra_fact [dim,ht] => RationalPairExchange.permutes dim ht
  refine ⟨?_,?_,?_,⟨?_,h.for_row dim _ hq ht⟩,?_⟩
  · ipra_derive [p,ig]
    exact select_integer p.andE₁ ig
  · ipra_derive [p,nz]
    exact select_weight G p nz
  · ipra_derive [p,cap]
    exact select_entries p.andE₁ cap
  · intro k l hk hl
    obtain ⟨w,u,v,pair,_⟩ := h.for_place dim (pw X (n*q)) hi hj hk hl
    exact ⟨w,u,v,pair⟩
  · intro k l hk hl
    obtain ⟨w,u,v,pair,alt⟩ := h.for_place dim (pw X (n*q)) hi hj hk hl
    rcases alt with same | rfl
    · exact .inl same
    · exact .inr ⟨u,v,pair⟩

#print axioms PlaceRows.stacked.peak_layout

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
