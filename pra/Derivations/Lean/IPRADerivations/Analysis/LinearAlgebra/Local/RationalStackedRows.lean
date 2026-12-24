import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackedPair

/-! # Locating each row in a pair of evaluation coordinates -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory decode_pair decode_rectangle)
open RationalElementaryMatrices (swapIdx_lt)
open RationalPairExchange (stack)

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {n q G d s b t i j k l : PTm 1}

/-- No row of the exchanged matrix is left outside the place bounds. -/
theorem PlaceRows.stacked.for_row (h : g.stacked M x n q G d)
    (dim : (d ≐ two*(n*q)) ∈ theory M x) (s : PTm 1)
    (hq : le one q ∈ theory M x) (ht : lt t (n*q) ∈ theory M x)
    (a : PTm 1) (ha : lt a d ∈ theory M x) :
    ∃ i j w u v, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧
      PlacedPair M x g (stack G d t) d two (two*pred (n*q)) s i j w u v ∧
      ((a ≐ u) ∈ theory M x ∨ (a ≐ v) ∈ theory M x) := by
  obtain ⟨b,hb,which⟩ := decode_pair dim ha
  have range := ipra_fact [ht,hb] => swapIdx_lt zero t b (n*q)
    (le_trans (Common.one_le_succ _) ht) ht hb
  obtain ⟨i,j,hi,hj,hit⟩ := decode_rectangle range hq
  obtain ⟨w,u,v,p,eu,ev,_⟩ := h.placed dim s hi hj hb hit
  refine ⟨i,j,w,u,v,hi,hj,p,?_⟩
  exact which.imp (fun e => ipra_fact [e,eu] => e.eqTrans eu.eqSymm)
    (fun e => ipra_fact [e,ev] => e.eqTrans ev.eqSymm)

#print axioms PlaceRows.stacked.for_row

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
