import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakCellEvaluation

/-! # Moving the exceptional place with the action -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (toLast_lt toLast_unique)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n q i j r X L : PTm 1}
variable {U W V : PTm 2}

theorem PeriodicAction.envelope (t : PeriodicAction M x p S n)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (h : SeedEnvelope M x (PlaceRows.orbit U W S p.d) n q p.d r X L
      (pred n) j (inst2 V j (var 0))) :
    SeedEnvelope M x (PlaceRows.orbit U W S p.d) n q p.d r X L i j (peakCell p S n q V i j) := by
  have shifted (k) := ipra_fact [hn := t.positive] => toLast_lt i k hn
  constructor
  · intro k l _ hl
    have cap := h.cap _ l (shifted k) hl
    exact ipra_fact [cap,e := t.peak_size U W V k l hi hj] => le_congr e.eqSymm (.eqRefl _) cap
  · intro k l hk hl
    rcases h.other _ l (shifted k) hl with ⟨ek,el⟩ | low
    · exact .inl ⟨ipra_fact [hn := t.positive,hi,hk,ek] => toLast_unique hn hi hk ek,el⟩
    exact .inr (ipra_fact [low,e := t.peak_size U W V k l hi hj] =>
      le_congr (congrMul (.eqRefl X) e.eqSymm) (.eqRefl _) low)

#print axioms PeriodicAction.envelope

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
