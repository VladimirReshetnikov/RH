import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceSizeEquality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakGapBound
import IPRADerivations.Foundations.FiniteSetExponential

/-! # Locating the exceptional factor in a flattened array of peaks -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cellBox_at)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_eta)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows}
variable {S n q r X L i j k : PTm 1} {V : PTm 2}

theorem SeedEnvelope.at_flat
    (h : SeedEnvelope M x g n q p.d r X L (quo k q) (rem k q)
      (peakCell p S n q V (quo k q) (rem k q)))
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    let e := peakCell p S n q V (quo k q) (rem k q)
    ((k ≐ i*q+j) ∈ theory M x ∧
      (g.size p.d i j e ≐ g.size p.d i j (peakCell p S n q V i j)) ∈ theory M x) ∨
      le (X * g.size p.d i j e) L ∈ theory M x := by
  intro e
  rcases h.other i j hi hj with ⟨ei,ej⟩ | off
  · refine .inl ⟨?_,g.size_matEq i j ?_⟩
    · ipra_derive [ei,ej,hj]
      have hq := Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)
      exact (pair_eta hq k).eqTrans (congrAdd (congrMul ei.eqSymm (.eqRefl q)) ej.eqSymm)
    · unfold e
      apply orbitMonomial_congr
      intro a b _ _
      rw [cellBox_at,cellBox_at]
      ipra_derive [ei,ej]
      exact congrMul (Common.congrEqb ei.eqSymm (.eqRefl a)) (Common.congrEqb ej.eqSymm (.eqRefl b))
  · exact .inr off

#print axioms SeedEnvelope.at_flat

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
