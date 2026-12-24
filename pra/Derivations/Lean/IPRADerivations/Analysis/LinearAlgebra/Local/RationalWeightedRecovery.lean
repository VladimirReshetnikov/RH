import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceWeights
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceDetection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSizeProduct

/-! # Recovering arbitrary integral columns from weighted rows -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalColumnHeight (height lower_of_recovery)
open RationalIntegralBlocks (integerRect)

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {p : OrderProgram}
variable {n q F s R Q L Δ C v : PTm 1}

/-- The decoder may use a different matrix, even a rectangular one. -/
theorem WeightedPlaces.recovery (a : WeightedPlaces M x g n q F p.d s)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (recov : g.recovers M x p n q R)
    (iv : integerRect v p.d one ∈ theory M x) :
    le (R * height v p.d) (two * imageHeight F p.d p.d v) ∈ theory M x := by
  obtain ⟨A,T,E,m,B,D,S,cover,eq,dec,err,pos,room⟩ := recov
  obtain ⟨i,j,hi,hj,hit⟩ := g.attained v cover (ipra_fact [pos] => OrderTactics.one_le_of_mul_left pos)
  have e := (UnitColumn.identity (p := p) ord).size_pos ord
  ipra_derive [hit,eq,dec,err,pos,room,iv,e,cap := a.read i j hi hj iv]
  have low := le_trans (lower_of_recovery eq dec err pos room iv) hit
  have large := OrderTactics.one_le_of_mul_left e
  have cost := le_congr (Common.mul_one_right R) (.eqRefl _) (mul_le_mul_left R large)
  exact le_trans (mul_le_mul_right _ cost)
    (le_trans low (le_congr (one_mul _) (.eqRefl _) cap))

#print axioms WeightedPlaces.recovery

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
