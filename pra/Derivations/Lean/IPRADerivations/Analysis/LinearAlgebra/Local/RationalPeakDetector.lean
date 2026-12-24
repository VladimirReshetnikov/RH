import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceSizeEquality

/-! # Locating the place that detects a unit -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows}
variable {n q r X L i j v R : PTm 1}

/-- Once the off-place upper bound is below the detection threshold,
the selected place must see the entire lower height bound. -/
theorem SeedEnvelope.detect (h : SeedEnvelope M x g n q p.d r X L i j v)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (unit : UnitColumn M x p v)
    (det : g.detects M x p n q R) (sep : lt L (X * R) ∈ theory M x) :
    le (R * unitSize p.d p.D v) (g.size p.d i j v) ∈ theory M x := by
  obtain ⟨k,l,hk,hl,low⟩ := det unit
  rcases h.other k l hk hl with ⟨ei,ej⟩ | off
  · exact ipra_fact [low,eq := g.size_congr p.d v ei ej] => le_congr (.eqRefl _) eq low
  ipra_derive [low,off,sep,live := unit.size_pos ord]
  have large := le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left R live)) low
  exact lt_irrefl _ _ (lt_of_lt_of_le sep (le_trans (mul_le_mul_left X large) off))

#print axioms SeedEnvelope.detect

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
