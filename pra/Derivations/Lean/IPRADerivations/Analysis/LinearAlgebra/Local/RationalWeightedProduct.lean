import IPRADerivations.Analysis.LinearAlgebra.Local.RationalWeightedRecovery
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianIntegralProduct
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.WeightedProductBudget

/-! # Controlling a product through a weighted evaluation at one place -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {p : OrderProgram}
variable {n q F s R Q L Δ C v : PTm 1}

/-- Charge the multiplication error to the height recovered from the
unweighted evaluations. Only this error is amplified by the maximum weight. -/
theorem WeightedPlaces.image_product (a : WeightedPlaces M x g n q F p.d s)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (recov : g.recovers M x p n q R)
    (tests : g.tests M x p n q Q L Δ) (hq : le one Q ∈ theory M x) (hr : le one R ∈ theory M x)
    (fit : le (two*two*two*L*R + two*s*(two*two*Δ*p.d)) (Q*R*p.d*C) ∈ theory M x) :
    ImageProduct M x p.E F p.d p.d C := by
  intro v w iv iw
  have iz := ipra_fact [ord,iv,iw] => integer_product ord.andE₂.andE₁ iv iw
  obtain ⟨i,j,t,hi,hj,small,read,hit⟩ := a.hit iz
  have test := tests i j hi hj
  have prod := test.integral_product ord iv iw
  have second := RationalRowEvaluation.basis_bound test.realRow test.imagRow test.bound iw
  have low := a.recovery ord recov iv
  ipra_derive [hq,hr,prod,first := read iv,second,small,low,fit,hit]
  have bound := WeightedProductBudget.bound hq hr prod first second small low fit
  exact le_congr (.eqRefl _) (by ipra_ring) (le_trans hit bound)

#print axioms WeightedPlaces.image_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
