import IPRADerivations.Analysis.LinearAlgebra.Local.RationalWeightedProduct

/-! # A uniform product bound for approximate coordinates -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {g : PlaceRows} {p : OrderProgram}
variable {n q F s R Q L Δ C v : PTm 1}
variable {L₀ Δ₀ : PTm 1}

def rowCost {n : ℕ} (L₀ Δ₀ : PTm n) := two * two * two * (L₀ + Δ₀)

ipra_subst rowCost

/-- The cost in the product inequality is independent of the weight
provided the precision absorbs the weighted basis error. -/
theorem WeightedPlaces.uniform_product (a : WeightedPlaces M x g n q F p.d s)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (recov : g.recovers M x p n q R)
    (tests : g.tests M x p n q Q L Δ) (hq : le one Q ∈ theory M x) (hr : le one R ∈ theory M x)
    (large : le L (L₀*Q) ∈ theory M x) (err : le (s*Δ) (Δ₀*Q*R) ∈ theory M x) :
    ImageProduct M x p.E F p.d p.d (rowCost L₀ Δ₀) := by
  apply a.image_product ord recov tests hq hr
  exact ipra_fact [large,err,ord] => WeightedProductBudget.fit large err ord.andE₂.andE₂.andE₂.andE₂

#print axioms WeightedPlaces.uniform_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
