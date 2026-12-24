import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakLayout
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalWeightedCost

/-! # Basis tests at the precision required by the largest weight -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

/-- The tests common to all the seed matrices at a single precision.
J and B bound basis images and errors after division by Q. -/
structure PeakTests (M : PRAModel) (x : M.V) (p : OrderProgram) (g : PlaceRows)
    (n q r X Q R J B : PTm 1) : Prop where
  order : orderData p.E p.e p.d p.D ∈ theory M x
  dim : (p.d ≐ two*r) ∈ theory M x
  count : le one r ∈ theory M x
  scale : le one X ∈ theory M x
  denom : le one Q ∈ theory M x
  precision : le (pw X r) R ∈ theory M x
  tests : g.tests M x p n q Q (J*Q) (Q*B)
  recover : g.recovers M x p n q R

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows}
variable {n q G d r X L i j Q R J B v : PTm 1}

theorem PeakTests.weighted (a : PeakTests M x p g n q r X Q R J B)
    (h : PeakLayout M x g n q G p.d r X (J*Q) i j) :
    WeightedPlaces M x g n q (peakMatrix G X r) p.d (pw X r) :=
  h.weighted a.dim a.count (ipra_fact [ord := a.order] => ord.andE₂.andE₂.andE₂.andE₂) a.scale

theorem PeakTests.product (a : PeakTests M x p g n q r X Q R J B)
    (h : PeakLayout M x g n q G p.d r X (J*Q) i j) :
    ImageProduct M x p.E (peakMatrix G X r) p.d p.d (rowCost J B) := by
  have hr := ipra_fact [hx := a.scale,prec := a.precision] => le_trans (pw_one_le hx r) prec
  intro v w iv iw
  refine (a.weighted h).uniform_product (L₀ := J) (Δ₀ := B) a.order a.recover a.tests a.denom hr ?_ ?_ iv iw
  · ipra_derive []
    exact le_refl _
  · ipra_derive [prec := a.precision]
    exact le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_right (Q*B) prec)

#print axioms PeakTests.weighted
#print axioms PeakTests.product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
