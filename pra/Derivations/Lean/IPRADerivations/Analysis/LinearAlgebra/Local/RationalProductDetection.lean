import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInverseHeight
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlacePeakLower
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PlaceProductUpper

/-! # From a product estimate to both required lower bounds -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalColumnHeight (height)
open RationalGaugeMinimum (stepBound)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w I : PTm 1}
variable {g : PlaceRows} {n q r X L i j Q R c D H : PTm 1}
variable {A : PTm 1}

def inverseCost (p : OrderProgram) (H : PTm 1) :=
  factor p.d p.D * stepBound p.d H (height p.e p.d)

def productFactor (p : OrderProgram) (H c : PTm 1) := two * two * c * c * inverseCost p H

/-- The same estimate for w supplies an upper bound before bounding
the inverse, and a lower bound on the peak afterwards. -/
theorem SeedEnvelope.product_upper (h : SeedEnvelope M x g n q p.d r X L i j v)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (hx : le one X ∈ theory M x) (hr : le one r ∈ theory M x) (cost : le L (c*Q) ∈ theory M x)
    (cap : le (pw X r * g.size p.d i j w) (A * (Q + r * X * g.size p.d i j v)) ∈ theory M x) :
    le (g.size p.d i j w) (A * (one + r*c) * Q) ∈ theory M x := by
  ipra_derive [hx,hr,cost,cap,seed := h.cap i j hi hj]
  exact PlaceProductUpper.upper hx hr (le_trans seed (mul_le_mul_right _ cost)) cap

theorem SeedEnvelope.lower_bounds (h : SeedEnvelope M x g n q p.d r X L i j v)
    (a : UnitColumn M x p v) (b : UnitColumn M x p w)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (cmp : PlaceComparison M x p n q (gaussianSizes (g.read p.d) Q R (c*Q) (Q*D)))
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x)
    (hx : le one X ∈ theory M x) (hr : le one r ∈ theory M x)
    (sep : lt L (X * R) ∈ theory M x) (eq : (Q ≐ c*R) ∈ theory M x)
    (heightCap : le (unitSize p.d p.D w) H ∈ theory M x)
    (room : le (two * D * H * inverseCost p H) R ∈ theory M x)
    (scale : le (two * productFactor p H c * A) X ∈ theory M x)
    (cap : le (pw X r * g.size p.d i j w) (A * (Q + r * X * g.size p.d i j v)) ∈ theory M x) :
    le Q (productFactor p H c * g.size p.d i j w) ∈ theory M x ∧
      le (Q * pw X (pred r)) (two * productFactor p H c * A * r * g.size p.d i j v) ∈ theory M x := by
  have det : g.detects M x p n q R := by
    intro y unit
    have large := cmp.large unit
    simp only [PlaceRows.size_at] at large
    exact large
  have low := a.place_lower b ord cmp hi hj (h.detect ord a det sep) eq
    heightCap (b.inverse_height ord heightCap) room
  exact ⟨low,ipra_fact [hx,hr,scale,low,cap] => PlacePeakLower.high hx hr scale low cap⟩

#print axioms SeedEnvelope.product_upper
#print axioms SeedEnvelope.lower_bounds

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
