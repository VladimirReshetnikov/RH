import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceError
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacePrefixStart

/-! # From row tests to the hypotheses for the orbit product -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n q i j r X L : PTm 1}
variable {U W V : PTm 2}
variable {Q R J B c : PTm 1}

/-- Test the original rows once. The comparison and all upper bounds
for the orbit use these same rows and the same denominator. -/
theorem PeakTests.estimate (a : PeakTests M x p (PlaceRows.orbit U W S p.d) n q (n*q) X Q R J B)
    (t : PeriodicAction M x p S n) (A : PTm 2)
    (h : ∀ j, lt j q ∈ theory M x →
      PeakLayout M x (PlaceRows.orbit U W S p.d) n q (inst2 A j (var 0)) p.d (n*q) X (J*Q) (pred n) j)
    (hc : le one c ∈ theory M x) (e : le (unitSize p.d p.D p.e) c ∈ theory M x)
    (jac : le (two * J) c ∈ theory M x) (peak : le (peakConstant p J B) c ∈ theory M x)
    (eq : (Q ≐ c*R) ∈ theory M x)
    (prec : le (pw X (n*q) * (two*two*B) * c * pw (c*c*pw X (pred (n*q))) (n*q)) Q ∈ theory M x) :
    OrbitEstimate M x p S n q (peakFamily p A X (n*q)) (PlaceRows.orbit U W S p.d)
      c X (c*c*pw X (pred (n*q))) Q (two*two*B) R (peakConstant p J B * Q) := by
  obtain ⟨units,bounds⟩ := a.orbit t A h
  let g := PlaceRows.orbit U W S p.d
  have hr := ipra_fact [hx := a.scale,pr := a.precision] => le_trans (pw_one_le hx _) pr
  have hu := ipra_fact [hc,hq := a.denom] => Common.one_le_mul _ _ hc hq
  have cmp := g.linear_comparison a.order a.denom hr hu jac a.tests (g.detection a.recover)
  have factor := ipra_fact [peak] => mul_le_mul_right Q peak
  refine ⟨t,units,cmp,bounds,hc,a.scale,?_,e,factor,?_,prec⟩
  · ipra_derive [hc,hx := a.scale]
    exact Common.one_le_mul _ _ (Common.one_le_mul _ _ hc hc) (pw_one_le hx _)
  · ipra_derive [factor,eq]
    exact le_trans (mul_le_mul_right _ factor) (Order.le_of_eq
      ((congrMul (congrMul (.eqRefl _) eq) (.eqRefl _)).eqTrans (by ipra_ring)))

#print axioms PeakTests.estimate

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
