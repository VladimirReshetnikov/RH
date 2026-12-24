import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitPowerProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitPowerHeight
import IPRADerivations.Core.ScaledDescent

/-! # One step of descent along a bounded power -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {v w C D E r : PTm 1}

/-- Multiplication by v contracts size up to an error measured after multiplication by y. -/
def UnitContraction (M : PRAModel) (x : M.V) (p : OrderProgram) (v y C D : PTm 1) : Prop :=
  ∀ {z}, UnitColumn M x p z →
    le (two * C * unitSize p.d p.D (algMul p.E p.d v z))
      (unitSize p.d p.D z + D * unitSize p.d p.D (algMul p.E p.d z y)) ∈ theory M x

/-- At z = v^i w, testing with y = w⁻¹ leaves just the bounded power v^i. -/
theorem UnitContraction.step (h : UnitContraction M x p v (unitInverse p.E p.e p.d w) C D)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) (a : UnitColumn M x p v)
    (b : UnitColumn M x p w) (cap : le (unitSize p.d p.D v) E ∈ theory M x)
    (large : lt (D * (pw E r * unitSize p.d p.D p.e)) (unitSize p.d p.D w) ∈ theory M x)
    {i : PTm 1} (hi : le i r ∈ theory M x)
    (hz : le (unitSize p.d p.D (powerTimes p.E p.e p.d v w i))
      (unitSize p.d p.D w) ∈ theory M x) :
    lt (C * unitSize p.d p.D (powerTimes p.E p.e p.d v w (succ i)))
      (unitSize p.d p.D w) ∈ theory M x := by
  ipra_derive [hi,hz,large,cap,ineq := h (a.pow_mul b ord i),pos := a.size_pos ord,
    succEq := a.pow_mul_succ b ord i,cancel := a.pow_mul_cancel b ord i,
    bound := a.power_upper ord i]
  have limit := le_trans (pw_le_pw i cap) (pw_le_pw_exp (le_trans pos cap) hi)
  refine lt_congr (congrMul (.eqRefl _) succEq.eqSymm) (.eqRefl _)
    (ScaledDescent.descend ineq hz ?_ large)
  exact le_congr cancel.eqSymm (.eqRefl _) (le_trans bound (mul_le_mul_right _ limit))

#print axioms UnitContraction.step

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
