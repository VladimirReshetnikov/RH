import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowComparison

/-! # Comparing evaluations with a linear error coefficient -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {n q Q R U η η' c J B : PTm 1}

theorem PlaceComparison.weaken_error {g : PTm 4}
    (h : PlaceComparison M x p n q (gaussianSizes g Q R U η))
    (inc : le η η' ∈ theory M x) :
    PlaceComparison M x p n q (gaussianSizes g Q R U η') := by
  have weaken {a b v w : PTm 1} (bound : le a (b + η * v * w) ∈ theory M x) :
      le a (b + η' * v * w) ∈ theory M x := by
    ipra_derive [bound,inc]
    exact le_trans bound (add_le_add_left b (mul_le_mul_right w (mul_le_mul_right v inc)))
  refine ⟨h.scale,h.lower,h.upper,h.small,h.large,?_,?_⟩
  · intro v w i j a b hi hj
    exact weaken (h.product a b hi hj)
  · intro v w i j a b hi hj
    exact weaken (h.factors a b hi hj)

/-- Normalize the product error by placing the denominator first. -/
theorem PlaceRows.linear_comparison (g : PlaceRows)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hq : le one Q ∈ theory M x) (hr : le one R ∈ theory M x) (hu : le one (c * Q) ∈ theory M x)
    (cap : le (two * J) c ∈ theory M x)
    (tests : g.tests M x p n q Q (J * Q) (Q * B)) (low : g.detects M x p n q R) :
    PlaceComparison M x p n q (gaussianSizes (g.read p.d) Q R (c * Q) (Q * (two * two * B))) := by
  have upper : le (two * (J * Q)) (c * Q) ∈ theory M x := by
    ipra_derive [cap]
    exact le_congr (mul_assoc _ _ _) (.eqRefl _) (mul_le_mul_right Q cap)
  apply (g.comparison ord hq hr hu upper tests low).weaken_error
  ipra_derive []
  exact le_congr (.eqRefl _) (by ipra_ring) (le_refl _)

#print axioms PlaceComparison.weaken_error
#print axioms PlaceRows.linear_comparison

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
