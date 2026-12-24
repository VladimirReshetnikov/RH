import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianPlaces

/-! # Product comparison on all units from a basis test -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {n q Q R U L Δ : PTm 1}

/-- The basis checks give the upper and both multiplication estimates.
The remaining lower comparison says that these rows detect height. -/
theorem PlaceRows.comparison (g : PlaceRows)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (hq : le one Q ∈ theory M x) (hr : le one R ∈ theory M x) (hu : le one U ∈ theory M x)
    (cap : le (two * L) U ∈ theory M x)
    (tests : g.tests M x p n q Q L Δ) (low : g.detects M x p n q R) :
    PlaceComparison M x p n q (gaussianSizes (g.read p.d) Q R U (two * two * Δ)) := by
  apply gaussian_comparison _ hq hr hu
  · intro v i j a hi hj
    rw [g.read_at]
    ipra_derive [h := (tests i j hi hj).upper ord a,cap]
    exact le_trans h (mul_le_mul_right _ cap)
  · simp only [g.read_at]
    exact low
  · intro v w i j a b hi hj
    simp only [g.read_at]
    exact (tests i j hi hj).product ord a b

#print axioms PlaceRows.comparison

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
