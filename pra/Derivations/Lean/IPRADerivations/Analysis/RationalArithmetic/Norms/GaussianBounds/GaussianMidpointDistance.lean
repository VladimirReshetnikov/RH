import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds

/-! # Midpoint of two Gaussian rational weights

A direct bound on the difference gives a common comparison
point. Each endpoint uses half the original error allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radiusNumerator)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y A D : PTm n}

def midpoint (x y : PTm n) := qmul (radiusPoint one two) (qadd x y)

ipra_subst midpoint

theorem midpoint_difference (x y : PTm n) :
    Γ ⊢[PRAAx] qsub x (midpoint x y) ≐ qmul (radiusPoint one two) (qsub x y) := by
  ipra_gauss_eq using [midpoint,radiusPoint,radiusNumerator]

theorem midpoint_left (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded x y (two*A) D) :
    Γ ⊢[PRAAx] distanceBounded x (midpoint x y) A D := by
  have e := bounded_product _ (qsub x y) one two (two*A) D Common.one_le_two hd
    (radius_bounded one two Common.one_le_two) h
  exact bound_congr (midpoint_difference x y).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ Common.one_le_two hd) hd
      (le_of_eq_add (d := zero) (by ipra_ring)) e)

theorem midpoint_right (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded x y (two*A) D) :
    Γ ⊢[PRAAx] distanceBounded y (midpoint x y) A D := by
  have e : Γ ⊢[PRAAx] midpoint y x ≐ midpoint x y := by
    ipra_gauss_eq using [midpoint]
  exact GaussianRationalDistanceOrder.distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _)
    (midpoint_left hd (distance_symmetric _ _ _ _ hd h))

#print axioms midpoint_difference
#print axioms midpoint_left
#print axioms midpoint_right

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
