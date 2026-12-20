import IPRADerivations.Analysis.Names.Arithmetic.RationalGaussianNameEmbedding
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexEndpointBudget

/-! On the real axis, a distance bound gives the two rational order
bounds with the same error. The converse uses both inequalities. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianAxisOrder

open_ipra
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalMetric (distanceBounded)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)
open RationalConvexEndpointBudget (order_of_upper upper_of_add_order)
open RationalGaussianEmbedding (embed)
open RationalGaussianNameEmbedding (distance_iff_radius distance_from_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem upper_from_axis_distance (x y C D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (near : Γ ⊢[PRAAx] distanceBounded (embed x) (embed y) C D) :
    Γ ⊢[PRAAx] rationalLE x (add y (fraction C D)) :=
  order_of_upper x y C D hD
    (RationalValueBounds.upper_of_radius _ _ _ _ ((distance_iff_radius x y C D hD).iffMp near))

theorem distance_from_orders (x y C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (forward : Γ ⊢[PRAAx] rationalLE x (add y (fraction C D)))
    (reverse : Γ ⊢[PRAAx] rationalLE y (add x (fraction C D))) :
    Γ ⊢[PRAAx] distanceBounded (embed x) (embed y) C D :=
  distance_from_radius x y C D hD (RationalValueBounds.radius_of_upper _ _ _ _
    (upper_of_add_order x y C D hD forward) (upper_of_add_order y x C D hD reverse))

#print axioms upper_from_axis_distance
#print axioms distance_from_orders

end LeanProofs.IPRA.Analysis.GaussianAxisOrder
