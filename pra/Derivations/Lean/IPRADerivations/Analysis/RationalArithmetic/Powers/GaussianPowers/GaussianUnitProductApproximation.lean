import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalProductApproximation

/-! # Approximating a product whose first factor is in the unit disk

There are three errors, one per factor and one from forming the
product. Only the approximation of the second factor needs a radius. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianUnitProductApproximation

open_ipra
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one distance_mul_right_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y s t z H D : PTm n}

def precision (H D : PTm n) := (H+two)*D

ipra_subst precision

theorem positive (H : PTm n) (hd : Γ ⊢[PRAAx] le one D) : Γ ⊢[PRAAx] le one (precision H D) :=
  Common.one_le_mul _ _ (le_trans Common.one_le_two (le_add_left _ _)) hd

theorem approximate (hd : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] bounded s one one)
    (hy : Γ ⊢[PRAAx] bounded y H one)
    (dx : Γ ⊢[PRAAx] distanceBounded x s one (precision H D))
    (dy : Γ ⊢[PRAAx] distanceBounded y t one (precision H D))
    (dz : Γ ⊢[PRAAx] distanceBounded z (qmul x y) one (precision H D)) :
    Γ ⊢[PRAAx] distanceBounded z (qmul s t) one D := by
  have p := positive H hd
  have a := distance_mul_right_one p hy dx
  have b := distance_mul_left_one p hs dy
  refine distance_radius_mono _ _ (one+H*one+one*one) _ _ _ p hd ?_ ?_
  · unfold precision
    exact le_of_eq_add (d := zero) (by ipra_ring)
  · ipra_metric_chain [dz,a,b] with [p]

#print axioms subst_precision
#print axioms positive
#print axioms approximate

end LeanProofs.IPRA.Analysis.GaussianUnitProductApproximation
