import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerReduction

/-! # A uniform error for products in a power basis

Both products below the degree and those requiring one reduction have
the same error numerator, independent of the requested precision. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.GaussianRationalRoundedPower

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_symmetric)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalReciprocal (power bounded_product_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {w u v s N x y a b z C M R Q : PTm n}

theorem power_bound_below (hw : Γ ⊢[PRAAx] bounded w R one) (hR : Γ ⊢[PRAAx] le one R)
    (hs : Γ ⊢[PRAAx] lt s N) : Γ ⊢[PRAAx] bounded (power w s) (pw R N) one :=
  bounded_radius_mono_one (pw_le_pw_exp hR (le_of_lt hs)) (bounded_power_integer w R s hw)

theorem product_below_degree (C M : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hs : Γ ⊢[PRAAx] bounded (power w (u+v)) R one)
    (dxy : Γ ⊢[PRAAx] distanceBounded (qmul x y) b one Q) :
    Γ ⊢[PRAAx] distanceBounded (qmul (power w (u+v)) b)
      (qmul (qmul (power w u) x) (qmul (power w v) y)) (R*(C*C+M+one)) Q :=
  distance_symmetric _ _ _ _ hQ
    (distance_congr (scaled_product w u v x y).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hQ hs (distance_radius_mono_same hQ (le_add_left one (C*C+M)) dxy)))

theorem product_past_degree (hQ : Γ ⊢[PRAAx] le one Q)
    (e : Γ ⊢[PRAAx] u+v ≐ s+N) (hs : Γ ⊢[PRAAx] bounded (power w s) R one)
    (hx : Γ ⊢[PRAAx] bounded x C one) (hy : Γ ⊢[PRAAx] bounded y C one)
    (ha : Γ ⊢[PRAAx] bounded a M one)
    (dw : Γ ⊢[PRAAx] distanceBounded (power w N) a one Q)
    (dxy : Γ ⊢[PRAAx] distanceBounded (qmul x y) b one Q)
    (dz : Γ ⊢[PRAAx] distanceBounded (qmul a b) z one Q) :
    Γ ⊢[PRAAx] distanceBounded (qmul (power w s) z)
      (qmul (qmul (power w u) x) (qmul (power w v) y)) (R*(C*C+M+one)) Q := by
  have d := reduce_power_product hQ e hs (bounded_product_one hx hy) ha dw dxy dz
  exact distance_symmetric _ _ _ _ hQ
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) d)

#print axioms power_bound_below
#print axioms product_below_degree
#print axioms product_past_degree

end LeanProofs.IPRA.Analysis.GaussianRationalRoundedPower
