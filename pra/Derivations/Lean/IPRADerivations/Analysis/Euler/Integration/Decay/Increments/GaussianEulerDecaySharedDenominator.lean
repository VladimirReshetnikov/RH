import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayGlobalIncrement
import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayGlobalTaylor

/-! The original rational negative exponential has uniform increment
control, including at zero and at a shared finite observation clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerDecaySharedDenominator

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayAddition (decay_point_bounded)
open GaussianEulerDecayGlobalIncrement (observation_bound product_observation)
open GaussianEulerDecayGlobalTaylor (original_decay_linear_remainder)
open GaussianEulerDecayMesh (observation observation_rescale observation_numerator_congr)
open GaussianEulerIntegrandName (decayPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_sub_cancel)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem near_zero (p a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] distanceBounded (observation a b p) qone (num 4*a*unit p+two*b) (b*unit p) := by
  let U := unit p
  let D := b*U
  let x := decayPoint a b
  have hU := unit_positive (Γ := Γ) p
  have hD := positive_product (Γ := Γ) b U hb hU
  have hB := positive_product (Γ := Γ) (b*b) U (positive_product _ _ hb hb) hU
  have compare : Γ ⊢[PRAAx] distanceBounded (observation a b p) (qadd qone x) (num 3*a*U+two*b) D := by
    have raw : Γ ⊢[PRAAx] distanceBounded (observation a b p) (qadd qone x)
        (num 3*(a*a)*U+two*(b*b)) (b*b*U) := original_decay_linear_remainder a b p hb
    have square := mul_le_mul_left a ha
    have order : Γ ⊢[PRAAx] le ((num 3*(a*a)*U+two*(b*b))*D)
        ((num 3*a*U+two*b)*(b*b*U)) := by
      unfold D
      ipra_le (3*𝔞 b*𝔞 U*𝔞 U)*sl square
    exact distance_radius_mono (observation a b p) (qadd qone x) _ _ _ _ hB hD order raw
  have xCanonical : Γ ⊢[PRAAx] GaussianRationalHorner.canonical x := GaussianRationalMetric.qnegative_canonical _
  have cancel := qadd_sub_cancel qone x xCanonical
  have linear : Γ ⊢[PRAAx] distanceBounded (qadd qone x) qone a b :=
    GaussianRationalReciprocal.bound_congr cancel.eqSymm (.eqRefl _) (.eqRefl _) (decay_point_bounded a b hb)
  have lifted : Γ ⊢[PRAAx] distanceBounded (qadd qone x) qone (a*U) D :=
    distance_radius_mono _ _ _ _ _ _ hb hD (le_congr (.eqRefl _) (by unfold D; ipra_ring) (le_refl _)) linear
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD compare lifted)

/-- Increase a nonnegative exponent by `h/b`, where `h ≤ b`. The error
is at most `8h/b + 14/2^p` at the original decay clock. -/
theorem shared_denominator_increment (p a h b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hh : Γ ⊢[PRAAx] le h b) :
    Γ ⊢[PRAAx] distanceBounded (observation (a+h) b p) (observation a b p)
      (num 8*h*unit p+num 14*b) (b*unit p) := by
  let U := unit p
  let D := b*U
  let y := observation a b p
  let z := observation h b p
  have hU := unit_positive (Γ := Γ) p
  have hD := positive_product (Γ := Γ) b U hb hU
  have rescale := (observation_rescale (a+h) b b p hb hb).eqSymm.eqTrans
    (observation_numerator_congr ((a+h)*b) (a*b+h*b) (b*b) p (by ipra_ring))
  have product := distance_congr rescale.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (product_observation p a b h b hb hb)
  have first : Γ ⊢[PRAAx] distanceBounded (observation (a+h) b p) (qmul y z) (num 10*b) D :=
    distance_radius_mono _ _ _ _ _ _ hU hD (le_congr (.eqRefl _) (by unfold D U; ipra_ring) (le_refl _)) product
  have second := distance_congr (.eqRefl _) (qmul_one_right y (GaussianRadiusExponentialName.sample_canonical _ _ _ _))
    (.eqRefl _) (.eqRefl _) (distance_mul_left_one hD (observation_bound p a b hb) (near_zero p h b hb hh))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD first second)

/-- The same linear bound holds for a larger increment, since both
observations of the original decay are uniformly bounded. -/
theorem shared_denominator_global_increment (p a h b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (observation (a+h) b p) (observation a b p)
      (num 8*h*unit p+num 14*b) (b*unit p) := by
  ipra_rcases le_total h b as small | large with [hb]
  · exact shared_denominator_increment p a h b hb small
  · let U := unit p
    let y := observation (a+h) b p
    let z := observation a b p
    let Δ := le b h :: Γ
    have both : Δ ⊢[PRAAx] distanceBounded y z (num 4) one :=
      distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (one_mul one)
        (GaussianRationalReciprocal.bounded_difference y z two one two one (le_refl one) (le_refl one)
          (observation_bound p (a+h) b hb) (observation_bound p a b hb))
    have order : Δ ⊢[PRAAx] le (num 4*(b*U)) ((num 8*h*U+num 14*b)*one) := by
      ipra_le (4*𝔞 U)*sl large+4*𝔞 h*𝔞 U+14*𝔞 b
    exact distance_radius_mono y z _ _ _ _ (le_refl one) (positive_product _ _ hb (unit_positive p)) order both

#print axioms shared_denominator_global_increment
#print axioms shared_denominator_increment

end LeanProofs.IPRA.Analysis.GaussianEulerDecaySharedDenominator
