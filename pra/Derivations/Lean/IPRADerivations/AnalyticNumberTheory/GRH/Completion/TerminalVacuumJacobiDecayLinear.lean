import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayGlobalIncrement
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Local linearization of the original finite Gaussian observation at
both signs of a small radial step. Zero starting times and zero steps
are included so the same estimate applies to the Jacobi band. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.TerminalVacuumJacobiDecayLinear

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayAddition (decay_point_bounded original_decay_linear_remainder)
open GaussianEulerDecayGlobalIncrement (product_observation observation_bound)
open GaussianEulerDecayMesh (observation observation_numerator_congr observation_rescale)
open GaussianEulerIntegrandName (decayPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone)
open MetricTactics (bounded_difference_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- In the linearization error, the quadratic term keeps the radius
of the actual earlier sample. The finite product error is paid separately. -/
theorem increasing_step_weighted (p a h b R S : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (small : Γ ⊢[PRAAx] le h b)
    (hS : Γ ⊢[PRAAx] le one S) (weight : Γ ⊢[PRAAx] bounded (observation a b p) R S) :
    Γ ⊢[PRAAx] distanceBounded (observation (a+h) b p)
      (qmul (observation a b p) (qadd qone (decayPoint h b)))
      (R*(h*h*unit p+two*(b*b))+S*(num 10*(b*b))) (S*((b*b)*unit p)) := by
  let D := b*b
  let U := unit p
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hb hb
  have hU := unit_positive (Γ := Γ) p
  have hDU := Common.one_le_mul _ _ hD hU
  have sum := (observation_numerator_congr (a*b+h*b) ((a+h)*b) D p (by ipra_ring)).eqTrans
    (observation_rescale (a+h) b b p hb hb)
  have folded := distance_congr sum (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (product_observation p a b h b hb hb)
  have extra := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm U D) (distance_radius_scale hU hD folded)
  have product := distance_congr (.eqRefl _) (.eqRefl _) (mul_comm _ _) (mul_comm _ _)
    (distance_radius_scale hDU hS extra)
  have lin := distance_mul_left hS hDU weight
    (original_decay_linear_remainder h b p hb small)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold D; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (Common.one_le_mul _ _ hS hDU) product lin)

theorem increasing_step (p a h b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (small : Γ ⊢[PRAAx] le h b) :
    Γ ⊢[PRAAx] distanceBounded (observation (a+h) b p)
      (qmul (observation a b p) (qadd qone (decayPoint h b)))
      (two*(h*h)*unit p+num 14*(b*b)) ((b*b)*unit p) :=
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (one_mul _)
    (increasing_step_weighted p a h b two one hb small (le_refl one) (observation_bound p a b hb))

/-- Reversing the step keeps the smaller-time sample's radius in
the quadratic term. -/
theorem decreasing_step_weighted (p a h b R S : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (small : Γ ⊢[PRAAx] le h b)
    (hS : Γ ⊢[PRAAx] le one S) (weight : Γ ⊢[PRAAx] bounded (observation a b p) R S) :
    Γ ⊢[PRAAx] distanceBounded (observation a b p)
      (qmul (observation (a+h) b p) (qsub qone (decayPoint h b)))
      (R*(num 3*(h*h)*unit p+num 4*(b*b))+S*(num 20*(b*b))) (S*((b*b)*unit p)) := by
  let D := b*b
  let U := unit p
  let X := observation a b p
  let Y := observation (a+h) b p
  let s := decayPoint h b
  let G := qsub qone s
  let L := qmul X (qadd qone s)
  let W := qmul L G
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hb hb
  have hU := unit_positive (Γ := Γ) p
  have hDU := Common.one_le_mul _ _ hD hU
  have hSDU := Common.one_le_mul _ _ hS hDU
  have sBound := decay_point_bounded h b hb
  have sUnit := GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hb (le_refl one)
    (le_congr (Common.mul_one_right h).eqSymm (one_mul b).eqSymm small) sBound
  have oneBound := GaussianRationalReciprocal.qone_bounded (Γ := Γ)
  have gBound := bounded_difference_same (le_refl one) oneBound sUnit
  have drift := distance_congr (qmul_commutative G Y) (qmul_commutative G L) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hSDU gBound (increasing_step_weighted p a h b R S hb small hS weight))
  have square := bounded_product _ _ _ _ _ _ hb hb sBound sBound
  have moment := bounded_product _ _ _ _ _ _ hS hD weight square
  have localBound : Γ ⊢[PRAAx] distanceBounded X W (R*(h*h)) (S*D) :=
    bound_congr (by unfold W L G; ipra_gauss_eq) (.eqRefl _) (.eqRefl _) moment
  have raised := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (mul_assoc S D U) (distance_radius_scale (Common.one_le_mul _ _ hS hD) hU localBound)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hSDU raised (distance_symmetric _ _ _ _ hSDU drift))

/-- The unit-denominator bound follows from the uniform Gaussian cap. -/
theorem decreasing_step (p a h b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (small : Γ ⊢[PRAAx] le h b) :
    Γ ⊢[PRAAx] distanceBounded (observation a b p)
      (qmul (observation (a+h) b p) (qsub qone (decayPoint h b)))
      (num 6*(h*h)*unit p+num 28*(b*b)) ((b*b)*unit p) :=
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (one_mul _)
    (decreasing_step_weighted p a h b two one hb small (le_refl one) (observation_bound p a b hb))

#print axioms increasing_step_weighted
#print axioms decreasing_step_weighted
#print axioms increasing_step
#print axioms decreasing_step

end LeanProofs.IPRA.Analysis.TerminalVacuumJacobiDecayLinear
