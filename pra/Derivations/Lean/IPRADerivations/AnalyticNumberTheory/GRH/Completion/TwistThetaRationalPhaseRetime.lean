import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFrozenSpatialQuadrature

/-! The frozen Fourier phase can use the radius of the original
quadrature while preserving its rational argument and time clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRationalPhaseRetime

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianFourierDriftFactorization (point_scale)
open GaussianFourierPhaseIncrement (phase)
open GaussianFourierPhasePoint (point point_bound)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianRadiusExponentialName (input bounded_samples_at)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaGaussianSchedule (piDenominator piNumerator pi_guard)
open TwistThetaPiFrozenArgument (frozen frozen_readback frozen_input scaleRadius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem exact_frozen_phase (negative : Bool) (h A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] frozen h (point negative A B) ≐ point negative (A*piNumerator h) (B*piDenominator h) := by
  have hD := (pi_guard (Γ := Γ) h).andE₁
  exact (frozen_readback h (point negative A B)).eqTrans
    ((qmul_congr (.eqRefl _) (fraction_is_radius_point (piNumerator h) (piDenominator h) hD).eqSymm).eqTrans
      (point_scale negative A B (piNumerator h) (piDenominator h) hB hD))

theorem frozen_rational_phase_input (negative : Bool) (h A B T x : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] le A (T*B)) : Γ ⊢[PRAAx] input constantF (scaleRadius T x)
      (point negative (A*piNumerator h) (B*piDenominator h)) := by
  let z := point negative A B
  let w := frozen h z
  let R := scaleRadius T x
  have hz := point_bound negative A B T one hB (le_refl one) (le_congr (one_mul A).eqSymm (.eqRefl _) cap)
  have original := frozen_input T z x h hz
  have obs := bounded_samples_at constantF R w zero original.andE₂
  have actual := bound_congr ((constant_at zero w).eqTrans (exact_frozen_phase negative h A B hB))
    (.eqRefl _) (.eqRefl _) obs
  exact GaussianSignedNameExponentialOrder.constant_input _ R actual

/-- The original frozen phase and the quadrature's phase differ by
at most two units at a common evaluation clock. -/
theorem rational_phase_retime (negative : Bool) (q h A B T x S : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] le A (T*B))
    (phaseCap : Γ ⊢[PRAAx] le (A*piNumerator h) (S*(B*piDenominator h))) :
    Γ ⊢[PRAAx] distanceBounded (phase negative q (scaleRadius T x) (A*piNumerator h) (B*piDenominator h))
      (phase negative q S (A*piNumerator h) (B*piDenominator h)) two (unit q) := by
  let a := A*piNumerator h
  let b := B*piDenominator h
  let z := point negative a b
  have hb := positive_product (Γ := Γ) _ _ hB (pi_guard h).andE₁
  have first := frozen_rational_phase_input negative h A B T x hB cap
  have second := GaussianSignedNameExponentialOrder.constant_input z S
    (point_bound negative a b S one hb (le_refl one) (le_congr (one_mul a).eqSymm (.eqRefl _) phaseCap))
  exact cross_diagonal_at q (GaussianArctangentExponentialPeriod.same_exp_different_radius constantF (scaleRadius T x) S z first second)

#print axioms rational_phase_retime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRationalPhaseRetime
