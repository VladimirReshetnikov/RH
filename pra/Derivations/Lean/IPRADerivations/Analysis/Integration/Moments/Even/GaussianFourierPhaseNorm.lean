import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhaseIncrement
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialImaginaryAxis

/-! Purely imaginary named phases have a uniform modulus bound,
independent of the radius required to compute the sampled exponential. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierPhaseNorm

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianExponentialImaginaryAxis
  (imaginary_axis_modulus)
open GaussianExponentialReference (finite_reference)
open GaussianFourierPhaseIncrement (phase)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianFourierPhasePoint (point point_bound point_imaginary)
open GaussianRadiusExponentialName (inputPrecision)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric norm_from_distance_same)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianScalarExponentialProductTail (rectangleCutoff)
open GaussianSignedNameExponentialOrder (constant_input)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A literal sample of `exp(±i A/B)` has modulus at most
`1+2/2^p`. The error has no radius factor. -/
theorem phase_norm (negative : Bool) (p R A B : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (hA : Γ ⊢[PRAAx] le A (R*B)) :
    Γ ⊢[PRAAx] bounded (phase negative p R A B) (unit p+two) (unit p) := by
  let x := point negative A B
  let K := rectangleCutoff R p
  let j := inputPrecision R p
  let U := unit p
  have hu := unit_positive (Γ := Γ) p
  have hx := point_bound negative A B R one hB (le_refl one)
    (le_congr (one_mul A).eqSymm (.eqRefl _) hA)
  have hK := GaussianExponentialReference.index_below_rectangle (Γ := Γ) R R p p (le_add_right R R) (le_refl p)
  have raw := finite_reference constantF R x p j K (constant_input x R hx) (le_refl j) hK
  have exactArg := sum_index_congr (Γ := Γ) scalarBody (Prf.eqRefl (succ K)) (constant_at j x)
  have shifted := distance_congr exactArg (.eqRefl _) (.eqRefl _) (.eqRefl _) raw
  have cap := imaginary_axis_modulus x R p hR hx (point_imaginary negative A B hB)
  have result := norm_from_distance_same hu (distance_symmetric _ _ _ _ hu shifted) cap
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by unfold unit; ipra_ring) (.eqRefl _) result

theorem phase_bound_three (negative : Bool) (p R A B : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (hA : Γ ⊢[PRAAx] le A (R*B)) :
    Γ ⊢[PRAAx] bounded (phase negative p R A B) (num 3) one := by
  have grow := mul_le_mul_right two (unit_positive (Γ := Γ) p)
  have paid : Γ ⊢[PRAAx] le ((unit p+two)*one) (num 3*unit p) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (unit p) (le_congr (one_mul two) (.eqRefl _) grow))
  exact bounded_radius_mono _ _ _ _ _ (unit_positive p) (le_refl one) paid (phase_norm negative p R A B hR hB hA)

#print axioms phase_norm
#print axioms phase_bound_three

end LeanProofs.IPRA.Analysis.GaussianFourierPhaseNorm
