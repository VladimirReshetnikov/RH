import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Names.Approximation.GaussianSampleRadius
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialSampleBounds
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianSignedNameExponentialOrder
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPhasePoint

/-! The named imaginary exponential has the exact linearized phase on
each compact rational cell. The phase frequency can be supplied through
the numerator and the common denominator of the cell endpoints. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierPhaseIncrement

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCyclicExponentialSamples (sampleBound exponential_bound)
open GaussianExponentialAddition (same_precision)
open GaussianExponentialLinearRemainder (original_constant_exponential_linear_remainder)
open GaussianExponentialRadiusIndependence (independent_radii_proper same_input_precision)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameArithmetic (addF addData multiplyF multiplyData multiplyModulus)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianNameRingLaws (multiply_sample_error)
open GaussianNamedGammaHalfShift (constant_sum)
open GaussianFourierPhasePoint (point point_add point_bound)
open GaussianRadiusExponentialName (nameF data input sample name_regular)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_radius_mono_same distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul qadd positive_product ofGaussian_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone)
open GaussianSignedNameExponentialOrder (constant_input)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The named observation of `exp(±i A/B)` at radius `R`. -/
def phase (negative : Bool) (p R A B : PTm n) : PTm n := sample constantF R p (point negative A B)

private theorem constant_exponential_add (R x y z p : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hx : Γ ⊢[PRAAx] input constantF R x) (hy : Γ ⊢[PRAAx] input constantF R y)
    (hz : Γ ⊢[PRAAx] input constantF R z) (add : Γ ⊢[PRAAx] qadd x y ≐ z) :
    Γ ⊢[PRAAx] distanceBounded (sample constantF R p z)
      (qmul (sample constantF R p x) (sample constantF R p y)) (num 4*sampleBound R+num 9) (unit p) := by
  let f := nameF constantF
  let a := data R x
  let b := data R y
  let U := unit p
  let P := ap2 (multiplyF f f) p (multiplyData f f a b)
  let S := ap2 (nameF (addF constantF constantF)) p (data (R+R) (addData x y))
  let C := sampleBound R
  have hU := unit_positive (Γ := Γ) p
  have added := independent_radii_proper (addF constantF constantF) constantF (R+R) R (addData x y) z
    (GaussianExponentialReference.add_input constantF constantF R x y hx hy) hz (constant_sum x y z add)
  have endpoint : Γ ⊢[PRAAx] distanceBounded (sample constantF R p z) S two U :=
    distance_symmetric _ _ _ _ hU (cross_diagonal_at p added)
  have toProduct : Γ ⊢[PRAAx] distanceBounded S P two U :=
    distance_symmetric _ _ _ _ hU (same_precision constantF constantF R x y p hR hx hy)
  have direct := multiply_sample_error f f a b p (name_regular constantF R x hx) (name_regular constantF R y hy)
  have capX := GaussianSampleRadius.radius_le f a C (exponential_bound constantF R x zero hx)
  have capY := GaussianSampleRadius.radius_le f b C (exponential_bound constantF R y zero hy)
  have cap : Γ ⊢[PRAAx] le (multiplyModulus f f a b+one) (num 4*C+num 5) := by
    unfold multiplyModulus
    exact le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_right one (add_le_add₂ capX capY))
  have error := distance_radius_mono_same hU cap direct
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ P _ _ _ U hU (distance_triangle_same _ S _ _ _ U hU endpoint toProduct) error)

/-- With a fixed radius covering the endpoints, the actual phase
increment is its exact linear term plus a quadratic and a dyadic error. -/
theorem original_phase_linear_increment (negative : Bool) (p R A E B : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B)
    (cap : Γ ⊢[PRAAx] le (A+E) (R*B)) (small : Γ ⊢[PRAAx] le E B) :
    let S := sampleBound R
    Γ ⊢[PRAAx] distanceBounded (phase negative p R (A+E) B)
      (qmul (phase negative p R A B) (qadd qone (point negative E B)))
      (S*(E*E)*unit p+(num 6*S+num 9)*(B*B)) (B*B*unit p) := by
  intro S
  let a := point negative A B
  let e := point negative E B
  let z := point negative (A+E) B
  let U := unit p
  let D := B*B
  let V := D*U
  let hU := unit_positive (Γ := Γ) p
  have hD := positive_product (Γ := Γ) _ _ hB hB
  have hV := positive_product (Γ := Γ) _ _ hD hU
  have aCap := le_trans (le_add_right A E) cap
  have eCap := le_trans (le_add_left E A) cap
  have ha := constant_input a R (point_bound negative A B R one hB (le_refl one)
    (le_congr (one_mul A).eqSymm (.eqRefl _) aCap))
  have he := constant_input e R (point_bound negative E B R one hB (le_refl one)
    (le_congr (one_mul E).eqSymm (.eqRefl _) eCap))
  have hz := constant_input z R (point_bound negative (A+E) B R one hB (le_refl one)
    (le_congr (one_mul _).eqSymm (.eqRefl _) cap))
  have additive := constant_exponential_add R a e z p hR ha he hz (point_add negative A B E hB)
  have eUnit := constant_input e one (point_bound negative E B one one hB (le_refl one)
    (le_congr (one_mul E).eqSymm (one_mul B).eqSymm small))
  have approx := same_input_precision constantF R one e p he eUnit
  have localStep := original_constant_exponential_linear_remainder e E B p hB small
    (point_bound negative E B E B hB hB (le_congr (mul_comm E B) (.eqRefl _) (le_refl (E*B))))
    (ofGaussian_canonical _ B hB)
  have near := distance_mul_left_one hU (exponential_bound constantF R a p ha) approx
  have linear := distance_mul_left_one hD (exponential_bound constantF R a p ha) localStep
  have first := distance_triangle_same _ _ _ _ _ U hU additive near
  have both := GaussianRationalDistanceOrder.distance_triangle_common_factor _ _ _ _ one _ D U
    (le_refl one) hD hU
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (one_mul U).eqSymm first)
    (distance_radius_mono _ _ (S*(E*E)) D (S*(E*E)*U) V hD hV
      (le_of_eq_add (d := zero) (by dsimp only [V]; ipra_ring)) linear)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [V, D]; ipra_ring)
    (by dsimp only [V, D]; ipra_ring) both

#print axioms original_phase_linear_increment

end LeanProofs.IPRA.Analysis.GaussianFourierPhaseIncrement
