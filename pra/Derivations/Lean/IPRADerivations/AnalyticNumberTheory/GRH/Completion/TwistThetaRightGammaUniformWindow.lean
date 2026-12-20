import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightGammaFactor
import IPRADerivations.Analysis.Names.Approximation.GaussianSampleRadius
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-! Radius-only bounds for the ordinary Gamma cutoff and frozen Pi clock.
The same interval works on every later refinement of the strip grid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGammaUniformWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerCompactExhaustion (budget)
open GaussianEulerIntegralGammaIdentification (source)
open GaussianExponentialInverse (negative_input)
open GaussianExponentialInverseSamples (disk sample_disk)
open GaussianFastValueCut (exponent)
open GaussianGammaIntegralCutoffs (top)
open GaussianGammaReciprocalInverse (gammaF gammaData lambdaNumerator lambdaDenominator lambda_positive
  actual_gamma_observation_bound)
open GaussianNameBounds (U)
open GaussianNameRingLaws (negativeF negativeData)
open GaussianNamedRadiusExponentialFreeze (radius)
open GaussianRadiusExponentialLipschitzRate (factor)
open GaussianRationalHorner (ofGaussian ofGaussian_represents positive_product)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalReciprocal (bound_congr bounded_product)
open TwistThetaFineGammaFactor (referencePrecision rowClock)
open TwistThetaGammaFrozenCompact (timeDenominator tailIndex inverseCap)
open TwistThetaGammaPiScale (scaleF scaleData scaleSample exponentF exponentData exponentRadius exponent_input
  negativeExpF negativeExpData)
open TwistThetaOrdinaryRightGammaChart (gammaNumerator gammaDenominator gamma_source)
open TwistThetaOrdinaryRightGammaFactor (compactIndex frozenPiClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem exponent_mono {A B s t : PTm n}
    (cap : Γ ⊢[PRAAx] le A B) (clock : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (exponent A s) (exponent B t) :=
  add_le_add₂ clock (add_le_add_right two (GaussianRootScheduleOrder.binary_length_mono cap))

private theorem chart_disk (z R B A : PTm n) (hz : Γ ⊢[PRAAx] source z R B A) :
    Γ ⊢[PRAAx] bounded (ofGaussian z B) R one := by
  have disk := hz.andE₁.andE₂.andE₁
  have hB := disk.andE₁
  exact bounded_of_cleared _ _ _ _ _ hB (le_refl one) (ofGaussian_represents _ _ hB)
    (le_congr (by ipra_ring) (by ipra_ring) disk.andE₂)

def scaleCap (R : PTm n) : PTm n := disk (exponentRadius R)
def gammaCap (R A : PTm n) : PTm n := lambdaDenominator R A+two

/-- Every original sample of the Pi power scale has a radius-only norm cap. -/
theorem scale_sample_cap (p R w : PTm n) (hw : Γ ⊢[PRAAx] bounded w R one) :
    Γ ⊢[PRAAx] bounded (scaleSample R w p) (scaleCap R) one := by
  let a : PTm n := radiusPoint one two
  let x := negativeExpData R w
  let q := GaussianBoundedConstantProductName.clock p one
  have actual := GaussianBoundedConstantProductName.sample_at (Γ := Γ) negativeExpF p one a x
  have half := radius_bounded (Γ := Γ) one two Common.one_le_two
  have argument := exponent_input R w hw
  have negative := negative_input exponentF (exponentRadius R) (exponentData R w) argument
  have expBound := sample_disk (negativeF exponentF) (exponentRadius R) q
    (negativeData (exponentData R w)) negative
  have product := bounded_product a (ap2 negativeExpF q x) one two (scaleCap R) one
    Common.one_le_two (le_refl one) half expBound
  have bound := bound_congr actual.eqSymm (one_mul _) (Common.mul_one_right _) product
  exact bounded_radius_mono _ _ _ _ _ Common.one_le_two (le_refl one) (by ipra_le!) bound

/-- The Gamma observation cap uses the right-half-plane margin parameter
and the strip radius. It is uniform in the rational denominator. -/
theorem gamma_sample_cap (p z R B A : PTm n) (hz : Γ ⊢[PRAAx] source z R B A) :
    Γ ⊢[PRAAx] bounded (ap2 gammaF p (gammaData z R B A)) (gammaCap R A) one := by
  let L := lambdaDenominator R A
  let N := lambdaNumerator R one
  let Q := unit p
  have hA := hz.andE₁.andE₁
  have chart := GaussianGammaRightHalfPlane.original_right_half_plane_source z R B A
    (.andI hz.andE₂ hz.andE₁.andE₂.andE₁) hA hz.andE₁.andE₂.andE₂
  have obs := actual_gamma_observation_bound p z R B one A chart
  have hN := (lambda_positive R one A (le_refl one) hA).andE₁
  have hQ := unit_positive (Γ := Γ) p
  have hDen := positive_product N Q hN hQ
  have first := mul_le_mul_left (L*Q) hN
  have second := mul_le_mul_left (two*N) hQ
  exact bounded_radius_mono _ _ _ _ _ hDen (le_refl one)
    (le_congr (by ipra_ring) (by unfold gammaCap; ipra_ring) (add_le_add₂ first second)) obs

def inverseCapBound (R : PTm n) : PTm n := two*scaleCap R+num 5
def compactCap (s R A : PTm n) : PTm n := exponent (inverseCapBound R*budget A R) s
def scaleClockCap (s R : PTm n) : PTm n :=
  exponent R (exponent (factor (two*exponentRadius R+num 5)) s)

theorem inverse_cap_bound (z R B A : PTm n) (hz : Γ ⊢[PRAAx] source z R B A) :
    Γ ⊢[PRAAx] le (inverseCap z R B) (inverseCapBound R) := by
  let w := ofGaussian z B
  have cap := GaussianSampleRadius.radius_le scaleF (scaleData R w) (scaleCap R)
    (scale_sample_cap zero R w (chart_disk z R B A hz))
  exact le_congr (.eqRefl _) (by unfold inverseCapBound; ipra_ring) (add_le_add_right (num 3) cap)

theorem compact_cap_bound (s z R B A : PTm n) (hz : Γ ⊢[PRAAx] source z R B A) :
    Γ ⊢[PRAAx] le (tailIndex s z R B A) (compactCap s R A) :=
  exponent_mono (mul_le_mul_right (budget A R) (inverse_cap_bound z R B A hz)) (le_refl s)

theorem scale_clock_cap (s R w : PTm n) (hw : Γ ⊢[PRAAx] bounded w R one) :
    Γ ⊢[PRAAx] le (TwistThetaGammaFrozenPiScale.frozenClock s R w) (scaleClockCap s R) := by
  let f := negativeF exponentF
  let x := negativeData (exponentData R w)
  let X := exponentRadius R
  have source := negative_input exponentF X (exponentData R w) (exponent_input R w hw)
  have raw := GaussianRadiusExponentialName.bounded_samples_at f X x zero source.andE₂
  have upper := GaussianSampleRadius.radius_le f x X raw
  have cap : Γ ⊢[PRAAx] le (radius f x) (two*X+num 5) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (num 3) upper)
  have power : Γ ⊢[PRAAx] le (factor (radius f x)) (factor (two*X+num 5)) :=
    pw_le_pw_exp (by ipra_pos) cap
  exact exponent_mono (le_refl R) (exponent_mono power (le_refl s))

def kernelClockCap (s R A : PTm n) : PTm n :=
  scaleClockCap (exponent (two*gammaCap R A+two) s) R

theorem kernel_clock_cap (s z R B A : PTm n) (hz : Γ ⊢[PRAAx] source z R B A) :
    Γ ⊢[PRAAx] le (TwistThetaGammaFrozenKernel.frozenClock s z R B A) (kernelClockCap s R A) := by
  let w := ofGaussian z B
  let g := exponent (U gammaF (gammaData z R B A)) s
  let G := exponent (two*gammaCap R A+two) s
  have bound := scale_clock_cap g R w (chart_disk z R B A hz)
  have time : Γ ⊢[PRAAx] le g G :=
    exponent_mono (GaussianSampleRadius.radius_le gammaF (gammaData z R B A) (gammaCap R A)
      (gamma_sample_cap zero z R B A hz)) (le_refl s)
  exact le_trans bound (exponent_mono (le_refl R) (exponent_mono (le_refl _) time))

def lowerEndpointCap (s h : PTm n) : PTm n :=
  let R := TwistThetaGammaStripChart.radius h
  timeDenominator (compactCap (referencePrecision s) R (num 4)) (num 4) R

def upperEndpointCap (s h : PTm n) : PTm n :=
  let R := TwistThetaGammaStripChart.radius h
  top (compactCap (referencePrecision s) R (num 4)) (num 4) R

/-- The same compact endpoints work at every ordinary right-edge rational
point in the strip. The mesh denominator can be chosen afterward. -/
theorem endpoint_caps (s h D j : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) (hj : Γ ⊢[PRAAx] le j one) :
    let R := TwistThetaGammaStripChart.radius h
    let c := compactIndex s h D j B
    Γ ⊢[PRAAx] le (timeDenominator c (num 4) R) (lowerEndpointCap s h) ⋏
      le (top c (num 4) R) (upperEndpointCap s h) := by
  intro R c
  let C := compactCap (referencePrecision s) R (num 4)
  have chart := gamma_source h D j B hD hB hj
  have cap : Γ ⊢[PRAAx] le c C :=
    compact_cap_bound (referencePrecision s) (gammaNumerator D j B) R (gammaDenominator D) (num 4) chart
  have height : Γ ⊢[PRAAx] le (GaussianGammaIntegralCutoffs.height c (num 4) R)
      (GaussianGammaIntegralCutoffs.height C (num 4) R) :=
    add_le_add_right (num 10) (add_le_add_right _ (add_le_add_right (num 4) cap))
  exact .andI (mul_le_mul_left _ (GaussianExponentialReference.unit_monotone (mul_le_mul_left (num 4) height)))
    (mul_le_mul_left two height)

def frozenClockCap (s h E T x : PTm n) : PTm n :=
  let R := TwistThetaGammaStripChart.radius h
  scaleClockCap zero R+kernelClockCap (referencePrecision s) R (num 4)+
    TwistThetaGaussianFrozenDecay.frozenClock (rowClock s R E T) (T*T) x

/-- The Pi clock is uniform over the ordinary right edge on the chosen
common time interval. It has no dependence on the strip grid mesh. -/
theorem frozen_clock_cap (s h D j E T x : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] le (frozenPiClock s h D j E T x B) (frozenClockCap s h E T x) := by
  let R := TwistThetaGammaStripChart.radius h
  let Z := gammaNumerator D j B
  let Q := gammaDenominator D
  have chart := gamma_source h D j B hD hB hj
  have upper := scale_clock_cap zero R (ofGaussian Z Q) (chart_disk Z R Q (num 4) chart)
  have kernel := kernel_clock_cap (referencePrecision s) Z R Q (num 4) chart
  exact add_le_add_right _ (add_le_add₂ upper kernel)

def factorCap (h : PTm n) : PTm n :=
  let R := TwistThetaGammaStripChart.radius h
  gammaCap R (num 4)*scaleCap R

/-- The original right-edge Gamma factor is uniformly bounded at all
of its observation clocks. -/
theorem factor_observation_cap (s h D j : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] bounded (TwistThetaOrdinaryRightGammaFactor.factorObservation s h D j B) (factorCap h) one := by
  let R := TwistThetaGammaStripChart.radius h
  let Z := gammaNumerator D j B
  let Q := gammaDenominator D
  let p := TwistThetaOrdinaryRightGammaFactor.factorQuery s h D j B
  let w := ofGaussian Z Q
  have chart := gamma_source h D j B hD hB hj
  have gamma := gamma_sample_cap p Z R Q (num 4) chart
  have scale := scale_sample_cap p R w (chart_disk Z R Q (num 4) chart)
  exact bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
    (bounded_product (ap2 gammaF p (gammaData Z R Q (num 4))) (scaleSample R w p) (gammaCap R (num 4)) one
      (scaleCap R) one (le_refl one) (le_refl one) gamma scale)

#print axioms inverse_cap_bound
#print axioms endpoint_caps
#print axioms frozen_clock_cap
#print axioms factor_observation_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightGammaUniformWindow
