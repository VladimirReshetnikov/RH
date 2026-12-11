import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerPositiveScalingConstant
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicIntegerExponential
import IPRADerivations.Analysis.Euler.PositiveAxis.UnitTime.Logarithms.GaussianEulerUnitLogarithmicTime
import IPRADerivations.Analysis.Exponential.IntegerPowers.GaussianBoundedIntegerExponentialSample
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics
import IPRADerivations.Foundations.PowerTactics

/-! Clearing the denominator of the original inverse power at a positive rational time. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerInverseRationalPower

open_ipra
open GaussianEulerPositiveScalingConstant (source exponentF exponentData radius inverseF inverseData
  inverse_input inverse_regular inverseBound inverse_sample_bound)
open GaussianBoundedIntegerExponentialStages (expF expData)
open GaussianBoundedIntegerExponentialSample (sampleBudget)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianPositiveRationalLogarithm (logF)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameRingLaws (negativeF negativeData)
open GaussianNameEquivalence (crossEquivalent cross_at cross_diagonal_at cross_symm cross_trans)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_power)
open GaussianRationalHorner (qmul qmul_canonical qmul_represents positive_product ofGaussian_canonical
  represents_rescale represents_congr canonical_unique)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open ComplexLogarithmRemainder (scale oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal inverse evaluator at exponent e/f and time a/b. -/
def sample (p e f a b : PTm n) : PTm n :=
  ap2 inverseF p (inverseData (radiusNumerator e) f a b)

def powerCost (e f a b : PTm n) : PTm n :=
  sampleBudget f f (radius (radiusNumerator e) f a b) (inverseBound (radiusNumerator e) f a b) two+two

def powerClock (p e f a b : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (powerCost e f a b) (f*p)

private theorem coefficient_product (e f : PTm n) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] qmul (naturalPoint f) (radiusPoint e f) ≐ naturalPoint e := by
  let u := scale f oneCode
  let v := radiusNumerator e
  let w := scale e oneCode
  have product := qmul_represents _ _ _ _ _ _ (le_refl one) hf
    (natural_point_represents f) (radius_represents e f hf)
  have target := represents_rescale (Γ := Γ) (naturalPoint e) w one f (natural_point_represents e)
  have same : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.mul u v) (scale f w) := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [u,v,w,radiusNumerator,GaussianRootAlgebra.re_mul,GaussianRootAlgebra.im_mul,
        GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale,GaussianRootAlgebra.re_one,
        GaussianRootAlgebra.im_one,ComplexLogarithmRemainder.eval_re_code,
        ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat] <;> (try ipra_simps) <;> ring
  exact canonical_unique _ _ _ _ (qmul_canonical _ _) (ofGaussian_canonical _ _ (le_refl one))
    (positive_product _ _ (le_refl one) hf)
    (represents_congr (.eqRefl _) same (.eqRefl _) product) target

private theorem reversed_log (a b : PTm n) (h : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b) :
    Γ ⊢[PRAAx] crossEquivalent (negativeF logF) logF
      (negativeData (GaussianPositiveRationalLogarithm.data a b)) (GaussianPositiveRationalLogarithm.data b a) := by
  have original := NameTactics.negative_cross (GaussianHarmonicLogarithmName.cross_original a b h)
  have reverse := GaussianEulerUnitLogarithmicTime.harmonic_negative_cross a b h
  have read := GaussianHarmonicLogarithmName.cross_original b a (.andI h.andE₂ h.andE₁)
  exact cross_trans _ _ _ _ _ _ original (cross_trans _ _ _ _ _ _ reverse (cross_symm _ _ _ _ read))

private theorem scaled_exponent (e f a b : PTm n) (h : Γ ⊢[PRAAx] source f a b) :
    Γ ⊢[PRAAx] crossEquivalent (GaussianNamedNaturalScale.nameF (negativeF exponentF))
      GaussianHarmonicIntegerExponential.originalExponentF
      (GaussianNamedNaturalScale.data f f (negativeData (exponentData (radiusNumerator e) f a b)))
      (GaussianHarmonicIntegerExponential.originalExponentData e b a) := by
  let z := radiusNumerator e
  let X := GaussianPositiveRationalLogarithm.data a b
  let Y := GaussianPositiveRationalLogarithm.data b a
  let x := negativeData (exponentData z f a b)
  let R := radius z f a b
  let F := negativeF exponentF
  have hf := inverse_input z f a b h
  have scaled := GaussianNaturalScaleProductName.scale_product_cross F f f R x hf (le_refl f)
  have reverse := reversed_log a b h.andE₂
  have coefficient := cross_trans _ _ _ _ _ _
    (NameTactics.constant_mul_cross (naturalPoint f) (radiusPoint e f))
    (NameTactics.constant_eq_cross (coefficient_product e f h.andE₁))
  refine cross_trans _ _ _ _ _ _ scaled ?_
  change Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF (negativeF (multiplyF constantF logF)))
    (multiplyF constantF logF)
    (multiplyData constantF (negativeF (multiplyF constantF logF)) (naturalPoint f)
      (negativeData (multiplyData constantF logF (radiusPoint e f) X)))
    (multiplyData constantF logF (naturalPoint e) Y)
  ipra_name_ring with [coefficient, reverse, constant_regular (Γ := Γ) (naturalPoint f),
    constant_regular (Γ := Γ) (radiusPoint e f), constant_regular (Γ := Γ) (naturalPoint e),
    GaussianPositiveRationalLogarithm.name_regular a b h.andE₂,
    GaussianPositiveRationalLogarithm.name_regular b a (.andI h.andE₂.andE₂ h.andE₂.andE₁)]

/-- Exponentiating the actual f-scaled negative input gives the exact rational
power (b/a)^e at independent observation clocks. -/
theorem scaled_exponential (e f a b : PTm n) (h : Γ ⊢[PRAAx] source f a b) :
    let z := radiusNumerator e
    let R := radius z f a b
    let x := negativeData (exponentData z f a b)
    Γ ⊢[PRAAx] crossEquivalent (expF (negativeF exponentF)) constantF (expData f f R x)
      (radiusPoint (pw b e) (pw a e)) := by
  intro z R x
  let F := negativeF exponentF
  let G := GaussianHarmonicIntegerExponential.originalExponentF
  let y := GaussianHarmonicIntegerExponential.originalExponentData e b a
  have swapped := GaussianHarmonicIntegerExponential.row_source b a h.andE₂.andE₂ h.andE₂.andE₁
  have hf := inverse_input z f a b h
  have scaled := GaussianBoundedIntegerExponentialSample.stage_input F f f R x hf (le_refl f)
  have target := GaussianGammaFiniteApproximantName.exponential_input G y
    (GaussianHarmonicIntegerExponential.original_exponent_regular e b a a b swapped)
  have inner := GaussianExponentialRadiusIndependence.independent_radii_proper _ _ _ _ _ _
    scaled target (scaled_exponent e f a b h)
  have exactPower := (GaussianHarmonicIntegerExponential.actual_rational_power b a e h.andE₂.andE₁).eqSymm.eqTrans
    ((congrAp2 powerF (.eqRefl e) (GaussianEulerDecayFactorBounds.fraction_is_radius_point b a h.andE₂.andE₁)).eqTrans
      (radius_power b a e h.andE₂.andE₁))
  exact cross_trans _ _ _ _ _ _ inner
    (cross_trans _ _ _ _ _ _ (GaussianHarmonicIntegerExponential.original_integer_exponential e b a a b swapped)
      (NameTactics.constant_eq_cross exactPower))

/-- A literal inverse sample raised to its exponent denominator, with its computed
power error and the exact rational target. -/
theorem sample_power_error (p e f a b : PTm n) (h : Γ ⊢[PRAAx] source f a b) :
    Γ ⊢[PRAAx] distanceBounded (power (sample p e f a b) f) (radiusPoint (pw b e) (pw a e))
      (powerCost e f a b) (unit p) := by
  let z := radiusNumerator e
  let R := radius z f a b
  let x := negativeData (exponentData z f a b)
  let F := negativeF exponentF
  let c := sample p e f a b
  let A := inverseBound z f a b
  let q := radiusPoint (pw b e) (pw a e)
  have hInput := inverse_input z f a b h
  have first := GaussianBoundedIntegerExponentialSample.one_cross F f R x hInput h.andE₁
  have error := GaussianBoundedIntegerExponentialSample.prefix_error F p f f R x c A two hInput
    (inverse_sample_bound p z f a b h) (cross_diagonal_at p first) (le_refl f)
  have exactAt := distance_congr (.eqRefl _) (constant_at p q) (.eqRefl _) (.eqRefl _)
    (cross_diagonal_at p (scaled_exponential e f a b h))
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive p)
    (distance_symmetric _ _ _ _ (unit_positive p) error) exactAt

/-- At the computed clock, the powered observation error is at most the f-th
power of the requested dyadic error. -/
theorem scheduled_sample_power (p e f a b : PTm n) (h : Γ ⊢[PRAAx] source f a b) :
    Γ ⊢[PRAAx] distanceBounded (power (sample (powerClock p e f a b) e f a b) f)
      (radiusPoint (pw b e) (pw a e)) one (pw (unit p) f) := by
  let t := powerClock p e f a b
  have unitEq : Γ ⊢[PRAAx] unit (f*p) ≐ pw (unit p) f := by ipra_pow_eq using [unit]
  have budget := GaussianFastValueCut.query_budget (Γ := Γ) (powerCost e f a b) (f*p)
  have paid := le_congr (congrMul (.eqRefl _) unitEq) (one_mul _).eqSymm budget
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive t) (pw_one_le (unit_positive p) f) paid
    (sample_power_error t e f a b h)

#print axioms sample_power_error
#print axioms scheduled_sample_power

end LeanProofs.IPRA.Analysis.GaussianEulerInverseRationalPower
