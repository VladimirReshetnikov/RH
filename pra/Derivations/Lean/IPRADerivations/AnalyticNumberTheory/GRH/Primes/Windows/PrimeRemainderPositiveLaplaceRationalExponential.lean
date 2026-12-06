import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicIntegerExponential
import IPRADerivations.Analysis.Exponential.IntegerPowers.GaussianBoundedIntegerExponentialSample
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! The original logarithm and exponential circuits give a named
rational power at any positive rational base and natural rational exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceRationalExponential

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialSample (sampleBudget)
open GaussianBoundedIntegerExponentialStages (expF expData)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply radius_power)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_regular constant_at)
open GaussianGammaFiniteApproximantName (exponential_input exponentialInputData)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_trans cross_symm cross_diagonal_at)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalReciprocal (power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponentF : PR 2 := multiplyF constantF logF
def exponentData (a b j w : PTm n) : PTm n :=
  multiplyData constantF logF (radiusPoint j w) (GaussianPositiveRationalLogarithm.data b a)
def nameF : PR 2 := GaussianRadiusExponentialName.nameF exponentF
def data (a b j w : PTm n) : PTm n := exponentialInputData exponentF (exponentData a b j w)
def radius (a b j w : PTm n) : PTm n := GaussianNameBounds.U exponentF (exponentData a b j w)
def sample (p a b j w : PTm n) : PTm n := ap2 nameF p (data a b j w)

ipra_subst exponentData
ipra_subst data [exponentialInputData]
ipra_subst radius
ipra_subst sample

theorem exponent_regular (a b j w : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] pointCN exponentF (exponentData a b j w) :=
  multiply_fast constantF logF _ _ (constant_regular _) (GaussianPositiveRationalLogarithm.name_regular b a (.andI hb ha))

theorem name_regular (a b j w : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] pointCN nameF (data a b j w) :=
  GaussianRadiusExponentialName.name_regular _ _ _ (exponential_input _ _ (exponent_regular a b j w ha hb))

private theorem coordinate_scale (j w : PTm n) (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] qmul (naturalPoint w) (radiusPoint j w) ≐ naturalPoint j := by
  have po : Γ ⊢[PRAAx] naturalPoint w ≐ radiusPoint w one :=
    (GaussianEulerDecayFactorBounds.fraction_is_radius_point w one (le_refl one))
  have pj : Γ ⊢[PRAAx] radiusPoint j one ≐ naturalPoint j :=
    (GaussianEulerDecayFactorBounds.fraction_is_radius_point j one (le_refl one)).eqSymm
  exact (GaussianRationalSyntheticDivision.qmul_congr po (.eqRefl _)).eqTrans
    ((radius_multiply w one j w (le_refl one) hw).eqTrans
      ((radius_congr (mul_comm _ _) (.eqRefl _)).eqTrans ((radius_rescale j one w (le_refl one) hw).eqTrans pj)))

/-- Clearing the rational coefficient of the original logarithm produces
the existing named integer logarithm scale, with independent clocks. -/
theorem scaled_exponent (a b j w : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] crossEquivalent (GaussianNamedNaturalScale.nameF exponentF)
      GaussianHarmonicIntegerExponential.originalExponentF
      (GaussianNamedNaturalScale.data w w (exponentData a b j w))
      (GaussianHarmonicIntegerExponential.originalExponentData j b a) := by
  let c := radiusPoint j w
  let l := GaussianPositiveRationalLogarithm.data b a
  let y := exponentData a b j w
  let t := naturalPoint w
  let v := naturalPoint j
  have hl := GaussianPositiveRationalLogarithm.name_regular b a (.andI hb ha)
  have ht := constant_regular (Γ := Γ) t
  have hc := constant_regular (Γ := Γ) c
  have hy := exponent_regular a b j w ha hb
  have scales := GaussianNaturalScaleProductName.scale_product_cross exponentF w w (radius a b j w) y
    (exponential_input _ _ hy) (le_refl w)
  have assoc := GaussianNameRingLaws.multiply_associative constantF constantF logF t c l ht hc hl
  have coef := cross_trans _ _ _ _ _ _
    (GaussianGammaWeierstrassApproximant.constant_product_cross t c)
    (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ (coordinate_scale j w hw))
  have last := GaussianGammaAdjacentCutoff.multiply_cross (multiplyF constantF constantF) constantF logF logF
    (multiplyData constantF constantF t c) v l l (multiply_fast _ _ _ _ ht hc) (constant_regular v) hl hl
    coef (cross_refl _ _ hl)
  exact cross_trans _ _ _ _ _ _ scales (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ assoc) last)

def target (a b j : PTm n) : PTm n := radiusPoint (pw b j) (pw a j)

theorem scaled_exponential (a b j w : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] crossEquivalent (expF exponentF) constantF
      (expData w w (radius a b j w) (exponentData a b j w)) (target a b j) := by
  let y := exponentData a b j w
  let R := radius a b j w
  let Y := GaussianHarmonicIntegerExponential.originalExponentData j b a
  let F := GaussianHarmonicIntegerExponential.originalExponentF
  have h := exponential_input _ _ (exponent_regular a b j w ha hb)
  have small := GaussianHarmonicIntegerExponential.row_source b a hb ha
  have left := GaussianNamedNaturalScale.exponential_input exponentF w w R y h (le_refl w)
  have right := exponential_input F Y (GaussianHarmonicIntegerExponential.original_exponent_regular j b a a b small)
  have relation := GaussianExponentialRadiusIndependence.independent_radii_proper _ _ _ _ _ _
    left right (scaled_exponent a b j w ha hb hw)
  have read : Γ ⊢[PRAAx] GaussianHarmonicIntegerExponential.rationalPower b a j ≐ target a b j :=
    (GaussianHarmonicIntegerExponential.actual_rational_power b a j ha).eqSymm.eqTrans
      ((congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) (GaussianEulerDecayFactorBounds.fraction_is_radius_point b a ha)).eqTrans
        (radius_power b a j ha))
  exact cross_trans _ _ _ _ _ _ relation (cross_trans _ _ _ _ _ _
    (GaussianHarmonicIntegerExponential.original_integer_exponential j b a a b small)
    (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ read))

def powerCost (a b j w : PTm n) : PTm n :=
  sampleBudget w w (radius a b j w) (GaussianNameBounds.U nameF (data a b j w)) two+two

/-- The original finite exponential circuit satisfies its rational power
identity at a uniform explicit rate for every requested internal degree. -/
theorem sample_power_error (p a b j w : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hw : Γ ⊢[PRAAx] le one w) :
    Γ ⊢[PRAAx] distanceBounded (power (sample p a b j w) w) (target a b j) (powerCost a b j w) (unit p) := by
  let R := radius a b j w
  let y := exponentData a b j w
  let c := sample p a b j w
  let A := GaussianNameBounds.U nameF (data a b j w)
  have h := exponential_input _ _ (exponent_regular a b j w ha hb)
  have hc := GaussianNameBounds.sample_bound nameF (data a b j w) p (name_regular a b j w ha hb)
  have step := GaussianBoundedIntegerExponentialSample.one_cross exponentF w R y h hw
  have err := GaussianBoundedIntegerExponentialSample.prefix_error exponentF p w w R y c A two h hc
    (cross_diagonal_at p step) (le_refl w)
  have exactAt := distance_congr (.eqRefl _) (constant_at p (target a b j)) (.eqRefl _) (.eqRefl _)
    (cross_diagonal_at p (scaled_exponential a b j w ha hb hw))
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive p)
    (distance_symmetric _ _ _ _ (unit_positive p) err) exactAt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPositiveLaplaceRationalExponential
