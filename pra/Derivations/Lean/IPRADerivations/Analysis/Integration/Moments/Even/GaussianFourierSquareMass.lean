import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierSquareScale
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianEvenMomentWholeLine
import IPRADerivations.Analysis.Integration.Quadrature.SquareSubstitution.GaussianRationalQuadratureSquareCells

/-! The original whole-line Gaussian mass at a squared rational scale
is the original named square root of π times the exact inverse scale. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierSquareMass

open_ipra
open GaussianCoefficientNameBounds (unit)
open GaussianEulerPositiveScalingConstant (inverseF inverseData inverse_regular source)
open GaussianEulerSquareFactorInverse (inverseFactorF inverseFactorData inverse_regular)
open GaussianEvenMomentWholeLine (doubledF doubledData)
open GaussianFourierSquareScale (inverse_square_at)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaHalfIntegerDomain (argument)
open GaussianGammaHalfRisingFactorial (factorialValue)
open GaussianGammaHalfSqrtValues (momentF momentData sqrtF sqrt_regular valueF valueData original_even_moment)
open GaussianGammaWeierstrassApproximant (constant_data_cross constant_product_cross)
open GaussianNameArithmetic (addF addData multiplyF multiplyData multiply_fast)
open GaussianNamedGammaHalfShift (add_cross constant_sum)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_trans cross_symm)
open GaussianNameRingLaws (constant_one_cross multiply_unit_left right_distributive)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (positive_product qmul qadd)
open GaussianRationalSyntheticDivision (qone)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledF : PR 2 := multiplyF constantF sqrtF

def halfScale (a b : PTm n) : PTm n := fraction b (two*a)
def scaledData (a b x : PTm n) : PTm n := multiplyData constantF sqrtF (fraction b a) x

private theorem factorial_zero : Γ ⊢[PRAAx] factorialValue (zero : PTm n) ≐ qone := by
  have hN : Γ ⊢[PRAAx] fact (two*zero : PTm n) ≐ one :=
    (congrAp2 factF (mul_zero two) (.eqRefl _)).eqTrans (fact_zero _)
  have hU : Γ ⊢[PRAAx] unit (zero : PTm n) ≐ one := pw_zero two
  have hD : Γ ⊢[PRAAx] unit zero*unit zero*fact zero ≐ (one : PTm n) :=
    (congrMul (congrMul hU hU) (fact_zero zero)).eqTrans (by ipra_ring)
  have eq : Γ ⊢[PRAAx] factorialValue (zero : PTm n) ≐ fraction one one := by
    unfold factorialValue
    ipra_congr (fraction (var 0) (var 1) : PTm 2) with [hN, hD]
  exact eq.eqTrans ((GaussianEulerDecayFactorBounds.fraction_is_radius_point one one (le_refl one)).eqTrans
    GaussianDominantPairAlgebra.radius_one)

private theorem half_ratio (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] qmul GaussianEulerSquareFactorInverse.half (fraction b a) ≐ halfScale a b := by
  refine (GaussianEulerDampedTimeRate.fraction_product one two b a Common.one_le_two ha).eqTrans ?_
  unfold halfScale
  ipra_congr (fraction (var 0) (var 1) : PTm 2) with [one_mul b, .eqRefl (two*a)]

private theorem double_ratio (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] qadd (halfScale a b) (halfScale a b) ≐ fraction b a := by
  have h₂ := positive_product (Γ := Γ) two a Common.one_le_two ha
  refine (GaussianRationalQuadratureSquareCells.fraction_add_same b b (two*a) h₂).eqTrans ?_
  have read : Γ ⊢[PRAAx] fraction (b+b) (two*a) ≐ fraction (two*b) (two*a) := by
    ipra_congr (fraction (var 0) (var 1) : PTm 2) with [by ipra_ring, .eqRefl (two*a)]
  exact read.eqTrans (GaussianCompactRiemannSplit.fraction_cancel two b a Common.one_le_two ha)

private theorem inverse_factor (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent inverseFactorF constantF
      (inverseFactorData (argument zero) two (a*a) (b*b)) (halfScale a b) := by
  let z := argument (zero : PTm n)
  let c := a*a
  let d := b*b
  let y := inverseData z two c d
  let r := fraction b a
  have src : Γ ⊢[PRAAx] source two c d :=
    .andI Common.one_le_two (.andI (positive_product _ _ ha ha) (positive_product _ _ hb hb))
  have changeFactor := multiply_cross constantF constantF inverseF constantF GaussianEulerSquareFactorInverse.half GaussianEulerSquareFactorInverse.half y r
    (constant_regular _) (constant_regular _) (GaussianEulerPositiveScalingConstant.inverse_regular z two c d src)
    (constant_regular _) (cross_refl _ _ (constant_regular _)) (inverse_square_at a b ha hb)
  exact cross_trans _ _ _ _ _ _ changeFactor (cross_trans _ _ _ _ _ _
    (constant_product_cross GaussianEulerSquareFactorInverse.half r) (constant_data_cross _ _ (half_ratio a b ha)))

private theorem zero_value (x : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent valueF sqrtF (valueData zero x) x :=
  multiply_unit_left constantF sqrtF (factorialValue zero) x x (constant_regular _) (sqrt_regular x)
    (cross_trans _ _ _ _ _ _ (constant_data_cross _ _ factorial_zero) (constant_one_cross x))

private theorem half_mass (a b x : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent GaussianEvenMomentIntegral.nameF scaledF
      (GaussianEvenMomentIntegral.data zero (a*a) (b*b)) (multiplyData constantF sqrtF (halfScale a b) x) := by
  let z := argument (zero : PTm n)
  let c := a*a
  let d := b*b
  let y := inverseFactorData z two c d
  let v := valueData zero x
  have hc := positive_product (Γ := Γ) a a ha ha
  have hd := positive_product (Γ := Γ) b b hb hb
  have src : Γ ⊢[PRAAx] source two c d := .andI Common.one_le_two (.andI hc hd)
  have h := multiply_cross inverseFactorF constantF valueF sqrtF y (halfScale a b) v x
    (GaussianEulerSquareFactorInverse.inverse_regular z two c d src) (constant_regular _)
    (multiply_fast _ _ _ _ (constant_regular _) (sqrt_regular x)) (sqrt_regular x)
    (inverse_factor a b ha hb) (zero_value x)
  exact cross_trans _ _ _ _ _ _ (original_even_moment zero c d x hc hd) h

/-- No asymptotic scale decision is needed for the actual Gaussian
mass at an exactly squared rational coefficient. -/
theorem whole_mass_at_square (a b x : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent doubledF scaledF (doubledData zero (a*a) (b*b)) (scaledData a b x) := by
  let F := GaussianEvenMomentIntegral.nameF
  let y := GaussianEvenMomentIntegral.data zero (a*a) (b*b)
  let r := halfScale a b
  let z := multiplyData constantF sqrtF r x
  have fy := GaussianEvenMomentIntegral.name_regular zero (a*a) (b*b) (positive_product _ _ ha ha) (positive_product _ _ hb hb)
  have sz : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN scaledF z :=
    multiply_fast constantF sqrtF r x (constant_regular r) (sqrt_regular x)
  have hh := half_mass a b x ha hb
  have doubled := add_cross F scaledF F scaledF y z y z fy sz fy sz hh hh
  have distribute := right_distributive (Γ := Γ) constantF constantF sqrtF r r x
    (constant_regular r) (constant_regular r) (sqrt_regular x)
  have factor := multiply_cross (addF constantF constantF) constantF sqrtF sqrtF
    (addData r r) (fraction b a) x x
    (GaussianNameArithmetic.add_fast _ _ _ _ (constant_regular r) (constant_regular r))
    (constant_regular _) (sqrt_regular x) (sqrt_regular x)
    (constant_sum r r (fraction b a) (double_ratio a b ha)) (cross_refl _ _ (sqrt_regular x))
  exact cross_trans _ _ _ _ _ _ doubled (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ distribute) factor)

#print axioms whole_mass_at_square

end LeanProofs.IPRA.Analysis.GaussianFourierSquareMass
