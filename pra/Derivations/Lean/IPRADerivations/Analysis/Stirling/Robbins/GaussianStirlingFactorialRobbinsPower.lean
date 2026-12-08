import IPRADerivations.Analysis.Stirling.Robbins.GaussianStirlingFactorialRobbinsExponential
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicIntegerExponential
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# Splitting the integer Stirling power

The original harmonic logarithm splits the factor n * n^(n-1/2)
into the positive square root of n and the natural power n^n.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianStirlingFactorialRobbinsPower

open_ipra
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input exponentialInputData)
open GaussianNameArithmetic (addF addData add_fast multiplyF multiplyData multiply_fast)
open GaussianNameBounds (U)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianNamedGammaHalfShift (constant_sum)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qone)
open GaussianStirlingLogDuplication (exponential_sum exponential_regular)
open GaussianStirlingMultiplicative (powerF powerData)
open GaussianStirlingNames (logXF logXData log_x_regular productF productData product_regular offset source)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "E" => GaussianRadiusExponentialName.nameF
local notation "ed" => exponentialInputData
local notation "H" => logXF
local notation "hd" => logXData
local notation "P" => productF
local notation "half" => GaussianEulerSquareFactorInverse.half

def halfLogData (i : PTm n) : PTm n := multiplyData constantF H half (hd i one)
def naturalLogData (i : PTm n) : PTm n := multiplyData constantF H (fraction i one) (hd i one)
def naturalPower (i : PTm n) : PTm n := fraction (pw i i) one
abbrev sqrtIntegerF : PR 2 := E P
def sqrtIntegerData (i : PTm n) : PTm n := ed P (halfLogData i)

private theorem integer_domain (i : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] GaussianHarmonicIntegerExponential.source i one one i := by
  refine .andI (le_refl one) (.andI (.andI hi (le_refl one)) (.andI ?_ ?_))
  · exact le_congr (.eqRefl _) (one_mul i).eqSymm hi
  · exact le_congr (.eqRefl _) (by ipra_ring) (le_refl i)

theorem half_log_regular (i : PTm n) (hi : Γ ⊢[PRAAx] le one i) : Γ ⊢[PRAAx] pointCN P (halfLogData i) :=
  multiply_fast _ _ _ _ (constant_regular _) (log_x_regular _ _ (.andI hi (le_refl one)))

theorem half_log_real (i : PTm n) : Γ ⊢[PRAAx] GaussianSignedNameExponentialOrder.realSamples P (halfLogData i) := by
  have hh : Γ ⊢[PRAAx] le one (two : PTm n) := RationalAlgebra.two_positive
  exact GaussianStirlingNames.multiply_real _ _ _ _
    (GaussianStirlingNames.constant_real _ (GaussianRationalHorner.ofGaussian_canonical _ _ hh)
      (GaussianStirlingNames.fraction_axis one two hh)) (GaussianStirlingNames.log_x_real i one)

theorem sqrt_integer_regular (i : PTm n) (hi : Γ ⊢[PRAAx] le one i) : Γ ⊢[PRAAx] pointCN sqrtIntegerF (sqrtIntegerData i) :=
  exponential_regular _ _ (half_log_regular i hi)

private theorem integer_exponential (i : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] crossEquivalent (E H) constantF (ed H (hd i one)) (fraction i one) := by
  let R := GaussianHarmonicLogarithmName.radius (one : PTm n) i
  let X := hd i one
  have hs := integer_domain i hi
  have fast := log_x_regular i one hs.andE₂.andE₁
  have old := GaussianHarmonicLogarithmName.common_input i one one i hs.andE₁ hs.andE₂
  exact cross_trans _ _ _ _ _ _
    (GaussianExponentialRadiusIndependence.same_input_cross H (U H X) R X (exponential_input _ _ fast) old)
    (GaussianHarmonicLogarithmName.original_exponential_fraction i one one i hs.andE₁ hs.andE₂)

theorem sqrt_integer_square (i : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF sqrtIntegerF sqrtIntegerF) constantF
      (multiplyData sqrtIntegerF sqrtIntegerF (sqrtIntegerData i) (sqrtIntegerData i)) (fraction i one) := by
  let X := hd i one
  let Y := halfLogData i
  let F := addF P P
  let Z := addData Y Y
  have h := log_x_regular i one (.andI hi (le_refl one))
  have r := half_log_regular i hi
  have eq : Γ ⊢[PRAAx] crossEquivalent F H Z X := by
    dsimp only [F, Z, Y, productF, halfLogData, GaussianEulerSquareFactorInverse.half]
    ipra_name_ring with [h, GaussianStirlingDuplicationConstant.scale_half_double H X h]
  have expEq := GaussianExponentialRadiusIndependence.independent_radii_proper F H (U F Z) (U H X) Z X
    (exponential_input _ _ (add_fast _ _ _ _ r r)) (exponential_input _ _ h) eq
  dsimp only [sqrtIntegerData]
  ipra_name_chain with [exponential_sum P P Y Y r r, expEq, integer_exponential i hi]
    using [exponentialInputData]

private theorem power_code (i : PTm n) :
    Γ ⊢[PRAAx] GaussianHarmonicIntegerExponential.rationalPower i one i ≐ naturalPower i := by
  let b : PTm n := pw one i
  have hb : Γ ⊢[PRAAx] le one b := le_congr (.eqRefl _) (AnalyticNumberTheory.Order.pw_one_base i).eqSymm (le_refl one)
  exact (GaussianHarmonicIntegerExponential.actual_rational_power i one i (le_refl one)).eqSymm.eqTrans
    ((congrAp2 GaussianRationalReciprocal.powerF (.eqRefl i)
      (GaussianEulerDecayFactorBounds.fraction_is_radius_point i one (le_refl one))).eqTrans
      ((GaussianDominantPairAlgebra.radius_power i one i (le_refl one)).eqTrans
        ((GaussianEulerDecayFactorBounds.fraction_is_radius_point (pw i i) b hb).eqSymm.eqTrans
          (GaussianCompactRiemannName.fraction_congr _ _ _ _ (.eqRefl _) (AnalyticNumberTheory.Order.pw_one_base i)))))

theorem integer_power_exponential (i : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] crossEquivalent (E P) constantF (ed P (naturalLogData i)) (naturalPower i) := by
  let L := GaussianPositiveRationalLogarithm.logF
  let N := GaussianHarmonicIntegerExponential.originalExponentF
  let Y := GaussianPositiveRationalLogarithm.data i one
  let c := fraction i one
  let v := naturalLogData i
  let w := GaussianHarmonicIntegerExponential.originalExponentData i i one
  have s := integer_domain i hi
  have hx := log_x_regular i one s.andE₂.andE₁
  have hy := GaussianPositiveRationalLogarithm.name_regular i one s.andE₂.andE₁
  have heat := GaussianHarmonicLogarithmName.cross_original i one s.andE₂.andE₁
  have eq := multiply_cross constantF constantF H L c c (hd i one) Y (constant_regular _) (constant_regular _) hx hy
    (cross_refl _ _ (constant_regular c)) (cross_symm _ _ _ _ heat)
  have c₁ := GaussianExponentialRadiusIndependence.independent_radii_proper P N (U P v) (U N w) v w
    (exponential_input _ _ (multiply_fast _ _ _ _ (constant_regular c) hx))
    (exponential_input _ _ (GaussianHarmonicIntegerExponential.original_exponent_regular i i one one i s)) eq
  have orig := GaussianHarmonicIntegerExponential.original_integer_exponential i i one one i s
  dsimp only [GaussianHarmonicIntegerExponential.originalExpF,
    GaussianHarmonicIntegerExponential.originalData] at orig
  ipra_name_chain with [c₁, orig,
    GaussianSignedNameExponentialOrder.constant_equal_cross _ _ (power_code i)]
    using [exponentialInputData]

private theorem coefficient_split (i : PTm n) : Γ ⊢[PRAAx]
    qadd qone (offset i one) ≐ qadd half (fraction i one) := by
  ipra_gauss_eq using [offset, GaussianEulerSquareFactorInverse.half,
    GaussianPositiveRationalLogarithm.fraction, qone, GaussianRationalReciprocal.qone]

private theorem log_split (i : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] crossEquivalent (addF H P) (addF P P)
      (addData (hd i one) (productData i one)) (addData (halfLogData i) (naturalLogData i)) := by
  have hs : Γ ⊢[PRAAx] source i one := .andI hi (le_refl one)
  have h1 := constant_sum (Γ := Γ) (qone : PTm n) (offset i one) _ (.eqRefl _)
  have h2 := constant_sum (Γ := Γ) (half : PTm n) (fraction i one) _ (coefficient_split i).eqSymm
  dsimp only [productF, productData, halfLogData, naturalLogData]
  ipra_name_ring with [log_x_regular _ _ hs, h1, h2]

theorem scaled_power_split (i : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF powerF) (multiplyF sqrtIntegerF constantF)
      (multiplyData constantF powerF (fraction i one) (powerData i one))
      (multiplyData sqrtIntegerF constantF (sqrtIntegerData i) (naturalPower i)) := by
  let x := hd i one
  let y := productData i one
  let v := halfLogData i
  let w := naturalLogData i
  have hs : Γ ⊢[PRAAx] source i one := .andI hi (le_refl one)
  have hx := log_x_regular _ _ hs
  have hy := product_regular _ _ hs
  have hv := half_log_regular i hi
  have hw : Γ ⊢[PRAAx] pointCN P w := multiply_fast _ _ _ _ (constant_regular _) hx
  have middle := GaussianExponentialRadiusIndependence.independent_radii_proper (addF H P) (addF P P)
    (U (addF H P) (addData x y)) (U (addF P P) (addData v w)) (addData x y) (addData v w)
    (exponential_input _ _ (add_fast _ _ _ _ hx hy)) (exponential_input _ _ (add_fast _ _ _ _ hv hw)) (log_split i hi)
  dsimp only [powerData, sqrtIntegerData]
  ipra_name_ring with [integer_exponential i hi, integer_power_exponential i hi,
    exponential_sum H P x y hx hy, middle, exponential_sum P P v w hv hw,
    exponential_regular H x hx, exponential_regular P y hy,
    exponential_regular P v hv, exponential_regular P w hw,
    constant_regular (fraction i one), constant_regular (naturalPower i)]
    using [exponentialInputData]

end LeanProofs.IPRA.Analysis.GaussianStirlingFactorialRobbinsPower
