import IPRADerivations.Analysis.Stirling.Robbins.GaussianStirlingFactorialRobbinsPower
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# The conventional factorial Stirling denominator

The exact normalization already certified for the factorial quotient
is the product of the primitive recursive power n^n, the positive
square root of 2 Pi n, and exp(-n).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianStirlingFactorialRobbinsDenominator

open_ipra
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input exponentialInputData)
open GaussianGaussTriplicationPi (doubledPiF doubledPiData)
open GaussianNameArithmetic (addF addData add_fast multiplyF multiplyData multiply_fast)
open GaussianNameBounds (U)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (negative_fast oneF)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianStirlingFactorialRobbinsPower (naturalPower halfLogData half_log_regular half_log_real
  sqrtIntegerF sqrtIntegerData sqrt_integer_regular sqrt_integer_square scaled_power_split)
open GaussianStirlingFactorialRobbinsQuotient (factorialDenominatorF factorialDenominatorData
  factorialReciprocalF factorialReciprocalData factorial_denominator_inverse)
open GaussianStirlingLogDuplication (exponential_sum exponential_regular)
open GaussianStirlingMultiplicative (sqrtF sqrtData sqrt_regular sqrt_square powerF powerData firstFactorsF
  firstFactorsData denominatorF decayF decayData)
open GaussianStirlingMultiplicativeAlgebra (normalizationData normalizationF normalization_regular)
open GaussianStirlingNames (source productF product_regular)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "E" => GaussianRadiusExponentialName.nameF
local notation "ed" => exponentialInputData
local notation "CF" => GaussianStirlingConstant.nameF
local notation "CD" => GaussianStirlingConstant.nameData

abbrev sqrtExponentF : PR 2 := addF CF productF
def sqrtExponentData (i x : PTm n) : PTm n := addData (CD x) (halfLogData i)
abbrev sqrtFactorF : PR 2 := E sqrtExponentF
def sqrtFactorData (i x : PTm n) : PTm n := ed sqrtExponentF (sqrtExponentData i x)
abbrev denominatorCoreF : PR 2 := multiplyF constantF sqrtFactorF
def denominatorCoreData (i x : PTm n) : PTm n := multiplyData constantF sqrtFactorF (naturalPower i) (sqrtFactorData i x)
abbrev conventionalDenominatorF : PR 2 := multiplyF denominatorCoreF decayF
def conventionalDenominatorData (i x : PTm n) : PTm n :=
  multiplyData denominatorCoreF decayF (denominatorCoreData i x) (decayData i one)

theorem sqrt_exponent_regular (i x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] pointCN sqrtExponentF (sqrtExponentData i x) :=
  add_fast _ _ _ _ (GaussianStirlingConstant.name_regular x) (half_log_regular i hi)

theorem sqrt_exponent_real (i x : PTm n) :
    Γ ⊢[PRAAx] GaussianSignedNameExponentialOrder.realSamples sqrtExponentF (sqrtExponentData i x) :=
  GaussianStirlingNames.add_real _ _ _ _ (GaussianStirlingConstant.name_real x) (half_log_real i)

theorem sqrt_factor_regular (i x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] pointCN sqrtFactorF (sqrtFactorData i x) :=
  exponential_regular _ _ (sqrt_exponent_regular i x hi)

theorem sqrt_factor_real (i x : PTm n) :
    Γ ⊢[PRAAx] GaussianSignedNameExponentialOrder.realSamples sqrtFactorF (sqrtFactorData i x) :=
  GaussianEulerVerticalRealSamples.original_exponential_real_samples _ _ _ (sqrt_exponent_real i x)

theorem sqrt_factor_positive (p i x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] RationalValueBounds.upper
      (GaussianEuclideanDistanceName.fraction one (pw (num 3) (U sqrtExponentF (sqrtExponentData i x))))
      (fstT (ap2 sqrtFactorF p (sqrtFactorData i x))) one (unit p) :=
  GaussianRealExponentialCompactLower.original_observation_lower sqrtExponentF p _ _
    (exponential_input _ _ (sqrt_exponent_regular i x hi)) (sqrt_exponent_real i x)

theorem sqrt_factors (i x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF sqrtF sqrtIntegerF) sqrtFactorF
      (multiplyData sqrtF sqrtIntegerF (sqrtData x) (sqrtIntegerData i)) (sqrtFactorData i x) :=
  exponential_sum CF productF (CD x) (halfLogData i)
    (GaussianStirlingConstant.name_regular x) (half_log_regular i hi)

theorem sqrt_factor_square (i x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF sqrtFactorF sqrtFactorF) (multiplyF doubledPiF constantF)
      (multiplyData sqrtFactorF sqrtFactorF (sqrtFactorData i x) (sqrtFactorData i x))
      (multiplyData doubledPiF constantF (doubledPiData x) (fraction i one)) := by
  ipra_name_ring with [sqrt_regular (Γ := Γ) x, sqrt_integer_regular i hi,
    sqrt_factors i x hi, sqrt_square (Γ := Γ) x, sqrt_integer_square i hi]

theorem conventional_first_factors (i x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF firstFactorsF) denominatorCoreF
      (multiplyData constantF firstFactorsF (fraction i one) (firstFactorsData i one x))
      (denominatorCoreData i x) := by
  have hs : Γ ⊢[PRAAx] source i one := .andI hi (le_refl one)
  have hp : Γ ⊢[PRAAx] pointCN powerF (powerData i one) :=
    exponential_regular _ _ (product_regular i one hs)
  dsimp only [firstFactorsData, denominatorCoreData]
  ipra_name_ring with [sqrt_regular (Γ := Γ) x, hp, sqrt_integer_regular i hi,
    scaled_power_split i hi, sqrt_factors i x hi]

theorem conventional_denominator (i x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] crossEquivalent factorialDenominatorF conventionalDenominatorF
      (factorialDenominatorData i x) (conventionalDenominatorData i x) := by
  have hff : Γ ⊢[PRAAx] pointCN firstFactorsF (firstFactorsData i one x) :=
    multiply_fast _ _ _ _ (sqrt_regular x)
      (exponential_regular _ _ (product_regular i one (.andI hi (le_refl one))))
  have hD : Γ ⊢[PRAAx] pointCN decayF (decayData i one) :=
    exponential_regular _ _ (negative_fast constantF _ (constant_regular _))
  dsimp only [factorialDenominatorData, GaussianStirlingMultiplicative.denominatorData, conventionalDenominatorData]
  ipra_name_ring with [hff, hD, conventional_first_factors i x hi]

theorem conventional_denominator_inverse (i x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF conventionalDenominatorF factorialReciprocalF) oneF
      (multiplyData conventionalDenominatorF factorialReciprocalF
        (conventionalDenominatorData i x) (factorialReciprocalData i x)) (normalizationData i one x) := by
  have hs : Γ ⊢[PRAAx] source i one := .andI hi (le_refl one)
  have hR : Γ ⊢[PRAAx] pointCN factorialReciprocalF (factorialReciprocalData i x) :=
    multiply_fast _ _ _ _ (constant_regular _)
      (exponential_regular _ _ (negative_fast normalizationF _ (normalization_regular i one x hs)))
  ipra_name_ring with [hR, conventional_denominator i x hi, factorial_denominator_inverse i x hi]

theorem actual_conventional_factorial_denominator_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (le one (var 0) ⟶ crossEquivalent factorialDenominatorF conventionalDenominatorF
      (factorialDenominatorData (var 0) (var 1)) (conventionalDenominatorData (var 0) (var 1))) :=
  closeUniv 2 (.impI (conventional_denominator _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianStirlingFactorialRobbinsDenominator
