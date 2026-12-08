import IPRADerivations.Analysis.Stirling.Robbins.GaussianStirlingFactorialRobbinsDenominator
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# The cleared conventional factorial Stirling ratio

The actual named ratio times n^n sqrt(2 Pi n) equals the exact
factorial times the original exp(n). Both exponential factors use
their original independent clocks.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianStirlingFactorialRobbinsConventionalRatio

open_ipra
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFactorialValues (factorialValue)
open GaussianGammaFiniteApproximantName (exponential_input exponentialInputData)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameBounds (U)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (negativeF negativeData negative_fast oneF)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianStirlingFactorialRobbinsDenominator (denominatorCoreF denominatorCoreData sqrt_factor_regular
  conventionalDenominatorData conventional_denominator_inverse)
open GaussianStirlingFactorialRobbinsQuotient (factorialRatioF factorialRatioData factorialReciprocalF factorialReciprocalData)
open GaussianStirlingLogDuplication (exponential_regular)
open GaussianStirlingMultiplicative (decayF decayData)
open GaussianStirlingMultiplicativeAlgebra (normalizationF normalizationData normalization_regular)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "E" => GaussianRadiusExponentialName.nameF
local notation "ed" => exponentialInputData

abbrev naturalExpF : PR 2 := E constantF
def naturalExpData (i : PTm n) : PTm n := ed constantF (fraction i one)
abbrev numeratorF : PR 2 := multiplyF constantF naturalExpF
def numeratorData (i : PTm n) : PTm n := multiplyData constantF naturalExpF (factorialValue i) (naturalExpData i)

private theorem decay_times_exp (i y : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF decayF naturalExpF) oneF
      (multiplyData decayF naturalExpF (decayData i one) (naturalExpData i)) y := by
  let c := fraction i one
  let R := U constantF c
  let V := U (negativeF constantF) (negativeData c)
  have h := constant_regular (Γ := Γ) c
  have qi := exponential_input constantF c h
  have neg := negative_fast constantF c h
  have vi := exponential_input (negativeF constantF) (negativeData c) neg
  have ri := GaussianExponentialInverse.negative_input constantF R c qi
  have _xp := exponential_regular _ _ h
  have _yp := exponential_regular _ _ neg
  have _move : Γ ⊢[PRAAx] crossEquivalent decayF decayF (decayData i one)
      (GaussianRadiusExponentialName.data R (negativeData c)) :=
    GaussianExponentialRadiusIndependence.same_input_cross (negativeF constantF) V R _ vi ri
  have _inv : Γ ⊢[PRAAx] crossEquivalent (multiplyF naturalExpF decayF) oneF
      (multiplyData naturalExpF decayF (naturalExpData i)
        (GaussianRadiusExponentialName.data R (negativeData c))) c :=
    GaussianExponentialInverse.exponential_inverse constantF R c qi
  ipra_name_ring using [naturalExpData]

private theorem reciprocal_regular (i x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] pointCN factorialReciprocalF (factorialReciprocalData i x) :=
  multiply_fast _ _ _ _ (constant_regular _)
    (exponential_regular _ _ (negative_fast normalizationF (normalizationData i one x)
      (normalization_regular i one x (.andI hi (le_refl one)))))

theorem reciprocal_times_core (i x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF factorialReciprocalF denominatorCoreF) naturalExpF
      (multiplyData factorialReciprocalF denominatorCoreF (factorialReciprocalData i x) (denominatorCoreData i x))
      (naturalExpData i) := by
  have _fr := reciprocal_regular i x hi
  have _gr : Γ ⊢[PRAAx] pointCN denominatorCoreF (denominatorCoreData i x) :=
    multiply_fast _ _ _ _ (constant_regular _) (sqrt_factor_regular i x hi)
  have nr := constant_regular (Γ := Γ) (fraction i one)
  have _dr : Γ ⊢[PRAAx] pointCN decayF (decayData i one) :=
    exponential_regular _ _ (negative_fast constantF _ nr)
  have _pr : Γ ⊢[PRAAx] pointCN naturalExpF (naturalExpData i) := exponential_regular _ _ nr
  have _h1 := decay_times_exp (Γ := Γ) i (naturalExpData i)
  have _h2 := conventional_denominator_inverse i x hi
  ipra_name_ring using [conventionalDenominatorData]

theorem cleared_conventional_ratio (i x : PTm n) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF factorialRatioF denominatorCoreF) numeratorF
      (multiplyData factorialRatioF denominatorCoreF (factorialRatioData i x) (denominatorCoreData i x))
      (numeratorData i) := by
  have _fr := reciprocal_regular i x hi
  have _gr : Γ ⊢[PRAAx] pointCN denominatorCoreF (denominatorCoreData i x) :=
    multiply_fast _ _ _ _ (constant_regular _) (sqrt_factor_regular i x hi)
  have _pr := exponential_regular constantF (fraction i one) (constant_regular (Γ := Γ) _)
  have _hCore := reciprocal_times_core i x hi
  ipra_name_ring using [factorialRatioData, numeratorData]

theorem actual_conventional_factorial_ratio_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (le one (var 0) ⟶ crossEquivalent (multiplyF factorialRatioF denominatorCoreF) numeratorF
      (multiplyData factorialRatioF denominatorCoreF (factorialRatioData (var 0) (var 1))
        (denominatorCoreData (var 0) (var 1))) (numeratorData (var 0))) :=
  closeUniv 2 (.impI (cleared_conventional_ratio _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianStirlingFactorialRobbinsConventionalRatio
