import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianComplexMass
import IPRADerivations.Analysis.Gamma.HalfInteger.EulerProducts.GaussianGammaHalfEulerSquare
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianRationalExponentialMagnitude

/-! Each original complex-volume density observation is a positive
rational with norm at most one. Its actual sampled reciprocal
denominator is retained in arbitrary dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianDensitySample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianArctangentDivisionAngles (quarterNumerator quarterDenominator)
open GaussianFastValueCut (exponent)
open GaussianGammaHalfPiName (meshAt clearing)
open GaussianNameReciprocal (modulus anchor lower_norm_positive)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianPositiveRealArithmetic (positive_congr positive_power)
open GaussianRationalAxisMajorant (dominates)
open GaussianRationalHorner (qmul ofGaussian_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (power power_canonical reciprocal reciprocal_canonical reciprocal_identity bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalSchurGaussianComplexMass (piF densityF densityPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def piClock (p : PTm n) := exponent (modulus zero) p+anchor zero
def piNumerator (p : PTm n) := num 4*BaselQuadrature.Q (meshAt p) (clearing p)

private theorem pi_comparison (p : PTm n) :
    Γ ⊢[PRAAx] le one (quarterDenominator p) ⋏ le (two*quarterDenominator p) (piNumerator p) := by
  have hD := GaussianRationalPolynomialExponential.factorial_positive (Γ := Γ) (clearing p)
  have cmp := mul_le_mul_left two (GaussianArctangentDivisionAngleGaps.quarter_lower (Γ := Γ) p)
  have eq : Γ ⊢[PRAAx] two*quarterNumerator p ≐ piNumerator p := by
    unfold quarterNumerator piNumerator GaussianArctangentExponentialPrefix.total BaselQuadrature.Q
    ipra_ring
  exact .andI hD (le_congr (.eqRefl _) eq cmp)

/-- The actual normalization observation is the reciprocal of the π
sample at the clock chosen by the existing reciprocal name. -/
theorem at_sample (p x : PTm n) :
    Γ ⊢[PRAAx] ap2 densityF p (densityPoint x) ≐ fraction (quarterDenominator (piClock p)) (piNumerator (piClock p)) := by
  let k := piClock p
  let A := piNumerator k
  let B := quarterDenominator k
  let q := ap2 piF k x
  let v := reciprocal q
  have cap := pi_comparison (Γ := Γ) k
  have hB := cap.andE₁
  have order := le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right B (le_succ_self one))) cap.andE₂
  have hA := le_trans hB order
  have ready : Γ ⊢[PRAAx] GaussianNameReciprocal.lower q one :=
    GaussianRationalLowerBounds.name_lower q two one (le_succ_self one) (le_refl one)
      (GaussianSineReflectionLower.original_pi_sample_lower k x)
  have actual := reciprocal_identity q (lower_norm_positive q one (le_refl one) ready)
  have pi_eq : Γ ⊢[PRAAx] q ≐ fraction A B := GaussianGammaHalfPiName.sample_at k x
  have inv := (qmul_congr pi_eq (.eqRefl (fraction B A))).eqTrans
    (GaussianGammaHalfEulerSquare.inverse_fraction A B hA hB)
  have unique := GaussianEulerBetaProductPascal.inverse_unique q v (fraction B A)
    (reciprocal_canonical q) (ofGaussian_canonical _ _ hA) actual inv
  exact (GaussianNameReciprocal.name_at piF zero x p).eqTrans
    ((GaussianExponentialReference.recode_fixed v (reciprocal_canonical q)).eqTrans unique)

/-- The actual sampled density power itself is a positive real majorant
for that same normalization, with norm at most one. -/
theorem power_control (p D x : PTm n) :
    let s := ap2 densityF p (densityPoint x)
    let W := power s D
    Γ ⊢[PRAAx] dominates W W ⋏ bounded W one one := by
  intro s W
  let k := piClock p
  let A := piNumerator k
  let B := quarterDenominator k
  have cap := pi_comparison (Γ := Γ) k
  have hB := cap.andE₁
  have order : Γ ⊢[PRAAx] le B A :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right B (le_succ_self one))) cap.andE₂
  have hA := le_trans hB order
  have sample : Γ ⊢[PRAAx] s ≐ fraction B A := at_sample p x
  have same := GaussianEulerDecayFactorBounds.fraction_is_radius_point B A hA
  have positive := positive_power s D (positive_congr (sample.eqTrans same).eqSymm
    (GaussianPositiveExponentialTermBound.actual_positive_fraction B A hA))
  have self := GaussianRationalExponentialMagnitude.positive_self W positive (power_canonical s D)
  have small : Γ ⊢[PRAAx] bounded s one one :=
    bound_congr sample.eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianEulerExponentCompactBounds.fraction_bound B A one hA
        (le_congr (.eqRefl _) (by ipra_ring) order))
  exact .andI (.andI positive.andE₁ (.andI positive.andE₂ self))
    (bound_congr (.eqRefl _) (GaussianPolynomialPerturbation.one_power D) (.eqRefl _)
      (GaussianRationalPowerDifference.bounded_power_integer s one D small))

#print axioms at_sample
#print axioms power_control

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianDensitySample
