import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusLowerBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianEnvelope
import IPRADerivations.Core.RewriteTactics

/-! Identify the natural-magnitude encoding with the literal finite Gaussian weight. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianReadback

open_ipra
open LeanProofs.IPRA.Analysis
open TwistThetaGaussianEnvelope (envelope weightNumerator weightDenominator)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveExponentialProduct (positive_scalar_sum)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open GaussianDominantPairAlgebra (radiusPoint radius_multiply radius_power)
open GaussianPositiveRealArithmetic (numerator positive_as_radius)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power reciprocal)
open RationalSupMetric (denominatorOf)
open GaussianRationalLowerBounds (reciprocal_radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The degree-j theta monomial divided by the actual finite positive Taylor sum. -/
abbrev literalWeight (A B U V j K : PTm n) : PTm n :=
  qmul (power (radiusPoint A B) j)
    (reciprocal (scalarSum (radiusPoint (U*(A*A)) (V*(B*B))) K))

/-- The two natural numbers in the envelope give exactly the literal quotient. -/
theorem weight_readback (A B U V j K : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hV : Γ ⊢[PRAAx] le one V) (hc : Γ ⊢[PRAAx] le (two*V) U) (hK : Γ ⊢[PRAAx] le two K) :
    Γ ⊢[PRAAx] literalWeight A B U V j K ≐
      radiusPoint (weightNumerator A B U V j K) (weightDenominator A B U V j K) := by
  let a := U*(A*A)
  let b := V*(B*B)
  let s := scalarSum (radiusPoint a b) K
  let N := numerator (fstT s)
  let D := denominatorOf (fstT s)
  have hb := positive_product V (B*B) hV (positive_product B B hB hB)
  have denominator := (envelope A B U V zero K hB hV hc (zero_le one) hK).andE₁
  dsimp only [weightDenominator] at denominator
  ipra_rw [pw_zero B, one_mul N] at denominator
  have readback := positive_as_radius s
    (GaussianRationalFiniteSum.sum_canonical scalarBody (succ K) (radiusPoint a b))
    (positive_scalar_sum _ K (actual_positive_fraction a b hb))
  have inverse := (GaussianNameReciprocal.reciprocal_congr readback).eqTrans
    (reciprocal_radius denominator (RationalArgmin.denominator_positive (fstT s)))
  exact (qmul_congr (radius_power A B j hB) inverse).eqTrans
    (radius_multiply (pw A j) (pw B j) D N (pw_one_le hB j) denominator)

#print axioms weight_readback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianReadback
