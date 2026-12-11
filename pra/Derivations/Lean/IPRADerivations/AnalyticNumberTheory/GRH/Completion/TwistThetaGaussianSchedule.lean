import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianReadback
import IPRADerivations.Analysis.Trigonometry.Arctangent.DivisionAngles.GaussianArctangentDivisionAngleGaps
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianCompactLogarithmBounds

/-! The original positive rational sample of pi and the original
reciprocal exponential clock are admissible for the finite Gaussian
theta weights. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaHalfPiName (nameF meshAt clearing observation)
open GaussianArctangentDivisionAngles (quarterNumerator quarterDenominator)
open GaussianArctangentDivisionAngleGaps (quarter_lower)
open GaussianRationalHorner
  (qmul canonical_unique ofGaussian_canonical ofGaussian_represents represents_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianDominantPairAlgebra (radiusPoint radius_represents)
open GaussianRationalReciprocal (power)
open GaussianRationalPolynomialExponential (factorial_positive)
open GaussianPositiveRationalExponentialDecay
  (expF inverseData inverseQuery inverse_sample_at degree_in_cutoff)
open TwistThetaGaussianReadback (literalWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def piNumerator (p : PTm n) : PTm n := num 4*BaselQuadrature.Q (meshAt p) (clearing p)
def piDenominator (p : PTm n) : PTm n := quarterDenominator p

/-- The actual finite pi input satisfies the scale guards at every clock. -/
theorem pi_guard (p : PTm n) :
    Γ ⊢[PRAAx] le one (piDenominator p) ⋏ le (two*piDenominator p) (piNumerator p) := by
  refine .andI (factorial_positive (clearing p)) ?_
  refine le_congr (.eqRefl _) ?_ (mul_le_mul_left two (quarter_lower p))
  unfold piNumerator quarterNumerator GaussianArctangentExponentialPrefix.total BaselQuadrature.Q
  ipra_ring

/-- The unreduced numerator and denominator above represent the original
observation of the native pi name. -/
theorem pi_sample_at (p x : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF p x ≐ radiusPoint (piNumerator p) (piDenominator p) := by
  let A := piNumerator p
  let B := piDenominator p
  have hB := (pi_guard (Γ := Γ) p).andE₁
  refine (GaussianGammaHalfPiName.sample_at p x).eqTrans ?_
  refine canonical_unique _ _ _ B (ofGaussian_canonical _ _ hB) (ofGaussian_canonical _ _ hB) hB
    ?_ (radius_represents A B hB)
  exact represents_congr (.eqRefl _) (GaussianCompactLogarithmBounds.natural_native A) (.eqRefl _)
    (ofGaussian_represents _ _ hB)

/-- Use the original reciprocal observation cutoff, with room for at
least the quadratic Taylor term. -/
def cutoff (p A G : PTm n) : PTm n :=
  GaussianRadiusExponentialName.index (G*(A*A)+two) (inverseQuery p)

theorem cutoff_guard (p A G : PTm n) : Γ ⊢[PRAAx] le two (cutoff p A G) :=
  degree_in_cutoff (G*(A*A)) two (inverseQuery p)

/-- The scheduled finite quotient is exactly the original sample of the
reciprocal exponential at the rational argument G/H times (A/B)^2. -/
theorem scheduled_weight_at (p A B G H j : PTm n) :
    Γ ⊢[PRAAx] literalWeight A B G H j (cutoff p A G) ≐
      qmul (power (radiusPoint A B) j)
        (ap2 (GaussianNameReciprocal.nameF expF) p (inverseData (G*(A*A)) (H*(B*B)) two)) :=
  qmul_congr (.eqRefl _) (inverse_sample_at (G*(A*A)) (H*(B*B)) two p).eqSymm

#print axioms pi_sample_at
#print axioms scheduled_weight_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianSchedule
