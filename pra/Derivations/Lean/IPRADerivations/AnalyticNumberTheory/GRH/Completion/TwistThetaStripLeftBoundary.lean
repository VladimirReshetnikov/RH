import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripExponentCoordinates
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianNamedNonpositiveExponentialBound

/-! # Left boundary of the damped theta polynomial -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripLeftBoundary

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right)
open GaussianCoefficientNameBounds (unit unit_positive)
open TwistThetaStripDampedPolynomial (damped prefactor exponent)
open TwistThetaStripExponentialSchedule (cutoff exponent_disk scheduled_evaluation)
open TwistThetaStripExponentCoordinates (node left_exponent_nonpositive)
open TwistThetaStripNormalizationSchedule (exponentRadius stripHeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefactor_bound (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (prefactor S) one (pw S (num 4)) := by
  have positive := pw_one_le hS (num 4)
  have eq := (GaussianStirlingOddCoefficients.fraction_embed one _ positive).eqTrans
    (GaussianEulerDecayFactorBounds.fraction_is_radius_point one _ positive)
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianDominantPairAlgebra.radius_bounded one _ positive)

/-- At a point on the left boundary, a norm bound for the unnormalized
polynomial is reduced by the full prefactor `S⁴`, with only the explicit
finite exponential observation allowance. -/
theorem left_boundary_bound (P N S k h p j M : PTm n) (B : ZT n) (D : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hz : Γ ⊢[PRAAx] bounded (node zero B D) (stripHeight S k h+two) one)
    (hM : Γ ⊢[PRAAx] bounded (evaluate P (node zero B D)) M one) :
    Γ ⊢[PRAAx] bounded
      (evaluate (damped P N S k h p (cutoff S k h j)) (node zero B D))
      ((unit j+num 5)*M) (pw S (num 4)*unit j) := by
  let z := node zero B D
  have magnitude := GaussianNamedNonpositiveExponentialBound.constant_bound
    (exponent S k h p z) (exponentRadius S k h) j
    (exponent_disk S k h p z hz) (left_exponent_nonpositive S k h p B D hD)
  have mid := bounded_product_one_right (unit_positive j) magnitude hM
  have bound := bounded_product _ _ _ _ _ _ (pw_one_le hS (num 4)) (unit_positive j)
    (prefactor_bound S hS) mid
  exact bound_congr (scheduled_evaluation P N S k h p j z hP).eqSymm (one_mul _) (.eqRefl _) bound

#print axioms left_boundary_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripLeftBoundary
