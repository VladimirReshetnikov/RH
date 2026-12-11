import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianNamedDyadicExponentialBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripRightExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripLeftBoundary
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.OrderTactics

/-! # Right boundary of the literal damped theta polynomial -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripRightBoundary

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open TwistThetaStripDampedPolynomial (damped exponent prefactor)
open TwistThetaStripExponentialSchedule (cutoff exponent_disk scheduled_evaluation)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripNormalizationSchedule (slopeIndex exponentRadius stripHeight right_scale)
open TwistThetaStripRightExponent (dyadicIndex doubled_exponent_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def harmonicClock (S k : PTm n) : PTm n :=
  GaussianDyadicLogObservationOrder.clock (dyadicIndex S k)

/-- The square-root dyadic majorant costs at most `64 T S⁴` before
applying the prefactor and the analytic right-edge estimate. -/
theorem right_payment (S k : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (unit (slopeIndex S k+num 5)) (num 64*pw S k*pw S (num 4)) :=
  le_congr (by ipra_pow_eq using [unit]) (by ipra_ring)
    (mul_le_mul_right (num 32) (right_scale S k hS))

/-- The original right-edge decay of the input polynomial pays the right
boundary of the exact damped polynomial, including Taylor observation
slack. The proof applies at every rational node in the strip provided
the indicated input cap holds there. -/
theorem right_boundary_bound (P N S k h p j A D M : PTm n) (B : ZT n)
    (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hp : Γ ⊢[PRAAx] le (harmonicClock S k) p)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hz : Γ ⊢[PRAAx] bounded (node A B D) (stripHeight S k h+two) one)
    (hM : Γ ⊢[PRAAx] bounded (evaluate P (node A B D)) M (pw S k)) :
    Γ ⊢[PRAAx] bounded
      (evaluate (damped P N S k h p (cutoff S k h j)) (node A B D))
      ((num 64*unit j+num 6)*M) (unit j) := by
  let z := node A B D
  let T := pw S k
  let U := pw S (num 4)
  let V := unit j
  let J := slopeIndex S k
  have ind : Γ ⊢[PRAAx] succ (dyadicIndex S k) ≐ two*(J+num 5) := by
    unfold dyadicIndex
    dsimp only [J]
    ipra_ring
  have expCap := GaussianNamedDyadicExponentialBound.constant_bound
    (exponent S k h p z) (exponentRadius S k h) (dyadicIndex S k) p (J+num 5) j
    (exponent_disk S k h p z hz) ind hp (doubled_exponent_le S k h p A D B hD hx)
  have hv := unit_positive (Γ := Γ) j
  have ht := pw_one_le hS k
  have hu := pw_one_le hS (num 4)
  have hvt := positive_product _ _ hv ht
  have huv := positive_product _ _ hu hvt
  have mid := bounded_product _ _ _ _ _ _ hv ht expCap hM
  have total := bounded_product _ _ _ _ _ _ hu hvt (TwistThetaStripLeftBoundary.prefactor_bound S hS) mid
  have scale := right_payment S k hS
  have tu := positive_product _ _ ht hu
  have paid : Γ ⊢[PRAAx] le ((one*((unit (J+num 5)*V+num 6)*M))*V)
      (((num 64*V+num 6)*M)*(U*(V*T))) := by
    ipra_le! with [scale, tu]
  exact bound_congr (scheduled_evaluation P N S k h p j z hP).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ huv hv paid total)

#print axioms right_payment
#print axioms right_boundary_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripRightBoundary
