import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistChoiceCount
import IPRADerivations.Foundations.PowerTactics

/-! # Integer schedule for the damped theta strip

Write `S = qW` and `T = S^k`. The normalization uses the linear
exponent `(2J/3)(log 2)z`, where `J` is the binary length of
`S^(k+4)`, and the quadratic exponent `z²/(h+1)²`.
The prefactor is `S⁻⁴`. The horizontal edges are at
`|Im z| = 65536(h+1)²T⁵`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripNormalizationSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_double)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The binary index of the unnormalized right-edge growth `S^(k+4)`. -/
def slopeIndex (S k : PTm n) : PTm n := binaryLength (pw S (k+num 4))

def dampingDenominator (h : PTm n) : PTm n := succ h*succ h

def stripHeight (S k h : PTm n) : PTm n :=
  num 65536*dampingDenominator h*pw (pw S k) (num 5)

def exponentRadius (S k h : PTm n) : PTm n :=
  let B := stripHeight S k h+two
  slopeIndex S k*B+B*B

/-- The cleared right-edge comparison after division by `S⁴`. -/
theorem right_scale (S k : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (pw two (slopeIndex S k)) (two*pw S k*pw S (num 4)) :=
  le_congr (.eqRefl _) (by ipra_pow_eq) (binary_length_double _ (pw_one_le hS _))

/-- The scheduled width pays the extra factor of two used in the interior
growth estimate, even when the width has subsequently been increased. -/
theorem base_large (q k h W : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le one k)
    (hW : Γ ⊢[PRAAx] le (TwistChoiceCount.width q k h) W) :
    Γ ⊢[PRAAx] le (pw two k) (q*W) := by
  have factor : Γ ⊢[PRAAx] le one (two*(num 12*TwistChoiceCount.meanConst k*(q*q))) := by
    unfold TwistChoiceCount.meanConst
    ipra_pos with [hq, hk]
  have paid : Γ ⊢[PRAAx] le k (two*TwistChoiceCount.slack q k) :=
    le_congr (one_mul _) (by unfold TwistChoiceCount.slack; ipra_ring)
      (mul_le_mul_right k factor)
  have index : Γ ⊢[PRAAx] le k (TwistChoiceCount.widthExponent q k h) := by
    unfold TwistChoiceCount.widthExponent
    ipra_le! with [paid]
  have bound : Γ ⊢[PRAAx] le (pw two k) W :=
    le_trans (pw_le_pw_exp Common.one_le_two index) hW
  ipra_le! with [bound, hq]

/-- On the target line `Re z ≥ 9/k`, the linear exponential's exponent
relative to base two, multiplied by `k`, is at least `6J`.
Here `Re z` is represented by the fraction `N/D`. -/
theorem target_exponent (S k N D : PTm n)
    (h : Γ ⊢[PRAAx] le (num 9*D) (k*N)) :
    Γ ⊢[PRAAx] le (num 6*slopeIndex S k*(num 3*D)) (k*(two*slopeIndex S k*N)) := by
  ipra_le!

/-- Raising the desired interior gain to the power `k` reduces it to
the dyadic comparison for the slope index. The factor `2²⁴` permits
a fixed loss from both the Gaussian damping and the boundary estimate. -/
theorem target_scale (S k : PTm n) (hS : Γ ⊢[PRAAx] le (pw two k) S) :
    Γ ⊢[PRAAx] le (pw (pw two (num 24)*pw S (num 6)) k)
      (pw two (num 6*slopeIndex S k)) := by
  have surplus := pw_le_pw (num 24) hS
  have left := mul_le_mul_right (pw S (num 6*k)) surplus
  have rel : Γ ⊢[PRAAx] le (pw S (k+num 4)) (pw two (slopeIndex S k)) :=
    (binary_length_correct _).andE₁
  exact le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) left)
    (le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw (num 6) rel))

theorem damping_denominator_positive (h : PTm n) :
    Γ ⊢[PRAAx] le one (dampingDenominator h) := by
  unfold dampingDenominator
  ipra_pos

/-- At the horizontal edge, the factor from exponential decay pays the
linear height growth of the input analytic bound. -/
theorem horizontal_budget (S k h : PTm n) :
    Γ ⊢[PRAAx] le (num 736*dampingDenominator h*pw (pw S k) (num 5))
      (stripHeight S k h) := by
  unfold stripHeight
  ipra_le!

#print axioms right_scale
#print axioms base_large
#print axioms target_exponent
#print axioms target_scale
#print axioms horizontal_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripNormalizationSchedule
