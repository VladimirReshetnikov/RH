import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianNamedNegativeExponentialBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripHorizontalExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripLeftBoundary

/-! # Horizontal bounds for the literal damped theta polynomial -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripHorizontalBoundary

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open TwistThetaStripDampedPolynomial (damped prefactor exponent)
open TwistThetaStripExponentialSchedule (cutoff exponent_disk scheduled_evaluation)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaStripNormalizationSchedule
  (exponentRadius stripHeight dampingDenominator damping_denominator_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def horizontalCap (S k h : PTm n) : PTm n :=
  num 184*pw (pw S k) (num 4)*stripHeight S k h

theorem horizontal_payment (S k h : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (num 14*horizontalCap S k h) (unit (stripHeight S k h)) := by
  let T := pw S k
  let C := dampingDenominator h
  let L := num 32768*C*pw T (num 5)
  have twice : Γ ⊢[PRAAx] two*L ≐ stripHeight S k h := by dsimp only [L,C,T,stripHeight]; ipra_ring
  have hT := pw_one_le hS k
  have hCT : Γ ⊢[PRAAx] le one (C*T) :=
    positive_product _ _ (damping_denominator_positive h) hT
  have cap : Γ ⊢[PRAAx] le (num 5152*pw T (num 4)) L := by
    have pay : Γ ⊢[PRAAx] le (num 5152) (num 32768*(C*T)) := by ipra_le! with [hCT]
    exact le_congr (.eqRefl _) (by dsimp only [L]; ipra_pow_eq)
      (mul_le_mul_right (pw T (num 4)) pay)
  have lo : Γ ⊢[PRAAx] le L (unit L) := le_trans (le_succ_self L) (RationalClosure.succ_le_two_pow L)
  have dyadic : Γ ⊢[PRAAx] unit L*unit L ≐ unit (stripHeight S k h) :=
    (pw_add two L L).eqSymm.eqTrans (congrAp2 powF ((by ipra_ring : Γ ⊢[PRAAx] L+L ≐ two*L).eqTrans twice) (.eqRefl two))
  have expanded : Γ ⊢[PRAAx] num 14*horizontalCap S k h ≐ (num 5152*pw T (num 4))*L :=
    (congrMul (.eqRefl (num 14)) (congrMul (.eqRefl (num 184*pw T (num 4))) twice.eqSymm)).eqTrans
      (by ipra_ring)
  exact le_trans (le_congr expanded.eqSymm (.eqRefl _) (mul_le_mul_right L cap))
    (le_congr (.eqRefl _) dyadic (sq_le_sq lo))

/-- Both horizontal edges cost at most `1/2` when the literal unnormalized
polynomial satisfies the indicated finite growth bound. -/
theorem horizontal_boundary_bound (P N S k h p j A D : PTm n) (B : ZT n)
    (hS : Γ ⊢[PRAAx] le one S) (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le (two*A) (num 3*D))
    (hy : Γ ⊢[PRAAx] zabs B ≐ stripHeight S k h*D)
    (hj : Γ ⊢[PRAAx] le (stripHeight S k h) j)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hz : Γ ⊢[PRAAx] bounded (node A B D) (stripHeight S k h+two) one)
    (hM : Γ ⊢[PRAAx] bounded (evaluate P (node A B D)) (horizontalCap S k h) one) :
    Γ ⊢[PRAAx] bounded
      (evaluate (damped P N S k h p (cutoff S k h j)) (node A B D)) one two := by
  let z := node A B D
  let Y := stripHeight S k h
  let V := unit j
  let U := unit Y
  let M := horizontalCap S k h
  have hDen := positive_product _ _ (unit_positive (Γ := Γ) Y) (unit_positive j)
  have small := GaussianNamedNegativeExponentialBound.constant_bound
    (exponent S k h p z) (exponentRadius S k h) Y j (exponent_disk S k h p z hz)
    (TwistThetaStripHorizontalExponent.horizontal_exponent_le S k h p A D B hS hk hD hx hy)
  have mid := bounded_product_one_right hDen small hM
  have precision : Γ ⊢[PRAAx] le U V := pw_le_pw_exp Common.one_le_two hj
  have paid := horizontal_payment S k h hS
  have cost : Γ ⊢[PRAAx] le (((V+num 6*U)*M)*two) (one*(U*V)) := by ipra_le! with [precision, paid]
  have half := bounded_radius_mono _ _ _ _ _ hDen Common.one_le_two cost mid
  have pref : Γ ⊢[PRAAx] bounded (prefactor S) one one :=
    GaussianCoefficientNameBounds.bounded_radius_mono_den (le_refl one) (pw_one_le hS (num 4))
      (TwistThetaStripLeftBoundary.prefactor_bound S hS)
  exact bound_congr (scheduled_evaluation P N S k h p j z hP).eqSymm (one_mul _) (.eqRefl _)
    (GaussianRationalReciprocal.bounded_product_one_left Common.one_le_two pref half)

#print axioms horizontal_payment
#print axioms horizontal_boundary_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripHorizontalBoundary
