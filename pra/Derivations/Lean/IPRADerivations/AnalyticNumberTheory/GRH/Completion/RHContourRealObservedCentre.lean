import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumChartZero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundAbstract
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoOrder

/-! At a real stage, the observed zeroth moment compares the positive
window directly to the model chart at its center. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealObservedCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinitePolePilotTransfer (coefficientRows rows_at)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (canonical evaluate qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalLowerBounds (lower)
open GaussianRationalReciprocal (qone)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open JoinNoGoOrder (lower_one)
open GaussianPositiveRealArithmetic (positive positive_one positiveTerms positive_sum sign)
open PoleSumChartZero (evaluate_zero)
open RationalPositiveUpper (upper_of_sign)
open PositivityBoundAbstract (positivity_upper upperNum upperDen)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open RHContourRealMass (constant_column)
open RationalValueBounds (upper upper_congr upper_of_radius upper_triangle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem distance_at_zero (W V : PTm 2) (N y d Q k : PTm n)
    (len : Γ ⊢[PRAAx] length Q ≐ succ d)
    (can : Γ ⊢[PRAAx] canonicalCoefficients Q d (succ d))
    (obs : Γ ⊢[PRAAx] coefficientRows W V N d y Q k) :
    Γ ⊢[PRAAx] distanceBounded (sum W N y) (evaluate Q qzero) one (unit k) := by
  have row := rows_at W V N d y Q k zero obs (zero_lt_succ d)
  have atZero : Γ ⊢[PRAAx] canonical (coefficient Q d zero) := by
    ipra_elim can at zero with [zero_lt_succ d] using [canonicalCoefficients]
  have read : Γ ⊢[PRAAx] coefficient Q d zero ≐ entry Q d := by
    unfold coefficient
    ipra_rw [monus_zero]
  have hcan := GaussianRationalHorner.canonical_congr read.eqSymm atZero
  have eval := (evaluate_zero Q d len).eqTrans (show Γ ⊢[PRAAx] qadd qzero (entry Q d) ≐ entry Q d by
    ipra_gauss_eq with [hcan])
  exact distance_congr (constant_column W V N y) (read.eqTrans eval.eqSymm)
    (by unfold unit; ipra_rw [mul_zero,pw_zero]) (.eqRefl _) row

theorem nonnegative_at_zero (W V : PTm 2) (N y d Q k : PTm n)
    (len : Γ ⊢[PRAAx] length Q ≐ succ d)
    (can : Γ ⊢[PRAAx] canonicalCoefficients Q d (succ d))
    (obs : Γ ⊢[PRAAx] coefficientRows W V N d y Q k)
    (signs : Γ ⊢[PRAAx] positiveTerms W N y) :
    Γ ⊢[PRAAx] upper (fstT (qzero : PTm n)) (fstT (evaluate Q qzero)) one (unit k) := by
  have positive := positive_sum W N y signs
  have first := upper_of_sign _ _ (RationalGaussianRealPart.real_zero_represents one) positive.andE₂
  have near := distance_at_zero W V N y d Q k len can obs
  have last := upper_of_radius _ _ _ _ (GaussianCoordinateRadius.coordinates _ _ _ _ (unit_positive k) near).andE₁
  exact upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (upper_triangle _ _ _ _ _ _ _ first last)

/-- Use the zeroth observation to bound the untwisted root sum in
a real-axis margin step. The correction is read directly from the
observed polynomial at zero, with a bound only for its negative half. -/
theorem root_upper (W V : PTm 2) (N y d Q p G Hp Hm C k Su St E2n E2d Bmn Bmd kl kv Bcn Bcd : PTm n)
    (len : Γ ⊢[PRAAx] length Q ≐ succ d)
    (can : Γ ⊢[PRAAx] canonicalCoefficients Q d (succ d))
    (obs : Γ ⊢[PRAAx] coefficientRows W V N d y Q p)
    (signs : Γ ⊢[PRAAx] positiveTerms W N y)
    (read : Γ ⊢[PRAAx] evaluate Q qzero ≐ qsub G (qsub Hp Hm))
    (headPos : Γ ⊢[PRAAx] sign (fstT Hp))
    (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    (model : Γ ⊢[PRAAx] distanceBounded G (qsub C (qmul k (qsub Su St))) E2n E2d)
    (factorPos : Γ ⊢[PRAAx] positive k)
    (factorLower : Γ ⊢[PRAAx] lower k kl kv)
    (regular : Γ ⊢[PRAAx] bounded C Bcn Bcd)
    (hBm : Γ ⊢[PRAAx] le one Bmd) (hE2 : Γ ⊢[PRAAx] le one E2d)
    (hkl : Γ ⊢[PRAAx] le one kl) (hkv : Γ ⊢[PRAAx] le one kv) (hBc : Γ ⊢[PRAAx] le one Bcd) :
    Γ ⊢[PRAAx] upper (fstT Su) (fstT St)
      (upperNum one (unit p) one one Bmn Bmd E2n E2d kv Bcn Bcd)
      (upperDen (unit p) one Bmd E2d kl Bcd) := by
  let H := qsub G (qsub Hp Hm)
  have identity : Γ ⊢[PRAAx] qmul qone H ≐ H :=
    (qmul_commutative _ _).eqTrans (qmul_one_right _ (qsub_canonical _ _))
  have agree : Γ ⊢[PRAAx] distanceBounded (sum W N y) (qmul qone H) one (unit p) :=
    distance_congr (.eqRefl _) (read.eqTrans identity.eqSymm) (.eqRefl _) (.eqRefl _)
      (distance_at_zero W V N y d Q p len can obs)
  exact positivity_upper (sum W N y) G Hp Hm qone C k Su St one (unit p) one one Bmn Bmd
    E2n E2d kl kv Bcn Bcd (unit_positive p) (le_refl _) (le_refl _) hBm hE2 hkl hkv hBc
    (positive_sum W N y signs).andE₂ agree positive_one lower_one headPos headNeg model
    factorPos factorLower regular

#print axioms distance_at_zero
#print axioms nonnegative_at_zero
#print axioms root_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealObservedCentre
