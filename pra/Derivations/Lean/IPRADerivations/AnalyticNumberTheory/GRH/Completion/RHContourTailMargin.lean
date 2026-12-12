import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailBarrier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRowBound
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianNonnegativePowerUpper

/-! Doubling the upper barrier leaves room for both the exponential
observation error and the error in the stored real centre. The actual
coefficient of the power in the signed weight is therefore four. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianNonnegativePowerUpper (radius_real_represents)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalHorner (canonical qadd qmul qadd_canonical)
open GaussianRationalL1 (nonnegative_of_lower nonnegative_of_representation)
open GaussianRationalMetric (qsub bounded distanceBounded comparison_of_cleared)
open GaussianRationalReciprocal (bound_congr)
open PrimeRemainderPositiveLaplaceBarrier (barrier)
open PrimeRemainderPositiveLaplaceBarrierAgreement (barrierClock)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample sample_positive)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianEmbedding (axis axis_add axis_multiply axis_negative)
open RationalHalfNinthProductLower (add_negative_cancel)
open RationalValueBounds (upper_of_radius upper_mono upper_order_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem positive_near (z a b u v : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hv : Γ ⊢[PRAAx] le one v)
    (hz : Γ ⊢[PRAAx] axis z) (cz : Γ ⊢[PRAAx] canonical z)
    (near : Γ ⊢[PRAAx] distanceBounded (radiusPoint a b) z u v)
    (small : Γ ⊢[PRAAx] le (u*b) (a*v)) :
    Γ ⊢[PRAAx] positive z := by
  have low : Γ ⊢[PRAAx] rationalLE (fraction (zero+a) b) (fstT (radiusPoint a b)) :=
    comparison_of_cleared _ _ _ _ _ _ hb hb (fraction_represents _ _ hb)
      (radius_real_represents a b hb) (by ipra_le!)
  have move := upper_mono _ _ _ _ _ _ hv
    (upper_of_radius _ _ _ _ (GaussianCoordinateRadius.coordinates _ _ _ _ hv near).andE₁) small
  have order := RationalConvexEndpointBudget.order_of_upper _ _ _ _ hb
    (upper_order_left _ _ _ _ _ low move)
  ipra_rw [← TwistThetaDetectorPanelMass.add_fraction_same zero a b hb] at order
  have both := GaussianRationalSyntheticBounds.add_monotone _ _ _ _ order
    (RationalArgmin.reflexive (RationalArithmetic.negative (fraction a b)))
  have orig := rationalLE_congr (add_negative_cancel (fraction zero b) _
    (RationalNormalForm.normalize_well_formed _ _ hb)) (add_negative_cancel _ _ cz.andE₂.andE₁) both
  exact .andI hz (nonnegative_of_lower _ _
    (nonnegative_of_representation _ _ _ hb (fraction_represents zero b hb)) orig)

def tailCoefficient : PTm n := radiusPoint (num 4) one

def slack (t B κ κ₀ : PTm n) := qadd (qsub (qmul tailCoefficient t) B) (qsub κ κ₀)

private theorem estimate (t B κ κ₀ U : PTm n) (hU : Γ ⊢[PRAAx] le one U)
    (ht : Γ ⊢[PRAAx] distanceBounded B (qmul (radiusPoint two one) t) (num 5) U)
    (hc : Γ ⊢[PRAAx] distanceBounded κ κ₀ one U) :
    Γ ⊢[PRAAx] distanceBounded B (slack t B κ κ₀) (num 11) U := by
  let d := radiusPoint (two : PTm n) one
  have e : Γ ⊢[PRAAx] qsub (qmul d (qsub B (qmul d t))) (qsub κ κ₀) ≐
      qsub B (slack t B κ κ₀) := by
    ipra_gauss_eq using [d,slack,tailCoefficient,radiusPoint,GaussianDominantPairAlgebra.radiusNumerator]
  have hd : Γ ⊢[PRAAx] bounded d two one := radius_bounded _ _ (le_refl _)
  unfold distanceBounded at ht hc
  refine bound_congr e (.eqRefl _) (.eqRefl _) ?_
  ipra_bound_arith with [ht,hc,hd,hU]

theorem positive_slack (a b j u p r T κ κ₀ : PTm n)
    (hab : Γ ⊢[PRAAx] le b a) (hb : Γ ⊢[PRAAx] le one b)
    (hT : Γ ⊢[PRAAx] le one T) (ha : Γ ⊢[PRAAx] le a (b*T))
    (hu : Γ ⊢[PRAAx] le (barrierClock (j+succ j) r) u)
    (hp : Γ ⊢[PRAAx] le r p) (hr : Γ ⊢[PRAAx] le (num 11*T) (two*unit r))
    (hκ : Γ ⊢[PRAAx] axis κ) (h₀ : Γ ⊢[PRAAx] axis κ₀)
    (hc : Γ ⊢[PRAAx] distanceBounded κ κ₀ one (unit r)) :
    let w := succ (j+succ j)
    let B := radiusPoint (barrier a b j w (unit u)) (unit u)
    Γ ⊢[PRAAx] positive (slack (sample p a b j w) B κ κ₀) := by
  intro w B
  have near := RHContourTailBarrier.close a b j (j+succ j) u p r hab hb hu hp
  have he := estimate _ _ _ _ _ (unit_positive r) near hc
  have floor := RHContourTailBarrier.lower a b j (j+succ j) (unit u) T hab hb hT ha
    (le_trans (le_add_right _ _) (le_succ_self _))
  refine positive_near _ _ _ _ _ (unit_positive u) (unit_positive r) ?_ (qadd_canonical _ _) he ?_
  · have real : Γ ⊢[PRAAx] axis (tailCoefficient : PTm n) :=
      (actual_positive_fraction _ _ (le_refl _)).andE₁
    exact axis_add _ _ (axis_add _ _ (axis_multiply _ _ real (sample_positive _ _ _ _ _).andE₁)
      (axis_negative _ (actual_positive_fraction _ _ (unit_positive u)).andE₁))
      (axis_add _ _ hκ (axis_negative _ h₀))
  · apply Common.mul_cancel_le hT
    ipra_le! with [mul_le_mul_right (unit u) hr,mul_le_mul_right (unit r) floor]

#print axioms positive_near
#print axioms positive_slack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailMargin
