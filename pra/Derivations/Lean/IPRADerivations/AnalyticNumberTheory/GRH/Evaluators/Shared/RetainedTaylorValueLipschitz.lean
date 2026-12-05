import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightDividedDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorUniformValueBound

/-! A single Lipschitz constant works for the original retained Taylor
polynomials at every degree and clock on the report disk, for steps of
length at most one. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorValueLipschitz

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalContractiveDifference (dividedValue value_increment divided_derivative_bound)
open GaussianRationalPolynomialDilation (dilated dilation_evaluation)
open GaussianRationalTravelScaling (radius ratio inverse inverse_unit)
open GaussianRationalDistanceOrder (distance_congr)
open RetainedTaylorDegreeBudget (magnitude innerNumerator outerNumerator)
open RetainedTaylorDegreeRefinement (normalized_query table_length recover_query)
open RetainedTaylorOuterBudget (cycle_floor_le_coefficient_precision corrected_outer_cap_le_magnitude)
open RetainedTaylorHornerRefinement (tableAt)
open QuarticTaylorBudgets (coefficientPrecisionFor termCountFor termCountFor_positive)
open RetainedTaylorEvaluationName (scheduled nameF data source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cap (q J : PTm n) :=
  let R := outerNumerator J
  let H := magnitude q J*R*R
  H*R+H

/-- The degree and the coefficient precision may vary even though the
bound on the difference quotient depends only on the modulus and chart. -/
theorem scheduled_distance (q o J k z w D : PTm n)
    (hz : Γ ⊢[PRAAx] source q o J z) (hw : Γ ⊢[PRAAx] source q o J w)
    (hD : Γ ⊢[PRAAx] le one D) (near : Γ ⊢[PRAAx] distanceBounded w z one D) :
    Γ ⊢[PRAAx] distanceBounded (scheduled q o J k w) (scheduled q o J k z) (cap q J) D := by
  let s := coefficientPrecisionFor q J k
  let C := tableAt q o J k s
  let R := outerNumerator J
  let P := innerNumerator J
  let B : PTm n := num 128
  let N := pred (termCountFor q J k)
  let E := dilated C N (radius R B)
  let a := ratio R B z
  let b := ratio R B w
  let M := magnitude q J
  let H := M*R*R
  have hC : Γ ⊢[PRAAx] length C ≐ succ N := (table_length q o J k s).eqTrans
    (Common.pos_of_one_le (termCountFor_positive q J k))
  have coeff := RetainedTaylorOuterBound.bounded_table q o J k s hz.andE₁ hz.andE₂.andE₁
    (cycle_floor_le_coefficient_precision q J k) (corrected_outer_cap_le_magnitude q J)
  have za := normalized_query J z hz.andE₂.andE₂.andE₂
  have wb := normalized_query J w hw.andE₂.andE₂.andE₂
  have hi := inverse_unit (Γ := Γ) R B (Common.one_le_succ (num 127)) (RetainedTaylorUniformDerivativeBound.base_le_outer J)
  have step : Γ ⊢[PRAAx] distanceBounded b a one D :=
    GaussianRationalRoundedPower.multiply_distance_bound (inverse R B) w z one D hD hi near
  have tangent := GaussianRationalContractiveHorner.derivative_bounded E a P M za coeff
  have close := divided_derivative_bound E a b P M one D coeff za wb hD step
  have err : Γ ⊢[PRAAx] distanceBounded (dividedValue E a b) (GaussianRationalHornerDerivative.evaluate E a)
      (H*R) one := GaussianRationalDistanceOrder.distance_radius_mono_den (le_refl one) hD
      (distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [H,R,outerNumerator,P]; ipra_ring) (.eqRefl _) close)
  have slope := GaussianReconstructionRoots.norm_from_distance _ _ (H*R) one H one (le_refl one) (le_refl one) err tangent
  have slopeCap : Γ ⊢[PRAAx] bounded (dividedValue E a b) (cap q J) one :=
    bound_congr (.eqRefl _) (by change _ ⊢[PRAAx] _ ≐ H*R+H; ipra_ring) (one_mul _) slope
  have diff : Γ ⊢[PRAAx] distanceBounded (evaluate E b) (evaluate E a) (cap q J) D :=
    bound_congr (value_increment E a b).eqSymm (one_mul _) (Common.mul_one_right _)
      (bounded_product _ _ _ _ _ _ hD (le_refl one) step slopeCap)
  have atZ (v : PTm n) (hv : Γ ⊢[PRAAx] canonical v) :
      Γ ⊢[PRAAx] evaluate E (ratio R B v) ≐ evaluate C v :=
    (dilation_evaluation C N (radius R B) (ratio R B v) hC).eqTrans
      (GaussianRationalTranslation.evaluate_congr (.eqRefl C) (recover_query J v hv))
  exact distance_congr (atZ w hw.andE₂.andE₂.andE₁) (atZ z hz.andE₂.andE₂.andE₁) (.eqRefl _) (.eqRefl _) diff

theorem name_distance (s q o J z w D : PTm n)
    (hz : Γ ⊢[PRAAx] source q o J z) (hw : Γ ⊢[PRAAx] source q o J w)
    (hD : Γ ⊢[PRAAx] le one D) (near : Γ ⊢[PRAAx] distanceBounded w z one D) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF s (data q o J w)) (ap2 nameF s (data q o J z)) (cap q J) D :=
  distance_congr (RetainedTaylorEvaluationName.sample_at s q o J w).eqSymm
    (RetainedTaylorEvaluationName.sample_at s q o J z).eqSymm (.eqRefl _) (.eqRefl _)
    (scheduled_distance q o J (RetainedTaylorEvaluationName.clock s) z w D hz hw hD near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorValueLipschitz
