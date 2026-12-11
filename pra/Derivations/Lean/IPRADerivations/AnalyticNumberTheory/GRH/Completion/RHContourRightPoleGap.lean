import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShiftedSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourChartPoles
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! The shifted starting disk stays uniformly away from physical
0, 1 and any real pole β between them. The shift and the radius
together cost at most half of the initial unit separation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRightPoleGap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded)
open GaussianRationalHorner (qadd)
open GaussianRationalLowerBounds (lower lower_congr norm_positive)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr normNumerator)
open GaussianRationalProductWitness (normNumerator_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open JoinNoGoOrder (lower_radius)
open RetainedHorizontalContourGeometry (centered)
open RHContourChartPoles (pole)
open RHContourShiftedSeed (rightCentre)
open RHContourThreeSides (base)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pole_lower (J C E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hC : Γ ⊢[PRAAx] le C E) :
    Γ ⊢[PRAAx] lower (qsub (base J) (pole J C E)) one one := by
  have d : Γ ⊢[PRAAx] distanceBounded (radiusPoint two one)
      (qsub (base J) (pole J C E)) one one := by
    refine bound_congr ?_ (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ one one hE (le_refl _) (by ipra_le! with [hC])
        (radius_bounded C E hE))
    ipra_gauss_eq with [hE] using [base,pole,centered,radiusPoint,radiusNumerator]
  exact lower_after_error _ _ one one one (le_refl _) (le_refl _)
    (lower_radius _ _ _ _ (le_refl _) (le_refl _) (by ipra_le!)) d

theorem clear (J S C E v : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E)
    (hv : Γ ⊢[PRAAx] bounded v one (num 16*S)) :
    Γ ⊢[PRAAx] le one (normNumerator (qsub (qadd (rightCentre J S) v) (pole J C E))) := by
  have h8 : Γ ⊢[PRAAx] le one (num 8*S) := by ipra_pos with [hS]
  have low : Γ ⊢[PRAAx] lower (qsub (base J) (pole J C E)) (one+one) two :=
    GaussianRationalLowerOrder.lower_mono _ _ _ _ _ (le_refl _) Common.one_le_two
      (by ipra_le!) (pole_lower J C E hE hC)
  have d : Γ ⊢[PRAAx] distanceBounded (qsub (base J) (pole J C E))
      (qsub (qadd (rightCentre J S) v) (pole J C E)) one two := by
    have a := radius_bounded one (num 8*S) h8
    refine bound_congr ?_ (.eqRefl _) (.eqRefl _)
      (show Γ ⊢[PRAAx] bounded (GaussianRationalMetric.qnegative
        (qadd (radiusPoint one (num 8*S)) v)) one two by
          ipra_bound_arith with [a,hv,hS])
    ipra_gauss_eq using [rightCentre]
  exact norm_positive _ _ _ (le_refl _) Common.one_le_two
    (lower_after_error _ _ _ _ _ (le_refl _) Common.one_le_two low d)

theorem clear_one (J S v : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hv : Γ ⊢[PRAAx] bounded v one (num 16*S)) :
    Γ ⊢[PRAAx] le one (normNumerator
      (qsub (qadd (rightCentre J S) v) (chartOne (chartOrigin J)))) := by
  have e : Γ ⊢[PRAAx] pole J one one ≐ chartOne (chartOrigin J) := by
    ipra_gauss_eq using [pole,chartOne,chartOrigin,centered]
  exact le_congr (.eqRefl _) (normNumerator_congr (qsub_congr (.eqRefl _) e))
    (clear J S one one v hS (le_refl _) (le_refl _) hv)

#print axioms clear
#print axioms clear_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRightPoleGap
