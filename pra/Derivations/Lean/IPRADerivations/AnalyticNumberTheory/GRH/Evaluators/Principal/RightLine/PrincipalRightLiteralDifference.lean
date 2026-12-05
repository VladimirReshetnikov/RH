import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightMixedCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUnitDifference

/-! The original pole-corrected right quotient is controlled by the literal principal Dirichlet prefix at two adjacent queries. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralDifference

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical_congr evaluate positive_product qmul)
open GaussianRationalLowerBounds (inverse_bound lower lower_congr)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalTranslation (evaluate_congr)
open PrincipalPoleContourGuards (pole)
open PrincipalRightMixedCoordinates (mixed_query_at_right mixed_query_canonical mixed_query_increment mixed_query_strip)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightStripSplitMargin (strip_evaluator_data)
open PrincipalRightUniformDerivative (derivativeCap outerNumerator)
open PrincipalRightUnitDifference (dividePole scheduled_corrected_row_from_step)
open PrincipalRightUnitPrefix (mixedUnitPrefix pole_difference scheduled_value_divided_against_mixed_unit
  unitPrefix)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal prefix controls the scheduled row at the original physical ordinate.
The real finite-difference step is chosen independently of the ordinate mesh. -/
theorem scheduled_corrected_row_against_mixed_unit_prefix (q J L S H j T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let k := succ (reportSplitStage q J L)
    let z := centeredVertex J S H (two*S) j
    let w := centeredQuery J (succ (two*T)) T j (S*H) S
    let A := evaluate (source q J k) z
    let D := num 16*resolutionT q L (J+num 8)
    let U := mixedUnitPrefix q J L (two*T) T j (S*H) S
    let V := mixedUnitPrefix q J L (succ (two*T)) T j (S*H) S
    let M := (num 8*(derivativeCap q J*outerNumerator J))*D
    Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z)
      (qmul (reciprocal A) (qmul (qsub w (pole J)) (adjacentQuotient U V T)))
      (M+num 288*anchor J*(T*T)) (T*D) := by
  intro k z w A D U V M
  let P := anchor J
  let f := qsub w (pole J)
  let C := source q J k
  let X := dividePole J z A
  let Y := dividePole J w (evaluate C w)
  let v := centeredQuery J (two*T) T j (S*H) S
  have vz : Γ ⊢[PRAAx] v ≐ z := mixed_query_at_right J S H j T hS hT
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive _)
  have hnext : Γ ⊢[PRAAx] le (succ (two*T)) (num 4*T) := by
    have h := mul_le_mul_right two hT
    ipra_le sl h+sl (zero_le one)
  have hcurrent : Γ ⊢[PRAAx] le (two*T) (num 4*T) := le_trans (le_succ_self _) hnext
  have hright : Γ ⊢[PRAAx] le (two*S) (num 4*S) := by ipra_le 2*sl (zero_le S)
  have hA : Γ ⊢[PRAAx] lower A one (num 8) :=
    (strip_evaluator_data q J L S H (two*S) j hq hL hS (le_refl _) hright hj hH).andE₂.andE₂.andE₁
  have base := mixed_query_strip J S H j (two*T) T hS hT (le_refl _) hcurrent hj hH
  have adj := mixed_query_strip J S H j (succ (two*T)) T hS hT (le_succ_self _) hnext hj hH
  have lowerZ := lower_congr (qsub_congr vz (.eqRefl _)) (.eqRefl _) (.eqRefl _) base.andE₂.andE₂.andE₂
  have invert : Γ ⊢[PRAAx] reciprocal (qsub v (pole J)) ≐ reciprocal (qsub z (pole J)) := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [qsub_congr vz (.eqRefl _)] using [reciprocal]
  have nearX : Γ ⊢[PRAAx] distanceBounded X U (num 9) D :=
    distance_congr (qmul_congr invert (evaluate_congr (.eqRefl C) vz)) (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (scheduled_value_divided_against_mixed_unit q J L (two*T) T j (S*H) S hq hL hT (le_refl _) hS
        base.andE₁ base.andE₂.andE₂.andE₂)
  have nearY : Γ ⊢[PRAAx] distanceBounded Y V (num 9) D :=
    scheduled_value_divided_against_mixed_unit q J L (succ (two*T)) T j (S*H) S hq hL hT (le_succ_self _) hS
      adj.andE₁ adj.andE₂.andE₂.andE₂
  have dist := distance_difference_same Y X V U (num 9) (num 9) D hD nearY nearX
  have diff := distance_mul_left_one hD (radius_bounded T one (le_refl one)) dist
  have aff := bounded_sum_same (radiusPoint (monus P one) one) w (monus P one) P one (le_refl one)
    (radius_bounded (monus P one) one (le_refl one)) adj.andE₂.andE₂.andE₁
  have hf : Γ ⊢[PRAAx] bounded f (two*P) one :=
    bound_congr (pole_difference J w).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (le_congr (.eqRefl _) (by ipra_ring)
        (add_le_add_right P (Common.monus_le_self P one))) aff)
  have inv := inverse_bound A one (num 8) (le_refl one) (Common.one_le_succ (num 7)) hA
  have sample : Γ ⊢[PRAAx] distanceBounded
      (qmul (reciprocal A) (qmul f (adjacentQuotient X Y T)))
      (qmul (reciprocal A) (qmul f (adjacentQuotient U V T)))
      (num 288*P*(T*T)) (T*D) := by
    have scaled := distance_radius_scale hD hT (distance_mul_left_one hD inv (distance_mul_left_one hD hf diff))
    exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (mul_comm D T) scaled
  have step : Γ ⊢[PRAAx] qsub w z ≐ radiusPoint one T :=
    (qsub_congr (.eqRefl w) vz.eqSymm).eqTrans (mixed_query_increment J (two*T) T j (S*H) S hT)
  have mesh := scheduled_corrected_row_from_step q J L z w T hq hT
    (bound_congr vz (.eqRefl _) (.eqRefl _) base.andE₂.andE₁) adj.andE₂.andE₁
    (canonical_congr vz.eqSymm (mixed_query_canonical J (two*T) T j (S*H) S))
    (mixed_query_canonical J (succ (two*T)) T j (S*H) S) step lowerZ adj.andE₂.andE₂.andE₂ hA
  exact distance_triangle_same _ _ _ M (num 288*P*(T*T)) (T*D) (positive_product _ _ hT hD)
    (distance_radius_scale hT hD (distance_symmetric _ _ _ _ hT mesh)) sample

/-- This finite comparison uses the original source denominator, the
same pole, and the actual unit-character prefix at each real query. -/
theorem scheduled_corrected_row_against_unit_prefix (q J L S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let k := succ (reportSplitStage q J L)
    let i := two*S
    let z := centeredVertex J S H i j
    let w := centeredVertex J S H (succ i) j
    let A := evaluate (source q J k) z
    let D := num 16*resolutionT q L (J+num 8)
    let U := unitPrefix q J L S H i j
    let V := unitPrefix q J L S H (succ i) j
    let M := (num 8*(derivativeCap q J*outerNumerator J))*D
    Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z)
      (qmul (reciprocal A) (qmul (qsub w (pole J)) (adjacentQuotient U V S)))
      (M+num 288*anchor J*(S*S)) (S*D) := by
  intro k i z w A D U V M
  have same := query_eq_vertex J S H (succ i) j hS
  exact distance_congr (.eqRefl _)
    (qmul_congr (.eqRefl _) (qmul_congr (qsub_congr same (.eqRefl _)) (.eqRefl _)))
    (.eqRefl _) (.eqRefl _)
    (scheduled_corrected_row_against_mixed_unit_prefix q J L S H j S hq hL hS hS hj hH)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralDifference
