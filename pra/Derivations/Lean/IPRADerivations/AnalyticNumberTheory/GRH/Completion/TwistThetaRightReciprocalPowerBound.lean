import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightDilatedCommonClock
import IPRADerivations.Analysis.Euler.Integration.Parts.Recurrences.GaussianEulerIntegrationByPartsParameterShift
import IPRADerivations.Core.OrderTactics

/-! An inverse-square norm bound for the actual sampled reciprocal
Dirichlet power on the right edge, with its finite observation error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightReciprocalPowerBound

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply radius_congr)
open GaussianEulerIntegrandName (powerF powerData)
open GaussianEulerIntegrationByPartsParameterShift (powerProductF powerProductData original_power_parameter_shift)
open GaussianFastValueCut (exponent)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiply_at multiplyModulus recode_congr)
open GaussianNameEquivalence (cross_at)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale
  distance_triangle_same distance_two_errors_same norm_from_distance_same)
open GaussianRationalHorner (qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightPhase (phase phase_bounds rawPhase)
open TwistThetaRightPower (right_weight_comparison)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The observed norm is at most (1/(k+1)^2+14/2^p) on the actual right line. -/
theorem original_coefficient_bound (k p w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) : Γ ⊢[PRAAx]
    bounded (coefficient k p w B) (unit p+num 14*(succ k*succ k)) ((succ k*succ k)*unit p) := by
  let n₀ := succ k
  let V := n₀*n₀
  let U := unit p
  let s := shifted w B
  let x := radiusPoint one n₀
  let a := fraction one n₀
  let y := powerData s B one n₀
  let t := exponent (multiplyModulus constantF powerF a y) p
  let u := ap2 powerF t y
  let v := phase t w B one n₀
  have hn : Γ ⊢[PRAAx] le one n₀ := Common.one_le_succ k
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hn] using [V]
  have hU := unit_positive (Γ := Γ) p
  have hT := unit_positive (Γ := Γ) t
  have hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source w B one n₀ := .andI hB (.andI (le_refl one) hn)
  have shiftedSource : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source s B one n₀ := hs
  have read := (multiply_at (Γ := Γ) constantF powerF a y p).eqTrans
    ((recode_congr (qmul_congr ((constant_at t a).eqTrans
      (GaussianEulerDecayFactorBounds.fraction_is_radius_point one n₀ hn)) (.eqRefl u))).eqTrans
      (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _)))
  have first : Γ ⊢[PRAAx] distanceBounded (coefficient k p w B) (qmul x u) two U :=
    distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _)
      (distance_two_errors_same hU (cross_at _ _ _ _ p p (original_power_parameter_shift s B one n₀ shiftedSource)))
  have after : Γ ⊢[PRAAx] le U (unit t) :=
    GaussianExponentialReference.unit_monotone (le_add_right _ _)
  have compare := right_weight_comparison t w B one n₀ hs hw
  have rate : Γ ⊢[PRAAx] le ((two*n₀+num 10*one)*U) (num 12*(n₀*unit t)) := by
    have increase := add_le_add₂ (le_refl (two*n₀)) (mul_le_mul_left (num 10) hn)
    have first := mul_le_mul_right U increase
    have second := mul_le_mul_left (num 12*n₀) after
    exact le_trans (le_congr (.eqRefl _) (by ipra_ring) first)
      (le_congr (.eqRefl _) (by ipra_ring) second)
  have next : Γ ⊢[PRAAx] distanceBounded u (qmul x v) (num 12) U :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hn hT) hU rate compare
  have shrink := mul_le_mul_left one hn
  have hx : Γ ⊢[PRAAx] bounded x one one :=
    bounded_radius_mono _ _ _ _ _ hn (le_refl one) shrink (radius_bounded one n₀ hn)
  have second := distance_mul_left_one hU hx next
  have combined := distance_triangle_same _ _ _ _ _ _ hU first second
  have near : Γ ⊢[PRAAx] distanceBounded (coefficient k p w B) (qmul (radiusPoint one V) v) (num 14) U := by
    have power : Γ ⊢[PRAAx] qmul x x ≐ radiusPoint one V :=
      (radius_multiply one n₀ one n₀ hn hn).eqTrans (radius_congr (by ipra_ring) (.eqRefl _))
    have collapse := (qmul_associative x x v).eqSymm.eqTrans (qmul_congr power (.eqRefl v))
    exact distance_congr (.eqRefl _) collapse (by ipra_ring) (.eqRefl _) combined
  have good := (phase_bounds t w B one n₀ hs hw).andE₁
  have point := bounded_product_one_right hV (radius_bounded one V hV) good
  have ds := positive_product _ _ hV hU
  have widened := bounded_radius_mono _ _ _ U (V*U) hV ds (by ipra_le!) point
  have moved := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm U V)
    (distance_radius_scale hU hV near)
  have numerator : Γ ⊢[PRAAx] num 14*V+U ≐ U+num 14*V := add_comm _ _
  exact bound_congr (.eqRefl _) numerator (.eqRefl _) (norm_from_distance_same ds moved widened)

/-- One common sufficiently late clock gives a twice-reciprocal-square
bound uniformly for every coefficient in the finite prefix. -/
theorem original_coefficient_bound_paid (k p w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B))
    (hClock : Γ ⊢[PRAAx] le (num 14*(succ k*succ k)) (unit p)) : Γ ⊢[PRAAx]
    bounded (coefficient k p w B) two (succ k*succ k) := by
  have hV : Γ ⊢[PRAAx] le one (succ k*succ k) :=
    Common.one_le_mul (succ k) (succ k) (Common.one_le_succ k) (Common.one_le_succ k)
  have rate : Γ ⊢[PRAAx] le ((unit p+num 14*(succ k*succ k))*(succ k*succ k))
      (two*((succ k*succ k)*unit p)) := by ipra_le! with [hClock]
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hV (unit_positive p)) hV
    rate (original_coefficient_bound k p w B hB hw)

#print axioms original_coefficient_bound
#print axioms original_coefficient_bound_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightReciprocalPowerBound
