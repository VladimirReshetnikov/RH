import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGaussianBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightMesh
import IPRADerivations.Analysis.Euler.CompactExhaustion.ParameterBounds.GaussianEulerCompactPowerVariation
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Core.OrderTactics

/-! Variation of the actual power-weighted Gaussian at two compact right endpoints. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightCompactVariation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCompactLogarithmBounds (domain)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr)
open GaussianEulerCompactPowerMajorant (majorant original_power_observation)
open GaussianEulerCompactPowerVariation (lipschitz original_power_rate)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerExponentCompactBounds (source input)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianEulerIntegrandName (powerF powerData)
open GaussianNameArithmetic (product_distance)
open GaussianNamedInverseRate (rateNumerator rateDenominator denominator_positive rate_at)
open GaussianNamedSmallPerturbationTransport (budgetDenominator budgetNumerator)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_radius_mono_same)
open GaussianRationalHorner (qmul ofGaussian_canonical positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianReciprocalHorner (qsub_add_cancel)
open TwistThetaGaussianParityVariation (sample subst_sample errorNumerator original_weight_variation)
open TwistThetaGaussianShiftIdentity (piBound squareIncrement)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightPhase (rawPhase subst_rawPhase)
open TwistThetaRightMesh (overshoot right_endpoint_gap coarse_right_endpoint_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fraction_step (A W V : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] distanceBounded (fraction (A+W) V) (fraction A V) W V := by
  have add := (radius_add_same W A V hV).eqTrans (radius_congr (add_comm W A) (.eqRefl V))
  have read := qsub_congr ((fraction_is_radius_point (A+W) V hV).eqTrans add.eqSymm)
    (fraction_is_radius_point A V hV)
  have diff := read.eqTrans (qsub_add_cancel _ _ (ofGaussian_canonical _ _ hV))
  exact bound_congr diff.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded W V hV)

def integrand (r p s B A V j z : PTm n) : PTm n :=
  qmul (rawPhase r s B A V) (sample A V j z p)

ipra_subst integrand [subst_rawPhase, subst_sample]

def cellError (r t p q R E T A W V z : PTm n) : PTm n :=
  rateNumerator (lipschitz R E T*W) V r t*budgetDenominator p q (V*V)+
    majorant R E T*(errorNumerator A W V z T p q*rateDenominator V r t)

def cellErrorDenominator (r t p q V : PTm n) : PTm n :=
  rateDenominator V r t*budgetDenominator p q (V*V)

/-- Both clocks are independent. The compact power rate and the Gaussian
variation are transferred to the corresponding literal product. -/
theorem integrand_variation (r t p q s R B E T A W V j z : PTm n)
    (hs : Γ ⊢[PRAAx] source s R B E)
    (early : Γ ⊢[PRAAx] domain A V E T) (late : Γ ⊢[PRAAx] domain (A+W) V E T)
    (hT : Γ ⊢[PRAAx] le one T) (hj : Γ ⊢[PRAAx] le j one)
    (small : Γ ⊢[PRAAx] le (squareIncrement A W*piBound z) (V*V)) :
    Γ ⊢[PRAAx] distanceBounded (integrand r p s B (A+W) V j z) (integrand t q s B A V j z)
      (cellError r t p q R E T A W V z) (cellErrorDenominator r t p q V) := by
  let Dp := rateDenominator V r t
  let Dg := budgetDenominator p q (V*V)
  have hV := early.andE₁.andE₂
  have hDp : Γ ⊢[PRAAx] le one Dp := denominator_positive V r t hV
  have hDg : Γ ⊢[PRAAx] le one Dg :=
    GaussianNamedSmallPerturbationTransport.denominator_positive p q (V*V) (positive_product _ _ hV hV)
  have hD := positive_product _ _ hDp hDg
  have compact : Γ ⊢[PRAAx] input s R B E T (A+W) V A V W V :=
    .andI hs (.andI late (.andI early (.andI hV (fraction_step A W V hV))))
  have power := rate_at powerF powerF (powerData s B (A+W) V) (powerData s B A V) _ _ r t
    (original_power_rate s R B E T (A+W) V A V W V compact)
  have e := distance_radius_scale hDp hDg power
  have g := original_weight_variation A W V j z T p q hV hT hj early.andE₂.andE₂ small
  have f := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm Dg Dp)
    (distance_radius_scale hDg hDp g)
  have b := original_power_observation t s R B E T A V hs early
  have u := (sample_bounds (A+W) V j z p late.andE₁.andE₁ hV hj).andE₁
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold cellError; dsimp only [Dp,Dg]; ipra_ring)
    (.eqRefl _) (product_distance _ _ _ _ _ _ _ _ _ hD e f u b)

private theorem error_mono (r t p q R E T A A' W W' V z : PTm n)
    (ha : Γ ⊢[PRAAx] le A A') (hw : Γ ⊢[PRAAx] le W W') :
    Γ ⊢[PRAAx] le (cellError r t p q R E T A W V z) (cellError r t p q R E T A' W' V z) := by
  have square := Common.mul_le_mul hw (add_le_add₂ (mul_le_mul_left two ha) hw)
  have cost := mul_le_mul_right (piBound z) square
  have gaussian : Γ ⊢[PRAAx] le (errorNumerator A W V z T p q) (errorNumerator A' W' V z T p q) := by
    unfold errorNumerator budgetNumerator
    exact add_le_add₂ (mul_le_mul_right _ hw)
      (mul_le_mul_left T (add_le_add₂ (mul_le_mul_right _ (mul_le_mul_right _
        (mul_le_mul_left (num 3*one) cost))) (le_refl _)))
  have power : Γ ⊢[PRAAx] le (rateNumerator (lipschitz R E T*W) V r t)
      (rateNumerator (lipschitz R E T*W') V r t) := by
    unfold rateNumerator
    exact add_le_add₂ (mul_le_mul_right _ (mul_le_mul_right _ (mul_le_mul_left _ hw))) (le_refl _)
  exact add_le_add₂ (mul_le_mul_right _ power) (mul_le_mul_left _ (mul_le_mul_right _ gaussian))

/-- Compare the actual Gaussian-weighted Mellin values at a fine right
endpoint and the coarse right endpoint of its block. The numeric mesh
condition pays the Gaussian increment uniformly over the compact interval. -/
theorem right_mesh_variation (r t p q s R B E T i K N V j z : PTm n)
    (hs : Γ ⊢[PRAAx] source s R B E)
    (hK : Γ ⊢[PRAAx] le one K) (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T)
    (hj : Γ ⊢[PRAAx] le j one) (hi : Γ ⊢[PRAAx] lt i (K*N))
    (bottom : Γ ⊢[PRAAx] le V (E*succ i)) (top : Γ ⊢[PRAAx] le (K*N) (T*V))
    (mesh : Γ ⊢[PRAAx] le (two*T*K*piBound z) V) :
    Γ ⊢[PRAAx] distanceBounded (integrand r p s B (K*succ (quo i K)) V j z)
      (integrand t q s B (succ i) V j z)
      (cellError r t p q R E T (T*V) K V z) (cellErrorDenominator r t p q V) := by
  let A := succ i
  let W := overshoot i K
  have index := right_endpoint_gap i K hK
  have cap : Γ ⊢[PRAAx] le (A+W) (T*V) :=
    le_congr index.andE₁.eqSymm (.eqRefl _) (le_trans (coarse_right_endpoint_le i N K hK hi) top)
  have hA : Γ ⊢[PRAAx] le A (T*V) := le_trans (le_add_right A W) cap
  have ha : Γ ⊢[PRAAx] le one A := Common.one_le_succ i
  have atLeast := le_trans ha (le_add_right A W)
  have low : Γ ⊢[PRAAx] domain A V E T := .andI (.andI ha hV) (.andI bottom hA)
  have high : Γ ⊢[PRAAx] domain (A+W) V E T :=
    .andI (.andI atLeast hV) (.andI (le_trans bottom (mul_le_mul_left E (le_add_right A W))) cap)
  have twice : Γ ⊢[PRAAx] le (two*A+W) (two*(T*V)) := by
    exact le_trans (by ipra_le!) (mul_le_mul_left two cap)
  have size := mul_le_mul_right (piBound z) (Common.mul_le_mul index.andE₂ twice)
  have small : Γ ⊢[PRAAx] le (squareIncrement A W*piBound z) (V*V) := by
    exact le_trans (le_congr (.eqRefl _) (by ipra_ring) size) (mul_le_mul_right V mesh)
  have near := integrand_variation r t p q s R B E T A W V j z hs low high hT hj small
  have den : Γ ⊢[PRAAx] le one (cellErrorDenominator r t p q V) :=
    positive_product _ _ (denominator_positive V r t hV)
      (GaussianNamedSmallPerturbationTransport.denominator_positive p q (V*V) (positive_product _ _ hV hV))
  have read : Γ ⊢[PRAAx] integrand r p s B (A+W) V j z ≐ integrand r p s B (K*succ (quo i K)) V j z := by
    ipra_congr (integrand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))
      with [.eqRefl r, .eqRefl p, .eqRefl s, .eqRefl B, index.andE₁, .eqRefl V, .eqRefl j, .eqRefl z]
      using [subst_integrand]
  exact distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_same den (error_mono r t p q R E T A (T*V) W K V z hA index.andE₂) near)

#print axioms integrand_variation
#print axioms right_mesh_variation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightCompactVariation
