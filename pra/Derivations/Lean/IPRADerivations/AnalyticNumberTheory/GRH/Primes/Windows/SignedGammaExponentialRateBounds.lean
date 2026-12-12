import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaExponentialRateStep
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeMoment
import IPRADerivations.Analysis.Gamma.EulerProducts.GammaEulerMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridVertexMargin
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalRelativeTwoTerm

/-!
# Apartness of the sampled geometric step

A positive rational log slope gives an explicit lower bound on the
actual finite change of rate and on the quotient by the physical step.
The same clock also pays for a uniform upper bound on the quotient.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaExponentialRateBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_numerator_norm radius_represents)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub qsub_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bounded_negative qone reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open SignedGammaExponentialRateStep (fine_step_lower multiplier multiplier_step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem negative_slope_lower (A F L : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hL : Γ ⊢[PRAAx] le one L) (hRate : Γ ⊢[PRAAx] le F (A*L)) :
    Γ ⊢[PRAAx] lower (qnegative (radiusPoint A F)) two (two*L) := by
  let D := two * L
  let w := radiusPoint A F
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos
  have rate : Γ ⊢[PRAAx] le (two * F) (A * D) := by ipra_le! with [hRate] using [D]
  have sq : Γ ⊢[PRAAx] le (two * two * (F * F))
      (D * D * ComplexLogarithmRemainder.normSq (radiusNumerator A)) := by
    ipra_rw [radius_numerator_norm A]
    ipra_le! with [le_mul_mono rate rate]
  exact RationalArgmin.rationalLE_congr (.eqRefl _) (GaussianRationalRelativeTwoTerm.norm_negative w).eqSymm
    (lower_from_representation w (radiusNumerator A) F two D hF hD (radius_represents A F hF) sq)

/-- Pay the rate-step comparison with one physical clock and get both
apartness requirements and the uniform quotient cap for the moment
estimate. The inverse allowance L can be independent of the sample denominator. -/
theorem multiplier_bounds_of_cross (A F S C K L : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S)
    (hL : Γ ⊢[PRAAx] le one L) (hRate : Γ ⊢[PRAAx] le F (A*L))
    (cap : Γ ⊢[PRAAx] le A (C*F)) (hK : Γ ⊢[PRAAx] le one K)
    (pay : Γ ⊢[PRAAx] le ((num 3*C*C)*(two*L)) S) :
    let u := multiplier A F S K
    let d := qsub u qone
    let h := radiusPoint one S
    let v := quotient d h
    Γ ⊢[PRAAx] lower d one ((two*L)*S) ⋏ lower v one (two*L) ⋏ bounded v (two*C) one := by
  intro u d h v
  let D := two*L
  let B := num 3*C*C
  let r := qnegative (radiusPoint A F)
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos
  have hC := GaussianDominantScalarOrder.factor_positive_left C F (le_trans hA cap)
  have small3 : Γ ⊢[PRAAx] le (num 3 * C) S := by
    ipra_le! with [pay, mul_le_mul_right (num 3 * C) (by ipra_pos : Γ ⊢[PRAAx] le one (C * (two * L)))]
  have near : Γ ⊢[PRAAx] distanceBounded v r B S :=
    (multiplier_step A F S C K hF hS cap (by ipra_le! with [small3]) hK).andE₂.andE₂
  have half : Γ ⊢[PRAAx] distanceBounded v r one D := by ipra_radius_mono near with [pay]
  have separated : Γ ⊢[PRAAx] lower v one D :=
    RightGridVertexMargin.lower_of_distance r v D hD (negative_slope_lower A F L hF hL hRate)
      (distance_symmetric v r one D hD half)
  have hh := fine_step_lower S hS
  have inv : Γ ⊢[PRAAx] qmul (reciprocal h) h ≐ qone :=
    (qmul_commutative (reciprocal h) h).eqTrans
      (reciprocal_identity_of_lower h one S (le_refl one) hS hh)
  have cancel : Γ ⊢[PRAAx] qmul v h ≐ d :=
    (qmul_associative d (reciprocal h) h).eqTrans
      ((qmul_congr (.eqRefl d) inv).eqTrans (qmul_one_right d (qsub_canonical u qone)))
  have apart : Γ ⊢[PRAAx] lower d one (D * S) :=
    lower_congr cancel (one_mul one) (.eqRefl _) (product_lower v h one D one S hD hS separated hh)
  have hc0 : Γ ⊢[PRAAx] bounded r C one := bounded_negative _ C one (le_refl one)
    (by ipra_radius_mono (GaussianDominantPairAlgebra.radius_bounded A F hF) with [cap])
  have nearCap : Γ ⊢[PRAAx] distanceBounded v r C one := by
    ipra_radius_mono near with [mul_le_mul_left C small3]
  exact .andI apart (.andI separated (by ipra_metric_chain [nearCap, hc0]))

/-- The original integer-denominator allowance remains available when
only positivity of the finite numerator is known. -/
theorem multiplier_bounds (A F S C K : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S)
    (cap : Γ ⊢[PRAAx] le A (C*F)) (hK : Γ ⊢[PRAAx] le one K)
    (pay : Γ ⊢[PRAAx] le ((num 3*C*C)*(two*F)) S) :
    let u := multiplier A F S K
    let d := qsub u qone
    let h := radiusPoint one S
    let v := quotient d h
    Γ ⊢[PRAAx] lower d one ((two*F)*S) ⋏ lower v one (two*F) ⋏ bounded v (two*C) one :=
  multiplier_bounds_of_cross A F S C K F hA hF hS hF (by ipra_le! with [mul_le_mul_right F hA]) cap hK pay

/-- The literal cubic harmonic slope pays both lower bounds independently
of its observation clock. The fine-step threshold uses only the coarse
grid denominator B and the cubic integer exponent. -/
theorem multiplier_bounds_of_slope (a B E L S K : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hB : Γ ⊢[PRAAx] le one B)
    (hE : Γ ⊢[PRAAx] le one E) (hL : Γ ⊢[PRAAx] le (E*succ B) L)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (pay : Γ ⊢[PRAAx] le ((num 3*pw a (num 3)*pw a (num 3))*(two*succ B)) S) :
    let M := pw a (num 3)
    let A := CenteredGeometricPrimeMoment.harmonicSlope a B E L
    let F := LeanProofs.IPRA.Analysis.Products.fact L
    let u := multiplier A F S K
    let d := qsub u qone
    let v := quotient d (radiusPoint one S)
    Γ ⊢[PRAAx] lower d one ((two*succ B)*S) ⋏ lower v one (two*succ B) ⋏ bounded v (two*M) one := by
  intro M A F u d v
  have hM : Γ ⊢[PRAAx] le one M := pw_one_le ha (num 3)
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive L
  have slopes := CenteredGeometricPrimeMoment.harmonic_slope_bounds a B E L hE hL
  have s1 : Γ ⊢[PRAAx] le (M * F) (succ B * A) := slopes.andE₁
  have s2 : Γ ⊢[PRAAx] le (B * A) (M * F) := slopes.andE₂
  have hMF : Γ ⊢[PRAAx] le one (M * F) := by ipra_pos
  have hA : Γ ⊢[PRAAx] le one A := GaussianDominantScalarOrder.factor_positive_left A (succ B)
    (by ipra_le! with [hMF, s1])
  exact multiplier_bounds_of_cross A F S M K (succ B) hA hF hS (Common.one_le_succ B)
    (by ipra_le! with [mul_le_mul_right F hM, s1]) (by ipra_le! with [mul_le_mul_left A hB, s2]) hK pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaExponentialRateBounds
