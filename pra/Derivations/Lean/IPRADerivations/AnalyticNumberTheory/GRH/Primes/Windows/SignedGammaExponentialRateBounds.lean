import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaExponentialRateStep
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
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub qsub_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr bounded_negative qone reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open SignedGammaExponentialRateStep (fine_step_lower multiplier multiplier_step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem negative_slope_lower (A F : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] lower (qnegative (radiusPoint A F)) two (two*F) := by
  let D := two*F
  let w := radiusPoint A F
  have hD : Γ ⊢[PRAAx] le one D := positive_product two F (Common.one_le_succ one) hF
  have left : Γ ⊢[PRAAx] two*two*(F*F) ≐ (D*D)*(one*one) := by dsimp [D]; ipra_ring
  have pos := lower_from_representation w (radiusNumerator A) F two D hF hD
    (radius_represents A F hF)
    (le_congr left.eqSymm (congrMul (.eqRefl (D*D)) (radius_numerator_norm A).eqSymm)
      (mul_le_mul_left (D*D) (le_mul_mono hA hA)))
  exact RationalArgmin.rationalLE_congr (.eqRefl _) (GaussianRationalRelativeTwoTerm.norm_negative w).eqSymm pos

/-- Pay the rate-step comparison with one physical clock and get both
apartness requirements and the uniform quotient cap for the moment estimate. -/
theorem multiplier_bounds (A F S C K : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S)
    (cap : Γ ⊢[PRAAx] le A (C*F)) (hK : Γ ⊢[PRAAx] le one K)
    (pay : Γ ⊢[PRAAx] le ((num 3*C*C)*(two*F)) S) :
    let u := multiplier A F S K
    let d := qsub u qone
    let h := radiusPoint one S
    let v := quotient d h
    Γ ⊢[PRAAx] lower d one ((two*F)*S) ⋏ lower v one (two*F) ⋏ bounded v (two*C) one := by
  intro u d h v
  let D := two*F
  let B := num 3*C*C
  let r := qnegative (radiusPoint A F)
  have hD : Γ ⊢[PRAAx] le one D := positive_product two F (Common.one_le_succ one) hF
  have hC := GaussianDominantScalarOrder.factor_positive_left C F (le_trans hA cap)
  have hCD := positive_product C D hC hD
  have larger : Γ ⊢[PRAAx] le (num 3*C) (B*D) :=
    le_congr (one_mul (num 3*C)) (by dsimp [B]; ipra_ring) (mul_le_mul_right (num 3*C) hCD)
  have small3 := le_trans larger pay
  have small : Γ ⊢[PRAAx] le C S :=
    le_trans (le_congr (.eqRefl C) (by ipra_ring) (le_add_left C (two*C))) small3
  have near : Γ ⊢[PRAAx] distanceBounded v r B S :=
    (multiplier_step A F S C K hF hS cap small hK).andE₂.andE₂
  have half : Γ ⊢[PRAAx] distanceBounded v r one D :=
    distance_radius_mono v r B S one D hS hD (le_congr (.eqRefl _) (one_mul S).eqSymm pay) near
  have separated : Γ ⊢[PRAAx] lower v one D :=
    RightGridVertexMargin.lower_of_distance r v D hD (negative_slope_lower A F hA hF)
      (distance_symmetric v r one D hD half)
  have hh := fine_step_lower S hS
  have inv : Γ ⊢[PRAAx] qmul (reciprocal h) h ≐ qone :=
    (qmul_commutative (reciprocal h) h).eqTrans
      (reciprocal_identity_of_lower h one S (le_refl one) hS hh)
  have cancel : Γ ⊢[PRAAx] qmul v h ≐ d :=
    (qmul_associative d (reciprocal h) h).eqTrans
      ((qmul_congr (.eqRefl d) inv).eqTrans (qmul_one_right d (qsub_canonical u qone)))
  have apart : Γ ⊢[PRAAx] lower d one (D*S) :=
    lower_congr cancel (one_mul one) (.eqRefl _) (product_lower v h one D one S hD hS separated hh)
  have hc0 : Γ ⊢[PRAAx] bounded r C one :=
    bounded_negative _ C one (le_refl one) (GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
      hF (le_refl one) (le_congr (Common.mul_one_right A).eqSymm (.eqRefl _) cap)
      (GaussianDominantPairAlgebra.radius_bounded A F hF))
  have cleared : Γ ⊢[PRAAx] le (B*one) (C*S) :=
    le_congr (by dsimp [B]; ipra_ring) (.eqRefl _) (mul_le_mul_left C small3)
  have nearCap := distance_radius_mono v r B S C one hS (le_refl one) cleared near
  have boundedStep : Γ ⊢[PRAAx] bounded v (two*C) one :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (norm_from_distance_same (le_refl one) nearCap hc0)
  exact .andI apart (.andI separated boundedStep)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaExponentialRateBounds
