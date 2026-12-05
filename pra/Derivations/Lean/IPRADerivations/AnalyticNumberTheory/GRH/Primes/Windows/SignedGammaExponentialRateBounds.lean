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

private theorem negative_slope_lower (A F L : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hL : Γ ⊢[PRAAx] le one L) (hRate : Γ ⊢[PRAAx] le F (A*L)) :
    Γ ⊢[PRAAx] lower (qnegative (radiusPoint A F)) two (two*L) := by
  let D := two*L
  let w := radiusPoint A F
  have hD : Γ ⊢[PRAAx] le one D := positive_product two L (Common.one_le_succ one) hL
  have rate : Γ ⊢[PRAAx] le (two*F) (A*D) :=
    le_congr (.eqRefl _) (by unfold D; ipra_ring) (mul_le_mul_left two hRate)
  have left : Γ ⊢[PRAAx] (two*F)*(two*F) ≐ two*two*(F*F) := by ipra_ring
  have right : Γ ⊢[PRAAx] (A*D)*(A*D) ≐ D*D*ComplexLogarithmRemainder.normSq (radiusNumerator A) :=
    (by ipra_ring : Γ ⊢[PRAAx] (A*D)*(A*D) ≐ D*D*(A*A)).eqTrans
      (congrMul (.eqRefl _) (radius_numerator_norm A).eqSymm)
  have pos := lower_from_representation w (radiusNumerator A) F two D hF hD
    (radius_represents A F hF) (le_congr left right (le_mul_mono rate rate))
  exact RationalArgmin.rationalLE_congr (.eqRefl _) (GaussianRationalRelativeTwoTerm.norm_negative w).eqSymm pos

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
  have hD : Γ ⊢[PRAAx] le one D := positive_product two L (Common.one_le_succ one) hL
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
    RightGridVertexMargin.lower_of_distance r v D hD (negative_slope_lower A F L hF hL hRate)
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
  multiplier_bounds_of_cross A F S C K F hA hF hS hF
    (le_congr (one_mul F) (.eqRefl _) (mul_le_mul_right F hA)) cap hK pay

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
  have lower : Γ ⊢[PRAAx] le (M*F) (A*succ B) :=
    le_congr (.eqRefl _) (mul_comm (succ B) A) slopes.andE₁
  have hA : Γ ⊢[PRAAx] le one A :=
    GaussianDominantScalarOrder.factor_positive_left A (succ B)
      (le_trans (positive_product M F hM hF) lower)
  have floor : Γ ⊢[PRAAx] le F (A*succ B) :=
    le_trans (le_congr (one_mul F) (.eqRefl _) (mul_le_mul_right F hM)) lower
  have cap : Γ ⊢[PRAAx] le A (M*F) :=
    le_trans (le_congr (Common.mul_one_right A) (mul_comm A B) (mul_le_mul_left A hB)) slopes.andE₂
  exact multiplier_bounds_of_cross A F S M K (succ B) hA hF hS (Common.one_le_succ B) floor cap hK pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaExponentialRateBounds
