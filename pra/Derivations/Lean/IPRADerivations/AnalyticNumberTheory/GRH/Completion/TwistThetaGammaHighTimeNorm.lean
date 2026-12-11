import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightNamedKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripMollifierShift

/-! An inverse-square majorant for the original compact Gamma rows at
times at least one, independent of the imaginary part and endpoint. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaHighTimeNorm

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalDistanceOrder (norm_from_distance_same)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightNamedKernel (namedCell)
open TwistThetaRightPhase (rawPhase phase)
open TwistThetaStripMollifierShift (shifted_power_observation)
open TwistThetaStripTimePhase (phase_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem high_weight_norm (r w R B a V : PTm n)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (ha : Γ ⊢[PRAAx] le one a) (hV : Γ ⊢[PRAAx] le one V)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) (above : Γ ⊢[PRAAx] le V a) :
    Γ ⊢[PRAAx] bounded (rawPhase r (shifted w B) B a V) (num 13*a) V := by
  let U := unit r
  let D := V*U
  let q := qmul (radiusPoint a V) (phase r w B a V)
  have hs : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source w B a V := .andI hR.andE₁ (.andI ha hV)
  have hU := unit_positive (Γ := Γ) r
  have hD := positive_product V U hV hU
  have phaseCap := (phase_bounds r w R B a V hR hs (.orI₁ (.andI right above))).andE₁
  have qCap : Γ ⊢[PRAAx] bounded q a V :=
    bound_congr (.eqRefl _) (Common.mul_one_right a) (.eqRefl _)
      (bounded_product_one_right hV (radius_bounded a V hV) phaseCap)
  have qScaled : Γ ⊢[PRAAx] bounded q (a*U) D :=
    bounded_radius_mono _ _ _ _ _ hV hD (le_congr (by unfold D; ipra_ring) (.eqRefl _) (le_refl _)) qCap
  have estimate := norm_from_distance_same hD (shifted_power_observation r w R B a V hR hs right above) qScaled
  have twelve : Γ ⊢[PRAAx] le (two*V+num 10*a) (num 12*a) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (num 10*a) (mul_le_mul_left two above))
  have paid : Γ ⊢[PRAAx] le (two*V+num 10*a+a*U) (num 13*a*U) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_right (a*U) (le_trans twelve (le_congr (Common.mul_one_right _) (.eqRefl _)
        (mul_le_mul_left (num 12*a) hU))))
  exact bounded_radius_mono _ _ _ _ _ hD hV
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right V paid)) estimate

/-- The original singleton Gamma row, including its mesh weight, costs
at most `13 V/a²` when its positive time numerator is `a ≥ V`. -/
theorem high_gamma_cell_norm (i V p z r w R B : PTm n)
    (hR : Γ ⊢[PRAAx] GaussianEulerUpperPowerCoefficients.source w R B)
    (hV : Γ ⊢[PRAAx] le one V)
    (right : Γ ⊢[PRAAx] zle (re w) (ZT.ofNat B)) (above : Γ ⊢[PRAAx] le V (succ i)) :
    Γ ⊢[PRAAx] bounded (namedCell i zero V one p z r w B) (num 13*V) (succ i*succ i) := by
  let a := succ i
  let u := rawPhase r (shifted w B) B a V
  let v := sample a V one z p
  let m := radiusPoint one V
  let D := pw a (num 3)
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_succ i
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le ha (num 3)
  have hVV := positive_product V V hV hV
  have den := positive_product _ _ hVV hD
  have theta := (sample_bounds a V one z p ha hV (le_refl one)).andE₂
  have phase := high_weight_norm r w R B a V hR ha hV right above
  have weighted := bounded_product m u one V (num 13*a) V hV hV (radius_bounded one V hV) phase
  have raw := bounded_product (qmul m u) v (one*(num 13*a)) (V*V) (pw V (num 3)) D hVV hD weighted theta
  have read : Γ ⊢[PRAAx] qmul (qmul m u) v ≐ namedCell i zero V one p z r w B := by
    change Γ ⊢[PRAAx] qmul (qmul m u) v ≐ qmul (qmul m u) (sample (one*a) V one z p)
    have sampleRead : Γ ⊢[PRAAx] v ≐ sample (one*a) V one z p := by
      ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [(one_mul a).eqSymm, .eqRefl V, .eqRefl one, .eqRefl z, .eqRefl p]
    exact GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) sampleRead
  have scale : Γ ⊢[PRAAx] ((one*(num 13*a))*pw V (num 3))*(a*a) ≐ (num 13*V)*((V*V)*D) := by
    dsimp only [D]
    ipra_pow_eq
  exact bounded_radius_mono _ _ _ _ _ den (positive_product a a ha ha)
    (le_congr scale.eqSymm (.eqRefl _) (le_refl _))
    (bound_congr read (.eqRefl _) (.eqRefl _) raw)

#print axioms high_gamma_cell_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaHighTimeNorm
