import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightPowerScaling
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay
import IPRADerivations.Analysis.Euler.Integration.Parts.Recurrences.GaussianEulerIntegrationByPartsParameterShift
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics
import IPRADerivations.Core.OrderTactics

/-! The right-edge time power and mesh increment under the same dilation. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightWeightScaling

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_multiply radius_congr)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIntegrandName (powerF powerData power_regular)
open GaussianEulerIntegrationByPartsParameterShift (powerProductF powerProductData original_power_parameter_shift)
open GaussianEulerWeightedHalfDecay (radius_rescale)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev weightedPowerF : PR 2 := multiplyF constantF powerF

def weightedPowerData (z B a b k : PTm n) : PTm n :=
  multiplyData constantF powerF (radiusPoint k b) (powerData z B a b)

private theorem step_factor (b k : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] qmul (radiusPoint k b) (fraction one k) ≐ radiusPoint one b := by
  exact (qmul_congr (.eqRefl _) (fraction_is_radius_point one k hk)).eqTrans
    ((radius_multiply k b one k hb hk).eqTrans
      ((radius_congr (by ipra_ring) (.eqRefl _)).eqTrans (radius_rescale one b k hb hk)))

/-- Moving the right endpoint from `u` to `k u` turns the mesh increment
into `k/b`. The residual factor raises the original exponent at `1/k`. -/
theorem weighted_dilation (z B a b k : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] crossEquivalent weightedPowerF (multiplyF weightedPowerF powerF)
      (weightedPowerData z B a b one)
      (multiplyData weightedPowerF powerF (weightedPowerData z B (a*k) b k)
        (powerData (shifted z B) B one k)) := by
  have factor := cross_trans _ _ _ _ _ _
    (NameTactics.constant_mul_cross (radiusPoint k b) (fraction one k))
    (NameTactics.constant_eq_cross (step_factor b k hb hk))
  have old := TwistThetaRightPowerScaling.dilation z B a b k hB ha hb hk
  have small : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source z B one k :=
    .andI hB (.andI (le_refl one) hk)
  have raised := original_power_parameter_shift z B one k small
  have hu := power_regular z B a b (.andI hB (.andI ha hb))
  have hv := power_regular z B (a*k) b (.andI hB (.andI (by ipra_pos with [ha, hk]) hb))
  have hsmall := power_regular z B one k small
  have hraised := power_regular (shifted z B) B one k small
  ipra_name_ring with [factor, old, raised, hu, hv, hsmall, hraised,
    constant_regular (Γ := Γ) (radiusPoint one b), constant_regular (Γ := Γ) (radiusPoint k b),
    constant_regular (Γ := Γ) (fraction one k)]
    using [weightedPowerF, weightedPowerData, GaussianEulerPositiveTimePowerProduct.productF,
      GaussianEulerPositiveTimePowerProduct.productData, powerProductF, powerProductData]

#print axioms weighted_dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightWeightScaling
