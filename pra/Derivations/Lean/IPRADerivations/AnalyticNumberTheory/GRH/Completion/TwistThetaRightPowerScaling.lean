import IPRADerivations.Analysis.Euler.PositiveAxis.GaussianEulerPositiveTimePowerProduct
import IPRADerivations.Analysis.Euler.Integration.Parameters.GaussianEulerPowerInputProperness
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! The named Mellin time power under the positive integer dilation of a theta column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightPowerScaling

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianEulerIntegrandName (powerF powerData)
open GaussianEulerPositiveTimePowerProduct (productF productData productClock product_readback)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_at)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Under the substitution `v = k u`, the time power at `u` is the product
of the same named power at `v` and at `1/k`. -/
theorem dilation (z B a b k : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] crossEquivalent powerF productF (powerData z B a b)
      (productData z B (a*k) b one k) := by
  have src : Γ ⊢[PRAAx] GaussianEulerPositiveTimePowerProduct.source B (a*k) b one k := by
    unfold GaussianEulerPositiveTimePowerProduct.source
    change Γ ⊢[PRAAx] le one B ⋏ ((le one (a*k) ⋏ le one b) ⋏ (le one one ⋏ le one k))
    ipra_split! <;> ipra_pos with [hB, ha, hb, hk]
  have proper := GaussianEulerPowerInputProperness.original_power_proper z B a b
    ((a*k)*one) (b*k) hB (.andI ha hb)
    (GaussianHarmonicLogarithmProduct.product_source (a*k) b one k src.andE₂) (by ipra_ring)
  exact cross_trans _ _ _ _ _ _ proper
    (GaussianEulerPositiveTimePowerProduct.original_power_product z B (a*k) b one k src)

/-- The dilated time power is observed at the original product clock,
with the two independent outer observation errors. -/
theorem dilation_observations (p q z B a b k : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le one k) :
    let c := productClock q z B (a*k) b one k
    Γ ⊢[PRAAx] distanceBounded (ap2 powerF p (powerData z B a b))
      (qmul (ap2 powerF c (powerData z B (a*k) b)) (ap2 powerF c (powerData z B one k)))
      (unit p+unit q) (unit p*unit q) := by
  intro c
  exact distance_congr (.eqRefl _) (product_readback q z B (a*k) b one k) (.eqRefl _) (.eqRefl _)
    (cross_at _ _ _ _ p q (dilation z B a b k hB ha hb hk))

#print axioms dilation
#print axioms dilation_observations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightPowerScaling
