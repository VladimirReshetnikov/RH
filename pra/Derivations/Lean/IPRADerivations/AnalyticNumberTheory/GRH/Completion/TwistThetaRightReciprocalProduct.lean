import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightSuffixComparison
import IPRADerivations.Analysis.Euler.PositiveAxis.GaussianEulerPositiveTimePowerProduct

/-! Multiplicativity at one observation clock for the original reciprocal Dirichlet powers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightReciprocalProduct

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (powerF powerData power_regular)
open GaussianEulerPositiveTimePowerProduct (productClock original_observations product_readback)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (product_distance)
open GaussianNameEquivalence (point_at_later)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_two_errors_same)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightSuffixComparison (coefficient_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The product at a single original clock differs from its literal
observation at the product index by at most 62 dyadic units. -/
theorem reciprocal_power_product (k l r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (coefficient k r w B) (coefficient l r w B))
      (coefficient (pred (succ k*succ l)) r w B) (num 62) (unit r) := by
  let a := succ k
  let b := succ l
  let e := shifted (shifted w B) B
  let c := productClock r e B one a one b
  have ha : Γ ⊢[PRAAx] le one a := by ipra_pos using [a]
  have hb : Γ ⊢[PRAAx] le one b := by ipra_pos using [b]
  have src : Γ ⊢[PRAAx] GaussianEulerPositiveTimePowerProduct.source B one a one b :=
    .andI hB (.andI (.andI (le_refl one) ha) (.andI (le_refl one) hb))
  have hU := unit_positive (Γ := Γ) r
  have late : Γ ⊢[PRAAx] le r c := le_add_right _ _
  have da := point_at_later powerF (powerData e B one a) r c
    (power_regular e B one a (.andI hB (.andI (le_refl one) ha))) late
  have db := point_at_later powerF (powerData e B one b) r c
    (power_regular e B one b (.andI hB (.andI (le_refl one) hb))) late
  have moved := product_distance _ _ _ _ two two (unit r) (num 15) (num 15) hU da db
    (coefficient_bound l c w B hB hw) (coefficient_bound k r w B hB hw)
  have near := distance_two_errors_same hU (original_observations r r e B one a one b src)
  have read : Γ ⊢[PRAAx] ap2 powerF r (powerData e B (one*one) (a*b)) ≐
      coefficient (pred (a*b)) r w B := by
    have hprod := Common.pos_of_one_le (positive_product a b ha hb)
    unfold coefficient TwistThetaRightPhase.rawPhase
    ipra_congr (ap2 powerF (var 0) (powerData (var 1) (var 2) (var 3) (var 4)) : PTm 5)
      with [Prf.eqRefl r, Prf.eqRefl e, Prf.eqRefl B, one_mul one, hprod]
      using [GaussianEulerIntegrandName.subst_powerData]
  have atProduct := distance_congr read (product_readback r e B one a one b) (.eqRefl _) (.eqRefl _) near
  ipra_metric_chain [moved, atProduct] with [hU]

#print axioms reciprocal_power_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightReciprocalProduct
