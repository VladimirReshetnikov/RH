import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate
import IPRADerivations.Analysis.Stirling.Bounds.Multiplicative.GaussianStirlingMultiplicativeBoundsLog

/-! # Logarithms of numbers bounded by powers of two -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra exports
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianExponentialConstantPowers (constant_cross_congr)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameEquivalence (cross_refl)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianPositiveRationalLogarithm (logF source name_regular)
open GaussianPositiveRationalLogarithmOrder (logarithm_order)
open GaussianStirlingMultiplicativeBoundsLog (logarithm_rectangles)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
variable {k : ℕ} {Γ : List (Fm PTm k)}
local notation "logData" => GaussianPositiveRationalLogarithm.data

/-- `log 2 ≤ 1`. -/
theorem log_two_le_one :
    Γ ⊢[PRAAx] realOrder logF constantF (logData (two : PTm k) one)
      (embed (normalize (ZT.ofNat one) one)) :=
  let srcTwo : Γ ⊢[PRAAx] source (two : PTm k) one := .andI Common.one_le_two (le_refl one)
  GaussianNamedRealOrderTransport.transport logF logF constantF constantF _ _ _ _
    (cross_refl _ _ (name_regular two one srcTwo))
    (constant_cross_congr _ _ (GaussianEulerDecayOrder.fraction_embedding one one (le_refl one)).eqSymm)
    (order_trans logF logF constantF _ _ _
      (logarithm_order (two : PTm k) one (one + one) one srcTwo
        (.andI (le_add_right one one) (le_refl one)) (by ipra_le 0))
      (logarithm_rectangles (one : PTm k) one (le_refl one)).andE₂)

/-- A positive natural term below a power of two has logarithm at most the exponent. -/
theorem log_le_of_le_two_pow (P W : PTm k) (hP : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] le P (pw two W)) :
    Γ ⊢[PRAAx] realOrder logF constantF (logData P one)
      (embed (normalize (ZT.ofNat W * ZT.ofNat one) one)) :=
  let srcTwo : Γ ⊢[PRAAx] source (two : PTm k) one := .andI Common.one_le_two (le_refl one)
  order_trans logF logF constantF _ _ _
    (logarithm_order P one (pw two W) (pw one W) (.andI hP (le_refl one))
      (GaussianHarmonicLogarithmPower.power_source two one W srcTwo)
      (by have h1 := natEq (pw_base_one (Γ := Γ) W); ipra_le sl h with 𝔞 P * h1))
    (rational_logarithm_power_order two one W one (ZT.ofNat one) (le_refl one) srcTwo
      log_two_le_one)

theorem under_two : Γ ⊢[PRAAx] under (two : PTm k) one one (ZT.ofNat one) :=
  .andI (.andI Common.one_le_two (le_refl one)) log_two_le_one

theorem under_four_power (f : PTm k) :
    Γ ⊢[PRAAx] under (pw (two+two) f) one one (ZT.ofNat (two*f)) := by
  have h := power f (le_refl one) (product (le_refl one) (under_two (Γ := Γ)) under_two)
  have e : Γ ⊢[PRAAx] two*two ≐ two+two := by ipra_ring
  refine under_congr (le_refl one) (congrAp2 powF (.eqRefl f) e) ?_ (.eqRefl _) ?_ h
  · exact (congrAp2 powF (.eqRefl f) (one_mul one)).eqTrans (pw_base_one _)
  · apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_add]
    ipra_simps
    ring

#print axioms log_two_le_one
#print axioms log_le_of_le_two_pow
#print axioms under_two
#print axioms under_four_power

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
