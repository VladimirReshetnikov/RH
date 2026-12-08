import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexPositive
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionCeilingLogarithm
import IPRADerivations.Analysis.Stirling.Bounds.Multiplicative.GaussianStirlingMultiplicativeBoundsLog
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianPositiveRationalLogarithmOrder

/-!
# The logarithm of the effective index product fits its budget

The logarithm here is the named real logarithm `GaussianPositiveRationalLogarithm.logF` of a
positive rational `a / b`, with data `GaussianPositiveRationalLogarithm.data a b`, and
`realOrder logF constantF x y` states that this real number is at most the rational `y`. This is
the form in which the terminal height comparison reads logarithms.

* `log_two_le_one`: `log 2 ≤ 1`;
* `log_le_of_le_two_pow`: if `1 ≤ P ≤ 2 ^ W`, then `log P ≤ W`;
* `log_effective_product_pow_le`: under the scale guard `2 · scaleCost ≤ R`, the dimension guard
  `dim ≤ 2 · dimR` and `1 ≤ N`, the logarithm of the effective index product for `t` translates is
  at most `t · (dimR · (f · R))`.

The bound `W` is presented as the rational `(W · 1) / 1`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexLogarithm

open_ipra exports
open LeanProofs.IPRA.Analysis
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
open TerminalCompletionCeilingLogarithm (rational_logarithm_power_order)
open SourceIndexEffectiveProduct (effectiveProduct)
open EffectiveIndexBound (scaleCost effective_product_pow_le_budget)
open EffectiveIndexPositive (one_le_effective_product)

variable {k : ℕ} {Γ : List (Fm PTm k)}
local notation "logData" => GaussianPositiveRationalLogarithm.data

/-- `log 2 ≤ 1`. -/
theorem log_two_le_one :
    Γ ⊢[PRAAx] realOrder logF constantF (logData (two : PTm k) one)
      (embed (normalize (ZT.ofNat one) one)) := by
  have srcTwo : Γ ⊢[PRAAx] source (two : PTm k) one := .andI Common.one_le_two (le_refl one)
  have srcSum : Γ ⊢[PRAAx] source ((one : PTm k) + one) one :=
    .andI (le_add_right one one) (le_refl one)
  have rect := (logarithm_rectangles (Γ := Γ) (one : PTm k) one (le_refl one)).andE₂
  have same : Γ ⊢[PRAAx] le ((two : PTm k) * one) (one * (one + one)) :=
    le_congr (.eqRefl _) (by ipra_ring) (le_refl _)
  have toSum := logarithm_order (two : PTm k) one (one + one) one srcTwo srcSum same
  have upper := order_trans logF logF constantF _ _ _ toSum rect
  exact GaussianNamedRealOrderTransport.transport logF logF constantF constantF _ _ _ _
    (cross_refl _ _ (name_regular two one srcTwo))
    (constant_cross_congr _ _ (GaussianEulerDecayOrder.fraction_embedding one one (le_refl one)).eqSymm)
    upper

/-- A positive natural term below a power of two has logarithm at most the exponent. -/
theorem log_le_of_le_two_pow (P W : PTm k) (hP : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] le P (pw two W)) :
    Γ ⊢[PRAAx] realOrder logF constantF (logData P one)
      (embed (normalize (ZT.ofNat W * ZT.ofNat one) one)) := by
  have srcTwo : Γ ⊢[PRAAx] source (two : PTm k) one := .andI Common.one_le_two (le_refl one)
  have srcPow : Γ ⊢[PRAAx] source (pw two W) (pw one W) :=
    GaussianHarmonicLogarithmPower.power_source two one W srcTwo
  have cleared : Γ ⊢[PRAAx] le (P * pw one W) (one * pw two W) :=
    le_congr (((congrMul (.eqRefl P) (pw_base_one W)).eqTrans (Common.mul_one_right P)).eqSymm)
      (one_mul _).eqSymm h
  have below := logarithm_order P one (pw two W) (pw one W) (.andI hP (le_refl one)) srcPow cleared
  have power := rational_logarithm_power_order two one W one (ZT.ofNat one) (le_refl one) srcTwo
    log_two_le_one
  exact order_trans logF logF constantF _ _ _ below power

/-- The logarithm of the effective index product for `t` translates is at most
`t · (dimR · (f · R))`, under the scale guard, the dimension guard and a positive level. -/
theorem log_effective_product_pow_le (N X d q m f a b dim dimR R t : PTm k)
    (hN : Γ ⊢[PRAAx] le one N)
    (scale : Γ ⊢[PRAAx] le (two * scaleCost N X m a b) R)
    (hdim : Γ ⊢[PRAAx] le dim (two * dimR)) :
    Γ ⊢[PRAAx] realOrder logF constantF (logData (pw (effectiveProduct N X d q m f a b dim) t) one)
      (embed (normalize (ZT.ofNat (t * (dimR * (f * R))) * ZT.ofNat one) one)) :=
  log_le_of_le_two_pow _ _ (pw_one_le (one_le_effective_product X d q m f a b dim hN) t)
    (effective_product_pow_le_budget N X d q m f a b dim dimR R t scale hdim)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexLogarithm
