import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexPositive
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionCeilingLogarithm
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmDyadic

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
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianPositiveRationalLogarithm (logF)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open SourceIndexEffectiveProduct (effectiveProduct)
open EffectiveIndexBound (scaleCost effective_product_pow_le_budget)
open EffectiveIndexPositive (one_le_effective_product)

variable {k : ℕ} {Γ : List (Fm PTm k)}
local notation "logData" => GaussianPositiveRationalLogarithm.data

/-- `log 2 ≤ 1`. -/
theorem log_two_le_one :
    Γ ⊢[PRAAx] realOrder logF constantF (logData (two : PTm k) one)
      (embed (normalize (ZT.ofNat one) one)) :=
  RationalLogarithmRate.log_two_le_one

/-- A positive natural term below a power of two has logarithm at most the exponent. -/
theorem log_le_of_le_two_pow (P W : PTm k) (hP : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] le P (pw two W)) :
    Γ ⊢[PRAAx] realOrder logF constantF (logData P one)
      (embed (normalize (ZT.ofNat W * ZT.ofNat one) one)) :=
  RationalLogarithmRate.log_le_of_le_two_pow P W hP h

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

#print axioms log_effective_product_pow_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.EffectiveIndexLogarithm
