import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSplitDerivativeError
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-!
# The logarithmic derivative of a table against the root sum of its split

`S` is a coefficient table of length `bound + 1` (descending coefficients, in the centred variable
of its chart). Its split (`GaussianTaylorSplitCore`, stage `t`) consists of the first nonzero
coefficient `lead`, a list `R = returnedRoots S bound t` of exactly `degree S bound` Gaussian
rationals, and the coefficient list `P = returnedPolynomial S bound t` of the exact root product
`lead · ∏_i (X − R_i)`. The table is NOT equal to `P`: only the coefficient lists of `S / lead` and
of `∏_i (X − R_i)` agree within the tolerance of the stage in the `ℓ¹` norm
(`GaussianTaylorSplitCore.coefficient_error`), so that on the disk `|z| ≤ ρ`

    `|S(z) − P(z)| ≤ E/K`,   `|S'(z) − P'(z)| ≤ E/K`,
    `E = (ρ+1)^(degree+1) · num ‖lead‖₁`,   `K = den ‖lead‖₁ · 2^t`

(`GaussianTaylorSplitValueError.buffer_error`,
`RetainedTaylorSplitDerivativeError.buffer_derivative_error`). There is no remainder factor: every
root of the table is represented in `R`, and `P'/P = Σ_i 1/(z − R_i)` exactly
(`GaussianTaylorSplitLogDerivative.returned_log_derivative`).

With `S'(z)/S(z) = quotient (S'(z)) (S(z))` and `Σ_i 1/(z − R_i) = rootSum R (length R) z`:

* `lower_of_close`: `|a| ≥ 1/B`, `|a − b| ≤ E/K` and `2·B·E ≤ K` give `|b| ≥ 1/(2B)`.
* `quotient_against_root_sum`: from the two errors `E/K`, the margins `|S(z)| ≥ 1/B`,
  `|P(z)| ≥ 1/D` and the slope `|S'(z)| ≤ M`,

      `|S'(z)/S(z) − Σ_i 1/(z − R_i)| ≤ (E·D + M·D·B·E)/K`.

* `split_log_derivative`: the same from the margin of the table alone, if `2·B·E ≤ K`
  (then `D = 2B`): the error is `2·B·(1 + M·B)·E/K`.
* `split_log_derivative_of_product_margin`: the same from the margin `|P(z)| ≥ 1/D` of the root
  product alone, if `2·D·E ≤ K` (then `B = 2D`).
* `split_log_derivative_disk`: `split_log_derivative` at a point `|z| ≤ ρ` with the explicit errors
  `E = errorNumerator S bound (ρ+1)`, `K = errorDenominator S bound t` of the split.

Not proved here (explicit hypotheses): `status S bound = 1` (the table is not the zero table),
`length S = bound + 1`, the disk `|z| ≤ ρ`, the margin `|S(z)| ≥ 1/B` (or `|P(z)| ≥ 1/D`) at the
point, the slope `|S'(z)| ≤ M` at the point, and the smallness `2·B·E ≤ K` of the split error
against the margin. The margin is the essential input: at a point close to a root of the table no
bound of this form holds.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitLogDerivQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower norm_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianTaylorSplitCore (status returnedPolynomial returnedRoots)
open GaussianTaylorSplitValueError (errorNumerator errorDenominator error_denominator_positive
  buffer_error)
open GaussianTaylorSplitLogDerivative (returned_log_derivative)
open RetainedTaylorSplitDerivativeError (buffer_derivative_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|a| ≥ 1/B`, `|a − b| ≤ E/K` and `2·B·E ≤ K` give `|b| ≥ 1/(2B)`. -/
theorem lower_of_close (a b B E K : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hK : Γ ⊢[PRAAx] le one K)
    (ha : Γ ⊢[PRAAx] lower a one B) (hab : Γ ⊢[PRAAx] distanceBounded a b E K)
    (small : Γ ⊢[PRAAx] le (two*(B*E)) K) : Γ ⊢[PRAAx] lower b one (two*B) := by
  have h2B : Γ ⊢[PRAAx] le one (succ one*B) := positive_product _ _ (le_succ_self one) hB
  have err : Γ ⊢[PRAAx] distanceBounded a b (one*one) (succ one*B) :=
    distance_radius_mono a b E K (one*one) (succ one*B) hK h2B
      (le_congr (by ipra_ring) (by ipra_ring) small) hab
  exact lower_after_relative_error a b one B one hB (le_refl one) ha err

/-- **The logarithmic derivative of the table against the root sum of its split**, from the value
error and the derivative error `E/K` of the split at the point, the margins `1/B` of the table and
`1/D` of the root product, and the slope `M` of the table. -/
theorem quotient_against_root_sum (S bound t z B D M E K : PTm n)
    (hs : Γ ⊢[PRAAx] status S bound ≐ one)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hK : Γ ⊢[PRAAx] le one K)
    (value : Γ ⊢[PRAAx] distanceBounded (evaluate S z)
      (evaluate (returnedPolynomial S bound t) z) E K)
    (slopeError : Γ ⊢[PRAAx] distanceBounded (GaussianRationalHornerDerivative.evaluate S z)
      (GaussianRationalHornerDerivative.evaluate (returnedPolynomial S bound t) z) E K)
    (margin : Γ ⊢[PRAAx] lower (evaluate S z) one B)
    (splitMargin : Γ ⊢[PRAAx] lower (evaluate (returnedPolynomial S bound t) z) one D)
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate S z) M one) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate S z) (evaluate S z))
      (rootSum (returnedRoots S bound t) (length (returnedRoots S bound t)) z)
      (E*D+M*(D*B*E)) K := by
  have hn := norm_positive _ one D (le_refl one) hD splitMargin
  have sum : Γ ⊢[PRAAx]
      quotient (GaussianRationalHornerDerivative.evaluate (returnedPolynomial S bound t) z)
        (evaluate (returnedPolynomial S bound t) z) ≐
      rootSum (returnedRoots S bound t) (length (returnedRoots S bound t)) z :=
    returned_log_derivative S bound t z hs hn
  have q := quotient_distance
    (GaussianRationalHornerDerivative.evaluate (returnedPolynomial S bound t) z)
    (GaussianRationalHornerDerivative.evaluate S z)
    (evaluate (returnedPolynomial S bound t) z) (evaluate S z) E E D B M K hD hB hK
    splitMargin margin slope (distance_symmetric _ _ _ _ hK slopeError)
    (distance_symmetric _ _ _ _ hK value)
  exact distance_congr (.eqRefl _) sum (.eqRefl _) (.eqRefl _) (distance_symmetric _ _ _ _ hK q)

/-- **The logarithmic derivative of the table against the root sum of its split**, from the margin
`|S(z)| ≥ 1/B` of the table: the error is `2·B·(1 + M·B)·E/K`. -/
theorem split_log_derivative (S bound t z B M E K : PTm n)
    (hs : Γ ⊢[PRAAx] status S bound ≐ one)
    (hB : Γ ⊢[PRAAx] le one B) (hK : Γ ⊢[PRAAx] le one K)
    (value : Γ ⊢[PRAAx] distanceBounded (evaluate S z)
      (evaluate (returnedPolynomial S bound t) z) E K)
    (slopeError : Γ ⊢[PRAAx] distanceBounded (GaussianRationalHornerDerivative.evaluate S z)
      (GaussianRationalHornerDerivative.evaluate (returnedPolynomial S bound t) z) E K)
    (margin : Γ ⊢[PRAAx] lower (evaluate S z) one B)
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate S z) M one)
    (small : Γ ⊢[PRAAx] le (two*(B*E)) K) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate S z) (evaluate S z))
      (rootSum (returnedRoots S bound t) (length (returnedRoots S bound t)) z)
      (E*(two*B)+M*((two*B)*B*E)) K :=
  quotient_against_root_sum S bound t z B (two*B) M E K hs hB
    (positive_product _ _ (le_succ_self one) hB) hK value slopeError margin
    (lower_of_close _ _ B E K hB hK margin value small) slope

/-- The same from the margin `|P(z)| ≥ 1/D` of the root product: the error is
`D·(1 + 2·M·D)·E/K`. -/
theorem split_log_derivative_of_product_margin (S bound t z D M E K : PTm n)
    (hs : Γ ⊢[PRAAx] status S bound ≐ one)
    (hD : Γ ⊢[PRAAx] le one D) (hK : Γ ⊢[PRAAx] le one K)
    (value : Γ ⊢[PRAAx] distanceBounded (evaluate S z)
      (evaluate (returnedPolynomial S bound t) z) E K)
    (slopeError : Γ ⊢[PRAAx] distanceBounded (GaussianRationalHornerDerivative.evaluate S z)
      (GaussianRationalHornerDerivative.evaluate (returnedPolynomial S bound t) z) E K)
    (splitMargin : Γ ⊢[PRAAx] lower (evaluate (returnedPolynomial S bound t) z) one D)
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate S z) M one)
    (small : Γ ⊢[PRAAx] le (two*(D*E)) K) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate S z) (evaluate S z))
      (rootSum (returnedRoots S bound t) (length (returnedRoots S bound t)) z)
      (E*D+M*(D*(two*D)*E)) K :=
  quotient_against_root_sum S bound t z (two*D) D M E K hs
    (positive_product _ _ (le_succ_self one) hD) hD hK value slopeError
    (lower_of_close _ _ D E K hD hK splitMargin (distance_symmetric _ _ _ _ hK value) small)
    splitMargin slope

/-- **The logarithmic derivative of the table against the root sum of its split on a disk**, with
the explicit coefficient error of the split: for `|z| ≤ ρ`, `|S(z)| ≥ 1/B`, `|S'(z)| ≤ M` and
`2·B·E ≤ K`, where `E/K` is the error of the split on the disk of radius `ρ + 1`. -/
theorem split_log_derivative_disk (S bound t z ρ B M : PTm n)
    (hlen : Γ ⊢[PRAAx] length S ≐ succ bound) (hs : Γ ⊢[PRAAx] status S bound ≐ one)
    (hz : Γ ⊢[PRAAx] bounded z ρ one) (hB : Γ ⊢[PRAAx] le one B)
    (margin : Γ ⊢[PRAAx] lower (evaluate S z) one B)
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate S z) M one)
    (small : Γ ⊢[PRAAx] le (two*(B*errorNumerator S bound (succ ρ))) (errorDenominator S bound t)) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate S z) (evaluate S z))
      (rootSum (returnedRoots S bound t) (length (returnedRoots S bound t)) z)
      (errorNumerator S bound (succ ρ)*(two*B)+M*((two*B)*B*errorNumerator S bound (succ ρ)))
      (errorDenominator S bound t) :=
  split_log_derivative S bound t z B M _ _ hs hB (error_denominator_positive S bound t)
    (buffer_error S bound t z (succ ρ) hlen hs (Common.one_le_succ ρ)
      (bounded_radius_mono_one (le_succ_self ρ) hz))
    (buffer_derivative_error S bound t z ρ hlen hs hz) margin slope small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitLogDerivQuotient
