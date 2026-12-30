# `Analysis/Logarithm`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **188 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Constructive logarithm: finite series, local/near-one Mercator comparisons, positive-axis values/increments/bounds (including rational-rate `under` calculus and Robin artanh bounds in `RationalLogarithmRate`), right-half-plane charts, and Robin logarithm estimates.

The [square root bound](PositiveAxis/Bounds/LogSqrtBound.lean) for the real logarithm is a standard-model estimate used in the Euler series and contour sums.

The [dyadic difference estimate](PositiveAxis/Bounds/DyadicDifference.lean) bounds the error of rounding two binary logarithms and recovers both product inequalities from the rounded comparison.

[Round positive rationals upwards](PositiveAxis/Bounds/RationalDyadicRounding.lean)
using a power of two as the denominator. This adds at most
one to each logarithm bound, preserves signed estimates for
values below one and gives integrality at every odd prime.

[Enlarge a powered radius](PositiveAxis/Bounds/RationalLogarithmPowerRadius.lean)
using a signed logarithmic bound on its positive base. A
Gaussian rational of absolute value at most `(A/B)^k` stays
within the `k`th power of the resulting ceiling.

[Bound the embedded reciprocal](PositiveAxis/Bounds/RationalDyadicReciprocal.lean)
of the dyadic upper approximation to `A/B` by `B/A` whenever
`A,B ≥ 1`. The same test works for signed fractions given a
lower bound on their absolute value.

[Preserve a bound by dyadic scaling](PositiveAxis/Bounds/RationalDyadicNormalization.lean).
For factor bounds `(Aᵢ/Bᵢ)^e`, multiply each factor by
`(1/cᵢ)^e` for the rounded ratio `cᵢ`. Multiplication
by this product preserves the given bound on a fixed rational.
The same scales restore the original product code.

[Choose a dyadic upper bound for a rational root](PositiveAxis/Bounds/RationalDyadicRoot.lean).
For `a,b,e ≥ 1`, the binary lengths of `a` and `b` give
a dyadic ratio `A/B` with `a B^e ≤ b A^e ≤ 2^(2e) a B^e`.

[Apply a dyadic root bound to an embedded rational](PositiveAxis/Bounds/RationalDyadicRootCap.lean).
For `y ≠ 0` and `e ≥ 1` the computed ratio satisfies
`|y| ≤ (A/B)^e ≤ 2^(2e)|y|`, including for unreduced input fractions.

[Compute dyadic bounds for every factor](PositiveAxis/Bounds/RationalDyadicRootFamily.lean).
Nonvanishing of the product and a positive degree suffice to
construct positive tables bounding all embedded factors.

[Tabulate signed logarithm prices](PositiveAxis/Bounds/RationalHarmonicPrices.lean).
The price at each positive ratio includes the harmonic ceiling
and a reserve of one real unit at the common scale.

[Bound the harmonic ceiling of a dyadic root](PositiveAxis/Bounds/RationalDyadicRootPrice.lean).
For positive degree and scale, the additional cost per root
is at most `2D + 3` in the integer price before the reserve.

[Compare a root price with the original logarithm](PositiveAxis/Bounds/RationalHarmonicRootTable.lean).
For nonzero input `y`, positive degree `e` and scale `D`,
a bound `log |y| ≤ b/D` gives `e(A − D) ≤ b + e(2D + 6)`
for the table price `A` at that entry.

[Reverse the exponential ceiling](PositiveAxis/Bounds/RationalCeilingReciprocal.lean).
For positive `D` the reciprocal of the ceiling for `exp(a/D)`
has logarithmic upper bound `−a/D`. The mesh error vanishes
in the order argument.

[Construct a factor meeting a weighted logarithm bound](PositiveAxis/Bounds/RationalWeightedWitness.lean).
For positive `E,K,U,V`, use `weighted_witness` for the raw
ratio or `weighted_witness_code` for its normalized code.
At scale `K` the bounds for `(A/B)^E·U/V` and its
reciprocal are `β` and `4−β`.

[Price only the net exponent of each prime](PositiveAxis/Bounds/RationalSignedPrimeRate.lean).
Theorem `under_signed_product` uses opposite harmonic endpoints
for the positive and negative parts. Only the positive part
pays the endpoint error. Use `under_signed_prescribed` after
normalizing the ratio.

[Bound division by a reciprocal exponential ceiling](PositiveAxis/Bounds/RationalReciprocalCeilingRate.lean).
Use `reciprocal_fraction` for the exact inversion.
Theorem `under_divide_ceiling` combines the numerator bound
with one unit of rounding at the ceiling scale before
changing to the requested scale.

[Convert a bound on an exponent to a prime price bound](PositiveAxis/Bounds/RationalSignedPrimeMajorant.lean).
Use `primeSignedPrices_majorant` at a prime and
`primeSignedPrices_masked` for a sum over all indices.

[Sum the prime price bounds at a model point](PositiveAxis/Bounds/RationalSignedPrimeBudget.lean).
Use `signed_prime_budget` with a common scale and two natural
rows for the allowance and discount. The lower weight
includes the mesh factor.

[Separate the harmonic endpoint correction](PositiveAxis/Bounds/RationalPrimeWeightSplit.lean).
Use `prime_lower_split` to factor out the mesh `B`.
Use `prime_upper_split` for the same sum plus `L!` times the
unweighted sum of the body over primes.

[Round a power at a separate scale](PositiveAxis/Bounds/RationalHarmonicPowerCeiling.lean).
Use `under_harmonic_pair` to price a product of two powers. Apply
`harmonic_ceiling_power_le` at any positive scale `K`.

[Read order from nonpositive rates](PositiveAxis/Bounds/RationalLogarithmSign.lean).
At a common positive scale, if the logarithmic upper rates
of `A/B` and `Y/X` sum to at most zero then `AY ≤ XB`.

[Bound cyclic differences of a power](PositiveAxis/Bounds/RationalCyclicPower.lean).
Each difference multiplies the squared norm cap by four and
adds at most two to its logarithmic upper bound.

[Remove a factor from a weighted product](PositiveAxis/Bounds/RationalWeightedCancellation.lean).
Upper bounds for a product and a reciprocal give a bound on
the harmonic ceiling of the remaining ratio. The two input
scales may differ. A price for a power of the reciprocal also
suffices for a correspondingly scaled conclusion.

[Transfer a logarithmic bound between rational codes](PositiveAxis/Bounds/RationalLogarithmEquality.lean).
Rational equality preserves the scale and signed upper bound for
the logarithm of the absolute value.

[Change a factor at a fixed logarithmic scale](PositiveAxis/Bounds/RationalLogarithmReprice.lean).
If `C/D = (A/B)(X/Y)^k`, upper prices `a,b` for `A/B` and
`(X/Y)^p` give price `pa + kb` for `(C/D)^p` at that scale.

[Compare upper harmonic endpoints on independent meshes](PositiveAxis/Bounds/RationalHarmonicMeshes.lean).
For horizons covering their respective meshes times `b+1`, the
new endpoint exceeds the old one by at most the reciprocal of the new mesh.

[Cancel a positive power](PositiveAxis/Bounds/RationalLogarithmPowerReflection.lean)
in a logarithmic upper bound. A separate factor can be removed
using its own scale before cancelling the exponent.

[Bound the logarithm of a quotient of powers](PositiveAxis/Bounds/RationalHarmonicRatio.lean)
with independent exponents and rounding only on the numerator.

[Sum affine bounds on logarithms](PositiveAxis/Bounds/RationalLogarithmAffineProduct.lean)
using separate parameters for factors and prices.

[Preserve a linear cost decomposition](PositiveAxis/Bounds/RationalLogarithmProductCost.lean)
while multiplying the factors and adding their error allowances.

[Bound a harmonic interval from below](PositiveAxis/Bounds/RationalHarmonicLowerMesh.lean)
at every mesh of at least 72 using any positive reference mesh.

For nonzero rationals, the [scalar logarithm bounds](PositiveAxis/Bounds/RationalLogarithmCappedPower.lean)
add the bounds on `log |x|` and `log |y|` to bound `log |xy|`.
At the same positive scale `D`, a bound of `a/D` on `log |x|` gives
`k a/D` for `log |xᵏ|`. Both results use the normalized numerator and
denominator. For a possibly zero base, use `power_ceiling` with a positive
upper bound on its absolute value.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `FiniteSeries/` | 19 | Exponential composition and finite-series remainders. |
| `Local/` | 9 | Local logarithm estimates. |
| `PositiveAxis/` | 142 | [Beta-kernel and series certificates](PositiveAxis/Bounds/BetaKernelAndSeriesCertificates.lean), [Right-half-plane logarithm, Mercator series, and factorial-power certificates](PositiveAxis/Bounds/RightHalfPlaneAndMercatorCertificates.lean), [cyclotomic-line, twist-action, and matrix-Horner certificates](PositiveAxis/Bounds/CyclotomicLineAndHornerCertificates.lean), and [clipped-valuation and cyclotomic-average norm certificates](PositiveAxis/Bounds/ClippedValuationAndAverageCertificates.lean). |
| `RightHalfPlane/` | 15 | Right-half-plane increments, continuity, and Mercator comparisons near one. |
| `Robin/` | 3 | Logarithm estimates used by the Robin inequality development. |

For two groups of columns, [`inverse_columns`](PositiveAxis/Bounds/RationalColumnRates.lean) combines the reciprocal rates with a shared divisor and a per-column saving. The lemma `under_drop_factor` cancels a common factor in the mesh. The theorem `bounded_divide_of_joint_rate` converts the combined rates to a size bound after division by a reciprocal ceiling.

The estimate [`under_reciprocal_product`](PositiveAxis/Bounds/RationalReciprocalProductSum.lean) adds nonnegative lower bounds on the logarithms of positive factors without any rounding loss.

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
