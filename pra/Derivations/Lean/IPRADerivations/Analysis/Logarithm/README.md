# `Analysis/Logarithm`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **179 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Constructive logarithm: finite series, local/near-one Mercator comparisons, positive-axis values/increments/bounds (including rational-rate `under` calculus and Robin artanh bounds in `RationalLogarithmRate`), right-half-plane charts, and Robin logarithm estimates.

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
| `PositiveAxis/` | 133 | [Log-sign, common-term cancellation, shifted-floor, box-rate, and dyadic-ceiling certificates](PositiveAxis/Bounds/LogSignCancellationAndBoxCertificates.lean). [Cross-field normalized-product, finite-part row, and cyclic/power logarithm certificates](PositiveAxis/Bounds/NormalizedProductAndCyclicLogCertificates.lean). [Cleared family-place, integral-comparison, `X² + 1` quadratic-domain, Euler/unit-quotient, and cyclic-divisor certificates](PositiveAxis/Bounds/FamilyPlacesAndQuadraticDomainCertificates.lean). [Automatic dyadic-root product, harmonic root-price, finite-part log-price, and separating-root domain certificates](PositiveAxis/Bounds/AutoDyadicRootAndFinitePartCertificates.lean). [Diagonal-prefix scaling and measured frame-slice Gram certificates](PositiveAxis/Bounds/PrefixScaledTableCertificates.lean). [Degree-compressed mixed and short-column polynomial table certificates](PositiveAxis/Bounds/CompressedTableCertificates.lean). [Mixed right-changed and auxiliary-cleared polynomial table certificates](PositiveAxis/Bounds/MixedTableColumnCertificates.lean). [Prescribed prime-power-product scalar certificates](PositiveAxis/Bounds/PrescribedScalarCertificates.lean). [Pure `minValScan` short-column certificates and automatic unit-scalar discharge](PositiveAxis/Bounds/ShortColumnScanAndUnitScalarCertificates.lean). [Per-column weighted Gram certificates and direct rational-constant scalar factors](PositiveAxis/Bounds/WeightedGramAndConstantScalarCertificates.lean). [Factorized, `r`-independent finite-place certificates for `D`, `G`, and `Z`](PositiveAxis/Bounds/FactorizedFinitePlaceCertificates.lean). [Root-independent Horner row coefficient caps, power reflection, and full-rank nonvanishing](PositiveAxis/Bounds/RowCoefficientNormsAndFullRank.lean). [Automatic reserve-funded strict remainders and power-basis finite-place certificates](PositiveAxis/Bounds/StrictReserveAndLocalBasisBounds.lean). [Polynomial table column caps, Hadamard `side` bounds, and strict remainder pricing](PositiveAxis/Bounds/PolynomialTableHadamardBounds.lean). [Power-root remainder reduction, strict matrix quotient budgets, and quantitative sample-floor nonvanishing](PositiveAxis/Bounds/PowerRootReductionAndLowerFloors.lean). [Crossed Gram stacking, conjugation invariance, and solver-grid sample aggregation](PositiveAxis/Bounds/CrossGramStackingAndSamples.lean). [Single-query root-product/determinant bridge, height/volume bounds, and paired Gram metric chaining](PositiveAxis/Bounds/SingleQueryRootCapAndGramBridge.lean). [Bézout separability, coprime lower margins, and separable Gram solver grids](PositiveAxis/Bounds/BezoutSeparabilityAndGramGrid.lean). [Delayed slack removal, dyadic solver grids, and shared-grid corrected Gram norms](PositiveAxis/Bounds/SharedGridCorrectedGramNorms.lean). [Single-rank local conjugation and corrected Gram norm bounds](PositiveAxis/Bounds/SingleRankCorrectedGramNorms.lean). [Local lattice conjugation, diagonal division cells, Newton covers, and signed local bounds](PositiveAxis/Bounds/LocalLatticeConjugationAndCells.lean). [Corrected gain tables, optimal gain ceilings, and blended embedding fees](PositiveAxis/Bounds/CorrectedGainAndEmbeddingFees.lean). [Signed place reading, ceiling pricing, harmonic transfer, and exact fee budgets](PositiveAxis/Bounds/SignedPlaceReadingAndTransfer.lean). [Monic norm heights, Gram rate budgets, and scaled-jet monotonicity](PositiveAxis/Bounds/MonicNormHeightAndRateBudgets.lean). [Rounded-center transport, cubic Hecke margins, and complete harmonic volume tests](PositiveAxis/Bounds/SampledVolumeAndCubicHeckeMargins.lean). [Direct jet product bounds and diagram-column frame lower bounds](PositiveAxis/Bounds/DirectJetAndFrameColumnBounds.lean). [General-rank `(r, v)` `leastRow` sampled prime orders and all-prime local valuation tests](PositiveAxis/Bounds/GeneralRankLeastSampleOrders.lean). [Compensated lifts, sampled witnesses, diagram balance, and powered jet ceilings](PositiveAxis/Bounds/CompensatedLiftAndSampledWitness.lean). [Cubic-mesh sampled witnesses and automatic-`upper` quotient Gram comparisons](PositiveAxis/Bounds/SampledWitnessQuotientComparison.lean). [General-rank `(r, v)` prescribed quotient-by-ceiling Gram cross comparisons from scalar near bounds](PositiveAxis/Bounds/GeneralRankPrescribedQuotientComparison.lean). [General-rank `(r, v)` Gram-price cancellation (`1 ≤ r`, `5 * v ≤ 6 * r`) and signed prime-order budgets](PositiveAxis/Bounds/GeneralRankGramPriceCancellation.lean). [General-rank `(r, v)` signed prime-order budgets, delta-level discount splitting, endpoint reservation, and `multiChargeValBody` specializations](PositiveAxis/Bounds/GeneralRankSignedPrimeOrderBudget.lean). [Prime-weight valuation sums, multi-charge `H * G` collapse, and signed prime-ceiling `under` bounds](PositiveAxis/Bounds/SignedPrimeCeilingAndMultiModulusBounds.lean). [Harmonic-logarithm-weighted prime valuation sums, `TerminalGainWeight.column` bridges, large-modulus binary ceilings, and smooth `under` absorption](PositiveAxis/Bounds/HarmonicWeightedValuationBounds.lean). [Bound the rounded finite logarithm of the unit](PositiveAxis/Bounds/RationalFiniteUnitRows.lean). [Fit a product of three powers below an exponential ceiling](PositiveAxis/Bounds/RationalDyadicCeiling.lean). [Preserve the cost under rational equality](PositiveAxis/Bounds/RationalLogPriceCongruence.lean). [Pay for the box with a single-column rate](PositiveAxis/Bounds/RationalLogarithmBoxScale.lean). [Compute the largest rate for the chosen box estimate](PositiveAxis/Bounds/RationalLogarithmBoxRate.lean). [Bound the rate of a scaled square](PositiveAxis/Bounds/RationalLogarithmSquaredCharge.lean). [Compute the logarithmic cost of a finite part](PositiveAxis/Bounds/RationalFinitePartLog.lean). [Compute logarithms for a row of rational factors](PositiveAxis/Bounds/RationalLogarithmFactorRows.lean). [Bound products and powers of rational scalars](PositiveAxis/Bounds/RationalLogarithmCappedPower.lean) and [divide a signed allowance among equal factors](PositiveAxis/Bounds/RationalLogarithmColumnBudget.lean). [Bound a harmonic ceiling on both sides](PositiveAxis/Bounds/RationalHarmonicCeilingBand.lean) and [use a power of an adjacent ratio](PositiveAxis/Bounds/RationalLogarithmStep.lean). [A harmonic lower estimate](PositiveAxis/Bounds/RationalLogarithmHarmonicFloor.lean). [Cancel a common logarithm in a ratio](PositiveAxis/Bounds/RationalLogarithmCancellation.lean). [Test a price at a specified scale](PositiveAxis/Bounds/RationalLogarithmTest.lean). [Combine two rounded harmonic estimates](PositiveAxis/Bounds/RationalHarmonicCancellation.lean). [Products of rational factors](PositiveAxis/Bounds/RationalLogarithmFactors.lean). [Logarithm of a finite product](PositiveAxis/Bounds/RationalLogarithmProductSum.lean). [Compare with a power bounding the absolute value](PositiveAxis/Bounds/RationalLogarithmPower.lean). Named values, increments, and bounds on the positive real axis including [signed logarithm ceilings](PositiveAxis/Bounds/RationalLogarithmCeiling.lean), [common precision](PositiveAxis/Bounds/RationalLogarithmPrecision.lean), [reciprocal error](PositiveAxis/Bounds/RationalLogarithmReciprocal.lean) and [signed comparisons](PositiveAxis/Bounds/RationalLogarithmComparison.lean). [Combine prices and errors](PositiveAxis/Bounds/RationalLogarithmEnclosures.lean), [test a signed budget](PositiveAxis/Bounds/RationalLogarithmBudget.lean) and [obtain strict rational bounds](PositiveAxis/Bounds/RationalLogarithmGap.lean). [Use a fixed harmonic mesh](PositiveAxis/Bounds/RationalLogarithmHarmonic.lean) and [bound the logarithm of a pair of powers](PositiveAxis/Bounds/RationalLogarithmPair.lean). [Sum prime logarithm bounds](PositiveAxis/Bounds/RationalPrimeProductRate.lean) and [price prescribed signed valuations](PositiveAxis/Bounds/RationalPrescribedRate.lean). [Bound prime products with rounded exponents](PositiveAxis/Bounds/RationalRoundedPrimeRate.lean). [Round down the target after a change of scale](PositiveAxis/Bounds/RationalLogarithmFloorBound.lean). [Bound a logarithm by a dyadic exponent](PositiveAxis/Bounds/RationalLogarithmDyadic.lean) and [price a scaled cyclic bound](PositiveAxis/Bounds/RationalCyclicLogarithm.lean). [Bound a natural logarithm at a prescribed price](PositiveAxis/Bounds/RationalNaturalLogarithm.lean). |
| `RightHalfPlane/` | 15 | Right-half-plane increments, continuity, and Mercator comparisons near one. |
| `Robin/` | 3 | Logarithm estimates used by the Robin inequality development. |

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
