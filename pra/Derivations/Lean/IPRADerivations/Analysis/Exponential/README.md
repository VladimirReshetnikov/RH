# `Analysis/Exponential`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **228 Lean modules** (mostly in `LeanProofs.IPRA.Analysis`). Exponential function in iPRA: finite series, integer powers, polynomial exponentials, Lipschitz/magnitude estimates, positive-axis and right-half-plane evaluators, and regular names.

[Gaussian rational exponentials](StandardGaussianExponential.lean) interpret the finite scalar sum and its cutoff in the standard model. [Moving Taylor sums](ComplexExponentialTaylor.lean) converge as the inputs converge and the cutoff grows.

For a product of graded factors, [Factors](FiniteSeries/Graded/Factors.lean)
and [Products](FiniteSeries/Graded/Products.lean) extract the powers of
a prime supplied by individual entries. [Valuation](FiniteSeries/Graded/Valuation.lean)
adds the common contribution before division, and
[Integral](FiniteSeries/Graded/Integral.lean) proves integrality at the
prime after dividing by pᵐm!.

One extra base-p digit in each coordinate suffices to
[compare graded products](FiniteSeries/Graded/CoordinatePrecision.lean)
at the requested precision. The [weighted sum](FiniteSeries/Graded/ExpansionPrecision.lean)
preserves this precision when [higher digits are chosen independently](FiniteSeries/Graded/Representatives.lean).

[PowerRecords](FiniteSeries/Graded/PowerRecords.lean) encodes products in blocks.
[BlockSelection](FiniteSeries/Graded/BlockSelection.lean) reads their grades and
values, and [PowerSums](FiniteSeries/Graded/PowerSums.lean) equates the resulting
sum with a weighted [expansion](FiniteSeries/Graded/Expansion.lean).
[Constants](FiniteSeries/Graded/Constants.lean) covers empty products and singleton
sums. [BlockDegree](FiniteSeries/Graded/BlockDegree.lean) bounds the total degree,
and [PaidFraction](FiniteSeries/Graded/PaidFraction.lean) proves integrality
when the available valuation covers the denominator.

[ShiftPrice](FiniteSeries/Graded/ShiftPrice.lean) clears the denominator of a
shifted valuation estimate. [ValuationFloor](FiniteSeries/Graded/ValuationFloor.lean)
recovers a signed lower bound, including for a product with a possibly zero factor.

The [weighted selector](FiniteSeries/Graded/WeightedSelector.lean)
combines the geometric estimate, degree bound and fees before rounding.
If `P A ≤ K B` and `P,K,D` are positive, the
[signed ceiling comparison](../../Foundations/SignedCeilings.lean)
gives `⌈A/(K D)⌉ ≤ ⌈B/(P D)⌉`. This permits either numerator to be
negative. Subtract the same integral costs after rounding.

[`scaled_charge`](FiniteSeries/Graded/ScaledCharge.lean) clears a
rational upper bound on a correction before taking the signed ceiling.
For positive `L,A` and `L D U ≤ V`, this replaces `⌈(B − D U)/A⌉`
by the lower bound `⌈(L B − V)/(L A)⌉`. The numerator may be negative.

[Cancel the part common to the gain and the row allowance](FiniteSeries/Graded/HalfThresholdCredit.lean).
Use `half_threshold_credit` to keep the full loss after
rounding the threshold. Theorem `repeated_half_credit`
accounts for the second rounding in the least row entry.

[Put selected and discounted rows on scale 2H](FiniteSeries/Graded/HalfThresholdComparison.lean).
Theorems `selected_comparison` and `discounted_comparison`
use the same allowance and discount when `P = kF`. Apply
`comparison_of_index` to remove the index at a cost of
two extra units per selected row.
For arbitrary rank and dimension `(r, v)` with `r ≤ v`,
[GeneralRankHalfThresholdComparison](FiniteSeries/Graded/GeneralRankHalfThresholdComparison.lean)
generalizes both repeated half-threshold credit and row comparisons
(9 theorems, zero `GRH/` imports).

[ShiftReserve](FiniteSeries/Graded/ShiftReserve.lean) keeps the unused part of the
degree available. [OrderBudget](FiniteSeries/Graded/OrderBudget.lean) and
[OrderMultiplier](FiniteSeries/Graded/OrderMultiplier.lean) account for the
factorial denominator, while [OrderSlack](FiniteSeries/Graded/OrderSlack.lean)
splits the remaining allowance exactly. Its `charge_reserve` lemma combines a scaled cost
with an upper bound on a second term before this split.

[PaddedFraction](FiniteSeries/Graded/PaddedFraction.lean) computes the exact
power of the base carried by padded blocks. [PaddedRecords](FiniteSeries/Graded/PaddedRecords.lean)
recovers the selected values. [PowerIntegral](FiniteSeries/Graded/PowerIntegral.lean)
proves prime integrality at a selected term.

[PowerSumModel](FiniteSeries/Graded/PowerSumModel.lean) proves integrality
in any generated PRA model from the grade equations on the selected entries.

[Finite Laplace moments](FiniteSeries/GaussianFiniteLaplaceMoments.lean)
express a weighted sum of truncated exponentials as a sum over degrees.
For nonnegative terms, increasing the cutoff can only increase a moment.

The [moment buffer](FiniteSeries/GaussianLaplaceCoefficientBuffer.lean) stores
coefficients in descending degree. It [depends only on values at the nodes](FiniteSeries/GaussianLaplaceCoefficientBufferEquality.lean).
Evaluating the polynomial at `z` gives the same result as
[multiplying each node argument by `z`](FiniteSeries/GaussianLaplaceDiskReadback.lean)
before summation. Positivity gives a [bound on the unit disk](FiniteSeries/GaussianLaplaceDisk.lean).

A [finite Laplace window](FiniteSeries/GaussianLaplaceWindow.lean) uses one
affine substitution to evaluate the same moment table at every displaced argument.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Estimates/` | 49 | [Bound each sample of an exponential on a larger disk](Estimates/Magnitude/GaussianExponentialSampleBounds.lean). Lipschitz and magnitude bounds for the exponential function. |
| `FiniteSeries/` | 70 | Scalar terms, majorants, tails, binomial comparisons, and diagonal products. |
| `IntegerPowers/` | 7 | Integer-power identities and estimates. |
| `RationalPowers/` | 5 | [Dyadic weights](RationalPowers/RootWeight.lean) for reciprocal rational powers. [Compare adjacent weights](RationalPowers/RootWeightAdjacent.lean) for exponents up to one. |
| `Names/` | 35 | [Sample a complex Dirichlet phase](Names/Phases/ComplexPhase.lean), [bound its variation](Names/Phases/ComplexPhaseVariation.lean) and [interpret the samples in the standard model](Names/Phases/ComplexPhaseReading.lean). Disk/radius/rational evaluators, addition/inversion identities, local perturbations, and Taylor/derivative transport. |
| `Polynomials/` | 26 | Polynomial exponential coefficients and recomposition. |
| `PositiveAxis/` | 27 | Finite-series order/term estimates and regular values, order, and injectivity on the positive axis. |
| `RightHalfPlane/` | 7 | Right-half-plane exponential bounds and evaluators. |

## Reciprocal rational powers

For positive `n` and `b`, [rootWeight](RationalPowers/RootWeight.lean) computes
`⌊2^k n^(−a/b)⌋` by integer comparisons. [Equal fractions](RationalPowers/RootWeightRational.lean)
give the same numerator. At exponent one, `root_weight_at_one` reduces the weight
to integer division. [Increasing the precision](RationalPowers/RootWeightPrecision.lean)
nests the enclosures, and [changing the exponent](RationalPowers/RootWeightExponent.lean)
gives a bound on the resulting decrease in the weight.

The [standard interpretation](../../AnalyticNumberTheory/DirichletCharacters/RootWeightReading.lean)
bounds the error in a rounded Dirichlet prefix. The modules retain their original
`LeanProofs.IPRA.AnalyticNumberTheory.GRH` namespaces for compatibility.

## One threshold for a product

[`net_threshold_le`](FiniteSeries/Graded/NetThreshold.lean) compares
an adjusted selector with `K = ⌈(2 L H G − Y)/(4 L H F)⌉`. The
[price budget](FiniteSeries/Graded/NetPriceBudget.lean) separates the
cost after credit from the offsets and the charge for higher columns.
For positive `L,H,F` and `L K ≤ k`, the
[product estimate](FiniteSeries/Graded/ThresholdStack.lean) gives
`2 H (L G − 2 F k) ≤ Y`, including negative thresholds.

[Compare charges on different scales](FiniteSeries/Graded/ThresholdComparison.lean).
Increasing the loss per unit can only lower the signed threshold
and raise the unsigned allowance at the same or a larger copy count.

With one [signed charge](FiniteSeries/Graded/ThresholdCombined.lean)
covering `2(e+t)−g`, retain the unit credit at the common threshold.
When both positive rows vanish, use the whole loss in the comparison.

The [carry estimate](FiniteSeries/Graded/ThresholdCarry.lean)
allows a different number of columns for the index and for the gain.
It preserves their signed difference when charging the remaining rows.

For `U ≥ 2p` and `p ≥ 1`, [the quotient](FiniteSeries/Graded/CollisionCredit.lean)
`w = ⌊2U/p⌋` satisfies `2p w ≥ 3U`. When `p` is prime,
[one power](FiniteSeries/Graded/CollisionProduct.lean) with exponent
`⌈2LU/p⌉` covers a deficit of `w` in each of `L` factors.

The identity [`table_evaluation`](Polynomials/GaussianExponentialPolynomialSum.lean) represents a sum of polynomial multiples of truncated exponentials by a single coefficient list. Its degree bound is independent of the number of rows.

The theorem [`cost_bound`](Polynomials/GaussianExponentialPolynomialBounds.lean) bounds every row on the unit disk by the maximum of the rounded Horner sizes.

The estimate [`cutoff_distance`](Polynomials/GaussianExponentialPolynomialTail.lean) uses one exponential order on the whole unit disk. It grows linearly with the argument bound and logarithmically with the row count, amplitude bound and precision denominator.

If each exponent vanishes at zero, [`values_center`](Polynomials/GaussianExponentialPolynomialCenter.lean) recovers the sum of the amplitudes there at every exponential order.

The identity [`point_central_product`](Polynomials/GaussianExponentialCentralFactor.lean) factors the conjugate central amplitude sum into a common reference and a row scalar.

The construction [`family`](Polynomials/GaussianExponentialFamily.lean) supplies amplitudes with prescribed constant terms and exponents vanishing at zero. Arbitrary coefficient generators give the higher terms.

The maximum in [`largest`](Polynomials/GaussianExponentialFamilyBounds.lean) bounds the polynomial costs across all rows before a common exponential order is chosen.

The theorem [`positive_exponent`](Polynomials/GaussianPositiveExponent.lean) constructs exponent coefficients for sums of terms with strictly positive rotation weights and a shared degree bound.

The theorem [`decay_bound`](Estimates/Shells/GaussianRationalDyadicDecay.lean) bounds every rational observation of the negative exponential by 2⁻ᴿ whenever its time is at least R.

The bound [`polynomial_budget`](Estimates/Shells/GaussianShellBudget.lean) allows for every point of a box of variable rank and a polynomial weight while retaining geometric decay.

The theorem [`tail_bound`](Estimates/Shells/GaussianDyadicTail.lean) sums a finite geometric majorant with a bound independent of the last index.

The estimate [`sum_le`](Estimates/Shells/GaussianShellSum.lean) bounds a finite Gaussian shell by 2⁻ʳ using the enclosing box and a bound on each term.

The lemma [`prefix_distance`](Estimates/Shells/GaussianShellPrefix.lean) bounds the cost of recomputing all retained shells at a later precision.

The estimate [`suffix_bound`](Estimates/Shells/GaussianShellSuffix.lean) controls a change in cutoff at a fixed precision using bounds only on shells from the threshold to the row clock.

The theorem [`regular_closed`](Estimates/Shells/GaussianShellSeries.lean) constructs a fast name for a series from regular shells and a geometric bound above a threshold.

The estimate [`shell_bound`](Estimates/Shells/GaussianWeightedDecay.lean) proves decay for a weighted squared Gaussian and allows zero weights outside the shell.

The theorem [`sample_bound`](Estimates/Shells/GaussianShellTable.lean) bounds every observation of a shell computed from a finite table of weights and rational times.

The closed derivation [`series_regular_closed`](Estimates/Shells/GaussianShellExpansion.lean) constructs a fast name for a series of weighted squared Gaussians from arithmetic bounds on the input tables.

The rule [`flat_at`](Estimates/Shells/GaussianShellAmplitude.lean) reads the amplitude of a given shell entry at the precision used for the reciprocal test.

The identity [`term_eq`](Estimates/Shells/GaussianSignedShellTerms.lean) matches a signed shell term to its column in the finite sign table. The selected word defines the weights beyond the table as well.

The theorem [`exact_anchor`](Estimates/Shells/GaussianSignedShellObservation.lean) identifies observation three of the signed shell series, including the origin, with the selected finite value.

The bound [`geometric`](Estimates/Shells/GaussianSignedShellInput.lean) controls the tail of a signed series from shell sizes, positive denominators and a quadratic lower bound on the times.

The closed derivation [`inverse_closed`](Estimates/Shells/GaussianSignedShellInverse.lean) constructs a reciprocal of the signed Gaussian series for any sign table satisfying the diagonal sign convention.

The lemma [`sample_lower`](Estimates/Shells/GaussianNamedTimeLower.lean) bounds every positive exponential sample below by 2ᴶ when all observations of its real input are at least J and the radius covers J.

The theorem [`decay_bound_closed`](Estimates/Shells/GaussianNamedTimeDecay.lean) bounds each reciprocal sample by 2⁻ᴶ. The sampler represents the exponential of the negated time.

The theorem [`entry_bound`](Estimates/Shells/GaussianNamedTimeEntries.lean) controls the weighted squared modulus of a sampled exponential using the lower bound supplied at its slot.

The estimate [`shell_bound`](Estimates/Shells/GaussianNamedTimeShell.lean) absorbs the entire box volume when every time on shell r is at least (2N+1)r.

The closed derivation [`inverse_closed`](Estimates/Shells/GaussianNamedTimeInverse.lean) constructs a reciprocal for signed Gaussian shells whose times are given by fast real names with certified sample bounds.

The theorem [`input_of_order`](Estimates/Shells/GaussianNamedTimeRadius.lean) supplies all sample bounds for the time evaluator from regularity, nonnegative observations and a real lower bound.

The lemma [`slot_input`](Estimates/Shells/GaussianOrderedTimeBudget.lean) computes both natural bounds for the time at a shell entry and verifies them using a margin of one in real order.

The closed derivation [`inverse_closed`](Estimates/Shells/GaussianOrderedTimeInverse.lean) constructs a reciprocal for signed Gaussian shells with no tables of radius or decay bounds.

The theorem [`time_order`](Estimates/Shells/GaussianEnergyBudget.lean) bounds a quarter of the energy below by (2N+1)r+1 from a box test when r ≥ 16B²(2N+3).

The lemma [`slot_of_vector`](Estimates/Shells/GaussianEnergyEntry.lean) certifies the time at one entry from coordinate regularity and the existence of a precision witnessing escape from a box.

The closed theorem [`inverse_closed`](Estimates/Shells/GaussianEnergyInverse.lean) supplies a reciprocal of the signed Gaussian series from a box test on each tail vector.

The theorem [`inverse`](Estimates/Shells/GaussianSignedBoxSeries.lean) derives a reciprocal for a signed Gaussian series from vector estimates on the supported words of a signed box.

The theorem [`point_at`](Estimates/Shells/GaussianSignedBoxPoints.lean) recovers the radius and supported word at any valid sign-table address, even across unbounded gaps between shells.

The theorem [`weight_on_word`](Estimates/Shells/GaussianSignedBoxPairing.lean) evaluates each weight from the pairing of supported words and one chosen character for the whole series.

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.

## Quadratic correction

[Compute the rational coefficients](FiniteSeries/RationalQuadraticExponential.lean)
of a signed Taylor series times exp(h Z²/p) and prove that p^d clears
the degree-d coefficient at every odd prime. [Splitting the scaling](FiniteSeries/RationalQuadraticScaling.lean)
gives the two factorial weights before reduction to residues.

[RationalQuadraticRatio](FiniteSeries/RationalQuadraticRatio.lean) cancels any positive common
factor of the quadratic numerator and denominator when the resulting
coefficient is a natural number. The entire rational table is unchanged.

[RationalQuadraticSeries](FiniteSeries/RationalQuadraticSeries.lean)
 packages this calculation through a variable order. For a fixed signed
 quadratic correction and curve coefficient,
 [RationalThetaSeries](FiniteSeries/RationalThetaSeries.lean) proves
 that extending the order preserves earlier rational entries and that
 multiplication by p^m clears coefficient m at any odd prime p.
