# `Analysis/RationalArithmetic`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **818 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Rational and Gaussian-rational arithmetic infrastructure: complex arguments/circles, covers, directions, distances, embeddings, fibers, finite sums/products, grids, intervals, norms, order bounds, powers, representations, scaling, row spans, and translations.

[Distributivity](Complex/GaussianRationalDistributivity.lean) holds for
Gaussian rationals with independent denominators. The resulting codes
are equal even when the input codes are not canonical.

[Compute the coordinate sums of Gaussian rationals](Embeddings/RationalGaussianCoordinates.lean).
Use `imag_product` for a rational scalar,
`imag_sum` for the imaginary coordinate
and `pair_sum` to reconstruct the sum.

The [integer embedding](Embeddings/RationalSignedInteger.lean) represents
a natural number `a` by the normalized fraction `a/1`. The code `natCode`
preserves addition, multiplication and order. The lemma `natural_sum`
turns a sum of embedded naturals into the code of their sum. For a signed
integer `z`, `signed_square` identifies its squared code with the code of
`|z|²`.

Use the [signed numerator test](Embeddings/GaussianNumeratorReading.lean)
for integrality and [common denominator arithmetic](Embeddings/GaussianScalarResidue.lean)
to read signed quantities. The [residue relation](Embeddings/GaussianIntegralResidue.lean)
allows arbitrary natural representatives at positive modulus, including
unreduced products and sums. [Propagate a magnitude bound](Embeddings/GaussianBoundedResidue.lean)
alongside the residue to [recover equality](Embeddings/GaussianResidueRecovery.lean)
when the modulus exceeds the combined bound.

[Differences of natural points](Embeddings/GaussianNaturalDifference.lean)
have explicit signed readings. For canonical Gaussian rationals the
[equality criterion](OrderBounds/SlackRemoval/GaussianCanonicalEquality.lean)
uses a distance estimate at the precision computed from their difference
and the error budget.

A canonical Gaussian rational represents a [real integer](Embeddings/GaussianIntegerCell.lean)
when its imaginary part vanishes and its real denominator is one.
The [signed point](Embeddings/GaussianSignedPoint.lean) represents the
integer `p − q` on the real axis. The theorem `signed_mul` multiplies
two such points, and `signed_point_bound` bounds the norm by `|p − q|`.
The theorem `signed_point_code` identifies this point with the
[integer scalar](Embeddings/GaussianSignedScalar.lean) for the same pair.
Consequently, `signed_prefix` can sum the two natural parts independently.
[Signed products](Embeddings/GaussianSignedProducts.lean) track divisibility.
[Coprime cancellation](PrimeDivisibility/GaussianIntegerDescent.lean) recovers
integrality from a positive multiple. For an integer divisible locally by
a prime power, the quotient by that power is again an integer.
[Prime power division](PrimeDivisibility/GaussianPrimeScaling.lean)
tracks the exponent that remains after division.

A [scalar rational code](Representations/RationalCode.lean) stores
`(u − v) / d` as `pairT (pairT u v) (d − 1)` for `d ≥ 1`. Both numerator
parts survive encoding, even when they have a common summand.
Every decoded denominator is positive.

For a [reduced rational](Representations/RationalNormalForm.lean) with
numerator `n` and denominator `d`, a cross product `a*d = n*D` implies
`d ∣ D` by coprimality. The theorem `denominator_dvd` proves this even
when `D` is zero. Applying it twice gives uniqueness of the denominator
for two reduced codes of the same value.

For [normalized signed fractions](OrderBounds/RationalNormalizedOrder.lean),
`order_iff` proves in iPRA that `X/a ≤ Y/b` is equivalent to `b X ≤ a Y`
when both input denominators are positive. At a common denominator,
`cleared_order` recovers `X ≤ Y` and `ordered` gives the converse.

For example, consider three points at heights `X, Y, Z` with horizontal
gaps of 2 and 3. If `(Y-X)/2 ≤ (Z-X)/5`, then `2(Y-Z) ≤ 3(X-Y)`.
The [secant comparison](OrderBounds/RationalSecantBounds.lean) proves
this for arbitrary positive gaps. The theorem `adjacent` takes any
common multiple of the gaps, here 6, to express both drops as integers.

[Apply the triangle inequality](OrderBounds/RationalAbsoluteTriangle.lean) to compare the absolute
value of a rational code to that of an approximation.

[Read a Gaussian distance bound on embedded rationals](OrderBounds/RationalEmbeddedDistance.lean) as
a scalar bound on their absolute difference.

[Convert a rational square bound to an absolute bound](OrderBounds/RationalSquareMajorant.lean)
with explicit numerator and denominator powers.

[Read powers of a complementary fraction](OrderBounds/RationalPowerComplement.lean) with the
original denominator raised to the same power.

[Carry an additive error through an affine step](OrderBounds/RationalAffineEstimate.lean) while
retaining the actual multiplier of the main term.

[Remove an additive error of at most one half](OrderBounds/RationalHalfAbsorption.lean) from
a rational lower estimate of one.

[Convert a rational product estimate to a natural bound](OrderBounds/RationalProductLowerTransfer.lean)
using a lower bound of one half.

[Clear the denominator of a fractional factor](OrderBounds/RationalComplementCross.lean) and
compare it to any rational factor at least one.

[Move a factor 1/m across a radius bound](OrderBounds/RationalUnitFractionBound.lean) for any
embedded rational code and positive m.

[Scale a two-sided gap estimate for fractions](OrderBounds/RationalScaledFractionGap.lean) by dividing
both fractions by the same positive integer.

[Bound an absolute difference by two additive comparisons](OrderBounds/RationalAbsoluteGap.lean),
using the same error in both directions.

[Cancel a shared term in an absolute difference](OrderBounds/RationalSubtractGap.lean) even
when the two rational inputs use different representations.

[Add consecutive absolute error bounds](OrderBounds/RationalAbsoluteErrors.lean)
to bound the difference between the endpoints of a chain
with one or two intermediate rational values.

[Carry a pair of rational upper bounds with a common error](OrderBounds/RationalTwoSidedGap.lean)
through changes of representation and increases in the error.

[Bound the difference of two rationals in the same interval](OrderBounds/RationalIntervalDifference.lean)
by the upper endpoint when the lower endpoint is zero.

[Halve the remaining allowance in a rational upper bound](OrderBounds/RationalGeometricStep.lean)
and discard any unused fraction at the end.

[Accumulate rational increments with a common denominator](OrderBounds/RationalFractionIncrement.lean)
by bounding the sum of their numerators.

[Add two bounded endpoints to a gap estimate](OrderBounds/RationalGapEndpoints.lean)
using the width of their common interval only once.

[Move a positive factor through a magnitude bound](OrderBounds/RationalEmbeddedScaling.lean)
with `scale_iff` or `clear_scale`.
Use `drop_scale` to keep the original
bound A when passing from Q x to x.

For positive T, the [scaled product bound](OrderBounds/RationalScaledProductBound.lean)
allows the second factor a larger bound by dividing the first factor by T.

If `b ≥ 1` and `|y/Z| ≤ 1`, the bound `|g| ≤ a/b` also holds
for [the normalized product `(g·y)/Z`](OrderBounds/RationalNormalizedProduct.lean).

[Combine and scale rational errors](OrderBounds/RationalEmbeddedTriangle.lean)
with `embed_triangle` for differences
through a common intermediate code
and `scale_bound` for multiplication
by a natural number.

[Transfer errors through a scaled intermediate value](OrderBounds/RationalScaledComparison.lean)
using `transfer_error`. With d c β = t
and positive d and c, the two bounds
A and B give the bound A + d B on
the final difference.

[Bound the two coordinates separately](OrderBounds/GaussianCoordinateBounds.lean)
using `coordinates_bound`. The
coordinate bounds keep the same
numerator and positive denominator.

[Scale both coordinate differences](OrderBounds/GaussianCoordinateDifferences.lean)
with `scaled_coordinates`. One
distance bound A/Q suffices for
the real and imaginary estimates.

The [order laws](OrderBounds/RationalOrderLaws.lean) let you replace a
rational code by another code of the same value on either side of an
inequality. For example, `cancel_positive_rationalLE` derives `x ≤ y`
from `k x ≤ k y` and `0 < k`. It multiplies both sides by the positive
reciprocal of `k` and uses equality of represented values to cancel.
For a comparison of embedded natural numbers, `le_of_natCode_le`
recovers the original inequality between the naturals.

[Combine errors in a Gaussian product](Powers/GaussianPowers/GaussianRationalProductApproximation.lean).
Use `distance_product_approximation`
to replace two factors and then
approximate their product at a
common precision.

[Reduce the exponent in a product of scaled values](Powers/GaussianPowers/GaussianRationalPowerReduction.lean).
Use `scaled_product` to combine
powers and `reduce_power_product`
to remove one factor w^N with an
explicit distance bound.

[Use one estimate on both sides of the degree](Powers/GaussianPowers/GaussianRationalPowerProducts.lean).
Combine `power_bound_below` with
`product_below_degree` and
`product_past_degree` for a bound
uniform in the exponents.

The [power order laws](Powers/RationalPowerBounds/RationalPowerOrder.lean)
prove that raising nonnegative rationals to the same natural power preserves
their order. The factor `m^m` is positive even for the empty list, since
the zeroth power is one.
For a fixed base 1 + c with c positive,
[compare the exponents by comparing the powers](Powers/RationalPowerBounds/RationalPowerExponent.lean).

The [rational product](FiniteProducts/RationalFiniteProduct.lean) starts
at one and multiplies by each successive entry. The
[product laws](FiniteProducts/FactorOperations/RationalProductLaws.lean)
give exact equalities of codes for shifts, pointwise products and
constant factors. For `ratProd_congr_bounded_code`, the corresponding
entries need only represent the same value. Each multiplication returns
a normalized code.

If `fᵢ cᵢ^m = gᵢ` holds at each index, the
[product correction](FiniteProducts/FactorOperations/RationalProductCorrection.lean)
gives the code equality `(∏ fᵢ)(∏ cᵢ)^m = ∏ gᵢ`. In particular,
`reciprocal_correction` proves the pointwise equality for
`fᵢ = gᵢ (1/cᵢ)^m` when `cᵢ` is nonzero.

[Normalize each factor](FiniteProducts/Estimates/RationalProductNormalization.lean)
by a common power of its own reciprocal scale. Complementary
bounds on the factors and reciprocals give absolute value at
most one for the product. For nonzero scales, one multiplication
recovers the original product code.

[Read a repeated product as a power](FiniteProducts/FactorOperations/RationalRepeatedProduct.lean).
Equality with a fixed code below the cutoff suffices. The product
and power codes agree even for an unreduced base.

[Separate the product of the multipliers from the accumulated error](FiniteProducts/Estimates/RationalAffineIteration.lean)
in a finite rational recurrence.

[Apply the finite product estimate at a model point](FiniteProducts/Estimates/RationalAffineSteps.lean) by
checking the recurrence on named indices.

[Compute the exact product code for powers of fractions](FiniteProducts/FactorOperations/RationalFractionProduct.lean)
when the base denominators are positive.

[Sum termwise rational bounds](FiniteSums/RationalIdentities/RationalFractionSumBound.lean) with one fixed scale
and a separate bound for the sum of the comparison terms.

[Compare products with natural powers on opposite sides](FiniteProducts/Estimates/RationalProductCrossBound.lean)
while allowing zero factors.

[Extend a comparison by an unweighted tail](FiniteProducts/Estimates/RationalProductCrossTail.lean) without
changing the weights on the prefix.

[Check prefix and tail comparisons on named indices](FiniteProducts/Estimates/RationalCrossPrefix.lean)
at a model point.

[Apply exact fractional weights to selected rows](FiniteProducts/Estimates/RationalWeightedPrefix.lean) and
use the ordinary pointwise bound on the remaining rows.

[Cancel a common positive scale](FiniteProducts/Estimates/RationalWeightBound.lean) to recover a bound
on a natural weight raised to a power.

[Sum a rational inequality with an additive error](FiniteSums/RationalIdentities/RationalSumGap.lean)
that may vary at each index.

[Sum pointwise absolute error bounds](FiniteSums/RationalIdentities/RationalSumError.lean)
to bound the absolute difference of two rational sums.
Each term may have its own denominator.

For T ≥ 1, [keep the total error within 1/T](FiniteSums/RationalIdentities/RationalUniformError.lean)
by allowing an error of at most 1/((N + 1)T) in each of N terms.
This choice works for the empty sum as well.

To [compare two values after both change](FiniteSums/RationalIdentities/RationalUniformDistance.lean),
bound the original difference and each change by 1/(4T).
Then the new difference is at most 1/T for T ≥ 1.

For two sums with the same binary mask, [compare only retained terms](FiniteSums/RationalIdentities/RationalMaskedSumError.lean).
The sum of nonnegative bounds on their absolute differences
bounds the absolute difference of the retained sums. The
bounds can be zero on discarded indices.

For any binary mask, [subtracting the retained sum from the full sum gives the omitted sum](FiniteSums/RationalIdentities/RationalComplementMask.lean).
The equality holds for the resulting rational codes.

For T ≥ 1, suppose filtering an auxiliary sum changes it by
at most 1/(2T). To [bound the change in the original sum by 1/T](FiniteSums/RationalIdentities/RationalOmissionError.lean),
bound the absolute differences on omitted terms by a
nonnegative envelope of total at most 1/(2T).

[Bound the error from deleting any subset of a tail](FiniteSums/RationalIdentities/RationalTailMask.lean)
by summing a nonnegative row that bounds absolute values on the tail.
The row can be zero before the cutoff.

[Compare two rationals via a full sum and a masked sum](FiniteSums/RationalIdentities/RationalTailComparison.lean)
by adding both approximation errors to the sum of the tail bounds.
If the total is at most 1/T for T ≥ 1, the embedded difference
satisfies the same bound.

[Sum two-sided errors with a common denominator](FiniteSums/RationalIdentities/RationalSumScaledGap.lean) at a
model point using one bound on the sum of their numerators.

[Bound a nonnegative rational sum by a majorant](FiniteSums/RationalIdentities/RationalSumInterval.lean) at a model point
from tests at the named indices.

[Bound the increase of a rational sum over any segment](FiniteSums/RationalIdentities/RationalSumSegmentBound.lean)
from a common upper bound for its terms.

[Estimate the cost of doubling a prefix](FiniteSums/RationalIdentities/RationalDyadicSlice.lean) from the
termwise bound on the added half.

[Combine consecutive doublings into a single estimate](FiniteSums/RationalIdentities/RationalDoublingBlock.lean)
using bounded induction at a model point.

[Keep the Abel expression unchanged when adding two terms](FiniteSums/WeightedSums/RationalAbelUpdate.lean)
at the same weight.

[Preserve an upper bound as the weight decreases](FiniteSums/WeightedSums/RationalAbelOrder.lean)
using the ordinary prefix comparison.

[Advance the Abel bound through successive prefixes](FiniteSums/WeightedSums/RationalAbelPrefix.lean)
using the last weight in each nonempty prefix.

[Transfer prefix comparisons to weighted sums](FiniteSums/WeightedSums/RationalAbelComparison.lean)
for common nonincreasing weights in [0,1].

[Scale a list without changing its parameter](FiniteSums/WeightedSums/RationalScaledList.lean) and
factor the scalar out of its sum.

[Reindex a rational sum along a partial matching](FiniteSums/Reindexing/RationalPartialReindex.lean) with
zero terms at the unmatched indices.

[Subtract a reindexed list from a rational sum](FiniteSums/RationalIdentities/RationalListDeletion.lean) using
a termwise decomposition and equality of the removed sum codes.

[Pull a list back along a partial matching](FiniteSums/Reindexing/RationalPartialPullback.lean) with a
support check only on the original list.

[Subtract nested selections of the same rational weight](FiniteSums/WeightedSums/RationalMaskDifference.lean)
to obtain the list of removed contributions.

[Pull a selected weight back along a partial map](FiniteSums/Reindexing/RationalPullbackMask.lean)
with zero contributions outside the target list.

[Construct a permutation in a generated model](FiniteSums/Reindexing/RationalPermutationMaps.lean).
Give `permutes_of_maps` the range bound
and inverse equation for each direction
on all inputs below N.

[Use a single right inverse](FiniteSums/Reindexing/RationalPermutationSection.lean).
Apply `permutes_of_section` with q(j) below
N and p(q(j)) = j for every j below N.

[Move a label comparison across a permutation](FiniteSums/Reindexing/RationalPermutationImage.lean)
using the two local inverse equations.

[Bound the retained sum from below](FiniteSums/RationalIdentities/RationalDeletionBound.lean) by comparing
a rearrangement of the losses term by term with the original list.

[Transfer a factor of 1−1/q into the running multiplier](FiniteProducts/Estimates/RationalEulerStrip.lean)
by multiplying the numerator by q and the denominator by q−1.

[Iterate the complementary factor bound](FiniteProducts/Estimates/WeightedStrip.lean)
to bound the initial value by an Euler product when the last value is one.

[Bound a sum of natural lower approximations](FiniteSums/RationalIdentities/RationalLowerMesh.lean)
from a rational upper bound on the sum they approximate.

[Expand a fraction by reciprocal differences](FiniteSums/RationalIdentities/RationalReciprocalLayers.lean)
from its denominator up to a common upper bound.

[Sum fractions with a common denominator](FiniteSums/RationalIdentities/RationalCommonDenominator.lean)
and combine sums using pointwise equalities at a model point.

[Evaluate the rows of a threshold table](FiniteSums/Reindexing/RationalThresholdRows.lean)
by adding all weights whose sizes lie at or below the threshold.

[Recover one fraction from a threshold column](FiniteSums/Reindexing/RationalThresholdColumns.lean)
by adding its share at the upper endpoint.

[Sum reciprocal weights by size threshold](FiniteSums/Reindexing/RationalThresholdSum.lean)
using any table length that preserves the relevant counts.

[Bound a sum over blocks of doubling intervals](FiniteSums/RationalIdentities/RationalGeometricBlocks.lean)
by keeping the remaining geometric allowance in a finite induction.

[Extend a prefix by rational zeros](FiniteSums/RationalIdentities/RationalPrefixExtension.lean)
while preserving the exact sum over every longer range.

[Obtain a uniform bound from dyadic decay](FiniteSums/RationalIdentities/RationalDyadicMajorant.lean)
by padding the prefix and grouping the later positions into blocks.

[Compare two contributions at one threshold](FiniteSums/Reindexing/RationalThresholdError.lean)
using the positive part of the count difference.

[Compare sums of threshold contributions](FiniteSums/Reindexing/RationalThresholdComparison.lean)
by adding the dyadic bounds separately in each direction.

[Represent a rational product of integer affine factors](FiniteProducts/Estimates/RationalAffineProduct.lean)
by the zeroth entry of a signed difference table.

[Allow cancellation within consecutive pairs](FiniteSums/RationalIdentities/RationalPairedSumBound.lean)
using `RationalFiniteSum.paired_bound`.
Compare c ∑f and ∑g on 2N terms
by checking N bounds on pairs.

[Read a projected Gaussian sum in rational arithmetic](FiniteSums/RationalIdentities/GaussianProjectedSum.lean)
with `GaussianProjectedSum.scaled_sum`.
Use `embed_scale` for the effect of
a natural scale on one rational code.

[Bound a running total that may be recoded](FiniteSums/RationalIdentities/RationalRunningError.lean)
using `RationalFiniteSum.running_error`.
Check the zero value, the rational
addition law and one error bound
for each scaled increment.

[Splitting a product or regrouping consecutive factors](FiniteProducts/FactorOperations/RationalProductBlocks.lean)
preserves its exact code, including when a block is empty.
[Padding a product with ones](FiniteProducts/FactorOperations/RationalProductPadding.lean)
also preserves the code. The triangular product uses these facts to
[flatten a strict triangle](../LinearAlgebra/Matrices/RationalTriangleFlat.lean)
by filling each row to the same length.

For ratios of powers of a single prime,
[`ratio_product_sum`](PrimeDivisibility/RatioProducts.lean) computes
the exact product code by summing the numerator exponents and the
denominator exponents separately. If each denominator exponent is
`u`, then `ratio_product_uniform` gives `N u` over `N` factors.

For a prime `p`, [`grouped_product`](PrimeDivisibility/RatioFiberProducts.lean)
multiplies `N` factors `p^(K bᵢ)/p^u` where `bᵢ` sums weights over the
fiber of `i`. The numerator exponent is `K` times the total input weight.
The denominator exponent is `N u` even when some fibers are empty.

For [finite sums](FiniteSums/RationalIdentities/RationalSignedCommonDenominator.lean),
`sum_dvd` takes a divisibility proof for each pair of corresponding
denominators. The reduced denominator of the first sum then divides the
**product** of the denominators in the second list. For example, integer
multipliers on the entries of a column preserve this divisibility.

If both components of a Gaussian rational have common denominator
`E > 0`, its squared norm can be written over `E²`. The theorem
[`norm_power_denominator_dvd`](Powers/GaussianNormPowerDenominator.lean)
shows that the reduced denominator of the `S`th power of this squared norm
divides `(E²)^S`. This also covers the zeroth power.

For a point in the disk of radius `R`, [coordinate bounds](Distances/GaussianRationalL1.lean)
put both signed coordinates in the interval `[−R,R]`. On the
[square grid](Grids/GaussianRationalSquareGrid.lean) of spacing `1/M`
with `M > 0`, rounding each coordinate incurs an error at most `1/(2M)`.
The theorem `native_error_half` adds their squares to give the bound
`1/(2M²)` after clearing denominators. At a cell center both errors
reach the half-step bound.

[Round to a multiple of a positive integer c](Grids/RationalIntegerRounding.lean)
using `RationalIntegerRounding.nearest`.
The returned coefficient is integral
and `half_error` bounds the rounding
error by c/2.

[Rounding](Grids/GaussianRationalNearestInteger.lean) the real part of a
Gaussian rational `z` gives a closest integer. In `best_sq`, the squared
imaginary component is the same for every candidate. The real comparison
is a [nearest-multiple problem](../../Foundations/NearestMultiple.lean)
after clearing the common denominator. For positive `D`, the theorem
`nearInteger_check` decides whether **some** integer lies within `1/D` of
`z` using a single comparison with the rounded value.

A tie is harmless for this test. For instance, both 0 and 1 are within
`1/2` of `1/2`. To recover a particular integer, `nearest_of_lt_half`
requires a radius `M/B` with `2M < B`.

For a [weighted power sum](Grids/GaussianRationalMomentSamples.lean),
`exact_trace` recovers a signed integer by rounding. The reference sum
can be as far as `1/8` from the integer, and sampling can introduce
another `1/8` of error. Their sum still lies below the `1/2` threshold.

For reduced fractions with denominators `a` and `b`, the
[separation theorem](PrimeDivisibility/RationalProximity.lean) forces
equality if the distance is strictly below `1/(a·b)`. The strict
inequality matters. For example, `1/2` and `2/3` are exactly `1/6` apart.

For target denominators a,b, take D = 2ab + 1. If both
reduced fractions are within 1/D of [one common value](PrimeDivisibility/RationalCommonApproximation.lean),
they coincide because 2/D < 1/(ab). The approximants can
use different codes and have unrestricted denominators.

To compare |x/z| and |y/z| for nonzero rationals in a generated
model, check vₚ(x) ≤ vₚ(y) at the [prime divisors of |num x| · den y](PrimeDivisibility/AbsolutePrimeSupport.lean).
Dividing by z shifts both valuations by the same amount.

The [scaled version](PrimeDivisibility/GaussianScaledProximity.lean)
uses a positive integer `J` coprime to a prime `p`. If `J·z` is within
`1/D` of an integer `k`, then `k/J` is within `1/D` of `z`. Its reduced
denominator is at most `J` and is prime to `p`, so the fraction is
integral at `p`.

The same file proves `recover_of_gap` for an observation `z` within
`M/D` of a reduced rational `x` of denominator `a`. If `z` lies within
`1/D` of an integer and `(M+1)·a < D`, rounding `z` recovers `x` exactly.
Indeed, the rounded value is within `(M+1)/D` of `x`, so the separation
bound with `b = 1` applies.

[Zero padding](FiniteSums/RationalIdentities/RationalZeroPadding.lean)
preserves the code of a rational sum. Use `RationalSumZero.drop_tail`
when the last terms vanish, or `drop_prefix` when the first terms
vanish and the remaining terms agree with a sum starting at zero.

For a product with [two constant blocks](FiniteProducts/FactorOperations/RationalTwoBlockProduct.lean),
`RationalTwoBlockProduct.split` gives the exact rational code of
`a^r · b^(N-r)` for any cut `r ≤ N`. Neither factor needs to be nonzero.
The [mixed Hadamard bound](../LinearAlgebra/Gram/RowGramMixedHadamard.lean)
uses this formula for the product of its column bounds.

[Weighted squared norms](Norms/GaussianBounds/GaussianWeightedNormVariation.lean)
admit [distance estimates](Norms/GaussianBounds/GaussianWeightedNormDistance.lean)
when both the input and its weight change. The [reflection estimate](Norms/GaussianBounds/GaussianReflectedNorm.lean)
covers weights whose product is `1/P`, with separate errors in the
reflected sample and in the squared norm of the multiplier.

[Order on the real axis](Distances/GaussianAxisOrder.lean) relates distance to
two scalar inequalities. For a [weighted squared norm](Norms/GaussianBounds/GaussianWeightedNormRoots.lean),
an error of at most `1/H²` gives a [bound of `2/H` on the lower square-root samples](Norms/GaussianBounds/GaussianWeightedRootDistance.lean).

[Radius bounds](OrderBounds/GaussianPositiveRadiusBound.lean) and
[real magnitudes](Complex/GaussianRealMagnitude.lean) connect order to
absolute error. A [two-sided estimate](FiniteSums/WeightedSums/WindowLogSlack.lean)
can be [summed with nonnegative weights](FiniteSums/WeightedSums/KernelNodesWeighted.lean)
or [adjusted when a factor changes](FiniteSums/WeightedSums/NodeArgumentsSlack.lean).

[Bound the product of two Gaussian ℓ¹ norms](Complex/GaussianL1Product.lean)
with `GaussianL1.factors_le`. Use
`norm1_le_add_diff` and
`norm1_le_add_diff_right` to compare
both norms with one difference term.

[Compare a scaled sample with a product](Complex/GaussianL1Defect.lean)
using `GaussianL1.scaled_product` and
`GaussianL1.scaled_factors`. Both
accept a bound on twice the ℓ¹ norm
of Q c − a b.

Use [`ipra_gauss_ring`](Complex/GaussianRingTactic.lean) for polynomial
identities between Gaussian integers, individual coordinates and squared
norms. For example, `ipra_gauss_ring [imaginaryCode]` unfolds the code
for the imaginary unit before comparing coordinates. For canonical
Gaussian rationals, [`ipra_gauss_eq`](Complex/GaussianFieldTactics.lean)
also checks representations and denominators.

Given `a * u = 1`, [`qmul_cancel_of_inverse`](Norms/GaussianBounds/GaussianRationalInvertibleNorm.lean)
derives `x = y` from `a * x = a * y` when `x` and `y` are canonical.
Only those two codes need to be canonical. For a positive natural
denominator `d`, [`qmul_unit_fraction`](Scaling/GaussianRationalNaturalScale.lean)
supplies this inverse identity for `d` and `1/d`.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Complex/` | 33 | [Cancel nonzero factors in Gaussian rational products](Complex/GaussianProductCancellation.lean). [Compare Gaussian rationals by real differences](Complex/GaussianPositiveDifferences.lean), [read off numerator inequalities](Complex/GaussianRealComparison.lean), and [cancel positive factors](Complex/GaussianPositiveCancellation.lean). Right-half-plane arguments, circle parametrizations and [Gaussian integer operations](Complex/GaussianIntegerOperations.lean). [Recover Cartesian coordinates](Complex/GaussianRationalCartesian.lean) and [bound the conjugation error](Complex/GaussianQuadraticResidual.lean) via the quadratic residual. |
| `Covers/` | 11 | φ-covers, finite span covers, and subspace searches. |
| `Directions/` | 7 | Unit/rational direction selections. |
| `Distances/` | 21 | Scalar and Gaussian rational metrics, sup distances, [fraction bounds by cross multiplication](Distances/GaussianFractionDistance.lean), and [inverse estimates from a lower slope](Distances/GaussianRationalLowerSlopeDistance.lean). |
| `Embeddings/` | 35 | [Add and scale nonnegative fractions](Embeddings/GaussianNaturalFraction.lean) and [identify points fixed by conjugation](Embeddings/GaussianRealPoints.lean). [Relate natural scaling to multiplication of Gaussian rationals](Embeddings/GaussianNaturalMultiples.lean). [Embed natural sums and products](Embeddings/GaussianNatural.lean). [Recover absolute value from the Gaussian one-norm](Embeddings/RationalAbsoluteEmbedding.lean). Natural/integer/rational/Gaussian embeddings and [reading integers from Gaussian scalars](Embeddings/GaussianIntegerReading.lean). [Recover a rational code from a scaled Gaussian identity](Embeddings/GaussianScaledReading.lean), [recover a natural point](Scaling/GaussianRationalNaturalPoint.lean), [read a scaled product](Embeddings/GaussianScaledProduct.lean), [combine scaled factors](FiniteSums/RationalIdentities/RationalScaledFactors.lean) and [sum centered products](FiniteSums/WeightedSums/GaussianCenteredProduct.lean). |
| `Fibers/` | 4 | Completed-fiber right inverses and fiber arithmetic. |
| `FiniteProducts/` | 51 | [Compute constant products as powers](FiniteProducts/GaussianConstantProduct.lean). [Transfer a lower bound through a finite Euler correction](FiniteProducts/Estimates/GaussianEulerFactorMargin.lean). [Multiply nonzero real Gaussian factors](FiniteProducts/GaussianRealProducts.lean). [Take a product of quotients](FiniteProducts/FactorOperations/RationalQuotientProduct.lean). Factor operations, polynomial factors, [products with common scalar powers](FiniteProducts/FactorOperations/RationalScaledProducts.lean), [cleared identities](FiniteProducts/FactorOperations/RationalClearedProducts.lean), [nonvanishing](FiniteProducts/FactorOperations/RationalProductNonzero.lean), [consecutive rational blocks](FiniteProducts/FactorOperations/RationalProductBlocks.lean) and product estimates. |
| `FiniteSums/` | 229 | [Cancel finite sums by shifts](FiniteSums/Cancellation/GaussianShiftCancellation.lean), [bound parallel phases](FiniteSums/Cancellation/GaussianParallelPhases.lean) and [control a weighted average](FiniteSums/WeightedSums/GaussianKernelAverageError.lean). [Sum natural numbers as Gaussian rationals](FiniteSums/GaussianRationalNaturalSum.lean). [Test rational kernel covariance one coefficient at a time](FiniteSums/Reindexing/RationalKernelCovariance.lean). [Split a weighted Gaussian product over paired data](FiniteSums/GaussianProductRule.lean). [Find a column supporting a nonzero weighted sum](FiniteSums/Reindexing/RationalKernelSupport.lean). [Read rational sums and kernel rows at a model point](FiniteSums/Reindexing/RationalKernelModels.lean). [Read a constant row sum](FiniteSums/Reindexing/RationalConstantRows.lean). [Recover cancellation from a scalar sum of correlations](FiniteSums/Reindexing/RationalSampledOrbit.lean). [Permute a sum by a word permutation](FiniteSums/Reindexing/RationalWordPermutation.lean). [Transfer cancellation from sampled signed weights](FiniteSums/RationalIdentities/RationalSignedSample.lean). [Reindex the signed and natural parts](FiniteSums/Reindexing/RationalPermutationParts.lean), [interleaving the coordinates of a rectangular list](FiniteSums/Reindexing/RationalInterleave.lean), [uniform sum bounds](FiniteSums/RationalIdentities/RationalUniformTermBound.lean), [single-term rational sums](FiniteSums/RationalIdentities/SingleTerm.lean), [single-term Gaussian sums](FiniteSums/GaussianRationalSingleTerm.lean), [vector scaling](FiniteSums/WeightedSums/RationalVectorScaling.lean), [rational permutations](FiniteSums/Reindexing/RationalPermutationSum.lean), [Cartesian products of permutations](FiniteSums/Reindexing/RationalCartesianPermutation.lean), [sums of products on a grid](FiniteSums/Reindexing/RationalCartesianSums.lean), [permutations from inverse embeddings](FiniteSums/Reindexing/RationalRetraction.lean), [nonnegative sums along embeddings](FiniteSums/Reindexing/RationalEmbeddedSum.lean), [reindexing by value](FiniteSums/Reindexing/RationalReindexValues.lean), [copies of a permutation](FiniteSums/Reindexing/RationalBlockPermutation.lean), [relative positions in blocks](FiniteSums/Reindexing/RationalBlockDifference.lean), [permutations on one fiber](FiniteSums/Reindexing/RationalFiberPermutation.lean) and sums with [equivalent representatives](FiniteSums/Reindexing/RationalReindexedValues.lean), [invariant pairings](FiniteSums/Reindexing/RationalInvariantPairing.lean), [separate the index parameter](FiniteSums/Reindexing/GaussianSummandLift.lean), [select slots](FiniteSums/Reindexing/SpreadSplitSlots.lean) and [restrict the sum to those slots](FiniteSums/Reindexing/SpreadSplitRestriction.lean), [orbit sums](FiniteSums/Reindexing/RationalOrbitPairing.lean) and [means](FiniteSums/Reindexing/RationalMeanPairing.lean), [mean square by correlations](FiniteSums/Reindexing/RationalMeanCorrelation.lean), [scaling correlations](FiniteSums/Reindexing/RationalCorrelationScale.lean), [embedding rational correlations](FiniteSums/Reindexing/RationalEmbeddedCorrelation.lean), [squares of signed samples](FiniteSums/RationalIdentities/RationalSignedSquares.lean), [signed quotients](FiniteSums/RationalIdentities/RationalSignedQuotient.lean), [common scaling](FiniteSums/RationalIdentities/RationalSignedScale.lean), [signed Cauchy–Schwarz](FiniteSums/RationalIdentities/RationalSignedPairing.lean), [paired budgets](FiniteSums/RationalIdentities/RationalDotBound.lean), [cleared averages](FiniteSums/RationalIdentities/RationalClearedAverage.lean), [two cleared contributions](FiniteSums/RationalIdentities/RationalClearedPair.lean) and [natural weights](FiniteSums/RationalIdentities/RationalNaturalWeights.lean), Gaussian reindexing/Fubini, weighted sums, [signed sums](FiniteSums/RationalSignedSize.lean) [absolute bounds](FiniteSums/RationalSignedBound.lean) and [clipped signed samples](FiniteSums/RationalPhaseClamp.lean). [Use summation by parts](FiniteSums/WeightedSums/GaussianAbelBounds.lean) with [linear weights](FiniteSums/WeightedSums/GaussianAbelLinearBound.lean). [Restrict lattice sums to a square](FiniteSums/Reindexing/GaussianLatticeMask.lean). |
| `GoldenRatio/` | 9 | Rational approximations to the golden ratio. |
| `Grids/` | 16 | Finite rational grids and cube minimization. |
| `Intervals/` | 7 | Interval arithmetic and enclosures. |
| `Norms/` | 56 | [Compute the valuation of a squared Gaussian norm](Norms/GaussianBounds/GaussianRationalPrimeNorm.lean) from its cleared numerator and denominator. Polynomial norms, Gaussian-rational norm bounds and [squared norms of real parts](Norms/GaussianBounds/GaussianRealEnergy.lean). |
| `OrderBounds/` | 96 | [Compare signed fractions by cross multiplication](OrderBounds/RationalNormalizedOrder.lean). [Compare consecutive slopes at a common scale](OrderBounds/RationalSecantBounds.lean). [Compare, subtract and bound nonnegative fractions](OrderBounds/GaussianRadiusBounds.lean). [Compare Gaussian bounds in a model](OrderBounds/GaussianModelBounds.lean). [Bound real fractions and compute their reciprocals](OrderBounds/GaussianRadiusLowerBounds.lean). [Compute an upper radius for a squared bound](OrderBounds/RationalSquareCover.lean). [Test upper and lower bounds on embedded rationals](OrderBounds/RationalEmbeddedMagnitude.lean). [Eliminating a rational between natural bounds](OrderBounds/RationalEnergyComparison.lean), [averaging with additive error](OrderBounds/RationalAverageAllowance.lean), [multiplying relative bounds](OrderBounds/RationalProductRatios.lean), [weakening an absolute factor in a rational cap](OrderBounds/RationalAbsoluteCap.lean), [dividing a cap by a positive scalar](OrderBounds/RationalAbsoluteRatio.lean), [raising a scalar cap to a power](OrderBounds/RationalPowerCap.lean), [passing a cap through divisibility](OrderBounds/RationalCapProduct.lean), [rescaling by a density](OrderBounds/RationalScaledCorrelation.lean), [bounding the loss from a smaller support](OrderBounds/RationalRestrictedDensity.lean), [combining three moment estimates](OrderBounds/RationalMomentBudgets.lean), [absorbing one eighth of the unknown norm](OrderBounds/RationalAverageAbsorption.lean), [changing the natural scale](OrderBounds/RationalNormTransfer.lean), [rational margins above one](OrderBounds/RationalQueryGap.lean), [complementary trace bounds](OrderBounds/RationalTraceBounds.lean), [lower](OrderBounds/RationalScaledLower.lean) and [upper](OrderBounds/RationalScaledUpper.lean) scale relaxation, [paired squares](OrderBounds/RationalPairedSquares.lean), [three signed errors](OrderBounds/RationalThreeErrors.lean), slack removal, Gaussian term/division budgets and [bounds on the signed parts of an integer](OrderBounds/GaussianIntegerParts.lean) and [rational upper bounds from Gaussian sizes](OrderBounds/SpreadBasisShortScalar.lean). |
| `Powers/` | 38 | [Bound the first-order error for reciprocal powers](Powers/AnchorBoundaryWeight.lean). [Evaluate products of equal powers](Powers/RationalEqualPowers.lean). [Factorial interval bounds](Powers/PochhammerBounds.lean). Pochhammer symbols, power sums, Gaussian powers, and rational power tails. |
| `PrimeDivisibility/` | 111 | [Control the precision of fractions with a common denominator](PrimeDivisibility/FractionPrecision.lean). [Track prime valuations of real Gaussian products](PrimeDivisibility/GaussianRealValuation.lean). [Combine entrywise rational congruences below a term bound](PrimeDivisibility/AgreementModels.lean). [Lift entrywise Gaussian congruence to internal sums and products](PrimeDivisibility/GaussianAgreementModels.lean). [Prove local integrality of Gaussian integers](PrimeDivisibility/GaussianInteger.lean). [Transfer natural congruences to Gaussian products](PrimeDivisibility/GaussianNaturalAgreement.lean). [Construct a rational with prescribed local valuations](PrimeDivisibility/RationalFinitePrescribed.lean). [Retain the prime factors below a cutoff](PrimeDivisibility/RationalFinitePart.lean). [Sum unequal valuation allowances](PrimeDivisibility/ProductWeightedBound.lean). [Sum a fractional bound and round once](PrimeDivisibility/ProductUpperBound.lean). [Bound a factored pairing](PrimeDivisibility/FactoredTest.lean). [Add valuations of products](PrimeDivisibility/ProductValues.lean) and [ratios](PrimeDivisibility/ProductRatios.lean), [combine their signed valuations](PrimeDivisibility/WeightedRatios.lean), [cancel local units](PrimeDivisibility/UnitRatios.lean), [price a power times a unit](PrimeDivisibility/PoweredUnitRatios.lean), [signed exponents](PrimeDivisibility/SignedPowers.lean), [cancel proportional squared norms](PrimeDivisibility/NormPowerRatios.lean), [recover nonvanishing of the factors](PrimeDivisibility/WeightedProductRatio.lean), [bound ratios by scaled evaluations](PrimeDivisibility/EvaluationRatios.lean), [use either of two residue orders](PrimeDivisibility/PairedOrders.lean), [raise signed ratios of prime powers](PrimeDivisibility/RatioPowers.lean), [realize signed valuation columns](PrimeDivisibility/ValuationColumn.lean), [take valuations of nonzero powers](PrimeDivisibility/NonzeroPower.lean), [clear a valuation](PrimeDivisibility/RationalValueClearing.lean), [bound the tail using a factorial](PrimeDivisibility/RationalFactorialTail.lean), [sum cleared norm products](PrimeDivisibility/ClearedNormProducts.lean), [allow integral products](PrimeDivisibility/ClearedIntegralProducts.lean), [compute cleared valuations by division](PrimeDivisibility/ClearedSlotReadings.lean), [bound the support of a ratio](PrimeDivisibility/RationalRatioSupport.lean), [bound the support of a product](PrimeDivisibility/IntegralTail.lean), [control a product of local twist factors](PrimeDivisibility/RationalTwistFactor.lean), [expand the inverse powers](PrimeDivisibility/RationalTwistExpansion.lean), [select a minimum pair](PrimeDivisibility/PairMinimum.lean), [pair by a permutation](PrimeDivisibility/PermutedPair.lean). [Choose a term of small valuation](PrimeDivisibility/SumWitness.lean), [compensate a proportional ratio](PrimeDivisibility/ProportionalRatios.lean), [remove initial metric factors](PrimeDivisibility/ScaledRatios.lean), [valuations under rescaling](PrimeDivisibility/RationalScaleValuation.lean), [prescribed signed valuations](PrimeDivisibility/PrescribedValuations.lean), [unit multipliers](PrimeDivisibility/PrescribedUnits.lean), [least exponents for two prices](PrimeDivisibility/PairedValuations.lean), [absolute comparison by valuations](PrimeDivisibility/AbsoluteComparison.lean), [minimal joint multipliers](PrimeDivisibility/PairedMinimum.lean), [reserve after adjustment](PrimeDivisibility/PairedReserve.lean), [denominators with bounded costs](PrimeDivisibility/AllowanceDenominator.lean), [denominator exponents](PrimeDivisibility/DenominatorExponent.lean), prime powers in [rational](PrimeDivisibility/Scalar.lean) and [Gaussian rational](PrimeDivisibility/Gaussian.lean) arithmetic, [agreement](PrimeDivisibility/Agreement.lean) of rational codes, [integer representatives](PrimeDivisibility/IntegerAgreement.lean), [negation](PrimeDivisibility/NegativeAgreement.lean), [division by units](PrimeDivisibility/UnitDivisionAgreement.lean), [Gaussian congruence](PrimeDivisibility/GaussianAgreement.lean), [finite sums and products](PrimeDivisibility/GaussianAgreementSums.lean), [real-axis embedding](PrimeDivisibility/GaussianAgreementEmbedding.lean), [scaled fractions](PrimeDivisibility/ScaledNaturalFraction.lean), [denominator loss](PrimeDivisibility/DenominatorLoss.lean), [scaled natural sums](PrimeDivisibility/ScaledNaturalSums.lean), [integrality after reduction](PrimeDivisibility/IntegralReduction.lean), [signed valuations from modular scalar residues](PrimeDivisibility/ScalarResidueValuation.lean), and [residue equations and scale descent](PrimeDivisibility/ResidueEquation.lean). |
| `Representations/` | 29 | Canonical rational/Gaussian encodings, [polynomial identities on integer codes](Representations/NaturalCodeTactic.lean) and [nonzero rational factors](Representations/RationalPrimeFactors.lean), with [fraction products](Representations/RationalSplitFractions.lean), [absolute values](Representations/RationalAbsoluteProduct.lean), [positive covers](Representations/RationalPositiveCover.lean), [their values at zero and one](Representations/RationalCoverUnits.lean), [cancellation](Representations/RationalJacobiScalar.lean) [separation modulo integers](Representations/RationalCharacterTest.lean) and [scaling to a prescribed difference](Representations/RationalCharacterDichotomy.lean). |
| `Scaling/` | 4 | Dyadic and rational scaling lemmas. |
| `Spans/` | 43 | Row-span pivoting, membership, minors, rank, and annihilators. |
| `StandardModel/` | 9 | Interpret [normalized pairs and squared Gaussian comparisons](StandardModel/StandardGaussianNormSquare.lean) on the natural numbers and [encode signed tables](StandardModel/StandardGaussianSignedTable.lean). [Gaussian Taylor rows](StandardModel/GaussianTaylorRows.lean) connect the stored coefficients to polynomial evaluation. |
| `Translations/` | 4 | Translation invariance and shift lemmas. |

[Preserve strict inequalities under normalization](OrderBounds/RationalStrictFractions.lean). [Test the radius of a rational scalar by clearing its denominator](OrderBounds/RationalEmbeddedRadius.lean). [Use the positive cover as a radius](OrderBounds/RationalCoveredRadius.lean). [Bound a nonzero Gaussian rational below by the reciprocal denominator](OrderBounds/GaussianRationalNonzeroLower.lean). [Squared magnitude bounds](OrderBounds/RationalSquaredBounds.lean) give a
[weighted sum estimate](FiniteSums/RationalIdentities/RationalWeightedMagnitude.lean) for signed terms.
[Scaled term bounds](FiniteSums/RationalIdentities/RationalScaledTermBound.lean)
and [positive parts](FiniteSums/RationalIdentities/RationalPositivePartBound.lean)
allow a [bound by output fibers](FiniteSums/RationalIdentities/RationalFiberOutput.lean)
after clearing denominators.
[A double sum](FiniteSums/RationalIdentities/RationalDoubleFiber.lean) needs
only one family of weights with two labels.
[A single supported term](FiniteSums/RationalIdentities/RationalSingleRaw.lean)
can be evaluated up to rational equality for arbitrary codes.
At a model point, [evaluate a sum with only one possible nonzero value](FiniteSums/RationalIdentities/RationalSingleValue.lean)
even when omitted terms have different codes for zero.

If each row of a table of counts has a rational weight,
[multiply each row total by its weight](FiniteSums/Reindexing/RationalNaturalIncidence.lean) and add.
The result is the same as adding the weighted counts by column.

[Grouping by a bounded label](FiniteSums/Reindexing/RationalFiberSum.lean) preserves the sum of signed rational weights.

To [compare two masked totals](FiniteSums/Reindexing/RationalCommonFibers.lean), label both lists in a common
finite range. For each retained input on either side, check that
both masks keep the entire fiber of its label and the unmasked
sums agree there. The lists can have different lengths.

For masks that agree across the lists at equal labels,
[one retained input and a matching partner suffice to prove full retention](FiniteSums/Reindexing/RationalMatchedFibers.lean).
Compare each input in the first fiber with the partner and each
input in the second fiber with the retained input. Equality of
the unmasked sums remains a separate hypothesis.

For a permutation f of the indices, suppose t(f(i)) = a exactly
when t(i) = b. Then [sum over the fiber of b with weights W(f(i))](FiniteSums/Reindexing/RationalFiberTranslation.lean)
to obtain the original total at a. The weights need no sign
or normalization assumptions.

Given N weights with natural number tags, [sum the groups with tags below K](FiniteSums/Reindexing/RationalTruncatedGrouping.lean).
This gives the same total as replacing weights with tags at
least K by zero. The individual terms may be recoded.

If each tag u(i) is determined by a class c(i) below K,
[group signed weights in two stages](FiniteSums/Reindexing/RationalGroupingRefinement.lean). For u(i) = t(c(i)),
the sum at label j equals the sum of class totals over
classes c with t(c) = j. The final labels may be unbounded.

Two programs that agree on the tag and weight code at every
input [give identical sums at every label](FiniteSums/Reindexing/RationalGroupingCongruence.lean).
If each weight has the scalar zero code, so does every sum.

[A left inverse on a finite fiber](FiniteSums/Reindexing/RationalFiberInverse.lean) is also a right inverse there.
[Compose two permutations](FiniteSums/Reindexing/RationalMovedPermutation.lean)
with `permutes_moved`. The inverse applies the two inverse maps in reverse order.
[Cyclic shifts](FiniteSums/Reindexing/RationalCyclicPrograms.lean) accept displacements larger than the period.
For a nonzero rational sum,
[`witness_of_nonzero`](FiniteSums/RationalIdentities/RationalNonzeroSummand.lean)
computes a nonzero summand and proves its index is in range. For a
prime `p`, [`witness_of_sum`](PrimeDivisibility/SumWitness.lean) uses
this index to find a term with valuation at most that of the sum.
[A scaled square comparison](FiniteSums/RationalIdentities/RationalScaledPairSquare.lean)
clears two independent denominators in the pairing estimate.

[Compare proportional products](ProportionalProducts.lean) while retaining a common multiplier.

If a Gaussian rational polynomial with a coefficient buffer of length
`N+1` vanishes on `grid N`, [`exponent_zero`](Grids/GaussianRationalGridExponentZero.lean)
identifies a canonical coefficient at any exponent with `qzero`.
It handles both descending buffer order and exponents above `N`.

[Reindex a rational sum](FiniteSums/Reindexing/RationalAffinePermutation.lean)
by `j ↦ (c+vj) mod N` for any offset `c`, `N ≥ 2` and `gcd(v,N) = 1`.

[Cancellation at a nonzero fixed point](Embeddings/RationalFixedPoint.lean)
forces the multiplier to represent one. For a natural multiplier at least
two, every fixed point equals the normalized zero code.

[Four-parameter signed sums](FiniteSums/RationalIdentities/RationalSignedParameterSum.lean)
can be encoded as rational sums term by term or after summation.

[Exchange weighted rows and columns](FiniteSums/Reindexing/RationalWeightedFubini.lean)
with a common scalar on the row sums and independent parameters
for the entries and weights.

[Sum pointwise linear identities](FiniteSums/RationalIdentities/RationalSumLinearIdentities.lean) of the form
`A+cB = F`, `A+cB = kE` or `A+cB = D+kE` over a common range.

[Multiply an encoded signed identity by a rational weight](Embeddings/RationalSignedWeights.lean)
while preserving each displayed summand.

[Select one rational term by its equality indicator](FiniteSums/RationalIdentities/RationalIndicatorWeight.lean).
Only that term must be in normal form.

[Cancel zero terms in a rational identity](Embeddings/RationalLinearCancellation.lean) to recover a
well-formed term from its double or from a product by a nonzero scalar.

[Exchange two weighted row sums](FiniteSums/Reindexing/RationalWeightedExchange.lean) by matching individual
weighted entries at transposed indices. The two row lengths may differ.

[Rational binomial weights](FiniteSums/RationalIdentities/RationalBinomialWeights.lean) satisfy Pascal’s rule
and allow the order of two disjoint choices to be exchanged even
when the requested sizes exceed the row index in total.

[The rational binomial transform](FiniteSums/RationalIdentities/RationalBinomialTransform.lean) is unchanged by
reversing the input through degree `m` or extending the sum beyond `m`.

[Exchange two nested transforms](FiniteSums/RationalIdentities/RationalBinomialSquare.lean) by transposing their
table. Weights vanish off the triangle `i+j ≤ m`.

[Pascal’s rule for transforms](FiniteSums/RationalIdentities/RationalBinomialPascal.lean) reduces degree `m+1`
to degree `m` by adding adjacent terms.

[Distribute the transform over sums and scalar multiples](FiniteSums/RationalIdentities/RationalBinomialLinearity.lean).
With a zero prefix, the transform recodes the final term.

[Pass an endpoint correction through the transform](FiniteSums/RationalIdentities/RationalBinomialEndpoint.lean).
Only equality of the earlier terms and the correction at index `m`
are required.

[Cancel the same rational addend](RationalAddCancellation.lean) on both sides of
an equality. For arbitrary inputs this recovers their normal forms.

[Clear a positive natural denominator](Embeddings/RationalNaturalCancellation.lean) to recover
the integer numerator. A common positive natural multiplier
cancels between well-formed rational codes.

[Bound a mixed term by a weighted square](OrderBounds/RationalWeightedDominance.lean). The
hypotheses `y² ≤ x²` and `−M ≤ L ≤ M` suffice for `x²M + xyL ≥ 0`.

[Bound two weighted indicators](OrderBounds/RationalTwoPointBound.lean) by a square and a
mixed product. Exact values at the selected indices and weak
bounds elsewhere suffice.

[Sum a two-point lower bound](FiniteSums/RationalIdentities/RationalTwoPointSum.lean) to obtain
`4rA ≤ r∑m + x∑g`, retaining both weighted sums.

[Detect a zero rational code](OrderBounds/RationalSquareCancellation.lean) from a strict comparison
that reverses after scaling by its square, assuming the code is
well formed.

[Prove positivity of a remainder](OrderBounds/RationalPositiveRemainder.lean) from
`rC ≤ rM + Z`, `r > 0` and `C > M` for signed rational values.

[Bound a binomial transform by its endpoints](FiniteSums/RationalIdentities/RationalBinomialEndpoints.lean)
at any positive degree. The endpoint values can have either
sign if all interior values are nonnegative.

[Infer positivity after scaling](OrderBounds/RationalFourPositive.lean) from a sum of two
positive rationals, allowing unnormalized input codes.

[Propagate a ratio bound across one log-convex triple](OrderBounds/RationalLogConvexStep.lean)
using only cross products, even for a signed numerator.

[Compare adjacent ratios to the initial ratio](OrderBounds/RationalLogConvexSequence.lean)
by bounded induction on a log-convex sequence with two positive
initial values. The comparison uses no division.

[Rescale a nonnegative rational](Representations/RationalCommonScale.lean) to any multiple of
its denominator and compare products at a common positive scale.

[Choose a positive scale for a fixed list of rational terms](Representations/RationalListScale.lean).
The list is external and the scale is an iPRA term. Every positive
entry has a positive numerator at that scale.

[Scale the list denominator by an extra factor](Representations/RationalScaledNumerators.lean).
A positive numerator implies a positive value, and the reverse
implication holds when the denominator is positive.

[Compare a scaled product with one fraction](Representations/RationalScaledGap.lean) using
numerators at denominators `(NE)²` and `NE`.

[Deduce two-sided bounds](OrderBounds/RationalTwoSidedBound.lean) from a nonnegative sum
and difference or from equality with either endpoint.

[Bound a signed rational expression at two indices](OrderBounds/RationalSignedCharge.lean)
using equality of the products there. Both individual signs may change.

## Residue precision and clearing denominators

[Read divisibility from a scaled Gaussian embedding](PrimeDivisibility/ScaledNumerator.lean).
If x represents r times an integer y, the absolute numerator of x
equals r times the absolute numerator of y times the denominator of x.
This also applies to unreduced x.

Choose `δ` so that `p^δ y` is integral at the prime `p`.
[Detect integrality from a power congruence](PrimeDivisibility/PowerReadback.lean).
For reduced `a/b` and `r < min(k,D)`, the equality
`p^r a^D ≡ b^D z mod p^k` forces `p ∤ b`.

For a reduced rational x, [recover p-integrality from a positive power](PrimeDivisibility/IntegralPowerRoot.lean)
by cancelling its exponent in the valuation inequality.

[Scale a rational sample](PrimeDivisibility/ScaledAgreement.lean)
by dividing a natural representative by `p^(2d)t` with `t ≥ 1`.
[Sample a weighted trace](PrimeDivisibility/MonicTraceSamples.lean)
at all word indices with common multipliers. The cleared agreement
holds for those samples. To [transfer a valuation bound](PrimeDivisibility/ValuationTransfer.lean)
of `a−b` to another rational, compare their multiples by `p^b`
modulo `p^a` and prove the bound for the sample.

For prime p, [combine valuation bounds on two successive differences](PrimeDivisibility/RationalResidueTriangle.lean).
A lower bound k for x − y and y − z also holds for x − z, even
for negative k. Equal residues of p-integral x and y modulo pˢ
give the lower bound s for the valuation of x − y.

For p-integral x and y and 1 ≤ j ≤ r, [cancel j from a congruence](PrimeDivisibility/RationalNaturalAgreementLoss.lean)
by allowing r extra digits. If jx ≡ jy modulo p^(k + r), then
x ≡ y modulo pᵏ even when p divides j.

[Transfer a valuation bound after rescaling](PrimeDivisibility/RationalRestoredValuation.lean).
Given `X C^e = Y` with nonzero `Y,C`, account for the common
scale in the valuation of `X^P`. Extra multipliers of
nonnegative valuation preserve the lower bound.

[Evaluate a power of repeated paired orders](PrimeDivisibility/RationalOrderMultipliers.lean).
The rational code of the natural power is integral at every
prime. When both parameters are at least two it is also nonzero.

[Convert a Gaussian residue to rational agreement](PrimeDivisibility/GaussianResidueAgreement.lean).
Use `agrees_of_holds` for modulus
p^k and `agrees_one_of_holds`
for the prime modulus p.

[Prescribe least valuations from signed ceilings](PrimeDivisibility/PrescribedMinimum.lean).
For positive scales, `prescribed_fits` verifies
the inequality for the prescribed rational paired with one.
Use `prescribed_minimal` for comparison with an arbitrary
signed exponent satisfying that inequality.

[Read the residue](PrimeDivisibility/ScalarResidueValuation.lean)
at an independent precision `k`. Exact order `r < k` gives
`vₚ(y) = r−δ`. A zero residue certifies the lower bound `s` for
any nonzero `y` when `s+δ ≤ k`.

The theorem [`prescribed_divisor`](PrimeDivisibility/RationalPrescribedDivisor.lean) allows division of a prescribed product by a positive integer supported above the cutoff, subject to the prescribed orders there.

The estimate [`twice_norm_sum`](Norms/GaussianBounds/GaussianUniformSumNorm.lean) bounds twice the squared modulus of a sum by the common bound for each term times the square of the term count.

The theorem [`twice_mean_bound`](Norms/GaussianBounds/GaussianUniformMeanNorm.lean) preserves a common squared norm bound under a nonempty finite mean of Gaussian rationals. The mean is specified after clearing the term count.

The inequality [`half_norm`](Norms/GaussianBounds/GaussianRelativeContraction.lean) halves the squared norm when twice the square of the numerator of a relative bound is at most the square of the denominator.

The theorem [`sum_relative`](Norms/GaussianBounds/GaussianRelativeSum.lean) sums complex values bounded relative to the same base point. Both the base point and the common scale may vanish.

The estimate [`slice_bound`](Norms/GaussianBounds/GaussianWeightedSlice.lean) gives a squared contraction when translated values have magnitude at most twice the reference magnitude and the other factors have total bound at most one quarter.

The theorem [`twice_of_slices`](Norms/GaussianBounds/GaussianRelativeAverages.lean) converts pointwise product estimates for a list of finite sums to the bound needed for averaging.

The bound [`relative_of_absolute`](Norms/GaussianBounds/GaussianAbsoluteToRelative.lean) converts an absolute error at the tolerance scale into a relative error for any reference at least as large as the tolerance.

The theorem [`approximate_mean`](Norms/GaussianBounds/GaussianRelativeMean.lean) combines a common relative bound for the summands with the error in the sum after clearing the sample count.

The result [`comparison_sum`](Norms/GaussianBounds/GaussianWeightedDifference.lean) bounds the change in a weighted sum when both sets of weights approximate a common reference.

The estimate [`room_of_cube`](Norms/GaussianBounds/GaussianContractionScale.lean) shows that subtracting two from any denominator at least the cube of a base of six or more leaves at least 32 times that base. Multiplication by a common scale preserves the inequality.

The estimate [`comparison_contraction`](Norms/GaussianBounds/GaussianApproximateComparison.lean) allows two independently bounded errors in the sum identities, with pointwise control of the difference between their summands.

The bound [`kernel_differences`](Norms/GaussianBounds/GaussianKernelComparison.lean) transfers estimates on two kernels and a reference to the differences of their inner sums at each outer sample.

The theorem [`kernel_contraction`](Norms/GaussianBounds/GaussianKernelContraction.lean) uses the total weight allowance to control both the change in the inner sum and the errors in the two outer sums.

A common denominator and individual integral weights give a bound [`weighted_total`](Norms/GaussianBounds/GaussianWeightedTotal.lean) on the magnitude of a sum in terms of the total weight.

The estimate [`twice_of_nearby`](Norms/GaussianBounds/GaussianRelativeSample.lean) obtains a relative factor of two by allowing half the reference magnitude for sampling error. The nearby value can have up to twice the squared reference magnitude.

The bound [`count_distance`](Norms/GaussianBounds/GaussianCountedDistance.lean) multiplies a distance tolerance by the number of samples when clearing a mean.

The identity [`kernelSum_fixed`](Norms/GaussianBounds/GaussianFixedKernelSum.lean) writes a sum against a fixed kernel as a weighted sum of rotation totals.

The estimate [`weighted_errors`](Norms/GaussianBounds/GaussianWeightedError.lean) bounds the error in a weighted sum by the common tolerance times the sum of the weight bounds.

The theorem [`fixed_error`](Norms/GaussianBounds/GaussianFixedKernelError.lean) adds the error in the central values to the error from replacing rotation sums by their centers.

The estimate [`reproducing_error`](Norms/GaussianBounds/GaussianReproducingSum.lean) reduces reconstruction of a common factor to a scalar sum close to one.

The identity [`normalize_sum`](Norms/GaussianBounds/GaussianNormalizedWeights.lean) divides the weights by the computed nonzero scalar sum to recover one exactly. The resulting reconstruction has arbitrarily small error.

The estimate [`bounded_of_coordinates`](Norms/GaussianBounds/GaussianCoordinateSumBound.lean) bounds a complex value by adding the radii of its two rational coordinates with the same denominator.

The theorem [`mean_distance`](Norms/GaussianBounds/GaussianCountedMeanDistance.lean) divides a total error by the positive sample count and recovers the original error per sample.

The estimates [`midpoint_left`](Norms/GaussianBounds/GaussianMidpointDistance.lean) and `midpoint_right` give a common comparison point at half the allowed distance between two Gaussian rational weights.

The equalities [`conjugate_norm`](Norms/GaussianBounds/GaussianConjugateIsometry.lean) and `unit_reflection_norm` preserve squared magnitude under conjugation and unit multiplication. The corresponding distance estimate retains its precision.

The identity [`reflect_kernel`](Norms/GaussianBounds/GaussianReflectedKernelSum.lean) conjugates a double sum by transferring the multiplier from each sample to its weight.

The estimate [`window_mean_distance`](FiniteSums/Reindexing/GaussianWindowShift.lean) controls the change in a finite average under translation by comparing just the endpoint pairs.

The theorem [`turn_distance`](FiniteSums/Reindexing/GaussianWindowDyadicOrbit.lean) bounds the discrepancy one turn later on a rational dyadic orbit. The bound holds for every starting index.

The rule [`pair_binary`](FiniteSums/SignAverages/GaussianBinaryFactors.lean) computes the sum of the two choices for a sign in a column. It is zero or two.

The lemma [`row_sign`](FiniteSums/SignAverages/GaussianBinaryProduct.lean) proves that a product of zeros and twos makes the real part of a coefficient nonnegative when a negative coefficient has a zero factor.

The index in [`winner_average`](FiniteSums/SignAverages/GaussianRealMaximum.lean) attains a real part at least as large as any lower bound for the real mean of a finite Gaussian rational list.

The identity [`column_total`](FiniteSums/SignAverages/GaussianBinaryColumns.lean) evaluates the sum over binary words by multiplying the pair sums in a column.

The result [`column_nonnegative`](FiniteSums/SignAverages/GaussianBinaryColumnOrder.lean) allows a distinct witness of cancellation for each column with a negative real coefficient.

The inequality [`mean_one`](FiniteSums/SignAverages/GaussianRealMean.lean) applies to samples of the form one plus a correction whose total can be regrouped into terms with nonnegative real part.

The theorem [`peak`](FiniteSums/SignAverages/GaussianBinaryPeak.lean) computes a binary word at which the real part of the signed sum with constant term one is at least one.

The bound [`inverse_of_real`](FiniteSums/SignAverages/GaussianRealPartLower.lean) gives a reciprocal of modulus at most two for any Gaussian rational within one half of a value whose real part is at least one.

The derivation [`diagonal_valid`](FiniteSums/SignAverages/GaussianDiagonalSigns.lean) uses a table’s diagonal signs on squared weights. A negative coefficient supplies its own cancelling row.

For any parity table and weight vector, [`denominator_inverse`](FiniteSums/SignAverages/GaussianDiagonalPeak.lean) bounds the reciprocal at the selected word by one.

The proof [`name_inverse`](FiniteSums/SignAverages/GaussianBinaryReciprocal.lean) constructs a reciprocal for a fast Cauchy name from one comparison within a quarter at precision three or higher.

The estimate [`value_error`](FiniteSums/SignAverages/GaussianBinaryErrors.lean) transfers a sum of coefficient errors to the value at any fixed binary word.

The theorem [`name_inverse_of_rows`](FiniteSums/SignAverages/GaussianDiagonalErrors.lean) uses a bound on the coefficient errors and the remainder at the selected word to certify the reciprocal of a fast Cauchy name.

The derivation [`flatten_closed`](FiniteSums/Reindexing/GaussianVariableBlocks.lean) combines rows of different lengths into a single Gaussian rational sum in the same order.

The theorem [`signed_entry`](FiniteSums/SignAverages/GaussianDiagonalCharacter.lean) factors a table entry into a squared modulus and one signed weight. Matching the reciprocal observation then suffices to construct an inverse.

The lemma [`of_succ_upper`](OrderBounds/GaussianNaturalCoordinate.lean) gives an exact lower bound J on a rational coordinate from a comparison with J+1 allowing one unit of error.

The lemma [`divided_lower`](OrderBounds/GaussianEnergyOrder.lean) transfers a natural lower bound through exact multiplication by a positive unit fraction.

The lemma [`term_le_sum`](OrderBounds/GaussianPositiveSumOrder.lean) bounds each nonnegative Gaussian summand by the real coordinate of the sum.

The theorem [`signed_lower`](OrderBounds/GaussianQuadraticSeparation.lean) bounds a signed quadratic coefficient away from zero when its generator squares to within one half of a negative integer.

The lemma [`product_distance`](Embeddings/GaussianQuadraticSpecialization.lean) controls the error in multiplication when the chosen Gaussian rational only approximately satisfies the quadratic relation.

Theorem [`advance`](FiniteSums/GaussianRationalAbelStep.lean) updates a Gaussian rational sum by parts when the consecutive differences are given as products.

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
