# `Analysis/Inequalities`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **113 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Constructive analytic inequalities: nonnegative arithmetic, contraction, positive-radius, and weighted AM–GM / Cauchy–Schwarz comparisons.

[Bound a weighted sum of powers](NonnegativeArithmetic/WeightedPowerSum.lean).
If `u ≤ pv`, `F ≤ A` and `e(p+j)F ≤ A`, then
`e(uF^(d+1) + jvA^d F) ≤ vA^(d+1)` for every natural `d`.

[Bound the effect of geometric damping](NonnegativeArithmetic/BinaryDamping.lean) once per digit
of `p^D` using the binary length of `p`.

[Telescope the product of `1 + 1/q²`](NonnegativeArithmetic/QuadraticProduct.lean) from `q = 2`
through `N+1` to obtain the uniform bound two.

[Allow each factor to occur at most `d` times](NonnegativeArithmetic/QuadraticMultiplicity.lean) and
raise the product to the power `r` for a bound of `2^(dr)`.

[Choose the exponent in a dyadic error bound](NonnegativeArithmetic/DeterminantErrorSchedule.lean) so that
`2AKU² ≤ 2^V` for `U = 4CmV`.

[Bound the rational product of quadratic factors](NonnegativeArithmetic/QuadraticRationalProduct.lean) by
`2^(dr)` for repetition bound `d` and common exponent `r`.

[Telescope the product of p²/(p²−1)](NonnegativeArithmetic/ReciprocalSquareProduct.lean)
over all integers from 2 through N+1. Its value is `2(N+1)/(N+2)`.

[Correct only the first x factors](NonnegativeArithmetic/ReciprocalSquareCutoff.lean)
by multiplying each by (p+1)/p. The combined correction is at most (x+2)/2.

[Combine the two bounds](NonnegativeArithmetic/ReciprocalSquareEnvelope.lean) to get
a bound of x+2 for the product with factors p/(p−1) before the cutoff
and p²/(p²−1) afterwards.

[Bound the cost of omitting factors](NonnegativeArithmetic/QuadraticSelection.lean) by
(B+2)^d when each base occurs at most d times and the omitted sizes
grow at least quadratically from index B onward.

[Control the sum of scaled reciprocals](NonnegativeArithmetic/ReciprocalErrorBound.lean) and keep the
result at most one half after multiplication by a bounded
nonnegative factor.

[Compare binary lengths before and after multiplication](NonnegativeArithmetic/BinaryLengthProduct.lean)
for powers with a common exponent D, including D = 0.

[Bound a geometric power by counting complete blocks](NonnegativeArithmetic/GeometricHalfLife.lean)
of length a for the ratio a/(a+1).

[Control the change in a geometric power](NonnegativeArithmetic/GeometricExponentGap.lean) over an interval
of at most m steps, regardless of the starting exponent.

[Multiply geometric reciprocals and estimate the change in their exponents](NonnegativeArithmetic/GeometricReciprocal.lean)
using the gap and block bounds.

[Bound the error in multiplying damped reciprocal weights](NonnegativeArithmetic/BinaryDampedReciprocal.lean).
At the dyadic cutoff the same bound covers the entire product.

[Use a common error scale for retained and discarded damped products](NonnegativeArithmetic/BinaryDampedGap.lean)
so only the reciprocal 1/u depends on the summation index.

[Compare the sum of products with the truncated sum of damped weights](NonnegativeArithmetic/BinaryDampedSum.lean).
A common reciprocal sum bound controls the absolute error.

[Compare damped weights at increasing denominators](NonnegativeArithmetic/BinaryDampedMonotone.lean)
and bound a product by either factor.

[Bound the truncated sum and the sum of products](NonnegativeArithmetic/BinaryDampedSumBound.lean) by
the same total damped weight.

[Bound ordinary and damped reciprocal weights by position](NonnegativeArithmetic/BinaryRank.lean)
using a positive size u with i < Cu at each index i.

[Bound the total damped weight independently of the cutoff exponent](NonnegativeArithmetic/DampedMass.lean)
by grouping m doublings at a time.

[Factor the damped reciprocal into a decreasing weight and 1/u](NonnegativeArithmetic/BinaryDampingWeight.lean).
The weight equals one at u = 1.

[Damp a restricted list of reciprocals](NonnegativeArithmetic/DampedPrefix.lean) using the
same weights across different choices of omitted rows.

[Compare arbitrary positions in a sorted prefix](NonnegativeArithmetic/SortedPositions.lean)
using the adjacent size bounds, even for nonstandard indices.

[Extend a count from a sorted prefix to the full table](NonnegativeArithmetic/SortedThresholdCount.lean)
for thresholds strictly below the last size of the prefix.

[Compute the reciprocal sum on a sorted prefix](NonnegativeArithmetic/SortedReciprocalSum.lean)
using full counts below its last size, even when that size recurs.

[Rewrite a selected reciprocal sum with indicator numerators](NonnegativeArithmetic/ReciprocalIndicator.lean)
and bound their sum by the prefix length.

[Control the gap between selected reciprocal sums on every prefix](NonnegativeArithmetic/SortedReciprocalGap.lean)
by comparing full threshold sums and using the rank bound for the endpoint.

[Turn a power bound on a discrepancy into a dyadic bound](NonnegativeArithmetic/DyadicPowerDiscrepancy.lean)
by comparing positive powers of natural numbers.

[Derive a uniform gap between weighted threshold sums](NonnegativeArithmetic/PowerThresholdGap.lean)
from power bounds in both directions on the full counts.

[Remove a rounding remainder smaller than the common scale](NonnegativeArithmetic/NaturalDilationSqueeze.lean)
when comparing two integer counts between nearby dilations.

[Bound the increment of a natural power](NonnegativeArithmetic/NaturalPowerIncrement.lean)
using Bernoulli’s inequality.

[Choose consecutive powers around a scaled index](NonnegativeArithmetic/IntegerRootMesh.lean)
so that their difference times a prescribed weight stays below the scale.

[Compare two counts from estimates at three integer dilations](NonnegativeArithmetic/PowerDilationComparison.lean)
with the rounding cost removed by cancellation.

[Compare a nondecreasing count at v and cv](NonnegativeArithmetic/DilationAtIndex.lean)
using its dilation bounds at both cutoffs.

[Compare one coset count with a reference count](NonnegativeArithmetic/CosetDiscrepancy.lean)
from two estimates on the same total and a positive index.

[Convert a radius bound on a discrepancy to a power bound](NonnegativeArithmetic/BoundaryPower.lean)
using the integer root of the size cutoff.

[Bound a sublattice count from dilation estimates and a partition](NonnegativeArithmetic/LatticeCountComparison.lean)
whose parts all lie near the target count.

[Compare two groups with the same number of classes](NonnegativeArithmetic/ClassCountDiscrepancy.lean)
by bounding both totals against a common reference count.

[Obtain a power bound for differences within a family of counts](NonnegativeArithmetic/LatticePowerDiscrepancy.lean)
when a common constant covers the class and boundary estimates.

[Compare two weighted counts over all required thresholds](NonnegativeArithmetic/LatticeThresholdGap.lean)
using a common family at each threshold and a uniform power bound.

[Bound the surface of a centered box](NonnegativeArithmetic/BoxSurface.lean).
For positive threshold `v` and dimension `d`, write
`r` for the integer dth root of `v`. The side
`2C(r + 1) + 1` is at most `(4C + 1)r`. This
separates the threshold factor `r^(d−1)` from
the coefficient `d · (4C + 1)^(d−1) · K`.

[Substitute an equal sublattice count](NonnegativeArithmetic/ScaledSublatticeCongruence.lean).
Apply `scaledSublattice.congr` at the model
point to reuse the partition and its bounds
with a different expression for the count.

[Read ordinary and damped reciprocals from a common size table](NonnegativeArithmetic/ReciprocalTable.lean)
and restrict them by the same test.

[Compare a selected product weight with the scaled source](NonnegativeArithmetic/DampedMaskRow.lean)
using a cutoff bound for missing images.

[Compare selected ordinary reciprocals](NonnegativeArithmetic/ReciprocalMaskBound.lean) when
the image has an extra condition and its size is multiplied by q.

[Cover a dyadic power at a square exponent](NonnegativeArithmetic/DyadicBounds.lean).
For `b ≥ 2` and `e ≤ b²`, both `b` and `2^e` are at most
`c·(b²)^(b²)` for every positive `c`.

[Compare two triples of moments](WeightedComparison/MomentRatios.lean) by their adjacent ratios.
After clearing denominators, two weak comparisons and positivity
carry the initial strict inequalities to the second triple.

[Rational AM–GM](Weighted/RationalAMGM.lean) proves
`m^m · ∏ fᵢ ≤ (∑ fᵢ)^m` for a list of `m` nonnegative rationals.
The step clears the denominators of the current sum and the new
entry, then applies the [natural-number inequality](Weighted/WeightedAMGM.lean)
with a common denominator. The proof includes the empty list.

[Deduce growth or contraction from a product estimate](NonnegativeArithmetic/PlaceExpansion.lean)
with `PlaceEstimates.expand` or
`PlaceEstimates.contract_other`.
Both rules use positive scale factors
to cancel the common coefficient.

[Control a term on both sides of an inequality](NonnegativeArithmetic/PlaceInverse.lean)
with `PlaceEstimates.inverse_bound`.
Use a positive scale W R and an error
coefficient at most half that scale.

[Derive contraction at a shared place](NonnegativeArithmetic/PlaceContraction.lean)
with `PlaceEstimates.contract_same`.
Bound the coefficients of h y and t
separately to obtain 2 C a ≤ h + J t.

[Choose natural bounds for place estimates](NonnegativeArithmetic/PlaceScale.lean)
with `PlaceScale`. Use `minimum_pos`
and `rate_le` at the specified threshold
for X, and `gap` to compare the expansion
factor with the product bounds.

[Check the growth coefficients](NonnegativeArithmetic/PlaceScaleGrowth.lean)
with `PlaceScale.floor` for the initial
step and `PlaceScale.gain` for expansion.
Use `PlaceScale.mixed` for pairs at
distinct places.

[Check the coefficients for contraction](NonnegativeArithmetic/PlaceScaleContraction.lean)
using `PlaceScale.away` and
`PlaceScale.same` for the two cases.
Apply `PlaceScale.cost` for the inverse
and `PlaceScale.loss` for the error term.

[Choose precision for a linear error bound](NonnegativeArithmetic/PlaceScalePrecision.lean)
with `PlaceScale.precision`. Use
`seed_error` and `whole_error` for
the two allowances and `raise_error`
to compare X Z² with (X Z)².

[Bound a weighted product with error](NonnegativeArithmetic/WeightedProductBudget.lean)
using `WeightedProductBudget.bound`.
Apply `fit` to choose C from bounds
for L and the weighted error s Δ.

[Derive a lower bound from a quotient](NonnegativeArithmetic/PlaceQuotientBound.lean)
with `PlaceQuotientBound.lower`.
The error allowance is 2 D H I ≤ R.

[Bound the full product independently of X](NonnegativeArithmetic/PlaceProductUpper.lean)
using `PlaceProductUpper.upper` with
the bound on the exceptional factor.

[Recover a lower bound on the chosen evaluation](NonnegativeArithmetic/PlacePeakLower.lean)
using `PlacePeakLower.high` with the two
product bounds and 2 G M ≤ X.

[Propagate a prefix height bound](NonnegativeArithmetic/PlacePrefixError.lean)
with `height_succ` and use
`PlacePrefixError.error` at the final
precision for each earlier step.

[Track a distinguished factor at index m](NonnegativeArithmetic/PlacePrefixScale.lean)
using `PlacePrefix.budget`. Use
`budget_zero` at the start and
`budget_end` at the full length.

[Advance past a small factor](NonnegativeArithmetic/PlacePrefixAway.lean)
using `PlacePrefix.away` when
X E ≤ c Q.

[Advance at the distinguished index](NonnegativeArithmetic/PlacePrefixSame.lean)
using `PlacePrefix.same` with k = m
and E = a.

[Combine the two prefix steps](NonnegativeArithmetic/PlacePrefixStep.lean) with
`PlacePrefix.step`. Supply the height
bounds, final precision and either
the distinguished value or the small
factor inequality.

[Check the height allowance in the precision](NonnegativeArithmetic/PlacePrecisionPadding.lean)
with `PlaceScale.padding` and use
`PlaceScale.widen` for K X Z.

[Factor off one power of X](NonnegativeArithmetic/PlaceScaleTail.lean) with
`PlaceScale.tail`. Use `PlaceScale.separate`
to show L < X R from c² < X.

[Set the recovery threshold](NonnegativeArithmetic/PlaceRecoveryScale.lean) with
`PlaceScale.recoveryCost`. Apply
`PlaceScale.recovery_fit` after
choosing positive R and Q = c R.

[Normed ring estimates](NormedRingEstimates.lean) combine bounds on two factors and their changes into a bound on the change of their product. They also bound the error in a comparison with a product when both samples are approximate.

[Finite products](NormedProducts.lean) extend the norm bound to any finite family. An upper bound on all the other factors turns a lower bound on the product into one on the chosen factor.

[Compare products by squaring](NonnegativeArithmetic/ProductBounds.lean).
For natural numbers, `L² ≤ ux` and `ua² ≤ x` give `aL ≤ x` even when
`u = 0`. The same module bounds two repeated costs from a common
upper bound on their offsets.

[Weight interpolation](NonnegativeArithmetic/WeightPowerInterpolation.lean)
uses natural powers to combine a unit bound and an inverse-square bound.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Contraction/` | 7 | Exact and inexact contraction inequalities. |
| `NonnegativeArithmetic/` | 92 | Nonnegative arithmetic, [tuple coverage](NonnegativeArithmetic/TupleCoverage.lean), [weighted coverage](NonnegativeArithmetic/TupleWeights.lean), [monotonicity of marked word counts](NonnegativeArithmetic/TupleMonotonicity.lean), [individual widths from a product bound](NonnegativeArithmetic/ProductWidths.lean), [rounding to whole periods](NonnegativeArithmetic/RetainedBlocks.lean), [room for power-sized periods](NonnegativeArithmetic/PowerPeriodRoom.lean), [rounding a group count](NonnegativeArithmetic/PeriodicGroups.lean), [dyadic bounds for products](NonnegativeArithmetic/DyadicBounds.lean), [dyadic polynomial bounds](NonnegativeArithmetic/DyadicPolynomialBound.lean), [power bounds for weighted squares](NonnegativeArithmetic/ProductPowerBound.lean), [cost of the complement](NonnegativeArithmetic/ComplementCost.lean), [geometric decay log budgets](NonnegativeArithmetic/GeometricDecayLogBudget.lean), and [scaled mesh gain transfer and level-balance elimination](NonnegativeArithmetic/ScaledGainTransferBounds.lean). |
| `PositiveRadius/` | 2 | Positive-radius apartness and lower bounds. |
| `Weighted/` | 4 | Weighted AM–GM and Cauchy–Schwarz inequalities. |
| `WeightedComparison/` | 6 | Weighted comparison bounds. |

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.

[Allow sublattice surface dilation errors to grow with the index](NonnegativeArithmetic/SurfaceDilationScaling.lean).
Prove `surface (c*v) d ≤ c * 2^(d−1) * surface v d` and `surface (j^d*v) d ≤ 2^(d−1) * j^(d−1) * surface v d` for all `1 ≤ c, v, d`, deduce `close_dilation_of_rational_surface` and `dilationError_of_rational_surface`, and lift index-growing sublattice error bounds through `scaledSublattice`, `scaledClassBlock`, `scaledFamily`, and `scaledThresholdFamily` to index-independent `powerExcess` bounds at `H ≥ 2 * h * (A + B * 2^(d−1) + J)`.
