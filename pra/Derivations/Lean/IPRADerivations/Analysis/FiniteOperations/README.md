# `Analysis/FiniteOperations`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **118 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Finite differences, finite sums, finite products, and periodic-grid derivative certificates.

[Read the nonpositivity bit of a signed sum](FiniteDifferences/SignedSelectorAdd.lean)
as one of the two input bits, including the case of a zero sum.

[Track variation when entries may copy a right neighbor](FiniteDifferences/RowVariation.lean).
The decline bounds the absolute change at the left endpoint.

[Bound the variation of a row with entries in a fixed interval](FiniteDifferences/RowVariationBound.lean)
and specialize to a row of nonpositivity bits.

[Apply the variation bound to one update of signed differences](FiniteDifferences/SignedRowVariation.lean)
where each entry below the top order adds its right neighbor.

[Extend a one-step variation estimate to a whole interval](FiniteDifferences/ControlledVariation.lean)
while retaining the allowance at the right endpoint.

[Compare sums sampled on successive intervals](FiniteDifferences/InterlacedSums.lean)
with the two samples allowed in either order within each interval.

[Compare sign variation at two parameters of one signed table](FiniteDifferences/SignVariation.lean)
under the recurrence for consecutive rows of differences.

[Bound the gap between two nonpositive counts by the degree](FiniteDifferences/InterlacedSigns.lean)
when both samples follow the same successive intervals.

[Compare nonpositivity counts on two arithmetic progressions](FiniteDifferences/ProgressionSignCounts.lean)
with the same spacing and offsets inside each closed block.

[Update a forward difference after multiplying by an affine factor](FiniteDifferences/AffineDifferenceCell.lean)
using two adjacent orders of the preceding product.

[Compute a row of d+2 signed entries](FiniteDifferences/AffineDifferenceProgram.lean)
by adjoining affine factors one at a time.

[Identify the zeroth entry with the affine product](FiniteDifferences/AffineDifferenceInitial.lean)
and check the recurrence for the empty product.

[Show that differences above the number of factors vanish](FiniteDifferences/AffineDifferenceSupport.lean)
by induction across the whole stored row.

[Prove the forward step for one more affine factor](FiniteDifferences/AffineDifferenceStep.lean)
using the preceding product’s recurrence at the required orders.

[Derive the recurrence at every stored order through d](FiniteDifferences/AffineDifferenceRecurrence.lean)
and the constant top entry when the number of factors is at most d.

[Construct a signed difference table for products of affine terms](FiniteDifferences/AffineDifferenceTable.lean)
over an arbitrary finite range of positions.

[Bound the gap between nonpositive counts of an affine product](FiniteDifferences/AffineProgressionCounts.lean)
on two arithmetic progressions by the number of factors.

[Form signed sums of affine products and their differences](FiniteDifferences/AffineDifferenceSum.lean)
with a separate coefficient and factor list for every summand.

[Transfer the recurrence and the constant top entry to a signed sum](FiniteDifferences/AffineSumRecurrence.lean)
with the same degree bound for every number of summands.

[Construct one signed difference table for the entire sum](FiniteDifferences/AffineSumTable.lean)
with its rows indexed by sample positions.

[Bound the difference in nonpositive counts for a signed sum](FiniteDifferences/AffineSumProgressions.lean)
on two arithmetic progressions by the common degree bound alone.

[Transform a signed difference table under f ↦ αf+β](FiniteDifferences/ShiftedDifferences.lean)
without increasing its degree.

[Combine variation estimates for indicator programs](FiniteDifferences/VariationProduct.lean)
by adding the allowances for a conjunction and retaining the
same allowance for a complement.

[Test an absolute bound with two nonpositivity bits](FiniteDifferences/AbsoluteSignTest.lean)
including equality at both endpoints.

[Compare progression counts for a test of bounded variation](FiniteDifferences/BoundedIndicatorVariation.lean)
after combining indicators or replacing one by a pointwise equal test.

[Bound variation of an inclusive absolute cutoff by twice the degree](FiniteDifferences/AbsoluteVariation.lean)
using the two shifted sign tests on a difference table.

[Transfer the absolute cutoff bound to any test of a signed affine sum](FiniteDifferences/AffineSumVariation.lean)
that agrees at all positions through the endpoint.

[Bound total variation on every prefix](FiniteDifferences/IndicatorVariation.lean)
by adding the decreases of the controlling term.

[Build a decreasing term from a total variation bound](FiniteDifferences/VariationAllowance.lean)
by subtracting the variation already used.

[Sum changes over a finite family of tests](FiniteDifferences/FamilyVariation.lean)
using a separate variation bound for each column.

[Bound variation of a decision based on a family of tests](FiniteDifferences/BooleanVariation.lean)
by proving it stays fixed whenever all inputs stay fixed.

[Bound the variation of a finite conjunction](FiniteDifferences/ConjunctionVariation.lean)
by the common bound times the number of tests.

[Add and negate signed difference tables](FiniteDifferences/DifferenceTableArithmetic.lean)
without increasing their common degree bound.

[Compare absolute values using four sign tests](FiniteDifferences/AbsoluteComparisonTest.lean).
Either `v` or `−v` must bound both `u` and `−u`
from above.

[Bound changes of the absolute comparison](FiniteDifferences/AbsoluteComparisonVariation.lean)
by `4d` for two signed difference tables of degree
at most `d`, even when both inputs vary.

[Compare signed entries by order and equality](FiniteDifferences/SignedComparisonVariation.lean).
Order requires one sign test and equality requires
two, giving variation bounds `d` and `2d`.

[Bound the variation of a decision based on paired tests](FiniteDifferences/PairedDecisionVariation.lean).
If the decision stays fixed whenever both tests at each of
`C` coordinates stay fixed, the variation is at most
`(K + J)·C`. Finite Fubini in `sum_over_tests` lets us
apply the bounds `K` and `J` separately at each coordinate.

[Check the stability of signed lexicographic order](FiniteDifferences/SignedLexStability.lean).
The product of the two weak order bits at one coordinate
detects equality. Keeping both bits fixed at every
coordinate preserves all prefix ties and the final decision.

[Apply the bound to signed lexicographic comparisons](FiniteDifferences/SignedLexVariation.lean).
Each coordinate may have its own difference tables of
order `d`. The two weak comparisons contribute at most
`d` changes each, so the total variation is at most
`(d + d)·C` across `C` coordinates.

[Build a difference table for an affine power](FiniteDifferences/AffinePowerTable.lean).
Repeat the same factor `a + i·b` a total of `k` times
in a table of order `d ≥ k`. The table keeps signs,
so the case `k = 1` also gives the affine value itself.

[Compare the affine power with a scaled table entry](FiniteDifferences/AffinePowerComparison.lean).
Multiplying the other table by a fixed natural `L`
preserves its order. For two tables of order `d` the
absolute comparison therefore has variation at most `4d`.

[Control a bit determined by simultaneous success](FiniteDifferences/AllTestVariation.lean).
If each of `C` tests has variation at most `K`, a bit
that equals one exactly when they all return one has
variation at most `K·C`, regardless of how it is computed.

[Bound the variation of an implication](FiniteDifferences/ImplicationVariation.lean) by adding the
bounds for its two inputs. For a signed lexicographic
comparison on `C` coordinates of order `d`, this adds
at most `2d·C` to the variation of the guard.

[Compare signed observations](PeriodicGrids/Observations/GaussianSignedObservationComparison.lean)
at different denominators. The proof adds the displacement
of the sample and both rounding errors.

[Bound the distance between natural sums](FiniteSums/SumDistance.lean)
from a uniform bound on pairs of terms with independent parameters.

[Regroup a rectangular slab into coordinate lines](FiniteSums/CoordinateLines.lean)
by summing the entries of each stride-D line first.

[Combine the estimates over all coordinate lines of a rectangular array](FiniteSums/CoordinateBlocks.lean)
by summing first across the lines in each slab, then across slabs.

[Factor a box size around any chosen coordinate](FiniteSums/CoordinateSizes.lean)
to obtain the number of lines parallel to that axis.

[Compare two box counts along a single axis](FiniteSums/CoordinateComparison.lean).
Each pair of lines must sample the same indicator on two
progressions, with a uniform variation bound across the box.

[Pass from one axis to all d axes](FiniteSums/CoordinateSweep.lean)
by comparing successive stages of a single program.
The gap between the first and last counts is at most
`d·L^(pred d)·K`.

[Interpolate between two residue words](FiniteSums/ResidueHybrid.lean)
by taking the low digits from the second word and the
remaining digits from the first.

[Read the low, middle and high digits](FiniteSums/CoordinateWord.lean)
of `(hL+j)·L^i+l` to identify the coordinate that
varies along a line.

[Combine the two digit calculations](FiniteSums/ResidueGridDigits.lean)
to read the coordinates of a line in the joined grid.
The middle coordinate runs through two progressions
with the same step `q`.

[Evaluate a program on a residue grid](FiniteSums/ResidueGridCounts.lean)
and identify the sum at each stage with the count at
the mixed offset.

[Specify a variation bound on each coordinate line](FiniteSums/LineRegularity.lean).
Both progressions lie on the same line, so the same
indicator controls them even when its definition depends
on the line.

[Apply the regularity assumption to two adjacent stages](FiniteSums/ResidueGridLines.lean).
Each stage samples the common indicator at step `q`
with a residue digit as offset.

[Compare counts at two arbitrary offsets](FiniteSums/ResidueGridComparison.lean)
in a box of side `Lq`. With `r,s < q^d` and a uniform
line variation bound `K`, the difference is at most
`d·L^(pred d)·K` for positive `L` and `q`.

[Reindex the full box sum by pairs of words](FiniteSums/ResidueWordSum.lean)
using the quotient and residue of each digit for
positive `L` and `q`.

[Sum the grid counts to recover the full sum](FiniteSums/ResidueGridPartition.lean)
by exchanging the order of summation. This identity
holds for arbitrary natural summands.

[Compare the full box with copies of a chosen grid](FiniteSums/ResidueGridTotal.lean).
A common bound `E` on discrepancies between grids
gives a total bound of `q^d·E`.

[Derive a dilation estimate](FiniteSums/ResidueGridDilation.lean)
when the zero residue grid recovers the original count
at each scale. The test may vary with the scale, provided
the coarse side and line variation bound stay fixed.

[Compare blocks of length h in key order](FiniteSums/EqualBlockSums.lean).
A uniform bound `E` on differences of individual
summands gives a bound `h·E` on block differences.

[Package the block sums as a partition](FiniteSums/EqualBlockPartition.lean)
of the original total with an error bound relative
to any chosen block.

[Partition the box into groups of h residue grids](FiniteSums/ResidueGridBlocks.lean)
using a bounded injective key. Multiplying the discrepancy
of two grids by `h` bounds the discrepancy of two groups.

[Select a block by the quotient of its keys](FiniteSums/EqualBlockSelection.lean).
The selection indicator can be pulled out of each
block sum because it is constant within the block.

[Recover the sum of one block](FiniteSums/EqualBlockExtraction.lean)
by summing the selected values in their original order.

[Transfer a selection to grid counts](FiniteSums/ResidueGridSelection.lean)
when the indicator on a joined word depends only
on its residue word.

[Recover one group count as a full box sum](FiniteSums/ResidueGridExtraction.lean)
of the selected values. No line regularity is required
for this identity.

[Compare each part of a box sum with the selected count](FiniteSums/ResidueGridSublattice.lean).
Only the full test needs a line variation bound.
An application supplies the grouping, the selection
and the two counting identities.

[Reduce the zero grid count to a coarse sum](FiniteSums/ResidueGridCoarse.lean)
by matching the tests sample by sample. A variation
bound on the fine test controls the difference
between the fine sum and `q^d` times the coarse sum.

[Paired signed sums](FiniteSums/SignedUniform.lean) admit a uniform bound on their linear combination, with the order of a double sum exchangeable.
For a weakly decreasing list of signed terms, [`block_bounds`](FiniteSums/SignedBlocks.lean)
bounds the sum over `[j,k)` above by `(k-j) V[j]` and below by `(k-j) V[m-1]`,
where `m` is the length of the list. Both bounds are zero if the block is empty.
Equality at the upper bound forces the block to be constant by `plateau`.
[Constant runs](FiniteSums/SignedRuns.lean) give an upper bound by extending a block of equal terms.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `FiniteDifferences/` | 47 | Discrete forward/higher difference operators and identities. |
| `FiniteProducts/` | 9 | [Powers of products](FiniteProducts/PowerProducts.lean). Finite product identities and bounds. |
| `FiniteSums/` | 39 | [Select a large summand](FiniteSums/FourierSelection.lean), [transfer the bound to named values](FiniteSums/FourierNamedSelection.lean), and [find a common index with two nonzero factors](FiniteSums/FourierFactors.lean). Finite sum identities and bounds. |
| `PeriodicGrids/` | 23 | Signed observations, periodic derivative certificates, cubic Taylor identities, and discrete derivatives. |

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.

[Bridge 1D affine-sum progression sign bounds to surface coset discrepancies](FiniteDifferences/FiberProgressionCosetBounds.lean), converting `absd a b ≤ e` and `CloseExtrema.close e a b` (`close_of_absd_le`, `absd_le_of_close`), summing `M` pointwise `e`-close pairs (`sum_close_uniform`), lifting `AffineDifference.sum_progressions` to `close d` (`sum_progressions_close`), and summing `M ≤ K * surface v d` transverse fibers to obtain `close ((K * d) * surface v d)` (`fiber_coset_surface_close`).
