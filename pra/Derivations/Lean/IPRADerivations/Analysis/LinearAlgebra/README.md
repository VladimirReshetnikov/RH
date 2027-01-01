# `Analysis/LinearAlgebra`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **5,685 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Analytic linear algebra over rationals and Gaussian rationals: cofactors, scalar determinants, Gram/Hadamard estimates, `p`-local Smith normal form, lattices, and optimal carry, and matrix finite sums/estimates. See also [adjoint-pair trace transport](Matrices/RationalAdjointTraces.lean), [scaled projected traces](Matrices/RationalScaledProjectedTraces.lean), and [line-relation cut comparison](Matrices/RationalLineRelationCut.lean), [section compression without averaging](Matrices/RationalSectionCompression.lean), and [quotient transition/diagonal compression](Matrices/RationalQuotientAction.lean).

[Rectangular transpose](Matrices/RectangularTranspose.lean) compares two
encoded tables on their given ranges, with rows and columns exchanged.
[Composition of rational matrices](Matrices/RationalSquareComposition.lean)
preserves [equality of columns](Matrices/RationalColumnComposition.lean).
[Scalar diagonal matrices](Matrices/RationalScalarDiagonal.lean) give
[scalar multiplication](Matrices/RationalScalarComposition.lean).
[Rectangular scaling](Matrices/RationalMatrixScaling.lean) multiplies
each cell by a rational number. For square tables,
[`dilate_lift`](Matrices/RationalMatrixDilation.lean) identifies this
operation after embedding with multiplication by a scalar diagonal.
Scaling by one can change the rational codes while preserving the
embedded values. The same observation applies when filling every
column with the normalized first column.
The [companion matrix](Matrices/RationalCompanionMatrix.lean) of a monic
relation shifts the power basis and has prime-integral entries whenever
the coefficients are prime-integral.

The [Frobenius pairing](Gram/Frobenius/GaussianIsometryPairing.lean)
is invariant under left isometries and right coisometries.
[Positivity](Gram/Frobenius/GaussianPairingPositive.lean) gives
[Cauchy–Schwarz without division](Gram/Frobenius/GaussianPairingSchwarz.lean)
and [estimates given natural number bounds on the energies](Gram/Frobenius/GaussianPairingCaps.lean).
[Coisometries compose](Gram/GaussianCoisometryComposition.lean).
Pulling back a projector by a square coisometry
[preserves its trace](Gram/GaussianIsometryProjector.lean).

A [Gaussian row selector](Gram/GaussianRowSelector.lean) for an inclusion
with a left inverse has orthonormal rows. For a [permutation](Gram/GaussianPermutationSelector.lean),
the adjoint selects along the inverse, and multiplication composes the selections.

Two inverse matrices can carry extra data outside the specified square.
For an inverse `Y` of `X`, the
[normalization](Matrices/GaussianInverseNormalization.lean) `Y (X Y)`
is still an inverse and reads only that square. If `X` is itself the
output of a square product, `SpreadNeighborProductCode.fixed` proves
that `X (Y X)` recovers the entire code of `X`.

These modules retain their names under `LeanProofs.IPRA.AnalyticNumberTheory.GRH`.
For example, import `IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianPairingSchwarz`
and open that namespace to use `SpreadPairingSchwarz.schwarz`.

[Isometries of Gaussian forms](Gram/GaussianMatrixIsometry.lean) compose.
A scaled inverse of the source form gives a
[two-sided inverse](Gram/GaussianIsometryInverses.lean) of a canonical
isometry. For an automorphism the
[determinant has norm one](Determinants/GaussianIsometryDeterminant.lean).

[Cauchy–Schwarz for two columns](Gram/GaussianColumnCauchySchwarz.lean)
gives [bounds on shell vectors](Gram/GaussianShellBounds.lean) when the
form has a scaled Gram inverse. These bounds pass to a
[split neighbor](Gram/GaussianSplitNeighborBounds.lean).
For two blocks of size `k` and a constant tail, the
[diagonal determinant](Determinants/SpecialMatrices/GaussianSplitDeterminant.lean)
is `(ab)^k d^(N−2k)`. [Diagonal entry bounds](Gram/GaussianNaturalDiagonalEntries.lean)
give finite ranges for integral isometries.

[Matrices with real integer entries](Matrices/GaussianIntegerCells.lean) are closed
under addition, subtraction, integer scaling, multiplication and adjoints.
For a [split diagonal matrix](Gram/GaussianSplitDiagonal.lean), it suffices
to check the three possible diagonal values after scaling.
A [change of basis before the split](Gram/GaussianAdaptedSplitNeighbor.lean)
contributes the squared absolute value of its determinant to the discriminant.
The [scaled inverse identity](Determinants/GaussianIsometryDeterminant.lean)
transfers nonnegativity of the determinant without integrality assumptions.
The [integrality test](Gram/GaussianSplitNeighborIntegrality.lean)
allows units in the mixed blocks because the two scales cancel.
[Support modulo a prime power](Gram/GaussianSplitNeighborSupport.lean)
gives a precision estimate. The [determinant](Determinants/SpecialMatrices/GaussianSplitDeterminant.lean)
is unchanged by the split.
[Common denominators](Matrices/GaussianMatrixTransport.lean) multiply under
matrix composition. The same module proves that a change of basis can be
undone when the inverse matrices are known.
[Bounds on squared entries](Gram/Frobenius/GaussianIntegerCellBounds.lean)
control the signed numerators.

[Full-rank rational systems](Matrices/RationalFullRankSolver.lean) are
solved column by column. [Iteration](Matrices/RationalIntegralMatrixIteration.lean)
preserves integrality at a prime through matrix products and first-column reads.

[Determinant iteration](Matrices/RationalDeterminantIteration.lean) computes
the valuation of a matrix power with a scalar factor. See also
[powers of weighted integral matrices](Matrices/RationalWeightedPower.lean). The
[local test](Matrices/RationalDeterminantLocalTest.lean) restricts the primes
where this calculation is needed.

For a packed column, [`box_charge_as_sum`](Fillings/ColumnCharge.lean)
sums the prices at its stored labels and height. A replacement
summand need only agree at the labels within the stated bound.

[Remove a signed prime power](Local/RationalSignedMatrixScale.lean)
to test a valuation bound by integrality. In
[one fixed lattice basis](Local/RationalStableAction.lean),
[finite products](Local/RationalStableProducts.lean) add the
bounds of the factors and sums keep a common bound. A single
rectangular matrix of full column rank can supply the basis for
all actions.

[Cancel the dimension for a scaled power](Local/RationalScaledPowerLattice.lean).
For `M` of size `e ≥ 1` and `h = eP`, a full lattice preserved by
`p^(−t) (q M)^h` gives `t ≤ valₚ((det M)^P) + h valₚ q` when
both `q` and the determinant are nonzero.

[Remove a fractional loss at one prime](Local/RationalRoundedPowerLattice.lean).
For the determinant at power `P` and threshold `t`, test the
lattice at power `P(b+1)` and threshold `(b+1)t − b`. The
auxiliary natural number `b` may depend on the prime.

[Bound a determinant valuation by lattice stability](Local/RationalScaledLattice.lean).
If `A` has size `m` and nonzero determinant, a full local lattice
preserved by `p^(−t) A` gives `valₚ det A ≥ m t` for signed `t`.

[Add valuation bounds over a product](Local/RationalPrimeProductFloor.lean)
of rational codes. For `N` factors with signed bound `k−w`, multiplying
by `p^J` with `J ≥ N w` gives the bound `N k`. A zero factor is allowed.

[Integral signs and deltas](Determinants/GaussianIntegralSigns.lean)
give integer readings of minus one, the sign of a permutation and each
entry of an identity matrix in Gaussian arithmetic.

[Read Gaussian dot products modulo a positive integer](Matrices/GaussianResidueDot.lean)
by choosing natural representatives along one row and one column. The
sum of products gives a representative of the corresponding matrix
entry. The representatives need no size bound. Use `holds_column_sum`
when the row index of the program differs from the stored row.

[Evaluate columns of a rectangular product](Matrices/GaussianPowerAction.lean)
against powers of `W`. If column `b` of the left matrix evaluates to
`X W^b`, the product multiplies each right column's value by `X`.
Use `reads_column_value` to change the representatives.

[Show that the lifted columns are independent](Matrices/RationalChainInclusion.lean)
from the diagram tests and regular determinant factors. Only the
restriction to the chosen inputs needs full column rank.

[Compute one block of a Kronecker product](Matrices/RationalIdentityTensorDot.lean).
In row `aN+s` of `(A ⊗ I_N) Y`, only row `tN+s` of `Y` contributes
from block `t`.

[Repeat a rational matrix on the diagonal](Matrices/RationalKroneckerIdentityLeft.lean).
Each row of `I_c ⊗ F` acts on a single block. A left inverse of
`F` yields a left inverse of the repeated matrix.

[Select a Gaussian rational entry with the embedded identity](Matrices/RationalIdentityDot.lean).
Use `identity_dot_recode` for arbitrary entries and `identity_dot`
when the selected entry is canonical.

[Restrict full row rank to the first rows](Matrices/GaussianRowPrefix.lean)
by reusing the computed right inverse. When two integral tables
are joined and the second spans, the
[chosen integer pivot frame](Gram/SpreadBasisIntegerFrame.lean)
has full rank over the rationals.

For integral square `L` with `abs(det L) = tu` and positive coprime
`t,u`, the [adjugate kernel modulo t](Local/RationalCoprimeKernel.lean)
has index dividing `t`.

For an integral `m×m` matrix `A` with `m,B ≥ 1`, set `k = (mB)^m`.
If every entry of `A^k` has absolute value at most `B r^k`, the
[determinant bound](Determinants/RationalSpectralBound.lean) gives
`abs(det A) ≤ 2 r^m`.

## Digit columns and congruence kernels

For `b ≥ 1`, [read the first m digits](Local/RationalDigitColumns.lean)
of a word in base `b`. They determine the word if it is below `b^m`.

[Subtract entries representing naturals](Matrices/RationalDigitGap.lean).
If both numbers lie in `[0,R]`, the difference lies in `[−R,R]`.

For `z < w < (r+1)^m`, the [difference of the two columns](Local/RationalDigitBox.lean)
in base `r+1` is nonzero and integral with entries in `[−r,r]`.

For an integral matrix and positive modulus, [find two words](Local/RationalCosetCollision.lean)
among `0,…,H` whose columns lie in the same coset, given a kernel
index at most `H`. The search also returns the coordinates of the
difference in the kernel basis.

For a nonsingular integral matrix `A` of positive size `d`,
set `c = |det A|`. The integral adjugate bounds the
[index of the kernel modulo c](Local/RationalCosetWidth.lean) by `c^(d−1)`.

[Compute a second label below the block width](Local/RationalCosetSlot.lean).
If two coordinate columns receive the same label,
their images under `A` agree modulo `c`.

[Retain the coordinates from each lattice label computation](Local/RationalCosetLift.lean).
When the labels agree, their coordinate difference
expresses the input difference in the lattice basis.

[Combine a lattice label and a slot](Local/RationalCosetPacking.lean)
as the quotient and remainder of one position
below `c^d` on division by the block width.

[Equal positions give equal residues](Local/RationalCosetResidue.lean) when each
column supplies its own lift. The entries may be signed.

[Assign an injective key to the residue words](Local/RationalCosetKey.lean)
by reading each as a column and computing its position
below `c^d`.

[Group the words into c equal blocks](Local/RationalCosetGrouping.lean)
at a model point using the bounded range and
injectivity tests for the key.

[Find a residue word with a prescribed pair of labels](Local/RationalCosetPreimage.lean)
by bounded search. The two columns supplying the labels
may have arbitrary integral entries.

[Read the lattice label of an integral column](Local/RationalCosetRecovery.lean)
from its residue word by dividing the key by
the block width. Negative entries are allowed.

[Translate the lift by a lattice coordinate vector](Local/RationalCosetShift.lean)
when `X−Y = A·T`. Keeping the label of `Y` and
using the slot of `H(Y)+T` recovers the residue of `X`.

[Prove that the labels agree exactly for differences in the lattice](Local/RationalCosetEquivalence.lean).
An arbitrary integral solution certifies equality, and
equal labels supply a computed integral solution.

[Recognize lattice membership](Local/RationalCosetMembership.lean) by comparing
the label with that of the zero column. A match
supplies the integral coordinates.

[Split the column of a joined word](Local/RationalDigitJoin.lean)
as `cP+R`, where `P` contains the coarse digits
and `R` the offset digits.

[Read back an offset word](Local/RationalDigitResidue.lean)
by applying the rectangular residue key to its
digit column. Word zero gives the zero column.

[Translate the refined box by subtracting cC](Local/RationalDigitTranslation.lean).
The offset term stays unchanged. Its zero value gives
the dilation `c(P−C)` of the centered coarse column.

[Recover the original offset after translation](Local/RationalDigitOffset.lean)
by computing the residue key modulo `c`. Only the
offset word must fit in the retained digits.

[Identify the block number with the lattice label](Local/RationalCosetGrid.lean)
at refinement factor `c = |det A|`. For lattice membership,
select the block indexed by the label of the zero column.

[Restrict a test on the translated box to a lattice label](Local/RationalCosetFilter.lean).
An integral reference column `Y` specifies the coset.
The coarse center `C` gives the translation by `−cC`.

[Select the reference label by the offset key](Local/RationalCosetSelection.lean).
The same comparison works for every coarse word.

[Partition the box sum into c parts](Local/RationalCosetPartition.lean)
with each part within `J = c^(d−1)·d·L^(d−1)·K`
of the count for `Y`. Only the unrestricted test
needs the variation bound `K`.

[Compare the full sum with c times the chosen coset sum](Local/RationalCosetBalance.lean).
Summing the individual bounds gives total error `cJ`.

## Short integral solutions

For an integral `q×m` matrix `W`, `m,M ≥ 1` and kernel index at
most `H` modulo `M`, [compute integral columns](Local/RationalShortCongruence.lean) satisfying
`WX = MY` and `0 < ‖X‖∞ ≤ ⌊H^(1/m)⌋`.

For an integral `m×m` matrix `L` with `m ≥ 1` and `|det L| = tu`
for positive coprime `t,u`, [find integral columns](Local/RationalShortMultiple.lean) satisfying
`LY = uX` and `0 < ‖X‖∞ ≤ ⌊t^(1/m)⌋`.

[Bound the image of a nonzero integral column](Local/RationalShortPreimage.lean)
using `RationalGaugeMinimum.short_image_bound`
with an upper bound H^d on the absolute
determinant of F.

[Control a single transformed column](Local/RationalTransportedColumn.lean)
using `transported_column`. Supply
the intertwining equation and entry
bounds on the new operator and on
the transformed input.

[Specify bounded action in rectangular coordinates](Local/RationalBoundedAction.lean)
with `CoordinateAction`. Use
`CoordinateAction.columns` to bound
the transformed multiplication matrix.

[Bound the height of F(v w)](Local/RationalImageHeightProduct.lean)
with `ImageProduct`. Use `imageHeight`
for the first factor and the ordinary
column height for the second.
For a bounded coordinate action,
`CoordinateAction.image_product`
packages `CoordinateAction.product`
as this condition.

[Relate the norm of v to the height of F v](Local/RationalImageNorm.lean)
with `CoordinateAction.norm_bound`.
The determinant factor on the left
is the absolute determinant of F.

[Find a nonzero element of bounded norm](Local/RationalShortElement.lean)
using `CoordinateAction.short_element`.
The same bound works for every
nonsingular integral coordinate matrix
with the given operator bound.

[Control an inverse after multiplication by the norm](Local/RationalBalancedAdjugate.lean)
using `balanced_adjugate`. The result
gives integrality and a height bound
for the adjugate column.

[Relate an associate to its inverse unit](Local/RationalAssociateAdjugate.lean)
with `associate_adjugate`. Use the
inverse pair and the nonzero integral
product b = v u.

[Scale a transformed column height](Local/RationalImageHeightScale.lean)
using `imageHeight_scale`. Use
`imageHeight_cancel` to remove
a positive common factor.

[Bound the inverse unit](Local/RationalBalancedImage.lean) with
`ImageProduct.balanced_image`
given the balancing equation and
a bound for the associate.

[Compute a unit from any nonzero column](Local/RationalImageUnit.lean)
using `balancingUnit` and obtain its
image bound from `ImageProduct.image_unit`.

[Read the computed short unit](Local/RationalShortUnit.lean)
with `ImageProduct.short_unit`
from a positive absolute determinant
and an upper bound H^d.

[Form the scaled coordinate matrix](Local/RationalPeakMatrix.lean)
with `peakMatrix`. Apply `peak_matrix`
to check integrality and `peak_budget`
for the determinant bounds.

[Compute a unit in the scaled coordinates](Local/RationalPeakUnit.lean)
with `peakUnit`. The theorem
`ImageProduct.peak_unit` gives
the image height bound.

[Evaluate a product of integral columns](Local/RationalGaussianIntegralProduct.lean)
using `GaussianRowTest.integral_product`.
The error term uses the coefficient
heights of both inputs.

[Specify weighted pairs of rows](Local/RationalPlaceWeights.lean)
with `WeightedPlaces`. Use
`PlaceRows.weighs.forget` to remove
a positive weight in the upper bound.

[Recover coefficient height from weighted rows](Local/RationalWeightedRecovery.lean)
using `WeightedPlaces.recovery`.
The decoding matrix may be rectangular
and distinct from the coordinate map.

[Obtain the product bound from row tests](Local/RationalWeightedProduct.lean)
with `WeightedPlaces.image_product`.
Supply recovery, positive scales and
8 L R + 8 s Δ d ≤ Q R d C.

[Use a constant independent of the weight](Local/RationalWeightedCost.lean)
with `WeightedPlaces.uniform_product`.
The two input inequalities give
`rowCost` equal to 8(L₀ + Δ₀).

[Specify a matching row and its weight](Local/RationalRowPosition.lean)
with `RowPosition`. Use `RowPosition.index`
for the index bound and `RowPosition.bounds`
for the range of the weight.

[Evaluate a row at its assigned position](Local/RationalPlacedEntry.lean).
Use `RowPosition.read` for the equality
and `RowPosition.bound` to compare the
result with the image height.

[Combine real and imaginary positions](Local/RationalPlacedPair.lean)
with `PlacedPair.read` and obtain the
uniform bound for integral inputs
from `PlacedPair.weighs`.

[Bound image height by one weighted pair](Local/RationalPlacedMaximum.lean)
using `PlacedPair.maximum` when a
maximal entry is at either position.

[Verify the row assignment](Local/RationalPlaceLayout.lean) with
`PlaceLayout`. Use `PlaceLayout.weighted`
to obtain `WeightedPlaces` for the
scaled coordinate matrix.

[Assign a common weight to the other places](Local/RationalPeakLayout.lean)
using `PeakLayout`. Apply
`PeakLayout.weighted` to obtain the
comparisons for `peakMatrix`.

[Check the row tests at a common precision](Local/RationalPeakTests.lean).
Use `PeakTests.weighted` for the scaled
matrix and `PeakTests.product` to obtain
`ImageProduct` at cost 8(J + B).

[Apply the row tests to the chosen unit](Local/RationalPeakColumn.lean)
using `PeakTests.column`. Supply a
weight satisfying `PlaceRows.weighs`
to get the evaluation bound.

[Extract the two bounds on the seed](Local/RationalPeakEnvelope.lean)
with `PeakTests.envelope_of_bound`.
The `SeedEnvelope` records a bound
everywhere and a stronger one away
from the chosen place.

[Certify the unit and both evaluation estimates](Local/RationalPeakEstimates.lean)
with `PeakTests.estimates` for a layout
at the chosen place.

[Generate the seed columns](Local/RationalPeakFamily.lean) with
`peakFamily`. Use `peakFamily_at`
to read one unit and `PeakTests.family`
to obtain all the seed bounds.

[Compute a single contribution to an action product](Local/RationalActionProductSingle.lean)
using `PeriodicAction.actionProduct_single`.
The exponent counts positions after
the chosen index.

[Read the seed in an occupied cell](Local/RationalMonomialSingle.lean)
with `monomial_single` for the row
of a single-cell indicator.

[Identify a single occupied orbit cell](Local/RationalPeakCellPower.lean)
with `PeriodicAction.peak_cell_power`.
Its exponent is n−1−i at row i.

[Form both rows along the orbit](Local/RationalOrbitRows.lean)
with `PlaceRows.orbit` and use
`orbitRows_integer` for integrality.

[Shift the row index in an orbit evaluation](Local/RationalOrbitEvaluation.lean).
Use `orbit_dot` for a single row and
`PeriodicAction.orbit_evaluate` for
the real and imaginary pair.

[Read a translated seed size](Local/RationalPeakCellEvaluation.lean) with
`PeriodicAction.peak_size`. The
place shift sends i to the last row.

[Transport the two seed bounds](Local/RationalOrbitEnvelope.lean)
with `PeriodicAction.envelope`.
The exceptional place moves from
(n−1,j) to (i,j).

[Bound the full orbit of computed seeds](Local/RationalPeakOrbit.lean)
with `PeakTests.orbit` from a layout
for each column and a periodic action.

[Bound the size of the computed inverse](Local/RationalInverseHeight.lean)
with `UnitColumn.inverse_height` from
a bound on the size of the unit.

[Transfer an evaluation size](Local/RationalPlaceSizeEquality.lean) using
`PlaceRows.size_congr` for the indices
or `PlaceRows.size_matEq` for the column.

[Obtain the lower bound at the chosen place](Local/RationalPeakDetector.lean)
using `SeedEnvelope.detect` with
a detection certificate and L < X R.

[Compute a quotient of two units](Local/RationalUnitColumnDivision.lean)
with `UnitColumn.divide` to recover
the numerator by multiplication and
bound the quotient size.

[Transfer a lower bound by division](Local/RationalPlaceQuotient.lean)
using `UnitColumn.place_lower`
at a place detecting the numerator.

[Compare a seed with the product at its chosen place](Local/RationalProductDetection.lean).
Use `SeedEnvelope.product_upper` for the
upper estimate and `SeedEnvelope.lower_bounds`
for the two lower estimates.

[Advance the orbit product by one cell](Local/RationalUnitProductPrefix.lean)
using `PeriodicAction.cut_one_succ`
on the prefix of the all-ones table.

[Locate the chosen cell in a prefix](Local/RationalPeakCellIndex.lean)
with `SeedEnvelope.at_flat`. It gives
the matching index and size or
the small evaluation bound.

[Read a unit prefix at a variable cutoff](Local/RationalPackedUnitPrefix.lean)
using `SeedUnits.packed_prefix` for
an arbitrary exponent table.

[Record the two prefix estimates](Local/RationalPlacePrefix.lean)
with `prefixBound`. Use `prefixBound_iff`
to switch between rationally equal
unit columns.

[Set up an estimate on the orbit table](Local/RationalPlacePrefixStart.lean)
with `OrbitEstimate`. Obtain the bound
for a cell from `OrbitEstimate.cell_size`
and the empty prefix from `OrbitEstimate.start`.

[Update both prefix bounds](Local/RationalPlacePrefixStep.lean) with
`OrbitEstimate.step`. The incoming
cell is read by quotient and remainder
of k modulo q.

[Pass from individual steps to the full table](Local/RationalPlacePrefixTable.lean)
using `OrbitEstimate.table` with the
chosen row and column in range.

[Estimate the full orbit product](Local/RationalPlaceProductBound.lean)
using `OrbitEstimate.product` and
`OrbitEstimate.full_height`. Apply
`OrbitEstimate.lower_bounds` for the
full product and chosen cell at the
same place.

[Set the error coefficient in the place comparison](Local/RationalPlaceError.lean)
using `PlaceComparison.weaken_error`
or apply `PlaceRows.linear_comparison`
for errors proportional to Q.

[Lower the requested recovery scale](Local/RationalPlaceRecoveryScale.lean)
with `PlaceRows.weaken_recovery` while
retaining the same decoder.

[Set up the full prefix estimate from row tests](Local/RationalPeakOrbitEstimate.lean)
using `PeakTests.estimate` with the
periodic action, one layout per seed
and the numerical bounds.

[Rescale the evaluations](Local/RationalPeakOrbitScale.lean) using
`OrbitScale.high` and `OrbitScale.all`
for the lower bounds and `OrbitScale.cap`
and `OrbitScale.other` for the upper bounds.

[Obtain all five peak tests](Local/RationalOrbitPeaks.lean) with
`OrbitEstimate.peaks`. The theorem
uses the orbit estimate, the scale
identities and the numerical margins
to give `PlacePeaks` at `scaledPeaks`.

[Specify the common denominator for both comparisons](Local/RationalPeakPlan.lean)
with `PeakPlan`. Its `Valid` predicate
collects the numerical conditions
on c, m, X and H.

[Compute all four parameters](Local/RationalPeakChoice.lean)
with `PeakPlan.choose`. Check the
numerical conditions with `PeakPlan.choose_valid`
and the extra threshold with `PeakPlan.choose_extra`.

[Check the chosen precision](Local/RationalPeakPrecision.lean) with
`PeakPlan.Valid.precision` for r ≥ 2
and positive B. The resulting
`PeakPlan.Ready` includes the scale
identities and the separation bound.

[Obtain the unit family and all its peak bounds](Local/RationalPlannedPeaks.lean)
with `PeakPlan.Ready.peaks` from the
periodic action, dimension identity,
row tests, recovery and layouts.

[Choose the precision above an extra threshold](Local/RationalPlannedComparison.lean)
with `PeakPlan.choose_precision`. Apply
`PeakPlan.Ready.cap` and `PeakPlan.Ready.recovery`
at the output scale.

[Put a chosen pair of rows first](Local/RationalPairExchange.lean)
with `RationalPairExchange.stack`.
Use `at_pair` for the index formula
and `layouts_at` for the matrix
assigned to column j.

[Check positive determinant weight by recovery](Local/RationalRecoveryWeight.lean)
using `weight_of_recovery` with a
scaled left inverse and d D < S.

[Keep the determinant weight positive](Local/RationalPermutedWeight.lean)
with `RationalPermutationMatrix.select_weight`
for a row permutation and its inverse.

[Transfer integrality and entry bounds](Local/RationalSelectedRows.lean)
with `select_integer` and `select_entries`
for any bounded row selection.

[Identify one row of the selected matrix](Local/RationalSelectedSlice.lean)
with `RationalPermutationMatrix.select_slice`
from the output index bound alone.

[Assign two positions with the same weight](Local/RationalPairPosition.lean)
using `RowPosition.pair` for adjacent
rows numbered 2b and 2b+1.

[Locate the new position of a place](Local/RationalPairLocation.lean)
using `RationalPairExchange.locate`.
Only the chosen place can be first.

[Transfer a row equality through the exchange](Local/RationalExchangedSlice.lean)
with `RationalPairExchange.read_slice`
for either position within a pair.

[Record all place rows in one matrix](Local/RationalPlaceStack.lean)
using `PlaceRows.stacked` and derive
coverage from `PlaceRows.stacked.covers`.

[Recover a placed pair after exchanging rows](Local/RationalStackedPair.lean)
with `PlaceRows.stacked.placed`
from the index of the source pair.

[Assign the rows for each place](Local/RationalStackedPlaces.lean)
with `PlaceRows.stacked.for_place`
after choosing the leading pair.

[Identify the place for any output row](Local/RationalStackedRows.lean)
using `PlaceRows.stacked.for_row`
after the exchange.

[Construct a layout by a row permutation](Local/RationalStackedLayout.lean)
with `PlaceRows.stacked.peak_layout`
for any place in the stack.

[Use the square recovery matrix twice](Local/RationalSquareRecovery.lean).
Apply `SquareRecovery.nonzero` for
positive determinant weight and
`SquareRecovery.recovers` for row recovery.

[Derive row recovery and every layout together](Local/RationalStackedFamily.lean)
with `PlaceRows.stacked.family` from
one bounded integral stack and one
square recovery certificate.

[Obtain entry bounds for both coordinate rows](Local/RationalBasisEntryBound.lean)
with `GaussianRowTest.entries` from
the tests on the standard columns.

[Form the matrix of all coordinate rows](Local/RationalEvaluationMatrix.lean)
using `PlaceRows.matrix`. Read its
entries with `PlaceRows.matrix_real`
and `PlaceRows.matrix_imag`.

[Certify integrality across a rectangle](Local/RationalIntegerCells.lean)
using `RationalIntegralBlocks.integer_of_cells`
from the denominator at each entry.

[Verify the arrangement of the computed matrix](Local/RationalMatrixStack.lean)
with `PlaceRows.matrix_stacked` in
dimension 2 n q. Use `slice_of_codes`
for an individual row.

[Derive the matrix bounds from the row tests](Local/RationalEvaluationMatrixBound.lean)
with `PlaceRows.tests.matrix_bounds`.
Use `PlaceRows.tests.matrix_row` for
the source of each row.

[Construct square recovery from a left inverse](Local/RationalFactoredRecovery.lean)
with `SquareRecovery.of_factor`.
Use P H = I and Q² H = W G + E
to recover G at scale R.

[Use a nonsingular pairing for recovery](Local/RationalPairingRecovery.lean)
with `SquareRecovery.of_pairing`.
Choose the plan with `pairingThreshold`
and verify the two entry bounds and
the pairing identity at its precision.

[Record the correction for each rounded multiple](Local/RationalApproximationKey.lean)
of a column modulo `Q`. In dimension `d` the
key has at most `Q^d` possible values.

[Find two multiples with the same correction key](Local/RationalApproximationCollision.lean)
at indices `i < j ≤ Q^d` by finite pigeonhole.

[Subtract two rounding equations](Local/RationalApproximationIdentity.lean)
to express the difference of the remainders as
`(j−i)V + (JQ)Z` when the corrections differ by `QZ`.

[Approximate all entries of an integral column V](Local/RationalColumnApproximation.lean)
with one multiplier `1 ≤ ℓ ≤ Q^d`. For positive `J,Q`
the construction gives integral `Z,W` satisfying
`W = ℓV + (JQ)Z` and `‖W‖∞ ≤ J`.

[Compute the maximum absolute numerator in a column](Matrices/RationalColumnHeight.lean).
`RationalColumnHeight.height` takes the maximum of the
weights used in the sum `RationalColumnBudget.height`.

[Use the height as a common entry bound](Matrices/RationalColumnHeightBounds.lean).
For an integral column it is the least possible
natural radius.

[Test for a zero column by testing its height](Matrices/RationalColumnHeightLaws.lean).
This works for arbitrary denominators. Integral
columns with equal entries have equal heights.

[Scale the height exactly](Matrices/RationalColumnHeightScale.lean)
when multiplying an integral column by any natural
number, including zero.

[Bound the heights of sums and differences](Matrices/RationalColumnHeightTriangle.lean)
of integral columns by the sum of their heights.
Negation preserves the height.

[Use a size function on integral columns](Matrices/RationalColumnGauge.lean)
that respects equality, scales by natural factors
and satisfies a triangle inequality for differences.
Maximum height gives one example.

[Read the image of the correction column](Local/RationalApproximationImage.lean)
under any rectangular matrix `X` with `XV = aY`.
For `W = ℓV + RZ`, this gives `R·XZ = XW−(ℓa)Y`.

[Cancel the positive factor J = P·A·b](Local/RationalApproximationBound.lean)
from the error estimate. The remaining inequality
`Qz ≤ (K+1)m` rules out `m ≤ gz` when `m > 0`
and `(K+1)g < Q`.

[Force the correction Z to vanish](Local/RationalApproximationSeparation.lean)
when the bound on `s(XW)` and `s(Y)` puts
`s(XZ)` strictly below the required size for
a nonzero correction.

[Bound the height of V in XV = aY](Local/RationalApproximationLimit.lean)
by `Q^d·A·b` for `a ≤ A` and `s(Y) ≤ bm`.
The hypotheses control the size of `XW` from
above by `K·height(W)·m` and require
`m ≤ g·s(XW)` for nonzero integral `W`.
Choose `Q > (K+1)g`.

[Use a common factor K = d²D for products and norms](Local/RationalBasisHeight.lean)
when the integral structure constants have magnitude
at most `D`. Then `‖XY‖ ≤ K‖Y‖‖X‖` and
`N(X) ≤ K^d‖X‖^d`, even for zero columns.

[Translate a column along the unit](Local/RationalUnitTranslate.lean).
Use `translate_integer` for integral e and X.
If ‖X‖ ≤ m, apply `translate_height` to
bound the new height by `translateFactor`
times m.

[Rule out small nonzero multiples](Local/RationalTranslateSeparation.lean).
Apply `translate_separation` for m ≥ 1,
an integral starting column of height at most m
and a nonzero integral multiplier. The height
of the product exceeds 2m.

[Test nonvanishing after translation](Local/RationalTranslateLive.lean).
Use `translate_live` for the translated column.
For a product of height at most 2m, apply
`translate_small_product` to conclude that
the multiplier vanishes.

[Prove equality from divisibility of translates](Local/RationalTranslateRigidity.lean).
Apply `translate_rigid` with one principal
membership and integral columns in the same
box of positive radius. It yields entrywise
equality of the original columns.

[Sample distinct small columns](Local/RationalPrincipalDigits.lean).
Use `principalDigit_integer` and
`principalDigit_height` to bound the columns.
For d ≥ 1, `principalDigit_injective`
recovers equal indices below y from equal
columns.

[Distinguish the principal samples](Local/RationalPrincipalSample.lean).
Use `sample_integer` and `sample_live`
for integral nonzero generators. A single
principal membership lets `sample_distinct`
identify the indices below y.

[Set a common norm cutoff for the samples](Local/RationalPrincipalSampleBound.lean).
Use `densityFactor_pos` for positivity and
`sample_norm` for the bound
`densityFactor e d D * y` on each norm.

[Turn separate samples into a count bound](Local/RationalPrincipalPacking.lean).
Use `sample_packing` at the linear cutoff.
Supply `PrincipalPacking.count` with an
address term, a bound N on its values and
a proof that an address collision implies
principal membership.

[Use the field norm to bound a multiple from below](Local/RationalHeightSeparation.lean).
For `d ≥ 1` and nonzero integral `Z`, the inequality
`T^d ≤ C^d·N(X)` gives `T ≤ C·K·‖XZ‖`.

[Control both heights in a balanced pair](Local/RationalBalancedPair.lean).
The balance test for `X` is `‖X‖^d ≤ C^d·N(X)`.
If both columns pass and have equal absolute norm,
then `max(‖X‖,‖Y‖) ≤ C·K·‖XZ‖` for nonzero integral `Z`.

[Bound an integral multiplier V with XV = Y](Local/RationalBalancedTransition.lean)
for balanced integral columns of equal absolute norm
with `X ≠ 0`. Taking `Q = 1+(K+1)·C·K` in the
preimage estimate gives `‖V‖ ≤ Q^d`.

[Apply a scaled matrix identity to a column](Local/RationalAdjugateColumn.lean).
For `X♯ = hX⁻¹` with `h` the absolute determinant
of a nonsingular integral matrix, this gives
`X(X♯Y) = X♯(XY) = hY`.

[Find a short multiple of the adjugate](Local/RationalAdjugateShort.lean).
For `d ≥ 1` the resulting integral columns satisfy
`XV = hZ`, `Z ≠ 0` and `‖V‖^d ≤ h^(d−1)`.

[Cancel the score and the determinant power](Local/RationalMinimumDeterminant.lean).
For positive `d,h,m`, the bounds `h·m ≤ K·v·m`
and `v^d ≤ h^(d−1)` imply `h ≤ K^d`.

[Bound the absolute determinant by K^d](Local/RationalGaugeMinimum.lean)
when `s(XW) ≤ K·‖W‖·m` on integral columns and
`s(Z) ≥ m > 0` on nonzero integral columns.
The proof applies the two bounds to `XV = hZ`.

[Bound the height of X♯Y](Local/RationalGaugeStep.lean) by `(K+2)^d·K^d·b`
under the same hypotheses when the integral
column `Y` satisfies `s(Y) ≤ b·m` with `b ≥ 1`.
Here the preimage estimate uses `Q = K+2`.

[Translate a signed entry to a digit in radix 2H+1](Local/RationalCenteredDigit.lean).
Subtracting `H` recovers the integer value, including
when its original rational code was noncanonical.

[Use words of d digits to search the column box](Local/RationalCenteredColumn.lean).
The index lies below `(2H+1)^d`. Every decoded column
is integral and has height at most `H`.

[Recover a column at its own index](Local/RationalCenteredRecovery.lean).
The decoded column agrees entrywise with the input
and its code is exactly that of the normalized table
`canon X d`.

[Scale a column gauge by a natural number](Matrices/RationalGaugeMaximum.lean)
or take the pointwise maximum of two gauges.
Both operations preserve the three gauge laws.

[Pull a gauge back along any integral matrix G](Matrices/RationalGaugePullback.lean).
Composing with `X ↦ GX` works for rectangular
matrices of arbitrary rank.

[Use the score sₜ(X) = max(M·‖X‖, t·‖GX‖)](Local/RationalPathScore.lean)
for an integral square matrix `G`. The score is
a gauge and dominates height whenever `M ≥ 1`.

[Apply the product estimate to both terms in the score](Local/RationalPathProduct.lean)
when `G` represents multiplication by an integral element.
This bounds a nonzero minimizer’s absolute norm in the
field case and the height of the numerator for a step.

[Compare a minimizer with a later competitor](Local/RationalPathComparison.lean)
when `u ≤ t ≤ 2u`.
The comparison costs a factor of two. Separate estimates
use a seed to bound the search radius and a short image
to bound the final image height.

[Minimize a score in a centered box](Local/RationalColumnMinimum.lean).
Adding `H+1` at zero excludes that column whenever
a nonzero integral competitor in the box has
normalized score at most `H`.

[Use a seed to make the search global](Local/RationalColumnArgmin.lean).
If the score dominates height and respects
normalization on integral columns, any upper bound
on the score of a nonzero integral seed suffices
as the search radius.

[Evaluate the path score with packed parameters](Local/RationalPathProgram.lean).
For integral `G` and positive `M`, the score program
meets the two requirements for global minimization.

[Compute a minimizer at any time t](Local/RationalPathOptimum.lean) by searching
at radius `sₜ(e)` for a nonzero integral seed `e`.
The resulting score supplies the lower bound used
in the determinant and step estimates.

[Apply the norm and step bounds to the selected columns](Local/RationalPathEstimates.lean)
in the field case. For any integral `G`, a nonzero
integral competitor of height at most `M` and image
height at most `r ≥ 1` gives the same image bound
for the selection at time `M²`.

[Pack a modulus h and the residues of a column](Local/RationalColumnKey.lean)
in a key below `H·H^d` for `1 ≤ h ≤ H`.
Matching keys give the same modulus and an integral
quotient of the difference of two integral columns.

[Construct an integral unit from equal keys](Local/RationalKeyUnit.lean)
when the moduli are the positive absolute norms.
The forward and reverse multipliers carry each
column to the other and are mutual inverses.

[Transfer a height bound from XA to YA](Local/RationalHeightTransfer.lean)
in a commutative algebra. If `X,Y,XA,YA` are integral,
`N(X) ≥ 1` and `‖R(X)♯Y‖ ≤ J`, then
`‖YA‖ ≤ KJ‖XA‖`.

[Choose an integral column γ with a short image](Local/RationalPathShort.lean).
For nonsingular integral `G` in dimension `d ≥ 1`,
`Gγ` is nonzero and `‖Gγ‖^d` is at most
the absolute determinant of `G`.

[Set the final time to M²](Local/RationalPathSeed.lean)
with `M = max(1, ‖γ‖, ‖Ge‖)` for a nonzero integral
seed `e`. The final minimizer inherits the bound
on the d-th power of the image height.

[Start the path at the seed](Local/RationalPathColumn.lean) and use the chosen
minimizers at positive times. The columns are nonzero and
integral, with the field norm bound `K^d` available
at every positive time.

[Compare consecutive path columns](Local/RationalPathRatio.lean).
At time `i+1` the column from time `i` costs at most
`2‖e‖` times the score of any nonzero integral competitor,
including for the step from the seed.

[Bound the numerator for every step back to the seed](Local/RationalPathBound.lean)
by `J = (K+2)^d·K^d·2‖e‖` in the field case.
The final column retains the image estimate
at time `M²`.

[Replace a representative Y = XV by X](Local/RationalOrbitTransfer.lean)
and update `u` to `Vu` to preserve `Y(au)`.
The step to `Z` costs a factor at most `KJ`
when `N(X) ≥ 1` and `‖R(X)♯Z‖ ≤ J`.

[Use the norm and residues to label positive times](Local/RationalPathKey.lean).
With `H = K^d` the keys lie below `S = H·H^d`.
The resulting descent reaches zero within `S` steps
from any initial index.

[Compute the inverse multipliers for a jump](Local/RationalPathJump.lean).
The matching index is one above the new index.
Its column and the original column are related
by an explicit integral unit and its inverse.

[Store an integral unit with its inverse](Local/RationalInversePair.lean).
Start from `(e,e)`. In a commutative algebra
with integral basis, multiplying two inverse pairs
componentwise preserves the inverse equation.

[Update both columns of the pair at each jump](Local/RationalPathMove.lean)
using the forward and reverse transitions. At zero
the update leaves the pair unchanged.

[Bound the height change in one update](Local/RationalPathGrowth.lean).
The inverse pair remains valid. A uniform factor
of `1+KJ` covers positive indices and the stationary
case at zero.

[Iterate the unit update along the key descent](Local/RationalPathIteration.lean).
At each round the pair update uses the position
before the jump. The descent itself is independent
of the carried pair.

[Prove both invariants after any number t of rounds](Local/RationalPathInduction.lean).
The pair still consists of integral inverses and
the carried height is at most `(1+KJ)^t` times
the initial height.

[Use the inverse equation to preserve absolute norm](Local/RationalUnitNorm.lean).
With integral basis and identity, `uw = e` for integral
`u,w` implies `N(u) = 1`. Multiplying by `u` preserves
the norm of an integral column and the nonvanishing
of any rational column.

[Construct a balanced associate by bounded search](Local/RationalBalancedGenerator.lean).
Given nonzero integral `a` in the field case, the
program returns an integral unit `u` and its inverse.
The associate `b = au` satisfies `N(b) = N(a)` and
`‖b‖^d ≤ C^d·N(b)` for `C = (1+KJ)^S` independent of `a`.

[Test an integral column V for absolute norm one](Local/RationalUnitTest.lean).
The test succeeds exactly when the explicit
column `R(V)♯e` is an integral right inverse.

[Enumerate integral units by centered words](Local/RationalUnitWord.lean),
replacing failed tests by the identity. The first
`(2H+1)^d` outputs include every integral unit of
height at most `H` up to entrywise equality.

[Cover every balanced associate of a nonzero column](Local/RationalBalancedCoverage.lean)
by using `U = (1+(K+1)·C·K)^d` as the search radius.
If both columns are balanced, any integral unit
connecting them has height at most `U`.

[Compare integral columns by signed coordinates](Matrices/RationalColumnComparison.lean).
Since each denominator is one, the signed numerators
give the values. A common positive factor preserves
and reflects each coordinate comparison.

[Use lexicographic order on the signed entries](Matrices/RationalColumnLex.lean).
Theorem `column_antisymm` gives matrix equality
from comparisons in both directions. Use
`column_congr` to change representatives.

[Cancel a common positive factor](Matrices/RationalColumnLexScale.lean) from prefix agreement
with `agree_scale_iff` and from lexicographic comparisons
with `lex_scale_iff`.

[Compare balance before and after positive dilation](Local/RationalBalancedScaling.lean).
Both sides acquire the factor `q^d`. The equivalence
also holds after multiplying by a fixed integral column.

[Form a fixed list of trials](Local/RationalBalancedSelection.lean) by multiplying
each input column by the enumerated units.
The trials preserve integrality, and balance
respects entrywise equality of integral columns.

[Test a column against its balanced trials](Local/RationalSelectionTest.lean).
Use `selected_at` to compare a selected input
with any balanced trial in range. Nonvanishing
is a separate condition.

[Cancel positive integer dilation from selection](Local/RationalSelectionDilation.lean).
Use `selected_dilation_iff` when a column represents
`qX` entrywise and `selected_scale_iff` for direct
scaling. At `q = 1` this gives `selected_congr`.

[Prove uniqueness among selected associates](Local/RationalSelectionUnique.lean).
Applying the comparison in both directions
gives `selected_unique`, which proves matrix equality
for selected associates.

[Compute the balance test](Local/RationalBalanceBit.lean) with `balancedBit`.
The result is zero or one, with one exactly
when `‖X‖^d ≤ C^d·N(X)`.

[Keep every balanced trial](Local/RationalBalancedCandidate.lean) and use the identity
as multiplier for each failed trial. From balanced
integral input this always produces a balanced
associate.

[Apply the signed lexicographic minimum to the list](Local/RationalCandidateFamily.lean).
The term `candidateIndex` returns an index in range
and `minimum` is its column. Theorem `candidate_le`
compares it with any listed candidate.

[Compare the minimum with every balanced associate](Local/RationalLeastAssociate.lean).
Each occurs as a balanced trial and is retained at that
index. The term `minimumUnit` supplies a multiplier
realizing the minimum.

[Verify the minimum against its own trials](Local/RationalChosenAssociate.lean).
Composing the minimizing unit with a trial unit
produces another integral unit. This lets
`minimum_selected` use the comparison with
all balanced associates of the original input.

[Select a representative of any nonzero integral column](Local/RationalSelectedGenerator.lean)
in the field case. Balance first and then minimize.
The term `generatorUnit` gives the combined multiplier,
and `selected_generator` verifies its inverse, the
unchanged norm and the selection test.

[Compute a bit for each trial](Local/RationalPassesBit.lean).
An unbalanced trial contributes one. A balanced
trial contributes the signed lexicographic
comparison with the input.

[Decide selection by a finite product](Local/RationalSelectedBit.lean).
The theorem `selectedBit_iff` identifies the
computed indicator with the bounded formula
for selection.

[Identify the representative of a nonzero integral column](Local/RationalRepresentativeUnique.lean)
by checking that an associate passes selection at the
uniform balance bound. Theorem `representative_fixed`
covers inputs already selected.

[Transport the representative under units and dilation](Local/RationalRepresentativeAction.lean).
For nonzero integral inputs, multiplying by an integral
unit preserves the representative. Multiplying by a
positive integer scales the representative by the same
factor. Both statements use entrywise equality.

[Read affine coordinates of integral columns](Matrices/RationalColumnAffineCoordinates.lean).
The coordinate reader preserves addition. For any
integral column representing `P + iQ`, it returns
`Pⱼ + iQⱼ` at index `j`.

[Replace the maximum in the balance test](Local/RationalBalancedCoordinates.lean) by a
bound on each absolute coordinate raised to the power
`d`. For `d ≥ 1`, the coordinate tests are equivalent
to the balance predicate and to its bit being one.

[Obtain coordinate difference tables for an integral line](Local/RationalIntegralLine.lean).
An `IntegralLine` supplies integral columns that agree
entrywise with `P + iQ` for `i ≤ N`. Every signed
coordinate then has a difference table of order one.

[Read the norm from a signed difference table](Local/RationalLineNormTable.lean).
Expand the determinant of multiplication by `P + iQ`.
The resulting table has order `d`. For an integral
basis, its zeroth row gives the column norm after
taking the absolute value.

[Track one coordinate of the balance test](Local/RationalBalanceComparison.lean).
Compare the absolute value of an affine power with
`C^d` times the absolute determinant. The comparison
changes at most `4d` times along the line.

[Bound the variation of the balance bit](Local/RationalBalanceVariation.lean).
The `d` coordinate tests together give a bound of
`4d²` in positive dimension. This bound is independent
of the length of the line and the balance constant.

[Multiply an integral line by a fixed integral column](Local/RationalIntegralLineAction.lean).
For an integral basis the new origin is `PV` and the
new direction is `QV`. The formula holds entrywise for
every representation of the input line.

[Bound the changes of one trial](Local/RationalTrialVariation.lean).
An integral fallback `e` ensures that all trial
multipliers are integral. With integral basis matrices
and positive dimension, the balance guard and affine
coordinates give `trialCost(d) = 4d² + 2d`.

[Form the product of the trial bits](Local/RationalTrialProduct.lean).
The bound for one trial applies to each column.
Taking the product across each row gives the factor
used in selection, with variation bounded by
`trialCost(d) · trials(d,D,C)`.

[Bound the variation of the selection bit](Local/RationalSelectionVariation.lean).
Add the bound for balance to that for the trial product.
The closed iPRA derivation `selection_variation` gives
`4d² + (4d² + 2d) · trials(d,D,C)` along `P + iQ`.
It assumes positive dimension and integrality of the
basis matrices and the columns `e, P, Q`.

[Check when the norm vanishes](Local/RationalZeroNorm.lean).
With integral basis matrices in positive dimension,
an integral zero column has norm zero by scaling.
For a nonzero balanced column, the height inequality
forces the norm to be positive.

[Choose a finite box for selected columns](Local/RationalSelectedSupport.lean).
Take any `R` with `t ≤ R^d` in positive dimension.
A selected integral column of norm at most `t` is
recovered from its index in a box of radius at least
`C·R`, including when `t = 0`.

[Restrict selection to positive norm at most t](Local/RationalOrbitCutoff.lean).
The lower cutoff excludes exactly the zero column
among selected integral columns in positive dimension
with integral basis matrices. The same box bound
applies to every accepted column.

[Estimate the additional variation from the cutoffs](Local/RationalSelectedCutoff.lean).
The upper bound on the norm and the exclusion of zero
each contribute at most `2d` changes. This gives
`orbitCost(d,D,C) = selectionCost(d,D,C) + 4d`.

[Compare counts at two offsets in iPRA](Local/RationalSelectedProgressions.lean).
For `d ≥ 1`, integral basis matrices and integral columns
`e,P,Q`, the variation bound applies to every prefix.
Counts at `qi + r` and `qi + s` for `i < L` differ by at
most `orbitCost(d,D,C)` whenever `r,s ≤ q`.

[Use rational algebra hypotheses under negative translation](Local/RationalRetainedAlgebra.lean).
Matrix equality and the rational algebra predicates,
including the commutative case, belong to the retained
fragment. Their translations are provably equivalent
to the original formulas in iPRA.

[Transport the selection bit under dilation](Local/RationalSelectedBitDilation.lean).
For a rational algebra with integral basis matrices
and identity, the bit is invariant under positive
integer scaling and entrywise equality of integral
columns.

[Dilate the column and its cutoff together](Local/RationalOrbitDilation.lean).
Scale the column by a positive integer `q` and the
norm threshold by `q^d`. The combined bit is unchanged
and can be substituted directly in finite sums.

[Apply the cutoff test to a translated grid](Local/RationalOrbitGrid.lean).
Subtract the integral center from each digit column.
Following an affine coordinate line through one extra
endpoint gives the line bound `orbitCost(d,D,C)`
without wrapping the digits.

[Recover the coarse test on the zero residue class](Local/RationalOrbitCoarse.lean).
In radix `Lq`, the fine word with all residues zero
represents the scaled coarse column. With center `qZ`
and threshold `q^d·t`, its bit agrees with the one
in radix `L` at center `Z` and threshold `t`.

[Compare the accepted count with a single coset](Local/RationalOrbitCosetCounts.lean).
For an integral matrix of absolute determinant `c > 0`,
use the variation bound on the unrestricted test.
The full count on the translated box of side `Lc`
and `c` times the coset count differ by at most
`c^d · d · L^(d−1) · orbitCost(d,D,C)`.

[Compare two boxes related by dilation](Local/RationalOrbitDilationCounts.lean).
The zero residue class of the fine grid gives the
coarse count exactly. Comparing it with the full
fine grid yields the error bound
`q^d · d · L^(d−1) · orbitCost(d,D,C)`
when the cutoff scales by `q^d`.

[Distinguish the words of a centered box](Local/RationalCenteredInjection.lean).
Decoding followed by indexing returns every word
in range. The index respects entrywise equality of
integral columns, even outside the box. This proves
injectivity of decoding on the bounded interval.

[Identify the word count with the centered box count](Local/RationalOrbitWords.lean).
For `t ≤ R^d` and radius `H ≥ C·R`, the index of an
accepted integral column passes the test and decodes
to that column. No other word in range does so.

[Compute the index of a unit orbit](Local/RationalOrbitIndex.lean).
In the field case, take the centered index of the
selected representative. For norm at most `t ≤ R^d`,
the radius condition `H ≥ balanceBound(d,D,e)·R`
ensures acceptance for a nonzero integral input.
Uniqueness among accepted words for its associates
requires no lower bound on the box radius.

[Recover a word from its translated digit column](Local/RationalDigitInjection.lean).
For a positive radix `b`, decoding is injective below
`b^d`. Subtracting a common rational center preserves
this property, even when the center is nonintegral.

[Widen the box while keeping its center fixed](Local/RationalWidenedBox.lean).
The map `widen` copies the digits to radix `A ≥ 2H + 1`.
Its output lies below `A^d` and represents the original
column after subtracting the center. The reverse map
`narrow` computes the centered index of a grid point.

[Transfer accepted indices in both directions](Local/RationalOrbitWidening.lean).
Widening preserves acceptance and has a left inverse
on accepted words. In positive dimension, if
`t ≤ R^d` and `H ≥ C·R`, the centered box contains
all accepted columns. Narrowing then gives the inverse
for every accepted index of the wider grid.

[Evaluate the two maps between boxes](Local/RationalOrbitMaps.lean).
The programs `widenOn` and `narrowOn` take a word
index and a parameter for the box data. Their
evaluation rules give `widen` and `narrow` directly.

[Prove equality of counts for a wider grid](Local/RationalWidenedCount.lean).
For `d ≥ 1`, `t ≤ R^d` and `H ≥ C·R`, the centered
count at radius `H` is unchanged if the side length
increases while the center stays fixed. Inverse maps
on the accepted words give a closed iPRA proof.

[Scale the center with the radius](Local/RationalCenterDilation.lean).
Multiplying the original center by `q` gives the
center column at radius `qH`. For `q ≥ 1` the
required side length satisfies `2qH + 1 ≤ (2H + 1)q`.

[Change the radius of a centered word](Local/RationalOrbitRecenter.lean).
For `d ≥ 1` and `t ≤ R^d`, only the destination
radius must satisfy `J ≥ C·R` to transfer an accepted
word and recover it on return. The initial radius
can be larger or smaller than `J`.

[Compare two sufficient radii](Local/RationalOrbitChange.lean).
For a fixed cutoff `t`, the two centered boxes may use
different bounds `t ≤ R^d` and `t ≤ S^d`. If the radii
are at least `C·R` and `C·S` respectively, recentering
matches the accepted words in both directions.

[Define the orbit count at radius C(t + 1)](Local/RationalOrbitRadius.lean).
In positive dimension, `t ≤ (t + 1)^d` makes this
radius sufficient for every cutoff. A bound
`t ≤ R^d` also gives `q^d·t ≤ (qR)^d`.

[Evaluate the count at a convenient radius](Local/RationalOrbitCount.lean).
A proof of `t ≤ R^d` permits any `H ≥ C·R`.
Use `orbit_count_at` at a model point or `orbit_count`
for the closed iPRA derivation.

[Pass to a dilated grid with an asymmetric upper edge](Local/RationalOrbitLarger.lean).
For `q ≥ 1`, compare the centered side `2qH + 1` with
`q(2H + 1)` at the same center. If `t ≤ R^d` and
`C·R ≤ qH`, both grids give the canonical count.

[Estimate the change under scaling the cutoff](Local/RationalOrbitScaling.lean).
For `q ≥ 1` and `t ≤ R^d`, the count at `q^d·t`
differs from `q^d` times the count at `t` by at most
`q^d · d · (2C·R + 1)^(d−1) · orbitCost(d,D,C)`.
The auxiliary radius enters only the error bound.

[Recover an integral quotient](Local/RationalPrincipalMembership.lean).
For a generator `X` of positive norm, `principalMem`
tests whether an integral column `Y` lies in the
zero coset of the regular matrix of `X`. A successful
test supplies a quotient `V` with `XV = Y`.

[Recognize generators of the same principal ideal](Local/RationalPrincipalEquality.lean).
For generators of positive norm, mutual membership
gives equal norms. One membership test together with
that equality makes the quotient a unit. A unit and
its inverse give both memberships.

[Assign accepted words to principal ideals](Local/RationalPrincipalIndex.lean).
With the prescribed balance bound and a box containing
the cutoff, the index of a nonzero integral generator
gives an accepted word for its ideal. Uniqueness follows
from mutual membership, unit association and injectivity
of the centered decoder.

[Compare the canonical count with a coset count](Local/RationalOrbitCosetScale.lean).
For a sublattice of index `c > 0`, take `t ≤ R^d`
and `C·R ≤ cH`. The discrepancy between the full
count and `c` times the count in the prescribed coset
is at most `c^d · d · (2H + 1)^(d−1) · orbitCost(d,D,C)`.

[Prove monotonicity of the orbit count](Local/RationalOrbitIncreasing.lean).
For `s ≤ t` use the box for the larger cutoff
at both thresholds. Summing the pointwise inequality
for the bits gives the comparison of canonical counts.

[Separate the threshold factor in the dilation error](Local/RationalOrbitSurface.lean).
At each positive threshold `v`, use the integer dth
root plus one to choose the radius. This gives
`orbitSurface(d,D,C) · surface(v,d)` as the error
coefficient for every positive dilation factor.

[Keep the individual counts in a coset partition](Local/RationalOrbitPartition.lean).
Assume `t ≤ R^d` and `C·R ≤ cH` for a sublattice of
index `c`. The canonical count is a sum of `c` terms,
each within `blockError` of the prescribed coset count.
Use `orbit_partition_le` to enlarge that bound.

[Control all lattice indices up to B](Local/RationalOrbitSublattice.lean).
The partition at `cv` and the dilation estimates at
`v` and `cv` compare one coset at `cv` with the full
count at `v`. For `1 ≤ c ≤ B` and `v,d ≥ 1`, the
bound is `(1 + 2^(d−1) + B^(d−1))` times
`orbitSurface(d,D,C) · surface(v,d)`.
Use `rescaled_discrepancy` at a model point or
`rescaled_discrepancy_closed` for `rescaledBound` in iPRA.

[Use a matrix factorization to prove membership](Local/RationalLatticeMembership.lean).
For `G = AR`, the identity `GV = A(RV)` supplies
the integral preimage. The zero coset test respects
entrywise equality of integral columns. Absolute
determinants give `weight(G) = weight(A)·weight(R)`.

[Compute the relative size](Local/RationalRelativeSize.lean).
For an integral factorization of the regular matrix
as `AR`, the norm divided by `weight(A) ≥ 1` equals
`weight(R)`. Thus testing the relative size against
`v` amounts to comparing the norm with `weight(A)·v`.

[Preserve lattice membership when selecting a generator](Local/RationalRelativeOrbit.lean).
For a nonzero integral generator in the field case,
an integral factorization through `A` puts the chosen
associate in its lattice. With a sufficient radius the
decoded word preserves the principal ideal and the
relative size.

[Restrict the orbit test to lattice members](Local/RationalOrbitMember.lean).
Use `memberGrid_iff` to split acceptance into the
orbit bit and the membership test. Summing these
bits gives the count for the zero coset.

[Check inclusion of principal ideals on generators](Local/RationalPrincipalInclusion.lean).
Compose quotients to transfer membership along an
inclusion. For two generators of positive norm,
mutual membership gives identical membership tests
on arbitrary integral columns. Conversely, it suffices
to compare the tests on the two generators.

[Read a point in the lattice membership grid](Local/RationalMemberPoint.lean).
For index `c ≥ 1`, use side `c(2H + 1)` and
subtract `cH` in each coordinate. The decoder
is injective on words in range and agrees with
the centered decoder on widened words.

[Compare accepted generators of one principal ideal](Local/RationalPrincipalTransfer.lean).
The membership test respects entrywise equality.
Conversely, in the field case with bounded integral
presentation, accepted generators of the same
principal ideal agree entrywise.

[Locate one accepted index for a principal ideal](Local/RationalMemberIndex.lean).
Widen the centered index of the selected associate.
Given the integral factorization and radius bounds,
the resulting word contributes to the zero coset sum
and preserves relative size. Injectivity of decoding
gives uniqueness among accepted words for the ideal.

[Enumerate the rows counted in the zero coset](Local/RationalRescaledRows.lean).
The integer root radius `C·(root(v,d) + 1)` supplies
the size estimate needed for `row_index`. Use
`row_spec` to recover the selected lattice member,
`row_size` with an integral factorization to bound
its relative size, and `row_unique` to compare two
accepted rows representing the same ideal.

[Construct a short nonzero lattice member](Local/RationalShortMember.lean).
Use the absolute determinant of a nonsingular
integral matrix `A` as the first factor in the
short multiple construction and one as the second.
This bounds the dth power of the height by the index.

[Bound the index ratio for a short member](Local/RationalShortIndex.lean).
The height estimate gives a norm bound of
`weight(A) · (d²D)^d`. In the field case an integral
factorization through `A` makes the quotient exact
and positive. Its upper bound depends only on
`d` and the bound `D` on the basis entries.

[Transfer a matrix factorization using the signed adjugate](Local/RationalAdjugateTransfer.lean).
For nonsingular integral `R`, multiply `AR = G` on
the right by `adj(R)` to obtain `weight(R)·A`.
An index bound of `B` on `R` gives the bound
`B^(d−1)` for the adjugate in positive dimension.

[Reduce to a lattice with a uniform index bound](Local/RationalClassReduction.lean).
In the field case, assume an integral factorization
`AR = regRep(X)` for the short member `X`. The signed
adjugate of `R` gives a homothetic lattice of index
at most `((d²D)^d)^(d−1)`. The theorem expresses
the relation by a matrix equality.

[Recover an adjugate lattice from residue data](Local/RationalLevelResidue.lean).
Use the positive absolute determinant `b` and a key
below `b^(d²)` for the entries of `R` modulo `b`.
The decoded kernel and the signed adjugate generate
the same lattice. For `d ≥ 1`, its index is `b^(d−1)`.

[Use a single bounded address](Local/RationalLatticeAddress.lean).
For `1 ≤ b ≤ C` the address is the residue key
times `C` plus `b − 1`. The decoder recovers
the encoded basis. With positive `C`, even an
arbitrary address yields an integral matrix with
absolute determinant between one and `C^d`.

[Compare lattices by two changes of generators](Local/RationalLatticeSpan.lean).
The relations `AU = B` and `BV = A` with integral
`U,V` persist under common left multiplication.
For nonsingular integral bases, use these relations
to transfer membership of integral columns.

[Read the exact index at a matrix address](Local/RationalDecodedLattice.lean).
When the address comes from an integral matrix
`R` with `1 ≤ weight(R) ≤ C` and `d ≥ 1`,
the decoded basis has index `weight(R)^(d−1)`
and generates the lattice of the signed adjugate.

[Search a bounded list of lattices](Local/RationalClassSearch.lean).
For a short member with the required integral
factorization in the field case, `class_address`
locates a homothetic lattice at an address below
`C·(C^d)^d` with `C = (d²D)^d`. Only this candidate
needs the sharper index bound `C^(d−1)`.

[Assemble an integral matrix factorization](Local/RationalLatticeFactor.lean).
For a full integral lattice with basis matrix `A`,
test the columns of `G` for membership. Theorem
`factor_of_columns` proves that `R = A⁻¹G` is
integral and `AR = G`, also for rectangular `G`.

[Use the images of named integral columns](Local/RationalLatticeImageTest.lean).
At a model point, the standard basis vectors give
the named column tests. Use `columnsIn_iff` to
combine them and `factor_of_images` to recover
the integral matrix of preimages.

[Check lattice stability by d² membership tests](Local/RationalStableLattice.lean).
For each basis action, check the images of all
lattice generators. The integral factorization
then gives its action in lattice coordinates and
extends membership to every lattice member.

[Compute the coordinates of multiplication by a member](Local/RationalIdealProducts.lean).
In the commutative case the basis tests imply that
each column of `regRep(X)` belongs to the lattice.
The program `idealCoordinates` supplies an integral
factorization through `A`, proving closure under
multiplication by all integral columns.

[Find a bounded representative of a full stable lattice](Local/RationalIdealAddress.lean).
In the field case, `short_factor` computes the data
needed by `class_address`. For `C = (d²D)^d` the
program `idealAddress` returns an address below
`C·(C^d)^d`. The decoded lattice is homothetic to
the input and has index at most `C^(d−1)`.

[Transport an action along a lattice equality](Local/RationalLatticeActionTransfer.lean).
Given `AT = GA` with integral `T`, use the two
changes of generators between `LB` and `bA`.
If `L` commutes with `G` and is nonsingular, cancel
it to obtain the integral action on `B`.

[Check columns using a given integral factor](Local/RationalLatticeFactorTest.lean).
For a nonsingular integral matrix `A` in positive
dimension, `columns_of_factor` derives `columnsIn`
from `AT = G` with integral `G,T`. It complements
`factor_of_columns`.

[Evaluate column inclusion by a bit](Local/RationalLatticeFactorBit.lean).
Use `columnsBit_iff` to pass between the computed
value one and the bounded membership formula,
including when the family of columns is empty.

[Filter decoded lattices for stability and index](Local/RationalIdealBit.lean).
The predicate `listed` requires all the basis actions
to preserve the lattice and the absolute determinant
to be at most `classBound(d,D)`. Theorem
`idealBit_iff` verifies the filter at each address.

[Carry stability to a homothetic lattice](Local/RationalIdealTransfer.lean).
Multiplication by a positive-norm element is
nonsingular and commutes with each basis action
in a commutative algebra. Use `transfer_basis_action`
for one action or `transfer_stable` for all of them.

[List bounded representatives of integral ideals](Local/RationalIdealList.lean).
Use `ideal_entry` for integrality, positive index,
stability and the index bound at a passing address.
In the field case, `ideal_list` supplies a passing
address and witnesses the homothety from a given
full stable lattice.

[Recognize equality at equal index](Local/RationalLatticeIndexEquality.lean).
Use `sameLattice_of_index` to deduce equality from
one inclusion at a common positive index. Recover
the index equality from two changes of generators
with `sameLattice_weight` or from the two inclusions
of full lattices with `mutual_columns_weight`.

[Normalize a lattice homothety](Local/RationalHomothetyNormalization.lean).
The term `homothetyNumerator` uses the reverse
change of generators, an adjugate and the unit.
Use `normalize_homothety` to fix the denominator
at the index of the source lattice while retaining
both changes of generators.

[Combine witnesses for lattice equality](Local/RationalLatticeComposition.lean).
Use `sameLattice_trans` to compose two witnessed
equalities, `sameLattice_left` to replace a matrix
by an entrywise equal one and `sameLattice_scale`
for a common dilation.

[Calculate the norm of a normalized multiplier](Local/RationalHomothetyNorm.lean).
Use `multiplied_weight` and `target_weight` to
compute the two absolute determinants. In positive
dimension, `homothety_norm` recovers `targetNorm`
from a witnessed equality of the lattices.

[Verify a multiplier by its norm and one inclusion](Local/RationalHomothetyTest.lean).
Use `multiplierBit_iff` to interpret the computed bit,
`multiplier_of_span` to prove that a known multiplier
passes and `span_of_multiplier` to recover explicit
changes of generators after a successful test.

[Compute the action on lattice generators](Local/RationalIdealUnitAction.lean).
For a full stable lattice `B` use `ideal_action` to
obtain the integral matrix expressing an integral
multiple of each column in the generators of `B`.
Apply `ideal_unit_action` to an inverse pair for
equality of the original lattice and its image.

[Replace a homothety multiplier by an associate](Local/RationalHomothetyAssociate.lean).
Theorem `multiplied_associate` gives explicit
changes of generators between the two images of
a full stable lattice. Use `homothety_associate`
to keep the target fixed.

[Bound the search for a multiplier](Local/RationalHomothetyWitness.lean).
For a stable source lattice and a given homothety,
`homothety_witness` computes an index below
`count d H` whose decoded column passes the test.
Here `H` is `multiplierRadius e d D A B`.

[Search for a homothety](Local/RationalHomothetySearch.lean).
Use `homothetyBit_of_span` to prove that the
primitive recursive decision accepts a given
homothety from a stable source in a field. For
a positive decision, `homothetyBit_spec` gives the
multiplier, its norm and explicit changes of
generators without a stability assumption.

[Start a chain of homotheties](Local/RationalHomothetyIdentity.lean).
Use `homothety_refl` with scalar one.
The lemmas `unit_live` and `product_live` give
the nonvanishing proofs needed for the unit in
positive dimension and for products in a field.

[Construct the reverse multiplier](Local/RationalHomothetyReverse.lean).
Use `homothety_reverse_span` for the reversed
lattice relation. With integral basis matrices,
unit and multiplier, positive dimension, scalar
and norm, `homothety_reverse` also certifies
integrality and nonvanishing of the result.

[Compose lattice homotheties](Local/RationalHomothetyComposition.lean).
Use `multiplied_product` to read multiplication
by `XY` as successive actions by `Y` and then
`X`. Theorem `homothety_trans` composes both
changes of generators and multiplies the scalars.

[Use the order and full ideal hypotheses](Local/RationalIdealData.lean).
Apply `fullIdeal_of_entry` to a passing address.
For an integral member `X` of a full ideal,
`fullIdeal_factor` expresses the regular matrix
of `X` in ideal coordinates. Use `equivalent_of_span`
for the decision bit given a homothety.

[Use equivalence of full ideals](Local/RationalIdealEquivalence.lean).
For the relation `homothetyBit E e d D A B = 1`,
apply `equivalent_refl`, `equivalent_symm` and
`equivalent_trans` with the order data and the
full ideal hypotheses.

[Compute a class address](Local/RationalIdealClassSearch.lean).
Use `classIndex_spec` to obtain the search bound
and both successful tests at `classIndex`.
Theorem `classIndex_le` compares this address
with any address representing the same ideal
up to homothety.

[Compare class addresses](Local/RationalIdealClassIndex.lean).
Use `classIndex_eq` to pass from a successful
homothety test to equal addresses and
`equivalent_of_classIndex` for the converse.
Theorem `classIndex_fixed` gives the address
of the canonical representative.

[Enumerate classes without repetition](Local/RationalIdealClassList.lean).
Use `class_entry` to read the bounds and full ideal
at a retained address and `class_list` to find one
for a given full ideal. Theorem `classIndex_of_classBit`
identifies the address and `class_unique` excludes
two distinct addresses for a common class.

[Use rows of a full ideal](Local/RationalIdealRows.lean).
Theorems `ideal_relative_size` and `ideal_relative_exact`
compute the relative size and its product with
the ideal index. Use `ideal_row_size` for the size
bounds of an accepted row and `ideal_row_index` to
find a row from a nonzero ideal member within the
cutoff.

[Transfer an ideal member](Local/RationalHomothetyMember.lean).
Use `moveMember` with the reverse change of
generators. Theorem `move_member` proves integrality
and membership in the target ideal. It verifies
the product identity after clearing the denominator.

[Compare relative sizes under homothety](Local/RationalHomothetySize.lean).
Use `homothety_size_at` for an arbitrary positive
denominator and `homothety_size` for the normalized
denominator equal to the source index.

[Preserve right factors](Local/RationalPrincipalFactorTransfer.lean).
Use `right_factor_transfer` for the forward
implication with positive scalar and
`right_factor_reflect` for the reverse implication
with positive multiplier norm. In a field,
`image_live` proves that the image of a nonzero
element under a nonzero multiplier is nonzero.

[Transport principal ideal comparisons](Local/RationalHomothetyPrincipal.lean).
Use `homothety_divides` to compare membership
in principal ideals under a common multiplier
and denominator. For two nonzero members,
`homothety_principal` transports equality of
their principal ideals in both directions.

[Move members using the computed multiplier](Local/RationalIdealClassTransfer.lean).
For equivalent full ideals use `send_member`
for the size and product identities and
`send_principal` for equality of principal ideals.
Use `send_class_member` to start at the selected
class representative.

[Find a preimage in an equivalent ideal](Local/RationalHomothetyPreimage.lean).
Use `preimage_member` for an explicit change
of generators and `preimage_live` for a positive
denominator and nonzero target. For a successful
class test, `receive_member` also gives the
relative size of the computed preimage.

[Measure members in a larger ideal](Local/RationalSubidealSize.lean).
Apply `subideal_index` to the inclusion of
full ideals for the positive index factor.
Theorem `subideal_member` gives membership
in the larger ideal and the exact change in
relative size.

[Check membership after changing generators](Local/RationalSubidealMembership.lean).
Use `ideal_of_multiple` for one direction of
divisibility and `ideal_mem_iff` when the
principal ideals coincide. The lemma
`principal_relative_size` gives the corresponding
equality of relative sizes.

[Transfer across an inclusion of full ideals](Local/RationalSubidealTransfer.lean).
Theorems `send_receive` and `receive_send` recover
the original nonzero member up to column equality.
Use `subideal_image` for the size of its image
in the ambient ideal and `subideal_preimage`
to recover a source member from a subideal member.

[Move a principal ideal comparison](Local/RationalPrincipalChain.lean).
Use `samePrincipal_symm` and `samePrincipal_trans`
to combine comparisons. Apply `member_compare`
to switch between an image in the target ideal
and a preimage in the source ideal.

[Locate members by principal ideal](Local/RationalIdealBlock.lean).
Read membership and size bounds from `block_spec`.
The term `locate` returns the index verified by
`block_find`. Use `block_unique` for two occupied
rows whose values generate the same principal
ideal.

[Map a row into the ambient block](Local/RationalSubidealRowImage.lean).
Use `push_row` under the scaled size bound to
prove occupancy at `pushRow`, membership of its
value in the subideal and the exact size formula.

[Recover a source row](Local/RationalSubidealRowPreimage.lean).
Use `pull_row` with an occupied ambient row and
a proof that its value belongs to the subideal.
It certifies occupancy at `pullRow`, identifies
the principal ideal and gives the size equation.

[Recover the original row index](Local/RationalSubidealRowInverse.lean).
Apply `pull_push` to a source row satisfying the
scaled cutoff. Apply `push_pull` to an occupied
ambient row with value in the subideal to recover
both the scaled bound and the original index.

[Recognize a congruence kernel](Local/RationalLevelWitness.lean).
Use `level_full` for integrality and positive
index of the computed basis, `level_witness`
for the quotient column and `level_member`
to prove membership from the equation.

[Combine members of a lattice](Local/RationalIdealClosure.lean).
Use `ideal_add` and `ideal_scale` for full integral
lattices. With the order and full ideal hypotheses,
`ideal_left` also handles multiplication on the
left by an integral element.

[Read membership in a product lattice](Local/RationalLatticeChain.lean).
Apply `chain_full` to the product basis and
`chain_member` to its members. For the reverse
step, `member_of_chain` takes a factorization
`X = AY` with `Y` in the lattice of `K`.

[Construct a sublattice of a full ideal](Local/RationalIdealKernel.lean).
Use `action_data` and `action_coords` to compute
the action on lattice coordinates. Apply
`kernel_data` for integrality, positive index
and inclusion of `idealKernel` in the given ideal.

[Solve the multiplication congruence](Local/RationalIdealKernelTest.lean).
Use `kernel_image` to certify membership in the
ambient ideal and the quotient `kernelValue`.
For the converse, `kernel_member` accepts any
integral solution of `TX = mY` inside the ideal.

[Multiply a congruence witness](Local/RationalMultiplierScale.lean).
Use `scale_product` in a commutative algebra
to multiply both the input and the quotient
by the same element.

[Multiply a kernel member](Local/RationalIdealKernelStability.lean).
Apply `kernel_left` with an integral element of
the order. It proves membership of the product
in the same kernel.

[Transfer a scaled product equation](Local/RationalMultiplierExchange.lean).
Use `exchange` with positive denominator or
`exchange_reflect` with positive multiplier norm.
Both allow any natural scale `m`, including zero.

[Check the full ideal criterion](Local/RationalIdealCriterion.lean).
Theorem `action_column_of_product` converts
membership of one product to membership of
an action column. Apply `kernel_full` to the
kernel for an integral multiplier and positive
modulus in a full ideal.

[Transfer a kernel test](Local/RationalIdealKernelTransfer.lean).
Apply `kernel_transfer` with a homothety and
corresponding members. For the computed map
`sendMember`, use `send_kernel` directly after
a positive homothety test.

[Produce a summand in a kernel](Local/RationalComaximalSplit.lean).
Use `split_product` for a decomposition of the
unit and `kernel_multiple` for the kernel test
on a multiple of an ideal member.

[Restrict a kernel to a subideal](Local/RationalIdealKernelIntersection.lean).
Use `kernel_mono` to pass to the larger ideal.
Apply `kernel_intersection` when the member
and computed quotient both lie in a second
kernel. Use `kernel_value_subideal` to deduce
the quotient condition from membership in
the restricted kernel.

[Apply two kernel tests in succession](Local/RationalComaximalKernels.lean).
Given `separates`, apply `kernel_both` to
combine the two memberships. For a member of
the first kernel, `kernel_restrict_iff` lets
you check the second condition in the original
ideal or inside the first kernel.

[Compare an earlier test across a row map](Local/RationalSubidealEarlier.lean).
Apply `push_earlier` with `separates`, a homothety
to the first kernel and the scaled cutoff bound.
It equates the second kernel test on the source
row with the test at `pushRow` in the ambient
ideal.

[Prove the forward inclusion](Local/RationalKernelImageColumns.lean).
Use `scale_positive` to retain positive index
and `member_of_scale` to scale a member and
its lattice together. Theorems
`kernel_image_member` and `kernel_columns`
treat one integral image and the image of all
source kernel generators, respectively.

[Prove the reverse inclusion](Local/RationalKernelPreimageColumns.lean).
Use `kernel_preimage_columns` to show that
the scaled target kernel lies in the image of
the source kernel.

[Transfer equivalence to the kernels](Local/RationalKernelHomothety.lean).
Use `kernel_homothety` when given an integral
multiplier, positive denominator and explicit
changes of generators. Use `kernel_equivalent`
directly on a positive homothety test.

[Compare the output for two class representatives](Local/RationalKernelDegree.lean).
Use `kernel_degree` for equality of the relative
indices under a successful homothety test.
From equal input class addresses, `kernel_class`
gives equal kernel class addresses and equal
values of `kernelDegree`.

[Handle a pair of multiplication kernels](Local/RationalPairedKernel.lean).
Use `kernel_scaled` for one kernel and
`paired_contains` for a pair whose multipliers
have product `mR`. Apply `paired_quotient` to
recover a quotient for the multiplier `R`.

[Deduce ideal membership from four multiples](Local/RationalIdealBezout.lean).
Supply `ideal_bezout` with the integral data in
`bezoutFour` and the four membership proofs in
the order `mX`, `TX`, `SX`, `RX`.

[Compare a dilation or a change of generators](Local/RationalIdealDilation.lean).
Use `dilation_full` and `dilation_class` for a
positive natural scale. Apply `class_of_columns`
when two full ideals contain each other’s generators.

[Test membership in the successive kernels](Local/RationalPairedKernelTest.lean).
Use `paired_dilation` for containment in the
dilated lattice or `paired_test` for both
directions. Supply the multiplier identity
and the four Bézout coefficients.

[Return to the original class](Local/RationalPairedKernelClass.lean).
Theorem `ideal_column` gives membership of
each generator in a full ideal. Use `paired_class`
to simplify the class address after taking
successive kernels under the product and Bézout
identities.

[Reverse a pair of multiplication tests](Local/RationalKernelPairSymmetry.lean).
Use `bezoutFour_swap` to exchange the middle
coefficients or `kernelPair_swap` to exchange the
full pair in a commutative algebra.

[Read a kernel address](Local/RationalKernelAddress.lean).
Theorem `kernel_address` gives the range bound,
class bit and homothety test at `kernelAddress`.
Apply `kernel_address_eq` to compute two steps
without selecting an intermediate representative.

[Use complementary address maps](Local/RationalKernelPermutation.lean).
Use `kernel_undo` for the order `S` then `T`.
Theorem `kernel_permutation` treats `T` then
`S` and also supplies the range and class bit
of the intermediate address. Apply
`kernel_injective` for injectivity on retained
addresses.

[Recover the opposite address](Local/RationalKernelSource.lean).
Apply `kernel_source` at a retained target or
`kernel_target` at a retained source. Each gives
a retained address, the inverse identity and
the homothety test for the row map.

[Find equal column residue keys](Local/RationalPowerCollision.lean).
Use `key_at` and `key_range` for evaluation
and the bound on the packed key. Theorem
`collision` verifies the indices computed
by `first` and `second`.

[Advance both powers](Local/RationalPowerShift.lean).
Theorem `advance` identifies the product code
for the shifted column. Use `shift_residue`
for the equality of the shifted residue keys.

[Pass from a collision to a doubled exponent](Local/RationalPowerRepeat.lean).
Use `repeat_gap` for any multiple of the gap.
When the gap is at least the starting exponent,
use `double_of_gap` to compare the key at that
gap with the key at twice the gap.

[Compute an exponent for one column](Local/RationalIdempotentExponent.lean).
The term `exponent` uses the two indices of
the collision. Theorem `double_residue` gives
the positive lower bound, the upper bound and
equality of the keys at `k` and `2k` for the
specified column.

[Factor a power in integral coordinates](Local/RationalPowerFactor.lean).
Use `power_factor` at positive exponents.
Theorems `integer_powerValue` and
`integer_powerFactor` certify integrality
of the power and its chosen factor.

[Compute the complementary factor](Local/RationalGeometricComplement.lean).
Use `integer_orbitSum` for a sum of powers of
an integral matrix. Theorem `integer_geometricFactor`
applies this to the regular matrix, and
`geometric_complement` gives the product identity.

[Read a modular identity from power columns](Local/RationalPowerResidue.lean).
Use `power_code_mul` for equality of the product
code with the power at the sum of the exponents.
Theorem `power_residue` constructs the integral
quotient from equality of the two residue keys.

[Obtain all three witnesses at once](Local/RationalIdempotentSplit.lean).
The term `splitExponent` chooses the power.
Theorem `idempotent_split` bounds that exponent
and proves integrality and the three identities
for the power, its complement and their product.

[Compute the degree of a congruence kernel](Local/RationalKernelCoordinateDegree.lean).
Use `action_weight` and `kernel_weight` for
the determinants in the chosen ideal basis.
Apply `kernel_divides_power` to prove that
`kernelDegree` divides `m^d`.

[Extract a norm divisible by the kernel degree](Local/RationalKernelNormDivisor.lean).
Use `action_solution` for the equation in ideal
coordinates and `kernel_divides_norm` for the
resulting divisibility of the absolute norm.

[Recognize a norm coprime to a modulus power](Local/RationalUnitResidueNorm.lean).
Use `norm_coprime_power` for integral data
`G = e + mX` and positive `m`. The exponent
is arbitrary, including zero.

[Read the determinant of successive kernels](Local/RationalPairedKernelVolume.lean).
Use `paired_volume` with a full ideal and
`kernelPair`. The order of restriction is
`S` first, then `T`.

[Compute the product of successive degrees](Local/RationalPairedKernelDegree.lean).
Use `kernel_volume` for one step. In
`paired_degrees` the first degree is taken
in the original ideal and the second in the
first kernel.

[Verify the norm certificate](Local/RationalKernelNormPair.lean).
Supply the six integral columns in `kernelNormPair`
and their four equations. For positive `m`,
`paired_norms` gives both the product identity
and coprimality with the remaining factor.

[Compare degrees across ideal classes](Local/RationalKernelDegreeGcd.lean).
Use `kernel_degree_gcd` with both `kernelPair`
and `kernelNormPair` to evaluate the degree.
Apply `kernel_degree_of_norm_pair` to two full
ideals, even when their class addresses differ.

[Interpret columns modulo provable equality](Matrices/RationalAlgebraQuotient.lean).
Use `sound` to bring a derivation of `matEq` into
the quotient. Use `derive` to recover an iPRA
proof in the original context.

[Apply commutative ring laws to column classes](Matrices/RationalAlgebraRing.lean).
The ring uses algebra multiplication and takes
the class of the distinguished column as its unit.

[Prove polynomial identities of column codes](Matrices/RationalAlgebraExpressions.lean).
Use `ipra_alg_expr c` for an unconditional identity.
When the proof also needs column equalities, use
`ipra_alg_expr c with [h, k]` and continue with
`rw` or `linear_combination`.

[Combine columns along complementary residues](Local/RationalIdempotentPatch.lean).
Use `patch_identity` for the exact error and
`patch_unit` to factor out a modulus M when
`Z(e − Z) = MR`. The integrality lemmas cover
the weighted sums and the correction factor.

[Combine integral solutions of SX = mY](Local/RationalKernelLink.lean).
Use `link_mul` for a common multiplier and
`link_add` for componentwise addition.
Use `link_blend` for two integral coefficients.

[Form an integral combination in a kernel](Local/RationalKernelPencil.lean).
Apply `pencil_link` to `ST = mR` to compute the
quotient for `mX + TY`. Use `pencil_product` to
factor out m when pairing with a solution.

[Specify either endpoint after multiplication](Local/RationalKernelLinkFactors.lean).
Use `link_first` with `XP = Z` to obtain a
solution starting at Z. Use `link_second` with
`YP = W` to obtain one ending at W.

[Obtain a norm certificate by patching solutions](Local/RationalKernelLinkPatch.lean).
Apply `link_patch` to the two solutions for S
with complementary endpoints Z and W.
The correction to the unit is
`mF(B + C − 3e)` when `ZW = mF`.

[Read two solutions from a kernel pair](Local/RationalBezoutLinks.lean).
The four Bézout coefficients give a first input
and a second quotient that sum to the unit.
Both solutions have the same multiplier S.

[Construct a norm certificate from two solutions](Local/RationalKernelNormConstruction.lean).
Use `norm_pair_of_links` with first input U and
second quotient `e − U`. A finite power search
provides the factors for both solutions.

[Evaluate a kernel degree on any full ideal](Local/RationalUniformKernelDegree.lean).
Use `kernel_degree_formula` for the explicit gcd
and `kernel_degree_uniform` to change the ideal.
Both take the given kernel pair directly.

[Use the product formula on any two full ideals](Local/RationalComplementaryDegrees.lean).
Take the same ideal twice in `complementary_degrees`
to work in one basis. Apply `degree_at_class` to
an address whose class bit is one.

[Divide a product inside a full ideal](Local/RationalPairedKernelQuotient.lean).
Use `paired_kernel_quotient` with the pair
T and S, the equation SY = mV and the
membership of Z in the T kernel. It
returns YZ = mW with W in the ideal.

[Construct a product with a separate precision](Local/RationalKernelProductResidue.lean).
Use `generator_patch` with links SZ = mC
and SB = m(e − Z), and the splitting
Z(e − Z) = kF. The result is a
`kernelGenerators` certificate.

[Compute generators for a kernel pair](Local/RationalKernelGenerators.lean).
Apply `kernel_generators` with the order
data, the pair at modulus m and any positive
precision k. The formula includes both
links and the product certificate.

[Combine products without changing the precision](Local/RationalKernelGeneratorProduct.lean).
Use `product_residue_mul` on the two
`productResidue` proofs at a common k.
The resulting generator columns are XX′
and YY′ at modulus mm′.

[Start a presentation at the identity lattice](Local/RationalIdealPresentation.lean).
Use `order_presentation` with the order data
and positive k. Use `IdealPresentation.integral`
to obtain integrality of both columns in an
arbitrary presentation.

[Change the modulus of a quotient identity](Local/RationalHomothetyDivision.lean).
Use `homothety_division` on the two images
of ke and Z and their division equations.
Only the scalars b and m must be positive.

[Pass from an ideal to its kernel](Local/RationalPresentationKernel.lean).
Use `IdealPresentation.extend` with
explicit kernel generators. At positive
precision `IdealPresentation.kernel`
supplies them from the pair.

[Change the ideal representative](Local/RationalPresentationTransfer.lean).
Use `IdealPresentation.transport` with a
witness to uB = bA and positive b, or
`IdealPresentation.transfer` with the
homothety bit. Both require ke in B
and positive k.

[Check the product at precision m](Local/RationalProductResidueTest.lean).
Use `product_residue_test` for the explicit
quotient from matching keys modulo m².
Use `product_residue_key` in reverse.

[Replace the multiplier condition by a finite test](Local/RationalIdealPresentationTest.lean).
Apply `presentation_test_iff` to switch
between the `columnsBit` test on the basis
and quotient witnesses for every integral
ideal member.

[Change integral columns modulo m](Local/RationalIdealMemberResidue.lean).
For a full ideal containing me, apply
`member_of_residue` to preserve membership.
Use `product_key_congr` to change the
two factors of a product independently.

[Choose residue representatives of a presentation](Local/RationalPresentationResidue.lean).
Use `IdealPresentation.of_residue` when
both parameters equal m and me belongs
to the ideal. Supply integral replacements
and their key equalities modulo m².

[Recognize a presentation by a bounded formula](Local/RationalPresentationTrial.lean).
Use `presentationTrial_iff` for two integral
columns and a full ideal at positive m.
The three tests form `presentationTrial`.

[Search the bounded list of paired residues](Local/RationalPresentationSearch.lean).
Use `presentation_found` with a successful
word. Apply `presentation_found_trial` to
verify `presentationX` and `presentationY`
from the computed index.

[Use the computed presentation](Local/RationalPresentationWitness.lean).
Apply `presentation_witness` after a successful
search. If me belongs to the ideal, use
`presentationFound_iff` to equate success
with existence of a presentation at m.

[Use a common modulus for class representatives](Local/RationalClassPresentation.lean).
Obtain one from `class_modulus` or supply
a `ClassModulus` directly. Apply
`IdealPresentation.canonical` to prove
success and `class_presentation` to read
the computed witness.

[Propagate successful searches at fixed k](Local/RationalClassPresentationKernel.lean).
Use `presentation_principal` at the
principal address and `presentation_step`
with an active source address and a kernel
pair.

[Find coefficients for a kernel member](Local/RationalPresentationDecomposition.lean).
Use `presentation_decomposition` at
positive m with the product certificate
and a quotient U for YZ divided by m.

[Work with a binary ideal product](Local/RationalBinaryIdealProduct.lean).
Use `IdealProduct.mul` for a single product
and `IdealProduct.decompose` to recover two
summands. The `InIdeal` laws handle addition,
entrywise equality and multiplication by an
integral column.

[Multiply a presented ideal by a full ideal](Local/RationalPresentationProduct.lean).
Apply `IdealPresentation.product` with
me in the first ideal and both presentation
parameters equal to m. Use the kernel of
the test multiplier on the second ideal.

[Compare two constructions of a product](Local/RationalIdealProductClass.lean).
Use `IdealProduct.swap` to match the order
of factors and `IdealProduct.class_eq` to
identify the resulting class indices.
Use `columns_of_members` to convert inclusion
of members to a test on basis columns.

[Interchange two kernel membership tests](Local/RationalKernelInterchange.lean).
Apply `kernel_interchange` to an integral
member of the nested kernels. Swap the
multipliers and moduli to reverse the
implication.

[Exchange the order of two class shifts](Local/RationalKernelAddressCommutation.lean).
Apply `kernel_address_comm` at any active
address. To work from a full ideal A,
use `kernel_on_class` for the shift at
its class index.

[Multiply classes at a common modulus](Local/RationalClassMultiplication.lean).
Use `ClassPresentations.product` to read the
ideal behind `classTimes`. Apply
`ClassPresentations.active` for the resulting
address and `ClassPresentations.comm` to swap
the inputs.

[Calculate with products on active classes](Local/RationalClassMultiplicationLaws.lean).
Use `ClassPresentations.unit` for the
principal address, `ClassPresentations.shift`
for a kernel of positive modulus and
`ClassPresentations.assoc` to regroup three
factors.

[Test a witness for the product tags](Local/RationalClassProductTags.lean).
Read each tag using `productTag_at`. Use
`produces_product` to replace the two
output equations by one label equality.
Apply `label_congr` for equal addresses.

[Verify the local laws for product tags](Local/RationalClassProductCongruence.lean).
Prove `ProductCongruence` for active inputs.
Then apply `ProductCongruence.laws` with
the order data and class presentations
at the same modulus.

[Translate the product tag equations](Local/RationalClassProductTranslation.lean).
Use `shifted_product` to read a shift as
class multiplication. Apply
`ProductCongruence.translates` with the
order data, presentations and kernel pair.

[Verify congruence one tag at a time](Local/RationalClassTagCongruence.lean).
Prove `TagCongruence` for each program.
Use `product_congruence` at the common
presentation modulus for the joint image.

[Construct a kernel pair for the presentation](Local/RationalPresentationPair.lean).
Use `presentation_pair` at positive m
with a `productResidue` certificate whose
modulus and precision both equal m.

[Compute the weight from the test multiplier](Local/RationalPresentationWeight.lean).
Use `presentation_weight` for a full ideal
containing me. Its weight equals the kernel
degree of Y at the identity lattice.

[Use the index formulas for a presentation](Local/RationalPresentationIndex.lean).
Apply `IdealPresentation.index` to factor
m^d. Use `IdealPresentation.weight_product`
for the weight after multiplying by a full
ideal B.

[Compare relative sizes with element norms](Local/RationalPresentationCofactor.lean).
Use `cofactor_size` with the index equation,
product certificate and YZ = mU. Use
`cofactor_generator` at the chosen member X
to get the norm of G.

[Transfer members without changing size](Local/RationalRelativeSizeTransfer.lean).
Use `transfer_size` for `receiveMember` from
A to B and `send_size` for `sendMember` from
B to A after a successful homothety test.

[Compute the size of a product](Local/RationalRelativeSizeProduct.lean).
Apply `product_size` with the index equation
and the three membership proofs. The argument
only needs membership of this product in C.

[Read the two integers at an active class](Local/RationalClassRelativeSize.lean).
Use `ClassPresentations.norm_pair` for the
norm witness and `ClassPresentations.coprime`
for each factor at a divisor of the modulus.

[Find norm witnesses from class presentations](Local/RationalClassProductNorm.lean).
Use `norm_member` for an ideal member,
`norm_product_size` for two active classes
and `norm_index` for the index of a full ideal.
These are methods of `ClassPresentations`.

[Construct the norm for two input cofactors](Local/RationalClassNormComparison.lean).
Use `ClassPresentations.norm_factors` together
with `ClassPresentations.norm_product_size` to
compare the input and output cofactors after
multiplication by the same two sizes.

[Compare norm tags on coprime arguments](Local/RationalNormTag.lean).
Apply `NormTag.compare` when one multiplier
takes both inputs to integral norms. Apply
`NormTag.product` to the cofactors of active
classes at a presentation modulus divisible by r.

[Make a class tag from a norm tag](Local/RationalClassResidueTag.lean).
Use `classResidueTag_at` for the evaluation
rule and `NormTag.congruence` to supply
`ClassImage.TagCongruence`.

[Use a representative with coprime index](Local/RationalClassResidueIndex.lean).
Apply `NormTag.index` to any full ideal of
index coprime to r. Use `NormTag.kernel`
for a shift from the principal class
with degree coprime to r.

[Obtain an integral inverse modulo m](Local/RationalCoprimeNormSplit.lean).
Use `coprime_norm_split` for an integral
element with norm coprime to m. It supplies
both the inverse and the correction term,
including when m is one.

[Compare full ideals by their members](Local/RationalHomothetyByMembers.lean).
For `class_of_member_maps`, prove uB is
contained in rA and conversely by supplying
a partner for each individual member.

[Use a relative norm on elements](Local/RationalRelativeNorm.lean).
Supply the scaled product identity in
`RelativeNorm.link`. Use `RelativeNorm.mul`
for integral products and `RelativeNorm.scale_unit`
for positive scalar multiples of the unit.

[Test an ideal image](Local/RationalNormImage.lean).
Use `ScalesInto` to express tZ ∈ sL and
`NormImage.transfer` to extend the test from
element norms to all members. Theorem
`RelativeNorm.order` treats the two orders.

[Combine witnesses with a unit splitting](Local/RationalNormImageAlgebra.lean).
Use `transfer_quotient` to cancel the scale
and `combine_transfer` to obtain the witness
PW₁ + QW₂ for the desired product test.

[Split the image of the presentation](Local/RationalNormPresentation.lean).
Use `RelativeNorm.split` to obtain the scaled
product and the integral Bézout coefficients
at the target modulus m^n.

[Transfer a test with one factor fixed](Local/RationalNormImageTransfer.lean).
Apply `NormImage.transfer_factor` to an
ideal product and the image of its second
factor. Supply a member X of the first ideal
to obtain the multiplier tν(X).

[Take one kernel on a norm image](Local/RationalNormImageKernel.lean).
Use `NormImage.kernel` with the presentation
at m and membership of me in A. It produces
an image of AB from any given image J of B.

[Compare the classes of two norm images](Local/RationalNormImageHomothety.lean).
Use `NormImage.class_eq` with equality of
source class indices. In particular, any two
images of the same ideal have equal indices
in the target class list.

[Evaluate a class norm](Local/RationalClassNormProgram.lean).
Rewrite `normReader` with `normReader_at`.
Use `RelativeNorm.canonical` for the kernel
witness and `NormImage.address` to compare
with a supplied image of a representative.

[Apply the target kernel to a norm address](Local/RationalClassNormAction.lean).
Use `RelativeNorm.action` for a product
of active classes and `RelativeNorm.principal`
at the identity lattice.

[Preserve equality of norm addresses](Local/RationalClassNormCongruence.lean).
Use `RelativeNorm.congruence` with source
presentations. Add target presentations to
apply `RelativeNorm.multiplicative` for the
exact product formula.

[Calculate the degree for the second factor](Local/RationalCoprimeKernelDegree.lean).
Supply XY = mG and GP + mQ = e to
`coprime_kernel_pair`. Add coprimality of
the norm of G with m for `coprime_kernel_degree`.

[Compare kernel indices across orders](Local/RationalNormImageIndex.lean).
Use `RelativeNorm.image_index` with a
presentation and the dimension equation.
It compares the two kernels on the orders.

[Prove containment of a norm image](Local/RationalNormImageMembers.lean).
Use `RelativeNorm.presentation_image` for
the explicit kernel. Given containment of
the norms of members, use `NormImage.member`
for arbitrary image members or `NormImage.columns`
for the basis columns.

[Identify a candidate target class](Local/RationalNormImageLabel.lean).
Apply `RelativeNorm.label` with a presentation
of B, the dimension relation and membership of
me in B. Test element norms against J and
compare the original indices of J and B.

[Use a larger presentation modulus](Local/RationalClassModulusMultiple.lean).
Apply `class_modulus_mul` with a positive r.
With presentations at this modulus, use
`ClassPresentations.ideal` for any full ideal
of index dividing r.

[Use the index as the presentation modulus](Local/RationalKernelPresentationIndex.lean).
Apply `paired_presentation` to a kernel pair
on the order. It gives both the scaled unit
membership and the presentation at the index.

[Use the two norm tags together](Local/RationalNormTags.lean).
Form `OrderProgram.normTags` and apply
`RelativeNorm.product_congruence` with
a tag modulus dividing the presentation
modulus. Read the principal pair with
`RelativeNorm.unit_tags`.

[Test the two values at a kernel shift](Local/RationalNormTagsKernel.lean).
Use `RelativeNorm.kernel_tag` for the target
class. Apply `RelativeNorm.kernel_zero` when
it is principal and the coprime kernel degree
has the residue tag of one.

[Choose an inverse class](Local/RationalClassInverse.lean).
Apply `ClassPresentations.inverse` to an
active class to obtain an active right
inverse for the computed class product.

[Find a least translate](Local/RationalClassOrbitMinimum.lean).
Use `orbit_attained` for an active source
address i giving the value of `orbitReader`.
Use `orbit_le` to compare it to a·G(j)
at any active source address j.

[Use a class homomorphism](Local/RationalClassHomomorphism.lean).
Apply `RelativeNorm.classHom` for the norm
reader. Use `OrderProgram.times_congr` to
replace equal factors and `ClassHom.translate`
to combine two translations.

[Use the orbit reader as a class tag](Local/RationalClassOrbitCongruence.lean).
Apply `ClassHom.orbit_step` for invariance
under one image element. Use
`ClassHom.orbit_congruence` for preservation
of tag equality under multiplication.

[Test coset equality](Local/RationalClassOrbitEquality.lean).
Use `ClassHom.orbit_eq_iff` to recover a
translating source class and
`ClassHom.orbit_unit_iff` for membership
in the image of the class homomorphism.

[Work with quotient labels](Local/RationalClassOrbitQuotient.lean).
Apply `ClassHom.quotient_zero_iff` for the
image and `ClassHom.quotient_surjective` to
recover an active target class. Use
`ClassHom.quotient_congruence` to multiply
classes with equal quotient labels.

[Compose a class map and a tag](Local/RationalClassTagPullback.lean).
Use `pullTag_at` to evaluate the composite
and `ClassHom.pullback` to transfer the
congruence. For an encoded joint image use
`ClassImage.ProductCongruence.encoder`.

[Evaluate a joint quotient](Local/RationalClassJointQuotient.lean).
Use `joint_second` to read the second
component and `ClassHom.joint_zero_iff`
for label zero. For multiplication, give
`ClassHom.joint_congruence` a congruence
for the first tag.

[Test a shift by a paired kernel](Local/RationalNormQuotientKernel.lean).
Use `RelativeNorm.joint_congruence` for
multiplication. Apply
`RelativeNorm.quotient_kernel_zero` with
a witness for target image membership.

[Exhibit an occurrence in the joint image](Local/RationalNormQuotientPoint.lean).
Apply `RelativeNorm.quotient_point` with the
source presentation, the scaled unit and the
membership and equal index tests for J.

[Read the class number and the active addresses](Local/RationalClassNumber.lean).
Use `ClassImage.at_index` to decode an index
and `ClassImage.in_range` to bound a label.
Apply `OrderProgram.class_eq_iff` for
injectivity with the identity tag.

[Solve an equation in the active classes](Local/RationalClassCancellation.lean).
Use `ClassPresentations.divide` for a
solution to a·u = b. Apply
`ClassPresentations.cancel_left` to
recover equality of the right factors.

[Compare a product table to the class number](Local/RationalClassRectangle.lean).
Use `OrderProgram.grid_le` when a product
determines its two indices and both input
lists are active. Use `OrderProgram.le_grid`
when the table covers the active classes.

[Read the image classes](Local/RationalClassImageValues.lean).
Use `OrderProgram.image_at` to unfold the
reader, `OrderProgram.image_read` to recover
a value and `OrderProgram.image_injective`
to recover its index. For a homomorphism
apply `ClassHom.image_active`.

[Read one representative per coset](Local/RationalCosetRepresentatives.lean).
Use `ClassHom.representative` to read a
class from its quotient label. Apply
`ClassHom.decompose` for the two indices
and `ClassHom.product_label` to recover
the first one from a product.

[Compute the target class number](Local/RationalClassIndexFormula.lean).
Apply `ClassHom.index_formula` to obtain
the quotient size times the image size
as an equality in the generated model.

[Compute the lattice of multipliers](Local/RationalIntertwinerLattice.lean).
Use `intertwiner_zero` and `intertwiner_succ`
for the recursion. Apply
`intertwiner_prefix_full` at an intermediate
stage and `intertwiner_full` at the end.

[Recognize a multiplier in the lattice](Local/RationalIntertwinerMembership.lean).
Apply `intertwiner_membership` to an integral
column Z. This tests the columns of L(Z)W
modulo m for any width of W.

[Read the quotient after multiplication](Local/RationalIntertwinerAction.lean).
Use `intertwiner_value` to recover Y from
the scaled unit. Use `intertwiner_action`
to obtain the quotient v and its action
on W in the same step.

[Move between membership and factorization](Local/RationalIntertwinerFactor.lean).
Use `intertwiner_factor` for the computed
quotient and `intertwiner_member` when an
integral witness is already available.

[Use the multiplier lattice as a full ideal](Local/RationalIntertwinerIdeal.lean).
Use `intertwiner_left` for multiplication
of one member and `intertwiner_ideal` for
the full ideal certificate.

[Use maximality at the given modulus](Local/RationalIntertwinerIntegral.lean).
Apply `integral_of_intertwining` with
the two matrix identities and integral
data to obtain divisibility of Y by m.
The modulus only needs to be positive.

[Divide columns or a rectangular matrix](Local/RationalIntegralDivision.lean).
Apply `divideVector_spec` to a member of
the scalar lattice. Use `divideMatrix_spec`
for a matrix after checking all integral
inputs at a model point.

[Check the regular actions on a rectangular map](Local/RationalIntertwinerMatrix.lean).
Use `intertwines` at one integral input for
`integral_image`. Supply the same test for
all integral inputs to `integral_matrix`
to obtain the integral quotient matrix.

[Change the bases of a rectangular map](Local/RationalBasisTransport.lean).
Use `transportNum` and `transportDen` for
the numerator and denominator, with
`transport_integer` and `transport_positive`.
Apply `transport_basis` to relate the two
coordinate systems.

[Transport a known image](Local/RationalBasisTransportUnit.lean).
Apply `transport_image` with the two
coordinate identities and PX = Y. Use
`transport_unit` when P carries the source
unit to the target unit.

[Change coordinates in an intertwining equation](Local/RationalTransportIntertwining.lean).
Use `transport_intertwining` with the two
basis action equations, the numerator
identity and the old action at HX. Only
the target basis needs positive weight.

[Transport a single integral element](Local/RationalBasisTransportIntegral.lean).
Use `transport_link` to convert the original
action test. Apply `transport_integral` to
obtain the integral column `transportValue`
and its exact scaled image equation.

[Remove a common factor in a rectangular map](Local/RationalIntertwinerDivision.lean).
Apply `divide_action` at one input.
When the whole matrix has the factor m,
use `divide_action_matrix` for the action
and `divide_action_unit` for an exact image.

[Transport an equation XY = aZ](Local/RationalIntertwinerProduct.lean).
Apply `divide_product` with the quotient
equations for X, Y and Z. The action
hypothesis is required only at X.

[Transport the unit and a scaled product](Local/RationalBasisTransportProduct.lean).
Apply `UnitalTransport.value_unit` with the
action test at the new unit. For
`UnitalTransport.value_product` check the
three integral inputs separately.

[Lift a map between orders](Local/RationalBasisTransportMatrix.lean).
Apply `UnitalTransport.matrix` with a global
action law to obtain integrality of
`transportMatrix`, the numerator equation,
preservation of the enlarged unit and the
action law in the enlarged orders.

[Verify a multiplicative action](Local/RationalCyclicProductAction.lean).
Use `respects_basis` for one basis vector.
Apply `respects_matrix` to an arbitrary X
or `respects_at` directly to a product.

[Read a product along the action](Local/RationalCyclicProduct.lean).
Use `orbitProduct_zero` and `orbitProduct_succ`
to unfold a step. Use `orbitProduct_integer`
to retain integrality through the iteration.

[Read the last factor of an orbit product](Local/RationalCyclicProductStep.lean).
Use `orbitProduct_step` to append S^j X.
With a proof that S^k is the identity,
apply `orbitProduct_fixed` at length k.

[Simplify products of equal or unit inputs](Local/RationalCyclicProductLaw.lean).
Use `orbitProduct_congr` to substitute an
equal input. With a proof that S fixes the
unit, apply `orbitProduct_unit`.

[Use the product and scaling laws](Local/RationalCyclicProductScale.lean).
Apply `orbitProduct_link` to a scaled
product equation. Use `orbitProduct_mul`
for multiplication and `orbitProduct_scale`
for a scalar multiple under a unital action.

[Remove a periodic action from an absolute norm](Local/RationalCyclicProductConjugate.lean).
Use `period_weight` for the matrix and
`conjugate_norm` for its action on an
integral element of the order.

[Calculate the absolute norm of an orbit product](Local/RationalCyclicProductNorm.lean).
Apply `orbitProduct_norm_step` for one step
or `orbitProduct_norm` for an arbitrary
number of factors.

[Translate a norm computation to the enlarged basis](Local/RationalBasisNorm.lean).
Use `OrderProgram.basis_norm` to replace
the original norm of HX by the enlarged
norm of X times the d-th power of the
basis denominator.

[Transfer a power relation between norms](Local/RationalBasisTransportNorm.lean).
Use `transport_coordinates` for the cleared
coordinate equation and `transport_image_norm`
for the target norm. Apply `transport_norm`
with the rank equation and the original
n-th power identity.

[Read the projected product](Local/RationalCyclicNormProgram.lean).
Use `cyclicReader_at` to evaluate the
binary program on a column X and recover
the term `cyclicValue`.

[Check descent of a full product](Local/RationalCyclicDescent.lean).
Use `CyclicDescent.product` for integrality
and invariance. Apply `CyclicDescent.value`
to recover the integral projected column
and the scaled equation.

[Compare the two absolute norms](Local/RationalCyclicNormAbsolute.lean).
Use `CyclicDescent.fixed_norm` on a fixed
column and `CyclicDescent.absolute` for
the projected cyclic product of any
integral input.

[Apply the relative norm interface](Local/RationalCyclicRelativeNorm.lean).
Use `CyclicDescent.relativeNorm` to work
with the computed reader. For individual
equations use `CyclicDescent.unit_value`
or `CyclicDescent.link`.

[Move a power through the basis matrix](Local/RationalTransportPower.lean).
Apply `UnitalTransport.commute` for
one step or `UnitalTransport.power` for
a variable number of steps.

[Use an intertwining identity](Local/RationalTransportPeriod.lean).
Apply `period_of_intertwining` with a
positive absolute determinant or
`fixed_of_intertwining` for a column.
Use `UnitalTransport.period` and
`UnitalTransport.fixed` for the
computed order transport.

[Verify multiplication on basis columns](Local/RationalCyclicActionTest.lean).
Use `action_of_respects` to work with
any column and `respects_of_action` to
return to the bounded test. For the new
basis apply `UnitalTransport.respects_matrix`.

[Construct the norm from the original action](Local/RationalCyclicExtension.lean).
Supply `CyclicExtension` in the original
coordinates. Use `CyclicExtension.descent`
for the transported laws or
`CyclicExtension.relativeNorm` for
the resulting norm program.

[Evaluate the norm of a repeated block](Local/RationalKroneckerNorm.lean).
Use `kronecker_weight` for two integral
matrices or `norm_kronecker` with the
smaller integral basis and column.

[Verify a cyclic extension by its blocks](Local/RationalCyclicBlockAction.lean).
Use `CyclicExtension.of_blocks` when
the fixed elements have the required
repeated regular representations.

[Check a retraction on a single column](Local/RationalTransportRetraction.lean).
Use `transport_retraction` with the
forward equation at that column and the
matrix equation for the return map.

[Read the norm back in the extension](Local/RationalCyclicNormImage.lean).
Apply `CyclicInclusion.fixed_image`
for fixed integral columns and
`CyclicInclusion.norm_image` for the
output of the cyclic norm reader.

[Intertwine repeated matrix actions](Local/RationalFirstBlock.lean).
Apply `block_action` to a rectangular
matrix of coefficients. For extraction
of the first block use `projection_action`
and `projection_integer`.

[Use the first block inclusion](Local/RationalFirstBlockInclusion.lean).
Apply `inclusion_integer` and
`inclusion_action` for the return map.
Use `projection_inclusion` to simplify
projection after inclusion.

[Preserve ideal membership in a product](Local/RationalCyclicProductIdeal.lean).
Use `orbitProduct_member` for a positive
length, an integral matrix and an integral
column in a full ideal.

[Test ideal membership after inclusion](Local/RationalCyclicNormContraction.lean).
Use `CyclicInclusion.norm_in_ideal`
on the extension side. For a target
lattice containing the contraction use
`CyclicInclusion.norm_contraction`.

[Relate the two multiplication tables](Local/RationalFirstBlockRegular.lean).
Use `first_block_unit` for the unit
and `first_block_lift` or
`first_block_project` for an action
in the required direction.

[Supply a fixed column criterion](Local/RationalCyclicFixedAxis.lean).
Use `CyclicFixedAxis.repeated` for the
regular action of a fixed column and
`CyclicFixedAxis.project` and
`CyclicFixedAxis.embed` for the transports.

[Obtain the cyclic inclusion and norm](Local/RationalCyclicFirstBlock.lean).
Use `CyclicFixedAxis.included` for the
inclusion with its retraction law and
`CyclicFixedAxis.relativeNorm` for the
norm computed by projection.

[Compute the norm tag of a paired kernel](Local/RationalCyclicKernelTest.lean).
Apply `CyclicInclusion.kernel_test` for
membership in a target lattice and
`CyclicInclusion.kernel_tag` when the
target is a full ideal of matching index.

[Test membership through an integral matrix](Local/RationalPreimageMembership.lean).
Use `preimage_mem_iff` for positive
dimensions and a full target lattice.
It gives both directions of membership
for each integral column.

[Construct the contracted ideal](Local/RationalPreimageIdeal.lean).
Use `preimage_action` for a single
action or `preimage_ideal` for an
integral map respecting multiplication
between two orders.

[Compare the two indices](Local/RationalPrimeContraction.lean).
Use `index_dvd_preimage_power` with
an integral preimage of the unit.
If the ideal index is prime, apply
`prime_contraction` for equality.

[Use the computed contraction](Local/RationalCyclicContractionIndex.lean).
Apply `CyclicInclusion.contracted` for
the full ideal and `CyclicInclusion.contract_index`
for its prime index. With class presentations,
`CyclicInclusion.prime_kernel_tag` reads
the class of the contracted kernel.

[Rotate the input of a cyclic product](Local/RationalCyclicProductRotate.lean).
Use `orbitProduct_rotate` at any length
and `orbitProduct_invariant` when the
length is a period of the action.

[Remove the generator from a norm input](Local/RationalCyclicNormInvariant.lean).
Apply `CyclicDescent.invariant` with
integrality of the input column.

[Apply an action to a scaled product](Local/RationalActionReader.lean).
Rewrite the program with `actionReader_at`
and apply `action_product` to the
original product equation.

[Apply the norm interface to an action](Local/RationalActionNorm.lean).
Use `CyclicDescent.periodic` to obtain
the periodic action and
`PeriodicAction.relativeNorm` for
its degree one norm laws.

[Use the inverse at a given period](Local/RationalCyclicActionInverse.lean).
Apply `back_integer` for integrality
and `back_left` or `back_right` for
the required product equation.

[Invert an action that preserves multiplication](Local/RationalCyclicInverseAction.lean).
Use `back_apply` and `apply_back` on
columns, `back_matrix` for the regular
representation and `back_respects`
for the test on the basis.

[Pull a member back to the original ideal](Local/RationalActionPreimage.lean).
Use `PeriodicAction.ideal` for fullness
of the computed image ideal and
`PeriodicAction.pull` for membership
after applying the inverse.

[Pass between the two ideals](Local/RationalActionMembers.lean).
Use `PeriodicAction.push` to send
a member forward and `PeriodicAction.onto`
to obtain a member mapping to a given
column in the image ideal.

[Transfer the tests across matrix equality](Local/RationalNormTestCongruence.lean).
Use `ScalesInto.congr` for a membership
witness and `RelativeNorm.congr` with
integrality of both input columns for
the relative norm.

[Use a periodic action with the norm tests](Local/RationalActionNormImage.lean).
Apply `PeriodicAction.norm_image` for
the transported ideal and
`CyclicDescent.action_invariant` for
the cyclic norm reader.

[Reuse the same target ideal](Local/RationalInvariantNormImage.lean).
Apply `PeriodicAction.transport_image`
with invariance on integral columns and
a norm image for the original ideal.

[Remove a class action from the norm reader](Local/RationalNormActionAddress.lean).
Use `PeriodicAction.norm_address` with
column invariance, or use
`CyclicDescent.norm_address` for
the cyclic norm directly.

[Find the quotient of two active classes](Local/RationalClassDivisionReader.lean).
Use `ClassPresentations.divide_spec`
with the activity of a and b to obtain
the quotient and its product equation.

[Evaluate the difference program](Local/RationalClassDifference.lean).
Rewrite with `OrderProgram.difference_at`
for the division expression. Apply
`ClassHom.difference_spec` for the
equation defining the quotient.

[Read a fixed address](Local/RationalFixedClasses.lean).
Apply `OrderProgram.fixedReader_of_eq`
to a fixed input or `ClassHom.fixedReader_spec`
for a fixed output on any active input.

[Index the fixed classes](Local/RationalFixedClassReader.lean).
Use `ClassHom.fixedAt_spec` to decode
an index below the count and
`ClassHom.fixed_surj` to obtain an
index for a specified fixed class.

[Use the class difference as an endomorphism](Local/RationalClassDifferenceProduct.lean).
Apply `ClassHom.difference_hom` for
all the laws or `ClassHom.difference_mul`
to evaluate a single product.

[Compare classes with the same difference](Local/RationalClassDifferenceFiber.lean).
Use `ClassHom.fixed_factor` to obtain
a fixed quotient or
`ClassHom.difference_one_iff` to test
whether a class is fixed.

[Lift a value label to an active class](Local/RationalClassImageLift.lean).
Use `imageLift_spec` for the chosen
representative, `imageLift_injective`
for distinct labels and `imageLift_surj`
to locate the value of an active class.

[Count the difference fibers](Local/RationalFixedClassBound.lean).
Use `ClassHom.fixed_cover` to obtain
the two indices and `ClassHom.fixed_bound`
for the resulting class number bound.

[Remove an action difference](Local/RationalDifferenceKernel.lean).
Apply `ClassHom.difference_kernel` to
an active input and
`ClassHom.translate_difference` to a
product with an enumerated difference.

[Bound the product of two image sizes](Local/RationalInvariantClassGrid.lean).
Use `ClassHom.invariant_grid` with
invariance on active classes to compare
the product to the source class number.

[Use the invariant map estimates](Local/RationalInvariantImageBound.lean).
Apply `ClassHom.invariant_bound` to
the image size and
`ClassHom.fixed_index_bound` to the
target class number.

[Turn fixed class counts into an index bound](Local/RationalFixedClassIndex.lean).
Use `ClassHom.index_of_fixed` for a
direct comparison or
`ClassHom.index_of_ratio` for a
comparison with a positive scale.

[Supply a fixed class embedding](Local/RationalFixedClassEmbedding.lean).
Check the tag range, target activity
and recovery of both inputs. Apply
`FixedClassEmbedding.bound` to
compare the two rectangles.

[Bound an invariant norm index from below](Local/RationalCyclicIndexBound.lean).
Use `ClassHom.index_of_embedding` for
a class homomorphism or
`PeriodicAction.norm_index` with
presentations of both orders.

[Evaluate the cyclic norm quotient bound](Local/RationalCyclicExtensionIndex.lean).
Use `CyclicExtension.class_action`
for the induced action and
`CyclicExtension.index_bound` with
the embedding and scale comparison.

[Expand the powers of L(U)S](Local/RationalTwistedPower.lean).
Use `twisted_power` for a variable
exponent and `twisted_period` for a
scalar product at a full period.

[Work with the integral twisted action](Local/RationalTwistedOrbit.lean).
Use `twisted_integer` for integrality,
`twisted_apply` for iterates and
`twisted_action` for an eigenvector.

[Compute the scaled orbit sum](Local/RationalScaledOrbitSum.lean).
Use `scaledOrbit_zero` and
`scaledOrbit_succ` to evaluate the
recurrence, then `scaledOrbit_integer`
for integrality.

[Derive the matrix equation for the sum](Local/RationalScaledOrbitShift.lean).
Use `scaledOrbit_shift` for the two
endpoint terms. When the terminal
power equals r^i I, apply
`scaledOrbit_eigen`.

[Find the first nonzero matrix column](Local/RationalEigenColumn.lean).
Apply `liveIndex_spec` to a nonzero
matrix and `zero_before` to each
earlier column.

[Read the eigenvalue equation](Local/RationalLiveEigenColumn.lean).
Use `eigen_at` for a particular column
or `eigenColumn_spec` for the selected
nonzero integral column.

[Construct a twisted solution](Local/RationalTwistedEigenvector.lean).
Supply `twisted_solution` with the
period and orbit product equations and
a proof that the scaled sum is nonzero.

[Pass from a cyclic norm to a solution](Local/RationalIntegralHilbert90.lean).
Use `CyclicInclusion.scalar_product`
for the orbit product or
`CyclicInclusion.solution_of_nonzero`
with the nonvanishing hypothesis.

[Evaluate a finite separability filter](Local/RationalSeparabilityFilter.lean).
Use `filtered_zero` and `filtered_succ`
for the recurrence and `filtered_congr`
to replace the input matrix.

[Expand the filter on matrix expressions](Local/RationalFilterLinearity.lean).
Apply `filtered_zero_input` to zero,
`filtered_add` to a sum and
`filtered_scale` to a scalar multiple.

[Factor out a regular matrix on the left](Local/RationalFilterRegular.lean).
Apply `filtered_regular` with the
commutative algebra laws at any prefix.

[Check integrality of the filter](Local/RationalFilterIntegral.lean).
Use `sandwich_integer` for one term,
`filtered_prefix_integer` for a partial
sum and `filtered_integer` for the
complete filter.

[Read the scaled sum through a filter](Local/RationalFilterOrbit.lean).
Use `annihilates_at` for one power
or `filtered_orbit` for the entire sum
of positive length.

[Prove nonvanishing by filtering](Local/RationalFilterNonzero.lean).
Apply `scalar_identity_nonzero` to a
positive scalar matrix or
`filtered_orbit_nonzero` to the scaled
sum under the two filter tests.

[Transfer the vanishing test to a twist](Local/RationalFilterTwist.lean).
Apply `annihilates_twist` to U with
the commutative algebra laws and the
test on the original action.

[Solve the cleared norm equation](Local/RationalFilteredHilbert90.lean).
Supply `CyclicInclusion.hilbert90`
with `Separates` for the generator,
integrality of U, positivity of r and
the scalar norm equation.

[Filter a matrix mapping one ideal into another](Local/RationalFilterMembership.lean).
Apply `filtered_maps` with integral
coefficient matrices. Use `maps_from_zero`
for other sequences of integral maps
starting at zero.

[Use the orbit sum on a stable ideal](Local/RationalOrbitMembership.lean).
Invoke `scaledOrbit_step_one` for
the recurrence and `scaledOrbit_maps`
for ideal membership at any length.

[Move members between an ideal and its contraction](Local/RationalFixedContraction.lean).
Apply `CyclicInclusion.contract_fixed`
with a fixed member or
`CyclicInclusion.include_contracted`
with a contracted member.

[Use the cyclic trace](Local/RationalCyclicTraceIntegral.lean).
Apply `trace_fixed` to the whole sum,
`CyclicDescent.fixed_trace` to a column
or `Separates.trace` to evaluate the
filtered trace.

[Work with an ideal multiplied by u](Local/RationalPrincipalImage.lean).
Apply `multiplied_full` to the ideal,
`InIdeal.multiplied` to a member and
`in_multiplied_iff` to obtain a preimage.

[Remove or introduce a positive scale](Local/RationalScaledImage.lean).
Use `InIdeal.unscale` to recover a
member, `InIdeal.scale` to send one
forward and `scaled_image_iff` to
rewrite the membership test.

[Reduce a map test to fixed members](Local/RationalTraceExtension.lean).
For `CyclicDescent.maps_of_fixed`,
supply stability of the source ideal
and the equation recovering W from
its composition with the trace.

[Extend multiplication tests to the whole ideal](Local/RationalTraceMultipliers.lean).
Apply `CyclicDescent.multiplier_of_fixed`
to an integral multiplier and
`CyclicDescent.scale_of_fixed` to a
natural scalar.

[Include a multiplier and its product law](Local/RationalCyclicInclusionLink.lean).
Use `CyclicInclusion.include_link`
for a scaled product equation and
`CyclicInclusion.include_live` for
a nonzero integral multiplier.

[Convert between class equality and a homothety](Local/RationalClassHomothety.lean).
Use `member_homothety` for the computed
multiplier or `MemberHomothety.class_eq`
with the two member tests.

[Prove a homothety between stable ideals](Local/RationalFixedHomothety.lean).
Apply `CyclicDescent.homothety_of_fixed`
with the separating filter and the two
tests restricted to fixed inputs.

[Recover class equality in the extension](Local/RationalCyclicHomothety.lean).
Use `CyclicInclusion.lift_homothety`
for the included multiplier or
`CyclicInclusion.reflect_class` for
the class indices directly.

[Raise a scaled action to a power](Local/RationalTwistedLattice.lean).
Apply `power_nat_scale` to a square
matrix or `twisted_lattice` to its
relation with a generator matrix.

[Compute the quotient of a stabilizing multiplier](Local/RationalStabilizerQuotient.lean).
Use `OrderProgram.Maximal.stabilizer_quotient`
with an integral factor through the
scaled basis to recover U = bV.

[Factor the action on a full ideal](Local/RationalIdealMapFactor.lean).
Use `full_image` for a member given
by coordinates and `MapsIdeal.factor`
for an integral factorization on all
generators.

[Compute an integral orbit quotient](Local/RationalFixedClassQuotient.lean).
Use `PeriodicAction.integral_quotient`
with maximality and the map from L to bL.
The result identifies the numerator as
b^n times the computed column.

[Compare indices after an action](Local/RationalActionWeight.lean).
Use `preimage_weight` with an integral
left inverse, or `PeriodicAction.action_weight`
directly for the image of a full ideal.

[Check the integral orbit quotient](Local/RationalOrbitQuotientUnit.lean).
Use `orbit_quotient_unit` for its
absolute norm and `orbit_quotient_fixed`
for invariance under the generator.

[Relate the multiplier to the ideal](Local/RationalFixedMultiplier.lean).
Use `PeriodicAction.fixed_multiplier_norm`
for the norm equation and
`PeriodicAction.multiplier_maps`
for the map into the scaled ideal.

[Read a fixed unit and its equation](Local/RationalFixedClassUnit.lean).
Use `PeriodicAction.fixed_unit` with
class equality and maximality for the
unit properties and the exact orbit
product identity.

[Expand the unit reader at an address](Local/RationalFixedUnitReader.lean).
Use `fixedUnitReader_at` to expose the
computation on the decoded class basis.

[Use a fixed address to obtain a unit](Local/RationalFixedAddressUnit.lean).
Apply `PeriodicAction.fixed_class_basis`
for the class equality and
`PeriodicAction.fixed_address_unit`
for the fixed unit in a maximal order.

[Select a fixed representative by tag](Local/RationalFixedTagRepresentative.lean).
Use `fixedTagRep_spec` for activity,
fixedness and the recovered tag. Use
`fixedTagRep_eq` when two tags agree.

[Compare the tag at an address and its representative](Local/RationalFixedUnitTag.lean).
Use `PeriodicAction.fixed_tag_bound`
for the range and
`PeriodicAction.fixed_tag_pair` for
the two fixed units and tag equality.

[Transport a pointwise fixed inclusion](Local/RationalIncludedFixed.lean).
Use `CyclicInclusion.included_fixed`
with the equation SI = I on the
original matrices.

[Use the orbit product as input](Local/RationalFilteredOrbitSolution.lean).
Invoke `PeriodicAction.nonzero_orbit`
for the nonvanishing test and
`PeriodicAction.orbit_solution` to
obtain the integral witness.

[Compute a numerator with scalar orbit product](Local/RationalOrbitRatio.lean).
Use `ratio_clear` for the denominator
equation and `orbit_ratio` for the
orbit product of that numerator.

[Solve the equation for two equal orbit products](Local/RationalOrbitHilbert90.lean).
Use `PeriodicAction.equal_orbits` with
a separating filter and integral inputs
C and D, where D is nonzero. The result
certifies the column `orbitWitness`.

[Find a factor from TR ⊆ HR](Local/RationalMultiplierContainment.lean).
Use `OrderProgram.Maximal.multiplier_factor`
with the containment on members,
integrality of T and H and nonzero H.

[Recover a unit from equal multiples](Local/RationalMultiplierUnit.lean).
Apply `OrderProgram.Maximal.multiplier_unit`
with the two containments on members
and nonzero integral multipliers.

[Obtain equal orbit products](Local/RationalAdjustedOrbit.lean).
Use `adjusted_orbit` with the two
product equations and the relation
between η and θ. Use `scaled_live`
for a positive multiple of a nonzero
column.

[Read the adjusted witness](Local/RationalAdjustedWitness.lean).
Use `PeriodicAction.adjusted_witness`
with the homotheties and the matching
factor w. The result gives integrality,
nonvanishing and the equation for γ.

[Use the two kernel membership tests](Local/RationalKernelMemberTest.lean).
Use `IdealPresentation.kernel_quotient`
for an arbitrary member V of B and
`IdealPresentation.kernel_of_product`
for the converse using X.

[Solve the transport equation on members](Local/RationalActionMemberMaps.lean).
Use `MemberHomothety.action_forward`
when the starting member is known or
`MemberHomothety.action_back` when
the resulting member is known.

[Combine the two transport equations](Local/RationalTwistedKernelProduct.lean).
Use `twisted_kernel_product` with
the original kernel equation and the
two scaled action equations.

[Test the image against every member of B](Local/RationalKernelTransition.lean).
The witness W in `PeriodicAction.kernel_test`
belongs to A and may depend on J.
The two scaled multipliers stay fixed.

[Transport a member back into the kernel](Local/RationalKernelActionStep.lean).
Apply `PeriodicAction.kernel_step` to Z
with ke in B and a presentation of B
whose first column is X.

[Check stability using a member equation](Local/RationalAdjustedStability.lean).
Supply `AdjustedWitness.stable` with a
witness Y in R for each Z in R satisfying
the scaled transport equation.

[Return to the common ideal](Local/RationalPrincipalHomothety.lean).
Use `multiplied_class` for the index
and `MemberHomothety.containments`
for the two multiplier tests on R.

[Compare two adjusted witnesses](Local/RationalAdjustedCoboundary.lean).
Use `AdjustedWitness.coboundary`
when the linking factor f is fixed by S
and the scaling integer s is positive.

[Obtain the unit and its equation](Local/RationalWitnessRelation.lean).
Apply `AdjustedWitness.relation` to two
witnesses with the same C and D and a
homothety whose multiplier is fixed by S.

[Compare the factors after contraction](Local/RationalContractedWitnessRelation.lean).
Use `CyclicInclusion.contracted_relation`
for stable multiples of one full ideal
in the enlarged order.

[Recover an address with a known reference](Local/RationalRecoverKernelAddress.lean).
Use `ClassPresentations.reference_full`
for the ideal and `ClassPresentations.reference_recover`
when the reference addresses agree.

[Read the source from the reference and contraction](Local/RationalContractedKernelAddress.lean).
Use `CyclicInclusion.contract_active`
for the target range and
`CyclicInclusion.recover_address`
for equality of the source addresses.

[Read the two scaled multipliers](Local/RationalAddressMultiplier.lean).
Use `crossReader_at` on i, j
and then on j, i.

[Read the chosen column](Local/RationalAddressWitness.lean).
Apply `matchedColumnReader_at`
with a binary reference program
and a ternary factor program.

[Evaluate the output program](Local/RationalContractedKernelReader.lean).
Use `kernelOutput_at` to expand the
ternary term at i and a into the
contracted address of the twisted kernel.

[State the hypotheses on tags and choices](Local/RationalUnitChoices.lean).
Use `UnitChoices` for the bounded tags,
the orbit product equations and separation.
A single fixed unit gives the positive tag
bound through `UnitChoices.positive`.

[Evaluate the unit choice](Local/RationalFixedMatch.lean).
Use `matchedUnitReader_at` to expose the
fixed unit readers at i and its reference.

[Supply the link between units](Local/RationalMatchedClassWitness.lean).
Apply `PeriodicAction.matched_witness`
to two fixed addresses and a `UnitLink`
for their fixed unit readers.

[Check the stability hypothesis](Local/RationalMatchedClassStability.lean).
Use `PeriodicAction.matched_stable`
with two active fixed addresses and the
witness for the two scaled multipliers.

[Obtain the matched class data](Local/RationalMatchedUnitLabel.lean).
Use `PeriodicAction.matched_class`
for a fixed input and a label below m.
The result includes activity of the reference
and stability of the twisted kernel.

[Expand the output program](Local/RationalMatchedOutput.lean).
Use `matchedOutput_at` to read the
contracted address at i and a in terms
of the matched column.

[Check the output range](Local/RationalMatchedOutputActive.lean).
Use `CyclicInclusion.output_active` for
a fixed active class and a choice index
below m.

[Recover the first coordinate](Local/RationalMatchedOutputClass.lean).
Apply `CyclicInclusion.output_class` with
the two tag and output equalities and
the bounds on both choice indices.

[Recover the second coordinate](Local/RationalMatchedOutputLabel.lean).
Use `CyclicInclusion.output_label` with
SI = I and equal matched outputs at
the same active fixed address.

[Obtain a positive tag bound](Local/RationalFixedIdentityUnit.lean).
Use `PeriodicAction.identity_fixed` to
specialize the tag bound at the identity,
or apply `PeriodicAction.tag_positive`.

[Use the fixed class embedding](Local/RationalMatchedClassEmbedding.lean).
Apply `CyclicInclusion.fixed_embedding`
with the presentation, separation and
unit choice data and SI = I.

[Apply the index estimate](Local/RationalUnitChoiceIndex.lean).
Use `CyclicInclusion.index_of_choices`
with presentations on both sides
and the comparison nh ≤ m.

[Preserve the link equation](Local/RationalUnitLinkProduct.lean).
Apply `UnitLink.mul` with the original
link and a link from the identity to itself.

[Cancel a common multiplier](Local/RationalUnitRelationCancel.lean).
Use `UnitRelated.cancel` with the periodic
action and a nonzero common factor.

[Expand the product program](Local/RationalUnitChoiceProduct.lean).
Rewrite with `unitChoice_shift` to separate
the factor depending on the unit pair
from the factor depending on the label.

[Build the family of separated choices](Local/RationalSeparatedUnitChoices.lean).
Combine `UnitTags` and `UnitRepresentatives`
with `UnitTags.choices` for the periodic
action. The same list works for every pair.

[Compute fixed unit tags from a quotient](Local/RationalUnitQuotient.lean).
Use `UnitQuotient.tags` for the tag bound
and the link for every pair of fixed units
with matching tags.

[Construct the separated representatives](Local/RationalUnitQuotientRows.lean).
Apply `UnitQuotient.representatives` to the
quotient data. Add the shifts to obtain
the count comparison by `UnitQuotient.ratio`.

[Work with arbitrary integral units](Local/RationalUnitColumn.lean).
Use `FixedUnit.column` for a fixed unit,
`UnitColumn.inverse` for an inverse and
`UnitColumn.live` for nonvanishing.

[Apply the periodic action to units](Local/RationalUnitColumnAction.lean).
Use `UnitColumn.action` for a single step
and `UnitColumn.orbit` for the fixed unit
obtained over the full period.

[Check the kernel conditions for a projection](Local/RationalUnitProjection.lean).
Use `UnitProjection.fixed` for a fixed unit
and `UnitProjection.zero` at any table entry.

[Pass from a unit relation to a coset relation](Local/RationalProjectedRelation.lean).
Use `UnitProjection.relation` to translate
the image of the second unit to that of
the first by a value of G.

[Read the ratio of fixed units](Local/RationalFixedUnitRatio.lean).
Apply `UnitProjection.ratio` with equality
of the projected values to get a fixed unit
in the kernel of the projection.

[Correct a unit without changing its projection](Local/RationalUnitCorrection.lean).
The hypothesis `KernelNormLift` only concerns
fixed units in the projection kernel.
Apply `UnitProjection.correct` to a solution
of the projected equation.

[Evaluate a correction program](Local/RationalUnitCorrectionReaders.lean).
Use `correctionReader_at` with variable
endpoints and `correctedRow_at` when
both endpoints are the identity.

[Lift a kernel row](Local/RationalCorrectedKernelRow.lean).
Use `UnitProjection.correct_row` to read
the corrected unit, its projection and
its link from the identity to itself.

[Evaluate the pair reader](Local/RationalCorrectedPairReader.lean).
Use `correctedPair_at` on a packed pair
to expose the projected preimage search,
the lift and the correction.

[Use norm descent on the projected pair](Local/RationalUnitNormDescent.lean).
Use `UnitProjection.correct_pair` for
the link and `UnitLink.replace` to move
a link across equality of column codes.

[Build the quotient witnesses](Local/RationalUnitQuotientLift.lean).
Apply `UnitProjection.quotient` to supply
the pair and row programs from the same
kernel norm lift.

[Recognize projections of fixed units](Local/RationalFixedUnitImage.lean).
Use `UnitProjection.norm_image` for a norm
value and `FixedImage.factor` to recover
a factor from two known projections.

[Verify the shift hypotheses](Local/RationalFixedPowerGap.lean).
Use `UnitProjection.shifts` when G(g) = e
and a fixed lift of J(k) for k below n
forces k = 0.

[Prove norm descent for the extension](Local/RationalPowerNormDescent.lean).
Use `UnitProjection.norm_descent` with
the power cycle and the fixed power gap.

[Read arbitrary orbit prefixes](Local/RationalUnitOrbitPrefix.lean).
Apply `UnitColumn.prefix` for integrality
and norm one, then `projectedOrbit_at`
to evaluate the projected entry.

[Check invariance of a projected unit](Local/RationalUnitProjectionAction.lean).
Use `UnitProjection.action_fixed` when
the difference map is trivial on its
projection.

[Produce a power cycle from a unit](Local/RationalProjectedUnitPowers.lean).
Apply `UnitProjection.norm_cycle` to
a unit whose projection belongs to the
kernel of the difference map.

[Evaluate the label programs](Local/RationalUnitLabelPrograms.lean).
Use `unitTable_at` for multiplication,
`unitAction_at` for the action,
`unitNorm_at` for the orbit product
and `unitChange_at` for S(v)v⁻¹.

[Read multiplication on labels](Local/RationalUnitLabels.lean).
Use `UnitLabels.map` on any pair of units
and `UnitLabels.map_at` when their labels
are already known. The separate condition
`StableLabels` concerns the action of S.

[Verify the group structure](Local/RationalUnitLabelGroup.lean).
Apply `UnitLabels.group` with the order
data. The inverse of a label is obtained
by inverting its representative and
reading the resulting label.

[Compare labels on any orbit prefix](Local/RationalStableOrbit.lean).
Apply `UnitLabels.stable_orbit` at the
desired length. The induction uses the
action only on units.

[Descend a multiplicative map](Local/RationalUnitLabelMap.lean).
Supply the rule for reading its program
on representatives, preservation of units
and labels, and the product identity.
Theorem `UnitLabels.induced` also gives
the evaluation rule on any unit.

[Read the induced action and norm](Local/RationalUnitLabelEndomorphisms.lean).
Use `UnitLabels.action` for one step
and `UnitLabels.norm` for the product
over the period. Both conclusions include
the corresponding homomorphism law.

[Compute a quotient of units](Local/RationalUnitLabelChange.lean).
Use `UnitColumn.ratio` for the
multiplication identity. For the quotient
of an image by its representative,
`UnitLabels.change_at` supplies the
corresponding equation on labels.

[Assemble the unit projection](Local/RationalUnitLabelProjection.lean).
Use `UnitLabels.projection` with a
periodic action and stable labels.
For a fixed label,
`UnitProjection.change_trivial` gives
the kernel condition.

[Read the list of unit words](Local/RationalUnitWordList.lean).
Use `unitWords_at` to unfold one entry,
`word_unit` for its validity and
`UnitColumn.word` for coverage of units
of height at most H.

[State the relation on units](Local/RationalUnitCongruence.lean).
Use `UnitCongruence.refl` to derive
reflexivity from matrix equality.
The comparison, height and stability
conditions are separate hypotheses.

[Use the bounded list to compare units](Local/RationalUnitClassList.lean).
Apply `UnitCongruence.label_iff` to
arbitrary units. The height bound applies
to the representatives alone.

[Obtain multiplicative labels](Local/RationalUnitClassLabels.lean) with
`UnitCongruence.labels` from a comparison
test and bounded reduction. Add stability
under the periodic action to apply
`UnitCongruence.stable_labels`.

[Transfer the two norm index tests](Local/RationalUnitClassLifts.lean).
State `UnitKernelLift` and `UnitOrbitGap`
on the original relation. Use
`UnitCongruence.kernel_lift` and
`UnitCongruence.power_gap` to pass
to the computed label programs.

[Test equality of unit cosets](Local/RationalUnitSubgroup.lean).
Use `UnitSubgroup.coset_iff` to test
membership of the quotient or
`UnitSubgroup.coset_one` to compare
a unit with the identity.

[Use cosets as a unit congruence](Local/RationalUnitCosetCongruence.lean).
Apply `UnitSubgroup.congruence` for the
equivalence and product laws. Supply
preservation of membership to
`stable_cosets` for the action law.

[Turn membership into a coset test](Local/RationalUnitCosetTest.lean).
Use `UnitSubgroup.comparison` with
a program returning zero exactly on
the units in the subgroup.

[Compare heights in one class](Local/RationalUnitClassScore.lean).
Use `UnitCongruence.score_unit` to
realize a score and `UnitCongruence.score_word`
to locate the height of a given unit
within the search bound.

[Choose a representative of least height](Local/RationalUnitClassMinimum.lean)
with `UnitCongruence.minimum`. The result
compares its height with that of every
unit equivalent to the input.

[Prove bounded reduction by descent](Local/RationalUnitHeightDescent.lean).
Supply a strict decrease above H for
`UnitCongruence.reduction`. For cosets,
use a membership test and
`UnitShortening` with `UnitSubgroup.reduction`.

[Inspect the bounded norm search](Local/RationalUnitNormSearch.lean).
Use `liftFormula_at` to read the two
conditions, `liftIndex_at` for the
bounded search and `liftWord_at` for
the resulting unit word.

[Prove the norm search succeeds](Local/RationalUnitNormPreimage.lean).
Apply `UnitSubgroup.search` with a
membership test and a preimage within
the target height bound.

[Verify the subgroup lift and gap](Local/RationalUnitSubgroupLift.lean).
Use `UnitNormBound` for fixed subgroup
units with `UnitSubgroup.kernel_lift`.
Use `UnitSubgroup.power_gap` for the
condition on shorter orbit products.

[Read a product with varying factors](Local/RationalActionProduct.lean).
Use `actionProduct_zero` and
`actionProduct_succ` to unfold the
recursion in iPRA.

[Recognize an action product](Local/RationalActionProductRecurrence.lean).
Apply `actionProduct_unique` with a
term for the proposed sequence and
verify the two equations up to
column equality.

[Change factors in an action product](Local/RationalActionProductCongruence.lean)
using `actionProduct_congr` for two
programs and `actionProduct_constant`
for comparison with an orbit product.

[Factor the action product](Local/RationalActionProductMultiply.lean) with
`actionProduct_mul` when the factors
split pointwise up to column equality
and the action preserves multiplication.

[Check that the product is a unit](Local/RationalUnitActionProduct.lean).
Supply the unit condition on each factor
below k to `PeriodicAction.unit_product`.

[Split the calculation into two blocks](Local/RationalActionProductBlock.lean).
Apply `actionProduct_block` with a starting
column equal to the first block result
and the shifted rows for the second.

[Change the initial column](Local/RationalActionProductStart.lean) with
`actionProduct_start`. Multiply the
product starting at the identity by
the image of u under k iterations of S.

[Compare a product with its rotation](Local/RationalActionProductRotation.lean)
using `actionProduct_rotate`. Check the
shifted rows and the last row separately.
For period one, only the last row
comparison remains.

[Specialize to the identity action](Local/RationalIdentityAction.lean).
Use `respects_identity` for the multiplication
law and `identity_action` for a period of one
under the order hypotheses.

[Take a natural power of a unit](Local/RationalUnitPowerValue.lean) with
`UnitColumn.power` to retain integrality
and norm one.

[Read the factors of a monomial](Local/RationalMonomial.lean).
Use `seedFactor_at` with the packed
parameters of row i to identify the
power contributed by column j.

[Compare and multiply monomials](Local/RationalMonomialProduct.lean).
Use `monomial_congr` for equal exponent
rows, `monomial_mul` for their sum and
`monomial_unit` for unit inputs. Use
`monomial_congr₂` to change parameters.

[Read a row of the orbit product](Local/RationalOrbitMonomial.lean).
Apply `orbitRow_at` to identify its
factor with the corresponding monomial.

[Reduce zero exponents](Local/RationalMonomialZero.lean) with
`monomial_zero` on one row or
`PeriodicAction.orbitMonomial_zero`
on a whole rectangle.

[Compare and multiply orbit monomials](Local/RationalOrbitMonomialProduct.lean).
Apply `orbitMonomial_congr` for equal
tables and `PeriodicAction.orbitMonomial_mul`
for pointwise sums. Unit inputs yield
a unit for every prefix of rows. Use
`orbitMonomial_congr₂` to change parameters.

[Compute the effect of a row rotation](Local/RationalOrbitMonomialRotate.lean).
Use `PeriodicAction.orbitMonomial_rotate`
with the shifted exponents and the
last row equal to the original first row.

[Change the term for a period](Local/RationalActionPeriod.lean).
Combine `PeriodicAction.change_period`
with `PeriodicAction.succ_pred` to use
rotation laws stated for a successor.

[Compare orbit monomials of equal total degree](Local/RationalBalancedOrbit.lean).
Use `BalancedOrbit.change_length` when
the number of rows is given by another
term of the same value.

[Construct the subgroup from balanced witnesses](Local/RationalBalancedSubgroup.lean).
Use `PeriodicAction.balanced_subgroup`
with any family of columns. The witnesses
add for multiplication and exchange
places for the inverse.

[Preserve the subgroup and its cosets](Local/RationalBalancedRotation.lean).
Apply `BalancedOrbit.action` to the
witnesses for a single column. Use
`PeriodicAction.balanced_stable` for
stability of the coset relation.

[Scale exponents while preserving the seeds](Local/RationalOrbitScaleTerms.lean).
Use `scaledSeed_at` and `scaledTable_at`
to evaluate both programs on the
same pair of parameters.

[Relate the two forms of scaling](Local/RationalOrbitScale.lean)
with `orbitMonomial_scaleBox`.
Use `PeriodicAction.scale_succ`
for one step in the multiplier.

[Scale both tables in a product equality](Local/RationalOrbitScaleInduction.lean).
Use `PeriodicAction.scale_eq` for a
common natural multiplier. Its induction
uses a bounded test for column equality.

[Recover the exponent table](Local/RationalBalancedRigidity.lean) with
`OrbitGapBound.rigid`. Check the bound
on all balanced representations, then
supply equality of the two totals and
of the two orbit monomials.

[Rotate at any positive period](Local/RationalOrbitMonomialCycle.lean).
Use `PeriodicAction.cycle_product` for
the orbit monomial and
`PeriodicAction.cycle_sum` for the total.

[Compare a fixed ratio with its rotation](Local/RationalFixedOrbitTables.lean).
Use `fixed_orbit_cross` for the two
products and `OrbitGapBound.fixed_cross`
for equality at each position.

[Read the difference in a fixed orbit ratio](Local/RationalFixedOrbitDifference.lean).
Use `OrbitGapBound.fixed_difference`
to reduce the comparison in each column
to its first entry.

[Convert padded tables into orbit products](Local/RationalOrbitPadding.lean).
Use `orbitMonomial_repeat` for immediate
repetition and `PeriodicAction.orbitMonomial_pad`
for a prefix of zero rows.

[Insert one row at the end of a period](Local/RationalOrbitSingle.lean).
Use `PeriodicAction.single_weight` for
the total and `PeriodicAction.single_product`
for the resulting orbit monomial.

[Remove a unit factor from a product equality](Local/RationalUnitCancellation.lean).
Use `UnitColumn.cancel_right` or
`UnitColumn.cancel_left` according to
the position of the common factor.

[Form the quotient of first row monomials](Local/RationalBalancedRow.lean)
with `SeedUnits.row_ratio`. Use
`SeedUnits.balanced_row` to obtain balanced
witnesses from equal first row weights.

[Reduce a fixed ratio to its first row](Local/RationalFixedOrbitRow.lean).
Use `OrbitGapBound.equal_first` for
balanced tables. The weight and product
comparisons also apply before assuming
equality of the totals.

[Recover a fixed unit as an orbit norm](Local/RationalFixedOrbitNorm.lean).
Use `OrbitGapBound.norm_row_ratio` with
unit seeds and a product equation for the
two exponent tables.

[Find a norm preimage in the same subgroup](Local/RationalBalancedLift.lean).
Use `OrbitGapBound.row_lift` for the
explicit quotient of the two first row
monomials or `BalancedOrbit.fixed_lift`
for existence from subgroup membership.

[Represent a prefix by a full table](Local/RationalBalancedPrefix.lean).
Use `PeriodicAction.padded_prefix`
to obtain both the total and the orbit
product for the same padded array.

[Verify that the class is fixed](Local/RationalBalancedFixedClass.lean).
Use `SeedUnits.row_class` for any
exponent row on unit seeds.

[Prove the orbit gap for a row of weight one](Local/RationalBalancedGap.lean)
using `OrbitGapBound.prefix_gap`. The
exclusion concerns fixed representatives
of the cosets of proper nonempty prefixes.

[Choose the distinguished unit](Local/RationalBalancedOrbitGenerator.lean)
with `SeedUnits.distinguished`. Supply
a positive width and an orbit gap bound
to get the fixed coset and prefix gap.

[Remove the shared exponents](Local/RationalOrbitCompression.lean) with
`SeedUnits.compress_product`. It preserves
the product equation even when the
original totals differ.

[Bound the entries of a witness pair](Local/RationalBalancedCompression.lean)
with `BalancedOrbit.compressed`.
Use `OrbitWitness.balanced` to recover
membership from an explicit pair.

[Transport a balanced witness](Local/RationalOrbitWitness.lean)
with `OrbitWitness.transport`. Check
the seed codes and both exponent tables
on the given ranges.

[Change the representatives of a ratio](Local/RationalUnitRatioCongruence.lean).
Use `UnitColumn.ratio_congr` with column
equality on both arguments and unit
proofs for all four columns.

[Interpret a word as a pair of orbit witnesses](Local/RationalOrbitRead.lean)
with `orbitRead_iff`. The equivalence applies
to any word supplied to the fixed programs.

[Find a bounded witness word](Local/RationalBalancedWord.lean).
Apply `BalancedOrbit.word` with unit
seeds and the bound on exponent gaps.
The result gives the range and the
two witness conditions.

[Compute the ratio directly from the word](Local/RationalOrbitRowRead.lean).
Use `SeedUnits.word_ratio` to identify
the result as a unit and compare it with
the quotient from the decoded first rows.

[Recover the norm preimage](Local/RationalBalancedWordLift.lean) with
`OrbitRead.fixed_lift` for a fixed unit.
The three conclusions give a unit, its
subgroup membership and the norm equation.

[Unfold the bounded orbit test](Local/RationalOrbitWordFormula.lean)
with `orbitFormula_at`. Use
`orbitFormula_iff` to recover the
witness condition at a model point.

[Read the bounded search index](Local/RationalOrbitWordIndex.lean).
Use `orbitWordIndex_at` for the search
and `orbitTest_at` to interpret the
resulting range test.

[Test a unit for balanced membership](Local/RationalOrbitSearch.lean).
Use `OrbitGapBound.membership` for the
decision and `orbitRead_at_index` to
recover the witness when the search
index lies below its bound.

[Evaluate the orbit lift program](Local/RationalOrbitLiftProgram.lean)
with `orbitLiftWord_at`. It returns
the first row ratio computed from the
word at the search index.

[Supply the kernel norm lift](Local/RationalBalancedKernel.lean) with
`OrbitGapBound.kernel_lift` using unit
seeds and the bound on exponent gaps.

[Raise an orbit monomial to a power](Local/RationalOrbitScalePower.lean).
Use `PeriodicAction.scale_power` to
exchange a common multiplier of the
exponents for an outer power.

[Divide two orbit monomials](Local/RationalTableRatio.lean) with
`SeedUnits.table_ratio` and supply
equality of the exponent totals to
`SeedUnits.balanced_ratio`.

[Construct the multiplier for a chosen cell](Local/RationalPeakMultiplier.lean)
using `SeedUnits.peak` for a balanced unit
and `SeedUnits.peak_product` for its
multiplication law.

[Reduce shortening to a height estimate](Local/RationalPeakShortening.lean).
Apply `SeedUnits.peak_shortening` when
the product with one cell power is small
enough for `UnitColumn.quotient_height`
to give a strict decrease.

[Measure integral units by scaled height](Local/RationalUnitSize.lean).
Use `UnitColumn.size_congr` for changes
of representative, `UnitColumn.size_pos`
for positivity and `UnitColumn.size_mul`
to bound a product.

[Compare sizes of powers and products](Local/RationalUnitSizeProduct.lean).
Use `UnitColumn.identity` for the identity
unit and `UnitColumn.size_triple` to keep
a bound on the first two factors together.

[Estimate powers of integral units](Local/RationalUnitPowerHeight.lean)
with `UnitColumn.power_upper`. The
bound includes the identity size and
applies also at exponent zero.

[Prove expansion at the next step](Local/RationalUnitExpansion.lean)
with `UnitExpansion.step` once
multiplication by the given unit has
preserved or increased size.

[Bound unit powers from below](Local/RationalUnitGrowth.lean)
with `UnitExpansion.power_lower`.
Supply expansion, T ≥ 1 and the
first step from the identity.

[Read sizes along the sequence v^i w](Local/RationalUnitPowerProduct.lean).
Use `UnitColumn.pow_mul_zero` and
`UnitColumn.pow_mul_succ` for the
recurrence and `UnitColumn.pow_mul_cancel`
after multiplying by the inverse of w.

[Take one contraction step](Local/RationalUnitContraction.lean)
with `UnitContraction.step`. Supply
an upper bound for the size of v and
a strict lower bound for the initial
size in terms of the error.

[Obtain strict descent in height](Local/RationalUnitContractionPower.lean)
using `UnitContraction.power_drop`.
The comparison holds at any positive
exponent covered by the error bound.

[Reduce subgroup shortening to a cell test](Local/RationalPeakDescent.lean)
using `SeedUnits.descent`. With cell
size bound E the height threshold is
D times E^(n q) times the identity size.

[Bound the size before multiplication](Local/RationalUnitPowerUndo.lean)
with `UnitColumn.undo_mul` for a single
factor or `UnitColumn.undo_power` for
an arbitrary power.

[Estimate a product with equal exponents](Local/RationalUnitMixedPower.lean)
using `UnitColumn.mixed_power`. A
single bound on the product of the
two bases supplies the factor B^k.

[Bound an exponent by the size of a unit](Local/RationalUnitExponentBound.lean)
with `UnitExpansion.exponent_le`. Supply
the relation v z = w^m and the bounds
on a^N z and the inverse of w.

[Estimate the total of a complementary table](Local/RationalPeakExponent.lean).
Use `SeedUnits.complement_product` for
the power equation and `SeedUnits.peak_exponent`
for the bound from an expanding cell.

[Read an orbit monomial on prefixes](Local/RationalOrbitPrefixCell.lean)
using `PeriodicAction.cut_value_zero`,
`PeriodicAction.cut_value_succ` and
`cut_value_full`.

[Compute the size of a partial product](Local/RationalOrbitSlice.lean)
with `SeedUnits.slice_size`. The width
and cutoff travel together in the
parameter of the orbit monomial.

[Extend a mixed product by k factors](Local/RationalMixedPowerBlock.lean)
using `UnitColumn.mixed_block`.
For a nonempty block, bound the
size of the paired product by B.

[Track a mixed product under induction](Local/RationalOrbitMixedBound.lean)
with `mixedBound`. Use `mixedBound_iff`
to change presentations and
`SeedUnits.mixed_zero` to start.

[Advance the mixed bound](Local/RationalOrbitMixedStep.lean) with
`SeedUnits.mixed_step`. The hypothesis
`MixedCells` permits a zero exponent
at any cell lacking a product bound.

[Sum the exponents in a mixed estimate](Local/RationalOrbitMixedTable.lean)
using `SeedUnits.mixed_table`. The
factor for the full product is B raised
to the total weight of the table.

[Deduce an orbit gap bound](Local/RationalPeakGapBound.lean) from
`PeakBounds.exponents`. Use
`PeakBounds.expansion` for the
single-cell growth condition and
`sizeReader_at` for the bound.

[Specify evaluations at a finite set of places](Local/RationalPlaceSizes.lean)
using `PlaceSizes` and `PlaceComparison`.
Apply `PlaceSizes.congr` to replace
indices by equal ones.

[Apply the two product estimates](Local/RationalPlaceProducts.lean)
with `PlaceComparison.product_height`
and `PlaceComparison.factor_height`.
Use `PlaceComparison.size_le` to
bound a unit from all its evaluations.

[Bound an inverse by place evaluations](Local/RationalPlaceInverse.lean)
using `PlaceComparison.inverse_bound`.
Use the same positive lower bound at
all places and bound the multiplication
error using the size of the unit.

[Check contraction for one multiplier](Local/RationalPlaceContraction.lean)
using `PlaceComparison.contraction`.
Supply the upper bound at the chosen
place and a second bound away from it,
together with the coefficient estimates.

[Prove growth by a factor T](Local/RationalPlaceExpansion.lean)
using `PlaceComparison.first_size`
at the identity and
`PlaceComparison.expand_at` for
a product of two units.

[Estimate a product with disjoint peaks](Local/RationalPlaceMixedProduct.lean)
using `PlaceComparison.mixed_product`.
The factor with the smaller bound may
vary from one place to another.

[Set out the hypotheses on the seed units](Local/RationalPlacePeaks.lean)
with `PeakSchedule`, `PlaceBudget` and
`PlacePeaks`. Use `PlacePeaks.separate`
for the bound on pairs of distinct cells.

[Pass from place estimates to height tests](Local/RationalPlacePeakBounds.lean)
with `PlacePeaks.bounds` for expansion
and mixed products and `PlacePeaks.choose`
for the contracting cell.

[Use Gaussian integer samples as place sizes](Local/RationalGaussianPlaces.lean).
Read an evaluation with `gaussianSizes_at`
and apply `gaussian_comparison` to
obtain both product inequalities.

[Verify the numerical hypotheses for the place estimates](Local/RationalPlaceSchedule.lean)
using `scaled_budget`. Supply bounds
for the seed and full product errors
at the chosen precision Z.

[Set the precision for a linear defect](Local/RationalPlacePrecision.lean)
with `precision_budget` for error
relative to R or `linear_budget` for
error relative to the denominator Q.

[Build a row for a signed linear combination](Local/RationalGaussianDefectRow.lean)
with `defectRow`. Apply
`represents_defectRow` to read its
evaluation at an integral column.

[Evaluate a column with two signed rows](Local/RationalGaussianEvaluation.lean)
using `evaluate`. Read the coordinates
of `defect` using `re_defect` and
`im_defect`.

[Represent both Gaussian error coordinates by rows](Local/RationalGaussianDefectCoordinates.lean)
using `represents_re_defect` and
`represents_im_defect` for integral
rows, input columns and basis.

[Swap the columns in a Gaussian error bound](Local/RationalGaussianDefectSymmetry.lean)
using `re_symmetric` and `im_symmetric`.
The lemma `value_congr` transfers signed
values along equality of integral columns.

[Check Gaussian multiplication on basis pairs](Local/RationalGaussianBasisError.lean)
using `RationalRowEvaluation.basis_error`.
The conclusion bounds twice the ℓ¹
error on any two integral columns.

[Estimate a Gaussian sample on an integral column](Local/RationalGaussianBasisBound.lean)
with `RationalRowEvaluation.basis_bound`.
Supply integral rows and an ℓ¹ bound
on every standard column image.

[Test two integral rows at one place](Local/RationalGaussianRowTest.lean)
using `GaussianRowTest`. Apply
`GaussianRowTest.upper` to a unit and
`GaussianRowTest.product` to a pair
of units.

[Specify a rectangular family of row pairs](Local/RationalPlaceRows.lean)
using `PlaceRows`. Read a sample with
`PlaceRows.read_at`, check the basis
with `tests` and state the lower
comparison with `detects`.

[Derive the place comparison from integral rows](Local/RationalRowComparison.lean)
using `PlaceRows.comparison` with the
tests on all basis pairs and the
lower evaluation bound on units.

[Choose one precision for all rows](Local/RationalRowPrecision.lean)
using `rowPrecision` and
`PlaceRows.at_precision`. Test the
basis images and products at that
precision and supply the lower bound.

[Cover the rows of a matrix with evaluation coordinates](Local/RationalPlaceCoverage.lean)
using `PlaceRows.covers`. Repeated rows
are allowed. Apply `PlaceRows.attained`
to find a sample controlling the
height of the image.

[Certify detection by fixed matrices](Local/RationalPlaceDetection.lean)
with `PlaceRows.recovers`. Apply
`PlaceRows.detection` to obtain the
required lower bound for each unit.

[Convert a Gaussian error bound to a rational bound](Local/RationalRealDefectBound.lean)
with `RationalRowEvaluation.real_defect_bound`.
This retains the original error bound
for the real component.

[Apply a Gaussian test to two rows of a matrix](Local/RationalPairDefect.lean)
with `RationalRowEvaluation.pair_defect`.
Use the tested real and imaginary
rows at positions 2b and 2b+1 to
bound one paired difference.

[Estimate the product error for stacked rows](Local/RationalStackedDefect.lean)
with `PlaceRows.stacked.product_error`.
The row tests give an entry bound
of n q Δ on the difference between
the scaled pairing of the real row
sum and the signed matrix product.

[Bound the full residual for a stacked matrix](Local/RationalStackedResidual.lean)
with `PlaceRows.stacked.residual`.
Use the error in the real row sum
and all n q Gaussian tests to get
the entry bound Q (d A D + n q B).

[Reconstruct a pairing from its real row sum](Local/RationalRealReconstruction.lean)
with `PlaceRows.tests.reconstruct`.
The row tests and one estimate for
the sum give the two matrices and
their entry bounds.

[Evaluate an orbit sum on fixed columns](Local/RationalFixedOrbitSum.lean)
with `RationalCyclicProduct.scaledOrbit_fixed`.
Use `power_fixed` for the action of
any single power.

[Retract the cyclic trace in the original basis](Local/RationalTraceRetraction.lean)
with `CyclicInclusion.trace_retract`.
For the resulting trace matrix H,
the composite I P satisfies I P H = H.

[Project the orbit sum into the lower basis](Local/RationalRelativeTrace.lean)
with `relativeTrace`. Use
`CyclicInclusion.trace_factor` to
factor the orbit sum and
`CyclicInclusion.trace_unit` to
read the image of the unit.

[Certify a nonzero functional on the upper order](Local/RationalTraceFunctional.lean)
with `CyclicInclusion.trace_live`.
It suffices to check that β is
nonzero on the lower unit.

[Add one real row from an orbit](Local/RationalOrbitRowSum.lean)
using `PlaceRows.stacked.orbit_step`.
Use `PlaceRows.stacked.orbit_first`
for an untransformed row in block
zero.

[Sum the real rows of one orbit block](Local/RationalOrbitBlockSum.lean)
with `PlaceRows.stacked.orbit_block`.
Block i contributes the first block
sum times the i-th power of S.

[Reduce the sum of all real rows to the first block](Local/RationalOrbitRealSum.lean)
with `PlaceRows.stacked.orbit_sum`.
Multiply the first block sum on the
right by the sum of the first n
powers of the action.

[Bound all shifted standard columns](Local/RationalShiftedHeight.lean)
using `shifted_height`. The term
`orbitHeightBound` depends only on
S, the dimension d and the number
n of powers under consideration.

[Rewrite the shifted product of two columns](Local/RationalPowerProduct.lean)
with `RationalCyclicProduct.power_product`.
The resulting equality holds for
the matrix codes themselves.

[Move a linear map from the rows to the input](Local/RationalRowPrecomposition.lean)
with `RationalRowEvaluation.precompose`.
Use `precompose_defect` when the map
preserves the product being tested.

[Transport a Gaussian row test](Local/RationalShiftedTest.lean)
with `GaussianRowTest.shift`.
A single test and a periodic action
give uniform bounds for each shift
i below the period n.

[Test the orbit from its first block](Local/RationalOrbitBasisTests.lean)
with `PeriodicAction.orbit_tests`.
The action supplies the uniform
height bound used for all translates.

[Estimate the orbit sum from the lower basis](Local/RationalLowerTraceTest.lean)
with `CyclicInclusion.trace_error`.
Use the first block approximation
and the height of the relative trace
to bound the full error.

[Sum observation errors in the original orbit block](Local/RationalOrbitObservation.lean)
using `PlaceRows.stacked.observation_bound`.
Compare each real row with a reference
term using the same column of K and
the same two scales Q and c.

[Round a family of rows with shared parameters](Local/RationalRoundedRows.lean)
using `RationalIntegerRounding.roundedRows`.
Simplify the value at any index
with `roundedRows_at`.

[Transfer exact readings from the original basis](Local/RationalOrderRestriction.lean)
using `OrderProgram.read_bound`.
The uniform error bound is
`OrderProgram.restrictionBudget`.

[Build the Gaussian test for rounded rows](Local/RationalRoundedPlace.lean)
with `RoundedPlaceTest.test`.
Supply the two numerical estimates.
Integrality follows from the way
the rows are constructed.

[Normalize the basis matrix](Local/RationalOrderBasisMap.lean)
using `OrderProgram.basisMap`.
The map preserves multiplication,
and `OrderProgram.roundAt_error`
bounds each rounding error by one.

[Transform a functional pairing under a basis change](Local/RationalBasisMapPairing.lean).
Apply `form_of_action` on standard
columns to obtain
`OrderProgram.basisMap_form` for
the enlarged order.

[Estimate samples in the enlarged basis](Local/RationalBasisMapSamples.lean)
with `OrderProgram.enlarged_samples`.
The constant `OrderProgram.mapBound`
depends only on the order program.

[Obtain a Gaussian row test from entry bounds](Local/RationalSampleRowTest.lean).
Use `GaussianRowTest.of_bounds`
with room for the sum of both
coordinate bounds in each test.

[Obtain a rounded place test from original samples](Local/RationalOrderSampleTest.lean)
using `OrderProgram.sample_test`.
The coefficients `sampleSize` and
`sampleCost` depend only on the
order program and sample bounds.

[Restrict a row to the first block](Local/RationalFirstBlockRead.lean).
Theorem `inclusion_column` identifies
the standard columns, and
`read_inclusion` recovers the
initial row entries.

[Read a row on any chosen block](Local/RationalBlockRead.lean).
For the inclusion `block`, use
`block_standard` on standard columns
and `read_block` on row entries.
The substitution rule is `subst_block`.

[Certify integrality of a structure table](Local/RationalIntegerStructureTable.lean)
using `RationalStructureTable.table_integer`.
The bounded formula `integerColumns`
tests each prescribed product column.

[Apply two block shifts in succession](Local/RationalBlockShift.lean).
Use `step_at` for one block and
`two_steps` to compute the new
block and both coefficient factors
in their original order.

[Prove commutation by testing every block](Local/RationalBlockShiftCommutation.lean).
Use `swap_block` to compare the
two composites on one block and
`RationalBlockShift.commute` for
the full matrices.

[Transfer the zero or nonzero norm test](Local/RationalScaledFieldTest.lean).
Use `scaled_field_test` with the
scaled action identity for one
element and a nonsingular matrix J.

[Transfer the field laws along a power basis](Local/RationalPowerTransportField.lean).
Use `field_of_powerTransport` with
a nonsingular matrix J and a
regular operator in the target
field.

[Transport a power basis by checking the generator](Local/RationalGeneratorTransport.lean).
Use `entry_power` to recover each
basis action and `field_of_generator`
to transfer the field laws when
the change of basis is nonsingular.

[Verify the generator identity on the last column](Local/RationalKrylovTransport.lean).
Use `krylov_intertwine` to recover
the matrix identity and
`field_of_lastColumn` to apply
the field criterion.

[Read the entries of a Krylov matrix](Local/RationalKrylovIntegral.lean).
Use `krylov_cell` for the stored
code and `krylov_integral` for
integrality at a prime.

[Carry normalized eigenrows to another operator](Local/RationalEigenrowTransport.lean).
Use `unitEigenrow_mul` for a single
row or `unitEigenrow_product_row`
for a row of H J. The map J can
be rectangular.

[Turn a matrix congruence into equality](Local/RationalLargePrimeEquality.lean).
Use `exact_of_modAt` when the prime
exceeds `differenceHeight`. The
height test applies to the computed
difference for any two input codes.

[Recover the natural remainders from a matrix congruence](Local/RationalNaturalReading.lean).
Use `natural_reading` on entries
with the literal codes for two
natural numbers.

[Exclude fixed vectors at an intermediate power](Local/RationalFieldPeriod.lean).
Use `field_nonfixed` to obtain a
nonzero determinant for U^j − I
at 0 < j < N.

[Verify an integral cycle in a field](Local/RationalFieldCycle.lean).
Use `cycle_of_field` for a regular
integral operator of exact order N
and `freePowers_at` to recover the
determinant test at a later index.

[Check a field using a rectangular embedding](Local/RationalSubfieldCriterion.lean).
Use `transportAt` for the matrix
identity at x. Apply
`field_of_transport` with that
identity at all x and a left
inverse of the embedding.

[Turn injectivity into a computed left inverse](Local/RationalInjectiveRetraction.lean).
Apply `left_inverse_of_injective`
after proving that an arbitrary
column sent to zero is zero.

[Test an ideal row inside a bounded search](Local/RationalBlockIndicator.lean).
Use `blockBit_cases` at any arity. At arity
one, `blockBit_iff` relates a result of one to
the predicate `occupied` used for counting.

[Read an occupied row at a class address](Local/RationalClassRow.lean).
Use `classRow_iff` to separate class acceptance
from occupancy. Use `classRow_bounds` to put
the two indices inside one rectangular range.

[Evaluate the forward or reverse word map](Local/RationalClassRowMaps.lean).
Use `classPush_at` with a target address or
`classPull_at` with a source address. Apply
`rowTest` at the target to check membership
in the subideal.

[Prepare the ideals for a row transfer](Local/RationalKernelRowEdge.lean).
Apply `row_edge` to two accepted addresses.
It gives fullness, the inclusion at the target
and the degree at the reference ideal.

[Push an accepted row to the target class](Local/RationalClassRowProduct.lean).
Use `class_product` after bounding the scaled
size by v. It gives target acceptance, kernel
membership, the exact size and a left inverse.

[Pull a target row back to the source class](Local/RationalClassRowDivision.lean).
Apply `class_division` with target acceptance
and `rowTest`. The returned row satisfies the
size bound required for `class_product`.

[Transport an earlier row test](Local/RationalClassRowEarlier.lean).
Apply `class_earlier` with `separates` and the
scaled size bound to move the test in either
direction across a class product.

[Test for a preimage with a single bit](Local/RationalClassRowTest.lean).
Use `rowTestBit_iff` for kernel membership.
On an accepted target, use `rowTestBit_image`
to check the computed inverse and its size bound.

[Encode class rows in order of relative size](Local/RationalClassRowBox.lean).
Use `row_position` to recover the size, address
and word. For a row of size at most t,
`row_prefix` places its code below `rawLimit`
for t at the original cutoff.

[Remove copies of a row at other grades](Local/RationalClassRowFilter.lean).
Apply `raw_entry` to a retained position to
recover the row and its exact size. Use
`raw_position` for the converse direction.

[Select a retained position by rank](Local/RationalClassRowSearch.lean).
Use `rowTotal` for counts through a grade threshold.
Apply `row_select` to a rank below the full count
to obtain the position bound, acceptance and rank.

[Move between a class row and its index](Local/RationalClassRowIndex.lean).
Use `row_index_at` to read all three coordinates
of an accepted row at its rank. Use `index_entry`
to recover the index from the decoded row.

[Use the sorted sizes at a fixed cutoff](Local/RationalClassRowOrder.lean).
Apply `index_size_mono` to compare sizes at
two indices. Apply `index_prefix` to turn a
size comparison into a rank comparison.

[Identify a row by its two coordinates](Local/RationalClassRowRecovery.lean).
Use `index_unique` when both the address and
word agree. Use `index_bound` with a bound on
the count through the row’s own size.

[Compute kernel operations at an index](Local/RationalIndexedKernel.lean).
With both coordinates known, use `indexPush_at`
or `indexPull_at` to reduce to the word maps.
Apply `indexTest_at` for the membership test.

[Apply multiplication at a valid index](Local/RationalIndexedProduct.lean).
Give `index_product` the bound on the scaled size.
It returns the target bounds and class, exact
size, divisibility and a left inverse.

[Recover an index by division](Local/RationalIndexedDivision.lean).
Apply `index_division` to an in-range target
satisfying `indexTest`. It supplies a preimage
with the size bound needed for multiplication.

[Compare divisibility before and after multiplication](Local/RationalIndexedEarlier.lean).
Apply `index_earlier` to an earlier test with
a separation witness. The equivalence works
in either direction within the size cutoff.

[Change the cutoff of an occupied word](Local/RationalBlockResize.lean).
Use `resize_spec` when the relative size fits
the new cutoff. Apply `resize_inverse` to return
to the original word.

[Keep the class address fixed when changing cutoffs](Local/RationalClassRowCutoff.lean).
Apply `class_resize` to obtain acceptance, the
size identity and the inverse on words.

[Change the cutoff at an index](Local/RationalIndexResize.lean).
Apply `resize_index` with the size bound for the
new cutoff. It gives the target range, size,
class and the inverse on indices.

[Compare a prefix with the smaller table](Local/RationalPrefixResize.lean).
For `t ≤ v`, use `resize_down` on indices below
the prefix count at cutoff v. Use `resize_up` on
indices below the total count at cutoff t.

[Replace a prefix count by a whole table count](Local/RationalPrefixCount.lean).
Apply `prefix_count` with `t ≤ v`. The result
allows a bound at cutoff t to be used in any
larger table.

[Turn linear count bounds into strict index bounds](Local/RationalIndexLinear.lean).
Use `index_bound_of_count` for the bound at the
size of a valid row and `table_bound_of_count`
for the bound at the full cutoff. Apply
`count_bound_of_pos` to remove the positivity
premise from a full count bound.

[Pack the class address and word into a rectangle](Local/RationalFlatRows.lean).
Use `flat_entry` to decode an accepted position.
Use `flat_position` to place an accepted row in
range and recover its two coordinates.

[Move between the two encodings](Local/RationalFlatProjection.lean).
Use `erase_size` to keep just the class address
and word. Use `restore_size` to recover the
graded position from the retained pair.

[Count occupied pairs with the packed test](Local/RationalFlatCount.lean).
Use `flatProgram_at` to evaluate the program
and `flat_kept` to interpret the retention
condition used by `flatTotal`.

[Replace the graded count by a rectangular count](Local/RationalFlatComparison.lean).
Use `rowTotal_flat` at a fixed cutoff. Use
`prefix_flat` to count a prefix by the rectangle
at the smaller cutoff.

[Group the rectangular count by class](Local/RationalFlatBlock.lean).
Use `flatTotal_blocks` for the outer sum,
`flatBlock_at` for the inner sum and
`flatCell_at` for its individual terms.

[Identify the nonzero part of a class block](Local/RationalClassRowMember.lean).
Use `classRow_member` inside the class word
range and `classRow_tail` beyond it. Use
`classRow_inactive` for a rejected address.

[Evaluate one block of the rectangular sum](Local/RationalFlatLattice.lean).
For an accepted address, use `flatBlock_active`
to obtain the zero coset count. For a rejected
address, use `flatBlock_inactive`.

[Bound the number of words per class](Local/RationalWordLimitBound.lean).
Use `wordLimit_bound` for positive dimension
and cutoff. The factor `wordFactor` is independent
of the cutoff.

[Bound the table using the order data](Local/RationalTableBound.lean).
Use `table_count_bound` at any cutoff and
`prefix_count_bound` through a smaller threshold.
For a valid index, `table_index_bound` gives
the strict bound in terms of its row size.

[Expand a prefix into contributions from classes](Local/RationalPrefixBlocks.lean).
Apply `prefix_blocks` to the threshold bound.
Then use `class_contribution` to read each
summand as a lattice count times the class bit.

[Obtain the surface estimate for one class](Local/RationalClassSurface.lean).
Apply `class_surface` with a positive threshold
and a proof that the class bit is one. The
estimate uses the full orbit count as its
reference.

[Obtain a common bound for class totals](Local/RationalClassFamily.lean).
Give `class_family` a partition of each total
into h active block counts and a bound on h
by the address limit. Use `class_surface_pos`
for positivity of the coefficient.

[Filter the class addresses by value](Local/RationalClassMask.lean).
Use `ClassMask.position_spec` for an active
address with the requested value. For an
index below the count, `ClassMask.address_spec`
recovers both tests and the original index.

[Read a masked row or a class cell](Local/RationalMaskedRows.lean).
Use `ClassMask.test_iff` for the label and
size conditions and `ClassMask.test_bit`
for the Boolean range. Apply `ClassMask.cells_at`
to decode a cell at threshold t.

[Evaluate the two class mask programs](Local/RationalMaskMaps.lean).
Use `ClassMask.project_at` to expand the
cell address of a row and `ClassMask.restore_at`
to read the row index from a cell.

[Recover the row after projection](Local/RationalMaskForward.lean).
Apply `ClassMask.forward` with the order data,
the occupied index bound and a successful
row test. The test supplies the size bound
needed for resizing.

[Recover the cell after restoring its row](Local/RationalMaskReverse.lean).
Apply `ClassMask.reverse` with t ≤ v and
an accepted cell in range. Acceptance supplies
a word below the block width, so the width
is positive.

[Replace a row sum by a cell sum](Local/RationalMaskedTotal.lean).
Apply `ClassMask.total` with the order data
and t ≤ v to move the count to the grid of
retained classes and words at t.

[Partition a cell sum into active blocks](Local/RationalMaskedBlock.lean).
Use `ClassMask.block_at` to evaluate one block.
Give `ClassMask.partition` the total cell sum
and an equality identifying the block count
with the retained class count.

[Prove equality of two class counts](Local/RationalMaskTransport.lean).
Use `ClassMask.count_eq` with order data
for each mask and two proofs of `transports`
with the programs reversed. Only active
matches require checking.

[Extend row sizes by the cutoff](Local/RationalPaddedSize.lean).
Use `padded_active` below the full count and
`padded_tail` at or beyond it. Apply `padded_mono`
even when the two indices straddle that boundary.

[Allow extra positions in the size table](Local/RationalPaddedBound.lean).
Use `padded_length` to bound the full count by
`C·v`. Apply `padded_bounds` anywhere below this
bound, including the unused part of the interval.

[Use the size program in a generated model](Local/RationalTableSizes.lean).
Apply `tableSizes_sorted` for any prefix and
`tableSizes_bounds` for the two pointwise
estimates below C times the cutoff.

[Cancel equal products or recover a source index](Local/RationalIndexedCancellation.lean).
Use `index_cancel` with both size bounds.
Apply `index_preimage` to a valid index that
passes the divisibility test.

[Evaluate table multiplication at the cutoff](Local/RationalTableProduct.lean).
Use `tableProduct_at` when the input is occupied
and its scaled size fits. Apply `product_input`
to recover these conditions from an output below
the reserved endpoint.

[Use the table multiplication laws inside the interval](Local/RationalTableProductImage.lean).
Apply `product_inside` to check the range of an
eligible product. Use `product_image` for its size
and class, and `product_cancel` for uniqueness.

[Handle overflow and divisibility](Local/RationalTableProductCut.lean).
Use `product_cut` when the output reaches the
endpoint. Apply `product_preimage` at an occupied
target passing the test to obtain a source below
the endpoint.

[Check divisibility after multiplication](Local/RationalTableProductTest.lean).
Use `product_earlier` to move a separated test
between source and target. Use `product_test`
for the current factor at a target in range.

[Compile a list of kernels into a table](Local/RationalTableProgram.lean).
Set the two multiplier programs and the modulus
program in `ClassTable`. Use `tableProducts_at`
to read multiplication at a factor and row.

[Compute labels through the class address](Local/RationalTableLabels.lean).
Use `tableLabels_at` to read the class label.
Supply `product_label` with the action law on
the source class and the product range bound.

[Use the certificates for a list of factors](Local/RationalTableFactors.lean).
Supply `ClassTable.Valid` with the common data
and the pair and separation witnesses. Apply
`Valid.length` to bound the count and
`Valid.occupied` for an in-range product.

[Read the class table laws in a generated model](Local/RationalTableModel.lean).
Use `Valid.cancel` and `Valid.size` for products in
range. Use `Valid.cut` for the lower bound when
the output falls outside the interval.

[Transport labels at an in-range product](Local/RationalTableAction.lean).
Supply `Acts` on active addresses and a column
bound to `Valid.action`. Use `Valid.active` to
extract class acceptance from occupancy.

[Take the order as a full reference ideal](Local/RationalOrderIdeal.lean).
Use `order_ideal` for the identity lattice
and `order_unit` for an explicit nonzero
member of relative size one.

[Recognize a generator from its relative size](Local/RationalUnitSpan.lean).
Apply `unit_span` at relative size one. For
a nonzero generator, use `unit_divides` for
other members and `unit_homothety` for the
identity class.

[Find a size one entry at positive cutoff](Local/RationalUnitMember.lean).
Use `unit_index` for the range, size and class
of `unitIndex`. The construction works with the
chosen representative of the principal class.

[Compare two occupied words of relative size one](Local/RationalUnitBlock.lean).
Use `block_unit_unique` in a fixed ideal.
For class rows, apply `class_unit_address`
to identify the principal address and
`class_unit_word` to compare the words there.

[Identify an occupied index of size one](Local/RationalUnitIndex.lean).
Use `unit_address` for its class and
`unit_unique` to compare two such indices
at a common cutoff.

[Read the first occupied row](Local/RationalUnitRow.lean).
At positive cutoff, use `unit_row` for its size
and class. Use `unit_only` to recognize zero
from occupancy and size one.

[Separate the first row from later occupied rows](Local/RationalUnitPrefix.lean).
Use `unit_prefix` for the initial count and
`nonunit_size` to bound the size at a nonzero
index below the occupied count.

[Use the unit row of a valid class table](Local/RationalTableUnit.lean).
Apply `Valid.unit` for the initial entry and
`Valid.unit_action` for any label fixed by the
principal class. Use `Valid.nonunit` at other
occupied indices.

[Read an occupied row as an ideal and a member](Local/RationalTableEntry.lean).
Apply `Valid.entry` to obtain the properties of
`basisAt` and `memberAt`, the exact relative
size and the cutoff bound.

[Rule out a right inverse modulo p](Local/RationalSingularResidue.lean).
For integral B and U, apply `no_identity_key`
when the prime p divides the absolute
determinant of B.

[Find a collision among square matrix residues](Local/RationalSingularCollision.lean).
Apply `square_collision` at a model point with
a prime divisor of the absolute determinant.
It gives two distinct indices in the same
bounded enumeration.

[Convert a collision into a kernel vector](Local/RationalResidueKernelColumn.lean).
For positive dimension and modulus, use
`kernel_column` with different input keys and
equal product keys. It provides both the
nonzero residue Z and the quotient in `BZ = pY`.

[Find a nonzero null vector modulo a prime](Local/RationalModularNullVector.lean).
Apply `modular_null_vector` with a positive
dimension, integrality and a prime divisor of
the absolute determinant. The result includes
an integral quotient of the image by p.

[Use coordinates in a full ideal to test kernel membership](Local/RationalCoordinateAnnihilator.lean).
Apply `coordinate_annihilator` to a positive
modulus p and a relation `BZ = pY` for the
coordinate matrix B of an integral member X.
The quotient of ZX by p lies in the ideal.

[Find a nonzero annihilator modulo a prime](Local/RationalAnnihilatorWitness.lean).
Use `annihilator_witness` when p divides the
relative size of X in A. This divisibility
accounts for the index of A in the ambient
order.

[Replace an annihilator Z by a multiple modulo m](Local/RationalAnnihilatorMultiple.lean).
Use `kernel_of_multiple` for a given equation
`T = ZU + mW` or `kernel_congr_multiple` when
T and ZU have the same residue key.

[Find a bounded prime and an annihilator together](Local/RationalIdealFactor.lean).
Apply `ideal_factor_witness` to an ideal member
whose relative size lies between two and v.
It returns the prime, the divisibility proof
and a nonzero annihilator modulo that prime.

[Bound the index of a kernel on the order](Local/RationalKernelNonunit.lean).
Apply `kernel_nonunit` to an integral T that
is nonzero modulo a positive p, or use
`kernel_nonunit_at` in a generated model.
The argument does not require primality.

[Use kernel inclusion to compare degrees](Local/RationalKernelInclusion.lean).
If the kernel of Z lies in that of T, apply
`kernel_degree_le` for the bound on the degree
of T. Give the opposite bound to
`kernel_reverse_member` to recover membership
in the kernel of Z.

[Test for zero and extend a congruence modulo p](Local/RationalResidueMultiples.lean).
Use `border_iff_key_zero` for the zero test.
Given matching keys of T and ZU, apply
`residue_multiple` to preserve vanishing or
`residue_extend` to multiply by a further a.

[Compare kernels after multiplication modulo m](Local/RationalKernelMultiples.lean).
Give `kernel_columns_multiple` the matching
residue keys of T and ZU to get the inclusion.
Use `kernel_degree_multiple` for the resulting
upper bound on the degree of T.

[Replace the multiplier by a congruent column](Local/RationalKernelResidues.lean).
Use `unit_multiple_key` for the residue
identity of Z and Ze, where e is the unit.
Then `kernel_degree_residue` identifies the
degrees of T and Z given equal residue keys.

[Read the flag and score of a residue multiple](Local/RationalResidueCandidates.lean).
Use `residueActive_at` and `residueScore_at`
to evaluate both programs at the same address.
Theorem `residueFlag_iff` identifies a nonzero
flag with a nonzero residue modulo p.

[Use an arbitrary integral multiplier U in the search](Local/RationalResidueTrial.lean).
Apply `residue_trial` when T agrees with ZU
modulo p and has nonzero residue. The key of
U gives an admissible address with exactly
the kernel degree of T as its score.

[Choose the nonzero multiple of minimum kernel index](Local/RationalResidueMinimum.lean).
For `residueMinimum E e d p Z`, apply
`residue_minimum` to obtain integrality and
a nonzero residue. Use `residue_minimal`
to compare with any nonzero T congruent
to ZU modulo p for integral U.

[Test membership in the kernel by a product](Local/RationalOrderKernelTest.lean).
For a member X of a full ideal A, use
`kernel_scale_iff` to test whether TX lies in
pA. On the order, `order_kernel_iff` checks
vanishing modulo p and `kernel_reassociate`
moves one factor into the multiplier.

[Cancel a factor outside the minimizing kernel](Local/RationalPrimeKernel.lean).
Apply `minimum_degree_mul` when X lies outside
the kernel of the chosen R. The resulting
index inequality lets `minimum_kernel_prime`
deduce that Y belongs to this kernel whenever
XY does.

[Obtain a prime kernel in a generated model](Local/RationalPrimeKernelWitness.lean).
Use `prime_kernel_multiple` to find U and a
`PrimeKernel` proof for ZU. Apply its `cancel`
field to products and `PrimeKernel.proper`
to exclude the unit.

[Expand algebra powers one step at a time](Local/RationalPowerSteps.lean).
Use `powerValue_zero` at the initial exponent
and `powerValue_succ` to obtain multiplication
by U at the next exponent.

[Exclude every power from a prime kernel](Local/RationalPrimeKernelPowers.lean).
Use `PrimeKernel.power_out` with the integral
column R, a proof that R lies outside the
kernel and an arbitrary exponent term N.

[Use an explicit quotient to prove kernel membership](Local/RationalOrderKernelComplement.lean).
For an integral multiple of the modulus p,
apply `order_kernel_scaled`. For a product
ZW with quotient F, use `kernel_complement`.

[Split the unit at a column R outside a prime kernel](Local/RationalPrimeKernelSplit.lean).
At a generated model point, `PrimeKernel.split`
gives integral columns satisfying `Z = RP`,
`Z + W = e` and `ZW = pF`, with Z outside the
kernel and W inside.

[Prove the four-term Bézout identity](Local/RationalPatchedBezout.lean).
Use `patched_bezout_identity` for the equality
in a commutative algebra. With an integral basis
and integral e, S, Z, W, P and F, use
`patched_bezout` to obtain `bezoutFour`.

[Interchange two quotients and compute the new product](Local/RationalQuotientInterchange.lean).
Use `quotient_interchange` for GZ = TF under
the positive common scalar p. Apply
`patched_product` to compute the quotient
of (ZS + W)T from those of TS and TW.

[Certify a kernel pair from integral data](Local/RationalPatchedPair.lean).
Supply `patched_pair` with `TS = pR`, `Z = RP`,
`Z + W = e`, `ZW = pF` and `TW = pG`.
For positive p the result pairs T with ZS + W
and records the quotient ZR + G.

[Find a partner from one product equation](Local/RationalPrimeKernelPair.lean).
At a generated model point, use
`PrimeKernel.pair` with integral S and R
such that `TS = pR` and R lies outside the
kernel of T. It supplies the partner, quotient
and Bézout coefficients.

[Use the local maximality criterion](Local/RationalOrderMaximalAt.lean).
At a generated model point, give
`MaximalAt.witness` a full ideal A and a
multiplier T outside pO. It supplies an
integral S in A with TS outside pA.

[Test whether T sends A into mA](Local/RationalStabilizerColumns.lean).
Use `stabilizer_column` for the product
on one generator and `stabilizer_columns`
to test all columns against the kernel.

[Replace the column test by an index](Local/RationalStabilizerDegree.lean).
Use `stabilizer_degree` to pass between the
image condition and index one. Apply
`stabilizer_image` to compute the quotient
for an individual ideal member.

[Check a full ideal via its class](Local/RationalStabilizerClass.lean).
Use `stabilizer_transfer` for homothetic
ideals or `stabilizer_class` for the chosen
representative. Both use the index-one test.

[Find a common denominator for the classes](Local/RationalClassDenominator.lean).
Use `lattice_of_index_dvd` for an arbitrary
integral column or `ideal_denominator` for
the unit. At an active class apply
`class_denominator` directly.

[Read a dilation test in ideal coordinates](Local/RationalStabilizerCoordinates.lean).
Apply `dilation_coordinates` to X = AY.
For the product of an integral column and
one generator of A, use `stabilizer_coordinates`
to obtain the divisibility test directly.

[Obtain a divisible multiple of T](Local/RationalStabilizerMultiple.lean).
Use `stabilizer_multiple` with the image
condition and a multiple of the unit in A.
The quotient belongs to the same ideal.

[Remove a coprime factor from a congruence](Local/RationalCoprimeScale.lean).
Use `coprime_scale` with m ≥ 2, coprime C and m,
and the equality CT = mY for integral columns
T and Y.

[Check local maximality up to the class bound](Local/RationalClassMaximalAt.lean).
Use `class_maximal_at` at larger primes.
For any table, `ClassTable.maximal_below`
needs the order data and `MaximalAt` only
for primes at most the class bound.

[Impose divisibility of WX by C](Local/RationalCongruenceRestriction.lean).
Apply `restriction_full` for a full integral
basis and `restriction_iff` to recover both
the original membership and the congruence.

[Check the two inclusions for multipliers](Local/RationalStabilizerInside.lean).
Apply `stabilizer_scaled` to any integral
column. Use `stabilizer_inside` with Ce in A
to deduce membership of a multiplier in A.

[Compute a multiplier at a smaller denominator](Local/RationalStabilizerDescent.lean).
Use `stabilizer_descent` for positive C and m
when Ce belongs to A. It supplies the integral
quotient and its action on A.

[Multiply two stabilizers at denominator C](Local/RationalStabilizerProduct.lean).
Given an integral quotient Z with XY = CZ,
apply `stabilizer_product` to the image
conditions for X and Y to obtain the same
condition for Z.

[Unfold the recursion for the multiplier basis](Local/RationalStabilizerStages.lean).
Use `stage_zero` for the identity basis
and `stage_succ` for the restriction at
the next column.

[Work with a prefix of lattice tests](Local/RationalLatticeColumnPrefix.lean).
Use `columnsIn_zero` at the empty prefix.
Apply `columnsIn_succ` to separate the last
test or append it to the previous tests.

[Check the stage basis before testing membership](Local/RationalStabilizerFull.lean).
Use `stage_full` for any j ≤ d with positive
C, a full ideal and the order data.

[Characterize membership in the computed basis](Local/RationalStabilizerMembership.lean).
Use `stage_membership` to recover the first
j column tests. For the final basis apply
`stabilizer_membership` to pass directly to
the multiplier condition.

[Evaluate the stabilizer search programs](Local/RationalStabilizerScore.lean).
Use `stabilizerActive_at` to recover the
class bit and `stabilizerScore_at` to read
the index at the common denominator.

[Use the least stabilizer index](Local/RationalStabilizerMinimum.lean).
Apply `stabilizer_minimum` for the class bit
and `stabilizer_minimal` for the comparison
with a specified active address.

[Use an index bound to reverse inclusion](Local/RationalLatticeMinimalIndex.lean).
Give `minimal_index_mem` the membership of
all columns of B in A and an upper bound on
the index of B by the index of A.

[Test an active stabilizer containing the minimizer](Local/RationalStabilizerRigidity.lean).
Apply `stabilizer_rigid` at the common
denominator C. At Cm with positive m,
`stabilizer_lift` supplies the integral
quotient in the minimizing lattice.

[Read the table for the scaled lattice](Local/RationalOverorderTable.lean).
Use `overTable_at` when j < d to recover
the proposed factor matrix for generator j.
The decoding step requires no closure test.

[Check the scaled product condition](Local/RationalStabilizerClosure.lean).
Use `stabilizer_contains` for multiples of C
and `stabilizer_generator` for one generator.
For `stabilizer_closure` also supply Ce in A.

[Verify the coordinates of multiplication](Local/RationalOverorderAction.lean).
Use `over_action` for integrality and the
factorization of a single matrix. Apply
`over_integral` for the complete table.

[Bound the entries of a matrix family](Local/RationalBasisBound.lean).
Use `basis_bound` for a uniform bound
`basisBound E d` obtained by summing
the d column heights in each of d matrices.

[Compare products of basis vectors](Local/RationalOverorderSymmetry.lean).
Use `over_column` for the factor identity at
a pair of indices. Apply `over_symmetric`
to interchange the indices at a fixed j.

[Compare one column of the regular actions](Local/RationalOverorderRegular.lean).
Use `over_regular_column` at j < d. The
argument X may be any rational column.

[Change coordinates on a product](Local/RationalOverorderChange.lean).
Use `over_change` for the full regular
matrix and `over_product` for the product
of any two rational columns.

[Read the scaled unit in the new basis](Local/RationalOverorderUnit.lean).
For a full ideal and positive C apply
`over_unit` to obtain integrality of
`overUnit` and the identity Gu = Ce.

[Prove the unit laws in the new coordinates](Local/RationalOverorderScalar.lean).
Use `over_scalar` when GU = CX. For GU = Ce
apply `over_left_unit` to the regular action
and `over_right_unit` at each basis index.

[Multiply the new basis matrices](Local/RationalOverorderAssociativity.lean).
Apply `over_assoc` to replace a product of
two actions with one regular action or
`over_commute` to reverse their order.

[Verify the commutative rational algebra](Local/RationalOverorderAlgebra.lean).
Apply `over_algebra` with the order data,
a full integral G, positive C, the product
condition and an equality GU = Ce.

[Check the field disjunction after changing basis](Local/RationalOverorderField.lean).
Use `transfer_field_test` for a matrix identity
AR = SG. Give `over_field_at` the change of
basis identity for the regular action at X.

[Construct the order in basis G/C](Local/RationalOverorderData.lean).
Use `over_data` with an integral unit column
and the product condition. For the stabilizer
of a full ideal containing Ce, use
`stabilizer_order` directly.

[Transport an action through a lattice map](Local/RationalLatticeActionTransport.lean).
Use `transport_columns` with A = KL, LP = SB
and KS = RG. Verify integrality of P and
R(GB) and full integral rank of A.

[Move a scale through a product of bases](Local/RationalLatticeChainScale.lean).
Use `scaled_chain` for the matrix product.
Use `cancel_chain_scale` to recover a scaled
column identity before applying G.

[View an overorder ideal in the original basis](Local/RationalOverorderIdeal.lean).
Use `over_old_action` to check the action
of one integral X on GB. Use `over_ideal`
for the full ideal statement.

[Check the action of a generator on GB](Local/RationalOverorderGenerators.lean).
Apply `over_generator` at j < d with the
original ideal containing Ce and the full
ideal B of the computed overorder.

[Obtain inclusion at the bounded representative](Local/RationalOverorderInclusion.lean).
Apply `over_inclusion` to the full overorder
ideal B. It supplies membership of each
column of G in the new stabilizer lattice.

[Transport the multiplier at denominator m](Local/RationalOverorderMultiplier.lean).
Use `over_multiplier` with the action of
T on B. The denominator for GT acting on
the transported ideal GB is Cm.

[Reflect divisibility through G](Local/RationalOverorderDivisibility.lean).
Use `over_divisible` with a full integral G,
positive m and the identity GT = mY. Check
that Y belongs to the lattice of G.

[Choose an overorder from the original data](Local/RationalMaximalOrderProgram.lean).
Bundle the four inputs in `OrderProgram`.
Use `OrderProgram.chosen` for the ideal and
denominator and `OrderProgram.enlarged_data`
for the order in the computed basis.

[Apply the divisibility test in the new order](Local/RationalMaximalOrderTest.lean).
Use `OrderProgram.maximal_test` with a full
ideal B of the enlarged order, integral T,
positive m and the condition TB ⊆ mB.

[Reuse maximality across prime tables](Local/RationalMaximalOrder.lean).
Obtain `OrderProgram.enlarged_maximal`
from the original order data. Its `test`
field supplies `ClassTable.maximal_of_all`
at each cutoff.

[Read the embedding in the chosen basis](Local/RationalMaximalOrderEmbedding.lean).
Use `OrderProgram.basis_data` for the unit,
`OrderProgram.basis_contains` for original
integral elements and `OrderProgram.basis_change`
for multiplication matrices.

[Find a partner under local maximality](Local/RationalMaximalKernelPair.lean).
Use `PrimeKernel.quotient_out` for the equation
`TS = pR` with S inside the kernel and R outside.
Use `PrimeKernel.paired` for the full kernel
pair certificate.

[Test whether V is a multiple of T modulo p](Local/RationalKernelRepresentative.lean).
Given a partner S and `VS = pF`, apply
`partner_residue`. It gives an integral
`U = VI + FL` with the same residue key for
V and TU.

[Turn kernel inclusion into a residue multiple](Local/RationalKernelReplacement.lean).
Use `KernelLE.multiple` with a partner for T and
an integral V whose kernel contains that of T.
Use `PrimeKernel.replace` when T has prime kernel
and `MaximalAt` holds.

[Construct separators at coprime moduli](Local/RationalCoprimeSeparation.lean).
Use `coprime_separation` for coprime p and q
with q at least two. Use `prime_separation`
for distinct primes. Both give the columns
and the integral quotients explicitly.

[Separate prime kernels using a distinguishing column](Local/RationalPrimeKernelSeparation.lean).
Give `PrimeKernel.separate` an integral column
in the second kernel and outside the first.
Apply `separates_symm` to reverse the order
of the kernel tests and their witnesses.

[Use an equality between modulus terms](Local/RationalPrimeKernelCongruence.lean).
Apply `kernel_at_modulus` for membership,
`KernelLE.change_modulus` for inclusion and
`PrimeKernel.change_modulus` for the full
prime kernel property.

[Separate a candidate from an earlier prime kernel](Local/RationalDistinctPrimeKernels.lean).
Apply `PrimeKernel.distinct` with both prime
moduli. When the moduli agree, show that the
candidate kernel is not contained in the
earlier one.

[Compute the kernel inclusion bit](Local/RationalKernelColumnsTest.lean).
Use `kernelLeBit_iff` to read a result of one
as inclusion of the kernel of T in that of V.
Theorem `kernelLE_iff` gives the equivalent
test on generating columns.

[Locate a witness to failure of column inclusion](Local/RationalMissingColumn.lean).
Apply `missingColumn_spec` when the columns
of G fail the test for A. To show every
earlier column belongs to A, use
`missingColumn_before`.

[Compute a witness under local maximality](Local/RationalMaximalSeed.lean).
For a nonzero residue T and full ideal A,
use `MaximalAt.outside` to certify that
`outsideMember` belongs to A and lies outside
the kernel of T on A.

[Compute the quotient outside a prime kernel](Local/RationalKernelSeed.lean).
Give `PrimeKernel.seed` the local maximality
hypothesis to obtain `TS = pR` for the terms
`kernelSeed` and `seedValue` and certify that
R lies outside the kernel.

[Use the computed partner of a prime kernel](Local/RationalKernelPartner.lean).
Apply `PrimeKernel.partner_spec` with local
maximality and a positive modulus. It gives
a quotient and four Bézout coefficients for T
paired with `kernelPartner E e d T p`.

[Populate the second multiplier of a class table](Local/RationalTablePartners.lean).
Use `right_partner` to evaluate `withPartners`
at one address. For a prime kernel at a positive
modulus, use `partner_at` with local maximality
to obtain the pair certificate.

[Validate a list of prime kernels](Local/RationalPrimeList.lean).
Use `PrimeList.valid` with order data, a full
reference ideal, the capacity bound and
`MaximalBelow`. The list condition excludes
containment in earlier kernels at the same
prime.

[Test whether one address covers another](Local/RationalKernelCoverTest.lean).
Use `scan_iff` to read a match at i and j
as two active flags, equal moduli and a
successful inclusion test for j in i.

[Use the scan on prime kernel candidates](Local/RationalKernelScan.lean).
Apply `Candidates.matches_iff` to interpret a
match as inclusion at the same prime. Use
`Candidates.laws` to apply the general results
on first covers.

[Read the retained list](Local/RationalRetainedKernels.lean).
Use `retained_at` to recover the original
modulus and multiplier and `Candidates.kept`
to verify activity. Apply `Candidates.primeList`
to obtain the list conditions.

[Verify coverage after removing redundant kernels](Local/RationalRetainedCoverage.lean).
Give `Candidates.cover` the `CandidateCover`
property on the original list. For each prime
kernel up to the cutoff it returns a retained
position with the same modulus and a containing
kernel.

[Test primality of a kernel by degree](Local/RationalKernelDegreeTest.lean).
Apply `primeKernel_iff_degree` to a nonzero
residue T. Compare its index on the order
with the index of each nonzero trial multiple
of T at a positive modulus p.

[Read the kernel stability bit](Local/RationalStableKernelBit.lean).
Use `kernelPrimeBit_cases` for the two possible
values and `kernelPrimeBit_spec` to replace
equality to one with the bounded formula
`kernelStable`.

[Decide the prime kernel property](Local/RationalDecidePrimeKernel.lean).
Use `kernelPrimeBit_iff` at a generated model
point with order data, a positive modulus and
an integral T. The test itself checks that T
has nonzero residue.

[Transfer primality between representatives](Local/RationalPrimeKernelResidues.lean).
Given equal residue keys, apply
`kernelLE_of_residue` to transfer membership
or `PrimeKernel.of_residue` to obtain the prime
kernel property for the new multiplier.

[Test a proposed address for a prime kernel](Local/RationalPrimeAddressBit.lean).
Use `primeAddressBit_iff` with order data and
an integral multiplier T. Acceptance verifies
primality of p, the cutoff bound and the prime
kernel property.

[Read a pair as a modulus and a column](Local/RationalPrimeAddresses.lean).
Use `raw_modulus` and `raw_left` for the two
components. Apply `raw_active` to test one
address or `raw_candidates` to obtain the
candidate conditions over the full range.

[Cover prime kernels by a bounded enumeration](Local/RationalPrimeAddressCover.lean).
Use `raw_cover` with the order data to verify
coverage before filtering. Apply
`primeRows_list` to obtain the list conditions
for the retained `primeCount` entries.

[Retain a multiplier after restricting an ideal](Local/RationalSeparatedMultiplier.lean).
Use `separated_multiplier` when T and S belong
to the same full ideal and have separating
witnesses at the same positive modulus p.
It places S in the kernel of T on that ideal.

[Preserve membership of the scaled unit](Local/RationalKernelScaledUnit.lean).
Apply `kernel_scaled_unit` when A contains
both the integral multiplier T and the
scaled unit pe at a positive modulus p.

[Bound the index of an ideal containing pe](Local/RationalPrimeIdealBound.lean).
Apply `ideal_weight_dvd_power` for divisibility
by the index of the ideal. With p positive,
`ideal_weight_le_power` gives the bound on
that index.

[Compare a nontrivial kernel degree with its prime](Local/RationalPrimeDegreeLower.lean).
Use `kernel_degree_prime_lower_of_integer` for
an integral multiplier or `kernel_degree_prime_lower`
for a kernel pair. In both cases provide a lower
bound of two on the degree.

[Read the iteration of kernels at one modulus](Local/RationalKernelIteration.lean).
Use `layer_zero` to start from the identity
matrix. At each successor use `layer_take` for
a matching modulus or `layer_skip` otherwise.

[Verify fullness along the kernel iteration](Local/RationalKernelIterationIdeal.lean).
Use `Valid.left_integral` for a multiplier at
a valid address. Apply `Valid.layer_full` to
any prefix of the table at a positive modulus.

[Carry a column through the iteration](Local/RationalKernelIterationMember.lean).
Apply `layer_member` with order data and an
integral column X. The step hypothesis only
concerns matching addresses and may assume
that X belongs to the current lattice.

[Locate a multiplier just before its step](Local/RationalKernelIterationMultiplier.lean).
Give `Valid.layer_multiplier` a positive
modulus p and an address i with modulus p.
The result puts the multiplier at i in the
ideal after the first i addresses.

[Bound the index after an arbitrary prefix](Local/RationalKernelIterationBound.lean).
Use `Valid.layer_scaled_unit` to obtain
membership of pe in the current ideal and
`Valid.layer_weight_dvd` for divisibility of
`p^d` by its index.

[Compute the index after one step](Local/RationalKernelIterationIndex.lean).
Use `Valid.layer_weight_take` for a matching
address and `layer_weight_skip` for a different
modulus. The multiplier of the index is the
degree on the reference ideal.

[Bound the degree product at a single modulus](Local/RationalPrimeDegreeProduct.lean).
Apply `Valid.degree_product` to identify the
product over a prefix with the current ideal
index. Use `Valid.degree_product_dvd` for the
resulting divisibility of `p^d`.

[Read the exponent of a kernel degree](Local/RationalPrimeKernelDegreePower.lean).
Use `kernel_degree_power` at a prime modulus p.
Apply `kernel_degree_val_le` for the dimension
bound on the exponent and `kernel_degree_val_pos`
for positivity when the degree is at least two.

[Count occurrences of a fixed prime modulus](Local/RationalKernelMultiplicity.lean).
Apply `Valid.modulus_count` to a prefix with
degree at least two at each occurrence of p.
The count is at most the dimension d.

[Read the kernel list in blocks](Local/RationalKernelBlocks.lean).
Use `blockRows_at` for the modulus and left
multiplier of a row. Apply `Candidates.blocks`
with positive original length N to certify
the assigned candidates at any length.

[Transfer coverage to the grouped candidates](Local/RationalKernelBlockCover.lean).
Apply `CandidateCover.blocks` with a positive
original length N and a proof that each active
address has block number below L. The grouped
list covers all targets within NL positions.

[Assign a prime kernel to a block](Local/RationalKernelSlot.lean).
Use `kernelSlot_first` for the degree-one
condition with both cutoffs, `kernelSlot_fit`
for the cutoff v alone, and `kernelSlot_bound`
for the full list.

[Compute the retained prefix lengths](Local/RationalKernelSchedule.lean).
Read each block with `slots_at` and compare
lengths with `prefixSize_mono`. Transfer the
original coverage to the schedule with
`CandidateCover.scheduled_cover`.

[Test a retained prefix by its slot](Local/RationalKernelSchedulePrefix.lean).
Apply `Candidates.scheduled_prefix` to a
valid index in the full retained list, then
use the slot criteria for one or two blocks.

[Use the two prime kernel cutoffs](Local/RationalOrderedPrimeList.lean).
Obtain the full list from `ordered_list`.
For a valid index use `ordered_first_iff`
or `ordered_fit_iff` to test membership
in the first or second prefix.

[Locate the row of a principal ideal](Local/RationalPrincipalRowIndex.lean).
Apply `principal_block` to read the retained
word in its class. Use `principal_index`
for the occupied index and exact row size.

[Use equality of principal row indices](Local/RationalPrincipalReflection.lean).
Apply `principal_read` for a generator of
the same ideal. Use `principal_reflection`
to deduce mutual principal membership from
equality of two indices.

[Derive row density from the order](Local/RationalPrincipalDensity.lean).
Use `principal_density` with `orderData`.
It supplies the hypothesis for both
`rowDensity.length` and `rowDensity.early`
at the computed density factor.

[Obtain a bounded member of a full ideal](Local/RationalIdealScalarSize.lean).
Use `ideal_scalar_size` to get membership,
integrality and nonvanishing for the index
times the unit, with a relative size bound.

[Start from an active class address](Local/RationalClassSeed.lean).
Use `class_seed` for an active class
when v ≥ classBound(d,D)^d.
It gives a valid index and its class.

[Cover the cutoff for every active class](Local/RationalClassSeedBound.lean).
Use `class_seed_bound` with the order data
to bound classBound(d,D)^d by
`tableFactor e d D`.

[Build a finite image of two class tags](Local/RationalClassImage.lean).
Supply the order and two tag programs to
`ClassImage`. Use `column_at` for tag values
and `seed_spec` to read an active address
from its chosen row.

[Recover an active class from a label](Local/RationalClassLabels.lean).
Use `decode_spec` on a label below the
image size. For a given occupied row,
`label_row` computes the same index from
its address.

[Compare two class labels](Local/RationalClassLabelPairs.lean).
Use `label_iff` on active addresses and
`decode_pair` to recover the tags of a
class from its decoded representative.

[Evaluate an induced map on labels](Local/RationalClassLabelPrograms.lean).
Use `encoder_at` and `decoder_at` separately
or `move_at` to evaluate the full map as
a label of a shifted class address.

[Permute the finite image by a kernel pair](Local/RationalClassLabelPermutation.lean).
Use `Respects.move_label` on a single
active class. Supply `Respects` in both
directions to obtain `move_permutation`.

[Read a label from two class tags](Local/RationalClassLookup.lean).
Use `lookup_lt` on arbitrary tag values
or `lookup_eq` with an active address and
the two tag equalities.

[Combine two tag programs into a label operation](Local/RationalClassLabelOperation.lean).
Use `operation_at` to expose the lookup,
`operation_lt` for the range bound and
`operation_eq` with a matching active class.

[Move from a row product to a class address](Local/RationalTableAddressStep.lean).
Use `Valid.address_step` with an in-range
factor and the equality of its product to
an occupied row. The program `step` uses
the right multiplier of the pair.

[Prove that a kernel fixes every label](Local/RationalClassMoveFixed.lean).
Use `move_fixed` with equality of the
labels before and after the kernel shift
on each active class.

[Transfer tag values to a canonical class](Local/RationalClassTagRealization.lean).
Use `result_spec` for activity and label
recovery. Apply `Produces.result` to a
witness on any active class to get the
same tags at the computed address.

[Obtain a permutation from forward compatibility](Local/RationalClassMoveForward.lean).
Give `move_forward` the order data,
the kernel pair and `Respects` for the
forward multiplier.

[Work with active witnesses to the tag laws](Local/RationalClassTagLaws.lean).
Use `principal_live` for the unit address
and `Produces.unique` to identify the labels
of two active witnesses for the same inputs.

[Check a kernel shift using the two tag equations](Local/RationalClassTagTranslation.lean).
Use `shifted_live` for activity after a shift.
With the tag laws and a kernel pair,
`Translates.respects` supplies the forward
compatibility needed for the permutation.

[Use the two unit laws on the image](Local/RationalClassOperationUnit.lean).
Apply `TagLaws.operation_unit` at any
in-range input and `TagLaws.operation_zero`
at any active class.

[Prove realization by successive kernel steps](Local/RationalClassOperationClosure.lean).
Start with `TagLaws.start` at the principal
class. Use `Translates.witness` for the
shifted witness and `Translates.advance`
for the new decoded result.

[Move an operation across a kernel shift](Local/RationalClassOperationSymmetry.lean).
Use `Closed.action` for the change of
output at a fixed input. Apply
`Closed.symmetric` to exchange two active
addresses and their labels.

[Check a translation at the principal class](Local/RationalClassTranslationFixed.lean).
Use `Translates.fixes` with the kernel pair
and tag laws. A single test of label zero
at the shifted principal class gives
`fixesAll` on the image.

[Construct a graph cover from class tags](Local/RationalClassImageGraph.lean).
Give `graph_covered` the image bound and an
`Occurs` witness for each graph point and
the extra pair.

[Use a linear lower bound on row counts](Local/RationalDenseTablePrefix.lean).
For a table at cutoff v and positive y
with Cy ≤ v, apply `rowDensity.length` to
get y rows. Use `rowDensity.early` to bound
each size in that prefix.

[Measure entrywise errors](Matrices/RationalMatrixMagnitude.lean) on rational arrays and carry
the bound to the embedded square matrices.

[Bound the change in a rational determinant](Determinants/RationalDeterminantVariation.lean) using
a common entry bound and a uniform error per entry.

[Estimate the determinant of an approximate product](Determinants/RationalDeterminantUpdate.lean)
from the two determinants and an additive error.

[Bound the squared column lengths of a weighted selector](Gram/RationalSelectorGram.lean)
with any nonnegative coefficient, allowing repeated indices.

[Apply Hadamard’s inequality](Gram/RationalUniformHadamard.lean) with one upper bound for
all squared column lengths.

[Bound the determinant of the weighted selector](Gram/RationalSelectorDeterminant.lean) for
coefficients between zero and `1/q`.

[Factor the difference of a matrix and its scalar multiple](Matrices/RationalScalingDifference.lean)
for rectangular rational matrices.

[Compute the determinant exactly](Gram/RationalFixedSelector.lean) when every index is fixed.

[Propagate a determinant bound through one approximate Euler step](Gram/RationalEulerUpdate.lean).
For a selector fixing every index, use the exact multiplier and
the same additive error.

[Iterate the determinant estimate](Determinants/RationalDeterminantChain.lean) with a separate
approximation at each step and a common bound on the growth of errors.

[Use the exact Euler multiplier at any step that fixes all labels](Gram/RationalEulerChain.lean).
The product times the initial absolute determinant is at least one
half when the final absolute determinant is at least one and the
accumulated error is at most one half.

[Scale column zero and subtract its original value from every other column](Matrices/RationalColumnDifference.lean)
by a single right multiplication.

[Read the determinant of the column transformation](Matrices/RationalColumnDifferenceDet.lean)
from its diagonal, even when the scale is zero.

[Bound a determinant by differences from column zero](Determinants/RationalCenteredDeterminant.lean).
The larger scale allowed on column zero appears only once in the estimate.

[Prove entry and error bounds cell by cell](Gram/RationalEntryError.lean) in a generated
term model, taking the row index first for both tests.

[Extend a bound from the standard columns](Gram/RationalRowBound.lean)
with `RationalRowEvaluation.row_bound`.
Supply a row representing the signed
values on all integral inputs and a
common bound on its basis values.

[Control a symmetric form from its basis values](Gram/RationalSymmetricRowBound.lean)
using `symmetric_row_bound`. Provide
a row representing the second argument
for each fixed integral first argument.

[Bound the entries of a matrix sum](Gram/RationalEntrySum.lean)
with `RationalEmbeddedLength.entries_add`.
Supply a uniform bound for each matrix
of the same dimensions.

[Control the height of X from samples A X](Gram/RationalHeightRecovery.lean)
using `RationalColumnHeight.recovery`.
With sufficient room in Q, apply
`lower_of_recovery` to bound the
height of A X from below.

[Read one coordinate of A X](Gram/RationalRowSliceBound.lean) using
`RationalRowEvaluation.slice_dot` for
the product entry and `slice_value`
for its absolute numerator.

[Scale the last b rows of a square matrix](Gram/RationalTailScale.lean)
with `RationalTailScale.matrix`.
Use `weight_matrix` to track its
absolute determinant.

[Read a scaled row or column](Gram/RationalTailScaleCells.lean) with
`head_at` and `tail_at` for matrices,
or `scale_head` and `scale_tail`
for a single column.

[Read absolute numerators after scaling](Gram/RationalTailScaleHeight.lean).
For integral G and v, `head_eq` preserves
the first a absolute numerators of G v.
The remaining b pick up the factor s
by `tail_eq`.

[Convert the determinant budget](Gram/RationalTailScaleVolume.lean)
with `weight_budget` in even dimension,
then apply `tail_cancel` to a bound
for a scaled coordinate.

[Read a scaled coordinate by row evaluation](Gram/RationalTailScaleSlice.lean).
Use `head_slice` for the first a rows
and `tail_slice` for the remaining
b rows of the integral matrix.

[Choose an entry bound from the matrix](Gram/RationalEntryEnvelope.lean)
with `RationalEntryHeight.envelope`.
Use `RationalEmbeddedLength.entries_mono`
to enlarge a bound.

[Construct a pairing from a linear functional](Gram/RationalFunctionalPairing.lean)
with `RationalFunctionalPairing.form`.
Read a single entry with `form_at`
or a whole row with `form_row`.

[Apply the functional pairing to a column](Gram/RationalFunctionalApplication.lean)
with `RationalFunctionalPairing.apply_form`.
Use `apply_cell` for one coordinate
of the product.

[Certify a nonzero determinant for the pairing](Gram/RationalFunctionalNonsingular.lean)
with `RationalFunctionalPairing.nonsingular`.
Supply the field laws and a nonzero
row τ.

[Expand the pairing of a scaled difference](Gram/RationalFunctionalLinearity.lean)
with `form_sub_scale`. Use
`form_product` to evaluate the
pairing defined by a product b G.

[Bound the entries of the pairing](Gram/RationalFunctionalBound.lean)
with `form_bound` using bounds on
the functional and basis actions.
Apply `scaled_form_bound` to include
a natural factor Q.

[Turn bounds on product differences into a matrix bound](Gram/RationalFunctionalError.lean)
with `error_of_products`. Compare the
reassociated products for each basis
action and output column.

[Combine the row error and the pairing error](Gram/RationalFunctionalResidual.lean)
with `residual_bound`. A bound A on
the input difference and H on the
output difference give Q d A D + H
using basis entry bound D.

[Transport a rectangular approximation](Gram/RationalPullbackError.lean)
with `RationalEmbeddedLength.pullback_error`.
The cost depends on the number of
rows of W and its entry height.

[Estimate the error after restriction](Gram/RationalRestrictionError.lean)
with `restriction_error`. Given
B K = I, transfer a bound on
Q (R B) − c U to Q (R I) − c (U K).

[Compare a rounded row with its original readings](Gram/RationalRoundedRestriction.lean)
using `rounded_read`. The bound
depends on c and the restriction
matrix K.

[Cancel a positive scale in an entry bound](Gram/RationalEntryCancellation.lean)
with `entries_cancel_unit`. Carry an
entry bound across transposition
with `entries_transpose`.

[Transfer a functional pairing on a single column](Gram/RationalFunctionalPullback.lean)
with `RationalFunctionalPairing.apply_pullback`.
The required multiplication identity
involves only the chosen column
and its image.

[Transform real and imaginary error matrices](Gram/RationalComplexFormError.lean).
Theorems `real_pullback` and
`imag_pullback` use the corresponding
pairing identities for the two rows.

[Carry an entry bound across a substitution](Gram/RationalEntryPullback.lean).
The theorem `entries_pullback` keeps
the scale s and multiplies the bound
by d² J².

[Pull sample bounds back through a rectangular map](Gram/RationalSampleBounds.lean).
Use `SampleBounds.pullback` with the
two pairing identities to control
the rows and the scaled errors
at the original precision.

[Bound differences and scaled matrices](Gram/RationalEntryPerturbation.lean)
using `entries_sub` and
`entries_scale_nat`. The theorem
`entries_perturb` keeps the scale Q
outside the sum of the bounds.

[Control the change in an outer product](Gram/RationalOuterPerturbation.lean).
The estimate `outer_error` grows
linearly with Q even when both
rows are rounded.

[Bound the real and imaginary residuals](Gram/RationalRoundedProduct.lean).
The estimates `real_rounded` and
`imag_rounded` use a common
coefficient `productCost` for Q.

[Pass from sample bounds to rounded sample bounds](Gram/RationalRoundedSampleBounds.lean).
Use `SampleBounds.rounded` in a
generated model to control both
coordinate rows and both residuals.

[Bound a Gaussian evaluation on a standard column](Gram/RationalEvaluationRadius.lean).
Apply `standard_dot` to read one
entry and `norm_standard` to
control both coordinates.

[Evaluate matrix entries on pairs of standard columns](Gram/RationalStandardPairingCells.lean).
Use `standard_form` for a functional
pairing and `standard_outer` for
the outer product of two rows.

[Read both coordinates from the residual matrices](Gram/RationalResidualCoordinates.lean).
Combine their entry bounds with
`norm_defect` to control the Gaussian
multiplication error.

[Identify the coordinates of a product error](Gram/RationalComplexEvaluation.lean).
Use `atPoint` for the individual
values and `productValue` for the
evaluation on the algebra product.
Theorems `real_cell` and `imag_cell`
give the two matrix entries.

[Obtain sample bounds from Gaussian values](Gram/RationalSampleValues.lean)
using `SampleBounds.of_values`.
Check one magnitude bound per
basis element and one distance
bound per pair.

[Construct both coordinate rows from one program](Gram/RationalSampleRows.lean).
Use `realSamples_at` and
`imagSamples_at` to read entries.
The theorem `samples_at` combines
both readings into `atPoint`.

[Compute both coordinate rows at each place](Gram/RationalSamplePrograms.lean)
using `realProgram` and `imagProgram`.
The theorem `samples_bound` transfers
magnitude and distance estimates to
these rows in a generated model.

[Compute two dot products by one Gaussian sum](Gram/RationalComplexDot.lean)
with `complexDot_sum`. Check the
formula for each summand on the
given interval.

[Express sample evaluations as finite sums](Gram/RationalSampleSum.lean).
Use `sample_sum` for arbitrary columns
and `sample_product_sum` for products
of standard columns.

[Read a single sample on a basis vector](Gram/RationalSingleSample.lean)
using `sample_single`. Theorems
`complexDot_congr` and `sample_congr`
allow replacement by any rationally
equal column.

[Pull two rational rows back through a matrix](Gram/RationalComplexRead.lean).
Use `complexDot_matrix` to reassociate
the product and `product_read` to
change coordinate representatives.

[Compute a block contribution by a shorter sum](Gram/RationalBlockSampleSum.lean)
using `sample_block_sum`. Multiply
each of the h column entries by
the sample at its offset in the
full row. Use `sample_block_scaled`
to extract a common scalar.

[Build an Euler approximation from three bounds per cell](Gram/RationalEulerApproximation.lean)
for a square matrix and a matrix product.

[Compare two updates of the same matrix entry](Gram/RationalDampedComparison.lean) from a
common row representation and two bounds on sums of weights.

[Use a terminal identity to bound the determinant](Determinants/RationalTerminalIdentity.lean)
and to handle the initial column when the chain is empty.

[Check column gaps one entry at a time](Determinants/RationalColumnGapTest.lean) by comparing
each cell with column zero in its row.

[Compute an Euler update at one cell](Gram/RationalEulerAction.lean) using the row
given by the inverse permutation.

## Determinants along affine lines

[Read the numerator of a matrix entry in permutation order](Determinants/RationalAffineWordCell.lean).
Column k uses the row specified by digit k of the word.

[Recover the sign of the word](Determinants/RationalAffineWordSign.lean)
as one minus twice its inversion parity.

[Write each entry of P+iQ as a signed affine term](Matrices/RationalAffineMatrix.lean)
over denominator one for integral matrices P and Q.

[Read the affine factors for one permutation word](Determinants/RationalAffineFactors.lean)
and identify their product before inserting the permutation sign.

[Match the signed determinant summand](Determinants/RationalAffineWord.lean)
with the affine product at the same word index.

[Represent the determinant by the signed affine sum](Determinants/RationalAffineExpansion.lean)
using the word count already present in the determinant program.

[Identify the determinant numerator with the signed sum](Determinants/RationalAffineDeterminant.lean)
for the line itself or any integral matrix equal to it entrywise.

## Determinants under scaling

For integral `m×m` matrices, [take absolute determinants](Local/RationalDeterminantTransfer.lean)
in `LB = uA` to obtain `|det L| |det B| = u^m |det A|`.

For `m,t,u ≥ 1`, `|det L| = tu`, `gcd(t,u) = gcd(u,C!) = 1`
and `1 ≤ |det A| ≤ C ⌊t^(1/m)⌋^m`, the [index reduction](Local/RationalIndexReduction.lean)
then gives `|det A| = ts` and `|det B| = s u^(m−1)` with
`1 ≤ s ≤ C` and `gcd(s,u^(m−1)) = 1`.

## Regular representations and norm factors

In a rational algebra, [lift the column relation](Local/RationalRepresentationTransfer.lean)
`ρ(β)B = uA` to `ρ(β)ρ(B) = uρ(A)` for the regular representation
`ρ`. In a field, every nonzero column has nonzero norm.

[Pass from a coordinate line to the line of multiplication matrices](Gram/RationalRegularAffineLine.lean)
using `ρ(P+iQ) = ρ(P)+iρ(Q)`. Integral columns remain integral.

[Express the weight of the multiplication matrix on an integral line](Gram/RationalRegularAffineNorm.lean)
as the absolute value of a signed sum of products of affine factors.

[Bound the variation of the multiplication-matrix norm cutoff](Gram/RationalNormCutoff.lean)
on an integral line by twice the basis size.

[Compare counts below the same inclusive norm cutoff](Gram/RationalNormProgressions.lean)
on two arithmetic progressions. The bound is twice the dimension,
independently of spacing, length and threshold.

[Read the varying and fixed coordinates of a line](Gram/RationalAxisEntry.lean)
in direction `eᵢ`. When the initial coordinate is zero,
the varying entry equals the parameter.

[Translate a line by subtracting a center](Gram/RationalTranslatedLine.lean)
while preserving its direction and, for integral
input columns, the integrality of the intercept.

[Recover a line of digit columns](Gram/RationalDigitLine.lean)
from words agreeing outside one position.
Clearing the free digit gives the common intercept.

[Transfer the multiplication-matrix norm](Gram/RationalNormOnLine.lean)
from an integral column to an integral affine expression
with the same rational entries.

[Control the norm test on every line of a translated digit box](Gram/RationalNormGrid.lean).
The variation bound `2d` holds through the extra endpoint
required for comparing progressions.

[Compare two residue grids under the same norm cutoff](Gram/RationalNormGridCounts.lean)
in a box of side `Lq` with an integral center.
The closed iPRA bound is `2d²·L^(d−1)` for positive
dimension and zero for `d = 0`.

[Compare norm counts in a full box and a lattice coset](Gram/RationalNormCosetCounts.lean).
For `c = |det A|` and a box of side `Lc` translated
by `−cC`, the closed iPRA theorem bounds the difference
between the full count and `c` times the count in
`Y + Aℤ^d` by `2d²·c^d·L^(d−1)`.

[Scale the absolute norm by q^d](Gram/RationalNormScaling.lean)
when the input column is multiplied by `q`.
Rational equality with the scaled column suffices.

[Match the two norm tests at zero offset](Gram/RationalNormCoarse.lean)
by scaling the side and center by `q` and the
cutoff by `q^d`.

[Bound the discrepancy after dilation](Gram/RationalNormDilationCounts.lean).
With an integral basis and center, the scaled count
differs from `q^d` times the original count by at most
`2d²·q^d·L^(d−1)` for positive `d,L,q`.
The closed iPRA theorem also covers dimension zero.

With an integral multiplication table, the [field reduction](Local/RationalFieldIndexReduction.lean)
uses `N(X) = |det ρ(X)|`. For integral `β` with `N(β) = tu`,
`m,t,u ≥ 1` and `gcd(t,u) = gcd(u,C!) = 1`, set `r = ⌊t^(1/m)⌋`.
Assuming `N(X) ≤ C r^m` for every integral `X` with `‖X‖∞ ≤ r`,
the reduction produces `A,B` with `N(A) = ts`, `N(B) = s u^(m−1)`,
`1 ≤ s ≤ C` and `gcd(s,u^(m−1)) = 1`.

## Preserving a coprime determinant factor

If `t ≥ 1`, adding `tZ` to an integral square matrix
[preserves coprimality](Local/RationalCoprimeResidue.lean) of the determinant to `t`
for every integral matrix `Z` of the same size.

Let `|det L| = tu` for `t,u ≥ 1`, `W = |det L| L⁻¹` and
`B = L + t²Z`. For integral square `L,Z` the
[multiplier](Local/RationalSquarePerturbation.lean) `H = uI + tWZ` is integral and satisfies `LH = uB`.

For `m×m` matrices with `m ≥ 1`, `t ≥ 2` and `gcd(t,u) = 1`,
[retain the factor](Local/RationalCoprimePerturbation.lean) in `|det B| = tv` with `v ≥ 1` and
`gcd(t,v) = 1`.

## Interpolation and small prime factors

For integral `L` and natural `a`, the [matrix](Local/RationalScalarInterpolation.lean) `B = L + a(I−L)`
is integral and agrees with `L` modulo each divisor of `a`.

If `m ≥ 1`, `C ≥ 2` and `|det L| = tu` for positive coprime `t,u`,
[set a to the factorial power](Local/RationalFactorialAdjustment.lean)
`t^(C!)`. Then `|det B| = tv` with `v ≥ 1` coprime to both `t` and `C!`.

[Pack the least residues](Local/RationalResidueColumn.lean) of an
integral column modulo `d` in any base `B ≥ d ≥ 1`.

In a rational algebra the [regular representation](Local/RationalRegularInterpolation.lean) takes
`X + a(e−X)` to `ρ(X) + a(I−ρ(X))` and respects column shifts.

## Coprime norm factors

With integral multiplication table and unit, [adjust a column](Local/RationalColumnAdjustment.lean)
to make its complementary norm factor coprime to `C!` for `C ≥ 2`.
For `2 ≤ t ≤ C`, reduction modulo `t²` preserves the chosen
coprime factor `t` in a word below `(C²)^m`.

For chosen factors `r,s ≤ C` with quotients coprime to `C!`,
[multiply the columns](Local/RationalCoprimeProduct.lean) to obtain the factor `rs` and a
quotient coprime to `C!`.

## A bounded product of encoded columns

In a rational algebra of dimension `m ≥ 1` with integral basis
and integral unit, fix `C ≥ 2`. [Adjust an integral column](Local/RationalIndexChoice.lean)
using a valid coprime norm factor or one.

[Decode two inputs and multiply](Local/RationalBoundedInputs.lean). The product of their accepted
factors divides the product norm with quotient coprime to `C!`.

[Store a coprime norm factor](Local/RationalStoredIndex.lean) `s ≤ C` with the column
modulo `s²` and recover `s` on decoding.

The [output bound](Local/RationalBoundedProduct.lean) requires a field with the integral basis
and unit above. For joint factor `t` and `r = ⌊t^(1/m)⌋`, assume
`|det ρ(X)| ≤ C r^m` on the integral box `‖X‖∞ ≤ r`. Then the
output lies below `C(C²)^m` and decodes to the reduced index in `[1,C]`.

## A common multiple from bounded multiplication matrices

[Restrict an entry bound to a column](Gram/RationalColumnEntries.lean)
or to its image under matrix multiplication.

In a commutative algebra with integral basis, let `d` bound the
entries of the basis multiplication matrices. For `C ≥ (m²d)^m`,
the [box bound](Local/RationalBasisBox.lean) holds at every radius.

For `C ≥ 1` the [order](Local/RationalIndexOrder.lean) lies between `1` and `C(C²)^m`.
The field and basis hypotheses, integral unit, `m ≥ 1` and
`C ≥ 2` give closure of the encoded product.

[Transfer divisibility](Local/RationalIndexLabels.lean) to this order from each bounded
surjection onto `R` labels respecting a closed label operation
with `g(g(i,j),i) = j`.

## Quadratic and cyclotomic tables

[Construct the quadratic trace order](Gram/RationalQuadraticCertificate.lean)
and prove the field property from `d+1 = 4c`.

For prime `d`, [extend the tower](Gram/RationalTraceTowerField.lean) at smaller primes
using the cycle tests for a variable odd prime and any prime-power stride.

The [cyclotomic tables](Gram/RationalCyclotomicHeight.lean) have entry bound one at positive stride.

The [negacyclic tables](Gram/RationalNegacyclicHeight.lean) have entry bound one in every dimension.

The [quadratic tables](Gram/RationalQuadraticHeight.lean) have entry bound `c` for `c ≥ 1`.

[Multiply the bounds under tensor products](Gram/RationalTensorHeight.lean).
Each left factor of bound one preserves the previous bound.

[Prove integrality of the tensor unit](Gram/RationalTensorUnit.lean) for valid trace orders
with integral units.

## Index bounds for trace orders

With `C = (m²d)^m` the [address count](Local/RationalIndexSize.lean) is `C^(1+2m)`.
It is at most `2^(x^(2a+3))` for `a ≥ 1`, `2a+1 ≤ x`, `m ≤ x^a`
and `d ≤ x`.

For a valid trace order defining a field with integral unit,
`m ≥ 2` and `d ≥ 1`, the [index order](Gram/RationalTraceIndex.lean) lies between one
and the address count. Sizes of compatible surjective labelings
with the completion law divide it.

For `C ≥ 2`, [store the column and compute its correction](Local/RationalStoredShift.lean).
With an integral basis and unit, `m ≥ 1` and a coprime norm
factor `t ≤ C`, the result differs from the original by `t²D`
with `D` integral. Factor one stores the unit exactly.

## Quotients represented by integral pairs

For an integral field basis of dimension `m ≥ 1` with entry bound `d`
and `C ≥ max(2,(m²d)^m)`, [read the principal relation](Local/RationalReductionRelation.lean)
for the output column before rounding.

[Specify labels](Local/RationalPairLabels.lean) on prepared inputs,
their transport by integral square shifts and the principal relation law.

[Read the product label](Local/RationalLabelProduct.lean) and obtain compatibility on the table.

[Find a bounded companion](Local/RationalLabelCompanion.lean) even when the original factor
exceeds the storage limit.

If every label has a representing pair, [apply the completion law](Local/RationalLabelQuotient.lean)
to obtain divisibility by the label count.

[Apply the criterion to a trace order](Gram/RationalTraceRepresented.lean) at any model point
satisfying the hypotheses of its index data.

[Bound an integral determinant](Determinants/RationalBinaryWeight.lean).
For dimension at most `w` and entries of magnitude at most
`2^(kw²)`, the determinant has magnitude at most `2^((k+1)w³)`.

If `AX = 0`, [read a normalized column of `X`](Local/RationalKernelColumn.lean).
Every identity row of `A` forces the corresponding column entry
to equal the rational zero code.

[Test the kernel one column at a time](Gram/RationalKernelCriterion.lean) to prove that
a square matrix has nonzero determinant. Recoding allows arbitrary
input representations.

[Compute an integral adjugate row](Local/RationalIntegralRow.lean) against a column
using signed representatives of the individual products.

## Testing scalar identities at finite precision

[Detect singularity from a kernel congruence](Local/RationalKernelPrecision.lean) at one digit
beyond the denominator clearing exponent of the inverse term.

[Detect the zero element of a represented field](Local/RationalFieldKernel.lean) using
a single kernel test with a column block not divisible by the prime.

[Compare rational rectangular matrices at precision `p^k`](Local/RationalPrecisionCongruence.lean)
by testing their difference, allowing denominators on both sides.

For prime p, [pass from x ≡ y to xI ≡ yI modulo pᵏ](Local/RationalScalarCongruence.lean).
Only the difference x − y needs to be p-integral and divisible
by pᵏ.

For prime p, [taking traces](Local/RationalTraceCongruence.lean) preserves congruence modulo
pᵏ. For a natural c, a trace distinct from both 0 and cm
at this precision rules out both 0 and cI for the matrix.

For p-integral square matrices congruent modulo pᵏ, the
[traces of their powers](Local/RationalPowerTraceResidue.lean) have equal residues modulo pᵏ
for every natural exponent.

For p-integral matrices with QJ ≡ I and QT ≡ WQ modulo pᵏ,
[replace the quotient action W by Z](Local/RationalQuotientReplacement.lean)
using T′ = T + (JZ − TJ)Q. Then QT′ ≡ ZQ. For each exponent i,
the [difference Δ = (T′)ⁱ − Tⁱ factors through Q](Local/RationalQuotientPowers.lean)
as Δ ≡ ΔJQ. If tr(Zⁱ) ≡ tr(Wⁱ), then
[tr((T′)ⁱ) ≡ tr(Tⁱ)](Local/RationalQuotientPowerTrace.lean) at the same precision.

Apply this to the first N powers to [preserve the entire length N signature](Local/RationalQuotientSignature.lean).
The comparison on the quotient and on the full space uses the
same modulus pᵏ.

For prime p, a natural 1 ≤ r < pᵏ is nonzero modulo pᵏ.
For naturals r < s with s − r < pᵏ, [the difference r − s](Local/RationalSmallTrace.lean)
also has valuation below k. Neither endpoint needs to
be smaller than pᵏ for the gap test.

For m × k and k × m rational matrices X and Y, the
[traces of positive powers](Matrices/RationalCyclicPowerTrace.lean) of XY and YX agree.
When m = k this also holds at exponent zero.

For prime p, [pack the first N power trace residues](Local/RationalPowerSignature.lean)
modulo pᵏ into one number below (pᵏ)ᴺ. Congruence of
p-integral matrices modulo pᵏ preserves this signature
for every N, even when p divides a tested exponent.

For p-integral matrices, [lower the precision of a signature match](Local/RationalTracePrecision.lean)
from s digits to any k ≤ s while keeping all N powers.

For two p-integral m × m matrices, equality of the first m
rational power traces implies equality of the determinants.
Thus if one matrix has a p-integral inverse, [Smith reduction gives a p-integral inverse for the other](Local/RationalTraceUnit.lean).

For m ≥ 1, the first m exact power traces also [determine every power trace](Local/RationalCommonSignatures.lean).
Reduce each power to the same polynomial of degree below m on
both matrices. Their signatures agree for any length and precision.

To [compare signatures modulo pᵏ using maps in opposite directions](Local/RationalCrossTraces.lean),
take p prime and p-integral X and Y of the same size. It suffices
that PX ≡ YP and XR ≡ RY modulo pᵏ, with UP + RV = I and
PU + VR = I for p-integral U and V. Neither P nor R needs to
be invertible.

For p-integral matrices A and B, take k at least the
[largest numerator magnitude](Local/RationalTraceSeparation.lean) of tr(Aⁱ) − tr(Bⁱ) for
1 ≤ i ≤ N. Equal signatures modulo pᵏ then imply exact
equality of the first N power traces.

For a finite family, [one exponent](Local/RationalFamilyTraceSeparation.lean) works for every pair
and every prime. Only the two members being compared
need to be integral at the chosen prime.

Equal traces of powers 1 through m for two m × m matrices
give [equal traces after Horner evaluation](Matrices/RationalHornerTraces.lean) of any
scalar polynomial of degree at most m.

For p-integral A and B with matching power traces modulo pᵏ
through exponent N, [preserve the trace congruence after Horner evaluation](Matrices/RationalHornerAgreement.lean)
of any polynomial with p-integral coefficients and degree at most N.

[Evaluate the monomial of degree j](Matrices/RationalHornerMonomial.lean) by reading one
followed by j zeros. This gives Aʲ with coefficients integral
at every prime.

For a p-integral polynomial F of degree at most d,
[compare the first r power traces of F(A) and F(B)](Matrices/RationalPolynomialSignature.lean)
modulo pᵏ. A matching input signature of length N suffices
when m ≤ N + 1 and (r + 1)(d + 1) ≤ N.

These traces also determine the [characteristic coefficients](Matrices/RationalCommonCharacteristic.lean).
The characteristic polynomial of the first matrix therefore
annihilates the second.

To [obtain a monic annihilator of any degree D ≥ m](Matrices/RationalPaddedCharacteristic.lean),
append D − m zeros to the characteristic coefficients of
an m × m matrix in descending degree order.

In the [companion matrix for Horner order](Matrices/RationalHornerCompanion.lean), column j
shifts basis vector j forward and subtracts coefficient j + 1
times the first basis vector. The last column has zero shift.

[Matching rows at different indices](Matrices/RationalMatchingRows.lean) yield identical entry codes
after right multiplication by a common matrix X. In particular,
row r of the identity selects row r of X.

For the Horner companion C, [row i + 1 of CX equals row i of X](Matrices/RationalCompanionRows.lean)
whenever i + 1 is below the dimension.

[Agreement from row k onward](Matrices/RationalFinalRows.lean) means equality of all
entries at row indices k ≤ i < m. Addition and scalar
multiplication preserve this agreement.

If X and Y agree from row k, then for any two Horner companions
A and B of the same size, [AX and BY agree from row k + 1](Matrices/RationalRowPropagation.lean).
The first rows of A and B may differ.

More generally, if left multiplication by A and B increases
the cutoff by at most t, [i Horner steps increase it by at most i·t](Matrices/RationalHornerPropagation.lean).
This bound applies to arbitrary right factors X and Y.

For degree bounds d and e on F and G, [compare F(G(A)) and F(G(B))](Matrices/RationalNestedHorner.lean)
on two Horner companions of size D + 1. Their last rows agree
when D ≥ (d + 1)(e + 1).

[Read one coefficient list from the last row of F(G(S))](Matrices/RationalHornerComposition.lean)
on the fixed shift S of size D + 1. The resulting polynomial H
satisfies H(A) = F(G(A)) for every square matrix A of size at most D + 1.

For prime p, [a Horner companion with p-integral coefficients is p-integral](Matrices/RationalIntegralCompanion.lean).
This includes the fixed shift of any size.

If F and G have p-integral coefficients, so does H.
For p-integral A and B within the size bound, [preserve precision through composition](Matrices/RationalIntegralComposition.lean).
If G(A) ≡ B modulo pᵏ, then H(A) ≡ F(B) modulo pᵏ.

For p-integral m × m matrices A and B, [compare the traces of F(G(A)) and F(G(B))](Matrices/RationalNestedTraceAgreement.lean)
using the first D power traces modulo pᵏ. For p-integral F and G
of degrees at most d and e, choose D ≥ (d + 1)(e + 1) and m ≤ D + 1.

For d < m, [read the coefficients of H from row d of H(C)](Matrices/RationalCompanionRead.lean)
in descending order from degree d to zero. The first d + 1
entries give all coefficients when H has degree at most d.

If P commutes with C, [the last row determines P](Matrices/RationalCompanionUniqueness.lean).
Multiplying a row on the right by C gives the preceding row.

For m ≥ 1, [write any P commuting with C as H(C)](Matrices/RationalCompanionPolynomial.lean)
by taking the last row of P as the coefficients of H in
descending order from degree m − 1 to zero.

Test [equality of rectangular matrices](Matrices/RationalStandardColumns.lean) on standard
basis vectors. Applying a packed list of columns to basis
vector j returns the vector supplied at index j.

For prime p, [check matrix congruence modulo pᵏ on the standard basis](Matrices/RationalAxisPrecision.lean).
The matrices may have denominators divisible by p.

For a monic annihilator of degree d ≥ 1, [apply the first d Horner values](Matrices/RationalHornerColumns.lean)
to a vector v. The first column is v and the terminal
evaluation beyond the last column is zero.

With X formed from these columns and C the companion
of the annihilating polynomial, [AX = XC](Matrices/RationalHornerIntertwiner.lean) holds
for every choice of the starting vector.

If F(A) vanishes only modulo pᵏ, [obtain AX ≡ XC modulo pᵏ](Matrices/RationalHornerIntertwinerAt.lean)
by starting from a p-integral vector v. The first column of X
is still exactly v when F is monic of positive degree.

At a p-integral matrix A, [change the coefficients by multiples of pᵏ](Matrices/RationalHornerCoefficientAgreement.lean).
Every Horner step keeps the same value modulo pᵏ. A monic
polynomial obtained this way from an exact monic annihilator
still vanishes at A modulo pᵏ.

Use the [prefix maps for the coordinate vectors](Matrices/RationalPrefixAction.lean) to transfer equality.
For a monic annihilator of positive degree, if PX = XQ and UX = XV
for all these maps, then Q = V implies P = U. Polynomial evaluation
preserves both intertwining relations.

For a monic polynomial F of positive degree, [check the scaled projector identity](Matrices/RationalCompanionProjector.lean)
P(C)² = cP(C) on its companion C. Then P(A)² = cP(A)
holds for every A annihilated by F.

For p-integral A and B, suppose AX ≡ XB modulo pᵏ and B² = cB
with c a natural number. Then [transfer the identity to A²X ≡ cAX](Matrices/RationalProjectorTransfer.lean).
This holds even if X has denominators at p.

For monic F of positive degree and its companion C, assume
F(A) ≡ 0 modulo pᵏ with A, F and G p-integral. An exact identity
G(C)² = cG(C) for natural c [gives G(A)² ≡ cG(A) modulo pᵏ](Matrices/RationalCompanionProjectorAt.lean).
Repeated roots are allowed.

For m ≥ 1 and degree at most m, [check the identity on the characteristic companion](Matrices/RationalCharacteristicProjector.lean)
and the desired trace on one m × m representative A. Both
conclusions hold for every m × m matrix matching the
first m power traces of A.

[Scale all scalar coefficients by a rational c](Matrices/RationalHornerScaling.lean)
to multiply each partial Horner value by c. This also holds
when c is zero.

[Clear the p-denominators of all Horner coefficients](Local/RationalHornerDenominators.lean)
using p raised to the maximum of their clearing exponents.
Any larger exponent works too.

If the characteristic projector test holds at scale one
with trace r, [multiply the polynomial by any natural s](Matrices/RationalProjectorScaling.lean)
to pass the test at scale s with trace sr.

For a monic F of degree m ≥ 1 with companion C, suppose
H(C) is the Fitting projector of G(C). Then [the same formula holds](Matrices/RationalHornerFitting.lean)
for every m × m matrix annihilated by F.

[Compute H from the last row of the Fitting projector of G(C)](Matrices/RationalFittingPolynomial.lean).
The resulting polynomial has degree below m and works for
all such matrices A.

Taking F to be the characteristic polynomial yields a
[projector test at scale one](Matrices/RationalFittingCertificate.lean) with trace equal to the Fitting
rank of G(A). This trace lies strictly between 0 and m when
G(A) is singular and G(A)^m is nonzero.

For the [stable image projector of A itself](Matrices/RationalStablePolynomial.lean), read the last row
of the companion’s Fitting projector. One polynomial of degree
below m works for all m × m matrices with the same monic
annihilator of degree m ≥ 1.

If A and B have the same first m power traces, their
[Fitting projectors have the same trace](Matrices/RationalFittingTraceTransfer.lean).
Thus a nonzero proper stable image for A gives one for B.

For a monic block polynomial and a common positive natural
multiplier, [transfer a resolved splitting over a field](Matrices/RationalResolvedTransfer.lean)
when the scaled polynomial values have matching traces
of powers 1 through the full dimension mh ≥ 1.

[Multiplying A by a positive natural number](Matrices/RationalFittingScaling.lean)
leaves its Fitting projector unchanged. This lets us clear
denominators before computing the projector.

For m, b ≥ 1, let U match the first m power traces of bA.
[Construct a polynomial from U](Local/RationalIntegralFitting.lean) whose value at bA equals
p^a times the Fitting projector of A. For prime p, the coefficients
are p-integral whenever a reaches the computed depth.

When bA is p-integral, [the same depth clears the Fitting projector of A](Local/RationalStableClearing.lean).
Thus one exponent works for every such action matching U in the
first m power traces after scaling.

Suppose the characteristic polynomial of U has p-integral
coefficients and annihilates a p-integral A modulo pᵏ. For U of
positive size and a at least the coefficient clearing depth,
[evaluate the scaled stable polynomial from U at A](Local/RationalStableProjectorAt.lean).
Its value R satisfies R² ≡ pᵃR modulo pᵏ even when the two
matrices have different sizes.

[Build a weighted matrix orbit by recurrence](Matrices/RationalWeightedOrbit.lean) and telescope
its two endpoints. Integer inputs give integer entries at every step.

[Reduce natural scalar factors modulo a prime power](Local/RationalNaturalCongruence.lean)
on locally integral matrices and cancel congruent terms.

[Obtain an eigenvector congruence](Local/RationalWeightedOrbitEigenvector.lean) from a periodic
column block and a scalar with matching period.

[Evaluate sums, products and powers on a common column block](Local/RationalEigenCongruence.lean)
while keeping the same precision for the approximate eigenvalues.

[Detect a weighted orbit modulo a prime](Local/RationalWeightedOrbitDetection.lean) using a left
eigenvector congruence, a nonzero pairing and a unit scalar.

[Prove an exact scalar identity in a represented field](Local/RationalFieldEigenvalue.lean)
by testing the difference from the proposed scalar matrix.

[Sum scalar actions on a common block](Local/RationalEigenSum.lean) at fixed precision,
preserving membership in the regular algebra and local integrality when given termwise.

[Preserve integer entries under powers and finite sums](Local/RationalIntegerOrbit.lean)
using local integrality at the primes in the denominator test.

[Evaluate products on a common row block](Local/RationalLeftEigenCongruence.lean) modulo a prime
power when the right factor is locally integral.

[Check integrality of a prime-power quotient](Local/RationalIntegerPrimeQuotient.lean) by testing
the numerator at that prime alone.

[Solve a matrix equation from a factorization of a prime scalar](Local/RationalPrimeFactorSolution.lean)
and test the quotient for integer entries.

[Test the numerator one row at a time](Local/RationalPrimeFactorRows.lean) by checking the
target only where the first factor acts by zero.

[Recover divisibility by a prime power from individual rows](Local/RationalRowSeparation.lean)
with a locally integral left inverse modulo the prime.

[Evaluate a shifted power on a left eigenrow](Local/RationalRowSelector.lean) while
preserving integer entries and membership in the regular algebra.

[Compute the action of a complementary matrix](Local/RationalEigenComplement.lean) and
recover the scalar by pairing with a normalized block.

[Form a product over selected indices](Local/RationalMaskedProduct.lean) while preserving
the code at skipped steps and checking only selected factors.

For rational factors, [combine independent masks into one](Local/RationalFactoredMask.lean).
A coefficient, an indicator and a weight selected by five bits
give the coefficient times the weight when all tests pass
and zero otherwise.

When a test depends only on an item’s label,
[add the weights by label before testing](Local/RationalMaskedFiber.lean).
Testing the groups gives the same total as testing every item.

When comparing two lists with the same selection rule,
[bound the errors only for selected entries](Local/RationalMaskedError.lean).
At every other entry both values are zero.

Suppose two weights differ by at most 1/T with T ≥ 1.
[Keep the same bound after applying two selection tests](Local/RationalSelectedError.lean)
when the tests agree. They may also differ when the second
weight is the designated zero code.

To [combine a bit multiplier with a selection](Local/RationalBitProduct.lean), multiply
the selector B by the bit A. Selecting by A·B gives the same
rational value as multiplying the original selected weight by
the rational code of A. The weight can use any representation.

[Recognize a projector modulo a prime](Local/RationalResidueProjector.lean) by the scalars
on rows with a common left inverse.

[Assemble dual columns for selected rows](Local/RationalSelectedDual.lean) from individual
pairings modulo a prime power.

[Bound the common factor of two determinant formulas](Local/RationalIndexWitness.lean)
under a coprime splitting of the original determinant.

[Compute the norms of two vectors in a short relation](Local/RationalVectorWitness.lean) and separate
a large prime power from the bounded factor.

[Correct a right inverse modulo a prime](Local/RationalApproximateInverse.lean) and obtain an
exact left inverse for a matrix with a suitable row selection.

[Factor a product of shifted squares](Local/RationalProjectorShift.lean) using a single
division of the projector defect by the prime.

[Expand the offset for two or three shifted squares](Local/RationalProjectorExpansion.lean)
using the defects of the individual factors and their product.

[Prove the quotient has unit determinant at the prime](Local/RationalProjectorResidue.lean)
by checking the offset and the projector defects.

[Multiply the prime parts of shifted determinants](Local/RationalProjectorWeight.lean)
for complementary projectors and for a commuting pair with
disjoint complements.

[Multiply scaled column relations](Local/RationalRegularRelations.lean) in a commutative
rational algebra using its multiplication matrices.

[Divide an integer column by a prime](Local/RationalColumnQuotient.lean) and recover the
corresponding power of the prime in its norm.

[Compute the norm of a quotient of two multiplied columns](Local/RationalNormRelation.lean)
from the parts of their norms prime to `q`.

[Match the two shifted quotients](Local/RationalProjectorTerminal.lean) to the common factor
for a pair of complementary projectors.

[Verify that the first quotient has unit determinant at the
prime](Local/RationalTerminalUnit.lean) from the product of the integral quotients.

[Compute the final determinant contribution](Local/RationalTerminalWeight.lean) by pairing
the absolute determinant of `J` with the prime part of the
opposite shifted determinant.

[Make norm relations from an integral generator or the unit](Local/RationalNormGenerators.lean)
with residual factor one.

[Bound the residual factor](Local/RationalBoundedRelation.lean) of the same short vector
that witnesses the norm relation.

[Read the residual pair from a stored row](Local/RationalStoredRelation.lean) with the
column used in its norm relation.

[Read the third label from a principal product](Local/RationalLabelProducts.lean) using
labels on the individual columns alone.

[Identify the label of a generator at index one](Local/RationalGeneratorLabel.lean)
using the allowed shift from the unit.

[Prove divisibility of shifted products](Local/RationalProjectorDivisibility.lean) for a pair
or a triple using the projector of the product.

[Combine labeled factors](Local/RationalLabeledFactor.lean) while keeping each choice
of witness columns local to its own factor.

[Recover one of two complementary labels](Local/RationalProjectorLabels.lean) from
the other and the stored unit.

[Compute a projector product label](Local/RationalProjectorComposition.lean) using the two
complementary labels and the table operation.

[Identify the endpoint and identity labels](Local/RationalProjectorEndpoint.lean) under the
complementary annihilation conditions.

[Start a tower at any upper limit](Gram/RationalTraceTowerSeed.lean) with the rational
order of dimension one, using its single entry to test the norm.

[Evaluate a cyclic basis by successive powers](Gram/RationalPowerEvaluation.lean) with
an integer row normalized at the first column.

[Evaluate a row of powers on a column of representatives](Gram/RationalPowerRowResidue.lean).
Use `evaluation_holds` to read the
entry and `evaluation_modAt`
to obtain the product congruence
modulo a prime.

[Check congruence on standard columns](Local/RationalColumnCongruence.lean) for rectangular
matrices at any prime-power precision.

[Evaluate the first column of an orbit sum](Gram/RationalEvaluationOrbit.lean) up to
the last exponent below the dimension.

[Determine the last power modulo a prime](Gram/RationalEvaluationLast.lean) by cancelling
the shorter orbit sum against the geometric sum.

[Prove that the row of powers is a left eigenrow](Gram/RationalEvaluationAction.lean)
by combining the cyclic columns with the final evaluation.

[Transport congruences through a Kronecker product](Local/RationalKroneckerCongruence.lean)
by changing one tensor factor at a time.

For a [common left eigenrow L](Gram/RationalEvaluationRow.lean) with Lu ≡ 1,
[test the basis multiplication matrices](Gram/RationalEvaluationBasis.lean)
to obtain (uL)Z(uL) ≡ (uL)Z for p-integral regular multiplication matrices Z.
[Repeat the row and unit column](Gram/RationalEvaluationSection.lean)
and [check congruence block by block](Local/RationalBlockPrecision.lean)
to [extend the identity to block matrices](Gram/RationalEvaluationProjection.lean).

Under [block evaluation](Gram/RationalEvaluationTranslation.lean)
a repeated shift becomes a scalar. [Clear its denominator at p](Local/RationalPrimitiveClearing.lean)
and [transport the local comparison](Local/RationalAffineIntertwining.lean)
without clearing each summand separately.

For a p-integral column of square blocks and a unit basis
eigenrow L, [read the p-integral scalar LZu from each block Z](Local/RationalBlockReading.lean).
Repeating Z on the diagonal evaluates to (LZu)I.

[Read the coefficients in Horner order](Local/RationalReadingCoefficients.lean) by taking
the leading scalar first, then reading the lower coefficient
blocks in descending order of degree.

If K and sC are p-integral, [scale the lower terms by s](Local/RationalMonicIntegral.lean)
to obtain p-integral partial sums. A p-integral s also gives
p-integrality of the full scaled monic block polynomial at K.

[Sum the diagonal blocks of A](Matrices/RationalBlockTraceSum.lean) to form T(A).
The trace against a repeated block weight D then reduces
to tr(D T(A)).

If AV = VB and VW = WV = I, [apply the restriction formula with projector I](Matrices/RationalTraceConjugacy.lean)
to obtain tr(Aʲ) = tr(Bʲ) for all j.

For rectangular A and B with AB = ∑ᵢ Uᵢ and BA = ∑ⱼ Vⱼ,
[compare the trace sums without matching individual terms](Matrices/RationalIntertwinedTraceSums.lean).
From FA = AG, cyclicity gives ∑ᵢ tr(F Uᵢ) = ∑ⱼ tr(G Vⱼ).
If XA = AY too, replace F and G by FX and GY and allow the
same rational factor on both sides.

For weights expressed as differences of two traces,
[apply the rectangular argument to each component](Matrices/RationalTraceDifferenceSums.lean).
The two components can use different spaces and rational
factors. Termwise agreement in rational value suffices for
exact equality of the signed sum codes.

For a weight c·tr(F X Aᵢ), [move a tag test inside the trace](Matrices/RationalKeptTrace.lean).
Keep Aᵢ when the tag matches and replace it by the zero matrix
otherwise. This gives exactly the selected weight code.

To [take a right multiplier outside a permuted matrix sum](Matrices/RationalMatrixSumRight.lean),
give a permutation π of the indices with F(π(i)) = B(i)U.
Then ∑ᵢ F(i) = (∑ᵢ B(i))U for any fixed square matrix U.

For A(k) = X A(i) or A(k) = A(i)X, [keep the product rule after testing the two indices](Matrices/RationalKeptProducts.lean).
The two tests must agree. If both fail, both selected matrices
are zero.

If F commutes with each member of a finite matrix family, it
also [commutes with the sum on any fiber of a tag map](Matrices/RationalSelectedCommutation.lean).
Selection replaces the discarded matrices by zero.

If every Aᵢ on a fiber of size r satisfies AᵢW = W, then
[the sum on this fiber sends W to rW](Matrices/RationalSelectedFixed.lean).
This includes empty fibers and leaves other entries unrestricted.

Let r ≥ 1, ABS = S, BAT = T, TBS = rBS and SAT = rAT.
Then [take AT/r and BS as transfer maps](Matrices/RationalRangeTransfer.lean). Their products
in opposite orders give S and T. If YT = TY and XAT = AYT,
then X(AT/r) = (AT/r)Y.

If all selected Aᵢ fix W on the left, [they also fix bW and WV](Matrices/RationalSelectedColumns.lean)
for any rational b and square matrix V. This property respects
entrywise equality.

If r ≥ 1 selected matrices each fix their sum S by left
multiplication, [J = S/r projects onto their common fixed space](Matrices/RationalSelectedAverage.lean).
Thus J² = J, and JW = W exactly when every selected matrix fixes W.

More generally, suppose all selected matrices fix D and ED = J.
For any X with JX = X, [DX is a common fixed preimage of X under E](Matrices/RationalFixedPreimages.lean).
If E is injective on the fixed space, D(EY) = Y for each
fixed Y with J(EY) = EY.

For AC = CH and HT = TB, [the map E = CT satisfies AE = EB](Matrices/RationalAmbientCompression.lean).
If BX = X, then H(TX) = TX. If DT = I and SC(TX) = TX,
then (DS)EX = X.

If also HS = SA and BD = DH, [both CT and DS intertwine](Matrices/RationalAmbientPair.lean).
We have A(CT) = (CT)B and B(DS) = (DS)A. Both S and T
carry fixed columns for the respective operators to fixed
columns for H.

For any rational tables P and Q, [pair their independent parameters](Matrices/RationalDifferenceTable.lean)
to form the table i ↦ P(i,x) − Q(i,y). This supplies the
signed weights for any initial range.

For H of size m × r and D of size r × m, suppose DUH = X
and UB = UHLD. Then [tr(UB) = tr(LX)](Matrices/RationalTraceCompression.lean) by cycling the factors.
Neither H nor D needs an inverse.

For matrices Aᵢ tagged by t(i), [form Bⱼ = c ∑ Aᵢ over t(i) = j](Matrices/RationalFiberTrace.lean).
Then tr(F Bⱼ) equals the sum of c·tr(F Aᵢ) over that fiber.

Given J = HD, DT = X and FH = TL, [transfer the trace pairing as tr(FJ) = tr(LX)](Matrices/RationalDualTraceTransfer.lean).
The same conclusion holds for DT = Xᵀ and FH = TLᵀ by
transposing both factors and cycling the trace.

For V = MP and X = BTL, the relation PB = BQ suffices to
[compute tr(VX) as tr((LMB)QT)](Matrices/RationalRestrictedTraceProduct.lean). The first factor M can
send vectors outside the image of B.

For N ≥ 1, if all N diagonal entries of AB equal tr(X),
[scale B by 1/N to get tr(A(B/N)) = tr(X)](Matrices/RationalNormalizedDiagonal.lean).

When A, B and V are field-linear, [compare T(A) and T(B)](Matrices/RationalPartialTraceSimilarity.lean)
by pairing with each field scalar. The inverse of a nonzero
difference would distinguish the two sums.

The same change of basis [preserves T(Aʲ) for every j](Matrices/RationalBlockTraceSimilarity.lean).
For a monic block polynomial F and rational c, it also identifies
the first mh power traces of cF(A) and cF(B).

For any N, [compare T(Aʲ) and T(Bʲ) for 1 ≤ j ≤ N](Matrices/RationalBlockPowerTraces.lean).
Taking traces of these sums recovers the ordinary power traces
through mh whenever N ≥ mh.

For r × r matrices with r ≥ 1 and matching first r power traces,
[reduce each power to a common polynomial of degree below r](Matrices/RationalPowerReduction.lean).
Read its coefficients from the last row of the corresponding
power of the companion of the common characteristic polynomial.

For a fixed weight W, equality of tr(AʲW) and tr(BʲW) for
0 ≤ j ≤ d [extends to all scalar polynomials of degree at most d](Matrices/RationalWeightedPowerTraces.lean).
The weight may be arbitrary.

For mh ≥ 1, [extend equality of the first mh block power traces to every length](Matrices/RationalBlockTraceExtension.lean).
Test the reduced polynomial against I ⊗ D and vary D to recover
every entry of each diagonal block sum.

For Q = P + ZL with UZ = ZW and LZ = I,
[one block pivot adds tr(W) to the weighted trace](Matrices/RationalBlockStepTrace.lean).

For a field-linear idempotent A with r block pivots and a scalar W
in the regular representation, [sum the pivot contributions](Matrices/RationalBlockScanTrace.lean)
to obtain tr((I ⊗ W)A) = r·tr(W).

The trace pairings with all field scalars determine the
[diagonal block sum T(A) = rI](Matrices/RationalProjectorPartialTrace.lean).
A nonzero difference would be detected by its inverse.

For this projector, [read the rank using only Lu](Local/RationalProjectorReading.lean).
The evaluated trace is r·Lu. If Lu ≡ 1 modulo pᵏ, then
tr(ev(bA)) ≡ br modulo pᵏ for every natural b.

With D = uL, [compare traces after evaluation at L](Local/RationalEvaluatedTrace.lean).
The difference tr(ev(A)) − tr(ev(B)) equals LZu for the
fixed block Z = T(A) − T(B).

For p-integral Z in the regular algebra of a field, let e bound
the clearing exponent of the computed inverse. At a unit basis
eigenrow of precision at least e + 1, [deduce Z = 0](Local/RationalScalarDetection.lean)
from LZu ≡ 0 modulo p^(e + 1).

For p-integral block matrices A and B over a field,
[compute the trace detection depth from the pair](Local/RationalTraceDetection.lean)
before choosing a unit basis eigenrow. If the evaluated traces agree
modulo pᵏ at or above that depth and the row has precision at least k,
then T(A) = T(B) and tr(A) = tr(B).

[Tensor two left eigenrows](Local/RationalKroneckerAction.lean) by multiplying their scalars
and tensoring the normalizing columns.

[Derive the period identity and eigenrow of a power basis](Gram/RationalBasisEvaluation.lean)
from one vanishing orbit sum.

[Specialize the power basis argument](Gram/RationalCyclotomicEvaluation.lean) to the cyclotomic
and negacyclic generators at roots of the indicated orders.

At precision pᵏ, [evaluate the generator at a lifted root](Gram/RationalPowerEvaluationLift.lean)
and [extend its eigenrow to the power basis](Gram/RationalPowerEvaluationBasis.lean).
For the [cyclotomic and negacyclic factors](Gram/RationalPowerEvaluationFactors.lean)
this gives normalized rows. [Tensor two such rows](Gram/RationalTensorEigenrow.lean)
when the second multiplication table has integer entries.

A root of X² − X + c modulo pᵏ gives a
[normalized quadratic eigenrow](Gram/RationalQuadraticEvaluation.lean).
For d + 1 = 4c and p = 2dt + 1 prime, a square root of −d modulo p
suffices for [evaluation at every precision](Gram/RationalQuadraticSplitting.lean)
on a valid quadratic order. [Adjoin further factors](Gram/RationalEvaluatedOrder.lean)
by tensoring the orders and multiplying the required periods.

The [split-prime formula](Gram/RationalEvaluationPrecision.lean)
quantifies over precision after choosing a single prime. For an exact
quotient KX = XA with XY = I over the rationals,
[transfer a vanishing power](Matrices/RationalBlockSimilarity.lean)
after adding the same scalar to both actions.

[Keep the eigenrow and its normalization together](Local/RationalNormalizedEigenrow.lean)
when changing scalar representatives or tensoring two rows.

[Specify one row program for all roots of exact period M](Local/RationalPrimitiveEvaluation.lean)
and use the identity program at period one.

[Build a program for the product of coprime periods](Local/RationalTensorEvaluation.lean)
by evaluating the projected roots in the two factors.

[Compose matrix actions with a carry](Matrices/RationalBlockCarry.lean).
Use `RationalBlockCarry.compose`
to add exponents and
`RationalBlockCarry.swap` to
exchange two commuting factors
at equal total carry.

[Compare the two products on one basis column](Matrices/RationalRegularTransport.lean).
Theorem `scaled_column` accounts
for the image of the source unit
under the matrix J.

[Transport each basis action to a power of T](Matrices/RationalPowerTransport.lean).
Use `powerTransport_at` on a single
basis index and `scaled_identity`
for the full regular representation.

[Pack the iterates of a column into a Krylov matrix](Matrices/RationalKrylovMatrix.lean).
Use `krylov_at` to read an arbitrary
column, `krylov_zero` for the first
and `krylov_succ` for the recurrence.

[Recover the order of a power of a matrix](Matrices/RationalOrderStride.lean).
Use `order_stride` with P = N s
and s positive. It needs the
return test only at j s.

[Use an exact order formula for all exponents](Matrices/RationalExactOrder.lean).
Apply `exactOrder_at` at a chosen
exponent or `exact_stride` to
transfer the formula to a power.

[Compute powers of Kronecker products](Matrices/RationalKroneckerPower.lean) and transfer
identity powers from the factors.

[Assemble a rectangular matrix from a row program](Matrices/RationalAssembleRows.lean)
and read back individual cells or a whole row.

[Evaluate a row as a signed integer](Matrices/RationalRowEvaluation.lean)
with `RationalRowEvaluation.value`.
Use `represents_dot` to identify the
rational entry for integral inputs.

[Form the signed transpose](Matrices/RationalSignedTranspose.lean) with
`RationalSignedTranspose.dual`.
Read paired columns with `dual_even`
and `dual_odd`. Use `entries_dual`
to carry over an entry bound.

[Select rows with even indices](Matrices/RationalEvenRow.lean) using
`RationalSignedTranspose.evenRow`.
Use `even_at` and `odd_at` to read
the two entries of a pair.

[Bound a difference of products by paired terms](Matrices/RationalPairedProducts.lean)
with `RationalMatrixAlgebra.paired_products`.
Group consecutive inner indices to
allow cancellation before bounding
each contribution.

[Read one pair of a matrix product](Matrices/RationalSignedPairs.lean).
Use `selector_pair` for the even
selector and `dual_pair` for the
signed transpose times the same
matrix.

[Read an entry by evaluating its row](Matrices/RationalSliceProducts.lean).
Use `slice_standard` for one basis
vector and `slice_product` for a
product of two basis vectors.

[Sum the even rows of a matrix prefix](Matrices/RationalEvenPrefix.lean).
Use `prefix_zero` for the empty
prefix and `prefix_succ` to add
one more pair of rows.

[Read a chosen column of a row product](Matrices/RationalRowObservation.lean)
using `RationalRowObservation.read`.
Use `read_zero` and `read_add` to carry
zero and addition through the reading.

[Construct an integral approximation to a matrix](Matrices/RationalMatrixRounding.lean)
using `RationalIntegerRounding.matrix`.
Apply `integer_matrix`
for integrality and `matrix_error`
to control the difference after
multiplying back by c.

[Store the columns of a basis multiplication table](Matrices/RationalStructureTable.lean).
Theorem `table_at` reads a coefficient.
Use `column` for the full product column
and `algMul_stdCol` for its interpretation
as a product of standard columns.

[Supply normalized rows for a power basis](Gram/RationalPowerBasisRows.lean) from
the orbit sum, with cyclotomic and negacyclic specializations.

[Transfer a normalized eigenrow to its assembled table](Local/RationalRowTransfer.lean)
at the original prime-power precision.

[Represent a product of multiplication matrices](Gram/RationalTensorGenerator.lean) in the
tensor algebra, including the explicit indices of basis pairs.

[Supply a cyclic action and its normalized row program](Gram/RationalTraceSplitGenerator.lean)
for each of the three basic trace orders.

[Combine split generators at coprime periods](Gram/RationalTraceTensorGenerator.lean) on the
tensor product of the two trace orders.

[Track the split generator, degree and integral unit](Gram/RationalSplitField.lean)
with the bound of one on the absolute values of the table entries.

[Build a tower of split fields](Gram/RationalCyclotomicTower.lean) from descending odd
prime powers and a final binary factor, preserving the bounds.

[Choose a field and row generator](Gram/RationalConductorField.lean) for a factored
conductor with finite support independent of the prime `q`.

For a prime q with M ∣ q−1, [obtain a normalized common eigenrow](Gram/RationalPreciseSplitting.lean)
modulo qᵏ by taking powers of a primitive root and tensoring the rows
for the factors of M. Theorem `Conductor.split_field_precise` uses the
same field and generator for all such primes and precisions.

## How matrices are represented

When the row and column counts are arithmetic terms, the entire matrix
is a single natural number. Its term `A : PTm n` can use `n` free variables.
The dimensions `M` and `N` are separate terms.

### A matrix is a sequence of rows

A [sequence](../../Foundations/MasterCertificate.lean) pairs its length
with a stack of its entries in reverse order. For example, write
`S(a,b) = pairT 2 (pairT b (pairT a 0))`, using numerals for readability.
Then the matrix with rows `[a,b]` and `[c,d]` has code
`A = S(S(a,b), S(c,d))`. Indices start at zero. For example,
`entry A 1` reads the second row and `entry (entry A 1) 0` reads `c`.
The general [accessor](../../Foundations/Table.lean)
is `cell A i j := entry (entry A i) j`.

The [two-by-two constructor](Matrices/RationalTwoByTwo.lean) calls
`sequence` with length two to build each pair. The theorem
`RationalTwoByTwo.square_code` proves the formula for `A` above in iPRA.
For a single read, use `at00`, `at01`, `at10` or `at11`. For instance,

```lean
example (a b c d : PTm n) : Γ ⊢[PRAAx] cell (square a b c d) one zero ≐ c :=
  at10 a b c d
```

For a numerical example, take the entries to be literal natural numbers.
The [pairing function](../../Core/Pairing.lean) is `pairT a b = (a+b)²+a`.
The rows `[1,0]` and `[0,1]` have codes `38` and `18`, respectively.
The entire table has code `S(38,18) = 5,062,590,000,402`. A rational
identity matrix stores rational codes for zero and one in these cells.

Import [`IPRADerivations.Foundations.Table`](../../Foundations/Table.lean)
and open `LeanProofs.IPRA.Foundations.Table` to construct an `M × N`
matrix with `table f M N x`. The term `f : PTm 3` has slots for the row,
column and a parameter. Given iPRA proofs of `i < M` and `j < N`,
`table_lookup` derives

```lean
Γ ⊢[PRAAx] cell (table f M N x) i j ≐ Syn.subst ![i,j,x] f
```

For example, [`RationalColumnProbe.index`](Matrices/RationalColumnProbe.lean)
reads a one-row table that repeats the parameter `j` across all `r` columns.
Its program `var 2` selects the third input. The proof `le_refl one` supplies
the row bound `zero < one`, and `hl` supplies the column bound.

```lean
def indices (r j : PTm n) := table (var 2) one r j

theorem index (j : PTm n) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] cell (indices r j) zero l ≐ j :=
  table_lookup (var 2) one r j zero l (le_refl one) hl
```

For a computed entry, [`ipra_table hi hj [body]`](Matrices/TableLookupTactic.lean)
applies `table_lookup` with the two bound proofs and uses `ipra_eval!` to
substitute the indices and unpack the parameter. If the parameter is
known to equal a pair by a derivation `h`, use
`ipra_table hi hj [body] with [h]`. This also unpacks arguments
inside a symbolic binary or ternary program. For example,
[`TableAddress.address_at`](Matrices/TableAddress.lean) reads the address
`o + (i*k + j)` of row `i`, column `j` in a table of width `k` with offset `o`.
See also the [tests](../../Checks/TableLookupTacticTests.lean).

[Build rectangular matrices whose entries are rational sums](Matrices/RationalSumTable.lean)
from one binary term. The second argument packs the row, column,
stage and parameter.

[Select terms of a common list with a binary test](Matrices/RationalTableMask.lean)
that can depend on the matrix indices and stage.

[Select positions before their stopping stage](Matrices/RationalTableLabel.lean)
when their label in the current column equals the row index.

### What goes in a cell

For a rational entry `(u − v) / d` with `d ≥ 1`, the signed numerator
has positive and negative parts `u` and `v`.
[`rationalCode`](../RationalArithmetic/Representations/RationalCode.lean)
stores `pairT (pairT u v) (d − 1)`. The decoder adds one to the
denominator field, so every read gives a positive denominator.
The lemmas `rationalCode_numerator` and `rationalCode_denominator`
prove the two readouts in iPRA.

For example, `1/2` has code `pairT (pairT 1 0) 1 = 11` and `2/4`
has code `pairT (pairT 2 0) 3 = 87`.
[`rationalEq`](../Optimization/RationalArgmin.lean) compares the values
by cross multiplication. Here both products equal four.

A [Gaussian rational](../Polynomials/Horner/GaussianRationalHorner.lean)
pairs the real and imaginary rational codes. For `1/2 − i/3`, the
imaginary part has code `pairT (pairT 0 1) 2 = 10`, so the cell holds
`pairT 11 10 = 452`. Packing the rows and reading `cell A i j` work
the same way for all three kinds of entries.

### Bounds, shape and equality

The decoder uses truncated subtraction. For example, `entry S(a,b) 2`
drops `2 ∸ 3 = 0` entries from the stack, so it reads `b` again.
For a nonempty sequence of length `N`,
[`entry_clamped`](../../Foundations/SequenceDefaults.lean) proves that
reading index `i` gives the same result as reading `min(i, N−1)`.
In particular, every `i ≥ N` returns the final entry.
The [empty generated sequence](../../Foundations/SequenceDefaults.lean)
has code zero and returns zero everywhere.

For a matrix, apply the rule first to the sequence of rows and then to
the selected row. For example, `cell A 4 0` reads `c` in the matrix above,
and `cell A 4 7` reads `d`. See [`binary_table_at`](Local/RationalBinaryScale.lean)
for a proof covering all indices and zero dimensions.

Use [`shape A M N`](../Polynomials/Elimination/RowReduction/GaussianRationalRowElimination.lean)
when you need to assert that the stored row count is `M` and each row
has length `N`. The theorem `table_scalar_shape` gives this directly for
a generated table. With zero rows there is no width field to read.
Every `0 × N` table has the [empty sequence code](../../Foundations/SequenceDefaults.lean).

[`same`](Gram/SpreadMatrixEquality.lean) compares entry codes over the
specified rectangle. [`matEq`](Local/RationalMatrixAlgebra.lean) uses
`rationalEq` there, so different fraction codes can represent the same value.
Neither comparison checks the stored dimensions. For example, two matrices
with the same first column can agree on an `M × 1` rectangle even if only
one has a second column.

In a generated model, [derive `matEq` from individual cell tests](Matrices/RationalUnitTest.lean).
For the identity test, check that each cell has rational value one
if its indices agree and zero otherwise.

Even `shape` plus agreement on every cell can leave unused data in an
arbitrary code. Write `P = pairT`. The rows `P(1,P(0,0)) = 2` and
`P(1,P(0,1)) = 5` both have length one and sole entry zero. The decoder
never reads the tail after that entry. Packing each as the only row gives
two codes `P(1,P(2,0)) = 50` and `P(1,P(5,0)) = 962` of shape 1 × 1.
The [test](../../Checks/TableLookupTacticTests.lean) proves in iPRA that
the two matrices agree on every cell in the rectangle and have distinct
codes. The table constructor always ends each stack with zero.

For arbitrary input codes, [`coordinateTable A M N`](../../Foundations/TableEntries.lean)
reads the specified rectangle and packs it into a fresh table. Import
`IPRADerivations.Foundations.TableEntries` and open
`LeanProofs.IPRA.Foundations.Table`. The theorem `coordinate_eq_iff` gives

```lean
Γ ⊢[PRAAx] Fm.iff (coordinateTable A M N ≐ coordinateTable B M N)
  (sameCells A B M N)
```

The input codes need no shape assumptions. Copying the one-cell
rectangle above sends both `962` and `50` to `50`. The test proves the
same result for any unused tail on that row. Copying a generated table
at its own dimensions preserves its code (`coordinate_of_table`), so
repeating the copy does nothing (`coordinate_idempotent`).

For two tables *generated* at the same dimensions, equality of the
entry codes does imply equality of the full codes. The hypothesis of
[`RationalTableExt.table_ext`](../../Foundations/TableEntries.lean) is

```lean
Γ ⊢[PRAAx] sameCells (table f m k x) (table g m k y) m k
```

It gives `Γ ⊢[PRAAx] table f m k x ≐ table g m k y`. The programs
`f` and `g` and their parameters can differ. Rational equality alone leaves
the choice of numerator and denominator open.

Use [`ipra_table_ext [hi, hj]`](Matrices/RationalTableExt.lean) to apply this theorem and introduce the
two indices and their bounds. For example,
[`sum_code_eq`](Matrices/RationalMatrixSumCode.lean) carries a hypothesis
`h` under both binders and finishes with the corresponding entry lemma.

```lean
  ipra_table_ext [hi, hj] with [h] using [subst_agrees, subst_matSum]
  exact sum_cell_eq h hi hj
```

In `RationalMatrixAlgebra`, `matMul_cell` identifies entry `(i,j)` of
`matMul A B M N K` with the dot product of row `i` of `A` and column
`j` of `B` over the shared dimension `N`.
If a finite sum already has the summands `A[i,k] B[k,j]`, use
[`matMul_cell_eq_sum`](Local/RationalMatrixAlgebra.lean) to identify the
entry with the sum directly. The proof obligation is a pointwise equality
of rational codes for each `k < N`. For the diagonal, the analogous
[`matTrace_eq_sum`](Matrices/RationalMatrixTraceAndProjectors.lean) accepts
any sum whose terms are the codes of the diagonal entries.

### Comparing rational values by a single code

The [embedding](../RationalArithmetic/Spans/Membership/RationalRowSpanGaussianEmbedding.lean)
`matrix A M N` reads each rational in the rectangle, reduces it to its
canonical fraction and pairs it with a zero imaginary part. For example,
the two fraction codes for `1/2` and `2/4` above give identical embedded
cells. The generated rows discard any unused tails. The
[test](../../Checks/MatrixProductTacticTests.lean) proves in iPRA
that constant tables of `1/2` and `2/4` have different raw codes and
identical embeddings on every nonempty rectangle. The theorem
[`matrix_eq_iff`](Local/RationalMatrixAlgebra.lean) proves both directions
in iPRA.

```lean
Γ ⊢[PRAAx] Fm.iff (matrix A M N ≐ matrix B M N) (matEq A B M N)
```

No shape or reduced-fraction hypotheses are needed. Since equality of
natural numbers is decidable in iPRA, so is `matEq` (`matEq_decidable`).

### Diagonal matrices and their determinants

For a list `S` of rational codes, `diagMat m S` and
[`diagonal S m`](Matrices/RationalDiagonalMatrix.lean) use the same table
program. On the first `m` rows and columns, `diagonal_diag` reads the code
`entry S i` at position `(i,i)` and `diagonal_off` reads the rational zero
code at every other position.

The [determinant](Determinants/SpecialMatrices/RationalDiagonalDeterminant.lean)
equals the product of those entries as a rational number. If each entry is
nonzero, the valuation at any prime is the sum of their valuations. The
empty diagonal has determinant one and valuation zero.

For example, suppose the first two entries have absolute values at most
`U₀/V₀` and `U₁/V₁`, with positive denominators. The
[determinant bound](Determinants/SpecialMatrices/RationalDiagonalBounds.lean)
is `(U₀ U₁)/(V₀ V₁)`. The theorem `determinant_cap` proves this for any
number of entries. At a common scale, the
[logarithm bounds](Determinants/SpecialMatrices/RationalDiagonalLogBound.lean)
add the signed bounds on the factors before rounding. Raising the product
to a natural power multiplies the bound by the exponent.

For a [diagonal of signed prime powers](Matrices/RationalPrimeDiagonal.lean),
let row `i` have scale `p^(−Dᵢ)` where `Dᵢ = Dᵢ⁺ − Dᵢ⁻`.
The [product rule](../RationalArithmetic/PrimeDivisibility/RatioProducts.lean)
adds the `Dᵢ⁻` in the numerator exponent and the `Dᵢ⁺` in the
denominator exponent. The determinant is nonzero and its valuation
at `p` is `−Σᵢ Dᵢ`.

### One program for rational products

The rectangular product `rect A B M N K`, the local algebra operation
`matMul A B M N K` and the square case `product A B m` share a
[table program](Matrices/RationalProductTable.lean). The lookup lemma
`RationalRectangularProduct.lookup` reads a product entry as one linear
combination of rows. The theorem `matrix_matMul` identifies the embedding
of a rational product with the Gaussian product of the embeddings.
[Column evaluation](Matrices/RationalColumnEvaluation.lean) uses this
identity when the final factor has just one column.

Each output cell contains a reduced fraction. The shape is fixed by
`M` and `K`, so agreement on all rational values determines the product
code. In particular,
[`matMul_assoc_code`](Matrices/RationalMatrixProductCode.lean) gives

```lean
Γ ⊢[PRAAx] matMul (matMul A B M N K) C M K L ≐
  matMul A (matMul B C N K L) M N L
```

This also works when an inner dimension is zero. On arbitrary input codes,
multiplication by the identity preserves values and can change the code.
For example, the product replaces a cell holding `2/4` with `1/2`.

### Exact codes for Gaussian products

The [rectangular product](Matrices/GaussianRightMapCode.lean)
`rightMap A B M N K` builds an `M × K` matrix one row at a time.
Each row is itself a generated sequence. The theorem
`coordinate_right_map` proves that copying this rectangle leaves
its code unchanged. The companion result `right_map_copy` shows that
copying each input rectangle also leaves the product unchanged.

To compute just the first `m` rows and `k` columns of the product,
`right_map_restrict` lets us take the first `m` rows of `A` and the
first `k` columns of `B` before multiplying. We still sum over all
`N` inner indices. For example, to read the top left cell we need the
first row of `A` and the first column of `B`.

Products with the same output dimensions have equal codes whenever
their cells agree. This is `right_map_ext`. Applying it to the cellwise
associativity law gives the following equality of natural numbers in iPRA.

```lean
Γ ⊢[PRAAx] rightMap (rightMap A B M N K) C M K L ≐
  rightMap A (rightMap B C N K L) M N L
```

This is `right_map_compose`. It works for arbitrary input codes and
includes zero dimensions. For square output, `right_map_rectangular`
identifies the code used in Cauchy–Binet expansions. When all three
dimensions agree, `right_map_square` identifies the code used by
[determinant multiplicativity](Determinants/GaussianRightMapDeterminant.lean).
For an application, see how
[`weighted_gram_right_map`](Gram/RowGramChange.lean) derives
`G(AT) = T* G(A) T` for fixed row weights.

### Selecting columns with a bit mask

The [rational selector](Matrices/RationalBitSelector.lean) uses
[prefix counts](../../Foundations/BitEnumeration.lean) to number the
ones in a binary sequence. For the mask `[0,1,0,1]` the selector has
rows `[0,1,0,0]` and `[0,0,0,1]`. Multiplying a two-column matrix by it
on the right places those columns at indices 1 and 3.
The theorem `matMul_bitSelector_at` proves that reading a selected column
recovers the corresponding input column. The proof uses the count of
earlier ones to identify the unique contributing row.

### Hankel matrices

The [integer Hankel construction](Matrices/IntegerHankel.lean) takes a
sequence of signed integer pairs and stores the moments as rational
codes. For example, when `m = 2`, the two rows are `[t₀, t₁]` and
`[t₁, t₂]`. The right hand side of the recurrence system is the column
`[−t₂, −t₃]`. In general, cell `(i,j)` reads moment `i+j` and row `i`
of the right hand side reads the negation of moment `i+m`.
The theorems `same_hankel` and `same_tail` prove equality of the
generated codes given agreement on the first `2m` moments.

When the Hankel matrix has full rank, the
[first-column solver](Matrices/RationalFirstColumnSolver.lean) reads
the solution in reverse order. For the two-row example, solving
`H x = [−t₂, −t₃]ᵀ` gives the stored coefficients `[x₁, x₀]` of
`X² + x₁ X + x₀`. The [recovery proof](Matrices/IntegerHankelRecovery.lean)
checks the recurrence and also handles a supplied column of signed
moments with a common denominator. The [dual basis](Matrices/IntegerHankelDual.lean)
uses symmetry to turn a computed right inverse into a left inverse.
Thus two coefficient lists giving the same moments agree at every
index below the matrix size after embedding their rational entries.

The [sampling proof](Matrices/IntegerHankelSampling.lean) chooses one
precision for all `2m` moments. Its `sampled_prefix` theorem gives
agreement with the reference moments, so `same_hankel` and `same_tail`
fix both codes before any rank check. The proof uses the
[signed sequence decoder](../../Foundations/SignedSequence.lean) to
read the difference of the two naturals in each entry.

### Bounding a table code

Given a bound `c` on each cell of an `R × N` generated table,
[`table_le_cap`](Matrices/TableBounds.lean) bounds its code by the
table of the same shape filled with `c`. This applies the
[sequence bound](../../Foundations/SequenceCaps.lean) at each of the
two levels. For a signed cell, use `pairT cap cap` when each of its
positive and negative parts is at most `cap`. Adding one to the
result gives the exclusive search bound `signedTableSearchBound`.

### Selected row minors and their denominators

Open `LeanProofs.IPRA.Analysis.GaussianRowMinor` to use the row selection,
support and denominator lemmas.
[`minorDet A b N j`](Determinants/CauchyBinet/RowMinor.lean) takes the
determinant of the rows specified by the `N` base-`b` digits of `j`.
The [support bit](Determinants/CauchyBinet/RowMinorSupport.lean) accepts
exactly the strictly increasing words with nonzero determinant.
For a table of full column rank, the
[Cauchy–Binet search](Determinants/CauchyBinet/RowMinorFullRank.lean)
finds such a word below `b^N`.

For a matrix with `b > 0` rows and `N` columns, each digit of a
row-selection word is reduced modulo `b`. Every word therefore selects
`N` valid rows, including words with repeated digits. If `E > 0` clears
the real and imaginary parts of all entries, then `E^N` clears both
parts of the selected determinant. See
[`selected_minor_has_den` and `selected_minor_has_lcm_den`](Gram/RowMinorDenominator.lean).
The [finite height bound](Determinants/CauchyBinet/RowMinorGaussianHeight.lean)
uses the same determinant and the prime valuations of its squared norm.

### Comparing two product entries

In [`RationalMatrixAlgebra`](Local/RationalMatrixAlgebra.lean),
`matMul_cell_ext` proves equality of two dot products by comparing
the summands at each inner index. Only the inner dimensions have to
agree. The rows, columns and outer dimensions can differ. The
[transpose law](Matrices/RationalMatrixTranspose.lean) uses commutativity
of each scalar product after swapping the two indices.

When the inner dimensions differ, `matMul_cell_prefix` discards a zero
tail and `matMul_cell_suffix` discards a zero prefix. The remaining terms
must agree in order. For example, multiplying `[Y Z]` by a block diagonal
matrix with blocks `U` and `V` gives `[YU ZV]`. The
[proof](Local/RationalLocalLattice.lean) uses the prefix for columns of
`YU` and the suffix for columns of `ZV`.

### Denominators of column products

An integer multiple of a rational entry has a reduced denominator
dividing the original denominator. The [dot product lemma](Matrices/RationalColumnBudget.lean)
`dot_dvd` applies this fact at each entry of the row, then uses
[`sum_dvd`](../RationalArithmetic/FiniteSums/RationalIdentities/RationalSignedCommonDenominator.lean)
to show that the product of the column denominators clears the whole dot
product. For instance, entries `1/2` and `1/3` give a common
denominator of six for all integer linear combinations.

### Sparse rows and columns

When only one or two terms can contribute to a dot product, use
[`matMul_cell_single`](Local/RationalMatrixAlgebra.lean) or
[`matMul_cell_pair`](Local/RationalMatrixAlgebra.lean). For two
indices, prove they are distinct and that all other summands vanish.
The two selected entries can themselves be zero.

For example, a row with entries `1` at `a` and `c` at `b` and zeros elsewhere
selects row `a` plus `c` times row `b` from the right factor.
Use [`matMul_add_row`](Local/RationalElementaryMatrices.lean) for this operation or `matMul_copy_row` for a unit row.
The column versions apply on the right. The
[pivot proofs](Local/RationalPivotElimination.lean) use both versions.

For example, left multiplication by the [commutation matrix](Matrices/RationalKroneckerProduct.lean)
`commPermMat 2 3` reads the rows of its right factor in order
`0, 2, 4, 1, 3, 5`. Write the output index as `r = 3q + s` with
`s < 3`. The only nonzero entry of row `r` is a one in column
`2s + q`, so `matMul_copy_row` selects that input row. Swapping the
dimensions recovers `3q + s` by uniqueness of quotient and remainder.
This gives the inverse in `commPermMat_mul_inv`.

To show that a matrix entry is integral at a prime `p`, use
[`integral_choice`](Local/RationalMatrixAlgebra.lean) when an equality
test chooses between two integral values. For elimination at pivot `k`,
[`integral_pivot_coeff`](Local/RationalElementaryMatrices.lean) only
requires integrality of the coefficients with `k < i < m`. These are
the only coefficients that can enter the matrix. The same lemma applies
to row and column elimination.

For a rectangular matrix, suppose the off-diagonal entries in every row
or column before `k` are zero. With a nonzero pivot at `(k,k)`, first
clear the column below the pivot. The column is now zero everywhere
else, so adding its multiples to later columns can change only row `k`.
The lemmas [`pivot_row_unchanged` and `pivot_prefix_next`](Local/RationalPivotElimination.lean)
use this observation to extend the zero pattern through `k`.
[Gaussian elimination](Local/RationalLocalExceptional.lean) uses the same
fact to preserve unit diagonal entries and divisibility off the diagonal.

### Splitting a rectangle into blocks

A slice `subMat A r c m n` starts at row `r` and column `c` and has size
`m × n`. For the rectangle of size `(p+q) × (u+v)`,
[`matEq_rectangular_blocks`](Matrices/RationalMatrixSlices.lean)
proves that joining these four slices recovers `A` up to `matEq`.

| | First `u` columns | Last `v` columns |
|---|---|---|
| First `p` rows | `subMat A zero zero p u` | `subMat A zero u p v` |
| Last `q` rows | `subMat A p zero q u` | `subMat A p u q v` |

The cuts are independent, and any block size can be zero. Import
`IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSlices`
for the slicing and row permutation lemmas. They retain their names
in the `RationalLocalDefect` namespace.
For a square matrix with matching cuts, a zero lower-left block gives
an upper triangular block matrix. A zero upper-right block gives the
lower triangular case.

[`blocks A B C D p q u v`](Matrices/RationalBlockPartitions.lean)
assembles the four pieces left to right, then top to bottom.
`matEq_blocks` reduces equality to the four matching pairs of blocks.
The theorem `identity_blocks` recovers the familiar square case with
identity matrices on the diagonal and zero matrices elsewhere.

To select a rectangular block of a product, multiply the corresponding
rows of the first factor by the corresponding columns of the second.
[`subMat_matMul_code`](Matrices/RationalMatrixSlices.lean) proves equality
of the two table codes, including when the dot products are empty.
The same file proves that transposition exchanges the two intervals.
Restriction to a rectangular slice commutes with addition, negation,
and scalar multiplication, and a principal square of the identity has
the identity code. These are equalities of the actual generated tables,
so they hold even when the input fractions are unreduced.

For rectangular factors `A` and `B`, the block of `A ⊗ B` at `(r,c)`
has the [same code](Matrices/RationalKroneckerProduct.lean) as `B`
scaled by `A[r,c]`. The [square block rules](Matrices/RationalBlockSchur.lean)
use these code equalities to prove entrywise rational equality.
The [swap matrix](Local/RationalElementaryMatrices.lean) also has the
same code when its endpoints are interchanged. If they coincide, its
code is exactly the identity table.

The [block product rules](Matrices/RationalBlockProducts.lean) also
work for rectangular matrices. For example, `blocks_mul_diag` multiplies
the first block column on the right by `U` and the second by `V`, giving
rows `[AU BV]` and `[CU DV]`. For a left factor with rows `[X 0]` and
`[Y I]`, `lower_id_mul_blocks` gives rows `[XA XB]` and `[YA+C YB+D]`.
The [Jacobi retraction](Local/RationalLocalJacobiRetraction.lean) uses
both rules to compute a change of basis for a bordered Gram matrix.

For matrices partitioned into square blocks of the same size, use
[`blk_matMul_single_term`](Matrices/RationalBlockSchur.lean) when only
one product can contribute to an output block. To get
`(A B)[r,c] = A[r,k] B[k,c]`, prove that `A[r,t] B[t,c]` is the zero
matrix for every other index `t`. The selected product may itself vanish.
For instance, the [block metric](Matrices/RationalStarAlgebraTraceForm.lean)
is block diagonal, so it selects `k = r` on the left and `k = c` on the right.

The theorem `product_row_upper` multiplies a row `[A B]` by a matrix
with rows `[Y Z]` and `[0 I]`, giving `[AY AZ+B]`. The operation
`extendRows E P Q c` applies a rectangular map `E` to the first `Q` rows
and preserves the last `c` rows. Its output has `P+c` rows.

For an application, consider a stack with top block `T X` and bottom
block `B`. Let `R` be the local row basis computed from `T`. The theorem
[`rowLatticeVal_vcat_rowBasis`](Local/RationalLocalDefect.lean) uses
`extendRows` on the two integral maps relating `T` and `R`. If the stack
with top block `R X` and the same bottom block `B` has full column rank,
so does the original stack, and their row lattices have the same valuation.
This covers the ordinary and scaled quotient stacks.

For three blocks, [`blockDiagMat_assoc`](Matrices/RationalBlockAssociativity.lean)
regroups `diag(diag(A,B),C)` into `diag(A,diag(B,C))`. Their side lengths
`(a+b)+c` and `a+(b+c)` are different iPRA terms. The theorem compares both
matrices at the first size. Use `matEq_dim_congr` with proofs of associativity
to change the two dimensions of the comparison to the second size.
The same file provides `hcatMat_assoc` for adjacent columns and
`vcatMat_assoc` for stacked rows.

### Composing scaled matrix equations

[Scaled matrix equations](Matrices/RationalScaledMatrixEq.lean) can be
multiplied on either side or transposed while keeping the scalar factors
outside. Given `a A = b B` and `c C = d D`, use `scaledMatEq_compose` to derive
`(ac) A = (bd) D` when `B = C`. All four scalars may be zero.

In the [lift chain](Matrices/RationalLiftChainExchange.lean),
`chainCommutes_ind` composes the previous row equation with a single
commuting square. The tactic `ipra_mat_mul` proves equality of the middle
matrices by associativity.

### Rewriting a product of rational matrices

Use [`ipra_mat_integral`](Local/RationalMatrixIntegralityTactic.lean)
to prove that every entry of a matrix has denominator prime to `p`.
The tactic checks the dimensions and prime in each hypothesis. It can
use an integrality proof for an entire subexpression, or work inward
through products, sums, differences, transposes, scalings and blocks.
Pass extra facts in brackets, for example `ipra_mat_integral [h.andE₂]`.

To use a known matrix equality, put the target matrix on its left.
Here the proof needs no information about the denominators in `B` or `C`.

```lean
example (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N)
    (e : Γ ⊢[PRAAx] matEq (matMul B C M K N) A M N) :
    Γ ⊢[PRAAx] integralRect p (matMul B C M K N) M N := by
  ipra_mat_integral using e
```

This works because matrix multiplication produces well-formed entries.
For an arbitrary target code you must supply a `wellFormedRect` proof.
For instance, the rational numbers `1/1` and `2/2` agree, but only the
first displayed denominator is prime to 2.
The [tests](../../Checks/MatrixIntegralityTacticTests.lean) cover this
requirement and mismatches in the prime and dimensions.

Use [`ipra_mat_mul`](Matrices/RationalMatrixQuotient.lean) to reassociate
products and remove identity matrices. Pass derivations of `matEq` to
substitute adjacent factors anywhere in a product. For instance, in
[`project_between`](Matrices/RationalProjectionChange.lean) we have
`PA = UP′`, `BQ = Q′V` and `P′XQ′ = Y`. The proof of `P(AXB)Q = UYV` is

```lean
ipra_mat_mul [ha, hb, hx]
```

When both sides are products with the same outer dimensions, the
tactic also proves equality of their actual codes. For instance, given
`h : Γ ⊢[PRAAx] matEq A B m k`, the two products below are equal even
though their inner dimensions can differ.

```lean
example (h : Γ ⊢[PRAAx] matEq A B m k) :
    Γ ⊢[PRAAx] matMul (identityMat m) A m m k ≐ matMul B (identityMat k) m k k := by
  ipra_mat_mul [h]
```

For an arbitrary code `A`, use `matEq` to remove the identity from
`matMul (identityMat m) A m m k`. A value-preserving simplification can
discard hidden tails or reduce fractions in `A`.

The rational and Gaussian [matrix product tactics](Matrices/MatrixProductTactic.lean)
infer the proof context from the goal. For example, `ipra_mat_mul
[transpose_transpose A m k]` rewrites a double transpose inside a product
even under a new assumption. A rule must still hold in the current context.

The tactic works in a quotient of codes with the specified dimensions.
Two codes represent the same class precisely when `Γ` proves their
entrywise rational equality. The tactic appends a variable right factor
and associates products to the right, so a rule `BC = D` can match
`B(CX)` for any compatible `X`. Choosing the identity for the last factor
then yields the original iPRA derivation. This argument keeps the order of
the factors and the dimensions fixed. It gives no equality of raw codes.
If a dimension is written as a local `let` in the product and expanded in
the goal, the tactic retries with local definitions unfolded.

For a product of three rational matrices, given `h` proving `BC = D`, the
[product rule](Matrices/RationalMatrixProducts.lean) `matMul_replace_right A M h`
proves `(AB)C = AD` for an `M`-row matrix `A`. If `D` is the identity,
`matMul_inverse_pair_right A M h` gives `(AB)C = A` directly. The
[zero product rules](Local/RationalBlockTriangular.lean) handle `D = 0`.

### Determinant of a block triangular matrix

For square `A` and `B` of sizes `p` and `q`, and a `q × p` matrix `C`,
[`determinant_blockLowerTri`](Local/RationalBlockTriangular.lean) uses
the factorization

```text
⎡ A  0 ⎤   ⎡ A  0 ⎤ ⎡ I  0 ⎤ ⎡ I  0 ⎤
⎣ C  B ⎦ = ⎣ 0  I ⎦ ⎣ C  I ⎦ ⎣ 0  B ⎦.
```

The middle factor is [unit lower triangular](Matrices/RationalTriangularDeterminant.lean),
so its determinant is one. Each outer factor contributes the determinant
of its nonidentity block. The [product rule](Matrices/RationalMatrixProducts.lean)
therefore gives `det A · det B`, including when a block is singular or empty.

### Reading an inverse diagonal entry

For a nonsingular matrix `A`, multiply entry `(i,i)` of its inverse by
`det A`. The result is the determinant of the matrix obtained by deleting
row and column `i`. The proof of
[`det_mul_ratInv_diag`](Matrices/RationalSpectralAndTraceBounds.lean)
swaps index `i` with the last index on both axes, then applies
[Jacobi’s complementary minor identity](Local/RationalLocalJacobi.lean)
with a final block of size one. The complementary block may be singular.
For example, the matrix with rows `[0,1]` and `[1,0]` is its own inverse
and both principal cofactors are zero.

### Recovering a left inverse from a bordered Gram matrix

Let `X = [W P]` and `H = Xᵀ J X + diag(0, C)`. By
[`bordered_blocks`](Gram/RationalBorderForm.lean), the border affects only
the bottom right block. Thus the first columns of `H` are `Xᵀ J W`.
If `H` is invertible, the first rows of `H⁻¹ Xᵀ J` form a left inverse
of `W`. The proof [`border_reader`](Gram/RationalBorderReader.lean)
works for an arbitrary border `C`, even when `J` is singular.

The [local Jacobi proof](Local/RationalLocalJacobi.lean) specializes this
to a scalar border and clears the denominators of the left inverse to
certify full column rank at a prime.

### Repeating a metric on diagonal blocks

If `TU = I`, then `(I ⊗ T)(I ⊗ U) = I` by
[`blockMetric_inverse_pair`](Matrices/RationalStarAlgebraTraceForm.lean).
The [determinant of a block adjoint](Matrices/RationalBlockAlgebraDeterminant.lean)
then follows from invariance under conjugation and transpose.

### Determinants in local Smith normal form

Suppose `S = L A R` is diagonal and the determinants of `L` and `R` are
units at `p`. Then `A` is nonsingular exactly when every diagonal entry
of `S` is nonzero. In that case the valuation of `det A` is the sum of the
valuations of those entries. The [integral](Local/RationalLocalSmith.lean)
and [rational](Local/RationalLocalInversion.lean) Smith proofs both apply
`nonzero_iff_of_diagonal_factorization` and `value_of_diagonal_factorization`.

For a nonsingular product `A = L B`, an integral left factor suffices for
the inequality `vₚ(det B) ≤ vₚ(det A)`. See
[`det_val_le_of_integral_left_factor`](Local/RationalLocalLattice.lean).

### Changing the columns of a Gram matrix

For an `m × r` matrix of columns `V` and an `m × m` form `G`, the term
`metricGram G V m r` represents the `r × r` matrix `Vᵀ G V`. For an
`r × s` matrix `B`, [`metricGram_right_factor`](Gram/RationalGramPullback.lean)
proves the identity

```text
(V B)ᵀ G (V B) = Bᵀ (Vᵀ G V) B.
```

For `C` of shape `m × r`, suppose that `Cᵀ W C = H`. If `C Y = I`, then
[`metricGram_right_inverse`](Gram/RationalGramPullback.lean) gives
`Yᵀ H Y = W` by applying the identity to the columns of `Y`. A right inverse
suffices, even if `C` is rectangular. An [intertwining equation](Matrices/RationalInducedIsometry.lean)
similarly transfers an isometry to the induced form.

The determinant library's `gramMatrix G V m` is [definitionally equal](Gram/RationalGramPullback.lean)
to `metricGram G V m m`. Lean can therefore use a theorem about one
directly for the other. In particular, the square pullback theorem
is the rectangular theorem with all dimensions set to `m`.

For rectangular matrices, [`metricGram_pullback_code`](Gram/RationalGramPullback.lean)
takes entrywise proofs of `Z = C Y` and `Cᵀ W C = H` and proves equality
of the **table codes** of `Zᵀ W Z` and `Yᵀ H Y` in iPRA. The two products
can have different inner dimensions. They generate normalized entries
in the same table shape, so the [product code theorem](Matrices/RationalMatrixProductCode.lean)
applies. See the [scaled frame](Gram/RationalGramTransformFee.lean)
and [local change of basis](Local/RationalLocalLifting.lean) proofs for
uses of the entrywise result.

For a square `B`, [`determinant_metricGram`](Gram/RationalGramPullback.lean)
gives `det(Bᵀ H B) = det(B)² det(H)`. If the left side is nonzero,
[`metricGram_nonzero_factors`](Gram/RationalGramPullback.lean) gives both
nonsingularity proofs. With a prime `p`, [`metricGram_value`](Gram/RationalGramPullback.lean)
then computes the valuation as `vₚ(det H) + 2 vₚ(det B)`. The
[row-lattice bound](Local/RationalLocalOptimalCarry.lean) applies this
to a row basis and uses integrality to bound the first summand below by zero.

### Selecting principal submatrices

Given an index program `p`, select the corresponding rows of the identity
and let `V` be their transpose. The [coordinate restriction](Matrices/RationalCoordinateEmbedding.lean)
of `H` is `Vᵀ H V`. This explains the different hypotheses of the
[positivity rules](Matrices/RationalPositiveDefiniteEquivalence.lean).

* `posSemiDef_restriction` allows repeated indices. The restricted form at
  `x` evaluates the original form at `V x`. The same argument gives
  [`loewnerLe_restriction`](Matrices/RationalLoewnerAndFischer.lean).
* `positivePivots_restriction` needs an embedding. A program that decodes
  each selected index proves that the columns of `V` are distinct basis
  vectors. Then `Vᵀ V = I`, so `V x` is nonzero whenever `x` is nonzero.

For a contiguous block of length `k` starting at `r`, the program is
`i ↦ r + i` and the decoder uses truncated subtraction by `r`.
The bound `r + k ≤ m` suffices, including for an empty block.

### Why inversion reverses the Loewner order

For symmetric invertible matrices `A` and `B`, set `X = A⁻¹`, `Y = B⁻¹`
and `D = X − Y`. The identity [`ratInv_sub_gram`](Matrices/RationalLoewnerAndFischer.lean)
writes the inverse difference as a sum of two Gram matrices.

```text
Dᵀ A D + Yᵀ (B − A) Y = D
```

Indeed, the first term is `D − D A Y` since `A X = I`. The second is
`D A Y` since `Y B = X A`. If `A` is positive definite and `A ⪯ B`,
then `B` is positive definite too. Both Gram matrices are positive
semidefinite, so their sum proves `B⁻¹ ⪯ A⁻¹`. The proof of
[`loewnerLe_ratInv`](Matrices/RationalLoewnerAndFischer.lean) uses
`posSemiDef_metricGram` twice and `posSemiDef_matAdd` once.

### Passing from positive definite to semidefinite inputs

Suppose a scalar test `f` is nonnegative on positive definite matrices,
and `f(A + εI) = f(A) + ε f(I)` for a symmetric positive semidefinite
matrix `A`. Then `f(A) ≥ 0`. The proof in
[`nonneg_of_identity_perturbation`](Matrices/RationalSpectralAndTraceBounds.lean)
uses a single rational choice. If `f(A) < 0`, set

```text
ε = −f(A) / (1 + f(I)).
```

Then `ε > 0`, so `A + εI` is positive definite. Yet its test value
is `f(A) / (1 + f(I)) < 0`, a contradiction.

The trace bound uses the test `X ↦ tr(X B)`. The
[Kronecker product proof](Matrices/RationalSchurProductAndOppenheim.lean)
applies the same rule twice to `vᵀ (X ⊗ Y) v`, varying one factor at a time.

### Why the Schur product preserves nonnegativity

Write `A ∘ B` for entrywise multiplication. If `A` is symmetric, set
`D = diag(u)` and write the quadratic form as a trace.

```text
uᵀ (A ∘ B) u = tr((A ∘ B) u uᵀ)
              = tr(B ((u uᵀ) ∘ Aᵀ))
              = tr((Dᵀ A D) B)
```

The middle equality holds for rectangular factors of compatible sizes.
Both sides sum the same products of three entries. The last step uses
symmetry of `A` and cyclicity of the trace. See
[`quadForm_matHadamard`](Matrices/RationalSchurProductAndOppenheim.lean).

If both quadratic forms are nonnegative, so is the form of `Dᵀ A D`.
This matrix is symmetric, so
[`trace_mul_posSemiDef_nonneg`](Matrices/RationalSpectralAndTraceBounds.lean)
applies. In particular, the [Schur product theorem](Matrices/RationalSchurProductAndOppenheim.lean)
only requires symmetry of the first factor.

For the **positive definite** case, take both factors symmetric positive
definite. Their Kronecker product is positive definite. Select the rows
and columns with indices `m i + i` for `0 ≤ i < m`. For example, when
`m = 3` these indices are `0, 4, 8`. The selected entry is

```text
(A ⊗ B)[m i + i, m j + j] = A[i,j] B[i,j].
```

The [restriction identity](Matrices/RationalSchurProductAndOppenheim.lean)
`matHadamard_restriction` holds for arbitrary square matrices.
The decoder in `kronDiagonal_embeds` takes the remainder modulo `m`.
Thus the selection preserves strict positivity by `positivePivots_restriction`.

### How a Schur complement gives Oppenheim’s inequality

Split a symmetric matrix `M` into two block rows and columns, with the
leading block positive definite. Write `S(M)` for its Schur complement
and `E(C) = diag(0,C)` for a matrix supported on the trailing block.
The largest `C` satisfying `E(C) ⪯ M` is `S(M)`.

* Completing the square in the first vector gives
  [`E(S(M)) ⪯ M`](Matrices/RationalLoewnerAndFischer.lean)
  by `blockDiagMat_blockSchur_le`.
* Choose the first vector to make that square vanish. Then
  [`le_blockSchur_of_blockDiagMat_le`](Matrices/RationalLoewnerAndFischer.lean)
  gives `C ⪯ S(M)` from `E(C) ⪯ M`. This step only needs the leading
  block to be invertible.

For symmetric positive definite `A` and `B`, entrywise multiplication
by `B` preserves the order. Applying it to the first bound gives

```text
E(S(A) ∘ B₂₂) = E(S(A)) ∘ B ⪯ A ∘ B.
```

The second bound now gives `S(A) ∘ B₂₂ ⪯ S(A ∘ B)` for any trailing
block size. See [`loewnerLe_blockSchur_matHadamard`](Matrices/RationalSchurProductAndOppenheim.lean).
For a single trailing entry this compares the final pivots. Multiplying
by the determinant bound for the leading block proves
`det A · ∏ᵢ Bᵢᵢ ≤ det(A ∘ B)` by induction.

### Working with a metric projector

The [projector formula](Matrices/RationalMatrixTraceAndProjectors.lean)
is `Π = V (Vᵀ G V)⁻¹ Vᵀ G`. Its leftmost factor is `V`. Two consequences
hold even without an invertibility hypothesis on the Gram matrix.

* `metricProjector_fixed_by G h` derives `P Π = Π` from `h : P V = V`.
* `matMul_metricProjector_zero G h` derives `P Π = 0` from `h : P V = 0`.
  Here `P` can be rectangular.

For an invertible Gram matrix, `metricProjector_mul_V` gives `Π V = V`.
Taking `P = Π` in the first rule proves idempotence. The
[orthogonal basis](Matrices/RationalOrthogonalBasis.lean) proofs also use
the rule on a block of columns, and the
[greedy selection](Matrices/RationalGreedySubspaceSelection.lean) proofs
use it to show that an ambient projector fixes the selected projector.

The [greedy rank estimate](Matrices/RationalMetricTraceInequalities.lean)
uses the same argument for a single Gram matrix and for an average of
translates. Given the support and scale assumptions,
`matrix_greedy_gain_of_trace_bounds` needs three estimates for the
self-adjoint matrix `A`. They are a lower bound on `tr(A)` and upper
bounds on `tr(A²)` and `tr(D A)`, where `D` is the smaller projector.
The conclusion gives both `199 ℓ s ≤ 200 v k` and `199 ℓ a₀ ≤ 200 v k`,
where `ℓ` and `v` are the traces of the smaller and ambient projectors.

Suppose `G` is positive definite and the current columns `V` have
positive Gram pivots. Append a column `w` and let `u = w − Π w`.
If `uᵀ G u` is positive,
[`metricProjector_appendCol_of_residual`](Matrices/RationalOrthogonalBasis.lean)
shows that the enlarged Gram matrix has positive pivots. Its projector
`P` is the sum of `Π` and the projector onto `u`. The same proof gives
`P Π = Π` and `P w = w`, so the basis induction can keep every column
fixed by `Π` and add `w`. The theorem accepts any vector code that
represents the residual, including `w` itself when `Π w = 0`.

### Restarting Schur elimination

Suppose the first `p` updates have been performed on a matrix `A`.
Let `B` agree with the square block of the residual starting at row
and column `p`, and let `b` be its size. The theorem
[`residual_slice`](Gram/RationalPivotAgreement.lean) shows that after
`k ≤ b` more updates this block still agrees with the result of doing
`k` updates on `B`. A certificate of nonzero pivots for either matrix
suffices. The matrices can have different sizes.

With `p = 0`, the theorem `pivot_eq` gives equality of corresponding
pivots in a leading block. For a symmetric matrix with positive pivots
in that block, the [bordered matrix proof](Matrices/RationalOrthogonalBasis.lean)
uses the same induction to compare the remaining pivots with those of the
Schur complement.

For a symmetric form `G`, append columns `W` to an existing block `V`.
If the Gram matrix of `V` is invertible, write `Q` for the complementary
projector. Then [`blockSchur_metricGram_hcat`](Matrices/RationalOrthogonalBasis.lean)
identifies the Schur complement of the enlarged Gram matrix with the
Gram matrix of `Q W`. The theorem `gram_hcat_positivePivots_iff` tests
positive pivots of the enlarged matrix by testing `V` and `Q W` separately.
The single-column rule takes `W` of width one.

### Completing a basis and bounding its Gram determinant

[`completeBasis`](Matrices/RationalOrthogonalBasis.lean) extends the
initial columns by selecting standard basis vectors. To prove full rank
or positive Gram pivots, import that file alone.

For the logarithmic estimate, import
[`RationalCompletedBasisLogBound`](Gram/RationalCompletedBasisLogBound.lean).
Its theorem `completeBasis_gram_log_under` uses one bound on the squared
norms of the initial columns and another on the diagonal of the metric.
The latter bounds the squared norms of the added vectors. In the product
bound each factor occurs once for each column in its group.

### Rotating factors under the trace

For an `M × N` matrix `A` and an `N × M` matrix `B`, the two traces
`tr(A B)` and `tr(B A)` sum the same rectangular array of products
`A[i,j] B[j,i]`. Summing by rows gives the first trace and summing by
columns gives the second. The [cyclicity proof](Matrices/RationalMatrixTraceAndProjectors.lean)
uses rational finite sums throughout. It includes either dimension being zero.

Use [`ipra_mat_trace`](Matrices/RationalMatrixTraceTactic.lean) for
equalities of traces of rational matrix products. The identity
`tr(ABC) = tr(BCA)` works even when the two square matrices have
different dimensions. If `A`, `B` and `C` have sizes `m × k`, `k × r` and
`r × m`, a rule `h` proving `CA = D` also gives `tr(ABC) = tr(BD)`.

```lean
example (h : Γ ⊢[PRAAx] matEq (matMul C A r m k) D r k) :
    Γ ⊢[PRAAx] matTrace (matMul A (matMul B C k r m) m k m) m ≐
      matTrace (matMul B D k r k) k := by
  ipra_mat_trace [h]
```

The tactic tries each rotation of the left product and calls
`ipra_mat_mul` to compare the two products. It preserves cyclic order.
For example, going from `ABC` to `ACB` can require an additional rule
such as `BC = CB`. Unfold definitions that hide factors first, as in
[`shear_trace`](Matrices/RationalFlagShear.lean).

### Bounding a quadratic form by the trace

For a column `v`, the matrix `vvᵀ` has the quadratic form `w ↦ (vᵀw)²`.
Cauchy–Schwarz therefore gives `vvᵀ ⪯ (vᵀv)I`, where `⪯` means that
the inequality holds on every test column. In the [trace bounds](Matrices/RationalSpectralAndTraceBounds.lean),
`outer_le_normSq_id` proves this comparison. For any symmetric positive
semidefinite `A`, the map `X ↦ tr(AX)` preserves this order. Applying
it to the comparison yields

```text
vᵀ A v = tr(A vvᵀ) ≤ tr(A (vᵀv) I) = tr(A) (vᵀv).
```

The first equality follows by cycling the factors until the matrix
inside the trace is one by one. Since `v` is arbitrary, the inequality
gives `A ⪯ tr(A) I` even when `A` is singular.

For a rectangular `V`, `trace_gram_swap` uses the same cyclicity to
derive `tr((Vᵀ A V) B) = tr(A (V B Vᵀ))`. In particular, if `A` is
diagonal, the right side is a weighted sum of the diagonal entries
of `V B Vᵀ`.

### Transposes and subtraction

[`RationalMatrixTranspose`](Matrices/RationalMatrixTranspose.lean) gives
the entrywise laws for transposing rectangular matrices. Transposing
twice recovers the original entries. Use `matEq_of_transpose` to prove a
matrix equality by proving it for the transposes. For a product, the shared dimension
stays the same while the outer dimensions swap places. The diagonal
and identity cases use the same argument. On the diagonal the two
indices agree, and off the diagonal both entries vanish.

[`RationalMatrixDistributivity`](Matrices/RationalMatrixDistributivity.lean)
derives both distributive laws from block multiplication. For example,
write `B + C` as the product of the block row `[I I]` and the column
with blocks `B` and `C`. Multiplying on the left by `A` changes the row
to `[A A]`, giving `AB + AC`. The same module proves that transpose
preserves sums and negation. Double negation restores each rational value
even if the code of that value changes.

For a known decomposition `X ≈ A + B` and `Y ≈ B`, use
[`matSub_eq_of_add`](Matrices/RationalMatrixTraceAndProjectors.lean) to
derive `X − Y ≈ A`. Here `≈` means entrywise equality, so the codes of
`Y` and `B` may differ. The same module proves `matAdd_cancel_right`
for cancelling a common summand and `matAdd_exchange` for regrouping
`(A + B) + (C + D)` as `(A + C) + (B + D)`.

[`ipra_mat_expr`](Matrices/RationalMatrixExpressions.lean) uses the same
quotient. For each shape, the matrix classes form an additive commutative
group. The tactic pushes transposes through products in reverse order,
distributes multiplication over sums and differences, and rewrites products
using the supplied hypotheses. Mathlib's `abel1` then collects like terms.
Equality in this quotient gives a derivation of `matEq` in the original
iPRA context. When both sides are products, the tactic also handles
equality of their codes. If `BC = cI`, then `ipra_mat_expr [h]` can prove
that `(AB)(CD)` and `(cA)D` have the same code, even if the two outer
multiplications sum over different numbers of columns.

For example, if `h` proves `BA = I`, then `ipra_mat_expr [h]` proves
`(I − AB)A = 0` by reducing the left side to `A − A(BA)` and then to
`A − A`. The matrices can be rectangular. Pass `transpose_congr_matEq h`
when the calculation needs the transpose of the hypothesis.

The order of factors matters. For square matrices, expanding
`(A + B)(A − B)` produces the cross terms `BA − AB`. The
[regression tests](../../Checks/MatrixProductTacticTests.lean) check that
the tactic can cancel them when supplied with `AB = BA` and rejects the
same step without that hypothesis.

The same tactic moves a scalar through a product of rectangular matrices.
It treats `scaleMat c A m k` as multiplication by the diagonal matrix
`scalarMat c m` on the left or `scalarMat c k` on the right. For instance,
if `h` proves `BC = cI`, then `ipra_mat_expr [h]` proves
`(AB)(CD) = c(AD)`. The tactic also distributes a scalar over a sum
and moves it through a transpose. For arithmetic on the scalars themselves,
use the [scaling laws](Matrices/RationalMatrixScalingLaws.lean),
such as `scaleMat_scaleMat` and `scaleMat_comm`.

In [`gram_retract`](Local/RationalLocalJacobiRetraction.lean), write
`R = I − UDᵀJ`. To prove `(RX)ᵀJ(RY) = XᵀJY`, the tactic uses
`XᵀJU = 0`, `UᵀJU = 0` and `UᵀJY = 0` to remove the three extra
terms. The first equality follows by symmetry of `J` from `UᵀJX = 0`.
For a product with many differences, distributing them all can be
expensive. Use `ipra_mat_mul` to keep those factors intact.

### Rewriting a product of Gaussian rational matrices

Use [`ipra_gauss_mat_mul`](Matrices/GaussianMatrixQuotient.lean) with
derivations of `same`. There is an extra condition here. Multiplication by
the identity recodes each entry, and `same` compares the actual codes.
For instance, to prove `A I = A` this way, provide a local derivation of
`canonicalCells A M N`. For a product such as `(A B) I = A B`, the tactic
can prove canonicality of both sides without assumptions on `A` or `B`.
It can also prove equality of the entire codes of two `rightMap` products
of the same output shape. A proof of `canonicalCells` for an arbitrary
matrix leaves its entries outside the rectangle unconstrained.

The [rectangular zero laws](Matrices/GaussianKroneckerOperations.lean)
`rightMap_zero_left` and `rightMap_zero_right` apply even to raw entries.
Scaling any matrix by zero gives a zero matrix, and a scalar can be moved
outside either factor of a product.

Internally the quotient compares `I A` with `I B`. This makes both unit
laws available throughout a calculation. Only the final step back to
`same A B M N` requires both endpoints to be canonical. The two tactics
share the [product rewriting code](Matrices/MatrixProductTactic.lean).
See the [regression examples](../../Checks/MatrixProductTacticTests.lean)
for applications and required hypotheses.

### Packing a rectangular family of known size

If Lean already supplies a family `v : Fin R → Fin N → PTm k`, pack each row
with [`vectorCode`](../../Foundations/FixedSequence.lean) and then pack the
rows. This produces the same length and reverse stack as `fixedSequence`.
For `i : Fin R` and `j : Fin N`, `vector_table_entry v i j` proves

```lean
Γ ⊢[PRAAx] entry (entry (vectorCode fun a => vectorCode (v a)) (num i.val)) (num j.val) ≐ v i j
```

The index types supply both bounds. For example, the
[signed table](../RationalArithmetic/StandardModel/StandardGaussianSignedTable.lean)
packs the positive and negative parts of each integer into its cell.

### Square integer matrices of fixed size

When Lean knows the size `k`, [`Core.LinearAlgebra`](../../Core/LinearAlgebra.lean)
offers `LeanProofs.IPRA.Mat k n := Fin k → Fin k → ZT n`. Each entry is an
integer term. `Mat.eqFm` forms a conjunction of `k²` entry equalities.
`Mat.derive` turns an equality of the corresponding Mathlib matrices over
the ring `Groth (Q Γ)` into an iPRA derivation of that conjunction.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Cofactors/` | 14 | Minor determinants, clearing, bounds, and cofactor annihilator vectors. |
| `Determinants/` | 152 | [Bound a diagonal determinant from bounds on its entries](Determinants/SpecialMatrices/RationalDiagonalBounds.lean). [Compute a diagonal determinant and its prime valuations](Determinants/SpecialMatrices/RationalDiagonalDeterminant.lean). [Add signed logarithm bounds for diagonal entries](Determinants/SpecialMatrices/RationalDiagonalLogBound.lean). [Prove local integrality of a Gaussian determinant from its entries](Determinants/GaussianDeterminantPrimeIntegral.lean). Laplace/last-row expansions, special matrices, and determinant sign transport. |
| `DifferenceTensor/` | 44 | Signed tensor differences on finite grids, line sums, entry bounds, Gaussian denominator clearing and full column rank. |
| `Fillings/` | 261 | [Check column selections below their respective heights](Fillings/BoundedValidity.lean). [A repeated row label in one column](Fillings/SelectedFillingRepetition.lean) makes the whole filling product zero at every scalar substitution. Selected minors, their polynomial expansions and the Cauchy–Binet formula for products with varying column heights. |
| `Gram/` | 1,944 | [Read squared magnitudes at a given denominator](Gram/Frobenius/GaussianSquareReading.lean). [Bound the Frobenius norm from entrywise estimates](Gram/Frobenius/GaussianFrobeniusBound.lean). Gram determinants, Hadamard bounds, pivot schedules, weighted covolumes, universal rational inverse `H⁻¹ = L⁻¹ D⁻¹ (L⁻¹)ᵀ`, root-free weighted & metric Cauchy–Schwarz, dual-coordinate short-vector box bounds (`RationalPositiveDefiniteInverse`), and general logarithmic Gram determinant bounds (`RationalGramLogBound`), and exact Gram-factor column & witness transformation with literal determinant-code preservation and `stackFee` invariance (`RationalGramTransformFee`). |
| `Local/` | 1,584 | [Derive integrality from weighted columns](Local/RationalKernelIntegral.lean). [Test prime divisibility and integrality on a bounded matrix](Local/RationalPrimeMatrixTests.lean). [Transfer the valuation through paired Euler factors](Local/RationalEulerEstimate.lean). [Compute the valuation of an ordered product](Local/RationalLatticeGaugeList.lean). [Compare the gauges of an integral matrix and its powers after subtracting the identity](Local/RationalLatticePowerDistance.lean). `p`-local valuation order, rectangular matrix algebra, Smith normal form, clearing, lattices, optimal carry, block-triangular determinants, local defect / quotient stacks, exceptional-prime exact inclusion, layer counting, sandwich integrality, focused lifting defect, lattice intersections, multilevel colength drops, Cholesky metric-transform invariance, row-menu/Cholesky/multilevel Gram determinant bridges (`RationalLocalGramBridge`), finite-precision ℤ_(p)/p^e module-lattice calculus, kernel/image lattices, exact length additivity, tilting target lattices (`RationalLocalModuleLength`), `p`-local characteristic-matrix bad-residue / eigenvalue counting (`RationalLocalEigenvalueCount`), constructive local tilting descent (`RationalLocalTiltingDescent`), constructive `p`-local congruence, intersections, orthogonal duality, and torsion-relation length bounds (`RationalLocalDuality`), sharp maximal minors, relation-matrix extraction, and block Fitting bounds (`RationalLocalSharpMinors`), block Jacobi complementary minors, hyperbolic border stabilization, constructive primitive saturation, unimodular extension, and orthogonal unimodular bases (`RationalLocalJacobi`), complementary-lattice Jacobi discriminants & isotropic retraction stabilization (`RationalLocalJacobiRetraction`), and multi-prime filtered row-menu enlargement, unsupported denominator-prime tariff accounting, and weighted schedule recomputation (`RationalTwoPrimeRowTrial`), and prime-independent signed adjugates, `G`-metric / `∗`-Hermitian / rank-one projector denominator-clearing tests, exhibited-precision nonvanishing, auxiliary `3 v U` threshold budget, and decidable bounded-menu regular-twist selection (`RationalProjectorDenominatorTest`). |
| `Matrices/` | 1,682 | [Build a rational diagonal matrix from a sequence](Matrices/RationalDiagonalMatrix.lean). [Invert cyclic matrices](Matrices/RationalCyclicInverse.lean). [Choose whole columns by a list of indices](Matrices/ColumnDictionary.lean). [Use a rectangular identity to witness full column rank](Matrices/GaussianRectangularIdentity.lean). [Transport null vectors and detect a nonzero column](Matrices/GaussianKernelTransport.lean). [Sum a fixed block for each matrix term](Matrices/RationalMatrixSumBlocks.lean) and [expand matrix powers in a common window](Matrices/RationalBinomialWindow.lean). [Reduce cyclic matrix powers](Matrices/RationalCyclicPowerReduction.lean). Gaussian rational matrix finite sums, dot products, matrix norms, [entrywise prime-power divisibility](Matrices/GaussianPrimeDivisibility.lean), matrix subtraction, rational trace & rectangular cyclicity, `G`-metric orthogonal projectors, [rectangular metric adjoints, Pythagoras for Gram matrices, Hilbert–Schmidt nonnegativity, and trace positivity for self-adjoint squares](Matrices/RationalMatrixTraceAndProjectors.lean), [Hilbert–Schmidt contraction and trace Cauchy–Schwarz](Matrices/RationalMetricTraceInequalities.lean), compression/quadratic projector majorant, matrix orbit step gain, and root-free `199/200` greedy rank step (`RationalMetricTraceInequalities`), Kronecker products, stride/commutation permutation, determinant power-product law, inverse/trace/projector/Hilbert–Schmidt multiplicativity, and `p`-local unimodularity (`RationalKroneckerProduct`), finite matrix/scalar products & `p`-adic valuation sums, `LiftTriangle` exchange law, determinant & valuation balance for lift chains, good-subspace restriction & weighted chain monotonicity, and Kronecker-product triangle tensor closure (`RationalLiftChainExchange`), elementary/swap/sign-flip determinant laws, block Schur complement determinant factorization, and `h × h` block-matrix algebra & multiplication (`RationalBlockSchur`), finite-dimensional rational/commutative/`∗`-algebra regular representation `L(x)`, basis trace Gram `T`, block trace form `H₀(G) = (I_v ⊗ T) G`, block `∗`-adjoints, pullbacks, and weighted trace-metric determinants/inverses (`RationalStarAlgebraTraceForm`), rational field dichotomy `isRatField`, bounded pivot scan `firstBlockPivot`, block-algebra matrices `isBlockAlgMat`, block `∗`-Hermitian pullbacks & `K`-linear projectors, iterated block Schur determinant `blockAlgDet`, master norm-determinant identity `det_Q(A) = N_{K/Q}(det_K A)` (`determinant_eq_algNorm_blockAlgDet`, `val_determinant_eq_val_algNorm`), and trace-form / Kronecker / `∗`-adjoint corollaries (`RationalBlockAlgebraDeterminant`), block `∗`-Hermitian adjoints & `K`-linear trace-form orthogonal projectors (`blockHermAdjoint`, `orthProjector_traceForm_blockAlgMat`), `2D - D²` quadratic envelopes & rank lower bounds (`quadEnvelope_trace_le_projector`, `traceForm_quadEnvelope_rank_lower_bound`), norm-level lift-chain & good-subspace exchange laws (`determinant_blockAlg_lift_chain_exchange`, `determinant_blockAlg_good_subspace_lift_chain_exchange`), and `K`-norm Gram & lattice valuation floors (`val_algNorm_two_sided_floor`, `val_algNorm_traceForm_ge_two_rowLatticeVal`, `RationalBlockAlgebraLiftExchange`), strict SPD quadratic forms (`quadForm_zero_iff_vecZero`), universal `2 × 2` bordered block-Schur positive-pivot equivalence (`positivePivots_bordered`), `G`-orthogonal projector uniqueness & subspace algebra (`orthProjector_eq_of_mutual_absorb`, `orthProjector_sum_orthogonal`), primitive-recursive column-block absorption `absorbCols` & exact kernel-complement projector `kernelCompProj` with greedy energy contraction (`absorbCols_kernel_complement`, `absorbCols_residual_energy_le`), full-rank auxiliary basis completion `completeBasis` with two-cohort Gram-log determinant bound (`completeBasis_gram_log_under`, `RationalOrthogonalBasis`), finite matrix sums/averages (`matSum`, `matAvg`), primitive-recursive greedy block absorption `greedyBlocks` with invariant, rank-sequence, and short-column bounds, orbit greedy rank selection (`orbit_greedy_selection_of_dom`, `orbit_greedy_selection_quad_envelope`), root-free `199/200` near-isometric translate greedy selection (`greedy_199_200_step_gain`, `greedy_199_200_subspace_selection`) with `completeBasis_gram_log_under` Gram-log determinant bridges (`RationalGreedySubspaceSelection`), rational positive-definite equivalence `posDef H m ↔ positivePivots H m`, quadratic/bilinear Schur splitting (`quadForm_schur_split`), and `positivePivots` closure (`scaleMat`, `matAdd_psd`, `matAdd`, `add_metricGram`, `blockDiagMat`, `principal_subMat`, `ratInv`, `metricGram_of_inj`, `matKron`, `blockMetric`, `weightedTraceMetric`, `RationalPositiveDefiniteEquivalence`), Sylvester's leading-principal-minor criterion (`sylvester_iff`, `sylvester_posDef_iff`), rational Loewner partial order calculus (`loewnerLe_blockSchur`, `loewnerLe_determinant_le`, `determinant_le_of_add_psd`, `loewnerLe_ratInv`), Fischer's inequality (`fischer_inequality`), uniform `h × h` block Hadamard (`block_hadamard_inequality`), and sharp trace-form / Hermitian block Hadamard (`traceForm_block_hadamard`, `hermitian_block_hadamard`, `RationalLoewnerAndFischer`), rational spectral/trace bounds: PSD product trace positivity (`trace_mul_posSemiDef_nonneg`), Loewner trace domination (`posSemiDef_le_trace_id`), swap-conjugation & exact last inverse diagonal `(A⁻¹)_{m,m} = det(A_{1..m})/det(A)` (`ratInv_last_diag_eq_det_div`), scalar Hadamard (`hadamard_det_le_diag_prod`, `det_le_trace_pow`), Rayleigh trace/determinant sandwich (`rayleigh_sandwich_det_trace`), change-of-basis Frobenius bounds (`changeOfBasis_frobenius_le_det_trace`), and the trace–determinant bounds from [rational AM–GM](../Inequalities/Weighted/RationalAMGM.lean) (`det_le_trace_amgm`, `ratInv_diag_le_trace_amgm_div_det`, `RationalSpectralAndTraceBounds`), and Hadamard product algebra (`matHadamard`), Schur Product Theorem (`posSemiDef_matHadamard`, `positivePivots_matHadamard`, `loewnerLe_matHadamard`), Oppenheim's determinant inequalities (`oppenheim_det_ge_det_diagProd`, `oppenheim_det_ge_diagProd_det`, `oppenheim_det_ge_det_mul_det`), Kronecker PSD & Loewner monotonicity (`posSemiDef_matKron`, `loewnerLe_matKron`), and trace-form spectral corollaries (`traceForm_det_le_trace_amgm`, `traceForm_rayleigh_lower_det_trace`, `traceForm_ratInv_trace_le_det_trace`, `traceForm_changeOfBasis_entry_sq_le_det_trace`, `weightedTraceMetric_rayleigh_lower_det_trace`, `RationalSchurProductAndOppenheim`). |
| `StandardModel/` | 4 | Standard-model matrix/determinant helper evaluations. |

The [Hermitian Newton step](Matrices/GaussianHermitianNewton.lean) and
[Hensel lift](Matrices/GaussianHermitianHenselLift.lean) work with Gaussian
rational matrices of variable size. Use [`ipra_matrix_entry hi hj`](Matrices/GaussianMatrixEntryTactic.lean)
to reduce addition, subtraction and scaling at a bounded entry to a scalar equality.

The [determinant valuation rules](Local/RationalDeterminantValuation.lean)
transport valuations across matrix equality and split a product given
either nonzero factors or a nonzero product.

The [iterated Hermitian lift](Matrices/GaussianHermitianLift.lean)
and [Hensel convergence proof](Matrices/GaussianHermitianHenselConvergence.lean)
use the [same encoding and projections](Matrices/GaussianHermitianState.lean)
for the matrix, error and scale at each step.

The [Gram block formula](Matrices/RationalGramPrefix.lean)
`metric_gram_block_code` computes the block of `Vᵀ G V` for two groups
of columns `X` and `Y` as `Xᵀ G Y`. The groups may overlap. Replacing
the entries of `X` or `Y` by equivalent fractions leaves the generated
code unchanged. An initial segment of the columns preserves positive pivots.
[Independent column selection](Matrices/RationalIndependentColumns.lean)
retains length caps and integrality under a linear map.
[Two moments](Matrices/RationalSelectedTrace.lean) or a
[Gram error bound](Matrices/RationalSelectedGramError.lean) can certify
a lower bound for the number of independent columns selected.

[Tensor differences](DifferenceTensor/SpreadRamifiedTensor.lean) map each grid of side z to one of side z+1.
The [unit columns](DifferenceTensor/SpreadRamifiedShort.lean) have entries of absolute value at most one.
[Full rank](DifferenceTensor/SpreadTensorRank.lean) follows by clearing denominators and bounding the input energy.
[The rational matrix](DifferenceTensor/RationalDifferenceMatrix.lean) is integral at every prime.
[Rectangular left inversion](Matrices/RationalLeftInverse.lean) gives positive Gram pivots from the embedded rank.
[The summed variation](DifferenceTensor/DifferenceVariation.lean) increases by at most a factor of two per axis.
[The tensor bound](DifferenceTensor/DifferenceMass.lean) and the [signed norm identity](Matrices/RationalSignedEnergy.lean)
give a [squared length cap](DifferenceTensor/RationalDifferenceCap.lean) of 2^f for f axes.
[Column transport](Matrices/RationalColumnTransport.lean) and [clearing products](Local/RationalClearingProduct.lean)
bound both costs on the same [projected grid](DifferenceTensor/ProjectedDifference.lean).
[Congruence restriction](Local/RationalClearingRestriction.lean) gives global divisibility by local clearing.
[Rank restriction](Matrices/RationalRankRestriction.lean) and
[the zero case](Matrices/RationalRankZero.lean) bound the
[equalizer codimension](Matrices/RationalEqualizerRank.lean) and its
[labels](Matrices/RationalEqualizerLabels.lean).
[Independent bounds for cross Gram determinants](Gram/CrossGramBounds.lean)
and opposite index bounds give a [paired discriminant gain](Gram/PairedDiscriminants.lean).
A [nonzero integer determinant](Determinants/RationalIntegerDeterminantSquare.lean)
retains a [lower bound after scaling](Determinants/RationalScaledIntegerDeterminant.lean) and
[Gaussian embedding](Determinants/RationalEmbeddedDeterminantNorm.lean).
[Determinant order](Gram/RationalDeterminantOrder.lean) applies to
[Gram additions](Gram/RationalMetricGramOrder.lean), including the
[Recover rank from a Gram determinant](Gram/GaussianGramRank.lean), [bound the inverse](Gram/GaussianGramInverseBounds.lean) and [choose a unit minor](Gram/GaussianGramUnitMinor.lean).
[Reuse a right inverse under an entrywise error](Gram/GaussianGramReferenceInverse.lean) and [bound the Gram determinant of a nearby rectangle](Gram/GaussianGramSampleFloor.lean).
[Get a Gram determinant floor from a bounded rectangular dual](Gram/CrossGramLower.lean) using Cauchy–Schwarz on the cross determinant.
[Transfer the dual to a nearby sample](Gram/CrossGramDualTransfer.lean) with an explicit error budget.
[Compute the reciprocal bound from full column rank](Gram/GaussianGramDenominator.lean).
[Prove full column rank for every greedy basis](Matrices/RationalGreedyFullRank.lean).
[Complete a rectangular basis with unit columns in fresh rows](Matrices/RationalPaddedBasis.lean).
[Read the embedded zeros and unit columns](Matrices/RationalPaddedCells.lean).
[Bound compression using the Schur complement](Matrices/RationalSchurEuclidean.lean).
[Bound the selected determinant from the original column lengths](Gram/RationalGreedyGram.lean).
[Use the measurement metric directly](Gram/RationalMeasuredGramBound.lean).
[Read a measured matrix directly with the identity](Matrices/RationalIdentityReadout.lean).
[Transport column bounds under a scaled isometry](Matrices/RationalScaledCandidates.lean).
[Recover the Gram matrix of generated columns](Matrices/RationalGeneratedGram.lean).
[Bound the Gram valuation from below with a left inverse](Matrices/RationalReaderGramFloor.lean).
[Compute a lower bound for the absolute measured volume](Matrices/RationalMeasuredCap.lean).
[Transport a Gram test through a filling](Gram/GaussianFillingGramTransport.lean), [bound a projection](Gram/GaussianProjectionNorm.lean), [control weighted sums](Gram/GaussianWeightedWeyl.lean) and [extend independent rows](Gram/RowGramCompletion.lean).
[Maximize the auxiliary squared column norms](Gram/RowGramAuxiliaryMaximum.lean).
[Compute the exact unit bound for a padded basis](Gram/RationalPaddedNorm.lean).
[Recover its selected Gram determinant](Gram/RationalPaddedGram.lean) in the original rational coordinates.
[Compute the unit multiplier for binary matrices](Local/RationalBinaryScale.lean).
[Bound the Gram determinant from below with a selected square block](Gram/GaussianGramSelectedRows.lean).
[Use individual column masses in Hadamard’s inequality](Gram/RationalColumnMass.lean) and [transfer a column through a common map](Gram/GaussianColumnTransfer.lean).
[Compute the least common mass bound for a nonempty list of columns](Gram/RationalColumnMassMaximum.lean).
[Transfer the mass bound through selection](Gram/RationalGreedyMass.lean) and [check all translates using a single metric box](Gram/RationalOrbitMass.lean).
[Replace the family of box inequalities by the product of two maxima](Gram/RationalDualPeak.lean).
[parallelogram identity](Gram/RationalGramDifference.lean).
[Rectangular pairings](Gram/RationalMetricPairing.lean) admit a
[weighted representation](Gram/RationalWeightedPairing.lean) with
[equal cells](Gram/RationalPairingCells.lean), giving
[determinant Cauchy–Schwarz](Gram/RationalPairingDeterminant.lean).
[Scaled determinant order](Gram/RationalScaledGramOrder.lean)
bounds the [Gram determinant of a difference](Gram/RationalGramDifferenceBound.lean).
[Nonsingular pairings](Gram/RationalPairingPivots.lean) give positive pivots.
The [two determinant bounds](Gram/RationalPairingBounds.lean) give the
[complementary gain](Gram/RationalComplementaryGain.lean). The
[common case](Gram/RationalCommonGain.lean) uses no matrix pairing.
[Isometric pairings](Gram/RationalIsometricPairing.lean) give
[explicit transport](Gram/RationalIsometricTransport.lean) for square maps.
[Equalizer programs](Matrices/RationalEqualizerPrograms.lean) compute the labels in
[pair tables](Matrices/RationalPairPrograms.lean). The
[gain](Matrices/RationalPairRates.lean) and
[size](Matrices/RationalPairProgramSize.lean) tests use the same rates.
[Equalizer orthogonality](Gram/RationalPairingImage.lean) gives a
[retraction](Gram/RationalPairingKernel.lean) and hence
[a left inverse](Gram/RationalPairingRetraction.lean) for the
[complementary pairing](Gram/RationalPairingNondegenerate.lean).
[Complement data](Gram/RationalIsometryComplements.lean) use this to prove nonsingularity of the integral quotient.
The [column selector](Matrices/RationalSelectionMap.lean) and
[metric left inverse](Matrices/RationalMetricLeftInverse.lean) compute a
[rank factorization](Matrices/RationalSelectedFactorization.lean).
An [inner inverse](Matrices/RationalInnerInverse.lean) computes both unknowns in [M = BW + KT](Matrices/RationalMatrixDecomposition.lean) exactly when M carries the kernel of T into the image of B.

To [solve AD = W and DB = Y for the same D](Matrices/RationalJointSolution.lean), check that
the columns of W lie in the image of A, the rows of Y lie in
the row space of B and WB = AY.

To [solve CW = H with DW = 0](Matrices/RationalConstrainedImage.lean), let P project onto the
kernel of D. Solve CPZ = H and put W = PZ.

Let B = CP and let B⁻ be its computed inner inverse. Then
[the residual H − CW equals (I − BB⁻)H](Matrices/RationalConstrainedResidual.lean). It vanishes
exactly when H lies in the image of B.

For T ≥ 1, [bound the absolute residual entries by 1/T](Matrices/RationalResidualDistance.lean)
to compare the target and computed values at precision T.

With this choice of B⁻, [the residual is orthogonal to the image of B](Matrices/RationalImageResidualEnergy.lean).
Its squared norm is at most that of H.

The computed W therefore [solves the constrained least squares problem](Matrices/RationalConstrainedLeastSquares.lean).
It minimizes the squared norm of H − CW subject to DW = 0.

For a rational column A, [the sum of the squared entries](Matrices/RationalColumnEnergy.lean)
is its squared Hilbert–Schmidt norm with identity metrics.
This sum bounds every Aᵢ².

Thus for T ≥ 1, [a squared norm bound of 1/T²](Matrices/RationalColumnSquareBound.lean)
gives an absolute bound of 1/T on every entry.

To [get this bound for the computed residual](Matrices/RationalConstrainedAccuracy.lean), exhibit
any column Z with DZ = 0 and ‖H − CZ‖² ≤ 1/T².

Let P = I − R⁻R. To [test the rows of Hᵀ against the kernel of R](Matrices/RationalKernelTest.lean),
take W = PPᵀH. Then RW = 0, and tr(HᵀW) = 0 suffices
for row membership because the trace equals ‖PᵀH‖².

For H = X − Y, [compare WᵀX with WᵀY](Matrices/RationalKernelTestComparison.lean) using this one W.
Equality puts the rows of Hᵀ in the row space of R.

[Prescribed identity blocks](Matrices/RationalTailSystem.lean) reduce to one image test. [Two shared tails and a final block](Matrices/RationalSharedTailSystems.lean) use three such tests.
[Kernel coordinates](Matrices/RationalKernelGraph.lean) give an invertible final block, allowing [tail reversal](Matrices/RationalReverseTail.lean) by a change of basis.
Agreement on a kernel yields a [linear correction](Matrices/RationalKernelAgreement.lean) for maps and a [symmetric correction](Gram/RationalGramKernelCorrection.lean) for forms by [averaging the two multipliers](Gram/RationalSymmetricCorrection.lean).
[Full image](Matrices/RationalFullImage.lean) implies
[spanning modulo agreement](Gram/RationalSpanningModulo.lean) for
[other independent families](Matrices/RationalEqualizerComplement.lean),
giving the [gain at the computed corank](Gram/RationalEqualizerGain.lean).
A [finite prime test](Local/RationalIntegralPrimes.lean) verifies
the [global quotient](Local/RationalLocalQuotient.lean) from
[integral pairings](Local/RationalIntegralPairing.lean) in
[prime-dependent coordinates](Local/RationalLocalPairing.lean).
The [common reduction](Gram/RationalLevelDifference.lean) and
[changes of columns](Gram/RationalPairingRestriction.lean) give
[local lifts](Local/RationalLevelLifts.lean) from a
[generator identity](Gram/RationalPairingGenerators.lean) invariant under
[common-space additions](Gram/RationalPairingShear.lean).
[Orthogonal blocks](Gram/RationalOrthogonalSplit.lean) multiply Gram determinants.
[Column shears](Gram/RationalGramShear.lean) preserve them.
[Block multiplication](Gram/RationalColumnShear.lean) reconstructs the columns from
[orthogonal residuals](Gram/RationalResidualBlock.lean).
[Restricted left inverses](Gram/RationalBlockLeftInverse.lean) justify the
[successive Gram factors](Gram/RationalGramFactors.lean), giving
[discriminant bounds](Gram/RationalDiscriminantBounds.lean) compatible with
[projection along the equalizer](Gram/RationalResidualEqualizer.lean).
A [cut into three blocks](Gram/RationalDiscriminantCut.lean) on each side gives
[the pair gain](Gram/RationalCutGain.lean).
The [rank and nullity](Matrices/RationalSquareInverse.lean) make the supplied inverse two-sided.
The [last block spans the image](Matrices/RationalTailSpan.lean) and has a
[computed left inverse](Matrices/RationalImageRetraction.lean) there.
[Lattice estimates](Gram/RationalLatticeCut.lean) combine
[common indices](Gram/RationalCommonIndex.lean),
[residual pairings](Gram/RationalResidualPairing.lean),
[minor bounds](Gram/RationalMinorBound.lean) and
[the cost of restricting the level](Gram/RationalLevelIndex.lean).
[Jacobi's complementary identity](Gram/RationalJacobiIdentity.lean) uses
[the coordinate change](Gram/RationalJacobiCoordinates.lean) and
[the pairing factor](Gram/RationalJacobiProduct.lean).
[Clearing the border](Gram/RationalJacobiIndex.lean) gives a discriminant estimate.
[Block pairings](Gram/RationalBorderPairing.lean) for
[the extended metric](Gram/RationalBorderMetric.lean) give the
[border index](Gram/RationalBorderIndex.lean) and
[bordered Gram matrix](Gram/RationalBorderGram.lean).
[The correction](Gram/RationalBorderResidual.lean) is a
[column shear](Gram/RationalBorderShift.lean) with a
[computed inverse](Gram/RationalShearInverse.lean). This preserves
[the ambient determinant](Gram/RationalBorderAmbient.lean) of a
[unimodular basis](Gram/RationalUnimodularGram.lean).
[Corrected orthogonality](Gram/RationalBorderComplement.lean) and Jacobi's
identity yield [the bordered discriminant bound](Gram/RationalBorderBound.lean).
[Orthogonal coordinates](Gram/RationalOrthogonalDeterminant.lean) in
[opposite orders](Gram/RationalPairedBlocks.lean) square the
[isotropic minor](Gram/RationalIsotropicMinor.lean).
For a [scalar border](Gram/RationalBorderScale.lean) this gives
[the initial bound](Gram/RationalIsotropicBorder.lean).
[Two test families](Gram/RationalTestFamilyBound.lean) control the exceptional columns.
[Partition identities](Matrices/RationalBlockPartitions.lean) and
[integral blocks](Local/RationalIntegralBlocks.lean) turn
[congruence rows](Local/RationalCongruenceRows.lean) into a
[kernel determinant product](Local/RationalKernelProduct.lean).
Its [integer factors](Local/RationalIntegerDivisor.lean) give the
[level restriction bound](Local/RationalKernelIndex.lean).
[Signed Bézout coefficients](../../Foundations/SignedBezout.lean) give a
[two-column reduction](Local/RationalBezoutStep.lean) with an
[integral inverse](Local/RationalIntegralInverse.lean).
[Block extension](Local/RationalRowBlocks.lean) leaves both outer blocks fixed.
The [trailing columns](Local/RationalKernelTail.lean) of a completed reduction
give a kernel inclusion with an integral left inverse.
[Row reduction](Local/RationalRowReduction.lean) iterates this operation.
[One congruence](Local/RationalSingleRestriction.lean) yields explicit
kernel coordinates. [Composition](Local/RationalCombineRestriction.lean)
keeps an integral retraction as each new test is imposed.
[Simultaneous reduction](Local/RationalLevelReduction.lean) solves all the rows.
The [basis theorem](Local/RationalKernelBasis.lean) gives integral coordinates
for every solution. Its [index bound](Local/RationalLevelBasis.lean) controls
the [level discriminant](Gram/RationalLevelLattice.lean) by containment.
[Project the basis columns](Local/RationalCyclicColumns.lean) and [extract a cyclic generator](Local/RationalCyclicLift.lean) for one row. [Signed division](Local/RationalScalarDigit.lean) and a [scaled inverse](Local/RationalIntegralAdjugateAux.lean) give a [remainder step](Local/RationalCosetRemainder.lean) at the [determinant radix](Local/RationalCosetVolume.lean). [Cancel equal digits](Local/RationalCosetDifference.lean) and [iterate over rows](Local/RationalCosetIteration.lean).
[Choose the sign](Local/RationalCofactorScale.lean) and [prove integrality of the scaled inverse](Local/RationalIntegralAdjugate.lean) prime by prime. [Track a pair of states](Local/RationalCosetInvariant.lean), [append digits](Local/RationalCosetAppend.lean) and [compute congruence labels](Local/RationalCosetCode.lean). [Identify the adjugate kernel](Local/RationalCosetBasis.lean) to obtain [determinant-bounded labels](Local/RationalLatticeLabel.lean) for every nonsingular integral matrix.
[Label a list of columns](Local/RationalLatticeColumns.lean) and [read back its differences](Local/RationalLatticeAgreement.lean) in one basis. [Use three lattices](Gram/RationalFrameLattices.lean) in the [frame separation tests](Gram/RationalFrameLatticeTests.lean).
[Retract the integral kernel basis](Local/RationalKernelRetraction.lean) and [compute the scalar action](Local/RationalKernelCoordinatesAction.lean). Its [determinant](Local/RationalKernelScalarVolume.lean) gives the [exact index](Local/RationalKernelScalarIndex.lean). [Lift a difference](Local/RationalKernelScalarLift.lean) after a [label collision on an affine fiber](Local/RationalKernelScalarLabel.lean).
[Build the complement list](Local/RationalKernelFamily.lean), [bound all its labels](Local/RationalKernelFamilyBound.lean) and [recover ambient multiples](Local/RationalKernelFamilyRead.lean). Use [the scalar and corank tests](Local/RationalKernelFamilyTests.lean) and [pointwise differences](Local/RationalKernelFamilyDifferences.lean) in frame separation.
[Lift Gram residues](Gram/RationalGramResidueLift.lean) to vectors with prescribed pairings. [Form the lists](Gram/RationalGramResidueFamily.lean), [remove the trace discriminant](Gram/RationalGramResidueBound.lean) from the index bound and [recover each representative](Gram/RationalGramResidueColumns.lean).
[Pack lists of columns](Matrices/RationalColumnList.lean) and [assemble their equations](Matrices/RationalColumnListImage.lean). [The Gram correction](Gram/RationalGramCorrection.lean) gives an [explicit shift](Gram/RationalLiftAlignment.lean) that [aligns two fibers](Gram/RationalGramFiberAlignment.lean).
[Recover the exact archimedean and local entries for a lift](Matrices/RationalLiftPrices.lean).
[Compute a calibrated step determinant independently of the starting form](Matrices/RationalCalibratedDeterminants.lean).
[Compare calibrated volumes as a product of rational quotients](Matrices/RationalCalibratedRatio.lean).
[Compute the determinant along scalar chain sections](Matrices/RationalScalarChainSections.lean).
[Realize rational multipliers on an identity line](Matrices/RationalScalarLiftPrice.lean).
[Transfer bounds to the scalar lift](Matrices/RationalScalarLiftFactors.lean).
Normalization preserves the signed logarithmic bound on each factor
and integrality at the same primes.
[Take the product of scalar lifts](Matrices/RationalScalarLiftProduct.lean).
Lifting every entry on a line preserves the finite product code
for any rational list.
The [split metric](Gram/RationalSplitColumnMetric.lean) has an explicit [Gram formula](Gram/RationalSplitColumnGram.lean). Use [additive cancellation](Gram/RationalSplitColumnBalance.lean) and [expand the middle square](Gram/RationalSplitColumnSquare.lean) to prove [form invariance](Gram/RationalSplitColumnIsometry.lean). The [determinant-one shear](Gram/RationalSplitColumnShear.lean) acts on [three row blocks](Gram/RationalSplitColumnAction.lean) and [preserves the metric](Gram/RationalSplitColumnUnitary.lean).
Compute [the congruence level](Gram/RationalSplitColumnLevel.lean) using the [symmetric decomposition](Gram/RationalEichlerSymmetry.lean), [scaled parameters](Gram/RationalEichlerParameters.lean) and [integral coefficients](Gram/RationalEichlerIntegral.lean). A [trace-one endomorphism](Gram/RationalEichlerTrace.lean) gives [integral Eichler transformations](Gram/RationalEichlerMap.lean).
[Act on split frames](Gram/RationalEichlerAction.lean), [preserve frame products](Gram/RationalEichlerProducts.lean) and [move a lift into a common fiber](Gram/RationalEichlerFrame.lean). Use the [adjoint of a regular scalar](Gram/RationalEichlerScalar.lean) to [split a trace form](Gram/RationalEichlerHalf.lean).
[Extend columns by scalar coordinates](Gram/RationalEichlerExtension.lean). The [factorization of the correction](Gram/RationalGramCorrectionSpan.lean) and [transport of the lift](Gram/RationalEichlerTransport.lean) give a [frame stabilizer](Gram/RationalEichlerStabilizer.lean) for [trace metrics](Gram/RationalEichlerTraceFrame.lean).
[Evaluate tensor coordinates](Gram/RationalBasisEvaluator.lean) in an integral algebra basis. [Select individual basis columns](Gram/RationalBasisEvaluatorColumn.lean) and [recover the whole matrix](Gram/RationalBasisEvaluatorSelect.lean) to [commute with block-linear maps](Gram/RationalBasisEvaluatorAction.lean). [Apply this to a lift](Gram/RationalBasisEvaluatorLift.lean) in arbitrary lattice coordinates.
[Read the first three colors](Gram/RationalFramePrefix.lean) and [choose a common retained frame](Gram/RationalFrameAnchor.lean) in each class.
The [frame coordinate programs](Gram/RationalFrameMotion.lean) compute the [level transformation and the moved frame](Gram/RationalFrameMotionAction.lean) for each selected target.
[Read the kernel equation](Local/RationalKernelFiberZero.lean) and [pack the integral multipliers](Local/RationalKernelFiberMatrix.lean). [Project differences](Matrices/RationalProjectedDifference.lean) in the [complement coordinates](Gram/RationalFrameDifference.lean) to [prove scalar divisibility](Gram/RationalFrameDivisibility.lean).
[Short differences](Gram/RationalShortDifference.lean) force [individual quotient columns](Gram/RationalShortColumnTransport.lean) to vanish. [Describe the tail](Gram/RationalPaddedSupport.lean), [truncate a product](Gram/RationalPaddedColumn.lean), and [prove the support bound](Gram/RationalPaddedShort.lean) after [right inversion](Gram/RationalPaddedInverse.lean) to [remove padding](Gram/RationalPaddedTruncation.lean).
[Inject a vector](Gram/RationalBasisEvaluatorVector.lean), [read partial columns](Gram/RationalBasisEvaluatorRead.lean) and use [linearity](Gram/RationalBasisEvaluatorLinear.lean) for [evaluation on arbitrary vectors](Gram/RationalBasisEvaluatorGeneral.lean). [Regular scalars](Gram/RationalBasisEvaluatorScalar.lean) act on the [unit extension](Gram/RationalBasisEvaluatorUnit.lean) from the [right](Gram/RationalBasisEvaluatorTransport.lean) and [left](Gram/RationalBasisEvaluatorLeft.lean). The [integral difference](Gram/RationalBasisEvaluatorAdditive.lean) can then be [restricted to the unit](Gram/RationalPaddedRight.lean). [Factor a repeated block](Gram/RationalPaddedProduct.lean) to obtain [the extended product](Gram/RationalPaddedFactor.lean) and [reduce it to the original columns](Gram/RationalPaddedReduction.lean).
[Project a correction](Gram/RationalFrameProjection.lean) and [embed it orthogonally](Gram/RationalFrameEmbedding.lean) to [align the projected middle blocks](Gram/RationalFrameSecondAction.lean). Given [padding data](Gram/RationalFramePadding.lean), [recover the lower-block multiplier](Gram/RationalFrameRemainder.lean) and [apply the second frame move](Gram/RationalFrameRealignment.lean).
[Transport the shortness bound](Gram/RationalFrameShortTransport.lean) from each row to the common coordinates before comparing a pair.
[Construct an alternating correction](Matrices/RationalSkewSolution.lean), [pull back the mixed product](Matrices/RationalSkewSandwich.lean) and check [integrality](Matrices/RationalSkewIntegral.lean), [skew symmetry](Matrices/RationalSkewCorrection.lean) and [cancellation](Matrices/RationalSkewProduct.lean) to [solve a rectangular system](Matrices/RationalSkewSystem.lean).
[Cancel a pullback](Matrices/RationalSkewPullback.lean) and [a positive scale](Matrices/RationalSkewScale.lean) to [recover skew symmetry](Matrices/RationalSkewTransfer.lean) from [equal forms](Gram/RationalCentralGram.lean). A [central shear](Gram/RationalCentralShear.lean) [preserves the form](Gram/RationalCentralIsometry.lean), [changes only the top block](Gram/RationalCentralAction.lean) and [fixes the reference at the prescribed level](Gram/RationalCentralLevel.lean). [Compute its action](Gram/RationalCentralTransport.lean) to [match split frames](Gram/RationalCentralSolution.lean).
[Transfer the kernel relation](Matrices/RationalSkewKernel.lean) along a [projected inverse](Matrices/RationalSkewProjection.lean). [Cancel both weights](Matrices/RationalSkewCancel.lean) and [commute multiplication](Matrices/RationalSkewRight.lean) to [recover the quotient equation](Matrices/RationalSkewRecovery.lean). [Shared columns](Gram/RationalCentralTail.lean) give the [truncated product](Gram/RationalCentralDifference.lean). [Treat either rank case](Gram/RationalCentralAlternatives.lean) to [construct the central move](Gram/RationalCentralPair.lean).
[Represent integral columns](Gram/RationalRegularIntegral.lean) and [assemble a grid](Gram/RationalGridBlocks.lean) of [integral blocks](Gram/RationalGridBlocksIntegral.lean). [Read the repeated weight](Gram/RationalGridWeight.lean) in [dual coordinates](Gram/RationalGridRepresentation.lean), [pack residue witnesses](Gram/RationalGridWitness.lean), [read the blocks](Gram/RationalGridWitnessRead.lean) and prove the [local](Gram/RationalGridWitnessMatrix.lean) and [full matrix equations](Gram/RationalGridWitnessProduct.lean).
[Return to the original columns](Gram/RationalCentralRestriction.lean) after checking [commutation](Gram/RationalCentralAlgebra.lean) and [nonsingularity](Gram/RationalCentralScalars.lean). The [fourth label](Gram/RationalFrameSecondPrefix.lean) selects a [second representative](Gram/RationalFrameSecondAnchor.lean). The [closing tests](Gram/RationalFrameCentralData.lean) and the final residue give a [central transformation](Gram/RationalFrameCentralStep.lean).
[Read the two normalized frames](Gram/RationalFrameAfterMoves.lean) and [match all their blocks](Gram/RationalFrameMeeting.lean).
[Reconstruct from two coordinate maps](Matrices/RationalJointCoordinates.lean) and [arrange products in columns](Gram/RationalFrameProductGrid.lean). The [first](Gram/RationalFrameAxis.lean) and [second](Gram/RationalFrameAxisMotion.lean) moves preserve the pairings with the reference. The [common complement projection](Gram/RationalFrameSharedProjection.lean) and [decoded products](Gram/RationalFrameDecoder.lean) then [determine the middle block](Gram/RationalFrameAxisAgreement.lean).
[Frame separation](Gram/RationalFrameLattices.lean) applies the reconstruction to each pair before computing the central move.
[Tail columns](Gram/RationalFrameSharedColumns.lean) or a [full-rank projection](Gram/RationalFrameTopProjection.lean) control the adjugate test. [Block assembly](Gram/RationalFrameArrayAgreement.lean) respects entry equality. The [fifth label](Gram/RationalFrameThirdAnchor.lean) selects a [common offset](Gram/RationalFrameUpperResidue.lean) for the last residue.
The [individual upper readings](Gram/RationalFrameMarkedData.lean) [recover both tests](Gram/RationalFrameMarkedTail.lean) on the upper difference, leaving [restriction and the Gram equality](Gram/RationalFrameMarkedPair.lean).
[Individual extensions](Gram/RationalFrameExtension.lean) give the [restrictions](Gram/RationalFrameRestriction.lean) by evaluation at the unit. [Congruence in two blocks](Gram/RationalSplitFormAgreement.lean) transfers the [common Gram matrix](Gram/RationalFrameCommonGram.lean) to the pair.
[Both pair counts](Gram/RationalFrameLatticeTests.lean) transport the extensions to the two common representatives before applying this comparison.
[Level corrections](Gram/RationalLevelComposition.lean), [metric and determinant invariants](Gram/RationalSpecialComposition.lean) and the [shear multiplication law](Gram/RationalSplitShearProduct.lean) show that [frame stabilizers](Gram/RationalFrameOrbitMap.lean) are [closed under composition](Gram/RationalFrameOrbitComposition.lean).
The [two-stage product](Gram/RationalFrameOrbitStages.lean) [normalizes each frame](Gram/RationalFrameOrbitAction.lean). [Appending the central move](Gram/RationalFrameOrbitFinal.lean) on one side gives [equal images of the original frames](Gram/RationalFrameOrbitPair.lean).
[The frame count](Gram/RationalFrameLattices.lean) uses separation of the original terms on these explicit products.
[Common constraints](Gram/RationalFrameCommonConstraint.lean) and the [common degree](Gram/RationalFrameCommonDegree.lean) allow the [target calculation](Gram/RationalFrameCommonTarget.lean) to be [transported to the other row](Gram/RationalFrameRealizationTransport.lean).
The [first move](Gram/RationalFrameLattices.lean) uses this transport for the selected representative.
[Shared representatives](Gram/RationalFrameAnchorAlignment.lean) turn per-row alignment into pairwise agreement, leaving separation as the only pair test.
An [explicit transition](Gram/RationalFrameTransition.lean) between two transformations agreeing on a frame fixes its columns. This computes the [two-sided factorization](Gram/RationalFrameTransitionFactor.lean). [Inverse integrality](Gram/RationalFrameTransitionSpecial.lean) and [level cancellation](Gram/RationalFrameTransitionLevel.lean) preserve the [level and metric](Gram/RationalFrameTransitionEntries.lean).
Solving the [shear product equation](Gram/RationalSplitShearQuotient.lean) proves [closure under quotients](Gram/RationalFrameOrbitQuotient.lean). The [two-sided witnesses](Gram/RationalFrameOrbitFactors.lean) therefore include an admissible left factor.
[Equal reference data](Gram/RationalFrameOrbitReference.lean) and [realization on source columns](Gram/RationalFrameOrbitColumns.lean) let the [computed products supply these witnesses](Gram/RationalFrameOrbitWitness.lean).
[Integral squared lengths](Gram/RationalLatticeSquaredLength.lean), [displacements](Gram/RationalLevelDisplacement.lean) and [scaling](Gram/RationalLevelLengthScale.lean) give the [contraction estimate](Gram/RationalLevelContraction.lean) for a level isometry. A [fixed displacement](Gram/RationalLevelStationary.lean) must vanish.
[Strict decrease](Gram/RationalLevelLengthDrop.lean) and a [kernel implication](Gram/RationalLevelDescent.lean) along the [iterates](Gram/RationalLevelIteration.lean) give vanishing on [coordinate columns](Gram/RationalLevelColumns.lean). This proves [freeness at level greater than two](Gram/RationalLevelFreeness.lean).
The three [coordinate inclusions](Gram/RationalSplitFrameInputs.lean) give [matrix extensionality](Gram/RationalSplitFrameExt.lean) and explicit [shear actions](Gram/RationalSplitFrameActions.lean). The [head pairing](Gram/RationalSplitFramePairing.lean) recovers the last block, and [row projections](Gram/RationalSplitFrameRows.lean) extract the integral middle block.
The middle action preserves the [level congruence](Gram/RationalSplitFrameLevel.lean) and transports the [middle form](Gram/RationalSplitFrameGram.lean). For definite integral middle form and level above two this gives the [explicit shear](Gram/RationalSplitFrameRigid.lean) of every isometry fixing the first frame.
In a two-sided comparison the right factor [transports the forms](Gram/RationalFrameFactorMetric.lean). The [difference of lifts](Gram/RationalFrameFactorDifference.lean) gives its [integral level increment](Gram/RationalFrameFactorLevel.lean).
[Source transport](Gram/RationalFrameFactorSource.lean) induces a [middle isometry](Gram/RationalFrameFactorAllowed.lean). Within one definite class, [reading the shear](Gram/RationalFrameFactorShear.lean) gives [two admissible factors](Gram/RationalFrameDoubleAction.lean).
Scalar-linear maps [compose](Gram/RationalFrameScalarCompose.lean) and [cancel](Gram/RationalFrameScalarCancel.lean). Their action on [column spans](Gram/RationalFrameFixedSpan.lean) extends a [fixed frame](Gram/RationalFrameScalarFactor.lean) together with its [common padding](Gram/RationalFrameFixedPadding.lean).
A [padded frame](Gram/RationalFrameScalarSpan.lean) recovers the first block from a scalar extension and common padding. This gives [transport between middle forms](Gram/RationalFrameScalarClass.lean) and a [two-sided comparison within a class](Gram/RationalFrameScalarDouble.lean).
Decompose [columns with zero last block](Gram/RationalFrameZeroTail.lean) to read the [middle action](Gram/RationalFrameMiddleAction.lean). It preserves [scalar compatibility](Gram/RationalFrameBodyScalar.lean), the [marked columns](Gram/RationalFrameMiddleMarked.lean) and [inverse relations](Gram/RationalFrameMiddleProduct.lean).
Interchanging the representatives [inverts the right factor](Gram/RationalFrameReverse.lean) and [negates the level difference](Gram/RationalFrameReverseLift.lean). The [reverse middle map](Gram/RationalFrameMiddleInverse.lean) completes the [integral isomorphism of marked lattices](Gram/RationalFrameClassTransport.lean).
Compare the [class indices](Gram/RationalFrameClassTest.lean) first, then the [term indices](Gram/RationalFrameTermOrder.lean) in the identified class. Together the two pairs of order tests imply [equality of the representatives](Gram/RationalFrameDoubleCoset.lean).
The [action on individual lifts](Gram/RationalFrameLiftAction.lean) and [rectangular reduction difference](Gram/RationalFrameReductionDifference.lean) give an [integral quotient on frame images](Gram/RationalFrameLiftLabel.lean). A [common reduction](Gram/RationalFramePairedLift.lean) then gives a pair of lifts.
[Signed digits](Gram/RationalLatticeDigitCongruence.lean) agree for congruent integral entries. Pack the [rows](Gram/RationalLatticeRectCongruence.lean) and then the [whole rectangle](Gram/RationalLatticeRectKey.lean) to [decode a common reduction](Gram/RationalFrameResidueReduction.lean) from the reduced frame.
[Individual lifts](Gram/RationalFrameChoice.lean) and [order checks](Gram/RationalFrameChoiceData.lean) determine [the two term indices](Gram/RationalFrameChoicePair.lean) in a [collision of the computed products](Gram/RationalFrameChoiceCollision.lean). Apply this to [every retained frame comparison](Gram/RationalFrameChoiceSeparation.lean).
The [pair table selection](Matrices/RationalPairFrameSelection.lean) applies these tests under the pair and term binders for either mask.
The two lookups share a query and label context. A [finite reduction table](Gram/RationalFrameReductionTable.lean) implements the decoder by bounded search when rows with the same key agree.
Bounded [matrix formulas](Gram/RationalFrameMatrixBits.lean) test the [marked isomorphism](Gram/RationalFrameMarkedBits.lean) and [two-sided action](Gram/RationalFrameActionBits.lean). The [term test](Gram/RationalFrameOrderBits.lean) also checks the class indices and scalar actions.
The four [comparison predicates](Gram/RationalFrameBallot.lean) determine [class and term minima](Gram/RationalFrameMinima.lean). The [geometric hypotheses](Gram/RationalFrameComparisonData.lean) then give the comparison for the [actual products](Gram/RationalFrameComparisonTable.lean).
Use [one lift per row](Gram/RationalFrameChosenClasses.lean) and [row minimum checks](Gram/RationalFrameChosenRows.lean) to recover all the nested frame comparisons.
[Rectangular intertwiners](Gram/RationalRectangularAction.lean) support addition, differences, composition and [scalar multiples](Gram/RationalRectangularActionScale.lean). The [three row projections](Gram/RationalSplitActionRows.lean) recover [scalar compatibility of the whole matrix](Gram/RationalSplitActionStack.lean).
The [shear calculation](Gram/RationalSplitActionShear.lean) covers [central and Eichler maps](Gram/RationalSplitActionCentre.lean) and their [products](Gram/RationalSplitActionMoves.lean) in the [common dimensions](Gram/RationalSplitActionProducts.lean).
[Basis tests](Gram/RationalScalarBasisTest.lean) recover the full scalar equations for [regular maps](Gram/RationalScalarRegularMaps.lean) and [tensor extensions](Gram/RationalScalarTensorMap.lean). [Right cancellation](Gram/RationalScalarRightCancel.lean) handles nonsingular changes of coordinates.
The [embedded source](Gram/RationalScalarExtension.lean) and [scaled inverse](Gram/RationalScalarAdjugate.lean) give compatibility of the [two column corrections](Gram/RationalScalarMovement.lean).
A [computed dual action](Gram/RationalScalarAdjointTable.lean) satisfies the [transpose equation](Gram/RationalScalarTranspose.lean). [Scalar linearity](Gram/RationalScalarActionLinear.lean) extends the [basis equations](Gram/RationalScalarBasisDuality.lean) to all vectors. [Involutions](Gram/RationalScalarDualInvolution.lean) reverse the relation, so [transposed maps](Gram/RationalScalarAdjointMap.lean) act between the corresponding dual spaces.
[Compatible forms](Gram/RationalScalarDualForms.lean) supply the [three correction blocks](Gram/RationalScalarCorrection.lean) and duality gives the [alternating solution](Gram/RationalScalarSolution.lean).
[Factor the residue grid](Gram/RationalScalarGridFactor.lean) through a [regular pairing](Gram/RationalScalarGridPairing.lean), [repeat it on each summand](Gram/RationalScalarGridQuotient.lean) and [transport scalar multiplication](Gram/RationalScalarGridAction.lean) through the resulting quotient.
The [restricted actions](Gram/RationalScalarRestriction.lean) agree with the [actions on the correction blocks](Gram/RationalScalarBlockTransport.lean). [Row data](Gram/RationalScalarLocalData.lean) suffice for [normalization](Gram/RationalScalarNormalMoves.lean) and the [central step](Gram/RationalScalarClosingStep.lean) at [arbitrary anchors](Gram/RationalScalarLocalMoves.lean).
[Substitution of frame data](Gram/RationalFrameChoiceVariables.lean) and [a common reference](Gram/RationalFrameCommonFields.lean) let the [lift checks](Gram/RationalFrameSingleChecks.lean) move between two frame descriptions.
[Single-frame inputs](Gram/RationalFrameSingleLift.lean) use [the same data in both positions](Gram/RationalFrameSingleInput.lean). The [pairwise geometry](Gram/RationalFrameCommonGeometry.lean) follows with no further pair hypotheses.
[Assemble the three actions](Gram/RationalSplitScalarAssembly.lean) with their [coordinate inclusions](Gram/RationalSplitScalarInclusions.lean). [Dual action congruence](Gram/RationalScalarAdjointCongruence.lean) permits changing the middle action to its restriction. [Frame scalars](Gram/RationalSplitScalarBlocks.lean) compute the two outer actions from the field.
[Coordinate retractions](Gram/RationalScalarLatticeCoordinates.lean) transport [trace forms](Gram/RationalScalarLatticeForms.lean) and [regular columns](Gram/RationalScalarLatticeColumns.lean). The [trace pairing](Gram/RationalScalarTracePair.lean) may include a regular multiplier.
[Regular linear extensions](Gram/RationalLinearRegularBlock.lean) turn [coefficient vectors](Gram/RationalScalarLatticeParameters.lean) into trace forms. The [middle module](Gram/RationalScalarModel.lean) and its [coordinate tests](Gram/RationalScalarModelInputs.lean) suffice for all the scalar checks on a frame.
[Transport along an invertible map](Gram/RationalScalarFrameBase.lean) and [stability of its middle projection](Gram/RationalScalarFrameLift.lean) compute both lifted actions. [Span pullback](Gram/RationalScalarSpanPullback.lean) gives [admissibility](Gram/RationalScalarModelData.lean) from equations in the original coordinates.
A [common chart](Gram/RationalScalarActionRows.lean) supplies the scalar action for [one row](Gram/RationalScalarActionLift.lean) and [the entire retained list](Gram/RationalScalarActionPair.lean).
[Packed residues](Gram/RationalLatticeRectDigits.lean) determine an [integral quotient](Gram/RationalLatticeRectQuotient.lean) for arbitrary rectangles. [Reduction by the column key](Gram/RationalFrameDecodedMatrix.lean) then gives the [lift increment](Gram/RationalFrameDecodedLift.lean).
[Representative](Gram/RationalScalarModelData.lean) stores the class index and matrix. The common decoder and the level determine the remaining fields of the lift.
The [basis test](Gram/RationalFrameDecodedImage.lean) is independent of the [matrix lookup](Gram/RationalFrameDecodedEntry.lean). All [retained matrices](Gram/RationalFrameDecodedChoice.lean) are integral at a common dimension, so the [decoder](Gram/RationalFrameDecodedList.lean) can search the list itself.
The [bounded collision test](Gram/RationalFrameCollisionBits.lean) gives [equal scores](Gram/RationalFrameResidueScores.lean) for exact matches. Transport the [context](Gram/RationalFrameResidueContext.lean) through the [row binders](Gram/RationalFrameResidueInput.lean) to [separate the pair](Gram/RationalFrameResiduePair.lean) and [check the list](Gram/RationalFrameResidueOrders.lean).
[Selection by full residue](Gram/RationalFrameMatchedKeys.lean) gives a [decoder](Gram/RationalFrameScoreDecoder.lean) at each label. The [chart](Gram/RationalFrameKeyedChart.lean) and [individual lift](Gram/RationalFrameKeyedLift.lean) supply [six searches](Gram/RationalFrameKeyedSelection.lean) per retained term.
The [class and term minima](Gram/RationalFrameKeyedTests.lean) characterize four pairwise inequalities. [The full list criterion](Gram/RationalFrameKeyedList.lean) separates these inequalities from the geometric conditions and collision labels.
[Level reduction](Gram/RationalFrameLevelReduction.lean) works for any integral rectangle.
[The right factor](Gram/RationalFrameFactorResidue.lean) transports matrix residues while fixing the specified columns.
[Reversing the transition](Gram/RationalFrameFactorReverse.lean) gives mutually inverse integral witnesses respecting both scalar actions.
[Left multiplication](Gram/RationalLatticeRectProduct.lean) preserves packed congruences for rectangular matrices.
[Relative residues](Gram/RationalFrameInverseResidue.lean) recover the key of a right factor.
[Change of base](Gram/RationalFrameRelativeResidue.lean) transports the relative key of any integral candidate.
[The coset filter](Gram/RationalFrameCosetFilter.lean) tests the relative matrix of each candidate.
[Transport](Gram/RationalFrameCosetRank.lean) and [rank comparison](Gram/RationalFrameCosetLabel.lean) identify the selected entry.
[Equal positions](Gram/RationalFrameCosetMatch.lean) in a common coset force equality of the original residue keys.
[Source forms](Gram/RationalFrameCosetBasis.lean) can be read in separate residue contexts.
[An exact collision](Gram/RationalFrameCosetCollision.lean) gives two inverse changes of basis in those contexts.
[Testing the changes](Gram/RationalFrameCosetMap.lean) only involves the two source types and fixed columns.
[Source catalogues](Gram/RationalFrameCosetSources.lean) organize the membership requirement by form and scalar action.
[Read the mark at the common address](Gram/RationalFrameCosetType.lean) and [identify the scores](Gram/RationalFrameCosetIdentification.lean) in a collision.
[The two row substitutions](Gram/RationalFrameCosetRows.lean) give [agreement on all retained pairs](Gram/RationalFrameCosetPair.lean).
[The coset criterion](Gram/RationalFrameCosetSelection.lean) supplies the collision labels for the full list checks.
[Read a rectangle](Gram/RationalLatticeRectRead.lean) from the two layers of digits of its key and [recover the same key](Gram/RationalLatticeRectRestore.lean).
[Pack a pair of residue columns](Gram/RationalColumnPairWords.lean) with `pair_word` at positive modulus B and use `pair_integral` for the two decoded columns.

[The canonical coset decoder](Gram/RationalFrameCosetDecoder.lean) supplies integral candidates and covers every input matrix.
[Products](Gram/RationalLatticeRectRight.lean), [transposes](Gram/RationalLatticeRectTranspose.lean) and [tensor products](Gram/RationalLatticeRectTensor.lean) respect congruences of rectangular matrices.
[Gram matrices](Gram/RationalLatticeRectGram.lean) can therefore be tested from packed representatives.
[Scalar extension](Gram/RationalLatticeRectExtension.lean) also descends to residue keys.
The tests for [forms](Gram/RationalLatticeFormAction.lean), [scalars](Gram/RationalLatticeScalarAction.lean) and [fixed columns](Gram/RationalLatticeColumnAction.lean) are closed under composition.
[Two-sided modular inverses](Gram/RationalLatticeModularInverse.lean) admit a [bounded search](Gram/RationalLatticeInverseSearch.lean) and [compose in reverse order](Gram/RationalLatticeInverseProduct.lean).
[The unit test](Gram/RationalLatticeInverseDecision.lean) is invariant under congruence and closed under multiplication.
[The combined stabilizer](Gram/RationalLatticeStabilizer.lean) can be checked [on the decoded key](Gram/RationalLatticeStabilizerKey.lean).
[Source types](Gram/RationalLatticeSourceResidue.lean) specify fixed residues for the integral form and scalar action.
[Both inverse maps](Gram/RationalLatticeSourceInverse.lean) then pass all four tests.
[The stabilizer bit](Gram/RationalLatticeStabilizerBit.lean) and [the source bit](Gram/RationalLatticeSourceBit.lean) reflect the two tests.
The programs read a [matrix key](Gram/RationalLatticeStabilizerCode.lean) or a [form and action](Gram/RationalLatticeSourceCode.lean) in the same context.
[The resulting table](Gram/RationalLatticeStabilizerTable.lean) contains the identity and is closed under products.
[The table accepts changes](Gram/RationalLatticeStabilizerClosure.lean) from [every listed source](Gram/RationalLatticeStabilizerTypes.lean).
[Compute the position](Gram/RationalLatticeStabilizerLabel.lean) from [two common codes](Gram/RationalLatticeMarkCodes.lean).
[Individual geometry](Gram/RationalFrameMarkReference.lean) supplies the level and columns for [checking a row](Gram/RationalFrameMarkRows.lean).
[The three labels](Gram/RationalFrameMarkSelection.lean) discharge all pairwise collision comparisons.
[The bounded mark test](Gram/RationalLatticeMarkTest.lean) reads [candidate data](Gram/RationalFrameMarkFilter.lean) independently of the retained list.
[Filter by this test](Gram/RationalFrameMarkBit.lean) to keep exactly the candidates with the prescribed keys and position.
[The selected list](Gram/RationalFrameMarkProgram.lean) needs only the geometry and order checks when the chart reads one list parameter.
[Uniqueness of the two layers of digits](Gram/RationalLatticeRectUniqueness.lean) proves [recovery of every bounded key](Gram/RationalLatticeRectEnumeration.lean).
[Relative keys](Gram/RationalLatticeRelativeInjection.lean) are injective over the entire search range.
[Relative images](Gram/RationalFrameCosetImage.lean) send retained rows into the membership filter.
[Coset positions](Gram/RationalFrameCosetCount.lean) are bounded by the number of accepted residues when the identity passes.
[Frame marks](Gram/RationalLatticeMarkBound.lean) are strictly below the computed modular stabilizer count.
[Separate matrices by two coprime reductions](Gram/RationalLatticeRectCRT.lean), [bound the stabilizer count](Gram/RationalLatticePairedCount.lean) and [apply the bound to both Gaussian charts](Gram/GaussianChartBounds.lean).
[Construct rank encoders and decoders](Gram/RationalLatticeRankSearch.lean) from a faithful tuple assignment.
[Restrict integral matrices to a summand](Gram/RationalLatticeRetraction.lean), [pack the restriction into a tuple](Gram/RationalLatticeRestrictedTuples.lean) and [recover the original reduction from a row basis](Gram/RationalLatticeSummandBasis.lean).
[Chart counts](Gram/RationalFrameChartMarkCount.lean) bound the common mark of a nonempty list.
[Marked tests](Gram/RationalFrameMarkedSelection.lean) use the same rows to recover all six searches.
[Both pair masks](Matrices/RationalPairFrameMarks.lean) use the first term as a witness that the list is nonempty.
[Specializing a chart](Gram/RationalFrameChartProgram.lean) preserves the action and the form when the class index determines the latter.
[The mark test](Gram/RationalFrameProgramMarks.lean) then commutes with insertion into any larger context.
[Parameter transfer](Gram/RationalFrameProgramTransfer.lean) allows the width and mark to be read from the list data.
[List programs](Gram/RationalFrameListProgram.lean) compute the filter and prove that every retained row carries the requested mark.
[Pair list programs](Matrices/RationalPairListProgram.lean) generate the marked rows used at both masks.
[Term evaluation](Gram/RationalFrameListValue.lean) separates the label from the type and retention tests.
[Attaching the label](Gram/RationalFrameListParameter.lean) preserves its value when the chart and representative use the remaining parameters.
[Term labels](Matrices/RationalPairTermLabels.lean) determine the marked lists from a reference index per term.
[Coset positions](Gram/RationalFrameCosetCongruence.lean) agree for lifts with the same matrix residue.
[Term labels](Gram/RationalFrameLabelCongruence.lean) inherit this property at a shared reference.
[Compatible pairs](Matrices/RationalPairCommonReduction.lean) have equal marks and both terms pass the filter.
[Disjoint supports](Matrices/RationalDisjointProduct.lean) force an entry of a product to vanish.
[A block diagonal metric](Matrices/RationalRowClassSupport.lean) preserves the row class of a matrix.
[Positive pairings](Matrices/RationalRowClassPairing.lean) require the same row class for both matrices.
[Zero matrices](Matrices/RationalPairingNonzero.lean) cannot occur in positive pairings.
[Single lifts](Gram/RationalFrameTermLift.lean) at a prescribed residue give a common reduction.
[Individual term checks](Matrices/RationalPairTermCompatibility.lean) combine these facts with the support of the amplitude matrix.
[The scan](Matrices/RationalPairScanSupport.lean) now derives compatibility for every retained pair under either mask.
[The reference projection and list checks](Matrices/RationalPairTermLists.lean) combine with the single-term support tests.
[The term table reduction](Matrices/RationalPairTermSelection.lean) generates the two frame lists without separator programs.
[The computed label range](Matrices/RationalPairChartRange.lean) is bounded by any positive uniform estimate for the chart counts on retained rows.
[The two moment estimates](Gram/RationalMomentSizeOrder.lean) remain valid at every smaller positive multiplicity. The mixed table checks its rank-selected rate, and the diagonal table checks its local rate.
[Shared moment parameters](Gram/RationalMomentParameters.lean) pass under row binders. [Minor quadratures](Gram/RationalMomentMinor.lean) supply both rates, as do [open-cell estimates](Gram/RationalMomentOpen.lean) with the rank condition for the mixed rate.
[The discriminant comparison](Gram/RationalMomentCases.lean) selects the estimate for the active mask. Only the mixed open-cell case requires nonzero rank.
[Transport to the row programs](Gram/RationalMomentTransport.lean) substitutes the computed rank and level in the selected estimate.
[Table verification](Gram/RationalMomentTableCosts.lean) derives each mask's size inequalities from local tests, allowing distinct data for the left and right terms at each row.
[Half of the even exponent](Gram/RationalMomentHalfPower.lean) gives a single norm bound for the open cell. [Separate prices](Gram/RationalMomentOpenPrice.lean) for the two parts of the matrix [give this bound on their sum](Gram/RationalMomentOpenSum.lean).
[Term estimates](Gram/RationalMomentTerms.lean) depend on just four numerical fields of a cut. Check them on the [union of enabled outputs](Gram/RationalMomentOutputs.lean).
[Positive pairs](Gram/RationalMomentScan.lean) use two nonzero terms, so [both masks](Gram/RationalMomentMasks.lean) can reuse the same bounds.
[Read the four fields](Gram/RationalMomentRead.lean) directly from the individual term, [fill the common parameters](Gram/RationalMomentFill.lean) from the query and [derive both table comparisons](Gram/RationalMomentSelection.lean).
[Ranked mixed entries](Gram/RationalMomentRank.lean) put both terms below the threshold at rank zero. [The trace lift](Gram/RationalTraceMixedEntry.lean) proves this with the determinant gain, and [the generated table](Gram/RationalMomentRankTable.lean) then supplies the open-cell rank test.
[Trace programs](Gram/RationalTraceProgram.lean) compute the clearing factor and normalized output from two integral sides. [Calibration](Gram/RationalTraceCalibration.lean) gives positive dimensions and levels on every retained row.
[Moving trace programs](Gram/RationalTraceProgramAction.lean) recover the source and target metrics and their positivity from a single trace form. [The comparison](Gram/RationalTraceComparison.lean) computes a common correction matrix for the two actions.
[Frame comparisons](Gram/RationalTraceFrames.lean) share a single field and joint metric. [Mixed lifts](Gram/RationalTraceMixedChecks.lean) and [diagonal minors](Gram/RationalTraceSameChecks.lean) imply the two [filtered trace tables](Gram/RationalTraceProgramTables.lean).
[Integral entry factors](Gram/RationalTraceMinorFactors.lean) give a lower bound on the selected minor at positive normalized term by forcing full width.
[A row congruence](Gram/RationalTraceRowCongruence.lean) gives an explicit triangular factor of determinant magnitude `q^f`. [Index checks](Gram/RationalTraceEntryIndex.lean) accept either the row computation or a supplied factor.
[Integral trace lifts](Gram/RationalTraceLiftData.lean) construct both kernel splittings from the original matrices. [The lift equations](Gram/RationalTraceLiftChecks.lean) and the normalized test estimate follow from the same field norm.
[Row lookup](Gram/RationalTraceLiftRead.lean) commutes with the two kernel splittings. [Paired diagrams](Gram/RationalTraceDiagram.lean) construct both sides from integral lifts and [read back](Gram/RationalTraceDiagramRows.lean) their parameters from the selected terms.
[Rectangular column changes](Gram/RationalTraceEntryProduct.lean) preserve integral left factors. [Transport of the index](Gram/RationalTraceLiftIndex.lean) checks the row congruence on the original test matrix, before both basis changes.
[Paired lifts](Gram/RationalTraceDiagramLifts.lean) determine the [mixed matrices](Gram/RationalTraceDiagramMixed.lean) and [diagonal index](Gram/RationalTraceDiagramDiagonal.lean) on the same data. [The table proofs](Gram/RationalTraceDiagramTables.lean) evaluate the constructions under each row binder.
[Shared storage](Gram/RationalTraceDiagramStorage.lean) for the algebra tables lets [one order proof](Gram/RationalTraceDiagramOrder.lean) cover every row of either scan.
[The two lattice tests](Gram/RationalTraceDiagramLatticeRows.lean) separate the common order proof from the geometric and comparison conditions on individual rows.
[Changes of frame](Gram/RationalTraceFrameMoves.lean) between two lifts of one reduction supply the two integral quotients. The [span checks](Gram/RationalTraceFrameSpan.lean) give [both frame comparisons](Gram/RationalTraceFramePair.lean) for a single projection.
[Restriction to two kernels](Gram/RationalTraceFrameKernel.lean) lets the [frame coordinates](Gram/RationalTraceFrameInput.lean) be checked on the original embedding modulo the difference of the actions and the test rows.
[The isotropic frame model](Gram/RationalTraceFrameModel.lean) computes the image, column index and minor. [Its volume estimate](Gram/RationalTraceFrameVolume.lean) also proves positivity of the selected index and recovers the left inverse.
[Two motions in the same chart](Gram/RationalTraceFrameDifference.lean) determine the pairing difference and its two correction matrices. [Matrix congruence](Gram/RationalTraceDifferenceCongr.lean) transports the identity to equivalent presentations.
[The transition](Gram/RationalTraceFrameTransition.lean) is block linear by invertibility. [The comparison](Gram/RationalTraceFrameComparison.lean) accepts different volume bounds on the two lifts. [The trace chart](Gram/RationalTraceChartComparison.lean) supplies the metric and both actions.
[Splitting the chart](Gram/RationalTraceSlice.lean) constructs both lift matrices. [The integral kernel basis](Gram/RationalTraceChartColumns.lean) supplies the two blocks of preimages.
[The level width](Gram/RationalTraceWidth.lean) is bounded by both the ambient dimension and the rank allowance. Every split within these bounds is preserved.
[Frame geometry](Gram/RationalTraceSlicedGeometry.lean) supplies the missing lift equations. [The diagram](Gram/RationalTraceDiagramSlice.lean) installs both sets of columns and preserves them under row evaluation.
[Two transported lifts](Gram/RationalTraceMotionPair.lean) supply the transition equation. [The scan](Gram/RationalTraceMotionRows.lean) computes the lift blocks at each mixed pair.
[Diagonal pairs](Gram/RationalTraceDiagonalCharts.lean) allow two independent charts for the same action and preserve the original index tests.
[The common chart](Gram/RationalTraceDiagramCommon.lean) constructs a mixed comparison. [The row theorem](Gram/RationalTraceDiagramCommonRows.lean) applies this construction across a filtered scan.
[Lift scales](Gram/RationalTraceDiagramScale.lean) at a square discriminant achieve the full determinant bound on each side. The ambient determinant is integral, so [the frame checks](Gram/RationalTraceFrameModel.lean) compare its magnitude directly with the bound.
[The two weights](Gram/RationalTraceDiagramWeights.lean) read opposite indices, so both clearing products agree.
[The bordered trace metric](Gram/RationalTraceFrameGeometry.lean) supplies nonsingularity for the volume calculation on both sides.
[Chart evaluation](Gram/RationalTraceChartSizes.lean) derives the action and term sizes from the chart used for the volume bound. [Transport to a selected term](Gram/RationalTraceChartRead.lean) preserves both tests.
[The last coefficient pairing](Gram/RationalTraceTopUnit.lean) has absolute determinant one for a power basis. [Tensor multiplication tables](Gram/RationalTraceTensorBasis.lean) preserve integrality and [factor every coefficient pairing](Gram/RationalTraceTensorPair.lean), preserving this determinant condition.
[Regular multiplication](Gram/RationalTraceTensorRegular.lean) by each column of a tensor matrix factors in the tensor basis. [The trace Gram matrix](Gram/RationalTraceTensorGram.lean) therefore factors as well.
[Conjugation](Gram/RationalTraceTensorStar.lean) and [bounded dual frames](Gram/RationalTraceTensorOrder.lean) pass from the two orders to their tensor basis, given the commutative unital algebra structure.
[The column formula](Gram/RationalTraceTensorColumn.lean) computes [the product unit](Gram/RationalTraceTensorUnit.lean), and [the tensor algebra theorem](Gram/RationalTraceTensorAlgebra.lean) supplies the commutative unital structure from the factors alone.
[Recognize an imaginary unit](Gram/RationalTraceImaginaryAction.lean) from its regular action and [extend it through tensor factors](Gram/RationalTraceTensorImaginary.lean) along with the bounded dual frame.
For Xʰ + 1 the [signed powers](Gram/RationalNegacyclicPower.lean) give explicit [multiplication and conjugation tables](Gram/RationalNegacyclicTables.lean). [Their action](Gram/RationalNegacyclicActions.lean) reduces to addition and reflection of exponents.
[Equality on standard columns](Matrices/RationalBasisAction.lean) gives [composition of signed shifts](Gram/RationalNegacyclicComposition.lean) and the [commutative algebra laws](Gram/RationalNegacyclicAlgebra.lean) for the concrete power basis.
[Row selection](Matrices/RationalRowLookup.lean) commutes with right multiplication. [Differences of rows](Matrices/RationalRowDifference.lean) use zero for the omitted coordinates and have integral matrices.
[Quotient coordinates](Matrices/RationalRowQuotient.lean) subtract the entry at a reference row in each class. [Compatible row maps](Matrices/RationalRowDescent.lean) descend to integral matrices and [act on projected standard columns](Matrices/RationalRowOrbit.lean).
[Factoring the induced matrix](Matrices/RationalRowFactor.lean) through the original coordinates gives [its trace](Matrices/RationalRowTrace.lean) by subtracting the trace of the rows read at the representatives.
For the cyclotomic relation 1 + Xˢ + ⋯ + Xᵐˢ, [reference rows](Gram/RationalCyclotomicIndices.lean) respect [rotation and reflection](Gram/RationalCyclotomicPermutations.lean). [Unique preimages](Gram/RationalCyclotomicPreimages.lean) determine the action of the [integral matrices](Gram/RationalCyclotomicTables.lean) on every power.
[Symmetric multiplication tables](Matrices/RationalSymmetricProduct.lean) identify the columns of a regular representation. This gives [multiplication by every projected power](Gram/RationalCyclotomicRegular.lean) and the [commutative algebra laws](Gram/RationalCyclotomicAlgebra.lean).
[Exponent inversion](Gram/RationalCyclotomicInversion.lean) induces an [integral involution](Gram/RationalCyclotomicStar.lean) that conjugates every power shift to its inverse.
The [dual frame in increasing exponent order](Gram/RationalCyclotomicFrame.lean) gives a bounded order once the trace agrees with the [two scaled identity entries](Gram/RationalCyclotomicMetric.lean).
The [rotated reference rows](Gram/RationalCyclotomicReference.lean) factor through the residue coordinates, reducing the [trace of a shift](Gram/RationalCyclotomicReduction.lean) to the difference of two cyclic rotation traces.
[Evaluating a rotation trace](Gram/RationalCyclotomicRotationTrace.lean) gives the [power pairing](Gram/RationalCyclotomicPairing.lean) and [bounded trace order](Gram/RationalCyclotomicOrder.lean) for a prime-power conductor.
[Trace order tables](Gram/RationalTraceOrderTables.lean) combine the dimension, basis, unit, conjugation and dual frame under tensor products and carry an imaginary unit from the first factor.
[Small tables](Gram/GaussianSmallTables.lean) test equality on the four entries and compute three-row Gaussian Gram products. [Small products](Gram/GaussianSmallProducts.lean) test integrality and evaluate the two-term product.
[Two-by-two rational tables](Matrices/RationalTwoByTwo.lean) and [their products](Matrices/RationalTwoByTwoProduct.lean) give the [companion, conjugation and norm identities](Gram/RationalQuadraticTables.lean) for w² − w + c = 0.
[Commuting basis matrices](Matrices/RationalCommutingBasis.lean) define an algebra when they send a common unit to the standard columns. For a [two-dimensional companion matrix](Matrices/RationalTwoByTwoAlgebra.lean) its first column suffices. The [quadratic involution](Gram/RationalQuadraticStar.lean) realizes conjugation.
[Projecting onto an image](Matrices/RationalImageProjector.lean) gives a factorization through the original matrix. [Commutation with the projector](Matrices/RationalImageCommutation.lean) puts the [projection onto a principal ideal](Matrices/RationalRegularImage.lean) in the regular algebra.
[The idempotent criterion for fields](Matrices/RationalConnectedField.lean) applies to positive trace algebras and supplies [the field input to a trace program](Gram/RationalTraceOrderField.lean).
[Projection onto a line in a tensor factor](Gram/RationalTraceTensorLine.lean) identifies [regular operators coming from the other factor](Gram/RationalTraceTensorBlock.lean) by commutation.
[Idempotents repeated from a field](Gram/RationalTraceTensorIdempotent.lean) are trivial. [Descent from a congruence](Gram/RationalTraceTensorDescent.lean) gives [a field test for tensor orders](Gram/RationalTraceTensorField.lean).
[Nilpotent errors](Gram/RationalTraceNilpotentResidue.lean) suffice to recover the tensor residue by reading the idempotent on the unit line.
[Approximation after multiplication](Gram/RationalTraceTensorApproximation.lean) gives the radical condition and [residues for all regular idempotents](Gram/RationalTraceRamifiedDescent.lean) at a ramified step.
[Regular multiplication](Local/RationalRegularValuation.lean) inherits the valuation bound on the unit image. [Projection errors](Local/RationalProjectionValuation.lean) are controlled by the change in the left multiplier.
[Projection onto the unit line](Gram/RationalTraceTensorProjection.lean) constructs [the repeated block](Gram/RationalTraceProjectionApproximation.lean) from a rank-one congruence in the left order.
[Powers and prime factorizations](Gram/RationalTraceTensorPrime.lean) lift to a tensor product, so [ramification](Gram/RationalTraceRamifiedFactor.lean) can be checked on the new factor alone.
[Reversing a difference](Local/RationalDifferenceSymmetry.lean) preserves valuation bounds. [A product of cyclic sums](Local/RationalOrbitFactor.lean) factors the prime whenever the orbit sum vanishes.
[Cyclic basis columns](Gram/RationalTraceOrbitColumns.lean) and the geometric sum imply [the required rank-one congruence](Gram/RationalTraceOrbitProjection.lean).
[Grouping geometric sums](Matrices/RationalCyclicStride.lean) and [reading a leading coefficient](Gram/RationalTraceOrbitLeading.lean) give [a unit entry](Gram/RationalTraceOrbitUnit.lean) in the complementary factor.
[The degree-one generator](Gram/RationalTracePowerColumns.lean) supplies the cyclic basis. [Two tests](Gram/RationalTracePowerFactor.lean) suffice for the ramification argument.
[Conductor tables](Gram/RationalTraceConductorFactor.lean) specialize the cyclic tests to odd prime powers and the signed shift of the binary factor.
[Frobenius modulo two](Local/RationalBinaryFrobenius.lean) and [the signed shift](Gram/RationalTraceBinaryOrbit.lean) prove both cyclic tests for every binary exponent.
[Addition modulo a prime](Local/RationalAdditiveCongruence.lean) justifies [Pascal steps](Local/RationalPascalEvaluation.lean) for matrix polynomials. [Difference powers](Local/RationalPascalPower.lean) give [Frobenius](Local/RationalPascalFrobenius.lean) when the checked row consists of ones.
[Missing coordinates](Gram/RationalTraceStrideMiss.lean) and [multiples of a stride](Gram/RationalTraceStrideHit.lean) determine the first column of a partial geometric sum.
[The last power](Gram/RationalTraceCyclotomicLast.lean) subtracts exactly the partial column, proving [the cyclotomic sum](Gram/RationalTraceCyclotomicSum.lean).
[The two cycle tests](Gram/RationalTraceCyclotomicCycles.lean) follow from this sum and the [uniform Frobenius congruence](Local/RationalPrimeOrbitPrefix.lean) for any odd prime and exponent.
[Powers preserve congruences](Local/RationalPowerCongruence.lean), so [one Frobenius congruence](Local/RationalDifferenceFrobenius.lean) can be iterated through any prime-power stride.
[Regular idempotents](Matrices/RationalRegularIdempotent.lean) are fixed by the positive trace involution. The [fixed line calculation](Matrices/RationalTwoByTwoFixedLine.lean) reduces the [quadratic field proof](Gram/RationalQuadraticField.lean) to [scalar idempotents](Matrices/RationalScalarIdempotent.lean).
[Signed matrix valuation bounds](Local/RationalMatrixValuation.lean) give a [Sylvester equation criterion](Local/RationalSylvesterContraction.lean) by selecting a nonzero entry of minimum valuation.
[Both signs of the Sylvester equation](Local/RationalSylvesterStep.lean) admit [descent along powers](Local/RationalSylvesterPowers.lean), giving [contraction for nilpotent reductions](Local/RationalPowerContraction.lean).
[Commuting powers](Matrices/RationalCyclicPowers.lean) and [denominator bounds](Local/RationalValuationClearing.lean) show how a [nilpotent reduction clears denominators](Local/RationalNilpotentClearing.lean).
[Divisibility by a radical generator](Local/RationalRadicalStep.lean) allows [descent to integral idempotents](Local/RationalRadicalIdempotent.lean) when the generator is nilpotent modulo the prime.
[Square transfer](Local/RationalRadicalTransfer.lean), [prime-power division](Local/RationalPrimeDivisibility.lean) and [factors of the prime scalar](Local/RationalPrimeMultiple.lean) give a [radical test by approximation](Local/RationalRadicalApproximation.lean).
[Valuation bounds on Kronecker factors](Local/RationalTensorValuation.lean) allow [square detection in repeated blocks](Local/RationalTensorRadical.lean) through one unit entry.
[Integral multiplication and Smith reduction](Local/RationalValuationProduct.lean) preserve entrywise valuation bounds, with the converse for unimodular factors.
[A diagonal divisibility test](Local/RationalSquareZeroDiagonal.lean) in Smith coordinates proves [trace vanishing for square-zero reductions](Local/RationalSquareZeroTrace.lean).
[Control the local weight of solutions to a rational linear system](Local/RationalScaledSolve.lean).
[Bound the valuation of the final Smith factor](Local/RationalLastFactor.lean) by the determinant valuation.
[Pass an entrywise multiplier through a scalar determinant](Determinants/RationalWeightedScalar.lean).
[Find an optimal local multiplier for a nonzero rectangular matrix](Local/RationalOptimalScale.lean) and clear empty and zero matrices as well.
[Realize the optimal local valuations by one rational multiplier](Local/RationalGlobalScale.lean) on every nonzero rational matrix.
[Compute the change in each local cost](Local/RationalScaleShift.lean) when a nonzero matrix is multiplied by a nonzero rational.
[Cancel rescaling against the global multiplier](Local/RationalGlobalShift.lean) by comparing valuations at every prime.
[Extend prescribed values on independent columns to an integer map after a nonzero scaling](Local/RationalIntegerExtension.lean).
[Combine signed bounds for products of global scales](Local/RationalScaleProduct.lean).
[Bound a prefix of independent columns](Local/RationalFullPivot.lean) using [a fixed left inverse](Matrices/RationalReadoutValuation.lean). [Control the greedy selection](Matrices/RationalGreedyValuation.lean) by [one bound for the reader and input pool](Matrices/RationalUniformReader.lean).
[Clear a block by one prime power](Local/RationalBudgetScale.lean) and [charge it once for the selected columns](Matrices/RationalGreedyBudgetPrice.lean).
[Find a nonzero null column](Cofactors/Vectors/RationalNullColumn.lean) for a singular rational matrix.
[Commuting integral factors](Local/RationalSquareZeroProduct.lean) put each square-zero regular reduction in the [radical of the trace pairing](Local/RationalGramReduction.lean).
[Unit cancellation](Local/RationalUnitScale.lean) and [integral dual frames](Local/RationalDualReduction.lean) prove [reducedness away from the dual scale](Local/RationalReducedOrder.lean).
[Integral dual frames](Gram/RationalTraceIntegralFrame.lean) and [good primes](Gram/RationalTraceGoodPrime.lean) for quadratic and cyclotomic tables pass to tensor products.
[Off-diagonal vanishing](Local/RationalIdempotentContraction.lean) upgrades one congruence for a commuting idempotent to [exact commutation](Local/RationalIdempotentCommutation.lean).
[Integrality tests for two-by-two matrices](Matrices/RationalTwoByTwoIntegral.lean) certify the [quadratic basis and conjugation](Gram/RationalQuadraticIntegral.lean). The [quadratic trace pairing](Gram/RationalQuadraticTrace.lean) has diagonal entries 2 and 2c and off-diagonal entries 1.
[Stacking Gram matrices](Matrices/RationalTwoByTwoGram.lean) gives a [six-row frame](Gram/RationalQuadraticFrame.lean) for the [quadratic adjugate](Gram/RationalQuadraticAdjugate.lean). A four-square representation of 2c − 1 supplies the [bounded quadratic order](Gram/RationalQuadraticOrder.lean).
[Exponent reflection](Gram/RationalNegacyclicReflection.lean) defines [the involution](Gram/RationalNegacyclicStar.lean). The middle power gives [an imaginary unit](Gram/RationalNegacyclicImaginary.lean) in even dimension. Both tables have [integral entries](Gram/RationalNegacyclicIntegral.lean).
[Zero traces of nontrivial shifts](Gram/RationalNegacyclicTrace.lean) give [all pairings](Gram/RationalNegacyclicPairing.lean) and [the trace metric hI](Gram/RationalNegacyclicOrder.lean). Every positive even dimension supplies an integral order and an imaginary unit.
[Selecting the real basis](Gram/RationalTraceBoundedOrder.lean) from an imaginary unit gives exactly half the dimension. The same order supplies both trace metric bounds via its dual frame.
[The trace metric of a bounded order](Gram/RationalTraceOrderMetric.lean) is symmetric, positive with positive pivots and integral.
[Tensor discriminants](Gram/RationalTraceTensorDiscriminant.lean) multiply with the opposite dimensions as exponents. Two even dimensions give an explicit square.
For Gaussian matrices see [pullback forms](Gram/GaussianPullback.lean),
[scaling](Gram/GaussianPullbackScale.lean) and
[Bézout recovery](Matrices/GaussianBezout.lean).
[Integral image coordinates](Local/RationalIntegralProjection.lean) use
a [dual retraction](Local/RationalDualRetraction.lean) to impose
[divisibility in a column lattice](Local/RationalImageTest.lean).
The [identity metric](Matrices/RationalIdentityMetric.lean) gives a
[computed integral projection](Local/RationalSelectedProjection.lean)
for every rational matrix. The [rank bound](Local/RationalImageLattice.lean)
controls the cost of [adjusting lifts](Local/RationalLevelColumns.lean).
[Integral splitting](Local/RationalIntegralSplitting.lean) extends a
[kernel basis](Local/RationalKernelSplitting.lean) to a unimodular basis.
[Transport](Local/RationalSplitTransport.lean) and
[refinement](Local/RationalSplitRefinement.lean) retain integral coordinates.
[Two successive adaptations](Local/RationalAdaptedRefinement.lean)
construct the [three-block cut](Gram/RationalAdaptedCut.lean).
[Level lifts for that basis](Gram/RationalLevelCut.lean) preserve
the [full discriminant estimate](Gram/RationalPreparedCut.lean).
[Exceptional columns](Local/RationalExceptionalImage.lean) admit an
integral nonsingular minor. [Selecting its rows](Gram/RationalSelectedPairing.lean)
preserves scalar Gram matrices.
[Test transfer](Gram/RationalTestTransfer.lean) also handles full-width
Gram determinants. The [tested cut](Gram/RationalTestedCut.lean) reads
the required integral minor directly from the lift equations.
[Saturation](Local/RationalSaturation.lean) and a [rational congruence kernel](Local/RationalScaledKernel.lean) construct the [intersection lattice](Local/RationalImageIntersection.lean) used by the [common discriminant bound](Gram/RationalCommonLattice.lean).
The [projected cut](Gram/RationalProjectedCut.lean) uses identities modulo
the constraint rows to derive all three [estimates from an initial lift](Gram/RationalLiftedEstimates.lean).
[Selection](Gram/RationalSelectedDiagonal.lean) carries diagonal bounds to
the minor. [Hadamard's inequality](Gram/RationalHadamardCap.lean) then
handles the small family even when the tests have nonzero cross terms.
The [preimage of a lattice](Local/RationalLatticePreimage.lean) has index
dividing the target index. Its [coordinates](Local/RationalPreimageCoordinates.lean)
recover both the original argument and the quotient. See also the
[discriminant comparison](Gram/RationalPreimageCost.lean).
[Pair lattices](Gram/RationalPairLattice.lean) use a single positive
discriminant for both sides. The [frame computation](Gram/RationalFrameCost.lean)
bounds the loss by the squared index in the saturated frame lattice.
[Common kernel coordinates](Gram/RationalCommonSpan.lean) identify the
[projected spans](Gram/RationalSameKernel.lean) across two splittings.
[Pair gain](Gram/RationalCheckedGain.lean) accepts independently computed tail widths.
[Initial lifts](Gram/RationalLiftedSide.lean) give both sides of a
[paired cut](Gram/RationalJointCuts.lean). Its [gain](Gram/RationalJointGain.lean)
uses the computed pair discriminant.
[Lifted gain](Gram/RationalLiftedGain.lean) derives divisibility on the
[tail columns](Gram/RationalTailLevel.lean) from a
[bilinear identity modulo both constraints](Gram/RationalKernelDifference.lean)
and the same congruence used for the frame comparison.
For [equal maps](Gram/RationalDiagonalGain.lean) the complementary dimension
vanishes. A [row congruence](Gram/RationalMeetRows.lean) gives an extra
factor through the selected determinant. The [common label](Gram/RationalCommonLabel.lean)
uses the measured width of the common block.
The [diagonal construction](Gram/RationalDiagonalSide.lean) proves
[full width](Gram/RationalFullCut.lean) and propagates the index from
the [original row map](Gram/RationalLiftedMinor.lean).
[Pair labels](Gram/RationalPairLabels.lean) count full blocks in the cut.
A [zero term](Gram/RationalShortTests.lean) on either side of an equal pair
suffices for the [mixed label rule](Gram/RationalCutRates.lean).
The [near bounds](Gram/RationalNearGauges.lean) control both label and discriminant.
[Substitution](Gram/RationalPairSubst.lean) evaluates the [cut programs](Gram/RationalCutPrograms.lean)
for the [two rate tables](Matrices/RationalPairPrograms.lean).
[Frame comparisons](Gram/RationalCutEntries.lean) give [table inputs](Gram/RationalCutInputs.lean)
and [row gains](Gram/RationalProgramGains.lean). Clearing the [local size](Gram/RationalGaugeSize.lean)
of each term separately gives [pair witnesses](Gram/RationalProgramNorms.lean).
[Rank and nullity over a field](Matrices/RationalBlockRank.lean)
are multiples of its rational dimension. The [scan](Matrices/RationalBlockScan.lean)
uses [column selectors](Matrices/RationalBlockSelector.lean) and
[a pivot left inverse](Matrices/RationalBlockPivotLeft.lean) to
[extend a retraction](Matrices/RationalBlockUpdate.lean).
The [invariant](Matrices/RationalBlockInvariant.lean) tracks
[closure under the correction](Matrices/RationalBlockCorrection.lean),
[the fixed prefix](Matrices/RationalBlockPrefix.lean) and the trace.
Apply this to [equalizers](Matrices/RationalBlockEqualizer.lean) and the
[kernel projection](Matrices/RationalBlockKernel.lean) of a
[stack of field equations](Matrices/RationalBlockStack.lean). Its
[kernel intersection](Matrices/RationalStackedKernel.lean) determines the
[common width](Gram/RationalFieldCut.lean) and the
[two possible test regimes](Gram/RationalFieldTests.lean).
The [trace metric](Gram/RationalTraceTests.lean) contributes one factor of its determinant
per block in the [Gram formula](Gram/RationalFieldGram.lean). The [dual tests](Gram/RationalDualTests.lean)
reverse this [factor](Gram/RationalDualGram.lean).
[Removing its square](Gram/RationalTraceFactor.lean) gives the
[determinant bound](Gram/RationalDualBound.lean).
For the short case, [scalar diagonal blocks](Gram/RationalBlockDiagonalCap.lean)
bound the [dual lengths](Gram/RationalDualDiagonal.lean) using an
[inverse metric estimate](Gram/RationalInverseDiagonal.lean). The
[two estimates](Gram/RationalDualBudget.lean) apply to the
[computed side](Gram/RationalDualSide.lean) of the lattice comparison.
A [two-column pairing](Gram/RationalPairBlocks.lean) has an explicit
[determinant](Gram/RationalPairDet.lean). The [star norm product](Gram/RationalStarNormProduct.lean),
[opposite block](Gram/RationalPairColumns.lean) and [scale cancellation](Gram/RationalPairScale.lean)
recover the [field norm identity](Gram/RationalPairNorm.lean) from the entries.
The [star difference](Gram/RationalStarDifference.lean), [scaled square](Gram/RationalStarScale.lean)
and [zero product](Gram/RationalStarZero.lean) give the [two minor formulas](Gram/RationalPairMinors.lean).
[Block extraction](Gram/RationalPairCross.lean) and [trace cancellation](Gram/RationalPairRead.lean)
turn an [isometry calculation](Gram/RationalPairIsometry.lean) into
[the three entries](Gram/RationalPairMotion.lean).
A [trace isometry](Gram/RationalStarIsometry.lean) on a
[proportional pair](Gram/RationalPairProportional.lean) gives a unit.
[Reading a prescribed image](Gram/RationalCoordinateCofactor.lean)
instead gives the cofactor equation. The [coordinate](Gram/RationalPairCoordinate.lean),
[line criterion](Gram/RationalPairLine.lean) and [transported forms](Gram/RationalPairAction.lean)
give [both estimates](Gram/RationalPairCases.lean) directly from the action.
A [triangular completion](Gram/RationalTrailingMinor.lean) computes the
[trailing coordinate](Gram/RationalTrailingCoordinate.lean) norm. Applying the
[unit column](Gram/RationalTrailingColumn.lean) gives the
[scaled inverse solution](Gram/RationalTrailingSolution.lean). Two
[map identities](Gram/RationalTrailingAction.lean) transfer it to the
[frame estimate](Gram/RationalPairFrame.lean).
The [coupled factorization](Gram/RationalCoupledBlocks.lean) reduces to
[trailing columns](Gram/RationalCoupledTrailing.lean). Use the
[adjoint inverse](Gram/RationalAdjointInverse.lean), [last rows](Gram/RationalTrailingProduct.lean),
[star product](Gram/RationalCoupledStar.lean) and [scalar border](Gram/RationalCoupledScale.lean)
to relate the [inverse coordinate](Gram/RationalTrailingValue.lean)
and the [corner correction](Gram/RationalCoupledCorner.lean). This gives
[the norm as a rational determinant](Gram/RationalCoupledNorm.lean).
The [fixed star product](Gram/RationalStarFixed.lean) acts by
[repeated blocks](Gram/RationalRepeatedDet.lean). The
[integer square-root criterion](Gram/RationalIntegerRoot.lean) and
[restriction to the fixed part](Gram/RationalRealRestriction.lean) yield
[the exact term root](Gram/RationalFrameRoot.lean). Also see
[integral coupled matrices](Gram/RationalCoupledIntegral.lean) and
[positive normalized minors](Gram/RationalNormalizedMinor.lean).
A [basis adapted to conjugation](Gram/RationalRealBasis.lean) supplies the
projection. [Scaling the last rows](Gram/RationalScaledRows.lean) gives
divisibility and [an integral adjoint representative](Gram/RationalCoupledRepresentative.lean)
gives the [two computed frame invariants](Gram/RationalIntegralFrame.lean).
The [row difference](Gram/RationalStackDifference.lean),
[repeated metric](Gram/RationalTwoMetric.lean) and [moving rows](Gram/RationalMotionRows.lean)
identify the tests on [constrained lifts](Gram/RationalStackLift.lean) and give
[compatibility on the equalizer](Gram/RationalDualCompatibility.lean).
The [lifted rows](Gram/RationalDualLift.lean) use the two coordinate maps.
[Metric balance](Gram/RationalGraphRows.lean) gives an
[isometry](Gram/RationalGraphIsometry.lean) from a
[section](Gram/RationalGraphSection.lean), independently of the
[chosen lift](Gram/RationalGraphMap.lean). The [commutation identity](Gram/RationalGraphCommute.lean)
for [basis scalars](Gram/RationalGraphScalar.lean) gives a
[field-linear map](Gram/RationalGraphField.lean) with a
[formula on frame columns](Gram/RationalGraphAction.lean).
The [pairing correction](Gram/RationalGraphPairing.lean),
[coordinate exchange](Gram/RationalGraphExchange.lean), [subtraction](Gram/RationalGraphSubtract.lean)
and [signed stacks](Gram/RationalSignedStack.lean) compute the
[mixed pairing](Gram/RationalGraphDefect.lean), giving
[balance and the congruence identity](Gram/RationalGraphBalance.lean).
Changing the [right](Gram/RationalGraphChange.lean) and [left](Gram/RationalGraphPullback.lean)
coordinates through a [transition](Gram/RationalGraphRelation.lean) transports
the [hyperbolic pairing](Gram/RationalGraphBasis.lean) and
[ambient form](Gram/RationalGraphModel.lean) to
[both frame identities](Gram/RationalGraphFrames.lean).
The [target](Gram/RationalFrameTarget.lean), [residual](Gram/RationalFrameResidual.lean)
and [coordinate](Gram/RationalFrameReader.lean) of the image frame
give [the last summand](Gram/RationalLastSummand.lean) and the
[two frame equations](Gram/RationalFrameColumns.lean).
The [pullback](Gram/RationalFramePull.lean) and [last tests](Gram/RationalLastMotion.lean)
use inverse images. [Horizontal concatenation](Matrices/RationalBlockHcat.lean)
and [final blocks](Gram/RationalLastBlock.lean) give [linear tests](Gram/RationalMovingBlock.lean).
The [graph](Gram/RationalGraphLinearity.lean) and [products](Gram/RationalFrameField.lean)
preserve block linearity. [Removing the scale](Gram/RationalFrameScale.lean)
requires [integrality of evaluated rows](Gram/RationalFrameInteger.lean).
[Splitting the repeated metric](Gram/RationalTraceSplit.lean) computes
the [bordered trace](Gram/RationalTraceBorder.lean) and its
[nonsingularity](Gram/RationalTraceBorderDet.lean).
[Block linearity](Gram/RationalBorderLinear.lean) and
[trace symmetry](Gram/RationalTraceHermitian.lean) yield the
[Hermitian test pair](Gram/RationalMovingPair.lean).
[Transported columns](Gram/RationalFrameBlocks.lean) retain the block
structure used by the [graph determinant bounds](Gram/RationalGraphSizes.lean).
[Clearing the last rows](Gram/RationalTraceClearedVolume.lean) leaves the whole determinant on one side and puts the matching factor on the [section index](Gram/RationalTraceClearedIndex.lean).
[The weighted product](Gram/RationalTraceWeightedProduct.lean) retains the full determinant. [The mixed lift](Gram/RationalTraceWeightedChecks.lean) multiplies the term and column index by the same N^h.
[Diagonal lattice pairs](Gram/RationalTraceLatticeDiagonal.lean) use the stored trace similarity to compute the two frame models and keep the index tests on their original rows.
[Plane projections](Gram/RationalTraceIntegralCoordinates.lean) send integral columns to integral constraint rows and integral scaled negative rows, without an integrality test on the similarity.
[The inverse chart](Gram/RationalTracePlaneSeed.lean) selects the standard integral inclusions. [Transporting them](Gram/RationalTracePlaneTransport.lean) only needs integrality of their common preimage and of the inverse of each lift.
[Each pair](Gram/RationalTraceLatticeMotions.lean) now supplies one integral preimage. The two frame lifts supply the inverse matrices for [both projection estimates](Gram/RationalTraceSimilarityTests.lean).
[Extending a positive block](Gram/RationalTracePlaneExtension.lean) fixes the selected columns. The computed transport in each scan therefore supplies that preimage without a separate test.
[The correction](Gram/RationalTracePlaneCorrection.lean) comes from the last positive coordinate. [The extended action](Gram/RationalTracePositiveAction.lean) is linear over the field whenever the original positive block is linear.
[Two basis lifts](Gram/RationalTraceSourceLifts.lean) with equal residue codes supply both changes of metric and the complete reduction data. The first lift represents the residue.
[Integral changes of metric](Gram/RationalTransportBasis.lean) give integral basis changes when the transport has absolute determinant one. [One check on the positive block](Gram/RationalTracePlaneVolume.lean) suffices for both lifts.
The [source columns](Gram/RationalTraceSourceColumns.lean) and [cleared projection](Gram/RationalTraceSourceProjection.lean) determine the [product matrix](Gram/RationalTraceSourceProducts.lean) before the common change of basis.
[Frame congruence](Gram/RationalFrameCongruence.lean) lets the [two cut sizes](Gram/RationalTraceSourceSizes.lean) use any rationally equal product matrix, including the one obtained before transport.
[Full rank of the isotropic pair](Gram/RationalTraceSourceRank.lean) makes the [identity coordinate index](Gram/RationalFrameCoordinateIndex.lean) one, independently of the index of the frame in its saturation.
The [common term input](Gram/RationalTraceFixedIndices.lean) supplies the same index N^(2f) to both sides of every pair and to the individual norm tests.
The [projection of a source pair](Gram/RationalTraceSourceImages.lean) determines the [zero extensions](Gram/RationalTraceSourceMaps.lean) used in the [joint frame equations](Gram/RationalTraceSourceJoint.lean).
A [zero final block](Gram/RationalTraceSourceKernel.lean) puts the standard isotropic columns in the common kernel and lets the negative columns have the specified image.
[Integral image coordinates](Gram/RationalPaddedImage.lean) give sections and expansion coefficients at any width at least the rank, including zero.
The [two-block correction](Matrices/RationalJointCorrection.lean) computes the [transition matrices](Gram/RationalTraceSourceCorrection.lean) from a single image test for the joint kernel.
The [lift restrictions](Gram/RationalTraceLiftResidual.lean) determine all four corrections of the [weighted motion](Gram/RationalTraceMotionResidual.lean).
The [fixed negative row](Gram/RationalTraceNegativeTransport.lean) gives [integral moving tests](Gram/RationalTraceNegativeTests.lean) with the required [restriction after splitting](Gram/RationalTraceTestRestriction.lean).
The [graph from the product](Gram/RationalTraceGeometryGraph.lean) validates the [stored test rows](Gram/RationalTraceStoredTests.lean) before the lift comparisons.
[Intersecting the kernels](Matrices/RationalKernelIntersections.lean) makes [both negative coordinates](Gram/RationalTraceCommonNegative.lean) vanish, so the two lifts can use a [single projection](Gram/RationalTraceCommonProjection.lean).
The [graph of a map on a kernel](Matrices/RationalGraphKernel.lean) realizes the map as the first block and [preserves the equations after further tests](Matrices/RationalGraphAgreement.lean).
The [integral rows](Gram/RationalTraceKernelRows.lean) recover the positive coordinates on the original negative kernel and [factor the chart](Gram/RationalTraceKernelChart.lean) there.
The [retained metric](Gram/RationalTraceKernelMetric.lean) is positive and gives a [field-linear left inverse](Gram/RationalTraceKernelInverse.lean), completing the [shared projection](Gram/RationalTraceKernelProjection.lean).
An [integral section](Gram/RationalTraceKernelSection.lean) embeds the retained coordinates in the ambient lattice. The [original chart](Gram/RationalTraceKernelEmbedding.lean) sends it to the positive inclusion.
The [constraint projection](Gram/RationalTraceConstraintProjection.lean) kills the standard columns and stays fixed under the common transport.
The [frame images](Gram/RationalTraceFrameImages.lean) compute the projected positive columns and generators with one rank bound.
[Middle recovery](Gram/RationalTraceMiddleRecovery.lean) and [dual cancellation](Gram/RationalTraceDualColumns.lean) give the [decomposition on the kernel](Gram/RationalTraceKernelDecomposition.lean).
[Integral generator rows](Gram/RationalTraceLevelCoordinates.lean) give the [level identity for transported frames](Gram/RationalTraceMotionCoordinates.lean) on the common kernel.
The [metric and retraction](Gram/RationalTraceGraphProjection.lean) pass to the [graph lift](Gram/RationalTraceGraphLift.lean), whose [restricted equations](Gram/RationalTraceGraphMotion.lean) follow from the frame rank bound and the shared projection.
[Projecting a graph lift](Gram/RationalTraceGraphTail.lean) returns the original integral tail and leaves the cut unchanged.
The [graph volume](Gram/RationalTraceGraphVolume.lean) and [lift checks](Gram/RationalTraceGraphChecks.lean) yield [both sides](Gram/RationalTraceGraphDiagram.lean) and commute with [reading a row](Gram/RationalTraceGraphRead.lean).
[Source tests](Gram/RationalTraceGraphSource.lean) compute the graph corrections. [Projected tails](Gram/RationalTraceGraphRank.lean) and the [original comparison](Gram/RationalTraceGraphComparison.lean) give the [mixed rank estimate](Gram/RationalTraceGraphMixed.lean).
The [graph program](Gram/RationalTraceGraphProgram.lean) uses the projected rank bounds in both scans. [Padding the test matrix](Gram/RationalTraceGraphIndex.lean) preserves the original diagonal index certificate.
[Removing the modulus](Matrices/RationalTransitionImage.lean) and [splitting the kernel](Matrices/RationalJointKernel.lean) reduce a transition to a [displacement in the frame pair](Gram/RationalTraceTransitionBridge.lean) via a [common representative](Gram/RationalTraceTransitionRepresentative.lean).
The [joint projection](Gram/RationalTraceJointProjection.lean) retains the constraint and the negative coordinate. Its [level equation](Gram/RationalTraceJointCoordinates.lean) holds with one generator slot per standard column.
[Constrained sections](Gram/RationalGraphColumns.lean) lift arbitrary columns through [both projections of a weighted frame](Gram/RationalTraceSectionColumns.lean).
The [common tests](Gram/RationalTraceCommonTests.lean) force the [original coordinates](Gram/RationalTraceSectionRead.lean) of the [second lift](Gram/RationalTraceCommonSection.lean) to agree with the input and the first action on it.
[Recover representatives](Gram/RationalTraceReadRepresentative.lean) from their original coordinates up to explicit standard columns.
[Standard columns](Gram/RationalTraceStandardRead.lean) preserve the original coordinates. [Reading a motion](Gram/RationalTraceReadMotion.lean) uses the joint projection kernel to recover the output.
[Removing the common transport](Gram/RationalTraceUntransport.lean) recovers [both displacements](Gram/RationalTraceReadDisplacements.lean) from the read of the second frame.
The [transition image test](Gram/RationalTraceJointTransition.lean) follows from the weighted frame data in either direction for the joint projection.
[Matching the widths](Gram/RationalTraceTransitionWidths.lean) lets [two frame sections](Gram/RationalTraceFrameTransitions.lean) solve [both stored transitions](Gram/RationalTraceLatticeTransitions.lean) under the joint image rank bounds.
[The two cell allowances](Gram/RationalTraceCellWidths.lean) suffice whenever both cell ranks dominate the number of hyperbolic pairs.
[Prescribed kernel tails](Local/RationalTailRank.lean) bound rank, while [full column rank](Local/RationalFullColumnKernel.lean) forces disjointness. [Isotropic intersections](Gram/RationalTraceIntersection.lean) distinguish the original and reduced pairs.
[Clearing the last columns](Determinants/RationalBorderedColumns.lean) factors the determinant. A [scaled isometry](Gram/RationalBorderedIsometry.lean) contributes exactly the scale raised to the border width.
[Restricting the initial summand](Matrices/RationalBorderRestriction.lean) preserves the final column relation and yields the [exact subframe minor](Gram/RationalRestrictedMinor.lean).
[Kernel columns](Matrices/RationalKernelColumns.lean) clear the middle coordinates of [shared frame columns](Gram/RationalSharedFrameProducts.lean) without altering the product.
[The retained determinant](Gram/RationalSharedSubframe.lean) gives [both minor normalizations](Gram/RationalSubframeNormalization.lean) under the shared column and isometry conditions.
[A split kernel](Gram/RationalCoupledKernel.lean) makes the [coupled term](Gram/RationalSharedFrameTerm.lean) vanish when the two frames share their final directions.
[A lower cell](Gram/RationalTraceLowerCell.lean) supplies the source tests from the original leading minor, the two shared families and the identification of the retained products.
[Changing split bases](Gram/RationalFrameBasisChange.lean) preserves the coordinate determinant magnitude. The [index product](Gram/RationalFrameIndexProduct.lean) separates column selection from saturation.
[Reading the column index](Gram/RationalColumnIndexReader.lean) permits any split integral coordinate map. [Rectangular direct sums](Local/RationalImageDirectSum.lean) combine two such maps and their sections.
[Separate row maps](Gram/RationalSeparatedIndex.lean) determine both selection indices. [Left inverses and a rational span](Gram/RationalSeparatedRanks.lean) suffice for all the ranks.
[Leading minors](Gram/RationalMinorReader.lean) invert the selected columns of the [opposite frame products](Gram/RationalFrameProductRows.lean), giving the [retained list index](Gram/RationalIsotropicListIndex.lean).
[Recovering two lists](Matrices/RationalTailSelection.lean) and [projecting away rational columns](Gram/RationalSaturationProjection.lean) give a computable projection onto a complement of their shared span.
[Common isotropic tails](Gram/RationalSharedListProjection.lean) determine a projection that preserves both product maps. The [paired list index](Gram/RationalSharedListIndex.lean) uses this projection directly.
[Extending a splitting](Gram/RationalSplitExtension.lean) clears the remaining cross term. [Split presentations](Gram/RationalIndexPresentation.lean) compute the rank and saturation index from the middle matrix.
[Reconstructing the generators](Gram/RationalSplitProjection.lean) gives a split presentation. [Removing a direct summand](Gram/RationalRemovalIndex.lean) preserves the saturation index.
[Saturated spans](Gram/RationalSaturatedSpan.lean) inside a split first block yield the [original torsion factor](Gram/RationalSharedListTorsion.lean) for paired lists.
[Standard columns](Gram/RationalTraceStandardSection.lean) have an integral left inverse. The [inclusion frame](Gram/RationalTraceInclusionFrame.lean) gives the [retained index in source coordinates](Gram/RationalTraceSourceTorsion.lean).
[Tail coordinates in a kernel](Matrices/RationalTailKernel.lean) determine its [image rank](Gram/RationalKernelSpanRank.lean) and the [dimension of the shared space](Gram/RationalSharedListRank.lean).
[Removing isotropic components](Gram/RationalRemovalGram.lean) preserves the form on the orthogonal space and [both bordered comparisons](Gram/RationalRemovalBorder.lean).
[Matrix borders](Gram/RationalBorderForm.lean) in the [Jacobi calculation](Local/RationalLocalJacobi.lean) admit [stabilization of the absolute determinant](Gram/RationalStabilizedBorder.lean).
[Dual columns](Gram/RationalReaderDual.lean) recover a prescribed reader. [Permuting the rows](Gram/RationalStabilizedRows.lean) reduces the [stabilized pairing determinant](Gram/RationalStabilizedPairing.lean) to the original pairing.
[Bordered Jacobi](Gram/RationalBorderBound.lean) retains the ambient determinant in the [exact identity after retraction](Gram/RationalRetractedIdentity.lean).
[Completing a split injection](Local/RationalSplitCompletion.lean) supplies an [integral basis and inverse with an inserted border](Gram/RationalBorderCompletion.lean).
[The joint kernel](Gram/RationalJointComplement.lean) gives the [bordered Jacobi identity with a computed integral complement](Gram/RationalRetractedJacobi.lean).
[The bordered inverse](Gram/RationalBorderReader.lean) gives [positivity of the section index](Gram/RationalRetractedSection.lean) for the integral Jacobi identity.
[The section index](Gram/RationalSectionIndex.lean) factors as the retained lattice index times the pairing of a saturated basis with the section.
[Transport to the saturated basis](Gram/RationalSaturationSpan.lean) gives [the trace section formula for redundant field generators](Gram/RationalTraceSpanIndex.lean).
[Cancellation of discriminant powers](Gram/RationalJacobiScale.lean) yields [the bordered Jacobi formula for a trace metric](Gram/RationalTraceJacobi.lean).
[Spanning matrices](Gram/RationalRemovalSpan.lean) recover the generators after [selecting and projecting](Gram/RationalProjectedSelection.lean) in either order.
[The common basis and retained lists](Gram/RationalSharedListSpan.lean) span the original pair and yield [its retracted determinant formula](Gram/RationalTraceListJacobi.lean).
[The two frame row maps](Gram/RationalSharedListRows.lean) imply the orthogonality equations for the common basis, selected columns and last pair.
[Transporting the first row equation](Gram/RationalFrameRowTransport.lean) and [field linearity of the complete pair](Gram/RationalTraceSourceField.lean) give [the reduced determinant for a source isometry](Gram/RationalTraceSourceJacobi.lean).
[Pairing in split coordinates](Gram/RationalChartPairRows.lean) gives [the trace lattice row equation](Gram/RationalTraceFrameRows.lean) with the scale on the last block already included.
[Pairings on rectangular direct sums](Gram/RationalDirectPairing.lean) give [orthonormal signed selections](Gram/RationalSignedHalves.lean) for two lists followed by two final blocks.
[The repeated border](Gram/RationalHalfBorder.lean) supplies [a determinant square](Gram/RationalPairedBorderSquare.lean) on [the retained subframes](Gram/RationalListHalves.lean).
[The mixed product equation](Gram/RationalProductPairing.lean) and [cancellation on the first frame](Gram/RationalRetainedSelf.lean) use only the original row relation and the first frame.
[Restriction of the weight](Gram/RationalWeightRestriction.lean) gives [the trace pairing on both retained frames](Gram/RationalTraceRetainedWeight.lean).
[Trace and border volumes](Gram/RationalTraceRetainedVolume.lean) yield [the absolute determinant of the bordered lists](Gram/RationalTraceListBorder.lean).
[Integrality of the source product](Gram/RationalTraceSourceIntegral.lean) and [the isometry of the final coordinates](Gram/RationalSharedLastIsometry.lean) supply the arithmetic for the shared minor.
[The positive index bound](Gram/RationalJacobiLimit.lean) and [Jacobi on the trace lattice](Gram/RationalTraceLatticeJacobi.lean) evaluate the reduced determinant in the shared final column case.
[Pairing on a retracted span](Gram/RationalRetractedPairing.lean) extends orthogonality to both complete lists in the trace Jacobi formula.
[Frame evaluation](Gram/RationalFrameEvaluation.lean) and [the border correction](Gram/RationalFrameCorrection.lean) read both constraints and the negative coordinates of a complementary lift.
[Restriction to the kernel](Gram/RationalSplitKernel.lean) identifies the [reduced Gram matrix](Gram/RationalReducedExchange.lean) with the form on exchanged coordinates.
[Source widths](Gram/RationalTraceSourceWidth.lean) and [the trace lattice lift](Gram/RationalTracePlaneLift.lean) return the unweighted kernel and the exchanged Gram matrix.
[Transferring the determinant identity](Gram/RationalJacobiTransfer.lean) gives the [integral lift estimate](Gram/RationalTraceLiftLimit.lean) in the original coordinates.
[Action of a bounded lift](Gram/RationalTracePlaneAction.lean) gives the [trace program action](Gram/RationalTracePlaneProgram.lean) for the same plane columns.
[Graph volume from a bounded section](Gram/RationalTraceBoundGraph.lean) yields the [trace plane volume](Gram/RationalTracePlaneVolumeBound.lean) after clearing both numerical inputs.
[Action on a shared summand](Gram/RationalSharedAction.lean) gives [dependence of the two tests](Gram/RationalPairDependence.lean) and the [zero norm identity](Gram/RationalSharedSizes.lean) for any minor.
[Sizes of the plane action](Gram/RationalTracePlaneSizes.lean) and [lift checks](Gram/RationalTracePlaneChecks.lean) use the same section and the cleared leading minor.
[Integral plane tests](Gram/RationalTracePlaneTests.lean) yield the [restricted equations](Gram/RationalTracePlaneMotion.lean) and the [complete lift check on the original source](Gram/RationalTracePlaneSource.lean).
[Generator rank from the reverse tail](Gram/RationalTracePlaneRank.lean) bounds the width of the same lift by the retained rank.
[Integral pulled columns](Gram/RationalTracePulledIntegral.lean) suffice for the Jacobi calculation even with rational positive transport.
[Index congruence for redundant columns](Gram/RationalFrameIndexCongruence.lean) identifies the [transported source index](Gram/RationalTraceSourceIndex.lean). [Reducing a product index](Gram/RationalTraceBoundIndex.lean) preserves the lift bound.
[The complementary section at the original frame index](Gram/RationalTraceCellSection.lean) yields [cell lift checks](Gram/RationalTraceCellChecks.lean) with the fixed clearing power.
[Sections of trace actions](Gram/RationalTraceActionSection.lean) supply the [opposite transitions](Gram/RationalTraceFrameTransitions.lean) for independently chosen frame sections.
[Comparing independent sections](Gram/RationalTraceSectionComparison.lean) uses the [pairing difference](Gram/RationalTraceWeightedDifference.lean) for arbitrary solutions of the two graph equations.
[Mixed ranks for two sections](Gram/RationalTraceSectionMixed.lean) use the two [stored section programs](Gram/RationalTraceSectionProgram.lean) at the same scan address.
[Joint equations for two sections](Gram/RationalTraceSectionJoint.lean) follow from the stored projection, rank allowances and two action equations.
[The mixed rank estimate](Gram/RationalTraceSectionRank.lean) combines the two individual lift checks without a separate joint lift assumption.
[Stored generator counts](Gram/RationalTraceCellCount.lean) agree with the projected rank when the reverse shared tail supplies the cell bound.
[Weighted and complementary sections](Gram/RationalTraceSectionReady.lean) share an action formula and [respect equality of stored codes](Gram/RationalTraceSectionCodes.lean).
[Actions from the selected sections](Gram/RationalTraceSelectedActions.lean) determine the [mixed rank comparison at both source indices](Gram/RationalTraceSelectedRank.lean).
[Full product cells](Gram/RationalTraceFullCell.lean) and [cells with shared columns](Gram/RationalTraceSharedCell.lean) supply the same section checks from the original frame data.
[The four cell pairings](Gram/RationalTraceCellChoices.lean) give a [mixed rank estimate with both choices made inside iPRA](Gram/RationalTraceSelectedCells.lean).
[The shared cell calculation](Gram/RationalTraceSharedCell.lean) computes both tails and the final block using two image tests on the forward action and the leading minor of the original product.
[The cut rank](Gram/RationalTraceRankSection.lean) selects the full section above the number of pairs and the complementary section at or below it.
[Both section identities](Gram/RationalTraceRankCells.lean) follow from [the two product cases](Gram/RationalTraceRankCell.lean) and the common metric.
[The two programs](Gram/RationalTraceRankPrograms.lean) and [their row proof](Gram/RationalTraceRankRows.lean) use the original term addresses, with no separate section inputs.
[Reversing the common columns](Gram/RationalSharedTailReversal.lean) reduces the [standard plane tests](Gram/RationalTraceSharedTails.lean) to the standard tail and the final block.
[Restriction to the leading columns](Gram/RationalLeadingPairing.lean) preserves a split left weight. [Swapping the frames](Gram/RationalWeightedSwap.lean) preserves nonvanishing for a nonsingular weight.
[One nonzero leading minor](Gram/RationalOppositeMinor.lean) suffices for the two trace products in the [lattice Jacobi formula](Gram/RationalTraceLatticeJacobi.lean).
[The original product](Gram/RationalTraceSourceMinor.lean) determines the [minor and common column tests](Gram/RationalMinorCongruence.lean) before positive transport.
[Columns adapted to a flag](Matrices/RationalTailFlag.lean) supply the two image tests from [equalities on the original action](Gram/RationalTraceSourceFlags.lean).
[Forward images](Gram/RationalForwardLastIsometry.lean) preserve the last form. This proves [invertibility of the final flag coefficient](Gram/RationalTraceFlagLast.lean).
[Changing the weight on the last block](Gram/RationalSignedAdjoint.lean) transfers a column equation to the trace adjoint. [Shared final columns](Gram/RationalSharedAdjointTerm.lean) force the full coupled term to vanish.
[Vanishing on the original product](Gram/RationalTraceSourceVanishing.lean) holds at any split width with a shared final block.
[The left annihilator](Matrices/RationalImageAnnihilator.lean) of an arbitrary matrix detects image membership. [Successive column blocks](Matrices/RationalTailAnnihilator.lean) combine into one image test.
[Flag induction](Matrices/RationalFlagBlocks.lean) joins successive occurrences. [The forward flag tests](Gram/RationalTraceFlagSteps.lean) follow at the cut width, including an empty isotropic tail.
[Common columns](Matrices/RationalFlagOccurrence.lean) have prescribed leading coefficients exactly when their discrepancy belongs to the span of the prefixes. [A kernel comparison](Matrices/RationalFlagAgreement.lean) propagates these coefficients by one block.
[Bounded propagation](Matrices/RationalFlagClimb.lean) starts from one image test. [The shared rank criterion](Gram/RationalTraceFlagRank.lean) uses the comparisons for the whole action, independently of the cut.
[Equality of the leading Gram matrices](Gram/RationalTraceFlagGram.lean) holds at every position under the flag comparisons. [Positive definite Gram matrices](Gram/RationalEqualGramKernel.lean) determine the kernel of a column family.
[Nonzero field rows](Matrices/RationalFieldRowInverse.lean) have a computed right inverse. [The shared rank calculation](Gram/RationalTraceCommonRank.lean) can start from a common family with at least one nonzero leading row.
[Joint prefix independence](Matrices/RationalPrefixKernel.lean) rules out earlier relations. [A new relation](Matrices/RationalPrefixCollision.lean) then has at least one nonzero leading coefficient.
[The field kernel projection](Matrices/RationalFieldKernelProjection.lean) witnesses a failure of rational independence. [The first such failure](Matrices/RationalFieldPrefixCollision.lean) supplies a pair with a field-linear leading row.
[Two kernel tests](Gram/RationalTraceCollisionRank.lean) supply the common family for a shared cell. [The prefix search](Matrices/RationalPrefixSearch.lean) locates the first failed test or returns the full block count.
[The cut rank](Gram/RationalTraceCutSearch.lean) is computed on the original action. [The reversed flag equations](Gram/RationalTraceFlagReverse.lean) follow from the trace metric before any leading minor test.
[Shortening a common family](Matrices/RationalFlagSupport.lean) gives [disjointness at the trace cut](Gram/RationalTraceFlagSupport.lean) even when the moving side uses all its columns.
[Prefix transport](Matrices/RationalPrefixTransport.lean) and [inverse frame relations](Gram/RationalTraceCutPull.lean) give disjointness before the cut and one simultaneous solution for the entire remaining block.
[Chart coordinates](Gram/RationalChartKernelSpan.lean) recover an expansion in the first frame for [orthogonal columns of the second](Gram/RationalFrameOrthogonalKernel.lean).
[Weighted coordinates](Gram/RationalWeightedFrameExpansion.lean) give the [trace frame expansion](Gram/RationalTraceProductSpan.lean). A [product kernel](Gram/RationalProductKernel.lean) would contradict independence at the upper cut, proving [nonvanishing of the full determinant](Gram/RationalTraceFullDeterminant.lean).
[Tail orthogonality](Gram/RationalTailOrthogonality.lean) extends the [initial vanishing from a minor kernel](Gram/RationalTraceMinorOrthogonality.lean) when the other list pairs to zero.
[Initial columns of a bordered frame](Gram/RationalBorderPrefixKernel.lean) and [the two trace pairings](Gram/RationalTracePrefixPairing.lean) prove [nonvanishing of the shared leading determinant](Gram/RationalTraceSharedDeterminant.lean) at the computed cut.
[The computed cut and size](Gram/RationalTraceSearchCell.lean) supply [both cells of a mixed row](Gram/RationalTraceSearchCells.lean) using the source geometry and the flag comparisons in the shared range.
[The search at every retained pair](Gram/RationalTraceSearchRows.lean) uses both original matrices and the same trace order throughout the scan.
[Trace tests](Matrices/RationalTraceTests.lean) separate rectangular matrices. [Common shears](Matrices/RationalFlagShear.lean) realize the tests on successive flag blocks.
[Trace agreement](Matrices/RationalFlagTraceAgreement.lean) follows from [equality modulo the integers on common shears](Matrices/RationalFlagCharacter.lean) by testing a rational multiple. It implies the flag comparison.
[One field-linear trace test](Matrices/RationalFieldTraceTest.lean) reads the rank of a difference. [Field-linear annihilators](Matrices/RationalFieldAnnihilator.lean) preserve all rational tests of the same columns.
[Changing the two projections](Matrices/RationalFlagProjectionChange.lean) preserves the flag test and allows [field-linear blocks](Matrices/RationalFieldFlagBlocks.lean) throughout the shear calculation.
[Field-linear shears](Matrices/RationalFlagFieldShear.lean) use the [retraction of the projected difference](Matrices/RationalFlagFieldTest.lean) to give [one character test per position](Matrices/RationalFlagFieldCharacter.lean).
[The list of scalar tests](Matrices/RationalFieldFlagComparisons.lean) supplies [all comparisons for the original trace action](Gram/RationalTraceCharacterTests.lean).
[Cayley transforms](Matrices/RationalCayley.lean) preserve a form on taking a right inverse. [Square-zero maps with isotropic image](Matrices/RationalCayleySquareZero.lean) give this inverse explicitly.
[Metric adjoints](Matrices/RationalCayleyAdjoint.lean) and [scaling by one half](Matrices/RationalCayleyShear.lean) extend a shear to an isometry with the prescribed action on the orthogonal complement of its image.
[Factoring the shear](Matrices/RationalCayleyFactor.lean) computes its action through either image. [The transformation over a trace form](Matrices/RationalCayleyBlocks.lean) respects the coefficient algebra.
[Shorter perpendicular lists](Gram/RationalPerpendicularColumns.lean) give [one isometry acting on two flags](Gram/RationalCayleyAction.lean).
[Flag isometries over a trace form](Gram/RationalFlagIsometry.lean) realize the [scalar tests from character agreement](Gram/RationalFlagMotionCharacters.lean).
[Perpendicularity for the standard lattice](Gram/RationalFlagPerpendicular.lean) passes to [both lists in a pulled-back metric](Gram/RationalPerpendicularTransport.lean).
[The pulled-back Hermitian form](Gram/RationalFlagPullback.lean) gives the [mixed rank criterion from agreement on isometries](Gram/RationalTraceFlagMotion.lean).
[Scaling a flag test to one half](Matrices/RationalFlagSign.lean) reduces a character discrepancy to a sign change.
[Cancellation for a contribution equal to its negative](Gram/RationalFlagSignTwist.lean) suffices for all the scalar tests in a retained trace cell.
[Sign-reversing permutations of matrix sums](Matrices/RationalSignPermutation.lean) give the [sign condition on flag motions](Gram/RationalFlagReversal.lean).
[Nonzero contributions in a filtered pair](Matrices/RationalPairContributions.lean) allow [sign cancellation in the trace cell](Gram/RationalTraceSignCell.lean).
[The two sign tests](Gram/RationalTraceSignCells.lean) give [the scalar character conditions throughout the mixed scan](Gram/RationalTraceSignRows.lean).
[Signed cyclic shifts](Gram/RationalNegacyclicIsometry.lean) act on [weighted correlations](Gram/RationalNegacyclicCorrelation.lean) with a sign change at half a period.
[Products of phase columns](Gram/RationalPhaseProducts.lean) give [flag cancellation for a sum of correlations](Gram/RationalFlagPhaseSamples.lean).
[The field probe bit](Matrices/RationalFlagProbeBit.lean) and [first failed position](Matrices/RationalFlagProbeSearch.lean) reduce [flag cancellation to one position](Gram/RationalFlagFirstFailure.lean).
[One sampled sign test](Gram/RationalFlagSelectedSign.lean) suffices for each contributing matrix in [the mixed cell](Gram/RationalTraceSignCell.lean).
[Canonical matrix sums](Matrices/RationalMatrixSumCanonical.lean) give [exact cancellation within each output and label](Matrices/RationalGroupedCancellation.lean).
[A matrix screen](Matrices/RationalMatrixScreen.lean) restricts [trace contributions to agreeing flags](Gram/RationalTraceScreen.lean).
[Read a screened motion](Gram/RationalTraceScreenRead.lean) and [compute the rank, term and minor from its own input](Gram/RationalTraceScreenCut.lean).
[Common order values](Gram/RationalTraceScreenValues.lean) verify [both cuts](Gram/RationalTraceScreenCells.lean) at [every screened pair](Gram/RationalTraceScreenRows.lean).
[Exact codes of matrix products](Matrices/RationalMatrixProductCode.lean) can serve as [bounded pair labels](Matrices/RationalPairKeyLabels.lean).
[Action labels](Gram/RationalTraceScreenKey.lean) use the [section at the computed rank](Gram/RationalTraceScreenMotion.lean). [Both mask rules](Matrices/RationalPairKeyScan.lean) apply directly to the pair scan.
[The mixed rank search](Gram/RationalTraceScreenLabelRows.lean) for these labels and screened amplitudes needs only the original source geometry.
[The diagonal scan](Gram/RationalTraceScreenSameRows.lean) supplies two positive terms, identical action codes and both cut searches before the lattice and index tests.
[Per-term geometry](Gram/RationalTraceScreenTerms.lean) supplies [source geometry for every retained pair](Gram/RationalTraceScreenRetained.lean) on either mask. Entries of zero amplitude need no checks.
[The mixed search](Gram/RationalTraceScreenMixedTerms.lean) follows for the entire list. A [positive term](Gram/RationalTracePositiveSearch.lean) forces the full product, giving [both diagonal lattice tests](Gram/RationalTraceScreenDiagonalData.lean) with the first action.
[The diagonal row proof](Gram/RationalTraceScreenIndexRows.lean) installs [the first action](Gram/RationalTraceScreenInstall.lean) and reduces the scan to the two index checks, given the term tests and the common arithmetic data.
[The two test blocks](Gram/RationalTraceSourceTests.lean) are the integral projection applied to the motion and the projection itself. [Both forms of index certificate](Gram/RationalTraceProjectionIndex.lean) transfer along this identity.
[The projected index tests](Gram/RationalTraceScreenProjectionRows.lean) supply the original checks over the complete diagonal scan.
[A row certificate](Gram/RationalTraceProjectionResidue.lean) transfers to every integral motion with the same matrix residue at a multiple of the modulus.
[One congruence per enabled output](Gram/RationalTraceScreenRepresentatives.lean) supplies [both indices throughout the scan](Gram/RationalTraceScreenCertificateRows.lean). [Direct witnesses](Gram/RationalTraceScreenIndexSource.lean) are also accepted.
[Cancellation before grouping](Matrices/RationalScreenTotal.lean) recovers the code of the [original total at an output](Gram/RationalTraceScreenTotal.lean) without any assumption that the action label is preserved.
[Redistribute a matrix sum](Matrices/RationalMatrixRedistribution.lean) while preserving each column total. [Ruling out nonzero rows](Matrices/RationalMatrixVanish.lean) suffices to cancel the new sum.
[Adapted rows](Gram/RationalTraceScreenAdapted.lean) use the [first failed character test](Gram/RationalTraceScreenSign.lean) of a [discarded term](Gram/RationalTraceScreenDiscarded.lean). [Redistribution](Gram/RationalTraceScreenRedistribution.lean) then gives the original output total.
[Rational weights](Matrices/RationalMatrixWeights.lean) with [equal column sums](Matrices/RationalMatrixWeightBalance.lean) allow a [change of trace weights](Gram/RationalTraceScreenWeights.lean).
[Cancellation on the support](Matrices/RationalGroupVanish.lean) applies to [groups of discarded trace terms](Gram/RationalTraceScreenGroupSigns.lean) without choosing representatives.
[Agreement of the approximations](Matrices/RationalFamilyAgreement.lean) preserves the Gram code of their defects. [Cutoff transfer](Matrices/RationalOrbitCutoffAgreement.lean) applies to [trace partitions](Gram/RationalTraceScreenCutoff.lean).
[Local permutations](Matrices/RationalGroupReversal.lean) give [the sign law at a failed probe](Gram/RationalFlagFiberAction.lean). [The partition test](Gram/RationalTraceScreenGroupActions.lean) only checks the motion inside its group.
[Weighted sign changes](Matrices/RationalWeightReversal.lean) use only [nonzero weights](Matrices/RationalWeightSupport.lean). [The permutation on the support](Matrices/RationalWeightedPermutation.lean) cancels [phase correlations](Gram/RationalPhaseWeightedMoves.lean) under a common isometry with a relative half turn.
[Filtering the weights](Matrices/RationalOmittedWeights.lean) gives a [weighted representation of the discarded rows](Matrices/RationalOmittedRows.lean) with the same column samples.
[Weighted flag actions](Gram/RationalFlagWeightedAction.lean) cancel [adapted trace rows](Gram/RationalTraceScreenPhaseAction.lean) using linear isometries alone.
[Balance the discarded weights](Gram/RationalTraceScreenPhaseTotal.lean) at each sample to [transfer the raw cutoff](Gram/RationalTraceScreenPhaseCutoff.lean) across different lists of motions.
[Assigning each weight to a row](Matrices/RationalRoutedWeights.lean) proves scalar balance if all destinations are in range and the second screen drops only zero contributions.
[Representatives of the key and test bit](Matrices/RationalWeightRepresentatives.lean) give [phase programs](Gram/RationalTraceScreenPhasePrograms.lean) with automatic balance.
[The finite inverse argument](../RationalArithmetic/FiniteSums/Reindexing/RationalFiberInverse.lean) lets both cancellation proofs check just the forward map and a left inverse on the relevant indices.
[Cyclic changes of sample](Gram/RationalPhaseCyclicMoves.lean) require weight preservation and phase transport only along the forward shift.
[Preserve one class](Matrices/RationalWeightTransfer.lean) across two samples and compare its discarded weights to [preserve the collected weight](Matrices/RationalWeightClassSum.lean).
[Recover an original contributor](Matrices/RationalWeightWitness.lean) at each nonzero collected weight and [check cyclic translations there](Gram/RationalPhaseClassMoves.lean).
[Reduce arbitrary exponents](Gram/RationalNegacyclicPeriod.lean) and [transport phased columns](Gram/RationalNegacyclicColumns.lean) using the [isometry of every shift](Gram/RationalNegacyclicRotations.lean).
[Attach linear phases to matrix samples](Gram/RationalPhaseFrequencies.lean) and reduce the relative sign to a half-period difference of frequency increments.
[Compute the phase action](Gram/RationalPhaseDyadic.lean) with [explicit displacement and increment programs](Gram/RationalPhaseDyadicPrograms.lean) for distinct frequencies on a dyadic grid.
[Cancel a collected row](Gram/RationalPhaseDyadicClasses.lean) by testing the computed shift at original contributors.
[Sum weights across rows](Matrices/RationalWeightAggregate.lean) and [transfer discarded terms between samples](Matrices/RationalOmittedPermutation.lean) using a left inverse on the discarded indices.
[Compute weighted phase rows](Gram/RationalPhaseRows.lean) on [output-dependent dyadic grids](Gram/RationalPhaseDyadicTable.lean) and [cancel their omitted sum](Gram/RationalPhaseDyadicExchange.lean) by simultaneous row and sample changes.
[Transfer the orbit cutoff estimate](Gram/RationalTraceScreenDyadic.lean) by a joint permutation of samples and discarded rows.
[Bound a selected matrix sum](Matrices/RationalFamilyCutoff.lean) from the rational squared norms and [apply it to compression errors](Matrices/RationalOrbitPointwise.lean).
[The guarded list on the paired matrix group](Matrices/RationalOrbitMatrixList.lean) has zero first pairing at every place.
[Permutation matrices select rows](Matrices/RationalPermutationMatrix.lean), [compose by reindexing](Matrices/RationalPermutationComposition.lean) and [preserve the identity metric](Matrices/RationalPermutationIsometry.lean).
[Act on several copies of a function space](Matrices/RationalRegularPermutation.lean) by applying the same permutation in every block.

For a permutation of N ≥ 1 indices repeated on m copies,
[the transpose of the action is a right inverse](Matrices/RationalRegularCoisometry.lean).
The equation UUᵀ = I holds even for m = 0.

[The paired residue matrix group acts isometrically](Matrices/RationalRegularMatrixGroup.lean) by reading inverse translates.
[Simultaneous reindexing detects commutation](Matrices/RationalPermutationCommutation.lean). [Restrict operators to the image of a commuting projector](Matrices/RationalInvariantSubspace.lean) with the induced metric.
[Select a basis from a projector’s own columns](Matrices/RationalIdempotentBasis.lean) and [carry a whole action to its image](Matrices/RationalInvariantAction.lean).
[Interchange the factors in det(I + XY)](Matrices/RationalSylvesterDeterminant.lean).
For an idempotent Q and a common positive c, [recover equality of traces
from equality of det(I + cQ)](Matrices/RationalIdempotentDeterminant.lean).
[Find a rank plateau](Matrices/RationalRankPlateau.lean) in a nested family of m-row
matrices by testing indices through m. Under a common positive metric, nested
column spaces of equal rank have [the same projector](Matrices/RationalEqualRankImage.lean).
For H = Aᵐ in dimension m, [scan the powers in reverse](Matrices/RationalPowerStabilization.lean)
to get H = H²R and [use the transpose](Matrices/RationalPowerTranspose.lean) to get H = LH².
Choose J with H²JH² = H². The [projector HJH](Matrices/RationalStableProjector.lean)
fixes H and [respects intertwiners](Matrices/RationalFittingProjector.lean) of equal-dimensional actions.
For m ≥ 1, singular A and H ≠ 0 give a [nonzero proper projector](Matrices/RationalFittingSplit.lean).
For a field of block size h ≥ 1, [form the Krylov prefixes](Matrices/RationalBlockKrylov.lean)
Oᵢ from the first i iterates of V, starting with V. If the
[pivot count](Matrices/RationalBlockCount.lean) of the first d + 1 columns is at most d,
[find the first dependent column](Matrices/RationalKrylovPause.lean) TˢV with s ≤ d
and [compute field coefficients](Matrices/RationalKrylovRelation.lean) C with TˢV + OₛC = 0.
For V ≠ 0, s ≥ 1. If PTP = TP and PV = V,
[P fixes every prefix](Matrices/RationalKrylovInvariance.lean).
For any projector onto an X-invariant subspace,
[a nonzero kernel on the quotient implies singularity of X](Matrices/RationalInvariantRestriction.lean).
[Evaluate a monic operator](Matrices/RationalBlockMonic.lean) D(T) on a block column V
by the Krylov formula D(T)V = TˢV + OₛC.
With coefficients fixed, [transport D across intertwiners](Matrices/RationalMonicTransport.lean).
Over a field with h ≥ 1, the pivot bound above and V ≠ 0 give
[a monic annihilator of V](Matrices/RationalMonicDependence.lean) of degree 1 to d.
Write P(K) for the Fitting projector of D(K). For algebra-linear K and Y
with P(K)Y = Y and YP(K) = 0, set Z equal to the
[difference of projectors](Matrices/RationalRadicalConjugacy.lean) P(K(I + Y)) − P(K).
Then [the shear I + Z conjugates K to K(I + Y)](Matrices/RationalMonicConjugacy.lean).
For a nonzero proper field projector P with PKP = KP, choose a
[nonzero column](Matrices/RationalNonzeroBlockColumn.lean) of P to
[find a monic D](Matrices/RationalInvariantMonic.lean) of degree 1 ≤ d < m
with D(K) singular. Here m is the field dimension and the block size h is positive.
If D(K) has zero stable power, take a positive-dimensional quotient Q with QKQ = QK.
Find a [nonzero seed](Matrices/RationalNilpotentSeed.lean) V fixed by Q with
[D(QK)V = 0](Matrices/RationalMonicQuotient.lean). The first dependence gives
a [Krylov projector R](Matrices/RationalKrylovProjection.lean) of rank s.
The [quotient Q − RQ](Matrices/RationalQuotientRemoval.lean) has
[dimension smaller by s](Matrices/RationalQuotientCount.lean).
[One reduction step](Matrices/RationalQuotientStep.lean) also gives a monic S
of degree 1 ≤ s ≤ d with S(K) singular.
In prime dimension m, [keep a singular monic operator and a quotient](Matrices/RationalPrimeState.lean)
of dimension q with d ∣ (m − q), where d is the degree.
[Stop at degree one or a nonzero stable power](Matrices/RationalPrimeTransition.lean).
The [iteration bound](Matrices/RationalPrimeTermination.lean) is (m + 1)² steps.
From a nonzero proper invariant subspace given by a field projector,
[`invariant_dichotomy`](Matrices/RationalPrimeSplitting.lean) gives a nilpotent
scalar translate or a nonzero proper commuting projector. In the latter
case `resolved_radical` conjugates right radical translates.
For a fixed monic polynomial with Fitting projector P(K), let P = P(K).
For algebra-linear Y with PY = Y and YP = 0,
[H = P(K) − P(K + Y)](Matrices/RationalRadicalSolution.lean) solves KH + Y = HK.
The algebra-linear solution within the radical is [unique and rational-linear](Matrices/RationalRadicalLinear.lean).
With compatible coordinates on the two summands, [embed X as BXU](Matrices/RationalSylvesterCompression.lean)
and [solve WZ + X = ZT by compression](Matrices/RationalSplitSylvester.lean).
The coordinates are inputs and the denominator bounds remain open.

For the equation before compression, [lift X to P(X ⊗ I)(I − P)](Matrices/RationalRadicalLift.lean)
and solve in the radical. The solution depends rational-linearly on X.
[Expand X in matrix units](Matrices/RationalEntryExpansion.lean) and
[sum the clearing exponents of their images](Local/RationalUnitClearing.lean).
For a fixed prime and splitting, [one power of p](Local/RationalResponseClearing.lean)
then clears the solutions for all p-integral X.

Given a p-integral square matrix A, [cut the Smith form](Local/RationalSmithCut.lean)
at the first diagonal entry vanishing modulo pᴺ. For XA ≡ 0 modulo pᴺ⁺ᵏ,
[cancel the earlier diagonal entries](Local/RationalPrecisionCancel.lean)
to [bound the leading columns and trailing rows](Local/RationalSmithSlices.lean).
The [Smith basis columns B and quotient rows U](Local/RationalSmithPlane.lean)
satisfy XB ≡ 0 modulo pᵏ and UA ≡ 0 modulo pᴺ.
For A² ≡ cA modulo pᴺ⁺ᵏ with A nonzero modulo pᴺ and A ≢ cI modulo pᵏ,
[the cut is nonzero and proper](Local/RationalSmithProjector.lean)
and AB ≡ cB modulo pᵏ.

[Split a local basis and its inverse](Local/RationalSlicedFrame.lean)
into columns B, D and rows C, U. For c = pᵉ, the congruences
AB ≡ cB, UA ≡ 0, AZ ≡ cZ and ZA ≡ 0 at precision e + k give
[UZ ≡ 0 and ZB ≡ 0](Local/RationalPlanePairing.lean) at precision k
for p-integral matrices. This allows [compression by C and D](Local/RationalLocalCompression.lean).
If AB ≡ cB and UA ≡ 0 hold at precision 2e + k, then for p-integral X
[A(BXU)(cI − A) ≡ c²BXU](Local/RationalPlaneLabel.lean).
[Cancelling two factors of c](Local/RationalPrecisionLoss.lean)
in the scaled equation leaves [(CKB)z + HX ≡ z(UKD) modulo pᵏ](Local/RationalLocalSylvester.lean)
with z = CZD.

[Scaling the action by d](Local/RationalClearedAction.lean) multiplies
the target by d. Fix a common H and require [an integral response](Local/RationalPlaneResponses.lean)
for every p-integral square input. For n = 2e + k and c = pᵉ, a
p-integral A with A² ≡ cA modulo p²ⁿ and A distinct from zero and cI
modulo pⁿ gives [a fixed pair of complementary frames](Local/RationalSmithFrame.lean).
For p-integral K, [solve (CKB)z + HX ≡ z(UKD) modulo pᵏ](Local/RationalPlaneSurjectivity.lean)
for every p-integral rectangle X by compressing a response to BXU.

[Strengthen the plane](Local/RationalShearFlag.lean) by requiring UAB to vanish at
precision n + e. If K is p-integral and AK ≡ KA at precision n,
then UKB vanishes at precision e + k.

For p-integral Z, [conjugating A by I ± p⁻ᵉBZU](Local/RationalShearFlagMotion.lean) preserves
the strengthened plane. The extra e digits on UAB absorb
the denominator, and UAB stays fixed.

Given two strengthened planes for A, pair the complementary
rows U of the first with the columns X of the second.
The extra precision on both corners gives [UX ≡ 0](Local/RationalShearFlagUniqueness.lean)
at precision 2e + k, even for rectangular UX.

If the first frame also works for a p-integral A′, then
[the second frame transfers to A′](Local/RationalShearFlagTransfer.lean) as well. Divisibility
of A′X by pᵉ supplies the extra e digits in the estimate
for the new corner.

The [strengthened plane test](Local/RationalShearFlagChoice.lean) reads A only to precision 3e + k.
If two p-integral matrices share one such frame, they admit
the same frames at every proposed width.

With a proposed frame in hand, use the [bounded formulas](Local/RationalShearFlagTest.lean)
for the ordinary and strengthened plane conditions.

The congruence UV ≡ pʳI modulo pʳ⁺¹ gives
[an exact rational right inverse of U](Local/RationalScaledSectionRank.lean).
For square U, [transport a resolved splitting](Matrices/RationalSplittingTransport.lean)
along U ⊗ I. The [new action (U ⊗ I)A(U⁻¹ ⊗ I)](Matrices/RationalTensorSplitting.lean)
uses the same polynomial data and an inverse computed from U alone.

For invertible U and V, the
[change of basis (UV⁻¹) ⊗ I](Matrices/RationalTensorBasisChange.lean)
intertwines the two actions and the chosen summands of a resolved
splitting. Exchanging U and V gives its inverse.

For square U, V with V p-integral and UV ≡ pʳI modulo pʳ⁺¹,
[pᵃ clears U⁻¹](Local/RationalScaledSectionClearing.lean) whenever a ≥ r.
The same exponent clears XU⁻¹ for any p-integral X of compatible size.

If pᵃ clears X and Y is p-integral, then
[pᵃ clears X ⊗ Y](Local/RationalTensorClearing.lean).
In particular, tensoring a change of basis with the identity
preserves its clearing bound.

For K(U ⊗ I) = (U ⊗ I)A, [ev(K)U = U ev(A)](Gram/RationalTensorReading.lean)
holds exactly. If WU ≡ U ev(A) and UV ≡ pʳI at precision s, with
W, V and pᶜ ev(K) p-integral, then
[pᶜ⁺ʳ ev(K) ≡ pᶜ⁺ʳW](Local/RationalReadingTransfer.lean) at precision s.

For two planes at precision 2e + s and p-integral S with
AS ≡ SA′ at precision e + k ≤ 2e + s, the
[pairing of U with SB′](Local/RationalPlanePairing.lean)
vanishes at precision k. If T is p-integral and ST and TS are
p²ᵃ times their respective identities, [reversing the intertwining equation](Local/RationalTransitionPairing.lean)
costs 2a digits.

A p-integral intertwiner allows
[cancellation of a common factor p^ℓ](Local/RationalCommutingPlane.lean)
from the two actions at a cost of ℓ digits. For p-integral U, B, V
with AV ≡ VA at precision 2e + k, the plane relations AB ≡ pᵉB and
UA ≡ 0 at that precision give UVB ≡ 0 at precision e + k.

For p-integral B, C, D, U with BC + DU = I, put W = CKB and
T = UKD. If UKB ≡ 0 modulo pᵏ, then
[KB ≡ BW and UK ≡ TU](Local/RationalPlaneActions.lean).
For p-integral Z and R, [embed the rectangular shear equation](Local/RationalShearEmbedding.lean)
WZ + HWR ≡ ZT as KX + HKY ≡ XK at the same precision, with
X = BZU and Y = BRU.

For X = pᵃM, [the linear and quadratic terms of (I + M)K(I − M)](Local/RationalShearChange.lean)
use precisions a + k and 2a + k respectively. For p-integral K,
take H = pᵃ and assume WZ + HWR ≡ ZT at precision a + k and
UKB ≡ 0 at precision 2a + k. Since XKX = BZ(UKB)ZU,
[the transformed matrix is p-integral](Local/RationalShearReduction.lean)
and agrees with K(I + Y) modulo pᵏ.

If CB = I, UD = I and UB = 0, conjugation by I + p⁻ᵃBZU
[preserves the lower left block UKB exactly](Local/RationalMovedBlocks.lean).
For p-integral Z and UKB vanishing at precision a + k, the
diagonal blocks CKB and UKD agree with their new values modulo pᵏ.

Under the reduction hypotheses above, [the inverse shear](Local/RationalInverseMotion.lean)
gives a p-integral action L ≡ K(I − BRU) modulo pᵏ. Its
diagonal blocks agree at precision a + k and ULB = UKB.

When M² = 0, [conjugation by I ± M](Local/RationalShearNeighborhood.lean) preserves the condition
that X, MX, XM and MXM all vanish at precision k. If pᵃM is
p-integral, precision 2a + k on X suffices.

For UB = 0 and p-integral K, suppose BXU + BYU ≡ 0 modulo pᵃ⁺ᵏ.
Then [successive conjugations by I + p⁻ᵃBXU and I + p⁻ᵃBYU](Local/RationalShearReturn.lean)
return K to its original residue modulo pᵏ.

For p-integral maps between local frames, the diagonal blocks
of a product [compose modulo pᵏ](Local/RationalFrameComposition.lean)
when both maps preserve the chosen columns at that precision.
Thus [right inverse and intertwining equations](Local/RationalFrameMaps.lean)
descend to both diagonal blocks even when the frame widths differ.

For p-integral data with VFB ≡ 0 and UGX ≡ 0 in the frame (X, Y, Z, V),
[transporting an embedded rectangle](Local/RationalShearTransport.lean)
gives F(BAU)G ≡ X(YFB)A(UGZ)V modulo pᵏ. If GF ≡ I, the relation
J + FHG ≡ 0 implies JF + FH ≡ 0 and HG + GJ ≡ 0 at that precision.

Set Y = XyV and Z = BzU in two frames. Under fractional shears
at both ends of a transition, [the lower left blocks](Local/RationalCrossedBlocks.lean)
stay fixed. For p-integral data, vanishing of YF + FZ at precision
a + k and VFB at precision 2a + k makes
[both products (I ± p⁻ᵃY)F(I ± p⁻ᵃZ)](Local/RationalCrossedShears.lean)
with matching signs p-integral and congruent to F modulo pᵏ.

Suppose F and G preserve the chosen columns at precision 2a + k
and GF ≡ I at precision a + k. If the embedded parameters cancel
after transport at precision a + k, the
[reverse transitions](Local/RationalReverseBases.lean) preserve the same
column condition and agree with F and G at precision k.
The two blocks for reversal agree at precision a + k.

For two planes with e ≥ 4a and p-integral S, T satisfying
ST = TS = p²ᵃI and AS ≡ SA′ at precision 2e + k,
[both transition corners](Local/RationalTransitionDepth.lean)
vanish at precision 2a + k. For S = pᵃ(I − M)G and T = pᵃF(I + M)
with M = p⁻ᵃBzU, the relation UB = 0 eliminates the shear from
both corners. Cancelling pᵃ leaves precision a + k.

For M = p⁻ᵃBzU and N = p⁻ᵃXyV with UB = 0 and VX = 0, suppose
GF = FG = I and (I + M)K(I − M)G = GL. Then
[the return map P = (I + N)F(I + M)](Local/RationalShearArrows.lean)
satisfies (I + N)L(I − N)P = PK and has inverse (I − M)G(I − N).
These identities hold for every choice of y.

Set M = p⁻ᵃBzU, S = pᵃ(I − M)G and T = pᵃF(I + M) for
p-integral z, G and F. When GF = FG = I and e ≥ 4a,
[one projector comparison](Local/RationalClearedShear.lean)
AS ≡ SA′ at precision 2e + k gives UGX ≡ 0 and VFB ≡ 0 at
precision a + k. With [both comparisons](Local/RationalTwoTransitions.lean)
AS ≡ SA′ and A′T ≡ TA at precision 2e + k, e ≥ 2a suffices
and G and F need not be inverses.

If pᵃC is p-integral, [multiplication by C](Local/RationalClearedPrecision.lean)
costs at most a digits of precision. For the cleared transitions
S and T above with UB = 0, [recover GF ≡ FG ≡ I](Local/RationalShearPrecision.lean)
modulo pᵏ from ST ≡ p²ᵃI at precision 4a + k and TS ≡ p²ᵃI at
precision 2a + k. The congruence KS ≡ SL at precision 2a + k gives
(I + M)K(I − M)G ≡ GL modulo pᵏ.

The [pair of cleared arrows](Local/RationalArrowPair.lean)
records the products and the projector and action comparisons
in both directions at precision 2e + k. Swapping the endpoints
exchanges S and T. For e ≥ 2a and p-integral z, G and F as above,
the corner bounds hold at precision a + k and the inverse and
action equations hold modulo pᵏ.

[Decide the arrow pair predicate](Local/RationalArrowBits.lean) by checking p-integrality
and the six congruences in both directions at precision 2e + k.

For M = p⁻ᵃBzU with UB = 0, [read the changes of basis](Local/RationalReadArrows.lean)
as G = (I + M)p⁻ᵃS and F = p⁻ᵃT(I − M). Reading T and S in
the opposite order with parameter N gives the exact matrix codes
of (I + N)F(I + M) and (I − M)G(I − N).

For P = BC + pᵃDU in a local frame,
[conjugating the fractional shear](Local/RationalFrameScale.lean)
gives P⁻¹(I ± p⁻ᵃBzU)P = I ± BzU. Take Q = XY + pᵃZV in
a second frame. If G is p-integral and UGX vanishes at precision
a + k, the [transition P⁻¹GQ](Local/RationalFrameScaleTransition.lean)
is p-integral, retains both diagonal blocks and has lower left
block vanishing at precision k.

Taking Q = P gives a p-integral J = P⁻¹KP for p-integral K
with UKB divisible by pᵃ. In these coordinates, conjugating
K by I ± p⁻ᵃBZU amounts to [conjugating J by I ± BZU](Local/RationalFrameScaleMotion.lean).
For p-integral Z these two factors are p-integral inverses.

Conjugating by P recovers K exactly. Since pᵃP⁻¹ = pᵃBC + DU
is p-integral, [either change of coordinates](Local/RationalFrameScalePrecision.lean) loses at most
a digits of p-adic precision.

For prime p, put F = BC, G = DU and R = pᵃP⁻¹. The identities
FP + RG = PF + GR = I let us [compare power traces at full precision](Local/RationalFrameRetractions.lean).
For p-integral X and Y, the congruences PX ≡ YP and XR ≡ RY
modulo pᵏ imply equal signatures of every length modulo pᵏ.

The first congruence alone [recovers X modulo pᵗ as P⁻¹YP](Local/RationalFrameRecovery.lean)
when k ≥ a + t. If X is p-integral, so is P⁻¹YP.

When X = P⁻¹YP exactly, [obtain both identities PX = YP and XR = RY](Local/RationalFrameIntertwining.lean)
and equality of the first m rational power traces for matrices
of size m.

In a split local frame at prime p, [form the inverse Gram matrices](Local/RationalFrameAdjoint.lean)
J = BBᵀ + DDᵀ and H = CᵀC + UᵀU. Both are p-integral.
The adjoint Z ↦ JZᵀH fixes P = BC + pᵃDU and R = pᵃP⁻¹.

More generally, let PR = RP = sI even if s = 0. Then
[set X′ = XFP + RYG and Y′ = PXF + YGR](Local/RationalIntertwiningCorrection.lean) for any F and G.
These matrices satisfy PX′ = Y′P and X′R = RY′ exactly.
At prime p, p-integral inputs give p-integral outputs.

If FP + RG = PF + GR = I and F and G are p-integral, then
PX ≡ YP and XR ≡ RY modulo pᵏ imply that [both corrections preserve all k digits](Local/RationalCorrectionPrecision.lean).
Indeed X′ − X = (RY − XR)G and Y′ − Y = (PX − YP)F.

Take F = BC, G = DU, P = F + pᵃG and R = pᵃP⁻¹ in a split
local frame. For p-integral X and Y satisfying both congruences,
[changing both representatives gives X′ = P⁻¹Y′P exactly](Local/RationalFrameCorrection.lean).
Each stays in its original class modulo pᵏ, even for k < a.

If X ≡ I modulo pᵏ and k ≥ a + t, [both PXP⁻¹ and P⁻¹XP](Local/RationalPrincipalConjugation.lean)
are p-integral and congruent to I modulo pᵗ.

For p-integral X, k ≥ 1 and p ∤ D, choose
[a multiplier ℓ ≡ 1 modulo pᵏ](Local/RationalLevelMultiple.lean)
with ℓX = DY for an integer matrix Y. For a common denominator s
prime to p, take ℓ = iDs with i the inverse of Ds modulo pᵏ.

When X² = 0, use the multiplier at precision a + k ≥ 1.
For M = p⁻ᵃX and N = p⁻ᵃℓX, the factors I + N and I − N are
exact inverses, and [both mixed products](Local/RationalSquareZeroPatch.lean)
(I + M)(I − N) and (I + N)(I − M) agree with I modulo pᵏ.

For any prime q ≠ p, dividing by pᵃ
[preserves the q-power divisors of D](Local/RationalAwayLevel.lean).
If qˢ divides D and Z is an integer matrix, I ± p⁻ᵃDZ are
q-integral and congruent to I modulo qˢ.

For p-integral X with X² = 0, p ∤ D and k ≥ 1,
[one rational matrix N](Local/RationalLatticePatch.lean) meets both
conditions. At p the mixed products agree with I modulo pᵏ.
At every prime q ≠ p with qˢ dividing D, the inverse shears
I ± N themselves agree with I modulo qˢ.

In a p-integral chart with CB = I, embed a p-integral
square-zero Y as X = BYC. Then X is p-integral with X² = 0,
and [compression recovers both shears](Local/RationalSquareZeroChart.lean)
via C(I ± p⁻ᵃℓX)B = I ± p⁻ᵃℓY.

For square A and p-integral B with AB ≡ I modulo pˢ and s ≥ 1,
[correct B to a p-integral inverse Z](Local/RationalChartCorrection.lean).
Multiplying the original congruence by Z on the left gives
Z ≡ B modulo pˢ.

For Y² = 0, the [dual shear](Local/RationalDualSquareZero.lean)
uses Z = −Yᵀ. Then Z² = 0 and (I ± tY)ᵀ(I ± tZ) = I for
either sign, including when t = p⁻ᵃℓ.

For [two disjoint charts](Local/RationalDisjointCharts.lean)
with CB = I, DF = I and CF = DB = 0, set X = BYC + FZD.
If Y² = Z² = 0 then X² = 0, CXB = Y and DXF = Z. The
charts may have different widths.

For a patched move N with ℓX = DZ,
[clear both shears](Local/RationalClearedPatch.lean) by pᵃ.
The resulting integer matrices pᵃI ± DZ have product p²ᵃI
in either order when X² = 0.

Use [one multiplier for the map and its dual](Local/RationalPairedPatch.lean)
by taking X = BYC − FYᵀD in the two disjoint charts.
For Y² = 0, either patched shear R satisfies (CRB)ᵀ(DRF) = I
and fixes every W with XW = 0.

For q ≠ p with qˢ dividing D, put Q = I − N for the patch N
at p. For q-integral A, [the action and form](Local/RationalChangeMarking.lean)
(I + N)AQ and QᵀAQ are q-integral and agree with A modulo qˢ.
The proof uses preservation of congruences by transposition
and multiplication by q-integral matrices.

In dimension 2b, [split a p-integral basis and its p-integral inverse](Local/RationalSplitPatch.lean)
into column and row halves to obtain the two disjoint charts.
A p-integral approximate inverse modulo pˢ with s ≥ 1 can first be
corrected to an exact inverse at the same precision.

At the selected prime p, take p-integral X with X² = 0,
p ∤ D and k ≥ 1. For M = p⁻ᵃX, [replacing M by its patch N](Local/RationalSelectedMarking.lean)
preserves p-integrality and the residue modulo pᵏ of each
p-integral target matrix (I + M)A(I − M) or (I − M)ᵀA(I − M).

For integer A, [test the patched action or form only at p](Local/RationalIntegralPatch.lean).
At every prime q ≠ p the marking at depth zero gives q-integrality
automatically. Passing the test at p gives integer entries.

For rectangular A, Y² = 0 and XA ≡ AY modulo p²ᵃ⁺ᵏ,
[use the multiplier of Y on both sides](Local/RationalPatchIntertwining.lean).
With N = p⁻ᵃℓY the patch for Y and M = p⁻ᵃℓX, this gives
(I + M)A(I − N) ≡ A modulo pᵏ.

For integer A and X² = 0, [test commutation or skew adjointness](Local/RationalPatchPreservation.lean)
modulo p²ᵃ⁺ᵏ. The test XA ≡ AX gives an integer patched action
and −XᵀA ≡ AX gives an integer patched form. Each agrees with
A modulo pᵏ under its respective hypothesis.

For symmetric G, p-integral C, D and Y, and X = BYC − FYᵀD,
[test the two pairings](Local/RationalPairedSkew.lean) GB ≡ Dᵀ and
GF ≡ Cᵀ modulo pᵏ. They imply −XᵀG ≡ GX at the same precision.

For p-integral B, C, F, D, Y and Z, suppose AB ≡ tB, CA ≡ tC,
AF ≡ uF and DA ≡ uD modulo pᵏ. Then
[BYC + FZD commutes with A](Local/RationalChartCommutation.lean)
at the same precision, even for distinct scalars t and u.

For integer K, p-integral X and Y, X² = 0, p ∤ D and k ≥ 1,
[realize K(I + Y) modulo pᵏ](Local/RationalPatchEffect.lean)
by an integer patched action. It suffices to check
XK ≡ KX + pᵃKY modulo pᵃ⁺ᵏ and XKX ≡ 0 modulo p²ᵃ⁺ᵏ.

For disjoint p-integral charts and p-integral Y and Z, put
X = BYC + FZD. Given CK ≡ JC and DK ≡ LD modulo pˢ,
[test the quadratic terms separately](Local/RationalChartQuadratic.lean).
If YJY and ZLZ vanish modulo pˢ, so does XKX.

For p-integral chart data intertwining K with J and L modulo pˢ,
[add the two linear equations](Local/RationalChartLinear.lean)
YJ ≡ JY + HJR and ZL ≡ LZ + HLS. With X = BYC + FZD and
W = BRC + FSD, this gives XK ≡ KX + HKW at the same precision,
even when the charts overlap.

For p-integral B, C, D, U and L with BC + DU = I, CB = I
and UB = 0, suppose LK ≡ I modulo pᵏ with k ≥ 1.
Then UKB ≡ 0 implies [ULB ≡ 0](Local/RationalInverseCorner.lean)
at the same precision by cancellation of CKB.

To [transfer the tests to the dual chart](Local/RationalDualLinear.lean),
set Z = −Yᵀ and S = −Rᵀ. For p-integral L, Y and R with
JᵀL ≡ LJᵀ ≡ I modulo pˢ, the equation YJ ≡ JY + HJR gives
ZL ≡ LZ + HLS at the same precision. The quadratic term
satisfies ZLZ = (YLᵀY)ᵀ exactly.

Use [`shearEffect`](Local/RationalShearEffect.lean) to express the two
tests together with p-integrality of X and Y and X² = 0.
For p-integral L with KᵀL ≡ LKᵀ ≡ I modulo pᵃ⁺ᵏ, the additional
bound XLᵀX ≡ 0 modulo p²ᵃ⁺ᵏ gives the dual test for L, −Xᵀ and −Yᵀ.

For disjoint p-integral charts intertwining K with J and L
at depth 2a + k, [combine the two shear tests](Local/RationalShearEffectSum.lean).
The numerators Y and Z give BYC + FZD, and the prescribed
changes R and S give BRC + FSD.

On a split plane put W = CKB and T = UKD. If UKB vanishes
modulo p²ᵃ⁺ᵏ, [solve the rectangular equation](Local/RationalPlaneEffect.lean)
ZT ≡ WZ + pᵃWR modulo pᵃ⁺ᵏ with p-integral Z and R.
This gives the test for K with X = BZU and Y = BRU.

For p-integral K, L and Z on a plane at depth a + k with k ≥ 1,
suppose UKB ≡ 0 and KᵀL ≡ I modulo p²ᵃ⁺ᵏ. With X = BZU,
[one inverse congruence suffices](Local/RationalPlaneDualEffect.lean)
to transfer the test for K, X and Y to L, −Xᵀ and −Yᵀ.

For p-integral data with HᵀGH ≡ G, HB ≡ BJ and HF ≡ FL
modulo pˢ, the pairing BᵀGF ≡ I gives
[JᵀL ≡ I](Local/RationalPairedActions.lean) at the same precision.
The conditions CB = I and GF ≡ Cᵀ supply the pairing.

For disjoint p-integral charts, take p-integral X with X² = 0.
[Patch with BXC − FXᵀD](Local/RationalPairedCharts.lean).
If a symmetric integer form G satisfies GB ≡ Dᵀ and GF ≡ Cᵀ
at depth 2a + k, the pullback is integral and agrees with G
modulo pᵏ. For integer operators acting by scalars in the two
charts at that depth, disjointness suffices for the same conclusion.

For VT = I, the map H ↦ THV preserves products and sends
isometries of G to isometries of VᵀGV. With V = I − N and
T = I + N for a patch of a square-zero numerator,
[these identities hold exactly](Local/RationalPatchIsometry.lean)
and commuting actions remain commuting.

Suppose W represents (p^ℓ)K at precision ℓ + 2(2e + k). For p-integral Z,
[recover the local response for K](Local/RationalActionPrecision.lean)
from the radical congruences and the equation for W with multiplier (p^ℓ)H
at that precision. Cancelling p^ℓ leaves H and enough digits for compression.

For a nonzero field matrix P, [select an invertible block](Matrices/RationalDetectingBlock.lean).
Let pᵉ clear P and the inverse of that block. At precision 2e + k
with k ≥ 1, vanishing of the evaluation of pᵉP would
[force uL to vanish at precision k](Local/RationalBlockDetection.lean),
contradicting [Lu ≡ 1](Local/RationalSectionVisibility.lean).
The [nonvanishing test](Gram/RationalEvaluationVisibility.lean) works
for any normalized eigenrow L of sufficient precision. For a nonzero
proper projector, [one exponent suffices for both sides](Local/RationalVisibilityExponent.lean).

[Transfer finitely many trace moments](Matrices/RationalCommutatorMoments.lean)
to the tensor square by [recursion on the commutator power](Matrices/RationalCommutatorPowers.lean).
On an orthogonal summand, [test vanishing by a squared norm](Matrices/RationalMetricNormZero.lean).
If left and right actions agree there and the projector fixes
[the vectorized identity](Matrices/RationalIdentityVector.lean), a
[trace test](Matrices/RationalEqualizerTrace.lean) detects whether a self-adjoint matrix is zero.
[Mix one family in a cross Gram matrix](Matrices/RationalFamilyCombinations.lean)
and [solve for matching pairings](Matrices/RationalFamilyGramRows.lean) even for dependent families.
[Pack operators as columns](Matrices/RationalOperatorColumns.lean) to
[compute trace pairings](Matrices/RationalOperatorColumnsTrace.lean).
At a [bounded plateau](Matrices/RationalOperatorPlateau.lean),
[extend trace agreement by one block](Matrices/RationalOperatorTests.lean).
[Extend an action by the identity](Matrices/RationalMaskedAction.lean) and
[compare products using determinants](Matrices/RationalMaskedDeterminant.lean)
under commutation and matching trace assumptions.
[Form powers and sums of self-adjoint operators](Matrices/RationalSelfAdjointPowers.lean).
[Match trace pairings on a family](Matrices/RationalTraceFit.lean)
and [extend them by linearity](Matrices/RationalWeightedTraceTests.lean).
A [fit to positive powers](Matrices/RationalPowerFit.lean)
[kills the kernel](Matrices/RationalPowerFitKernel.lean).
At a [length bounded by twice the squared dimension](Matrices/RationalPowerResidual.lean),
subtract the fit of the identity from the identity to obtain
[the kernel projector](Matrices/RationalKernelPolynomial.lean) for a self-adjoint operator
in a positive metric. [Compare traces on this projector](Matrices/RationalKernelPolynomialTrace.lean)
using moments starting at degree zero.
[Project onto the commutant](Matrices/RationalCommutatorProjection.lean)
of a self-adjoint operator in a positive metric. On that subspace,
[left and right actions agree for polynomial fits](Matrices/RationalEqualizerFit.lean).
[A single nonpositive tensor trace](Matrices/RationalEqualizerDetection.lean)
then implies that every power trace pairing vanishes.
[Cancel powers of a right inverse](Matrices/RationalInversePowers.lean)
at a [bounded power plateau](Matrices/RationalPowerPlateau.lean) to
[recover the constant trace](Matrices/RationalPositiveTraces.lean).
For [mixed traces](Matrices/RationalMixedTraces.lean) with a common right-invertible
operator T, positive exponents of T through m² suffice in dimension m. A product of the form I + cM supplies
[a right inverse](Matrices/RationalShiftInverse.lean) when M is idempotent and 1 + c is nonzero.
[Compose tensor pairs](Matrices/RationalTensorPairProducts.lean) and
[lift left actions](Matrices/RationalLeftAction.lean).
[Commutation with the kernel projector](Matrices/RationalTensorCentralizer.lean)
allows [restriction to the commutant](Matrices/RationalTensorRestriction.lean).
[Transfer mixed tests](Matrices/RationalTensorMixedTests.lean) and
[compare with a fixed right factor](Matrices/RationalTensorComparison.lean).
[Two choices of that factor](Matrices/RationalTensorSeparation.lean) give
[all power traces after the cut](Matrices/RationalMixedTraceCut.lean)
and [equal restricted determinants](Matrices/RationalMixedCutDeterminant.lean).
[Raise a scaled adjoint pair to powers](Matrices/RationalAdjointPowers.lean)
to [transfer mixed traces](Matrices/RationalAdjointMixedTraces.lean).
With self-adjoint marks, [one family of tests suffices for the cut](Matrices/RationalAdjointCut.lean).
[Transport mixed traces across rectangular maps](Matrices/RationalMixedTraceTransport.lean).
[Compare arbitrary operators by slot rows](Matrices/RationalSlotOperators.lean)
to [recover the mixed tests on a common space](Matrices/RationalSlotMixedTests.lean).
[Transfer commutation to a scaled adjoint](Matrices/RationalAdjointCommutation.lean).
[Transport an orthogonal projector](Matrices/RationalTransportedProjection.lean)
and [compress products of powers](Matrices/RationalTransportedAction.lean).
[Recover the orthogonal mark](Matrices/RationalSlotProjector.lean) and
[test products on the original spaces](Matrices/RationalSlotProductTests.lean).
[Recover orthogonality from the line relation](Matrices/RationalShiftProjector.lean).
[Symmetrize each rational power](Matrices/RationalTraceSymmetrization.lean)
and [recover the coarse trace](Matrices/RationalSphericalTrace.lean).

For operators commuting with the regular span action,
[commutation survives symmetrization and extension by zero](Matrices/RationalSpanPowerPreservation.lean)
and holds for the resulting product of powers.

[Cut witnesses for the individual powers](Matrices/RationalCoarsePowerTests.lean)
give [equal restricted determinants](Matrices/RationalCoarseDeterminant.lean).

[Tabulate natural counts](Matrices/RationalNaturalTables.lean) as rational
rows or columns and [read a product entry](Matrices/RationalNaturalProduct.lean)
as a natural dot product. A [column constant on the row support](Matrices/RationalNaturalRowAverage.lean)
contributes its value times the row total. [Normalize C² = cC](Matrices/RationalCountAverage.lean)
to get an idempotent, or [rescale TR = d(I + C)](Matrices/RationalCountShift.lean)
to get the corresponding shift relation.

For positive stabilizer sizes, [use their reciprocals as diagonal weights](Matrices/RationalStabilizerMetric.lean)
to convert R(j,k)s(k) = T(k,j)s(j) into the entrywise adjoint relation.

[Pull back along a class map and read representatives](Matrices/RationalRowSection.lean).
[Reading after averaging](Matrices/RationalMeanRetraction.lean) gives
a retraction when the count matrix acts on the pullback by its positive
row total. With the intertwining identities, [lift a symmetrized power](Matrices/RationalMeanPowerLift.lean)
even when the inclusion recovers the mean only after applying the mark.

If all N operators Uᵢ fix the columns of V, [their sum](Matrices/RationalFixedColumnsSum.lean)
sends V to NV. For N ≥ 1 their average fixes V.

Suppose left multiplication by each Uᵢ permutes the family.
If every row r of VS agrees with row r of some Uᵢ, then
[VS fixes the sum](Matrices/RationalOrbitRetraction.lean). The choice of i may depend on r.

Write E for the average and L = SE. The action and row
conditions give [VL = E](Matrices/RationalRefinementAverage.lean). For N ≥ 1, SV = I and UᵢV = V
for every i, one also has LV = I.

Under the action and row conditions with N ≥ 1,
[recover W as V(SW)](Matrices/RationalOrbitRecovery.lean) whenever UᵢW = W for every i.
The reader S can be applied directly to the fixed columns.

Given VL = E and XV = VY, the compression LOV = B suffices
for [tr(YB) = tr(OXE)](Matrices/RationalRefinementTrace.lean). With E the action average, this is
the average of tr(OXUᵢ). If LV = I, one can use OV = VB to
obtain the compression.

Let R(h) denote pullback along h. If each map Pᵢ preserves
the class label q, then Uᵢ = R(Pᵢ) [fixes every column](Matrices/RationalFixedClassFunctions.lean)
of V = R(q).

Set S = R(a) for a choice of representatives a. If q(r) < d
and Pᵢ(r) = a(q(r)), then [row r of VS equals row r of Uᵢ](Matrices/RationalClassRepresentatives.lean).
Choose i separately for each r.

Assume reachability, qf = gq and the left action law.
Set L = R(a) avgᵢ Uᵢ. With LOV = B, [the trace on classes](Matrices/RationalClassRefinementTrace.lean)
tr(R(g) B) is the average of tr(O R(f) Uᵢ).
For N ≥ 1, a section a and class preservation, [OV = VB](Matrices/RationalClassRefinementTrace.lean)
suffices because LV = I.

For a left action by point matrices, let s select a label
for each index i. If s commutes with left translation by
every selected label, the [matrices U(s(i))](Matrices/RationalActionRelabel.lean) give a left
action on the same index set, even with repetitions.

Take N ≥ 1 and suppose each Uᵢ fixes the columns of V
and commutes with O. Then [S(avgᵢ Uᵢ)OV = SOV](Matrices/RationalClassCommutant.lean). For a left
action preserving classes and reaching representatives,
qf = gq gives the trace formula with B = SOV, where V
pulls back along q and S reads at representatives.

[Recover a power lift from compressed actions](Matrices/RationalMeanCompression.lean)
and [transport the lift along a split inclusion](Matrices/RationalPowerLiftTransport.lean).
For cuts with the same shift coefficient, [intertwine the means](Matrices/RationalShiftTransport.lean)
via the two cut operators to [include a single summand](Matrices/RationalCutSummand.lean).

[Compare two metric summands](Matrices/RationalSummandComparison.lean)
using product rows on the original spaces. [Combine the shifts](Matrices/RationalBlockShifts.lean)
to [form the direct sum cut](Matrices/RationalCutDirectSum.lean).
The [coordinate maps](Matrices/RationalSummandMaps.lean) give
[the two metric summands](Matrices/RationalDirectPlacement.lean).
[Compare the direct sum marks](Matrices/RationalDirectComparison.lean)
and [combine two local power lifts into one coarse test](Matrices/RationalDirectCoarse.lean).

[Read the generator and mark once](Matrices/RationalMeanRestriction.lean)
to compare traces of all powers. [Commutation with symmetrized powers](Matrices/RationalPowerTestCommutation.lean)
gives [cut data at every degree](Matrices/RationalGeneratorCut.lean).
Given the [corresponding product rows](Matrices/RationalGeneratorRows.lean),
[use the zeroth trace to compare dimensions](Matrices/RationalProjectedMass.lean)
and [recover the restricted determinants](Matrices/RationalGeneratorDeterminant.lean).

[Move the trace column to the ambient action](Matrices/RationalSpanTraceColumn.lean)
and [read permutation traces](Matrices/RationalPermutationTrace.lean)
as sums of shifted diagonal entries. The [slot test](Matrices/RationalSlotColumnRows.lean)
allows equal columns to be substituted.
With LB = I and b ≥ 1, [extend the factors of XᵃYᵇ](Matrices/RationalExtensionProduct.lean)
to [compute the trace column](Matrices/RationalExtendedTrace.lean)
and [transfer the product tests](Matrices/RationalSlotExtension.lean).
Use [columns of shifted sums](Matrices/RationalShiftedColumn.lean)
for [product rows](Matrices/RationalShiftedProductRows.lean)
and [fixed-generator rows](Matrices/RationalShiftedGeneratorRows.lean),
symmetrizing on each smaller space before extension.

[Check row sums entry by entry](Matrices/RationalRowSumEntries.lean)
using the [index in tensor order](Matrices/RationalSlotOrderLookup.lean).
[Subtract a common column](Matrices/RationalSlotDifference.lean)
to compare [separate expansions of shifted sums](Matrices/RationalShiftedExpansion.lean).

[Test the residual summands](Matrices/RationalShiftedSummands.lean) of both shifted expansions
at every slot. The slot tests pass to the sums and then to
their difference because the common column cancels.

For q, p ≥ 2, [read a reordered difference of shifted columns](Matrices/RationalShiftedTraceEntry.lean)
as tr(Uₗ(g) X) − tr(Uₛ(g) Y). Both regular actions use the same
simultaneous index g, with possibly different copy counts.

At slot j < f, write the total size as a(Mb), with M the
size of the varying factor. For r < a and t < b, [section entry v](Matrices/RationalSlotSectionLookup.lean)
uses the simultaneous index corresponding to r(Mb) + vb + t.

[Intertwine rectangular permutation actions](Matrices/RationalPermutationIntertwining.lean) by [tabulating kernels on relative group elements](Matrices/RationalRegularKernel.lean).
[Commutation with the image projector](Matrices/RationalCommutingRange.lean) gives an [action on selected columns](Matrices/RationalSelectedAction.lean), in particular [on the span of any relative kernel](Matrices/RationalRegularSpan.lean).
[Transport a squared length along a column permutation](Matrices/RationalPermutationLength.lean). [One bound per orbit suffices for the selected basis](Matrices/RationalRegularLength.lean).
[Permutation matrices are locally unimodular](Matrices/RationalPermutationEntries.lean). [Integral actions transport a local test](Matrices/RationalPermutationIntegral.lean) and [column selection preserves it](Matrices/RationalIntegralBasis.lean).
[Local tests at the identity](Matrices/RationalRegularIntegral.lean) and [squared lengths on the same selected columns](Matrices/RationalRegularReadout.lean) use a basis independent of the local map and prime.
[A saturated graph basis](Local/RationalGraphColumns.lean) gives [one integral clearing matrix optimal at every prime](Local/RationalGraphIndex.lean).
[The positive determinant divisor](Local/RationalGraphDivisor.lean) divides every simultaneous clearing bound and [its square multiplies the Gram determinant](Gram/RationalGraphClearing.lean).
[Bound the divisor along greedy selection](Local/RationalGreedyDivisor.lean) by one common multiplier for each incoming block.
[Read an integral Gaussian table](Matrices/RationalGaussianIntegerTable.lean) as rational integers, [preserve the transpose rank](Matrices/RationalGaussianIntegerSpan.lean) and [control column lengths by the entries of their images](Gram/RationalEmbeddedLength.lean).
[Form a minor from two lists of indices](Fillings/TerminalFillingMinorAction.lean), [multiply the minors over a diagram](Fillings/TerminalFillingProductAction.lean) and [decode the increasing selections](Fillings/TerminalFillingDiagramRows.lean).
[Compose matrices of varying sizes column by column](Fillings/GaussianFillingMinors.lean), [read the retained sum as a dot product](Fillings/TerminalFillingCompactDot.lean) and [evaluate identity minors on increasing lists](Fillings/TerminalFillingIdentityDelta.lean).
[Find an explicit differing row and evaluate the identity on all increasing fillings](Fillings/TerminalFillingDecodedDelta.lean). The [left and right factors](Fillings/GaussianFillingFactors.lean) of the retained sum use the same intermediate filling.
[Multiply rectangular matrices of minors](Fillings/GaussianFillingMatrix.lean) by summing over increasing fillings. [Right inverses in each column induce a right inverse on this basis](Fillings/GaussianFillingInverse.lean).
[Evaluate labelled matrices and products of determinants](Fillings/GaussianLabelEvaluation.lean) at an arbitrary vector of Gaussian rationals.
[Specialize arbitrary labels before or after selecting minors](Fillings/GaussianFillingSpecialization.lean) and [preserve conjugation symmetry](Fillings/GaussianFillingReal.lean). [Transfer rectangular products and inverses](Matrices/RationalGaussianProduct.lean) and [recover rational matrices by projection](Matrices/RationalGaussianProjection.lean).
[Bound a scalar determinant](Determinants/GaussianScalarDeterminantBound.lean), [bound products of minors by total height](Fillings/GaussianFillingBounds.lean) and [lift full rank of the original rational matrices to the action on increasing fillings](Fillings/RationalFillingAction.lean).
[Count increasing fillings by the product of their column horizons](Fillings/FillingCountBound.lean). [Enlarge a bound on all quadratic column lengths](Matrices/RationalColumnCap.lean) using any larger rational or natural bound.
[Rational determinants inherit nonvanishing, size and paired integrality from matrix tests](Determinants/RationalDeterminantAction.lean).
[Clear a ratio of determinant weights](Determinants/RationalDeterminantTransport.lean) by pairing the small matrices before multiplying. [An integral product is unchanged by replacing its middle factor by an equal matrix](Matrices/RationalIntegralSandwich.lean).
[Multiply determinants of a family of square matrices](Determinants/RationalDeterminantFamily.lean) while retaining all three estimates.
[Pair a square family with its inverses](Determinants/RationalInverseFamily.lean) and [allow different sizes in the filling columns](Fillings/RationalFillingInverse.lean).
[Preserve orthogonality under computed inversion](Determinants/RationalOrthogonalInverses.lean) and [invert the individual inputs to a filling action](Fillings/RationalFillingOrthogonalInverse.lean).
[Identity families have entries bounded by one](Determinants/RationalIdentityFamily.lean). [Positive metrics pass to block sums](Matrices/RationalPositiveBlocks.lean). [Cyclic differences span the joint kernel](Matrices/RationalCyclicShortBasis.lean) with local integrality and a controlled increase in squared lengths.
[Assemble rectangular maps with specified Gram matrices](Matrices/RationalRectangularBlocks.lean). [Recover those maps over each local ring](Local/RationalBlockReadout.lean) using the separate square frames.
[Pass integral measurements through agreement on a spanning family](Matrices/RationalImageAgreement.lean) with arbitrary rational coordinates.
[Select independent pivot columns of cyclic differences](Matrices/RationalCyclicPivots.lean) with explicit coordinates for the joint space.
[Transfer the entry bound to rational matrices](Fillings/RationalFillingBounds.lean) with the same total height exponent.
[Compose the rational actions](Fillings/RationalFillingProduct.lean), [prove local integrality of their entries](Fillings/RationalFillingIntegral.lean) and [test products in the original dimensions](Fillings/RationalFillingTests.lean).
[Scale a full-rank matrix and its bounds](Matrices/RationalActionScale.lean) and [preserve the intertwining relation and paired integral tests](Matrices/RationalScaleTests.lean).
[Evaluate rational matrices on Gaussian columns](Matrices/RationalColumnEvaluation.lean) and [recover polynomial evaluation from ascending coefficient rows](Matrices/GaussianPowerColumn.lean).
[Compare two rational matrices on a finite grid](Matrices/RationalMatrixGrid.lean). [A section of the original matrix](Matrices/RationalImageSection.lean) turns [separate witnesses on the grid into one rational substitution](Matrices/RationalGridSubstitution.lean).
[Collect evaluations in a column](Fillings/GaussianFillingSamples.lean), [transport simultaneous label assignments through the action](Fillings/GaussianFillingUpdate.lean) and [evaluate padded coefficient rows at the same monomials](Fillings/GaussianFillingEvaluation.lean).
[Transport the length and integral image tests across a commuting square](Gram/RationalEmbeddedProduct.lean). [Every orthogonal projector contracts column lengths](Matrices/RationalOrthogonalCap.lean).
[Tables of signed pairs](Matrices/RationalSignedTable.lean) give integer matrices. [Gaussian left inverses certify rank](Matrices/GaussianLeftRank.lean), and [rational multiplication agrees with the original Gaussian product](Matrices/RationalGaussianIntegerProduct.lean) on integral tables.
[Compute a common integer bound on a rational rectangle](Matrices/RationalEntryHeight.lean) by bounding its Gaussian embedding.
[Signed Gaussian witnesses](Matrices/GaussianSignedTable.lean) give [integral right inverses](Matrices/RationalGaussianIntegerSection.lean) for the rational reading. [A split integral family preserves exact local clearing costs](Local/RationalSplitClearing.lean).
[The identity-supported kernel](Matrices/RationalRegularDelta.lean) copies a map independently on each group element, preserving [integrality and lengths](Matrices/RationalIdentityTensorBounds.lean) and [one-sided inverses and rank](Matrices/RationalFullRows.lean).
[Select a square basis from an arbitrary spanning list](Matrices/RationalSpanningBasis.lean) or [feed the whole list through a cyclic difference operator](Matrices/RationalCyclicSpanning.lean).
[Compose rectangular left inverses](Matrices/RationalFullProduct.lean) and [bound the cost of translated columns via a full-rank local test](Matrices/RationalTestedBudget.lean).
[Test each cyclic generator in local coordinates](Matrices/RationalCyclicGauge.lean) and [move translations to integral maps on the target](Matrices/RationalTranslatedBudget.lean). [One cost bound](Matrices/RationalCyclicBudget.lean) before the differences then controls every translate.
[A square basis of a local row lattice](Local/RationalSquareTest.lean) tests the same columns as the original rectangle. [Block sums preserve rank](Matrices/RationalBlockBases.lean) and [allow separate integral tests in each block](Matrices/RationalBlockTests.lean).
[Transport a map between two local row lattices](Local/RationalRowTransport.lean), including restrictions to invariant columns. [Compute the change between scaled filling actions](Fillings/RationalFillingTransport.lean) from the original fibres.
[Column lengths in a block sum retain the same bound](Matrices/RationalBlockCaps.lean). [Assemble the individual bases and their tests](Matrices/RationalTestedBlocks.lean), then [pass the result to a translated pool](Matrices/RationalTestedPool.lean).
[Project a matrix onto a pair of consecutive blocks](Matrices/RationalBlockProjection.lean), [move a change of basis through the projection](Matrices/RationalProjectionChange.lean) and [test local integrality on the resulting blocks](Matrices/RationalBlockTransport.lean). [Integral coordinate matrices also give integral translates](Matrices/RationalGaugeTranslations.lean).
[A block permutation by isometries preserves the sum metric](Matrices/RationalBlockIsometry.lean). [Transpose on the filling action](Fillings/GaussianFillingTranspose.lean) gives [orthogonality for the lifted matrices](Fillings/RationalFillingIsometry.lean), and [orthogonal determinant weights have square one](Determinants/RationalOrthogonalWeights.lean).
[Pull a metric identity back along an intertwiner](Matrices/RationalInducedIsometry.lean). [Read the supported blocks directly from the matrix](Matrices/RationalSparseIsometry.lean) to certify a block isometry.
[Change a local measurement by integral maps in both directions](Matrices/RationalTranslatedReadout.lean). [Extend a metric along an injection](Matrices/RationalMeasuredMetric.lean) with a rational left inverse.
[Compute a local readout from the row basis](Matrices/RationalMeasuredReadout.lean) of a full-column measurement with integral translates.
[Restrict integral translates to an invariant subspace](Matrices/RationalRegularTranslates.lean) and apply the construction to two regular kernels.
[Use the same selected columns at all primes](Matrices/RationalRegularFrame.lean) with the metric and action computed from those columns.
[Preserve the adjoint pairing under an isometric embedding](Matrices/RationalIsometricCompression.lean), [sum over the action](Matrices/RationalOrbitEmbedding.lean) and [read the regular span in ambient coordinates](Matrices/RationalSpanOrbit.lean).
[Recover a central weighted sum from the regular character](Matrices/RationalRegularCentralTrace.lean) using [translated diagonals](Matrices/RationalRegularCoefficients.lean), [cyclic trace](Matrices/RationalCentralCharacter.lean) and the group order.
[Multiply two relative kernels](Matrices/RationalConvolutionKernel.lean) by [convolution of their coefficients](Matrices/RationalConvolution.lean).
[Multiply weighted actions](Matrices/RationalConvolutionAction.lean) using the same convolution. [Central coefficients commute](Matrices/RationalCentralConvolution.lean) and [preserve each translation](Matrices/RationalCentralAction.lean) by [reindexing matrix sums](Matrices/RationalSumTransport.lean).
[Identify the kernel of the coefficient at zero](Matrices/RationalRegularUnit.lean) and [take the regular complement](Matrices/RationalRegularComplement.lean).
[Compute the rank from the identity coefficient](Matrices/RationalRegularRank.lean) and [add ranks across a zero product](Matrices/RationalRankZeroProduct.lean).
[Multiply ranks under Kronecker products](Matrices/RationalKroneckerRank.lean) using the trace of an inner inverse.
[Compute tensor powers](Matrices/RationalTensorPower.lean) of [nested projectors](Matrices/RationalNestedProjectors.lean) and [split by the first marked place](Matrices/RationalFirstHit.lean).
[Obtain nested orthogonal projectors](Matrices/RationalNestedSpans.lean) from two blocks of columns.
[Bound rank from the trace and squared norm](Matrices/RationalTraceRankBound.lean), [apply it to a table of translates](Matrices/RationalTranslatedRank.lean) and [construct both projectors for matrix tuples](Matrices/RationalTupleTranslates.lean).
[Handle equality in the trace bound](Matrices/RationalTraceRankEquality.lean) and [recover a normalized translate projector](Matrices/RationalTranslateProjector.lean).
[Restrict the regular action to the span of the translates](Matrices/RationalTupleSpan.lean).
[Recover a class function from the translated table](Matrices/RationalTupleClassDiagonals.lean) using the [regular action](Matrices/RationalTupleAction.lean).

For p ≥ 2, [a scaled and transposed tuple table](Matrices/RationalTupleDualPreservation.lean)
still commutes with every tuple translation.

For rectangular X, [read row i of GX at row g⁻¹i of X](Matrices/RationalTupleActionEntries.lean).
For G(HX) the row index becomes h⁻¹g⁻¹i.

[Read an entry as a two-sided coset sum](Matrices/RationalTupleCosetSum.lean).
Use `tuple_action_coset_sum` with in-range samples and indices.
The sample list can have repetitions.
[Combine rational rows of mutually orthogonal character sums](Matrices/RationalOrthogonalPackets.lean) using the grouped weights at the identity.
[Bound the discarded dimension from the two one-place ranks](Matrices/RationalFirstHitLoss.lean).
[Apply lower weights for each allowed and marked label](Matrices/RationalFirstHitWeights.lean) and [reindex the columns as a seed family](Matrices/RationalTensorSeeds.lean).
[Test a marked tensor using one factor](Matrices/RationalTensorSeedAnnihilation.lean).
Use `annihilate_aggregate` for the difference of tensor powers and
`annihilate_tensorSeeds` after reordering the rows.
[Transport ranks through injective maps](Matrices/RationalRankTransport.lean) and [read entries and ranks in any product order](Matrices/RationalKroneckerLift.lean).
[Tensor a row selection with an identity](Matrices/RationalBlockTensor.lean), [interleave the copies](Matrices/RationalInterleaveMatrix.lean) and [identify the resulting regular action](Matrices/RationalInterleaveAction.lean).
[Compute the regular character of the product](Matrices/RationalProjectionCharacter.lean) from two complementary projections.
[Normal idempotents are symmetric](Matrices/RationalNormalIdempotent.lean). Use this to [identify central projectors](Matrices/RationalKernelProjection.lean) and [derive their regular matrix tests](Matrices/RationalKernelEstimates.lean).
[Read coefficients from two-sided ideals](Matrices/RationalRegularIdeal.lean) and [generate such an ideal](Matrices/RationalOrbitIdeal.lean) by [translating rational seeds](Matrices/RationalRegularOrbit.lean).
[Invariance of central coefficients](Matrices/RationalRegularInvariance.lean) permits the [conjugation mean in the kernel tests](Matrices/RationalKernelConjugation.lean).
[Bound the rank of a fixed family](Matrices/RationalOrbitRank.lean) and [restrict the model to a fiber containing the coefficient support](Matrices/RationalModelRestriction.lean).
[Lift one factor and bound the rank of its two-sided orbit](Matrices/RationalOrbitLift.lean).

[Compare tensor entries](Matrices/RationalTensorCell.lean) using
`power_cell_congr` on the corresponding digits.
[Translate rows and columns together](Matrices/RationalTensorMotion.lean)
with `stableColumns` when the columns use a separate numbering.
The [class function criterion](Matrices/RationalTupleClassMotion.lean)
gives invariance of the translate projector. For stable allowed and marked
matrices, [`stable_tensorSeeds`](Matrices/RationalTensorSeedMotion.lean)
uses `toPower` to number the columns.

[Combine column permutations](Matrices/RationalJointNumbering.lean)
and [project translations to each factor](Matrices/RationalOrbitLiftMotion.lean).
When row translations permute the columns, a test annihilating the
seeds [annihilates the orbit projector](Matrices/RationalOrbitClosedColumns.lean).
[Lift the local test](Matrices/RationalOrbitLiftTest.lean) with an
identity on the other factor and [apply it to the lifted ideal](Matrices/RationalOrbitLiftAnnihilation.lean).
Use [`fromSeeds_product_tests`](Matrices/RationalKernelIdealTest.lean)
to pass both tests to the regular product.

[Evaluate weighted traces by columns](Matrices/RationalWeightedTraceColumn.lean).
If a symmetric matrix P satisfies SP = 0, then [differences in the
row span of S](Matrices/RationalRowSpanComparison.lean) vanish under P.
[Compare weighted traces](Matrices/RationalTraceColumnComparison.lean)
this way at each power through the first restricted dimension to
[compare restricted determinants](Matrices/RationalRowSpanDeterminant.lean).

[Act by two retained kernels](Matrices/RationalKernelPairAction.lean).
The [product of good projections](Matrices/RationalKernelActionProjection.lean)
inherits regular idempotence and commutes with operators preserving
the action. Use [`determinant_of_pair_rows`](Matrices/RationalKernelActionDeterminant.lean)
for the resulting restrictions in two isometric actions.

[Check trace differences at each slot](Matrices/RationalSlotTraceComparison.lean)
using the [original columns](Matrices/RationalSlotImage.lean).
A row annihilating each slot is [fixed by the tensor of complements](Matrices/RationalSlotComplement.lean).
The [change of order](Matrices/RationalSlotSpan.lean) gives a row
combination for the [test annihilating the regular product](Matrices/RationalTensorComplementTest.lean).

[Sum matrices with a common kernel](Matrices/RationalSumAnnihilation.lean)
and [sum Gram matrices over translates](Matrices/RationalTranslatedGram.lean).
Use [`slotRows`](Matrices/RationalSlotRowWitness.lean) to compute row
coefficients for each tensor slot. If S annihilates the table, the
[trace row test](Matrices/RationalSlotTraceRows.lean) implies the
slot comparisons on that table.

For j < f, [insertion in slot j](Matrices/RationalSlotSum.lean)
commutes with finite weighted sums. A fixed right factor U
becomes the same right factor inserted in slot j.

For i < ab, divide i by b to get i = rb + t. The
[standard column at i](Matrices/RationalTensorStandardColumn.lean) is the tensor product of standard
columns r and t in dimensions a and b.

Fix the outer coordinates r and t. Acting by A on the middle
factor after [inserting a vector](Matrices/RationalSlotInsertion.lean) has the same effect as
applying A to the vector before insertion.

For r < a, i < m and t < b, [column i of the insertion](Matrices/RationalSlotInsertionColumn.lean)
is the standard column at r(mb) + ib + t.

A [section of D](Matrices/RationalSlotSection.lean) fixes r and t and lets the middle column
index vary. Right multiplication by the slot action of A
multiplies each section on the right by A.

Two matrices [agree if their sections agree](Matrices/RationalSlotSectionEquality.lean) for all r < a
and t < b. Two divisions recover the coordinates from any
in-range column index.

If the rows of every section lie in the row space of S,
[the full rows lie in the row space of the slot action of S](Matrices/RationalSlotSectionRows.lean).
A single inner inverse of S works for every section.

[Compute the energy of a Gram matrix](Matrices/RationalRowEnergy.lean)
as a squared norm. [Bound each term by the total](Matrices/RationalRowEnergySum.lean)
to recover [translated rows from the Gram sum](Matrices/RationalTranslatedGramRows.lean).
Use [closure under finite sums](Matrices/RationalRowSpaceSums.lean)
and [`slot_of_sum`](Matrices/RationalSlotRowSums.lean) to combine row
factorizations at one tensor position.

If a sum has its rows in a fixed space, [so does its average](Matrices/RationalRowAverages.lean).
For an upper left rectangular block, check row containment on
that block in every summand.

Let n be the code of a rational matrix P. Every entry has
denominator at most n + 1. If the entries are bounded in
absolute value by B/T with B(n + 1) < T, [P is zero](Matrices/RationalMatrixGap.lean).

Suppose E and Z have entrywise absolute bounds J/T and H
with T ≥ 1. For inner dimension b, [the product EZ](Matrices/RationalFractionalProduct.lean) has
entrywise bound bJH/T.

Let H be the height of Z and n the code of DZ. If GZ = 0
and every entry of D − G has absolute value at most
1/(bH(n + 1) + 1), then [DZ = 0](Matrices/RationalAnnihilationScale.lean). The bound depends only
on D, Z and their dimensions.

For the row space of S, use Z = I − HS with H an inner
inverse of S. A single approximation from that space within
the [computed tolerance](Matrices/RationalRowPrecision.lean) in every entry proves that all rows
of D belong to the space.

To test EF in a fixed row space, [test each row of E times F](Matrices/RationalIndividualRows.lean).
For symmetric E and W = EZ, [WᵀF = Zᵀ(EF)](Matrices/RationalReversibleRows.lean)
places the rows of the weighted sum in the same space.

[Factor a common weight out of a matrix sum](Matrices/RationalConstantWeight.lean).
Use `weighted_constant` when all weights represent the same rational,
even if their codes differ.

Let A be a row of natural counts with total c > 0. If each row of
B with positive count equals U/c, then
[the weighted sum AB equals U](Matrices/RationalNaturalRowNormalization.lean).
Rows with zero count are unrestricted.

For H such count rows with a common output U, their totals
may differ. If A stacks the rows and 𝟙 is the row of H ones,
[summing the counts first](Matrices/RationalNormalizedTotals.lean)
gives (𝟙A)G = HU.

If row i of E sums H > 0 count rows, take U to be row i
of W divided by H. When every row passes this test,
[W = EG](Matrices/RationalCountProduct.lean) even when H varies with i.

For a row Aᵢ and a square matrix Bᵢ at each label, the identities
AᵢF = W(BᵢT) [sum to (∑ Aᵢ)F = W((∑ Bᵢ)T)](Matrices/RationalSumFactors.lean).

If Aᵢ sums H count rows with common output W(VᵢT) at label i,
[the weighted identity](Matrices/RationalCountFactors.lean) is
(∑ Aᵢ)F = W((∑ hᵢVᵢ)T) for hᵢ equal to H as rationals.

[Group a flat sum](Matrices/RationalCountBlocks.lean) of kH count
rows into k blocks of length H when flat index iH + a reads
the same data as entry a of block i.

For normalized counts of moves with decorations,
[a bijection reversing accepted pairs](Matrices/RationalDecoratedCounts.lean)
for every source and target proves E = Eᵀ. The two directions
may have different bounds on moves and decorations.

[Use one reversal rule](Matrices/RationalDecoratedReversal.lean) for all ordered pairs. Check the
bounds, counts and reversal out of each source. Exchanging
the endpoints supplies the inverse.

[Count accepted decorations](Matrices/RationalArrowLists.lean) for each move and target.
Select rank zero to obtain a witness whenever the count is
positive. These counts use the bounds of the reversal rule.

[Test the move and matrix pair separately](Matrices/RationalArrowRule.lean). When reversal
exchanges the matrices, checking acceptance, bounds and
return of both coordinates gives the reversal test on
packed indices.

[Apply the coordinate check to the whole list](Matrices/RationalArrowTurns.lean). Testing
all in-range moves and decorations at each ordered pair
gives the decorated reversal for the resulting counts.

[Encode a pair of square matrices](Matrices/RationalBoundedArrowCode.lean) using the canonical codes
of their products with the identity on the left. Exchanging
the entries twice recovers the original valid code.

[Test validity by a bit](Matrices/RationalBoundedArrowTest.lean) and compute a cap for canonical
codes of integer matrices from the dimension and a bound
on the absolute values of the entries.

[Assemble the count matrix](Matrices/RationalCountAssembly.lean) from each source's list of count
rows. Its entries are the natural column totals. With a common
list length across labels, the same construction supplies the
row at each label.

[Compare the masses of two count rows](Matrices/RationalArrowMass.lean) by matching the
accepted arrows at each source. A nonzero count makes both
totals positive and permits division by either total.

[Divide raw rows by ordinary arrow counts](Matrices/RationalArrowSupport.lean). If a move of
mass c selects only rows U with ordinary count c, the quotient
is U/c on its support. Other rows are unrestricted.

[Construct Z](Matrices/RationalCountNormalizer.lean) by dividing each row of W by its degree
and then by its ordinary count. For positive degrees and move
masses, W = EZ follows if supported endpoints preserve degree
and weight and have ordinary count equal to the move mass.

For a balanced list of kH moves, check that every move in
block p selects only raw rows S(LₚT). Then
[`transportBlocks.factors`](Matrices/RationalCountTransport.lean) supplies the normalized factors
for all labels using the same list of moves.

When OA = AO and BA = I, replacing X by AXB
[preserves the trace weight](Matrices/RationalConjugateWeight.lean) tr(OX).

If a permutation P preserves the weight codes and F(Pj) = G(j)
for each index, [the weighted matrix sums agree](Matrices/RationalWeightedReindex.lean) even when the
families F and G use different parameters.

A [constant family of N square matrices](Matrices/RationalConstantMatrixAverage.lean) with value A has sum
NA for every N and average A for N ≥ 1. Entrywise rational
equality suffices.

With the same column weights in each row, [average the weighted row sums](Matrices/RationalAverageWeightedRows.lean)
by taking the weighted sum of the column averages.
Either index range may be empty.

Entrywise equality at each index allows [replacement of a matrix family](Matrices/RationalWeightedAgreement.lean)
in an average or a sum with fixed weights.

Compute an [entry of a weighted matrix sum](Matrices/RationalWeightedEntry.lean) by summing the
corresponding weighted scalar entries. Termwise rational
equality suffices for exact equality of the sum codes.

If H(k) agrees rationally with c(k) tr(V(k) O) at each index,
[summing H](Matrices/RationalTraceWeightedMatch.lean) gives the exact code for tr((∑ₖ c(k) V(k)) O).

To [test the difference H of two trace columns](Matrices/RationalTraceKernel.lean), take
P = I − R⁻R and W = PPᵀH. If the traces of the two
weighted operators against their respective tests agree,
Hᵀ lies in the row space of R.

For rectangular X, [read entry (i,j) of (∑ₖ Fₖ)X](Matrices/RationalMatrixSumProductEntry.lean) by summing
the corresponding entries of FₖX. Each summand may use
any code for the same rational value.

For X = ∑ᵢ cᵢFᵢ and Y = ∑ᵢ cᵢGᵢ, [deduce tr(PX) = tr(QY)](Matrices/RationalCommonTraceWeights.lean)
by checking tr(PFᵢ) = tr(QGᵢ) at every index.

For [mixed moments tr(PAⁱTʲ) and tr(QBⁱSʲ)](Matrices/RationalMixedCharacterMoments.lean), assume matching
generator traces, shared tables for right multiplication by
A,B and T,S, and PT = TP and QS = SQ. With i ≥ 0 and j ≥ 1,
only T and S need expansions with matching coefficients.

For invertible G and GD = AᵀG, [compute the symmetrized test](Matrices/RationalAdjointPower.lean)
as Xₖ = Aᵏ + Dᵏ.

For two invertible metrics, [propagate matching generator traces](Matrices/RationalPowerTestCharacters.lean)
from P,Q to XₖP,YₖQ. Use one shared table for right
multiplication by A,B and another for their adjoints.

Add a shared table and matching expansions for T,S.
If PT = TP and QS = SQ, [the mixed traces agree](Matrices/RationalPowerTestMoments.lean)
for every degree k, first exponent i ≥ 0 and second
exponent j ≥ 1.

For a left action, [construct the three tables](Matrices/RationalPowerTestTables.lean) from
expansions of A, its adjoint and T. The data are
independent of k, i and j.

For LB = I and E(X) = BXL, [compress the test W to LWB](Matrices/RationalRestrictedMixedTrace.lean).
This preserves the product trace for i ≥ 0 and j ≥ 1.
Commutation of W with E(T) gives commutation of LWB with T.

To [compare the ambient mixed traces](Matrices/RationalRestrictedPowerTables.lean), use these left
inverses and commutation laws on both sides. Supply
invertible metrics, matching table data and equal
generator traces for the compressed tests.

To [recover equality of projected traces](Matrices/RationalProjectedTraceApproximation.lean) x = tr(AⁱP) and
y = tr(BⁱQ), choose one list of pairs with tr(UₖP) = tr(VₖQ).
Apply the same coefficients on both sides and approximate
each target within 1/(2·den(x)·den(y) + 1). The list and
coefficients may vary with i.

At any model point, [`determinants_of_approximations`](Matrices/RationalProjectedMomentModels.lean) allows separate lists for each degree through the first dimension, including degree zero. Each list needs equality of only the first projected moment of each pair.

If a permutation pairs two lists of matrices by the adjoint law, [`adjoints_weighted`](Matrices/RationalWeightedAdjoints.lean) transports the coefficients by its inverse, even for a singular form.

For an action closed under adjoints by a permutation, [`testTables_of_adjoint_action`](Matrices/RationalActionAdjointTables.lean) constructs all three transition tables from expansions of just the two original operators and a nonsingular form.

Theorem [`scaled_integral`](Matrices/RationalDiagonalScaling.lean) proves prime integrality of a matrix after diagonal row and column scaling. Each nonzero entry must offset the valuations of its two multipliers.

Theorem [`rowScales_spec`](Matrices/RationalRowScales.lean) constructs a nonsingular diagonal scaling from the least order of each row, computes its signed determinant valuation and proves integrality of the scaled matrix.

Theorem [`completeBasis_gram_bounded`](Matrices/RationalCompletedBasisBound.lean) bounds the Gram determinant of a computed basis by separate powers of the initial column cap and the metric diagonal cap.

Theorem [`change_metric`](Matrices/RationalGramVolume.lean) cancels the common basis from two Gram valuations when the operators have equal determinant, leaving exactly the change in metric volume.

Theorem [`row_column_floor`](Matrices/RationalRowColumnFloor.lean) bounds the determinant valuation by extracting common factors from the rows and then the residual columns.

Theorem [`changed_bound`](Matrices/RationalGramRowFloor.lean) transfers a prime estimate from a local Gram matrix after two changes of coordinates and successive row and column scans.

Theorems [`scan_below`](Matrices/RationalScanMultiplier.lean) and `scan_above` certify determinant orders using a rational multiplier prescribed by signed row and column costs.

Theorem [`divide_cyclic_power_bound`](Matrices/RationalCyclicClearance.lean) removes a common clearing from a powered cyclic bound and retains a specified allowance.

Theorem [`gram_order`](Matrices/RationalMeasuredLattice.lean) splits the local Gram order into twice the signed row lattice order and a nonnegative residual from the integral span.

Theorem [`normalized_order`](Matrices/RationalMeasuredContent.lean) accounts for the clearing once per column in the signed order and leaves the integral Gram residual unchanged.

Theorem [`cleared_power_bound`](Matrices/RationalCyclicGramPower.lean) bounds powers of the normalized Gram determinant by the cyclic factor alone.

Theorem [`meets_target`](Matrices/RationalContentMultiplier.lean) prescribes a rational multiplier using signed orders of a rectangular lattice and proves the required order inequalities at all primes.

Theorem [`product_price`](Matrices/RationalCyclicProductPrice.lean) combines a cyclic Gram bound with the remaining rational allowance for two groups of columns.

Theorem [`inverse_spec`](Matrices/RationalMeasuredInverse.lean) normalizes a rectangular lattice by a prime-dependent inverse whose determinant order is the negative signed lattice order.

Theorem [`weighted_images`](Matrices/RationalSliceTransport.lean) transports all polynomial coefficient maps through one rectangular change that makes the input columns integral.

Theorem [`paired_floor`](Matrices/RationalMeasuredPair.lean) adds the signed lattice order to the short column gain on both sides of a monic norm.

[`changed_coefficient`](Matrices/RationalCoefficientRows.lean) identifies every coefficient after a constant right change with an entry of one rectangular product.

[`weighted_of_coefficients`](Matrices/RationalCoefficientWeights.lean) and `coefficients_of_weighted` prove both directions between weighted polynomial columns and integral scaled coefficient rows.

[`coefficient_minimum`](Matrices/RationalCoefficientCost.lean) proves that the computed integral change of basis has least determinant order among all nonsingular integral changes clearing the table.

[`separate_floor`](Matrices/RationalSeparateIndices.lean) subtracts the sum of two independent determinant orders in a lower bound for the original norm valuation.

[`projected_greedy_rank`](Matrices/RationalProjectedReadout.lean) gives full column rank after a second measurement with a left inverse on the projected space.

[`frame_norm`](Matrices/RationalConstantGramIndex.lean) evaluates the monic Gram norm of two constant polynomial frames as the cross determinant raised to the degree of the modulus.

[`pair_cost_floor`](Matrices/RationalPairClearing.lean) computes separate clearing matrices and charges only the sum of their determinant orders to the monic norm.

[`cost_shift`](Matrices/RationalShiftedImages.lean) bounds the least coefficient cost by the cost of clearing a source matrix at a complementary exponent.

[`pair_fits_of_maps`](Matrices/RationalCoefficientGain.lean) transfers the full signed lattice allowance to a single test on the two coefficient tables, even for maps at a lower exponent.

For a well-formed rational matrix with graph divisor one, [`gram_natural_bounds`](Matrices/RationalUnitGraphGram.lean) converts a positive rational Gram bound into bounds on an integer with denominator one.

For a full column rank matrix with unit graph divisor, [`integral_residual_floor`](Matrices/RationalIntegralMultiplier.lean) pays the prescribed orders using a multiplier supported below the cutoff. It retains the entire residual order of the Gram determinant.

The theorem [`integral_divisor_floor`](Matrices/RationalIntegralDivisor.lean) lets an integral selection use a divisor supported at or above the cutoff, provided the target orders there allow its multiplicities. The residual Gram order is retained at every prime.

The inequality [`multiplier_le_power`](Matrices/RationalMultiplierSaving.lean) preserves local savings in the comparison with a power of the prescribed product for a matrix of full column rank and unit graph divisor.

The identity [`generated_action`](Matrices/RationalGeneratedRestriction.lean) removes the coordinate readers from the action of a factored operator on a stable subspace of its image.

The theorem [`det_nonzero`](Matrices/RationalFrameRestriction.lean) proves that a frame operator is nonsingular on any stable subspace of the column span, including for a dependent generating family.

The theorem [`Span.compression_preserves`](Matrices/RationalRegularResponse.lean) allows an equivariant rectangular return map before compression to a regular span.

The identity [`volume_order`](Matrices/RationalFrameVolume.lean) separates the determinant of a frame action from the original Gram determinant and the contribution of the change of basis.

The bound [`completion_from_pool`](Matrices/RationalFrameLengths.lean) selects independent short columns from a pool and derives the required positivity and diagonal bounds from squared lengths.

The estimate [`selected_frame_cap`](Matrices/RationalFrameProjectionCap.lean) bounds squared lengths after basis selection and commuting projection by those of the original Gram matrix columns.

The theorem [`pullback_factor_at`](Matrices/RationalPulledFactor.lean) preserves the inner dimension of a matrix factorization under independent repetitions of rows and columns.

The identity [`energy_pairing_transport`](Matrices/RationalEnergyPairing.lean) compares weighted operators cBB* using a similarity between the adjoint images of their columns, allowing different ambient dimensions.

The identity [`combine_factor`](Matrices/RationalRowProducts.lean) passes a common right factor through weighted sums whose number of summands varies by row.

The construction [`synthesis`](Matrices/RationalRowSynthesis.lean) collects weighted sums into columns, including repeated contributions. A normalized factorization of the evaluations gives a rank test for the pairing.

The identity [`combine_split`](Matrices/RationalRowAction.lean) factors each table into a weighted first sum followed by a right matrix specific to that row.

The rule [`actRows_left`](Matrices/RationalRowCommutation.lean) moves a left multiplier through separate right actions when every pair of rows it mixes uses equal right matrices.

The similarity [`scalar_similarity`](Matrices/RationalComplexSimilarity.lean) computes the squared norm multiplier for complex scalar multiplication on a realified form.

The identity [`scalarAction_realify`](Matrices/RationalTwistCommutation.lean) moves a complex scalar through any rectangular realified map. The square case extends to the inverse of a nonsingular form.

The support test [`repeated_at`](Matrices/RationalTwistSupport.lean) shows that complex scalar multiplication only mixes rows with a common right matrix when the matrix is repeated on each pair of coordinates.

The comparison [`normalized_similarity`](Matrices/RationalNormalizedImages.lean) constructs Q⁻¹P from equal normalized images and computes its multiplier as a quotient of the two Gram multipliers.

The identity [`twisted_image`](Matrices/RationalTwistedRowSums.lean) reduces the normalized adjoint image to a common table when the first sums agree after complex scaling and the second factors are shared.

The comparison [`twisted_pairing`](Matrices/RationalTwistedPairing.lean) computes the ratio between paired forms of two weighted assemblies from their first sums, allowing different ambient dimensions and class counts.

The formula [`evaluation_gram`](Matrices/RationalEvaluationGram.lean) represents a weighted pairing in the dual metric on evaluation columns before applying the inverse form.

The comparison [`twisted_evaluations`](Matrices/RationalNormalizedEvaluations.lean) uses the weighted tables directly at the second twist, avoiding the construction of a second ambient metric and lift.

The identity [`insertion_gram`](Matrices/RationalTensorColumn.lean) computes the pullback of a product metric along the map that tensors with one fixed vector.

The bound [`compose`](Matrices/RationalOperatorBound.lean) multiplies squared operator bounds when two maps use the same metric in the intermediate space.

The identity [`class_gram`](Matrices/RationalClassInsertion.lean) computes the metric on a vector inserted at a single class. The reciprocal stabilizer weight makes this map a contraction.

The estimate [`adjoint_operator`](Matrices/RationalAdjointOperator.lean) transfers a squared norm bound to the metric adjoint. The theorem `scaled_energy_operator` bounds a scaled product with the adjoint.

The projection [`read_contraction`](Matrices/RationalTupleProjection.lean) controls a tuple component independently of the number of components.

The estimate [`component_bound`](Matrices/RationalTensorComponent.lean) reads a tuple component, tensors with a vector and applies a linear map. The estimate `deposit_bound` places the result at one weighted class.

The theorem [`sum_bound`](Matrices/RationalSumOperator.lean) bounds the squared norm of a sum of N rectangular maps by N² times their common squared norm bound. It also applies to an empty sum.

The identity [`synthesis_sum`](Matrices/RationalSynthesisSum.lean) writes a matrix of weighted columns as a sum of rectangular maps, filling the ends of shorter lists with zero.

The estimate [`assembly_bound`](Matrices/RationalSynthesisBound.lean) controls the scaled product of a weighted sum with its metric adjoint using the maximum list length and a common bound for the summands.

The test [`pieceBounds_of_slots`](Matrices/RationalOperatorPieces.lean) handles empty slots and maps supported on a single tuple component and a single output class.

The identity [`realify_tuple`](Matrices/RationalRealifiedTuple.lean) equates the tuple of realified metrics with the realification of the tuple metric. The theorem `realify_tuple_pieces` transfers the bounds without permuting columns.

The bound [`multiplier_bound_of_operator`](Matrices/RationalMultiplierBound.lean) tests a normalized determinant multiplier using a squared operator bound and a scalar inequality.

The bound [`multiplier_bound_of_rates`](Matrices/RationalMultiplierRate.lean) uses logarithmic estimates for a compressed determinant and its scalar correction with one rounding charge for the reciprocal ceiling.

The theorem [`completion_of_pairing`](Matrices/RationalLiftLengths.lean) checks both column bounds in the ambient metric. The variant `completion_of_paired_pool` selects independent short columns from a larger pool.

The estimate [`multiplier_of_pieces`](Matrices/RationalAssemblyRate.lean) prices the list length, the squared operator bound of one piece and the two scalar factors in a normalized determinant.

The construction [`slices`](Matrices/RationalScheduledRows.lean) tabulates one coordinate over a common list of rectangular matrices. The lemma `slice_row` recovers the row of the original matrix.

The lemmas [`scheduled_factors`](Matrices/RationalScheduledProducts.lean) and `scheduled_split` transfer matrix products and row factorizations at each list position to the coordinate tables.

The identity [`scheduled_piece`](Matrices/RationalScheduledOperator.lean) identifies the operator at one position with the transpose of the corresponding matrix. The estimate `scheduled_bound` transfers the operator bounds to the tables.

The identity [`scheduled_sum`](Matrices/RationalScheduledSum.lean) computes the combined table as the matrix sum of the original list, also allowing a different encoding of the parameters.

The identity [`deposit_evaluation`](Matrices/RationalClassRestriction.lean) evaluates a map supported on one class using its local metric, its reciprocal weight and the appropriate component of the value table.

The identities [`classMap_evaluation`](Matrices/RationalClassRepresentative.lean) and `classMap_gram` show that multiplying a representative by its stabilizer order cancels the class weight in the pairing and leaves just one factor of the order in the squared norm.

The identity [`transport_evaluation`](Matrices/RationalClassTransport.lean) removes an isometry from an equivariant pairing. The estimate `transport_bound` charges the class order once in the squared norm.

The construction [`matrices`](Matrices/RationalRepresentativeList.lean) places transported contributions at their chosen classes. The theorem `entry_evaluation` evaluates a contribution in its original coordinates.

The estimate [`representative_bound`](Matrices/RationalRepresentativeBound.lean) controls the list of transported maps using the class orders and bounds before transport.

The factorization [`representative_factors`](Matrices/RationalRepresentativeValues.lean) derives all the coordinate evaluations of a list of representatives from the local values and the maps before transport.

The theorem [`representative_separated`](Matrices/RationalRepresentativePairing.lean) reduces a normalized comparison to the sum of the first matrices, a family of shared right factors and evaluations at the original representatives.

The theorem [`fixed_evaluation`](Matrices/RationalFixedTensor.lean) computes the evaluation of a tensor map after fixing one vector by contracting that vector against slices of the full evaluation.

The identity [`transfer`](Matrices/RationalRowTransfer.lean) carries a row action through a rectangular map when the right factors coincide at each pair of indices joined by a nonzero entry.

The support tests [`insert_support`](Matrices/RationalInjectionSupport.lean) and `inject_support` identify the possible nonzero entries of tensor and tuple insertions.

The lemmas [`inject_carries`](Matrices/RationalTensorRowAction.lean) and `contraction_carries` identify the row factors that pass through component insertion and tensor contraction.

The theorem [`fixed_pairing`](Matrices/RationalTransportedTensor.lean) pulls a first vector and a tuple injection through the factorization of a tensor evaluation, preserving the second factors.

The functions [`fixedMap`](Matrices/RationalTensorSchedule.lean), `leftTable` and `rightTable` compute the map at a fixed vector and the two coefficient tables. The theorem `actions` proves their row factorization.

The theorem [`values_input`](Matrices/RationalTensorEvaluations.lean) derives the entire list of evaluations for any choice of first vectors from tests on the full tensor maps.

The lemma [`caps_input`](Matrices/RationalTensorScheduleBounds.lean) transports bounds on the individual maps at fixed vectors into the list of local tests.

The construction [`comparison_tables`](Matrices/RationalTensorClassTables.lean) produces both the normalized factorization and the real operator estimate for the same tensor data.

The function [`peak`](Matrices/RationalColumnPeak.lean) chooses a row of maximal squared value in a specified column. The lemma `zero_of_peak` propagates vanishing from that row to any other row of the column.

The theorem [`zero_of_decrease`](Matrices/RationalPeakDecrease.lean) proves that equal matrices vanish when the second has a strictly smaller relative bound at one selected maximum of each column of the first.

The criterion [`full_of_peaks`](Matrices/RationalPeakRecovery.lean) gives full column rank when samples separate the source and their reconstruction error contracts at a maximum of each sampled kernel column.

The theorem [`coefficients_full_of_peaks`](Matrices/RationalPeakCoefficients.lean) tests the unweighted row action on the right factor before applying the inverse metric. This gives the rank condition for the normalized coefficient product.

The theorem [`small_of_tolerances`](Matrices/RationalPeakTolerance.lean) bounds every entry when a reconstruction error agrees with the samples and satisfies a squared bound with an additive tolerance at each column maximum.

The inequality [`paired_peak_bound`](Matrices/RationalPairedPeak.lean) shows that pairing the largest real coordinate with its companion gives a complex sample of squared modulus at least half that of any sample in the column.

The test [`pairedTolerances`](Matrices/RationalPairedTolerance.lean) allows tiny complex samples and requires a squared contraction with an additive error only on the selected significant samples.

The theorem [`small_of_paired`](Matrices/RationalPairedBounds.lean) converts one complex estimate per column into bounds on every real coordinate of the samples.

The theorem [`rank_bound_of_small_entries`](Matrices/RationalIdempotentGap.lean) bounds the rank of any rational idempotent by bounding its trace, including for oblique projections.

The test [`full_of_small_diagonal`](Matrices/RationalSelectedKernelGap.lean) uses only the diagonal of the computed kernel projector. Its diagonal entry in every nonzero column equals one.

The inequalities [`smallEntries_left_mul`](Matrices/RationalFractionalOperations.lean) and `smallEntries_add` preserve the common denominator when applying a bounded matrix and adding a second error.

The estimate [`read_samples`](Matrices/RationalSampleReader.lean) combines an approximation to a left inverse with a bound on sampled columns. The error from the reader depends on the original matrix height.

The results [`sampled_rank`](Matrices/RationalSampledKernel.lean) and `full_of_samples` control the rank of the kernel and certify full column rank from an approximate left inverse to the sample map.

The theorem [`full_of_complex_samples`](Matrices/RationalNoisyRecovery.lean) proves full column rank from tests at significant complex samples and an approximate left inverse with a sufficient precision bound.

The result [`paired_of_means`](Matrices/RationalPairedMean.lean) transfers estimates for individual terms of a finite mean to the selected complex samples. Only samples outside the tolerance require the mean identity.

The test [`coefficients_full_of_means`](Matrices/RationalMeanCoefficients.lean) certifies independence of normalized coefficient columns from finite averaging identities and a bounded approximate reader on the unweighted samples.

The rank criterion [`rank_of_rotations`](Matrices/RationalRotatedSamples.lean) uses a finite average at each significant complex sample and pointwise bounds for the factors of each weighted sum.

Theorem [`paired_of_kernels`](Matrices/RationalKernelSamples.lean) deduces the complex sample bounds from two approximate kernel identities at each significant paired maximum.

The test [`coefficients_full_of_kernels`](Matrices/RationalKernelCoefficients.lean) proves independence of the normalized coefficient columns from kernel comparisons for the raw row action and approximate recovery of the samples.

The estimate [`smallEntries_left_mass`](Matrices/RationalRowMass.lean) bounds the product using the sum of the absolute weights in each left row, independently of the inner dimension.

The criterion [`full_of_reference_recovery`](Matrices/RationalSampleMassRecovery.lean) recovers the action of a fixed injection on the kernel from a small sample table and a matrix with bounded row sums.

The theorem [`coefficients_full_of_reference_samples`](Matrices/RationalReferenceKernel.lean) combines approximate kernel sums with weighted recovery of a fixed matrix. Its required accuracy can be chosen before the sample count.

The theorem [`comparisons_of_cover`](Matrices/RationalPairedCover.lean) derives the translated value bounds from approximations at half the tolerance by values no larger in magnitude than paired samples.

The identity [`period_samples_zero`](Matrices/RationalPeriodKernel.lean) shows that paired samples formed from combinations of period rows vanish on the kernel.

The estimate [`period_error_bound`](Matrices/RationalPeriodApproximation.lean) controls the varying kernel sum by allowing a different linear combination of the same period rows at each rotation.

The theorem [`kernel_test_of_profiles`](Matrices/RationalPeriodComparison.lean) derives the comparison test from a sample cover, polynomial approximations on a common grid, a scalar normalization estimate and period row approximations.

The theorem [`kernel_checks_of_profiles`](Matrices/RationalProfileChecks.lean) supplies all the kernel comparisons in the rank test with a single sample count and precision chosen separately for each significant column.

The theorem [`period_fit`](Matrices/RationalPeriodResidual.lean) turns a bound on the difference of the original rows into an error bound for a complex sample on a kernel column.

The theorem [`period_errors_of_rows`](Matrices/RationalPeriodRotationRows.lean) derives all rotation tests from entrywise period approximations and the bound on the kernel matrix.

The theorem [`cover_of_direct`](Matrices/RationalDirectSampleCover.lean) turns a bound on the change of the weights under rotation into a paired sample cover.

The estimate [`aggregate_period_bound`](Matrices/RationalAggregatePeriod.lean) uses one pair of rows for an entire average before projection onto the kernel.

The theorem [`exponential_kernel_test`](Matrices/RationalExponentialKernelTest.lean) generates the fixed weights and tests the translated sum against one aggregate period.

The theorem [`paired_of_exponential`](Matrices/RationalExponentialColumn.lean) controls a significant column peak on a grid computed for this column.

The estimate [`small_of_exponential`](Matrices/RationalExponentialChecks.lean) bounds every entry using normalized exponential averages with independent column data.

The theorem [`coefficients_full_of_exponential_samples`](Matrices/RationalExponentialRank.lean) derives column rank from geometric estimates for the computed averages and recovery of a fixed reference matrix.

[`full_local_frame`](Local/RationalLocalFrame.lean) proves full column rank for a scaled local row basis completed by identity columns and zero rows.

[`local_frame_norm_order`](Local/RationalLocalFrameIndex.lean) evaluates the determinant norm order of a constant completed frame from the signed lattice order and the scaling exponent.

The bound [`scaled_restriction_floor`](Local/RationalScaledRestriction.lean) deducts the cost of clearing the scaled operator on a stable summand from the dimension times its chosen order.

The bound [`restriction_of_scaled_correction`](Local/RationalRestrictionCorrection.lean) charges a local denominator only in the dimensions needed to factor the correction on the saturated input space.

The estimate [`computed_order_of_rank`](Local/RationalRestrictionRank.lean) uses the rank of the correction on the chosen columns and a computed clearing exponent.

The bound [`cost_of_mod_factor`](Local/RationalModularFactorCost.lean) uses a factorization of the cleared matrix modulo a prime power to pay for just the intermediate dimension.

The inequality [`response_order`](Local/RationalResponseOrder.lean) bounds the order of a restricted product using one divisor on the image of the first factor.

The inequality [`restriction_product`](Local/RationalRestrictionProduct.lean) bounds the cost of a composite by the costs on the input space and on a space containing the intermediate image.

The exact formula [`return_gain`](Local/RationalSaturatedGain.lean) adds the signed lattice orders of the two maps on their saturated input spaces.

The inequality [`frame_order`](Local/RationalModularFrame.lean) counts the loss of rank modulo a prime power twice in the prime order of a restricted frame determinant.

The theorem [`cost_of_two_factors`](Local/RationalAdditiveCost.lean) charges two summands modulo a prime power according to their separate ranks and local denominators.

The bound [`block_cost`](Local/RationalKernelCongruence.lean) uses the rank of the table indexed by copies when the entries of a regular kernel are independent of relative position modulo a prime power.

The identity [`metric_order`](Local/RationalSaturatedMetric.lean) splits the order of a nonsingular pullback into twice the row lattice order and the order of the form on the saturated span.

The identity [`paired_lattice_order`](Local/RationalPairedOrder.lean) evaluates a fixed Gram determinant times a multiplier through a proportional local pairing and retains its entire residual order.

The bound [`completion_order`](Local/RationalCompletionOrder.lean) measures the initial columns after a local map and charges a common denominator only for the extra columns.

The estimate [`paired_short_floor`](Local/RationalPairedShortBlock.lean) cancels the order of the local lift against the completion and charges the form only on the saturated span.

The bound [`short_chain_order`](Local/RationalShortChainOrder.lean) combines the local order of the short columns with a sum of signed charges for individual lifts. It only requires factorizations of the two normalized determinants.

The bound [`scaled_energy_form_cost`](Local/RationalEnergyIntegral.lean) controls the cost of a weighted operator using scaled dual columns and a common denominator for the ambient metric.

The criterion [`integral_dual_metric`](Local/RationalDualIntegral.lean) proves integrality of a scaled inverse metric from scaled dual columns without an ambient denominator test.

The rule [`combine_mod_factor`](Local/RationalRowCongruence.lean) combines separate table congruences with a common right factor. Each row pays only for the prime power that clears its own weights.

The test [`evaluation_test`](Local/RationalEvaluationCongruence.lean) deduces integrality and a congruence for the restricted evaluation columns from the individual tables and an integral comparison matrix.

For i < m, [identify a given row with row i of a weighted sum](Matrices/RationalSingleRowSum.lean)
of m × m matrices by checking a scalar identity at each column.
The row belongs to any common row space containing the rows
of all summands.

To [compute a column of masked sums](Matrices/RationalMaskedColumn.lean), multiply the matrix
of indicators by the column of rational weights.


[Bound the discarded coefficient directly from the retained fraction](Matrices/RationalSeedCoverage.lean).
[Project by fibers](Matrices/RationalFiberProjector.lean), [control the orbit of supported columns](Matrices/RationalOrbitSupport.lean) and [locate the support of both lifted coefficients](Matrices/RationalLiftSupport.lean).
[Restrict an orthogonal projection to coordinates](Matrices/RationalCoordinateProjection.lean), [weight its diagonal trace](Matrices/RationalWeightedDiagonalTrace.lean) and [compute the resulting compression traces](Matrices/GaussianCutKernel.lean).
[Commute an invariant weight through a permutation](Matrices/RationalInvariantMask.lean) and [restrict a translation-stable kernel](Matrices/GaussianInvariantCut.lean).
[Factor a positive form in four copies](Matrices/RationalFourSquareFrame.lean) using [the four-square identity](Matrices/RationalQuaternionGram.lean). [Normalize the selected columns](Matrices/RationalFourCopyIsometry.lean) and [form a Gaussian rational basis](Matrices/GaussianFourCopyBasis.lean).
[Embed a list of selected coordinates](Matrices/RationalCoordinateEmbedding.lean), [recover the repeated blocks](Matrices/RationalRepeatedRestriction.lean) and [pack a basis into the original space](Matrices/GaussianPackedBasis.lean).
[Pack the first classes](Matrices/RationalClassMask.lean) and [verify that each retained translation preserves them](Matrices/GaussianClassSelection.lean).
[Recover the integral dimension from the density](Matrices/RationalDensityDimension.lean).
[Decode addresses in a rectangular segment](Matrices/TableAddressRange.lean).
[Normalize canonical Gaussian tables at unit scale](Matrices/GaussianSourceIdentity.lean).
[Identify the common block on each coset](Matrices/RationalSampleBlocks.lean).
[Read its entries on the two located elements](Matrices/RationalLocatedSample.lean).
[Count the selected coordinates by their trace](Matrices/RationalMaskCount.lean).
[Translate a supported coefficient](Matrices/RationalSupportedTranslation.lean) and [restrict its matrix defect](Matrices/RationalSupportedDefect.lean) at any group index.
[Take the metric adjoint of a map intertwining two isometries](Matrices/RationalIntertwiningAdjoint.lean).
[Test the sampled defect](Matrices/RationalSampledDefect.lean) and [construct the two supported models](Matrices/RationalSampledModels.lean).
[Compute the mass of a cut](Matrices/RationalCutMass.lean), [deduce the sampled error bound](Matrices/RationalSampledMass.lean) and [assemble filtered tests](Matrices/RationalFilteredModels.lean).
[Derive the sampled row identities from intertwining on the retained ranks](Matrices/RationalFilteredAction.lean).
[Combine both sample tests with one translation law](Matrices/RationalFilteredPair.lean).
[Restrict a model without changing the weighted error on its support](Matrices/RationalWeightedRestriction.lean).
[Control the squared norm of a perturbed matrix](Matrices/RationalSquaredDefect.lean), [sum rowwise errors](Matrices/RationalAverageRows.lean) and [allow distorted translations](Matrices/RationalApproximateRows.lean). [Apply one averaging criterion to Gram and projection errors](Matrices/RationalApproximateMoments.lean).
[Use a quarter turn for multiplication by i](Matrices/RationalQuarterTurn.lean) and [realify a complex matrix](Matrices/RationalRealification.lean). [Repeat the same orbit](Matrices/RationalRepeatedOrbit.lean) or [transfer the complex orbit bound to real coordinates](Matrices/RationalRealOrbit.lean).
[Multiply realified matrices](Matrices/RationalRealProducts.lean), [transfer rotation bounds](Matrices/RationalRealRotationBounds.lean) and [test paired rows](Matrices/RationalRealRotationRows.lean). [Sum Gaussian entry energies](Matrices/GaussianMatrixEnergy.lean) to [compute the sampled mass](Matrices/GaussianMatrixMoment.lean).
[Control both rotation residuals by their total squared magnitudes](Matrices/GaussianRotationTests.lean) or by [individual entry radii](Matrices/GaussianMatrixEntryBounds.lean).
[Compute Gaussian products](Matrices/GaussianMatrixPartsProduct.lean), [adjoints and differences](Matrices/GaussianMatrixPartsAdjoint.lean) for [the rotation residuals](Matrices/GaussianRotationMatrices.lean). [Express the orbit estimate](Matrices/GaussianOrbitMoment.lean) using [the compressed matrices](Matrices/GaussianOrbitCompression.lean) and [compute both coordinates](Matrices/GaussianMatrixCoordinates.lean).
[Realify a weighted sum](Matrices/RationalRealAverages.lean), [compute Gaussian averages](Matrices/GaussianMatrixAverage.lean) for [the sampled tests](Matrices/GaussianSampledAverages.lean) and [identify the compressed errors](Matrices/GaussianCompressionErrors.lean). [Keep the actual real rank](Matrices/GaussianOrbitRank.lean) for [two copies of the regular representation](Matrices/RationalRegularGaussian.lean).
[Compare compressed rows](Matrices/GaussianCompressionRows.lean), [restrict sampled rows](Matrices/GaussianSampledCuts.lean) and [transfer the rotation tests](Matrices/GaussianSampledRotationTests.lean). [Estimate a selected span using a Gaussian source](Matrices/RationalSpanGaussian.lean).
[Restrict the compressed matrices along an isometry](Matrices/GaussianCompressionEmbedding.lean) to [read every translate in the selected regular span](Matrices/RationalSpanCompression.lean).
[Select the identity columns](Matrices/RationalBlockOrigins.lean) of [a kernel of translates](Matrices/RationalGeneratingKernel.lean) to [recover its generators after a change of basis and a scalar normalization](Matrices/RationalGeneratedSpan.lean).
[Compensate a nonzero change of input scale](Matrices/GaussianSourceScale.lean) in the outer Gaussian normalization.
[Clear the realified source with a prescribed denominator](Matrices/GaussianIntegralSource.lean). [Integral quaternion factors](Local/RationalIntegralQuaternion.lean) and [extensions along integral isometries](Local/RationalIntegralIsometry.lean) preserve integer entries.
[Build an orthonormal frame by a rectangular correction](Matrices/RationalCenteredFrame.lean), [compute its complementary projection](Matrices/RationalCenteredProjection.lean) and [define the repeated centered grid](Matrices/RationalCenteredGrid.lean).
[Repeat an identity block](Matrices/RationalRepeatedIdentity.lean), [construct a four-copy centered frame](Matrices/RationalQuaternionCenter.lean) and [prove its denominator bound](Matrices/RationalCenteredDenominator.lean).
[Tensor the isometries](Matrices/RationalTensorFrame.lean), [combine the two contrasts](Matrices/RationalContrastPair.lean) and [average repetitions](Matrices/RationalUniformRepetitions.lean) to obtain [the integral grid frame](Matrices/RationalGridFrame.lean).
[Read a repeated grid entry](Matrices/RationalGridReading.lean) and [compute its scalar coefficient](Matrices/RationalGridCoefficient.lean).
[Compress an operator](Matrices/RationalLiftCompression.lean), [compare determinant ratios](Matrices/RationalLiftRatio.lean) and [isolate their multiplier](Matrices/RationalLiftMultiplier.lean). [Clearing a determinant](Local/RationalDeterminantClearing.lean) on a [restricted lattice](Local/RationalRestrictedClearing.lean) gives a [finite valuation estimate](Matrices/RationalLiftValuation.lean).
[Bound a determinant](Matrices/RationalLiftDeterminantBound.lean) in a [Gram metric](Matrices/RationalMetricDeterminantBound.lean) by the [energy of the ambient map](Matrices/RationalCompressionEnergy.lean) and [price the multiplier](Matrices/RationalLiftLogarithm.lean).
[Apply the rational product formula to the multiplier](Matrices/RationalLiftHeight.lean).
[Factor a projected pairing](Gram/RationalProjectedPairing.lean) and [restrict the columns to a span](Local/RationalRestrictedColumns.lean) to [bound the valuation of the Gram determinant](Gram/RationalProjectedValuation.lean).
[Identify the restriction costs with valuations of a single graph divisor](Local/RationalRestrictedDivisor.lean).
[Estimate the projected determinant on an operator image](Gram/RationalProjectionImage.lean).
[Control the compensated inverse ratio by two test columns](Gram/RationalProjectedRatio.lean).
[Insert that compensation in the compressed determinant estimate](Matrices/RationalLiftCompensation.lean).
[Transfer a signed height using an integral comparison and an energy estimate](Matrices/RationalLiftTransfer.lean).
[Factor the chain volume into the individual Gram determinants](Matrices/RationalChainVolume.lean).
[Cancel the normalizations and compare chain valuations](Matrices/RationalChainValuation.lean).
[Recover individual volumes from normalized Gram matrices](Matrices/RationalChainNormalized.lean).
[Apply the cleared exchange to a full or restricted lift triangle](Matrices/RationalChainTriangle.lean).
[Compute the scalar from each exchange square](Matrices/RationalChainSquares.lean).
[Keep the difference of the two normalization valuations](Matrices/RationalChainScalarPrice.lean).
[Price each block of square coefficients](Matrices/RationalChainBlockPrice.lean).
[Recover the normalized product on the invariant space](Matrices/RationalChainDiagram.lean).
[Multiply and compare coefficient arrays on the strict triangle](Matrices/RationalTriangleProduct.lean).
[Flatten the strict triangle with unit entries outside it](Matrices/RationalTriangleFlat.lean).
[Construct a lift triangle from commuting adjoints](Matrices/RationalCommutingTriangle.lean) and [specialize to central convolution kernels](Matrices/RationalKernelTriangle.lean).
[Verify the Euclidean Gram tests](Matrices/RationalEuclideanDiagram.lean) and [apply them to generated ideals](Matrices/RationalKernelDiagram.lean).
[Pull back a sequence of metrics](Matrices/RationalPulledMetric.lean) and [prove the triangle identities for commuting operators](Matrices/RationalPulledTriangle.lean).
[Verify the diagram with general comparison metrics](Matrices/RationalPulledDiagram.lean).
[Combine class weights with a positive Gram](Gram/RationalClassMetric.lean) and [use the resulting metric in the diagram](Matrices/RationalClassDiagram.lean).
[Evaluate unit factors](Matrices/RationalChainUnit.lean), [read off the pullback volume](Matrices/RationalPulledVolume.lean) and [rescale the steps](Matrices/RationalPulledSteps.lean) [in the terminal form](Matrices/RationalPulledForm.lean).
[Normalize the diagram](Matrices/RationalCalibratedDiagram.lean) and [compute the volume ratio from the step determinants](Matrices/RationalCalibratedVolume.lean).
[Change the first square](Matrices/RationalTriangleCorner.lean) and [account for a separate level factor](Matrices/RationalCalibratedLevel.lean).
[Recover rank from the pairing](Matrices/RationalLiftPairingRank.lean), [identify the Gram determinant](Matrices/RationalLiftComparisonGram.lean) and [obtain the image test](Matrices/RationalLiftRawImage.lean).
[Expand a determinant in one column](Determinants/GaussianColumnLinearity.lean) and [insert the corresponding product column](Determinants/GaussianColumnContraction.lean).
[Take determinants of equal and composed square actions](Determinants/GaussianSquareComposition.lean).

[Specialize matrix Horner to scalar coefficients](Matrices/RationalHornerTrace.lean).

[Separate the lowest remaining power of A](Matrices/RationalWeightedHorner.lean)
by multiplying each Horner prefix on the right by the remaining
power. This takes the full polynomial down to its leading term.

The [constant term identity](Matrices/GaussianCharacteristicBoundary.lean)
completes the [characteristic recurrence over the rationals](Matrices/RationalCharacteristicVariation.lean).

For cⱼ the coefficient of X^(m − j) in det(XI − A),
[apply Newton’s identity before dividing by j](Matrices/RationalCharacteristicNewton.lean).
The sum of cⱼ₋ᵢ tr(Aⁱ) for 1 ≤ i ≤ j equals −j·cⱼ.

Since c₀ = 1, [recover tr(Aʲ) from the coefficients and lower traces](Matrices/RationalTracesFromCoefficients.lean).
Two rational m × m matrices have the same characteristic
polynomial exactly when their traces agree for powers 1 through m.

[Evaluate the real parts of the coefficients of det(XI − Ā)](Matrices/RationalCharacteristicHorner.lean)
at A, where Ā is the Gaussian rational embedding. The result
[pairs to zero with every matrix under the trace](Matrices/RationalCharacteristicIdentity.lean).
The closed [Cayley–Hamilton theorem](Matrices/RationalCayleyHamilton.lean)
quantifies over both the rational matrix code and the dimension inside iPRA.

For a p-integral rational matrix, [read the characteristic coefficients from the rational pencil](Matrices/RationalCharacteristicIntegral.lean)
to show their p-integrality at every index, with no lower bound on p
relative to the dimension. [Every partial Horner evaluation](Matrices/RationalScalarHornerIntegral.lean)
of these coefficients at the matrix is p-integral as well.

For two p-integral m × m matrices, [compare characteristic coefficients modulo pᵏ](Matrices/RationalCharacteristicAgreement.lean)
by matching the first m power traces modulo p^(k + m²). This
allows m digits for each of the m divisions in Newton’s identity.

With this trace agreement, [use the characteristic polynomial of one matrix to annihilate the other](Matrices/RationalQuotientAnnihilator.lean)
modulo pᵏ. Any p-integral monic polynomial that vanishes at B
also vanishes at A if QJ ≡ I and QB ≡ AQ modulo pᵏ and all four
matrices are p-integral.

If T has size r, suppose QJ ≡ I and QT ≡ WQ modulo p^(k + r²)
with all matrices and the coefficients of χ_T p-integral.
For p-integral Z, [deduce χ_T(Z) ≡ 0 modulo pᵏ](Matrices/RationalCharacteristicQuotient.lean)
by matching the first r power traces of Z and W at the higher
precision. Z may have a different size from T.

Each [partial Horner evaluation](Matrices/RationalHornerTransport.lean) respects AS = SB for a
rectangular S. If the arguments and scalar coefficients
are p-integral, the same implication holds modulo pᵏ
without any integrality requirement on S.

With AS ≡ SB and a p-integral section T satisfying ST ≡ I modulo pᵏ,
[compress each partial Horner evaluation](Matrices/RationalHornerCompression.lean) to obtain
H(A) ≡ S H(B) T at the same precision for p-integral A, B and coefficients.

In prime dimension m, a [proper monic power presentation](Matrices/RationalCharacteristicPower.lean)
of the characteristic polynomial forces χ_A = (X + a)ᵐ. For p-integral A,
[the constant coefficient](Matrices/RationalLinearPowerIntegral.lean) makes
the reduced a p-integral even when p = m.
[Translate the matrix by aI](Matrices/RationalCharacteristicTranslate.lean)
and [recover Xᵐ on the grid](Matrices/RationalTranslatedMonomial.lean).
[Cayley–Hamilton](Matrices/RationalCharacteristicNilpotent.lean) gives
[a nilpotent translate](Matrices/RationalPrimeCharacteristic.lean).

For a field of degree h over the rationals, represent each element by
its h × h multiplication matrix. The [rational pencil](Matrices/RationalCharacteristicPencil.lean)
[stays in the block algebra](Matrices/RationalBlockPencil.lean).
At T = tI − Z, [translate the pencil](Matrices/RationalBlockTranslation.lean)
and [evaluate (T + Z)ᵐ](Matrices/RationalScalarMatrixPower.lean) as tᵐI.
When the field determinant has this value at mh + 1 grid points,
[restriction of scalars](Matrices/RationalBlockCharacteristic.lean) gives
[nilpotence of A + I ⊗ Z](Matrices/RationalFieldPower.lean) at exponent mh.

When b = ed is prime and e ≥ 2, a monic degree-d polynomial C
satisfying det(TI − A) = C(T)ᵉ at every field element has degree one.
[Specialize the identity to the translated grid](Matrices/RationalFieldPowerPresentation.lean)
by taking T = tI − C(0).

[Compare rational determinants by power traces](Determinants/RationalTraceDeterminant.lean), [restrict the traces by projections](Matrices/RationalRestrictedTraces.lean) and [construct the restrictions from the metric](Matrices/RationalMetricRestriction.lean) for [the Gram comparison](Matrices/RationalLiftTraceGram.lean).
[Weight projected characters](Matrices/RationalWeightedCharacters.lean) and [obtain all moments](Matrices/RationalCharacterMoments.lean) for [finite actions](Matrices/RationalActionMoments.lean) or [a sum of projections](Matrices/RationalCharacterSum.lean).
[Compute traces at group origins](Matrices/RationalBlockOriginTrace.lean) for [regular representations](Matrices/RationalRegularOriginTrace.lean) and [their invariant spans](Matrices/RationalSpanTrace.lean).
[Build operators from relative positions](Matrices/RationalSpanOperators.lean) and compare [characters](Matrices/RationalSpanCharacters.lean) or [determinants from power traces](Matrices/RationalSpanPowerTrace.lean).
[Average a finite action](Matrices/RationalActionAverage.lean) and [test cancellation on a projected space](Matrices/RationalActionCancellation.lean).
[Transfer cancellation to all translates](Matrices/RationalCosetCancellation.lean) and [the two regular projections](Matrices/RationalRegularCancellation.lean).
[Compute the Gram matrix of an action sum](Matrices/RationalActionGram.lean) and [deduce cancellation from a vanishing trace](Matrices/RationalGramCancellation.lean).
[Preserve the coefficients under scalar normalization](Matrices/RationalScaledCosetCancellation.lean).
[Relate matrix powers](Matrices/RationalCyclicIteration.lean) and [extract a fixed column](Matrices/RationalCyclicFixedColumn.lean).
[Construct an invariant integral basis for a periodic operator](Matrices/RationalPowerLattice.lean) and [conjugate without changing the determinant test](Matrices/RationalCyclicConjugation.lean).
[Recover commuting columns from their value at the generator](Matrices/RationalCommutingColumns.lean).
[Test integrality after changing the lattice](Local/RationalIntegralLattice.lean).
[Adapt a local basis to a flag](Local/RationalLocalFlagBasis.lean) and [combine rows of clearing operators](Local/RationalLocalFlagRows.lean).
[Compute the determinant valuation of the assembled operator](Local/RationalLocalFlagOperator.lean) from its selected diagonal entries.
[Restrict the operators to a coordinate basis](Local/RationalLocalFlagRestriction.lean) and [transport their flag](Local/RationalLocalFlagAmbient.lean).
[Choose a common integral kernel basis](Local/RationalKernelInputs.lean) and [test restricted operators on it](Local/RationalLocalFlagKernel.lean).
[Extend the rows using an invariant complement](Gram/RationalSectionExtension.lean) and [deduce the local restriction tests from support](Local/RationalLocalFlagSupport.lean).
[Split rows by the residual projection](Gram/RationalSectionResidual.lean). [Image stability](Matrices/RationalReducingImage.lean) then gives [the local tests from adjoint ranges](Local/RationalLocalFlagAdjoint.lean).
[Detect annihilation by row span](Matrices/RationalSectionRows.lean) and [test integral extensions using the allowed dual rows](Local/RationalLocalFlagRowSpan.lean).
[Compute the local cost as a difference of two lattice indices](Local/RationalProjectedIndex.lean) using [the saturated dual rows](Gram/RationalProjectedQuotient.lean).
[Assemble kernel intersections](Matrices/RationalKernelSections.lean) and [test a horizontal concatenation block by block](Matrices/RationalHorizontalTests.lean).
[Bound the valuation of the determinant of I − U](Local/RationalPrimePowerGap.lean) by iterating a prime-length orbit congruence.
[Prove the orbit congruence for every prime](Local/RationalPrimeOrbitPrefix.lean) using [matrix binomial expansion](Matrices/RationalBinomialPower.lean).
[Change generators and bound small shifts](Local/RationalPrimePowerShifts.lean), then [remove the choice of integral coordinates](Local/RationalTorsionShifts.lean).
[Compute the exact valuation from the penultimate Pascal row](Local/RationalPrimePowerRadius.lean).
[Compute the distance between shifts of a torsion action](Local/RationalTorsionDistances.lean) and [evaluate all gaps on the prime-power grid](Local/RationalTorsionGrid.lean).
[Filter by powers of a local lattice](Local/RationalLatticePowers.lean), [compute the order by bounded search](Local/RationalLatticeOrder.lean) and [compare cyclotomic nodes and gaps in the resulting valuation](Local/RationalCyclotomicGauge.lean).
[Read the lower cyclotomic levels from the same lattice](Local/RationalCyclotomicTower.lean).
[Clear the restriction on the target](Local/RationalRestrictedTarget.lean) with [the minimum determinant valuation for a metric projection](Gram/RationalProjectionClearing.lean).
[Replicate a cyclic operator](Matrices/RationalCyclicCopies.lean) and [scale its local valuation bound](Matrices/RationalCyclicDivisor.lean).
[Form the common multiplier and evaluate its prime valuations](Matrices/RationalChainMultiplier.lean).
[Accumulate the signed charges of the individual ratios](Matrices/RationalChainCharges.lean).
[Price a family of compressions by energy](Matrices/RationalLiftFamily.lean) and [use its image bounds at the finite places](Matrices/RationalLiftFamilyImage.lean).
[Restrict an integral action to a stable subspace](Local/RationalRestrictedIntegral.lean) and [bound the support of the resulting factors](Matrices/RationalLiftFamilyTail.lean).
[Sum the real logarithmic bounds on the same multiplier](Matrices/RationalChainLogarithm.lean).
[Transport matrix entries by a common permutation](Matrices/RationalPermutedCells.lean).
[Pack an integral frame](Matrices/RationalIntegralPacking.lean) and [preserve its denominator across reindexing](Matrices/RationalPermutedFrame.lean).
[Prove equality of the normalized table codes](Matrices/GaussianSourceCode.lean). [Bound the Gaussian moment in the full ambient dimension](Matrices/GaussianAmbientMoment.lean) before selecting the projector.
[Read the normalized real trace](Matrices/GaussianMatrixTrace.lean) and [prescribe the real diagonal only](Matrices/GaussianRealDiagonal.lean).
[Transport all three local tests](Matrices/RationalLocalTests.lean) using [the integral coordinates of the row lattice](Matrices/RationalGeneratedLattice.lean). [Identity averages](Matrices/RationalIdentityAverage.lean) give [exact cancellation in the Gram discrepancy](Matrices/GaussianGramCancellation.lean) at [retained ranks](Matrices/GaussianFilteredGram.lean).
[Project onto a rational kernel over the integers](Local/RationalIntegralKernelProjector.lean) to [generate the fixed columns](Matrices/RationalFixedColumns.lean). [Apply the construction to cyclic restrictions](Matrices/RationalCyclicGenerators.lean) at every prime.
[Test a rectangular matrix by repeating a single column](Matrices/RationalColumnProbe.lean). [The cyclic generator test is exact](Matrices/RationalCyclicProbes.lean), including for redundant columns and zero source dimension.
[Move a common scalar into the test columns](Matrices/RationalProductIntegrality.lean) even when its denominator is divisible by the testing prime.
[Bound Gaussian products](Matrices/GaussianProductRadius.lean), [expand the compression difference](Matrices/GaussianCompressionDifference.lean) and control [retained errors](Matrices/GaussianRetainedErrors.lean) and [individual Gram entries](Matrices/GaussianRetainedGramEntries.lean).
[Project a row error](Matrices/RationalProjectedRowError.lean) and [translate it](Matrices/RationalTranslatedRowError.lean). [Entrywise bounds](Matrices/GaussianTranslationCaps.lean) give [the translation estimate](Matrices/GaussianTranslationBound.lean) at [filtered ranks](Matrices/GaussianFilteredTranslation.lean).
[Fix the identity row](Matrices/GaussianIdentityRow.lean) and [read the Gram discrepancy from the translation error at the origin](Matrices/GaussianTranslationOrigin.lean).
[Propagate zero entries](Matrices/GaussianZeroCells.lean) through products and residuals. [Comparing a compression with itself](Matrices/GaussianSelfComparison.lean) gives the sampled bound and [all translated bounds](Matrices/GaussianSelfTranslation.lean) at any scale.
[Recover the identity compression](Matrices/GaussianOrthonormal.lean) from the Gram equation and [derive unitarity bounds on filtered rows](Matrices/GaussianRetainedIsometries.lean).
[Intertwine the compressed action with the original action](Matrices/GaussianStableColumns.lean) and [deduce isometries on retained translations](Matrices/GaussianStableTranslations.lean).
[Cycle the trace onto the ambient kernel](Matrices/GaussianCompressionTrace.lean) and [sum the translated entries along one axis](Matrices/GaussianAxisTrace.lean).
[Right invariant matrices](Matrices/RationalRightKernel.lean) give [a compression formula for a real range projector](Matrices/GaussianRangeKernel.lean) and [trace and stability tests on its coefficients](Matrices/GaussianRightKernel.lean).
[Square a right invariant kernel](Matrices/RationalRightProjection.lean) by testing the coefficient on each right difference.
[Compute the squared norm of a compression](Matrices/GaussianRangeEnergy.lean) by pairing the range matrix with its translate.
[Enumerate the right differences in one column](Matrices/RationalKernelCorrelation.lean) and [sum the exact energy over all translations](Matrices/GaussianRightMoment.lean).
[Compare two nested projectors](Matrices/RationalSubprojectionEnergy.lean) and [use the larger range to bound the smaller moment](Matrices/GaussianSubrangeMoment.lean).
[Estimate a second moment by approximation](Matrices/GaussianMomentApproximation.lean) and [combine the main, mixed and cutoff terms](Matrices/GaussianMomentCutoff.lean).
[Use a variable Young weight](Matrices/GaussianMomentYoung.lean) and [keep the leading coefficient one](Matrices/GaussianMomentBudget.lean) with a squared error allowance of $1/d^2$.
[Allocate the cost of the approximation](Matrices/GaussianKeyedBudget.lean) among the four [real and imaginary scans](Matrices/GaussianKeyedMoment.lean).
[Apply these four bounds to the orbit of the input](Matrices/GaussianAmbientScans.lean) with the fourth power of the base as weight.
[Use an entrywise radius](Matrices/GaussianMomentRadius.lean) for the error term and [rescale the main contribution](Gram/RationalMomentScales.lean).
[Group Gaussian contributions](Matrices/GaussianGroupedMoment.lean), [test both coordinates by counting pairs](Matrices/GaussianPairScans.lean) and [absorb the two allowances](Matrices/GaussianCoordinateCutoff.lean).
[Compute coordinate charges](Gram/RationalMomentCoordinates.lean) and [price the retained pairs](Gram/RationalMomentScanCosts.lean) using [a common reference](Gram/GaussianReferenceScans.lean).
[Price retained rows](Gram/RationalMomentCoordinateNorms.lean) and [build the four tables](Gram/GaussianRetainedScans.lean). [Use the open and minor bounds](Gram/RationalMomentUpperNorm.lean) to [fill the rows](Gram/RationalMomentFilledRows.lean) from [two lists of individual estimates](Gram/GaussianFilledScans.lean).
[Verify local parameters](Gram/RationalMomentLocalReady.lean), [pair the two congruence blocks](Gram/RationalTracePairedRows.lean) and [compute the lattice decoder](Gram/RationalMomentTraceList.lean) for [the Gaussian scans](Gram/GaussianTraceLists.lean).
[Charge the loss of squared norm](Matrices/RationalRotationCharge.lean), [compute the rotation allowance](Matrices/RationalRotationAllowance.lean) and [apply it to both kinds of samples](Matrices/RationalRotationSamples.lean).
[Bound operator pairings by the Hilbert–Schmidt norm](Matrices/RationalHilbertSchmidtOperator.lean). [Estimate the isometry defect](Matrices/RationalRotationDefect.lean) and [absorb the resulting loss in the averaged inequality](Matrices/RationalRotationControl.lean) using [row bounds](Matrices/RationalRotationRows.lean).
[Apply the row estimates to the Gram and weighted error tests](Matrices/RationalRotationRowCosts.lean).
[Recover intertwining from two compressed products](Matrices/RationalAmplitudeIntertwining.lean), [apply it to retained rows](Matrices/RationalFilteredAmplitudes.lean) and [read the products from raw amplitudes](Matrices/RationalAmplitudeRows.lean). [Transfer the two axis bounds](Matrices/RationalAmplitudeMass.lean) to the projected action.
[Read the trace only on the active factor](Matrices/RationalTupleCharacter.lean).
[Compare the mass of a subfamily at arbitrary distinct positions](Matrices/RationalEmbeddedMass.lean).
[Generate the discarded coefficients](Matrices/RationalSeedProjection.lean) from the complement of the ideal spanned by the retained seeds.
[Sum a family paired by adjunction](Matrices/RationalAdjointSums.lean) and [construct its weighted orthogonal projector](Matrices/RationalWeightedProjection.lean).
[Check projection moments using only coefficients and the model](Matrices/RationalKernelMoments.lean).
[Recover each projection from its complementary sum](Matrices/RationalActionOrigin.lean) by [subtracting coefficients](Matrices/RationalWeightedDifference.lean) from [the weight at zero](Matrices/RationalWeightedOrigin.lean).
[Factor local clearing through the target frame](Matrices/RationalProjectedClearing.lean) and [move a scalar from the ramified input onto the projection](Matrices/RationalScaledClearing.lean).
[A weighted sum of translations is integral in a stable frame](Matrices/RationalWeightedTranslates.lean). [Pull a source restriction back through an integral map](Local/RationalRestrictionCarry.lean) without increasing its determinant cost.
[Traces on an invariant rational summand](Matrices/RationalProjectedTrace.lean) are integers for an integral action. [Divide a prime power by a graph determinant](Local/RationalGraphRatio.lean) using its exact valuation.
[Apply an integral rectangular map](Local/RationalGraphMap.lean) after the graph basis change, including a rational weight in the map.
[Use one graph basis for all polynomial coefficients](Local/RationalGraphSlices.lean) and retain the width of every entry.
[Recover all coefficient maps from a measurement](Local/RationalMeasuredSlices.lean) using one integral map back to a local frame.
[Compute a weighted left inverse](Local/RationalMeasuredInverse.lean) from the same recovery map and the inverse frame.
[Store rectangular tables in row-major order](Matrices/TableAddress.lean) at any offset.
[Restrict a Gaussian dot product](Matrices/GaussianScalarDotSupport.lean) to its initial segment or to a single index when every other summand vanishes.
[Reverse the two factors](Matrices/GaussianScalarDotReverse.lean) using just the matching row and column of rectangular matrices.
[Test the lift only on the restricted joint kernel](Matrices/RationalRamifiedClearing.lean). [Bound all measured translates using one source index](Matrices/RationalRamifiedBudget.lean).
[Divide out the common projection factor](Matrices/RationalRamifiedScale.lean) and [supply the integral weights by projected traces](Matrices/RationalTraceProjection.lean).
[Bound the dimension from the projection estimates](Matrices/RationalProjectionWidth.lean) and [recover the scale from a nonzero trace](Matrices/RationalTraceNormalization.lean).
[Multiply orthogonal projectors](Matrices/RationalProjectionProduct.lean) and [derive commutation from a translation expansion](Matrices/RationalProjectionCommutation.lean).
[Act on a list of blocks](Matrices/RationalPermutedBlocks.lean) and [concatenate the rational action](Matrices/RationalActionColumns.lean) to [prove integrality of projected traces](Matrices/RationalActionTrace.lean).
[Select columns of the augmented matrix](Local/RationalMinorColumns.lean) to [compute a restriction of exact determinant valuation](Matrices/RationalMinorRestriction.lean). [The ordinary case uses the identity](Matrices/RationalTrivialRestriction.lean).
[Bound the clearing cost of a power](Matrices/RationalPowerClearing.lean) and [compute the preimage of an integral test](Matrices/RationalPreimageRestriction.lean) by column clearing.
[Assemble a sparse matrix from its destination tags and blocks](Matrices/RationalSparseAction.lean).
[Verify commutation on the tagged block columns](Matrices/RationalTaggedCommutation.lean) and [bound the orbit sum by traces of powers](Matrices/RationalCyclicTraceBound.lean).
[Test each unordered pair of generators once](Matrices/RationalTaggedFamily.lean). [Follow the block columns under powers](Matrices/RationalTaggedPower.lean) to prove a period or a zero trace.
[Iterate the tags and products](Matrices/RationalTaggedIteration.lean). [Cyclic labels rule out short returns](Matrices/RationalTaggedLabels.lean), giving [all three laws for cyclic selection](Matrices/RationalTaggedCycles.lean).
[Pure block permutations](Matrices/RationalPurePermutation.lean) have identity local maps. [Permuting equal blocks](Matrices/RationalPureBlocks.lean) preserves the metric and the local lattice.
[Build the permutation tables and their cyclic coordinates](Matrices/RationalRotationTable.lean) for a union of residue boxes.
[Construct the cyclic matrices](Matrices/RationalRotationFamily.lean) and [prove metric and local invariance](Matrices/RationalRotationBases.lean) from equality of blocks in each box.
[Bound cyclic differences on a rectangular list](Matrices/RationalCyclicColumnBound.lean) and [transfer the bound to all measured translates](Matrices/RationalCyclicImageCaps.lean).
[Projection followed by isometric translation and scaled measurement](Matrices/RationalProjectedCyclicCaps.lean) uses one bound before projection.
[Compute the action on an invariant column space](Matrices/RationalInvariantCoordinates.lean), [verify invariance on spanning generators](Matrices/RationalInvariantGenerators.lean) and [bound the local cost by that of the substitution](Local/RationalInvariantCost.lean).
[Selected rows](Gram/RationalTraceSelectedRows.lean) and [weighted rows](Gram/RationalTraceMixedSections.lean) give a rank estimate on the entire mixed table.
[Positivity of sums](Gram/RationalBlockPositive.lean) yields
[positivity of the bordered metric](Gram/RationalTraceBorderPositive.lean).
[Pairing with half the trace rows](Gram/RationalHalfGram.lean),
[reading the test coordinate](Gram/RationalTestCoordinate.lean)
and [padding the multiplier](Gram/RationalPaddedPairing.lean)
give the [Gram identity](Gram/RationalTestProjection.lean)
for the [projected cut](Gram/RationalCoordinateCut.lean).
[Reading stacked images](Matrices/RationalUnstackImage.lean) supplies
[free coordinates](Gram/RationalFrameFree.lean) and a
[seed frame](Gram/RationalChartFrame.lean) in a
[nonsingular](Gram/RationalChartRank.lean),
[block-linear chart](Gram/RationalChartField.lean).
The [frame product](Gram/RationalFrameAdjust.lean) permits a
[correction](Gram/RationalSectionUpdate.lean) which
[solves the target equations](Gram/RationalSectionSolve.lean).
[Reversing the graph](Gram/RationalGraphReverse.lean)
produces a [source section](Gram/RationalChartSection.lean).
The [section map](Gram/RationalSectionMap.lean) realizes the
[block-linear graph](Gram/RationalChartMap.lean) and yields
[both determinant bounds from the chart](Gram/RationalChartSizes.lean).
[Gaussian trace integrality](Matrices/GaussianIntegerTrace.lean) uses
the shared arithmetic of [Gaussian integers](../RationalArithmetic/Complex/GaussianIntegerOperations.lean)
and [integral coefficients](../Polynomials/Products/RationalIntegerCoefficients.lean).
[Integrality of blocks](Gram/RationalAdjointBlocks.lean) and
[conjugation](Gram/RationalAdjointConjugate.lean) give the
[integral adjoint](Gram/RationalIntegerAdjoint.lean).
[Integral traces](Gram/RationalIntegerTrace.lean) of products of
[conjugate basis operators](Gram/RationalOrderMetric.lean)
yield the [integral trace form](Gram/RationalIntegralBasisTrace.lean).
This computes the [frame representative](Gram/RationalOrderFrame.lean)
in the [chart over an integral basis](Gram/RationalChartOrder.lean).
The Gaussian matrix library includes [cancellation](Matrices/GaussianMatrixCancellation.lean),
[pullback adjoints](Gram/GaussianPullbackAdjoint.lean),
[matrix operations](Matrices/GaussianMatrixOperations.lean),
[valuations](Matrices/GaussianMatrixValuation.lean),
[lattice geometry](Gram/GaussianLatticeGeometry.lean),
[determinant divisors](Determinants/GaussianDeterminantDivisors.lean),
[Kronecker determinants](Determinants/GaussianKroneckerDeterminant.lean)
and [cyclotomic inverses](Gram/GaussianCyclotomicInverse.lean).
The [finite-sum rules](Matrices/GaussianRationalMatrixFiniteSums.lean)
`sum_add_of`, `sum_sub_of` and `sum_scale_of` allow each summand to use
its own parameter. Applied to dot products, they give linearity of
rectangular matrix multiplication in each argument.
The [mixed-product law](Matrices/GaussianKroneckerProduct.lean)
`rightMap_of_isKron` proves `(A ⊗ B)(C ⊗ D) = (AC) ⊗ (BD)` for rectangular
Gaussian rational matrices. It only needs the entry formulas for the factors.
For [rational matrices](Matrices/RationalKroneckerProduct.lean),
`matrix_matKron` proves those formulas after embedding, so `matMul_matKron`
can apply the same law to the embedded entries.
[Kronecker operations](Matrices/GaussianKroneckerOperations.lean)
also cover adjoints, identity matrices and comparison by four blocks.
The theorem `inverseBlock_kron` combines two integral matrix pairs satisfying
`C G = q I` and `G = M* M`. Their Kronecker product has scale `q q′` and
Gram factor `M ⊗ M′`. The [cyclotomic inverse](Gram/GaussianCyclotomicInverse.lean)
uses this result to extend a product by one prime power.
A [bounded dual frame](Gram/RationalDualWitness.lean) controls
the [inverse diagonal](Gram/RationalDualInverse.lean) and
[positivity](Gram/RationalDualMetric.lean) by
[removing the scale](Gram/RationalScaleReflect.lean).
[Tensor products](Gram/RationalTensorDual.lean) preserve
[diagonal bounds](Gram/RationalTensorDiagonal.lean).
The [scalar factor](Gram/RationalDualCriterion.lean),
[all-ones square](Gram/RationalOnesSquare.lean),
[augmented identity](Gram/RationalPrimeGram.lean) and
[rank-one inverse](Gram/RationalPrimeDual.lean) give
[prime-power witnesses](Gram/RationalPrimePower.lean)
for [trace estimates](Gram/RationalOrderBounds.lean).
An [imaginary scalar](Gram/RationalRealScalar.lean) turns
[fixed columns](Gram/RationalRealSplit.lean) into a
[full real decomposition](Gram/RationalRealColumns.lean).
[Reading](Gram/RationalRealRead.lean) and [spanning](Gram/RationalRealSpan.lean)
give [both dimension inequalities](Gram/RationalRealDimension.lean).
[Gram volume](Gram/RationalStackVolume.lean) is invariant under
[stack permutations](Gram/RationalStackReorder.lean). Apply
[row replacement](Gram/RationalReplaceRows.lean) to the
[chart tail](Gram/RationalChartTail.lean) to compute the
[stacked determinant](Gram/RationalChartVolume.lean), deduce
[full constraint rank](Gram/RationalFullConstraint.lean) and recover the
[frame minor](Gram/RationalFrameMeasure.lean). The
[block determinant](Gram/RationalLiftMeasure.lean) in an
[integral basis](Gram/RationalLiftBasis.lean) gives
[both diagonal ranks](Gram/RationalLiftRank.lean) and the
[lift discriminant](Gram/RationalLiftGram.lean).
The [integral lift](Gram/RationalLiftVolume.lean) admits a
[split at any column](Gram/RationalLiftKernel.lean).
[Isometries preserve volume](Gram/RationalIsometryVolume.lean), giving the
[frame determinant](Gram/RationalFrameVolume.lean).
The [hyperbolic volume](Gram/RationalHyperVolume.lean) and
[model determinant](Gram/RationalModelVolume.lean) recover the
[ambient discriminant](Gram/RationalAmbientVolume.lean).
[Multiply](Gram/RationalLiftProduct.lean) and
[clear denominators](Gram/RationalScaleDisc.lean) to obtain the
[index equation](Gram/RationalLiftIndex.lean) for a
[transported frame](Gram/RationalFrameIndex.lean).
[Cancellation in both directions](Gram/RationalLiftBound.lean)
gives the [exact criterion](Gram/RationalLiftEstimate.lean) and the
[two integral blocks for the level condition](Gram/RationalChartEstimate.lean).
[Frame coordinates](Gram/RationalFrameFactor.lean) factor the
[pairing determinant](Gram/RationalPairFactor.lean). Bound its
[integral factors](Gram/RationalIndexFactor.lean) using the
[rank of the section](Gram/RationalFrameIntegral.lean) and the
[saturated basis](Gram/RationalFrameSection.lean) to recover the
[product](Gram/RationalSectionProduct.lean) of two
[positive indices](Gram/RationalSectionFactor.lean).
The exact identity retains a third factor, the absolute determinant of the pairing of the saturated frame with the constraint section. [Cancellation](Gram/RationalScaledIndex.lean) allows its square in the ambient bound without increasing the cost of the lift.
[Saturated field subspaces](Gram/RationalTraceSaturationPower.lean) yield [a discriminant power in this pairing](Gram/RationalTraceSectionPower.lean). [The ambient bound](Gram/RationalTraceAmbientBound.lean) compares it to the extra dimensions.
[The weighted minor bound](Gram/RationalTraceMinorBound.lean) and [the split column count](Gram/RationalTraceSplitPower.lean) give [a trace frame estimate](Gram/RationalTraceFrameAllowance.lean) with an unweighted minor.
[Weighting constraint rows](Gram/RationalTraceConstraintWeight.lean) preserves [the inverse chart seed](Gram/RationalTraceWeightedSeed.lean). [The exact change in the minor](Gram/RationalTraceWeightedProduct.lean) gives [the weighted lift bound](Gram/RationalTraceWeightedEstimate.lean).
[The isotropic columns stay field-linear](Gram/RationalTraceWeightedColumns.lean) when the original chart and motion are field-linear.
[One nonzero product and one pair of columns](Gram/RationalTraceWeightedInvertible.lean) suffice for the weighted and original charts.
[Moving the trace weight to the dual rows](Gram/RationalTraceDualWeight.lean) preserves the metric. [Removing the weight from the constraints](Gram/RationalTraceWeightedKernel.lean) gives [a field-linear action on the same section](Gram/RationalTraceWeightedMap.lean).
[Weighted frame data](Gram/RationalTraceWeightedFrame.lean) yield [the graph and volume](Gram/RationalTraceWeightedSection.lean) and [both determinant sizes](Gram/RationalTraceWeightedSizes.lean) for one action.
[Splitting the weighted section](Gram/RationalTraceWeightedLift.lean) gives [the lift checks](Gram/RationalTraceWeightedChecks.lean). [The pairing difference](Gram/RationalTraceWeightedDifference.lean) holds [on the two split lifts](Gram/RationalTraceWeightedComparison.lean).
[Both weighted lifts](Gram/RationalTraceWeightedDiagram.lean) support [row substitution](Gram/RationalTraceWeightedRead.lean) and [a complete mixed entry test](Gram/RationalTraceWeightedMixed.lean).
[Transported motions](Gram/RationalTraceWeightedMotions.lean) determine the transition for the [weighted mixed scan](Gram/RationalTraceWeightedRows.lean).
[Integral planes](Gram/RationalIntegralPlane.lean) give an [ambient lattice](Gram/RationalTraceLatticePlane.lean) with a distinguished vector of norm −N and determinant of magnitude one.
[Bound products in the lattice gauge under one commutation condition](Local/RationalLatticeGaugeProduct.lean).
[Read the normalized determinant valuation from finite lattice depth](Local/RationalLatticeGaugeDeterminant.lean).
[Verify the index-one condition in primitive cyclotomic degree](Local/RationalCyclotomicDeterminant.lean).
[Construct the action by the first cyclotomic shift](Local/RationalCyclotomicGenerator.lean).
[Compute the exact radius of the chosen root](Local/RationalCyclotomicRadius.lean).
[Preserve the gauge under unit powers](Local/RationalCyclotomicUnits.lean).
[Transport a lattice depth between filtrations](Local/RationalLatticeTransfer.lean).
[Transport weighted squared norms between pointwise equal columns](Gram/GaussianColumnEnergy.lean).
[Bound a matrix of linear combinations without a dimension factor](Gram/GaussianColumnCombination.lean).
[Add the logarithm costs](Gram/GaussianColumnRate.lean) through [a chain of rectangular matrices](Gram/GaussianColumnChain.lean).
[Use one coordinate radius](Gram/RationalColumnMassBound.lean) to [pay for the whole family of output columns](Gram/RationalColumnMassRate.lean).
[Use a common refinement to absorb the aggregate rounding loss](Gram/RationalColumnMassRefinement.lean).
[Choose a two-dimensional test form](Gram/RationalTestPlane.lean) and [compute its exact projection cost](Gram/RationalTestPlaneCost.lean) under [changes of basis](Gram/RationalMetricBasisChange.lean).
[Chart symmetry](Gram/RationalTraceModelSymmetry.lean) and the integral inverse supply the [metric checks](Gram/RationalTraceLatticeTests.lean) of a weighted frame.
[Two lattice motions](Gram/RationalTraceLatticeMotions.lean) compute the ambient dimension and matrix for the [mixed rank table](Gram/RationalTraceLatticeRows.lean).
[A triangular coordinate change](Gram/RationalTracePlaneChart.lean) from [a norm similarity](Gram/RationalTracePlaneNorm.lean) gives the [plane trace form](Gram/RationalTracePlaneMetric.lean). [Direct sums](Gram/RationalTraceDirectSum.lean) extend the change to the [full middle block](Gram/RationalTraceMiddleChart.lean).
[Weighted hyperbolic pairs](Gram/RationalTraceHyperChart.lean) extend the middle change to the [ambient form](Gram/RationalTraceAmbientChart.lean). [Four coordinate maps](Gram/RationalTracePlaneCoordinates.lean) realize the [chart equation](Gram/RationalTraceLatticeChart.lean) with a [linear middle change](Gram/RationalTracePlaneLinear.lean).
[Linearity of the four coordinates](Gram/RationalTraceLatticeLinear.lean) and the chart identity leave [one norm test](Gram/RationalTraceSimilarityTests.lean) shared by both motions.
[Cancellation of the cross terms](Gram/RationalTraceComplexGram.lean) gives [a trace similarity](Gram/RationalTraceImaginaryNorm.lean) of multiplier x² + y² from an imaginary unit.
[Sharing one matrix](Gram/RationalTraceStoredSimilarity.lean) carries the similarity to every selected row of a trace diagram.
[Constraint pairing](Gram/RationalConstraintPair.lean) on the
[isotropic columns](Gram/RationalSeedIsotropic.lean) gives the
[stack of rows](Gram/RationalConstraintStack.lean) for the
[transported pair](Gram/RationalTransportIsotropic.lean).
[Scaling the index inequality](Gram/RationalScaledIndex.lean)
yields a [frame estimate](Gram/RationalFrameLoss.lean) compatible with
[rescaling the trace tests](Gram/RationalAmbientLoss.lean).
[Sylvester's determinant identity](Matrices/RationalSylvester.lean)
and the [projector update](Matrices/RationalProjectorStep.lean) give
[the volume of an extension](Matrices/RationalProjectorVolume.lean).
A [regular scalar](Matrices/RationalBlockAction.lean) acts on
[each pivot](Matrices/RationalBlockStepVolume.lean) and the
[entire field scan](Matrices/RationalBlockScanVolume.lean).
[Change generators](Matrices/RationalProjectorFactors.lean) and
[restrict the action](Matrices/RationalRestrictionVolume.lean)
to read [dimension and determinant](Matrices/RationalBlockImageVolume.lean)
in an arbitrary rational basis.
[Factoring a pairing](Matrices/RationalRestrictedPair.lean) on
[a field image](Matrices/RationalBlockImagePair.lean) and
[taking absolute values](Matrices/RationalIntegralVolume.lean)
computes the [integral quotient](Matrices/RationalBlockImageIndex.lean).
The [trace](Gram/RationalTraceAction.lean) and
[twisted multiplication pairing](Gram/RationalFrobeniusAction.lean)
have the same adjoints. Their [change of form](Gram/RationalFormScalar.lean)
is a [regular scalar](Gram/RationalDifferentScalar.lean) of
[known norm](Gram/RationalDifferentNorm.lean) acting on
[all blocks](Gram/RationalDifferentProduct.lean).
[Unimodularity](Gram/RationalTraceUnit.lean) gives the
[order factorization](Gram/RationalTraceOrderVolume.lean), and
[integrality](Gram/RationalTraceNumerator.lean) the
[exact quotient](Gram/RationalTracePairIndex.lean).
Use a [single coefficient](Gram/RationalCoefficientPair.lean)
of a [product](Gram/RationalCoefficientProduct.lean) and
[permute the factors](Gram/RationalTripleCoefficient.lean) to obtain a
[symmetric pairing](Gram/RationalCoefficientSymmetry.lean).
For a [power basis](Gram/RationalOrderPairing.lean),
[row reversal](Gram/RationalReverseRows.lean)
[preserves volume](Gram/RationalReverseUnit.lean) and turns the
[antidiagonal](Gram/RationalAntiTriangle.lean) into a
[unit triangular matrix](Gram/RationalPowerPair.lean).
This computes the [trace discriminant factor](Gram/RationalPowerTrace.lean).
The [field kernel](Gram/RationalFieldKernel.lean) generates
[common columns](Gram/RationalCommonKernel.lean) and their
[projected image](Gram/RationalCommonField.lean).
[Reversing a span](Gram/RationalEqualImage.lean) for the
[joint lattice](Gram/RationalJointSpan.lean) yields the
[normalized determinant](Gram/RationalJointPower.lean) of
[two cuts](Gram/RationalPairPower.lean).
Keep the scale in the [dual Gram determinant](Gram/RationalDualExact.lean)
and the [two field tests](Gram/RationalPairField.lean).
The [exact determinant square](Gram/RationalOrderedDetSquare.lean)
also retains the integral factor of the
[scaled pairing](Gram/RationalScaledPairLower.lean).
Use an [exact test denominator](Gram/RationalExactTestCap.lean)
after [full selection](Gram/RationalSelectedFullGram.lean) to keep
[both trace factors](Gram/RationalFullTestBound.lean).
The [diagonal blocks](Gram/RationalFirstMetric.lean) give the
[Gram matrices of column blocks](Gram/RationalSecondMetric.lean)
and their [individual determinants](Gram/RationalTestBlockVolume.lean).
A [field row](Matrices/RationalFieldRowBlocks.lean) that
[factors through a singular matrix](Matrices/RationalFieldRowRank.lean)
vanishes. [Two zero rows](Matrices/RationalTwoRowBlocks.lean) and a
[left inverse](Matrices/RationalBlockRowVanishing.lean) therefore give a
[whole block selector](Matrices/RationalTwoRowSelector.lean).
Apply it to [projected values](Gram/RationalProjectedValues.lean) on
[one field dimension](Gram/RationalSingleBlockRank.lean).
Keep the [integral coordinates](Gram/RationalExceptionalCoordinates.lean)
of the [computed side](Gram/RationalSingleBlockValue.lean). Read the
[selected tests](Gram/RationalIntegralBlockTest.lean) to obtain the
[one-block estimate](Gram/RationalSingleTestEstimate.lean). Together with
[width zero](Gram/RationalEmptyMiddle.lean) and the full estimate this covers
[all widths](Gram/RationalMiddleWidths.lean) in the
[exceptional determinant bound](Gram/RationalSingleMiddle.lean).
The [trace bound for a cut](Gram/RationalTraceCutBound.lean)
leaves a power for the [complementary pairing](Gram/RationalTraceSplitGain.lean).
Its [tail columns](Gram/RationalTraceTailSpan.lean) give a basis
of the difference image. A [metric factor](Gram/RationalDifferenceRight.lean)
passes through [division by the level](Gram/RationalQuotientRight.lean)
to give the [exact determinant power](Gram/RationalScalarTail.lean).
[Right cancellation](Gram/RationalKernelCancel.lean) also transports
the [constrained pairing identity](Gram/RationalKernelTwist.lean).
Factor the [power basis metric](Gram/RationalTracePowerForm.lean)
through the [field scalar](Gram/RationalKernelScalar.lean) and reuse
the lifts for the [second integral quotient](Gram/RationalScalarTailQuotient.lean).
At the [computed rank](Gram/RationalPreparedAtRank.lean) this proves the
[tail determinant divisor](Gram/RationalTraceQuotient.lean).
The [three dimensions](Gram/RationalTraceSideDim.lean) determine the
[exceptional exponent](Gram/RationalTraceSideMiddle.lean) for
[one side](Gram/RationalSideTraceBound.lean) of the
[paired estimate](Gram/RationalCheckedTraceGain.lean).
Use the [unscaled test data](Gram/RationalTracePairInput.lean)
from the [integral side](Gram/RationalTraceScaleCap.lean) and
[normalize the joint value](Gram/RationalTracePairJoint.lean).
[Pair cancellation](Gram/RationalTracePairGauges.lean)
gives the [lifted gain](Gram/RationalTraceLiftGain.lean).
For equal maps the [full split](Gram/RationalTraceFullSplit.lean)
and [two minor bounds](Gram/RationalTraceDiagonal.lean)
give the [diagonal gain](Gram/RationalTraceDiagonalGain.lean).
Read the [rank](Gram/RationalTraceRank.lean) and
[labels](Gram/RationalTraceLabels.lean) of a
[normalized pair row](Gram/RationalTraceEntry.lean).
Both [mixed](Gram/RationalTraceMixedEntry.lean) and
[diagonal](Gram/RationalTraceSameEntry.lean) entries use the
[original table programs](Gram/RationalTraceEntryRead.lean).
Bound a [cross term](Matrices/RationalWeightedCrossBound.lean) and apply a
[weighted triangle inequality](Matrices/RationalWeightedTriangle.lean)
to [finite matrix sums](Matrices/RationalWeightedOperatorSum.lean).
For [scaled isometries](Matrices/RationalUnitaryScale.lean) this leaves
[scalar estimates](Matrices/RationalUnitarySize.lean).
For separate forward and reverse weights, bound the
[paired cross terms](Matrices/RationalSchurCrossBound.lean) to obtain
[a two-term estimate](Matrices/RationalSchurTriangle.lean) and
[Schur's bound for sums](Matrices/RationalSchurOperatorSum.lean).
Apply it to [isometries](Matrices/RationalSchurUnitarySize.lean)
under [two projections](Matrices/RationalTransportScale.lean)
with [separate mass bounds](Matrices/RationalSchurMass.lean).
A [rational square](../RationalArithmetic/OrderBounds/RationalSquarePrice.lean)
can be checked using natural [coefficient bounds](Matrices/RationalSchurCoefficients.lean).
Choose the [dominant gauge](Gram/RationalOrbitPeak.lean) and obtain
[one local size test](Gram/RationalSchurLocal.lean) or
[both tests from a split sum](Gram/RationalSchurSplit.lean).
In the [minor branch](Gram/RationalSchurMinor.lean), the two row indices
combine to give the actual cut index in the
[low moment test](Gram/RationalSchurLow.lean).
Distribute [right multiplication](Matrices/RationalSchurRead.lean) and
compute the [cost of a projected term](Matrices/RationalSchurRank.lean)
before [summing](Matrices/RationalSchurRankSum.lean). This gives a
[bound using the rank](Matrices/RationalSchurProject.lean) of the right projector.
[Two cutoff tables](Matrices/RationalSchurProgram.lean) now supply
[the minor branch](Gram/RationalSchurAssembly.lean) at the projected rank.
Estimate a [signed entry](Matrices/RationalSchurEntry.lean) from two weighted sums and [compute its rational code](Matrices/RationalSchurRowBound.lean) directly from the samples.
[Independent lists of nodes](Matrices/RationalSchurNodes.lean) allow [two changes of variables](Matrices/RationalSchurQuadrature.lean) and [signed phases with reciprocal weights](Matrices/RationalSchurPhases.lean). The [resulting minor estimate](Gram/RationalSchurMixture.lean) uses a separate grid bound at every node.
[Separate denominators](Matrices/RationalSeparateCosts.lean) allow different estimates for a principal contribution and an error. When [the discriminant dominates](Gram/RationalOpenBounds.lean), the [two moment tests](Gram/RationalOpenLocal.lean) follow from [place and volume bounds](Gram/RationalOpenMoments.lean).
Use [the actual frame amounts and computed place constants](Gram/RationalOpenTable.lean) for both the mixed and diagonal estimates.
[Compute the covolume factors](Gram/RationalOpenMeasure.lean) with separate class and coordinate counts in the [reference moment](Matrices/RationalReferenceOrbit.lean).
[Rescale a size test](Matrices/RationalPairRescale.lean) and [choose the mixed moment](Gram/RationalMomentChoice.lean). [Both branches](Gram/RationalMomentSplit.lean) now give [pair witnesses](Gram/RationalMomentWitness.lean). At equal links [the exceptional widths](Gram/RationalEqualTermFlags.lean) imply [simultaneous vanishing](Gram/RationalEqualTermRank.lean) for the normalized terms.
[Locate a row](Matrices/RationalPairLocations.lean) by its indices and [recover its witness](Matrices/RationalPairLocated.lean). [Find contributing pairs](Matrices/RationalPairLocatedRows.lean) using the second term's label and [cover the selected pieces](Matrices/RationalPairLocatedSelection.lean). [Match row parameters](Gram/RationalMomentCalibration.lean) and [verify both tables](Gram/RationalMomentRows.lean). The [index locations](Matrices/RationalOrbitLocations.lean) then [supply both orbit selections](Matrices/RationalOrbitVerification.lean).
The [label bit](Matrices/RationalPairRequiredBit.lean) and [positive pairing test](Matrices/RationalPairKeep.lean) give a [finite filter](Matrices/RationalPairFilter.lean). [Compute the four indices](Matrices/RationalPairScan.lean), [locate all required contributions](Matrices/RationalPairScanRouting.lean) and [recover the conditions on each row](Matrices/RationalPairScanRows.lean).
[Apply the two scans](Matrices/RationalOrbitScans.lean) to the unlisted and threshold masks using separate projection witnesses.
A self-adjoint map that fixes one matrix and kills the other forces zero Hilbert–Schmidt pairing. This holds on the [target](Matrices/RationalSeparatedPair.lean) and, for an invertible source metric, on the [source](Matrices/RationalSeparatedSource.lean).
[Retained pairs have equal marks](Matrices/RationalPairBlockMark.lean) when distinct blocks are separated. [Test membership of the two terms](Matrices/RationalPairFrameTest.lean) and use [single-term counts in both projections](Matrices/RationalOrbitFrameLists.lean).
[Store the rate configuration](Matrices/RationalPairScanConfig.lean) independently of the selected length while leaving space for the geometric input.
[Discharge the frame count by coloring](Matrices/RationalPairFrameColors.lean) on the lists over the reference indices and marks that occur.
The [parallelogram bound](Gram/RationalQuadraticRadius.lean), [integral length gap](Gram/RationalQuadraticIntegralGap.lean) and [scaling law](Gram/RationalQuadraticScaling.lean) separate [short lattice points](Gram/RationalLatticeBall.lean). [Signed residues](Gram/RationalLatticeResidue.lean) yield an [integral quotient vector](Gram/RationalLatticeQuotient.lean), so a [word of residues](Gram/RationalLatticeWord.lean) determines each point. [Pack lists of points](Gram/RationalLatticeList.lean) in the same metric.
[Compute six frame colors](Gram/RationalFrameWords.lean), [bound their sizes](Gram/RationalFrameWordBounds.lean) and [recover the columns and residues](Gram/RationalFrameWordRead.lean). [Count the separated lists](Gram/RationalFrameWordCount.lean) and [use the count in both pair tests](Matrices/RationalPairFrameRealization.lean).
[Sample data](Gram/RationalMinorSamples.lean) keep the same projected matrix and list of isometries in both directional bounds.
[Dimension estimates](DifferenceTensor/SpreadRamifiedDimension.lean) control the fraction of grid columns retained.
[Projected rank](Matrices/RationalProjectedRank.lean) bounds the loss by the ambient codimension.
Apply it to the [grid](DifferenceTensor/ProjectedDifferenceRank.lean) after a
[scaled isometry](Matrices/RationalScaledIsometry.lean).
[Row sampling](Matrices/RationalRowSampling.lean) realizes each [line sum](DifferenceTensor/RationalDifferenceLine.lean)
as a matrix. [Test reduction](DifferenceTensor/ProjectedDifferenceTests.lean) removes its contribution exactly.
[Signed quadratic bounds](Matrices/RationalSignedQuadratic.lean) and [column combinations](Matrices/RationalCombinationCap.lean)
bound the [lifted differences](DifferenceTensor/DifferenceLiftCap.lean) in any positive metric.
[Prefix sums](DifferenceTensor/DifferencePrefix.lean) reconstruct the outer axis in
[signed coordinates](DifferenceTensor/DifferenceCoordinates.lean) while preserving
[earlier line constraints](DifferenceTensor/DifferenceTraceDescent.lean).
The [constraints at each stage](DifferenceTensor/DifferenceConstraints.lean) give
[explicit integral coefficients](DifferenceTensor/DifferenceRecovery.lean) for every array with zero line sums.
[Clearing columns](Matrices/RationalColumnDenominator.lean) transfers the
[line kernel](DifferenceTensor/RationalDifferenceKernel.lean) to signed arrays.
[Matrix recovery](DifferenceTensor/RationalDifferenceRecovery.lean) gives a rational factorization at the original scale.
The [common scale](Local/RationalColumnScale.lean) remains a unit at every integral prime.
[Saturated embeddings](Local/RationalSaturatedColumns.lean) preserve the clearing cost
[exactly on the difference grid](DifferenceTensor/DifferenceSaturation.lean).
The [maximum test cost](DifferenceTensor/DifferenceRestrictedCost.lean) on all integral inputs is attained on the basis.
[After projection](DifferenceTensor/ProjectedKernelTests.lean), agreement there determines the test on the whole line kernel.

For any [cyclic action](Matrices/RationalCyclicAction.lean), the
[orbit sum](Matrices/RationalCyclicOrbitSum.lean) kills differences.
The [sum of prefixes](Matrices/RationalCyclicPrimitive.lean) gives
[Charge the determinant of a cyclic difference to the order](Matrices/RationalCyclicValuation.lean).
a section on its kernel using [division by the period](Matrices/RationalNaturalScaling.lean).
Both sums [commute](Matrices/RationalCyclicCommutation.lean) with every equivariant map.
For [commuting families](Matrices/RationalCyclicFamily.lean), moving
operators through [earlier factors](Matrices/RationalCyclicPrefix.lean)
identifies the [product image](Matrices/RationalCyclicImage.lean)
with the [joint orbit kernel](Matrices/RationalCyclicKernel.lean).
For [integral generators](Matrices/RationalCyclicIntegral.lean), a
[common denominator](Matrices/RationalCyclicDenominator.lean) and
[scalar clearing](Local/RationalScalarClearing.lean) give the
[local cost](Matrices/RationalCyclicCost.lean) of testing the kernel.
The [parallelogram law](Matrices/RationalParallelogram.lean)
controls [one difference](Matrices/RationalCyclicLength.lean) after
a rectangular map and [the full product](Matrices/RationalCyclicProductBound.lean)
gives [column bounds](Matrices/RationalCyclicColumns.lean).
The [selected range](Matrices/RationalSelectedRange.lean)
computes [traces of idempotents](Matrices/RationalIdempotentTrace.lean)
and bounds the [loss of dimension](Matrices/RationalIdempotentLoss.lean)
under commuting projections.

An idempotent E distinct from zero and the identity has
[rank strictly between zero and the dimension](Matrices/RationalProperIdempotent.lean).
Both E and its complement have positive rank.
For [cyclic retractions](Matrices/RationalCyclicRetraction.lean)
the [orbit trace](Matrices/RationalCyclicOrbitTrace.lean) bounds the discarded
dimension and yields a [rank estimate](Matrices/RationalCyclicRank.lean).

With the [induced metric](Matrices/RationalInducedMetric.lean),
the [Gram error vanishes](Matrices/RationalGreedyInducedMetric.lean)
and [ambient containment](Matrices/RationalGreedyBlockMoments.lean)
bounds the block dimension. [Greedy selection](Matrices/RationalGreedyIndependentBlock.lean)
then needs only the second moment of the averaged range projectors
in addition to the action and numerical hypotheses.

[Images of pivot columns](Matrices/RationalSelectedImages.lean)
retain the same indices. [Projection loss](Matrices/RationalProjectedPoolRank.lean)
therefore applies to redundant pools, and [tested cyclic blocks](Matrices/RationalCyclicSelectedTests.lean)
inherit both the length and clearing bounds.
The [width allowance](Matrices/RationalGreedyWidthBudget.lean)
covers the original dimension, and the [translated greedy basis](Matrices/RationalGreedyIndependentBasis.lean)
is independent in the target.
[Clearing an extension](Local/RationalAbsorbedClearing.lean) charges the
old prefix and the incoming pool once each.
[Greedy clearing](Local/RationalGreedyClearing.lean) bounds the cost
after j selections by j times a common block budget.
[An extension](Matrices/RationalAbsorbedImages.lean) and the
[greedy sequence](Matrices/RationalGreedyImages.lean) preserve a common
squared length bound on the tested images.
[A translated cyclic test](Matrices/RationalTranslatedCyclicTest.lean)
and its [uniform version](Matrices/RationalGreedyCyclicTests.lean)
combine this estimate with local clearing on the same basis.
[The one-sided energy inequality](Matrices/RationalEnergyBudget.lean)
suffices for both the step gain and iterated selection.
[Restoring the complement](Matrices/RationalCompressedIdentity.lean)
preserves the squared error estimate, so [compression](Matrices/RationalCompressedBudget.lean)
and [projection on both sides](Matrices/RationalProjectedEnergy.lean)
preserve the upper budget.
[Comparing averages](Matrices/RationalAverageComparison.lean) twice
gives [a second-moment bound](Matrices/RationalAverageSquare.lean)
from [pairwise overlaps](Matrices/RationalEnergyOverlap.lean) after
[restricting the source](Matrices/RationalRestrictedAverage.lean).
[Fixed matrix factors](Matrices/RationalAverageMultiplication.lean)
give [target compression](Matrices/RationalTargetAverage.lean).
The [first moment](Matrices/RationalProjectedFirstMoment.lean) and
[projected selector](Matrices/RationalProjectedSelection.lean)
use the original Gram error before both projections.
[Reindexing a test](Matrices/RationalAverageTraceSum.lean) and
[common isometry invariance](Matrices/RationalTranslatedOverlap.lean)
reduce the [second moment](Matrices/RationalOrbitSecondMoment.lean)
to [one finite orbit sum](Matrices/RationalSingleOrbitSum.lean).
[Rank gain](Matrices/RationalAbsorbedRank.lean) is monotone in the
incoming span. [Greedy comparison](Matrices/RationalGreedySpan.lean)
therefore transfers a [step](Matrices/RationalGreedyPoolStep.lean)
and the [whole selection](Matrices/RationalGreedyPoolSelection.lean)
to a spanning pool.
[Cyclic candidates](Matrices/RationalCyclicPool.lean) meet this
span condition. The [rank loss](Matrices/RationalCyclicLoss.lean)
comes from orbit traces. [Selection](Matrices/RationalCyclicPoolSelection.lean)
and [tested bounds](Matrices/RationalGreedyPoolTests.lean) apply to
the same basis from the redundant difference pool.
[Testing on the kernel complement](Matrices/RationalEnergyDimension.lean)
and [comparing the estimates](Matrices/RationalEnergyRate.lean)
give the dimension condition for greedy selection.
[Reflection](Matrices/RationalReflectedGram.lean) converts an upper
trace estimate into a [lower energy bound](Matrices/RationalRetainedEnergy.lean).
[The two loss terms](Matrices/RationalDiscardedProduct.lean) can
be estimated on the whole source.
[Hilbert–Schmidt comparison](Matrices/RationalInnerBound.lean) bounds
the [trace of an arbitrary error](Matrices/RationalTraceError.lean).
The [discarded energy](Matrices/RationalDiscardedTrace.lean) then
depends on the model only through an upper trace bound and a squared
error estimate.
For a [projected Gram operator](Matrices/RationalProjectedGram.lean),
[finite sums](Matrices/RationalSplitCompression.lean) admit an exact
[weighted decomposition](Matrices/RationalWeightedCompression.lean).
Taking the [weighted trace](Matrices/RationalWeightedMatrixSum.lean)
gives a [loss estimate](Matrices/RationalWeightedDiscard.lean).
[Permutation means](Matrices/RationalMeanTrace.lean) control the trace
when the coefficients are invariant.
The [squared length of a projector row](Matrices/RationalProjectorRow.lean)
is its diagonal entry. This gives the [coefficient bound](Matrices/RationalInvariantDiscard.lean)
from a single value.

For a family of operators, [weighted inner products](Matrices/RationalWeightedInner.lean)
give the [cross Gram matrix](Matrices/RationalFamilyGram.lean) of
[combinations on the left](Matrices/RationalFamilyGramLeft.lean) and
[on the right](Matrices/RationalFamilyGramRight.lean). A symmetric
idempotent on the index set [contracts the total squared norm](Matrices/RationalFamilyContraction.lean).
[Repeated values](Matrices/RationalRepeatedMass.lean) up to
[isometry](Matrices/RationalProjectedFamilyBound.lean) give a bound on one
operator. [Reindexing](Matrices/RationalMatrixReindex.lean) gives these
[copies](Matrices/RationalEquivariantFamily.lean) from a
[translation law on the support](Matrices/RationalTranslationRule.lean).
This bounds the [convolution error](Matrices/RationalConvolutionError.lean), also [with approximate translates](Matrices/RationalApproximateConvolution.lean),
in the [one-place estimate](Matrices/RationalDiscardedMoments.lean).
The [Gram error](Matrices/RationalRepeatedGram.lean) uses the same
restricted moment on the [reference rows](Matrices/RationalReferenceRows.lean).
[ProjectionData](Matrices/RationalProjectionMoments.lean) states the
two deductions together.
[Natural orbit weights](Matrices/RationalOrbitWeights.lean) clear the
full second moment by a computed common denominator.
The [near-identity mass](Matrices/RationalNearIdentityMass.lean)
bounds [every weight in the orbit](Matrices/RationalOrbitPeak.lean).
[Relative weights](Matrices/RationalOrbitPairing.lean) are entries of
the Gram matrix of the translated energy operators.
[Young's inequality](Matrices/RationalInnerYoung.lean) bounds a
rectangular matrix in terms of an approximation and its residual.
[Direct pool selection](Matrices/RationalGreedyPoolDirect.lean) allows
the tested candidates to use a different normalization from the map
in the moment estimates.
The [cyclic comparison section](Matrices/RationalCyclicComparison.lean)
also handles a change of source coordinates after the differences.
[Orbit link tests](Matrices/RationalOrbitLinks.lean) use a common
identity term for the mixed pairs and the cutoff error.
[Matrix sum expansion](Matrices/RationalOrbitExpansion.lean) and
[one-sided bounds](Matrices/RationalOrbitCross.lean) distinguish
the eligible diagonal from the residual pairings.
[Computed pieces](Matrices/RationalLinkCharges.lean) build the cut
matrix and clear the diagonal and positive residuals separately.
The [orbit test](Matrices/RationalOrbitPieces.lean) applies those
weights separately to the open and terminal portions.
[Terminal decay](Matrices/RationalOrbitDecay.lean) uses the
unscaled level-prime estimate on the eligible diagonal.
The [mass comparison](../../Combinatorics/WeightedTests/SpreadLinkRescale.lean)
clears the two rank totals using the same product of factorials.
[Kernel witnesses](Matrices/RationalResidueForms.lean) derive the
minor counts from normalized pivots and translations of the forms.
[Pivot search](../../Combinatorics/WeightedTests/SpreadPivotKernel.lean)
constructs the failed-block indicator and the scalar injection from
one bounded search.
[Kernel membership](../../Combinatorics/WeightedTests/SpreadResidueZeroForm.lean)
is determined by summing the residues of the form over all inputs.
[Scalar homogeneity](../../Combinatorics/WeightedTests/SpreadResidueHomogeneous.lean)
gives the required closure.
[Translation permutations](../../Combinatorics/WeightedTests/SpreadResiduePermute.lean)
come from the first input with nonzero value and its normalization.
[Packed matrix evaluation](../../Combinatorics/WeightedTests/SpreadMatrixForm.lean)
supplies the linearity laws directly from the matrix rows.
[Open rows](../../Combinatorics/WeightedTests/SpreadMatrixOpen.lean)
have trivial kernel at every tested width.
[Assignment blocks](Matrices/RationalAssignmentBlocks.lean)
use one vacant place for the vector and dual refinements at every width.
[The computed orbit test](Matrices/RationalOrbitAssignment.lean)
constructs the rank, stabilizer, coset labels and both child programs.
[Matrix actions](Matrices/RationalOrbitCoordinateTests.lean) compute
all the minor tests. [Dual transport](Matrices/RationalOrbitDualAction.lean)
supplies the two action laws and pairing invariance from a single
adjoint identity and two transport identities.
[Orbit programs](Matrices/RationalOrbitPrograms.lean) assemble the
tests from the actions, a list of exceptions and the matrix pieces.
[Image exclusion](Matrices/RationalOrbitExceptions.lean) removes each
element obtained from two residue tables and a bounded index.
[The terminal diagonal](Matrices/RationalOrbitMeetDiagonal.lean) is
bounded by a sum over a norm threshold independent of the assignment.
[Common bounds](Matrices/RationalOrbitCommonBounds.lean) use one pair of
error estimates for the two ranks. [Scalar translates](Matrices/RationalOrbitScalarLine.lean)
preserving the first isotropic line do not contribute to the open sum.
[Two weighted families](Matrices/RationalOrbitPairBounds.lean) suffice for
the mixed terms and the diagonal above the meet threshold.
[Piecewise bounds](Matrices/RationalLinkOutput.lean) suffice to bound each
output using only the nonzero pieces on the diagonal and signed pairings
for the mixed sum.
[Matrix sums](Matrices/RationalPiecePairing.lean) reduce each such bound
to estimates on the pairings of individual summands.
[Matrix Fubini](Matrices/RationalMatrixFubini.lean) and
[entrywise splitting](Matrices/RationalMatrixSumSplit.lean) give an
[exact partition](Matrices/RationalMatrixPartition.lean) using
[masked matrices](Matrices/RationalMaskedMatrix.lean).
[Grouped pairings](Matrices/RationalGroupedPairing.lean) use this
partition to construct the two factors.
[Table extensionality](../../Foundations/TableEntries.lean) upgrades
[entrywise agreement of summands](Matrices/RationalMatrixSumCode.lean)
to equality of the matrix sum codes. [Rows](Matrices/RationalRectangularRows.lean)
and [rectangular products](Matrices/RationalRectangularProduct.lean)
support composition and integrality at a prime.
[Output groups](Matrices/RationalOutputGroups.lean) use a common
output index for the label and matrix programs.
[Zero factors](Matrices/RationalZeroPairing.lean) dispose of all
[excluded pairs](Matrices/RationalActivePair.lean). Test the
[remaining entries](Matrices/RationalActiveRectangle.lean) at
[each output](Matrices/RationalOutputPairs.lean) and
[allocate weights](Matrices/RationalPairAllocation.lean) by piece to
[dominate both selected totals](Matrices/RationalPairDomination.lean).
[Rectangular Hilbert–Schmidt Cauchy–Schwarz](Matrices/RationalHilbertSchmidtBound.lean)
reduces the [pairing estimate](Matrices/RationalPairAllowance.lean) to
bounds on the squared norms of the two individual terms.
[Individual witnesses](Matrices/RationalPairWitness.lean) give a bound for each active pair.
[Coverage](Matrices/RationalPairCoverage.lean) and [selection](Matrices/RationalPairSelection.lean)
turn these bounds into [both weighted tests](Matrices/RationalComputedPairTests.lean).
[The orbit estimate](Matrices/RationalComputedOrbit.lean) combines these tests for a single grouping.
For a count scale P/L, the individual bounds use u/(v L). This keeps P and L exact.
[Both projections](Matrices/RationalReferenceOrbit.lean) use the same reference table and fourth moment.
Their geometric inputs are grouped in `projectionData`, separately from the two rate tests.
[Common norm bounds](Matrices/RationalQuarterNorm.lean) control the cross terms in a sum.
[The two size tests](Matrices/RationalFrameNorm.lean) accept a principal matrix and an error.
[Positive kernels](Matrices/RationalOrbitPositive.lean) give the
signed quadratic inequality for natural Gram entries, including the
relative weights. [Family weights](Matrices/RationalFamilyWeights.lean)
clear squared norms using the diagonal of the cross Gram matrix.
[Orbit comparison](Matrices/RationalOrbitComparison.lean) clears the
matrix Young inequality at three independent scales.
[The two cases](Matrices/RationalOrbitCases.lean) use an approximation
on the open or nonscalar portion of the maximizing assignment.
[Counting the whole set](Matrices/RationalOrbitCounting.lean) is
another sufficient condition for the terminal case.
[Signed column products](Gram/SignedDot.lean) are shared by the
integer and rational proofs. For a [vector test](Matrices/RationalKernelTests.lean)
of a scaled Gram matrix, the double sum is nonnegative. For
[relative indices](Matrices/RationalRelativeTests.lean), this gives
a bound on one sum over the orbit.
[Residue tests](Matrices/RationalResidueTests.lean) obtain this
comparison from the two finite orbits and the scaled Gram identity.
The [mean over the second test vector](Matrices/RationalResidueMean.lean)
then needs the two stabilizer bounds only away from the axes.
The [signed Gram sum](Gram/FiniteGramEnergy.lean), [complex Gram exchange](Gram/SpreadGramExchange.lean),
[tensor comparison](Gram/SpreadTensorEnergy.lean) and [coset restriction](Gram/SpreadFixerGram.lean)
use only finite sums and integer coordinates.
The same holds for [orbit Gram bounds](Gram/SpreadPositiveOrbit.lean),
[greedy Gram selection](Gram/SpreadGreedyGram.lean) and
[compression](Gram/SpreadGramCompression.lean).
[Rectangular compression](Gram/SpreadRectangularCompression.lean) and [the product identities for a coisometry](Gram/SpreadInducedIdentity.lean) give [the isometric action on a stable image](Gram/SpreadInducedProjection.lean).
A [second Gram factor](Matrices/RationalKernelFactor.lean)
can be absorbed into the test vectors. In particular
[coset restrictions](Matrices/RationalKernelRestriction.lean)
preserve the [residue comparison](Matrices/RationalRestrictedResidue.lean).
[Refinement of the maximizing assignment](Matrices/RationalResidueExtensions.lean)
bounds both stabilizers in the restricted mean. The unrestricted case
uses the [constant Gram factor](Matrices/RationalKernelUnit.lean).
[Leading minors](Matrices/RationalResidueMinors.lean) control the
closed set for a [matrix orbit](Matrices/RationalOrbitMinors.lean).
[OrbitTests.bound](Matrices/RationalOrbitTests.lean) combines this
with the terminal count and approximation estimates.
[Mixed terms](Matrices/RationalOrbitMixedTerms.lean) in the squared norm
of the approximation and the error in cutting the sum have separate
allowances.

## Determinant valuations

[The optimal filtered Gram bound](Local/RationalGramDefect.lean) gives the
attaining shift, the quotient lattice value and the exact loss on the
auxiliary columns for any full-rank rectangular system of rows.
[A kernel lift](Local/RationalLocalLifting.lean) bounds this loss by the
valuation of its auxiliary determinant. [Smith coordinates](Local/RationalOptimalKernelLift.lean)
produce a lift attaining the bound.
[Clearing after column selection](Local/RationalSelectedClearing.lean) costs
no more than clearing the full image. [The valuation bound](Local/RationalPoolValuation.lean)
uses the cost before selection at any prescribed shift.
[Concatenation](Local/RationalClearingSum.lean) adds the two allowances.
[Bounded induction](Local/RationalClearingBlocks.lean) gives a uniform
bound for a list of blocks, including [selected images](Local/RationalClearingImages.lean)
under any rectangular map.
[Column selection](Local/RationalSelectedColumns.lean) preserves integrality
after applying a matrix. The [completion bound](Local/RationalCompletionGain.lean)
prices the added vectors using one denominator for the rows. The
[short block estimate](Local/RationalShortBlock.lean) applies it to the
computed basis, using only the original columns in the lower bound.
[Identity rows](Local/RationalCoordinateGain.lean) give a lower bound
equal to the valuation of the original row lattice.
A [local Smith completion](Local/RationalSmithCompletion.lean) realizes
this valuation exactly. [Optimality](Local/RationalShortGainOptimal.lean)
holds for the bound that charges a common denominator on all auxiliary columns.

[Integral transforms](Determinants/RationalDeterminantPrimeFloor.lean)
give a lower bound for the valuation of the middle determinant when
the product of three rational matrices is integral at a prime.
[Gram products](Determinants/RationalDeterminantGramFloor.lean)
and [Gram matrices](Determinants/RationalDeterminantGramMatrix.lean)
transfer the bound to the determinant of a bilinear form in a new basis.

For the entrywise test, [prime integrality](Determinants/RationalPrimeIntegralSum.lean)
of a scaled sum follows from a [signed valuation bound](Determinants/RationalPrimeSumFloor.lean)
on each nonzero term. [Transport through rational equality](Determinants/RationalPrimeIntegralTransfer.lean)
requires a reduced destination. [Matrix product entries](Matrices/RationalMatrixProductGuard.lean)
satisfy this condition automatically.

For a [sum of weighted pairs](Determinants/RationalPrimePairReplay.lean),
check the coefficient and each factor for integrality at the prime.
The row and column tests can differ. A triple matrix product supplies
the reduced entries required by the criterion.

For a [locally integral pairing](Determinants/RationalPairedPrimeFloor.lean)
`P J V`, bound the sum of the determinant valuations of the two changes
of basis. To compare Gram determinants on a fixed basis, bound the
change of metric alone.

For a [weighted rational product](Determinants/RationalPrimeProductCoefficient.lean),
use a p-integral coefficient if all factors already meet the desired bound.
If each of L factors falls short by `w = ⌊2U/p⌋`,
[round once for the product](Determinants/RationalPrimeProductCollision.lean)
and multiply the coefficient by `p^⌈2LU/p⌉`.

For a triple matrix product, [check integrality column by column](Determinants/RationalPrimeMatrixReplay.lean).
Selected entries can be scaled sums of [weighted products](Determinants/RationalPrimeProductReplay.lean).
A different coefficient can pay the valuation shortfall for each product.

For Taylor coefficients, [change the clearing factor](Determinants/RationalFactorialIntegral.lean)
using its valuation. An odd prime allows [one extra factor per two degrees](Determinants/RationalQuadraticFactorial.lean).
The bound covers [signed fractions](Determinants/RationalQuadraticFactorialTerms.lean),
[products](Determinants/RationalQuadraticFactorialProduct.lean) and
[Cauchy sums](Determinants/RationalQuadraticFactorialSeries.lean).

## An upper bound for a Gram determinant

The valuation bounds above are lower bounds at each prime. The matching
upper bound for the absolute value is
[Hadamard's inequality](Gram/RationalGramHadamard.lean) for
`determinant (gramMatrix H Y m) m`. Let `w` assign a natural weight to each
row and let `det H` be the product of these weights. Then the determinant
of `Yᵀ H Y` equals the determinant of the weighted Gram table of the
embedded matrix. For `m ≥ 1` it is nonnegative. If the weighted squared norms of the
first `r` columns of `Y` are at most `L` and the others are at most `M`,
the determinant is at most `L^r · M^(m-r)`. The proof compares
determinants and uses no sum over matrix cells: the weighted adjoint is
the transpose with its columns scaled, so the product rule, the scaling
rule and the transpose rule give `(∏ w) · det(Y)²` on both sides. The
[mixed Hadamard bound](Gram/RowGramMixedHadamard.lean) follows from the
[per-column inequality](Gram/RowGramColumnHadamard.lean). Give column
`i` the cap `L` for `i < r` and `M` otherwise. The
[product of these caps](../RationalArithmetic/FiniteProducts/FactorOperations/RationalTwoBlockProduct.lean)
is exactly `L^r · M^(m-r)`, even when one group is empty.

When the two caps are natural fractions `a/b` and `c/e`, the
[same determinant](Gram/RationalGramBound.lean) satisfies
`bounded (embed Q) (a^r · c^(m-r)) (b^r · e^(m-r))`. This is the form in
which a product of scalar caps is priced by a sum of logarithms.

[Combine two logarithmic prices](Gram/RationalGramFloorPrice.lean)
at positive denominators `W,D` for the two groups of columns.
If `D(α + 2W) ≤ N + WK`, the short column price `α/W` fits
below `(floor(N/W) + K − 1)/D`. The other columns retain
their price `β/D`.

[Bound the one-column Gram price from below](Gram/RationalGramBlockLower.lean).
Use `block_price_lower` with positive multiplicity and
denominator, padding at least three and a lower bound on the
signed numerator.

[Combine two upper bounds with a frame lower bound](Gram/GramPriceCancellation.lean).
Use `GramPriceCancellation.compare` with the prescribed common
scales and allowance. The sum and lift are compared with the frame
after deducting one unit from its price.

For a general metric `H`, two hypotheses serve different purposes.
To bound the determinant, it suffices to give [a frame](Gram/RationalGramFrame.lean)
`A` with `b` rows and natural row weights whose weighted Gram determinant
equals the embedded determinant of `H`. After the
[column change](Gram/RowGramChange.lean) by `Y`, the weighted Gram
determinant of `A Y` is the embedded determinant of `Yᵀ H Y`. Bounds on
the weighted squared norms of the columns of `A Y` therefore apply.

To recover the entries as well, assume the embedded table of `H` equals
the weighted Gram table of `A`. Then `framed_gram_code` identifies the
entire embedded table of `Yᵀ H Y` with the weighted Gram table of `A Y`.
In particular, its diagonal entries are the weighted squared column norms.
This argument works for rectangular frames.

[Bounds on individual column entries control the Gram diagonal](Gram/SpreadBasisShortSquared.lean).
[Pivot history](Gram/SpreadBasisPivots.lean) on [an appended table](Gram/SpreadBasisAppend.lean) uses [a spanning second block](Gram/SpreadBasisSpan.lean) to [choose a basis](Gram/SpreadBasisChoice.lean), [verify its projection](Gram/SpreadBasisProjection.lean) and [lift the selected columns](Gram/SpreadBasisLift.lean).
[Agreement of rectangular tables preserves rank](Gram/SpreadBasisCompression.lean). [Read the chosen columns through a linear map](Gram/SpreadBasisMap.lean) and [lift independence through the map](Gram/SpreadBasisIndependent.lean).
The Gaussian rational [adjoint](Gram/SpreadAdjoint.lean) gives the
[Gram kernel criterion](Gram/SpreadGramRank.lean) and the
[dual frame](Gram/SpreadProjectorDual.lean). [Cyclicity](Gram/SpreadMatrixTrace.lean)
and [symmetry](Gram/SpreadProjectorSymmetry.lean) compute the
[projector mass](Gram/SpreadProjectorTrace.lean). If P Y Q = Y Q,
the [excess captured by P](Gram/SpreadProjectionDifference.lean)
is the squared norm of P Y − Y Q.

[Two metrics](Gram/RationalGramDiagonal.lean) are constructed. The
diagonal matrix `D` of the weights has their product as determinant and
is nonsingular for positive weights. For a square rational `L`, the
metric `Lᵀ D L` has the embedded `L` as a frame. Every positive definite
rational form has this shape, and the bound for `det(Yᵀ Lᵀ D L Y)` needs
caps on the weighted squared norms of the columns of `L Y` only.

A [factorization certificate](Gram/RationalGramCertificate.lean) supplies
this stronger hypothesis for a metric given by its own table, such as a
trace form. Suppose each entry of `H` has the same rational value as the
corresponding entry of `Lᵀ D L`. The original rational codes can differ.
The theorem `matrix_of_sameCells` proves equality of the embedded table
codes. Applying `factored_gram_matrix` then gives the full weighted Gram
representation for `Yᵀ H Y` with frame `L Y`.

The bound can be used [without a logarithm](Gram/RationalGramCeiling.lean).
Write `U/V` for the product of the two caps with their column counts. If
`U · bot ≤ top · V` for natural terms `bot` and `top`, then the determinant
`Q` satisfies `|num Q| · bot ≤ top · den Q`, and `Q` is not zero when the
weights are positive and `L` and `Y` are nonsingular. This holds for the
metric `Lᵀ D L` and for a metric with a factorization certificate. It rests
on a statement about one rational: a code whose embedding is bounded by
`U/V` has `V · |num q| ≤ U · den q`
([`RationalEmbeddedBound`](../RationalArithmetic/Embeddings/RationalEmbeddedBound.lean)).

For a symmetric metric with positive pivots, the
 [diagonal test](Gram/RationalGramDiagonalCeiling.lean) uses the exact
 product of the diagonal entries of `Yᵀ H Y`. This avoids choosing
 column caps. The [order lemma](../RationalArithmetic/Embeddings/RationalOrderCeiling.lean)
 passes a cleared inequality from any rational upper bound to a
 nonnegative rational below it. Only the stored denominators need to be positive.

## p-Local Smith normal form, lattices, and optimal carry

To compare the sums of the first `m` diagonal valuations of two matrices,
[`diagValSum_congr`](Local/RationalLocalSmith.lean) needs only equality of
their diagonal entries for `i < m`. For example, taking a
[leading submatrix](Local/RationalLocalLattice.lean) preserves this sum.
If a natural-valued function computes each valuation,
[`diagValSum_ofNat`](Local/RationalLocalSmith.lean) turns the integer sum
into a natural sum. The [binary case](Local/RationalLocalDuality.lean)
uses this to count the entries with valuation one.

For a diagonal matrix with entries `p^{f(i,x)}`, the exponent program
can use a parameter `x` independent of the matrix code.
[`diagValSum_ofNat_param`](Local/RationalLocalSmith.lean) lets
[`determinant_pPow_diagonal`](Local/RationalLocalModuleLength.lean)
read the determinant valuation as the sum of those exponents.

In the [kernel and image calculation](Local/RationalLocalModuleLength.lean),
a rectangular matrix gives two sums of different lengths. On the common
diagonal the truncated exponent `t` contributes `e − t` to the kernel
and `t` to the image. Outside it, the kernel exponent is zero and the
image exponent is `e`. The zero tail lets us give both sums the image
bound `m`. Now summing `kerExp_add_imExp` gives `m e` directly.

The same complementary exponent describes divisibility. For `p`-integral
rationals `x` and `y`, let `t` be the valuation of `y` truncated at `e`,
with `t = e` when `y = 0`. Then `p^e` divides `x y` precisely when
`p^(e − t)` divides `x`. Both directions of
[`atLeast_mul_iff_truncExp`](Local/RationalLocalModuleLength.lean) enter
the kernel proof.

For a prime `p`, taking `p`-integral linear combinations of the rows
cannot increase the cost of clearing the columns. The lemma
[`clearCost_le_of_integral_factor`](Local/RationalLocalClearing.lean)
takes an entrywise equality `A = L B` and a proof that `L` is `p`-integral.

This comparison lets us change coordinates without comparing basis codes.
For fixed dimensions and `N ≤ M`, the
[auxiliary clearing cost](Local/RationalLocalOptimalCarry.lean)
of an `M × N` matrix `T` and a block `Z` depends only on `T Z`.
For `N = u + c`, blocks `Y` and `Z` of widths `u` and `c`, and a fixed scale,
[`filteredCarryCost_eq_of_products`](Local/RationalLocalGramBridge.lean)
only needs entrywise equality of `T Y` and `T Z` with the corresponding
products for the other presentation. Both statements allow deficient rank.

- [`Local/RationalPrimeValuationOrder.lean`](Local/RationalPrimeValuationOrder.lean) — prime-valuation order, clearing exponents `clearExp`, and minimum-valuation scans.
- [`Local/RationalMatrixAlgebra.lean`](Local/RationalMatrixAlgebra.lean) — rectangular matrix product, entrywise `matEq`, determinant multiplicativity, and `p`-local unimodularity.
- [`Local/RationalElementaryMatrices.lean`](Local/RationalElementaryMatrices.lean) — elementary row/column swap and shear matrices and unimodularity.
- [`Local/RationalBlockMatrices.lean`](Local/RationalBlockMatrices.lean) — `subMat`, `hcatMat`, `vcatMat`, `blockDiagMat`, and block-diagonal determinant multiplicativity.
- [`Local/RationalPivotElimination.lean`](Local/RationalPivotElimination.lean) and [`Local/RationalLocalSmith.lean`](Local/RationalLocalSmith.lean) — `p`-local pivot elimination and full Smith Normal Form (`smithS`, `smithL`, `smithR`).
- [`Matrices/RationalMatrixScalingLaws.lean`](Matrices/RationalMatrixScalingLaws.lean) proves `det(cA) = cᵐ det(A)` by identifying the embedded scalar matrix with a diagonal matrix. It also gives the entrywise integrality rule `integral_scale_at`.
- [`Local/RationalLocalInversion.lean`](Local/RationalLocalInversion.lean) gives explicit `GL_m(ℤ_(p))` inversion (`ratSmithInv`) and diagonal reciprocal clearing.
- [`Local/RationalMatrixEntryBounds.lean`](Local/RationalMatrixEntryBounds.lean) — For a nonzero scalar `d`, the entries of a well-formed rational matrix `W` are integral at `p` exactly when every entry of `d W` has valuation at least `v_p(d)`. The inverse and projector tests use this criterion with a determinant as the common denominator.
- [`Local/RationalLocalClearing.lean`](Local/RationalLocalClearing.lean) — optimal left/right clearing (`colClearMat`, `rowClearMat`, `clearCost`) and universal integral factorizations.
- [`Local/RationalLocalLattice.lean`](Local/RationalLocalLattice.lean) — row-generated `p`-local lattices (`rowBasis`, `rowLatticeVal`), filtered row bases (`filteredRowBasis`, `filteredRowCost`), and stack determinant/Gram floors.
- [`Local/RationalLocalOptimalCarry.lean`](Local/RationalLocalOptimalCarry.lean) — quadratic form floor (`determinant_quadForm_ge_two_rowLatticeVal`), metric coordinate-change invariance, single-block dominance, and filtered optimal carry (`optCarryMat`, `filteredCarryMat`, `filteredStackGain_monotone`).
- [`Local/RationalBlockTriangular.lean`](Local/RationalBlockTriangular.lean) — `zeroMat`, `matNeg`, `matAdd`, `blockLowerTri`/`blockUpperTri`, unconditional block-triangular determinant factorization (`determinant_blockLowerTri`, `determinant_blockUpperTri`), shift-permutation unimodularity, and upper-right-zero valuation floor (`determinant_blockUpperRight_zero_floor`).
- [`Local/RationalLocalDefect.lean`](Local/RationalLocalDefect.lean) — `subMat` algebra, shift-permutation `rowLatticeVal` invariance, optimal-carry gain (`optCarryGain`, `stabilizeExp`), stabilized filtered-stack gain, raw/filtered local defect identities and monotonicity, and exact valuation identities for quotient and fixed-gain augmented stacks (`quotientStackMat_val_eq`, `fixedGainStackMat_val_eq`, `fixedGainStackMat_stabilized_ceiling`).
- [`Local/RationalLocalExceptional.lean`](Local/RationalLocalExceptional.lean) — matrix ring distributivity and inverse uniqueness, `p`-unit perturbation & near-identity unimodularity (`exact_factor_of_near_inverse`), elementary-divisor retraction & exceptional-prime exact inclusion (`retract_smith_decompose`, `exceptional_prime_exact_inclusion`), Smith layer-counting & truncated torsion-length equivalence (`rowLatticeVal_eq_smith_layerCount`, `rowLatticeVal_le_iff_layerCount`), and adjugates & sandwich integrality criteria (`integralRect_adjMat`, `inv_sandwich_integral_iff`, `symmProj_den_iff_adj_div`).
- [`Local/RationalLocalLifting.lean`](Local/RationalLocalLifting.lean) — focused kernel lifting defect bounds (`focused_lifting_defect_le`, `focused_lifting_rect_defect_le`, `focused_lifting_defect_budget`, `filtered_defect_zero_of_full_rank`), constructive finite and iterated `p`-local lattice intersections (`latticeInterBasis`, `latticeInter_val_add_sum_eq`, `latticeInter_universal`, `latticeInter_integral_and_subadd`, `latticeInterSeq`, `latticeInterSeq_props`), multilevel Smith layer-spanning colength drops (`rowLatticeVal_vcat_drop_of_tail_block`, `rowLatticeVal_vcat_drop_of_nearId_tail`, `rowLatticeVal_vcat_drop_ge_layer`), and Hadamard / Cholesky metric-transform local price invariance (`metricTransform_local_invariance`, `symmetric_cholesky_det_shift`, `symmetric_cholesky_metricTransform_invariance`).
- [`Local/RationalLocalEigenvalueCount.lean`](Local/RationalLocalEigenvalueCount.lean) — `p`-local residue-field scalar embedding (`scalarOfNat`, `scalarOfNat_sub_unit_ne`), `λ I - U` characteristic matrices (`charMat`, `charMat_unimodular_of_good`), bad-residue enumeration by [set-bit positions](../../Foundations/BitEnumeration.lean), bad-residue left eigenvectors mod `p` (`bad_residue_left_eigenvector`), mod-`p` linear independence (`eigenMatrix_indep_mod_p`), dimension-bounded bad-residue count (`badResidueCount_le_dim`), and existence of single/pair unimodular shifts (`exists_good_unit_single`, `exists_good_unit_pair`).
- [`Local/RationalLocalTiltingDescent.lean`](Local/RationalLocalTiltingDescent.lean) — `p`-local tilting descent calculus over `ℤ_(p)/p^e`: tilt maps `tiltMap` (`Eγ + u Eφ`), tilting sum-lattice `tiltingSumLattice` (`K_u + K_0`) and `tiltingMatrix` with image-mapping closure (`tiltingSumLattice_maps_into_own_im`, `tiltingSumLattice_maps_into_base_im`), unimodular and good-unit length preservation (`tilting_modLen_le_of_unimodular`, `tilting_modLen_le_of_good`), strict length drop via `tiltingGoodUnitSingle` and pair-cut `tiltingGoodUnitPair` (`tilting_single_strict`, `tilting_pair_strict_and_le`), constructive earliest full-length cut `firstFullCut` (`firstFullCut_eq`, `firstFullCut_minimal`), two-precision `profileRank` descent (`profileRank_lt_of_cut`, `profileRank_le_of_le`), finite-sum strict monotonicity (`sum_lt_params`), and profile-rank descent theorems (`tilting_profileRank_drop_pair`, `tilting_profileRank_drop_single`).
- [`Local/RationalLocalDuality.lean`](Local/RationalLocalDuality.lean) — Constructive `p`-local lattice congruence, intersections, orthogonal duality, and torsion-relation length bounds over `ℤ_(p)/p^e`: `peDivRect_modLen_eq`, lattice intersections/sums/relative length (`interModLattice`, `sumModLattice`, `relLen`, `interModLatticeSeq`, `modLen_inter_add_sum`, `relLen_trans`, `relLen_interSeq_le`, `relLen_preimage_eq`, `relLen_le_of_mapsTo`), orthogonal dual lattices (`dualModLattice`, `dualModLattice_invol`, `dualModLattice_orth_iff`, `kerLattice_transpose_eq_dual_span`, `modLen_ker_le_det_val`, `modLen_ker_right_le_det_val`), `p^t`-torsion preimage filtration (`pPowTorsionPreimage`, `relLen_pPowTorsionPreimage_le`), `0/1` Smith diagonal torsion witnesses (`pTorsionRank`, `pTorsionWitnessMat`, `pTorsion_smith_witness`, `pTorsion_smith_witness_indep`), and prime-torsion relation length bounds (`hasPrimeTorsionRelation`, `relLen_le_of_prime_torsion`, `relLen_le_of_relations`, `relLen_le_of_relations_top`).
- [`Local/RationalLocalSharpMinors.lean`](Local/RationalLocalSharpMinors.lean) — Constructive `p`-local sharp maximal minors, relation-matrix extraction, and block Fitting bounds: rectangular Cauchy–Binet valuation floor (`colSelectMat`, `rowSelectMat`, `atLeast_det_matMul_of_rowMinors`), bounded least sharp-minor search (`firstSharpMinor`, `exists_rowMinor_val_le`), single-row diagonal scaling (`singleRowDiagMat`, `atLeast_det_of_row_atLeast`), sharp maximal minors (`augMat`, `rightKerLattice`, `sharpMinorWord`, `sharpMinorMat`, `sharpMinor_upper_bound`, `sharpMinor_attains`, `sharpMinor_isLeast`), precision weakening and kernel stabilization (`isModLattice_weaken_exp`, `spanModLattice_sub_of_le`, `rightKerLattice_modLen_mono`, `sharpMinor_pure_rows_of_lt`, `rightKerLattice_stabilizes_of_lt`), and constructive linear-combination and pure row-minor block Fitting bounds (`spanCombCoord`, `spanCombMat`, `spanCombMat_congr_spanModLattice`, `spanCombMat_det_val_eq_of_lt`, `blockFitting_comb_bound`, `blockFitting_comb_bound_of_succ`, `blockFitting_rowMinor_bound`).
- [`Local/RationalLocalJacobi.lean`](Local/RationalLocalJacobi.lean) — Constructive `p`-local Jacobi complementary minor identities (`jacobi_complementary_minor_top`, `jacobi_complementary_minor_bot`), hyperbolic border stabilization (`hypBorderMat`, `det_swapped_hyperbolic_border`, `borderedGram`, `det_wide_gram_border`), constructive primitive saturation and universal preimages (`colSatPrim`, `colSatLeftInv`, `colSatFactor`, `colSatInv`, `colSatVal`, `colSat_preimage_iff`), unimodular column extension (`colSat_unimodular_extend`, `hasFullColRank_of_leftInv`, `hasFullColRank_of_bordered_gram_nz`), and orthogonal unimodular basis construction (`fromRows_mul_fromCols_eq_one`, `orthBasisMat`, `orthBasisInv`, `orthBasis_unimodular`, `exists_mulVec_eq_of_orthogonal`).
- [`Local/RationalLocalJacobiRetraction.lean`](Local/RationalLocalJacobiRetraction.lean) — Complementary-lattice Jacobi discriminants (`perpBorderForm`, `perpMat`, `one_add_fromRows_mul_fromCols_eq`, `jacobi_basis_tri_eq`, `jacobi_perp_discriminant`, `jacobi_perp_discriminant_of_det_nz`) and isotropic retraction stabilization (`dualRetractionCols`, `exists_integral_dual_retraction`, `retractProj`, `retractCols`, `gram_retract`, `gram_retract_border`, `colSatVal_retracted_le_stabilized`, `span_retracted_of_span_wide`, `jacobi_retracted`, `jacobi_retracted_val_upper`).

The identities [`selected_initial`](Determinants/CauchyBinet/GaussianInitialMinor.lean) and `minor_initial` recover leading determinants for any selector that agrees with the initial segment.

The lemma [`selected_source_rows_distinct`](Determinants/CauchyBinet/GaussianRowSelectors.lean) preserves distinct row labels under composition with an injective selector.

The lemmas [`selector_det`](Determinants/CauchyBinet/GaussianInitialSelectors.lean) and `selected_dot` replace an initial column selector and commute row selection with dot products.

The estimate [`displacement_le`](Determinants/CauchyBinet/GaussianIncreasingDisplacement.lean) bounds the excess of an increasing selection of N indices below b by N times the difference b − N.

The lemma [`first_of_zero`](Determinants/CauchyBinet/GaussianInitialWord.lean) identifies the unique increasing word with zero total displacement.

The identity [`selected_rotation`](Determinants/CauchyBinet/GaussianDiagonalRotation.lean) factors the weight of an increasing minor into an initial power and a displacement power.

The theorem [`polynomial_length`](Determinants/CauchyBinet/GaussianMinorPolynomial.lean) bounds the stored width of the displaced Cauchy–Binet sum independently of the word count.

The identity [`at_zero`](Determinants/CauchyBinet/GaussianMinorProjection.lean) evaluates the displaced polynomial as the product of the two leading minors, including singular blocks.

The identity [`determinant_rotation`](Determinants/CauchyBinet/GaussianRotatedCauchyBinet.lean) extracts a common power of the rotation parameter from a rectangular product determinant without division.

The laws [`chain_rotation`](Determinants/CauchyBinet/GaussianProductOfMinors.lean) and `chain_center` normalize a product of rotated minors and separate its value at zero into two leading products.

The identity [`amplitude_rotation`](Determinants/CauchyBinet/GaussianMinorAmplitude.lean) supplies the higher amplitude coefficients of a product of rotated minors for the exponential sampling argument.

The lemma [`shared_fits`](Determinants/CauchyBinet/GaussianMinorFamilyDimensions.lean) transfers a common dimension bound to every summand and sample row.

The identities [`left_profile`](Determinants/CauchyBinet/GaussianMinorFamilyProfiles.lean) and `right_profile` separate the two sets of leading minors according to the sample indices.

The theorem [`uniform_rotation`](Determinants/CauchyBinet/GaussianUniformMinorAmplitudes.lean) gives one degree budget and rotation weight for a whole family of minor products, with computed amplitudes.

The theorem [`rectangle_exponent`](Matrices/GaussianRectangularExponent.lean) bounds the exponent width of a rectangular sum using the two side lengths.

The identity [`trace_of_rectangle`](Matrices/GaussianRectangularTrace.lean) computes a rectangular trace by a single sum of products.

The formula [`twist_at`](Matrices/GaussianPositiveMatrixRotation.lean) multiplies each matrix entry by a positive power indexed by its row and column.

The theorem [`trace_exponent`](Matrices/GaussianRotatedTraceExponent.lean) computes a polynomial with zero constant term whose value is the trace of the rotated product.

The theorem [`pairing_exponent`](Matrices/GaussianQuadraticPairingExponent.lean) identifies that polynomial with a Frobenius pairing after a right multiplication.

The result [`energy_scale_of`](Gram/Frobenius/GaussianEnergyScaling.lean) transfers entrywise scaling of squared magnitudes to rectangular matrix energy, including empty matrices.

The identity [`rotate_energy`](Gram/Frobenius/GaussianRotationEnergy.lean) preserves matrix energy when each column is multiplied by a power of a unit scalar.

The estimate [`pairing_square`](Gram/Frobenius/GaussianScaledPairingCaps.lean) bounds the squared magnitude of the Frobenius pairing by the product of energies without division.

The lemma [`contracted_radius`](Gram/Frobenius/GaussianPairingRadius.lean) controls a pairing by a rational contraction factor and the arithmetic mean of two energy bounds.

The identity [`factor_twist`](Matrices/GaussianRotationThroughProduct.lean) separates a rotated matrix product into column rotations before and after the original map.

The theorem [`twist_contraction`](Matrices/GaussianRotationContraction.lean) transfers an energy estimate on the rotated input to the full product.

The theorem [`quadratic_radius`](Matrices/GaussianQuadraticExponentialRadius.lean) bounds the computed quadratic argument and every exponential partial sum at a common rational radius.

The identity [`term_rotation`](Matrices/GaussianMinorExponentialTerm.lean) factors a common power from the product of rotated determinants and a truncated quadratic exponential.

The theorem [`sum_rotation`](Matrices/GaussianMinorExponentialSum.lean) extracts the same power from the entire sum, including at zero.

The theorem [`rotated_sample`](Matrices/GaussianMinorExponentialSample.lean) computes a grid entry by conjugating the original sum and multiplying by the common power.

The theorem [`reflect_comparison`](Matrices/GaussianRotatedComparison.lean) transfers a comparison with a paired sample through conjugation and a unit multiplier.

The theorem [`rotated_cover`](Matrices/GaussianRotatedSampleCover.lean) turns a cover of the original sums into a cover of the exponential samples at the same accuracy.

The formula [`rotated_kernel`](Matrices/GaussianRotatedKernel.lean) expresses the aggregate on the original determinant sums using a single circle character in the weights.

The theorem [`average_tracking`](Matrices/GaussianRotatedAverage.lean) bounds the difference between a scaled reference and the weighted sum of rotated determinants with truncated exponentials.

The theorem [`column_test`](Matrices/GaussianRotatedPeriodTest.lean) reduces a kernel estimate to a comparison on the original rotated sums and one aggregate period.

The result [`small_of_rotations`](Matrices/GaussianRotatedColumnChecks.lean) allows the grid, truncation, dimensions and weight bounds to vary across columns.

The theorem [`coefficients_full_of_rotations`](Matrices/GaussianRotatedRank.lean) obtains column rank from rotated determinant comparisons and a separate recovery estimate.

The theorem [`recover`](Matrices/GaussianLinearRecovery.lean) bounds each original input coordinate linearly in the observed radius using a bounded left inverse.

Theorem [`regular`](Matrices/GaussianNamedMatrixAction.lean) constructs the regular vector obtained by applying a rectangular matrix of Gaussian names.

Theorem [`recover`](Matrices/GaussianNamedRowRecovery.lean) recovers a single input coordinate of a named matrix action using one row of a left inverse.

A named left inverse recovers every input coordinate by [`roundtrip`](Matrices/GaussianNamedLeftInverse.lean), even when the matrix is rectangular.

The theorem [`backwards`](Matrices/GaussianNamedInverseBox.lean) pulls a box bound through a named matrix using a uniform majorant for the radii of the inverse rows.

The theorem [`at_phase`](Matrices/GaussianNamedMatrixFamily.lean) supplies one matrix, its left inverse and a uniform row bound from a phase-indexed family.

The theorem [`regular`](Matrices/GaussianNamedAxisAction.lean) constructs the vector of regular Gaussian names obtained by applying phase matrices along one array axis.

The theorem [`transport`](Matrices/GaussianNamedAxisBox.lean) propagates an escape estimate on a flat array through the phase matrices by recovering each input line.

The theorem [`transport`](Matrices/GaussianNamedAxisOperator.lean) keeps the flat dimension fixed and allows a different array shape for each successive square matrix action.

The theorem [`apply_vector`](Matrices/GaussianNamedTwoSidedAction.lean) combines scaling and left and right matrix multiplication separately at every phase.

The theorem [`of_apart`](Matrices/GaussianNamedScalarMatrix.lean) constructs the scalar action and every inverse row from one nonzero complex name and its reciprocal.

The theorem [`left_at`](Matrices/GaussianNamedTwoSidedEntries.lean) identifies the column action at a flat address and verifies that it uses the same phase as the scaling and row operations.

The theorem [`ready_dual`](Matrices/GaussianNamedAxisDual.lean) turns an inverse pair into a transposed inverse pair, swapping the two phase tables.

The theorem [`sample`](Matrices/GaussianNamedVectorScale.lean) evaluates each scaled coordinate as one product at a specified precision.

The theorem [`transport`](Matrices/GaussianNamedScaleEscape.lean) carries the escape estimate through a common nonzero scalar with no dependence on the length of the vector in the extra bound.

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
