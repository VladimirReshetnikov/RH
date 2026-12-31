# `Analysis/Polynomials`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **1,016 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Constructive polynomial algebra and complex root finding (including the Fundamental Theorem of Algebra in iPRA): coefficients, companion matrices, determinants, division, elimination, evaluation, Horner, interpolation, products, root finding, special polynomials, Taylor estimates, translation, and valuations.

## Cyclotomic polynomials

The [coefficient table](SpecialPolynomials/Cyclotomic/CyclotomicProgramTable.lean)
uses [binomial rows](SpecialPolynomials/Cyclotomic/CyclotomicProgramBinomialRows.lean),
[products at proper divisors](SpecialPolynomials/Cyclotomic/CyclotomicProgramDivisorProduct.lean)
and a [quotient step on integer lists](SpecialPolynomials/Cyclotomic/CyclotomicProgramMonicLists.lean).
For `N ≥ 1` the [computed degree](SpecialPolynomials/Cyclotomic/CyclotomicExactDegree.lean)
is `φ(N)` independently of exact division.

[Horner division](SpecialPolynomials/Cyclotomic/CyclotomicRowsHornerQuotient.lean)
and [quotient uniqueness](SpecialPolynomials/Cyclotomic/CyclotomicProgramQuotientUniqueness.lean)
identify the [cofactor](SpecialPolynomials/Cyclotomic/CyclotomicProgramCofactor.lean).
For a monic divisor `F` of `X^N − 1`, use the
[derivative and cofactor rows](SpecialPolynomials/Cyclotomic/CyclotomicRowsEulerRows.lean)
and [product decomposition](SpecialPolynomials/Cyclotomic/CyclotomicRowsProductDecomposition.lean)
to obtain the [constant residue](SpecialPolynomials/Cyclotomic/CyclotomicRowsConstantBridge.lean).
Integral inputs give [integral remainders](SpecialPolynomials/Cyclotomic/CyclotomicRowsRemainderInteger.lean)
and [integral multiplication matrices](SpecialPolynomials/Cyclotomic/CyclotomicRowsIntegerCompanion.lean).
These modules retain their original `LeanProofs.IPRA.AnalyticNumberTheory.GRH` namespaces.

[Powers of the sampled generator](SpecialPolynomials/Cyclotomic/Powers.lean)
approximate the phases at the corresponding multiples of the label.
The same precision works through any prescribed exponent. For a
polynomial with N + 1 coefficients bounded by A, the resulting
[Horner evaluation error](SpecialPolynomials/Cyclotomic/Evaluation.lean)
is at most `(N + 1) A / 2^t`. When reducing a product modulo a monic
polynomial, [bound the reduction error](SpecialPolynomials/Cyclotomic/Multiplication.lean)
by the residual times a bound on the quotient. For a fixed conductor,
a [single cofactor bound](SpecialPolynomials/Cyclotomic/CofactorCap.lean)
works for all smaller indices and all sampled labels. The cofactor
estimate uses the [factorization](SpecialPolynomials/Cyclotomic/TerminalVacuumCyclotomicFactor.lean)
at the computed cyclotomic rows.

The [sampled Vandermonde inverse](SpecialPolynomials/Cyclotomic/TerminalVacuumCyclotomicPrimitiveInverse.lean)
has a uniform entry bound once the primitive nodes are separated.
It controls the change of basis in the [multiplication trace](SpecialPolynomials/Cyclotomic/TerminalVacuumCyclotomicMultiplicationTrace.lean).
The [companion orbit](SpecialPolynomials/Cyclotomic/TerminalVacuumCyclotomicOrbit.lean)
then gives [power-basis coordinates](SpecialPolynomials/Cyclotomic/TerminalVacuumCyclotomicOriginalCoordinate.lean).
These modules keep their earlier Lean namespaces and can also be
imported from their former locations under `GRH/Completion`.

[Exact division](SpecialPolynomials/Cyclotomic/Exactness.lean) follows by
showing that the stored remainder vanishes coefficient by coefficient.
At a sampled primitive root the [residual bound](SpecialPolynomials/Cyclotomic/NativeResidual.lean)
then controls the value of the computed monic polynomial.
The [product estimate](SpecialPolynomials/Cyclotomic/NativeProduct.lean)
compares multiplication of two observations with observation of their
product reduced modulo that polynomial. The [computed precision](SpecialPolynomials/Cyclotomic/ComputedProduct.lean)
depends on the two operands and the requested error.

[Compute a cyclotomic observation by a sample sum](SpecialPolynomials/Cyclotomic/SampledPowerColumn.lean).
Use `observation_sum` after reversing
the coefficients and
`observation_standard` to recover
a single observed power.

[Evaluate one scaled block of observed powers](SpecialPolynomials/Cyclotomic/BlockPowerObservation.lean).
Use `block_observation` for a column
included in the block and
`product_observation` for a basis
product represented by that column.

[Bound the error in a product of cyclotomic observations](SpecialPolynomials/Cyclotomic/ObservedPowerProduct.lean).
Use `unit_product` for a coprime
residue or `observation_product`
for a primitive label. Theorem
`basis_product` specializes the
estimate to two power samples.

[Choose a common precision for cyclotomic products](SpecialPolynomials/Cyclotomic/CyclotomicProductClock.lean).
Use `product_clock` to recover both
required bounds for any given pair
from `productClock`.

[Bound powers of an approximate radical](SpecialPolynomials/Cyclotomic/ObservedRadical.lean).
Use `root_residual` at degree N and
`root_power` for a uniform radius
at every lower degree.

[Use a common error bound for products of radical samples](SpecialPolynomials/Cyclotomic/ObservedRadicalProduct.lean).
Theorems `reduced_product` and
`wrapped_product` cover sums below
N and sums requiring one reduction.
Both give the bound `errorCap`/Q.

[Read both exponents from a single index](SpecialPolynomials/Cyclotomic/ObservedRadicalProgram.lean).
Use `program_block` to evaluate a
specific entry and `program_scaled`
to identify the common factor for
an entire block.

[Bound every entry of the radical program](SpecialPolynomials/Cyclotomic/ObservedRadicalBounds.lean)
using `program_bounded`.
Theorem `program_lower` recovers the
compact power samples in block zero.

[Derive the product estimate from a table entry](SpecialPolynomials/Cyclotomic/ObservedRadicalTable.lean).
Use `program_readout` to evaluate the
specified block and `program_product`
to compare it with the product of
the two program values.

[Construct a radical multiplication table](SpecialPolynomials/Cyclotomic/CyclotomicRadicalMultiplication.lean).
Use `basis_multiplication` to read
its output columns and
`multiplication_entry` to verify
both cases of the block rule.

[Keep coefficients integral when inserting a power block](SpecialPolynomials/Cyclotomic/CyclotomicRadicalColumns.lean).
Use `integer_basis` for standard power
columns and `integer_intoBlock` to
transfer the coefficient test to the
full column.

[Certify integral output columns in both degree ranges](SpecialPolynomials/Cyclotomic/CyclotomicRadicalOutput.lean).
Use `integer_product` for each
cyclotomic reduction and
`integer_output` for the resulting
radical product column.

[Obtain integral multiplication matrices for both orders](SpecialPolynomials/Cyclotomic/CyclotomicRadicalIntegral.lean).
Use `integer_multiplication` for an
integral radicand and
`integer_cyclotomic` for the base
table with a single block.

[Check the first standard column as a right unit](SpecialPolynomials/Cyclotomic/CyclotomicRadicalUnit.lean).
Use `table_right_unit` for an
individual product,
`basis_right_unit` on the computed
table and `right_unit` for the
whole family.

[Compute the coefficient column for each carry](SpecialPolynomials/Cyclotomic/CyclotomicRadicalFactors.lean).
Use `factor_reduced` for carry zero
and `factor_wrapped` for carry one.
Theorem `op_commute` allows the
operators to exchange places.

[Read multiplication by a basis monomial as a block shift](SpecialPolynomials/Cyclotomic/CyclotomicRadicalShift.lean)
with `basis_shift`. The coefficient
operator uses the base exponent
and the carry operator uses the
radicand.

[Verify the commutative rational algebra laws](SpecialPolynomials/Cyclotomic/CyclotomicRadicalAlgebra.lean).
Use `multiplication_comm` with the
right unit to obtain `algebra`.
The specialization `cyclotomic_algebra`
applies to the base table.

[Identify the basis operators in the cyclotomic table](SpecialPolynomials/Cyclotomic/CyclotomicBaseOperator.lean).
Use `RationalFirstBlock.single_block`
for the inclusion and `base_operator`
for multiplication by X^i.

[Read basis products from the reduction table](SpecialPolynomials/Cyclotomic/CyclotomicBasisReduction.lean).
Use `op_basis_reduction` for i+j < P
or `op_basis_low` for a standard
column when i+j < φ(P).

[Use the power basis of the single block table](SpecialPolynomials/Cyclotomic/CyclotomicBasePowers.lean).
The theorem `base_power` applies
to `baseTable` for every positive P.

[Identify the last column of the generator matrix](SpecialPolynomials/Cyclotomic/CyclotomicBaseLastColumn.lean).
Use `lastPower_at` at each row
below φ(P) when φ(P) > 1.

[Test the field laws for the cyclotomic power basis](SpecialPolynomials/Cyclotomic/CyclotomicBaseField.lean).
Apply `base_field_one` in dimension
one or `base_field_of_lastPower`
with the Krylov data and the
last column relation.

[Use a split prime to test the cyclotomic table](SpecialPolynomials/Cyclotomic/CyclotomicBaseComparison.lean).
Apply `base_field_of_split` for
φ(P) > 1 with a field of that
dimension and normalized split
rows satisfying the height and
agreement tests.

[Test the last cyclotomic power at a primitive root](SpecialPolynomials/Cyclotomic/CyclotomicBaseWrap.lean).
Use `lastPower_read` for integer
readings and apply
`lastPower_modAt_of_reproduces`
to the Ramanujan relation.

[Apply the field test with a split trace order](SpecialPolynomials/Cyclotomic/CyclotomicBaseTrace.lean).
Use `base_field_of_trace` with
a prime above the relation height
and the final power readings.

[Obtain the final power readings on unit labels](SpecialPolynomials/Cyclotomic/CyclotomicRootReadings.lean).
Use `lastPower_modAt` for a single
root of order P and
`lastPower_readings` for the
whole split table.

[Use a uniform family of split trace fields](SpecialPolynomials/Cyclotomic/CyclotomicFieldFamily.lean).
Apply `base_field_of_family` to
select the prime or use
`base_field_at_prime` with data
at a suitable prime already given.

[Obtain a field at a factored conductor](SpecialPolynomials/Cyclotomic/CyclotomicConductorField.lean).
Use `Chain.base_field` for a
descending chain of prime factors
or `Conductor.base_field` for
the conductor data.

[Recover the period and normalized rows](SpecialPolynomials/Cyclotomic/CyclotomicBasePeriod.lean).
Use `base_period_of_family` for
the identity at exponent P and
`base_rows_of_transport` at any
splitting prime.

[Test a return of the cyclotomic generator](SpecialPolynomials/Cyclotomic/CyclotomicBaseOrder.lean).
Use `base_order_of_family` to
reduce the identity at exponent
j to divisibility of j by P.

[Obtain an action of order N for N dividing P](SpecialPolynomials/Cyclotomic/CyclotomicPrimitiveAction.lean).
Use `primitive_order` for the exact
order, `primitive_period` at N and
`primitive_nonfixed` for exponents
strictly between zero and N.

[Obtain the integral action at a conductor](SpecialPolynomials/Cyclotomic/CyclotomicConductorAction.lean).
Use `primitive_cycle` with
`base_order_all` for a uniform
split field family, or apply
`Conductor.primitive_cycle`
at a generated model point.

The [matrix of companion powers](SpecialPolynomials/Cyclotomic/PowerReduction.lean)
starts with the identity. For `q ≥ 2` its column `φ(q)` reads the
negated cyclotomic tail, reversing the stored order of the coefficients.
The [integral row lemmas](SpecialPolynomials/Cyclotomic/CyclotomicRowsIntegerCompanion.lean)
include `change_count` to transport integer rows across equal lengths.
[Integer coefficients and the recurrence](SpecialPolynomials/Cyclotomic/PowerReductionInteger.lean)
give [integral powers](SpecialPolynomials/Cyclotomic/PowerReductionIntegral.lean)
for every exponent and positive conductor.

[Evaluate a reduced power](SpecialPolynomials/Cyclotomic/ReductionEstimate.lean)
at a sampled primitive root. After shifting the exponent, the
[estimate at each node](SpecialPolynomials/Cyclotomic/ReductionNodes.lean)
also bounds the sum of all `φ(q)` errors. These evaluation and division
proofs still import the sampling and interpolation results in
[`GRH/Completion`](../../AnalyticNumberTheory/GRH/Completion/README.md).

[Convert descending coefficients to ascending powers](CompanionMatrices/RationalPowerColumn.lean)
using `ascending`. The substitution
rule is `subst_ascending`. Use
`ascending_at` for entries and
`ascending_standard` for the
corresponding basis vectors.

[Read a column of multiplication by G](CompanionMatrices/RationalPowerColumnProduct.lean)
by applying G X^k to one.
Use `product_standard_at` for the
entry and `product_unit` for the
constant power.

[Act on ascending coefficient columns](CompanionMatrices/RationalPowerColumnAction.lean).
Use `operator_mul` to compute a
product remainder and
`operator_commute` to exchange
two multiplication operators.

[Expand a monic multiplication entry](CompanionMatrices/RationalMonicActionDot.lean)
as a dot product with the coefficients in stored order. For degree
`m = φ(D)`, [look up the shifted powers](SpecialPolynomials/Cyclotomic/ActionOrbit.lean)
in the reduction table. A single exponent bound suffices for one entry.
The uniform bound `2m ≤ D` covers every entry.

[Read integral coefficients modulo a natural number](CompanionMatrices/RationalMonicActionResidue.lean)
using `rowResidue` for stored weights and `rowCoefficient` for the
first multiplication column. Use `weight_reversed` at complementary
indices to switch between them.

[Evaluate a monic product remainder](CompanionMatrices/RationalMonicResidueProduct.lean)
by reading the first column of a product. For cyclotomic quotients,
[read the action columns](SpecialPolynomials/Cyclotomic/ActionResidueColumn.lean)
when `2φ(D) ≤ D` and [derive multiplicativity](SpecialPolynomials/Cyclotomic/CyclotomicPowerAction.lean)
from the evaluation of each reduction column. Both inputs must have
integral rows for this specialization.

[Convolve integral rows and reduce their product](Products/RationalIntegerConvolution.lean)
modulo an integral monic polynomial. [Affine combinations](Representation/RationalAffineRows.lean)
assemble the constant and basis rows of a
[quadratic product](SpecialPolynomials/Cyclotomic/QuadraticProductRows.lean)
in a cyclotomic quotient.

[Read affine coefficients modulo `q`](CompanionMatrices/RationalAffineResidue.lean)
in ascending degree order. For `G − dH` use the scalar representative
`(q−1)d` at every coefficient.

[Evaluate affine combinations](CompanionMatrices/RationalAffineValue.lean)
using the residue of the scalar. The [two quadratic coefficients](SpecialPolynomials/Cyclotomic/QuadraticProductValue.lean)
then evaluate as `gk − dhl` and `gl + hk` from the cyclotomic power readings.

[Evaluate a pair of integral rows](SpecialPolynomials/Cyclotomic/QuadraticEvaluation.lean)
by `E(G) + B E(H)`. For `B² = −δ e₀`, `quadratic_value_mul` preserves
the stored product given the reduction column evaluations and
`2φ(D) ≤ D`.

[Evaluate at the two prescribed roots](SpecialPolynomials/Cyclotomic/StandardOppositeValue.lean)
in degree `ord_D(−p)`. For integral pairs, `opposite_value_mul_of_powers`
uses the supplied column readings, the dyadic divisor and rootlessness
of `X² + δ` modulo `p`.

[Read one block of the lifted matrix](SpecialPolynomials/Cyclotomic/StandardOppositeMatrixValue.lean)
on a pair of packed rows. The block gives evaluation at its cycle
leader for any representative cost. Use `opposite_block_mul_of_powers`
to multiply in that block once the leader's power readings are known.

[Evaluate affine combinations of integral pairs](SpecialPolynomials/Cyclotomic/QuadraticAffineValue.lean)
at any two points. For a [selected matrix block](SpecialPolynomials/Cyclotomic/StandardOppositeAffine.lean)
the scalar acts through its residue modulo `p^k`. Addition and
affine combinations do not require either root equation.

[Evaluate constant rows](CompanionMatrices/RationalConstantValue.lean)
by reading the last stored slot at exponent zero.

Pair a [constant with a zero basis row](SpecialPolynomials/Cyclotomic/QuadraticConstantValue.lean).
Each [selected block](SpecialPolynomials/Cyclotomic/StandardOppositeConstant.lean)
returns the least residue modulo `p^k`, including zero and one.

At a common modulus, [map row and quadratic evaluations](SpecialPolynomials/Cyclotomic/QuadraticValueMap.lean)
by applying the coefficient homomorphism to the evaluation points.

[Build integral constants and affine rows](CompanionMatrices/RationalIntegerRows.lean).
An [integral residue reading](CompanionMatrices/RationalAffineClosure.lean)
suffices for affine closure even when the multiplier code is unreduced.

[Project a scalar column](Representation/RationalComponentRows.lean)
from a rational table. Integrality passes to each column in range.

[Evaluate at the conjugate point](SpecialPolynomials/Cyclotomic/StandardConjugateValue.lean)
using the inverse cyclotomic root and the negative quadratic generator.

[Prove regularity by recovering a full column rank table](Products/RationalPolynomialSystemRecovery.lean)
from a polynomial coefficient system. The recovered table may
use a basis padded with auxiliary unit rows.

[Recover the output of a restricted chain](Products/RationalPolynomialChainRecovery.lean)
to prove coefficient rank. Use the same independent rational
columns in each slot or one matrix of all expanded columns.

[Compare a polynomial value with its conjugate](Representation/GaussianEmbedding/RationalApproximateConjugation.lean).
Allow `1/(2R)` error in the value and use the Horner precision
for `2R` on a ball of radius `1+H` around zero to obtain the
`1/R` estimate at an approximate conjugate of the argument.

[Apply a rational row to polynomial values and residue coordinates](Products/RationalPolynomialRowAction.lean).
A pointwise identity `U(z) = A V(z)` induces a
[coefficient system identity](Products/RationalPolynomialSystemRowMap.lean)
with left factor `A ⊗ I_(d+1)`. If `A` has full column rank,
regularity passes from `V` to `U` for positive relation degree.

[Read both outer norms of a nonzero product](CompanionMatrices/RationalMonicQuotientProduct.lean)
even when the middle factor has exponent zero. For a monic algebra
of positive degree, [compute product and quotient lists of nonzero norm](CompanionMatrices/RationalMonicQuotientNorm.lean)
from inputs of nonzero norm. The [scalar remainder](Horner/MonicDivision/RationalScalarCompression.lean)
has the required single-column shape at any input width.

[Read a rational coefficient list back as singleton rows](CompanionMatrices/RationalMonicFlatNorm.lean).
For a positive degree and the two row shape conditions, this
preserves the multiplication action and the exact norm code.

[Bound the norm of a monic product](CompanionMatrices/RationalMonicFamilyBounds.lean).
A scalar of magnitude at most `B/A` brings a norm bounded by
`(A/B)^m` down to at most one in degree `m`. A common norm
bound `J` gives `J^N` for a product of `N` factors.

[Pack a rescaled product](CompanionMatrices/RationalMonicScaledFamily.lean).
Individual absolute norm bounds of one survive packing.
With nonzero scales `cᵢ`, the original norm is the packed
norm times `(∏ cᵢ)^m` in degree `m`.

[Choose dyadic scales](CompanionMatrices/RationalMonicDyadicProduct.lean).
Round the positive ratios in the given norm bounds `(Aᵢ/Bᵢ)^m`
upwards. The packed product has absolute norm at most one and
the same scales recover the original norm. The coefficient
list for one also satisfies the unit bound.

[Restore the norm with a fixed factor](CompanionMatrices/RationalMonicRestoredProduct.lean).
Place any power of the identity between a fixed element and a
packed dyadic product. Restoring the scales gives the original
product of norms as a code, even if one of the norms vanishes.

## Sparse Euler derivatives

In a polynomial of degree rf supported on powers of X^r, each
[Euler coefficient](Horner/GaussianSparseEulerDerivative.lean)
has a factor r. For a monic polynomial with integer coefficients, the
[computed quotient](Horner/MonicDivision/SparseEulerRows.lean)
is integral. Given the leading cancellation identity for a row of the
remainder of X F′ modulo F, the [same factor divides its numerator](Horner/MonicDivision/SparseDifferentRows.lean).
These results keep their original `CyclotomicTowerSubstitution` namespace.

## Polynomial operations

[Integer coefficients](Products/RationalIntegerCoefficients.lean) are preserved by convolution and Horner evaluation.
[Integral buffers](Products/RationalIntegralBuffers.lean) reuse the
coefficient test for polynomial powers. [Scalar rows](Horner/MonicDivision/RationalScalarRows.lean)
give the rational representation of the
[determinant remainder](Horner/MonicDivision/RationalDeterminantRemainder.lean)
used to bound evaluation errors at approximate roots. [Read the coefficients after normalization](Horner/MonicDivision/RationalScalarRowReading.lean), including a rational constant written over one.

The [initial cyclic vector](CompanionMatrices/GaussianMonicCyclicBasis.lean)
represents the constant polynomial one in descending coefficient order.
In a monic quotient, [companion steps](CompanionMatrices/RationalIntegralCompanion.lean)
give [integral multiplication matrices](CompanionMatrices/RationalIntegralMultiplicationMatrix.lean). [Solve for a quotient](CompanionMatrices/RationalMonicQuotient.lean) using a full-rank denominator. [Compute a monic quotient by one exactly](CompanionMatrices/RationalMonicUnitQuotient.lean). [Transfer a constant weight to the computed quotient](CompanionMatrices/RationalMonicConstantWeight.lean) and [preserve addresses on a prefix](Products/RationalAddressPrefix.lean). [Track its local weight](CompanionMatrices/RationalWeightedQuotient.lean) using a scaled inverse. [Compare signed valuations](CompanionMatrices/RationalQuotientBudget.lean) to account for the denominator. [Use unreduced scalar lists](CompanionMatrices/RationalQuotientInputs.lean) with the reciprocal of two factors. [Use signed valuations](Products/RationalSignedWeights.lean) for products and ratios. [Read coefficient lists by address](Products/RationalAddressScale.lean) and [bound a whole table by one local multiplier](Products/RationalAddressBounds.lean). [Test a polynomial at one coefficient of minimum valuation](Products/RationalCoefficientValuation.lean).
The [matrix representation](CompanionMatrices/RationalMonicRepresentation.lean)
and [first column](CompanionMatrices/RationalMonicReadback.lean) recover
[products modulo the relation](CompanionMatrices/RationalIntegralRemainder.lean). [Read the valuation after two changes of action](CompanionMatrices/RationalMonicActionNorm.lean). [Compute the norm of a constant index](CompanionMatrices/RationalMonicScalarIndex.lean). [Charge both sides to one graph index](CompanionMatrices/RationalMonicPairedIndex.lean). [Lower-bound the valuation by coefficient divisibility](CompanionMatrices/RationalMonicNormLower.lean). [Detect a nonzero product from its factors](CompanionMatrices/RationalMonicFamilyNonzero.lean) and [cancel a relative degree](CompanionMatrices/RationalMonicRelativeNorm.lean).
[Power actions](CompanionMatrices/RationalMonicPowerAction.lean) agree with matrix powers. [Neutral factors](CompanionMatrices/RationalMonicNeutral.lean) preserve the original action.
[Exchange the orbit sums](CompanionMatrices/GaussianMonicOrbitExchange.lean) for [commuting actions](CompanionMatrices/RationalMonicCommutation.lean), [compare the remainder codes](CompanionMatrices/RationalMonicRemainderCode.lean) via [equal actions](CompanionMatrices/RationalMonicProductIdentity.lean) and [cancel a regular factor](CompanionMatrices/RationalMonicCancellation.lean). [Produce coefficient lists for products and quotients](CompanionMatrices/RationalMonicQuotientAction.lean) before or after substituting the parameters. [Read regularity from a product](CompanionMatrices/RationalMonicQuotientProduct.lean). [Detect torsion by residue powers](CompanionMatrices/RationalMonicTorsion.lean) and [rule out fixed points](CompanionMatrices/RationalMonicNoFixedPoint.lean). [Represent the difference from the identity](CompanionMatrices/RationalMonicDifference.lean), [compute quotient norms](CompanionMatrices/RationalMonicQuotientNorm.lean) and [test cyclic divisibility](CompanionMatrices/RationalMonicCyclicDivisor.lean). [Use an invariant lattice](CompanionMatrices/RationalMonicLattice.lean) for local integrality.
[Replace one characteristic column at a time](CompanionMatrices/GaussianCharacteristicVariation.lean) to obtain the trace recurrence and [differentiate each term](CompanionMatrices/GaussianCharacteristicWordDerivative.lean) for [the derivative formula](CompanionMatrices/GaussianCharacteristicDerivative.lean).
[Replace a column](CompanionMatrices/GaussianCharacteristicReplacement.lean) in the [polynomial table](CompanionMatrices/GaussianCharacteristicVariationBuffer.lean), [read its coefficients](CompanionMatrices/GaussianCharacteristicCoefficients.lean) and [apply the Newton recurrence](CompanionMatrices/GaussianCharacteristicNewton.lean). [Recover the characteristic coefficients](CompanionMatrices/GaussianCharacteristicTraces.lean) and [the determinant from traces of powers](CompanionMatrices/GaussianCharacteristicTraceDeterminant.lean). [Form the single-column replacement recurrence](CompanionMatrices/GaussianCharacteristicColumnRecurrence.lean), deduce [variable-size Gaussian Cayley–Hamilton](CompanionMatrices/GaussianCharacteristicCayleyHamilton.lean) without trace pairing, and verify [integer-cell characteristic coefficients and right-Horner evaluations](CompanionMatrices/GaussianCharacteristicInteger.lean).
[Propagate a signed coefficient bound through every power](CompanionMatrices/RationalWeightedIteration.lean). [Extract the norm valuations from a nonzero product](CompanionMatrices/RationalMonicNormValuation.lean). [Fold monic products](CompanionMatrices/RationalMonicFamilyProduct.lean) and [read their cleared valuations](CompanionMatrices/RationalMonicFamilyPlaces.lean). [Test integrality after the final reduction](CompanionMatrices/RationalMonicFamilyIntegral.lean).
[Iteration](CompanionMatrices/RationalMonicIteration.lean) gives the norm
of a power and [prime integrality](CompanionMatrices/RationalIntegralPowerProduct.lean)
for the action of D · Gᵘ · Z.
[Identify a monic remainder](RootFinding/Reconstruction/MonicReduction/RationalConstantRemainder.lean)
by matching its evaluations and [recover a constant buffer](CompanionMatrices/RationalMonicConstantRows.lean)
from the scalar rows.
[Split a coefficient list](Horner/MonicDivision/RationalScalarSplit.lean) into a nonzero rational scalar and a scaled polynomial at any sufficient width.
[Compress polynomial coefficients](Horner/MonicDivision/RationalScalarCompression.lean) or a [rectangular table](Horner/MonicDivision/RationalCompressedTable.lean) by monic reduction and padding.
[Linearity of the monic remainder](Horner/MonicDivision/RationalMonicResidueLinear.lean) makes compression commute with [constant right changes](Products/RationalCompressedChange.lean) and [response maps](Products/RationalCompressedResponse.lean).
[Compress all coefficient slices](Products/RationalCompressedSlices.lean) with their local bounds and [apply an integral graph basis](Products/RationalWeightedGraph.lean).
[Preserve a weight after a constant change](Products/RationalCompressedWeights.lean) through compression and [combine a direct estimate with a measured one](Products/RationalGraphSums.lean).
[Pad an arbitrary polynomial matrix](Products/RationalPolynomialPadding.lean) without changing any evaluation.
[Lift a transposed rectangular matrix](Products/RationalConstantTranspose.lean) to constants with the same evaluation and local weight.
[Monic remainder arithmetic](Horner/MonicDivision/RationalMonicResidueRing.lean) respects [determinants](Horner/MonicDivision/RationalMonicResidueDeterminant.lean), [rectangular products](Horner/MonicDivision/RationalMonicResidueTable.lean) and [padding](Horner/MonicDivision/RationalMonicResiduePadding.lean). A [polynomial quotient](Horner/MonicDivision/RationalMonicResidueQuotient.lean) certifies entrywise congruence.
[Weighted monic reduction](Products/RationalWeightedReduction.lean) also gives [ordinary integrality](Products/RationalIntegralReduction.lean) and [bounds on compressed tables](Products/RationalWeightedCompression.lean).
[Evaluate a polynomial diagonal determinant](Determinants/RationalEmbedding/RationalPolynomialDiagonal.lean) with a constant prefix.
[The determinant of a constant matrix](CompanionMatrices/RationalMonicScalarAction.lean)
acts by scalar multiplication after monic reduction. A [constant change of columns](Determinants/RationalEmbedding/RationalGraphEvaluation.lean)
commutes with evaluation.
[Polynomial dot products](Products/RationalPolynomialDot.lean) give the entries of
[rectangular products](Products/RationalPolynomialMatrix.lean). [Evaluate both factors](Products/RationalProductEvaluation.lean) before multiplying to get the same entries.
[Recover a coefficient identity](Determinants/RationalEmbedding/RationalGraphResponse.lean) from evaluations and [transport it through a polynomial matrix](Products/RationalProductResponse.lean) in either orientation.
[Append arbitrary auxiliary columns](Products/RationalSelectionTable.lean) without changing the prescribed selection.
[Bound the auxiliary part](Products/RationalSelectionWeights.lean) independently of the selection.
[Control a diagonal change](Products/RationalDiagonalColumns.lean) on a suffix and [multiply a weighted map](Products/RationalFrameWeights.lean) in basis coordinates.
[Split a prescribed weight](Products/RationalFrameQuotient.lean) using the quotient by a nonzero frame weight.
[Weaken a coefficient bound](Products/RationalWeightComparison.lean) by a ratio integral at the prime.
[Test two ranges of columns](Products/RationalWeightedShort.lean) and bound their [crossed Gram matrix](Products/RationalWeightedGram.lean) and [determinant](Determinants/RationalEmbedding/RationalWeightedDeterminant.lean).
[Form the polynomial Gram matrix](Products/RationalPolynomialGram.lean), [propagate local integrality](Products/RationalIntegralGram.lean) and [bound its denominators](Products/RationalGramDenominators.lean). [The determinant calculation](Determinants/RationalEmbedding/RationalIntegralDeterminant.lean) gives [the monic Gram tests](CompanionMatrices/RationalMonicGram.lean) and [the prime estimates](CompanionMatrices/RationalMonicGramPrime.lean).
[Weight a multiplication matrix](CompanionMatrices/RationalWeightedMultiplicationMatrix.lean) to [estimate the valuation for a crossed Gram determinant](CompanionMatrices/RationalWeightedGramPrice.lean).

[Construct a polynomial kernel from a rank deficit](CompanionMatrices/RationalMonicKernel.lean) and [derive full rank from the domain property](CompanionMatrices/RationalMonicDomain.lean).

[Detect units](CompanionMatrices/RationalMonicUnit.lean) and [certify the computed inverse](CompanionMatrices/RationalMonicInverseCheck.lean). [Euler rows](CompanionMatrices/RationalMonicEulerRows.lean) and [their quotients](CompanionMatrices/RationalMonicEulerQuotient.lean) yield [a constant certificate](CompanionMatrices/RationalMonicEulerConstant.lean). [Propagate nonvanishing through products and powers](CompanionMatrices/RationalMonicNonzero.lean).

[Extend a matrix by a scalar diagonal](Products/RationalPolynomialBasis.lean), [change a prefix of columns](Products/RationalMixedColumns.lean) and [bound the resulting coefficients](Products/RationalWeightedMixedColumns.lean).
[Evaluate a mixed product on either side](Products/RationalMixedEvaluation.lean) from the given row or column alone.
[Bound a correction](Products/RationalPolynomialCorrection.lean) separately and [limit its cost to the changed columns](Products/RationalDiagonalCorrection.lean) before an integral right change.
[Change constant polynomial columns](Products/RationalConstantChange.lean) using an integral bound on the corresponding rational product.
[Bound a constant table after the graph change](Products/RationalConstantReadout.lean) using recovery from a square frame.
[Encode constant polynomials in a row-major segment](Products/RationalConstantSegment.lean) of a larger list.
[Read local weights from any prefix](Products/RationalStoredWeight.lean) of a stored matrix.
[Identify polynomial dot products](Products/RationalPolynomialDotRows.lean) in either order and [commute a right change](Products/RationalChangedDot.lean) past a polynomial row or [a rational filling](Products/RationalChangedFilling.lean).
[Local coefficient weights](Products/RationalWeightedLocal.lean) multiply under
[convolution](Products/RationalWeightedConvolution.lean) and pass through
[the companion action](CompanionMatrices/RationalWeightedCompanion.lean).
[Constant padding](Products/RationalIntegralConstant.lean) preserves the weight.
Columns scaled by a polynomial retain integral coefficients for
[integral inputs](Products/RationalIntegralColumns.lean) or
[weights that cancel](Products/RationalWeightedColumns.lean).
[Distribute the multiplier](Products/RationalSplitColumns.lean) over complementary column weights.
[Multiply weighted columns](Products/RationalWeightedDot.lean) in both orientations.
[Normalize and pad coefficient lists](Products/RationalWeightedNormalization.lean) without increasing their local weights.
[Right diagonal changes](Products/RationalDiagonalTail.lean) preserve local weights on untouched columns.
[Split the weight on a selected interval](Products/RationalDiagonalPrefix.lean) between the original matrix and a diagonal change. [Preserve that factor through rectangular changes](Products/RationalDiagonalGraph.lean) and [monic compression](Products/RationalDiagonalCompression.lean). [Compute the product of two prefix determinants](Determinants/RationalEmbedding/RationalDiagonalVolume.lean). [Cancel a common scale and evaluate the two valuations](Determinants/RationalEmbedding/RationalDiagonalPrice.lean) using [prescribed signed weights](Products/RationalPrescribedWeight.lean).
[Prove the quotient domain law in degree one](CompanionMatrices/RationalMonicLinearDomain.lean) and [read constant polynomials on the real axis](Representation/GaussianEmbedding/RationalConstantReadback.lean).
[Detect nonzero remainders by evaluation](CompanionMatrices/RationalMonicEvaluation.lean) and [derive the domain law from separation](CompanionMatrices/RationalMonicSeparation.lean). [Evaluating at i](Representation/GaussianEmbedding/RationalCartesianPolynomial.lean) gives the [quadratic domain](CompanionMatrices/RationalMonicQuadraticDomain.lean) and [conjugation estimate](CompanionMatrices/RationalGaussianQuadratic.lean). [Identify labels by separation](RootFinding/Deflation/GaussianSeparatedLabels.lean). [Track Horner evaluation errors](Horner/Perturbation/GaussianRationalHornerAccuracy.lean) and [commute evaluation with conjugation](Representation/GaussianEmbedding/RationalPolynomialConjugation.lean).
[Bound stacked coefficient addresses](Products/RationalAddressRanges.lean) and [transport them across dictionaries](Products/RationalAddressMap.lean). [Bound lookups by an identity dictionary](Products/RationalIdentityLookup.lean). [Preserve initial addresses in an extended list](Products/RationalIdentityAddress.lean). [Preserve every decoded coefficient](Products/RationalAddressDecoder.lean). [Preserve the decoder prefix](Products/RationalDecoderPrefix.lean). [Compose address tables with a dictionary](Products/RationalAddressComposition.lean). [Evaluate binary content](Products/RationalUnitContent.lean) and [compare the prescribed products](Determinants/RationalEmbedding/RationalDiagonalComparison.lean). [Bound the reader product from below](Determinants/RationalEmbedding/RationalReaderProduct.lean).
[Bound every entry of a nonempty polynomial list](Products/RationalWeightedList.lean), including indices beyond the end.

The [power basis test](CompanionMatrices/RationalMonicBasisTest.lean)
bounds signed valuations of a monic norm. An [index bound](CompanionMatrices/RationalMonicIndexBound.lean)
allows a fixed loss in the power basis by testing a higher power and
using [integer rounding](../../Foundations/SignedRounding.lean).

[Evaluate a monic power difference](Horner/GaussianRationalPowerDifferencePolynomial.lean).
For X^(k+1) − y, `evaluation` gives
the exact Horner result and
`coefficient_bounds` controls the
coefficients.

[Compute a canonical approximate Nth root](RootFinding/Descent/Monic/GaussianApproximateNthRoot.lean).
For positive N and Q,
`radical_distance` bounds the error
in the Nth power by 1/Q.
The radius bound `radical_bounded`
also covers zero input radius.

The [binomial weights](Translation/ChartWeights.lean) for the substitution
`z = (4 + v)/8` give [monomial coefficients](Translation/ChartRecentringBinomial.lean)
and [translated exponential coefficients](Translation/KernelNodesTerm.lean).
[Root sum estimates](RootFinding/Reconstruction/RootProducts/GaussianRootSumBounds.lean)
bound the change in a sum of reciprocals when the argument moves away from the roots.

The [translation formula](Translation/ChartRecentringExpansion.lean) gives
the [head](Translation/ChartRecentringHead.lean) and
[tail](Translation/ChartRecentringTail.lean) of a finite Laplace polynomial in the new
coordinate. Each coefficient also has a [sum over nodes](Translation/KernelNodesIdentity.lean).

An [affine substitution](Translation/GaussianAffinePolynomial.lean) sends
`P(z)` to `P(c + m·z)`. The [disk bounds](Evaluation/GaussianPolynomialDisk.lean)
give [overlap estimates](Translation/ChartOverlap.lean) at a half step and
[transport bounds between affine charts](Translation/ChartDictionaryAffine.lean).

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Annihilators/` | 4 | Polynomial annihilator constructions. |
| `Coefficients/` | 22 | Finite norms, named coefficients, and coefficient operations/recursions. |
| `CompanionMatrices/` | 173 | [Test the quotient domain in an arithmetic model](CompanionMatrices/RationalMonicModel.lean). [Clear a cyclic divisor with one small shift](CompanionMatrices/RationalMonicShiftDivisor.lean). [Estimate small powers of a prime power root in a monic quotient](CompanionMatrices/RationalMonicPrimePowerShifts.lean). Companion matrix constructions and bounds. |
| `Determinants/` | 29 | Coefficient selection, error bounds, rational embeddings, and multilinearity. |
| `Division/` | 5 | Polynomial division with remainder. |
| `Elimination/` | 46 | Bivariate Gaussian/rational elimination, Vandermonde, and superelliptic elimination. |
| `Evaluation/` | 67 | [Reorder weighted means](Evaluation/Circle/GaussianWeightedKernel.lean) and [bound coefficients from a circle estimate](Evaluation/Circle/GaussianCauchyCoefficientBound.lean). [Compute the radius of a rectangular rational polynomial matrix](Evaluation/RationalPolynomialTableRadius.lean). [Bound a polynomial table uniformly on a disk](Evaluation/GaussianPolynomialTableBounds.lean). Named polynomial evaluations, majorants, Lipschitz bounds and [search for a nonzero coefficient](Evaluation/RationalCoefficientSearch.lean) from [a nonzero evaluation](Evaluation/RationalCoefficientEvaluation.lean). |
| `FiniteDifferences/` | 12 | Forward differences of polynomials on grids. |
| `GridSums/` | 5 | Polynomial sums over finite grids. |
| `Horner/` | 88 | [Translate every ordered matrix variable](Horner/MultivariateMatrices/Translation/Evaluation.lean). [Translate one matrix variable by the identity](Horner/MultivariateMatrices/Translation/Coordinate.lean). [Evaluate a character sum at matrix increments](Horner/MultivariateMatrices/Increment.lean). [Recover coordinates from products of commuting matrices](Horner/MultivariateMatrices/CharacterExtraction.lean). [Commute substitutions through matrix evaluation](Horner/MultivariateMatrices/Commutation.lean). [Reduce a polynomial substitution and preserve constants](Horner/MonicDivision/RationalReducedComposition.lean). [Transport multivariate matrix evaluation by equal entries](Horner/MultivariateMatrices/Congruence.lean). [Isolate one variable in a sparse matrix polynomial](Horner/MultivariateMatrices/Slices.lean). [Collect sparse matrix monomials](Horner/SparseMatrices/Evaluation.lean). [Transfer matrix evaluations at a prescribed point](Horner/MatrixTables/PointTransfer.lean). [Preserve commutation through matrix evaluation](Horner/MatrixTables/Commutation.lean). [Control a matrix evaluation by the lattice gauge](Horner/MatrixTables/Lattice.lean). [Evaluate a synthetic quotient at a second commuting matrix](Horner/MatrixTables/TwoPoints.lean). [Compute successive quotients and divided differences for commuting matrix nodes](Horner/MatrixTables/Slices.lean). [Read rational remainder coordinates](Horner/MonicDivision/RationalResidueCoordinates.lean) and [update one input coefficient](Horner/MonicDivision/RationalResidueUpdate.lean). [Evaluate polynomial matrices congruent to the identity](Horner/MonicDivision/GaussianIdentityRemainder.lean). Monic division, perturbation, and Lipschitz bounds via Horner evaluation. |
| `Interpolation/` | 6 | Lagrange cardinal polynomials and [interpolation at roots of unity](Interpolation/RootsOfUnitySampling.lean). |
| `Products/` | 124 | [Apply a rational matrix to addressed polynomials](Products/RationalAddressFilling.lean) with [separate local weights](Products/RationalWeightedChange.lean). [Solve for polynomial duals by rational elimination](Products/RationalPolynomialDualSolver.lean). [Form the rational coefficient system](Products/RationalPolynomialSystem.lean) and [assemble weighted monomials](Products/RationalPolynomialAssembly.lean). [Bound a rectangular polynomial dual at approximate roots](Products/RationalPolynomialDual.lean). Coefficient convolution, [weighted sums of products](Products/RationalConvolutionLinear.lean), [rescaling weights](Products/RationalWeightScaling.lean), [prime-integral combinations](Products/RationalWeightedPolynomial.lean), linear factors, and polynomial powers. |
| `Representation/` | 23 | Polynomial representations and Gaussian embeddings. |
| `RootFinding/` | 159 | Adequacy, deflation, residual descent, dominant terms, Fundamental Theorem of Algebra (trajectory & root names), and reconstruction. |
| `SpecialPolynomials/` | 128 | Chebyshev, cyclotomic and other classical special polynomials. |
| `Taylor/` | 12 | Gaussian-rational Taylor bounds and weighted tails. |
| `Translation/` | 18 | Polynomial shift/translation identities. |
| `Valuations/` | 85 | [Select twists from the line hypotheses](Valuations/CyclotomicLine/Selection.lean). [Choose the initial torsion point](Valuations/CyclotomicLine/Source.lean). [Choose simultaneous twists with a prescribed error](Valuations/CyclotomicTwists/Selection.lean). [Control the twisted group ring determinants together](Valuations/CyclotomicMultivariate/GroupNorm.lean). [Read the twisted group ring evaluation](Valuations/CyclotomicMultivariate/GroupRing.lean). [Evaluate a twist and control its powers](Valuations/CyclotomicMultivariate/TwistGenerators.lean). [Sum the distances of generator powers from the identity](Valuations/CyclotomicMultivariate/Generators.lean). [Choose one tuple for all positive powers through a bound](Valuations/CyclotomicMultivariate/Uniform.lean). [Read the resulting determinant bounds](Valuations/CyclotomicMultivariate/Norm.lean). [Evaluate the family at one tuple of roots](Valuations/CyclotomicMultivariate/Evaluation.lean). [Choose roots successively with a common valuation bound](Valuations/CyclotomicMultivariate/Iteration.lean). [Update a single cyclotomic coordinate](Valuations/CyclotomicMultivariate/Update.lean). [Bound the normalized determinant valuations at the selected powers](Valuations/CyclotomicPowers/Norm.lean). [Select one root simultaneously for several powers](Valuations/CyclotomicPowers/Specialization.lean). [Control a common prefix for powers of a single root](Valuations/CyclotomicPowers/Rows.lean). [Read the specialized costs as normalized determinant valuations](Valuations/CyclotomicAverage/Norm.lean). [Move from different initial points to one root](Valuations/CyclotomicAverage/OldPoint.lean). [Specialize a whole family at one root of unity](Valuations/CyclotomicAverage/Specialization.lean). [Choose one level for a family of Gauss profiles](Valuations/TropicalProduct/Level.lean). [Sum the clipped valuations over the full grid](Valuations/CyclotomicAverage/Iteration.lean). [Clip valuations](Valuations/ClippedValue.lean), [sum losses on both sides](Valuations/SymmetricLoss.lean) and [select a pivot on the cyclotomic grid](Valuations/CyclotomicAverage/Pivot.lean). [Compute the specialization from a matrix polynomial](Valuations/CyclotomicMatrixEvaluation.lean). [Select a cyclotomic node of controlled valuation](Valuations/CyclotomicMatrixSpecialization.lean). [Compare synthetic quotients and consecutive rows in a cyclotomic lattice](Valuations/CyclotomicMatrixComparison.lean). [Choose a specialization by divided differences](Valuations/PrimePowerDividedDifferences.lean). [Bounded search for a prime-power radius](Valuations/PrimePowerGaussSearch.lean). Extended nonnegative rational valuations `ℚ≥0 ∪ {∞}`, finite valuation sums, bounded search, Gauss valuation, Newton polygon slopes, Gauss's Lemma, and $p$-adic specialization. |

The estimate [`dyadic_total`](Evaluation/Circle/GaussianDyadicOrbitTotal.lean) bounds the error in summing a polynomial over dyadic rotations before dividing by the sample count.

The estimate [`approximation_total`](Evaluation/Circle/GaussianDyadicApproximation.lean) allows errors at the center and at every rotated point in addition to the polynomial moment error.

The bound [`shared_loss`](Evaluation/Circle/GaussianSharedOrbit.lean) shows that one precision computed from the coefficient table suffices for all the polynomials on the rotation grid.

The theorem [`profile_errors`](Evaluation/Circle/GaussianRotationProfiles.lean) converts polynomial approximations on the common grid into bounds on every weighted rotation total.

The estimate [`circle_ratio_tail`](Evaluation/Circle/GaussianCircleTruncation.lean) controls a polynomial tail after rational rescaling from an outer circle.

The construction [`shorten`](Evaluation/Circle/GaussianPrescribedDegree.lean) gives exactly the requested number of coefficients and preserves the value at zero even for an empty input.

The bound [`shorten_error`](Evaluation/Circle/GaussianCircleCutoff.lean) computes a sufficient degree from the radius gap, the outer circle bound and the target accuracy.

The estimate [`shorten_observations`](Evaluation/Circle/GaussianCircleObservations.lean) shortens the coefficient list on a fixed grid while increasing the pointwise error by at most the reciprocal of the target denominator.

The theorem [`exponential_observations`](Evaluation/Circle/GaussianExponentialObservations.lean) turns approximations by later exponential sums into polynomial estimates on the same grid.

The identity [`reading_at`](Evaluation/Circle/GaussianExponentialOrbit.lean) gives the conjugate of the exponential sum at each rational rotation of the sampling grid.

The estimate [`exponential_mean`](Evaluation/Circle/GaussianExponentialCircularMean.lean) computes a finite grid whose mean recovers the conjugate central value to any requested precision, uniformly over all later exponential orders.

The identity [`attach_evaluation`](Representation/GaussianPolynomialConstantTerm.lean) appends a constant term to a Horner table, multiplying the original polynomial by the variable and adding that constant.

The theorem [`row_total`](Evaluation/Circle/GaussianExponentialCommonGrid.lean) bounds each rotation sum on a common grid chosen from the initial polynomial tables.

The identity [`sample_at`](Evaluation/Circle/GaussianExponentialSampleMatrix.lean) reads one translated exponential sum at a rational point of the grid.

The theorem [`sample_centers`](Evaluation/Circle/GaussianExponentialSampleCenters.lean) separates the conjugate central values into a reference independent of the grid and row scalars.

The estimate [`sample_total_error`](Evaluation/Circle/GaussianExponentialGridSchedule.lean) compares each row total with its center times the sample count, uniformly over later orders.

The theorem [`sample_weighted_errors`](Evaluation/Circle/GaussianExponentialGridWeights.lean) applies the original weight bounds after rotation and exponential truncation.

The estimate [`fixed_recovery`](Evaluation/Circle/GaussianExponentialGridRecovery.lean) recovers the reference to a prescribed precision per sample when the scalar pairing is one.

The theorem [`normalized_recovery`](Evaluation/Circle/GaussianNormalizedExponentialAverage.lean) computes the weights and the rotation grid from a nonzero scalar pairing and the requested precision.

The estimate [`track_reference`](Evaluation/Circle/GaussianExponentialReferenceEstimate.lean) adds the error in the reference value to the computed average error per point.

The construction [`polynomial_evaluation`](Evaluation/GaussianMonomialSum.lean) sums monomials at a fixed width and allows arbitrary exponents for zero coefficients.

The theorem [`fold_evaluation`](Products/GaussianPolynomialProductFold.lean) multiplies a variable number of Gaussian rational polynomials with independent degrees and a common evaluation point.

The identity [`fold_weighted`](Products/GaussianPolynomialWeightedFold.lean) adds the powers removed from a product of polynomial values and multiplies the remaining coefficients at reduced widths.

The identity [`recover`](Representation/GaussianPolynomialRecovery.lean) rebuilds polynomial values from the positive powers and the value at zero.

The identity [`positive_sum`](Evaluation/GaussianPositiveMonomialSum.lean) shifts all exponents in a monomial sum by one with a single multiplication.

The theorem [`peak_lower`](Evaluation/Circle/GaussianCoefficientPeak.lean) constructs a unit circle sample reaching a rational threshold exceeded by one coefficient.

The theorem [`peak_inverse`](Evaluation/Circle/GaussianCoefficientPeakInverse.lean) bounds a reciprocal by two when a polynomial with a unit coefficient approximates the shifted squared magnitude at the selected node.

The theorem [`mass_recovery`](Evaluation/Circle/GaussianExponentialMassRecovery.lean) sets the requested accuracy using a common denominator and a bound on the total mass of the fixed weights.

The theorem [`coefficient_bound`](SpecialPolynomials/Cyclotomic/GaussianCyclotomicRecovery.lean) recovers polynomial coefficients from primitive phases with a linear factor depending only on the conductor.

The theorem [`outside`](SpecialPolynomials/Cyclotomic/GaussianCyclotomicBox.lean) excludes a small coordinate box if bounded linear forms recover the primitive phase values of a polynomial with a large coefficient.

The theorem [`evaluation`](Horner/GaussianSignedQuadraticPolynomial.lean) splits a polynomial of signed quadratic coefficients into two ordinary Horner values evaluated at the same point.

The theorem [`observations`](SpecialPolynomials/Cyclotomic/GaussianNamedCyclotomicMeasure.lean) reads all named primitive phase measurements as observations of one sampled coefficient table.

The theorem [`sample_eq`](Coefficients/NamedCoefficients/GaussianNamedQuadraticPolynomial.lean) uses a common clock for every signed quadratic coefficient and identifies the resulting Horner polynomial exactly.

Theorem [`measure`](SpecialPolynomials/Cyclotomic/GaussianCyclotomicMatrixMeasurement.lean) turns inverse rows on a named matrix into simultaneous polynomial measurements at the primitive phases.

The theorem [`regular`](Coefficients/NamedCoefficients/GaussianNamedQuadraticTable.lean) gives a common approximation clock for all rows of a table of quadratic polynomials with signed coefficients.

The theorem [`bounds_of_block`](Coefficients/NamedCoefficients/GaussianQuadraticBoxTable.lean) bounds every signed coefficient in a rectangular block of digits, giving the common clock for a quadratic polynomial table.

The theorem [`samples_at`](SpecialPolynomials/Cyclotomic/GaussianCyclotomicVector.lean) reads all primitive phase values for one polynomial from a vector indexed by slot and phase.

The theorem [`measure`](SpecialPolynomials/Cyclotomic/GaussianCyclotomicProjection.lean) uses coordinate projection to read primitive phase measurements directly from the evaluation vector.

Theorem [`diag_step`](CompanionMatrices/GaussianMonicTraceDiagonal.lean) computes the change between consecutive diagonal entries of multiplication by XG, including the zero boundary term.

Theorem [`stage_shift`](CompanionMatrices/GaussianMonicTraceShift.lean) shows that restarting the companion orbit adds the two shift indices at each evaluated coefficient.

Theorem [`different_entry`](CompanionMatrices/GaussianMonicTraceEuler.lean) reads the coefficient of Xʲ in X F′ modulo a monic polynomial F of degree m as −(m−j) times the coefficient of Xʲ in F.

Theorem [`embedded_stage`](CompanionMatrices/GaussianMonicTraceRationalShift.lean) compares the evaluated coefficients obtained from rational rows with those of any corresponding Gaussian rows, at every companion stage.

Theorem [`different_column`](CompanionMatrices/GaussianMonicTraceFactors.lean) identifies the first column of the matrix for the reduced Euler derivative in the ascending power basis.

Theorem [`trace_step`](CompanionMatrices/GaussianMonicTraceSums.lean) updates the partial diagonal sum for multiplication by XG. The same module updates the corresponding matrix product entry.

Theorem [`trace_dot`](CompanionMatrices/GaussianMonicTraceBalance.lean) pairs the top row for G with the constant-input column for the reduced Euler derivative to obtain the trace for XG.

Theorem [`trace_derivative_closed`](CompanionMatrices/GaussianMonicTraceDerivative.lean) identifies the trace for XG with the coefficient of degree m−1 in G X F′ modulo a monic polynomial F of positive degree m.

Theorem [`orbit_trace`](CompanionMatrices/GaussianMonicTraceRestart.lean) extends the leading coefficient identity to multiplication by X^(s+1) G for arbitrary s.

Theorem [`reversed_moment_closed`](SpecialPolynomials/Cyclotomic/CyclotomicTraceDerivative.lean) reads the cyclotomic trace numerators in reverse order from consecutive powers starting at P−φ(P).

Theorem [`product_column`](CompanionMatrices/GaussianMonicTraceColumns.lean) identifies a constant-input column at shift s+i with column i at shift s after left multiplication.

Theorem [`trace_in_row`](CompanionMatrices/GaussianMonicTraceRow.lean) places a full block of consecutive traces in the top coefficient row of one multiplication matrix.

Theorem [`moment_in_row_closed`](SpecialPolynomials/Cyclotomic/CyclotomicTraceRow.lean) identifies the original cyclotomic trace numerator at φ(P)−1−i with column i of the highest power row.

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
