# Finite series in iPRA

Back to [Algebra](../README.md).

Use this library when the precision `N` is itself a term of iPRA. A series
is a code for the coefficients in degrees `0` through `N-1`. Both the
length and the number of terms in an outer sum can vary inside one
derivation. For lists of integer terms at a fixed external precision,
see [TruncatedSeries](../TruncatedSeries.lean).

## Using a coefficient system

[PresentedCoefficients](PresentedCoefficients.lean) derives the five
coefficient interfaces from any monic packet presentation. For the
[standard presentation](StandardMonic.lean) use
`open scoped LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic`.
[StandardOppositeRoot](StandardOppositeRoot.lean) gives the separated
D-th root in degree `ord_D(−p)` under the dyadic assumptions. If
`X² + δ` is rootless modulo `p`, it also supplies a square root
of `−δ` and its inverse.

Import the module that proves the required result and open
`LeanProofs.IPRA.Algebra.FiniteSeries`. Generic proofs take
`[Coefficients]`. A concrete application supplies the programs and the
substitution and arithmetic proofs in [Coefficients](Coefficients.lean).
The arithmetic fields are iPRA derivations under the bounds in each
signature. A code may change when reduced, so identities such as adding
zero are stated for the relevant outputs of operations.

For example, the [monic residue instance](../../AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCoefficients.lean)
selects the operations with a scoped instance. The finite-series library
itself has no GRH imports.

[GeneratorProjection](GeneratorProjection.lean) kills the power at
the truncation width. It uses the power basis below the defining
degree and [the factor of the new modulus](ProjectDivisibleScale.lean)
at full width.

[ProjectedKernel](ProjectedKernel.lean) removes multiples of any
coefficient killed by a projection, including multiples of an entire
jet. [ProjectedEquations](ProjectedEquations.lean) applies the result
to the parameter equation, a scaled power and a doubled equation with
one exceptional row. It also reads the first power coefficient after
projection.

[MonicProjectionHom](MonicProjectionHom.lean) proves that truncation gives a coefficient homomorphism once it preserves multiplication. The power basis and coordinate laws supply the unit and additive parts.

[ProjectedScalars](ProjectedScalars.lean) transports scaling across a projection whenever the scalar codes agree at the lower modulus. This includes the two representatives of one half at odd moduli.

[PackedMonicProjection](PackedMonicProjection.lean) proves full-width reduction and truncation for any coefficient implementation whose product is read by packed monic division. Each construction gives both the product equation and a coefficient homomorphism.

[QuadraticSubstitution](QuadraticSubstitution.lean) and [QuadraticEmbedding](QuadraticEmbedding.lean) substitute X = Y² + δ in an arbitrary monic relation. The computed homomorphism has a linear retraction for any scalar term δ, including zero.

[FourthPowerExtension](FourthPowerExtension.lean) and [FourthPowerParameter](FourthPowerParameter.lean) realize X = Z⁴ + δ with a linear retraction. The image of X still satisfies the degree-D power relation in the degree-4D algebra.

[ParameterQuotient](ParameterQuotient.lean) and
[DividedParameter](DividedParameter.lean) recover exact coefficient
quotients, their dilations and their reductions from one extra
precision digit. [ProjectedInverse](ProjectedInverse.lean) reduces
geometric inverses through a coefficient homomorphism and transports
halves between odd moduli.

[IsogenyEquation](IsogenyEquation.lean) states the integral recurrence
for a rescaled parameter. [IsogenyFactor](IsogenyFactor.lean) uses a
complementary factor to handle zero divisors. Given a nilpotence bound
and a projection that kills the factor,
[IsogenyCoefficient](IsogenyCoefficient.lean) recovers each quotient
modulo the residue characteristic. [IsogenyStep](IsogenyStep.lean)
proves the exact dilation identity by induction on prefixes.
The projected relation may be nonzero. [IsogenyPrecisionLoss](IsogenyPrecisionLoss.lean)
proves invariance of `isogenyEquation` under final-digit `P`-kernel shifts,
the exact one-digit precision loss on `dividedParameter` at `q = p^(2d)`, and
sharpness of `lt (succ d) k` when reduced to `q = p^(d+1)`.

[IsogenyLinear](IsogenyLinear.lean) recovers the tangent of the
divided parameter. [IsogenyProjection](IsogenyProjection.lean)
and [IsogenyResidue](IsogenyResidue.lean) prove that if the nonlinear
part reduces to a unit monomial of degree `m ≥ 2`, the reduced
parameter satisfies `B = z + B^m`. This includes `m` above the cutoff.
[UnscaledIsogeny](UnscaledIsogeny.lean) derives the recurrence from
an endomorphism and a specified parameter. Its vanishing exponent
and the projected width can differ.

[RescaledAction](RescaledAction.lean) treats a leading coefficient
that agrees with a chosen unit only after projection. The equation
before projection uses the actual coefficient.
[IsogenyCongruence](IsogenyCongruence.lean) compares the projections
of the two integral series before computing a quotient in the kernel.

[FullParameterJet](FullParameterJet.lean) uses X^D = pU with U invertible
to divide a difference by X^I for any I ≤ D when all residue coordinates
agree. The algebra can have arbitrary width. [FullWordResidual](FullWordResidual.lean)
preserves common low zeros when returning the error to plain word indices.

[FullKernelJet](FullKernelJet.lean) computes the quotient of a jet
difference by the residue modulus when the full projections agree.
[ScalarIsogeny](ScalarIsogeny.lean) applies this to the divided
parameter using the scalar factor `p`. Given the scalar input test
and an action with period `I`,
[ScalarActionParameter](ScalarActionParameter.lean) proves the
dilation and the lifted equation `Y = z + Y^(I+1) + pW` at any
`X` satisfying `X^I = −p/b`. The coefficient width is independent of
the period.

## Cleared exponentials

[ClearedExponential](ClearedExponential.lean) gives the weighted summands
and their order bounds. [ExponentialOrder](ExponentialOrder.lean) treats
the sum with its factorial clearing, including the constant term and zero
argument. [QuadraticSeries](QuadraticSeries.lean) specializes to a quadratic
monomial and gives the rescaling rule without dividing by the scale.

[WordOrderModels](WordOrderModels.lean) checks support, vanishing,
and the equations for cleared factors one index at a time. The index
bounds make this valid at any point of a PRA model.

[SourceMap](SourceMap.lean) transports the product of a prefactor
and a cleared exponential. A retraction recovers the normalized
coefficient at every live address. The parameter and prefactor need
no prescribed presentation.

## Correcting a scaled equation

[ScaledResidueError](ScaledResidueError.lean) extracts a prescribed
factor c from a difference killed by t when c t is below the prime
power modulus. [ParameterCorrection](ParameterCorrection.lean) applies
this to c p and uses X^N = pU, with U a unit, to solve c X^b Z = B
from the same equation multiplied by t. It keeps Z congruent to the
proposed solution in every coordinate modulo p. The period N can be
different from the dimension of the coefficient algebra.

## Choosing a result

| Task | Modules |
|---|---|
| Reindex finite sums and expand powers of coefficients | [Folds](Folds.lean), [CoefficientBinomial](CoefficientBinomial.lean) |
| Compute one Cauchy coefficient or a prefix of the product | [Convolution](Convolution.lean), [PrefixProduct](PrefixProduct.lean) |
| Exchange the two summations in a triangle and reassociate three factors | [Triangles](Triangles.lean), [Associativity](Associativity.lean) |
| Compute a table and read an entry of a product or sum | [Tables](Tables.lean), [TableSums](TableSums.lean) |
| Multiply by a sum, compute powers by primitive recursion and expand a binomial | [Distributivity](Distributivity.lean), [Constants](Constants.lean), [Binomial](Binomial.lean) |
| Bound orders of vanishing of products, powers and scalar actions | [Order](Order.lean), [OrderPower](OrderPower.lean) |
| Sum the outer convolution through order `m` | [IteratedProducts](IteratedProducts.lean), [TotalOrder](TotalOrder.lean) |
| Extend sums by zero terms and replace the triangle with a full product | [Extend](Extend.lean), [Rectangle](Rectangle.lean), [GradedProduct](GradedProduct.lean) |
| Split sums into equal blocks and flatten a product of two sums | [Blocks](Blocks.lean), [CartesianSums](CartesianSums.lean) |
| Reindex a product by a checked permutation | [ProductSwap](ProductSwap.lean), [ProductPermutation](ProductPermutation.lean) |
| Expand a product of sums or a power as a sum over ordered tuples | [TupleProduct](TupleProduct.lean), [TupleChoices](TupleChoices.lean), [TupleSums](TupleSums.lean), [TupleExpansion](TupleExpansion.lean) |
| Multiply single monomials and handle truncation | [Monomial](Monomial.lean), [MonomialShift](MonomialShift.lean), [MonomialProduct](MonomialProduct.lean) |
| Read a sum of monomials and count equal addresses | [OccurrenceList](OccurrenceList.lean), [OccurrenceCount](OccurrenceCount.lean) |
| Multiply two lists of occurrences | [OccurrencePairs](OccurrencePairs.lean), [OccurrenceProduct](OccurrenceProduct.lean), [OccurrenceScale](OccurrenceScale.lean) |
| Pack and project plain word tables and test the degree of a sum | [WordTable](WordTable.lean), [WordProjection](WordProjection.lean), [WordIndicator](WordIndicator.lean) |
| Transfer vanishing and finite sums from plain to packed tables | [WordLow](WordLow.lean), [WordSums](WordSums.lean), [WordLift](WordLift.lean) |
| Expand a double sum by an ordered pair of words | [WordRows](WordRows.lean), [WordGrid](WordGrid.lean), [WordExpansion](WordExpansion.lean) |
| Pack occurrence lists and handle the empty product and omitted degrees | [WordOccurrences](WordOccurrences.lean), [WordOverflow](WordOverflow.lean) |
| Recover the source word and degree at a table position | [WordReconstruction](WordReconstruction.lean), [WordTarget](WordTarget.lean) |
| Sum isolated coefficients and expand multiplication by a word table | [SingleSlot](SingleSlot.lean), [WordMonomialSum](WordMonomialSum.lean), [WordTableProduct](WordTableProduct.lean) |
| Distribute right multiplication and a fixed scalar action over a sum | [RightProduct](RightProduct.lean), [ActionSum](ActionSum.lean) |
| Shift and telescope variable-length sums | [Tail](Tail.lean), [Telescoping](Telescoping.lean) |
| Control orders, upper support and cutoff powers | [VanishingSums](VanishingSums.lean), [UpperBound](UpperBound.lean), [PowerCutoff](PowerCutoff.lean), [MonomialOrder](MonomialOrder.lean) |
| Compose powers and distribute coefficient actions | [PowerComposition](PowerComposition.lean), [ActionAdd](ActionAdd.lean) |
| Add Frobenius powers in characteristic p | [Frobenius](Frobenius.lean), [FrobeniusPower](FrobeniusPower.lean), [FrobeniusSum](FrobeniusSum.lean) |
| Sum powers with a fixed stride and advance the initial index | [Lacunary](Lacunary.lean), [LacunaryIterate](LacunaryIterate.lean) |
| Solve the additive equation and compare cutoffs | [FrobeniusTails](FrobeniusTails.lean), [FrobeniusUnique](FrobeniusUnique.lean), [FrobeniusSolution](FrobeniusSolution.lean) |
| Choose a bound from total degree and evaluate the indeterminate | [WordFrobenius](WordFrobenius.lean), [Indeterminate](Indeterminate.lean) |
| Expand a product over odd gaps | [LacunaryGaps](LacunaryGaps.lean), [LacunaryOdd](LacunaryOdd.lean), [FrobeniusProducts](FrobeniusProducts.lean) |
| Halve vectors and jets at an odd modulus | [CoefficientHalving](CoefficientHalving.lean), [JetHalving](JetHalving.lean) |
| Isolate half the initial square and bound both orders of vanishing | [LacunaryHalfSquare](LacunaryHalfSquare.lean), [LacunaryHalfOrder](LacunaryHalfOrder.lean) |
| Split a square into diagonal and off-diagonal terms | [LacunaryDiagonal](LacunaryDiagonal.lean), [LacunarySquare](LacunarySquare.lean), [DiagonalHead](DiagonalHead.lean) |
| Isolate the initial square and solve a doubled coefficient equation | [FrobeniusLeading](FrobeniusLeading.lean), [DoubleBelow](DoubleBelow.lean), [DoubleAt](DoubleAt.lean), [FrobeniusProjection](FrobeniusProjection.lean) |
| Change coefficient systems, preserving addition, multiplication and powers | [CoefficientMap](CoefficientMap.lean), [JetMap](JetMap.lean), [JetMapScale](JetMapScale.lean) |
| Map sums, monomials, exceptional coefficients and Frobenius gaps | [JetMapSums](JetMapSums.lean), [JetMapDouble](JetMapDouble.lean), [JetMapGaps](JetMapGaps.lean) |
| Map occurrences and packed sums without removing repetitions | [JetMapOccurrences](JetMapOccurrences.lean), [JetMapWords](JetMapWords.lean) |
| Bound the order of the gap sums and choose a quotient with initial zeros | [GapOrder](GapOrder.lean), [CutBelow](CutBelow.lean) |
| Recover a residual on plain words from a supported equality | [WordResidual](WordResidual.lean) |
| Exchange two bounded sums and transpose the summand program | [SumExchange](SumExchange.lean), [SumLinear](SumLinear.lean), [SumTranspose](SumTranspose.lean) |
| Count series with integer multiplicities and change the order of summation | [WeightedSum](WeightedSum.lean), [WeightedExchange](WeightedExchange.lean), [WeightedColumns](WeightedColumns.lean) |
| Transport weights and preserve their common mask and order bounds | [WeightedMap](WeightedMap.lean), [WeightedSupport](WeightedSupport.lean) |
| Evaluate a sum acting on one variable and select a single nonzero slot | [CoefficientActionSum](CoefficientActionSum.lean), [MonomialUnit](MonomialUnit.lean), [SumDelta](SumDelta.lean) |
| Expand a linear form under an iterated Frobenius power | [LinearForm](LinearForm.lean), [FrobeniusSumIterate](FrobeniusSumIterate.lean), [LinearFrobenius](LinearFrobenius.lean) |
| Commute integer multiplicities with Frobenius and act after the power | [FrobeniusScale](FrobeniusScale.lean), [FrobeniusActionSum](FrobeniusActionSum.lean) |
| Compute a pairing by linear forms or by variables | [FormPairing](FormPairing.lean), [PairingRows](PairingRows.lean), [PairingColumns](PairingColumns.lean) |
| Derive a linear identity from the entries of a weighted Gram matrix | [FrobeniusGram](FrobeniusGram.lean), [GramRows](GramRows.lean), [GramResolution](GramResolution.lean) |
| Evaluate a coefficient at a Frobenius gap | [GapTerm](GapTerm.lean), [PairingGap](PairingGap.lean) |
| Apply one schedule of gap coefficients to a family of linear forms | [GapSeries](GapSeries.lean), [GapFamily](GapFamily.lean), [GapExchange](GapExchange.lean) |

[QuarticReturn](QuarticReturn.lean) reads a prefix of the base
coefficients after two quadratic extensions. It covers successive
shifted squares and a fourth power plus an arbitrary constant.

## Resolving a pairing

Let `M` be a matrix of coefficients, `W` a table of natural multiplicities
and `Z` a table of series. The series `Lₕ` in [LinearForm](LinearForm.lean)
is the linear combination of `Z` given by row `h`. The scalar test for a
partner `v` of coordinate `u` checks that

```text
∑ₕ Wₕ Mₕᵤ^(p^e) Mₕᵢ = δᵥᵢ  for every i.
```

[GramResolution](GramResolution.lean) then recovers `Zᵥ` with the
coefficient unit acting on it. [PairingColumns](PairingColumns.lean)
rewrites `∑ₕ Wₕ Lₕ^(p^e) Lₕ` as the sum of `Zᵤ^(p^e)` times those
resolved series. This works even when distinct variables have the
same code. [GapExchange](GapExchange.lean) treats a finite schedule
of further powers and coefficients. The multiplicities are integers.
An arbitrary coefficient acts after the power and need not be fixed
by Frobenius.

## Building the matrix from character values

Use [DualFrame](DualFrame.lean) to specify a weighted resolution
`Yᵀ diag(W) M = 1`. [DualFrobenius](DualFrobenius.lean) computes
the Gram row when the Frobenius power of a column of `M` is the
corresponding column of `Y`. [ColumnPartners](ColumnPartners.lean)
lifts this result to a matrix with independent coordinate copies.
[CoordinateCopies](CoordinateCopies.lean) stores one row for each
old row and residue class. [GramBlock](GramBlock.lean) evaluates
that row's contribution, and [GramCopies](GramCopies.lean) uses
[CoefficientBlocks](CoefficientBlocks.lean) to sum over the copies.

For a concrete construction, [FourierFrame](FourierFrame.lean)
takes one root of unity, distinct labels modulo its period, a scale
and a weight. [SeparatedPowers](SeparatedPowers.lean) requires each
nontrivial power to differ from one by a unit. [RootPowers](RootPowers.lean)
reduces exponents modulo the period. [RootTable](RootTable.lean)
and [FourierPoints](FourierPoints.lean) build the two tables of
evaluation points. [PrimeScalar](PrimeScalar.lean) verifies that the
scale is fixed by Frobenius and checks the normalization.

For an arbitrary list of points, use [CharacterPoints](CharacterPoints.lean)
and [CharacterTable](CharacterTable.lean) directly. [CharacterPair](CharacterPair.lean)
computes a summand. [CharacterOrthogonality](CharacterOrthogonality.lean)
evaluates its sum using [ConstantFold](ConstantFold.lean) or the
[geometric sum](GeometricCoefficients.lean). The latter follows
from [periodic telescoping](CoefficientPeriodic.lean). To justify this step
for a nontrivial ratio `A`, [RootSeparation](RootSeparation.lean) takes
a witness `D` satisfying `D = 1 + A D` in the coefficient ring.
[CharacterPartners](CharacterPartners.lean) and
[CoefficientPowers](CoefficientPowers.lean) transport a congruence
of the points to every character power.

### Cyclic sums

[CyclicPowerTrace](CyclicPowerTrace.lean) computes the trace of each
power using the constant coordinate of a single symbolic row.
[CyclicTaylor](CyclicTaylor.lean) sums the powers for a Taylor program.
[CyclicWeighted](CyclicWeighted.lean) handles all copies and the return
to the base when the program lifts from there.
[CyclicEvaluation](CyclicEvaluation.lean) removes the choice of root
even when the program uses the entire extension algebra.

[CyclicLinearReturn](CyclicLinearReturn.lean) proves that a return
linear over the base can act directly on the Taylor coefficients.
The trace moments already lift from the base. The map only needs to
respect the scalar used to weight the copies.

### Cyclic products

[CyclicOrbit](CyclicOrbit.lean) computes a product over one prime orbit.
[CyclicGrid](CyclicGrid.lean) proves that the product over all copies
is unchanged by any invertible exponent at arbitrary period. For prime
period it also applies a single trace when the period minus one is invertible.
[CyclicWeightedTrace](CyclicWeightedTrace.lean) recovers a common value
at arbitrary invertible period when multiplication by a polynomial with
constant coefficient one kills every discrepancy.
[CyclicSelection](CyclicSelection.lean) specializes to weights vanishing
on all nonprimitive powers. [CyclicGridSelection](CyclicGridSelection.lean)
then reads each entry of the whole grid from the constant coefficient of
one cyclic product, even for composite periods.
For any fixed m, [CyclicGridDifferences](CyclicGridDifferences.lean)
constructs the weight as a product of 1 − X^(m/p) over distinct prime
divisors p. [PowerDifferences](PowerDifferences.lean) expands by shifts.
[PrimeDifferences](PrimeDifferences.lean) computes the product of
1 − X^(m/p) over prime divisors p of a variable period m, through
an internal bound. [PrimeDifferenceAction](PrimeDifferenceAction.lean)
identifies each update on a monomial as a difference of two shifts.
[FactorialSteps](../../AnalyticNumberTheory/ModularArithmetic/FactorialSteps.lean)
separates the new shift from the subgroup killed by the previous factorial.

[CyclicShiftSupport](CyclicShiftSupport.lean) proves that the
prime difference product has constant coefficient one by bounded
induction on the cutoff. [PrimeDifferenceMap](PrimeDifferenceMap.lean)
commutes the product with evaluation. [PrimeDifferenceZero](PrimeDifferenceZero.lean)
proves vanishing as soon as one factor is zero.
[CyclicPrimeSelector](CyclicPrimeSelector.lean) uses the least prime
divisor of a nontrivial gcd to eliminate nonprimitive roots, and
recovers every Fourier grid entry at an internal period.

[CyclicDifferences](CyclicDifferences.lean) proves vanishing on unwanted
powers. [CyclicSteps](CyclicSteps.lean) and [CyclicConstant](CyclicConstant.lean)
show that only the empty subset contributes to the constant term.
[CyclicTensorModel](CyclicTensorModel.lean) proves that the quotient by
`X^m − 1` has the cyclic multiplication table. Its packet uses only the
modulus and width. [CyclicEntry](CyclicEntry.lean) and
[CyclicGridLift](CyclicGridLift.lean) use that table to lift a rational
matrix product to prime-power precision.

[RationalCyclicDifferences](RationalCyclicDifferences.lean) lifts the
selector and the constant coordinate of its product with a vector.
[RationalPrimeDifferences](RationalPrimeDifferences.lean) lifts the
internal prime difference product by cyclic multiplication with basis
vectors. Each stage uses denominator one.

[RationalCyclicGrid](RationalCyclicGrid.lean) assembles a rational table
on word support from the Fourier copies. The same table works at all
precisions and for all separated roots of the given period.

## Solving an additive Frobenius equation

For a prime `p`, the extra class `ModularCoefficients` requires a scalar
divisible by `p` to act as zero at modulus `p`. There is no field or
reduced-ring assumption. At fixed length `N`, let `A` vanish in degrees
below `a`. For positive `k` and `N ≤ a*p^T`, the equation

```text
Y = A¹ + Y^(p^k)
```

has a unique solution vanishing below `a`. The first power normalizes
the code of the input series. The solution is the sum of `A^(p^(k*i))`
for `0 ≤ i < T`. Apply `frobenius_solution` to construct the solution,
`frobenius_unique` to identify a supplied table, and `frobenius_stable`
to compare different sufficient bounds. For a packed word table of
positive order, `word_frobenius_solution` takes `T = d`.

The product expansions use addition and multiplication of truncated
series. Only identifying the Frobenius powers needs characteristic
`p`. For an exceptional doubled coefficient, `doubleAt` singles out
its exact index. The more general `doubleBelow` applies to a whole
initial range, including any preceding zero coefficients.

[LinearFrobeniusUnique](LinearFrobeniusUnique.lean) identifies a
solution for a single linear monomial.

## Solving a coefficient equation

If `N^t = 0`, use the [geometric sum](GeometricInverse.lean) through
exponent `t−1` to [solve](GeometricEquation.lean) `B = Z + N B`.
For `X^e = pU` modulo `p^k`, a [multiple of X^i](ParameterNilpotence.lean)
has zero `t`-th power once `i t ≥ e k`. To treat `N = −1`,
[move a summand](CoefficientSubtraction.lean) across the equality
and [halve](HalvingEquation.lean) at odd modulus. When `J b = 1`,
[opposite units](OppositeUnits.lean) convert `P J + X^I = 0` to
`P = X^I (−b)` with inverse `−J` for the unit.

## Evaluating the gap series of a linear form

[FormOrder](FormOrder.lean) gives a lower bound for any linear
combination. [BoundedSums](BoundedSums.lean) and [WordSquare](WordSquare.lean)
bound the square of a packed linear form strictly below the cubic
block. For degree limit `d`, take any `T ≤ d` with `d < p^T`.
[GapCutoff](GapCutoff.lean) proves that the rows with lower Frobenius
index `j ≥ T` vanish. Thus a table with just `T` columns suffices
even in a sum written with `d` columns.

Use [GapCoefficient](GapCoefficient.lean) to act by a coefficient
representative on a power. [GapProgression](GapProgression.lean) reads
the terms with gaps `1+k i` and a common weight. For the square,
[DiagonalWeights](DiagonalWeights.lean) allows an exceptional first
weight. [GapDiagonalRow](GapDiagonalRow.lean) separates gap zero
from the doubled terms, and [GapDiagonal](GapDiagonal.lean) sums the
rows. [ScaledDiagonal](ScaledDiagonal.lean) scales the first square
alone. To rescale the entire argument by `X`, use
[GapRescale](GapRescale.lean). Each coefficient acquires the factor
`X^((p^e+1)p^j)` at gap `e` and lower index `j`.

For natural sums over the same gap tables,
[`sum_unit_gaps` and `sum_odd_gaps`](GapProgressionSum.lean) separate
gap zero or omit vanishing even terms. For positive stride `u` and
`p ≥ 1`, [`positive_gap_sum`](GapPowerSums.lean) evaluates
`(p^u − 1) Σ_{i<r} p^(ur−1−ui) = p^(u−1) (p^(ur) − 1)`.
Use `full_gap_split` to remove the initial term `p^J` at gap zero.

[`forward_label_of_opposite`](NegativePowerLabels.lean) reads the
unit label obtained by multiplying by `−p^e` modulo `D`. For `D ≥ 1`
and `gcd(p,D) = 1`, any representative `b` with `D ∣ p^e + b` suffices.
For the source label `x` and its image `y`, `forward_congruence` gives
`D ∣ y + xp^e` directly.

[`active_count_cut`](ActiveGapCount.lean) counts the powers strictly
below `N`. For `p ≥ 1` and `N ≤ p^(1+uT)`, at most `min(r,T)` indices
`i < r` satisfy `p^(1+ui) < N`. A power equal to `N` contributes zero.

For `yᵢ = p^(1+si)` with `p ≥ 1` and `p^s ≥ t+1`, suppose
`aᵢ ≤ B ⌊F/yᵢ⌋` and `aᵢ = 0` when `V yᵢ < L`.
[`sum_le_of_skipped`](GeometricQuotientSum.lean) gives
`t L Σ_{i<r} aᵢ ≤ (t+1) B V F`. A [vanishing positive multiple](GeometricQuotientZero.lean)
of the sum implies the vanishing condition for any `L,V`.

If `V ≤ W`, [raise the rate](GeometricQuotientRate.lean) to `W`
without checking any new vanishing conditions.

For a unit `p` modulo `D ≥ 1` and a table invariant under `p²`,
[`odd_gap_exchange`](NegativePowerExchange.lean) exchanges the table
with its pullback by `−p` along every gap `1,3,…,2r−1`. When `r ≥ 1`,
`opposite_first` reads the pullback using the first gap.

## Clearing by homogeneous degree

For a packed series on the [word mask](WordSupport.lean), let `D(A)`
multiply degree `j` by `p^j` and `E(A)` multiply it by `p^(d-j)`.
The scalar `p` can be a nonunit. The [degree weights](DegreeWeights.lean)
are applied by the coefficient system's scalar action.

- [Degree bounds](WordDegreeBounds.lean) and [additivity](WordDegreeAdd.lean)
  give the exact degrees on each supported convolution diagonal.
  [Scalar transfer](ScaleProduct.lean) and [scaled convolution](ScaledConvolution.lean)
  turn entrywise facts into product identities.
- [Dilation](WordDilation.lean) gives `D(A B) = D(A) D(B)`.
  [Complementary weights](WordBalance.lean) give `E(D(A) B) = A E(B)`.
  In the [top block](WordTopProduct.lean), applying `E` leaves a
  product unchanged. [Normalization](ProductNormalization.lean)
  proves the needed action of one on products even if arbitrary
  input codes are not normalized.
- [Word products](WordProduct.lean) project the convolution back
  to the exponent indices. [Interchange](Interchange.lean) regroups
  two products of two factors each.
- For an argument vanishing below degree `a`, use [offset
  dilation](OffsetDilation.lean) to multiply degree `j ≥ a` by
  `p^(j-a)`. Offsets [add in products](OffsetProduct.lean) and
  [multiply by the exponent in powers](OffsetPower.lean).
  [Scalar and constant actions](DegreeActions.lean) commute with
  degree weights. [Factoring an action](FactorActions.lean) splits
  a scalar multiplier across a product.
- [Degree layers](DegreeLayers.lean) assemble a table from the
  matching blocks of a family. Compare sums [at a single
  entry](EntrySum.lean) or [after scaling it](ScaledEntrySum.lean).
  For equal-length tables built by the sequence constructor, use
  [equality of decoded entries](../../Foundations/SequenceEntries.lean).

### Clearing an exponential and evaluating its product

[Degree shifts](ExponentialDegree.lean) let us [assemble the
layers](ExponentialLayers.lean) of a cleared exponential.
[Dilation](ExponentialDilation.lean) and [evaluation on a linear
form](ExponentialEvaluation.lean) relate the result to the univariate
calculation. See also [quadratic series](QuadraticSeriesEvaluation.lean).
The [product with a word table](ClearedWordProduct.lean) agrees with
the original product on all words of top degree.

The [product law](ClearedExponentialLaws.lean) gives [powers and
inverses](ClearedExponentialPowers.lean), [removal of a known
exponential](ClearedFactorDivision.lean) and [products with
multiplicities](ClearedWeightedProduct.lean). For the [corrected
series](CorrectedSeries.lean), test divisibility of coefficient
`j` by `p^j` before evaluating the matrix rows. The test can be
[transported by a coefficient map](CorrectedSeriesMap.lean).
[corrected_matrix_top](CorrectedMatrixProduct.lean) uses that one
test to compute a common prefactor for all words of top degree.
It allows arbitrary rows, natural multiplicities and a residual table.
[MatrixResidualRescale](MatrixResidualRescale.lean) pulls a residual table
back through an invertible change of scale. Equal row weights give one
power of the matrix product after rescaling.
 For [copies of a Fourier matrix](CorrectedCyclicProduct.lean) with
 constant multiplicity, the exponent is a cyclic trace independent
 of the choice of separated root. The prefactor may depend on it.

## Products with natural multiplicities

Use [`weightedProduct`](WeightedProduct.lean) to form a product
whose factor at `i` has exponent `entry W i`. Both the length and
the multiplicities are terms. [Products of pairs](ProductFactors.lean)
split into two products, also [with the same weights](WeightedFactors.lean).
A [constant weight](CommonPower.lean) gives a single power of the
ordinary product. [Copying a constant table](CopyConstant.lean)
preserves this property even when the number of copies is zero.

For coefficient tables indexed by exponent words, [pack each
factor](WordPrograms.lean) by [composition with an indexed
family](../../Foundations/FamilyComposition.lean).
[Weighted products](WordFamily.lean) preserve the word mask.
[`weightedWords`](WeightedWords.lean) projects the result back to the
original indexing. [Dilation](WordPowers.lean) commutes with powers
and weighted products. [Common orders of vanishing](WordOrders.lean)
hold throughout a weighted sum of arguments, including the empty prefix.

The [zero series](ZeroSeries.lean) is supported on every mask.
A [sum with the unit at index zero](UnitSum.lean) and all other terms
zero is exactly the unit. [Dilation](DilationConstants.lean) preserves
both constant tables. For the arithmetic of a degree `d = D t + r`,
[block complements](../../Foundations/BlockComplement.lean) give
`(D−1)d + r = D(d−t)` for positive `D`.

## Recovering powers and computing cyclic norms

A normalized series with constant coefficient one has a finite
power period at modulus `q ≥ 2`. To see why, write it as `1 + V`
where the [tail](UnitTail.lean) starts in order `a ≥ 1`. Raising
to the power `q` kills the linear term by [binomial expansion](UnitBinomial.lean)
and leaves [a tail of order at least `2a`](ModulusTail.lean). The
[bounded predicate](UnitOrder.lean) records agreement below a variable
order. [Iterate the argument](ModulusPeriod.lean) to reach any cutoff.

For packed series [only the origin](WordHead.lean) occurs in the
first degree block. Consequently [`q^t` is a period](WordPeriod.lean)
as soon as `d < 2^t`, independently of the number of variables.
When `q = p^k` and `p ∤ m`, [invert `m` modulo this period](../../AnalyticNumberTheory/ModularArithmetic/PowerRecovery.lean)
and [recover the original series](CoprimePower.lean) from its `m`-th
power. If that power is a degree dilation, [`word_dilation_root`](WordRoot.lean)
constructs a witness for the root. There is also a [family version](WordFamilyDilation.lean).

Let `D` multiply degree `j` by `p^j` and put `T(A) = A(zX)^s`.
[Rescaling](WordRescale.lean) by any coefficient [preserves products](RescaleProduct.lean).
The [twist](WordTwist.lean) commutes with `D`. Its [orbit and norm](TwistOrbit.lean)
use [iteration with a fixed parameter](../../Foundations/Iteration.lean).
Two useful consequences follow.

* Given `A = T(A) D(W)`, [propagate the equation](TwistStep.lean)
  by [bounded induction](TwistIteration.lean). [Multiply the rows](WordFactorProduct.lean)
  to obtain a dilation of `A^m` if the norm is one. [`word_twist_root`](TwistRoot.lean)
  computes the resulting dilation witness for `A` when `p ∤ m`.
* The norm [preserves products](TwistNormProduct.lean) and takes
  [fixed factors](TwistNormFixed.lean) to ordinary powers. When
  `T^m(A) = A`, the [norm is fixed](TwistCycle.lean). Invariance
  passes to [normalized inverses](TwistInverse.lean) and to
  [roots of order prime to `p`](TwistFixedRoot.lean). In particular
  [a normalized root of a cyclic norm](TwistNormRoot.lean) is fixed.

The initial coefficient can be checked separately for
[products](ConstantCoefficient.lean), [sums](SumConstant.lean) and
[Taylor evaluations](TaylorConstant.lean).

## Computing twists and extracting a residue class

For a twist `T(A) = A(zX)^s`, [composition of rescalings](RescaleComposition.lean),
[rescaling by the unit](RescaleIdentity.lean) and
[compatibility with powers](RescalePower.lean) give the
[iterate formula](TwistComposition.lean) `T^i(A) = A(z^i X)^(s^i)`.
Use [PowerPeriod](PowerPeriod.lean) to reduce an exponent.
[TwistPeriod](TwistPeriod.lean) closes an orbit when the coefficient
and exponent have the required periods. [TwistLift](TwistLift.lean)
computes a valid natural exponent, and [TwistPrecision](TwistPrecision.lean)
reduces it back to coefficient precision.

Choose the coefficient using [PrimeCharacter](PrimeCharacter.lean)
for a scalar seed or [LiftCharacter](LiftCharacter.lean) for an inverse
norm congruence. The latter uses [scalar powers](ScalarCharacter.lean),
[reduction of scalars](CoefficientRemainder.lean), [nilpotence](ScalarNilpotence.lean),
[modulus errors](ModulusError.lean), [principal units](NilpotentUnit.lean),
[coefficient lifting](CoefficientLift.lean) and the
[period of an inverse pair](InverseCharacter.lean).
[TwistSeeds](TwistSeeds.lean) supplies the [twist equations](TwistEquations.lean).
For computations in an extension, [JetMapSupport](JetMapSupport.lean)
and [UnitSeries](UnitSeries.lean) transport normalized series.
[DilationDescent](DilationDescent.lean) and [TwistDescent](TwistDescent.lean)
return a dilation along a scalar-compatible retraction.

Use [SeparationLift](SeparationLift.lean) to lift witnesses for the
invertibility of `1 − z^i`. [CharacterProjection](CharacterProjection.lean)
and [ShiftedCharacter](ShiftedCharacter.lean) evaluate the corresponding
geometric sum. [LinearTwist](LinearTwist.lean) and [TwistSum](TwistSum.lean)
apply it entrywise. [TwistProjection](TwistProjection.lean) gives the
orbit length times the [degree filter](DegreeClass.lean).
[SeedProjection](SeedProjection.lean) specializes this to the class `p+1`.

## Controlling a norm by its Euler derivative

The [Euler operator](EulerOperator.lean) multiplies a coefficient
by its total degree. Its [product rule](EulerProduct.lean) works on
supported jets. [LogEuler](LogEuler.lean) expresses `δA = A U` and
rescales it. [LogProduct](LogProduct.lean) and [LogPower](LogPower.lean)
give the rules for multiplying and taking powers.
[LogOrbit](LogOrbit.lean) computes the derivative of an iterate.
[LogNorm](LogNorm.lean) turns the product into a sum of linear twists.

[OppositeScale](OppositeScale.lean) and [LogResidual](LogResidual.lean)
cancel that sum against the contribution from a correction.
[EulerSeeds](EulerSeeds.lean) uses the two computed characters.
[TwistFactor](TwistFactor.lean) and [TwistCorrection](TwistCorrection.lean)
reduce the desired dilation to a dilation of the residual norm.
For the arithmetic at twice the degree cutoff see
[DegreeAnnihilation](../../AnalyticNumberTheory/ModularArithmetic/DegreeAnnihilation.lean).

[EulerOrderExponential](EulerOrderExponential.lean) and
[EulerClearedExponential](EulerClearedExponential.lean) compute the
logarithmic Euler derivative of a finite exponential and its inverse.
[EulerDerivativeWeights](EulerDerivativeWeights.lean) identifies the
diagonal weights and proves cancellation.
[EulerQuadraticTerm](EulerQuadraticTerm.lean) evaluates the quadratic correction.

[EulerProductDivisibility](EulerProductDivisibility.lean) turns the
prime or quadratic Euler test into divisibility by `p^j` at every
degree `j` of the product of two series. In the quadratic case the
test can take place in a split extension. The divisibility conclusion
holds in the base algebra.

[SquareTwistIndex](SquareTwistIndex.lean) uses the projected slopes
and an integral twist in an extension to prove index divisibility
in the base. It suffices to factor the corrected series at one
word variable. Its pure powers recover each coefficient.

## Checking weighted identities on all linear forms

To prove a weighted identity uniformly on linear forms, use
[`taylor_weights`](TaylorWeights.lean). The two Taylor expansions
can have different degree weights. One has a fixed multiplier on
the output, the other a multiplier on the argument. Check the
resulting coefficient equations before substituting the form.

* [Homogeneity](WordHomogeneous.lean) specifies the degree exactly.
  [Monomials and linear forms](HomogeneousForms.lean) have degree one
  under the stated index conditions. [Order](LinearOrder.lean) follows.
  [Convolution](HomogeneousProduct.lean) adds degrees on supported
  inputs. [Powers](HomogeneousPower.lean) of a supported linear form
  therefore have degree equal to the exponent. This is why a weight
  on total degree acts on the entire power by one scalar.
* [Addition](TaylorAdd.lean), [coefficient actions](TaylorAction.lean),
  [multiplication](TaylorProduct.lean) and [order bounds](TaylorOrder.lean)
  work directly on Taylor evaluations. [Shifting](TaylorShift.lean) and
  [selecting a monomial](TaylorSingle.lean) account for the last index
  dropped by truncation. [The linear and quadratic terms](TaylorLinearQuadratic.lean)
  give an explicit coefficient list for `c Z f(Z) + H Z²`.
* [Degree projections](DegreeClassActions.lean) commute with sums
  and coefficient actions. A homogeneous factor [shifts the selected
  class](DegreeClassShift.lean). [Unit action](UnitAction.lean) keeps
  track of when multiplication by the unit returns the same code.

For derivatives use [Euler actions](EulerActions.lean), [sums](EulerSums.lean),
[the power rule](EulerPower.lean) and [linear inputs](EulerLinear.lean).
[Euler differentiation of a Taylor series](EulerTaylor.lean) and
[the logarithmic recurrence](TaylorLog.lean) give a derivative
equation after substitution. [Scalar residues](ScaleResidue.lean)
and [scalar maps](ScalarMap.lean) control the scalar operations.
[Mapping Euler equations](EulerMap.lean) and [transport of a projected
pair](SlopeMatch.lean) allow the integral twist relation to be
checked in an extension.

## Evaluating a univariate jet on many inputs

[`evalJet`](JetEvaluation.lean) reads coefficients through degree
`d` from a table and evaluates at an argument of output length `N`.
For [products and powers](EvaluationProduct.lean) and
[monomials](EvaluationMonomial.lean) supply an order bound `a` on the
argument with `N ≤ a(d+1)`. This discards the omitted tail.
[Linearity](EvaluationLinear.lean) and [change of coefficient
algebra](EvaluationMap.lean) require no order bound.
[Vanishing and the linear term](EvaluationOrder.lean) handle arbitrary
jet codes, including the unit multiplication in a first power.
For a positive-order argument, [a truncated monomial](EvaluationTruncatedPower.lean)
with unit coefficient gives the corresponding power even above
the cutoff. If two such arguments agree through degree `j`, then
[powers of exponent at least two](PowerPrefix.lean) and more generally
[substitutions of order at least two](EvaluationPrefix.lean) agree
through degree `j+1`. [Reassemble the tangent](LinearTail.lean)
after proving the equality in higher degrees. [Natural dilation](JetDilationEvaluation.lean)
commutes with univariate substitution for arbitrary input codes.

For a supported homogeneous linear form the [degree of an
address](EvaluationDegree.lean) selects one input coefficient.
[The entry formula](EvaluationEntry.lean) reads that coefficient
times the corresponding entry of the same power of the form.

* [Univariate rescaling](JetRescale.lean) uses either natural scalars
  or coefficients of the algebra. The coefficient version preserves
  [sums and zero](JetRescaleLinear.lean) and commutes with
  [constant actions](JetRescaleAction.lean). [Rescaling a sum](RescaleSum.lean)
  and homogeneity give the [natural dilation](EvaluationDilation.lean)
  and [coefficient rescaling](EvaluationRescale.lean) laws. A multiplier
  of the [argument](EvaluationArgument.lean) can be included in the table.
* [Twist evaluation](EvaluationTwist.lean) lifts one integral relation
  to all such forms. [Initial values](JetRescaleInitial.lean),
  [division by unit series](UnitQuotient.lean) and the
  [quotient by a twist](TwistQuotient.lean) compute the candidate
  factor before testing divisibility.
* The [Frobenius solution](FrobeniusMonomial.lean) on a linear monomial
  [evaluates](EvaluationFrobenius.lean) to the solution on the rescaled
  argument. [Halving a prefix](HalfPrefix.lean) in odd characteristic
  gives the [quadratic weight after substitution](EvaluationHalf.lean).

For an input of order at least `a`, [rescale with an offset](ShiftRescale.lean)
by multiplying degree `j ≥ a` by `X^(j−a)`. At offset one this
operation [commutes with substitution](ShiftRescaleEvaluation.lean)
on a positive-order argument, even when `X` is a zero divisor.
The [initial coefficient](ShiftRescaleInitial.lean) is preserved for
a natural multiple of the unit. For `g = Pz + H` with `H` of order
at least `m ≥ 1` and `P J + X^(m−1) = 0`, [compute the tail](OffsetRescaleTail.lean)
`Eⱼ = J X^(j−m) Hⱼ` in degrees `j ≥ m`, setting earlier terms
to zero. If `J Hₘ = 1` and the remainder starts in degree `m+I`,
[extract the leading term](OffsetRescaleLeading.lean) to obtain
`E = z^m + X^I W`. The [split identity](ShiftRescaleSplit.lean)
turns `T(Pz) = g(T)` into `P A = P E(A) + A(Pz)` for the shifted
rescaling `A` of a positive-order series `T`.

[Select a degree class](CongruencePart.lean) in a univariate series
by retaining exactly the entries in degrees `j ≡ a mod m`. This preserves
order bounds and keeps the linear coefficient when `a = 1`. Selected
coefficient codes pass through unchanged.

## Changing a formal coordinate

If `T` is supported in class one, its [powers](CongruenceSupport.lean)
have the expected degree classes. Consequently
[selecting any class after substitution](CongruenceEvaluation.lean)
is the same as selecting that class in the outer series first.
[Rescaling the variable](RescaleEvaluation.lean) also commutes with
substitution and acts on the inner series. Selection preserves
[scalar actions](CongruenceAction.lean), [finite sums](CongruenceSum.lean)
and [divisibility](CongruenceDivisibility.lean). It
[fixes a constructed sequence](CongruenceFixed.lean) already
supported in the chosen class.

[Taylor composition](EvaluationComposition.lean) allows any
coefficient program and term count. If `Z` vanishes to order `a`
and `N ≤ a(d+1)`, keeping the intermediate jet through degree `d`
suffices for substitution at length `N`, even for an empty sum.

To pass from `Y` to `T = H(Y)` with [generator](CoordinateGenerator.lean)
`H = X − E` and `E` of order at
least two, compute [the inverse iteration](InverseIteration.lean)
`V₀ = 0`, `Vᵢ₊₁ = X + E(Vᵢ)`. [Substitution by E](SubstitutionPrefix.lean)
gains one coefficient of agreement, so [evaluating V_d at T](InverseEvaluation.lean)
recovers `Y` through degree `d`. [Composition](EvaluationComposition.lean)
then [transports an action](CoordinateSubstitution.lean) `Y(Pz) = f(Y)` to the outer polynomial
`H(f(V_d))` in the [selected coordinate](FilteredCoordinate.lean).
The unit must fix the original table.

For a [rescaling equation](CongruenceRescale.lean) with modulus
`I ≥ 2`, the [only selected powers](CongruenceTerms.lean) below `2I+1` are `1` and `I+1`.
[Split off these two terms](TwoTerms.lean) after adding zero to
normalize raw coefficient codes. This operation
[preserves evaluation](EvaluationNormalize.lean).
If the tangent of `T` is `p` times the unit, the [degree-one row](EvaluationTangent.lean)
determines the [linear action](EvaluationLinearTerm.lean) on that multiple. When
[every coefficient is divisible by p](JetDivisibility.lean),
[replace the linear term](RescaleTangent.lean) by `Pz` after evaluation.

### Recovering a filtered coordinate from one symmetry

If `Y(Z z) = g(Y(z))`, [iterate the substitution](RescaleIteration.lean)
to obtain the action of every power of `Z`. More generally,
[compose two actions](ActionComposition.lean) to multiply their speeds.
[Character averaging](CharacterAverage.lean)
selects one degree class, multiplied by the order of `Z`. The
[orbit polynomial](OrbitAverage.lean) computes the same sum before
substitution. An inverse of the order gives the
[projection](OrbitProjection.lean). [Prime and square seeds](OrbitSeed.lean)
supply the required inverse and separation from the twist data.

For class one, [remove the constant](EvaluationConstant.lean) and
[replace the linear term](CoordinateTangent.lean) after evaluation.
[Opposite coefficients](EvaluationOpposite.lean) express the
[normalized coordinate](CoordinateNormalization.lean) as `z − E(z)`
with `E` of order at least two. [OrbitCoordinate](OrbitCoordinate.lean)
combines these steps.

If the symmetry is only available in an extension, [map the selected
class](CongruenceMap.lean), then use a [linear retraction](LinearRetraction.lean).
[LinearConvolution](LinearConvolution.lean) returns products in which
only the right factor comes from the base. [LinearWordRescale](LinearWordRescale.lean)
allows the left factor to be an arbitrary word table in the extension
and the product to be rescaled by the image of a base parameter.
[BalancedProduct](BalancedProduct.lean) transfers the complementary
powers of a scalar to a word table and recovers the top coefficients.
[WeightedPrefactor](WeightedPrefactor.lean) combines the dilated tables
in a family of products and includes one extra table with weight one.

[ResidualRescale](ResidualRescale.lean) constructs the residual table
before a change of scale. With equal multiplicities, one univariate
rescaling identity determines the entire product of linear substitutions.

[MapRescaledSeries](MapRescaledSeries.lean) transports an inverse pair
and a rescaling identity for a scalar power series through a coefficient
homomorphism that preserves natural scaling.

[MatrixTaylorOrder](MatrixTaylorOrder.lean) applies one Taylor program
to each row of a matrix and records support and order for all rows.
[ObservedTaylor](ObservedTaylor.lean) preserves the two zero blocks
when taking a weighted sum and applying an additive reduction.

[ExactQuotient](ExactQuotient.lean) recovers normalized coefficient
vectors by exact division. [DegreeQuotient](DegreeQuotient.lean)
packs the quotients for each degree into a single word table.
[Redilation](Redilation.lean) recovers the original supported series.
[DivisibleDilation](DivisibleDilation.lean) proves the converse under
the precision bound, and [UnivariateDivision](UnivariateDivision.lean)
does the same calculation with a single index.

[EulerDivisibility](EulerDivisibility.lean) gives the degree divisibility
test when the Euler derivative vanishes at double precision.
[EulerDilation](EulerDilation.lean) applies the test to a twisted norm.

[QuotientFactor](QuotientFactor.lean) recovers a dilated factor
when multiplication by a supported inverse gives a product
divisible by the clearing power in each degree.

[EvaluationWeights](EvaluationWeights.lean) shows that weighting
coefficients by index before a linear substitution agrees with
weighting by total degree afterwards. [EvaluationDivisibility](EvaluationDivisibility.lean)
transfers an index divisibility test to every supported linear form.

[MatrixQuotient](MatrixQuotient.lean) computes the degree quotients
for the evaluation of one series on each row of a matrix.

[MapIndexDivisibility](MapIndexDivisibility.lean) transports
divisibility of normalized series through a change of coefficients
that preserves natural scaling.

[UnitReduction](UnitReduction.lean) identifies multiplication by the
unit with scaling by one when that identity holds on coefficients.
[IntegralTwist](IntegralTwist.lean) computes a witness from exact
quotients and proves the converse under a precision bound.

[WordVariable](WordVariable.lean) evaluates a normalized series at
one packed variable and recovers the coefficient of each pure power.
[VariableDivisibility](VariableDivisibility.lean) uses these addresses
to recover index divisibility from divisibility by total degree.

[CoordinateScalarMap](CoordinateScalarMap.lean) derives preservation of natural scalar actions on packed residue vectors from preservation of zero and addition.
[TwistSubstitution](TwistSubstitution.lean) evaluates the computed integral twist witness after a change of coefficient algebra.

[QuadraticTaylorResidue](QuadraticTaylorResidue.lean) identifies the action of a cleared quadratic Taylor sum on a power of a root with the action of its rational residue at arbitrary precision.

[RationalWordSliceFourier](RationalWordSliceFourier.lean) recovers
a slice from phase or vector averages and from prime-period Fourier
reads. The channel data may vary with the word.

[RationalWordSliceTrace](RationalWordSliceTrace.lean) derives a
homogeneous slice from a trace of a coordinate sum with scalar,
vector or matrix input. It allows any positive trace denominator
coprime to the residue characteristic.

[RationalWordSlice](RationalWordSlice.lean) handles the constant term
and supplies a zero prefactor whenever a homogeneous slice vanishes.
[RationalWordSliceAverage](RationalWordSliceAverage.lean) combines
weighted and normalized sample families into a single integral
prefactor shared by all words of a nonzero slice.

[RationalWordOrder](RationalWordOrder.lean) bounds the first possible packed coefficient of a rational prefactor times a power and proves vanishing for the all-zero prefactor.

[RationalWordCombination](RationalWordCombination.lean) proves that packing a weighted table agrees with the weighted sum of the packed tables. [RationalWordLinear](RationalWordLinear.lean) combines the resulting word reads with a common right factor and a common denominator.

[RationalWordAverage](RationalWordAverage.lean) moves a common divisor of a sum inside the weights, independently of the divisor attached to each word.

[RationalTraceScaling](RationalTraceScaling.lean) proves scalar linearity and integrality of the normalized trace. [RationalTraceWeights](RationalTraceWeights.lean) takes an integral matrix of coordinates to an integral list of trace weights for any positive unit divisor.

[RationalTraceSum](RationalTraceSum.lean) takes one normalized trace after a coordinatewise sum. [RationalTraceWords](RationalTraceWords.lean) combines vector weights scaled by rational word reads, preserving the common normalization.

[RationalTraceExpansion](RationalTraceExpansion.lean) expands the trace as a weighted sum with one repeated coordinate. [RationalCoordinatePrefactor](RationalCoordinatePrefactor.lean) builds a single integral prefactor when every coordinate starts with a different one.

[RationalTraceFamily](RationalTraceFamily.lean) applies the coordinate calculation to any finite family of matrices.

[RationalProductRows](RationalProductRows.lean) applies a fixed algebra
element to every vector coefficient and groups the outputs by coordinate.
It preserves integrality at a prime, including for cyclic basis elements.

[RationalPhaseRows](RationalPhaseRows.lean) proves that cyclic shifts
permute whole prefactor rows, using [equality of constructed rows](../../Analysis/Polynomials/Elimination/Vandermonde/RationalTableRows.lean).
[RationalPhaseWords](RationalPhaseWords.lean) transports every
coordinate word read from the unshifted matrix to any cyclic phase.

[RationalWordReadVector](RationalWordReadVector.lean) computes a vector
of coefficient reads. [RationalPhaseFamily](RationalPhaseFamily.lean)
applies a separate exponent to each sample.
[RationalPhaseAverage](RationalPhaseAverage.lean) constructs one
prime-integral scalar prefactor for the normalized trace average.

[RationalPhaseOrbit](RationalPhaseOrbit.lean) uses
[cyclic reindexing](../../Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalCyclicShift.lean)
to prove that a complete cycle of phases has zero trace.

[RationalPhaseFrequency](RationalPhaseFrequency.lean) evaluates the
sum of phase traces at zero and at each unit frequency using
[reindexing by multiplication](../../Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalUnitPermutation.lean).

[RationalPhaseKernel](RationalPhaseKernel.lean) evaluates the prime-length
character kernel. [RationalPhaseSum](RationalPhaseSum.lean) moves a phase
through a coordinate sum. [RationalPhaseTransform](RationalPhaseTransform.lean)
uses that rule to shift frequencies in a cyclic Fourier transform.
[RationalPhaseInversion](RationalPhaseInversion.lean) recovers the
normalized trace of the selected input vector from the transform values.

[RationalFourierPrefactor](RationalFourierPrefactor.lean) computes a
single integral prefactor for the selected trace when each frequency
has a vector prefactor for the same power of the right factor.

[Translation of rational traces](RationalTraceTranslation.lean) cancels a common
offset on all live coordinates. [Cyclic trace comparison](RationalCyclotomicTrace.lean)
tests the difference against its value at zero. Every phase has the same trace on
the two inputs when they differ by a multiple of the all-ones vector.

[Cyclotomic Fourier inversion](RationalCyclotomicFourier.lean) needs only equality
modulo the all-ones vector at each frequency. The constant difference may depend
on the frequency and the word. [Fourier comparison](RationalFourierComparison.lean)
derives this condition from exact coordinate reads.

[Basis expansion](../FiniteAlgebra/RationalBasisExpansion.lean) and
[basis sums](RationalBasisSums.lean) write a rational product as the
sum of scaled basis actions. [Weighted phases](RationalWeightedPhase.lean)
use this formula to absorb a fixed cyclic vector multiplier into one
integral prefactor for the trace of every word.

[Vector families](RationalVectorFamily.lean) use an independent integral cyclic multiplier for each sample. [Vector averages](RationalVectorAverage.lean) take their trace and normalize by a common divisor. [Phase weights](RationalPhaseWeights.lean) recover ordinary phase averages as the basis vector case.

[Substitution](LinearEvaluation.lean) descends because all powers of
the argument lie in the image of the forward map. [OrbitDescent](OrbitDescent.lean)
applies the normalization after returning to the base algebra.

### Reading the first surviving term

* [Products and powers](PowerLeading.lean) at the sum of the order
  bounds give [the first possible coefficient of a substitution](EvaluationLeading.lean).
  An [outer generator](GeneratorLeading.lean) tangent to one preserves
  that row. Use [both substitutions](ChangeLeading.lean) together with
  [the inverse tangent](InverseTangent.lean) to
  [test the original polynomial after a map](CoordinateMapLeading.lean).
* The [offset calculation](OffsetRescaleCoefficient.lean) keeps the
  actual leading coefficient. [After projection](MapLeadingUnit.lean),
  an inverse of any lift of its image suffices. An invisible monomial
  needs no coefficient test.
* [Scalar units](ScalarUnits.lean) turn modular inverses into inverse
  pairs in a coefficient system. [Signed powers](SignedPower.lean)
  realize the association `P J + X^I = 0`. For a binomial of degree
  `2I`, [squaring the multiplier](OppositeSquare.lean) uses the two
  opposite squares of the inverse pair.
This works even if multiplication by `p` has a nontrivial kernel.

## Taylor coefficients and derivatives

[Binomial convolution](BinomialConvolution.lean) is the product rule
for derivatives at zero. [Factorial scaling](FactorialConvolution.lean)
sends a Cauchy product to this convolution without inverting any
integers. See [Divided powers](../DividedPowers/README.md) for a
simultaneous differential system computed this way.
In the reverse direction [degree weights](JetWeights.lean) can take
derivative tables to ordinary coefficients when the weights satisfy
the [product comparison](../DividedPowers/WeightHom.lean).
A homomorphism carries [binomial products](BinomialMap.lean) to
products. For [arbitrary weights](JetWeightsMap.lean), check
normalization under scaling by one on each side.

[Additive inverses](ActionInverse.lean) of coefficient actions use the
natural scalar `q−1`. This works even when the input codes need reduction.
For raw derivatives, use [linearity](BinomialLinear.lean),
[commutativity](BinomialComm.lean), the
[degree-zero test](BinomialInitial.lean) and the [Leibniz rule](BinomialLeibniz.lean).
To reassociate three factors, [restrict both sums](BoundedTriangles.lean)
to the triangle, [count two disjoint choices](../../Combinatorics/BinomialDisjoint.lean)
and [interchange the first two factors](BinomialAssociativity.lean).
[BinomialProduct](BinomialProduct.lean) gives full associativity.

If the degree `m` binomial square of `q` is `qₘ₊₁ + qₘ`,
[compute the first five terms after `q₀`](BinomialSquareTerms.lean) by subtraction.
The formulas work in positive characteristic as well.

To recover `X` from `Y` on `X + X³ = Y² + aXY`, use
[CubicIteration](CubicIteration.lean) and [CubicEvaluation](CubicEvaluation.lean).
[Every iterate starts at zero](CubicInitial.lean), and
[evaluation is reduced](EvaluationFixed.lean) for arbitrary input jets.
Substituting a jet of positive order [detects the reduced constant
term](EvaluationInitial.lean) of the outer polynomial.
[Product prefixes](JetProductPrefix.lean) give each
[step](CubicPrefix.lean) one extra degree of agreement when both
coordinates have zero constant term. [Substitution](CubicSubstitution.lean)
commutes with the step at the indicated cutoff.
[CubicCoefficients](CubicCoefficients.lean) evaluates the same step
on two columns of one table.

[Taylor evaluation](TaylorEvaluation.lean) evaluates a finite coefficient
program at a jet, with separate bounds for the polynomial and the
argument. [Dilation](TaylorDilation.lean) moves a scalar on the
argument to its powers on the coefficients. [Scaling by the modulus](ModularScale.lean)
annihilates the whole jet in a modular coefficient system.

## Counting repeated monomials

`evalOccurrences` adds one monomial per index. The address and the
coefficient each have an evaluation program. For two lists of lengths
`m` and `k`, `eval_product` puts a pair `(i,j)` at `i*k+j`. If two
choices of labels yield the same monomial, the square includes both
mixed orders. The right factor varies fastest. A source enumeration
whose left factor varies fastest can use commutativity before expansion.

## Multivariate coefficients

[Support](Support.lean) and [SupportPower](SupportPower.lean) prove that
a table vanishing outside an allowed set keeps that property under
products and powers when the set contains zero and is closed under
addition below the precision. The test for membership is a primitive
recursive program with parameters.

[NormalizedWordRead](NormalizedWordRead.lean) reads a top-degree coordinate
after multiplying by the degree factor and transports it across equal series.

[WordIndex](WordIndex.lean) assigns the exponent word `e` of total
degree `k` the position `B*k + e`, where `B = (d+1)^U` for `U` variables
and degree limit `d`. Use [KroneckerDegrees](../../Foundations/KroneckerDegrees.lean)
to check a word. [WordSupport](WordSupport.lean) proves closure of this
index test. [WordOrder](WordOrder.lean) converts vanishing in low total
degrees into vanishing on an initial segment of the table.

Keep the two storage conventions separate. A raw table stores a vector
at the exponent word alone. `wordTable` packs it into degree blocks
and sets invalid slots to zero. `wordProjection` recovers raw entries
by computing their total degree. A supported table round-trips at
each bounded position. Equality of the entire code also requires the
sequence representation at the prescribed length.

## Why a triangular sum can be a product

Suppose the terms of two families at outer index `i` vanish in degrees
below `a*i`. The product at indices `i,j` vanishes below `a*(i+j)`.
If `N ≤ a*(m+1)`, every pair omitted by the cutoff `i+j ≤ m` vanishes
through degree `N-1`. Thus the triangular sum agrees at all stored
coefficients with the product of the two sums through `m`.
[GradedProduct](GradedProduct.lean) states this as `jet_triangle_product`.
The bound includes equality because the last stored degree is strictly
less than `N`.

## The first nonlinear coefficient at speed p

If a series T has tangent p and support in the class of one modulo
I, use [CongruenceRow](CongruenceRow.lean) to read the first
possible nonlinear row of `T(pz) = G(T(z))`.
[ScalarGap](ScalarGap.lean) gives `p^m T_m = p^m G_m + p T_m` for
`m = I+1`. For p-divisible T and m below the precision exponent,
[CoefficientTest](CoefficientTest.lean) and
[ScalarCoefficient](ScalarCoefficient.lean) test a proposed residue
using only T.

When the input was obtained by clearing a derivative, use
[WeightedInput](WeightedInput.lean) to extract the unit factor
and [InputDivisibility](InputDivisibility.lean) to multiply by the
complementary power. [RawScalarInput](RawScalarInput.lean) combines
these operations. At m = p² specialization gives
[PrimeSquareInput](PrimeSquareInput.lean). A [change of multiplier](DivisibleShift.lean)
then removes the factorial in [PrimeSquareResidue](PrimeSquareResidue.lean).

[EvaluationOrigin](EvaluationOrigin.lean) reads the constant of an
ordinary substitution. The outer degree bound and the length of the
output may be chosen independently.

[MonomialScale](MonomialScale.lean) and [MonomialRescale](MonomialRescale.lean)
compute a monomial power with a scalar multiplier and the action of a
change of variable on a monomial. [EvenMonomialSum](EvenMonomialSum.lean)
and [EvenMonomialRead](EvenMonomialRead.lean) read the quadratic
exponential one row at a time. [RescaleProducts](RescaleProducts.lean)
moves rescaling through products and powers.

[FilteredDilation](FilteredDilation.lean) recovers a dilation witness
before a filtered coordinate change, including the power lost by
shifting. [TwistQuotientFactor](TwistQuotientFactor.lean) reduces
the twist quotient to a power of a single factor when the exponents
are inverse modulo the period of a principal unit.

[JetMapDilation](JetMapDilation.lean) transports dilation
witnesses after normalizing the source. [JetMapRescale](JetMapRescale.lean)
and [MonomialScaleMap](MonomialScaleMap.lean) transport changes of
variable and scaled powers of monomials.

[JetRescaleIteration](JetRescaleIteration.lean) commutes rescaling
and dilation. [FactorIteration](FactorIteration.lean) computes the
successive factors in [RescaleFactorPower](RescaleFactorPower.lean).
[TwistLiftInverse](TwistLiftInverse.lean) lifts a single modular
inverse to the precision required by [LiftedTwistFactor](LiftedTwistFactor.lean).

[MixedNorm](MixedNorm.lean) computes the norm and the product lm
on the lattice of speeds l + mα. [MixedSpeedInitial](MixedSpeedInitial.lean)
identifies the boundary values and the product (1 + α)α.

## Sparse differential equations

[CongruenceStep](CongruenceStep.lean) projects a derivative recurrence,
shifting the selected residue class by one. When B is supported in
degrees divisible by I, [EvaluationClassZero](EvaluationClassZero.lean)
computes the first positive coefficient of B(T) from the tangent of T.
[VelocityLeading](VelocityLeading.lean) applies this to T′ = p B(T).
[VelocityTest](VelocityTest.lean) uses a scalar test at row I+1 to
show that the top digit of the first correction vanishes after scaling.

[LogWeightRows](LogWeightRows.lean) gives two successive primitives
coefficient by coefficient. Its first input includes the desired sign.
Its second input omits the factor p at index one. The corresponding
[scalar choices](../../AnalyticNumberTheory/ArithmeticFunctions/Factorization/LogWeightScalars.lean)
are independent of the coefficient algebra.

## Euler differentiation and logarithmic sums

[JetEuler](JetEuler.lean) multiplies the coefficient at j by j.
It respects the [product rule](JetEulerProduct.lean),
[powers](JetEulerPower.lean), [monomials](JetEulerMonomial.lean)
and [rescaling](JetEulerRescale.lean). Use
[JetEulerDilation](JetEulerDilation.lean) for the second derivative
in the form E(E−1). [LogSecondTarget](LogSecondTarget.lean) reads
the matching row of a rescaled series multiplied by (Xz)².

For an inverse series supported in degrees divisible by I, use
[ClassZeroInverse](ClassZeroInverse.lean). The
[first possible term](CongruenceLeading.lean) of a product only
uses the inverse's constant term. [CongruencePeriod](CongruencePeriod.lean)
transports the period and [CongruencePowers](CongruencePowers.lean)
tracks the support of powers. [DegreeClassProduct](DegreeClassProduct.lean)
moves the filter across a shift in the coefficient index.
[EvaluationIdentities](EvaluationIdentities.lean) evaluates both
inverse and signed product equations at series vanishing at zero.

The finite logarithm uses two integrations. Start with the
[three finite sums](LogWeightSums.lean) and the
[rectangular sum rule](JetEulerRectangle.lean).
[LogWeightInner](LogWeightInner.lean) and [LogWeightEuler](LogWeightEuler.lean)
give the differentiated sums. To replace sparse terms by an
evaluation, use [SparseEvaluation](SparseEvaluation.lean),
[SumActionScale](SumActionScale.lean) and
[RightProductCongruence](RightProductCongruence.lean).
[RootPowerAction](RootPowerAction.lean) and
[RootPowerOffset](RootPowerOffset.lean) implement the substitution
X^I = pU in [LogWeightRescale](LogWeightRescale.lean).

[LogDifferentialLaw](LogDifferentialLaw.lean) only requires the
inverse coefficients strictly below degree d.
[LogDifferentialProduct](LogDifferentialProduct.lean) explains
why the Euler factor makes this enough for
[LogOuterVelocity](LogOuterVelocity.lean).
[ShiftDilationAction](ShiftDilationAction.lean) restores the
generator after a shifted substitution.
[JetDilationSum](JetDilationSum.lean) and
[LogWeightDilation](LogWeightDilation.lean) move the dilation through
the sums. [JetMapInitial](JetMapInitial.lean) isolates an initial term
under projection. [LogWeightProjection](LogWeightProjection.lean) applies
it twice, and [LogWeightLeading](LogWeightLeading.lean) clears the first
denominator before reduction.

### Ramified logarithms

The replacement for X^I = pU is ρ = X^I with ρ² = pU.
[QuadraticRootPower](QuadraticRootPower.lean),
[QuadraticWeightProduct](QuadraticWeightProduct.lean) and
[QuadraticWeightShift](QuadraticWeightShift.lean) move powers of p
into the two factors in [QuadraticIntegration](QuadraticIntegration.lean).
[RamifiedLogWeights](RamifiedLogWeights.lean) specializes the exponents.
[RamifiedLogSums](RamifiedLogSums.lean) assembles the finite primitives.
Use [JetEulerSumAction](JetEulerSumAction.lean) for the summand actions
and [RamifiedLogEuler](RamifiedLogEuler.lean) for the outer derivative.
[RamifiedInnerEuler](RamifiedInnerEuler.lean) handles the inner one.

The inverse velocity needs one replacement. The first power row in
[ParameterFirstPower](ParameterFirstPower.lean) and the cleared identity
in [VelocityShift](VelocityShift.lean) determine the exceptional quotient.
[QuadraticDifferential](QuadraticDifferential.lean) supplies the corrected
[coefficient law](RamifiedDifferentialLaw.lean).
[RamifiedDifferentialProduct](RamifiedDifferentialProduct.lean)
uses it strictly below the truncation. Read the first positive row
with [CongruenceZeroLeading](CongruenceZeroLeading.lean) and
[CongruenceZeroTangent](CongruenceZeroTangent.lean).

For the reduction, [JetMapPair](JetMapPair.lean) keeps two consecutive
indices. [RamifiedLogProjection](RamifiedLogProjection.lean) identifies
them in the flattened double sum and [RamifiedLogOff](RamifiedLogOff.lean)
kills the other terms. [RamifiedOuterInitial](RamifiedOuterInitial.lean)
and [InverseScalarAction](InverseScalarAction.lean) evaluate the weights.
[RamifiedLogPair](RamifiedLogPair.lean) identifies the two remaining powers.
[RamifiedLogShort](RamifiedLogShort.lean) treats lengths at most p+1.

[ActionSquare](ActionSquare.lean), [FrobeniusSquare](FrobeniusSquare.lean)
and [LinearFrobeniusLeading](LinearFrobeniusLeading.lean) identify the
correction using the square of Y−Yᵖ. For changing only the quadratic
coefficient use [JetEulerDilationMonomial](JetEulerDilationMonomial.lean).
[PrimeScalarTwist](PrimeScalarTwist.lean) handles the inverse-square
weight of a lifted scalar speed.

## Prime rows and scalar generators

[BinomialPrimeRow](BinomialPrimeRow.lean) isolates the endpoint of a
prime row when the first factor has zero constant term. It computes
the quotient of the mixed terms by p before passing to coefficients.

[ScalarSeparation](ScalarSeparation.lean) turns the lower order bound
for a residue modulo p into exact separators for powers of its lift
at every precision. [NumeralSeparation](NumeralSeparation.lean) checks
the bound for a fixed pair of numerals and applies it to 3 modulo 7.

[PrimitiveScalarLift](PrimitiveScalarLift.lean) computes a scalar of
maximal order at any prime. For general coefficients,
[ScaledResidues](ScaledResidues.lean) gives arithmetic modulo a factor of the precision. [TwoDigitEvaluation](TwoDigitEvaluation.lean) applies this to a pair of field digits.
[QuadraticAction](QuadraticAction.lean) reduces multiplicativity to a single comparison on the square of the second basis vector.
[QuadraticRelation](QuadraticRelation.lean) checks that comparison for a square root of −c. [QuadraticEvaluation](QuadraticEvaluation.lean) then evaluates products and arbitrary powers modulo p.
[QuadraticSeparation](QuadraticSeparation.lean) transports the inverse of 1 − x and proves the full primitive-residue test for an evaluated generator.
[QuadraticNormSeed](QuadraticNormSeed.lean) computes the corrected inverse norm. [QuadraticSeeds](QuadraticSeeds.lean) supplies both tests for the same positive digits of a generator.
[ResidueError](ResidueError.lean) turns equality after scaling by t into an explicit multiple of p for coordinate algebras modulo tp.
[ScaledSeeds](ScaledSeeds.lean) applies this to the separation and inverse norm tests at prime-power precision.
[PowerSeparator](PowerSeparator.lean) and
[CoefficientFrobenius](CoefficientFrobenius.lean) control the error
after raising a separator to a prime power.
[PrimitiveLift](PrimitiveLift.lean) transfers the residue test to
the lift. For a power-of-two period, separation at the halfway exponent suffices. [NumeralSeparator](NumeralSeparator.lean) specializes this to order eight and [LiftNormSeparator](LiftNormSeparator.lean) applies the inverse norm at three.

[PrimitiveProduct](PrimitiveProduct.lean) reduces the generator test at a product of two periods to the two complementary powers. [PrimitiveNorm](PrimitiveNorm.lean) applies this to a quadratic lift. A scalar test for the inverse norm accounts for the factor p−1, leaving the order p+1 test on the original coefficient raised to p−1.

[PrimitivePowerDivisor](PrimitivePowerDivisor.lean) removes any factor dividing a power of the known period. The [first divisible power](../../AnalyticNumberTheory/ModularArithmetic/FirstDivisiblePower.lean) gives a separating exponent. For an odd prime and p+1 = 2^t u, the scalar norm accounts for the whole dyadic factor. Only the order-u test remains on the unlifted coefficient.

## Coefficients in a tower

[TowerEvaluation](TowerEvaluation.lean) and [TowerLinear](TowerLinear.lean)
evaluate a bounded sequence of coefficients at X. When X^D = pU and
UV = 1, [TowerKernel](TowerKernel.lean) and
[TowerDifference](TowerDifference.lean) compute a quotient by X^I
from divisibility of the first I rows by p, for I ≤ D.

[BoundedTriangleProduct](BoundedTriangleProduct.lean),
[TowerConvolution](TowerConvolution.lean) and [TowerPadding](TowerPadding.lean)
cover the product diagonals. [TowerProduct](TowerProduct.lean) folds
the upper diagonals down with multiplier pU.
[TowerResidue](TowerResidue.lean) proves that reduction to the first
I rows modulo p preserves the product.
[TowerPower](TowerPower.lean) cuts an evaluation to the support of the jet
and, with the sharp degree bound of a product, evaluates one more factor of
a power as one more product in the packet.
[TowerPowerEval](TowerPowerEval.lean) completes the induction: a jet of
degree at most a, raised to D with D·a + 1 < N, has degree at most D·a and
evaluates to the D-th power of its evaluation.
[ScalarJets](ScalarJets.lean) shows that jets with scalar coefficients do not
see the relation: in every monic packet the unit is basis 0, scalar
multiples of it multiply as scalars, and the partial Cauchy sums of two
such jets are the scalar multiples given by the natural convolution.
[ScalarJetProduct](ScalarJetProduct.lean) completes the product: the
product of two scalar images is the scalar image of the convolution, the
same jet for every relation.
[ScalarJetPower](ScalarJetPower.lean) extends this to powers: the power of
a scalar image is the scalar image of the convolution power `scalarPow`.
[TowerPowerTop](TowerPowerTop.lean) shows that a power of a jet whose top
coefficient is the unit has the unit as its top coefficient.
[MonicSubstitution](MonicSubstitution.lean) substitutes a monic polynomial
f₀ of degree a into a monic presentation: with F = D·a and the relation
Y^F = Z − Low, where Low is the part of f₀(Y)^D below degree F (the same in
every packet), X = f₀(Y) satisfies X^D = Z. With Z = pU this is the tower
packet (ℤ/q)[Y]/(f₀(Y)^D − pU).
[CharFrobenius](CharFrobenius.lean) makes A ↦ A^(p^e) a ring endomorphism of
a packet of prime modulus p: it is additive (the error of the binomial
expansion is a multiple of p) and powers of products are products of
powers.
[FrobeniusScalars](FrobeniusScalars.lean) shows that it fixes the scalars:
c·basis 0 depends only on c mod p, and by Fermat it is fixed by every
power p^m.
[FrobeniusEval](FrobeniusEval.lean): the p^m-power of the evaluation of a
polynomial over 𝔽_p at Z is its evaluation at Z^(p^m).
[FrobeniusRoot](FrobeniusRoot.lean): in the tower packet of prime modulus p
with X^D = 0, the element Y^(p^m) with p^m ≥ D is an exact root of f₀.
[ScalarPackedEval](ScalarPackedEval.lean): the evaluation of the scalar image
of a sequence equals its packed evaluation, so results stated for scalar
images feed the homomorphism of EvaluationHom.monic_eval_hom.
[ResidueInclusion](ResidueInclusion.lean) maps the field packet of
k = 𝔽_p[w]/(f₀) into the tower packet 𝔽_p[Y]/(f₀(Y)^D) by evaluation at
Y^(p^m): the inclusion of constants k → k[X]/(X^D).
[TowerRoot](TowerRoot.lean) lifts the root to ℤ/q, q = p^k: in the tower packet
(ℤ/q)[Y]/(f₀(Y)^D − pU₀) the element X = f₀(Y) has X^D = pU₀
(`tower_parameter_power`), and Newton's iteration from Y, given an inverse of
f₀'(Y) modulo X, reaches an exact root W of f₀ with W ≡ Y modulo X
(`tower_root`, by HenselNewtonLift.parameter_hensel_exact_root with the unit
law of MonicUnitAction). A root of f₀ in any monic packet satisfies the
relation of E = (ℤ/q)[w]/(f₀) (`relation_of_root`), so evaluation at it is a
coefficient homomorphism from E (`root_inclusion`); at W this embeds E into
the tower packet (`tower_inclusion`).
[TranslatedSpeed](TranslatedSpeed.lean) gives the speed of the inert tests in
the translated extension X = Y² + δ of a weighted packet modulo p^k: since
Y² = −δ + X with X nilpotent, the square-root lift from Y is an exact α with
α² = −δ, normalized and congruent to Y modulo X (`translated_speed`, from
inverses of 2 and δ modulo p and of u modulo p^k; `translated_speed_prime`
computes the two inverses at a prime not dividing 2δ).
[ScalarSquareRoot](ScalarSquareRoot.lean): a square root of one of the form
s·1 + m, with s² ≡ 1, 2s invertible modulo q and m nilpotent, equals s·1
(`scalar_square_root`, `square_root_is_scalar`); the expansion gives
m = N·m for a nilpotent N and the finite Nakayama lemma concludes.
[FrobeniusConstant](FrobeniusConstant.lean): in a packet of prime modulus p
whose generator Y has Y^(p^m) = 0, the power p^m of a reduced vector is its
constant coordinate (`frobenius_power_scalar`, from MonicEvaluation.
monic_eval_self, FrobeniusEval.frobenius_eval and `tower_eval_origin`); a
square root of one is therefore that scalar when p^m is odd
(`square_root_scalar`).
[DivisibleDescent](DivisibleDescent.lean): if the image of a reduced
coefficient under a coefficient map is a multiple of p, and the map has a
retraction respecting natural scaling, the coefficient is a multiple of p
(`divisible_descent`); a multiple of p reduces to zero modulo p
(`project_divisible_zero`), and a reduced coefficient with zero reduction
is p times its coordinate quotient (`divisible_of_project_zero`).
[AdditiveScale](AdditiveScale.lean) derives `scaleFamily` (f(a·A) = a·f(A)
for every natural a), assumed by WeightedMap, from additivity and the
instance a = 1.

## Mapping a scaled action and returning a product

[ScaledActionMap](ScaledActionMap.lean) moves a natural multiple of
the action of a coefficient power on a series power across a ring
map. [RetractProduct](RetractProduct.lean) recovers a product after
the map, including a product with an entry of a mapped series.
[RetractWordRescale](RetractWordRescale.lean) recovers a rescaled word series by applying the product rule at each address.
Only a left inverse on normalized coefficients is required.

[AdditiveReduction](AdditiveReduction.lean) passes a linear map
through a weighted sum, even when the moduli differ.
[ReductionComposite](ReductionComposite.lean) compares the final
projection of a base series with that of the reduced rows. Only
the sum of the original rows must belong to the image of the base.

## Quadratic extensions

[ScalarShift](ScalarShift.lean) expands (Y² + δ)^D for an arbitrary scalar.
[ScalarShiftRoot](ScalarShiftRoot.lean) computes the relation in degree 2D
from the lower even powers and compares the translated powers below D.

[EvaluationAction](EvaluationAction.lean) reduces multiplication after
evaluation to basis vectors. [MonicEvaluationProduct](MonicEvaluationProduct.lean)
uses the defining relation to verify those products, giving an
[evaluation homomorphism](EvaluationHom.lean). It has a
[retraction](EvaluationRetraction.lean) if the projection recovers all
the source powers.

[EvenShift](EvenShift.lean) evaluates the even coordinates at X − 1.
The [retraction](EvenRetraction.lean) kills [odd multiples of the image](EvenImage.lean)
and is [linear over the base algebra](EvenLinear.lean).
[ShiftedEmbedding](ShiftedEmbedding.lean) applies this to the weighted binomial.

[MonicShift](MonicShift.lean) and [MonicTranslation](MonicTranslation.lean)
construct a monic algebra of degree 2D with X = Y² + δ and X^D = pu.
The original translation by one uses the same calculation of the top power.

[MonicUnitAction](MonicUnitAction.lean) proves that the unit reduces the
coordinates of any input, including in degree one.
[MonicFactorization](MonicFactorization.lean) uses X^D = pU and UV = 1
to extract X^I from pH whenever I ≤ D.

[ScalarShiftMap](ScalarShiftMap.lean) projects powers of Y² + δ and
their odd multiples. [ScalarShiftImage](ScalarShiftImage.lean) identifies
X − δ as a preimage of Y².

[TranslatedRetraction](TranslatedRetraction.lean) recovers X by evaluating even coefficients at X − δ.
[TranslatedImage](TranslatedImage.lean) proves that the projection kills Y times the image and is linear over the base.
[TranslatedEmbedding](TranslatedEmbedding.lean) packages the split extension X ↦ Y² + δ for any scalar δ.

[DoubleRelation](DoubleRelation.lean) and [DoubleEmbedding](DoubleEmbedding.lean) adjoin a square root of X − 1 for an arbitrary monic relation.
[QuarticEmbedding](QuarticEmbedding.lean) composes the two embeddings, and
[QuarticParameter](QuarticParameter.lean) computes the image of X.
[CyclicPoint](CyclicPoint.lean) evaluates a cyclic algebra at any power of a root of unity.

[MonicParameter](MonicParameter.lean) bundles the projection and unit
conditions and constructs the positive binomial case at arbitrary width.
[MonicParameterJet](MonicParameterJet.lean) lifts projected equality
to an explicit quotient with any required initial zeros.
[MonicWordResidual](MonicWordResidual.lean) returns that quotient on
the plain word addresses.

[MonicShiftBasis](MonicShiftBasis.lean) divides a vector with vanishing low coordinates by Xⁱ.
[MonicKernelLift](MonicKernelLift.lean) uses this shift and the factorization of p to divide differences that vanish after projection.
[MonicCancellation](MonicCancellation.lean) replaces a factor Xⁱ by p in an equality when Xᴰ = pU, U is invertible and i ≤ D.

[ShiftedSquare](ShiftedSquare.lean) separates the lower terms in
(1 + Y²)^D. [ShiftedSquareRoot](ShiftedSquareRoot.lean) uses them
to prescribe this power by a relation on Y^(2D).

[MapActionSum](MapActionSum.lean) and [MapPowerAction](MapPowerAction.lean)
pass identities through linear combinations and powers.
[ShiftedRetraction](ShiftedRetraction.lean) reads the even powers,
[ShiftedOdd](ShiftedOdd.lean) handles the odd ones and
[ShiftedSquareImage](ShiftedSquareImage.lean) identifies the even
powers as images of powers of the translated generator.
[LinearBasis](LinearBasis.lean) reduces the module law to a spanning
family. [LinearImage](LinearImage.lean) proves it on both parity classes.

[ShiftedPowers](ShiftedPowers.lean) compares all lower powers of
the shifted square when the even powers of the parameter agree.
[CoefficientChain](CoefficientChain.lean) composes the two coefficient
programs for successive extensions. [SplitChain](SplitChain.lean)
and [LinearChain](LinearChain.lean) return along the two projections
in reverse order and prove the retraction and module laws.

[GapSeparation](GapSeparation.lean) turns an inverse of 1 − Z into
a normalized separator. [PrimeRootSeparation](PrimeRootSeparation.lean)
uses this one inverse to separate every nontrivial power of Z
when the period is prime.

[ReducedOutput](ReducedOutput.lean) tracks normalization of coefficient
programs. [LinearResidue](LinearResidue.lean) shows that a normalized linear
map factors through coordinatewise reduction at its output modulus.

[ProjectCoordinates](ProjectCoordinates.lean) reduces a series to a shorter
prefix of residue coordinates. [ResidueReturn](ResidueReturn.lean) lifts a
coefficient identity to rectangular tables and whole series.
[ProjectReturn](ProjectReturn.lean) factors projection of a linear map on jets
through the full residue of the input.
[SplitResidue](SplitResidue.lean) constructs the return from a linear
retraction followed by projection.

[LinearReduction](LinearReduction.lean) composes maps that preserve zero,
addition and natural scalar multiplication across different moduli.
[AdditiveOccurrences](AdditiveOccurrences.lean) transports monomial
lists using only zero preservation and additivity.

[MapSeparation](MapSeparation.lean) transports the period and all
separation witnesses through a coefficient homomorphism.

[MapLinearForm](MapLinearForm.lean) transports a linear form under a
coefficient homomorphism from agreement on its live columns.

[MapTaylor](MapTaylor.lean) maps a generated Taylor sum to a stored
evaluation by comparing the coefficients through the truncation degree.

[MapFourier](MapFourier.lean) transports the ordinary and copied
Fourier matrices entry by entry, allowing different representatives
of the common scale.

[DescendHom](DescendHom.lean) changes the source of a coefficient
homomorphism when the two presentations have a common projection
and the map is unchanged by that projection.

[MapFrobenius](MapFrobenius.lean) transports the linear Frobenius
series through a coefficient homomorphism at the same prime.

[AdditiveSupport](AdditiveSupport.lean) transports support, initial
vanishing and normalization using an additive coefficient map.

[GapPrecision](GapPrecision.lean) proves equality of gap sums at
any two indices beyond the vanishing threshold.

[FoldExchange](FoldExchange.lean) exchanges nested coefficient sums on a rectangle.
[CharacterTrace](CharacterTrace.lean) computes the sum of a polynomial with m
coefficients evaluated on the powers of a separated root of period m.
The result is m times its constant coefficient.
If all nonidentity powers give one common value C,
[UniformTrace](UniformTrace.lean) separates the evaluation at 1 from
the remaining m−1 copies of C. [TraceAtOne](TraceAtOne.lean) computes
the evaluation at 1 as the sum of the coefficients.
[TraceDescent](TraceDescent.lean) recovers the normalized C as a scalar
when m−1 is invertible modulo the coefficient modulus. No choice of
root appears in that scalar.

[PackedEvaluation](PackedEvaluation.lean) evaluates an array of natural
coefficients in an arbitrary coefficient algebra. It preserves zero,
sums and scaling given the corresponding entry equations modulo q.
[PackedBasis](PackedBasis.lean) evaluates a basis vector as a power.
[PackedTrace](PackedTrace.lean) provides the trace and scalar recovery
theorems for this representation.

[ResiduePermutation](../../AnalyticNumberTheory/ModularArithmetic/ResiduePermutation.lean)
constructs the checked permutation i ↦ ai mod m for a unit a.
[UnitReindex](UnitReindex.lean) uses it to replace the generator in
a product over the powers of a root.
[OrbitProductTrace](OrbitProductTrace.lean) recovers the scalar
coefficients of a product of prime period m when a single table
specializes to the product at each nonidentity power and m−1 is a unit.

[MapMatrixRows](MapMatrixRows.lean) proves that linear forms in packed
variables commute with a coefficient map when the two copies of the
unit agree in each ring. [MapOrbitProduct](MapOrbitProduct.lean)
transports a product over powers by checking one factor.
[FourierOrbit](FourierOrbit.lean) supplies that check for a series
evaluated on a copied Fourier row.

[MapTaylorForm](MapTaylorForm.lean) composes the two: a coefficient
homomorphism sends the Taylor value of a family of coefficients at a linear
form in the packed variables to the evaluation of the image coefficients at
the image form (`map_taylor_network_form`).

[SectionTaylorForm](SectionTaylorForm.lean) shows that a linear form depends on
its coefficients only through their reductions (`linear_form_of_reduction`,
`network_form_of_reduction`) and, for a map `ψ` with `g ∘ ψ` the reduction,
computes the image under `g` of a Taylor value at the form whose row is the
image under `ψ` of a row of a matrix over the target
(`map_taylor_section_form`). The entries of the matrix need not be reduced.

[ParameterTowerHom](ParameterTowerHom.lean) maps a packet whose generator has
`D`-th power `p·u`, for a scalar `u`, into the tower packet built with the same
scalar, by evaluation at the tower parameter (`parameter_tower_hom`,
`parameter_tower_hom_of_lead`); the generator goes to the tower parameter
(`parameter_tower_generator`).

[PackedEvalNilpotent](PackedEvalNilpotent.lean): evaluation at an element whose
`I`-th power is zero ignores the entries from `I` on (`packed_eval_nilpotent`).
[TowerResidueFactor](TowerResidueFactor.lean): evaluation at the tower parameter
followed by the residue map of the tower factors through the first `I`
coordinates modulo `p` (`tower_residue_factor_at`); the second factor is a
coefficient homomorphism (`nilpotent_eval_hom`); `reduced_coefficient_factor`
carries a projected table through such a factorization.

[HalfPrefixMap](HalfPrefixMap.lean): a coefficient homomorphism of the same
modulus commutes with the halved prefix of a series (`jet_map_half_prefix`).

[IntegralTwistMap](IntegralTwistMap.lean): an integral twist is natural under a
coefficient homomorphism of the same modulus (`integral_twist_map`). The
separation statements map to separation statements with the images of their
witnesses (`separation_error_map`, `primitive_residue_map`), and the twist
quotient maps to the twist quotient at the image point (`twist_quotient_map`).
Such a homomorphism fixes scalars (`coeff_map_scalar`).

[FourierProduct](FourierProduct.lean) transports the product over an
entire orbit when the input series is given by a scalar program.

[FourierSpecialize](FourierSpecialize.lean) obtains row h by mapping
the parameter in row one to the h-th power of the target parameter.
The same statement holds in any fixed copy.
[FourierRoutes](FourierRoutes.lean) matches columns along a family of
permutations satisfying the label congruences.
[NegativePowerRoutes](NegativePowerRoutes.lean) constructs these
permutations by multiplication by −pᵉ on the reduced residues.
[FourierEntries](FourierEntries.lean) reduces a row and column to a single
exponent and constructs its rational vector for the cyclic algebra.
[A Fourier witness](RationalFourierWitness.lean) selects a nonzero normalized trace whose valuation is at most the valuation of a specified coefficient.
[RationalFourierCopies](RationalFourierCopies.lean) constructs the full matrix of copies using the same rational basis.
[FourierRows](FourierRows.lean) identifies the resulting linear forms.
[ProductSplit](ProductSplit.lean) cuts an indexed product at any offset.
[ProductStrides](ProductStrides.lean) then groups the factors by their
index modulo the width. [FourierStrides](FourierStrides.lean) shows that
one such group of matrix substitutions is the Fourier orbit product.
[MatrixRowProgram](MatrixRowProgram.lean) packs matrix parameters so
the program works under additional binders. [FourierGrid](FourierGrid.lean)
transports the complete matrix product when the generator maps to any
nonidentity power of a root of prime period.

[ScalarCoordinates](ScalarCoordinates.lean) transports an entire table of
scaled initial coordinates along a coefficient map preserving natural scalars.

[TaylorMoments](TaylorMoments.lean) represents a Taylor sum by a
table of powers summed over the evaluation points.

[TaylorTrace](TaylorTrace.lean) lifts a sum of Taylor evaluations
from the coefficient program and the sums of individual powers.

[SumStrides](SumStrides.lean) regroups terms with the same remainder.
[MapStrides](MapStrides.lean) uses one lift per remainder to descend a
weighted sum with constant weight.

[ScalarProductSum](ScalarProductSum.lean) reads a coefficient of a product with a finite sum. When the contributions at that index are multiples of a common vector, it suffices to sum their weights.

[ProductSumPrefix](ProductSumPrefix.lean) truncates a sum inside a
product when the omitted summands vanish at one requested degree.
In particular, a monomial above that degree contributes zero.

[ScalarPowerSeries](ScalarPowerSeries.lean) stores aᵢ Xⁱ for any
scalar program and parameter X. For modular coefficients one can
replace the program by another with the same residues.
[MapScalarPowerSeries](MapScalarPowerSeries.lean) transports the series
along a coefficient map that preserves natural scaling.

[ScalarSeriesRescale](ScalarSeriesRescale.lean) inserts the parameter X
in a series of scalar multiples of the unit. [MatrixRescale](MatrixRescale.lean)
shows that doing this for each row of a matrix multiplies a scalar
coefficient by X raised to the degree of the word.

[JetRescaleWeights](JetRescaleWeights.lean) commutes two scalar
substitutions and transports weighted powers. For multivariate series,
[RescaleFamily](RescaleFamily.lean) preserves a whole product of
supported factors under one rescaling. [RescaleForms](RescaleForms.lean)
specializes this to linear forms. If zᵃ is a natural scalar b,
[RescaleScalarDegree](RescaleScalarDegree.lean) reads the factor bʲ
at degree aj without division.

## Rational inputs at a scaled root

[RationalTrace](RationalTrace.lean) recovers ((t+1)Y₀ − Y(1))/t
from a polynomial table cleared by a common multiplier when p does
not divide t. [RationalTraceEntry](RationalTraceEntry.lean) applies
this calculation to a coefficient of specified degree.

[MonicCoefficients](MonicCoefficients.lean) computes generator powers from the unit and multiplication on basis vectors.
[MonicRelations](MonicRelations.lean) prescribes a scalar or vector as the top power and compares lower even powers across presentations.

[MonicEvaluation](MonicEvaluation.lean) evaluates a power basis and recovers
the normalized input at the original generator. [EvenProjection](EvenProjection.lean)
keeps the even coordinates, sends odd powers to zero and evaluates even powers
at a chosen point in the base algebra.

[CoordinateCoefficients](CoordinateCoefficients.lean) specifies the residue
coordinate representation of zero, addition, scaling and summation.
[CoordinateEvaluation](CoordinateEvaluation.lean) derives additivity and
compatibility with scalar multiplication for polynomial evaluation.

[CoordinateTensor](CoordinateTensor.lean) compares a product program with a
fixed multiplication tensor on every coordinate. The resulting clearing
factor is the product of the two input factors.

[CoordinateWords](CoordinateWords.lean) checks the two addresses of a
convolution pair before adding their degrees. [CoordinateWordProduct](CoordinateWordProduct.lean)
sums these terms to give a rational product independent of precision.

[CoordinateWordConstant](CoordinateWordConstant.lean) supplies the constant
series. [CoordinateWordFold](CoordinateWordFold.lean) extends the product
comparison to powers and indexed products of arbitrary finite length.

[CoordinateLinearEvaluation](CoordinateLinearEvaluation.lean) substitutes an
integral linear form into a rational vector series. A separate clearing
base allows the same product rule for integral powers and scaled inputs.

[CoordinateMatrixRow](CoordinateMatrixRow.lean) turns each integral row of
vectors into a packed linear form. [CoordinateMatrixProduct](CoordinateMatrixProduct.lean)
evaluates one rational series on these rows and multiplies the results.

[CoordinateFourierGrid](CoordinateFourierGrid.lean) uses the cyclic tensor
and disjoint Fourier copies to give a single rational product for all precisions.

[CoordinateTraceTable](CoordinateTraceTable.lean) takes the normalized trace at each
valid address and inserts rational zeros elsewhere. A residue comparison then
gives the support and scaling conditions used for multiplication.

[RationalInput](RationalInput.lean) puts each rational coefficient into the
unit coordinate. A scaled prefix at the unit clears degree i by pⁱ.

[RationalRootSeries](RationalRootSeries.lean) maps a rational coefficient
in degree i to the residue of pⁱ times that coefficient, multiplied by
Xⁱ in the coefficient algebra. The precision k in the modulus pᵏ is
independent of i. [RationalRootPrefix](RationalRootPrefix.lean) records
both integrality after clearing and equality with the proposed output.

[RationalRootAddition](RationalRootAddition.lean),
[RationalRootProduct](RationalRootProduct.lean) and
[RationalRootFold](RationalRootFold.lean) transport arithmetic and bounded
sums. [RationalRootConvolution](RationalRootConvolution.lean) compares
the stored rational polynomial product with modular jet multiplication.
[RationalRootDescent](RationalRootDescent.lean) retracts a scaled entry
when the forward map preserves powers and natural scalars.
[RationalRootUnscale](RationalRootUnscale.lean) reverses an invertible change of variable at a single word, including zero reads in arbitrary degrees.
[RationalDegreeFactor](RationalDegreeFactor.lean) clears a scaled entry
at double precision, allowing the root degree to differ from the width.
[RationalUnscaledTarget](RationalUnscaledTarget.lean) recovers the scalar
target of an unscaled product at any top-degree word.
[RationalRootUnit](RationalRootUnit.lean) and
[RationalRootWindow](RationalRootWindow.lean) handle zero extension,
including the singleton polynomial 1.

Use [RationalRootPower](RationalRootPower.lean) for a variable exponent K.
`scaled_power_window` covers every intermediate power, including exponent
zero. For K positive, `scaled_prefix_power` gives the comparison directly
on the stored output. Both use bounded induction inside iPRA and require
only that the common prefix fits the original input polynomial.

For a multivariable series packed in degree blocks, the clearing exponent
is the quotient of the address by the block size. [RationalRootSlot](RationalRootSlot.lean)
records exact rational zeros at unused addresses, including under finite
sums. [RationalRootWords](RationalRootWords.lean) proves the multiplication
rule for a pair of positions. [RationalRootWordProduct](RationalRootWordProduct.lean)
compares whole polynomial products, with zero extension on the left when
needed.

[RationalRootWordPower](RationalRootWordPower.lean) iterates this comparison
with a variable exponent. The intermediate result includes exponent zero
by padding the singleton constant. For positive exponents use
`scaled_words_power` on the stored coefficients.

For a common clearing exponent, [RationalUniformPrefix](RationalUniformPrefix.lean)
adds the exponents in a product. [RationalUniformPower](RationalUniformPower.lean)
therefore keeps exponent zero through every power of an integral form.
[RationalLinearEvaluation](RationalLinearEvaluation.lean) uses that fact
at a position of degree j. Only the j-th series coefficient and the j-th
power of the form enter the product. Off the support, the rational program
writes an exact zero.

For a varying family use [RationalTupleProduct](../../Analysis/Polynomials/Products/RationalTupleProduct.lean)
to multiply the rational polynomials through a fixed degree.
[RationalRootWordFold](RationalRootWordFold.lean) proves that comparing
each factor suffices to compare the entire product, including the
empty family. With `scaled_form_product` each input comparison is a
single substitution into the univariate series.
[RationalFormProduct](RationalFormProduct.lean) reduces this to one
series comparison and the integral linear forms.

From a rectangular rational matrix, [RationalMatrixForm](RationalMatrixForm.lean)
packs each row as a linear form. [RationalMatrixReduction](RationalMatrixReduction.lean)
reduces the same entries modulo pᵏ when their denominators are prime to p.
[RationalMatrixProgram](RationalMatrixProgram.lean) gives the comparison
needed by `scaled_linear_product` when the packed variables and the
chosen algebra use the same unit.

[RationalRescale](RationalRescale.lean) recovers an entry before an
invertible change of variable. If rescaling by z gives the rational
read at X, the original entry is the read at z⁻¹X. A zero rational
coefficient gives the same result for every X.

[RationalRootWordRead](RationalRootWordRead.lean) reads one coefficient
of a prefactor times a positive power. The rational expression is
independent of the prime, precision and root. To divide a coefficient by
a positive integer prime to p, use [RationalRootDivision](RationalRootDivision.lean).
The corresponding modular operation is multiplication by the inverse
of that integer modulo pᵏ.

For rational inputs integral at p, [RationalRootIntegral](RationalRootIntegral.lean)
separates taking the residue from multiplying by the clearing power.
[RationalWordTable](RationalWordTable.lean) constructs the rational
polynomial and the modular input from a single table indexed by exponent
words. [RationalWordDilation](RationalWordDilation.lean) proves their
comparison under dilation by p. [RationalPrefactorPower](RationalPrefactorPower.lean)
uses the same integral prefactor for every retained word of a power.
[InertCyclicGrid](InertCyclicGrid.lean) specializes the rational Fourier
table to an orbit of period p²−1.

[ScalarResidueInput](ScalarResidueInput.lean) recovers the scalar input
test from a single projected row. The two directions use the same
[coefficient identity](CoefficientTest.lean) for the cleared series.

[MonicUnitProjection](MonicUnitProjection.lean) projects the unit and its
scalar multiples using [basis projection](../FiniteAlgebra/Monic/BasisProjection.lean).

[ProjectedCoordinateLeading](ProjectedCoordinateLeading.lean) preserves
the leading projected term under a coordinate change tangent to one.
[ScalarInputProjection](ScalarInputProjection.lean) reads the first
nonlinear term from the input test at any precision above the degree.

[HenselNewtonLift](HenselNewtonLift.lean) introduces `UnitalCoefficients`,
formal derivatives (`packedDeriv`) with exact first- and second-order Taylor
expansions (`packed_eval_add_first`, `packed_eval_taylor`, `packed_deriv_add_first`),
and division-free joint Newton–Schulz lifting (`newtonRoot`, `newtonInv`) with
exact quadratic convergence modulo any nilpotent ideal (`hensel_exact_root`,
`hensel_root_unique`), monic evaluation power reduction (`packed_eval_monic_power_eq`),
and specialized `p`-adic and parameter/uniformizer Hensel lifts
(`padic_hensel_exact_root`, `padic_hensel_root_unique`,
`parameter_hensel_exact_root`, `parameter_hensel_root_unique`).

[HenselRootsAndUnits](HenselRootsAndUnits.lean) extends
[HenselNewtonLift](HenselNewtonLift.lean) with homomorphism functoriality
for `coeffHom` across scalar/negation/subtraction, packed polynomial
evaluation, derivatives, Newton–Schulz iterates, and Hensel lifts
(`hom_preserves_hensel_root`, `hom_hensel_root_eq_unique`), geometric unit
lifting and the finite Nakayama lemma (`nakayama_zero_of_mul_sub`,
`unit_lift_of_nilpotent_defect`), division-free `d`-th root Newton/Hensel
lifting and uniqueness (`nth_root_hensel_exact`, `nth_root_hensel_unique`),
and arithmetic applications including `d`-th roots of `1 + z · a0` with
explicit inverse (`hensel_nth_root_of_one_add`), uniformizer normalization
(`parameter_uniformizer_normalize`), Teichmüller / `H`-th roots of unity
with multiplicativity and separated powers (`hensel_root_of_unity`,
`hensel_root_of_unity_separated`, `padic_root_of_unity`,
`parameter_root_of_unity`, `parameter_root_of_unity_separated`), and
`p`-adic/parameter square roots (`padic_square_root`,
`parameter_square_root`).

* **[HenselIdempotentsAndTowers](HenselIdempotentsAndTowers.lean)** —
  General characteristic-free Hensel idempotent lifting, Peirce
  decompositions, and ramified-tower unramified lifts building on
  `HenselRootsAndUnits` and `TowerKernel` with zero `GRH` dependencies. Section
  1 (`IdempotentLifting`) formalizes cubic idempotent Newton lifting
  `idemNext e = e + (e^2 - e)(1 - 2e) = 3e^2 - 2e^3` (`idem_hensel_lift`, valid
  in every commutative ring including characteristic `2`), uniqueness modulo
  nilpotent ideals (`idem_hensel_unique`), nilpotent-product orthogonality
  (`idem_orthogonal_of_nilpotent_prod`), complements and Peirce splitting
  (`idem_complement`, `idem_peirce_split`), complete finite orthogonal
  idempotent sums and simultaneous family lifting (`idem_finite_sum_idem`,
  `idem_finite_sum_complete`, `idem_lift_family`, `idem_peirce_decompose_family`),
  `coeffHom` preservation (`hom_preserves_idem_lift`), and `p`-adic/parameter
  specializations (`padic_idem_lift`, `parameter_idem_lift`). Section 2
  (`TowerUnramifiedLift`) derives unramified root lifts and uniqueness inside
  ramified towers `X^D = p • U0` from mod-`(p, X)` derivative inverses
  (`parameter_deriv_inv_of_mod_p_X`, `tower_unramified_root_lift`,
  `tower_unramified_monic_power`, `tower_unramified_root_unique`), Frobenius
  compatibility under mod-`p` homomorphisms (`tower_root_hom_eval`,
  `tower_root_mod_p_eq_frobenius`), polynomial uniformizer normalization and
  `TowerKernel` descent (`tower_poly_uniformizer_normalize`,
  `tower_kernel_of_normalized_uniformizer`), Cauchy scalar polynomial
  multiplication and modulo-root evaluation (`scalarPolyMul`,
  `packed_eval_scalarPolyMul`, `packed_eval_mod_root`), and `coeffHom`
  transport of `H`-th roots of unity and separated powers (`hom_push_root_of_unity`,
  `hom_push_root_of_unity_separated`, `tower_root_of_unity_via_hom`).

- **[`HenselFactorization`](HenselFactorization.lean)**: Develops truncated polynomial arithmetic in $R[T]/(T^N)$ over `[Coefficients]`, `[ModularCoefficients]`, `[UnitalCoefficients]` with zero `GRH` dependencies: **Section 1 (`PolyRingAndDivision`)** constructs `polyTrunc`, `polyMonomial`, `polyMonic`, product degree bounds, uniqueness of monic Euclidean division (`poly_div_unique`), constructive monic quotient/remainder (`polyDivQ`, `polyDivR`, `poly_div_spec`), and action linearity (`poly_divQ_act`); **Section 2 (`HenselFactorLift`)** constructs quadratic Newton–Hensel factorization (`henselFactorG`, `henselFactorH`, `henselFactorU`, `henselFactorV`, `hensel_factor_lift`) and uniqueness (`hensel_factor_unique_at`, `hensel_factor_unique`); **Section 3 (`HenselFactorApplications`)** derives monic cofactors, `coeffHom`/`jetMap` transport (`hom_preserves_hensel_factor`, `hom_hensel_factor_eq_unique`), `p`-adic and parameter Hensel factorization lifts, bounded multiplicativity of `towerEval` (`poly_eval_mul`), linear remainder theorem (`poly_eval_eq_rem_linear`), and root extraction from linear Hensel factors (`hensel_root_of_linear_factor`).

[WeightedNilpotence](WeightedNilpotence.lean): if the generator of a monic
packet has a power that is a multiple of p, the same power of the generator
of any reduction modulo p is zero (`projected_generator_power`); for the
weighted packet X^D = p·u the reduced generator has X^m = 0 for m ≥ D
(`weighted_generator_nilpotent`).

- **[`PolyQuotientRing`](PolyQuotientRing.lean)**: Formalizes the polynomial quotient ring $(R[T]/(T^N))/(G)$ modulo a monic polynomial `G` of positive degree (`polyMod`, `polyModQuot`, `poly_mod_spec`, `poly_mod_eq_iff`), quotient-ring multiplication (`polyModMul`, `poly_modMul_spec`, associativity, commutativity, and distributivity modulo `G`), quotient-ring evaluation homomorphism (`poly_eval_mod`, `poly_eval_modMul`), `coeffHom`/`jetMap` transport, and divisibility/CRT ideal lifting (`poly_divides_trans`, `poly_mod_crt_unique`), with zero `GRH` dependencies.

- **[`HenselQuotientCRT`](HenselQuotientCRT.lean)**: Derives the constructive Chinese Remainder Theorem in $R[T]/(T^N)$ via Hensel-lifted Bezout cofactors (`hensel_crt_bezout`, `polyCRT`, `hensel_crt_lift_mod`, `hensel_crt_split`), quotient/remainder and multiplicative/power compatibility (`poly_crt_mul`, `poly_crt_pow`), `coeffHom`/`jetMap` transport, and `p`-adic and parameter CRT splitting (`padic_hensel_crt_split`, `parameter_hensel_crt_split`), with zero `GRH` dependencies.

- **[`PolyAdicExpansion`](PolyAdicExpansion.lean)**: Constructs `G`-adic polynomial decomposition (`polyAdicState`, `polyAdicDigit`, `polyAdicPrefix`), full reconstruction and uniqueness (`poly_adic_reconstruct`, `poly_adic_mod_power`, `poly_adic_complete`, `poly_adic_eval_unique`, `poly_adic_eval_digit`, `poly_adic_digits_zero_of_mod_power_zero`), `jetMap` functoriality, ramified scalar evaluation (`poly_eval_monic_power`, `poly_adic_eval_at_coeff`), tower kernel reduction (`poly_tower_kernel_of_root_power`, `poly_tower_kernel_lift`), and linear factor extraction from roots (`poly_factor_of_root`), with zero `GRH` dependencies.

[SeedVanishing](SeedVanishing.lean): over a prime modulus q, a normalized
series with vanishing constant and linear rows that commutes row by row
with a series whose linear row is the primitive residue vanishes below q
(`seed_row_zero`, `seed_vanish_below_prime`).

[UnitCompositionVanishing](UnitCompositionVanishing.lean): if A(G) vanishes
below M and G has no constant term and linear row an invertible scalar,
the normalized series A vanishes below M (`vanish_of_unit_composition`,
`zero_of_unit_power_scale`).

[EvaluationKernel](EvaluationKernel.lean): a coefficient homomorphism
commutes with the evaluation of integer coefficients at a point
(`coeff_map_packed_eval`); the evaluation of two coefficients at zero is
the scalar of the first (`packed_eval_two_origin`); a homomorphism that
sends the point to zero sends a₀ + a₁·X to a₀·1 (`null_point_constant`,
`null_point_image`).

- **[`PolyDerivative`](PolyDerivative.lean)**: Constructs formal polynomial derivatives (`polyDeriv`) over `Coefficients` and `ModularCoefficients` together with first-order and Taylor remainder quotients (`polyModPowFirstQuot`, `polyModPowTaylorQuot`) for `polyModPow` over `UnitalCoefficients`, establishing linearity (`poly_deriv_zero`, `poly_deriv_of_trunc_one`, `poly_deriv_unit`, `poly_deriv_const`, `poly_deriv_add`, `poly_deriv_scale`, `poly_deriv_neg`, `poly_deriv_sub`, `poly_deriv_act`), monomial/truncation rules (`poly_deriv_monomial_zero`, `poly_deriv_monomial_succ`, `poly_deriv_monomial_high`, `poly_deriv_trunc`, `poly_deriv_trunc_pred`), the Leibniz and power rules (`poly_deriv_mul_at`, `poly_deriv_mul_trunc`, `poly_deriv_mul`, `poly_deriv_power_trunc`, `poly_deriv_power_succ`, `poly_deriv_power`), exact `polyModPow` first-order and second-order Taylor identities (`poly_modPow_add_first`, `poly_modPow_firstQuot_taylor`, `poly_modPow_taylor`), and `jetMap` naturality (`jet_map_polyDeriv`, `jet_map_polyModPowFirstQuot`, `jet_map_polyModPowTaylorQuot`), with zero `GRH` dependencies.
- **[`PolyComposition`](PolyComposition.lean)**: Constructs modular polynomial composition (`polyCompMod`) and first-/second-order Taylor quotients (`polyCompModFirstQuot`, `polyCompModTaylorQuot`) inside `(R[T] / (T^N)) / (G)` over `Coefficients`, `ModularCoefficients`, and `UnitalCoefficients`, establishing truncation/stabilization (`poly_compMod_trunc`, `poly_compMod_trunc_outer`, `poly_compMod_stabilize`), linearity/ring-homomorphism/evaluation laws (`poly_compMod_add`, `poly_compMod_scale`, `poly_compMod_act`, `poly_compMod_unit`, `poly_compMod_indet`, `poly_compMod_at_indet`, `poly_compMod_self_zero`, `poly_compMod_mul`, `poly_compMod_mul_deg`, `poly_compMod_power`), exact Taylor expansions with `polyDeriv` and quadratic Newton residual contraction (`poly_compMod_add_first`, `poly_compMod_firstQuot_taylor`, `poly_compMod_taylor`, `poly_compMod_taylor_trunc`, `poly_compMod_newton_step`), root evaluation (`poly_eval_compMod_of_root`), divisor projection (`poly_compMod_of_mul_factor`), and `jetMap` naturality (`jet_map_polyCompMod`, `jet_map_polyCompModFirstQuot`, `jet_map_polyCompModTaylorQuot`), with zero `GRH` dependencies.
- **[`PolyHenselRootLift`](PolyHenselRootLift.lean)**: Derives constructive geometric unit lifting and finite Nakayama lemmas (`polyModGeoSum`, `poly_modGeoSum_telescope`, `poly_modGeoSum_inv`, `poly_mod_nakayama_of_mul_sub`, `poly_mod_nakayama_zero`, `poly_mod_unit_lift`), division-free joint Newton–Schulz root/inverse iteration (`polyNewtonNextRoot`, `polyNewtonNextInv`, `polyNewtonRoot`, `polyNewtonInv`) with single-step quadratic convergence (`poly_newton_step_quadratic`) and quantifier-free invariant preservation (`polyHenselInvFm`, `poly_hensel_newton_invariant`), exact Hensel root lifting and uniqueness in `(R[T] / (T^N)) / (G)` (`poly_hensel_exact_root`, `poly_hensel_root_unique_of_unit`, `poly_hensel_root_unique`), `jetMap` and factor-projection functoriality (`jet_map_polyNewtonRoot`, `jet_map_polyNewtonInv`, `poly_newtonRoot_of_mul_factor`, `poly_newtonInv_of_mul_factor`, `poly_eval_hensel_root_of_root`), and both `$H$-adic` (`poly_modPow_power_self_zero`, `poly_hensel_lift_mod_power`, `poly_hensel_unique_mod_power`) and `$p$-adic` (`poly_modPow_scale_unit`, `poly_padic_hensel_root`, `poly_padic_hensel_root_unique`) specializations, with zero `GRH` dependencies.
- **[`PolyRamifiedTower`](PolyRamifiedTower.lean)**: Constructs nilpotent ramified extension quotient rings $\mathcal{A} = (R[T]/(T^N)) / (f_0(T)^D - z \cdot U_0(T))$ over `ModularCoefficients` and `UnitalCoefficients` via `polyRamifiedMod` (`poly_ramifiedMod_monic`, `poly_ramified_param_pow_top`, `poly_ramified_param_nilpotent`, `poly_ramified_root_lift`), constructs the canonical tower embedding and encoding (`polyTowerEmbed`, `polyTowerEncode`), finite coordinate-vector algebra (`polyTowerVecZero`, `polyTowerVecAdd`, `polyTowerVecScale`, `polyTowerVecAct`, `polyTowerVecSub`, `polyTowerVecSingle`) and degree-bounded `f0`-adic base-lifting decode (`polyTowerLiftStep`, `polyTowerSweep`, `polyTowerDecode`), and proves the loop invariant (`poly_towerDecode_invariant`), exact right-inverse surjectivity $\Phi \circ \Psi = \mathrm{id}$ (`poly_towerEncode_decode`), congruence mod $G$ (`poly_towerDecode_mod_arg`), and zero decoding (`poly_towerDecode_zero`), with zero `GRH` dependencies.
- **[`PolyRamifiedTowerIso`](PolyRamifiedTowerIso.lean)**: Proves sharp annihilated cancellation and injectivity of the ramified tower encoding (`poly_towerEncode_mul_pow_trunc`, `poly_towerEncode_zero_of_annihilated`, `poly_towerEncode_injective_zero`, `poly_towerEncode_injective`), exact two-sided isomorphism $\Psi \circ \Phi = \mathrm{id}$ (`poly_towerDecode_encode`), full $E$-algebra ring laws (`poly_towerDecode_add`, `poly_towerDecode_act`, `poly_towerDecode_embed`, `poly_towerDecode_param_pow`, `polyTowerShiftVec`, `poly_towerEncode_mul_X`), residue projection (`poly_ramified_residue_proj`), constructive ramified kernel lift and vanishing (`polyRamifiedKernelLow`, `polyRamifiedKernelHigh`, `polyRamifiedKernelQuot`, `poly_ramified_kernel_lift`, `poly_ramified_kernel_zero`), `jetMap` naturality (`jet_map_polyRamifiedMod`, `jet_map_polyTowerEmbed`, `jet_map_polyTowerEncode`), and scalar root-evaluation transport (`poly_eval_ramified_param_pow_top`, `polyTowerEvalSum`, `poly_eval_towerEncode_of_root`, `poly_eval_ramified_decomp_of_root`), with zero `GRH` dependencies.

[SubstitutionHom](SubstitutionHom.lean): the universal property of the
substitution packet (ℤ/q)[Y]/(f₀(Y)^D − Z). If an element X of any packet of
the same modulus satisfies f₀(X)^D = Z(X), it satisfies the relation
(`substitution_root`) and evaluation at X is a coefficient homomorphism
(`substitution_hom`). `low_power_vector`: the low part of f₀^D is the vector
of its first F coefficients.

[TowerTruncation](TowerTruncation.lean): `tower_truncation_hom`, evaluation
at the generator maps (ℤ/q)[Y]/(f₀(Y)^D) to (ℤ/q)[Y]/(f₀(Y)^I) for I ≤ D.

[CoefficientMapComposition](CoefficientMapComposition.lean): `composeBody`
and `coeff_hom_comp`, the composite of two coefficient homomorphisms is one.
- **[`PolyRamifiedTowerRing`](PolyRamifiedTowerRing.lean)**: Equips the $f_0$-adic coordinate vector space $E^D$ with constructive ring multiplication (`polyTowerVecMulE`, `polyTowerVecMulX`, `polyTowerVecMulPowX`, `polyTowerVecMulLoop`, `polyTowerVecMul`, `poly_towerEncode_mul`, `poly_towerDecode_mul`, `poly_towerVecMul_comm`, `poly_towerVecMul_assoc`, `poly_towerVecMul_add_left`, `poly_towerVecMul_unit_left`), constructs the residue quotient homomorphism onto $\mathcal{A}/I$ (`polyRamifiedResProj`, `poly_ramifiedResProj_add`, `poly_ramifiedResProj_mul`, `poly_ramifiedResProj_encode`, `poly_ramifiedResProj_decode`, `poly_ramifiedResProj_eq_iff_coords`, `poly_ramifiedResProj_eq_of_mul_pow`), and proves ideal nilpotence, unit lifting, Nakayama's lemma, and Hensel root lifting/uniqueness in $\mathcal{A}$ (`polyRamifiedIdealWitness`, `poly_ramified_ideal_pow_D`, `poly_ramified_ideal_nilpotent`, `polyRamifiedTailEncode`, `poly_ramified_nilpotent_of_coord0`, `polyRamifiedUnitInv`, `poly_ramified_unit_lift`, `poly_ramified_unit_lift_of_coord0`, `poly_ramified_nakayama`, `polyRamifiedPrincipalQuot`, `poly_ramified_ideal_principal_of_unit`, `poly_ramified_hensel_lift_of_ideal`, `poly_ramified_hensel_unique_of_ideal`), with zero `GRH` dependencies.

[TowerResidueHom](TowerResidueHom.lean): the residue map of the tower packet
(ℤ/q)[Y]/(f₀(Y)^D − pU), p ∣ q. `tower_residue_hom`: reduction modulo p
followed by evaluation at the generator of (ℤ/p)[Y]/(f₀(Y)^I), I ≤ D, is a
coefficient homomorphism (body `composeBody projectBody packedEvalBody`).
`packed_eval_entries`: evaluation in a packet of modulus p sees entries
modulo p. `relation_eval`: the relation vector over ℤ/q evaluates there as
the relation vector over ℤ/p.
- **[`PolyRamifiedTowerCRT`](PolyRamifiedTowerCRT.lean)**: Constructive primary Chinese Remainder Theorem splitting and ramified-tower ring compatibility across coprime moduli (`polyUnitAddActPowWit`, `poly_modPow_unit_add_act`, `polyBezoutPowLeftU/V`, `polyBezoutPowU/V`, `poly_bezout_pow_left`, `poly_bezout_pow`, `poly_bezout_pow_left_mod_act`, `poly_bezout_pow_mod_act`, `jet_map_polyBezoutPow*`), CRT compatibility with polynomial composition, nilpotence, unit projections, Newton root/inverse lifting, and tower evaluation (`poly_crt_compMod`, `poly_crt_compMod_zero_of_components`, `poly_crt_compMod_proj_left/right`, `poly_crt_nilpotent_of_components`, `poly_crt_nilpotent_proj_left/right`, `poly_crt_unit_proj_left/right`, `poly_crt_newtonRoot`, `poly_crt_newtonInv`, `poly_crt_eval_left/right`), primary Hensel splitting of ramified tower moduli with `p`-adic and power-difference witnesses (`polyPowSubActWit`, `poly_sub_power_of_sub_act`, `polyRamifiedSplitG/H/U/V/PertG/PertH`, `poly_ramified_primary_split`, `poly_ramified_primary_split_nilp_left/right`, `poly_ramifiedMod_crt_split`, `poly_padic_ramified_primary_split`), and compatibility with residual projections, simple root splitting/recombination, and tower embeddings (`poly_ramifiedResProj_crt_left/right`, `poly_ramifiedResProj_crt`, `poly_ramified_crt_root_split`, `poly_ramified_crt_root_combine`, `poly_towerEmbed_crt_proj_left/right`, `poly_towerEmbed_crt`), with zero `GRH` dependencies.

[ScalarInclusion](ScalarInclusion.lean): the scalars of a packet as the image
of the dual numbers (ℤ/q)[ε]/(ε²). `scalar_hom`: evaluation at the zero
element of any monic packet of modulus q is a coefficient homomorphism from
the dual numbers. `scalar_hom_value`: its value on a vector B is B₀·1.

[ScalarDivision](ScalarDivision.lean): division with remainder of scalar
polynomials, valid after evaluation in any packet. For sequences of numbers g
(monic of degree d over ℤ/q) and c, `scalarQuotient` and `scalarRemainder` are
sequences of numbers t, a with c(X) = t(X)·g(X) + a(X) at every element X of
every monic packet of modulus q (`scalar_division`; c read below degree d + m,
deg t < m, deg a < d). The division is carried out for jets over the dual
numbers and transported by `scalar_hom`. `jet_map_scalar_image`: a coefficient
homomorphism sends the scalar image of a sequence to the scalar image of the
same sequence. `scalar_jet_image`, `scalar_jet_eval`: the transported jet is
the scalar image of the constant coordinates (`constantCoordinates`).
`tower_eval_poly_trunc`: evaluation below the truncation degree.

[ResidueKernel](ResidueKernel.lean): the kernel of a residue map of a monic
packet. Let ρ be a coefficient homomorphism from a monic packet of modulus q
and degree F, with generator Y, to a monic packet of modulus p ∣ q and degree
G ≤ F, with generator y, such that ρ(Y) = y and g(y) = 0 for a monic scalar
polynomial g of degree G. `residue_kernel`: every c with ρ(c) = 0 is
c = t(Y)·g(Y) + p·h(Y), with t = `scalarQuotient` and h = `residueCofactor`.
`residue_zero_multiple`: a sequence that vanishes modulo p below G evaluates
to p·h(X) at every element of every packet whose modulus is a multiple of p.
`divisible_of_residue_zero`, `packed_eval_length_congr`.

[TowerKernelLift](TowerKernelLift.lean): the kernel lift of the tower packet
(ℤ/q)[Y]/(f₀(Y)^D − pU₀), p ∣ q, X = f₀(Y), U₀V = 1, I + E = D.
`tower_kernel_lift`: every c whose image under the residue map of
`tower_residue_hom` is zero is c = X^I·e with e = `towerCofactor`
= t(Y) + X^E·V·h(Y), where t, h are the sequences of `residue_kernel` for
g = f₀^I. `tower_residue_generator`: the residue map sends the generator to
the generator. `tower_residue_nilpotent`: f₀^I vanishes at the generator of
(ℤ/p)[y]/(f₀(y)^I). `packed_eval_scalar_power`: the scalar power A^I
evaluated at X is A(X)^I. `tower_eval_scalar`. `tower_kernel_lift_monic`:
the same statement with f₀ monic of degree a given once, as a fact about
its coefficient sequence modulo q.

[MonicSequence](MonicSequence.lean): a sequence of numbers A with A_a ≡ 1 and
A_i ≡ 0 modulo q for a < i < N has, in every monic packet whose modulus p
divides q, a scalar image that vanishes above a (`scalar_image_vanish`), has
the unit at a (`scalar_image_top`), and is a monic polynomial jet of degree a
(`scalar_image_monic`). `scalar_image_reduced`.

[TowerKernelJet](TowerKernelJet.lean): the kernel lift of the tower packet for
pairs and for jets. `tower_kernel_row`: two elements x, y with the same
residue satisfy x = y + X^I·e, e = `towerCofactor` at x − y.
`tower_kernel_jet`: two jets P, Q over the tower packet with the same residue
jet satisfy 0 + P = Q + X^I·`towerCofactorJet`, the statement that `kernel_jet`
gives for a residue field of degree one. `tower_kernel_jet_monic`: the same
with f₀ monic as a sequence of numbers modulo q. `coeff_map_difference`: a
coefficient homomorphism to modulus p kills the difference of two elements
with the same image. Substitution lemmas for
`lowPower`, `substitutionVector`, `scalarQuotient`, `scalarRemainder`,
`residueCofactor`, `towerCofactor`.

[TowerWordResidual](TowerWordResidual.lean): the residual of the tower packet
for jets with a zero initial segment and for words. `tower_residual_jet`: two
jets with the same residue jet, both zero below b, differ by X^I times a jet
that is zero below b (`towerResidualJet`, the cofactor jet cut below b).
`tower_word_residual`: for a jet supported on the word positions and the
table of a low word, the quotient is the table of a low word
(`towerWordResidual`). This is `packet_word_residual` for a residue field of
any degree.

[TowerScalarUnit](TowerScalarUnit.lean): the tower packet
(ℤ/q)[Y]/(f₀(Y)^D − p·u) with a scalar unit u, uv ≡ 1 modulo q.
`pred_rem_of_dvd`: q − 1 ≡ p − 1 modulo p for every positive multiple q of p.
`monic_scalar_unit_inverse`: the scalars u·1 and v·1 are inverse in every monic
packet of modulus q. `tower_kernel_lift_scalar`, `tower_word_residual_scalar`:
the kernel lift and the word residual with hypotheses on numbers only (p ∣ q,
the degrees, the truncation order, the monic coefficient sequence of f₀
modulo q, uv ≡ 1).

[TowerSourceLift](TowerSourceLift.lean): the source jet of the tower packet as
a perturbed source jet. `tower_source_lift`: if the exponent jet P of a source
jet W·exp(P) has the residue jet of the table of a low word B, then
W·exp(B + X^I·Ew) = W·exp(P) with Ew = `towerWordResidual` a low word. This is
the content of the network lift of the completion, for a residue field of any
degree and X = f₀(Y). `tower_source_lift_scalar`: the same for a scalar unit,
with hypotheses on numbers only. `jet_exponential_congr`.

- **[`PolyRamifiedTowerFrobenius`](PolyRamifiedTowerFrobenius.lean)**: Constructive characteristic-$p$ Frobenius theory, $p$-adic power lifting, Teichmüller lifts and roots of unity, primitive-element power-basis recovery ($\gamma = w + X$, Proposition `fr:prop:monic`), and exact Fourier orthogonality/contraction over monic quotient rings and ramified towers $\mathcal{A} = (R[T]/(T^N))/(f_0(T)^D - z U_0(T))$ (`polyModBinomPair/Cell/Row`, `poly_modPow_binomial`, `poly_modPow_frobenius_*`, `poly_compMod_frobenius_*`, `poly_ramified_frobenius_root(_eq_hensel)`, `polyModPrime*Wit`, `poly_modPow_add_prime_*`, `poly_modPow_congr_prime_power_*`, `poly_ramified_pow_congr_of_ideal`, `polyTeichmullerLift`, `poly_teichmuller_*`, `poly_modGeoSum_zero_of_root`, `poly_modGeoSum_dvd_of_root`, `polyRamifiedPrimElem`, `polyPrimRecoverW/X`, `poly_primElem_recover_W/X`, `polyFourierEntry/Gram/Form/Contract`, `poly_ramified_fourier_gram_diag*`, `poly_ramified_fourier_gram_off`, `poly_ramified_fourier_form_contraction*`, `poly_ramifiedResProj_fourierContract`, `poly_ramified_fourier_lift_contraction`), with zero `GRH` dependencies.

[TowerSeparable](TowerSeparable.lean): the root lift of the tower packet from
separability in the residue field. `tower_separable`: from a sequence of
numbers s with f₀′(y)·s(y) = 1 in k = (ℤ/p)[y]/(f₀), the pair u₀ = s(Y), b₀
with 1 − f₀′(Y)·u₀ = f₀(Y)·b₀ that `tower_root` assumes; b₀ is the cofactor of
the kernel lift with I = 1. `tower_root_separable`, `tower_inclusion_separable`:
the exact root of f₀ and the embedding of E = (ℤ/q)[w]/(f₀), for q = p^k and a
scalar unit, with that inverse as the only hypothesis that is not a fact about
numbers. `coeff_map_packed_deriv`: a coefficient homomorphism commutes with
the evaluation of the formal derivative.

[TowerResidueExact](TowerResidueExact.lean): exactness of the residue sequence
of the tower packet. `tower_residue_power_zero`: ρ(X^I·e) = 0.
`tower_residue_shift`: ρ(b + X^I·e) is the reduced vector of ρ(b).
`tower_residue_section`: ρ(b(Y)) is the reduced vector of b, so ρ is onto.
`tower_residue_parameter`: the homomorphism, ρ(Y) = y and f₀(y)^I = 0 in one
statement, with q − 1 ≡ p − 1 derived from p ∣ q.

[SeparableCertificate](SeparableCertificate.lean): separability of a monic
polynomial from a certificate on numbers. `derivativeSequence`: the
coefficient sequence of the formal derivative; `packed_deriv_as_eval`:
`packedDeriv` is the evaluation of that sequence. `packed_eval_certificate`:
if G ≡ P + 1 modulo p coefficient by coefficient, then G(X) = P(X) + 1 at
every element of every monic packet of modulus p. `separable_of_certificate`:
sequences s, t with f₀′·s ≡ f₀·t + 1 modulo p (products by `scalarPolyMul`)
give f₀′(y)·s(y) = 1 in the residue field (ℤ/p)[y]/(f₀).
`tower_root_certificate`, `tower_inclusion_certificate`: the exact root of f₀
and the embedding of E = (ℤ/q)[w]/(f₀) into the tower packet, for q = p^k and
a scalar unit, with hypotheses on numbers only.

[SumNormalization](SumNormalization.lean): sums of coefficient vectors with no
normalization hypothesis on the summands. `coeff_add_one_scaled`:
(1·A) + B = A + B. `coeff_zero_add_any`: 0 + A = 1·A.
`coeff_add_reduced_any`: 1·(A + B) = A + B. `coeff_add_inverse_any`:
A + (q − 1)·A = 0.

[UnitLift](UnitLift.lean): inverting an element that is a unit up to a
nilpotent defect, in any monic packet. `unit_lift`: if c·w = 1 − n and
n^t = 0, then c·(w·(1 + n + ⋯ + n^(t−1))) = 1 (the sum is `geometric`).
`defect_of_difference`: from 1 − c·w = n to c·w = 1 − n. `scaled_nilpotent`:
(p·h)^k = 0 when q ∣ p^k. `unit_lift_scaled`: an element that is a unit
modulo p is a unit. `unit_reduced`: the unit is a reduced vector.

[TowerUnitLift](TowerUnitLift.lean): units of the tower packet
(ℤ/q)[Y]/(f₀(Y)^D − pU₀). `tower_unit_defect`: if the residues of c and w in
the field k = (ℤ/p)[y]/(f₀) are inverse, then 1 − c·w = X·b with b the
cofactor of the kernel lift for I = 1. `tower_unit_lift`: for q = p^k and a
scalar unit, c·(w·(1 + n + ⋯ + n^(Dk−1))) = 1 with n = X·b; so an element
whose residue in k is invertible is a unit, with an explicit inverse.

[PacketUnitLift](PacketUnitLift.lean): units of a monic packet from units
modulo p, for p ∣ q and q ∣ p^k. `vector_multiple_of_residue_zero`: a reduced
vector that vanishes modulo p is p times its coordinatewise quotient.
`packet_unit_lift`: if the reductions of c and w (`projectBody`, the
homomorphism `full_hom`) are inverse modulo p, then
c·(w·(1 + n + ⋯ + n^(k−1))) = 1 with n = p·h, h the quotient of 1 − c·w by p.

[TowerRootResidue](TowerRootResidue.lean): the embedding of E into the tower
packet is a section of the residue field. `tower_root_residue`: the exact root
W of f₀ has residue y in k = (ℤ/p)[y]/(f₀). `tower_inclusion_residue`: the
residue of e(W) is the reduced vector of e modulo p, so the composite
E → 𝒜′ → k is the reduction of coefficients.

[SumCancellation](SumCancellation.lean): `coeff_add_cancel_left`: C + A = C + B
gives A = B for reduced A, B, with nothing asked of C.
`coeff_add_one_scaled_right`: A + (1·B) = A + B. `geometric_partial`:
G_t + n^t = 1 + n·G_t for the geometric sum G_t = 1 + n + ⋯ + n^(t−1).

[UnitLiftTwoStep](UnitLiftTwoStep.lean): `unit_lift_two_step`: in a monic
packet with q ∣ p^k, if c·w + m + p·H = 1 and m^D = p·Z, then c is a unit,
with inverse (w·G)·(1 + n + ⋯ + n^(k−1)), G = 1 + m + ⋯ + m^(D−1),
n = p·(H·G + Z). A unit modulo an ideal (m, p) with m nilpotent modulo p; no
binomial expansion is used.

[TowerParameterUnit](TowerParameterUnit.lean): `tower_parameter_unit`: the
vector U₀ of the tower relation f₀(Y)^D = pU₀, q = p^k, is a unit of the tower
packet as soon as its residue in k = (ℤ/p)[y]/(f₀) is invertible, with an
explicit inverse. The proof uses `residue_kernel`, which needs no inverse of
U₀, and `unit_lift_two_step`.

[ScalarAdicExpansion](ScalarAdicExpansion.lean): the g-adic expansion of a
scalar polynomial, valid after evaluation in any packet. For g monic of degree
a and c read below degree a·D, `adicDigits` are sequences of numbers d_j,
j < D, of length a, and `adicRows` is the jet of their values d_j(X).
`scalar_adic_expansion`: c(X) = Σ_{j<D} g(X)^j·d_j(X) at every element X of
every monic packet of modulus q, the right side being `towerEval` at the
point g(X). `packet_adic_rows`: every element of a monic packet of degree a·D
is Σ_j g(Y)^j·d_j(Y), its rows in the basis Y^i·g(Y)^j. `scalar_adic_step`,
`scalar_adic_prefix`: the induction. `scalar_image_eval_monic`,
`scalar_image_eval_trunc`: evaluation of transported scalar images. The
expansion is `polyAdicPrefix`, carried out over the dual numbers.

[TowerRows](TowerRows.lean): the residue map of the tower packet on rows.
`tower_residue_rows`: the residue of an element c = Σ_{j<D} X^j·d_j(Y) in
(ℤ/p)[y]/(f₀(y)^I) is the tower evaluation at f₀(y) of the first I rows,
transported by the residue map; `tower_residue_row_at`: the transported row j
is d_j(y), the digit read modulo p. `coeff_map_tower_eval`: a coefficient
homomorphism commutes with `towerEval`. `tower_eval_nilpotent`: a tower
evaluation at a point whose I-th power vanishes reads only the first I rows.

[TowerResidueSquare](TowerResidueSquare.lean): unifies the I = 1 tower
relation with `residueVector` (`scalarPow_one_at`,
`coeffScale_one_scalarPow_one`, `substitutionVector_one_eq_residueVector`,
`generatorRelation_one_eq_residue`), provides general `coeffHom` scalar and
evaluation transport (`coeff_hom_scalar_basis`, `packed_eval_reduce_vec`),
packages the ramified tower packet conditions `1 ≤ F`, `R < q^F`, `X^D = pU₀`,
and `U₀V = 1` (`tower_packet_spec`, `tower_packet_spec_scalar`,
`tower_packet_spec_of_residue_inv`), and proves the commutative residue square at
arbitrary truncation 1 ≤ I ≤ D for all units (`tower_truncation_kernel_p`,
`tower_root_residue_unit`, `tower_inclusion_residue_square_unit`)
and for scalar units (`tower_root_residue_I`, `tower_inclusion_residue_square`,
`tower_inclusion_residue_square_certificate`), showing via `hensel_root_unique`
in 𝒜̄ = (ℤ/p)[y]/(f₀(y)^I) that embedding e ∈ E at the Hensel root W and
reducing modulo `(p, X^I)` equals evaluating e at `y^{p^m}` when `ȳ^{p^m} = ȳ`
in k.

[TowerFourierContract](TowerFourierContract.lean): lifts `weightedSum`
coefficient-homomorphism transport (`jet_map_scale_monic`, `jet_map_weighted_sum`),
arbitrary-nilpotent routed pair/gap contraction (`jet_mul_act_unit`, `routed_pair_at`,
`coupled_edge_at`, `coupled_target_at`, `gram_route_pair_resolution`,
`gap_family_coupled_resolution`), and characteristic-`p` `gapSeries` transport
(`jet_map_gap_series`) to arbitrary-degree ramified towers: propagates `separatedPowers`
from `k = (ℤ/p)[ȳ]/(f₀)` into `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)` via `residue_inclusion`
(`tower_residue_fourier_data`, `tower_residue_fourier_gram`,
`tower_residue_fourier_gram_copies`, `tower_residue_fourier_resolution`), bridges
Hensel-embedded `E`-coefficients with `residue_inclusion` images (`tower_residue_coeff_from_E`),
and lifts weighted source-row exponential identities in `𝒜' = (ℤ/q)[Y]/(f₀(Y)^D − p U₀)`
across `tower_source_lift` (`tower_weighted_source_lift`,
`tower_weighted_source_lift_scalar`).

[TowerAdicUniqueness](TowerAdicUniqueness.lean): coordinatewise `p`-divisibility/reduction bridge (`dvd_of_scale_one_zero`, `scale_one_zero_of_dvd`, `scale_one_eq_of_rem_eq`, `rem_eq_of_scale_one_eq`, `rem_eq_of_scale_basis_eq`, `dvd_of_scale_basis_zero`, `resid_zero_of_mod_p`, `packed_eval_coeff_add`), uniqueness and constructive recovery of `f₀(Y)`-adic digits in a monic packet of degree `D · a` (`packet_adic_digits_unique`, `adicDigitsTable`, `packet_adic_digits_recover`), and Hensel roots/embeddings for arbitrary units `U₀` (`tower_root_unit`, `tower_inclusion_unit`, `tower_root_unit_of_residue_inv`, `tower_inclusion_unit_of_residue_inv`).

[TowerEBasis](TowerEBasis.lean): power-shift difference between `Y` and `W = Y + X · C` (`packedEvalShiftDiff`, `packed_eval_shift_diff`), `E`-linear tower evaluation (`towerEImages`, `towerEEval`, `tower_e_images_at`, `tower_e_eval_congr`, `tower_e_eval_reduced`, `tower_e_eval_zero`, `tower_e_eval_add`, `tower_e_eval_scale`, `tower_e_prefix_succ`), and constructive `k`-pass `D`-step `E`-basis coordinate extractor (`towerEDigits`, `tower_e_expansion`, `tower_e_digits_reduced`).

[TowerEUniqueness](TowerEUniqueness.lean): residue transport of `E`-images (`tower_e_image_residue`), mod-`p` annihilation (`tower_e_zero_mod_p_of_res`, `tower_e_zero_mod_p`), and Hensel-lifted `ℤ/p^k` uniqueness and round-trip recovery of `E`-basis coordinates (`tower_e_unique_zero`, `tower_e_unique`, `tower_e_digits_eval`).

[TowerRingIso](TowerRingIso.lean): coefficient-homomorphism transport of `towerMul` (`jet_map_tower_mul`), ring isomorphism `E[X]/(X^D − p u_E) ≅ 𝒜'` on `towerEEval` and `towerEDigits` (`tower_e_eval_act`, `tower_e_eval_mul`, `tower_e_digits_add`, `tower_e_digits_scale`, `tower_e_digits_act`, `tower_e_digits_mul`), and explicit `X`-carry shift rules (`towerShiftX`, `tower_e_eval_shift_X`, `tower_e_digits_mul_X`, `tower_e_digits_mul_X_general`).

[TowerModuleBasis](TowerModuleBasis.lean) proves truncation residue compatibility (`tower_e_digits_residue`, `tower_base_residue_hom`, `tower_e_digits_residue_mul`) and the general-`k` `E`-module base retraction (`towerBaseRetract`, `tower_base_retraction`).

[TowerMatrixBridge](TowerMatrixBridge.lean): binary-program matrix mapping (`mappedRow`, `mappedMatrix`, `mapped_row_at`, `mapped_matrix_at`, `mapped_matrix_scale_eq`), general `coeffHom` transport of weighted linear-form sums into `gapFamily` (`homFormInput`, `homFormInputs`, `hom_form_sum`), residue-field-to-`𝒜̄` separation and general-unit `E`-matrix residue compatibility (`tower_residue_separated_powers`, `tower_residue_separated_powers_sub`, `tower_residue_coeff_from_E_unit`, `tower_embedded_matrix_residue_unit`), and tower cleared-scalar bridges (`tower_block_coefficient_target`, `tower_scaled_entry_target`, `tower_cleared_scalar_from_E`, `tower_cleared_scalar_retract`).

[TowerRetractMap](TowerRetractMap.lean): binary-program packaging of the `E`-module base retraction (`towerRetractData`, `towerRetractBody`, `tower_retract_body_at`), formal `coeffRetraction`, `homNatScale`, and dilation/source/rescaling witnesses (`tower_coeff_retraction`, `tower_hom_nat_scale`, `tower_word_dilation_descent`, `tower_retract_source_at`, `tower_retract_word_rescale`), and normalized word read / cleared-scalar vector recovery (`tower_normalized_read_source_lift`, `tower_normalized_read_scaled_target`, `tower_e_digits_eq_cleared_scalar`).

[TowerRamifiedBase](TowerRamifiedBase.lean): constructive multiplicative Newton `D`-th root modulo nilpotent `(z)` (`dthRootData`, `dthRootT`, `dthRootA`, `dthRootZp`, `dthRootT_reduced`, `dth_root_of_nilpotent_shift`), general-unit residue square and tower unit adjustment (`tower_root_residue_of_unit`, `tower_inclusion_residue_of_unit`, `packed_eval_low_relation_indep`, `tower_unit_adjust`, `tower_unit_adjust_at_root`), and ramified quadratic bases over arbitrary unramified or scalar units (`tower_ramified_quadratic_of_eq`, `tower_ramified_quadratic_unit`, `tower_ramified_quadratic_scalar`).

[TowerHenselLifts](TowerHenselLifts.lean): `E`-ring residue-field reduction and Hensel lifts of units, `H`-th roots of unity, separated powers, and square roots modulo odd `p` (`e_res_eval_eq_scale`, `e_residue_zero_multiple`, `tower_e_unit_lift`, `tower_e_root_of_unity`, `tower_e_separated_at`, `tower_e_separated_powers`, `tower_e_square_root`, `tower_e_neg_scalar_sqrt`), plus embeddings and ramified quadratic lifts from residue-field square roots (`tower_root_of_unity_embed`, `tower_square_root_embed`, `tower_ramified_quadratic_of_residue_sqrt`).

[TowerFourierWordRead](TowerFourierWordRead.lean): cyclotomic tower resolution and weighted source lifts over `TowerFourierContract` (`tower_cyclotomic_fourier_resolution`, `tower_cyclotomic_weighted_source_lift`, `tower_cyclotomic_weighted_source_lift_scalar`), normalized cyclotomic word reading and retraction invariance (`tower_cyclotomic_normalized_read_target`, `tower_cyclotomic_normalized_read_of_retract`), exponential unit-shift transport (`jet_piece_unit_shift`, `jet_main_term_unit_shift`, `jet_exponential_unit_shift`), and normalized read preservation under unit-adjusted ramified generators (`tower_unit_adjust_residual_eq`, `tower_unit_adjust_degree_factor`, `tower_unit_adjust_normalized_read_entry`, `tower_unit_adjust_normalized_read`).

[FourierFirstBlock](FourierFirstBlock.lean): generic Kronecker first-block word addresses and ordered-pair injectivity (`firstBlockWord`, `firstBlockAddress`, `first_block_word_valid`, `first_block_address_lt`, `first_block_word_digit`, `first_block_address_injective`), `wordVarTable` first-block expansion of `formPairing` and column-Frobenius/scalar symmetry (`wordVarTable`, `word_var_table_at`, `word_var_pair_product`, `pairMonomialBody`, `pair_monomial_at`, `form_pairing_word_vars`, `form_pairing_first_block_entry`, `fixed_frobenius_gram_symmetric`, `scalar_frobenius_gram_symmetric`, `scalar_form_pairing_first_block_symmetric`), cyclotomic negative-power route non-involution and generic first-block impossibility of matching scalar-entry packets (`coeff_unit_ne_zero`, `negative_power_route_square_residue`, `negative_power_route_not_involution`, `tower_fourier_first_block_entry`, `fourier_first_block_asymmetry`, `fourier_first_block_not_scalar`), and the concrete four-site witness `p = 3, H = 5, d = 4` (`prime_five`, `phi_five`, `four_site_asymmetry_p3_H5`, `four_site_not_scalar_p3_H5`).

[TowerPrescribedPoly](TowerPrescribedPoly.lean): generic word-encoded monic polynomials (`monicWordSeq`, `monic_word_seq_low`, `monic_word_seq_top`, `monic_word_seq_high_dvd`, `monic_word_seq_generator_relation`, `monic_word_seq_generator_relation_one`, `monic_word_seq_e_separated_powers`, `monic_word_seq_root_of_unity_embed`), concrete base-3 fifth-cyclotomic polynomial `Φ₅(X) = X⁴ + X³ + X² + X + 1` (`cyclotomic5Word`, `cyclotomic5Seq`, `cyclotomic5SepWord`, `cyclotomic5SepSeq`, `cyclotomic5_rel_eq`, `cyclotomic5_sum_zero`, `cyclotomic5_pow5`, `cyclotomic5_separated_powers`, `cyclotomic5_frobenius_pow`, `cyclotomic5_separable`), and unconditional 4-site `p = 3, H = 5` non-scalar pairing and tower root-of-unity witnesses eliminating `separatedPowers`/`separable` hypotheses (`four_site_unconditional_asymmetry_p3_H5`, `four_site_unconditional_not_scalar_p3_H5`, `four_site_e_root_of_unity_p3_H5`, `four_site_tower_root_p3_H5`).

[TowerMonicLift](TowerMonicLift.lean) identifies the generator relation
with the one used by multiplication matrices. Given an inverse of
`H` modulo `p`, [TowerMonicRoot](TowerMonicRoot.lean) lifts an H-th root
with separated powers to modulus `p^k`. The lifted root reduces to
the original coordinates and its powers remain separated. For prime
`p` and `d ≥ 2`, use `prescribed_lifted_root` with the selected word
at precision one.

[WordFieldEvaluation](WordFieldEvaluation.lean) transports coefficient
operations to a valid finite field presentation.
[WordFieldCode](WordFieldCode.lean) transfers a period back to the
coefficients. [WordFieldSeparation](WordFieldSeparation.lean) transfers
the inverse of `1 − x` for a nonzero `x ≠ 1`. For any positive divisor
`m` of `p^d − 1`, [WordFieldRoot](WordFieldRoot.lean) constructs an
m-th root with separated powers in the coefficient ring modulo `p`.

[WordRootLift](WordRootLift.lean) computes the inverse of the period
modulo `p` and lifts the chosen field root for `d ≥ 2`. For prime
`p` and positive `D` with `p ∤ D`, suppose `2^j ∣ D` and
`2^j ∤ p + 1`. Then [OppositeOrderRoot](OppositeOrderRoot.lean)
takes `d = ord_D(−p)` and constructs a separated D-th root at every
positive precision. Each lift reduces to the same field root modulo `p`.

For odd `p`, even degree and `X² + δ` rootless modulo `p`,
[WordFieldSquare](WordFieldSquare.lean) supplies the inputs to
[TowerMonicSquare](TowerMonicSquare.lean). The result in
[WordSquareLift](WordSquareLift.lean) is a square root of `−δ` and
its inverse at any positive precision. In degree `ord_D(−p)`,
[OppositeOrderSquareLift](OppositeOrderSquareLift.lean) gives both
roots in one quotient under the same dyadic assumptions as the
root of unity.

[MonicPacketArithmetic](MonicPacketArithmetic.lean) reads the unit,
products and powers in a monic quotient over any modulus at least two.
[WordFieldEvaluation](WordFieldEvaluation.lean) gives the field specialization.
[MonicPacketRoots](MonicPacketRoots.lean) transfers period, inverse and
square equations and compares packed digits with the field code.
[StandardOppositeWords](StandardOppositeWords.lean) supplies a D-th
root and, in the inert case, a square root of `−δ` and its inverse
in the same degree `ord_D(−p)` at every positive precision.

[StandardOppositeBasis](StandardOppositeBasis.lean) constructs the
signed basis of size `2φ(D)` in degree `ord_D(−p)` under the dyadic
and inert hypotheses. At any positive precision it gives both the
matrix and its inverse, together with their reductions modulo `p`.

[TwistedBlocks](TwistedBlocks.lean) factors a sum over `m` blocks of
width `w` into the geometric sum of the block ratio and the first block
sum. For periodic scalar weights on powers of `W`, the ratio is `W^w`.
Use `fold_periodic_powers_zero` with `W^(w m) = 1` and a witness of
`separatedFromOne` for `W^w`.

[CoprimePowers](CoprimePowers.lean) preserves `separatedPowers` of
period `D ≥ 1` when the exponent is coprime to `D`. For `D = m w`,
`m ≥ 2` and `w ≥ 1`, use `separated_root_of_factor` to show that
`A^w` has period `m` and is separated from one.

[ScalarPowerExchange](ScalarPowerExchange.lean) turns the weighted
sum of the row totals into a sum of columns, each weighted by `W^i`
at row `i`. The two programs for a cell need agree only within the
specified rectangle.

[ScalarPowerDelta](ScalarPowerDelta.lean) evaluates the sum of
`c(i) W^i` for `i < m` when `c(i) = a [i = j]` and `j < m`. It also
handles the zero function, including the empty sum.

[ScalarPowerCalculus](ScalarPowerCalculus.lean) permits pointwise
replacement of weights by congruent representatives. To combine
columns with a common eigenvalue for the row of powers use
[PowerCombination](PowerCombination.lean).

[ScalarPowerReading](ScalarPowerReading.lean) derives separated
powers at precision one from exact period
modulo a prime. Use `scalar_power_read` to
evaluate a power sum at a scalar, then
`coeff_scalar_at_zero` to read its residue.

[PackedScalarPower](PackedScalarPower.lean) reads the coefficient
sequence of a scalar power sum in ascending degree order.
[MonicScalarPower](MonicScalarPower.lean) uses the equation for the
`k`th power to evaluate the monic algebra of width `k ≥ 2` in another
coefficient algebra. The source and target widths may differ.

[ColumnPowerProduct](ColumnPowerProduct.lean) factors the evaluation
of a weighted column sum. Use `column_power_product_reverse` when the
remaining terms are stored in reverse order. The reversal lemma
`fold_reflect` also covers length zero.

[ScalarPowerAffine](ScalarPowerAffine.lean) transports pointwise
congruences `hᵢ ≡ fᵢ + a gᵢ` to exact affine identities on power sums.

[QuadraticProduct](QuadraticProduct.lean) expands `(G + B H)(K + B L)`
given `B² = c · 1` or the modular equation `B² + δ · 1 = 0`.
[MonicQuadraticProduct](MonicQuadraticProduct.lean) accepts a negative
multiple of the constant basis vector as the square of `B`.

[StandardOppositePoint](StandardOppositePoint.lean) links the lifted
coefficient vector at label `i` to its packed word. Under the dyadic
and coprimality assumptions the point has separated powers for
`i < φ(D)` at every positive precision.

[PackedWordEvaluation](PackedWordEvaluation.lean) compares the
Horner scan of a word with evaluation of its coefficient sequence.
The input length can differ from the degree of the monic relation.
Use `signed_value_eq_scalar_power` for a pair of generated sequences.

[ScalarPowerSupport](ScalarPowerSupport.lean) reduces a power sum
supported at `j` modulo `q` to a scalar multiple of `W^j`.

[ScalarPowerMap](ScalarPowerMap.lean) keeps the same natural coefficient
program when mapping a power sum between two algebras.

[ConjugateRoots](ConjugateRoots.lean) preserves separation under inversion
and proves that negating both factors leaves a product unchanged.

[WordDerivativeDigits](WordDerivativeDigits.lean) packs the derivative
of a prescribed monic sequence. The sequence need only include the
leading digit.

[WordFieldInverse](WordFieldInverse.lean) evaluates the digits of
the inverse of a nonzero packed word. [WordDerivativeInverse](WordDerivativeInverse.lean)
applies this to the derivative of a defining polynomial of degree `d ≥ 2`.
Padding the sequence beyond its leading digit leaves the inverse unchanged.

[WordFieldFrobenius](WordFieldFrobenius.lean) proves `X^(p^d) = X`
for reduced vectors over a valid field word, including the generator
when `d ≥ 2`.

[WordRootEmbedding](WordRootEmbedding.lean) specializes the root
evaluation map to a valid field word. It computes both Newton inverses
and uses the Frobenius identity for the generator. The tower parameter
still requires its own inverse.

[StandardOppositeEmbedding](StandardOppositeEmbedding.lean) uses
the even order of `−p` modulo `H` to obtain the field degree and
period bounds. For `1 ≤ I ≤ p²` the tower still needs a sufficiently
long sequence and an inverse for its parameter.

[WordTowerProjection](WordTowerProjection.lean) reduces the coefficients
and sends the generator to the generator. The projection allows
arbitrary `U` in the relation `f(Y)^D = pU`.

[MappedFourierCopies](MappedFourierCopies.lean) transports repeated
tables. Row forms also need compatible unit vectors.
[WordRootFourierCopies](WordRootFourierCopies.lean) applies the
embedding and projection in sequence and as a single map.

[SignedScalarUnits](SignedScalarUnits.lean) supplies the unit equation
for `−j` and `−j²` when `j` is the inverse of a nonzero residue at
full precision. [SignedScalarParameter](SignedScalarParameter.lean)
derives the sign and square identities from the power equations.

[WordTowerFrame](WordTowerFrame.lean) projects each repeated Fourier
block from degree `Da` to degree `Ia`. Its hypotheses include `UV = 1`
in the source tower and a scale denominator prime to `p`.

[WordTowerSquare](WordTowerSquare.lean) evaluates a square root of
`−δ` and its inverse at the Fourier tower generator. It uses an odd
residue prime, an even field degree, rootlessness of `X² + δ` modulo
`p` and the tower unit equation.

[InverseNormMap](InverseNormMap.lean) carries the equation
`Z^(p+1) g = 1 + pV` to the images of `Z,V` at the same precision,
keeping `g` fixed.

[ParameterPartPower](ParameterPartPower.lean) isolates `p^r` from
a block `X^r U^t` when `X^D = pU` and `U` is a unit.
[BlockCoefficientReadback](BlockCoefficientReadback.lean) reads
the constant coordinate of the resulting power comparison.
[WordBlockReadback](WordBlockReadback.lean) applies it at precision
`2d` for `d ≥ 1` to obtain integrality and the block coefficient
identity from one cleared equality.

[TranslatedRootEvaluation](TranslatedRootEvaluation.lean) maps the
quotient for `(Y² + δ)^D = pu` by evaluation.
[TranslatedParameterMap](TranslatedParameterMap.lean) sends `Y² + δ`
to a specified `X`. [TranslatedSquarePreimage](TranslatedSquarePreimage.lean)
constructs the evaluation point by lifting a square root of `−δ`.
[WordTowerTranslation](WordTowerTranslation.lean) applies this construction
to a tower over an even degree field extension.

[MonicScalarInverse](MonicScalarInverse.lean) recovers an inverse
of the scalar `u` modulo `q` from the constant coordinate of an
inverse vector. In a parameter packet this gives `p ∤ u`.

[WordTowerGrid](WordTowerGrid.lean) computes the Fourier product
using a rational prefix with the prescribed degree clearing.
[ScaledBlockAgreement](ScaledBlockAgreement.lean) converts a scaled
entry to a cleared block comparison when `X^D = pU`.

[MatrixArgumentAction](MatrixArgumentAction.lean) transfers a jet
rescaling to the rows. [FourierArgumentAction](FourierArgumentAction.lean)
applies this to any copied Fourier matrix with `L ≤ Qw`.
[ScaledArgumentUnit](ScaledArgumentUnit.lean) combines the argument
change with an inverse scalar at the given precision.

[MonicMultiplicationRows](MonicMultiplicationRows.lean) expands each
coordinate as a sum over basis vectors. [MonicCompanionStep](MonicCompanionStep.lean)
computes the generator action. [MonicMultiplicationTrace](MonicMultiplicationTrace.lean)
identifies the trace of multiplication by `Y` with the last coordinate
of `Y P′` modulo the monic polynomial `P`, even with repeated roots.

[TowerDerivativeEvaluation](TowerDerivativeEvaluation.lean) evaluates
the power rule under a support bound. [MonicSubstitutionCoefficients](MonicSubstitutionCoefficients.lean)
recovers the low coefficients after subtracting a scalar.
[MonicSubstitutionDerivative](MonicSubstitutionDerivative.lean)
computes the trace for `f(t)^D − pu` by a fixed projection with
cofactor `D f′(t)`. This works even when `D` is a nonunit.

[TowerWordTrace](TowerWordTrace.lean) reads the trace of multiplication
by `BY` in the top coordinate with cofactor `D f′(T) B` and fixed
twist `f(T)^(D−1)`. The monic word may have repeated roots.

[MonicDualWeight](MonicDualWeight.lean) computes the dual
monomials by descending Horner recursion. For `i < D` the top
coefficient of `Wᵢ Z` recovers the coefficient of `T^i` in `Z`
modulo `q`. This includes composite moduli.

[LinearFunctionalRules](LinearFunctionalRules.lean) specializes
linearity modulo `q`. [MonicFunctional](MonicFunctional.lean)
weights each dual monomial by the value on its ordinary monomial.
The top coefficient of the weighted product gives the functional
on the input. A projection applied after a shift likewise gives
a functional of the shifted input.

[TowerSlotFunctional](TowerSlotFunctional.lean) proves linearity
modulo `p^k` of each scalar coordinate of an in-range tower digit.
When the coefficient map sends the base scalar to the chosen tower
scalar, digit `D−1` of `X^(D−1) Z` recovers the corresponding
coordinate of the base retraction of `Z` at the same precision.

[TowerCopiedFourier](TowerCopiedFourier.lean): block-copied route tables (`copiedRouteMap`, `copiedRouteTable`, `copied_route_map_spec`, `copied_site_map`, `copied_routes`), block-copied Fourier tower resolution across general `TowerFourierContract` and monic word-encoded cyclotomic extensions (`tower_copied_fourier_resolution`, `tower_copied_cyclotomic_fourier_resolution`, `monic_word_seq_copied_cyclotomic_resolution`, `four_site_copied_fourier_resolution_p3_H5`), weighted and scalar source lifts (`tower_copied_weighted_source_lift`, `tower_copied_weighted_source_lift_scalar`, `tower_copied_cyclotomic_weighted_source_lift`, `tower_copied_cyclotomic_weighted_source_lift_scalar`), and normalized word reads preserving unit-adjusted and retracted carriers (`tower_copied_normalized_read_target`, `tower_copied_normalized_read_of_retract`, `tower_copied_unit_adjust_normalized_read`).

[FourierRankObstruction](FourierRankObstruction.lean): single-form outer-product pairings and 2×2 minor vanishing in `𝒜̄` and modulo `p` (`singleFormMatrix`, `singleFormPairing`, `single_form_frobenius_gram`, `single_form_first_block_entry`, `rank_one_outer_minor_eq`, `rank_one_outer_minor_zero`, `rank_one_scalar_minor_mod_p`), `ℤ/p`-linear functionals and constant-term coordinate projection (`linearFunctionalModP`, `coordFuncBody`, `coord_functional_linear`, `coord_zero_on_unit`), rank-1 impossibility theorems for `frobenius_pairing_not_rank_one`, `functional_pairing_not_rank_one`, `fourier_row_not_single_form`, `hom_rank_one_not_unit_zero`, `fourier_row_not_hom_single_form`, `fourier_row_functional_not_rank_one`, and `fourier_row_coord0_not_rank_one`, together with unconditional 4-site `p = 3, H = 5` rank-1 obstructions (`four_site_not_single_form_p3_H5`, `four_site_not_hom_single_form_p3_H5`, `four_site_coord0_not_rank_one_p3_H5`, `four_site_row_not_rank_one_p3_H5`).

[TowerSourcePacket](TowerSourcePacket.lean): the tower packet at a prime power with its
source lift in one statement (`tower_parameter_power_monic`, `tower_source_packet`), and
the form with an inverse of the unit's residue (`towerParameterInverse`,
`tower_source_packet_residue`).

[SplitSpeed](SplitSpeed.lean): a square root of −δ in every packet modulo p^k from a root
of X² + δ modulo p (`splitSpeed`, `split_speed`), and from quadratic reciprocity at a prime
that is a square modulo q ≡ 3 mod 4 (`split_speed_of_residue`).

[EvaluationLength](EvaluationLength.lean): the entries of index at most j of a power, a Taylor
sum and an evaluation are the same at every truncation length above j (`jet_power_length`,
`taylor_at_length`, `eval_jet_length`), and the restriction of an evaluation to a shorter
length and an argument agreeing through j (`eval_jet_restrict`).

[EvaluationExtraTerms](EvaluationExtraTerms.lean): for an argument without constant term, the
terms of degree above j do not change the entries of index at most j (`taylor_at_more`,
`eval_jet_more`); restriction of an evaluation to a shorter length and a smaller degree
bound at once (`eval_jet_shorter`).

[FourierVisibleRank](FourierVisibleRank.lean): cyclic tail minor collapse (`cyclicMinorsModP`, `cyclicShiftSum`, `cyclicTailSum`, `cyclic_shift_sum_eq`, `cyclic_tail_sum_mod_p`, `cyclic_minor_sum_collapse`, `cyclic_rank_one_contradiction`), general `ℤ/p`-linear functional rank obstruction (`geom_sum_zero_of_separated`, `linear_functional_sum_mod_p`, `single_row_functional_minors_nonzero`, `outerRowModP`, `single_row_functional_not_rank_one`), `X`-adic splitting and lowest visible coordinate in `R₀ = 𝔽_p[X]/(X^I)` (`r0_generator_nilpotent`, `r0_basis_mul_lt`, `r0_basis_mul_ge`, `coeff_sum_split`, `r0Tail`, `r0_split_order`, `r0_single_form_factor`, `r0_single_form_below_zero`, `r0_single_form_leading_coord`), arbitrary linear map and prefix-truncation first-visible-coefficient obstructions `first_visible_coefficient_obstruction` and `first_visible_prefix_obstruction` (`coordAfter`, `linearVecMapModP`, `r0SingleFormEq`, `prefixMapBody`, `prefix_linear_vec_map`), and unconditional `p = 3, H = 5` instantiations (`four_site_functional_obstruction_p3_H5`, `four_site_first_visible_obstruction_p3_H5`, `four_site_prefix_unit_obstruction_p3_H5`).

[TowerPowerBasis](TowerPowerBasis.lean): Frobenius generation of `(w, z)` modulo `p` from characteristic-`p` field embeddings and nilpotent shifts (`coeff_power_iter_fix`, `tower_frob_image_pow_self`, `tower_frob_root_pow_self`, `tower_frobenius_gamma_pow`, `tower_frobenius_recover_X`, `tower_frobenius_gen_from_field`, `coeff_map_sub_of_hom`, `tower_frobenius_lift_mod_p`), constructive `p`-adic digit lift and injectivity modulo `q` (`p^k ∣ q`, `q ∣ p^k`) via mod-`p` approximate inverses (`packed_eval_zero_vec`, `packed_eval_add_vec`, `packed_eval_scale_vec`, `packed_eval_scale_one`, `packed_eval_sub_vec`, `scale_p_sub_zero_of_scale_p_eq`, `scale_p_zero_of_scale_pow_zero`, `padicLiftState`, `padicLift`, `padic_lift_spec`, `padicDiv`, `padic_eval_injective`, `padic_eval_eq_of_eval_eq`, `padic_kernel_zero_of_left_inv`), and two-sided monic presentation ring isomorphisms with `jetExponential` transport (`monic_presentation_forward_hom`, `monic_presentation_backward_hom`, `monic_presentation_iso`, `tower_monic_presentation_iso`, `tower_monic_presentation_exponential_transport`).

[ProjectModulus](ProjectModulus.lean): reducing a vector modulo a multiple Q = p·M first does
not change its reduction modulo p (`shrink_scalar_modulus`, `project_jet_modulus_at`).

[TowerFourSiteRead](TowerFourSiteRead.lean): prime-power exponential weights, generic first-block normalized word reads, and unconditional concrete four-site witness (`p = 3, H = 5, D = 8, d = 4, k = 8`) with routed vs. nonrouted residue separation and presentation-isomorphism transport (`exp_ratio_zero`, `exp_ratio_one`, `scalar_residue_nat_rem`, `weight_zero`, `weight_one`, `unit_denom_residue`, `neg_unit_denom_residue`, `prime_scaled_neg_unit_denom_residue`, `p_integral_add_cleared_residue`, `jet_exponential_zero_entry`, `jet_exponential_vanish_below`, `jet_exponential_first_order_entry`, `jet_mul_unit_plus_deg_d_at`, `first_block_normalized_read_scalar`, `four_site_3_pow_7`, `four_site_3_pow_8`, `four_site_inv4_mod_6561`, `four_site_inv25_mod_6561`, `four_site_word_3100_address`, `four_site_neg_quarter_residue`, `four_site_packed_1836_check`, `four_site_tower_packet_p3_H5`, `four_site_degree4_routed_read_p3_H5`, `four_site_degree4_nonrouted_read_p3_H5`, `four_site_degree4_read_transport_iso`).

[TowerFourSiteAllWords](TowerFourSiteAllWords.lean): object-language iPRA scalar 4-cycle obstruction (`cube_rem_three`, `scalar_four_cell_symm`, `scalar_no_four_cycle`), base-5 reconstruction and conceptual `5 ∣ S` classification across all 35 degree-4 words (`four_site_base5_reconstruct`, `four_site_word_iff_digits`, `four_site_routed_words_valid`, `four_site_balanced_words_valid`, `four_site_div5_iff`), uniform mod-3 multinomial congruence (`four_site_multinomial_mod3`), `3`-integrality, exact rational target/error relations, mod-`3^8` cleared residues (`4374` on `{8, 76, 140, 400}`, `0` on the remaining 31 words, `four_site_all35_error_and_target_identities`), and uniform `WordRead.normalizedRead` across all 35 degree-4 words × 32 coordinates (`four_site_all35_normalized_read_p3_H5`).

[TowerMonicReadTransport](TowerMonicReadTransport.lean): generic transport of `wordTable`, `wordLow`, `perturbedWordSource` (`W · exp(B + X^I · Ew)`), and `clearedScalar` across arbitrary `coeffHom`, coordinate-extensionality lifting from entrywise agreement below width `F` (`coeff_scale_one_eq_of_entries`, `normalized_vector_of_entries`), coordinate-`0` invariance, and full two-sided `monic_presentation_iso` transport for `WordRead.normalizedRead` (`coeff_map_word_table`, `coeff_map_word_low`, `coeff_map_perturbed_word_source`, `coeff_map_cleared_scalar`, `coeff_map_normalized_vector`, `coeff_map_normalized_read_of_cleared`, `coeff_map_normalized_read_scalar_zero`, `monic_presentation_iso_normalized_read`).

[TowerSourceOriginalPacket](TowerSourceOriginalPacket.lean): double-precision (`k = d + d`, `t = d + d`, `m = quo d two`) specializations of `tower_source_packet`, `tower_source_packet_residue`, and `monic_presentation_iso` in `perturbedWordSource` / `WordRead.normalizedRead` form (`split_gap_nat`, `split_gap_add`, `tower_source_original_packet`, `tower_source_original_packet_residue`, `tower_source_monic_iso_original_packet`), concrete `p = 3, H = 5` four-site packet instantiation (`four_site_tower_original_packet_p3_H5`), monic-isomorphism transport across all 35 degree-4 words (`four_site_monic_iso_all35_original_packet_p3_H5`), and exact `3`-adic valuation separation `3^7 ∥ 4374` vs. `0` (`four_site_routed_valuation_exact_p3_H5`).

[JetPrefixRules](JetPrefixRules.lean): the entrywise jet operations (constants, zero, sum, scaling, action of a coefficient, rescaling, a coefficient map) computed at two lengths on arguments that agree through j agree through j (`jet_const_agree`, …, `jet_map_agree`); `jet_entry_through` is the form taken by the congruence lemmas for convolutions.

[TowerVectorDescent](TowerVectorDescent.lean): vector descent in prime-power finite series (`rh_carry.tex` §2.2, `Proposition lm:prop:descent`) without normal-form cross-multiplication axioms: descent exponents `H_i = (D - 1) d + (p + 1) i`, `k_i = ⌈H_i / D⌉`, `r_i = H_i + (D - 1) - D k_i` (`descent_exponent_split`, `descent_remainder_lt`, `descent_order_ge_double`), root weight congruence `expWeight_i p^{k_i} ≡ p^d naturalWeight_i (mod p^{2d})` (`exp_ratio_balance`, `descent_root_weight`), block splitting and term scalar reduction (`descent_root_power_split`, `descent_term_factor`), assembly of vector cleared descent, `X^{D-1}`/`X V` valuation descent (`k ↦ k - 1`), and lossless dot factorization (`tower_vector_descent_cleared`, `tower_vector_descent_floor`, `tower_vector_descent_floor_succ`, `tower_vector_descent_lossless`), together with the concrete `p = 3, D = 8, d = 4` non-scalar regression (`descent_params_p3_D8_d4_i2`, `four_site_half_precision_descent_p3_H5`).

[TowerUnitLiftUnit](TowerUnitLiftUnit.lean): `tower_unit_lift_unit`, the unit lift of the tower packet
for any unit U₀ of the relation with a given inverse, not only a scalar.

[TowerUnitLiftLevel](TowerUnitLiftLevel.lean): `tower_unit_lift_level`, the unit lift of the tower packet
from a residue at any level I, not only from the residue field.

[JetMapCompose](JetMapCompose.lean): the image of a series under a composite coefficient map is the
image of the image (`jet_map_compose`); series that agree modulo p have the same tower residue jet
(`tower_residue_of_projection`).

[JetMapWordSums](JetMapWordSums.lean): a coefficient homomorphism maps the word table of a packed sum
to the word table of the sum with the same body in the target packet, when it does so for every
summand (`jet_map_word_sum`).

[TowerResidueHomLead](TowerResidueHomLead.lean): the residue map of a ramified tower is a coefficient
homomorphism when the defining polynomial has leading coefficient one modulo q and coefficients
divisible by q above its degree (`tower_residue_hom_of_lead`); the form at q = p^k
(`tower_residue_hom_prime_power`).

[MappedMatrixImage](MappedMatrixImage.lean): the mapped matrix of `TowerMatrixBridge` is an array of
images in the sense of `Foundations/SequenceImageArray` (`array_image_mapped_matrix`) and has the
same entries as `imageArray` (`mapped_matrix_image_entry`).

[HighDivisibility](HighDivisibility.lean): divisibility of the entries above an index by q gives
divisibility by a divisor p of q (`high_dvd_of_dvd`).

[TowerFourSiteNetwork](TowerFourSiteNetwork.lean): concrete unconditional four-site network series and selector-cost verification (`p = 3, H = 5, D = 8, F = 32, d = 4, q = 3^8`) eliminating all free table and unit-inverse hypotheses (`fourSiteModulus`, `fourSitePolyLen`, `fourSiteUnitVec`, `fourSiteRelation`, `fourSiteUniformizer`, `fourSiteWc`, `fourSiteAc`, `fourSiteConcreteWd`, `fourSiteConcreteExponent`, `fourSiteConcreteJet`, `four_site_concrete_packet`, `four_site_concrete_all35_read`, `four_site_concrete_monic_iso_all35_read`), deriving exact `3`-adic target valuations (`value 3 = -1` on the 4 routed words, `atLeast 3 0` on the 31 nonrouted words, `four_site_target_valuations`) from modular residues, and running the routed restrictions through `ShiftPrice.recover_price` and `ValuationFloor` at negative price `ℓ = -2` and sharp discreteness floor `ℓ = -1` (`four_site_inert_scales`, `four_site_routed_selector_price`, `four_site_word_3100_selector_price`).

[TowerPowerBasisMatrix](TowerPowerBasisMatrix.lean): finite-range right-to-left mod-`p` inverse theorem and automatic monic relation construction (`pack_residue_word_vector`, `pack_residue_congr_scale_one`, `pack_residue_eq_zero_iff`, `packed_eval_mod_p_congr`, `modPCongruent`, `mod_p_left_inv_of_right_inv`, `powerBasisRelation`, `power_basis_relation_spec`, `tower_auto_monic_presentation_iso`), explicit matrix-certified mod-`p` power-basis inverses (`powerBasisMatrix`, `power_basis_matrix_at`, `modMatVec`, `modPowerBasisRightInv`, `mod_mat_vec_right_and_left_inv`, `power_basis_matrix_monic_iso`, `power_basis_matrix_normalized_read`), unconditional algebraic proof of Proposition `fr:prop:monic` for `γ = W + X` in any separable ramified tower `(ℤ/p^k)[Y]/(f₀(Y)^D - p U₀)` via Frobenius and `E`-basis expansion (`towerFrobInvValue`, `towerFrobInvBody`, `tower_frob_inv_congruent`, `tower_frob_inv_kernel_pres`, `tower_frob_inv_right_and_left_inv`, `tower_gamma_power_basis_iso`), and concrete zero-free-hypothesis `p = 3, Φ₅, F = 32` realization (`fourSiteW`, `fourSiteGamma`, `fourSiteGammaRelation`, `four_site_gamma_pow8_ne_three`, `four_site_gamma_power_basis_iso`, `four_site_gamma_power_basis_all35_read`).

[TowerLosslessRead](TowerLosslessRead.lean): embedded iPRA root-weight top-slot division and power reduction (`topSlotRem`, `top_slot_div_mod`, `top_slot_tag_decomposition`, `coeff_power_scale_nat`, `coeff_power_period_multiple`, `coeff_power_top_slot`), general `X^m`-shift action on `towerEDigits` and Proposition `fr:prop:top` lossless top-slot read with one-valuation-unit full vector recovery (`towerShiftXPow`, `tower_shift_x_pow_low`, `tower_shift_x_pow_high`, `tower_e_eval_shift_X_pow`, `tower_e_digits_mul_X_pow`, `tower_lossless_top_slot`, `tower_e_digits_base`, `tower_lossless_base_read`, `tower_full_vector_one_unit_loss`), and the worked `p = 3, X^8 = 3, d = 4` address-`112` word-read regression (`word_read_address_112_regression`).

[GapSeriesReduced](GapSeriesReduced.lean): a gap series depends on its coefficient array only through
the reductions of the entries (`gap_series_of_reduced`); the same for the inputs of the transport
of form sums (`hom_form_inputs_of_reduced`).

[FourierCompositeAndRamifiedObstruction](FourierCompositeAndRamifiedObstruction.lean): composite-modulus (`H_c = q H` and coprime CRT unit labels `gcd u (M H) = 1`) and ramified odd-`p` (`p ≥ 3`, quadratic polar form `2 · a · L_u · L_v`) extensions of the first-visible-coefficient rank obstruction (`rh_field.tex` Theorem `fr:thm:obstruct`, lines 41 & 187) in `Prf PRAAx`: subgroup and CRT-exponent root separation and odd-double negation separation (`rem_mul_scale`, `separated_powers_of_multiple`, `separated_powers_of_crt_exponent`, `separated_powers_neg_double`), composite-multiple and strict unit-label obstructions (`composite_multiple_functional_not_rank_one`, `composite_multiple_first_visible_obstruction`, `composite_multiple_prefix_obstruction`, `r0UnitSingleFormEq`, `composite_unit_label_first_visible_obstruction`, `composite_unit_label_prefix_obstruction`, `four_site_composite_unit_prefix_obstruction_p3_H10`), and ramified quadratic-polar leading-coordinate and joint composite unit-label obstructions (`r0_quadratic_polar_identity`, `r0_ramified_polar_factor`, `r0_ramified_polar_below_zero`, `r0_ramified_polar_leading_coord`, `r0RamifiedPolarEq`, `ramified_polar_first_visible_obstruction`, `ramified_polar_prefix_obstruction`, `r0UnitRamifiedPolarEq`, `ramified_composite_unit_label_obstruction`, `four_site_ramified_polar_prefix_obstruction_p3_H5`).

[FourierFirstBlockAndSplitGap](FourierFirstBlockAndSplitGap.lean): lightweight embedded-iPRA (`Prf PRAAx`) formalization outside `GRH/` (zero `GRH/` file imports, 26 public theorems) of the first-nonlinear-block packed address formula and no-carry uniqueness for `z_u^p z_v` (`wordBlock`, `wordLength`, `firstBlockPlainWord`, `firstBlockAddress`, `firstBlockCountSeq`, `sum_eqb_delta`, `sum_eqb_pow_delta`, `firstBlockCountSeq_at`, `firstBlockCountSeq_totalDegree`, `firstBlockCountSeq_substitutedExponent`, `firstBlockPlainWord_is_word`, `firstBlockPlainWord_lt_block`, `firstBlockPlainWord_digit`, `firstBlockPlainWord_no_carry_unique`, `firstBlockAddress_lt_wordLength`, `firstBlockAddress_div_rem`), the first-block coefficient lemma `M_{u,v} ≡ a · l_u^p · l_v (mod p)` and Fermat symmetry (`freshman_add_mod`, `firstBlockMultiplicity_mod_p`, `first_block_coeff_mod_p`, `first_block_coeff_fermat_symm`, `first_block_rank_one_minor_mod_p`), four-site asymmetric extension contraction in `𝔽_3[w]/(Φ_5)` versus the scalar Frobenius-1 symmetry obstruction (`extensionCoordSum_eq_sumF`, `extensionFourCoord_higher_zero`, `extensionFourCell_eq_partner`, `extensionFourCell_asymmetric`, `cube_rem_three`, `scalarFourCell_symm`, `extension_vs_scalar_path_separation`), and embedded `Frontier.top_slot`, `Frontier.split_gap`, and half-unit `NetMajorant` separation (`frontier_top_slot`, `frontier_split_gap`, `half_unit_unsplit_accepts_split_rejects`).
