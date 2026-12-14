# Finite series in iPRA

Back to [Algebra](../README.md).

Use this library when the precision `N` is itself a term of iPRA. A series
is a code for the coefficients in degrees `0` through `N-1`. Both the
length and the number of terms in an outer sum can vary inside one
derivation. For lists of integer terms at a fixed external precision,
see [TruncatedSeries](../TruncatedSeries.lean).

## Using a coefficient system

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
| Split a square into diagonal and off-diagonal terms | [LacunaryDiagonal](LacunaryDiagonal.lean), [LacunarySquare](LacunarySquare.lean), [DiagonalHead](DiagonalHead.lean) |
| Isolate the initial square and solve a doubled coefficient equation | [FrobeniusLeading](FrobeniusLeading.lean), [DoubleBelow](DoubleBelow.lean), [DoubleAt](DoubleAt.lean), [FrobeniusProjection](FrobeniusProjection.lean) |
| Change coefficient systems, preserving addition, multiplication and powers | [CoefficientMap](CoefficientMap.lean), [JetMap](JetMap.lean), [JetMapScale](JetMapScale.lean) |
| Map sums, monomials, exceptional coefficients and Frobenius gaps | [JetMapSums](JetMapSums.lean), [JetMapDouble](JetMapDouble.lean), [JetMapGaps](JetMapGaps.lean) |
| Map occurrences and packed sums without removing repetitions | [JetMapOccurrences](JetMapOccurrences.lean), [JetMapWords](JetMapWords.lean) |
| Bound the order of the gap sums and choose a quotient with initial zeros | [GapOrder](GapOrder.lean), [CutBelow](CutBelow.lean) |
| Recover a residual on plain words from a supported equality | [WordResidual](WordResidual.lean) |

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
