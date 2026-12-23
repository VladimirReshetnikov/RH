# Finite algebras

Back to [Algebra](../README.md).

A multiplication table gives the coefficients of each product of two
basis vectors. The width and the entries can be terms of iPRA.

[RationalDifference](RationalDifference.lean) subtracts coordinate
vectors while preserving a shared clearing factor.

[MonicTensorReading](Monic/MonicTensorReading.lean) shows that the computed table
multiplies powers of a root of the [encoded monic polynomial](../PolynomialWords/MonicWordReading.lean).

[BasisOutside](Monic/BasisOutside.lean) proves that every power-basis
vector beyond the retained coordinates has the zero code.

[FullResidueKernel](FullResidueKernel.lean) gives the exact coordinate
quotient of two vectors that agree after full-width reduction.

[ResidueCoordinateModels](ResidueCoordinateModels.lean) characterizes
zero vectors by their entries at indices named by terms.

[ResidueContributions](ResidueContributions.lean) finds a term naming a
nonzero summand whenever a coordinate of the weighted sum is nonzero
at a point of a PRA model.

## Rational bases and determinant readings

[Encode the multiplication table of a rational basis](RationalBasisReading.lean).
The cell at `(i,j)` is the entire coordinate vector of the product of the two
basis elements. Reading this vector proves the multiplication law in every
embedding. [Compute a determinant](DeterminantReading.lean) and
[read determinants and their products](RationalDeterminantReading.lean)
in that same basis.

A [matrix action](KernelMatrix.lean) can be [iterated with changing widths](KernelPath.lean).
[Select a final row](Coordinates/KernelBranch.lean) and
[sum the responses over paths](Coordinates/KernelSums.lean).
The [two weighted sums](Coordinates/CoordinateSum.lean) have
[a rational realization](Coordinates/RationalCoordinateSum.lean),
[norm bounds](Coordinates/CoordinateBounds.lean) and a
[scaling rule](Coordinates/RationalGauge.lean).
A [rational block metric](Coordinates/RationalBlockMetric.lean)
[acts within each block](Coordinates/BlockMetricAction.lean) and
[gives a Kronecker pairing](Coordinates/BlockMetricPairing.lean).

## Packed determinants and symmetric powers

- [Packed minors](Packed/PackedMinor.lean) read columns of a matrix augmented by a scalar identity block. Compute the [selected determinant](Packed/SelectedDeterminant.lean), [search for a quotient](Packed/QuotientSearch.lean) and [recover a unit](Packed/ResidueUnitSearch.lean) from the multiplication tensor.
- [Quotient search](Pivot/PivotQuotient.lean) chooses the least accepted word. A zero target gives zero even after [negation](Pivot/NegativeWord.lean).
- [Pivot matrices](Pivot/PivotMatrix.lean) replace one identity column. The [determinant proof](Pivot/PivotUnitReading.lean) keeps the identity permutation and uses the recovered unit.
- [Read the matrix entry for one letter](SymmetricPower/CompiledLetter.lean) as a product indexed by the [homogeneous exponents](../../Combinatorics/Multinomial/ExponentReading.lean).
- [Symmetric powers](SymmetricPower/SymmetricPowerFromExponents.lean) use [histograms](SymmetricPower/AssignmentHistogram.lean) to count occurrences in a word and select the required monomial.

See the [module catalog](MODULES.md) for the derivations and their source packets.

## Monic quotients

[DivisionReduction](Monic/DivisionReduction.lean) reduces the relation and the long-division remainder together. [ProductReduction](Monic/ProductReduction.lean) applies the calculation to all coordinates of a packed product.

[Repack coefficients and project monic products](Monic/MonicWordAgreement.lean)
at a common working width. The relation and inputs may be specified
as words of their respective coefficient moduli.

[Identify the packed relation with the lifted coefficient word](Monic/MonicLiftAgreement.lean)
at any positive target modulus. For the selected word this gives the prescribed
monic relation at prime-power precision.

[Read the prescribed relation and its tensor](Monic/PrescribedMonicReading.lean)
at a root in a commutative algebra over the residue ring. For
`2 ≤ p ≤ q` with `p ∣ q`, [reduce a basis product](Monic/MonicTensorPrime.lean)
modulo `p` at the same packed address.

[PacketEquality](Monic/PacketEquality.lean) recovers a bounded word
from its digits. For any positive base it also gives equality of
normalized vectors from equality of their packed words.

[PacketUnit](Monic/PacketUnit.lean) reads the constant basis vector
from a unit certificate. Given this vector and the packet dimensions,
[MonicPresentation](Monic/MonicPresentation.lean) compares products
and powers across presentations of the same relation.

[MonicWordProjection](Monic/MonicWordProjection.lean) proves that packed multiplication commutes with reduction modulo (p, X^I) when the defining relation vanishes there.

[Build the multiplication tensor](Monic/MonicTensor.lean) from a monic relation.
The [unit test](Monic/MonicUnitReading.lean) accepts the constant polynomial one.
[Commutativity](Monic/MonicCommutative.lean), [associativity](Monic/MonicResidueRepack.lean)
and [scalar multiplication](Monic/ResidueScalar.lean) work for any packet
whose modulus and width agree provably with those used to build the tensor.
The proofs use [readback on bounded words](Monic/MonicResidueReadback.lean)
before reducing arbitrary vector entries.

[GeneratorRelation](Monic/GeneratorRelation.lean) prescribes a top power by negating the packed coefficient vector and decodes it after reduction.
[PowerBasis](Monic/PowerBasis.lean) gives the basis products and constant words.
[UnitDigits](Monic/UnitDigits.lean) identifies every certified unit with one.
[EvenVector](Monic/EvenVector.lean) projects the even coordinates and kills odd basis vectors.

## Exact evaluation

[BasisEmbedding](BasisEmbedding.lean) proves that the double sum for a
coordinate computes multiplication under any embedding satisfying the
basis identities. [Products](Products.lean), [WeightedSums](WeightedSums.lean)
and [RowAction](RowAction.lean) give the corresponding rules for finite
products, weighted sums and row actions in a commutative semiring.

## Residues

[ExactDivision](ExactDivision.lean) proves that scaling the exact
coordinate quotients recovers a normalized vector, including when
the divisor has no inverse modulo the coefficient modulus.

[ResidueProducts](ResidueProducts.lean) proves the coordinate laws
modulo a positive integer. [ResidueAlgebra](ResidueAlgebra.lean)
assembles the results into vectors and iterates multiplication.

- [Addition](ResidueAdd.lean), [weighted sums](ResidueSums.lean),
  [iterated sums](ResidueVectorSumFold.lean) and
  [coordinate lookup](ResidueVectorSumReading.lean) handle finite sums.
- A product with a [zero factor](ResidueZeroFold.lean) vanishes.
  [One exceptional factor](ResidueUnitFold.lean) determines a product
  whose other factors equal the specified identity vector.
  [Linearity](ResidueFoldLinearity.lean) applies at one factor.
- [Addition laws](ResidueAdditionLaws.lean) cover exact reassociation,
  normalization of products and comparison of weighted and iterated sums.
  [Scalar laws](ResidueScalarLaws.lean) give both distributive laws,
  scaling by a multiple of the modulus and the zero identities.
  [Projection](ResidueProjection.lean) reduces both dimension and modulus.
  [Basis expansion](ResidueBasis.lean) recovers the normalized input from
  the sum of its scaled radix powers.
- [ResidueDeterminant](ResidueDeterminant.lean) computes a signed
  permutation sum, proves row addition and reads its determinant.
- [Swapping adjacent rows](ResidueRowPair.lean) negates each determinant
  coordinate. The [sign of a sequence of swaps](ResidueRowSign.lean)
  depends on its parity. Since each [sign](../../AnalyticNumberTheory/ModularArithmetic/ResidueSigns.lean)
  acts as an involution, [moving a row](ResidueRowMovement.lean)
  preserves vanishing, including for even moduli. The
  [resulting layout](ResidueRowLayout.lean) preserves the order of
  the rows left behind.

[Iterate right multiplication](ResidueScalarIteration.lean) by a fixed
vector. The lengths add under composition, even for a nonassociative
table. At positive modulus the iterates preserve addition and scaling.

[Act by a signed pair](SignedResidueSum.lean) using `a + (M−1)b` for
`a−b` at modulus `M ≥ 1`. Equal differences give the same scaling,
so a sum of multiples of a fixed vector uses only the signed total.

[Sum a common vector on successful tests](ResidueFilteredSum.lean)
by multiplying it by the number of nonzero test results. A common
weight multiplies this count at any positive modulus.

[Exchange the two sums of a rectangular array](ResidueVectorFubini.lean)
using the four-term exchange for vector addition. Either index set
may be empty.

[Move a fixed right action and scalar](ResidueActionFold.lean)
through a finite sum of residue vectors at any positive modulus.

## Rational representatives

[ClearedCoordinates](ClearedCoordinates.lean) relates a rational vector
to the residues of a common multiple of its entries.
[RationalLinear](RationalLinear.lean) constructs the basis and zero vectors
and handles addition and scalar multiplication.
[RationalVectorSum](RationalVectorSum.lean) transports bounded sums of
rational vectors to residue vectors using a common clearing factor.
[RationalProducts](RationalProducts.lean) multiplies the two clearing
factors at fixed prime-power precision.
[RationalProductLinearity](RationalProductLinearity.lean) proves
bilinearity, right zero annihilation, scalar homogeneity, and finite
linear-combination intertwining for `rationalCoordinate` and `rationalProduct`.
[VectorValuationDescent](VectorValuationDescent.lean) proves `p`-adic
vector valuation lower bounds (`vectorAtLeast`), left-multiplication
preservation, one-power cancellation (`k ↦ k - 1`), linear-combination
descent, lossless integral dot factorization, and coordinatewise
half-precision (`2d -> d`) cleared congruences.
[RationalProductIntegral](RationalProductIntegral.lean) proves closure
of prime-integral vectors under these products.

[PrimitiveScalarReadback](PrimitiveScalarReadback.lean) proves that
a reduced rational is integral at `p` from a cleared comparison with
a vector having one coordinate prime to `p`. One digit beyond the
clearing loss suffices. [UnitScalarReadback](Packed/UnitScalarReadback.lean)
obtains that coordinate by applying the certified table unit to the
first basis vector.

[CyclicTensor](CyclicTensor.lean)
encodes multiplication modulo Xᵐ − 1 independently of the precision.
 [RationalBasisProduct](RationalBasisProduct.lean) reads one input
 coordinate when the corresponding slice of the tensor is a delta.
 [CyclicRotation](CyclicRotation.lean) gives the forward and inverse
 index formulas for multiplication by a power of X.
 [CyclicAction](CyclicAction.lean) proves invariance under simultaneous
 translation of the phase and the output coordinate.
 [CyclicConvolution](CyclicConvolution.lean) evaluates `rationalProduct (cyclicTensor m) m`
 as a single cyclic convolution sum, proves commutativity, clears arbitrary
 rational vectors via cofactor products without division, and defines the
 cyclic conjugation involution `cyclicConjugate`.

[ResidueProjectionScale](ResidueProjectionScale.lean) compares a row
modulo p with its multiple by t modulo tp. Scaling and cancellation work
coordinate by coordinate, including for a noninvertible multiplier.
