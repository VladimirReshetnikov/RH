# `Algebra`

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **2,396 Lean modules** deriving algebraic theorems in `Prf PRAAx`. Source packets for many of these results are in [`pra/docs/proofs/algebra/`](../../../../docs/proofs/algebra/README.md).

## Main themes

- [**Finite fields**](FiniteFields/README.md) from monic polynomials, including primitive elements and Frobenius orbits.
- [**Group algebra**](GroupAlgebra/README.md) for convolution on residues, signed coefficients, real characters and Gaussian norms.
- [**Polynomial words**](PolynomialWords/README.md) for monic division, inversion and counting distinct irreducible factors over a prime field. [Evaluate a weighted sum of polynomials](PolynomialWords/PowerGridFubini.lean) row by row.
- [**Finite algebras**](FiniteAlgebra/README.md) with a multiplication table, including residue arithmetic, determinants, rational representatives, cyclic convolution, [digit assembly, triangular carry-perturbed reads, and sharing-term cancellation](FiniteAlgebra/DigitAssemblyAndCarryCancellation.lean), [pad-split dual reduction, angular-clock bounds, and Keep-term elimination](FiniteAlgebra/PadSplitClockAndKeepElimination.lean), [cell quotient directness, pad displacement bounds, and short-interval primes](FiniteAlgebra/CellQuotientAndPadDisplacement.lean), [ordered factorization by angular displacement](FiniteAlgebra/AngularDisplacementFactorization.lean), [lattice split, angular fan walls, and high-seed horizontal fraction bounds](FiniteAlgebra/LatticeSplitAndFanWalls.lean), [filtered-power gates, retention bin variation, and low-digit integrality](FiniteAlgebra/FilteredPowerGatesAndRetention.lean), [filtered-power probe depth, joint cone saturation, and tangent localization](FiniteAlgebra/FilteredPowerProbeDepthAndTangentLocalization.lean), [controlled permutation reflection, twist functional, and mirror bound](FiniteAlgebra/ControlledPermutationReflectionAndTwist.lean), [sensor extraction, Bini shared-index interpolation, and digit birth increments](FiniteAlgebra/SensorExtractionAndDigitIncrement.lean), [symmetric-algebra pressure, radial probes, and tag product separation](FiniteAlgebra/SymmetricAlgebraPressureAndTagProbes.lean), [finite value reads, baseline normalization, and knowledge rules](FiniteAlgebra/FiniteValueReadsAndKnowledgeRules.lean), [placed tensor functionals, adelic product formula, and excess contradiction](FiniteAlgebra/PlacedTensorAdelicComparisonAndExcess.lean), [spectral cuts, failure-set quotient algebra, and transfer to finite certificates](FiniteAlgebra/SpectralCutsAndTransferAlgebra.lean), [end-to-end excess-per-lane master synthesis](FiniteAlgebra/ExcessPerLaneMasterSynthesis.lean), and [finitary common-scale schedule and effective cut selection](FiniteAlgebra/FinitaryCommonScaleAndCutSchedule.lean).
- [**Finite series**](FiniteSeries/README.md) with precision given by an iPRA term, including Cauchy products, powers, binomial expansion, orders of vanishing, [substituting jets](FiniteSeries/README.md#evaluating-a-univariate-jet-on-many-inputs), [weighted Taylor identities](FiniteSeries/README.md#checking-weighted-identities-on-all-linear-forms), [Euler derivatives](FiniteSeries/README.md#controlling-a-norm-by-its-euler-derivative), [coprime powers and cyclic norms](FiniteSeries/README.md#recovering-powers-and-computing-cyclic-norms), [additive Frobenius equations](FiniteSeries/FrobeniusSolution.lean), [resolution of linear forms](FiniteSeries/GramResolution.lean) and [Fourier frames](FiniteSeries/FourierFrame.lean).
- [**Formal power series**](PowerSeries/EulerUniqueness.lean) for coefficientwise uniqueness of Euler differential equations over a domain and [leading terms after substitution](PowerSeries/SubstitutionOrder.lean).
- [**Divided powers**](DividedPowers/README.md) for differential recurrences without division by the order of a coefficient, including [Euler addition](DividedPowers/CurveAdditionDerivation.lean), [integer multiplication](DividedPowers/IntegerAction.lean) for the translated cubic, and [Artin–Hasse / Dwork splitting valuation slopes and Stepanov–binomial bounds](DividedPowers/DworkSplittingValuation.lean).
- **Matrix algebra:** Cayley–Hamilton theorem in fixed sizes and as an arbitrary-dimension schema (`CayleyHamilton`, `CayleyHamiltonGeneral`), adjugate inverses and polynomials (`AdjugateInverse`, `AdjugatePolynomial`), principal minors, and determinant laws (`DeterminantLaws`).
- **Polynomials, radicals, and impossibility:** irrationality of $\sqrt[3]{2}$ (`CubeRootTwo`) and straightedge-and-compass impossibilities, Lagrange inversion (`LagrangeInversion`), Bring radicals and quintic reductions, Abel–Ruffini obstruction certificates, Puiseux/observation-algebra identities, and stable spectral observables.

[NegativeSevenResidue](NegativeSevenResidue.lean) identifies the classes modulo 28 where −7 is nonsquare and p is 3 modulo 4.

[QuarticBinomial](QuarticBinomial.lean) proves irreducibility of X⁴ − a when neither a nor −a is square. [NegativeSevenResidue](NegativeSevenResidue.lean) applies this to a = 63 for the classes 5, 13 and 17 modulo 28.

[AdjoinRootReduction](AdjoinRootReduction.lean) computes the kernel of reduction after adjoining a polynomial root. [PrincipalResidueLocalization](PrincipalResidueLocalization.lean) and [AdjoinRootLocal](AdjoinRootLocal.lean) give a normal local domain and its mapping property for a monic polynomial irreducible modulo p.

[SimpleResidueRoot](SimpleResidueRoot.lean) constructs a local characteristic-zero domain from a simple root modulo p. [FourthPowerResidue](FourthPowerResidue.lean) and [NestedSquareResidue](NestedSquareResidue.lean) lift two nested square roots for primes congruent to 3 modulo 4.

[SimpleResidueGenerator](SimpleResidueGenerator.lean) obtains a presentation from a monic relation with simple residue root. [SimpleResidueLocalization](SimpleResidueLocalization.lean) transports the presentation to the localization at the residue kernel.

[SimpleResidueKernel](SimpleResidueKernel.lean) computes the kernel at a simple residue root. [PrincipalLocalDomain](PrincipalLocalDomain.lean) supplies the Noetherian and integral closure arguments for [simple local presentations](SimpleResidueLocal.lean) and their [ramified quadratic extensions](RamifiedQuadraticLocal.lean).

[RamifiedRoot](RamifiedRoot.lean) constructs the domain obtained by adjoining a square root of −p, using the same norm calculation as the independence proof. [LocalResidueUnits](LocalResidueUnits.lean) detects units at other primes.

[QuadraticSpanLift](QuadraticSpanLift.lean) extends ring maps along a quadratic basis. [RamifiedQuadraticBasis](RamifiedQuadraticBasis.lean) deduces independence and computes the new residue kernel for a square root of −p.

[FractionLift](FractionLift.lean) extends a map across any denominators whose images are units. [SimpleResiduePresentation](SimpleResiduePresentation.lean) applies it to a polynomial generator with a simple root at the chosen residue.

[PrincipalResidueDigits](PrincipalResidueDigits.lean) represents elements modulo powers of a principal kernel by integer polynomials. [PrincipalResidueLift](PrincipalResidueLift.lean) uses these representatives to lift a reduction to ℤ/p into a ring with a nilpotent solution of the same equation.

The [top coefficient calculus](PolynomialTop.lean) gives cancellation
and identifies a quotient of equal degree over rings with zero divisors.
[PolynomialHalfDifferential](PolynomialHalfDifferential.lean) solves
2 W D′ + W′ D = 0 in characteristic p under a coprimality condition
on W and W′ and a degree bound on D.

For the [four-site series](FiniteSeries/TowerFourSiteNetwork.lean),
the cleared coefficients have residues `4374` or `0` modulo `3^8`.
Since the clearing factor is `3^8`, `four_site_target_valuations`
gives valuation `−1` for the four routed targets and integrality at
`3` for the other 31.

For a valid field presentation of size `q = p^d`, the
[companion image count](FiniteFields/Words/CompanionImageCount.lean)
is `[b choose k]_q` when the number of maps intertwining one
companion block with the target action is `q^b`. The source of
each frame consists of `k` such blocks.

For `WY = YU` with a full companion count for `U`, a field
presentation of degree `f` gives [prime nullity `f b`](FiniteFields/Words/CompanionKernelDimension.lean)
for a kernel of extension dimension `b`.

With `f h` excess rows and a full count for the transposed target
action as well, [the two kernels](FiniteFields/Words/CompanionKernelImages.lean)
give Gaussian image counts in dimensions `b` and `b+h`.
[Transposed companion blocks](FiniteFields/Words/CompanionKernelPair.lean)
supply both full counts.

[Expand an extension-field matrix](FiniteFields/Words/FieldRectangle.lean)
in prime coordinates to obtain the two counts directly for the
expanded matrix and its transpose.

For a field of square size, the [weighted image counts](FiniteFields/Words/FieldImageCounts.lean)
satisfy an [integer sum identity](FiniteFields/Words/FieldImageTransfer.lean)
at each packed matrix. A common power of `p` suffices across the covered rows.

For a fixed multiplication table, [multiply repeatedly on the right](FiniteAlgebra/ResidueScalarIteration.lean)
by one factor. At positive modulus a scalar applied partway through
can be moved to the end.

[Sum signed multiples](FiniteAlgebra/SignedResidueSum.lean) of a
common vector by applying their total coefficient once.

In [row `i`](FiniteFields/Words/FieldImageAction.lean), column `j`
uses `j` right multiplications followed by `i−j` more. The
[packed sum](FiniteFields/Words/PackedImageAction.lean) scales the
common iterate by the weighted source count and `p^μ`.

Use [one symmetric pairing for all field elements](FiniteFields/Words/FieldHankel.lean)
to [identify the kernel of the field transpose](FiniteFields/Words/FieldRectangleTranspose.lean)
in prime coordinates.

[Specialize the triangular row](FiniteFields/Words/OppositeOrderAction.lean)
using the order of `−p` modulo `D` as the field degree and `φ(D)`
as the uniform bound on that degree.

[Transpose the field matrix before expansion](FiniteFields/Words/FieldTransposeIncidence.lean)
and use the symmetric pairing to recover the count for the transpose
in prime coordinates.

[Sum a fixed residue vector over a filtered list](FiniteAlgebra/ResidueFilteredSum.lean).
For the [two lists of ambient images](FiniteFields/Words/FieldIncidenceSum.lean),
expand a field matrix and its field transpose separately. Test each
representative against the corresponding expansion. The
[weighted vector sums satisfy the triangular identity](FiniteFields/Words/FieldIncidenceAction.lean).

[Complete a prescribed companion frame](FiniteFields/Words/CompanionFrameCompletion.lean)
by choosing a new block outside its image at each step.

[Recover a field entry](FiniteFields/Words/FieldRectangleRecovery.lean)
from the first column of its multiplication block. For both the field
matrix and its transpose, [test the completed basis](FiniteFields/Words/FieldCosetTest.lean)
and [reduce the two divisibility conditions](FiniteFields/Words/FieldCosetPowers.lean)
to incidence at depth zero.

[Adjust the completed basis](FiniteFields/Words/FieldCosetAdjustment.lean)
to commute with the dual action. [Decode the square blocks](FiniteFields/Words/FieldRectangleDecode.lean)
to obtain [a basis and inverse over the extension field](FiniteFields/Words/FieldCosetDecode.lean).

[Lift the decoded basis to a prime power](FiniteFields/Words/FieldCosetLift.lean).
The computed inverse reduces to the expansion of the inverse field matrix.

[Read the contribution of one coefficient](PolynomialWords/MonicPrefix.lean)
to a reduced product and [compare two coefficient moduli](FiniteAlgebra/Monic/MonicWordAgreement.lean).
The [matrix action](FiniteFields/Words/MatrixAction.lean) works at a composite modulus.
[Lift the individual coefficients](FiniteFields/Words/MonicMatrixLift.lean),
[decode commuting blocks](FiniteFields/Words/MonicBlockDecode.lean) and
[obtain a basis and inverse over the lifted ring](FiniteFields/Words/MonicCosetLift.lean).

To [prove integrality from a residue vector](FiniteAlgebra/PrimitiveScalarReadback.lean),
keep one digit beyond the loss from clearing. For a
[certified unit](FiniteAlgebra/Packed/UnitScalarReadback.lean), multiply
by the first basis vector to obtain a vector whose first coordinate is one.

[Repack a monic coefficient word](PolynomialWords/MonicWordLift.lean)
and [identify it with the packed relation](FiniteAlgebra/Monic/MonicLiftAgreement.lean).
The [tower uses the same relation](FiniteSeries/TowerMonicLift.lean)
to [lift a separated root of unity](FiniteSeries/TowerMonicRoot.lean).

[Evaluate the monic tensor at a root](FiniteAlgebra/Monic/PrescribedMonicReading.lean)
in the standard model. In iPRA, [reduce the tensor digits](FiniteAlgebra/Monic/MonicTensorPrime.lean)
to any divisor of the coefficient modulus that is at least two.

[Recover a normalized vector from its packed word](FiniteAlgebra/Monic/PacketEquality.lean)
and [compare the two multiplication widths](FiniteFields/Words/PacketArithmetic.lean).
The [field operations](FiniteSeries/WordFieldEvaluation.lean) on the
[coefficient code](FiniteSeries/WordFieldCode.lean) preserve periods.
[Inverting one minus a field element](FiniteSeries/WordFieldSeparation.lean)
gives a [root with separated powers](FiniteSeries/WordFieldRoot.lean).

For `d ≥ 2` and any positive divisor of `p^d − 1`,
[lift the field root to modulus `p^k`](FiniteSeries/WordRootLift.lean).
When a power of two divides the period `D` and fails to divide `p + 1`,
[use the order of −p modulo D](FiniteSeries/OppositeOrderRoot.lean)
as the degree for prime `p` coprime to `D`.

In even degree over an odd prime field, [take a square root of a scalar](FiniteFields/EvenScalarSquare.lean)
and [compute the conjugate for a rootless quadratic](FiniteFields/InertScalarSquare.lean).
[Read the coefficients](FiniteSeries/WordFieldSquare.lean),
[apply the monic lift](FiniteSeries/TowerMonicSquare.lean) and
[compute the square root and its inverse](FiniteSeries/WordSquareLift.lean)
in the [same quotient as the root of unity](FiniteSeries/OppositeOrderSquareLift.lean).

[Identify a certified unit](FiniteAlgebra/Monic/PacketUnit.lean)
and [compare monic presentations](FiniteAlgebra/Monic/MonicPresentation.lean).
Each presentation supplies the [finite series operations](FiniteSeries/PresentedCoefficients.lean).
Use [the standard instances](FiniteSeries/StandardMonic.lean) to
[compute the two roots](FiniteSeries/StandardOppositeRoot.lean)
without an auxiliary matrix.

[Track Frobenius on a pair](FiniteFields/Words/SignedFrobenius.lean)
and [transport a zero of A(y) + b C(y)](FiniteFields/Words/SignedEvaluation.lean).
[Separate the two polynomial values](FiniteFields/Words/SignedSeparation.lean)
using [distinct conjugates of a quadratic root](FiniteFields/Words/InertPairEvaluation.lean).

[Form the synthetic quotient](FiniteFields/WordSyntheticQuotient.lean)
and [apply the division identity](FiniteFields/WordSyntheticDivision.lean)
to [retain the other roots](FiniteFields/WordRootRows.lean).
[Recover the input word](FiniteFields/WordSyntheticRecovery.lean)
to prove the [finite field root bound](FiniteFields/WordRootBound.lean)
for any coefficient width.

Use the [signed orbit hypotheses](FiniteFields/Words/UnitPowerInputs.lean)
and the [distinct powers of a root of unity](FiniteFields/Words/UnitPowerVector.lean).
[One signed zero per cycle](FiniteFields/Words/UnitPowerTest.lean)
[forces both coefficient words to vanish](FiniteFields/Words/UnitPowerSeparation.lean)
at width `φ(D)` when the words are below `p^φ(D)`.

[Track one more Horner digit](FiniteFields/Words/ScanPrefix.lean)
to read the [weighted evaluation matrix](FiniteFields/Words/ScanMatrix.lean).
Two such blocks give the [signed evaluation matrix](FiniteFields/Words/SignedMatrix.lean)
over the prime field.

[Stack the signed evaluations](FiniteFields/Words/UnitPowerMatrix.lean)
over the prime field. With the dimension identity, [invert that matrix and any
square lift reducing to it](FiniteFields/Words/UnitPowerBasis.lean).

[Reduce powers in a monic quotient](FiniteFields/Words/MonicPowerAgreement.lean),
then reduce [each weighted evaluation matrix](FiniteFields/Words/MonicScanMatrix.lean)
and [both halves of a signed block](FiniteFields/Words/MonicSignedMatrix.lean).

[Pack arithmetic in a monic quotient](FiniteSeries/MonicPacketArithmetic.lean)
and [read the root equations](FiniteSeries/MonicPacketRoots.lean)
at full precision. The [two lifted root words](FiniteSeries/StandardOppositeWords.lean)
reduce digit by digit to the chosen field values.

[Project the full stack of signed evaluations](FiniteFields/Words/UnitPowerProjection.lean).
The [explicit basis at modulus `p^k`](FiniteSeries/StandardOppositeBasis.lean)
and its inverse reduce to the corresponding residue matrices.

[Work with monic products at arbitrary precision](FiniteFields/Words/MonicWordLaws.lean)
and [read a block or digit of the signed matrix product](FiniteFields/Words/UnitPowerReading.lean)
in the same quotient.

[Factor sums over equal blocks](FiniteSeries/TwistedBlocks.lean)
when each block is a geometric multiple of the first. Periodic weights on
powers of `W` give a vanishing sum when `W^(w m) = 1` and the block
ratio `W^w` is separated from one.

[Raise a root to a coprime exponent](FiniteSeries/CoprimePowers.lean)
while preserving separation, or use a factorization of its period to
supply a separated block ratio.

[Exchange a scalar sum with a sum of powers](FiniteSeries/ScalarPowerExchange.lean)
to evaluate weighted row sums by columns.

[Evaluate a weighted sum supported at one index](FiniteSeries/ScalarPowerDelta.lean)
directly as a scalar multiple of the corresponding power.

[Add and scale power sums](FiniteSeries/ScalarPowerCalculus.lean)
and [test a combination of columns](FiniteSeries/PowerCombination.lean)
against a row of powers.

[Read a scalar power relation modulo the base](FiniteSeries/ScalarPowerReading.lean).
Apply `scalar_relation_rem` to a
power sum in a monic quotient.

[Store a scalar power sum](FiniteSeries/PackedScalarPower.lean)
in ascending order. A [relation for the top power](FiniteSeries/MonicScalarPower.lean)
then gives a homomorphism by evaluation.

[Factor a combination of columns](FiniteSeries/ColumnPowerProduct.lean)
when the weighted column evaluations share a coefficient factor.
The remaining terms may be in ascending or descending order.

[Evaluate affine combinations of scalar power sums](FiniteSeries/ScalarPowerAffine.lean)
when the input coefficient programs agree modulo the given positive modulus.

[Multiply in quadratic coordinates](FiniteSeries/QuadraticProduct.lean)
given a scalar value for `B²`. In a [monic quotient](FiniteSeries/MonicQuadraticProduct.lean)
the relation `B² = −δ e₀` gives constant part `GK − δ HL`.

[Raise the lifted root to a reduced residue label](FiniteSeries/StandardOppositePoint.lean).
The power packs to the same point used by the matrix and retains
separation over the full period.

[Read a packed Horner scan](FiniteSeries/PackedWordEvaluation.lean)
as a power sum, or combine two scans into the packed value of
`a(Y) + b c(Y)`.

[Evaluate a single term modulo the base](FiniteSeries/ScalarPowerSupport.lean)
when all other coefficients are multiples of the modulus.

[Map a scalar power sum](FiniteSeries/ScalarPowerMap.lean) by transporting
its evaluation point through a coefficient homomorphism.

[Invert a separated root](FiniteSeries/ConjugateRoots.lean)
by raising it to one less than its positive period.

The [derivative of a field polynomial](FiniteFields/SeparableWord.lean)
gives a nonzero word in degree at least two.
[Pack the derivative coefficients](FiniteSeries/WordDerivativeDigits.lean)
to recover that word from a monic sequence.

[Read the digits of a field inverse](FiniteSeries/WordFieldInverse.lean)
to [invert the derivative](FiniteSeries/WordDerivativeInverse.lean)
at the generator of a valid residue field of degree at least two.

[Apply Frobenius `d` times](FiniteSeries/WordFieldFrobenius.lean)
to recover any reduced vector in a valid residue field of degree `d`.

[Map a lifted root into the larger tower](FiniteSeries/WordRootEmbedding.lean)
and identify its projection under the dimension and unit hypotheses.

[Map the opposite root](FiniteSeries/StandardOppositeEmbedding.lean)
using the same ramification index on both sides of the projection.

[Project a monic tower](FiniteSeries/WordTowerProjection.lean)
from degree `Da` modulo `p^k` to degree `Ia` modulo `p` for
`a ≥ 2` and `1 ≤ I ≤ D`.

[Map repeated Fourier tables](FiniteSeries/MappedFourierCopies.lean)
and their row forms. [Compose root evaluation with projection](FiniteSeries/WordRootFourierCopies.lean)
using congruent final scales.

[Construct signed scalar inverses](FiniteSeries/SignedScalarUnits.lean)
at prime power precision and [derive the parameter identities](FiniteSeries/SignedScalarParameter.lean)
from the corresponding power equations.

[Project the lifted Fourier matrix](FiniteSeries/WordTowerFrame.lean)
by mapping the computed root and the inverse scale to their residue values.

[Lift a quadratic unit into the Fourier tower](FiniteSeries/WordTowerSquare.lean).
Its projection to the residue field fixes the sign of the square root.

[Exclude roots of a quadratic using the prime character](PolynomialWords/QuadraticCharacterRoot.lean).
For `d ≡ 7 mod 8` a negative character already rules out `p = 2`.

[Choose an even extension degree](FiniteFields/Words/EvenExtension.lean)
with `H ∣ p^c − 1` using a power of two dividing `H`.

[Pass a univariate rescaling to a product of curve evaluations](DividedPowers/TranslatedCurveProduct.lean)
on supported homogeneous linear forms.

[Transport the inverse norm](FiniteSeries/InverseNormMap.lean) and
[the twist of a curve](DividedPowers/PackedCurveTwist.lean) through
coefficient homomorphisms at the same precision.

[Read a residual product with equal multiplicities](DividedPowers/TranslatedMatrixPower.lean)
from its integral prefactor and the scaled coefficients of one matrix product.

[Raise a parameter block to its defining degree](FiniteSeries/ParameterPartPower.lean),
[recover the rational scalar](FiniteSeries/BlockCoefficientReadback.lean)
and [identify a word coefficient of a jet product](FiniteSeries/WordBlockReadback.lean).

[Evaluate the translated relation](FiniteSeries/TranslatedRootEvaluation.lean)
and [track its parameter](FiniteSeries/TranslatedParameterMap.lean).
[Lift a square root](FiniteSeries/TranslatedSquarePreimage.lean)
to [map into an even degree tower](FiniteSeries/WordTowerTranslation.lean).
The [curve twist](DividedPowers/TranslatedCurveTwist.lean) uses the
quadratic extension of the parameter algebra.

[Read a scalar inverse in coordinate zero](FiniteSeries/MonicScalarInverse.lean)
of the monic algebra.

[Compute the rational Fourier grid](FiniteSeries/WordTowerGrid.lean)
from [a single jet comparison](DividedPowers/TranslatedGrid.lean).
[Undo a common rescaling](DividedPowers/TranslatedRescale.lean) and
[clear the resulting block comparison](FiniteSeries/ScaledBlockAgreement.lean).

[Move a change of argument into the matrix](FiniteSeries/MatrixArgumentAction.lean)
and [apply it to repeated Fourier rows](FiniteSeries/FourierArgumentAction.lean).
[Combine the scalar with a unit](FiniteSeries/ScaledArgumentUnit.lean)
to [read the original block](DividedPowers/TranslatedFourierBlock.lean).

[Compute the theta correction from the first denominator row](DividedPowers/CurveThetaCalibration.lean)
when the initial point is zero and the denominator has constant term one.

[Compute a horizontal coordinate](DividedPowers/HorizontalMotion.lean)
and [transport its weighted form](DividedPowers/HorizontalRescale.lean)
to [test the theta equation over the base](DividedPowers/HorizontalThetaTest.lean).

[Express the horizontal theta test as an arithmetic formula](DividedPowers/HorizontalThetaFormula.lean)
using the polynomial and its derivatives in the table algebra.

[Expand multiplication in the power basis](FiniteSeries/MonicMultiplicationRows.lean)
and [use the companion relation](FiniteSeries/MonicCompanionStep.lean)
to [read the trace in the top coordinate](FiniteSeries/MonicMultiplicationTrace.lean).

[Evaluate the derivative of a polynomial power](FiniteSeries/TowerDerivativeEvaluation.lean),
[account for the scalar offset](FiniteSeries/MonicSubstitutionCoefficients.lean)
and [read the multiplication trace after substitution](FiniteSeries/MonicSubstitutionDerivative.lean).

[Compute a weighted trace from one coordinate](FiniteSeries/TowerWordTrace.lean)
with a common multiplier for every input to a monic tower.

[Evaluate a quadratic curve parameter](DividedPowers/RamifiedQuadratic.lean)
and [project its ramified action to shorter lengths](DividedPowers/RamifiedPrecision.lean)
given a translated coordinate identity over the quadratic algebra.

[Recover a scalar curve action at every positive length](DividedPowers/RamifiedSampleAction.lean)
from a quadratic identity with `2p²+2p` extra degrees and the same
increase in the precision exponent.

[Differentiate equalities in a table quotient](DividedPowers/TableSlopeRestriction.lean)
with one extra row. [Express the theta numerator and tangent](DividedPowers/ThetaCoordinateExpressions.lean)
and [recover both coordinate identities](DividedPowers/ThetaPolynomialAction.lean)
from a theta polynomial test at invertible speed and zero offset.

[Apply the theta identities to two motions](DividedPowers/ThetaMotionCoordinates.lean),
[restrict them to the original curve history](DividedPowers/CurveThetaCoordinates.lean)
and [transfer them to ordinary jets](DividedPowers/WeightedThetaCoordinates.lean)
using normalized multiplicative weights.

[Express the differential identities as finite jet tests](DividedPowers/JetPolynomialTest.lean)
and [obtain a ramified action from a rational map](DividedPowers/RamifiedSamplePolynomial.lean)
with normalized constant rows on the translated cubic.

[Substitute in arbitrary Taylor sums](DividedPowers/OrdinaryTaylorComposition.lean),
[evaluate the theta numerators](DividedPowers/ThetaActionExpressions.lean)
and [construct the parameter action](DividedPowers/ThetaJetAction.lean).
[Recover the translated coordinate symmetry](DividedPowers/TranslatedThetaAction.lean)
from a normalized theta test with two extra rows at unit speed.

[Invert a root of a negative unit](DividedPowers/NegativeRootInverse.lean)
and [transport a horizontal theta test](DividedPowers/HorizontalThetaAction.lean)
to an algebra containing that root, preserving the modulus.

[Read the inert leading row from a finite symmetry](DividedPowers/InertSampleAction.lean).
The [scalar choice](DividedPowers/InertScalarReduction.lean) depends
only on the constant coefficient of the parameter modulo `p`.

[Compute dual weights in a monic quotient](FiniteSeries/MonicDualWeight.lean)
to read any coordinate as the top coefficient of a product.

[Use modular linearity](FiniteSeries/LinearFunctionalRules.lean)
to [represent a functional by one top coefficient](FiniteSeries/MonicFunctional.lean)
over a monic quotient, including at composite moduli.

[Read a coordinate of a tower digit](FiniteSeries/TowerSlotFunctional.lean)
linearly at full precision. With a compatible base map, the last
digit after shifting recovers the base retraction.

[Interchange row and column sums of residue vectors](FiniteAlgebra/ResidueVectorFubini.lean)
at any positive modulus.

For a response depending on a field matrix, [set up the array](FiniteFields/Words/FieldResponseGrid.lean)
and [evaluate the matrix and degree sums](FiniteFields/Words/FieldResponseRows.lean).
[Move fixed actions through a finite sum](FiniteAlgebra/ResidueActionFold.lean)
to [transfer a table of responses](FiniteFields/Words/FieldResponseTransfer.lean).

[Compare two linear coefficients](IntegerLinearTerm.lean) from equal values
`ma + m²r = mb + m²s` at a single `m > |a−b|`.

[Expand a power about −x](IntegerPowerTaylor.lean).
For `x+z=u` the terms after `(−x)^(k+1)+(k+1)u(−x)^k` in
`z^(k+1)` are an integer multiple of `u²`.

[Associate cyclic products and rotate a factor](FiniteAlgebra/CyclicAssociativity.lean) with
arbitrary rational input codes.

[Read a vector binomial transform](FiniteAlgebra/RationalBinomialVector.lean) one coordinate
at a time, including after multiplication by a fixed element.

[The binomial product of two cyclic vector families](FiniteAlgebra/CyclicBinomialProduct.lean)
is symmetric in the families at every coordinate below the dimension.

[Move a binomial transform between two factors](FiniteAlgebra/CyclicBinomialExchange.lean)
by exchanging the indices in a triangular sum.

[Apply Pascal’s rule to a vector transform](FiniteAlgebra/RationalBinomialVectorShift.lean) by
reading its coordinates and recovering equality of the packed codes.

[Isolate the initial term of a rotated recurrence](FiniteAlgebra/CyclicBinomialSeed.lean)
inside a binomial product, including in degree zero.

[Multiply a family of adjacent sums](FiniteAlgebra/CyclicBinomialAdjacent.lean) using Pascal’s
rule and the rotated transform law in the next degree.

[Derive a quadratic recurrence](FiniteAlgebra/CyclicBinomialRecurrence.lean) from a finite shift
law by cancelling the common term in two binomial products.

[Move fixed left multiplication through a binomial transform](FiniteAlgebra/CyclicBinomialProjection.lean)
for any multiplication table.

[Add and negate packed rational vectors](FiniteAlgebra/RationalVectorAddition.lean). Adding zero
normalizes every input coordinate.

[Distribute a fixed left factor](FiniteAlgebra/RationalVectorDistributivity.lean) over vector addition,
scaling and zero for any multiplication table.

[Normalize the coordinates of a cyclic vector](FiniteAlgebra/CyclicReduction.lean) by
multiplying by the basis vector at zero.

[Identify vector terms by derivable equality](FiniteAlgebra/CyclicQuotient.lean) of their
reduced codes in a fixed iPRA context.

[Calculate in the commutative ring of cyclic vectors](FiniteAlgebra/CyclicRing.lean)
and recover iPRA proofs of equalities between products.

[Read a natural scalar in the cyclic ring](FiniteAlgebra/CyclicNaturalScale.lean). A fixed
numeral acts by multiplication by its cast.

[Read the degree-zero transform](FiniteAlgebra/CyclicBinomialZero.lean) and its rotation in
the quotient ring.

[Expand finite vector sums and transforms](FiniteAlgebra/CyclicBinomialNumeral.lean) in the
cyclic ring at any fixed natural length or degree.

[Expand a binomial product](FiniteAlgebra/CyclicBinomialExpansion.lean) of two arbitrary cyclic
vector families at a fixed degree.

[Permute cyclic coordinates by a unit](FiniteAlgebra/CyclicDilation.lean) without changing
the multiplication law.

[Compute the first five terms after the initial value](FiniteSeries/BinomialSquareTerms.lean)
of a binomial square recurrence in any commutative ring.

[Rational scaling](FiniteAlgebra/CyclicScaleReduction.lean) produces reduced cyclic vectors.

[Conjugate a cyclic vector](FiniteAlgebra/CyclicConjugation.lean) by negating the index
and reducing its coefficients.

[Read a unit dilation as a ring endomorphism](FiniteAlgebra/CyclicRingDilation.lean)
for periods at least two.

[Pass conjugation to the cyclic ring](FiniteAlgebra/CyclicRingConjugation.lean) as an involution
commuting with the unit action.

[Embed a cyclic rational ring into a refined period](FiniteAlgebra/CyclicPeriodEmbedding.lean)
via `[a mod M] ↦ [a·F mod (M·F)]`, preserving products, adjoints, unit dilations, and composition.

[Add two projected reciprocals](ProjectedReciprocals.lean) for a unit and its inverse
in an arbitrary commutative ring, allowing zero divisors.

[Read a dot product as a constant coefficient](FiniteAlgebra/CyclicCorrelation.lean) by
conjugating the first factor.

[Raise cyclic vectors to variable exponents](FiniteAlgebra/CyclicRingPowers.lean) by
primitive recursion on canonical representatives.

[Apply Cauchy–Schwarz to cyclic products](FiniteAlgebra/CyclicCauchy.lean) at
coefficient zero for any positive period.

[Take powers of products and adjoints](FiniteAlgebra/CyclicPowerAdjoint.lean) using
any representatives of the cyclic classes.

[Bound the codes of successive cyclic products](FiniteAlgebra/CyclicProductCap.lean)
by taking finite maxima over possible inputs.

[Transfer a unit dilation between factors](FiniteAlgebra/CyclicDualDilation.lean) by using
the inverse multiplier at coefficient zero.

[Read a ring equality at a chosen coordinate](FiniteAlgebra/CyclicRingCoordinates.lean) of
two cyclic products.

[Form moments of powers of a skew element](FiniteAlgebra/CyclicSkewMoments.lean).
Their constant coefficients are nonnegative and log-convex.

[Cancel powers of an involution](FiniteAlgebra/CyclicPowerUnit.lean) at internal exponents
in the cyclic ring.

[Sum weighted inverse dilations](FiniteAlgebra/CyclicWeightedDilation.lean) and read the constant
coefficient of the product as a sum of scalar pairings.

[Carry signed fraction representatives through vector operations](FiniteAlgebra/CyclicRepresentatives.lean)
at any valid coordinate. A positive common denominator suffices
for addition.

[Sum unit dilations](FiniteAlgebra/CyclicUnitOrbit.lean) of a cyclic vector and
read the product with an arbitrary second vector entrywise.

[Obtain nonnegative constant coefficients](FiniteAlgebra/CyclicPositiveSquares.lean) from
adjoint squares in the cyclic ring at period `d ≥ 2`.

[Bound a cyclic constant coefficient on both sides](FiniteAlgebra/CyclicSquareBounds.lean)
by recognizing two adjoint squares.

[Evaluate cyclic products at dilations by 1 and −1](FiniteAlgebra/CyclicDilationEndpoints.lean),
including the sign of the constant coefficient on skew inputs.

[Preserve a vanishing product coordinate](FiniteAlgebra/CyclicSignedCoordinate.lean) under
scaling and under internal powers of scalar multiples of the unit.

[Obtain a positive cyclic pairing](FiniteAlgebra/CyclicWeightedTest.lean) by summing
two-point lower bounds and using a strict bound on the total majorant.

[Expand a power at the larger endpoint](PowerBackwardDifference.lean).
For `x = z + u`, the remainder after the linear correction is
a natural multiple of `u²`, including at `u = 0`.

[Compare inputs with the same image](FiniteAlgebra/TranslationTable.lean)
by factoring one through an element of
the kernel of a multiplication map.

[Compute packing and covering maps](FiniteAlgebra/TranslationBoxPrograms.lean)
with the chosen multiplication table
and four binary readers.

[Bound a packing of translates](FiniteAlgebra/TranslationPacking.lean)
using the product of the image sizes
of two table endomorphisms.

[Compare a packing with a cover](FiniteAlgebra/TranslationCover.lean)
when G maps every value of F to the
identity of the translation table.

[Test whether a translate covers a target](FiniteAlgebra/TranslationTest.lean)
by combining kernel membership with
a bounded search.

[Compare group elements by cosets](FiniteAlgebra/TranslationCosets.lean)
using any bounded list of subgroup
elements closed under products and
inverses and containing the identity.

[Number cosets meeting the identity fiber](FiniteAlgebra/TranslationRepresentatives.lean)
by retaining one representative in each
coset that meets F(x) = e.

[Use the image of a group endomorphism](FiniteAlgebra/TranslationImage.lean)
as the subgroup for a computed coset cover.

[List separated shifts of a row family](FiniteAlgebra/TranslationShifts.lean)
using a quotient and remainder to read
the two indices.

[Read the row and shift from a product](FiniteAlgebra/TranslationShiftRecovery.lean)
even after translation by a value of F.

[Bound the number of shifted rows](FiniteAlgebra/TranslationIndex.lean)
by the number of cosets of the image
of G meeting the kernel of F.

[Test coset equality on the identity fiber](FiniteAlgebra/TranslationLabelEquality.lean)
by comparing computed labels.

[Compute a translation witness](FiniteAlgebra/TranslationPreimage.lean)
by bounded search in the table.

[Enumerate a bounded family of translates](FiniteAlgebra/TranslationExtension.lean)
of the image of a table endomorphism.

[Exchange the middle factors of two products](FiniteAlgebra/TranslationProductExchange.lean)
in a commutative group table.

[Add exponents in a finite group table](FiniteAlgebra/TranslationPowers.lean)
and propagate kernel membership along
a program of successive powers.

[Reduce the product of two powers](FiniteAlgebra/TranslationPowerReduction.lean)
modulo the image of an endomorphism
when the nth power equals F(g).

[Pair each power with a complementary power](FiniteAlgebra/TranslationPowerComplement.lean)
so their product lies in the given image.

[Locate powers and image values](FiniteAlgebra/TranslationPowerMembership.lean)
in the list of extended rows.

[Check closure under multiplication](FiniteAlgebra/TranslationExtensionProduct.lean)
for the list of powers times image values.

[Build a subgroup from an endomorphism image and powers](FiniteAlgebra/TranslationExtensionSubgroup.lean)
when the nth power of g equals F(g).

[Separate powers modulo an image](FiniteAlgebra/TranslationPowerDifference.lean)
by testing the positive differences
of exponents below n.

[Build a group table from inverses](FiniteAlgebra/TranslationMonoid.lean)
for a commutative monoid on a bounded
interval.

[Obtain the change endomorphism](FiniteAlgebra/TranslationChange.lean)
from the equation G(i)i = A(i)
for an endomorphism A.

## Catalog

- [`MODULES.md`](MODULES.md) — 444-module catalog linking each Lean file to its source packet and proved theorems.
