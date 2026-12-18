# `Analysis/RationalArithmetic`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **464 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Rational and Gaussian-rational arithmetic infrastructure: complex arguments/circles, covers, directions, distances, embeddings, fibers, finite sums/products, grids, intervals, norms, order bounds, powers, representations, scaling, row spans, and translations.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Complex/` | 22 | Right-half-plane arguments, circle parametrizations and [Gaussian integer operations](Complex/GaussianIntegerOperations.lean). |
| `Covers/` | 11 | φ-covers, finite span covers, and subspace searches. |
| `Directions/` | 7 | Unit/rational direction selections. |
| `Distances/` | 18 | Scalar and Gaussian rational metrics and sup distances. |
| `Embeddings/` | 13 | Natural/integer/rational/Gaussian embeddings and [reading integers from Gaussian scalars](Embeddings/GaussianIntegerReading.lean). [Recover a rational code from a scaled Gaussian identity](Embeddings/GaussianScaledReading.lean), [recover a natural point](Scaling/GaussianRationalNaturalPoint.lean), [read a scaled product](Embeddings/GaussianScaledProduct.lean), [combine scaled factors](FiniteSums/RationalIdentities/RationalScaledFactors.lean) and [sum centered products](FiniteSums/WeightedSums/GaussianCenteredProduct.lean). |
| `Fibers/` | 4 | Completed-fiber right inverses and fiber arithmetic. |
| `FiniteProducts/` | 25 | Factor operations, polynomial factors, and product estimates. |
| `FiniteSums/` | 113 | Rational identities, [interleaving the coordinates of a rectangular list](FiniteSums/Reindexing/RationalInterleave.lean), [uniform sum bounds](FiniteSums/RationalIdentities/RationalUniformTermBound.lean), [single-term rational sums](FiniteSums/RationalIdentities/SingleTerm.lean), [single-term Gaussian sums](FiniteSums/GaussianRationalSingleTerm.lean), [vector scaling](FiniteSums/WeightedSums/RationalVectorScaling.lean), [rational permutations](FiniteSums/Reindexing/RationalPermutationSum.lean), [Cartesian products of permutations](FiniteSums/Reindexing/RationalCartesianPermutation.lean), [sums of products on a grid](FiniteSums/Reindexing/RationalCartesianSums.lean), [permutations from inverse embeddings](FiniteSums/Reindexing/RationalRetraction.lean), [nonnegative sums along embeddings](FiniteSums/Reindexing/RationalEmbeddedSum.lean), [reindexing by value](FiniteSums/Reindexing/RationalReindexValues.lean), [copies of a permutation](FiniteSums/Reindexing/RationalBlockPermutation.lean), [relative positions in blocks](FiniteSums/Reindexing/RationalBlockDifference.lean), [permutations on one fiber](FiniteSums/Reindexing/RationalFiberPermutation.lean) and sums with [equivalent representatives](FiniteSums/Reindexing/RationalReindexedValues.lean), [invariant pairings](FiniteSums/Reindexing/RationalInvariantPairing.lean), [separate the index parameter](FiniteSums/Reindexing/GaussianSummandLift.lean), [select slots](FiniteSums/Reindexing/SpreadSplitSlots.lean) and [restrict the sum to those slots](FiniteSums/Reindexing/SpreadSplitRestriction.lean), [orbit sums](FiniteSums/Reindexing/RationalOrbitPairing.lean) and [means](FiniteSums/Reindexing/RationalMeanPairing.lean), [mean square by correlations](FiniteSums/Reindexing/RationalMeanCorrelation.lean), [scaling correlations](FiniteSums/Reindexing/RationalCorrelationScale.lean), [embedding rational correlations](FiniteSums/Reindexing/RationalEmbeddedCorrelation.lean), [squares of signed samples](FiniteSums/RationalIdentities/RationalSignedSquares.lean), [signed Cauchy–Schwarz](FiniteSums/RationalIdentities/RationalSignedPairing.lean), [paired budgets](FiniteSums/RationalIdentities/RationalDotBound.lean), [cleared averages](FiniteSums/RationalIdentities/RationalClearedAverage.lean), [two cleared contributions](FiniteSums/RationalIdentities/RationalClearedPair.lean) and [natural weights](FiniteSums/RationalIdentities/RationalNaturalWeights.lean), Gaussian reindexing/Fubini, weighted sums, [signed sums](FiniteSums/RationalSignedSize.lean) [absolute bounds](FiniteSums/RationalSignedBound.lean) and [clipped signed samples](FiniteSums/RationalPhaseClamp.lean). |
| `GoldenRatio/` | 9 | Rational approximations to the golden ratio. |
| `Grids/` | 12 | Finite rational grids and cube minimization. |
| `Intervals/` | 7 | Interval arithmetic and enclosures. |
| `Norms/` | 24 | Polynomial norms, Gaussian-rational norm bounds and [squared norms of real parts](Norms/GaussianBounds/GaussianRealEnergy.lean). |
| `OrderBounds/` | 41 | [Eliminating a rational between natural bounds](OrderBounds/RationalEnergyComparison.lean), [averaging with additive error](OrderBounds/RationalAverageAllowance.lean), [multiplying relative bounds](OrderBounds/RationalProductRatios.lean), [rescaling by a density](OrderBounds/RationalScaledCorrelation.lean), [bounding the loss from a smaller support](OrderBounds/RationalRestrictedDensity.lean), [combining three moment estimates](OrderBounds/RationalMomentBudgets.lean), [absorbing one eighth of the unknown norm](OrderBounds/RationalAverageAbsorption.lean), [changing the natural scale](OrderBounds/RationalNormTransfer.lean), [rational margins above one](OrderBounds/RationalQueryGap.lean), [complementary trace bounds](OrderBounds/RationalTraceBounds.lean), [lower](OrderBounds/RationalScaledLower.lean) and [upper](OrderBounds/RationalScaledUpper.lean) scale relaxation, [paired squares](OrderBounds/RationalPairedSquares.lean), [three signed errors](OrderBounds/RationalThreeErrors.lean), slack removal, Gaussian term/division budgets and [bounds on the signed parts of an integer](OrderBounds/GaussianIntegerParts.lean) and [rational upper bounds from Gaussian sizes](OrderBounds/SpreadBasisShortScalar.lean). |
| `Powers/` | 29 | Pochhammer symbols, power sums, Gaussian powers, and rational power tails. |
| `PrimeDivisibility/` | 48 | [Valuations under rescaling](PrimeDivisibility/RationalScaleValuation.lean), [prescribed signed valuations](PrimeDivisibility/PrescribedValuations.lean), [least exponents for two prices](PrimeDivisibility/PairedValuations.lean), [absolute comparison by valuations](PrimeDivisibility/AbsoluteComparison.lean), [minimal joint multipliers](PrimeDivisibility/PairedMinimum.lean), [reserve after adjustment](PrimeDivisibility/PairedReserve.lean), [denominators with bounded costs](PrimeDivisibility/AllowanceDenominator.lean), [denominator exponents](PrimeDivisibility/DenominatorExponent.lean), prime powers in [rational](PrimeDivisibility/Scalar.lean) and [Gaussian rational](PrimeDivisibility/Gaussian.lean) arithmetic, [agreement](PrimeDivisibility/Agreement.lean) of rational codes, [integer representatives](PrimeDivisibility/IntegerAgreement.lean), [negation](PrimeDivisibility/NegativeAgreement.lean), [division by units](PrimeDivisibility/UnitDivisionAgreement.lean), [Gaussian congruence](PrimeDivisibility/GaussianAgreement.lean), [finite sums and products](PrimeDivisibility/GaussianAgreementSums.lean), [real-axis embedding](PrimeDivisibility/GaussianAgreementEmbedding.lean), [scaled fractions](PrimeDivisibility/ScaledNaturalFraction.lean), [denominator loss](PrimeDivisibility/DenominatorLoss.lean), [scaled natural sums](PrimeDivisibility/ScaledNaturalSums.lean), [integrality after reduction](PrimeDivisibility/IntegralReduction.lean), and [residue equations and scale descent](PrimeDivisibility/ResidueEquation.lean). |
| `Representations/` | 21 | Canonical rational/Gaussian encodings, [polynomial identities on integer codes](Representations/NaturalCodeTactic.lean) and [nonzero rational factors](Representations/RationalPrimeFactors.lean), with [fraction products](Representations/RationalSplitFractions.lean), [absolute values](Representations/RationalAbsoluteProduct.lean), [cancellation](Representations/RationalJacobiScalar.lean) [separation modulo integers](Representations/RationalCharacterTest.lean) and [scaling to a prescribed difference](Representations/RationalCharacterDichotomy.lean). |
| `Scaling/` | 3 | Dyadic and rational scaling lemmas. |
| `Spans/` | 42 | Row-span pivoting, membership, minors, rank, and annihilators. |
| `StandardModel/` | 7 | Interpret Gaussian computations on the natural numbers and [encode signed tables](StandardModel/StandardGaussianSignedTable.lean). |
| `Translations/` | 4 | Translation invariance and shift lemmas. |

[Preserve strict inequalities under normalization](OrderBounds/RationalStrictFractions.lean). [Test the radius of a rational scalar by clearing its denominator](OrderBounds/RationalEmbeddedRadius.lean). [Squared magnitude bounds](OrderBounds/RationalSquaredBounds.lean) give a
[weighted sum estimate](FiniteSums/RationalIdentities/RationalWeightedMagnitude.lean) for signed terms.
[Scaled term bounds](FiniteSums/RationalIdentities/RationalScaledTermBound.lean)
and [positive parts](FiniteSums/RationalIdentities/RationalPositivePartBound.lean)
allow a [bound by output fibers](FiniteSums/RationalIdentities/RationalFiberOutput.lean)
after clearing denominators.
[A double sum](FiniteSums/RationalIdentities/RationalDoubleFiber.lean) needs
only one family of weights with two labels.
[A single supported term](FiniteSums/RationalIdentities/RationalSingleRaw.lean)
can be evaluated up to rational equality for arbitrary codes.
[Grouping by a bounded label](FiniteSums/Reindexing/RationalFiberSum.lean) preserves the sum of signed rational weights.
[A left inverse on a finite fiber](FiniteSums/Reindexing/RationalFiberInverse.lean) is also a right inverse there.
[Cyclic shifts](FiniteSums/Reindexing/RationalCyclicPrograms.lean) accept displacements larger than the period.
[A nonzero sum](FiniteSums/RationalIdentities/RationalNonzeroSummand.lean) gives a computed index with rationally nonzero weight.
[A scaled square comparison](FiniteSums/RationalIdentities/RationalScaledPairSquare.lean)
clears two independent denominators in the pairing estimate.

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
