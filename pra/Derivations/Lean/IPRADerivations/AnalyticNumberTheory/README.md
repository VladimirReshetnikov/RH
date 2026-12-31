# `AnalyticNumberTheory`

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **14,384 Lean modules** on 31 December 2026, covering analytic number theory in `Prf PRAAx`, including the **work-in-progress formalization of Dirichlet GRH in iPRA** ([`GRH/`](GRH/README.md), about 11,000 modules).

## Subdirectories

| Directory | Lean files | Scope |
|---|---:|---|
| **[`GRH/`](GRH/README.md)** | **11,561** | **WIP proof of Dirichlet GRH embedded in iPRA**, targeting `Prf PRAAx [] RiemannIPRA.GRH`. Tracked live in [`GRH-CLAIMS.md`](../../../GRH-CLAIMS.md) and documented in [`grh_ipra_proof`](../../../../docs/reports/grh_ipra_proof/README.md). |
| [`Riemann/`](Riemann/README.md) | 109 | Literal iPRA statements `RiemannIPRA.RH`, `GRH`, `ERH` (`Hypotheses.lean`), `StandardReading.lean`, internal equivalences, and prime criteria. |
| [`DirichletCharacters/`](DirichletCharacters/) | 60 | [Root exponents](DirichletCharacters/RootExponents.lean) describe the values on units. [Digit vectors](DirichletCharacters/RawExponentVectors.lean) encode all the values, and [arithmetic tests](DirichletCharacters/ExponentValidity.lean) recognize nonprincipal characters. [Digit multiplication](DirichletCharacters/DigitProduct.lean) respects changes of root order. [Right cancellation](DirichletCharacters/DigitCancellation.lean) recovers a factor from equal products. [Periodic sums](DirichletCharacters/CharPartialSums.lean), [weighted windows](DirichletCharacters/WeightedCharacterWindows.lean), and [dyadic intervals](DirichletCharacters/DyadicCharacterIntervals.lean) control partial sums from arbitrary starting points. [Real characters](DirichletCharacters/Real/RealCharClosure.lean) and [quadratic smoothing](DirichletCharacters/Real/QuadraticSmoothingReciprocal.lean) give a finite lower bound for reciprocal sums. [Rounded prefixes](DirichletCharacters/RootWeightReading.lean) converge to the Dirichlet L-function for rational arguments above one. |
| [`ArithmeticFunctions/`](ArithmeticFunctions/README.md) | 455 | Dirichlet convolution, divisor sums (`τ`, `σ`, `σ_r`), prime-power factorization/valuations, von Mangoldt `Λ`, Möbius `μ` / Mertens / Liouville, Ramanujan sums and cyclic projector, and Euler's totient `φ`. |
| [`PrimeNumberTheorem/`](PrimeNumberTheorem/README.md) | 82 | Effective elementary Prime Number Theorem in iPRA: Selberg's symmetry formula, contraction blocks, and explicit moduli (`Moduli/FinalPNT.lean`). |
| [`Sieve/`](Sieve/README.md) | 39 | Finite/Legendre sieve counting, denominator smoothness bounds, quadratic-form bilinear expansions, and sieve weight bounds. |
| [`Robin/`](Robin/README.md) | 30 | Robin's inequality estimates, lcm-bridge bounds, and regular-name infrastructure for $\exp/\gamma$. |
| [`Primes/`](Primes/README.md) | 40 | Elementary prime theorems (Euclid, least prime factor), Bertrand's postulate, Chebyshev counting bounds, and Brun/Vaughan progression identities. [Removing equal blocks from a prime total](Primes/Elementary/PrimeQuotientDescent.lean). |
| [`HarmonicSums/`](HarmonicSums/README.md) | 475 | Elementary harmonic bounds and divergence of prime reciprocals (`EulerDomination`). |
| `ModularArithmetic/` | 1,481 | [Modular sum divisibility, prime-power cofactor stripping, and class-number valuation annihilation for `primePowerChar`](ModularArithmetic/PrimePowerClassAnnihilation.lean). [Additive subgroup orders modulo `R` and non-Wieferich / mod-`8` full-order criteria for `primePowerChar`](ModularArithmetic/CyclicAdditiveSubgroups.lean). [Principal-unit discrete-log spec, exponent recovery, injectivity, kernel, and tower compatibility for `primePowerChar`](ModularArithmetic/PrimePowerCharacterKernel.lean). [Constructive two-modulus CRT term `crtSolve` and prime-power character surjectivity](ModularArithmetic/ConstructiveChineseRemainder.lean). [Quotient, scaling, and sum combinators on binary character tags and vanishing at `-1` for all prime powers](ModularArithmetic/CompositeCyclicCharacters.lean). [Lifting-the-exponent and exact order of `1 + p` modulo powers of any odd prime](ModularArithmetic/OddPrimePowerGenerator.lean). [Principal-subgroup discrete logarithms and unified prime-power additive characters](ModularArithmetic/PrincipalUnitLog.lean). [Discrete-logarithm group-homomorphism laws and quotient cyclic characters](ModularArithmetic/PrimitiveLogAlgebra.lean). [Find a nonzero frequency under an invertible residue pairing](ModularArithmetic/FrequencyPairing.lean). [Invert the cofactor of a positive denominator](ModularArithmetic/CofactorInverse.lean) and [read the quotient at lower precision](ModularArithmetic/ScalarQuotient.lean). [Reduce a small number modulo a larger power](ModularArithmetic/LargePowerRemainder.lean). [Reduce a remainder to a smaller power of the base](ModularArithmetic/PowerRemainder.lean). [Detect a nonzero generator in a bounded sum of residues](ModularArithmetic/ModelCombinations.lean). [Analyze the first overlap of Krylov frames](ModularArithmetic/MatrixTuples/ColumnKrylovFixed.lean). [Find the first dependent Krylov block](ModularArithmetic/MatrixTuples/PackedBlockKrylovSearch.lean). [Extend invariance along a growing frame](ModularArithmetic/MatrixTuples/ColumnShearExtension.lean). [Rotate a prefix stabilizer past the radical average](ModularArithmetic/MatrixTuples/ColumnPrefixNormalizer.lean). [Transfer cancellation at a mixed intersection](ModularArithmetic/MatrixTuples/ColumnMixedTransfer.lean). [Realize perturbations at a mixed intersection](ModularArithmetic/MatrixTuples/PackedMixedMeet.lean). [Reduce to disjoint subspaces by induction](ModularArithmetic/MatrixTuples/ColumnDisjointInduction.lean). [Transfer through the actual intersection](ModularArithmetic/MatrixTuples/ColumnMeetTransfer.lean). [Factor through a common kernel](ModularArithmetic/MatrixTuples/ColumnKernelQuotient.lean). [Complete a basis from a rectangular kernel](ModularArithmetic/MatrixTuples/ColumnKernelComplement.lean). [Compute nullity and span the kernel](ModularArithmetic/MatrixTuples/PackedKernelSpan.lean). [Factor a radical action through an intersection](ModularArithmetic/MatrixTuples/PackedPrefixMeet.lean). [Transfer cancellation from a smaller radical](ModularArithmetic/MatrixTuples/ColumnRadicalTransfer.lean). [Cancel both translates along any hyperplane radical](ModularArithmetic/MatrixTuples/ColumnHyperplaneRadical.lean). [Transpose a rectangular shear and swap the blocks](ModularArithmetic/MatrixTuples/PackedBlockDual.lean). [Conjugate a companion matrix to its transpose](ModularArithmetic/MatrixTuples/PackedLabelConjugation.lean). [Count intertwiners in either direction](ModularArithmetic/MatrixTuples/PackedHomDual.lean). [Take adjoints in the packed Frobenius pairing](ModularArithmetic/MatrixTuples/PackedFrobeniusAdjoint.lean). [Cancel both translates along any line radical](ModularArithmetic/MatrixTuples/ColumnLineRadical.lean). [Construct the stable block of Krylov columns](ModularArithmetic/MatrixTuples/ColumnKrylovSpan.lean). [Bound the coordinates of the first dependent column](ModularArithmetic/MatrixTuples/ColumnDependentColumn.lean). [Cancel both translates of a primary line](ModularArithmetic/MatrixTuples/ColumnProperLine.lean). [Split the shear on the cyclic block and its complement](ModularArithmetic/MatrixTuples/PackedShearLine.lean). [Transport a line radical by a change of basis](ModularArithmetic/MatrixTuples/PackedShearTransportProduct.lean). [Conjugate the rectangular correction to a single-row variation](ModularArithmetic/MatrixTuples/PackedTwistConjugation.lean). [Permute rectangular blocks by a companion shear](ModularArithmetic/MatrixTuples/PackedTwistPermutation.lean). [Cancel the line radical from a cyclicity test](ModularArithmetic/MatrixTuples/ColumnCyclicLine.lean). [Cancel a radical with a fixed companion basis](ModularArithmetic/MatrixTuples/ColumnCompanionCoset.lean). [Cancel a packet conjugate to a companion family](ModularArithmetic/MatrixTuples/ColumnCompanionPacket.lean). [Sum an indicator over companions with a fixed coefficient](ModularArithmetic/MatrixTuples/PackedSliceIndicator.lean). [Reflect the corner congruence](ModularArithmetic/MatrixTuples/PackedCornerReflection.lean). [Read the companion corner after splicing](ModularArithmetic/MatrixTuples/PackedCompanionCorners.lean). [Identify the unique supported companion in every positive multiple of the label degree](ModularArithmetic/MatrixTuples/PackedCompanionPowers.lean). [Splice two Hessenberg blocks](ModularArithmetic/MatrixTuples/PackedSpliceSupport.lean). [Detect equality of companion rows by support](ModularArithmetic/MatrixTuples/PackedCompanionSupport.lean). [Identify last-row perturbations with all companion matrices](ModularArithmetic/MatrixTuples/PackedHessenbergCompanion.lean). [Construct the Krylov basis of a Hessenberg matrix](ModularArithmetic/MatrixTuples/PackedHessenbergKrylov.lean). [Count rectangular intertwiners from a companion matrix](ModularArithmetic/MatrixTuples/PackedCompanionBound.lean). [Cancel at each prescribed constant coefficient](ModularArithmetic/MatrixTuples/ColumnPrimaryConstants.lean). [Reduce all radical sums to one scalar correlation](ModularArithmetic/MatrixTuples/ColumnRadicalCorrelation.lean). [Cancel two-sided translates preserving a coordinate subspace](ModularArithmetic/MatrixTuples/ColumnStableCoset.lean). [Cancel scalar systems at successive lift levels](ModularArithmetic/MatrixTuples/PackedTriangularCancellation.lean). [Cancel two-sided translates with a fixed prefix](ModularArithmetic/MatrixTuples/ColumnFixedPrefix.lean). [Cancel a translated radical sum with a companion prefix](ModularArithmetic/MatrixTuples/ColumnPrefixCoset.lean). [Restrict the primary support](ModularArithmetic/MatrixTuples/ColumnPrimaryRestriction.lean) and [cancel packets with a companion prefix](ModularArithmetic/MatrixTuples/ColumnPrefixPacket.lean). [Derive cancellation from a Gram factor of the tuple table](ModularArithmetic/MatrixTuples/ColumnRadicalGram.lean). [Cancel the radical on the selected projector](ModularArithmetic/MatrixTuples/ColumnRadicalProjector.lean). [Cancel radical sums between two translations](ModularArithmetic/MatrixTuples/ColumnRadicalCancellation.lean). [Recover the primary packet from traces of translates](ModularArithmetic/MatrixTuples/ColumnPrimaryCharacter.lean). [Multiply radical matrices](ModularArithmetic/MatrixTuples/ColumnRadicalProduct.lean) and [transfer cancellation to tuple order](ModularArithmetic/MatrixTuples/ColumnRadicalSum.lean). [Identify primary support on the radical](ModularArithmetic/MatrixTuples/ColumnRadical.lean) and [sum the canonical packet](ModularArithmetic/MatrixTuples/ColumnRadicalPacket.lean). Euler's theorem, Fermat's little theorem, multiplicative orders, CRT bijection, RSA correctness, [halving](ModularArithmetic/Halving.lean), [first divisible powers](ModularArithmetic/FirstDivisiblePower.lean), [principal units](ModularArithmetic/PrincipalUnits.lean), [residue differences](ModularArithmetic/ResidueDifference.lean), [additive cancellation and reflection](ModularArithmetic/AdditiveCancellation.lean), [scaled divisibility](ModularArithmetic/ScaledDivisibility.lean), [initial residue classes](ModularArithmetic/ProgressionGap.lean), [prime-power inverses](ModularArithmetic/PrimePowerInverse.lean), [dyadic inverses](ModularArithmetic/DyadicInverse.lean), [powers of inverses](ModularArithmetic/InversePowers.lean), [inverse differences](ModularArithmetic/OneMinusInverse.lean), [order certificates](ModularArithmetic/NumeralOrder.lean), [primitive residues](ModularArithmetic/PrimitiveResidue.lean), [bounded logarithms](ModularArithmetic/PrimitiveLog.lean), [square classes at prime powers](ModularArithmetic/PrimitiveLogLift.lean), [quadratic periods](ModularArithmetic/QuadraticPeriod.lean), [signed recurrences](ModularArithmetic/ProjectedRecurrence.lean), [frame normalization](ModularArithmetic/FrameNormalization.lean), [periods](ModularArithmetic/FramePeriod.lean), [reduced residues](ModularArithmetic/ReducedResidues.lean), [unit ranks](ModularArithmetic/UnitRank.lean), [permutations of the units](ModularArithmetic/UnitPermutation.lean), [unit actions](ModularArithmetic/UnitAction.lean), [reflection by minus one](ModularArithmetic/ResidueReflection.lean), [signed Frobenius multipliers](ModularArithmetic/NegativePower.lean), [recovery exponents](ModularArithmetic/PowerRecovery.lean), [Teichmüller powers](ModularArithmetic/TeichmullerPower.lean), [scalar characters](ModularArithmetic/TeichmullerCharacter.lean), [precision gain](ModularArithmetic/PowerPrecision.lean), [compatible lifts](ModularArithmetic/TeichmullerPrecision.lean), [cyclic frequencies](ModularArithmetic/CyclicFrequency.lean), [dyadic displacements](ModularArithmetic/DyadicDisplacement.lean), [frequency separation](ModularArithmetic/DyadicFrequency.lean), [shifted indices](ModularArithmetic/CharacterIndex.lean) and [degree annihilators](ModularArithmetic/DegreeAnnihilation.lean). [Vector equations](ModularArithmetic/VectorEquation.lean) solve a common scalar congruence on every coordinate. [Annihilated vectors](ModularArithmetic/VectorAnnihilator.lean) recover multiples of a divisor of the modulus from a vanishing product. [Vector scaling](ModularArithmetic/VectorScaling.lean) lifts scalar congruences to finite sequences of arbitrary width. [Krylov sequences](ModularArithmetic/Krylov/SpreadKrylovPlaces.lean) give the block count. [Control the fraction of singular tuples](ModularArithmetic/MatrixTuples/SpreadSingularDensity.lean) and [sum the bounds on admissible bases](ModularArithmetic/MatrixTuples/SpreadSingularCounts.lean). [Invertible tuples](ModularArithmetic/MatrixTuples/SpreadSingularGroup.lean) have [two equivalent enumerations](ModularArithmetic/MatrixTuples/SpreadSingularCodeRank.lean) and [compatible conjugation maps](ModularArithmetic/MatrixTuples/SpreadSingularCodeFactor.lean). [Transport the chain phase](ModularArithmetic/MatrixTuples/SpreadSplitUnipotentTransport.lean) and [factor a product correlation](ModularArithmetic/MatrixTuples/SpreadSingularProductCorrelation.lean). [Evaluate a single entry in a trace pairing](ModularArithmetic/MatrixTuples/SpreadSplitPointPair.lean) and [select a coordinate with a unit vector](ModularArithmetic/MatrixTuples/SpreadSplitUnitProbe.lean). [Test a character on one factor](ModularArithmetic/MatrixTuples/SpreadSingularCodeCharacter.lean) and [enumerate the strict upper blocks](ModularArithmetic/MatrixTuples/SpreadSplitBlockInverse.lean). [Sample the block matrices for the Bessel model](ModularArithmetic/MatrixTuples/SpreadSplitBesselSamples.lean). [Check the free entries are transitive](ModularArithmetic/MatrixTuples/SpreadSplitBesselPattern.lean). [Prove closure under multiplication and inversion](ModularArithmetic/MatrixTuples/SpreadSplitBesselSubgroup.lean). [Compare tuples entrywise](ModularArithmetic/MatrixTuples/SpreadSingularCellsExt.lean), [fix the middle square](ModularArithmetic/MatrixTuples/SpreadSplitUnipotent.lean) and [recognize the unipotent words](ModularArithmetic/MatrixTuples/SpreadSplitUnipotentCells.lean). [Recover the slot of a strict upper word](ModularArithmetic/MatrixTuples/SpreadSplitUnipotentSlot.lean) and [compute its additive phase](ModularArithmetic/MatrixTuples/SpreadSplitUnipotentPhase.lean). [Invert the unipotent tuple](ModularArithmetic/MatrixTuples/SpreadSplitUnipotentInverse.lean), [select a phase direction](ModularArithmetic/MatrixTuples/SpreadSplitUnipotentDirection.lean) and [test a coset](ModularArithmetic/MatrixTuples/SpreadSplitUnipotentCoset.lean). [Extend an independent column prefix](ModularArithmetic/MatrixTuples/ColumnExtension.lean), [pack the columns](ModularArithmetic/MatrixTuples/ColumnPacking.lean), [count the next choices](ModularArithmetic/MatrixTuples/ColumnChoices.lean) and [compute the number of ordered frames](ModularArithmetic/MatrixTuples/ColumnCounts.lean). [The order of the general linear group](ModularArithmetic/MatrixTuples/ColumnSurvivors.lean) follows by decoding both enumerations. [Factor the order](ModularArithmetic/MatrixTuples/ColumnFactors.lean) into powers of the prime and factors of the form `p^j − 1`. [Extract principal squares](ModularArithmetic/MatrixTuples/SpreadSingularSlice.lean) and [factor a Bessel sample](ModularArithmetic/MatrixTuples/SpreadSplitBesselFactorization.lean) to [count its two parts](ModularArithmetic/MatrixTuples/SpreadSplitBesselCount.lean). [Evaluate the full tuple order](ModularArithmetic/MatrixTuples/ColumnTupleOrder.lean) and [factor out the sample](ModularArithmetic/MatrixTuples/SpreadSplitBesselIndex.lean). [Identify the fixed axes](ModularArithmetic/MatrixTuples/SpreadSplitBesselAxes.lean) and [compute local ranks](ModularArithmetic/MatrixTuples/SpreadSplitBesselLocalRanks.lean). [Restrict to scalar summands](ModularArithmetic/MatrixTuples/SpreadSplitBesselSummands.lean) and [obtain both rank maps from local bases](ModularArithmetic/MatrixTuples/SpreadSplitBesselChartBasis.lean). [Supply the reductions of the paired lists](ModularArithmetic/MatrixTuples/SpreadSplitBesselLists.lean) and [their Gaussian scans](ModularArithmetic/MatrixTuples/SpreadSplitBesselScans.lean). [Count completions](ModularArithmetic/MatrixTuples/ColumnCompletions.lean) and [extend independent columns](ModularArithmetic/MatrixTuples/ColumnBasisExtension.lean) to [recover their coordinates](ModularArithmetic/MatrixTuples/ColumnCoordinates.lean). [Sum tests of a prefix](ModularArithmetic/MatrixTuples/ColumnPrefixWeights.lean) over [the enumerated bases](ModularArithmetic/MatrixTuples/ColumnSelectedSums.lean). [Double count weighted prefixes](ModularArithmetic/MatrixTuples/ColumnIncidence.lean) to [derive the norm from tests on individual bases](ModularArithmetic/MatrixTuples/ColumnIncidenceNorm.lean). [Pass to a fixed prefix by conjugation](ModularArithmetic/MatrixTuples/ColumnFixedSum.lean), [reduce the norm to intertwiner counts](ModularArithmetic/MatrixTuples/ColumnIntertwinerNorm.lean) and [sum over the remaining columns](ModularArithmetic/MatrixTuples/ColumnFixedSuffix.lean). [Split the free columns into blocks](ModularArithmetic/MatrixTuples/ColumnBlockSum.lean) and [reduce cancellation to lift counts and permutations](ModularArithmetic/MatrixTuples/ColumnBlockLifts.lean). [Multiply packed rectangles](ModularArithmetic/MatrixTuples/PackedProduct.lean), [translate by a matrix product](ModularArithmetic/MatrixTuples/PackedTranslations.lean) and [compute the lift average](ModularArithmetic/MatrixTuples/PackedLiftAverage.lean). [Compute the stages from kernel counts](ModularArithmetic/MatrixTuples/PackedLiftStages.lean) and [deduce proper cancellation](ModularArithmetic/MatrixTuples/ColumnKernelTests.lean). [Compute the count transition](ModularArithmetic/MatrixTuples/PackedCosetComparison.lean) and [obtain a block test from coset comparisons](ModularArithmetic/MatrixTuples/ColumnCosetCertificate.lean). [Translate by a solution](ModularArithmetic/MatrixTuples/PackedPivotComparison.lean), [scale by a unit](ModularArithmetic/MatrixTuples/PackedScaleComparison.lean) and [combine both comparisons](ModularArithmetic/MatrixTuples/PackedCandidateLaws.lean). [Read the two upper products from the packed columns](ModularArithmetic/MatrixTuples/PackedUpperLaws.lean). [Build the lower output](ModularArithmetic/MatrixTuples/PackedLower.lean), [read the initial intertwiner count](ModularArithmetic/MatrixTuples/PackedIntertwinerCount.lean) and [verify every coset step](ModularArithmetic/MatrixTuples/PackedMapSteps.lean). [Count a companion commutant](ModularArithmetic/MatrixTuples/PackedChartCount.lean) and [multiply repeated diagonal blocks](ModularArithmetic/MatrixTuples/PackedCopiesProduct.lean). [Count the independent first rows](ModularArithmetic/MatrixTuples/PackedCopiesCount.lean) and [apply the primary norm reduction](ModularArithmetic/MatrixTuples/ColumnCompanionNorm.lean). [Count triangular lifts](ModularArithmetic/MatrixTuples/PackedTriangularCount.lean) using [coordinates from a split basis](ModularArithmetic/MatrixTuples/ColumnCompanionBasis.lean). [Count possible extensions](ModularArithmetic/MatrixTuples/PackedFrameChoices.lean) and [recover a frame from a prefix](ModularArithmetic/MatrixTuples/PackedFramePrefix.lean). [Count the surviving columns](ModularArithmetic/MatrixTuples/ColumnCompanionFrames.lean), [cancel their weighted sum](ModularArithmetic/MatrixTuples/ColumnCompanionCancellation.lean) and [transport support through extensions and quotients](ModularArithmetic/MatrixTuples/PackedSupportExtension.lean). [Derive invertibility from support](ModularArithmetic/MatrixTuples/PackedSupportedUnits.lean) and [compute the exact squared norm](ModularArithmetic/MatrixTuples/ColumnPrimaryNorm.lean). [Show disjointness](ModularArithmetic/MatrixTuples/ColumnPrimarySeparation.lean) and [evaluate at the identity](ModularArithmetic/MatrixTuples/ColumnPrimaryIdentity.lean). [Sum over primary classes](ModularArithmetic/MatrixTuples/ColumnPrimaryClassSum.lean), [evaluate Ramanujan weights](ModularArithmetic/MatrixTuples/ColumnPrimaryRamanujan.lean) and [compute the budget in tuple order](ModularArithmetic/MatrixTuples/ColumnPrimaryTuple.lean). [Choose the primary labels](ModularArithmetic/MatrixTuples/ColumnPrimaryLabels.lean). [Translate a matrix layout and its trace pairing](ModularArithmetic/MatrixTuples/SpreadSplitLayoutStep.lean). [Prescribe the trace residue with one digit](ModularArithmetic/MatrixTuples/SpreadSplitPhaseDigit.lean) and [separate the lowest coordinate of a split block](ModularArithmetic/MatrixTuples/SpreadSplitPhaseCoordinate.lean). [Recover the coordinates of each retained row](ModularArithmetic/MatrixTuples/SpreadSplitPhaseSamples.lean) and [pack the two sets of labels](ModularArithmetic/MatrixTuples/SpreadSplitPhaseLabels.lean). [Locate both factors](ModularArithmetic/MatrixTuples/SpreadSplitPhasePacking.lean) and [permute the entire list by phase coordinates](ModularArithmetic/MatrixTuples/SpreadSplitPhasePermutation.lean). [Test which relative ranks are pure and read their phase](ModularArithmetic/MatrixTuples/SpreadSplitPhaseDifference.lean). [Evaluate exact squarefree Green character degrees](ModularArithmetic/MatrixTuples/ColumnSquarefreeDegree.lean). [Orders modulo powers of two](ModularArithmetic/DyadicGenerator.lean) and [powers of three](ModularArithmetic/TriadicGenerator.lean) follow from [successive residues](ModularArithmetic/PrimePowerOrder.lean). [Evaluate Horner polynomials on block upper-triangular matrices](ModularArithmetic/MatrixTuples/PackedTriangularHorner.lean). [Count block affine fibers and line-hyperplane incidences](ModularArithmetic/MatrixTuples/PackedBlockIncidence.lean). [Compress chart generators and power tests directly at least representatives](ModularArithmetic/MatrixTuples/FrameSectionPowerLift.lean). [Prove ring homomorphism, congruence, addition, and scaling laws for packed Horner evaluation](ModularArithmetic/MatrixTuples/PackedHornerAlgebra.lean).| [Prove variable-size Cayley–Hamilton for packed matrices over any modulus Q ≥ 2](ModularArithmetic/MatrixTuples/PackedCayleyHamilton.lean). |
| [`Perron/`](Perron/) | 12 | [Perron inversion](Perron/OneSidedPerronInversion.lean), [prime-power averages](Perron/OneSidedPrimeAverage.lean), [signed integrals](Perron/OneSidedSignedAverage.lean) and [unsmoothing](Perron/OneSidedUnsmoothing.lean). The [cutoff parameters](Perron/OneSidedReportScale.lean) and their [executable terms](Perron/OneSidedReportScaleTerms.lean) determine the [precision for the right edge](Perron/OneSidedRightEdgeBudget.lean). The [Euler line estimates](Perron/OneSidedEulerPoleSums.lean) bound the weighted sum over poles. The [horizontal comparison](Perron/DirichletHorizontalComparison.lean) controls the error in logarithmic derivatives. The [selected contour estimate](Perron/OneSidedSelectedAverage.lean) applies to both cases. The [pole calculation](Perron/OneSidedPrincipalPole.lean) supplies the main term in the [principal average](Perron/OneSidedPrincipalAverageBudget.lean). |
| `Zeta/` | 33 | Finite zeta contracts, dyadic band sums, theta sums, precision bounds, [dilation-averaged prime converse & higher prime-power tails](Zeta/DilationAveragedPrimeConverse.lean), [Gaussian cluster selection & prime-excess witnesses](Zeta/GaussianClusterPrimeExcess.lean), [dyadic shell tails & constructive cluster schedule](Zeta/GaussianTailAndScheduleBudget.lean) and [disk estimates](Zeta/NonprincipalApproximantDiskBounds.lean). See also [regularized zeta sums](Zeta/RegularizedZetaPartialLimit.lean), [right-strip bounds](Zeta/DirichletRightStripMargin.lean) and [Euler-line bounds for all characters](Zeta/OneSidedEulerLine.lean). The [finite Euler product bound](Zeta/EulerFactorBounds.lean) also holds on the imaginary axis. The [product margin](Zeta/RegularizedProductMargin.lean) gives a lower bound for each factor after a change of level. The [principal grid](Zeta/PrincipalRightBoxGrid.lean) and the [nonprincipal grid](Zeta/DirichletRightBoxGrid.lean) use the same mesh. For principal characters, see the [regularized factors](Zeta/PrincipalRegularizedFactors.lean), [Taylor approximation](Zeta/PrincipalTaylorApproximation.lean) and [derivative comparison](Zeta/PrincipalTaylorComparison.lean). For nonprincipal characters, see the [Taylor bounds](Zeta/DirichletTaylorBounds.lean) and [logarithmic derivative estimates](Zeta/DirichletTaylorComparison.lean). |
| `GoldbachEuler/` | 4 | Goldbach–Euler perfect-power reciprocal sum identities. |
| `PerfectNumbers/` | 3 | Euclid–Euler characterization of even perfect numbers (`EvenPerfectConverse`). |

## Sums supported on units

Use [`sum_labels`](ModularArithmetic/ReducedResidueSum.lean) to replace
a sum over `0 ≤ a < Q` by a sum over the `φ(Q)` reduced residue labels.
It suffices to prove that the summand vanishes when `gcd(a,Q) ≠ 1`.

The [unit and residue indicators](ModularArithmetic/ResidueMasks.lean)
can use different moduli. If `D = cq` and `q ≥ 2`, at most `c` units
modulo `D` reduce to one modulo `q`.
[`ClassOneCount.count`](ModularArithmetic/ClassOneCount.lean) gives
equality when every representative is a unit. This holds whenever
`D` divides a power of `q`.

If every representative of one modulo a positive `q` is coprime to
`D`, [lift all units](ModularArithmetic/UnitRowsCoprime.lean) by
first multiplying each by its inverse modulo `q`.

For `q ≥ 3` and a list of residues in class `−1`,
[`opposite_labels`](ModularArithmetic/OppositeResidueLists.lean)
shows that one of two opposite residues misses class one and the
other is absent from the list. Repetitions in the list are allowed.

[Marking a unit](ModularArithmetic/ClassOneMarks.lean) means its table
entry is nonzero. The marked and unmarked counts add to the number of
units in class one, even for entries larger than one. To compare marked
counts it suffices to preserve the marks within that class.

## Simultaneous congruences at small moduli

The [power](ModularArithmetic/FactorialPowerSelector.lean) `r^(C!)` is congruent to `1` modulo every
`s ≤ C` with `s ≥ 1` and `gcd(r,s) = 1`. For `C ≥ 2` the same
power is divisible by `r²`.

## Quadratic parameters on a progression

For `d mod M = r`, `M = 4u` and `r+1 = 4v`,
[compute `c = u⌊d/M⌋+v`](ModularArithmetic/QuadraticParameter.lean)
with `d+1 = 4c` and `1 ≤ c ≤ d`.

## Odd powers and opposite residue classes

For a unit `p` modulo `q ≥ 1`, [test the order of `−p`](ModularArithmetic/OppositeOrder.lean)
to detect odd powers congruent to `−1`. For example, when `2^(2j+k) ∣ q`
and `p` avoids both classes `±1` modulo `2^j`, that order is
[divisible by `2^k`](ModularArithmetic/DyadicOrder.lean).
A separate [involution test](ModularArithmetic/OppositePowerExclusion.lean)
excludes `−1` for every power of `p ≡ 7 mod 16` if `16 ∣ q`.

For odd `p` let `U` be the [largest power of two](ModularArithmetic/DyadicOddPower.lean)
dividing `p+1`. Each [odd power](ModularArithmetic/OddPowerPeriod.lean)
is congruent to `p` modulo `2U`. On odd labels multiplication by `p`
[preserves the half](ModularArithmetic/HalfPeriodOrbit.lean) of the
period and multiplication by `−p` [exchanges the halves](ModularArithmetic/HalfPeriodBit.lean).
The [dyadic mark table](ModularArithmetic/DyadicMarkedPowers.lean)
uses this exchange at all odd powers. When such a power is `−1`
modulo `q ∣ D`, the [class-one count](ModularArithmetic/ClassOneBitSplit.lean)
splits into [two equal parts](ModularArithmetic/DyadicClassOneSplit.lean)
for units modulo `D`, assuming `2U ∣ D` and `gcd(p,D) = 1`.

[Exclude repeated hits of a small odd residue](ModularArithmetic/DyadicPowerSeparation.lean).
Apply `power_separation` to ordered exponents below `2^s`. This
works for any base if the odd residue r satisfies `2 ≤ r` and
`r + 1 < 2^s`.

[Lift a residue from modulus M to pM](ModularArithmetic/LiftedResidue.lean)
by taking the quotient of `tv` by `M` and adding `vj` modulo `p`.

[Coprimality of lifts](ModularArithmetic/LiftedGcd.lean) depends on whether `p ∣ q`
or `p` is a prime coprime to `q`. Scaling both arguments by `r`
then multiplies their gcd by `r`.

[The order of a unit modulo `q`](ModularArithmetic/ResiduePeriod.lean) is a period
of its action on all multiples of `d` modulo `dq`.

[Iterate the scaling law](ModularArithmetic/ExpandingResidueOrbit.lean) around a unit orbit.
A rational value that scales by a natural factor of at least two at
each step must vanish.

[A rational sum over `t+jM` modulo `N`](ModularArithmetic/ResidueSum.lean) reduces to
the first code when that code is in normal form, the sum is nonempty
and all later terms vanish.

[Test lifted residues by their gcd](ModularArithmetic/ResidueLayer.lean)
before reducing modulo `N`. This applies a vanishing bound on
`[0,N)` directly to the later terms of a progression.

[Distribution over lifts](ModularArithmetic/ResidueDistribution.lean) reduces to a scaling law
when every term of positive index vanishes.

[Take a prime factor of the gcd](ModularArithmetic/ResidueDescent.lean).
Either every lift has smaller gcd or the first term obeys a scaling
law on a unit orbit.

[Induct on the gcd cutoff](ModularArithmetic/ResidueGcdInduction.lean) to propagate zero values
from units to all residues for a well-formed rational distribution
of positive exponent at positive modulus.

[Reflect unit residues and invert a row](ModularArithmetic/UnitReflection.lean) to locate the
indices where a product is `1` or `N−1` modulo `N`.

[Exchange the two weights in a residue correlation](ModularArithmetic/RationalResidueCorrelation.lean).
The entry at `i,j` depends only on `ij mod N`, so vanishing
of all row tests implies vanishing of the weighted correlation.

[Translate the weights by a unit](ModularArithmetic/RationalResidueTranslation.lean) in a vanishing
correlation sum at `N ≥ 2`. The original row tests suffice.

[Reindex a natural sum](ModularArithmetic/NaturalAffinePermutation.lean) by `i ↦ (b + vi) mod m`
when `gcd(v,m) = 1`. This includes `m = 1`.

[Split a product into residue and carry](ModularArithmetic/ResidueCarry.lean).
Multiplication by `c ≡ 1 mod N` fixes the lower digit and
acts on the upper digit modulo `m` by an affine map.

[Locate the multiple of p in each block](ModularArithmetic/DeletedDigit.lean) of a residue
progression with step `N` coprime to `p`.

[Reflect the right factor in a product of units](ModularArithmetic/UnitProductReflection.lean)
and obtain the reflected residue of the product modulo `N`.

[Reindex a signed sum by multiplication by a unit](ModularArithmetic/SignedUnitPermutation.lean)
for any positive length.

[Translate both factors of a signed dot product](ModularArithmetic/SignedUnitTranslation.lean)
by one unit. Translating by any multiplier preserves support on units.

[Exchange the two signed weights](ModularArithmetic/SignedUnitMoments.lean) in a double sum
with kernel `f(ij mod N)`. The weights have unrestricted support.

[Detect a coefficient at a unit index](ModularArithmetic/SignedUnitOrthogonality.lean) through
a dot product with a vector supported on units.

[Test a linear relation known only on units](ModularArithmetic/SignedUnitLinear.lean)
against a vector vanishing outside those residues.

[Compute the scalar for a unit translate](ModularArithmetic/SignedUnitEigenvector.lean) against
a multiplicative array using the inverse residue.

[Transfer nondivisibility to the original dot product](ModularArithmetic/SignedUnitMomentDivisibility.lean)
for a multiplicative test array.

[Move a unit translation across a signed moment](ModularArithmetic/SignedUnitMomentShift.lean)
by multiplying the shift by the inverse unit.

[Compose multiplicative translations](ModularArithmetic/SignedTranslationComposition.lean) and evaluate
a nonunit translate of a supported array.

[Transport vanishing of all unit moments](ModularArithmetic/SignedMomentVanishing.lean) to pairings
against arbitrary translates of a supported array.

[Descend along multiplication by a residue](ModularArithmetic/SignedResidueDescent.lean)
using the common factor `p^e` in the recurrence.

[Lift a unit to every prime power extension](ModularArithmetic/UnitPrimePowerLift.lean) by adding
the original modulus at most once.

[Reduce a product before exponentiation](ModularArithmetic/PowerReductionProduct.lean) and retain a
signed congruence modulo a factor of the reduction modulus.

[Move a unit shift to the other factor](ModularArithmetic/SignedUnitPullback.lean) and evaluate
the inverse shift using any lift to a multiple of the modulus.

[Transfer divisibility through a residue permutation](ModularArithmetic/SignedPermutationCongruence.lean)
with an arbitrary natural scale factor.

[Bound a lifted unit by twice the original modulus](ModularArithmetic/PrimeLiftBounds.lean)
and reduce it while preserving its residue.

[Filter multiples of `p`](ModularArithmetic/UnitPowerFilter.lean) to select the units above
a unit residue modulo `N` when adjoining a positive power of `p`.

[Restrict a signed array to units](ModularArithmetic/SignedUnitRestriction.lean) while preserving its
two parity test values for `N ≥ 2`.

[Transfer divisibility between signed sums](ModularArithmetic/SignedSumReduction.lean) that agree
term by term modulo a positive integer.

[Evaluate powers at the negative unit](ModularArithmetic/NegativeUnitPower.lean) and cancel the
resulting sign in a signed congruence.

[Remove a unit factor from a signed congruence](ModularArithmetic/SignedUnitScale.lean) for
any positive modulus, including one.

[Compare values above the same base residue](ModularArithmetic/TwistedResidueClasses.lean) and
choose one unit in each such class at a prime power level.

[Construct a base array from compatible values](ModularArithmetic/SignedPowerDescent.lean) by
inverting the power of a representative on each class.

[Read the carry between consecutive multiples](ModularArithmetic/ResidueCarryStep.lean) from
the previous remainder, including exact multiples.

[Read the no-carry indicator](ModularArithmetic/ResidueLowBit.lean) at steps starting or ending
at a multiple of the modulus.

[Sum signed linear relations over units](ModularArithmetic/SignedUnitDot.lean) with arbitrary
common weights.

[Compute the power sum at exponent `q−1`](ModularArithmetic/FermatPowerSum.lean) modulo
a prime `q`.

[Multiply a complete power sum by a unit power](ModularArithmetic/PowerSumPermutation.lean)
using a permutation of the residue interval.

[Show vanishing of the power sum](ModularArithmetic/PrimePowerSums.lean) when the exponent
is not divisible by the order of the prime-field unit group.

[Compute the binomial moment modulo a prime](ModularArithmetic/BinomialMomentResidues.lean) when
only the exponent `q−1` can contribute.

[Recognize vanishing of a prime-field Jacobi residue](ModularArithmetic/JacobiMomentTest.lean)
by comparing the sum of exponents to `q−1`.

[Identify the Jacobi vanishing indicator with the no-carry bit](ModularArithmetic/JacobiCarry.lean)
for a unit and an index nonzero modulo the level.

[Read the affine Jacobi kernel](ModularArithmetic/JacobiKernel.lean) and identify its
constant rows and power columns.

[Factor a Jacobi kernel column](ModularArithmetic/JacobiFactor.lean) by multiplying the row
index by the unit `s/(s−1)`.

[Attach arbitrary natural weights](ModularArithmetic/JacobiWeightedKernel.lean) to kernel entries,
pure powers and factored products.

[Sum the weighted Jacobi kernel by rows](ModularArithmetic/JacobiRows.lean) using
the permutation of residues in each row after the first two.

[Sum by columns](ModularArithmetic/JacobiColumns.lean) using two power sums and the
weighted product on the remaining columns.

[Compare both totals](ModularArithmetic/JacobiProduct.lean) and count the products and powers
at each nonzero residue.

[Lift residue powers to higher precision](ModularArithmetic/TeichmullerExponent.lean) while keeping
the original power modulo the prime.

[Reindex a complete residue sum by a unit](ModularArithmetic/ResidueSumPermutation.lean) while
comparing its entries modulo an independent positive modulus.

[Show a fixed residue is zero modulo a prime power](ModularArithmetic/PrimePowerFixedPoint.lean)
when the multiplier differs from one modulo the prime.

[Exclude multiples of the prime-field group order](ModularArithmetic/JacobiLevel.lean)
using the level and the two endpoints of a carry step.

[Lift complete power sum vanishing to prime powers](ModularArithmetic/LiftedPowerSums.lean)
while keeping the summation interval of length `q`.

[Evaluate the power counts in the Jacobi product](ModularArithmetic/JacobiPowerWeights.lean)
using lifted powers as weights.

[Separate the lifted Jacobi product](ModularArithmetic/JacobiProductLift.lean) into a binomial
moment and a companion sum at the same precision.

[Reduce the lifted moment to the prime field](ModularArithmetic/JacobiMomentLift.lean) with
the correct exponent at zero as well as at units.

[Prove the Jacobi product congruence](ModularArithmetic/JacobiProductCongruence.lean) at positive precision
and specialize the exponent conditions to the level.

[Compute the exact valuation of a lifted Jacobi value](ModularArithmetic/JacobiValuation.lean)
from the no-carry indicator at every precision `k ≥ 2`.

[Compare scalar cocycle steps](ModularArithmetic/ScalarCocycle.lean) to prove the conjugation
formula and Sah’s identity modulo any positive integer.

[Transport scalar cocycle values by a residue ratio](ModularArithmetic/CocycleTransport.lean)
when the denominator is a unit, including modulus one.

[Deduce twisted compatibility on residue fibres](ModularArithmetic/CocycleFibres.lean) from
conjugation equations indexed by pairs of units.

[Detect the trivial kernel modulo a prime power](ModularArithmetic/PrimePowerKernel.lean) by
distinguishing one multiple of the preceding power from zero.

[Compute residues of finite geometric sums](ModularArithmetic/GeometricResidues.lean).
Use `series_same` to change the base. For a positive base x and
prime p, `vanishing` applies if `x^q ≡ 1` modulo p² and `x ≢ 1`
modulo p.

[Compare sums and recover their lengths modulo D](ModularArithmetic/GeometricSeriesBounds.lean).
For two or more terms apply `series_strict` to ordered bases. When
the base is one modulo D and the length is below D,
`series_residue` gives the length as remainder.

[Rule out a common prime base](ModularArithmetic/GeometricPowerSeparation.lean).
Apply `pair_separation` to the two ordered values with the same
small odd residue. For prime ℓ, use `avoidsPowers_at` on the
resulting disjunction to exclude divisibility by any ℓ-power on
one side.

[Select a suitable base from two candidates](ModularArithmetic/GeometricBaseChoice.lean).
Use `choose_base` for two ordered candidates congruent to one
modulo the prescribed power of two. For prime ℓ the chosen base
differs from ℓ and its sum divides no power of ℓ.

[Detect a fixed point before a prime period](ModularArithmetic/PrimePeriodCollision.lean).
Use `fixed_of_collision` when two weighted powers coincide before
the prime period r. The common weight need not be invertible
modulo M.

[Test fixed residues of multiplication by q](ModularArithmetic/GeometricFixedPoint.lean).
For `q ≥ 2` use `fixed_divisor` to pass from a fixed residue
modulo `q^r − 1` to divisibility by the full geometric sum.

[Separate the first r powers after scaling](ModularArithmetic/GeometricOrbitSeparation.lean).
Apply `separate_powers` for prime r and ℓ, a suitable base `q ≥ 2`
and ordered indices below r. It works for every exponent u of the
common multiplier `ℓ^u`.

[Check the bounds for the prime rank](ModularArithmetic/PrimeRankWindow.lean).
Use `rank_window` to bound the rank and the larger candidate
raised to that rank. Apply `prime_rank_base` when both candidates
are one modulo the prescribed power of two.

[Keep a small remainder modulo a power divisor](ModularArithmetic/PowerModulusReduction.lean).
Use `residue` to descend from modulus `B^k` to `c^e`.
Check `c^a ∣ B`, `e ≤ ak` and that the remainder is below `c^e`.

[Read period and nontriviality conditions from a geometric sum](ModularArithmetic/AuxiliaryGeometricFactor.lean)
without assuming that the divisor or the length is prime.

[Choose a prime congruent to one modulo a given prime power](ModularArithmetic/AuxiliaryPrimePower.lean)
that does not divide a given positive integer.

[Translate the target of a power count by a unit power](ModularArithmetic/JacobiPowerHits.lean)
for every nonnegative exponent.

[Cancel the two exceptional power counts in the Jacobi product](ModularArithmetic/JacobiProductDifference.lean)
by taking successive differences along commuting translations.

[Choose two distinct primes in the same progression](ModularArithmetic/AuxiliaryPrimePair.lean)
with neither dividing a prescribed positive integer.

[Use a linear congruence to select a bounded pair table](ModularArithmetic/ModularPairSelection.lean)
and recover the value at a specified residue.

[Propagate a zero label to multiples by addition](ModularArithmetic/AdditiveKernel.lean)
and detect triviality modulo a prime power.

[Detect divisibility of a signed difference](ModularArithmetic/SignedLabelKernel.lean) by comparing
the labels of its two natural parts.

[Send a chosen index to the last position](ModularArithmetic/CyclicLastIndex.lean)
using `toLast` modulo n. Theorems `toLast_self`
and `toLast_unique` identify the unique
index below n that reaches n−1.

[Relate the ranks of a and P − a](ModularArithmetic/ReducedResidueRank.lean)
by `rank_reflection`. For a unit a
below P with P ≥ 2 the two ranks
sum to φ(P) − 1.

[Read the reduced residues in reverse order](ModularArithmetic/ReducedResidueReflection.lean)
with `label_reflection`. Moving from
i to φ(P) − 1 − i changes the label
a to P − a.

[Cancel a common offset in periodic labels](ModularArithmetic/PeriodicTranslation.lean) by translation
without defining inverses on the label codes.

[Detect a multiple of a prime power from two equal folds](ModularArithmetic/SignedLabelSums.lean)
using a periodic label that distinguishes a multiple of the preceding power from zero.

[Read a signed congruence through a periodic label](ModularArithmetic/PeriodicSignedLabels.lean)
while applying the label map only to natural arguments.

[Use one product of representative labels](ModularArithmetic/SignedLabelProduct.lean) to certify
divisibility of a signed sum under the prime-power detection hypotheses.

[Represent a signed coefficient selected by a bit](ModularArithmetic/SelectedResidueLabels.lean)
with the identity label for omitted terms.

[Read a periodic label at an unrestricted argument](ModularArithmetic/PeriodicPairWitness.lean)
using a bounded pair table with one extra row.

[Lift the powers of a unit to periodic Teichmüller weights](ModularArithmetic/TeichmullerWeights.lean)
at precision `q^k` for a divisor of `q−1`.

[Evaluate the lifted weight at every residue](ModularArithmetic/TeichmullerWeightIndex.lean) with a primitive
index on the units and a mask for multiples of the prime.

[Evaluate a matrix weight at a lifted root](ModularArithmetic/TeichmullerMatrixWeight.lean) by applying the
masked power of the action to an approximate eigenvector.

[Read a matrix character sum and a natural power sum](ModularArithmetic/TeichmullerPowerSum.lean)
from a common argument list.

[Evaluate the whole character sum on a common block](ModularArithmetic/TeichmullerMatrixSum.lean)
by the corresponding natural power sum at the chosen precision.

[Construct a test block at every positive precision](ModularArithmetic/TeichmullerOrbit.lean)
from a periodic action and a left eigenvector nonzero modulo the prime.

[Identify the Jacobi and companion power sums](ModularArithmetic/JacobiMatrixArguments.lean) with
the companion argument list beginning at index two.

[Evaluate the Jacobi product modulo a prime power](ModularArithmetic/JacobiMatrixProduct.lean)
on a lifted eigenvector when neither step endpoint vanishes at the level.

[Prove the exact Jacobi product in a represented field](ModularArithmetic/JacobiFieldProduct.lean)
by choosing the precision from `JC−qI` before forming the test block.

[Compute the Jacobi residue and its vanishing indicator](ModularArithmetic/JacobiTranslatedResidue.lean)
at a translated place, keeping positive powers at zero.

[Read the Jacobi and companion scalars on a split row](ModularArithmetic/JacobiMatrixResidues.lean)
using the translated eigenvalue of the cyclic action.

[Use the split row at one for the Jacobi product identity](ModularArithmetic/JacobiSplitRows.lean)
when that row is nonzero modulo the prime.

[Test one split place using its translated Jacobi bit](ModularArithmetic/JacobiImageRows.lean)
to detect which rows must vanish on the target.

[Combine the row tests into a Jacobi image criterion](ModularArithmetic/JacobiImageCriterion.lean)
using a left inverse modulo the prime and the companion identity.

[Characterize integer solvability for a split Jacobi matrix](ModularArithmetic/JacobiSplitSolution.lean)
with the explicit solution `CB/q` under the field, period and
split row hypotheses.

[Separate the first M powers of a primitive step](ModularArithmetic/PrimitiveRowSelector.lean) using a
polynomial with natural coefficients.

[Separate a split place from all earlier unit places](ModularArithmetic/JacobiRowSeparation.lean)
by two integer multiplication matrices adding to the identity.

[Build a dual column from a selector complement](ModularArithmetic/PrimitiveDualColumn.lean)
for eigenrows normalized on a common column.

[Check idempotence of a place selector](ModularArithmetic/JacobiSelectorProjection.lean) using the split
rows and a left inverse modulo the prime.

[Select a prefix of reduced residues](ModularArithmetic/UnitRowSelection.lean) while preserving
the equality test on positions.

[Build dual columns for any prefix of the unit rows](ModularArithmetic/JacobiDualTable.lean)
from a common normalizing column and the place selectors.

[Construct an exact left inverse for normalized split rows](ModularArithmetic/JacobiRowInverse.lean)
using only the first `m` unit rows when `m ≤ φ(M)`.

[Transfer the split rows and their normalization](ModularArithmetic/JacobiSplitTransport.lean).
Use `transport_rows` with T J = J C
and J v = X. The product H J
is normalized on v.

[Prove a square transport matrix nonsingular](ModularArithmetic/JacobiTransportInverse.lean).
Apply `transport_nonzero` when
the target operator is integral
and its dimension is at most φ(M).

[Apply the field test for a power basis](ModularArithmetic/JacobiKrylovField.lean).
Use `field_of_split_rows` with the
last column relation and normalized
split rows to obtain nonsingularity
as part of the proof.

[Check matrix congruence on unit labels](ModularArithmetic/JacobiRowDetection.lean).
Use `unitAgreement_at` at a specified
unit and `detect_rows` to pass from
the unit rows to the matrices.

[Recover the final power relation from unit rows](ModularArithmetic/JacobiFinalRelation.lean).
Use `exact_relation` when the prime
exceeds `relationHeight` and the
table passes `relationRows`.

[Evaluate Krylov columns using split rows](ModularArithmetic/JacobiKrylovReading.lean).
Use `read_krylov` at a unit label
and `wrap_agreement` to compare
the final power on all unit rows.

[Determine the order of a split matrix](ModularArithmetic/JacobiSplitOrder.lean).
Use `split_order_dvd` for a return
of the normalizing column and
`split_order` when the matrix
period is known.

[Represent a signed coefficient by a natural number](ModularArithmetic/SignedLabelRepresentative.lean)
modulo any positive period.

[Prove divisibility of a geometric sum](ModularArithmetic/RootPowerSum.lean) from equal powers
of distinct residues modulo a prime.

If x ≢ 1 modulo p and x^ℓ ≡ 1 modulo pᵏ, the
[ℓ-term geometric sum vanishes modulo pᵏ](ModularArithmetic/LiftedRootPowerSum.lean).
A Teichmüller lift supplies the period from a root modulo p.

For m = 2dt + 1, [lift a square root of −d](ModularArithmetic/QuadraticNewton.lean)
from m to m². At a prime p of this form,
[iterate the correction](ModularArithmetic/QuadraticLift.lean) to reach pᵏ.
If d + 1 = 4c, the [conjugate formulas](ModularArithmetic/QuadraticConjugates.lean)
give a root of X² − X + c modulo the same power.

[Project a root of unity to coprime factors of its period](ModularArithmetic/CoprimePowerProjections.lean)
and transfer the test for a smaller exponent giving one.

[Transfer an exact period to coprime projections](ModularArithmetic/PrimitivePowerPeriod.lean)
and exclude every smaller positive exponent.

[Compute the order of a power of a primitive root](ModularArithmetic/PrimitiveSeedPeriod.lean)
using a stride followed by an exponent coprime to the new order.

[Construct the split table and prove its normalization](ModularArithmetic/JacobiSplitTable.lean)
using roots of exact period M at the unit indices.

[Solve the Jacobi equation from a split generator](ModularArithmetic/JacobiGeneratorSolution.lean)
and check integrality on its computed table of rows.

## Restricting rows to even powers

[Search for `j < e`](ModularArithmetic/EvenPowerSupport.lean) such that
`τ p^(2j) ≡ 1 mod q`. If `e` is odd and `q ∣ p^e+1`, the resulting bit
is [unchanged by negative odd powers](ModularArithmetic/EvenPowerSupportAction.lean).
[Keep the row code](ModularArithmetic/EvenPowerSupportTable.lean) where
the bit is one. At positive length this preserves every entry on class
one. For `e = i+1` and `p^i < L`, the
[weighted count](ModularArithmetic/EvenPowerSupportCount.lean) uses
only this class when `L ≤ p`.

[Invariance under a unit](ModularArithmetic/UnitActionInvariance.lean)
extends to all its powers. In particular, invariance under `p²` gives
one [opposite table](ModularArithmetic/OddUnitExchange.lean) for every
negative odd power. This [exchange survives restriction](ModularArithmetic/EvenPowerSupportExchange.lean)
to the support and a dyadic half. The two resulting tables have
[disjoint nonzero entries](ModularArithmetic/EvenPowerSupportCodes.lean).
Invariance of the original table under `−p` also identifies a nonzero
opposite entry with [the original code at the same label](ModularArithmetic/EvenPowerSupportChoice.lean).

For `D ≥ 1` and `gcd(p,D) = 1`,
[`opposite_sum`](ModularArithmetic/OppositeCodeSum.lean) preserves the
sum of any function of the entries under pullback by `−p`. If `q ≥ 1`
divides `D` and `p^e ≡ −1 mod q` for odd `e`, then
[`opposite_at`](ModularArithmetic/EvenPowerSupportOpposite.lean)
allows restriction to the even-power support of length `e` before or
after this pullback. The row data may vary along the orbit.

## Choosing a site on a unit orbit

For `D ≥ 1` and a unit `a` modulo `D`, search the powers `a^j` with
`0 ≤ j ≤ φ(D)`. At the site `t` reached from the starting label,
use [the score](ModularArithmetic/UnitOrbitScore.lean) `t + φ(D) f(t,x)`.
Reducing the minimum modulo `φ(D)` recovers the selected site. Moving
the starting label by `a` [preserves this choice](ModularArithmetic/UnitOrbitShift.lean).
If any site in the search has priority zero,
[`least_zero`](ModularArithmetic/UnitOrbitMinimum.lean) selects the
smallest such site index.

The [first period](ModularArithmetic/UnitOrbitPeriod.lean) has
`ord_D(a)` distinct sites. At any exponent the [representative](ModularArithmetic/UnitOrbitAddresses.lean)
is unchanged, so data read there give an invariant table.
[`least_on_orbit`](ModularArithmetic/UnitOrbitChoice.lean) accepts
a witness at any exponent. Selecting again gives the same site.

## Coordinates on unit cycles

For `D ≥ 1` and a unit `a`, [enumerate the representatives](ModularArithmetic/UnitOrbitEnumeration.lean)
for any cost term and parameter. A cycle number and an offset below
`ord_D(a)` determine a unique site and conversely. The [cycle count](ModularArithmetic/UnitOrbitCount.lean)
is `φ(D)/ord_D(a)` for every such cost.

For `p` coprime to `D` with `d = ord_D(−p)` even, the
[paired dimension](ModularArithmetic/OppositeOrderPairs.lean) is
`d` times the number of `p²` cycles, hence `2φ(D)`.

[Reach both signs of a unit label](ModularArithmetic/UnitOrbitSigns.lean)
for any representative cost. With `D ≥ 1` and `gcd(p,D) = 1`, take
the even step for the label itself. For the odd step, find its
predecessor under multiplication by `p` and advance once from there.
Coverage works for either parity of `ord_D(−p)`. If the order is
even, both exponents are strictly below it.

For q ≥ 1, p ≤ q and Y ≤ N W, [`cutoff_excess`](Primes/Elementary/FactorialCutoff.lean) bounds N times the positive part of ⌊F/q⌋ Y − F W by (N−p)₊ Y ⌊F/q⌋.

## Ramanujan sums at prime powers

The [Möbius convolution](ArithmeticFunctions/Ramanujan/Convolution.lean)
is multiplicative on coprime positive arguments. Its
[prime-power formula](ArithmeticFunctions/Ramanujan/PrimePowerValue.lean)
uses two divisibility tests. See the [arithmetic guide](ArithmeticFunctions/README.md)
for the list of factors and the two signed sums.

## Ramanujan sums against powers of a root

The [primitive power identity](ArithmeticFunctions/Ramanujan/PrimitivePower.lean)
evaluates the positive and negative parts of the shifted Ramanujan sum
against `W^i` when the powers of `W` are separated. There is no division
by the period.

## Testing a column relation

[PowerRelation](ArithmeticFunctions/Ramanujan/PowerRelation.lean)
transfers a given Ramanujan column congruence to a relation among
separated powers over a prime power coprime to the period.

## Reading a reconstructed column

[GaussianReconstruction](ArithmeticFunctions/Ramanujan/GaussianReconstruction.lean)
reduces a signed Ramanujan reconstruction to a congruence one row at a
time, using natural representatives of the integral coefficients.

## Shifted Ramanujan traces

[Read one row or column](ArithmeticFunctions/Ramanujan/ReductionReadout.lean)
against the companion reduction. The signed reconstruction accepts a
separate shifted trace identity.

The [shifted trace identity](ArithmeticFunctions/Ramanujan/ReductionTrace.lean)
supplies that equality for every positive conductor. The resulting
[column reconstruction](ArithmeticFunctions/Ramanujan/ReductionPower.lean)
evaluates the reduction of `X^j` at a separated root of period `D`
as `W^j` for `j < D` modulo a power of a prime not dividing `D`.

## Bounds on the totient

[PhiRange](ArithmeticFunctions/Totient/PhiRange.lean) gives `2φ(D) ≤ D`
for even `D ≥ 2` and `φ(D) ≥ 2` for every `D ≥ 3`.

[Use a missing dyadic divisor](ModularArithmetic/DyadicConductor.lean)
to bound the conductor. If `2^j ∣ D`, `2^j ∤ p + 1` and `p` is a unit
modulo `D`, then `4 ∣ D`. For `D ≥ 1` this gives `2 ≤ φ(D)` and
`2φ(D) ≤ D` together.

[Normalize the frame modulo `p^d`](ModularArithmetic/PrimePowerFrame.lean)
for `d ≥ 1` and recover the original frame scalar by reduction modulo `p`.

## Width from exponential scales

[ExponentialWidth](ArithmeticFunctions/Factorization/ExponentialWidth.lean)
derives `1 ≤ I ≤ p^c` from the scale equations, `I ≤ D` and `p,c ≥ 2`.

## Units in the exponential scales

[ExponentialScaleUnits](ArithmeticFunctions/Factorization/ExponentialScaleUnits.lean)
proves that the inert and ramified denominators are units at an odd prime.

## Dividing residue vectors by four

[Quarter a residue vector](ModularArithmetic/VectorHalving.lean)
for any positive odd modulus. Doubling twice recovers the reduced
input at the specified width.

## Splitting a signed prime height

[Rearrange the two signed height bounds](HarmonicSums/PrimeReciprocals/SignedPrimeSplitBudget.lean) so the first row determines what remains for the second.

[Allocate the first budget at one index](HarmonicSums/PrimeReciprocals/SignedPrimeSingleAllocation.lean) and keep the exact rounding error.

[Test for a feasible split](HarmonicSums/PrimeReciprocals/SignedPrimeOptimalSplit.lean) by computing the gcd of the weights and checking a single inequality.

## Computing signed prime totals

[Compute the valuation of a prime power](HarmonicSums/PrimeReciprocals/SignedPrimePowerEntry.lean) at every prime after taking a further power.

[Compute a signed total from two natural sums](HarmonicSums/PrimeReciprocals/SignedPrimeLinearTotal.lean) using only the entries at primes.

The theorem [`factorial_pair_range`](HarmonicSums/PrimeReciprocals/HarmonicFactorialRange.lean) bounds a sum of two harmonic factorial prices uniformly over the mesh and horizon.

## Transferring signed prime heights

[Use the size of a rational multiplier](HarmonicSums/PrimeReciprocals/SignedPrimeMultiplierTransfer.lean)
to cover the change of signed height on a fixed harmonic mesh.

[Choose one mesh for two rational multipliers](HarmonicSums/PrimeReciprocals/SignedPrimeMultiplierBudget.lean)
using the binary length of their combined size.

[Add a fixed norm to signed local fees](HarmonicSums/PrimeReciprocals/SignedPrimeNormRow.lean)
with a single allowance for the harmonic mesh.

[Store the aggregate fee at entry zero](HarmonicSums/PrimeReciprocals/SignedPrimeNormColumn.lean)
when only the sum over a positive number of entries matters.

[Sum a constant family of signed heights](HarmonicSums/PrimeReciprocals/SignedPrimeConstantSums.lean)
to obtain its exact real cost and zero finite fees.

[State an indexed family of tests as one formula](HarmonicSums/PrimeReciprocals/SignedPrimeAllIndices.lean).
At a generator the formula can be checked on all term codes satisfying the two projection conditions.

[Round the combined dyadic allowance once per prime](HarmonicSums/PrimeReciprocals/SignedPrimePooledFees.lean).
The weighted bound for the resulting row is uniform in the prime cutoff and logarithm mesh.

[Repeat a signed row with a pooled error](HarmonicSums/PrimeReciprocals/SignedPrimePooledThreshold.lean).
For a positive repetition count, one local inequality before rounding suffices for the square and volume charges.

[Carry one prime row bound to every index](HarmonicSums/PrimeReciprocals/SignedPrimeUniformIndex.lean).
A uniform column of unit weight preserves the signed sum under the index substitution.

[Pay for a common row at every index](HarmonicSums/PrimeReciprocals/SignedPrimeUniformBudget.lean).
One total cost estimate suffices for the extra row when each indexed comparison has the required reserve.

[Prove the universal test in the indexed context](HarmonicSums/PrimeReciprocals/SignedPrimeIndexIntroduction.lean).
One derivation suffices for all codes satisfying the two projection conditions.

[Bound the charge for fixed local errors](HarmonicSums/PrimeReciprocals/SignedPrimeLocalErrors.lean).
The order bound and the coefficient bound give a common weighted estimate before a prime is chosen.

[Round a signed target down](HarmonicSums/PrimeReciprocals/SignedPrimeConstantPrices.lean).
The constant price has zero finite charges even for a negative target.

[Repeat an index-independent formula](HarmonicSums/PrimeReciprocals/SignedPrimeConstantIndex.lean).
When the count is positive, the universal test and the original
formula imply one another.

[Improve the harmonic bound per doubling](HarmonicSums/Elementary/HarmonicDyadicSharp.lean)
and [include the endpoint term](HarmonicSums/Elementary/HarmonicDyadicEndpoint.lean).
The coefficient `17/24` leaves room for the endpoint once `B ≥ 24`.

[Combine two prime allowances](HarmonicSums/PrimeReciprocals/SignedPrimeTwoAllowances.lean).
The rows may have signed entries and distinct multiplicities.

[Bound a repeated valuation row](HarmonicSums/PrimeReciprocals/SignedPrimeValuationCopies.lean).
A binary size bound controls the weighted cost of all copies.

[Bound a product of powers](ArithmeticFunctions/Factorization/ValuationPowerProduct.lean).
The exponents weight both the binary size bounds and the prime valuations.

[Bound the square and cube of a harmonic endpoint](HarmonicSums/Elementary/CubicLogarithmBudget.lean) at mesh at least 72.

[Change the endpoint by up to 1/192](HarmonicSums/Elementary/CubicLogarithmComparison.lean) while retaining one unit of reserve.

[Choose a separate mesh for the source cost](HarmonicSums/Elementary/CubicLogarithmMeshes.lean) with one unit of reserve.

## Counting marked sites by orbit

Take `a = −p` and `q ≥ 1` dividing `D`. Let `o` and `O` be the orders of `a`
modulo `q` and `D`. Then [`a^o` has order `O/o`](ModularArithmetic/OppositeRelativeOrder.lean)
modulo `D`. For `U = 2^(v₂(p+1))` and `2U ∣ D`, every even power
[preserves the mark](ModularArithmetic/EvenPowerSupportOrbit.lean)
`x mod (2U) ≥ U`. A marked label `x` with `x p^(2i) ≡ 1 mod q`
therefore has a [marked representative in class one](ModularArithmetic/MarkedOrbitChoice.lean).

[Read data at each chosen address](ModularArithmetic/MarkedOrbitAssignments.lean).
The result is invariant under `−p`. A nonzero supported code or its
opposite requires an address of positive multiplicity when `p` is a
unit and both `q` and twice the dyadic width divide `D`.

[Group the marked sites in class one](ModularArithmetic/MarkedOrbitFibers.lean)
by their representative. Only eligible fixed points receive a positive
count. For prime `p`, [`scale_product`](ModularArithmetic/MarkedOrbitScales.lean)
combines the numerator exponents from these counts and includes the
denominator exponent at all `φ(D)` sites.

## Kernels of rectangular matrices

For a matrix `A` over a prime field with `h` more rows than columns,
[count matrices with `d` columns killed by `A`](ModularArithmetic/MatrixTuples/PackedKernelTranspose.lean).
Transposing `A` multiplies the count by `p^(hd)`. For one column,
[`nullity_transpose`](ModularArithmetic/MatrixTuples/PackedNullityTranspose.lean)
converts the count to an increase of `h` in the nullity.

## Images of intertwining frames

For split frames `M,V` of the same width modulo `p ≥ 2`, choose
a left inverse `L` of `M`. The [projection test](ModularArithmetic/MatrixTuples/PackedFrameImages.lean)
`(I−ML)V = 0` detects equality of their images. For a fixed source and
target action, [each image](ModularArithmetic/MatrixTuples/PackedFrameImageClasses.lean)
has one intertwining frame for every source automorphism. The
[image index](ModularArithmetic/MatrixTuples/PackedFrameImageIndex.lean)
selects a representative and agrees exactly on equal images.

## Invariant frames and shear averages

[Recognize a stable coordinate prefix](ModularArithmetic/MatrixTuples/ColumnFrameStability.lean).
Use `frame_stability` with a basis beginning with P and a
restriction T satisfying `PT = AP`.

[Transport shear invariance to an adapted basis](ModularArithmetic/MatrixTuples/ColumnFrameTransport.lean).
Use `fixedAlong_between` with tuple representatives of the two
basis factors.

[Use full overlap at a Krylov prefix](ModularArithmetic/MatrixTuples/ColumnKrylovOverlap.lean).
The bounded selector `orbitHead` recovers the initial block. When
the projected nullity equals its width, `orbitAction` represents
the operator on the frame.

[Update the restriction after a block shear](ModularArithmetic/MatrixTuples/PackedShearRestriction.lean).
Use `shear_restrict_action` with the two factorizations through P, even
if P has dependent columns.

[Show that each translated coset sum vanishes](ModularArithmetic/MatrixTuples/ColumnInvariantTranslate.lean).
Use `invariant_translate_zero` for a nonzero proper invariant
space containing the initial block.

[Use a larger invariant space for cancellation](ModularArithmetic/MatrixTuples/ColumnInvariantCoset.lean).
Apply `invariant_coset_zero` with `fixedAlong` and a proper
nonzero invariant frame containing the initial block.

[Reduce the coset sum at the first dependent block](ModularArithmetic/MatrixTuples/ColumnKrylovProper.lean).
Apply `orbit_proper_zero` when the last independent prefix is
nonempty and its width is strictly below N. The case of a full
basis is separate.

[Test only full block Krylov bases](ModularArithmetic/MatrixTuples/ColumnKrylovReduction.lean).
With cancellation at smaller ranks, use `krylov_reduce` to
restrict the remaining test to independent prefixes of width
`b·i = N` with `b ≥ 2`.

[Apply the reduction at every proper rank](ModularArithmetic/MatrixTuples/ColumnKrylovInduction.lean).
Use `canonical_krylov_radical` with `fullKrylovCosets` to obtain
vanishing for two-sided translates. The full basis tests remain
open.

[Remove the full basis condition in prime dimension](ModularArithmetic/MatrixTuples/ColumnPrimeRadical.lean).
Use `prime_dimension_radical` at every proper positive rank. The
prime dimension need not equal the field characteristic.

[Use both conclusions at the chosen prime dimension](ModularArithmetic/MatrixTuples/ColumnPrimeRank.lean).
Apply `prime_rank_radical` for any field prime. To use
`prime_rank_separation` at the same dimension, also check
suitability of the field prime for the excluded prime.

[Apply radical cancellation to a translate projector](ModularArithmetic/MatrixTuples/ColumnVanishingProjector.lean).
Use `vanishing_annihilates` for the table and `vanishing_projector_zero`
for the projector onto its column space. Both use `vanishingRadicals`
for the given function and a width `1 ≤ b < N`. Apply
`vanishing_tensor_seeds` to test the resulting seed matrix.

[Translate the primary packet projector](ModularArithmetic/MatrixTuples/ColumnVanishingMotion.lean).
Use `tuple_stable_part` for any admissible component data. For the
canonical packet, `canonical_stable_part` uses just the field hypotheses.

[Sum the translated radical Gram matrices](ModularArithmetic/MatrixTuples/ColumnRadicalTestMatrix.lean).
The matrix `radicalGram p d` depends only on the prime and dimension.
Apply `radicalGram_kills` to a table with vanishing radical sums.

## Affine Sylvester equations

[Translate a nonempty fiber](ModularArithmetic/MatrixTuples/PackedSylvesterFiber.lean)
to count it by homogeneous intertwiners. A solution comes from
[commuting triangular blocks](ModularArithmetic/MatrixTuples/PackedSylvesterBlock.lean).
[Move natural scalars across rectangular factors](ModularArithmetic/MatrixTuples/PackedNaturalScalar.lean)
to [preserve commutation](ModularArithmetic/MatrixTuples/PackedHornerStep.lean)
through [Horner evaluation](ModularArithmetic/MatrixTuples/PackedHorner.lean).
Given `P(W) = 0` and `P(T) = hI`, use
[`scalar_affine_count`](ModularArithmetic/MatrixTuples/PackedSylvesterDistribution.lean)
for the target `hX` over any modulus at least two, including composite moduli.

Given a rational solution Z of WZ + Y = ZT with p-integral W, T, Y,
[clear the denominators of Z](ModularArithmetic/MatrixTuples/PackedAffineSolution.lean) by pᵉ.
The target pᵉY then has the homogeneous count modulo every pᵏ.
For p-integral square tables with W and Z over the algebra, a
[normalized eigenrow at precision k ≥ 1](ModularArithmetic/MatrixTuples/PackedEvaluatedAffine.lean)
also gives the homogeneous count after evaluating a solution modulo pᵏ.

### Shear multiplicities

The weaker condition `DP(T) = hI` suffices when `P(W) = 0`. Apply
[`multiple_affine_count`](ModularArithmetic/MatrixTuples/PackedSylvesterDistribution.lean)
to the [lifted shear labels](ModularArithmetic/MatrixTuples/PackedShearLabel.lean).
This gives a [common positive count](ModularArithmetic/MatrixTuples/PackedShearDistribution.lean).
At modulus `hq`, [scalar multiplication on entries](ModularArithmetic/MatrixTuples/PackedScalarEntry.lean)
detects [equality modulo q](ModularArithmetic/MatrixTuples/PackedScalarPrecision.lean)
for positive h. A left inverse of W modulo q then separates the targets.

[Factor the common multiplicity](ModularArithmetic/MatrixTuples/PackedShearSum.lean)
out of rational sums and use [`vanishing_shear_sum`](ModularArithmetic/MatrixTuples/ColumnShearCancellation.lean)
for cancellation on every proper radical width.

At fixed modulus M ≥ 2, [select one solution](ModularArithmetic/MatrixTuples/PackedAffineChoice.lean)
in each nonempty affine fiber. If every shear count for H equals the
homogeneous count, [the same holds for Hc](ModularArithmetic/MatrixTuples/PackedShearMultiple.lean).
Use the scaled solution to translate the homogeneous fiber, even
when c is a nonunit modulo M.

For q ≥ 2 and M = hq ≥ 2, [the shear target is additive](ModularArithmetic/MatrixTuples/PackedShearTargetAdd.lean)
from labels modulo q to targets modulo M. Keep the label R together
with its solution Z. Then [negating both entries](ModularArithmetic/MatrixTuples/PackedShearReversal.lean)
is an involution on valid pairs, even if several labels have the same target.

For p-integral W and T with k ≥ 1, [lift a packed solution](ModularArithmetic/MatrixTuples/PackedShearLift.lean)
at base pᵏ and the label R at base q to recover WZ + HWR ≡ ZT
modulo pᵏ. If each count equals the homogeneous count, the zero
intertwiner guarantees [a solution for every valid label](ModularArithmetic/MatrixTuples/PackedShearWitness.lean).

In a fixed local plane, suppose K is p-integral and UKB vanishes
at precision 2a + 1. For a move with multiplier pᵃ, the
[new action](ModularArithmetic/MatrixTuples/PackedShearMotion.lean) changes by the prescribed shear
modulo p and retains the diagonal residues modulo pᵃ⁺¹.
Negating the label and solution gives a valid move there.

Lift the solution in base pᵃ⁺¹ and the label in base p to
obtain the shear test at k = 1. For p-integral L with
KᵀL ≡ I modulo p²ᵃ⁺¹, [the same packed move](ModularArithmetic/MatrixTuples/PackedShearEffect.lean)
also gives the dual test for L by negative transposition.

Suppose disjoint p-integral charts intertwine an integer action
H with K and L at depth 2a + 1. For p ∤ d,
[realize the move in H](ModularArithmetic/MatrixTuples/PackedShearRealization.lean)
by patching at level d with the paired lift of the solution.
The new action has integer entries and agrees with H(I + Y)
modulo p for the paired lift Y of the label.

Let p ∤ d and take integer G and H with Gᵀ = G and HᵀGH = G.
Given a valid move in a shear frame for K, assume charts paired
by G intertwine H with K and a well-formed L at depth 2a + 1.
Then [`frameMove_isometry`](ModularArithmetic/MatrixTuples/PackedIntegralShear.lean) gives integer
G′ and H′ satisfying H′ᵀG′H′ = G′ exactly. Modulo p, the new form
agrees with G and the action agrees with H(I + Y), where Y is
the paired lift of the label.

The [integer lifts of opposite solutions](ModularArithmetic/MatrixTuples/PackedOppositeLift.lean)
sum to zero modulo pᵃ⁺¹. In the same frame the
[reverse move](ModularArithmetic/MatrixTuples/PackedShearReturn.lean) therefore returns
a p-integral action congruent to the starting action modulo p.

When each label has the homogeneous count H, index its solutions
by ranks j < H. For P = hq with P, q ≥ 2, [reversal](ModularArithmetic/MatrixTuples/PackedShearIndex.lean)
takes the rank of the negated solution under the opposite label.
Reversing twice recovers the original label and rank.

For k labels, [enumerate the moves](ModularArithmetic/MatrixTuples/PackedShearEnumeration.lean) by indices below kH.
Index R·H + j selects the solution of rank j at label R.
Encoding the resulting pair recovers the index.

For P = hq with P, q ≥ 2 and constant counts,
[add indexed moves](ModularArithmetic/MatrixTuples/PackedShearMoveAddition.lean) by adding the labels modulo q and the
solution words modulo P. Translation by the encoded opposite
recovers the original index.

[Translate between two indices](ModularArithmetic/MatrixTuples/PackedShearOrbit.lean) by adding the target to the
opposite of the source. Each ordered pair has multiplicity
one, even when several indices share a label.

For a resolved field action, take a at least the response exponent
and e at least both a and the splitting cost. At sufficient precision
a [local reading](ModularArithmetic/MatrixTuples/ColumnReadingFrame.lean) gives a shear frame
with multiplier pᵃ modulo pᵃ⁺¹. Every valid move
[preserves the frame conditions](ModularArithmetic/MatrixTuples/PackedShearClosure.lean)
and leaves all previous moves available at the destination.

Fix the frame and the diagonal blocks modulo pᵃ⁺¹.
With constant shear counts, each label gives [one conjugator](ModularArithmetic/MatrixTuples/PackedShearFibre.lean)
for the entire fibre of pairs (A, K). It preserves the fibre
and acts on K modulo p by right multiplication by the shear
of that label.

To [invert the conjugation](ModularArithmetic/MatrixTuples/PackedShearFibreInverse.lean), negate the chosen lift.
This gives an exact inverse on both A and K. It preserves
the fibre and gives the inverse right shear modulo p.

For a polynomial F with p-integral coefficients, testing
whether (F(K), K) belongs to a [fixed shear fibre](ModularArithmetic/MatrixTuples/PackedPolynomialFibre.lean) only
requires the p-integral action K to precision 4a + 1.

To [list candidate frames](ModularArithmetic/MatrixTuples/PackedShearCandidate.lean), set ℓ = 3e + k and take the Smith
frame of each lifted residue matrix modulo p^(2ℓ). Test the
width and the strengthened plane condition against A. If
p-integral A satisfies A² ≡ pᵉA at precision 2ℓ and differs
from 0 and pᵉI at precision ℓ, its own code passes.

Choose the [least successful code](ModularArithmetic/MatrixTuples/PackedShearChoice.lean) by bounded search.
If two p-integral matrices share a strengthened plane,
an in-range choice for one gives the same choice for both.

With A = F(K), [recompute F after either conjugation](ModularArithmetic/MatrixTuples/PackedPolynomialMotion.lean).
Under constant shear counts the result stays in the same
polynomial fibre. For p-integral coefficients, one successful
frame choice works throughout that fibre.

The [constant shear counts](ModularArithmetic/MatrixTuples/PackedPolynomialCounts.lean) follow from F(W) = pᵃI and
F(T) = 0 modulo pᵃ⁺¹. A divided difference solves
WZ + pᵃX = ZT for every X over this ring.

For p-integral K, a successful search for F(K) gives a
[unique triple](ModularArithmetic/MatrixTuples/PackedShearPiece.lean) consisting of the selected frame code and
both diagonal blocks modulo pᵃ⁺¹. These triples index
disjoint pieces of the successful inputs.

For p-integral coefficients, membership of a p-integral K
in a piece depends only on precision 4a + 1. For each label,
[two inverse conjugations](ModularArithmetic/MatrixTuples/PackedShearPieceMotion.lean) preserve the entire piece and
act by opposite right shears modulo p.

At precision 5a + 1 in the scaled frame, select the
[codes whose samples belong to the piece](ModularArithmetic/MatrixTuples/PackedPieceCodes.lean). For p-integral
coefficients, each member yields a selected code whose
sample agrees with the member at precision 4a + 1.

For a fixed label R let Z lift the first word for W, T and R.
Whenever a move stays in the fibre, the codes of I ± BZU
[act by conjugation on the scaled residues](ModularArithmetic/MatrixTuples/PackedScaledShear.lean) in the two directions.

One selected code certifies a common basis change. For p-integral
coefficients and a valid label R, [both conjugations preserve membership](ModularArithmetic/MatrixTuples/PackedPieceAction.lean)
and act on the samples modulo p by opposite right shears.

Use the polynomial value on the sample as an input to the
bounded test. The [resulting bit](ModularArithmetic/MatrixTuples/PackedPieceBit.lean) is 1 exactly for selected codes.

One selected code certifies a permutation of the entire range.
With p-integral coefficients and a valid label, conjugation
[preserves the membership bit](ModularArithmetic/MatrixTuples/PackedPiecePermutation.lean) even for an empty class.

Write ρ(j) for the sample reduced modulo p. For prime p,
p-integral coefficients and an in-range label R, conjugation
by the associated unit [multiplies ρ(j) on the right](ModularArithmetic/MatrixTuples/PackedPieceResidue.lean)
by the shear S modulo p on every selected code j.

The [matrix test with shift U](ModularArithmetic/MatrixTuples/PackedPieceTest.lean) returns J(ρ(j)U) on selected
codes and zero elsewhere. With the same hypotheses the unshifted
test on the conjugated code equals the test with shift S on j.

Fix prime p, p-integral coefficients, one selected code and
an in-range label R. Let G be its unit modulo p⁵ᵃ⁺¹ and S its
shear modulo p. Suppose V preserves the identity and multiplication
on both sides by G on the entire code range, and O commutes with
V(G). Then [the sums with shifts I and S agree](ModularArithmetic/MatrixTuples/PackedPieceSum.lean) for every matrix
test J with weights tr(O V(j)).

Keep p prime, the coefficients p-integral and a selected code
fixed. If the same V and O satisfy these action and commutation
laws for every label, [averaging the translated trace sums](ModularArithmetic/MatrixTuples/PackedPieceAverage.lean)
over all labels recovers the unshifted sum for each matrix test.

Arrange the [translated matrix tests](ModularArithmetic/MatrixTuples/PackedPieceRows.lean) by label R and scaled
code j. The weighted sum of row R is the translated sum at
that label. Column j keeps one code fixed across all labels.

First average each column over R, then sum over j with weights
tr(O V(j)). This [gives the average of the translated trace sums](ModularArithmetic/MatrixTuples/PackedPieceColumns.lean).
For prime p, p-integral coefficients and one selected code, the
action and commutation laws for all labels give the unshifted
sum in this form.

Any selected code gives a proper width 1 ≤ b < m. At prime p,
the chosen frame index fixes [one basis K and its inverse L](ModularArithmetic/MatrixTuples/PackedPieceBasis.lean)
modulo p. Every shift is K S(R) L for the standard block shear
S(R) with the same label R.

For prime p and m ≥ 1, [tuple indices for the two basis matrices](ModularArithmetic/MatrixTuples/ColumnTupleBasisChange.lean)
read K and L. For b ≤ m the radical index reads S(R).
Tuple multiplication reads the product of the packed matrices.

Modulo q ≥ 2, a right inverse H of ZY gives a right inverse
YH of Z. Thus [a singular matrix stays singular](ModularArithmetic/MatrixTuples/PackedSingularRight.lean) after
arbitrary right multiplication.

For prime p and m ≥ 1, use the regular tuple operator T(j)
on a frame read by tuple j and zero on a singular input.
If j reads Y, [this action D satisfies D(XY) = D(X) T(j)](ModularArithmetic/MatrixTuples/ColumnResidueAction.lean)
for every in-range X.

For a change of basis K, L, write A = D(X)D(K).
When b ≤ m, [the action of XK S(R) L](ModularArithmetic/MatrixTuples/ColumnConjugatedAction.lean) factors as
A T(j) D(L), where only the radical index j varies with R.

If B(R) = A T(j(R)) T(g) for all labels with A and g fixed,
[the rows of the average](ModularArithmetic/MatrixTuples/ColumnRadicalAverage.lean) lie in the row space of the radical
translate at g. Here j(R) denotes the radical tuple index of R.

For prime p and m ≥ 1, [the translated residue test](ModularArithmetic/MatrixTuples/ColumnResidueTest.lean) at a
selected code i has A = D(ρ(i)) D(K) and g the tuple index
of L. At a discarded code it is zero for every label.

For each code, average the residue test over all labels.
The [rows of every column average](ModularArithmetic/MatrixTuples/ColumnResidueAverage.lean) belong to the row space
of a single radical translate determined by p, a, m and z.

Take prime p, m ≥ 1, p-integral coefficients and a nonempty
piece. Assume V preserves the identity and multiplication on
both sides by each label unit G on all codes modulo p⁵ᵃ⁺¹.
Assume O commutes with every V(G). Then the [unshifted residue sum](ModularArithmetic/MatrixTuples/ColumnResidueSum.lean)
with weights tr(O V(i)) has its rows in the row space of that
translate and hence in the row space of the radical Gram matrix.

Suppose K has well-formed rational entries and preserves
the scaled lattice. For p-integral coefficients, a passing
[piece test](ModularArithmetic/MatrixTuples/PackedPieceRecovery.lean) then recovers membership of K and
p-integrality in the original frame.

For prime p and p-integral polynomial coefficients, [return any integral lift to the shear piece](ModularArithmetic/MatrixTuples/PackedPiecePush.lean).
The lift must have the selected code modulo p^(5a + 1).
Changing frames preserves this scaled code and the first m
rational power traces.

For a p-integral matrix invertible modulo p, [extend the count of one beyond the list](ModularArithmetic/MatrixTuples/PackedSplitCompanion.lean)
by matching a listed signature and passing the associated
polynomial test with p-integral coefficients.

For a well-formed input with p-integral selected coefficients,
[test a point in scaled coordinates](ModularArithmetic/MatrixTuples/PackedSplitPullback.lean) by checking acceptance
and comparing the original residue modulo p with that point.

Conversely, given a chart hit at an in-range row and residue X,
[return every p-integral lift of the selected code to the original frame](ModularArithmetic/MatrixTuples/PackedChartPush.lean).
For prime p and p-integral selected coefficients the result is
p-integral, passes the split test and reduces to X modulo p.
Scaling and returning are inverse operations on these points.

To use the point test in a weighted sum, [factor its indicator](ModularArithmetic/MatrixTuples/PackedChartBit.lean)
into the record mark, unit test, signature match, piece test and
residue comparison.

For a well-formed matrix K, [pull the chart indicator back to K](ModularArithmetic/MatrixTuples/PackedChartIndicator.lean).
Test integrality in the scaled coordinates together with the chart
bit. This gives the split bit on K combined with the comparison
of its residue modulo p to the specified point.

For prime p and p-integral selected coefficients, [sum the chart indicators at X](ModularArithmetic/MatrixTuples/PackedChartPartition.lean).
The split count of K is multiplied by the indicator that its
residue modulo p equals X.

Suppose the charts count each sample matrix once. Give each matrix
a rational weight, which can be negative. To [find the total weight at X](ModularArithmetic/MatrixTuples/PackedChartIntegral.lean),
add the weights of the matrices that reduce to X modulo p.
This gives the same result as summing over the charts.
A sample with the designated zero weight contributes nothing.
For prime p and p-integral selected coefficients,
[check coverage only on the support of the weights](ModularArithmetic/MatrixTuples/PackedChartIntegral.lean).

Fix a scaled lattice and discard samples that fail to preserve it.
[Add the remaining weights by matrix code](ModularArithmetic/MatrixTuples/PackedCellSamples.lean) in the scaled
coordinates. Each code labels one cell. The resulting totals are
independent of the target residue X.

For prime p, [keep 6a + 1 base-p digits per entry](ModularArithmetic/MatrixTuples/PackedDeepCode.lean)
of a p-integral sample in the original coordinates. The chart uses
5a + 1 digits, reserving *a* digits for the change of coordinates.

One possible list [uses every matrix code as an index](ModularArithmetic/MatrixTuples/PackedDeepLifts.lean).
At position i, lift the code i to a p-integral matrix. Reading
that matrix modulo p^(6a + 1) returns i.

Every lift [has well-formed rational entries](ModularArithmetic/MatrixTuples/PackedLiftShape.lean).
Each entry is a natural number with denominator one, even when
the original code is outside the usual range.

To [decide whether a sample belongs to cell j](ModularArithmetic/MatrixTuples/PackedCellSelection.lean),
check that it preserves the scaled lattice and has code j
in the scaled coordinates.

For codes j that the chart accepts, [decide membership from the 6a + 1 digits](ModularArithmetic/MatrixTuples/PackedDeepSelection.lean).
The change of coordinates can lose at most *a* digits. The remaining
5a + 1 determine the test for j.

For p-integral matrices, [determine the whole split count from the same digits](ModularArithmetic/MatrixTuples/PackedDeepCount.lean).
Each successful record supplies its own frame, so matrices with
equal codes pass exactly the same record tests.

For prime p and p-integral selected coefficients,
[set the weights of uncovered codes to zero](ModularArithmetic/MatrixTuples/PackedCountedWeights.lean).
Only the omitted weights need a bound on their magnitude to
control the change at each position.

To [certify that a code is covered](ModularArithmetic/MatrixTuples/PackedDeepCoverage.lean), find one p-integral
matrix with that code and count one. A matching sample can
supply this matrix. It suffices to do this for weights larger
in magnitude than the allowed error.

To [replace a weighted sample](ModularArithmetic/MatrixTuples/PackedSampleChanges.lean), keep the original and
replacement matrices p-integral with the same 6a + 1 digits per
entry. If the new weight is the designated zero code, the matrices
need no checks. In either case, bound the change in weight.

For N replacements, [allow a change of 1/((N + 1)T) per weight](ModularArithmetic/MatrixTuples/PackedSampleMassChanges.lean).
For T ≥ 1 this keeps every mass change within 1/T at residues
modulo p, at standard codes modulo p^(5a + 1) and at the scaled
cells a chart accepts.

At X, [apply the chart test to each cell](ModularArithmetic/MatrixTuples/ColumnChartCells.lean).
Keep the cell’s full weight if it passes and zero otherwise.

For prime p, [sum the accepted cell weights](ModularArithmetic/MatrixTuples/ColumnSampleCells.lean)
to recover exactly the total weight of the samples detected
by that chart at X.

For a chart with S possible codes, [bound the error only at accepted codes](ModularArithmetic/MatrixTuples/ColumnCellError.lean).
For prime p and T ≥ 1, an error at most 1/((S + 1)T) between the
sample mass and C·D(j) at each such code j gives a chart error
of at most 1/T.

Use the same samples to [compute the weights in the original coordinates](ModularArithmetic/MatrixTuples/PackedStandardMass.lean).
Group them by matrix code modulo p^(5a + 1). For D(j), read the
total at the least conjugate of j. No separate table is needed.

For prime p and s ≥ 5a + 1, use every matrix code modulo pˢ
once. Suppose D(XY) = D(YX) for any two units X and Y. Then
[the total above each unit j equals the total above its least conjugate](ModularArithmetic/MatrixTuples/PackedStandardConjugate.lean).
A lifted change of basis permutes the finer codes above these
two units.

Set C = 1. For each chart, [compare the masses on the two lattices](ModularArithmetic/MatrixTuples/ColumnMatchedCells.lean)
at codes accepted at their own residues. Use the scaled mass at j
and the original mass at the least conjugate of j. This one check
works for every target X.

With M records and S codes per record, [allow 1/((S + 1)(M + 1)T) per accepted code](ModularArithmetic/MatrixTuples/ColumnLatticeComparison.lean).
This gives a bound of 1/((M + 1)T) per record at every residue.

To [keep the lattice comparison within 1/T after replacing N samples](ModularArithmetic/MatrixTuples/ColumnLatticeTransfer.lean),
start with error at most 1/(4T) and allow at most 1/(4T(N + 1))
per weight. The same bounds work for every record.

At prime q, [keep the coarse trace error within 1/T after replacement](ModularArithmetic/MatrixTuples/ColumnCoarseTransfer.lean)
by starting within 1/(2T) and changing each of the N weights by
at most 1/((N + 1)D), where D ≥ 2T and T ≥ 1. Use the same
matrix conditions as for the lattice comparison.

For M charts, [compare the two totals in each chart](ModularArithmetic/MatrixTuples/ColumnChartError.lean).
The sample list and the list of matrix codes may have different
lengths. An error at most 1/((M + 1)T) per chart keeps the total
error within 1/T for T ≥ 1.

To [approximate the fixed trace using one sample list](ModularArithmetic/MatrixTuples/ColumnSampleErrors.lean),
allow half of the error for the comparison at each residue and
half for all the charts together. For a tolerance of 1/T this
allows 1/(2T) at each residue and 1/(2(M + 1)T) per chart.
The [chart error bound](ModularArithmetic/MatrixTuples/ColumnChartError.lean) and
[`traceApproximation_of_weighted`](ModularArithmetic/MatrixTuples/ColumnSampleErrors.lean) both use this weaker coverage condition.
Only samples whose weight differs from the designated zero code
must be well formed and counted once.

If all prefix matrices pass the unit test modulo p, the
[mask given by the split counts](ModularArithmetic/MatrixTuples/PackedTraceTail.lean) keeps the entire prefix
at sufficient depth. Well-formed matrices in the tail can
each occur at most once.

With a central weight, [derive the trace approximation](ModularArithmetic/MatrixTuples/ColumnTraceExpansion.lean)
by comparing the fixed trace with a finite sum and the split
sum with its retained terms. The two errors and the bound for
the tail must fit the prescribed tolerance at each residue.

Choose [one depth for the table of rational polynomials](ModularArithmetic/MatrixTuples/PackedPolynomialDepth.lean)
by adding the depth for trace separation to the largest
coefficient clearing exponent across all rows.

Given p-integral prefix matrices and a rational projector
test with 0 < r < m for each, [build an integral split table](ModularArithmetic/MatrixTuples/PackedProjectorTable.lean)
by scaling every polynomial by p^a. Any exponent a at least
the common depth works.

For m ≥ 1, [obtain the projector tests from polynomial values](ModularArithmetic/MatrixTuples/PackedFittingTable.lean).
Assume every prefix matrix A is p-integral and give it a polynomial G with
G(A) singular and G(A)^m nonzero. Its Fitting rank supplies r.

For a member of a shear piece, invertibility in the
original frame modulo p implies [invertibility of the scaled code](ModularArithmetic/MatrixTuples/PackedPieceUnit.lean)
modulo p⁵ᵃ⁺¹. The proof corrects a packed inverse to an
exact p-integral inverse before changing frames.

For an in-range row and p-integral K, [test a match](ModularArithmetic/MatrixTuples/PackedSplitTest.lean)
by checking the mark and preservation of the scaled lattice,
then reading the piece bit and signature from the code.
For well-formed K, passing these tests implies p-integrality.

Include invertibility of the scaled code in the [acceptance bit](ModularArithmetic/MatrixTuples/PackedSplitBit.lean).
For p-integral K invertible modulo p, an in-range row and
piece index pass exactly when they match K.

[Sum the acceptance bits](ModularArithmetic/MatrixTuples/PackedSplitCount.lean) over all positions. For
p-integral K, one accepting record excludes every other
position, so the total count is one.

At the required depth, [each family matrix invertible modulo p is counted once](ModularArithmetic/MatrixTuples/PackedSplitPartition.lean).
At any depth, every well-formed rational input has count
zero or one. A count of one implies p-integrality in the
original frame.

Search all scaled codes to [decide whether the piece is occupied](ModularArithmetic/MatrixTuples/PackedPieceOccupancy.lean).
A successful search gives a selected code. Otherwise every
membership bit in range is zero.

For prime p, m ≥ 1 and p-integral coefficients, require the action
and commutation laws only when the piece is occupied. Every term
vanishes on an empty piece. The [radical row inclusion at slot j](ModularArithmetic/MatrixTuples/ColumnResidueSlot.lean)
then holds for any j < f.

A [valid residue record](ModularArithmetic/MatrixTuples/ColumnResidueFactor.lean) supplies the piece data and a left
multiplier. The left multiple still has its rows in the same
radical row space at slot j.

At a fixed slot j, allow the valid records to vary across
summands while keeping the polynomial and operator readers
fixed. For ℓ ≤ N the [rows of the resulting ℓ × N sum](ModularArithmetic/MatrixTuples/ColumnResidueExpansion.lean)
remain in the radical row space at j.

Let q be prime, m ≥ 1 and p ≥ 2. For a pair of shifted product
columns, [expand their transposed difference](ModularArithmetic/MatrixTuples/ColumnResidueShifted.lean) in left slot order
at every slot. The expansions must represent the same row, but
their lengths and parameters may vary. This gives the radical
row condition for that pair.

For prime q, d ≥ 1 and p ≥ 2, [test the generators](ModularArithmetic/MatrixTuples/ColumnResidueGenerators.lean) through
degree k. Let m be the sum of the cut dimensions. For each
0 ≤ i ≤ k extend Kⁱ + (Kⁱ)† and T separately on both sides.
For their powers 0 ≤ a ≤ 2m⁴ and 1 ≤ b ≤ m², supply a residue
expansion at every slot for the reordered difference row.

For prime p and m ≥ 1, [read one entry of the residue action](ModularArithmetic/MatrixTuples/ColumnResidueEntries.lean).
A singular residue gives zero. For the word of tuple g, row i
has a single 1 at the inverse translate of i by g.

The [indicator δ(k,i,j)](ModularArithmetic/MatrixTuples/ColumnPieceDelta.lean) is zero for discarded codes k and
singular sample residues. Otherwise it tests whether inverse
translation by the sample residue sends i to j.

At prime p and m ≥ 1, compute [entry (i,j) of the residue sum](ModularArithmetic/MatrixTuples/ColumnResidueEntrySum.lean)
for in-range i and j by summing tr(O V(k)) δ(k,i,j) over all
scaled codes k. This evaluation needs no action or commutation law.

Let W(i) be the packed word of tuple i. For prime p, m ≥ 1
and in-range tuples, [test inverse translation](ModularArithmetic/MatrixTuples/ColumnTupleEntryProduct.lean) by checking
W(g)W(j) = W(i).

For every in-range X, [entry (i,j) tests XW(j) = W(i)](ModularArithmetic/MatrixTuples/ColumnResidueProduct.lean).
If X is singular, the product cannot be a tuple word.

Thus [entry (i,j) selects X = W(i)W(j)⁻¹](ModularArithmetic/MatrixTuples/ColumnResiduePoint.lean). The identity row
selects W(j)⁻¹ and the identity column selects W(i).

For each residue X, [sum V(k) over the selected codes](ModularArithmetic/MatrixTuples/PackedPointOperator.lean)
whose sample residue is X. Call this matrix P(X).

At prime p and m ≥ 1, [entry (i,j) is tr(P(X) O)](ModularArithmetic/MatrixTuples/ColumnResidueTrace.lean) for
in-range indices and X = W(i)W(j)⁻¹. The identity row uses
X = W(j)⁻¹.

For each [record of a valid list](ModularArithmetic/MatrixTuples/ColumnResidueList.lean), read the last field as a
scalar cᵢ and the other data as a residue sum Aᵢ. For prime p
and m ≥ 1 the rows of all Aᵢ lie in the radical Gram row space.

If D agrees with the [identity row of the weighted sum](ModularArithmetic/MatrixTuples/ColumnResidueRow.lean)
∑ᵢ cᵢ Aᵢ at every column, D lies in that same row space.

For column j set X = W(j)⁻¹ and [sum cᵢ tr(Pᵢ(X) Oᵢ)](ModularArithmetic/MatrixTuples/ColumnResiduePointSum.lean).
Here Pᵢ(X) and Oᵢ use the data of record i.

One valid list, possibly empty, must give D(j) by this formula
for every column j. Such a [pointwise presentation](ModularArithmetic/MatrixTuples/ColumnPointPresentation.lean) puts D in
the radical Gram row space.

For prime q, d ≥ 1 and p ≥ 2, fix a slot and all other coordinates.
If one valid list [matches the difference of the two traces](ModularArithmetic/MatrixTuples/ColumnFixedTrace.lean)
at every local index v by the point sum at W(v)⁻¹, it presents
that section of the reordered difference row.

For prime q and d ≥ 1, allow a separate list for each pair
of outside indices. [Presenting every section at slot j < f](ModularArithmetic/MatrixTuples/ColumnPointSections.lean)
gives the radical row condition for the full row at that slot.

With the same readers throughout, allow the lists to vary
across slots and sections. For a pair of shifted products,
[presenting every section of the reordered difference](ModularArithmetic/MatrixTuples/ColumnPointSlots.lean)
gives the shifted row test.

For prime p and m ≥ 1, a valid list gives a [comparison row G](ModularArithmetic/MatrixTuples/ColumnPointRow.lean)
in the radical Gram row space. Its entry at j is the point
sum at W(j)⁻¹.

Compute [the tolerance 1/T](ModularArithmetic/MatrixTuples/ColumnPointError.lean) from the target row D and the
radical Gram matrix. One valid list with |D(j) − G(j)| ≤ 1/T
at every column proves exact row membership for D.

For q, p ≥ 2, fix j < f and the outer coordinates. Estimate
the difference of the two simultaneous traces against the
point sum at W(v)⁻¹ for each local index v. The [same bound](ModularArithmetic/MatrixTuples/ColumnFixedTraceError.lean)
holds for the corresponding section of the reordered row.

Take q prime, d ≥ 1 and p ≥ 2. Each target section has
[one computed tolerance](ModularArithmetic/MatrixTuples/ColumnTraceApproximation.lean) determined by the original section
and the radical Gram matrix. It is independent of the list,
its residue levels and its coefficient denominators. One
valid list meeting that tolerance throughout the section
suffices. No convergence argument is required.

For prime q, d ≥ 1 and p ≥ 2, assume a valid approximation
at every pair of outer indices for slot j < f. The list may
vary between sections. This gives [exact row inclusion at j](ModularArithmetic/MatrixTuples/ColumnApproximateSections.lean).

Applying this to [every slot of a pair of power products](ModularArithmetic/MatrixTuples/ColumnTracePrecision.lean)
gives the exact shifted row test. The trace approximation
remains a hypothesis. Each section still needs a valid list
meeting its tolerance for the actual difference of traces.

For 0 ≤ i < N and 1 ≤ j ≤ M, [test the products AⁱTʲ](ModularArithmetic/MatrixTuples/ColumnTraceProducts.lean)
on both sides. Each slot section and exponent pair may
use its own residue list.

For the [generator tests through degree k](ModularArithmetic/MatrixTuples/ColumnTraceGenerators.lean), take m to be
the sum of the two selected dimensions. At each n ≤ k,
extend Kⁿ + (Kⁿ)† and T separately on both sides. The
exponent ranges are 0 ≤ i ≤ 2m⁴ and 1 ≤ j ≤ m².

For any modulus p ≥ 2 and m ≥ 1, an in-range packed m × m
matrix passing the frame test has a [unique tuple rank](ModularArithmetic/MatrixTuples/ColumnModularRanks.lean).
Reading that rank recovers the code of the original matrix.

For valid ranks i and j, their [tuple product](ModularArithmetic/MatrixTuples/ColumnModularWords.lean) is in range
and reads the packed matrix product W(i)W(j).

Rank zero reads the identity. Undoing left multiplication
by i at rank zero gives a [rank for the inverse](ModularArithmetic/MatrixTuples/ColumnModularInverse.lean) of W(i).
Every valid rank therefore reads an invertible matrix.

Let each invertible matrix act by left multiplication on
ranks, and each singular matrix by zero. This [action preserves products](ModularArithmetic/MatrixTuples/ColumnModularOperators.lean)
of all in-range packed square matrices.

The packed identity acts as the identity operator. The
[action program](ModularArithmetic/MatrixTuples/ColumnModularUnitAction.lean) satisfies both product laws needed for a
basis change, for every in-range multiplier.

The residue action is [multiplicative and admits a commuting test](ModularArithmetic/MatrixTuples/ColumnResidueTests.lean)
for every operator that commutes with tuple translations.
Noninvertible matrices act by zero.

If p ∣ Q and p, Q ≥ 2, reduce ranks by reducing their
matrix entries. For Q = pᵃ with a ≥ 1 the reverse change
of base [lifts each rank](ModularArithmetic/MatrixTuples/ColumnTupleReduction.lean) to one reducing to it.

For any such divisor p, rank reduction r [respects products](ModularArithmetic/MatrixTuples/ColumnTupleReductionProduct.lean)
and inverse left translation, so r(i⁻¹j) = r(i)⁻¹r(j).

Thus [`lowerRank` intertwines inverse left translations](ModularArithmetic/MatrixTuples/ColumnTupleQuotient.lean)
at the two levels. For Q = pᵃ with a ≥ 1 the map
`raiseRank` supplies a section of `lowerRank`.

For valid ranks i and j, [right cancellation](ModularArithmetic/MatrixTuples/ColumnTupleRestoration.lean) gives
(ij⁻¹)j = i. Inverse left translation by ij⁻¹ thus
takes i to the chosen representative j.

Take Q = pᵃ with p ≥ 2 and a, m ≥ 1. For every fine rank
i let t(i) be the lift of its reduction. The [displacement](ModularArithmetic/MatrixTuples/ColumnTupleDisplacement.lean)
s(i) = i t(i)⁻¹ satisfies s(i)⁻¹ i = t(i).

Each displacement [reduces to the identity](ModularArithmetic/MatrixTuples/ColumnTuplePrincipal.lean). Left translation
by s(i) or by its inverse preserves every reduction class.

For prime p at signature depth, [the packed word of every displacement](ModularArithmetic/MatrixTuples/ColumnPrincipalClasses.lean)
lies in the identity fiber modulo p. Every packed code in
that fiber has a tuple rank reducing to zero.

Since s(i)j and j have the same representative,
[s(s(i)j) = s(i)s(j)](ModularArithmetic/MatrixTuples/ColumnTupleRepetition.lean). This lets every fine rank label a
translation in the kernel, with repetitions allowed.

Use all fine ranks as both points and labels. In this
[left action](ModularArithmetic/MatrixTuples/ColumnTupleFibreAction.lean), the matrix Uᵢ uses the point map j ↦ s(i)⁻¹j
while left multiplication sends label j to s(i)j.

Every point map [stays in each reduction class](ModularArithmetic/MatrixTuples/ColumnTupleFibreClasses.lean).
At point i, choosing label i reaches t(i).

Let T(u,k) denote the tuple operator at rank k modulo u.
Let V pull back along reduction r, S read at the chosen
lifts and L = S avgⱼ Uⱼ. If LOV = B, the [tuple trace](ModularArithmetic/MatrixTuples/ColumnTupleFibreTrace.lean)
tr(T(p,r(i)) B) equals avgⱼ tr(O T(Q,i) Uⱼ) for each
fine rank i. Every fine label j counts once.

Each Uⱼ is T(Q,s(j)). If O commutes with every fine tuple
translation, [B = SOV suffices](ModularArithmetic/MatrixTuples/ColumnTupleFibreCommutant.lean) in the trace formula. This
includes every table of translates on the fine ranks.

For such O, [use the trace weight X ↦ tr(T(X) O)](ModularArithmetic/MatrixTuples/ColumnTupleTraceWeight.lean)
as a class function on the units. A table of translates works
for any coefficients.

For Q = pᵃ with p ≥ 2 and a, m ≥ 1, [recover columns fixed by all fiber translations](ModularArithmetic/MatrixTuples/ColumnTupleRecovery.lean)
by sampling at the lifts and copying each value to the
whole reduction class. This gives W = V(SW).

For prime p at signature depth, the same procedure gives
[a retraction on the principal fixed space](ModularArithmetic/MatrixTuples/ColumnPrincipalRetraction.lean). Each displacement
acts by a code in the identity fiber, so its translation
fixes every column in that space.

For m ≥ 1 and p ∣ Q with p,Q ≥ 2, the copy map V
[intertwines translation with its reduction](ModularArithmetic/MatrixTuples/ColumnTupleCopy.lean).
Thus T(Q,i)V = V T(p,r(i)). If Q = pᵃ with a ≥ 1, then SV = I.

For prime p at signature depth, every code reducing to the
identity [fixes the copied columns](ModularArithmetic/MatrixTuples/ColumnPrincipalCopy.lean). The same holds for VS.

Let J average the actions in the identity fiber. Then JV = V.
With R = SJ, [the projection factors as J = VR](ModularArithmetic/MatrixTuples/ColumnPrincipalAverage.lean) and RV = I.

Let Aᵤ denote the residue action modulo u. For an invertible
code X modulo p, [the lift acts on copied columns via X](ModularArithmetic/MatrixTuples/ColumnTupleLift.lean).
In symbols, A_Q(lift X)V = V A_p(X).

If O commutes with all fine tuple translations,
[compute the normalized trace sum over X on the coarse space](ModularArithmetic/MatrixTuples/ColumnResidueCoarseTrace.lean).
Sum tr(O A_Q(Z)) over packed codes Z reducing to X and
divide by the size of the identity fiber. The result is
tr(A_p(X) SOV). Any table of translates can serve as O.

For p ≥ 2 and m ≥ 1, [the inverse word acts by T(p,i)ᵀ](ModularArithmetic/MatrixTuples/ColumnTupleDualAction.lean)
at each valid rank i, even for composite p.

For prime p and O commuting with fine translations, the
[normalized sum at the inverse word](ModularArithmetic/MatrixTuples/ColumnResidueDualTrace.lean) equals tr(T(p,i)(SOV)ᵀ).

For a tuple table, [the exact slot trace is equivalent to a column comparison](ModularArithmetic/MatrixTuples/ColumnResidueColumnMatch.lean).
Compare each coarse trace entry with the shifted column at
the row selected by the prefix, slot value and tail.

For any O the [summand at j](ModularArithmetic/MatrixTuples/ColumnTupleFibreTerms.lean) is tr(T(Q,k) O), where
k = i s(j) has the same reduction as i.

For an occupied shear piece with prime p and m ≥ 1, assume O
commutes with all tuple translations modulo p⁵ᵃ⁺¹. The
[regular action](ModularArithmetic/MatrixTuples/ColumnTuplePieceAction.lean) then satisfies the required action and
commutation laws for every label unit.

With p-integral coefficients, the [resulting record](ModularArithmetic/MatrixTuples/ColumnTupleRecord.lean) is valid
for any scalar C, even for an empty piece. Any table of
translates at the refined modulus can serve as O.

Take any modulus p ≥ 2 and m ≥ 1. For a central function c
on the N ranks, [the trace against its table](ModularArithmetic/MatrixTuples/ColumnTupleMass.lean) at a packed
code k is M(k) = N c(i) if k has rank i and zero otherwise.

With arbitrary weights D on the packed codes, the
[weighted trace](ModularArithmetic/MatrixTuples/ColumnTupleMassSum.lean) is the scalar sum ∑ₖ D(k) M(k).

For prime p take c central at level p⁵ᵃ⁺¹. A record with
scalar C contributes C times the [sum of masses](ModularArithmetic/MatrixTuples/ColumnTuplePieceMass.lean) over the
codes selected by its piece with residue X.

A [scalar record](ModularArithmetic/MatrixTuples/ColumnTupleMassRecord.lean) stores the mask parameters, a parameter
for c and a scalar C. With p-integral coefficients and
centrality at the refined level, lifting to a residue
record preserves validity and every point value.

For prime p and m ≥ 1, a [list of valid scalar records](ModularArithmetic/MatrixTuples/ColumnTupleMassList.lean)
lifts to a residue list of the same length. The entries
can use different refinement levels.

The [point sum of the lifted list](ModularArithmetic/MatrixTuples/ColumnTupleMassPoints.lean) equals the sum of its
scalar contributions at every X, with one list throughout.

Take prime q, d ≥ 1, p ≥ 2 and valid outer indices at
slot j < f. Assume one valid scalar list approximates the
fixed trace difference at every local rank v by its sum
at W(v)⁻¹ within the computed tolerance. This gives
[exact row membership](ModularArithmetic/MatrixTuples/ColumnScalarApproximation.lean) for the shifted section.

For any modulus p ≥ 2, [invariance under conjugation](ModularArithmetic/MatrixTuples/PackedUnitClass.lean)
on packed units is equivalent to D(XY) = D(YX) for all
units X and Y. Values on singular codes are unrestricted.

For m ≥ 1, write N for the number of tuple ranks.
The cyclic identity makes the [normalized tuple function](ModularArithmetic/MatrixTuples/ColumnUnitDensity.lean)
c(i) = D(W(i))/N central.

For any D, the mass of this normalization [recovers D(X)](ModularArithmetic/MatrixTuples/ColumnUnitValue.lean)
as a rational value on units and vanishes on singular codes.

With arbitrary weights A, the [normalized mass sum](ModularArithmetic/MatrixTuples/ColumnUnitSum.lean) is
the sum of A(X) D(X) over the packed units.

For prime p the [record value at X](ModularArithmetic/MatrixTuples/ColumnUnitRecord.lean) is C times the sum of
D over the selected units with residue X. Validity follows
from p-integral coefficients and conjugation invariance
on units modulo p⁵ᵃ⁺¹.

Take prime p, k = 4a + 1 and p-integral A satisfying
A² ≡ pᵃA modulo p²ᵏ. If tr(A) differs from both 0 and
pᵃm modulo pᵏ, the [shear choice](ModularArithmetic/MatrixTuples/PackedTraceSplit.lean) is in range. This applies
to A = F(K) for p-integral K and coefficients.

The [resulting piece](ModularArithmetic/MatrixTuples/PackedTracePiece.lean) has width 1 ≤ b < m and selects
the code of K. Its residue is K modulo p and its decoded
sample agrees with K modulo p⁴ᵃ⁺¹.

If 0 < r < m < p³ᵃ⁺¹, then tr(A) = pᵃr gives
[both trace tests](ModularArithmetic/MatrixTuples/PackedRankSplit.lean) since pᵃr and pᵃ(m − r)
lie strictly between 0 and p⁴ᵃ⁺¹.

For k = 4a + 1, [check the trace modulo pᵏ](ModularArithmetic/MatrixTuples/PackedTraceRankResidue.lean).
Under the same rank bounds, the square relation at precision 2k
and the trace congruence at precision k suffice.

If a ≥ m and pᵃ clears a nonzero proper field-linear projector P,
[select a shear candidate using the rank](ModularArithmetic/MatrixTuples/PackedRankProjectorChoice.lean)
for any A ≡ ev(pᵃP) modulo pᵏ. Use a unit basis eigenrow
of precision at least 2k and block size h ≥ 1.

For in-range square codes X and Y modulo pᵏ with p prime,
[lift XY and YX](ModularArithmetic/MatrixTuples/PackedCyclicResidue.lean) and take traces of matching powers.
The residues agree modulo pˢ for every s ≤ k and every
natural exponent, even for singular factors.

The [ordinary lift of a piece code](ModularArithmetic/MatrixTuples/PackedSampleTrace.lean) and the decoded sample
have identical power traces. For p-integral coefficients, this
recovers every power trace residue of K modulo p⁴ᵃ⁺¹
directly from the code modulo p⁵ᵃ⁺¹.

Pack the first N residues into a [signature](ModularArithmetic/MatrixTuples/PackedSignature.lean).
For s ≤ k this gives identical signatures modulo pˢ on XY
and YX. The signature of a piece member modulo p⁴ᵃ⁺¹
can be read from its code without the frame.

A [weight restricted to one signature](ModularArithmetic/MatrixTuples/PackedSignatureWeight.lean) takes its original
value on that signature and zero elsewhere. For s ≤ k,
selection modulo pˢ preserves centrality on units modulo pᵏ.

For a finite family of m × m matrices, take a at least m plus
the family separation bound. Then [one scaled projector test](ModularArithmetic/MatrixTuples/PackedSignatureSplit.lean)
on a p-integral representative gives a trace split for every
p-integral member with the same signature modulo p⁴ᵃ⁺¹
for powers 1 through m+a. The first m entries suffice for this
transfer. The extra entries allow higher powers in the block tests.

[Select a representative by signature](ModularArithmetic/MatrixTuples/PackedSignatureOwner.lean). It has the
requested signature and a second selection fixes it.
Each signature present has exactly one such representative.

For m ≥ 1, p-integral coefficients and a central weight on
units modulo p⁵ᵃ⁺¹, [restrict a record to one signature](ModularArithmetic/MatrixTuples/ColumnSignatureRecord.lean)
modulo p⁴ᵃ⁺¹. Its value at X is C times the restricted unit
sum, with singular codes contributing zero.

[Index the shear pieces](ModularArithmetic/MatrixTuples/PackedPieceIndex.lean) by their frame and two diagonal
residues. A single search bound depending only on p, a and m
works for every polynomial and every matrix.

For a p-integral family at the required depth, [check the scaled projector test](ModularArithmetic/MatrixTuples/PackedSplitTable.lean)
only at the chosen representatives. Every row then has a
trace split using its representative’s polynomial.

Reserve one block per family row. Use quotient and
remainder to [recover the row and piece index](ModularArithmetic/MatrixTuples/PackedSplitAddress.lean).
Mark only representative rows and indices that survive
decoding and re-encoding unchanged.

From a split table and a central weight on units modulo
p⁵ᵃ⁺¹, [build a valid list of records](ModularArithmetic/MatrixTuples/ColumnSplitRecords.lean) for m ≥ 1.
All positions use the polynomial of the representative.
Only marked positions receive the coefficient C.

A matrix [matches at most one position](ModularArithmetic/MatrixTuples/PackedSplitDisjoint.lean). Its signature
determines the representative and its shear piece determines
the frame and both diagonal residues.

For a split table at the required depth, [every family matrix has a match](ModularArithmetic/MatrixTuples/PackedSplitCover.lean).
Use the representative’s row and the shear piece selected
on the original matrix.

For prime p and m ≥ 1, [evaluate the list at X](ModularArithmetic/MatrixTuples/ColumnSplitSum.lean) by summing
the coefficients times the corresponding unit sums over
all positions. This identity holds for arbitrary weights.

For one record at X, [sum over matrix codes at the piece modulus](ModularArithmetic/MatrixTuples/ColumnChartPoint.lean).
Each code passing the chart test contributes its weight times
the coefficient C. The test already checks the record mark.

For a matrix K matching an in-range row of a split table,
[read the term at its piece code](ModularArithmetic/MatrixTuples/ColumnSplitMember.lean) at the residue of K
modulo p. The coefficient is C and the inner summand is
the original unit value at that code.

For prime q, d ≥ 1, p ≥ 2, j < f and valid outer indices,
take a split table and a central weight on units modulo q⁵ᵃ⁺¹.
If the split sum at W(v)⁻¹ approximates the fixed trace
difference at every local rank v within the computed
tolerance, [the shifted section lies in the row space](ModularArithmetic/MatrixTuples/ColumnSplitApproximation.lean)
of the radical Gram matrix.

For k ≥ 1, suppose p-integral maps preserve the chosen columns
of their local frames modulo pᵏ. Then GF ≡ I and KG ≡ GL give
[exact packed equations](ModularArithmetic/MatrixTuples/PackedBlockTransport.lean)
for the corresponding diagonal blocks, which can be rectangular.

Let P = hq with P, q ≥ 2 and suppose LW = W′L and TQ = QT′
modulo P. Apply the [map Z ↦ LZQ](ModularArithmetic/MatrixTuples/PackedThroughMaps.lean)
to a solution modulo P and reduce L and Q modulo q to transform
its label. Multiplication by h removes any ambiguity in the lift,
so the pair [remains a valid move](ModularArithmetic/MatrixTuples/PackedShearMoveTransport.lean).

Suppose LW = W′L and TQ = QT′ modulo P ≥ 2, with two-sided
inverses for L and Q. The [homogeneous counts](ModularArithmetic/MatrixTuples/PackedHomTransport.lean)
agree, and the inverse identities force matching dimensions.
Thus the [product of the label count and homogeneous count](ModularArithmetic/MatrixTuples/PackedShearDegree.lean)
is unchanged at any label base q.

Let k ≥ 1 and transport a packed word z by w = LzQ modulo pᵏ
using the blocks L = YFB and Q = UGZ of maps preserving the
chosen columns. The [lift of −w](ModularArithmetic/MatrixTuples/PackedTransportLift.lean)
satisfies X lift(−w) V + F B lift(z) U G ≡ 0 modulo pᵏ.

For k ≥ 1, let F and G be inverse maps modulo pᵏ, with KG ≡ GL
and all four maps preserving the chosen columns. The
[comparison of packed actions](ModularArithmetic/MatrixTuples/PackedFrameComparison.lean)
uses the top block of F on the left and the bottom block of G
on the right. It preserves shear degree for every base q and
transports moves when pᵏ = hq with q ≥ 2.

For M = hq with q ≥ 2, [reversal in the second frame](ModularArithmetic/MatrixTuples/PackedFrameReversal.lean)
negates the transported label modulo q and the transported solution
modulo M. Applying the same rule with the inverse blocks recovers
both original words.

Suppose F and G preserve the chosen columns at precision 2a + 1
and GF ≡ I modulo pᵃ⁺¹. For a word and its reverse, the
[new changes of basis](ModularArithmetic/MatrixTuples/PackedReverseBases.lean) agree with F
and G modulo p. The two packed blocks for the return move are
unchanged at the full word modulus pᵃ⁺¹.

An [edge between shear frames](ModularArithmetic/MatrixTuples/PackedFrameEdge.lean) identifies
the result of a move with the chosen target by an exact change of
coordinates. The two frames have the same number of indexed moves.
The [return edge](ModularArithmetic/MatrixTuples/PackedEdgeReversal.lean) uses the negated
transported pair. Reversal with its own transition blocks recovers
the original label and solution exactly.

For two shear frames with e ≥ 2a and a pair of cleared arrows,
a [move with p-integral changes of basis](ModularArithmetic/MatrixTuples/PackedArrowMove.lean)
gives equal numbers of indexed moves at both ends.
The [blocks for reversal](ModularArithmetic/MatrixTuples/PackedArrowBlocks.lean) depend only
on the frames and the arrows. [Swapping the arrows](ModularArithmetic/MatrixTuples/PackedArrowReversal.lean)
gives a return move, and reversing twice recovers the original
label and solution.

For prime p, [reverse an indexed move](ModularArithmetic/MatrixTuples/PackedArrowEnumeration.lean) by reading its label
and solution, reversing both and encoding them in the other
frame. The result passes the test with the arrows exchanged.
A second reversal recovers the source index.

[Track the marks](ModularArithmetic/MatrixTuples/PackedIndexedMark.lean) of both changes of basis modulo p at the
decoded move. Reversing the move exchanges these two marks.

[Keep the original matrix pair](ModularArithmetic/MatrixTuples/PackedMarkedCode.lean) as a decoration while using
local readings to compute the reverse move. The two frames have
equal degrees, and the return recovers both the move index and
the exact decoration.

[Decide the marked code predicate](ModularArithmetic/MatrixTuples/PackedMarkedBit.lean) by a bit test. It checks
the stored matrix pair, the local arrows, the decoded move
and both marks for the chosen reader.

[Test a marked list](ModularArithmetic/MatrixTuples/PackedMarkedList.lean) with a frame at each vertex and marks
for each ordered pair. The outside tests on the original
codes exchange places on reversal, preserving their product.

For prime p and e ≥ 2a, two shear frames suffice to
[reverse a retained decoration](ModularArithmetic/MatrixTuples/PackedMarkedTurns.lean). The local bit supplies
the arrow relations and the outside product stays nonzero.

[Obtain reversal for the count table](ModularArithmetic/MatrixTuples/PackedMarkedReversal.lean) from the frame at each
vertex. Every nonzero count supplies a retained decoration
and implies equality of the endpoint degrees.

### Row membership for sums of radical contributions

[Every translated radical sum](ModularArithmetic/MatrixTuples/ColumnRadicalTestRows.lean)
has rows in the space of `radicalGram`. At a fixed position j,
[`rows_of_radical_contributions`](ModularArithmetic/MatrixTuples/ColumnRadicalContributions.lean)
combines terms using different proper widths and translates at that
position. The ordinary trace differences still need a decomposition
of this form.

### One weighted trace comparison per section

Hold the prefix and tail fixed. The [column H of trace differences](ModularArithmetic/MatrixTuples/ColumnSlotTraceGap.lean)
records the signed trace at each value of the marked slot.

For q,p ≥ 2 and valid indices, [the shifted section equals Hᵀ](ModularArithmetic/MatrixTuples/ColumnSlotTraceRows.lean).

Let R be the radical Gram matrix and P = I − R⁻R.
The [weights W = PPᵀH](ModularArithmetic/MatrixTuples/ColumnRadicalKernel.lean) satisfy RW = 0. Every translated
radical sum of width 1 ≤ b < d also kills W.

Weight both families of slot actions by this same W.
[One equality of weighted product traces](ModularArithmetic/MatrixTuples/ColumnSlotKernelTest.lean) suffices to put
the section in the row space of R.

For q,p ≥ 2, [obtain all tensor slot row conditions](ModularArithmetic/MatrixTuples/ColumnSlotKernelSections.lean) by
proving this equality at each slot, prefix and tail.
The weights may change from one section to the next.

For prime q, d ≥ 1 and b ≤ d, [compute the translated sum at row x](ModularArithmetic/MatrixTuples/ColumnRadicalWeightSum.lean)
by adding W(g⁻¹u(U)⁻¹x) once per radical parameter U.

For the computed weights W, [all these sums vanish](ModularArithmetic/MatrixTuples/ColumnRadicalWeightCancellation.lean)
for every proper width 1 ≤ b < d.

To [obtain the marked comparison from paired generators](ModularArithmetic/MatrixTuples/ColumnSlotCommonWeights.lean),
expand both products using the same coefficients. Compare
each generator pair against the slot actions for every
weight column with vanishing proper radical sums.

For prime q, d ≥ 1, p ≥ 2 and valid slot data, [reuse two multiplication tables for all powers](ModularArithmetic/MatrixTuples/ColumnSlotMixedMoments.lean).
The tables describe right multiplication by A,B and T,S
on the two generator families. Keep the generator comparison
and use common expansion coefficients for T and S, each
commuting with its regular action. This covers AⁱTʲ and
BⁱSʲ for every i ≥ 0 and j ≥ 1.

On selected coordinates, [compare paired generator traces](ModularArithmetic/MatrixTuples/ColumnSlotWeightTests.lean)
after weighting and then compressing the slot actions.
Use each common weight column with zero sums over all
translates of proper radicals.

Each [model on a summand](ModularArithmetic/MatrixTuples/ColumnSlotModel.lean) needs LB = I, an invertible
metric, tables for A, its adjoint and T, and an expansion
of T. Require BTL to commute with the regular action.

Take prime q, d ≥ 1 and p ≥ 2. With shared tables and final
expansion coefficients, the generator tests at a valid section
[give its marked comparison](ModularArithmetic/MatrixTuples/ColumnSlotModelProduct.lean) for all degrees and powers
with positive second exponent.

The [family of tests over all slots, prefixes and tails](ModularArithmetic/MatrixTuples/ColumnSlotFamilyTests.lean)
is fixed before choosing the degree and exponents.

These data give [the shifted generator rows through any degree k](ModularArithmetic/MatrixTuples/ColumnSlotGeneratorRows.lean).
For combined dimension m the first exponent runs from
0 to 2m⁴ and the second from 1 to m².

On a regular span with q,p ≥ 2, [build the model](ModularArithmetic/MatrixTuples/ColumnSlotSpanModel.lean) from
the three tables, the expansion of T and commutation of T
with the span action. The span supplies the left inverse
and the invertible metric.

### Weighted radical rows

[Read an entry of a translated radical sum](ModularArithmetic/MatrixTuples/ColumnRadicalTranslateEntries.lean)
as the count of parameters satisfying `u(U)⁻¹ x = g y`.
Under `P(W) = 0` and `DP(T) = hI`, [factor the shear count out of the
matrix sum](ModularArithmetic/MatrixTuples/PackedShearMatrixSum.lean).
Then [`shearTranslate_rows`](ModularArithmetic/MatrixTuples/ColumnShearTestRows.lean)
places the weighted rows in the same radical Gram space at every
proper width.

For k ≥ 1, [lift a shear label to X](ModularArithmetic/MatrixTuples/PackedRationalShear.lean)
and solve WZ + HWX ≡ ZT modulo pᵏ. For p-integral W and T,
solvability for all scaled rectangular targets gives
[the homogeneous count at every label](ModularArithmetic/MatrixTuples/PackedResponseCounts.lean).
With the scaled projector bounds and ambient responses for a common H,
[the Smith cut and its compressed actions](ModularArithmetic/MatrixTuples/ColumnSmithShear.lean)
give the radical Gram row test for each in-range translate.

Take a symmetric matrix E of move weights and contributions F.
Suppose each row of EF factors through a shear translate acting at
the same tensor position, with proper width, an in-range frame and
constant shear counts. The width and frame may vary by row. For W = EZ,
[`ShearMoves.weighted_rows`](ModularArithmetic/MatrixTuples/ColumnReversibleShears.lean) puts the rows
of WᵀF in the radical Gram row space at that position.

For one source, [derive the outgoing factorization](ModularArithmetic/MatrixTuples/ColumnShearCountFactors.lean)
by grouping its row of E by residue labels. Each group must sum
as many count rows as the homogeneous Sylvester count. After
multiplication by F each count row gives the source weight row
acted on by the label shear and then the frame at that position.

The [same list of count rows](ModularArithmetic/MatrixTuples/ColumnShearCountRows.lean)
can serve both tests. Normalize the whole list for W = EZ and
check the outgoing test on its blocks. The number of labels and
the block length may vary by source.

For each slot, give these normalized counts, a bijection
reversing decorated moves and D = WᵀF. Then
[`TraceReaders.rows`](ModularArithmetic/MatrixTuples/ColumnShearTrace.lean) puts D in the radical Gram row space
at every slot. Each slot can use its own presentation of D.

To [test the raw rows](ModularArithmetic/MatrixTuples/ColumnShearTransport.lean), check the shear and frame action at
every supported endpoint. With balanced counts and a bijection
reversing decorated moves, the trace identity D = WᵀF gives the
test at that slot for F obtained by dividing the raw rows by
their ordinary counts.

[Test each summand at every slot](ModularArithmetic/MatrixTuples/ColumnShearPresentation.lean) assuming a finite
presentation exists for each such pair. The readers stay
fixed, while the counts, weights and raw values can vary.
Each presentation must include the trace identity.

[Cancel a common column](ModularArithmetic/MatrixTuples/ColumnShearExpansion.lean) in two shifted expansions. For each
exponent pair, use one column for all slots and a separate list
on each side. Each term needs a presentation at every slot.

Form the symmetrized powers in the cut metrics before extending
the factors to the regular spaces. For combined cut dimension m,
[test the generators](ModularArithmetic/MatrixTuples/ColumnShearGenerators.lean) using expansions for powers 0 through
2m⁴ of the first factor and 1 through m² of the second.

## Incidence with a coordinate line

[Count fibers of a frame](ModularArithmetic/MatrixTuples/FrameFiberCount.lean)
to [prescribe values of linear forms](ModularArithmetic/MatrixTuples/FrameLineCounts.lean).
A [two-column retraction](ModularArithmetic/MatrixTuples/FrameLineRetraction.lean)
gives the [count off the line](ModularArithmetic/MatrixTuples/FrameLineIncidence.lean).
[Count columns for each row](ModularArithmetic/MatrixTuples/FrameRowIncidence.lean)
to get the [total incidence](ModularArithmetic/MatrixTuples/FrameIncidenceTotal.lean).
Over a prime field, [deviations from the mean](ModularArithmetic/MatrixTuples/FrameLineSupport.lean)
occur only on the line. This gives a [weighted formula](ModularArithmetic/MatrixTuples/FrameWeightedIncidence.lean)
for weights constant on its nonzero vectors and zero at the origin.

[Group the forms by intermediate vertex](ModularArithmetic/MatrixTuples/FramePathCount.lean)
and use the [destination indicator](ModularArithmetic/MatrixTuples/FrameLineDestinations.lean)
in the [sum over forms](ModularArithmetic/MatrixTuples/FrameIncidenceRows.lean).
The [row shear](ModularArithmetic/MatrixTuples/FrameRowShear.lean)
[permutes vectors](ModularArithmetic/MatrixTuples/PackedLeftPermutation.lean)
to [transport return counts](ModularArithmetic/MatrixTuples/FrameSliceTransport.lean).
This gives a [two-step count](ModularArithmetic/MatrixTuples/FramePathChart.lean)
under pointwise agreement on each slice. [Sum over all destinations](ModularArithmetic/MatrixTuples/FrameChartMass.lean)
to count forward moves, return moves and nonzero chart vectors.

[Tabulate forward, return and chart counts](ModularArithmetic/MatrixTuples/FramePathMatrices.lean)
and [normalize the product](ModularArithmetic/MatrixTuples/FrameLineShift.lean).
[Find a vector reaching each destination in the support](ModularArithmetic/MatrixTuples/FrameChartSupport.lean).
When [changes of coordinates preserve destinations](ModularArithmetic/MatrixTuples/FrameChartTransport.lean)
at these vertices, bounded charts yield an [idempotent mean](ModularArithmetic/MatrixTuples/FrameChartMean.lean).
With the path conditions and balanced counts in a positive metric, this
gives an [orthogonal mean and a cut for a commuting self-adjoint operator](ModularArithmetic/MatrixTuples/FrameLineCut.lean).

[Match individual return and forward moves](ModularArithmetic/MatrixTuples/FrameEdgeMatch.lean)
with stabilizer labels at their destinations. Given these bijections and
positive stabilizer sizes, [derive balance for the inverse stabilizer metric](ModularArithmetic/MatrixTuples/FrameStabilizerCut.lean)
and apply the line cut under the path, chart and operator hypotheses.

When chart moves stay in one class and reach a chosen representative,
[compare the two count rows](ModularArithmetic/MatrixTuples/FrameChartClasses.lean)
by chart transport. [Read the mean at representatives](ModularArithmetic/MatrixTuples/FrameChartRetraction.lean)
to retract onto class functions. Pulling back again gives the line mean.

Each vertex [reaches itself](ModularArithmetic/MatrixTuples/FrameChartHits.lean)
along the coordinate line. With compatible paths and charts, the
[support relation](ModularArithmetic/MatrixTuples/FrameChartRelation.lean)
determines [class numbers and representatives](ModularArithmetic/MatrixTuples/FrameChartQuotient.lean).
Use the [computed inclusion and retraction](ModularArithmetic/MatrixTuples/FrameCanonicalMean.lean)
to [lift a coarse power test](ModularArithmetic/MatrixTuples/FrameChartPowerLift.lean)
given the cut and mark laws and the two compressed matrix identities.

For compatible charts with positive stabilizer sizes and labelled
reversals, [build a generator cut](ModularArithmetic/MatrixTuples/FrameGeneratorCut.lean)
when K commutes with the forward and return operators. On the computed
quotient, the generator and mark each require one compression identity.

## Scalar shifts of words of line operators

[Pass intertwining and inverse identities to powers](ModularArithmetic/MatrixTuples/PackedPowerIntertwine.lean).
A [nonzero intertwiner](ModularArithmetic/MatrixTuples/PackedPowerObstruction.lean)
to or from an invertible action rules out nilpotence. For an operator
killing a nonzero line and acting invertibly on a nonzero quotient,
[use the line](ModularArithmetic/MatrixTuples/PackedScalarLine.lean)
for a nonzero scalar shift over a prime field and the quotient for
[the zero shift](ModularArithmetic/MatrixTuples/PackedLinePowers.lean).

[Compose the two actions](ModularArithmetic/MatrixTuples/PackedLineFlag.lean)
on the [first coordinate line and tail quotient](ModularArithmetic/MatrixTuples/PackedTriangularFlag.lean)
along a [nonempty word of varying factors](ModularArithmetic/MatrixTuples/PackedLineWord.lean).
In prime dimension n, [exclude H(C)ʲ = 0](ModularArithmetic/MatrixTuples/PackedPrimeAnnihilator.lean)
for the resulting reduced matrix C when H is monic, j ≥ 2 and j deg H = n.

Reduction to a divisor preserves [sums and scalar matrices](ModularArithmetic/MatrixTuples/PackedReductionSum.lean).
Use [scalar residues](ModularArithmetic/MatrixTuples/PackedScalarResidue.lean)
to [reduce polynomial evaluations and powers](ModularArithmetic/MatrixTuples/PackedHornerReduction.lean).
[Restrict to a split invariant frame](ModularArithmetic/MatrixTuples/PackedHornerIntertwine.lean)
where the reduced action is the line word above. The
[prime-dimensional obstruction](ModularArithmetic/MatrixTuples/PackedReducedLineWord.lean)
then excludes the annihilating power at the original finite modulus Q.

For raising steps along a coordinate line, [reduce the product](ModularArithmetic/MatrixTuples/PackedWordReduction.lean)
using [individual tests](ModularArithmetic/MatrixTuples/FrameRaisedReduction.lean).
Each [inverse row update times the deletion](ModularArithmetic/MatrixTuples/FrameRaisingResidue.lean)
equals I − VUᵣ. The [word](ModularArithmetic/MatrixTuples/PackedResidualWord.lean)
retains only the last normalized row. A [row killing V](ModularArithmetic/MatrixTuples/PackedResidualRight.lean)
reads the [powers](ModularArithmetic/MatrixTuples/PackedResidualPowers.lean)
after multiplication by an invertible B preserving the line modulo p.
The [scalar shift test](ModularArithmetic/MatrixTuples/PackedResidualShift.lean)
uses [a second coordinate](ModularArithmetic/MatrixTuples/FrameRaisedWord.lean)
in place of a quotient basis. With BR = I modulo Q, the
[prime-dimensional obstruction](ModularArithmetic/MatrixTuples/FrameRaisedAnnihilator.lean)
holds at Q.

[Scale a coordinate line](ModularArithmetic/MatrixTuples/PackedFrameScale.lean)
by p using Δ. Reduction to a divisor p of Q preserves
[differences](ModularArithmetic/MatrixTuples/PackedResidualReduction.lean)
and [deletes the scaled line](ModularArithmetic/MatrixTuples/PackedFrameScaleReduction.lean).
[Lift each normalized row](ModularArithmetic/MatrixTuples/FrameRowLift.lean)
and [invert its shear](ModularArithmetic/MatrixTuples/FrameShearLift.lean).
Multiplying this inverse by Δ constructs a
[raising step](ModularArithmetic/MatrixTuples/FrameRaisingLift.lean),
so the [whole path](ModularArithmetic/MatrixTuples/FrameLiftedPath.lean)
requires only the bounded normalized rows.
The [square ΔB = CΔ](ModularArithmetic/MatrixTuples/PackedResidualIntertwine.lean)
modulo Q implies line preservation modulo p. With BR = I modulo Q,
the [obstruction](ModularArithmetic/MatrixTuples/FrameLiftedObstruction.lean)
applies to this path times B under the same degree and dimension conditions.

For [one tensor slot](ModularArithmetic/MatrixTuples/ColumnShiftedRadicals.lean),
expand each shifted column around any common column using independent
lists of weighted rows. [Check each list](ModularArithmetic/MatrixTuples/ColumnShearFamily.lean)
by scalar sum identities and the bounds, matrix identities and shear
factorization for each term. [Pairing the expansions at every slot](ModularArithmetic/MatrixTuples/ColumnPairedExpansions.lean)
gives the shifted row test for a pair of products.

[Pack the entries](ModularArithmetic/MatrixTuples/PackedRationalEntries.lean) of p-integral
rational matrices modulo pᵏ. This preserves [zero and sums](ModularArithmetic/MatrixTuples/PackedRationalSum.lean),
[rectangular products](ModularArithmetic/MatrixTuples/PackedRationalProduct.lean) and
[scalar matrices](ModularArithmetic/MatrixTuples/PackedRationalScalar.lean) for k ≥ 1.
The [residues agree at lower precision](ModularArithmetic/MatrixTuples/PackedRationalPrecision.lean).
[Reduce each Horner prefix](ModularArithmetic/MatrixTuples/PackedRationalHorner.lean)
by packing the argument and reducing the coefficients.
[Reduce a monic annihilator](ModularArithmetic/MatrixTuples/PackedRationalCharacteristic.lean)
with p-integral coefficients. In particular, the reduced characteristic
polynomial annihilates the packed matrix modulo pᵏ.

At positive precision, a p-integral inverse pair G, H gives a
[change of basis on finite matrix codes](ModularArithmetic/MatrixTuples/PackedLocalConjugation.lean). For p-integral A,
conjugating its code produces the code of GAH, and exchanging
G and H recovers the code of A.

If P⁻¹KP is p-integral for P = BC + pᵃDU, record a + k
digits of P⁻¹KP. Lifting this code and undoing the scaling
[recovers K modulo pᵏ](ModularArithmetic/MatrixTuples/PackedScaledResidue.lean). Reading the sample of any in-range
code in the scaled frame returns that code exactly.

For any modulus q ≥ 2 and change of basis G, H,
[conjugation permutes all square matrix codes](ModularArithmetic/MatrixTuples/PackedConjugationPermutation.lean).
Interchanging G and H gives the inverse permutation.

For modulus p ≥ 2, [find the least packed conjugate](ModularArithmetic/MatrixTuples/PackedOrbitMinimum.lean)
by testing all square matrix codes. Use the identity for any code
that fails the basis test.

For any table, [read its value at the least conjugate](ModularArithmetic/MatrixTuples/PackedOrbitWeight.lean).
Changing basis preserves the minimum, so the resulting weight
is central on the units.

Suppose V preserves the identity and multiplication on both
sides by G. If O commutes with V(G), [conjugation by G preserves the weight](ModularArithmetic/MatrixTuples/PackedUnitTrace.lean)
tr(O V(j)) for every in-range code j, including singular matrices.

For m = b + r and in-range blocks modulo q ≥ 2, BC + DU = I
gives the basis K formed by joining B and D. Its inverse stacks
C over U. [Conjugating the standard block shear](ModularArithmetic/MatrixTuples/PackedBlockShearConjugation.lean) by K gives
I + (BR)U for every b × r label R in range.

For a local plane at prime p with m = b + r, [packing the four blocks](ModularArithmetic/MatrixTuples/PackedPlaneBasis.lean)
gives this basis and inverse modulo pᵗ at every t ≥ 1.

If Z lifts R modulo p, [reducing I + (BZ)U modulo p](ModularArithmetic/MatrixTuples/PackedFrameLabel.lean) gives
the conjugate by K of the standard block shear with label R.

[Reduce inverses and powers](ModularArithmetic/MatrixTuples/PackedRationalUnits.lean)
to [test scalar translates modulo p](ModularArithmetic/MatrixTuples/PackedRationalTranslation.lean).
A [compatible raising path](ModularArithmetic/MatrixTuples/FrameRationalPath.lean)
at any positive precision rules out nilpotent p-integral translates
of the rational matrix in every dimension m ≥ 2.

In prime dimension the same path hypotheses
[exclude proper monic powers of the characteristic polynomial](ModularArithmetic/MatrixTuples/FrameCharacteristicPower.lean).
Such a power would force a nilpotent translate by a p-integral scalar.

With a [projection after clearing denominators](ModularArithmetic/MatrixTuples/PackedClearedProjection.lean),
let b be the clearing exponent at p and m ≥ 2 the quotient dimension.
[Scale the kth power](ModularArithmetic/MatrixTuples/PackedScaledPower.lean),
[pass to a quotient](ModularArithmetic/MatrixTuples/PackedScaledQuotient.lean) with HJ = p^ℓ I and
[cancel p^(ℓ + bk)](ModularArithmetic/MatrixTuples/PackedPowerCancellation.lean) at precision 1 + ℓ + bk.
If the quotient reduces to
[rW + sI with at least one nonzero coefficient modulo p](ModularArithmetic/MatrixTuples/FramePrimitiveShift.lean),
the [lifted path test for W](ModularArithmetic/MatrixTuples/FramePrimitivePath.lean)
then [excludes vanishing of the original power](ModularArithmetic/MatrixTuples/FrameProjectedPower.lean).

For p-integral matrices, [identify congruence with equality of residues](ModularArithmetic/MatrixTuples/PackedRationalAgreement.lean)
and [reduce the section and stability equations](ModularArithmetic/MatrixTuples/PackedRationalCompression.lean).
The [quotient action](ModularArithmetic/MatrixTuples/PackedCompression.lean) comes from
[evaluating each block](ModularArithmetic/MatrixTuples/PackedRegularReader.lean).
[Transport the action](ModularArithmetic/MatrixTuples/PackedCompressionBasis.lean) to
[construct the cleared projection](ModularArithmetic/MatrixTuples/PackedEvaluationProjection.lean)
and [exclude the determinant grid with a primitive path](ModularArithmetic/MatrixTuples/FrameEvaluationPower.lean).

Use [natural scaling](ModularArithmetic/MatrixTuples/PackedRationalScaling.lean) and
[packing of intertwining relations](ModularArithmetic/MatrixTuples/PackedRationalIntertwining.lean)
to [compare the original local action](ModularArithmetic/MatrixTuples/PackedEvaluationReading.lean).
A [path modulo p](ModularArithmetic/MatrixTuples/FrameResidualReading.lean) then suffices for the
[field power test](ModularArithmetic/MatrixTuples/FrameRationalPowerGrid.lean).

For p-integral matrices, [evaluation preserves multiplication](ModularArithmetic/MatrixTuples/PackedEvaluationProduct.lean)
modulo pᵏ for k ≥ 1 when the left factor has blocks in the algebra.

For any p-integral right factor D, [evaluate KʲD](ModularArithmetic/MatrixTuples/PackedEvaluationPowers.lean)
as ev(K)ʲ ev(D) modulo pᵏ under the same hypotheses on K.
When ev(D) ≡ sI, this gives the monomial s ev(K)ʲ.

For a p-integral block matrix T of size r = mh and a p-integral
m × m matrix Z, [deduce χ_T(Z) ≡ 0 modulo pᵏ from power traces](ModularArithmetic/MatrixTuples/PackedEvaluationAnnihilator.lean).
Match the first r traces of powers of Z and ev(T) modulo p^(k + r²)
at a unit basis eigenrow of positive precision at least k + r².

For a p-integral scaled coefficient column, [read one block at a time](ModularArithmetic/MatrixTuples/PackedReadingStep.lean).
Transfer the lowest remaining monomial of the weighted Horner prefix
to the sum of evaluated lower terms, preserving the total modulo pᵏ.

For p-integral s and sC, [evaluate the scaled monic block polynomial](ModularArithmetic/MatrixTuples/PackedMonicReading.lean)
modulo pᵏ by scalar Horner evaluation at ev(K). The leading coefficient
is s and the lower coefficients come from the blocks of sC.

For a p-integral block matrix A over a commutative rational algebra
and a unit basis eigenrow at precision k ≥ 1,
[evaluate a polynomial before or after applying the row](ModularArithmetic/MatrixTuples/PackedHornerEvaluation.lean).
For p-integral coefficients both orders agree modulo pᵏ.

Take b ≥ 1 with bA p-integral and let U match the first mh power traces
of bA. From ev(bA) and the polynomial from U, [recover ev(p^a P)](ModularArithmetic/MatrixTuples/PackedStableEvaluation.lean)
modulo pᵏ for the Fitting projector P of A. The lower bound on a
depends on p, U and mh, independently of k.

An [exact field quotient](ModularArithmetic/MatrixTuples/FrameLocalRepresentative.lean) with
p-integral evaluation and the required path modulo p suffices for
the grid test with a normalized row at the specified precision.

At a normalized eigenrow of precision s ≥ 1, evaluation carries
[products equal to scalar matrices and intertwining equations](ModularArithmetic/MatrixTuples/PackedArrowEvaluation.lean)
ST = cI and AS = SP to the corresponding congruences modulo pˢ.
The factors are p-integral and A and S have blocks in the algebra.

For KS = SJ, put X = ev(pᵃS) after clearing S by pᵃ. If K and J
have local representatives V and W after clearing by p^ℓ, then
[VX ≡ XW](ModularArithmetic/MatrixTuples/PackedEvaluatedIntertwiners.lean) costs ℓ digits of precision.
For two resolved actions with the same splitting code, clear the
projectors by pᵉ and the inverse T of S by pᵃ. A normalized eigenrow
of positive precision s ≥ ℓ + 2e + k then gives
[a pair of local arrows](ModularArithmetic/MatrixTuples/PackedEvaluatedArrowPair.lean) at precision 2e + k.

Fix a resolved splitting of an algebra-linear action K and a prime p.
Let c = pᵉ clear its projector P and d = p^ℓ clear K. At a normalized
eigenrow of precision ℓ + 2(2e + k) for k ≥ 1, the
[evaluated projector A = ev(cP)](ModularArithmetic/MatrixTuples/PackedEvaluationScale.lean)
satisfies A² ≡ cA. For p-integral X,
[evaluate the label as AX(cI − A)](ModularArithmetic/MatrixTuples/PackedEvaluationLabel.lean)
and [transfer the cleared equation](ModularArithmetic/MatrixTuples/PackedEvaluationSylvester.lean)
at that precision. If ev(dK) ≡ dV there, then
[one multiplier supplies responses](ModularArithmetic/MatrixTuples/PackedEvaluationResponse.lean)
for A and V for every p-integral square X.

Over a field choose e at least `splitCost` for P. Then
[ev(cP) differs from both zero and cI](ModularArithmetic/MatrixTuples/PackedProjectorVisibility.lean)
at precision 2e + k. For p-integral V satisfying the congruence above,
[`evaluation_shear_rows`](ModularArithmetic/MatrixTuples/ColumnEvaluationShear.lean)
places the weighted rows in the radical Gram row space for every
in-range translate, with one Smith cut and one multiplier.

For a resolved field summand with splitting cost at most a,
let b = 4a + 1. With a unit basis eigenrow at precision at least
2b, [choose a shear candidate from a polynomial value](ModularArithmetic/MatrixTuples/PackedLocalProjectorChoice.lean)
that agrees with the scaled evaluation modulo p^b.

For a resolved field summand, [select a shear candidate from the cleared block polynomial](ModularArithmetic/MatrixTuples/PackedResolvedEvaluation.lean)
using a representative U matching the first mh power traces of its
cleared value. Take a ≥ m large enough to cover the coefficient clearing
depth computed from U. The rank argument gives the choice at row
precision at least 2(4a + 1).

With k = 4a + 1, [use the representative A’s test on a local matrix Y](ModularArithmetic/MatrixTuples/PackedScalarReading.lean).
Let B be a listed matrix matching A’s signature. Check Y against
B’s signature and use A’s relation t on B. The characteristic
polynomial of that cleared value must vanish modulo p^(2k) at
the scalar polynomial of t evaluated on Y.

Let s = 2k + (mh)². For p-integral B and Y, [derive this relation from power traces](ModularArithmetic/MatrixTuples/PackedScalarRelationDepth.lean)
by matching the first m + a traces of powers of Y and ev(B)
modulo pˢ. Use row precision at least s and require
m + a ≥ (mh + 1)(deg(t) + 1).

Put k = 4a + 1. With U p-integral and row precision at least k,
[test a p-integral local matrix Z](ModularArithmetic/MatrixTuples/PackedLocalTraceTest.lean).
The characteristic polynomial of U must vanish at Z modulo p^(2k).
After applying the scaled stable polynomial, compare the trace at Z
with the trace at the evaluated cleared value modulo pᵏ.

For p-integral A, B, F and G with G(A) ≡ B modulo p^(4a + 1),
[transfer a successful test by F on B to A](ModularArithmetic/MatrixTuples/PackedComposedChoice.lean) by composition.
For degree bounds d and e on F and G, choose D ≥ (d + 1)(e + 1)
with the matrix size at most D + 1.

When G(V) agrees with the evaluation of the cleared block polynomial
modulo p^(4a + 1), [test the original local matrix V](ModularArithmetic/MatrixTuples/PackedResolvedTest.lean)
by composing G with the stable projector polynomial from U,
using the same bounds on a and the row precision.

For p-integral V, Y and G, [apply the same scalar test to Y](ModularArithmetic/MatrixTuples/PackedScalarTransfer.lean)
when its first D power traces agree with those of V modulo pᵏ
and the characteristic polynomial of U vanishes at G(Y) modulo
p^(2k). For degree bound e on G take D ≥ mh(e + 1) and m ≤ D + 1.

For a fixed monic block polynomial of degree d, [recover the power traces of its cleared values](ModularArithmetic/MatrixTuples/PackedRelationTraces.lean)
through exponent mh from matching signatures of the evaluated inputs.
Take the precision from the pair of cleared values and use a signature
length N with m ≤ N + 1 and (mh + 1)(d + 1) ≤ N.

If p splits at every precision and T(Aʲ) = T(Bʲ) for 1 ≤ j ≤ N,
[recover the same cleared power traces](ModularArithmetic/MatrixTuples/PackedBlockRelationTraces.lean) using an auxiliary
eigenrow at the required precision for the pair. The local test
can keep its original precision.

For matching signatures of length m + a modulo p^(4a + 1),
[reuse the representative’s test coefficients](ModularArithmetic/MatrixTuples/PackedSharedReading.lean) on a second matrix.
Take a ≥ m. Check the coefficient depth on the representative
and the separation depth on the pair. The row must have precision
at least 2(4a + 1).

[Choose one depth for a finite family](ModularArithmetic/MatrixTuples/PackedSharedDepth.lean) by taking the
maximum over all ordered pairs. For each pair, start with m and
use the first member’s relation to compute the coefficient depth,
the separation depth for the pair and the required signature length.

At each matrix, [check the test selected by its signature](ModularArithmetic/MatrixTuples/PackedAcceptedTable.lean).
Integrality of the matrix and coefficients together with a successful
shear choice gives the record integrality and coverage conditions.

[Evaluate the family at one row and record the tests](ModularArithmetic/MatrixTuples/PackedSharedRecords.lean).
All tests use degree bound m + a. The parameters for each test
come from its representative and relation.

Given a resolved relation for every p-integral block action,
[keep the first test for each evaluated signature](ModularArithmetic/MatrixTuples/PackedResolvedFamily.lean).
The shared depth supplies m ≤ a for every representative and row
pair. At that depth or higher the table passes every row check
when mh ≥ 1 and the row precision is at least 2(4a + 1).

At the same shared depth and row precision, [count a local matrix Y once](ModularArithmetic/MatrixTuples/PackedScalarCoverage.lean)
without lifting it to a block matrix. Require Y to be p-integral
and invertible modulo p. Match the first m + a power traces to
a listed evaluation modulo p^(4a + 1). Check the characteristic
relation above at twice that precision, using the first
representative of the matching signature.

With row precision at least s = 2(4a + 1) + (mh)²,
[use one signature match modulo pˢ](ModularArithmetic/MatrixTuples/PackedScalarMatch.lean).
For a p-integral Y invertible modulo p, matching the first
m + a power traces of a listed evaluation now suffices for
split count one. The match implies the characteristic relation.

To [certify a code modulo p^(6a + 1)](ModularArithmetic/MatrixTuples/PackedScalarWitness.lean), find one such Y
with that code. The code uses 6a + 1 digits per entry, while
the signature comparison uses s digits per trace.

To [search the listed signatures](ModularArithmetic/MatrixTuples/PackedHighKey.lean),
use the first m + a power traces modulo pˢ as a key. A successful
test returns a matching row even when several rows share the key.

To [filter signed weights](ModularArithmetic/MatrixTuples/PackedListedWeights.lean), lift each index to a matrix
modulo pˢ. Keep the weight once if the matrix is invertible
modulo p and has a listed signature. Set all other weights to zero.

For prime p, a resolved family over a field with mh ≥ 1, a
at least the shared depth and a unit basis eigenrow of precision
at least s, [every nonzero filtered weight has split count one](ModularArithmetic/MatrixTuples/PackedListedSupport.lean).
This works for any length and any input weights.

At this same depth, [count each similar action once](ModularArithmetic/MatrixTuples/PackedSimilarCoverage.lean)
whenever it is p-integral, similar over the field to a listed
action and its evaluation passes the unit test.

If p splits at every precision, [obtain the same count from block traces](ModularArithmetic/MatrixTuples/PackedBlockTraceCoverage.lean).
For a p-integral action whose evaluation passes the unit test,
it suffices to match the first m + a block power traces of a
listed action.

With a p-integral right inverse and mh ≥ 1, [compare just the first mh block power traces](ModularArithmetic/MatrixTuples/PackedFixedTraceCoverage.lean).
The same comparison works at every admissible depth because the
trace equalities extend to all powers.

For a list of samples, [choose a matching family member for each sample](ModularArithmetic/MatrixTuples/PackedMatchingSupport.lean)
by comparing those first mh traces. Different samples may use
the same member. The charts count each evaluated sample once.

To [use matching samples in the trace approximation](ModularArithmetic/MatrixTuples/ColumnResolvedSamples.lean),
read the weight table at the least conjugate of each matrix code.
This makes the weight central. The two error estimates still need
to hold for the chosen samples and table.

The [two estimates for the trace approximation](ModularArithmetic/MatrixTuples/ColumnSampleTrace.lean)
use one list of signed sample weights. Take d ≥ 1, dh ≥ 1 and a
resolved family of L matrices over a field of dimension h in
which the prime q splits at every precision. Require each sample
to be q-integral, have a q-integral right inverse and match a
listed matrix on the first dh block power traces. Choose a at least the shared depth and
evaluate at a unit basis eigenrow of precision at least 2(4a + 1).

Let T be the trace scale, M = L·pieceLimit(q,a,d) and
S = (q^(5a + 1))^(d²). It suffices to verify both bounds below.

1. At every tuple index v in range, the total weight at residue
   tupleDual(q,d,v) modulo q differs from the fixed trace at v
   by at most 1/(2T).
2. For every record and every code j accepted at its own residue,
   the mass at j in scaled coordinates differs from the mass at
   its least conjugate in the original coordinates by at most
   1/(2T(M + 1)(S + 1)). Use modulus q^(5a + 1) on both sides.

Scale the complementary directions by qᵃ. In these coordinates
count only samples that preserve the scaled lattice. The original
masses supply the central weight, so no separate table is needed.
The coefficient is one.

Alternatively, [apply the two bounds above to filtered weights](ModularArithmetic/MatrixTuples/ColumnListedTrace.lean).
Take q prime, d ≥ 1, dh ≥ 1 and a resolved family over a field.
Choose a at least the shared depth and a unit basis eigenrow of
precision at least 2(4a + 1) + (dh)². Test the canonical lifts
at this signature precision. The filter supplies coverage, so
one filtered table suffices for both mass estimates.

To [check that a weight survives](ModularArithmetic/MatrixTuples/PackedListedResidue.lean), choose any q-integral
representative of its code modulo q^(2(4a + 1) + (dh)²). If it
is invertible modulo q and its signature occurs in the list,
the filter keeps the entire input weight at that code.

For prime p, two p-integral m × m matrices with equal first m
power traces over the rationals [pass or fail the unit test together](ModularArithmetic/MatrixTuples/PackedTraceInvertible.lean).
A successful test lifts to a p-integral inverse, and the
determinants agree.

For m ≥ 1 these traces also determine the entire signature.
Hence [the filter decision survives a rational change of basis](ModularArithmetic/MatrixTuples/PackedListedInvariance.lean)
whenever both matrices are p-integral. Keep the input weight
at its original index.

For a chart hit at an in-range row with p-integral selected
coefficients, [apply the signature test in scaled coordinates](ModularArithmetic/MatrixTuples/PackedListedChart.lean).
Use a p-integral lift Y of the accepted code modulo p^(5a + 1).
The unit test already holds. Compare the first m + a power traces
of Y at precision s = 2(4a + 1) + (mh)². On a match, read the
weight at the code modulo pˢ after returning to the original frame.

For prime p, [filtering by listed signatures preserves centrality on units](ModularArithmetic/MatrixTuples/PackedListedCentral.lean)
modulo pˢ. For units X and Y, the products XY and YX are units
with identical power signatures, so the same decision applies
to both input weights.

Now take each code modulo pˢ once with central input weights
on units. For any unit j modulo p^(5a + 1), [use the filtered mass at j itself](ModularArithmetic/MatrixTuples/PackedListedOrbit.lean)
in place of the mass at the least conjugate of j. The signature
precision s = 2(4a + 1) + (mh)² is at least 6a + 1.

To [group two lists by the same matrix products](ModularArithmetic/MatrixTuples/PackedIntertwiningKeys.lean), take a
prime p and p-integral P, R, X and Y. Use the pair of residues
(PX, XR) for X and (YP, RY) for Y modulo pᵏ. Both keys have
a common bound. Equality tests both congruences at once.

For a local frame with scale P = BC + pᵃDU and R = pᵃP⁻¹,
X = P⁻¹YP gives [matching keys at every precision](ModularArithmetic/MatrixTuples/PackedFrameKeys.lean).
A match at precision k ≥ a + t recovers a p-integral P⁻¹YP
with the code of X modulo pᵗ. The signatures of X and Y
agree at all k digits for any number of powers.

When k ≥ a + 1, a match gives equal unit tests modulo p.
At k = 2(4a + 1) + (mh)², [the filter makes the same decision on both sides](ModularArithmetic/MatrixTuples/PackedListedFrameKeys.lean).
This compares filter outputs for a fixed weight. To compare
totals, one still needs equality of the unfiltered sums on
retained fibers.

Fix a selected shear cell j at prime p. For p-integral X in
scaled coordinates and p-integral Y in the original coordinates,
[compare the cell tests at matching keys](ModularArithmetic/MatrixTuples/PackedKeySelection.lean). At k ≥ 6a + 1 the
cell accepts Y exactly when X has code j modulo p^(5a + 1).
At signature precision the filter decisions agree as well.

To [find a matching key in the opposite list of canonical lifts](ModularArithmetic/MatrixTuples/PackedKeyPartners.lean),
change coordinates exactly, then reduce modulo pᵏ and lift.
From Y passing the cell test this works for any k. Starting
from X with code j at the cell precision also requires
p-integral polynomial coefficients. The construction supplies
a partner for each selected input without assuming uniqueness.

Combine invertibility modulo p and the signature lookup
[in a single bit](ModularArithmetic/MatrixTuples/PackedListedBit.lean). For the selected cell, matching keys at
signature precision give equal bits for the two p-integral
matrices independently of their weights.

For s = 2(4a + 1) + (mh)², [give each matrix code modulo pˢ two tags](ModularArithmetic/MatrixTuples/PackedKeyMaps.lean).
Use the source and target keys of the canonical lift. Both
maps take values in the same bounded range and use the same
(pˢ)^(m²) indices.

The source mask checks the residue code j modulo p^(5a + 1).
The target mask checks the scaled cell at j. Each also requires
the unit and signature bit. For a selected shear cell at prime p,
[the masks agree across the lists at every matching tag](ModularArithmetic/MatrixTuples/PackedKeyMasks.lean).

For any length N, [write both masses as masked sums of the same raw weights](ModularArithmetic/MatrixTuples/PackedMaskedMass.lean).
The original mass uses the source mask and the scaled mass uses
the target mask. For the full lists, the remaining comparison
is between unmasked sums over retained fibers.

For the [filtered coarse integral](ModularArithmetic/MatrixTuples/PackedCoarseMask.lean), select raw weights by
the unit test, listed signature and residue modulo p.
This mask is independent of the weight parameter.

For the cell masses, [read the chart and piece from a single row index](ModularArithmetic/MatrixTuples/PackedMassMaskRows.lean)
to evaluate the corresponding masks.

For each chart and piece, [read both masks at a hit on code j](ModularArithmetic/MatrixTuples/PackedMassMaskRead.lean).
The target uses j and the source uses its least conjugate.

For a tuple rank i, [the coarse mask](ModularArithmetic/MatrixTuples/ColumnCoarseMaskRead.lean) selects listed units
reducing to the inverse word of i.

At a chart hit, [multiply the two mask matrices by W](ModularArithmetic/MatrixTuples/PackedMassMaskProduct.lean)
to obtain the original and scaled masses from one column
of raw weights.

Let D be the difference of these matrices. The constraint
[DW = 0 matches the two masses](ModularArithmetic/MatrixTuples/PackedMassConstraints.lean) at every chart hit.

This gives [the lattice comparison at every precision T ≥ 1](ModularArithmetic/MatrixTuples/ColumnMassLattice.lean).

Arrange the coarse masks as [a matrix C indexed by tuple rank](ModularArithmetic/MatrixTuples/ColumnCoarseConstraints.lean).
Use the same ranks for the column H of fixed traces.

The equation CW = H gives [the coarse comparison for every T ≥ 1](ModularArithmetic/MatrixTuples/ColumnCoarseImage.lean).

For a resolved family at sufficient depth and a unit basis
eigenrow at signature precision, [one image test suffices for the trace approximation](ModularArithmetic/MatrixTuples/ColumnFilteredImage.lean).
The target H must lie in the image of C restricted to ker D.
This ensures the same W solves both equations.

For T ≥ 1, the [coarse comparison at precision T](ModularArithmetic/MatrixTuples/ColumnCoarseResidual.lean) only needs
an absolute error of at most 1/T in each row of CW.

With the same family and precision hypotheses, let T be
the trace scale. The [filtered trace approximation](ModularArithmetic/MatrixTuples/ColumnFilteredResidual.lean) follows
if each computed residual entry has absolute value at most
1/(2T). The computed column still satisfies DW = 0.

Among all weight columns satisfying the mass constraints,
[the computed column minimizes the sum of squared trace errors](ModularArithmetic/MatrixTuples/ColumnFilteredLeastSquares.lean).
The entrywise bound above still needs proof.

At trace scale T, [one bound on the sum of squared errors suffices](ModularArithmetic/MatrixTuples/ColumnFilteredEnergy.lean).
Find a signed column Z with DZ = 0 and ‖H − CZ‖² ≤ 1/(4T²).
Then each computed residual entry has absolute value at
most 1/(2T), independent of the number of tuple ranks.

For each map, [sum the raw weights with a given key](ModularArithmetic/MatrixTuples/PackedKeySum.lean).
The cell code and the list of signatures do not enter this sum.

To [check balance at cell j](ModularArithmetic/MatrixTuples/PackedKeyBalance.lean), visit every source lift whose
code modulo p^(5a + 1) equals j. For each resulting source key,
require the raw source and target sums at that key to agree.

Given balance at a selected shear cell and p-integral
coefficients, [start from any retained input in either list](ModularArithmetic/MatrixTuples/PackedKeyFibers.lean).
A partner with the same key and agreement of the masks give
full retention on both fibers. Balance at the source supplies
equality of the raw sums.

Over all codes at signature precision, this gives
[equal filtered masses at j in the two coordinate systems](ModularArithmetic/MatrixTuples/PackedBalancedMass.lean).
The fibers may have different sizes.

For each chart, [require balance only at codes accepted at their own residues](ModularArithmetic/MatrixTuples/PackedChartBalances.lean).
With raw weights central on units at signature precision, the
scaled mass at each such j equals the original mass at its
least conjugate.

With p-integral selected coefficients and these conditions for
all L·pieceLimit(p,a,m) records, [obtain the lattice comparison at every precision T ≥ 1](ModularArithmetic/MatrixTuples/ColumnTableBalances.lean).
The cell error is zero throughout.

For [the trace approximation from a balanced table](ModularArithmetic/MatrixTuples/ColumnBalancedTrace.lean), take q prime,
d ≥ 1, dh ≥ 1 and a resolved family over a field. Choose a at
least the shared depth and a unit basis eigenrow of precision
at least s = 2(4a + 1) + (dh)². Use all matrix codes modulo qˢ.
Assume centrality on units and the required balances for the raw
weights. For trace scale T, it remains to approximate the fixed
trace at each v by the filtered mass at tupleDual(q,d,v) modulo q
within 1/(2T).

To study balance, let S(Z) = (PZ, ZR) and T(Z) = (ZP, RZ)
for matrix codes modulo q ≥ 2. If X and Y have left inverses
and satisfy PX = YP and XR = RY, [translate both tests to the identity](ModularArithmetic/MatrixTuples/PackedProductIndex.lean).
Testing S(XZ) = S(X) amounts to testing S(Z) = (P, R).
Testing T(YZ) = T(Y) amounts to testing T(Z) = (P, R).

For prime p and p-integral P and R, [compute the keys of canonical lifts by packed products](ModularArithmetic/MatrixTuples/PackedKeyProducts.lean)
using the reductions of P and R modulo pᵏ. At k ≥ 1 both
keys of the identity are the pair of reduced matrices.

For units X and Y with matching keys, [apply both translations to canonical lifts](ModularArithmetic/MatrixTuples/PackedKeyTranslation.lean).
The identities hold for every matrix code Z, including
singular matrices.

In a selected shear cell at signature precision, [use left multiplication by X and Y](ModularArithmetic/MatrixTuples/PackedPieceTranslation.lean)
for the source and target tags. Each permutation runs over
the entire list of matrix codes.

Now [write the two raw totals as sums over the identity fibers](ModularArithmetic/MatrixTuples/PackedIdentitySum.lean).
On the source side sum W(XZ) for S(Z) = S(I). On the target
side sum W(YZ) for T(Z) = T(I). The inverses of X and Y enter
only the permutation proofs.

For a chart hit at j, [deduce invertibility of both matched codes](ModularArithmetic/MatrixTuples/PackedMatchedUnits.lean)
at signature precision s = 2(4a + 1) + (mh)². Take X and Y
in range modulo pˢ, require X to reduce to j modulo p^(5a + 1)
and match the source key of X to the target key of Y.

For an in-range chart row with p-integral selected coefficients,
[compute the partner Y from X](ModularArithmetic/MatrixTuples/PackedTranslatedMass.lean) by returning the lift of X
to the original coordinates and reducing modulo pˢ. The two raw
sums at the source key of X now use W(XZ) and W(YZ) on their
respective identity fibers.

For this chart hit, [raw balance at j is equivalent to equality of these sums](ModularArithmetic/MatrixTuples/PackedIdentityBalance.lean)
for every X above j. The two identity tests stay fixed as X
varies.

For a multiplicative matrix action A on all codes and a test
matrix F commuting with every A(X), [use weights W(X) = c·tr(F A(X))](ModularArithmetic/MatrixTuples/PackedTraceAction.lean).
Cyclicity gives W(XZ) = W(ZX) for any in-range X and Z,
including singular codes. This implies centrality on units.

For a weight given by a difference of two tables at prime p,
[subtract the component sums on each identity fiber](ModularArithmetic/MatrixTuples/PackedSignedMass.lean).
Agreement in rational value at every input suffices for exact
equality of the output codes.

For a multiplicative action A, [write a translated summand as c·tr(F A(X) K(Z))](ModularArithmetic/MatrixTuples/PackedIdentityActions.lean).
The matrix K(Z) is A(Z) on the identity fiber and zero elsewhere.
This fixes the list of retained matrices as the in-range
representative X varies.

Let S and T be the respective sums of retained action matrices
on the source and target identity fibers. To [equate the translated trace sums](ModularArithmetic/MatrixTuples/PackedActionBalance.lean)
for in-range X and Y, find E and D with FE = EF,
A(X)E = E A(Y), ED = S and DE = T.

At a prime p, [use one pair E and D for all source codes above j](ModularArithmetic/MatrixTuples/PackedCellTransfer.lean)
with Y the computed partner of X. The resulting trace table
satisfies identity balance throughout the cell.

To [subtract two tables while preserving identity balance](ModularArithmetic/MatrixTuples/PackedSignedBalance.lean),
check balance for each component at the same cell and verify
the signed difference in rational value at every code.

At modulus q ≥ 1, [centrality on units also passes to the difference](ModularArithmetic/MatrixTuples/PackedSignedCentral.lean).
For two multiplicative actions, each test must commute with
its own action. The dimensions, tests and rational factors
can differ between the two components.

For a multiplicative action at prime p, [prove existence of a transfer pair for each selected cell](ModularArithmetic/MatrixTuples/PackedChartTransfers.lean).
Only codes accepted at their own residues need a pair. It may
vary by cell and must work for all lifts of that cell.

For a signed difference of two trace tables, [obtain raw balance on a chart](ModularArithmetic/MatrixTuples/PackedSignedTransfer.lean)
from transfers for each multiplicative action. The row must be
in range and its selected coefficients p-integral. The two
actions may use different transfer pairs.

With these hypotheses on all L·pieceLimit(p,a,m) records,
[deduce balance for the full signed table](ModularArithmetic/MatrixTuples/ColumnTableTransfers.lean). The difference
must hold in rational value at every code at signature precision.

To [derive trace approximation from the two actions](ModularArithmetic/MatrixTuples/ColumnTransferTrace.lean),
take q prime, d ≥ 1, dh ≥ 1 and a resolved family over a field.
Choose a at least the shared depth and a unit basis eigenrow
of precision at least s = 2(4a + 1) + (dh)². Use the signed
difference on every matrix code modulo qˢ. Commuting tests
give centrality, and transfers on the selected cells give
exact balance. For trace scale T, one still needs the coarse
bound 1/(2T) on the filtered masses modulo q.

To study the transfer equations, use S(Z) = (PZ, ZR) and
T(Z) = (ZP, RZ) modulo q ≥ 2. For units X and Y with
PX = YP and XR = RY, [translate the tests by right multiplication](ModularArithmetic/MatrixTuples/PackedRightProductIndex.lean).
S(ZX) = S(X) holds exactly when S(Z) = (P, R), and
T(ZY) = T(Y) exactly when T(Z) = (P, R).

For prime p and p-integral P and R, [apply these right translations to the keys of canonical lifts](ModularArithmetic/MatrixTuples/PackedKeyRightTranslation.lean)
at precision k ≥ 1. Take matched units modulo pᵏ. The tests
hold for every matrix code Z, including singular ones.

For a selected shear cell, [use right multiplication on both tag maps](ModularArithmetic/MatrixTuples/PackedPieceRightTranslation.lean)
at signature precision. The source uses X and the target uses Y.

Let H(X) sum A(Z) over all Z tagged like X for a multiplicative
action A modulo q ≥ 2. If the unit X transports the identity
test on both sides, [compare the two formulas for H(X)](ModularArithmetic/MatrixTuples/PackedActionTranslation.lean).
Left multiplication gives A(X)H(I) and right multiplication
gives H(I)A(X), so these products agree.

For an in-range chart row at prime p with p-integral selected
coefficients, [apply commutation to both matched codes](ModularArithmetic/MatrixTuples/PackedMatchedCommutation.lean).
For X above an accepted j and its partner Y, A(X) commutes
with the source identity sum and A(Y) with the target sum.

A test F commuting with every action matrix [commutes with both identity sums](ModularArithmetic/MatrixTuples/PackedCommutingTest.lean).
This holds for any choice of tags, even without multiplicativity.

For prime p at any precision k, [transpose before or after packing a rectangular matrix](ModularArithmetic/MatrixTuples/PackedLocalTranspose.lean).
Both operations give the same code even for nonintegral inputs.
On square codes use the adjoint Z ↦ JZᵀH.

For k ≥ 1, [reduce the two Gram matrices modulo pᵏ](ModularArithmetic/MatrixTuples/PackedFrameAdjoint.lean).
The resulting J and H are inverse codes. Their adjoint fixes
the codes of P = BC + pᵃDU and R = pᵃBC + DU.

For an inverse pair J and H modulo q ≥ 2, [the adjoint permutes all square matrix codes](ModularArithmetic/MatrixTuples/PackedAdjointPermutation.lean).
Its inverse sends Z to (HZJ)ᵀ.

For Z⁎ = JZᵀH, (AB)⁎ = B⁎A⁎. If the adjoint fixes P and R,
[it exchanges the two tests at the identity](ModularArithmetic/MatrixTuples/PackedAdjointIndex.lean).
The conditions PZ = P and ZR = R on Z are equivalent to
Z⁎P = P and RZ⁎ = R on its adjoint.

For prime p and k ≥ 1, take p-integral P and R whose codes
modulo pᵏ are fixed by the adjoint. Then [the same test identity holds on canonical lifts](ModularArithmetic/MatrixTuples/PackedAdjointTests.lean)
for every code in range.

For a selected shear cell at prime p, [use the adjoint from its frame](ModularArithmetic/MatrixTuples/PackedPieceAdjoint.lean)
at signature precision. The source test at X and target test
at X⁎ agree even with different weight parameters.

Since the adjoint is a permutation, [both identity fibers have the same size r](ModularArithmetic/MatrixTuples/PackedIdentityOrder.lean).
The identity code belongs to each, giving r ≥ 1.

Let S and T be the source and target action sums over these
fibers. If all actions on one fiber fix X, [their sum sends X to rX](ModularArithmetic/MatrixTuples/PackedIdentityFixed.lean).
Both sides use the same source count r.

Seek E and D with EDS = S and DET = T such that all source
actions in the identity fiber fix ET and all target actions
there fix DS. Then [construct f = ET/r and g = DS](ModularArithmetic/MatrixTuples/PackedFixedProducts.lean).
Their products satisfy fg = S and gf = T.

For a chart hit at j in an in-range row at prime p, assume
p-integral selected coefficients, a multiplicative action A
and a commuting test V. For X above j and its partner Y,
[check the intertwining equations only on the range of T](ModularArithmetic/MatrixTuples/PackedTransferAt.lean).
VET = EVT and A(X)ET = E A(Y)T give Vf = fV and
A(X)f = fA(Y).

If the action equation holds for every X above j and its
partner Y with the same E and D, [one pair f and g works throughout the cell](ModularArithmetic/MatrixTuples/PackedTransferCell.lean).

This proves [existence of the required transfer inside iPRA](ModularArithmetic/MatrixTuples/PackedFixedTransfer.lean)
for that cell. The local data still needed are E and D with
the fixed image conditions and the equations on the target
range.

To describe the two fixed spaces, first observe that the
source and target keys agree at the identity. In a selected
shear cell at prime p, [each code in either identity fiber is invertible](ModularArithmetic/MatrixTuples/PackedIdentityUnits.lean)
modulo the prime power at signature precision.

If X has the identity tag and left translation by X carries
the identity fiber to the fiber of X, [A(X) fixes the sum over the identity fiber](ModularArithmetic/MatrixTuples/PackedActionFixed.lean)
for any multiplicative action A.

Matching with the opposite identity supplies this translation
on both sides. Thus [every member of each identity fiber fixes the columns of its own sum](ModularArithmetic/MatrixTuples/PackedIdentityInvariant.lean).

Dividing S and T by their common fiber size r ≥ 1 gives
[projections onto the two fixed spaces](ModularArithmetic/MatrixTuples/PackedIdentityProjections.lean). On the source side
(S/r)X = X exactly when every action in the identity fiber
fixes X. The same holds for T/r on the target side.

Suppose E maps the target fixed space to the source fixed
space with inverse D. Since T and S have fixed columns,
[applying the maps to T and S gives the fixed image conditions](ModularArithmetic/MatrixTuples/PackedFixedMaps.lean).

If PEX = EQX for all X fixed by the target identity fiber,
[take X = T to get PET = EQT](ModularArithmetic/MatrixTuples/PackedFixedLinks.lean). Use P = Q = V for the test.

For the actions, [require A(U)EX = E A(U′)X on the target fixed space](ModularArithmetic/MatrixTuples/PackedUnitLinks.lean)
whenever the source key of U equals the target key of U′
and both codes are units at signature precision.

For a chart hit at prime p in an in-range row with p-integral
selected coefficients, [each lift and its partner form such a pair](ModularArithmetic/MatrixTuples/PackedMatchedLinks.lean).
Taking X = T gives the action equations throughout the cell.

For a multiplicative action and commuting test, [one pair E and D suffices for the entire chart](ModularArithmetic/MatrixTuples/PackedFixedEquivalence.lean).
The remaining task is to construct inverse maps of the two
fixed spaces with E respecting the test and matching unit actions.

For a split local frame at prime p let P = BC + pᵃDU.
For two in-range codes modulo pᵏ with matching keys, we can
[construct p-integral rational lifts L and K with L = P⁻¹KP](ModularArithmetic/MatrixTuples/PackedExactPartners.lean).
Correcting both lifts preserves every digit, even for k < a.

The [equivalence inside iPRA](ModularArithmetic/MatrixTuples/PackedConjugateLifts.lean) lets us decide existence of
such lifts for the prescribed frame by comparing the two
finite keys of the canonical lifts.

For p-integral L and K with L = P⁻¹KP, write U and U′ for
their residues at signature precision. If both residues are
invertible, [require A(U)EX = E A(U′)X for every target fixed X](ModularArithmetic/MatrixTuples/PackedLiftLinks.lean).

In a selected shear cell at prime p the corrected lifts have
the original residues, so [this covers every pair of matching units](ModularArithmetic/MatrixTuples/PackedLiftEquivariance.lean).

For an in-range code U, [membership in the source identity fiber](ModularArithmetic/MatrixTuples/PackedIdentityLifts.lean)
means that (U,I) admits such lifts, where I is the identity
code. The target identity fiber uses (I,U).

For any target fixed X we have A(I)X = X. Pairing each U
in the source identity fiber with I gives A(U)EX = EX.
Hence [E takes target fixed columns to source fixed columns](ModularArithmetic/MatrixTuples/PackedFixedImage.lean).

Assume E is injective on the target fixed space. Take D
fixed by the target identity fiber with ED = J for the source
average J. Then [E and D are inverse on the two fixed spaces](ModularArithmetic/MatrixTuples/PackedFixedBijection.lean).
Indeed EDX = X for source fixed X and DEY = Y for target fixed Y.

For an in-range row with p-integral selected coefficients,
a multiplicative action and a commuting test V, also require
VEX = EVX on the target fixed space. Given an E taking that
space bijectively to the source fixed space and intertwining
the actions on exact lifts, [obtain all transfers in the chart](ModularArithmetic/MatrixTuples/PackedLiftTransfers.lean).
The proof uses surjectivity once to get a preimage of the
source projection.

In a selected shear cell at prime p, take p-integral X
with identity code I at signature depth k. Then [PXP⁻¹ and P⁻¹XP are p-integral](ModularArithmetic/MatrixTuples/PackedPrincipalPartners.lean).
Writing U′ and U for their codes at depth k, respectively,
the pairs (I,U′) and (U,I) have exact conjugate lifts.

Whenever such pairs of in-range codes admit these lifts,
[U′ and U are units](ModularArithmetic/MatrixTuples/PackedPrincipalFixed.lean). The action of U′ fixes the target fixed
space pointwise and that of U fixes the source fixed space.

Consequently [A(U′)Z = Z for target fixed Z and A(U)Z = Z for source fixed Z](ModularArithmetic/MatrixTuples/PackedPrincipalAction.lean)
for every p-integral X congruent to the identity modulo pᵏ,
with U′ and U read at the full signature depth k.

Consider a common ambient space for two copies of the level
space, with maps S and T into it and C and D back. Read the
ambient action H at precision a + k. For all p-integral X ≡ I
modulo pᵏ, [consider the families H(X) and H(P⁻¹XP)](ModularArithmetic/MatrixTuples/PackedPrincipalRanges.lean).
Require SC and TD to fix the common fixed columns of the
first and second families respectively.

Whenever p-integral X = P⁻¹YP and Y have invertible residues
at depth k, [require H(X) to induce A(X) and A(Y)](ModularArithmetic/MatrixTuples/PackedAmbientAction.lean). This means
H(X)S = SA(X), H(X)T = TA(Y), A(X)C = CH(X) and A(Y)D = DH(X).
Both level operators read residues at depth k.

In a selected shear cell at prime p, [the opposite family fixes each embedded fixed space](ModularArithmetic/MatrixTuples/PackedAmbientInvariant.lean).
For X ≡ I modulo pᵏ and p-integral, H(X) fixes TZ for
target fixed Z, and H(P⁻¹XP) fixes SZ for source fixed Z.

Assume CS = DT = I as well as the two range conditions.
Then SCTZ = TZ for target fixed Z, so [(DS)(CT)Z = Z](ModularArithmetic/MatrixTuples/PackedAmbientInverse.lean).
For source fixed Z the other composite gives (CT)(DS)Z = Z.

The four action equations give [A(X)(CT) = (CT)A(Y) on exact lifts](ModularArithmetic/MatrixTuples/PackedAmbientLinks.lean).
If an ambient test J induces V on both copies by the same
equations, CT also commutes with V.

Each target identity fiber member Y pairs with I. For
source fixed Z, [A(Y)DSZ = DS A(I)Z = DSZ](ModularArithmetic/MatrixTuples/PackedAmbientReturn.lean).
Thus DS takes source fixed columns to target fixed columns.

Together these hypotheses give [an equivalence of the fixed spaces via CT and DS](ModularArithmetic/MatrixTuples/PackedAmbientEquivalence.lean).
CT respects the test and all matching unit actions.

A [level extension](ModularArithmetic/MatrixTuples/PackedLevelExtension.lean) keeps H, J, S and C fixed and requires
suitable T and D for each in-range shear candidate. These
conditions make no reference to the list of polynomials.

At prime p with p-integral selected coefficients, assume a
multiplicative action with a commuting test. Then a level
extension gives [all transfers in any chart of an in-range row](ModularArithmetic/MatrixTuples/PackedAmbientTransfers.lean).

The same level extension supplies [transfers throughout the split table](ModularArithmetic/MatrixTuples/ColumnAmbientTransfers.lean).
All rows and charts use a single ambient action and test.

For the signed trace difference, [one level extension per sign supplies all transfers](ModularArithmetic/MatrixTuples/ColumnAmbientTrace.lean).
Keep the resolved family over a field, q prime, d ≥ 1,
dh ≥ 1, a at least the shared depth and the unit basis
eigenrow at signature precision or better. Both actions must
be multiplicative with commuting tests. Trace approximation
still requires the filtered coarse bound 1/(2T) at trace scale T.

To estimate this error, [assign each retained matrix a single row below L](ModularArithmetic/MatrixTuples/PackedSignatureIndex.lean)
by looking up its power trace signature. Rejected matrices
receive the reserved index L.

Then [summing the first L groups gives the filtered sum](ModularArithmetic/MatrixTuples/PackedSignatureGrouping.lean).
Repeated signatures cannot cause double counting.

To compute [the filtered mass at residue X modulo p](ModularArithmetic/MatrixTuples/PackedListedCoarseSums.lean),
restrict the raw weights to this residue before grouping.

Choose N representatives for the expansion. For i below both
L and N require a unit modulo p matching the signature of row i.
Then [the filter discards only terms with i ≥ L](ModularArithmetic/MatrixTuples/PackedSignatureTail.lean).

For T ≥ 1, [obtain filtered error at most 1/T](ModularArithmetic/MatrixTuples/PackedSignatureError.lean) from
unfiltered error at most 1/(2T), a nonnegative absolute tail
envelope of total at most 1/(4T) and error at most 1/(4T(L+1))
for each of the first L signature groups.

For each tuple index v, [apply these estimates at tupleDual(q,d,v)](ModularArithmetic/MatrixTuples/ColumnSignatureEstimate.lean)
with the fixed trace at v as target. Keep the signature list
and representatives common to all v. The expansion weights
and envelope may depend on v.

Use the difference of the two trace tables directly. With
the same arithmetic, action and level extension hypotheses,
[apply the signature estimates at twice the trace scale T](ModularArithmetic/MatrixTuples/ColumnSignatureTrace.lean).
It suffices to bound the unfiltered error by 1/(4T), the total
tail envelope by 1/(8T) and each grouped error by 1/(8T(L+1)).

For p-integral m × m matrices at prime p, [the signature index depends only on the code at signature depth](ModularArithmetic/MatrixTuples/PackedSignatureInvariance.lean).
Replacing a matrix by the canonical lift of that code keeps
the same index. For m ≥ 1, equality of the first m power
traces also suffices, even for repeated signatures.

For m ≥ 1 assign each matrix a class below M with a p-integral
representative having the same characteristic polynomial.
Then [group the class totals by the signature indices of the representatives](ModularArithmetic/MatrixTuples/PackedCharacteristicClasses.lean).
Distinct classes may share an index.

Giving each representative the total weight of its class
[preserves every signature sum](ModularArithmetic/MatrixTuples/PackedClassCancellation.lean). If each class total vanishes,
so does the sum at every index, including the rejection index L.

For the same expansion, [group first by matrix code at signature depth](ModularArithmetic/MatrixTuples/PackedResidueRefinement.lean).
Use the canonical lift of each code to determine which
signature index receives the code total.

For m ≥ 1, [both groupings give the same filtered sum](ModularArithmetic/MatrixTuples/PackedExpansionMarginals.lean).
Apply the filter to the class representatives on one side
and to the canonical residue lifts on the other.

The [unfiltered totals agree as well](ModularArithmetic/MatrixTuples/PackedExpansionTotals.lean), since each grouping
counts every input once. The signature test gives a binary
mask even without a matching prefix.

Suppose the class representatives at indices below L are
units with the listed signatures. For T ≥ 1, [bound the change in the raw sum after filtering by 1/T](ModularArithmetic/MatrixTuples/PackedOmissionEstimate.lean).
Use two nonnegative envelopes of total at most 1/(2T) each.
One bounds the absolute class totals from index L onward.
The other compares the raw weight with the expansion total
at each omitted residue code.

At a prescribed residue, [obtain filtered coarse error at most 1/T](ModularArithmetic/MatrixTuples/PackedOmissionComparison.lean)
by bounding raw coarse error by 1/(2T) and the two envelope
totals by 1/(4T) each.

For q prime and d ≥ 1, [use common classes and representatives across all tuples](ModularArithmetic/MatrixTuples/ColumnOmissionEstimates.lean).
Compare the fixed trace at each v with the mass at tupleDual(q,d,v).
The expansion weights and the two envelopes may vary with v.

For the signed trace difference with the resolved family,
depth, eigenrow, action and level extension hypotheses above,
[derive trace approximation from the omission estimates](ModularArithmetic/MatrixTuples/ColumnOmissionTrace.lean).
At trace scale T each tuple needs raw coarse error at most
1/(4T), an aggregate absolute class tail bound of 1/(8T)
and an aggregate comparison error bound of 1/(8T) on omitted
codes. No individual comparison is required on retained codes.

To compute the raw comparison exactly, [take the difference of the two coarse integrals](ModularArithmetic/MatrixTuples/PackedCoarseDifference.lean).
Both tables use the same residue test.

For either sign, [sum the action matrices over lifts with the prescribed residue](ModularArithmetic/MatrixTuples/PackedCoarseOperator.lean).
Scale this sum once and pair it with the test matrix to
recover the raw coarse integral.

At tupleDual(q,d,i), let Bᵢ be the resulting scaled sum and
Lᵢ the regular action for slot value i. With one pair of maps
S and D for all i, require DUS = X and UBᵢ = USLᵢD. Then
[the integral is the shifted trace tr(LᵢX)](ModularArithmetic/MatrixTuples/ColumnSlotCompression.lean).

With a compression for each sign at the same marked coordinate,
[the raw signed mass equals the fixed trace exactly](ModularArithmetic/MatrixTuples/ColumnCompressedComparison.lean).
The two signs may use different dimensions, maps and scales.

Keep the arithmetic, action, extension and class hypotheses
of the omission estimate. With both slot compressions,
[exact raw comparison leaves 1/(2T) for filtering](ModularArithmetic/MatrixTuples/ColumnCompressedTrace.lean).
At trace scale T this raises both aggregate bounds per tuple
from 1/(8T) to 1/(4T), one for the absolute class tail and
one for the comparison error on omitted residue codes.

At prime p, the coarse tag is reduction modulo p. For X
invertible modulo pᵏ at signature depth k, [left multiplication by X translates the identity fiber to the fiber of X](ModularArithmetic/MatrixTuples/PackedCoarseTranslation.lean).
Indeed XZ ≡ X modulo p exactly when Z ≡ I modulo p.

Given x modulo p, [lift its entries unchanged to obtain a representative X modulo pᵏ](ModularArithmetic/MatrixTuples/PackedCoarseLift.lean).
This lift has tag x and preserves invertibility.

Let B(x) be the scaled coarse operator for a multiplicative
action A. For x invertible modulo p, [B(x) = A(X)B(I)](ModularArithmetic/MatrixTuples/PackedCoarseAction.lean).
One scaled sum over the identity fiber suffices for every
invertible residue.

For q prime and d ≥ 1, let Xᵢ lift tupleDual(q,d,i) at
signature depth. With a commuting test U, [UBᵢ = A(Xᵢ)UB(I)](ModularArithmetic/MatrixTuples/ColumnSlotLift.lean)
for every in-range i. Thus a single tested identity sum
serves every value of the marked coordinate.

For each sign, [equate the raw coarse mass with the shifted regular trace](ModularArithmetic/MatrixTuples/ColumnExactSlotTrace.lean)
at every slot value. A slot compression suffices. The two
signs may use different proofs of this scalar identity.

For a multiplicative action A with commuting test U, let
J = B(I) and take maps H, D and T with UJ = HD and DT = Xᵀ.
Suppose the lifted inverse action satisfies A(Xᵢ)H = TLᵢᵀ
for the regular action Lᵢ at every in-range i. Then [the scalar equality follows by duality](ModularArithmetic/MatrixTuples/ColumnSlotDuality.lean).
The maps H and T may differ.

At prime p let K consist of the matrix codes at signature
depth that reduce to I modulo p. Every X in K is invertible.
For a multiplicative action A, [each A(X) fixes the sum of the actions over K](ModularArithmetic/MatrixTuples/PackedCoarseInvariants.lean).

All columns of the scaled sum are fixed for any scale.
Since K contains I, its order r is positive. At scale 1/r,
[the average J projects onto the common fixed space](ModularArithmetic/MatrixTuples/PackedCoarseProjection.lean).
Thus J² = J and JW = W exactly when A(X)W = W for every X in K.

Suppose EDW = W for all W in this fixed space. At any
scale, the identity sum J satisfies [J = E(DJ)](ModularArithmetic/MatrixTuples/PackedCoarseSplitting.lean).
For a commuting test U we also have UJ = JU, so JR = R
implies J(UR) = UR for rectangular R.

At prime q with d ≥ 1, assume ED fixes each common fixed
column, JR = R and A(gᵢ)E = RLᵢᵀ for every lifted inverse gᵢ
and regular slot action Lᵢ. For a commuting test U with DUR = Xᵀ,
[take UE, DJ and UR as the three duality maps](ModularArithmetic/MatrixTuples/ColumnSlotSplitting.lean).
They satisfy UJ = (UE)(DJ) and (DJ)(UR) = Xᵀ.

For X invertible modulo pᵏ at signature depth k, with p prime,
[right multiplication by X also translates the identity fiber to the fiber of X](ModularArithmetic/MatrixTuples/PackedCoarseRight.lean).
Indeed ZX ≡ X modulo p exactly when Z ≡ I modulo p.

Since both translations give the same fiber,
[A(X)J = JA(X) for every such X](ModularArithmetic/MatrixTuples/PackedCoarseCentral.lean) when A is multiplicative.
This holds for every scalar weight on the identity sum J.

For q,p ≥ 2, mark coordinate j < f in the q-tuple. Let P
count the p-tuples and write the tail t = uP + v with v < P.
Then [the marked index pairs the q-tuple (r,i,u) with the p-rank v](ModularArithmetic/MatrixTuples/ColumnSlotIndex.lean),
where r is the prefix and i the marked rank.

For in-range ranks, [forward and inverse translations at j](ModularArithmetic/MatrixTuples/ColumnSlotProduct.lean)
change the marked entry h to i·h and i⁻¹·h respectively.
Setting h = 0 recovers entry i by forward translation from
the identity. The translating tuple is itself
the identity at all other coordinates and in the p-factor.

Likewise, [right multiplication at j](ModularArithmetic/MatrixTuples/ColumnSlotRightProduct.lean) changes i to i·h
and preserves the prefix and both parts of the tail.

Write Lᵢ for the regular action at slot value i and Mᵢ for
the action with the identity elsewhere. Then [Lᵢ = MᵢL₀ and LᵢLᵢᵀ = I](ModularArithmetic/MatrixTuples/ColumnRegularSlot.lean)
for any number of copies.

When X commutes with the regular action, [the shifted trace is unchanged](ModularArithmetic/MatrixTuples/ColumnSlotRotation.lean)
on swapping i·h with h·i at the marked coordinate.

Thus i ↦ tr(LᵢX) is [a class function of the marked rank](ModularArithmetic/MatrixTuples/ColumnSlotCharacter.lean).

Form the D × D table C of translates of this character.
The [coarse test V = (C/D)ᵀ](ModularArithmetic/MatrixTuples/ColumnSlotTest.lean) commutes with tuple translations
Tᵢ and gives tr(TᵢVᵀ) = tr(LᵢX).

For prime q and d ≥ 1, a fine operator commuting with tuple
translations [gives the exact marked trace](ModularArithmetic/MatrixTuples/ColumnSlotReading.lean) if its coarse
reading is V.

Let E copy coarse values, S sample at the lifts and J
average over the identity fiber. The [extension O = EVSJ](ModularArithmetic/MatrixTuples/ColumnPrincipalExtension.lean)
satisfies SOE = V for any V. It also preserves commutation
with the tuple translations at the two levels.

Extending V = (C/D)ᵀ in this way [supplies the exact marked trace](ModularArithmetic/MatrixTuples/ColumnSlotExtension.lean)
for the commuting test X.

This gives [the exact trace for the generator power product](ModularArithmetic/MatrixTuples/ColumnGeneratorTrace.lean)
when both input operators commute with the regular span action.

Since L₀Lᵢᵀ = Mᵢᵀ, [an equation A(gᵢ)E = RMᵢᵀ for the marked coordinate](ModularArithmetic/MatrixTuples/ColumnSlotSeparation.lean)
gives A(gᵢ)E = (RL₀)Lᵢᵀ for every in-range prefix and tail.

Suppose UJ = HD and A(gᵢ)H = HMᵢᵀ at every slot value i.
If (DH)L₀ = Xᵀ, [take H, D and HL₀ for the three duality maps](ModularArithmetic/MatrixTuples/ColumnSlotAxis.lean).

At prime p with a multiplicative action A,
[A(X)J = A(Y)J for any invertible lifts X and Y of the same residue](ModularArithmetic/MatrixTuples/PackedCoarseRepresentative.lean).
The scale of the identity sum J is arbitrary.

Let F(x) be the action of the prescribed lift of x.
For invertible x, z and w with xz = w modulo p,
[F(x)F(z)J = F(w)J](ModularArithmetic/MatrixTuples/PackedCoarseProduct.lean) because the two lifts of w have the same residue.

For q prime and d ≥ 1, write F(w) for the action at the
forward lift of rank w and put O(w) = UJ F(w) for a commuting
test U. Then [A(gᵢ)O(w) = O(i⁻¹·w)](ModularArithmetic/MatrixTuples/ColumnSlotOrbit.lean) for in-range i and w.
The lifted inverse gᵢ permutes these matrices exactly as
inverse translation permutes the marked regular coordinate.

For q,p ≥ 2 and j < f, index the columns by copy b, prefix r,
tail t and marked rank w. With Mᵢ acting only at j,
[the column of HMᵢᵀ at w is the column of H at i⁻¹·w](ModularArithmetic/MatrixTuples/ColumnSlotTranslate.lean)
with the same b, r and t.

Every column in range [has such a decomposition](ModularArithmetic/MatrixTuples/ColumnSlotCoverage.lean).
Checking entries at these indices therefore suffices.

From a column index, [read w and locate the column with w reset to zero](ModularArithmetic/MatrixTuples/ColumnSlotDecode.lean).
Both columns have the same copy, prefix and tail.

For each b, r and t take the column z of a seed matrix Z
at (b,r,t,0). Then [form H with column O(w)z at (b,r,t,w)](ModularArithmetic/MatrixTuples/ColumnOrbitMatrix.lean).

For prime q, d ≥ 1, p ≥ 2 and j < f, assume A is multiplicative
and U commutes with the action. Then [A(gᵢ)H and HMᵢᵀ read the same column of H](ModularArithmetic/MatrixTuples/ColumnOrbitTranslation.lean).
Both replace w by i⁻¹·w for every choice of seed matrix.

Since this accounts for every column, [A(gᵢ)H = HMᵢᵀ at every slot value i](ModularArithmetic/MatrixTuples/ColumnOrbitLinks.lean).
A single orbit matrix supplies all these equations.

For an in-range prefix and tail, [obtain the exact slot trace for one sign](ModularArithmetic/MatrixTuples/ColumnOrbitTrace.lean)
by finding a seed Z and reverse map D with W = HD and
(DH)B = Xᵀ. Here H is built from Z, W = UJ and B = L₀ is
the regular action with the marked coordinate set to the identity.

One can [compute the reverse map D from the seed](ModularArithmetic/MatrixTuples/ColumnOrbitCriterion.lean).
Check that the columns of W lie in the image of H, the rows
of Xᵀ lie in the row space of HB and W(HB) = HXᵀ.

The regular slot action factors as MᵢP, where P acts on the
other coordinates. Put Q = LPB. To [test the slot on a smaller space](ModularArithmetic/MatrixTuples/ColumnRestrictedSlotTrace.lean),
require PB = BQ, X = BTL, UJ = SR and RS = (QT)ᵀ.
The links for the lifted inverses gᵢ then take the form
A(gᵢ)S = S(LMᵢB)ᵀ for all marked values i.

On a regular span the basis B and reader L supply PB = BQ
and LB = I. Taking T = XᵘYʷ⁺¹ in the two factorizations
and keeping the restricted links gives [the exact slot trace for (BXL)ᵘ(BYL)ʷ⁺¹](ModularArithmetic/MatrixTuples/ColumnSpanSlotTrace.lean).
The first exponent may be zero. The second must be positive.

One can also [use a single weight per matrix code](ModularArithmetic/MatrixTuples/ColumnAtomTrace.lean).
For prime q, d ≥ 1 and q-integral selected coefficients, take
the N = (q^(6a + 1))^(d²) canonical lifts. With T, M and S as
above, put D = 8T(M + 1)(S + 1). Before dropping any weights,
check three bounds.

1. The sample mass at each required residue modulo q is within
   1/(4T) of the fixed trace.
2. The scaled and standard masses in the comparison above
   differ by at most 1/D at each accepted code.
3. Every weight on an uncovered code has magnitude at most
   1/((N + 1)D).

The proof then sets uncovered weights to zero. The remaining
weights determine the central weight table.

A p-integral right inverse for a p-integral block matrix A
[makes ev(A) pass the unit test modulo p](ModularArithmetic/MatrixTuples/PackedEvaluationUnit.lean) at any
unit basis eigenrow of positive precision.

For a resolved family, [supply right inverses only on the retained prefix](ModularArithmetic/MatrixTuples/PackedExpansionRows.lean).
Every later evaluation is automatically a well-formed matrix.

At the shared depth and required row precision, [derive the trace approximation](ModularArithmetic/MatrixTuples/ColumnResolvedExpansion.lean)
from these prefix data, a weight central on the units and a finite expansion
whose approximation errors and tail bound fit the prescribed tolerance.

For p-integral block matrices over a field, [recover the full power traces](ModularArithmetic/MatrixTuples/PackedTraceDetection.lean)
through exponent mh from matching evaluated signatures of length at
least mh. Compute the maximum depth over those powers before choosing
a unit basis eigenrow of sufficient precision.

For p-integral matrices similar over the field, [match signatures of every length](ModularArithmetic/MatrixTuples/PackedSimilarReadings.lean)
modulo pᵏ at any unit basis eigenrow of positive precision at least k.
The change of basis may have denominators at p.
For fixed data, the test coefficients are independent of V.

For V = ev(K) with K p-integral, [construct the test directly](ModularArithmetic/MatrixTuples/PackedResolvedReading.lean)
by clearing the entire coefficient column with one power of p.
For a ≥ m meeting the coefficient depth bound, read the scaled
coefficients at the chosen row and compose with the stable
projector polynomial from U.

With the same splitting, row and p-integral V,
[`evaluation_smith_corner`](ModularArithmetic/MatrixTuples/PackedEvaluationCommuting.lean)
shows that the lower left block of V in the Smith basis vanishes
at precision e + k.

Suppose K(U ⊗ I) = (U ⊗ I)A and p-integral U, V, W satisfy
UV ≡ pʳI and WU ≡ U ev(A) at the row precision. For the clearing
exponent c of K, put d = pᶜ⁺ʳ. Then [`reading_link`](ModularArithmetic/MatrixTuples/PackedReadingLink.lean)
gives ev(dK) ≡ dW at that precision.

Given a resolved field action A, the scaled section in the reading
above at precision s ≥ r + 1 proves that U has full rank over the
rationals. For K = (U ⊗ I)A(U⁻¹ ⊗ I), choose e to cover the transported
splitting and take ℓ = c + r and s = ℓ + 2(2e + k)
with k ≥ 1. Then [`reading_shear`](ModularArithmetic/MatrixTuples/ColumnReadingShear.lean)
gives a proper Smith cut, constant shear counts modulo pᵏ and
a vanishing lower left block of W modulo pᵉ⁺ᵏ.

For several readings take a [common exponent ℓ](ModularArithmetic/MatrixTuples/PackedReadingCommon.lean)
at least as large as each c + r. Multiplying each comparison by
p^(ℓ − c − r) gives ev(p^ℓK) ≡ p^ℓW at the original precision,
with the same local action W.

If ℓ ≤ ℓ′ and s ≥ ℓ′ + 2(2e + k), then
[restrict the normalized row and reading](ModularArithmetic/MatrixTuples/PackedReadingRestriction.lean)
to precision ℓ + 2(2e + k) for the individual frame. The eigenvalue
witnesses, coordinate matrices and local action stay the same.

For common bounds e, a and ℓ with a ≤ e, use a normalized row
of precision s ≥ ℓ + 2(2e + a + 1) to
[construct each shear frame](ModularArithmetic/MatrixTuples/PackedCommonReading.lean).
For two readings with the same polynomial code,
[evaluate inverse maps between their actions](ModularArithmetic/MatrixTuples/PackedReadingArrows.lean)
in the respective bases. If pᵃ clears both maps, the local arrows
compare the actions and projectors at precision 2e + a + 1.

For [two readings of the same action](ModularArithmetic/MatrixTuples/PackedReadingChange.lean),
the section congruences give full rank of both bases U and X.
If pᵃ clears (UX⁻¹) ⊗ I and (XU⁻¹) ⊗ I, their scaled evaluations
give the pair of local arrows at precision 2e + a + 1.

In this comparison, [bounding both section exponents by a](ModularArithmetic/MatrixTuples/PackedBoundedReadings.lean)
already guarantees that pᵃ clears both tensor changes of basis.

For a prime-dimensional action and an exact field quotient with a
rational section, [test a proposed pointwise monic power](ModularArithmetic/MatrixTuples/FrameFieldPowerPresentation.lean)
at the precision determined by the quotient and the constant coefficient.
The test needs an integral evaluation of the quotient and the residue path.

Given a nonzero proper invariant subspace in prime dimension,
[test the quotient at the shift selected by descent](ModularArithmetic/MatrixTuples/FramePrimeSplitting.lean).
A p-integral evaluation satisfying the residue path at the required row
gives a nonzero proper projector commuting with the original action.

## Companion intertwiners and kernels

A [first row](ModularArithmetic/MatrixTuples/PackedCompanionBound.lean)
determines each solution of `CX = XU` for companion `C`. Over a prime
field, if every first row occurs, this property passes to any
[split invariant frame](ModularArithmetic/MatrixTuples/PackedCompanionRestriction.lean)
by extending rows along its left inverse.

If `WY = YU`, the [kernel action](ModularArithmetic/MatrixTuples/PackedKernelRestriction.lean)
restricts `U` to the chosen basis of `ker Y` and inherits a full
companion count from `U`.

For a rectangle of square blocks, [check `BZ = ZC` block by block](ModularArithmetic/MatrixTuples/PackedCopiesBlocks.lean)
to intertwine direct sums of copies of `B` and `C`.

To count invariant images killed by a rectangular matrix, first
[transport equality of images through a frame](ModularArithmetic/MatrixTuples/PackedFrameImageEmbedding.lean).
[Pass to kernel coordinates](ModularArithmetic/MatrixTuples/PackedKernelFrameImages.lean)
and [match the image indices](ModularArithmetic/MatrixTuples/PackedKernelImageIndex.lean).
[The filtered count](ModularArithmetic/MatrixTuples/PackedKilledImageCount.lean)
counts each image once.

For a matrix whose transpose is a companion, [pair every commuting
operator with its transpose](ModularArithmetic/MatrixTuples/PackedHankelCommutant.lean)
using the same Krylov matrix. [Compute each block](ModularArithmetic/MatrixTuples/PackedSquareBlockActions.lean)
to compare products with diagonal copies on either side.

If a power of two divides the modulus but does not divide `p+1`, use
[the odd-power test](ModularArithmetic/OppositeOrderSquare.lean)
to deduce that the order of `−p` is even and that `p` raised
to this order is a square.

[Read a homogeneous system block by block](ModularArithmetic/MatrixTuples/PackedStackKernel.lean).
If every bounded column killed by a square matrix is zero,
[compute its inverse](ModularArithmetic/MatrixTuples/PackedColumnKernel.lean)
over any modulus at least two.

[Repack adjacent column blocks separately](ModularArithmetic/MatrixTuples/PackedHorizontalReduction.lean)
for any two positive moduli. The left block must fit its allotted width.

[Project a stack of rectangular blocks](ModularArithmetic/MatrixTuples/PackedStackProjection.lean)
using a size bound and projection identity for each source block.

[Read one output block of a stacked product](ModularArithmetic/MatrixTuples/PackedStackKernel.lean)
for any number of columns of the right factor. For a single column,
`rowBlock_column_coef` gives the position of each digit.

[Change basis in a filtered image list](ModularArithmetic/MatrixTuples/PackedKilledImageBasis.lean)
by mapping frames forward and back. Only their image indices must
agree on the return trip.

[Extend a frame one block at a time](ModularArithmetic/MatrixTuples/PackedFrameGrowth.lean)
while retaining the original columns. When the result is a full invariant
frame, [its inverse](ModularArithmetic/MatrixTuples/PackedFrameCompletion.lean)
takes those columns to the corresponding coordinate vectors.

[Read the prescribed columns after multiplication](ModularArithmetic/MatrixTuples/PackedFrameLeading.lean).
[Reduce the product to a smaller modulus](ModularArithmetic/MatrixTuples/PackedReduction.lean)
to [test the two powers of p](ModularArithmetic/MatrixTuples/PackedFramePowers.lean)
using only the leading residues at minimal depth.

[Restrict a direct sum to its first blocks](ModularArithmetic/MatrixTuples/PackedCopiesHead.lean)
to show that [a change of basis within each block](ModularArithmetic/MatrixTuples/PackedFrameAdjustment.lean)
preserves the leading test at every depth.

[Gain one factor in a matrix congruence](ModularArithmetic/MatrixTuples/PackedCongruenceGain.lean)
to exclude a nonzero left annihilator. This gives a
[computed inverse at every power of the modulus](ModularArithmetic/MatrixTuples/PackedBasisLift.lean)
from invertibility after reduction.

For p ≥ 2 and 1 ≤ d ≤ s, [lift a basis change from pᵈ to pˢ](ModularArithmetic/MatrixTuples/PackedBasisSection.lean).
Lift the forward matrix entrywise and compute its inverse at
precision s. Both reduce to the original matrices. Conjugating
before reduction gives the same code as conjugating afterwards.

## Quadratic characters and the Jacobi transform

[Quadratic orthogonality](ModularArithmetic/QuadraticOrthogonality.lean) counts
both signs modulo an odd prime `p`. The [weighted window bound](DirichletCharacters/QuadraticCharacterWindows.lean)
uses this count to give the error `⌊p/2⌋ · G(s)` for a window starting at `s`
with nonincreasing weights `G`. A principal twist of positive coprime
modulus `Q` multiplies the count by `φ(Q)`.
[Legendre correlation](ModularArithmetic/LegendreCorrelation.lean)
computes the complete correlation of two shifts.
The [quadratic twist on a progression](DirichletCharacters/TwistedResidue.lean)
reduces to the progression indicator at nonunits. In particular, the
ramified prime power `d^φ(q)` has positive harmonic weight for prime
`d` coprime to `q ≥ 1` once the mesh is covered.

For a prime `d ≡ 7 mod 8`, [every prime divisor of `2(d+1)` splits](DirichletCharacters/Jacobi/JacobiSplitTwist.lean).
At odd primes [reflect the numerator to `−d`](DirichletCharacters/Jacobi/TwistPrimeReciprocity.lean).
The [second supplement](DirichletCharacters/Jacobi/TwistPrimeResidues.lean) handles two.

[Dyadic refinement](DirichletCharacters/DyadicCharacterWindows.lean)
bounds the change in a window when its weights gain precision. On a
whole number of periods, equal positive and negative counts let the
error estimate use the mass of just one sign.

The [Jacobi character](DirichletCharacters/Jacobi/JacobiCharacter.lean)
is defined by prime valuations. For an odd squarefree modulus `M > 1`,
[`squarefree_energy_le`](DirichletCharacters/Jacobi/JacobiSquarefreeEnergy.lean)
bounds the sum of squares of the transformed row by `M` times the input
sum of squares. The [imprimitive bound](DirichletCharacters/Jacobi/JacobiImprimitiveBound.lean)
applies a [Möbius expansion](ArithmeticFunctions/Mobius/CoprimePrefix.lean)
to prefix sums at moduli of the form `d b²` with squarefree `d`.

## Finite character tables

The [residue table](../Algebra/GroupAlgebra/EvaluatorTable.lean) groups weighted
terms by their residue modulo `q`. Evaluating this table recovers the truncated
character sum. The [table window identity](DirichletCharacters/CharacterTableWindows.lean)
splits a row supported on units at any `N ≤ M`. The last `M − N` terms
form a weighted window starting at `N+1`. At exponent one, the
[real-character evaluator](DirichletCharacters/Real/RealCharEvaluatorOne.lean)
rounds each reciprocal down to a multiple of `2^(−K)`. The resulting signed
sum differs from the exact sum by at most `N/2^K` through cutoff `N`.

The [quadratic tail estimate](DirichletCharacters/Real/EvaluatorTail.lean)
uses the first omitted weight and the number of residues of each sign. The
[unit identities](DirichletCharacters/Real/MeanZeroBridge.lean) also apply to
a [quadratic twist](DirichletCharacters/Real/TwistVector.lean). For coprime
moduli `d` and `Q` with `d` an odd prime, the
[twisted tail](DirichletCharacters/Real/TwistTail.lean) uses the sign count
`⌊d/2⌋ · φ(Q)`. For `q = dQ`, the [fixed observation at one](DirichletCharacters/Real/TwistedEvaluatorOne.lean)
has margin `23/(64q)`. Its [later, finer observations](DirichletCharacters/Real/TwistedEvaluatorOneEnclosure.lean)
retain a margin of at least `22/(64q)`.

## Quartic characters

For a prime `p = 4m + 1`, [the quartic character](ModularArithmetic/QuarticCharacter.lean)
classifies a unit `c` by the fourth root of unity `c^m mod p`. The theorem
`qor_split_at` shows that exactly one indicator is set for a unit and
all four vanish for a nonunit. [Quartic orthogonality](ModularArithmetic/QuarticOrthogonality.lean)
counts `m` residues in each class. The opposite classes therefore cancel
in the real and imaginary parts of the sum over a full period.

The theorem [`lift`](ModularArithmetic/QuadraticRootLift.lean) constructs a nilpotent root of X² − X + t modulo any divisor of tᵏ by iterating x ↦ t + x² from zero k times.

The theorem [`corrected`](ModularArithmetic/QuadraticRootPrecision.lean) exhibits a signed correction for the lifted root modulo P times any divisor of the quadratic norm.

The theorem [`traceKernel_symm`](ArithmeticFunctions/Ramanujan/TraceKernel.lean) proves symmetry of the Ramanujan trace entries for arbitrary exponents and any positive conductor.

The theorem [`coefficients`](ArithmeticFunctions/Ramanujan/TraceBoxSupport.lean) recovers the integral coefficients from each accepted slot using the Ramanujan matrix.

The theorem [`trace_at`](ArithmeticFunctions/Ramanujan/TraceBoxPairing.lean) identifies each binary summand for two supported words with the reduced quadratic trace quotient.

The theorem [`accepts_of_admissible`](ArithmeticFunctions/Ramanujan/TraceBoxArrays.lean) carries both congruences from the original coefficient array to any representing word. The converse recovers both tests on the array.

The theorem [`trace_on_input`](ArithmeticFunctions/Ramanujan/TraceBoxComponents.lean) computes one pairing summand on the integral columns that present the original arrays.

The theorem [`pairing_on_arrays`](ArithmeticFunctions/Ramanujan/TraceBoxCharacter.lean) identifies the binary exponent on supported words with the sum of trace digits computed directly from their integral coordinates, reduced modulo two.

The theorem [`lattice_of_admissible`](ArithmeticFunctions/Ramanujan/TraceBoxDualSupport.lean) characterizes admission in every slot by a quadratic power and integral pairings with all signed vectors for the Ramanujan matrix.

The theorem [`word_represents`](ArithmeticFunctions/Ramanujan/TraceBoxWordData.lean) decodes a word into the original signed array. The same module reads its two integral columns.

The theorem [`word_layout`](ArithmeticFunctions/Ramanujan/TraceBoxWordLayout.lean) constructs an integral presentation of every accepted word and proves the lattice conditions for its columns.

## Catalogs and ledgers

- [`MODULES.md`](MODULES.md) — catalog of 1,894 non-GRH modules, including the Dirichlet character modules.
- [`GRH/README.md`](GRH/README.md) — overview and family-by-family map of the WIP GRH formalization.
- [`GRH-CLAIMS.md`](../../../GRH-CLAIMS.md) & [`NUMBER-THEORY-CLAIMS.md`](../../../NUMBER-THEORY-CLAIMS.md) — claim-level audits.
