# `AnalyticNumberTheory/HarmonicSums`

Back to [`AnalyticNumberTheory/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **462 Lean modules** across 2 subdirectories. Elementary harmonic-sum bounds and the constructive divergence of prime reciprocals.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Elementary/` | 61 | [Weighted harmonic-mean level targets, upper-window readback, and class-one balance](Elementary/WeightedLevelTargetAndClassBalance.lean). [Round harmonic weights](Elementary/HarmonicWeightRounding.lean) and [compare two meshes](Elementary/HarmonicWeightMesh.lean). Harmonic sum identities, Abel summation, and logarithmic power-of-two bounds. |
| `PrimeReciprocals/` | 401 | [Pure logarithmic-sign and cancelled-log general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiLogSignPackage.lean). [Cross-field normalized-product general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiNormalizedProductPackage.lean). [Cleared family-place modular-inverse general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiFamilyPlacesPackage.lean). [Automatic dyadic-root product general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiAutoRootProductPackage.lean). [Diagonal-prefix scaled general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiPrefixPackage.lean). [Degree-compressed mixed general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiCompressedPackage.lean). [Mixed right-changed general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiMixedPackage.lean). [Prescribed prime-power-product general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiPrescribedPackage.lean). [Pure `minValScan` short-column general-rank `(r, v)` Voronoi witness packages (zero `V_D`/`V_G`/`V_Z`)](PrimeReciprocals/GeneralRankVoronoiScanPackage.lean). [Weighted column-shift and constant-scalar general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiWeightedPackage.lean). [Factorized, `r`-independent general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiFactorizedPackage.lean). [Zero-solver-root coefficient and full-rank general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiCoefficientPackage.lean), [Automatic strict-remainder and power-basis general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiStrictBasisPackage.lean), [Root-independent polynomial coefficient table general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiPolynomialTablePackage.lean), [Sample-floor nonvanishing cross-Gram general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiFloorNonvanishingPackage.lean), [Paired cross-Gram solver-grid general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiCrossGramPackage.lean), [Single-query root-cap general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiSingleRootCapPackage.lean), [Bézout-certified separable-grid general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiBezoutGridPackage.lean), [Shared-grid corrected-Gram general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiSharedGridGramPackage.lean), [Single-rank corrected-Gram general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiSingleRankGramPackage.lean), [Local-conjugation general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiLocalConjugationPackage.lean), [Corrected-height general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiCorrectedHeightPackage.lean), [Projected Hecke general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiProjectedHeckePackage.lean), [Mesh-ledger general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiMeshLedgerPackage.lean), [Windowed general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiWindowedWitnessPackage.lean), [Complete general-rank `(r, v)` Voronoi witness packages](PrimeReciprocals/GeneralRankVoronoiCompleteWitnessPackage.lean), [End-to-end general-rank `(r, v)` Voronoi least-sample witness packages](PrimeReciprocals/GeneralRankVoronoiLeastSamplePackage.lean), [End-to-end general-rank `(r, v)` Voronoi sampled-quotient Gram comparisons](PrimeReciprocals/GeneralRankVoronoiSampledQuotient.lean), [General-rank `(r, v)` prescribed quotient-by-ceiling Gram cross comparisons with Voronoi and class-number discounts](PrimeReciprocals/GeneralRankVoronoiQuotientComparison.lean), [General-rank `(r, v)` Gram-lift-prime cancellation with Voronoi and class-number discounts](PrimeReciprocals/GeneralRankVoronoiGramCancellation.lean), [General-rank `(r, v)` signed prime-order budgets for enlarged class numbers and Voronoi charges](PrimeReciprocals/GeneralRankClassAndVoronoiPrimeBudget.lean), [Multi-charge harmonic valuation bounds and two-sided sandwiches for enlarged class numbers and Voronoi charges](PrimeReciprocals/EnlargedClassAndVoronoiMultiChargeBounds.lean), [Harmonic-logarithm valuation bounds, column bounds, and rational-rate estimates for enlarged class numbers and trace-order indices](PrimeReciprocals/ClassNumberHarmonicValuationBounds.lean), [Model-level multi-prime lifting, non-Wieferich / mod-`8` class-number divisibility, weighted index bounds, and Voronoi coupling](PrimeReciprocals/MultiPrimeClassNumberAndIndexBounds.lean), [Class-number Lagrange divisibility, Euler permutation-sum annihilation, and prime-power character tower collapse](PrimeReciprocals/ClassNumberLagrangeAndTowerCollapse.lean), [Exact cyclic character subgroup orders, represented quotients of order `R`, ideal/kernel evaluation, and single-large-prime forcing](PrimeReciprocals/CyclicCharacterExactOrder.lean), [prime-power character tower compatibility and cyclic Voronoi valuation ceilings and forcing](PrimeReciprocals/CyclicCharacterValuationBounds.lean), [constructive CRT cyclic character combination and `twistAgreement`-driven `term`/`charge` divisibility](PrimeReciprocals/CyclicCharacterAgreementDivisibility.lean), [cyclic character combinators, automatic `< R` bound, and cocycle-free `term`/`charge` divisibility](PrimeReciprocals/CyclicCharacterTwistDivisibility.lean), [prime-power cyclic norm characters and auxiliary-prime-free `Voronoi.primeZeros`](PrimeReciprocals/PrimePowerNormCharacters.lean), [cyclic norm characters and concrete `OnClasses` realizations](PrimeReciprocals/CyclicNormCharacters.lean), and [primitive-logarithm characters from `integralCycle`, `Conductor`, and `SplitFamily`](PrimeReciprocals/IntegralCyclePrimitiveCharacters.lean). [Compare the product with four height contributions](PrimeReciprocals/SignedPrimeProductComparison.lean). [Read the total charge from a single product](PrimeReciprocals/SignedPrimeVolumeProduct.lean). [Find the least rational correction](PrimeReciprocals/SignedPrimeLeastCorrection.lean). [Transfer the signed estimate through a scaled norm](PrimeReciprocals/SignedPrimeNormTransfer.lean). [Compare the common plane at a larger binary exponent](PrimeReciprocals/SignedPrimeDyadicPlane.lean). [Remove the unit corrections from the residual comparison](PrimeReciprocals/SignedPrimeUnitResidual.lean). [Distribute the volume charge exactly across all lifts](PrimeReciprocals/SignedPrimeAggregateUniform.lean). [Derive aggregate local bounds from scalar comparisons](PrimeReciprocals/SignedPrimeAggregateBounds.lean). [Preserve each signed valuation in the scalar reduction](PrimeReciprocals/SignedPrimeScalarReduction.lean). [Charge the level comparison on rational scalars](PrimeReciprocals/SignedPrimeScalarCharges.lean). [Remove the auxiliary metrics from the level charge](PrimeReciprocals/SignedPrimeCompactCharges.lean). [Use the exact charge of the two determinants](PrimeReciprocals/SignedPrimeDeterminantCharges.lean) and [compare the rows at a fixed mesh](PrimeReciprocals/SignedPrimeRowBound.lean). [Account for the change in the weighted row](PrimeReciprocals/SignedPrimeFiniteRowChange.lean). [Measure the multiplier directly](PrimeReciprocals/SignedPrimeLiftFactors.lean). [Compute the comparison rows from lift tests](PrimeReciprocals/SignedPrimeLiftPrices.lean). [Bound the jet digits](PrimeReciprocals/HarmonicJetBits.lean). [Combine the signed row estimates](PrimeReciprocals/SignedPrimeBalancedRows.lean) and [evaluate the plane fees](PrimeReciprocals/SignedPrimeProjectionPlaneFees.lean). [Verify the repeated plane tests](PrimeReciprocals/SignedPrimeProjectionPlaneTests.lean). [Realize a sharp projection bound on a plane](PrimeReciprocals/SignedPrimeProjectionPlaneWindow.lean). [Use integral entries](PrimeReciprocals/SignedPrimeIntegerPrice.lean). [Charge the projection by an index difference](PrimeReciprocals/SignedPrimeProjectionIndex.lean). [Test integral extensions by row spans](PrimeReciprocals/SignedPrimeProjectionRowSpan.lean). [Construct the excluded space from tests at the places](PrimeReciprocals/SignedPrimeProjectionSections.lean). [Construct the saturated input from orthogonality equations](PrimeReciprocals/SignedPrimeProjectionKernel.lean). [Use a shared auxiliary root for the two slot families](PrimeReciprocals/SignedPrimeShiftSlots.lean). [Charge defect ranks](PrimeReciprocals/SignedPrimeProjectionWeighted.lean) or [bound the signed valuation sum directly](PrimeReciprocals/SignedPrimeProjectionTotal.lean). [Restrict an ambient flag to the saturated target](PrimeReciprocals/SignedPrimeProjectionAmbient.lean). [Bound the two floors together](PrimeReciprocals/PrimePowerMixedBound.lean) and [select clearing operators using common flags](PrimeReciprocals/SignedPrimeProjectionFlags.lean). [Read the cyclic divisors from integral quotients](PrimeReciprocals/SignedPrimeQuotientSlots.lean). [Combine a dyadic and a valuation allowance](PrimeReciprocals/PrimePowerMixed.lean) for [the local projection costs](PrimeReciprocals/SignedPrimeProjectionAllowance.lean). [Supply cyclic tests by torsion elements](PrimeReciprocals/SignedPrimeTorsionSlots.lean). [Bound a product with dyadic prime exponents](PrimeReciprocals/PrimePowerDyadic.lean). [Choose a least common bound for the images](PrimeReciprocals/SignedPrimeProjectionMaximum.lean). [Clear each projection locally](PrimeReciprocals/SignedPrimeProjectionOperators.lean) using [one operator per pair and prime](PrimeReciprocals/SignedPrimeProjectionEntries.lean). [Estimate a cyclic factor](PrimeReciprocals/SignedPrimeCyclicWitness.lean), [generate the test data](PrimeReciprocals/SignedPrimeCyclicProgram.lean) and [derive the slot tests](PrimeReciprocals/SignedPrimeCyclicSlots.lean). [Read the valuation of a powered norm](PrimeReciprocals/SignedPrimePowerReadings.lean). [Infer nonvanishing of both level quotients](PrimeReciprocals/SignedPrimeLevelNonzero.lean). [Test a monic product by its remainder](PrimeReciprocals/SignedPrimeMonicProducts.lean). [Choose the common clearing power](PrimeReciprocals/SignedPrimeCommonPower.lean). [Read both levels in their original coordinates](PrimeReciprocals/SignedPrimeRawLevels.lean). [Recover both images from the Gram and pairing data](PrimeReciprocals/SignedPrimeLevelImages.lean). [Compare exact norm columns to level products](PrimeReciprocals/SignedPrimeLevelProducts.lean). [Bound the paired indices](PrimeReciprocals/SignedPrimeIndexedDigits.lean). [Read algebraic valuations from the level scalars](PrimeReciprocals/SignedPrimeLevelSlots.lean). [Construct the level fibers](PrimeReciprocals/SignedPrimeLevelModel.lean) and [compare explicit determinant products](PrimeReciprocals/SignedPrimeLevelComparison.lean). [Compare the local readings with one fraction](PrimeReciprocals/SignedPrimeValueReadings.lean). [Sum dyadic errors](PrimeReciprocals/SignedPrimeDyadicFactors.lean) [after clearing the valuations](PrimeReciprocals/SignedPrimeDyadicSlots.lean) and [use algebraic factors](PrimeReciprocals/SignedPrimeAlgebraicSlots.lean). [Pad a signed row](PrimeReciprocals/SignedPrimePaddedRows.lean) and [test a dyadic price](PrimeReciprocals/SignedPrimeBinaryPrice.lean). [Specialize the norm comparison to unit factors](PrimeReciprocals/SignedPrimeUnitNorms.lean). [Price the rational multiplier directly](PrimeReciprocals/SignedPrimeMultiplierPrice.lean). [Use cyclic evaluations for squared ratios](PrimeReciprocals/SignedPrimeEvaluationRatios.lean). [Compare two evaluations](PrimeReciprocals/SignedPrimePairedEvaluation.lean), [test cyclic differences](PrimeReciprocals/SignedPrimeCyclicEvaluation.lean) and [deduce nonvanishing](PrimeReciprocals/SignedPrimeRatioGuards.lean). [Charge indexed valuation errors](PrimeReciprocals/SignedPrimeIndexedValuation.lean). [Sum the dyadic remainder](PrimeReciprocals/SignedPrimeDyadic.lean) and [combine it with an integer valuation bound](PrimeReciprocals/SignedPrimeValuationBound.lean). [Use one integral correction for all ratios](PrimeReciprocals/SignedPrimeConstantRatios.lean). [Apply both pairing tests under a common index](PrimeReciprocals/SignedPrimeIndexedPairings.lean). [Compare the two residual pairings](PrimeReciprocals/SignedPrimePairings.lean) and [bound the multiplier mesh by its numerator and denominator](PrimeReciprocals/SignedPrimeMultiplierMesh.lean). [Compare two proportional auxiliary norms](PrimeReciprocals/SignedPrimeAuxiliaryNorm.lean), [include a natural prime row](PrimeReciprocals/SignedPrimeUnitCost.lean) and [price the multiplier separately](PrimeReciprocals/SignedPrimeMultiplier.lean). [Combine the matrix and scalar comparisons](PrimeReciprocals/SignedPrimeLiftComparison.lean). [Price the chain scalar using proportional squared norms](PrimeReciprocals/SignedPrimeChainNorm.lean). [Sum the four charges](PrimeReciprocals/SignedPrimeFourFactors.lean) and [combine prime majorants](PrimeReciprocals/SignedPrimeCombinations.lean). [Price the scalar from individual coefficient blocks](PrimeReciprocals/SignedPrimeChainRatios.lean). [Use a square of ratios with a local unit](PrimeReciprocals/SignedPrimeSquareRatios.lean). [Separate the four factors of the inverse Gram ratio](PrimeReciprocals/SignedPrimeProjectionRatio.lean). [Compare restricted diagrams by their compression images](PrimeReciprocals/SignedPrimeDiagram.lean). [Price projected determinant families from a common divisor](PrimeReciprocals/SignedPrimeProjectedHeight.lean). [Price a divisor from its logarithm](PrimeReciprocals/SignedPrimeExactDivisor.lean). [Increase unsigned mass while preserving the signed price](PrimeReciprocals/SignedPrimePadding.lean). [Compare two factored chains prime by prime](PrimeReciprocals/SignedPrimeChain.lean). [Transfer prices using denominator support](PrimeReciprocals/SignedPrimeTail.lean). [Price an integral multiple](PrimeReciprocals/SignedPrimeIntegral.lean) and [clear each member of a family separately](PrimeReciprocals/SignedPrimeClearedFamily.lean). [Count prime factor digits](PrimeReciprocals/PrimeFactorDigits.lean), [price a common divisor](PrimeReciprocals/SignedPrimeDivisor.lean) and [apply the bound to projected pairings](PrimeReciprocals/SignedPrimeProjectedDivisor.lean). [Control the mass of a nonnegative row](PrimeReciprocals/SignedPrimeNonnegative.lean). [Track both signs](PrimeReciprocals/SignedPrimeMass.lean), [bound positive mass](PrimeReciprocals/SignedPrimePositive.lean) and [price a difference](PrimeReciprocals/SignedPrimeDifference.lean). [Use common prime bounds](PrimeReciprocals/SignedPrimeDominance.lean) for [projected determinant families](PrimeReciprocals/SignedPrimeProjection.lean). [Families and squares](PrimeReciprocals/SignedPrimeFactors.lean). [Transfer a height along a rational multiplier](PrimeReciprocals/SignedPrimeTransfer.lean). [Specialize one estimate to each factor](PrimeReciprocals/SignedPrimeSpecialization.lean). [Products of arbitrary length](PrimeReciprocals/SignedPrimeFamily.lean). [Price a signed product](PrimeReciprocals/PrimeLogarithmRate.lean) from [a finite table](PrimeReciprocals/SignedPrimeTable.lean) and [bound the rounding error](PrimeReciprocals/SignedPrimeTableRate.lean). [Prime exponents and their logarithmic weights](PrimeReciprocals/PrimeLogarithmTable.lean). [Approximate a power](PrimeReciprocals/HarmonicLogarithmPower.lean) and [bound the error for a finite product](PrimeReciprocals/HarmonicLogarithmProduct.lean) using only the exponents on its support. [Combine signed heights before rounding](PrimeReciprocals/SignedPrimeHeight.lean). [Signed prime columns](PrimeReciprocals/PrimeLogarithmColumn.lean). [Signed logarithmic heights](PrimeReciprocals/RationalPrimeProductLogarithm.lean). Factor-vector reconstruction, local factors, and Euler domination proving ∑_{p ≤ N} 1/p diverges quantitatively. |

## The endpoint of a harmonic interval

[Bound both logarithm meshes from below](Elementary/HarmonicEndpointFloor.lean).
Use `endpoint_floor` for `p ≥ 2`, `B ≥ 4` and `F ≥ 4B`. Use
`lower_mesh_floor` for `M ≥ 1` and `b ≥ 2³⁴`.

[Bound each doubling](Elementary/HarmonicDyadicSharp.lean)
by `17F/24` using a quadratic majorant for the individual terms.
For `L = S(Bb,F) ∸ S(B,F)` and the strict binary length `d`
of `b`, the [endpoint estimate](Elementary/HarmonicDyadicEndpoint.lean)
gives `4(BL + F) ≤ 3dBF` when `B ≥ 24`.

[Bound the square and cube of the upper endpoint](Elementary/CubicLogarithmBudget.lean).
The square costs at most 101 units, leaving six of the 107 units in reserve.

[Compare two upper endpoints](Elementary/CubicLogarithmComparison.lean)
when the new one is at most `1/192` above the first and `K ≤ mC`.

[Transfer the cubic cost between meshes](Elementary/CubicLogarithmMeshes.lean).
The source mesh can be any `M ≥ 192` with horizon `M(b+1)`.

## Repeated labels in a harmonic sum

[Bound an unsorted sum of reciprocals](Elementary/HarmonicMultiplicity.lean) by `d(k+1)` for
labels below `2^k` repeated at most `d` times.

[Choose one exponent for the label bound and the precision](Elementary/HarmonicErrorBudget.lean)
to keep the amplified sum of errors at most one half.

[Control determinant errors in an Euler chain](Elementary/HarmonicEulerChain.lean) with
entrywise tolerances `U/(2^V qᵢ)`. The multiplicity and dyadic
cutoff bounds give the required total error estimate.

[Obtain the local Euler factor from reindexed sums](Elementary/HarmonicEulerApproximation.lean).
Two common sum bounds supply the entry and error estimates, with
a separate reindexing allowed for each cell.

[Bound the initial entries using a sieve step](Elementary/SieveInitialBound.lean) and
the bound on the total damped weight.

[Deduce the two sieve sum bounds from a common position estimate](Elementary/RankedMass.lean)
for lists of length C·2^(mV).

[Build a sieve step from cell lists](Elementary/HarmonicSieveCell.lean) by comparing removed
terms to the scaled terms at the inverse row.

[Construct a sieve step by deleting matched contributions](Elementary/HarmonicSieveDeletion.lean)
with one matching of list positions for every cell.

[Read matrix cells as selected sums over a common table](Elementary/HarmonicMaskedCells.lean)
and identify removed contributions by comparing their tests.

[Build a sieve step from nested selections and a partial matching](Elementary/HarmonicMatchedStep.lean)
by checking the product sizes, the cutoff and the inverse row test.

[Prove the terminal identity from the last selection](Elementary/HarmonicLastCell.lean)
when only one size-one term survives on the diagonal.

[Construct all stage matrices from the same selection test](Elementary/HarmonicTableProgram.lean)
and use the final diagonal selection to prove the terminal identity.

[Use stopping stages and column labels to select sieve terms](Elementary/HarmonicLabelSelection.lean).
A sole surviving position of size one fixing all labels supplies
the final diagonal selection.

[Check a sieve step by the action on sizes and labels](Elementary/HarmonicLabelProduct.lean)
and identify the removed positions from their stopping stages.

[Compute stopping stages by searching for quotient indices](Elementary/HarmonicDivisionSearch.lean)
below the table length, with padding inactive from the start.

[Recognize a removal at step t](Elementary/HarmonicFirstDivisor.lean) from a first hit at t.

[Transport the first divisor test through multiplication](Elementary/HarmonicDivisionProduct.lean)
using inverse maps and agreement on earlier quotient tests.

[Recover a division step from multiplication](Elementary/HarmonicMultiplicationTable.lean)
by searching for preimages and checking cancellation only for
outputs inside the table.

[Bound the loss in one reciprocal sieve step](Elementary/HarmonicReciprocalDeletion.lean)
by matching removed positions to active sources.
To see why the two totals agree, put the weight removed at position
`j` in cell `(i,j)` when multiplying source `i` gives `j`. All other
cells are zero. Each row and column has at most one nonzero entry.
Summing by rows gives the loss indexed by source. Summing by columns
gives the loss indexed by removed position.
[Finite Fubini](../../Analysis/RationalArithmetic/FiniteSums/Reindexing/GaussianRationalFubini.lean)
equates the two sums inside iPRA.
The [partial reindexing theorem](../../Analysis/RationalArithmetic/FiniteSums/Reindexing/GaussianRationalPartialReindex.lean)
and its [rational version](../../Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalPartialPullback.lean)
apply this argument even when some products lie outside the table.

[Compute the sum of surviving reciprocals](Elementary/HarmonicReciprocalSum.lean) and
evaluate it when only the unit survives.

[Extract a linear bound in k](Elementary/HarmonicDyadicMesh.lean) from an upper bound
on the harmonic sum at mesh `2^k`.

[Compare a prefix of active reciprocals with dyadic integer parts](Elementary/HarmonicReciprocalMesh.lean)
using the size cap `uᵢ ≤ C(i+1)` on that prefix.

## Comparing two reciprocal weights

For `1 ≤ X ≤ Y` and `1 ≤ j ≤ Y`, multiply the change in the clipped
weight `max(1/j − 1/T, 0)` from `T = X` to `T = Y` by `XY`. Its
[integer part](Elementary/ReciprocalWindow.lean) is
`⌊XY / max(X,j)⌋ − X`. At primes this gives a
[lower bound for the weighted change](PrimeReciprocals/PrimeWindowWeight.lean)
on a common harmonic mesh. An inequality between integer products gives a
[comparison of their logarithm sums](PrimeReciprocals/HarmonicLogarithmComparison.lean).
The [mesh estimate](Elementary/ReciprocalWindowBudget.lean) bounds
the total rounding cost using the exponent sum and the two cutoffs.

The same [product of integer powers](Elementary/ReciprocalWindowProduct.lean)
can be regrouped by initial segments. To retain higher powers of
each prime, [sum the inverse-square bound](Elementary/ReciprocalSquareBound.lean),
[estimate the additional product](Elementary/ReciprocalWindowPowers.lean)
and [pay for it in the exponent](Elementary/ReciprocalWindowPowerCost.lean).
The [total exponent](Elementary/ReciprocalWindowFactorial.lean) at a prime
can be read from `(XY)!` and two correction sums of length `X`.
For any natural weights on the primes through `Y`, [multiply these
identities](Elementary/ReciprocalWindowProjection.lean) to factor the
weighted product of the corresponding prime parts of `(XY)!`.
The [weighted product criteria](Elementary/WeightedReciprocalWindowCriteria.lean)
split these products into prime-only versus higher-power and layers versus
excess factors, relate the prime-only product to initial-segment layers, and
derive the product, layer, class, and factorial comparison equivalences.

## A rational multiplier on a fixed mesh

[Combine clearing below the cutoff with a nonnegative tail](PrimeReciprocals/SignedPrimeIntegral.lean).
Given real and local comparisons and room for the transfer,
[bound the signed height](PrimeReciprocals/SignedPrimeMultiplierTransfer.lean)
using either the size of the row difference or a binary size bound
on the rational multiplier.

For two transfers in positive dimensions,
[compute a common mesh bound](PrimeReciprocals/SignedPrimeMultiplierBudget.lean)
from the rational multipliers before choosing the prime cutoff and signed rows.

For a rational norm `q` of a multiplier of degree `g` and clearing
`gd`, [add `d vₚ(q)`](PrimeReciprocals/SignedPrimeNormRow.lean)
to the residual fee at each prime. This preserves the exact mean
valuation. A real bound, a nonnegative valuation tail and a single
mesh allowance suffice to transfer the residual price.

[Realize the aggregate as a column](PrimeReciprocals/SignedPrimeNormColumn.lean)
whose first entry gives the prescribed total. Any positive column
length yields the same exact reading and local comparison.

[Read both sums for a constant family](PrimeReciprocals/SignedPrimeConstantSums.lean).
The real cost grows with the length, while the fee vanishes at every index.

[Quantify over all index codes](PrimeReciprocals/SignedPrimeAllIndices.lean).
The first projection must be below the bound and the second must
equal the original parameter. The resulting formula supplies
the test directly in the indexed context.

[Combine a valuation and a dyadic error](PrimeReciprocals/SignedPrimePooledFees.lean).
For `1 ≤ G ≤ 2^J` the weighted cost of
`hZA νₚ(G) + floor(hC/2^p)` is at most `hF(2ZAJ + 2C)`
on the logarithm column with `F = L!`. A real reserve can pay
for an extra row in a balanced comparison.

[Test the threshold before rounding](PrimeReciprocals/SignedPrimePooledThreshold.lean).
The test charges the signed row `m` times and the pooled error once.
When `m ≥ 1`, repeating their sum covers this amount. Both extra
dyadic charges are nonnegative.

[Read a uniform row at the indexed scale](PrimeReciprocals/SignedPrimeUniformIndex.lean).
The value at a code uses its second projection. The weighted
total is the original signed sum under the same substitution,
so one upper bound applies at every index.

[Add one uniform fee to indexed comparisons](PrimeReciprocals/SignedPrimeUniformBudget.lean).
Prove the bound `total s E ≤ cFq` once. At each index, check the
real reserve `b + Kq ≤ a` to pay for the extra row `E`.

[Introduce the universal index test](PrimeReciprocals/SignedPrimeIndexIntroduction.lean).
Deriving `allIndices m A` in the original context is equivalent
to deriving `A` in the indexed context. The introduction rule
also transports hypotheses with quantifiers.

[Choose local error data before the prime](PrimeReciprocals/SignedPrimeLocalErrors.lean).
Given `1 ≤ G ≤ 2^J` and `2ZAJ + 2C ≤ vN`, the common weighted
fee at clearing `c` is at most `cFvN` on a logarithm column
with `F = L!`.

[Choose a signed constant price](PrimeReciprocals/SignedPrimeConstantPrices.lean).
For `UF ≥ 1` the price `floor(KH/(UF))` passes the test at every
index. The real sum is the number of entries times the price,
and each finite charge vanishes.

[Use a formula independent of the index](PrimeReciprocals/SignedPrimeConstantIndex.lean).
The formula implies the test at all indices. A positive count
allows recovery at index zero.

[Combine signed allowances](PrimeReciprocals/SignedPrimeTwoAllowances.lean).
If `aX + bY` dominates a row at primes and the scaled totals
of `X,Y` are at most `γ,Q`, the scaled prime logarithm sum of
that row is at most `aγ + bQ`.

[Price repeated valuations](PrimeReciprocals/SignedPrimeValuationCopies.lean).
For `1 ≤ d ≤ 2^H` the weighted total of `u` copies is at most
`u·L!·H`, assuming a positive mesh `M` and `MN ≤ L`.

[Use the prime factors of the factorial](PrimeReciprocals/PrimeDigitCharge.lean) to bound
the sum of the charges by `6LX` for `X ≤ 2^L`.

[Use a cutoff of at least `12rL`](PrimeReciprocals/PrimeFamilyCutoff.lean) for primes bounded by
`2^L` that each occur at most `r` times.

[Bound a damped Euler product](PrimeReciprocals/DampedPrimeProduct.lean) by twice the corresponding
undamped product of inverse factors, uniformly in `D ≥ 1`.

[Recover the selected prime weight from damped factors](PrimeReciprocals/DampedWeightBound.lean).
Only the prefix needs prime values, and the product comparison
continues through the remaining rows.

[Bound an undamped prime weight using a determinant chain](PrimeReciprocals/FiniteEulerWeight.lean).
The selection test acts on a prime prefix, while the local estimates
and the multiplicity bound cover all rows.

[Obtain a linear bound in L for the selected weight raised to r](PrimeReciprocals/CenteredEulerWeight.lean)
by taking m = 12dL and comparing initial columns with column zero.

[Read the exact damped multiplier in terms of the base q−1](PrimeReciprocals/DampedFixedFactor.lean)
for a row that stores q−2.

[Choose a multiplier at each sieve step](PrimeReciprocals/SieveMultipliers.lean) using
the fixed action on selected prefix rows and a quadratic bound elsewhere.

[Obtain the prime prefix multiplicity bound](PrimeReciprocals/SievePrimePrefix.lean) directly
from the counts of labels in the full sieve.

[Deduce a linear bound in L for the selected weight raised to r](PrimeReciprocals/SievedEulerWeight.lean)
from the sieve reindexings, two sum bounds and endpoint conditions
for a prime prefix with bounded multiplicities.

[Apply the linear Euler estimate to a ranked table](PrimeReciprocals/RankedEulerWeight.lean)
using position bounds to supply both required sums.

[Supply the initial column gap bound from ordinary reciprocal prefixes](PrimeReciprocals/AbelEulerWeight.lean).
Finite Abel comparison preserves the bound Z after damping.

[Bound the selected weight using matched cell selections](PrimeReciprocals/MaskedEulerWeight.lean)
on a sorted size table with ordinary prefix tests at stage zero.

[Derive the weight bound from a single selection program](PrimeReciprocals/ProgrammedEulerWeight.lean)
using ordinary reciprocal prefix comparisons at stage zero and
a diagonal selection at the final stage.

[Bound the selected weight from stopping stages and label actions](PrimeReciprocals/LabeledEulerWeight.lean)
given the ranked table and ordinary prefix comparisons at stage zero.

[Supply the label action from a quotient table](PrimeReciprocals/DivisionEulerWeight.lean)
by checking the surviving unit, coverage of the other occupied
positions and compatibility with multiplication.

[Construct the quotient table from multiplication](PrimeReciprocals/MultiplicationEulerWeight.lean)
by covering the occupied nonunit rows and using positive sizes
to keep the unit out of every product image.

[Compare reciprocal sums before padding](PrimeReciprocals/LabelPrefixComparison.lean)
by checking each column against column zero on the occupied prefixes.

[Bound the Euler weight from a multiplication table](PrimeReciprocals/FactoredEulerWeight.lean)
using the prime, multiplicity and size bounds and the comparison
of ordinary reciprocal sums on occupied prefixes.

[Bound the complete Euler product from below](PrimeReciprocals/ReciprocalSieveWeight.lean)
by the initial sum of ordinary reciprocals over active positions.

[Bound the full Euler product from below using a prefix of small sizes](PrimeReciprocals/DyadicSieveWeight.lean).
The product includes every factor, while the size cap applies
only to the first `2^k` occupied positions.

[Pass to a selected prefix of degree-one factors](PrimeReciprocals/SieveDegreeOne.lean).
Theorem `productTable.degree_one_growth` loses a factor of `(B+2)^d`
relative to the full product estimate. Each base may occur at most d times.
For omitted rows of size q over p the hypotheses are q ≥ p and,
when p ≥ B+2, q ≥ p². They cover all rows beyond the prefix too.

[Apply the sieve with one label](PrimeReciprocals/SingleLabelSieve.lean).
All rows can be selected because every permutation of one label fixes it.
The prefix comparison is automatic. The prime, size, multiplicity and
ordering conditions still apply at the cutoff for rank one.

[Derive two estimates for a product over completely split primes](PrimeReciprocals/SplitPrimeEstimates.lean).
The required maps send each good degree-one row to a selected row
of the same norm and give n lifts per selected row. The lower estimate
uses the dyadic size and omission bounds. The upper estimate uses
the sieve with one label. The two multiplication tables may differ.

[Derive the ordinary prefix comparisons from complete counts](PrimeReciprocals/LabelThresholdComparison.lean).
Compare the weighted threshold sums for each label in a column
and in column zero. With sorted positive sizes and rank bound
`l < C u(l)`, a gap `H` gives a gap `H+C` on every prefix.

[Deduce the sieve weight estimate from count discrepancies](PrimeReciprocals/LabelCountEstimate.lean)
with `Z = H²+2eH+3C`. Supply power bounds for both differences
between the counts in each column and column zero, together with
the multiplication table and the remaining sieve assumptions.

[Supply the label count bounds from lattice partitions](PrimeReciprocals/LabelLatticeEstimate.lean).
For each target label, the masks for all starting labels must
share a threshold family. The resulting prefix comparison also
requires sorted positive sizes and a rank bound.

[Check divisibility in a class table](PrimeReciprocals/ClassTableMultiples.lean).
Apply `Valid.multiple_iff` at an occupied row.
Use `Valid.earlier` for any earlier factor when
the current product stays inside the interval.

[Obtain the reciprocal sieve step for a class factor](PrimeReciprocals/ClassTableProductStep.lean).
Use `Valid.productStep` with the index bound
for that factor, its degree identity and the
label action on active classes.

[Supply coverage by testing members of full ideals](PrimeReciprocals/ClassTableCoverage.lean).
Give `Valid.coverage` a proof of `Covers`.
The decoded member and the divisibility test
then provide a factor for each nonunit row.

[Transfer the label action to table rows](PrimeReciprocals/ClassTableLabelAction.lean).
Require range on all class addresses and factor
compatibility on active ones. Use `LabelAction.row_range`
on any row and `LabelAction.fixes` at index zero
for a valid table with positive cutoff.

[Build the sieve table from class data](PrimeReciprocals/ClassTableSieve.lean).
Apply `Valid.productTable` with the positive
cutoff, `Covers`, `LabelAction` and the degree
identity `degree(t) = g(t) + 2` at every factor.

[Reduce ideal coverage to a residue test](PrimeReciprocals/ClassTableResidues.lean).
Apply `Valid.covers` with `ResidueCover`.
For each prime p up to the cutoff and nonzero
residue Z, give a listed entry of modulus p
and an integral U with left entry congruent
to ZU modulo p.

[Pass to a prefix of the factor list](PrimeReciprocals/ClassTableDegreeCut.lean).
Use `Valid.prefix` to transfer validity.
For coverage, supply `Covers.cut` with the
condition that every factor of degree at most
the cutoff belongs to the prefix.

[Build the reciprocal sieve from a longer residue list](PrimeReciprocals/ClassTableBoundedSieve.lean).
Use `Valid.boundedSieve` with residue coverage
on the full list. Check the label action and
the degree lower bound on the retained prefix,
which must include all factors of degree at
most the cutoff.

[Build the sieve from a list covering prime kernels](PrimeReciprocals/ClassTablePrimeCover.lean).
Use `Valid.primeSieve` with `PrimeCover` for
the full list and a prefix keeping all degrees
up to the positive cutoff. Check the label
action and nonvanishing of left residues on
that prefix.

[Apply the sieve to a covering list of prime kernels](PrimeReciprocals/ClassTablePrimeList.lean).
Supply `KernelCover` for the whole list and
`MaximalBelow` for the positive cutoff. Use
`PrimeList.sieve` with the order, ideal and
capacity data and a label action on a prefix
keeping all eligible degrees.

[Run the sieve with the enumerated list](PrimeReciprocals/ClassTablePrimeEnumeration.lean).
Use `primeRows_cover` for coverage. Supply
`enumerated_sieve` with the order data, full
ideal, capacity bound, `MaximalBelow`, positive
cutoff and a label action on every retained
entry with its computed partner.

[Count the encoded prime bases of a list](PrimeReciprocals/ClassTablePrimeBases.lean).
Use `PrimeList.modulus_count` for any modulus
query, including keys that never occur. Use
`PrimeList.base_copies` to obtain the range
and count bounds after subtracting two.

[Count factors of a given degree](PrimeReciprocals/ClassTableDegreeMultiplicity.lean).
Use `PrimeList.modulus_of_degree` to obtain
the modulus from the encoded degree and
`PrimeList.degree_count` for the count bound.
For `PrimeList.degree_copies`, also check that
all degrees in the prefix fit the cutoff.

[Use coverage of the ordered list](PrimeReciprocals/ClassTableOrderedCover.lean).
Obtain `ordered_cover` from the order data.
Apply `ordered_inside` before using a full
list theorem at an index of the second prefix.

[Build a product table at both cutoffs](PrimeReciprocals/ClassTableOrderedSieve.lean).
Apply `ordered_valid` with a full reference
ideal, adequate capacity and local maximality
for the order. Supply a positive cutoff and
the label action to `ordered_sieve`.

[Recover degrees from the stored values](PrimeReciprocals/ClassTableOrderedDegrees.lean).
Use `ordered_degree` and `ordered_fit` at
any index of the second prefix. Apply
`ordered_small` at an index of the first
prefix to obtain a prime at most B.

[Bound both histograms on the second prefix](PrimeReciprocals/ClassTableOrderedCounts.lean).
Use `ordered_degree_copies` for the encoded
degrees and `ordered_base_copies` for the
encoded moduli. Both use the validity proof
for the full list with partners.

[Check the requested dyadic bound](PrimeReciprocals/SieveCutoffRange.lean).
Use `dyadic_le_sieveCutoff` with positive d.
No separate bound on the rank, capacity or
discrepancy parameter is required.

[Form the table at the Euler cutoff](PrimeReciprocals/ClassTableEulerParameters.lean).
Use `euler_capacity` for both capacity
inequalities. From the order data obtain
`euler_range` for the dyadic bound and
`euler_positive` for the sieve.

[Test membership in the Euler prefix](PrimeReciprocals/ClassTableEulerPrefix.lean).
Apply `euler_first_iff` to a valid full-list
position. The two conditions concern only
the degree and the prime modulus.

[Apply the Euler upper bound](PrimeReciprocals/ClassTableEulerUpper.lean).
Start `euler_weight_upper` with the order
data, a full ideal and positive L, r and H.
Then supply `MaximalBelow`, the label
action for the computed prefixes and
`scaledLabelLattices` at exponent d.

[Check the quadratic bound on a prime list](PrimeReciprocals/ClassTableDegreeSquare.lean).
Use `PrimeList.degree_square` when the degree
differs from the modulus. Use
`PrimeList.degree_admissible` if this is
known only above an encoded base cutoff.

[Check the omitted-factor condition](PrimeReciprocals/ClassTableMissingFactors.lean).
Use `ordered_missing` with the validity
of the full list and a proof that the
selection keeps first-prefix entries with
prime modulus at least B + 2.

[Apply the lower bound for the ordered list](PrimeReciprocals/ClassTableOrderedGrowth.lean).
Use `ordered_growth` with row density C,
a positive cutoff at least `C·2^k`, and
a selection keeping the first-prefix entries
at primes p ≥ B + 2. The proof uses
`trivial_action` internally.

[Apply the lower Euler estimate](PrimeReciprocals/ClassTableEulerLower.lean).
Use `euler_weight_lower` with the order data
and a cutoff covering `densityFactor e d D * 2^k`.
Check local maximality and selection for
the required first-prefix factors. The proof
derives row density from the order.

[Rewrite a label count as a row sum](PrimeReciprocals/ClassTableMaskedThreshold.lean).
Use `ClassMask.masked_threshold` with the
desired output i and input j. The sum runs
over occupied rows only.

[Supply the lattice hypothesis for the Euler bound](PrimeReciprocals/ClassTableBalancedLabels.lean).
Prove `ClassMask.balanced` by comparing the
active class counts for input j and input zero
at each output. Then `balanced.lattices` gives
`scaledLabelLattices` with coefficient
`classSurfaceCost e d D`.

[Derive balance from class permutations](PrimeReciprocals/ClassTableLabelShifts.lean).
Give `ClassMask.balanced_of_shifts` a kernel pair
for each input and the output equality on
active classes. The partner recovers the
original address.

[Apply the upper bound for a balanced action](PrimeReciprocals/ClassTableBalancedUpper.lean).
Give `balanced_upper` the order data, positive
L and r, and the balance proof. Check local
maximality at the computed cutoff and the
action on the two prefixes.

[Bound the weight of any selection at rank one](PrimeReciprocals/ClassTableSingleLabel.lean).
Give `single_upper` the order data, positive
L, the selection program and local maximality.
The proof supplies both balance and the label
action.

[Restore the full dyadic exponent](PrimeReciprocals/EulerDensityCutoff.lean).
Use `density_fit` at C ≤ L to choose
exponent L−C. Apply `density_absorb` with
X ≤ Y and the estimate at that exponent.

[Apply the dyadic lower bound](PrimeReciprocals/ClassTableDyadicLower.lean).
Use `dyadic_lower` at any exponent L with
local maximality and a selection retaining
every first-prefix factor at p ≥ B + 2.
The coefficient is independent of L.

[Use the computed order for a lower bound](PrimeReciprocals/MaximalOrderEulerLower.lean).
Apply `OrderProgram.euler_lower` to the
original order data. Check the selection of
the required factors on the enlarged table.

[Choose the upper estimate for the label count](PrimeReciprocals/MaximalOrderEulerUpper.lean).
Use `OrderProgram.euler_upper` with positive
L and r, balance and the action on the enlarged
table. For any selection at rank one,
`OrderProgram.euler_single` needs just the
original order data and positive L.

[Descend to an earlier row](PrimeReciprocals/ClassTablePredecessor.lean).
Use `Valid.predecessor` with coverage and
the lower degree bound to obtain a factor,
an earlier index and their product equality.

[Use the ordered factor list](PrimeReciprocals/ClassTableOrderedPredecessor.lean).
Apply `ordered_predecessors` to get
`Predecessors` for the prefix of length
`b.orderedCount B two`.

[Count active classes by output label](PrimeReciprocals/ClassTableLabelCounts.lean).
Use `labelCount_at` to identify the value at
j with the count of the class mask for the
corresponding label column.

[Transfer a count from one input to another](PrimeReciprocals/ClassTableShiftCounts.lean).
Use `count_shift` with a kernel pair and
the equality of actions on active classes.
The result applies to every output i.

[Compare multiplicities before and after a factor](PrimeReciprocals/ClassTableLabelSymmetry.lean).
Use `LabelAction.shift_count` with
`SymmetricLabels` and the action of the
factor. The input is the image of zero
under an active class.

[Prove a bounded test on all occupied rows](PrimeReciprocals/ClassTableFactorInduction.lean).
Use `Predecessors.induction` with the test,
its interpretation, the base case at zero
and the step for an earlier factorization.

[Compare an occupied row label with zero](PrimeReciprocals/ClassTableCountInvariant.lean).
Use `LabelAction.row_count` with symmetry,
validity, predecessors and positive rank
and cutoff. Choose any output label i.

[Prove balance using the image of zero](PrimeReciprocals/ClassTableBalancedImage.lean).
Apply `LabelAction.balanced` with symmetry,
`OntoLabels` and the cutoff bound. The same
table supplies a row for each input.

[Obtain balance with the computed factor list](PrimeReciprocals/ClassTableOrderedBalance.lean).
Use `ordered_balance` at the two prefix
lengths `b.orderedCount B one` and
`b.orderedCount B two`.

[Compare the Euler cutoff with capacity](PrimeReciprocals/ClassTableEulerWidth.lean).
Use `euler_width` at positive L and rank
for any reference matrix and error parameter.

[Bound the Euler weight using symmetry and surjectivity](PrimeReciprocals/MaximalOrderSymmetricUpper.lean).
Use `OrderProgram.euler_symmetric` with
the original order data and positive L and r.
Verify symmetry, surjectivity and the action
on the enlarged table. The proof supplies
the cutoff bound and balance.

[Prove a test for every active class](PrimeReciprocals/ClassTableAddressInduction.lean).
Apply `Valid.address_induction` on a table
with predecessors and sufficient cutoff.
Supply a quantifier-free test, its reading,
the principal class case and preservation
under `step` for each factor.

[Establish closure by address induction](PrimeReciprocals/ClassTableTagClosure.lean).
Use `Valid.tag_closure` with predecessors,
a positive cutoff reaching the class bound
raised to d, the tag laws and translation
for each right kernel.

[Construct the action on a closed tag image](PrimeReciprocals/ClassTableTagAction.lean).
Apply `Valid.tag_action` using `TagFactors`,
the tag laws and closure. The operation on
the image supplies the action, and the image
size gives its rank.

[Derive balance and the label action together](PrimeReciprocals/ClassTableTagBalance.lean).
Apply `ordered_tags` with the table bounds,
local maximality, the tag laws and
`TagFactors` on the two ordered prefixes.

[Apply the Euler estimate with a computed rank](PrimeReciprocals/MaximalOrderTagUpper.lean).
Give `OrderProgram.euler_tags` the original
order data and positive L. Check `TagLaws`
on the enlarged order and `TagFactors` on
its ordered prefixes. The exponent counts
the distinct tag pairs there.

[Bound the tag image by the projection multiplicity](PrimeReciprocals/MaximalOrderImageBound.lean).
Supply the two order data and the tag laws
to `tag_card_le`. Verify `EulerProjection`
at the single computed cutoff, mapping from
the second order to the base order.

[Apply the projection bound to a graph](PrimeReciprocals/MaximalOrderGraphCover.lean).
Use `tag_cover` with `EulerProjection` and
active witnesses for the graph and the extra
pair. The theorem supplies `graphCovered`
without a separate bound on class list sizes.

[Obtain presentations from a covering table](PrimeReciprocals/ClassTablePresentations.lean).
Use `Valid.presentations` with predecessors,
a positive cutoff reaching the class threshold
and any common class modulus.

[Read presentations on the enlarged order](PrimeReciprocals/MaximalOrderPresentations.lean).
Use `OrderProgram.enlarged_presentations`
at the computed class denominator or
`OrderProgram.enlarged_presentations_at`
with a chosen common modulus.

[Supply product tags for the sieve](PrimeReciprocals/ClassTableProductTags.lean).
Apply `Valid.product_tags` to a valid table
with presentations, product congruence and
the selected zero label tests. Use
`ordered_product_tags` for the ordered table.

[Choose a presentation in the enlarged order](PrimeReciprocals/MaximalOrderNormPresentation.lean).
Use `OrderProgram.enlarged_multiple` with
a positive multiplier, or apply
`OrderProgram.enlarged_ideal` directly
to a full ideal.

[Construct an Euler projection from selected factors](PrimeReciprocals/MaximalOrderSelectedProjection.lean).
Apply `SelectedProjection.euler` with the
source order data, presentations on the
enlarged order and product congruence.

[Read a cardinality bound from the projection](PrimeReciprocals/MaximalOrderSelectedBound.lean).
Use `SelectedProjection.card_le` with
product congruence. Apply
`SelectedProjection.quotient_le` for
the quotient by a class homomorphism.

[Choose the orientation of the graph](PrimeReciprocals/MaximalOrderSelectedGraph.lean).
Use `SelectedProjection.graph` for (V(i),i)
and (y,r), or `SelectedProjection.graph_swap`
for (i,V(i)) and (r,y). Both supply
`graphCovered` for the same extra point.

[Bound the cyclic norm index](PrimeReciprocals/MaximalOrderCyclicIndex.lean).
Apply `CyclicInclusion.maximal_index` to
the two computed maximal orders. The term
`maximalCyclicQuotient` uses their canonical
class denominators.

[Bound the norm index using a finite unit quotient](PrimeReciprocals/MaximalOrderUnitQuotient.lean).
Apply `CyclicInclusion.index_of_unit_quotient`
with the separation proof, SI = I, quotient
data and the family of n shifts.

[Obtain the index bound from powers](PrimeReciprocals/MaximalOrderUnitPowers.lean).
Use `CyclicInclusion.index_of_unit_powers`
when the projected unit lies in the kernel
of G and no positive power below n has
a fixed lift.

[Use stable multiplicative labels](PrimeReciprocals/MaximalOrderUnitLabels.lean).
Apply `CyclicInclusion.index_of_unit_labels`
with a kernel norm lift and the fixed
power gap for a unit whose label is
fixed under the transported action.

[Apply the unit class criterion](PrimeReciprocals/MaximalOrderUnitClasses.lean) with
`CyclicInclusion.index_of_unit_classes`.
Give a comparison test and a bound on
representatives, then state the lift and
orbit gap on the unit congruence itself.

[Apply the subgroup criterion](PrimeReciprocals/MaximalOrderUnitSubgroup.lean) via
`CyclicInclusion.index_of_unit_subgroup`.
Supply a stable subgroup, its membership
test, shortening and norm bounds, and
a unit passing the two quotient tests.

[Apply the balanced unit criterion](PrimeReciprocals/MaximalOrderBalancedIndex.lean)
with `CyclicInclusion.index_of_balanced_units`.
Supply unit seeds of positive width,
the bound on exponent gaps and a
shortening step for the balanced subgroup.

[Apply the height criterion for norm index](PrimeReciprocals/MaximalOrderPeakIndex.lean)
with `CyclicInclusion.index_of_peaks`.
Supply separation, S I = I, a nonempty
family of seed units with `PeakBounds`
and a bounded contracting cell for
each unit.

[Use place estimates to bound the norm index](PrimeReciprocals/MaximalOrderPlaceIndex.lean)
with `CyclicInclusion.index_of_places`.
Supply the comparison, numerical bounds
and peak evaluations at one scale,
along with the inclusion and seed data.

[Use the row criterion for the norm index](PrimeReciprocals/MaximalOrderRowIndex.lean)
with `CyclicInclusion.index_of_rows`.
Supply the basis tests, detection of
unit size and seed peaks at the same
computed scale.

[Apply the matrix criterion for the cyclic index](PrimeReciprocals/MaximalOrderMatrixIndex.lean)
using `CyclicInclusion.index_of_matrices`.
Supply the basis tests, recovery
certificate and seed bounds at the
computed precision.

[Apply the cyclic index criterion from evaluation data](PrimeReciprocals/MaximalOrderEvaluationIndex.lean)
with `CyclicInclusion.index_of_evaluations`.
For a separated cyclic inclusion with
S I = I, supply the dimension and size
conditions, basis tests, reconstruction
and a layout for each column.

[Check one approximate inverse for the cyclic index bound](PrimeReciprocals/MaximalOrderRecoveryIndex.lean)
with `CyclicInclusion.index_of_recovery`.
Supply the basis tests and square
recovery for the matrix computed
from the two row programs.

[Check a fixed pairing for the cyclic index](PrimeReciprocals/MaximalOrderPairingIndex.lean)
with `CyclicInclusion.index_of_pairing`.
Supply the basis tests, a nonsingular
form H and the bounds on Y and E in
Q² H = Y G + E at the chosen precision.

[Apply the cyclic index bound with a functional](PrimeReciprocals/MaximalOrderFunctionalIndex.lean)
using `CyclicInclusion.index_of_functional`.
Choose a nonzero row τ and verify
the approximation to its pairing
at the computed precision.

[Check the cyclic index using the real rows](PrimeReciprocals/MaximalOrderRealIndex.lean)
with `CyclicInclusion.index_of_real_sum`.
Check the Gaussian basis tests and
bound the error in approximating Q τ
by the sum of the real rows.

[Check the cyclic index bound on the first block](PrimeReciprocals/MaximalOrderBaseIndex.lean)
with `CyclicInclusion.index_of_base_rows`.
Test the m original Gaussian row
pairs and the real row sum on the
included lower basis.

[Use individual observations for the cyclic index](PrimeReciprocals/MaximalOrderTraceIndex.lean)
with `CyclicInclusion.index_of_observations`.
Supply `TraceSamples` with coefficients
independent of the scale Q, covering
the original Gaussian rows and their
readings on the included lower basis.

[Obtain the cyclic index from original rows](PrimeReciprocals/MaximalOrderOriginalIndex.lean)
using `CyclicInclusion.index_of_original`.
Supply `OriginalSamples` with exact
real readings before rounding and
size and error tests after rounding.

[Check the cyclic index criterion on rational samples](PrimeReciprocals/MaximalOrderSampleIndex.lean).
Use `PowerSamples.original` to derive
the rounded tests and apply
`CyclicInclusion.index_of_samples`
to bound the norm index from below.

[Use a single program for both sample rows](PrimeReciprocals/MaximalOrderBlockSamples.lean).
When the lower basis occupies the
first block, `PowerSamples.of_block`
reads the prescribed real powers
directly from the initial entries.

[Construct samples for a radical multiplication table](PrimeReciprocals/MaximalOrderRadicalSamples.lean).
Use `PowerSamples.of_radical` with
P ≥ 3 and N ≥ 1, checking the block
rule at every pair of basis indices.

[Bound the cyclic index from a radical table](PrimeReciprocals/MaximalOrderRadicalIndex.lean)
using `CyclicInclusion.index_of_radical`.
The two multiplication rules provide
the required samples. The inclusion
supplies the ambient dimension.

[Apply the criterion to the computed radical and base orders](PrimeReciprocals/RadicalOrderProgram.lean).
Theorem `CyclicInclusion.index_of_computed_radical`
uses the two order programs to
discharge the unit, dimension and
table requirements.

[Check the remaining order conditions given the field laws](PrimeReciprocals/RadicalIntegralOrder.lean).
Use `radicalOrder_data` for the
extension with an integral radicand
and `cyclotomicOrder_data` for the
base at positive conductor.

[Verify the cyclotomic order at a factored conductor](PrimeReciprocals/CyclotomicConductorOrder.lean).
Use `Chain.cyclotomic_order` for
a descending factorization or
`Conductor.cyclotomic_order` for
the packaged conductor.

[Pass from a trace order to its enlarged class group](PrimeReciprocals/EnlargedClassQuotients.lean).
Use `TraceOrder.enlarged_classNumber_dvd`
for divisibility by the class number.
For a quotient, use a tag congruence at the
chosen multiple of the class denominator
or specialize to a norm character.

[Project a pair reader to residues](PrimeReciprocals/CyclicCharacterReader.lean).
Use `CyclicCharacter.pairLabels` when the
character respects completion on realized labels.
The projection retains the source parameter
and records the target modulus alongside it.

[Match signed coefficients with character values](PrimeReciprocals/CyclicCharacterTests.lean).
Use `primeZeros_of_character` for the canonical split
prime once the normalized reader and its character
give the prescribed residues at every unit place.

[Check a cyclic character on active classes](PrimeReciprocals/CyclicClassCharacter.lean).
The hypotheses of `OnClasses` control zero,
the range and products. With class presentations,
`OnClasses.enlarged` supplies the completion law
for labels read from the enlarged order.

[Construct the place coefficients from a given character](PrimeReciprocals/CyclicCharacterPlaces.lean).
Theorem `OnClasses.reader_lt` bounds the values
and `reads_place` recovers their residues.
With the split family and class data,
`OnClasses.primeZeros` applies to these coefficients.

[Reconstruct a positive integer from bounded prime support](PrimeReciprocals/FactorVectorSupport.lean).
Apply `reconstruct_of_below` to `1 ≤ m` and `below m N`. The
cutoff may be much smaller than `m`.

## Bounding a family of prime valuations

For a rational program `q` indexed by a row `i` and a pair `(p,x)`,
[`finiteValues q`](PrimeReciprocals/SignedPrimeFiniteValues.lean) assigns
zero archimedean cost and finite cost `−vₚ(q(i,(p,x)))`. The theorem
`finiteValues_each` turns a common bound at every prime in the specified
range into a height bound for every row. The
[projected determinant](PrimeReciprocals/SignedPrimeProjection.lean) and
[valuation](PrimeReciprocals/SignedPrimeValuationBound.lean) proofs supply
different estimates to the same theorem.

## Weights at two cutoffs

Use [`place_weight_bounds`](Elementary/PrimeRemainderPlaceWeights.lean)
in `LeanProofs.IPRA.AnalyticNumberTheory.PrimeRemainderPlaceWeights`
when `D ≥ 1`, `1 ≤ x ≤ N` and `b` is a positive multiple of `DN`.
The selected weight `b` at `x` and complementary weight `xb/N` at
`N` have the same product with their respective cutoffs.

For `u ≥ 1`, [`short_bound`](Elementary/PlaceWeightCorrections.lean)
limits a positive clipped difference between the source weight and
`u` times the target weight to a selected source, an unselected
target and `xu < N`. Use `long_split` to distinguish whether both
inputs of size `xb` survive.

When one long input vanishes and the other side has complementary
weight `w = xb/N`, [`opposite_minima`](Elementary/OppositePlaceWeights.lean)
bounds the two clipped contributions and the column term by
`(b+B) + (w+B) + (mw+H)`.

For `p ≥ 1` and `1+I ≤ p^u`,
[`OppositePowerSum.geometric`](Elementary/OppositePowerSum.lean)
bounds the sum of `⌊N!/y⌋` over a finite progression `y = p^(1+ui)`
with `y < N` and `q ∣ y+1`. Multiplying by `I(q ∸ 1)` gives at most
`(1+I)N!` independently of the number of indices.

When a natural term is bounded by a multiple of the reciprocal weight
for the residue `−1`, [`zero_on_support`](Elementary/OppositePowerSupport.lean)
reduces its vanishing to the case `y < N` and `q ∣ y+1`.

For the exceptional column, [`scaled_zero_allowance`](Elementary/ScaledOppositeWeights.lean)
bounds the allowance multiplied by `p L` by `3 x b` under the layer
and offset bounds. The theorem `layer_bounds` supplies the two layer
inequalities from the size assumptions.

## Catalog

- [`../MODULES.md`](../MODULES.md) — module-by-module descriptions for all non-GRH directories under `AnalyticNumberTheory/`.

## Index-growing surface lattice label estimates

[Bound the Euler product weight from index-growing surface lattice partitions](PrimeReciprocals/SurfaceScaledLabelEstimate.lean), bridging `SurfaceDilationScaling.scaledThresholdFamily` and `LabelLatticeEstimate.labelLattices` into `productTable.weight_bound_of_counts` at `Z = dyadicCost H e + 3 * C`.

## Complementary and inert Euler subproduct lower bounds

[Lower-bound complementary and inert Euler subproducts](PrimeReciprocals/ComplementarySplitEstimates.lean) on prefixes `[0, N)` and arbitrary windows `[N₀, N₁)` when a family `H` is covered by `S ∪ G` (`factor_cover_le`, `weight_cover_le`, `windowWeight_cover_le`, `window_lower_of_prefix_bounds`, `window_upper_of_prefix_bounds`, `window_upper_of_top_bound`, `complementary_prefix_lower`, `complementary_window_lower`).

[Convert complementary Euler window bounds into prime count and product lower bounds](PrimeReciprocals/ComplementaryWindowPrimeCount.lean) via finite product/power identities (`prod_pw_eq_pw_sum`, `prod_pw_pair_eq_pw_sum`, `prod_pw_const`), the quantifier-free telescoping inequality `(b + 1)^X ≤ 2 · b^X` (`telescoping_pow_succ_le`, `pow_succ_le_two_mul_pow`), and window bounds (`windowWeight_le_two_pow_count`, `windowWeight_pow_le_two_pow_count`, `pow_count_le_windowSelectedProduct`, `complementary_window_count_lower`, `complementary_window_sharp_count_lower`).

[Eliminate `windowSelectedCount` via a dyadic floor](PrimeReciprocals/ComplementaryWindowPrimeProduct.lean) to obtain direct prime-product lower bounds (`complementary_window_product_lower`, `complementary_window_sharp_product_lower`, `complementary_window_doubling_product_lower`, `complementary_window_target_pow_le_product`) together with positivity and interval splitting (`selectedPrimeFactor_pos`, `windowSelectedProduct_pos_gen`, `windowSelectedProduct_pos`, `windowSelectedCount_split`, `windowSelectedProduct_split`, `two_pow_count_le_windowSelectedProduct_pow`).

[Relate window subproducts to `ReciprocalWindow.remaining` and layer products](PrimeReciprocals/ReciprocalWindowSubproductBounds.lean) via width monotonicity and bounds (`width_anti`, `width_eq_sub_of_le`, `width_lower_of_mul_le`), subproduct embeddings (`windowProd_pow_width_le_remaining`, `windowSelectedProduct_pow_width_le_remaining`, `windowSelectedProduct_pow_width_le_layers`), and the chained doubling bound (`complementary_doubling_le_reciprocal_window`).

[Specialize `WeightedSelection` to the canonical Euler slot table `natEulerTable := var 0`](PrimeReciprocals/NatEulerSlotWindowBounds.lean) (`natEulerTable_at`, `base_natEulerTable_at`, `succ_base_natEulerTable_at`, `large_base_natEuler_of_le`, `dyadic_floor_natEuler_of_le`, `repeats_natEulerTable_of_g`), localize window subproducts to `[two + N₀, two + N₁)` (`natEuler_window_pow_le_sub_column`, `natEuler_window_pow_le_remaining`, `natEuler_window_pow_le_layers`), and cancel `2 · m` exactly at weight `K = two * m` (`natEuler_complementary_doubling_le_remaining_exact`, `natEuler_complementary_doubling_le_layers_exact`).

[Accumulate disjoint complementary Euler windows inside `ReciprocalWindow.remaining`](PrimeReciprocals/DisjointWindowReciprocalBounds.lean) via `windowRemaining` interval algebra (`windowRemaining_pos`, `windowRemaining_zero_eq`, `windowRemaining_full_eq`, `windowRemaining_split`, `windowRemaining_disjoint_pair_le_remaining`) and disjoint-pair `natEulerTable` bounds (`natEuler_window_pow_le_windowRemaining`, `natEuler_disjoint_pair_pow_le_remaining`, `natEuler_disjoint_pair_doubling_le_remaining_exact`, `natEuler_disjoint_pair_doubling_le_layers_exact`).

[Lift disjoint-window accumulation to arbitrary-length schedules `S : PTm 1`](PrimeReciprocals/ScheduleWindowReciprocalBounds.lean) via `term_induction_upto` (`schedule_zero_le`, `schedule_le_top`, `windowRemaining_empty`, `windowRemaining_sub_le_remaining`, `windowRemaining_of_schedule_prod_le`, `remaining_of_schedule_prod_le`, `layers_of_schedule_prod_le`, `windowRemaining_of_schedule_dyadic_sum_le`, `remaining_of_schedule_dyadic_sum_le`, `layers_of_schedule_dyadic_sum_le`, `natEuler_schedule_doubling_le_remaining_exact`, `natEuler_schedule_doubling_le_layers_exact`).

[Specialize arbitrary-length schedule accumulation to the concrete dyadic Euler-slot schedule `two + u(k) = 2^{E₀ + k}`](PrimeReciprocals/DyadicShellScheduleBounds.lean) (`dyadicEulerSchedule`, `dyadicShellExp`, `dyadicShellHalf`, `dyadicShellCap`, `dyadicShellGain`, `dyadicShellGainSum`, `two_add_dyadicEulerSchedule`, `dyadicEulerSchedule_mono`, `dyadicShellHalf_pos`, `dyadicShell_large_base`, `dyadicShell_dyadic_floor`, `dyadicShell_cap_fit`, `dyadicShell_width_lower`, `dyadicShell_doubling_le_remaining_exact`, `dyadicShell_doubling_le_layers_exact`, `dyadicShell_of_complementary_euler_le_remaining_exact`, `dyadicShell_of_complementary_euler_le_layers_exact`).

[Prove closed-form finite-sum identities and sub-cutoff / in-window lower bounds on `dyadicShellGainSum`](PrimeReciprocals/DyadicShellGainLowerBounds.lean) (`two_mul_dyadicShellHalf_add_two`, `four_mul_succ_dyadicShellHalf_eq_cap`, `sum_dyadicShellCap_add_eq`, `two_mul_sum_dyadicShellHalf_add_eq`, `two_mul_sum_dyadicShellExp_add_eq`, `dyadicShellGain_subcutoff_lower`, `two_mul_dyadicShellGainSum_subcutoff_lower`, `four_mul_dyadicShellHalf_mul_width_lower`, `four_mul_dyadicShellGain_inwindow_lower`, `eight_mul_dyadicShellGainSum_inwindow_lower`).

[Bridge schedule and dyadic-shell lower bounds to `WeightedReciprocalWindowCriteria`](PrimeReciprocals/WeightedWindowScheduleCriteria.lean) (`weightedPrimeBase_pos`, `weightedPrimeBase_sel_lower`, `schedule_dyadic_sum_le_weightedPrimeLayers`, `schedule_dyadic_sum_le_projected_prime`, `schedule_dyadic_sum_le_projected_window`, `natEuler_schedule_doubling_le_projected_prime_exact`, `natEuler_schedule_doubling_le_projected_window_exact`, `dyadicShell_of_complementary_euler_le_projected_prime_exact`, `dyadicShell_of_complementary_euler_le_projected_window_exact`, `weightedLayerBound_of_gain_le`, `weightedProductBound_of_gain_le`, `weightedClassBound_of_gain_le`, `weightedFactorialBound_of_gain_le`).

[Specialize schedule and weighted-window bounds to the geometric-exponent (squaring / ratio-`R`) Euler-slot schedule `two + u(k) = 2^{E₀ · R^k}`](PrimeReciprocals/SquaringShellScheduleBounds.lean) (`geomEulerSchedule`, `geomShellExp`, `geomShellHalf`, `geomShellCap`, `geomShellGain`, `geomShellGainSum`, `two_add_geomEulerSchedule`, `geomShell_exp_ratio`, `geomShell_base_pow`, `geomEulerSchedule_mono`, `geomShellHalf_pos`, `geomShell_large_base`, `geomShell_dyadic_floor`, `geomShell_cap_fit`, `geomShell_doubling_le_remaining_exact`, `geomShell_of_complementary_euler_le_remaining_exact`, `geomShell_of_complementary_euler_le_projected_prime_exact`, `geomShell_of_complementary_euler_le_projected_window_exact`).

[Prove division-free multiplicative Abel summation by parts for Euler-product schedules and scale-invariant exponential Abel-Stirling lower bounds](PrimeReciprocals/AbelProductSummationByParts.lean) (`abelWeightedStep`, `abelShiftedPrefixPow`, `linearShiftSeq`, `scaledLinearShiftSeq`, `schedulePrefixWeight`, `scheduleStepWeight`, `schedulePrefixDenom`, `scheduleStepDenom`, `abel_product_summation_by_parts`, `abel_product_unit_stride`, `schedule_weight_abel_identity`, `schedule_denom_abel_identity`, `pow_succ_add_mul_le_mul_succ_pow`, `two_mul_pow_le_succ_pow`, `abel_linear_ratio_exp_lower`, `prod_scaledLinearShiftSeq_eq`, `abel_scaled_linear_ratio_exp_lower`).

[Discharge `low_H` unconditionally on `natEulerTable` for the prime-selecting rule `natPrimeSelector` via `Harmonic.dyadic` + `EulerDomination.euler_domination`](PrimeReciprocals/NatPrimeEulerDominationBounds.lean) (`natPrimeSelector`, `natPrimeSelector_at`, `selected_natPrimeSelector_iff`, `natPrime_factor_mul_dBt`, `natPrime_weight_mul_Dn_eq`, `dBt_le_pBt`, `A_mul_Dn_mono`, `dyadic_euler_product_lower`, `natPrime_weight_dyadic_lower`, `natPrime_weight_pow_dyadic_lower`, `natPrime_dyadicSchedule_low_H`, `natPrime_geomSchedule_low_H`, `geomShell_natPrime_uniform_le_remaining`, `geomShell_natPrime_uniform_le_projected_prime`, `weightedProductBound_of_geomShell_natPrime`).

[Prove Mertens' third theorem upper bound unconditionally on `ℕ` in pure embedded iPRA](PrimeReciprocals/NatPrimeMertensUpperBounds.lean) via `SingleLabelSieve.productTable.single_bound` on `PrimeRank.{pc, pk}`, `RepeatedSelectionBounds.repeats.upper`, and `ModelCompleteness.pra_of_models` (`natMertensUpperConst`, `natMertensUpperConst_ge_one`, `natPrimeTable`, `natSizeTable`, `natMulTable`, `natPrimeTable_at`, `natSizeTable_at`, `natMulTable_at`, `succ_succ_natPrimeTable`, `natPrimeTable_strict`, `natProductTable`, `natPrimeRepeats`, `natPrime_weight_upper_in_model`, `natPrime_weight_mertens_upper`, `A_le_mertens_mul_Dn`, `dyadic_euler_product_upper`, `natPrime_dyadicSchedule_up_H_m1`, `natPrime_geomSchedule_up_H_m1`).

[Combine unconditional `low_H`, `up_H`, and zero-`hdoub` geometric-shell bounds at `m = 1` and bridge `SplitPrimeEstimates.productTable.{split_lower, split_upper}` directly to `ReciprocalWindow.weightedProductBound`](PrimeReciprocals/SplitPrimeGeomShellBounds.lean) (`autoQuadraticGeomRatio`, `autoQuadraticGeomRatio_ge_two`, `geomShell_natPrime_m1_le_remaining`, `geomShell_natPrime_m1_le_projected_prime`, `weightedProductBound_of_geomShell_natPrime_m1`, `splitLowerConst`, `splitLowerConst_ge_one`, `coefficient_ge_one`, `geomSchedule_low_of_splitProductTable`, `geomSchedule_up_of_splitProductTable`, `weightedProductBound_of_quadratic_splitTables`).

[Generalize `SplitPrimeEstimates` geometric-shell bounds to arbitrary multiplicity `m ≥ 1` and two-field pairs `(H, Sel)`, and bridge unit-stride dyadic-Abel bounds directly to `ReciprocalWindow.weightedProductBound`](PrimeReciprocals/TwoFieldSplitGeomShellBounds.lean) (`autoTwoFieldGeomRatio`, `autoTwoFieldGeomRatio_ge_two`, `geomShell_twoField_splitTables_le_remaining`, `geomShell_twoField_splitTables_le_projected_prime`, `weightedProductBound_of_twoField_splitTables`, `dyadicSchedule_low_of_splitProductTable`, `dyadicSchedule_up_of_splitProductTable`, `weightedProductBound_of_dyadic_abel_unit_mertens`).

[Translate unweighted threshold counts on sorted size tables into pointwise row-size bounds and derive linear upper/lower threshold bounds from surface-error volume brackets](Elementary/SortedThresholdRankBounds.lean) (`unitWeight`, `unitWeight_at`, `count_unitWeight_le_length`, `count_unitWeight_pos_of_hit`, `count_unitWeight_pos_of_unit_row`, `sorted.succ_le_count_self`, `sorted.count_le_index_of_lt`, `sorted.lt_mul_size_of_count_upper`, `sorted.dyadic_length_of_count_lower`, `sorted.early_size_of_count_lower`, `surfaceUpperConst`, `surfaceUpperConst_ge_one`, `surfaceLowerConst`, `surfaceLowerConst_ge_one`, `surface_le_self`, `count_upper_of_surface_close`, `count_lower_of_surface_close`).

[Drive `SingleLabelSieve`, `SplitPrimeEstimates`, and geometric-shell bounds directly from surface-error volume brackets on unweighted threshold counts](PrimeReciprocals/VolumeBracketSplitPrimeBounds.lean) (`productTable.count_pos_of_unit`, `productTable.single_bound_of_surface_close`, `productTable.split_upper_of_surface_close`, `productTable.split_lower_of_surface_close`, `geomSchedule_low_of_surface_close`, `geomSchedule_up_of_surface_close`).

[Generalize Mertens' upper bound to arbitrary balanced `M₀`-periodic multiplicative group actions of rank `r ≥ 1` on units modulo `M₀` and instantiate on reduced residues modulo `q ≥ 1` in pure embedded iPRA](PrimeReciprocals/CoprimeResidueMertensUpperBounds.lean) (`copSizeTable`, `copPrimeTable`, `copMulTable`, `periodicCoprimeAction.{copProductTable, copLabelCountBound, weight_upper_on_natEulerTable}`, `coprimeMertensConst`, `modOnePrimeSelector`, `modOneMertensConst`, `modOnePrime_weight_upper_in_model`, `modOnePrime_weight_mertens_upper`, `modOnePrime_dyadicSchedule_up_H`, `modOnePrime_geomSchedule_up_H`).

[Embed integral elements of an `OrderProgram` into `p.enlarged` and build the canonical primitive-recursive `𝔽_m` residue ring homomorphism on any degree-1 `PrimeKernel`](PrimeReciprocals/DegreeOneKernelResidue.lean) (`embedOver`, `embedOver_{unit,spec,add,scale,mul}`, `degreeOne_kernel_{weight,scale_mem}`, `degreeOne_scalar_not_mem`, `kernelEval`, `kernelEval_{spec,eq_rem_of_code,natScalar,zero,unit,add,mul}`, `rb_one_of_enlarged_square`).

[Discharge Frobenius splitting hypotheses unconditionally at degree-1 prime kernels for cyclotomic and quadratic orders via `PrimePowWitness`, `NegSquareWitness`, and `LiftPrimePow` tensor transport](PrimeReciprocals/DegreeOneFrobeniusSplitting.lean) (`dvd_prime_pow_pred_of_lt`, `rem_eq_one_of_prime_pow_order`, `rem_mul_coprime_congr_one`, `PrimePowWitness.{tensorLeft,tensorRight,binary,cyclotomic}`, `NegSquareWitness.{tensorLeft,tensorRight,binary,quadratic}`, `rem_eq_one_of_primePowWitness`, `rb_one_of_negSquare_pair`, `rb_flip_one_of_enlarged_square`, `LiftPrimePow.{refl,tensorLeft,tensorRight,trans}`, `conductor_exists_frobSplitOrder`, `frob_quadratic_of_binary_and_disc`).

[Build quadratic-extended cyclotomic towers over `RationalQuadratic.certificate c_d d` along `DescendingPrimeFactors.Conductor D x q` and discharge all Frobenius splitting hypotheses in `natEulerTable` and quadratic-twist prime-layer bounds](PrimeReciprocals/ConductorFrobeniusEulerBridge.lean) (`conductor_quadratic_exists_frobSplitOrder`, `conductor_natEuler_modOne_lower`, `conductor_quadratic_natEuler_split_lower`, `quadTwist_singleWindow_of_conductor`, `quadTwist_geomShell_of_conductor_and_disc`).

[Construct positive-representative Bézout coefficients, involutive skew-combination separability filters, `embedOver` / `enlarged` separability and Hilbert 90 transport, and unconditional biquadratic genus-field separability](PrimeReciprocals/InvolutiveSeparabilityFilter.lean) (`bezoutPos{Left,Right}`, `bezout_pos_eq`, `cols{2,4}`, `integer_cols{2,4}`, `colOfMat_cols4_{0,1,2,3}`, `skewFilter{Left,Right}`, `skewFilter_{unit,annihilates}_prf`, `involutive_separates_of_skew_combination`, `embedOver_{neg,sub,transportMatrix}`, `enlarged_{separates,hilbert90}_of_skew_combination`, `enlarged_separates_of_neg_squares_bezout`, `biquadraticGenus{TraceOrder,OrderProgram}`, `biquadraticGenus_{orderData,enlarged_separates}`).

[Lower `IdealPresentation` moduli to exact ideal weights and match prime-weight full ideals to ordered degree-1 rows](PrimeReciprocals/ExactWeightIdealMatch.lean) (`classIndex_eq_of_{sameLattice,mutual_columns}`, `IdealPresentation.{change_modulus,lower_of_mul}`, `OrderProgram.enlarged_ideal_at_weight`, `primeWeight_ideal_matches_orderedRow`).

[Transport `productResidue`, compute lifted prime-kernel weight `m^n`, and bound comaximal prime-kernel fiber multiplicity by `n`](PrimeReciprocals/PrimeKernelFiberMultiplicity.lean) (`transport_productResidue`, `CyclicInclusion.lifted_kernel_weight_pow`, `fiberLayers`, `fiberLayer`, `fiberLayer_{zero,succ,take,skip,full,weight_eq_fiberProduct}`, `fiber_count_le_of_kernel_subideal`).

[Construct `SelectedProjection` and class-quotient cardinality bounds via cyclic contraction using opaque atomic-`OrderProgram` helpers](PrimeReciprocals/CyclicContractionSelectedProjection.lean) (`contractionMatch{Body,Map}`, `zeroLabelFilter`, `classTable_contraction_projects`, `CyclicInclusion.{selectedProjection_of_contracted_zero,tagImage_card_le_of_contracted_zero,orbitQuotient_selectedProjection,maximalCyclicQuotient_card_le,maximalCyclicQuotient_card_eq,residueOrbit_selectedProjection,residueOrbit_card_le}`).

[Construct the block-diagonal sign involution `diag(I_h, -I_h)`, cyclic fixed axis, cyclic inclusion, and class-quotient / residue-orbit cardinality bounds for degree-2 block-shift extensions](PrimeReciprocals/QuadraticBlockFixedAxis.lean) (`quadraticSignMat`, `quadraticBlockInvolution`, `isQuadraticBlockTable`, `isQuadraticBlockTable_at`, `quadraticBlockInvolution_{integral,block_zero,block_one,fixes_unit,period,axis}`, `inclusion_two_stdCol_zero`, `quadraticBlock_{firstBlock_regular,respects_involution,cyclicFixedAxis,cyclicInclusion,maximalCyclicQuotient_card_le,maximalCyclicQuotient_card_eq,maximalCyclicQuotient_card_eq_of_base_rows,residueOrbit_selectedProjection,residueOrbit_card_le}`).

[Prove monic quadratic integral closure in maximal `OrderProgram`s, construct the pure imaginary quadratic order `ℤ[√(-d)]` (`d ≥ 1`) with `FourSquares.Wf` dual frame, and establish the mod-4 `NormTag` for `d = 4c + 1`](PrimeReciprocals/PureImaginaryQuadraticOrder.lean) (`maximal_divide_of_monic_quadratic`, `pureCompanion`, `pureConj`, `pureConjugate`, `pureBasis`, `pureMetric`, `pureAdjugate`, `pureCorner`, `pureFrame`, `pureQuadratic{Tables,TraceOrder,OrderProgram}`, `pureQuadratic_{star,trace_metric,valid,field,entries,orderData,norm_eq,enlarged_modFour_normTag}`, `sum_sq_d_mod_four_of_scaled`).

[Construct the unramified biquadratic genus order `ℤ[i] ⊗ ℤ[√(-d)]` (`prime d`, `d = 4c + 1`) with `field`, `orderData`, degree-2 block-shift table over `pureQuadraticOrderProgram d`, and 4-term `Separates` filter on `p.enlarged` for `quadraticBlockInvolution two`](PrimeReciprocals/ImaginaryGenusOrder.lean) (`imaginaryGenus{TraceOrder,OrderProgram}`, `pos_four_ig`, `lt_{two,four}_cases_ig`, `kron_stdCol_eq_stdCol`, `genus_e{2,3}_sq`, `imaginaryGenus_{valid,entries,unit_eq,field,orderData,isQuadraticBlockTable,enlarged_separates}`).

[Prove unconditional `SampleBounds`, exact cyclic quotient cardinality `two`, `SelectedProjection`, and `card ≤ two` for `ℤ[i] ⊗ ℤ[√(-d)]` (`prime d`, `d = 4c + 1`)](PrimeReciprocals/ImaginaryGenusCyclicIndex.lean) with `imaginaryGenus_sampleBounds`, `genusBaseRow_live`, `genusRealRow_mul_inclusion`, `imaginaryGenus_maximalCyclicQuotient_card_eq`, `pureQuadraticOne_primePowWitness`, `imaginaryGenus_primePowWitness`, `imaginaryGenus_residueOrbit_selectedProjection`, and `imaginaryGenus_residueOrbit_card_le`.

[Prove general `ClassImage` quotient locking, presentation-modulus invariance of `orbitQuotient`, and the genus-character dichotomy plus `EulerProjection` for `ℤ[i] ⊗ ℤ[√(-d)] / ℤ[√(-d)]` (`prime d`, `d = 4c + 1`)](PrimeReciprocals/GenusCharacterDichotomy.lean) (`classImageProject_at`, `classImage_card_le_of_finer`, `classImage_card_eq_of_equiv`, `classImage_label_eq_iff_of_finer_of_card_le`, `classPresentations_times_eq`, `orbitQuotient_eq_iff_of_presentations`, `orbitQuotient_card_eq_of_presentations`, `imaginaryGenus_orbitQuotient_card_eq`, `imaginaryGenus_residueOrbit_card_eq`, `imaginaryGenus_orbit_locks_modFourTag`, `imaginaryGenus_principalCoset_modFourTag_one`, `imaginaryGenus_modFour_dichotomy`, `imaginaryGenus_modFour_three_nonprincipalCoset`, `imaginaryGenus_residueOrbit_productCongruence`, `imaginaryGenus_residueOrbit_eulerProjection`).

[Construct the real quadratic trace order `ℤ[(1 + √d)/2]` (`d = 4c + 1`, odd discriminant, trivial involution, `FourSquares.Wf` dual frame), `PosSquareWitness` tensor lifting and `i · √d` product, and all-odd-prime conductor Frobenius-Euler and geometric-shell bridges removing the mod-4 hypothesis](PrimeReciprocals/RealQuadraticConductorBridge.lean) (`realQuadratic_star`, `realQuadratic_trace_metric`, `realQuadratic_valid`, `realQuadratic_entries`, `realQuadratic_field`, `realQuadratic_goodAt`, `realQuadratic_tower`, `PosSquareWitness.realQuadratic`, `PosSquareWitness.tensorRight`, `NegSquareWitness.of_negOne_and_posSquare`, `conductor_realQuadratic_exists_frobSplitOrder`, `conductor_realQuadratic_natEuler_split_lower`, `quadTwist_geomShell_of_conductor_and_modOneDisc`, `odd_mod_four_cases`, `conductor_allOddPrime_exists_frobSplitOrder`, `conductor_allOddPrime_natEuler_split_lower`, `quadTwist_geomShell_of_conductor`).

[Prove unconditional non-principal genus realization (`modFourTag = 3`) and full two-way genus dichotomy for `ℤ[i] ⊗ ℤ[√(-d)] / ℤ[√(-d)]` (`prime d`, `d = 4c + 1`)](PrimeReciprocals/ImaginaryGenusTwoWayDichotomy.lean) (`disc_parities_one`, `signBit_d_eq_par_half_of_neg_mul_one`, `pureQuadratic_negSquareWitness`, `pureQuadratic_degreeOne_signBit_eq_par_half`, `pureQuadratic_degreeOne_modFour_one_rb_one`, `pureQuadratic_degreeOne_modFour_three_rb_zero`, `coprime_four_of_odd`, `pureQuadratic_degreeOne_kernel_modFourTag`, `imaginaryGenus_exists_active_modFour_three`, `imaginaryGenus_decode_one_modFourTag_three`, `imaginaryGenus_nonprincipalCoset_modFourTag_three`, `imaginaryGenus_principalCoset_iff_modFourTag_one`, `imaginaryGenus_nonprincipalCoset_iff_modFourTag_three`, `imaginaryGenus_both_residues_occur`).

[Prove unconditional degree-1 Frobenius splitting, matched exponent-4 `natEulerTable` and geometric-shell twist layer bounds at `q = 4`, unconditional `TagLaws`, and the class-number-independent exponent-2 `euler_tags` upper bound for `ℤ[i] ⊗ ℤ[√(-d)]` (`prime d`, `d = 4c + 1`)](PrimeReciprocals/ImaginaryGenusSplitEulerBounds.lean) (`imaginaryGenus_negSquareWitness_one`, `imaginaryGenus_negSquareWitness_d`, `imaginaryGenus_degreeOne_frob_split`, `imaginaryGenus_quadSplit_four_natEuler_lower`, `imaginaryGenus_quadSplit_four_geomShell_le_layers`, `imaginaryGenus_residueOrbit_tagLaws`, `imaginaryGenus_euler_tags_two`).

[Prove exact `mod 4 = 1` characterization of `zeroLabelFilter`, unconditional exponent-2 `euler_tags` upper bound, arbitrary-cutoff `Projects` contraction, and the two-sided matched-exponent-2 Euler sandwich on `upperTable` for `ℤ[√(-d)]` (`prime d`, `d = 4c + 1`)](PrimeReciprocals/ImaginaryGenusPrincipalSplitUpper.lean) (`selected_zeroLabelFilter_iff_public`, `pureQuadratic_degreeOne_shifted_zero_iff_modFour_one`, `pureQuadratic_ordered_zeroLabel_iff_modFour_one`, `pureQuadratic_ordered_zeroLabel_rb_one`, `imaginaryGenus_zeroLabel_euler_tags_two`, `cyclicInclusion_projects_at_cutoff`, `imaginaryGenus_projects_at_cutoff`, `imaginaryGenus_zeroLabel_euler_sandwich_two`).

[Construct the trivial `n = 1` identity `CyclicInclusion`, prove the general Chebotarev genus-1 theorem and exact linear (exponent-1) Dedekind-zeta Euler sandwich, and deduce Gauss's single-genus theorem for `ℤ[i]` and `𝒪_{-d}` (`prime d`, `d + 1 = 4c`)](PrimeReciprocals/IdentityCyclicGenusOne.lean) (`cyclicInclusion_id`, `transportMatrix_id_eq`, `contractedIdeal_id_classIndex_eq`, `orderProgram_tagImage_card_eq_one_of_primeKernel_zero`, `orderProgram_zeroLabel_euler_sandwich_one`, `binaryZero_tagImage_card_eq_one_and_all_modFour_one`, `binaryZero_zeroLabel_euler_sandwich_one`, `quadratic_tagImage_card_eq_one`, `quadratic_all_active_legendre_one`, `quadratic_zeroLabel_euler_sandwich_one`).

[Prove Gauss's single-genus theorem for real quadratic maximal orders `𝒪_d = ℤ[(1 + √d)/2]` (`prime d`, `d = 4c + 1`) and unify all odd-prime fundamental quadratic discriminants into a single-genus and exact linear (exponent-1) Dedekind-zeta Euler sandwich theorem](PrimeReciprocals/RealQuadraticSingleGenus.lean) (`pos_c_of_prime_modFour_one`, `realQuadraticOrderProgram`, `realQuadratic_orderData`, `realQuadratic_conjugation_star`, `realQuadratic_cyclicFixedAxis`, `realQuadratic_cyclicInclusion`, `realQuadratic_relativeNorm`, `realQuadratic_four_mul_norm_cases`, `realQuadratic_normTag`, `realQuadratic_enlarged_normTag`, `realQuadratic_auto_normTags_productCongruence`, `rb_d_one_of_posSquareWitness`, `realQuadratic_tagImage_card_eq_one`, `realQuadratic_all_active_legendre_one`, `realQuadratic_zeroLabel_euler_sandwich_one`, `oddPrime_fundamentalQuadratic_singleGenus_and_euler_sandwich_one`).

[Assemble the general-degree `N ≥ 1` block-power cyclic generator `diag(I_h, U, ..., U^{N-1})`, prove `respects`, period `N`, fixed-axis inclusion, and package `CyclicFixedAxis`, `CyclicInclusion`, `RelativeNorm`, maximal cyclic quotient bounds, and `SelectedProjection` for arbitrary degree-`N` block-shift orders](PrimeReciprocals/CyclicBlockShiftFixedAxis.lean) (`blockPowerSummand`, `blockPowerAction`, `rowBlock`, `isBlockShiftTable`, `isBlockShiftTable_at`, `shifts_congr_factor`, `isBlockShiftTable_of_quadratic`, `blockPowerAction_integer`, `blockPowerAction_block`, `blockPowerAction_firstBlock`, `inclusion_stdCol_zero`, `blockPowerAction_fixes_unit`, `blockPowerAction_power_block`, `blockPowerAction_period`, `rowBlock_block_eq`, `rowBlock_block_ne`, `rowBlock_blockPowerAction`, `blockPowerAction_axis`, `blockShift_regRep_block`, `blockShift_firstBlock_regular`, `blockShift_respects_blockPowerAction`, `blockShift_cyclicFixedAxis`, `blockShift_cyclicInclusion`, `blockShift_relativeNorm`, `blockShift_maximalCyclicQuotient_card_le`, `blockShift_maximalCyclicQuotient_card_eq`, `blockShift_maximalCyclicQuotient_card_eq_of_base_rows`, `blockShift_residueOrbit_selectedProjection`, `blockShift_residueOrbit_card_le`).

[Construct general-degree `N ≥ 1` integral Lagrange `Separates` filters via linear-factor twisting and binary-doubling `lagrangeState`/`lagrangeLeft`/`lagrangeRight`/`lagrangeProd` (width `2^{N-1}`), transport them across `embedOver` to `p.enlarged`, combine coprime witnesses via explicit Bézout coefficients, and wire the 2-pair Lagrange filter into `blockShift_maximalCyclicQuotient_card_eq_of_two_lagrange`](PrimeReciprocals/CyclicLagrangeSeparabilityFilter.lean) (`colOfMat_hcat_left`, `colOfMat_hcat_right`, `colOfMat_matMul`, `colOfMat_matNeg`, `colOfMat_zero_self`, `filtered_one`, `filtered_hcat`, `annihilates_hcat`, `filtered_sub`, `respects_power`, `respects_shift_sub`, `twistLeft`, `twistRight`, `twistFilter_eval`, `lagrangeState`, `lagrangeLeft`, `lagrangeRight`, `lagrangeProd`, `lagrangeState_zero`, `lagrangeState_succ`, `lagrangeProd_zero`, `lagrangeProd_succ`, `lagrangeLeft_zero`, `lagrangeRight_zero`, `lagrangeLeft_succ`, `lagrangeRight_succ`, `lagrangeProd_integer`, `lagrangeLeft_integer`, `lagrangeRight_integer`, `lagrangeFilter_identity`, `lagrangeFilter_kill_le`, `lagrangeFilter_annihilates`, `cyclic_separates_one`, `cyclic_separates_of_one_lagrange`, `cyclic_separates_of_two_lagrange`, `embedOver_power_transportMatrix`, `embedOver_lagrangeProd`, `enlarged_cyclic_separates_of_one_lagrange`, `enlarged_cyclic_separates_of_two_lagrange`, `enlarged_cyclic_hilbert90_of_two_lagrange`, `enlarged_cyclic_separates_of_coprime_lagrange_bezout`, `blockShift_maximalCyclicQuotient_card_eq_of_two_lagrange`).

[Establish commutative rational algebra (`blockShift_isAlgRightUnit`, `blockShift_isAlgComm`, `blockShift_isCommRatAlg`), basis integrality (`blockShift_integerBasis`), rectangular ambient-root embedding (`radicalAmbientEmbed`, `radicalAmbientEmbed_block`, `radicalAmbientEmbed_unit`), action-based transport reduction (`transportAt_of_basis`, `radicalAmbientEmbed_transport_basis`, `radicalAmbientEmbed_transportAt`), and `isRatField`/`orderData` criteria from a left inverse or injectivity (`blockShift_isRatField_of_ambient_retraction`, `blockShift_isRatField_of_ambient_injective`, `blockShift_orderData_of_ambient_injective`) for arbitrary degree-`N` block-shift radical tables with zero `GRH/` imports](PrimeReciprocals/BlockShiftRadicalAlgebraField.lean).

[Construct general residue and power-residue character tags (`modResidueTag`, `powerResidueTag`), coprime cancellation and `NormTag` builders/descent (`rem_mul_cancel_of_coprime`, `rem_pw_mul_cancel_of_coprime`, `modResidueTag_normTag`, `powerResidueTag_normTag`, `elementNorm_pow_scale_unit`, `NormTag_enlarged_of_coprime_denom`, `NormTag_enlarged_of_prime_gt_denom`, `classResidueTag_principal_eq`), general degree-`N` cyclic orbit locking and `EulerProjection` (`cyclic_orbitQuotient_card_eq`, `cyclic_residueOrbit_card_eq`, `cyclic_orbit_locks_residueTag`, `cyclic_principalCoset_residueTag_eq`, `cyclic_nonPrincipal_of_residueTag_ne`, `cyclic_residueOrbit_productCongruence`, `cyclic_residueOrbit_eulerProjection`), and ambient-embedded block-shift packaging (`blockShiftOrderProgram`, `blockShift_ambient_cyclicInclusion`, `blockShift_ambient_eulerProjection`, `blockShift_ambient_orbit_locks_residueTag`) with zero `GRH/` imports](PrimeReciprocals/CyclicResidueOrbitLocking.lean).

[Eliminate the explicit `(N * h)`-dimensional retraction `L` from `BlockShiftRadicalAlgebraField` and `CyclicResidueOrbitLocking` via Kummer / ambient-automorphism twisting (`Sig · J₀ ≈ J₀`, `D · J₀ ≈ J₀ · U`, `D · W ≈ W · D`, `Sig · W ≈ (W · D) · Sig`): twisting and intertwining (`power_intertwine_rect`, `sigma_twist_power_base`, `radicalAmbientEmbed_intertwines_blockPowerAction`, `diagBasePower`, `diagBasePower_block`, `rowBlock_diagBasePower`, `radicalAmbientEmbed_intertwines_diagBasePower`), upper-block eliminators (`elimAbove`, `elimAbove_zero`, `elimAbove_succ`, `ambientElim`, `ambientElim_zero`, `ambientElim_succ`, `radicalAmbientEmbed_intertwines_elimAbove`, `rowBlock_elimAbove_kill`, `rowBlock_zero_elimAbove_cancel`, `col_decomp_of_higher_zero`, `col_zero_of_all_rowBlocks_zero`, `kummer_kernel_firstBlock_zero`), downward block peeling (`shiftDownMat`, `shiftDownMat_block_zero`, `shiftDownMat_block_succ`, `rowBlock_shiftDownMat`, `rowBlock_zero_power_shiftDown`, `radicalAmbientEmbed_shiftDown_decomp`, `kummer_all_blocks_zero`, `radicalAmbientEmbed_injective_of_kummer_twist`), automatic left-invertibility of `W` (`ambient_radical_left_inverse`, `ambient_radical_left_inverse_of_nonzero_det`), and end-to-end field/order/orbit-locking packaging (`blockShift_isRatField_of_kummer_twist`, `blockShift_isRatField_of_base_kummer_twist`, `blockShift_orderData_of_base_kummer_twist`, `blockShift_kummer_cyclicInclusion`, `blockShift_kummer_eulerProjection`, `blockShift_kummer_orbit_locks_residueTag`) with zero `GRH/` imports](PrimeReciprocals/BlockShiftKummerInjectivity.lean).

[Construct the canonical degree-`N` block-shift operator `blockShiftMat X B N h s` (via `matSum`) and multiplication table `blockShiftTable F B N h` (via `MasterCertificate.sequence`), eliminating the unspecified table `E`, `htab`, and `wf` hypotheses from Waves 89–93: unconditional well-formedness (`wellFormedRect_matSum`, `wellFormedRect_congr_all`, `wellFormedRect_blockShiftMat`, `blockShiftTable_wellFormed`), shift action (`blockShiftMat_step`, `blockShiftMat_shifts`, `blockShiftTable_isBlockShiftTable`), table-free algebra/integrality/field/order (`blockShiftTable_isCommRatAlg`, `blockShiftTable_integerBasis`, `blockShiftTable_isRatField_of_base_kummer_twist`, `blockShiftTable_orderData_of_base_kummer_twist`, `canonicalBlockShiftOrder`), and table-free/retraction-free/2-pair-Lagrange-wired orbit locking (`canonicalBlockShift_kummer_cyclicInclusion`, `canonicalBlockShift_kummer_eulerProjection`, `blockShift_kummer_lagrange_orbit_locks_residueTag`, `canonicalBlockShift_kummer_lagrange_orbit_locks_residueTag`) with zero `GRH/` imports](PrimeReciprocals/BlockShiftTableConstruction.lean).

[Prove the closed-form Kummer Lagrange product, explicit rational inverse, and internal Galois twist for degree-`N` (`N ≥ 2`) block-shift radical algebras: `diffProd` (`diffProd_zero`, `diffProd_succ`, `diffProd_inRegAlg`, `diffProd_integer`, `diffProd_leftInv_of_freePowers`), `blockPowerAction_mul_block_vec`, `power_blockPowerAction_mul_block_one_vec`, `blockShift_algMul_block_one`, `blockShift_lagrangeProd_theta`, `kummerLagrangeInv`, `blockShift_lagrangeProd_theta_mul_inv`, `blockShiftTable_lagrangeProd_theta_mul_inv`, and `blockShift_internal_kummer_twist` / `blockShiftTable_internal_kummer_twist` with zero `GRH/` imports](PrimeReciprocals/BlockShiftKummerLagrangeWitness.lean).

[Prove scaled separability (`ScaledSeparates`, `scaled_filtered_orbit`, `scaled_filtered_orbit_nonzero`, `Separates.toScaledSeparates`, `hilbert90_of_scaledSeparates`, `cyclic_scaledSeparates_of_one_lagrange`, `enlarged_cyclic_scaledSeparates_of_one_lagrange`), denominator-cleared Kummer witness (`kummerTheta`, `kummerTheta_integer`, `kummerLagrangeScale`, `kummerLagrangeCleared`, `kummerLagrangeScale_pos`, `kummerLagrangeCleared_integer`, `kummerLagrangeScale_prime_unit`, `blockShift_lagrangeProd_kummerTheta_cleared`, `blockShiftTable_lagrangeProd_kummerTheta_cleared`), automatic integral degree-`N` (`N ≥ 2`) Hilbert 90 (`blockShift_kummer_scaledSeparates`, `blockShift_kummer_hilbert90`, `blockShift_kummer_twist_hilbert90`, `canonicalBlockShift_kummer_hilbert90`), and 1-pair / coprime-auxiliary residue-tag orbit locking (`blockShift_maximalCyclicQuotient_card_eq_of_one_lagrange`, `blockShift_kummer_separates_of_integral_inv`, `blockShift_kummer_separates_of_coprime_aux`, `blockShift_kummer_unimodular_orbit_locks_residueTag`, `canonicalBlockShift_kummer_unimodular_orbit_locks_residueTag`, `blockShift_kummer_coprime_orbit_locks_residueTag`, `canonicalBlockShift_kummer_coprime_orbit_locks_residueTag`) with zero `GRH/` imports](PrimeReciprocals/BlockShiftKummerIntegralSeparability.lean).
