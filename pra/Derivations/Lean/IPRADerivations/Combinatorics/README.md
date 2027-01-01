# `Combinatorics`

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **609 Lean modules** deriving combinatorial identities, congruences, and finite extremal results in `Prf PRAAx` from the packets in [`pra/docs/proofs/combinatorics/`](../../../../docs/proofs/combinatorics/README.md).

[Factorial growth](FactorialGrowth.lean) gives `m·2^K ≤ H!`
whenever `1 ≤ m` and `m + K ≤ H`, using monotonicity of the factorial.

[Dyadic binomial Legendre transform and power-sensor activation](BinomialLegendreActivation.lean)
formalizes `2^R · blog(binom L K) ≤ 2^R · (R · K) + 3 · L` for all `K ≤ L` and
its single- and multi-sensor activation gain–cost and pressure-increment bounds.

[Hermite bit-sharpening and multihomogeneous window circuits](HermiteBitSharpeningAndWindowCircuits.lean)
formalizes bounded sum reversal, the homogeneous Hermite–Bézout partition of
unity `X^k R_k(X,Z) + Z^k R_k(Z,X) = (X+Z)^{2k-1}`, idempotent evaluation
`P_k(M) = M`, the `L^1` coefficient bound `∑_{m < 2k} |a_m| ≤ 3^{2k-1}`, odd top
parity, the cubic `k = 2` operator identity, slow-displacement exclusion, and
multihomogeneous window-circuit subvector/binomial bounds.

## Main themes

- [Enumerate homogeneous exponents](Multinomial/ExponentWords.lean), [read the enumeration as a bijection](Multinomial/ExponentReading.lean) and [evaluate products of multinomial coefficients](Multinomial/PairingMultinomial.lean).

- **Ordered frames** give [a two-term recurrence](FrameMoments/FrameProducts.lean) for [scaled frame counts](FrameMoments/ScaledFrames.lean). [Alternating terms](FrameMoments/AlternatingTerms.lean) give [the two moment recurrences](FrameMoments/AlternatingSums.lean) and [division-free interpolation](FrameMoments/Interpolation.lean). [Weight the frame counts](FrameMoments/WeightedFrames.lean) and [reduce to the final moment](FrameMoments/Vanishing.lean) to [evaluate the norm](FrameMoments/Norm.lean) under the [specified values on the support](FrameMoments/Profile.lean). [Compute the weighted moments by counting rows and columns](FrameMoments/Incidence.lean). [Derive the update from lift counts](FrameMoments/LiftCounts.lean) and [average successive weights](FrameMoments/LiftAveraging.lean). [Compute the height](FrameMoments/LiftSequence.lean) from occupied cosets and [derive the power counts](FrameMoments/LiftHistory.lean).
- [Count kernels by residue incidence](WeightedTests/ResidueIncidence.lean).
- [Evaluate a weighted incidence sum](WeightedTests/WeightedIncidence.lean)
  when the weight is constant away from zero wherever the count differs from its mean.
  For an `M` by `N` table with exact row and column tests, `kernel_balance`
  equates `N` times the row kernel count with `M` times the column kernel count.
- [Repeat a finite support](RepeatedSupport.lean) once per label and
  [match the labelled choices](RepeatedSupportMatch.lean) to compare weighted fiber counts.
- [Reverse a move and its decoration](DecoratedBijection.lean) by checking the two
  coordinates before packing them into a single index. Inverse
  maps on accepted pairs give equal counts.
- **Finite weighted tests** include [score maximization](WeightedTests/SpreadFixerChoice.lean), [absorption](WeightedTests/SpreadFixerScore.lean) and [counting a labelled subset](WeightedTests/SpreadFixerSplit.lean).
  The [minor mask](WeightedTests/SpreadMinorMask.lean) selects rows passing every test at a place.
  The [single-prime bound](WeightedTests/SpreadLinkMeet.lean) keeps an arbitrary multiplicity in the frame estimate.
  The [local product](WeightedTests/SpreadMassLocalDensity.lean) and [neighbor label count](WeightedTests/SpreadMassNeighbors.lean) bound finite density losses.
[Prime kernel tests](WeightedTests/SpreadPrimeBlocks.lean) certify that
every leading block has trivial kernel when a row passes the mask.
[Assignment extension](WeightedTests/SpreadAssignmentChild.lean)
writes a condition into the first vacant digit. [Coset labels](WeightedTests/SpreadAssignmentCosets.lean)
record the images of all occupied digits.
[Nonzero labels](WeightedTests/SpreadAssignmentTags.lean) distinguish the
two kinds of stabilizer. [Coordinate balance](WeightedTests/SpreadCoordinateBalance.lean)
counts the coincidences of any two dual readings.
[Leading coordinates](WeightedTests/SpreadCoordinatePrefix.lean)
restrict a packed matrix pairing to the width of its two inputs.
[Transpose](WeightedTests/SpreadCoordinateTranspose.lean) and
[product evaluation](WeightedTests/SpreadAssignmentEvaluation.lean) construct
the tested matrix directly from the two action tables.
[Preimages of the basis vectors](WeightedTests/MatrixDualBasis.lean) give the inverse transpose, [computed by bounded search](WeightedTests/MatrixDualSearch.lean) from an injective matrix at each slot.
[Check a coordinate by pairing](WeightedTests/MatrixDualTransport.lean) to [recover the dual transport law](WeightedTests/MatrixDualAction.lean) from the original one.
[Recover invertibility for a regular action](WeightedTests/MatrixRegularAction.lean) by taking the relative index of the identity twice.
[Pack a square matrix as one integer](WeightedTests/MatrixCodeAction.lean) and [multiply the codes](WeightedTests/MatrixCodeProduct.lean) without increasing the storage bound.
[Search for both inverse identities](WeightedTests/MatrixCodeInverse.lean) to [compute relative products](WeightedTests/MatrixCodeRelative.lean) on invertible codes.
[Store a tuple of matrices](WeightedTests/MatrixCodeTuple.lean) and [translate all places at once](WeightedTests/MatrixCodeTranslation.lean).
[Combine the two tuple codes](WeightedTests/MatrixCodePair.lean) and [translate both with a single index](WeightedTests/MatrixCodeSimultaneous.lean).
[Compare interval sizes by retractions](FiniteRetraction.lean). [Pack classes of the same size](UniformClasses.lean) and [count the members of an initial set of classes](UniformClassSelection.lean). [Reindex signed sums](SignedReindex.lean) using a computed bijection. [Compare fibers by translation](FiberTranslations.lean) and [count uniform blocks](UniformBlocks.lean). [Average over permutations](PermutationAverage.lean) and [propagate the first vanishing total](PermutationRecurrence.lean). [Reflect forward invariance along a finite permutation](PermutationFilter.lean).
[Reindex natural sums](NaturalReindex.lean) by a map with a left inverse
on the same interval. Each program may use a separate parameter.

[Compute the inverse of a bounded injective key](InjectionPreimage.lean)
by searching the same interval. The key itself certifies
the reindexing by its inverse.

[Read the summands in key order](InjectionSum.lean) and, when
`c·h = N`, partition the original sum into `c`
blocks of size `h`.

[Exchange two indices](IndexSwap.lean) to [put the identity first](WeightedTests/MatrixCodeFilter.lean) and [test the matrix tuples](WeightedTests/MatrixCodeTest.lean).
[Rank and select the accepted tuples](WeightedTests/MatrixCodeEnumeration.lean) and [compute the two inverse permutations of their ranks](WeightedTests/MatrixCodeRanks.lean).
[Flatten a matrix tuple into digits](WeightedTests/MatrixTupleDigits.lean). [Bound the simultaneous order times the grid denominator](WeightedTests/MatrixTupleGridBound.lean). [Compute the relative translation of two tuple ranks](WeightedTests/MatrixTupleDifference.lean).
[Identify the one-place enumeration](WeightedTests/MatrixTuplePlace.lean), [pack one-place ranks in a new radix](WeightedTests/MatrixTuplePacking.lean) and [permute tuple ranks into tensor order](WeightedTests/MatrixTuplePower.lean). [Read translations and inverse translations digit by digit](WeightedTests/MatrixTuplePowerAction.lean).
[Enumerate a single tuple](WeightedTests/MatrixTupleEnumeration.lean) and [split and recombine simultaneous ranks](WeightedTests/MatrixTupleRanks.lean).
[Compute the product order](WeightedTests/MatrixTupleCardinality.lean) and [translate ranks in one factor](WeightedTests/MatrixTuplePermutation.lean).
[Translate tuple ranks on both sides](WeightedTests/MatrixTupleMotion.lean).
Use `permutes_motion` for the permutation `i ↦ a⁻¹ i b` and its inverse.

For q ≥ 2 and j < f, [multiply at just the marked coordinate j](WeightedTests/MatrixTupleSlotProduct.lean).
For in-range ranks, (0,i,0)·(r,h,u) = (r,i·h,u), where i·h
denotes the rank of the one-place product. With zero for
the identity, this factors (r,i,u) as (0,i,0)·(r,0,u).

At the same coordinate, [right multiplication](WeightedTests/MatrixTupleSlotRightProduct.lean) gives
(r,i,u)·(0,h,0) = (r,i·h,u).

[Project translations to each factor](WeightedTests/MatrixTupleFactors.lean) and [recover their Cartesian action](WeightedTests/MatrixTupleCartesian.lean). [Project the product to one tuple factor](WeightedTests/MatrixTupleRankProduct.lean).
[Sum over either factor or its identity fiber](WeightedTests/MatrixTupleSums.lean).
[Sum a slice in either direction](WeightedTests/MatrixTupleSlices.lean) and [reduce conjugation correlations to one factor](WeightedTests/MatrixTupleCorrelations.lean).
[Fix entries of invertible tuples](WeightedTests/MatrixTupleFixed.lean) and [sample the two filters jointly](WeightedTests/MatrixTupleSamples.lean). [Recognize cosets](WeightedTests/MatrixSampleCosets.lean), [enumerate their entries](WeightedTests/MatrixSampleCoordinates.lean), [compare origins](WeightedTests/MatrixSampleOrigins.lean) and [verify uniformity for transitive patterns](WeightedTests/MatrixSamplePattern.lean). [Split a rank along the two axes](WeightedTests/MatrixTupleAxes.lean). [Insert a single coordinate and recover its rank](WeightedTests/MatrixTupleAxisSection.lean). [Transport entries by conjugation](WeightedTests/MatrixTupleTransport.lean). [Reverse the tuple](WeightedTests/MatrixTupleReversal.lean) and [compose right differences](WeightedTests/MatrixRankDifferenceChain.lean).
[Compare product entries term by term](WeightedTests/MatrixCodePaths.lean) and [preserve a transitive mask](WeightedTests/MatrixTuplePaths.lean). [Obtain a subgroup of invertible tuples](WeightedTests/MatrixTupleSubgroup.lean).
[Verify the rank permutations](WeightedTests/MatrixCodePermutation.lean), [read the two actions](WeightedTests/MatrixCodeRows.lean), [recover the dual identity](WeightedTests/MatrixDualNeutral.lean) and [change either starting frame](WeightedTests/MatrixSeedTransport.lean).
[Transport at both moduli](WeightedTests/MatrixCodeTransport.lean), [carry the frame parameters](WeightedTests/MatrixRowPayload.lean), [pair the split frame at the origin](WeightedTests/MatrixSplitFrame.lean) and [propagate the zero on a preserved line](WeightedTests/MatrixFirstLine.lean).
[Verify the origin preserves the line](WeightedTests/MatrixOriginLine.lean) and [derive the frame laws](WeightedTests/MatrixFrameLaws.lean) on [both residue tables](WeightedTests/MatrixCodeFrames.lean).
[Check inverse images of a line](WeightedTests/MatrixLineFilter.lean), [keep passing entries in place](WeightedTests/MatrixLineListing.lean) and [certify membership from arbitrary scalar witnesses](WeightedTests/MatrixLineWitness.lean).
[Associate the tuple products](WeightedTests/MatrixTupleAssociativity.lean) and [compose inverse translations on ranks](WeightedTests/MatrixRankAssociativity.lean).
[Relative ranks are unchanged by simultaneous translation](WeightedTests/MatrixRankDifference.lean).
[Rotate a class function on a product of ranks](WeightedTests/MatrixTupleRotation.lean).
[Translation sends rank zero to the translating rank](WeightedTests/MatrixRankOrigin.lean).
[Right multiplication permutes the simultaneous ranks](WeightedTests/MatrixRankRightTranslation.lean).
[Divide with a fixed right argument](WeightedTests/MatrixRankDivision.lean), [conjugate the ranks](WeightedTests/MatrixRankConjugation.lean), [form the right difference](WeightedTests/MatrixRankRightDifference.lean), [average over conjugation](WeightedTests/MatrixRankConjugationMean.lean) and [detect the identity](WeightedTests/MatrixRankUnit.lean) in products and differences.
[Full assignments](WeightedTests/SpreadAssignmentFull.lean) fix every
reading. [Bounded search](WeightedTests/SpreadImageSearch.lean) supplies
[labels](WeightedTests/SpreadImageLabels.lean) for a list with repetitions.
[Residue orbits](WeightedTests/SpreadResidueOrbit.lean) and
[selection bounds](WeightedTests/SpreadSelectionCount.lean) use only finite weighted sums.
[Weighted partitions](WeightedTests/SpreadWeightedFibers.lean) and
[positive normalization](WeightedTests/SpreadPowerComparison.lean) give
[a sum estimate](WeightedTests/SpreadFiberEstimate.lean) from a bound
on a power of the reference mass in each class.
[A uniform bound on the mass of a fibre](WeightedTests/FiberMassBound.lean) bounds the total by that mass times the number of labels. [Empty inputs](WeightedTests/EmptyFiberMass.lean) admit any such bound.
[Square bounds](WeightedTests/SpreadPairProduct.lean) and
[fourth-power budgets](WeightedTests/SpreadFourthBudgets.lean) supply
the [fourth-power comparison](WeightedTests/SpreadFourthSum.lean).
[Output fibers](WeightedTests/SpreadPortionFibers.lean) transfer the
result to a selected total.
[Reciprocal weights](WeightedTests/SpreadReciprocalWeights.lean)
multiply all divisors except the current one. [Three gain estimates](WeightedTests/SpreadFourthCases.lean)
supply pointwise bounds for a [weighted family](WeightedTests/SpreadFiberFamily.lean)
with separate output and label maps.
[A partial partition](WeightedTests/SpreadPartialPartition.lean) ignores
out-of-range inputs and bounds the weight of any member by its fiber.
[Pair allowances](WeightedTests/SpreadPairAllowance.lean) clear the
moment and gain denominators in both the square and count bounds.
[Computed weights](WeightedTests/SpreadComputedAllowance.lean) use complementary products.
[Local costs](WeightedTests/SpreadComputedRates.lean) and reciprocal counts suffice for the test.
[Local budgets](WeightedTests/SpreadLocalBudgets.lean) handle a common gain or a choice of ranks.
[Projection](WeightedTests/SpreadReciprocalTransport.lean) compares reciprocal sums.
[Fourth powers](WeightedTests/SpreadTransferFourth.lean) absorb the multiplicity loss.
[Counts by projection](WeightedTests/SpreadProjectedCounts.lean) allow a different multiplicity bound for each label.
[A ninth-power comparison](WeightedTests/SpreadNinthPower.lean) supplies room for the
[frame exponent and the number of labels](WeightedTests/SpreadPreimagePowers.lean).
[Three indices](WeightedTests/SpreadFrameAddress.lean) suffice to decode a pair in a fiber.
[Pack the projection and frame indices](WeightedTests/SpreadFrameKeys.lean) and [invert the key by search](WeightedTests/SpreadFrameDecoder.lean). [Obtain the projection estimate](WeightedTests/SpreadFrameProjection.lean) from separation and the individual frame bounds.
[Rank each term](WeightedTests/SpreadFrameList.lean) in a list over the reference and mark. The [two ranks recover both terms](WeightedTests/SpreadFrameMembers.lean), giving the [pair projection](WeightedTests/SpreadFramePairs.lean) from a count of single terms.
[Combine the six frame factors](WeightedTests/SpreadFrameExponent.lean), [pack their coordinates](WeightedTests/SpreadFrameColors.lean) and [read the resulting key](WeightedTests/SpreadFrameColorKeys.lean) to [count terms by color](WeightedTests/SpreadFrameColorCount.lean).
The [two radius inequalities](WeightedTests/SpreadFrameRadii.lean) make the moduli large enough for exact recovery of the product matrices and shared vectors.
[Reference counts](WeightedTests/SpreadReferenceCounts.lean) share a target moment across source families.
[Cleared gains](WeightedTests/SpreadClearedGains.lean) use half powers of squared discriminants.
[The upper moment inequality](WeightedTests/SpreadUpperMoment.lean) uses the
[coordinate and factorial bound](WeightedTests/SpreadCoordinatePrice.lean).
[The rounded upper endpoint](WeightedTests/SpreadUpperClock.lean) absorbs the prime window and root error together.
[Lower bounds on the Bessel columns](WeightedTests/SpreadBesselLower.lean) and
[factorial cancellation](WeightedTests/SpreadReverseMass.lean) give the
[upper ratio from two mass totals](WeightedTests/SpreadReverseTotals.lean).
[Comparing rational powers](WeightedTests/SpreadMassComparison.lean) gives
[a common exponent](WeightedTests/SpreadMassStep.lean) for the
[rank product](WeightedTests/SpreadMassSeries.lean) and its
[rescaled variant](WeightedTests/SpreadMassSquareSeries.lean).
[Orbit counts](WeightedTests/SpreadMassOrbit.lean) use
[slots](WeightedTests/SpreadNeighborSlots.lean),
[orientations](WeightedTests/SpreadNeighborOrientation.lean),
[charts](WeightedTests/SpreadNeighborCharts.lean) and
[transports](WeightedTests/SpreadNeighborTransports.lean).
[Exponent reduction](WeightedTests/SpreadReversePayment.lean) and the
[product bound](WeightedTests/SpreadFrameProduct.lean) give
[a volume estimate](WeightedTests/SpreadFrameVolume.lean) for
[explicit frame factors](WeightedTests/SpreadFrameFactors.lean).
[The frame ratio](WeightedTests/SpreadFrameRatio.lean) uses the full level power.
[The computed frame bound](WeightedTests/SpreadFrameBound.lean) supplies the positive rank
branch of the [mixed program](WeightedTests/SpreadMixedProgram.lean).
The [same-class program](WeightedTests/SpreadSameProgram.lean) uses one common gain.
[Volume comparison](WeightedTests/SpreadFrameComparison.lean),
[exponent loss](WeightedTests/SpreadFrameLoss.lean) and
[cardinality transfer](WeightedTests/SpreadFrameCounts.lean) control
[the frame expression against the main moment](WeightedTests/SpreadFrameMain.lean).
[Absorbing the loss](WeightedTests/SpreadFrameAbsorption.lean) leaves room for local errors.
[Sum pointwise estimates](WeightedTests/UniformCutoff.lean) over a selected subset.
[Matrix table counts](WeightedTests/MatrixCodeBudget.lean) fit a cubic exponent with room for an extra power of the base.
The [level bound](WeightedTests/SpreadGaugeLevel.lean) and
[gauge arithmetic](WeightedTests/SpreadGaugeBound.lean) give
[common bounds](WeightedTests/SpreadGaugeParameters.lean) for both terms.
[Corank control](WeightedTests/SpreadGaugeCorank.lean) and
[the integer gain](WeightedTests/SpreadGaugePair.lean) use the same local inequality.
[Complementary discriminants](WeightedTests/SpreadGaugeSplitting.lean) give the gain by cancellation.
[Three determinant factors](WeightedTests/SpreadGaugeFactors.lean) suffice for each side.
[Trace factors](WeightedTests/SpreadGaugeTraceFactors.lean) leave one power per complementary
dimension, cancelled by the [pairing determinant](WeightedTests/SpreadGaugeTraceGain.lean).
The [level gain](WeightedTests/SpreadSchurLevel.lean) absorbs both kernel powers.
Combine [two masses](WeightedTests/SpreadSchurProduct.lean) to give the
[minor estimate](WeightedTests/SpreadSchurPrice.lean).
[Pair counts](WeightedTests/SpreadSchurCounts.lean) and
[translate sums](WeightedTests/SpreadSchurTranslate.lean) give
[a directional weight estimate](WeightedTests/SpreadSchurWeights.lean).
Multiply [bounds at each place](WeightedTests/SpreadSchurPlace.lean),
[clear the minor](WeightedTests/SpreadSchurNormalization.lean) and
[absorb the frame box](WeightedTests/SpreadSchurBox.lean) in the
[kernel estimate](WeightedTests/SpreadSchurKernel.lean).
For [product grids](WeightedTests/SpreadSchurSum.lean) the sum bounds are local to each place.
[Cutoff shares](WeightedTests/SpreadSchurCutoff.lean) give a
[bound for each frame](WeightedTests/SpreadSchurPortions.lean).
A [refinement](WeightedTests/SpreadSchurRefine.lean) suffices for
[counting frames](WeightedTests/SpreadSchurFrameCount.lean).
Use [group divisors](WeightedTests/SpreadSchurGroup.lean) to
[compute the shares exactly](WeightedTests/SpreadSchurReduction.lean).
Pack [coordinate digits](WeightedTests/SpreadSchurDigits.lean) into
[buckets](WeightedTests/SpreadSchurBuckets.lean) to
[count separated frames](WeightedTests/SpreadSchurCells.lean).
The [dimension bound](WeightedTests/SpreadSchurSpace.lean) pays for
[the frame count](WeightedTests/SpreadSchurCost.lean) in
[one directional estimate](WeightedTests/SpreadSchurGridCost.lean).
The [common denominators cancel](WeightedTests/SpreadSchurCancellation.lean)
when comparing two directions.
A [scalar inequality](WeightedTests/SpreadSchurScalar.lean) gives [Cauchy–Schwarz for majorants](WeightedTests/SpreadSchurMajorant.lean). Apply it to [two cutoffs](WeightedTests/SpreadSchurCutPair.lean) with [reciprocal weights](WeightedTests/SpreadSchurReciprocal.lean) and [clear the denominators](WeightedTests/SpreadSchurBalance.lean).
Reindex [positive terms](WeightedTests/SpreadSchurPullback.lean) into a [scaled row](WeightedTests/SpreadSchurAlign.lean). [Exchange the sums](WeightedTests/SpreadSchurSlices.lean) to use [a separate frame grid at each node](WeightedTests/SpreadSchurVarying.lean).
For the open cell, [bound each place](WeightedTests/SpreadOpenPlace.lean), [multiply the estimates](WeightedTests/SpreadOpenProduct.lean) and [absorb the loss](WeightedTests/SpreadOpenExponent.lean). [Cancel the degree factors](WeightedTests/SpreadOpenScale.lean) in the [volume comparison](WeightedTests/SpreadOpenWeights.lean). The [cutoff error](WeightedTests/SpreadOpenTail.lean) and [pairing](WeightedTests/SpreadOpenPrice.lean) have separate bounds.
[Bound the frame denominator](WeightedTests/SpreadOpenDenominator.lean) and [combine its cost with the degree](WeightedTests/SpreadOpenClock.lean). This proves the [cutoff allowance](WeightedTests/SpreadOpenAllowance.lean) and [the two moment comparisons](WeightedTests/SpreadOpenBudgets.lean) from the original volume and cardinality data.
[Bound weighted frame products](WeightedTests/SpreadOpenFactors.lean) using [rational columns](WeightedTests/SpreadOpenColumns.lean). [Compute the local constant](WeightedTests/SpreadOpenGeometry.lean), [tabulate it](WeightedTests/SpreadOpenTable.lean) and [verify the bounds](WeightedTests/SpreadOpenConstants.lean) at the [specified parameters](WeightedTests/SpreadOpenOrder.lean).
Compute the [numerator](WeightedTests/SpreadOpenProducts.lean) and [denominator](WeightedTests/SpreadOpenPowers.lean) of the frame product. The [clock estimate](WeightedTests/SpreadOpenClockBound.lean) pays for the residual [sphere factors](WeightedTests/SpreadOpenSphere.lean). Combine the [degree estimate](WeightedTests/SpreadOpenDegree.lean) and [class counts](WeightedTests/SpreadOpenCounts.lean) to [cancel the covolume factors](WeightedTests/SpreadOpenCovolume.lean) for [the computed place table](WeightedTests/SpreadOpenMeasure.lean).
Build [the two blocks of weights](WeightedTests/SpreadOpenWeightsTable.lean), [evaluate the degree product](WeightedTests/SpreadOpenDegreeProduct.lean) and [obtain the table inputs](WeightedTests/SpreadOpenData.lean) from bounds on the individual scales.
[The squared maximum](WeightedTests/SpreadGaugeMaximum.lean) computes the scaled gauge.
[Frame intersections](WeightedTests/SpreadAssignmentMeet.lean) give a
[norm threshold](WeightedTests/SpreadMeetThreshold.lean) on full stabilizers.
[The first block](WeightedTests/SpreadFirstBlock.lean) detects scalar
translates preserving an isotropic line. [Both masks](WeightedTests/SpreadUnlisted.lean)
are bounded by the complement of the list when every entry fails that block.

- **Multi-index factorials and multinomial coefficients** use [Legendre bounds](LegendreBounds.lean) to estimate [products of factorials](MultiIndexFactorial.lean) and prove [prime-power divisibility](Multinomial/PrimePower.lean). The [exact quotient](Multinomial/Basic.lean), [one-coordinate decrement](Multinomial/Decrement.lean), [point exponents](Multinomial/Point.lean), [weighted degrees](Multinomial/WeightedDegree.lean), [last-letter counts](Multinomial/Predecessors.lean), [carry](Multinomial/Carry.lean), [last positive index](Multinomial/Axis.lean), [split](Multinomial/Split.lean) and [pure-index](Multinomial/Pure.lean) arguments lead to [multinomial valuations](Multinomial/Valuation.lean) and [rational weights](Multinomial/RationalWeights.lean).

- **Classical sequences and identities:** binomial coefficients including the [linear term](BinomialOne.lean) and [two disjoint choices](BinomialDisjoint.lean), Catalan numbers, Fibonacci and Lucas identities (`FibonacciGcd`), Bell numbers (`BellTouchard`), Stirling/Narayana/derangement identities.
- **Prime-power and modular congruences:** Legendre's factorial valuation and its [strict bound](FactorialValuationBound.lean), the [valuation](FactorialPrimeSquare.lean) and [unit part](FactorialSquareUnit.lean) of (p²)! (`LegendreFact`, `LegendreDigits`), Lucas's theorem (`LucasStep`, `LucasDigits`), Kummer's carry theorem (`KummerCarries`, `KummerDigits`), and Touchard congruences.
- **Finite Ramsey and graph theory:** explicit finite Ramsey bounds and witnesses (`RamseySixteen`, `RamseySeventeen`, $R(3,3)=6$, $R(3,3,3)=17$), handshaking, trees/forests, cut spaces, and finite colouring/matching certificates.

## Newton sums on an arithmetic progression

[Sum the even and odd terms separately](NewtonBernoulli.lean)
for the powers `(a+iN)^k`. When `a < N ≤ w`, `k+1 ≤ w` and
`w ≥ 4`, the [signed difference](NewtonBernoulliBound.lean)
satisfies `|β|+2 ≤ 2^(4w²)`.

[Extract the linear term](BinomialLinear.lean) of `(−1)^j (k+1)! C(m,j+1)`
for `j ≤ k`, using the binomial that vanishes above m.

The [two parity sums](NewtonBernoulliDifference.lean) for `(a+iN)^k` agree above degree k
by a recurrence using only rows j and j+1.

[Compare adjacent degrees](NewtonBernoulliExpansion.lean) using
the boundary terms of each Newton summand.

[Evaluate the Newton sum](NewtonBernoulliPoint.lean) at any
natural index i. The terms through degree k give exactly `(a+iN)^k`.

[Sum the first m values](NewtonBernoulliPrefix.lean) by replacing each binomial
weight `C(i,j)` by `C(m,j+1)`.

[Separate the remainder in each row](NewtonBernoulliRemainder.lean) after multiplying
by `(k+1)!`.

For all natural `N,k,a,m` the [exact identity](NewtonBernoulliCoefficient.lean) is
`(k+1)! ∑_{i<m} (a+iN)^k = m β(N,k,a) + m² R(N,k,a,m)`
with integer `R`.

[Split a sum of length hm](NewtonBernoulliDistributionSum.lean) into h sums of length m
with starting values `a+jN` and step `hN`, taking out `h^k`.

[Add the integer coefficients and remainders](NewtonBernoulliLifts.lean) for
the h starting values `a+jN` with common step `hN`.

For `h ≥ 1` the [distribution law](NewtonBernoulliDistribution.lean) is
`β(hN,k+1,ha) = h^k ∑_{j<h} β(hN,k+1,a+jN)`
with arbitrary starting value a and step N.

[Pair opposite indices](NewtonBernoulliReflectionTerms.lean)
in the progressions starting at a and N−a.

[Reverse the progression](NewtonBernoulliReflectionSum.lean) and sum the reflected powers,
retaining the lower degree correction and the integer remainder.

For `a ≤ N`, [reflection](NewtonBernoulliReflection.lean) gives
`β(N,k,N−a) = (−1)^k β(N,k,a)`.

[Shift the progression by one step](NewtonBernoulliEndpoint.lean) to identify the
coefficients at `0` and `N` in degrees at least two. Reflection then
gives zero at both endpoints in odd degrees at least three.

[Read off the linear term](NewtonBernoulliPrimitive.lean) of a
discrete primitive to [evaluate `β(N,k,0)`](NewtonBernoulliValues.lean)
in degrees two, four and six, even for `N = 0`.

[Translate the power sum](NewtonBernoulliPowerShift.lean) by one before extracting its
linear term. The [resulting shift of the Newton coefficients](NewtonBernoulliShift.lean)
has integral weights `C(k,i)(k+1)!/(i+1)!` for `0 ≤ i ≤ k`.

[Guarded binomial coefficients](GuardedBinomial.lean) make the disjoint
selection identity valid on a full square of indices, with both sides
zero outside the triangle.

[Rescale the Newton shift](NewtonShiftScale.lean) by `S(k) = (k+1)(k+2)!`
to obtain ordinary binomial coefficients after separating the
constant term.

[Split a degree into pairs and singletons](SplitDegrees.lean) after
reserving one place. Two smaller degrees combine in two ways
at the next degree above their sum.

[Determine the number of singletons](SplitDegreeParity.lean) after reserving
one element and forming pairs. The degree decides its parity.

[Evaluate the Newton shift at fixed degrees](NewtonShiftNumerals.lean)
in the quotient, avoiding large unary terms.

[Expand a binomially weighted moment](BinomialMoments.lean) as a sum
of ordinary power sums.

[Prove nonvanishing of a binomial coefficient](BinomialNonvanishing.lean) below
a prime, including after scaling by a power of a unit.

## Gaussian coefficients and ordered frames

For `q ≥ 2`, [`frames_qBinom`](FrameMoments/GaussianFrames.lean)
factors the ordered frame count by the number of bases of the frame
dimension. A map with that many inputs per object therefore counts
the objects by a Gaussian binomial coefficient.

The [two Pascal rules](GaussianBinomialSymmetry.lean) give a
[recurrence for a signed sum](GaussianBinomialTransferRows.lean).
Removing `t ≤ a` factors gives [`transfer_sum`](GaussianBinomialTransfer.lean),
whose value is `q^(ti + binom(i,2)) [a−t choose i]_q`. For
`q = (p^b)²`, [scale each row](GaussianBinomialScaling.lean)
to the same power of `p`. The [integral table](GaussianBinomialTable.lean)
then changes dimension `a` to `a−h` and weight parameter `N` to `N+h`.

## Behrend sets in a digit box

Group the `H^N` vectors with `N` digits below `H` by squared length.
[Bounded search](../Foundations/FiniteLargestFiber.lean) selects a
[shell](Behrend/BehrendDigitShell.lean) of size `C` with
`H^N ≤ N H² C` for positive `H` and `N`.
For `W ≤ P ≤ W^N` and `(2ℓ)^N ≤ W` with `ℓ ≥ 1`,
[choose the largest side](Behrend/BehrendShellScale.lean) with `H^N W ≤ P`.
Since `2ℓ H ≤ W` and `H+1 ≤ 3H/2` for `H ≥ 2`, the estimate
`3N·3^N ≤ 4·4^N` gives `3ℓ P ≤ W^4 C`. The case `H = 1` follows
directly from the radix bound.

Encode its points in radix `L H`. For positive weights `a,b` with
`a+b ≤ L`, [packing without carries](Behrend/WeightedDigitSphere.lean)
turns `(a+b)y ≡ ax+bz` modulo any `M ≥ (L H)^N` into a coordinatewise
weighted mean. The [equal squared lengths](Behrend/BehrendShellSparsity.lean)
then force all three points to agree.

For a unit `g`, [two relations on squared powers](Behrend/BehrendPlaceCongruence.lean)
give such a congruence modulo the order of `g`. The
[exponent list](Behrend/BehrendShellExponents.lean) yields
[distinct residues of the form `-g^e`](Behrend/BehrendShellPlaces.lean)
when that order is large enough. [Squaring signed ratios](Behrend/BehrendSignedPlaceRatio.lean)
reduces either choice of sign to a congruence between squared powers.

## Finite quotients

[Compare fibers by injections](FiniteQuotients/UniformFiberCardinality.lean).
For a labeling by `R` labels, injections between every ordered
pair of fibers imply that `R` divides the number of entries.

[Test translations of labels](FiniteQuotients/TranslationLabelTest.lean)
by summing violation bits for all triples. The test checks both
preservation and reflection of label equality.

[Refine all valid labelings](FiniteQuotients/TranslationLabelClasses.lean)
by taking their digits as keys. The number of classes is at most `N`.

[Translate representatives](FiniteQuotients/TranslationLabelInjection.lean)
to inject one fiber of classes into another when a bounded row
takes the corresponding coarse labels from `i` to `j`.

[Encode compatible labelings](FiniteQuotients/TranslationLabelCoding.lean)
with at most `N` labels among the tested keys.

[Use a row for each pair of labels](FiniteQuotients/TranslationLabelOrder.lean)
to prove divisibility of the table order by the label count.

[Derive the label count bound](FiniteQuotients/TranslationLabelSurjection.lean)
from transitivity. For a nonempty table, `dvd_order` gives a common
multiple between `1` and `N` for all compatible transitive label counts.

If a nonempty table surjects onto `R` labels compatibly with a
closed operation `g` satisfying [`g(g(i,j),i) = j`](FiniteQuotients/TranslationLabelCompletion.lean), the
label count divides the computed order.

[Recover a label by completing a row](FiniteQuotients/CompletedLabels.lean).
At any model point, [test surjectivity on named labels](FiniteQuotients/CompletedLabelModels.lean)
by bounded search.
From a row-and-column completion witness, [prove Lagrange divisibility on finite quotient label counts](FiniteQuotients/CompletionLagrangeDivisibility.lean) (`sum_comp_injection`, `sum_rowMove_eq`, `size_eq_of_completion`, `dvd_size_of_completion`).

The theorem [`complete`](SignedBoxShell.lean) places each supported word of positive radius at its rank on the shell of a signed box.

The theorem [`selected`](SignedBoxGrid.lean) locates a cell attaining the radius in one of two rectangular tables of signed digits.

The theorem [`split`](AxisIndex.lean) recovers all three array indices from the flat address and its bound, with no separate positivity assumptions.

The theorem [`column_digit`](SignedBoxColumns.lean) identifies each signed coefficient of a box slot with its digit minus the radius.

The theorem [`pack_at`](SignedBoxPacking.lean) recovers a signed entry from the radix word whenever its magnitude is within the specified bound.

The theorem [`address_unique`](SignedBoxUnique.lean) shows that the signed entries of a selected word determine its radius and its rank within the shell.

The theorem [`position_spec`](SignedBoxBoundary.lean) uses an extremal index to locate the packed word of a supported nonzero vector at its rank.

The theorem [`at_position`](SignedBoxAddresses.lean) represents every nonzero signed array whose canonical encoding passes the support test.

The theorem [`recoverColumn`](SignedBoxInputColumns.lean) recovers the signed input values of either column of a slot from the two blocks stored by the sampler.

The theorem [`canonical_address`](SignedBoxDecoded.lean) identifies every selected address for a given array with its canonical radius and rank.

## Catalog

- [`MODULES.md`](MODULES.md) — module-by-module catalog (183 entries) linking each file to its source packet and proved theorems.
- **Gaussian `Q`-binomials** ([`GaussianBinomial.lean`](GaussianBinomial.lean)) prove exact integrality and Pascal recurrence of `[m choose k]_Q = ∏_{i=1}^m (Q^i - 1) / (∏_{i=1}^k (Q^i - 1) ∏_{i=1}^{m-k} (Q^i - 1))` for `Q ≥ 2` together with exact divisibility `qFactorial Q d * qFactorial Q e * qBinom Q (d + e) d ≐ qFactorial Q (d + e)` for `Q ≥ 1`.
- **Parabolic flag stabilizers and `Q`-multinomials** ([`ParabolicFlags.lean`](ParabolicFlags.lean)) prove multi-step parabolic orbit-stabilizer factorizations `|GL_{∑ n_i}(𝔽_Q)| ≐ |Stab(ℱ)| · qMultinomial`, the cleared Green flag-character identity `flag_cuspidal_identity_degree` at the origin, and the contingency-row diagonal/off-diagonal square decomposition `(∑ A_j)² ≐ ∑ A_j² + 2 ∑_{j₁ < j₂} A_{j₁} A_{j₂}` with unique nonempty cell extraction for unsplit rows.
- **Two-flag contingency bijections and squarefree matching uniqueness** ([`TwoFlagMatching.lean`](TwoFlagMatching.lean)) prove double-sum Fubini conservation `totalByRows A r c x ≐ totalByCols A r c x`, mutually left-inverse row/column bijections `rowMatch`/`colMatch` with equal step counts `r ≐ c` and matched dimensions for unsplit contingency arrays (`unsplit_two_flag_bijection`), and uniqueness of label-compatible matchings and contingency arrays for squarefree factor lists (`squarefree_matching_unique`, `squarefree_self_matching_id`, `unsplit_contingency_unique_of_squarefree`).
- **Two-flag Bruhat/parabolic stabilizer factorization and matching specialization** ([`TwoFlagStabilizer.lean`](TwoFlagStabilizer.lean)) prove the four-way strict-upper cell-area decomposition and transpose symmetries (`vecSum_mul_decomp`, `{row,col,dom,inv}UpperArea_transpose`, `upperArea_{row,col}Sums_decomp`), exact two-flag stabilizer order and Bruhat orbit-stabilizer factorizations (`{cellProdGLOrder,twoFlagStabOrder}_transpose`, `compProdGLOrder_rows_split`, `{parabolicStab,glOrder}_twoFlag_{row,col}`, `{glOrder,twoFlagStabOrder}_pos`, `twoFlag_qMultinomial_symmetry`), and unsplit/diagonal specializations (`qMultinomial_eq_one_of_unsplit`, `compProdGLOrder_eq_of_unsplit`, `{rowUpperArea,prodRowQMultinomial}_of_unsplit`, `twoFlag_unsplit_stabilizer`, `twoFlag_diagonal_stabilizer`).
- **Signed `q`-binomial theorem, subspace Möbius inversion, `q`-Vandermonde, and primary-weight sum** ([`SubspaceMobius.lean`](SubspaceMobius.lean)) prove sign arithmetic, signed primitive-recursive product `zprod`, and `zpow` (`sign_{add,sq}`, `zprod_{zero,succ,ext}`, `zpow_{zero,succ}`); the signed `q`-Pochhammer product and Cauchy's `q`-binomial theorem (`qPochhammer_{zero,succ,diag_zero}`, `cauchy_qBinom_{theorem,one}`); subspace Möbius orthogonality, two-sided `q`-Möbius inversion, and `q`-Vandermonde (`subspace_mobius_sum`, `qBinom_subset_identity`, `subspace_mobius_orthogonality_{left,right}`, `subspace_mobius_inversion_{forward,backward}`, `qVandermonde`); and the primary-weight derivative sum and cleared primary-norm identity (`primaryWeight_{one,succ,eq_qPochhammer,subspace_sum}`, `primary_norm_cleared_identity`).
- **Finite-field matrix rank counts and strict-block cancellation** ([`FiniteFieldMatrixRank.lean`](FiniteFieldMatrixRank.lean)) prove `q`-falling factorials and `GL`-order relations (`qFalling_{zero,succ,gt_zero,mul_qFactorial,eq_glOrder_mul_qBinom,self_eq_glOrder,eq_staircase_qFactorial}`); finite-field rank-`r` matrix counts, boundary values, transpose symmetry, column/row recurrences, and total count (`rankMatrixCount_{zero_right,gt_cols,gt_rows,full_col,full_square,transpose_symm,col_recurrence,row_recurrence,total_sum}`); and the last-column primary-weight identity, column-reduction recurrence, base cancellation, strict-block cancellation, and fiber-weighted cancellation (`primaryWeight_last_column_identity`, `primaryRankAvg_{col_reduction,one_col_zero,strict_block_cancellation,weighted_fiber_cancellation}`).
- **Primary subspace-lattice contraction, split-row/column annihilation, and squarefree diagonal survival** ([`PrimaryFlagContraction.lean`](PrimaryFlagContraction.lean)) prove general `ZB.sum`/`zprod` contraction and product laws (`zsum_eq_single_of_vanish`, `zprod_{zero_of_zero_factor,mul_distrib,ofNat_eq_prod}`); subspace-lattice primary `L²`-norm contraction (`primarySubspaceWeightedBody_at`, `primarySubspaceWeightedSum_{collapse,collapse_of_rankAvg}`, `primaryL2Norm_cleared`); split-row and split-column strict-block annihilation (`split{Row,Col}_{offDiag_pos,strict_block_annihilation,kills_zprod}`, `splitRow_prefix_suffix_pos`); and squarefree diagonal survival and multi-factor cleared primary-norm product (`squarefree_self_matching_stabilizer`, `multiFactor_primary_norm_cleared`).
- **General finite poset Möbius inversion, socle vanishing, and product-poset cancellation** ([`FinitePosetMobius.lean`](FinitePosetMobius.lean)) prove lower-interval poset sums and Möbius uniqueness (`posetSumBody_at`, `posetSum_{eq_prefix,split_top}`, `posetMobius_{at_zero,unique}`); general finite poset Möbius inversion (`poset_mobius_inversion_{forward,backward}`); socle/crosscut vanishing (`posetMobius_socle_vanishing`, `posetWeightedSum_restrict_socle`); and product-poset multiplicativity, additive-weight cancellation, single-component evaluation, and subspace-socle primary evaluation (`product_doubleSum_factor`, `product_poset_{mobius_sum,additive_cancellation,single_component_eval}`, `subspace_socle_primary_eval`).
- **Two-flag modular-lattice grid splitting, product-poset linear extensions, and Bruhat cell contraction** ([`FlagGridSplitting.lean`](FlagGridSplitting.lean)) prove the modular-lattice / 2D inclusion-exclusion cell dimension table (`cellDim_{at,add_eq,rowPrefixSum,colPrefixSum,rectSum,rowSum_colSum_eq,total_eq}`); product-poset linear extensions and 4-way Bruhat block-triangularity (`lexIdx_{lt_bound,div_mod,mono_of_gridLe,lt_of_gridLt}`, `colexIdx_lt_of_gridLt`, `grid_upper_cell_cases`); and Bruhat-cell pairing contraction, squarefree orthonormality, and order invariance (`bruhat_sum_{zero_of_all_vanish,collapse_to_unique_cell}`, `bruhat_matched_product_eq_one`, `bruhat_pairing_squarefree_orthonormality`, `pairing_order_invariance_sq_norm`).
- **Flattened product-box factorization, orbit-stabilizer cleared pairing, `s!`-order averaging, and orthogonal packet Gram matrices** ([`FlagPairingAndOrderAveraging.lean`](FlagPairingAndOrderAveraging.lean)) prove flattened product-box signed sums and Levi/block-product box factorization (`flatZB_{val,sum_eq_rows,sum_zero_of_row_vanish,sum_const_left}`, `zb_sum_mul_split`, `iterated_product_box_factor`); orbit-stabilizer cleared pairing and multi-orbit Bruhat collapse (`orbit_partition_sum_eq`, `orbit_stabilizer_cleared_pairing`, `flag_pairing_{zero_of_all_orbits_vanish,unique_matched_orbit}`); `s!`-order-averaged flag functions and permutation/unit-action invariance (`orderAvg_{identity_value,bijection_invariant,cleared_gram}`, `packet_unit_action_invariant`); and orthogonal packet linear combinations and exact Gram matrices (`packet_bilinear_gram_expansion`, `disjoint_packets_orthogonal`, `orthonormal_packet_sq_norm`, `grouped_packet_identity_and_norm`).
