# `AnalyticNumberTheory/ArithmeticFunctions`

Back to [`AnalyticNumberTheory/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **376 Lean modules** across 7 subdirectories. Classical arithmetic functions in iPRA: Dirichlet convolution algebra, divisor sums, prime-power factorization and valuations, von Mangoldt's function, Möbius/Mertens/Liouville identities, Ramanujan sums and cyclic projector, and Euler's totient.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Convolution/` | 9 | Dirichlet convolution commutativity, associativity, multiplicativity, signed algebra, and summatory identities. |
| `DivisorSums/` | 16 | [Reindex positive multiples](DivisorSums/PositiveMultiplePrefix.lean). Divisor hyperbola identities, multiplicativity and prime-power formulas for τ, σ, and σ_r, and parity of τ. |
| `Factorization/` | 56 | [Finite prime-power products, binary-exponent sums, and weighted valuation sums](Factorization/WeightedValuationSums.lean). [Cancel a common factor](Factorization/ResidueCancellation.lean) modulo prime powers. [Split a factor trace](Factorization/FactorTraceSplit.lean) into processed and remaining parts. [Track shifted residues](Factorization/ShiftedResidue.lean). [Bound the sum of p-parts](Factorization/PrimePartSum.lean). [Remove LCM factors from a factorial](Factorization/FactorialLcm.lean). [Factorial prime support](Factorization/FactorialSupport.lean), [prime support of a ratio](Factorization/FactorialPrimeRange.lean), [maxima over prime powers](Factorization/PrimePowerMaximum.lean), [extract a divisor with prescribed power](Factorization/PrimePowerRoot.lean), [finite products of prime powers](Factorization/PrimePowerProduct.lean), prime-power valuations, [cancellation modulo a prime power](Factorization/PrimePowerCancellation.lean), gcd/lcm valuation laws, radical, binomial lcm, factor traces, [scaling a gcd](Factorization/ScaledGcd.lean), [counting simultaneous multiples](Factorization/ComplementaryDivisors.lean) and [shifted simultaneous multiples](Factorization/ShiftedDivisors.lean). |
| `Mangoldt/` | 11 | Von Mangoldt Λ identities, factorial/harmonic Λ sums, and Möbius–Mangoldt relations. |
| `Mobius/` | 18 | [Expand coprimality masks](Mobius/CoprimePrefix.lean) in finite signed sums. Möbius cancellation and inversion, multiplicativity, Mertens recursions/bounds, Liouville λ and the [coprimality mask](Mobius/CoprimeMask.lean) on [all residues](Mobius/ResidueMask.lean). |
| `Ramanujan/` | 235 | [Harmonic-logarithm valuation bounds, column-charge ceiling, and rational-rate absorption for Voronoi twists](Ramanujan/VoronoiHarmonicValuationBounds.lean). [Multi-prime product bounds, amplified `(N+t+3)^20` weighted valuations, and stabilization for Voronoi twists](Ramanujan/VoronoiMultiPrimeProductBounds.lean). [Binary ceilings, single-large-prime Voronoi forcing, and universal LCM/coprime-product divisibility accumulation](Ramanujan/VoronoiLargePrimeAndCoprimeBounds.lean). [Explicit `p`-adic valuation ceilings and constructive above-threshold divisibility forcing for Voronoi twists](Ramanujan/VoronoiTwistValuationBounds.lean). [Twist-agreement converse, base-level parity transfer, and odd-power constant-congruence divisibility](Ramanujan/VoronoiTwistAgreementDivisibility.lean). [Cocycle-free `term`/`charge` annihilation and prime-power divisibility directly from `twistCompatible`](Ramanujan/VoronoiTwistCompatibleImage.lean). [Cancel the Ramanujan weights in each norm fiber](Ramanujan/NormFibers.lean). [Cancel on each residue class of a proper divisor](Ramanujan/ResidueSum.lean). [Divisor coefficients](Ramanujan/Trace.lean), [column pairings](Ramanujan/DivisorGram.lean), [signed transform](Ramanujan/Transform.lean) and [the exact square sum](Ramanujan/Norm.lean). [Unit invariance](Ramanujan/Invariance.lean) and [rational samples](Ramanujan/Rational.lean) give the same budget in rational arithmetic, and [the cyclic Ramanujan projector](Ramanujan/CyclicProjector.lean) proves subgroup annihilation, Hölder's formula, scaled idempotence and unit-invariant scalar readout, and [the normalized rational projector](Ramanujan/RationalProjector.lean) lifts `E_P` and its unit-invariant readout to `rationalProduct (cyclicTensor P) P`, and [cyclic orthogonality modulo `E_{M*K}`](Ramanujan/CyclicOrthogonality.lean) proves the subgroup-average product law, period-refinement compatibility, exact cyclic hit counts, and cyclic orthogonality, and [Frobenius-orbit orthogonality modulo `E_{M*K}`](Ramanujan/FrobeniusOrbitOrthogonality.lean) reduces averaged orbit pairings to shifted cyclic sums and proves exact same-orbit/distinct-orbit projection onto `E_{M*K}` and `0`, and [Frobenius-orbit packet projection modulo `E_{M*K}`](Ramanujan/FrobeniusPacketProjection.lean) proves period-refinement unit-invariance, Frobenius/short-orbit/unit-exponent laws, general masked packet Gram projection, and primitive (unit-mask) packet norm `m * φ(p^m - 1)`, and [multi-factor Frobenius packets modulo `E_L`](Ramanujan/MultiFactorFrobeniusPackets.lean) proves Frobenius-orbit equivalence and unit-action equivariance, the primitive unit-orbit Ramanujan-sum projection `(m · signed L e) · E_{L*K}`, and exact iterated-product and weighted-sum projections (with all-match, mismatch, and unique-match specializations), and [rational-packet Gram readout and grouped budgets](Ramanujan/PacketGramReadout.lean) proves scalar cancellation and readout linearity modulo `E_L`, unit-invariant projected pairings and positivity extraction, closure under bounded sums, pointwise order-independence from matching projected pairings, unit-dilation equivariance of multi-factor Frobenius orbit products, permutation-induced unit invariance, and the master grouped-packet budget theorem. |
| `Totient/` | 31 | Euler's totient φ: Euler product, divisor sum ∑ φ(d) = n, totatives, and gcd-fiber sums. |

## A bounded product for the Voronoi estimate

[Combine the two power factors](Ramanujan/VoronoiFactors.lean)
with a positive factor `D ≤ 2^(5w³)` for `w = N+e+3`.
For `N ≥ 6` and `e ≥ 1` the product is at most `2^(w^6)`.

[Form an integral matrix](Ramanujan/NewtonUnitMatrix.lean)
from the corrected sums on pairs of units and identity entries
elsewhere. Each entry has magnitude at most `2^(4w²)`.

The [positive factor](Ramanujan/NewtonUnitFactor.lean) uses one
when the determinant vanishes. For `N ≥ 6` and `e ≥ 1`,
[the magnitude is positive](Ramanujan/NewtonDeterminantNonzero.lean) and divides the twist factor.

## Positive twist products

For `N ≥ 6` and `1 ≤ e ≤ t`, [bound each term](Ramanujan/NewtonTwistBound.lean)
`16 φ(N) twistFactor(N,e)²` using `w = N+t+3`.

[Multiply over `1 ≤ e < t`](Ramanujan/NewtonTwistProduct.lean)
and raise the product to `w^20`. Each term to that power divides it.

[Change the scale](Ramanujan/NewtonTwistScale.lean). If `N,t ≤ x^a` with `x ≥ 4`,
the powered product is at most `2^(x^b)` for `b ≥ 27(a+1)+1`.

## Computing Ramanujan sums by prime powers

The [prime-power list](Factorization/PrimePowerList.lean) records each
prime with its valuation minus one. Its [updates](Factorization/PrimePowerSteps.lean)
let us [append coprime factors](Ramanujan/ConvolutionPrefix.lean).
For fixed frequency `k`, the [Möbius convolution](Ramanujan/Convolution.lean)
with `h ↦ h [h ∣ k]` recovers the [signed sum](Ramanujan/ConvolutionRows.lean)
at the chosen modulus. For prime `p ≤ q`,
[Möbius support](Mobius/PrimePowerSupport.lean) reduces the calculation to
[two terms](Ramanujan/PrimePowerTerms.lean), giving the
[value at a prime power](Ramanujan/PrimePowerValue.lean).
These modules retain the `SpreadNeighborCyclotomic` namespace.

## Primitive powers and shifted sums

For each divisor `a` of `D`, the
[shifted contribution](Ramanujan/ShiftedDivisor.lean) selects one
residue class modulo `D/a`. With separated powers of period `D`,
[geometric cancellation](Ramanujan/DivisorCancellation.lean) removes
every term except the one at `a = 1`. For `j < D`, the
[weighted sum](Ramanujan/PrimitivePower.lean) with weights `W^i` and
shift `j − i` gives `D W^j` on the positive side and zero on the
negative side.

[Evaluate Ramanujan weights on periodic powers](Ramanujan/PeriodicPowers.lean).
Use `PowerTest.periodic` for
B^F ≡ 1 modulo M when F is
a proper positive divisor of P.

[Separate the two natural sums](Ramanujan/PowerSeparation.lean).
Above the computed threshold,
`small_value` bounds each sum and
`different` distinguishes them
by reduction modulo B.

[Test the discrepancy against the period moduli](Ramanujan/PowerDiscrepancy.lean).
Use `misses` at P and `hits`
at any proper positive divisor.
The factorization `split` gives
the corresponding geometric sum.

[Find a primitive prime divisor of B^P − 1](Ramanujan/PrimitiveDivisor.lean).
Use `excludes` to rule out shorter
periods and `primitive_prime`
when the base is a multiple of P
at least as large as the threshold.

[Compute a splitting prime above F](Ramanujan/SplittingPrime.lean).
Apply `splitting_prime` with
positive P for the prime q, the
bound F < q and the positive
quotient of q−1 by P.

[Strict moment inequalities](Ramanujan/PrimitiveMomentGaps.lean) compare the three numerators
over `60480` from `A ≥ 6`, `B ≥ A²` and `C ≥ AB`.

[Propagate the strict comparisons](Ramanujan/PrimitiveMomentComparison.lean) for `N ≥ 6` using
the first three moment identities, positivity and two ratio bounds.

[Reflecting the corrected coefficients](Ramanujan/NewtonCorrectionParity.lean)
separates twice the degree-`e+1` coefficient from twice the correction
using a signed difference and sum.

[Newton distribution after multiplication by a unit](Ramanujan/NewtonUnitDistribution.lean)
uses the affine permutation of the upper digits in the lifts `t+jM`.

[Read the trace by divisor columns](Ramanujan/TraceColumns.lean).
In a [Newton column](Ramanujan/NewtonTraceColumns.lean) with
`F = N/d ≥ 1`, the frequencies below `K` select `⌈K/F⌉` multiples of `F`.

[Sum the Newton values with rational weights](Ramanujan/NewtonWeightedKernel.lean)
supported on units modulo `N`. The resulting kernel satisfies
the distribution identity at every factorization `N = pM` with `p ≥ 2` and `M ≥ 1`.

For `N,e ≥ 1` and weights zero off the units, [vanishing of the Newton kernel on units](Ramanujan/NewtonKernelDistribution.lean)
implies vanishing at every argument, including multiples of `N`.

[Summing the Newton columns](Ramanujan/NewtonTrace.lean) relates the Ramanujan trace
to the Jordan totient and the value of the Newton coefficient at zero.

[Reflect a row](Ramanujan/NewtonUnitReflection.lean) of the corrected Newton matrix and
[separate the correction](Ramanujan/NewtonUnitSplits.lean) into the two indicator terms at
`v` and `N−v` in the inverse row.

[Read the projected constant coefficient](Ramanujan/ProjectedIntegerTrace.lean) of any integer
vector with Ramanujan trace `NH` directly as the code of `H`.

[The projected Newton vectors](Ramanujan/NewtonProjectedTrace.lean) have constant coefficients
`J₂(N)`, `−4J₄(N)` and `120J₆(N)` in degrees two, four and six.

[Apply a rational weight to the Newton identities](Ramanujan/NewtonUnitWeightedEntries.lean) for
reflected rows and the two corrections in an inverse row.

[Columns annihilated by the padded Newton matrix](Ramanujan/NewtonKernelSupport.lean) vanish
at nonunits after recoding. This gives the support condition for
the weighted kernel.

[The corrected row sum](Ramanujan/NewtonKernelRows.lean) vanishes for each unit row
of the padded Newton matrix acting on a kernel column.

For `N ≥ 2`, [combining reflected rows](Ramanujan/NewtonKernelVanishing.lean) gives zero
for the uncorrected kernel on units. For `e ≥ 1` it vanishes everywhere.

[The row at the inverse of v](Ramanujan/NewtonKernelParity.lean) gives
`w(N−v) = (−1)^(e+1) w(v)` for unit indices. The two indicators
may select the same entry when `N = 2`.

[The Newton determinant criterion](Ramanujan/NewtonKernelCriterion.lean) reduces nonvanishing
to separation of columns supported on units with the required parity.
Only kernel values at indices below `N` are needed.

[Normalize the negative Newton coefficients](Ramanujan/NewtonNormalized.lean) by
`N(m+1)(m+2)!`. Clearing this common denominator in degree `m`
restores the integer shift weights term by term.

[Compare the coefficients at zero and N](Ramanujan/NewtonNormalizedEndpoints.lean). The value
at zero exceeds the value at N by one for index zero and agrees
with it for every positive index.

[Project a constant vector](Ramanujan/ProjectorConstantVector.lean) at period `N ≥ 2`.
Every coordinate is zero, even for an unreduced constant.

[Shift the starting point by one](Ramanujan/NewtonNormalizedShift.lean) using the binomial
transform and a constant independent of the starting point.

[Rotate a vector before or after projection](Ramanujan/ProjectorCyclicAction.lean).
The results agree, and projecting the basis vector at zero
gives the projector itself.

[Discard a constant offset](Ramanujan/ProjectorTranslation.lean) from every input coordinate
without changing the packed projection at period `N ≥ 2`.

[Rotate the binomial transform by one residue](Ramanujan/NewtonNormalizedRotation.lean).
The wrap from the last residue to zero contributes a basis
vector only at index zero.

[The projected Newton sequence](Ramanujan/NewtonProjectedRecurrence.lean) satisfies
`Pₘ(F,F) = Fₘ₊₁ + Fₘ` coordinate by coordinate for `N ≥ 2`.
Projection eliminates the bias and supplies the initial correction.

[Clear the signed scale on the projected Newton vector](Ramanujan/NewtonProjectedConstants.lean)
to read its trace at coordinate zero. The cases `m = 1, 3, 5` give
multiples of the Jordan totients of orders `2, 4, 6`.

[Read the projected sequence in the cyclic ring](Ramanujan/NewtonRingSequence.lean).
At variable modulus `N ≥ 2`, the initial equation and every
fixed degree of the quadratic recurrence hold in that ring.

[Recover the packed identities at degrees one, three and five](Ramanujan/NewtonRingMoments.lean)
for the projected sequence at any modulus `N ≥ 2`.

[Permute the coefficients of the Ramanujan projector](Ramanujan/RamanujanDilation.lean)
by any unit. The packed code is unchanged, and its ring element
is idempotent.

[Express the initial moment as an adjoint product](Ramanujan/NewtonProjectedAdjoint.lean).
At `N ≥ 2`, set `R = q₀`. Then `R + R* = E`, `D = RR*` and
`(R − R*)² = E − 4D`.

[Apply the bounded unit matrix tests to normalized Newton rows](Ramanujan/NewtonNormalizedTests.lean)
by clearing their positive common denominator for `N ≥ 1`.

[Pair a projected probe with translated Newton tests](Ramanujan/NewtonCorrelation.lean).
At `N ≥ 2` every unit translation gives a zero sum, with the
pairings at in-range units read from coefficient zero.

[Choose a maximizing unit](Ramanujan/NewtonKernelMaximum.lean) for a nontrivial Newton
test and read its translated weights at one and minus one.

[Multiply two signed Newton monomials](Ramanujan/NewtonLeafProducts.lean) at `N ≥ 2`.
After multiplication by four the result is a sum of two monomials
whose common degree is one more than the sum of the input degrees.

[Bound the codes of Newton factors](Ramanujan/NewtonFactorCap.lean) uniformly through
a chosen degree. The same bound also covers the full square of
indices for the signed monomials.

[Test the quadratic recurrence with one cyclic vector](Ramanujan/NewtonScalarTransform.lean)
at an internal degree by taking the constant coefficient of
the resulting product.

[Pass strict positivity to the next projected row](Ramanujan/NewtonPositiveStep.lean)
at `N ≥ 2` and `m ≥ 1`. The hypotheses test the preceding row
with the skew factor and the interior products at every split
of the degree.

[Test the signed monomials](Ramanujan/NewtonPositiveLeaves.lean) using two indices
bounded by the degree. The shift and product identities transfer
positivity to smaller degrees with one extra factor in the probe.

[Track two independent cutoffs](Ramanujan/NewtonLeafBounds.lean) for the degree
and the probe code. Moving a monomial into the probe allows
a test of the complementary row.

[Control every interior split of the degree](Ramanujan/NewtonPositiveInterior.lean) by
applying the smaller-degree implication twice. Each application
uses only one extra product.

[Advance the bounded tests by one degree](Ramanujan/NewtonLeafExtension.lean) while
decreasing the number of allowed extra products by one.

[Reduce positivity of a projected row to the signed monomials](Ramanujan/NewtonLeafInduction.lean)
at any positive internal degree and modulus `N ≥ 2`. The
conclusion uses the original probe.

[Compare the consecutive ratios of the projected moments](Ramanujan/NewtonMomentSequence.lean)
to the first two ratios, assuming both initial terms are positive.
Here each mass is the constant coefficient before multiplying by N.

[Remove the sign from the Newton monomials](Ramanujan/NewtonSignedLeaves.lean) with one
factor per degree. Even degrees retain one extra skew factor.

[Express the projected rows in degrees 1, 3 and 5](Ramanujan/NewtonProfileRows.lean)
using `Hⱼ₊₁ = 4H₀Hⱼ−Hⱼ`. Doubling the last two rows keeps
all coefficients integral.

[Reduce positivity on a projected row](Ramanujan/NewtonProfileTests.lean) to testing
the adjoint products through half the preceding degree, using
one extra skew factor in the even case.

[Read a translated correlation as the weighted pairing](Ramanujan/NewtonProbeZero.lean)
when the projector fixes the test factor. The Newton unit tests
force it to vanish at unit translates.

[Clear the signed scale of a projected constant](Ramanujan/NewtonConstantClearing.lean) directly
or after multiplication by an integer. This handles the doubled
rows without dividing their numerators.

[Read the three initial moment identities](Ramanujan/NewtonMassInitial.lean) from
the first three odd projected rows. Denominator `NE` for the
constant coefficient gives denominator `E` for its trace.

[Use the supplied scale in both moment comparisons](Ramanujan/PrimitiveMomentScale.lean).
The initial identities allow extra factors in the common denominator.

[Propagate the strict moment comparisons](Ramanujan/NewtonMassComparison.lean) to
any internal index using log-convexity and the initial values.

[Obtain both strict rational bounds](Ramanujan/NewtonMassGaps.lean) on the projected
moments for `N ≥ 6` and arbitrary index. The proof constructs its
own common denominator.

[Compute the sum of unit dilations of a projected vector](Ramanujan/ProjectedUnitOrbit.lean)
from its constant coefficient and the Ramanujan projector.

[Choose two projected weights](Ramanujan/NewtonProfileWeights.lean) so four times
each product is an integral combination of consecutive profiles.

[Compare the two sums over units to the tests at the identity](Ramanujan/NewtonOrbitTotals.lean)
using the strict moment inequalities for `N ≥ 6`.

[Compare the terms at 1 and −1](Ramanujan/NewtonWeightHits.lean) after translating
the Newton test by a unit. In even degree the signs cancel in the product.

[Bound the two Newton pairings pointwise](Ramanujan/NewtonProfileMajorants.lean) at
unit dilations. The odd pairing is nonnegative and the even one
is bounded in both directions by a sum of two shifted terms.

[Derive a contradiction from positive profile tests](Ramanujan/NewtonProbeContradiction.lean)
for a unit translate and a projected probe factor, assuming the Newton
unit tests. The signed pairing is then both zero and positive.

[Evaluate the two profile pairings and the even majorant](Ramanujan/NewtonProfileEndpoints.lean)
at the identity and its reflection.

[Apply the two-point lower bound on units](Ramanujan/NewtonUnitBounds.lean) when the
translated weight has square at most the square at the chosen index.

[Handle the nonunit indices](Ramanujan/NewtonOutsideUnits.lean) in both parities.
The mask kills the orbit term and the support condition kills
the weighted pairing.

[Use a single maximizing unit for the full residue interval](Ramanujan/NewtonPointwise.lean)
in both pointwise inequalities for `N ≥ 6`.

[Test all profiles at a maximizing unit](Ramanujan/NewtonPositiveProbes.lean) with
positive squared weight. Both parities use the residues 1 and −1.

[Prove separation](Ramanujan/NewtonSeparation.lean) for every modulus `N ≥ 6`
and internal degree `e ≥ 1`. A nonzero column would have a
positive pairing that the Newton tests force to vanish.

For `N ≥ 6` and `e ≥ 1` the [Newton determinant is nonzero](Ramanujan/NewtonDeterminantNonzero.lean).
Its actual magnitude divides the twist factor at that degree.

[Choose one multiplier](Ramanujan/VoronoiMultiplier.lean) for all powers of a prime.
Its two power differences have product dividing the twist factor.

[Expand each power](Ramanujan/VoronoiRow.lean) using its carry and
a remainder divisible by `(Nm)²`.

[Sum the expansion](Ramanujan/VoronoiSums.lean) to any length, keeping separate
sums for the residue powers and both correction terms.

[Obtain the Voronoi congruence](Ramanujan/VoronoiResidue.lean) in a single class
`a < N` for positive `m,c` with `c ≡ 1 mod N` and `gcd(c,m) = 1`.
The proof supplies the integer quotient of the difference by `m`.

[Bound all positive twist degrees below t](Ramanujan/NewtonTwistValuation.lean) using
the single exponent `vₚ(charge N t)`.

[Act by row 1 of the integral adjugate](Ramanujan/NewtonAdjugateAction.lean) on the
translated values `f(sv mod N)`, ignoring nonunits `s`.

[Transport a linear identity through the row](Ramanujan/NewtonActionLinear.lean)
with an independent translation for each summand.

[Compare the two proposed evaluation counts](Ramanujan/NewtonDetectionBound.lean)
with the common valuation allowance. The estimates are numerical.

[Remove the correction by reflection](Ramanujan/NewtonAdjugateParity.lean) while retaining
the factor two in the integral identity.

[Act on all three terms of the Voronoi congruence](Ramanujan/VoronoiAdjugate.lean)
using a fixed row as the modulus `m` varies.

[Use one integral row for every power of a prime](Ramanujan/VoronoiCoefficients.lean)
when `N ≥ 6` and `e ≥ 1`. The same multiplier works even at level zero.

[Choose a primitive residue](Ramanujan/VoronoiPrimitiveMultiplier.lean) for `p > N+e+3`
prime and `N,e ≥ 1`. Both power differences are units modulo `p`.

[Remove multiples of p](Ramanujan/VoronoiFilter.lean) from a Voronoi sum.
Unit residue classes are unchanged when `p ≥ 2` divides `N`.

[Split a sum at level pm](Ramanujan/VoronoiLevelSplit.lean) for `gcd(N,p) = 1`.
The removed terms at residue `pb mod N` give `p^e` times the
unfiltered sum at residue `b` and level `m`.

[Preserve nondivisibility at the first power missing from X](Factorization/ValuationUnitPerturbation.lean)
by multiplying by `D(1−pz)` with `gcd(D,p) = 1`.

[Reflect the signed indicators at ±1](Ramanujan/NewtonParityDelta.lean) with sign `−(−1)^e`.

[Apply the same row at consecutive levels](Ramanujan/VoronoiUnitTranslate.lean)
using shifts `pv mod N` and `v`.

[Remove multiples of p from the coefficient identity](Ramanujan/VoronoiEulerFactor.lean)
by subtracting the lower level with weight `p^e`.

[Pair opposite residues in a translated sum](Ramanujan/VoronoiPairedRows.lean)
and reflect the adjusted signed indicator.

[Compare the floors at t and Nm−t](Ramanujan/VoronoiOppositeLift.lean).
When `p ∣ m` the two lifts pass the same filter.

[Combine the identities at opposite units](Ramanujan/VoronoiPairedCoefficients.lean)
to double the main term at level `pm`.

[Prove nonvanishing of the translated pair](Ramanujan/VoronoiUnitObstruction.lean)
at the first power of a large prime that fails to divide the twist factor.

[Sum the signed floor differences](Ramanujan/VoronoiFloorDifference.lean) and compute
their discrepancy from the paired sum as a multiple of `m`.

[Treat p dividing N](Ramanujan/VoronoiRamified.lean) with the original signed
indicator at the given level.

[Translate the floor difference](Ramanujan/VoronoiFloorAction.lean) with an explicit
multiple of `m` accounting for the remainder.

[Detect a nonzero translated floor difference](Ramanujan/VoronoiFloorNonvanishing.lean)
at a power of each prime `p > N+e+3` for `N ≥ 6` and `e ≥ 1`.

[Extract an individual unit residue](Ramanujan/VoronoiUnitWitness.lean) with floor
difference nonzero at the same precision.

[Read both floor difference identities](Ramanujan/VoronoiFloorCoefficients.lean) with a
common scale and an explicit error divisible by twice the level.

[Evaluate a signed sum against the parity indicators](Ramanujan/NewtonParitySum.lean),
even when the two indices coincide.

[Evaluate the translated parity test](Ramanujan/NewtonShiftedPairing.lean) using the entries
at ±1 of the original and translated arrays.

[Find a nonzero moment at a unit translate](Ramanujan/NewtonMaskedMoments.lean) from a
nonzero pairing with the masked adjugate action.

[Separate the scalar cofactor](Ramanujan/VoronoiFloorPairing.lean) from the masked
adjugate action before testing the floor identity.

[Pair the two levels](Ramanujan/VoronoiCoprimeMoments.lean) with a supported test.
Only the lower parity test retains the translation by `p`.

[Pair at a level divisible by a divisor of N](Ramanujan/VoronoiRamifiedMoments.lean)
using only the original test at ±1.

[Allow an arbitrary signed leading coefficient](Factorization/ValuationLeadingCoefficient.lean)
coprime to the valuation base.

[Produce a nonzero translated moment](Ramanujan/VoronoiMomentObstruction.lean) from
a parity test coprime to a large prime.

[Normalize the two values at ±1](Ramanujan/VoronoiNormalizedMoments.lean) to ensure a
nonzero moment for some unit translate. Multiplicativity is optional.

[Detect the original floor moment](Ramanujan/VoronoiMultiplicativeMoment.lean) with a normalized
multiplicative signed test supported on units.

[Evaluate both parity indicators after translation](Ramanujan/NewtonTranslatedTest.lean)
and track multiplication of the index by `p`.

[Derive a recurrence from vanishing of all unit moments](Ramanujan/VoronoiMomentRecurrence.lean)
in the coprime case, and divisibility of the scaled parity test
in the ramified case.

[Remove the lower level](Ramanujan/VoronoiMomentDescent.lean) by descent to the exponent
of a prime power in the coprime case.

[Combine both cases](Ramanujan/VoronoiMomentPrimePowers.lean) for all primes, including `2` and the
prime divisors of the modulus.

[Use the common factor `8X²`](Ramanujan/VoronoiMomentAnnihilator.lean) for scaled tests with
the required parity and vanishing unit moments.

[Write the floor dot product as one sum](Ramanujan/VoronoiFloorSum.lean) over the
representatives retained by the divisibility test.

[Translate the floor difference](Ramanujan/VoronoiOrderSum.lean) while keeping the
test, filter and power at the original argument.

[Transfer divisibility from one translated sum to the floor moment](Ramanujan/VoronoiOrderMoment.lean)
at its residue modulo `N`.

[Test only translations below `2N`](Ramanujan/VoronoiOrderVanish.lean) to deduce vanishing
of all unit moments at a prime power.

[Pass from the common annihilator to the Newton term](Ramanujan/VoronoiCommutator.lean)
using two signed congruences modulo the same level.

[Find a nonzero translated sum](Ramanujan/VoronoiOrderDetection.lean) at a shift below `N`
for a normalized test at the large-prime cutoff.

[Use congruences at the two endpoints](Ramanujan/VoronoiScaleCongruence.lean) with vanishing
unit moments to retain the full prime power in the divisibility bound.

[Sum the translated floor difference over the units](Ramanujan/VoronoiUnitSum.lean)
using coefficients indexed modulo the full level.

[Compare translated summands modulo the prime power](Ramanujan/VoronoiUnitTransfer.lean)
using the twisted coefficients only on units.

[Deduce all bounded translated tests](Ramanujan/VoronoiUnitOrders.lean) from divisibility
of the corresponding unit sums for a common coefficient array.

[Derive the common annihilator from unit sums](Ramanujan/VoronoiUnitAnnihilator.lean) and two
endpoint congruences for the base array.

[Detect a nonzero sum on the full unit group](Ramanujan/VoronoiUnitDetection.lean) at a shift
below `N` from normalized endpoint values and the twist on units.

[Read the two endpoint congruences](Ramanujan/VoronoiTwistEndpoints.lean) from the twist
on the full unit group.

[Derive the annihilator using only the full array](Ramanujan/VoronoiCompatibleSums.lean)
from compatibility, endpoint congruences and vanishing unit sums.

[Check normalization and parity modulo the prime](Ramanujan/VoronoiModularTest.lean) to make
the endpoint test a unit at a large prime.

[Find a nonzero translated unit sum](Ramanujan/VoronoiCompatibleDetection.lean) using compatibility
at the full cutoff and the two endpoint tests modulo `p`.

[Compute consecutive floor differences](Ramanujan/VoronoiFloorStep.lean) using the
carry tests at opposite residues.

[Advance the translated unit sum by one multiplier step](Ramanujan/VoronoiOrderIncrements.lean)
using the signed carry sum over units.

[Omit steps with an endpoint divisible by the modulus](Ramanujan/VoronoiExceptionalOrders.lean)
because their increments are zero.

[Telescope the increments](Ramanujan/VoronoiOrderTelescope.lean) to prove divisibility of
the translated unit sum at any multiplier.

[Express the increment as two opposite Jacobi order sums](Ramanujan/VoronoiJacobiOrderRows.lean)
after reducing the unit shift.

[Reduce the bounded tests to individual Jacobi order sums](Ramanujan/VoronoiJacobiOrders.lean)
at reduced units and steps with neither endpoint divisible by the modulus.

[Replace a no-carry row by prime-field vanishing indicators](Ramanujan/VoronoiPrimeRows.lean)
inside a signed sum over units.

[Read the valuation from a single divisibility test](Factorization/SingleFactorValuation.lean)
once divisibility by the square has been ruled out.

[Read the valuation of a lifted Jacobi sum from the prime row](Ramanujan/VoronoiPrimeValuation.lean)
at every unit translate and precision at least two.

[Transfer weighted Jacobi tests at a single split prime](Ramanujan/VoronoiPrimeTest.lean)
to an annihilation bound under the twist, scale and sign hypotheses.

[Show that every image scale divides the uniform annihilator](Ramanujan/VoronoiAnnihilatorScale.lean)
using the chosen multiplier.

[Bound the twist term from a zero image or one generator](Ramanujan/VoronoiCyclicImage.lean).
In the generator case the split prime and weighted Jacobi tests remain inputs.

[Identify the support of a Jacobi row](Ramanujan/VoronoiPrimeMask.lean) by combining the
unit test with vanishing of the translated residue.

[Certify divisibility of one Jacobi row sum](Ramanujan/VoronoiPrimeProducts.lean)
by folding the labels of its selected representatives.

[Derive all translated Jacobi tests](Ramanujan/VoronoiPrincipalTests.lean) using a common label
map and separate product certificates for the admissible rows.

[Form every Jacobi product from fixed arrays](Ramanujan/VoronoiSelectedFactors.lean) by
changing the support mask and retaining the label of zero off the support.

[Verify the representative and label arrays on units](Ramanujan/VoronoiFixedEntries.lean)
once for all Jacobi supports.

[Separate the principal product identities](Ramanujan/VoronoiPrincipalProducts.lean) from the
comparison with signed coefficients and their representatives.

[Derive the translated Jacobi tests from matching tables](Ramanujan/VoronoiMatchingTables.lean)
with a common pair of auxiliary residues and principal product identities.

[Certify principal Jacobi products by prefix labels](Ramanujan/VoronoiPrefixLabels.lean)
with separate checks for selected and omitted factors.

[Form all prefixes of the Jacobi selector product](Ramanujan/VoronoiSelectorProducts.lean)
in the regular algebra with integer entries.

[Read the action of every prefix on a residue eigenrow](Ramanujan/VoronoiSelectorAction.lean)
from its index and the mask at that index.

[Separate a prefix from the next selector](Ramanujan/VoronoiPrefixProjection.lean) by proving
that the product of their complements vanishes modulo `q`.

[Test the full product one row at a time](Ramanujan/VoronoiJacobiProjector.lean) and compute
the action of its complement on a matrix passing the test.

[Relate the selected product to the Jacobi factors](Ramanujan/VoronoiJacobiFactorization.lean)
by matching the two vanishing products modulo `q` to `JC = qI`.

[Extract the exact prime part of a product](Factorization/PrimePartProduct.lean) even when
one factor is given as a divisor of the full prime power.

[Evaluate one place or one prefix](Ramanujan/VoronoiReaderTerms.lean) by varying its index
with the other inputs fixed.

[Use one system of split rows](Ramanujan/VoronoiProjectorsAt.lean) for all place selectors,
prefixes and their separation tests.

[Evaluate the last prefix at the stored unit label](Ramanujan/VoronoiReaderEndpoint.lean)
using the Jacobi matrix and its companion.

[Update a prefix label](Ramanujan/VoronoiReaderStep.lean) using the selected place or
the identity projector.

[Verify principal products for all admissible steps](Ramanujan/VoronoiReaderProducts.lean)
using a common place reader and the value at zero.

[Derive the principal products from normalized split rows](Ramanujan/VoronoiNormalizedProducts.lean)
with the same column for all unit rows.

[Add parameters for the coefficient program](Ramanujan/VoronoiProductParameter.lean) while
preserving the principal products of the place reader.

[Identify the label of each signed coefficient](Ramanujan/VoronoiGraphLabels.lean) from
one graph bound at each unit place.

[Derive the Jacobi divisibility tests](Ramanujan/VoronoiGraphTests.lean) with one additional
graph bound witnessing a label distinct from the value at zero.

[Combine normalized split rows with the graph tests](Ramanujan/VoronoiSplitTests.lean)
to prove divisibility for every admissible step below a cutoff.

[Supply the split rows for the Voronoi graph tests](Ramanujan/VoronoiGenerator.lean)
from a generator at a model point satisfying its context.

[Compute the degree of a prime-power factor](Totient/CyclotomicDegrees.lean) and combine
degrees by multiplicativity of the totient.

[Adjoin a smaller prime power coprimely](Factorization/DescendingPrimeFactors.lean) and retain
the exclusion of all smaller prime divisors.

[Insert an odd prime power into descending order](Factorization/DescendingPrimeChain.lean) at
a model point and merge repeated primes.

[Extend a conductor by any prime power](Factorization/PrimePowerConductor.lean) while keeping
the binary factor separate and proving the lower bound `2 ≤ M`.

[Use one field, generator and cutoff](Ramanujan/VoronoiSplitFamily.lean) for all primes
`q > C` satisfying `q−1 = hM` with `h ≥ 1`.

[Test the signed coefficients by finite covers](Ramanujan/VoronoiGraphCover.lean) of a common
graph. The covering table may vary with the unit.

## Ramanujan columns modulo a prime power

For a separated root of period `D`, the
[residue column calculation](Ramanujan/ResidueEigenvalue.lean) gives
`D W^j` at column `j`. If a combination of the first `k` columns
reproduces that column modulo `p^h` with `p ∤ D` and `h ≥ 1`,
[PowerRelation](Ramanujan/PowerRelation.lean) recovers `W^j` as the
same combination of the first `k` powers.

[Read the Ramanujan relation at a scalar root](Ramanujan/PrimitivePowerReading.lean).
For W of period D modulo p with
p ∤ D, `primitive_power_relation`
recovers the power W^j from
the first k powers modulo p.

[Reduce a Gaussian matrix identity](Ramanujan/GaussianReconstruction.lean)
row by row. Read the signed Ramanujan entries modulo a positive integer,
supply integrality of the coefficient column and identify the target
entry of the product. The resulting congruences are the input to
[PowerRelation](Ramanujan/PowerRelation.lean).

## Sampled Ramanujan traces

At positive conductor P, the [primitive labels](Ramanujan/CompactTrace.lean)
give the same sum as the coprimality mask. The [Möbius expansion](Ramanujan/Mobius.lean)
groups the samples by [divisor columns](Ramanujan/Column.lean).
Each [cycle](Ramanujan/Cycle.lean) contributes its length when that length
divides the frequency and zero otherwise, up to the stated sampling error.
A [common precision](Ramanujan/Schedule.lean) bounds the distance to the
[signed arithmetic trace](Ramanujan/ObservedTrace.lean) by 1 / `unit t`.
[Multiplication by a unit](Ramanujan/Unit.lean) preserves both arithmetic
sums. At frequency zero their [difference is φ(P)](Ramanujan/Degree.lean).

[Compare complementary power samples](Ramanujan/ConjugateSample.lean)
with `power_sample_conjugate` at
the phase precision floor. The bound
`conjugateBudget` / `unit t` includes
all multiples of P as frequencies.

[Compare compact terms at opposite positions](Ramanujan/ConjugateLabel.lean)
using `conjugate_label`. For i < φ(P),
the sample at φ(P) − 1 − i is within
`conjugateBudget` / `unit t` of the
conjugate at i.

[Compare the sums of complementary blocks](Ramanujan/ConjugateBlock.lean)
with `conjugate_block` when φ(P) = 2q.
The error bound is q · `conjugateBudget`
divided by `unit t`, uniformly in k.

[Use twice the real part of the first block sum](Ramanujan/HalfTrace.lean)
with `half_trace`. The distance to
the full compact trace has the same
bound as the conjugate block error.

[Estimate the arithmetic trace from half the samples](Ramanujan/RealTrace.lean)
using `real_trace`. Theorem `half_degree`
gives the required split for P ≥ 3.
The error numerator is `halfDegree P`
times `conjugateBudget` plus one.

[Choose a common precision for every frequency](Ramanujan/RealPrecision.lean)
with `realPrecision P Q`. For P ≥ 3
and positive Q, `real_trace_at` bounds
the error by 1/Q at any precision
at least this large.

[Approximate the signed arithmetic trace in rational arithmetic](Ramanujan/RationalTrace.lean)
with `rational_trace`. Twice `realSum`
uses half the reduced residue labels
and has error at most 1/Q for P ≥ 3
at the required precision.

[Bound the trace error after scaling by Q](Ramanujan/ScaledTrace.lean)
with `scaled_trace`. At the same
precision as `rational_trace` this
gives a bound of one for every k.

[Use a normalized trace coordinate](Ramanujan/TraceCoordinate.lean)
with denominator 2c. For c ≥ 1,
`clear_coordinate` recovers the
integer code of the signed trace.

[Control a normalized trace coordinate from the sampled sum](Ramanujan/TraceCoordinateBound.lean)
with `coordinate_bound`. At the
chosen precision, an error B for
Q · `realSum` against c Y gives
1 + 2 B for Q · `coordinate` against Y.

[Construct the first h normalized trace coordinates](Ramanujan/TraceRow.lean)
with `traceRow`. Use `traceRow_at`
to read an entry and `traceRow_clear`
to clear its denominator.

[Certify a nonzero trace row on the unit](Ramanujan/TraceLive.lean)
using `traceRow_live`. At a model
point use `traceRow_live_at` for the
row of length φ(P).

[Bound the full trace row error](Ramanujan/TraceRowBound.lean)
with `traceRow_bound`. At the
required precision, compare the
scaled real sum with each entry of
c Y and use the common bound B.

[Recover the trace row from individual observations](Ramanujan/TraceObservation.lean)
using `Ramanujan.observation_bound`.
Compare Q times the first coordinate
of each primitive sample with c times
the matching real row reading.

## Reading companion products

The [coefficient trace](Ramanujan/CoefficientTrace.lean) and the
[coordinate numerator](Ramanujan/CoordinateNumerator.lean) agree after
[padding by the conjugate shift](Ramanujan/ShiftedTrace.lean).
Apply this to [powers of the companion](Ramanujan/PowerTrace.lean) and
[read a matrix product](Ramanujan/ReductionReadout.lean) from one
arithmetic row or column. The modules retain the original declaration
namespaces.

[ReductionTrace](Ramanujan/ReductionTrace.lean) gives the exact
shifted trace at every positive conductor. Use `exact_at` with
`reconstruct_signed` to recover the target entry from the first
`φ(D)` columns. Then [ReductionPower](Ramanujan/ReductionPower.lean)
gives `reduction_reproduces` at any positive modulus and
`reduced_power` at a separated root modulo a prime power
coprime to `D`.

## Totient bounds

[PhiRange](Totient/PhiRange.lean) proves `2φ(D) ≤ D` for even `D ≥ 2`
by counting multiples of two, with a separate argument at `D = 2`.
The inequality `D ≤ 2φ(D)²` implies `φ(D) ≥ 2` for every `D ≥ 3`.

[Bound the modulus from its totient](Totient/PhiPowerCeiling.lean).
If `x ≥ 2` and `φ(N) ≤ x^a`, then `N ≤ x^(2a+1)`.

## Jordan totients

[Count primitive tuples](Totient/JordanTotient.lean) by taking successive gcds with N.
For `N ≥ 1` this gives `N ≤ J₂`, `J₂² ≤ J₄` and `J₂ J₄ ≤ J₆`.

[Count the multiples of each divisor](Totient/JordanDivisorSum.lean)
in `[0,N)`, including zero. [Möbius inversion](Totient/JordanMobius.lean)
expresses `J_k(N)` as the signed divisor sum of their kth powers.

[Replace each count by `N/d`](Totient/JordanQuotient.lean) for positive divisors of `N`.
The resulting Jordan sum uses the same divisor order as the Ramanujan sum.

## Exponential width

[ExponentialWidth](Factorization/ExponentialWidth.lean) uses the scale
equations for `p ≥ 1` to show `I ≥ p − 1`. With `I ≤ D` it also gives
`C ≤ p + 1` and `D < p²`.

## Exponential scale denominators

[ExponentialScaleUnits](Factorization/ExponentialScaleUnits.lean) shows
that `p²−1` is prime to `p` for any prime `p` and `2(p−1)` is prime to
`p` when `p` is odd.

[Compute the valuation of two powers](Factorization/ValuationPowerProduct.lean).
For positive bases the valuation of `A^u H^v` is
`uνₚ(A) + vνₚ(H)`. Binary bounds on the bases give a
size bound with the same multiplicities.

## Sums over prime powers

Fix a base `p ≥ 2`. The [valuation](Mangoldt/PrimePowerAddress.lean)
determines the only possible exponent of a positive power `j = p^e`.
For `j < N`, [counting these exponents](Mangoldt/PrimePowerCount.lean)
gives the indicator `ppI p j`. The [sum over powers](Mangoldt/PrimePowerFold.lean)
therefore uses `0 < e < binaryLength N` and retains the test `p^e < N`.

For a weight `w` on primes and a weight `f` on natural numbers,
[the weighted Mangoldt sum](Mangoldt/MangoldtFold.lean) of `f(j) Λ_w(j)`
over `j < N` equals the sum of `f(p^e) w(p)` over primes `p` and positive
exponents `e` with `p^e < N`. The proof uses
[finite Fubini with row weights](../../Core/WeightedFubini.lean).

[Detect positive prime powers without fixing the base](Mangoldt/PrimePowerIndicator.lean).
Use `indicator_support` to recover the prime
base and positive exponent and `indicator_at_power`
for the converse. Apply `base_of_dvd_power` to
read the base from divisibility by a prime power.

## Comparing exponential scales

The scale equations `D = (p−1) C` and `p+1+I = D+C` imply
`p(C−1) = I+1`. If also `I ≤ D`, then
[`rate_bounds`](Factorization/ExponentialScaleBounds.lean) gives
`2(I+1) ≤ 3D`.

## Catalog

- [`../MODULES.md`](../MODULES.md) — module-by-module descriptions for all non-GRH directories under `AnalyticNumberTheory/`.

## Successor and doubling layer bounds for `lcmu` and `lcmLayers`

[Bound successor growth of `lcmu` and doubling of `D` in `lcmLayers`](Factorization/LcmSuccAndDoubleLayerBounds.lean), proving `lcmu (N+1) ∣ lcmu N · (N+1)`, quotient doubling brackets `2·⌊D/b⌋ ≤ ⌊2D/b⌋ ≤ 2·⌊D/b⌋ + 1`, layer-by-layer `lcmu` doubling via `BinomialLcm.Pw`, and the full layer-product sandwich `lcmLayers D m · pwLayers D m ≤ lcmLayers (2D) m ≤ lcmLayers D m · pwLayers D m · (2D+1)^m`.
