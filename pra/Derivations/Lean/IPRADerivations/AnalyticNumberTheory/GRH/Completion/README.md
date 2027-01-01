# `GRH/Completion`

Back to [`GRH/README.md`](../README.md).

This directory contains **9,294 Lean modules** on 31 December 2026. The first 313 were written against the 37 work packages of the unified report [`grh_ipra_proof`](../../../../../../docs/reports/grh_ipra_proof/README.md). Live additions are tracked in [`GRH-CLAIMS.md`](../../../../../GRH-CLAIMS.md).

## A lift criterion for ordinary RH at the cutoff

[`rh_of_lift_norms_at_cutoff`](OrdinaryQueryLiftNorms.lean) would give
the closed ordinary RH judgment in iPRA from `liftNorms cutoff`.
The query supplies the [twist residue](OrdinaryQueryTwistResidue.lean)
and the discriminant bounds. The remaining task is to construct
`liftData` at every dominating generated point, using one chart and
norm for the rank, copy, height and prime tests. See the
[full list of obligations](../../../../../GRH-CLAIMS.md#a-lift-criterion-for-ordinary-rh-at-the-cutoff).

For a Gaussian witness at the ordinary request, the supply guard gives
[rank, copy and auxiliary bounds](OrdinaryQueryLiftRanks.lean) and
full column rank of the selected coset basis. The
[orbit construction](OrdinaryQueryOrbitLift.lean) fixes the chart
index. At each dominating generated point supply the witness and
`J` with positive field degree, nonvanishing, the chart height test
and the active and inactive prime tests for the same powered norm.

[Fix the translated columns before the trace data](OrdinaryQueryFramedLift.lean).
With scale `m + 1`, degree `e + 1` and power `P + 1` the grid supplies
the selection and the index. For each dominating generated point,
choose trace data and parameters giving nonvanishing and the height
test for the powered norm, active pairings and inactive prime bounds.

[Check the fixed Gram rank and sample bounds](TerminalLatticeSampleColumn.lean)
at any sufficiently fine observation precision.
[Derive the ordinary height test](OrdinaryQueryColumnHeight.lean)
using one column estimate and the signed heights at the principal
price of the same powered norm. Its active and inactive prime
tests remain separate.

[Pair the trace tables at one certified conjugate](SpreadIndexPairedCorrections.lean)
and retain both scalar corrections. To [prove full rank and
nonvanishing](OrdinaryQueryFramedFull.lean), supply field data,
live correction entries and coefficient rank. A
[rational recovery matrix](../../../Analysis/Polynomials/Products/RationalPolynomialSystemRecovery.lean)
for the completed basis suffices for coefficient rank.

[Set both global corrections to one](SpreadIndexPairedColumn.lean)
before adjoining the selected basis. For any orbit, the certified
conjugate, field and rank inputs, positive denominator and two
polynomial estimates at the [computed rate](SpreadIndexComputedSides.lean)
give the paired column sample on a sufficiently fine grid. The local correction
rows can still vary with the prime.

[Use the ordinary unit frame](OrdinaryQueryUnitColumn.lean)
to fix the Gram determinant and compute the largest column charge
before observing the polynomials. Both global corrections are one.
Local gamma and volume fees may vary by prime. Supply their signed
height bounds at zero real charge together with the conjugation,
field, coefficient rank, precision and polynomial tests.

[Cancel the two local norm ratios](TerminalDeterminantInactiveTwist.lean)
in the signed row. With nonzero original norm, positive degree
and live ratios, bound the unpowered twisted norm at inactive
primes that divide the powered norm denominator or have a negative
adjusted charge. Keep both the index and the level allowance.

[Use the selected field prime](OrdinaryQueryIndexFunding.lean)
to cover the powered index request at each prime. The supply
guard for a request of length at least 100 suffices at scale
`m + 1` for any width, power and number of translates.

[Test the twisted norm before raising it to a power](TerminalDeterminantTwistGains.lean).
Given valid source data, positive degree and lift count, a nonzero
global norm, live ratios and a funded index, use the stack threshold
at active primes. At the required inactive primes use zero or the
negative level threshold. These bounds give the local stacks for the
same powered norm and signed row.

[Use a full lattice for the mixed determinant](SpreadIndexTwistLattice.lean).
For rank `r` and threshold `w`, apply the
[determinant valuation bound](../../../Analysis/LinearAlgebra/Local/RationalScaledLattice.lean)
with exponent `2 r w`. This requires a lattice preserved by the
scaled action, both determinant comparisons and a priced graph
divisor, with the stated rank, degree, width and nonvanishing tests.

[Use the same Gram norm for the height and local steps](OrdinaryQueryUnitTwist.lean).
Use `directRows` with the actual target dimensions and signed fee
rows, or obtain those rows from ratios for one twist at each prime.
The [supply guard](OrdinaryQueryTwistGains.lean) provides the index
allowance at the actual field prime. To apply the conditional RH
theorem at the cutoff, construct a unit frame with the required
column tests, nonzero local ratios and unpowered twisted gains
at each dominating generated point. These obligations remain open.

[Price the graph of the selected basis](OrdinaryQuerySelectedGraph.lean).
Given the orbit data, the supply guard and request size give the
graph divisor bound at every prime. To obtain a twisted gain,
prove nonvanishing and both comparisons, then supply graph
column estimates or lattice stability for the scaled mixed action.

[Find an observed root near an approximate zero](TerminalLatticeSourceApproximateLabel.lean)
using the rank, radius and residual bounds. With the preservation
test, [choose a common conjugate label](TerminalLatticeSamplePairCross.lean)
for every partner comparison in a finite list. The
[polynomial error bound](../../../Analysis/Polynomials/Representation/GaussianEmbedding/RationalApproximateConjugation.lean)
uses the precision specified by `crossBudget`.

[Reduce regularity to the identity filling](TerminalThetaRowsFilling.lean).
For positive filling dimensions and positive relation degree,
prove full column rank of the filling and regularity of the
[projected theta rows](TerminalThetaRows.lean) with the identity
at the same polynomial width.

[Transfer coefficient rank at an occupied cell](TerminalLatticeSampleFillingRank.lean).
For positive degree and coordinate count, the
[reference filling](TerminalReferenceGramCell.lean) supplies its
own rank condition. Prove coefficient rank with the identity
filling for the same packet to obtain the hypothesis of
[`computed_dual`](TerminalLatticeSamplePolynomialDual.lean).

[Prove nonvanishing of both computed ratios](SpreadIndexStackLive.lean)
for identical global correction lists, positive degree and a nonzero
corrected base norm. Supply nonzero norms of the changed Gram
determinant and both auxiliary residues at every prime below the
cutoff. The [cofactor argument](TerminalIndexOrbitCofactor.lean)
reexports the [scalar remainder shape theorem](../../../Analysis/Polynomials/Horner/MonicDivision/RationalScalarCompression.lean).

[Compute the two corrections from the local stacks](OrdinaryQueryComputedStacks.lean).
The criterion uses the ordinary column estimates and three nonzero
norms at every prime in range. Where a local gain is required,
one may use graph column estimates or lattice stability for the
scaled mixed action. Constructing these witnesses remains open.

[Select supplements from an occupied terminal cell](SpreadBasisClassPrefix.lean).
For `1 ≤ v ≤ Nc` the first `v` rows of the dictionary on `c` classes
of `N` coordinates suffice. The [paired packet](TerminalLatticeSampleDiagram.lean)
still needs rank with the identity filling, both primary response
estimates and the short price at this cell.

[Charge two fixed rational multipliers](TerminalIndexMultiplierLattice.lean)
using the actual index row and two signed residual rows. A full
lattice preserved by the scaled power at each required threshold
gives the local stacks for the powered norm. The lattice witnesses
and the estimates for the two residual rows remain to be supplied.

[Apply the fixed multiplier criterion at the ordinary cutoff](OrdinaryQueryMultiplierRows.lean).
To obtain the closed iPRA derivability judgment for RH, prove
`multiplierNorms cutoff`. This requires one set of data at each
dominating generated point, with the rank and copy bounds, the
a logarithm bound at `columnLimit`, both chart fees and the
required [local valuation tests](TerminalIndexMultiplierLattice.lean).
The existence and estimates are open.

[Pay both chart fees from two counts and the lift estimates](TerminalDeterminantMultiplierFees.lean).
Choose the rational `X` for the valuation row and cutoff at `X^P`.
With the source, level, dimension and mesh bounds, supply the
indexed lift tests, logarithm bounds and integral tails for the
lift factors. Both multipliers are then nonzero. Their columns give the exact
local fee comparisons. The [local valuation tests](TerminalIndexMultiplierLattice.lean)
must still hold for this choice.

[Use constant auxiliary and ramified rows](TerminalRateHeckeResidualRows.lean)
once their finite contributions have been charged separately.
Their real allowance covers one logarithmic rounding and the
target dimension times the far cutoff per lift.
A signed comparison and the norm, projection and pairing tests
then suffice for the lift estimates.

[Use dyadic bounds for both determinant fees](TerminalDeterminantDyadicFees.lean).
The fee test allows any rational `X` for the price at `X^P`.
With the source, level, dimension, order and mesh bounds, supply
the rational list with one unit of logarithmic room per lift.
The comparison also uses the target dimension times the far
cutoff from the two constant families.
The norm, projection, pairing and weighted comparison tests at
each index then suffice for both fees. The criterion still
requires construction of a family satisfying these estimates.

[Use the actual level primes and dyadic lift data](OrdinaryQueryDyadicRows.lean).
The conditional theorem `rh_of_dyadic_norms_at_cutoff` reduces
the closed iPRA judgment for RH to `dyadicNorms cutoff`. It
requires a fixed rational value and lift family at each dominating
generated point, the size, norm, mesh and lift estimates, and
the required local valuations. For the determinant of a single
multiplication matrix the optional lattice power may vary
by prime and threshold. These witnesses and proofs remain open.

[Test the two correction norms against one](TerminalCorrectedGramUnitBounds.lean)
when both real prices are nonnegative. This includes zero prices
in the ordinary dyadic criterion. The crossed Gram determinant
still needs the scheduled bound.

[Use the raw product locally and the scaled product for the height](TerminalDyadicNormProduct.lean).
For a dyadic lift with the stated price bounds, the product of
the scales to the common power recovers the raw product.
With nonzero raw product and both orders at least two, local
bounds transfer to the two multipliers. The chart logarithm
also needs positive clearing and the factor and column bounds.

[Bound the cost of the pooled row](TerminalRateHeckePooledSize.lean).
With `x ≥ 2673`, `m ≤ x`, `r ≤ 3x^5`, `k ≤ r+1` and `f ≤ x^12`,
the two terms `2ZA x^34 + 2C` fit within `v x^59` per lift.
Applying this to the row requires the corresponding bit bound
on the factor whose valuations it uses.

[Evaluate the pooled cost at the actual place count](TerminalRateHeckePooledGeometry.lean).
Under the source, cutoff and order bounds, with the left
modulus divisible by six, the lift count is positive. The
empty-row factor lies between one and `2^(x^34)` and the
pooled coefficient is at most `v` times the far cutoff.

[Pay the pooled fee on every lift](TerminalDyadicPooledFees.lean).
Use the reserve for `v` times the far cutoff to add a common
local error to the uniform row. The original indexed tests
and the size bounds for this error suffice for the resulting
family of tests at the same comparison price.

[Test the original product at one prime](TerminalDyadicPooledGain.lean).
With positive lift count, both orders at least two, lift prices
and a nonzero raw product, one inequality before rounding
suffices for the multiplier gain at the chosen threshold.

[Use an unscaled product in the ordinary query](OrdinaryQueryRawNorms.lean).
Theorem `rh_of_raw_at_cutoff` requires `rawNorms cutoff`.
The supply guard supplies the bounds for the pooled fee.
Witnesses, dimension and mesh estimates, factor and column
bounds, lift prices and original tests, nonvanishing and local
inequalities for the raw product still need proofs.

[Choose the norm, projection and pairing rows by signed floors](TerminalRateHeckeFloorRows.lean).
When `UF ≥ 1` these rows add zero finite charge. One comparison
with three units of rounding allowance per copy suffices for
the balanced budget.

[Compute the lift ratios and prices](TerminalDyadicRootPrices.lean).
Given positive degree and scales, a nonzero raw product and
one indexed comparison on the supplied signed row, `priced_tests`
establishes the factor bounds, prices and original lift tests.

[Use computed prices in the ordinary query](OrdinaryQueryDyadicPrices.lean).
Theorem `rh_of_priced_at_cutoff` requires `pricedNorms cutoff`.
Given the factors and degree, the lift ratios and prices are
determined. The witnesses, size bounds, nonvanishing, column
estimate, signed row comparison and local estimates remain open.

[Bound the rounding allowance](TerminalRateHeckeRootRoom.lean).
At the place cutoff with both source conditions and positive `B`,
one archimedean allowance covers `T(8 + 3k)` for `k` twice the
integer half of the rank.

[Select both local thresholds in one row](TerminalDyadicTwistChoice.lean).
The small nonsplit indicator selects the stack threshold at
one and the level threshold at zero.

[Use the original absolute logarithms](TerminalRateHeckeAbsolutePrices.lean)
with [one weighted prime sum for all lift indices](TerminalDyadicAbsoluteBudget.lean).
For a nonzero product, the prescribed clearing, positive degree,
scale and column count, and sufficient rounding allowance, the
absolute budget at each lift suffices for the indexed price test.

[Compute the least local fee](TerminalDyadicMinimalFees.lean).
With a positive lift count and the selected threshold, this
row satisfies the local test and is pointwise least for the
fixed powered product. The weighted total still needs a bound.

[Reduce the ordinary query to rational factors](OrdinaryQueryNormFactors.lean).
Theorem `rh_of_factors_at_cutoff` assumes `factorNorms cutoff`.
The width, copy count, precision and local fees are fixed by
the construction. Witnesses must meet the rank and degree
conditions, nonvanishing and the Gram and lift bounds.

[Use a scalar budget for a repeated factor](TerminalDyadicConstantBudget.lean).
The scalar comparison implies the absolute budget at each lift.
For a positive lift count it is equivalent to the entire family.

[Use two rational factors at common degree em](OrdinaryQueryPairedFactors.lean).
Theorem `rh_of_pairs_at_cutoff` requires `pairNorms cutoff`.
For `m` lifts use `G^m` and repeat `Y`. The Gram estimate and
one scalar lift comparison still require proofs at the new mesh.

[Bound the weighted change in the cubic Hecke budget](TerminalRateHeckeCubicMargin.lean).
Given the scale identity, logarithm cap, size and positivity
conditions, the weighted increase costs at most `9/32` of
the archimedean allowance `W`.

[Bound the cubic gap at the cutoff](TerminalRateHeckeCofinalMargin.lean).
Both sources and the cutoff with places give `384Tk ≤ W`.
With right modulus one, `B ≥ 72` and `T ≥ 1` the weighted
increase from `β` to `γ` is at most `9W/32`.

[Combine real and finite bounds](TerminalRateHeckeSplitBudget.lean).
In units of `W/64` the real allowance uses 109, the harmonic
rounding uses one and the weighted cubic gap uses 18.
The two input bounds still need proofs.

[Use the full even rank](TerminalRateHeckeActualRank.lean)
in the [two ordinary tests](OrdinaryQuerySplitEstimates.lean).
For a guarded query with positive degree and dimension and a
nonzero lift product, the volume and prime estimates imply
the paired lift bound. The Gram bound is separate.

[Keep the original unit total](TerminalRateHeckeUnitRow.lean).
The row vanishes from the far cutoff onward. Increasing the
prime range beyond that cutoff leaves its weighted sum unchanged.

[Separate the projection and unit rows](OrdinaryQueryPrimeAllowances.lean).
If the exceptional prime covers the far cutoff and `c = l·far!`,
the prime test follows from a projection estimate and pointwise
domination at primes. Local tests give that domination in a
generated model.

[Evaluate the paired product at a prime](OrdinaryQueryPairValue.lean).
If both factors are nonzero, the sum of their valuations is
multiplied by the lift count and the outer exponent.

[Bound the original digit cost](TerminalRateHeckeCubicDigits.lean).
With both sources, right modulus one and the cutoff with places,
the upper cubic quotient covers the scaled digit allowance
at any positive mesh.

[Cover the extended prime range](TerminalDeterminantPriceRange.lean)
and [price the projection row](OrdinaryQueryProjectionPrice.lean).
The supply guard and `1 ≤ d ≤ 2^(c·digits)` give the weighted
projection estimate. Each local deficit still needs a bound.

[Build the projection denominator](OrdinaryQueryProjectorDivisor.lean).
The supply guard, a multiple of the rank and bounds on both
class inputs give positivity and the required binary size.
The local valuation inequalities remain open.

[Read the local inequality](OrdinaryQueryLocalValue.lean).
At each prime, write the paired valuation as a common
multiple of the two factor valuations. The resulting
inequality suffices for the local test if both factors
are nonzero.

[Choose a common outer power](OrdinaryQueryClearingPair.lean).
The rank times the far factorial can be computed at precision
one. Under the supply guard it clears both the projection and
unit denominators at the final precision.

[A sufficient criterion with two rational factors](OrdinaryQueryClearedValues.lean).
In each dominating generated model one needs the rank fraction,
positive degree, two nonzero norms with their real estimates
and one integer meeting both the size bound and every local
test in range. The implication to `RHDerivable` at the cutoff
is conditional on constructing these data.

[Bound the powered Gram factor](TerminalRateGramUpper.lean).
The reciprocal bound uses the negated total price.
At positive scale a bound on the original factor suffices
for the comparison after raising both sides to their powers.

[Test the original Gram norm](OrdinaryQueryGramEstimate.lean).
Given the supply guard, a logarithmic upper bound and a
column estimate with `er` units reserved for the signed floor
give the Gram bound after repetition over the lifts.

[Bound the cyclic source](TerminalRateCyclicSourceCap.lean).
Under the base, degree, horizon and logarithm hypotheses, the
source cap costs at most `13EfaA` of the `20EfaA` reserved
in the column numerator before multiplying by `K`.

[Price the two jet orders together](TerminalRateJetReciprocal.lean).
Given the period identity and mesh bounds, the reciprocal
factors add no endpoint error. The period numerator contributes
`ESF` for `S = ub + vw` and `F = L!` at scale `MF`.

[Evaluate the jet ratio at the principal price](TerminalRateJetPrice.lean).
Under the source and level conditions, both scheduled and
principal prices meet the mesh floor and give `H ≤ L`,
`M(b+1) ≤ L` and the logarithm bound for the two jet orders.

[Cancel the jet factor](TerminalRateCompensatedLift.lean).
Given the product bound and the reciprocal jet estimate,
two size inequalities cover the mesh and ceiling errors.
This yields the real lift inequality with 109 units of `W`.

The [continuation window](OneBlockRoom.lean) and the
[fixed horizon](NodeDensityFixedHorizon.lean) use the same
[factorial bound](../../../Combinatorics/FactorialGrowth.lean)
to fit a dyadic multiple of the mesh inside the horizon.

[Cover the jet error at any mesh at least as large as the floor](TerminalRateJetMargin.lean).
The bound on the total jet order and `k ≤ x⁶ ≤ b ≤ M` give
`1 ≤ x⁶ ≤ M` and `128TkS ≤ x⁶W` at every scale `T`.

[Choose the harmonic price of the lift norm](OrdinaryQueryCompensatedVolume.lean).
Under the supply and size hypotheses, one logarithmic bound on
the lift norm times the inverse jet ratio, each with its specified
exponent, suffices for the volume test.

[Test the two norms before rounding](OrdinaryQueryPricedNorms.lean).
In each dominating generated model the same arithmetic witnesses
must satisfy all local inequalities, the Gram estimate at a signed
price and the compensated volume bound. Their existence at the
cutoff suffices for `RHDerivable`.

[Fit the basis constant at the cofinal conductor](TerminalRateCyclicSourceFit.lean).
With both sources, the principal cutoff and positive precision,
the basis constant fits below the base `b`. For `M ≥ 1` and
`L ≥ M(b+1)` the cyclic cap with `xb` boxes has logarithmic
numerator at most `13EfaA` at denominator `E·L!`.

[Bound the right center by a rounded sample](TerminalRateJetCenter.lean).
At the cutoff with places, the right source test and a sufficiently
precise sample give an absolute error at most `1/x^6` at every
price horizon at least as large as the stored harmonic horizon.

[Price the original Gram norm with a rational frame](OrdinaryQueryFramedGram.lean).
Use the original degree and two groups of columns, with prices
at the column weight and clearing denominator. Rational equality
with the certified determinant suffices for the norm comparison.

[Deduct the cyclic cap from the short column price](TerminalRateCyclicColumn.lean).
Of twenty units, thirteen cover the source, one covers both
rounding charges and six remain in the allowance for the short
column bound.

[Pay the factorial error at the near rank](TerminalGainArchJetBudget.lean)
using the weighted harmonic bound. The [projection and rounding costs](TerminalGainArchLoss.lean)
use a comparison of weighted powers valid in every degree.

[Split out the cyclic cap in the original Gram estimate](OrdinaryQuerySourceColumns.lean).
The short columns must fit the cap times a rational factor. Only
that factor uses the residual allowance. The remaining columns
use the auxiliary bound at the clearing denominator.

[Use a center sample and a powered reciprocal bound](TerminalRateSampledLift.lean).
When `1 ≤ r ≤ min(p,M)` and `128XEFkS ≤ rW`, one unit
of `W` pays for both sample corrections. The sampled product
bound starts with `107W` and the lift ceiling bound uses `109W`.

[Use a later sample of twice π](TerminalRateJetPi.lean).
The original precision bounds the powered correction by two.
At scale `T = M·L!` the new reciprocal numerator is
`p·jetPrice + ES·T`, with `p ≥ x^6` under the ordinary
left modulus and cutoff conditions.

The [prime column comparison](TerminalGainLogMesh.lean) and
[finite level estimate](TerminalGainArchFiniteLevel.lean) use
harmonic logarithms on two meshes. The [unit column bound](TerminalRateUnitBounds.lean)
uses the dyadic estimate with exponent at most the square of the base.

[Choose the two sample stages and the center denominator independently](OrdinaryQuerySampledVolume.lean).
Above their respective thresholds, a single product estimate
suffices for the ordinary volume test under its supply and size conditions.

[Use a chosen ratio in the sampled product estimate](TerminalRateSampledCost.lean).
Only its nonnegative cost requires comparison with the principal allowance.

[Use an independent mesh for the lift norm](OrdinaryQuerySourceVolume.lean).
The product bound at any mesh of at least 192 supplies the
volume estimate under the ordinary size, supply and sample conditions.

[Combine the determinant tests](OrdinaryQueryDeterminantInputs.lean).
The same choices must pass the local, frame and source volume
tests. Their existence at the cutoff suffices for `RHDerivable`.

[Bound the rows](TerminalRateDiagramRows.lean)
and [count all three types](TerminalRateDiagramSize.lean)
of the short diagram at the cutoff with places.

[Recover the short column estimate](TerminalRateDiagramBalance.lean)
from the corrected quotient, center comparison and product price.

[Price the short diagram](TerminalRateDiagramPrice.lean)
using the row product estimate, period identity and horizon bounds.

[Multiply the row factorials in a block](TerminalRateDiagramProduct.lean)
while keeping the total length independent of the mesh.

[Combine the three diagram blocks](TerminalRateDiagramFactors.lean)
to separate the factorial sum from the total length times the period.

[Remove the row factorials and period from the short column estimate](TerminalRateShortRatio.lean).
The compensated ratio uses the chosen samples and the level prime.

[Recover the frame inputs](OrdinaryQueryIndependentColumns.lean)
from the weighted frame and the short and auxiliary ratio bounds.

With q.N ≥ 100 and the supply guard, [`short_sample_ratio`](OrdinaryQueryShortSample.lean)
constructs the short column factor at the first admissible
π and center samples, independently of both norms.

[Reduce the ordinary determinant criterion to source estimates](OrdinaryQuerySourceInputs.lean).
The frame, compensated ratios, lift estimate and local tests must
hold for the same witnesses. The short and lift estimates share
the center and π samples and permit an independent source mesh.

[Lower the base logarithm](TerminalDyadicLogComparison.lean)
to obtain a threshold at least as high and a copy count and
index allowance no larger than the originals.

[Test both prime charges at a single mesh](OrdinaryQuerySampledPrime.lean)
before computing the precision from the norms.

[Compute the projection integer](OrdinaryQueryFixedProjector.lean)
from the degree and two bounded class inputs.

[Use a sufficient test at every prime](OrdinaryQueryClassInputs.lean).
This stronger condition supplies the previous finite tests.
The rank conditions and real estimates remain required.

## Trace orders for ordinary twists

[Compute the quadratic coefficient](OrdinaryTwistParameter.lean)
from `d mod 18480 = 9239`. This gives `d+1 = 4c` and `d > 11`.

For the fixed discriminant −9239 and level q at x,
[choose a prime p above any given bound](OrdinaryTraceSplitPrime.lean)
with p ≡ 1 modulo 4·9239·q. This gives the quadratic root and the
required cyclotomic periods at the same prime. The
[ordinary trace tables](OrdinaryTraceEvaluation.lean)
then have a normalized common eigenrow modulo pᵏ. In `split_at_level`
the precision k can depend on the chosen prime.

The [closed iPRA theorem](OrdinaryTraceSplitSentence.lean)
`level_has_split_prime_closed` quantifies over x and the bound F.
A single prime p > F works for every precision k, with a normalized
common eigenrow L chosen after k.

For an action A of prime dimension over this field, fix a quotient K
of dimension at least two with KX = XA and XY = I. The
[ordinary level test](OrdinaryTracePowerTest.lean) gives a prime
above the bound and a normalized row for the proposed factor.
Excluding the proposed pointwise monic power still requires integrality
of the evaluated quotient and the path modulo this prime.

For the same A and quotient, give a nonzero proper field projector
P with PAP = AP. Theorem [`level_split_test`](OrdinaryTraceSplitting.lean)
supplies a prime p above the bound and a row at the precision for the
shift selected from A and P. To obtain a nonzero proper projector
commuting with A, the arithmetic data must still show that K evaluated
at this particular row is p-integral and satisfies the path modulo p.

[Adjoin the five conductor factors](OrdinaryTraceExtension.lean)
over a tower with limit above `11`. They
[preserve the entry bound](OrdinaryTraceExtensionHeight.lean).

For prime `d ≡ 9239 mod 18480`, [construct the trace order](OrdinaryMovingTrace.lean)
at level `x` with dimension `2 fullCount(18480,x)` and
entry bound `(d+1)/4`.

For `q.N ≥ 100` under the supply guard, [bound the trace index](OrdinaryQueryClassOrder.lean)
between `1` and `2^(x^29)` at cutoff `x`.

[Include the level factor](OrdinaryQueryLevelGroup.lean), bounded
by `2^(x^34)`. The product satisfies `classBound` under the same
hypotheses.

## Prime valuations of the projection integer

[Bound the class contribution](TerminalRateHeckeClassCharge.lean) at each prime `p` using
`p^a ∣ H`, `p^b ∣ U` and `p^c ∣ HG` for positive `H,U,G`.

For `G` equal to the level factor, [include the defect](OrdinaryQueryProjectorCharge.lean)
under the supply guard to bound the projector valuation from below.

[Transfer the sampled test](OrdinaryQuerySampledCharge.lean) from the prime power
`p^projectorCharge` to the fixed projector.

## Primewise quotient certificates

[Choose represented quotients](OrdinaryQueryRepresentedClasses.lean)
for the ordinary and level contributions at each prime. Both
sizes divide the same trace index for `q.N ≥ 100`.

[Use the enlarged class number in both contributions](OrdinaryQueryEnlargedClasses.lean).
For `q.N ≥ 100`, `enlarged_primeClasses`
computes the exponents from the class number,
twist integer and level group size.
The sampled tests must hold for the same exponents.

[Discharge the sampled test at an inactive prime](OrdinaryQueryInactiveSample.lean)
when the Gram factor and lift product are integral there.
Use `NormPair.sampled_after` if the prime reaches
the far cutoff and exceeds both denominators.

[Identify the primes requiring a sample](OrdinaryQuerySampleSupport.lean)
with `sampleSupport` and use `enlargedCharge`
for the exponent. At `q.N ≥ 100`,
`represented_of_support` combines those tests
with the rank and positivity hypotheses.

[Use the bounded sample criterion](OrdinaryQueryFiniteSamples.lean).
The strict bound `sampleLimit` is one plus the far cutoff
and both denominators before taking powers.
The hypothesis `finiteSampleInputs cutoff` requires tests
only on the support below this bound, together with
rank, positivity and real estimates on the same data.

[Test one nonzero product before choosing its factors](OrdinaryQueryProductSamples.lean).
Theorem `represented_of_product` transfers the finite tests
on `(Q,1)` to any factorization of `Q`.
The hypothesis `productSampleInputs cutoff` pairs these
tests with real estimates for the chosen Gram and lift factors.

[Read the local charge and signed ceiling](OrdinaryQuerySampleOrders.lean).
Fix the rank data and the logarithm sample.
Then `charge_at` and `orders_at` evaluate the two programs
at an arbitrary prime before any factors are chosen.

[Choose a product meeting all prime tests](OrdinaryQuerySampleProduct.lean).
Take `N` at least the far cutoff. Below `N`,
`sample_product_minimal` compares against any admissible pair.
At all later primes the two valuations vanish and
`sample_product_above` proves the sampled inequality.

[Supply the sampled inequalities with a computed product](OrdinaryQuerySampleSelection.lean).
For `q.N ≥ 100`, `unit_sample_product` gives
one choice meeting the represented tests.
Use `represented_of_sample_split` to take other
admissible parameters and split the product.

[Realize the sampled cost with a rational lift](TerminalRateSampledWitness.lean).
Theorem `sampled_witness` verifies the cost and bounds
the reciprocal at scale `64GR`, allowing four units
for rounding.

[Build a nonzero lift at the first sampling stages](OrdinaryQuerySourceLift.lean).
For `q.N ≥ 100`, apply `sourceLift_test` under the supply
guard with positive degree and dimension. The result
passes the volume test for any Gram factor.

[Check the Gram factor by cross multiplication](OrdinaryQueryGramCross.lean).
Use `estimate_of_fraction_cross` before normalizing a
positive fraction or `NormPair.estimate_of_gram_cross`
on a nonzero rational code of either sign.
Both tests use the computed frame price.

[Divide the prescribed product by the computed lift](OrdinaryQueryPrescribedPair.lean).
For `q.N ≥ 100` under the supply guard with admissible
parameters, `chosen_arithmetic` verifies the arithmetic
conditions and the lift volume estimate for this pair.

[Use one scalar comparison as a sufficient condition](OrdinaryQueryScalarInputs.lean).
For `scalarInputs cutoff`, choose admissible rank,
dimension, degree, sampling stage and prime cutoff
at each dominating generated point. Proving that
such choices satisfy `sampleComparison` remains open.

[Reduce the Gram comparison to a signed prime sum](OrdinaryQuerySampleRate.lean).
For `B ≥ 1` under the supply guard, `sample_comparison_of_budget`
combines the signed prime prices with the chosen lift order.
Finding admissible parameters and proving `sampleBudget`
remain open.

[Bound one sampled order after cancelling the unit term](OrdinaryQueryUnitCredit.lean).
Theorem `sample_order_credit` applies only to small nonsplit
primes below the far cutoff with rank and dimension both
one and positive source rank. The signed budget over all
primes still requires proof.

[Evaluate the inactive index quotient](TerminalInactiveIndex.lean).
Theorem `inactive_index` gives `9PC` times the level term
when the small nonsplit indicator vanishes and the base
log denominator is positive. With the clearing power,
`index_lower` controls the index at every prime.

[Bound the sampled orders at inactive primes](OrdinaryQueryLevelCredit.lean).
Use `inactive_order` for the full deduction or `level_order`
for the bound in terms of the exceptional prime alone.

[Compare every sampled order with the same two rows](OrdinaryQueryOrderBound.lean).
With positive source rank and far cutoff at most the exceptional
prime, `sample_order_bound` combines the small nonsplit estimate
with the inactive deduction at scale `orderScale`.

[Compute the two weighted sums over one interval](OrdinaryQueryOrderSums.lean).
Theorem `order_row_bound` removes the index floor at a cost
of two extra units per small nonsplit prime.
Theorem `order_total_bound` uses the upper harmonic endpoint
for the allowance and the lower endpoint for the discount.

[Use the weighted difference in the Gram budget](OrdinaryQueryOrderBudget.lean).
Theorem `sample_budget_of_orders` cancels the common order scale.
With the supply, rank and cutoff bounds, `comparison_of_weighted`
needs a positive `B`, a horizon `L ≥ B·orderLimit q M` and the
open inequality `weightedTest`.

[Choose two meshes and an admissible horizon](OrdinaryQueryWeightedInputs.lean).
The conditional theorem `rh_of_weighted_inputs_at_cutoff` takes
`weightedInputs cutoff`. The horizon may exceed `B·orderLimit q M`,
allowing reuse of the determinant weights.

[Read the allowance as a sum over places](OrdinaryQueryAllowancePlaces.lean).
Use `principal_fubini` to exchange the prime and place sums.
Theorem `place_allowance` separates the class-one contribution
from the two corrections. Proving `weightedTest` remains open.

[Expand the lower weighted sum](OrdinaryQueryDiscountSum.lean).
Use `lower_discount` to factor out `B` and evaluate the level term
once. The remaining sums use the same column as the class-one
contribution.

[Bound the signed total by the net place contribution](OrdinaryQueryPlaceComparison.lean).
Use `order_total_le_places` once `endpointsPaid` holds. The
retained loss has coefficient `18 · rank · orderSteps`.

[Use the comparison over places](OrdinaryQueryPlaceBudget.lean).
Theorem `weighted_of_places` combines `endpointsPaid` with
`placeTest`. The proof multiplies the place comparison by `B`.

[Choose the determinant mesh for the prime sum](OrdinaryQuerySharedClock.lean).
Apply `NormFactors.price_window` to the supply guard for the mesh
and horizon bounds.

[Restrict the principal contribution to the far cutoff](OrdinaryQueryClassPrefix.lean).
Use `sample_class_prefix` under the supply guard when the
exceptional prime reaches the far cutoff. The weight is arbitrary.

[Recover the level defect at the existing cutoff](OrdinaryQueryDefectSupport.lean).
Use `level_defect_below` for any strict upper bound on the
exceptional prime. Theorem `level_defect_reconstruct` takes its
successor.

[Control the endpoint error at each prime](OrdinaryQueryEndpoint.lean).
Use `endpoint_at` for positive `M`, `B` at least the cutoff
coordinate times the base and `L` covering the scaled prime
interval, given the supply and far cutoff bounds.

[Pay the endpoint and rounding costs across the interval](OrdinaryQueryEndpointSum.lean).
Use `all_endpoints_paid` to discharge the endpoint premise of
`weighted_of_places` at a model point.

[Choose the lower mesh for the place comparison](OrdinaryQueryPlaceInputs.lean).
Theorem `weighted_of_place_inputs` recovers `weightedInputs` from
`placeInputs`. To apply `rh_of_place_inputs_at_cutoff`, it remains
to prove `placeInputs cutoff`.

[Use the direct jet price at a later sample](TerminalRateJetDirect.lean).
Theorem `TerminalRateJetDirect.at_sample` uses the diagram mesh
and horizon and charges one factorial endpoint per place.

[Deduct the sample charge from the powered jet price](TerminalRateJetCeiling.lean).
Use `TerminalRateJetDirect.ceiling` with the direct ratio bound
and the center estimate. The source credit remains on the left.

[Bound the lift order on the determinant mesh](OrdinaryQueryLiftOrder.lean).
Use `NormPair.lift_order_upper` for arbitrary `v` and `e` under
the supply guard and `100 ≤ q.N`. This bounds the lift
contribution to `placeTest`.

[Estimate the class-one sum at a prescribed mesh](TerminalRateClassUpper.lean).
Theorem `class_upper` uses `TerminalRateClassTransfer.test` as a
separate hypothesis. The lift estimate leaves this comparison and
the full `placeTest` to prove.

[Use the frame estimate at the determinant mesh](OrdinaryQueryFrameLower.lean).
Theorem `frame_lower` only requires the supply guard. Its
conclusion keeps the signed contribution of the exceptional prime.

[Apply the signed observation test to the class-one sum](OrdinaryQueryCenteredPrice.lean).
Use `sample_class_upper` for the sum through the exceptional
prime. The hypothesis `centeredTest` compares the two observations
at the same mesh.

[Obtain the place test from the centered comparison](OrdinaryQueryPriceCancellation.lean).
Use `place_of_centered` with the same lower mesh `M` on both
sides. The determinant pair supplies the price mesh and horizon.

[Identify the remaining signed prime comparison](OrdinaryQueryCenteredInputs.lean).
Theorem `rh_of_centered_inputs_at_cutoff` takes
`centeredInputs cutoff`. The unproved condition asks for a
positive `M` satisfying `centeredTest` at each dominating
generated point.

[Use the level pair at the prime determinant rank](PrincipalLevelPrimeRank.lean).
The [auxiliary rank](../Primes/Windows/PrimeRemainderAdmissibleRanks.lean)
is `BertrandRank.primeRank x`. Apply `PrincipalLevelPrimeRank.choose`
to the norm data after fixing ℓ.

[Apply the choice to the ordinary query](OrdinaryQueryPrimeRank.lean).
Under the supply guard, `query_span_dimension` identifies the matrix
dimension with the prime rank. Use `query_marked_radicals` for
cancellation at both places. Use `query_powered_orbits` to choose one
place for each exceptional prime ℓ, uniformly in all three exponents.

[Test both marked seed matrices](OrdinaryQueryMarkedCancellation.lean).
Use `query_marked_cancellation` with the supply guard and a positive
proper width. Each test annihilates the corresponding seed matrix.

[Test the regular product of the marked seeds](OrdinaryQueryMarkedProduct.lean).
With the supply guard and a width `1 ≤ b < d`, use
`query_marked_ideals` for the two lifted ideal projectors and
`query_marked_product` for idempotence and both tests on their product.

[Compare two marked restrictions](OrdinaryQueryMarkedDeterminant.lean).
Given the supply guard and `slotTraces` on the original translate
table at the first prime, `query_marked_determinants` gives equal
dimensions and equal determinants. The slot condition covers powers
from zero through the first selected dimension and remains open.

[Test the trace differences by radical rows](OrdinaryQueryRadicalRows.lean).
Use `query_determinants_of_radical_rows` with the supply guard and
`slotTraceRows` for the first prime. The local test matrix depends
only on the prime and dimension. Membership for the actual trace
weights remains open.

[Use radical rows on the two original marked spaces](OrdinaryQueryMixedRows.lean)
to compare their transported marks. With the supply guard, cut and
mark laws, a scaled adjoint pair and self-adjoint marks,
[`query_cut_of_adjoint_rows`](OrdinaryQueryMixedCut.lean)
uses just the forward family of rows. The maps, arithmetic operator
laws and row membership proofs remain to be supplied.

[Place the marked spans in the cut space](OrdinaryQueryCutGeometry.lean).
With the supply guard, adjoint line data, both placements and product rows,
[`query_cut_determinants_of_product_rows`](OrdinaryQueryCutDeterminant.lean)
compares determinants on the cut. Identifying the restrictions with
the coarse operators remains open.

[Compare the original marked test determinants](OrdinaryQueryCoarseDeterminant.lean)
using `query_determinants_of_coarse_tests`. This requires the supply guard
and a common cut witness with two coarse lifts at each degree from zero
through the first selected dimension.

[Compare the determinants using fixed generators](OrdinaryQueryGeneratorDeterminant.lean)
with `query_determinants_of_generators`. The cut and coarse witnesses may
differ. Supply the guard, the two generator cuts with action preservation,
the restrictions of each generator and mark, and the product rows for
the symmetrized powers through the first selected dimension.

[Compute the generator rows from shifted sums](OrdinaryQueryShiftedRows.lean)
with `query_generatorRows_of_shifted` under the supply guard.
For `queryShiftedRows`, symmetrize on each cut space before extending the
factors on each side. Test the reordered difference of their columns
of shifted diagonal sums for slot row membership.

[`query_determinants_of_shears`](OrdinaryQueryShearDeterminant.lean)
gives equal selected dimensions and projected test determinants.
Under the supply guard, supply two generator cuts with common c
and δ, their mean restrictions and the shifted expansions through
the first selected dimension. The arithmetic construction
of the cuts, restrictions, expansions and finite presentations
for every residual term and slot remains open.

[`query_determinants_of_residues`](OrdinaryQueryResidueDeterminant.lean)
compares the selected dimensions and projected test determinants
under the supply guard, two generator cuts with common c and δ
and both mean restrictions. It requires residue expansions of
the shifted difference rows at every slot through the first
selected dimension. Each record needs integral coefficients at
the residue prime. Occupied pieces also need the action and
commutation laws for all labels. Constructing these data for
the arithmetic traces remains open.

[`query_determinants_of_traceApproximations`](OrdinaryQueryTraceDeterminant.lean)
gives the same determinant and dimension equalities under
the supply guard, two generator cuts with common c and δ
and both mean restrictions. It takes trace approximations
through the first selected dimension. Each section of each
required product may use a separate residue list meeting
the tolerance for that section.

[`query_determinants_of_tables`](OrdinaryQueryTableDeterminant.lean)
assumes the supply guard, two generator cuts with common c
and δ and both mean restrictions. Supply shared tables for
right multiplication by the bases, their adjoints and the
last factors, with matching expansions of the last factors.
Check paired generator traces in every slot section for
each weight column with zero sums on all translates of
proper radicals. These hypotheses suffice for equality of
the selected dimensions and projected test determinants.

[`query_determinants_of_correspondences`](OrdinaryQueryCorrespondences.lean)
fixes the coarse marked spaces at a model point satisfying the
supply guard. Each degree through the first selected dimension,
including zero, can use its own weighted list. Each index can use
different auxiliary cuts, subject to both mean restrictions,
shared parameters within the pair, matching tables and slot tests.
The arithmetic application still needs such lists with both
weighted trace errors bounded at the target separation scale.

Theorem [`frame_cap_rate`](OrdinaryQueryShortRate.lean) prices the first er columns at the sampled short ratio times the cyclic cap and the remaining e(v − r) at the auxiliary ratio. Both ratios depend only on the query.

Theorem [`minimum_quotient`](OrdinaryQueryLocalMinimum.lean) bounds the absolute value of the least sampled product divided by any common nonzero factor. Each relevant prime can use a different factorization of the competing product.

Theorem [`cleared_of_product_comparison`](OrdinaryQueryShortProduct.lean) transfers the real bound on a competing product to the prescribed Gram factor. The sampled lift supplies the volume estimate.

Theorem [`rh_of_projected_products_at_cutoff`](OrdinaryQueryProjectedProduct.lean) reduces the ordinary RH criterion to a single projected product in each dominant model. Correspondence comparisons let each prime use a separate marked test.

Theorem [`MarkedTest.product_of_frame`](OrdinaryQueryFramedProduct.lean) gives the required product bound from a weighted Gram presentation of the projected determinant and a bound on the multiplier relative to the prescribed lift.

Theorem [`rh_of_integral_products_at_cutoff`](OrdinaryQueryIntegralProduct.lean) reduces the arithmetic estimate to local changes of basis. The transformed matrix must be integral at the prime and the two outside determinants must fit the sampled order.

Theorem [`MarkedTest.changes_of_entries`](OrdinaryQueryEntryOrders.lean) supplies the local changes of basis from two lists of nonzero multipliers. The entry bounds use individual valuations and the total charge uses the two valuation sums.

Theorem [`product_of_short_basis`](OrdinaryQueryBasisProduct.lean) constructs a nonzero real comparison product from short columns, a diagonal cap and a bounded multiplier.

Theorem [`MarkedTest.split_of_scan`](OrdinaryQueryGramScan.lean) uses the marked comparison to transfer a bound from a local Gram matrix with computed row and column costs.

Theorem [`rh_of_gram_products_at_cutoff`](OrdinaryQueryGramProduct.lean) reduces ordinary RH derivability to short columns in a marked form and prime estimates in local metrics with the same basis.

Theorem [`entryMultiplier_split`](OrdinaryQueryScanMultiplier.lean) supplies every sampled order inequality for a nonsingular matrix and a multiplier computed from its entries.

Theorem [`rh_of_scan_estimates_at_cutoff`](OrdinaryQueryScanProduct.lean) suffices for ordinary RH derivability given the ranks, short columns, metric bounds and a real bound on the computed multiplier.

Theorem [`GaussianWitness.measured_power`](OrdinaryQueryMeasuredLattice.lean) gives a nonzero normalized Gram power and the cyclic bound for the actual selected columns.

Theorem [`GaussianWitness.coset_split`](OrdinaryQueryCosetOrders.lean) meets all prime constraints with the normalized Gram power and a multiplier computed from the selected lattice.

Theorem [`GaussianWitness.coset_bound`](OrdinaryQueryCosetPrice.lean) isolates a scalar estimate for the multiplier after the cyclic Gram bound.

Theorem [`rh_of_coset_price_at_cutoff`](OrdinaryQueryCosetProduct.lean) reduces ordinary RH derivability to a sufficient scalar estimate for a choice of grid and degree in each dominant generated model.

Theorem [`GaussianWitness.coset_multiplier_ceiling`](OrdinaryQueryCosetSchedule.lean) bounds the multiplier order below the comparison limit by the graph schedule and the common clearing.

Theorem [`signed_gain`](SpreadIndexSignedGain.lean) bounds the twisted norm from the two coefficient maps using a common local inverse of the selected row basis.

Theorem [`coset_twist_gain`](OrdinaryQueryCosetTwist.lean) permits weaker coefficients when positive lattice orders or unused graph allowance cover the deficit.

Theorem [`rh_of_coset_stacks_at_cutoff`](OrdinaryQueryCosetStacks.lean) uses the computed selection and prime-dependent maps on its original columns, with explicit remaining real and local tests.

[`GaussianWitness.coset_image_gram`](OrdinaryQueryCosetReadout.lean) bounds the determinant for a second measurement of the selected coset columns using translated column estimates.

[`gain_of_cost`](OrdinaryQuerySeparateGain.lean) applies different left and right minimizing matrices to the corrected stacks and derives the required twisted norm gain.

[`cost_of_coset_maps`](OrdinaryQueryCostAt.lean) shows that every successful pair of local coefficient maps passes the computed cost test.

[`rh_of_coefficient_costs_at_cutoff`](OrdinaryQueryCoefficientCosts.lean) reduces ordinary RH derivability to the column, nonvanishing and computed coefficient tests in every dominant generated model.

[`constant_factors_at`](OrdinaryQueryConstantStacks.lean) proves all three nonvanishing tests for constant polynomial frames with unit auxiliary polynomials.

[`basis_factors_at`](OrdinaryQueryBasisStacks.lean) proves all the factor tests for a completed basis with arbitrary prime power scaling.

[`coset_basis_factors`](OrdinaryQueryCosetBasis.lean) supplies the local factor tests for the measured selection once the trace table has at least as many rows as columns.

[`volume_gain_iff`](OrdinaryQueryExactVolume.lean) proves that the multiplier gain is equivalent to the volume row covering an explicit signed difference at that prime.

[`rh_of_exact_volume_at_cutoff`](OrdinaryQueryGlobalFees.lean) needs only the global fee and logarithm bounds and the dimension, repetition and nonvanishing hypotheses for the exact volume row.

[`exact_volume_le`](OrdinaryQueryLeastVolume.lean) recovers a lower bound for any admissible volume row at every tested prime, including the inactive case with a unit denominator.

[`chart_fees_mono`](OrdinaryQueryVolumeTransfer.lean) transfers the signed weighted height estimate to a smaller volume column at fixed degree, power and prime range.

[`exact_volume_tests_iff`](OrdinaryQueryVolumeMinimum.lean) eliminates the volume row witness from the multiplier test without changing the rational inputs, prime range or heights.

[`joint_charge_eq`](OrdinaryQueryJointCharge.lean) cancels the two scalar multipliers at each prime by adding one gamma fee per auxiliary column to the exact volume fee.

[`joint_total`](OrdinaryQueryJointTotal.lean) computes the weighted sum of the two fee rows for every logarithm column. `unit_fee_total` recovers the prescribed gamma total when the multiplier is one.

[`split_fees_iff`](OrdinaryQueryFeeLimits.lean) rewrites the two chart bounds using the combined charge and the signed total of the gamma row.

[`joint_of_exact`](OrdinaryQueryJointTests.lean) retains just the degree and column count of the field data. `exact_of_joint` reconstructs the test with unit multipliers.

[`width_one_maximum`](OrdinaryQueryFullIndex.lean) attains the greatest allowed number of copies at width one. `reduce_joint_total` proves that using these copies only lowers the prime charge.

[`six_iff_joint`](OrdinaryQueryPaidTotal.lean) eliminates the width, repetition count and gamma row by choosing the full index allowance and a signed row that attains the greatest affordable weighted total.

[`six_iff_multiplier`](OrdinaryQuerySixParameters.lean) preserves the whole multiplier test at fixed degree and column count. `rh_of_six_at_cutoff` reduces ordinary RH derivability to six arithmetic witnesses in each dominant generated model.

For a prime power, [`joint_prime_total`](OrdinaryQueryPrimeCharge.lean) computes the change of the signed total from the valuation of one. Both totals use the weights of the chosen rational.

With rational norm, rank, width and degree all one, [`scalar_of_unit_net`](OrdinaryQueryUnitPrincipal.lean) applies the full-rank estimate with two extra loss units. The archimedean logarithm vanishes.

At the rational unit, [`unit_residual`](OrdinaryQueryUnitResidual.lean) expresses the whole signed valuation total as the scaled class-one sum minus the weighted loss.

Under the supply and positivity hypotheses, [`unit_net_iff_class`](OrdinaryQueryUnitClassTest.lean) reduces the signed test for the rational unit to an equivalent natural inequality. The class-one sum stops at the far cutoff while the loss includes the exceptional prime.

The theorem [`rh_of_eventual_unit_class`](OrdinaryQueryUnitEndpoint.lean) reduces ordinary RH derivability to a single natural inequality at the diagonal query above one primitive recursive bound.

The identity [`unit_loss_split`](OrdinaryQueryUnitLoss.lean) separates the exceptional prime from the loss below the far cutoff. Every intervening term vanishes.

By [`unit_level_power_credit`](OrdinaryQueryUnitLevel.lean), the selected prime contributes at least one base logarithm per lift. The resulting bound `unit_loss_at_price` pays 64 units per place, even after discarding the entire ordinary loss.

The exceptional prime covers the four units of additive error in the class estimate. The theorem [`unit_class_of_observation`](OrdinaryQueryUnitCoverage.lean) retains 60 units per place for the signed comparison, which remains a hypothesis.

The bound [`grid_square`](OrdinaryQueryGridSquare.lean) pays for the square of the group order times the grid denominator within the given source allowance.

The bound [`phase_gram_cap`](OrdinaryQueryPhaseCap.lean) controls the positive Gram determinant of the selected phase columns before division by the grid scale.

When both the level cost and the augmentation precision vanish, [`all_budgets_zero`](SpreadIndexZeroCost.lean) gives a zero clearing cost at every prime, including the level and the marked primes.

The theorem [`selected_divisor_one`](SpreadIndexUnitDivisor.lean) propagates zero local costs through translation and greedy selection. The selected columns have graph divisor one.

The phase columns give a positive integer Gram determinant by [`phase_gram_integer`](OrdinaryQueryPhaseIntegral.lean). Its upper bound uses the source allowance and the cyclic differences at the selected rank.

For the coset selection, [`coset_lattice_nonnegative`](OrdinaryQueryCosetIntegral.lean) makes the entire scheduled index available for reducing the shift. The resulting `coset_multiplier_direct` bounds the multiplier order without an added index term.

By [`unit_special_primes`](OrdinaryQuerySpecialPrimes.lean), deleting both special residue classes from the two weighted prime sums can only increase their signed difference.

The implication [`unit_class_of_ordinary`](OrdinaryQueryUnitOrdinary.lean) leaves only primes outside the two special residue classes in the paired sums and keeps the exceptional prime credit intact.

At each prime, [`phase_orders`](OrdinaryQueryPhaseOrders.lean) bounds the sum of the determinant and multiplier orders from below by the requested order plus the power times a nonnegative residual.

Under the supply hypothesis, [`phase_ranks`](OrdinaryQueryPhaseRanks.lean) verifies all five rank and positivity tests for the measured phase selection at any positive exponent.

For arbitrary ranks and powers, [`far_order_credit`](OrdinaryQueryPhaseCredit.lean) bounds the required order at every prime above or at the far cutoff, keeping the full deduction at the exceptional prime.

The estimate [`cutoff_local`](TerminalPrincipalCutoff.lean) retains a common factor (N−p)₊/N across the positive exponents of a prime p.

Summing over places, [`cutoff_principal`](TerminalPrincipalCutoffPlaces.lean) bounds the principal contribution using the raw class count and the factor (N−p)₊/N.

The estimate [`pay_cutoff_exact`](TerminalPrincipalCutoffLoss.lean) covers the principal contribution when the remaining distance to the cutoff is small enough relative to the loss.

The estimate [`level_pair_defect`](OrdinaryQueryLevelPair.lean) bounds the contribution from the valuation of the product of the two level primes. By `level_pair_early` this valuation vanishes below the far cutoff.

For every prime at or above the far cutoff, [`far_order_pair_credit`](OrdinaryQueryPhaseDefect.lean) retains both the exceptional prime term and the valuation of the product of the level primes.

The comparison [`required_order_saving`](OrdinaryQueryRankSaving.lean) retains the gain from the index and the extra columns when bounding the required order by repeated rank-one orders.

At every prime, [`phase_multiplier_le_sample`](OrdinaryQueryPhaseSaving.lean) bounds the order of the phase multiplier by the order of the rank-one sample raised to the selected rank.

The bound [`pair_saving`](OrdinaryQueryPairSaving.lean) converts the product of the level primes raised to its allowed exponent into a lower bound in powers of the base.

The theorem [`outside_orders`](OrdinaryQueryOutsideDivisor.lean) verifies that the divisor formed from the exceptional prime and the two level primes leaves all earlier orders unchanged and fits the prescribed orders everywhere else.

The local inequalities [`phase_quotient_split`](OrdinaryQueryPhaseQuotient.lean) apply to the powered phase determinant divided by the outside divisor and paired with the original multiplier.

With C the grid scale and f the number of places, [`phase_integer_scale`](OrdinaryQueryPhaseScale.lean) bounds the positive integer Gram determinant by (C² · 4^f)^r at the selected rank r.

The estimate [`ranked_order_bound`](OrdinaryQueryPhasePrice.lean) counts three rounding units per selected prime regardless of rank and retains both pooled deductions.

For B ≥ 1 and L ≥ B times the far cutoff, [`GaussianWitness.phase_multiplier_under`](OrdinaryQueryPhaseUnder.lean) bounds the phase multiplier at the clearing power by the difference of the two weighted prime sums on that mesh.

Given the scalar comparison, [`phase_bound`](OrdinaryQueryPhaseAllowance.lean) proves that the product of the divided phase determinant and the multiplier is nonzero and fits the two column bounds.

The implication [`rh_of_phase_price_at_cutoff`](OrdinaryQueryPhaseProduct.lean) requires a grid and a positive power satisfying the multiplier inequality in each dominant generated model.

The estimate [`factors_reciprocal`](TerminalRateDiagramReciprocal.lean) bounds the reciprocal of the full product of diagram factors by the sum of their negative logarithmic prices.

The logarithmic estimate [`inverse_at_price`](TerminalRateDiagramInversePrice.lean) combines the reciprocal diagram factors, the period, the discriminant and the exceptional prime.

The comparison [`ranked_price_le_places`](OrdinaryQueryPhasePlaces.lean) absorbs the endpoint correction at every positive rank and retains the projector and pooled deductions.

The inequality [`weighted_cutoff_total`](TerminalPrincipalWeightedCutoff.lean) removes places for which the loss covers the weighted contribution of the principal class.

The theorem [`GaussianWitness.phase_multiplier_window`](OrdinaryQueryPhaseWindow.lean) bounds the prescribed multiplier by the price on the remaining interval of primes.

The estimate [`under_inverse`](TerminalRateDiagramInverse.lean) eliminates the auxiliary diagram power and gives a reciprocal column estimate at the requested scale.

The theorem [`short_inverse`](OrdinaryQueryShortInverse.lean) supplies the reciprocal short-column bound on the same mesh as the lift.

The theorem [`phase_window_off`](OrdinaryQueryPhaseSupport.lean) excludes the two special residue classes and an explicit interval near the upper cutoff.

The inequality [`joint_lift_price`](OrdinaryQueryJointLift.lean) cancels the copies of the common jet estimate for all selected columns.

The estimate [`reciprocal_savings`](OrdinaryQueryReciprocalSavings.lean) keeps the logarithmic contributions from the level factors and the unused grid power.

The inequality [`inverse_allowance`](OrdinaryQueryInverseAllowance.lean) accounts for the level factors, grid reserve and auxiliary columns in the reciprocal bound.

The estimate [`jet_gap`](OrdinaryQueryJetGap.lean) bounds the cost of the missing columns using the rank fraction.

After charging the unselected columns and rounding, [`joint_lift_upper`](OrdinaryQueryJointUpper.lean) retains the principal jet, level powers and a residual source term.

The implication [`rh_of_phase_balance_at_cutoff`](OrdinaryQueryPhaseBalance.lean) reduces the size condition for the phase construction to a signed inequality on a common mesh.

The theorem [`divided_product`](OrdinaryQueryDividedSample.lean) gives a full-rank product with the prescribed local orders assuming a size bound after division by the level factors.

At equal rank and dimension, [`sample_window_under`](OrdinaryQuerySampleWindow.lean) bounds the prescribed product using the signed sum over the remaining interval.

The reciprocal estimate [`cyclic_saving`](OrdinaryQueryCyclicSavings.lean) uses the full source power and the factor of four per place.

The bound [`divided_inverse`](OrdinaryQueryDividedInverse.lean) includes the level and cyclic contributions and eliminates the auxiliary exponent.

The implication [`rh_of_divided_balance_at_cutoff`](OrdinaryQueryDividedBalance.lean) fixes the rank and dimension from one positive mesh and reduces the full-rank approach to a single signed inequality.

The implication [`MarkedTest.split_of_restriction`](OrdinaryQueryRestrictionOrder.lean) proves the required local inequality by bounding the denominator cost on the marked span.

The theorem [`frame_nonzero`](OrdinaryQueryFrameAction.lean) constructs a nonzero ordinary marked determinant by composing the span table with its transpose.

The implication [`split_of_frame_prime`](OrdinaryQueryFramePrime.lean) uses a bound on the cost of clearing the generating table after a shift chosen independently at each comparison prime.

The reduction [`rh_of_frame_tests_at_cutoff`](OrdinaryQueryFrameProduct.lean) uses short columns for one ordinary frame and local tests on its generating table.

The bound [`principal_level_cap`](TerminalPrincipalLevelCap.lean) excludes all primes below eleven using the twist congruence at the ordinary level and applies the parity estimate above that threshold.

The bound [`unmasked_cubic_loss`](OrdinaryQueryUnmasked.lean) retains the whole principal sum and deducts a cubic term in the numerator of the base logarithm.

The implication [`rh_of_unmasked_balance_at_cutoff`](OrdinaryQueryUnmaskedBalance.lean) uses the full principal sum with a cubic deduction and leaves a signed inequality in one positive mesh.

The implication [`short_basis_of_frame_pool`](OrdinaryQueryFrameLengths.lean) turns length bounds for the analysis matrix and its product with a pool of sufficient rank into the real comparison hypotheses.

The theorem [`frame_cap_of_table`](OrdinaryQueryFrameTableCap.lean) reduces the auxiliary length bound to a column estimate for WᵀW on the generating table.

The test [`framePrime_of_blocks`](OrdinaryQueryFrameBlocks.lean) pays j times the rank of the table of blocks when the integral generating kernel is constant on each block modulo pʲ.

The reduction [`rh_of_paired_tests_at_cutoff`](OrdinaryQueryPairedProduct.lean) fixes the real Gram form and permits a different proportional pairing at every comparison prime.

The test [`pairedPrime_of_mod_factor`](OrdinaryQueryPairedCongruence.lean) obtains a contribution of 2d(u − s) when the local form is integral and the u lifted short columns factor through s columns modulo pᵈ.

The test [`pairedPrime_of_twisted_evaluations`](OrdinaryQueryTwistedEvaluations.lean) uses congruences on the individual tables and a shared second factor to check a comparison prime in the dual metric.

The estimate [`short_basis_of_assembly`](OrdinaryQueryAssemblyEstimate.lean) derives the short basis bounds from ambient column estimates and bounds on the pieces of the comparison map.

The theorem [`reference_estimate`](OrdinaryQueryRepresentativeEstimate.lean) gives the nonsingular pairing, nonzero correction and short basis bounds from the two table tests, a rank test and the real estimates.

The theorem [`point_name`](TerminalVacuumQuadraticGaussName.lean) constructs the quadratic Gauss generator as a regular name whose samples are literal Gauss sums.

The theorem [`vector_of_measurements`](TerminalVacuumQuadraticGaussBox.lean) supplies the shell energy test from named measurements of one extremal polynomial at the primitive phases.

The theorem [`vector_of_inverse_rows`](TerminalVacuumQuadraticGaussMatrix.lean) supplies the shell energy test for a matrix image using the inverse rows at the phases of one extremal polynomial.

The theorem [`shell_vector`](TerminalVacuumQuadraticGaussGrid.lean) proves the energy estimate for each supported word from a left inverse and its quadratic Gauss evaluations.

The theorem [`reciprocal_closed`](TerminalVacuumQuadraticGaussSeries.lean) constructs an inverse for the supported signed Gaussian series from a fixed matrix and a left inverse, with explicit shell counts and cutoff.

The theorem [`shell_vector`](TerminalVacuumQuadraticGaussInput.lean) derives the escape estimate directly for the quadratic Gauss evaluations before any matrix action.

The theorem [`shell_vector`](TerminalVacuumQuadraticGaussAction.lean) gives an escape estimate for a scaled two-sided action on each supported word, with a uniform cutoff.

The theorem [`reciprocal_closed`](TerminalVacuumTwoSidedSeries.lean) proves the signed Gaussian series invertible given the phase matrices and their individual left inverses.

The theorem [`reciprocal_closed`](TerminalVacuumPiScaleSeries.lean) derives the signed Gaussian reciprocal from the two phasewise inverse pairs and a positive denominator, computing the scale from that denominator and the prime.

The theorem [`reciprocal_closed`](TerminalVacuumUnmovedSeries.lean) constructs a reciprocal at the original point with denominator 2P, given a support program and a pairing on signed words.

For the ordinary conductor, [`reciprocal_closed`](TerminalVacuumOrdinary.lean) gives the signed series reciprocal at discriminant −9239. The same module computes a nilpotent quadratic root at this conductor.

The iPRA theorem [`inverse_closed`](TerminalVacuumTracePrograms.lean) derives the reciprocal of the ordinary signed series with explicit support and sign programs from the slot count and conductor exponents.

The iPRA theorem [`enumeration_closed`](TerminalVacuumTraceAddresses.lean) assigns each admissible nonzero coefficient array a unique radius and rank in the ordinary series.

The iPRA theorem [`character_closed`](TerminalVacuumTraceCharacter.lean) evaluates the sign-table exponent on two supported arrays from their integral coordinates.

The iPRA theorem [`address_law_closed`](TerminalVacuumTraceLattice.lean) characterizes ordinary shell addresses by nonzero radius, annihilation by a quadratic power and integral trace pairings.

The iPRA theorem [`table_on_points_closed`](TerminalVacuumTracePoints.lean) evaluates the sign exponent on the integral points decoded at two occupied addresses using just the two rank bounds.

[Compute the positive twist integer](OrdinaryQueryTwistProduct.lean) from the query.
For `q.N ≥ 100` under the supply guard its value lies between
`1` and `2^(x^2000)` at cutoff `x`.

The [conditional RH criterion](OrdinaryQueryRepresentedInputs.lean) uses that computed integer.
The enlarged class number and full twist valuation supply the primewise
quotient and divisibility certificates. The chosen pair meets the sampled
inequalities and the lift volume test. It remains to choose admissible
parameters and prove the scalar Gram comparison at every dominating
generated point.

[Choose a single field and row generator](OrdinarySplitFamily.lean) for the ordinary
conductor multiplied by the moving prime and a coefficient prime
power. Repeated primes and exponent zero are allowed.

## Conventions

- Modules here import from the other 12 `GRH/` families. Until 12 December none of those families imported from here; on 13 December 2026, 105 of their modules do, mostly the `Ordinary*` modules of `Primes/Progressions`.
- `Prf PRAAx` is a Lean `Prop`, so proving a `Prf PRAAx` theorem only requires proving the *existence* of an iPRA derivation in Lean's classical metatheory (`[propext, Classical.choice, Quot.sound]`); explicit proof terms are not required (as in the maximal-consistent-extension `Terminal*Context*` modules).
- Every open mathematical input is passed as an explicit, named Lean definition (such as `SourceNodeFloor`, `RetainedRootGuard`, `spreadShare`, `columnIdentification`, or `quadratureOverlap`), never hidden as an added axiom or structure field. A theorem's signature shows its exact conditional scope.
- Module doc comments state what the module proves and explicitly note what it does not prove.

[The completed basis criterion](OrdinaryQueryCompletedNorms.lean) uses the same
computed basis for the size bound and all primewise minimum fees. The
initial columns, local row choices and joint estimates remain open.
[The coordinate criterion](OrdinaryQueryCoordinateNorms.lean) fixes
the rows to the identity at every prime and computes the price directly
from the initial block and the metric.
[The near cutoff](SpreadPairCofinal.lean) gives the ninth-power rank bound used in the pair count.
For `x ≥ 2`, `even_rank` combines the odd auxiliary rank and the
even near rank to prove that `sourceRank x` is even.
[The ordinary query](OrdinaryQueryPairTests.lean) uses one reference moment for both projections.
[The upper level estimate](SpreadLinkUpperClock.lean) at the same selected prime
uses [the ordinary query precision](OrdinaryQueryUpperClock.lean).
[The upper ratio](OrdinaryQueryUpperRatio.lean) reduces to the reverse volume and counts.
[The direct frame bound](OrdinaryQueryFrameBound.lean) uses the coordinate count.
[Both open-cell comparisons](OrdinaryQueryFrameBudgets.lean) use the forward volume estimate from the same dimension proof.
The [conductor estimate](OrdinaryQueryOpenClock.lean) pays for the fourth power of the root clock.
[Both local size bounds](OrdinaryQueryOpenMeasure.lean) now use the computed degree and covolume at the ordinary query.
[The gauge parameters](OrdinaryQueryGauge.lean) use the same prime.
[The pair programs](OrdinaryQueryPairPrograms.lean) read both rate tests from the lattice cuts.
[Separate size tests](../../../Analysis/LinearAlgebra/Gram/RationalMomentRows.lean) use just the rate of the selected mask on each term. The mixed test uses the rank to select the rate directly, with no separate vanishing premise. [Monotonicity](../../../Analysis/LinearAlgebra/Gram/RationalMomentSizeOrder.lean) allows a larger positive multiplicity in an upper estimate.
[Common moment clocks](OrdinaryQueryMomentClocks.lean) and [numerical comparisons](OrdinaryQueryMomentBounds.lean) supply the arithmetic of both masks. [The local estimate route](OrdinaryQueryOrbitMoments.lean) derives the orbit check from row calculations, two global count bounds and the remaining geometric, projection and transport inputs.
[The screened orbit proof](OrdinaryQueryScreenedOrbit.lean) derives both scans from a single unpaired list of motions and the two diagonal index checks. It computes the action labels, cut schedule and common correction for each output.
[The matrix orbit proof](OrdinaryQueryMatrixOrbit.lean) supplies the group enumeration, both split frames, their transports and the zero first pairings on a guarded list.
[The rational coefficient columns](SpreadBasisRationalColumns.lean) span and have [bounded images in the reference filling](SpreadBasisRationalBounds.lean). [A square selection](SpreadBasisRationalSquare.lean) has full rank, integer filled entries and the same squared-length bound.
[The integral section in the marking certificate](SpreadBasisIntegralSection.lean) identifies the exact local denominator cost on the full list of generators.
[A class action on the generators](SpreadBasisClassAction.lean) gives one square selection for length and local lattice tests. The local map and the prime do not enter the selection.
[Substitution on the filled coefficients](SpreadBasisSubstitution.lean) determines the coordinate map. The substitution cost bounds the cost of the restricted action.
[Actions on the individual fibres](SpreadBasisFillingAction.lean) determine the full action and its rank and size estimates for each occupied cell.
[Evaluate all increasing rows with a common column of monomials](SpreadBasisIncreasingValue.lean).
[Evaluate at powers of a single number](SpreadBasisPowerValue.lean). [Shared labels determine local coordinates](SpreadBasisFibreLabel.lean) and [one matrix per colour defines a simultaneous assignment](SpreadBasisFibreAssignment.lean).
[Read the evaluations from the rational image of the marked generators](SpreadBasisImageValue.lean).
[One rational matrix per colour induces a coefficient substitution](SpreadBasisColourSubstitution.lean). [The resulting common basis](SpreadBasisColourColumns.lean) has full rank, bounded column lengths and local tests in the original fibres.
[Scale the basis and its substitution](SpreadBasisScaledAction.lean) and [use products of determinants for the basis and its local tests](SpreadBasisDeterminantTwist.lean).
[Bound the squared column lengths by the sixth power per unit of degree](SpreadBasisTwistedBound.lean) when the base dominates the squared row count.
[The cyclic orbit test](SpreadCyclicOrbitTests.lean) accepts rectangular short spanning lists. For a scaled isometric measurement, one input length bound suffices for all translated images.
[The twisted local test has full column rank](SpreadBasisTwistedRank.lean) for full-rank local inputs. The orbit selection can use a budget on the actual translated columns.
[Pass from one class to another in marked coordinates](SpreadBasisClassTransport.lean) using the fibre matrices and the scalar weight ratio.
[Read the small matrices of a class transition](SpreadBasisTransitionBlocks.lean). [All blocks of one generator](SpreadBasisTransitionTable.lean) then give [the local action laws for a family](SpreadBasisTransitionFamily.lean).
[Permutations acting through orthogonal input matrices preserve the class metric](SpreadBasisClassIsometry.lean). [Check their local products only at the supported blocks](SpreadBasisSupportedTransitions.lean).
[Construct the class generator](SpreadBasisClassGenerator.lean) and [the entire generator list](SpreadBasisClassActions.lean) from tagged transfers. [Use the same family for metric and local tests](SpreadBasisPermutationFamily.lean).
[Transport the class action to a rectangular measurement](SpreadBasisMeasurement.lean) using local integral maps both ways.
[Select from the computed class actions](SpreadCyclicOrbitTests.lean) with a metric induced by the target measurement.
[Read the cyclic laws from the small transfers](SpreadBasisClassActions.lean) and one residue label for each generator.
[Repeat the short inputs and the local tests](SpreadBasisRepeated.lean) on all copies of each base class.
[Act by scalar rotations on the copied classes](SpreadBasisRotations.lean) with the same fibre at every point of a box.
[Select from the residue boxes](SpreadCyclicOrbitTests.lean) using a [restricted ramified index bound](SpreadBasisMeasurement.lean).
[Choose the restriction at each prime](SpreadRamifiedIndex.lean) with the exact exponent program used in the effective index product.
[Use its computed allowance directly in selection](SpreadCyclicOrbitTests.lean) with level one greater than the scalar period.
[Bound one global multiplier](SpreadIndexProduct.lean) for all primes and the exact source dimension.
[Charge the graph determinant of the selected translates](SpreadIndexSelection.lean) at the actual terminal loss.
[Derive the uniform block estimates](SpreadIndexLocalTests.lean) from local tests on one shared source and projection.
[Recover a common short basis](SpreadIndexBasis.lean) and an injective measurement from the same local tests.
[Construct the greedy selection](SpreadIndexOrbit.lean) from two projected moments, orbit estimates and the local tests.
[Derive the projection and scaling tests](SpreadIndexProjection.lean) from the same orbit using a single trace expansion.
[Deduce the cutoff comparison from the orbit estimates](SpreadIndexOrbitComparison.lean) with the selected period and the full place count.
[Test a proposed orbit and frame](SpreadIndexWitness.lean) and [reduce ordinary RH to two instances](OrdinaryQueryOrbit.lean) with explicit or model-dependent witnesses.
[Use the supplied primes and both computed projectors](OrdinaryQueryRegular.lean) for the two ordinary queries.
[Obtain positive rank from the orbit](SpreadIndexOrbitRank.lean) and [construct the mixed data from theta weights](SpreadIndexOrbitTheta.lean) for that selection.
[Compute the character scale](SpreadIndexMatrixData.lean) from the projection estimates and one trace expansion.
[Recover the orbit projection and trace](SpreadIndexOrbitProjection.lean) from the two moment estimates, preservation and the projection rank.
[Clear the selected columns](SpreadIndexVolume.lean) and pay the exact Gram factor with twice the index charge.
[Read the powered determinant in the terminal prime rows](SpreadIndexRows.lean) using the existing lattice charges.
[Supply the period, place count and scalar charges](SpreadIndexCofinal.lean) at the selected level.
[Pay the index fee for the actual translates](SpreadIndexFee.lean) at the scheduled mesh.
[Evaluate constant matrix changes](SpreadIndexConstantMatrix.lean) at arbitrary padding widths and [construct the local preimage](SpreadIndexScalarUnit.lean) by dividing by the rational determinant.
[Bound the selected graph divisor](SpreadIndexValues.lean) at every prime before taking the outer power.
[Construct both determinant preimages](SpreadIndexGraphUnits.lean) from that divisor and [change the selected and auxiliary columns](SpreadIndexStacks.lean) at their common width.
[Evaluate both mixed changes](SpreadIndexMixedChange.lean), [recover the determinant identity](SpreadIndexMixedIdentity.lean) from volume and gamma, and [apply the inverse tests in the power basis](SpreadIndexGraphLocal.lean).
[Control the auxiliary products](SpreadIndexAuxiliary.lean) and [map every selected coefficient slice](SpreadIndexMixedColumns.lean) to [verify the local test](SpreadIndexMixedLocal.lean) for the original corrected action.
[Use a common power basis](SpreadIndexExceptions.lean) at every prime and [verify the assigned charge table](SpreadIndexPlaces.lean) for the selected graph.
[Compare the two frame determinants](SpreadIndexPaired.lean) and split the auxiliary scalar at a nonzero rational.
[Use the normalized trace coefficients directly](SpreadIndexFixedPair.lean) for the frame and gamma equations.
[Compute both families of coefficient maps](SpreadIndexFrameMaps.lean) from one recovery map and the two frame responses.
[Compress the stacks](SpreadIndexCompressed.lean), [insert the volume](SpreadIndexAdjusted.lean) in one column and [compute both determinant comparisons](SpreadIndexCanonical.lean) when a column is available.
[Scale both selected prefixes uniformly](SpreadIndexUniformComparison.lean) and [carry their weights through the graph](SpreadIndexUniformGraph.lean).
[Test just the exceptional primes](SpreadIndexCanonicalPlaces.lean) for the single-column adjustment, or [compute the local change from two frames](SpreadIndexFrameProgram.lean).
[Reuse the selection measurement](SpreadIndexFramePlaces.lean) and the fixed field input when proving the local tests for the measured graph.
[Bound frames and coordinate tables separately](SpreadIndexFrameBounds.lean) before forming the selected columns.
[Apply the volume correction before selection](SpreadIndexFrameAdjustment.lean), using a compressed right frame.
[Account for that correction](SpreadIndexFrameWeighted.lean) by dividing the right-frame multiplier between the original columns and the volume.
[Multiply the three theta packet weights](SpreadIndexThetaPacket.lean) and [apply the filling map on each class](SpreadIndexThetaRows.lean) for any interval of columns.
[Discharge the support bound](SpreadIndexThetaAuxiliary.lean) for the auxiliary packets with multiplier one.
[Read the requested list entries](SpreadIndexThetaWeights.lean) and [bound both stored packets](SpreadIndexThetaStored.lean) directly from those coefficients.
[Bound addresses](SpreadIndexThetaList.lean) in a nonempty list and [read both intervals](SpreadIndexThetaBands.lean) with [one optional common multiplier](SpreadIndexThetaUniform.lean).
[Drop the volume estimate](SpreadIndexCanonicalTail.lean) on the auxiliary columns once the selected rank is positive.
[Charge the volume on the selected interval](SpreadIndexCanonicalPrefix.lean) and [read all four bounds on the fixed input](SpreadIndexThetaFixed.lean).
[Verify the canonical graph](SpreadIndexCanonicalGraph.lean) with a bound on the changed columns or direct estimates on both original intervals.
[Reserve the volume weight on the first column alone](SpreadIndexCanonicalCorrection.lean), retaining the graph gains on both original stacks.
[Compute local weights from the theta data](SpreadIndexThetaCosts.lean) and [test those inputs at exceptional primes](SpreadIndexThetaPlaces.lean).
[Change the class coordinates before filling](SpreadIndexThetaChange.lean) and [derive the measured test on the fixed blocks](SpreadIndexThetaMeasured.lean).
[Collect shared packets](SpreadIndexThetaShared.lean) as [two row products](SpreadIndexThetaProducts.lean), [read the support matrix](SpreadIndexThetaAddresses.lean) and [move the change through both sums](SpreadIndexThetaTransport.lean) to [the original addresses](SpreadIndexThetaSupports.lean).
[Test both support matrices](SpreadIndexThetaInputs.lean), [assemble the packet table](SpreadIndexThetaAssemble.lean) and [reuse the measurement for constant supports](SpreadIndexSupportMeasurement.lean).
[Use a checked class measurement as a local readout](SpreadBasisReadout.lean) on a square frame.
[Use a local readout in the prime tests](SpreadIndexLocalTests.lean) so that the action on measured rows can differ from the class action.
[Derive the readout at every prime](SpreadIndexRegularFrame.lean) from the span of a regular kernel.
[Compute the trace width and the prime programs](SpreadIndexRegularProjection.lean) from the selected span and the two projection estimates.
[Compare projected characters and determinants at the group identity](SpreadIndexRegularCharacters.lean).
[Compute both projection matrices](SpreadIndexRegularMoments.lean) from the two coefficient families.
[Bound a discarded coefficient by disjoint rank](SpreadSplitBesselCoefficient.lean) at either of the two levels.
[Check the coefficient tests from the retained seed orbit](SpreadSplitBesselSeeds.lean) or any family annihilated by the complementary projector.
[Pay the level cost](OrdinaryQueryBesselLevel.lean) and [supply enough places](OrdinaryQueryBesselPlaces.lean) at either window prime.
[Compute the exact sample size and its index in the full pair of groups](OrdinaryQueryBesselCount.lean).
[Use the true sample size in the moment estimates](OrdinaryQueryBesselMoments.lean) and [set an entrywise precision for the translation bound](OrdinaryQueryBesselCutoff.lean).
[Prove the sampled translation estimate from four finite pair counts](OrdinaryQueryBesselPairs.lean) and the entrywise approximation.
[Construct the four pair lists and their routing from a shared reference](OrdinaryQueryReferenceScans.lean).
[Derive the Gaussian tests from two lists of cut estimates per prime](OrdinaryQueryCutPairs.lean) with a bound using the actual number of samples.
[Use the lattice and trace lists to check both coordinates](OrdinaryQueryTraceLists.lean) at the ordinary sample size.
[Identify the two local targets](OrdinaryQuerySampleTarget.lean) and [bound chart widths by the actual sample count](OrdinaryQueryChartBounds.lean) using two locally decodable lists.
[Derive chart width and cut prices from fixed bases at the two primes](OrdinaryQuerySplitCharts.lean).
[Check both sets of coefficients from seed ranks](OrdinaryQuerySeeds.lean) in the two ordinary windows.
[Use only the two single-prime ranks](OrdinaryQueryLocalSeeds.lean) by lifting the seed families.
[Control the discarded dimension by two one-place degree sums](SpreadSplitBesselAggregate.lean).
[Identify the allowed sum with the full list at one place](SpreadSplitSingleLabels.lean).
[Every primitive label of degree at least two is allowed](SpreadSplitFieldAllowed.lean) for positive exclusion exponent.
[Compose the two filters on one-place tuples](SpreadSplitTupleSingle.lean) to [count exactly the primitive labels](SpreadSplitFieldSingle.lean) and [evaluate their mass using one common degree](SpreadSplitGreenPrimitive.lean).
[Evaluate the primitive degree and marked mass](SpreadSplitGreenOrder.lean) from the computed order of the group.
[Compute the marked primary packet budget](SpreadSplitPrimaryPacket.lean) given the primary labels.
[Choose the canonical packet](SpreadSplitCanonicalPacket.lean) and [construct the one-place ranks](OrdinaryQueryMarkedSeeds.lean) using the full ambient space.
[Form the tensor seeds at both ordinary primes](OrdinaryQuerySinglePlace.lean) and [use them for the row and assembly tests](OrdinaryQueryPlaceRows.lean).
[Build both projectors at each prime from scalar functions](OrdinaryQueryPlaceFunctions.lean).
[Group Green labels into orthogonal rows](SpreadSplitGreenPackets.lean) and [use those rows at both primes](OrdinaryQueryPlacePackets.lean).
[Check the orbit sum before changing to the selected basis](SpreadIndexRegularDiagonal.lean).
[Use the Gaussian source width and the selected real rank](SpreadIndexGaussianProjection.lean).
[Construct the ordinary models on the two identity fibers](OrdinaryQueryLocalModels.lean).
[Read a constant diagonal on the active factor](SpreadSplitBesselDiagonalTest.lean) and [derive the character size conditions at the window primes](OrdinaryQueryBesselWindow.lean).
[Deduce the ordinary character bound from the trace in Bessel coordinates](OrdinaryQueryLocalCharacter.lean).
[Build both ordinary projection models from a single translation family](OrdinaryQueryFilteredModels.lean).
[Use numerical error estimates for the ordinary RH reduction](OrdinaryQueryWeightedModels.lean).
[Evaluate the rotation costs at the Bessel samples](OrdinaryQueryRotationTests.lean).
[Use bounds for each rotation and sampled row separately](OrdinaryQueryRotationRows.lean).
[Estimate the two rotations in Gaussian coordinates](OrdinaryQueryGaussianRows.lean), [install their realifications](OrdinaryQueryGaussianModels.lean) and [use one source for both levels and the orbit sum](OrdinaryQueryGaussianWitness.lean).
[Read the Bessel trace](SpreadSplitBesselGaussianTrace.lean) by [setting the diagonal on the active axis](SpreadSplitBesselAxisModel.lean). [The two trace conditions](OrdinaryQueryGaussianTrace.lean) then [follow from the construction](OrdinaryQueryAxisModel.lean).
[Construct the span, coordinates and both traces from a Gaussian source](OrdinaryQueryGeneratedSource.lean).
[Check local integrality before basis selection](SpreadIndexGeneratedLift.lean) and [compare the Gram matrix directly at retained ranks](OrdinaryQueryRetainedGram.lean).
[Construct the local columns at every prime](SpreadIndexSourceColumns.lean). [The raw test is equivalent to integrality on these columns](SpreadIndexColumnLift.lean) together with the original list and cost conditions.
[Estimate the retained Gram errors entrywise](OrdinaryQueryAxisEntries.lean) and [check translated rows on the active axis](OrdinaryQueryAxisTranslations.lean) independently of the seed choice.
[Both Bessel models preserve the identity at the origin](SpreadSplitBesselAxisOrigin.lean). [Recover the Gram bound from the translation estimates](OrdinaryQueryIdentityRows.lean).
[Pay for the unprojected second moment](OrdinaryQueryAxisCutoff.lean) using the frame estimate and three cutoff bounds.
[Choose the coefficient indices by bounded search](TerminalLatticeSampleLive.lean) from [nonzero observations at a sample](TerminalLatticeSampleLiveTargets.lean).
[Compute the two normalized ratios](TerminalLatticeSampleRatios.lean) and [check nonvanishing by evaluations or Gram lower bounds](TerminalLatticeSampleRatioTests.lean).
[Transfer local weights on the ratios to the common theta test](SpreadIndexThetaRatios.lean).
[Pay for a crossed Gram ratio](SpreadIndexGramRatios.lean) using the first weighted columns and an integral denominator.
[Use both auxiliary weights with their negative signs](SpreadIndexGammaRatios.lean) for the scalar quotient.
[Compute three matrix multipliers](SpreadIndexBasisScales.lean) and [assign the remaining allowance](SpreadIndexBasisChoice.lean) to the volume. [Pass the scalar and volume ratios through the orbit](SpreadIndexOrbitRatios.lean) to [recover the determinant tests](SpreadIndexRegularRatios.lean).
[Measure the four packet families](SpreadIndexPacketScales.lean) on [both sides of the selected basis](SpreadIndexBasisExponents.lean). [Compute all eight exponents in the ratio test](SpreadIndexComputedRatios.lean).
[Reduce the determinant test to five signed comparisons at each exceptional prime](SpreadIndexNumericRatios.lean).
[Use the original input pool](SpreadIndexPoolPrices.lean) and [the fixed reader of the regular span](SpreadIndexUniformPool.lean) for a sufficient test with four comparisons.
[Read the allowance directly from the schedule](SpreadIndexScheduledAllowance.lean) in the four exceptional-prime comparisons.
[Choose a single auxiliary multiplier](SpreadIndexGammaScale.lean) and [verify its coefficient bound](SpreadIndexGammaTests.lean) for addresses in the original list.
[Evaluate primary costs](SpreadIndexPrimaryPrices.lean) and [compute the volume denominator](SpreadIndexVolumeTests.lean) to [verify the local price schedule](SpreadIndexScheduledConstants.lean) for [both constructed ratios](SpreadIndexRegularConstants.lean).
[Bound the support of primary costs](SpreadIndexPrimaryRange.lean) and [derive both inequalities beyond the cutoff](SpreadIndexOutsideRange.lean).
[Compute the two selected block multipliers](SpreadIndexUniformPrices.lean) and [read back their determinant contribution](SpreadIndexUniformReadback.lean). [Compare the measured bases](SpreadIndexUniformBasis.lean) at the [cost of the reader](SpreadIndexUniformCosts.lean).
[Verify the local correction](SpreadIndexUniformLocal.lean) [at every prime](SpreadIndexUniformPrime.lean), [assemble the readings](SpreadIndexUniformOrbit.lean) and [derive the regular checks](SpreadIndexUniformWitness.lean) for [the ordinary Gaussian source](OrdinaryQueryUniformSource.lean).
[Compute the signed radii](SpreadIndexSignedRadii.lean) and [both scalar labels](SpreadIndexUniformQuote.lean). [Zero local correction rows](TerminalRateZeroCorrections.lean) leave [one geometric estimate](SpreadIndexUniformCaps.lean) in [the ordinary criterion](OrdinaryQueryUniformCaps.lean).
[Make both rate margins strict](TerminalRateRadii.lean) and [express all four prices by one product](TerminalRateRadiiProduct.lean).
[Apply the product test to the actual geometry](TerminalRateGeometryProduct.lean) and [install the two prices without changing the orbit](SpreadIndexRadii.lean).
[Choose the logarithm order before sampling](SpreadIndexReflectedRadii.lean), [check the reflected ordinary orbit](OrdinaryQueryRadii.lean) and [apply it at both cutoffs](OrdinaryQueryPricedCosets.lean).
[Install the radii in degree one](SpreadIndexLinearRadii.lean) and [apply the rational criterion to both requests](OrdinaryQueryLinearCosets.lean).
[Reuse the sample table at every precision](SpreadIndexLinearPool.lean) and [obtain a Gram floor from rank at mesh zero](SpreadIndexLinearGram.lean).
[Show the identity dictionary fixes the decoded packets](SpreadIndexFixedPackets.lean), [reduce the two sides to one label](SpreadIndexLinearSide.lean) and [compute the reciprocal bound on the fixed basis](SpreadIndexLinearRank.lean).
[Evaluate the norm estimate at mesh zero](SpreadIndexFixedSide.lean), [fix the product test](SpreadIndexLinearProduct.lean) and [apply both at the two ordinary requests](OrdinaryQueryFixedCosets.lean).
[Compute both squared radii](SpreadIndexComputedRadii.lean) and [reduce each query to the rank and product tests](OrdinaryQueryComputedCosets.lean). [Alternatively estimate packets before support](SpreadIndexFixedPacketsPrice.lean).
[Encode coordinate rows with two constants](SpreadIndexUnitDictionary.lean), [route the basis and auxiliary packets](SpreadIndexUnitPackets.lean) and [read the identity filling](SpreadIndexUnitFilling.lean).
[Keep the two addresses through coefficient extensions](SpreadIndexUnitCut.lean), [read the response and group](SpreadIndexUnitRead.lean), and [compute every selected coordinate](SpreadIndexUnitColumn.lean).
[Route the coordinate packets through both dictionaries](SpreadIndexUnitTable.lean) and [verify the rank of the reference table](SpreadIndexUnitRank.lean).
[Install the coordinate frame](SpreadIndexUnitFrame.lean) and [prove full rank of the resulting fixed table](SpreadIndexPaddedRank.lean).
[Reduce ordinary RH to a product comparison on each padded query](OrdinaryQueryPaddedCosets.lean).
[Read both computed fractions from the original greedy basis](SpreadIndexPaddedRadii.lean).
[Compute the auxiliary multiplier](SpreadIndexUnitScale.lean) and [bound the volume by the reader costs](SpreadIndexUnitPrices.lean).
[Cancel the unit factors](TerminalRateUnitProduct.lean) and [compare the selected Gram determinant times the volume to the ceiling](OrdinaryQueryPaddedPrice.lean).
[Cancel the jet debit on the selected columns](TerminalRateComplement.lean) and remove the floor from a lower bound on the threshold.
[Bound the selected Gram determinant before the greedy choices](SpreadIndexSelectedGram.lean).
[Use the metric and column bounds directly in the price test](OrdinaryQueryGramPrice.lean).
[Compile the measured columns into an assembly](SpreadIndexMeasuredAssembly.lean) and identify its two prices.
[Reduce its product to the measured Gram determinant and the source volume](SpreadIndexMeasuredPrice.lean).
[Use the input column maximum for the measured Gram determinant](SpreadIndexMeasuredGram.lean).
[Install the measured radii](SpreadIndexMeasuredBounds.lean) and [prove the mirror bound](SpreadIndexMeasuredControl.lean).
[Verify the measured assembly](SpreadIndexMeasuredChecks.lean) and [reduce RH to two source-volume tests](OrdinaryQueryMeasuredCosets.lean).
[Absorb the prime errors](TerminalRateClassBalance.lean) and [reduce RH to signed comparisons on the input pools](OrdinaryQueryClassPrice.lean).
[Convert the cubic allowance to an integer budget per column](TerminalRateColumnReserve.lean).
[Express the class-one comparison as a centered prime remainder](TerminalRateCenteredTest.lean).
[Pay for columns and rounding](TerminalRateColumnPayment.lean) and [charge the complementary jet gap to completion](TerminalRateGapPayment.lean).
[Isolate the remaining prime inequality](TerminalRateCenteredPayment.lean) and [pair it with a clearing bound at the two ordinary queries](OrdinaryQueryPrimeRemainder.lean).
[Bound the mean errors](TerminalRateMeanPayment.lean), [extract the necessary prime estimate](TerminalRateClassNecessary.lean) and [transfer meshes](TerminalRateClassTransfer.lean) to obtain [a scalar bound with 3/2 loss units](TerminalRateClassScalar.lean).
[Use the upper end of the prime window](TerminalRateUpperReadback.lean), [control the level error](TerminalRateLevelSlack.lean) and [charge it to the cubic allowance](TerminalRateLevelPayment.lean).
[Bound the source volume by a weighted prime sum](SpreadIndexSourceRate.lean).
[Separate the prime observation errors from the gain](SpreadIndexSourceSplit.lean).
[Bound their total by the scheduled mesh](SpreadIndexSourceMesh.lean).
[Cancel the shared all-unit sum](TerminalRatePrimeCancellation.lean) and [apply the reduced inequality to the measured chart](SpreadIndexMeasuredRate.lean).
[Test the measured product against the divisor lower bound](SpreadIndexMeasuredFloor.lean) and [do the same for the reader](SpreadIndexReaderFloor.lean).
[Certify the quadratic field](SpreadIndexQuadraticField.lean) and [both conjugate labels](SpreadIndexQuadraticPair.lean). [Track an exact root on every mesh](TerminalLatticeSourceExactLabel.lean).
[Read a Gaussian coefficient at the chosen label](SpreadIndexQuadraticReadback.lean) and [install the quadratic frame](SpreadIndexQuadraticFrame.lean).
[Use a lower bound for the reference Gram determinant](TerminalLatticeSampleGramFloor.lean) to [control the inverse and independence](SpreadIndexGramControl.lean).
[Evaluate two grids at one labelled root](TerminalLatticeSampleCompareGrid.lean) to [recover the Gram floor from an earlier rank test](TerminalLatticeSampleEarlierRank.lean).
[Derive exact rank on a separate preliminary grid](SpreadIndexPairedGrid.lean) and [use just the precision for the upper estimates](SpreadIndexTwistTarget.lean).
[Compare one polynomial response and the actual aggregate valuations](SpreadIndexAggregateTarget.lean).
[Use equal local rows and the resulting sampling schedule](SpreadIndexUniformTarget.lean).
[Specialize to the unit and compare just the residual volume](SpreadIndexResidualTarget.lean).
[Use the last lift to bound the whole schedule](SpreadIndexLastTarget.lean).
[Use the source filling and derive positive dimensions from rank](SpreadIndexSourceTarget.lean).
[Use one weighted comparison and a canonical first frame](SpreadIndexSourceWeighted.lean).
[Specify only a template and a list of short columns](SpreadIndexDictionaryTarget.lean).
[Test the templates directly and bound one finite product](SpreadIndexProductTarget.lean).
[Exclude an empty coordinate set and an empty group from full rank](TerminalReferenceGramDimensions.lean).
[Derive all four positive dimensions from the coefficient test](TerminalLatticeSampleDimensions.lean).
[Plan the first rank grid from a bounded dual](TerminalLatticeSampleDualGrid.lean) of the polynomial table at a single root.
[Read a polynomial left inverse on the stacked blocks](TerminalCrossDual.lean) and [compute a common preliminary grid for rank and conjugation](TerminalLatticeSamplePolynomialDual.lean).
[Keep rational support fixed under conjugation](SpreadIndexMirrorBasis.lean), [pair the packet addresses](SpreadIndexMirrorGrid.lean) and [install the comparison on the chosen frame](SpreadIndexMirrorControl.lean).
[Extend the mirror by the identity](SpreadIndexMirrorPrefix.lean), [verify the rational suffix](SpreadIndexMirrorSuffix.lean) and [compute the calibration from a generator](SpreadIndexMirrorCalibration.lean).
[Reserve the calibration mesh](SpreadIndexMirrorReserve.lean) and [choose a conjugating image from the split list](SpreadIndexMirrorSplit.lean).
[Transport the packet addresses](SpreadIndexMirrorAddresses.lean) and [derive the calibrated tests from the original side](SpreadIndexCalibratedAddresses.lean).
[Construct the rational field](SpreadIndexLinearField.lean), [check all conjugation distances](SpreadIndexLinearPair.lean) and [use its only label](SpreadIndexLinearFrame.lean).
[Bound the original addresses](SpreadIndexBoundedAddresses.lean), [apply the rank and field checks](OrdinaryQueryCalibratedInput.lean) and [separate the remaining estimates](SpreadIndexQuoteRemainder.lean).
[Estimate the selected basis by its column masses](SpreadIndexBasisSide.lean) and [derive both sampled sides](SpreadIndexQuoteSides.lean).
[Choose the reflected frame](OrdinaryQueryReflectedCaps.lean) and [compute its address bounds even for an empty starting list](OrdinaryQueryBoundedInput.lean).
[Pass the computed allowances to an arbitrary verified orbit](OrdinaryQueryQuotedOrbit.lean) and [apply them to the two average ranges](OrdinaryQueryAverageCaps.lean).
[Use the ordinary window for selected orbits](OrdinaryQueryCutKernel.lean) and [allow both queries to restrict their supports](OrdinaryQueryCutCaps.lean).
[Scale the filling to pay both deficits](SpreadIndexAdjustFilling.lean) and [recompute its size bound before pricing the determinant](SpreadIndexAdjustedFrame.lean).
[Keep the remaining determinant estimates on the adjusted data](SpreadIndexAdjustedPrices.lean) and [apply the transformation to a Gaussian source](OrdinaryQueryAdjustedSource.lean).
[Apply the filling and price corrections to a verified regular orbit](OrdinaryQueryAdjustedOrbit.lean) independently of the comparison model.
[Calculate the change in the auxiliary multiplier](SpreadIndexAdjustmentCost.lean) and [the exact volume divisor](SpreadIndexAdjustmentReserve.lean) from the original costs.
[Evaluate constant quotients at every mesh](TerminalLatticeSampleConstantQuotient.lean) and [reduce the two sampled scalar bounds to integer inequalities and margin gaps](SpreadIndexScalarEstimates.lean).
[Choose exact intermediate radii](TerminalLatticeSampleExactRadii.lean) and [characterize the two strict scalar bounds](SpreadIndexExactRates.lean).
[Calculate both signed logarithmic allowances](SpreadIndexScalarQuote.lean) and [derive the scalar estimates at the chosen grid](SpreadIndexPricedConstants.lean).
[Pass the character estimate to its rational real part](SpreadClassRealEnergy.lean).
[Convert the real estimate to a scaled rational correlation bound](SpreadClassRationalCorrelation.lean).
[Apply the sampled or reference Bessel character bound](SpreadSplitBesselCharacterTest.lean).
[Recover the exact integer numerator](SpreadSplitNormalizedMass.lean) and [retain the adjustable error in the reference energy](SpreadSplitCorrelationRatio.lean).
[Read the same count in rational coordinates](SpreadSplitBesselCorrelationCount.lean) and [multiply the two reference bounds](SpreadSplitBesselProductRatio.lean).
[Verify fourth-power precision at both ordinary window primes](OrdinaryQueryReferenceRatio.lean).
[Form the product of the unipotent averages](SpreadSplitBesselAverageKernel.lean), [transport the phase](SpreadSplitBesselAverageTransport.lean) and [verify stability](SpreadSplitBesselAverageStable.lean). [Read both traces at an ordinary query](OrdinaryQueryAverageKernel.lean) and [factor the correlation](SpreadSplitBesselAverageCorrelation.lean).
[Verify symmetry](SpreadSplitBesselAverageSymmetry.lean) and [sum a translated phase product](SpreadSplitBesselPhaseProduct.lean) using [the zero mean](SpreadSplitBesselPhaseMean.lean).
[Read each local phase product](SpreadSplitBesselPhaseReading.lean) and [prove that the product average squares to itself](SpreadSplitBesselAverageSquare.lean).
[Check that all nonzero coefficients are retained](SpreadSplitBesselCutSupport.lean) and deduce orthogonality of the average.
[Recover the rank, stability, axis traces and moment bound](SpreadSplitBesselCutKernel.lean) for a large enough union of retained orbits.
[Select a concrete interval of cosets](SpreadSplitBesselCosetMask.lean) of the retained subgroups.
[Construct an orthonormal basis and compute its width](SpreadSplitBesselCosetBasis.lean) for four times C cosets.
[Compute the coset count](SpreadSplitBesselCosetCount.lean) and [prove room to round by the source period](OrdinaryQueryCosetRoom.lean).
[Compute the exact width](SpreadSplitBesselCosetWidth.lean) and [round the number of groups](SpreadSplitBesselRoundedCosets.lean).
[Install the basis](OrdinaryQueryGeneratedBasis.lean), [check the selection](OrdinaryQueryCosetSelection.lean) and [match the source](OrdinaryQueryCosetSource.lean). [Reduce both RH queries to the uniform estimates on these projections](OrdinaryQueryCosetCaps.lean).
[Compute the full moment from the rank and the correlation](SpreadSplitBesselAverageMoment.lean) and [verify its bound at the ordinary query](OrdinaryQueryAverageMoment.lean).
[Bound the moment of a restriction](SpreadSplitBesselRestrictedMoment.lean) from its rank and retained fraction.
[Build the orbit from the two matrix equations](OrdinaryQueryAverageOrbit.lean) and [apply the uniform determinant checks at both RH requests](OrdinaryQueryAverageSource.lean).
[Compare the vector actions](../../ModularArithmetic/MatrixTuples/SpreadSingularCode.lean) to [equate the tests for invertibility](../../ModularArithmetic/MatrixTuples/SpreadSingularTupleValid.lean) and [identify their finite counts](../../ModularArithmetic/MatrixTuples/SpreadSingularCodeRank.lean).
[Transport translations to the survivor enumeration](../../ModularArithmetic/MatrixTuples/SpreadSingularCodeMove.lean).
[Project simultaneous conjugation to the local group](../../ModularArithmetic/MatrixTuples/SpreadSingularCodeFactor.lean).
[Assemble the orbit and determinant witness](SpreadIndexRegularWitness.lean) using the computed rank and greedy columns.
[Read a support matrix](SpreadIndexSupport.lean) stored between two other segments of the common polynomial list.
[Check one template per class](SpreadIndexSupportTemplate.lean) and [insert the measured basis on both sides](SpreadIndexSupportBasis.lean).
[Read the original first support column](SpreadIndexSupportFirst.lean) for the volume correction.
[Assemble both theta tables](SpreadIndexThetaBasis.lean) with the same stored supports and inverse weight.
[Append the selected columns to the common list](SpreadIndexThetaBasisPlaces.lean) and [use them in the orbit witness](SpreadIndexOrbitBasis.lean).
[Recover the modulus test](SpreadIndexModulus.lean) at every prime from the original field input.
[Derive the eleven-loss inequality for the same selection](SpreadIndexScalar.lean) from the source, frame, local coefficients and rate bounds.
[Combine covolume, volume and auxiliary costs](TerminalRateVolumeCancellation.lean), [recover the rate reading from their joint bound](SpreadIndexGeometry.lean), [allow a reserved schedule](SpreadIndexReservedGeometry.lean) and [use the same columns in the cutoff inequality](SpreadIndexComparison.lean).
[Use signed rows all the way to the cutoff inequality](SpreadIndexSignedGeometry.lean).
[Apply the two height estimates at the normalized level](SpreadIndexSignedHeights.lean).
[Use different signed costs for the inverses](TerminalIndexMatched.lean) and [scale a uniform allowance](TerminalIndexUniform.lean).
[Test the two computed inverse determinants](TerminalIndexSignedFactors.lean) [only where the direct test fails](SpreadIndexSignedPlaces.lean).
[Sum the index over embeddings](TerminalIndexNormTotal.lean), [combine three norms](TerminalIndexNormPrime.lean) and [obtain the signed bounds directly](TerminalIndexNormPlaces.lean).
[Generate both norm rows from the sample](TerminalIndexNormRows.lean).
[Obtain the original Gram gain from changed stacks and their joint index](TerminalIndexNormStacks.lean).
[Compare a local twist to the fixed determinant](TerminalIndexNormTwist.lean) and [derive the global place bounds](TerminalIndexNormTwistPlaces.lean).
[Prove the twisted gain using the original graph and the two mixed stacks](SpreadIndexTwistGain.lean).
[Keep the graph fixed across the prime tests](SpreadIndexTwistColumns.lean), [recover nonvanishing from the local fields](TerminalRateHeckeTwists.lean) and [use the same twists at the cutoff](SpreadIndexTwistModels.lean).
[Compute both twist factors from the local stacks](SpreadIndexComputedTwists.lean).
Use `identities_at` at a supplied prime. Positive field degree and
a nonzero corrected norm of the twist suffice for the comparisons
used by the [selected graph](OrdinaryQuerySelectedGraph.lean).
The two norm ratios still need nonvanishing proofs.
[Derive the graph price together with the rank and translation bounds](SpreadIndexOrbitRank.lean).
[Install the same greedy basis in both theta tables](SpreadIndexTwistBasis.lean).
[Compute the largest diagram allowance](SpreadIndexTwistPrice.lean) and [use the paired sample and explicit projection plane in the scalar comparison](SpreadIndexTwistTarget.lean).
[Price the selected columns from the original pool](SpreadIndexTwistPool.lean).
[Compute the common packet allowance](SpreadIndexTwistPool.lean) from the selected rank and the refined covolume budget.
[Use the exact maximum mass in the response](SpreadIndexTwistPool.lean), retaining a separate pool estimate for it.
[Bound the filling entries directly](SpreadIndexTwistPool.lean), leaving just the two packet tests in the initial comparison.
[Read the same filled polynomial at the primes and the archimedean labels](SpreadIndexResponsePolynomial.lean).
[Check the projected class bound by sampling both parts at one point](SpreadIndexResponseColumns.lean).
[Compare the response allowance at the original logarithm scale](SpreadIndexResponseBudget.lean).
[Use a single initial-block bound for the two polynomial tables](SpreadIndexPolynomialSides.lean).
[Compute the original-scale rate from the block and dual metric](SpreadIndexComputedSides.lean).
[Compare one column with the diagram before multiplying by the rank](SpreadIndexDiagramSides.lean).
[Pay for the supplemental columns from the source dimensions](SpreadIndexSupplementPrice.lean).
[Compute the two primes from the principal norm pair](SpreadIndexTwistPrimes.lean).
[Use one unit for the two global corrections](SpreadIndexUnitSample.lean).
[Extend the conjugation dictionary over the unit and the basis](SpreadIndexUnitPartners.lean).
[Read the same signed constants in the original and reflected blocks](SpreadIndexLiteralLabels.lean).
[Evaluate the group sum after both lookups](SpreadIndexLiteralSum.lean) and [read the direct columns](SpreadIndexLiteralColumns.lean).
[Bound all supplemental columns after reindexing](SpreadIndexLiteralBounds.lean).
[Pay for the original and reflected columns on one grid](SpreadIndexLiteralPair.lean).
[Reduce both tables to bounds on the selected responses](SpreadIndexSourceOrbit.lean).
[Compute the conjugate table and observation precision](SpreadIndexUnitFrameChecks.lean).
[Compute the ratios inside the sample field](TerminalRateHeckeTwistField.lean) and [supply the cyclic readings](TerminalRateHeckeSampleTwists.lean).
[Use the uncorrected Gram comparison at the cutoff](SpreadIndexNormHeights.lean).
[Compute the power and derive the scalar comparison from the model tests](SpreadIndexNormModels.lean). [Apply the empty-row multiplier at each half-rank](TerminalRateHeckeFlatInputs.lean).
[Compute the common reserve from the two primes and the norm readings](TerminalRateHeckeModelPrices.lean). [Pay the norm comparison by an integer power inequality](TerminalRateHeckeNormComparison.lean).
[Build the main rows](TerminalRateHeckeFlatRows.lean) and [check two integer comparisons per pair](TerminalRateHeckeFlatPrices.lean).
[Allow cancellation in the main norm above the prime cutoff](TerminalRateHeckeFlatPrices.lean).
[Choose the smallest admissible image bound](TerminalRateHeckeImagePrice.lean).
[Bound the scheduled image allowance](TerminalRateHeckeImageBits.lean) and [use it on the paired operators](TerminalRateHeckeImageAllowance.lean).
[Compute the level factors](TerminalRateHeckeDefect.lean) and [charge the two class contributions](TerminalRateHeckeWindowImages.lean).
[Deduce the image allowance from individual diagonal bounds](TerminalRateHeckeWindowFlags.lean).
[Test the action before restricting to coordinates](TerminalRateHeckeWindowAmbient.lean).
[Include the rank in the twist charge](TerminalRateHeckeWeightedFlags.lean) or [test the total valuation](TerminalRateHeckeWindowTotal.lean).
[Compute the paired source from orthogonality constraints](TerminalRateHeckeWindowKernel.lean).
[Construct the excluded columns by intersecting the kernels at each place](TerminalRateHeckeWindowSections.lean).
[Use row spans for both projection conditions](TerminalRateHeckeWindowRowSpan.lean).
[Compute the projection cost from two indices](TerminalRateHeckeWindowIndex.lean) in the paired scalar estimate.
[Construct the repeated test plane](TerminalRateHeckeWindowPlane.lean) and [deduce the local prices from row comparisons and norms](TerminalRateHeckePlanePrices.lean).
[Reduce the price comparison to one weighted inequality](TerminalRateHeckePlaneBalance.lean).
[Choose the smallest dyadic numerator after reserving the mesh](TerminalRateHeckeScheduledPrices.lean).
[Compute the initial comparison rows from the lifts](TerminalRateHeckeLiftPrices.lean).
[Use the logarithm of the rational multiplier directly](TerminalRateHeckeMultiplierPrices.lean).
[Keep just the valuations below the local extent](SpreadIndexTwistTarget.lean).
[Charge the exact determinants of the level diagrams](TerminalRateHeckeDeterminantPrices.lean).
[Use identity starting forms](TerminalRateHeckeCompactPrices.lean).
[Use one rational scalar per level](TerminalRateHeckeScalarPrices.lean).
[Supply the common correction as a rational number](TerminalRateHeckeRationalPrices.lean).
[Recover scalar inputs from the calibrated models](TerminalRateHeckeScalarReduction.lean).
[Compare valuations of the actual chart rows](TerminalRateHeckeAggregateInputs.lean).
[Compute the aggregate cost at the scheduled mesh](TerminalRateHeckeBareInputs.lean).
[Charge a rational norm before dividing by the degree](TerminalRateHeckeNormPricing.lean).
[Compute the minimal retained correction](TerminalRateHeckeLeastPricing.lean).
[Reduce the scheduled comparison to one rational product](TerminalRateHeckeProductClock.lean).
[Bound that product by four height contributions](TerminalRateHeckeProductFactors.lean).
[Index the bases and local tests by class](SpreadBasisTwistedLists.lean), [verify the input matrices class by class](SpreadBasisTwistedInputs.lean) and [take direct sums](SpreadBasisTwistedBlocks.lean). The resulting basis enters [the orbit selection theorem](SpreadCyclicOrbitTests.lean) through `tested_twisted`.
[Compute both inverse lists](SpreadBasisPairedInputs.lean) from a short class basis. They pass the local input tests at all primes.
[Use an identity in each colour and determinant position](SpreadBasisIdentityInputs.lean) to supply a short input list of any length.
[Compute the seed metric and unit bound](SpreadBasisSeedMetric.lean).
[Read the full seed integrally](SpreadBasisSeedReadout.lean) and [clear the source using the group order times a known denominator](OrdinaryQueryIntegralSource.lean).
[Bound the size of the simultaneous group and the grid denominator](OrdinaryQueryGridSize.lean) and [pay for their product](OrdinaryQueryIntegralRate.lean).
[Lift a basis of prescribed denominator](OrdinaryQueryIntegralOrbit.lean) from [real basis tests](OrdinaryQueryIntegralBasis.lean). [Use the integral price](OrdinaryQueryIntegralPrice.lean) and [eliminate the clearing hypothesis for the centered grid](OrdinaryQueryGridPrice.lean).
[State the row permutation matching the coset kernel to the centered grid](SpreadSplitBesselGridPermutation.lean).
[Read the original average on the phase ordering](SpreadSplitBesselPhaseBlock.lean).
[Classify an axis by middle and phase](SpreadSplitBesselGridAxis.lean), [normalize the two factors](SpreadSplitBesselGridRead.lean) and [compute the grid entry](SpreadSplitBesselGridEntry.lean).
[Prove both classifications on assembled ranks](SpreadSplitBesselGridFactor.lean).
[Pack the four-copy basis on the selected cosets](SpreadSplitBesselGridBasis.lean) and [verify the ordinary basis tests given the permutation](OrdinaryQueryGridTable.lean).
[Prove that the phase order identifies the two kernels](SpreadSplitBesselPhaseGrid.lean) and [supply all basis and denominator tests at an ordinary query](OrdinaryQueryPhaseTable.lean).
[Fix the auxiliary data](OrdinaryQueryDefaultGrid.lean) and [reduce ordinary RH to two scheduled prime comparisons](OrdinaryQueryPhaseRemainder.lean).
[Pay for the level error with 1/2000 of the loss](TerminalRatePrimeSuffices.lean) and [specialize to two signed prime comparisons](OrdinaryQuerySignedPrime.lean).
[Allow a model-dependent mesh](OrdinaryQuerySignedModels.lean) and reserve one third of a loss unit for changing precision.

Only the query at `N` is needed for the scalar estimate. The
[unconditional contour proof](OrdinaryEventualRows.lean) at `t` also applies
at `t+N`, where the cutoff is `2N`. Keeping that height and relaxing the
[horizontal bound and length floor](../Primes/Progressions/OrdinaryInvolutionUnitEndpoint.lean)
gives the second cut at the original resolution. The [scalar inequality](OrdinaryQueryScalarModels.lean)
remains open. It suffices to supply [determinant witnesses](OrdinaryQueryDeterminant.lean)
at the original cutoff in each generated model satisfying the guard. The
[scheduled level allowance](TerminalAmountReserve.lean) pays even twice
the level charge, so the [product](TerminalDeterminantProduct.lean)
gives ten loss units. [Changing the mesh](TerminalRateClassTransfer.lean)
costs at most another third in either direction. Thus either determinant
witness gives the signed estimate for every pair of observation floors.
There are also two fixed estimates with no model-dependent choice of
parameters. The [first](OrdinaryQueryScaleFree.lean) replaces the weight
logarithm by its upper bound. The [second](OrdinaryQuerySingleWindow.lean)
uses only the original left progression at two cutoffs. Either would
suffice. Both inequalities remain open.

For the second estimate the [original mesh](TerminalGainScalarClockBounds.lean)
and horizon already cover the successor of the [selected far cutoff](TerminalGainScalarCofinalClock.lean).
The [prime multiplicities](../Primes/Windows/PrimeRemainderWindowMultiplicity.lean)
bound the smoothed difference from below. The
[integer product inequality](../Primes/Windows/PrimeRemainderWindowProduct.lean)
needed for the harmonic comparison remains open.
Given that inequality, [the two mesh estimates combine](TerminalPrimeWindow.lean)
to give the required difference. Applying
[`rh_of_prime_product_at_cutoff`](OrdinaryQuerySingleWindow.lean) then yields
the ordinary RH derivation in iPRA.

The [selected cutoff](TerminalPrimeClassWindow.lean) also supports three
[conditional RH theorems](OrdinaryQueryClassWindow.lean). The class and
factorial inequalities use the same weight on all powers of each prime.
The initial segment inequality regroups the original prime product.
Each estimate would suffice in every required generated model. All three
[arithmetic estimates](../../../../../GRH-CLAIMS.md#a-prime-product-for-the-selected-progression) remain open.

For either determinant test at the original cutoff, the [remaining allowance](TerminalDeterminantSlack.lean)
lets us increase the exponent by two loss units per retained dimension
and still meet the eleven-unit scalar bound. The [product inequality at
some admissible exponent](OrdinaryQueryDeterminant.lean) remains open.

For a [corrected norm](TerminalDeterminantNormTest.lean), the same allowance
lets us set the [width equal to the retained rank](OrdinaryQueryMaximum.lean).
The norm determines the correction at every prime. It remains to supply
a scale, a nonzero rational norm, a degree and a rank satisfying
[one integer comparison](OrdinaryQueryCeilings.lean) in each generated model.
Even the original ceiling without its rounding reserve suffices.

[Budget all positive lift charges](TerminalRateHeckeBudget.lean) and [retain the signed saving in the volume comparison](TerminalRateHeckeVolume.lean).
[Round the signed chain height on the actual mesh](TerminalRateHeckeHeight.lean).
[Reduce the chain volume to one scalar and the individual lifts](TerminalRateHeckeChain.lean).
[Count the ramified ratios in both scalar estimates](TerminalRateHeckeScalarSize.lean).
[Reserve the cost of the inverse ratios](TerminalRateHeckeReserve.lean), [combine five families of terms](TerminalRateHeckeValues.lean), [read their signed price at the chosen parameters](TerminalRateHeckeInverse.lean) and [bound one lift](TerminalRateHeckeLift.lean).
[Bound both the chain scalar and the squared auxiliary scalar](TerminalRateHeckeScalars.lean).
[Use a single indexed comparison for every lift](TerminalRateHeckeFactors.lean).
[Apply the actual direction identity and sum the available reserve](TerminalRateHeckeIndexed.lean).
[Read the available mesh precision for the volume charge](TerminalRateHeckeMass.lean).
[Price all factors before changing the common multiplier](TerminalRateHeckeProduct.lean).
[Transfer to the actual chart at the scheduled precision](TerminalRateHeckeTransfer.lean).
[Derive the volume clause by a single transfer after taking the product](TerminalRateHeckePayment.lean).
[Use the same individual factors for the real bound and the prime comparisons](TerminalRateHeckeFactored.lean).
[Reserve room for a fixed comparison table](TerminalRateHeckePadding.lean) and [recover the original observation](TerminalRateHeckeReservedSample.lean).
[Pay the auxiliary scalar and the chain at a common mesh](TerminalRateHeckeGamma.lean).
[Derive both scheduled inequalities from the restricted diagrams](TerminalRateHeckeDiagrams.lean).
[Combine the two heights with the projected covolume and short norms](TerminalRateHeckeGeometry.lean).
[Accumulate the main-pair jet terms](TerminalRateHeckeJets.lean) and [bound the norm by comparison with an empty row](TerminalRateHeckeNorm.lean).
[Fund the main-pair comparison](TerminalRateHeckeNormReserve.lean) and [derive the scheduled norm estimate](TerminalRateHeckeNormSchedule.lean).
[Combine the norm and projected families at the same price](TerminalRateHeckeProjection.lean).
[Apply the inverse Gram ratios to the lift comparison](TerminalRateHeckeRatio.lean).
[Pay the remaining pairing contribution at the scheduled precision](TerminalRateHeckePairings.lean).
[Bound a common multiplier from two residue orders](TerminalRateHeckePaired.lean).
[Combine all five finite rows on the prescribed schedule](TerminalRateHeckeRatioRows.lean).
[Read the two cyclic observations](TerminalRateHeckeEvaluation.lean) and [assemble the product tests](TerminalRateHeckeRatioParts.lean).
[Supply the paired constant at the scheduled level](TerminalRateHeckeConstant.lean).
[Reserve a mesh without changing the signed rows](TerminalRateHeckeRowReserve.lean) and [pay for two dyadic bounds](TerminalRateHeckeDyadic.lean).
[Use valuations with a common clearing factor](TerminalRateHeckeSlots.lean).
[Compute the multiplier from two squared norms](TerminalRateHeckeNormInputs.lean).
[Use one schedule for all five inverse rows](TerminalRateHeckeMeasuredRows.lean).
[Read both model comparisons on the sample norm chart](TerminalRateHeckeNormModels.lean).
[Obtain both heights on this chart](TerminalRateHeckeNormHeights.lean) and [bound the empty-row clearing factor](TerminalRateHeckeFlatSize.lean).
[Allow the two norm ratios to vary with the prime](TerminalRateHeckeNormHeights.lean) while fixing the determinant used by the product formula.
[Evaluate the slots](TerminalRateHeckeMonicSlots.lean) in [a monic extension chosen at each prime](TerminalRateHeckeMonic.lean).
[Use the original sample field](TerminalRateHeckeFixedMonic.lean) or [generate the local model from a cyclic operator](TerminalRateHeckeCyclic.lean).
[Use coefficient lists of roots of unity in the cyclic slots](TerminalRateHeckeTorsion.lean).
[Test the computed quotient for each slot](TerminalRateHeckeQuotientSlots.lean).
[Share an auxiliary root of unity across the slots](TerminalRateHeckeShiftSlots.lean).
[Remove the integrality hypothesis on the roots](TerminalRateHeckeTorsion.lean) by using the periods at the two levels.
[Select the power and read the individual valuations](TerminalRateHeckeCommonPower.lean).
[Pay both height bounds with cleared algebraic valuations](TerminalRateHeckeAlgebraic.lean).
[Bound denominator primes before multiplying the factors](TerminalRateHeckeTail.lean).
[Bound the squared logarithm in the single-lift cost](TerminalRateHeckeLog.lean).
[Bound the original coset input columns](OrdinaryQueryCosetGram.lean) using the clearing multiplier and place count.
[Price the scaled columns from the clearing logarithm](OrdinaryQueryClearingPrice.lean).
[Prove positivity in the source metric](SpreadBasisSourceMetric.lean). [Construct a spanning family of short ramified columns integral in the computed frames at every prime](SpreadBasisShortSource.lean).
[Select a short basis at once for all primes](SpreadBasisSourcePivots.lean) and bound the dimension loss.
[Construct a paired source from the singleton cell](SpreadBasisSeedSource.lean) with arbitrary copy count and full cyclic width.
[Quantify over primes inside iPRA](SpreadBasisSimultaneous.lean) and [bound the rank at the scheduled level](SpreadIndexSourceBasis.lean).
[Recover the twisted rectangular measurements from each local frame](SpreadBasisFillingReadout.lean). [Identify their Gram matrix under orthogonal inputs](SpreadBasisFillingGram.lean).
[Check the actual inverse lists](SpreadBasisOrthogonalUnits.lean) and [obtain independent short integer columns](SpreadBasisIntegerReadout.lean). [Retain at least the Gaussian width at the ordinary query](OrdinaryQueryShortColumns.lean).
[Use the identity level and augmentation](SpreadIndexIntegralChecks.lean) when [the lift agrees with an integer map on the short basis](SpreadBasisIntegralLift.lean). [Construct the local lift and prove all raw prime tests](SpreadIndexReadoutLift.lean).
[Scale any rational input matrix to satisfy every raw local test](SpreadIndexScaledReadout.lean) using its restriction to the short basis.
[Construct the local lift of the ordinary Gaussian witness](OrdinaryQueryClearedSource.lean) and preserve its normalized realification.
[Discharge the source tests at both ordinary queries](OrdinaryQuerySeededSource.lean) using paired copies of the singleton cell. The global estimates remain hypotheses.
[Choose the full coordinate bases and impose the identity rows](OrdinaryQueryCoordinateSource.lean). Two translation tests now supply the measurements and the retained Gram test.
[Derive the orbit before setting determinant prices](OrdinaryQueryGlobalInputs.lean), then [install the computed prices without changing the source or the moments](OrdinaryQueryPricedSource.lean).
[Transfer the three moment tests from the original input](OrdinaryQueryAmbientSource.lean) and [apply the selected determinant prices at both requests](OrdinaryQueryAmbientPrices.lean).
[Supply both measurements and the Gram estimate](OrdinaryQueryCompressionMeasurements.lean) using one compression model and exact isometries.
[Reduce the Gaussian tests to a Gram equation, stability and two trace conditions](OrdinaryQueryCompressionTests.lean).
[Replace the two trace conditions by sums of ambient kernel entries](OrdinaryQueryCompressionTrace.lean) using [single-factor translations](SpreadSplitBesselAxisSums.lean).
[Build a regular orbit using only the compression model](OrdinaryQueryCompressionOrbit.lean) and [apply it at both requests with the adjusted prices](OrdinaryQueryCompressionSource.lean).
[Derive the three estimates from keyed approximations](OrdinaryQueryInputScans.lean) and [combine them with the common filling adjustment](OrdinaryQueryAdjustedScans.lean).
[Sum the box counts by colour and compute the explicit short basis constant](SpreadBasisSourceDegree.lean). The theorem `tested_source` in [the orbit test](SpreadCyclicOrbitTests.lean) takes one local cost bound before translations.
[The cutoff budget](OrdinaryQueryCutoffBudget.lean) pays for every residue matrix code at the two chosen primes and the factor b^40.
[The pointwise cutoff test](OrdinaryQueryPointwiseCutoff.lean) applies to any filtered enumeration of the residue matrices. Only unlisted outputs need a Hilbert–Schmidt estimate.
Its index bounds use the integral projection on the original motion matrices, before the positive corrections.
[One integral representative per enabled output](../../../Analysis/LinearAlgebra/Gram/RationalTraceScreenRepresentative.lean) suffices if its projected rows satisfy the congruence. The representative itself need not preserve the form.
[The cutoff estimate](OrdinaryQueryScreenedOrbit.lean) can be checked on the raw amplitudes via [cancellation in a separate partition](../../../Analysis/LinearAlgebra/Gram/RationalTraceScreenCutoffSource.lean). The direct screened estimate remains the default.
[Reweighting the phase samples](../../../Analysis/LinearAlgebra/Gram/RationalTraceScreenPhaseCutoff.lean) also gives the raw cutoff option in [the ordinary orbit check](OrdinaryQueryScreenedOrbit.lean). The adapted list may differ in length and motions.
[One norm comparison per term](../../../Analysis/LinearAlgebra/Gram/RationalMomentCases.lean) suffices on either mask. The table inputs no longer include any decomposition or place programs. The [local calculations](../../../Analysis/LinearAlgebra/Gram/RationalMomentOpen.lean) still imply the new inequalities.
[The mixed and diagonal masks](../../../Analysis/LinearAlgebra/Gram/RationalMomentMasks.lean) now share one cut and one norm estimate per nonzero term at an enabled output.
[Generated pair rows](../../../Analysis/LinearAlgebra/Gram/RationalMomentSelection.lean) read rank, term, minor and index from the individual cut and all four shared parameters from the query.
[Ranked entries](../../../Analysis/LinearAlgebra/Gram/RationalMomentRank.lean) combine the mixed gain with the two rank-zero inequalities. [Their trace proof](../../../Analysis/LinearAlgebra/Gram/RationalTraceMixedEntry.lean) uses the equal-link width comparison. [Calibrating the table](../../../Analysis/LinearAlgebra/Gram/RationalMomentRankTable.lean) supplies the rank condition for both terms.
[The orbit estimate](OrdinaryQueryOrbitMoments.lean) now generates both [trace tables](../../../Analysis/LinearAlgebra/Gram/RationalTraceProgramTables.lean) from the two isometries and the integral comparison data. Only one action is needed on the diagonal.
[The diagonal index](../../../Analysis/LinearAlgebra/Gram/RationalTraceMinorFactors.lean) is checked on a factor of the integral test entries. Its determinant survives the minor selection.
[A congruence on the final block](../../../Analysis/LinearAlgebra/Gram/RationalTraceRowCongruence.lean) also suffices for each diagonal term. The row calibration transports the exponent to the place count used in the query.
[The orbit calculation](OrdinaryQueryOrbitMoments.lean) uses [lift diagrams](../../../Analysis/LinearAlgebra/Gram/RationalTraceDiagramTables.lean) for both masks. The original test rows carry the diagonal congruence before the level and kernel basis changes.
[The geometric hypotheses](../../../Analysis/LinearAlgebra/Gram/RationalTraceFrameGeometry.lean) now supply the action and norm of each selected term from its volume chart. The two comparisons share field data within each row.
The discriminant calculations use [unimodularity of the last coefficient](../../../Analysis/LinearAlgebra/Gram/RationalTraceTopUnit.lean). [Tensor bases](../../../Analysis/LinearAlgebra/Gram/RationalTraceTensorPair.lean) preserve this condition.
The [two lift diagrams](../../../Analysis/LinearAlgebra/Gram/RationalTraceDiagramLifts.lean) use a field proof, an integral order with bounded dual frame and an imaginary unit. They compute the real columns and obtain positivity and the inverse trace bound from those data.
[The ordinary cyclotomic order](OrdinaryCyclotomicOrder.lean) combines all five prime-power factors, carries the imaginary unit and computes its dimension, dual-frame size and scale.
[The combined trace order](OrdinaryTraceOrder.lean) includes the quadratic factor of discriminant −9239. Its dimension is 2φ(q) and its trace metric has positive pivots and inverse diagonal at most one.
[The field condition](OrdinaryTraceField.lean) is equivalent to excluding nontrivial regular idempotents for the combined tables.
[Reduction at the next prime](OrdinaryTraceReduction.lean) rules out nonzero square-zero regular matrices modulo each of the five conductor primes in the smaller factor.
[The binary residue](OrdinaryTraceCycles.lean) is proved for every pair of exponents. The field and order proofs then reduce to four odd cycles.
[The ordinary trace tables](OrdinaryTraceRealization.lean) form a field and supply the marked order data for every pair of exponents.
[At the ordinary level](OrdinaryTraceLevel.lean) the dimension equals twice the full place count. Both choices of row have the required order data when the row count matches.
[The common trace metric](OrdinaryTraceMetric.lean) supplies symmetry, positive pivots and integrality for both frame lists in [the orbit estimate](OrdinaryQueryOrbitMoments.lean).
[Its determinant magnitude](OrdinaryTraceDiscriminant.lean) is an exact square for all ordinary conductors.
[Both scans](OrdinaryQueryOrbitMoments.lean) compute the scale from that exact root for each row. The frame checks compare the two integral volumes directly with the appropriate discriminant powers.
The same calculation assigns each side the index of the opposite cut. This supplies the common clearing product and its positivity from the lift volumes.
[The orbit estimate](OrdinaryQueryOrbitMoments.lean) stores this order once per scan. Both conditions on retained pairs now take only the lattice data and the respective comparison.
For mixed pairs, [the orbit calculation](OrdinaryQueryOrbitMoments.lean) accepts weighted, selected, rank-based or [search-based sections](../../../Analysis/LinearAlgebra/Gram/RationalTraceMixedSections.lean). Both rank modes compute the two sections and actions. [The search](../../../Analysis/LinearAlgebra/Gram/RationalTraceSearchRows.lean) checks the ranks against the first dependent prefixes at every retained pair and proves determinant nonvanishing using [one scalar character test per position](../../../Analysis/LinearAlgebra/Gram/RationalTraceCharacterTests.lean) in the shared case. The [sign variant](../../../Analysis/LinearAlgebra/Gram/RationalTraceSignRows.lean) obtains those tests from cancellation on each of the two contributing matrices. The pair filter supplies both nonvanishing proofs. Each side requires cancellation only at [the first failing position](../../../Analysis/LinearAlgebra/Matrices/RationalFlagProbeSearch.lean), if any.
[The term formula](../../../Analysis/LinearAlgebra/Gram/RationalTraceRankCell.lean) is independent of rank. [Shared cells](../../../Analysis/LinearAlgebra/Gram/RationalTraceSharedCell.lean) derive vanishing from the last image test and reuse it in the equal-action comparison.
[The mixed scan](OrdinaryQueryOrbitMoments.lean) builds its integral ambient lattice from the positive rank, the number of hyperbolic pairs, the field degree and N.
[The selected prime](OrdinaryQuerySimilarity.lean) supplies a trace similarity by multiplication by x + yi in the ordinary order. Both motions use the four chart matrices computed from this similarity.
The mixed scan uses [one chart per pair](../../../Analysis/LinearAlgebra/Gram/RationalTraceDiagramCommonRows.lean). Its two motions determine both correction matrices.
[The mixed pair calculation](../../../Analysis/LinearAlgebra/Gram/RationalTraceMotionPair.lean) now derives the trace metric, transition equation, kernel and image matrices, and integral preimages from two transported lifts.
[Diagonal pairs](../../../Analysis/LinearAlgebra/Gram/RationalTraceDiagonalCharts.lean) compute their lift columns separately for the same action.
The [computed diagonal chart](../../../Analysis/LinearAlgebra/Gram/RationalTraceLatticeDiagonal.lean) uses the same level similarity as the mixed calculation. Each pair has its own transport and two lift matrices.
[Both scans](OrdinaryQueryOrbitMoments.lean) adjoin the integral generator coordinates. The rank bounds on the standard images give the level comparisons, and the diagonal index tests still apply to the original rows.
[Both ordinary transitions](OrdinaryQueryOrbitMoments.lean) are computed from the frame sections. The selected scan proves the projected rank bounds from the full width or the reverse shared tail.
Both scans compute [admissible widths](../../../Analysis/LinearAlgebra/Gram/RationalTraceWidth.lean) before the column split. This proves the local upper bound on the rank of the first block.
The selection step uses the two size estimates per row, the equal-link flags and the locations of contributing pairs.
[Compute both tables and their decoders](OrdinaryQueryFrameLists.lean) from the actual masks. The row tests use counts of individual terms over a reference lattice and mark.
Matching lifts are moved to one selected representative by [explicit transformations](../../../Analysis/LinearAlgebra/Gram/RationalFrameMotionAction.lean) of the split metric.
Their [projected difference](../../../Analysis/LinearAlgebra/Gram/RationalFrameDivisibility.lean) is a scalar multiple of a computed integral matrix.
The padding and shortness tests now give a [second transformation](../../../Analysis/LinearAlgebra/Gram/RationalFrameRealignment.lean) fixing the reference and matching the complement projections.
A [second representative](../../../Analysis/LinearAlgebra/Gram/RationalFrameSecondAnchor.lean) makes the two normalizations depend on each row alone. The third residue then supplies a [central transformation matching all blocks](../../../Analysis/LinearAlgebra/Gram/RationalFrameMeeting.lean) under the remaining geometry tests.
The [product coordinates](../../../Analysis/LinearAlgebra/Gram/RationalFrameDecoder.lean) and common representative now determine both lower and middle blocks in each pair count.
The fifth label selects the origin for the [upper coordinates](../../../Analysis/LinearAlgebra/Gram/RationalFrameMarkedData.lean). Both counts derive the rank split and upper difference from these coordinates.
[Unital extensions](../../../Analysis/LinearAlgebra/Gram/RationalFrameExtension.lean) now supply the individual restrictions, with the pairwise equality of forms deduced from the common Gram target.
[Frame-set separation](../../../Analysis/LinearAlgebra/Gram/RationalFrameOrbitPair.lean) is now tested on two level shears applied to the original columns.
The [first normalization](../../../Analysis/LinearAlgebra/Gram/RationalFrameLattices.lean) derives the second row's target equation from its own readings and the shared lower block.
Each retained row checks alignment with its own first representative. [Transitivity](../../../Analysis/LinearAlgebra/Gram/RationalFrameAnchorAlignment.lean) supplies all the coordinate comparisons of two rows with that representative.
Both masks now derive frame separation from [representative choices](../../../Analysis/LinearAlgebra/Matrices/RationalPairFrameSelection.lean). These require the individual lifts, residue decoding and order comparisons for the marked lattices and double cosets.
The comparisons now follow from [six bounded searches per retained term](../../../Analysis/LinearAlgebra/Gram/RationalFrameKeyedSelection.lean) using the same lift program in both positions. The row checks and geometric conditions still require proofs for the actual tables.
The [block action tests](../../../Analysis/LinearAlgebra/Gram/RationalSplitActionMoves.lean) imply scalar compatibility for both matrix products. They use the computed restrictions of the ambient action.
Both masks now use [individual lift data](../../../Analysis/LinearAlgebra/Gram/RationalFrameSingleLift.lean) and a single common reference for the whole list. [Pairwise geometry](../../../Analysis/LinearAlgebra/Gram/RationalFrameCommonGeometry.lean) follows from the two rows. The minimum predicates still search the retained list.
[Frame choices](../../../Analysis/LinearAlgebra/Matrices/RationalPairFrameSelection.lean) now supply one chart and a matrix representative. The [chart tests](../../../Analysis/LinearAlgebra/Gram/RationalFrameKeyedChart.lean) construct the common and lifted scalar actions for both masks.
Each [representative](../../../Analysis/LinearAlgebra/Gram/RationalScalarModelData.lean) supplies just its class index and matrix. Its reduction is read from the residue of the image columns. The level increment is computed entry by entry.
The [decoder](../../../Analysis/LinearAlgebra/Gram/RationalFrameMatchedKeys.lean) searches the retained list by full matrix residue. The [residue comparison](../../../Analysis/LinearAlgebra/Gram/RationalFrameResidueScores.lean) is restricted to exact equality of transformed frames under allowed moves. The other four searches compare the classes and the terms.
[keyed_iff_comparisons](../../../Analysis/LinearAlgebra/Gram/RationalFrameKeyedList.lean) permits separate proofs of the individual geometry, agreement of labels on exact collisions and the representative order bounds.
[Marked lists](../../../Analysis/LinearAlgebra/Matrices/RationalPairFrameMarks.lean) supply the collision agreement and the strict mark bound for both masks. Each pair row uses two fixed source codes. The modular stabilizer count bounds the mark. The individual geometry, consistency of the marks with the retained terms, order comparisons and cost inequalities remain to be proved for the actual charts.
[FrameProgram.marked_of_checks](../../../Analysis/LinearAlgebra/Matrices/RationalPairListProgram.lean) supplies either marked-list premise from an indexed source form, row geometry, order checks and the computed frame filter. [FrameProgram.ofTerms](../../../Analysis/LinearAlgebra/Matrices/RationalPairTermLabels.lean) computes the projection and marks using a reference index per term.
[The term table reduction](../../../Analysis/LinearAlgebra/Matrices/RationalPairTermSelection.lean) is used by both masks. For each nonzero amplitude check row support and a lift at the output residue. The metric must be block diagonal. These conditions supply both term memberships and agreement of the marks. The reference projection, list geometry and order tests are still required. Both masks share the maximum of their computed label ranges. The cost inequalities still need proof at this size. A [uniform chart estimate](../../../Analysis/LinearAlgebra/Matrices/RationalPairChartRange.lean) is one way to control it.
[Bound the rank and the place count](OrdinaryQueryFrameBase.lean) by the selected base, so short columns and residue lists suffice for both row tests.
The three residue lists are computed from [lattices and columns](../../../Analysis/LinearAlgebra/Gram/RationalFrameLattices.lean).
The [signed minor estimate](OrdinaryQueryMinorMixture.lean) uses the rank and coordinate bounds at the same query.
[Compare the diagonal and identity amounts](OrdinaryQueryMomentSpace.lean) and [apply the gauge split](OrdinaryQueryPairSize.lean) to get the two size tests from one set of data.

## The theta root in coefficient coordinates

The [raw presentation](TerminalNullCouplingTwistPower.lean) keeps the
actual determinant packet. It supplies the [basis laws](TerminalNullCouplingMonicBasis.lean),
[binomial parameter](TerminalNullCouplingBinomialRoot.lean) and
[division of imprimitive powers](TerminalNullCouplingVectorQuotient.lean).
The [coefficient instances](TerminalNullCouplingThetaCoefficients.lean)
give [distributivity](TerminalNullCouplingThetaDistribute.lean),
[zero products](TerminalNullCouplingThetaZeroProduct.lean),
[modular laws](TerminalNullCouplingThetaFrobenius.lean),
[packed multiplication](TerminalNullCouplingThetaMonicProjection.lean)
and [projection maps](TerminalNullCouplingThetaProjectHom.lean).
For another presentation of the same relation, compare the operations
by [`mul_eq` and `power_eq`](../../../Algebra/FiniteAlgebra/Monic/MonicPresentation.lean).

The theta construction uses [decoding](TerminalNullPackDecode.lean),
[addition](TerminalNullPackSum.lean) and [equality of packed coordinates](TerminalNullCouplingThetaPackEquality.lean).
[Identify the searched relation](TerminalNullCouplingThetaFieldEvaluation.lean),
then specialize the [field code](TerminalNullCouplingThetaFieldCode.lean),
[separation](TerminalNullCouplingThetaFieldSeparation.lean) and
[root](TerminalNullCouplingThetaFieldRoot.lean) from
[the general construction](../../../Algebra/FiniteSeries/WordFieldRoot.lean).

## Prime factors of the cyclotomic tensor

The [degree ratio](SpreadNeighborTraceClassFactorStep.lean) uses the
[prime-power updates](../../ArithmeticFunctions/Factorization/PrimePowerSteps.lean).
The [trace product](SpreadNeighborTraceClassUnitSieve.lean) applies the
[prime-power formula](../../ArithmeticFunctions/Ramanujan/PrimePowerValue.lean)
to identify the two signs of the Ramanujan sum.

## Cyclotomic rows at the selected level

The [discriminant rows](CyclotomicRowsDivisorLevel.lean) use the
[cyclotomic polynomial programs](../../../Analysis/Polynomials/README.md).
The [computed degree](../../../Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicExactDegree.lean)
comes from list lengths. The [level argument](CyclotomicExactLevel.lean)
uses an additional exactness hypothesis.

## Integral coordinates and congruences

The [lattice coordinates](SpreadNeighborIntegral.lean) use the
[signed integer reading](../../../Analysis/RationalArithmetic/Embeddings/GaussianNumeratorReading.lean).
To pass a sum of products to natural residues use
[`multiply` and `total`](../../../Analysis/RationalArithmetic/Embeddings/GaussianIntegralResidue.lean).
The arithmetic modules retain their original namespaces.

## Reducing powers for the cyclotomic block

The [metric calculation](../../../AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/ReductionMeasure.lean)
uses [integrality of the power matrix](../../../Analysis/Polynomials/SpecialPolynomials/Cyclotomic/PowerReductionIntegral.lean).
The [generator estimate](../../../Analysis/Polynomials/SpecialPolynomials/Cyclotomic/ReductionEstimate.lean)
uses the [companion recurrence](../../../Analysis/Polynomials/SpecialPolynomials/Cyclotomic/PowerReduction.lean).

## From the shifted estimate to the trace product

The [exact shifted trace](../../ArithmeticFunctions/Ramanujan/ReductionTrace.lean)
uses a [canonical equality test](../../../Analysis/RationalArithmetic/OrderBounds/SlackRemoval/GaussianCanonicalEquality.lean).
The [matrix product](../../../AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/ReductionProduct.lean)
uses the [arithmetic reconstruction](../../ArithmeticFunctions/Ramanujan/ReductionReadout.lean).

## Evaluating the reduced power columns

The [column calculation](../../ArithmeticFunctions/Ramanujan/ReductionPower.lean)
combines [signed reconstruction](../../ArithmeticFunctions/Ramanujan/ReductionReadout.lean)
with the [power test](../../ArithmeticFunctions/Ramanujan/PowerRelation.lean).
It recovers `W^j` for every `j < D` at positive prime-power precision
when the powers are separated and the prime does not divide `D`.

## Evaluating cyclotomic products

At positive prime power precision with `p ∤ D`, use the
[separated root calculations](../../../Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicRootEvaluation.lean).
For even `D ≥ 2` the product remainder of integral rows evaluates
multiplicatively. For any `D ≥ 3` the column at `φ(D)` determines
a packed relation and evaluation homomorphism.

## Quadratic coefficient rows

The [exact product tables](../../../Analysis/Polynomials/SpecialPolynomials/Cyclotomic/QuadraticProductRows.lean)
encode the coefficients in the basis `1, B` with `B² = −d`.
[Compare their observations](TerminalVacuumQuadraticProductRows.lean)
or [include the extra linear term](SpreadNeighborTraceClassOrderIntegral.lean)
for the quadratic order with `B² = B − 2310`.

## Multiplication in the blocks of the lifted basis

[SpreadNeighborTraceClassBlockProduct](SpreadNeighborTraceClassBlockProduct.lean)
derives the power readings at each reduced residue label. For integral
pairs and `X² + δ` rootless modulo `p`, `opposite_block_mul` preserves
the stored quadratic product in each selected block at positive
prime power precision under the dyadic and coprimality assumptions.

## Projecting quadratic coefficient tables

[Column projection](../../../Analysis/Polynomials/Representation/RationalComponentRows.lean)
extracts the constant from column one and the basis coefficient
from column zero. The [relative phase estimate](TerminalVacuumQuadraticSourceRows.lean)
uses both columns in the original row order.

## Conjugate evaluations

[SpreadNeighborTraceClassConjugateProduct](SpreadNeighborTraceClassConjugateProduct.lean)
uses the trace calculation at the inverse root. Under the same
arithmetic hypotheses as the [block product](SpreadNeighborTraceClassBlockProduct.lean),
multiplication holds for conjugate evaluations at every reduced label.

## Lifted theta forms

[Compute the Fourier rows](TerminalNullCouplingThetaTowerLiftedForms.lean)
at precision `2d` with Frobenius exponent `c`. This supplies the
`liftedForms` input to the [matched row comparison](TerminalNullCouplingThetaTowerMatchedJet.lean).
The correction and curve series still require separate proofs.

## Fourier tower data

[Choose the tower dimensions and scalar inverse](TerminalNullCouplingThetaTowerFrameData.lean)
for positive degree using the scale equations, `I ≤ D`, `c ≥ 2`
and `p ∤ u`. At degree zero the denominator bound suffices for
comparison when `p` is prime and `D ≥ 1`.

## Fourier jet comparison

[Use the specified Fourier frame](TerminalNullCouplingThetaTowerFrameJet.lean)
with entry scale `(Hk)⁻¹` and weight `Hk²` under the branch, scale,
divisibility and unit conditions. The scalar comparison requires
the denominator bound in every degree. Only positive degrees
require the curve tests and the top coefficient identity for each word.

## The inert prime quadratic

[Exclude roots of the twist quadratic](TerminalNullPrimeStageInert.lean)
at an active prime distinct from the twist under the readiness and
modulus conditions. This supplies the rootlessness hypothesis for
the tower construction.

## Curve cutoff for a prime stage

[Use label one to bound the stage degree](TerminalNullPrimeStageDegreeFloor.lean)
and [choose the cutoff from the source](TerminalNullPrimeStageCurveLast.lean).
Readiness and primality give `far ≤ p^(stageLast + 1)` before stage
validity. Passing to the trace degree requires the rank, shift and
table conditions.

## Validity at the trace cutoff

[Set the cutoff to the last digit of the trace degree](TerminalNullPrimeStageAtTrace.lean).
For a valid stage with `D ≥ 2`, bounded columns and exact counts
preserve validity after this change.

## Pricing at the trace cutoff

[Choose a cutoff](TerminalNullCofinalStageCutoff.lean) for the
[stage cases](TerminalNullCofinalStageCases.lean),
[unmarked bounds](TerminalNullCofinalEarlyThreshold.lean) and
[fixed lift estimate](TerminalNullCofinalFixedStage.lean).
[Read and price each factor](TerminalNullCofinalRowReading.lean)
at its own trace cutoff. The filling, word, finite source and
factor identity remain inputs.

## Fourier comparison at the trace cutoff

[Apply the comparison to a plain or marked stage](TerminalNullPrimeStageFrame.lean).
For an odd twist, validity at the trace cutoff supplies the branch
guard. The field and unit conditions, the denominator estimate and
the positive degree tests for the curve and top coefficient remain
inputs.

## Extension degrees for the row comparisons

[Choose the degree by route](TerminalNullCofinalExtension.lean).
The auxiliary and marked degrees agree at a short hit. At the twist,
the [progression modulo sixteen](TerminalNullRamifiedCollision.lean)
justifies using the opposite order. The other routes also supply
rootlessness of the twist quadratic.

## Selecting a stage for a lift

[Select the stage and correction](TerminalNullCofinalSelectedStage.lean)
by route. Given the active data, route and lift conditions, bounded
columns and exact counts give validity at the trace cutoff. Only
the marked route uses the orbit correction.

## Reading one factor from the Fourier tests

[Construct the factor reading](TerminalNullCofinalFrameReading.lean)
using the selected stage and the extension degree for the route.
The Fourier comparison supplies the finite source via the local source.
The filling, fitting word, units, coefficient estimates and identity
for the corrected entry remain inputs. In positive degree include
the curve and top coefficient tests.

## Rescaling the product at three

[Compare the fixed table at three](TerminalNullCouplingThetaThreeFixedProduct.lean)
using the [general curve product identities](../../../Algebra/DividedPowers/TranslatedCurveProduct.lean).
Each coefficient of degree `4j` gains one factor `28^j`.

## Curve tests for the Fourier frame

[Compute the correction from the functional equations](TerminalNullCouplingThetaFrameFunctional.lean)
and [evaluate it in the tower](TerminalNullCouplingThetaFrameParameter.lean).
The ramified series test stays in the weighted algebra. For an inert
prime, [transport the inverse norm and twist](TerminalNullCouplingThetaTowerInertTest.lean)
along a coefficient map taking the parameter to the tower parameter.

## Inert twist in the translated extension

[Supply the inert parameter test](TerminalNullCouplingThetaInertFrameParameter.lean)
from an integral twist in degree `2D` at precision `2d`. The test uses
an odd prime, positive degree, an even field degree, a unit scalar
and a quadratic without roots in the prime field.

## A single Fourier coefficient test

[Compare the cleared coefficient](TerminalNullCouplingThetaTowerFrameAgreement.lean)
with the lifted product at precision `2d`. For the
[selected stage](TerminalNullCofinalFrameAgreement.lean) the trace
degree is positive, so this test gives both integrality and the top
coefficient identity. The curve test and the exact rational identity
for the corrected entry remain inputs.

## Fourier correction from logarithms

[Use the slope tests and projected logarithm](TerminalNullCouplingThetaFrameLog.lean)
to compute the correction. The [inert case](TerminalNullCouplingThetaInertSymmetryLog.lean)
uses a coordinate symmetry and the derivative test when `d ≥ p²`.
The [ramified case](TerminalNullCouplingThetaRamifiedFrameLog.lean)
uses twice the projected coefficient. Both require the respective
twist equations.

## A local logarithm for each prime branch

[Check the packet, twist and logarithm](TerminalNullCouplingThetaLocalLog.lean)
in the parameter algebra. The [factor criterion](TerminalNullCofinalLocalLog.lean)
derives the parameter unit and frame correction. The scale unit,
filling and word tests, scalar or projected comparisons and
corrected entry identity remain inputs.

## Inert twist and logarithm

[Derive the twist and logarithm together](TerminalNullCouplingThetaInertSymmetryTwist.lean)
from the coordinate symmetry, the derivative test when `p² ≤ d`
and the normalized denominator test. The linear coefficient of the
denominator must come from the base algebra.

## Inert denominator over the base

[Test the denominator](TerminalNullCouplingThetaInertBaseTwist.lean)
over the parameter algebra with squared speed `−δ`. The normalized
constant term and linear coefficient pass to the extension. This
version takes the coordinate symmetry and the derivative test when
`p² ≤ d`. The [longer test](TerminalNullCouplingThetaInertDenominator.lean)
supplies both at the selected scalar.

## Projecting a jet to one coordinate

[Multiply by a fixed cofactor and take one coordinate](TerminalNullCouplingCoordinateSource.lean)
for every word of a degree, with a common denominator prime to `p`.
[Read the normalized jet](TerminalNullCouplingThetaProjectedSource.lean)
under the tower and scale conditions. Supply the rational agreements
for that projection. Other coordinates can remain nonzero.

## Tower witnesses and coefficient readings

[Obtain the projection and cleared product](TerminalNullCouplingThetaTowerFactorJet.lean)
before choosing the final reading. [Use the block identity](TerminalNullCouplingThetaTowerRescaledJet.lean)
with the scaled integrality bound for the scalar comparison, or
[read one common projection](TerminalNullCouplingThetaProjectedSource.lean)
at positive degree with the network, scale and agreement hypotheses.

## Sharing the tower source across curve tests

Start with [computed factors](TerminalNullCouplingThetaTowerComputedJet.lean),
[Euler tests](TerminalNullCouplingThetaTowerEulerJet.lean),
[matrix forms](TerminalNullCouplingThetaTowerMatrixJet.lean) or
[matched forms](TerminalNullCouplingThetaTowerMatchedJet.lean).
Each supplies the residual product and projection under its own
curve conditions and the tower hypotheses in positive degree.
The final scalar or coordinate reading remains separate.

## Projected Fourier frame

[Read the same Fourier product](TerminalNullCouplingThetaTowerFrameJet.lean)
in positive degree using one cofactor, one coordinate and a common
positive denominator prime to `p`. With the frame guards and curve
tests, [the projected reading](TerminalNullCouplingThetaProjectedSource.lean)
gives a finite source when the agreements hold for every word.

## Scalar or projected coefficients for a factor

[Choose the comparison for the whole degree](TerminalNullCofinalLocalLog.lean).
Give scalar agreements at all words or fix a cofactor, a coordinate
and a positive denominator prime to `p` for every
[projected reading](TerminalNullCouplingThetaTowerFrameJet.lean).
Both choices use the same local logarithm and require the exact
corrected entry identity.

## From trace agreement to a projected reading

[Use one weight for all words](TerminalNullCofinalTrace.lean) at a
positive degree. The trace criterion requires agreement with the
prescribed rational coefficients for every word. This simultaneous
agreement remains to be proved, even after choosing a trace-dual weight.

## Sampled factors of a lift product

[Certify each actual factor](TerminalNullCofinalLiftProduct.lean)
by agreement with a corrected reading at the signed route threshold.
An exact reading works as its own sample. The summand still requires
the exact product identity and the prescribed coefficient.

## One comparison on a transformed sample row

[Compute rational frame samples](TerminalNullCofinalTraceSamples.lean)
with one trace weight for the degree. The word agreements hold by
construction. [Supply one sampled factor](TerminalNullCofinalTraceFloor.lean)
for the lift product by proving agreement after the row change
and any orbit correction at the signed route target. The filling,
word, unit and local logarithm conditions still apply.

## A local correction in the ramified case

[Choose a quarter of the horizontal derivative](TerminalNullCouplingThetaRamifiedSample.lean)
modulo the odd prime `p`. For `d ≥ 1` and `p ∤ b`, the scalar curve
action gives a local logarithm with correction `h = X^(p−1) A` for
this quarter `A`. The action for the intended point and agreement
with the prescribed rational correction remain open.

[Derive this local logarithm from one quadratic action test](TerminalNullCouplingThetaQuadraticSample.lean)
through degree `d+t` modulo `p^(2d+t)` with `t = 2p²+2p`. This
supplies the scalar action at the projected parameter. The test for
the intended point and comparison with the prescribed rational
parameter and correction remain open.

## Inert leading row from the sample symmetry

[Derive the twist and logarithm at the selected scalar](TerminalNullCouplingThetaInertSample.lean)
from the symmetry and the normalized theta test with linear term
from the base. The symmetry gives the required leading row whenever
`p² ≤ d`. Shorter samples have no such condition.

## Inert logarithm from a base denominator

For an odd prime `p`, `d ≥ 1` and `Y² + δ` rootless modulo `p`,
[derive the twist and logarithm](TerminalNullCouplingThetaInertDenominator.lean)
from `P(0) = 1` and the horizontal theta formula at length `d+2`
modulo `p^(2d)`. The symmetry and leading row follow internally.
[Use the local logarithm in `theory M x`](TerminalNullCouplingThetaInertSampleLog.lean)
with `h = −p δ⁻¹ P′(0)/2`. The longer identity and comparison with
the prescribed rational row remain to be supplied.

## A common functional on shifted entries

[Use a modular linear functional](TerminalNullCofinalFunctional.lean)
on the products after multiplication by the degree factor and
`X^(D−1)`. A single weight reads the whole degree at the top
coordinate if the same functional gives the prescribed agreement
for every word with one positive denominator prime to `p`.

## Column counts and directed fees

[`column_reads`](TerminalNullChoiceColumns.lean) computes the unmarked
singletons and both totals for higher columns. With these counts at
the two ends of an edge, [`deduction_gain_balance`](TerminalNullChoiceGain.lean)
separates the correction terms from the saving due to marks. See
[the exact formula](../../../../../GRH-CLAIMS.md#the-deduction-for-two-rows-of-one-lift).
The selector construction below realizes these multiplicities.

[`site_pair`](TerminalNullIncidencePair.lean) matches the outgoing
slot at the source with the incoming slot at the destination.
[`both_ends`](TerminalNullGradeBudgetEnvelope.lean) shows that a mark
at either end gives a positive neighbor count at the other. For a
nonempty family that exchanges two label tables, see
[the exact support formula](../../../../../GRH-CLAIMS.md#exchanging-two-labels-along-every-permutation).

[`incidence_sum`](TerminalNullIncidenceSum.lean) adds outgoing and
incoming prices. It uses the [place permutation](../../../Foundations/PermutationTableSums.lean)
to count both contributions at the source of each directed edge.
See [the place and exponent sums](../../../../../GRH-CLAIMS.md#summing-over-places-and-exponents).

[The site gain](TerminalNullChoicePrimeGain.lean) combines the long
order with the weighted ordinary row on one factorial scale. Sum over
[reduced residue labels](TerminalNullChoiceSiteSum.lean), choose a
[supported exponent list](TerminalNullChoiceGainStride.lean) and
[sum by columns](TerminalNullChoiceGainColumns.lean). The [collision
test](TerminalNullChoiceCollision.lean) records when class one survives
at both ends. See [the original gain formula](../../../../../GRH-CLAIMS.md#reading-the-original-gain-from-the-two-place-weights).

At exponent zero, [opposite labels](TerminalNullChoiceZero.lean)
bound each deduction. The [computed source](TerminalNullZeroCofinal.lean)
gives the exclusions. [Sum over sites](TerminalNullZeroColumn.lean)
using the [stage counts](TerminalNullZeroColumnTable.lean) and the
[actual unit labels](TerminalNullZeroColumnUnits.lean), then
[separate this fee](TerminalNullFeeSplit.lean) from the positive sum.

For the positive exponents, identify [the routed partner](TerminalNullPartnerRoute.lean)
and [clear the gain and fee](TerminalNullDirectedGain.lean).
[Factorial weights](TerminalNullDirectedCredit.lean) give
[separate sums](TerminalNullDirectedCredits.lean) for the saving
and the surcharge. The [matrix inequality](TerminalNullDirectedBound.lean)
retains both. See [the hypotheses and bounds](../../../../../GRH-CLAIMS.md#the-zero-column-and-the-positive-fees).

## Signed row scaling at one prime

If `A^F B = B Y` with `B` of full rank, [cancel its determinant](TerminalLocalLattice.lean).
For `det A ≠ 0`, if [scaling row `i` by `p^(−Dᵢ)`](../../../Analysis/LinearAlgebra/Matrices/RationalPrimeDiagonal.lean)
makes `Y` integral at `p`, [`sound`](TerminalLocalProfile.lean)
gives `Σᵢ Dᵢ ≤ F vₚ(det A)`. See
[the product formula and local hypotheses](../../../../../GRH-CLAIMS.md#signed-row-scaling-at-one-prime).

## The prime valuation for one lift

[Count the boxes and higher columns](TerminalNullStageTotals.lean)
separately. Their [sum](TerminalNullStageHeightSplit.lean) enters the
directed fee bound. Only the box count must fit the degree. Use the
[positive-gap rates](TerminalNullPrimeRates.lean) to obtain a
[signed selector bound](TerminalNullPrimeSelector.lean) for the
[inert and ramified branches](TerminalNullPrimeSelectorCases.lean).
The [branch](TerminalNullCouplingThetaCurveBranch.lean) fixes the same
gaps for the curve equations. [`PrimeStage.selector`](TerminalNullPrimeStage.lean)
compares two ceilings after subtracting the fees. See
[the signed formula](../../../../../GRH-CLAIMS.md#a-signed-valuation-bound-for-one-prime-stage).

[Compute the degree](TerminalNullGradeBudgetBoxTotals.lean) by summing
heights with multiplicities. [Larger counts](TerminalNullGradeBudgetStageDegree.lean)
give a lower bound, and [exact counts](TerminalNullSiteCanonicalDegree.lean)
recover both the degree and the full table. [`selector_rows`](TerminalNullSiteHistogram.lean)
constructs such columns with identity labels. For any matching bounded
selectors, [`price_at_records`](TerminalNullPrimeStageNetwork.lean)
uses the counts on the same network as the prime calculation.

[`comparison_product`](TerminalNullPrimeStageProduct.lean) gives the
valuation bound on an entry of the changed row times a rational factor.
It assumes a fitting word, a bound on the filling charges and a
[finite source](TerminalNullCouplingFiniteSource.lean) for the actual
coefficient function. See
[the source conditions](../../../../../GRH-CLAIMS.md#from-a-histogram-to-a-bound-on-a-recorded-product).

For the [projected coordinate tables](TerminalNullVectorGridRepresentatives.lean),
[evaluate the weighted polynomial](../../../Algebra/PolynomialWords/PowerGridFubini.lean)
by evaluating each row at the same point before summing. The source
and slot values at that point still need to agree at the required precision.

[Bound the box total](TerminalNullPrimeStageVolume.lean) by the square
of the weight base. With the rank as the slot bound and the exact
histogram, [`slots_and_denominator`](TerminalNullPrimeStageSlots.lean)
bounds the slot cost and denominator allowance after scaling by `p L`.
See [the size conditions and estimate](../../../../../GRH-CLAIMS.md#the-slot-cost-and-the-common-denominator).

[A marked site in class one](TerminalNullMarkedSaving.lean) saves
at least the first multiplicity times `N!` times the complementary
weight when `p ≤ N`. [Sum these savings](TerminalNullMarkedSavingSum.lean)
at exponent one. The [offset charge](TerminalNullSurchargeBound.lean)
uses the strict cutoff `p^e < N`, leaving a [collision sum](TerminalNullSurchargeSum.lean)
on pairs of unmarked sites in class one. With a bound on that sum,
[`counted_lower_le`](TerminalNullPrimeStageBudget.lean) gives a lower
bound after rounding and deducting the same costs. See
[the count formulas](../../../../../GRH-CLAIMS.md#counting-marked-sites-and-active-powers).

The [exact stage totals](TerminalNullStageMass.lean) count class-one
units and selected unit labels separately. The
[marked and unmarked counts](TerminalNullCollisionCounts.lean)
partition the first count. [Bound the collision sum](TerminalNullCollisionCap.lean)
by the unmarked count times a weighted sum over eligible powers.
For a valid stage with `q ≥ 2` and `q ∣ D`,
[`geometric_lower`](TerminalNullPrimeStageCharge.lean) replaces the
pair sum by a bound inside the signed ceiling. See
[the exact counts](../../../../../GRH-CLAIMS.md#exact-stage-totals-from-two-residue-counts)
and [the geometric estimate](../../../../../GRH-CLAIMS.md#a-geometric-bound-on-the-collision-charge).

## Distinct row labels in the target columns

For a nonzero entry of the changed row,
[find a word and a nonzero coefficient](TerminalNullChangeLiveCoefficient.lean)
within the horizon of its filling. [`live_filling`](TerminalNullChangeLiveFilling.lean)
uses the actual records. A repeated label within any target column
would force [every evaluation](TerminalNullMinorSourceRepetition.lean)
and then [every coefficient](TerminalNullMinorSourceRepeatCoefficient.lean) to vanish.
Thus [`distinct_of_live`](TerminalNullMinorSourceDistinct.lean) gives
distinct labels within every column. See
[the two searches and the grid argument](../../../../../GRH-CLAIMS.md#distinct-labels-from-a-nonzero-changed-entry).

## Early collision columns

[Clip the cutoff](TerminalNullPrimeStageCutoff.lean) at the length of
the positive gap list. The clipped count times `p` is strictly below
`N`. For every positive power `y` with `V y < p L`, prove the collision
column vanishes. This gives a [scaled charge bound](TerminalNullCollisionScale.lean).
A [zero collision sum](TerminalNullCollisionZero.lean) supplies the
condition at every scale.
See [the full conditions](../../../../../GRH-CLAIMS.md#pricing-the-columns-beyond-a-cutoff).

[Check only the short powers](TerminalNullShortCoverage.lean) below
`N` congruent to `−1`. For inert stages the [order test](TerminalNullOrderCoverage.lean)
works at scale one with arbitrary marks. [Dyadic marks](TerminalNullDyadicCollision.lean)
give zero positive collisions when a power of two divides the conductor
but misses `p+1`. At the [ramified prime](TerminalNullRamifiedCollision.lean)
the residue seven modulo sixteen suffices if `16 ∣ q`.
See [the full conditions](../../../../../GRH-CLAIMS.md#odd-powers-and-the-two-halves-of-a-period).

For a ready source with `18480 ∣ q ∣ 2(d+1)`, [exclude the conductor
primes and choose the stage](TerminalNullPrimeStageGuards.lean).
Keep the candidate residue `9239` modulo `18480` to obtain ramified
coverage at rate zero. See [the common threshold](../../../../../GRH-CLAIMS.md#supported-row-codes-and-the-common-threshold).

## A common threshold for the lifts

At the [ordinary cutoff](OrdinaryQueryLiftNorms.lean), the threshold
enters the active pairing test. The finite expansions and determinant
comparisons for the actual entries still have to be supplied.

For `N ≥ 3` bounding the last level, stage index and gap parameter,
[bound the two offsets](TerminalNullChoiceOffsets.lean) by `N³` and
`N⁴`. With `L ≤ N`, `x ≥ 2` and `2L ≤ x`, the [two repeated costs](TerminalNullChoiceOffsetCosts.lean)
each fit in `xb` as soon as `N⁶ ≤ b`.

At the computed cutoffs, [classify each active stage](TerminalNullCofinalStageCases.lean).
[The common price bounds](TerminalNullCofinalStagePrice.lean) work for every
lift before choosing marks. They use [the rank estimates](TerminalNullChoiceStageSizes.lean)
and [one formula](TerminalNullPrimeStagePriceBounds.lean) for both branches.
The [ramified bounds](TerminalNullCofinalRamified.lean)
use the principal floor to pay for the twist prime.

The [inert alternatives](TerminalNullInertCoverage.lean) keep the
original table for full or unit coverage. At a short odd hit,
[select row lists](TerminalNullSiteOrbitRows.lean) by orbit and
[replace the marks](TerminalNullPrimeStageShortHit.lean) to obtain
rate zero. The hit exponent fixes the support, and the original
stage depth fixes the routes.

The [source thresholds](TerminalNullPrimeStageSourceThreshold.lean)
use the same filling and slot cost for both branches. Check
[coverage at the source multiplier](TerminalNullPrimeStagePaidCoverage.lean)
to remove the collision credit. At the [principal cutoff](TerminalNullCofinalEarlyThreshold.lean)
this works at the twist prime and at inert primes with the full multiplier
or a successful order test. With a fitting word and a finite source,
[pass to the changed entry](TerminalNullPrimeStageSourceFloor.lean).

For a product of lifts, [classify the prime](TerminalNullCofinalPrimeCases.lean)
before choosing the filling. [Apply the resulting threshold](TerminalNullCofinalFixedStage.lean)
at each lift with its own bounded filling and exact counts. In the short
case the hit index stays fixed.

Use a [corrected reading](TerminalNullCofinalRowReading.lean) for
each sampled factor to [combine all lifts](TerminalNullCofinalLiftProduct.lean)
with one main choice per prime. The [matrix criterion](TerminalNullCofinalLiftExpansion.lean)
requires the exact finite sums and products for selected entries,
coefficient bounds, agreement at the route target for each factor
and integrality on the other columns.

At a short hit, [check the two additional size bounds](TerminalNullCofinalMarkedRoom.lean)
and [charge the supported rows](TerminalNullPrimeStageMarkedThreshold.lean).
The [cofinal alternatives](TerminalNullCofinalMarkedThreshold.lean) give
the full threshold on the ordinary or the marked stage. For the latter,
[apply the diagonal and orbit factors](TerminalNullPrimeStageMarkedFloor.lean)
to each entry with a finite source.

Use [`threshold_le`](TerminalNullPrimeStageThreshold.lean) with early
coverage and a signed price bound. The [uniform estimate](TerminalNullPrimeStageSize.lean)
separates the cost of the filling. For [inert stages with restricted
marks](TerminalNullPrimeStageSupport.lean), a short power bounds the
cost of repeated rows after credit. The [source calculation](TerminalNullPrimeStageSource.lean)
supplies the loss identity at a small nonsplit prime. The resulting
budget must still fit this loss.
See [the full conditions](../../../../../GRH-CLAIMS.md#supported-row-codes-and-the-common-threshold).

## Charging the recorded columns

Read the [price of each box](TerminalNullMinorBudgetPackedCharge.lean)
from its stored height and row label. The [column estimate](TerminalNullMinorBudgetPackedBound.lean)
needs distinct labels only on marked columns away from height one.
[Bound the residual](TerminalNullMinorBudgetPackedTotal.lean) by
the height histogram while keeping both [row counts](TerminalNullMinorBudgetRowTotals.lean)
on the original filling. On even-power support the [residual](TerminalNullMinorBudgetTailPrice.lean)
uses two marked counts and the [signed determinant terms](TerminalNullMinorBudgetDeterminant.lean)
agree after pullback by `−p`.

See [the hypotheses and estimate](../../../../../GRH-CLAIMS.md#charging-the-recorded-columns).

## Sparse tariffs for the replayed directions

Read the [row flags](TerminalNullGradeBudgetRowFlags.lean) from each
selection code and [count its active rows](TerminalNullGradeBudgetDiagonalSize.lean).
The [sparse charge](TerminalNullChoiceSparse.lean) adds one unit for a
row selected by any neighbor. [Two indicator identities](TerminalNullChoiceSparseTransfer.lean)
give the [exact charge](TerminalNullGradeBudgetRowAgreement.lean)
under row agreement.

The [table](TerminalNullGradeBudgetSparseTable.lean) is indexed by the
actual row. [Both endpoint flags](TerminalNullGradeBudgetSparsePair.lean)
supply the union used by [`flag_grade`](TerminalNullReplayGradeIndex.lean).
After [separating the payments](TerminalNullReplayGradeDiscount.lean),
[`contracted_grade`](TerminalNullReplayStripGrade.lean) uses `rowTariffs`
and keeps only the frame expense.

See [the hypotheses and estimate](../../../../../GRH-CLAIMS.md#sparse-tariffs-for-the-replayed-directions).

## Summing the sparse charges over a filling

[Read the sparse column prices](TerminalNullMinorBudgetSparsePrice.lean)
at each site. With aligned selections, [`charge_sum`](TerminalNullSiteChargeSum.lean)
sums the signed estimate over the recorded filling. The
[canonical selectors](TerminalNullSiteHistogramCharge.lean) have
distinct labels. For other bounded fillings, [a live word](TerminalNullSiteLiveUsable.lean)
supplies the required distinctness. Invariance of the selection codes
under `−p` gives [alignment on supported rows](TerminalNullSiteSupportedRows.lean)
under the dyadic and power conditions.

See [the hypotheses and estimate](../../../../../GRH-CLAIMS.md#summing-the-sparse-charges-over-a-filling).

## Normalizing one entry of the changed row

For a nonzero changed entry, [bound its filling charge](TerminalNullPrimeStageFillingCost.lean)
by two row totals and the residual. The [diagonal estimate](TerminalNullPrimeStageDiagonal.lean)
separates the singleton term. [`normalized_product`](TerminalNullPrimeStageNormalized.lean)
uses a ratio of prime powers to remove these contributions from
the valuation bound, assuming a finite source.

See [the hypotheses and estimate](../../../../../GRH-CLAIMS.md#normalizing-one-entry-of-the-changed-row).

## The plain price and the supported threshold

The [plain price](TerminalNullPrimeStagePlainPrice.lean) applies on
either branch when the row charge and multiplier valuation are zero.
For an inert stage with short support and early coverage, the
[common threshold](TerminalNullPrimeStageSupportedThreshold.lean)
allows the slot cost, a denominator at every site and the residual
on the marked sites.

See [the hypotheses and estimate](../../../../../GRH-CLAIMS.md#the-plain-price-and-the-supported-threshold).

## Zero charges at an unmarked stage

For zero marks throughout the domain, [all sparse charges vanish](TerminalNullSiteUnmarkedCharge.lean)
on bounded fillings. This holds for [either branch](TerminalNullPrimeStageUnmarked.lean).
With exact counts, a fitting word and a finite source,
[`unmarked_comparison`](TerminalNullPrimeStageUnmarkedProduct.lean)
retains just the slot cost and the multiplier valuation.

See [the hypotheses and estimate](../../../../../GRH-CLAIMS.md#zero-charges-at-an-unmarked-stage).

## One prime power for the unmarked product

Under the size and loss assumptions, [allow a shortfall](TerminalNullPrimeStageAugmented.lean)
of `⌊2U/p⌋` at each lift to cover every early collision. With the
finite source at rank width, [the unmarked entry](TerminalNullPrimeStageAugmentedProduct.lean)
inherits this bound. See [the product estimate](../../../../../GRH-CLAIMS.md#one-prime-power-for-the-unmarked-product)
for the common exponent.

For a fixed transformation, [combine all lifts](TerminalDeterminantReplay.lean)
with the same per-lift bound at a prime. The input consists of the
selected sum expansions and the auxiliary column integrality proofs.

[Split the gain for one lift](TerminalDeterminantThreshold.lean) and
[read the carry cap at a prime](TerminalDeterminantCarry.lean).
For the [binary index request](TerminalDeterminantEffectiveCarry.lean)
charge nine times the replicated dimension. The
[cofinal replay](TerminalDeterminantThresholdReplay.lean) also needs
the determinant estimates and the remaining signed comparison.

To [pair two families of lifts](TerminalDeterminantLiftPairing.lean),
use one prime classification on both sides. The
[local stack criterion](TerminalDeterminantLiftStacks.lean) still
requires the actual finite expansions, both determinant comparisons
and the inactive valuation tests.

For a nonzero corrected Gram norm, [use the four rational rates](TerminalLatticeSampleRates.lean)
and [bound the logarithm of its power](TerminalCorrectedGramRates.lean).
[Derive the ordinary chart test](TerminalDeterminantChartNorms.lean)
from the selected norm estimates, covolume with two units to spare,
the short-column bound and signed gamma and volume bounds. Evaluate
them at the principal price of the powered norm.

[Prove the two signed height estimates](TerminalDeterminantChartFees.lean)
on the same mesh as the powered norm. For volume,
[apply the indexed lift tests](TerminalRateHeckeIndexed.lean),
[sum the factors](TerminalRateHeckeProduct.lean) and
[transfer the product once](TerminalRateHeckePayment.lean).
[Use the square ratios for gamma](TerminalRateHeckeGamma.lean).
Both transfers require local comparisons, real and integral bounds
and a mesh allowance. The covolume reserve is separate.

[Choose the initial mesh bound](TerminalDeterminantChartMesh.lean)
for the two rational corrections before selecting the columns.
Given the two source tests, the place cutoff and positive dimension,
`B ≥ chartMeshBudget` ensures both transfer allowances at the
principal price for every rank, chart and powered norm.

[Allow for the source and two rounding units](TerminalDeterminantChartProjection.lean)
at the principal price for positive rank and any `1 ≤ I ≤ limit`.
For `F = L!`, `a = xb` and `A = logNum(M,F,b)`, the
[branch allowance](TerminalRateProjectionAllowance.lean) gives
`S + F(x^99 + 2) ≤ 32faA` with `S = 20faA`. The
[diagram estimate](TerminalRateDiagramUpper.lean) and
[scheduled volume bound](TerminalRateVolumeDiagram.lean)
include all three costs.

[Choose the largest column charge](TerminalDeterminantChartColumn.lean)
by taking the floor of `K(R + E(O + S) − debit)/(E · L!)`.
Here `R` is the diagram sum, `O` the branch and `S` the source
allowance. Use the short rate at its bound. A nonzero corrected
Gram norm, the corresponding norm estimates and both signed
heights at the principal price give nonvanishing and the chart
height test for its power.

[Use two lists of algebraic slots](TerminalDeterminantChartSlots.lean)
with common orders to obtain the [chain and gamma comparisons](TerminalDeterminantChartFees.lean).
[Evaluate the scalar bounds](TerminalRateHeckeSlots.lean) at the
cutoff of the actual norm. Supply the list lengths, indexed lift
bounds, compression energy, tail and local evaluations. With enough
mesh precision, nonpositive charges and the norm and column
estimates, this gives the height test for the same powered norm.

At the principal price, [compute the chart cap](TerminalDeterminantChartHeight.lean)
and [bound the index separately](TerminalDeterminantChartIndex.lean).
The [four component estimates](TerminalDeterminantChartHeights.lean)
can justify an allocation within the cap. The
[integer test](TerminalDeterminantChartEstimate.lean) for the norm
uses the preceding numerator to cover rounding. The
[model theorem](TerminalDeterminantChartModels.lean) still requires
that test, the source, rank and copy conditions and the local stacks
on the same prime range.

For a common chart, [bound the determinant at active primes](TerminalDeterminantPairing.lean)
using two changes of basis. At [inactive primes](TerminalDeterminantInactive.lean),
include the level credit before [testing the valuation](TerminalDeterminantCombinedModels.lean).
Use the [same signed row](TerminalDeterminantCombined.lean) in the weighted
sum and [compute the three ceilings](TerminalDeterminantCombinedPrice.lean)
on its chosen prime range.

## Module groups (by filename prefix)

| Group | What the group establishes |
|---|---|
| `Completion*` | Expresses the final report receiver's input as four local goals and pointwise contracts; derives `Prf PRAAx [] RiemannIPRA.GRH` from four named inputs (`CompletionFrontier.grh_of_floors_and_guards`). |
| `PrincipalSourceFloor*` | Reduces the principal report contract to a floor $|P(z)| \ge 3/2^{m+2}$ on the stored source polynomial (`SourceNodeFloor`). |
| `RetainedCountedMargin*`, `RetainedVertexCap*`, `RetainedSourceClearance*`, `RetainedMeshFloor*` | Proves the circle cap for retained-character Taylor tables (`RetainedVertexCapCircle.source_cap`) and reduces the retained contract through `RetainedSourceFloor` to finitely many mesh nodes (`RetainedMeshFloorGoal.grh_of_mesh_floors`). |
| `Semantic*` | Proves in the standard model that `RiemannIPRA.GRH` holds iff Mathlib's Dirichlet L-functions have no zero with $\operatorname{Re}(s) > 1/2$ (`SemanticForward.literal_grh_iff_dirichlet_grh`). |
| `PrimeWindowSupply*`, `PrimeWindowTower*` | Unconditionally derives primes $p \equiv 1 \pmod{M^e}$ in every dyadic window of a fixed-base tower with an explicit threshold (`PrimeWindowTowerFinalSupply.tower_supply`). |
| `SelectedLevel*`, `CyclotomicRows*` | Discharges prime-supply hypotheses for the final principal level (`SelectedLevelFinalPrime`) and computes the discriminant rows from any monic integer divisor $F \mid X^{q_1}-1$ (`CyclotomicRowsDivisorLevel.selected_level_at_integer_divisor`). |
| `SourceCoefficientReduction*` | Proves in one closed derivation that the original marking search succeeds on every valid source input (`SourceCoefficientReductionUniqueSource.source_search_result_closed`). |
| `TerminalScalarReduction`, `TerminalJoin*`, `ShortSideCap*` | Reduces `terminalComparisons` to one scalar inequality $T \le W + 10 U$ (`TerminalScalarReduction.near_bound_of_scalar`) and exposes the lattice/covolume/completion route leaves as named hypotheses. |
| `TerminalMaximalContext`, `TerminalContext*`, `TerminalScalarContext` | [Maximal contexts](../../../Foundations/MaximalContexts/Closure.lean), enabling non-uniform choice of witnesses per maximal consistent context for quantifier-free bounds (`TerminalScalarContext.of_local_scalar`, `TerminalContextPackets.local_of_packets`). |
| `EffectiveIndex*` | Derives a power-of-two bound for the effective index product and pays the index charge from the translate count. |
| `SpreadSelection*`, `SpreadDecayLog*`, `SpreadWeightLog*` | Formalizes greedy translate selection on a rank sequence: rank fraction, translate count, and the logarithm inequality at the actual weight base (`SpreadWeightLogNear.near_selection_of_first_step`). |
| `FinitePolePilot*`, `ActualLaplace*`, `ActualSchedule*`, `WideCap*` | Finite continuation step for positive quadratures, backward-demand iteration, box contradiction, concrete schedule on the prime-remainder Laplace quadrature, and chart-overlap derivation from a radius-32 germ cap (`WideCapAssembly.wide_pole_contradiction`). |
| `NearRows*`, `NearRowsBlock*`, `BlockCover*` | Derives the positivity input (`nearRows`) of the Laplace quadrature from the cofinal estimate inside one scale block and feeds it into staged continuation (`BlockCoverPole.block_pole_contradiction`). |

## Families added after the report's pin

Census of 14 December 2026, by filename prefix. The subjects are taken from the headers of the modules and from [`GRH-CLAIMS.md`](../../../../../GRH-CLAIMS.md), which describes every family; they are a guide, not a statement of what is proved.

| Prefix | Modules | Added | Subject |
|---|---:|---|---|
| `TerminalNull*` | 2,401 | 14 Dec | The local estimate under construction for the determinant claim: weighted null frames over the residue field, Frobenius pairings at finite precision, detection of a surviving coordinate, the [one-curve residue calculation](TerminalNullCouplingThetaOneCurve.lean), the [projected network](TerminalNullCouplingThetaProjectNetwork.lean), the [scalar resolution test](TerminalNullCouplingThetaNetworkResolution.lean), the [Fourier construction](TerminalNullCouplingThetaFourierProjection.lean), the [cyclotomic comparison](TerminalNullCouplingThetaCyclotomicJet.lean), the [reduced curve equations](TerminalNullCouplingThetaCurveJet.lean), [clearing by degree](TerminalNullCouplingThetaClearedJet.lean), the [two-factor product law](../../../Algebra/FiniteSeries/ClearedFactorDivision.lean), the [product over all forms](TerminalNullCouplingThetaFactorJet.lean), the [rescaled coefficient test](TerminalNullCouplingThetaRescaledJet.lean), the [computed factors and divisibility test](TerminalNullCouplingThetaComputedJet.lean), the [cyclic twist criterion](TerminalNullCouplingThetaTwistedJet.lean), [computed characters](TerminalNullCouplingThetaSeedJet.lean), the [Euler derivative criterion](TerminalNullCouplingThetaEulerJet.lean), the [matrix test](TerminalNullCouplingThetaMatrixJet.lean), the [univariate twist](TerminalNullCouplingThetaUnivariateJet.lean), [matched coefficients](TerminalNullCouplingThetaMatchedJet.lean), the [slope divisibility test](TerminalNullCouplingThetaDivisibilityJet.lean), the [functional equations](TerminalNullCouplingThetaFunctionalJet.lean), the [isogeny criterion](TerminalNullCouplingThetaIsogenyJet.lean), the [unscaled endomorphism](TerminalNullCouplingThetaEndomorphismParameter.lean), the [computed parameter](TerminalNullCouplingThetaCurveEndomorphism.lean), the [change of coordinate](TerminalNullCouplingThetaCurveCoordinateEquation.lean), the [two prime calculations](TerminalNullCouplingThetaPrimeCurve.lean), the [ramified](TerminalNullCouplingThetaRamifiedSymmetry.lean) and [inert](TerminalNullCouplingThetaInertSymmetry.lean) symmetry arguments, the [translated cubic](../../../Algebra/DividedPowers/TranslatedCubic.lean) the derivative comparison and [positive scalar actions](../../../Algebra/DividedPowers/TranslatedScalarAction.lean). The ledger states that the determinant estimate is open. |
| `SpreadNeighbor*` | 995 | 11–13 Dec | Neighbour lattices of the lattice route: lines over the residue field, trace forms and their class splits. |
| `TerminalVacuum*` | 608 | 12–13 Dec | Finite Fourier normalization and vacuum samples. |
| `TwistTheta*` | 594 | 11 Dec | Theta weights and their twists, with exponent-cleared rational bounds. |
| `TerminalLattice*` | 558 | 12–13 Dec | Local lattices, maps between them by integral coordinate matrices, and the calibrated samples of the sample criteria. |
| `SpreadSplit*` | 387 | 12 Dec | Survivor indices under inverse multipliers and the averaging formulas. |
| `RHContour*`, `WeightedContour*` | 291 | 9–13 Dec | The contour form of the root exclusion, ending in `WeightedContourChartPrincipal.rh_of_chart_frontier_principal`. |
| `TerminalIndex*` | 147 | 11–12 Dec | Index and price tests in the monic quotient. |
| `TerminalRate*` | 83 | 12–13 Dec | The rate account of a sample: ceilings, margins and the balance. |
| `Ordinary*` | 114 | 12–13 Dec | Criteria for the RH judgment (samples, generated models, determinant witnesses and cases) and the equivalences `OrdinaryDerivability`, `OrdinaryModelDerivability`, `OrdinaryDominantDerivability`, `OrdinaryHypothesisDerivability`. |
| `TerminalJet*` | 41 | 13 Dec | Divisibility of integral homogeneous jets (the factorial estimate). |
| `TerminalModel*` | 46 | 12–13 Dec | Countable models of the axioms applied to the terminal bounds: `TerminalModelScalar.rh_of_models`, hulls, generated models. |
| `TerminalDeterminant*` | 65 | 13 Dec | The determinant claim: the product inequality, the dimensions, the schedule and the norm test. |
| `RHRoot*` | 7 | 9–12 Dec | The root exclusion: `RHRootGuardExclusion.rh_of_root_exclusion` and its form in countable models. |
| `Semantic*Ordinary`, `HypothesisModelDerivability`, [`DirichletModelDerivability`](DirichletModelDerivability.lean), `DirichletHypothesisDerivability` | 5 | 13–20 Dec | What the RH and GRH sentences mean (`literal_rh_iff_riemannHypothesis`) and when their judgments hold. |
