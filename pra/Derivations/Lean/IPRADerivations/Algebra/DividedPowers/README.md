# Divided powers in iPRA

Back to [Algebra](../README.md). The coefficient operations come from
[Finite series](../FiniteSeries/README.md). Import
`IPRADerivations.Algebra.DividedPowers.FactorialAgreement` for the
comparison with ordinary coefficients and open `LeanProofs.IPRA.Algebra.DividedPowers`.

For an ordinary coefficient `aᵢ` store the derivative `i! aᵢ`. In these
coordinates differentiation shifts the index by one, and multiplication
uses [binomial convolution](../FiniteSeries/BinomialConvolution.lean).
The change of coordinates can lose information at finite precision.
The comparison only multiplies by factorials. The differential
equations can also be used directly in these coordinates.

## Compute four series at once

[Rows](CurveRows.lean) store `X, Y, V, T`. The [program](CurveHistory.lean)
starts at `(0,0,0,1)` and implements the system

```
X' = 2Y + aX          Y' = 1 + 3X² − aY
V' = b + X            T' = −TV
```

The minus signs use the natural scalar `q−1` at modulus `q`.
The [history constructor](../../Foundations/SequenceHistory.lean)
makes the partial table available to each update. At the initial row
both terms involving `X,Y` in the equation for `Y′` vanish. The
[ordinary Taylor recurrence](CurveTangent.lean) therefore gives
`Y′(0) = 1` in the coefficient algebra.
[Projection on a prefix](CurvePrefix.lean) and
[bounded induction on prefixes](../../Foundations/SequencePrefix.lean)
show that only previous rows are read.
[`curve_history_equations` and `curve_unique`](CurveEquations.lean)
give existence and entrywise uniqueness through order `N`, inclusive.
The order is an iPRA term.

## Compare with ordinary coefficients

The [ordinary equations](TaylorEquations.lean) multiply each new
coefficient by its index. [Factorial rows](FactorialRows.lean)
multiply every entry by the factorial of its order.
[Constants and derivative indices](FactorialScalars.lean) and
[the four right hand sides](FactorialStep.lean) transform under
this operation. [`factorial_agreement`](FactorialAgreement.lean)
identifies the computed derivatives with the transformed rows of
any ordinary solution under the stated coefficient bounds and
normalization of `b`. This implication does not require existence or
uniqueness of an ordinary solution over the finite ring.

## Recover the cubic

[Readers](Readers.lean) specify the columns and their shifts.
The [product rule](ProductRule.lean) differentiates the square
and cube without factorials. [Linearity](ProductLinear.lean)
allows multiplying either [differential equation](CurveProducts.lean)
by an arbitrary derivative table.

The [first integral](CurveInvariant.lean) follows by collecting the
terms with `Y′` into `X′Y′` and using the second equation to eliminate
`Y′`. [CurveCubic](CurveCubic.lean) supplies the initial value. Its
conclusion for raw derivatives is `Y² + aXY = U X + X³` with products
taken by binomial convolution. Here `U` denotes the coefficient unit.
Keeping its action explicit allows general codes whose reduction
may change their representation.

## Calculate in the ring of derivative tables

For a given iPRA context and length, [reduce](TableReduction.lean) each
table by applying the coefficient unit. [Two classes agree](TableQuotient.lean)
exactly when the reduced tables are provably equal in that context.
[TableRing](TableRing.lean) gives a commutative ring with
[binomial product](TableProduct.lean). The laws use
[distributivity](TableLinear.lean), [zero](TableZero.lean) and
[constant actions](TableScalars.lean). The proof works with arbitrary
codes for the inputs.

[Restriction](TableRestriction.lean) is a ring homomorphism by the
[prefix laws](TablePrefix.lean). [Differentiation](TableDerivative.lean)
reads one extra row. The [product rule](TableDifferential.lean) then has
the same form as in the full series ring. A fixed [polynomial](../SeriesExpr.lean)
gives both the [table computation](TableExpression.lean) and the expression
for its derivative. The [constant term](TableInitial.lean) can be read
separately.

## Prove the addition law

For two solutions at speeds `r,s`, consider a third at speed `r+s`. Form
the two polynomial errors of Euler addition, with denominators cleared.
[Differentiate the numerators](EulerIdentity.lean) and
[eliminate the output coordinates](EulerErrors.lean) using vanishing of
the errors at the current length. The algebra takes place over an
arbitrary commutative ring.
The forward direction is [velocity addition](EulerVelocityAddition.lean):
for any map with the sum and product rules that kills the parameter,
the cleared sum of points with velocities `r,s` has velocity `r+s`.
No division is needed, so it holds in characteristic `p`, where
multiplication by `p` gets velocity zero. The same module proves that
the cleared sum is again on the curve (`curve_add`), by an explicit
combination of the two curve equations. In the ordinary jet ring,
[OrdinaryVelocity](OrdinaryVelocity.lean) applies both to the addition
program `addX`, `addY`, for any derivation that kills the parameter.
[OrdinaryMultipleVelocity](OrdinaryMultipleVelocity.lean) gives the
formal point `(U, T)` velocity exactly `T` for the weighted derivation
`(1 + 3U² − aT)·T d/dT`, with no inverse, and shows that one more
addition of the formal point raises the speed from `m T` to `(m+1) T`.
[OrdinaryMultipleIteration](OrdinaryMultipleIteration.lean) carries this
through the point iteration by one iPRA induction on the index: the
`j`-th iterate is on the curve and has weighted Euler velocity
`(j+1) T` (`multiple_motion`). The index is a term, so the statement
holds at a prime term `p`.
[OrdinaryPrimeVelocity](OrdinaryPrimeVelocity.lean) takes the prime
modulus: the speed `p` vanishes, the weight starts with the unit, so
`T d/dT` kills the multiplication series of `p` (`prime_euler_zero`).
In characteristic `p` that series is a series in `T^p`.

[The expressions](EulerExpressions.lean) have [initial value zero](EulerInitial.lean).
The [tangent equations](EulerStep.lean) give the [next coefficient](EulerTableStep.lean).
The key fact is that multiplying a derivative by `xz` cannot affect its
first possible nonzero row if `x` starts at zero. See
[order](TableOrder.lean), [vanishing](TableVanishing.lean) and
[cancellation](TableCancellation.lean).

Use [one bounded induction](TableInduction.lean) on the equality of two
pairs of codes. The [shift](TableShift.lean) followed by restriction
gives the [map into the step](TableLocalMap.lean) that
[transports the curve equations](CurveMotionMap.lean).
[Both errors vanish](EulerInduction.lean), giving
[the general law](EulerAddition.lean).

Finally, [read the two coordinates](TableReaders.lean) of the computed
history to obtain [a point on the cubic](CurvePoint.lean) with
[the required velocity](CurveMotion.lean). [Rescaling](TableRescale.lean)
preserves [products](TableRescaleProduct.lean) and satisfies the
[chain rule](TableRescaleDerivative.lean). It changes the
[speed](CurveRescale.lean) by the desired factor.
Use [curve_addition](CurveAddition.lean) for calculations in the ring
and [curve_addition_derivation](CurveAdditionDerivation.lean) for a
proof of both identities in the embedded calculus.

## Compute multiplication by a positive integer

The [ordinary ring](OrdinaryRing.lean) uses the same equality on
tables and replaces binomial multiplication with Cauchy multiplication.
Any [degree weights](../FiniteSeries/JetWeights.lean) starting at one
that send one product to the other give a [ring map](WeightHom.lean).
This [transfers the addition formulas](WeightedAddition.lean).

At a prime power, [the derivative weights](DerivativeWeights.lean)
represent pⁱ/i!. [Weighted convolution](DerivativeConvolution.lean)
absorbs the binomial coefficient and gives a [multiplicative map](DerivativeMap.lean)
without inverting i! in the coefficient ring. Apply it to the four
[derivative rows](DerivativeRows.lean). The [products](DerivativeProducts.lean)
and [successor equations](DerivativeStep.lean) give a
[solution after substituting pz](ClearedCurve.lean) even when the
ordinary equations have no known solution in that ring.

The cleared coordinates still satisfy the [cubic](ClearedCubic.lean).
The [tangent](ClearedTangent.lean) of Y is p. [Extract the terms](CurveParameter.lean)
of Y of degree one modulo I. Both the [filtered parameter](CurveDivisibility.lean)
and [Y itself](TranslatedInitial.lean) are divisible by p.
[Transport rescaling](CurveCoordinate.lean) through an integral
coordinate change and [compute X as a polynomial of Y](TranslatedCubic.lean)
without dividing by p.

Use the following construction with a parameter `Y` of zero constant
term and a polynomial `U` satisfying `X = U(Y)`. Let `T` be the outer
indeterminate. Start at `(U,T)` and [add this point on the left](PointIteration.lean)
at each step. For a current pair `(Z,W)` the denominator is
`L = 1 − UZ`. It starts at one because `U` starts at zero.
[Compute its inverse](OrdinaryInverse.lean) by raising its reduction
to the power `q^N − 1` for tables of length `N`.

[Evaluate the numerators](OrdinaryExpression.lean) and
[multiply by the square and cube](OrdinaryAddition.lean) of that
inverse. [Substitution](OrdinaryEvaluation.lean) preserves the inverse
equation. Hence [the cleared formulas determine the outputs](OrdinarySum.lean).

The [representation predicate](OrdinaryPoint.lean) asserts two iPRA
equations between the evaluations and the rescaled inputs.
[Speed one](PointUnit.lean) uses the recovery equation and
[addition](PointAddition.lean) uses the cleared formulas.
[The successor rule](PointMultiple.lean) and
[induction](PointMultiples.lean) then cover every positive integer
speed. [IntegerAction](IntegerAction.lean) applies this to the cubic
iteration. [ScalarAction](ScalarAction.lean) extracts the polynomial
for the second coordinate.

[CubicIterationMap](CubicIterationMap.lean) and
[PointIterationMap](PointIterationMap.lean) transport the iterates
through an arbitrary coefficient homomorphism. The two inverse
programs may use different exponents. They invert the same denominator
in the target ring. [ScalarActionMap](ScalarActionMap.lean) proves
exact equality of the second-coordinate polynomials after transport.

[OrdinaryRestriction](OrdinaryRestriction.lean) shortens ordinary jets.
[CubicRestriction](CubicRestriction.lean) proves that the cubic
iteration stabilizes at the requested order. [PointRestriction](PointRestriction.lean)
and [ScalarActionPrefix](ScalarActionPrefix.lean) then show that a
leading row verified at its own order holds at every longer truncation.

[QuarticPrime](QuarticPrime.lean) brings the single coefficient test
into a maximal theory. It also supplies the action for prime numerals
in the three residue classes without an additional hypothesis.



For the translated coordinates the [addition law](TranslatedAddition.lean)
yields [multiples](TranslatedMultiples.lean), [scalar actions](TranslatedScalarAction.lean)
and [sums of two actions](TranslatedActionSum.lean). A single action
therefore gives [lifted linear combinations](TranslatedLinearAction.lean).
[Transport both coordinates](TranslatedMap.lean) or
[apply a rational map](TranslatedRationalAction.lean) by its polynomial certificate.

## Change the coefficient ring or the speed

A homomorphism carries the [table product](TableMap.lean) to the
product on the target tables. In the curve recurrence, [normalize the
second coordinate](CurveNormalization.lean) before comparing the
[updates](CurveMapStep.lean). [The two columns](CurveMap.lean) commute
with the map at fixed modulus, even for different auxiliary inputs.
[Row weights](CurveWeightsMap.lean) preserve this equality.

Given `X = U(Y)` and an action `g` on `Y`, [recover both coordinates](CoordinateAction.lean)
as `(U(g),g)`. To add two speeds, [apply Euler addition](PointActionSum.lean)
to the two recovered points. [LinearAction](LinearAction.lean) forms
the expression for `u + vz` from the action at `z` and two integer
multiplication polynomials.

When only the first coordinate matters, [EulerKummer](EulerKummer.lean)
gives the doubling formula and the product of the first coordinates
at the sum and the difference. The identities hold in any commutative
ring and keep the denominators explicit.

[CurveHistoryPrefix](CurveHistoryPrefix.lean) allows a computation
to stop at the requested derivative. Each of the four columns agrees
at that row with the corresponding column in any longer history.

## Polynomial actions on the computed curve

Work at length N + 1 and take derivatives at length N.
[TableChainRule](TableChainRule.lean) differentiates a polynomial
of variable degree. [TableFinite](TableFinite.lean) gives ring
expressions at a fixed degree. The extra row of the polynomial can
still contribute to its derivative. [TableEvaluationHom](TableEvaluationHom.lean)
sends ordinary jets to derivative tables at an argument of positive order.

Write v = 2y + ax. A [rational map](CurveRationalMap.lean) with
coordinate A/B and velocity Cv/B² is determined by two differential
identities, A(0) = 0 and B(0) = 1. The proof compares the two
cross products by induction. Use [CurvePolynomialCertificate](CurvePolynomialCertificate.lean)
for tests at the source x-coordinate or [JetPolynomialCertificate](JetPolynomialCertificate.lean)
for identities in ordinary jets. [PolynomialMapAction](PolynomialMapAction.lean)
recovers the y-coordinate after weighting when 2 is invertible.

At discriminant −7 see [QuadraticCertificate](QuadraticCertificate.lean)
for the degree-two example and [SepticMap](SepticMap.lean) for the
degree-seven identities over a commutative ring. The latter also
computes the residue when a² vanishes and a may survive.

## Theta addition

[TableLogDerivative](TableLogDerivative.lean) proves L = FD from
a cleared second derivative identity by two uses of
[linear uniqueness](TableLinearUniqueness.lean). [EulerThetaAddition](EulerThetaAddition.lean)
uses this argument with D = 1 − x(rz)x(sz). For a computed
history use [CurveThetaAddition](CurveThetaAddition.lean), then
[WeightedThetaAddition](WeightedThetaAddition.lean) for any
multiplicative weights that preserve the constant term. [ThetaTruncationSharpness](ThetaTruncationSharpness.lean)
proves last-row perturbation sharpness (`den[-1] += Δ`) for divided-power
and ordinary Cauchy products and specializes to both
`curve_theta_addition` and `weighted_theta_addition`.

## Polynomial theta quotients

[ThetaPower](ThetaPower.lean) handles a variable natural exponent.
[ThetaQuotientSpeed](ThetaQuotientSpeed.lean) and
[ThetaQuotientCorrection](ThetaQuotientCorrection.lean) reduce the
quotient to a cleared differential identity. Use
[TableSecondDerivative](TableSecondDerivative.lean) and
[ThetaPolynomialTest](ThetaPolynomialTest.lean) to check that
identity after substitution. [ThetaRationalMap](ThetaRationalMap.lean)
uses the numerator of the map when its denominator is the square
of the proposed theta polynomial. For a concrete degree-seven
example see [SepticCertificate](SepticCertificate.lean),
[SepticThetaValues](SepticThetaValues.lean) and
[SepticThetaTest](SepticThetaTest.lean). For integer speeds `2` and `3`,
the characteristic-three Frobenius reduction, and the mixed discriminant `−7`
seeds `ω = (1 + τ)/2`, `1 + τ = 2 ω`, and `2 + τ = 1 + 2 ω` together with
their numerical Euler grid steps in the divided-power table ring, see
[IntegerRowThree](IntegerRowThree.lean),
[IntegerRowThreeCertificate](IntegerRowThreeCertificate.lean),
[MixedSepticSeeds](MixedSepticSeeds.lean) and
[MixedSepticCertificate](MixedSepticCertificate.lean).

[TableMonomial](TableMonomial.lean) gives the index multiplier
needed to prove G′ = −e t G in [TableGaussian](TableGaussian.lean).
[GaussianRows](GaussianRows.lean) computes G by recurrence,
[GaussianParity](GaussianParity.lean) gives the odd product in
even degree, and [GaussianWeights](GaussianWeights.lean) extracts
the quadratic parameter under −e = 2u.

[CurveThetaQuotient](CurveThetaQuotient.lean) and
[CurveThetaGaussian](CurveThetaGaussian.lean) apply the differential
test to histories. [WeightedThetaQuotient](WeightedThetaQuotient.lean)
and [CurveThetaJet](CurveThetaJet.lean) convert the identity to
ordinary jets. [OrdinaryRescale](OrdinaryRescale.lean) and
[OrdinaryFactor](OrdinaryFactor.lean) recover equality of the
rescaled tables themselves.

## Dilation of theta ratios

[CurveThetaMap](CurveThetaMap.lean) and
[CurveThetaWeightsMap](CurveThetaWeightsMap.lean) transport V
and T together with the two coordinates of the curve.

[OrdinaryDilation](OrdinaryDilation.lean) defines membership
in the image of dilation. [OrdinaryPrincipal](OrdinaryPrincipal.lean)
handles cancellation and [OrdinaryPower](OrdinaryPower.lean)
handles arbitrary internal exponents. Recover the preimage of
a principal unit with [OrdinaryDilationWitness](OrdinaryDilationWitness.lean),
or its dilation property from a coprime power with
[OrdinaryDilationRoot](OrdinaryDilationRoot.lean).
[OrdinaryRatio](OrdinaryRatio.lean) divides by a variable power
using one inverse. [OrdinaryRatioFactor](OrdinaryRatioFactor.lean)
connects this quotient to an exact rescaling identity.

[OrdinaryThetaPair](OrdinaryThetaPair.lean) transports addition
through changes of variable and correction factors. The
parallelogram identities for quadratic coefficients and exponent
weights are in [OrdinaryQuadratic](OrdinaryQuadratic.lean) and
[OrdinaryWeightPair](OrdinaryWeightPair.lean).

[MixedRatio](MixedRatio.lean) removes two weights at the speed
l + mα. See [MixedRatioInitial](MixedRatioInitial.lean) for the
four starting values and [MixedRatioStep](MixedRatioStep.lean)
for propagation along each axis. [MixedRatioSpecial](MixedRatioSpecial.lean)
uses α² = −δ to compare α − δ with (1 + α)α.
[MixedRatioRecovery](MixedRatioRecovery.lean) restores the
removed mixed factor when p does not divide 2δ.

[OrdinaryVelocity](OrdinaryVelocity.lean) expresses the translated
velocity 1 + 3X² − aY in ordinary coefficients. It gives the
initial value, commutes with substitution and reads the recurrence
coefficient from the two input jets.

[OrdinaryEuler](OrdinaryEuler.lean) defines the degree operator on
the ordinary jet ring. [OrdinaryEulerVelocity](OrdinaryEulerVelocity.lean)
expresses the velocity equation in this ring and
[OrdinaryInverseSupport](OrdinaryInverseSupport.lean) handles the
support of an inverse. [EulerLogDerivative](EulerLogDerivative.lean)
uses two cleared integration identities to obtain the second derivative.

For concrete coefficient tables, [OrdinaryConstants](OrdinaryConstants.lean)
identifies scalar actions with multiplication by constants.
[OrdinarySecondTarget](OrdinarySecondTarget.lean) interprets the signed
cube and [OrdinarySecondReduction](OrdinarySecondReduction.lean) proves
that both representatives already absorb reduction.
[OrdinaryLogSecond](OrdinaryLogSecond.lean) gives the resulting
iPRA equality. [OrdinaryLogDilation](OrdinaryLogDilation.lean) applies
it to the two finite sums at the dilated argument.

[OrdinaryRamifiedLog](OrdinaryRamifiedLog.lean) proves the second
derivative equation for the finite primitive with ρ² = pU. Its inner
and outer inputs both have degree class zero modulo p−1. The coefficient
at p−1 of the inverse velocity uses the corrected digit law.

## Derivatives at a prime index

[TableCoefficient](TableCoefficient.lean) reads a single derivative
as a constant table. [TablePrimeRow](TablePrimeRow.lean) and
[TablePrimeLog](TablePrimeLog.lean) keep the extra scalar factor in
the prime row of a logarithmic derivative. The
[curve comparison](CurvePrimeTheta.lean) uses this to read a
derivative at p−1 from the second-order theta identity.
[TableDerivativeFactor](TableDerivativeFactor.lean) supplies the
divisibility of P′ from a presentation P = 1 + ρQ.

## A degree-seven map with a different marked point

[DescendedSepticMap](DescendedSepticMap.lean) uses w² + 2 = w and
a² = 6 + 3w. [DescendedSepticExplicit](DescendedSepticExplicit.lean)
computes all four coefficient arrays and proves both the map and
theta certificates. [TableAffineRows](TableAffineRows.lean) reads
fixed lists of affine expressions and [TableHalving](TableHalving.lean)
computes halves at odd modulus. The [quadratic iteration](QuadraticIteration.lean)
and [square lift](NilpotentSquareRoot.lean) compute a root congruent
to two at a nilpotent parameter.

The [map of ordinary jets](OrdinaryMap.lean) transports the
[rational identities](OrdinaryRationalResidue.lean) along a coefficient
map. [DescendedSepticProjection](DescendedSepticProjection.lean) uses
this to prove seventh-power reduction on both coordinates.

## A change of marked point

[MarkedCoordinate](MarkedCoordinate.lean), [MarkedGaussian](MarkedGaussian.lean)
and [MarkedIdentity](MarkedIdentity.lean) give the coordinate and
correction identities in the derivative ring. The two simultaneous
solutions are compared by [TablePairUniqueness](TablePairUniqueness.lean).
[MarkedTheta](MarkedTheta.lean) and [CurveMarkedTheta](CurveMarkedTheta.lean)
supply the squared theta identity. [WeightedMarkedTheta](WeightedMarkedTheta.lean)
and [OrdinaryMarkedSquare](OrdinaryMarkedSquare.lean) transfer it to
ordinary series. [OrdinaryRecovery](OrdinaryRecovery.lean) recovers the
normalized factor using a power in the truncated ring.

For the degree-seven map see [MarkedSeptic](MarkedSeptic.lean),
[MarkedSigned](MarkedSigned.lean), [CurveMarkedSeptic](CurveMarkedSeptic.lean),
[DescendedMarkedChange](DescendedMarkedChange.lean) and
[MarkedBalance](MarkedBalance.lean). [CommonSepticCurves](CommonSepticCurves.lean)
realizes both parameters together.

## Reading and transporting constants

Use [FixedCoefficient](FixedCoefficient.lean) and
[TableSquareRoot](TableSquareRoot.lean) to recover equalities of
representatives. [InitialMap](InitialMap.lean) applies a coefficient
homomorphism to the first row, then returns a constant table.
[ConstantPowerTest](ConstantPowerTest.lean) and [ShiftedPower](ShiftedPower.lean)
pass between scalar powers and table identities.
[ImaginaryLift](ImaginaryLift.lean), [EighthLift](EighthLift.lean) and
[ExtensionRoots](ExtensionRoots.lean) construct the required roots from
a generator whose square is X − 1.

[ScalarRootLift](ScalarRootLift.lean) treats any invertible scalar δ.
Given γ² = X − δ with X nilpotent, it applies the same correction to
δ⁻¹X. On a nonempty table the resulting coefficient is fixed by the unit
and its square is exactly the coefficient representing −δ.

[PrimePowerRootLift](PrimePowerRootLift.lean) computes both inverses
modulo an odd prime power pᵏ. The relation Xᴰ = pU gives the finite bound
Dk for the correction.

[MonicRoot](MonicRoot.lean) constructs both the monic relation and the corrected root.
For any δ prime to the odd prime p, the root squares to −δ in the degree 2D
extension modulo pᵏ and is fixed by multiplication by one.

[QuadraticWeight](QuadraticWeight.lean) derives both correction identities
from a single β and a speed with square −δ at odd modulus.
[PackedQuadraticWeight](PackedQuadraticWeight.lean) transports the identities
by polynomial evaluation, including for unreduced input codes.

## Odd maps of the translated cubic

[OddMap](OddMap.lean) records the polynomials V, P, D for the coordinate
V/P² and velocity multiplier D/P³. The two equations of the curve and
Jacobian give the [differential identities](OddMapDifferential.lean) by
[cancelling a polynomial with invertible constant term](../PolynomialConstantCancellation.lean).
Under the degree and normalization assumptions the same data determine the theta identity.

[PolynomialRows](PolynomialRows.lean) connects fixed-degree polynomial evaluations and
derivatives to coded tables. [OddMapEvaluation](OddMapEvaluation.lean) and
[OddMapTests](OddMapTests.lean) give the curve and theta tests for these tables.

[OddMapQuadratic](OddMapQuadratic.lean) derives the unit conditions when the
modulus is odd and the speed has square −δ for invertible δ. It compares
the linear coefficient of P with δβ to determine the shift.

[OddMapComposition](OddMapComposition.lean) compares both orders of
composition using the [first two homogeneous rows](../PolynomialHomogeneousRows.lean).
Equality of the squared denominators fixes their signs at zero. A
single map with degree δ, speed squared −δ and denominator slope δβ
then gives the shift (n − z²)β at every commuting map of degree n
and speed z for which this equality holds. The slope vanishes at n = z².

[OddMapCommuting](OddMapCommuting.lean) derives equality of squares
from the polynomial cross product alone, using
[coprimality](../PolynomialHomogeneousCoprime.lean) and
[degree control](../PolynomialHomogeneousTop.lean) for homogeneous
substitution. `exists_common_shift` chooses one β for all such maps.

[OddMapCalibration](OddMapCalibration.lean) computes β from row one
by scalar multiplication with an inverse of δ. The computation
commutes with coefficient maps preserving natural scaling.
[OddMapFamily](OddMapFamily.lean) uses the resulting single table
entry to set the shift for all commuting maps in the chart.

[OddMapInfinity](OddMapInfinity.lean) obtains the leading relation
by comparing the top rows of the two sides of the curve equation.
[OddMapInput](OddMapInput.lean) therefore needs only a leading unit
of V. At unit speed `OddCoordinate.toOddMap` recovers the velocity
from the Jacobian using a scalar inverse.

[OddMapIntegral](OddMapIntegral.lean) also constructs the unique
velocity for nonzero speed over an integrally closed domain with
2 invertible. [Scalar divisibility](../PolynomialScalarDivisibility.lean)
cancels a polynomial with invertible constant coefficient modulo
the square of the speed. This calculation precedes reduction.

[OddMapDescent](OddMapDescent.lean) proves the motion and theta
equations over the fraction field and reflects them back to the
integral model. The three [cleared identities](OddMapReduction.lean)
then pass along any ring homomorphism. The speed may become zero.

[OddMapReducedTests](OddMapReducedTests.lean) applies the descended
equations to four coded tables. The theorem reads the shift from
row one and does not require a unit speed after reduction.

For the [denominator of a monomial](../PolynomialMonomialQuotient.lean),
the degree bound on V and the identity V = c X^ν P² force P = 1
when c and 2 are units and P(0) = 1. This also works over rings
with nilpotents if the identity holds there. The same
[sign test](../PolynomialConstantCancellation.lean) is used to
compare denominators of commuting maps.

In prime degree the monomial identity itself follows from the
[first motion equation](OddMapFrobenius.lean) when the speed
reduces to zero. [Triangular induction](../PolynomialPrimeDerivative.lean)
kills numerator rows 1 through p−1, then the unit top row kills
the derivative of the denominator. This works in characteristic p
without a reducedness assumption.

The [discriminant test](CubicSeparable.lean) reduces coprimality
of H and H′ to invertibility of 2 and a⁴ − 64.
[OddMapVelocity](OddMapVelocity.lean) bounds the velocity degree
from the Jacobian before reduction, then uses the second motion
equation to obtain a multiple of H^((p−1)/2).

[OddMapRamified](OddMapRamified.lean) supplies one integral velocity
and one residue unit b with b⁴ = 1. The numerator is b² X^p and
the velocity is b H^((p−1)/2) after reduction.
[CubicFrobenius](CubicFrobenius.lean) derives the coefficient
relations and the correction term for the original Y coordinate.

[OddMapJacobian](OddMapJacobian.lean) derives the scalar speed from
the curve equation and the degree bounds for a map between possibly
different cubics. Separability of the target gives divisibility by D.
The top coefficient of the numerator gives a unit at the top of D.

[OddMapTangent](OddMapTangent.lean) identifies that speed with D(0)
by evaluating the differentiated curve equation at zero. The linear
coefficient of V is its square. Over a reduced ring a zero linear
coefficient forces the full Jacobian to vanish.

[OddMapContraction](OddMapContraction.lean) removes a Frobenius
factor in characteristic p over an integral domain. It contracts
both coordinate polynomials and the [remaining velocity](../PolynomialFrobeniusFactors.lean).
The source parameter becomes u^p, and the target stays fixed.

[OddMapCommutingOrder](OddMapCommutingOrder.lean) compares the
[first possible nonzero row](../PolynomialHomogeneousOrder.lean)
of a composition in either order. At order k, a second tangent t
with t^k ≠ t forces that row to vanish over a domain.

[OddMapInert](OddMapInert.lean) removes two Frobenius factors
from a degree-p² map in a domain of characteristic p. The first
Jacobian vanishes by hypothesis. Commutation with a tangent moved by
Frobenius forces the second to vanish. The [linear case](OddMapLinear.lean)
determines the resulting multipliers.

[OddMapBaseChange](OddMapBaseChange.lean) specializes the integral
cover and the cleared commutation identity along a ring map.
[OddMapInertReduction](OddMapInertReduction.lean) uses a commuting
coordinate of reduced speed 2 + α, with α² a nonsquare in the prime
field. [QuadraticFrobenius](../QuadraticFrobenius.lean) shows why
Frobenius moves its tangent.

For arbitrary coefficient algebras,
[SignedTaylorRows](SignedTaylorRows.lean) passes a signed comparison
of raw derivatives to the rows weighted by p^i / i!, including after
a common rescaling of the variable. If the unit acts by reduction,
[QuadraticTaylorTerm](QuadraticTaylorTerm.lean) reads the signed
quadratic power that contributes at each even index.
[QuadraticTaylorProduct](QuadraticTaylorProduct.lean) sums those
contributions up to any retained index.
[SecondOrderTaylor](SecondOrderTaylor.lean) obtains the input
from a signed solution of the differential equations.
[RationalCurveSeries](RationalCurveSeries.lean) compares all
coefficients at once, including after a change of variable.
[SepticThreeSigned](SepticThreeSigned.lean) computes the scalar
used for the degree-seven curve at three.

[SignedTaylorReduction](SignedTaylorReduction.lean) derives the raw
comparison from equality in the divided-power table ring.

[OrdinaryPolynomialRows](OrdinaryPolynomialRows.lean) evaluates
the same certified rows on ordinary jets under a ring homomorphism.
The [vertical coordinate formula](CubicFrobenius.lean) retains the
horizontal correction for every power of a prime vanishing in the
target ring.

[OrdinaryLeadingPower](OrdinaryLeadingPower.lean) reads the first
possible nonzero coefficient of a reduced jet in iPRA. An arbitrary
multiple of X^ν is harmless at degree ν > 0 when X has order at
least two, as [the cubic iteration does](../FiniteSeries/CubicOrder.lean).

[OrdinaryFrobeniusAction](OrdinaryFrobeniusAction.lean) specializes
the action of the three coded polynomials V, P² and PD when V, P
and D have the Frobenius shape. [OrdinaryFrobeniusLeading](OrdinaryFrobeniusLeading.lean)
recovers the rows below and at the Frobenius degree in iPRA.

[TranslatedFrobeniusAction](TranslatedFrobeniusAction.lean)
combines the motion and leading-row calculations on a single set
of three tables. The result is the iPRA action test for a translated
coordinate. [OrdinaryModulus](OrdinaryModulus.lean) identifies the
characteristic relation in the target jet ring.

[TranslatedResidueAction](TranslatedResidueAction.lean) transports
the three polynomial shapes to the projected jet ring using
[coefficient divisibility](../PolynomialResidueTransfer.lean).
This requires that the projection kill the speed, that the first
reduction detect divisibility by it, and that its velocity multiplier
have a numeral representative.

[OddMapSign](OddMapSign.lean) compares the squared parameters by
evaluating the curve equation at one. For a monic numerator,
the leading coefficient alone gives the sign even at parameter zero.
[OddMapInertSign](OddMapInertSign.lean)
obtains a numeral representative for the multiplier when the reduced
parameter is nonzero and its square is fixed by the second Frobenius.

[TranslatedInertAction](TranslatedInertAction.lean) chooses the
velocity and sign on the integral model. It uses the [velocity comparison](OddMapVelocityAction.lean)
with a nonzero tangent whose half-power differs from one. For compatible tables it
then proves the action and its residue in iPRA, using
[projection of multiples of p](../FiniteSeries/ProjectDivisibleScale.lean).

[TranslatedOrbit](TranslatedOrbit.lean) uses one symmetry to select a
coordinate by averaging. The scalar action can come from a separate
map, as long as it acts on the same translated series.

[InitialPolynomialRows](InitialPolynomialRows.lean) composes a ring
map with evaluation at the initial coefficient and constructs fixed
sequences with prescribed constant rows.
[InertActionExistence](InertActionExistence.lean) uses these sequences
to obtain the scalar action without taking coefficient tables as inputs.

[OddActionExistence](OddActionExistence.lean) realizes the action
and theta identity of an odd map in one coefficient system. It
constructs the denominator table with a literal unit at its origin.

[SignedSquareAction](SignedSquareAction.lean) chooses a nonzero
residue term that works for every precision and every realization
of the model at full projection width p²−1.

[ProjectedCoordinate](ProjectedCoordinate.lean) expresses the two
translated coordinates as series in the selected parameter.
[TranslatedScalarInput](TranslatedScalarInput.lean) recovers the
parameter test from a full projected row, and
[TranslatedActionInput](TranslatedActionInput.lean) obtains that
row before conjugating the action.

[DescendedLinearOrbit](DescendedLinearOrbit.lean) transports the
lifted symmetry with speed l + mα through a coefficient map. Its
orbit of length p²−1 determines a change of coordinate over the base
when a linear retraction is available.

[MappedSlope](MappedSlope.lean) normalizes an element of the target ring
from a base preimage and an inverse scalar. It does not require a coded
denominator polynomial.

[OddMapSeries](OddMapSeries.lean) proves uniqueness of the horizontal
formal series of the translated cubic at a prescribed nonzero tangent
over a characteristic-zero domain. It uses the general
[Euler equation](../PowerSeries/EulerUniqueness.lean) for the difference
of two solutions.

[OddMapSeriesAction](OddMapSeriesAction.lean) acts on the formal
horizontal series by evaluating the two polynomials and cancelling
the denominator unit. [OddMapCommutation](OddMapCommutation.lean)
deduces the polynomial commutation identity for two odd coordinates
with nonzero speeds in a characteristic-zero domain.

[OddMapRegular](OddMapRegular.lean) rules out zero speed for a
nonconstant reduced coordinate in characteristic zero. A
[residue map](../ResidueCharacteristic.lean) of characteristic p
with p nonzero in the source domain supplies characteristic zero
and hence commutation of any two odd coordinates.

[OddMapVelocityAction](OddMapVelocityAction.lean) differentiates the
two orders of composition and cancels the first speed over the source
domain. The normalized velocity transforms by factors with the same
constant term, the square of the second speed.

[OddMapInertVelocity](OddMapInertVelocity.lean) shows that the
contracted velocity vanishes at zero when Frobenius moves the speed
of the second map. Its square may be fixed. The argument uses
[leading terms under substitution](../PowerSeries/SubstitutionOrder.lean)
after reducing the formal identity.

[OddMapInertExtension](OddMapInertExtension.lean) lets the second
coordinate live over a characteristic-zero extension. Both reductions
land in the same domain. It tests the velocity over the extension,
then completes the two contractions on the base cover and chooses a
numeral sign for the action.

[OddMapQuadraticSpeed](OddMapQuadraticSpeed.lean) uses the nontrivial
Frobenius action on a quadratic generator to supply both the inert
speed and the symmetry identities from one odd coordinate.

[TangentCoordinate](TangentCoordinate.lean) stores the pullback
using just the tangent. [InertTangent.of_nonsquare](OddMapQuadraticSpeed.lean)
applies the [nonresidue power test](../QuadraticFrobenius.lean) before
adjoining a square root. A symmetry over the base ring suffices even
when its speed exists only after extension.

[TangentRealization](TangentRealization.lean) transports a horizontal
coordinate over a ground ring along an initial-row map. A square root
in the target tables gives the motion and theta identities. The
denominator slope has a source code by construction.

[KummerRelation](KummerRelation.lean) gives the symmetric equation
relating the horizontal coordinates of two points and their sum or
difference. [KummerSpeeds](KummerSpeeds.lean) compares the squares of
the three differential terms by the discriminant identity and proves
that the third speed is determined up to the choice of sign.

[KummerSeries](KummerSeries.lean) identifies the pullback multiplier
from the tangent at zero. [KummerAddition](KummerAddition.lean)
uses this test to recover the sum from the known difference.
[KummerMultiples](KummerMultiples.lean) constructs all consecutive
multiples as formal series and proves the doubling and odd-step
identities for any representatives with the required speeds.

[KummerHomogeneous](KummerHomogeneous.lean) clears the addition
relation for two fractions. [KummerCoprime](KummerCoprime.lean)
proves that both binary steps preserve coprimality when the
discriminant factor is a unit, by testing in residue fields.

[KummerDegree](KummerDegree.lean) tracks both coefficients at
degree n². [KummerFraction](KummerFraction.lean) combines these
bounds with coprimality, normalization and the series representative.
[KummerRecursion](KummerRecursion.lean) obtains such a fraction for
every positive integer by strong induction using the two binary steps.

[KummerCoordinate](KummerCoordinate.lean) reverses the formal
chain rule to recover the polynomial pullback. For each positive odd
integer n it constructs an odd coordinate of speed n, monic numerator
of degree n² and denominator square root of degree at most (n²−1)/2.

[RamifiedThetaData](RamifiedThetaData.lean) packages the speed,
correction and derivative factor for the prime-row calculation in
any modular coefficient system. [DescendedSepticData](DescendedSepticData.lean)
obtains such a certificate from the four arrays of the marked
degree-seven map.

[RamifiedActionExistence](RamifiedActionExistence.lean) chooses the leading multiplier of a prime-degree odd coordinate in the prime residue field. At any precision where projection kills the speed, a realization of the integral model supplies the iPRA scalar action.

[TableWeakening](TableWeakening.lean) maps the table ring to any context that preserves the original derivations. [CurveThetaContext](CurveThetaContext.lean) transports the theta identity along this map.

[PolynomialRowAction](PolynomialRowAction.lean) constructs rows for 1 + ρQ from the rows of Q and proves the exact initial code. The factorization in [PolynomialResidueTransfer](../PolynomialResidueTransfer.lean) supplies such a Q for normalized lifts of 1.

[RamifiedDenominatorRows](RamifiedDenominatorRows.lean) extracts a denominator code and a correction from a normalized residue and a factor of the speed. [RamifiedThetaExistence](RamifiedThetaExistence.lean) uses prime reduction and the integral velocity to prove the full theta test for this code.

[TableScaledDifference](TableScaledDifference.lean) reads an exact equality of scaled coefficient codes from a constant-table identity modulo a principal ideal. It uses the unit reduction law and applies at any positive table length.

[PrincipalTableLift](PrincipalTableLift.lean) uses an iPRA bound on the precision to realize a model with principal residue kernel in a divided-power table. It treats both a kernel generated by p and a generator squaring to −p.

[TablePolynomialScalar](TablePolynomialScalar.lean) interprets an integer polynomial on scalar codes. The [contractive iteration](../../AnalyticNumberTheory/ModularArithmetic/ContractiveIteration.lean) then gives a solution of x = b + pH(x) modulo p^k for a variable precision term k.

[ScalarSquareClass](ScalarSquareClass.lean) constructs a square root of
every scalar unit in a positive-length table containing a square root
of a nonsquare. At an odd internal prime it first recovers a root of
the primitive lift, then raises that root to a bounded logarithm and
cancels an explicit square factor. [SepticSquareInteger](SepticSquareInteger.lean)
uses this construction at every positive precision for the change of
scale and the rescaled integer recurrence.

[ScalarSquareExtension](ScalarSquareExtension.lean) takes square roots
of unit ratios at an odd prime in an algebra containing a square root
of a nonsquare residue. [SepticSquareScale](SepticSquareScale.lean)
uses the square root K of seven to solve 3w² = −2. With z = wa the
curve has z⁴ = 28, z²a² = −42 and z²h = 2p.

[TableHensel](TableHensel.lean) lifts a simple root of an integer polynomial modulo a fixed prime to a scalar at every positive precision term. [HenselContraction](../HenselContraction.lean) proves the Taylor identity over any commutative target ring where the chosen derivative inverse is a unit.

[TableSimpleLift](TableSimpleLift.lean) realizes a coefficient ring given by one simple residue root and fractions of polynomial values. [TableScalarUnits](TableScalarUnits.lean) proves invertibility of every denominator nonzero at that root by iterating the equation for an inverse.

[TableQuadraticLift](TableQuadraticLift.lean) extends a simple presentation to a ramified quadratic basis at arbitrary positive precision using a prescribed coded square root of −p.

[SepticLocalTangent](SepticLocalTangent.lean) constructs the smooth degree-seven coordinate from the prime conditions alone.

[SepticTangent](SepticTangent.lean) proves the complete tangent-coordinate conditions at degree seven over any commutative ring with k² = 7 and a² = 3k. The explicit Bézout identity and pullback use no square root of −1.

[MonicFourthRoot](MonicFourthRoot.lean) constructs a fourth root of every unit at odd prime-power precision by a split degree-four extension of a weighted monic algebra.

[FourthRootLift](FourthRootLift.lean) corrects a fourth power across a nilpotent error using two quadratic corrections. [PrimePowerFourthRoot](PrimePowerFourthRoot.lean) reads the corrected identity on coefficient codes at an arbitrary positive prime-power precision.

[SepticThreeMonic](SepticThreeMonic.lean) constructs the coefficients
at 3 from the relation 2X⁸ = −3 for any implementation of the monic
coefficient operations. [SepticThreeResidue](SepticThreeResidue.lean)
turns the fourth-power identity into the prime-square residue for the
computed ordinate in any admissible monic quotient.

[SepticUnitExtension](SepticUnitExtension.lean) gives the degree-seven
tangent over the extension by a fourth root of 63. The identity
z = v²/3 gives z² = 7 and v² = 3z without another adjunction.
For every odd prime term away from 3 and 7, the resulting coefficients
work at all positive prime-power precisions and all table lengths.

[MonicSquareAction](MonicSquareAction.lean) chooses the sign of the
square action before the precision or the coefficient ring. The
Frobenius index p² is independent of the residue algebra's width.
Full reduction works with any admissible packed monic relation.
The weighted degree p²−1 case also gives the original projection
to the truncated polynomial ring.

[PolynomialResidueUnit](PolynomialResidueUnit.lean) supplies the
denominator inverses for [SepticUnramifiedModel](SepticUnramifiedModel.lean).
[SepticSquareAction](SepticSquareAction.lean) gives the full signed
action for the three quartic classes at −7, with one sign for all
precisions and all weights.

[DescendedActionInput](DescendedActionInput.lean) passes the signed
action through a descended orbit to the parameter coefficient test.
The leading index p² is independent of both the coefficient dimension
and the monic relation in the full reduction.

[PrimitiveQuarter](../../AnalyticNumberTheory/ModularArithmetic/PrimitiveQuarter.lean)
computes a fourth root of unity for a variable prime congruent to one
modulo four. [SepticSquareOrbit](SepticSquareOrbit.lean) uses it to
construct the separated orbit given the internal nonsquare test for −7.

[ScalarImaginaryUnit](ScalarImaginaryUnit.lean) negates a represented
square at prime powers with p congruent to 1 modulo 4. When the speed
is already present, [InternalTangent](InternalTangent.lean) constructs
the motion and theta tests without a further algebra extension.

[SepticInternalTests](SepticInternalTests.lean) realizes the speed,
motion and theta test inside the quartic extension.
 The denominator polynomial has linear term 2K with K = a²/3.
 [QuadraticWeightSlope](QuadraticWeightSlope.lean) proves 7h = −pK
 for the correction used in that very test. The logarithm, twist and
 network construction retain this equation in coefficient codes.
[InternalQuadraticInput](InternalQuadraticInput.lean) uses the primitive
quadratic orbit and the full projection to obtain the parameter input.
[SepticSquareInput](SepticSquareInput.lean) supplies both actions at
the computed root for the classes 5, 13 and 17 modulo 28.

[FilteredParameter](FilteredParameter.lean) lifts the filtered
curve action to a dilation and an integral parameter equation.
[SepticSquareParameter](SepticSquareParameter.lean) applies the
result in the quartic algebra at every fixed prime congruent to
5, 13 or 17 modulo 28.

[CurveDilationIndex](CurveDilationIndex.lean) restores index
divisibility before the coordinate change at any scale X. Use a
given change, a symmetry at the same width or a symmetry over a
split extension.

[TranslatedDilation](TranslatedDilation.lean) characterizes dilation
of a principal series by index divisibility. For a translated cubic
it transfers divisibility of the rescaled Y coordinate to a
dilation witness for X.

## Projected logarithmic differentials

[ProjectedVelocity](ProjectedVelocity.lean) derives the velocity from the
coordinate change. [ProjectedDifferentials](ProjectedDifferentials.lean)
constructs its reciprocal and the signed horizontal differential.
[ProjectedOmegaLaw](ProjectedOmegaLaw.lean) uses the input coefficient
test to divide the exceptional reciprocal coefficient by p.

[ProjectedLogSecond](ProjectedLogSecond.lean) gives the second derivative
equation with a free coefficient width and a parameter satisfying
X^(p²−1) = pU. The projection period is independent of that width.

## Quadratic corrections and integral twists

[TranslatedTaylor](TranslatedTaylor.lean) compares substitution in the
cleared and ordinary curve histories. [TranslatedTaylorSlope](TranslatedTaylorSlope.lean)
uses the velocity to compute the logarithmic derivative after substitution.
[TranslatedSplitCurve](TranslatedSplitCurve.lean) separates the quadratic
term and evaluates the resulting series on a linear form.
[TranslatedCurveProgram](TranslatedCurveProgram.lean) computes the corresponding
prefactor from a correction and proves the factorization under degree divisibility.

[TranslatedCurveProduct](TranslatedCurveProduct.lean) expresses the
jet product of the program as evaluations of one curve series on
supported linear forms. A single rescaling of that series then
determines the rescaling of any power of the full product.

[PackedCurveTwist](PackedCurveTwist.lean) transports an integral
twist when the coefficient map takes `X` to `Y`. Both curve constants
are then obtained from the same coefficient lists evaluated at `Y`.

[TranslatedMatrixPower](TranslatedMatrixPower.lean) separates the
dilated prefactor from a power of the matrix product when all row
multiplicities agree. At positive multiplicity an integral prefactor
and a scaled rational reading of that product give each supported
coefficient through degree `d`.

[TranslatedCurveTwist](TranslatedCurveTwist.lean) uses the quadratic
field to choose the speed and inverse norm. Given the integral twist
in the translated extension it recovers the twist for the packed
curve constants.

[TranslatedGrid](TranslatedGrid.lean) computes a rational table for
the matrix product from a single jet identity at an odd prime.
[TranslatedRescale](TranslatedRescale.lean) pulls the prefactor back
by the inverse unit. If `z^g = b` and `d = gj`, it recovers the
degree-`d` target by dividing the reading by `b^j`. It also covers
the case in which both the reading and target vanish.

[TranslatedFourierBlock](TranslatedFourierBlock.lean) uses the grid
at multiplier one to read a product at inverse multiplier `c⁻¹`.
When `z^g = b` and `d = gj`, divide the raw reading by `(c^g b)^j`.
A zero reading with zero target works in any positive degree.

[CurveThetaCalibration](CurveThetaCalibration.lean) recovers the
correction `2P′(0)` from the theta test with `P(0) = 1` at the zero
initial point. If the linear coefficient comes from the base and the
exponent is invertible, the base parameter gives the same correction.

[HorizontalMotion](HorizontalMotion.lean) solves the second-order
equation with zero initial data. [HorizontalRescale](HorizontalRescale.lean)
uses the square of the speed to compute the weighted coordinate.
[HorizontalThetaTest](HorizontalThetaTest.lean) transports the base
test to the target speed under a compatible coefficient map.

[HorizontalThetaFormula](HorizontalThetaFormula.lean) relates the
horizontal theta test to a reduced table equation for `D = P(X)`.
Its first derivative uses the extra row of the curve history.

[RamifiedSampleAction](RamifiedSampleAction.lean) takes an odd prime
`p`, `d ≥ 1` and `quadraticActionTest` through degree `d+t` at precision
`2d+t`, where `t = 2p²+2p`. It obtains the unit `b` and the scalar
action at degree `d` and precision `2d`. The multiplier is expressed
as the product `X^(p−1)(−b)`.

[TableSlopeRestriction](TableSlopeRestriction.lean) turns an equality
at length `N+1` into value and tangent equalities at length `N`.
[ThetaCoordinateExpressions](ThetaCoordinateExpressions.lean) gives
the numerator and its derivative in any commutative ring.
[ThetaPolynomialAction](ThetaPolynomialAction.lean) applies the
calculation to a theta polynomial test with zero offset, constant
parameters and `X′ = rV` for invertible `r`. The two resulting
identities have denominators cleared and allow `m = 0`.

[ThetaMotionCoordinates](ThetaMotionCoordinates.lean) derives both
coordinate equations for motions at speeds one and a unit `z`.
[CurveThetaCoordinates](CurveThetaCoordinates.lean) takes a theta
test at length `d+2` for the zero initial point and returns the
equations on the curve history through degree `d`.
[WeightedThetaCoordinates](WeightedThetaCoordinates.lean) gives
the ordinary jet equations for multiplicative weights starting at
one. The third derivative sum can be empty.

[JetPolynomialTest](JetPolynomialTest.lean) expresses a jet certificate
by two equalities of reduced rows. Differentiate before truncating.
[RamifiedSamplePolynomial](RamifiedSamplePolynomial.lean) takes
`A(0) = 0`, `B(0) = 1` and two differential identities on the curve
or at the indeterminate. For odd prime `p` and `d ≥ 1` it constructs
the action in `quadraticActionTest` at the required longer length.

[OrdinaryTaylorComposition](OrdinaryTaylorComposition.lean) handles
Taylor substitution for any term count, including zero, in both
the rational map and theta actions.
[ThetaActionExpressions](ThetaActionExpressions.lean) gives the two
numerators used in [ThetaJetAction](ThetaJetAction.lean).
[TranslatedThetaAction](TranslatedThetaAction.lean) derives
`Y(zT) = g(Y(T))` through degree `d ≥ 1` for odd prime `p`, unit
speed `z` and `P(0) = 1` from a theta test of length `d+2` at the
zero initial point. The modulus stays fixed.

[NegativeRootInverse](NegativeRootInverse.lean) turns `z² = −δ`
and `jδ ≡ 1 mod q` into the inverse speed `−jz`.
[HorizontalThetaAction](HorizontalThetaAction.lean) transports
a normalized horizontal formula from the source algebra to the
one containing `z`. For odd prime `p` and `d ≥ 1`, the length-`d+2`
formula yields a degree-`d` translated action, the denominator's
constant and linear rows, and the length-`d` theta test.

[InertSampleAction](InertSampleAction.lean) takes the symmetry
through degree `d ≥ 1` for an odd inert prime. It derives the
leading row when `p² ≤ d` by extending the reduced multiplication
series. [InertScalarReduction](InertScalarReduction.lean) shows
that the chosen scalar can be computed at width one from the
constant residue before forming the weighted relation.

[TranslatedCurveUnits](TranslatedCurveUnits.lean) proves that the corrected
curve and the two exponential factors have unit constant coefficient.
[TranslatedSplitSlope](TranslatedSplitSlope.lean) and
[TranslatedFormSlope](TranslatedFormSlope.lean) compare their Euler
derivatives after evaluation on a linear form.
[TranslatedCorrectionIndex](TranslatedCorrectionIndex.lean) extracts the
correction index from these equations.
[TranslatedEulerProduct](TranslatedEulerProduct.lean) handles the prime
and prime-square dilations. [TranslatedTwistDivisibility](TranslatedTwistDivisibility.lean)
cancels the unit in the twisted product.

[TranslatedSeries](TranslatedSeries.lean) constructs the corrected curve
series. [TranslatedTheta](TranslatedTheta.lean) proves the addition and
quotient laws. [TranslatedFactor](TranslatedFactor.lean) identifies the
polynomial factor after a speed change. The induction in
[CurveMixedGrid](CurveMixedGrid.lean) extends the two starting ratios to
every mixed speed.

[InternalQuadraticTwist](InternalQuadraticTwist.lean) chooses a primitive
lift and an inverse norm from a nonsplit quadratic symmetry inside the
coefficient algebra. [SepticSquareTwist](SepticSquareTwist.lean) applies
this to the quartic parameter at primes congruent to 5, 13 or 17 modulo 28.

## Reading the projected logarithm

[ProjectedLogHistory](ProjectedLogHistory.lean) computes the leading
scalar directly from the horizontal derivative at order p−1.
[FilteredLogHistory](FilteredLogHistory.lean) gives the full reduced
series for every positive truncation order, including those too short
to contain that derivative. [SepticSquareLog](SepticSquareLog.lean)
combines this projection with the second derivative and integral twist
in one quartic algebra.

## From the second derivative to slope coefficients

[TranslatedSlope](TranslatedSlope.lean) computes the two initial rows
and the rows above degree two, including the shift of the degree class.
[ProjectedLogRows](ProjectedLogRows.lean) compares the logarithmic and
slope coefficients at arbitrary rescaling element and positive period.
The inert specialization reads all degrees above p in one formula.

## The correction program at quartic primes

[LogCorrectionProgram](LogCorrectionProgram.lean) packages a bounded
coefficient proof as a single program. The output supplies the order
bound, the [slope equations](TranslatedSlopeRows.lean) and the
[projected table](../FiniteSeries/ProjectedTable.lean).
[SepticSquareCorrection](SepticSquareCorrection.lean) constructs this
program and the twist for the same quartic parameter at each fixed
prime in the classes 5, 13 and 17 modulo 28.

## Fourier matrices at the quartic primes

[SepticSquareFourier](SepticSquareFourier.lean) applies the same
correction program to every copied Fourier matrix. The lifted Taylor
rows have the required order. Their projections are the odd-gap
series whenever the truncation order is below the cutoff power.
The root can be arbitrary for these two identities.

## A full orbit in the quartic algebra

[QuadraticOrbit](../FiniteSeries/QuadraticOrbit.lean) lifts the
quadratic generator to a separated orbit of order p²−1.
[SepticSquareOrbit](SepticSquareOrbit.lean) constructs the required
square root of −7 in the quartic algebra for each positive precision
and every multiplier u.

### Keep the inverse norm with the twist

[InternalQuadraticTwist](InternalQuadraticTwist.lean) now returns a
[squareIntegralTwist](../FiniteSeries/SquareIntegralTwist.lean).
The speed is recorded before lifting. Its lift gives the integral
quotient, and the same witness retains nondivisibility of the weight
and the inverse-norm residue required by the quadratic Euler test.
[SepticSquareCorrection](SepticSquareCorrection.lean) carries all
three facts alongside the slope rows for the same curve.

[ScalarActionLeading](ScalarActionLeading.lean) transfers the leading
row from the generator of a binomial algebra to a root of the same
relation. [ProjectedScalarAction](ProjectedScalarAction.lean) reduces
the projected action to this calculation in characteristic p.
[SepticSquareLeading](SepticSquareLeading.lean) specializes the source
to the four coordinates of the ring with A⁴ = 63.

The hypothesis [QuarticAction](SepticSquareAction.lean) asks for one
unit multiplier independent of the truncation order. At each positive
order d it requires the projected action only at precision 2d. The
construction from the unramified model supplies it for a numeral prime.
[KummerSquareModel](KummerSquareModel.lean) (`quartic_action_of_prime`)
supplies it for every prime term in the classes 5, 13 and 17 modulo 28,
from the numerator of degree p² of the multiplication map built by the
binary Kummer recursion inside the theory.
[KummerLadderDegree](KummerLadderDegree.lean) states the degree bound for
multiplication by any m < 2^K on the curve y² + axy = x + x³, for every
packet of odd modulus and every parameter a: the last pair (B, V) of the
ladder satisfies T^(2K)·(V(x) − x_m·B(x)) = 0, both vanish above m², and for
odd m the numerator V is monic of degree m² while B has no term there.
The parameter, twist, logarithm, correction and Fourier arguments use
only this hypothesis and the internal primality and class tests.

[SepticSquareIndex](SepticSquareIndex.lean) packages the orbit,
divisibility, parameter power, inverse and projected table before any
network is chosen. Given the index and the internal prime tests, it
also computes the rational rescaling and its inverse.

## Computing the theta constant

[ThetaDenominator](ThetaDenominator.lean) uses the derivative of the curve
congruence to obtain divisibility by P². [ThetaInfinity](ThetaInfinity.lean)
bounds the degree after subtracting the top term. [ThetaConstant](ThetaConstant.lean)
combines the two calculations and reads the constant at zero.

## The degree-seven map at three

[TableBinomialNumeral](TableBinomialNumeral.lean) expands a finite
Leibniz sum at a numeral index. [CurveNinthPolynomial](CurveNinthPolynomial.lean)
and [CurveNinth](CurveNinth.lean) evaluate the ninth derivative.
[SepticSquareResidue](SepticSquareResidue.lean) verifies its congruence.
[NumeralNorm](NumeralNorm.lean) and [SepticNorm](SepticNorm.lean)
give the primitive lift for the speed 1 + α.

[SepticThreeLifts](SepticThreeLifts.lean) and [SepticThreeCurve](SepticThreeCurve.lean)
construct a² = 3K and K² = 7. [SepticThreeTransport](SepticThreeTransport.lean)
transfers those identities with the correction 7h = −3K.
[SepticTables](SepticTables.lean) and [SepticScalars](SepticScalars.lean)
supply the polynomial coefficients and the corresponding scalar tests.

## Perturbing unit squares

[SquarePerturbation](SquarePerturbation.lean) returns the correction
to the root as a multiple of the nilpotent parameter.
[ShiftedSquareUnits](ShiftedSquareUnits.lean) supplies inverses of
the squares in two successive shifted extensions.

[FifthTrace](FifthTrace.lean) lifts the trace of a fifth root using
2X⁸ = −3. [FifthDiscriminant](FifthDiscriminant.lean) uses the first
correction to solve the second quadratic. [FifthRoot](FifthRoot.lean)
takes the half-sum and verifies its power and cyclotomic identities.

[FifthCycle](FifthCycle.lean) returns the cyclotomic sum to the coefficient algebra.
[FifthSeparation](FifthSeparation.lean) computes an inverse for one minus the root when five is invertible.
[FifthWitness](FifthWitness.lean) proves both equations and the fifth power for the same normalized element.

## Dependence on the square of the curve parameter

[TableDifferenceSystem](TableDifferenceSystem.lean) gives uniqueness
when the differences of two solutions satisfy a homogeneous linear
system. [ThetaSecondOrder](ThetaSecondOrder.lean) applies it to the
horizontal coordinate and velocity. [CurveSecondOrder](CurveSecondOrder.lean)
shows that the theta table for the translated curve depends on a² and b.

[ScalarQuadraticIteration](ScalarQuadraticIteration.lean) evaluates the quadratic iteration on natural residues. [ScalarSquareLift](ScalarSquareLift.lean) recovers the selected square root of seven from this scalar program.

For signed integer derivatives, [SignedConvolution](SignedConvolution.lean)
computes the binomial product before any modulus is chosen.
[SignedConvolutionImage](SignedConvolutionImage.lean) identifies its
image with the modular convolution using only the two input prefixes.

[SignedHistory](SignedHistory.lean) stores integer derivatives for
X″ = b + 6X² + CX, V′ = X and T′ = −VT with X, X′ and V initially
zero and T initially one. The forcing b is a natural number and C
is a signed integer. The modulus is chosen only when reading
the [columns](SignedRows.lean). The [linear](SignedLinearRows.lean)
and [product](SignedProductRows.lean) equations give
[integer_second_order](SignedTheta.lean) at every truncation.

[SignedThetaColumn](SignedThetaColumn.lean) proves that extending
the derivative history preserves the signed theta sequence and that
an equal stored column can replace the final component.
[SignedParameter](SignedParameter.lean) interprets negative multiples
of an integer pair in any modular coefficient algebra.

[SignedColumnResidue](SignedColumnResidue.lean) compares the two ways
to read a signed pair, directly as a difference or through its rational
residue. The equality of entire columns works for any forcing term.
[IntegerRescaleRows](IntegerRescaleRows.lean) applies the resulting
identity to all derivatives in the factorial-weighted series.
[SepticSquareInteger](SepticSquareInteger.lean) gives those rows and
the inverse scale for the quartic classes with the same integer
recurrence used at three.

[SecondOrderRescale](SecondOrderRescale.lean) changes variables by
Z ↦ zZ in the differential system. Multiplying the horizontal coordinate
by z² changes the forcing to bz⁴ and the linear coefficient to Cz².
[CurveIntegerRescale](CurveIntegerRescale.lean) identifies the new theta
column with an integer history when these parameters come from integers.
The proof uses no inverse of z.

[SepticGridInput](SepticGridInput.lean) proves the input comparison
at every prime at least three. [SepticGridPower](SepticGridPower.lean)
uses it to read positive powers of the period p²−1 product with a
common integral prefactor.

[SepticSquareSeries](SepticSquareSeries.lean) identifies the rescaled
quartic curve for primes congruent to 5, 13 or 17 modulo 28 with the
same rational table used at three. Its exponential factor is exp(2Z²).

[SepticThreeInteger](SepticThreeInteger.lean) rescales by a fourth
root of 28. This gives forcing 56 and linear coefficient −42.
[IntegerRescaleEntry](IntegerRescaleEntry.lean) and
[SepticThreeCorrectionCode](SepticThreeCorrectionCode.lean) extract
the stored derivatives and the transformed quadratic numerator.

[TranslatedInertData](TranslatedInertData.lean) supplies the coefficient
extension and the speed of the inert tests at every odd prime p with
x² + δ rootless modulo p (`translated_inert_data`): over the weighted
packet of degree `inertDegree p` with the unit (q−1)·b⁻¹, the translated
extension has the split forward map and the linear retraction, and
`translatedSpeed` is normalized with square −δ. The statement has the
form of the hypotheses `data`, `hα`, `sqα` of the inert criteria.

[ProjectedSpeedSquare](ProjectedSpeedSquare.lean) states the vanishing of
the multiplication series of p below p², modulo p, for every discriminant
(`projected_prime_square_of_speed`): the hypotheses are an odd prime p,
x² + δ rootless modulo p, a unit-fixed α with α² = −δ at precision p^k and
a series realizing the speed α on the translated coordinate.
[ProjectedPrimeSquare](ProjectedPrimeSquare.lean) is the case of the
fourth root of 63 with δ = 7, where the speed is constructed.

[TranslatedInertSeeds](TranslatedInertSeeds.lean) adds the generator
(`translated_inert_seeds`): with the speed of TranslatedInertData,
QuadraticSeeds.quadratic_seeds gives Z = l + m·α with its inverse norm
and both residue tests. The conclusion lists, in the form of the
hypotheses of the inert criterion, the first four conjuncts of `data`
and `hα`, `sqα`, `hl`, `hm`, `hc`, `inv`.

[KummerSquareModel](KummerSquareModel.lean) constructs the numerator
and denominator in `square_rows_of_ladder`. To calculate the leading
coefficient, the identity between the two series only needs to hold
through row 2p². [SepticSquareUnit](SepticSquareUnit.lean) uses the
[finite-series calculation](../FiniteSeries/SquareLeadingModel.lean)
to separate the numerator degree from the number of retained rows.
[SepticSquareRows](SepticSquareRows.lean) applies it at degree p² and
at the full retained degree.

[KummerHeightTwo](KummerHeightTwo.lean) proves `prime_leading_square`
for any packet of modulus p and any parameter. If the multiplication
series of an odd prime p vanishes below p², its coefficient at p²
squares to one. The theorem `speed_leading_square` uses
[ProjectedSpeedSquare](ProjectedSpeedSquare.lean) to deduce both
conclusions from an action of a square root of −δ.

[ReducedRowDescent](ReducedRowDescent.lean) moves these statements from a
coefficient extension to the base packet: a vanishing row of the reduced
multiplication series of p over the extension is a vanishing row over the
base (`reduced_row_descent`, `reduced_vanish_descent`, by
FiniteSeries/DivisibleDescent), and `base_leading_square` concludes for
the base packet from an action of a square root of −δ over the extension.

[WeightedLeadingScalar](WeightedLeadingScalar.lean) makes that coefficient a
scalar: with a nilpotent generator, the coefficient at p² is c·1 for its
constant coordinate c, and c² ≡ 1 modulo p (`prime_leading_scalar`). For a
weighted packet and an extension carrying a square root of −δ,
`weighted_leading_scalar` gives the vanishing below p² and the scalar
coefficient of the reduced series, and `weighted_curve_action` states it
as a `projectedCurveAction` at the index `inertDegree p` with c nonzero
modulo p. ReducedRowDescent now also has the descent for arbitrary
reductions modulo p (`reduced_row_descent_hom`,
`reduced_vanish_descent_hom`).

[InertWeightedAction](InertWeightedAction.lean) states it for the packet of
the inert criterion: `inertLeadingScalar p D a` is the scalar b, defined
before the packet; in the weighted packet with unit −1/b,
`inert_weighted_action` proves b nonzero modulo p and `scalarCurveAction`
with scalar b from the action of the square root of −δ. The rows up to p²
do not depend on the length of the series (`scalar_action_rows`,
`scalar_vanish_length`), so `inert_action_at_length` gives the same at
every length from the reduced vanishing at one length ≥ 2p² + 2p
(`weighted_reduced_vanish`, `weighted_action_of_vanish`).

[InertActionInputs](InertActionInputs.lean): from one statement on the
reduced curve (the multiplication series of p vanishes below p² over the
truncated polynomial algebra, at one length ≥ 2p² + 2p),
`inert_action_inputs` derives every hypothesis of the action form of the
inert criterion other than the action of the speed and the theta data:
the scalar, the packet, the translated extension with its maps, the speed,
the generator with its residue tests, and the action of p.

[QuadraticActionTransport](QuadraticActionTransport.lean): an action on
the translated coordinate passes through every coefficient homomorphism
(`speed_action_map`); the quadratic packet w² = −δ maps into any packet
with a normalized square root α of −δ, with w ↦ α (`quadratic_inclusion`);
so the action of w over the quadratic packet gives the action of α at the
image of the parameter (`quadratic_action_transport`,
`quadratic_action_at`), and scalar parameters are such images
(`scalar_parameter_image`).

[InertScalarInputs](InertScalarInputs.lean): for a scalar parameter,
`inert_scalar_inputs` derives every hypothesis of the action form of the
inert criterion other than the theta data from the action of w = √−δ over
the quadratic packet (ℤ/p^k)[w]/(w² + δ), given at precision p^(e+e) and
length e ≥ 2p² + 2p and at precision p^(d+d) and length d;
`scalar_reduction`: the reduction of a scalar vector does not depend on
the modulus.

[InertThetaScalars](InertThetaScalars.lean): when the constant of the theta
test is a scalar e₀·1, the scalar w = (−e₀/2)·1 and the coefficient
h = (p·w/(2δ))·1 satisfy the normalization, −e = 2w and the balance
p·w + α²·H = δ·H of the inert criterion (`theta_scalar_balance`,
`inert_theta_scalars`); `scale_of_rem`: scalars with equal remainders
scale alike.

[NullSpeedVanishing](NullSpeedVanishing.lean): the projections at any
width I ≤ D of two actions realized on the translated coordinate commute
(`projected_width_commute`), the projected series has no constant term and
linear row the projection of its multiplier
(`projected_width_realization`), and if that projection is zero the
projected series vanishes below p (`projected_null_speed_vanish`). This is
the vanishing part of the residue test of the ramified case.

[ProjectedCompositions](ProjectedCompositions.lean): two compositions of
realized actions whose multipliers have equal products agree modulo p row
by row (`translated_compositions_agree`), also for the projected series
at any width (`projected_width_compositions`), and one vanishes below M
when the other does (`projected_composition_vanish`).

[RamifiedLeading](RamifiedLeading.lean): for a multiplier s with s·s = −p
whose projection at a width I vanishes, acting by a series f:
`ramified_leading_product` proves that the projected series vanishes below
p, that the projected multiplication by p has the scalar coefficient c·1
at p² with c² ≡ 1, and that the coefficient β of the projected series at
p satisfies β·β^p = ((q − 1)·c)·1; `ramified_scalar_nonzero`: a scalar
β = b·1 then has b nonzero modulo p.

[RamifiedMultiplier](RamifiedMultiplier.lean): in the weighted packet
X^(2I) = p·u with u = −j², j·b ≡ 1, the element (−b)·X^I is fixed by the
unit, squares to −p and projects to zero at the width I, and the
generator of the projected packet is nilpotent (`ramified_multiplier`).
[RamifiedQuadratic](RamifiedQuadratic.lean) takes an action of `w`
on the translated coordinate for any curve parameter `a₀` in
`(ℤ/p^k)[w]/(w²+p)`. For odd prime `p` and `2p²+2p ≤ d < k`,
`ramified_quadratic_action` proves that the constant coordinate `b`
of coefficient `p` is a unit. It gives `scalarCurveAction` at the
parameter obtained by evaluating `w` at `−b X^(p−1)`.

[InertModelInputs](InertModelInputs.lean): `inert_scalar_inputs_of_model`
composes `exists_translated_odd_tests` with `inert_scalar_inputs`: from an
odd rational map (`OddIdentities`) over a ring with homomorphisms to the
table rings of the quadratic packets at two precisions, every hypothesis
of the action form of the inert criterion other than the theta data, and
the theta test of the map over the quadratic packet.

[InertModelTests](InertModelTests.lean): `inert_tests_of_model` adds the
action of the speed and the theta test over the translated extension: the
realization of the model over the quadratic packet is pushed forward by
`initialMap` along the evaluation at the speed, and
`exists_translated_odd_tests` applies there. From an odd rational map
realized over the quadratic packet at two precisions it returns every
hypothesis of the action form of the inert criterion except the three
scalar conditions of the theta data.

[LemniscaticInert](LemniscaticInert.lean): an instance with no hypothesis on
the curve. The automorphism (x, y) ↦ (−x, iy) of y² = x³ + x is the odd
rational map with numerator −X, denominator 1 and velocity i
(`gaussian_odd_identities`), realized over the quadratic packet w² = −1
(`quadratic_generator_square`). `lemniscatic_inert_tests`: for every odd
prime with x² + 1 rootless and every length, the hypotheses of the action
form of the inert criterion other than the three scalar conditions of the
theta data hold for a = 0 and δ = 1.

[LemniscaticTheta](LemniscaticTheta.lean): `lemniscatic_inert_hypotheses`
adds the three scalar conditions of the theta data (the theta constant of
the automorphism is zero), so that all hypotheses of the action form of
the inert criterion hold for a = 0, δ = 1 at every odd prime with x² + 1
rootless and every length, with no hypothesis on the curve.

[SepticScalarInert](SepticScalarInert.lean): the inert criterion for the
curve of discriminant −7 (a⁴ = 63) when the parameter is a scalar. The
endomorphism √−7 of degree seven is realized over the quadratic packet
w² = −7 with k = c²/3 (`septic_table_facts`). For an odd prime p not
dividing 3 with x² + 7 rootless and a number c with c⁴ ≡ 63 modulo the two
precisions, `septic_scalar_inert_hypotheses` returns all hypotheses of the
action form of the inert criterion for a = c·1 and δ = 7; the constant of
the theta test is the scalar 4k·1.

[SepticFourthRoot](SepticFourthRoot.lean) constructs a fourth root of 63
modulo p^K for primes p ≡ 3 (mod 4) with p ∤ 3 and x² + 7 rootless.
The factorization 63 = 7·3² gives `sixty_three_half_power` by the
[general square factor argument](RootlessHalfPower.lean).
For H = ((p−1)/2)·p^(K−1) and g = ⌊H/2⌋, `septic_fourth_root` shows
that c = 63^((g+1)²) satisfies c⁴ ≡ 63 modulo p^K.

[SepticInertThreeModFour](SepticInertThreeModFour.lean):
`septic_inert_three_mod_four`: all hypotheses of the action form of the
inert criterion for the curve of discriminant −7 and δ = 7, at every odd
prime p with (p−1)/2 odd, p ∤ 3 and x² + 7 rootless, at every length, with
no hypothesis on the curve or on a root.

[CubicTangent](CubicTangent.lean): the endomorphism √−3 of the curve with
a² = 4k, k² = 3 (invariant j = 0) as a tangent coordinate of degree three:
numerator −x(x + k)², denominator 1 + kx (`cubic_tangent`, over any ring
with 2 invertible), and `cubic_of_fourth_root` from a fourth root of 48.

[RootlessHalfPower](RootlessHalfPower.lean) treats an odd prime p with
h = (p−1)/2 odd. When x² + δ is rootless, `rootless_half_power` gives
δ^h ≡ 1 modulo p. For p ∤ s, `square_half_power` gives (s²)^h ≡ 1.
The combined theorem `rootless_square_half_power` applies to 48 = 3·4²
and 63 = 7·3². Then `fourth_root_at_prime_power` constructs an explicit
fourth root modulo p^K.

[CubicScalarInert](CubicScalarInert.lean),
[CubicInertThreeModFour](CubicInertThreeModFour.lean): the inert criterion
for the curve of discriminant −3 and δ = 3. `cubic_inert_mod_four`: all
hypotheses of the action form of the criterion for every prime p ≡ 3 mod 4
with x² + 3 rootless (p ≡ 11 mod 12), at every length, with no hypothesis
on the curve or on a root.

[TranslatedYVelocity](TranslatedYVelocity.lean): `yVelocity`, the jet
1 + 3X² − aY of the translated Y coordinate, with `y_velocity_at`,
`y_velocity_initial` and `eval_y_velocity`. These were in `OrdinaryVelocity`
before that file received other content; `ProjectedVelocity` imports them
from here.

[InertResidueClasses](InertResidueClasses.lean): the inert hypotheses of the three example
curves with a congruence on the prime in place of the rootlessness of X² + δ
(`cubic_inert_class` for p ≡ 11 mod 12, `septic_inert_class` for p ≡ 3, 19, 27 mod 28,
`lemniscatic_inert_class` for p ≡ 3 mod 4).

[InertSeedsNonresidue](InertSeedsNonresidue.lean): the ten statements of
`translated_inert_seeds` for δ a numeral prime t ≡ 3 mod 4, at every odd prime p ≠ t that is
a nonsquare modulo t (`inert_seeds_nonresidue`), and the instance t = 9239
(`inert_seeds_9239`).

[CurveActionRestriction](CurveActionRestriction.lean): the translated coordinate at a
shorter length is a prefix (`translated_coordinate_at_length`,
`translated_coordinate_through`); an action proved through the length d + t holds through
the length d at the same modulus (`realization_shorter`, `curve_action_shorter`).

[CurveMapModulus](CurveMapModulus.lean): transport of the two coordinates of a curve history
along a coefficient map whose target has another modulus Q with (q − 1) mod Q = Q − 1
(`curve_map_step_modulus`, `curve_map_prefix_modulus`, `jet_map_curve_pair_modulus`,
`jet_map_curve_y_modulus`, `coeff_map_scale_modulus`).

[CurvePrecision](CurvePrecision.lean): a coefficient map from precision p^k to precision p^j,
j ≤ k, sends the translated coordinate of a curve to that of the image curve
(`translated_coordinate_precision`), and an action at precision k to the action at
precision j (`realization_precision`).

[CurveActionPrecision](CurveActionPrecision.lean): a curve action at precision p^k gives the
action at precision p^j, 1 ≤ j ≤ k, for the reduced packet (`curve_action_precision`), and
at a shorter length as well (`curve_action_shorter_precision`).

[RamifiedPrecision](RamifiedPrecision.lean) transfers a given
quadratic action through degree `e+t` to length `e ≥ 1` at precision
`1 ≤ m ≤ k`. For `2p²+2p ≤ e+t < k`, `ramified_quadratic_action_at`
projects the evaluated parameter from precision `k`. It uses
`inverse_precision`, `pred_power_precision`, `ramified_unit_precision`
and `weighted_root_precision` to identify the reduced relation.
`projected_curve_action_congr` lets the user replace the parameter
and multiplier by equal terms in a projected action.

[TableLength](TableLength.lean): the entries of index at most j of a table power, a table
Taylor sum and a table evaluation are the same at every length above j and depend only on
the argument through j (`table_power_agree`, `table_taylor_agree`, `eval_table_agree`).

[CurveThetaRestriction](CurveThetaRestriction.lean): the theta test of a curve at table length N
restricts to every length i ≤ N, with the constant replaced by its restriction
(`curve_theta_restrict`).

[TableCoefficientMap](TableCoefficientMap.lean): a coefficient homomorphism from the packet of c to
the packet of b, with b.N ≤ c.N, induces the ring homomorphism `coefficientMap : Carrier c →+* Carrier b`;
its values on classes, constants and slopes.

[TableEvaluationMap](TableEvaluationMap.lean): the entrywise map commutes with table powers, Taylor sums,
table evaluations and the derivative of a coefficient list (`jet_map_table_power`, `jet_map_eval_table`,
`jet_map_poly_derivative`).

[CurveThetaTestMap](CurveThetaTestMap.lean): the theta test of a curve is carried by a coefficient
homomorphism to the theta test of the image curve, between two moduli (`curve_theta_map`).

[CurveThetaPrecision](CurveThetaPrecision.lean): change of coefficients and of length for a theta
test in one step, when the target modulus divides the source modulus (`curve_theta_map_shorter`);
restriction after a change of coefficients is the change of coefficients into the shorter table
(`restrict_coefficient_map`).

[RamifiedThetaDataMap](RamifiedThetaDataMap.lean): a ramified theta certificate `RamifiedThetaData`
restricts to every shorter table and is carried by a coefficient homomorphism whose target modulus
divides the source modulus (`ramified_theta_data_restrict`, `ramified_theta_data_map`,
`ramified_theta_data_map_shorter`).

[ThetaModulusReduction](ThetaModulusReduction.lean): for a monic packet and a modulus Q dividing q, the
reduced table context and the ring homomorphism `reductionMap`; a theta test and a ramified theta
certificate reduce modulo Q at every shorter length, with no homomorphism among the hypotheses
(`curve_theta_reduce`, `ramified_theta_data_reduce`).

[CurveActionReduction](CurveActionReduction.lean): a curve action over a monic packet at length d + t
and precision p^k gives the action of the reduced data at length d and precision p^j, with no
homomorphism among the hypotheses (`curve_action_reduce`).

[TableCertificateReduction](TableCertificateReduction.lean): the equation of the curve, the velocity
equations and the rational map certificate `RationalMapData` pass along `coefficientMap` to any
shorter table; over a monic packet the certificate reduces modulo a divisor of the modulus
(`rational_map_data_coefficient_map`, `rational_map_data_reduce`).

[PolynomialRowsMap](PolynomialRowsMap.lean): polynomial rows are carried by the ring homomorphism
induced by a coefficient homomorphism, and over a monic packet they reduce modulo a divisor of the
modulus (`polynomial_rows_coefficient_map`, `polynomial_rows_reduce`).

[ThetaPolynomialTestMap](ThetaPolynomialTestMap.lean): the polynomial theta test for arbitrary tables and
the theta motion pass along `coefficientMap` to any shorter table; the value rule for evaluations
(`coefficientMap_eval`, `of_table_eval_long`, `theta_polynomial_test_coefficient_map`,
`theta_polynomial_test_reduce`).

[TableProductLength](TableProductLength.lean): products of tables that agree through j, computed at two
lengths above j, agree through j (`table_mul_agree`).

[TableRingEquiv](TableRingEquiv.lean): two coefficient homomorphisms that are inverse to each other on
reduced vectors induce a ring isomorphism of the table rings (`coefficientMap_left_inverse`,
`tableRingEquiv`).

[TableMapFunctor](TableMapFunctor.lean): `coefficientMap` respects composition and identities
(`coefficientMap_comp`, `coefficientMap_identity`).

[ReductionSameTables](ReductionSameTables.lean): over a monic packet the reduction map is the identity on
representatives (`reductionMap_table`, `reductionMap_slope`, `reductionMap_constant`) and surjective; the
curve equation, the velocity equations, the theta motion and the rational map certificate hold modulo a
divisor of the modulus for the same coded tables (`rational_map_data_reduce_same`).

[ReductionKernel](ReductionKernel.lean): the kernel of the reduction of a table ring modulo a divisor Q of
the modulus is the set of tables that are Q times a table, with an explicit cofactor
(`reduction_kernel`, `reduction_scale_zero`, `reduction_kernel_iff`).

[ReductionQuotient](ReductionQuotient.lean): `of_table_scale` for a term scalar; the kernel is the principal
ideal of the scalar Q and the reduced table ring is the quotient (`reduction_ker_eq_span`,
`reductionQuotientEquiv`).

[OrdinaryReduction](OrdinaryReduction.lean): for the ring of ordinary truncated series, the reduction
modulo a divisor of the modulus: identity on representatives, onto, kernel the principal ideal of the
scalar Q, and the quotient isomorphism (`jetReductionMap`, `jet_reduction_ker_eq_span`,
`jetReductionQuotientEquiv`).

[OrdinaryRingEquiv](OrdinaryRingEquiv.lean): mutually inverse coefficient homomorphisms induce an isomorphism
of the rings of ordinary truncated series (`jetMapHom_left_inverse`, `jetRingEquiv`).

[ReductionUnits](ReductionUnits.lean), [OrdinaryReductionUnits](OrdinaryReductionUnits.lean): when q divides a
numeral power of Q, a table or an ordinary series is invertible exactly when its reduction modulo Q is
(`reduction_isUnit_iff`, `jet_reduction_isUnit_iff`); powers and vanishing of scalars.

[OrdinaryUnitCriterion](OrdinaryUnitCriterion.lean): a series is a unit when its constant term has an inverse
in the packet, or only in the packet modulo such a Q (`jet_unit_of_constant_inverse`,
`jet_unit_of_residue_inverse`).

[ResidueUnitLift](ResidueUnitLift.lean): an inverse in the packet modulo a divisor Q of q lifts to an
inverse modulo q when q divides Q^k for a term k (`residue_unit_lift`).

[OrdinaryUnitAnyPrecision](OrdinaryUnitAnyPrecision.lean): a series whose constant term is invertible modulo Q is
a unit modulo q, with a term exponent (`jet_unit_of_residue_inverse_any`).

[TableExactness](TableExactness.lean), [OrdinaryExactness](OrdinaryExactness.lean): a coefficient homomorphism
with a section and a kernel cofactor on vectors induces maps of table rings and of series rings that are onto
with a principal kernel, and the target is the quotient (`coefficientMap_ker_eq_span`,
`coefficientQuotientEquiv`, `jetMapHom_ker_eq_span`, `jetQuotientEquiv`).

[TowerTableKernel](TowerTableKernel.lean), [TowerJetKernel](TowerJetKernel.lean): for the ramified tower
packet, a class of tables or of ordinary series with zero residue is X^I times a class
(`tower_table_kernel`, `tower_jet_kernel`).

[TowerTableSection](TowerTableSection.lean), [TowerTableQuotient](TowerTableQuotient.lean),
[TowerJetQuotient](TowerJetQuotient.lean): the residue map of a ramified tower packet is onto for tables
and for ordinary series, its kernel is the principal ideal of the constant X^I, and the ring over the
residue packet is the quotient by X^I (`towerTableQuotientEquiv`, `towerJetQuotientEquiv`).

[TowerJetUnit](TowerJetUnit.lean): a series over a ramified tower packet with a scalar unit whose
constant term is invertible in the residue field is a unit (`tower_jet_unit`).

[TablePowerRule](TablePowerRule.lean): the power rule `slope_table_power` with a term exponent, and
`table_unit_of_constant_inverse`: a divided-power table whose constant term is invertible in the packet
is a unit, at any length and modulus. [TableUnitAnyPrecision](TableUnitAnyPrecision.lean) and
[TowerTableUnit](TowerTableUnit.lean) give the versions from a residue modulo a divisor and over a
ramified tower packet.

[TowerUnitsOfResidues](TowerUnitsOfResidues.lean): tables and series over a ramified tower packet are
units as soon as the residues in the field of U₀ and of their constant term are invertible.

[TableUnitIff](TableUnitIff.lean): a table or a series of positive length is a unit exactly when its
constant term is invertible in the packet (`table_isUnit_iff`, `jet_isUnit_iff`).

[ReductionUnitsAnyPrecision](ReductionUnitsAnyPrecision.lean): a table or a series is a unit exactly
when its reduction modulo a divisor Q is, for q | Q^k with k a term (`reduction_isUnit_iff_any`,
`jet_reduction_isUnit_iff_any`).

[TablePowerConstant](TablePowerConstant.lean): for an exponent divisible by the modulus, the power of a
table is the constant given by its constant term (`table_power_constant`); tables with zero constant
term are nilpotent (`table_power_nilpotent`).

[TowerResidueUnits](TowerResidueUnits.lean): at positive length, a table or a series over a ramified
tower packet is a unit exactly when its residue is (`tower_table_residue_isUnit_iff`,
`tower_jet_residue_isUnit_iff`).

[TableInternalPower](TableInternalPower.lean): `tablePow`, the power of a class of tables with a term
exponent, with its laws, and its values for an exponent divisible by the modulus.

[TableInternalPowerMap](TableInternalPowerMap.lean): `tablePow` commutes with restriction, with the map
induced by a coefficient homomorphism, and with reduction of the modulus.

[OrdinaryPowerMap](OrdinaryPowerMap.lean): `jetPow` commutes with restriction, with the map induced by
a coefficient homomorphism, and with reduction of the modulus.

[TableAntiderivative](TableAntiderivative.lean): `tableAntiderivative`, with slope the given table
(`slope_table_antiderivative`, `slope_surjective`), and the logarithm of a table whose class is a unit:
`h` with `h(0) = 0` and `h′·f = f′` (`table_log`, `table_log_of_unit`, `table_log_unique`).

[TablePicard](TablePicard.lean): for every table `a` a table `Z` with `Z(0) = 1` and `Z′ = a·Z`
(`table_log_derivative_exists`, `table_exp_exists`), built by Picard iteration (`tablePicard`,
`table_picard_stable`).

[TableExpLog](TableExpLog.lean): the exponential and the logarithm of tables are inverse
(`table_exp_log`, `table_log_exp`), and the logarithm is additive (`table_log_mul`).

[TableLinearSolve](TableLinearSolve.lean): the equation `Z′ = a·Z + b` has a solution with any
constant term, unique one row further (`table_inhomogeneous_exists`, `table_inhomogeneous_unique`).

[TableScaleTerm](TableScaleTerm.lean): scaling a table by a term in any coefficient packet
(`of_table_scale_term`, `slope_scale`), and the logarithm of a power (`table_log_power`).

[InternalPowerNumeral](InternalPowerNumeral.lean): `tablePow` and `jetPow` at a numeral exponent are the
natural powers of the rings (`tablePow_num`, `jetPow_num`).

[TableCalculusMap](TableCalculusMap.lean): coefficient homomorphisms carry solutions of `Z′ = a·Z` and
logarithms to solutions and logarithms (`coefficientMap_linear_solution`, `coefficientMap_log`).

[SlopeRowsMap](SlopeRowsMap.lean) transports the slope rows of a correction
program along a coefficient homomorphism of the same modulus
(`slope_rows_map`), through the velocity coordinate of the cleared curve
(`cleared_curve_v_map`) and its slope (`slope_body_map`).
`slope_rows_compose` and `correction_order_compose` state it for the composite
program, first the correction and then the homomorphism.

[SeriesTwistMap](SeriesTwistMap.lean) transports an integral twist of the curve
series along a coefficient homomorphism of the same modulus
(`curve_twist_map`), to the curve series of the image constants at any element
equal to the image of the parameter (`jet_map_curve_series_at`). In the
ramified test the point of the twist is a scalar, which the homomorphism fixes
(`ramified_twist_map`).

[DworkSplittingValuation](DworkSplittingValuation.lean) formalizes in embedded
iPRA (zero `GRH/` imports) the arithmetic valuation slopes behind Dwork's
splitting function and multi-prime tag-saving arguments: Legendre factorial
bounds and the Artin–Hasse slope `1/(p - 1)` (`pred_mul_val_fact_add_ds`,
`pred_mul_val_fact_le`, `ds_pos_of_pos`, `pred_mul_val_fact_lt_of_pos`,
`geomSum`, `pred_mul_geomSum_add_one`, `self_le_geomSum`,
`artin_hasse_exp_lower`, `artin_hasse_factor_nonneg`); the Dwork splitting
valuation slope `d_p = (p - 1)/p^2` for `j ≥ 2` and congruence-error factor
valuation (`dwork_geom_base_two`, `dwork_geom_step_exact`, `dwork_geom_lower`,
`dwork_factor_cleared_valuation`, `dwork_congruence_factor_valuation`,
`dwork_slope_add`); truncated tag addition (`tagCombine` laws); constructive
binomial/Euler/Stepanov exponential degree-suppression bounds (`binom_symm`,
`fact_mul_binom_le_pow`, `two_pow_le_two_mul_fact`, `succ_pow_le_three_mul_pow`,
`self_pow_le_three_pow_mul_fact`, `pow_mul_binom_le_three_mul_pow`,
`stepanov_binomial_degree_fraction`); and the multi-prime Dwork determinant
contradiction (`dworkPrimeExpBody`, `dwork_det_zero_of_prime_excess`,
`dwork_contradiction_of_nonzero_det`).
