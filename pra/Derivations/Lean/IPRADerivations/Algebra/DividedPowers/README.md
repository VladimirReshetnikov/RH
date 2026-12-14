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
