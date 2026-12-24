# `AnalyticNumberTheory/ArithmeticFunctions`

Back to [`AnalyticNumberTheory/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **158 Lean modules** across 7 subdirectories. Classical arithmetic functions in iPRA: Dirichlet convolution algebra, divisor sums, prime-power factorization and valuations, von Mangoldt's function, Möbius/Mertens/Liouville identities, Ramanujan sums and cyclic projector, and Euler's totient.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Convolution/` | 9 | Dirichlet convolution commutativity, associativity, multiplicativity, signed algebra, and summatory identities. |
| `DivisorSums/` | 16 | [Reindex positive multiples](DivisorSums/PositiveMultiplePrefix.lean). Divisor hyperbola identities, multiplicativity and prime-power formulas for τ, σ, and σ_r, and parity of τ. |
| `Factorization/` | 46 | [Cancel a common factor](Factorization/ResidueCancellation.lean) modulo prime powers. [Split a factor trace](Factorization/FactorTraceSplit.lean) into processed and remaining parts. [Track shifted residues](Factorization/ShiftedResidue.lean). [Bound the sum of p-parts](Factorization/PrimePartSum.lean). [Remove LCM factors from a factorial](Factorization/FactorialLcm.lean). [Factorial prime support](Factorization/FactorialSupport.lean), [prime support of a ratio](Factorization/FactorialPrimeRange.lean), [maxima over prime powers](Factorization/PrimePowerMaximum.lean), [extract a divisor with prescribed power](Factorization/PrimePowerRoot.lean), [finite products of prime powers](Factorization/PrimePowerProduct.lean), prime-power valuations, [cancellation modulo a prime power](Factorization/PrimePowerCancellation.lean), gcd/lcm valuation laws, radical, binomial lcm, factor traces, [scaling a gcd](Factorization/ScaledGcd.lean), [counting simultaneous multiples](Factorization/ComplementaryDivisors.lean) and [shifted simultaneous multiples](Factorization/ShiftedDivisors.lean). |
| `Mangoldt/` | 10 | Von Mangoldt Λ identities, factorial/harmonic Λ sums, and Möbius–Mangoldt relations. |
| `Mobius/` | 18 | [Expand coprimality masks](Mobius/CoprimePrefix.lean) in finite signed sums. Möbius cancellation and inversion, multiplicativity, Mertens recursions/bounds, Liouville λ and the [coprimality mask](Mobius/CoprimeMask.lean) on [all residues](Mobius/ResidueMask.lean). |
| `Ramanujan/` | 33 | [Cancel the Ramanujan weights in each norm fiber](Ramanujan/NormFibers.lean). [Cancel on each residue class of a proper divisor](Ramanujan/ResidueSum.lean). [Divisor coefficients](Ramanujan/Trace.lean), [column pairings](Ramanujan/DivisorGram.lean), [signed transform](Ramanujan/Transform.lean) and [the exact square sum](Ramanujan/Norm.lean). [Unit invariance](Ramanujan/Invariance.lean) and [rational samples](Ramanujan/Rational.lean) give the same budget in rational arithmetic, and [the cyclic Ramanujan projector](Ramanujan/CyclicProjector.lean) proves subgroup annihilation, Hölder's formula, scaled idempotence and unit-invariant scalar readout, and [the normalized rational projector](Ramanujan/RationalProjector.lean) lifts `E_P` and its unit-invariant readout to `rationalProduct (cyclicTensor P) P`. |
| `Totient/` | 26 | Euler's totient φ: Euler product, divisor sum ∑ φ(d) = n, totatives, and gcd-fiber sums. |

## A bounded product for the Voronoi estimate

[Combine the two power factors](Ramanujan/VoronoiFactors.lean)
with a positive factor `D ≤ 2^(5w³)` for `w = N+e+3`.
For `N ≥ 6` and `e ≥ 1` the product is at most `2^(w^6)`.

[Form an integral matrix](Ramanujan/NewtonUnitMatrix.lean)
from the corrected sums on pairs of units and identity entries
elsewhere. Each entry has magnitude at most `2^(4w²)`.

The [positive factor](Ramanujan/NewtonUnitFactor.lean) uses one
when the determinant vanishes. To deduce divisibility by the
determinant magnitude, prove it is positive.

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

## Ramanujan columns modulo a prime power

For a separated root of period `D`, the
[residue column calculation](Ramanujan/ResidueEigenvalue.lean) gives
`D W^j` at column `j`. If a combination of the first `k` columns
reproduces that column modulo `p^h` with `p ∤ D` and `h ≥ 1`,
[PowerRelation](Ramanujan/PowerRelation.lean) recovers `W^j` as the
same combination of the first `k` powers.

[Reduce a Gaussian matrix identity](Ramanujan/GaussianReconstruction.lean)
row by row. Read the signed Ramanujan entries modulo a positive integer,
supply integrality of the coefficient column and identify the target
entry of the product. The resulting congruences are the input to
[PowerRelation](Ramanujan/PowerRelation.lean).

## Reading companion products

The [coefficient trace](Ramanujan/CoefficientTrace.lean) and the
[coordinate numerator](Ramanujan/CoordinateNumerator.lean) agree after
[padding by the conjugate shift](Ramanujan/ShiftedTrace.lean).
Apply this to [powers of the companion](Ramanujan/PowerTrace.lean) and
[read a matrix product](Ramanujan/ReductionReadout.lean) from one
arithmetic row or column. The modules retain the original declaration
namespaces.

## Totient bounds

[PhiRange](Totient/PhiRange.lean) proves `2φ(D) ≤ D` for even `D ≥ 2`
by counting multiples of two, with a separate argument at `D = 2`.
The inequality `D ≤ 2φ(D)²` implies `φ(D) ≥ 2` for every `D ≥ 3`.

[Bound the modulus from its totient](Totient/PhiPowerCeiling.lean).
If `x ≥ 2` and `φ(N) ≤ x^a`, then `N ≤ x^(2a+1)`.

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

## Comparing exponential scales

The scale equations `D = (p−1) C` and `p+1+I = D+C` imply
`p(C−1) = I+1`. If also `I ≤ D`, then
[`rate_bounds`](Factorization/ExponentialScaleBounds.lean) gives
`2(I+1) ≤ 3D`.

## Catalog

- [`../MODULES.md`](../MODULES.md) — module-by-module descriptions for all non-GRH directories under `AnalyticNumberTheory/`.
