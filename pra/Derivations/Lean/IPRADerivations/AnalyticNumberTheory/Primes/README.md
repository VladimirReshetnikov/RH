# `AnalyticNumberTheory/Primes`

Back to [`AnalyticNumberTheory/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **39 Lean modules** across 4 subdirectories. Prime number theorems: elementary infinitude and least prime factors, Bertrand's postulate, Chebyshev counting bounds, and Brun/Vaughan progression identities.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Bertrand/` | 8 | Constructive Bertrand's postulate via central binomial factors, growth bounds, and finite prime certificates. |
| `Counting/` | 11 | Chebyshev upper/lower bounds on π(x) and θ(x), primorial bounds ([short-interval primorial bounds](Counting/PrimorialInterval.lean)), and Golomb's theorem. |
| `Elementary/` | 12 | Least prime factor, Euclid's theorem, Frobenius binomial congruence, Mersenne exponents, and primes mod 4. |
| `Progressions/` | 8 | Brun elementary counting, Gram bounds/certificates, [Vaughan’s identity](Progressions/VaughanIdentity.lean), [character sums for gcd weights](Progressions/OneSidedCharacterTransfer.lean), [conductor corrections](Progressions/OneSidedConductorCorrection.lean), and [binary logarithm bounds](Progressions/OneSidedDyadicTransfer.lean). |

## Bertrand witnesses

[Choose an odd prime above a fifth power](Bertrand/BertrandRank.lean).
Apply `primeRank_spec` for `x ≥ 1` to get an odd prime r with
`x^5 < r ≤ 3x^5`. Use `interval` for the Bertrand witness at
any input at least four.

## Distinct prime divisors

[Remove a factor from a divisibility test](Elementary/PrimeDivisibility.lean).
Use `strip_prime` when the prime does not
divide that factor. For distinct primes p and q
dividing a common c, `joint_divisor` gives
`pq ∣ c`.

## Small prime numerals

[Use primality of 2, 3, 5, 7 and 11](Elementary/PrimeNumerals.lean) and deduce coprimality
for any two prime numerals from a strict comparison.

## Small prime divisors of a quotient

Suppose `b = tv` for positive coprime `t,v`. If each prime `p ≤ C`
that does not divide `t` is coprime to `b`, the
[quotient test](Elementary/FactorialAvoidance.lean) gives `gcd(v,C!) = 1`.

## Removing equal blocks from a prime total

Let m be prime and 1 < d < m. Start at q = m and keep d ∣ (m − q).
If q′ + d = q, [`advance`](Elementary/PrimeQuotientDescent.lean) preserves
divisibility and gives q′ ≥ 1. A zero remainder would force d ∣ m.
The measure (m + 1)d + q decreases both on removing a block of size d
and on restarting at m with a smaller block size.

## Truncated differences at factorial scale

For `u ≥ 1` and `Y ≤ X W`, [`factorial_excess`](Elementary/FactorialExcess.lean)
proves `u (⌊X!/u⌋ Y ∸ X! W) = X! (Y ∸ uW)`. Use this identity even
if `u > X`, when both differences are zero.

Use [`factorial_weighted_balance`](Elementary/FactorialWeights.lean)
to weight both adjustments in a scaled equality by `⌊N!/u⌋`.
For `1 ≤ u ≤ N` this quotient is exact. Beyond the cutoff it
suffices that the surcharge vanishes.

For `1 ≤ p ≤ N` and `a = NW ≤ NV`, the
[scaled minimum](Elementary/FactorialMinimum.lean)
`min((N!/p) a, N! V)` is at least `N! W` and equals it for `V = W`.
Use `factorial_removed` to restrict the calculation to inputs that
were selected and then removed.

For q ≥ 1, p ≤ q and Y ≤ N W, [`cutoff_excess`](Elementary/FactorialCutoff.lean) bounds N times the positive part of ⌊F/q⌋ Y − F W by (N−p)₊ Y ⌊F/q⌋.

## Catalog

- [`../MODULES.md`](../MODULES.md) — module-by-module descriptions for all non-GRH directories under `AnalyticNumberTheory/`.
