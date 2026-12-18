# `AnalyticNumberTheory/ArithmeticFunctions`

Back to [`AnalyticNumberTheory/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **107 Lean modules** across 7 subdirectories. Classical arithmetic functions in iPRA: Dirichlet convolution algebra, divisor sums, prime-power factorization and valuations, von Mangoldt's function, Möbius/Mertens/Liouville identities, and Euler's totient.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Convolution/` | 9 | Dirichlet convolution commutativity, associativity, multiplicativity, signed algebra, and summatory identities. |
| `DivisorSums/` | 15 | Divisor hyperbola identities, multiplicativity and prime-power formulas for τ, σ, and σ_r, and parity of τ. |
| `Factorization/` | 31 | [Factorial prime support](Factorization/FactorialSupport.lean), [finite products of prime powers](Factorization/PrimePowerProduct.lean), prime-power valuations, [cancellation modulo a prime power](Factorization/PrimePowerCancellation.lean), gcd/lcm valuation laws, radical, binomial lcm, factor traces, [scaling a gcd](Factorization/ScaledGcd.lean) and [counting simultaneous multiples](Factorization/ComplementaryDivisors.lean). |
| `Mangoldt/` | 6 | Von Mangoldt Λ identities, factorial/harmonic Λ sums, and Möbius–Mangoldt relations. |
| `Mobius/` | 16 | Möbius cancellation and inversion, multiplicativity, Mertens recursions/bounds, Liouville λ and the [coprimality mask](Mobius/CoprimeMask.lean) on [all residues](Mobius/ResidueMask.lean). |
| `Ramanujan/` | 6 | [Divisor coefficients](Ramanujan/Trace.lean), [column pairings](Ramanujan/DivisorGram.lean), [signed transform](Ramanujan/Transform.lean) and [the exact square sum](Ramanujan/Norm.lean). [Unit invariance](Ramanujan/Invariance.lean) and [rational samples](Ramanujan/Rational.lean) give the same budget in rational arithmetic. |
| `Totient/` | 24 | Euler's totient φ: Euler product, divisor sum ∑ φ(d) = n, totatives, and gcd-fiber sums. |

## Catalog

- [`../MODULES.md`](../MODULES.md) — module-by-module descriptions for all non-GRH directories under `AnalyticNumberTheory/`.
