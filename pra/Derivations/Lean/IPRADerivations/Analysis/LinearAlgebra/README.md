# `Analysis/LinearAlgebra`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **134 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Analytic linear algebra over rationals and Gaussian rationals: cofactors, scalar determinants, and matrix finite sums/estimates.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Cofactors/` | 13 | Minor determinants, clearing, bounds, and cofactor annihilator vectors. |
| `Determinants/` | 75 | Laplace/last-row expansions, special matrices, and determinant sign transport. |
| `Matrices/` | 20 | Gaussian rational matrix finite sums, dot products, and matrix norms. |

## Determinant valuations

[Integral transforms](Determinants/RationalDeterminantPrimeFloor.lean)
give a lower bound for the valuation of the middle determinant when
the product of three rational matrices is integral at a prime.
[Gram products](Determinants/RationalDeterminantGramFloor.lean)
and [Gram matrices](Determinants/RationalDeterminantGramMatrix.lean)
transfer the bound to the determinant of a bilinear form in a new basis.

For the entrywise test, [prime integrality](Determinants/RationalPrimeIntegralSum.lean)
of a scaled sum follows from a [signed valuation bound](Determinants/RationalPrimeSumFloor.lean)
on each nonzero term. [Transport through rational equality](Determinants/RationalPrimeIntegralTransfer.lean)
requires a reduced destination. [Matrix product entries](Matrices/RationalMatrixProductGuard.lean)
satisfy this condition automatically.

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
