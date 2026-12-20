# `Analysis/Integration`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **140 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Constructive quadrature and integration: Riemann sums, compact grids, Gaussian moments, partitions, and quadrature substitutions.

The [weighted interval estimates](IntervalBounds.lean) bound an integral of a product and the error from approximating one factor.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `CompactGrids/` | 22 | Grid splits and comparisons on compact intervals, including [lower bounds from rational subdivisions](CompactGrids/ContinuousMargin.lean). |
| `Moments/` | 79 | Even/odd Gaussian moments and monomial decay. |
| `Partitions/` | 8 | Partitioned finite sums and distance bounds. |
| `Quadrature/` | 23 | Quadrature rules including square substitution and [equal meshes with approximate weights](Quadrature/EqualMesh.lean). |
| `RiemannSums/` | 7 | Riemann sum constructions, error estimates and [real parts of uniform averages](RiemannSums/GaussianRealMeans.lean). [Clear a positive averaging denominator](RiemannSums/GaussianAverageOrder.lean). |

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
