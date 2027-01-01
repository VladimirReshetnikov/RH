# `Analysis/Integration`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **180 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Constructive quadrature and integration: Riemann sums, compact grids, Gaussian moments, partitions, and quadrature substitutions.

The [weighted interval estimates](IntervalBounds.lean) bound an integral of a product and the error from approximating one factor.

Under reciprocal substitution, [cell estimates](Quadrature/ReciprocalSubstitution/GaussianRationalReciprocalCellDominance.lean)
combine with [bounds for a compact mesh](Quadrature/ReciprocalSubstitution/GaussianRationalReciprocalCompactMesh.lean)
to control both the size and the width of each interval.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `CompactGrids/` | 22 | Grid splits and comparisons on compact intervals, including [lower bounds from rational subdivisions](CompactGrids/ContinuousMargin.lean). |
| `Gaussian/` | 37 | [Signed grids](Gaussian/Grid/), [mass estimates](Gaussian/Mass/), [radial decay](Gaussian/Radial/), [operator bounds](Gaussian/Bounds/) and [actions on fillings](Gaussian/Fillings/). |
| `Moments/` | 79 | Even/odd Gaussian moments and monomial decay. |
| `Partitions/` | 8 | Partitioned finite sums and distance bounds. |
| `Quadrature/` | 26 | Quadrature rules including square substitution and [equal meshes with approximate weights](Quadrature/EqualMesh.lean) and [powered `2π` quadrature brackets and later-sample jet bounds](Quadrature/PoweredPiBracketBounds.lean). |
| `RiemannSums/` | 7 | Riemann sum constructions, error estimates and [real parts of uniform averages](RiemannSums/GaussianRealMeans.lean). [Clear a positive averaging denominator](RiemannSums/GaussianAverageOrder.lean). |

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
