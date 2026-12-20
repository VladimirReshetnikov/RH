# `Analysis/Geometry`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **36 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Constructive analytic geometry estimates: disk names, Euclidean/Gaussian distances, geometric bounds, half-angles, and cubical Stokes estimates.

[Geometric moments](GeometricBounds/GaussianGeometricMoments.lean) and
[finite power series](GeometricBounds/GaussianNaturalPowerSeries.lean)
give explicit finite sums. [Power series bounds](GeometricBounds/GaussianNaturalPowerSeriesBounds.lean)
control changes in the base and pull common factors out of the coefficients.
[Scaled gaps](GeometricBounds/GaussianRationalGeometricGap.lean)
control [decay](GeometricBounds/GaussianGeometricPowerDecay.lean) and
[comparison of powers](GeometricBounds/GaussianGeometricPowerComparison.lean).
The [geometric quotient](GeometricBounds/GaussianGeometricSlope.lean)
is compared directly with the number of terms.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `DiskNames/` | 3 | Regular names on complex disks. |
| `Distances/` | 9 | Gaussian Euclidean distance names and bounds. |
| `GeometricBounds/` | 16 | Elementary geometric inequalities and [finite geometric tails](GeometricBounds/RationalGeometricSuffixFactors.lean). |
| `HalfAngles/` | 3 | Half-angle geometric estimates. |
| `Stokes/` | 3 | Quantitative constructive cubical Stokes theorem estimates. |

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
