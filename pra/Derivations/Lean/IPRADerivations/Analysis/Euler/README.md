# `Analysis/Euler`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **471 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Euler integrals and logarithmic/power exhaustion machinery supporting Gamma, Beta, and Stirling estimates.

For positive rational `u` and `Re(s) = 1/2`, the
[squared modulus of the Mellin power](Integration/GaussianMellinPowerNorm.lean)
`u^(s−1)` is `1/u`. A [Taylor approximation](Integration/GaussianMellinPowerTaylor.lean)
on a disk also gives [weighted estimates in affine coordinates](Integration/GaussianMellinAffinePower.lean).

The [squared norm of a Mellin cell](Integration/GaussianMellinCellNorm.lean)
gives a [rational upper bound](Integration/GaussianMellinCellMajorant.lean).
On `(0,1]`, a [power estimate](Integration/GaussianMellinLowPower.lean)
extends the [cell bound](Integration/GaussianMellinLowCell.lean) to `Re(s) ≥ 1/2`.
The [rescaling](Integration/GaussianMellinReciprocalScaledNorm.lean) and
[strip estimates](Integration/GaussianMellinReciprocalStripNorm.lean) use
[separate bounds on both errors](Integration/GaussianMellinReciprocalErrorSchedule.lean).

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `CompactExhaustion/` | 27 | Grid comparisons, parameter bounds, tail estimates, cutoff schedules, and regular names. |
| `Derivatives/` | 10 | Derivative estimates for Euler integrals. |
| `ExponentialSubstitution/` | 12 | Compact kernels, logarithmic grids, and improper exhaustion under exponential substitution. |
| `HarmonicLogarithms/` | 15 | Use [one factorial denominator](HarmonicLogarithms/Algebra/HarmonicCommonScale.lean) to compare [harmonic samples](HarmonicLogarithms/Algebra/HarmonicLogSample.lean). Bound [consecutive increments](HarmonicLogarithms/Algebra/HarmonicLogIncrement.lean) by endpoint reciprocals. Prove [product and power laws](HarmonicLogarithms/Algebra/SampledIntegerLogarithm.lean) with explicit error bounds. Also covers monotone meshes, logarithm names, and quadratic bounds. |
| `Integration/` | 102 | Decay bounds, incomplete Euler integrals (including integer values), integration by parts, and parameter handling. |
| `Logarithms/` | 52 | Compact quadrature, improper logarithmic integrals, exhaustion, and parameter rates. |
| `PositiveAxis/` | 184 | Power charts, sharp rates, lower bounds, unit kernels, unit substitutions, and unit time. [Bound later inverse-power samples using one observation](PositiveAxis/PositiveScaling/GaussianTimeEnvelope.lean). |
| `PowerScaling/` | 30 | Quadrature, exhaustion, observation estimates, and named power-scaled Euler formulas. |
| `QuadraticSubstitution/` | 23 | Improper cutoffs, transformed kernels, Jacobian/time geometry, and inverse factors. |
| `VerticalBounds/` | 16 | Projections, integrand estimates, and vertical quadrature bounds. |

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
