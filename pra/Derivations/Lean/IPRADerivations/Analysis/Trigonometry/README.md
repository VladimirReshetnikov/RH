# `Analysis/Trigonometry`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **232 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Constructive trigonometry and hyperbolic functions: arctangent (Cayley, comparisons, inverse, turns), cyclic trigonometry, hyperbolic identities, multiple angles, π, sinc, sine series and products, and unit-circle parametrizations.

The [Machin sums](Pi/PiObservation.lean) approximate π using the arctangent series at 1/5 and 1/239. The [finite comparison](Arctangent/Machin/ArctanFiniteComparison.lean) relates these sums to the Cayley construction, and the [coherence proof](Pi/PiObservationCoherence.lean) bounds the difference between two samples.

The [roots of unity](Cyclic/ExponentialRoots/RootValue.lean) have an exact description by powers and a [Gaussian rational approximation](Cyclic/ExponentialRoots/RootObservation.lean) with a uniform error bound. The [cyclic product law](Cyclic/ExponentialRoots/CyclicRootMultiplication.lean) accounts for wraparound. It gives both an [estimate for frequency differences](Cyclic/ExponentialRoots/RootOffset.lean) and [cancellation over an additive cycle](Cyclic/ExponentialRoots/AdditiveCycleCancellation.lean).

A [phase bound](Cyclic/ExponentialRoots/RootPhaseArithmetic.lean)
scales the radius of a finite π sample by the fraction `2r/h`.
For a residue of at most one sixth of a cycle, the
[quarter-angle chord](Cyclic/ExponentialRoots/RootQuarterPhase.lean)
has length at most `4/9` at every precision.

For a product of cyclic groups, the [finite Fourier sum](Cyclic/FiniteFourier/TorusCycles.lean) factors into one sum per coordinate. The [matrix calculation](Cyclic/FiniteFourier/TorusMatrix.lean) exchanges the position and frequency sums. [Fourier inversion](Cyclic/FiniteFourier/TorusInversion.lean) uses the product of coordinate phases, and the [single-phase estimate](Cyclic/FiniteFourier/TorusSingleInversion.lean) replaces that product by one sampled root.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Arctangent/` | 82 | [Prove periodicity for a full turn using Machin’s formula](Arctangent/Machin/MachinFullTurnPeriod.lean). Cayley formulas, chord/slope comparisons, inverse arctangent, and angle turns. |
| `Cyclic/` | 68 | [Compute phase cutoffs for roots of unity](Cyclic/ExponentialRoots/RootPhaseCutoffs.lean). [Form the rows of a finite orbit](Cyclic/ExponentialRoots/GaussianRationalOrbitRows.lean) and [compute mixed moments](Cyclic/ExponentialRoots/GaussianMixedOrbitMoments.lean). Exponential roots, chord/half-angle identities, and sine products. |
| `Hyperbolic/` | 15 | Imaginary-axis sine-product estimates and hyperbolic derivatives/cotangent expansion. |
| `MultipleAngles/` | 5 | Multiple-angle trigonometric identities. |
| `Pi/` | 9 | Constructive bounds and regular names for π. |
| `Sinc/` | 11 | Sinc series, samples, quadratic bounds, and ratio estimates. |
| `Sine/` | 3 | Sine series and estimates. |
| `SineProducts/` | 36 | Bounds, argument scaling, root representations, and sample products. |
| `UnitCircle/` | 3 | Rational unit-circle parametrizations and bounds. |

The theorem [`point_name`](Cyclic/ExponentialRoots/TerminalVacuumJacobiPhaseName.lean) constructs a regular name for a root of unity using the original phase observations.

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
