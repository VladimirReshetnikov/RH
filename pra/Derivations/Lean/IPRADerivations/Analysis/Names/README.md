# `Analysis/Names`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **172 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Regular Cauchy/rational names infrastructure: approximation, apartness, arithmetic, branches, differences, finite sums/products, order, rates, right-half-plane certificates, and scaling.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Aggregation/` | 4 | Aggregating families of regular names. |
| `Apartness/` | 5 | Quantitative apartness certificates for regular names. |
| `Approximation/` | 11 | [Bound the samples of a constant name and enlarge uniform bounds](Approximation/GaussianSampleBounds.lean). [Bound a name’s radius from its zeroth sample](Approximation/GaussianSampleRadius.lean). Approximation and readback lemmas. |
| `Arithmetic/` | 15 | [Read and compare the samples of a constant Gaussian name](Arithmetic/GaussianConstantName.lean). Field/ring operations and equivalence of Gaussian/rational regular names. |
| `Branches/` | 2 | Branch selection and continuity for regular names. |
| `Differences/` | 8 | Difference bounds for regular names. |
| `FiniteOperations/` | 46 | Finite sums and finite products of regular names. |
| `GoldenRatio/` | 6 | Regular-name constructions for the golden ratio. |
| `ImaginaryParts/` | 4 | Imaginary-part extraction and bounds. |
| `Order/` | 8 | Order comparisons on regular names. |
| `Rates/` | 51 | Scaling, moduli, transport, order, perturbations, and difference quotients. |
| `RightHalfPlane/` | 8 | Right-half-plane regular-name certificates. |
| `Scaling/` | 3 | Rate and magnitude scaling. |

The theorem [`regular`](Arithmetic/GaussianWeightedSquare.lean) constructs a fast name for a weighted squared modulus on the unit disk. Its clock depends only on the precision and weight cap.

The theorem [`regular`](Arithmetic/GaussianFixedTranslation.lean) adds a fixed Gaussian rational to a fast name without changing the observation clock.

The lemma [`constant_below_sample`](Order/GaussianNaturalSampleLower.lean) removes the error from a constant name in real order. A margin of one then covers every observation of the other name.

The theorem [`nonnegative`](FiniteOperations/Sums/Families/GaussianNamedEnergy.lean) proves that every observation of a finite sum of squared moduli is nonnegative. Coordinate regularity makes this a fast name.

The theorem [`scaled_value`](FiniteOperations/Sums/Families/GaussianScaledEnergy.lean) identifies the energy sampler divided by a positive natural with the ordinary product by its reciprocal.

The theorem [`order_of_initial`](Order/GaussianInitialObservationOrder.lean) certifies a real lower bound from a single observation at precision zero with a unit margin.

The lemma [`coordinate_le`](FiniteOperations/Sums/Families/GaussianEnergyCoordinate.lean) bounds a sampled squared modulus by an observation of the energy at the corresponding precision.

The theorem [`outside_lower`](FiniteOperations/Sums/Families/GaussianEnergyBox.lean) bounds all energy observations from below when the vector at one common precision lies outside a given box.

The theorem [`order_of_outside`](FiniteOperations/Sums/Families/GaussianEnergyOrderTest.lean) translates a rational box test at one precision into a real inequality for scaled energy.

The theorem [`nearby`](FiniteOperations/Sums/Families/GaussianNamedLinearForm.lean) controls approximate linear measurements from one box test on the vector and a bound on the sum of the coefficient radii.

Theorem [`transpose_right`](FiniteOperations/Sums/Families/GaussianNamedRectangle.lean) changes the order of a named rectangular sum inside a comparison by exact equality at every precision.

Theorem [`lift_sum`](FiniteOperations/Sums/Families/GaussianNamedFiniteSumLift.lean) lifts an entire family to a common parameter through an arbitrary projection.

Theorem [`project`](FiniteOperations/Sums/Families/GaussianNamedCoordinateProjection.lean) recovers a coordinate of a named vector by a linear form with a single unit entry.

Theorem [`left`](FiniteOperations/Sums/Families/GaussianNamedLinearFactor.lean) distributes a scalar over a named linear form and regroups it with each weight.

The theorem [`apart`](Apartness/GaussianNamedFractionApart.lean) bounds a positive rational name away from zero using the binary length of its denominator.

The theorem [`product`](FiniteOperations/Products/Identities/GaussianNamedProductRoot.lean) multiplies two named roots while retaining their lower bounds and identifying the square of the result.

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
