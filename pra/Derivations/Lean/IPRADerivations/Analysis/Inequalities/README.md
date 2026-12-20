# `Analysis/Inequalities`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **42 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Constructive analytic inequalities: nonnegative arithmetic, contraction, positive-radius, and weighted AM–GM / Cauchy–Schwarz comparisons.

[Normed ring estimates](NormedRingEstimates.lean) combine bounds on two factors and their changes into a bound on the change of their product. They also bound the error in a comparison with a product when both samples are approximate.

[Finite products](NormedProducts.lean) extend the norm bound to any finite family. An upper bound on all the other factors turns a lower bound on the product into one on the chosen factor.

[Weight interpolation](NonnegativeArithmetic/WeightPowerInterpolation.lean)
uses natural powers to combine a unit bound and an inverse-square bound.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Contraction/` | 7 | Exact and inexact contraction inequalities. |
| `NonnegativeArithmetic/` | 23 | Nonnegative arithmetic, [tuple coverage](NonnegativeArithmetic/TupleCoverage.lean), [weighted coverage](NonnegativeArithmetic/TupleWeights.lean), [monotonicity of marked word counts](NonnegativeArithmetic/TupleMonotonicity.lean), [individual widths from a product bound](NonnegativeArithmetic/ProductWidths.lean), [rounding to whole periods](NonnegativeArithmetic/RetainedBlocks.lean), [room for power-sized periods](NonnegativeArithmetic/PowerPeriodRoom.lean), [rounding a group count](NonnegativeArithmetic/PeriodicGroups.lean), [dyadic bounds for products](NonnegativeArithmetic/DyadicBounds.lean), [dyadic polynomial bounds](NonnegativeArithmetic/DyadicPolynomialBound.lean), [power bounds for weighted squares](NonnegativeArithmetic/ProductPowerBound.lean), [cost of the complement](NonnegativeArithmetic/ComplementCost.lean), and [geometric decay log budgets](NonnegativeArithmetic/GeometricDecayLogBudget.lean). |
| `PositiveRadius/` | 2 | Positive-radius apartness and lower bounds. |
| `Weighted/` | 3 | Weighted AM–GM and Cauchy–Schwarz inequalities. |
| `WeightedComparison/` | 5 | Weighted comparison bounds. |

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
