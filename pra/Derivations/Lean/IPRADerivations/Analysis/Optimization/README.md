# `Analysis/Optimization`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **29 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Constructive optimization: aggregates, convexity (secants, moduli, regular names), and cube infimum estimates. [Take a maximum over an interval](RationalIntervalMaximum.lean), including the empty case.

[Select an index with greatest squared value](RationalSquareMaximum.lean) over
a nonempty interval. Comparisons allow arbitrary rational codes.
Well-formedness lets a vanishing maximum identify all zero codes.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Aggregates/` | 5 | Aggregate extremal bounds. |
| `Convexity/` | 16 | Secants, convexity moduli, and convex regular names. |
| `CubeInfimum/` | 4 | Infimum bounds on rational cubes. |

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
