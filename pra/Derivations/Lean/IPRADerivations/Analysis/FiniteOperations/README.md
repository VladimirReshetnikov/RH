# `Analysis/FiniteOperations`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **41 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Finite differences, finite sums, finite products, and periodic-grid derivative certificates.

[Signed blocks](FiniteSums/SignedBlocks.lean) bounds a sum of decreasing
integer terms and characterizes equality by constancy on the block.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `FiniteDifferences/` | 3 | Discrete forward/higher difference operators and identities. |
| `FiniteProducts/` | 8 | Finite product identities and bounds. |
| `FiniteSums/` | 8 | Finite sum identities and bounds. |
| `PeriodicGrids/` | 22 | Signed observations, periodic derivative certificates, cubic Taylor identities, and discrete derivatives. |

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
