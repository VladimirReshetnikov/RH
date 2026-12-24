# `Analysis/FiniteOperations`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **48 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Finite differences, finite sums, finite products, and periodic-grid derivative certificates.

[Compare signed observations](PeriodicGrids/Observations/GaussianSignedObservationComparison.lean)
at different denominators. The proof adds the displacement
of the sample and both rounding errors.

[Paired signed sums](FiniteSums/SignedUniform.lean) admit a uniform bound on their linear combination, with the order of a double sum exchangeable.
For a weakly decreasing list of signed terms, [`block_bounds`](FiniteSums/SignedBlocks.lean)
bounds the sum over `[j,k)` above by `(k-j) V[j]` and below by `(k-j) V[m-1]`,
where `m` is the length of the list. Both bounds are zero if the block is empty.
Equality at the upper bound forces the block to be constant by `plateau`.
[Constant runs](FiniteSums/SignedRuns.lean) give an upper bound by extending a block of equal terms.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `FiniteDifferences/` | 3 | Discrete forward/higher difference operators and identities. |
| `FiniteProducts/` | 9 | [Powers of products](FiniteProducts/PowerProducts.lean). Finite product identities and bounds. |
| `FiniteSums/` | 13 | [Select a large summand](FiniteSums/FourierSelection.lean), [transfer the bound to named values](FiniteSums/FourierNamedSelection.lean), and [find a common index with two nonzero factors](FiniteSums/FourierFactors.lean). Finite sum identities and bounds. |
| `PeriodicGrids/` | 23 | Signed observations, periodic derivative certificates, cubic Taylor identities, and discrete derivatives. |

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
