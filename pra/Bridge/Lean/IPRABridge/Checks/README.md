# `IPRABridge` checks

Back to [`IPRABridge/README.md`](../README.md) and [Bridge README](../../../README.md).

These 7 modules test symbol comparisons, round-trip transports, and open/scoped sequent reflection. Build them from the ProveIt repository root (e.g., `lake build +IPRABridge.Checks.Arithmetic`):

| Module | What it checks |
|---|---|
| [`Arithmetic.lean`](Arithmetic.lean) | Transport of shared `IPRADerivations` arithmetic lemmas (such as additive left cancellation) to Foundation's `PRALanguage` symbols. |
| [`BoundedSearch.lean`](BoundedSearch.lean) | Comparison and transport of bounded-search codes between Foundation and ConciseIPRA. |
| [`ComparisonBits.lean`](ComparisonBits.lean) | Order and equality comparison-bit encodings across the bridge. |
| [`OpenSequents.lean`](OpenSequents.lean) | Open-sequent transport with compound argument terms, parameterized induction, and existential elimination. |
| [`Roundtrip.lean`](Roundtrip.lean) | Closed sentence and order round-trip biconditionals. |
| [`ScopedSequents.lean`](ScopedSequents.lean) | Finite-scope sequent reflection preserving distinct free-variable labels. |
| [`ZFCEquations.lean`](ZFCEquations.lean) | Transport of ZFC/arithmetic equation checks through the bridge interface. |
