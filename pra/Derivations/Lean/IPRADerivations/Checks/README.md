# `Checks` (axiom audit and tactic tests)

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **14 Lean modules** that are deliberately excluded from the umbrella file [`IPRADerivations.lean`](../../IPRADerivations.lean):

- **[`Axioms.lean`](Axioms.lean)** — automated library-wide axiom audit. It traverses every declaration of every module in `IPRADerivations` (nothing is registered by hand) and fails the build if any declaration depends on anything beyond Lean's standard `propext`, `Quot.sound`, and `Classical.choice`.
- **13 tactic regression suites:** `AlgebraTacticsTests.lean`, `BinderTacticsTests.lean`, `CongruenceTacticTests.lean`, `EvalTacticsTests.lean`, `GaussianFieldTacticsTests.lean`, `InductTacticsTests.lean`, `LogicTacticsTests.lean`, `NameTacticsTests.lean`, `OrderTacticsTests.lean`, `QSumTacticsTests.lean`, `RewriteTacticsTests.lean`, `SumTacticsTests.lean`, and `ValueBoundTacticsTests.lean`.

Build individual check modules from the repository root with `lake build +IPRADerivations.Checks.<Module>`.
