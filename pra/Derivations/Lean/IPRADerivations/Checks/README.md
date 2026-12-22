# `Checks` (axiom audit and tactic tests)

Back to [`IPRADerivations/README.md`](../README.md).

Of the 27 Lean modules here, [`IPRADerivations.lean`](../../IPRADerivations.lean) imports only `AxiomCommand`.

- **[`Axioms.lean`](Axioms.lean)** — automated library-wide axiom audit. It traverses every declaration of every module in `IPRADerivations` (nothing is registered by hand) and fails the build if any declaration depends on anything beyond Lean's standard `propext`, `Quot.sound`, and `Classical.choice`.
- **[`AxiomCommand.lean`](AxiomCommand.lean)** — defines the command `#ipra_axiom_audit` that the audits run. It checks every declaration of every loaded module `IPRADerivations.*`. It imports only `Lean`, and it is the one module of this directory that the umbrella does import.
- **[`ExistenceMeans.lean`](ExistenceMeans.lean)** audits the general methods for proving that an iPRA derivation exists and their applications to RH, GRH and ERH. It covers negative translation, truth at numerals, bounded case distinction, threshold arguments, maximal consistent extensions, Henkin compactness, generated submodels and countable models. The analytic criteria are covered by `Axioms.lean`.
- The **24 tactic regression suites** are `AlgebraTacticsTests.lean`, `BinderTacticsTests.lean`, `BoundedInductTacticTests.lean`, [`BoundedInductionImports.lean`](BoundedInductionImports.lean), [`CertificateTacticsTests.lean`](CertificateTacticsTests.lean), `CongruenceTacticTests.lean`, [`DerivationTacticTests.lean`](DerivationTacticTests.lean) (`ipra_derive`), `EvalTacticsTests.lean`, `GaussianFieldTacticsTests.lean`, `InductTacticsTests.lean`, `LogicTacticsTests.lean`, [`MatrixIntegralityTacticTests.lean`](MatrixIntegralityTacticTests.lean), `MatrixProductTacticTests.lean`, `NameTacticsTests.lean`, `OrderTacticsTests.lean`, `PowerTacticsTests.lean`, `QSumTacticsTests.lean`, [`Rec2TacticTests.lean`](Rec2TacticTests.lean), `RewriteTacticsTests.lean`, [`SequenceLookupTacticTests.lean`](SequenceLookupTacticTests.lean), [`SignedLinearCombinationTests.lean`](SignedLinearCombinationTests.lean), `SumTacticsTests.lean`, `TableLookupTacticTests.lean`, and `ValueBoundTacticsTests.lean`.

Run each check from the RH repository root. For example, run the binder tactic tests with `leap build IPRADerivations.Checks.BinderTacticsTests` or `lake build +IPRADerivations.Checks.BinderTacticsTests`.
