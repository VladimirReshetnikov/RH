# `Checks` (axiom audit and tactic tests)

Back to [`IPRADerivations/README.md`](../README.md).

Of the 18 Lean modules here, [`IPRADerivations.lean`](../../IPRADerivations.lean) imports only `AxiomCommand`.

- **[`Axioms.lean`](Axioms.lean)** — automated library-wide axiom audit. It traverses every declaration of every module in `IPRADerivations` (nothing is registered by hand) and fails the build if any declaration depends on anything beyond Lean's standard `propext`, `Quot.sound`, and `Classical.choice`.
- **[`AxiomCommand.lean`](AxiomCommand.lean)** — defines the command `#ipra_axiom_audit` that the audits run. It checks every declaration of every loaded module `IPRADerivations.*`. It imports only `Lean`, and it is the one module of this directory that the umbrella does import.
- **[`ExistenceMeans.lean`](ExistenceMeans.lean)** — the same audit restricted to the modules that state the general means by which a derivation is shown to exist (classical PRA and the negative translation, truth at numerals and bounded case distinction, maximal consistent extensions, truth in every countable model) and the two modules that apply them to `RiemannIPRA.RH`. It loads about fifty modules of the library, so it builds in minutes without the rest. It audits no criterion for RH; `Axioms.lean` does.
- **15 tactic regression suites:** `AlgebraTacticsTests.lean`, `BinderTacticsTests.lean`, `BoundedInductTacticTests.lean`, `CongruenceTacticTests.lean`, `EvalTacticsTests.lean`, `GaussianFieldTacticsTests.lean`, `InductTacticsTests.lean`, `LogicTacticsTests.lean`, `NameTacticsTests.lean`, `OrderTacticsTests.lean`, `PowerTacticsTests.lean`, `QSumTacticsTests.lean`, `RewriteTacticsTests.lean`, `SumTacticsTests.lean`, and `ValueBoundTacticsTests.lean`.

Run each check from the RH repository root. For example, run the binder tactic tests with `leap build IPRADerivations.Checks.BinderTacticsTests` or `lake build +IPRADerivations.Checks.BinderTacticsTests`.
