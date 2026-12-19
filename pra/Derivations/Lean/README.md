# `IPRADerivations` Lean sources

Back to [`pra/Derivations/README.md`](../README.md).

This directory is the `srcDir` for the `IPRADerivations` Lake library declared in the root [`lakefile.toml`](../../../lakefile.toml) (namespace `LeanProofs.IPRA`, [Lean](../../../lean-toolchain) and Mathlib `v4.36.0`).

From the RH repository root, build the library with [Leap](https://github.com/zksecurity/leap) using `leap build IPRADerivations`, or with stock Lean using `lake build IPRADerivations`.

The library imports the audit command. Run the [audits and tactic tests](IPRADerivations/Checks/README.md) separately. Use stock Lean for the audits because of a [difference in Leap’s axiom reports](../../../README.md#axiom-checks).

```sh
lake +leanprover/lean4:v4.36.0 build +IPRADerivations.Checks.ExistenceMeans  # focused
lake +leanprover/lean4:v4.36.0 build +IPRADerivations.Checks.Axioms          # full library
```

| Path | Role |
|---|---|
| [`IPRADerivations.lean`](IPRADerivations.lean) | Root umbrella file importing all mathematical modules in the library. |
| [`IPRADerivations/`](IPRADerivations/README.md) | About 16,600 Lean modules (13 December 2026) organized across 11 mathematical and foundational areas, including the WIP GRH proof under `AnalyticNumberTheory/GRH/`. |
