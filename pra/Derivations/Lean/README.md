# `IPRADerivations` Lean sources

Back to [`pra/Derivations/README.md`](../README.md).

This directory is the `srcDir` for the `IPRADerivations` Lake library declared in the root [`lakefile.toml`](../../../lakefile.toml) (namespace `LeanProofs.IPRA`, Lean `v4.32.0`).

Build from the repository root with:

```bash
lake build IPRADerivations
```

| Path | Role |
|---|---|
| [`IPRADerivations.lean`](IPRADerivations.lean) | Root umbrella file importing all mathematical modules in the library (excluding `Checks/`). |
| [`IPRADerivations/`](IPRADerivations/README.md) | All 12,627 Lean modules organized across 11 mathematical and foundational areas, including the WIP GRH proof under `AnalyticNumberTheory/GRH/`. |
