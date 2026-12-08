# ConciseIPRA Lean library

Back to [ConciseIPRA README](../README.md).

This directory is the `srcDir` for the `ConciseIPRA` Lake library declared in the root [`lakefile.toml`](../../../lakefile.toml) (namespace `LeanProofs.ConciseIPRA`, Lean `v4.32.0`).

Build the library from the repository root with:

```bash
lake build ConciseIPRA
```

Or build a single module:

```bash
lake build +ConciseIPRA.NativeBiInterpretation
```

All 113 Lean modules live in [`ConciseIPRA/`](ConciseIPRA/README.md).
