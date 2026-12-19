# ConciseIPRA Lean library

Back to [ConciseIPRA README](../README.md).

This directory is the `srcDir` for the `ConciseIPRA` Lake library declared in the root [`lakefile.toml`](../../../lakefile.toml) (namespace `LeanProofs.ConciseIPRA`, [Lean](../../../lean-toolchain) and Mathlib `v4.36.0`).

Run these commands from the RH repository root.

| Target | [Leap](https://github.com/zksecurity/leap) | Stock Lean |
|---|---|---|
| Entire library | `leap build ConciseIPRA` | `lake build ConciseIPRA` |
| Native bi-interpretation | `leap build ConciseIPRA.NativeBiInterpretation` | `lake build +ConciseIPRA.NativeBiInterpretation` |

All 113 Lean modules live in [`ConciseIPRA/`](ConciseIPRA/README.md).
