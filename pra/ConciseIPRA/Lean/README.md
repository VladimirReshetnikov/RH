# ConciseIPRA Lean library

Back to [ConciseIPRA README](../README.md).

This directory is the `srcDir` for the `ConciseIPRA` Lake library declared in the root [`lakefile.toml`](../../../lakefile.toml) (namespace `LeanProofs.ConciseIPRA`, [Lean](../../../lean-toolchain) and Mathlib `v4.36.0`).

Run these commands from the RH repository root.

| Target | [Leap](https://github.com/zksecurity/leap) | Stock Lean |
|---|---|---|
| Entire library | `leap build ConciseIPRA` | `lake build ConciseIPRA` |
| Native bi-interpretation | `leap build ConciseIPRA.NativeBiInterpretation` | `lake build +ConciseIPRA.NativeBiInterpretation` |

Use `import ConciseIPRA` to compare calculi in one file. For an individual
proof, import the module you need, for example `ConciseIPRA.Deduction`.

The [root module](ConciseIPRA.lean) imports all 113 [library modules](ConciseIPRA/README.md)
through their dependencies. This also checks that their declarations can
coexist. When adding a module without another importer, add it to the root
module as well.
