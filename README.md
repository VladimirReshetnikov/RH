# RH

This repository contains Lean 4 formalizations of results about the Riemann zeta function, Dirichlet L-functions and intuitionistic primitive recursive arithmetic (iPRA).

- **[`grh/Lean/grh/`](grh/Lean/grh/README.md)** contains a **complete proof of RH and Dirichlet GRH** in Lean 4 + Mathlib (unrestricted, not limited to iPRA), provided here as a **read-only reference** (separate Lake project on Lean `v4.36.0`).
- **[`qrh/`](qrh/README.md)** contains OpenAI’s proof that the Riemann zeta function has no zeros with real part greater than 7/8, ported to Lean and Mathlib 4.36.0.
- **[`pra/Derivations/Lean/IPRADerivations/`](pra/Derivations/Lean/IPRADerivations/README.md)** proves a large body of mathematics across 11 areas inside the embedded iPRA proof calculus `Prf PRAAx` (about 16,600 Lean modules on 13 December 2026).
- **[`pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/`](pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/README.md)** contains the **work-in-progress proof of Dirichlet GRH embedded in iPRA** (about 11,000 Lean modules on 13 December 2026), targeting `Prf PRAAx [] RiemannIPRA.GRH` (and `RiemannIPRA.RH`). Because `Prf` is a Lean `Prop`, proving either target only requires proving in Lean that an iPRA derivation exists, without needing to construct an explicit or computable proof term.

## Repository map

| Directory | What it contains |
|---|---|
| [`grh/`](grh/README.md) | The standalone read-only GRH proof ([`grh/Lean/grh/`](grh/Lean/grh/README.md)), plus the Dirichlet GRH consequences research article (`grh/Article/`) and its Lean formalization ([`grh/Lean/`](grh/Lean/README.md)). |
| [`qrh/`](qrh/README.md) | The standalone quasi-RH proof and its [statement and axiom check](qrh/QRH.lean). |
| [`pra/`](pra/README.md) | All intuitionistic primitive recursive arithmetic (iPRA) work: |
| ├─ [`pra/ConciseIPRA/`](pra/ConciseIPRA/README.md) | The `ConciseIPRA` proof calculus (`Prf PRAAx`, `T_eq`, native scalar core `NPrf`), mutual bi-interpretation proofs, unified article, and checker artifacts. |
| ├─ [`pra/Derivations/`](pra/Derivations/README.md) | The `IPRADerivations` Lean library (multi-field iPRA theorems + WIP GRH in iPRA), claim ledgers, and proof patterns. |
| ├─ [`pra/Bridge/`](pra/Bridge/README.md) | `IPRABridge`: transport between Foundation iPRA (used in ProveIt) and `ConciseIPRA`'s `Prf PRAAx`. |
| └─ [`pra/docs/`](pra/docs/README.md) | Long-form architecture/guide/plan reports ([`pra/docs/reports/`](pra/docs/reports/README.md)), 183 delivered unverified proof packets ([`pra/docs/proofs/`](pra/docs/proofs/README.md)), and archived reports ([`pra/docs/archived/`](pra/docs/archived/README.md)). |

## Where to start reading

| Goal | Start here |
|---|---|
| Understand the general architecture of iPRA proofs in this repo | [`pra/docs/reports/ipra_proofs_structure/`](pra/docs/reports/ipra_proofs_structure/README.md) |
| Survey what the whole `IPRADerivations` library proves, area by area | [`pra/docs/reports/ipra_source_guide/`](pra/docs/reports/ipra_source_guide/README.md) |
| Understand the WIP GRH proof in iPRA (existing derivations & remaining roadmap) | [`pra/docs/reports/grh_ipra_proof/`](pra/docs/reports/grh_ipra_proof/README.md), [`AnalyticNumberTheory/GRH/`](pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/README.md), & [`pra/Derivations/GRH-CLAIMS.md`](pra/Derivations/GRH-CLAIMS.md) |
| Read the standalone classical/Mathlib GRH proof (read-only reference) | [`grh/Lean/grh/GUIDE.md`](grh/Lean/grh/GUIDE.md) & [`grh/Lean/grh/README.md`](grh/Lean/grh/README.md) |
| Read the proof that $\Re(s) > 7/8$ implies $\zeta(s) \ne 0$ | [Quasi-RH overview](qrh/README.md) and [theorem](qrh/OAI/NumberTheory/DirichletL/Nonvanishing.lean) |
| Compare the QRH and GRH proofs and their use in iPRA | [Proof strategies and a possible fixed-exponent milestone](pra/Derivations/QRH-STRATEGY.md) |
| Learn proof-engineering patterns for writing/shortening iPRA derivations | [`pra/Derivations/PATTERNS.md`](pra/Derivations/PATTERNS.md) & [`pra/docs/reports/ipra_derivations_simplification_2026-12-05/`](pra/docs/reports/ipra_derivations_simplification_2026-12-05/README.md) |

## Building and toolchains

The [root](lake-manifest.json), [GRH](grh/Lean/grh/lake-manifest.json) and [quasi-RH](qrh/lake-manifest.json) projects use Lean and Mathlib **v4.36.0** with the same dependency revisions. Each project has its own build outputs.

With [Leap](https://github.com/zksecurity/leap) installed, run these commands from the repository root.

```sh
leap cache get
leap build                         # ConciseIPRA, IPRADerivations and GRHArticle
(cd grh/Lean/grh && leap cache get && leap build)
(cd qrh && leap cache get && leap build)
```

For a focused build, pass a single library or module, e.g. `leap build ConciseIPRA` or `leap build IPRADerivations.Core.BinderTactics`. The [GRH proof](grh/Lean/grh/README.md) has separate instructions for checking its axioms. The [quasi-RH target](qrh/QRH.lean) prints its axioms during the build.

The checked-in toolchain files also work with stock Lean. Run `lake exe cache get` and `lake build` in each project directory. An explicit `lake +leanprover/lean4:v4.36.0` selects stock Lean even with a local Elan override.

If Leap aborts on [MixedSepticSeeds](https://github.com/zksecurity/leap/issues/44) or [GaussSums](https://github.com/zksecurity/leap/issues/48), use the corresponding pair of commands below. Stock Lean builds the affected module and its imports. Leap can then reuse the compiled module.

```sh
lake +leanprover/lean4:v4.36.0 build +IPRADerivations.Algebra.DividedPowers.MixedSepticSeeds
leap build

cd grh/Lean/grh
lake +leanprover/lean4:v4.36.0 build +Lib.Shimura.GoodReduction.GaussSums
leap build
```

If an import changed during a build, use `leap build -R` to [refresh the build plan](https://github.com/zksecurity/leap/issues/67).

### Axiom checks

Use stock Lean for the [iPRA audits](pra/Derivations/Lean/README.md) and the [GRH axiom report](grh/Lean/grh/README.md#build). On Leap revision `5bb8207736`, `#print axioms repeatM` [reports an extra dependency](https://github.com/zksecurity/leap/issues/43) on `dite.congr_simp`. Stock Lean 4.36 reports only `propext`, `Classical.choice` and `Quot.sound`. This difference makes the focused iPRA audit fail on Leap.

### Other workspaces and sparse checkouts

The [Foundation bridge](pra/Bridge/README.md) is an opt-in library built in the [ProveIt workspace](https://github.com/VladimirReshetnikov/ProveIt). In a sparse checkout that omits `grh/Lean/GRHArticle/`, build the two iPRA libraries explicitly with `leap build ConciseIPRA IPRADerivations`.
