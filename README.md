# RH

This repository combines two related Lean 4 formalization efforts around the Generalized Riemann Hypothesis (GRH) and intuitionistic primitive recursive arithmetic (iPRA):

- **[`grh/Lean/grh/`](grh/Lean/grh/README.md)** contains a **complete proof of RH and Dirichlet GRH** in Lean 4 + Mathlib (unrestricted, not limited to iPRA), provided here as a **read-only reference** (separate Lake project on Lean `v4.35.0`).
- **[`pra/Derivations/Lean/IPRADerivations/`](pra/Derivations/Lean/IPRADerivations/README.md)** proves a large body of mathematics across 11 areas inside the embedded iPRA proof calculus `Prf PRAAx` (about 16,600 Lean modules on 13 December 2026).
- **[`pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/`](pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/README.md)** contains the **work-in-progress proof of Dirichlet GRH embedded in iPRA** (about 11,000 Lean modules on 13 December 2026), targeting `Prf PRAAx [] RiemannIPRA.GRH` (and `RiemannIPRA.RH`). Because `Prf` is a Lean `Prop`, proving either target only requires proving in Lean that an iPRA derivation exists, without needing to construct an explicit or computable proof term.

## Repository map

| Directory | What it contains |
|---|---|
| [`grh/`](grh/README.md) | The standalone read-only GRH proof ([`grh/Lean/grh/`](grh/Lean/grh/README.md)), plus the Dirichlet GRH consequences research article (`grh/Article/`) and its Lean formalization ([`grh/Lean/`](grh/Lean/README.md)). |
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
| Learn proof-engineering patterns for writing/shortening iPRA derivations | [`pra/Derivations/PATTERNS.md`](pra/Derivations/PATTERNS.md) & [`pra/docs/reports/ipra_derivations_simplification_2026-12-05/`](pra/docs/reports/ipra_derivations_simplification_2026-12-05/README.md) |

## Building and toolchains

- **Root Lake workspace** ([`lakefile.toml`](lakefile.toml), Lean `v4.32.0`): `lake build` builds `ConciseIPRA`, `IPRADerivations`, and `GRHArticle` (or build a single target such as `lake build IPRADerivations`).
- **Standalone GRH proof** ([`grh/Lean/grh/`](grh/Lean/grh/README.md)): separate Lake project pinning Lean `v4.35.0` and its own Mathlib revision; treat as a read-only reference.
- **Foundation bridge** ([`pra/Bridge/`](pra/Bridge/README.md)): opt-in library `IPRABridge`, built inside the [ProveIt workspace](https://github.com/VladimirReshetnikov/ProveIt).
- **Sparse checkouts**: working trees configured for the iPRA GRH work (`grh/Lean/grh` and `pra`) may omit `grh/Article/`, `grh/Lean/GRHArticle/`, and `grh/docs/` on disk even though they remain tracked in git history.
