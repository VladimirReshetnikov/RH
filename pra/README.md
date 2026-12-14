# Primitive recursive arithmetic

Back to [repository root README](../README.md).

This directory holds the repository's work on **intuitionistic primitive recursive arithmetic (iPRA)**: first-order intuitionistic logic with equality, a function symbol for every primitive recursive definition with its defining equations, successor axioms, and induction for quantifier-free formulas.

Top-level coordination documents:
- [`UNIFICATION-PLAN.md`](UNIFICATION-PLAN.md) — shared theorem interface, bridge work, and adoption across the repository.
- [`DEPENDENCIES.md`](DEPENDENCIES.md) — source and provider inventory.
- [`ENDPOINTS.md`](ENDPOINTS.md) — checked endpoint receipts.

## Directory overview

| Path | What it is | Status |
|---|---|---|
| [`ConciseIPRA/`](ConciseIPRA/README.md) | Minimal complete presentations of theories bi-interpretable with iPRA, the unified article, executable checker artifacts, and the `ConciseIPRA` Lean library (`Prf PRAAx`, `T_eq`, `NPrf`). | Lean library, checked by the kernel |
| [`Derivations/`](Derivations/README.md) | The `IPRADerivations` Lean library (about 16,600 modules across 11 areas on 13 December 2026) proving theorems in `ConciseIPRA`'s `Prf PRAAx`, including the **WIP Dirichlet GRH proof** in [`AnalyticNumberTheory/GRH/`](Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/README.md). | Lean library, checked by the kernel (GRH closed judgment open) |
| [`Bridge/`](Bridge/README.md) | `IPRABridge`: transport between Foundation iPRA (used in ProveIt's Busy Beaver / DiophantineConsistency work) and `ConciseIPRA`'s `Prf PRAAx`. | Lean library, checked in ProveIt |
| [`docs/`](docs/README.md) | Long-form guides/plans ([`docs/reports/`](docs/reports/README.md)), 183 delivered proof packets ([`docs/proofs/`](docs/proofs/README.md)), archived reports ([`docs/archived/`](docs/archived/README.md)), and incoming drop box (`docs/incoming/`). | Mixed (see subdirectory READMEs) |

## ConciseIPRA

[`ConciseIPRA/`](ConciseIPRA/README.md) asks how small a complete proof checker for a theory bi-interpretable with iPRA can be. Its Lean library ([`ConciseIPRA/Lean/`](ConciseIPRA/Lean/README.md), 113 modules, namespace `LeanProofs.ConciseIPRA`) formalizes the native scalar core (`NPrf`), `T_eq`, and ordinary iPRA (`Prf PRAAx`), proving them mutually bi-interpretable (`pra_iff_native`) and consistent. Its written mathematics is unified in [`ConciseIPRA/docs/Article/`](ConciseIPRA/docs/Article/README.md) and its 192 executable checker packages live in [`ConciseIPRA/Artifacts/`](ConciseIPRA/Artifacts/README.md).

## Derivations (including WIP GRH in iPRA)

[`Derivations/`](Derivations/README.md) is the Lake library `IPRADerivations` (namespace `LeanProofs.IPRA`). Closed object-theory theorems have type `[] ⊢[PRAAx] φ` (`Prf PRAAx [] φ`) and are checked by Lean's kernel (with `Checks/Axioms.lean` auditing every declaration for standard axioms only). Because `Prf` is a Lean `Prop`, proving `[] ⊢[PRAAx] φ` establishes the *existence* of an iPRA derivation rather than requiring an explicit or computable proof term, so classical and non-constructive metatheoretic proofs in Lean (distinct from standard-model truth in `ℕ`) are valid. The library is built bottom-up from [`Core/`](Derivations/Lean/IPRADerivations/Core/README.md) and [`Foundations/`](Derivations/Lean/IPRADerivations/Foundations/README.md) through algebra, represented analysis, combinatorics, diophantine number theory, geometry, probability, topology, and analytic number theory.

The largest single development is the **work-in-progress formalization of Dirichlet GRH in iPRA** under [`Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/`](Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/README.md) (about 11,000 modules on 13 December 2026), tracked live in [`Derivations/GRH-CLAIMS.md`](Derivations/GRH-CLAIMS.md).

## Reports

[`docs/reports/`](docs/reports/README.md) holds long-form LaTeX/PDF reports about `IPRADerivations`:

- [`ipra_proofs_structure/`](docs/reports/ipra_proofs_structure/README.md) — general architecture of iPRA proofs in this library.
- [`ipra_source_guide/`](docs/reports/ipra_source_guide/README.md) — area-by-area survey of `IPRADerivations`.
- [`grh_ipra_proof/`](docs/reports/grh_ipra_proof/README.md) — unified guide and completion roadmap for Dirichlet GRH in iPRA (existing derivations, `Completion` modules, 37 work packages, and current frontier).
- [`ipra_derivations_simplification_2026-12-05/`](docs/reports/ipra_derivations_simplification_2026-12-05/README.md) — proof-engineering guide for shortening existing proofs.
- [`external_research_2026-12-10/`](docs/reports/external_research_2026-12-10/README.md) — three external research reports on the remaining inputs of the RH derivation (unverified proposals).
- [`rh_ipra_last_mile/`](docs/reports/rh_ipra_last_mile/README.md) — a review of 13 December 2026 of what separates the reference Lean proof of RH from a derivation in iPRA, with a recommended target and an implementation order.
- [`rh_ipra_frontier/`](docs/reports/rh_ipra_frontier/README.md) — the follow-up of 14 December 2026: a rank obstruction in the local comparison with a repair, CM map certificates, and what remains for the global family, the rank and the joint price.

Earlier superseded reports — notably the original GRH-to-iPRA translation study — are archived in [`docs/archived/`](docs/archived/README.md).

## Proof packets

[`docs/proofs/`](docs/proofs/README.md) files **183 research packets** delivered from 14 to 22 November 2026 across nine mathematical areas. Each gives a finitary, quantitative proof meant for iPRA, usually with exact-arithmetic reference code and a Lean blueprint.

| Area | Packets | Examples |
|---|---:|---|
| [`algebra/`](docs/proofs/algebra/README.md) | 9 | fundamental theorem of algebra, Puiseux expansions, Abel–Ruffini, Cayley–Hamilton, Bring radicals |
| [`analysis/`](docs/proofs/analysis/README.md) | 19 | FTC, Stirling, Gamma/Beta/Barnes G, hypergeometric/Meijer G, Lambert W, Stokes, implicit function |
| [`analytic-number-theory/`](docs/proofs/analytic-number-theory/README.md) | 19 | PNT, Dirichlet, Bertrand, Mertens, Möbius, Robin, zeta functional equation, RH/GRH/ERH criteria |
| [`combinatorics/`](docs/proofs/combinatorics/README.md) | 6 | Bell, Catalan, Fibonacci/Lucas, finite Ramsey, finite combinatorics and graph theory |
| [`diophantine-number-theory/`](docs/proofs/diophantine-number-theory/README.md) | 16 | Pell, Fermat two-squares, Lagrange four-squares, FLT (small exponents), Minkowski, transcendence |
| [`foundations/`](docs/proofs/foundations/README.md) | 66 | cross-domain frameworks of certificates, finite demand, FIBER, contracts, and observation cuts |
| [`geometry/`](docs/proofs/geometry/README.md) | 35 | isoperimetric inequality, Platonic solids, spherical trigonometry, Zariski descent, tilings |
| [`probability/`](docs/proofs/probability/README.md) | 5 | central limit theorems, expected value, medians, normal distribution, constructive probability |
| [`topology/`](docs/proofs/topology/README.md) | 8 | Jordan curve theorem, invariance of dimension, Brouwer, hairy ball, knots, general topology |

**None of these packets has been verified** — they are filed as delivered, and their summaries repeat what each packet claims. Kernel-checked derivations of results from these packets live in [`Derivations/`](Derivations/README.md) and are tracked in [`Derivations/PROGRESS.md`](Derivations/PROGRESS.md). Omitted archive members are recorded in [`docs/proofs/OMITTED.tsv`](docs/proofs/OMITTED.tsv) and [`docs/proofs/OMITTED-NOTES.md`](docs/proofs/OMITTED-NOTES.md).

## Delivering new material

New proof packets arrive as `.zip` archives in `docs/incoming/` (currently empty except `.gitkeep`), are placed under `docs/proofs/<area>/<archive name>/`, recorded in [`docs/proofs/README.md`](docs/proofs/README.md) and the area catalog, and removed from `docs/incoming/`. `ConciseIPRA` has its own drop directory at `ConciseIPRA/docs/incoming/`.
