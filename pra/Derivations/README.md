# iPRA derivations of theorems from the proof packets

The [iPRA unification plan](../UNIFICATION-PLAN.md) sets out how shared arithmetic proofs here are reused at Foundation symbols and in application endpoints.

This directory holds machine-checked derivations, in intuitionistic primitive recursive arithmetic (iPRA), of theorems across multiple mathematical fields — including the work-in-progress formalization of Dirichlet GRH in [`AnalyticNumberTheory/GRH/`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/README.md) — whose finitary blueprints come from the research packets of [`docs/proofs/`](../docs/proofs/README.md) and the GRH reports of [`docs/reports/`](../docs/reports/README.md).

## Object calculus and verification

The derivations live in the embedded calculus `Prf PRAAx` of [`ConciseIPRA`](../ConciseIPRA/README.md): a function symbol for every primitive recursive definition, its defining equations, the successor axioms, and quantifier-free induction over intuitionistic natural deduction with equality. Closed object-theory endpoints have the type

```lean
([] : List (Fm PTm 0)) ⊢[PRAAx] φ
```

for an explicit iPRA sentence `φ`, checked by Lean's kernel. Crucially, `Prf` is an inductive `Prop`, so proving `([] : List (Fm PTm 0)) ⊢[PRAAx] φ` establishes the *existence* of an iPRA derivation — it does not require constructing an explicit or computable derivation term. Classical and non-constructive metatheoretic proofs in Lean (for instance via Zorn's lemma and maximal consistent extensions, negative translation `Foundations/NegativeTranslation.lean`, or completeness/conservation metatheorems over all models of `PRAAx`, though not truth in `ℕ` alone) are valid as long as they pass [`Checks/Axioms.lean`](Lean/IPRADerivations/Checks/Axioms.lean). The library also contains conditional constructors, externally parameterized proof families (schemas), and semantic or obstruction metatheorems; inspect each declaration's type and its ledger entry to distinguish these roles. The transfer theorem `ConciseIPRA.pra_iff_native` applies to ordinary object derivations.

The audit file [`Checks/Axioms.lean`](Lean/IPRADerivations/Checks/Axioms.lean) checks every declaration of every module in the library (nothing is registered by hand): the build fails unless each depends only on Lean's standard `propext`, `Quot.sound`, and `Classical.choice` in the metatheory. That audit needs the whole library. [`Checks/ExistenceMeans.lean`](Lean/IPRADerivations/Checks/ExistenceMeans.lean) runs the same audit on the modules, about fifty, that state the non-constructive means named above and can be built on its own in minutes.

Build `IPRADerivations` (namespace `LeanProofs.IPRA`) from the RH repository root with `leap build IPRADerivations` or `lake build IPRADerivations`. See the [Lean build instructions](Lean/README.md) for the separate audit commands.

## Ledgers and companion reports

| Document | Scope |
|---|---|
| [`PROGRESS.md`](PROGRESS.md) | Overall proof-packet formalization progress, theorem additions, and packet inventory. |
| [`GRH-CLAIMS.md`](GRH-CLAIMS.md) | Live obligation-by-obligation and module-by-module ledger for the WIP GRH formalization in iPRA. |
| [`GRH-FINITE-CHARACTER.md`](GRH-FINITE-CHARACTER.md) | A finite count for the ordinary RH character estimate: the factor of two for the normalized split phase, and what the ordinary RH application still requires. |
| [`RH-PRIME-BANDS.md`](RH-PRIME-BANDS.md) | A finite comparison of the ordinary RH milestone with the OpenAI proof of RH; it recommends keeping the determinant proof as the main route and testing Gaussian smoothing at the finite root cut as a separate one. |
| [`RH-BALANCED-GENERATORS.md`](RH-BALANCED-GENERATORS.md) | Finite search for one generator per associate orbit, with checked ingredients and remaining iPRA steps. |
| [`RH-LOCAL-SIGNATURES.md`](RH-LOCAL-SIGNATURES.md) | The finite trace filter, two remaining mass estimates, and a proposed single height cutoff. |
| [`RH-ROTATION-AVERAGES.md`](RH-ROTATION-AVERAGES.md) | Column rank from finite exponential averages, rotation of products of minors, and the remaining theta estimates. |
| [`QRH-STRATEGY.md`](QRH-STRATEGY.md) | Comparison of the QRH and GRH proofs, reusable iPRA infrastructure, and a proposed fixed-exponent milestone on the determinant route. |
| [`GAMMA-CLAIMS.md`](GAMMA-CLAIMS.md) | Source-ledger audit for all 62 Gamma-function claim families. |
| [`FINITE-DEMAND-CLAIMS.md`](FINITE-DEMAND-CLAIMS.md) | Audit of all 17 theorem environments in the finite-demand packet. |
| [`FIBER-CLAIMS.md`](FIBER-CLAIMS.md) | Audit of every claim in the FIBER packet with checked scope and remaining obligations. |
| [`MINKOWSKI-CLAIMS.md`](MINKOWSKI-CLAIMS.md) | Audit of the Minkowski convex-body packet and its certificate extractor. |
| [`NUMBER-THEORY-CLAIMS.md`](NUMBER-THEORY-CLAIMS.md) | Audit of all 106 theorem environments in the number theory survey packet. |
| [`../docs/reports/ipra_proofs_structure/`](../docs/reports/ipra_proofs_structure/README.md) | Report on the general architecture of iPRA proofs in this library. |
| [`../docs/reports/ipra_source_guide/`](../docs/reports/ipra_source_guide/README.md) | Area-by-area architectural survey of `IPRADerivations`. |
| [`../docs/reports/grh_ipra_proof/`](../docs/reports/grh_ipra_proof/README.md) | Unified guide and completion roadmap for the GRH-in-iPRA proof (existing derivations, 37 work packages, and current frontier). |
| [`../docs/reports/ipra_derivations_simplification_2026-12-05/`](../docs/reports/ipra_derivations_simplification_2026-12-05/README.md) | Proof-engineering guide for shortening existing derivations without changing statements. |

## Source checks that need no build

Five scripts under [`tools/`](tools/) read the sources and the ledger as text. Each takes the path of the repository, prints what it finds and exits with status 1 on a finding. They check nothing about proofs.

| Script | What it reports |
|---|---|
| [`tools/name_clash.py`](tools/name_clash.py) | Fully qualified names declared in more than one module. Each such module compiles alone, but the umbrella cannot import both. |
| [`tools/missing_imports.py`](tools/missing_imports.py) | Missing or untracked imports, case mismatches, import cycles, modules outside the umbrella, and missing source files or private declarations named in `open private` commands. |
| [`tools/holes.py`](tools/holes.py) | `sorry`, `admit` as a tactic, axiom declarations, `native_decide` and related constructs. |
| [`tools/links.py`](tools/links.py) | Links from the ledger and the module catalogs to Lean files that no longer exist; with `--apply` it follows git's rename history and repairs them. |
| [`tools/ledger_names.py`](tools/ledger_names.py) | Identifiers cited in the ledger that occur in no source file. |

## Library layout

The [Lean project](Lean/README.md) contains the [umbrella module](Lean/IPRADerivations.lean)
and the [library index with module counts by area](Lean/IPRADerivations/README.md#areas).
Look for `MODULES.md` catalogs within the subject areas, analysis topics and GRH families.

| Area | Scope |
|---|---|
| [`Core/`](Lean/IPRADerivations/Core/README.md) | Semiring laws, integer difference ring (`Q Γ`, `Groth`), order, pairing, search, gcd/Bézout, descent, bounded sums/products, and proof-producing tactics (`ipra_ring`, `ipra_le`, `ipra_zle`, `ipra_congr`). |
| [`Foundations/`](Lean/IPRADerivations/Foundations/README.md) | Bounded Boolean reflection, strong induction, negative translation, CRT, finite-demand/FIBER/contract frameworks, and representation obstructions. |
| [`Algebra/`](Lean/IPRADerivations/Algebra/README.md) | Cayley–Hamilton (fixed and general size), determinants/adjugates, Lagrange inversion, algebraic irrationality/impossibility, Bring radicals, and stable spectral observables. |
| [`Analysis/`](Lean/IPRADerivations/Analysis/README.md) | Represented real/complex analysis across 23 topic subdirectories: Gamma, Barnes G, Beta, Euler integrals, Stirling/Binet, polynomials & FTA, quadrature, exponential/log/trig, regular names, and quantum bounds. |
| [`AnalyticNumberTheory/`](Lean/IPRADerivations/AnalyticNumberTheory/README.md) | Arithmetic functions, prime counting & Bertrand, effective Prime Number Theorem, sieves, Robin/Riemann criteria, zeta contracts, and the **WIP Dirichlet GRH proof** in [`AnalyticNumberTheory/GRH/`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/README.md) (about 11,000 files). |
| [`Combinatorics/`](Lean/IPRADerivations/Combinatorics/README.md) | Binomial, Catalan, Fibonacci, Lucas, and Bell identities; Legendre/Lucas/Kummer/Touchard congruences; finite Ramsey bounds; and finite graph theory. |
| [`DiophantineNumberTheory/`](Lean/IPRADerivations/DiophantineNumberTheory/README.md) | Quadratic reciprocity, Fermat two-squares, Lagrange four-squares, FLT for small exponents, Pell equations, Diophantine approximation, Wilson's theorem, and Minkowski certificates. |
| [`Geometry/`](Lean/IPRADerivations/Geometry/README.md) | Desargues, Pascal, Heron, Brahmagupta, Euler–Rodrigues, spherical trigonometry, Platonic solids, isoperimetric/cuboid/oloid extrema, and tilings. |
| [`Probability/`](Lean/IPRADerivations/Probability/README.md) | Finite probability spaces, independence, LOTUS, moments, concentration, CLT/normal bounds, medians, optional stopping, and Kolmogorov iid gluing. |
| [`Topology/`](Lean/IPRADerivations/Topology/README.md) | Simplicial carriers, approximate Brouwer/Sperner, Jordan curve, invariance of dimension, hairy ball, knots, and finite sheaf/homology modules. |
| [`Checks/`](Lean/IPRADerivations/Checks/README.md) | Library-wide axiom audit (`Axioms.lean`), its command (`AxiomCommand.lean`), the stand-alone audit of the existence layer (`ExistenceMeans.lean`), and 25 tactic test suites (excluded from `IPRADerivations.lean`, except the command). |

## Proof methods and working patterns

Most packet theorems reduce to bounded sums, signed pairs `(p, q)` representing `p − q`, and polynomial or order certificates reflected back into `Prf PRAAx` via the provable-equality quotient `Q Γ` and its ring of differences `Groth (Q Γ)`. For the full summary of the ring tool, bounded-sum lemmas, and recurring proof patterns, see [`PATTERNS.md`](PATTERNS.md) and [`../docs/reports/ipra_proofs_structure/`](../docs/reports/ipra_proofs_structure/README.md).

## Relation to other iPRA work in the repository

`Computability/DiophantineConsistency` and `Computability/BusyBeaver/Research/PA` (in the ProveIt workspace) develop iPRA in Foundation's first-order framework (`LO.FirstOrder`, with `𝗜𝗻𝘁¹` and `DiophantineConsistency.PRALanguage`). The [Foundation–ConciseIPRA bridge](../Bridge/README.md) transports closed and open derivations between that standard iPRA theory and `Prf PRAAx []`. The packets of [`../docs/proofs/`](../docs/proofs/README.md) target `Prf PRAAx` and `pra_iff_native`, so this library builds its arithmetic layer there.
