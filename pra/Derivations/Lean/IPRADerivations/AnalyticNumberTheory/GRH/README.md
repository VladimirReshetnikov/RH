# Dirichlet GRH in iPRA (Work in Progress)

Back to [`AnalyticNumberTheory/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains the **work-in-progress formalization of Dirichlet's Generalized Riemann Hypothesis inside intuitionistic primitive recursive arithmetic (iPRA)** (**2,895 Lean modules**, namespace `LeanProofs.IPRA.AnalyticNumberTheory.GRH`).

The target is an unconditional, closed object-theory derivation:

```lean
Prf PRAAx [] RiemannIPRA.GRH
```

for the literal arithmetic sentence `RiemannIPRA.GRH` defined in [`../Riemann/Hypotheses.lean`](../Riemann/Hypotheses.lean) (expressing a quantitative dyadic prime-product bound for all moduli and cutoffs). The standalone classical/Mathlib proof in [`grh/Lean/grh/`](../../../../../../grh/Lean/grh/README.md) serves as a **read-only mathematical reference** and is not imported here.

## Essential documentation

| Document | Role |
|---|---|
| [`grh_ipra_proof_guide`](../../../../../docs/reports/grh_ipra_proof_guide/README.md) | Explains what already exists in this subtree, how the main theorem chains compose, and the 271+ `Completion` modules. |
| [`grh_ipra_proof_plan`](../../../../../docs/reports/grh_ipra_proof_plan/README.md) | Outlines remaining work across 37 work packages, obstructions, and the Dec 8, 2026 frontier status. |
| [`GRH-CLAIMS.md`](../../../../GRH-CLAIMS.md) | Live obligation-by-obligation and module-by-module status ledger, kept current with the code. |
| [`grh/Lean/grh/GUIDE.md`](../../../../../../grh/Lean/grh/GUIDE.md) | Reading guide to the complete classical Lean 4 + Mathlib GRH proof (read-only reference). |

## Current architecture and frontier

No closed, hypothesis-free declaration of type `Prf PRAAx [] RiemannIPRA.GRH` exists yet. The development is organized around two major conditional assemblies plus a standard-model equivalence (all details in `grh_ipra_proof_guide` and `grh_ipra_proof_plan`):

1. **Report branch (report receiver → literal GRH):** `CompletionFrontier.grh_of_floors_and_guards` (factoring through `RetainedCharacterPerronGRHEndpoint.grh_of_reports_with_computed_principal`) derives `Prf PRAAx [] RiemannIPRA.GRH` from **four named inputs**: `SourceNodeFloor` and `RetainedRootGuard` at cutoffs $N$ and $2N$. Everything between those four polynomial/root-clearance inputs and the literal GRH sentence is checked.
2. **Determinant / cofinal branch (main inequality → prime-remainder estimate):** `TerminalScalarReduction.near_bound_of_scalar` reduces the cofinal prime-remainder estimate (`near_bound_with_computed_places`) to **one scalar inequality** `T ≤ W + 10 U`, while the prime supply (`PrimeWindowTowerFinalSupply.tower_supply`) and uniform source basis (`SourceCoefficientReductionUniqueSource.source_search_result_closed`) are proved unconditionally.
3. **Semantic equivalence (standard model):** `SemanticForward.literal_grh_iff_dirichlet_grh` proves in ordinary Lean mathematics that `RiemannIPRA.GRH` holds in $\mathbb{N}$ if and only if Mathlib's Dirichlet L-functions have no zeros with $\operatorname{Re}(s) > 1/2$ (this is a semantic theorem, not an object derivation of GRH).
4. **Open mathematical core:** proving the four report inputs, proving the scalar determinant inequality (via lifted-column caps, second-moment spread selection, and long-completion/covolume bounds), and closing the zero-exclusion bridge connecting the cofinal estimate to the report polynomials (good quadratic twist, continuation germ/overlap inputs, and root-clearance routing).

## The 13 subdirectories (families)

| Family | Lean files | Mathematical responsibility |
|---|---:|---|
| [`Arithmetic/`](Arithmetic/README.md) | 138 | Finite counting/algebra, polynomial factor budgets, residue words, Gaussian arithmetic, and exact identities supporting the target and finite analysis. |
| [`Certificates/`](Certificates/README.md) | 29 | Arithmetic target receivers, accepted-report and zero-free-box interfaces, and explicit standard-model margin theorems. |
| [`ChangedLevel/`](ChangedLevel/README.md) | 61 | Generated character transport between dividing moduli, literal Euler corrections, common meshes/resolutions, and report-margin transfer. |
| [`Characters/`](Characters/README.md) | 128 | Finite character tables, exact exponent codes, generated retained ordinals, Machin phase arithmetic, sampled roots, and quantitative separation. |
| [`Completion/`](Completion/README.md) | 280 | Modules built against the completion plan: semantic equivalence, unconditional prime supply, uniform source basis, report/terminal frontier reductions, spread selection, and finite continuation. |
| [`Contours/`](Contours/README.md) | 379 | Finite rational grids, side and rectangle decompositions, logarithmic-derivative integrals, pole/winding contributions, report schedules, and error bounds. |
| [`Disk/`](Disk/README.md) | 134 | Finite root-count and margin arithmetic, Poisson and Mercator components, counted-disk certificates, and principal-character real-region reports. |
| [`Euler/`](Euler/README.md) | 137 | Finite prime-power tables, reciprocal and Euler-factor estimates, sample comparisons, and scheduled right-line bounds. |
| [`Evaluators/`](Evaluators/README.md) | 452 | Primitive-recursive principal, nonprincipal, quadratic, and quartic evaluators, Taylor tables/tails, Horner samples, clocks, and analytic reading comparisons. |
| [`HeckeColength/`](HeckeColength/README.md) | 311 | Local residue algebras, source coordinates, carrying matrices, bounded Smith elimination, determinant/exponent invariants, and realized factorizations. |
| [`Perron/`](Perron/README.md) | 73 | Finite scalar kernels, paired closures, averaged sums, literal common meshes, residue contributions, and prescribed schedules. |
| [`Primes/`](Primes/README.md) | 514 | Prime-product and progression reductions, harmonic comparators, report-to-GRH assembly (`RetainedCharacterPerronGRHEndpoint`), paired windows, cofinal scales, and remainder estimates. |
| [`Terminal/`](Terminal/README.md) | 259 | Finite source families, rows and fillings, local-to-global carrying constructions, rank/height/covolume comparisons, and exact terminal arithmetic. |
