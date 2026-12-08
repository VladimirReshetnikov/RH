# Lean formalizations under `grh/`

Back to [grh/README.md](../README.md).

This directory contains two distinct Lean 4 developments with separate toolchains:

| Subtree / target | Toolchain | Role |
|---|---|---|
| [`grh/`](grh/README.md) | Lean `v4.35.0` (own Lake project) | **Complete, standalone proof of RH and Dirichlet GRH** in Lean 4 + Mathlib, provided as a **read-only reference**. Start with [`grh/GUIDE.md`](grh/GUIDE.md). |
| [`GRHArticle.lean`](GRHArticle.lean) / `GRHArticle/` | Lean `v4.32.0` (root workspace) | Lean formalization of results from [`../Article/`](../Article/README.md) (`lake build GRHArticle` from the repository root). Note: `GRHArticle/` may be omitted in sparse checkouts. |

## Standalone GRH proof (`grh/`, read-only reference)

[`grh/src/Main.lean`](grh/src/Main.lean) proves Mathlib's `RiemannHypothesis` and four Dirichlet L-function zero-free/critical-line theorems stated in [`grh/src/Statements.lean`](grh/src/Statements.lean), using only `propext`, `Classical.choice`, and `Quot.sound`. See [`grh/README.md`](grh/README.md) for build and axiom-check instructions, [`grh/GUIDE.md`](grh/GUIDE.md) for the reading order, and [`grh/CONTENTS.md`](grh/CONTENTS.md) / [`grh/INDEX.md`](grh/INDEX.md) for the full file and result indexes.

## `GRHArticle` formalization

Build from the repository root with `lake build GRHArticle`. Priorities come from [`../Article/remarkable-results.tex`](../Article/remarkable-results.tex). The detailed module-by-module catalog is in [`GRH-ARTICLE-MODULES.md`](GRH-ARTICLE-MODULES.md):

| Area | Scope |
|---|---|
| [Singular moduli](GRH-ARTICLE-MODULES.md#singular-moduli) | Minimum polynomial support bounds, p-adic disk root counts (Strassmann/Newton), cusp separation, Hecke diagonal certificates, and exact quartic/quadratic class polynomials (`-64`, `-68`, `-55`). |
| [Integer geometric progressions](GRH-ARTICLE-MODULES.md#integer-geometric-progressions) | Rankin sets, counterexamples to McNew's conjecture, rational vs. integral ratio density gaps, natural/upper/logarithmic density computability and attainment, and bounded prime-block widths. |
| [Geometric progressions of ideals in number fields](GRH-ARTICLE-MODULES.md#geometric-progressions-of-ideals-in-number-fields) | Ideal norm densities, smooth optimization gaps, strict upper-vs-natural density separation for all number fields, and computable rational enclosures. |
| [Polynomial geometric progressions](GRH-ARTICLE-MODULES.md#polynomial-geometric-progressions) | Finite-field polynomial progression-free densities, natural-exchange counterexamples, and computability. |
| [Quadratic class-group censuses](GRH-ARTICLE-MODULES.md#quadratic-class-group-censuses) | Sixth-power norm pair certificates and exponent-seven reduced form counts. |
| [RH and Dirichlet GRH input](GRH-ARTICLE-MODULES.md#rh-and-dirichlet-grh-input) | Interface note on the five theorems of [`grh/src/Main.lean`](grh/src/Main.lean) and the separate `v4.35.0` vs. `v4.32.0` toolchains. |
