# Lean formalizations under `grh/`

Back to [grh/README.md](../README.md).

Both developments use Lean and Mathlib `v4.36.0`. Each Lake project has its own manifest and build targets.

| Subtree / target | Lake project | Role |
|---|---|---|
| [`grh/`](grh/README.md) | [Standalone](grh/lakefile.toml) | **Complete proof of RH and Dirichlet GRH** in Lean 4 + Mathlib. Start with [`grh/GUIDE.md`](grh/GUIDE.md). |
| [`GRHArticle.lean`](GRHArticle.lean) / `GRHArticle/` | [Repository root](../../lakefile.toml) | Lean formalization of results from [`../Article/`](../Article/README.md). Sparse checkouts may omit `GRHArticle/`. |

## Standalone GRH proof (`grh/`, read-only reference)

[`grh/src/Main.lean`](grh/src/Main.lean) proves Mathlib's `RiemannHypothesis` and four Dirichlet L-function zero-free/critical-line theorems stated in [`grh/src/Statements.lean`](grh/src/Statements.lean), using only `propext`, `Classical.choice`, and `Quot.sound`. See [`grh/README.md`](grh/README.md) for build and axiom-check instructions, [`grh/GUIDE.md`](grh/GUIDE.md) for the reading order, and [`grh/CONTENTS.md`](grh/CONTENTS.md) / [`grh/INDEX.md`](grh/INDEX.md) for the full file and result indexes.

## `GRHArticle` formalization

From the repository root, run `leap build GRHArticle` with Leap or `lake build GRHArticle` with stock Lean. Priorities come from [`../Article/remarkable-results.tex`](../Article/remarkable-results.tex). The detailed module-by-module catalog is in [`GRH-ARTICLE-MODULES.md`](GRH-ARTICLE-MODULES.md):

| Area | Scope |
|---|---|
| [Singular moduli](GRH-ARTICLE-MODULES.md#singular-moduli) | Minimum polynomial support bounds, p-adic disk root counts (Strassmann/Newton), cusp separation, Hecke diagonal certificates, and exact quartic/quadratic class polynomials (`-64`, `-68`, `-55`). |
| [Integer geometric progressions](GRH-ARTICLE-MODULES.md#integer-geometric-progressions) | Rankin sets, counterexamples to McNew's conjecture, rational vs. integral ratio density gaps, natural/upper/logarithmic density computability and attainment, and bounded prime-block widths. |
| [Geometric progressions of ideals in number fields](GRH-ARTICLE-MODULES.md#geometric-progressions-of-ideals-in-number-fields) | Ideal norm densities, smooth optimization gaps, strict upper-vs-natural density separation for all number fields, and computable rational enclosures. |
| [Polynomial geometric progressions](GRH-ARTICLE-MODULES.md#polynomial-geometric-progressions) | Finite-field polynomial progression-free densities, natural-exchange counterexamples, and computability. |
| [Quadratic class-group censuses](GRH-ARTICLE-MODULES.md#quadratic-class-group-censuses) | Sixth-power norm pair certificates and exponent-seven reduced form counts. |
| [RH and Dirichlet GRH input](GRH-ARTICLE-MODULES.md#rh-and-dirichlet-grh-input) | Interface note on the five theorems of [`grh/src/Main.lean`](grh/src/Main.lean) and their relationship to the article. |
