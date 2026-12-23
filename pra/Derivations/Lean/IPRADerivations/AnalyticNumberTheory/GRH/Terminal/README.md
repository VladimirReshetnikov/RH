# `GRH/Terminal`

Back to [`GRH/README.md`](../README.md) and [`AnalyticNumberTheory/README.md`](../../README.md).

This family contains **209 Lean modules**. Original finite source families, rows and fillings, local-to-global carrying constructions, rank/height/covolume comparisons, and exact terminal arithmetic.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Bordering/` | 20 | Matrix bordering and augmented determinant/rank bounds. |
| `Comparison/` | 15 | Signed covolume/height/rank terminal comparisons. |
| `Filling/` | 34 | Increasing-filling combinatorics and row constructions. |
| `FiniteAlgebra/` | 7 | Finite-algebraic identities for terminal source spaces. |
| `Rows/` | 0 | Source row tables and Gram-matrix estimates (`Gram/`). |
| `Source/` | 133 | Original finite source families (`Families/`), geometry (`Geometry/`), and products (`Products/`). [Counting selected places](../../../Foundations/SequenceMembership.lean) uses the occurrence sum for a distinct sequence. |

For the [cofinal source](Source/Products/TerminalGainCofinalSource.lean),
[the logarithm numerator](Source/Products/TerminalGainCofinalLogLevel.lean)
is at least sixteen times its denominator when the mesh and conductor
are positive and the far cutoff is at least two. This gives the squared
logarithm bound used for the common prime threshold.

## Catalog and status

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`GRH-CLAIMS.md`](../../../../../GRH-CLAIMS.md) — live obligation and module status ledger.
- [`grh_ipra_proof`](../../../../../../docs/reports/grh_ipra_proof/README.md) — architectural narrative of existing GRH chains.
