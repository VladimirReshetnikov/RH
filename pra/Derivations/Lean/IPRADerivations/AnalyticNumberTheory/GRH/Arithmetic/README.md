# `GRH/Arithmetic`

Back to [`GRH/README.md`](../README.md) and [`AnalyticNumberTheory/README.md`](../../README.md).

This family contains **180 Lean modules**. Finite counting and algebra, polynomial factor budgets, residue words, Gaussian arithmetic, and exact identities supporting the literal GRH target and finite analysis.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Finite/` | 60 | Finite sums/products, and bounded arithmetic helpers. |
| `FiniteField/` | 98 | Finite-field word arithmetic, [roots of given order](FiniteField/OrderRoot.lean), [separation](FiniteField/Separation.lean) and [extension degree](FiniteField/PaddedDegree.lean). |
| `Gaussian/` | 8 | Gaussian-integer and Gaussian-rational arithmetic specialized for GRH bounds. |
| `Polynomials/` | 7 | Applications of [polynomial arithmetic](../../../Algebra/PolynomialWords/README.md) to factor budgets (`FactorBudget`, `DegreeReduction`) establishing the algebraic degree bound. |
| `Residue/` | 7 | Base-p residue word representations (`ResidueWord`) and modular polynomial arithmetic, including [binomial reduction](Residue/BinomialReduction.lean), [the defining remainder](Residue/MonicRemainder.lean) and [projection modulo a parameter](Residue/MonicProjection.lean). |

## Catalog and status

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`GRH-CLAIMS.md`](../../../../../GRH-CLAIMS.md) — live obligation and module status ledger.
- [`grh_ipra_proof`](../../../../../../docs/reports/grh_ipra_proof/README.md) — architectural narrative of existing GRH chains.
