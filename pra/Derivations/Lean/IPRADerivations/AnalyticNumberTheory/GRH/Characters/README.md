# `GRH/Characters`

Back to [`GRH/README.md`](../README.md) and [`AnalyticNumberTheory/README.md`](../../README.md).

This family contains **75 Lean modules**. Finite character tables, exact exponent codes, retained ordinals, and precision bounds for sampled character values.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Arithmetic/` | 18 | Character group arithmetic, orthogonality, and exact exponent codes. See also the [group algebra](../../../Algebra/GroupAlgebra/README.md). |
| `Phases/` | 5 | Apply [full-turn periodicity](Phases/RetainedCharacterFullTurn.lean) and [dyadic radius bounds](Phases/RetainedCharacterDyadicRadius.lean) to retained character values. |
| `Tables/` | 52 | Generated character tables, retained-character ordinals, and cardinality (`RetainedCharacterCardinality`). |

The [shared trigonometry library](../../../Analysis/Trigonometry/README.md) proves the Machin formula estimates, cyclic root identities, and separation bounds used here.

## Catalog and status

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`GRH-CLAIMS.md`](../../../../../GRH-CLAIMS.md) — live obligation and module status ledger.
- [`grh_ipra_proof`](../../../../../../docs/reports/grh_ipra_proof/README.md) — architectural narrative of existing GRH chains.
