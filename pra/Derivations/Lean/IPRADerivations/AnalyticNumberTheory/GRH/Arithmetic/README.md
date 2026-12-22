# `GRH/Arithmetic`

Back to [`GRH/README.md`](../README.md) and [`AnalyticNumberTheory/README.md`](../../README.md).

This family contains **59 Lean modules**. Finite counting and algebra, polynomial factor budgets, residue words, Gaussian arithmetic, and exact identities supporting the literal GRH target and finite analysis.

See also [finite fields](../../../Algebra/FiniteFields/README.md) for the field construction, primitive elements and roots of specified order.

The [Behrend construction](../../../Combinatorics/README.md#behrend-sets-in-a-digit-box)
proves the size and sparsity estimates for a digit shell.
[Choosing its side](../../../Combinatorics/Behrend/BehrendShellScale.lean) gives a fourth-power
bound for the [selected list](Finite/BehrendSelectedOriginalPlaces.lean).
Its length `U` satisfies `1 ≤ U` and the full count satisfies `C ≤ U W^4`.
The signed window uses the resulting bound `C ≤ U W^6`. The
[place construction](Finite/BehrendOriginalPlaces.lean) here fixes the
modulus and generator for the application to GRH. Its arithmetic uses the
[dyadic](../../ModularArithmetic/DyadicGenerator.lean) and
[triadic](../../ModularArithmetic/TriadicGenerator.lean) order formulas and the
[bound for odd bases](../../ModularArithmetic/OddBasePowerBound.lean). The
[ratio argument](Finite/BehrendOriginalSparsityRatios.lean) applies the
[general signed ratio theorem](../../../Combinatorics/Behrend/BehrendSignedPlaceRatio.lean) to those choices.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Finite/` | 49 | Finite sums/products, and bounded arithmetic helpers. |
| `Gaussian/` | 6 | Gaussian-integer and Gaussian-rational arithmetic specialized for GRH bounds. |
| `Polynomials/` | 2 | Applications of [polynomial arithmetic](../../../Algebra/PolynomialWords/README.md) to factor budgets (`FactorBudget`, `DegreeReduction`) establishing the algebraic degree bound. |
| `Residue/` | 2 | Applications to the large-range estimate and the retained divisor logarithm. See [monic reduction and projection](../../../Algebra/PolynomialWords/README.md) for quotient arithmetic. |

## Catalog and status

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`GRH-CLAIMS.md`](../../../../../GRH-CLAIMS.md) — live obligation and module status ledger.
- [`grh_ipra_proof`](../../../../../../docs/reports/grh_ipra_proof/README.md) — architectural narrative of existing GRH chains.
