# `GRH/HeckeColength`

Back to [`GRH/README.md`](../README.md) and [`AnalyticNumberTheory/README.md`](../../README.md).

This family contains **253 Lean modules**. Local residue algebras, original source coordinates, carrying matrices, bounded Smith elimination, determinant and exponent invariants, and realized factorizations.

See also [packed finite algebras](../../../Algebra/FiniteAlgebra/README.md#packed-determinants-and-symmetric-powers) for selected minors, the tensor unit search, pivot products and symmetric powers.

The [cofactor inverse](../../ModularArithmetic/CofactorInverse.lean),
[scalar quotient](../../ModularArithmetic/ScalarQuotient.lean), and
[interpretation in the standard model](../../ModularArithmetic/ScalarQuotientReading.lean)
work at any prime-power precision.

For the [selected determinant](LocalArithmetic/HeckeColengthMonicWordLift.lean),
use the [monic coefficient lift](../../../Algebra/PolynomialWords/MonicWordLift.lean)
at the tensor precision. The [tower root construction](../../../Algebra/FiniteSeries/TowerMonicRoot.lean)
uses the same repacked relation.

The [table evaluated at a root](../../../Algebra/FiniteAlgebra/Monic/PrescribedMonicReading.lean)
is used in the Smith calculations. The
[reduction of tensor digits](../../../Algebra/FiniteAlgebra/Monic/MonicTensorPrime.lean)
is used in [prime tensor contraction](LocalArithmetic/HeckeColengthPrimeTensorContraction.lean).

[Read the raw packet](Residue/HeckeColengthRawPivotUnitReading.lean)
and [identify its searched unit](Residue/HeckeColengthResidueProductUnits.lean)
with the constant basis vector using the
[general unit certificate](../../../Algebra/FiniteAlgebra/Monic/PacketUnit.lean).

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Carry/` | 49 | Carrying matrices and local carry-propagation bounds. |
| `LocalArithmetic/` | 18 | Local p-adic / modular arithmetic for Hecke-colength computations. |
| `Residue/` | 47 | Local residue-algebra structures and coordinate reductions. |
| `Smith/` | 89 | Bounded Smith normal form: elimination (`Elimination/`), inverses (`Inverse/`), and projections (`Projection/`). |
| `Source/` | 50 | Original source-coordinate packing and local realizations. |

## Catalog and status

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`GRH-CLAIMS.md`](../../../../../GRH-CLAIMS.md) — live obligation and module status ledger.
- [`grh_ipra_proof`](../../../../../../docs/reports/grh_ipra_proof/README.md) — architectural narrative of existing GRH chains.
