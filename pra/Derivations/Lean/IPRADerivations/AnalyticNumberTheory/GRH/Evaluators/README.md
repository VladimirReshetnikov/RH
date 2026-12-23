# `GRH/Evaluators`

Back to [`GRH/README.md`](../README.md) and [`AnalyticNumberTheory/README.md`](../../README.md).

This family contains **419 Lean modules**. Primitive-recursive principal, nonprincipal, quadratic, and quartic observations, Taylor coefficients and tails, Horner samples, logarithmic/phase clocks, and analytic reading comparisons.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `CharacterSamples/` | 67 | Generated character sample tables and evaluation checks. |
| `Nonprincipal/` | 50 | Nonprincipal Dirichlet L-function bounds (`Bounds/`), outer estimates (`Outer/`), and Taylor tables (`Taylor/`). |
| `Principal/` | 180 | Principal-character bounds (`Bounds/`), right-line comparisons (`RightLine/`), samples (`Samples/`), and Taylor tables (`Taylor/`). |
| `Quadratic/` | 14 | Real/quadratic character evaluators and bounds. See also the [Jacobi transform](../../DirichletCharacters/Jacobi/JacobiSquarefreeEnergy.lean) and [quadratic orthogonality](../../ModularArithmetic/QuadraticOrthogonality.lean). |
| `Quartic/` | 60 | Quartic character evaluators and Taylor tables (`Taylor/`). See also the [quartic character](../../ModularArithmetic/QuarticCharacter.lean) and [quartic orthogonality](../../ModularArithmetic/QuarticOrthogonality.lean). |
| `Shared/` | 48 | Shared Horner evaluation, clock/schedule utilities, and analytic reading lemmas. |

For quadratic twists at primes `d ≡ 7 mod 8`, see the
[value at two](../../DirichletCharacters/Jacobi/TwistPrimeResidues.lean)
and [reciprocity at odd primes](../../DirichletCharacters/Jacobi/TwistPrimeReciprocity.lean).

## Finite reciprocal sums

The [weighted table](../../../Algebra/GroupAlgebra/EvaluatorTable.lean)
works with arbitrary weights. For the
[dyadic table at one](../../DirichletCharacters/Real/RealCharEvaluatorOne.lean),
the signed rounding error through cutoff `N` is at most `N/2^K` at precision `K`.

The [real character bound](../../DirichletCharacters/Real/QuadraticSmoothingReciprocal.lean)
gives a margin of `3/(8L)` through every cutoff `Y ≥ 4L²` if each sign occurs
fewer than `L` times in a period. In particular, `L = q` works for `q ≥ 2`. The
[square contributions](../../DirichletCharacters/Real/QuadraticSmoothingMass.lean)
bound the smoothed divisor sum from below. The
[Abel estimate](../../DirichletCharacters/Real/QuadraticSmoothingAbel.lean)
controls the error using the common positive and negative count in one
period. The [quadratic twist](../../DirichletCharacters/Real/TwistedReciprocalMargin.lean)
supplies the character laws and cancellation needed for this estimate.

## Catalog and status

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`GRH-CLAIMS.md`](../../../../../GRH-CLAIMS.md) — live obligation and module status ledger.
- [`grh_ipra_proof`](../../../../../../docs/reports/grh_ipra_proof/README.md) — architectural narrative of existing GRH chains.
