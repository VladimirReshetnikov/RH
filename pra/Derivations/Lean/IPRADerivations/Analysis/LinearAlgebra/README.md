# `Analysis/LinearAlgebra`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **160 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Analytic linear algebra over rationals and Gaussian rationals: cofactors, scalar determinants, and matrix finite sums/estimates.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Cofactors/` | 13 | Minor determinants, clearing, bounds, and cofactor annihilator vectors. |
| `Determinants/` | 81 | Laplace/last-row expansions, special matrices, and determinant sign transport. |
| `Matrices/` | 22 | Gaussian rational matrix finite sums, dot products, matrix norms and [entrywise prime-power divisibility](Matrices/GaussianPrimeDivisibility.lean). |

## Determinant valuations

[Integral transforms](Determinants/RationalDeterminantPrimeFloor.lean)
give a lower bound for the valuation of the middle determinant when
the product of three rational matrices is integral at a prime.
[Gram products](Determinants/RationalDeterminantGramFloor.lean)
and [Gram matrices](Determinants/RationalDeterminantGramMatrix.lean)
transfer the bound to the determinant of a bilinear form in a new basis.

For the entrywise test, [prime integrality](Determinants/RationalPrimeIntegralSum.lean)
of a scaled sum follows from a [signed valuation bound](Determinants/RationalPrimeSumFloor.lean)
on each nonzero term. [Transport through rational equality](Determinants/RationalPrimeIntegralTransfer.lean)
requires a reduced destination. [Matrix product entries](Matrices/RationalMatrixProductGuard.lean)
satisfy this condition automatically.

For Taylor coefficients, [change the clearing factor](Determinants/RationalFactorialIntegral.lean)
using its valuation. An odd prime allows [one extra factor per two degrees](Determinants/RationalQuadraticFactorial.lean).
The bound covers [signed fractions](Determinants/RationalQuadraticFactorialTerms.lean),
[products](Determinants/RationalQuadraticFactorialProduct.lean) and
[Cauchy sums](Determinants/RationalQuadraticFactorialSeries.lean).

## An upper bound for a Gram determinant

The valuation bounds above are lower bounds at each prime. The matching
upper bound for the absolute value is
[Hadamard's inequality](Gram/RationalGramHadamard.lean) for
`determinant (gramMatrix H Y m) m`. Let `w` assign a natural weight to each
row and let `det H` be the product of these weights. Then the determinant
of `Yᵀ H Y` equals the determinant of the weighted Gram table of the
embedded matrix. For `m ≥ 1` it is nonnegative. If the weighted squared norms of the
first `r` columns of `Y` are at most `L` and the others are at most `M`,
the determinant is at most `L^r · M^(m-r)`. The proof compares
determinants and uses no sum over matrix cells: the weighted adjoint is
the transpose with its columns scaled, so the product rule, the scaling
rule and the transpose rule give `(∏ w) · det(Y)²` on both sides. The
bound itself is the [mixed Hadamard bound](Gram/RowGramMixedHadamard.lean)
for weighted row tables.

When the two caps are natural fractions `a/b` and `c/e`, the
[same determinant](Gram/RationalGramBound.lean) satisfies
`bounded (embed Q) (a^r · c^(m-r)) (b^r · e^(m-r))`. This is the form in
which a product of scalar caps is priced by a sum of logarithms.

The metric need not be diagonal. [A frame](Gram/RationalGramFrame.lean)
is a table `A` of `b` rows with natural row weights whose weighted Gram
determinant is `det H`. This is a presentation of the form as a weighted
sum of squares of linear forms. Then `det(Yᵀ H Y)` is the weighted Gram
determinant of the columns of `Y` read in the frame, and the two bounds
hold with caps on the weighted squared norms of those framed columns.
When `H` is the Gram matrix of the frame, these norms are the diagonal
entries of `Yᵀ H Y`. The proof uses the
[column change](Gram/RowGramChange.lean) of a weighted Gram table.

[Two metrics](Gram/RationalGramDiagonal.lean) are constructed. The
diagonal matrix `D` of the weights has their product as determinant and
is nonsingular for positive weights. For a square rational `L`, the
metric `Lᵀ D L` has the embedded `L` as a frame. Every positive definite
rational form has this shape, and the bound for `det(Yᵀ Lᵀ D L Y)` needs
caps on the weighted squared norms of the columns of `L Y` only.

A metric given by its own table, for example a trace form, takes part
through a [factorization certificate](Gram/RationalGramCertificate.lean):
a matrix `L` and weights such that each cell of `H` equals the
corresponding cell of `Lᵀ D L`. Tables with equal rational cells have the
same determinant, so `H` has the frame `L`, and the bounds hold for
`det(Yᵀ H Y)` with the code of `H` and every other matrix unchanged.

The bound can be used [without a logarithm](Gram/RationalGramCeiling.lean).
Write `U/V` for the product of the two caps with their column counts. If
`U · bot ≤ top · V` for natural terms `bot` and `top`, then the determinant
`Q` satisfies `|num Q| · bot ≤ top · den Q`, and `Q` is not zero when the
weights are positive and `L` and `Y` are nonsingular. This holds for the
metric `Lᵀ D L` and for a metric with a factorization certificate. It rests
on a statement about one rational: a code whose embedding is bounded by
`U/V` has `V · |num q| ≤ U · den q`
([`RationalEmbeddedBound`](../RationalArithmetic/Embeddings/RationalEmbeddedBound.lean)).

For a symmetric metric with positive pivots, the
 [diagonal test](Gram/RationalGramDiagonalCeiling.lean) uses the exact
 product of the diagonal entries of `Yᵀ H Y`. This avoids choosing
 column caps. The [order lemma](../RationalArithmetic/Embeddings/RationalOrderCeiling.lean)
 passes a cleared inequality from any rational upper bound to a
 nonnegative rational below it. Only the stored denominators need to be positive.

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
