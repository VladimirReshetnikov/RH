# `Algebra`

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **1,022 Lean modules** deriving algebraic theorems in `Prf PRAAx`. Source packets for many of these results are in [`pra/docs/proofs/algebra/`](../../../../docs/proofs/algebra/README.md).

## Main themes

- **Finite algebras** with a multiplication table. [Basis coordinates](FiniteAlgebra/BasisEmbedding.lean) interpret products, [finite products](FiniteAlgebra/Products.lean), [weighted sums](FiniteAlgebra/WeightedSums.lean), and [row actions](FiniteAlgebra/RowAction.lean) in a commutative semiring. [Residue products](FiniteAlgebra/ResidueProducts.lean) derive modular multiplication laws for tables of variable width. These include [vector multiplication](FiniteAlgebra/ResidueAlgebra.lean), [zero absorption](FiniteAlgebra/ResidueZeroFold.lean), [addition](FiniteAlgebra/ResidueAdd.lean), [weighted sums](FiniteAlgebra/ResidueSums.lean), [folding](FiniteAlgebra/ResidueVectorSumFold.lean), and [coordinate lookup](FiniteAlgebra/ResidueVectorSumReading.lean). [Cleared coordinates](FiniteAlgebra/ClearedCoordinates.lean) and [rational products](FiniteAlgebra/RationalProducts.lean) compare exact rational multiplication with modular arithmetic at fixed prime-power precision. The [cyclic tensor](FiniteAlgebra/CyclicTensor.lean) encodes multiplication modulo Xᵐ − 1 independently of the precision.
- [**Finite series**](FiniteSeries/README.md) with precision given by an iPRA term, including Cauchy products, powers, binomial expansion, orders of vanishing, [substituting jets](FiniteSeries/README.md#evaluating-a-univariate-jet-on-many-inputs), [weighted Taylor identities](FiniteSeries/README.md#checking-weighted-identities-on-all-linear-forms), [Euler derivatives](FiniteSeries/README.md#controlling-a-norm-by-its-euler-derivative), [coprime powers and cyclic norms](FiniteSeries/README.md#recovering-powers-and-computing-cyclic-norms), [additive Frobenius equations](FiniteSeries/FrobeniusSolution.lean), [resolution of linear forms](FiniteSeries/GramResolution.lean) and [Fourier frames](FiniteSeries/FourierFrame.lean).
- [**Divided powers**](DividedPowers/README.md) for differential recurrences without division by the order of a coefficient, including [Euler addition](DividedPowers/CurveAdditionDerivation.lean) and [integer multiplication](DividedPowers/IntegerAction.lean) for the translated cubic.
- **Matrix algebra:** Cayley–Hamilton theorem in fixed sizes and as an arbitrary-dimension schema (`CayleyHamilton`, `CayleyHamiltonGeneral`), adjugate inverses and polynomials (`AdjugateInverse`, `AdjugatePolynomial`), principal minors, and determinant laws (`DeterminantLaws`).
- **Polynomials, radicals, and impossibility:** irrationality of $\sqrt[3]{2}$ (`CubeRootTwo`) and straightedge-and-compass impossibilities, Lagrange inversion (`LagrangeInversion`), Bring radicals and quintic reductions, Abel–Ruffini obstruction certificates, Puiseux/observation-algebra identities, and stable spectral observables.

## Catalog

- [`MODULES.md`](MODULES.md) — 91-module catalog linking each Lean file to its source packet and proved theorems.
