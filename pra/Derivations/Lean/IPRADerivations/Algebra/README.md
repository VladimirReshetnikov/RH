# `Algebra`

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **113 Lean modules** deriving algebraic theorems in `Prf PRAAx` from the packets in [`pra/docs/proofs/algebra/`](../../../../docs/proofs/algebra/README.md).

## Main themes

- **Matrix algebra:** Cayley–Hamilton theorem in fixed sizes and as an arbitrary-dimension schema (`CayleyHamilton`, `CayleyHamiltonGeneral`), adjugate inverses and polynomials (`AdjugateInverse`, `AdjugatePolynomial`), principal minors, and determinant laws (`DeterminantLaws`).
- **Polynomials, radicals, and impossibility:** irrationality of $\sqrt[3]{2}$ (`CubeRootTwo`) and straightedge-and-compass impossibilities, Lagrange inversion (`LagrangeInversion`), Bring radicals and quintic reductions, Abel–Ruffini obstruction certificates, Puiseux/observation-algebra identities, and stable spectral observables.

## Catalog

- [`MODULES.md`](MODULES.md) — full 91-module catalog linking each Lean file to its source packet and proved theorems.
