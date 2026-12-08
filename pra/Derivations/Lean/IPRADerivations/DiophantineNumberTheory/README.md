# `DiophantineNumberTheory`

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **211 Lean modules** deriving elementary, algebraic, and Diophantine number theory theorems in `Prf PRAAx` from the packets in [`pra/docs/proofs/diophantine-number-theory/`](../../../../docs/proofs/diophantine-number-theory/README.md).

## Main themes

- **Sums of squares and quadratic congruences:** quadratic reciprocity (`QuadraticReciprocity`, `QuadraticReciprocityGoal`), Fermat's two-squares theorem (`FermatTwoSquares`), Lagrange's four-squares theorem (`FourSquares`), Wilson's theorem and converse (`WilsonProduct`, `WilsonConverse`), linear Diophantine equations and congruences, base-expansion divisibility rules.
- **Fermat's Last Theorem (small exponents) and Pell equations:** Fermat's quartic descent (`FermatQuartic`) and small-exponent multiples (`FLTMultiples`), Brahmagupta's identity, Pell equation existence and indexing (`PellExistence`, `PellAll`, `PellIndex`).
- **Diophantine approximation & geometry of numbers:** Dirichlet's approximation theorem (`Dirichlet`), continued fractions and Khinchin/Hurwitz bounds (`CfReal`, `KhinchinK2`), Apéry irrationality fragments, and the Minkowski convex-body certificate extractor (`MinkowskiCertificate`).

## Catalog and ledgers

- [`MODULES.md`](MODULES.md) — full 211-module catalog.
- [`MINKOWSKI-CLAIMS.md`](../../../MINKOWSKI-CLAIMS.md) — source-claim audit for the Minkowski packet.
- [`NUMBER-THEORY-CLAIMS.md`](../../../NUMBER-THEORY-CLAIMS.md) — source-claim audit for the 106-environment number theory survey.
