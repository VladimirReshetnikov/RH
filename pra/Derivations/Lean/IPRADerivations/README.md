# `IPRADerivations` library

Back to [`Lean/README.md`](../README.md) and [`pra/Derivations/README.md`](../../README.md).

This directory contains **8,078 Lean modules** (namespace `LeanProofs.IPRA`) constructing derivations inside `ConciseIPRA`'s embedded iPRA calculus `Prf PRAAx`, together with supporting metatheorems and axiom checks.

## Architecture and reading distinctions

The library is built bottom-up:
1. **`Core/`** — primitive arithmetic, provable-equality quotients (`Q Γ`), integer difference rings (`Groth (Q Γ)`), bounded sums/products/search, descent, and proof-producing tactics.
2. **`Foundations/`** — bounded Boolean reflection, strong induction, negative translation, CRT, finite-demand/FIBER/contract frameworks, and representation obstructions.
3. **Subject libraries** — `Algebra/`, `Combinatorics/`, `DiophantineNumberTheory/`, `Geometry/`, `Probability/`, `Topology/`, represented `Analysis/`, and `AnalyticNumberTheory/`.
4. **WIP Dirichlet GRH in iPRA** — [`AnalyticNumberTheory/GRH/`](AnalyticNumberTheory/GRH/README.md) (2,895 modules), tracked live in [`GRH-CLAIMS.md`](../../GRH-CLAIMS.md).
5. **`Checks/`** — library-wide axiom audit (`Axioms.lean`) and tactic test suites.

When reading any theorem, inspect its Lean type to distinguish four roles (explained in [`ipra_proofs_structure`](../../../docs/reports/ipra_proofs_structure/README.md) and [`ipra_source_guide`](../../../docs/reports/ipra_source_guide/README.md)):
- **Closed object derivation:** `([] : List (Fm PTm 0)) ⊢[PRAAx] φ`.
- **Conditional constructor:** returns `Prf PRAAx Γ A` given explicit hypothesis derivations.
- **External family (schema):** parameterized by a Lean `Nat` or symbol, generating one iPRA derivation per parameter value.
- **Semantic / obstruction theorem:** an ordinary Lean proposition about the standard model or representation limits.

## Areas

| Directory | Lean files | Scope |
|---|---:|---|
| [`Core/`](Core/README.md) | 65 | Basic arithmetic, `Q Γ` / `Groth`, order, pairing, search, gcd/Bézout, descent, bounded sums/products, and certificate/binder/induction tactics. |
| [`Foundations/`](Foundations/README.md) | 341 | Bounded Boolean reflection, strong induction, negative translation, CRT, finite-demand/FIBER/contract frameworks, and 4 subdirectories. |
| [`Algebra/`](Algebra/README.md) | 91 | Cayley–Hamilton (fixed & arbitrary size), determinants/adjugates, Lagrange inversion, irrationality/impossibility, Bring radicals, stable spectral observables. |
| [`Analysis/`](Analysis/README.md) | 3,651 | Represented analysis across 22 topic subdirectories: Gamma, Barnes G, Beta, Euler, Stirling/Binet, polynomials & FTA, quadrature, exp/log/trig, regular names, quantum. |
| [`AnalyticNumberTheory/`](AnalyticNumberTheory/README.md) | 3,261 | Arithmetic functions, PNT, primes & Bertrand, sieves, Robin/Riemann criteria, zeta contracts, and **WIP Dirichlet GRH** in [`AnalyticNumberTheory/GRH/`](AnalyticNumberTheory/GRH/README.md) (2,895 files). |
| [`Combinatorics/`](Combinatorics/README.md) | 113 | Binomial, Catalan, Fibonacci/Lucas, Bell identities; Legendre/Lucas/Kummer/Touchard congruences; finite Ramsey (`R(3,3)=6`, `R(3,3,3)=17`); finite graphs. |
| [`DiophantineNumberTheory/`](DiophantineNumberTheory/README.md) | 211 | Quadratic reciprocity, two/four squares, FLT (small exponents), Pell, Diophantine approximation, Wilson, and Minkowski certificates. |
| [`Geometry/`](Geometry/README.md) | 155 | Desargues, Pascal, Heron, Brahmagupta, Euler–Rodrigues, spherical trig, Platonic solids, isoperimetric/cuboid/oloid extrema, tilings. |
| [`Probability/`](Probability/README.md) | 97 | Finite probability, independence, LOTUS, moments, concentration, CLT/normal bounds, medians, optional stopping, Kolmogorov iid gluing. |
| [`Topology/`](Topology/README.md) | 79 | Simplicial carriers, approximate Brouwer/Sperner, Jordan curve, dimension invariance, hairy ball, knots, finite sheaves & rational homology. |
| [`Checks/`](Checks/README.md) | 14 | Library-wide axiom audit (`Axioms.lean`) and 13 tactic test suites (excluded from `IPRADerivations.lean`). |

See [`PATTERNS.md`](../../PATTERNS.md) for recurring proof techniques and [`ipra_source_guide`](../../../docs/reports/ipra_source_guide/README.md) for an in-depth library survey.
