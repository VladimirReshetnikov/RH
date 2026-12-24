# `IPRADerivations` library

Back to [`Lean/README.md`](../README.md) and [`pra/Derivations/README.md`](../../README.md).

This directory contains **25,522 Lean modules** on 22 December 2026 (namespace `LeanProofs.IPRA`) constructing derivations inside `ConciseIPRA`'s embedded iPRA calculus `Prf PRAAx`, together with supporting metatheorems and axiom checks.

## Architecture and reading distinctions

The library is built bottom-up:
1. **`Core/`** — primitive arithmetic, provable-equality quotients (`Q Γ`), integer difference rings (`Groth (Q Γ)`), bounded sums/products/search, descent, and proof-producing tactics.
2. **`Foundations/`** — bounded Boolean reflection, strong induction, negative translation, CRT, finite-demand/FIBER/contract frameworks, and representation obstructions.
3. **Subject libraries** — `Algebra/`, `Combinatorics/`, `DiophantineNumberTheory/`, `Geometry/`, `Probability/`, `Topology/`, represented `Analysis/`, and `AnalyticNumberTheory/`.
4. **WIP Dirichlet GRH in iPRA** — [`AnalyticNumberTheory/GRH/`](AnalyticNumberTheory/GRH/README.md) (about 11,000 modules on 14 December 2026), tracked live in [`GRH-CLAIMS.md`](../../GRH-CLAIMS.md).
5. **`Checks/`** — library-wide axiom audit (`Axioms.lean`), a stand-alone audit of the existence layer (`ExistenceMeans.lean`) and tactic test suites.

When reading any theorem, inspect its Lean type to distinguish four roles (explained in [`ipra_proofs_structure`](../../../docs/reports/ipra_proofs_structure/README.md) and [`ipra_source_guide`](../../../docs/reports/ipra_source_guide/README.md)):
- **Closed object derivation:** `([] : List (Fm PTm 0)) ⊢[PRAAx] φ`.
- **Conditional constructor:** returns `Prf PRAAx Γ A` given explicit hypothesis derivations.
- **External family (schema):** parameterized by a Lean `Nat` or symbol, generating one iPRA derivation per parameter value.
- **Semantic / obstruction theorem:** an ordinary Lean proposition about the standard model or representation limits.

## Areas

| Directory | Lean files | Scope |
|---|---:|---|
| [`Core/`](Core/README.md) | 85 | Basic arithmetic, `Q Γ` / `Groth`, order, pairing, search, gcd/Bézout, descent, bounded sums/products, and certificate/binder/induction tactics. |
| [`Foundations/`](Foundations/README.md) | 656 | [Read strict comparison as the sign of a truncated difference](Foundations/ComparisonBits.lean). [Read a pair of naturals as a signed entry](Foundations/SignedSequence.lean). [Lift agreement of summands to equality of bounded sums](Foundations/GeneratedModels/SumEquality.lean). [Combine bounded tests on a common index](Foundations/GeneratedModels/BoundedConnectives.lean). [Compare scaled sums at a model point](Foundations/GeneratedModels/ScaledSums.lean). Bounded Boolean reflection, strong induction, negative translation, CRT, finite-demand/FIBER/contract frameworks, and 8 subdirectories. |
| [`Algebra/`](Algebra/README.md) | 2,352 | [Check word orders one index at a time](Algebra/FiniteSeries/WordOrderModels.lean). [Detect a nonzero coordinate at a model point](Algebra/FiniteAlgebra/ResidueCoordinateModels.lean). [Find a nonzero summand in a weighted residue vector](Algebra/FiniteAlgebra/ResidueContributions.lean). [Finite series](Algebra/FiniteSeries/README.md), [divided powers](Algebra/DividedPowers/README.md), [Vandermonde Frobenius-basis divisibility](Algebra/VandermondeFrobeniusDivisibility.lean), [twisted-Frobenius determinant contradiction](Algebra/TwistedFrobeniusDeterminantContradiction.lean), [first-block packed addresses and split-gap bounds](Algebra/FiniteSeries/FourierFirstBlockAndSplitGap.lean), [Dwork splitting valuation slopes and Stepanov–binomial bounds](Algebra/DividedPowers/DworkSplittingValuation.lean), [digit assembly, triangular reads, and sharing cancellation](Algebra/FiniteAlgebra/DigitAssemblyAndCarryCancellation.lean), [pad-split dual reduction, angular-clock bounds, and Keep-term elimination](Algebra/FiniteAlgebra/PadSplitClockAndKeepElimination.lean), [cell quotient directness, pad displacement bounds, and short-interval primes](Algebra/FiniteAlgebra/CellQuotientAndPadDisplacement.lean), [ordered factorization by angular displacement](Algebra/FiniteAlgebra/AngularDisplacementFactorization.lean), [lattice split, angular fan walls, and high-seed horizontal fraction bounds](Algebra/FiniteAlgebra/LatticeSplitAndFanWalls.lean), [filtered-power gates, retention bin variation, and low-digit integrality](Algebra/FiniteAlgebra/FilteredPowerGatesAndRetention.lean), [filtered-power probe depth, joint cone saturation, and tangent localization](Algebra/FiniteAlgebra/FilteredPowerProbeDepthAndTangentLocalization.lean), [controlled permutation reflection, twist functional, and mirror bound](Algebra/FiniteAlgebra/ControlledPermutationReflectionAndTwist.lean), Cayley–Hamilton (fixed & arbitrary size), determinants/adjugates, Lagrange inversion, irrationality/impossibility, Bring radicals, stable spectral observables. |
| [`Analysis/`](Analysis/README.md) | 8,127 | Represented analysis across 23 topic subdirectories: Gamma, Barnes G, Beta, Euler, Stirling/Binet, polynomials & FTA, quadrature, exp/log/trig, regular names, quantum. |
| [`AnalyticNumberTheory/`](AnalyticNumberTheory/README.md) | 13,134 | [Reduce a small number modulo a larger power](AnalyticNumberTheory/ModularArithmetic/LargePowerRemainder.lean). [Reduce a remainder to a smaller power of the base](AnalyticNumberTheory/ModularArithmetic/PowerRemainder.lean). Arithmetic functions, PNT, primes & Bertrand, sieves, Robin/Riemann criteria, zeta contracts, and **WIP Dirichlet GRH** in [`AnalyticNumberTheory/GRH/`](AnalyticNumberTheory/GRH/README.md) (about 11,000 files). |
| [`Combinatorics/`](Combinatorics/README.md) | 557 | Binomial, Catalan, Fibonacci/Lucas, Bell identities; Legendre/Lucas/Kummer/Touchard congruences; [dyadic binomial Legendre transform and power-sensor activation bounds](Combinatorics/BinomialLegendreActivation.lean); [Hermite bit-sharpening and multihomogeneous window circuits](Combinatorics/HermiteBitSharpeningAndWindowCircuits.lean); finite Ramsey (`R(3,3)=6`, `R(3,3,3)=17`); finite graphs. |
| [`DiophantineNumberTheory/`](DiophantineNumberTheory/README.md) | 250 | [Lift termwise congruence to signed sums at any model point](DiophantineNumberTheory/Divisibility/SignedResidueModels.lean). Quadratic reciprocity, two/four squares, FLT (small exponents), Pell, Diophantine approximation, Wilson, and Minkowski certificates. |
| [`Geometry/`](Geometry/README.md) | 155 | Desargues, Pascal, Heron, Brahmagupta, Euler–Rodrigues, spherical trig, Platonic solids, isoperimetric/cuboid/oloid extrema, tilings. |
| [`Probability/`](Probability/README.md) | 99 | Finite probability, independence, non-identical product laws, perturbed-mesh band expectation enclosures, LOTUS, moments, `2^{-K}` Bernstein–Hoeffding concentration & dilation-net selection, CLT/normal bounds, medians, optional stopping, Kolmogorov iid gluing. |
| [`Topology/`](Topology/README.md) | 79 | Simplicial carriers, approximate Brouwer/Sperner, Jordan curve, dimension invariance, hairy ball, knots, finite sheaves & rational homology. |
| [`Checks/`](Checks/README.md) | 28 | Library-wide axiom audit (`Axioms.lean`), its command (`AxiomCommand.lean`), the stand-alone audit of the existence layer (`ExistenceMeans.lean`), and 25 tactic test suites (excluded from `IPRADerivations.lean`, except the command). |

See [`PATTERNS.md`](../../PATTERNS.md) for recurring proof techniques and [`ipra_source_guide`](../../../docs/reports/ipra_source_guide/README.md) for an in-depth library survey.
