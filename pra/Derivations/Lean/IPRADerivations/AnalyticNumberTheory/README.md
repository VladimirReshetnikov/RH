# `AnalyticNumberTheory`

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **11,616 Lean modules** on 14 December 2026, covering analytic number theory in `Prf PRAAx`, including the **work-in-progress formalization of Dirichlet GRH in iPRA** ([`GRH/`](GRH/README.md), about 11,000 modules).

## Subdirectories

| Directory | Lean files | Scope |
|---|---:|---|
| **[`GRH/`](GRH/README.md)** | **11,029** | **WIP proof of Dirichlet GRH embedded in iPRA**, targeting `Prf PRAAx [] RiemannIPRA.GRH`. Tracked live in [`GRH-CLAIMS.md`](../../../GRH-CLAIMS.md) and documented in [`grh_ipra_proof`](../../../../docs/reports/grh_ipra_proof/README.md). |
| [`Riemann/`](Riemann/README.md) | 95 | Literal iPRA statements `RiemannIPRA.RH`, `GRH`, `ERH` (`Hypotheses.lean`), `StandardReading.lean`, internal equivalences, and prime criteria. |
| [`ArithmeticFunctions/`](ArithmeticFunctions/README.md) | 96 | Dirichlet convolution, divisor sums (`τ`, `σ`, `σ_r`), prime-power factorization/valuations, von Mangoldt `Λ`, Möbius `μ` / Mertens / Liouville, and Euler's totient `φ`. |
| [`PrimeNumberTheorem/`](PrimeNumberTheorem/README.md) | 75 | Effective elementary Prime Number Theorem in iPRA: Selberg's symmetry formula, contraction blocks, and explicit moduli (`Moduli/FinalPNT.lean`). |
| [`Sieve/`](Sieve/README.md) | 39 | Finite/Legendre sieve counting, denominator smoothness bounds, quadratic-form bilinear expansions, and sieve weight bounds. |
| [`Robin/`](Robin/README.md) | 30 | Robin's inequality estimates, lcm-bridge bounds, and regular-name infrastructure for $\exp/\gamma$. |
| [`Primes/`](Primes/README.md) | 26 | Elementary prime theorems (Euclid, least prime factor), Bertrand's postulate, Chebyshev counting bounds, and Brun/Vaughan progression identities. |
| [`HarmonicSums/`](HarmonicSums/README.md) | 21 | Elementary harmonic bounds and divergence of prime reciprocals (`EulerDomination`). |
| `ModularArithmetic/` | 185 | Euler's theorem, Fermat's little theorem, multiplicative orders, CRT bijection, RSA correctness, [halving](ModularArithmetic/Halving.lean), [first divisible powers](ModularArithmetic/FirstDivisiblePower.lean), [principal units](ModularArithmetic/PrincipalUnits.lean), [residue differences](ModularArithmetic/ResidueDifference.lean), [additive cancellation and reflection](ModularArithmetic/AdditiveCancellation.lean), [scaled divisibility](ModularArithmetic/ScaledDivisibility.lean), [initial residue classes](ModularArithmetic/ProgressionGap.lean), [prime-power inverses](ModularArithmetic/PrimePowerInverse.lean), [dyadic inverses](ModularArithmetic/DyadicInverse.lean), [powers of inverses](ModularArithmetic/InversePowers.lean), [inverse differences](ModularArithmetic/OneMinusInverse.lean), [order certificates](ModularArithmetic/NumeralOrder.lean), [primitive residues](ModularArithmetic/PrimitiveResidue.lean), [bounded logarithms](ModularArithmetic/PrimitiveLog.lean), [square classes at prime powers](ModularArithmetic/PrimitiveLogLift.lean), [quadratic periods](ModularArithmetic/QuadraticPeriod.lean), [signed recurrences](ModularArithmetic/ProjectedRecurrence.lean), [frame normalization](ModularArithmetic/FrameNormalization.lean), [periods](ModularArithmetic/FramePeriod.lean), [reduced residues](ModularArithmetic/ReducedResidues.lean), [unit ranks](ModularArithmetic/UnitRank.lean), [permutations of the units](ModularArithmetic/UnitPermutation.lean), [unit actions](ModularArithmetic/UnitAction.lean), [signed Frobenius multipliers](ModularArithmetic/NegativePower.lean), [recovery exponents](ModularArithmetic/PowerRecovery.lean), [Teichmüller powers](ModularArithmetic/TeichmullerPower.lean), [scalar characters](ModularArithmetic/TeichmullerCharacter.lean), [precision gain](ModularArithmetic/PowerPrecision.lean), [compatible lifts](ModularArithmetic/TeichmullerPrecision.lean), [cyclic frequencies](ModularArithmetic/CyclicFrequency.lean), [dyadic displacements](ModularArithmetic/DyadicDisplacement.lean), [frequency separation](ModularArithmetic/DyadicFrequency.lean), [shifted indices](ModularArithmetic/CharacterIndex.lean) and [degree annihilators](ModularArithmetic/DegreeAnnihilation.lean). [Vector equations](ModularArithmetic/VectorEquation.lean) solve a common scalar congruence on every coordinate. [Annihilated vectors](ModularArithmetic/VectorAnnihilator.lean) recover multiples of a divisor of the modulus from a vanishing product. [Vector scaling](ModularArithmetic/VectorScaling.lean) lifts scalar congruences to finite sequences of arbitrary width. [Krylov sequences](ModularArithmetic/Krylov/SpreadKrylovPlaces.lean) give the block count. [Invertible tuples](ModularArithmetic/MatrixTuples/SpreadSingularGroup.lean) have [two equivalent enumerations](ModularArithmetic/MatrixTuples/SpreadSingularCodeRank.lean) and [compatible conjugation maps](ModularArithmetic/MatrixTuples/SpreadSingularCodeFactor.lean). |
| `Zeta/` | 11 | Finite zeta contracts, dyadic band sums, theta sums, and precision/error budgets. |
| `GoldbachEuler/` | 4 | Goldbach–Euler perfect-power reciprocal sum identities. |
| `PerfectNumbers/` | 3 | Euclid–Euler characterization of even perfect numbers (`EvenPerfectConverse`). |

## Catalogs and ledgers

- [`MODULES.md`](MODULES.md) — module catalog for all non-GRH directories under `AnalyticNumberTheory/` (391 entries).
- [`GRH/README.md`](GRH/README.md) — overview and family-by-family map of the WIP GRH formalization.
- [`GRH-CLAIMS.md`](../../../GRH-CLAIMS.md) & [`NUMBER-THEORY-CLAIMS.md`](../../../NUMBER-THEORY-CLAIMS.md) — claim-level audits.
