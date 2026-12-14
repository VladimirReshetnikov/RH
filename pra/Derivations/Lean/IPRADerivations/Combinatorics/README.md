# `Combinatorics`

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **121 Lean modules** deriving combinatorial identities, congruences, and finite extremal results in `Prf PRAAx` from the packets in [`pra/docs/proofs/combinatorics/`](../../../../docs/proofs/combinatorics/README.md).

## Main themes

- **Classical sequences and identities:** binomial coefficients including the [linear term](BinomialOne.lean) and [two disjoint choices](BinomialDisjoint.lean), Catalan numbers, Fibonacci and Lucas identities (`FibonacciGcd`), Bell numbers (`BellTouchard`), Stirling/Narayana/derangement identities.
- **Prime-power and modular congruences:** Legendre's factorial valuation and its [strict bound](FactorialValuationBound.lean), the [valuation](FactorialPrimeSquare.lean) and [unit part](FactorialSquareUnit.lean) of (p²)! (`LegendreFact`, `LegendreDigits`), Lucas's theorem (`LucasStep`, `LucasDigits`), Kummer's carry theorem (`KummerCarries`, `KummerDigits`), and Touchard congruences.
- **Finite Ramsey and graph theory:** explicit finite Ramsey bounds and witnesses (`RamseySixteen`, `RamseySeventeen`, $R(3,3)=6$, $R(3,3,3)=17$), handshaking, trees/forests, cut spaces, and finite colouring/matching certificates.

## Catalog

- [`MODULES.md`](MODULES.md) — module-by-module catalog (112 entries) linking each file to its source packet and proved theorems.
