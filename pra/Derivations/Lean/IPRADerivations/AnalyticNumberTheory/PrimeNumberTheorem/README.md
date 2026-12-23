# `AnalyticNumberTheory/PrimeNumberTheorem`

Back to [`AnalyticNumberTheory/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **80 Lean modules** across 3 subdirectories. Effective elementary Prime Number Theorem in iPRA via Selberg's symmetry formula and contraction blocks (`Moduli/FinalPNT.lean`).

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Contraction/` | 29 | Block deficit, cross-estimates, and iterative contraction chains reducing Chebyshev oscillation. |
| `Moduli/` | 23 | [Logarithms bounded by binary length](Moduli/HarmonicBinaryLength.lean) and [dyadic cutoff bounds](Moduli/DyadicCutoffBounds.lean). [Factorial bounds](Moduli/HarmonicLogFactorial.lean) and [power comparisons](Moduli/HarmonicPowerPair.lean). Dyadic moduli, harmonic Mertens/Chebyshev bounds, and the final PNT endpoint (`FinalPNT.lean`). |
| `Selberg/` | 28 | Abel summation, divisor bounds, comparison envelopes, and Selberg's symmetry formula. |

[Bound the harmonic logarithm from below](Moduli/DyadicLogLower.lean)
at any cutoff `b ≥ 2^j` with positive mesh `M`. A denominator covering
`M 2^j` suffices even when rounding the cutoff up to a large multiple.

## Catalog

- [`../MODULES.md`](../MODULES.md) — module-by-module descriptions for all non-GRH directories under `AnalyticNumberTheory/`.
