# `AnalyticNumberTheory/PrimeNumberTheorem`

Back to [`AnalyticNumberTheory/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **82 Lean modules** across 3 subdirectories. Effective elementary Prime Number Theorem in iPRA via Selberg's symmetry formula and contraction blocks (`Moduli/FinalPNT.lean`).

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Contraction/` | 29 | Block deficit, cross-estimates, and iterative contraction chains reducing Chebyshev oscillation. |
| `Moduli/` | 25 | [Logarithms bounded by binary length](Moduli/HarmonicBinaryLength.lean) and [dyadic cutoff bounds](Moduli/DyadicCutoffBounds.lean). [Factorial bounds](Moduli/HarmonicLogFactorial.lean) and [power comparisons](Moduli/HarmonicPowerPair.lean). Dyadic moduli, harmonic Mertens/Chebyshev bounds, and the final PNT endpoint (`FinalPNT.lean`). |
| `Selberg/` | 28 | Abel summation, divisor bounds, comparison envelopes, and Selberg's symmetry formula. |

[Bound the harmonic logarithm from below](Moduli/DyadicLogLower.lean)
at any cutoff `b ≥ 2^j` with positive mesh `M`. A denominator covering
`M 2^j` suffices even when rounding the cutoff up to a large multiple.

For `b ≥ 2^34` and `1 ≤ M` with `Mb ≤ F`, the dyadic bound gives
`16F ≤ logNum(M,F,b)`. The [weighted factorial estimate](Moduli/HarmonicWeightedFactorial.lean)
uses this lower bound to control the logarithmic error from
`m` copies of the factorial estimate at `a = xb` when `m² ≤ 4x`,
`1 ≤ x ≤ b`, `M ≥ a` and `L ≥ M·a!`.

[Compare harmonic logarithms on different meshes](Moduli/HarmonicMeshPower.lean).
For `p ≤ b^k`, the factor `2k` covers the change of mesh and
the power estimate when the second base logarithm is at least
four and the horizons satisfy the two size bounds.

## Catalog

- [`../MODULES.md`](../MODULES.md) — module-by-module descriptions for all non-GRH directories under `AnalyticNumberTheory/`.
