# `Analysis/Series`

Back to [`Analysis/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **31 Lean modules** (namespace `LeanProofs.IPRA.Analysis`). Infinite and finite series estimates: Basel identity, Bernoulli numbers/bounds, harmonic series, reciprocal squares, and telescoping series.

[PowerTail.lean](PowerTail.lean) gives the integral bound for the sum of the powers `n^p` beyond a positive cutoff when `p < -1`. The proof works in the standard model.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Basel/` | 6 | Constructive Basel identity estimates. |
| `Bernoulli/` | 3 | Bernoulli bounds and increments. |
| `Harmonic/` | 8 | Harmonic series bounds and [the natural numerator of an ordered interval](Harmonic/RationalHarmonicIntervalFraction.lean). |
| `ReciprocalSquares/` | 9 | Reciprocal-square tail and sum bounds. |
| `Telescoping/` | 3 | Telescoping series identities and remainders. |

## Catalog and related ledgers

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`Analysis/README.md`](../README.md) — full topic and proof-family map across `Analysis/`.
