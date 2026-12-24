# `AnalyticNumberTheory/Riemann`

Back to [`AnalyticNumberTheory/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains **109 Lean modules** (81 at the top level plus 2 subdirectories). Formal statements of RH, Dirichlet GRH, and Dedekind ERH as literal iPRA sentences (`Hypotheses.lean`, `Hierarchy.lean`, `StandardReading.lean`), together with internal equivalences, Cayley/Taylor packets, and single-cutoff prime criteria. For the WIP proof of `RiemannIPRA.GRH`, see [`../GRH/README.md`](../GRH/README.md).

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Equivalences/` | 9 | Energy, Jordan, Möbius, and Abel-rate equivalences among arithmetic RH formulations. |
| `PrimeCriteria/` | 19 | Cube scans, power-residue arithmetic, finite Möbius/divisor inversion, and split-prime single-cutoff criteria. |

## Packet arithmetic

[Call and selection rules](CallReading.lean), [binary logarithms](LogReading.lean) and [their bounds](BinaryLogarithmBounds.lean), [product and power bounds](ProductBounds.lean) and [division](DivisionReading.lean) read compiled arithmetic in iPRA.
[Bounded tests](BoundedTests.lean) and [divisor witnesses](DivisorWitness.lean) justify searches over [monic polynomial words](PolyWords.lean) and their [product test](ProductTest.lean).
[Digit bounds](WordDigits.lean) and [finite sums](SumAlgebra.lean) support coefficient calculations.
[Trial division](PrimeReading.lean) and [its converse](PrimeTest.lean) identify the prime test with primality.
[Prime products](PrimeProductReading.lean) give the two levels of the compiled product and the bound for a product with a cutoff.
These modules share the namespace of [AggregateReading](AggregateReading.lean) for compatibility with existing proofs.

For `N ≥ 1` the binary length `ℓ = 1 + blog N` is at most `N`.
If `b < 2^(1+aℓ^k)` and `2(a+1) ≤ N^e`, then
[`square_lt_of_window`](BinaryLogarithmSquare.lean) gives
`b² < p^(N^(e+k))` for every `p ≥ 2`.

## Catalog

- [`../MODULES.md`](../MODULES.md) — module-by-module descriptions for all non-GRH directories under `AnalyticNumberTheory/`.

## Odd-even `lcmLayers` splitting and `pwLayers` reduction

[Split `lcmLayers (4D) (2X)` into `lcmLayersOdd (4D) X · lcmLayers (2D) X` and cancel one copy of `blog(lcmLayers D X)`](OddEvenLcmAndPwLayersRH.lean) using `LcmSuccAndDoubleLayerBounds.lcmLayers_two_mul_D_{le_lower,le_upper}`, reducing `RiemannIPRA.RH` to two-sided bounds between `8·D + 3·blog(lcmLayers D X)` and `blog(lcmLayersOdd (4D) X) + blog(pwLayers D X) + 2·B·blog(lcmu X) + blog(unweightedExcessBand X B)` with budgets `63,977` (forward) and `63,969` (backward).
