# `GRH/Primes`

Back to [`GRH/README.md`](../README.md) and [`AnalyticNumberTheory/README.md`](../../README.md).

This family contains **688 Lean modules**. Prime-product and progression reductions, harmonic comparators, report-to-GRH assembly (`RetainedCharacterPerronGRHEndpoint`), paired windows, cofinal scales, and source remainder estimates.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Bounds/` | 9 | Trivial range (`TrivialRange`), sieve-window endpoint (`SieveWindowEndpoint`), and higher-power error bounds. |
| `Progressions/` | 278 | Progression-product reductions (`ProgressionEndpoint`, `RatioEndpoint`) and the final report receiver (`RetainedCharacterPerronGRHEndpoint`). |
| `Windows/` | 401 | Paired prime windows, cofinal near-scale receiver (`PrimeRemainderCofinalNearScale`), [both principal modulus bounds](Windows/PrimeRemainderCofinalModulus.lean), and source remainder estimates. |

## One progression at two cutoffs

[Sum the integer multiplicities](Windows/PrimeRemainderWindowMultiplicity.lean)
on the common mesh and [compare the resulting prime product](Windows/PrimeRemainderWindowProduct.lean)
with the two endpoint powers. The
[required lower bound](../../../../../GRH-CLAIMS.md#a-prime-product-for-the-selected-progression)
for the prime product remains open.

The [prime-power comparison](Windows/PrimeRemainderWindowClassProduct.lean)
keeps the weight of the base prime on every power and reduces the
allowance to `m Y a^105`. [The equivalent factorial inequality](Windows/PrimeRemainderWindowFactorial.lean)
uses the same prime weights through `Y` and a positive correction factor.
The original prime product also has an [exact expression in terms of initial
segments](Windows/PrimeRemainderWindowPrimeLayers.lean) with allowance
`m Y a^106`. Both lower bounds remain open.

## Determinant rank and place period

[The rank choices](Windows/PrimeRemainderAdmissibleRanks.lean)
use `auxiliaryRank x = BertrandRank.primeRank x`. For `x ≥ 1` the
[bounded prime choice](../../Primes/Bertrand/BertrandRank.lean) gives
`x^5 < auxiliaryRank x ≤ 3x^5`. Use `auxiliary_rank_prime` and
`auxiliary_rank_odd` for primality and parity. The earlier least
power of three covering `x^5` is available as `threePowerRank x`
for comparison. The place period `placePeriod s` remains the least
power of three strictly above `27s`.

[The cofinal comparison](Windows/PrimeRemainderCofinalPlaces.lean)
uses `auxiliary_rank_positive` when the selected column count is
the prime auxiliary rank.

## Place weights

[The selected cutoffs](Windows/PrimeRemainderAdmissibleSeparation.lean)
supply the scale conditions for the [two weights](../../HarmonicSums/Elementary/PrimeRemainderPlaceWeights.lean).
Their bounds, divisibility and cutoff identities use only natural
arithmetic. A calculation with arbitrary cutoffs can import the
weight module directly without the cofinal source construction.

## Catalog and status

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`GRH-CLAIMS.md`](../../../../../GRH-CLAIMS.md) — live obligation and module status ledger.
- [`grh_ipra_proof`](../../../../../../docs/reports/grh_ipra_proof/README.md) — architectural narrative of existing GRH chains.
