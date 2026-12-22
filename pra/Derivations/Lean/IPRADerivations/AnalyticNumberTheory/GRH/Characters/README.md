# `GRH/Characters`

Back to [`GRH/README.md`](../README.md) and [`AnalyticNumberTheory/README.md`](../../README.md).

This family contains **53 Lean modules**. Finite character tables, exact exponent codes, retained ordinals, and precision bounds for sampled character values.

## Subdirectories

| Subdirectory | Lean files | Focus |
|---|---:|---|
| `Arithmetic/` | 6 | Character group arithmetic, orthogonality, and exact exponent codes. See also the [group algebra](../../../Algebra/GroupAlgebra/README.md). |
| `Phases/` | 5 | Apply [full-turn periodicity](Phases/RetainedCharacterFullTurn.lean) and [dyadic radius bounds](Phases/RetainedCharacterDyadicRadius.lean) to retained character values. |
| `Tables/` | 42 | Generated character tables, retained-character ordinals, and cardinality (`RetainedCharacterCardinality`). |

The [shared trigonometry library](../../../Analysis/Trigonometry/README.md) proves the Machin formula estimates, cyclic root identities, and separation bounds used here.

## Multiplying and cancelling character digits

At root order `m > 0`, digit zero represents a vanishing character value.
A positive digit `d` represents the exponent `d − 1`. In
[`CharacterDigits`](../../DirichletCharacters/DigitProduct.lean),
`nonzeroT` tests the digit and `digitMulT` multiplies the encoded values.
For two positive digits, `digitMul_units` adds their exponents modulo `m`.
When the order changes to `m * v` with `v > 0`, `digitMul_scale` shows that
multiplying each exponent by `v` preserves the product.

Use [`digit_cancel_right`](../../DirichletCharacters/DigitCancellation.lean)
to infer `a ≐ b` from `digitMulT m a c ≐ digitMulT m b c`. Both `a` and `b`
must lie between one and `m`, inclusive. The common multiplier `c` only
needs to be positive. The previous GRH namespaces still export the digit
lemmas. Calls to `digit_cancel_right` now omit the proof of `c ≤ m`.

## Sums at coprime moduli

The [CRT product formula](../../ModularArithmetic/CrtProductSum.lean)
splits a complete sum of `f(k mod m) · g(k mod N)` into two sums when
`m` and `N` are positive and coprime. The [twisted quadratic tables](Arithmetic/CrtTwist.lean)
use an indicator for the first factor. Each residue class then contributes
one complete sum of the other factor.

For a quadratic character modulo an odd prime `d` twisted by the
principal character modulo a coprime `Q ≥ 1`, the two signs each
occur `⌊d/2⌋ · φ(Q)` times per period. This count bounds the
[truncation error](../../DirichletCharacters/Real/TwistTail.lean) after multiplication
by the first omitted weight. The [residual certificate](Arithmetic/TwistCertifiedLower.lean)
uses the same factor.

The [residue decoder](../../ModularArithmetic/CrtResidueDecode.lean)
reconstructs the summation index from its two residues. For three
coordinates, [reassociation](../../ModularArithmetic/CrtResidueAssociated.lean)
shows that either grouping reconstructs the same index.

## Partial sums at arbitrary offsets

The [periodic window bound](../../DirichletCharacters/CharPartialSums.lean)
uses two rows of nonnegative terms with equal sums `B` over a period of
length `q > 0`. For a window of length `x`, split off the complete periods
at the right. They cancel in the signed difference, and each remaining sum
is at most `B`. The same argument covers both zero and positive starts.
The [smoothing estimate](../../DirichletCharacters/Real/QuadraticSmoothingAbel.lean)
therefore needs no special hypothesis at zero. For disjoint bit rows,
`real_char_count_bound` also gives `2B ≤ q`. When the rows partition the
units, [the exact count](../../DirichletCharacters/Real/RealCharPeriod.lean)
is `B = φ(q)/2`. The [generated real table](Tables/GeneratedRealCharacterMargin.lean)
therefore admits any scale `L ≥ B+1`. The exact sum is at least `3/(8L)`
for `Y ≥ 4L²`, and the dyadic table retains `23/(64L)` for `2^K ≥ 64LY`.

For a nonincreasing weight `G`, [Abel summation](../../DirichletCharacters/WeightedCharacterWindows.lean)
gives the bound `B · G(s)` for any window starting at `s`. For the
[quadratic character](../../DirichletCharacters/QuadraticCharacterWindows.lean)
modulo an odd prime `p`, the two signs each occur `B = ⌊p/2⌋` times.
The
[quadratic evaluator](../../DirichletCharacters/Real/EvaluatorTail.lean) uses the
[dyadic root weights](../../../Analysis/Exponential/RationalPowers/RootWeight.lean). Its tail starts
at `N+1` when the first `N` terms have been summed. The
[residual certificate](../Certificates/Reports/CertifiedLowerBound.lean)
uses this same count at all later truncations.

The [real-character table at one](../../DirichletCharacters/Real/RealCharEvaluatorOne.lean)
compares the rounded observation with the exact finite reciprocal sum.
For any positive denominator `C`, `real_one_table_margin_with_rounding`
transfers the lower bound `A/C` with a loss of at most `N/2^K`.

The generated table and the principal twist can both take `L = B+1`,
where `B` counts occurrences of either sign in one period. At `N = 4L²`,
`⌈log₂(256L³)⌉` bits suffice for a finite margin of `23/(64L)`.
This is the least precision satisfying `64LN ≤ 2^K`. The
[bounded search](../../../Foundations/DyadicGain.lean) checks exponents only
through `8 + 3⌈log₂ L⌉`.
For `L ≤ q`, `real_one_count_savings` proves that this uses at most one
sixteenth of the terms and at least four fewer bits than the fixed schedule.
Every later cutoff at equal or higher precision gives at least `1/(4L)`
for both tables (`later_margin_at_count` and `twisted_one_later_margin_at_count`).
More generally, `real_one_uniform_margin` turns the exact margin `3/(8L)`
for a balanced real character into a rounded bound of
`3/(8L) − 1/(8XL)` at any cutoff from `4L²` when `X ≥ 1` and
`2^K ≥ 256X²L³`. The proof splits at `16XL²`, allowing `1/(16XL)`
each for rounding and for the tail.

For the fixed schedule, the [one-sided rounding bound](../../DirichletCharacters/DyadicCharacterWindows.lean)
and the tail bound each cost at most `1/(128q)` for the principal twist.
Consequently [later observations at one](../../DirichletCharacters/Real/TwistedEvaluatorOneEnclosure.lean)
retain a signed margin of `22/(64q)`.

The [principal twist](../../DirichletCharacters/Real/TwistedReciprocalMargin.lean)
has `B = ⌊d/2⌋ · φ(Q)` residues of each sign. For any
`L > B`, its [finite margin](../../DirichletCharacters/Real/TwistedEvaluatorOne.lean) is at least
`3/(8L) − M/2^K` once `M ≥ 4L²`. Along `M = 2^s` and `K = 2s`, the error
is `2^(−s)`. Taking `L = B+1` in the
[standard reading](Arithmetic/TwistedTableReading.lean) gives
`Re L(1,χ) ≥ 3/(8(B+1))`.

See [dyadic averaging](../../DirichletCharacters/DyadicCharacterIntervals.lean),
[reduction to one period](../../DirichletCharacters/DyadicCharacterPrefix.lean)
and [reflection](../../DirichletCharacters/DyadicCharacterReflection.lean) for
the interval estimates used by the twisted characters.

## Catalog and status

- [`MODULES.md`](MODULES.md) — module-by-module descriptions extracted from the library index.
- [`GRH-CLAIMS.md`](../../../../../GRH-CLAIMS.md) — live obligation and module status ledger.
- [`grh_ipra_proof`](../../../../../../docs/reports/grh_ipra_proof/README.md) — architectural narrative of existing GRH chains.
