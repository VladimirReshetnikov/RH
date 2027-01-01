# `Foundations` (reflection, frameworks, and transport)

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **883 Lean modules** providing cross-domain iPRA infrastructure above `Core/`:

## Distance between natural terms

[See the natural-distance bounds](../Core/CommonLemmas.lean) for
`absd x y = (x ∸ y) + (y ∸ x)`. To prove an upper bound `c`, apply
`absd_le` to the two inequalities `x ≤ y + c` and `y ≤ x + c`.

For signed pairs `u = a − b` and `v = c − d`, use [`absd_cross`](NaturalDistance.lean)
to prove `|v| ≤ |u| + |u − v|`. The error term is `absd (a + d) (b + c)`.
If this is bounded by `B`, `absd_transfer` takes a lower bound
`E ≤ D · |v|` to `E ≤ D · |u| + D · B`.

When comparing finite sums, [`absd_sum`](NaturalDistance.lean) reduces the estimate to a sum
of pointwise distances. The [eigenvalue bound](EigenvalueBound.lean)
uses this inequality to bound a signed column sum.

## Truncated subtraction and multiplicities

To [bound a difference from below](MonusBounds.lean), prove
`a + c ≤ b` and apply `le_monus_of_add_le`. To pass back from
`a ≤ b ∸ c` to the sum, give `le_add_of_le_monus` the bound `c ≤ b`.
Without it, `a = 0` and `b < c` give a counterexample.

[`monus_monus_add`](IteratedMonus.lean) replaces `(x ∸ y) ∸ z` by
`x ∸ (y+z)`. Use [`minimum_add`](NaturalMinimum.lean) when a cap
increases from `y` to `y+z`. The increase in the capped value is
`min(x ∸ y, z)`. If the input also drops from `x` to `a ≤ x`,
`minimum_removed` tracks the loss below the original cap.
The same module proves `nonzero_le_self`, which bounds the indicator
of a nonzero count by the count itself.

[Cancel a positive common factor](PositiveScaleComparison.lean) in the indicator for
`u ≤ v`. The result preserves the equality case.

[Choose between two terms at an interval endpoint](IntervalBranch.lean).
For `below i N a b`, apply `of_lt` to get a when
`i < N`, and `of_le` to get b when `N ≤ i`.

When `g(i) < N` for all `i < J`, [`weighted_count`](NaturalHistogram.lean)
rewrites `Σ_{u<N} f(u) · #{i < J | g(i) = u}` as `Σ_{i<J} f(g(i))`.
Repeated values of `g` need no separate argument.

The converse construction [`expand`](HistogramExpansion.lean)
writes `K[h]` copies of each index `h < N` into one list. Every
entry is below `N`. Counting occurrences of `h` recovers `K[h]`,
and summing any weight `f` over the list gives `Σ_{h<N} K[h] f(h)`.

For a map `g` from `J` inputs to `N` rows,
[`total_fibers`](WeightedFibers.lean) sums weights by row and recovers
the original total. The map can repeat rows and skip others.

For a test b on the rows, [`fiber_dot`](NaturalFiberTests.lean)
gives the same total whether we test each row sum against b or multiply
each input weight by b(g(i)) before summing.

For a nonzero fiber total, [`member_spec`](FiberMembers.lean)
finds an input of nonzero weight mapping to that row. The bound
`member_le` compares each input weight with its row total.

For a bounded list of distinct indices,
[`support_sum`](HistogramSupport.lean) sums the indicators of positive
counts to recover the length of the list.

## Pairing a positive index with a word

[Pack](PositiveRadixPair.lean) `1 ≤ r ≤ C` and `z < N` as `x = zC + (r−1) < CN`.
Decode `r = 1 + (x mod C)` and `z = ⌊x/C⌋`.

## Changing the radix of a finite word

[Copy the digits of a word](FiniteWordRadix.lean) with `recode d b a w`.
For `1 ≤ b ≤ a`, this keeps the first `d` digits
in their original positions and gives a code below
`a^d`. If `w < b^d`, recoding back to radix `b`
recovers `w`.

## Grouping finite addresses by grade

[Pack a grade and two bounded coordinates](GradedBox.lean).
The grade starts at one and the two coordinates
start at zero. Use `unpack_pack` to recover the
coordinates, or `pack_unpack` to recover a position.

[Cut the list at a grade threshold](GradedBoxPrefix.lean).
Use `grade_le_iff` for the exact prefix length.
Given a position in the prefix, `stride_pos`
proves positivity of the block length and
`bounds` gives all three coordinate bounds.

## Reading a coded sequence

[`ipra_seq`](SequenceLookupTactic.lean) reads the entry on the left of an
equality and evaluates the sequence body. Give the proof that the index
is in range, then list the definitions and substitution lemmas needed to
evaluate the body. The goal supplies the index, length and parameter.

```lean
private def body : PTm 2 := fstT (var 1) + var 0 * sndT (var 1)

example (a d : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (sequence body N (pairT a d)) i ≐ a + i*d := by
  ipra_seq hi [body]
```

For a parameter `x` with `hx : Γ ⊢[PRAAx] x ≐ pairT a d`, use
`ipra_seq hi [body] with [hx]`. The [tests](../Checks/SequenceLookupTacticTests.lean)
also show how to finish a remaining equality after the lookup.
Use [`ipra_table`](../Analysis/LinearAlgebra/Matrices/TableLookupTactic.lean)
for a table indexed by a row and column.

## Finding a minimum in a finite total preorder

[Use c(i,j,z) = 1 to express i ≼ j](FinitePreorder.lean).
The formula `laws` requires totality and transitivity
below `N`. Under these hypotheses `pick_both` compares
the chosen index with both inputs.

[Scan a nonempty range for a minimum](FiniteMinimum.lean).
The scan retains its current index on ties.
Theorem `winner_spec` gives both the index bound
and the comparison with every candidate.

[Restrict a minimum to indices with a nonzero flag](AdmissibleMinimum.lean).
Supply an admissible index j below K to
`choose score flag j K z`. Use `choose_spec`
for the range and flag of the result and
`choose_minimal` to compare its score against
any admissible candidate.

## Lexicographic order on signed sequences

[Compare the signed entries read by a program](SignedLexEntries.lean).
For `i < d`, use `agree_at` to read equality at `i`
from agreement through length `d`. Use `lex_at` to
deduce `Xᵢ ≤ Yᵢ` when the preceding entries agree.

[Shorten or extend the prefix](SignedLexPrefix.lean) with `agree_cut`,
`lex_cut`, `agree_succ` or `lex_succ`. Extending the
order requires a comparison at the next index only
under the assumption of earlier agreement.

[Compare two sequences in either direction](SignedLexOrder.lean)
by `lex_total`. From comparisons in both directions,
`lex_antisymm` gives equality of the signed values
at every position below the prefix length.

[Compose comparisons](SignedLexTransitivity.lean) with `lex_trans`
and replace either input by a sequence agreeing
on the prefix with `lex_congr`.

[Evaluate agreement and order by products of bits](SignedLexBit.lean).
Theorems `agreeBit_iff` and `lexBit_iff` characterize
when each computed test returns one.

[Select a lexicographic minimum](SignedLexMinimum.lean)
with `leastIndex f F N d z`. Here `F` lists the
sequences and `f` reads signed entries. For a nonempty
list, `leastIndex_lt` gives an index in range and
`leastIndex_le` gives the comparison at length `d`
against every list member.

## Sums over coded lists and tables

Use [`map_at`](SequenceEvaluation.lean) to evaluate a mapped list at
an index below its length. [`map_occurrence`](SequenceBlockMap.lean)
does the same inside block `i` of length `p^(J[i])`. When the summand
vanishes off a filter, [`sum_list`](FilteredSequenceSum.lean) reads it
only at the retained indices. The summand can carry its own parameter.

* [Reindex a sum](PermutationTableSums.lean) using a forward table that
  stays in range and a left inverse on its image.
* [Exchange the sums](SequenceRectangle.lean) over two lists of labels,
  allowing repeated entries in either list.
* [Sum a pointwise bound](SeparableMatrixBound.lean) over a rectangle.
  A term `v(j) w(i)` contributes `(Σ v(j)) (Σ w(i))`.
* [Sum by a bit](TwoValueSum.lean) when each of `Q` terms is `a` for
  bit zero and `b` for bit one. If `c` bits are one, the sum is
  `c b + (Q − c) a`, whether or not `a ≤ b`.
* [Sum a column offset](SeparableMatrixOffset.lean) when the bound
  `f(i,j) ≤ K v(j) + μ g(i,j)` holds at every entry. For `Q` rows,
  the offset contributes `Q K Σ_j v(j)`.
* [Reverse a geometric sum](DescendingPowers.lean) with stride `u ≥ 1`
  to evaluate it after multiplication by `p^u − 1` for `p ≥ 1`.

[Extend row sums by zero](SignedWeightedFubini.lean).
For any cutoff at least the row count, weighting the extended
sums and adding gives the original total in column order.

[Signed sums with four parameters](SignedParameterSum.lean) take a body in five
variables. The first variable is the index and the other four
stay fixed when the length increases.

[Sum a natural term with five parameters](NaturalParameterSum.lean).
Only the first variable changes as the sum advances.

[Pack a signed summand with any positive number of parameters](SignedTupleSum.lean)
and sum a linear relation with distinct bodies and arguments.

[Bound a factor count](DetectionCount.lean) by a binary exponent and
estimate a sum or product of index counts by a twentieth power.

[Update one entry per block](SingleColumnChange.lean). The affected position may
vary with the block.

[Reverse a finite signed sum](SignedReverseSum.lean) or reverse one
term when summing a linear relation.

[Form a signed dot product](SignedDotProduct.lean) and sum an identity that
holds after weighting each term.

[Exchange two bounded signed sums](SignedMatrixProduct.lean) even when the row
and column programs encode entries differently.

[Regroup a signed sum by residues](SignedResidueBlocks.lean), including empty ranges.

[Reduce a sum modulo a positive integer](SingleResidueSum.lean) to its only
possibly nonzero term modulo that integer.

[Separate the first two terms](SumTwoEdges.lean) and evaluate the tail
when all its entries agree.

[Start the class enumeration at zero](BoundedClassOrigin.lean).
Use `index_zero` and `rep_zero` under the
equivalence laws on a nonempty interval.
Use `size_pos` for a positive class count.

[Number the image of two label programs](BoundedLabelImage.lean).
Use `joint_index_iff` to test equality of
the two outputs and `joint_row` to read
them back at a representative.

[Sample each distinct output once](BoundedImageSamples.lean).
For a single program F, use `imageSize`
for the number of distinct values and
`sample` for an input attaining each value.

[Find a row with two prescribed outputs](BoundedLabelLookup.lean).
Provide one matching row to `findPair_hit`
to get a range bound and both output
equalities at the computed index.

[Look up a label for any pair of values](BoundedLabelNumber.lean).
Use `pairNumber_lt` for the range bound on
a nonempty table and `pairNumber_eq` for
the exact value given a matching row.

[Exhaust a bounded quotient by labelled examples](BoundedClassLabels.lean) when the
labels agree with those of the chosen representatives.

[Recover one component of a pair from the other](BoundedLabelPairs.lean) using a
bound on the number of distinct pairs and a full projection.

[Recover an appended pair from a prefix](BoundedPairPrefix.lean) with consecutive
second coordinates and an independent first-coordinate table.

[Fold the labels of a sequence](SumLabelFold.lean) to compute the label
of its sum, with no laws required on unused codes.

[Reduce the argument of an additive label modulo its period](PeriodicSumLabel.lean)
by removing a multiple with the label of zero.

[Sum signed differences using natural representatives](LabelDifferenceSum.lean)
by moving each negative part across the label equality.

[Read the result of a fold from its prefix labels](SumLabelPrefix.lean)
by checking the initial value and all named updates.

[Read a function value from a bound on the size of its graph](AppendedGraph.lean)
after appending a single pair.

[Replace a program in a fold](SumLabelCongruence.lean) using equality only at
the indices that enter the fold.

[Combine finitely supported properties](MaximalContexts/FiniteSupport.lean) and recover a
single context using assumptions from the given set.

## Neighbor counts for a family of permutations

For each of `r` permutations, [store two slots](PermutationIncidence.lean)
at each vertex. [Read the labels](PermutationIncidenceRead.lean) of
the image and the preimage. [Count](PermutationIncidenceCounts.lean)
every slot with a nonzero label, even if several slots visit the same
vertex.

If every permutation exchanges label tables `M` and `U`, then all
`2r` slots at `s` in the list for `M` read `U(s)`. For `r ≥ 1`,
[`envelope_exchange`](PermutationIncidenceExchange.lean) identifies
the support of the count with the support of `U`. Use `map_exchange`
to apply the same function to both tables before counting.

[`exchange_sum`](PermutationIncidenceBalance.lean) uses the first
permutation of a nonempty family to equate the sums of a function
of the two tables' entries. When the function vanishes at zero,
[`balanced_shift`](PermutationIncidenceWeights.lean) also permits a
weight `H − (W[s]+G)` if `W` is constant on the union of the supports.

If a table is constant on the permutation domain,
[`constant_exchange`](PermutationConstantExchange.lean) gives an
exchange of the table with itself for the whole family.

[Extend a histogram count by one address](HistogramPrefixCount.lean)
with `count_succ`. Use `count_take` on a match
or `count_skip` when the key differs.

[Sum weights with bounded multiplicity](HistogramMultiplicity.lean) by counting
the preimages of each target.

[Group a product by multiplicity](HistogramProduct.lean) and [bound repeated ratios](HistogramProductBound.lean) by a power of the full product.

[Compute the exact product from the counts](HistogramProductEquality.lean)
when every row with different numerator and denominator occurs d times.

[Compare mapped ratios one fiber at a time](HistogramRatioComparison.lean).
Apply `product_ratio_le_of_counts` to a
bounded map and a power comparison at
each target using its preimage count.

[Multiply the weights of one fiber](HistogramFiberProduct.lean)
with `fiberProduct g w J y u` for indices below J
where `g(i,y) = u`. Use `fiberProduct_take` and
`fiberProduct_skip` to extend a prefix by one.

[Transfer multiplicity bounds to a translated prefix](ShiftedHistogram.lean)
by comparing counts at a successor with counts at its predecessor.

## Counting earlier occurrences

Given pairwise distinct entries in the first `m` positions of a coded
list, [`distinct_no_rep`](RuntimePermutationNoRep.lean) gives
`Pigeonhole.noRep`. For each `i < m` the count of positions `j < i`
with the same entry is zero. The conversion needs no bound on the entries.

## Integer roots

For `k ≥ 1`, the [integer root](IntegerRoot.lean) `s` of `t` satisfies
`s^k ≤ t < (s+1)^k`. Use `le_of_power` to deduce `x ≤ s` from `x^k ≤ t`.

## Products and powers of dyadic bounds

[Combine dyadic bounds](DyadicSize.lean). For `u ≤ 2^(x^a)` and `v ≤ x^b`,
one has `u^v ≤ 2^(x^(a+b))`. For `v ≤ 2^(x^b)`, `x ≥ 2` and
`a ≤ b`, one has `uv ≤ 2^(x^(b+1))`.

## A cutoff for a progression of powers

For `p ≥ 2` and `s ≥ 1`, [`covers`](PowerCutoff.lean) gives
`N ≤ p^(1+sT)` with `T = ⌊(N ∸ 1)/p⌋`. Clipping `T` at any table
length `r` gives `p min(r,T) < N` for positive `N`.

## Compare exponents at a cutoff

[Bound the exponent of a ratio](RatioExponentBound.lean) from upper and lower estimates
at a single cutoff. For fixed constants, the threshold depends
only on the smaller exponent in a strict comparison.

## Product bounds with a cutoff

[Combine two partial sums](TruncatedProduct.lean) to control a product at a smaller
budget. The final estimate uses an upper bound on the total charge.

[Add relative losses across a product](ProductLoss.lean) and retain at least
half its value when the sum of the charges is at most half the positive scale.

## Equal counts under a permutation

Use [`equal_partition`](PermutationBitSplit.lean) when a bounded map
with a left inverse preserves a selected set and flips a bit on that
set. The two bit values then occur equally often on the selected set.
The map may have cycles longer than two.

## Costs of repeated entries

For `p ≥ 2`, [`leastExponent p L`](LeastExponent.lean) gives the least
`r` with `L ≤ p^r`. A [short power](ShortExponent.lean) `p^i < L`
has `i < r`. If `L ≤ p` this forces `i = 0` and `r = 1`.
[`weighted_exponent`](WeightedExponent.lean) uses this distinction to
bound `p L r` times a weighted count. [Count nonzero entries](NonzeroEntries.lean)
when a table stores arbitrary natural codes instead of bits.

In a product estimate, [`stack_fee_residual`](SignedStackCredit.lean)
keeps the credit for omitted units when the gain covers those units
and the remaining costs fit the allowed loss plus a signed residual.

## Minimizing over a period

Consider scores indexed by `0 ≤ i ≤ Q` with `Q ≥ 1` and the last
score equal to the first. [`attained_lt`](PeriodicMinimum.lean)
places the least minimizer strictly below `Q`. If another such list
has score `i` equal to the first list's score `i+1` for every `i < Q`,
`cyclic_shift` identifies the two minimum values.

For the product of `q^j` over `j < i`,
[`staircase_eq_pw_tri`](PowerStaircaseExponent.lean) gives exponent
`binom(i,2)`. When `q = (p^b)²`, `square_radix` gives the same product
as a power of `p` with exponent `2b binom(i,2)`.

## Main themes
- [Standard numeral evaluation](StandardModel/StandardNumeralEvaluation.lean) reads numerals with `eval_num` and `eval_one`. Use `prove_eq_at_numerals` to turn equality at a fixed valuation into a closed iPRA derivation.
- [Finite products](StandardModel/StandardFolds.lean) evaluate the product program by reading its body at each natural index.
- [Fixed sequences and finite vectors](FixedSequence.lean) share one reverse stack. Read a rectangular table with `vector_table_entry` and identify the result of a sequence program with `vector_eq_sequence`.
- [Finite radix vectors](StandardModel/FiniteRadix.lean) recover every digit of an encoded vector and bound its size. [Radix words](StandardModel/RadixWords.lean) connect the iPRA digit operation to ordinary base expansion and show that the digits determine a bounded word. For any nonzero word in range, the [digit search](RadixNonzeroDigit.lean) finds a nonzero coordinate.
- [Sequence lookup](StandardModel/StandardSequence.lean) gives the same value whenever the sequence code and index agree, even across environments of different arities.
- [Signed magnitudes](SignedMagnitude.lean) recover either sign of an integer from its absolute value.
  The [integer order laws](../Core/IntOrder.lean) define `IntOrder.zabs` and prove the triangle inequality.
  For a [signed body](SignedSums.lean) `f`, the natural body `f.absSquare` represents `|f(i,x)|²`.
  Use `ZB.absSquare_at` to read a term or `ZB.absSquare_of_toZ_eq` when the
  same value is written with a different pair of natural terms.
- [Combine rounding allowances](SignedRoundingReserve.lean) using `rounding_reserve`. For `D,v ≥ 1` and `W ≥ T(8 + 3k)` the amount `DvW` covers both `T(2D + 6)` and `3Tvk` together.
- [Find the least signed entry in a repeated row](SignedCeilingRow.lean). For `D,m ≥ 1` a single ceiling gives the least `a` satisfying `D(X − Y − ma − E) ≤ C`.
- [Congruence, monotonicity, shift, and scaled-row bounds for `zfloor`, `zceil`, and `leastRow`](SignedCeilingRowBounds.lean), including `repeated_negative_credit_general` for arbitrary `(r, v, e)`.
- [Use a negative threshold and a divisible charge](SignedCeilingDiscount.lean) to bound the least entry by `−(2i + Rs + 2PJ)` with `repeated_negative_credit`.
- [Pay an endpoint and a rounding cost together](EndpointAbsorption.lean) with `absorb` when the common weight contains a squared factor `u²` with `4d ≤ u`.
- [Control rounding after a cubic increment](CubicQuotientBounds.lean). A cap on the larger input bounds the change from one mesh step and the cost of integer rounding.
- [Keep lower bounds under a cubic increment](CubicQuotientLower.lean). A lower estimate before the endpoint term remains valid after adding it and rounding up.
- [Allow one unit per copy of a signed floor](SignedFloorAllowance.lean). For `D ≥ 1`, `D(a+c) ≤ cN + Db` gives `a ≤ c·floor(N/D) + b`.
- [Signed floor division](SignedFloorOffset.lean) handles fixed charges. If a natural multiple of the quotient exceeds a nonnegative charge, the dividend is at least the denominator.

- [Split a signed sum into independent coordinates](SignedSplit.lean).
- [Count the fibers of an incidence matrix](FiniteImageIndicators.lean).
- [Add segment offsets when reading nested sequences](SequenceSegments.lean).
- [Decode defaults in finite sequences](SequenceDefaults.lean).
- [Reindex signed sums by mutually inverse maps](SignedReindex.lean).
- [Sum sampled signed columns with repetitions](SignedSampledColumns.lean).
- [Balance signed sums](SignedBalancedSums.lean) and [compute squared norms on disjoint fibers](SignedFiberNorm.lean).
- [Choose the unique bounded witness by quantifier-free induction](BoundedSingleton.lean).
- [Find the least exponent that covers a ratio](BinaryRatio.lean).
- [Pack signed entries in a weighted column](SignedColumnPacking.lean).
- [Reindex a signed sum by bounded injection](SignedInjection.lean) and [cancel uniform repetitions](SignedBlocks.lean).
- [Search a bounded sum](BoundedSumSearch.lean) with `sum_or_wit`. It gives either
  a zero sum or the first nonzero term. Use `wit_of_sum_ne_zero` when the
  sum is already known to be nonzero and `wit_of_sum_one` for permutation rows.
- [Least witness search](BoundedSyntaxSearch.lean) and [minimum scores](BoundedScoreSearch.lean) compile bounded formulas with parameters to primitive-recursive choices.
  [Pair selection](BoundedPairSelection.lean) minimizes along either coordinate while fixing the other parameters.
  [Pair minima](BoundedPairMinima.lean) and [filtered rows](BoundedRowPairs.lean) turn checks at single rows into comparisons between rows.
  Conversely, a [lower bound](BoundedScoreOptimality.lean) certifies a [pair of searches](BoundedPairOptimality.lean). [Exchanging indices](BoundedRowReversal.lean) gives [equivalence with pairwise comparisons](BoundedRowOptimality.lean) and the [equal score criterion](BoundedScoreEquality.lean).
  [Rank transport](FilteredRankTransport.lean) compares positions in lists with different predicates and parameters using inclusions of their prefixes. [Composing filters](FilteredComposition.lean) preserves the count and order when the inner test implies the outer one.
  [Count a finite image complement](FiberComplement.lean) and [sum by the high digit](HighDigitSum.lean).
  [Filtered words](FilteredWordCount.lean) can be counted using separate digit bounds. [Retaining every index](FilteredAll.lean) makes both rank and selection the identity.
  [Bounded height profiles](TerminalSourceHeightWords.lean) use a fixed radix. [Tuples with variable radices](TerminalLiftTuple.lean) support adjacent pairs and a final zero digit.
  [Retention tests](BoundedRetention.lean) reflect a nonzero compiled bit and distinguish positive scaled indices.
  [Filter refinement](BoundedRowFilter.lean) retains exactly those previously active rows satisfying a bounded test.
[Filtered image bounds](FilteredImageBound.lean) compare two counts by an injection defined on retained rows. [Pair two filtered targets](FilteredProductBound.lean) when the projections jointly separate those rows. [Search for a preimage](FilteredPreimage.lean) to decode a retained row. [A decoder](FilteredRetraction.lean) proves the required injectivity. [Products of powers](PowerStaircase.lean) evaluate triangular arrays of digits. [Split the staircase at an odd shift](PowerStaircaseShift.lean). [Gram scaling for natural vectors](NaturalGram.lean) gives [a square sum identity for signed vectors](SignedGram.lean). [Subtract signed sums term by term](SignedSumDifference.lean). [Sum over extensions of a prefix](PrefixSum.lean) and [select a suffix of a given rank](PrefixSelection.lean). [Sum weights determined by the prefix](PrefixWeights.lean), [reindex a filtered sum](FilteredSum.lean) and [double count with signed row weights](SignedIncidence.lean). [Evaluate a single occupied position](SignedDelta.lean) and [eliminate prescribed low digits](PrefixDelta.lean).
[Finite label ranges](LabelRange.lean) give the least positive size admitting every label of a table, including the empty table.

- [Row bounds](RowLabelBounds.lean) and [direction labels](DirectionLabels.lean) give disjoint intervals for bounded pairs in different blocks.
- [Even differences](EvenDifference.lean) and half exponents allow exact squaring of powers. Use `odd_sub` for the even truncated difference `(a + 1) ∸ m` when a is odd and m is even.
- [Exact integer roots](ExactSquare.lean) recover a square from its root. [Weighted sums over positive squares](PositiveSquareSum.lean) and [quadratic smoothing](QuadraticSmoothing.lean) use this equality to isolate square contributions.
- [Exponent order](ExponentOrder.lean) recovers the order of exponents for any base at least two.

- [Reversible specialization](SubstitutionRetraction.lean) reflects derivability when a second substitution provably recovers each variable. This includes two projections of a single code.
- [Finite cases and thresholds](DerivationExistence.lean) combine numeral proofs through a bound with a classical PRA derivation from that bound onward for any retained unary formula.
- [Model criteria for derivability](ModelCriteria.lean) apply to retained sequents. For the universal closure of a quantifier-free formula of any arity, it suffices to check the natural numbers and the assignments with a nonstandard coordinate.
- [Name an element in a countable model](Henkin/Parameter.lean) and [extract a sufficient bound from a directed family](Henkin/Threshold.lean). A statement that holds at every nonstandard value gives a derivation above one standard numeral.
- [Maximal extensions for any theory](MaximalContexts/General.lean) cover both iPRA and classical PRA with Henkin constants. A finite list of assumptions lies in one member of a nonempty chain.
- [Consistent contexts](MaximalContexts/Consistent.lean) admit maximal extensions. [Closure](MaximalContexts/Closure.lean) recovers quantifier-free derivations from all such extensions. [Search](MaximalContexts/Search.lean) and [bounded quantifiers](MaximalContexts/Bounded.lean) give term witnesses at internal bounds.
- [Model truth sets](MaximalContexts/Model.lean) are maximal. At a generator, [term instances](MaximalContexts/Instances.lean) suffice for arbitrary quantifiers.
- [Bounded tests](GeneratedModels/TermInduction.lean) need only term instances at any point of a PRA model. Use `bounded_iff` for one quantifier-free test and `bounded_pair_iff` for a rectangular array of tests. The bounds can be nonstandard.
- [Introduce a bounded term](GeneratedModels/EnterTactic.lean) with `ipra_model_enter gen [i, hi] using [subst_row]`. For a goal in the theory of a generator, this uses the generation proof `gen` to name an arbitrary term `i` and its bound `hi`. List the substitution rules for the body after the guard. The body can contain more quantifiers.
- [Pull a constant factor out of a natural sum](GeneratedModels/SumScale.lean) from equality on all named summands below the bound.
- [Count a bijection between supports](GeneratedModels/SupportBijection.lean) by checking inverse maps only at indices where the bit is one. The two bounds may differ.
- [Add two natural sums](GeneratedModels/SumLinearity.lean) with `sum_add_model` by checking the summands below the bound. The programs may use different parameters.
- [Move the first summand to the end](GeneratedModels/SumRotation.lean) with `sum_rotate_model`. Use `sum_suffix_model` to identify a suffix after any starting position.
- [Compare or rotate the rows of a rectangular sum](GeneratedModels/BoxSumRows.lean) with `box_row_eq`, `box_sum_eq` and `box_sum_rotate` by testing individual entries.
- [Add and scale rectangular totals](GeneratedModels/BoxSumLinearity.lean) with `box_sum_add` and `box_sum_scale` by checking the corresponding identity for each entry.
- [Rotate the rows of an array](GeneratedModels/BoxRotation.lean) with `rotateBox`. Theorem `box_sum_rotateBox` preserves the total for any width.
- [Scale a rectangular sum](GeneratedModels/BoxScale.lean) with `box_sum_scaleBox` and infer the original comparison from a scaled gap of at most H using `le_of_scaled_gap` at scale H + 1.
- [Propagate a difference along one column](GeneratedModels/BoxColumnDifference.lean) with `box_column_difference` by comparing adjacent rows up to the given index.
- [Pad repeated copies of a row](GeneratedModels/BoxPadding.lean) using `padBox_before` and `padBox_after` for the two ranges. Theorem `padBox_tail` reads the row at k + i directly.
- [Sum the padded array](GeneratedModels/BoxPaddingSum.lean) using `box_sum_pad` to keep only the number of repeated rows times the original first row sum.
- [Compare rectangular totals by their first rows](GeneratedModels/BoxFirstWeight.lean) using `box_sum_difference` when the difference down each column is constant.
- [Use a row supported at column zero](GeneratedModels/BoxSingleWeight.lean) with `singleBox_at` and `firstWeight_single` for a positive width.
- [Eliminate a shift below the period](GeneratedModels/BoxPeriodGap.lean) with `zero_of_period_gap` when adding multiples of the period equalizes the totals.
- [Split a difference of arrays into two natural arrays](GeneratedModels/BoxMonus.lean) with `box_monus_at`. Use `box_monus_eq` to preserve equality of totals.
- [Pack an array into one word](GeneratedModels/BoxCode.lean) with `boxCode_lt` for the range and `boxCode_at` for reading back a digit.
- [Code two rectangular arrays together](GeneratedModels/BoxCodePair.lean) with `boxPairCode_lt` for the common bound and `digitBox_read` for recovering an entry from a component word.
- [Read both words and the common seed parameter](GeneratedModels/BoxDigitReader.lean) with `leftDigits_at`, `rightDigits_at` and `boxSeed_at` on the same packed input.
- [Recover both entries of a coded pair](GeneratedModels/BoxPairRead.lean) using `boxPair_read` with a positive radix and bounds on all entries in the rectangle.
- [Sum a rectangle filled with ones](GeneratedModels/BoxFullWeight.lean) with `box_sum_full` to obtain the product of its two dimensions.
- [Sum a weight at a single index or cell](GeneratedModels/BoxCellWeight.lean) using `sum_point_model` for a weighted indicator or `box_sum_cell` for an in-range cell.
- [Choose an index attaining the maximum](GeneratedModels/MaximumAttained.lean) with `maximum_attained` on a nonempty range.
- [Find a largest entry of a nonempty rectangle](GeneratedModels/BoxMaximum.lean) using `box_maximum` with positive row and column counts.
- [Compute a complementary table](GeneratedModels/BoxComplement.lean) with `complementBox` and use `BoxComplement.cell` to read the identity at any in-range pair.
- [Bound an entry by its table sum](GeneratedModels/BoxComplementSum.lean) with `box_cell_le` and compute the total of a complementary table with `BoxComplement.total`.
- [Control both entrywise differences](GeneratedModels/BoxComplementBound.lean) with `box_complement` for tables of equal total. The construction also supplies a cell where the complement vanishes.
- [Read a row-major prefix](GeneratedModels/BoxPrefix.lean) with `cutBox_in` and `cutBox_out`, or recover an entire rectangle with `cutBox_full`.
- [Recover a cell by quotient and remainder](GeneratedModels/BoxCellIndex.lean) with `cellBox_flat` for its indicator and `flat_hit` for the table value.
- [Advance a prefix by one cell](GeneratedModels/BoxPrefixStep.lean) with `cutBox_step`, which adds the cell indicator scaled by `flatEntry`.
- [Track prefix sums with a variable cutoff](GeneratedModels/BoxPrefixParameter.lean) using `packedCut_total`, `cutBox_weight_zero` and `cutBox_weight_succ`.
- [Decode a rectangle or a pair of adjacent positions](GeneratedModels/PairDecoding.lean) with `decode_rectangle` and `decode_pair` at a generated model point.
- [Compare signed sums](GeneratedModels/GeneratedSignedSum.lean) at any model point with `sum_zle_model` by checking all named indices below the length.
- [Compare internal bounds by an injection](GeneratedModels/BoundedInjections.lean) checked on named terms.
- [Bound a quotient by labels](GeneratedModels/ClassSize.lean) that distinguish different classes.
- [Compare class counts](GeneratedModels/ClassCover.lean) by a relation that matches every source row and reflects equivalence.
- [Count an interval covered by a program](GeneratedModels/BoundedSurjections.lean) with `surjection_le`. The first preimage gives an injection back into the source interval.
- [Count pairs in a rectangle](GeneratedModels/RectangleCounting.lean) with `rectangle_injection` or `rectangle_surjection` by testing the map on both indices.
- [Compare two rectangles](GeneratedModels/RectangleEmbedding.lean) with `rectangle_embedding` by proving range bounds on both output coordinates and injectivity of the pair.
- [Count a box of triples](GeneratedModels/BoxCounting.lean) by an injection into an interval or by a map covering the interval.
- [Compare boxes with two common image sizes](GeneratedModels/ImageBoxCounting.lean) by sampling one input per output and cancelling the two positive sizes.
- [Count distinct pairs](GeneratedModels/JointImage.lean) by inclusion of the images of two tables.
- [Bound a graph with an extra point](GeneratedModels/GraphCover.lean) using any table covering both.
- [Reverse the coordinates of a covering table](GeneratedModels/GraphCoverSwap.lean) with `graphCovered_of_swap` while preserving the number of distinct pairs.
- [Obtain the graph cover from two weight estimates](GeneratedModels/GraphWeightBound.lean) at a single cutoff.
- [Compare products over selected rows](GeneratedModels/WeightedSelection.lean) using a common positive denominator.
- [Multiply comparisons of paired factors](GeneratedModels/PairedProductComparison.lean) with two independent parameters and cancel a positive product.
- [Bound the count of one fiber](GeneratedModels/HistogramFiberBound.lean) with `count_of_fiber_dvd`. Require weights at least B on that fiber, B ≥ 2 and a fiber product dividing `B^d`.
- [Compare two fiber counts](GeneratedModels/HistogramFiberInclusion.lean) with `count_le_of_inclusion` by transferring a match at each address in the common prefix.
- [Transfer a product bound to a list with repeated indices](GeneratedModels/HistogramProductMajorant.lean). At most d copies of each index raise the full bound R to R^d.
- [Extend a selected prefix](GeneratedModels/PrefixWeightExtension.lean) to a longer list while preserving its ratio to the denominator.
- [Check a product identity at a model point](GeneratedModels/HistogramProductIdentity.lean) using a bounded index map, matching row values and the counts of preimages.
- [Compare two product ratios through a bounded map](GeneratedModels/MappedRatioComparison.lean) with `mapped_ratio_le`, using positive target denominators, a row inequality and a separate power inequality on each fiber.
- [Bound a selected ratio by a power of another](GeneratedModels/SelectionMultiplicity.lean) with `weight_power_le`. Check sizes on selected sources and cap the full fiber size only at selected targets.
- [Allow an extra position for excluded rows](GeneratedModels/SelectionOverflow.lean) with `Projects.bound`. The map may return N for an unselected source even when the target is empty.
- [Bound the target exponent by the multiplicity](GeneratedModels/SelectionExponentBound.lean) using `Projects.exponent_le` with both estimates at a common cutoff L > A(AB)^d.
- [Recover a selected product from all its lifts](GeneratedModels/RepeatedSelection.lean) using equal sizes and a common count on the selected rows.
- [Transfer both bounds to the selected ratio raised to the common multiplicity](GeneratedModels/RepeatedSelectionBounds.lean) by cancelling the positive source denominator.
- [Determine a single fiber count](GeneratedModels/HistogramFiberEnumeration.lean) by enumerating its source indices without repetitions.
- [Verify repeated selection by listing lifts](GeneratedModels/SelectionLifts.lean) for each selected target. The enumerations must all have the same length.
- [Find a selected row outside two tests](GeneratedModels/WeightedAvoidance.lean) using a strict product comparison or four estimates at one cutoff.
- [Induct on named terms](GeneratedModels/BoundedTermInduction.lean) with a bounded test or [use two indices](GeneratedModels/RowInduction.lean) for a quantifier-free test.
- [Bound the selected product at one cutoff](GeneratedModels/WeightedCutoff.lean) using a mass recurrence and a bound on the sum of charges.
- [Control the change to an inverse product](GeneratedModels/WeightedDamping.lean) by charging each selected row according to its length.
- [Choose a term by a test restricted to a prefix](GeneratedModels/PrefixSelection.lean) while preserving its code.
- [Locate the step at which a fixed condition leaves a stage prefix](GeneratedModels/StoppingStage.lean).
- [Test a prefix for nonzero values](GeneratedModels/FirstZeroTest.lean) by comparing its length with the index returned by bounded search.
- [Keep the first covers](GeneratedModels/FirstCover.lean) using `keep_iff`. A retained address covers itself and has no earlier cover.
- [Read a filtered enumeration](GeneratedModels/OrderedSelection.lean) using `selection_iff` for its range and `selection_strict` for the order of its addresses.
- [Keep the first match for every covered address](GeneratedModels/FirstCoverRange.lean) under transitivity and the rule that a covering address covers itself.
- [Enumerate the first covers](GeneratedModels/FirstCoverEnumeration.lean) with `length` and `entry`. Use `separated` to rule out earlier covers and `Laws.covers` to transfer coverage.
- [Translate a cutoff to the retained list](GeneratedModels/FirstCoverPrefix.lean) using `length_mono` for lengths and `entry_lt_iff` for individual entries.
- [Code a target by its first cover](GeneratedModels/FirstCoverCode.lean) with `Laws.code_spec`. Use `entry_unique` to identify the ranks of two entries covering each other.
- [Build a list of representatives](GeneratedModels/ClassList.lean) from a row program and a comparison test. Theorem `rep_at` reads a retained row and `label_at` unfolds the search for a matching representative.
- [Preserve coverage under selection](GeneratedModels/ClassListCover.lean) with `Cover.covers`. Theorem `Cover.rep_valid` gives domain membership for every retained representative.
- [Read the exact label of a covered value](GeneratedModels/ClassListLookup.lean) by testing the representative at a given index with `Cover.exact_label`. The input can be any value in the domain.
- [Test equivalence by equality of labels](GeneratedModels/ClassListLabels.lean) with `Cover.label_iff`. Use `Cover.into` for the range and `Cover.section_label` to recover the index of a representative.
- [Assign active rows to blocks](GeneratedModels/AssignedBlocks.lean) using `assigned_iff` to test a position and `place` to locate a row whose block fits the bound.
- [Recover a preimage](GeneratedModels/FirstPreimage.lean) by bounded search at a fixed stage. Uniqueness is needed only for the target being recovered.
- [Term induction](GeneratedModels/TermInduction.lean) proves that the [submodel generated by one point](GeneratedModels/TermHull.lean) satisfies PRA. [Restriction to this submodel](GeneratedModels/Restriction.lean) preserves universal guards and nonstandard values of unary terms.
- [Extract a uniform bound](GeneratedModels/UniformBound.lean) from a quantifier-free consequence of a directed family of bounds in all generated models.

- [Prove a model fact](GeneratedModels/Derivations.lean) with `ipra_derive [ha, hb := h i hi]`. This changes the goal to an iPRA sequent and names its two hypotheses `ha` and `hb`. A plain name reuses a membership proof. The expression on the right of `:=` runs in the original context. For an arbitrary maximal consistent theory, append `using hmax`. The underlying [list of assumptions](MaximalContexts/Consistent.lean) is also available as `ipra_uses [ha, h i hi]` for use with `of_derivation` or `close`.
- [Keep model hypotheses as membership statements](GeneratedModels/Membership.lean). For `h : (φ ⟶ ψ) ∈ theory M x`, use `rw [mem_imp_iff] at h` before `ipra_derive [result := h hp]`. For a conjunction use `obtain ⟨left, right⟩ := mem_and_iff.mp h`. Both rules work at any point of the model. To infer the conclusion of a derivation, write `have pair := ipra_fact [h, k := rows i hi] => Prf.andI h k`. This binds each name to its sequent proof inside the term.
- [Compare terms in a maximal context](MaximalContexts/Order.lean) by excluding the reversed weak inequality, even after replacing either term by a provably equal representative.
- [Nonzero sums](GeneratedModels/Summands.lean) have a nonzero summand at a term index. The search works in any pointed PRA model, even if the point does not generate the entire model.
- [Unary integer operations](StandardModel/StandardIntegerReading.lean) compute the floor square root, binary logarithm and signum in the standard model.
- [Halving and parity](StandardModel/StandardArithmeticFunctions.lean) give quotient and remainder at two. The same module reads the unit count as Euler’s totient at every positive modulus.
- [Closed inequalities](StandardModel/StandardClosedOrder.lean) follow by evaluating truncated subtraction at the empty valuation.
- [The initial segment](StandardModel/InitialSegment.lean) embeds standard numerals in every PRA model. A [numeral generator](StandardModel/NumeralGenerators.lean) gives agreement on all formulas.
- [GCD substitution](GcdSubstitution.lean) re-exports [`Gcd.subst_gcd`](../Core/Gcd.lean),
  which distributes a term substitution over both inputs of the Euclidean algorithm.
- [Powers of fixed numerals](NumeralPowers.lean) rewrite a base such as `8` as a power of `2` and scale the exponent.
- [Numeral divisors](NumeralDivisors.lean) splits noncoprimality with a positive numeral into cases on its prime divisors.
- [Numeral parity](NumeralParity.lean) certifies oddness from a numeral or its square using the [remainder calculation](NumeralArithmetic.lean).
- [Permutation tables](PermutationTables.lean) check mutual inverses on a bounded domain for a family of permutations.

- [Read a digit inside a fixed-width block](BlockDigit.lean).
- [Digits of powers](PowerDigit.lean) identifies the single nonzero digit of a power of the radix.
- [Grid digits](GridDigit.lean) and [one-coordinate sums](GridStep.lean) separate [coordinate weights](GridFactors.lean). The [sum over the grid](GridProduct.lean) factors into individual sums, yielding [scaled product bounds](GridTotals.lean).
- [Two-block products](TwoBlockProduct.lean) allow one change of value at a variable cutoff, including empty blocks.
- [Triple indices](TripleIndex.lean) encode a family of square arrays. [Filtered triples](FilteredTriples.lean) compute the retained count, locate triples by rank and recover their coordinates.
- [Bounded key lookup](FiniteKeyLookup.lean) finds a row for each key in the image, allowing duplicates.
- [Test for a key](FiniteKeyMembership.lean) with `contains`. The bit is one exactly when a matching row exists. Use `contains_spec` to certify the row returned by lookup.
- [The first matching index](FiniteKeyFiber.lean) depends only on membership in the chosen fiber.
- [Descend past the first occurrence of the current key](KeyDescent.lean) by moving to the preceding index. Zero stays fixed. The keys visited at positive indices are distinct.
- [Bound the length of the descent](KeyDescentTermination.lean) by S when all keys at positive positions up to the starting index lie below S. The key at zero is unrestricted.
- [Carry a value along a key descent](KeyDescentCarry.lean). The update reads the current value and index with a fixed parameter. The index evolves independently.
- [Filtered lookup](FilteredKeyLookup.lean) chooses a common enabled row for all enabled indices with the same key.
- [Packed row terms](PackedRowTerms.lean) and [key lookup](PackedRowLookup.lean) give a [decoder](PackedRowSelection.lean) for filtered tables with any number of parameters. [Row properties](PackedRowAgreement.lean) hold at the selected index.
- [Decode a pair of terms](FilteredTripleTerms.lean) into its unique row of a filtered array. [Count by a parametrization](FilteredParameters.lean) with inverse on the filtered range.
- [Bound a filtered count by an injection](FilteredInjection.lean) using range and uniqueness only on the retained rows.
- [Pack residue words](ResidueWords.lean) and recover all digits modulo the base, including exact readback on digits already in range. [Combine digit pairs](WordZip.lean) and [reindex](WordZipReindex.lean) the resulting [signed sums](WordZipSum.lean). [Recover both component words](WordZipInverse.lean) from a zipped word.
- [Compare residue lists](ResidueAgreement.lean) at every retained position by equality of the packed words.
- [Digit insertion](RadixInsert.lean) overwrites a position of a bounded word while preserving every other retained digit.
- [Rotate a radix digit](RadixRotation.lean) in [a disjoint union of radix boxes](RadixBlocks.lean) and [repeat each entry of a finite table](RepeatedTables.lean) on a consecutive block.

- [Family composition](FamilyComposition.lean) evaluates one program on every member of an indexed family with separate parameters.
- [Block complements](BlockComplement.lean) compute the remaining multiples of a block size after division with remainder.
- [Single-index sums](SingleIndexSums.lean) select a weighted term (`sum_weight_at`), isolate the only possible nonzero term (`sum_supported_at`), compare a pair of sums that differ there, and evaluate a signed delta sum.
- [Adjacent collapse](AdjacentCollapse.lean) identifies two consecutive indices and compares the powers attached to paired labels.
- [Permutation invariance](RuntimePermutationInvariant.lean) extends a proof for adjacent swaps to every checked permutation word.
- [Prefix counts](RuntimePermutationPrefix.lean) count positions in the first segment before and after applying a checked permutation.
- [Iteration](Iteration.lean) reads the orbit of a two-argument program from a seed and a fixed parameter.
- [Sequence histories](SequenceHistory.lean) allow an update to read all previous entries. [Prefix induction](SequencePrefix.lean) proves agreement through a variable cutoff. [Truncation](SequenceTruncation.lean) represents this agreement by a code equality.
- [Paired words](PairedWords.lean) encode and recover two words of common length, their length and an auxiliary index. [Model bounds](MaximalContexts/WordBounds.lean) cover shorter words. [Sum padding](MaximalContexts/SumPadding.lean) extends a sum in a generated model when its tail vanishes.
- [Power block padding](PowerBlockPadding.lean) places the selected entry last and preserves sums or products by padding with zeros or ones for any positive base.
- [Sequence divisibility](SequenceDivisibility.lean) tests divisibility at every live index.
- [Sequence code bounds](SequenceCaps.lean) show that extending a sequence can only increase its code. A uniform cap on the entries bounds the whole code by a constant sequence of any greater or equal length. Use `packed` for a bound at the original length, `sequence_le_cap` for a longer sequence and `limit_mono` to increase the cap.
- [Sequence bounds](SequenceBounds.lean) bound both pair projections and every decoded entry by the code.
- [Sequence membership](SequenceMembership.lean) uses `selected xs a` for the bit that records whether `a` occurs in `xs`. A match sets the bit even with repeated entries. If `distinct xs` holds, `exact_count` lets you replace the bit by a sum of equality tests, for instance before exchanging two finite sums.
- [Sequence products](SequenceProducts.lean) multiply decoded entries and detect nonzero factors. [Power blocks](PowerBlocks.lean) split blocks of length pʲ into a prefix and a last entry for any positive base.
- [Counting and selecting bits](BitEnumeration.lean) uses a prefix sum to recover the index of each selected position. For arbitrary natural weights, `firstGoodUnit_of_sum_lt` finds a zero at a positive index below `N` if the total weight plus one is less than `N`.
- [Rectangular tables](Table.lean) are sequences of rows. Open `LeanProofs.IPRA.Foundations.Table` to use `table`, `cell`, `table_lookup` and `table_scalar_shape`. The [matrix guide](../Analysis/LinearAlgebra/README.md#how-matrices-are-represented) works through the code of a two-by-two table.
- [Equality of table codes](TableEntries.lean) characterizes agreement on a rectangle. The theorem `coordinate_eq_iff` identifies it with equality of the tables rebuilt at the specified dimensions.
- [Sequence equality](SequenceEntries.lean) compares two generated sequences of the same length. Use `sequence_eq_of_entries` for two constructor applications, `sequence_ext` for named codes with iPRA proofs of how they were built, and `sequence_equal_from_entries` when the index binder is already open. The criterion also works for packed vectors whose entry programs are given by existence proofs.
- If you already have equality of the generating programs at each valid index, [`stack_congr_bounded` and `sequence_congr_bounded`](SequenceComposition.lean) apply directly. [`SequenceEquality.agree`](SequenceEquality.lean) packages this hypothesis as a formula.
- [Extend an index table](SequenceIdentityExtension.lean) by fixing every position beyond its prefix.
- [Stored segments](SequenceSegments.lean) retain their entries under appending and prepending.
- [Weighted counts](WeightedCounts.lean) compute weighted degrees of exponent vectors and their values on sums and single coordinates.
- [Kronecker substitution](KroneckerSubstitution.lean), [degree recovery](KroneckerDegrees.lean) and [single letters](KroneckerLetters.lean) encode exponent vectors as integers and recover their digits under an explicit degree bound. [Coordinate vectors](KroneckerCoordinates.lean) represent single powers and give the digit rule for adding a place value. [Common weights](KroneckerWeights.lean) scale the exponents by a power. [Digit recovery](KroneckerDigits.lean) proves injectivity under coordinate bounds and recovers every index in the radix box. [Decrement](KroneckerDecrement.lean) subtracts an occupied place value and [word predecessors](KroneckerPredecessor.lean) lower the degree by one.
- **Bounded logic and induction:** bounded Boolean reflection (`BoundedReflection`, `BoundedSyntax`, `BoundedSyntaxInduction`), strong induction (`StrongInduction`), bounded descent (`BoundedDescent`, `LeastBoundedWitness`), guarded loops (`GuardedLoop`), and negative translation (`NegativeTranslation`).
- **Signed sums, products, and arithmetic infrastructure:** [`BlockedSum`](BlockedSum.lean), [quotient coordinates](QuotientCoordinates.lean), [least representatives](BoundedClasses.lean), [consecutive class numbers](BoundedClassIndices.lean), [class maps and sections](BoundedClassMaps.lean), [coordinates within classes](BoundedClassRows.lean), [partition a filtered set](FilteredPartition.lean), [compare filtered counts under a surjection](FilteredSurjection.lean), [invert a filtered bijection](FilteredInverse.lean), [opposite residues](OppositeResidues.lean), [integer rounding](SignedRounding.lean), [exact signed ceilings](SignedCeilings.lean), [signed floor/ceil and split gap](SignedFloor.lean), [scaled ceiling and combined rounding](SignedScaledCeiling.lean), [shifted floor comparison](SignedFloorComparison.lean), [natural upper bound on a signed floor](SignedFloorQuotient.lean), [recovering the masked positive mass](SignedFloorMass.lean), [two-precision descent and dyadic harmonic blocks](TwoPrecisionDescent.lean), [signed sums](SignedSums.lean), [accumulated rounding error](SignedWeightedRounding.lean), [linear combinations of signed sums](SignedWeightedSum.lean), [weighted column sums](SignedWeightedColumns.lean), [uniform signed columns](SignedUniformColumns.lean), [a prescribed signed column sum](SignedColumnEntry.lean), [bounds on paired inputs](PairingEnvelope.lean), [a common multiple of two positive lists](PositiveCommonMultiple.lean), [natural values in signed sums](SignedWeightedNatural.lean), [signed sum splitting, point isolation, scaling, and Fubini projections](SignedSumLemmas.lean), `DoubleSumScale`, `ProductPowers`, `InvolutionPairing`, `NumeralPrimes`, and general Chinese Remainder Theorem (`ChineseRemainder`, `CrtGeneral`, `CrtLcm`, `CrtCoprime`).
- **Proof frameworks & compilers:** finite-demand scheduling and backward demand (`BackwardDemand`), FIBER/contract/module calculi (`FiberCompiler`, `TermCompiler`), setoid interpretations (`SetoidInterpretation`), and realizer graphs (`RealizerGraph`).
- **Representation obstructions (metatheorems):** e.g., `UniversalEvaluatorObstruction`, `FiniteUseSignObstruction`.

## Signed coefficients for a list of weights

To extend a prefix by one weight, [`coefficient_old`](WeightedBezoutCoefficients.lean) scales all earlier coefficients by the first Bézout coefficient for the previous gcd and that weight. The last entry is the second Bézout coefficient.

[`bezout_value`](WeightedBezoutRow.lean) computes the weighted sum of the resulting signed row. It equals the gcd of the weights in the prefix, even when all weights vanish.

For a positive unit price K and budget b, [`optimal`](WeightedBezoutMaximum.lean) bounds the signed total by d⌊b/(Kd)⌋ when the gcd d is positive. A scaled Bézout row attains the bound. If all weights vanish or the prefix is empty, the maximum is zero.

## A signed inequality in natural terms

Use [`unit_net_iff`](SignedUnitNet.lean) when the residual is mHX − Y and the archimedean charge is −2U. The natural inequality retains all nine units of U even if mHX is smaller than Y. By `unit_net_of_upper`, an upper bound for X and a lower bound for Y suffice.

The inequality [`unit_net_cut`](SignedUnitNetCut.lean) transfers a bound on two modified sums back to the original sums when their signed difference increases and a separate credit stays fixed.

At a negative threshold, [`scaled_level_credit`](SignedCeilingLevel.lean) retains both the contribution of the threshold and the divisible part of the index after rounding.

For B ≥ 4 and C ≤ 2^d, [`square_reserve`](DyadicSquareReserve.lean) bounds C² times B^(N−d) by B^N when N ≥ d. It also bounds the retained fraction when N ≥ xd and x ≥ 1.

The bound [`scaled_level_deductions`](SignedCeilingDeductions.lean) retains the whole units paid by a second input. The estimate `leastRow_deductions` also preserves the integral part of a fractional deduction.

For r ≤ v, [`repeated_rank_credit`](SignedCeilingRank.lean) bounds a row at dimension v by r copies of a single row, retaining the excess from the index and the two dimension terms before rounding.

## Nearest multiples

[NearestMultiple](NearestMultiple.lean) compares two integer multiples
of a step `D`. An error at most `D/2` gives a minimizer. If one error is
strictly smaller than `D/2`, every such minimizer has the same signed
coefficient. See the [application to a rational mesh](../Analysis/RationalArithmetic/Grids/GaussianRationalGridRounding.lean)
and [rounding to integers](../Analysis/RationalArithmetic/Grids/GaussianRationalNearestInteger.lean).

## Counting an initial segment

For a nonincreasing sequence of zeros and ones,
[`antitone_bool_sum_prefix`](AntitoneBits.lean) proves that its sum `r` is the
cutoff. All entries before `r` are one and all remaining entries are zero.
Bounded search locates the first zero, with the upper bound as the default.
The lemma `sum_of_prefix` splits the sum there. The [Smith decomposition](../Analysis/LinearAlgebra/Local/RationalLocalExceptional.lean)
uses the cutoff to identify the retained columns. The dyadic power weights
use `sum_threshold`, which specializes the same result at a single index.

## Deriving bounded syntax

Import [`Foundations.BoundedInduction`](BoundedInduction.lean) for bounded
induction, decidability and syntax generation. It uses the
[shared substitution lemmas](../Core/InductionSubstitution.lean) without
adding the case-split syntax or the global simplification rules for
integer projections. The [combined import](BoundedInductTactic.lean)
also provides `ipra_cases` and `ipra_induct`.

When a predicate has arguments of type `PTm n`, use
[`ipra_bounded`](BoundedInduction.lean) to construct a bounded syntax tree
and its interpretation proof together. The
[tests](../Checks/BoundedInductTacticTests.lean) include a bounded universal
quantifier and an existential witness.

```lean
ipra_bounded nestedBound (N M) as nestedCode nested_formula
ipra_bounded hasWitness (B) as witnessCode witness_formula

private def combined {n : ℕ} (N M : PTm n) := nestedBound N M ⋏ hasWitness (N + M)
ipra_bounded combined (N M) as combinedCode combined_formula using [nested_formula, witness_formula]
```

The last command defines `combinedCode N M : BFm n` and proves
`formula (combinedCode N M) = combined N M`. The optional `using` list
lets the new tree call existing codes for subformulas. Each supplied
theorem must have the form `formula (code xs) = P xs` with the same
parameters in the same order. For a single decidability proof,
`ipra_bdec` can construct the syntax internally.

For a [compiled bounded formula](BoundedSyntax.lean) `A : BFm n`, let
`xs : Fin n → PTm m` supply its arguments. Both of the following are
derivations in the current iPRA context.

* `bitF_reflection A xs` proves that `app (bitF A) xs` equals one if and
  only if the instantiated formula `(formula A).subst xs` holds.
* `bitF_cases A xs` proves that the same term equals zero or one.

Use these when reasoning about the primitive recursive symbol `bitF A`.
For the term `bit A xs`, the corresponding lemmas are `bounded_reflection`
and `bit_cases`.

For a [strict comparison](ComparisonBits.lean), `lt_bit_spec a b` gives
the bit value and the matching inequality together. In particular,
`ltBit a b` is zero when `b ≤ a`. The theorem `sg_monus_eq_lt_bit`
identifies the same bit with the sign of the truncated difference `b ∸ a`.

For a goal `Γ ⊢[PRAAx] .all P`, use `ipra_binduct_all` when the body
`P` is bounded. Lean reads the invariant from the goal, derives its
bounded code and checks the interpretation. The two subgoals keep the
original substitutions, so a local definition of `P` remains visible.

```lean
example {n : ℕ} {Γ : List (Fm PTm n)} :
    Γ ⊢[PRAAx] .all (var 0 ≐ var 0) := by
  ipra_binduct_all
  · exact .eqRefl _
  · ipra_step [ih]
    exact congrSucc ih
```

For a goal at a particular term `N`, use `ipra_binduct N`. If the
induction step needs the bound `i < N`, use `ipra_binduct_upto N` and
`ipra_step [ih, hi]` to name the induction hypothesis and the bound.

## Subdirectories

| Subdirectory | Files | Focus |
|---|---:|---|
| `Category/` | 3 | Finite categorical density, local Yoneda, and representability (`Density`, `LocalYoneda`, `Representability`). |
| `FiniteObservations/` | 4 | Complex/metric/topological finite-observation objects and uniform minima. |
| `GeneratedModels/` | 108 | [Lift agreement of summands to equality of bounded sums](GeneratedModels/SumEquality.lean). [Combine bounded tests on a common index](GeneratedModels/BoundedConnectives.lean). [Compare scaled sums at a model point](GeneratedModels/ScaledSums.lean). Induction on term values, submodels generated by one point and transfer of truth. |
| `Henkin/` | 2 | Naming a parameter and extracting a uniform threshold. |
| `MaximalContexts/` | 11 | Consistency, closure, bounded search and model truth sets. |
| `ObservationCut/` | 4 | Observation-cut closure, merging, nerve polarity, and path derivations. |
| `StandardModel/` | 14 | [Ceiling logarithms](DyadicGain.lean), [strict binary length](StrictBinaryLength.lean) and their [standard interpretation](StandardModel/StandardBinaryLength.lean). Natural-number semantics and the standard initial segment in PRA models. |
| `Transport/` | 4 | Affine carry, object rewriting, pair bounds, and resonance transport. |

The decoder [`block_index`](VariableBlocks.lean) recovers the original block from its prefix sum plus an in-range slot, even with empty blocks.

The theorem [`read_tag`](VariableBlockTags.lean) recovers the block and slot from an address that keeps a finite prefix contiguous and encodes all later pairs directly.

The theorem [`dot_combination`](SignedDotLinearity.lean) extends a pointwise linear relation between three signed arrays to their dot products with a common array.

The theorem [`dot_action`](SignedSymmetricAction.lean) moves a symmetric integer matrix from one side of a dot product to the other.

The theorem [`dot_remainder`](SignedDotRemainder.lean) reduces a signed dot product to a sum of products of natural digits modulo any positive integer.

The theorem [`divides_at`](SignedRowDivisibility.lean) reads each zero remainder certified by a single test on a signed row.

The theorem [`radius_spec`](SignedRadius.lean) computes the largest absolute entry of a nonempty signed vector and an index attaining it.

The theorem [`action_congr`](SignedRowCongruence.lean) transports equality of integer values through matrix multiplication. The same module treats dot products and row divisibility.

The theorem [`dot_probe_unit`](SignedDotUnit.lean) recovers a chosen entry of a signed vector by pairing with a coded unit vector.

The theorem [`dot_divisible`](SignedDotDivisibility.lean) constructs a quotient for a dot product when every entry of the first vector is divisible by the modulus.

The theorem [`testDiv_of_allDots`](SignedDotProbes.lean) recovers coordinate divisibility from divisibility of the dot products against all coded signed vectors.

## Catalog and ledgers

- [`MODULES.md`](MODULES.md) — detailed module catalog (611 entries).
- [`FIBER-CLAIMS.md`](../../../FIBER-CLAIMS.md) — claim-by-claim audit for the FIBER packet.
- [`FINITE-DEMAND-CLAIMS.md`](../../../FINITE-DEMAND-CLAIMS.md) — claim-by-claim audit for the finite-demand packet.
- [Prefix rules](SequencePrefixRules.lean) collect what every use of agreement through an index needs: it is reflexive, symmetric, transitive and monotone in the index; the two forms with a strict bound; a sequence computed at two lengths.
- [Arrays of images](SequenceImageArray.lean): the relation that the entries of one coded array are the images `inst2 f a x` of the entries of another (`columnImage`, `arrayImage`, read by `array_image_at`), and the array of images as a term (`imageArray`, `image_array_entry`, `array_image_map`).
- [Arrays of images under a composite](SequenceImageCompose.lean): if `g` followed by `f` agrees with `h` on every argument (`composedAs`), mapping an array by `g` and then by `f` gives an array of images under `h` (`array_image_compose`).
- [Ceiling division](CeilingDivision.lean) proves that `ceilDiv G D ≤ t` is equivalent to `G ≤ D * t` for positive `D`. The least multiple of `D` covering `G` is strictly below `G + D`. Rounding up a power of two therefore stays below the next power when `D` is at most the original power.
- [Read a prefix of a mapped row](SequenceImageRows.lean) or compose two array maps through a given intermediate array.
- [Compare two bounded intervals](BoundedSections.lean) using `sectionInto`. Prove the range bound and the return identity together for each direction, then apply `size_of_sections`.
- [Compare interval sizes using term instances](BoundedInverseTerms.lean).
  Derive the range and return properties at each term in the
  original context. Use `card_le_of_terms` for one direction
  and `card_eq_of_terms` for both.
- [Check inverse maps on retained inputs](FilteredRetractionTerms.lean).
  Use `retractsVia_of_terms` to assemble the range, retention
  and inverse implications into a single bounded formula.
- [Compare bounded sums at terms in the original context](BoundedSumTerms.lean).
  Use `sum_congr_of_terms` to replace the summand and
  `sum_cut_of_terms` to discard a zero suffix.
- [Bound the size of a filtered interval](FilteredRankBound.lean).
  Apply `rank_cap` to any test program with any parameter.
- [Classify indices by a bounded family of keys](BoundedClassKeys.lean).
  Two indices belong to the same class exactly when every key agrees.
- [Bounded inverse and cardinality](BoundedInverse.lean) proves via `Core/Pigeonhole` that every bounded injection on `[0, N)` has a primitive-recursive preimage (`bounded_preimage_spec`), every left inverse on `[0, N)` to a self-map of `[0, N)` maps `[0, N)` into `[0, N)` and is a right inverse (`bounded_right_of_left_inv`), and mutually left-inverse maps between `[0, M)` and `[0, N)` force `M = N` (`bounded_injection_le`, `bounded_bijection_card_eq`).
- [Signed price accounting and tariff selection](SignedPriceAccounting.lean) embeds strict signed order trichotomy and positive multiplier cancellation (`zlt`, `zle_or_zlt`, `zle_cancel_pos_left`, `zle_cancel_pos_right`), determinant basis-change fee invariance (`fee_invariance`, `change_of_basis`, `stack_fee_invariance`, `principal_accounting_fee_invariance`), stack-fee and mesh accounting (`principal_of_stack`, `bound_of_minor`, `fee_mono`, `optimal_stack`, `scalar_eleven`, `net_of_split`), and filtered tariff selection (`filtered_mono`, `filtered_quotient`, `defect_nonneg`, `tariff_le`) in `Prf PRAAx`.
- [Unsplit net budget, interval enclosures, and defect budget](SignedNetBudget.lean) embeds arbitrary-arity unsplit net budget and enclosure slack tests (`original_netT_iff_maximum`, `original_net_iff_maximum`, `archMaximumT_enclosure_bounds`, `original_net_of_enclosure_maximum`, `enclosure_slack_refinement_terminates`), normalized signed-coefficient interval-sum bounds (`znorm`, `normZB`, `signed_interval_sum_bounds`), the half-unit unsplit-vs-split acceptance separation (`split_witnesses_upper_bound`, `half_unit_unsplit_accepts_split_rejects`), and the cleared schedule defect budget and falsification test (`optimal_row_eq_valuation_plus_defect`, `stack_fee_eq_valuation_plus_defect`, `weighted_defect_sum_decomposition`, `defect_budget_iff_originalNet`, `defect_lower_bound_falsifies_schedule`) in `Prf PRAAx`.
- [Menu survivor cascade, general split-witness dichotomy, and joint-gain budget](MenuSurvivorAndSplitBudget.lean) embeds bounded menu union-bound and sequential conditioned survivor search (`menu_survivor_count_zero_stage`, `menu_stage_survivor_step`, `menu_survivor_passes_all`, `sequential_menu_survivor_cascade`, `bounded_menu_survivor_of_failure_sum_lt`), full general-`E` Proposition `fr:prop:split` and exact `0`/`1` split-vs-unsplit gap dichotomy (`zfloor_iterated`, `zfloor_scale_common`, `zceil_scale_common`, `split_witnesses_necessary_general`, `split_witnesses_sufficient_general`, `split_vs_unsplit_exact_dichotomy`), and exact weighted joint-gain cancellation and three-budget `originalNet` bridge (`gainFreeStackTerm_eq_stackFee_add_gain`, `joint_gain_weighted_cancellation_eq`, `originalNet_of_joint_gain_budgets`) in `Prf PRAAx`.
- [Signed floor block-price bounds](SignedFloorBlockPriceBounds.lean) proves `zfloor_mono`, `zfloor_add_mul`, `short_floor_rate_fit`, and congruence/monotonicity/upper/lower/balanced/absorbed bounds for `signedBlockPrice e v r W Z N β` (`11` theorems, zero `Analysis/` or `AnalyticNumberTheory/` imports).
- [Mesh-scale transfer and level-slack elimination](MeshScaleTransferAndElimination.lean) extracts and generalizes `TerminalRateClassTransfer` and `TerminalRateClassChange` to arbitrary arity `n` and error multiplier `k_err` (`mesh_scale_transfer_{forward,reverse,iff,three_iff}`, `scalar_{near_bound,ten_loss}_of_mesh_price`, `level_slack_base_log_elimination`, `class_upper_of_scalar_near_bound`; `8` theorems, zero `Analysis/` or `AnalyticNumberTheory/` imports).
- [Signed volume comparisons, completion budgets, and class-one charge settlement](SignedVolumeAndCompletionBudgets.lean) extracts and generalizes `TerminalSignedComparison`, `TerminalLongFormBudget`, `TerminalRateClassNecessary.charges`, and `TerminalRateClassScalar.{fraction,settle,cutoff_of_scalar}` to arbitrary arity `n` (`retained_volume_comparison`, `original_rank_budget`, `rank_five_six_of_ten_eleven`, `main_signed_volume_{inequality,from_original_rank}`, `completion_budget`, `lower_volume_of_height_and_index`, `rank_fraction_32_33`, `settle_class_charges`, `ten_loss_of_three_halves`; `10` theorems, zero `Analysis/` or `AnalyticNumberTheory/` imports).
- [Height budgets, volume cancellation, mesh-price credits, and cubic fee settlement](HeightBudgetsAndVolumeCancellation.lean) extracts and generalizes `TerminalLocalHeight.Budget`, `TerminalRateBudget`, `TerminalCompletionNormHeight`, `TerminalRateVolumeCancellation`, `TerminalRateDiagramSurplus`, `TerminalRate{Arch,Direction,Chain}Credit`, and `TerminalRateVolumeFees` to arbitrary arity `n` (15 theorems, zero `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, `[propext, Quot.sound]`).
- [Volume diagram covolume transfers and Hecke denominator reserves](VolumeDiagramAndHeckeReserve.lean) extracts and generalizes `TerminalRateVolumeForms.auxiliary`, `TerminalRateVolumeDiagram.{convert,extend,without_projection}`, `TerminalCorrectedPrice.adjust`, and `TerminalRateHeckeBudget.{rank_bounds,small,arch_paid,paid}` to arbitrary arity `n` (10 theorems, zero `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports; 9/10 `[propext, Quot.sound]`, `hecke_rank_bounds` `[propext, Classical.choice, Quot.sound]`).
- [Projection allowances, scaled gain settlement, and gain targets](ProjectionAllowanceAndGainSettlement.lean) extracts and generalizes `TerminalRateProjectionAllowance`, `TerminalSourceTarget.settle`, `TerminalSourceCredit.cleared`, `TerminalGainPrice.target`, and `TerminalCorrectedPrice.adjust` to arbitrary arity `n` (8 theorems, zero `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports; 6/8 `[propext, Quot.sound]`, 2/8 `[propext, Classical.choice, Quot.sound]`).
- [Cubic scale volume reductions, column reserves, and fee bounds](CubicScaleReservesAndFeeReductions.lean) extracts and generalizes `TerminalRateCubicScale.{cube_eq,fourth_eq,cubic,column_reserve,tight_and_round,jet_fee}` to arbitrary arity `n` (`cube_eq`, `fourth_eq`, `cubic_volume_scale`, `column_reserve_of_cubic_scale`, `tight_and_round_fees_of_cubic_scale`, `jet_fee_of_tight_fee`, `all_cubic_scale_fees_and_column_reserve`; 7 theorems, zero `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, 7/7 `[propext, Quot.sound]`).
- [Corrected norm rate bounds, power distribution, and padded height splits](CorrectedNormRateBounds.lean) extracts and generalizes `TerminalCorrectedGramUnitBounds`, `TerminalGeneratorSharedGrid.gram_positive`, `TerminalLatticeSample.denominator_positive`, `TerminalCorrectedSamples.distribute`, and padded archimedean splitting to arbitrary arity `n` (`targetAt_nonneg`, `targetCharge_nonneg`, `gramRate_denom_pos`, `pw_triple_distribute`, `signedArchimedean_weaken_bound`, `padded_arch_eq_add_one`, `padded_arch_split`; 7 theorems, zero `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports; 5/7 `[propext, Quot.sound]`, 2/7 `[propext, Classical.choice, Quot.sound]`).
- [Dyadic grid mesh and shared triple-schedule bounds](GridScheduleAndSlackBounds.lean) extracts and generalizes `TerminalGeneratorStage.budget`, `TerminalGeneratorNorm.{large,enough}`, and `TerminalGeneratorSharedGrid.scheduled` to arbitrary arity `n` (`mesh_ge_budget`, `mesh_ge_unit`, `mesh_pos`, `mesh_budget_pair`, `mesh_mono_budget`, `shared_triple_budget`, `shared_triple_clock`; 7 theorems, zero `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, 7/7 `[propext, Quot.sound]`).
- [Bézout schedule, coprime budget, and separation-denominator bounds](BezoutScheduleAndSeparationBounds.lean) extracts and generalizes `TerminalCorrectedSamples.bezout` index identity and `TerminalCrossCoprime.{positive,enough}` to arbitrary arity `n` (`succ_pred_of_one_le`, `coprime_budget_pos`, `coprime_enough_of_pow`, `separable_budget_split`, `mesh_covers_pair`, `mesh_covers_pair_pos`, `coprime_margin_mono`; 7 theorems, zero `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports; 6/7 `[propext, Quot.sound]`, 1/7 `[propext, Classical.choice, Quot.sound]`).
- [Single-query slack, tolerance scaling, and height payment monotonicity](SingleQuerySlackAndRankBounds.lean) collects pure `Foundations/` helpers for the single-query root-product/determinant bridge and row-Gram metric chaining at arbitrary arity `n` (`slack_succ_eq_add_one`, `le_strip_outer_zeros`, `triple_pos_mul`, `root_tolerance_scale_le`, `single_cap_pay_mono`, `gram_row_block_pos`, `signedArchimedean_pow_pos`; 7 theorems, zero `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports; 6/7 `[propext, Quot.sound]`, 1/7 `[propext, Classical.choice, Quot.sound]`).
- [Stacked row block indexing and Gram-rate amount bounds](StackedRowBlockIndexing.lean) collects pure `Foundations/` indexing identities for stacked row blocks and monotonicity/positivity bounds for paired Gram-rate product amounts at arbitrary arity `n` (`block_row_index_lt`, `block_row_div_mod`, `unit_row_index`, `unit_block_mul`, `gram_amount_pos`, `gram_amount_mono`, `stage_base_allowance_le`; 7 theorems, zero `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports; 4/7 `[propext, Quot.sound]`, 3/7 `[propext, Classical.choice, Quot.sound]`).
- [Power-remainder payment budgets and quantitative lower-floor arithmetic](PowerRemainderAndFloorBudgets.lean) collects pure `Foundations/` payment, allowance-splitting, and floor-margin bounds for modular power-remainder cell tests and sample-floor nonvanishing at arbitrary arity `n` (`strict_remainder_paid`, `strict_allowance_split`, `strict_cost_room_mono`, `double_floor_lt_den`, `query_margin_split`, `floor_product_den_pos`, `floor_mul_two_le`; 7 theorems, zero `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports; 6/7 `[propext, Quot.sound]`, 1/7 `[propext, Classical.choice, Quot.sound]`).
- [Column Hadamard cap positivity, cleared-denominator bounds, and monotonicity](ColumnHadamardCapBudgets.lean) collects pure `Foundations/` squared-denominator positivity, cleared-ratio Hadamard price identities, and paired strict-allowance splitting bounds at arbitrary arity `n` (`sq_pos`, `sq_mul_one_pos`, `sq_pow_pos`, `column_cap_cleared_le`, `hadamard_power_cleared_le`, `strict_allowance_pair_rooms`, `column_cap_mono`).
- [Reserve clock offsets, exception cutoffs, and product positivity](ReserveClockAndExceptionBounds.lean) collects pure `Foundations/` reserve-sum positivity, clock monotonicity, exception-range inclusion, triple-product positivity, and charge reserve bounds at arbitrary arity `n` (`reserve_sum_pos`, `reserve_clock_ge`, `lt_add_succ_of_lt`, `lt_add_succ_of_le`, `triple_pos`, `nonneg_zero_zt`, `charge_reserve_le`).
- [Short-column shift monotonicity and zero-exponent budgets](ShortColumnShiftBudgets.lean) collects pure `Foundations/` sign-flip, zero-exponent, shift-monotonicity, and unit-multiplication helpers at arbitrary arity `n` (6 theorems, `0` `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, `[propext, Quot.sound]`).
- [Prescribed prime-power-product valuation and ratio budgets](PrescribedProductBudgets.lean) collects pure `Foundations/` sign-flip and cleared ratio-inequality helpers at arbitrary arity `n`: `zle_neg_mul_of_eq`, `zle_neg_one_neg_self`, `zle_neg_mul_neg_of_le`, `le_mul_comm_left`, `le_unit_ratio_of_le`, and `le_ratio_scale_right` (6 theorems, `0` `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, `[propext, Quot.sound]`).
- [Mixed right-changed column valuation budgets](MixedColumnValuationBudgets.lean) collects pure `Foundations/` helpers for negated signed exponents, doubled polynomial degrees, and rank-shifted valuation bounds at arbitrary arity `n`: `zle_neg_self_add`, `zt_neg_neg_eq`, `zle_neg_le_neg`, `zt_eq_zero_of_neg_eq_zero`, `le_add_double_of_le`, and `zle_rank_shift_mono` (6 theorems, `0` `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, `[propext, Quot.sound]`).
- [Degree-compression inequality budgets](CompressedDegreeBudgets.lean) collects pure `Foundations/` helpers for Horner degree compression bounds at arbitrary arity `n`: `le_succ_pred_of_one_le`, `le_succ_of_le_self`, `le_double_left`, `le_one_succ`, `zle_scale_shift_of_le`, and `le_pred_lt_of_one_le` (6 theorems, `0` `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, `[propext, Quot.sound]`).
- [Prefix-shift and frame-slice valuation budgets](PrefixShiftAndFrameBudgets.lean) collects pure `Foundations/` helpers for splitting signed valuation shifts across diagonal-prefix scaling and weakening degree bounds at arbitrary arity `n`: `zt_sub_add_cancel`, `zt_add_sub_cancel`, `zle_sub_of_le_add`, `zle_add_of_sub_le`, `zle_rank_shift_split`, and `le_succ_of_le` (6 theorems, `0` `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, `[propext, Quot.sound]`).
- [Diagonal-split and correction valuation budgets](DiagonalSplitAndCorrectionBudgets.lean) collects pure `Foundations/` helpers for nonnegative shift ordering and column-range transitivity at arbitrary arity `n`: `zle_zero_ofNat`, `zle_neg_of_zero_le`, `zle_sub_le_of_zero_le`, `le_trans_three`, `one_le_of_one_le_le`, and `zle_nonneg_add` (6 theorems, `0` `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, `[propext, Quot.sound]`).
- [Split-buffer and frame-product valuation budgets](SplitBufferAndFrameProductBudgets.lean) collects pure `Foundations/` complementary cancellation helpers at arbitrary arity `n`: `zt_neg_zero`, `zt_add_neg_cancel`, `zt_neg_add_cancel`, `zle_neg_add_of_le`, `zle_add_of_le_sub`, and `zle_zero_of_eq_zero` (6 theorems, `0` `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, `[propext, Quot.sound]`).
- [Frame-selection valuation-splitting budgets](FrameSelectionWeightBudgets.lean) collects pure `Foundations/` valuation-splitting helpers at arbitrary arity `n`: `zt_add_sub_left_cancel`, `zt_add_neg_sub_cancel`, `zt_sub_self_zero`, `zt_neg_sub_eq_sub_neg`, `le_add_monus_right`, and `zle_split_add_of_le` (6 theorems, `0` `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, `[propext, Quot.sound]`).
- [Scaled right-change and split-auxiliary valuation budgets](ScaledChangeAndSplitAuxBudgets.lean) collects pure `Foundations/` cancellation helpers at arbitrary arity `n`: `zt_neg_sub_neg_sub_cancel`, `zt_add_sub_comm_cancel`, `zt_sub_zero_eq`, `zt_zero_sub_eq_neg`, `zle_sub_of_add_le_comm`, and `zle_of_eq_and_le` (6 theorems, `0` `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, `[propext, Quot.sound]`).
- [Product-ratio and monic-extension scalar valuation budgets](ProductRatioAndMonicScalarBudgets.lean) collects pure `Foundations/` helpers for negated scaled valuation bounds, three-step `zle` chaining, and triple-product positivity (Wave 45, 6 theorems, `[propext, Quot.sound]`).
- [Monic-norm finite-place valuation budgets](MonicNormPlaceBudgets.lean) collects pure `Foundations/` helpers for transporting negated scaled valuations across equalities and residue-degree multiplications (Wave 46, 6 theorems, `[propext, Quot.sound]`).
- [Addressed-dictionary and split-tail valuation budgets](AddressedDictionaryBudgets.lean) collects pure `Foundations/` helpers for binary-dictionary and prefix-content addressed polynomial table valuation budgets (Wave 47, 6 theorems, `[propext, Quot.sound]`).
- [Short/long split-rank valuation budgets](ShortLongSplitRankBudgets.lean) collects pure `Foundations/` helpers for direct short/long split-rank Gram valuation budgets (Wave 48, 6 theorems, `[propext, Quot.sound]`).
- [Balanced-profile, split-diagonal, and relative-norm valuation budgets](BalancedSplitProfileBudgets.lean) collects pure `Foundations/` helpers for negated scaled valuation bounds across balanced profiles, split-diagonal valuations, relative-norm lower bounds, and quotient-norm differences (Wave 49, 6 theorems, `[propext, Quot.sound]`).
- [Computed-radius archimedean, power-basis, and two-sided index budgets](ComputedRadiusAndBasisIndexBudgets.lean) collects pure `Foundations/` helpers for lifting computed-radius archimedean bounds and combining power-basis, index-loss, and two-sided index valuation bounds (Wave 50, 6 theorems, `[propext, Quot.sound]`).
- [Exact embedding cap, flat-norm, and convolution valuation budgets](ExactEmbeddingCapBudgets.lean) collects pure `Foundations/` helpers for transporting exact embedding-cap ratio bounds and combining additive valuation bounds (Wave 51, 6 theorems, `[propext, Quot.sound]`).
- [Scaled-family normalization, restored product, and monic quotient budgets](ScaledFamilyAndQuotientBudgets.lean) collects pure `Foundations/` helpers for transporting unit-normalized packed family caps, restored dyadic product valuations, and monic quotient weights (Wave 52, 6 theorems, `[propext, Quot.sound]`).
- [Dyadic factor-cap, polynomial dual recovery, and local norm lower-bound budgets](DyadicCapAndDualRecoveryBudgets.lean) collects pure `Foundations/` helpers for combining dyadic unit-normalized factor caps with cross-multiplied ratios and monic norm lower bounds (Wave 53, 6 theorems, `[propext, Quot.sound]`).
- [Automatic dyadic-root and finite-part log-price budgets](AutoDyadicRootAndFinitePartBudgets.lean) collects pure `Foundations/` signed-budget helpers for automatic dyadic-root prices, finite-part log-price bounds, and negated product sums (Wave 54, 6 theorems, `[propext, Quot.sound]`).
- [Family-places and quadratic-domain valuation budgets](FamilyPlacesAndQuadraticDomainBudgets.lean) collects pure `Foundations/` helpers for rescaled cleared-valuation sums, nonnegative monic-lattice valuations, and scaled degree/bound products (Wave 55, 6 theorems, `[propext, Quot.sound]`).
- [Cross-field normalized product, finite-part row, and cyclic logarithm budgets](NormalizedProductAndCyclicLogBudgets.lean) collects pure `Foundations/` helpers for cross-multiplied product ratios, cyclic/power-majorant logarithm bounds, and weighted finite-part row shifts (Wave 56, 6 theorems, `[propext, Quot.sound]`).
- [Logarithm sign, common-term cancellation, shifted-floor, and box budgets](LogSignCancellationAndBoxBudgets.lean) collects pure `Foundations/` helpers for log-sign nonpositivity, common-term cancellation, shifted-floor comparisons, box-rate sandwiches, and budget slack transitivity (Wave 57, 6 theorems, `[propext, Quot.sound]`).
- [Approximate-norm and companion-matrix budgets](ApproxNormAndCompanionBudgets.lean) collects pure `Foundations/` helpers for triangle-radius cross bounds, unit-product denominators, reciprocal-pair valuation bounds, and error-slack cross inequalities (`[propext, Quot.sound]`, `grh=0`, `anal=0`).
- [Characteristic-polynomial and evaluation-residual budgets](CharacteristicAndResidualBudgets.lean) collects pure `Foundations/` helpers for denominator products, residual cross alignment, error/pairing slack weakening, bilinear monotonicity, and signed subtraction transfer (`[propext, Quot.sound]`, `grh=0`, `anal=0`).
- [Dyadic-logarithm and rounded-prime-rate budgets](DyadicLogAndRoundedRateBudgets.lean) collects pure `Foundations/` helpers for triple denominator positivity, factor-four scaling, precision guard scaling, and signed rounded-pair nonpositivity transfer (`[propext, Quot.sound]`, `grh=0`, `anal=0`).
- [Clipped-valuation and cyclotomic-average charge guards](ClippedValuationAndAverageBudgets.lean) collects pure `Foundations/` helpers for degree, cap, denominator, and factor charge guards (`lt_charge_guard_of_deg_le`, `lt_charge_guard_of_cap_le`, `one_le_of_two_le`, `lt_charge_guard_of_le`, `one_le_charge_factor`, `lt_charge_guard_of_denom_le`).
- [Cyclotomic-line and matrix-Horner arithmetic budgets](CyclotomicLineAndHornerBudgets.lean) collects pure `Foundations/` helpers for three-step transitivity, strict-upper-bound chaining, pairwise `2 ≤ N` weakening, quadrupling precision guards, interval widening, and positivity propagation.
- [Beta-kernel and series arithmetic budgets](BetaKernelAndSeriesBudgets.lean) collects pure `Foundations/` cross-bound and denominator-positivity helpers in `norm_from_distance` factor order (`le_harmonic_prefix_cross`, `le_recip_square_prefix_cross`, `le_harmonic_prefix_slack`, `one_le_mul_three_pos`, `one_le_mul_pair_pos`, `le_beta_remainder_slack`).
- [Right-half-plane logarithm and Mercator arithmetic budgets](RightHalfPlaneAndMercatorBudgets.lean) collects pure `Foundations/` helpers for compact right-half-plane and half-disk cross-bound normalization, factorial-power and radius slack, right-one positivity, and relative-step `4 * H ≤ A` monotonicity.
- [Weighted shift and constant-factor valuation budgets](WeightedShiftAndConstantBudgets.lean) collects pure `Foundations/` add-succ bounds, nonneg-scaled negative-product monotonicity, and zero column-shift cost helpers at arbitrary arity `n` (6 theorems, `0` `Analysis/`/`AnalyticNumberTheory/`/`GRH/` imports, `[propext, Quot.sound]`).
- [Factorized valuation budgets and product bounds](FactorizedValuationBudgets.lean) combines three signed valuation estimates, reassociates exponents, and derives p < N + AB + 1 from p ≤ AB.
- [Power commutation, zero-slack cleared bounds, and unit-power helpers](PowerCommutationAndZeroSlack.lean) collects pure `Foundations/` exponent-commutation identities, zero-slack cleared fraction inequalities, unit-base power simplification, and paired power denominator positivity at arbitrary arity `n` (`pw_comm`, `zero_slack_cleared_le`, `zero_slack_den_pos`, `pw_one_base`, `le_mul_one_of_le`, `unit_power_cleared_le`, `pw_den_pos_pair`).
