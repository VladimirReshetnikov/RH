# From the Lean proof of RH to a derivation in iPRA

Back to [`pra/docs/reports/README.md`](../README.md). See the [follow-up report](../rh_ipra_frontier/README.md) for the Fourier obstruction, the coefficient extension and the CM map construction.

**PDF:** [`rh_ipra_last_mile.pdf`](rh_ipra_last_mile.pdf) | **Source:** [`rh_ipra_last_mile.tex`](rh_ipra_last_mile.tex)

A source review with proposed proofs, written by OpenAI Codex on 13 December 2026 and pinned to commit `3e8473d9eeee` (main audit at 20:12 Pacific; one section follows nine further commits to `ec9cf13532`, 20:32). It traces the connection between the reference Lean proof of Mathlib's `RiemannHypothesis` under [`grh/Lean/grh`](../../../../grh/Lean/grh/README.md) and the target `Prf PRAAx [] RiemannIPRA.RH`, and proposes how to close the distance.

**It contains no derivation of the target.** Its own scope statement: the uniform CM identities, the orbit bounds and the joint height estimate remain research obligations.

## What it says

- **The logical gap** is the validity of the RH inequality at nonstandard elements of countable models. It starts from the two characterisations in the library, `OrdinaryHypothesisDerivability.derivable_iff_riemannHypothesis` and `OrdinaryDominantDerivability.derivable_iff_dominant_queries`.
- **The recommended target** is a pair of proofs of `localNorms`, closed by `OrdinaryInvolutionBounded.rh_of_local_norms`: at each of the two queries one nonzero rational norm, controlled at every required prime and at infinity. Section 4 gives the arguments in binding order and the exact signed inequalities.
- **A primewise determinant bound** (Section 5): a stack of rows from several allowed twists bounds the valuation of the Gram determinant; filtering the rows by the integrality of the auxiliary columns makes the optimised cost monotone when rows are added. It gives the signed row to supply and a test for the global budget.
- **Series layout** (Section 6): prefixing an exponent word by its total degree turns the one-variable series theorem into a multivariate truncation rule with the two required cutoffs.
- **The theta coefficient identity, the carry matrix and the global family** (Sections 7 to 9): what is still missing from the CM input, a coordinate version when the jet is not scalar, the tariff test for the selector, a rank theorem from two scalar orbit estimates, and an exact slack test.
- **An implementation order** (Section 10) in nine items. The report calls items 1 and 2 finite identities with specified proofs, item 9 short once the rest is available, and items 3 to 8 substantive mathematics.

## Layout

| Path | Contents |
|---|---|
| `rh_ipra_last_mile.tex`, `rh_ipra_last_mile.pdf` | The report (XeLaTeX, single file). |
| `lean/Accounting.lean`, `lean/Selection.lean`, `lean/Packing.lean` | Standalone checks over Lean's integers and naturals. They import only `Std` and do not import the embedded calculus. |
| `lean/checks.txt` | The 18 axiom reports of those files. |
| `outlines/Integration.lean`, `outlines/WordRead.lean` | Proposed code written against the project. The report states that neither was elaborated. |

The report also refers to an `audit/` directory and to `tests/verify.py` and `tests/worked.py`; these are not in this directory.

## What was reproduced here

On 13 December 2026 the three files under `lean/` were elaborated with the repository's toolchain (Lean 4.32.0). Each elaborates without error, and the 18 axiom reports agree with `lean/checks.txt` name by name: only `propext`, `Classical.choice` and `Quot.sound` occur. The two arithmetic implications of item 2 were also derived in iPRA against verbatim copies of `principalBound` and `originalNet`; that was superseded within minutes by the modules listed below and was not committed.

On 14 December 2026 the general-purpose modules behind items 1 and 2 were compiled here at commit `cc5da64ff`, after the 50 modules they needed had been compiled in dependency order, so that every compiled module of each closure was newer than the last commit to its source and newer than every module it imports. They are thirteen modules under `Algebra/FiniteSeries` (`Monomial`, `MonomialProduct`, `MonomialShift`, `OccurrenceList`, `OccurrenceProduct`, `OccurrencePairs`, `OccurrenceCount`, `OccurrenceScale`, `CartesianSums`, `WordExpansion`, `WordGrid`, `WordRows`, `WordOccurrences`) and the eleven modules named `Rational...` under `Analysis/LinearAlgebra/Determinants`. All 24 compile without warnings; their 65 axiom reports name only `propext`, `Classical.choice` and `Quot.sound`. The modules of items 1 and 2 under `GRH/Completion` were not compiled here. A build from source of everything beneath `OrdinaryQueryCeilings` was started by another session at `1c49db41b`; the head of [the RH section of the ledger](../../../Derivations/GRH-CLAIMS.md#the-rh-milestone) records it.

## What the repository has implemented since

State at commit `f2e8d181b` (13 December 2026, 21:00), seventeen minutes after this report was committed: 32 modules had been added. The descriptions are those of the module headers; none of these modules was compiled for this note.

| Item of Section 10 | Modules added since | State |
|---|---|---|
| 1. `ThetaWordRead` | `Algebra/FiniteSeries`: `Monomial`, `MonomialProduct`, `MonomialShift`, `OccurrenceList`, `OccurrenceProduct`, `OccurrencePairs`, `OccurrenceCount`, `OccurrenceScale`, `CartesianSums`, `WordExpansion`, `WordGrid`, `WordRows`, `WordOccurrences`. `GRH/Completion`: `TerminalNullCouplingThetaWordRead` (`word_transfer_read`), `TerminalNullCouplingThetaComparisonJet` (`comparison_of_jet`), `TerminalNullCouplingThetaGridExpansion` and four `TerminalNullCouplingThetaFrequency*` modules. | In progress. The read theorem and the reduction of the comparison to the original jet exist; the identification with the actual CM jet (item 6) does not. |
| 2. `PrincipalStack` | `TerminalDeterminantPrincipalStack` (`stackFee`, `principal_of_stack`, `net_of_split`); `Analysis/LinearAlgebra/Determinants`: `RationalDeterminantPrimeFloor` (`two_sided_floor`), `RationalDeterminantGramFloor`, `RationalDeterminantGramMatrix` (`gram_matrix_floor`); `TerminalDeterminantGramStack` (`gram_row_le_stack`), `TerminalDeterminantValuationRow`, `TerminalDeterminantValuationPrice`, `TerminalDeterminantValuationNet` (`principal_net_of_stacks`), `TerminalDeterminantValuationModels`, `TerminalDeterminantGramModels`. | Done as specified, and taken two steps further. `OrdinaryQueryValuationNorms.rh_of_valuation_norms` computes the signed row from the proposed norm, so the per-prime inequality of `localNorms` is no longer a hypothesis. `OrdinaryQueryGramNorms.rh_of_gram_norms` takes the norm to be the determinant of one rational Gram matrix and replaces the net inequality by four separate estimates. |
| 3 to 8 | None. | Open. These are the constructions and estimates the report calls substantive. |
| 9. `OrdinaryRealization` | None. | Waits on 3 to 8. |

After `rh_of_gram_norms`, what a proof at each query has to supply in each generated model is: a positive scale; a metric and a completed basis whose determinants are nonzero, the norm being the determinant of their Gram matrix; the rank fraction; the archimedean bound for that determinant (`under`); and the four estimates of `TerminalDeterminantValuationNet.stackEstimates`. Those four are: stacks at each prime that bound the valuation row of the determinant by one common upper row, a bound for the archimedean term, a bound for the weighted sum of the upper row at the price computed from the exact valuation row, and the room and period inequalities that close the budget.

## Further results at `6f245b76e`

The [ordered power calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaGridFrequency.lean)
now gives the source frequency table for each retained pair of words.
The empty product gives the unit and each over-degree pair contributes
zero. [`word_transfer_read`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaWordRead.lean)
compares the normalized coordinates before and after correction.
The [comparison theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaComparisonJet.lean)
still takes `exponentialRead` as a hypothesis. Item 1 requires summing the
weighted powers and prefactor against the original tag box. This finite
identity is separate from item 6, which must identify the original CM jet.

The [Gram criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGramNorms.lean)
uses one metric and one completed basis per query. The
[local matrix calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantGramModels.lean)
allows independent choices of integral transforms at each prime. The
[global estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantValuationNet.lean)
requires a common upper row evaluated at the exact valuation price.
The two applications of `gramNorms` in `rh_of_gram_norms` remain open.

## Progress through `1f44c895b`

**Items 1 and 2 have their finite proofs.** For item 1,
[`word_exponential_read`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaExponentialRead.lean)
proves `exponentialRead` in a generated model for arbitrary stored
tables under the prime, routing and arithmetic bounds. Each ordered
choice retains its multiplicity. The [pointwise calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaWeightedTag.lean)
matches a decoded summand before the four sums are taken. The three
outer ranges can be extended to their stored lengths because the
[omitted terms vanish](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaBoxTail.lean).
[`comparison_of_original_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaOriginalJet.lean)
uses the result on the corrected table. Item 6 still has to produce
the uncorrected jet and prove its integrality and coordinate identities.

Run `python3 tests/word_read.py` from this directory to compare exact
ordered expansion with modular convolution in the two-variable example
from section 10. The [test](tests/word_read.py) checks the decoded
arithmetic with zero residual and scalar table entries. At address 112
it finds 54 before normalization and 1458 in coordinate 4 afterwards.
The nonzero coordinate illustrates why the scalar comparison needs
a separate proof.

**Item 7 has a conditional integrality argument.**
[`selector_floor`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullJetFloor.lean)
proves the signed price test. [`theta_product_floor`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaProductFloor.lean)
applies it to a multiplier and a changed-row entry at the actual trace
height. [`replay_matrix`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantReplay.lean)
uses the bounded sums to prove integrality for one common matrix.
[`local_stacks_of_replay`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantGramReplay.lean)
passes that result to the determinant bound. The restriction identities,
exceptional entries, numerical prices and determinant costs of the
changes of basis still have to be proved for the chosen family.

**The exact budget test in section 9 now applies to the ordinary queries.**
[`original_net_iff_maximum`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantMaximum.lean)
uses signed floor division. [`maximum_iff_valuation`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMaximum.lean)
keeps the norm, replication, scale and rank parameters fixed and
eliminates the existential height. In
[`ceilingNorms`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCeilings.lean), the test at the computed
maximum (`false`) is necessary for these witnesses. Reserving one
numerator unit after multiplication by the field degree (`true`) is
sufficient. A failure only of the stricter test is inconclusive.

The [conditional RH theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCeilings.lean)
requires the reserved comparison and all the other witness conditions
at both cutoffs. Neither query is discharged. The common family, rank,
CM calculation and joint cost estimates in items 3 through 8 remain
the main construction problems.

## One curve through `f4475d104`

**The last coefficient calculation in item 6 now has a finite proof.**
Start in a monic residue algebra of characteristic `p`. Let `Y` be
the given rescaled parameter of order at least one, `E` the given
projected exponent, `z` the indeterminate, and `L` a coefficient.
The [one-curve theorems](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaOneCurve.lean)
take separate input tables for `Y` and `E`. They eliminate `Y` from
the answer through degree `d`.

| Case | Input residue equations | Output coefficients |
| --- | --- | --- |
| Inert | `Y = z + Y^(p²)`, `E = L Y^(p+1)` | Weight `L` at each degree `(p^e+1)p^j` with odd positive `e` |
| Ramified, odd prime | `Y = z + Y^p`, `E = L Y²` away from degree two, `2E₂ = L [z²]Y²` | Weight `L/2` at degree two, `L` at `2p^j` for positive `j`, and `2L` at `(p^e+1)p^j` for positive `e` |

Here `j` starts at zero unless indicated. Each output is a bounded
sum of powers. The ramified theorem requires the code of `E` to be
reduced. The correction subtracts half the initial square, leaving
a **positive** half at degree two. The ramified congruence is modulo
the parameter `π` with `π² = −p`. Passing to characteristic `p` does
not identify this ideal with `(p)`.

The [additive equation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/FrobeniusSolution.lean)
has a unique solution at the specified order. [Telescoping](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/FrobeniusUnique.lean)
proves that any supplied solution equals the finite sum, including at
truncations where the first omitted term lands exactly at the cutoff.
The [projected square](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/FrobeniusProjection.lean)
uses the agreement of the two squares in low degrees and the vanishing
of the initial square in high degrees. Run `python3 tests/one_curve.py`
for a [scalar check](tests/one_curve.py) by direct convolution.

**Separate arithmetic inputs.** At precision `p^(2d)` the
[binomial examples](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingRamifiedRoot.lean)
realize `X^D = p` for `D = p²−1` and `X^D = −p` for `D = 2(p−1)`.
The second gives `π = X^(p−1)`. The
[signed recurrence solvers](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/ProjectedRecurrence.lean)
invert the nonexceptional scalar factors given their right sides.
Neither calculation supplies the leading unit of a chosen curve.

**Still needed for item 6.** Match the normalization
`ϖ^(q−1) = −π/b₁` of the source parameter, derive both residue
equations from the characteristic-zero curve and its projected
logarithm, and justify the precision of the reduction to the parameter
quotient. Then transport the linear forms and their multiplicities
through the coupling identities and compare the original integral jet.
The one-curve result alone gives no norm witness at either RH query.

## The parameter quotient and the routed sum through `b386f8575`

**Item 6 now has a computed residual.** In the degree-`D` presentation,
take `X` to be the generator and let `Q = p^(2d)`, with `d > 0`.
The [parameter hypotheses](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSignedPacket.lean)
include `1 ≤ I ≤ D`, the vanishing modulo `p` of the first `I`
coefficients of the monic relation, `X^D = pU` and `UV = 1`.
They hold for the two signed binomial examples above.
[Projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaProjectHom.lean) keeps the first
`I` coefficients modulo `p`, with multiplication modulo `X^I`.
Thus for the ramified example the projected coefficient algebra still
has nilpotents. Dropping all positive powers of `X` would lose data.

Given equal projections of two vectors, write their coordinatewise
difference modulo `Q` as `pH + T` with `0 ≤ Tᵢ < p`. The first `I`
entries of `T` are zero. The [quotient](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaKernelLift.lean)
is `X^(D-I) V H` plus the tail of `T` shifted down by `I` positions.
Multiplication by `X^I` recovers the difference. The
[series construction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaKernelJet.lean)
sets the low coefficients of the quotient to zero explicitly when
the two series vanish there. Cancellation would fail, for instance
because `(Q/p) X^(D-I)` is nonzero and annihilated by `X^I`.
Run `python3 tests/parameter_quotient.py` for [independent checks](tests/parameter_quotient.py)
using integer polynomial multiplication and monic reduction.

**One curve.** [The lifting theorems](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveLift.lean)
allow separate multiples of `X^I` in the parameter and logarithm
equations. They project the equations, solve them in the smaller
algebra, then lift the difference from the main sum to a single
residual with zero constant and linear coefficients. This step
requires normalized input and the stated order bounds.

**The network.** For an edge `i` with gap `eᵢ` and route `Tᵢ`, write
`Hᵢ = ∑ᵤ zᵤ^(p^eᵢ) z_{Tᵢ(u)}`, with the route acting on the site
and keeping the other indices fixed.
[`project_xi_words`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaProjectNetwork.lean) proves that the
packed coupling projects to

```text
∑_{j < d} ∑_{i < r} ρ(Λᵢⱼ) Hᵢ^(p^j).
```

The [weight acts after powering](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFrequencyAction.lean).
The sum counts repeated monomials and the formula also holds
when the degree is above the budget. Given this same expression
for the projected source, [`projection_of_routed_sum`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaProjectNetwork.lean)
establishes the required equality for a supported, normalized source
of order at least two. [`network_lift`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaNetworkLift.lean)
computes one plain residual word table.
[`comparison_of_projected_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaProjectedJet.lean)
uses it in the previous determinant comparison, retaining the original
integrality and source coefficient requirements, including degree zero.

**What is open.** The curve side still needs its normalized generator,
the two initial equations with precision control, the resolution for
the integral linear forms and their multiplicities, and identification
of the original integral series with the vacuum. The projected sum
above is the target for that resolution. A larger local algebra may
require the more general [original jet criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaOriginalJet.lean).
Neither of the two RH norm witnesses has been constructed.

## From the linear forms to the network through `0bfcf114e`

**Item 6 has a scalar resolution test.** Fix one matrix of coefficients
`M` and natural multiplicities `W` for the linear forms
`Lₕ = ∑ᵤ Mₕᵤ zᵤ`. At each edge with gap `e` and route `T`, the
[required matrix equation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaGramRoute.lean) is

```text
∑ₕ Wₕ Mₕᵤ^(p^e) Mₕᵥ = δ_{T(u),v}  for all u,v.
```

The equation is independent of the truncation. Its orientation matters.
The larger exponent is on the **source** coordinate.
[`gram_resolution`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/GramResolution.lean)
multiplies the row identity by the variables and sums to recover
`z_{T(u)}`. [The column calculation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/PairingColumns.lean)
uses the additivity of the iterated Frobenius and exchanges the two sums.
[`pair_resolution`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaPairResolution.lean) therefore gives

```text
∑ₕ Wₕ Lₕ^(p^e) Lₕ = ∑ᵤ zᵤ^(p^e) z_{T(u)}.
```

[Integer multiplicities](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/FrobeniusScale.lean) commute with a
further `p^j` power. The coefficient `ρ(Λᵢⱼ)` acts after this step.
[`network_resolution`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaNetworkResolution.lean)
sums the result over all edges and indices. It proves equality with
the projected coupling for a sum of [gap series](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/GapSeries.lean)
evaluated on the individual forms. All these equalities are between
finite series codes, including repeated occurrences and overflow.

**How to apply it.** Supply a program for the high-precision exponent
of each form. [`formInput`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFormInputs.lean) asks for support,
vanishing in degrees zero and one, and projected equality with the
gap series of that form. [`projection_of_forms`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFormProjection.lean)
constructs the weighted sum and proves its network congruence. The
[comparison criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFormJet.lean) uses this computed exponent
for the normalized read. The same matrix and weights serve every
power, word and coordinate at this truncation.

**Choice of algebra.** In the truncated ring `F_p[X]/X^I`, reducing
the matrix equation at `X = 0` makes the left side symmetric since
Frobenius fixes the prime field. A permutation matrix on the right
must then be an involution. The resolution proof allows a different
monic polynomial of the same width for the auxiliary calculation.
It still requires the projected inputs to agree in the chosen
coordinates. This choice alone does not construct the needed
embedding or prove its compatibility with the curve.

Run `python3 tests/routed_forms.py` for [direct polynomial checks](tests/routed_forms.py).
Over `F₃[X]/(X³−X−1)` the three rows with entries
`Mₕᵤ = (X+h+u)²−1` and unit weights realize the routes
`u ↦ u+e mod 3`. Cubing advances a column by one. The tests also
cover a transposition with repeated forms and a nilpotent example
where cubing erases a discrepancy. These small examples are external
checks and do not provide the CM data.

**Still open.** Construct the actual resolution of the identity and
the partner congruences for the required primes. Derive each input
from the normalized curve and a justified substitution into the linear
form, with precision and coordinate compatibility. Identify the
integral prefactor and source read with the original vacuum. The
global rank, cost and norm obligations at the two RH queries remain.

## The Fourier frame through `e4cc242f8`

**Item 6 now has an explicit construction of the matrices.**
The inputs for this construction are a root, site labels and small
arithmetic tests. Supply the root `Z` in the auxiliary
coefficient algebra with `Z^H = 1` and `H > 0`. For every `0 < j < H`,
require an inverse of `1 − Z^j`. The labels `K[u]` must be distinct
modulo `H`. For each edge at gap `e` with site permutation `T`, check

```text
p^e K[u] + K[T(u)] ≡ 0  (mod H).
```

This sign uses labels of the **dagger** coefficients. Let `H c = B²`,
with `B` and `k` prime to `p`. Use the [computed inverse](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/FrameNormalization.lean)
`a = (B k)⁻¹ mod p`. For each `h < H` form two rows on the sites,

```text
M[h,u] = a Z^(h K[u])      Y[h,u] = a Z^(−h K[u])      W[h] = c k².
```

All exponents are reduced modulo `H`. The [opposite labels](../../../Derivations/Lean/IPRADerivations/Foundations/OppositeResidues.lean)
are computed with natural arithmetic. [The character calculation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CharacterOrthogonality.lean)
gives `Yᵀ diag(W) M = 1`. The diagonal is `H c k² a² = 1`.
For different columns the ratio `A` is a nontrivial power of `Z`.
Write `D = (1−A)⁻¹`. The tail `A^h D` is periodic, and
`A^h D = A^h + A^(h+1) D`. [Summing this identity](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/GeometricCoefficients.lean)
makes the off-diagonal entry zero.

The [Fourier frame proof](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/FourierFrame.lean)
also gives `M[h,u]^(p^e) = Y[h,T(u)]`. For every local coordinate
`s < b m`, [copy each row](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CoordinateCopies.lean)
into the columns with remainder `s` and set its other entries to zero.
The [copying argument](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/GramCopies.lean)
retains the resolved entry at equal remainders and gives zero at
different remainders. The [network theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFourierRoutes.lean)
now supplies every scalar equation used by the previous section.
[`projection_of_fourier`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFourierProjection.lean)
uses the result with the high-precision packet and the individual
input equations. No matrix sum identity occurs in its hypotheses.

Run `python3 tests/fourier_frame.py` for [independent checks](tests/fourier_frame.py)
by polynomial multiplication with two local coordinates. Modulo
`Φ₉` over `F₂`, the labels `1,7,4` give a three-cycle at gap one.
Modulo `Φ₇` over `F₅`, the labels `1,2,4` do the same with weight
28 and scale `1/14`. In `F₅[X]/(X²−1)`, the element `X` has order
two but `1−X` annihilates `1+X`. The normalized diagonal is one
while an off-diagonal entry is nonzero.

**What remains.** Supply a compatible root and labels at the network
primes. The proof combines repetitions into the integer weight in
the finite algebra. Agreement with the characteristic-zero vacuum
and its individual integral inputs still needs justification. The
curve equations, precision control and the original source read
remain open, as do the common determinant and both RH norm bounds.

## Computed roots and cyclotomic sites through `1277e71ff`

**Item 6.** For a prime `p`, assume `H c = B²`, `p ∤ B`, `p ∤ k` and
`I ≥ 1`. [The scalar resolution](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCyclotomicSites.lean)
now computes all site permutations and the entries of the frame.
It works for every list of gaps. The construction has three parts.

1. [The square relation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/FramePeriod.lean)
   gives `H ≥ 1` and `p ∤ H`. Choose [`F = ord_H(p) I`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Arithmetic/FiniteField/PaddedDegree.lean).
   Then `F ≥ I` and `H` divides `p^F − 1`. Raise a generator of the
   searched field to `(p^F − 1)/H`. Its [order is H](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Arithmetic/FiniteField/OrderRoot.lean).
   For every nontrivial power `A`, computing `D = (1−A)⁻¹` gives
   `D = 1 + A D`. Both facts pass to the [packed coefficients](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFieldRoot.lean).
2. Label the sites by the [units in increasing order](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSiteRank.lean)
   modulo `H`. At gap `e` multiply each label by `−p^e` and return
   the rank of the resulting residue. [The inverse](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSitePartners.lean)
   uses `−p^(e(φ(H)−1))`. This includes `e = 0` and the one site
   for `H = 1`. The labels satisfy the congruence required for the
   copied Fourier rows with scale `1/(Bk)` and weight `c k²`.
3. [Compare each source exponent](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaShrinkForms.lean)
   with its corresponding form after retaining the first `I`
   coordinates of both results. The comparison passes through the
   weighted sum by linearity. To evaluate the right side, first use
   the frame identity at width `F`. The resulting routed sum has
   a presentation in `F_p[X]/(X^F)`, where [restriction to width I](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaShrinkNetwork.lean)
   respects products. In the auxiliary field, early restriction
   could lose low coefficients produced by polynomial reduction.

[`projection_of_cyclotomic`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCyclotomicProjection.lean)
uses these calculations with the parameter packet and the individual
input equations. [`comparison_of_cyclotomic_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCyclotomicJet.lean)
also takes the scale conditions, integrality and the normalized
read of the original source in a generated model.

Run `python3 tests/cyclotomic_frame.py` for [independent checks](tests/cyclotomic_frame.py).
They cover site permutations for periods 1 through 35 and a four-cycle
over a concrete field with 256 elements. There `I = 2` and `F = 8`.
The first two coordinates of `X · X⁷` are `1 + X`, even though the first
two coordinates of `X⁷` vanish.

**What remains.** Relate the actual integral curve data to the per-form
equations, including the coefficient representation and the scaling
of each degree. The calculation above uses an auxiliary field. It
does not identify that field with the reduction of the source. The
common determinant and both RH norm bounds remain open.

## From the two curve equations to the network through `34d553027`

**Item 6.** [`comparison_of_curve_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveJet.lean)
now uses the two reduced equations separately at each form. The
tables in those equations may depend on the row. The argument
scale `α` and exponent coefficient `λ` are common to all rows.

Write `L` for one computed linear form, `A = αL` and `Y` for its
reduced parameter. The hypothesis on `Y` is vanishing of the
constant block and `Y = A + Y^q`, with the term `A` represented by
its normalized first power. The [order of the form](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFormOrder.lean)
and [support of its square](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFormSquare.lean) are proved from
the packed variable table. The two calculations are as follows.

| Branch | q | Reduced exponent | Gaps and weights before rescaling |
|---|---|---|---|
| [Inert](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertForm.lean) | `p²` | `λ Y^(p+1)` | `e = 2i+1` has weight `λ` |
| [Ramified](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedForm.lean), odd p | `p` | `λ (Y² − A²/2)` | `e = 0` has weight `λ/2` at `j = 0`, then `λ`. Each positive gap has weight `2λ`. |

The ramified input uses a normalized exponent and equality with
`λ Y²` after doubling the exponent below the cubic block. This
implements the correction without dividing a code by two.
[Rescaling](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/GapRescale.lean) contributes the factor
`α^((p^e+1)p^j)` to the coefficient of `L^((p^e+1)p^j)`.

For positive `d`, [choose the least T](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveDigits.lean) with
`d < p^T`. This is the digit count already used in the factorial
estimate. Take `0 ≤ i < T` in the inert case and `0 ≤ e ≤ T`
in the ramified case. The [outer sum](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/GapCutoff.lean) may run up
to `j < d` because all rows from `T` on vanish. The proof at
degree zero uses the original integrality condition alone.

[Each source row](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveRow.lean) still has to be supported, have
zero constant and linear blocks, and agree with the reduced exponent
on the first `I` coordinates. [Quantification at a generator](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveInputs.lean)
allows separate witnesses for each row. The [network](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveNetwork.lean)
fixes all gaps, weights and permutations from the common data.

Run `python3 tests/curve_forms.py` for an [independent comparison](tests/curve_forms.py)
of direct iteration of the recurrence with the power sums. Over
the field of order 27 the tests check 16 degree limits through 36
and detect an omitted scale, a missing Frobenius shift on the scale
and an incorrect shift on `λ`. The field of order 25 separates the
half and double weights, which agree in characteristic three.

**What remains.** The actual integral curve must supply the
recurrence, the exponent equation and the agreement of coefficient
representations. The normalized read, the determinant estimates and
both cofinal RH norm witnesses remain open.

## Homogeneous clearing through `8af122b78`

The clearing lemma in Section 7 now works for two factors inside
iPRA. [`cleared_factors`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedFactors.lean) computes the product
of the cleared versions of

```
W exp(X^(p+1) A / p)     and     V exp(X^(p+1) B / p)
```

as the cleared version with prefactor `W V` and argument `A + B`.
Here `W` and `V` are integral word tables. Both arguments must be
supported on valid words and vanish below degree two. The proof uses
a prime `p`, a modulus `p^k ≥ 2`, a positive coefficient width and
the bound on the monic relation code. The quotient, factorial and
exponential in this display describe the coefficients mathematically.
The finite computation uses integral weights throughout.

1. A convolution at a valid packed address has [additive
   degrees](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/WordDegreeAdd.lean) on supported summands. Scaling
   degree `j` by `p^j` therefore [preserves products](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/WordDilation.lean).
   The product of prefactors can be [projected back](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/WordProduct.lean)
   onto exponent words.
2. At order `m`, terms below degree `2m` vanish. At degree `j ≥ 2m`,
   split the weight into `p^(2m)/(p^m m!)` and `p^(j-2m)`.
   [Offset dilation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/OffsetPower.lean) puts the latter into the
   argument by multiplying degree `r ≥ 2` by `p^(r-2)`.
   [`cleared_order`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedOrder.lean) proves equality of the
   resulting tables.
3. The [binomial identity for the first weight](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaWeightProduct.lean)
   converts the triangular sum into a [product](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaOrderProduct.lean).
   With cutoff `⌊d/2⌋`, omitted terms have degree greater than `d`.
   This proves the [exponential addition law](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedExpProduct.lean)
   at the same modulus as the two inputs.

For the determinant application set `k = 2d`. The [uniformly cleared
source](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedProduct.lean) at degree `j` is the new product scaled
by `p^(d-j)`. Thus the [normalized read](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedRead.lean) at degree
`d` is unchanged. [`comparison_of_cleared_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedJet.lean)
transfers the new input to the existing comparison, including the
degree-zero branch. No cancellation of a power of `p` is needed.

Run `python3 tests/homogeneous_clearing.py` for the [independent
coefficient check](tests/homogeneous_clearing.py). It solves the Euler
derivative equation over the rationals in two variables, compares the
two ways of clearing and checks products with signed coefficients
for primes 2 and 3 through degree 8. A separate example detects
information lost by clearing both inputs uniformly by `p^d`.

**What remains.** Iterate the product over the forms with their actual
multiplicities. The integral prefactors, the curve and its reduced
equations, agreement of coordinates and the scalar target still
require a uniform construction. The determinant estimates and the
two cofinal norm witnesses remain open.

## Weighted products and scalar normalization through `7563a5e11`

The iteration in Section 7 is now proved in the embedded calculus.
Let `E(A)` denote the cleared exponential from the preceding section.
For a family of supported arguments `Aᵢ` vanishing below degree two,
a [natural weight table](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/WeightedProduct.lean) `W` gives

```
E(Σᵢ Wᵢ Aᵢ) = ∏ᵢ E(Aᵢ)^Wᵢ.
```

The [power law](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedPower.lean) handles zero multiplicity and
the normalization performed by scalar action. The [family law](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedWeighted.lean)
uses the same support and order bounds for every prefix. Both the
length and each multiplicity can be nonstandard. With integral
prefactors, [one equation per factor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaWeightedFactors.lean) suffices.
The product of the prefactors is computed by [packing, multiplication
and projection](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/WeightedWords.lean).

### Two sufficient tests for the original coefficients

Let `Y` be the product of the actual high-precision factors over
`(b m) H` indices, raised to [one common power](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCommonSource.lean)
`c k²` and multiplied by the degree-scaled residual integral series.
The residual enters once. Both tests require the same curve rows,
parameter packet, arithmetic conditions and individual factor identities.

1. [`comparison_of_factor_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFactorJet.lean) uses integrality at
   `p` of `p^(2d) Gα` and the normalized coordinate reads of `Y`.
   The combined prefactor and exponent are derived in the proof.
2. [`comparison_of_rescaled_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRescaledJet.lean) accepts a
   vector equality **before** applying the degree factor. Write
   `d = D t + r` with `0 ≤ r < D`. Require integrality at `p` of
   `p^(d+t) Gα` and the following entry for each top word.

   ```
   Yα = Res_(p^(2d))(p^(d+t) Gα) · X^r U^t
   ```

   This is the form of `p^d X^d Gα` obtained from `X^D = p U`.
   The integrality assumption can be stronger than in the first test.
   To see why it works, `(D−1)d+r = D(d−t)` and `U V = 1` imply
   [the identity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDegreeRemainder.lean)
   `(X^((D−1)d) V^d)(X^r U^t) = p^(d−t) · 1`. The
   [scalar calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaScalarDrop.lean) supplies the same multiplier
   on residues, yielding the [target vector](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRescaledCoefficient.lean).
   This proof also gives integrality at exponent `2d`.

Run `python3 tests/weighted_factors.py` for the [independent checks](tests/weighted_factors.py).
They compare repeated products with an exact rational calculation,
including common weights 27 and 8, unequal weights, zero weights
and empty families. The normalization check takes rational coefficients
requiring the full `d+t` powers of the prime and reduces products in
three binomial rings through degrees exceeding twice the block size.

**What remains.** The identities assemble supplied data. They do not
construct the CM curve or the integral factors. The rescaled equality
still has to follow from a coefficient calculation for the original
vacuum, with a proof of the denominator bound. The determinant estimates
and both cofinal norm witnesses remain open.

## From the curve recurrence to a prefactor test through `19c54eafe`

Section 7 warns against solving for the next Taylor coefficient by
division after reduction. The [divided-power program](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/README.md)
instead computes the derivatives of four series. Write `g` for the
negative logarithm and `V = g′`. In the notation of the
[reference recurrence](../../../../grh/Lean/grh/src/New/Derivatives/FormalGroup/FiniteJetRecurrence.lean)
the two parameters are `a = a₁` and `b = 2 [z²]g`. The equations are

```
X′ = 2Y + aX        Y′ = 1 + 3X² − aY
V′ = b + X          T′ = −TV
(X,Y,V,T)(0) = (0,0,0,1).
```

Here `X,Y` are the translated coordinates and `T` is theta.
At order `i` replace each coefficient by `i!` times that coefficient.
Products acquire the factor `binom(i,j)` on the pair of orders
`j, i−j`. The resulting system determines [a unique prefix](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveEquations.lean).
If ordinary Taylor data exist in the same coefficient system,
[`factorial_agreement`](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/FactorialAgreement.lean) gives the exact
comparison. The latter hypothesis is too strong in general.

### Clearing directly

Multiply the derivative of order `i` by the integral weight
`wᵢ = p^i/i!` at precision `p^k`. The following two laws hold at
this precision, including when `i!` is a zero divisor.

```
(i+1) wᵢ₊₁ = p wᵢ
binom(i,j) wᵢ = wⱼ wᵢ₋ⱼ
```

The [first law](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDerivativeWeight.lean) handles differentiation.
The [second](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDerivativeConvolution.lean) turns the two products
back into Cauchy products. Hence [`cleared_curve_equations`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedCurve.lean)
constructs a solution with each right hand side multiplied by `p`,
as for substitution of `p z`. It requires the ring bounds and
normalization of `b`, with no hypothesis of an ordinary Taylor solution.
There is no uniqueness claim for the cleared equations. When ordinary
data are available, the [entry](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDerivativeRows.lean) and
[substitution](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveSubstitution.lean) lemmas identify this
specific solution with degree clearing.

### A test at each form

Use the translated recurrence with `b = 0`. Write `Z` for the local
parameter times a linear form, and supply the integral parameter
`h = −p b/2` separately. The [split program](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSplitCurve.lean) multiplies
the cleared polynomial for the zero-parameter theta by the cleared
exponential of `h Z²/p`. This formulation permits the input `h` to be
integral even when `b` is not. Establishing this interpretation for
the actual curve still requires a source proof.

Let `Y` denote that product and `E(A)` the existing cleared exponential
of the proposed correction at the local parameter. For each form

1. [Compute](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveProgram.lean) `P = Y E(−A)`. The [inverse law](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedInverse.lean)
   follows from `E(A)^(p^k) = E(0) = 1` under the support and order bounds.
2. Check [`degreeDivisible`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDegreeQuotient.lean) on `P`. In degree `j`
   every residue coordinate must be divisible by `p^j`.
3. Take integer quotients and project the resulting layers onto
   exponent words. [Redilation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRedilation.lean) recovers the original
   table, also off the word mask. It follows that the [factor
   equation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFactorDivision.lean) holds for the computed prefactor.
   A quotient is only a representative at reduced precision.

[`comparison_of_computed_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaComputedJet.lean) uses
[these tests at every index](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaComputedInputs.lean). The source
and prefactor programs are both fixed by the data. The common product,
the residual and the test on `p^(d+⌊d/D⌋) Gα` are as in the preceding
section. The high-precision arguments still have to be supplied.

Run [`python3 tests/divided_theta.py`](tests/divided_theta.py).
The scalar checks eliminate `Y`, integrate twice and exponentiate
over the rationals. They compare all four derivative sequences and
the split construction through degree 18 at 2, 3, 5 and 7. A second
construction recovers a prescribed prefactor and rejects a perturbed
quadratic correction. These are formal examples, including the
arithmetic stress case at 2.

**What remains.** Construct the normalized CM parameters, the forms,
the reduced curve data and the residual. Prove divisibility for the
actual factors and identify their product with the original vacuum
at the required precision, with its denominator bound. The new
criterion does not discharge the global determinant estimates or the
two cofinal norm witnesses.

## A cyclic twist criterion through `deafe9bd5`

The [averaging argument in the reference proof](../../../../grh/Lean/grh/src/New/Derivatives/FormalGroup/Exponent.lean#L189-L251)
projects `g = −log θ` onto degrees congruent to `p+1` modulo
`m = p^e − 1`. It expresses a power of the corrected theta as
a product over roots of unity. We can reduce the finite version
to **one integral relation** together with a cycle and a norm identity.

### What must be checked at a form

Take the original split curve `Y` and the cleared exponential
`E = E(A)` from the preceding section. Work through degree `d` at
modulus `q = p^k` with `k ≥ d` and `k ≥ 1`. Write `D` for multiplication
of degree `j` by `p^j`. For a coefficient `z` and a natural exponent
`s`, write `T(F) = F(zX)^s` and `N(F) = ∏_{0 ≤ i < m} T^i(F)`.
The intended choices of `z` and `s` encode a root of unity and the
action of its inverse `(p+1)`-st power. The finite theorem uses only
the following identities, with `e ≥ 1` and a supported table `W`.

```
Y = T(Y) D(W)          T^m(Y) = Y          N(Y) = E^m
```

[`curve_cycle_divisible`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTwistCycle.lean) proves the entire
degree test for `P = Y E(−A)`. In particular, the input contains
no divisibility assertion on `P`. The formalization uses only
multiplication, powers and bounded induction for the cyclic argument.

### Why the reduction works

1. [Rotate the factors](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TwistCycle.lean) to prove `T(N(Y)) = N(Y)`.
   The exponential starts at one. Since `p ∤ m`, [recover it](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TwistNormRoot.lean)
   from `E^m` and conclude `T(E) = E`. The [inverse](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TwistInverse.lean)
   is fixed too. [Cancel](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTwistSource.lean) to get `N(P) = 1`
   and `P = T(P) D(W)`.
2. Put `C₀ = 1` and `Cᵢ₊₁ = T(Cᵢ) W`. Since `T` respects
   multiplication and commutes with `D`, [induction](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TwistIteration.lean)
   gives `P = T^i(P) D(Cᵢ)`. [Multiply all rows](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/WordFactorProduct.lean)
   to get `P^m = D(B)`, where `B` is the product of the `Cᵢ`
   with a unit factor for normalization.
3. [The first degree block](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/WordHead.lean) contains only the
   constant coefficient on the word mask. Raising a series
   `1 + V` to the power `q` [at least doubles](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ModulusTail.lean)
   the order of its tail because the linear term vanishes modulo
   `q`. Hence `P^(q^t) = 1` for `d < 2^t` and `t ≥ 1`.
   [Invert](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/PowerRecovery.lean)
   `m` modulo `q^t`. With the resulting inverse `r` we have
   [`P = D(B^r)`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TwistRoot.lean). The theorem takes `t = d+1`.
   [Each coordinate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDivisibleDilation.lean) in degree `j` is
   therefore divisible by `p^j`.

[`comparison_of_twisted_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTwistedJet.lean) uses this
[criterion at each form](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTwistedInputs.lean) with `k = 2d` for
positive `d`. The degree-zero branch is unchanged. The resulting
comparison has the same target as `comparison_of_computed_jet`.

Run [`python3 tests/coprime_power.py`](tests/coprime_power.py).
It checks power periods and recovers a prescribed correction from
the norm at 3, 5 and 7. Negative controls include a unit modulo
`p³` whose coefficient of degree three is `p²`. Its `p`-th power
is one through degree three, although the original series fails
the degree test. Even for coprime powers, inverting modulo `q`
alone can give the wrong answer.

**What remains.** Prove the cycle for the actual roots and exponent
lifts. Establish the norm identity from the congruence projection
and the single integral relation from complex multiplication.
These steps still require the correct local algebra and parameters.
The reduced curve data, product read, denominator bound and global
determinant estimates remain separate obligations.

## Computed characters and the Euler test through `f1493f8b3`

There are now two ways to finish the cyclic argument at a form.
[The first](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSeedJet.lean) computes the cycle and keeps the exact norm
identity. [The second](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaEulerJet.lean) uses the degree projection
in the reference proof to eliminate the norm identity. In both cases
the local CM construction is still required.

### Choosing the twist

Take `d ≥ 1`, `k = 2d`, `q = p^k` and `m = p^e − 1`. For a scalar
unit `g` modulo `p`, put `τ(b,g) = g^(p^(b−1))`. Compute
`s = τ(k(d+1),g) mod q^(d+1)`. Its [power period](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TwistLift.lean)
gives `s^m ≡ 1 mod q^(d+1)`, and its [coefficient action](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TwistPrecision.lean)
is the same as that of `τ(k,g)` modulo `q`. The exponent has to act
on an entire jet in the multiplicative twist.

| Branch | Input | Rescaling and scalar |
| --- | --- | --- |
| [Ramified](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/PrimeCharacter.lean), `e = 1` | Odd prime and `a` nonzero modulo `p` | `z = τ(k,a)·1`, `g = a^(p−3)` |
| [Inert](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/LiftCharacter.lean), `e = 2` | A scalar unit `g` and coefficients satisfying `Z^(p+1) g = 1 + pV` | `z = Z^(q^k)` |

Both choices give `z^m = 1` and `z^(p+1) s = 1` in the coefficient
algebra. For the second choice, raising a principal unit to the
power `q` squares the ideal containing its error. After `k` steps
the [error vanishes](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CoefficientLift.lean). The input can live in
a larger algebra. The [forward map](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTwistExtension.lean) respects
the ring operations and the return map must commute with scalar
multiplication and retract normalized coefficients. This allows a
root of order `p²−1` to be supplied in an extension.

Write `Y` for the curve, `E` for its correction exponential and
`H = E(−A)` for the inverse exponential. [Normalization](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSeriesUnits.lean)
and [iteration](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TwistComposition.lean) give
`T^i(Y) = Y(z^i X)^(s^i)` and `T^m(Y) = Y`.
[`comparison_of_seed_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSeedJet.lean) therefore asks for
[one supported factor and an exact norm](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSeedInputs.lean),
`Y = T(Y) D(W)` and `N(Y) = E^m`. These tests do not need primitivity.

### Replacing the norm by logarithmic derivative equations

Let `δ` multiply degree `j` by `j`, and let `Π` select degrees
`j ≡ p+1 mod m`. In addition to the seeds, require witnesses that
`1 − z^i` is invertible modulo `p` for `0 < i < m`. These
[lift to exact witnesses](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SeparationLift.lean). The geometric sum
of `(z^j s)^i` for `0 ≤ i < m` is then `m` on the selected class
and zero elsewhere. [This holds on the whole packed table](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SeedProjection.lean).

Use a supported table `U` fixed by multiplication by the unit. Check

```
Y = T(Y) D(W)          δY = Y U          δH = H (−ΠU).
```

These are the [new local inputs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaEulerInputs.lean). They require
no formal division or logarithm in the residue algebra. The
[product rule](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EulerProduct.lean) and [sum over iterates](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/LogNorm.lean)
give `δN(Y) = N(Y) m ΠU`. The term from `H^m` cancels this contribution,
so [the residual norm](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/LogResidual.lean) `Q = N(Y) H^m` satisfies
`δQ = 0`.

**The precision is essential.** A coefficient at degree `p` can equal
`p^(2d−1)` and have zero Euler derivative. For each coordinate `x` at
degree `0 < j ≤ d`, we have `p^(2d) ∣ j x`. Since `v_p(j) ≤ j`,
it follows that `p^j ∣ x`. Degree zero is automatic. Thus
[the degree test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaEulerDivisibility.lean) holds and we can write
`Q = D(C)`. Multiplying the iterated twist relations gives
[`(Y H)^m = Q D(B)`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TwistFactor.lean). The same coprime root
argument as before [recovers a dilation of `Y H`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaEulerDilation.lean)
from `D(C B)`. In the inert case [descend this dilation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaEulerCurve.lean).
Only the final product needs to descend.
[`comparison_of_euler_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaEulerJet.lean) applies this at each form.

Run [`python3 tests/lifted_twist.py`](tests/lifted_twist.py) for scalar
and quadratic examples, including the quadratic residue field at 2.
A perturbation in degree `p` gives `Q ≠ 1` with `δQ = 0`. The test
checks the degree divisibility of both `Q` and `Y H`.

**Remaining local work.** Derive `U` from the cleared curve equations
after substitution of a homogeneous linear form. Differentiate the
inverse exponential and match its exponent to the selected degrees
of `U` at the required precision. The reduced coefficient read alone
does not establish this match. Construct the residue seeds, extension
and separation witnesses and prove the single integral relation from
CM. The arithmetic read, denominator estimate and global determinant
obligations remain open.

## One derivative check for the matrix through `d11e7cf9d`

**Item 6.** [`comparison_of_matrix_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaMatrixJet.lean)
uses one high precision matrix and one list of univariate
coefficients for the correction. Both are still inputs. The derivative
test on the list is independent of the matrix and the number of
variables. It replaces the two logarithmic derivative hypotheses
at each form.

### The two derivatives

Work at precision `q = p^(2d)`, for positive cutoff `d`. Write `B` for
a linear form given by one row of the matrix, `X` for the parameter
in the coefficient algebra and `Z = X B`. The [packed variables
and their linear combinations](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFormHomogeneous.lean) are supported
and homogeneous of degree one. Let `δ` multiply each term by its
total degree.

* Write `Y` for the split curve at `Z` and `V` for the velocity series
  of its cleared core with the second constant set to zero.
  The [core recurrence](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedLogStep.lean) gives the
  [Taylor contribution](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTaylorSlope.lean) and the isolated
  [quadratic term](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaQuadraticSlope.lean) contributes `2ph Z²`.
  Thus [`δY = Y U`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSplitSlope.lean) with `U = −p Z V(Z) + 2ph Z²`.
* Let `A = f(B)`, with `f₀ = f₁ = 0`. For the inverse exponential `H`,
  the [order expansion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaOrderEuler.lean) gives
  [`δH = −H D(A)`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedEuler.lean). On degree `j` the
  [operator D](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDerivativeAction.lean) multiplies by
  `p j p^max(j−2,0) X^(p+1)`. This uses the first cleared
  exponential weight and avoids dividing by the degree.

### The common coefficient test

Put `m = p−1` in the odd ramified case and `m = p²−1` in the inert
case. Use the [coefficient formula](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSlopeTaylor.lean) to set
`u₀ = 0` and `uⱼ = −p V_{j−1} + [j=2] 2ph` for `j > 0`.
[`slopeRows`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSlopeRows.lean) asks for the following equalities
in the original coefficient algebra through degree `d`.

```text
p j p^max(j−2,0) X^(p+1) fⱼ = [j ≡ p+1 mod m] uⱼ X^j
```

[Homogeneity of powers](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/HomogeneousPower.lean) makes the degree
weight constant on every surviving term of `B^j`.
[Weighted Taylor comparison](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TaylorWeights.lean) then proves
`D(A) = ΠU` simultaneously for all supported homogeneous forms.
The [two logarithmic equations](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveSlope.lean) can be
[transported together](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SlopeMatch.lean) in the inert case.
The [matrix programs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaMatrixPrograms.lean) compute both `B` and
`A` and supply support and order. The [matrix reduction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaMatrixInputs.lean)
keeps the reduced equations, the projection of `A` and the integral
twist relation as separate per-form obligations.

Run [`python3 tests/curve_derivatives.py`](tests/curve_derivatives.py).
It compares the cleared and rational calculations on bivariate forms
at 2, 3 and 5. In the example at 3, changing the coefficient of
`B⁴` by 3 preserves its residue and breaks the derivative equation
modulo `3^12`.

**Remaining work.** Construct the actual `fⱼ` with both the displayed
identities and the prescribed reduction. Cancelling the factor
`p j` in the finite algebra would lose precision. Supply the matrix,
curve constants and parameter packet, establish the reduced equations
and projection, and prove the integral twist with its residue and
extension data from CM. The read of the original product, the denominator
bound and the global determinant and cofinality arguments remain open.

## The univariate twist and the two reduced polynomials through `3ad3aec13`

**Item 6.** [`comparison_of_univariate_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaUnivariateJet.lean)
uses a single character and one coefficient divisibility test for
the whole matrix. In the inert branch this includes just one choice
of extension. [`comparison_of_matched_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaMatchedJet.lean)
also computes both of the reduced series. The remaining comparison
between their values and the high precision correction takes place
after evaluation on the forms.

### Test the quotient before substituting any form

Write `N = d+1`, `q = p^(2d)`. First compute the [univariate split
curve](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaUnivariateCurve.lean) `Y` with `N` coefficients. Multiply
the cleared core by the [quadratic exponential](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaEvaluateQuadratic.lean)
and include the parameter `X` by rescaling degree `j` by `X^j`.
The parameter can be a nonunit. Removing it before testing
divisibility could change the test.

Use the character `z` and exponent `s` of the Euler criterion.
In the inert case map the univariate table into the extension
first. Form the following products truncated through degree `d`.

```text
T(t) = Y(zt)^s
Q(t) = T(t)^(q^N − 1) Y(t)
```

The [constant term calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSeriesInitial.lean) and
[period theorem](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ModulusPeriod.lean) give `T^(q^N) = 1`.
The [inverse power](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/UnitQuotient.lean) computes the quotient
in the finite algebra, including when the algebra has zero divisors.
At each index `j` require every coordinate of `Qⱼ` to be divisible
by `p^j`. Then [divide the coordinates](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaUnivariateDivision.lean)
to obtain `W` with `Y(t) = T(t) W(pt)`.
[Both implications](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaIntegralTwist.lean) hold at the working
precision. The separate primitive residue test is unchanged.

For a linear form `B` the [substitution](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/JetEvaluation.lean) of
`B` into a univariate series respects [products](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EvaluationProduct.lean),
[dilation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EvaluationDilation.lean), [coefficient rescaling](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EvaluationRescale.lean)
and [coefficient maps](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EvaluationMap.lean). In particular
[`matrix_twists_of_series`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSeriesTest.lean) supplies every
witness by evaluating the same `W`.

### Compute the reduced exponent

Work in the full auxiliary field. Let `α` be the argument scale
and `λ` the exponent multiplier. With `u = p²` in the inert case
and `u = p` in the ramified case form

```text
y(t) = ∑_{0 ≤ i < d} (αt)^(u^i)  mod t^(d+1).
```

The next power has degree greater than `d`, so this solves
[`y = αt + y^u`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/FrobeniusMonomial.lean). The [inert
exponent](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaReducedInert.lean) is `λ y^(p+1)`.
At an [odd ramified prime](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaReducedRamified.lean) use `λ y²`
and halve its quadratic coefficient. The [halved prefix](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EvaluationHalf.lean)
gives exactly the doubling equation below the cubic block.
For positive `d`, [every solution of the reduced equations](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaReducedSeries.lean)
has this same exponent after evaluation on the row.

For a packed address of degree `j` compare the two products

```text
fⱼ · [address] B^j       and       Eⱼ · [address] L^j
```

where `B` is the high precision row, `L` is its auxiliary Fourier
row and `E` is the reduced exponent polynomial above.
[Read the degree](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EvaluationEntry.lean) and multiply in each
original algebra, then retain the first `I` coordinates modulo `p`.
Multiplication in the auxiliary field can move high coefficients
back into low positions. [The equivalence](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaMatchedRows.lean)
compares the retained entries without commuting projection with
multiplication in that field.

Run [`python3 tests/curve_substitution.py`](tests/curve_substitution.py).
The tests compare the inverse power with recursive division, reuse
a single witness on two forms and check the reduced equations at
2, 3 and 5. For the two quadratic examples, dropping the extension
coordinate breaks the twist.

**Remaining work.** The computed polynomials solve the finite
reduced equations. Identifying their retained entries with the
actual high precision data still requires a compatible coefficient
presentation and matrix. The slope rows, quotient divisibility,
character and extension data must be established from the CM
construction. The original arithmetic reads and the global
determinant and norm obligations remain open.

## A correction determined by the curve through `f1375d7d9`

**Item 6.** At the specified inert and ramified degrees,
[`matched_jet_iff_divisibility`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDivisibilityJet.lean)
removes the existential correction program and its data from
the preceding criterion. The new input `divisibilityJet` uses
two families of gcd tests and compares the computed products.
It retains both arithmetic reads, the original curve, the matrix
and the integral twist test.

### Test a target without dividing it

Let `q = p^(2d)`, `b = p+1` and suppose `X^D = p U` with `UV = 1`.
Here `b` denotes the exponent of the generator, independently of
the matrix size. The [width bound](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSlopeWidth.lean) `b ≤ D` holds
for `D = p²−1` and for `D = 2(p−1)` at an odd prime.
In the monic presentation the defining polynomial is `X^D + R`,
so [the remainder of the leading monomial](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Arithmetic/Residue/MonicRemainder.lean)
is `−R`. The root equation forces all coordinates of `R` to vanish
modulo `p`. We may therefore [change the projection width](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaPacketWidth.lean)
from `I` to `b` for this calculation.

The [initial velocity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSlopeInitial.lean) makes degrees zero and
one automatic. For each `2 ≤ j ≤ d` put

```text
c = j p^(j−1)
B = [j ≡ p+1 mod m] uⱼ X^j
```

The [bounded test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSlopeTests.lean) for `c X^b fⱼ = B` is

| Coordinates of the reduced target B | Required divisor |
|---|---|
| All D | gcd(c, q) |
| First b | gcd(cp, q) |

[Both checks](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSlopeDivisibility.lean) are necessary because
`X^b fⱼ` vanishes in the quotient by `(p,X^b)`.

### Construct a solution at the original precision

1. Solve `c W = B` coordinatewise with the [Bézout program](../../../Derivations/Lean/IPRADerivations/DiophantineNumberTheory/LinearCongruenceSolver.lean).
   The first gcd check gives a [simultaneous solution](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaVectorCriteria.lean).
2. On the first `b` coordinates the stronger gcd gives solutions
   divisible by `p`. [Every solution](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSlopeZero.lean) vanishes
   there modulo `p`. Indeed `0 < cp = j p^j < q`, so even
   multiplication by `cp` modulo `q` [determines the input modulo p](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Factorization/PrimePowerCancellation.lean).
3. Write `W = p H + T` with each coordinate of `T` below `p`.
   Its first `b` entries are zero. The [quotient](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSlopeQuotient.lean)
   uses `X^(D−b) V H + T/X^b`, with the last term given by a shift.
   The [reconstructed rows](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSlopeReconstruction.lean) satisfy
   the original equations modulo `q`.

For two solutions, [multiplication by the complementary factor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaKernelFactor.lean)
leaves the scalar `cp`. Thus the coefficients have the same residue
modulo `p`, even if `p` divides `j`. [Transporting the projected
products](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSlopeTransport.lean) uses the multiplication law in
the original packet at width `I`. It requires no such law in the
auxiliary field. The [same correction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaComputedRows.lean) works
throughout the matrix.

Run [`python3 tests/slope_quotient.py`](tests/slope_quotient.py).
The script exhausts sources and targets modulo 16 for `X³ = 2`
and `X⁴ = 2(1−X)`. For the first packet at `j = 2`, the outputs
on 0 and 1 are 0 and 8. Dropping one binary digit would lose
uniqueness of the projected input.

**Remaining work.** This determines what to test on the curve.
Proving the gcd conditions, the projected identities and the
integral twist for compatible CM data remains open. So do the
identification and denominator bound for the source and the
global determinant and norm estimates.

## Two functional equations through `1c49db41b`

**Item 6.** [`comparison_of_functional_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFunctionalJet.lean)
derives the preceding criterion from a pair of finite identities
and a comparison of products in the two smaller algebras. The
identities are hypotheses about the high precision curve. They give
both gcd tests and all the coefficients of the projected correction.

### Which identities to prove

Keep the preceding notation `q = p^(2d)`, `b = p+1 ≤ D`, `X^D = pU`,
`c = j p^(j−1)` and the filtered slope target `Bⱼ`. Write `ρ`
for reduction modulo `(p,X^I)`. The [data](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFunctionalData.lean)
consist of a series `Y` of positive order, two error series `W,T`
and a multiplier `L`. In the ramified case take `ρ(π) = 0`.
Through degree `d` the required equations are

```text
Y = z + Y^ν + X^I W
H = L Y^m + X^I T
Bⱼ = c X^b Hⱼ + Nⱼ Bⱼ     for m ≤ j ≤ d.
```

Here `H` is defined by the middle line. The branch determines the
exponents and the [multiplier](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFunctionalMultiplier.lean).

| Branch | ν | m | Nⱼ |
|---|---|---|---|
| Inert | p² | p+1 | p^(j−2) |
| Ramified, p odd | p | 2 | −π^(j−2) |

The [norm identities](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFunctionalRatio.lean) are `p² Nⱼ = p^j`
and, when `π² = −p`, `p Nⱼ = π^j`. The theorem uses the displayed
values of `Nⱼ` directly. Multiplying the last equation by the norm
can lose digits since the norm is a zero divisor at this precision.

### Why the correction has the right residue

[Reducing the first two lines](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFunctionalSource.lean) gives
`ρ(Y) = ∑ z^(ν^i)` through the cutoff and `ρ(H) = ρ(L) ρ(Y)^m`.
For `j > 2`, the multiplier has [zero projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaPacketNilpotence.lean)
and is nilpotent. A [finite geometric sum](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/GeometricEquation.lean)
gives `fⱼ = (1 + Nⱼ + ⋯) Hⱼ` with `c X^b fⱼ = Bⱼ` and
`ρ(fⱼ) = ρ(Hⱼ)`. The [computed quotient](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSlopeResult.lean)
therefore exists and has this same projection. Two small cases matter.

* In the inert branch the [degree filter](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertQuadratic.lean)
  kills degrees 2 through `p`, including the case `p = 2`.
* In the ramified branch `N₂ = −1`. The [doubled equation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFunctionalQuadratic.lean)
  gives `f₂ = H₂/2` using the inverse of two modulo `q`.
  Its [projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaProjectInverse.lean) has the required half weight.

[The matrix calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFunctionalMatrix.lean) now compares
each product in the source quotient with the retained coordinates
of a product in the auxiliary field. It uses a ring map on the
source side alone. This distinction matters even for a single form.

Run [`python3 tests/functional_equation.py`](tests/functional_equation.py)
to check the signs, the half weight, the first mixed Frobenius terms
and the projection of the gcd solver at small primes. A change in the
top digit can preserve both gcd tests and violate the last equation
for fixed `H`.

**Still open.** Derive these identities from the actual CM isogeny
and logarithm. [Rescaling degree j by X^(j−1)](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ShiftRescaleEvaluation.lean)
commutes with substitution on an argument of positive order.
[Cancellation after scaling](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaParameterCancellation.lean) determines
`ρ(A) = ρ(B)` from `p^j X^I A = p^j X^I B` at precision `p^k` when
`k ≥ j+2`. These are tools for the first identity. The reduced
matrix comparison, twist data, both arithmetic reads and the global
rank and norm estimates still need proofs for a common family.

## Recovering the parameter through `127e23b39`

**Item 6.** [`comparison_of_isogeny_jet`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaIsogenyJet.lean)
replaces the first functional equation above with a finite equation
before division. It computes both `Y` and its error term. The
isogeny and the slope identity for the actual curve remain open.

### The input before division

For `d ≥ 1`, work at precision `q = p^(2d)` through degree `d`.
Use the preceding parameter packet, including `X^D = pU` and
`UV = 1`. Suppose `ρ(π) = 0` and `Kπ = p`. In particular, when
`π = X^I L` and `L L′ = 1`, [take](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaIsogenyUnit.lean)
`K = X^(D−I) V L′`. Here `L` denotes the unit in the factorization.

The [finite equation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaIsogenyEquation.lean) for a normalized series
`A` with constant term zero and tangent `p` is

```text
π A(z) = π E(A(z)) + A(πz).
```

The series `E` begins in degree at least two. For the residue
calculation assume `ρ(E) = z^ν` with `ν = p²` or `p` as above.
This condition is unnecessary for the divisibility calculation.

### Why the precision suffices

Compute `Yⱼ` by [integer quotient](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaIsogenyDivision.lean) of each
coordinate of `Aⱼ` by `p^j`. The [induction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaIsogenyStep.lean)
proves `A(z) = Y(pz)`. Suppose equality holds below degree `j ≥ 2`.
Because `E` has no constant or linear term, the [next coefficient](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EvaluationPrefix.lean)
of `E(A)` agrees with that of `E(Y(pz))`. By [dilation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/JetDilationEvaluation.lean)
it is `p^j Hⱼ` for `H = E(Y)`. Put `N = π^(j−1)`.
The equation becomes `π Aⱼ = π p^j Hⱼ + N π Aⱼ`.

Since `ρ(N) = 0`, the [finite geometric inverse](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaIsogenyCoefficient.lean)
`G` of `1−N` projects to one. Multiplication by `K` gives
`p Aⱼ = p^(j+1) G Hⱼ`. The [scalar divisibility lemma](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/ScaledDivisibility.lean)
gives `p^j ∣ Aⱼ` coordinatewise. [One further digit](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaParameterQuotient.lean)
gives `ρ(Yⱼ) = ρ(Hⱼ)` because `j+1 < 2d`. Each row starts again at
precision `q`. The losses do not accumulate with the induction.

The [tangent](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaIsogenyLinear.lean) projects to one. Combining
it with the higher rows gives [`ρ(Y) = z + ρ(Y)^ν`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaIsogenyResidue.lean)
even when `ν > d`. The [kernel calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaIsogenyParameter.lean)
now computes `W` in `Y = z + Y^ν + X^I W`.

Run [`python3 tests/isogeny_parameter.py`](tests/isogeny_parameter.py)
for both signs, a nonscalar leading unit, both branches, small cutoffs and
a change in the last row killed by `π`. For `p = d = 2`, `π = 2`
and `E = z^4`, the spurious solution `A = 2z + 4z²` satisfies the
equation modulo 8. Its quotient `z + z²` fails the residue equation.
Working modulo 16 excludes this example.

### Starting with the original endomorphism

[`endomorphism_parameter`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaEndomorphismParameter.lean)
proves both the dilation identity and the lifted equation starting
from [the unscaled identity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaUnscaledIsogeny.lean).
Let `I = ν−1` and let `T` have constant coefficient zero and tangent
`p`. Assume the normalized multiplier `π` and the coefficients
`b,J` satisfy

```text
J b = 1,     π J + X^I = 0,
T(πz) = g(T(z)),     g(z) = π z + b z^ν + R(z),     ord R ≥ ν+I.
```

The [signed factorization](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaEndomorphismFactor.lean) gives
`π = X^I (−b)` with inverse `−J` for the unit. Take `Aⱼ = X^(j−1) Tⱼ`
in positive degrees. Set `Eⱼ = J X^(j−ν) gⱼ` for `j ≥ ν` and zero
below. The [first gap](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/OffsetRescaleTail.lean) gives the split
linear term, and [shifted substitution](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ShiftRescaleSplit.lean)
gives the equation for `A`. The [second gap](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/OffsetRescaleLeading.lean)
gives `E = z^ν + X^I Z`, including when the leading term is truncated.
This supplies the required reduction without prescribing it.

**Still open.** Build `T` from the cleared curve and prove the
displayed endomorphism data for that same curve.
The [remaining slope rows](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaIsogenyData.lean) use the computed `Y`.
They still require the logarithmic identity. The reduced products,
integral twist, arithmetic reads and global estimates are also open.

## The computed curve parameter through `0a123a4a3`

**Item 6.** [`curve_parameter_equation`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveEndomorphism.lean)
now uses the [parameter](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveParameter.lean) obtained from the
same cleared table as the theta and slope calculations. If `y` is
the translated coordinate, retain the terms of `y(pz)` of degree
[congruent to one](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CongruencePart.lean) modulo `I`. This defines
`T` without an auxiliary ordinary Taylor table. In the recurrence
`y′ = 1 + 3x² − a y` we have `x(0) = y(0) = 0`. The
[first cleared step](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedTangent.lean) therefore gives tangent
`p`, and the selection preserves it.

The [finite test](tests/curve_parameter.py) uses the inert exponents
at `p = 3` through degree 17. For `a = 0`, the unscaled coefficient
of degree 9 is `2/15`. Hence `b = (3^9−3)(2/15) = 2624` is a unit
at 3. For both `a = 0` and `a = 3`, the test computes the degree 17
term over the rationals and checks the endomorphism identity modulo
`3^34` against the cleared table. It also checks exact division and
the resulting residue equation.

**Why the curve choice matters.** In the same scalar calculation
with `π = p`, `ν = p²`, the first nonlinear row requires
`p^ν b = (p^ν−p) T_ν`. For `(p,a) = (3,1)` or `(5,0)` the right
side fails divisibility by `p^ν`. The recurrence alone cannot
supply the endomorphism. We still need the CM construction giving
the signed unit, gaps and identity at every required degree,
as well as the logarithmic rows and the other open inputs above.

## Changing the translated coordinate through `881a56495`

**Item 6.** [`curve_coordinate_equation`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveCoordinateEquation.lean)
proves the dilation and lifted parameter equation using two
polynomials over the finite coefficient algebra. Write `y` for the
[full translated coordinate at pz](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveCoordinate.lean) and `T`
for its part in degrees congruent to one modulo `I`. At cutoff
`d ≥ 1` and precision `p^(2d)`, the coordinate inputs are

- `T = H(y)` with `H(X) = X − E(X)` and `E` of order at least two.
- `y(Pz) = f(y)`.

The following steps take place in iPRA.

1. [Iterate](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/InverseIteration.lean) `V₀ = 0`,
   `Vᵢ₊₁ = X + E(Vᵢ)` modulo `X^(d+1)`. Agreement of
   [prefix codes](../../../Derivations/Lean/IPRADerivations/Foundations/SequenceTruncation.lean) gives a quantifier-free
   induction proving [`V_d(T) = y`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/InverseEvaluation.lean).
   [Conjugating the action](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/FilteredCoordinate.lean) gives
   `T(Pz) = g(T)` for the computed `g = H(f(V_d))`.
2. [Selection commutes with substitution](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CongruenceEvaluation.lean)
   at `T`. Apply it to the equation for `g`. For `I ≥ 2`, the
   [first two possible degrees](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/ProgressionGap.lean) are `1` and
   `I+1`. The [tail](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CongruenceRescale.lean) is computed by
   cutting off the selected series below `2I+1`.
3. [Legendre's formula](../../../Derivations/Lean/IPRADerivations/Combinatorics/FactorialValuationBound.lean) gives
   `v_p(j!) < j` for positive `j`. Thus every positive
   [clearing weight](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaWeightFactor.lean) contains a factor of
   `p`. The [whole parameter](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveDivisibility.lean) is divisible
   by `p` and has tangent `p`. Comparing degree one allows
   [replacement of the linear term](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RescaleTangent.lean) by `Pz`
   after substitution. This proves the
   [sparse equation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveAction.lean) without cancelling `p`
   or assuming uniqueness of the outer polynomial.

[Finite tests](tests/sparse_substitution.py) recover `H` and `f`
over the rationals for `p = 3`, `a = 0, 3` through degree 17.
They verify every inverse prefix and the transferred action modulo
`3^34`. They also exhibit distinct solutions at finite precision
and a case where divisibility of the tangent alone would be insufficient.

**Remaining inputs.** We still need a uniform CM construction of
the packet and the two coordinate identities. The theorem assumes
that the normalized multiplier `P` and a unit `b` with inverse `J`
satisfy `P J + X^I = 0`. It tests `g_{I+1} = b` when that row is in
range. Establishing the unit and this test, the logarithmic identities,
and the remaining local and global determinant estimates is still open.

## Choosing the lift from a residue through `73e4eb95e`

**Item 6.** [The two prime theorems](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaPrimeCurve.lean)
derive the packet, dilation and lifted parameter equation from
[tests on the original curve](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaScalarCurve.lean).
Fix a prime `p`, a cutoff `d ≥ 1`, a scalar `b` nonzero modulo `p`
and `q = p^(2d)`. Compute [the inverse](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/PrimePowerInverse.lean)
`j = b⁻¹ mod q`. Write `X` for the generator of the
[binomial algebra](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaWeightedRoot.lean) modulo `q`.

| Branch | Width `I` | Degree `D` | Relation | Multiplier `P` |
|---|---|---|---|---|
| [Inert](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaWeightedPacket.lean) | `p²−1` | `I` | `X^D = −p j` | `p` |
| [Ramified](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSignedAction.lean) | `p−1 ≥ 2` | `2I` | `X^D = −p j²` | `−b X^I` |

Both choices give `P j + X^I = 0` exactly. In the ramified case
[`P² = −p`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/OppositeSquare.lean) holds at full precision.
The proof of the [complementary factor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSignedAction.lean)
uses the chosen inverse pair.

For the full translated table `y` and the selected part `T`, supply
`T = H(y)` and `y(Pz) = f(y)`, where `H(z) = z − E(z)` and `E` has
order at least two. When `I+1 ≤ d`, the only further test on `f`
is that its image modulo `(p, X^I)` agrees with `b z^(I+1)` through
degree `I+1`. This is equality in the **whole** truncated algebra
`𝔽_p[X]/(X^I)`. At a smaller cutoff the test is vacuous.

1. The [tangent-one change of coordinates](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CoordinateMapLeading.lean)
   preserves the [first possible row after projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCoordinateResidue.lean).
   Write `c` for the actual degree `I+1` coefficient of the conjugate.
2. [Rescaling](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/OffsetRescaleCoefficient.lean) keeps `j c` at that
   degree and extracts `X^I` from the higher tail. The factor `j c`
   [projects to one](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaResidueAction.lean) because `c` and `b` have
   the same image. We do not require `j c = 1` modulo `q`.
3. [The sparse equation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaResidueEquation.lean) and
   [the curve calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveResidueEquation.lean) give
   `A(z) = Y(pz)` and `Y = z + Y^(I+1) + X^I W` for computed `Y,W`.

[Finite checks](tests/residue_lifts.py) use `p = 3`, `d = 17` and
`a = 0, 3`. For `a = 0`, the conjugate has coefficient 2624.
Lifts 2, 5 and 2624 give distinct binomial relations, and all three
give the claimed reduced equation. The tests also check the ramified
square with a nonzero high coordinate in the actual row, and show
why lower terms must vanish in the projected test.

**Open arithmetic.** The identities and residue test must still be
proved uniformly for the intended CM curves in the chosen algebras.
These results supply the local parameter calculation conditional on
those inputs. The logarithmic identities, the comparison with the
reduced forms, and the global rank and norm estimates remain open.

## Computing the coordinate by a cyclic action through `ade996aac`

**Item 6.** The [ramified](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSymmetry.lean) and
[inert](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertSymmetry.lean) theorems now compute the change of
coordinate. Supply two polynomial actions on the full translated
table `y`, at the same precision as above.

- `y(Pz) = f(y)` with the projected test on `f` as before.
- `y(Zz) = g(y)` for one separated generator of order `I`. This
  identity can be taken in an extension in the inert case.

The [averaging seeds](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/OrbitSeed.lean) use the same lifted scalar
or inverse norm residue as the twist calculation. [Iteration](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RescaleIteration.lean)
gives `g^∘i(y) = y(Z^i z)` including the zeroth iterate. Thus the
[polynomial in the outer variable](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/OrbitAverage.lean)

`C(t) = I⁻¹ ∑_{0 ≤ i < I} Z^(−i) g^∘i(t)`

satisfies `C(y) = T` by [character averaging](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CharacterAverage.lean)
and [inversion of the order](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/OrbitProjection.lean). For a
[symmetry in an extension](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveSymmetryDescent.lean), the
forward map preserves products. The projection back to the base
must be a retraction on normalized elements and
[linear over the base](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/LinearRetraction.lean).
This suffices to [descend evaluation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/LinearEvaluation.lean)
since each power of the argument comes from the base.

The [translated coordinate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTranslatedInitial.lean) is divisible
by `p` with tangent `p`. Since `T` has the same constant and
linear terms as `y`, [normalization](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CoordinateNormalization.lean)
replaces the first two coefficients of the outer polynomial by
zero and one after evaluation. This produces `H(t) = t − E(t)`
with `E` of order two or higher,
[directly](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/OrbitCoordinate.lean) or [after descent](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/OrbitDescent.lean).
The [curve criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveSymmetry.lean) therefore needs no
separately supplied `H`.

[Tests](tests/orbit_coordinate.py) at `p = 3` use an eighth root in
a quadratic extension modulo `3^34` and compare all eight iterates
with rescalings. The projected polynomial agrees with the one
obtained by rational inversion for `a = 0, 3`. A scalar example at
`p = 7` perturbs the tangent of the generator by `7^25` modulo
`7^26`. The average has the wrong tangent, and both it and its
normalization give the correct selected series.

**Still open.** The two action identities, residue conditions and
the inert extension maps need uniform arithmetic realizations on
the intended CM curves. The logarithmic twist, reduced comparison
and global determinant estimates remain separate obligations.

## Recovering one translated coordinate from the other through `80b2f9466`

**Item 6.** Let `X, Y` be the translated coordinates from the
differential system in [CurveHistory](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveHistory.lean).
The [raw derivative identity](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveCubic.lean) uses binomial
convolution. The calculation is

```
(Y² + aXY)′ = (2Y + aX)Y′ + aX′Y = X′(1 + 3X²) = (X + X³)′.
```

The coefficient unit acts on the linear `X` in the generic statement.
The two constant terms vanish. These facts identify the full tables
because differentiation of raw derivatives shifts the index by one.
The [product rule](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ProductRule.lean) and
[associativity](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/BinomialProduct.lean) hold even at orders divisible
by the modulus.

[Clearing the cube](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDerivativeCube.lean) requires applying the
factorial weight product rule twice. This gives the
[ordinary cubic](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaClearedCubic.lean) for the computed series at
`pz` modulo `p^k`. Apply the [iteration](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CubicIteration.lean)

```
R₀(t) = 0
Rᵢ₊₁(t) = t² + at Rᵢ(t) − Rᵢ(t)³  mod t^(d+1)
```

to the cleared table. [Each step](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CubicPrefix.lean) gains one
coefficient, so [the final evaluation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CubicEvaluation.lean)
recovers `X`. In particular,
[`translated_x_polynomial`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTranslatedCubic.lean) proves
`X(pz) = R_d(Y(pz))` through degree `d ≥ 1`. The tangent of `Y(pz)`
is `p`, which need not be invertible. The same construction works
at `p = 2`.

[Checks](tests/translated_cubic.py) compare the outer polynomial
against inversion over the rationals at the original unit tangent.
They also give distinct polynomials with the same value after
clearing. The theorem identifies a value, without claiming
uniqueness of the outer coefficients from that value.

This computes the other coordinate for use in addition and isogeny
formulas. The action identities and the leading coefficient test for
the intended CM data, the logarithmic identity, the reduced comparison
and the global estimates are still open.

## Euler addition for the computed derivatives through `6a7760fc6`

**Item 6.** For the translated cubic, take `(x,y)`, `(z,w)` and `(X,Y)`
from [one history](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveHistory.lean) by multiplying the
derivative of order `i` by `r^i`, `s^i` and `(r+s)^i`, respectively.
Write products as binomial convolutions. Then
[`curve_addition_derivation`](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveAdditionDerivation.lean)
proves both identities in iPRA through any degree `N` after applying the
coefficient unit.

```
t = xz                  L = 1 − t                   u = xw + yz
L² X = (1+t)(x+z) + 2yw + au + a²t
L³ Y = L((1+t)(y+w) − ayw) + ((3+t)(x+z) + a²t)(u + at)
```

The [speed change](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveRescale.lean) works for every coefficient
of the algebra. Doubling is the case `r = s`. The only hypotheses
of the derivation are the coefficient bounds `2 ≤ q`, `1 ≤ F` and
`R < q^F`. The coefficient system supplies the modular arithmetic.

For the proof, let `V,W` be the differences between the two sides.
The [derivative identities](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/EulerErrors.lean) give
`L V′ = L W′ = 0` when `V = W = 0` at the current precision. Since
`L(0) = 1`, the [next coefficient](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableCancellation.lean)
of each error is zero. A [bounded induction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/EulerInduction.lean)
on one equality of pairs proves the result. This works at orders
divisible by the residue characteristic. The [ring](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableRing.lean)
used in this calculation identifies codes by provable equality of
their reductions in the given iPRA context.

The [checks](tests/euler_addition.py) also evaluate the formulas
after clearing by `p^i/i!` and compare against a rational recurrence.
The transfer of addition to ordinary coefficients, construction of
the required CM actions, their leading terms, the logarithmic identity
and the global estimates remain to be proved.

## Positive integer actions through `eff150b4c`

**Item 6.** Let `Y(z)` be the second translated coordinate and write
`T = Y(pz)`. At any precision `q = p^k ≥ 2`, through degree `d ≥ 1`,
[`translated_scalar_action`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTranslatedScalarAction.lean)
gives the following equation in iPRA for every positive integer `m`.

```
Y(mpz) = F_m(T)    mod (q, z^(d+1))
```

The [program for F_m](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ScalarAction.lean) takes the modulus,
coefficient packet, curve parameter, degree and multiplier. It
does not read the coefficients of `Y`. Start at the outer point
`(R_d(t), t)` from [cubic iteration](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CubicIteration.lean).
Repeatedly add this same point by [Euler addition](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryAddition.lean).
The denominator has constant term one at every iteration. Its inverse
is computed by [a power](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryInverse.lean) in the finite ring.

The proof [transfers the product](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDerivativeMap.lean) by the
weights `p^i/i!`, [identifies the two columns](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDerivativeMapRows.lean)
and obtains the [ordinary addition law](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTranslatedAddition.lean)
without cancelling `p`. [One induction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTranslatedMultiples.lean)
keeps both coordinates and proves the statement for a multiplier
given by an iPRA term.

This removes a separate action hypothesis in each local criterion.

* [Inert](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertScalar.lean). Use `F_p` itself as the endomorphism.
  When `p² ≤ d`, its projection must still vanish below degree `p²`
  and have the prescribed scalar coefficient there. The action of the
  generator in the extension and the extension data are still needed.
* [Ramified](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedScalar.lean). The generator lift is a positive
  scalar, so its polynomial is computed. The order test and the
  action of the ramified endomorphism with its residue test remain.

[Checks](tests/scalar_action.py) compare both outer polynomials against
rational inversion and test the evaluated identities separately.
For `p = 3`, `a = 0` and modulus 9, the polynomials for 8 and −1
differ by `6t^9` through degree 9. Their evaluations on `T` agree.
The residue test must therefore refer to the chosen polynomial.
At `a = 0` the first surviving terms modulo 3 and 7 occur in degrees
9 and 49 respectively, whereas modulo 5 the first occurs in degree 5.

The two remaining non-scalar actions, the arithmetic tests on the
intended CM data, logarithmic identities, reduced comparison and
global estimates are still open.

## The size bound from column norms (14 December)

The outline of Section 10 obtains the logarithmic size of `Q` in the step
`under_of_columns`: Hadamard's inequality for `Q = det(Yᵀ H Y)`, caps for
the columns, and the product rule for logarithms. The repository had
Hadamard's inequality for weighted Gram tables of row tables only. Seven
modules connect it to the rational matrix of the criteria
`rh_of_gram_norms` and `rh_of_reserved_ceilings`. They are general statements. None concerns an actual
family.

| Module | Statement |
|---|---|
| [`RationalGramFrame`](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramFrame.lean) | The metric `H` is presented by a frame: a table of `b ≥ 1` rows with natural row weights whose weighted Gram determinant is `det H`. Then `det(Yᵀ H Y)` is the weighted Gram determinant of the columns of `Y` read in the frame. It is nonnegative and at most `L^r · M^(m-r)` for caps `L` on the weighted squared norms of the first `r` framed columns and `M` on the others. |
| [`RationalGramHadamard`](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramHadamard.lean) | The coordinate case: `det H` is the product of the weights and the rows are the coordinates. |
| [`RationalGramBound`](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramBound.lean) | For caps `a/b` and `c/e` the determinant satisfies `bounded (embed Q) (a^r · c^(m-r)) (b^r · e^(m-r))`. |
| [`RationalGramDiagonal`](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramDiagonal.lean) | The diagonal matrix `D` of the weights, nonsingular for positive weights. For a square rational `L` the metric `Lᵀ D L` has the frame `L`, so the bound needs caps on the columns of `L Y` only. Every positive definite rational form has this shape. |
| [`RationalGramCertificate`](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramCertificate.lean) | A metric given by its own table has the frame `L` when its cells equal those of `Lᵀ D L`. Its code and all other matrices are unchanged. |
| [`TerminalDeterminantGramCap`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantGramCap.lean) | The step to `under`: if `D·log` of the two caps is at most `α` and `β`, then `D·log\|Q\| ≤ γ` for every `γ ≥ s·α + (m−s)·β`, and `Q ≠ 0` for the metric `Lᵀ D L` with positive weights and nonsingular `L`, `Y`. |
| [`TerminalDeterminantGramCeiling`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantGramCeiling.lean) | The step to the comparison of `ceilingNorms`: with `U/V` the product of the caps, `U·bot ≤ top·V` gives `\|num Q\|·bot ≤ top·den Q`. No logarithm of the caps is taken. |

The two caps match the split of Section 9 into selected and auxiliary
columns. A cap for each column separately would need a version of the
mixed bound with a list of caps. All seven modules were compiled here
against stored objects of their imports. Their theorems depend on
`propext`, `Classical.choice` and `Quot.sound` only.

Not done for this step: the two criteria that feed `certified_under`
into `gramNorms` and `certified_ceiling` into `ceilingNorms`; a matrix `L` for the metric of an actual family; and the
caps themselves, which are the shortness estimate of item 5. The
[follow-up report](../rh_ipra_frontier/README.md) takes up the same step
in its Sections 10.3 and 14.1.

## Inert generator actions through `725bb53ef`

**Item 6.** Suppose the extension has a speed α with a polynomial
`g` describing its action on the translated parameter `Y`.
For positive integers ℓ and m, put `Z = ℓ + mα`. Work at precision
`q = p^k` through degree `d ≥ 1`. The [new criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertLinear.lean)
constructs the action at the lift of `Z` from `g`.

1. [Compose](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ActionComposition.lean) to obtain `g(F_m(t))` at
   speed `mα`, where `F_m` is the integer multiplication polynomial.
2. [Add](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTranslatedActionSum.lean) the action `F_ℓ` at speed ℓ.
   The [two first coordinates](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/PointActionSum.lean) are obtained
   by evaluating the same cubic recovery polynomial. Call the new
   second coordinate `h`.
3. [Iterate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTranslatedLinearAction.lean) the substitution by `h`
   exactly `q^k` times. It now acts at speed `Z^(q^k)`.

[Changing the coefficient ring](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTranslatedMap.lean) before
forming the curve gives the same parameter as mapping the base
parameter. This uses the [raw recurrence](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveMap.lean) and
[the weights on each derivative](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveWeightsMap.lean).

[An example](tests/linear_action.py) uses `a = 0`, `p = 3`,
`k = 18`, `d = 9` and `α = i`. Here `g(t) = it`. The test compares both
actions against direct rescaling in the Gaussian integers modulo
`3^18`. The lifts of `1+i`, `2+i` and `1+2i` have order eight. The lift
of `3+i` has smaller order.

The example uses a special curve. The general CM action at α,
the split coefficient maps and the residue conditions for the
intended family remain open. The [Kummer identities](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/EulerKummer.lean)
eliminate both second coordinates from the product of the two
first coordinates at a sum and a difference. The degree bound for
multiplication by the prime still needs a proof.

## One derivative in the inert case through `3a6172dce`

**Item 6.** The new [inert criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertResidue.lean) asks for a
single congruence on the raw curve history. Put `m = p²` and let
`A` be the mth derivative at zero of the second coordinate before
substituting `pz`. The history can [stop at m](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveHistoryPrefix.lean).
For the proposed leading coefficient `B`, test the following when
`m ≤ d`.

```
A + p^p B ≡ 0   mod p^(p+1)
```

In the coefficient packet, the congruence means divisibility by
`p^(p+1)` of the sum computed at precision `p^(2d)`. It does not
assume that an arbitrary quotient representation can be reduced
to a smaller one. Below degree `m` there is no derivative test.

**Why this suffices.** Let `k = 2d`. Filter the translated parameter
at `pz` to degrees congruent to one modulo `m−1`, obtaining `T`.
Use the orbit average to change coordinates. This gives
`T(pz) = G(T(z))` for the conjugate `G` of multiplication by `p`.
At degree `m`, [the support and tangent](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CongruenceRow.lean)
give the [following equality](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ScalarGap.lean) modulo `p^k`.

```
p^m T_m = p^m G_m + p T_m
```

Multiply by `p^(k−1−m)`. The left side vanishes because every
coefficient of `T` is divisible by `p`. The [input test](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ScalarCoefficient.lean)
`p^(k−m) T_m + p^(k−1) B = 0` now gives
`p^(k−1) G_m = p^(k−1) B`.
[Cancel after projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaScalarInput.lean) to get the row
required by the [residue equation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaResidueEquation.lean).
This [argument on the curve](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveScalarInput.lean) bypasses the
order test on the unfiltered multiplication polynomial.

**Removing the weight.** The filter [keeps degree m](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertDerivative.lean),
so `T_m = w A` with `w m! ≡ p^m` modulo `p^k`. Write
`m! = p^v u`. We have [v = p + 1](../../../Derivations/Lean/IPRADerivations/Combinatorics/FactorialPrimeSquare.lean) and
[m + v ≤ k](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/PrimeSquareInput.lean). Multiply the weight identity
by `p^(k−m−v)`. This gives
`u p^(k−m) T_m = p^(k−v) A`. The [unit computation](../../../Derivations/Lean/IPRADerivations/Combinatorics/FactorialSquareUnit.lean)
gives `u ≡ 1` modulo `p`. Thus the displayed raw congruence implies
the [input test](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RawScalarInput.lean) by cancelling only the unit.

[Scalar examples](tests/inert_derivative.py) compare the weighted
and raw tests at two precisions, including cases where no choice
of residue works. For `a = 0` they give `B = −1` at 3, 7 and 11.
At 5 and 13 the derivative fails divisibility even by `p^p`.

The actual raw congruence for the CM family remains to be proved,
along with the action at α, the split maps and the generator tests.
The ramified criterion is separate. Its scalar leading coefficient
assumption still needs justification for the chosen model.

## Rational actions and theta addition through `3f9674b7c`

**Items 6 and 7.** The [frontier report](../rh_ipra_frontier/README.md)
proposes using the same map for the action and the theta quotient.
The [translated action](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTranslatedRationalAction.lean)
takes polynomial tables for the numerator, denominator and
velocity multiplier. It supplies the symmetry used by the
[inert criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertPolynomial.lean).
The norm, generator, split coefficient maps and congruence on
the derivative at p² remain inputs.

The [addition law](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTranslatedThetaAddition.lean)
on the cleared history reads

```
T(r+s) T(r−s) = T(r)² T(s)² (1 − x(r)x(s)).
```

Here each argument means the same variable rescaled by that speed.
The [proof on raw tables](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/EulerThetaAddition.lean)
uses both Euler additions. Put D = 1 − x(r)x(s) and let Q be
the difference of the negative logarithmic derivatives of the
two theta products. Then D D″ − D′² = −D² Q′. The initial values
and [linear uniqueness](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableLogDerivative.lean)
give DQ + D′ = 0 and then the displayed identity. This argument
also works in characteristic two.

[Regression tests](tests/euler_theta.py) exercise the identity
over rings with zero divisors, perturb its last row and check
the degree-seven theta quotient modulo 37² and 53².

## From one polynomial to the integral twist through `8598b4079`

**Items 6 and 7.** Write T for the theta series with the constant
term of its logarithmic derivative's derivative set to zero, and
Q(h) for exp(p h t²). For F(t) = T(pt) Q(h) the
[polynomial factor theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveSeriesFactor.lean)
gives the following identity, also after rescaling t by X.

```
F(zt) = F(t)^j P(x(pt)).
```

The [raw quotient](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTranslatedThetaQuotient.lean) has
an extra factor G(pt) with G′ = −e t G. For −e = 2u the
[weighted Gaussian](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaGaussianRows.lean) is Q(pu).
Thus pu + z² h = j h absorbs the correction. The identities
use integral tables throughout, even when 2 or a factorial
is a zero divisor.

The [degree-seven test](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticThetaTest.lean)
takes k² = 7, i² = −1, a² = 3k, z = ik and 14b + e = 4k.
At b = 0 and p = 7 take e = 4k, u = −2k, h = −k.
[Regression tests](tests/gaussian_quotient.py) check this factor
identity in a ramified ring, perturb h, and test the Gaussian
at four primes. The exponent 7 has no inverse modulo 7, so this
example alone cannot supply the twist.

For the [integral twist](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveDilationTwist.lean),
one symmetry and the filtered dilation give
[index divisibility](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveDilationIndex.lean) after
undoing the coordinate change. Substitution carries the dilation
through x and P. The [quotient calculation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TwistQuotientFactor.lean)
then uses an inverse of j modulo q^(d+1). The required generator,
inverse, scalar identities, polynomial test and dilation are
hypotheses. A uniform family of such data remains to be constructed.

## The two inert tests through `a0a310c35`

[The degree-seven theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertSeptic.lean)
gives the parameter packet, curve dilation and integral twist
of the mapped series in one embedded conjunction. Its four
coefficient tables are checked through degree twelve for A, B, C
and degree three for P. The more general
[polynomial criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertPolynomialTwist.lean)
works with any speed α satisfying α² = −δ, with p odd and p ∤ δ.
The scalar, extension, generator, inverse residue and degree-p²
derivative conditions are still required. In particular this
argument does not handle the ramified prime 7 for δ = 7.

**One map suffices for mixed speeds.** Write F for the corrected
curve series and let α be the speed of the map. In the truncated
jet ring define

```
H(l,m) = F((l+mα)t) / F(t)^(l²+δm²)
C      = H(1,1)
U(l,m) = H(l,m) / C^(lm).
```

The input at α gives H(0,1). The other three starting values of
U are one. Both exponents obey the parallelogram identity, so
[theta addition](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveSeriesAddition.lean)
propagates divisibility of U along either coordinate. In
[the embedded induction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveMixedGrid.lean)
the quantifier-free test compares a table with the dilation
of its computed quotient. The induction carries two neighbors
at a time. First take rows 0 and 1, then any column.

At (δ,1) compare α − δ with (1 + α)α. The
[composition identity](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/MixedRatioSpecial.lean)
gives C^(2δ) times two factors already known to be dilations.
Cancel the principal factors and use the inverse of 2δ modulo
the principal unit period to recover C. Thus
[every H(l,m)](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveGridRatio.lean)
is a dilation. No new differential test is needed at l + mα.

**Lifting the speed.** Put Z = l + mα and j = l² + δm².
If F(Zt) = F(t)^j W(pt), then the correction before dilation
at step i+1 is W(t)^(j^i) times the previous correction at Zt.
[Iteration](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RescaleFactorPower.lean)
uses this formula at each step. With q = p^k and d+1 ≤ k the
[inverse residue](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TwistLiftInverse.lean)
gj ≡ 1 modulo p suffices for the q^k-th power lift at precision
q^(d+1). The [twist theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveMixedTwist.lean)
uses the resulting factor at the lifted generator.
[Transport of F](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveSeriesMap.lean)
identifies the extension series with the image of the base series.

[Mixed-ratio tests](tests/mixed_theta.py) check 32 lattice points
each at p = 3 and 5, through degree p²−1. At both primes F fails
index divisibility in degree p+1 while the ratios pass. The tests
detect a change to C even after recomputing U.
[Iteration tests](tests/factor_iteration.py) compare direct and
binary composition and detect a wrong exponent at four primes.

Section 7's logarithmic rows, the uniform source of the local data,
and the global comparison remain open.

## Inert logarithmic rows through `59f3752b2`

### What Lean proves

[One extension](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertMatrixTests.lean)
and character suffice for all matrix programs once the joint
inert test has been derived. For the next test, the new
[logarithmic criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLogData.lean)
takes an arbitrary jet H, its projection and the comparisons below.
It returns both the divisibility checks and the projected correction.
A second version obtains the projection from the parameter equation
when H is a leading term plus a multiple of X^I.

Put q = p^(2d), p ≥ 3, I = p²−1, m = p+1, and X^I = pU in
the packet of width I. Write B_j for `slopeTarget`. The
[row comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLogRow.lean)
needed for p < j ≤ d is

    p(j−1) j p^(j−1) X^m H_j = p(j−1) B_j     (mod q).

The factor p(j−1) can be a zero divisor. To see why keeping it
works, put c = j p^(j−1) and t = p(j−1). The
[consecutive-index estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Factorization/PrimePowerConsecutive.lean)
gives c p t < q, even for 2 ≤ j ≤ p. The
[product of the gcds](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Factorization/PrimePowerGcdProduct.lean)
of cp and t with q therefore divides q. Replace t by its gcd using
a Bézout solution, and [transport divisibility](../../../Derivations/Lean/IPRADerivations/DiophantineNumberTheory/LinearCongruenceScale.lean)
at both c and cp. This gives an exact solution at the original
precision. To compare its projection with H, multiply by the
complementary generator power and [cancel only for the residue](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaScaledSlopeResult.lean).
The [low rows](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLogRemainders.lean) follow directly
from the degree filter.

### Constructing the two coefficient arrays

Let T(z) denote the cleared parameter at pz. The
[outer coordinate inverse](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaProjectedCoordinate.lean)
expresses x(pz) as L(T(z)). Put G = [L]_(p−1), where brackets retain
one class modulo I. The [velocity equation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaProjectedVelocity.lean)
is T′ = p B(T), with B(0) = 1 and B supported on multiples of I.
Here B is the velocity polynomial and B_j above denotes the slope target.
At degree I the [tangent calculation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/VelocityLeading.lean)
gives p^(I+1) [t^I] B = p² [z^(I+1)] T. When I+1 ≤ d, the
[same scalar input test at p²](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaProjectedVelocityResidue.lean)
forces [t^I] B to vanish modulo p, in every coordinate.

Write ω = 1/B, χ = −Gω. Let ω_s and χ_r be their coefficients
at sI and p−1+rI. For k = p+rI and j = m+(r+s)I, seek

    A_k = p^(r+1) U^r χ_r / k,
    Ψ_(r,s) = A_k (pU)^s ω_s / j.

Use the [compatible scalar choices](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Factorization/LogWeightScalars.lean),
which solve the two multiplication equations and keep A_k
independent of s. For r+s positive the
[denominator bound](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Factorization/LogWeightGcd.lean) is

    v_p(k) + v_p(j) ≤ r+s + [s=1].

The [coefficient theorem](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/LogWeightRows.lean)
uses ω₁ with its factor of p removed. Each such outer term then
has an explicit factor of p. The term r=s=0 uses the inverse of
p+1 and contributes χ₀/(p+1) when ω₀=1.

### Remaining substitution argument

For the intended construction let Ψ be the sum of the outer terms
at degree j. Take H = Ψ(Y), where J(z) = Y(pz) and XJ(z) = T(Xz).
The identities to formalize are

    Ψ′(t) = A(t) ω(Xt),
    X^(p−1) A′(t) = −p G(Xt) ω(Xt),
    X ω(XJ) J′ = pX.

Together they give X^m (Ψ(J))″ = −p³ X² G(XJ). Its coefficient
at j−2 should give the comparison above by the cleared curve
recurrence. This still requires assembly of the sums, proof of the
identities after truncated substitution, and identification of the
projection with the required reduced series. The uniform arithmetic
inputs, ramified calculation and global comparison also remain open.

[Exact-rational tests](tests/projected_log.py) recover the slopes
through degree 84 at p = 3 and 630 at p = 5. They include the
extra denominator at (p,r,s) = (3,3,1). Canonical division changes
high digits while preserving the cleared slopes at these precisions.
[Scaled congruence tests](tests/scaled_rows.py) perturb the target
by an invisible multiple and check the projected quotient. At
equality in the size bound the test exhibits a changed residue.

## Inert substitution through `285b9fb4e`

The [degree-seven criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertSepticTests.lean)
now returns the slope tests and the projected correction table along
with the parameter packet, dilation and integral twist. It uses the same
input hypotheses as the earlier two-test criterion. In particular the
only test of the raw curve derivative remains conditional on p² ≤ d.

### Why the same hypotheses suffice

The [coordinate change](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertCoordinate.lean)
comes from the lifted symmetry. The [two differentials](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaProjectedDifferentials.lean)
are W = 1/B and χ = −GW. Here B is the selected velocity and G is the
class p−1 part of the horizontal coordinate in the selected parameter.
W is supported on multiples of I = p²−1 and has constant coefficient one.
When d > I the same scalar test at p² permits us to divide W₁ by p,
where W₁ denotes its coefficient at I.
[The precise coefficient law](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaProjectedOmegaLaw.lean)
only reads sI < d. If sI = d then multiplying by a series with zero
constant term kills its contribution to all stored rows. This is why
there is no extra test at d = p²−1.

Write E for the Euler operator z d/dz, Z for the indeterminate,
J = Y(pz) for the dilated divided parameter and X for the generator.
The [dilation calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaProjectedDilation.lean)
gives XJ = T(Xz). In the following equations B, W, χ and G stand
for their evaluations at XJ. Let A and H be the inner and outer sums
at J. The [outer](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/LogOuterVelocity.lean)
and [inner](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/LogWeightRescale.lean)
calculations give the last two identities below.

    X E(J) = p X Z B,      W B = 1,      χ B = −G,
    E(H) = A W E(J),
    X^(p−1) E(A) = p χ E(J).

Put L = X^(p+1) H. Using the first line in each differentiation gives

    E(L) = p X^(p+1) Z A,
    E(E(L)−L) = −p³ X² Z² G.

[The ring proof](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/EulerLogDerivative.lean)
keeps both factors of X. Both sides [absorb reduction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinarySecondReduction.lean),
so [the identity](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryLogSecond.lean)
holds in the embedded calculus for the original coefficient tables.
The [finite-sum theorem](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryLogDilation.lean)
commutes the substitution z ↦ pz with the two sums.

### Reading the two outputs

For j > p the [shifted curve recurrence](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSlopeTargetHigh.lean)
identifies the right side at j with p(j−1) times the slope target.
The left side has the same multiplier on the weighted coefficient
of the outer sum at Y. This proves the [comparison for all rows](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLogRowsSecond.lean)
required by the preceding section.

[Projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLogProjection.lean)
retains only the initial scalar times the (p+1)-st power of the
reduced parameter. When d ≥ p−1, the [scalar](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLogLeading.lean)
is minus the horizontal coordinate at p−1 modulo p. Using the
initial term itself lets [inert_log_data](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertLogData.lean)
cover every d ≥ 1. The [symmetry and derivative version](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertDerivativeLog.lean)
and the [polynomial version](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertPolynomialTests.lean)
supply the same coefficient to the projected correction.

The arithmetic hypotheses of the criterion still need witnesses.
The projected table gives one side of the comparison with the
auxiliary field. The equality of the contracted sums, the ramified
calculation and the global family with its rank and cost estimates
remain open. Neither ordinary RH query follows from this local result.

### Numerical check of a ramified variant

The [ramified tests](tests/ramified_log.py) concern a possible
extension of the argument. Put I = p−1, ρ = X^I, ρ² = pU, UV = 1.
Use χ = −GW with G in class zero and G(0) = 0. For r ≥ 1 and s ≥ 0
the proposed coefficients are

    k = 1+rI,    j = 2+(r+s)I,
    A_r = p ρ^(r−1) χ_r / k,    Ψ_(r,s) = A_r ρ^s W_s / j.

To check the two divisions, write u = v_p(k), v = v_p(j) and
b = s + [s=1]. Suppose ρ W₁ = p Ω. Then put W′₁ = V Ω and W′_s = W_s
otherwise. Invert only the prime-to-p parts of k and j. The remaining
factor for the double sum is

    ρ^(r+1+b−2(u+v)) U^(u+v) V χ_r W′_s.

The test checks 37,248 pairs across eight primes. Only (1,0) and
(1,1) have exponent zero in this range. At p = 3 the bonus when
s = 1 also matters at (4,1).

For the example with k² = 7, a² = 3k, ρ = −k and p = 7,
exact arithmetic through degree 338 gives χ₁ = −3/8 and Ω = 33/16.
The surviving terms are 4 Y⁸ and 5 Y¹⁴ modulo 7. Since Y−Y⁷ = z,
their sum is Y²−z². With 2h = ργ, adding γ z²/2 gives the required
γ(Y²−z²/2) when γ ≡ 2. If γ = 0, the degree-two term vanishes but
the coefficient at eight is still 4. The calculation motivates a
separate compatibility test χ₁ ≡ 2γ. The following section proves the
integration argument and reduces compatibility to one curve derivative.

## Ramified substitution through `3121a1e84`

The [scalar criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedScalarTests.lean) proves three local tests
in iPRA for an odd prime p and d ≥ 1. It gives the packet and dilation,
the integral twist, and the slope tests with their projected correction
table. As in the inert calculation, the result is conditional on curve
data. In the ramified case the prescribed quadratic correction matters.

Take I = p−1, D = 2I, q = p^(2d), ρ = X^I. Write π for reduction
modulo (p, X^I). For a correction h = ρA the extra condition in
[ramifiedCurveRead](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedLogProjection.lean) is

    p < d  →  π(x⁽ᵖ⁻¹⁾(0)) = 4π(A).

Here x⁽ᵖ⁻¹⁾(0) is the derivative stored at index I in the curve history.
The test reads no auxiliary series. If d ≤ p, even this derivative
is unnecessary.

### The scalar seed

Start with a unit b modulo p, the [scalar curve action](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedScalar.lean)
at speed −ρb and a scalar w whose lift has the prescribed primitive
residue. The packet has ρ² = pU and UV = 1. The lift of w supplies the
[coordinate change](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedCoordinate.lean) and the
[twist](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedScalarTwist.lean). The [scalar ratio](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveScalarTwist.lean)
has exponent w², so the twist uses the inverse-square weight and
works for every h. The same seed also gives the
[matrix twists](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedMatrixTests.lean) for all programs.

### The two surviving powers

The [valuation bound](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Factorization/RamifiedLogBound.lean) proves nonnegativity of
the exponent in the preceding numerical check for every index, and
strict positivity away from the two leading pairs for r ≥ 1. The
r = 0 terms also disappear under projection. At s = 1 the inverse
differential needs Ω = ρ W₁ / p. The [calibration](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedCalibration.lean)
uses p+1 < 2d when p ≤ d to prove the exact division and π(Ω) = −1.
The [replacement](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedDigits.lean) is required only for I < d.

The [finite sums](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RamifiedLogSums.lean) use the corrected weights with
no division by p in the coefficient algebra. Their
[second derivative](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryRamifiedLog.lean) specializes to the
[curve equation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedLogSecond.lean) independently of h.
The [two exceptional coefficients](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedOuterLeading.lean) project to
π(χ₁) and −π(χ₁)/2. Wilson's theorem absorbs the sign and the
factorial in [π(χ₁) = π(x⁽ᵖ⁻¹⁾(0))](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedChiHistory.lean).
Writing γ = 2π(A) and Y for the reduced parameter, the two powers
therefore give

    2γ Y^(p+1) − γ Y^(2p) = γ (Y² − z²),      z = Y − Yᵖ.

Add γ z² to the primitive to obtain the raw target γ Y².
The reduced series then halves the quadratic row, giving
γ(Y² − z²/2). This accounts for the factor 1/2 in the numerical
check. The [quadratic adjustment](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedLogReduction.lean) preserves the
second derivative comparison above degree two. The prescribed h
gives the separate [degree-two row](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSlopeTwo.lean).
When d ≤ p, [both higher powers vanish](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedLogShort.lean).

The [resulting table](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedCurveLog.lean) still needs the scalar action,
the residue and correction witnesses and, for p < d, the horizontal
comparison. A choice of A made solely to satisfy this last congruence
would also have to agree with h in the common source. There is still
a separate comparison with the auxiliary field, followed by the global
rank and price arguments.

## A complete local example at seven through `d0d5c8dd3`

For every d ≥ 1 and every auxiliary code S the iPRA derivation
[ramified_seven_tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSevenTests.lean) computes a packet
and proves its dilation, integral twist, logarithmic slope tests
and projected correction. It has no hypotheses about the curve,
the lift of the generator or the horizontal read. In the theory
of any model element [ramified_seven_matrix](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSevenMatrix.lean)
gives the projected correction and `slopeInputs` for every matrix
program, with all of the curve data chosen before the program.

### Recovering the horizontal row

The argument for an arbitrary prime uses the [theta identity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedThetaMap.lean)
with speed α divisible by ρ, α² = −p and constant −4ρA.
Suppose d > p. In the table of derivatives write xⱼ, yⱼ for
the derivatives at zero. The [dilation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedPrimeTangent.lean)
gives [ρ yₚ = −p modulo pρ](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedPrimeCalibration.lean).
The derivative of the denominator P must have a factor ρ.
This follows, for instance, from P = 1 + ρQ.

In a product of divided powers of positive order with a second
series, only the endpoint at p contributes to row p modulo p.
Keeping the factor ρ in the [logarithmic derivative](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TablePrimeLog.lean)
gives the stronger modulus pρ. The [prime row](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurvePrimeTheta.lean)
of the theta identity then gives

    p xₚ₋₁ = 4p A + pρ Z

for a table Z. [Cancelling p in the packet](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaPacketCancelTable.lean)
loses one digit. There is still enough precision to give the
[horizontal read](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedCurveRead.lean) modulo (p, ρ). The
argument does not cancel p as a unit of the coefficient ring.
For d ≤ p the read is vacuous.

### Specializing the coefficients

The [change of marked point](../rh_ipra_frontier/septic_descent.md)
gives a model with ρ = X⁶, ρ² = −7. Take α = −ρ, w = (1−ρ)/2,
A = (1−w)/2 and h = ρA. The [coefficient](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSepticCoefficient.lean)
has 2a² = 15 − 3ρ and a ≡ 2 modulo ρ. The
[scalar action](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSepticAction.lean) and the
[theta read](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSepticRead.lean) use the same arrays. In particular
the motion reduces to seventh power on y as well as x.
The [scalar separation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ScalarSeparation.lean) uses the inverse
of 1 minus a nonidentity power of the lift. The
[five powers of 3](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/NumeralSeparation.lean) give the required order
six without a hypothesis on the seed.

This is a local calculation for one discriminant and one prime.
It leaves the comparison of the marked theta series with the
prescribed global source, the uniform construction for the
other local rings and the global determinant estimates open.

## Inert and ramified cases for discriminant −7

The [inert derivation at 3](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertThreeComputed.lean) and the
[ramified derivation at 7](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSevenTests.lean) each take only
the hypothesis 1 ≤ d. The terms supplying the auxiliary parameters
are arbitrary. Both results hold internally at the precision selected
by d. At 3 the twist is checked after a quadratic extension.

### What is computed at three

The signed parameter X has degree eight and 2X⁸ = −3. The
[coefficient](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertThreeCurve.lean) satisfies a² = 3K, K² = 7.
This gives a⁴ = 63. The [ninth derivative](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareResidue.lean)
is 174825 and the required congruence follows from

    174825 + 2 · 3³ = 2159 · 3⁴.

For the [extension](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaShiftedEmbedding.lean), let Y = γ² + 1. To prescribe
Y^D = p u, compute all terms of (γ² + 1)^D below degree 2D in an
auxiliary packet. The new relation sets γ^(2D) equal to p u minus
these terms. Each smaller even power has the same basis vector in
both packets. This proves the prescribed relation on Y.

[Evaluation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaMonicEvalHom.lean) sends X to Y. To return to the base,
evaluate the even coefficients at X − 1 and discard odd powers.
The [module law](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaEvenLinear.lean) holds for multiplication by the image of
every base element. No inverse of 2 is used in this projection.

At 3 and D = 8 the new packet has degree 16. The
[lift](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaShiftedThree.lean) gives i² = −1, and the [correction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticThreeTransport.lean)
gives 7h = −3K. Use α = iK, e = 4K and w = −2K in the original
degree-seven action. The [norm calculation](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticNorm.lean) for
1 + α and the [four polynomial tables](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticTables.lean) now give the
inert tests. The returned logarithmic coefficient is in the base.
The [matrix consequence](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertThreeMatrix.lean) uses one choice of
the extension, speed and correction for all matrix programs.

### What is computed at seven

For arbitrary positive precision k the same extension construction
gives X¹² = −7 in degree 24. Compute T = X³, i² = −1 and η² = i.
The [two curves](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CommonSepticCurves.lean) use T⁴ = −7 and η⁴ = −1.
The [marked series comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaShiftedSeven.lean) computes the speed
and multiplicative factor relating their ordinary theta series
through any prescribed degree. It works with X as the rescaling
parameter even though X is nilpotent.

For an arbitrary odd prime, [the ramified criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedPrimeTests.lean)
now computes the scalar generator by [bounded search](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/PrimitiveResidue.lean).
It still asks for a compatible point action, theta identity and
denominator data.

### What is still missing

The calculated series have to give the prescribed global
coefficients after restriction and summation. The field comparison
must respect the [order of summation and projection](../rh_ipra_frontier/README.md#keep-the-coefficient-field-until-the-fourier-sum-is-complete).
The two examples leave the uniform supply of curves and maps, a
common family of short columns, rank, lower bounds and the joint
determinant estimate open.
