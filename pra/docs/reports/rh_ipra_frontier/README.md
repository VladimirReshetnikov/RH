# Ordinary RH in iPRA after the word and determinant proofs

[Report index](../README.md) · [PDF](rh_ipra_frontier.pdf) · [Source](rh_ipra_frontier.tex) · [Earlier report](../rh_ipra_last_mile/README.md) · [Current proof ledger](../../../Derivations/GRH-CLAIMS.md#the-rh-milestone)

The report in `2a23c8401` reviews the proof through `d0a904f4e`,
with an update through `6ec4407de`. It proposes a way to construct
the local input of the determinant proof. The two ordinary queries
remain open. The final sections list the global family, rank and
simultaneous price estimates that a proof still requires.

## Where the determinant proof stands on 14 December 2026

[rh_of_gram_norms](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGramNorms.lean)
is a sufficient condition for the closed iPRA judgment. Its two
hypotheses ask for witnesses at the cutoff and at twice the cutoff.
Each ranges over generated arithmetic models under a growth
condition and a guard. The witnesses can depend on the model and
the query. In either query the local estimates must concern the same
nonzero determinant as the ordinary size estimate.

For the discriminant −7, the [inert example at 3](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertThreeComputed.lean)
and [ramified example at 7](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSevenTests.lean) now supply the three
local tests of section 7 under the single assumption 1 ≤ d. Both
examples construct the curves, the lifts and the corrections. The
[comparison of marked series](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaShiftedSeven.lean) works in a degree-24
extension at 7. The [construction notes](../rh_ipra_last_mile/README.md#what-is-computed-at-three)
describe the degree-16 extension at 3.

The main remaining steps of this route are as follows.

1. Supply compatible curves, maps and reduction data for all
   discriminants and places required by the global family.
2. Identify the computed local products with the restricted global
   coefficients. Preserve the coefficient field through summation.
3. Construct one family with short integral columns, a metric and
   compatible translates. Prove the required rank fraction, nonzero
   determinant and lower estimate using simultaneous choices.
4. Account for every changed row, denominator, exceptional prime
   and rounding loss. Combine the resulting local bounds with the
   size of this determinant at the price computed from its valuations.
5. Discharge both queries. Neither has been discharged.

The [semantic theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryHypothesisDerivability.lean)
explains the quantifier over models. The sentence agrees with RH in
the standard natural numbers. Derivability also requires validity of
its matrix at nonstandard elements of countable models.

## Keep the coefficient field until the Fourier sum is complete

Sections 4 and 5 explain a restriction on the
[rowwise comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaReducedProducts.lean).
In the example at 3, the first visible coefficient of a single form
over the scalar truncated ring has rank one. A nonzero linear reading
of the corresponding field pairing has rank four. Even the sum of
scalar fourth powers gives a symmetric matrix at the words with
multiplicities 3 and 1, whereas the required matrix is asymmetric.
The conditional Lean implications remain valid.

For a general construction, sum the rows over the residue field first.
Then take scalar coordinates of the result. The
[original jet](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaOriginalJet.lean)
interface allows a larger coefficient algebra and a distinguished
element X. Its degree factor uses the ramification index D. In a
presentation by powers of w + X one must recover X itself.

## Reproducing the finite checks

Run these commands from this directory with Lean 4.32 and Python 3.

```sh
lean lean/Euler.lean
lean lean/Frontier.lean
python3 -B tests/four_site.py -v
python3 -B tests/septic_descent.py -v
```

The two standalone files passed. Their eight axiom reports contain
only `propext`, `Classical.choice` and `Quot.sound` or subsets of those.
These are results in Lean's ambient logic. The two files in
[`outlines/`](outlines/) are proposals for the embedded project.
The original commit contains neither the audit archive nor the Python
scripts cited by the report. The [four-site test](tests/four_site.py)
here independently implements the calculations in sections 4, 5 and 8.

* For every nonzero row and all 80 nonzero linear readings over
  the field of order 81, the pairing has rank four. After summation
  the entries at (1,2) and (2,1) are 1 and 0 modulo 3.
* The powers of w + X have rank 32 modulo 3. Solving for X and the
  monic relation modulo 6561 gives X⁸ = 3 in the new basis.
* Expanding the five forms by ordered choices in the fifth cyclotomic
  ring reproduces all 35 degree-four words. The error is 3-integral.
  Four normalized reads are 4374 modulo 6561 and the rest are zero.
  Address 2508 has original coefficient −1/75 and packed X⁴ coefficient
  1836. A changed row of the actual family and its price are still needed.

## Local maps

The [polynomial action](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/PolynomialMapAction.lean)
in the library now takes a certificate in the source derivative ring.
In the notation of section 6, write the rational map as A/B and the
multiplier of 2y + ax as C/B². For an odd map take A = V, B = P² and
C = P(J/α). The proof checks two differential identities before
weighting. This avoids cancellation of the speed in a finite ring.

For discriminant −7 the [degree-two calculation](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/QuadraticCertificate.lean)
uses ω = (1 + τ)/2. It is a separate example from the degree-seven
map at τ. The report's theta quotient also needs a logarithmic
identity. Existence and integrality of the seeds uniformly in the
discriminant remain open.

### A new marked point at seven

The [degree-seven calculation](septic_descent.md) changes the
marked two-torsion point to obtain integral coefficients over the
scalar packet with X¹² = −7. The [finite checks](tests/septic_descent.py)
compare the formulas and their reductions. In the new chart the
y-coordinate reduces to the seventh power. The iPRA derivation
[ramified_seven_tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSevenTests.lean) supplies all three
tests of section 7 at every positive truncation, including the
choice of generator. [The matrix consequence](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSevenMatrix.lean)
uses the same correction for all programs. Relating the marked
theta multiplier to the global word reading remains open.

## The global side: the size bound and the proposed changes

This section was added on 14 December at `c7d5f04a8` by the session that
wrote the Hadamard modules. Sections 10.3 and 14.1 of the report concern
the archimedean size of `Q = det(Yᵀ H₀ Y)`. Section 10.3 cites
`gram_hadamard` and `gram_bounded`, observes that they match the metric
through its determinant only, and proposes to factor
`H₀ = L diag(aᵢ/bᵢ) Lᵀ` and to move the factor into the columns and into
every local witness. The repository now has the same result in a form
that moves nothing.

| What the report asks | In the repository |
|---|---|
| Section 10.3: a diagonal form of the metric with the fee unchanged | [`RationalGramFrame`](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramFrame.lean) bounds `det(Yᵀ H Y)` for a metric presented by a weighted frame. [`RationalGramDiagonal`](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramDiagonal.lean) gives the frame `L` to the metric `Lᵀ D L` (`certified_frame`). [`RationalGramCertificate`](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramCertificate.lean) gives it to any table `H` whose cells equal those of `Lᵀ D L` (`factored_bounded`). The code of `H`, the matrix `Y` and the local witnesses are unchanged, so there are no two fees to compare. |
| Section 14.1, first route: from `0 < \|Q\| ≤ U/V` to `under` at the exponent `h·a` | [`TerminalDeterminantGramCap`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantGramCap.lean): `framed_under`, `certified_under` and `under_weaken`. If `D·log` of the two caps is at most `α` and `β`, then `D·log\|Q\| ≤ γ` for every `γ ≥ s·α + (m−s)·β`. Take `m = hv` and `s = hr`. |
| Section 14.1, second route: the natural cross product for `ceilingNorms` | [`TerminalDeterminantGramCeiling`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantGramCeiling.lean): `cross_ceiling` and `certified_ceiling`. With `U/V` the product of the caps, `U·bot ≤ top·V` gives `\|num Q\|·bot ≤ top·den Q`, and `Q ≠ 0`. The numbers `bot` and `top` are arbitrary, so the theorem does not import the module that computes them from the height. The criterion that feeds it into `ceilingNorms` is not written. |
| Section 10.3: the factorization itself (first positive pivot, Schur complement) | Not written. The modules take `L` and the weights as given. |
| Section 14.1: a separate cap for each column | Not written. The bound has two caps. |

Section 15 lists ten first changes. Change 3 is covered above.
Changes 1 and 2 were implemented in `6df3718e5` and `3f9674b7c`.
The four theorems named in [the outlines](outlines/) now compile
in the library.

## Using the report in the embedded proof

* **Section 3.** [The unsplit estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantUnsplitNet.lean)
  keeps the exact price and bounds the weighted row from above.
  The joint inequality is still an input.
* **Sections 6 and 7.** [Theta addition](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTranslatedThetaAddition.lean)
  holds on the cleared curve at arbitrary speeds. The
  [inert construction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertPolynomial.lean)
  uses the rational action certificate and the derivative congruence
  separately. The [degree-seven identities](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticMap.lean)
  include the theta polynomial of section 6. At k = 0 in
  characteristic seven the translated y-coordinate retains
  a term 4ax⁷ unless it vanishes for a further reason.
* **Sections 6 and 7, polynomial quotient.** The
  [degree-seven certificate](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticThetaTest.lean)
  checks the differential identity with a Gaussian correction.
  The [factor theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveSeriesFactor.lean)
  handles arbitrary exponents. The [twist theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveDilationTwist.lean)
  also needs a generator with an invertible exponent, a compatible
  scalar correction and the curve dilation. See the
  [calculation and tests](../rh_ipra_last_mile/README.md#from-one-polynomial-to-the-integral-twist-through-8598b4079).
* **Section 7, inert tests one and two.** The
  [joint criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertSeptic.lean)
  uses a single degree-seven map for both tests. The
  [mixed ratio calculation](../rh_ipra_last_mile/README.md#the-two-inert-tests-through-a0a310c35)
  explains how the identity at α suffices at l + mα and its
  lift. The arithmetic inputs are now constructed at 3.
* **Section 7, inert test three.** The
  [substitution calculation](../rh_ipra_last_mile/README.md#inert-substitution-through-285b9fb4e)
  gives the [slope tests and projected correction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertLogData.lean)
  from the same coordinate and input test. The
  [joint degree-seven criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertSepticTests.lean)
  supplies all three tests. The comparison with the global source
  remains open.
* **Section 7, ramified tests one to three.** The
  [scalar criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedScalarTests.lean) shares the primitive
  scalar between the dilation and twist. For h = X^(p−1) A the
  [slope calculation](../rh_ipra_last_mile/README.md#ramified-substitution-through-3121a1e84)
  needs only the comparison x⁽ᵖ⁻¹⁾(0) ≡ 4A modulo (p, X^(p−1))
  when d > p. The [prime row calculation](../rh_ipra_last_mile/README.md#a-complete-local-example-at-seven-through-d0d5c8dd3)
  obtains this comparison from the theta map and the dilation.
  The map and its agreement with global data remain to be
  established uniformly.
* **Section 9.** The two [product floor theorems](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingSelectorFloors.lean)
  take either a comparison or a finite source at the changed
  row's trace height. Both require a tariff after subtracting
  the valuation of the multiplying coefficient.

These results implement the two outlines and parts of the local
calculation. Constructing the global family with its rank and
price bounds remains open.
