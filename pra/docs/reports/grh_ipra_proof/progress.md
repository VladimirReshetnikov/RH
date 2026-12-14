# Work on the plan since the report was last rebuilt

Back to [`README.md`](README.md).

The plan for the ordinary Riemann hypothesis and the state of the library on each
of its steps are the last thirteen sections of [`report.pdf`](report.pdf). This
file takes what is done after a rebuild of the report: one section per result,
newest last, with links to the Lean modules. At the next rebuild the sections
here are folded into the report and removed from this file.

How to write an entry:

- Say what the theorem assumes and what it concludes, and what remains an input.
- Link modules relative to this directory, for example
  `../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/<Module>.lean`.
- Put test programs in [`tests/`](tests/) and name them here. Run them from this
  directory: `python3 -B tests/<name>.py -v`.
- `Prf PRAAx [] RiemannIPRA.RH` is not proved. An entry that closes part of a
  step says which part, and what of the step is still open.

The three entries below were written while the report was being rebuilt on
14 December 2026. They are not yet in its sections.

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
extension at 7. The [construction notes](#what-is-computed-at-three)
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
must respect the order of summation and projection (the section of the report on keeping the coefficient field).
The two examples leave the uniform supply of curves and maps, a
common family of short columns, rank, lower bounds and the joint
determinant estimate open.

## Degree seven in the scalar ramified packet: scope for formalization

This replaces the last part of the note of the same name in the report (the
section on the curve calculation, third part).

The [polynomial identities](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/DescendedSepticMap.lean) use only the
quadratic equation for w, the equation for the curve coefficient
and ring arithmetic. The [coefficient tables](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/DescendedSepticTables.lean)
and [two certificates](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/DescendedSepticExplicit.lean) compute the
map and theta data from a code for w. The
[scalar identities](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/DescendedSepticScalars.lean) and
[derivative factor](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/DescendedSepticFactor.lean) explain how the new
mark enters the prime-row comparison. The
[quadratic lift](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/NilpotentSquareRoot.lean) works over a coefficient
system with a nilpotent parameter.

The [ordinary series identity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaShiftedSeven.lean) now realizes the
change of mark at finite precision in the embedded proof. Choose
γ with (γ² + 1)¹² = −7, set X = γ² + 1, and use T = X³. The
[eighth root](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ExtensionRoots.lean) is obtained by correcting γ across
the nilpotent ideal generated by X. The
[squared identity](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryMarkedSquare.lean) and the
[recovery argument](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryRecovery.lean) determine the normalized
multiplier without dividing by X.

The next comparison must identify the resulting local product
with the prescribed global coefficients, including the chosen
differential and the scalar reading after summation. Uniform
constructions for the other discriminants are also needed.

Two statements of the report change with these results. Where it says that the
arithmetic inputs of the inert tests still need to be constructed, they are now
constructed at 3. Where it says that the comparison with the auxiliary field
remains open after the joint degree-seven criterion, read: the comparison with
the global source remains open.

## Summing in an extension before taking scalar coordinates

The [extended comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaExtendedJet.lean) gives another sufficient
condition for the same determinant comparison. For a fixed degree,
let A be the base exponent. Extend coefficients by f. The required
sum identity is

    f(A) = Σ wᵢ Bᵢ.

The individual Bᵢ may lie outside the image of f. A linear map π
must send each Bᵢ to the specified row of the Fourier calculation
over the full residue field. Writing P for projection to width I,
the coefficient compatibility is Pπf = P. The
[weighted sum lemma](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ReductionComposite.lean) applies this equality
on the sum. The [network projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaExtendedProjection.lean)
then uses the existing Fourier calculation. This avoids the
individual scalar lifts discussed in the section on keeping the
coefficient field.

The [cleared exponential](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaExponentialMap.lean) commutes with f at
fixed modulus. The [source calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSourceMap.lean) uses the
image of X and keeps the original ramification degree D. After
multiplication by the degree factor, a [left inverse](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSourceRetraction.lean)
on normalized coefficients returns the product to the base.
It need not preserve products.

The sum identity, compatible maps, field rows and base support
conditions still need witnesses. The equality with the global
coefficients and their integrality are also inputs. Neither
ordinary determinant estimate follows from the projection alone.
