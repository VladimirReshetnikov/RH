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

## The period-five projection at three

[quartic_projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaQuarticProjection.lean) derives the projected
coupling at 3 in the embedded calculus. Let q ≥ 2 be a multiple
of 3, take 1 ≤ I ≤ 8 and give distinct labels modulo 5 satisfying
the routing congruences and a routing permutation. Two coefficient
identities remain hypotheses, with f the computed extension.

* The image of the base exponent is the weighted sum in degree 32.
* Modulo 3, each lifted row agrees with its prescribed Fourier
  series at the full width 32, using the image of the edge table.

The theorem computes the matrix, the weights, the extension of
the edge table and the linear map back to width I. It needs no
separate comparison of individual rows in the smaller algebra.

### Computing the root

[Adjoin a shifted square root](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDoubleEmbedding.lean) twice. In the
[degree-32 algebra](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaQuarticEmbedding.lean) the [base parameter](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaQuarticParameter.lean)
is X = Y² + 1 with Y = Z² + 1. For q = 3ᵏ and 2X⁸ = −3,
[quartic_three_fifth](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaQuarticThree.lean) computes the normalized W
for every k ≥ 1. The [first correction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/FifthTrace.lean) gives a
square root of 5 and hence a trace a with a² + a = 1. The
[second correction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/FifthDiscriminant.lean) gives b² = a² − 4.
Then W = (a + b)/2 satisfies W⁵ = 1, the sum through W⁴ vanishes
and 1 − W has a [computed inverse](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/FifthWitness.lean).
[Prime-period separation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/PrimeRootSeparation.lean) gives the other
three inverses in the sense of separation from 1. At k = 1
[the Fourier matrix](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaQuarticRoutes.lean) therefore gives the Gram
identities even though the algebra contains nilpotents.

### Returning to the base

[Expand each routed atom](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLinearAtom.lean) as a list of occurrences
before applying the linear map. This gives [the network identity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLinearNetwork.lean)
after summing. [Extend the coefficient table](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLinearTable.lean) by f
and use [linear_projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLinearProjection.lean) to read the sum.
The [linear observation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLinearResidue.lean) into characteristic p
annihilates multiples of p. This gives [linearity on residues](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaResidueLinearity.lean)
and [a return map](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSplitResidue.lean) from a split extension.
[quartic_return](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaQuarticReturn.lean) uses the two even projections
in reverse order and reduces the answer to the requested prefix.

[quartic_three.py](tests/quartic_three.py) uses the Z power basis
and independently checks the root, the four gap inverses and rank
32 modulo 3 at k = 1, 2 and 8. At k = 8 it contracts the Fourier
forms before taking coordinates and checks all 35 degree-four
reads against [four_site.py](tests/four_site.py). The read includes
the factor (−2)⁴ because X⁸ = −3/2.

These finite checks do not supply the two coefficient identities
in iPRA. The global source comparison, integrality and support
conditions, uniform construction at other places and both
determinant estimates remain open.
