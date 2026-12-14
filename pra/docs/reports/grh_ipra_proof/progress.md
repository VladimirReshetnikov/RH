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
