# From the Lean proof of RH to a derivation in iPRA

Back to [`pra/docs/reports/README.md`](../README.md).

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
