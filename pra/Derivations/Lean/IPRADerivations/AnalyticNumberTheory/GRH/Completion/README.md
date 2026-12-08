# `GRH/Completion`

Back to [`GRH/README.md`](../README.md).

This directory contains **280 Lean modules** written directly against the 37 work packages of [`grh_ipra_proof_plan`](../../../../../../docs/reports/grh_ipra_proof_plan/README.md) and documented in detail in `sections/completion.tex` of [`grh_ipra_proof_guide`](../../../../../../docs/reports/grh_ipra_proof_guide/README.md). Live additions after the 8 December 2026 report update are tracked in [`GRH-CLAIMS.md`](../../../../../GRH-CLAIMS.md).

## Conventions

- Every module here is a self-contained addition (it imports from the other 12 `GRH/` families and is not imported by them).
- Every open mathematical input is passed as an explicit, named Lean definition (such as `SourceNodeFloor`, `RetainedRootGuard`, `spreadShare`, `columnIdentification`, or `quadratureOverlap`), never hidden as an added axiom or structure field. A theorem's signature shows its exact conditional scope.
- Module doc comments state what the module proves and explicitly note what it does not prove.

## Module groups (by filename prefix)

| Group | What the group establishes |
|---|---|
| `Completion*` | Expresses the final report receiver's input as four local goals and pointwise contracts; derives `Prf PRAAx [] RiemannIPRA.GRH` from four named inputs (`CompletionFrontier.grh_of_floors_and_guards`). |
| `PrincipalSourceFloor*` | Reduces the principal report contract to a floor $|P(z)| \ge 3/2^{m+2}$ on the stored source polynomial (`SourceNodeFloor`). |
| `RetainedCountedMargin*`, `RetainedVertexCap*` | Proves the circle cap for retained-character Taylor tables (`RetainedVertexCapCircle.source_cap`) and reduces the retained report contract to a root guard (`RetainedRootGuard`). |
| `Semantic*` | Proves in the standard model that `RiemannIPRA.GRH` holds iff Mathlib's Dirichlet L-functions have no zero with $\operatorname{Re}(s) > 1/2$ (`SemanticForward.literal_grh_iff_dirichlet_grh`). |
| `PrimeWindowSupply*`, `PrimeWindowTower*` | Unconditionally derives primes $p \equiv 1 \pmod{M^e}$ in every dyadic window of a fixed-base tower with an explicit threshold (`PrimeWindowTowerFinalSupply.tower_supply`). |
| `SelectedLevel*` | Discharges prime-supply hypotheses for the final principal level (`SelectedLevelFinalPrime`); records the remaining discriminant identification (`SelectedLevelDiscriminant`). |
| `SourceCoefficientReduction*` | Proves in one closed derivation that the original marking search succeeds on every valid source input (`SourceCoefficientReductionUniqueSource.source_search_result_closed`). |
| `TerminalScalarReduction`, `TerminalJoin*`, `ShortSideCap*` | Reduces `terminalComparisons` to one scalar inequality $T \le W + 10 U$ (`TerminalScalarReduction.near_bound_of_scalar`) and exposes the lattice/covolume/completion route leaves as named hypotheses. |
| `EffectiveIndex*` | Derives a power-of-two bound for the effective index product and pays the index charge from the translate count. |
| `SpreadSelection*`, `SpreadDecayLog*`, `SpreadWeightLog*` | Formalizes greedy translate selection on a rank sequence: rank fraction, translate count, and the logarithm inequality at the actual weight base (`SpreadWeightLogNear.near_selection_of_first_step`). |
| `FinitePolePilot*`, `ActualLaplace*`, `ActualSchedule*` | Finite continuation step for positive quadratures, backward-demand iteration, box contradiction, and concrete schedule on the prime-remainder Laplace quadrature. |
| `NearRows*`, `NearRowsBlock*` | Derives the positivity input (`nearRows`) of the Laplace quadrature from the cofinal estimate inside one scale block (`NearRowsBlockGrid.near_rows_of_block`). |
