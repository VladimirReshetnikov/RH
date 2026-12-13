# `GRH/Completion`

Back to [`GRH/README.md`](../README.md).

This directory contains **296 Lean modules** written against the 37 work packages of the unified report [`grh_ipra_proof`](../../../../../../docs/reports/grh_ipra_proof/README.md). Live additions are tracked in [`GRH-CLAIMS.md`](../../../../../GRH-CLAIMS.md).

## Conventions

- Every module here is a self-contained addition (it imports from the other 12 `GRH/` families and is not imported by them).
- `Prf PRAAx` is a Lean `Prop`, so proving a `Prf PRAAx` theorem only requires proving the *existence* of an iPRA derivation in Lean's classical metatheory (`[propext, Classical.choice, Quot.sound]`); explicit proof terms are not required (as in the maximal-consistent-extension `Terminal*Context*` modules).
- Every open mathematical input is passed as an explicit, named Lean definition (such as `SourceNodeFloor`, `RetainedRootGuard`, `spreadShare`, `columnIdentification`, or `quadratureOverlap`), never hidden as an added axiom or structure field. A theorem's signature shows its exact conditional scope.
- Module doc comments state what the module proves and explicitly note what it does not prove.

## Module groups (by filename prefix)

| Group | What the group establishes |
|---|---|
| `Completion*` | Expresses the final report receiver's input as four local goals and pointwise contracts; derives `Prf PRAAx [] RiemannIPRA.GRH` from four named inputs (`CompletionFrontier.grh_of_floors_and_guards`). |
| `PrincipalSourceFloor*` | Reduces the principal report contract to a floor $|P(z)| \ge 3/2^{m+2}$ on the stored source polynomial (`SourceNodeFloor`). |
| `RetainedCountedMargin*`, `RetainedVertexCap*`, `RetainedSourceClearance*`, `RetainedMeshFloor*` | Proves the circle cap for retained-character Taylor tables (`RetainedVertexCapCircle.source_cap`) and reduces the retained contract through `RetainedSourceFloor` to finitely many mesh nodes (`RetainedMeshFloorGoal.grh_of_mesh_floors`). |
| `Semantic*` | Proves in the standard model that `RiemannIPRA.GRH` holds iff Mathlib's Dirichlet L-functions have no zero with $\operatorname{Re}(s) > 1/2$ (`SemanticForward.literal_grh_iff_dirichlet_grh`). |
| `PrimeWindowSupply*`, `PrimeWindowTower*` | Unconditionally derives primes $p \equiv 1 \pmod{M^e}$ in every dyadic window of a fixed-base tower with an explicit threshold (`PrimeWindowTowerFinalSupply.tower_supply`). |
| `SelectedLevel*`, `CyclotomicRows*` | Discharges prime-supply hypotheses for the final principal level (`SelectedLevelFinalPrime`) and computes the discriminant rows from any monic integer divisor $F \mid X^{q_1}-1$ (`CyclotomicRowsDivisorLevel.selected_level_at_integer_divisor`). |
| `SourceCoefficientReduction*` | Proves in one closed derivation that the original marking search succeeds on every valid source input (`SourceCoefficientReductionUniqueSource.source_search_result_closed`). |
| `TerminalScalarReduction`, `TerminalJoin*`, `ShortSideCap*` | Reduces `terminalComparisons` to one scalar inequality $T \le W + 10 U$ (`TerminalScalarReduction.near_bound_of_scalar`) and exposes the lattice/covolume/completion route leaves as named hypotheses. |
| `TerminalConsistentContext`, `TerminalMaximalContext`, `TerminalContext*`, `TerminalScalarContext` | Classical maximal-consistent-extension machinery via Zorn's lemma, enabling non-uniform choice of witnesses per maximal consistent context for quantifier-free bounds (`TerminalScalarContext.of_local_scalar`, `TerminalContextPackets.local_of_packets`). |
| `EffectiveIndex*` | Derives a power-of-two bound for the effective index product and pays the index charge from the translate count. |
| `SpreadSelection*`, `SpreadDecayLog*`, `SpreadWeightLog*` | Formalizes greedy translate selection on a rank sequence: rank fraction, translate count, and the logarithm inequality at the actual weight base (`SpreadWeightLogNear.near_selection_of_first_step`). |
| `FinitePolePilot*`, `ActualLaplace*`, `ActualSchedule*`, `WideCap*` | Finite continuation step for positive quadratures, backward-demand iteration, box contradiction, concrete schedule on the prime-remainder Laplace quadrature, and chart-overlap derivation from a radius-32 germ cap (`WideCapAssembly.wide_pole_contradiction`). |
| `NearRows*`, `NearRowsBlock*`, `BlockCover*` | Derives the positivity input (`nearRows`) of the Laplace quadrature from the cofinal estimate inside one scale block and feeds it into staged continuation (`BlockCoverPole.block_pole_contradiction`). |
