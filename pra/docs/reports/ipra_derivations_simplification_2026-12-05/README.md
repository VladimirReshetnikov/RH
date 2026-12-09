# Shortening and Simplifying `IPRADerivations`

Back to [`pra/docs/reports/README.md`](../README.md).

**PDFs:** [`guide.pdf`](guide.pdf), [`grh-simplification.pdf`](grh-simplification.pdf)

## What this report covers

Proof-engineering guidance for shortening existing proofs in [`pra/Derivations/Lean/IPRADerivations/`](../../../Derivations/Lean/IPRADerivations/README.md) while keeping every public statement unchanged. It is about proof hygiene and maintainability rather than open mathematical obligations.

## Files

| File | Contents |
|---|---|
| [`guide.tex`](guide.tex), [`guide.pdf`](guide.pdf) | Active library-wide proof-simplification guide pinned to commit `46dec25cf`: preservation contract, single-file validation workflow, live inventory of all 13 landed zero-fan-out leaf tactic modules and operational pitfalls, and the 13 remaining open work items (O1–O13) with a 4-wave rollout order. |
| [`grh-simplification.tex`](grh-simplification.tex), [`grh-simplification.pdf`](grh-simplification.pdf) | Unified, deduplicated proof-simplification roadmap specifically targeting the Dirichlet GRH subtree (`AnalyticNumberTheory/GRH/`), pinned to commit `46dec25cf`: live census, completed baseline, preservation contract, existing automation inventory, compiled prototypes (`GuardedChains`, `ipra_specialize`), 21 open work packages (W1–W21), and a 5-stage rollout workflow. |
