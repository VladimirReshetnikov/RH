# `Probability`

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **99 Lean modules** deriving finite and constructive probability theorems in `Prf PRAAx` from the packets in [`pra/docs/proofs/probability/`](../../../../docs/proofs/probability/README.md) and general probabilistic combinatorics tools for analytic number theory.

## Main themes

- **Finite probability & expectations:** finite probability spaces, independence (`Independence`), non-identical product laws (`IndependentConcentrationAndNetSelection`), non-identical single-coordinate marginals and perturbed-mesh band expectation enclosures (`PerturbedMeshBandExpectation`), law of the unconscious statistician (`Lotus`), moments and symmetrized moments (`SymmetrizedMoments`), and medians (`MedianOfMedians`).
- **Concentration, limit theorems, and martingales:** `exp`-free `2^{-K}` exponential Bernstein–Hoeffding concentration and finite dilation-net union-bound witness extraction (`IndependentConcentrationAndNetSelection`), dyadic and normal-distribution bounds (`DyadicTheorem`), central limit theorem estimates, optional stopping (`OptionalStopping`), dominated convergence (`DominatedConvergence`), and Kolmogorov iid gluing (`KolmogorovIidGlue`).

## Catalog

- [`MODULES.md`](MODULES.md) — full 99-module catalog linking each file to its source packet and theorems.
