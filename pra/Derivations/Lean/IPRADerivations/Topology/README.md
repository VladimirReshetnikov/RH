# `Topology`

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **79 Lean modules** formalizing constructive and combinatorial topology from the packets in [`pra/docs/proofs/topology/`](../../../../docs/proofs/topology/README.md).

## Main themes

- **Combinatorial & constructive topology in iPRA:** finite simplicial carriers and carrier composition (`Carriers`, `CarrierComposition`), approximate Brouwer fixed-point and Sperner lemmas (`BrouwerInterval`), invariance of dimension (`DimensionSchema`), Jordan curve and hairy-ball components, and knot invariants.
- **Native Lean modules:** a few modules (such as `FiniteSheafTheory.lean` and `RationalHomology.lean`) deliberately contain native Lean mathematics rather than `Prf PRAAx` derivations; check declaration types and [`MODULES.md`](MODULES.md).

## Catalog

- [`MODULES.md`](MODULES.md) — full 79-module catalog linking each file to its source packet and theorems.
