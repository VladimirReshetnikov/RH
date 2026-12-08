# `Analysis/Quantum` module catalog

Back to [`README.md`](README.md) and [`pra/Derivations/README.md`](../../../../README.md). Catalog of 5 modules extracted from the library index; newer additions are tracked in [`PROGRESS.md`](../../../../PROGRESS.md).

| Module | Packet | Theorems |
|---|---|---|
| [`Analysis/Quantum/Amplitudes/Identities`](Amplitudes/Identities.lean) | [`quantum_ipra_2026-11-20`](../../../../../docs/proofs/analysis/quantum_ipra_2026-11-20/) | Imported from the packet's own iPRA derivations: `ports_closed`, `spin_closed`, `lagrange_closed` (the Hadamard port sum, the norm of an unnormalised SU(2) action on a spinor, and Lagrange's identity for spinor Cauchy–Schwarz, over integer complex amplitudes). |
| [`Analysis/Quantum/HilbertSpace/Names`](HilbertSpace/Names.lean) | [`quantum_ipra_2026-11-20`](../../../../../docs/proofs/analysis/quantum_ipra_2026-11-20/) | Imported from the packet's own iPRA derivations: `VectorCode`, `within`, `valid`, `equivalent` (object syntax for Hilbert-space names by primitive recursive samplers) and `within_qf`. |
| [`Analysis/Quantum/ResolventTail`](ResolventTail.lean) | [`quantum_ipra_2026-11-20`](../../../../../docs/proofs/analysis/quantum_ipra_2026-11-20/) | Imported from the packet's own iPRA derivations: `closed_bound` (the geometric tail bound of the imaginary resolvent, `a^k(s + kb) ≤ s^{k+1}` for `s = a + b`, by quantifier-free induction). |
| [`Analysis/Quantum/Amplitudes/BornStability`](Amplitudes/BornStability.lean) | [`quantum_ipra_2026-11-20`](../../../../../docs/proofs/analysis/quantum_ipra_2026-11-20/) | Imported from the packet's own iPRA derivations: `stability_closed` (Born-weight stability: amplitudes bounded by `M` and `e`-close give squared norms within `4Me`). |
| [`Analysis/Quantum/HilbertSpace/FormCauchySchwarz`](HilbertSpace/FormCauchySchwarz.lean) | [`quantum_ipra_2026-11-20`](../../../../../docs/proofs/analysis/quantum_ipra_2026-11-20/) (`lem:q-forms`) | `form_cauchy_schwarz` (`abs(h(x, y))² ≤ h(x, x) h(y, y)` for a positive Hermitian form, from its positivity at `s x − t̄ y` and `x − (a+1) t̄ y`, by the case split `s = 0` or `s ≥ 1`; no division). |
