# Endpoint verification recipe

Back to [`pra/docs/reports/grh_ipra_proof/README.md`](../README.md).

This directory provides a reproducible Lean inspection recipe for printing the elaborated types and metatheoretic axiom dependencies of the key GRH endpoints and completion-frontier theorems at commit `22f696fb31ca`.

- [`CheckExistingEndpoints.lean`](CheckExistingEndpoints.lean) — `#check` and `#print axioms` commands for the report-side receivers (`grh_of_mesh_floors`, `grh_of_floors_and_guards`, `grh_of_reports_with_computed_principal`), the uniform source basis, unconditional prime supply, monic-divisor discriminant level, scalar determinant frontier, staged continuation (`block_pole_contradiction`, `wide_pole_contradiction`), and semantic biconditional (`literal_grh_iff_dirichlet_grh`).
- [`reproduce_lean_checks.sh`](reproduce_lean_checks.sh) — shell helper to run the root Lake checks and standalone reference checks in a provisioned Lean environment.

This is a recipe, not a record of a full-library build or kernel replay.
