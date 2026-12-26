# Endpoint verification recipe

Back to [`pra/docs/reports/grh_ipra_proof/README.md`](../README.md).

This directory provides a reproducible Lean inspection recipe for printing the elaborated types and metatheoretic axiom dependencies of the key GRH endpoints and completion-frontier theorems at commit `22f696fb31ca`.

- [`CheckExistingEndpoints.lean`](CheckExistingEndpoints.lean) — `#check` and `#print axioms` commands for the report-side receivers (`grh_of_mesh_floors`, `grh_of_floors_and_guards`, `grh_of_reports_with_computed_principal`), the uniform source basis, unconditional prime supply, monic-divisor and cyclotomic-program discriminant levels (`selected_level_at_integer_divisor`, `selected_level_at_cyclotomic_program`), scalar determinant frontier, staged continuation (`block_pole_contradiction`, `chosen_pole_contradiction`, `wide_pole_contradiction`, `truncation_on_schedule`, `coefficient_pole_contradiction`), and semantic biconditional (`literal_grh_iff_dirichlet_grh`).
- [`reproduce_lean_checks.sh`](reproduce_lean_checks.sh) — shell helper to run the root Lake checks and standalone reference checks in a provisioned Lean environment.

This is a recipe, not a record of a full-library build or kernel replay.

## Checking the current single-cutoff RH endpoints (Lean 4.36.0 / Leap 4.36-0.14)

As of commit `d839a1135` (25 December 2026), the repository uses Lean and Mathlib `4.36.0` built with **Leap `4.36-0.14`** from the repository root (`export PATH="$HOME/.leap/bin:$PATH"`). Do not build the full `IPRADerivations` umbrella or create `pra/.lake`; instead target individual endpoint modules with `leap build`:

- `IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRepresentedInputs` (`rh_of_represented_inputs_at_cutoff`)
- `IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourceInputs` (`rh_of_source_inputs_at_cutoff`)
- `IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftNorms` (`rh_of_lift_norms_at_cutoff`)
- `IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitTwist` (`rh_of_unit_twists_at_cutoff`)
- `IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScaleFree` (`rh_of_scale_free_at_cutoff`)
- `IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCeilings` (`rh_of_unreserved_ceilings`, `rh_of_full_rank_ceilings`)
- `IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingleWindow` (`rh_of_prime_product_at_cutoff`)

Each endpoint module prints its axiom dependencies via `#print axioms`, which should be strictly contained in `{propext, Classical.choice, Quot.sound}` (and contain no `sorryAx` or custom axioms). Use `--log-level warning` during normal compile checks, and omit it when inspecting `#print axioms` output.
