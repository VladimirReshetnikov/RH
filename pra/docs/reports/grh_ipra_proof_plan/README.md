# Completing the GRH Proof in iPRA: Research and Implementation Plan

Back to [`pra/docs/reports/README.md`](../README.md). Companion to [`../grh_ipra_proof_guide/`](../grh_ipra_proof_guide/README.md).

**PDF:** [`report.pdf`](report.pdf) | **Source:** [`report.tex`](report.tex)

## What this report covers

This report outlines the remaining work needed to construct a closed, unconditional derivation `Prf PRAAx [] RiemannIPRA.GRH` in [`pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/README.md). It divides the remaining work into **37 work packages** with dependencies, obstructions, and acceptance criteria, and tracks the semantic bridge connecting the arithmetic sentence to zeros of Dirichlet L-functions.

- **Baseline revision:** `bb340eabd4a6`.
- **Update (8 December 2026, commit `a04172cb4a8f`, `sections/status.tex`):** records the status of all 37 packages (**14 done, 3 partly done, 10 reduced to named hypotheses, 10 open**) and the two checked frontier theorems:
  - Report side: `CompletionFrontier.grh_of_floors_and_guards` (four named inputs: `SourceNodeFloor` and `RetainedRootGuard` at $N$ and $2N$).
  - Determinant side: `TerminalScalarReduction.near_bound_of_scalar` (one scalar inequality `T ≤ W + 10 U`).
  - Zero-exclusion bridge (Z0–Z3): connects the cofinal estimate to the report polynomials; still open in several places (good quadratic twist, continuation germ/overlap inputs, root clearance routing).

For live progress after `a04172cb4a8f`, see [`pra/Derivations/GRH-CLAIMS.md`](../../../Derivations/GRH-CLAIMS.md).

## Layout

| Path | Contents |
|---|---|
| [`report.tex`](report.tex), [`report.pdf`](report.pdf) | Main LaTeX driver and compiled PDF. |
| `sections/` | 17 section files covering status (`status.tex`), executive summary, current frontier, analytic route, precision/report plans, obstructions, semantic bridge, first tranche, implementation plan, and validation. |
| `generated/` | Generated LaTeX tables (`work_packages.tex`, `work_package_status.tex`). |
| `artifacts/` | Machine-readable package registry (`work_packages.csv`, `work_packages.json`). |
| `figures/` | Work-package dependency diagram (`completion_dependencies.*`). |
| `scripts/` | `audit_repository.py`, `build_plan_artifacts.py`, `check_completion_refs.py`, `check_expository_arithmetic.py`, `check_integer_windows.py`, `check_report_schedule.py`, `check_source_anchors.py`. |
| [`verification/`](verification/README.md) | Recipe (`CheckExistingEndpoints.lean`, `reproduce_lean_checks.sh`) for printing endpoint types and axioms (a recipe, not a run log). |
| `build.sh` | Rebuilds `report.pdf` with XeLaTeX or Tectonic and optionally checks source anchors. |
