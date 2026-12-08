# GRH in iPRA: Proof Guide (Existing Parts)

Back to [`pra/docs/reports/README.md`](../README.md). Companion to [`../grh_ipra_proof_plan/`](../grh_ipra_proof_plan/README.md).

**PDF:** [`report.pdf`](report.pdf) | **Source:** [`report.tex`](report.tex)

## What this report covers

This guide documents what already exists under [`pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/README.md): the exact arithmetic reductions of `RiemannIPRA.GRH`, character tables and evaluators, disk and contour machinery, changed-level and Hecke-colength constructions, terminal comparisons, and semantic readings. For every theorem chain it distinguishes uniform object derivations, conditional constructors, fixed-input generators, and standard-model semantic theorems.

- **Baseline revision:** `271d0b9af807` (6 December 2026; 2,615 files across 12 families).
- **Update (8 December 2026, commit `a04172cb4a8f`):** `sections/completion.tex` describes the 271 modules of `GRH/Completion` added after the baseline (semantic equivalence in both directions, prime supply, uniform source basis, reduction of the report side to four named inputs, and reduction of the terminal comparison to one scalar inequality), with marked notes where earlier statements were overtaken.

For live progress after the update commit, see [`pra/Derivations/GRH-CLAIMS.md`](../../../Derivations/GRH-CLAIMS.md).

## Layout

| Path | Contents |
|---|---|
| [`report.tex`](report.tex), [`report.pdf`](report.pdf) | Main LaTeX driver and compiled PDF. |
| `sections/` | 14 section files: `executive.tex`, `overview.tex`, `foundations.tex`, `analytic.tex`, `certificates.tex`, `contour_detail.tex`, `changed_level.tex`, `hecke.tex`, `semantic_detail.tex`, `completion.tex`, `synthesis.tex`, `navigation.tex`, `evidence.tex`, `editorial.tex`. |
| `figures/` | Assembly and family-import diagrams (`existing_assemblies.*`, `family_imports.*`). |
| `scripts/` | `audit_sources.py`, `build_figures.py`, `check_completion_refs.py`, `check_illustrations.py`, `check_pdf.py`, `check_source_anchors.py`, `consolidated_citations.py`. |
| `build.sh` | Rebuilds `report.pdf` with XeLaTeX and optionally verifies source anchors against a checkout passed as the first argument. |
