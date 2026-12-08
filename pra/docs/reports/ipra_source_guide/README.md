# Architecture, Mathematical Results, and Proof Construction in iPRA

Back to [`pra/docs/reports/README.md`](../README.md).

**PDF:** [`report.pdf`](report.pdf) | **Source:** [`report.tex`](report.tex)

## What this report covers

An area-by-area architectural survey of the entire [`pra/Derivations/Lean/IPRADerivations/`](../../../Derivations/Lean/IPRADerivations/README.md) library. Every Lean file at the report's pinned commit was inventoried, and representative proof mechanisms and endpoints across all areas were read in depth.

## Layout

| Path | Contents |
|---|---|
| [`report.tex`](report.tex), [`report.pdf`](report.pdf) | Main LaTeX driver and compiled PDF. |
| `chapters/01_orientation.tex` | What the project is building, the four reading distinctions, source scale, and repository context. |
| `chapters/02_foundations.tex` | The embedded calculus (`ConciseIPRA`), `Core`, and `Foundations` mechanisms. |
| `chapters/03_discrete.tex` | Discrete mathematics libraries: `Algebra`, `Combinatorics`, `DiophantineNumberTheory`, `Geometry`, `Topology`. |
| `chapters/04_analysis.tex` | Represented `Analysis`, `AnalyticNumberTheory` (including GRH), and `Probability`. |
| `chapters/05_workflow.tex` | Proof-construction workflow, tactics, and axiom auditing. |
| `chapters/06_assessment.tex` | Critical assessment of scope, representation discipline, and open boundaries. |
| `chapters/07_reference.tex`, `chapters/topic_tables.tex` | Reference tables and topic inventories. |
| `scripts/` | `inventory.py` (source census), `check_references.py` (source-anchor verification), `inspect_endpoints.lean` (prints selected endpoint types), and `build_pdf.py` (rebuilds `report.pdf`). |

## Rebuilding

Run `python scripts/build_pdf.py` from this directory (no Lean build is required).
