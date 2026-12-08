# Reports

Long-form reports about the iPRA development in this repository. Each subdirectory holds one report as
LaTeX source with its compiled PDF, and in some cases the scripts that produced its inventories and checked
its source references.

The reports are reviews and plans. None of them is a proof, and none replaces the status ledgers next to the
Lean sources (`pra/Derivations/*-CLAIMS.md`), which are updated with the code. Every report is pinned to the
commit printed on its title page; line references and counts describe that commit, not the current tree.
The two GRH reports carry a second pin: they were updated on 8 December 2026 to commit `a04172cb4a8f`, and
mark what was added or changed at that update.

## Which report to read

| If you want to know | Read |
|---|---|
| how a theorem is stated and proved inside iPRA, with worked examples | [`ipra_proofs_structure`](ipra_proofs_structure/README.md) |
| what the whole `IPRADerivations` library contains, area by area | [`ipra_source_guide`](ipra_source_guide/README.md) |
| what the GRH part of the library already proves, and how | [`grh_ipra_proof_guide`](grh_ipra_proof_guide/README.md) |
| what is still missing for a closed derivation of GRH in iPRA | [`grh_ipra_proof_plan`](grh_ipra_proof_plan/README.md) |
| how to shorten existing proofs without changing their statements | [`ipra_derivations_simplification_2026-12-05`](ipra_derivations_simplification_2026-12-05/README.md) |

A reasonable order for a new reader is the first three rows from top to bottom, then the plan.

## The subdirectories

### `ipra_proofs_structure/`

*How IPRADerivations proves theorems in iPRA: structure, proof methods, and mathematical results.*

The general architecture of iPRA proofs. It starts from the deduction rules and the arithmetic axiom family,
then follows the methods the library uses to get mathematics into that calculus: pairing and bounded search,
bounded reflection, ring and inequality certificates, evaluation of primitive recursive programs at numerals,
the compilers for finite observations, and transport between presentations. Examples run from commutativity
of addition through Cayley–Hamilton, polynomial roots and the prime number theorem.

Its central distinction is used by every other report here: a numerical input quantified *inside* iPRA, a
Lean parameter that generates a *family* of proofs, and a mathematical premise the caller must still supply
are three different things, and a theorem's type shows which is which.

Contents: `report.tex`, `report.pdf` (single file, no scripts).

### `ipra_source_guide/`

*Architecture, Mathematical Results, and Proof Construction in iPRA.*

A survey of the whole `pra/Derivations/Lean/IPRADerivations` tree: orientation, the embedded calculus,
then the subject libraries (algebra, arithmetic, combinatorics, geometry, topology, represented analysis,
analytic number theory, probability), followed by workflow, an assessment and reference tables. Every Lean
file at its pinned commit was inventoried; selected mechanisms and endpoints were read in depth.

Contents: `report.tex` with `chapters/`, `report.pdf`, and `scripts/` (inventory, reference check, PDF build
and a Lean file that prints selected endpoints).

### `grh_ipra_proof_guide/`

*Existing derivations, organization, proof methods, and implemented theorem chains.*

The companion to the completion plan: what already exists under
`pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH`. It covers the exact reductions of the GRH
sentence, the report and certificate machinery, the contour comparison, the changed-level and Hecke
constructions and the semantic reading, and for each chain says whether it is a uniform object derivation, a
conditional constructor, a proof generated for fixed inputs, or a statement about the standard model.

Updated on 8 December 2026: a new section, *The completion modules*, describes the 271 modules of
`GRH/Completion` added after the report's pinned revision (what they prove, by which methods, and what they
leave as named hypotheses), and marked notes in the older sections say where a statement has been overtaken.

Contents: `report.tex` with `sections/`, `report.pdf`, `figures/` (the assembly and import diagrams),
`scripts/` (source audit, anchor and PDF checks, figure build) and `build.sh`.

### `grh_ipra_proof_plan/`

*Completing the GRH proof in iPRA: a consolidated research and implementation plan.*

The remaining work. It fixes the final interface
(`RetainedCharacterPerronGRHEndpoint.grh_of_reports_with_computed_principal`, which turns one uniform
derivation of four report obligations into `Prf PRAAx [] RiemannIPRA.GRH`), describes the frontier in terms
of the literal programs and thresholds, and divides the rest into 37 work packages with dependencies and
acceptance criteria (`generated/work_packages.tex`, drawn in `figures/completion_dependencies.*`). It also
records obstructions and early decision points, and a route for the interpretation theorem relating the
arithmetic sentence to zeros of Dirichlet L-functions.

It is a plan and says so: several packages are open mathematics, and the report gives no completion date.

Updated on 8 December 2026: the first section, *Status at the update*, gives the status of all 37 packages
(14 done, 3 partly done, 10 reduced to named hypotheses, 10 open), the two checked theorems that now state the
frontier, the list of remaining inputs with their Lean names, and the corrections to the plan found while
working against the source. The plan itself is kept as written, with marked notes.

Contents: `report.tex` with `sections/` and `generated/`, `report.pdf`, `figures/`, `scripts/` (repository
audit, artifact build and the arithmetic checks behind the report's numerical claims), `artifacts/` (the
package registry with its status columns, as CSV and JSON), `verification/` (a recipe for printing the types
and axioms of the existing endpoints; a recipe, not a record of a run) and `build.sh`.

The status section is a snapshot at its update commit. Progress after it is recorded in the
`GRH/Completion/...` rows of [`pra/Derivations/GRH-CLAIMS.md`](../../Derivations/GRH-CLAIMS.md), which are
kept current with the code.

### `ipra_derivations_simplification_2026-12-05/`

*Shortening and Simplifying IPRADerivations*, with the companion *Next targets for IPRADerivations*.

Guidance for making existing proofs shorter while preserving every statement. `guide.tex` consolidates six
independent reviews into ground rules, an inventory of helpers that already exist, corrections found while
merging, and tiered work packages; it is revised as batches land, and its header lists the revisions.
`next-targets.tex` records what a mechanical round changed, how to validate one file at a time, and a ranked
list of what is left.

This report is about proof engineering. It does not bear on what remains to be proved.

Contents: `guide.tex`, `guide.pdf`, `next-targets.tex`, `next-targets.pdf`.

## Reading the status claims

- **Pinned commits.** A source reference in a report points at the reviewed commit. Files have since moved
  and grown; check the current tree before relying on a line number.
- **What was run.** The two GRH reports and the source guide were prepared without elaborating Lean; their
  statements about declarations come from reading the source. The exception is what the two GRH reports say
  about the modules of `GRH/Completion` at their update: each of those modules was compiled on its own and
  the axioms of its main theorems were printed, though no build of the whole library and no kernel replay
  was run. The simplification guide's later revisions were compiled and axiom-audited, as its header states.
- **Checked versus conditional.** A theorem whose conclusion is `Prf PRAAx Γ A` may still take mathematical
  hypotheses as arguments. The reports and the ledgers mark such results as conditional; a closed derivation
  of the GRH sentence does not exist until a declaration of type `Prf PRAAx [] RiemannIPRA.GRH` with no
  hypotheses is in the tree and its axioms have been printed.

## Rebuilding a PDF

`grh_ipra_proof_guide/build.sh` and `grh_ipra_proof_plan/build.sh` rebuild their reports with XeLaTeX (the
plan also accepts Tectonic) and optionally check source anchors against a checkout passed as the first
argument. `ipra_source_guide/scripts/build_pdf.py` does the same for the source guide. The other two reports
are single LaTeX files. None of these builds runs Lean.

In the two GRH reports, `scripts/check_completion_refs.py /path/to/RH` checks that every completion module
and declaration named in the report exists in the checkout. The plan's
`scripts/build_plan_artifacts.py` regenerates the package registry and its status table; it uses Graphviz
for the dependency figure when it is installed and otherwise keeps the rendered figure.

## Related directories

- [`../archived/`](../archived/README.md) holds earlier reports, including the translation report that the plan cites.
- [`../../Derivations/`](../../Derivations/README.md) holds the ledgers (`GRH-CLAIMS.md` and the other `*-CLAIMS.md`
  files) and `PROGRESS.md`.
