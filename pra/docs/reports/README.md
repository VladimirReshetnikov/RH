# Reports

Long-form reports about the iPRA development in this repository. Each subdirectory holds one report as LaTeX source with its compiled PDF, and in some cases the scripts that produced its inventories and checked its source references.

The reports are architectural guides, surveys, and plans. None of them is a proof, and none replaces the status ledgers next to the Lean sources (`pra/Derivations/*-CLAIMS.md`), which are updated with the code. Every report is pinned to the commit printed on its title page; line references and counts describe that commit.

## Which report to read

| If you want to know | Read |
|---|---|
| how a theorem is stated and proved inside iPRA, with worked examples | [`ipra_proofs_structure`](ipra_proofs_structure/README.md) |
| what the whole `IPRADerivations` library contains, area by area | [`ipra_source_guide`](ipra_source_guide/README.md) |
| what the GRH part of the library proves, how it works, and what remains open | [`grh_ipra_proof`](grh_ipra_proof/README.md) |
| how to shorten existing proofs without changing their statements | [`ipra_derivations_simplification_2026-12-05`](ipra_derivations_simplification_2026-12-05/README.md) |
| what three external research reports say about the remaining inputs of the RH derivation (unverified proposals) | [`external_research_2026-12-10`](external_research_2026-12-10/README.md) |
| what separates the reference Lean proof of RH from a derivation in iPRA, with a recommended target, finite lemmas and an implementation order (a review with proposals, 13 December 2026) | [`rh_ipra_last_mile`](rh_ipra_last_mile/README.md) |
| why Fourier contraction needs the residue field, how to check CM maps and what remains for the two RH queries (14 December 2026) | [rh_ipra_frontier](rh_ipra_frontier/README.md) |

A reasonable order for a new reader is the first three rows from top to bottom.

## The subdirectories

### `ipra_proofs_structure/`

*How IPRADerivations proves theorems in iPRA: structure, proof methods, and mathematical results.*

The general architecture of iPRA proofs. It starts from the deduction rules and the arithmetic axiom family, then follows the methods the library uses to get mathematics into that calculus: pairing and bounded search, bounded reflection, ring and inequality certificates, evaluation of primitive recursive programs at numerals, the compilers for finite observations, and transport between presentations. Examples run from commutativity of addition through Cayley–Hamilton, polynomial roots, and the prime number theorem.

Its central distinction is used by every other report here: a numerical input quantified *inside* iPRA, a Lean parameter that generates a *family* of proofs, and a mathematical premise the caller must still supply are three different things, and a theorem's type shows which is which.

Contents: `report.tex`, `report.pdf` (single file, no scripts).

### `ipra_source_guide/`

*Architecture, Mathematical Results, and Proof Construction in iPRA.*

A survey of the whole `pra/Derivations/Lean/IPRADerivations` tree: orientation, the embedded calculus, then the subject libraries (algebra, arithmetic, combinatorics, geometry, topology, represented analysis, analytic number theory, probability), followed by workflow, an assessment, and reference tables.

Contents: `report.tex` with `chapters/`, `report.pdf`, and `scripts/` (inventory, reference check, PDF build, and a Lean file that prints selected endpoints).

### `grh_ipra_proof/`

*Dirichlet GRH in iPRA: Architecture, Existing Derivations, and Completion Roadmap.*

The unified guide and completion roadmap for [`pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH`](../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/README.md), pinned to commit `22f696fb31ca` (8 December 2026; 2,928 Lean files, including 313 in `GRH/Completion`). A final section, the addendum of 12 to 14 December, is pinned separately to a later commit: it tabulates the state of the ordinary RH milestone `Prf PRAAx [] RiemannIPRA.RH` (not proved), says what the sentence means and what has to be proved, and describes the two open routes. Each mathematical subsystem is covered once — presenting both what is already proved and what remains open:

- the exact arithmetic reductions of `RiemannIPRA.GRH`, evaluators, certificates, contours, changed-level transfer, and Hecke-colength / Smith pipelines;
- the report branch, reduced to four finite-mesh polynomial floors (`RetainedMeshFloorGoal.grh_of_mesh_floors`);
- the determinant/cofinal branch, reduced to one scalar inequality (`TerminalScalarReduction.near_bound_of_scalar`), with unconditional fixed-base prime supply (`PrimeWindowTowerFinalSupply.tower_supply`), closed uniform source basis (`SourceCoefficientReductionUniqueSource.source_search_result_closed`), and monic-divisor discriminant rows (`CyclotomicRowsDivisorLevel.selected_level_at_integer_divisor`);
- staged finite continuation connected to the cofinal estimate on a scale block (`BlockCoverPole.block_pole_contradiction`) with wide-cap chart overlap (`WideCapAssembly.wide_pole_contradiction`);
- the standard-model semantic biconditional (`SemanticForward.literal_grh_iff_dirichlet_grh`);
- the 37-work-package status registry (14 done, 3 partly done, 10 reduced to named hypotheses, 10 open), open research questions, and validation specification.

Progress beyond its commit pin is recorded in [`pra/Derivations/GRH-CLAIMS.md`](../../Derivations/GRH-CLAIMS.md).

Contents: `report.tex` with `sections/` and `generated/`, `report.pdf`, `figures/`, `artifacts/` (`work_packages.{csv,json}`), `scripts/` (registry builder, source-anchor and completion-ref checks, expository arithmetic checks), `verification/`, and `build.sh`.

### `ipra_derivations_simplification_2026-12-05/`

*Shortening and Simplifying IPRADerivations*, with companion *Shortening and Simplifying the iPRA GRH Formalization*.

Guidance for making existing proofs shorter while preserving every statement. `guide.tex` is the active library-wide simplification guide pinned to commit `46dec25cf`, covering the preservation contract, single-file validation workflow, live inventory of all 13 landed leaf tactic suites and operational pitfalls, and the remaining open work items (O1–O13). `grh-simplification.tex` consolidates and deduplicates the GRH-specific simplification proposals against commit `46dec25cf` into 21 open work packages (W1–W21), compiled prototypes, and a 5-stage rollout plan.

Contents: `guide.tex`, `guide.pdf`, `grh-simplification.tex`, `grh-simplification.pdf`.

### `rh_ipra_last_mile/`

*From the Lean proof of RH to a derivation in iPRA: the two ordinary queries, the theta coefficients, and a common determinant for the local and global bounds.*

A source review with proposed proofs by OpenAI Codex, pinned to commit `3e8473d9eeee` (13 December 2026). It locates the logical gap at the nonstandard elements of countable models, recommends a pair of proofs of `localNorms` as the target (`OrdinaryInvolutionBounded.rh_of_local_norms`), proves a primewise determinant bound from a stack of allowed rows, and orders the remaining work in nine items, of which it calls two routine and six substantive mathematics. It contains no derivation of `RiemannIPRA.RH`. Its README records what was reproduced and which of its items the repository has implemented since.

Contents: `rh_ipra_last_mile.tex`, `rh_ipra_last_mile.pdf`, `lean/` (three standalone checks over Lean's integers, with their axiom reports), `outlines/` (two proposals written against the project, not elaborated by their author).

### rh_ipra_frontier/

The [follow-up](rh_ipra_frontier/README.md) gives a rank obstruction to a rowwise scalar comparison and proposes summation over a coefficient extension. It also describes rational maps on the translated cubic, two starting values for the theta recurrence, and the remaining rank and cost estimates for one common family. The directory includes standalone Lean checks and an independent four-site test.

## Reading the status claims

- **Pinned commits.** A source reference in a report points at the reviewed commit; check the current tree before relying on a line number.
- **What was run.** The reports document declarations by inspecting the source; the `GRH/Completion` modules were each compiled on their own and checked with `#print axioms`, though no full-library build and no kernel replay were run.
- **Checked versus conditional.** A theorem whose conclusion is `Prf PRAAx Γ A` may still take mathematical hypotheses as arguments. A closed derivation of the GRH sentence does not exist until a declaration of type `Prf PRAAx [] RiemannIPRA.GRH` with no hypotheses is in the tree and its axioms have been printed.

## Rebuilding a PDF

`grh_ipra_proof/build.sh` rebuilds `report.pdf` with XeLaTeX and optionally checks all source anchors and completion references against a checkout passed as the first argument. `ipra_source_guide/scripts/build_pdf.py` rebuilds the source guide. The other two reports are single LaTeX files. None of these builds runs Lean.

## Related directories

- [`../archived/`](../archived/README.md) holds earlier reports, including the archived translation report.
- [`../../Derivations/`](../../Derivations/README.md) holds the ledgers (`GRH-CLAIMS.md` and the other `*-CLAIMS.md` files) and `PROGRESS.md`.
