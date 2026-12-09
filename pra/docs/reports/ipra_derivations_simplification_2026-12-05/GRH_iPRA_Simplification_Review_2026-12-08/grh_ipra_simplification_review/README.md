# Simplifying the GRH Development in iPRA

A source review and paper prepared for Vladimir Reshetnikov on December 8, 2026.

## Read the paper

Open `report.pdf`. The complete LaTeX source is `report.tex` plus `sections/*.tex` and the figure in `figures/`.

Reviewed repository: https://github.com/VladimirReshetnikov/RH

Pinned revision: `03f1cb4ca1db4a18a1c9b70b7d5c26127a741011`

Scope: `pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH`

The review counts all 2,959 Lean files in the scope and closely inspects representative declaration families and supporting automation. It is not a claim to have line-reviewed every theorem in 490,609 lines. All source references in the paper use immutable commit links.

## Main recommendations

1. Reuse the existing quartic formula abbreviations: an included candidate patch removes 26 lines and 2,389 UTF-8 bytes.
2. Apply the existing QSum tactics to finite-sum transport, starting in ChartRecentringExpansion, which already imports the tactic layer transitively.
3. Use existing evaluator and binder tactics for packed-data readback and repeated context transport.
4. Supply substitution contracts beside the definitions they describe, using the existing ipra_subst generator.
5. Extract the already-existing report-scale and computed marked-rectangle abstractions to suitable lower dependency layers.
6. Name repeated schedule computations while retaining every open mathematical premise explicitly.
7. Promote generic semantic readback helpers and divisor-scan adapters to their natural base modules.
8. Keep minimal-lemma compatibility wrappers and share the doubled-cutoff guard.

The paper develops twelve detailed proposals. It separates source reduction from theorem strength and from performance.

## Validation status

**No Lean or Lake compilation was performed.** Neither executable was installed in the review environment. There are no claimed runtime, peak-memory, heartbeat, or proof-object improvements.

The quartic patch passed:

- `git apply --check` against the unchanged pinned checkout;
- comparison of the moved abbreviation bodies;
- textual expansion and token comparison of all five changed theorem signatures;
- comparison of the selected proof bodies after masking comments and strings (the bodies contain no strings);
- preservation of the source declaration-name set.

These are static checks only, not elaborated signature comparison or kernel verification. The patch was applied only to a temporary copy for the static check; the repository checkout was not modified.

`examples/CompletionPilots.lean` and `examples/ExpectedQuarticTypes.lean` are **uncompiled**. They contain no placeholder proofs. The QSum pilot may require adjustments to its normalized intermediate goal. The paper's validation commands are proposed next steps, not a transcript of tests already run.

The project README states that the closed, unconditional object-theory GRH endpoint is unfinished. Refactoring conditional receivers does not prove their remaining premises.

## Reproduce source evidence

With a clean checkout of the pinned revision:

```sh
python3 scripts/source_census.py /path/to/RH --out evidence
python3 scripts/pattern_evidence.py /path/to/RH --out evidence
python3 scripts/check_quartic_patch.py /path/to/RH --out evidence/patch_static_checks.json
```

The scripts above use Python's standard library. `source_census.py` checks that the tracked GRH scope matches HEAD. Its declaration and tactic statistics are lexical, not Lean AST or elaborated-environment counts. Generated declarations are excluded. Tactic stems merge punctuation variants such as `ipra_le` and `ipra_le!`. The import closure is computed in the graph induced by GRH modules and does not expand external paths.

`pattern_evidence.py` reproduces exact line-normalized blocks and literal substring occurrences, not semantic clone detection. The evidence distinguishes these broader text counts from the comment/string-masked census.

## Check the candidate patch

The static checker never edits the repository. To adopt the patch, review it and apply it in a separate working branch or worktree, then compile with the repository's Lean 4.32.0 toolchain and pinned dependencies. From the repository root:

```sh
lake build +IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticCharacter
lake env lean /absolute/path/to/examples/ExpectedQuarticTypes.lean
lake build +IPRADerivations.Checks.Axioms
```

Run the type fixture on both baseline and candidate. Build actual reverse dependents as well. The library-wide audit is a final integration gate; local pilot checks can run first. The archive does not contain the entire repository, Lean toolchain, mathlib, or compiled dependencies.

## Rebuild the PDF

A normal XeLaTeX installation is required, with the packages named in `report.tex`, Latin Modern Roman, DejaVu Sans, and DejaVu Sans Mono. Then run:

```sh
./build.sh
```

The script runs XeLaTeX three times to resolve references and the table of contents. To regenerate the inventory figure from the CSV, install Matplotlib and run:

```sh
python3 scripts/make_figure.py
```

The supplied PDF was compiled from these LaTeX sources. PDF page renderings and extracted text were inspected before delivery.

## Supporting files

- `evidence/source_manifest.csv`: byte hashes and per-file source measurements.
- `evidence/summary.json`, `families.csv`: census totals and family inventory.
- `evidence/imports.csv`, `import_metrics.csv`, `family_imports.csv`: restricted import graph evidence.
- `evidence/declarations.csv`: source declaration headers, including same-line attributes.
- `evidence/pattern_summary.json`, `pattern_occurrences.csv`: exact repetition evidence and source locations.
- `evidence/patch_static_checks.json`: static validation receipt.
- `evidence/recent_history.json`: metadata for 30 path-scoped recent commits.
- `evidence/source_references.json`: source catalogue, immutable URLs, and checked line bounds.
- `evidence/review_status.json`: machine-readable summary of performed and unperformed checks.
- `SOURCE_LICENSE.txt`: upstream repository license for the quoted and adapted code.
- `SHA256SUMS`: file-integrity manifest for the package.

No repository changes, commits, pull requests, or messages to third parties were made as part of the review.
