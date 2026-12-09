# Shortening the Dirichlet GRH derivation library in iPRA

Technical review of `VladimirReshetnikov/RH` at commit
`03f1cb4ca1db4a18a1c9b70b7d5c26127a741011` (8 December 2026).

Start with **paper.pdf** (24 pages); **paper.tex** is its source. The report is a source-grounded engineering review, not a proof of GRH or a claim that the proposed Lean code has compiled.

## Contents

- `analysis/snapshot.json`: pinned revision, Git tree identities, coverage, limitations.
- `analysis/family_inventory.csv`: exact Git blob sizes and Lean file counts for all thirteen families (2,959 files, 27,831,296 bytes).
- `analysis/source_sample.csv`: twenty-one source files selected for size or relevance, with source identities and heuristic lexical statistics.
- `scripts/make_pilot.py`: guarded candidate patch generator. Defaults to producing a unified diff on stdout, never writing files unless explicitly passed `--apply`.
- `scripts/audit.py`: read-only source inventory, lexical hotspot, import graph, and reproducible gzip measurements. See `--help`.
- `patches/candidate_excerpts.md`: readable before/after excerpts; not an apply-ready patch.
- `analysis/*selftest.txt`: Python smoke-test outputs.

## Candidate edits

| File | Matched lines before | After |
|---|---:|---:|
| Evaluators/Shared/EvaluatorTable.lean | 30 | 21 |
| Primes/Progressions/RetainedCharacterPerronGRHEndpoint.lean | 47 | 39 |
| Completion/SourceCoefficientReductionUniqueColumnSums.lean | 39 | 17 |
| Total | 116 | 77 |

These are matched-block source counts only (39 fewer lines, 33.6%). They are not project-wide reductions or verified kernel-proof-size improvements. The readback candidate may need adjustments to the simp normalization. Every public theorem statement is intended to remain unchanged; the private report-input transport helper gains the already-derived cutoff guard.

## Reproduce and test in an isolated checkout

Run these commands from an RH clone. Replace `/path/to/archive` with the absolute path of this extracted directory. The pinned repository toolchain and Lake manifest should be used as-is.

```sh
A=/path/to/archive
REV=03f1cb4ca1db4a18a1c9b70b7d5c26127a741011
git worktree add --detach ../rh-grh-pilot "$REV"
cd ../rh-grh-pilot
lake env lean --version
lake build IPRADerivations
lake env lean pra/Derivations/Lean/IPRADerivations/Checks/Axioms.lean
python "$A/scripts/audit.py" . --out /tmp/grh-before
python "$A/scripts/make_pilot.py" . --group basic > /tmp/grh-basic.patch
git apply --check /tmp/grh-basic.patch
git apply /tmp/grh-basic.patch
lake build IPRADerivations
lake env lean pra/Derivations/Lean/IPRADerivations/Checks/Axioms.lean
python "$A/scripts/make_pilot.py" . --group readback > /tmp/grh-readback.patch
git apply --check /tmp/grh-readback.patch
git apply /tmp/grh-readback.patch
lake build IPRADerivations
lake env lean pra/Derivations/Lean/IPRADerivations/Checks/Axioms.lean
python "$A/scripts/audit.py" . --working-tree --out /tmp/grh-after
```

The generator refuses any changed source blob or nonunique excerpt. If a candidate fails, do not add axioms, `sorry`, or stronger assumptions to make it compile. Keep the original proof and inspect the mismatch. See the paper's acceptance criteria for checking statement types, the literal object language, imports, and performance.

The paper builds with LuaLaTeX (`latexmk -lualatex paper.tex`) and the Liberation and DejaVu fonts. The scripts use Python 3.10+ and Git; no additional Python dependencies.

## Review limitations

The complete GRH subtree was enumerated by immutable Git tree metadata, but detailed source analysis was sampled, not an exhaustive verification of every theorem. Source was retrieved using the GitHub connector. A local clone was unavailable, and Lean/Lake were not installed. Python text-transform and audit fixture self-tests passed; no Lean builds, source-wide post-refactor measurements, or repository changes were performed. The open mathematical inputs identified by the project remain open in this review.
