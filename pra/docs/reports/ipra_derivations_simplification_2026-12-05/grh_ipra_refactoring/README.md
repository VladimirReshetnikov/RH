# Compressing the iPRA formalization of Dirichlet GRH

Technical source review, 2026-12-08. Repository: https://github.com/VladimirReshetnikov/RH. Scope: `pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH`.

## Files

- `paper.pdf`: compiled paper, with repository links and detailed engineering proposals.
- `paper.tex`: complete LaTeX source. Build twice with `lualatex -interaction=nonstopmode -halt-on-error paper.tex`; uses standard TeX Live packages and DejaVu Sans Mono (font is not bundled).
- `artifacts/family_inventory.csv`: observed source-file counts and bytes, from twelve recursive GitHub family-tree listings and the four Perron leaf contents listings.
- `artifacts/source_register.tsv`: inspected file paths, blob identifiers and source ranges. Paths are relative to `pra/Derivations/Lean/IPRADerivations`. The branch endpoint returned `03f1cb4ca1db4a18a1c9b70b7d5c26127a741011` but a pinned contents read returned 404. Thus the evidence is branch-based rather than a verified atomic checkout. The README's 2,911/296 counts and observed 2,959/344 counts are both reported in the paper.
- `artifacts/patch_specs.json`: three independent **uncompiled** candidate changes, using exact source anchors and recorded Git blob hashes. `amounts` factors the left and right signed comparison expressions. `cutoffs` proves the doubled cutoff once and uses it at three call sites. `frontier` names a repeated proof pair once.
- `artifacts/ReviewProbes.lean`: candidate Lean regression module, including original amount definitions and `rfl` checks, exact four-premise endpoint check, and axiom reports. Not compiled here.
- `tools/audit_grh.py`: lexical source statistics, internal import graph, transitive dependents and repeated code windows; no third-party Python packages.
- `tools/propose_patches.py`: guarded unified-diff generator. It will not modify any repository file. Default strict hash verification; `--allow-drift` is explicit and still checks exact unique anchors.
- `tools/test_tools.py` and `artifacts/python_tests.txt`: four passing fixture tests. These tests verify tooling behavior, **not Lean correctness**.

## Suggested local workflow

Use a clean Git worktree/branch at a verified commit. Record the existing axiom and type checks first. From this archive directory:

```sh
python -m unittest discover -s tools -v
python tools/audit_grh.py /path/to/RH --out baseline
python tools/propose_patches.py /path/to/RH --candidate amounts --output amounts.diff
```

At the RH repository root, inspect the diff, then run `git apply --check /absolute/path/to/amounts.diff`. Only after inspection, apply it on a separate branch and use the repository's pinned Lean/Lake toolchain. Find the actual Lake project root from `lean-toolchain` and the Lake configuration. Rebuild the affected module and dependents; copy `artifacts/ReviewProbes.lean` into that root and run `lake env lean ReviewProbes.lean` before and after. Repeat separately for `--candidate cutoffs` and `--candidate frontier`. The script generates patches only for selected candidates; a strict hash or anchor mismatch is a signal to re-review the source, not an instruction to force an edit. Re-run the audit and compare complete public theorem types, axiom closure, actual elaboration/build cost, and new assumptions. Do not merge a candidate that fails Lean or changes the original literal judgment.

## Limitations

The GitHub connector provided source and tree data, but this environment has neither Lean/Lake nor network DNS for a Git clone. The paper is compiled and visually inspected; the Python tools are fixture-tested. The source edits and Lean examples are not verified by Lean, have not been applied to the actual repository, and are not a completed GRH proof. The four mesh-floor premises, scalar inequality, and other continuation obligations remain explicit. No GitHub write operations were performed.
