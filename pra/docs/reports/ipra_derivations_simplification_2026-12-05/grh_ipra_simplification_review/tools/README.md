# Reproducing the GRH static audit

Run with Python 3.10 or later; no third-party packages or Lean installation are needed:

```sh
python3 tools/audit_grh.py /absolute/path/to/RH --out data
```

The expected repository revision for the supplied results is:

```text
03f1cb4ca1db4a18a1c9b70b7d5c26127a741011
```

Check out `pra/Derivations/Lean` in full before running. The command reads that tree and does not modify repository files. The audit detects the current commit; compare it and the supplied SHA-256 manifest before comparing counts.

## Files produced

- `audit_summary.json`: methodology, totals, family counts, largest modules, import-graph summaries, and broad dependency counts.
- `files.csv`: one row per GRH `.lean` source, including lexical pattern counts.
- `families.csv`: the thirteen-family inventory.
- `declarations.csv`: line-anchored lexical declaration matches (not an elaborated Lean environment).
- `source_manifest.json`: path, byte count, and SHA-256 for all 2,959 GRH sources.
- `import_edges.csv`: plain imports of on-disk `IPRADerivations` modules.
- `redundant_imports.csv`: direct edges reachable through another direct import; deleting an edge does not by itself shrink the transitive set.
- `duplicate_windows.json`: repeated six-line windows in at least three distinct modules, normalized for comments and whitespace; overlapping windows must not be summed as savings.
- `selected_duplicate_blocks.json`: two manually selected longer sequences, with exact source lines and all occurrences. These line locations are intentionally tied to the pinned snapshot; inspect or update them before applying this audit to another revision.
- `boundary_notes.json`: Completion import-boundary check, filename-prefix counts, and an example path to a semantic module.

`console_summary.json` is the captured standard output of the supplied run. It is optional and can be recreated with shell redirection.

## Interpretation limits

The scanner handles nested Lean block comments and ordinary strings, but is not a complete Lean lexer. Declaration and tactic counts are lexical proxies. The graph only resolves on-disk `IPRADerivations` modules; external Mathlib, Lean, ConciseIPRA, and the aggregate root are recorded as unresolved vertices. No build, proof checking, axiom audit, timing, peak-memory measurement, `.olean` measurement, or source-equivalence claim is performed. Refactor candidates require separate Lean validation.

Supplied snapshot totals: 2,959 `.lean` files; 490,609 raw physical lines; 395,416 nonblank lines after comment stripping; 30,461 lexical declarations. Completion contains 344 files. Repeated six-line windows comprise 305 classes, whose occurrences overlap.
