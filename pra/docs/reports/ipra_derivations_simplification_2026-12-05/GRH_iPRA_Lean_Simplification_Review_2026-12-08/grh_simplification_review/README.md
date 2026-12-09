# Shortening and Simplifying the iPRA GRH Development

Technical review of VladimirReshetnikov/RH, December 8, 2026.

## Start here

- `grh_ipra_simplification_review.pdf` is the complete paper.
- `grh_ipra_simplification_review.tex` and `sections/` are its editable LaTeX sources.
- `proposals/` contains two compiled support prototypes and three concrete, uncompiled application patches.
- `evidence/` contains the source census, per-file metrics, source hashes, historical diff counts, import analysis, patch measurements, and final Lean validation logs.
- `scripts/` contains reproducible source and pilot checks.

The reviewed repository is <https://github.com/VladimirReshetnikov/RH>, pinned to:

```
03f1cb4ca1db4a18a1c9b70b7d5c26127a741011
```

Scope:

```
pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH
```

The pinned tree has **2,959 Lean files, 490,609 physical lines, and 395,416 lexical nonblank code lines**. Counts in repository READMEs lag this revision. The review also inspected supporting Core, Foundations, rational-arithmetic, and ConciseIPRA code.

## Key recommendations

1. Reuse the existing mask-preservation helper in `PrimeRemainderObservedEntryFold`.
2. Apply the existing Gaussian sum-cut API to remaining explicit vanishing-tail inductions.
3. Make representation-heavy compatibility theorems call their already-proved minimal versions.
4. Add named specialization as a sibling of the goal-closing `ipra_elim`.
5. Use small named views for repeatedly consumed object-proof conjunctions.
6. Extend `GaussianTaylorRows` to scheduled tables; keep family-specific analytic facts explicit.
7. Share genuinely identical bounded syntax and reuse the existing reflection/induction APIs.
8. Provide and register substitution naturality theorems next to their constructors.
9. Extract shared Taylor-head and selected-contour interfaces without hiding principal regularization or pole counts.
10. Clarify tactic hypothesis-selection modes and split the existing audit implementation from its whole-library runner.

## Validation: exact scope

**Compiled successfully:**

- `proposals/GuardedChains.lean`
- `proposals/SpecializeTactic.lean`

These use the repository's actual `ConciseIPRA.Deduction`, Lean **4.32.0**, and the manifest-pinned Mathlib revision. Both final files compile with exit code 0 and no warnings/errors. The nine declarations selected for `#print axioms` report exactly `[propext, Quot.sound]`. Tests cover multiple binders, explicitly discharged premises, omitted/abstract guards, nonempty contexts, and literal guard order.

**Applicability checked, not Lean compiled:**

| Patch | Measured text change | Status |
|---|---:|---|
| `mask_helper_reuse.patch` | 1,111 to 1,093 lines; net -18 | `git apply --check` passed |
| `padded_row_proposal.patch` | 902 to 888 lines; net -14 | `git apply --check` passed |
| `kernel_nodes_wrappers.patch` | 196 to 196 lines; two solver calls removed | `git apply --check` passed; four original theorem headers retained |

No target GRH module, application migration, whole-GRH build, or whole-library axiom audit was run. No performance improvement was measured. The source census is lexical and is not a proof audit. Historical builds cited in commit messages are attributed to their author, not reproduced here.

No remote repository or tracked checkout source was modified for the review.

## Reproduce the source measurements

Use a checkout with the target subtree, the surrounding `pra/Derivations/Lean` sources, and `pra/ConciseIPRA/Lean` materialized. A complete checkout also works. Do not run these scripts on a moving branch and compare its output as if it were the pinned snapshot.

```sh
python3 scripts/audit_sources.py /path/to/RH --out reproduced
python3 scripts/family_audit.py /path/to/RH reproduced/families.json
```

`audit_sources.py` uses nested block-comment handling and blanks comments/strings while preserving line boundaries. Declaration and tactic counts remain lexical. Import analysis follows local IPRADerivations/ConciseIPRA source imports and stops at unavailable package modules. The separate family heuristic deliberately uses simpler normalized text, and its similarity scores select candidates for inspection rather than quantify removable code.

History batch counts can be checked with:

```sh
git -C /path/to/RH show --format= --numstat COMMIT -- \
  pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH
```

Use the exact commit IDs in `evidence/history_simplification_batches.csv`. The -1,344 historical total sums the eleven selected simplification diffs, not the entire repository's net size change.

## Reproduce the small Lean checks

Install or select the pinned toolchain and prepare the locked dependencies using the repository's normal Lake workflow. For the small pilots, the narrow Mathlib cache target used during this review was `Mathlib.Data.Fin.Tuple.Basic`:

```sh
cd /path/to/RH
lake exe cache get Mathlib.Data.Fin.Tuple.Basic
lake build ConciseIPRA.Deduction
```

Then, from this report directory:

```sh
python3 scripts/validate_pilots.py /path/to/RH --out reproduced/pilots
```

The validator checks the revision and clean tracked source, builds the deduction prerequisite, compiles the two support prototypes, inspects their printed axiom output, and checks each patch with `git apply --check`. It **does not apply patches or compile GRH modules**. A nonzero result requires inspection of its logs. Its `--lake` option can name a particular Lake executable; ensure that executable and its Lean process use the pinned toolchain.

To validate a proposed application, use an isolated checkout, apply one patch, compile its changed module and relevant consumers, and run a separate imported-module audit runner using the existing project policy. The paper explains why a command placed at the bottom of a changed file may not audit its local declarations under the current module-index filter.

## Rebuild the PDF

The PDF was compiled from the supplied LaTeX with Tectonic 0.17.0. A normal XeLaTeX installation can also build it. Fonts are Latin Modern Roman/Sans/Math and DejaVu Sans Mono. Standard LaTeX dependencies include fontspec, unicode-math, geometry, hyperref, xurl, microtype, booktabs, longtable, tabularx, enumitem, fvextra, tcolorbox, TikZ, fancyhdr, and titlesec.

```sh
tectonic --keep-logs grh_ipra_simplification_review.tex
```

or:

```sh
latexmk -xelatex grh_ipra_simplification_review.tex
```

`evidence/paper_build.log` and `evidence/pdf_validation.json` record the delivered PDF checks. The exact visual pagination can vary with TeX/font versions.

## File integrity

`SHA256SUMS.txt` covers the final delivered files except itself. `evidence/source_manifest.json` separately covers the repository source files reviewed, which are not duplicated in the archive. The candidate source hashes and actual observed commands are in `evidence/pilot_validation.json`.

All three target patches are proposals. Successful text application is not a claim of Lean correctness. The two small helpers are checked infrastructure, not completed GRH obligations.
