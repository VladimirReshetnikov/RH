# Refactoring the Dirichlet GRH development in iPRA

Review snapshot: `VladimirReshetnikov/RH`, commit `03f1cb4ca1db4a18a1c9b70b7d5c26127a741011` (main as retrieved on December 8, 2026 Pacific time).

## Contents

- `review.pdf` — paper with source-linked review, six refactoring proposals, and migration/validation plan.
- `review.tex` — LaTeX source; build with `latexmk -lualatex review.tex`.
- `inventory.csv` — complete family-level tree inventory (2,959 `.lean` files; 27,831,296 source bytes).
- `sampled_hotspots.csv` — lexical metrics of four selected large files, not semantic counts.
- `alias_measurements.csv` — exact-source transformation measurements from the GitHub connector (82 occurrences, 4,745 characters and 20 lines removed net).
- `propose_aliases.py` — read-only generator of a candidate unified diff, guarded by the five exact Git blob IDs. It will refuse a different source snapshot. It does not edit the repo.
- `test_propose_aliases.py` and `tests.log` — synthetic round-trip / occurrence-count / blob-hash tests.

## Generate and validate the candidate patch

Use a local clone of the exact revision in an isolated worktree. Run the baseline build first.

```sh
python /absolute/path/propose_aliases.py /path/to/RH > /tmp/aliases.patch
git -C /path/to/RH apply --check /tmp/aliases.patch
# Inspect the diff. To apply deliberately:
git -C /path/to/RH apply /tmp/aliases.patch
cd /path/to/RH
lake build IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesStage
lake build IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronGRHEndpoint
```

Then run repository-specific signature and axiom audits, verify old expanded types by definitional equality, and rebuild all affected transitive dependents. The commands above are proposed, not executed in this environment. The candidate is intentionally limited to three abbreviations; other proposals in the paper are designs, not compiled patches.

## Evidence and limitations

The GitHub connector provided the recursive trees and selected actual source files. The transformation was performed and exactly reversed on the five retrieved source strings. The packaged Python script implements the same transformations, with a Git blob guard and synthetic unit tests. The complete checkout was unavailable locally (network and Lean/Lake were unavailable), so the script was not run on the full checkout and the refactored sources were not compiled. No GitHub modifications were made. No claim is made that the still-conditional GRH derivations have been completed.
