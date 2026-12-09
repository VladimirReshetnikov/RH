# Shortening the GRH iPRA Development after H123

This archive contains a source-review paper, reproducible static evidence,
and concrete experimental refactoring proposals for
[VladimirReshetnikov/RH](https://github.com/VladimirReshetnikov/RH).

## Snapshot and scope

- **Pinned commit:** `03f1cb4ca1db4a18a1c9b70b7d5c26127a741011`.
- **Review date:** 8 December 2026, Pacific time.
- **Requested subtree:**
  `pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH`.
- **Pinned toolchain:** Lean 4.32.0; Mathlib revision
  `81a5d257c8e410db227a6665ed08f64fea08e997`.
- **Method:** complete static inventory of the subtree, targeted reading of
  its Lean sources and supporting proof infrastructure, and a bounded
  recent-history review. This is not a line-by-line correctness review of
  every theorem, a completed GRH proof, or a Lean build benchmark.

The inventory contains **2,959 Lean files**, **490,609 physical lines**, and
**395,416 nonblank lines after comment stripping**. Declaration and tactic
counts are lexical; import counts describe module reachability. The
repository was not modified, committed, or published during this review.

## Principal findings

The project already provides extensive binder, substitution, equality
transport, arithmetic, power, Gaussian, and bounded-formula automation.
The paper recommends selective adoption of those existing interfaces, with
specific remaining examples, followed by structural improvements:

1. Register substitution laws near the definitions that need them and
   generate missing dependency frontiers using the existing checked tools.
2. Give bounded predicates one source of truth through the existing `BFm`
   compiler, with any BFm-specific extension layered above Core.
3. Share the endpoint/interior argument of backward schedules while
   retaining their different numerical budgets and hypotheses.
4. Factor repeated computed geometry and selected-level result formulas.
5. Improve the placement of small common APIs and separate object-level
   interfaces from semantic reading modules where the import graph supports it.
6. Generate inventories and indexes, and measure compilation costs
   independently of source-line reductions.

The paper preserves the distinction between syntactic equality, semantic
truth, and the Prop-valued `Prf` derivability judgment. Constructing a Lean
proof of that judgment does not automatically supply an executable or
serialized object-proof certificate.

## Historical reduction versus experimental pilot

The actual historical diffs for **H116–H123** remove **1,123 net physical
lines across 46 distinct files**: +851/-1974. That is completed upstream
work, documented in `provenance/`; reported historical build results were
not independently rerun here.

The two new candidate patches are a separate, deliberately small pilot:

| Candidate patch | Files | Proof bodies | Net physical lines removed |
|---|---:|---:|---:|
| `patches/slack_schedule_cleanup.patch` | 1 | 3 | 6 |
| `patches/transport_cleanup.patch` | 3 | 3 | 4 |
| **Combined** | **4** | **6** | **10** |

**Static validation passed; the Lean changes are UNCOMPILED.** Both diffs
apply to the pinned checkout. They were applied to temporary copies, and
exact text outside the six designated proof bodies was confirmed unchanged.
See `data/candidate_validation.json`. No Lean parsing, elaboration, kernel
checking, new axiom audit, or performance measurement was performed.

`examples/BackwardScheduleRoom.lean` is also an **uncompiled prototype**.
Its complete proposed proof was checked against the source APIs, but it
still requires Lean validation. Its standalone module is outside the
repository axiom audit's `IPRADerivations` module-name filter unless
integrated or checked explicitly. Pilot line reductions count only the two
diffs; they are not an estimate of the broader proposals' net savings.

## Archive contents

| Path | Contents |
|---|---|
| `grh_ipra_simplification_review.pdf` | Compiled paper |
| `grh_ipra_simplification_review.tex`, `paper/*.tex` | Complete LaTeX source |
| `figures/` | Included source-size chart in PDF and PNG |
| `data/` | CSV/JSON inventories, import and repetition evidence, source hashes, and static validation receipt |
| `patches/` | Two unified diffs and their individual static-check records |
| `examples/BackwardScheduleRoom.lean` | Proposed generic schedule lemma |
| `provenance/` | Snapshot metadata and recent commit/diff evidence |
| `tools/` | Audit, patch-checking, and figure-generation scripts; additional methodology notes |
| `Makefile` | Convenience targets for PDF, figures, audit, and patch checks |
| `SHA256SUMS` | SHA-256 hashes for every other packaged file |

The archive does not include the full RH checkout or Lean dependencies.

## Reproduce the static evidence

Run the commands below from the extracted archive's root. Use Python 3.10
or later and Git. The audit and patch checker require no third-party Python
packages and do not modify repository sources. Use a checkout at the pinned
commit with the entire `pra/Derivations/Lean/IPRADerivations` tree present;
the GRH directory alone cannot reproduce the full import graph.

```sh
git -C /path/to/RH rev-parse HEAD
python3 tools/audit_grh.py /path/to/RH --out /tmp/grh-review-audit
python3 tools/check_candidate_patches.py /path/to/RH \
  --out /tmp/grh-review-candidates.json
```

Compare the reported commit and supplied source hashes before comparing
counts. The patch checker refuses a different commit. The longer repeated
blocks are intentionally anchored to source lines at this snapshot; inspect
those anchors before adapting the audit to later revisions. See
`tools/README.md` for the scanner's limitations and output definitions.

## Build the paper

The supplied figures and tables are ready to use. With XeLaTeX, `latexmk`,
the required LaTeX packages, and the fonts P052, Nimbus Sans, DejaVu Sans
Mono, and Latin Modern Math installed, run:

```sh
latexmk -xelatex -interaction=nonstopmode -halt-on-error \
  grh_ipra_simplification_review.tex
```

Equivalently, run `make pdf`. Optional figure/table regeneration requires
Matplotlib:

```sh
python3 tools/make_figures.py
```

The paper describes the separate Lean validation gates: compile the changed
modules and affected clients with the pinned dependencies, check theorem
interfaces and axiom dependencies, and measure any claimed performance
change. A successful document build or static patch check does not perform
those gates.

