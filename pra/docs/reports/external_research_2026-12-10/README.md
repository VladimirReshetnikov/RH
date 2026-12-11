# External research reports, 2026-12-10

Two independent batches of three research reports each. The first batch:

Three research reports commissioned on 2026-12-10 from an external agent, on the three
inputs that the conditional derivation of `[] ⊢[PRAAx] RiemannIPRA.RH` still assumes.
They are filed here as received. Each was written against commit `161683ec2` of this
repository and without a Lean toolchain: **the Lean files in these directories are
proposals that their authors did not compile**, the Python files are arithmetic
regression checks, and none of the three claims a derivation of RH or of its input.

Nothing in this directory is part of the Lake build, and nothing here is a checked
result. What has been checked in the tree is recorded, as always, in
`pra/Derivations/GRH-CLAIMS.md`; when a statement from one of these reports is adopted,
compiled and committed, its row says so.

| Directory | Question | What the report offers |
|---|---|---|
| [`determinant_audit/`](determinant_audit/README.md) | The main inequality of the determinant branch at the selected cutoff (`T ≤ W + 10·U`; the consumer uses the 11-unit form `scalarAtCutoff11`). | An obstruction audit and a conditional finitary blueprint: a 37-node statement graph (`frontier_nodes.tsv`, `frontier_edges.tsv`, `frontier.svg`), proposed tighter comparisons (`lean/TerminalTightAudit.lean`), a proposed consumer that takes the 11-unit scalar directly, without volume or rank premises (`lean/Scalar11TransferAudit.lean`, `tools/scalar11_route.md`), and a reference-only strengthening (`lean/ReferenceNine.patch.txt`). `tools/AuditDependencies.lean` is a dependency extractor for the reference project; it writes files when elaborated and has not been run. |
| [`effective_twist/`](effective_twist/README.md) | An effective choice of the auxiliary quadratic twist, in the row format the continuation consumes. | A classical effective selection theorem with explicit constants, a finite rational certificate (a bounded first-passing-index search over primes in the class, tested on a fixed auxiliary grid), a proposed derivation strategy, and a proposed claims row (`CLAIM_ROW.md`). `certificate_blueprint.py` is a reference implementation of the test interface on synthetic data. |
| [`finite_landau/`](finite_landau/README.md) | A finite form of Landau's lemma off the real axis with a consistent order of parameter choices. | A design with a two-mesh schedule in which the real precision is chosen last, the final schema and the remaining hypotheses (`interface.md`), and three proposed lemmas (`LandauOffAxisResearch.lean`). `parameter_schedule.py` checks the clock estimate in exact arithmetic. |

## Second batch, prepared independently

A second set of three reports on the same questions, written independently of the first
against the same commit. Where the two batches agree the agreement is evidence; where
they differ the difference marks something to check.

| Directory | Question | What the report offers |
|---|---|---|
| [`determinant_audit_b/`](determinant_audit_b/README.md) | The main inequality of the determinant branch. | A source-pinned dependency map (an 80-node reviewed statement map, `statement_map.html`, with curated edges), an argument that the existing generic terminal rows do not imply the constant ten and an exact arithmetic repair using `2·levelNumerator ≤ U`, a single explicit root-product query carried to the finite height consumer, finite greedy-path, jet, Selmer-count, harmonic-cutoff and conditional cocycle-quotient statements, and named obstructions. Two proposed Lean files (`lean/TerminalScalarTen.lean`, `lean/TerminalFiniteRootCap.lean`), not elaborated by their author. |
| [`effective_twist_b/`](effective_twist_b/README.md) | An effective choice of the auxiliary quadratic twist. | An ordinary quantitative selection theorem with explicit primitive recursive bounds, a bounded rational table search and a certificate-transfer architecture, an index of the relevant iPRA sources (`IPRA_SOURCE_INDEX.md`), proposed claims rows (`claims_rows.md`), and a finite theta quadrature blueprint. Success of the search inside iPRA is left open. |
| [`finite_landau_b/`](finite_landau_b/README.md) | A finite form of Landau's lemma off the real axis. | A design comparing the truncated vertical and the horizontal routes, with a parameter dependency graph, and four Lean modules in `companion/lean/`: three that the author reports as compiled with Lean 4.32 against this repository (`LowerBoundSchedule`, `NormalizedRootBound`, `PositiveWindowCap`) and one uncompiled draft (`HorizontalGridAdapter`). |

Left out of the repository for size: from the determinant package, three machine-generated
inventories (`declaration_edges_candidates.csv`, `declaration_statements.json`,
`declaration_inventory.csv`, 84 MB together; the scripts in `scripts/` regenerate them from
a checkout); from the Landau package, the 371 per-module build logs (the build report and
the verification manifest are kept).

The tasks as posed are in the session notes of 2026-12-10; the claims rows
`GRH/Completion/StripGridFinal`, `SegmentContinuationJoin` and `VerticalMassCentre`
describe the state of the tree that the reports address.
